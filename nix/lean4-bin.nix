{ pkgs }:

let
  version = "4.29.0";
  src = pkgs.fetchurl {
    url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-linux.tar.zst";
    sha256 = "sha256-CJ9+UT7T6UNtGR9JhjMMC1OAnIa1mX9et/JVUMN0+kg=";
  };
  interp = "$(cat ${pkgs.stdenv.cc}/nix-support/dynamic-linker)";
  runtimeLibPath = pkgs.lib.makeLibraryPath [
    pkgs.stdenv.cc.cc.lib
    pkgs.zlib
    pkgs.gmp
  ];
in
pkgs.stdenv.mkDerivation {
  pname = "lean4-bin";
  inherit version src;

  nativeBuildInputs = [
    pkgs.zstd
    pkgs.patchelf
  ];

  dontConfigure = true;
  dontBuild = true;
  dontStrip = true;
  dontPatchELF = true;

  unpackPhase = ''
    runHook preUnpack
    tar --zstd -xf "$src"
    runHook postUnpack
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -a "lean-${version}-linux/." "$out/"

    rpath="$out/lib:$out/lib/lean:${runtimeLibPath}"
    dyn="$(cat ${pkgs.stdenv.cc}/nix-support/dynamic-linker)"

    for f in "$out"/bin/*; do
      if [ -f "$f" ] && [ ! -L "$f" ] && patchelf --print-interpreter "$f" >/dev/null 2>&1; then
        patchelf --set-interpreter "$dyn" --set-rpath "$rpath" "$f"
      fi
    done

    for so in "$out"/lib/*.so* "$out"/lib/lean/*.so*; do
      if [ -f "$so" ] && [ ! -L "$so" ]; then
        patchelf --set-rpath "$rpath" "$so" || true
      fi
    done

    # Use Nix's stdenv.cc wrapper so `lake build` and `leanc` link against Nixpkgs glibc.
    mv "$out/bin/lake" "$out/bin/lake.orig"
    mv "$out/bin/leanc" "$out/bin/leanc.orig"

    cat > "$out/bin/cc" <<'EOF'
#!${pkgs.bash}/bin/bash
dir="$(dirname "''${BASH_SOURCE[0]}")"
exec "${pkgs.stdenv.cc}/bin/cc" "$@" -L"$dir/../lib"
EOF
    chmod +x "$out/bin/cc"

    cat > "$out/bin/lake" <<'EOF'
#!${pkgs.bash}/bin/bash
dir="$(dirname "''${BASH_SOURCE[0]}")"
LEAN_CC="''${LEAN_CC:-"$dir/cc"}" exec -a "$0" "$dir/lake.orig" "$@"
EOF
    chmod +x "$out/bin/lake"

    cat > "$out/bin/leanc" <<'EOF'
#!${pkgs.bash}/bin/bash
dir="$(dirname "''${BASH_SOURCE[0]}")"
LEAN_CC="''${LEAN_CC:-"$dir/cc"}" exec -a "$0" "$dir/leanc.orig" "$@" -L"$dir/../lib"
EOF
    chmod +x "$out/bin/leanc"

    runHook postInstall
  '';

  doInstallCheck = true;
  installCheckPhase = ''
    "$out/bin/lean" --version | grep -q "4.29.0"
    "$out/bin/lake" --version | grep -q "4.29.0"
  '';

  meta = {
    description = "Pinned Lean 4.29.0 toolchain for Protop";
    homepage = "https://lean-lang.org/";
    platforms = [ "x86_64-linux" ];
  };
}
