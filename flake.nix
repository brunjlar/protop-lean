{
  description = "Protop in Lean 4 — computational elementary topos with natural numbers object";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachSystem [ "x86_64-linux" ] (system:
      let
        pkgs = import nixpkgs { inherit system; };
        lean4-bin = import ./nix/lean4-bin.nix { inherit pkgs; };
      in
      {
        packages.default = lean4-bin;

        devShells.default = pkgs.mkShell {
          name = "protop-lean-dev-shell";

          packages = [
            lean4-bin
            pkgs.git
          ];
        };
      });

  nixConfig = {
    bash-prompt-prefix = "[nix] ";
  };
}
