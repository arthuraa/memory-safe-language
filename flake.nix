{
  description = "Memory-safe language development";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/master";
    rocq-nom = {
      url = "github:arthuraa/rocq-nom";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, rocq-nom }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs {
        inherit system;
        overlays = [ rocq-nom.overlays.default ];
      }));
    in {
      devShells = forAllSystems (pkgs:
        let rocqPackages = pkgs.rocqPackages; in {
          default = pkgs.mkShell {
            packages = with rocqPackages; [
              rocq-core
              stdlib
              mathcomp.ssreflect
              mathcomp.algebra
              deriving
              extructures
              # Written out in full: inside `with`, a bare `rocq-nom` would
              # refer to the flake input, not the package.
              rocqPackages.rocq-nom
            ];
          };
        });
    };
}
