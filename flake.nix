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
      deps = rocqPackages: with rocqPackages; [
        rocq-core
        stdlib
        mathcomp.ssreflect
        mathcomp.algebra
        deriving
        extructures
        # Written out in full: inside `with`, a bare `rocq-nom` would refer to
        # the flake input, not the package.
        rocqPackages.rocq-nom
      ];
    in {
      packages = forAllSystems (pkgs: {
        default = pkgs.rocqPackages.mkRocqDerivation {
          pname = "memory-safe-language";
          # A path as the version builds from this source tree; no release
          # (and hence no hash) is needed.
          version = ./.;
          propagatedBuildInputs = deps pkgs.rocqPackages;
        };
      });

      # Building the development checks all the proofs, so there is no
      # separate check phase.
      checks = nixpkgs.lib.genAttrs systems (system: {
        default = self.packages.${system}.default;
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = deps pkgs.rocqPackages;
        };
      });

      # Build matrix for .github/workflows/nix-github-actions.yml: one job per
      # check and system.  See github.com/actions/runner-images when these
      # labels retire.
      githubActions = let
        runners = {
          x86_64-linux = "ubuntu-26.04";
          aarch64-linux = "ubuntu-26.04-arm";
          aarch64-darwin = "macos-26";
        };
      in {
        matrix.include = nixpkgs.lib.concatLists (nixpkgs.lib.mapAttrsToList
          (system: os: map (name: {
            inherit name system os;
            attr = "checks.${system}.\"${name}\"";
          }) (builtins.attrNames self.checks.${system}))
          runners);
      };
    };
}
