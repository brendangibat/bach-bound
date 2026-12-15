import Lake
open Lake DSL

package bach where
  version := v!"0.1.0"
  allowNonModules := true

require mathlib from git "https://github.com/leanprover-community/mathlib4" @
  "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"

-- Zeta23 + GRHMiller, ported to Lean 4.37 and vendored here (see NOTICE.md).
require Zeta23 from "vendor" / "zeta23"
-- The proof of GRH for Dirichlet L-functions (leanprover-community/riemann-hypothesis).
require GRH from git "https://github.com/leanprover-community/riemann-hypothesis" @
  "65de4a3902e669b4cdaa65fc850dbf37c25fe262"

@[default_target]
lean_lib Bach

@[default_target]
lean_lib Imports where
  globs := #[.submodules `Imports]
  roots := #[`Imports.GRH, `Imports.Bounds, `Imports.UnitBounds, `Imports.UnitLosses,
    `Imports.UnitLowerBounds, `Imports.UnitFinite, `Imports.UnitLowerIntervals,
    `Imports.UnitCertificates, `Imports.UnitProfiles, `Imports.UnitNumeric, `Imports.UnitPrime,
    `Imports.UnitIntervalSums, `Imports.UnitIntervals,
    `Imports.UnitIntervalTable, `Imports.UnitIntervalBounds, `Imports.UnitLarge, `Imports.ExplicitFormula]
