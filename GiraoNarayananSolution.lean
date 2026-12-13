/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MaderLib.Mader
public import GiraoNarayananLib.Main
public import GiraoNarayananLib.Corollaries

/-!
# Solution

`Mader.IsKConnected` comes from `MaderLib.Mader` of the registered entry PALOMAR-2026-10-23-000016
(jtraverso/mader-connectivity at `b471abcdfbb303aabc1af26f4531e080729bb469`), required as a Lake
dependency (not copied). The statements of the Challenge are proved in
`GiraoNarayananLib.Main` (`girao_narayanan`) and `GiraoNarayananLib.Corollaries`
(`girao_narayanan_chromaticNumber`, `connectivity_and_chromatic`, `complete_boundary`,
`isKConnected_top_iff`), on top of `GiraoNarayananLib.Coloring` (colourings of induced subgraphs
as functions `V → ℕ`), `GiraoNarayananLib.Templates` (templates, Lemmas 2.1 and 2.2, Claim 3.2)
and `GiraoNarayananLib.Glue` (Claim 3.1).
-/
