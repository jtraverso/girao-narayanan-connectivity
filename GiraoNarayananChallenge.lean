/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Subgraphs of large connectivity and chromatic number (Girão–Narayanan 2022)

A. Girão and B. Narayanan, *Subgraphs of large connectivity and chromatic number*, Bull. London
Math. Soc. 54 (2022) 868–875, doi:10.1112/blms.12569, arXiv:2004.00533.

Finite simple graphs on a type `V` with `[Fintype V]`; subgraphs are induced subgraphs
`G.induce (U : Set V)` for `U : Finset V`; colourability is Mathlib's `SimpleGraph.Colorable`,
chromatic numbers are Mathlib's `SimpleGraph.chromaticNumber : ℕ∞`. `k`-connectivity is
`Mader.IsKConnected`, copied verbatim from `MaderLib/Mader.lean` of the registered entry
PALOMAR-2026-10-23-000016 (jtraverso/mader-connectivity at
`b471abcdfbb303aabc1af26f4531e080729bb469`), which the Solution imports: more than `k` vertices,
and connected after deleting any set of fewer than `k` vertices.

* `GiraoNarayanan.girao_narayanan`: for `k ≥ 1` and `7k ≤ N + 1`, if `G` is not `N`-colourable,
  some `G[U]` is `k`-connected and not `(N - 6k)`-colourable.
* `GiraoNarayanan.girao_narayanan_chromaticNumber`: for `k ≥ 1`, if `χ(G) ≥ 7k`, some `G[U]` is
  `k`-connected with `χ(G) ≤ χ(G[U]) + 6k` (Delcourt–Postle, Theorem 5.1).
* `GiraoNarayanan.connectivity_and_chromatic`: for `k ≥ 1`, if `χ(G) ≥ 7k`, some `G[U]` is
  `k`-connected with `χ(G[U]) ≥ k` (the paper's Theorem 1.1 assumes `χ(G) ≥ 7k + 1`).
* `GiraoNarayanan.complete_boundary`: sanity check, the hypotheses hold at `N = 7k - 1` for the
  complete graph on `7k` vertices.
* `GiraoNarayanan.isKConnected_top_iff`: sanity check of the definition, `K_n` is `k`-connected
  iff `k < n`.
-/

@[expose] public section

open SimpleGraph

namespace Mader

variable {V : Type*}

/-- `G` is `k`-connected: it has more than `k` vertices and stays connected after the deletion of
any set of fewer than `k` vertices. -/
def IsKConnected [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Set V, S.ncard < k → (G.induce Sᶜ).Connected

end Mader

open Finset

namespace GiraoNarayanan

open Classical

variable {V : Type*} [Fintype V]

/-- **Girão–Narayanan (2022), in the form of Delcourt–Postle, Theorem 5.1.** For `k ≥ 1`, if `G`
is not `N`-colourable and `7k ≤ N + 1`, then some induced subgraph `G[U]` is `k`-connected and
not `(N - 6k)`-colourable. -/
theorem girao_narayanan (G : SimpleGraph V) (k N : ℕ) (hk : 1 ≤ k) (hN : 7 * k ≤ N + 1)
    (hG : ¬ G.Colorable N) :
    ∃ U : Finset V, Mader.IsKConnected (G.induce (U : Set V)) k ∧
      ¬ (G.induce (U : Set V)).Colorable (N - 6 * k) := by
  sorry

/-- **Delcourt–Postle, Theorem 5.1 (Girão–Narayanan).** For `k ≥ 1`, if `χ(G) ≥ 7k`, then some
induced subgraph `G[U]` is `k`-connected and `χ(G[U]) ≥ χ(G) - 6k`. -/
theorem girao_narayanan_chromaticNumber (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hχ : 7 * (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ U : Finset V, Mader.IsKConnected (G.induce (U : Set V)) k ∧
      G.chromaticNumber ≤ (G.induce (U : Set V)).chromaticNumber + 6 * k := by
  sorry

/-- **Girão–Narayanan, Theorem 1.1, with `χ(G) ≥ 7k` instead of `7k + 1`.** For `k ≥ 1`, if
`χ(G) ≥ 7k`, then some induced subgraph `G[U]` is `k`-connected with `χ(G[U]) ≥ k`. -/
theorem connectivity_and_chromatic (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hχ : 7 * (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ U : Finset V, Mader.IsKConnected (G.induce (U : Set V)) k ∧
      (k : ℕ∞) ≤ (G.induce (U : Set V)).chromaticNumber := by
  sorry

/-- **Sanity check at the boundary `N = 7k - 1`.** For every `k ≥ 1`, the complete graph on `7k`
vertices is not `(7k - 1)`-colourable, and (by `girao_narayanan`) it has an induced subgraph that
is `k`-connected and not `(k - 1)`-colourable. -/
theorem complete_boundary (k : ℕ) (hk : 1 ≤ k) :
    ¬ (⊤ : SimpleGraph (Fin (7 * k))).Colorable (7 * k - 1) ∧
      ∃ U : Finset (Fin (7 * k)),
        Mader.IsKConnected ((⊤ : SimpleGraph (Fin (7 * k))).induce (U : Set (Fin (7 * k)))) k ∧
        ¬ ((⊤ : SimpleGraph (Fin (7 * k))).induce (U : Set (Fin (7 * k)))).Colorable (k - 1) := by
  sorry

/-- **Sanity check of the imported definition.** The complete graph on `n` vertices is
`k`-connected (`Mader.IsKConnected`) if and only if `k < n`. -/
theorem isKConnected_top_iff (n k : ℕ) :
    Mader.IsKConnected (⊤ : SimpleGraph (Fin n)) k ↔ k < n := by
  sorry

end GiraoNarayanan
