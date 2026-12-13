/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MaderLib.Mader
public import GiraoNarayananLib.Main

/-!
# Girão–Narayanan: chromatic-number forms and sanity checks

* `girao_narayanan_chromaticNumber`: the form of Delcourt–Postle, Theorem 5.1. If `k ≥ 1` and
  `χ(G) ≥ 7k`, some induced subgraph `G[U]` is `k`-connected and `χ(G) ≤ χ(G[U]) + 6k`.
* `connectivity_and_chromatic`: the conclusion of Girão–Narayanan, Theorem 1.1 (`κ(H) ≥ k` and
  `χ(H) ≥ k`), under the weaker hypothesis `χ(G) ≥ 7k` (the paper assumes `χ(G) ≥ 7k + 1`).
* `complete_boundary`: for every `k ≥ 1` the hypotheses of `girao_narayanan` hold at the boundary
  `N = 7k - 1` for the complete graph on `7k` vertices (so they are not vacuous there).
* `isKConnected_top_iff`: under the imported definition `Mader.IsKConnected`, the complete graph on
  `n` vertices is `k`-connected iff `k < n` (so `K_k` is not `k`-connected and `K_1` is not
  `1`-connected).
-/

@[expose] public section

open SimpleGraph Finset

namespace GiraoNarayanan

open Classical

variable {V : Type*} [Fintype V]

/-- **Delcourt–Postle, Theorem 5.1 (Girão–Narayanan).** For `k ≥ 1`, if `χ(G) ≥ 7k`, then some
induced subgraph `G[U]` is `k`-connected and `χ(G[U]) ≥ χ(G) - 6k`. -/
theorem girao_narayanan_chromaticNumber (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hχ : 7 * (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ U : Finset V, Mader.IsKConnected (G.induce (U : Set V)) k ∧
      G.chromaticNumber ≤ (G.induce (U : Set V)).chromaticNumber + 6 * k := by
  have hne : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  set n := G.chromaticNumber.toNat with hndef
  have hn : (n : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne
  have h7 : 7 * k ≤ n := by
    rw [← hn] at hχ
    exact_mod_cast hχ
  have hG : ¬ G.Colorable (n - 1) := by
    intro h
    have h' := h.chromaticNumber_le
    rw [← hn] at h'
    have : n ≤ n - 1 := by exact_mod_cast h'
    omega
  obtain ⟨U, hU, hcol⟩ := girao_narayanan G k (n - 1) hk (by omega) hG
  refine ⟨U, hU, ?_⟩
  have hneU : (G.induce (U : Set V)).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.2 ⟨_, (G.induce (U : Set V)).colorable_of_fintype⟩
  have hm : ((G.induce (U : Set V)).chromaticNumber.toNat : ℕ∞) =
      (G.induce (U : Set V)).chromaticNumber := ENat.natCast_toNat hneU
  have hlt : n - 1 - 6 * k < (G.induce (U : Set V)).chromaticNumber.toNat := by
    by_contra hle
    apply hcol
    rw [← chromaticNumber_le_iff_colorable, ← hm]
    exact_mod_cast (not_lt.1 hle)
  rw [← hn, ← hm]
  have : n ≤ (G.induce (U : Set V)).chromaticNumber.toNat + 6 * k := by omega
  exact_mod_cast this

/-- **Girão–Narayanan, Theorem 1.1, with `χ(G) ≥ 7k` instead of `7k + 1`.** For `k ≥ 1`, if
`χ(G) ≥ 7k`, then some induced subgraph `G[U]` is `k`-connected with `χ(G[U]) ≥ k`. -/
theorem connectivity_and_chromatic (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hχ : 7 * (k : ℕ∞) ≤ G.chromaticNumber) :
    ∃ U : Finset V, Mader.IsKConnected (G.induce (U : Set V)) k ∧
      (k : ℕ∞) ≤ (G.induce (U : Set V)).chromaticNumber := by
  obtain ⟨U, hU, h⟩ := girao_narayanan_chromaticNumber G k hk hχ
  refine ⟨U, hU, ?_⟩
  have h' : 7 * (k : ℕ∞) ≤ (G.induce (U : Set V)).chromaticNumber + 6 * k := hχ.trans h
  have hneU : (G.induce (U : Set V)).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.2 ⟨_, (G.induce (U : Set V)).colorable_of_fintype⟩
  rw [← ENat.natCast_toNat hneU] at h' ⊢
  have h'' : 7 * k ≤ (G.induce (U : Set V)).chromaticNumber.toNat + 6 * k := by
    exact_mod_cast h'
  have : k ≤ (G.induce (U : Set V)).chromaticNumber.toNat := by omega
  exact_mod_cast this

/-- **Sanity check at the boundary `N = 7k - 1`.** For every `k ≥ 1`, the complete graph on `7k`
vertices is not `(7k - 1)`-colourable, and (by `girao_narayanan`) it has an induced subgraph that
is `k`-connected and not `(k - 1)`-colourable. -/
theorem complete_boundary (k : ℕ) (hk : 1 ≤ k) :
    ¬ (⊤ : SimpleGraph (Fin (7 * k))).Colorable (7 * k - 1) ∧
      ∃ U : Finset (Fin (7 * k)),
        Mader.IsKConnected ((⊤ : SimpleGraph (Fin (7 * k))).induce (U : Set (Fin (7 * k)))) k ∧
        ¬ ((⊤ : SimpleGraph (Fin (7 * k))).induce (U : Set (Fin (7 * k)))).Colorable (k - 1) := by
  have hG : ¬ (⊤ : SimpleGraph (Fin (7 * k))).Colorable (7 * k - 1) := by
    intro h
    have h' := h.chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin] at h'
    have : 7 * k ≤ 7 * k - 1 := by exact_mod_cast h'
    omega
  refine ⟨hG, ?_⟩
  obtain ⟨U, hU, hcol⟩ := girao_narayanan (⊤ : SimpleGraph (Fin (7 * k))) k (7 * k - 1) hk
    (by omega) hG
  have he : 7 * k - 1 - 6 * k = k - 1 := by omega
  rw [he] at hcol
  exact ⟨U, hU, hcol⟩

/-- **Sanity check of the imported definition.** The complete graph on `n` vertices is
`k`-connected (`Mader.IsKConnected`) if and only if `k < n`. -/
theorem isKConnected_top_iff (n k : ℕ) :
    Mader.IsKConnected (⊤ : SimpleGraph (Fin n)) k ↔ k < n := by
  constructor
  · intro h
    simpa using h.1
  · intro h
    refine ⟨by simpa using h, fun S hS => ?_⟩
    have hne : Nonempty (↥Sᶜ) := by
      by_contra hne
      rw [not_nonempty_iff, Set.isEmpty_coe_sort, Set.compl_empty_iff] at hne
      rw [hne, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hS
      omega
    rw [induce_top]
    exact connected_top

end GiraoNarayanan
