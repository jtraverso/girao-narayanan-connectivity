/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import MaderLib.Mader
public import GiraoNarayananLib.Glue

/-!
# Girão–Narayanan: highly connected subgraphs of large chromatic number

**Theorem** (Girão–Narayanan, *Subgraphs of large connectivity and chromatic number*, BLMS 54
(2022); in the form used by Delcourt–Postle, Theorem 5.1). Let `k ≥ 1`. If `G` is not
`N`-colourable and `7k ≤ N + 1`, then some induced subgraph `G[U]` is `k`-connected and not
`(N - 6k)`-colourable. With `N = χ(G) - 1`: if `χ(G) ≥ 7k`, then `G` has a `k`-connected subgraph
`H` with `χ(H) ≥ χ(G) - 6k`.

The paper states only `χ(G) ≥ 7k + 1 ⇒ κ(H), χ(H) ≥ k` (palette of `7k` colours); running its
proof with a palette of `N` colours gives the stronger form (Claim 3.2 then yields at most
`q + 2k` groups, each with at least `N - 4k` free colours).

`k`-connectivity is `Mader.IsKConnected` (registered entry PALOMAR-2026-10-23-000016): more than
`k` vertices, and connected after deleting any set of fewer than `k` vertices.
-/

@[expose] public section

open SimpleGraph Finset

namespace GiraoNarayanan

open Classical

variable {V : Type*} [Fintype V]

/-- `G[U]` is `k`-connected if `|U| > k` and `G[U ∖ X]` is connected whenever `X ⊆ U` and
`|X| < k`. -/
theorem isKConnected_of_sdiff {G : SimpleGraph V} {U : Finset V} {k : ℕ} (hUk : k < U.card)
    (h : ∀ X ⊆ U, X.card < k → (G.induce ((U \ X : Finset V) : Set V)).Connected) :
    Mader.IsKConnected (G.induce (U : Set V)) k := by
  refine ⟨by simpa using hUk, fun T hT => ?_⟩
  set X : Finset V := T.toFinset.map (Function.Embedding.subtype _) with hX
  have hXU : X ⊆ U := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := mem_map.1 hv
    exact Finset.mem_coe.1 w.2
  have hXk : X.card < k := by
    rw [card_map, ← Set.ncard_eq_toFinset_card']
    exact hT
  have hmemX : ∀ w : (U : Set V), w.1 ∈ X ↔ w ∈ T := by
    intro w
    simp [hX]
  let f : G.induce ((U \ X : Finset V) : Set V) →g (G.induce (U : Set V)).induce Tᶜ :=
    { toFun := fun v => ⟨⟨v.1, Finset.mem_coe.2 (mem_sdiff.1 (Finset.mem_coe.1 v.2)).1⟩,
        fun hT' => (mem_sdiff.1 (Finset.mem_coe.1 v.2)).2 ((hmemX _).2 hT')⟩
      map_rel' := fun {a b} hab => hab }
  refine (h X hXU hXk).map f fun w => ⟨⟨w.1.1, Finset.mem_coe.2
    (mem_sdiff.2 ⟨Finset.mem_coe.1 w.1.2, fun h => w.2 ((hmemX _).1 h)⟩)⟩, ?_⟩
  exact Subtype.ext (Subtype.ext rfl)

/-- **Girão–Narayanan (2022), in the form of Delcourt–Postle, Theorem 5.1.** For `k ≥ 1`, if `G`
is not `N`-colourable and `7k ≤ N + 1`, then some induced subgraph `G[U]` is `k`-connected and
not `(N - 6k)`-colourable. -/
theorem girao_narayanan (G : SimpleGraph V) (k N : ℕ) (hk : 1 ≤ k) (hN : 7 * k ≤ N + 1)
    (hG : ¬ G.Colorable N) :
    ∃ U : Finset V, Mader.IsKConnected (G.induce (U : Set V)) k ∧
      ¬ (G.induce (U : Set V)).Colorable (N - 6 * k) := by
  have hP : (univ.powerset.filter (Inextensible G k N)).Nonempty :=
    ⟨univ, mem_filter.2 ⟨mem_powerset.2 subset_rfl, inextensible_univ hG⟩⟩
  obtain ⟨U, hU, hUmin⟩ := exists_min_image _ card hP
  have hUi := (mem_filter.1 hU).2
  have hmin : ∀ W ⊂ U, ¬ Inextensible G k N W := fun W hW hWi => by
    have h1 := hUmin W (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hWi⟩)
    have h2 := card_lt_card hW
    omega
  obtain ⟨S, c, F, hV, hR, hsmall⟩ := exists_small_lists hk (by omega) hUi
  have hUk := lt_card_of_witness hk hV hR hsmall (by omega)
  refine ⟨U, isKConnected_of_sdiff hUk fun X hXU hXk =>
    connected_of_minimal hV hR hsmall hmin hUk X hXU hXk, fun h => ?_⟩
  obtain ⟨e, he⟩ := exists_colOn_of_colorable h
  exact not_colOn_of_witness hk hV hR hsmall (by omega) e he

end GiraoNarayanan
