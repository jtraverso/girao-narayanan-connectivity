/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import GiraoNarayananLib.Templates

/-!
# Girão–Narayanan, Claim 3.1: minimal inextensible sets are highly connected

Let `(S, c, F)` witness that `U` is inextensible, with all lists of size `< k`, and suppose a set
`X ⊆ U` with `|X| < k` separates `Y` from `Z` (`U = X ⊔ Y ⊔ Z`, no `Y–Z` edges) where the part of
the template on `Z` has degree at most `k²`. If `X ∪ Y` and `X ∪ Z` are extensible, then the
template is respected after all (`glue`): first colour `G[X ∪ Y]` respecting the template with
the colours of the precoloured neighbours in `Z` added to the lists of `X`, then precolour `X`
accordingly and colour `G[X ∪ Z]`. Hence for a *minimal* inextensible `U`, deleting fewer than `k`
vertices leaves `G[U]` connected (`connected_of_minimal`).
-/

@[expose] public section

open SimpleGraph Finset

namespace GiraoNarayanan

open Classical

variable {V : Type*}

/-- **The gluing step of Girão–Narayanan, Claim 3.1.** -/
theorem glue {G : SimpleGraph V} {k N : ℕ} {U S : Finset V} {c : V → ℕ} {F : V → Finset ℕ}
    (hV : Valid G k N U S c F) (hsmall : ∀ v ∈ U \ S, (F v).card < k)
    (X Y Z : Finset V) (hU : U = X ∪ Y ∪ Z) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hXk : X.card < k) (hnoedge : ∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z)
    (hdegZ : k * (S ∩ Z).card + ∑ v ∈ Z \ S, (F v).card ≤ k * k)
    (hXYext : ¬ Inextensible G k N (X ∪ Y)) (hXZext : ¬ Inextensible G k N (X ∪ Z)) :
    ∃ d, Respects G N U S c F d := by
  obtain ⟨hSU, hcS, hdeg, hlist⟩ := hV
  -- decompositions
  have hSdec : (S ∩ (X ∪ Y)).card + (S ∩ Z).card = S.card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext v
      have := @hSU v
      simp only [hU, mem_union, mem_inter] at this ⊢
      tauto
    · exact disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right (disjoint_union_left.2 ⟨hXZ, hYZ⟩))
  have hUS : U \ S = ((X ∪ Y) \ S) ∪ (Z \ S) := by
    ext v; simp only [hU, mem_sdiff, mem_union]; tauto
  have hdisjUS : Disjoint ((X ∪ Y) \ S) (Z \ S) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset
      (disjoint_union_left.2 ⟨hXZ, hYZ⟩))
  have hsumU : ∑ v ∈ U \ S, (F v).card =
      ∑ v ∈ (X ∪ Y) \ S, (F v).card + ∑ v ∈ Z \ S, (F v).card := by
    rw [hUS, sum_union hdisjUS]
  have hSZk : (S ∩ Z).card ≤ k := by
    have : k * (S ∩ Z).card ≤ k * k := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- Step 1: the template on `X ∪ Y`
  set nb : V → Finset ℕ := fun v => ((S ∩ Z).filter (G.Adj v)).image c with hnb
  set F₁ : V → Finset ℕ := fun v => F v ∪ nb v with hF₁
  have hnbY : ∀ v ∈ Y, nb v = ∅ := by
    intro v hv
    simp only [hnb, image_eq_empty, filter_eq_empty_iff, mem_inter]
    exact fun z hz => hnoedge v hv z hz.2
  have hnbcard : ∀ v, (nb v).card ≤ (S ∩ Z).card :=
    fun v => card_image_le.trans (card_le_card (filter_subset _ _))
  have hsd1 : (X ∪ Y) \ (S ∩ (X ∪ Y)) = (X ∪ Y) \ S := by
    ext v; simp only [mem_sdiff, mem_inter]; tauto
  have hXYS : (X ∪ Y) \ S = (X \ S) ∪ (Y \ S) := by
    ext v; simp only [mem_sdiff, mem_union]; tauto
  have hdisjXYS : Disjoint (X \ S) (Y \ S) :=
    disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hXY)
  have hnbsum : ∑ v ∈ (X ∪ Y) \ S, (nb v).card ≤ X.card * (S ∩ Z).card := by
    rw [hXYS, sum_union hdisjXYS]
    have h0 : ∑ v ∈ Y \ S, (nb v).card = 0 :=
      sum_eq_zero fun v hv => by rw [hnbY v (mem_sdiff.1 hv).1, card_empty]
    have h1 : ∑ v ∈ X \ S, (nb v).card ≤ (X \ S).card • (S ∩ Z).card :=
      sum_le_card_nsmul _ _ _ fun v _ => hnbcard v
    rw [smul_eq_mul] at h1
    have h2 : (X \ S).card * (S ∩ Z).card ≤ X.card * (S ∩ Z).card :=
      Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    omega
  have hF₁sum : ∑ v ∈ (X ∪ Y) \ S, (F₁ v).card ≤
      ∑ v ∈ (X ∪ Y) \ S, (F v).card + ∑ v ∈ (X ∪ Y) \ S, (nb v).card := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun v _ => card_union_le _ _
  have hXm : X.card * (S ∩ Z).card ≤ k * (S ∩ Z).card := Nat.mul_le_mul_right _ hXk.le
  have hV₁ : Valid G k N (X ∪ Y) (S ∩ (X ∪ Y)) c F₁ := by
    refine ⟨inter_subset_right, hcS.mono inter_subset_left, ?_, ?_⟩
    · rw [hsd1]
      have e1 : k * S.card = k * (S ∩ (X ∪ Y)).card + k * (S ∩ Z).card := by
        rw [← hSdec, mul_add]
      omega
    · intro v hv
      rw [hsd1] at hv
      have hvU : v ∈ U \ S := by rw [hUS]; exact mem_union_left _ hv
      have := hsmall v hvU
      have := hnbcard v
      calc (F₁ v).card ≤ (F v).card + (nb v).card := card_union_le _ _
        _ ≤ 2 * k := by omega
  obtain ⟨d₁, hd₁⟩ : ∃ d, Respects G N (X ∪ Y) (S ∩ (X ∪ Y)) c F₁ d := by
    by_contra h
    push_neg at h
    exact hXYext ⟨_, c, F₁, hV₁, h⟩
  obtain ⟨hd₁col, hd₁S, hd₁F⟩ := hd₁
  -- Step 2: precolour `X` by `d₁` and colour `X ∪ Z`
  set S₂ := (S ∩ Z) ∪ X with hS₂
  set c₂ : V → ℕ := fun v => if v ∈ X then d₁ v else c v with hc₂
  have hsd2 : (X ∪ Z) \ S₂ = Z \ S := by
    ext v
    simp only [hS₂, mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; tauto
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h1, ?_⟩
      have : v ∉ X := fun hx => disjoint_left.1 hXZ hx h1
      tauto
  have hV₂ : Valid G k N (X ∪ Z) S₂ c₂ F := by
    refine ⟨union_subset (inter_subset_right.trans subset_union_right) subset_union_left,
      ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩, ?_, ?_⟩
    · by_cases hvX : v ∈ X
      · simp only [hc₂, hvX, ↓reduceIte]
        exact hd₁col.1 v (mem_union_left _ hvX)
      · simp only [hc₂, hvX, ↓reduceIte]
        have : v ∈ S ∩ Z := (mem_union.1 hv).resolve_right hvX
        exact hcS.1 v (mem_inter.1 this).1
    · -- properness of the precolouring `c₂` on `S₂`
      have key : ∀ x ∈ X, ∀ z ∈ S ∩ Z, G.Adj x z → d₁ x ≠ c z := by
        intro x hx z hz hxz
        by_cases hxS : x ∈ S
        · rw [hd₁S x (mem_inter.2 ⟨hxS, mem_union_left _ hx⟩)]
          exact hcS.2 x hxS z (mem_inter.1 hz).1 hxz
        · have hxF := hd₁F x (by rw [hsd1]; exact mem_sdiff.2 ⟨mem_union_left _ hx, hxS⟩)
          intro h
          apply hxF
          refine mem_union_right _ (mem_image.2 ⟨z, mem_filter.2 ⟨hz, hxz⟩, h.symm⟩)
      have hZX : ∀ z ∈ S ∩ Z, z ∉ X := fun z hz hzX =>
        disjoint_left.1 hXZ hzX (mem_inter.1 hz).2
      by_cases hvX : v ∈ X <;> by_cases hwX : w ∈ X
      · simp only [hc₂, hvX, hwX, ↓reduceIte]
        exact hd₁col.2 v (mem_union_left _ hvX) w (mem_union_left _ hwX) hvw
      · have hw' : w ∈ S ∩ Z := (mem_union.1 hw).resolve_right hwX
        simp only [hc₂, hvX, hwX, ↓reduceIte]
        exact key v hvX w hw' hvw
      · have hv' : v ∈ S ∩ Z := (mem_union.1 hv).resolve_right hvX
        simp only [hc₂, hvX, hwX, ↓reduceIte]
        exact fun h => key w hwX v hv' hvw.symm h.symm
      · have hv' : v ∈ S ∩ Z := (mem_union.1 hv).resolve_right hvX
        have hw' : w ∈ S ∩ Z := (mem_union.1 hw).resolve_right hwX
        simp only [hc₂, hvX, hwX, ↓reduceIte]
        exact hcS.2 v (mem_inter.1 hv').1 w (mem_inter.1 hw').1 hvw
    · rw [hsd2]
      have h1 : S₂.card ≤ (S ∩ Z).card + X.card := card_union_le _ _
      have h2 : k * S₂.card ≤ k * (S ∩ Z).card + k * X.card := by
        rw [← mul_add]; exact Nat.mul_le_mul_left k h1
      have h3 : k * X.card + k ≤ k * k := by
        calc k * X.card + k = k * (X.card + 1) := by ring
          _ ≤ k * k := Nat.mul_le_mul_left k hXk
      calc k * S₂.card + ∑ v ∈ Z \ S, (F v).card ≤ k * k + k * k := by omega
        _ = 2 * k * k := by ring
    · intro v hv
      rw [hsd2] at hv
      have hvU : v ∈ U \ S := by rw [hUS]; exact mem_union_right _ hv
      have := hsmall v hvU
      omega
  obtain ⟨d₂, hd₂⟩ : ∃ d, Respects G N (X ∪ Z) S₂ c₂ F d := by
    by_contra h
    push_neg at h
    exact hXZext ⟨S₂, c₂, F, hV₂, h⟩
  obtain ⟨hd₂col, hd₂S, hd₂F⟩ := hd₂
  have hd₂X : ∀ x ∈ X, d₂ x = d₁ x := by
    intro x hx
    rw [hd₂S x (mem_union_right _ hx)]
    simp [hc₂, hx]
  -- Step 3: glue
  refine ⟨fun v => if v ∈ X ∪ Y then d₁ v else d₂ v, ⟨fun v hv => ?_, fun v hv w hw hvw => ?_⟩,
    fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : v ∈ X ∪ Y
    · simp only [h, ↓reduceIte]; exact hd₁col.1 v h
    · simp only [h, ↓reduceIte]
      have hvZ : v ∈ Z := by
        rw [hU] at hv; rcases mem_union.1 hv with h' | h'
        · exact absurd h' h
        · exact h'
      exact hd₂col.1 v (mem_union_right _ hvZ)
  · have hZ : ∀ u ∈ U, u ∉ X ∪ Y → u ∈ Z := by
      intro u hu h
      rw [hU] at hu
      rcases mem_union.1 hu with h' | h'
      · exact absurd h' h
      · exact h'
    by_cases hv1 : v ∈ X ∪ Y <;> by_cases hw1 : w ∈ X ∪ Y
    · simp only [hv1, hw1, ↓reduceIte]; exact hd₁col.2 v hv1 w hw1 hvw
    · have hwZ := hZ w hw hw1
      simp only [hv1, hw1, ↓reduceIte]
      rcases mem_union.1 hv1 with hvX | hvY
      · rw [← hd₂X v hvX]
        exact hd₂col.2 v (mem_union_left _ hvX) w (mem_union_right _ hwZ) hvw
      · exact absurd hvw (hnoedge v hvY w hwZ)
    · have hvZ := hZ v hv hv1
      simp only [hv1, hw1, ↓reduceIte]
      rcases mem_union.1 hw1 with hwX | hwY
      · rw [← hd₂X w hwX]
        exact hd₂col.2 v (mem_union_right _ hvZ) w (mem_union_left _ hwX) hvw
      · exact absurd hvw.symm (hnoedge w hwY v hvZ)
    · simp only [hv1, hw1, ↓reduceIte]
      exact hd₂col.2 v (mem_union_right _ (hZ v hv hv1)) w (mem_union_right _ (hZ w hw hw1)) hvw
  · by_cases h : v ∈ X ∪ Y
    · simp only [h, ↓reduceIte]; exact hd₁S v (mem_inter.2 ⟨hv, h⟩)
    · simp only [h, ↓reduceIte]
      have hvU := hSU hv
      have hvZ : v ∈ Z := by
        rw [hU] at hvU; rcases mem_union.1 hvU with h' | h'
        · exact absurd h' h
        · exact h'
      have hvX : v ∉ X := fun hx => h (mem_union_left _ hx)
      rw [hd₂S v (mem_union_left _ (mem_inter.2 ⟨hv, hvZ⟩))]
      simp [hc₂, hvX]
  · rw [hUS] at hv
    by_cases h : v ∈ X ∪ Y
    · simp only [h, ↓reduceIte]
      have hv' : v ∈ (X ∪ Y) \ S := by
        rcases mem_union.1 hv with h' | h'
        · exact h'
        · exact mem_sdiff.2 ⟨h, (mem_sdiff.1 h').2⟩
      have := hd₁F v (by rw [hsd1]; exact hv')
      exact fun h' => this (mem_union_left _ h')
    · simp only [h, ↓reduceIte]
      have hv' : v ∈ Z \ S := by
        rcases mem_union.1 hv with h' | h'
        · exact absurd (mem_sdiff.1 h').1 h
        · exact h'
      exact hd₂F v (by rw [hsd2]; exact hv')

/-- **Girão–Narayanan, Claim 3.1.** In a minimal inextensible `U` with a witnessing template
whose lists have fewer than `k` colours, deleting any set `X` of fewer than `k` vertices leaves
`G[U ∖ X]` connected (provided `|U| > k`). -/
theorem connected_of_minimal {G : SimpleGraph V} {k N : ℕ} {U S : Finset V} {c : V → ℕ}
    {F : V → Finset ℕ} (hV : Valid G k N U S c F) (hR : ∀ d, ¬ Respects G N U S c F d)
    (hsmall : ∀ v ∈ U \ S, (F v).card < k) (hmin : ∀ W ⊂ U, ¬ Inextensible G k N W)
    (hUk : k < U.card) (X : Finset V) (hXU : X ⊆ U) (hXk : X.card < k) :
    (G.induce ((U \ X : Finset V) : Set V)).Connected := by
  set W := U \ X with hW
  have hWne : W.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [hW, sdiff_eq_empty_iff_subset] at h
    have := card_le_card h
    omega
  haveI : Nonempty (W : Set V) := ⟨⟨_, Finset.mem_coe.2 hWne.choose_spec⟩⟩
  by_contra hc
  have hpre : ¬ (G.induce (W : Set V)).Preconnected := fun hp => hc ⟨hp⟩
  simp only [Preconnected, not_forall] at hpre
  obtain ⟨a, b, hab⟩ := hpre
  set Y := W.filter (fun w => ∃ hw : w ∈ (W : Set V), (G.induce (W : Set V)).Reachable a ⟨w, hw⟩)
    with hY
  set Z := W \ Y with hZ
  have haY : a.1 ∈ Y := mem_filter.2 ⟨Finset.mem_coe.1 a.2, a.2, Reachable.refl _⟩
  have hbZ : b.1 ∈ Z := by
    refine mem_sdiff.2 ⟨Finset.mem_coe.1 b.2, fun h => hab ?_⟩
    obtain ⟨-, hw, hr⟩ := mem_filter.1 h
    exact hr
  have hnoedge : ∀ y ∈ Y, ∀ z ∈ Z, ¬ G.Adj y z := by
    intro y hy z hz hyz
    obtain ⟨hyW, hyW', hr⟩ := mem_filter.1 hy
    have hzW := (mem_sdiff.1 hz).1
    apply (mem_sdiff.1 hz).2
    refine mem_filter.2 ⟨hzW, Finset.mem_coe.2 hzW, hr.trans ?_⟩
    exact Adj.reachable (show (G.induce (W : Set V)).Adj ⟨y, hyW'⟩ ⟨z, Finset.mem_coe.2 hzW⟩
      from hyz)
  have hYW : Y ⊆ W := filter_subset _ _
  have hZW : Z ⊆ W := sdiff_subset
  have hXW : Disjoint X W := disjoint_sdiff
  have hXY : Disjoint X Y := disjoint_of_subset_right hYW hXW
  have hXZ : Disjoint X Z := disjoint_of_subset_right hZW hXW
  have hYZ : Disjoint Y Z := disjoint_sdiff
  have hU : U = X ∪ Y ∪ Z := by
    ext v
    simp only [hZ, hW, mem_union, mem_sdiff]
    constructor
    · intro hv; by_cases hvX : v ∈ X
      · tauto
      · by_cases hvY : v ∈ Y <;> tauto
    · rintro ((h | h) | h)
      · exact hXU h
      · exact (mem_sdiff.1 (hYW h)).1
      · exact h.1.1
  have hU' : U = X ∪ Z ∪ Y := by rw [hU]; ext v; simp only [mem_union]; tauto
  have hXYs : X ∪ Y ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (by rw [hU]; exact subset_union_left)]
    refine ⟨b.1, by rw [hU]; exact mem_union_right _ hbZ, ?_⟩
    rintro h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hXZ h hbZ
    · exact disjoint_left.1 hYZ h hbZ
  have hXZs : X ∪ Z ⊂ U := by
    rw [Finset.ssubset_iff_of_subset (by rw [hU']; exact subset_union_left)]
    refine ⟨a.1, by rw [hU]; exact mem_union_left _ (mem_union_right _ haY), ?_⟩
    rintro h
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 hXY h haY
    · exact disjoint_left.1 hYZ haY h
  -- one of the two sides has template degree at most `k²`
  have hdeg := hV.2.2.1
  have hcS : (S ∩ Y).card + (S ∩ Z).card ≤ S.card := by
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hYZ))]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  have hsS : ∑ v ∈ Y \ S, (F v).card + ∑ v ∈ Z \ S, (F v).card ≤ ∑ v ∈ U \ S, (F v).card := by
    rw [← sum_union (disjoint_of_subset_left sdiff_subset
      (disjoint_of_subset_right sdiff_subset hYZ))]
    refine sum_le_sum_of_subset (union_subset ?_ ?_)
    · exact sdiff_subset_sdiff (by rw [hU]; intro v hv; simp [hv]) subset_rfl
    · exact sdiff_subset_sdiff (by rw [hU]; exact subset_union_right) subset_rfl
  have hkS : k * (S ∩ Y).card + k * (S ∩ Z).card ≤ k * S.card := by
    rw [← mul_add]; exact Nat.mul_le_mul_left k hcS
  rcases le_total (k * (S ∩ Z).card + ∑ v ∈ Z \ S, (F v).card) (k * k) with hZk | hZk
  · obtain ⟨d, hd⟩ := glue hV hsmall X Y Z hU hXY hXZ hYZ hXk hnoedge hZk
      (hmin _ hXYs) (hmin _ hXZs)
    exact hR d hd
  · have hYk : k * (S ∩ Y).card + ∑ v ∈ Y \ S, (F v).card ≤ k * k := by
      have : 2 * k * k = k * k + k * k := by ring
      omega
    obtain ⟨d, hd⟩ := glue hV hsmall X Z Y hU' hXZ hXY hYZ.symm hXk
      (fun z hz y hy h => hnoedge y hy z hz h.symm) hYk (hmin _ hXZs) (hmin _ hXYs)
    exact hR d hd

end GiraoNarayanan
