/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import GiraoNarayananLib.Coloring

/-!
# Girão–Narayanan: templates and the colouring claims

Girão and Narayanan (*Subgraphs of large connectivity and chromatic number*, BLMS 2022) work
with a palette of `N` colours and a parameter `k ≥ 1`. On a vertex set `U`, a *template* consists
of a precoloured set `S ⊆ U` (a proper colouring `c` of `G[S]`) and lists `F v` of forbidden
colours for `v ∈ U ∖ S`; its *degree* is `k |S| + Σ_{v ∈ U ∖ S} |F v|`. A template is *valid*
if its degree is at most `2k²` and every list has at most `2k` colours. `U` is *inextensible* if
some valid template on `U` has no respecting proper colouring of `G[U]`.

* `inextensible_univ` (their Lemma 2.1): if `G` is not `N`-colourable, `V` is inextensible.
* `exists_small_lists` (their Lemma 2.2): if `N > 4k`, an inextensible `U` has a witnessing
  template with all lists of size `< k`.
* `exists_group_col`: the greedy colouring of their Claim 3.2, phrased as an induction that
  colours one *group* (an independent set of weight at most `2k`, either a whole colour class or of
  weight at least `k`) at a time.
* `not_colOn_of_witness` (their Claim 3.2, with general `N`): if `q + 6k ≤ N`, then `G[U]` is
  not `q`-colourable. With `N = χ(G) - 1` this gives `χ(G[U]) ≥ χ(G) - 6k`, the form used by
  Delcourt–Postle (Theorem 5.1).
* `lt_card_of_witness`: if `5k ≤ N`, then `|U| > k` (the case of a complete graph in Claim 3.1).
-/

@[expose] public section

open SimpleGraph Finset

namespace GiraoNarayanan

open Classical

variable {V : Type*}

/-- A valid template `(S, c, F)` on `U`: `S ⊆ U`, `c` properly colours `G[S]` with `N` colours,
the degree `k |S| + Σ_{v ∈ U ∖ S} |F v|` is at most `2k²` and every list has at most `2k`
colours. -/
def Valid (G : SimpleGraph V) (k N : ℕ) (U S : Finset V) (c : V → ℕ) (F : V → Finset ℕ) :
    Prop :=
  S ⊆ U ∧ ColOn G S N c ∧ k * S.card + ∑ v ∈ U \ S, (F v).card ≤ 2 * k * k ∧
    ∀ v ∈ U \ S, (F v).card ≤ 2 * k

/-- `d` is a proper `N`-colouring of `G[U]` respecting the template `(S, c, F)`. -/
def Respects (G : SimpleGraph V) (N : ℕ) (U S : Finset V) (c : V → ℕ) (F : V → Finset ℕ)
    (d : V → ℕ) : Prop :=
  ColOn G U N d ∧ (∀ v ∈ S, d v = c v) ∧ ∀ v ∈ U \ S, d v ∉ F v

/-- `U` is inextensible: some valid template on `U` has no respecting colouring. -/
def Inextensible (G : SimpleGraph V) (k N : ℕ) (U : Finset V) : Prop :=
  ∃ S c F, Valid G k N U S c F ∧ ∀ d, ¬ Respects G N U S c F d

/-- **Girão–Narayanan, Lemma 2.1.** -/
theorem inextensible_univ [Fintype V] {G : SimpleGraph V} {k N : ℕ} (h : ¬ G.Colorable N) :
    Inextensible G k N univ := by
  refine ⟨∅, fun _ => 0, fun _ => ∅, ⟨empty_subset _, colOn_empty _ _ _, by simp, by simp⟩, ?_⟩
  rintro d ⟨hd, -, -⟩
  exact h (colorable_of_colOn_univ hd)

theorem card_le_of_valid {G : SimpleGraph V} {k N : ℕ} {U S : Finset V} {c : V → ℕ}
    {F : V → Finset ℕ} (hk : 1 ≤ k) (hV : Valid G k N U S c F) : S.card ≤ 2 * k := by
  obtain ⟨-, -, hdeg, -⟩ := hV
  have : k * S.card ≤ k * (2 * k) := by
    calc k * S.card ≤ 2 * k * k := by omega
      _ = k * (2 * k) := by ring
  exact Nat.le_of_mul_le_mul_left this hk

/-- Lemma 2.2, by induction on `|U ∖ S|`. -/
theorem small_lists_aux {G : SimpleGraph V} {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * k < N)
    {U : Finset V} : ∀ n, ∀ S c F, (U \ S).card = n → Valid G k N U S c F →
      (∀ d, ¬ Respects G N U S c F d) →
      ∃ S c F, Valid G k N U S c F ∧ (∀ d, ¬ Respects G N U S c F d) ∧
        ∀ v ∈ U \ S, (F v).card < k := by
  intro n
  induction n with
  | zero =>
    intro S c F hn hV hR
    refine ⟨S, c, F, hV, hR, fun v hv => ?_⟩
    have := card_pos.2 ⟨v, hv⟩
    omega
  | succ n ih =>
    intro S c F hn hV hR
    by_cases hall : ∀ v ∈ U \ S, (F v).card < k
    · exact ⟨S, c, F, hV, hR, hall⟩
    push_neg at hall
    obtain ⟨v, hv, hFv⟩ := hall
    have hS2 := card_le_of_valid hk hV
    obtain ⟨hSU, hcS, hdeg, hlist⟩ := hV
    obtain ⟨col, hcolN, hcol⟩ := exists_mem_notMem_of_card_lt_card
      (s := S.image c ∪ F v) (t := range N) (by
        rw [card_range]
        calc (S.image c ∪ F v).card ≤ (S.image c).card + (F v).card := card_union_le _ _
          _ ≤ S.card + 2 * k := add_le_add card_image_le (hlist v hv)
          _ < N := by omega)
    rw [mem_union, not_or] at hcol
    have hvU := (mem_sdiff.1 hv).1
    have hvS := (mem_sdiff.1 hv).2
    have hcolN' : col < N := mem_range.1 hcolN
    have hsd : U \ insert v S = (U \ S).erase v := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    have hsum : ∑ x ∈ (U \ S).erase v, (F x).card + (F v).card = ∑ x ∈ U \ S, (F x).card :=
      sum_erase_add _ _ hv
    apply ih (insert v S) (fun x => if x = v then col else c x) F
    · rw [hsd, card_erase_of_mem hv, hn]; rfl
    · refine ⟨insert_subset hvU hSU, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, ?_, ?_⟩
      · by_cases hxv : x = v
        · simp only [hxv, ↓reduceIte]; exact hcolN'
        · simp only [hxv, ↓reduceIte]
          exact hcS.1 x ((mem_insert.1 hx).resolve_left hxv)
      · by_cases hxv : x = v
        · have hyv : y ≠ v := fun h => hxy.ne (hxv.trans h.symm)
          have hyS : y ∈ S := (mem_insert.1 hy).resolve_left hyv
          simp only [hxv, hyv, ↓reduceIte]
          exact fun h => hcol.1 (mem_image.2 ⟨y, hyS, h.symm⟩)
        · by_cases hyv : y = v
          · have hxS : x ∈ S := (mem_insert.1 hx).resolve_left hxv
            simp only [hxv, hyv, ↓reduceIte]
            exact fun h => hcol.1 (mem_image.2 ⟨x, hxS, h⟩)
          · simp only [hxv, hyv, ↓reduceIte]
            exact hcS.2 x ((mem_insert.1 hx).resolve_left hxv) y
              ((mem_insert.1 hy).resolve_left hyv) hxy
      · rw [hsd, card_insert_of_notMem hvS, mul_add, mul_one]
        omega
      · intro x hx
        rw [hsd] at hx
        exact hlist x (mem_of_mem_erase hx)
    · intro d hd
      apply hR d
      obtain ⟨h1, h2, h3⟩ := hd
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
      · have hxv : x ≠ v := fun h => hvS (h ▸ hx)
        have := h2 x (mem_insert_of_mem hx)
        simpa [hxv] using this
      · by_cases hxv : x = v
        · subst hxv
          have := h2 x (mem_insert_self _ _)
          simp only [↓reduceIte] at this
          rw [this]; exact hcol.2
        · exact h3 x (by rw [hsd]; exact mem_erase.2 ⟨hxv, hx⟩)

/-- **Girão–Narayanan, Lemma 2.2.** If `N > 4k`, an inextensible set has a witnessing template
whose lists all have fewer than `k` colours. -/
theorem exists_small_lists {G : SimpleGraph V} {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * k < N)
    {U : Finset V} (h : Inextensible G k N U) :
    ∃ S c F, Valid G k N U S c F ∧ (∀ d, ¬ Respects G N U S c F d) ∧
      ∀ v ∈ U \ S, (F v).card < k := by
  obtain ⟨S, c, F, hV, hR⟩ := h
  exact small_lists_aux hk hN _ S c F rfl hV hR

/-- A set of elements of weight `< k` and total weight `≥ k` has a subset of total weight in
`[k, 2k]`. -/
theorem exists_sub_weight (f : V → ℕ) (k : ℕ) :
    ∀ A : Finset V, (∀ a ∈ A, f a < k) → k ≤ ∑ a ∈ A, f a →
      ∃ B ⊆ A, k ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ 2 * k := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hf hk
    by_cases h2 : ∑ a ∈ A, f a ≤ 2 * k
    · exact ⟨A, subset_rfl, hk, h2⟩
    push_neg at h2
    obtain ⟨a, ha⟩ : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with h | h
      · subst h; simp at h2
      · exact h
    have hsum : ∑ x ∈ A.erase a, f x + f a = ∑ x ∈ A, f x := sum_erase_add A f ha
    have hfa := hf a ha
    obtain ⟨B, hB, h1, h2'⟩ := ih (A.erase a) (erase_ssubset ha)
      (fun b hb => hf b (mem_of_mem_erase hb)) (by omega)
    exact ⟨B, hB.trans (erase_subset _ _), h1, h2'⟩

/-- **The greedy colouring of Girão–Narayanan, Claim 3.2.** Let `e` properly colour `G[R]`, let
all lists `F v` (`v ∈ R`) have fewer than `k` colours and let `Fb` be a set of at most `b`
colours. If `k · |e(R)| + Σ_{v ∈ R} |F v| + k (b + 2k) ≤ k |P|`, then `G[R]` has a proper
colouring with colours from `P` avoiding `Fb` and every list. -/
theorem exists_group_col (G : SimpleGraph V) (k b : ℕ) (hk : 1 ≤ k) (Fb : Finset ℕ)
    (hFb : Fb.card ≤ b) (F : V → Finset ℕ) (e : V → ℕ) :
    ∀ R : Finset V, ∀ P : Finset ℕ, (∀ v ∈ R, (F v).card < k) →
      (∀ x ∈ R, ∀ y ∈ R, G.Adj x y → e x ≠ e y) →
      k * (R.image e).card + ∑ v ∈ R, (F v).card + k * (b + 2 * k) ≤ k * P.card →
      ∃ col : V → ℕ, (∀ v ∈ R, col v ∈ P ∧ col v ∉ Fb ∧ col v ∉ F v) ∧
        ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → col x ≠ col y := by
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    intro P hF he hcount
    rcases R.eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
    · subst h0
      exact ⟨fun _ => 0, by simp, by simp⟩
    set K := R.filter (fun x => e x = e v0) with hK
    have hv0K : v0 ∈ K := mem_filter.2 ⟨hv0, rfl⟩
    have hKR : K ⊆ R := filter_subset _ _
    -- the group `g`: the whole class, or a part of weight in `[k, 2k]`
    obtain ⟨g, hgK, hgne, hgw, hgcase⟩ : ∃ g ⊆ K, g.Nonempty ∧
        ∑ v ∈ g, (F v).card ≤ 2 * k ∧ (g = K ∨ k ≤ ∑ v ∈ g, (F v).card) := by
      by_cases hw : ∑ v ∈ K, (F v).card ≤ 2 * k
      · exact ⟨K, subset_rfl, ⟨v0, hv0K⟩, hw, Or.inl rfl⟩
      · push_neg at hw
        obtain ⟨B, hB, h1, h2⟩ := exists_sub_weight (fun v => (F v).card) k K
          (fun v hv => hF v (hKR hv)) (by omega)
        refine ⟨B, hB, ?_, h2, Or.inr h1⟩
        rcases B.eq_empty_or_nonempty with h | h
        · subst h; simp at h1; omega
        · exact h
    have hgR : g ⊆ R := hgK.trans hKR
    have himg : 1 ≤ (R.image e).card := card_pos.2 ⟨e v0, mem_image_of_mem e hv0⟩
    have hP : b + 2 * k < P.card := by
      have h1 : k ≤ k * (R.image e).card := Nat.le_mul_of_pos_right k himg
      have : k * (1 + b + 2 * k) ≤ k * P.card := by
        calc k * (1 + b + 2 * k) = k + k * (b + 2 * k) := by ring
          _ ≤ k * P.card := by omega
      have := Nat.le_of_mul_le_mul_left this hk
      omega
    obtain ⟨col, hcolP, hcol⟩ := exists_mem_notMem_of_card_lt_card
      (s := Fb ∪ g.biUnion F) (t := P) (by
        calc (Fb ∪ g.biUnion F).card ≤ Fb.card + (g.biUnion F).card := card_union_le _ _
          _ ≤ b + ∑ v ∈ g, (F v).card := add_le_add hFb card_biUnion_le
          _ ≤ b + 2 * k := by omega
          _ < P.card := hP)
    rw [mem_union, not_or] at hcol
    have hsum : ∑ v ∈ R \ g, (F v).card + ∑ v ∈ g, (F v).card = ∑ v ∈ R, (F v).card :=
      sum_sdiff hgR
    have hpot : k * ((R \ g).image e).card + ∑ v ∈ R \ g, (F v).card + k ≤
        k * (R.image e).card + ∑ v ∈ R, (F v).card := by
      rcases hgcase with hgeq | hgk
      · have hsub : (R \ g).image e ⊆ (R.image e).erase (e v0) := by
          intro i hi
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
          rw [mem_sdiff] at hx
          refine mem_erase.2 ⟨fun h => hx.2 ?_, mem_image_of_mem e hx.1⟩
          rw [hgeq]
          exact mem_filter.2 ⟨hx.1, h⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_image_of_mem e hv0)] at h1
        have h2 : k * ((R \ g).image e).card + k ≤ k * (R.image e).card := by
          have : ((R \ g).image e).card + 1 ≤ (R.image e).card := by omega
          calc k * ((R \ g).image e).card + k = k * (((R \ g).image e).card + 1) := by ring
            _ ≤ k * (R.image e).card := Nat.mul_le_mul_left k this
        omega
      · have h1 : k * ((R \ g).image e).card ≤ k * (R.image e).card :=
          Nat.mul_le_mul_left k (card_le_card (image_subset_image sdiff_subset))
        omega
    have hcolP' : (P.erase col).card + 1 = P.card := card_erase_add_one hcolP
    have hPk : k * (P.erase col).card + k = k * P.card := by
      rw [← hcolP']; ring
    obtain ⟨col', hcol'1, hcol'2⟩ := ih (R \ g) (sdiff_ssubset hgR hgne) (P.erase col)
      (fun v hv => hF v (mem_sdiff.1 hv).1)
      (fun x hx y hy => he x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1)
      (by omega)
    refine ⟨fun v => if v ∈ g then col else col' v, ?_, ?_⟩
    · intro v hv
      by_cases hvg : v ∈ g
      · simp only [hvg, ↓reduceIte]
        exact ⟨hcolP, hcol.1, fun h => hcol.2 (mem_biUnion.2 ⟨v, hvg, h⟩)⟩
      · simp only [hvg, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := hcol'1 v (mem_sdiff.2 ⟨hv, hvg⟩)
        exact ⟨mem_of_mem_erase h1, h2, h3⟩
    · intro x hx y hy hxy
      by_cases hxg : x ∈ g <;> by_cases hyg : y ∈ g
      · exfalso
        have hx' := (mem_filter.1 (hgK hxg)).2
        have hy' := (mem_filter.1 (hgK hyg)).2
        exact he x hx y hy hxy (hx'.trans hy'.symm)
      · simp only [hxg, hyg, ↓reduceIte]
        have := (hcol'1 y (mem_sdiff.2 ⟨hy, hyg⟩)).1
        exact fun h => (ne_of_mem_erase this) h.symm
      · simp only [hxg, hyg, ↓reduceIte]
        have := (hcol'1 x (mem_sdiff.2 ⟨hx, hxg⟩)).1
        exact ne_of_mem_erase this
      · simp only [hxg, hyg, ↓reduceIte]
        exact hcol'2 x (mem_sdiff.2 ⟨hx, hxg⟩) y (mem_sdiff.2 ⟨hy, hyg⟩) hxy

/-- A colouring of the free vertices avoiding the precolours and the lists completes the
template to a respecting colouring. -/
theorem respects_of_col {G : SimpleGraph V} {k N : ℕ} {U S : Finset V} {c : V → ℕ}
    {F : V → Finset ℕ} (hV : Valid G k N U S c F) (col : V → ℕ)
    (h1 : ∀ v ∈ U \ S, col v ∈ range N ∧ col v ∉ S.image c ∧ col v ∉ F v)
    (h2 : ∀ x ∈ U \ S, ∀ y ∈ U \ S, G.Adj x y → col x ≠ col y) :
    Respects G N U S c F (fun v => if v ∈ S then c v else col v) := by
  obtain ⟨hSU, hcS, -, -⟩ := hV
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩, fun x hx => by simp [hx], fun x hx => ?_⟩
  · by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte]; exact hcS.1 x hxS
    · simp only [hxS, ↓reduceIte]; exact mem_range.1 (h1 x (mem_sdiff.2 ⟨hx, hxS⟩)).1
  · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp only [hxS, hyS, ↓reduceIte]; exact hcS.2 x hxS y hyS hxy
    · simp only [hxS, hyS, ↓reduceIte]
      intro h; exact (h1 y (mem_sdiff.2 ⟨hy, hyS⟩)).2.1 (mem_image.2 ⟨x, hxS, h⟩)
    · simp only [hxS, hyS, ↓reduceIte]
      intro h; exact (h1 x (mem_sdiff.2 ⟨hx, hxS⟩)).2.1 (mem_image.2 ⟨y, hyS, h.symm⟩)
    · simp only [hxS, hyS, ↓reduceIte]
      exact h2 x (mem_sdiff.2 ⟨hx, hxS⟩) y (mem_sdiff.2 ⟨hy, hyS⟩) hxy
  · have hxS := (mem_sdiff.1 hx).2
    simp only [hxS, ↓reduceIte]
    exact (h1 x hx).2.2

/-- **Girão–Narayanan, Claim 3.2** (general palette): if `(S, c, F)` witnesses that `U` is
inextensible, its lists have fewer than `k` colours and `q + 6k ≤ N`, then `G[U]` is not
`q`-colourable. -/
theorem not_colOn_of_witness {G : SimpleGraph V} {k N q : ℕ} {U S : Finset V} {c : V → ℕ}
    {F : V → Finset ℕ} (hk : 1 ≤ k) (hV : Valid G k N U S c F)
    (hR : ∀ d, ¬ Respects G N U S c F d) (hsmall : ∀ v ∈ U \ S, (F v).card < k)
    (hq : q + 6 * k ≤ N) (e : V → ℕ) : ¬ ColOn G U q e := by
  intro he
  have hS2 := card_le_of_valid hk hV
  have hdeg := hV.2.2.1
  have hsumF : ∑ v ∈ U \ S, (F v).card ≤ 2 * k * k := by omega
  have himg : ((U \ S).image e).card ≤ q := by
    calc ((U \ S).image e).card ≤ (range q).card := card_le_card (fun i hi => by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
          exact mem_range.2 (he.1 x (mem_sdiff.1 hx).1))
      _ = q := card_range q
  have h1 : k * ((U \ S).image e).card ≤ k * q := Nat.mul_le_mul_left k himg
  have h6 : k * q + k * (6 * k) ≤ k * N := by
    rw [← mul_add]; exact Nat.mul_le_mul_left k hq
  obtain ⟨col, h1', h2'⟩ := exists_group_col G k (2 * k) hk (S.image c)
    (card_image_le.trans hS2) F e (U \ S) (range N) hsmall
    (fun x hx y hy hxy => he.2 x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1 hxy) (by
      rw [card_range]
      calc k * ((U \ S).image e).card + ∑ v ∈ U \ S, (F v).card + k * (2 * k + 2 * k)
          ≤ k * q + 2 * k * k + k * (2 * k + 2 * k) := by omega
        _ = k * q + k * (6 * k) := by ring
        _ ≤ k * N := h6)
  exact hR _ (respects_of_col hV col h1' h2')

/-- A witnessing set has more than `k` vertices when `5k ≤ N` (greedy colouring of a set of at
most `k` vertices). -/
theorem lt_card_of_witness [Fintype V] {G : SimpleGraph V} {k N : ℕ} {U S : Finset V}
    {c : V → ℕ} {F : V → Finset ℕ} (hk : 1 ≤ k) (hV : Valid G k N U S c F)
    (hR : ∀ d, ¬ Respects G N U S c F d) (hsmall : ∀ v ∈ U \ S, (F v).card < k)
    (hN : 5 * k ≤ N) : k < U.card := by
  by_contra hU
  push_neg at hU
  have hdeg := hV.2.2.1
  let e : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have he : ∀ x y, e x = e y → x = y := fun x y h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  have himg : ((U \ S).image e).card ≤ k :=
    card_image_le.trans ((card_le_card sdiff_subset).trans hU)
  have h1 : k * ((U \ S).image e).card ≤ k * k := Nat.mul_le_mul_left k himg
  have h5 : k * (5 * k) ≤ k * N := Nat.mul_le_mul_left k hN
  obtain ⟨col, h1', h2'⟩ := exists_group_col G k S.card hk (S.image c) card_image_le F e
    (U \ S) (range N) hsmall (fun x _ y _ hxy h => hxy.ne (he x y h)) (by
      rw [card_range]
      have e1 : k * (S.card + 2 * k) = k * S.card + k * (2 * k) := by ring
      rw [e1]
      calc k * ((U \ S).image e).card + ∑ v ∈ U \ S, (F v).card + (k * S.card + k * (2 * k))
          ≤ k * k + 2 * k * k + k * (2 * k) := by omega
        _ = k * (5 * k) := by ring
        _ ≤ k * N := h5)
  exact hR _ (respects_of_col hV col h1' h2')

end GiraoNarayanan
