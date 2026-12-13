/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Colourings of induced subgraphs as functions on the vertex type

`ColOn G W m c`: the function `c : V → ℕ` properly colours `G[W]` with the colours
`0, …, m - 1`. Working with functions on `V` (instead of colourings of the subtype `↥W`) makes it
easy to restrict, glue and compare colourings of different induced subgraphs.
-/

@[expose] public section

open SimpleGraph Finset

namespace GiraoNarayanan

open Classical

variable {V : Type*}

/-- `c` is a proper colouring of `G[W]` with the colours `0, …, m - 1`. -/
def ColOn (G : SimpleGraph V) (W : Finset V) (m : ℕ) (c : V → ℕ) : Prop :=
  (∀ x ∈ W, c x < m) ∧ ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → c x ≠ c y

theorem ColOn.mono {G : SimpleGraph V} {W W' : Finset V} {m : ℕ} {c : V → ℕ}
    (h : ColOn G W m c) (hW : W' ⊆ W) : ColOn G W' m c :=
  ⟨fun x hx => h.1 x (hW hx), fun x hx y hy => h.2 x (hW hx) y (hW hy)⟩

theorem colOn_empty (G : SimpleGraph V) (m : ℕ) (c : V → ℕ) : ColOn G ∅ m c :=
  ⟨by simp, by simp⟩

theorem exists_colOn_of_colorable {G : SimpleGraph V} {W : Finset V} {m : ℕ}
    (h : (G.induce (W : Set V)).Colorable m) : ∃ c, ColOn G W m c := by
  obtain ⟨col⟩ := h
  refine ⟨fun x => if hx : x ∈ W then (col ⟨x, by simpa using hx⟩ : ℕ) else 0, ?_, ?_⟩
  · intro x hx
    simp only [hx, ↓reduceDIte]
    exact (col _).2
  · intro x hx y hy hxy heq
    simp only [hx, hy, ↓reduceDIte] at heq
    exact col.valid (show (G.induce (W : Set V)).Adj ⟨x, by simpa using hx⟩
      ⟨y, by simpa using hy⟩ from hxy) (Fin.ext heq)

theorem colorable_of_colOn {G : SimpleGraph V} {W : Finset V} {m : ℕ} {c : V → ℕ}
    (h : ColOn G W m c) : (G.induce (W : Set V)).Colorable m :=
  ⟨Coloring.mk (fun x => ⟨c x.1, h.1 x.1 (Finset.mem_coe.1 x.2)⟩)
    (fun {x y} hxy heq => h.2 x.1 (Finset.mem_coe.1 x.2) y.1 (Finset.mem_coe.1 y.2) hxy
      (congrArg Fin.val heq))⟩

theorem colorable_of_colOn_univ [Fintype V] {G : SimpleGraph V} {m : ℕ} {c : V → ℕ}
    (h : ColOn G univ m c) : G.Colorable m :=
  ⟨Coloring.mk (fun x => ⟨c x, h.1 x (mem_univ x)⟩)
    (fun {x y} hxy heq => h.2 x (mem_univ _) y (mem_univ _) hxy (congrArg Fin.val heq))⟩

theorem colOn_univ_of_colorable [Fintype V] {G : SimpleGraph V} {m : ℕ} (h : G.Colorable m) :
    ∃ c, ColOn G univ m c := by
  obtain ⟨col⟩ := h
  exact ⟨fun x => col x, fun x _ => (col x).2,
    fun x _ y _ hxy heq => col.valid hxy (Fin.ext heq)⟩

/-- `χ(G[A ∪ B]) ≤ χ(G[A]) + χ(G[B])`. -/
theorem colOn_union [DecidableEq V] {G : SimpleGraph V} {A B : Finset V} {a b : ℕ}
    {c₁ c₂ : V → ℕ} (h₁ : ColOn G A a c₁) (h₂ : ColOn G B b c₂) :
    ColOn G (A ∪ B) (a + b) (fun x => if x ∈ A then c₁ x else a + c₂ x) := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte]; have := h₁.1 x hxA; omega
    · have hxB : x ∈ B := (mem_union.1 hx).resolve_left hxA
      simp only [hxA, ↓reduceIte]; have := h₂.1 x hxB; omega
  · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [hxA, hyA, ↓reduceIte]; exact h₁.2 x hxA y hyA hxy
    · simp only [hxA, hyA, ↓reduceIte]; have := h₁.1 x hxA; omega
    · simp only [hxA, hyA, ↓reduceIte]; have := h₁.1 y hyA; omega
    · have hxB : x ∈ B := (mem_union.1 hx).resolve_left hxA
      have hyB : y ∈ B := (mem_union.1 hy).resolve_left hyA
      simp only [hxA, hyA, ↓reduceIte]
      have := h₂.2 x hxB y hyB hxy
      omega

end GiraoNarayanan
