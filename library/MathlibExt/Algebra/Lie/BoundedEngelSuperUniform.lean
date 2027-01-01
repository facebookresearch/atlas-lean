/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import MathlibExt.Algebra.Lie.BoundedEngelEnvelope

/-!
# A uniform bound for words in homogeneous letters

Split each letter into its even and odd coordinates in a product of algebras. A bound for
words in this finite set of parts then controls words in each coordinate algebra at once.
-/

namespace LieAlgebra.BoundedEngel.Internal

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

variable {K : Type} [Field K]

/- A product of sums of two letters vanishes once all words of a fixed length do. -/
private theorem split_words {R : Type} [Ring R] {ι : Type} {k : ℕ}
    (e o : ι → R) (gd : ι × Bool → R) (he : ∀ i, gd (i, true) = e i)
    (ho : ∀ i, gd (i, false) = o i)
    (hk : ∀ ys : List (ι × Bool), ys.length = k → (ys.map gd).prod = 0) :
    ∀ xs : List ι, ∀ ys : List (ι × Bool), k ≤ ys.length + xs.length →
      (ys.map gd).prod * (xs.map fun i => e i + o i).prod = 0 := by
  have long : ∀ ys : List (ι × Bool), k ≤ ys.length → (ys.map gd).prod = 0 := by
    intro ys hys
    rw [← List.take_append_drop k ys, List.map_append, List.prod_append,
      hk _ (by rw [List.length_take]; omega), zero_mul]
  intro xs
  induction xs with
  | nil =>
    intro ys hys
    simp only [List.length_nil, add_zero] at hys
    rw [long ys hys, zero_mul]
  | cons i xs ih =>
    intro ys hys
    simp only [List.length_cons] at hys
    simp only [List.map_cons, List.prod_cons]
    rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc, ← he, ← ho]
    have h1 := ih (ys ++ [(i, true)]) (by simp; omega)
    have h2 := ih (ys ++ [(i, false)]) (by simp; omega)
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at h1 h2
    rw [h1, h2, add_zero]

private theorem pad {B : Type} [Ring B] [Algebra K B] (E O : Submodule K B) {s : ℕ}
    (G : Finset B) (hG : G.card ≤ s) (hGs : ∀ x ∈ G, x ∈ E ∨ x ∈ O) :
    ∃ g : Fin s → B, (∀ i, g i ∈ E ∨ g i ∈ O) ∧ ∀ x ∈ G, ∃ i, g i = x := by
  classical
  have hlen : G.toList.length = G.card := Finset.length_toList G
  refine ⟨fun i => if h : (i : ℕ) < G.toList.length then G.toList[(i : ℕ)] else 0, ?_, ?_⟩
  · intro i
    by_cases hi : (i : ℕ) < G.toList.length
    · simp only [hi, ↓reduceDIte]
      exact hGs _ (Finset.mem_toList.mp (List.getElem_mem hi))
    · simp only [hi, ↓reduceDIte]
      exact Or.inl E.zero_mem
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
    exact ⟨⟨j, by omega⟩, by simp only [hj, ↓reduceDIte]⟩

private theorem represent {B ι : Type} (g : ι → B) (G : Finset B) (hc : ∀ x ∈ G, ∃ i, g i = x)
    (ws : List B) (hw : ∀ x ∈ ws, x ∈ G) : ∃ xs : List ι, xs.map g = ws := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    rw [List.forall_mem_cons] at hw
    obtain ⟨i, rfl⟩ := hc w hw.1
    obtain ⟨xs, rfl⟩ := ih hw.2
    exact ⟨i :: xs, rfl⟩

/-- Bounds for finite alphabets in generated algebras give a uniform bound by alphabet size. -/
public theorem marked_bound_of_finite_alphabet (n : ℕ)
    (hNU : ∀ (B : Type) [Ring B] [Algebra K B] (E O : Submodule K B),
      (∀ x ∈ E, ∀ y ∈ E, x * y - y * x ∈ E) →
      (∀ x ∈ E, ∀ y ∈ O, x * y - y * x ∈ O) →
      (∀ x ∈ O, ∀ y ∈ O, x * y + y * x ∈ E) →
      (∀ j : ℕ, ∀ z ∈ LieSubalgebra.lieSpan K (B ⊗[K] ExteriorAlgebra K (Fin j → K))
        ({z | ∃ x ∈ E, z = x ⊗ₜ[K] 1} ∪
         {z | ∃ x ∈ O, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v}), z ^ n = 0) →
      Algebra.adjoin K {x | x ∈ E ∨ x ∈ O} = ⊤ →
      ∀ (ι : Type) [Finite ι] (g : ι → B), (∀ i, g i ∈ E ∨ g i ∈ O) →
        ∃ k : ℕ, ∀ xs : List ι, xs.length = k → (xs.map g).prod = 0) :
    ∀ s : ℕ, ∃ N : ℕ, ∀ (B : Type) [Ring B] [Algebra K B] (E O : Submodule K B),
      (∀ x ∈ E, ∀ y ∈ E, x * y - y * x ∈ E) →
      (∀ x ∈ E, ∀ y ∈ O, x * y - y * x ∈ O) →
      (∀ x ∈ O, ∀ y ∈ O, x * y + y * x ∈ E) →
      (∀ j : ℕ, ∀ z ∈ LieSubalgebra.lieSpan K (B ⊗[K] ExteriorAlgebra K (Fin j → K))
        ({z | ∃ x ∈ E, z = x ⊗ₜ[K] 1} ∪
         {z | ∃ x ∈ O, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v}), z ^ n = 0) →
      ∀ G : Finset B, G.card ≤ s → (∀ x ∈ G, x ∈ E ∨ x ∈ O) →
        ∀ ws : List B, N ≤ ws.length → (∀ x ∈ ws, x ∈ G) → ws.prod = 0 := by
  intro s
  by_contra! hcon
  choose B iR iA E O hee heo hoo henv G hG hGs ws hws hwG hne using hcon
  choose g hg hgc using fun N => pad (E N) (O N) (G N) (hG N) (hGs N)
  classical
  let e : Fin s → ∀ N, B N := fun i N => if g N i ∈ E N then g N i else 0
  let o : Fin s → ∀ N, B N := fun i N => if g N i ∈ E N then 0 else g N i
  let gd : Fin s × Bool → ∀ N, B N := fun p => if p.2 then e p.1 else o p.1
  let ER : Submodule K (∀ N, B N) := Submodule.pi Set.univ E
  let OR : Submodule K (∀ N, B N) := Submodule.pi Set.univ O
  have hgd : ∀ p, gd p ∈ ER ∨ gd p ∈ OR := by
    rintro ⟨i, b⟩
    cases b
    · right
      intro N _
      change (if g N i ∈ E N then 0 else g N i) ∈ O N
      split_ifs with h
      · exact (O N).zero_mem
      · exact (hg N i).resolve_left h
    · left
      intro N _
      change (if g N i ∈ E N then g N i else 0) ∈ E N
      split_ifs with h
      · exact h
      · exact (E N).zero_mem
  let B₀ := Algebra.adjoin K (Set.range gd)
  let E₀ : Submodule K B₀ := ER.comap B₀.val.toLinearMap
  let O₀ : Submodule K B₀ := OR.comap B₀.val.toLinearMap
  let g₀ : Fin s × Bool → B₀ := fun p => ⟨gd p, Algebra.subset_adjoin ⟨p, rfl⟩⟩
  have hee₀ : ∀ x ∈ E₀, ∀ y ∈ E₀, x * y - y * x ∈ E₀ := by
    intro x hx y hy N _
    exact hee N _ (hx N trivial) _ (hy N trivial)
  have heo₀ : ∀ x ∈ E₀, ∀ y ∈ O₀, x * y - y * x ∈ O₀ := by
    intro x hx y hy N _
    exact heo N _ (hx N trivial) _ (hy N trivial)
  have hoo₀ : ∀ x ∈ O₀, ∀ y ∈ O₀, x * y + y * x ∈ E₀ := by
    intro x hx y hy N _
    exact hoo N _ (hx N trivial) _ (hy N trivial)
  have henv₀ : ∀ j : ℕ, ∀ z ∈ LieSubalgebra.lieSpan K (B₀ ⊗[K] ExteriorAlgebra K (Fin j → K))
      ({z | ∃ x ∈ E₀, z = x ⊗ₜ[K] 1} ∪
       {z | ∃ x ∈ O₀, ∃ v : Fin j → K, z = x ⊗ₜ[K] ExteriorAlgebra.ι K v}), z ^ n = 0 :=
    envelope_of_pi n E O henv B₀
  have hgen₀ : Algebra.adjoin K {x : B₀ | x ∈ E₀ ∨ x ∈ O₀} = ⊤ := by
    rw [eq_top_iff, ← Algebra.adjoin_adjoin_coe_preimage (R := K) (s := Set.range gd)]
    apply Algebra.adjoin_mono
    rintro x ⟨p, hp⟩
    rcases hgd p with h | h
    · left
      change (x : ∀ N, B N) ∈ ER
      rw [show (x : ∀ N, B N) = gd p from hp.symm]
      exact h
    · right
      change (x : ∀ N, B N) ∈ OR
      rw [show (x : ∀ N, B N) = gd p from hp.symm]
      exact h
  have hg₀ : ∀ p, g₀ p ∈ E₀ ∨ g₀ p ∈ O₀ := hgd
  obtain ⟨k, hk⟩ := hNU B₀ E₀ O₀ hee₀ heo₀ hoo₀ henv₀ hgen₀ (Fin s × Bool) g₀ hg₀
  have hkR : ∀ ys : List (Fin s × Bool), ys.length = k → (ys.map gd).prod = 0 := by
    intro ys hys
    have he := congrArg B₀.val (hk ys hys)
    rw [map_list_prod, List.map_map, map_zero] at he
    exact he
  obtain ⟨xs, hxs⟩ := represent (g k) (G k) (hgc k) (ws k) (hwG k)
  have hlen : k ≤ xs.length := by
    have := hws k
    rw [← hxs, List.length_map] at this
    exact this
  have hz := split_words e o gd (fun i => by simp [gd]) (fun i => by simp [gd]) hkR xs []
    (by simpa using hlen)
  rw [List.map_nil, List.prod_nil, one_mul] at hz
  apply hne k
  rw [← hxs]
  have hc := congrFun hz k
  rw [Pi.list_prod_apply, List.map_map, Pi.zero_apply] at hc
  have hmap : xs.map (g k) = xs.map ((fun f => f k) ∘ fun i => e i + o i) := by
    congr 1
    funext i
    change g k i = (if g k i ∈ E k then g k i else 0) + (if g k i ∈ E k then 0 else g k i)
    split_ifs <;> simp
  rw [hmap]
  exact hc

end

end LieAlgebra.BoundedEngel.Internal
