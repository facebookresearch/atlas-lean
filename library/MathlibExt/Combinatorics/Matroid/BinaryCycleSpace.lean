/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.BinaryCircuit
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cycle space of a finite binary matroid

For a representation over the two-element field the indicators of disjoint unions of
circuits form the kernel of the column map. Addition corresponds to symmetric difference.

Source: J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on
binary matroids (not read; unverified).
-/

public section

namespace Matroid.DivisionRingRepresentation

open MathlibExt.InformationTheory.MinimalSupportDecodingMoves Finset
open scoped symmDiff

universe v w

variable {α : Type v} {M : Matroid α} [M.Finite]
  (R : DivisionRingRepresentation.{0, v, w} (ZMod 2) M)

open Classical in
private lemma sum_circuit_union (L : List (Finset M.E))
    (hc : ∀ s ∈ L, M.IsCircuit (Subtype.val '' (s : Set M.E))) (hd : L.Pairwise Disjoint) :
    ∑ i ∈ L.foldr (· ∪ ·) ∅, R.vec i = 0 := by
  induction L with
  | nil => simp
  | cons s L ih =>
    obtain ⟨hs, hL⟩ := List.pairwise_cons.mp hd
    have disj : Disjoint s (L.foldr (· ∪ ·) ∅) := by
      clear ih hc hL hd
      induction L with
      | nil => simp
      | cons t L ih =>
        exact disjoint_union_right.mpr ⟨hs t (by simp), ih fun u hu ↦ hs u (by simp [hu])⟩
    have hzero : ∑ i ∈ s, R.vec i = 0 :=
      ((R.isCircuit_iff_atom_zeroSum s).mp (hc s (by simp))).1
    rw [List.foldr_cons, sum_union disj, hzero, zero_add]
    exact ih (fun t ht ↦ hc t (by simp [ht])) hL

open Classical in
/-- For a representation of a finite matroid with ground set $E$ by columns $v_e$ over
$\mathbb F_2$, let $A(x)=\sum_{e\in E}x_e v_e$. For every binary vector $x$ on $E$,
write $S(x)=\{e\in E:x_e\ne 0\}$. Then $x$ belongs to $\ker A$ exactly when $S(x)$ is a
union of pairwise disjoint circuits, allowing the empty union. For all binary vectors $x,y$
on $E$, $S(x+y)$ is the symmetric difference of $S(x)$ and $S(y)$. -/
theorem binary_cycleSpace_eq_ker :
    letI := M.ground_finite.fintype
    let S := fun x : M.E → (ZMod 2)ᵐᵒᵖ ↦ univ.filter fun i ↦ x i ≠ 0
    (∀ x, x ∈ LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec) ↔
      ∃ L : List (Finset M.E), (∀ s ∈ L, M.IsCircuit (Subtype.val '' (s : Set M.E))) ∧
        L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = S x) ∧
    ∀ x y, S (x + y) = S x ∆ S y := by
  let _ := M.ground_finite.fintype
  intro S
  let C := LinearMap.ker (Fintype.linearCombination (ZMod 2)ᵐᵒᵖ R.vec)
  let W := {s : Finset M.E | ∑ i ∈ s, R.vec i = 0}
  have add (x y : M.E → (ZMod 2)ᵐᵒᵖ) : S (x + y) = S x ∆ S y := by
    have bit : ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by decide
    ext i
    simpa [S, mem_symmDiff, ← MulOpposite.unop_add] using bit (x i).unop (y i).unop
  have mem (x : M.E → (ZMod 2)ᵐᵒᵖ) : x ∈ C ↔ S x ∈ W := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    change _ ↔ ∑ i ∈ univ.filter (fun i ↦ x i ≠ 0), R.vec i = 0
    rw [sum_filter]
    suffices ∑ i, x i • R.vec i = ∑ i, if x i ≠ 0 then R.vec i else 0 by rw [this]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i = 0
    · simp [hi]
    have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have one : x i = 1 := MulOpposite.unop_injective <|
      bit (x i).unop fun he ↦ hi (MulOpposite.unop_injective he)
    simp [one]
  have lift (s : Finset M.E) (hs : s ∈ W) : ∃ x ∈ C, S x = s := by
    let x : M.E → (ZMod 2)ᵐᵒᵖ := fun i ↦ if i ∈ s then 1 else 0
    have he : S x = s := by ext; simp [S, x]
    exact ⟨x, (mem x).mpr (he.symm ▸ hs), he⟩
  have closed : ∀ s ∈ W, ∀ t ∈ W, s ∆ t ∈ W := by
    intro s hs t ht
    obtain ⟨x, hx, rfl⟩ := lift s hs
    obtain ⟨y, hy, rfl⟩ := lift t ht
    rw [← add]
    exact (mem _).mp (C.add_mem hx hy)
  refine ⟨fun x ↦ ?_, add⟩
  rw [mem]
  constructor
  · intro hx
    obtain ⟨L, hL, hd, hu⟩ := decompose W closed (S x) hx
    exact ⟨L, fun s hs ↦ (R.isCircuit_iff_atom_zeroSum s).mpr (hL s hs), hd, hu⟩
  · rintro ⟨L, hL, hd, hu⟩
    rw [← hu]
    exact R.sum_circuit_union L hL hd

end Matroid.DivisionRingRepresentation
