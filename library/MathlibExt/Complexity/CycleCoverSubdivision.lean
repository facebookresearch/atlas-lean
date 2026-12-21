/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic

/-!
# Removing parallel arcs from a cycle-cover count

When a distinguished vertex is inserted into an arc, a cycle cover either uses its self-loop or
passes through it. Removing that vertex recovers a permutation of the old vertices. In the latter
case, the edge split by the vertex is determined uniquely. The proof groups covers by that old
permutation before it sums their weights.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, §9.2.1, proof of Theorem 9.8, printed p. 178,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Only the edge-weight construction is
used here, not a reduction or hardness statement.
-/

public section

namespace ComplexityTheory.SplitArc

open Finset Equiv

universe u

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

private def bump (A : Matrix V V R) (u v : V) (w : R) : Matrix V V R :=
  fun i j ↦ if i = u ∧ j = v then A i j + w else A i j

/-- **One private subdivision vertex with an idle loop.**
Given a directed weight matrix $A$, retain every old entry and add a new vertex with loop weight
one. The only other new arcs go from $u$ to the new vertex with weight $p$, and from it to $v$
with weight $q$. The endpoints may coincide, and the original $u$-to-$v$ arc may already exist.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 9.8, p. 178,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source splits each parallel unit arc
and adds a loop on its private vertex. The two segment weights here need not be one. -/
@[expose] def subdivide (A : Matrix V V R) (u v : V) (p q : R) : Matrix (Option V) (Option V) R
  | none, none => 1
  | none, some j => if j = v then q else 0
  | some i, none => if i = u then p else 0
  | some i, some j => A i j

private def weight {I : Type*} [Fintype I] (A : Matrix I I R) (s : Perm I) := ∏ i, A i (s i)

private theorem perm_sum {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I R) :
    A.permanent = ∑ s, weight A s := by rw [← Matrix.permanent_transpose]; rfl

private theorem via [Fintype V] (A : Matrix V V R) (u v : V) (p q : R) (s : Perm V) (t : V) :
    weight (subdivide A u v p q) (Perm.decomposeOption.symm (some (s t), s)) =
      (if t = u ∧ s t = v then p * q else 0) * ∏ i ∈ univ.erase t, A i (s i) := by
  let B := subdivide A u v p q
  let e := Perm.decomposeOption.symm (some (s t), s)
  have h0 : e none = some (s t) := by simp [e, Perm.decomposeOption_symm_apply]
  have ht : e (some t) = none := by simp [e, Perm.decomposeOption_symm_apply]
  have hi {i} (hne : i ≠ t) : e (some i) = some (s i) := by
    simp [e, Perm.decomposeOption_symm_apply, swap_apply_of_ne_of_ne, hne]
  change (∏ j, B j (e j)) = _
  rw [Fintype.prod_option, h0, ← Finset.prod_erase_mul _ _ (mem_univ t), ht]
  have hr : (∏ i ∈ univ.erase t, B (some i) (e (some i))) = ∏ i ∈ univ.erase t, A i (s i) := by
    apply prod_congr rfl; intro i h; rw [hi (mem_erase.mp h).1]; rfl
  rw [hr]; by_cases htu : t = u <;> by_cases hsv : s t = v <;>
    simp [B, subdivide, htu, hsv, mul_assoc, mul_comm, mul_left_comm] at *

/-- **Eliminating a looped subdivision adds the through weight to the old arc.**
For a finite directed matrix over a commutative semiring, inserting the looped vertex with
segment weights $p, q$ preserves the permanent of the matrix in which $pq$ is added to the old
$u, v$ entry. This counts all directed cycle covers with their products of weights, including
covers where the old endpoint is itself a loop. No positivity or cancellation is needed.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 9.8, p. 178,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the source's unit-arc
subdivision identity, with the through contribution generalized to a commutative semiring. -/
theorem permanent_subdivide [Fintype V] (A : Matrix V V R) (u v : V) (p q : R) :
    (subdivide A u v p q).permanent =
      Matrix.permanent (fun i j ↦ if i = u ∧ j = v then A i j + p * q else A i j) := by
  let B := subdivide A u v p q
  let f (s : Perm V) (j : Option V) := weight B (Perm.decomposeOption.symm (j, s))
  change B.permanent = (bump A u v (p * q)).permanent
  rw [perm_sum B, perm_sum (bump A u v (p * q)),
    ← Equiv.sum_comp Perm.decomposeOption.symm (weight B), Fintype.sum_prod_type]
  change (∑ j, ∑ s, f s j) = _; rw [sum_comm]; apply sum_congr rfl; intro s _
  rw [Fintype.sum_option, ← Equiv.sum_comp s (fun j ↦ f s (some j))]
  have h0 : f s none = weight A s := by
    simp [f, B, weight, Fintype.prod_option, subdivide]
  rw [h0]
  have hs (t : V) : f s (some (s t)) = _ := via A u v p q s t
  simp_rw [hs]
  rw [Fintype.sum_eq_single u (fun j hj ↦ by simp [hj])]
  change (∏ i, A i (s i)) + _ = ∏ i, bump A u v (p * q) i (s i)
  rw [← prod_erase_mul _ (fun i ↦ A i (s i)) (mem_univ u),
    ← prod_erase_mul _ (fun i ↦ bump A u v (p * q) i (s i)) (mem_univ u)]
  have he : (∏ i ∈ univ.erase u, bump A u v (p * q) i (s i)) = ∏ i ∈ univ.erase u, A i (s i) := by
    apply prod_congr rfl; intro i hi; simp [bump, (mem_erase.mp hi).1]
  rw [he]
  by_cases hv : s u = v <;> simp [bump, hv, add_mul, mul_comm]

/-- **Removing any number of parallel unit arcs without changing the permanent.**
For a finite zero-one adjacency matrix $A$, adding $k$ to its $u, v$ entry has the same permanent
as a zero-one matrix on exactly $|V|+k$ vertices. The proof uses one looped subdivision per
additional arc, including when $u=v$ or when $A$ already contains the arc. At $k=0$ the original
matrix suffices.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 9.8, p. 178,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's replacement of a
nonnegative edge multiplicity by nonparallel unit arcs, with the number of vertices made explicit.
-/
theorem exists_binary_expansion {V : Type u} [DecidableEq V] [Fintype V] (A : Matrix V V ℕ)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (u v : V) (k : ℕ) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (B : Matrix W W ℕ),
      Fintype.card W = Fintype.card V + k ∧ (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      B.permanent = Matrix.permanent (fun i j ↦ if i = u ∧ j = v then A i j + k else A i j) := by
  induction k generalizing V with
  | zero => exact ⟨V, inferInstance, inferInstance, A, by simp, binary, by simp⟩
  | succ k ih =>
    let C := subdivide A u v 1 1
    have hc (i j) : C i j = 0 ∨ C i j = 1 := by
      cases i <;> cases j <;> simp [C, subdivide, binary] <;> tauto
    obtain ⟨W, fW, dW, B, card, hb, hB⟩ := ih C hc (some u) (some v)
    refine ⟨W, fW, dW, B, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using card,
      hb, ?_⟩
    change B.permanent = (bump A u v (k + 1)).permanent
    change B.permanent = (bump C (some u) (some v) k).permanent at hB
    have shift : bump C (some u) (some v) k = subdivide (bump A u v k) u v 1 1 := by
      ext i j; cases i <;> cases j <;> simp [bump, C, subdivide]
    rw [hB, shift, permanent_subdivide]
    congr 1
    ext i j
    by_cases h : i = u ∧ j = v <;> simp [bump, h, Nat.add_assoc]

end ComplexityTheory.SplitArc
