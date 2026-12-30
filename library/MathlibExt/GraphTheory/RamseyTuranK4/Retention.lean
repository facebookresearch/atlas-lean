/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Retaining edges across two vertex classes

Independent cyclic shifts of a fixed subset on each side give the squared retention factor.
-/

open Finset

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem heavy_subset {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (w : Fin m → ℕ) :
    ∃ s : Finset (Fin m), #s = k ∧ k * ∑ i, w i ≤ m * ∑ i ∈ s, w i := by
  classical
  have nz : NeZero m := ⟨hm.ne'⟩
  obtain ⟨P, -, hP⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (by simpa using hk)
  let W (a : Fin m) := ∑ i ∈ P, w (i + a)
  have htotal : ∑ a, W a = k * ∑ i, w i := by
    dsimp only [W]
    rw [sum_comm]
    calc _ = ∑ _i ∈ P, ∑ j, w j := by
              apply sum_congr rfl
              exact fun i _ ↦ Equiv.sum_comp (Equiv.addLeft i) w
         _ = _ := by simp [hP]
  have hle : (∑ _a : Fin m, k * ∑ i, w i) ≤ ∑ a, m * W a := by
    rw [← mul_sum (a := m) (f := W), htotal]; simp
  obtain ⟨a, -, ha⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin m)) hle
  exact ⟨P.map (Equiv.addRight a).toEmbedding, (card_map _).trans hP, by simpa [W] using ha⟩

/-- **Squared retention of cross edges.** Given a relation between two $m$-element sets, where
$m>0$ and $0\le k\le m$, one can retain $k$ elements on each side so that the number of
retained pairs in the relation is at least $(k/m)^2$ times its original size. -/
public theorem exists_dense_subpair {m k : ℕ} (hm : 0 < m) (hk : k ≤ m)
    (R : Fin m → Fin m → Prop) [DecidableRel R] :
    ∃ s t : Finset (Fin m), #s = k ∧ #t = k ∧
      k ^ 2 * #(Rel.interedges R univ univ) ≤ m ^ 2 * #(Rel.interedges R s t) := by
  let w (x y : Fin m) : ℕ := if R x y then 1 else 0
  obtain ⟨s, hs, hs'⟩ := heavy_subset hm hk (fun i ↦ ∑ j, w i j)
  obtain ⟨t, ht, ht'⟩ := heavy_subset hm hk (fun j ↦ ∑ i ∈ s, w i j)
  rw [sum_comm (s := univ) (t := s), sum_comm (s := t) (t := s)] at ht'
  refine ⟨s, t, hs, ht, ?_⟩
  simp only [Rel.interedges, card_filter, sum_product]
  change k ^ 2 * (∑ i, ∑ j, w i j) ≤ m ^ 2 * ∑ i ∈ s, ∑ j ∈ t, w i j
  linarith only [Nat.mul_le_mul_left k hs', Nat.mul_le_mul_left m ht']

end MathlibExt.GraphTheory.RamseyTuranK4
