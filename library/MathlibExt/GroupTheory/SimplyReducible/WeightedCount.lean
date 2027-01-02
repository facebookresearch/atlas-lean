/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimplyReducible.Cost

/-!
# The weighted count

Weight the rows and columns of a tensor multiplicity matrix by the degrees in
their respective sectors. The strict inequality at the trivial representation
and the column estimate give opposite comparisons of the two sums of degrees.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory BurnsidePaqb Finset

namespace SimplyReducible

section Arithmetic

variable {I K : Type*} [Fintype I] [Fintype K]

private theorem exchange (A : I → K → ℕ) (a : I → ℕ) (b : K → ℕ) (d : ℕ)
    (h : ∀ k, ∑ i, a i * A i k = d * b k) :
    d * (∑ k, b k) = ∑ i, a i * ∑ k, A i k := by
  simp_rw [mul_sum]
  rw [sum_comm (f := fun i k => a i * A i k)]
  simp_rw [h]

private theorem compare_degrees (d e q : ℕ) (hd : 1 < d) (he : 0 < e) (hq : q * e < d)
    (a : I → ℕ) (b : K → ℕ) (A B : I → K → ℕ)
    (u : I) (hu : 0 < a u) (hs : ∑ k, A u k ≤ 1)
    (h₁ : ∀ k, ∑ i, a i * A i k = d * b k)
    (h₂ : ∀ i, ∑ k, b k * A i k = d * a i)
    (h₃ : ∀ i, ∑ k, b k * B i k = e * a i)
    (hr : ∀ i, ∑ k, A i k ≤ q + 1)
    (hc : ∀ k, ∑ i, A i k ≤ q * (∑ i, B i k) + 1) : False := by
  have hqd : q + 1 ≤ d := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ he) hq
  have ht : d * (∑ k, b k) < d * (∑ i, a i) := by
    rw [exchange A a b d h₁, mul_comm d, sum_mul]
    exact sum_lt_sum (fun i _ => Nat.mul_le_mul_left _ ((hr i).trans hqd))
      ⟨u, mem_univ _, Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hs hd) hu⟩
  have hl := Nat.lt_of_mul_lt_mul_left ht
  have hl' : d * (∑ i, a i) ≤ q * e * (∑ i, a i) + ∑ k, b k := by
    calc
      _ = ∑ k, b k * (∑ i, A i k) := exchange (fun k i => A i k) b a d h₂
      _ ≤ ∑ k, b k * (q * (∑ i, B i k) + 1) :=
        sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hc k)
      _ = _ := by
        simp_rw [mul_add, mul_one, mul_left_comm (b _) q, sum_add_distrib, ← mul_sum]
        rw [← exchange (fun k i => B i k) b a e h₃, mul_assoc]
  have hle := Nat.mul_le_mul_right (∑ i, a i) (show q * e + 1 ≤ d from hq)
  rw [add_mul, one_mul] at hle
  exact hl.not_ge (Nat.le_of_add_le_add_left (hle.trans hl'))

omit [Fintype K] in
private theorem positive_entry (A : I → K → ℕ) (a : I → ℕ) (k : K)
    (h : 0 < ∑ i, a i * A i k) : ∃ i, 0 < A i k := by
  by_contra! hn
  simp [fun i => Nat.eq_zero_of_le_zero (hn i)] at h

private theorem impossible [DecidableEq I] (d e q : ℕ)
    (hd : 1 < d) (he : 0 < e) (hq : q * e < d)
    (a : I → ℕ) (b : K → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ k, 0 < b k)
    (A B : I → K → ℕ) (u : I) (hs : ∑ k, A u k ≤ 1)
    (h₁ : ∀ k, ∑ i, a i * A i k = d * b k)
    (h₂ : ∀ i, ∑ k, b k * A i k = d * a i)
    (h₃ : ∀ i, ∑ k, b k * B i k = e * a i)
    (h₄ : ∀ k, ∑ i, a i * B i k = e * b k)
    (cost : ∀ i j, ∑ k, A i k * A j k ≤ q + if i = j then 1 else 0)
    (comm : ∀ k i, ∑ j, B j k * (∑ l, A i l * A j l) =
      ∑ l, B i l * (∑ j, A j k * A j l))
    (mf : ∀ i j, ∑ k, A i k * B j k ≤ 1) : False := by
  apply compare_degrees d e q hd he hq a b A B u (ha u) hs h₁ h₂ h₃
  · intro i
    exact le_trans (sum_le_sum fun _ _ => Nat.le_mul_self _) (by simpa using cost i i)
  intro k
  obtain ⟨i, hi⟩ := positive_entry B a k (by rw [h₄]; exact Nat.mul_pos he (hb k))
  obtain ⟨j, hj⟩ := positive_entry A a k (by rw [h₁]; exact Nat.mul_pos (by omega) (hb k))
  have hbi : B i k = 1 := by
    refine le_antisymm ?_ hi
    exact (Nat.le_mul_of_pos_left _ hj).trans ((single_le_sum
      (f := fun l => A j l * B i l) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans (mf j i))
  calc
    _ ≤ ∑ j, A j k * A j k := sum_le_sum fun _ _ => Nat.le_mul_self _
    _ ≤ ∑ l, B i l * (∑ j, A j k * A j l) := by
      simpa only [hbi, one_mul] using single_le_sum (f := fun l => B i l * (∑ j, A j k * A j l))
        (fun _ _ => Nat.zero_le _) (mem_univ k)
    _ = _ := (comm k i).symm
    _ ≤ ∑ j, B j k * (q + if i = j then 1 else 0) :=
      sum_le_sum fun j _ => Nat.mul_le_mul_left _ (cost i j)
    _ = _ := by simp [mul_add, sum_add_distrib, mul_sum, hbi, mul_comm]

end Arithmetic

/-- Let `V` be simple and `W` nonzero over a finite group. Assume `V` and the
contragredient of `W` have the same scalar action on a subgroup, with reciprocal
scalars at inverses. Suppose that for every pair of ordinary simple classes
`i, j` (trivial on the subgroup), the multiplicity of `j` in `V ⊗ W ⊗ i` is at
most one. Suppose also that for each nontrivial constituent `t` of the
endomorphism representation of `V`, the multiplicity of `j` in `t ⊗ i` times
`dim(W) dim(V)` is at most `dim(t)`. Then `dim(V) > 1` is impossible. -/
theorem weightedCount {G : Type} [Group G] [Fintype G] {S : Subgroup G} {z : S → ℂ}
    {V W : FDRep ℂ G} [Simple V] (hv : ScalarOn S z V) (hw : ScalarOn S z (contr W))
    (hz : ∀ x, z x⁻¹ * z x = 1) (hd : 1 < deg V) (he : 0 < deg W)
    (xy : ∀ i j : Sector S 1, pair ((V ⊗ W) ⊗ rep i.val) (rep j.val) ≤ 1)
    (cost : ∀ (i j : Sector S 1) (t : Irr G), t ≠ Irr.triv G →
      pair (contr V ⊗ V) (rep t) ≠ 0 →
      deg W * deg V * pair (rep t ⊗ rep i.val) (rep j.val) ≤ deg (rep t)) : False := by
  classical
  let q := (deg V ^ 2 - 1) / (deg W * deg V)
  have hq : q * deg W < deg V := by
    apply Nat.lt_of_mul_lt_mul_right (a := deg V)
    rw [mul_assoc, ← sq]
    have h : q * (deg W * deg V) ≤ deg V ^ 2 - 1 := Nat.div_mul_le_self _ _
    have : 0 < deg V ^ 2 := pow_pos (by omega) _
    omega
  apply impossible (deg V) (deg W) q hd he hq
    (fun i : Sector S 1 => deg (rep i.val)) (fun k : Sector S z => deg (rep k.val))
    (fun _ => deg_pos _) (fun _ => deg_pos _) (incidence V) (incidence (contr W))
    ⟨Irr.triv G, scalar_triv S⟩ hv.unit_row (hv.col_deg hz) hv.row_deg
    (by simpa only [deg_contr] using hw.row_deg) (by simpa only [deg_contr] using hw.col_deg hz)
    (fun i j => hv.cost (Nat.mul_pos he (by omega)) i j (cost i j)) (hv.commute hw hz)
  intro i j
  rw [hv.rows]
  refine le_trans (le_of_eq (pair_congr ?_)) (xy i j)
  intro g
  simp only [FDRep.char_tensor, Pi.mul_apply]
  rw [show (contr (contr W)).character g = (contr W).character g⁻¹ from
    FDRep.char_dual (contr W) g, FDRep.char_dual W, inv_inv]
  ring

end SimplyReducible
