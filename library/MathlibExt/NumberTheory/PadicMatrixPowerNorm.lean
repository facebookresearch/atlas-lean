/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Lifting the exponent for p-adic matrices

For the max-entry norm, the ultrametric inequality controls a matrix product without a
factor depending on its size. In the binomial expansion around the identity, the linear
term strictly dominates all higher terms under the stated congruence conditions.

## References

* Keith Conrad, *Prime powers units and finite subgroups of GLₙ(Q)*, Appendix B, pp. 8–9,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/primepowerunitsandGLnQ.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix Finset

attribute [local instance] Matrix.normedAddCommGroup

private lemma ultra {p n : ℕ} [Fact p.Prime] (A B : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ‖A+B‖ ≤ max ‖A‖ ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr; intro i j
  exact (PadicInt.nonarchimedean _ _).trans (max_le_max A.norm_apply_le_norm B.norm_apply_le_norm)
private lemma prodBound {p n : ℕ} [Fact p.Prime] (A B : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ‖A*B‖ ≤ ‖A‖*‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr; intro i j; rw [Matrix.mul_apply]
  suffices ∀ t : Finset (Fin n), ‖∑ k ∈ t, A i k*B k j‖ ≤ ‖A‖*‖B‖ from this _
  intro t; induction t using Finset.induction with
  | empty => simp only [sum_empty,norm_zero]; positivity
  | insert k t hk ih =>
    rw [sum_insert hk]; apply (PadicInt.nonarchimedean ..).trans (max_le ?_ ih)
    rw [norm_mul]; gcongr <;> apply Matrix.norm_apply_le_norm
private lemma powerBound {p n : ℕ} [Fact p.Prime] (A : Matrix (Fin n) (Fin n) ℤ_[p]) (j : ℕ) :
    ‖A^j‖ ≤ ‖A‖^j := by
  cases n with
  | zero => have : A^j=0 := Subsingleton.elim ..; simp [this]
  | succ n => induction j with
              | zero => simp
              | succ j ih => rw [pow_succ,pow_succ]; exact (prodBound ..).trans (by gcongr)
private lemma scalar {p n : ℕ} [Fact p.Prime] (m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ‖m • A‖ = ‖(m:ℤ_[p])‖ * ‖A‖ := by
  let := Matrix.normSMulClass (m := Fin n) (n := Fin n) (R := ℤ_[p]) (α := ℤ_[p])
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p],norm_smul]
private lemma reciprocalBound (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : 0 < j) :
    1 ≤ (j:ℝ)*‖(j:ℤ_[p])‖ := by
  have hp : p.Prime := Fact.out
  induction j using Nat.strong_induction_on with | ind j ih =>
    by_cases hd : p ∣ j
    · have hjp : 0 < j/p := Nat.div_pos (Nat.le_of_dvd hj hd) hp.pos
      have hh := ih (j/p) (Nat.div_lt_self hj hp.one_lt) hjp
      let k := j/p; have he : p*k=j := Nat.mul_div_cancel' hd
      calc 1 ≤ (k:ℝ)*‖(k:ℤ_[p])‖ := hh
           _ = (↑(p*k):ℝ)*‖(↑(p*k):ℤ_[p])‖ := by
               push_cast; rw [norm_mul,PadicInt.norm_p]; field_simp [hp.ne_zero]
           _ = _ := by rw [he]
    · rw [PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd),mul_one]
      exact_mod_cast hj
private lemma geom (j : ℕ) : (j+2:ℝ) < (3:ℝ)^(j+1) := by
  induction j with
  | zero => norm_num
  | succ j ih => push_cast; rw [pow_succ _ (j+1)]; linarith
private lemma binomTail {p n : ℕ} [Fact p.Prime] (m : ℕ) (C : Matrix (Fin n) (Fin n) ℤ_[p])
    (hc : ‖C‖ ≤ 1 / 3) (hc0 : 0 < ‖C‖) (j : ℕ) :
    ‖(m+1).choose (j+2) • C^(j+2)‖ < ‖((m+1:ℕ):ℤ_[p])‖*‖C‖ := by
  let k := j+2
  have eq := congrArg (fun a : ℕ ↦ ‖(a:ℤ_[p])‖) (Nat.add_one_mul_choose_eq m (j+1))
  simp only [Nat.cast_mul,norm_mul] at eq
  have sm : ‖((m+1).choose k:ℤ_[p])‖*‖(k:ℤ_[p])‖ ≤ ‖((m+1:ℕ):ℤ_[p])‖ := by
    rw [← eq]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  have sk : ‖((m+1).choose k:ℤ_[p])‖ ≤ ‖((m+1:ℕ):ℤ_[p])‖*(k:ℝ) := by
    calc _ ≤ ‖((m+1).choose k:ℤ_[p])‖*((k:ℝ)*‖(k:ℤ_[p])‖) :=
               le_mul_of_one_le_right (norm_nonneg _) (reciprocalBound p k (by dsimp [k]; omega))
         _ ≤ _ := by calc
           _ = (‖((m+1).choose k:ℤ_[p])‖*‖(k:ℤ_[p])‖)*(k:ℝ) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg _)
  have cmp : (k:ℝ)*‖C‖^(j+1) < 1 := by
    calc _ ≤ (k:ℝ)*(1/3:ℝ)^(j+1) := by gcongr
         _ < 1 := by
           rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]
           simpa [k] using geom j
  rw [scalar]; apply lt_of_le_of_lt (mul_le_mul sk (powerBound C _) (norm_nonneg _) (by positivity))
  calc _ = (‖((m+1:ℕ):ℤ_[p])‖*‖C‖)*((k:ℝ)*‖C‖^(j+1)) := by rw [pow_succ _ (j+1)]; ring
       _ < _ := mul_lt_of_lt_one_right
         (mul_pos (norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero m)) hc0) cmp

/-- **Lifting the exponent for a p-adic matrix close to the identity.**
Use the maximum p-adic norm of the entries of an integral square matrix $B$. Assume
$B-I\in pM_n(\mathbb Z_p)$ for odd $p$ and $B-I\in4M_n(\mathbb Z_2)$ for $p=2$.
For every positive integer $m$, $\|B^m-I\|_p=|m|_p\,\|B-I\|_p$.

Source: Keith Conrad, *Prime powers units and finite subgroups of GLₙ(Q)*, Appendix B,
Theorem B.2, p. 9, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/primepowerunitsandGLnQ.pdf>.
Conrad states the matrix theorem and leaves the adaptation of the scalar proof to the reader.
The matrix proof and its binomial-tail bound are derived here. -/
public theorem padic_matrix_power_norm (p n : ℕ) [Fact p.Prime] (B : Matrix (Fin n) (Fin n) ℤ_[p])
    (h : ∃ D : Matrix (Fin n) (Fin n) ℤ_[p], B - 1 = (if p = 2 then 4 else p) • D)
    (m : ℕ) (hm : 0 < m) : ‖B^m-1‖ = ‖(m:ℤ_[p])‖ * ‖B-1‖ := by
  let C := B-1; have eB : B = C+1 := by simp [C]
  have hc : ‖C‖ ≤ 1/3 := by
    obtain ⟨D,hd⟩ := h
    have HD : ‖D‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ PadicInt.norm_le_one _
    change ‖B-1‖ ≤ _; rw [hd,scalar]; apply le_trans (mul_le_of_le_one_right (norm_nonneg _) HD)
    split_ifs with h2
    · subst p; change ‖(4:ℤ_[2])‖ ≤ _
      rw [show (4:ℤ_[2])=(2:ℤ_[2])^2 by norm_num,norm_pow]
      have H := PadicInt.norm_p (p := 2); norm_num at H; rw [H]; norm_num
    · rw [PadicInt.norm_p]; have pr : p.Prime := Fact.out
      rw [one_div]; apply inv_anti₀ (by norm_num)
      exact_mod_cast (show 3 ≤ p by have := pr.two_le; omega)
  by_cases z : C=0
  · have := eB.trans (by rw [z,zero_add]); simp [this]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let term (i : ℕ) := (m+1).choose i • C^i
  let tail := ∑ j ∈ range m, term (j+2)
  have eq : B^(m+1)-1 = (m+1) • C + tail := by
    rw [eB,(Commute.one_right C).add_pow]; simp only [one_pow,mul_one,← nsmul_eq_mul']
    rw [sum_range_succ',sum_range_succ']; dsimp [tail,term]; simp; abel
  have lt : ‖tail‖ < ‖((m+1:ℕ):ℤ_[p])‖*‖C‖ := by
    have LT := binomTail m C hc (norm_pos_iff.mpr z)
    have base : 0 < ‖((m+1:ℕ):ℤ_[p])‖*‖C‖ :=
      mul_pos (norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero m)) (norm_pos_iff.mpr z)
    suffices ∀ s : Finset ℕ, ‖∑ j ∈ s, term (j+2)‖ < ‖((m+1:ℕ):ℤ_[p])‖*‖C‖ from this _
    intro s; induction s using Finset.induction with
    | empty => simpa using base
    | insert i s hi ih => rw [sum_insert hi]; exact (ultra ..).trans_lt (max_lt (LT i) ih)
  rw [eq]; have hnorm := ultra ((m+1) • C + tail) (-tail)
  rw [add_neg_cancel_right,norm_neg,scalar] at hnorm
  apply le_antisymm ((ultra ..).trans (max_le (scalar ..).le lt.le))
  exact le_of_not_gt (fun hh ↦ (not_lt_of_ge hnorm) (max_lt hh lt))

end MathlibExt.NumberTheory
