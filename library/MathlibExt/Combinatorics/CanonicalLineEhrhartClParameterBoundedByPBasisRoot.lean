/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineInterlacing
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter bounds for SNN CL-polynomials

For degree at least two, the h-star expansion and a phase bound for binomial basis values
give an upper bound for the heights of canonical-line roots of an SNN polynomial. Applying
this to each quadratic factor of a CL-polynomial gives a parameter bound by a root of
`pBasis d 0`.

## References

* Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
  INTEGERS 25 (2025), Article A68, Theorem 7 (restatement of Theorem 4).
-/

namespace MetaMathlibExt

open Polynomial
open scoped BigOperators

@[expose] public noncomputable section

private theorem bBasis_eval_nat (d j n : ℕ) (hn : j ≤ n) :
    (bBasis d j).eval (n : ℂ) = (d.factorial : ℂ) * ((n + d - j).choose d : ℂ) := by
  have harg : ((n + d - j : ℕ) : ℂ) = (n : ℂ) + d - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hprod : (bBasis d j).eval (n : ℂ) =
      (descPochhammer ℂ d).eval (n + d - j : ℂ) := by
    rw [descPochhammer_eval_eq_prod_range]
    simp only [bBasis, eval_prod, eval_add, eval_X, eval_C,
      Int.cast_sub, Int.cast_natCast]
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hprod, ← harg, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
private theorem bBasis_eval_nat_zero (d j n : ℕ) (hj : j ≤ d) (hn : n < j) :
    (bBasis d j).eval (n : ℂ) = 0 := by
  rw [bBasis, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show n + d - j < d by omega))
  simp only [eval_add, eval_X, eval_C, Int.cast_sub, Int.cast_natCast,
    Nat.cast_sub (show j ≤ n + d by omega), Nat.cast_add, Int.cast_add]
  ring
private theorem hStar_samples (f : Polynomial ℂ) (n : ℕ) :
    f.eval (n : ℂ) = ∑ j ∈ Finset.range (n + 1),
      hStarCoeff f j * ((f.natDegree + (n - j)).choose f.natDegree : ℂ) := by
  let F : PowerSeries ℂ := PowerSeries.mk fun k => f.eval (k : ℂ)
  let H : PowerSeries ℂ := (1 - PowerSeries.X) ^ (f.natDegree + 1) * F
  have hcoeff (j : ℕ) : PowerSeries.coeff j H = hStarCoeff f j := by
    have hbase : (1 - PowerSeries.X : PowerSeries ℂ) ^ (f.natDegree + 1) =
        PowerSeries.rescale (-1) (((1 + X : Polynomial ℂ) ^
          (f.natDegree + 1)).toPowerSeries) := by
      simp [sub_eq_add_neg]
    simp only [H, hbase, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_rescale, Polynomial.coeff_coe,
      coeff_one_add_X_pow, F, PowerSeries.coeff_mk, hStarCoeff]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hrec : (PowerSeries.invOneSubPow ℂ (f.natDegree + 1)).val * H = F := by
    dsimp only [H]
    rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      Units.val_inv, one_mul]
  have h := congrArg (PowerSeries.coeff n) hrec
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, hcoeff, F] at h
  rw [← Finset.sum_range_reflect] at h
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), mul_comm]

private theorem bBasis_natDegree (d j : ℕ) : (bBasis d j).natDegree = d := by
  rw [bBasis, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
private theorem hStar_expansion (f : Polynomial ℂ) :
    f = ∑ j ∈ Finset.range (f.natDegree + 1),
      C (hStarCoeff f j / (f.natDegree.factorial : ℂ)) * bBasis f.natDegree j := by
  let d := f.natDegree
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (d + 1),
    C (hStarCoeff f j / (d.factorial : ℂ)) * bBasis d j
  have hQ : Q.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (bBasis_natDegree d j).le
  apply eq_of_natDegree_lt_card_of_eval_eq f Q
    (f := fun i : Fin (d + 1) => (i.val : ℂ))
  · intro i j h
    exact Fin.ext (Nat.cast_injective h)
  · intro i
    have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
    rw [eval_finsetSum]
    have hsum : (∑ j ∈ Finset.range (d + 1),
        (C (hStarCoeff f j / (d.factorial : ℂ)) * bBasis d j).eval (i.val : ℂ)) =
        ∑ j ∈ Finset.range (i.val + 1),
          hStarCoeff f j * ((d + (i.val - j)).choose d : ℂ) := by
      symm
      apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
      · intro j hj
        obtain ⟨hjd, hji⟩ := Finset.mem_sdiff.mp hj
        have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hjd)
        have hji : i.val < j := by
          have h := hji
          simp only [Finset.mem_range, not_lt] at h
          omega
        rw [eval_mul, bBasis_eval_nat_zero d j i.val hjd hji, mul_zero]
      · intro j hj
        have hjn : j ≤ i.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [eval_mul, eval_C, bBasis_eval_nat d j i.val hjn,
          show i.val + d - j = d + (i.val - j) by omega]
        have hfact : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
        field_simp
    rw [hsum]
    exact hStar_samples f i.val
  · simpa only [Fintype.card_fin] using
      (show max f.natDegree Q.natDegree < d + 1 from Nat.lt_succ_of_le (max_le le_rfl hQ))
private theorem rotated_product_re_pos (d : ℕ) (a : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hphase : |∑ i ∈ Finset.range d, Real.arctan (a i / t)| < Real.pi / 2) :
    0 < (∏ i ∈ Finset.range d, ((t : ℂ) - (a i : ℂ) * Complex.I)).re := by
  let u (i : ℕ) : ℝ := Real.arctan (a i / t)
  let r (i : ℕ) : ℝ := t / Real.cos (u i)
  have hr (i : ℕ) : 0 < r i := div_pos ht (Real.cos_arctan_pos _)
  have hf (i : ℕ) : (t : ℂ) - (a i : ℂ) * Complex.I =
      (r i : ℂ) * Complex.exp (-(u i : ℂ) * Complex.I) := by
    have htan := Real.tan_arctan (a i / t)
    rw [Real.tan_eq_sin_div_cos] at htan
    have hsin : t * Real.sin (u i) = a i * Real.cos (u i) := by
      simpa only [mul_comm, u] using (div_eq_div_iff (Real.cos_arctan_pos _).ne' ht.ne').mp htan
    have hcos : Real.cos (u i) ≠ 0 := (Real.cos_arctan_pos _).ne'
    apply Complex.ext <;>
      simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    · dsimp only [r]
      field_simp [hcos]
    · dsimp only [r]
      field_simp [hcos]
      linarith
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have hs : (∑ i ∈ Finset.range d, -(u i : ℂ) * Complex.I) =
      -((∑ i ∈ Finset.range d, u i : ℝ) : ℂ) * Complex.I := by
    simp [Finset.sum_mul, Complex.ofReal_sum]
  rw [hs, ← Complex.ofReal_prod]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.exp_re, Complex.mul_im,
    Complex.neg_re, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero,
    Complex.neg_im, Complex.I_im, mul_one, add_zero,
    sub_zero, Real.exp_zero, one_mul, Real.cos_neg, zero_mul]
  exact mul_pos (Finset.prod_pos (fun i _ => hr i))
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hphase))
private theorem bBasis_rotated_re_pos (d j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : 0 < t)
    (hphase : (∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t)) <
      Real.pi / 2) :
    0 < ((-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩).re := by
  let a (i : ℕ) : ℝ := (d : ℝ) - j - i - 1 / 2
  have hjR : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hupper : (∑ i ∈ Finset.range d, Real.arctan (a i / t)) ≤
      ∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_le_sum
    intro i hi
    apply Real.arctan_strictMono.monotone
    apply (div_le_div_iff_of_pos_right ht).mpr
    have hi' : i < d := Finset.mem_range.mp hi
    dsimp only [a]
    rw [Nat.cast_sub (by omega : i ≤ d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlower : -(∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t)) ≤
      ∑ i ∈ Finset.range d, Real.arctan (a i / t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Real.arctan_neg, ← neg_div]
    apply Real.arctan_strictMono.monotone
    apply (div_le_div_iff_of_pos_right ht).mpr
    dsimp only [a]
    linarith
  have hprod : (-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩ =
      ∏ i ∈ Finset.range d, ((t : ℂ) - (a i : ℂ) * Complex.I) := by
    simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
    have hc : (∏ _ ∈ Finset.range d, (-Complex.I)) = (-Complex.I) ^ d := by simp
    rw [← hc, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply Complex.ext <;>
      simp [a, Complex.mul_re, Complex.mul_im]; ring
  rw [hprod]
  apply rotated_product_re_pos d a t ht
  rw [abs_lt]
  constructor <;> linarith
private theorem snn_height_le (f : Polynomial ℂ) (hf : IsSNN f) (d : ℕ)
    (hd : f.natDegree = d) (hd2 : 2 ≤ d) (b t : ℝ) (hb : 0 < b)
    (hphase : (∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / b)) =
      Real.pi / 2) (hroot : f.IsRoot ⟨-(1 / 2), t⟩) : t ≤ b := by
  by_contra h
  have hbt : b < t := lt_of_not_ge h
  have ht : 0 < t := hb.trans hbt
  have hsmall : (∑ i ∈ Finset.range d, Real.arctan (((i : ℝ) + 1 / 2) / t)) <
      Real.pi / 2 := by
    rw [← hphase]
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
    intro i _
    apply Real.arctan_strictMono
    exact div_lt_div_of_pos_left (by positivity) hb hbt
  have hsome : ∃ j ∈ Finset.range (d + 1), 0 < (hStarCoeff f j).re := by
    by_contra hnone
    have hz (j : ℕ) (hj : j ∈ Finset.range (d + 1)) : hStarCoeff f j = 0 := by
      have hjd : j ≤ f.natDegree := by rw [hd]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      obtain ⟨hre, him⟩ := hf.2 j hjd
      have hle : (hStarCoeff f j).re ≤ 0 := by
        by_contra hpos
        exact hnone ⟨j, hj, lt_of_not_ge hpos⟩
      apply Complex.ext
      · exact le_antisymm hle hre
      · exact him
    apply hf.1
    rw [hStar_expansion f, hd]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hz j hj]
    simp
  obtain ⟨k, hk, hkpos⟩ := hsome
  let v (j : ℕ) : ℝ := ((-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩).re
  have hv (j : ℕ) (hj : j ∈ Finset.range (d + 1)) : 0 < v j :=
    bBasis_rotated_re_pos d j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) t ht hsmall
  have hfact : 0 < (d.factorial : ℝ) := by positivity
  have hsum : 0 < ∑ j ∈ Finset.range (d + 1), (hStarCoeff f j).re / (d.factorial : ℝ) * v j := by
    apply Finset.sum_pos'
    · intro j hj
      have hjd : j ≤ f.natDegree := by rw [hd]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_nonneg (div_nonneg (hf.2 j hjd).1 hfact.le) (hv j hj).le
    · exact ⟨k, hk, mul_pos (div_pos hkpos hfact) (hv k hk)⟩
  have heq : ((-Complex.I) ^ d * f.eval ⟨-(1 / 2), t⟩).re =
      ∑ j ∈ Finset.range (d + 1), (hStarCoeff f j).re / (d.factorial : ℝ) * v j := by
    conv_lhs => rw [hStar_expansion f]
    rw [hd, eval_finsetSum, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ f.natDegree := by rw [hd]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hr : hStarCoeff f j = ((hStarCoeff f j).re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact (hf.2 j hjd).2
    rw [eval_mul, eval_C]
    rw [show (-Complex.I) ^ d * (hStarCoeff f j / (d.factorial : ℂ) *
        (bBasis d j).eval ⟨-(1 / 2), t⟩) =
        (hStarCoeff f j / (d.factorial : ℂ)) *
          ((-Complex.I) ^ d * (bBasis d j).eval ⟨-(1 / 2), t⟩) by ring]
    rw [hr, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, v]
  rw [hroot.eq_zero, mul_zero, Complex.zero_re] at heq
  linarith
private theorem cl_parameter_isRoot (f : Polynomial ℂ) (a : ℝ) (cs : List ℝ)
    (hcl : IsCLWithParameters f a cs) (c : ℝ) (hc : c ∈ cs) :
    f.IsRoot ⟨-(1 / 2), Real.sqrt (c - 1 / 4)⟩ := by
  have hcge := hcl.2.1 c hc
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hcge)
  let z : ℂ := ⟨-(1 / 2), Real.sqrt (c - 1 / 4)⟩
  have hquad : (X ^ 2 + X + C (c : ℂ) : Polynomial ℂ).IsRoot z := by
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C]
    apply Complex.ext <;> simp [z, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hp : (clQuadraticProduct cs).IsRoot z := by
    clear hcl
    induction cs with
    | nil => simp at hc
    | cons x xs ih =>
      change (((X ^ 2 + X + C (x : ℂ)) * clQuadraticProduct xs).eval z) = 0
      rw [eval_mul]
      rcases List.mem_cons.mp hc with hcx | hcx
      · rw [← hcx, hquad.eq_zero, zero_mul]
      · rw [ih hcx, mul_zero]
  obtain ⟨_, _, hfactor⟩ := hcl
  split at hfactor <;> obtain ⟨hfactor, _⟩ := hfactor <;>
    rw [hfactor, IsRoot.def, eval_mul, hp.eq_zero, mul_zero]
/-- **Parameter bound for SNN CL-polynomials.** Let $f$ be a complex polynomial of degree $d$
that is a CL-polynomial with real scale $a$ and list of real parameters $c_1, \dots, c_m$, and
suppose that $f$ is SNN. Then for each parameter $c_k$ there is a real number $\beta$ such that
$-\tfrac12 + \beta i$ is a root of the symmetric basis polynomial $p^d_0$ and
$c_k \le \tfrac14 + \beta^2$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 7 (restatement of Theorem 4).
-/
public theorem cl_parameter_bounded_by_pBasis_root (f : Polynomial ℂ) (a : ℝ)
    (cs : List ℝ) (d : ℕ) (hdeg : f.natDegree = d)
    (hcl : IsCLWithParameters f a cs) (hsnn : IsSNN f) :
    ∀ c ∈ cs, ∃ β : ℝ,
      (pBasis d 0).IsRoot (-(1 / 2 : ℝ) + (β : ℂ) * Complex.I) ∧
        c ≤ 1 / 4 + β ^ 2 := by
  intro c hc
  have hlen : cs.length = f.natDegree / 2 := by
    obtain ⟨_, _, hfactor⟩ := hcl
    split at hfactor <;> exact hfactor.2
  have hnonempty : 0 < cs.length := by
    cases cs with
    | nil => simp at hc
    | cons x xs => simp
  have hd : 2 ≤ d := by omega
  obtain ⟨β, hβ, hroot, hphase, _⟩ := pBasis_zero_maximal_root_height d hd
  refine ⟨β, ?_, ?_⟩
  · have hpoint : (-(1 / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I = ⟨-(1 / 2), β⟩ := by
      apply Complex.ext <;> simp
    exact hpoint.symm ▸ hroot
  · have hcge := hcl.2.1 c hc
    have hheight := snn_height_le f hsnn d hdeg hd β (Real.sqrt (c - 1 / 4)) hβ hphase
      (cl_parameter_isRoot f a cs hcl c hc)
    have hsq := Real.sq_sqrt (sub_nonneg.mpr hcge)
    nlinarith [Real.sqrt_nonneg (c - 1 / 4)]
end

end MetaMathlibExt
