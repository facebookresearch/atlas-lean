/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineInterlacing
import Mathlib.Tactic.Linarith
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
    rw [eq_sum_hStarCoeff_mul_bBasis f, hd]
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
    conv_lhs => rw [eq_sum_hStarCoeff_mul_bBasis f]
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
