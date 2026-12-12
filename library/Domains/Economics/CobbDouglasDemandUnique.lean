/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Producer.CobbDouglasCost

/-!
# Unique cost-minimizing Cobb–Douglas bundle

For the constant-returns Cobb–Douglas technology `A ∏ᵢ xᵢ ^ aᵢ` with `A > 0`, `aᵢ > 0`,
`∑ᵢ aᵢ = 1`, input prices `wᵢ > 0` and output `q > 0`, the cost-minimizing input bundle is
unique: every nonnegative bundle producing at least `q` at the closed-form cost
`(q / A) ∏ᵢ (wᵢ / aᵢ) ^ aᵢ` equals the conditional factor demand
`xᵢ = (aᵢ / wᵢ) · c(w, q)`. The proof shows that optimality forces equality at every step of
the weighted AM–GM chain of
`MathlibExt.Economics.Producer.cobbDouglasCost_le_dotProduct`, so all ratios
`wᵢ xᵢ / aᵢ` coincide by the equality case of weighted AM–GM
(`Real.geom_mean_eq_arith_mean_weighted_iff_of_pos`); each ratio then equals the optimal cost,
which determines every `xᵢ`.

## Main results

* `Domains.Economics.CobbDouglasDemandUnique.cobbDouglasDemand_unique`

## References

* D. Acemoglu and P. D. Azar, "Endogenous production networks", _Econometrica_ 88(1):33–82,
  2020, Section 2.4 and Appendix A, `https://doi.org/10.3982/ECTA15899`.
* H. R. Varian, *Microeconomic Analysis*, 3rd ed., Norton (1992), Chapter 4.
-/

@[expose] public section

namespace Domains.Economics.CobbDouglasDemandUnique

open MathlibExt.Economics.Producer

-- The proof also works for `q ≤ 0`; retain the pinned positive-output hypothesis `hq`.
set_option linter.unusedVariables false in
/-- **Unique cost-minimizing Cobb–Douglas bundle.** For finitely many inputs with `A > 0`,
exponents `aᵢ > 0` summing to `1`, input prices `wᵢ > 0` and output `q > 0`, every nonnegative
input bundle producing at least `q` at the closed-form cost `cobbDouglasCost A a w q` equals the
conditional factor demand `cobbDouglasDemand A a w q`, i.e. `xᵢ = (aᵢ / wᵢ) · c(w, q)` for every
`i`, spending the share `aᵢ` of its cost on input `i`.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", _Econometrica_
88(1):33–82, 2020, Section 2.4 and Appendix A (the Cobb–Douglas cost minimization used in the
proofs of Lemma 1 and Lemma 3), `https://doi.org/10.3982/ECTA15899`. -/
public theorem cobbDouglasDemand_unique {ι : Type*} [Fintype ι]
    {A q : ℝ} {a w x : ι → ℝ}
    (hA : 0 < A) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1) (hw : ∀ i, 0 < w i)
    (hq : 0 < q) (hx : ∀ i, 0 ≤ x i) (hout : q ≤ cobbDouglas A a x)
    (hopt : w ⬝ᵥ x = cobbDouglasCost A a w q) :
    x = cobbDouglasDemand A a w q := by
  have hdot : w ⬝ᵥ x = ∑ i, w i * x i := by simp only [dotProduct]
  have hpt : ∀ i, a i * (w i * x i / a i) = w i * x i := by
    intro i
    have hai : a i ≠ 0 := ne_of_gt (ha i)
    field_simp
  have hsum_eq : (∑ i, a i * (w i * x i / a i)) = ∑ i, w i * x i :=
    Finset.sum_congr rfl (fun i _ => hpt i)
  have hfactor : ∀ i, (w i * x i / a i) ^ a i = (w i / a i) ^ a i * x i ^ a i := by
    intro i
    have heq : w i * x i / a i = (w i / a i) * x i := by ring
    rw [heq]
    exact Real.mul_rpow (le_of_lt (div_pos (hw i) (ha i))) (hx i)
  have hprod_eq : (∏ i, (w i * x i / a i) ^ a i)
      = (∏ i, (w i / a i) ^ a i) * ∏ i, x i ^ a i := by
    simp only [hfactor, Finset.prod_mul_distrib]
  have hP_nonneg : 0 ≤ ∏ i, (w i / a i) ^ a i :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (le_of_lt (div_pos (hw i) (ha i))) _)
  have hqA' : q / A ≤ ∏ i, x i ^ a i := by
    apply (div_le_iff₀ hA).mpr
    have h := hout
    unfold cobbDouglas at h
    rwa [mul_comm A] at h
  have hamgm : (∏ i, (w i * x i / a i) ^ a i) ≤ ∑ i, a i * (w i * x i / a i) :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ a (fun i => w i * x i / a i)
      (fun i _ => le_of_lt (ha i)) hsum
      (fun i _ => div_nonneg (mul_nonneg (le_of_lt (hw i)) (hx i)) (le_of_lt (ha i)))
  have hCG : cobbDouglasCost A a w q ≤ ∏ i, (w i * x i / a i) ^ a i := by
    unfold cobbDouglasCost
    calc q / A * (∏ i, (w i / a i) ^ a i)
        ≤ (∏ i, x i ^ a i) * ∏ i, (w i / a i) ^ a i :=
          mul_le_mul_of_nonneg_right hqA' hP_nonneg
      _ = (∏ i, (w i / a i) ^ a i) * ∏ i, x i ^ a i := mul_comm _ _
      _ = ∏ i, (w i * x i / a i) ^ a i := hprod_eq.symm
  have hSeq : (∑ i, a i * (w i * x i / a i)) = cobbDouglasCost A a w q :=
    hsum_eq.trans (hdot.symm.trans hopt)
  have heqGS : (∏ i, (w i * x i / a i) ^ a i) = ∑ i, a i * (w i * x i / a i) :=
    le_antisymm hamgm (hSeq.le.trans hCG)
  have hall : ∀ j ∈ Finset.univ, ∀ k ∈ Finset.univ,
      w j * x j / a j = w k * x k / a k :=
    (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ a
      (fun i => w i * x i / a i) (fun i _ => ha i) hsum
      (fun i _ => div_nonneg (mul_nonneg (le_of_lt (hw i)) (hx i)) (le_of_lt (ha i)))).mp
      heqGS
  funext j
  have hall' : ∀ i, w i * x i / a i = w j * x j / a j :=
    fun i => hall i (Finset.mem_univ i) j (Finset.mem_univ j)
  have hsumj : (∑ i, a i * (w i * x i / a i)) = w j * x j / a j := by
    have hthis : (∑ i, a i * (w i * x i / a i)) = ∑ i, a i * (w j * x j / a j) :=
      Finset.sum_congr rfl (fun i _ => congrArg (a i * ·) (hall' i))
    rw [hthis, ← Finset.sum_mul, hsum, one_mul]
  have hzj : w j * x j / a j = cobbDouglasCost A a w q := hsumj.symm.trans hSeq
  have hai : a j ≠ 0 := ne_of_gt (ha j)
  have hwi : w j ≠ 0 := ne_of_gt (hw j)
  have hzj' : w j * x j = cobbDouglasCost A a w q * a j := by
    rwa [div_eq_iff hai] at hzj
  have hgoal : x j * w j = a j * cobbDouglasCost A a w q := by
    calc x j * w j = w j * x j := mul_comm _ _
      _ = cobbDouglasCost A a w q * a j := hzj'
      _ = a j * cobbDouglasCost A a w q := mul_comm _ _
  simp only [cobbDouglasDemand]
  rw [div_mul_eq_mul_div, eq_div_iff hwi]
  exact hgoal

end Domains.Economics.CobbDouglasDemandUnique
