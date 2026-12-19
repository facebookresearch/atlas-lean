/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Chi-square decay for a reversible transition matrix -/

public section

open Matrix Finset ProbabilityTheory
open MathlibExt.Probability.MarkovMixing (tvDist)

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S] [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}

private abbrev energy (π f : S → ℝ) := ∑ x, π x * (f x)^2
private noncomputable abbrev centered (π ν : S → ℝ) := fun x ↦ ν x / π x - 1
private noncomputable abbrev pearson (π ν : S → ℝ) := (∑ x, (ν x)^2 / π x) - 1

omit [DecidableEq S] in
private theorem factor_nonneg : 0 ≤ l2ContractionFactor π P := by
  rw [l2ContractionFactor_eq_sSup]; apply Real.sSup_nonneg
  rintro _ ⟨f, rfl⟩; exact Real.sqrt_nonneg _

private theorem step_bound (hπ : ∀ x, 0 < π x) (hP : P ∈ rowStochastic ℝ S)
    (hrev : IsDetailedBalance π P) {f : S → ℝ} (hm : ∑ x, π x * f x = 0) :
    energy π (P *ᵥ f) ≤ (l2ContractionFactor π P)^2 * energy π f := by
  by_cases h0 : f = 0
  · simp [h0, energy]
  let ratio (v : MeanZeroVector π) := √(energy π (P *ᵥ v.val) / energy π v.val)
  have hpos (v : MeanZeroVector π) : 0 < energy π v.val := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp v.property.1
    exact sum_pos' (fun i _ ↦ mul_nonneg (hπ i).le (sq_nonneg _))
      ⟨x, mem_univ _, mul_pos (hπ x) (sq_pos_of_ne_zero hx)⟩
  have hb : BddAbove (Set.range ratio) := by
    refine ⟨1, ?_⟩; rintro _ ⟨v, rfl⟩
    apply Real.sqrt_le_one.mpr; apply (div_le_one (hpos v)).mpr
    simpa only [energy, weightedPairing_eq_sum, pow_two, mul_assoc] using
      weightedPairing_mulVec_self_le (fun i ↦ (hπ i).le) hP hrev v.val
  let v : MeanZeroVector π := ⟨f, h0, hm⟩
  have hratio : ratio v ≤ l2ContractionFactor π P := by
    simpa only [ratio, l2ContractionFactor_eq_sSup, energy, weightedPairing_eq_sum, pow_two,
      mul_assoc] using le_csSup hb (Set.mem_range_self v)
  exact (div_le_iff₀ (hpos v)).mp (Real.sqrt_le_iff.mp hratio).2

omit [DecidableEq S] in
private theorem centered_energy (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    {ν : S → ℝ} (hν : ∑ x, ν x = 1) : energy π (centered π ν) = pearson π ν := by
  have e (x) : π x * (ν x / π x - 1)^2 = (ν x)^2 / π x - 2 * ν x + π x := by
    field_simp [(hπ x).ne']; ring
  simp only [energy, centered, pearson, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hν, hπ1]
  ring

omit [DecidableEq S] in
private theorem centered_mean (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    {ν : S → ℝ} (hν : ∑ x, ν x = 1) : ∑ x, π x * centered π ν x = 0 := by
  simp only [centered, mul_sub, mul_one, mul_div_cancel₀ _ (hπ _).ne', sum_sub_distrib, hν, hπ1,
    sub_self]

private theorem center_step (hπ : ∀ x, 0 < π x) (hP : P ∈ rowStochastic ℝ S)
    (hr : IsDetailedBalance π P) (ν : S → ℝ) : centered π (ν ᵥ* P) = P *ᵥ centered π ν := by
  funext y
  simp only [centered, vecMul, mulVec, dotProduct, mul_sub, mul_one, sum_sub_distrib,
    sum_row_of_mem_rowStochastic hP, sum_div]
  congr 1; apply sum_congr rfl; intro z _
  field_simp [(hπ y).ne', (hπ z).ne']; linear_combination ν z * hr z y

private theorem decay (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hr : IsDetailedBalance π P) {ν : S → ℝ} (hν : ∑ x, ν x = 1)
    (t : ℕ) : pearson π (ν ᵥ* P ^ t) ≤ (l2ContractionFactor π P ^ t)^2 * pearson π ν := by
  have mass (k : ℕ) : ∑ x, (ν ᵥ* P ^ k) x = 1 := by
    simpa only [dotProduct_one] using vecMul_dotProduct_one_eq_one_rowStochastic
      (pow_mem hP k) ((dotProduct_one ν).trans hν)
  induction t with
  | zero => simp
  | succ k ih =>
    rw [← centered_energy hπ hπ1 (mass (k+1)), pow_succ P, ← vecMul_vecMul, center_step hπ hP hr]
    have h := step_bound hπ hP hr (centered_mean hπ hπ1 (mass k))
    rw [centered_energy hπ hπ1 (mass k)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq (by rw [pow_succ]; ring))

private theorem point_start (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hr : IsDetailedBalance π P) (x : S) (t : ℕ) :
    pearson π ((P ^ t).row x) ≤ (l2ContractionFactor π P ^ t)^2 * ((1 - π x) / π x) := by
  have hδ : ∑ y, (Pi.single x (1 : ℝ)) y = 1 := by simp [Pi.single_apply]
  have hχ : pearson π (Pi.single x 1) = (1 - π x) / π x := by
    simp only [pearson, Pi.single_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, ite_div, zero_div, sum_ite_eq', mem_univ, ite_true]
    field_simp [(hπ x).ne']
  simpa only [single_one_vecMul, hχ] using decay hπ hπ1 hP hr hδ t

omit [DecidableEq S] in
private theorem tv_sq_le_energy (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1) (ν : S → ℝ) :
    (2 * tvDist ν π)^2 ≤ energy π (centered π ν) := by
  have h (y : S) : |ν y - π y|^2 ≤ π y * (π y * (centered π ν y)^2) := by
    apply le_of_eq; rw [sq_abs]; dsimp [centered]; field_simp [(hπ y).ne']
  have hj := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ ↦ (hπ i).le)
    (fun i _ ↦ mul_nonneg (hπ i).le (sq_nonneg _)) (fun i _ ↦ h i)
  rw [hπ1, one_mul] at hj
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hj

/-- **Chi-square and pointwise decay for a finite reversible chain.** Let $P$ be a transition
matrix reversible for a strictly positive probability vector $\pi$, and $L$ its contraction
factor in the mean-zero weighted $L^2$ space. Write $\chi^2(\nu\Vert\pi)=\sum_y\nu(y)^2/\pi(y)-1$.
After $t$ steps, $\chi^2(\nu P^t\Vert\pi)\le L^{2t}\chi^2(\nu\Vert\pi)$ for every initial law
$\nu$. From state $x$, the chi-square bound is $L^{2t}(1-\pi(x))/\pi(x)$, the pointwise error
$|P^t(x,y)/\pi(y)-1|$ is at most $L^t/\sqrt{\pi(x)\pi(y)}$, and total variation is at most
$\tfrac12 L^t\sqrt{(1-\pi(x))/\pi(x)}$. The worst starting-state total variation obeys the same
bound with $\pi(x)$ replaced by $\min_y\pi(y)$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., [§12.2, (12.8) and the proof of Theorem 12.4, (12.12)–(12.13), pp. 163–164](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=179).
The source gives variance contraction and the pointwise bound in the irreducible setting. The
chi-square and total-variation forms here use the variational factor without irreducibility. -/
theorem chi_square_contraction_and_transition_bounds [Nonempty S]
    (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1) (hP : P ∈ rowStochastic ℝ S)
    (hr : IsDetailedBalance π P) (t : ℕ) :
    let L := l2ContractionFactor π P
    let χ := fun ρ : S → ℝ ↦ (∑ y, (ρ y)^2 / π y) - 1
    let πmin := univ.inf' univ_nonempty π
    (∀ ν : PMF S, let ρ := fun y ↦ (ν y).toReal
      χ (ρ ᵥ* P ^ t) ≤ L ^ (2 * t) * χ ρ) ∧
    (∀ x, χ ((P ^ t).row x) ≤ L ^ (2 * t) * ((1 - π x) / π x)) ∧
    (∀ x y, |(P ^ t) x y / π y - 1| ≤ L^t / √(π x * π y)) ∧
    (∀ x, tvDist ((P ^ t).row x) π ≤ 1 / 2 * √((1 - π x) / π x) * L^t) ∧
    univ.sup' univ_nonempty (fun x ↦ tvDist ((P ^ t).row x) π) ≤
      1 / 2 * √((1 - πmin) / πmin) * L^t := by
  intro L χ πmin
  have hL : 0 ≤ L^t := pow_nonneg factor_nonneg _
  have hrow (x) := sum_row_of_mem_rowStochastic (pow_mem hP t) x
  have henergy (x) : energy π (centered π ((P ^ t).row x)) ≤ (L^t)^2 * ((1 - π x) / π x) := by
    rw [centered_energy (ν := (P ^ t).row x) hπ hπ1 (hrow x)]; exact point_start hπ hπ1 hP hr x t
  have htv (x) : tvDist ((P ^ t).row x) π ≤ 1 / 2 * √((1 - π x) / π x) * L^t := by
    have h := Real.le_sqrt_of_sq_le ((tv_sq_le_energy hπ hπ1 _).trans (henergy x))
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL] at h
    linarith
  refine ⟨?_, ?_, ?_, htv, ?_⟩
  · intro ν
    have hν : ∑ y, (ν y).toReal = 1 := by
      have h := congrArg ENNReal.toReal ν.tsum_coe
      simpa only [tsum_fintype, ENNReal.toReal_sum (fun y _ ↦ ν.apply_ne_top y),
        ENNReal.toReal_one] using h
    simpa only [Nat.mul_comm 2 t, pow_mul] using decay hπ hπ1 hP hr hν t
  · intro x; simpa only [Nat.mul_comm 2 t, pow_mul] using point_start hπ hπ1 hP hr x t
  · intro x y
    let g := centered π ((P ^ t).row x)
    have hy : π y * (g y)^2 ≤ energy π g :=
      single_le_sum (fun z _ ↦ mul_nonneg (hπ z).le (sq_nonneg _)) (mem_univ y)
    have h := (hy.trans (henergy x)).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self 1 (hπ x).le) (hπ x).le) (sq_nonneg (L^t)))
    have hx := mul_le_mul_of_nonneg_left h (hπ x).le
    have he : π x * ((L^t)^2 * (1 / π x)) = (L^t)^2 := by field_simp [(hπ x).ne']
    rw [he] at hx
    change |g y| ≤ _
    apply (le_div_iff₀ (Real.sqrt_pos_of_pos (mul_pos (hπ x) (hπ y)))).mpr
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hL).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (hπ x).le (hπ y).le)]
    linarith
  · apply sup'_le; intro x _
    obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' univ_nonempty π
    have hmin : 0 < πmin := by change 0 < univ.inf' _ π; rw [hz]; exact hπ z
    have hle : πmin ≤ π x := inf'_le π (mem_univ x)
    have hratio : (1 - π x) / π x ≤ (1 - πmin) / πmin := by
      simpa [sub_div, (hπ x).ne', hmin.ne'] using
        sub_le_sub_right (one_div_le_one_div_of_le hmin hle) 1
    exact (htv x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (by norm_num)) hL)

end MathlibExt.Probability.AbsoluteSpectralGap
