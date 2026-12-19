/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Hypercontractivity.PBiasedConvexity
public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLpBiased
public import CSLibExt.Complexity.BooleanFunctions.KKL.KKLUniform

/-!
# p-biased Fourier analysis and hypercontractivity

Fourier analysis on `{0, 1}^ι` under the Bernoulli(`p`) product measure, `0 < p < 1`: the
normalized bit `ψ(b) = (b - p) / √(p(1-p))`, the orthonormal characters `φ_S = ∏_{i ∈ S} ψ(ω i)`,
Fourier expansion, Parseval's identity, and the Fourier formulas for variance and influences.

The two-point `p`-biased hypercontractive inequality (`pcx_two_point_value`) is tensorized over
coordinates to give `‖T_ρ f‖₂ ≤ ‖f‖_q` for the `p`-biased noise operator `T_ρ`, whenever
`1 ≤ q ≤ 2` and `ρ² = 4p(1-p)(q - 1)`. This noise rate is not the optimal one for `p ≠ 1/2`; at
`p = 1/2` it is the Bonami–Beckner rate `ρ² = q - 1`. Applied to discrete derivatives, this gives
the per-coordinate estimate used to prove the KKL inequality at `p` (`ptn_capped_hc`); the
remaining optimization over `ρ` is the predicate `ptn_RhoOptimise`, which is not proved here
for any `q > 1/2`.

## Main definitions

* `StatMech.Probability.ptn_psi`, `StatMech.Probability.ptn_pchar`: the normalized bit and the
  `p`-biased characters.
* `StatMech.Probability.ptn_coeff`: the `p`-biased Fourier coefficient `𝔼_p[f φ_S]`.
* `StatMech.Probability.ptn_qnorm`: the `L^q(μ_p)` norm.
* `StatMech.Probability.ptn_kop`: the `p`-biased noise operator, given by its Markov kernel;
  `StatMech.Probability.ptn_noiseOp` is the same operator defined on the Fourier side
  (`ptn_kop_eq_noiseOp`).
* `StatMech.Probability.ptn_RhoOptimise`: the KKL inequality with constant `2` on `(1/2, q)`,
  with the capped per-coordinate estimate as a hypothesis.

## Main results

* `StatMech.Probability.ptn_expansion`, `StatMech.Probability.ptn_parseval`: Fourier inversion
  and Parseval's identity under `μ_p`.
* `StatMech.Probability.ptn_var_eq_fourierWeight`,
  `StatMech.Probability.ptn_totalInfl_eq_fourierWeight`: variance and total influence in
  Fourier form.
* `StatMech.Probability.ptn_tensorStep_of_twoPoint`: the induction step from any one-coordinate
  inequality on nonnegative functions.
* `StatMech.Probability.ptn_hypercontractivity_fin`: `p`-biased hypercontractivity on
  `{0, 1}^n`.
* `StatMech.Probability.ptn_lowDegreeWeight`: its Fourier form
  `∑_S ρ^{2|S|} f̂(S)² ≤ ‖f‖_q²` on any finite index type.
* `StatMech.Probability.ptn_capped_hc`: the capped per-coordinate estimate under `μ_p`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, Chapters 8
  and 10.
* K. Oleszkiewicz, *On a nonsymmetric version of the Khinchine–Kahane inequality*, Progr.
  Probab. 56 (2003).
-/

@[expose] public section

open scoped BigOperators
open Finset
open Real

namespace StatMech.Probability

open StatMech StatMech.OSSS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `0/1` value of a bit. -/
def ptn_val (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem ptn_val_true : ptn_val true = 1 := rfl
@[simp] theorem ptn_val_false : ptn_val false = 0 := rfl

/-- The standard deviation `√(p(1-p))` of a Bernoulli(`p`) bit. -/
noncomputable def ptn_sigma (p : ℝ) : ℝ := Real.sqrt (p * (1 - p))

theorem ptn_sigma_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < ptn_sigma p :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem ptn_sigma_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ptn_sigma p ^ 2 = p * (1 - p) := by
  unfold ptn_sigma; rw [Real.sq_sqrt (by nlinarith)]

/-- The normalized Bernoulli(`p`) bit `ψ(b) = (b - p) / √(p(1-p))`, which has mean `0` and variance
  `1`. -/
noncomputable def ptn_psi (p : ℝ) (b : Bool) : ℝ := (ptn_val b - p) / ptn_sigma p

theorem ptn_psi_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * ptn_psi p false + p * ptn_psi p true = 0 := by
  unfold ptn_psi
  have hσ : ptn_sigma p ≠ 0 := (ptn_sigma_pos hp0 hp1).ne'
  simp only [ptn_val_false, ptn_val_true]
  field_simp
  ring

theorem ptn_psi_sq_mean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * ptn_psi p false ^ 2 + p * ptn_psi p true ^ 2 = 1 := by
  unfold ptn_psi
  have hσ2 : ptn_sigma p ^ 2 = p * (1 - p) := ptn_sigma_sq hp0 hp1
  have hσ : ptn_sigma p ≠ 0 := (ptn_sigma_pos hp0 hp1).ne'
  simp only [ptn_val_false, ptn_val_true]
  rw [div_pow, div_pow]
  field_simp
  nlinarith [hσ2]

/-- Expectations of product functions factor under the product measure. -/
theorem ptn_expect_prod (p : ℝ) (h : ι → Bool → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => ∏ e : ι, h e (ω e))
      = ∏ e : ι, ((1 - p) * h e false + p * h e true) := by
  unfold OSSS.expect OSSS.weight OSSS.bernoulliWeight
  have hstep : ∀ ω : ConfigSpace ι,
      (∏ e : ι, (if ω e then p else 1 - p)) * ∏ e : ι, h e (ω e)
        = ∏ e : ι, ((if ω e then p else 1 - p) * h e (ω e)) := by
    intro ω; rw [← Finset.prod_mul_distrib]
  simp_rw [hstep]
  rw [← Fintype.prod_sum (fun (e : ι) (c : Bool) => (if c then p else 1 - p) * h e c)]
  apply Finset.prod_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The `p`-biased character `φ_S(ω) = ∏_{i ∈ S} ψ(ω i)`. -/
noncomputable def ptn_pchar (p : ℝ) (S : Finset ι) (ω : ConfigSpace ι) : ℝ :=
  ∏ i ∈ S, ptn_psi p (ω i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem ptn_pchar_empty (p : ℝ) (ω : ConfigSpace ι) :
    ptn_pchar p (∅ : Finset ι) ω = 1 := by simp [ptn_pchar]

theorem ptn_pchar_as_univ (p : ℝ) (S : Finset ι) (ω : ConfigSpace ι) :
    ptn_pchar p S ω = ∏ i : ι, (if i ∈ S then ptn_psi p (ω i) else 1) := by
  unfold ptn_pchar; rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- The `p`-biased characters are orthonormal in `L²(μ_p)`. -/
theorem ptn_orthonormal {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => ptn_pchar p S ω * ptn_pchar p T ω)
      = if S = T then 1 else 0 := by
  have hmean := ptn_psi_mean hp0 hp1
  have hsq := ptn_psi_sq_mean hp0 hp1
  have hprod : (fun ω : ConfigSpace ι => ptn_pchar p S ω * ptn_pchar p T ω)
      = (fun ω => ∏ e : ι,
          ((if e ∈ S then ptn_psi p (ω e) else 1) * (if e ∈ T then ptn_psi p (ω e) else 1))) := by
    funext ω
    rw [ptn_pchar_as_univ, ptn_pchar_as_univ, ← Finset.prod_mul_distrib]
  rw [hprod]
  rw [ptn_expect_prod p (fun e b => (if e ∈ S then ptn_psi p b else 1) *
      (if e ∈ T then ptn_psi p b else 1))]
  have hfac : ∀ e : ι,
      (1 - p) * ((if e ∈ S then ptn_psi p false else 1) * (if e ∈ T then ptn_psi p false else 1))
        + p * ((if e ∈ S then ptn_psi p true else 1) * (if e ∈ T then ptn_psi p true else 1))
        = if e ∈ S ↔ e ∈ T then 1 else 0 := by
    intro e
    by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;>
      simp only [hS, hT, ite_true, ite_false, one_mul, mul_one, iff_true, iff_false,
        iff_self, not_true_eq_false]
    · nlinarith [hsq]
    · linarith [hmean]
    · linarith [hmean]
    · ring
  simp_rw [hfac]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro e _; rw [ite_eq_left Iff.rfl]
  · rw [ite_eq_right hST]
    have : ∃ e : ι, ¬ (e ∈ S ↔ e ∈ T) := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hST (Finset.ext (fun e => h e))
    obtain ⟨e, he⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [ite_eq_right he])

/-- The `p`-biased Fourier coefficient `f̂(S) = 𝔼_p[f φ_S]`. -/
noncomputable def ptn_coeff (p : ℝ) (f : ConfigSpace ι → ℝ) (S : Finset ι) : ℝ :=
  OSSS.expect (OSSS.bernoulliWeight p) (fun ω => f ω * ptn_pchar p S ω)

theorem ptn_coeff_empty (p : ℝ) (f : ConfigSpace ι → ℝ) :
    ptn_coeff p f ∅ = OSSS.expect (OSSS.bernoulliWeight p) f := by
  unfold ptn_coeff; congr 1; funext ω; rw [ptn_pchar_empty, mul_one]

omit [DecidableEq ι] in
theorem ptn_repro_kernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : ConfigSpace ι) :
    (∑ S : Finset ι, ptn_pchar p S x * ptn_pchar p S y)
      = if x = y then 1 / OSSS.weight (OSSS.bernoulliWeight p) x else 0 := by
  have hσ2 : ptn_sigma p ^ 2 = p * (1 - p) := ptn_sigma_sq hp0 hp1
  have hσ : ptn_sigma p ≠ 0 := (ptn_sigma_pos hp0 hp1).ne'
  have hpt : ∀ S : Finset ι, ptn_pchar p S x * ptn_pchar p S y
      = ∏ i ∈ S, (ptn_psi p (x i) * ptn_psi p (y i)) := by
    intro S; unfold ptn_pchar; rw [← Finset.prod_mul_distrib]
  simp_rw [hpt]
  have hpow : (univ : Finset (Finset ι)) = (univ : Finset ι).powerset := by ext S; simp
  rw [hpow, ← Finset.prod_one_add]
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hpsi0sq : ptn_psi p false ^ 2 = p / (1 - p) := by
    unfold ptn_psi; rw [div_pow, ptn_val_false, hσ2]
    rw [show ((0 : ℝ) - p) ^ 2 = p ^ 2 by ring]
    rw [pow_two, mul_div_assoc]
    field_simp
  have hpsi1sq : ptn_psi p true ^ 2 = (1 - p) / p := by
    unfold ptn_psi; rw [div_pow, ptn_val_true, hσ2]
    rw [pow_two (1 - p)]
    field_simp
  have hpsicross : ptn_psi p false * ptn_psi p true = -1 := by
    unfold ptn_psi; rw [div_mul_div_comm, ptn_val_false, ptn_val_true,
      ← pow_two, hσ2]
    rw [show ((0 : ℝ) - p) * (1 - p) = -(p * (1-p)) by ring]
    rw [neg_div, div_self (by nlinarith)]
  have hfac : ∀ i : ι, (1 + ptn_psi p (x i) * ptn_psi p (y i))
      = if x i = y i then 1 / (if x i then p else 1 - p) else 0 := by
    intro i
    cases hx : x i <;> cases hy : y i <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, Bool.true_eq_false]
    · rw [show ptn_psi p false * ptn_psi p false = ptn_psi p false ^ 2 by ring, hpsi0sq]
      field_simp; ring
    · rw [hpsicross]; ring
    · rw [mul_comm, hpsicross]; ring
    · rw [show ptn_psi p true * ptn_psi p true = ptn_psi p true ^ 2 by ring, hpsi1sq]
      field_simp; ring
  simp_rw [hfac]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl]
    rw [show OSSS.weight (OSSS.bernoulliWeight p) x = ∏ i : ι, (if x i then p else 1 - p) from rfl]
    simp only [one_div, ite_true]
    rw [← Finset.prod_inv_distrib]
  · rw [ite_eq_right hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])

/-- Fourier inversion under `μ_p`: `f = ∑_S f̂(S) φ_S` for `0 < p < 1`. -/
theorem ptn_expansion {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ConfigSpace ι → ℝ) (x : ConfigSpace ι) :
    (∑ S : Finset ι, ptn_coeff p f S * ptn_pchar p S x) = f x := by
  calc (∑ S : Finset ι, ptn_coeff p f S * ptn_pchar p S x)
      = ∑ S : Finset ι,
          (∑ y : ConfigSpace ι, OSSS.weight (OSSS.bernoulliWeight p) y * (f y * ptn_pchar p S y))
            * ptn_pchar p S x := by
        apply Finset.sum_congr rfl; intro S _; rfl
    _ = ∑ y : ConfigSpace ι, OSSS.weight (OSSS.bernoulliWeight p) y * f y
          * (∑ S : Finset ι, ptn_pchar p S y * ptn_pchar p S x) := by
        rw [show (∑ S : Finset ι, (∑ y : ConfigSpace ι,
              OSSS.weight (OSSS.bernoulliWeight p) y * (f y * ptn_pchar p S y)) * ptn_pchar p S x)
            = ∑ S : Finset ι, ∑ y : ConfigSpace ι,
              OSSS.weight (OSSS.bernoulliWeight p) y * f y * (ptn_pchar p S y * ptn_pchar p S x)
            from by apply Finset.sum_congr rfl; intro S _; rw [Finset.sum_mul];
                    apply Finset.sum_congr rfl; intro y _; ring]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]
    _ = ∑ y : ConfigSpace ι, OSSS.weight (OSSS.bernoulliWeight p) y * f y
          * (if y = x then 1 / OSSS.weight (OSSS.bernoulliWeight p) y else 0) := by
        apply Finset.sum_congr rfl; intro y _
        rw [ptn_repro_kernel hp0 hp1 y x]
    _ = f x := by
        rw [Finset.sum_eq_single x]
        · rw [ite_eq_left rfl]
          have hw : OSSS.weight (OSSS.bernoulliWeight p) x ≠ 0 := by
            rw [show OSSS.weight (OSSS.bernoulliWeight p) x = ∏ i : ι,
                (if x i then p else 1 - p) from rfl]
            apply Finset.prod_ne_zero_iff.mpr
            intro i _; cases x i <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
              first | exact hp0.ne' | (intro h; linarith)
          field_simp
        · intro y _ hyx; rw [ite_eq_right hyx, mul_zero]
        · intro h; exact absurd (Finset.mem_univ x) h

theorem ptn_expect_finsetSum {κ : Type*} (p : ℝ) (s : Finset κ) (g : κ → ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => ∑ k ∈ s, g k ω)
      = ∑ k ∈ s, OSSS.expect (OSSS.bernoulliWeight p) (g k) := by
  unfold OSSS.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- For a finite coordinate type `ι` with decidable equality, `0 < p < 1`, coefficient families
  `a, b` on `s` and `T` injective on `s`:
  `𝔼_p[(∑_{S ∈ s} a S φ_{T S}) (∑_{U ∈ s} b U φ_{T U})] = ∑_{S ∈ s} a S b S`. -/
private theorem ptn_expect_sum_pchar_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (s : Finset (Finset ι)) (a b : Finset ι → ℝ) (T : Finset ι → Finset ι)
    (hTinj : Set.InjOn T s) :
    OSSS.expect (OSSS.bernoulliWeight p)
        (fun ω => (∑ S ∈ s, a S * ptn_pchar p (T S) ω) * (∑ U ∈ s, b U * ptn_pchar p (T U) ω))
      = ∑ S ∈ s, a S * b S := by
  rw [show (fun ω : ConfigSpace ι =>
        (∑ S ∈ s, a S * ptn_pchar p (T S) ω) * (∑ U ∈ s, b U * ptn_pchar p (T U) ω))
      = (fun ω => ∑ S ∈ s, ∑ U ∈ s,
          (a S * b U) * (ptn_pchar p (T S) ω * ptn_pchar p (T U) ω)) from ?_]
  · rw [ptn_expect_finsetSum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [ptn_expect_finsetSum]
    have hterm : ∀ U ∈ s,
        OSSS.expect (OSSS.bernoulliWeight p)
          (fun ω => a S * b U * (ptn_pchar p (T S) ω * ptn_pchar p (T U) ω))
          = a S * b U * (if T S = T U then 1 else 0) := by
      intro U _; rw [OSSS.expect_const_mul, ptn_orthonormal hp0 hp1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single_of_mem S hS]
    · rw [ite_eq_left rfl, mul_one]
    · intro U hU hUS
      have hne : T S ≠ T U := fun h => hUS (hTinj hU hS h.symm)
      rw [ite_eq_right hne, mul_zero]
  · funext ω; rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro U _; ring

/-- Parseval's identity under `μ_p`: `𝔼_p[f g] = ∑_S f̂(S) ĝ(S)`. -/
theorem ptn_parseval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f g : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => f ω * g ω)
      = ∑ S : Finset ι, ptn_coeff p f S * ptn_coeff p g S := by
  have hf : (fun ω : ConfigSpace ι => f ω * g ω)
      = (fun ω => (∑ S : Finset ι, ptn_coeff p f S * ptn_pchar p S ω)
                  * (∑ T : Finset ι, ptn_coeff p g T * ptn_pchar p T ω)) := by
    funext ω; rw [ptn_expansion hp0 hp1 f ω, ptn_expansion hp0 hp1 g ω]
  rw [hf, ptn_expect_sum_pchar_mul hp0 hp1 univ (ptn_coeff p f) (ptn_coeff p g) (fun S => S)
    (fun _ _ _ _ h => h)]

theorem ptn_parseval_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (f ω) ^ 2)
      = ∑ S : Finset ι, (ptn_coeff p f S) ^ 2 := by
  rw [show (fun ω : ConfigSpace ι => (f ω) ^ 2) = (fun ω => f ω * f ω) from by funext ω; ring]
  rw [ptn_parseval hp0 hp1 f f]
  apply Finset.sum_congr rfl; intro S _; rw [sq]

/-- The variance under `μ_p` is the Fourier weight off the empty set. -/
theorem ptn_var_eq_fourierWeight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : ConfigSpace ι → ℝ) :
    OSSS.var (OSSS.bernoulliWeight p) f
      = ∑ S ∈ (univ.erase (∅ : Finset ι)), (ptn_coeff p f S) ^ 2 := by
  unfold OSSS.var OSSS.cov
  rw [show (fun ω : ConfigSpace ι => f ω * f ω) = (fun ω => (f ω) ^ 2) from by funext ω; ring]
  rw [ptn_parseval_sq hp0 hp1 f]
  rw [← Finset.add_sum_erase univ (fun S => (ptn_coeff p f S) ^ 2) (Finset.mem_univ (∅ : Finset ι))]
  rw [ptn_coeff_empty]
  ring

theorem ptn_psi_jump {p : ℝ} :
    ptn_psi p true - ptn_psi p false = 1 / ptn_sigma p := by
  unfold ptn_psi; rw [ptn_val_true, ptn_val_false, div_sub_div_same]
  congr 1; ring

omit [Fintype ι] in
theorem ptn_pchar_deriv {p : ℝ} (S : Finset ι) (e : ι)
    (ω : ConfigSpace ι) :
    ptn_pchar p S (StatMech.setOpen e ω) - ptn_pchar p S (StatMech.setClosed e ω)
      = if e ∈ S then (1 / ptn_sigma p) * ptn_pchar p (S.erase e) ω else 0 := by
  by_cases he : e ∈ S
  · rw [ite_eq_left he]
    unfold ptn_pchar
    rw [← Finset.prod_erase_mul S _ he, ← Finset.prod_erase_mul S _ he]
    have hprodO : (∏ i ∈ S.erase e, ptn_psi p (StatMech.setOpen e ω i))
        = ∏ i ∈ S.erase e, ptn_psi p (ω i) := by
      apply Finset.prod_congr rfl
      intro i hi; rw [StatMech.setOpen_of_ne (Finset.ne_of_mem_erase hi)]
    have hprodC : (∏ i ∈ S.erase e, ptn_psi p (StatMech.setClosed e ω i))
        = ∏ i ∈ S.erase e, ptn_psi p (ω i) := by
      apply Finset.prod_congr rfl
      intro i hi; rw [StatMech.setClosed_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprodO, hprodC, StatMech.setOpen_self, StatMech.setClosed_self]
    rw [← mul_sub, ptn_psi_jump]
    ring
  · rw [ite_eq_right he]
    unfold ptn_pchar
    have : (∏ i ∈ S, ptn_psi p (StatMech.setOpen e ω i))
        = ∏ i ∈ S, ptn_psi p (StatMech.setClosed e ω i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hie : i ≠ e := fun h => he (h ▸ hi)
      rw [StatMech.setOpen_of_ne hie, StatMech.setClosed_of_ne hie]
    rw [this, sub_self]

theorem ptn_deriv_fourier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ConfigSpace ι → ℝ) (e : ι) (ω : ConfigSpace ι) :
    f (StatMech.setOpen e ω) - f (StatMech.setClosed e ω)
      = ∑ S ∈ univ.filter (fun S => e ∈ S),
          (ptn_coeff p f S / ptn_sigma p) * ptn_pchar p (S.erase e) ω := by
  have hO : f (StatMech.setOpen e ω)
      = ∑ S : Finset ι, ptn_coeff p f S * ptn_pchar p S (StatMech.setOpen e ω) := by
    rw [ptn_expansion hp0 hp1]
  have hC : f (StatMech.setClosed e ω)
      = ∑ S : Finset ι, ptn_coeff p f S * ptn_pchar p S (StatMech.setClosed e ω) := by
    rw [ptn_expansion hp0 hp1]
  rw [hO, hC, ← Finset.sum_sub_distrib]
  have hterm : ∀ S : Finset ι,
      ptn_coeff p f S * ptn_pchar p S (StatMech.setOpen e ω)
        - ptn_coeff p f S * ptn_pchar p S (StatMech.setClosed e ω)
        = if e ∈ S then (ptn_coeff p f S / ptn_sigma p) * ptn_pchar p (S.erase e) ω else 0 := by
    intro S; rw [← mul_sub, ptn_pchar_deriv]
    by_cases he : e ∈ S
    · rw [ite_eq_left he, ite_eq_left he]; rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; ring
    · rw [ite_eq_right he, ite_eq_right he, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_filter]

theorem ptn_expect_sum_pchar_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (s : Finset (Finset ι)) (a : Finset ι → ℝ) (T : Finset ι → Finset ι)
    (hTinj : Set.InjOn T s) :
    OSSS.expect (OSSS.bernoulliWeight p)
        (fun ω => (∑ S ∈ s, a S * ptn_pchar p (T S) ω) ^ 2)
      = ∑ S ∈ s, (a S) ^ 2 := by
  simp only [sq]
  exact ptn_expect_sum_pchar_mul hp0 hp1 s a a T hTinj

/-- The influence of `e` on a Boolean function under `μ_p` is `∑_{S ∋ e} f̂(S)² / (p(1-p))`. -/
theorem ptn_infl_eq_fourierWeight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (φ : ConfigSpace ι → Bool) (e : ι) :
    OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e
      = (1 / (ptn_sigma p) ^ 2) * ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 := by
  set g := fun ω : ConfigSpace ι => if φ ω then (1 : ℝ) else 0 with hg
  unfold OSSS.infl
  have habs : (fun ω => |g (StatMech.setOpen e ω) - g (StatMech.setClosed e ω)|)
      = (fun ω => (g (StatMech.setOpen e ω) - g (StatMech.setClosed e ω)) ^ 2) := by
    funext ω; exact khc_abs_diff_indicator φ e ω
  rw [habs]
  have hd : (fun ω : ConfigSpace ι => (g (StatMech.setOpen e ω) - g (StatMech.setClosed e ω)) ^ 2)
      = (fun ω => (∑ S ∈ univ.filter (fun S => e ∈ S),
          (ptn_coeff p g S / ptn_sigma p) * ptn_pchar p (S.erase e) ω) ^ 2) := by
    funext ω; rw [ptn_deriv_fourier hp0 hp1 g e ω]
  rw [hd, ptn_expect_sum_pchar_sq hp0 hp1 _ _ (fun S => S.erase e) (khc_erase_injOn e)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [div_pow, one_div, ← div_eq_inv_mul]

/-- The total influence of a Boolean function under `μ_p` is `∑_S |S| f̂(S)² / (p(1-p))`. -/
theorem ptn_totalInfl_eq_fourierWeight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (φ : ConfigSpace ι → Bool) :
    totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
      = (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ)
          * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 := by
  set c := fun S : Finset ι => (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2 with hc
  unfold totalInfl
  have hinfl : ∀ e : ι,
      OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e
        = (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (if e ∈ S then c S else 0) := by
    intro e; rw [ptn_infl_eq_fourierWeight hp0 hp1, Finset.sum_filter]
  simp_rw [hinfl]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hc, nsmul_eq_mul]

/-- The `q`-th moment `𝔼_p |f|^q`. -/
noncomputable def ptn_qnormPow (p q : ℝ) (f : ConfigSpace ι → ℝ) : ℝ :=
  OSSS.expect (OSSS.bernoulliWeight p) (fun ω => |f ω| ^ q)

/-- The `L^q(μ_p)` norm `(𝔼_p |f|^q)^{1/q}`. -/
noncomputable def ptn_qnorm (p q : ℝ) (f : ConfigSpace ι → ℝ) : ℝ :=
  (ptn_qnormPow p q f) ^ (1 / q)

theorem ptn_qnormPow_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) (f : ConfigSpace ι → ℝ) :
    0 ≤ ptn_qnormPow p q f := by
  exact OSSS.expect_nonneg (bernoulliWeight_isProbWeight hp0 hp1)
    (fun ω => Real.rpow_nonneg (abs_nonneg _) q)

theorem ptn_qnorm_rpow_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {q : ℝ} (hq : q ≠ 0)
    (f : ConfigSpace ι → ℝ) :
    ptn_qnorm p q f ^ q = ptn_qnormPow p q f := by
  unfold ptn_qnorm
  rw [← Real.rpow_mul (ptn_qnormPow_nonneg hp0 hp1 q f), one_div, inv_mul_cancel₀ hq,
    Real.rpow_one]

/-- The `p`-biased noise operator on the Fourier side: `T_ρ f = ∑_S ρ^{|S|} f̂(S) φ_S`. -/
noncomputable def ptn_noiseOp (p ρ : ℝ) (f : ConfigSpace ι → ℝ) : ConfigSpace ι → ℝ :=
  fun ω => ∑ S : Finset ι, (ρ ^ S.card * ptn_coeff p f S) * ptn_pchar p S ω

theorem ptn_noiseOp_l2sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (f : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (ptn_noiseOp p ρ f ω) ^ 2)
      = ∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2 := by
  unfold ptn_noiseOp
  have hT : Set.InjOn (fun S : Finset ι => S) ↑(univ : Finset (Finset ι)) :=
    fun _ _ _ _ h => h
  rw [ptn_expect_sum_pchar_sq hp0 hp1 univ (fun S => ρ ^ S.card * ptn_coeff p f S)
      (fun S => S) hT]
  apply Finset.sum_congr rfl; intro S _; ring

theorem ptn_qnormPow2_eq_expect_sq {p : ℝ} (f : ConfigSpace ι → ℝ) :
    ptn_qnormPow p 2 f = OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (f ω) ^ 2) := by
  unfold ptn_qnormPow
  congr 1; funext ω
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

theorem ptn_qnorm2_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ConfigSpace ι → ℝ) :
    (ptn_qnorm p 2 f) ^ 2 = ptn_qnormPow p 2 f := by
  rw [show (ptn_qnorm p 2 f) ^ 2 = (ptn_qnorm p 2 f) ^ (2 : ℝ) from by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  exact ptn_qnorm_rpow_self hp0 hp1 (by norm_num) f

theorem ptn_sum_cons_split {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (n + 1) → Bool) → M) :
    (∑ y : Fin (n + 1) → Bool, F y)
      = ∑ c : Bool, ∑ ω' : Fin n → Bool, F (Fin.cons c ω') := by
  rw [← Fintype.sum_prod_type (fun q : Bool × (Fin n → Bool) => F (Fin.cons q.1 q.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool))
    (fun q => F (Fin.cons q.1 q.2)) F (fun _ => rfl)).symm

theorem ptn_expect_cons_split {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) f
      = (1 - p) * OSSS.expect (OSSS.bernoulliWeight p)
          (fun ω' : Fin n → Bool => f (Fin.cons false ω'))
        + p * OSSS.expect (OSSS.bernoulliWeight p)
            (fun ω' : Fin n → Bool => f (Fin.cons true ω')) := by
  unfold OSSS.expect
  rw [ptn_sum_cons_split (fun y => OSSS.weight (OSSS.bernoulliWeight p) y * f y), Fintype.sum_bool]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [show (∑ x : Fin n → Bool,
      (1 - p) * (OSSS.weight (OSSS.bernoulliWeight p) x * f (Fin.cons false x)))
        + ∑ x : Fin n → Bool, p * (OSSS.weight (OSSS.bernoulliWeight p) x * f (Fin.cons true x))
      = ∑ x : Fin n → Bool,
          ((1 - p) * (OSSS.weight (OSSS.bernoulliWeight p) x * f (Fin.cons false x))
          + p * (OSSS.weight (OSSS.bernoulliWeight p) x * f (Fin.cons true x)))
      from (Finset.sum_add_distrib).symm]
  rw [show (∑ ω' : Fin n → Bool,
      OSSS.weight (OSSS.bernoulliWeight p) (Fin.cons true ω') * f (Fin.cons true ω'))
        + ∑ ω' : Fin n → Bool, OSSS.weight (OSSS.bernoulliWeight p) (Fin.cons false ω') * f
            (Fin.cons false ω')
      = ∑ ω' : Fin n → Bool,
          (OSSS.weight (OSSS.bernoulliWeight p) (Fin.cons true ω') * f (Fin.cons true ω')
          + OSSS.weight (OSSS.bernoulliWeight p) (Fin.cons false ω') * f (Fin.cons false ω'))
      from (Finset.sum_add_distrib).symm]
  apply Finset.sum_congr rfl
  intro ω' _
  have hwc : ∀ c : Bool, OSSS.weight (OSSS.bernoulliWeight p) (Fin.cons c ω')
      = OSSS.bernoulliWeight p (0 : Fin (n+1)) c * OSSS.weight (OSSS.bernoulliWeight p) ω' := by
    intro c
    unfold OSSS.weight
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, OSSS.bernoulliWeight]
  rw [hwc false, hwc true]
  unfold OSSS.bernoulliWeight
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The one-coordinate noise kernel: keep the bit with probability `ρ`, otherwise resample it from
  Bernoulli(`p`). -/
noncomputable def ptn_kbit (p ρ : ℝ) (x y : Bool) : ℝ :=
  ρ * (if x = y then 1 else 0) + (1 - ρ) * (if y then p else 1 - p)

/-- The product noise kernel on `{0, 1}^ι`. -/
noncomputable def ptn_kernel (p ρ : ℝ) (x y : ConfigSpace ι) : ℝ :=
  ∏ i : ι, ptn_kbit p ρ (x i) (y i)

/-- The `p`-biased noise operator `T_ρ f (x) = ∑_y K_ρ(x, y) f y`, defined by its Markov kernel. -/
noncomputable def ptn_kop (p ρ : ℝ) (f : ConfigSpace ι → ℝ) : ConfigSpace ι → ℝ :=
  fun x => ∑ y : ConfigSpace ι, ptn_kernel p ρ x y * f y

theorem ptn_kop_pchar_apply {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (S : Finset ι)
    (x : ConfigSpace ι) :
    ptn_kop p ρ (ptn_pchar p S) x = ρ ^ S.card * ptn_pchar p S x := by
  have hmean := ptn_psi_mean hp0 hp1
  unfold ptn_kop ptn_kernel ptn_pchar
  have hchar : ∀ y : ConfigSpace ι, (∏ i ∈ S, ptn_psi p (y i))
      = ∏ i : ι, (if i ∈ S then ptn_psi p (y i) else 1) := by
    intro y; rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hchar]
  have hcomb : ∀ y : ConfigSpace ι,
      (∏ i : ι, ptn_kbit p ρ (x i) (y i)) * (∏ i : ι, (if i ∈ S then ptn_psi p (y i) else 1))
        = ∏ i : ι, (ptn_kbit p ρ (x i) (y i) * (if i ∈ S then ptn_psi p (y i) else 1)) := by
    intro y; rw [← Finset.prod_mul_distrib]
  simp_rw [hcomb]
  rw [← Fintype.prod_sum (fun (i : ι) (c : Bool) =>
        ptn_kbit p ρ (x i) c * (if i ∈ S then ptn_psi p c else 1))]
  have hfac : ∀ i : ι,
      (∑ c : Bool, ptn_kbit p ρ (x i) c * (if i ∈ S then ptn_psi p c else 1))
        = if i ∈ S then ρ * ptn_psi p (x i) else 1 := by
    intro i
    unfold ptn_kbit
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      rw [Fintype.sum_bool]
      cases hx : x i <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_eq_false] <;>
        linear_combination (1 - ρ) * hmean
    · simp only [hi, ite_false, mul_one]
      rw [Fintype.sum_bool]
      cases hx : x i <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Bool.true_eq_false] <;> ring
  simp_rw [hfac]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_mul_distrib, Finset.prod_const]

theorem ptn_kop_finsetSum {κ : Type*} (p ρ : ℝ) (s : Finset κ) (g : κ → ConfigSpace ι → ℝ) :
    ptn_kop p ρ (fun x => ∑ k ∈ s, g k x) = fun x => ∑ k ∈ s, ptn_kop p ρ (g k) x := by
  funext x; unfold ptn_kop; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

theorem ptn_kop_const_mul (p ρ c : ℝ) (g : ConfigSpace ι → ℝ) :
    ptn_kop p ρ (fun x => c * g x) = fun x => c * ptn_kop p ρ g x := by
  funext x; unfold ptn_kop; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _; ring

/-- The kernel and Fourier definitions of the `p`-biased noise operator agree for `0 < p < 1`. -/
theorem ptn_kop_eq_noiseOp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (f : ConfigSpace ι → ℝ) :
    ptn_kop p ρ f = ptn_noiseOp p ρ f := by
  have hf : f = (fun x => ∑ S : Finset ι, ptn_coeff p f S * ptn_pchar p S x) := by
    funext x; rw [ptn_expansion hp0 hp1]
  conv_lhs => rw [hf]
  rw [ptn_kop_finsetSum]
  funext x
  unfold ptn_noiseOp
  simp_rw [ptn_kop_const_mul p ρ (ptn_coeff p f _) (ptn_pchar p _)]
  apply Finset.sum_congr rfl
  intro S _
  rw [ptn_kop_pchar_apply hp0 hp1]
  ring

theorem ptn_expect_sq_lincomb (p a b : ℝ) (u v : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (a * u ω + b * v ω) ^ 2)
      = a ^ 2 * OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (u ω) ^ 2)
        + 2 * a * b * OSSS.expect (OSSS.bernoulliWeight p) (fun ω => u ω * v ω)
        + b ^ 2 * OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (v ω) ^ 2) := by
  rw [show (fun ω : ConfigSpace ι => (a * u ω + b * v ω) ^ 2)
      = (fun ω => a ^ 2 * (u ω) ^ 2 + (2 * a * b) * (u ω * v ω) + b ^ 2 * (v ω) ^ 2)
    from by funext ω; ring]
  rw [OSSS.expect_add, OSSS.expect_add, OSSS.expect_const_mul, OSSS.expect_const_mul,
    OSSS.expect_const_mul]

theorem ptn_expect_inner_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun ω => u ω * v ω)
      ≤ Real.sqrt (OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (u ω) ^ 2))
        * Real.sqrt (OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (v ω) ^ 2)) := by
  set W := fun ω : ConfigSpace ι => OSSS.weight (OSSS.bernoulliWeight p) ω with hW
  have hWnn : ∀ ω, 0 ≤ W ω := fun ω =>
    Finset.prod_nonneg (fun e _ => (bernoulliWeight_isProbWeight hp0 hp1).nonneg e (ω e))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ConfigSpace ι))
    (fun ω => Real.sqrt (W ω) * u ω) (fun ω => Real.sqrt (W ω) * v ω)
  have hsqW : ∀ ω, Real.sqrt (W ω) * Real.sqrt (W ω) = W ω := fun ω =>
    Real.mul_self_sqrt (hWnn ω)
  have he1 : (∑ ω : ConfigSpace ι, (Real.sqrt (W ω) * u ω) * (Real.sqrt (W ω) * v ω))
      = OSSS.expect (OSSS.bernoulliWeight p) (fun ω => u ω * v ω) := by
    unfold OSSS.expect; apply Finset.sum_congr rfl
    intro ω _; rw [show (Real.sqrt (W ω) * u ω) * (Real.sqrt (W ω) * v ω)
        = (Real.sqrt (W ω) * Real.sqrt (W ω)) * (u ω * v ω) by ring, hsqW]
  have he2 : (∑ ω : ConfigSpace ι, (Real.sqrt (W ω) * u ω) ^ 2)
      = OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (u ω) ^ 2) := by
    unfold OSSS.expect; apply Finset.sum_congr rfl
    intro ω _; rw [mul_pow, Real.sq_sqrt (hWnn ω)]
  have he3 : (∑ ω : ConfigSpace ι, (Real.sqrt (W ω) * v ω) ^ 2)
      = OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (v ω) ^ 2) := by
    unfold OSSS.expect; apply Finset.sum_congr rfl
    intro ω _; rw [mul_pow, Real.sq_sqrt (hWnn ω)]
  rw [he1, he2, he3] at hcs
  set Euv := OSSS.expect (OSSS.bernoulliWeight p) (fun ω => u ω * v ω)
  set Eu := OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (u ω) ^ 2) with hEu
  set Ev := OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (v ω) ^ 2) with hEv
  have hEunn : 0 ≤ Eu :=
    OSSS.expect_nonneg (bernoulliWeight_isProbWeight hp0 hp1) (fun ω => sq_nonneg _)
  calc Euv ≤ Real.sqrt (Euv ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ Real.sqrt (Eu * Ev) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt Eu * Real.sqrt Ev := Real.sqrt_mul hEunn Ev

theorem ptn_kernel_cons {n : ℕ} (p ρ : ℝ) (a c : Bool) (ω ω' : Fin n → Bool) :
    ptn_kernel p ρ (Fin.cons a ω) (Fin.cons c ω')
      = ptn_kbit p ρ a c * ptn_kernel p ρ ω ω' := by
  unfold ptn_kernel
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem ptn_kop_cons {n : ℕ} (p ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) (a : Bool)
    (ω : Fin n → Bool) :
    ptn_kop p ρ f (Fin.cons a ω)
      = ∑ c : Bool, ptn_kbit p ρ a c
          * ptn_kop p ρ (fun ω' : Fin n → Bool => f (Fin.cons c ω')) ω := by
  unfold ptn_kop
  rw [ptn_sum_cons_split (fun y : Fin (n + 1) → Bool => ptn_kernel p ρ (Fin.cons a ω) y * f y)]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω' _
  rw [ptn_kernel_cons]
  ring

theorem ptn_kop_cons_pair {n : ℕ} (p ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) (a : Bool)
    (ω : Fin n → Bool) :
    ptn_kop p ρ f (Fin.cons a ω)
      = ptn_kbit p ρ a false * ptn_kop p ρ (fun ω' => f (Fin.cons false ω')) ω
        + ptn_kbit p ρ a true * ptn_kop p ρ (fun ω' => f (Fin.cons true ω')) ω := by
  rw [ptn_kop_cons, Fintype.sum_bool, add_comm]

theorem ptn_kop_fin_zero (p ρ : ℝ) (f : (Fin 0 → Bool) → ℝ) :
    ptn_kop p ρ f = f := by
  funext x
  unfold ptn_kop ptn_kernel
  rw [Finset.sum_eq_single x]
  · rw [Finset.prod_eq_one (fun i _ => absurd i.2 (by simp)), one_mul]
  · intro y _ hyx; exact absurd (Subsingleton.elim y x) hyx
  · intro h; exact absurd (Finset.mem_univ x) h

theorem ptn_qnorm_fin_zero {p q : ℝ} (hq : 0 < q) (f : (Fin 0 → Bool) → ℝ) :
    ptn_qnorm p q f = |f default| := by
  unfold ptn_qnorm ptn_qnormPow OSSS.expect
  rw [Finset.sum_eq_single (default : Fin 0 → Bool)]
  · rw [show OSSS.weight (OSSS.bernoulliWeight p) (default : Fin 0 → Bool) = 1 from by
        unfold OSSS.weight; rw [Finset.prod_eq_one (fun i _ => absurd i.2 (by simp))]]
    simp only [one_mul]
    rw [← Real.rpow_mul (abs_nonneg _), one_div, mul_inv_cancel₀ (ne_of_gt hq), Real.rpow_one]
  · intro y _ hy; exact absurd (Subsingleton.elim y default) hy
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ptn_qnormPow_cons_split {n : ℕ} (p q : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ptn_qnormPow p q f
      = (1 - p) * ptn_qnormPow p q (fun ω' : Fin n → Bool => f (Fin.cons false ω'))
        + p * ptn_qnormPow p q (fun ω' : Fin n → Bool => f (Fin.cons true ω')) := by
  unfold ptn_qnormPow
  rw [ptn_expect_cons_split p (fun ω => |f ω| ^ q)]

theorem ptn_kbit_ff (p ρ : ℝ) : ptn_kbit p ρ false false = ρ + (1 - ρ) * (1 - p) := by
  unfold ptn_kbit; norm_num
theorem ptn_kbit_ft (p ρ : ℝ) : ptn_kbit p ρ false true = (1 - ρ) * p := by
  unfold ptn_kbit; norm_num
theorem ptn_kbit_tf (p ρ : ℝ) : ptn_kbit p ρ true false = (1 - ρ) * (1 - p) := by
  unfold ptn_kbit; norm_num
theorem ptn_kbit_tt (p ρ : ℝ) : ptn_kbit p ρ true true = ρ + (1 - ρ) * p := by
  unfold ptn_kbit; norm_num

theorem ptn_kop_l2sq_cons {n : ℕ} (p ρ : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ptn_qnormPow p 2 (ptn_kop p ρ f)
      = (1 - p) * OSSS.expect (OSSS.bernoulliWeight p)
            (fun ω : Fin n → Bool => (ptn_kbit p ρ false false
              * ptn_kop p ρ (fun ω' => f (Fin.cons false ω')) ω
              + ptn_kbit p ρ false true * ptn_kop p ρ (fun ω' => f (Fin.cons true ω')) ω) ^ 2)
        + p * OSSS.expect (OSSS.bernoulliWeight p)
            (fun ω : Fin n → Bool => (ptn_kbit p ρ true false
              * ptn_kop p ρ (fun ω' => f (Fin.cons false ω')) ω
              + ptn_kbit p ρ true true * ptn_kop p ρ (fun ω' => f (Fin.cons true ω')) ω) ^ 2) := by
  rw [ptn_qnormPow2_eq_expect_sq, ptn_expect_cons_split p (fun ω => (ptn_kop p ρ f ω) ^ 2)]
  congr 2 <;> · congr 1; funext ω; rw [ptn_kop_cons_pair]

theorem ptn_cons_quadform_eq {p q ρ u v : ℝ} (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p)) :
    (1 - p) * (ptn_kbit p ρ false false * u + ptn_kbit p ρ false true * v) ^ 2
        + p * (ptn_kbit p ρ true false * u + ptn_kbit p ρ true true * v) ^ 2
      = ((1 - p) * u + p * v) ^ 2 + (q - 1) * 4 * p ^ 2 * (1 - p) ^ 2 * (u - v) ^ 2 := by
  rw [ptn_kbit_ff, ptn_kbit_ft, ptn_kbit_tf, ptn_kbit_tt]
  linear_combination (p * (1 - p) * (u - v) ^ 2) * hρsq

theorem ptn_kbit_nonneg {p ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a c : Bool) : 0 ≤ ptn_kbit p ρ a c := by
  cases a <;> cases c <;>
    simp only [ptn_kbit_ff, ptn_kbit_ft, ptn_kbit_tf, ptn_kbit_tt] <;> nlinarith

/-- **Tensorization step for $p$-biased hypercontractivity.** Let $0 < p < 1$, $0 \le \rho \le 1$
and $q > 0$. Write $\mu_p(1) = p$ and $\mu_p(0) = 1 - p$, and let
$k(x, y) = \rho\,[x = y] + (1 - \rho)\,\mu_p(y)$ for bits $x, y \in \{0, 1\}$ be the one-coordinate
noise kernel. Suppose that the noise operator satisfies the one-coordinate inequality on
nonnegative functions: for all $u, v \ge 0$,
$$
(1 - p)\,\big(k(0, 0)\,u + k(0, 1)\,v\big)^2 + p\,\big(k(1, 0)\,u + k(1, 1)\,v\big)^2
  \le \big((1 - p)\,u^q + p\,v^q\big)^{2/q}.
$$
Let $n \ge 0$ be an integer. If $\|T_\rho g\|_2 \le \|g\|_q$ for every
$g : \{0, 1\}^n \to \mathbb{R}$, where $T_\rho$ is the $p$-biased noise operator and the norms are
taken under the product Bernoulli($p$) measure, then $\|T_\rho f\|_2 \le \|f\|_q$ for every
$f : \{0, 1\}^{n+1} \to \mathbb{R}$.

Source: [R. O'Donnell, *Analysis of Boolean Functions* (§10.1, Hypercontractivity Induction
Theorem, p. 286)][odonnell2021boolean], which derives hypercontractivity of a product space from
that of its factors. This induction step on the first coordinate, with the one-coordinate
inequality assumed only for nonnegative functions, is derived here. -/
theorem ptn_tensorStep_of_twoPoint {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hq0 : 0 < q)
    (htwo : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (1 - p) * (ptn_kbit p ρ false false * u + ptn_kbit p ρ false true * v) ^ 2
          + p * (ptn_kbit p ρ true false * u + ptn_kbit p ρ true true * v) ^ 2
        ≤ ((1 - p) * u ^ q + p * v ^ q) ^ (2 / q))
    (n : ℕ)
    (ih : ∀ g : (Fin n → Bool) → ℝ, ptn_qnorm p 2 (ptn_kop p ρ g) ≤ ptn_qnorm p q g)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f := by
  set g₀ : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons false ω') with hg0
  set g₁ : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons true ω') with hg1
  set F₀ := ptn_kop p ρ g₀ with hF0
  set F₁ := ptn_kop p ρ g₁ with hF1
  set Eu := OSSS.expect (OSSS.bernoulliWeight p) (fun ω : Fin n → Bool => (F₀ ω) ^ 2) with hEu
  set Ev := OSSS.expect (OSSS.bernoulliWeight p) (fun ω : Fin n → Bool => (F₁ ω) ^ 2) with hEv
  set Euv := OSSS.expect (OSSS.bernoulliWeight p) (fun ω : Fin n → Bool => F₀ ω * F₁ ω) with hEuv
  set u := Real.sqrt Eu with hu
  set v := Real.sqrt Ev with hv
  have hEunn : 0 ≤ Eu :=
    OSSS.expect_nonneg (bernoulliWeight_isProbWeight hp0.le hp1.le) (fun ω => sq_nonneg _)
  have hEvnn : 0 ≤ Ev :=
    OSSS.expect_nonneg (bernoulliWeight_isProbWeight hp0.le hp1.le) (fun ω => sq_nonneg _)
  have hunn : 0 ≤ u := Real.sqrt_nonneg _
  have hvnn : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = Eu := Real.sq_sqrt hEunn
  have hv2 : v ^ 2 = Ev := Real.sq_sqrt hEvnn
  have hCS : Euv ≤ u * v := by rw [hu, hv]; exact ptn_expect_inner_le hp0.le hp1.le F₀ F₁
  -- Cauchy–Schwarz bounds the cross term in either row of the one-bit kernel.
  have hrow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      OSSS.expect (OSSS.bernoulliWeight p) (fun ω => (a * F₀ ω + b * F₁ ω) ^ 2)
        ≤ (a * u + b * v) ^ 2 := by
    rw [ptn_expect_sq_lincomb]
    change a ^ 2 * Eu + 2 * a * b * Euv + b ^ 2 * Ev ≤ _
    calc
      _ ≤ a ^ 2 * Eu + 2 * a * b * (u * v) + b ^ 2 * Ev := by gcongr
      _ = (a * u + b * v) ^ 2 := by rw [← hu2, ← hv2]; ring
  have hstep1 : ptn_qnormPow p 2 (ptn_kop p ρ f)
      ≤ ((1 - p) * u ^ q + p * v ^ q) ^ (2 / q) := by
    refine le_trans ?_ (htwo u v hunn hvnn)
    rw [ptn_kop_l2sq_cons]
    have hk := ptn_kbit_nonneg h0 h1 hp0.le hp1.le
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hrow (hk false false) (hk false true)) (sub_nonneg.mpr hp1.le))
      (mul_le_mul_of_nonneg_left (hrow (hk true false) (hk true true)) hp0.le)
  have hub : u ≤ ptn_qnorm p q g₀ := by
    have hsq : Eu = (ptn_qnorm p 2 F₀) ^ 2 := by
      rw [hEu, ← ptn_qnormPow2_eq_expect_sq, ptn_qnorm2_sq hp0.le hp1.le F₀]
    rw [hu, hsq, Real.sqrt_sq (x := ptn_qnorm p 2 F₀)
      (Real.rpow_nonneg (ptn_qnormPow_nonneg hp0.le hp1.le 2 F₀) _)]
    exact ih g₀
  have hvb : v ≤ ptn_qnorm p q g₁ := by
    have hsq : Ev = (ptn_qnorm p 2 F₁) ^ 2 := by
      rw [hEv, ← ptn_qnormPow2_eq_expect_sq, ptn_qnorm2_sq hp0.le hp1.le F₁]
    rw [hv, hsq, Real.sqrt_sq (x := ptn_qnorm p 2 F₁)
      (Real.rpow_nonneg (ptn_qnormPow_nonneg hp0.le hp1.le 2 F₁) _)]
    exact ih g₁
  have huq : u ^ q ≤ ptn_qnormPow p q g₀ := by
    rw [← ptn_qnorm_rpow_self hp0.le hp1.le (ne_of_gt hq0) g₀]
    exact Real.rpow_le_rpow hunn hub hq0.le
  have hvq : v ^ q ≤ ptn_qnormPow p q g₁ := by
    rw [← ptn_qnorm_rpow_self hp0.le hp1.le (ne_of_gt hq0) g₁]
    exact Real.rpow_le_rpow hvnn hvb hq0.le
  have hbasebound : (1 - p) * u ^ q + p * v ^ q ≤ ptn_qnormPow p q f := by
    rw [ptn_qnormPow_cons_split p q f, ← hg0, ← hg1]
    have h1p : 0 ≤ 1 - p := by linarith
    have hA := mul_le_mul_of_nonneg_left huq h1p
    have hB := mul_le_mul_of_nonneg_left hvq hp0.le
    linarith
  have hBnn : (0 : ℝ) ≤ (1 - p) * u ^ q + p * v ^ q := by
    have : (0 : ℝ) ≤ u ^ q := Real.rpow_nonneg hunn q
    have : (0 : ℝ) ≤ v ^ q := Real.rpow_nonneg hvnn q
    have h1p : 0 ≤ 1 - p := by linarith
    positivity
  have hstep2 : ptn_qnormPow p 2 (ptn_kop p ρ f) ≤ (ptn_qnormPow p q f) ^ (2 / q) := by
    refine le_trans hstep1 ?_
    exact Real.rpow_le_rpow hBnn hbasebound (by positivity)
  unfold ptn_qnorm
  calc (ptn_qnormPow p 2 (ptn_kop p ρ f)) ^ (1 / (2 : ℝ))
      ≤ ((ptn_qnormPow p q f) ^ (2 / q)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (ptn_qnormPow_nonneg hp0.le hp1.le 2 _) hstep2 (by norm_num)
    _ = (ptn_qnormPow p q f) ^ (1 / q) := by
        rw [← Real.rpow_mul (ptn_qnormPow_nonneg hp0.le hp1.le q f)]
        congr 1; field_simp

/-- Induction step of the tensorization: hypercontractivity on `{0, 1}^n` implies it on `{0,
  1}^{n+1}`. -/
theorem ptn_tensorStep {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p)) (n : ℕ)
    (ih : ∀ g : (Fin n → Bool) → ℝ, ptn_qnorm p 2 (ptn_kop p ρ g) ≤ ptn_qnorm p q g)
    (f : (Fin (n + 1) → Bool) → ℝ) :
    ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f :=
  ptn_tensorStep_of_twoPoint hp0 hp1 h0 h1 (by linarith) (fun u v hu hv => by
    have h := pcx_two_point_value hp0 hp1 hq1 hq2 u v
    rw [abs_of_nonneg hu, abs_of_nonneg hv] at h
    rw [ptn_cons_quadform_eq hρsq]
    exact h) n ih f

section Tensorization

-- All subsequent estimates depend on the two-point bound only through this step.
variable {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 ≤ q)
    (step : ∀ n : ℕ,
      (∀ g : (Fin n → Bool) → ℝ, ptn_qnorm p 2 (ptn_kop p ρ g) ≤ ptn_qnorm p q g) →
      ∀ f : (Fin (n + 1) → Bool) → ℝ, ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f)

include hq1 step in
theorem ptn_hypercontractivity_fin_of_step
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f := by
  induction n with
  | zero =>
    rw [ptn_kop_fin_zero, ptn_qnorm_fin_zero (by norm_num : (0 : ℝ) < 2),
        ptn_qnorm_fin_zero (by linarith : (0 : ℝ) < q)]
  | succ m ih => exact step m ih f

/-- `p`-biased hypercontractivity on `{0, 1}^n`: `‖T_ρ f‖₂ ≤ ‖f‖_q` for `0 < p < 1`, `1 ≤ q ≤ 2` and
  `ρ² = 4p(1-p)(q - 1)`. The noise rate is not optimal for `p ≠ 1/2`. -/
theorem ptn_hypercontractivity_fin {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p))
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ptn_qnorm p 2 (ptn_kop p ρ f) ≤ ptn_qnorm p q f :=
  ptn_hypercontractivity_fin_of_step hq1
    (ptn_tensorStep hp0 hp1 h0 h1 hq1 hq2 hρsq) n f

include hp0 hp1 hq1 step in
theorem ptn_lowDegreeWeight_fin_of_step
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2)
      ≤ (ptn_qnorm p q f) ^ 2 := by
  have hhc := ptn_hypercontractivity_fin_of_step hq1 step n f
  have hlhsnn : 0 ≤ ptn_qnorm p 2 (ptn_kop p ρ f) :=
    Real.rpow_nonneg (ptn_qnormPow_nonneg hp0.le hp1.le 2 _) _
  have hrhsnn : 0 ≤ ptn_qnorm p q f := Real.rpow_nonneg (ptn_qnormPow_nonneg hp0.le hp1.le q f) _
  have hsq : (ptn_qnorm p 2 (ptn_kop p ρ f)) ^ 2 ≤ (ptn_qnorm p q f) ^ 2 := by
    nlinarith [hhc, hlhsnn, hrhsnn]
  rw [ptn_qnorm2_sq hp0.le hp1.le, ptn_qnormPow2_eq_expect_sq, ptn_kop_eq_noiseOp hp0 hp1,
      ptn_noiseOp_l2sq hp0 hp1] at hsq
  exact hsq

/-- Fourier form of `ptn_hypercontractivity_fin` on `{0, 1}^n`. -/
theorem ptn_lowDegreeWeight_fin {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p))
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2)
      ≤ (ptn_qnorm p q f) ^ 2 :=
  ptn_lowDegreeWeight_fin_of_step hp0 hp1 hq1
    (ptn_tensorStep hp0 hp1 h0 h1 hq1 hq2 hρsq) n f

/-- For finite coordinate types `κ` and `ι` with decidable equality, reindexing a sum over
  `{0, 1}^ι` along `σ : κ ≃ ι`, for a summand that is a coordinatewise product `∏_i h i (x i)`
  times an arbitrary function `F x`. -/
private theorem ptn_sum_prod_mul_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : κ ≃ ι)
    (h : ι → Bool → ℝ) (F : ConfigSpace ι → ℝ) :
    ∑ x : ConfigSpace κ, (∏ j : κ, h (σ j) (x j)) * F (fun i => x (σ.symm i))
      = ∑ x : ConfigSpace ι, (∏ i : ι, h i (x i)) * F x := by
  symm
  apply Fintype.sum_equiv (khc_cubeEquiv σ)
  intro x
  unfold khc_cubeEquiv
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, Equiv.symm_symm, id_eq,
    Equiv.apply_symm_apply]
  rw [Equiv.prod_comp σ (fun i : ι => h i (x i))]

theorem ptn_expect_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : κ ≃ ι) (p : ℝ)
    (f : ConfigSpace ι → ℝ) :
    OSSS.expect (OSSS.bernoulliWeight p) (khc_reindex σ f)
      = OSSS.expect (OSSS.bernoulliWeight p) f := by
  unfold OSSS.expect OSSS.weight khc_reindex
  exact ptn_sum_prod_mul_reindex σ (OSSS.bernoulliWeight p) f

theorem ptn_qnorm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : κ ≃ ι) (p q : ℝ)
    (f : ConfigSpace ι → ℝ) :
    ptn_qnorm p q (khc_reindex σ f) = ptn_qnorm p q f := by
  unfold ptn_qnorm ptn_qnormPow
  congr 2
  rw [show (fun y => |khc_reindex σ f y| ^ q) = khc_reindex σ (fun x => |f x| ^ q) from rfl,
      ptn_expect_reindex]

theorem ptn_kop_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : κ ≃ ι) (p ρ : ℝ)
    (f : ConfigSpace ι → ℝ) :
    ptn_kop p ρ (khc_reindex σ f) = khc_reindex σ (ptn_kop p ρ f) := by
  funext y
  unfold ptn_kop khc_reindex ptn_kernel
  beta_reduce
  rw [← ptn_sum_prod_mul_reindex σ (fun i => ptn_kbit p ρ (y (σ.symm i))) f]
  simp only [Equiv.symm_apply_apply]

include hp0 hp1 hq1 step in
theorem ptn_lowDegreeWeight_of_step
    (f : ConfigSpace ι → ℝ) :
    (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2)
      ≤ (ptn_qnorm p q f) ^ 2 := by
  set σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with hσ
  have hfin := ptn_lowDegreeWeight_fin_of_step hp0 hp1 hq1 step (Fintype.card ι)
    (khc_reindex σ f)
  have hL :
      (∑ S : Finset (Fin (Fintype.card ι)),
          (ρ ^ S.card) ^ 2 * (ptn_coeff p (khc_reindex σ f) S) ^ 2)
      = ∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2 := by
    rw [← ptn_noiseOp_l2sq hp0 hp1, ← ptn_noiseOp_l2sq hp0 hp1,
        ← ptn_kop_eq_noiseOp hp0 hp1, ← ptn_kop_eq_noiseOp hp0 hp1,
        ptn_kop_reindex σ p ρ f]
    rw [show (fun ω => (khc_reindex σ (ptn_kop p ρ f) ω) ^ 2)
        = khc_reindex σ (fun x => (ptn_kop p ρ f x) ^ 2) from rfl, ptn_expect_reindex]
  rw [hL, ptn_qnorm_reindex σ p q f] at hfin
  exact hfin

/-- `p`-biased hypercontractivity in Fourier form on any finite index type: `∑_S ρ^{2|S|} f̂(S)² ≤
  ‖f‖_q²` for `ρ² = 4p(1-p)(q - 1)`. -/
theorem ptn_lowDegreeWeight {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p))
    (f : ConfigSpace ι → ℝ) :
    (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p f S) ^ 2)
      ≤ (ptn_qnorm p q f) ^ 2 :=
  ptn_lowDegreeWeight_of_step hp0 hp1 hq1
    (ptn_tensorStep hp0 hp1 h0 h1 hq1 hq2 hρsq) f

theorem ptn_qnormPow_deriv {p q : ℝ} (hq : 0 < q) (φ : ConfigSpace ι → Bool) (e : ι) :
    ptn_qnormPow p q (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e)
      = OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e := by
  unfold ptn_qnormPow OSSS.infl bph_deriv
  congr 1; funext ω
  simp only
  by_cases hO : φ (StatMech.setOpen e ω) <;> by_cases hC : φ (StatMech.setClosed e ω) <;>
    simp [hO, hC, Real.one_rpow, Real.zero_rpow (ne_of_gt hq)]

theorem ptn_qnorm_deriv_sq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (φ : ConfigSpace ι → Bool) (e : ι) :
    (ptn_qnorm p q (bph_deriv (fun ω => if φ ω then (1 : ℝ) else 0) e)) ^ 2
      = (OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) := by
  unfold ptn_qnorm
  rw [ptn_qnormPow_deriv hq φ e]
  set Ie := OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e with hIe
  have hIenn : 0 ≤ Ie := by
    rw [hIe]; exact OSSS.infl_nonneg (bernoulliWeight_isProbWeight hp0.le hp1.le) _ e
  rw [show (Ie ^ (1 / q)) ^ 2 = (Ie ^ (1 / q)) ^ (2 : ℝ) from by
        rw [show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.rpow_natCast]]
  rw [← Real.rpow_mul hIenn]
  congr 1; field_simp

theorem ptn_kop_deriv_l2sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (f : ConfigSpace ι → ℝ)
    (e : ι) :
    OSSS.expect (OSSS.bernoulliWeight p) (fun x => (ptn_kop p ρ (bph_deriv f e) x) ^ 2)
      = ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          (ρ ^ (S.erase e).card) ^ 2 * (ptn_coeff p f S / ptn_sigma p) ^ 2 := by
  have heq : bph_deriv f e
      = fun x => ∑ S ∈ univ.filter (fun S => e ∈ S),
          (ptn_coeff p f S / ptn_sigma p) * ptn_pchar p (S.erase e) x := by
    funext ω; exact ptn_deriv_fourier hp0 hp1 f e ω
  rw [heq]
  have hkop : ptn_kop p ρ (fun x => ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ptn_coeff p f S / ptn_sigma p) * ptn_pchar p (S.erase e) x)
      = fun x => ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        ((ptn_coeff p f S / ptn_sigma p) * ρ ^ (S.erase e).card) * ptn_pchar p (S.erase e) x := by
    rw [ptn_kop_finsetSum]
    funext x
    apply Finset.sum_congr rfl
    intro S _
    rw [ptn_kop_const_mul p ρ (ptn_coeff p f S / ptn_sigma p) (ptn_pchar p (S.erase e))]
    change (ptn_coeff p f S / ptn_sigma p) * ptn_kop p ρ (ptn_pchar p (S.erase e)) x = _
    rw [ptn_kop_pchar_apply hp0 hp1]; ring
  rw [hkop]
  rw [ptn_expect_sum_pchar_sq hp0 hp1 _ (fun S => (ptn_coeff p f S / ptn_sigma p) * ρ ^
      (S.erase e).card)
      (fun S => S.erase e) (khc_erase_injOn e)]
  apply Finset.sum_congr rfl
  intro S _; ring

include hp0 hp1 hq1 step in
theorem ptn_perCoord_hc_of_step
    (φ : ConfigSpace ι → Bool) (e : ι) :
    (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2 * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S
          / ptn_sigma p) ^ 2)
      ≤ (OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  have hldw := ptn_lowDegreeWeight_of_step hp0 hp1 hq1 step (bph_deriv f e)
  rw [show (∑ S : Finset ι, (ρ ^ S.card) ^ 2 * (ptn_coeff p (bph_deriv f e) S) ^ 2)
      = OSSS.expect (OSSS.bernoulliWeight p) (fun x => (ptn_kop p ρ (bph_deriv f e) x) ^ 2) from by
        rw [ptn_kop_eq_noiseOp hp0 hp1, ptn_noiseOp_l2sq hp0 hp1]] at hldw
  rw [ptn_kop_deriv_l2sq hp0 hp1] at hldw
  rw [ptn_qnorm_deriv_sq hp0 hp1 (by linarith : (0 : ℝ) < q)] at hldw
  exact hldw

/-- `p`-biased hypercontractivity applied to the discrete derivative `∂ₑ 1_A`. -/
theorem ptn_perCoord_hc {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p))
    (φ : ConfigSpace ι → Bool) (e : ι) :
    (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2 * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S
          / ptn_sigma p) ^ 2)
      ≤ (OSSS.infl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) :=
  ptn_perCoord_hc_of_step hp0 hp1 hq1
    (ptn_tensorStep hp0 hp1 h0 h1 hq1 hq2 hρsq) φ e

/-- **Card-weighted Fourier sums as sums over coordinates.** Let $I$ be a finite set, let
$\sigma \ne 0$ and $\rho$ be real numbers, and let $c$ be a real function on the subsets of $I$.
Then
$$
\frac{1}{\sigma^2} \sum_{\emptyset \ne S \subseteq I} |S|\,\rho^{2(|S| - 1)}\,c(S)^2
  = \sum_{e \in I}\ \sum_{S \subseteq I,\ e \in S} \rho^{2 |S \setminus \{e\}|}
    \Big(\frac{c(S)}{\sigma}\Big)^2.
$$
The Lean sum on the left runs over all subsets; its term for the empty set is $0$, as the
factor $|S|$ is $0$ and the truncated subtraction keeps the exponent at $0$. With the convention
$x / 0 = 0$ the identity also holds for $\sigma = 0$, where both sides vanish.

Source: derived here. -/
theorem ptn_sum_card_mul_sq_eq_sum_coord (σ ρ : ℝ) (c : Finset ι → ℝ) :
    (1 / σ ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2 * c S ^ 2)
      = ∑ e : ι, ∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
          (ρ ^ (S.erase e).card) ^ 2 * (c S / σ) ^ 2 := by
  have hinner : ∀ e : ι, (∑ S ∈ univ.filter (fun S : Finset ι => e ∈ S),
        (ρ ^ (S.erase e).card) ^ 2 * (c S / σ) ^ 2)
      = (1 / σ ^ 2) * ∑ S : Finset ι,
          (if e ∈ S then (ρ ^ (S.card - 1)) ^ 2 * c S ^ 2 else 0) := by
    intro e
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    by_cases he : e ∈ S
    · rw [ite_eq_left he, ite_eq_left he, Finset.card_erase_of_mem he, div_pow]; ring
    · rw [ite_eq_right he, ite_eq_right he, mul_zero]
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

include hp0 hp1 hq1 step in
theorem ptn_summed_hc_of_step
    (φ : ConfigSpace ι → Bool) :
    (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ ∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) :=
  (ptn_sum_card_mul_sq_eq_sum_coord (ptn_sigma p) ρ
    (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0))).trans_le
    (Finset.sum_le_sum fun e _ => ptn_perCoord_hc_of_step hp0 hp1 hq1 step φ e)

/-- `ptn_perCoord_hc` summed over all coordinates. -/
theorem ptn_summed_hc {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p))
    (φ : ConfigSpace ι → Bool) :
    (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ ∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight p)
          (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q) :=
  ptn_summed_hc_of_step hp0 hp1 hq1
    (ptn_tensorStep hp0 hp1 h0 h1 hq1 hq2 hρsq) φ

theorem ptn_cap_sum [Nonempty ι] {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (φ : ConfigSpace ι → Bool) :
    (∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight p)
        (fun ω => if φ ω then (1 : ℝ) else 0) e) ^ (2 / q))
      ≤ (maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / q - 1)
        * totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) := by
  set f := fun ω => if φ ω then (1 : ℝ) else 0 with hf
  set δ := maxInfl (OSSS.bernoulliWeight p) f with hδ
  set θ := 2 / q with hθdef
  have hθ1 : 1 ≤ θ := by rw [hθdef, le_div_iff₀ (by linarith)]; linarith
  have hprob := bernoulliWeight_isProbWeight (E := ι) hp0.le hp1.le
  have hterm : ∀ e : ι, (OSSS.infl (OSSS.bernoulliWeight p) f e) ^ θ
      ≤ δ ^ (θ - 1) * (OSSS.infl (OSSS.bernoulliWeight p) f e) :=
    fun e => bph_cap_term _ _ _ (OSSS.infl_nonneg hprob f e) (kkl_infl_le_maxInfl _ f e) hθ1
  calc (∑ e : ι, (OSSS.infl (OSSS.bernoulliWeight p) f e) ^ θ)
      ≤ ∑ e : ι, δ ^ (θ - 1) * (OSSS.infl (OSSS.bernoulliWeight p) f e) :=
        Finset.sum_le_sum (fun e _ => hterm e)
    _ = δ ^ (θ - 1) * totalInfl (OSSS.bernoulliWeight p) f := by
        rw [← Finset.mul_sum]
        rfl

include hp0 hp1 hq1 step in
theorem ptn_capped_hc_of_step [hι : Nonempty ι] (hq2 : q ≤ 2)
    (φ : ConfigSpace ι → Bool) :
    (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / q - 1)
        * totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) :=
  le_trans (ptn_summed_hc_of_step hp0 hp1 hq1 step φ) (ptn_cap_sum hp0 hp1 hq1 hq2 φ)

end Tensorization

/-- The capped per-coordinate estimate under `μ_p`: `(1/(p(1-p))) ∑_S |S| ρ^{2(|S|-1)} f̂(S)² ≤
  δ^{2/q - 1} ∑ₑ Infₑ`, with `δ = maxₑ Infₑ`. -/
theorem ptn_capped_hc [Nonempty ι] {p ρ q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hρsq : ρ ^ 2 = (q - 1) * 4 * p * (1 - p))
    (φ : ConfigSpace ι → Bool) :
    (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset ι, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
        * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
      ≤ (maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / q - 1)
        * totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) :=
  ptn_capped_hc_of_step hp0 hp1 hq1
    (ptn_tensorStep hp0 hp1 h0 h1 hq1 hq2 hρsq) hq2 φ

/-- The KKL inequality with constant `2` for every `p ∈ (1/2, q)` with `p < 1`, with the capped
  estimate `ptn_capped_hc` as a hypothesis. Not proved in this library for any `q > 1/2`. -/
def ptn_RhoOptimise (q : ℝ) : Prop :=
  ∀ p ∈ Set.Ioo (1 / 2 : ℝ) q, p < 1 → ∀ {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (φ : ConfigSpace E → Bool),
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ q' : ℝ, 1 ≤ q' → q' ≤ 2 → ρ ^ 2 = (q' - 1) * 4 * p * (1 - p) →
        (1 / (ptn_sigma p) ^ 2) * ∑ S : Finset E, (S.card : ℝ) * ((ρ ^ (S.card - 1)) ^ 2
            * (ptn_coeff p (fun ω => if φ ω then (1 : ℝ) else 0) S) ^ 2)
          ≤ (maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) ^ (2 / q' - 1)
            * totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)) →
      2 * OSSS.var (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
          * Real.log (1 / maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0))
        ≤ totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)

/-- `ptn_RhoOptimise q` gives the KKL inequality with constant `2` at every `p ∈ (1/2, q)`. -/
theorem ptn_kklHC_of_rhoOptimise {q : ℝ} (H : ptn_RhoOptimise q)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) q) (hp1 : p < 1) :
    KKLHypercontractive p 2 := by
  have hp0 : 0 < p := by have := hp.1; linarith
  intro E _ _ _ φ
  exact H p hp hp1 φ fun _ρ h0 h1 _q hq1 hq2 hρsq => ptn_capped_hc hp0 hp1 h0 h1 hq1 hq2 hρsq φ

/-- `ptn_RhoOptimise q` implies `kpb_PBiasedHC q`. -/
theorem ptn_PBiasedHC_of_rhoOptimise {q : ℝ} (hq : q ≤ 1) (H : ptn_RhoOptimise q) :
    kpb_PBiasedHC q :=
  fun p hp => ptn_kklHC_of_rhoOptimise H hp (by have := hp.2; linarith)

/-- The KKL inequality with constant `0` holds trivially. -/
theorem ptn_rhoOptimise_c0 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (φ : ConfigSpace E → Bool) :
    (0 : ℝ) * OSSS.var (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0)
        * Real.log (1 / maxInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0))
      ≤ totalInfl (OSSS.bernoulliWeight p) (fun ω => if φ ω then (1 : ℝ) else 0) := by
  rw [zero_mul, zero_mul]
  exact kkl_totalInfl_nonneg (bernoulliWeight_isProbWeight hp0 hp1) _

/-- The sharp-threshold bound `kpb_sharpThreshold` under `ptn_RhoOptimise q`. -/
theorem ptn_sharpThreshold_of_rhoOptimise {q : ℝ} (hq1 : q ≤ 1) (H : ptn_RhoOptimise q)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (A : Set (ConfigSpace E)) (hA : IsIncreasing A)
    {v₀ L : ℝ} (hq : (1 : ℝ) / 2 ≤ q) (hv0 : 0 ≤ v₀) (hL : 0 ≤ L)
    (hhalf : StatMech.prob (1 / 2) A = 1 / 2)
    (hvar : ∀ p ∈ interior (Set.Icc (1 / 2 : ℝ) q),
      v₀ ≤ StatMech.prob p A * (1 - StatMech.prob p A))
    (hLL' : ∀ p ∈ interior (Set.Icc (1 / 2 : ℝ) q),
      L ≤ StatMech.TwoDim.kklw_logMaxInfl p A) :
    1 / 2 + (2 * v₀ * L) * (q - 1 / 2) ≤ StatMech.prob q A := by
  classical
  exact kpb_sharpThreshold A hA hq hv0 hL hhalf (ptn_PBiasedHC_of_rhoOptimise hq1 H) hvar hLL'

end StatMech.Probability
