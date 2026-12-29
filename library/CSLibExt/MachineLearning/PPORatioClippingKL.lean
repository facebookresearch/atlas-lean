/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PPOClippedSurrogate
public import MathlibExt.InformationTheory.VectorGaussianKL
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.Probability.Distributions.GaussianMLE
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ratio clipping does not bound the KL divergence

PPO keeps the ratio
$r_t(\theta) = \pi_\theta(a_t \mid s_t)/\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$ of the sampled
action $a_t$ at the state $s_t$ inside the clipping range
$[1 - \epsilon, 1 + \epsilon]$. Wang, He and Tan (2019) observe that this does not bound the
Kullback–Leibler divergence between the old and the new action distributions at $s_t$: the ratio
constrains the mass or density of one action only. For a policy class whose values at $s_t$ are
exactly the probability vectors with positive entries on at least three actions, or exactly the
Gaussian distributions on $\mathbb R^D$ with positive definite covariance, the divergence is
unbounded over the parameters whose ratio lies in the clipping range.

## Main results

* `iSup_klDiv_clipSet_eq_top`: for the probability vectors with positive entries on a finite set of
  at least $3$ actions, the supremum of the divergence over the clipping set is $\infty$, the
  divergence is finite at every parameter, and a probability vector that vanishes on an action
  other than $a_t$ and has mass $\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$ at $a_t$ has infinite
  divergence; for the Gaussian distributions on $\mathbb R^D$, $D \ge 1$, with positive definite
  covariance, the supremum is $\infty$.
* `iSup_klDiv_clipSet_eq_top_pmf` and `iSup_klDiv_clipSet_eq_top_gaussian`: the finite and the
  Gaussian case separately.

## Implementation notes

* A policy is given by the real numbers `π θ s a` of the PPO ratio: the masses of probability
  vectors (`PMF`) in the finite case, and the Gaussian densities on `EuclideanSpace ℝ ι` in the
  Gaussian case. The policy class is a parametrization whose values at the state $s_t$ are exactly
  the probability vectors with positive entries, or exactly the Gaussian distributions with
  positive definite covariance.
* The clipping parameter is any $\epsilon \ge 0$; the old parameter has ratio $1$, so the clipping
  set is not empty.
* In the finite case, the divergence is finite at every parameter while its supremum is $\infty$:
  the supremum is not attained. The probability vector with infinite divergence has ratio $1$ at
  $a_t$; it is not a value of the policy class, as it has a zero entry.
* In the finite case the construction keeps the mass of $a_t$ and moves the mass of a second
  action to a third one; with two actions the ratio at $a_t$ determines the probability vector. In
  the Gaussian case it takes the covariance $\lambda I$ with $\lambda$ small and a mean at the
  distance from $a_t$ that keeps the density at $a_t$ unchanged.
* A Gaussian distribution with a singular covariance has no density, so the ratio needs a positive
  definite covariance.

## References

* Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th
  Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115,
  <https://proceedings.mlr.press/v115/wang20b.html>, read as the PMLR PDF: Section 4, Theorem 3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PPO

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open MathlibExt.InformationTheory.VectorGaussianKL
open scoped ENNReal

variable {Θ S A T : Type*}

-- The clipping set `{θ | 1 - ε ≤ r_t(θ) ≤ 1 + ε}` of the ratio `r_t` at the timestep `t`.
@[nolint docBlame]
def clipSet (π : Θ → S → A → ℝ) (θold : Θ) (s : T → S) (a : T → A) (t : T) (ε : ℝ) : Set Θ :=
  {θ | 1 - ε ≤ ratio π θold s a t θ ∧ ratio π θold s a t θ ≤ 1 + ε}

/-! ### Probability vectors on a finite set -/

section Finite

private theorem sum_toReal [Fintype A] (p : PMF A) : ∑ b, (p b).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun b _ => p.apply_ne_top b)]
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

-- The masses of `p` with `(1 - δ) p(a')` moved from `a'` to `a''`.
private noncomputable def shiftMass [DecidableEq A] (p : PMF A) (a' a'' : A) (δ : ℝ) (b : A) :
    ℝ :=
  (p b).toReal + (if b = a' then (δ - 1) * (p a').toReal else 0) +
    (if b = a'' then (1 - δ) * (p a').toReal else 0)

private theorem sum_shiftMass [Fintype A] [DecidableEq A] (p : PMF A) (a' a'' : A) (δ : ℝ) :
    ∑ b, shiftMass p a' a'' δ b = 1 := by
  simp only [shiftMass, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, sum_toReal]
  ring

private theorem shiftMass_nonneg [DecidableEq A] (p : PMF A) {a' a'' : A} (h : a' ≠ a'')
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : A) : 0 ≤ shiftMass p a' a'' δ b := by
  have hp : ∀ b, 0 ≤ (p b).toReal := fun b => ENNReal.toReal_nonneg
  unfold shiftMass
  by_cases hb' : b = a'
  · subst hb'
    simp only [↓reduceIte, h]
    nlinarith [hp b]
  · by_cases hb'' : b = a''
    · subst hb''
      simp only [h.symm, ↓reduceIte]
      nlinarith [hp b, hp a']
    · simp only [hb', hb'', ↓reduceIte]
      linarith [hp b]

-- The probability vector with the masses `shiftMass p a' a'' δ`.
private noncomputable def shift [Fintype A] [DecidableEq A] (p : PMF A) {a' a'' : A}
    (h : a' ≠ a'') {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : PMF A :=
  PMF.ofFintype (fun b => ENNReal.ofReal (shiftMass p a' a'' δ b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => shiftMass_nonneg p h h0 h1 b),
      sum_shiftMass, ENNReal.ofReal_one])

private theorem shift_apply [Fintype A] [DecidableEq A] (p : PMF A) {a' a'' : A}
    (h : a' ≠ a'') {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : A) :
    shift p h h0 h1 b = ENNReal.ofReal (shiftMass p a' a'' δ b) := rfl

private theorem toReal_shift [Fintype A] [DecidableEq A] (p : PMF A) {a' a'' : A}
    (h : a' ≠ a'') {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : A) :
    (shift p h h0 h1 b).toReal = shiftMass p a' a'' δ b := by
  rw [shift_apply, ENNReal.toReal_ofReal (shiftMass_nonneg p h h0 h1 b)]

private theorem shiftMass_of_ne [DecidableEq A] (p : PMF A) {a' a'' b : A} (h' : b ≠ a')
    (h'' : b ≠ a'') (δ : ℝ) : shiftMass p a' a'' δ b = (p b).toReal := by
  simp [shiftMass, h', h'']

private theorem shiftMass_left [DecidableEq A] (p : PMF A) {a' a'' : A} (h : a' ≠ a'') (δ : ℝ) :
    shiftMass p a' a'' δ a' = δ * (p a').toReal := by
  simp only [shiftMass, ↓reduceIte, h]
  ring

private theorem shiftMass_right [DecidableEq A] (p : PMF A) {a' a'' : A} (h : a' ≠ a'')
    (δ : ℝ) : shiftMass p a' a'' δ a'' = (p a'').toReal + (1 - δ) * (p a').toReal := by
  simp only [shiftMass, ↓reduceIte, h.symm]
  ring

variable [MeasurableSpace A]

/-- The divergence from `p` to the shifted vector, for `0 < δ ≤ 1`, is at least
`p(a') log (1 / δ) - 1`. -/
private theorem le_toReal_klDiv_shift [Fintype A] [MeasurableSingletonClass A] [DecidableEq A]
    {p : PMF A} {a' a'' : A} (h : a' ≠ a'')
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (hp : ∀ b, p b ≠ 0) :
    (p a').toReal * Real.log δ⁻¹ - 1 ≤
      (klDiv p.toMeasure (shift p h h0.le h1).toMeasure).toReal := by
  have hpos : ∀ b, 0 < (p b).toReal := fun b =>
    ENNReal.toReal_pos (hp b) (p.apply_ne_top b)
  have hq : ∀ b, shift p h h0.le h1 b ≠ 0 := by
    intro b hb
    have h2 := toReal_shift p h h0.le h1 b
    rw [hb, ENNReal.toReal_zero] at h2
    by_cases hb' : b = a'
    · subst hb'
      rw [shiftMass_left p h] at h2
      nlinarith [hpos b]
    · by_cases hb'' : b = a''
      · subst hb''
        rw [shiftMass_right p h] at h2
        nlinarith [hpos b, hpos a']
      · rw [shiftMass_of_ne p hb' hb''] at h2
        linarith [hpos b]
  rw [toReal_klDiv_toMeasure fun b hb => absurd hb (hq b)]
  simp only [toReal_shift]
  rw [Fintype.sum_eq_add a' a'' h fun b hb => by
    rw [shiftMass_of_ne p hb.1 hb.2, div_self (hpos b).ne', Real.log_one, mul_zero]]
  rw [shiftMass_left p h, shiftMass_right p h]
  have hx : 0 < (p a'').toReal / ((p a'').toReal + (1 - δ) * (p a').toReal) := by
    have := hpos a'
    have := hpos a''
    apply div_pos (hpos a'')
    nlinarith
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hle : (p a').toReal ≤ 1 := by
    have h2 := sum_toReal p
    have h3 : (p a').toReal ≤ ∑ b, (p b).toReal :=
      Finset.single_le_sum (fun b _ => (hpos b).le) (Finset.mem_univ a')
    linarith
  have e1 : (p a').toReal / (δ * (p a').toReal) = δ⁻¹ := by
    field_simp [(hpos a').ne']
  rw [e1]
  have e2 : (p a'').toReal * (1 - ((p a'').toReal / ((p a'').toReal + (1 - δ) * (p a').toReal))⁻¹)
      = -((1 - δ) * (p a').toReal) := by
    have : (p a'').toReal + (1 - δ) * (p a').toReal ≠ 0 := by
      have := hpos a'
      have := hpos a''
      nlinarith
    have := (hpos a'').ne'
    field_simp
    ring
  have h3 : -((1 - δ) * (p a').toReal) ≤
      (p a'').toReal * Real.log ((p a'').toReal / ((p a'').toReal + (1 - δ) * (p a').toReal)) := by
    rw [← e2]
    exact mul_le_mul_of_nonneg_left hlog (hpos a'').le
  nlinarith [hpos a']

end Finite

/-! ### Gaussian distributions with a scalar covariance -/

section Gaussian

variable {ι : Type*} [Fintype ι]

private theorem inv_smul_one [DecidableEq ι] {l : ℝ} (hl : 0 < l) :
    (l • (1 : Matrix ι ι ℝ))⁻¹ = l⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hl.ne',
    one_smul]

private theorem det_smul_one [DecidableEq ι] (l : ℝ) :
    (l • (1 : Matrix ι ι ℝ)).det = l ^ Fintype.card ι := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

private theorem quad_smul_one [DecidableEq ι] {l : ℝ} (hl : 0 < l) (v : ι → ℝ) :
    v ⬝ᵥ (l • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ v = l⁻¹ * (v ⬝ᵥ v) := by
  rw [inv_smul_one hl, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- The density of `N(μ, l I)` at `y`. -/
private theorem pdf_smul_one [DecidableEq ι] {l : ℝ} (hl : 0 < l) (μ y : EuclideanSpace ℝ ι) :
    MetaMathlibExt.multivariateGaussianPDFReal μ (l • (1 : Matrix ι ι ℝ)) y =
      ((√(2 * Real.pi)) ^ Fintype.card ι)⁻¹ * (√(l ^ Fintype.card ι))⁻¹ *
        Real.exp (-(l⁻¹ * (WithLp.ofLp (y - μ) ⬝ᵥ WithLp.ofLp (y - μ))) / 2) := by
  rw [MetaMathlibExt.multivariateGaussianPDFReal, det_smul_one, quad_smul_one hl]

/-- A lower bound on the divergence from `N(μ₀, S)` to `N(μ, l I)`. -/
private theorem le_klReal_smul_one [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) {l : ℝ}
    (hl : 0 < l) (μ₀ μ : EuclideanSpace ℝ ι) :
    ((Fintype.card ι : ℝ) * Real.log l - Real.log S.det - Fintype.card ι + l⁻¹ * S.trace) / 2 ≤
      multivariateGaussianKLReal μ₀ μ S (l • (1 : Matrix ι ι ℝ)) := by
  rw [multivariateGaussianKLReal, det_smul_one, quad_smul_one hl, inv_smul_one hl,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    Real.log_div (pow_pos hl _).ne' hS.det_pos.ne', Real.log_pow]
  have : 0 ≤ WithLp.ofLp (μ₀ - μ) ⬝ᵥ WithLp.ofLp (μ₀ - μ) := by
    simpa using dotProduct_self_star_nonneg (WithLp.ofLp (μ₀ - μ))
  have : 0 ≤ l⁻¹ * (WithLp.ofLp (μ₀ - μ) ⬝ᵥ WithLp.ofLp (μ₀ - μ)) :=
    mul_nonneg (inv_pos.2 hl).le this
  linarith

end Gaussian

/-! ### The theorem -/

-- The finite case of `iSup_klDiv_clipSet_eq_top`: for a family of probability vectors whose values
-- at `s t` are exactly those with positive entries on at least three actions, the divergence from
-- the old vector is infinite in supremum over the clipping set, finite at every parameter, and
-- infinite at some vector with the old mass at `a t` and a zero entry.
theorem iSup_klDiv_clipSet_eq_top_pmf [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hA : 3 ≤ Fintype.card A) (P : Θ → S → PMF A) (θold : Θ) (s : T → S) (a : T → A) (t : T)
    (hP : Set.range (fun θ => P θ (s t)) = {q | ∀ b, q b ≠ 0}) {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ θ ∈ clipSet (fun θ s b => (P θ s b).toReal) θold s a t ε,
        klDiv (P θold (s t)).toMeasure (P θ (s t)).toMeasure) = ⊤ ∧
      (∀ θ, klDiv (P θold (s t)).toMeasure (P θ (s t)).toMeasure ≠ ⊤) ∧
      ∃ q : PMF A, q (a t) = P θold (s t) (a t) ∧ (∃ b, b ≠ a t ∧ q b = 0) ∧
        klDiv (P θold (s t)).toMeasure q.toMeasure = ⊤ := by
  classical
  have hp : ∀ b, P θold (s t) b ≠ 0 := by
    have : P θold (s t) ∈ Set.range (fun θ => P θ (s t)) := ⟨θold, rfl⟩
    rw [hP] at this
    exact this
  have hpos : ∀ b, 0 < (P θold (s t) b).toReal := fun b =>
    ENNReal.toReal_pos (hp b) ((P θold (s t)).apply_ne_top b)
  obtain ⟨a', a'', ha', ha'', h⟩ : ∃ a' a'', a' ≠ a t ∧ a'' ≠ a t ∧ a' ≠ a'' := by
    have hcard : 1 < (Finset.univ.erase (a t)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨b, c, hb, hc, hbc⟩ := Finset.one_lt_card_iff.1 hcard
    exact ⟨b, c, Finset.ne_of_mem_erase hb, Finset.ne_of_mem_erase hc, hbc⟩
  have hfin : ∀ θ, klDiv (P θold (s t)).toMeasure (P θ (s t)).toMeasure ≠ ⊤ := by
    intro θ
    have : P θ (s t) ∈ Set.range (fun θ => P θ (s t)) := ⟨θ, rfl⟩
    rw [hP] at this
    intro htop
    obtain ⟨b, hb, -⟩ := klDiv_toMeasure_eq_top_iff.1 htop
    exact this b hb
  refine ⟨?_, hfin, ?_⟩
  · rw [iSup₂_eq_top]
    intro M hM
    set p := P θold (s t) with hpdef
    set M' := M.toReal
    have hM' : 0 ≤ M' := ENNReal.toReal_nonneg
    set δ := Real.exp (-((M' + 2) / (p a').toReal)) with hδ
    have h0 : 0 < δ := Real.exp_pos _
    have h1 : δ ≤ 1 := by
      rw [hδ, Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (by linarith) (hpos a').le
    set q := shift p h h0.le h1
    have hq : ∀ b, q b ≠ 0 := by
      intro b hb
      have h2 := toReal_shift p h h0.le h1 b
      rw [show shift p h h0.le h1 b = q b from rfl, hb, ENNReal.toReal_zero] at h2
      by_cases hb' : b = a'
      · subst hb'
        rw [shiftMass_left p h] at h2
        nlinarith [hpos b]
      · by_cases hb'' : b = a''
        · subst hb''
          rw [shiftMass_right p h] at h2
          nlinarith [hpos b, hpos a']
        · rw [shiftMass_of_ne p hb' hb''] at h2
          linarith [hpos b]
    obtain ⟨θ, hθ⟩ : q ∈ Set.range (fun θ => P θ (s t)) := by
      rw [hP]
      exact hq
    have hθ' : P θ (s t) = q := hθ
    have hratio : ratio (fun θ s b => (P θ s b).toReal) θold s a t θ = 1 := by
      simp only [ratio]
      rw [hθ', ← hpdef, toReal_shift, shiftMass_of_ne p ha'.symm ha''.symm,
        div_self (hpos (a t)).ne']
    refine ⟨θ, ⟨by rw [hratio]; linarith, by rw [hratio]; linarith⟩, ?_⟩
    have hqfin : klDiv p.toMeasure q.toMeasure ≠ ⊤ := by
      intro htop
      obtain ⟨b, hb, -⟩ := klDiv_toMeasure_eq_top_iff.1 htop
      exact hq b hb
    rw [hθ', ← ENNReal.ofReal_toReal hqfin, ENNReal.lt_ofReal_iff_toReal_lt hM.ne]
    have hb := le_toReal_klDiv_shift h h0 h1 hp
    have hlog : (p a').toReal * Real.log δ⁻¹ = M' + 2 := by
      rw [Real.log_inv, hδ, Real.log_exp]
      field_simp [(hpos a').ne']
    linarith
  · refine ⟨shift (P θold (s t)) h le_rfl zero_le_one, ?_, ⟨a', ha', ?_⟩, ?_⟩
    · rw [shift_apply, shiftMass_of_ne _ ha'.symm ha''.symm,
        ENNReal.ofReal_toReal ((P θold (s t)).apply_ne_top _)]
    · rw [shift_apply, shiftMass_left _ h, zero_mul, ENNReal.ofReal_zero]
    · refine klDiv_toMeasure_eq_top_iff.2 ⟨a', ?_, hp a'⟩
      rw [shift_apply, shiftMass_left _ h, zero_mul, ENNReal.ofReal_zero]

-- The Gaussian case of `iSup_klDiv_clipSet_eq_top`: for a family of Gaussian distributions on
-- `EuclideanSpace ℝ ι`, `ι` nonempty, whose means and covariances at `s t` are exactly the pairs
-- with a positive definite covariance, the divergence from the old distribution is infinite in
-- supremum over the clipping set of the density ratio.
theorem iSup_klDiv_clipSet_eq_top_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : Θ → S → EuclideanSpace ℝ ι) (C : Θ → S → Matrix ι ι ℝ) (θold : Θ) (s : T → S)
    (x : T → EuclideanSpace ℝ ι) (t : T)
    (hmC : Set.range (fun θ => (m θ (s t), C θ (s t))) = {p | p.2.PosDef}) {ε : ℝ} (hε : 0 ≤ ε) :
    (⨆ θ ∈ clipSet (fun θ s y => MetaMathlibExt.multivariateGaussianPDFReal (m θ s) (C θ s) y)
        θold s x t ε,
      klDiv (multivariateGaussian (m θold (s t)) (C θold (s t)))
        (multivariateGaussian (m θ (s t)) (C θ (s t)))) = ⊤ := by
  have hold : (C θold (s t)).PosDef := by
    have : (m θold (s t), C θold (s t)) ∈
        Set.range (fun θ => (m θ (s t), C θ (s t))) := ⟨θold, rfl⟩
    rw [hmC] at this
    exact this
  set μ₀ := m θold (s t) with hμ₀
  set S₀ := C θold (s t) with hS₀
  set y := x t with hy
  set n : ℕ := Fintype.card ι with hn_def
  have hn : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set K : ℝ := ((√(2 * Real.pi)) ^ n)⁻¹ with hK_def
  have hK : 0 < K := inv_pos.2 (pow_pos (Real.sqrt_pos.2 (by positivity)) _)
  set c := MetaMathlibExt.multivariateGaussianPDFReal μ₀ S₀ y with hc_def
  have hc : 0 < c := MetaMathlibExt.multivariateGaussianPDFReal_pos μ₀ hold y
  set Tr := S₀.trace with hTr_def
  have hTr : 0 < Tr := hold.trace_pos
  have hd : 0 < S₀.det := hold.det_pos
  rw [iSup₂_eq_top]
  intro M hM
  set M' := M.toReal
  have hM' : 0 ≤ M' := ENNReal.toReal_nonneg
  set W₀ := (4 * M' + 2 * n * Real.log (2 * n / Tr) + 2 * Real.log S₀.det) / Tr with hW₀
  set l := min (min 1 ((K / c) ^ 2)) (1 / (max W₀ 0 + 1)) with hl_def
  have hmax : 0 < max W₀ 0 + 1 := by positivity
  have hl0 : 0 < l := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hl1 : l ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hl2 : l ≤ (K / c) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hl3 : l ≤ 1 / (max W₀ 0 + 1) := min_le_right _ _
  have hw : W₀ < l⁻¹ := by
    have h4 : max W₀ 0 + 1 ≤ l⁻¹ := by
      rw [le_inv_comm₀ hmax hl0, ← one_div]
      exact hl3
    linarith [le_max_left W₀ 0]
  set peak := K * (√(l ^ n))⁻¹ with hpeak_def
  have hsq : 0 < √(l ^ n) := Real.sqrt_pos.2 (pow_pos hl0 n)
  have hpeak : c ≤ peak := by
    have h1' : l ^ n ≤ l := pow_le_of_le_one hl0.le hl1 hn.ne'
    have h3' : √l ≤ K / c := by
      rw [show K / c = √((K / c) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt hl2
    have h4' : √(l ^ n) ≤ K / c := (Real.sqrt_le_sqrt h1').trans h3'
    calc c = K / (K / c) := by field_simp
      _ ≤ K / √(l ^ n) := div_le_div_of_nonneg_left hK.le hsq h4'
      _ = peak := by rw [div_eq_mul_inv]
  have hpeak0 : 0 < peak := hc.trans_le hpeak
  set L := Real.log (peak / c) with hL_def
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div hc).2 hpeak)
  set τ := √(2 * l * L) with hτ
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i₀ 1) with he
  set μ := y + τ • e with hμ
  have hee : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    simp [e]
  have hquad : WithLp.ofLp (y - μ) ⬝ᵥ WithLp.ofLp (y - μ) = 2 * l * L := by
    have h5 : y - μ = -(τ • e) := by
      rw [hμ, sub_add_cancel_left]
    rw [h5, WithLp.ofLp_neg, WithLp.ofLp_smul, neg_dotProduct, dotProduct_neg, neg_neg,
      smul_dotProduct, dotProduct_smul, hee, smul_eq_mul, smul_eq_mul, mul_one,
      Real.mul_self_sqrt (by positivity)]
  have hdens : MetaMathlibExt.multivariateGaussianPDFReal μ (l • (1 : Matrix ι ι ℝ)) y = c := by
    rw [pdf_smul_one hl0, hquad]
    have h6 : -(l⁻¹ * (2 * l * L)) / 2 = -L := by
      field_simp
    rw [h6, Real.exp_neg, Real.exp_log (div_pos hpeak0 hc), ← hpeak_def, inv_div]
    field_simp
  have hPD : (l • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hl0
  obtain ⟨θ, hθ⟩ : (μ, l • (1 : Matrix ι ι ℝ)) ∈
      Set.range (fun θ => (m θ (s t), C θ (s t))) := by
    rw [hmC]
    exact hPD
  have hm : m θ (s t) = μ := congrArg Prod.fst hθ
  have hC : C θ (s t) = l • (1 : Matrix ι ι ℝ) := congrArg Prod.snd hθ
  have hratio : ratio (fun θ s y => MetaMathlibExt.multivariateGaussianPDFReal (m θ s) (C θ s) y)
      θold s x t θ = 1 := by
    simp only [ratio]
    rw [hm, hC, ← hy, hdens, ← hμ₀, ← hS₀, ← hc_def, div_self hc.ne']
  refine ⟨θ, ⟨by rw [hratio]; linarith, by rw [hratio]; linarith⟩, ?_⟩
  rw [hm, hC, klDiv_multivariateGaussian μ₀ μ S₀ _ hold hPD,
    ENNReal.lt_ofReal_iff_toReal_lt hM.ne]
  have hb := le_klReal_smul_one hold hl0 μ₀ μ
  have hwpos : 0 < l⁻¹ := inv_pos.2 hl0
  have hA' : 0 < l⁻¹ * Tr / (2 * n) := by positivity
  have hB' : 0 < 2 * (n : ℝ) / Tr := by positivity
  have e1 : l⁻¹ * Tr / (2 * n) * (2 * n / Tr) = l⁻¹ := by
    field_simp
  have e2 := Real.log_mul hA'.ne' hB'.ne'
  rw [e1] at e2
  have e3 := Real.log_le_sub_one_of_pos hA'
  have hX : Real.log l⁻¹ ≤ l⁻¹ * Tr / (2 * n) - 1 + Real.log (2 * n / Tr) := by linarith
  have e4 : (n : ℝ) * Real.log l = -((n : ℝ) * Real.log l⁻¹) := by
    rw [Real.log_inv]
    ring
  have e5 : (n : ℝ) * (l⁻¹ * Tr / (2 * n) - 1 + Real.log (2 * n / Tr)) =
      l⁻¹ * Tr / 2 - n + n * Real.log (2 * n / Tr) := by
    field_simp
  have e6 : 4 * M' + 2 * n * Real.log (2 * n / Tr) + 2 * Real.log S₀.det < l⁻¹ * Tr :=
    (div_lt_iff₀ hTr).1 hw
  have e7 := mul_le_mul_of_nonneg_left hX hnR.le
  rw [e5] at e7
  rw [e4] at hb
  linarith

/-- **Ratio clipping does not bound the KL divergence.** Fix a state $s_t$, an action $a_t$, a
clipping parameter $\epsilon \ge 0$ and a family of policies indexed by parameters $\theta$, where
$\pi_\theta(a \mid s_t)$ is the mass or the density of the action $a$ under the action distribution
$\pi_\theta(\cdot \mid s_t)$. For an old parameter $\theta_{\mathrm{old}}$, let
$r_t(\theta) = \pi_\theta(a_t \mid s_t)/\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$ (with $x/0 = 0$),
let $\Theta = \{\theta : 1 - \epsilon \le r_t(\theta) \le 1 + \epsilon\}$, and let
$\mathrm{KL}(\mu \,\|\, \nu) \in [0, \infty]$ be the Kullback–Leibler divergence. For an integer
$D \ge 1$ and Gaussian policies on $\mathbb R^D$,
$\pi_\theta(\cdot \mid s_t) = \mathcal N(\mu_\theta, \Sigma_\theta)$ with a mean
$\mu_\theta \in \mathbb R^D$ and a symmetric positive definite $D \times D$ matrix $\Sigma_\theta$,
and

$$\pi_\theta(a \mid s_t) = \frac{1}{(2\pi)^{D/2}\sqrt{\det \Sigma_\theta}}
  \exp\Bigl(-\frac{(a - \mu_\theta)^\top \Sigma_\theta^{-1} (a - \mu_\theta)}{2}\Bigr).$$

Then:

* if the actions form a finite set $A$ with at least $3$ elements and, as $\theta$ varies,
  $\pi_\theta(\cdot \mid s_t)$ ranges exactly over the probability vectors on $A$ with positive
  entries, then
  $\sup_{\theta \in \Theta} \mathrm{KL}(\pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t) \,\|\,
  \pi_\theta(\cdot \mid s_t)) = \infty$;
* in that case
  $\mathrm{KL}(\pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t) \,\|\, \pi_\theta(\cdot \mid s_t)) <
  \infty$ for every $\theta$;
* in that case some probability vector $q$ on $A$ with
  $q(a_t) = \pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$ vanishes on an action other than $a_t$
  and has $\mathrm{KL}(\pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t) \,\|\, q) = \infty$;
* if the actions form $\mathbb R^D$ and, as $\theta$ varies,
  $(\mu_\theta, \Sigma_\theta)$ ranges exactly over the pairs of a mean in $\mathbb R^D$ and a
  symmetric positive definite $D \times D$ matrix, then
  $\sup_{\theta \in \Theta} \mathrm{KL}(\mathcal N(\mu_{\theta_{\mathrm{old}}},
  \Sigma_{\theta_{\mathrm{old}}}) \,\|\, \mathcal N(\mu_\theta, \Sigma_\theta)) = \infty$.

Source: Y. Wang, H. He and X. Tan, "Truly Proximal Policy Optimization", Proceedings of the 35th
Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115,
https://proceedings.mlr.press/v115/wang20b.html, Section 4, Theorem 3, which is stated there for
policy classes ranging over the probability vectors with non-negative entries on at least three
actions and over the Gaussian distributions with symmetric positive semidefinite covariance; here
the entries are positive and the covariances definite, the clipping parameter is any
$\epsilon \ge 0$, and the statements on attainment and the proof are derived here. -/
theorem iSup_klDiv_clipSet_eq_top
    {Θ S A T : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (hA : 3 ≤ Fintype.card A) (P : Θ → S → PMF A) (θold : Θ) (s : T → S) (a : T → A) (t : T)
    (hP : Set.range (fun θ => P θ (s t)) = {q | ∀ b, q b ≠ 0})
    {Θ' S' T' ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : Θ' → S' → EuclideanSpace ℝ ι) (C : Θ' → S' → Matrix ι ι ℝ) (θold' : Θ')
    (s' : T' → S') (x : T' → EuclideanSpace ℝ ι) (t' : T')
    (hmC : Set.range (fun θ => (m θ (s' t'), C θ (s' t'))) = {p | p.2.PosDef})
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((⨆ θ ∈ clipSet (fun θ s b => (P θ s b).toReal) θold s a t ε,
        klDiv (P θold (s t)).toMeasure (P θ (s t)).toMeasure) = ⊤ ∧
      (∀ θ, klDiv (P θold (s t)).toMeasure (P θ (s t)).toMeasure ≠ ⊤) ∧
      ∃ q : PMF A, q (a t) = P θold (s t) (a t) ∧ (∃ b, b ≠ a t ∧ q b = 0) ∧
        klDiv (P θold (s t)).toMeasure q.toMeasure = ⊤) ∧
    (⨆ θ ∈ clipSet (fun θ s y => MetaMathlibExt.multivariateGaussianPDFReal (m θ s) (C θ s) y)
        θold' s' x t' ε,
      klDiv (multivariateGaussian (m θold' (s' t')) (C θold' (s' t')))
        (multivariateGaussian (m θ (s' t')) (C θ (s' t')))) = ⊤ :=
  ⟨iSup_klDiv_clipSet_eq_top_pmf hA P θold s a t hP hε,
    iSup_klDiv_clipSet_eq_top_gaussian m C θold' s' x t' hmC hε⟩

end Cslib.MachineLearning.PPO
