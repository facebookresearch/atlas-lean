/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.QuadraticEndemicEquilibrium
public import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Equilibria of two-stage contagion with renewal

The model is the one on the ATLAS page *Backward bifurcation in the two-stage contagion
model with renewal*. We give the four rates, the disease-free equilibrium, its linear
threshold and the number of distinct endemic equilibria. These are algebraic results.
-/

public section

noncomputable section

namespace Domains.Biology.TwoStageContagion

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Parameters for two-stage contagion with renewal. Both stages have contact rate $β>0$.
The direct promotion probability satisfies $0<ρ<1$. Weakness fades at rate $γ$, promoters
become inactive at rate $α$ and inactive individuals return at rate $η$, with $γ ≥ α > 0$
and $η > 0$. -/
structure Params where
  β : ℝ
  ρ : ℝ
  γ : ℝ
  α : ℝ
  η : ℝ
  hβ : 0 < β
  hρ : 0 < ρ
  hρ₁ : ρ < 1
  hα : 0 < α
  hη : 0 < η
  hαγ : α ≤ γ

namespace Params

variable (p : Params)

private lemma hγ : 0 < p.γ := p.hα.trans_le p.hαγ

/-- The rates of change of the susceptible, weakened, promoting and inactive shares,
in that order, at a real state $(S,W,I,R)$. -/
def field (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p.β * x 2 * x 0 + p.γ * x 1 + p.η * x 3,
    (1 - p.ρ) * p.β * x 2 * x 0 - p.β * x 2 * x 1 - p.γ * x 1,
    p.β * x 2 * x 1 + p.ρ * p.β * x 2 * x 0 - p.α * x 2,
    p.α * x 2 - p.η * x 3]

/-- The four rates sum to zero at every real state, even without normalisation. -/
theorem field_sum (x : Fin 4 → ℝ) : ∑ i, p.field x i = 0 := by
  simp [Fin.sum_univ_succ, field]
  ring

/-- Along any solution on an open interval, the total mass has the same value at
any two times in the interval. -/
theorem mass_conserved {J : Set ℝ} (hJ : IsOpen J) (hc : IsPreconnected J)
    {x : ℝ → Fin 4 → ℝ} (hx : ∀ t ∈ J, HasDerivAt x (p.field (x t)) t)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : ∑ i, x s i = ∑ i, x t i := by
  have hsum (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun v => ∑ i, x v i) 0 u := by
    rw [← p.field_sum (x u)]
    exact HasDerivAt.fun_sum (fun i _ => hasDerivAt_pi.mp (hx u hu) i)
  exact hJ.is_const_of_deriv_eq_zero hc (f := fun v => ∑ i, x v i)
    (fun u hu => (hsum u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hsum u hu).deriv) hs ht

/-- A nonnegative state of total mass one at which all four rates vanish. -/
def IsEquilibrium (x : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ p.field x = 0

/-- A state is a disease-free equilibrium (an equilibrium with no promoters) exactly
when its shares $(S,W,I,R)$ are $(1,0,0,0)$. -/
theorem diseaseFree_iff (x : Fin 4 → ℝ) :
    p.IsEquilibrium x ∧ x 2 = 0 ↔ x = ![1, 0, 0, 0] := by
  constructor
  · rintro ⟨⟨_, hsum, he⟩, hi⟩
    have hw := congrFun he 1
    have hr := congrFun he 3
    simp [field, hi, p.hγ.ne', p.hη.ne'] at hw hr
    funext i
    fin_cases i <;> simp [hi, hw, hr]
    linarith
  · rintro rfl
    refine ⟨⟨?_, by norm_num, ?_⟩, rfl⟩
    · intro i
      fin_cases i <;> norm_num
    · funext i
      fin_cases i <;> simp [field]

/-- The next-generation reproduction number for one promoter class, with direct
promotion rate $ρβ$ and inactivation rate $α$ at the disease-free state. -/
def reproduction : ℝ := R0 ((p.ρ * p.β) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (p.α • 1)

/-- The reproduction number of the two-stage model is $ρβ/α$. -/
theorem reproduction_eq : p.reproduction = p.ρ * p.β / p.α :=
  R0_smul_one_of_nonneg (mul_pos p.hρ p.hβ).le p.hα

/-- The linear promoter growth rate $ρβ-α$ at the disease-free state is positive
exactly when the reproduction number exceeds one. -/
theorem growth_pos_iff : 0 < p.ρ * p.β - p.α ↔ 1 < p.reproduction := by
  rw [p.reproduction_eq, lt_div_iff₀ p.hα, one_mul, sub_pos]

/-- The disease-free linearisation in the coordinates $(S,I,R)$ with $W=1-S-I-R$. -/
def diseaseFreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p.γ, -p.β - p.γ, p.η - p.γ;
     0, p.ρ * p.β - p.α, 0;
     0, p.α, -p.η]

/-- For a displacement $(s,i,r)$ from the disease-free state with total mass fixed
at one, the reduced rates equal the disease-free matrix times the displacement plus
$(-βis,βi((ρ-1)s-i-r),0)$. -/
theorem field_expansion (s i r : ℝ) :
    let y := p.field ![1 + s, -s - i - r, i, r]
    ![y 0, y 2, y 3] = p.diseaseFreeMatrix.mulVec ![s, i, r] +
      ![-p.β * i * s, p.β * i * ((p.ρ - 1) * s - i - r), 0] := by
  funext j
  fin_cases j <;> simp [field, diseaseFreeMatrix] <;> ring

/-- All eigenvalues of the reduced disease-free matrix have negative real parts
exactly when the reproduction number is strictly below one. -/
theorem diseaseFreeMatrix_isHurwitz_iff : p.diseaseFreeMatrix.IsHurwitz ↔ p.reproduction < 1 := by
  obtain ⟨h₂, h₁, h₀⟩ := p.diseaseFreeMatrix.charpoly_coeff_fin_three
  rw [Matrix.isHurwitz_iff_charpoly_coeff_fin_three, h₂, h₁, h₀, p.reproduction_eq,
    div_lt_iff₀ p.hα, one_mul, ← sub_pos]
  simp only [diseaseFreeMatrix, Matrix.trace_fin_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    Matrix.cons_val, neg_add_rev, neg_neg, neg_sub, sub_zero, Matrix.det_fin_three, neg_mul,
    mul_neg, mul_zero, zero_mul, neg_zero, add_zero, Left.neg_pos_iff]
  rw [show p.ρ * p.β - p.α = -(p.α - p.ρ * p.β) by ring]
  have hg := p.hγ
  have he := p.hη
  constructor
  · rintro ⟨_, h, _⟩
    by_contra! hn
    nlinarith [mul_nonneg (mul_pos hg he).le (sub_nonneg.mpr hn)]
  · intro h
    have hp := sub_pos.mpr h
    refine ⟨by linarith, ?_, ?_⟩
    · nlinarith [mul_pos (mul_pos hg he) hp]
    · rw [← sub_pos]
      convert_to 0 < (p.γ + p.η) * (p.γ + (p.α - p.ρ * p.β)) *
        (p.η + (p.α - p.ρ * p.β)) using 1
      · ring
      positivity

/-- The ratio $κ=1+α/η$ of the combined promoting and inactive shares to the
promoting share at an endemic equilibrium. -/
def kappa : ℝ := 1 + p.α / p.η

private lemma kappa_pos : 0 < p.kappa := add_pos one_pos (div_pos p.hα p.hη)

/-- Linear coefficient of the endemic quadratic in the contact pressure $t=β I$.
The leading and constant coefficients are $κ$ and $γ(α-ρβ)$ respectively. -/
def linearCoeff : ℝ := p.ρ * p.γ * p.kappa + p.α * (2 - p.ρ) - p.β

/-- The state associated to contact pressure $t=β I$ by the endemic balance equations.
The formula is defined for all real $t$, using division by zero equal to zero. -/
def candidate (t : ℝ) : Fin 4 → ℝ :=
  ![p.α * (t + p.γ) / (p.β * (t + p.ρ * p.γ)),
    p.α * (1 - p.ρ) * t / (p.β * (t + p.ρ * p.γ)), t / p.β, p.α * t / (p.β * p.η)]

private lemma eq_candidate (x : Fin 4 → ℝ) (he : p.IsEquilibrium x) {t : ℝ}
    (ht : 0 < t) (hx : p.β * x 2 = t) : x = p.candidate t := by
  have hw := congrFun he.2.2 1
  have hi := congrFun he.2.2 2
  have hr := congrFun he.2.2 3
  dsimp [field] at hw hi hr
  have hI : x 2 ≠ 0 := right_ne_zero_of_mul (show p.β * x 2 ≠ 0 by rw [hx]; exact ht.ne')
  have ha : p.β * x 1 + p.ρ * p.β * x 0 = p.α := by
    apply mul_left_cancel₀ hI
    linear_combination hi
  have hb : (1 - p.ρ) * t * x 0 - (t + p.γ) * x 1 = 0 := by
    rw [← hx]
    linear_combination hw
  have hd := (mul_pos p.hβ (add_pos ht (mul_pos p.hρ p.hγ))).ne'
  funext i
  fin_cases i <;> dsimp [candidate]
  · rw [eq_div_iff hd]
    linear_combination (t + p.γ) * ha + p.β * hb
  · rw [eq_div_iff hd]
    linear_combination (1 - p.ρ) * t * ha - p.ρ * p.β * hb
  · rw [eq_div_iff p.hβ.ne', mul_comm, hx]
  · rw [eq_div_iff (mul_pos p.hβ p.hη).ne']
    linear_combination p.α * hx - p.β * hr

/-- For $t>0$, the candidate is a normalised equilibrium precisely when
$κt^2 + (ργκ+α(2-ρ)-β)t + γ(α-ρβ)=0$. -/
theorem candidate_iff {t : ℝ} (ht : 0 < t) :
    p.IsEquilibrium (p.candidate t) ↔
      p.kappa * t ^ 2 + p.linearCoeff * t + p.γ * (p.α - p.ρ * p.β) = 0 := by
  have hb := p.hβ
  have he := p.hη
  have ha := p.hα
  have hg := p.hγ
  have hd := add_pos ht (mul_pos p.hρ hg)
  have hr := p.hρ
  have hw := sub_pos.mpr p.hρ₁
  have hn : ∀ i, 0 ≤ p.candidate t i := by
    intro i
    fin_cases i <;> dsimp [candidate] <;> positivity
  have hf : p.field (p.candidate t) = 0 := by
    funext i
    fin_cases i <;> dsimp [field, candidate] <;> field_simp [hd.ne'] <;> ring
  rw [IsEquilibrium, and_iff_right hn, and_iff_left hf, ← sub_eq_zero]
  dsimp [candidate, linearCoeff, kappa]
  field_simp [hd.ne']
  ring_nf

/-- The critical direct promotion probability $ρ^*=(\sqrt{αγκ}-α)/(γκ-α)$,
where $κ=1+α/η$. -/
def rhoStar : ℝ := (Real.sqrt (p.α * p.γ * p.kappa) - p.α) / (p.γ * p.kappa - p.α)

/-- The critical reproduction level $R_C$ for the regime $ρ<ρ^*$, written as
$ρ(α(2-ρ)-ργκ+2(1-ρ)\sqrt{αγκ})/α$. -/
def critical : ℝ := p.ρ * (p.α * (2 - p.ρ) - p.ρ * p.γ * p.kappa +
    2 * (1 - p.ρ) * Real.sqrt (p.α * p.γ * p.kappa)) / p.α

private lemma rhoStar_eq :
    p.rhoStar = Real.sqrt (p.α * p.γ * p.kappa) /
      (p.γ * p.kappa + Real.sqrt (p.α * p.γ * p.kappa)) := by
  have hk : 1 < p.kappa := lt_add_of_pos_right _ (div_pos p.hα p.hη)
  have hd := sub_pos.mpr (p.hαγ.trans_lt (lt_mul_of_one_lt_right p.hγ hk))
  have hs := add_pos_of_pos_of_nonneg (mul_pos p.hγ p.kappa_pos)
    (Real.sqrt_nonneg (p.α * p.γ * p.kappa))
  rw [rhoStar, div_eq_div_iff hd.ne' hs.ne']
  linear_combination Real.sq_sqrt (mul_pos (mul_pos p.hα p.hγ) p.kappa_pos).le

private lemma coeff_identity :
    let q := Real.sqrt (p.α * p.γ * p.kappa)
    p.γ * p.kappa * (p.ρ * p.linearCoeff - (p.α - p.ρ * p.β)) =
      (p.ρ * p.γ * p.kappa - (1 - p.ρ) * q) * (p.ρ * p.γ * p.kappa + (1 - p.ρ) * q) := by
  dsimp [linearCoeff]
  linear_combination (1 - p.ρ) ^ 2 * Real.sq_sqrt (mul_pos (mul_pos p.hα p.hγ) p.kappa_pos).le

/-- At reproduction number one, the linear coefficient in the endemic quadratic
is positive exactly for $ρ>ρ^*$ and negative exactly for $ρ<ρ^*$. -/
theorem linearCoeff_sign (h : p.reproduction = 1) :
    (0 < p.linearCoeff ↔ p.rhoStar < p.ρ) ∧ (p.linearCoeff < 0 ↔ p.ρ < p.rhoStar) := by
  rw [p.reproduction_eq, div_eq_iff p.hα.ne', one_mul] at h
  have he := p.coeff_identity
  dsimp only at he
  rw [h, sub_self, sub_zero, ← mul_assoc] at he
  have hs := add_pos (mul_pos (mul_pos p.hρ p.hγ) p.kappa_pos)
    (mul_pos (sub_pos.mpr p.hρ₁) (Real.sqrt_pos.mpr (mul_pos (mul_pos p.hα p.hγ) p.kappa_pos)))
  have hd := add_pos_of_pos_of_nonneg (mul_pos p.hγ p.kappa_pos)
    (Real.sqrt_nonneg (p.α * p.γ * p.kappa))
  have hm := mul_pos (mul_pos p.hγ p.kappa_pos) p.hρ
  rw [p.rhoStar_eq, div_lt_iff₀ hd, lt_div_iff₀ hd]
  constructor
  · rw [← mul_pos_iff_of_pos_left hm, he, mul_pos_iff_of_pos_right hs]
    constructor <;> intro h' <;> linarith
  · rw [← neg_pos, ← mul_pos_iff_of_pos_left hm, mul_neg, he, ← neg_mul,
      mul_pos_iff_of_pos_right hs]
    constructor <;> intro h' <;> linarith

/-- The set of normalised nonnegative equilibria with positive contact pressure
$β I$, equivalently with a positive share of promoters. -/
def endemic : Set (Fin 4 → ℝ) := {x | p.IsEquilibrium x ∧ 0 < p.β * x 2}

private lemma counts :
    let Δ := discrim p.kappa p.linearCoeff (p.γ * (p.α - p.ρ * p.β))
    (1 < p.reproduction → p.endemic.encard = 1) ∧
    (p.linearCoeff < 0 → p.reproduction = 1 ∨ Δ = 0 → p.endemic.encard = 1) ∧
    (p.reproduction < 1 → p.linearCoeff < 0 → 0 < Δ → p.endemic.encard = 2) ∧
    (p.reproduction ≤ 1 → 0 ≤ p.linearCoeff → p.endemic.encard = 0) ∧
    (p.reproduction < 1 → Δ < 0 → p.endemic.encard = 0) := by
  have hn : p.γ * (p.α - p.ρ * p.β) < 0 ↔ 1 < p.reproduction := by
    rw [← p.growth_pos_iff, ← neg_pos, ← mul_neg, neg_sub, mul_pos_iff_of_pos_left p.hγ]
  have hz : p.γ * (p.α - p.ρ * p.β) = 0 ↔ p.reproduction = 1 := by
    rw [p.reproduction_eq, div_eq_iff p.hα.ne', one_mul, mul_eq_zero, or_iff_right p.hγ.ne',
      sub_eq_zero, eq_comm]
  have hp : 0 < p.γ * (p.α - p.ρ * p.β) ↔ p.reproduction < 1 := by
    rw [p.reproduction_eq, div_lt_iff₀ p.hα, one_mul, mul_pos_iff_of_pos_left p.hγ, sub_pos]
  have h := QuadraticEndemicEquilibrium.endemic_equilibrium_classification
    ((p.ρ * p.β) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (p.α • 1) p.IsEquilibrium
    (fun x => p.β * x 2) ![1, 0, 0, 0] ⟨((p.diseaseFree_iff _).2 rfl).1, mul_zero _⟩
    p.kappa p.linearCoeff (p.γ * (p.α - p.ρ * p.β)) p.kappa_pos hn hz hp
    (fun x he ht => (p.candidate_iff ht).mp ((p.eq_candidate x he ht rfl) ▸ he))
    (fun x y hx ht hy _hu hxy => (p.eq_candidate x hx ht rfl).trans
      (p.eq_candidate y hy ht hxy.symm).symm)
    (fun t ht hq => ⟨p.candidate t, (p.candidate_iff ht).mpr hq, mul_div_cancel₀ t p.hβ.ne'⟩)
  obtain ⟨h₁, hdouble, h₂, h₀, hnone, _⟩ := h
  refine ⟨h₁, fun hb hr => hdouble ⟨hb, hr.imp_left hz.mpr⟩,
    fun hr hb hd => (h₂ ⟨hr, hb, hd⟩).1, fun hr hb => hnone ⟨hb, hr⟩, ?_⟩
  intro hr hd
  apply h₀
  rintro (hgt | ⟨_, hzero | heq⟩ | ⟨_, _, hpos⟩)
  · exact hr.not_gt hgt
  · exact hr.ne (hz.mp hzero)
  · exact hd.ne heq
  · exact hd.not_gt hpos

/-- There is exactly one endemic equilibrium for reproduction number above one.
For $ρ≥ρ^*$ there are none at or below one. -/
theorem endemic_count :
    (1 < p.reproduction → p.endemic.encard = 1) ∧
    (p.rhoStar ≤ p.ρ → p.reproduction ≤ 1 → p.endemic.encard = 0) := by
  refine ⟨p.counts.1, fun hr hn => p.counts.2.2.2.1 hn ?_⟩
  rw [p.reproduction_eq, div_le_iff₀ p.hα, one_mul] at hn
  have hg := mul_pos p.hγ p.kappa_pos
  have hd := add_pos_of_pos_of_nonneg hg (Real.sqrt_nonneg (p.α * p.γ * p.kappa))
  rw [p.rhoStar_eq, div_le_iff₀ hd] at hr
  have hq := mul_pos (sub_pos.mpr p.hρ₁) (Real.sqrt_pos.mpr (mul_pos p.hα hg))
  rw [← mul_assoc] at hq
  have hs := mul_nonneg (show 0 ≤ p.ρ * p.γ * p.kappa -
      (1 - p.ρ) * Real.sqrt (p.α * p.γ * p.kappa) by linarith)
    (add_pos (mul_pos (mul_pos p.hρ p.hγ) p.kappa_pos) hq).le
  rw [← p.coeff_identity, mul_nonneg_iff_of_pos_left hg, sub_nonneg] at hs
  exact (mul_nonneg_iff_of_pos_left p.hρ).mp ((sub_nonneg.mpr hn).trans hs)

/-- When $ρ<ρ^*$, the critical reproduction level $R_C$ is below one. There are no
endemic equilibria below $R_C$, one at $R_C$, two strictly between $R_C$ and one,
and one at or above one. The counts distinguish states, not root multiplicities. -/
theorem endemic_count_of_lt_rhoStar (hr : p.ρ < p.rhoStar) :
    p.critical < 1 ∧
    (p.reproduction < p.critical → p.endemic.encard = 0) ∧
    (p.reproduction = p.critical → p.endemic.encard = 1) ∧
    (p.critical < p.reproduction → p.reproduction < 1 → p.endemic.encard = 2) ∧
    (1 ≤ p.reproduction → p.endemic.encard = 1) := by
  let u := p.ρ * p.γ * p.kappa
  let v := (1 - p.ρ) * Real.sqrt (p.α * p.γ * p.kappa)
  let B := p.α * (2 - p.ρ) - u + 2 * v
  have hg := mul_pos p.hγ p.kappa_pos
  have hu : 0 < u := mul_pos (mul_pos p.hρ p.hγ) p.kappa_pos
  have huv : u < v := by
    rw [p.rhoStar_eq, lt_div_iff₀ (add_pos_of_pos_of_nonneg hg (Real.sqrt_nonneg _))] at hr
    dsimp [u, v]
    linarith
  have hsq := Real.sq_sqrt (mul_pos (mul_pos p.hα p.hγ) p.kappa_pos).le
  have hc : p.critical = p.ρ * B / p.α := by unfold critical B u v; ring
  have hc₁ : p.critical < 1 := by
    rw [hc, div_lt_iff₀ p.hα, one_mul, ← sub_pos, ← mul_pos_iff_of_pos_left hg]
    convert_to 0 < (v - u) ^ 2 using 1
    · dsimp [B, u, v]
      linear_combination -(1 - p.ρ) ^ 2 * hsq
    exact sq_pos_of_pos (sub_pos.mpr huv)
  have hB : p.linearCoeff = B - p.β - 2 * (v - u) := by unfold linearCoeff B u; ring
  have hΔ : discrim p.kappa p.linearCoeff (p.γ * (p.α - p.ρ * p.β)) =
      (p.β - B) * (2 * (u + v) - p.linearCoeff) := by
    dsimp [B, u, v, discrim, linearCoeff]
    linear_combination 4 * (1 - p.ρ) ^ 2 * hsq
  obtain ⟨h₁, hdouble, h₂, hnone, h₀⟩ := p.counts
  refine ⟨hc₁, ?_, ?_, ?_, ?_⟩
  · intro h
    have hlt := h.trans hc₁
    rw [p.reproduction_eq, hc, div_lt_div_iff_of_pos_right p.hα,
      mul_lt_mul_iff_right₀ p.hρ] at h
    by_cases hb : 0 ≤ p.linearCoeff
    · exact hnone hlt.le hb
    · apply h₀ hlt
      rw [hΔ]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith)
  · intro h
    rw [p.reproduction_eq, hc, div_left_inj₀ p.hα.ne', mul_right_inj' p.hρ.ne'] at h
    exact hdouble (by linarith) (.inr (by rw [hΔ, h, sub_self, zero_mul]))
  · intro h hlt
    rw [p.reproduction_eq, hc, div_lt_div_iff_of_pos_right p.hα,
      mul_lt_mul_iff_right₀ p.hρ] at h
    apply h₂ hlt (by linarith)
    rw [hΔ]
    exact mul_pos (sub_pos.mpr h) (by linarith)
  · intro h
    rcases h.eq_or_lt with he | hgt
    · exact hdouble ((p.linearCoeff_sign he.symm).2.mpr hr) (.inl he.symm)
    · exact h₁ hgt

end Params

end Domains.Biology.TwoStageContagion
