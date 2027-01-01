/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.ScalarLinearPositivity

/-!
# An invariant region for three host age groups and one vector population

`Region.Rates.invariant` shows that solutions starting in `region` stay in `region` and
solutions starting in `box` stay in `box`. The latter requires the initial state to be
in `region` and all four susceptible levels to be at most their disease-free values.
The common denominator is the human total. Summing over each age group cancels the
internal transfers, so the age totals can be controlled before the individual signs
are known. For solutions starting in `region`, the denominator stays positive.

The scalar bounds use `le_exp_mul_of_hasDerivWithinAt_Ici` and
`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt`.
With the reciprocal total fixed at its value along the solution, the field is polynomial
in the state and the supplied reciprocal. On compact time intervals the latter ranges
over a compact set. This gives the uniform local bounds for
`MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward`.
-/

@[expose] public noncomputable section

open Set MathlibExt.Analysis.ODE
open Finset (sum_le_sum sum_nonneg mul_sum univ)

namespace Region

/-- Three rows of five human compartments, followed by three vector compartments. -/
abbrev State := ((Fin 3 × Fin 5) ⊕ Fin 3) → ℝ

/-- Human coordinate: age `0,1,2` is juvenile, adult or senior. The columns are
susceptible, exposed, asymptomatic infectious, symptomatic infectious and recovered. -/
def H (i : Fin 3) (j : Fin 5) : (Fin 3 × Fin 5) ⊕ Fin 3 := .inl (i, j)

/-- Vector coordinate: susceptible, exposed or infectious, in that order. -/
def M (j : Fin 3) : (Fin 3 × Fin 5) ⊕ Fin 3 := .inr j

/-- Human population of age `i`. -/
def row (x : State) (i : Fin 3) := ∑ j, x (H i j)

/-- Total human population. -/
def total (x : State) := ∑ i, row x i

/-- Total vector population. -/
def vectors (x : State) := ∑ j, x (M j)

/-- All rates are nonnegative, with positive death rates for the two population caps
and positive human recruitment for the disease-free state to have a positive human total. -/
structure Rates where
  /-- Juvenile recruitment. -/
  p : ℝ
  /-- Vector recruitment. -/
  q : ℝ
  /-- Juvenile to adult maturation. -/
  α : ℝ
  /-- Adult to senior maturation. -/
  ξ : ℝ
  /-- Human death rates. -/
  μ : Fin 3 → ℝ
  /-- Vector death rate. -/
  m : ℝ
  /-- Progression rates from exposure in humans. -/
  σ : Fin 3 → ℝ
  /-- Asymptomatic fractions among new infectious humans. -/
  f : Fin 3 → ℝ
  /-- Asymptomatic recovery rates. -/
  γA : Fin 3 → ℝ
  /-- Symptomatic recovery rates. -/
  γS : Fin 3 → ℝ
  /-- Progression rate from exposure in vectors. -/
  σM : ℝ
  /-- Biting rate. -/
  b : ℝ
  /-- Per-bite transmission probabilities to each human age group. -/
  β : Fin 3 → ℝ
  /-- Per-bite transmission probability to vectors. -/
  βM : ℝ
  /-- Recruitment, maturation and vector parameter ranges. -/
  admissible : 0 < p ∧ 0 ≤ q ∧ 0 ≤ α ∧ 0 ≤ ξ ∧ 0 < m ∧ 0 ≤ σM ∧ 0 ≤ b ∧ βM ∈ Icc 0 1
  /-- Age-dependent parameter ranges. -/
  ages : ∀ i, 0 < μ i ∧ 0 ≤ σ i ∧ f i ∈ Icc 0 1 ∧ 0 ≤ γA i ∧ 0 ≤ γS i ∧ β i ∈ Icc 0 1

namespace Rates

variable (r : Rates)

/-- Natural death plus maturation out of each age group. -/
def loss : Fin 3 → ℝ := ![r.α + r.μ 0, r.ξ + r.μ 1, r.μ 2]

/-- Recruitment into the first age group and transfers into the next two groups. -/
def inflow (p : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![p, r.α * y 0, r.ξ * y 1]

/-- Changes of infection status within an age group, with `a` the reciprocal human total. -/
def changes (a : ℝ) (x : State) (i : Fin 3) : Fin 5 → ℝ :=
  let u := r.β i * r.b * x (M 2) * a * x (H i 0)
  let v := r.σ i * x (H i 1)
  ![-u, u - v, r.f i * v - r.γA i * x (H i 2),
    (1 - r.f i) * v - r.γS i * x (H i 3), r.γA i * x (H i 2) + r.γS i * x (H i 3)]

/-- The full right-hand side with the reciprocal human total supplied separately.
Every human column matures, and only susceptible juveniles receive recruitment. -/
def ratesAt (a : ℝ) (x : State) : State :=
  let u := r.βM * r.b * (∑ i, (x (H i 2) + x (H i 3))) * a * x (M 0)
  Sum.elim (fun ij => r.inflow (if ij.2 = 0 then r.p else 0) (fun k => x (H k ij.2)) ij.1
    + r.changes a x ij.1 ij.2 - r.loss ij.1 * x (H ij.1 ij.2))
    ![r.q - u - r.m * x (M 0), u - (r.m + r.σM) * x (M 1), r.σM * x (M 1) - r.m * x (M 2)]

/-- The 18-compartment field. Both directions of transmission use `1 / total x`. -/
def field (x : State) := r.ratesAt (total x)⁻¹ x

/-- Minimum human death rate across the three age groups. -/
def μH := min (r.μ 0) (min (r.μ 1) (r.μ 2))

/-- Susceptible human levels at the disease-free equilibrium. -/
def level : Fin 3 → ℝ :=
  let u := r.p / r.loss 0
  let v := r.α * u / r.loss 1
  ![u, v, r.ξ * v / r.loss 2]

/-- Disease-free state with only susceptible compartments populated. -/
def center : State := Sum.elim (fun ij => if ij.2 = 0 then r.level ij.1 else 0)
  ![r.q / r.m, 0, 0]

/-- The nonnegative feasible region on the domain of the forces of infection. -/
def region (x : State) :=
  0 ≤ x ∧ 0 < total x ∧ total x ≤ r.p / r.μH ∧ vectors x ≤ r.q / r.m

/-- The feasible region with all four susceptible classes bounded by their disease-free levels. -/
def box (x : State) :=
  r.region x ∧ (∀ i, x (H i 0) ≤ r.level i) ∧ x (M 0) ≤ r.q / r.m

private theorem loss_pos (i : Fin 3) : 0 < r.loss i := by
  obtain ⟨_, _, ha, hb, _⟩ := r.admissible
  fin_cases i
  · exact add_pos_of_nonneg_of_pos ha (r.ages 0).1
  · exact add_pos_of_nonneg_of_pos hb (r.ages 1).1
  · exact (r.ages 2).1

private theorem inward (a : ℝ) (ha : 0 ≤ a) (x : State) (hx : ∀ k, 0 ≤ x k)
    (k) (hk : x k = 0) : 0 ≤ r.ratesAt a x k := by
  obtain ⟨hp, hq, hα, hξ, _, hσ, hb, hβ⟩ := r.admissible
  rcases k with ⟨i, j⟩ | j
  · change x (H i j) = 0 at hk
    have hin : 0 ≤ r.inflow (if j = 0 then r.p else 0) (fun k => x (H k j)) i := by
      fin_cases i
      · change 0 ≤ if j = 0 then r.p else 0
        split <;> simp [hp.le]
      · exact mul_nonneg hα (hx _)
      · exact mul_nonneg hξ (hx _)
    have hc : 0 ≤ r.changes a x i j := by
      obtain ⟨_, hs, ⟨hf, hf'⟩, hA, hS, hB, _⟩ := r.ages i
      have hf1 := sub_nonneg.mpr hf'
      have h₀ := hx (H i 0)
      have h₁ := hx (H i 1)
      have h₂ := hx (H i 2)
      have h₃ := hx (H i 3)
      have hv := hx (M 2)
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;>
        simp only [changes, Matrix.cons_val, hk, mul_zero, neg_zero, sub_zero] <;> positivity
    change 0 ≤ r.inflow _ _ i + r.changes a x i j - r.loss i * x (H i j)
    rw [hk, mul_zero, sub_zero]
    exact add_nonneg hin hc
  · change x (M j) = 0 at hk
    have hv := hx (M 0)
    have he := hx (M 1)
    have hβ₀ := hβ.1
    have hi : 0 ≤ ∑ i, (x (H i 2) + x (H i 3)) :=
      sum_nonneg fun i _ => add_nonneg (hx _) (hx _)
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢ <;>
      simp only [ratesAt, Sum.elim_inr, Matrix.cons_val, hk, mul_zero, sub_zero] <;> positivity

private theorem smooth : ContDiff ℝ 1 (fun p : ℝ × State => r.ratesAt p.1 p.2) := by
  apply contDiff_pi.mpr
  rintro (⟨i, j⟩ | j)
  · fin_cases i <;> fin_cases j <;>
      simp only [ratesAt, changes, inflow, Sum.elim_inl, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  · fin_cases j <;> simp only [ratesAt, Sum.elim_inr, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

private theorem orthant {x : ℝ → State}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (h₀ : 0 ≤ x 0) (hp : ∀ t ≥ 0, 0 < total (x t)) : ∀ t ≥ 0, 0 ≤ x t := by
  let a := fun t => (total (x t))⁻¹
  have hc : ContinuousOn a (Ici 0) := by
    have h : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousWithinAt
    have ht : Continuous (fun y : State => total y) := by unfold total row; fun_prop
    exact (ht.comp_continuousOn h).inv₀ fun t h' => (hp t h').ne'
  intro t ht
  refine preserves_nonnegative_of_lipschitzOnWith_of_inward (f := fun s => r.ratesAt (a s))
    (ordConnected_Ici) ?_ (fun s hs => r.inward _ (inv_nonneg.mpr (hp s hs).le))
    hx (show (0 : ℝ) ∈ Ici 0 from le_rfl) h₀ t ht ht
  intro s hs u _ _ R
  have hK := isCompact_Icc.image_of_continuousOn
    (hc.mono (show Icc s u ⊆ Ici 0 from fun _ hv => le_trans hs hv.1))
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hK.prod (isCompact_closedBall (0 : State) R)) r.smooth.locallyLipschitz.locallyLipschitzOn
  refine ⟨L, fun v hv => LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  have ha : a v ∈ a '' Icc s u := mem_image_of_mem a hv
  simpa [Prod.dist_eq, dist_nonneg] using hL.dist_le_mul (a v, y) ⟨ha, hy⟩ (a v, z) ⟨ha, hz⟩

private theorem row_field (y : State) (i : Fin 3) :
    row (r.field y) i = r.inflow r.p (row y) i - r.loss i * row y i := by
  fin_cases i <;> simp [row, field, H, ratesAt, changes, inflow, Fin.sum_univ_succ] <;> ring

private theorem total_field (y : State) :
    total (r.field y) = r.p - ∑ i, r.μ i * row y i := by
  simp [total, row_field, inflow, loss, Fin.sum_univ_succ]
  ring

private theorem vectors_field (y : State) : vectors (r.field y) = r.q - r.m * vectors y := by
  simp [vectors, M, field, ratesAt, Fin.sum_univ_succ]
  ring

private theorem μH_pos : 0 < r.μH :=
  lt_min (r.ages 0).1 (lt_min (r.ages 1).1 (r.ages 2).1)

private theorem total_le (y : State) (hy : 0 ≤ y) :
    total (r.field y) ≤ r.p - r.μH * total y := by
  rw [total_field, total, mul_sum]
  refine sub_le_sub_left (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun j _ => hy (H i j))) _
  fin_cases i <;> simp [μH]

private theorem cap {f g : ℝ → ℝ} {B k : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (g t) (Ici 0) t) (h₀ : f 0 ≤ B)
    (h : ∀ t ≥ 0, g t ≤ k * (B - f t)) : ∀ t ≥ 0, f t ≤ B := by
  intro t ht
  have hh := le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => f s - B) (u' := g) (a := k)
    (fun s hs => (hd s hs).sub_const B) (fun s hs => by linarith [h s hs]) ht
  exact sub_nonpos.mp (hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr h₀)))

variable {x : ℝ → State}

private theorem row_deriv (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => row (x s) i) (row (r.field (x t)) i) (Ici 0) t :=
  HasDerivWithinAt.fun_sum (A := fun j s => x s (H i j))
    (fun j _ => hasDerivWithinAt_pi.mp (hx t ht) (H i j))

private theorem total_deriv (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => total (x s)) (total (r.field (x t))) (Ici 0) t :=
  HasDerivWithinAt.fun_sum (A := fun i s => row (x s) i) (fun i _ => r.row_deriv hx i t ht)

private theorem rows_nonneg (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (h₀ : 0 ≤ x 0) : ∀ i t, 0 ≤ t → 0 ≤ row (x t) i := by
  obtain ⟨hp, _, hα, hξ, _⟩ := r.admissible
  have step (i : Fin 3) (h : ∀ t ≥ 0, 0 ≤ r.inflow r.p (row (x t)) i) :
      ∀ t ≥ 0, 0 ≤ row (x t) i := by
    have bound := cap (f := fun s => -row (x s) i) (g := fun s => -row (r.field (x s)) i)
      (B := 0) (k := r.loss i) (fun s hs => (r.row_deriv hx i s hs).neg)
      (neg_nonpos.mpr (sum_nonneg fun j _ => h₀ (H i j))) (fun s hs => by
        rw [row_field]; linarith [h s hs])
    exact fun t ht => neg_nonpos.mp (bound t ht)
  have hJ := step 0 fun _ _ => hp.le
  have hA := step 1 fun t ht => mul_nonneg hα (hJ t ht)
  have hS := step 2 fun t ht => mul_nonneg hξ (hA t ht)
  intro i
  fin_cases i
  · exact hJ
  · exact hA
  · exact hS

private theorem total_pos (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (h₀ : 0 ≤ x 0) (hp : 0 < total (x 0)) : ∀ t ≥ 0, 0 < total (x t) := by
  let k := max (r.μ 0) (max (r.μ 1) (r.μ 2))
  have hk (i : Fin 3) : r.μ i ≤ k := by fin_cases i <;> simp [k]
  have h := r.rows_nonneg hx h₀
  intro t ht
  refine ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt (k := k)
    (r.total_deriv hx) ?_ hp ht
  intro s hs
  rw [total_field, total, mul_sum]
  have hl := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (hk i) (h i s hs)
  linarith [r.admissible.1]

private theorem loss_level (i : Fin 3) : r.loss i * r.level i = r.inflow r.p r.level i := by
  fin_cases i
  · exact mul_div_cancel₀ _ (r.loss_pos 0).ne'
  · exact mul_div_cancel₀ _ (r.loss_pos 1).ne'
  · exact mul_div_cancel₀ _ (r.loss_pos 2).ne'

private theorem center_field : r.field r.center = 0 := by
  have hm := r.admissible.2.2.2.2.1
  funext k
  rcases k with ⟨i, j⟩ | j
  · fin_cases j
    · simpa [field, ratesAt, changes, center, H, M] using
        sub_eq_zero.mpr (r.loss_level i).symm
    all_goals fin_cases i <;> simp [field, ratesAt, changes, center, H, M, inflow]
  · fin_cases j <;> simp [field, ratesAt, center, H, M, mul_div_cancel₀ _ hm.ne']

private theorem center_box : r.box r.center := by
  obtain ⟨hp, hq, hα, hξ, hm, _⟩ := r.admissible
  have hJ : 0 < r.level 0 := div_pos hp (r.loss_pos 0)
  have hA : 0 ≤ r.level 1 := div_nonneg (mul_nonneg hα hJ.le) (r.loss_pos 1).le
  have hS : 0 ≤ r.level 2 := div_nonneg (mul_nonneg hξ hA) (r.loss_pos 2).le
  have h (i : Fin 3) : 0 ≤ r.level i := by
    fin_cases i
    · exact hJ.le
    · exact hA
    · exact hS
  have nn : 0 ≤ r.center := by
    rintro (⟨i, j⟩ | j)
    · change 0 ≤ if j = 0 then r.level i else 0
      split
      · exact h i
      · exact le_rfl
    · fin_cases j
      · exact div_nonneg hq hm.le
      · exact le_rfl
      · exact le_rfl
  refine ⟨⟨nn, ?_, ?_, ?_⟩, fun _ => le_rfl, le_rfl⟩
  · simp [total, row, center, H, Fin.sum_univ_succ]
    linarith
  · have hl := r.total_le _ nn
    rw [r.center_field, show total 0 = 0 by simp [total, row]] at hl
    rw [le_div_iff₀ r.μH_pos]
    linarith
  · simp [vectors, center, M, Fin.sum_univ_succ]

private theorem triangular {u v : Fin 3 → ℝ} {p : ℝ}
    (hu : ∀ i, r.loss i * u i = r.inflow p u i)
    (hv : ∀ i, r.loss i * v i = r.inflow p v i) : u = v := by
  have hJ : u 0 = v 0 := mul_left_cancel₀ (r.loss_pos 0).ne' ((hu 0).trans (hv 0).symm)
  have hA : u 1 = v 1 := by
    apply mul_left_cancel₀ (r.loss_pos 1).ne'
    rw [hu, hv]; simp [inflow, hJ]
  have hS : u 2 = v 2 := by
    apply mul_left_cancel₀ (r.loss_pos 2).ne'
    rw [hu, hv]; simp [inflow, hA]
  funext i
  fin_cases i
  · exact hJ
  · exact hA
  · exact hS

private theorem unique (y : State) (hi : ∀ i, y (H i 1) = 0 ∧ y (H i 2) = 0 ∧ y (H i 3) = 0)
    (hE : y (M 1) = 0) (hI : y (M 2) = 0) (he : r.field y = 0) : y = r.center := by
  have hsub (i : Fin 3) (j : Fin 5) :
      r.loss i * y (H i j) = r.inflow (if j = 0 then r.p else 0) (fun k => y (H k j)) i := by
    have hc : r.changes (total y)⁻¹ y i j = 0 := by
      fin_cases j <;> simp [changes, hI, (hi i).1, (hi i).2.1, (hi i).2.2]
    have h := congrFun he (H i j)
    change r.inflow _ _ i + r.changes _ y i j - r.loss i * y (H i j) = 0 at h
    rw [hc, add_zero] at h
    exact (sub_eq_zero.mp h).symm
  have hs := r.triangular (u := fun i => y (H i 0)) (fun i => hsub i 0) r.loss_level
  have hr := r.triangular (u := fun i => y (H i 4)) (v := fun _ => 0) (p := 0)
    (fun i => hsub i 4) (by intro i; fin_cases i <;> simp [inflow])
  have hm : y (M 0) = r.q / r.m := by
    have hv := r.vectors_field y
    rw [he] at hv
    simp [vectors, Fin.sum_univ_succ, hE, hI] at hv
    rw [eq_div_iff r.admissible.2.2.2.2.1.ne']
    linarith
  funext k
  rcases k with ⟨i, j⟩ | j
  · fin_cases j
    · exact congrFun hs i
    · exact (hi i).1
    · exact (hi i).2.1
    · exact (hi i).2.2
    · exact congrFun hr i
  · fin_cases j
    · exact hm
    · exact hE
    · exact hI

private theorem feasible (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (h₀ : r.region (x 0)) : ∀ t ≥ 0, r.region (x t) := by
  -- First control the denominator by the three age totals, then deduce all 18 signs.
  obtain ⟨hn, hp, hh, hv⟩ := h₀
  have ht := r.total_pos hx hn hp
  have hx' := r.orthant hx hn ht
  have hb := cap (k := r.μH) (r.total_deriv hx) hh fun t h => by
    rw [mul_sub, mul_div_cancel₀ _ r.μH_pos.ne']
    exact r.total_le _ (hx' t h)
  have hM : ∀ t ≥ 0, HasDerivWithinAt (fun s => vectors (x s))
      (vectors (r.field (x t))) (Ici 0) t := fun t h =>
    HasDerivWithinAt.fun_sum (A := fun j s => x s (M j))
      (fun j _ => hasDerivWithinAt_pi.mp (hx t h) (M j))
  have hm := cap (k := r.m) hM hv fun t _ => by
    rw [vectors_field, mul_sub, mul_div_cancel₀ _ r.admissible.2.2.2.2.1.ne']
  exact fun t h => ⟨hx' t h, ht t h, hb t h, hm t h⟩

private theorem susceptible (hx : ∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t)
    (h₀ : r.box (x 0)) : ∀ t ≥ 0, r.box (x t) := by
  have hf := r.feasible hx h₀.1
  obtain ⟨_, _, ha, hb, hm, _, hB, hM, _⟩ := r.admissible
  have step (i : Fin 3) (hin : ∀ t ≥ 0,
      r.inflow r.p (fun k => x t (H k 0)) i ≤ r.inflow r.p r.level i) :
      ∀ t ≥ 0, x t (H i 0) ≤ r.level i := by
    refine cap (k := r.loss i) (g := fun t => r.field (x t) (H i 0))
      (fun t h => hasDerivWithinAt_pi.mp (hx t h) (H i 0)) (h₀.2.1 i) ?_
    intro t h
    have hn := (hf t h).1
    have he : 0 ≤ r.β i * r.b * x t (M 2) * (total (x t))⁻¹ * x t (H i 0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (r.ages i).2.2.2.2.2.1 hB)
        (hn _)) (inv_nonneg.mpr (hf t h).2.1.le)) (hn _)
    rw [mul_sub, loss_level]
    change r.inflow r.p (fun k => x t (H k 0)) i +
      -(r.β i * r.b * x t (M 2) * (total (x t))⁻¹ * x t (H i 0)) - _ ≤ _
    exact sub_le_sub_right (le_trans (add_le_of_nonpos_right (neg_nonpos.mpr he)) (hin t h)) _
  have hJ := step 0 fun _ _ => le_rfl
  have hA := step 1 fun t h => mul_le_mul_of_nonneg_left (hJ t h) ha
  have hS := step 2 fun t h => mul_le_mul_of_nonneg_left (hA t h) hb
  have hv : ∀ t ≥ 0, x t (M 0) ≤ r.q / r.m := by
    refine cap (k := r.m) (g := fun t => r.field (x t) (M 0))
      (fun t h => hasDerivWithinAt_pi.mp (hx t h) (M 0)) h₀.2.2 ?_
    intro t h
    have hn := (hf t h).1
    have hi : 0 ≤ ∑ i, (x t (H i 2) + x t (H i 3)) :=
      sum_nonneg fun _ _ => add_nonneg (hn _) (hn _)
    rw [mul_sub, mul_div_cancel₀ _ hm.ne']
    change r.q - r.βM * r.b * (∑ i, (x t (H i 2) + x t (H i 3))) * (total (x t))⁻¹ *
      x t (M 0) - r.m * x t (M 0) ≤ _
    exact sub_le_sub_right (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hM hB) hi) (inv_nonneg.mpr (hf t h).2.1.le)) (hn _))) _
  intro t h
  refine ⟨hf t h, ?_, hv t h⟩
  intro i
  fin_cases i
  · exact hJ t h
  · exact hA t h
  · exact hS t h

/-- **Age-structured host–vector invariant region.** The disease-free state is feasible
and is the unique equilibrium with no exposed or infectious hosts or vectors. The human
total derivative on nonnegative states is bounded by recruitment minus the minimum death
rate times the total. On the nonnegative half-line, solutions starting in `region` stay
in `region`: all compartments remain nonnegative, the human total stays strictly positive,
and both population caps hold. Solutions starting in `box` stay in `box`, where `box`
requires membership in `region` and bounds the three human susceptible levels and the
vector susceptible level by their respective disease-free values.

Source: F. B. Agusto, S. Easley, K. Freeman, M. Thomas, *Mathematical model of three
age-structured transmission dynamics of chikungunya virus*, Computational and Mathematical
Methods in Medicine 2016 (2016) 4320514, Section 2 (system (10)), Section 3.1, Lemmas 1–2,
Lemma 4, <https://doi.org/10.1155/2016/4320514>, PMCID PMC4835678 (not read; unverified). -/
theorem invariant :
    (r.field r.center = 0 ∧ r.box r.center) ∧
    (∀ y : State, (∀ i, y (H i 1) = 0 ∧ y (H i 2) = 0 ∧ y (H i 3) = 0) →
      y (M 1) = 0 → y (M 2) = 0 → r.field y = 0 → y = r.center) ∧
    (∀ y, 0 ≤ y → total (r.field y) ≤ r.p - r.μH * total y) ∧
    ∀ x : ℝ → State, (∀ t ≥ 0, HasDerivWithinAt x (r.field (x t)) (Ici 0) t) →
      (r.region (x 0) → ∀ t ≥ 0, r.region (x t)) ∧
      (r.box (x 0) → ∀ t ≥ 0, r.box (x t)) :=
  ⟨⟨r.center_field, r.center_box⟩, r.unique, r.total_le,
    fun _ hx => ⟨r.feasible hx, r.susceptible hx⟩⟩

end Rates
end Region
