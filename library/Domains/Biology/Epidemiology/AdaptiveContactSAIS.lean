/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.ConcavePerronFrobenius
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Algebra.Order.Pi
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mean-field threshold of adaptive-contact SAIS as a nonlinear Perron–Frobenius eigenvalue

In the adaptive-contact susceptible–alert–infected–susceptible (AC-SAIS) model, `N` individuals,
indexed by a finite type `ι`, are each susceptible, alert or infected. Two matrices with
nonnegative entries describe the contacts: `wS i j > 0` when `j` can act on `i` while `i` is
susceptible, `wA i j > 0` when `j` can act on `i` while `i` is alert. A susceptible node is
infected at rate `β ∑ j, wS i j 1{j ∈ I}` and alerted at rate `κ ∑ j, wS i j 1{j ∈ I}`, an alert
node is infected at rate `β ∑ j, wA i j 1{j ∈ I}`, and an infected node recovers at rate `δ`.
The source's first-order mean-field approximation (Section 4.4, Eqs. (2) and (3)) for
`p i = P(i ∈ I)` and `q i = P(i ∈ A)` is

`ṗ i = -δ p i + β (1 - q i - p i) (wS p) i + β q i (wA p) i`,
`q̇ i = κ (1 - q i - p i) (wS p) i - β q i (wA p) i`,

with `τ = β / δ` the effective infection rate and `κ̄ = κ / β` the relative alerting rate.

## Main definitions

* `infectedRate`, `alertRate`: the right-hand sides of the mean-field equations.
* `IsState`: `p` and `q` are the probabilities of being infected and alert.
* `IsEquilibrium`: an equilibrium of the mean-field equations.
* `thresholdMap`: the map `F` with `F z i = (wA z) i (wS z) i / (κ̄ (wS z) i + (wA z) i)` for
  `κ̄ > 0`, and `F z = wS z` for `κ̄ = 0`.

## Main result

* `meanField_threshold`: for an M-connected two-layer network on at least two nodes, with
  `β, δ > 0` and `κ ≥ 0`, every equilibrium state is disease-free or positive, with a positive one
  satisfying the equilibrium relation; `F` is a homogeneous concave self-map of the nonnegative
  cone with a unique positive eigenvector `z` of unit Euclidean norm, whose eigenvalue `μ` is
  positive; exactly one `τ_c` makes `z' = τ_c (κ̄ + 1) F z'` solvable with `z' ≻ 0`, every
  equilibrium state is disease-free when `τ < τ_c` and a positive equilibrium state exists when
  `τ > τ_c`; the shifted
  normalized power iteration converges to `z`; at `κ̄ = 0`, `μ` is the Perron root of `wS`; and
  as `κ̄ → ∞`, `1 / ((κ̄ + 1) μ)` tends to the inverse of the Perron root of `wA`.
* `threshold_eq_inv_eigenvalue` (derived here, not stated in the source): `τ_c = 1 / ((κ̄ + 1) μ)`.
* `exists_pos_equilibrium_iff` (derived here, not stated in the source): a positive equilibrium
  state exists exactly when `τ > τ_c`, so none exists at `τ = τ_c`.

## References

* F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, *Contact adaption during epidemics: a
  multilayer network formulation approach*, IEEE Transactions on Network Science and
  Engineering 6 (2019), Sections 3.2 and 4.2–5.2: Definition 5, Eqs. (2)–(4) and (8)–(10),
  Lemmas 4 and 5, Theorems 4 and 6 and Corollary 1.
-/

@[expose] public section

open Matrix Filter Topology ConcavePerronFrobenius

namespace Domains.Biology.Epidemiology.AdaptiveContactSAIS

variable {ι : Type*} [Fintype ι]

/-- **Mean-field AC-SAIS model: rate of change of the infection probabilities.** For contact
matrices `wS`, `wA`, infection rate `β` and recovery rate `δ`, the right-hand side
`-δ p i + β (1 - q i - p i) (wS p) i + β q i (wA p) i` of the equation for `ṗ i` (the source's
Eq. (2)), where `p` and `q` are the probabilities of being infected and alert. -/
def infectedRate (wS wA : Matrix ι ι ℝ) (β δ : ℝ) (p q : ι → ℝ) : ι → ℝ :=
  fun i => -δ * p i + β * (1 - q i - p i) * (wS *ᵥ p) i + β * q i * (wA *ᵥ p) i

/-- **Mean-field AC-SAIS model: rate of change of the alert probabilities.** For contact
matrices `wS`, `wA`, infection rate `β` and alerting rate `κ`, the right-hand side
`κ (1 - q i - p i) (wS p) i - β q i (wA p) i` of the equation for `q̇ i` (the source's
Eq. (3)). -/
def alertRate (wS wA : Matrix ι ι ℝ) (β κ : ℝ) (p q : ι → ℝ) : ι → ℝ :=
  fun i => κ * (1 - q i - p i) * (wS *ᵥ p) i - β * q i * (wA *ᵥ p) i

/-- **States of the mean-field AC-SAIS model.** `p` and `q` are the probabilities of being
infected and alert: `p i ≥ 0`, `q i ≥ 0` and `p i + q i ≤ 1` for every node `i`. -/
def IsState (p q : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ p i + q i ≤ 1

/-- **Equilibria of the mean-field AC-SAIS model.** `(p, q)` is an equilibrium of the mean-field
AC-SAIS equations: both right-hand sides vanish at every node. -/
def IsEquilibrium (wS wA : Matrix ι ι ℝ) (β δ κ : ℝ) (p q : ι → ℝ) : Prop :=
  infectedRate wS wA β δ p q = 0 ∧ alertRate wS wA β κ p q = 0

/-- **The threshold map of the AC-SAIS model.** For `κ̄ ≠ 0`,
`F z i = (wA z) i (wS z) i / (κ̄ (wS z) i + (wA z) i)` (the source's Eq. (9)), which is `0` when
the denominator vanishes, and for `κ̄ = 0`, `F z = wS z`. -/
noncomputable def thresholdMap (wS wA : Matrix ι ι ℝ) (κbar : ℝ) (z : ι → ℝ) : ι → ℝ :=
  if κbar = 0 then wS *ᵥ z
  else fun i => (wA *ᵥ z) i * (wS *ᵥ z) i / (κbar * (wS *ᵥ z) i + (wA *ᵥ z) i)

-- Products with matrices with nonnegative entries.
private theorem mulVec_nonneg' {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) {z : ι → ℝ} (hz : 0 ≤ z)
    (i : ι) : 0 ≤ (W *ᵥ z) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (hz j)

private theorem mulVec_pos_of {W : Matrix ι ι ℝ} (hW : ∀ i j, 0 ≤ W i j) {z : ι → ℝ} (hz : 0 ≤ z)
    {i j : ι} (hij : 0 < W i j) (hj : 0 < z j) : 0 < (W *ᵥ z) i :=
  lt_of_lt_of_le (mul_pos hij hj)
    (Finset.single_le_sum (f := fun k => W i k * z k) (fun k _ => mul_nonneg (hW i k) (hz k))
      (Finset.mem_univ j))

-- The map `F` is `wS z` at `κ̄ = 0` and the quotient formula wherever `(wA z) i > 0`.
theorem thresholdMap_zero (wS wA : Matrix ι ι ℝ) : thresholdMap wS wA 0 = fun z => wS *ᵥ z := by
  funext z; simp [thresholdMap]

theorem thresholdMap_apply_of_pos (wS wA : Matrix ι ι ℝ) {κbar : ℝ} {z : ι → ℝ} {i : ι}
    (hA : 0 < (wA *ᵥ z) i) :
    thresholdMap wS wA κbar z i =
      (wA *ᵥ z) i * (wS *ᵥ z) i / (κbar * (wS *ᵥ z) i + (wA *ᵥ z) i) := by
  unfold thresholdMap
  split_ifs with h
  · subst h
    rw [zero_mul, zero_add, mul_div_assoc, mul_div_cancel₀ _ hA.ne']
  · rfl

-- Scalar facts behind the concavity of `F`: with `D = κ s + a > 0`, `a s / D` is the minimum over
-- `t` of `(t² a + (1 - t)² κ s) / κ`.
private theorem quot_le_quad {a s κ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hκ : 0 < κ) (t : ℝ) :
    a * s / (κ * s + a) ≤ (t ^ 2 * a + (1 - t) ^ 2 * (κ * s)) / κ := by
  rcases (add_nonneg (mul_nonneg hκ.le hs) ha).lt_or_eq with hD | hD
  · rw [div_le_div_iff₀ hD hκ]
    have key : (t ^ 2 * a + (1 - t) ^ 2 * (κ * s)) * (κ * s + a) - a * s * κ =
        (t * (a + κ * s) - κ * s) ^ 2 := by ring
    nlinarith [sq_nonneg (t * (a + κ * s) - κ * s)]
  · rw [← hD, div_zero]
    positivity

private theorem exists_quot_eq_quad {a s κ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hκ : 0 < κ) :
    ∃ t : ℝ, a * s / (κ * s + a) = (t ^ 2 * a + (1 - t) ^ 2 * (κ * s)) / κ := by
  rcases (add_nonneg (mul_nonneg hκ.le hs) ha).lt_or_eq with hD | hD
  · refine ⟨κ * s / (κ * s + a), ?_⟩
    have h1 : 1 - κ * s / (κ * s + a) = a / (κ * s + a) := by
      field_simp
      ring
    rw [h1, div_pow, div_pow]
    field_simp
  · have ha0 : a = 0 := by nlinarith [mul_nonneg hκ.le hs]
    have hs0 : κ * s = 0 := by linarith
    refine ⟨0, ?_⟩
    rw [ha0, hs0]
    simp

-- For matrices with nonnegative entries and `κ̄ ≥ 0`, `F` is a homogeneous concave self-map of the
-- nonnegative cone.
theorem isConcaveHomogeneous_thresholdMap {wS wA : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ wS i j)
    (hA : ∀ i j, 0 ≤ wA i j) {κbar : ℝ} (hκ : 0 ≤ κbar) :
    IsConcaveHomogeneous (thresholdMap wS wA κbar) := by
  rcases hκ.lt_or_eq with hκ | hκ
  · have hne : κbar ≠ 0 := hκ.ne'
    refine ⟨fun z hz i => ?_, fun z hz c hc => ?_,
      ⟨convex_Ici 0, fun z hz z' hz' a b ha hb hab => ?_⟩⟩
    · simp only [thresholdMap, hne, ↓reduceIte, Pi.zero_apply]
      have h1 := mulVec_nonneg' hA hz i
      have h2 := mulVec_nonneg' hS hz i
      positivity
    · funext i
      simp only [thresholdMap, hne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mulVec_smul]
      set u := (wA *ᵥ z) i
      set v := (wS *ᵥ z) i
      rcases hc.lt_or_eq with hc | hc
      · have hD : κbar * (c * v) + c * u = c * (κbar * v + u) := by ring
        rw [hD]
        rcases (add_nonneg (mul_nonneg hκ.le (mulVec_nonneg' hS hz i))
          (mulVec_nonneg' hA hz i)).lt_or_eq with hpos | hzero
        · field_simp
        · rw [← hzero]; simp
      · subst hc; simp
    · intro i
      have hz0 : 0 ≤ z := hz
      have hz'0 : 0 ≤ z' := hz'
      simp only [thresholdMap, hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec_add, mulVec_smul]
      obtain ⟨t, ht⟩ := exists_quot_eq_quad
        (add_nonneg (mul_nonneg ha (mulVec_nonneg' hA hz0 i))
          (mul_nonneg hb (mulVec_nonneg' hA hz'0 i)))
        (add_nonneg (mul_nonneg ha (mulVec_nonneg' hS hz0 i))
          (mul_nonneg hb (mulVec_nonneg' hS hz'0 i))) hκ
      rw [ht]
      have h1 := quot_le_quad (mulVec_nonneg' hA hz0 i) (mulVec_nonneg' hS hz0 i) hκ t
      have h2 := quot_le_quad (mulVec_nonneg' hA hz'0 i) (mulVec_nonneg' hS hz'0 i) hκ t
      have e : ((t ^ 2 * (a * (wA *ᵥ z) i + b * (wA *ᵥ z') i) +
          (1 - t) ^ 2 * (κbar * (a * (wS *ᵥ z) i + b * (wS *ᵥ z') i))) / κbar) =
          a * ((t ^ 2 * (wA *ᵥ z) i + (1 - t) ^ 2 * (κbar * (wS *ᵥ z) i)) / κbar) +
          b * ((t ^ 2 * (wA *ᵥ z') i + (1 - t) ^ 2 * (κbar * (wS *ᵥ z') i)) / κbar) := by
        field_simp
        ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · subst hκ
    rw [thresholdMap_zero]
    refine ⟨fun z hz i => mulVec_nonneg' hS hz i, fun z _ c _ => mulVec_smul wS c z,
      ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩⟩
    simp only [mulVec_add, mulVec_smul]

-- Continuity of `z ↦ (W z) i`.
private theorem continuous_mulVec_apply (W : Matrix ι ι ℝ) (i : ι) :
    Continuous fun z : ι → ℝ => (W *ᵥ z) i :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

-- For matrices with nonnegative entries and `κ̄ ≥ 0`, `F` is continuous on the nonnegative cone.
theorem continuousOn_thresholdMap {wS wA : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ wS i j)
    (hA : ∀ i j, 0 ≤ wA i j) {κbar : ℝ} (hκ : 0 ≤ κbar) :
    ContinuousOn (thresholdMap wS wA κbar) (Set.Ici 0) := by
  rcases hκ.lt_or_eq with hκ | hκ
  · have hne : κbar ≠ 0 := hκ.ne'
    have hF : thresholdMap wS wA κbar = fun z i =>
        (wA *ᵥ z) i * (wS *ᵥ z) i / (κbar * (wS *ᵥ z) i + (wA *ᵥ z) i) := by
      funext z; simp [thresholdMap, hne]
    rw [hF]
    refine continuousOn_pi.2 fun i => fun z hz => ?_
    have hz0 : 0 ≤ z := hz
    have hu := continuous_mulVec_apply wA i
    have hv := continuous_mulVec_apply wS i
    rcases (add_nonneg (mul_nonneg hκ.le (mulVec_nonneg' hS hz0 i))
      (mulVec_nonneg' hA hz0 i)).lt_or_eq with hpos | hzero
    · exact ((hu.mul hv).continuousAt.div ((continuous_const.mul hv).add hu).continuousAt
        hpos.ne').continuousWithinAt
    · -- here `(wA z) i = (wS z) i = 0`; squeeze between `0` and `(wS z) i`
      have hv0 : (wS *ᵥ z) i = 0 := by
        nlinarith [mulVec_nonneg' hS hz0 i, mulVec_nonneg' hA hz0 i]
      have hval : (wA *ᵥ z) i * (wS *ᵥ z) i / (κbar * (wS *ᵥ z) i + (wA *ᵥ z) i) = 0 := by
        rw [← hzero, div_zero]
      rw [ContinuousWithinAt, hval]
      have hup : Tendsto (fun y : ι → ℝ => (wS *ᵥ y) i) (𝓝[Set.Ici 0] z) (𝓝 0) := by
        rw [← hv0]; exact hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h1 := mulVec_nonneg' hA (show 0 ≤ y from hy) i
        have h2 := mulVec_nonneg' hS (show 0 ≤ y from hy) i
        positivity
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h1 := mulVec_nonneg' hA (show 0 ≤ y from hy) i
        have h2 := mulVec_nonneg' hS (show 0 ≤ y from hy) i
        rcases (add_nonneg (mul_nonneg hκ.le h2) h1).lt_or_eq with hD | hD
        · rw [div_le_iff₀ hD]
          nlinarith [mul_nonneg (mul_nonneg hκ.le h2) h2]
        · rw [← hD, div_zero]; exact h2
  · subst hκ
    rw [thresholdMap_zero]
    exact (continuous_pi fun i => continuous_mulVec_apply wS i).continuousOn

-- M-connectivity gives condition C2 for `F` (the source's Lemma 5, one direction).
theorem satisfiesC2_thresholdMap [DecidableEq ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {κbar : ℝ}
    (hκ : 0 ≤ κbar) : SatisfiesC2 (thresholdMap wS wA κbar) := by
  intro J hJ hJu
  have hJset : (J : Set ι).Nonempty := hJ
  have hJset' : (J : Set ι) ≠ Set.univ := fun h => hJu (Finset.coe_eq_univ.1 h)
  obtain ⟨i, hi, j₁, hj₁, j₂, hj₂, h₁, h₂⟩ := hM.exists_both (J : Set ι) hJset hJset'
  refine ⟨i, hi, ?_⟩
  have hind : 0 ≤ indicatorVec J := fun j => by unfold indicatorVec; split_ifs <;> norm_num
  have hS' : 0 < (wS *ᵥ indicatorVec J) i :=
    mulVec_pos_of hS hind h₁ (by simp [indicatorVec, Finset.mem_coe.1 hj₁])
  have hA' : 0 < (wA *ᵥ indicatorVec J) i :=
    mulVec_pos_of hA hind h₂ (by simp [indicatorVec, Finset.mem_coe.1 hj₂])
  rw [thresholdMap_apply_of_pos wS wA hA']
  positivity

omit [Fintype ι] in
-- Under M-connectivity, on at least two nodes, every node is acted on in both layers.
private theorem exists_pos_both [Nontrivial ι] {wS wA : Matrix ι ι ℝ} (hM : IsMConnected wS wA)
    (i : ι) : ∃ j₁ j₂, 0 < wS i j₁ ∧ 0 < wA i j₂ := by
  obtain ⟨k, hk⟩ := exists_ne i
  have hJ : ({i}ᶜ : Set ι).Nonempty := ⟨k, hk⟩
  have hJ' : ({i}ᶜ : Set ι) ≠ Set.univ := fun h => by
    have : i ∈ ({i}ᶜ : Set ι) := h ▸ Set.mem_univ i
    exact this rfl
  obtain ⟨i', hi', j₁, -, j₂, -, h₁, h₂⟩ := hM.exists_both _ hJ hJ'
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hi'
  subst hi'
  exact ⟨j₁, j₂, h₁, h₂⟩

private theorem mulVec_pos_both [Nontrivial ι] {wS wA : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ wS i j)
    (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (i : ι) : 0 < (wS *ᵥ p) i ∧ 0 < (wA *ᵥ p) i := by
  obtain ⟨j₁, j₂, h₁, h₂⟩ := exists_pos_both hM i
  have hp0 : 0 ≤ p := fun j => (hp j).le
  exact ⟨mulVec_pos_of hS hp0 h₁ (hp j₁), mulVec_pos_of hA hp0 h₂ (hp j₂)⟩

-- Item 1: every equilibrium is disease-free or positive.
theorem eq_zero_or_pos {wS wA : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ wS i j)
    (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ} (hβ : 0 < β)
    {p q : ι → ℝ} (hpq : IsState p q) (heq : IsEquilibrium wS wA β δ κ p q) :
    p = 0 ∨ ∀ i, 0 < p i := by
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  by_contra hall
  simp only [not_forall, not_lt] at hall
  have hp : 0 ≤ p := fun i => (hpq i).1
  set J : Set ι := {i | 0 < p i} with hJ
  have hJne : J.Nonempty := by
    by_contra h
    apply hp0
    funext i
    have : i ∉ J := fun hi => h ⟨i, hi⟩
    simp only [hJ, Set.mem_ofPred_eq, not_lt] at this
    exact le_antisymm this (hp i)
  have hJu : J ≠ Set.univ := by
    obtain ⟨i, hi⟩ := hall
    intro h
    have : i ∈ J := h ▸ Set.mem_univ i
    simp only [hJ, Set.mem_ofPred_eq] at this
    linarith
  obtain ⟨i, hi, j₁, hj₁, j₂, hj₂, h₁, h₂⟩ := hM.exists_both J hJne hJu
  have hpi : p i = 0 := by
    simp only [hJ, Set.mem_ofPred_eq, not_lt] at hi
    exact le_antisymm hi (hp i)
  have hSi : 0 < (wS *ᵥ p) i := mulVec_pos_of hS hp h₁ hj₁
  have hAi : 0 < (wA *ᵥ p) i := mulVec_pos_of hA hp h₂ hj₂
  have hi_eq := congr_fun heq.1 i
  simp only [infectedRate, hpi, Pi.zero_apply, mul_zero, zero_add, sub_zero] at hi_eq
  obtain ⟨-, hq0, hq1⟩ := hpq i
  rw [hpi, zero_add] at hq1
  have : 0 < β * (1 - q i) * (wS *ᵥ p) i + β * q i * (wA *ᵥ p) i := by
    rcases hq1.lt_or_eq with hq1 | hq1
    · have := mul_pos (mul_pos hβ (by linarith : (0 : ℝ) < 1 - q i)) hSi
      have := mul_nonneg (mul_nonneg hβ.le hq0) hAi.le
      linarith
    · rw [hq1]
      simp only [sub_self, mul_zero, zero_mul, mul_one, zero_add]
      exact mul_pos hβ hAi
  linarith

-- At an equilibrium, `p i < 1`.
theorem lt_one_of_isEquilibrium {wS wA : Matrix ι ι ℝ} {β δ κ : ℝ} (hδ : 0 < δ)
    {p q : ι → ℝ} (hpq : IsState p q) (heq : IsEquilibrium wS wA β δ κ p q) (i : ι) :
    p i < 1 := by
  obtain ⟨-, hq0, hq1⟩ := hpq i
  by_contra h
  have hp1 : p i = 1 := by linarith
  have hq : q i = 0 := by linarith
  have h1 := congr_fun heq.1 i
  have h2 := congr_fun heq.2 i
  simp only [infectedRate, alertRate, hp1, hq, Pi.zero_apply] at h1 h2
  linarith

-- Item 1: the equilibrium relation at a positive equilibrium.
theorem odds_eq [Nontrivial ι] {wS wA : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ wS i j)
    (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hκ : 0 ≤ κ) {p q : ι → ℝ} (hpq : IsState p q) (heq : IsEquilibrium wS wA β δ κ p q)
    (hp : ∀ i, 0 < p i) (i : ι) :
    p i / (1 - p i) = β / δ * ((κ / β + 1) * (wA *ᵥ p) i * (wS *ᵥ p) i /
      (κ / β * (wS *ᵥ p) i + (wA *ᵥ p) i)) := by
  obtain ⟨hSi, hAi⟩ := mulVec_pos_both hS hA hM hp i
  have hp1 : 0 < 1 - p i := by linarith [lt_one_of_isEquilibrium hδ hpq heq i]
  have hD : 0 < κ / β * (wS *ᵥ p) i + (wA *ᵥ p) i := by
    have : 0 ≤ κ / β := div_nonneg hκ hβ.le
    positivity
  have h1 := congr_fun heq.1 i
  have h2 := congr_fun heq.2 i
  simp only [infectedRate, alertRate, Pi.zero_apply] at h1 h2
  rw [div_eq_iff hp1.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (by positivity)]
  field_simp
  linear_combination (-(κ * (wS *ᵥ p) i + β * (wA *ᵥ p) i)) * h1 +
    ((wS *ᵥ p) i - (wA *ᵥ p) i) * β * h2

-- Item 3, necessity: a positive equilibrium forces `τ (κ̄ + 1) μ > 1`.
theorem one_lt_of_pos_equilibrium [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 ≤ κ) {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i)
    (hFz : thresholdMap wS wA (κ / β) z = μ • z) {p q : ι → ℝ} (hpq : IsState p q)
    (heq : IsEquilibrium wS wA β δ κ p q) (hp : ∀ i, 0 < p i) :
    1 < β / δ * (κ / β + 1) * μ := by
  have hF := isConcaveHomogeneous_thresholdMap hS hA (div_nonneg hκ hβ.le)
  set T := β / δ * (κ / β + 1) with hTdef
  have hT : 0 < T := by
    have : 0 ≤ κ / β := div_nonneg hκ hβ.le
    positivity
  have hlt : ∀ i, 0 < p i → T⁻¹ * p i < thresholdMap wS wA (κ / β) p i := by
    intro i _
    have hodds := odds_eq hS hA hM hβ hδ hκ hpq heq hp i
    obtain ⟨-, hAi⟩ := mulVec_pos_both hS hA hM hp i
    have hFi := thresholdMap_apply_of_pos wS wA (κbar := κ / β) hAi
    have hp1 := lt_one_of_isEquilibrium hδ hpq heq i
    have hodds' : p i / (1 - p i) = T * thresholdMap wS wA (κ / β) p i := by
      rw [hodds, hFi, hTdef]; ring
    have h1 : p i < p i / (1 - p i) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [hp i]
    rw [hodds'] at h1
    calc T⁻¹ * p i < T⁻¹ * (T * thresholdMap wS wA (κ / β) p i) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.2 hT)
      _ = thresholdMap wS wA (κ / β) p i := by field_simp
  have hp0 : p ≠ 0 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    intro h
    have := hp i
    rw [h] at this
    exact lt_irrefl _ this
  have hμ := hF.lt_eigenvalue hz hFz (fun i => (hp i).le) hp0 hlt
  calc (1 : ℝ) = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
    _ < T * μ := mul_lt_mul_of_pos_left hμ hT

-- Item 3, sufficiency: if `τ (κ̄ + 1) μ > 1`, a positive equilibrium exists (a fixed point of
-- `p ↦ T F p / (1 + T F p)` between `ε z` and `1`, by the Knaster–Tarski theorem).
theorem exists_pos_equilibrium [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 ≤ κ) {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i)
    (hz1 : ∀ i, z i ≤ 1) (hFz : thresholdMap wS wA (κ / β) z = μ • z) (hμ : 0 < μ)
    (h1 : 1 < β / δ * (κ / β + 1) * μ) :
    ∃ p q, IsState p q ∧ IsEquilibrium wS wA β δ κ p q ∧ ∀ i, 0 < p i := by
  set κbar := κ / β with hκbar
  have hκbar0 : 0 ≤ κbar := div_nonneg hκ hβ.le
  have hF := isConcaveHomogeneous_thresholdMap hS hA hκbar0
  set F := thresholdMap wS wA κbar with hFdef
  set T := β / δ * (κbar + 1) with hTdef
  have hT : 0 < T := mul_pos (div_pos hβ hδ) (by linarith)
  set Φ : (ι → ℝ) → ι → ℝ := fun p i => T * F p i / (1 + T * F p i) with hΦdef
  have hg_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → T * u / (1 + T * u) ≤ T * v / (1 + T * v) := by
    intro u v hu huv
    have hv : 0 ≤ v := hu.trans huv
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left huv hT.le]
  have hΦmono : ∀ p p' : ι → ℝ, 0 ≤ p → p ≤ p' → Φ p ≤ Φ p' := fun p p' hp hpp' i =>
    hg_mono _ _ (hF.nonneg p hp i) (hF.mono hp hpp' i)
  have hΦ1 : ∀ p : ι → ℝ, 0 ≤ p → Φ p ≤ 1 := fun p hp i => by
    have := mul_nonneg hT.le (hF.nonneg p hp i)
    simp only [hΦdef, Pi.one_apply]
    rw [div_le_one (by linarith)]
    linarith
  have hTμ : 0 < T * μ := mul_pos hT hμ
  set ε := (T * μ - 1) / (T * μ) with hεdef
  have hε0 : 0 < ε := div_pos (by linarith) hTμ
  have hTμε : T * μ * ε = T * μ - 1 := by rw [hεdef]; field_simp
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one hTμ]; linarith
  have hz0 : 0 ≤ z := fun i => (hz i).le
  set lo : ι → ℝ := ε • z with hlo
  have hlo0 : 0 ≤ lo := smul_nonneg hε0.le hz0
  have hlo1 : lo ≤ 1 := fun i => by
    simp only [hlo, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    nlinarith [hz1 i, hz i]
  have hΦlo : lo ≤ Φ lo := fun i => by
    have hFlo : F lo i = ε * μ * z i := by
      rw [hlo, hF.homogeneous z hz0 ε hε0.le, hFz, smul_smul]; rfl
    change lo i ≤ T * F lo i / (1 + T * F lo i)
    rw [hFlo]
    simp only [hlo, Pi.smul_apply, smul_eq_mul]
    rw [le_div_iff₀ (by have := mul_pos (mul_pos hT (mul_pos hε0 hμ)) (hz i); nlinarith)]
    have hzi := hz i
    have hz1i := hz1 i
    have key : ε * z i * (1 + T * (ε * μ * z i)) - T * (ε * μ * z i) =
        ε * z i * ((T * μ * ε) * z i - (T * μ - 1)) := by ring
    rw [hTμε] at key
    nlinarith [mul_pos hε0 hzi, mul_nonneg (mul_pos hε0 hzi).le
      (mul_nonneg (by linarith : (0 : ℝ) ≤ T * μ - 1) (by linarith : (0 : ℝ) ≤ 1 - z i))]
  have : Fact (lo ≤ (1 : ι → ℝ)) := ⟨hlo1⟩
  let f : Set.Icc lo 1 →o Set.Icc lo 1 :=
    { toFun := fun r => ⟨Φ r, le_trans hΦlo (hΦmono lo r hlo0 r.2.1), hΦ1 r (le_trans hlo0 r.2.1)⟩
      monotone' := fun r r' h => hΦmono r r' (le_trans hlo0 r.2.1) h }
  set P := OrderHom.lfp f with hP
  have hfix : Φ P.1 = P.1 := congrArg Subtype.val (OrderHom.map_lfp f)
  set p : ι → ℝ := P.1 with hpdef
  have hp_pos : ∀ i, 0 < p i := fun i => by
    have := P.2.1 i
    simp only [hlo, Pi.smul_apply, smul_eq_mul] at this
    exact lt_of_lt_of_le (mul_pos hε0 (hz i)) this
  have hp0 : 0 ≤ p := fun i => (hp_pos i).le
  have hSA := mulVec_pos_both hS hA hM hp_pos
  set q : ι → ℝ := fun i => κbar * (wS *ᵥ p) i * (1 - p i) / (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i)
    with hqdef
  -- the fixed-point equation at each node
  have hfixi : ∀ i, p i * (1 + T * F p i) = T * F p i := fun i => by
    have h := congr_fun hfix i
    simp only [hΦdef] at h
    have hpos : 0 < 1 + T * F p i := by
      have := mul_nonneg hT.le (hF.nonneg p hp0 i); linarith
    rw [← h, div_mul_cancel₀ _ hpos.ne']
  have hp_lt : ∀ i, p i < 1 := fun i => by
    have h := hfixi i
    have hTF := mul_nonneg hT.le (hF.nonneg p hp0 i)
    by_contra hge
    rw [not_lt] at hge
    nlinarith [mul_le_mul_of_nonneg_right hge hTF]
  refine ⟨p, q, fun i => ?_, ⟨?_, ?_⟩, hp_pos⟩
  · obtain ⟨hSi, hAi⟩ := hSA i
    have hD : 0 < κbar * (wS *ᵥ p) i + (wA *ᵥ p) i := by positivity
    have hp1 := hp_lt i
    refine ⟨hp0 i, ?_, ?_⟩
    · simp only [hqdef]
      have : 0 ≤ 1 - p i := by linarith
      positivity
    · simp only [hqdef]
      rw [← le_sub_iff_add_le', div_le_iff₀ hD]
      nlinarith [mul_nonneg hκbar0 hSi.le, hAi]
  · funext i
    obtain ⟨hSi, hAi⟩ := hSA i
    have hD : 0 < κbar * (wS *ᵥ p) i + (wA *ᵥ p) i := by positivity
    have hFi : F p i = (wA *ᵥ p) i * (wS *ᵥ p) i / (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i) :=
      thresholdMap_apply_of_pos wS wA hAi
    have hfx := hfixi i
    have hTδ : T * δ = β * (κbar + 1) := by rw [hTdef]; field_simp
    have hFD : F p i * (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i) = (wA *ᵥ p) i * (wS *ᵥ p) i := by
      rw [hFi, div_mul_cancel₀ _ hD.ne']
    have hp' : δ * p i * (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i) =
        β * (κbar + 1) * (1 - p i) * (wA *ᵥ p) i * (wS *ᵥ p) i := by
      linear_combination (δ * (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i)) * hfx +
        (1 - p i) * (δ * T) * hFD + (1 - p i) * ((wA *ᵥ p) i * (wS *ᵥ p) i) * hTδ
    have e : -δ * p i + β * (1 - q i - p i) * (wS *ᵥ p) i + β * q i * (wA *ᵥ p) i =
        (β * (κbar + 1) * (1 - p i) * (wA *ᵥ p) i * (wS *ᵥ p) i -
          δ * p i * (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i)) /
          (κbar * (wS *ᵥ p) i + (wA *ᵥ p) i) := by
      simp only [hqdef]
      field_simp
      ring
    simp only [infectedRate, Pi.zero_apply]
    rw [e, hp', sub_self, zero_div]
  · funext i
    obtain ⟨hSi, hAi⟩ := hSA i
    have hD : 0 < κbar * (wS *ᵥ p) i + (wA *ᵥ p) i := by positivity
    have hκ' : κ = κbar * β := by rw [hκbar]; field_simp
    simp only [alertRate, hqdef, Pi.zero_apply]
    rw [hκ']
    field_simp
    ring

-- At `κ̄ = 0`, the eigenvalue of a positive eigenvector of `F = wS z` dominates every complex
-- eigenvalue of `wS`: it is the Perron root of `wS`.
theorem norm_le_of_kappa_zero [DecidableEq ι] [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {z : ι → ℝ}
    {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : thresholdMap wS wA 0 z = μ • z) (ν : ℂ)
    (hν : Matrix.det (ν • (1 : Matrix ι ι ℂ) - wS.map Complex.ofReal) = 0) : ‖ν‖ ≤ μ := by
  obtain ⟨r, v, -, hv, hSv, hdom⟩ := (hM.isIrreducible_left hS).perron_frobenius
  have hF := isConcaveHomogeneous_thresholdMap hS hA le_rfl
  have hC2 := satisfiesC2_thresholdMap hS hA hM le_rfl
  have hFv : thresholdMap wS wA 0 v = r • v := by rw [thresholdMap_zero]; exact hSv
  obtain ⟨hrμ, -⟩ := hF.eq_smul_of_eigenvector hC2 hv hz hFv hFz
  rw [← hrμ]
  exact hdom ν hν

-- As `κ̄ → ∞`, the threshold `1 / ((κ̄ + 1) μ)` tends to `1 / r`, for the Perron root `r` of `wA`,
-- by the Collatz–Wielandt bounds at the Perron vector of `wA`.
theorem tendsto_threshold_of_kappa_large [DecidableEq ι] [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) :
    ∃ r : ℝ, 0 < r ∧ (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ wA *ᵥ v = r • v) ∧
      (∀ ν : ℂ, Matrix.det (ν • (1 : Matrix ι ι ℂ) - wA.map Complex.ofReal) = 0 → ‖ν‖ ≤ r) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ κbar : ℝ, K ≤ κbar → ∀ (z : ι → ℝ) (μ : ℝ),
        (∀ i, 0 < z i) → thresholdMap wS wA κbar z = μ • z →
          |1 / ((κbar + 1) * μ) - 1 / r| < ε := by
  obtain ⟨r, v, hr, hv, hAv, hdom⟩ := (hM.isIrreducible_right hA).perron_frobenius
  refine ⟨r, hr, ⟨v, hv, hAv⟩, hdom, fun ε hε => ?_⟩
  have hSv : ∀ i, 0 < (wS *ᵥ v) i := fun i => (mulVec_pos_both hS hA hM hv i).1
  have hAvi : ∀ i, (wA *ᵥ v) i = r * v i := fun i => by rw [hAv]; rfl
  set c : ι → ℝ := fun i => r * v i / (wS *ᵥ v) i with hc
  obtain ⟨i₁, -, hmin⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  obtain ⟨i₂, -, hmax⟩ := Finset.univ.exists_max_image c Finset.univ_nonempty
  set C := |c i₁ - 1| + |c i₂ - 1| with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨max 1 (C / (r * ε)), fun κbar hK z μ hz hFz => ?_⟩
  have hκ1 : 1 ≤ κbar := le_trans (le_max_left _ _) hK
  have hκ0 : 0 < κbar := by linarith
  have hKC : C / (r * ε) ≤ κbar := le_trans (le_max_right _ _) hK
  have hF := isConcaveHomogeneous_thresholdMap hS hA hκ0.le
  have hFv : ∀ i, thresholdMap wS wA κbar v i =
      r * v i * (wS *ᵥ v) i / (κbar * (wS *ᵥ v) i + r * v i) := fun i => by
    rw [thresholdMap_apply_of_pos wS wA (by rw [hAvi i]; exact mul_pos hr (hv i)), hAvi i]
  have hcpos : ∀ i, 0 < c i := fun i => div_pos (mul_pos hr (hv i)) (hSv i)
  have hcS : ∀ i, c i * (wS *ᵥ v) i = r * v i := fun i => by
    rw [hc]; exact div_mul_cancel₀ _ (hSv i).ne'
  -- Collatz–Wielandt bounds
  have hlo : (r / (κbar + c i₂)) • v ≤ thresholdMap wS wA κbar v := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hFv i, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [hcpos i₂])
      (by nlinarith [hSv i, hv i])]
    have := hmax i (Finset.mem_univ i)
    have h1 : r * v i ≤ c i₂ * (wS *ᵥ v) i := by
      rw [← hcS i]; exact mul_le_mul_of_nonneg_right this (hSv i).le
    nlinarith [mul_pos hr (hv i), hSv i]
  have hhi : thresholdMap wS wA κbar v ≤ (r / (κbar + c i₁)) • v := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hFv i, div_mul_eq_mul_div, div_le_div_iff₀ (by nlinarith [hSv i, hv i])
      (by linarith [hcpos i₁])]
    have := hmin i (Finset.mem_univ i)
    have h1 : c i₁ * (wS *ᵥ v) i ≤ r * v i := by
      rw [← hcS i]; exact mul_le_mul_of_nonneg_right this (hSv i).le
    nlinarith [mul_pos hr (hv i), hSv i]
  have hμlo := hF.le_eigenvalue_of_smul_le hz hFz hv hlo
  have hμhi := hF.eigenvalue_le_of_le_smul hz hFz hv hhi
  have hlo0 : 0 < r / (κbar + c i₂) := div_pos hr (by linarith [hcpos i₂])
  have hμ : 0 < μ := lt_of_lt_of_le hlo0 hμlo
  -- bounds on `1 / μ`
  have h1 : (κbar + c i₁) / r ≤ 1 / μ := by
    rw [div_le_div_iff₀ hr hμ]
    rw [le_div_iff₀ (by linarith [hcpos i₁])] at hμhi
    linarith
  have h2 : 1 / μ ≤ (κbar + c i₂) / r := by
    rw [div_le_div_iff₀ hμ hr]
    rw [div_le_iff₀ (by linarith [hcpos i₂])] at hμlo
    linarith
  have hκ1' : 0 < κbar + 1 := by linarith
  have e : 1 / ((κbar + 1) * μ) - 1 / r = (1 / μ - (κbar + 1) / r) / (κbar + 1) := by
    field_simp
  rw [e, abs_div, abs_of_pos hκ1', div_lt_iff₀ hκ1']
  have hb : |1 / μ - (κbar + 1) / r| ≤ C / r := by
    rw [abs_le]
    constructor
    · have : (κbar + c i₁) / r - (κbar + 1) / r = (c i₁ - 1) / r := by ring
      have h3 : -(C / r) ≤ (c i₁ - 1) / r := by
        rw [neg_le, ← neg_div, div_le_div_iff_of_pos_right hr]
        have := neg_abs_le (c i₁ - 1)
        have := abs_nonneg (c i₂ - 1)
        linarith
      linarith
    · have : (κbar + c i₂) / r - (κbar + 1) / r = (c i₂ - 1) / r := by ring
      have h3 : (c i₂ - 1) / r ≤ C / r := by
        rw [div_le_div_iff_of_pos_right hr]
        have := le_abs_self (c i₂ - 1)
        have := abs_nonneg (c i₁ - 1)
        linarith
      linarith
  have hCε : C / r < ε * (κbar + 1) := by
    rw [div_le_iff₀ (mul_pos hr hε)] at hKC
    rw [div_lt_iff₀ hr]
    nlinarith
  linarith

-- A positive equilibrium state exists exactly when `τ (κ̄ + 1) μ > 1`, for a positive eigenvector.
private theorem exists_pos_equilibrium_iff_of_eigen [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 ≤ κ) {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i)
    (hz1 : ∑ i, z i ^ 2 = 1) (hFz : thresholdMap wS wA (κ / β) z = μ • z) :
    (∃ p q, IsState p q ∧ IsEquilibrium wS wA β δ κ p q ∧ ∀ i, 0 < p i) ↔
      1 / ((κ / β + 1) * μ) < β / δ := by
  classical
  have hκbar : 0 ≤ κ / β := div_nonneg hκ hβ.le
  have hF := isConcaveHomogeneous_thresholdMap hS hA hκbar
  have hC2 := satisfiesC2_thresholdMap hS hA hM hκbar
  have hμ : 0 < μ := hF.eigenvalue_pos hC2 hz hFz
  constructor
  · rintro ⟨p, q, hpq, heq, hp⟩
    have h := one_lt_of_pos_equilibrium hS hA hM hβ hδ hκ hz hFz hpq heq hp
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · intro h
    have hz1' : ∀ i, z i ≤ 1 := fun i => by
      have := Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      rw [hz1] at this
      nlinarith [hz i]
    refine exists_pos_equilibrium hS hA hM hβ hδ hκ hz hz1' hFz hμ ?_
    rw [div_lt_iff₀ (by positivity)] at h
    linarith

-- A solution `z ≻ 0` of `z = τc (κ̄ + 1) F z` forces `τc > 0` and is an eigenvector of `F` for
-- `1 / (τc (κ̄ + 1))`.
omit [Fintype ι] in
private theorem eigen_of_threshold_char [Nonempty ι] {F : (ι → ℝ) → ι → ℝ}
    (hF : IsConcaveHomogeneous F) {κbar τc : ℝ} (hκ : 0 ≤ κbar) {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (hchar : z = (τc * (κbar + 1)) • F z) : 0 < τc ∧ F z = (1 / (τc * (κbar + 1))) • z := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hFi := hF.nonneg z (fun j => (hz j).le) i
  have hzi : z i = τc * (κbar + 1) * F z i := by
    conv_lhs => rw [hchar]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hc : 0 < τc * (κbar + 1) := by
    by_contra h
    have : τc * (κbar + 1) * F z i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hFi
    linarith [hz i]
  refine ⟨pos_of_mul_pos_left hc (by linarith), ?_⟩
  conv_rhs => rw [hchar]
  rw [smul_smul, one_div, inv_mul_cancel₀ hc.ne', one_smul]

/-- **The mean-field threshold of adaptive-contact SAIS is the inverse of `(κ̄ + 1)` times the
nonlinear Perron–Frobenius eigenvalue.** Let `ι` be a finite set of at least two nodes, `wS` and
`wA` matrices with nonnegative entries such that the two-layer network `(wS, wA)` is M-connected,
and `β > 0`, `κ ≥ 0`; write `κ̄ = κ / β` and `F = thresholdMap wS wA κ̄`. If `z` has positive
entries and `F z = μ • z`, and `τc` is such that `z' = τc (κ̄ + 1) F z'` for some `z'` with
positive entries, then `τc = 1 / ((κ̄ + 1) μ)`.

Derived here, not stated in the source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio,
IEEE Transactions on Network Science and Engineering 6 (2019), characterise `τc` by their
Theorem 6 (Eq. (8) has a solution `z ≻ 0`) and print `τc = 1 / ((κ̄ + 1)(z*ᵀ F(z*) - c))` in
their Corollary 1; the value without the shift `c` is ours. -/
theorem threshold_eq_inv_eigenvalue [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β κ : ℝ}
    (hβ : 0 < β) (hκ : 0 ≤ κ) {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i)
    (hFz : thresholdMap wS wA (κ / β) z = μ • z) {τc : ℝ} {z' : ι → ℝ} (hz' : ∀ i, 0 < z' i)
    (hchar : z' = (τc * (κ / β + 1)) • thresholdMap wS wA (κ / β) z') :
    τc = 1 / ((κ / β + 1) * μ) := by
  classical
  have hκbar : 0 ≤ κ / β := div_nonneg hκ hβ.le
  have hF := isConcaveHomogeneous_thresholdMap hS hA hκbar
  have hC2 := satisfiesC2_thresholdMap hS hA hM hκbar
  obtain ⟨hτ, hFz'⟩ := eigen_of_threshold_char hF hκbar hz' hchar
  have hμ := (hF.eq_smul_of_eigenvector hC2 hz hz' hFz hFz').1
  have hk : 0 < κ / β + 1 := by linarith
  rw [hμ]
  field_simp

/-- **Existence of a positive equilibrium of mean-field adaptive-contact SAIS exactly above the
threshold.** Let `ι` be a finite set of at least two nodes, `wS` and `wA` matrices with nonnegative
entries such that the two-layer network `(wS, wA)` is M-connected, and `β > 0`, `δ > 0`, `κ ≥ 0`;
write `τ = β / δ`, `κ̄ = κ / β` and `F = thresholdMap wS wA κ̄`. If `τc` is such that
`z' = τc (κ̄ + 1) F z'` for some `z'` with positive entries, then an equilibrium state `(p, q)`
(`IsState`, `IsEquilibrium`) with `p i > 0` for every `i` exists if and only if `τ > τc`; in
particular none exists at `τ = τc`.

Derived here, not stated in the source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio,
IEEE Transactions on Network Science and Engineering 6 (2019), Section 5.1, state that for
`τ < τc` the disease-free state is the only equilibrium and that for `τ > τc` a positive
equilibrium exists, and characterise `τc` by their Theorem 6; they say nothing about `τ = τc`
beyond their method of finding the threshold. -/
theorem exists_pos_equilibrium_iff [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 ≤ κ) {τc : ℝ} {z' : ι → ℝ} (hz' : ∀ i, 0 < z' i)
    (hchar : z' = (τc * (κ / β + 1)) • thresholdMap wS wA (κ / β) z') :
    (∃ p q, IsState p q ∧ IsEquilibrium wS wA β δ κ p q ∧ ∀ i, 0 < p i) ↔ τc < β / δ := by
  classical
  have hκbar : 0 ≤ κ / β := div_nonneg hκ hβ.le
  have hF := isConcaveHomogeneous_thresholdMap hS hA hκbar
  obtain ⟨hτ, hFz'⟩ := eigen_of_threshold_char hF hκbar hz' hchar
  set s := ∑ i, z' i ^ 2 with hs
  have hspos : 0 < s := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact lt_of_lt_of_le (pow_pos (hz' i) 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (z' j)) (Finset.mem_univ i))
  have hsq : 0 < √s := Real.sqrt_pos.2 hspos
  set z := (√s)⁻¹ • z' with hzdef
  have hz : ∀ i, 0 < z i := fun i => by
    simp only [hzdef, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hsq) (hz' i)
  have hz1 : ∑ i, z i ^ 2 = 1 := by
    simp only [hzdef, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs, inv_pow,
      Real.sq_sqrt hspos.le]
    field_simp
  have hFz : thresholdMap wS wA (κ / β) z = (1 / (τc * (κ / β + 1))) • z := by
    rw [hzdef, hF.homogeneous z' (fun i => (hz' i).le) _ (inv_pos.2 hsq).le, hFz', smul_comm]
  have hτc := threshold_eq_inv_eigenvalue hS hA hM hβ hκ hz hFz hz' hchar
  rw [exists_pos_equilibrium_iff_of_eigen hS hA hM hβ hδ hκ hz hz1 hFz, ← hτc]

/-- **Mean-field threshold of adaptive-contact SAIS as a nonlinear Perron–Frobenius eigenvalue.**
Let $W_S$ and $W_A$ be nonnegative real contact matrices on a finite set of at least
two nodes, not necessarily symmetric. Assume the two-layer network is M-connected:
start with singleton groups, link $J$ to $I$ when some $i$ in $I$ has a positive entry
in row $i$ from a node in $J$ in each matrix, and repeatedly group the strongly
connected components and apply the same link rule. One of the resulting graphs must
be strongly connected.

Let $\beta>0$, $\delta>0$ and $\kappa\ge 0$ be the infection, recovery and alerting
rates. Write $\tau=\beta/\delta$ and $\bar\kappa=\kappa/\beta$. A state consists of
infection and alert probability vectors $p,q$ with $p_i,q_i\ge 0$ and $p_i+q_i\le 1$
at each node. At equilibrium both of the following right-hand sides vanish:

$$\dot p_i=-\delta p_i+\beta(1-p_i-q_i)(W_Sp)_i+\beta q_i(W_Ap)_i.$$

$$\dot q_i=\kappa(1-p_i-q_i)(W_Sp)_i-\beta q_i(W_Ap)_i.$$

For $a>0$ define $F_a$ on nonnegative vectors by

$$F_a(z)_i=\frac{(W_Az)_i(W_Sz)_i}{a(W_Sz)_i+(W_Az)_i}.$$

The value is $0$ when the denominator vanishes, which happens exactly when both
matrix-vector entries vanish. Set $F_0(z)=W_Sz$ and write $F=F_{\bar\kappa}$. Then:

1. At every equilibrium, either $p=0$ or every $p_i$ is positive. In the positive case,
   $p_i/(1-p_i)=\tau(\bar\kappa+1) F(p)_i$ for every $i$.
2. $F$ maps the nonnegative cone into itself and is concave and positively homogeneous
   of degree one there. There is a unique positive unit vector $z$ and a unique real
   eigenvalue $\mu$ with $F(z)=\mu z$; moreover $\mu>0$. Unit norm here is Euclidean.
3. There is a unique real $\tau_c$ for which $z'=\tau_c(\bar\kappa+1) F(z')$ has a
   strictly positive solution $z'$. If $\tau<\tau_c$, every equilibrium has $p=0$.
   If $\tau>\tau_c$, an equilibrium exists with every $p_i>0$.
4. For each $c>0$ and positive Euclidean unit vector $z_0$, the iteration
   $z_{j+1}=(F(z_j)+c z_j)/\|F(z_j)+c z_j\|_2$ converges to $z$.
5. If $\kappa=0$, then $W_Sz=\mu z$ and every complex eigenvalue of $W_S$ has modulus
   at most $\mu$.
6. The matrix $W_A$ has a positive eigenvalue $r$ with a positive eigenvector, and
   every complex eigenvalue of $W_A$ has modulus at most $r$. For every $\varepsilon>0$
   there is $K\ge 0$ such that, whenever $a\ge K$ and $F_a(z')=\mu' z'$ for a positive
   vector $z'$, the distance from $1/((a+1)\mu')$ to $1/r$ is less than $\varepsilon$.

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact Adaption
During Epidemics: A Multilayer Network Formulation Approach", IEEE Transactions on
Network Science and Engineering 6(1) (2019), pp. 16–30, Definition 5, Eqs. (2)–(4)
and (8)–(10), Lemmas 4 and 5, Theorem 6, Corollary 1 and §5.2. Section 5.1 distinguishes
zero infection at every equilibrium below the threshold from the existence of an
equilibrium with strictly positive infection probabilities above it. The spectral
limits use the threshold from Eq. (8), which does not include the shift in the
iteration from Corollary 1. -/
theorem meanField_threshold [DecidableEq ι] [Nontrivial ι] {wS wA : Matrix ι ι ℝ}
    (hS : ∀ i j, 0 ≤ wS i j) (hA : ∀ i j, 0 ≤ wA i j) (hM : IsMConnected wS wA) {β δ κ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 ≤ κ) :
    (∀ p q, IsState p q → IsEquilibrium wS wA β δ κ p q → p = 0 ∨ ∀ i, 0 < p i) ∧
    (∀ p q, IsState p q → IsEquilibrium wS wA β δ κ p q → (∀ i, 0 < p i) → ∀ i,
      p i / (1 - p i) = β / δ * ((κ / β + 1) * (wA *ᵥ p) i * (wS *ᵥ p) i /
        (κ / β * (wS *ᵥ p) i + (wA *ᵥ p) i))) ∧
    IsConcaveHomogeneous (thresholdMap wS wA (κ / β)) ∧
    (∃ z : ι → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧ ∑ i, z i ^ 2 = 1 ∧
      thresholdMap wS wA (κ / β) z = μ • z ∧ 0 < μ ∧
      (∀ (z' : ι → ℝ) (μ' : ℝ), (∀ i, 0 < z' i) → ∑ i, z' i ^ 2 = 1 →
        thresholdMap wS wA (κ / β) z' = μ' • z' → z' = z ∧ μ' = μ) ∧
      ((∃! τc : ℝ, ∃ z' : ι → ℝ, (∀ i, 0 < z' i) ∧
          z' = (τc * (κ / β + 1)) • thresholdMap wS wA (κ / β) z') ∧
        ∀ (τc : ℝ) (z' : ι → ℝ), (∀ i, 0 < z' i) →
          z' = (τc * (κ / β + 1)) • thresholdMap wS wA (κ / β) z' →
          (β / δ < τc → ∀ p q, IsState p q → IsEquilibrium wS wA β δ κ p q → p = 0) ∧
          (τc < β / δ → ∃ p q, IsState p q ∧ IsEquilibrium wS wA β δ κ p q ∧ ∀ i, 0 < p i)) ∧
      (∀ c : ℝ, 0 < c → ∀ z₀ : ι → ℝ, (∀ i, 0 < z₀ i) → ∑ i, z₀ i ^ 2 = 1 →
        Tendsto (shiftedPowerIter (thresholdMap wS wA (κ / β)) c z₀) atTop (𝓝 z)) ∧
      (κ = 0 → wS *ᵥ z = μ • z ∧
        ∀ ν : ℂ, Matrix.det (ν • (1 : Matrix ι ι ℂ) - wS.map Complex.ofReal) = 0 → ‖ν‖ ≤ μ)) ∧
    ∃ r : ℝ, 0 < r ∧ (∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ wA *ᵥ v = r • v) ∧
      (∀ ν : ℂ, Matrix.det (ν • (1 : Matrix ι ι ℂ) - wA.map Complex.ofReal) = 0 → ‖ν‖ ≤ r) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ κbar : ℝ, K ≤ κbar → ∀ (z : ι → ℝ) (μ : ℝ),
        (∀ i, 0 < z i) → thresholdMap wS wA κbar z = μ • z →
          |1 / ((κbar + 1) * μ) - 1 / r| < ε := by
  have hκbar : 0 ≤ κ / β := div_nonneg hκ hβ.le
  have hF := isConcaveHomogeneous_thresholdMap hS hA hκbar
  have hC2 := satisfiesC2_thresholdMap hS hA hM hκbar
  have hcont := continuousOn_thresholdMap hS hA hκbar
  refine ⟨fun p q hpq heq => eq_zero_or_pos hS hA hM hβ hpq heq,
    fun p q hpq heq hp i => odds_eq hS hA hM hβ hδ hκ hpq heq hp i, hF, ?_,
    tendsto_threshold_of_kappa_large hS hA hM⟩
  obtain ⟨w, hw, μ, hFw⟩ := hF.exists_pos_eigenvector hC2 hcont
  set s := ∑ i, w i ^ 2 with hs
  have hspos : 0 < s := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact lt_of_lt_of_le (pow_pos (hw i) 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
  set z := (√s)⁻¹ • w with hzdef
  have hsq : 0 < √s := Real.sqrt_pos.2 hspos
  have hz : ∀ i, 0 < z i := fun i => by
    simp only [hzdef, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hsq) (hw i)
  have hz1 : ∑ i, z i ^ 2 = 1 := by
    simp only [hzdef, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs, inv_pow,
      Real.sq_sqrt hspos.le]
    field_simp
  have hFz : thresholdMap wS wA (κ / β) z = μ • z := by
    rw [hzdef, hF.homogeneous w (fun i => (hw i).le) _ (inv_pos.2 hsq).le, hFw, smul_comm]
  have hμ : 0 < μ := hF.eigenvalue_pos hC2 hz hFz
  refine ⟨z, μ, hz, hz1, hFz, hμ, ?_, ?_, ?_, ?_⟩
  · intro z' μ' hz' hz'1 hFz'
    obtain ⟨hμμ, t, ht, hzt⟩ := hF.eq_smul_of_eigenvector hC2 hz' hz hFz' hFz
    refine ⟨?_, hμμ⟩
    have ht1 : t ^ 2 = 1 := by
      have := hz'1
      rw [hzt] at this
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hz1, mul_one] at this
      exact this
    have : t = 1 := by nlinarith
    rw [hzt, this, one_smul]
  · have hk : 0 < κ / β + 1 := by linarith [div_nonneg hκ hβ.le]
    refine ⟨⟨1 / ((κ / β + 1) * μ), ⟨z, hz, ?_⟩, fun τ' ⟨z', hz', hc'⟩ =>
      threshold_eq_inv_eigenvalue hS hA hM hβ hκ hz hFz hz' hc'⟩, fun τc z' hz' hchar => ?_⟩
    · rw [hFz, smul_smul]
      have h1 : 1 / ((κ / β + 1) * μ) * (κ / β + 1) * μ = 1 := by field_simp
      rw [h1, one_smul]
    · have hiff := exists_pos_equilibrium_iff hS hA hM hβ hδ hκ hz' hchar
      refine ⟨fun hlt p q hpq heq => ?_, fun hgt => hiff.2 hgt⟩
      refine (eq_zero_or_pos hS hA hM hβ hpq heq).resolve_right fun hp => ?_
      exact absurd (hiff.1 ⟨p, q, hpq, heq, hp⟩) (not_lt.2 hlt.le)
  · intro c hc z₀ hz₀ _
    have h := tendsto_shiftedPowerIter hF hC2 hcont hz hFz hc hz₀
    have hn : l2Normalize z = z := by
      simp only [l2Normalize, hz1, Real.sqrt_one, inv_one, one_smul]
    rwa [hn] at h
  · intro hκ0
    have hk : κ / β = 0 := by rw [hκ0, zero_div]
    rw [hk] at hFz
    refine ⟨?_, norm_le_of_kappa_zero hS hA hM hz hFz⟩
    rw [thresholdMap_zero] at hFz
    exact hFz

end Domains.Biology.Epidemiology.AdaptiveContactSAIS
