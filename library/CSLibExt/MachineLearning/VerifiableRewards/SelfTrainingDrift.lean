/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.LossPerToken
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Self-training drift

A policy `x_t`, a law on a finite set `Y` of answers, is trained on its own samples with no reward:
at step `t` it draws `N ≥ 1` answers `Z_t = (Z_{t,1}, …, Z_{t,N})`, independent given the past, and
moves towards their empirical law `ĉ_t` (`freq`), with a step `α` and a pull `β` towards the initial
law `x₀`: `x_{t+1} = (1 - α - β) x_t + α ĉ_t + β x₀` (`selfTrain`). The diversity of a law `x` is
`D(x) = 1 - ∑_y x(y)²` (`diversity`).
The sampling is stated on a probability space with a filtration `ℱ`: the answers drawn at step `t`
are known at step `t + 1`, and given `ℱ_t` they are independent draws from `x_t`, in formulas, the
conditional expectation of `g(Z_t)` given `ℱ_t` is `∑_z g(z) ∏_i x_t(z_i)` for every `g`.

* `integral_diversity_selfTrain`: for a law `x₀`, `N ≥ 1`, `α > 0`, `β ≥ 0` and `α + β ≤ 1`, every
  `x_t` is a law, `E x_t = x₀`, and with `ρ = (1 - β)² - α²/N ∈ [0, 1)`, `E D(x_t) = D⋆ + ρ^t
  (D(x₀) - D⋆)`, where `D⋆ = D(x₀) (1 - (1 - β)²) / (1 - (1 - β)² + α²/N)`.
* `selfTrain_collapse`: without a pull (`β = 0`) and for `0 < α ≤ 1`, each `x_t(y)` is a martingale,
  `E D(x_t) = (1 - α²/N)^t D(x₀)`, and almost surely `x_t` tends to a point mass; the policy
  collapses onto the answer `y` with probability `x₀(y)`.

## Proof outline

* **Sampling.** For `F` known at step `t` and bounded, `E[F g(Z_t)] = E[F ∑_z g(z) ∏_i x_t(z_i)]`
  (`integral_condExp` and `condExp_mul_of_stronglyMeasurable_left`). The frequency of `y` among
  `N` independent draws from a law `x` has mean `x(y)` and second moment
  `x(y)² + x(y)(1 - x(y))/N`: sums over the tuples `z : Fin N → Y` of products of functions of the
  coordinates factor (`Fintype.prod_sum`).
* **Moments.** With `c = 1 - β`, the mean of `x_{t+1}(y)` is `c E x_t(y) + β x₀(y)`, and that of
  `x_{t+1}(y)²` is `E[(c x_t(y) + β x₀(y))²] + (α²/N) E[x_t(y)(1 - x_t(y))]`. Summing over `y`
  and using `E x_t = x₀` gives `E D(x_{t+1}) = ρ E D(x_t) + (1 - c²) D(x₀)`.
* **Collapse.** Without a pull, `x_t(y)` is a martingale with values in `[0, 1]`, so it converges
  almost surely (`Submartingale.ae_tendsto_limitProcess`). The limit `x_∞` is a law, and by
  dominated convergence `E D(x_∞) = lim (1 - α²/N)^t D(x₀) = 0`, so `x_∞` is almost surely a point
  mass, and `P(x_∞(y) = 1) = E x_∞(y) = x₀(y)`.

## References

* S. Wright, *Evolution in Mendelian Populations*, Genetics 16 (1931) (not read; unverified)
* I. Shumailov, Z. Shumaylov, Y. Zhao, N. Papernot, R. Anderson and Y. Gal, *AI Models Collapse When
  Trained on Recursively Generated Data*, Nature 631 (2024), Methods, subsection *Discrete
  distributions with exact approximation* (not read; unverified)
* W. J. Ewens, *Mathematical Population Genetics I*, 2nd ed., Springer (2004), ch. 3 (not read;
  unverified)
* R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), ch. 1 (not
  read; unverified)
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal

namespace Cslib.MachineLearning.VerifiableRewards.SelfTraining

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}

/-- **Empirical frequency of an answer.** For a finite set $Y$ of answers, answers $z_1, \dots, z_N$
and an answer $y$, $\hat c(y) = \#\{i : z_i = y\}/N$, read as $0$ when $N = 0$. It is another name
for `MathlibExt.InformationTheory.LossPerToken.empiricalLaw`.

Source: introduced here as notation. -/
noncomputable abbrev freq (z : Fin N → Y) (y : Y) : ℝ :=
  MathlibExt.InformationTheory.LossPerToken.empiricalLaw z y

omit [Fintype Y] in
-- The frequency as a sum of indicators.
private theorem freq_eq (z : Fin N → Y) (y : Y) :
    freq z y = (∑ i, if z i = y then (1 : ℝ) else 0) / N := by
  rw [freq, MathlibExt.InformationTheory.LossPerToken.empiricalLaw, sum_boole]

/-- **Diversity of a law on finitely many answers.** For a real function $x$ on a finite set $Y$,
$D(x) = 1 - \sum_y x(y)^2$.

Source: introduced here as notation. -/
def diversity (x : Y → ℝ) : ℝ := 1 - ∑ y, x y ^ 2

variable {Ω : Type*}

/-- **Policies of self-training.** For a finite set $Y$ of answers, a real function $x_0$ on $Y$,
real numbers $\alpha$ and $\beta$, and answers $Z_t = (Z_{t,1}, \dots, Z_{t,N})$ drawn at every step
$t$, functions of an outcome $\omega$, the policies are $x_0$ and $x_{t+1} = (1 - \alpha - \beta)\,
x_t + \alpha\, \hat c_t + \beta\, x_0$, where $\hat c_t(y)$ is the fraction of the answers $Z_{t,1},
\dots, Z_{t,N}$ equal to $y$, read as $0$ when $N = 0$.

Source: introduced here. -/
noncomputable def selfTrain (x₀ : Y → ℝ) (α β : ℝ) (Z : ℕ → Ω → Fin N → Y) : ℕ → Ω → Y → ℝ
  | 0 => fun _ ↦ x₀
  | t + 1 => fun ω y ↦
      (1 - α - β) * selfTrain x₀ α β Z t ω y + α * freq (Z t ω) y + β * x₀ y

omit [Fintype Y] in
/-- **The first policy of self-training.** For a finite set $Y$ of answers, a real function $x_0$ on
$Y$, real numbers $\alpha$ and $\beta$, and answers $Z_t = (Z_{t,1}, \dots, Z_{t,N})$ drawn at every
step $t$, functions of an outcome $\omega$, the policies are $x_0$ and $x_{t+1} = (1 - \alpha -
\beta)\, x_t + \alpha\, \hat c_t + \beta\, x_0$, where $\hat c_t(y)$ is the fraction of the answers
$Z_{t,1}, \dots, Z_{t,N}$ equal to $y$, read as $0$ when $N = 0$. The policy at step $0$ is $x_0$
for every outcome.

Source: derived here. -/
theorem selfTrain_zero (x₀ : Y → ℝ) (α β : ℝ) (Z : ℕ → Ω → Fin N → Y) (ω : Ω) :
    selfTrain x₀ α β Z 0 ω = x₀ := rfl

omit [Fintype Y] in
/-- **One step of self-training.** For a finite set $Y$ of answers, a real function $x_0$ on $Y$,
real numbers $\alpha$ and $\beta$, and answers $Z_t = (Z_{t,1}, \dots, Z_{t,N})$ drawn at every step
$t$, functions of an outcome $\omega$, the policies are $x_0$ and $x_{t+1} = (1 - \alpha - \beta)\,
x_t + \alpha\, \hat c_t + \beta\, x_0$, where $\hat c_t(y)$ is the fraction of the answers $Z_{t,1},
\dots, Z_{t,N}$ equal to $y$, read as $0$ when $N = 0$. For every step $t$, outcome $\omega$ and
answer $y$, $x_{t+1}(y) = (1 - \alpha - \beta)\, x_t(y) + \alpha\, \hat c_t(y) + \beta\, x_0(y)$.

Source: derived here. -/
theorem selfTrain_succ (x₀ : Y → ℝ) (α β : ℝ) (Z : ℕ → Ω → Fin N → Y) (t : ℕ) (ω : Ω) (y : Y) :
    selfTrain x₀ α β Z (t + 1) ω y =
      (1 - α - β) * selfTrain x₀ α β Z t ω y + α * freq (Z t ω) y + β * x₀ y := rfl

/-! ### Frequencies and multinomial moments -/

section Moments

omit [Fintype Y] in
private theorem freq_nonneg (z : Fin N → Y) (y : Y) : 0 ≤ freq z y :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)

private theorem sum_freq (hN : N ≠ 0) (z : Fin N → Y) : ∑ y, freq z y = 1 := by
  simp only [freq_eq, ← sum_div]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hN)

omit [Fintype Y] in
private theorem freq_le_one (hN : N ≠ 0) (z : Fin N → Y) (y : Y) : freq z y ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [freq_eq, div_le_one hN']
  calc ∑ i, (if z i = y then (1 : ℝ) else 0) ≤ ∑ _i : Fin N, (1 : ℝ) :=
        sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = N := by simp

omit [DecidableEq Y] in
-- A sum over the `N`-tuples of answers of a product of functions of the coordinates.
private theorem sum_prod_eq_prod_sum (h : Fin N → Y → ℝ) :
    ∑ z : Fin N → Y, ∏ j, h j (z j) = ∏ j, ∑ a, h j a :=
  (Fintype.prod_sum h).symm

omit [DecidableEq Y] in
private theorem sum_prod (x : Y → ℝ) (hx : ∑ a, x a = 1) :
    ∑ z : Fin N → Y, ∏ j, x (z j) = 1 := by
  rw [sum_prod_eq_prod_sum (fun _ ↦ x), hx, prod_const_one]

-- The number of answers equal to `y`, weighted by the probability of the tuple.
private theorem sum_ite_mul_prod (x : Y → ℝ) (hx : ∑ a, x a = 1) (i : Fin N) (y : Y) :
    ∑ z : Fin N → Y, (if z i = y then (1 : ℝ) else 0) * ∏ j, x (z j) = x y := by
  set h : Fin N → Y → ℝ := fun j a ↦ if j = i then (if a = y then x a else 0) else x a
  have e : ∀ z : Fin N → Y, (if z i = y then (1 : ℝ) else 0) * ∏ j, x (z j) = ∏ j, h j (z j) := by
    intro z
    by_cases hz : z i = y
    · simp only [hz, ↓reduceIte, one_mul]
      refine prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp [h, hz]
      · simp [h, hj]
    · simp only [hz, ↓reduceIte, zero_mul]
      exact (prod_eq_zero (mem_univ i) (by simp [h, hz])).symm
  rw [sum_congr rfl fun z _ ↦ e z, sum_prod_eq_prod_sum, ← mul_prod_erase _ _ (mem_univ i)]
  have h1 : ∑ a, h i a = x y := by simp [h]
  have h2 : ∀ j ∈ univ.erase i, ∑ a, h j a = 1 := fun j hj ↦ by
    simp [h, ne_of_mem_erase hj, hx]
  rw [h1, prod_congr rfl h2, prod_const_one, mul_one]

-- Two coordinates `i ≠ j` are both equal to `y` with probability `x(y)²`.
private theorem sum_ite_mul_ite_mul_prod (x : Y → ℝ) (hx : ∑ a, x a = 1) {i j : Fin N}
    (hij : i ≠ j) (y : Y) :
    ∑ z : Fin N → Y, (if z i = y then (1 : ℝ) else 0) * (if z j = y then (1 : ℝ) else 0) *
      ∏ k, x (z k) = x y ^ 2 := by
  set h : Fin N → Y → ℝ := fun k a ↦ if k = i ∨ k = j then (if a = y then x a else 0) else x a
  have e : ∀ z : Fin N → Y, (if z i = y then (1 : ℝ) else 0) * (if z j = y then (1 : ℝ) else 0) *
      ∏ k, x (z k) = ∏ k, h k (z k) := by
    intro z
    by_cases hzi : z i = y
    · by_cases hzj : z j = y
      · simp only [hzi, hzj, ↓reduceIte, one_mul]
        refine prod_congr rfl fun k _ ↦ ?_
        by_cases hk : k = i ∨ k = j
        · rcases hk with hk | hk <;> subst hk <;> simp [h, hzi, hzj]
        · simp [h, hk]
      · simp only [hzj, ↓reduceIte, mul_zero, zero_mul]
        exact (prod_eq_zero (mem_univ j) (by simp [h, hzj])).symm
    · simp only [hzi, ↓reduceIte, zero_mul]
      exact (prod_eq_zero (mem_univ i) (by simp [h, hzi])).symm
  rw [sum_congr rfl fun z _ ↦ e z, sum_prod_eq_prod_sum,
    ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  have hi : ∑ a, h i a = x y := by simp [h]
  have hj : ∑ a, h j a = x y := by simp [h]
  have hk : ∀ k ∈ (univ.erase i).erase j, ∑ a, h k a = 1 := fun k hk ↦ by
    have h1 : k ≠ j := ne_of_mem_erase hk
    have h2 : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
    simp [h, h1, h2, hx]
  rw [hi, hj, prod_congr rfl hk, prod_const_one, mul_one, sq]

-- The mean of the frequency of `y`.
private theorem sum_freq_mul_prod (hN : N ≠ 0) (x : Y → ℝ) (hx : ∑ a, x a = 1) (y : Y) :
    ∑ z : Fin N → Y, freq z y * ∏ j, x (z j) = x y := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [freq_eq, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp only [sum_ite_mul_prod x hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The second moment of the frequency of `y`.
private theorem sum_freq_sq_mul_prod (hN : N ≠ 0) (x : Y → ℝ) (hx : ∑ a, x a = 1) (y : Y) :
    ∑ z : Fin N → Y, freq z y ^ 2 * ∏ j, x (z j) = x y ^ 2 + x y * (1 - x y) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have e : ∀ z : Fin N → Y, freq z y ^ 2 * ∏ j, x (z j) = (∑ i, ∑ j,
      (if z i = y then (1 : ℝ) else 0) * (if z j = y then (1 : ℝ) else 0) * ∏ k, x (z k)) /
        (N : ℝ) ^ 2 := by
    intro z
    have h : (∑ i, (if z i = y then (1 : ℝ) else 0)) ^ 2 * ∏ k, x (z k) = ∑ i, ∑ j,
        (if z i = y then (1 : ℝ) else 0) * (if z j = y then (1 : ℝ) else 0) * ∏ k, x (z k) := by
      rw [sq, sum_mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by rw [sum_mul]
    rw [freq_eq, div_pow, div_mul_eq_mul_div, h]
  rw [sum_congr rfl fun z _ ↦ e z, ← sum_div, sum_comm]
  have h1 : ∀ i : Fin N, ∑ z : Fin N → Y, ∑ j, (if z i = y then (1 : ℝ) else 0) *
      (if z j = y then (1 : ℝ) else 0) * ∏ k, x (z k) = x y + (N - 1) * x y ^ 2 := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    have hii : ∑ z : Fin N → Y, (if z i = y then (1 : ℝ) else 0) *
        (if z i = y then (1 : ℝ) else 0) * ∏ k, x (z k) = x y := by
      rw [← sum_ite_mul_prod x hx i y]
      refine sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> ring
    rw [hii, sum_congr rfl fun j hj ↦ sum_ite_mul_ite_mul_prod x hx (ne_of_mem_erase hj).symm y,
      sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]
    push_cast
    ring
  rw [sum_congr rfl fun i _ ↦ h1 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Moments



/-! ### The process -/

section Process

variable {m : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m} {x₀ : Y → ℝ} {α β : ℝ}
  {Z : ℕ → Ω → Fin N → Y}

omit [DecidableEq Y] in
-- One step maps a law to a law.
private theorem step_mem (hN : N ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hx₀ : ∀ y, 0 ≤ x₀ y) (hsum : ∑ y, x₀ y = 1) {x : Y → ℝ} (h0 : ∀ y, 0 ≤ x y)
    (h1 : ∑ y, x y = 1) [DecidableEq Y] (z : Fin N → Y) :
    (∀ y, 0 ≤ (1 - α - β) * x y + α * freq z y + β * x₀ y) ∧
      ∑ y, ((1 - α - β) * x y + α * freq z y + β * x₀ y) = 1 := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · have := h0 y
    have := freq_nonneg z y
    have := hx₀ y
    have : 0 ≤ 1 - α - β := by linarith
    positivity
  · simp only [sum_add_distrib, ← mul_sum, h1, sum_freq hN, hsum]
    ring

-- Every policy of self-training is a law.
private theorem selfTrain_mem (hN : N ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hx₀ : ∀ y, 0 ≤ x₀ y) (hsum : ∑ y, x₀ y = 1) :
    ∀ t ω, (∀ y, 0 ≤ selfTrain x₀ α β Z t ω y) ∧ ∑ y, selfTrain x₀ α β Z t ω y = 1
  | 0, _ => ⟨hx₀, hsum⟩
  | t + 1, ω => by
    obtain ⟨h0, h1⟩ := selfTrain_mem hN hα hβ hαβ hx₀ hsum t ω
    exact step_mem hN hα hβ hαβ hx₀ hsum h0 h1 (Z t ω)

private theorem abs_selfTrain_le (hN : N ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hx₀ : ∀ y, 0 ≤ x₀ y) (hsum : ∑ y, x₀ y = 1) (t : ℕ) (ω : Ω) (y : Y) :
    |selfTrain x₀ α β Z t ω y| ≤ 1 := by
  obtain ⟨h0, h1⟩ := selfTrain_mem (Z := Z) hN hα hβ hαβ hx₀ hsum t ω
  rw [abs_of_nonneg (h0 y), ← h1]
  exact single_le_sum (fun a _ ↦ h0 a) (mem_univ y)

omit [Fintype Y] [DecidableEq Y] in
-- A function of the answers sampled at step `t` is measurable at step `t + 1`.
private theorem stronglyMeasurable_comp [Finite Y]
    (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z}) (t : ℕ) (g : (Fin N → Y) → ℝ) :
    StronglyMeasurable[ℱ (t + 1)] fun ω ↦ g (Z t ω) := by
  classical
  have := Fintype.ofFinite Y
  have e : (fun ω ↦ g (Z t ω)) = fun ω ↦ ∑ z, Set.indicator {ω | Z t ω = z} (fun _ ↦ g z) ω := by
    funext ω
    rw [sum_eq_single (Z t ω)]
    · simp
    · intro z _ hz
      exact Set.indicator_of_notMem (fun (h : Z t ω = z) ↦ hz h.symm) _
    · simp
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun z _ ↦ stronglyMeasurable_const.indicator (hZm t z)

omit [Fintype Y] in
private theorem stronglyMeasurable_selfTrain [Finite Y]
    (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z}) :
    ∀ t y, StronglyMeasurable[ℱ t] fun ω ↦ selfTrain x₀ α β Z t ω y
  | 0, _ => stronglyMeasurable_const
  | t + 1, y => by
    have h1 := (stronglyMeasurable_selfTrain hZm t y).mono (ℱ.mono (Nat.le_succ t))
    have h2 := stronglyMeasurable_comp hZm t (fun z ↦ freq z y)
    exact ((h1.const_mul _).add (h2.const_mul α)).add stronglyMeasurable_const

variable [IsProbabilityMeasure P]

-- **Pulling out what is known at step `t`.** For `F` measurable at step `t` and bounded,
-- `E[F g(Z_t)] = E[F ∑_z g(z) ∏_i x_t(z_i)]`.
private theorem integral_mul_comp
    (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z})
    (hZ : ∀ t (g : (Fin N → Y) → ℝ), P[fun ω ↦ g (Z t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∑ z, g z * ∏ i, selfTrain x₀ α β Z t ω (z i))
    (t : ℕ) {F : Ω → ℝ} (hF : StronglyMeasurable[ℱ t] F) {C : ℝ} (hFb : ∀ ω, |F ω| ≤ C)
    (g : (Fin N → Y) → ℝ) :
    ∫ ω, F ω * g (Z t ω) ∂P = ∫ ω, F ω * ∑ z, g z * ∏ i, selfTrain x₀ α β Z t ω (z i) ∂P := by
  have hm : ℱ t ≤ m := ℱ.le t
  have hgm : StronglyMeasurable[m] fun ω ↦ g (Z t ω) :=
    (stronglyMeasurable_comp hZm t g).mono (ℱ.le (t + 1))
  have hgb : ∀ ω, |g (Z t ω)| ≤ ∑ z, |g z| := fun ω ↦
    single_le_sum (f := fun z ↦ |g z|) (fun z _ ↦ abs_nonneg _) (mem_univ (Z t ω))
  have hgi : Integrable (fun ω ↦ g (Z t ω)) P :=
    Integrable.of_bound hgm.aestronglyMeasurable (∑ z, |g z|)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb ω)
  have hFgi : Integrable (F * fun ω ↦ g (Z t ω)) P := by
    refine Integrable.of_bound ((hF.mono hm).mul hgm).aestronglyMeasurable (C * ∑ z, |g z|)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hFb ω) (hgb ω) (abs_nonneg _) ((abs_nonneg _).trans (hFb ω))
  calc ∫ ω, F ω * g (Z t ω) ∂P = ∫ ω, (F * fun ω ↦ g (Z t ω)) ω ∂P := rfl
    _ = ∫ ω, (P[F * fun ω ↦ g (Z t ω) | ℱ t]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (F * P[fun ω ↦ g (Z t ω) | ℱ t]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hF hFgi hgi)
    _ = _ := integral_congr_ae (by
        filter_upwards [hZ t g] with ω h
        rw [Pi.mul_apply, h])

-- **The law of the next policy.** For `H` bounded and measurable at step `t` in its first
-- argument, `E[H(ω, Z_t)] = E[∑_z H(ω, z) ∏_i x_t(z_i)]`.
private theorem integral_comp
    (hN : N ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) (hx₀ : ∀ y, 0 ≤ x₀ y)
    (hsum : ∑ y, x₀ y = 1)
    (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z})
    (hZ : ∀ t (g : (Fin N → Y) → ℝ), P[fun ω ↦ g (Z t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∑ z, g z * ∏ i, selfTrain x₀ α β Z t ω (z i))
    (t : ℕ) (H : Ω → (Fin N → Y) → ℝ) (hH : ∀ z, StronglyMeasurable[ℱ t] fun ω ↦ H ω z)
    {C : ℝ} (hHb : ∀ ω z, |H ω z| ≤ C) :
    ∫ ω, H ω (Z t ω) ∂P = ∫ ω, ∑ z, H ω z * ∏ i, selfTrain x₀ α β Z t ω (z i) ∂P := by
  set Pz : (Fin N → Y) → Ω → ℝ := fun z ω ↦ ∏ i, selfTrain x₀ α β Z t ω (z i)
  have hPzb : ∀ z ω, |Pz z ω| ≤ 1 := fun z ω ↦ by
    simp only [Pz, Finset.abs_prod]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      abs_selfTrain_le hN hα hβ hαβ hx₀ hsum t ω (z i)
  have hPzm : ∀ z, StronglyMeasurable[ℱ t] (Pz z) := fun z ↦
    Finset.stronglyMeasurable_fun_prod _ fun i _ ↦ stronglyMeasurable_selfTrain hZm t (z i)
  have e1 : (fun ω ↦ H ω (Z t ω)) = fun ω ↦
      ∑ z, H ω z * (fun z' : Fin N → Y ↦ if z' = z then (1 : ℝ) else 0) (Z t ω) := by
    funext ω
    simp
  have hint : ∀ z, Integrable (fun ω ↦ H ω z * (fun z' : Fin N → Y ↦
      if z' = z then (1 : ℝ) else 0) (Z t ω)) P := fun z ↦ by
    have hgm : StronglyMeasurable[m] fun ω ↦ (fun z' : Fin N → Y ↦
        if z' = z then (1 : ℝ) else 0) (Z t ω) :=
      (stronglyMeasurable_comp hZm t (fun z' : Fin N → Y ↦ if z' = z then (1 : ℝ) else 0)).mono
        (ℱ.le _)
    refine Integrable.of_bound (((hH z).mono (ℱ.le t)).mul hgm).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |H ω z| * |(fun z' : Fin N → Y ↦ if z' = z then (1 : ℝ) else 0) (Z t ω)|
        ≤ C * 1 := mul_le_mul (hHb ω z) (by dsimp only; split_ifs <;> norm_num) (abs_nonneg _)
          ((abs_nonneg _).trans (hHb ω z))
      _ = C := mul_one C
  have hint2 : ∀ z, Integrable (fun ω ↦ H ω z * Pz z ω) P := fun z ↦ by
    refine Integrable.of_bound
      (((hH z).mono (ℱ.le t)).mul ((hPzm z).mono (ℱ.le t))).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |H ω z| * |Pz z ω| ≤ C * 1 :=
          mul_le_mul (hHb ω z) (hPzb z ω) (abs_nonneg _) ((abs_nonneg _).trans (hHb ω z))
      _ = C := mul_one C
  rw [e1, integral_finsetSum _ fun z _ ↦ hint z]
  have hR : ∫ ω, ∑ z, H ω z * ∏ i, selfTrain x₀ α β Z t ω (z i) ∂P =
      ∑ z, ∫ ω, H ω z * Pz z ω ∂P := integral_finsetSum _ fun z _ ↦ hint2 z
  rw [hR]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [integral_mul_comp hZm hZ t (hH z) (hHb · z)
    (fun z' : Fin N → Y ↦ if z' = z then (1 : ℝ) else 0)]
  congr 1
  funext ω
  congr 1
  simp [Pz]

/-! ### Means and diversities -/

omit [DecidableEq Y] in
-- The diversity of a law lies in `[0, 1]`.
private theorem diversity_mem {x : Y → ℝ} (h0 : ∀ y, 0 ≤ x y) (h1 : ∑ y, x y = 1) :
    0 ≤ diversity x ∧ diversity x ≤ 1 := by
  have hle : ∀ y, x y ≤ 1 := fun y ↦ h1 ▸ single_le_sum (fun a _ ↦ h0 a) (mem_univ y)
  constructor
  · rw [diversity, sub_nonneg, ← h1]
    exact sum_le_sum fun y _ ↦ by nlinarith [h0 y, hle y]
  · rw [diversity, sub_le_self_iff]
    exact sum_nonneg fun y _ ↦ sq_nonneg _

section Expectations

variable (hN : N ≠ 0) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
  (hx₀ : ∀ y, 0 ≤ x₀ y) (hsum : ∑ y, x₀ y = 1)
  (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z})
  (hZ : ∀ t (g : (Fin N → Y) → ℝ), P[fun ω ↦ g (Z t ω) | ℱ t] =ᵐ[P]
    fun ω ↦ ∑ z, g z * ∏ i, selfTrain x₀ α β Z t ω (z i))
include hN hα hβ hαβ hx₀ hsum hZm

private theorem integrable_selfTrain (t : ℕ) (y : Y) :
    Integrable (fun ω ↦ selfTrain x₀ α β Z t ω y) P :=
  Integrable.of_bound ((stronglyMeasurable_selfTrain hZm t y).mono (ℱ.le t)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_selfTrain_le hN hα hβ hαβ hx₀ hsum t ω y)

omit hN hα hβ hαβ hx₀ hsum [IsProbabilityMeasure P] in
private theorem stronglyMeasurable_diversity (t : ℕ) :
    StronglyMeasurable[ℱ t] fun ω ↦ diversity (selfTrain x₀ α β Z t ω) :=
  stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun y _ ↦
    (stronglyMeasurable_selfTrain hZm t y).pow 2)

private theorem integrable_diversity (t : ℕ) :
    Integrable (fun ω ↦ diversity (selfTrain x₀ α β Z t ω)) P :=
  Integrable.of_bound ((stronglyMeasurable_diversity hZm t).mono
    (ℱ.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      obtain ⟨h0, h1⟩ := selfTrain_mem (Z := Z) hN hα hβ hαβ hx₀ hsum t ω
      obtain ⟨d0, d1⟩ := diversity_mem h0 h1
      rw [Real.norm_eq_abs, abs_of_nonneg d0]
      exact d1)

include hZ

-- The mean of the next policy.
private theorem integral_selfTrain_succ (t : ℕ) (y : Y) :
    ∫ ω, selfTrain x₀ α β Z (t + 1) ω y ∂P =
      (1 - β) * ∫ ω, selfTrain x₀ α β Z t ω y ∂P + β * x₀ y := by
  set H : Ω → (Fin N → Y) → ℝ := fun ω z ↦
    (1 - α - β) * selfTrain x₀ α β Z t ω y + α * freq z y + β * x₀ y with hHdef
  have hH : ∀ z, StronglyMeasurable[ℱ t] fun ω ↦ H ω z := fun z ↦
    (((stronglyMeasurable_selfTrain hZm t y).const_mul _).add stronglyMeasurable_const).add
      stronglyMeasurable_const
  have hHb : ∀ ω z, |H ω z| ≤ |1 - α - β| + |α| + |β| * |x₀ y| := fun ω z ↦ by
    simp only [H]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_selfTrain_le hN hα hβ hαβ hx₀ hsum t ω y)
    · rw [abs_mul, abs_of_nonneg (freq_nonneg z y)]
      exact mul_le_of_le_one_right (abs_nonneg _) (freq_le_one hN z y)
    · rw [abs_mul]
  have h := integral_comp hN hα hβ hαβ hx₀ hsum hZm hZ t H hH hHb
  have hpt : ∀ ω, ∑ z, H ω z * ∏ i, selfTrain x₀ α β Z t ω (z i) =
      (1 - β) * selfTrain x₀ α β Z t ω y + β * x₀ y := fun ω ↦ by
    obtain ⟨_, h1⟩ := selfTrain_mem (Z := Z) hN hα hβ hαβ hx₀ hsum t ω
    have e : ∀ z : Fin N → Y, H ω z * ∏ i, selfTrain x₀ α β Z t ω (z i) =
        ((1 - α - β) * selfTrain x₀ α β Z t ω y + β * x₀ y) * ∏ i, selfTrain x₀ α β Z t ω (z i) +
          α * (freq z y * ∏ i, selfTrain x₀ α β Z t ω (z i)) := fun z ↦ by
      simp only [H]
      ring
    rw [sum_congr rfl fun z _ ↦ e z, sum_add_distrib, ← mul_sum, ← mul_sum, sum_prod _ h1,
      sum_freq_mul_prod hN _ h1]
    ring
  change ∫ ω, H ω (Z t ω) ∂P = _
  rw [h, integral_congr_ae (ae_of_all _ hpt), integral_add, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  · exact (integrable_selfTrain hN hα hβ hαβ hx₀ hsum hZm t y).const_mul _
  · exact integrable_const _

-- The mean of every policy is the initial law.
private theorem integral_selfTrain (t : ℕ) (y : Y) :
    ∫ ω, selfTrain x₀ α β Z t ω y ∂P = x₀ y := by
  induction t with
  | zero => simp [selfTrain_zero]
  | succ t ih =>
    rw [integral_selfTrain_succ hN hα hβ hαβ hx₀ hsum hZm hZ, ih]
    ring

-- The mean diversity of the next policy.
private theorem integral_diversity_succ (t : ℕ) :
    ∫ ω, diversity (selfTrain x₀ α β Z (t + 1) ω) ∂P =
      ((1 - β) ^ 2 - α ^ 2 / N) * ∫ ω, diversity (selfTrain x₀ α β Z t ω) ∂P +
        (1 - (1 - β) ^ 2) * diversity x₀ := by
  set X := selfTrain x₀ α β Z t
  set H : Ω → (Fin N → Y) → ℝ := fun ω z ↦
    diversity (fun y ↦ (1 - α - β) * X ω y + α * freq z y + β * x₀ y) with hHdef
  have hH : ∀ z, StronglyMeasurable[ℱ t] fun ω ↦ H ω z := fun z ↦
    stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun y _ ↦
      ((((stronglyMeasurable_selfTrain hZm t y).const_mul _).add stronglyMeasurable_const).add
        stronglyMeasurable_const).pow 2)
  have hHb : ∀ ω z, |H ω z| ≤ 1 := fun ω z ↦ by
    obtain ⟨h0, h1⟩ := selfTrain_mem (Z := Z) hN hα hβ hαβ hx₀ hsum t ω
    obtain ⟨k0, k1⟩ := step_mem hN hα hβ hαβ hx₀ hsum h0 h1 z
    obtain ⟨d0, d1⟩ := diversity_mem k0 k1
    rw [abs_of_nonneg d0]
    exact d1
  have h := integral_comp hN hα hβ hαβ hx₀ hsum hZm hZ t H hH hHb
  set ρ := (1 - β) ^ 2 - α ^ 2 / N
  set K := 1 - (1 - β) ^ 2 - β ^ 2 * ∑ y, x₀ y ^ 2
  have hpt : ∀ ω, ∑ z, H ω z * ∏ i, X ω (z i) =
      ρ * diversity (X ω) + K - 2 * (1 - β) * β * ∑ y, x₀ y * X ω y := fun ω ↦ by
    obtain ⟨_, h1⟩ := selfTrain_mem (Z := Z) hN hα hβ hαβ hx₀ hsum t ω
    have key : ∀ y, ∑ z : Fin N → Y, ((1 - α - β) * X ω y + α * freq z y + β * x₀ y) ^ 2 *
        ∏ i, X ω (z i) = ((1 - β) * X ω y + β * x₀ y) ^ 2 + α ^ 2 * (X ω y * (1 - X ω y)) / N := by
      intro y
      have e : ∀ z : Fin N → Y, ((1 - α - β) * X ω y + α * freq z y + β * x₀ y) ^ 2 *
          ∏ i, X ω (z i) = ((1 - α - β) * X ω y + β * x₀ y) ^ 2 * ∏ i, X ω (z i) +
            2 * ((1 - α - β) * X ω y + β * x₀ y) * α * (freq z y * ∏ i, X ω (z i)) +
            α ^ 2 * (freq z y ^ 2 * ∏ i, X ω (z i)) := fun z ↦ by ring
      rw [sum_congr rfl fun z _ ↦ e z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, sum_prod _ h1, sum_freq_mul_prod hN _ h1, sum_freq_sq_mul_prod hN _ h1]
      ring
    have e2 : ∀ z : Fin N → Y, H ω z * ∏ i, X ω (z i) = ∏ i, X ω (z i) -
        ∑ y, ((1 - α - β) * X ω y + α * freq z y + β * x₀ y) ^ 2 * ∏ i, X ω (z i) := fun z ↦ by
      simp only [H, diversity, sub_mul, one_mul, sum_mul]
    rw [sum_congr rfl fun z _ ↦ e2 z, sum_sub_distrib, sum_prod _ h1, sum_comm,
      sum_congr rfl fun y _ ↦ key y]
    have hsq : ∑ y, X ω y ^ 2 = 1 - diversity (X ω) := by rw [diversity]; ring
    have e3 : ∑ y, (((1 - β) * X ω y + β * x₀ y) ^ 2 + α ^ 2 * (X ω y * (1 - X ω y)) / N) =
        (1 - β) ^ 2 * ∑ y, X ω y ^ 2 + 2 * (1 - β) * β * ∑ y, x₀ y * X ω y +
          β ^ 2 * ∑ y, x₀ y ^ 2 + α ^ 2 / N * (∑ y, X ω y - ∑ y, X ω y ^ 2) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      ring
    rw [e3, hsq, h1]
    simp only [ρ, K]
    ring
  change ∫ ω, H ω (Z t ω) ∂P = _
  have hi1 := integrable_diversity hN hα hβ hαβ hx₀ hsum hZm (P := P) t
  have hi2 : Integrable (fun ω ↦ ∑ y, x₀ y * X ω y) P :=
    integrable_finsetSum _ fun y _ ↦
      (integrable_selfTrain hN hα hβ hαβ hx₀ hsum hZm t y).const_mul _
  have hA1 : Integrable (fun ω ↦ ρ * diversity (X ω)) P := hi1.const_mul ρ
  have hA : Integrable (fun ω ↦ ρ * diversity (X ω) + K) P := hA1.add (integrable_const K)
  have hB : Integrable (fun ω ↦ 2 * (1 - β) * β * ∑ y, x₀ y * X ω y) P := hi2.const_mul _
  have hC : ∀ y ∈ univ, Integrable (fun ω ↦ x₀ y * X ω y) P := fun y _ ↦
    (integrable_selfTrain hN hα hβ hαβ hx₀ hsum hZm t y).const_mul _
  rw [h, integral_congr_ae (ae_of_all _ hpt), integral_sub hA hB,
    integral_add hA1 (integrable_const K), integral_const_mul, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum _ hC]
  simp only [integral_const_mul, X, integral_selfTrain hN hα hβ hαβ hx₀ hsum hZm hZ, K, diversity]
  ring_nf

end Expectations

/-! ### Point masses -/

omit [DecidableEq Y] in
-- A law of diversity `0` is a point mass.
private theorem exists_eq_ite_of_diversity_eq_zero [DecidableEq Y] {x : Y → ℝ}
    (h0 : ∀ y, 0 ≤ x y) (h1 : ∑ y, x y = 1) (hD : diversity x = 0) :
    ∃ y, ∀ y', x y' = if y' = y then 1 else 0 := by
  have hle : ∀ y, x y ≤ 1 := fun y ↦ h1 ▸ single_le_sum (fun a _ ↦ h0 a) (mem_univ y)
  have hsum0 : ∑ y, x y * (1 - x y) = 0 := by
    have : ∑ y, x y * (1 - x y) = ∑ y, x y - ∑ y, x y ^ 2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [this, h1]
    rw [diversity] at hD
    linarith
  have hterm : ∀ y, x y * (1 - x y) = 0 := fun y ↦
    (sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (h0 a) (by linarith [hle a])).1 hsum0 y
      (mem_univ y)
  obtain ⟨y, hy⟩ : ∃ y, x y = 1 := by
    by_contra h
    push Not at h
    have : ∀ y, x y = 0 := fun y ↦ by
      rcases mul_eq_zero.1 (hterm y) with h' | h'
      · exact h'
      · exact absurd (by linarith : x y = 1) (h y)
    simp [this] at h1
  refine ⟨y, fun y' ↦ ?_⟩
  split_ifs with h
  · rw [h, hy]
  · have := add_le_sum (f := x) (fun a _ ↦ h0 a) (mem_univ y) (mem_univ y') (Ne.symm h)
    rw [h1, hy] at this
    linarith [h0 y']

end Process

/-! ### The two theorems -/

variable {m : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m} {x₀ : Y → ℝ} {α β : ℝ}
  {Z : ℕ → Ω → Fin N → Y}

/-- **On a finite answer set, with $N \ge 1$ draws from the current policy independent given the
past at each step, step size $\alpha > 0$, pull $\beta \ge 0$ and $\alpha + \beta \le 1$,
self-training keeps the mean of the policy and gives an exact geometric formula for its expected
diversity.** Let $Y$ be a finite set of answers, $x_0$ a law on $Y$, $N \ge 1$, $\alpha > 0$ and
$\beta \ge 0$ with $\alpha + \beta \le 1$. On a probability space with an increasing sequence of
$\sigma$-algebras $\mathcal F_t$, let $Z_t = (Z_{t,1}, \dots, Z_{t,N})$ be answers such that $Z_t$
is known at step $t + 1$ and, given $\mathcal F_t$, the answers $Z_{t,1}, \dots, Z_{t,N}$ are
independent draws from $x_t$: for every function $g$ of $N$ answers, the conditional expectation of
$g(Z_t)$ given $\mathcal F_t$ is $\sum_z g(z) \prod_i x_t(z_i)$ almost surely. The policies are
$$x_{t+1} = (1 - \alpha - \beta)\, x_t + \alpha\, \hat c_t + \beta\, x_0,$$ where $\hat c_t(y)$ is
the fraction of the $N$ answers $Z_{t,i}$ equal to $y$. Let $D(x) = 1 - \sum_y x(y)^2$ be the
diversity of a law $x$, $\rho = (1 - \beta)^2 - \alpha^2/N$ and $$D^\star = \frac{D(x_0)\,\bigl(1 -
(1 - \beta)^2\bigr)}{1 - (1 - \beta)^2 + \alpha^2/N}.$$ Then:

1. every $x_t$ is a law on $Y$;
2. $\mathbb E\, x_t(y) = x_0(y)$ for every $t$ and every answer $y$;
3. $0 \le \rho < 1$;
4. $\mathbb E\, D(x_t) = D^\star + \rho^t \bigl(D(x_0) - D^\star\bigr)$ for every $t$.

Source: for $\alpha = 1$ and $\beta = 0$, when the policy is the empirical law of the $N$ answers,
the decay $\mathbb E\, D(x_t) = (1 - 1/N)^t D(x_0)$ is the classical decay of heterozygosity under
genetic drift in the model of S. Wright, *Evolution in Mendelian Populations*, Genetics 16 (1931)
(not read; unverified). Derived here: the case of general $\alpha$ and $\beta$, with the limit
$D^\star$, with their proofs. -/
theorem integral_diversity_selfTrain [IsProbabilityMeasure P] (hN : 1 ≤ N) (hα : 0 < α)
    (hβ : 0 ≤ β) (hαβ : α + β ≤ 1) (hx₀ : ∀ y, 0 ≤ x₀ y) (hsum : ∑ y, x₀ y = 1)
    (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z})
    (hZ : ∀ t (g : (Fin N → Y) → ℝ), P[fun ω ↦ g (Z t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∑ z, g z * ∏ i, selfTrain x₀ α β Z t ω (z i)) :
    (∀ t ω, (∀ y, 0 ≤ selfTrain x₀ α β Z t ω y) ∧ ∑ y, selfTrain x₀ α β Z t ω y = 1) ∧
    (∀ t y, ∫ ω, selfTrain x₀ α β Z t ω y ∂P = x₀ y) ∧
    (0 ≤ (1 - β) ^ 2 - α ^ 2 / N ∧ (1 - β) ^ 2 - α ^ 2 / N < 1) ∧
    ∀ t, ∫ ω, diversity (selfTrain x₀ α β Z t ω) ∂P =
      diversity x₀ * (1 - (1 - β) ^ 2) / (1 - (1 - β) ^ 2 + α ^ 2 / N) +
        ((1 - β) ^ 2 - α ^ 2 / N) ^ t *
          (diversity x₀ - diversity x₀ * (1 - (1 - β) ^ 2) / (1 - (1 - β) ^ 2 + α ^ 2 / N)) := by
  have hN0 : N ≠ 0 := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hα0 := hα.le
  refine ⟨selfTrain_mem hN0 hα0 hβ hαβ hx₀ hsum,
    integral_selfTrain hN0 hα0 hβ hαβ hx₀ hsum hZm hZ, ⟨?_, ?_⟩, fun t ↦ ?_⟩
  · have h1 : α ^ 2 / N ≤ α ^ 2 := div_le_self (sq_nonneg α) hNr
    have h2 : α ^ 2 ≤ (1 - β) ^ 2 := pow_le_pow_left₀ hα0 (by linarith) 2
    linarith
  · have h1 : 0 < α ^ 2 / N := by positivity
    have h2 : (1 - β) ^ 2 ≤ 1 := by nlinarith
    linarith
  · have hden : 0 < 1 - (1 - β) ^ 2 + α ^ 2 / N := by
      have : 0 < α ^ 2 / N := by positivity
      nlinarith
    induction t with
    | zero => simp [selfTrain_zero]
    | succ t ih =>
      have hkey : (1 - (1 - β) ^ 2 + α ^ 2 / N) *
          (diversity x₀ * (1 - (1 - β) ^ 2) / (1 - (1 - β) ^ 2 + α ^ 2 / N)) =
            diversity x₀ * (1 - (1 - β) ^ 2) := mul_div_cancel₀ _ hden.ne'
      rw [integral_diversity_succ hN0 hα0 hβ hαβ hx₀ hsum hZm hZ, ih, pow_succ]
      linear_combination (-1 : ℝ) * hkey

/-- **On a finite answer set, without a pull, with fixed step size $0 < \alpha \le 1$ and $N \ge 1$
draws from the current policy independent given the past at each step, self-training collapses
almost surely onto one answer, chosen with the initial probabilities.** Let $Y$ be a finite set of
answers, $x_0$ a law on $Y$, $N \ge 1$ and $0 < \alpha \le 1$. On a probability space with an
increasing sequence of $\sigma$-algebras $\mathcal F_t$, let $Z_t = (Z_{t,1}, \dots, Z_{t,N})$ be
answers such that $Z_t$ is known at step $t + 1$ and, given $\mathcal F_t$, the answers $Z_{t,1},
\dots, Z_{t,N}$ are independent draws from $x_t$: for every function $g$ of $N$ answers, the
conditional expectation of $g(Z_t)$ given $\mathcal F_t$ is $\sum_z g(z) \prod_i x_t(z_i)$ almost
surely. The policies are $x_{t+1} = (1 - \alpha)\, x_t + \alpha\, \hat c_t$, where $\hat c_t(y)$ is
the fraction of the $N$ answers $Z_{t,i}$ equal to $y$, and $D(x) = 1 - \sum_y x(y)^2$ is the
diversity of a law $x$. Then:

1. for every answer $y$, $x_t(y)$ is a martingale;
2. $\mathbb E\, D(x_t) = (1 - \alpha^2/N)^t\, D(x_0)$ for every $t$;
3. almost surely there is an answer $y$ with $x_t(y) \to 1$ and $x_t(y') \to 0$ for every other
   answer $y'$;
4. for every answer $y$, the probability that $x_t(y) \to 1$ is $x_0(y)$.

Source: for $\alpha = 1$, the decay of the expected diversity by the factor $1 - 1/N$ at each step
and the fixation on one answer with the initial probabilities are classical for genetic drift in the
model of S. Wright, *Evolution in Mendelian Populations*, Genetics 16 (1931) (not read; unverified).
For $\alpha = 1$, the almost sure collapse onto a point mass, which sits at the answer $y$ with
probability $x_0(y)$ (items 3 and 4), is argued in I. Shumailov, Z. Shumaylov, Y. Zhao, N. Papernot,
R. Anderson and Y. Gal, *AI Models Collapse When Trained on Recursively Generated Data*, Nature 631
(2024), Methods, subsection *Discrete distributions with exact approximation* (not read;
unverified). For two answers, $\alpha = 1$ and a start $x_0$ with values in the multiples of $1/N$,
items 1, 2 and 4 are the martingale property, the decay of the heterozygosity and the fixation
probability of the neutral Wright–Fisher chain: W. J. Ewens, *Mathematical Population Genetics I*,
2nd ed., Springer (2004), ch. 3, and R. Durrett, *Probability Models for DNA Sequence Evolution*,
2nd ed., Springer (2008), ch. 1 (not read; unverified). Derived here: the case $0 < \alpha < 1$,
with its proof. -/
theorem selfTrain_collapse [IsProbabilityMeasure P] (hN : 1 ≤ N) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx₀ : ∀ y, 0 ≤ x₀ y) (hsum : ∑ y, x₀ y = 1)
    (hZm : ∀ t z, MeasurableSet[ℱ (t + 1)] {ω | Z t ω = z})
    (hZ : ∀ t (g : (Fin N → Y) → ℝ), P[fun ω ↦ g (Z t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∑ z, g z * ∏ i, selfTrain x₀ α 0 Z t ω (z i)) :
    (∀ y, Martingale (fun t ω ↦ selfTrain x₀ α 0 Z t ω y) ℱ P) ∧
    (∀ t, ∫ ω, diversity (selfTrain x₀ α 0 Z t ω) ∂P = (1 - α ^ 2 / N) ^ t * diversity x₀) ∧
    (∀ᵐ ω ∂P, ∃ y, ∀ y', Tendsto (fun t ↦ selfTrain x₀ α 0 Z t ω y') atTop
      (𝓝 (if y' = y then 1 else 0))) ∧
    ∀ y, P.real {ω | Tendsto (fun t ↦ selfTrain x₀ α 0 Z t ω y) atTop (𝓝 1)} = x₀ y := by
  have hN0 : N ≠ 0 := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ : (0 : ℝ) ≤ 0 := le_rfl
  have hαβ : α + 0 ≤ 1 := by linarith
  have hα := hα0.le
  set X := selfTrain x₀ α 0 Z with hXdef
  have hA := integral_diversity_selfTrain hN hα0 hβ hαβ hx₀ hsum hZm hZ
  -- the martingales
  have hmart : ∀ y, Martingale (fun t ω ↦ X t ω y) ℱ P := by
    intro y
    refine martingale_nat (fun t ↦ stronglyMeasurable_selfTrain hZm t y)
      (fun t ↦ integrable_selfTrain hN0 hα hβ hαβ hx₀ hsum hZm t y) fun t ↦ ?_
    have e : (fun ω ↦ X (t + 1) ω y) =
        (fun ω ↦ (1 - α) * X t ω y) + (fun ω ↦ α * freq (Z t ω) y) := by
      funext ω
      simp only [X, selfTrain_succ, Pi.add_apply]
      ring
    have hi1 : Integrable (fun ω ↦ (1 - α) * X t ω y) P :=
      (integrable_selfTrain hN0 hα hβ hαβ hx₀ hsum hZm t y).const_mul _
    have hi2 : Integrable (fun ω ↦ α * freq (Z t ω) y) P :=
      Integrable.of_bound (((stronglyMeasurable_comp hZm t fun z ↦ freq z y).const_mul α).mono
        (ℱ.le _)).aestronglyMeasurable |α| (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (freq_nonneg _ y)]
          exact mul_le_of_le_one_right (abs_nonneg _) (freq_le_one hN0 _ y))
    have h1 : P[fun ω ↦ (1 - α) * X t ω y | ℱ t] = fun ω ↦ (1 - α) * X t ω y :=
      condExp_of_stronglyMeasurable (ℱ.le t)
        ((stronglyMeasurable_selfTrain hZm t y).const_mul _) hi1
    have h2 : P[fun ω ↦ α * freq (Z t ω) y | ℱ t] =ᵐ[P]
        fun ω ↦ ∑ z, α * freq z y * ∏ i, X t ω (z i) := hZ t fun z ↦ α * freq z y
    rw [e]
    filter_upwards [condExp_add hi1 hi2 (ℱ t), h2] with ω ha hb
    rw [ha, Pi.add_apply, h1, hb]
    obtain ⟨_, hs⟩ := selfTrain_mem (Z := Z) hN0 hα hβ hαβ hx₀ hsum t ω
    have hf := sum_freq_mul_prod hN0 _ hs y
    simp only [mul_assoc, ← mul_sum]
    rw [hf]
    ring
  -- the mean diversities
  have hdiv : ∀ t, ∫ ω, diversity (X t ω) ∂P = (1 - α ^ 2 / N) ^ t * diversity x₀ := fun t ↦ by
    rw [hA.2.2.2 t]
    simp
  refine ⟨hmart, hdiv, ?_⟩
  -- the limits
  set L : Y → Ω → ℝ := fun y ↦ ℱ.limitProcess (fun t ω ↦ X t ω y) P with hLdef
  have hLm : ∀ y, StronglyMeasurable (L y) := fun y ↦ Filtration.stronglyMeasurable_limit_process'
  have hXb : ∀ t ω y, |X t ω y| ≤ 1 := fun t ω y ↦ abs_selfTrain_le hN0 hα hβ hαβ hx₀ hsum t ω y
  have hbdd : ∀ y, ⨆ n, eLpNorm (fun ω ↦ X n ω y) 1 P < ⊤ := fun y ↦ by
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) ENNReal.one_lt_top
    refine (eLpNorm_le_of_ae_bound (C := 1)
      ((stronglyMeasurable_selfTrain hZm n y).mono (ℱ.le n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hXb n ω y)).trans ?_
    simp
  have hall : ∀ᵐ ω ∂P, ∀ y, Tendsto (fun t ↦ X t ω y) atTop (𝓝 (L y ω)) :=
    ae_all_iff.2 fun y ↦ (hmart y).submartingale.ae_tendsto_limitProcess (hbdd y)
  -- the limits are laws
  have hlaw : ∀ ω, (∀ y, Tendsto (fun t ↦ X t ω y) atTop (𝓝 (L y ω))) →
      (∀ y, 0 ≤ L y ω) ∧ ∑ y, L y ω = 1 := fun ω h ↦ by
    refine ⟨fun y ↦ ge_of_tendsto' (h y) fun t ↦ (selfTrain_mem (Z := Z) hN0 hα hβ hαβ hx₀
      hsum t ω).1 y, ?_⟩
    have hs : Tendsto (fun t ↦ ∑ y, X t ω y) atTop (𝓝 (∑ y, L y ω)) :=
      tendsto_finsetSum _ fun y _ ↦ h y
    have hs1 : (fun t ↦ ∑ y, X t ω y) = fun _ ↦ (1 : ℝ) := funext fun t ↦
      (selfTrain_mem (Z := Z) hN0 hα hβ hαβ hx₀ hsum t ω).2
    rw [hs1] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  -- the limit has mean diversity `0`
  have hDm : StronglyMeasurable fun ω ↦ diversity (fun y ↦ L y ω) :=
    stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun y _ ↦ (hLm y).pow 2)
  have hDlim : Tendsto (fun t ↦ ∫ ω, diversity (X t ω) ∂P) atTop
      (𝓝 (∫ ω, diversity (fun y ↦ L y ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun t ↦ ((stronglyMeasurable_diversity hZm t).mono (ℱ.le t)).aestronglyMeasurable)
      (integrable_const 1) (fun t ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · obtain ⟨h0, h1⟩ := selfTrain_mem (Z := Z) hN0 hα hβ hαβ hx₀ hsum t ω
      obtain ⟨d0, d1⟩ := diversity_mem h0 h1
      rw [Real.norm_eq_abs, abs_of_nonneg d0]
      exact d1
    · filter_upwards [hall] with ω h
      exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun y _ ↦ (h y).pow 2)
  have hρ0 : 0 ≤ 1 - α ^ 2 / N := by
    have : α ^ 2 / N ≤ 1 := (div_le_self (sq_nonneg α) hNr).trans (by nlinarith)
    linarith
  have hρ1 : 1 - α ^ 2 / N < 1 := by
    have : 0 < α ^ 2 / N := by positivity
    linarith
  have hD0 : Tendsto (fun t ↦ ∫ ω, diversity (X t ω) ∂P) atTop (𝓝 0) := by
    simp only [hdiv]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (diversity x₀)
  have hint0 : ∫ ω, diversity (fun y ↦ L y ω) ∂P = 0 := tendsto_nhds_unique hDlim hD0
  have hDae : (fun ω ↦ diversity (fun y ↦ L y ω)) =ᵐ[P] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).1 hint0
    · filter_upwards [hall] with ω h
      obtain ⟨h0, h1⟩ := hlaw ω h
      exact (diversity_mem h0 h1).1
    · refine Integrable.of_bound hDm.aestronglyMeasurable 1 ?_
      filter_upwards [hall] with ω h
      obtain ⟨h0, h1⟩ := hlaw ω h
      obtain ⟨d0, d1⟩ := diversity_mem h0 h1
      rw [Real.norm_eq_abs, abs_of_nonneg d0]
      exact d1
  -- the limit is a point mass
  have hpoint : ∀ᵐ ω ∂P, ∃ y, ∀ y', L y' ω = if y' = y then 1 else 0 := by
    filter_upwards [hall, hDae] with ω h hd
    obtain ⟨h0, h1⟩ := hlaw ω h
    exact exists_eq_ite_of_diversity_eq_zero h0 h1 hd
  refine ⟨?_, fun y ↦ ?_⟩
  · filter_upwards [hall, hpoint] with ω h ⟨y, hy⟩
    exact ⟨y, fun y' ↦ hy y' ▸ h y'⟩
  -- the probability of a collapse onto `y`
  have hmean : ∫ ω, L y ω ∂P = x₀ y := by
    have hlim : Tendsto (fun t ↦ ∫ ω, X t ω y ∂P) atTop (𝓝 (∫ ω, L y ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun t ↦ ((stronglyMeasurable_selfTrain hZm t y).mono (ℱ.le t)).aestronglyMeasurable)
        (integrable_const 1) (fun t ↦ ae_of_all _ fun ω ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        exact hXb t ω y
      · filter_upwards [hall] with ω h
        exact h y
    have hconst : (fun t ↦ ∫ ω, X t ω y ∂P) = fun _ ↦ x₀ y := funext fun t ↦
      (hA.2.1 t y)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hset : {ω | Tendsto (fun t ↦ X t ω y) atTop (𝓝 1)} =ᵐ[P] {ω | L y ω = 1} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hall] with ω h
    exact ⟨fun h1 ↦ tendsto_nhds_unique (h y) h1, fun h1 ↦ h1 ▸ h y⟩
  have hmeas : MeasurableSet {ω | L y ω = 1} := (hLm y).measurable (measurableSet_singleton 1)
  have hind : {ω | L y ω = 1}.indicator (1 : Ω → ℝ) =ᵐ[P] L y := by
    filter_upwards [hpoint] with ω ⟨y', hy'⟩
    by_cases h : y = y'
    · have : L y ω = 1 := by rw [hy' y]; simp [h]
      simp [Set.indicator, this]
    · have : L y ω = 0 := by rw [hy' y]; simp [h]
      simp [Set.indicator, this]
  rw [measureReal_congr hset, ← integral_indicator_one hmeas, integral_congr_ae hind, hmean]

end Cslib.MachineLearning.VerifiableRewards.SelfTraining
