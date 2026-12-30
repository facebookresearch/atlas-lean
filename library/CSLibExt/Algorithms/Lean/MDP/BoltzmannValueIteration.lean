/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BoltzmannOperator
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.Complex.Trigonometric
import MathlibExt.Analysis.OperatorTheory.RobinRootFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Value iteration with the Boltzmann backup

Value iteration replaces the value of a state by its largest action value. The Boltzmann backup
replaces the largest action value by the mean of the action values $q_a$ weighted by
$e^{\beta q_a}$, for an inverse temperature $\beta$. For which discounts does value iteration with
this backup keep a single fixed point?

**Setting.** For a Markov decision process with finitely many states and actions, rewards
$r(s, a)$, stochastic transitions $P(s, a, s')$ and a discount $\gamma$, the action values of a
function $V$ of the states are $q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$, and
value iteration with the Boltzmann backup is
$$(TV)(s) = \frac{\sum_a q_V(s, a)\, e^{\beta q_V(s, a)}}{\sum_b e^{\beta q_V(s, b)}}.$$
Write $c$ for the positive root of $u \tanh u = 1$.

* `boltzmannConstant`: the number $c$.
* `boltzmannConstant_spec`: $c \tanh c = 1$, $c$ is the only positive root, and
  $1.19 < c < 1.2$.
* `isLeast_lipschitzWith_boltzmannOperator`: with two entries and $\beta \ne 0$, $c$ is the least
  Lipschitz constant of the backup for the maximum distance.
* `boltzmannBellman`: the operator $T$.
* `boltzmannBellman_contracting`: with at most two actions, $\gamma \ge 0$ and $\gamma c < 1$,
  the operator $T$ is a contraction of constant $\gamma c$ and has exactly one fixed point, for
  every $\beta$.
* `stayOrMove`: a process with two states and $n + 1$ actions; action $0$ stays with reward $r$,
  the other actions move to the other state with reward $0$.
* `exists_three_fixedPoints_two`: for $\beta \ne 0$ and $1/c < \gamma < 1$, the operator $T$ of
  the process with two actions and $r = 2c/\beta$ has three fixed points.
* `exists_three_fixedPoints_of_lt_log`: for $\beta \ne 0$, $0 < \gamma < 1$ and
  $\log n > 2/\gamma$, the operator $T$ of the process with $n + 1$ actions and
  $r = (\log n)/\beta$ has three fixed points.

**Reading.** With at most two actions the discount $1/c$, between $0.833$ and $0.841$, separates
two regimes: for $0 \le \gamma < 1/c$ every process has exactly one fixed point, whatever
$\beta$; for $1/c < \gamma < 1$ some process with two actions has three, whatever $\beta \ne 0$.
With $n + 1$ actions three fixed points appear as soon as $\log n > 2/\gamma$: with $101$ actions
already at $\gamma = 1/2$, below $1/c$ (tests).

## References

* K. Asadi and M. L. Littman, *An Alternative Softmax Operator for Reinforcement Learning*,
  Proceedings of the 34th International Conference on Machine Learning (ICML 2017), PMLR 70.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Real Finset

/-- **The constant of the Boltzmann backup.** The infimum $c$ of the positive real numbers $u$
with $u \tanh u \ge 1$, where $\tanh u = (e^u - e^{-u})/(e^u + e^{-u})$.

Source: introduced here as notation. -/
noncomputable def boltzmannConstant : ℝ :=
  sInf {u : ℝ | 0 < u ∧ 1 ≤ u * tanh u}

/-! ### The constant -/

-- `u ↦ u tanh u` increases strictly on `[0, ∞)`.
private theorem strictMonoOn_mul_tanh : StrictMonoOn (fun u : ℝ => u * tanh u) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases (Set.mem_Ici.1 ha).lt_or_eq with ha' | rfl
  · exact MathlibExt.Analysis.OperatorTheory.robin_root_functions.1 ha' (ha'.trans hab) hab
  · have : 0 < tanh b := by simpa using strictMono_tanh hab
    simpa using mul_pos hab this

private theorem continuous_mul_tanh : Continuous fun u : ℝ => u * tanh u :=
  continuous_id.mul (contDiff_tanh (n := 0)).continuous

-- `u tanh u < 1` exactly when `e^{2u} (u - 1) < u + 1`.
private theorem mul_tanh_eq (u : ℝ) :
    u * tanh u = u * (exp (2 * u) - 1) / (exp (2 * u) + 1) := by
  rw [tanh_eq_one_sub_two_div]
  have : 0 < exp (2 * u) + 1 := by positivity
  field_simp
  ring

private theorem mul_tanh_lower : (119 / 100 : ℝ) * tanh (119 / 100) < 1 := by
  rw [mul_tanh_eq, div_lt_one (by positivity)]
  have hb := Real.exp_bound (x := 119 / 200) (by norm_num [abs_of_pos]) (n := 6) (by norm_num)
  have h1 : exp (119 / 200) ≤ ∑ m ∈ range 6, (119 / 200 : ℝ) ^ m / m.factorial +
      |(119 / 200 : ℝ)| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) := by
    have := (abs_le.1 hb).2
    linarith
  have h2 : exp (2 * (119 / 100)) = exp (119 / 200) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  have h3 : exp (119 / 200) ^ 4 ≤ (∑ m ∈ range 6, (119 / 200 : ℝ) ^ m / m.factorial +
      |(119 / 200 : ℝ)| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6))) ^ 4 :=
    pow_le_pow_left₀ (exp_pos _).le h1 4
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h3
  nlinarith

private theorem mul_tanh_upper : 1 < (6 / 5 : ℝ) * tanh (6 / 5) := by
  rw [mul_tanh_eq, one_lt_div (by positivity)]
  have h := Real.sum_le_exp_of_nonneg (x := 2 * (6 / 5)) (by norm_num) 13
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith

-- The root, the bounds and the order of `u tanh u` around it.
private theorem boltzmannConstant_facts :
    boltzmannConstant * tanh boltzmannConstant = 1 ∧ 119 / 100 < boltzmannConstant ∧
      boltzmannConstant < 6 / 5 := by
  obtain ⟨u₀, hu₀, hroot⟩ : ∃ u₀ ∈ Set.Icc (119 / 100 : ℝ) (6 / 5), u₀ * tanh u₀ = 1 :=
    intermediate_value_Icc (by norm_num) continuous_mul_tanh.continuousOn
      ⟨mul_tanh_lower.le, mul_tanh_upper.le⟩
  have hpos : 0 < u₀ := by linarith [hu₀.1]
  have hset : {u : ℝ | 0 < u ∧ 1 ≤ u * tanh u} = Set.Ici u₀ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hu, h1⟩
      by_contra hlt
      push Not at hlt
      have := strictMonoOn_mul_tanh (Set.mem_Ici.2 hu.le) (Set.mem_Ici.2 hpos.le) hlt
      simp only at this
      linarith
    · intro hu
      refine ⟨hpos.trans_le hu, ?_⟩
      rw [← hroot]
      exact strictMonoOn_mul_tanh.monotoneOn (Set.mem_Ici.2 hpos.le)
        (Set.mem_Ici.2 (hpos.le.trans hu)) hu
  have hc : boltzmannConstant = u₀ := by rw [boltzmannConstant, hset, csInf_Ici]
  rw [hc]
  refine ⟨hroot, ?_, ?_⟩
  · by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := strictMonoOn_mul_tanh (Set.mem_Ici.2 hpos.le) (Set.mem_Ici.2 (by norm_num)) h
      simp only at this
      linarith [mul_tanh_lower]
    · rw [h] at hroot
      linarith [mul_tanh_lower]
  · by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := strictMonoOn_mul_tanh (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 hpos.le) h
      simp only at this
      linarith [mul_tanh_upper]
    · rw [← h] at hroot
      linarith [mul_tanh_upper]

private theorem boltzmannConstant_pos : 0 < boltzmannConstant := by
  linarith [boltzmannConstant_facts.2.1]

private theorem one_lt_boltzmannConstant : 1 < boltzmannConstant := by
  linarith [boltzmannConstant_facts.2.1]

-- The root in exponential form: `e^{2c} (c - 1) = c + 1`.
private theorem exp_two_mul_boltzmannConstant :
    exp (2 * boltzmannConstant) * (boltzmannConstant - 1) = boltzmannConstant + 1 := by
  have h := boltzmannConstant_facts.1
  rw [mul_tanh_eq] at h
  have : 0 < exp (2 * boltzmannConstant) + 1 := by positivity
  field_simp at h
  rw [show boltzmannConstant * 2 = 2 * boltzmannConstant by ring] at h
  linarith

-- Below the root `u tanh u ≤ 1`, above it `u tanh u ≥ 1`.
private theorem mul_tanh_le_one {u : ℝ} (hu : 0 ≤ u) (huc : u ≤ boltzmannConstant) :
    u * tanh u ≤ 1 := by
  rw [← boltzmannConstant_facts.1]
  exact strictMonoOn_mul_tanh.monotoneOn (Set.mem_Ici.2 hu)
    (Set.mem_Ici.2 boltzmannConstant_pos.le) huc

private theorem one_le_mul_tanh {u : ℝ} (huc : boltzmannConstant ≤ u) : 1 ≤ u * tanh u := by
  rw [← boltzmannConstant_facts.1]
  exact strictMonoOn_mul_tanh.monotoneOn (Set.mem_Ici.2 boltzmannConstant_pos.le)
    (Set.mem_Ici.2 (boltzmannConstant_pos.le.trans huc)) huc

/-- **The constant $c$ is the only positive root of $u \tanh u = 1$, and $1.19 < c < 1.2$.** Let
$c$ be the infimum of the positive real numbers $u$ with $u \tanh u \ge 1$. Then
$c \tanh c = 1$, every positive real $u$ with $u \tanh u = 1$ equals $c$, and
$119/100 < c < 6/5$.

Source: derived here. -/
theorem boltzmannConstant_spec :
    boltzmannConstant * tanh boltzmannConstant = 1 ∧
      (∀ u : ℝ, 0 < u → u * tanh u = 1 → u = boltzmannConstant) ∧
      119 / 100 < boltzmannConstant ∧ boltzmannConstant < 6 / 5 := by
  refine ⟨boltzmannConstant_facts.1, fun u hu h => ?_, boltzmannConstant_facts.2⟩
  have hc := boltzmannConstant_facts.1
  exact strictMonoOn_mul_tanh.injOn (Set.mem_Ici.2 hu.le)
    (Set.mem_Ici.2 boltzmannConstant_pos.le) (h.trans hc.symm)

/-! ### The gain of one entry against equal entries -/

-- The Boltzmann backup of one entry `z` against `m` entries `0`: `z e^{βz} / (e^{βz} + m)`.
private noncomputable def gain (m β z : ℝ) : ℝ :=
  z * exp (β * z) / (exp (β * z) + m)

-- Its derivative in `z`.
private noncomputable def gain' (m β z : ℝ) : ℝ :=
  exp (β * z) * (exp (β * z) + m + m * (β * z)) / (exp (β * z) + m) ^ 2

private theorem hasDerivAt_gain {m : ℝ} (hm : 0 ≤ m) (β z : ℝ) :
    HasDerivAt (gain m β) (gain' m β z) z := by
  have he : HasDerivAt (fun z => exp (β * z)) (exp (β * z) * β) z := by
    simpa using ((hasDerivAt_id z).const_mul β).exp
  have hpos : 0 < exp (β * z) + m := by positivity
  have h := (hasDerivAt_id z).mul (he.div (he.add_const m) hpos.ne')
  convert h using 1
  · funext z
    simp [gain, mul_div_assoc]
  · simp only [gain', id, Pi.div_apply]
    field_simp
    ring

private theorem abs_gain_le {m : ℝ} (hm : 0 ≤ m) (β z : ℝ) : |gain m β z| ≤ |z| := by
  have hpos : 0 < exp (β * z) + m := by positivity
  rw [gain, mul_div_assoc, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (div_nonneg (exp_pos _).le hpos.le), div_le_one hpos]
  linarith

/-! ### The slope of the two-entry backup -/

-- The derivative of `d ↦ d e^{d} / (e^{d} + 1)`.
private noncomputable def slope (t : ℝ) : ℝ := gain' 1 1 t

private theorem gain'_one (β z : ℝ) : gain' 1 β z = slope (β * z) := by
  simp [slope, gain']

private theorem slope_eq (t : ℝ) : slope t = exp t * (exp t + 1 + t) / (exp t + 1) ^ 2 := by
  simp [slope, gain']

private theorem slope_add_slope_neg (t : ℝ) : slope t + slope (-t) = 1 := by
  rw [slope_eq, slope_eq, exp_neg]
  have h1 : 0 < exp t := exp_pos t
  field_simp
  ring

private theorem slope_le_half {t : ℝ} (ht : t ≤ 0) : slope t ≤ 1 / 2 := by
  rw [slope_eq, div_le_iff₀ (by positivity)]
  have h1 : 0 < exp t := exp_pos t
  have h2 : exp t ≤ 1 := exp_le_one_iff.2 ht
  nlinarith [mul_nonneg h1.le (neg_nonneg.2 ht)]

private theorem hasDerivAt_slope (t : ℝ) :
    HasDerivAt slope (exp t * (2 * (exp t + 1) - t * (exp t - 1)) / (exp t + 1) ^ 3) t := by
  have he := hasDerivAt_exp t
  have hpos : 0 < exp t + 1 := by positivity
  have hnum : HasDerivAt (fun t => exp t * (exp t + 1 + t))
      (exp t * (exp t + 1 + t) + exp t * (exp t + 1)) t := by
    exact he.mul ((he.add_const 1).add (hasDerivAt_id' t))
  have hden : HasDerivAt (fun t => (exp t + 1) ^ 2) (2 * (exp t + 1) * exp t) t := by
    have := (he.add_const 1).pow 2
    convert this using 1
    ring
  have h := hnum.div hden (by positivity)
  convert h using 1
  · funext t
    exact slope_eq t
  · field_simp
    ring

-- The sign of the derivative on `[0, 2c]` and on `[2c, ∞)`.
private theorem slope_deriv_sign (t : ℝ) :
    t / 2 * tanh (t / 2) * (2 * (exp t + 1)) = t * (exp t - 1) := by
  rw [tanh_eq_one_sub_two_div, show 2 * (t / 2) = t by ring]
  have : 0 < exp t + 1 := by positivity
  field_simp
  ring

private theorem monotoneOn_slope :
    MonotoneOn slope (Set.Icc 0 (2 * boltzmannConstant)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t _ => (hasDerivAt_slope t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_slope t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_slope t).deriv]
  have h := mul_tanh_le_one (u := t / 2) (by linarith [ht.1]) (by linarith [ht.2])
  have hs := slope_deriv_sign t
  have hpos : 0 < exp t + 1 := by positivity
  have : t * (exp t - 1) ≤ 2 * (exp t + 1) := by nlinarith
  exact div_nonneg (mul_nonneg (exp_pos t).le (by linarith)) (by positivity)

private theorem antitoneOn_slope : AntitoneOn slope (Set.Ici (2 * boltzmannConstant)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t _ => (hasDerivAt_slope t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_slope t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_slope t).deriv]
  have h := one_le_mul_tanh (u := t / 2) (by linarith [Set.mem_Ioi.1 ht])
  have hs := slope_deriv_sign t
  have hpos : 0 < exp t + 1 := by positivity
  have : 2 * (exp t + 1) ≤ t * (exp t - 1) := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos t).le
    (by linarith)) (by positivity)

private theorem slope_two_mul_boltzmannConstant :
    slope (2 * boltzmannConstant) = (1 + boltzmannConstant) / 2 := by
  rw [slope_eq]
  have h := exp_two_mul_boltzmannConstant
  have hpos : 0 < exp (2 * boltzmannConstant) + 1 := by positivity
  rw [div_eq_iff (by positivity)]
  linear_combination (1 - exp (2 * boltzmannConstant)) / 2 * h

private theorem abs_slope_sub_half_le (t : ℝ) : |slope t - 1 / 2| ≤ boltzmannConstant / 2 := by
  have hc1 := one_lt_boltzmannConstant
  have hup : ∀ t, slope t ≤ (1 + boltzmannConstant) / 2 := by
    intro t
    rcases le_total t 0 with ht | ht
    · linarith [slope_le_half ht]
    · rw [← slope_two_mul_boltzmannConstant]
      rcases le_total t (2 * boltzmannConstant) with h2 | h2
      · exact monotoneOn_slope ⟨ht, h2⟩ ⟨by linarith, le_rfl⟩ h2
      · exact antitoneOn_slope (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h2) h2
  have h1 := hup t
  have h2 := hup (-t)
  have h3 := slope_add_slope_neg t
  rw [abs_le]
  constructor <;> linarith

/-! ### The Boltzmann backup with at most two entries -/

variable {ι : Type*} [Fintype ι]

-- A set with two elements is `{p, q}` with `p ≠ q`.
private theorem exists_pair_of_card_eq_two (h : Fintype.card ι = 2) :
    ∃ p q : ι, p ≠ q ∧ ∀ k, k = p ∨ k = q := by
  obtain ⟨p, q, hpq, huniv⟩ :=
    Nat.card_eq_two_iff.1 (by rwa [Nat.card_eq_fintype_card] : Nat.card ι = 2)
  refine ⟨p, q, hpq, fun k => ?_⟩
  have : k ∈ ({p, q} : Set ι) := huniv ▸ Set.mem_univ k
  simpa using this

-- With two entries `p ≠ q`, the backup is `x_q + gain 1 β (x_p - x_q)`.
private theorem boltzmannOperator_pair {p q : ι} (hpq : p ≠ q) (hk : ∀ k, k = p ∨ k = q)
    (β : ℝ) (x : ι → ℝ) : boltzmannOperator β x = x q + gain 1 β (x p - x q) := by
  classical
  have huniv : (univ : Finset ι) = {p, q} := by
    ext k
    simpa using hk k
  unfold boltzmannOperator softmax gain
  simp only [huniv, sum_pair hpq, Pi.smul_apply, smul_eq_mul]
  rw [mul_sub, exp_sub]
  have hi : 0 < exp (β * x p) := exp_pos _
  have hj : 0 < exp (β * x q) := exp_pos _
  field_simp
  ring

-- With one entry, the backup is that entry.
private theorem boltzmannOperator_unique {p : ι} (hk : ∀ k, k = p) (β : ℝ)
    (x : ι → ℝ) : boltzmannOperator β x = x p := by
  classical
  have huniv : (univ : Finset ι) = {p} := by
    ext k
    simp [hk k]
  unfold boltzmannOperator softmax
  simp only [huniv, sum_singleton]
  rw [div_self (exp_pos _).ne', mul_one]

-- Adding a constant to every entry adds it to the backup.
private theorem boltzmannOperator_add_const [Nonempty ι] (β : ℝ) (x : ι → ℝ) (k : ℝ) :
    boltzmannOperator β (fun a => x a + k) = boltzmannOperator β x + k := by
  unfold boltzmannOperator
  have h : β • (fun a => x a + k) = fun a => (β • x) a + β * k := by
    funext a
    simp [mul_add]
  simp only [h, softmax_add_const, add_mul, sum_add_distrib, ← mul_sum, sum_softmax, mul_one]

-- The Boltzmann backup with at most two entries is `c`-Lipschitz for the maximum distance.
private theorem dist_boltzmannOperator_le (hι : Fintype.card ι ≤ 2) (β : ℝ) (x y : ι → ℝ) :
    dist (boltzmannOperator β x) (boltzmannOperator β y) ≤ boltzmannConstant * dist x y := by
  have hc1 := one_lt_boltzmannConstant
  have hd : 0 ≤ dist x y := dist_nonneg
  interval_cases h : Fintype.card ι
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    have h0 : ∀ z : ι → ℝ, boltzmannOperator β z = 0 := fun z => by simp [boltzmannOperator]
    rw [h0, h0, dist_self]
    positivity
  · obtain ⟨p, hi⟩ := Fintype.card_eq_one_iff.1 h
    rw [boltzmannOperator_unique hi, boltzmannOperator_unique hi]
    calc dist (x p) (y p) ≤ dist x y := dist_le_pi_dist x y p
      _ ≤ boltzmannConstant * dist x y := le_mul_of_one_le_left hd hc1.le
  · obtain ⟨p, q, hpq, hk⟩ := exists_pair_of_card_eq_two h
    rw [boltzmannOperator_pair hpq hk, boltzmannOperator_pair hpq hk, Real.dist_eq]
    -- The part `gain 1 β d - d / 2` is `c / 2`-Lipschitz.
    have hD : ∀ d, HasDerivAt (fun d => gain 1 β d - d / 2) (slope (β * d) - 1 / 2) d := by
      intro d
      have := (hasDerivAt_gain zero_le_one β d).sub ((hasDerivAt_id d).div_const 2)
      rw [gain'_one] at this
      exact this
    have hlip : ∀ d e : ℝ, |(gain 1 β d - d / 2) - (gain 1 β e - e / 2)| ≤
        boltzmannConstant / 2 * |d - e| := by
      intro d e
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
        (f := fun d => gain 1 β d - d / 2) (f' := fun d => slope (β * d) - 1 / 2)
        (fun d _ => (hD d).hasDerivWithinAt)
        (fun d _ => by simpa using abs_slope_sub_half_le (β * d)) convex_univ (Set.mem_univ e)
        (Set.mem_univ d)
      simpa [Real.norm_eq_abs] using this
    have ha : |x p - y p| ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y p
    have hb : |x q - y q| ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y q
    have key := hlip (x p - x q) (y p - y q)
    set g : ℝ → ℝ := fun d => gain 1 β d - d / 2 with hg
    have e1 : x q + gain 1 β (x p - x q) - (y q + gain 1 β (y p - y q)) =
        ((x p - y p) + (x q - y q)) / 2 + (g (x p - x q) - g (y p - y q)) := by
      simp only [hg]
      ring
    have e2 : x p - x q - (y p - y q) = (x p - y p) - (x q - y q) := by ring
    rw [e1]
    rw [e2] at key
    have hsum : |(x p - y p) + (x q - y q)| + |(x p - y p) - (x q - y q)| ≤ 2 * dist x y := by
      rcases abs_cases ((x p - y p) + (x q - y q)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases ((x p - y p) - (x q - y q)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_le.1 ha with ⟨ha1, ha2⟩ <;> rcases abs_le.1 hb with ⟨hb1, hb2⟩ <;> linarith
    calc |((x p - y p) + (x q - y q)) / 2 + (g (x p - x q) - g (y p - y q))|
        ≤ |((x p - y p) + (x q - y q)) / 2| + |g (x p - x q) - g (y p - y q)| :=
          abs_add_le _ _
      _ ≤ boltzmannConstant / 2 * |(x p - y p) + (x q - y q)| +
          boltzmannConstant / 2 * |(x p - y p) - (x q - y q)| := by
          rw [abs_div, abs_two]
          have := abs_nonneg ((x p - y p) + (x q - y q))
          nlinarith
      _ ≤ boltzmannConstant * dist x y := by nlinarith

/-- **With two entries and an inverse temperature $\beta \ne 0$, the least Lipschitz constant of
the Boltzmann backup for the maximum distance is the positive root $c$ of $u \tanh u = 1$.** Let
$\iota$ be a set with two elements, let $\beta \ne 0$, and for $x \in \mathbb{R}^\iota$ let
$$B_\beta(x) = \frac{\sum_i x_i e^{\beta x_i}}{\sum_j e^{\beta x_j}}.$$
Then $|B_\beta(x) - B_\beta(y)| \le c \max_i |x_i - y_i|$ for all $x, y \in \mathbb{R}^\iota$, and
every nonnegative $K$ with $|B_\beta(x) - B_\beta(y)| \le K \max_i |x_i - y_i|$ for all $x, y$
satisfies $K \ge c$.

Source: derived here; that the least constant is larger than $1$, so that the backup is not a
non-expansion, is in substance in K. Asadi and M. L. Littman, *An Alternative Softmax Operator
for Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning
(ICML 2017), PMLR 70. -/
theorem isLeast_lipschitzWith_boltzmannOperator (hι : Fintype.card ι = 2) {β : ℝ} (hβ : β ≠ 0) :
    IsLeast {K : NNReal | LipschitzWith K (boltzmannOperator (ι := ι) β)}
      boltzmannConstant.toNNReal := by
  have hc := boltzmannConstant_pos
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun K hK => ?_⟩
  · rw [Real.coe_toNNReal _ hc.le]
    exact dist_boltzmannOperator_le hι.le β x y
  classical
  obtain ⟨p, q, hpq, hk⟩ := exists_pair_of_card_eq_two hι
  -- Along the line `t ↦ x₀ + t (e_p - e_q)` with `x₀ = (2c/β) e_p`, the backup is
  -- `-t + gain 1 β (2c/β + 2t)`, with derivative `c` at `t = 0`.
  set x₀ : ι → ℝ := Pi.single p (2 * boltzmannConstant / β)
  set v : ι → ℝ := Pi.single p 1 - Pi.single q 1
  have hline : ∀ t : ℝ, boltzmannOperator β (x₀ + t • v) =
      -t + gain 1 β (2 * boltzmannConstant / β + 2 * t) := by
    intro t
    rw [boltzmannOperator_pair hpq hk]
    simp [x₀, v, hpq, hpq.symm]
    ring_nf
  have hder : HasDerivAt (fun t : ℝ => -t + gain 1 β (2 * boltzmannConstant / β + 2 * t))
      boltzmannConstant 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * boltzmannConstant / β + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * boltzmannConstant / β)
    have h2 := (hasDerivAt_gain zero_le_one β (2 * boltzmannConstant / β + 2 * 0)).comp 0 h1
    have h3 := (hasDerivAt_neg (0 : ℝ)).add h2
    refine h3.congr_deriv ?_
    rw [gain'_one, show β * (2 * boltzmannConstant / β + 2 * 0) = 2 * boltzmannConstant by
      rw [mul_zero, add_zero]; field_simp, slope_two_mul_boltzmannConstant]
    ring
  have hlipline :
      LipschitzWith K (fun t : ℝ => -t + gain 1 β (2 * boltzmannConstant / β + 2 * t)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [← hline, ← hline]
    refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
    rw [Real.dist_eq, Real.dist_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub, ← sub_mul,
      abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp only [v, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all
  have := hder.le_of_lipschitz hlipline
  rw [Real.norm_eq_abs, abs_of_pos hc] at this
  exact Real.toNNReal_le_iff_le_coe.2 this

/-! ### Value iteration with the Boltzmann backup -/

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Bellman operator with the Boltzmann backup.** Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$, rewards $r(s, a)$ and transition probabilities
$P(s, a, s')$, and let $\beta, \gamma$ be real numbers. For $V : S \to \mathbb{R}$ let
$q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s')$. The operator sends $V$ to
$$(TV)(s) = \frac{\sum_a q_V(s, a)\, e^{\beta q_V(s, a)}}{\sum_b e^{\beta q_V(s, b)}},$$
the mean of the action values with the weights $e^{\beta q_V(s, a)}$; with no action it is $0$.

Source: in substance, value iteration with the Boltzmann backup of K. Asadi and M. L. Littman,
*An Alternative Softmax Operator for Reinforcement Learning*, Proceedings of the 34th
International Conference on Machine Learning (ICML 2017), PMLR 70; written here with the action
values of the Bellman operator. -/
noncomputable def boltzmannBellman (M : MDP S A ℝ) (β γ : ℝ) (V : S → ℝ) : S → ℝ :=
  fun s => boltzmannOperator β (fun a => qValue M γ V s a)

/-- **With at most two actions, $\gamma \ge 0$ and $\gamma c < 1$, where $c$ is the positive root of
$u \tanh u = 1$, value iteration with the Boltzmann backup is a contraction of constant
$\gamma c$ for the maximum distance and has exactly one fixed point, for every inverse temperature
$\beta$.** Let $M$ be a Markov decision process with finitely many states $S$, at most two
actions, rewards $r(s, a)$ and transition probabilities $P(s, a, s') \ge 0$ with
$\sum_{s'} P(s, a, s') = 1$, let $\beta$ be real and $\gamma \ge 0$ with $\gamma c < 1$, and let
$$(TV)(s) = \frac{\sum_a q_V(s, a)\, e^{\beta q_V(s, a)}}{\sum_b e^{\beta q_V(s, b)}}, \qquad
q_V(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V(s').$$
Then $\max_s |TV(s) - TW(s)| \le \gamma c \max_s |V(s) - W(s)|$ for all $V, W : S \to \mathbb{R}$,
and exactly one $V$ satisfies $TV = V$.

Source: derived here. -/
theorem boltzmannBellman_contracting {M : MDP S A ℝ} (hM : M.Stochastic)
    (hA : Fintype.card A ≤ 2) (β : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ * boltzmannConstant < 1) :
    ContractingWith (γ * boltzmannConstant).toNNReal (boltzmannBellman M β γ) ∧
      ∃! V : S → ℝ, boltzmannBellman M β γ V = V := by
  have hc := boltzmannConstant_pos
  have hK : ContractingWith (γ * boltzmannConstant).toNNReal (boltzmannBellman M β γ) := by
    refine ⟨Real.toNNReal_lt_one.2 hγ, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hγ0 hc.le)]
    refine (dist_pi_le_iff (by positivity)).2 fun s => ?_
    have hq : dist (fun a => qValue M γ V s a) (fun a => qValue M γ W s a) ≤ γ * dist V W := by
      refine (dist_pi_le_iff (by positivity)).2 fun a => ?_
      rw [Real.dist_eq]
      exact abs_qValue_sub_le hM hγ0 (fun s' => by
        rw [← Real.dist_eq]; exact dist_le_pi_dist V W s') s a
    calc dist (boltzmannBellman M β γ V s) (boltzmannBellman M β γ W s)
        ≤ boltzmannConstant * dist (fun a => qValue M γ V s a) (fun a => qValue M γ W s a) :=
          dist_boltzmannOperator_le hA β _ _
      _ ≤ boltzmannConstant * (γ * dist V W) := mul_le_mul_of_nonneg_left hq hc.le
      _ = γ * boltzmannConstant * dist V W := by ring
  refine ⟨hK, ⟨ContractingWith.fixedPoint _ hK, hK.fixedPoint_isFixedPt, fun V hV => ?_⟩⟩
  exact hK.fixedPoint_unique hV

/-- **Stay or move between two states.** For a natural number $n$ and a real number $r$, the
decision process with the two states $0, 1$ and the $n + 1$ actions $0, 1, \dots, n$: action $0$
stays in the current state with reward $r$, and every other action moves to the other state with
reward $0$. The transition probabilities are $0$ and $1$.

Source: introduced here. -/
noncomputable def stayOrMove (n : ℕ) (r : ℝ) : MDP (Fin 2) (Fin (n + 1)) ℝ where
  reward _ a := if a = 0 then r else 0
  prob s a s' := if a = 0 then (if s' = s then 1 else 0) else (if s' = s then 0 else 1)

-- One step of the Boltzmann value iteration in the two rooms.
private theorem boltzmannBellman_stayOrMove (n : ℕ) (r β γ : ℝ) (V : Fin 2 → ℝ) (s : Fin 2) :
    boltzmannBellman (stayOrMove n r) β γ V s =
      γ * V s.rev + gain n β (r + γ * (V s - V s.rev)) := by
  have hq : (fun a => qValue (stayOrMove n r) γ V s a) =
      fun a => (Pi.single 0 (r + γ * (V s - V s.rev)) : Fin (n + 1) → ℝ) a + γ * V s.rev := by
    funext a
    by_cases ha : a = 0
    · subst ha
      fin_cases s <;> simp [qValue, stayOrMove] <;> ring
    · fin_cases s <;> simp [qValue, stayOrMove, Fin.sum_univ_two, ha]
  rw [boltzmannBellman, hq, boltzmannOperator_add_const, boltzmannOperator_single, gain]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  ring

-- At a fixed point the gap `d` between the rooms solves `ψ(d) = 0`.
private noncomputable def roomGap (n : ℕ) (r β γ d : ℝ) : ℝ :=
  gain n β (r + γ * d) - gain n β (r - γ * d) - (1 + γ) * d

-- The values of the two rooms with gap `d`.
private noncomputable def roomValue (n : ℕ) (r β γ d : ℝ) : Fin 2 → ℝ :=
  ![((gain n β (r + γ * d) + gain n β (r - γ * d)) / (1 - γ) + d) / 2,
    ((gain n β (r + γ * d) + gain n β (r - γ * d)) / (1 - γ) - d) / 2]

private theorem roomValue_sub (n : ℕ) (r β γ d : ℝ) :
    roomValue n r β γ d 0 - roomValue n r β γ d 1 = d := by
  simp [roomValue]
  ring

private theorem roomValue_fixed {n : ℕ} {r β γ d : ℝ} (hγ1 : γ < 1)
    (hd : roomGap n r β γ d = 0) :
    boltzmannBellman (stayOrMove n r) β γ (roomValue n r β γ d) = roomValue n r β γ d := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have hA : gain n β (r + γ * d) = gain n β (r - γ * d) + (1 + γ) * d := by
    unfold roomGap at hd
    linarith
  funext s
  rw [boltzmannBellman_stayOrMove]
  fin_cases s
  · change γ * roomValue n r β γ d 1 + gain n β (r + γ * (roomValue n r β γ d 0 -
      roomValue n r β γ d 1)) = roomValue n r β γ d 0
    rw [roomValue_sub, hA]
    simp only [roomValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hA]
    field_simp
    ring
  · change γ * roomValue n r β γ d 0 + gain n β (r + γ * (roomValue n r β γ d 1 -
      roomValue n r β γ d 0)) = roomValue n r β γ d 1
    rw [show roomValue n r β γ d 1 - roomValue n r β γ d 0 = -d by
      linarith [roomValue_sub n r β γ d], show r + γ * -d = r - γ * d by ring]
    simp only [roomValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hA]
    field_simp
    ring

private theorem continuous_gain {m : ℝ} (hm : 0 ≤ m) (β : ℝ) : Continuous (gain m β) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_gain hm β z).continuousAt

-- A positive root of `ψ` when `ψ'(0) > 0`.
private theorem exists_roomGap_root {n : ℕ} {r β γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hder : 1 + γ < 2 * γ * gain' n β r) : ∃ d, 0 < d ∧ roomGap n r β γ d = 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- The derivative of `ψ` at `0`.
  have hψ : HasDerivAt (roomGap n r β γ) (2 * γ * gain' n β r - (1 + γ)) 0 := by
    have hl1 : HasDerivAt (fun d : ℝ => r + γ * d) γ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul γ).const_add r
    have hl2 : HasDerivAt (fun d : ℝ => r - γ * d) (-γ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul γ).const_sub r
    have h1 := (hasDerivAt_gain hn β (r + γ * 0)).comp 0 hl1
    have h2 := (hasDerivAt_gain hn β (r - γ * 0)).comp 0 hl2
    have h3 := (h1.sub h2).sub ((hasDerivAt_id (0 : ℝ)).const_mul (1 + γ))
    refine h3.congr_deriv ?_
    simp only [mul_zero, add_zero, sub_zero, mul_one]
    ring
  have hψ0 : roomGap n r β γ 0 = 0 := by simp [roomGap]
  -- A small positive point where `ψ > 0`.
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 < t ∧ 0 < roomGap n r β γ t := by
    have hs := hψ.tendsto_slope_zero_right
    have hpos : 0 < 2 * γ * gain' n β r - (1 + γ) := by linarith
    obtain ⟨t, h1, h2⟩ := ((hs.eventually (lt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
    refine ⟨t, h2, ?_⟩
    simp only [zero_add, hψ0, sub_zero, smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left (inv_pos.2 h2)).1 h1
  -- A large point where `ψ < 0`.
  set D := t + 2 * |r| / (1 - γ) + 1 with hD
  have h1γ : 0 < 1 - γ := by linarith
  have htD : t ≤ D := by
    have : 0 ≤ 2 * |r| / (1 - γ) := by positivity
    linarith
  have hDneg : roomGap n r β γ D < 0 := by
    have hD0 : 0 ≤ D := by linarith
    have ha := abs_gain_le hn β (r + γ * D)
    have hb := abs_gain_le hn β (r - γ * D)
    have hra : |r + γ * D| ≤ |r| + γ * D := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hγ0 hD0)]
    have hrb : |r - γ * D| ≤ |r| + γ * D := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hγ0 hD0)]
    have hbig : 2 * |r| < (1 - γ) * D := by
      have : (1 - γ) * (2 * |r| / (1 - γ)) = 2 * |r| := by field_simp
      nlinarith [abs_nonneg r]
    unfold roomGap
    linarith [le_abs_self (gain n β (r + γ * D)), neg_abs_le (gain n β (r - γ * D))]
  have hcont : Continuous (roomGap n r β γ) := by
    have hg := continuous_gain hn β
    unfold roomGap
    exact ((hg.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      (hg.comp (continuous_const.sub (continuous_const.mul continuous_id)))).sub
      (continuous_const.mul continuous_id)
  obtain ⟨d, hd, hd0⟩ := intermediate_value_Icc' htD hcont.continuousOn
    ⟨hDneg.le, ht.le⟩
  exact ⟨d, ht0.trans_le hd.1, hd0⟩

-- Three fixed points when `ψ'(0) > 0`.
private theorem three_fixedPoints_aux {n : ℕ} {r β γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hder : 1 + γ < 2 * γ * gain' n β r) :
    ∃ V₁ V₂ V₃ : Fin 2 → ℝ, V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      boltzmannBellman (stayOrMove n r) β γ V₁ = V₁ ∧
      boltzmannBellman (stayOrMove n r) β γ V₂ = V₂ ∧
      boltzmannBellman (stayOrMove n r) β γ V₃ = V₃ := by
  obtain ⟨d, hd0, hd⟩ := exists_roomGap_root hγ0 hγ1 hder
  have hzero : roomGap n r β γ 0 = 0 := by simp [roomGap]
  have hneg : roomGap n r β γ (-d) = 0 := by
    have : roomGap n r β γ (-d) = -roomGap n r β γ d := by
      unfold roomGap
      rw [show r + γ * -d = r - γ * d by ring, show r - γ * -d = r + γ * d by ring]
      ring
    rw [this, hd, neg_zero]
  have hne : ∀ e e' : ℝ, e ≠ e' → roomValue n r β γ e ≠ roomValue n r β γ e' := by
    intro e e' hee' h
    apply hee'
    rw [← roomValue_sub n r β γ e, ← roomValue_sub n r β γ e', h]
  refine ⟨roomValue n r β γ d, roomValue n r β γ 0, roomValue n r β γ (-d),
    hne _ _ hd0.ne', hne _ _ (by linarith), hne _ _ (by linarith),
    roomValue_fixed hγ1 hd, roomValue_fixed hγ1 hzero, roomValue_fixed hγ1 hneg⟩

/-- **For every $\beta \ne 0$ and every $\gamma$ with $1/c < \gamma < 1$, where $c$ is the positive
root of $u \tanh u = 1$, value iteration with the Boltzmann backup has three fixed points in a
decision process with two states and two actions.** Let $\beta \ne 0$ and $\gamma < 1$ with
$\gamma c > 1$. In the process with two states in which one action stays with reward $2c/\beta$
and the other moves to the other state with reward $0$, the operator
$$(TV)(s) = \frac{\sum_a q_V(s, a)\, e^{\beta q_V(s, a)}}{\sum_b e^{\beta q_V(s, b)}}, \qquad
q_V(s, a) = r(s, a) + \gamma V(s_a),$$
where $r(s, a)$ is the reward of action $a$ in state $s$ and $s_a$ the state it leads to, has
three distinct fixed points.

Source: derived here; that value iteration with this backup can have several fixed points is in
substance in K. Asadi and M. L. Littman, *An Alternative Softmax Operator for Reinforcement
Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017),
PMLR 70. -/
theorem exists_three_fixedPoints_two {β γ : ℝ} (hβ : β ≠ 0)
    (hγ : 1 < γ * boltzmannConstant) (hγ1 : γ < 1) :
    ∃ V₁ V₂ V₃ : Fin 2 → ℝ, V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      boltzmannBellman (stayOrMove 1 (2 * boltzmannConstant / β)) β γ V₁ = V₁ ∧
      boltzmannBellman (stayOrMove 1 (2 * boltzmannConstant / β)) β γ V₂ = V₂ ∧
      boltzmannBellman (stayOrMove 1 (2 * boltzmannConstant / β)) β γ V₃ = V₃ := by
  have hc := boltzmannConstant_pos
  have hγ0 : 0 ≤ γ := by
    by_contra h
    push Not at h
    nlinarith
  refine three_fixedPoints_aux hγ0 hγ1 ?_
  rw [Nat.cast_one, gain'_one, show β * (2 * boltzmannConstant / β) = 2 * boltzmannConstant by
    field_simp, slope_two_mul_boltzmannConstant]
  nlinarith

/-- **For $\beta \ne 0$, $0 < \gamma < 1$ and a natural number $n$ with $\log n > 2/\gamma$, value
iteration with the Boltzmann backup has three fixed points in a decision process with two states
and $n + 1$ actions.** In the process with two states in which action $0$ stays with reward
$(\log n)/\beta$ and each of the actions $1, \dots, n$ moves to the other state with reward $0$,
the operator
$$(TV)(s) = \frac{\sum_a q_V(s, a)\, e^{\beta q_V(s, a)}}{\sum_b e^{\beta q_V(s, b)}}, \qquad
q_V(s, a) = r(s, a) + \gamma V(s_a),$$
where $r(s, a)$ is the reward of action $a$ in state $s$ and $s_a$ the state it leads to, has
three distinct fixed points.

Source: derived here; that value iteration with this backup can have several fixed points is in
substance in K. Asadi and M. L. Littman, *An Alternative Softmax Operator for Reinforcement
Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017),
PMLR 70. -/
theorem exists_three_fixedPoints_of_lt_log {β γ : ℝ} {n : ℕ} (hβ : β ≠ 0) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hn : 2 / γ < Real.log n) :
    ∃ V₁ V₂ V₃ : Fin 2 → ℝ, V₁ ≠ V₂ ∧ V₁ ≠ V₃ ∧ V₂ ≠ V₃ ∧
      boltzmannBellman (stayOrMove n (Real.log n / β)) β γ V₁ = V₁ ∧
      boltzmannBellman (stayOrMove n (Real.log n / β)) β γ V₂ = V₂ ∧
      boltzmannBellman (stayOrMove n (Real.log n / β)) β γ V₃ = V₃ := by
  have hlog : 0 < Real.log n := lt_trans (div_pos two_pos hγ0) hn
  have hnpos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hlog
      exact absurd hlog (lt_irrefl 0)
    · exact_mod_cast h
  refine three_fixedPoints_aux hγ0.le hγ1 ?_
  have hβr : β * (Real.log n / β) = Real.log n := by field_simp
  rw [gain', hβr, exp_log hnpos]
  have h2 : 2 < γ * Real.log n := by
    rw [div_lt_iff₀ hγ0] at hn
    linarith
  rw [show (n : ℝ) * (n + n + n * Real.log n) / (n + n) ^ 2 = (2 + Real.log n) / 4 by
    field_simp; ring]
  nlinarith

end Cslib.Algorithms.Lean.MarkovDecision
