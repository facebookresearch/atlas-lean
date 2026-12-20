/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Tactic

/-!
# Returns to a set under a Foster–Lyapunov drift condition

Let `κ` be a Markov kernel on a measurable space `S`, read as the transition law of a Markov chain
`(S_n)`: `(κ ^ n) x` is the law of `S_n` for the chain started at `x`. Let `A ⊆ S` be measurable
and let `V : S → ℝ` be a nonnegative measurable function that decreases in mean by at least
`δ > 0` outside `A`:

`∫ V d(κ x) ≤ V x - δ` for every `x ∉ A`.

The kernel `κ` restricted to `Aᶜ` describes the chain killed when it enters `A`: for `x ∉ A`,
`((κ.restrict hA.compl) ^ k) x univ` is the probability that `S_1, …, S_k` all lie outside `A`,
that is, that the entrance time `τ_A = inf {n ≥ 1 : S_n ∈ A}` exceeds `k`.

## Main results

* `sum_pow_restrict_compl_apply_univ_le`: `E_x[min(τ_A, n)] = ∑_{k < n} P_x(τ_A > k) ≤ V x / δ`
  for `x ∉ A`, the Foster–Lyapunov bound on the mean entrance time.
* `mul_one_sub_pow_restrict_compl_le_pow_apply`: a first-passage bound. If the chain started in
  `A` is in `A` at each time `j ≤ m` with probability at least `c`, then the chain started at
  `x ∉ A` is in `A` at time `m` with probability at least `c · P_x(τ_A ≤ m)`.
* `ofReal_exp_le_pow_apply`: if one step from `A` stays in `A` with probability at least `q > 0`
  and leaves `A` only into a finite set `B`, then the chain started in `A` is in `A` at every
  time `n` with probability at least `exp(-((1 - q) / q) ∑_{y ∈ B} V y / δ)`, uniformly in `n`.
* `mul_one_sub_div_le_pow_apply`: if moreover `V > L > 0` outside `A`, and the chain started in
  `A` is in `A` at every time with probability at least `ε ≥ 0`, then the chain started at
  `x ∉ A` is in `A` at time `n` with probability at least `ε (1 - V x / (L + n δ))`.

## Implementation notes

The uniform bound needs no renewal theorem. Write `a_n` for the least probability, over starting
points in `A`, of being in `A` at time `n`, and `r_n` for the largest probability, over `y ∈ B`,
of staying outside `A` up to time `n`, capped at `1`. The first-step and first-passage
decompositions give `min_{j ≤ n + 1} a_j ≥ (1 - (1 - q) r_n) min_{j ≤ n} a_j`, so the minimum is
at least `∏_k (1 - (1 - q) r_k)`, and `∑_k r_k ≤ ∑_{y ∈ B} V y / δ` by the mean entrance-time
bound; each factor is at least `exp(-(1 - q) r_k / q)`. The bound for starting points outside
`A` is an induction on `n` with the function `x ↦ ε (1 - V x / (L + n δ))`, so it needs no
stopping times either.

## References

* S. Meyn, [*Representations and Foster–Lyapunov criteria for stability*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Courses/ECE555-2011/555media/Sept10-Representations.pdf),
  lecture notes, ECE 555, University of Florida (Fall 2008): Theorem 3.2 (Comparison Theorem),
  p. 14.
* P. J. Fitzsimmons, [*Foster–Liapunov criterion*](https://mathweb.ucsd.edu/~pfitz/downloads/courses/spring12/math280c/foster.pdf),
  Math 280C, Spring 2012: the Proposition (the Lyapunov function stopped at the entrance time is
  a supermartingale) and Theorem 1 (a drift criterion for recurrence), for countable chains.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.MarkovChain.LyapunovReturn

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {A : Set S}

/-- First-step decomposition of the `(n + 1)`-step kernel. -/
private lemma pow_succ_apply (κ : Kernel S S) (n : ℕ) (x : S) {s : Set S}
    (hs : MeasurableSet s) : (κ ^ (n + 1)) x s = ∫⁻ y, (κ ^ n) y s ∂(κ x) := by
  rw [pow_succ]
  exact Kernel.comp_apply' _ _ _ hs

private lemma pow_zero_apply (κ : Kernel S S) (x : S) (s : Set S) :
    (κ ^ 0) x s = Measure.dirac x s := by
  rw [pow_zero]
  rfl

/-- The probability of staying outside `A` for `k` steps. -/
private noncomputable abbrev stay (κ : Kernel S S) (hA : MeasurableSet A) (k : ℕ) (x : S) :
    ℝ≥0∞ :=
  ((κ.restrict hA.compl) ^ k) x Set.univ

private lemma stay_zero (hA : MeasurableSet A) (x : S) : stay κ hA 0 x = 1 := by
  rw [stay, pow_zero_apply, measure_univ]

private lemma stay_succ (hA : MeasurableSet A) (k : ℕ) (x : S) :
    stay κ hA (k + 1) x = ∫⁻ y in Aᶜ, stay κ hA k y ∂(κ x) := by
  simp only [stay]
  rw [pow_succ_apply _ _ _ MeasurableSet.univ, Kernel.restrict_apply]

private lemma measurable_stay (hA : MeasurableSet A) (k : ℕ) :
    Measurable (stay κ hA k) :=
  Kernel.measurable_coe _ MeasurableSet.univ

variable [IsMarkovKernel κ]

/-- **Powers of a Markov kernel are Markov kernels.** For a Markov kernel `κ` on `S` and every
`n`, the `n`-step kernel `κ ^ n` (the identity kernel for `n = 0`, and `κ ^ n ∘ₖ κ` for `n + 1`)
is a Markov kernel.

Source: derived here, by induction on `n`. -/
instance isMarkovKernel_pow (n : ℕ) : IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih =>
    rw [pow_succ]
    exact inferInstanceAs (IsMarkovKernel ((κ ^ n) ∘ₖ κ))

private lemma stay_le_one (hA : MeasurableSet A) (k : ℕ) (x : S) : stay κ hA k x ≤ 1 := by
  induction k generalizing x with
  | zero => rw [stay_zero]
  | succ k ih =>
    rw [stay_succ]
    calc ∫⁻ y in Aᶜ, stay κ hA k y ∂(κ x) ≤ ∫⁻ _ in Aᶜ, 1 ∂(κ x) :=
          lintegral_mono fun y => ih y
      _ = κ x Aᶜ := by rw [setLIntegral_const, one_mul]
      _ ≤ 1 := prob_le_one

omit [IsMarkovKernel κ] in
/-- The lower integral of `V` is the real integral, under the drift condition. -/
private lemma lintegral_ofReal_le {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x) {δ : ℝ} {x : S}
    (hdrift : Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ V x - δ) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂(κ x) ≤ ENNReal.ofReal (V x - δ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hdrift.1 (Filter.Eventually.of_forall hV0)]
  exact ENNReal.ofReal_le_ofReal hdrift.2

omit [IsMarkovKernel κ] in
/-- **Mean entrance time under a drift condition.** Let $\kappa$ be a kernel on $S$, let
$A \subseteq S$ be measurable, and let $V : S \to \mathbb R$ be nonnegative and measurable with
$\int V \, d\kappa(x) \le V(x) - \delta$ (and $V$ integrable against $\kappa(x)$) for every
$x \notin A$, where $\delta > 0$. Then for $x \notin A$ and every $n$,

$$\sum_{k < n} \kappa_{A^c}^k(x, S) \le V(x) / \delta,$$

where $\kappa_{A^c}$ is `κ.restrict hA.compl`, the kernel $\kappa$ restricted to $A^c$.

When $\kappa$ is a Markov kernel, the term of index $k$ is the probability that the chain started
at $x$ stays outside $A$ at times $1, \dots, k$, so the left side is $\mathbb E_x[\min(\tau_A, n)]$
for the entrance time $\tau_A$ into $A$.

Source: S. Meyn, *Representations and Foster–Lyapunov criteria for stability*, lecture notes,
ECE 555, University of Florida (Fall 2008), Theorem 3.2 (Comparison Theorem), p. 14, which is
stated there for chains on a countable state space and any stopping time; this is its case
$f = \delta$ and $g = 0$ outside $A$, with the stopping time $\min(\tau_A, n)$. Derived here: the
statement for a kernel on a measurable space, and its proof by induction on $n$. -/
theorem sum_pow_restrict_compl_apply_univ_le (hA : MeasurableSet A) {V : S → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ x ∉ A, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ V x - δ) (n : ℕ) {x : S}
    (hx : x ∉ A) :
    ∑ k ∈ Finset.range n, ((κ.restrict hA.compl) ^ k) x Set.univ ≤ ENNReal.ofReal (V x / δ) := by
  change ∑ k ∈ Finset.range n, stay κ hA k x ≤ _
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', stay_zero]
    simp_rw [stay_succ]
    rw [← lintegral_finsetSum _ fun k _ => measurable_stay hA k]
    have hVδm : Measurable fun y => ENNReal.ofReal (V y / δ) := (hVm.div_const δ).ennreal_ofReal
    calc ∫⁻ y in Aᶜ, ∑ k ∈ Finset.range n, stay κ hA k y ∂(κ x) + 1
        ≤ ∫⁻ y in Aᶜ, ENNReal.ofReal (V y / δ) ∂(κ x) + 1 :=
          add_le_add_left (setLIntegral_mono hVδm fun y hy => ih hy) 1
      _ ≤ ∫⁻ y, ENNReal.ofReal (V y) * (ENNReal.ofReal δ)⁻¹ ∂(κ x) + 1 := by
          refine add_le_add_left ((setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)) 1
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_div_of_pos hδ, div_eq_mul_inv]
      _ = (∫⁻ y, ENNReal.ofReal (V y) ∂(κ x)) / ENNReal.ofReal δ + 1 := by
          rw [lintegral_mul_const _ hVm.ennreal_ofReal, div_eq_mul_inv]
      _ ≤ ENNReal.ofReal (V x - δ) / ENNReal.ofReal δ + 1 := by
          gcongr
          exact lintegral_ofReal_le hV0 (hdrift x hx)
      _ = ENNReal.ofReal (V x / δ) := by
          rw [← ENNReal.ofReal_div_of_pos hδ, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (div_nonneg ?_ hδ.le) zero_le_one]
          · congr 1
            field_simp
            ring
          · have := (hdrift x hx).2
            have h0 : 0 ≤ ∫ y, V y ∂(κ x) := integral_nonneg hV0
            linarith

/-- The step of the first-passage bound, at any starting point. -/
private lemma step_bound (hA : MeasurableSet A) {c : ℝ≥0∞} {m : ℕ}
    (hc : ∀ u ∈ A, c ≤ (κ ^ m) u A)
    (hout : ∀ y ∉ A, c * (1 - stay κ hA m y) ≤ (κ ^ m) y A) (x : S) :
    c * (1 - ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x)) ≤ (κ ^ (m + 1)) x A := by
  have hmeas : Measurable fun y => (κ ^ m) y A := Kernel.measurable_coe _ hA
  have hI : ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x) ≤ κ x Aᶜ := by
    calc ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x) ≤ ∫⁻ _ in Aᶜ, 1 ∂(κ x) :=
          lintegral_mono fun y => stay_le_one hA m y
      _ = κ x Aᶜ := by rw [setLIntegral_const, one_mul]
  have hfin : ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x) ≠ ∞ :=
    (hI.trans_lt (measure_lt_top _ _)).ne
  have h1 : 1 - ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x) =
      κ x A + (κ x Aᶜ - ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x)) := by
    rw [← (ENNReal.cancel_of_ne hfin).add_tsub_assoc_of_le hI, measure_add_measure_compl hA,
      measure_univ]
  have h2 : ∫⁻ y in Aᶜ, (1 - stay κ hA m y) ∂(κ x) =
      κ x Aᶜ - ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x) := by
    rw [lintegral_sub (measurable_stay hA m) hfin
      (Filter.Eventually.of_forall fun y => stay_le_one hA m y), setLIntegral_const, one_mul]
  have h3 : ∫⁻ y in Aᶜ, c * (1 - stay κ hA m y) ∂(κ x) =
      c * ∫⁻ y in Aᶜ, (1 - stay κ hA m y) ∂(κ x) :=
    lintegral_const_mul _ (measurable_const.sub (measurable_stay hA m))
  conv_rhs => rw [pow_succ_apply _ _ _ hA, ← lintegral_add_compl _ hA]
  calc c * (1 - ∫⁻ y in Aᶜ, stay κ hA m y ∂(κ x))
      = ∫⁻ _ in A, c ∂(κ x) + ∫⁻ y in Aᶜ, c * (1 - stay κ hA m y) ∂(κ x) := by
        rw [h1, h3, h2, setLIntegral_const, mul_add, mul_comm]
    _ ≤ ∫⁻ y in A, (κ ^ m) y A ∂(κ x) + ∫⁻ y in Aᶜ, (κ ^ m) y A ∂(κ x) :=
        add_le_add (setLIntegral_mono hmeas fun y hy => hc y hy)
          (setLIntegral_mono hmeas fun y hy => hout y hy)

/-- **A first-passage bound.** Let $\kappa$ be a Markov kernel on $S$ and let $A \subseteq S$ be
measurable. If the chain started anywhere in $A$ is in $A$ at each time $j \le m$ with
probability at least $c$, then the chain started at $x \notin A$ is in $A$ at time $m$ with
probability at least $c (1 - P_x(\tau_A > m))$, where $P_x(\tau_A > m) = \kappa_{A^c}^m(x, S)$,
with $\kappa_{A^c}$ the kernel `κ.restrict hA.compl`, is the probability of staying outside $A$
at times $1, \dots, m$.

Source: derived here, by the first-passage decomposition at the entrance time into $A$, written
as an induction on $m$. -/
theorem mul_one_sub_pow_restrict_compl_le_pow_apply (hA : MeasurableSet A) {c : ℝ≥0∞} {m : ℕ}
    (hc : ∀ j ≤ m, ∀ u ∈ A, c ≤ (κ ^ j) u A) {x : S} (hx : x ∉ A) :
    c * (1 - ((κ.restrict hA.compl) ^ m) x Set.univ) ≤ (κ ^ m) x A := by
  change c * (1 - stay κ hA m x) ≤ _
  induction m generalizing x with
  | zero => simp [stay_zero]
  | succ m ih =>
    rw [stay_succ]
    exact step_bound hA (hc m (Nat.le_succ m))
      (fun y hy => ih (fun j hj => hc j (hj.trans (Nat.le_succ m))) hy) x

/-- For `y ∈ B` outside `A`, staying outside `A` has probability at most the capped sum. -/
private lemma stay_le_min_sum (hA : MeasurableSet A) {B : Finset S} (k : ℕ) {y : S}
    (hy : y ∈ B) : stay κ hA k y ≤ min 1 (∑ z ∈ B, stay κ hA k z) :=
  le_min (stay_le_one hA k y) (Finset.single_le_sum (fun _ _ => zero_le) hy)

/-- `exp (-y / q) ≤ 1 - y` for `0 ≤ y ≤ 1 - q` and `q > 0`. -/
private lemma exp_neg_div_le_one_sub {q y : ℝ} (hq : 0 < q) (hy0 : 0 ≤ y) (hy : y ≤ 1 - q) :
    Real.exp (-y / q) ≤ 1 - y := by
  have h1 : 0 < 1 - y := by linarith
  have hlog : 1 - (1 - y)⁻¹ ≤ Real.log (1 - y) := Real.one_sub_inv_le_log_of_pos h1
  have h2 : -y / q ≤ 1 - (1 - y)⁻¹ := by
    have : -y / q ≤ -y / (1 - y) := by
      rw [div_le_div_iff₀ hq h1]
      nlinarith
    calc -y / q ≤ -y / (1 - y) := this
      _ = 1 - (1 - y)⁻¹ := by field_simp; ring
  calc Real.exp (-y / q) ≤ Real.exp (Real.log (1 - y)) := Real.exp_le_exp.2 (h2.trans hlog)
    _ = 1 - y := Real.exp_log h1

/-- **Uniform returns under a drift condition.** Let $\kappa$ be a Markov kernel on $S$, let
$A \subseteq S$ be measurable, and let $V : S \to \mathbb R$ be nonnegative and measurable with
$\int V \, d\kappa(x) \le V(x) - \delta$ (and $V$ integrable against $\kappa(x)$) for every
$x \notin A$, where $\delta > 0$. Suppose that one step from any $u \in A$ lands in $A$ with
probability at least $q$, with $0 < q \le 1$, and almost surely lands in $A$ or in a finite set
$B$ disjoint from $A$. Then for every time $n$ and every $u \in A$,

$$\exp\Bigl(-\frac{1 - q}{q} \sum_{y \in B} \frac{V(y)}{\delta}\Bigr) \le \kappa^n(u, A),$$

so the chain started in $A$ is in $A$ at every time with probability bounded below uniformly.

Source: derived here. The bound is proved without a renewal theorem, from the mean entrance-time
bound `sum_pow_restrict_compl_apply_univ_le` and the first-passage bound
`mul_one_sub_pow_restrict_compl_le_pow_apply`. -/
theorem ofReal_exp_le_pow_apply (hA : MeasurableSet A) {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : Measurable V) {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ x ∉ A, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ V x - δ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hq : ∀ u ∈ A, ENNReal.ofReal q ≤ κ u A) {B : Finset S}
    (hB : ∀ y ∈ B, y ∉ A) (hjump : ∀ u ∈ A, ∀ᵐ y ∂(κ u), y ∉ A → y ∈ B) (n : ℕ) {u : S}
    (hu : u ∈ A) :
    ENNReal.ofReal (Real.exp (-((1 - q) / q * ∑ y ∈ B, V y / δ))) ≤ (κ ^ n) u A := by
  set ρ : ℕ → ℝ := fun k => (min 1 (∑ z ∈ B, stay κ hA k z)).toReal with hρ
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => ENNReal.toReal_nonneg
  have hρ1 : ∀ k, ρ k ≤ 1 := fun k => by
    simp only [hρ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  set P : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (1 - (1 - q) * ρ k) with hP
  have hfac0 : ∀ k, 0 ≤ 1 - (1 - q) * ρ k := fun k => by nlinarith [hρ0 k, hρ1 k]
  have hfac1 : ∀ k, 1 - (1 - q) * ρ k ≤ 1 := fun k => by nlinarith [hρ0 k]
  have hP0 : ∀ n, 0 ≤ P n := fun n => Finset.prod_nonneg fun k _ => hfac0 k
  have hPanti : Antitone P := antitone_nat_of_succ_le fun n => by
    simp only [hP, Finset.prod_range_succ]
    exact mul_le_of_le_one_right (hP0 n) (hfac1 n)
  -- The integral of the stay probability over `Aᶜ` from a point of `A`.
  have hI : ∀ k, ∀ u ∈ A, ∫⁻ y in Aᶜ, stay κ hA k y ∂(κ u) ≤
      ENNReal.ofReal ((1 - q) * ρ k) := by
    intro k u hu
    have hmin_ne : min 1 (∑ z ∈ B, stay κ hA k z) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    calc ∫⁻ y in Aᶜ, stay κ hA k y ∂(κ u)
        ≤ ∫⁻ _ in Aᶜ, min 1 (∑ z ∈ B, stay κ hA k z) ∂(κ u) := by
          refine setLIntegral_mono_ae' hA.compl ((hjump u hu).mono fun y hy hyA => ?_)
          exact stay_le_min_sum hA k (hy hyA)
      _ = min 1 (∑ z ∈ B, stay κ hA k z) * κ u Aᶜ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (ρ k) * ENNReal.ofReal (1 - q) := by
          gcongr
          · rw [hρ, ENNReal.ofReal_toReal hmin_ne]
          · rw [prob_compl_eq_one_sub hA, ENNReal.ofReal_sub _ hq0.le, ENNReal.ofReal_one]
            exact tsub_le_tsub_left (hq u hu) 1
      _ = ENNReal.ofReal ((1 - q) * ρ k) := by
          rw [← ENNReal.ofReal_mul (hρ0 k), mul_comm]
  -- The main induction.
  have hmain : ∀ n, ∀ u ∈ A, ENNReal.ofReal (P n) ≤ (κ ^ n) u A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu
      rcases n with _ | n
      · rw [pow_zero_apply, Measure.dirac_apply' _ hA, Set.indicator_of_mem hu]
        simp [hP]
      · have hc : ∀ j ≤ n, ∀ u' ∈ A, ENNReal.ofReal (P n) ≤ (κ ^ j) u' A := fun j hj u' hu' =>
          (ENNReal.ofReal_le_ofReal (hPanti hj)).trans (ih j (Nat.lt_succ_of_le hj) u' hu')
        have hstep := step_bound hA (hc n le_rfl)
          (fun y hy => mul_one_sub_pow_restrict_compl_le_pow_apply hA hc hy) u
        refine le_trans ?_ hstep
        calc ENNReal.ofReal (P (n + 1))
            = ENNReal.ofReal (P n) * (1 - ENNReal.ofReal ((1 - q) * ρ n)) := by
              rw [ENNReal.ofReal_one.symm, ← ENNReal.ofReal_sub _ (by nlinarith [hρ0 n]),
                ← ENNReal.ofReal_mul (hP0 n)]
              simp [hP, Finset.prod_range_succ]
          _ ≤ ENNReal.ofReal (P n) * (1 - ∫⁻ y in Aᶜ, stay κ hA n y ∂(κ u)) := by
              gcongr
              exact hI n u hu
  -- The product is bounded below by the exponential.
  have hsum : ∑ k ∈ Finset.range n, ρ k ≤ ∑ y ∈ B, V y / δ := by
    calc ∑ k ∈ Finset.range n, ρ k
        ≤ ∑ k ∈ Finset.range n, ∑ z ∈ B, (stay κ hA k z).toReal := by
          gcongr with k hk
          have hne : ∀ z ∈ B, stay κ hA k z ≠ ∞ := fun z _ =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (stay_le_one hA k z)
          rw [← ENNReal.toReal_sum hne]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hne) (min_le_right _ _)
      _ = ∑ z ∈ B, (∑ k ∈ Finset.range n, stay κ hA k z).toReal := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [ENNReal.toReal_sum fun k _ =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (stay_le_one hA k z)]
      _ ≤ ∑ z ∈ B, V z / δ := by
          gcongr with z hz
          exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (hV0 z) hδ.le)
            (sum_pow_restrict_compl_apply_univ_le hA hV0 hVm hδ hdrift n (hB z hz))
  have hexp : Real.exp (-((1 - q) / q * ∑ y ∈ B, V y / δ)) ≤ P n := by
    calc Real.exp (-((1 - q) / q * ∑ y ∈ B, V y / δ))
        ≤ Real.exp (-((1 - q) / q * ∑ k ∈ Finset.range n, ρ k)) := by
          gcongr
      _ = ∏ k ∈ Finset.range n, Real.exp (-((1 - q) * ρ k) / q) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ ≤ P n := by
          refine Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
          exact exp_neg_div_le_one_sub hq0 (by nlinarith [hρ0 k]) (by nlinarith [hρ1 k])
  exact (ENNReal.ofReal_le_ofReal hexp).trans (hmain n u hu)

/-- **Entering a set from outside under a drift condition.** Let $\kappa$ be a Markov kernel on
$S$, let $A \subseteq S$ be measurable, and let $V : S \to \mathbb R$ be nonnegative with
$\int V \, d\kappa(x) \le V(x) - \delta$ (and $V$ integrable against $\kappa(x)$) for every
$x \notin A$, where $\delta > 0$, and with $V(x) > L$ for every $x \notin A$, where $L > 0$. If
the chain started anywhere in $A$ is in $A$ at every time with probability at least
$\varepsilon \ge 0$, then for $x \notin A$ and every $n$,

$$\varepsilon \Bigl(1 - \frac{V(x)}{L + n \delta}\Bigr) \le P_x(S_n \in A) = \kappa^n(x, A).$$

Source: derived here, by induction on $n$. The bound has the form of the second part of Lemma 2
of S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014) 2249–2291,
PMC4153982 (not read; unverified), which is stated there for their genome-size chain, with $V = \log$ and
$A = \{s \le \tilde s\}$. -/
theorem mul_one_sub_div_le_pow_apply (hA : MeasurableSet A) {V : S → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {δ : ℝ} (hδ : 0 < δ)
    (hdrift : ∀ x ∉ A, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ V x - δ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ n, ∀ u ∈ A, ENNReal.ofReal ε ≤ (κ ^ n) u A) {L : ℝ} (hL : 0 < L)
    (hVL : ∀ x ∉ A, L < V x) (n : ℕ) {x : S} (hx : x ∉ A) :
    ε * (1 - V x / (L + n * δ)) ≤ ((κ ^ n) x A).toReal := by
  induction n generalizing x with
  | zero =>
    have h1 : 1 < V x / L := (one_lt_div hL).2 (hVL x hx)
    have : ε * (1 - V x / (L + (0 : ℕ) * δ)) ≤ 0 := by
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hε0 (by linarith)
    exact this.trans ENNReal.toReal_nonneg
  | succ n ih =>
    set c : ℝ := L + n * δ with hc
    have hcpos : 0 < c := by positivity
    by_cases hbig : c + δ < V x
    · have : ε * (1 - V x / (L + ((n + 1 : ℕ) : ℝ) * δ)) ≤ 0 := by
        have h1 : 1 < V x / (L + ((n + 1 : ℕ) : ℝ) * δ) := by
          rw [one_lt_div (by positivity)]
          push_cast
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hε0 (by linarith)
      exact this.trans ENNReal.toReal_nonneg
    push Not at hbig
    have hfin : ∀ y, (κ ^ n) y A ≠ ∞ := fun y => measure_ne_top _ _
    have hmeas : Measurable fun y => ((κ ^ n) y A).toReal :=
      (Kernel.measurable_coe _ hA).ennreal_toReal
    have hint_p : Integrable (fun y => ((κ ^ n) y A).toReal) (κ x) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hVint := (hdrift x hx).1
    have hint_g : Integrable (fun y => ε * (1 - V y / c)) (κ x) :=
      ((integrable_const 1).sub (hVint.div_const c)).const_mul ε
    have hpoint : ∀ y, ε * (1 - V y / c) ≤ ((κ ^ n) y A).toReal := by
      intro y
      by_cases hy : y ∈ A
      · have h1 : ε ≤ ((κ ^ n) y A).toReal :=
          ENNReal.ofReal_le_iff_le_toReal (hfin y) |>.1 (hε n y hy)
        have h2 : ε * (1 - V y / c) ≤ ε := by
          have : 0 ≤ V y / c := div_nonneg (hV0 y) hcpos.le
          nlinarith
        linarith
      · exact ih hy
    have hrepr : ((κ ^ (n + 1)) x A).toReal = ∫ y, ((κ ^ n) y A).toReal ∂(κ x) := by
      rw [pow_succ_apply _ _ _ hA, integral_toReal (Kernel.measurable_coe _ hA).aemeasurable
        (Filter.Eventually.of_forall fun y => (hfin y).lt_top)]
    have hint_eq : ∫ y, ε * (1 - V y / c) ∂(κ x) = ε * (1 - (∫ y, V y ∂(κ x)) / c) := by
      rw [integral_const_mul, integral_sub (integrable_const 1) (hVint.div_const c),
        integral_const, integral_div]
      simp
    have hdr := (hdrift x hx).2
    calc ε * (1 - V x / (L + ((n + 1 : ℕ) : ℝ) * δ)) = ε * (1 - V x / (c + δ)) := by
          rw [hc]
          push_cast
          ring_nf
      _ ≤ ε * (1 - (V x - δ) / c) := by
          refine mul_le_mul_of_nonneg_left ?_ hε0
          have hcδ : 0 < c + δ := by linarith
          rw [sub_le_sub_iff_left, div_le_div_iff₀ hcpos hcδ]
          nlinarith
      _ ≤ ε * (1 - (∫ y, V y ∂(κ x)) / c) := by
          refine mul_le_mul_of_nonneg_left ?_ hε0
          rw [sub_le_sub_iff_left]
          exact div_le_div_of_nonneg_right hdr hcpos.le
      _ = ∫ y, ε * (1 - V y / c) ∂(κ x) := hint_eq.symm
      _ ≤ ∫ y, ((κ ^ n) y A).toReal ∂(κ x) := integral_mono hint_g hint_p hpoint
      _ = ((κ ^ (n + 1)) x A).toReal := hrepr.symm

end MathlibExt.Probability.MarkovChain.LyapunovReturn
