/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.KhintchineInequality
import MathlibExt.Complexity.IndependentCopySymmetrization
import MathlibExt.Analysis.MonotonePowerSumInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Moments of sums of independent random variables

The mean of $n$ independent samples with a common mean and a common finite variance has a
root-mean-square error of order $1/\sqrt n$. Rewards and importance weights are often heavy-tailed,
so that only some of their moments are finite. How large are the higher moments of a sum of
independent random variables, and of the error of a mean?

Below $X_1, \dots, X_n$ are independent real random variables on a probability space and
$S = \sum_j X_j$; the constants depend only on the order $p$ of the moment.

* `nonnegative_sums`: for nonnegative $Y_j$ with finite moments of order $q \ge 1$ and
  $W = \sum_j Y_j$, $\max(\sum_j \mathbb E[Y_j^q], (\mathbb E W)^q) \le \mathbb E[W^q]$; for
  independent $Y_j$, $\mathbb E[W^q] \le \sum_j \mathbb E[Y_j^q] + (\mathbb E W)^q$ when $q \le 2$,
  and $\mathbb E[W^q] \le \max(2A, (2B)^q)$ with $A = 2^{q-2}\sum_j \mathbb E[Y_j^q]$ and
  $B = 2^{q-2}\,\mathbb E W$ when $q \ge 2$.
* `square_function`: for every $p \ge 1$ there are constants $c, C > 0$ such that for independent
  centred $X_j$ with finite moments of order $p$, $c\,\mathbb E[(\sum_j X_j^2)^{p/2}]$ is at most
  $\mathbb E|S|^p$, which is at most $C\,\mathbb E[(\sum_j X_j^2)^{p/2}]$.
* `moments_and_variances`: for every $p \ge 2$ there are constants $k, K > 0$ such that for the same
  variables, with $T = \sum_j \mathbb E|X_j|^p$ and $U = \sum_j \mathbb E X_j^2$,
  $k \max(T, U^{p/2}) \le \mathbb E|S|^p \le K (T + U^{p/2})$.
* `sample_mean`: for every $p \ge 2$ there is a constant $L > 0$ such that for the same variables,
  if $\mathbb E|X_j|^p \le M$ and $\mathbb E X_j^2 \le V$ for every $j$, the mean
  $\bar X = S/n$ satisfies $\mathbb E|\bar X|^p \le L(n^{1-p} M + n^{-p/2} V^{p/2})$,
  $\mathbb E|\bar X|^p \le 2L n^{-p/2} M$ and $P(|\bar X| \ge t) \le 2LM/(\sqrt n\, t)^p$ for
  every $t > 0$.

**Reading.** For independent centred variables whose moments of order $p \ge 2$ are at most $M$, the
$p$-th moment of the mean of $n \ge 1$ of them is at most $2L M n^{-p/2}$: the error is of order
$1/\sqrt n$ in the norm of $L^p$, with a constant that depends on $p$. Its tail at $t > 0$ is then
at most $2LM/(\sqrt n\, t)^p$, polynomial of degree $p$ in $1/(\sqrt n\, t)$. The constants are
given by existence statements and are not explicit.

**Not claimed:** the best constants, the last two results for $1 \le p < 2$, or dependent
variables.

## References

* https://en.wikipedia.org/wiki/Khintchine_inequality (not read; unverified).
* A. Khintchine, *Über dyadische Brüche*, Mathematische Zeitschrift 18 (1923), 109–116.
* J. Marcinkiewicz and A. Zygmund, *Sur les fonctions indépendantes*, Fundamenta Mathematicae 29
  (1937), 60–90, Section 8, Théorème 13, equation (8.1), p. 87, with its proof, pp. 87–89.
* H. P. Rosenthal, *On the subspaces of $L^p$ ($p > 2$) spanned by sequences of independent random
  variables*, Israel Journal of Mathematics 8 (1970), 273–303 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.MomentsOfSums

open MeasureTheory ProbabilityTheory Finset Real


/-! ### Sums of nonnegative variables -/

-- `t^a ≤ 1 + t^b` for `t ≥ 0` and `0 ≤ a ≤ b`.
private theorem rpow_le_one_add_rpow {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    t ^ a ≤ 1 + t ^ b := by
  rcases le_or_gt t 1 with h | h
  · have := Real.rpow_le_one ht h ha
    linarith [Real.rpow_nonneg ht b]
  · have := Real.rpow_le_rpow_of_exponent_le h.le hab
    linarith

-- `(a + b)^r ≤ 2^(r - 1) (a^r + b^r)` for `a, b ≥ 0` and `r ≥ 1`.
private theorem add_rpow_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hr

-- If `m ≤ A + B m^((q - 1)/q)` with `m, A, B ≥ 0` and `q ≥ 1`, then `m ≤ max (2A) ((2B)^q)`.
private theorem le_max_of_le_add {m A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : 1 ≤ q) (h : m ≤ A + B * m ^ ((q - 1) / q)) : m ≤ max (2 * A) ((2 * B) ^ q) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hc
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) h1
  have hq0 : 0 < q := by linarith
  have h3 : 2 * B < m ^ (1 / q) := by
    have := Real.rpow_lt_rpow (by positivity) h2 (by positivity : 0 < 1 / q)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at this
  have h4 : m ^ (1 / q) * m ^ ((q - 1) / q) = m := by
    rw [← Real.rpow_add hm0, show 1 / q + (q - 1) / q = 1 by field_simp; ring, Real.rpow_one]
  have hp : 0 < m ^ ((q - 1) / q) := Real.rpow_pos_of_pos hm0 _
  have h5 : 2 * (B * m ^ ((q - 1) / q)) < m := by nlinarith
  linarith

/-- **For a real $q \ge 1$ and nonnegative measurable random variables $Y_1, \dots, Y_n$ with finite
moments of order $q$ on a probability space and $W = \sum_j Y_j$,
$\max(\sum_j \mathbb E[Y_j^q], (\mathbb E W)^q) \le \mathbb E[W^q]$; if the $Y_j$ are moreover
independent, then $\mathbb E[W^q] \le \sum_j \mathbb E[Y_j^q] + (\mathbb E W)^q$ for $q \le 2$, and
$\mathbb E[W^q] \le \max(2A, (2B)^q)$ with $A = 2^{q-2}\sum_j \mathbb E[Y_j^q]$ and
$B = 2^{q-2}\,\mathbb E W$ for $q \ge 2$.** Let $q \ge 1$ be real, let $Y_1, \dots, Y_n$ be
measurable random variables on a probability space with $Y_j \ge 0$ and $\mathbb E[Y_j^q] < \infty$
for every $j$, and let $W = \sum_j Y_j$. Then:

1. $\max(\sum_j \mathbb E[Y_j^q], (\mathbb E W)^q) \le \mathbb E[W^q]$;
2. if $Y_1, \dots, Y_n$ are mutually independent and $q \le 2$, then
   $\mathbb E[W^q] \le \sum_j \mathbb E[Y_j^q] + (\mathbb E W)^q$;
3. if $Y_1, \dots, Y_n$ are mutually independent and $q \ge 2$, then
   $\mathbb E[W^q] \le \max(2A, (2B)^q)$ with $A = 2^{q-2}\sum_j \mathbb E[Y_j^q]$ and
   $B = 2^{q-2}\,\mathbb E W$.

Source: for independent variables, a bound of $\mathbb E[W^q]$ by a constant times $\max(\sum_j
\mathbb E[Y_j^q], (\mathbb E W)^q)$ is in H. P. Rosenthal, *On the subspaces of $L^p$ ($p > 2$)
spanned by sequences of independent random variables*, Israel Journal of Mathematics 8 (1970),
273–303 (not read; unverified). Derived here, with their proofs: item 1, and items 2 and 3 with
these constants. -/
theorem nonnegative_sums {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Y : Fin n → Ω → ℝ} {q : ℝ} (hq : 1 ≤ q) (hY : ∀ j, Measurable (Y j))
    (hnn : ∀ j ω, 0 ≤ Y j ω) (hmem : ∀ j, MemLp (Y j) (ENNReal.ofReal q) μ) :
    max (∑ j, ∫ ω, Y j ω ^ q ∂μ) ((∫ ω, ∑ j, Y j ω ∂μ) ^ q) ≤
        ∫ ω, (∑ j, Y j ω) ^ q ∂μ ∧
      (iIndepFun Y μ → q ≤ 2 →
        ∫ ω, (∑ j, Y j ω) ^ q ∂μ ≤ ∑ j, ∫ ω, Y j ω ^ q ∂μ + (∫ ω, ∑ j, Y j ω ∂μ) ^ q) ∧
      (iIndepFun Y μ → 2 ≤ q →
        ∫ ω, (∑ j, Y j ω) ^ q ∂μ ≤ max (2 * (2 ^ (q - 2) * ∑ j, ∫ ω, Y j ω ^ q ∂μ))
          ((2 * (2 ^ (q - 2) * ∫ ω, ∑ j, Y j ω ∂μ)) ^ q)) := by
  have hq0 : 0 < q := by linarith
  set S : Ω → ℝ := fun ω => ∑ j, Y j ω with hSdef
  have hSnn : ∀ ω, 0 ≤ S ω := fun ω => sum_nonneg fun j _ => hnn j ω
  have hSm : Measurable S := Finset.measurable_sum _ fun j _ => hY j
  have h1q : (1 : ENNReal) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hint1 : ∀ j, Integrable (Y j) μ := fun j => (hmem j).integrable h1q
  have hpow : ∀ (f : Ω → ℝ), (∀ ω, 0 ≤ f ω) → MemLp f (ENNReal.ofReal q) μ →
      Integrable (fun ω => f ω ^ q) μ := fun f hf hfm => by
    have := hfm.integrable_norm_rpow'
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _), ENNReal.toReal_ofReal hq0.le] using this
  have hYq : ∀ j, Integrable (fun ω => Y j ω ^ q) μ := fun j => hpow _ (hnn j) (hmem j)
  have hSmem : MemLp S (ENNReal.ofReal q) μ := memLp_finsetSum _ fun j _ => hmem j
  have hSq : Integrable (fun ω => S ω ^ q) μ := hpow S hSnn hSmem
  have hS1 : Integrable S μ := integrable_finsetSum _ fun j _ => hint1 j
  -- the lower bounds
  have hlow1 : ∑ j, ∫ ω, Y j ω ^ q ∂μ ≤ ∫ ω, S ω ^ q ∂μ := by
    rw [← integral_finsetSum _ fun j _ => hYq j]
    exact integral_mono (integrable_finsetSum _ fun j _ => hYq j) hSq fun ω =>
      MetaMathlibExt.Real.sum_rpow_le_rpow_sum _ _ (fun j _ => hnn j ω) hq
  have hlow2 : (∫ ω, S ω ∂μ) ^ q ≤ ∫ ω, S ω ^ q ∂μ :=
    (convexOn_rpow hq).map_integral_le (continuousOn_id.rpow_const fun x _ => Or.inr hq0.le)
      isClosed_Ici (Filter.Eventually.of_forall hSnn) hS1 hSq
  -- the sum without one term
  set R : Fin n → Ω → ℝ := fun k ω => ∑ j ∈ univ.erase k, Y j ω with hRdef
  have hSR : ∀ k ω, S ω = Y k ω + R k ω := fun k ω =>
    (add_sum_erase _ (fun j => Y j ω) (mem_univ k)).symm
  have hRnn : ∀ k ω, 0 ≤ R k ω := fun k ω => sum_nonneg fun j _ => hnn j ω
  have hRm : ∀ k, Measurable (R k) := fun k => Finset.measurable_sum _ fun j _ => hY j
  have hYS : ∀ k ω, Y k ω ≤ S ω := fun k ω => by linarith [hSR k ω, hRnn k ω]
  have hRS : ∀ k ω, R k ω ≤ S ω := fun k ω => by linarith [hSR k ω, hnn k ω]
  have hq1 : 0 ≤ q - 1 := by linarith
  -- `S^q` is the sum of the terms `Y_k S^(q - 1)`
  have hsplit : ∀ ω, S ω ^ q = ∑ k, Y k ω * S ω ^ (q - 1) := fun ω => by
    rw [← sum_mul, show q = 1 + (q - 1) by ring, Real.rpow_add' (hSnn ω) (by linarith),
      Real.rpow_one, show 1 + (q - 1) - 1 = q - 1 by ring]
  have hYpow : ∀ k ω, Y k ω * Y k ω ^ (q - 1) = Y k ω ^ q := fun k ω => by
    rw [show q = 1 + (q - 1) by ring, Real.rpow_add' (hnn k ω) (by linarith), Real.rpow_one,
      show 1 + (q - 1) - 1 = q - 1 by ring]
  have hYSle : ∀ k ω, Y k ω * S ω ^ (q - 1) ≤ S ω ^ q := fun k ω => by
    rw [hsplit ω]
    exact single_le_sum (f := fun j => Y j ω * S ω ^ (q - 1))
      (fun j _ => mul_nonneg (hnn j ω) (Real.rpow_nonneg (hSnn ω) _)) (mem_univ k)
  have hYRle : ∀ k ω, Y k ω * R k ω ^ (q - 1) ≤ Y k ω * S ω ^ (q - 1) := fun k ω =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hRnn k ω) (hRS k ω) hq1) (hnn k ω)
  have hintYS : ∀ k, Integrable (fun ω => Y k ω * S ω ^ (q - 1)) μ := fun k =>
    hSq.mono' (((hY k).mul (hSm.pow_const _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn k ω)
          (Real.rpow_nonneg (hSnn ω) _))]
        exact hYSle k ω)
  have hintYR : ∀ k, Integrable (fun ω => Y k ω * R k ω ^ (q - 1)) μ := fun k =>
    (hintYS k).mono' (((hY k).mul ((hRm k).pow_const _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn k ω)
          (Real.rpow_nonneg (hRnn k ω) _))]
        exact hYRle k ω)
  have hint1S : Integrable (fun ω => 1 + S ω ^ q) μ := (integrable_const 1).add hSq
  have hintR : ∀ k, Integrable (fun ω => R k ω ^ (q - 1)) μ := fun k =>
    hint1S.mono' (((hRm k).pow_const _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hRnn k ω) _)]
        have h1 := rpow_le_one_add_rpow (b := q) (hRnn k ω) hq1 (by linarith)
        have h2 := Real.rpow_le_rpow (hRnn k ω) (hRS k ω) hq0.le
        linarith)
  have hintS1 : Integrable (fun ω => S ω ^ (q - 1)) μ :=
    hint1S.mono' ((hSm.pow_const _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hSnn ω) _)]
        exact rpow_le_one_add_rpow (b := q) (hSnn ω) hq1 (by linarith))
  have hintR1 : ∀ k, Integrable (R k) μ := fun k => integrable_finsetSum _ fun j _ => hint1 j
  have hSsum : ∫ ω, S ω ^ q ∂μ = ∑ k, ∫ ω, Y k ω * S ω ^ (q - 1) ∂μ := by
    rw [← integral_finsetSum _ fun k _ => hintYS k]
    exact integral_congr_ae (Filter.Eventually.of_forall hsplit)
  have hS1sum : ∫ ω, S ω ∂μ = ∑ k, ∫ ω, Y k ω ∂μ := integral_finsetSum _ fun k _ => hint1 k
  have hSint0 : 0 ≤ ∫ ω, S ω ∂μ := integral_nonneg hSnn
  -- independence of one term and the sum of the others
  have hfac : iIndepFun Y μ → ∀ k,
      ∫ ω, Y k ω * R k ω ^ (q - 1) ∂μ = (∫ ω, Y k ω ∂μ) * ∫ ω, R k ω ^ (q - 1) ∂μ := by
    intro hind k
    have h := hind.indepFun_finsetSum_of_notMem hY (s := univ.erase k) (i := k)
      (Finset.notMem_erase k univ)
    have hR : (∑ j ∈ univ.erase k, Y j) = R k := by
      funext ω
      simp [hRdef, Finset.sum_apply]
    rw [hR] at h
    have h2 := (h.comp (measurable_id.pow_const (q - 1)) measurable_id).symm
    exact h2.integral_fun_mul_eq_mul_integral (hY k).aestronglyMeasurable
      ((hRm k).pow_const _).aestronglyMeasurable
  have hSS : (∫ ω, S ω ∂μ) * (∫ ω, S ω ∂μ) ^ (q - 1) = (∫ ω, S ω ∂μ) ^ q := by
    rw [show q = 1 + (q - 1) by ring, Real.rpow_add' hSint0 (by linarith), Real.rpow_one,
      show 1 + (q - 1) - 1 = q - 1 by ring]
  refine ⟨max_le hlow1 hlow2, fun hind hq2 => ?_, fun hind hq2 => ?_⟩
  · -- `1 ≤ q ≤ 2`: the power `q - 1` is subadditive and concave
    have hterm : ∀ k ω, Y k ω * S ω ^ (q - 1) ≤ Y k ω ^ q + Y k ω * R k ω ^ (q - 1) :=
      fun k ω => by
        rw [hSR k ω, ← hYpow k ω, ← mul_add]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_add_le_add_rpow (hnn k ω) (hRnn k ω) hq1 (by linarith)) (hnn k ω)
    have hJ : ∀ k, ∫ ω, R k ω ^ (q - 1) ∂μ ≤ (∫ ω, S ω ∂μ) ^ (q - 1) := fun k => by
      have h1 : ∫ ω, R k ω ^ (q - 1) ∂μ ≤ (∫ ω, R k ω ∂μ) ^ (q - 1) :=
        (Real.concaveOn_rpow hq1 (by linarith)).le_map_integral
          (continuousOn_id.rpow_const fun x _ => Or.inr hq1) isClosed_Ici
          (Filter.Eventually.of_forall (hRnn k)) (hintR1 k) (hintR k)
      have h2 : ∫ ω, R k ω ∂μ ≤ ∫ ω, S ω ∂μ := integral_mono (hintR1 k) hS1 (hRS k)
      exact h1.trans (Real.rpow_le_rpow (integral_nonneg (hRnn k)) h2 hq1)
    calc ∫ ω, S ω ^ q ∂μ = ∑ k, ∫ ω, Y k ω * S ω ^ (q - 1) ∂μ := hSsum
      _ ≤ ∑ k, (∫ ω, Y k ω ^ q ∂μ + (∫ ω, Y k ω ∂μ) * (∫ ω, S ω ∂μ) ^ (q - 1)) := by
        refine sum_le_sum fun k _ => ?_
        calc ∫ ω, Y k ω * S ω ^ (q - 1) ∂μ
            ≤ ∫ ω, (Y k ω ^ q + Y k ω * R k ω ^ (q - 1)) ∂μ :=
              integral_mono (hintYS k) ((hYq k).add (hintYR k)) (hterm k)
          _ = ∫ ω, Y k ω ^ q ∂μ + (∫ ω, Y k ω ∂μ) * ∫ ω, R k ω ^ (q - 1) ∂μ := by
              rw [integral_add (hYq k) (hintYR k), hfac hind k]
          _ ≤ _ := by
              gcongr
              · exact integral_nonneg (hnn k)
              · exact hJ k
      _ = ∑ k, ∫ ω, Y k ω ^ q ∂μ + (∫ ω, S ω ∂μ) ^ q := by
        rw [sum_add_distrib, ← sum_mul, ← hS1sum, hSS]
  · -- `q ≥ 2`: the power `q - 1` is convex, and `E S^(q - 1) ≤ (E S^q)^((q - 1)/q)`
    have hq1' : 1 ≤ q - 1 := by linarith
    have hterm : ∀ k ω, Y k ω * S ω ^ (q - 1) ≤
        2 ^ (q - 2) * (Y k ω ^ q + Y k ω * R k ω ^ (q - 1)) := fun k ω => by
      rw [hSR k ω, ← hYpow k ω]
      have h := add_rpow_le (hnn k ω) (hRnn k ω) hq1'
      rw [show q - 1 - 1 = q - 2 by ring] at h
      calc Y k ω * (Y k ω + R k ω) ^ (q - 1)
          ≤ Y k ω * (2 ^ (q - 2) * (Y k ω ^ (q - 1) + R k ω ^ (q - 1))) :=
            mul_le_mul_of_nonneg_left h (hnn k ω)
        _ = _ := by ring
    set m := ∫ ω, S ω ^ q ∂μ with hm
    have hr0 : 0 ≤ (q - 1) / q := by positivity
    have hr1 : (q - 1) / q ≤ 1 := by rw [div_le_one hq0]; linarith
    have e : ∀ ω, (S ω ^ q) ^ ((q - 1) / q) = S ω ^ (q - 1) := fun ω => by
      rw [← Real.rpow_mul (hSnn ω)]
      congr 1
      field_simp
    have hJ : ∫ ω, S ω ^ (q - 1) ∂μ ≤ m ^ ((q - 1) / q) := by
      have hint : Integrable ((fun x : ℝ => x ^ ((q - 1) / q)) ∘ fun ω => S ω ^ q) μ := by
        refine hintS1.congr (Filter.Eventually.of_forall fun ω => ?_)
        simp only [Function.comp_apply, e]
      have h := (Real.concaveOn_rpow hr0 hr1).le_map_integral
        (continuousOn_id.rpow_const fun x _ => Or.inr hr0) isClosed_Ici
        (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hSnn ω) q) hSq hint
      simpa only [e] using h
    have hRS1 : ∀ k, ∫ ω, R k ω ^ (q - 1) ∂μ ≤ ∫ ω, S ω ^ (q - 1) ∂μ := fun k =>
      integral_mono (hintR k) hintS1 fun ω => Real.rpow_le_rpow (hRnn k ω) (hRS k ω) hq1
    have hbound : m ≤ 2 ^ (q - 2) * ∑ k, ∫ ω, Y k ω ^ q ∂μ +
        2 ^ (q - 2) * (∫ ω, S ω ∂μ) * m ^ ((q - 1) / q) := by
      calc m = ∑ k, ∫ ω, Y k ω * S ω ^ (q - 1) ∂μ := hSsum
        _ ≤ ∑ k, 2 ^ (q - 2) * (∫ ω, Y k ω ^ q ∂μ + (∫ ω, Y k ω ∂μ) * m ^ ((q - 1) / q)) := by
          refine sum_le_sum fun k _ => ?_
          calc ∫ ω, Y k ω * S ω ^ (q - 1) ∂μ
              ≤ ∫ ω, 2 ^ (q - 2) * (Y k ω ^ q + Y k ω * R k ω ^ (q - 1)) ∂μ :=
                integral_mono (hintYS k) (((hYq k).add (hintYR k)).const_mul _) (hterm k)
            _ = 2 ^ (q - 2) * (∫ ω, Y k ω ^ q ∂μ +
                (∫ ω, Y k ω ∂μ) * ∫ ω, R k ω ^ (q - 1) ∂μ) := by
                rw [integral_const_mul, integral_add (hYq k) (hintYR k), hfac hind k]
            _ ≤ _ := by
                gcongr
                · exact integral_nonneg (hnn k)
                · exact (hRS1 k).trans hJ
        _ = _ := by
          rw [← mul_sum, sum_add_distrib, ← sum_mul, ← hS1sum]
          ring
    exact le_max_of_le_add (mul_nonneg (by positivity) (sum_nonneg fun k _ =>
      integral_nonneg fun ω => Real.rpow_nonneg (hnn k ω) q))
      (mul_nonneg (by positivity) hSint0) hq hbound


/-! ### Fair signs -/

-- The sign `1` or `-1` of a Boolean.
private def sgn (b : Bool) : ℝ := if b then 1 else -1

-- A fair coin on `Bool`.
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

-- The fair coin gives mass `1/2` to each side.
private theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin]

-- The fair coin is a probability measure.
private theorem isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

-- The average over the `2^n` sign vectors as an integral.
private theorem integral_signs {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∫ s, f s ∂(Measure.pi fun _ : Fin n => coin) = ∑ s, f s / 2 ^ n := by
  have := isProbabilityMeasure_coin
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun s _ => ?_
  rw [measureReal_def, Measure.pi_singleton]
  simp only [coin_singleton, prod_const, card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [inv_pow, inv_mul_eq_div]

-- A fair sign has mean `0`.
private theorem integral_sgn {n : ℕ} (j : Fin n) :
    ∫ s, sgn (s j) ∂(Measure.pi fun _ : Fin n => coin) = 0 := by
  have := isProbabilityMeasure_coin
  have h := (measurePreserving_eval (fun _ : Fin n => coin) j).map_eq
  rw [← integral_map (measurable_pi_apply j).aemeasurable
    (measurable_of_countable sgn).aestronglyMeasurable, h,
    integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [measureReal_def, coin_singleton, sgn]

-- Khintchine's inequality for the average over the `2^n` sign vectors, raised to the power `p`.
private theorem khintchine_signs {p : ℝ} (hp : 0 < p) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (n : ℕ) (a : Fin n → ℝ),
      A ^ p * (∑ j, a j ^ 2) ^ (p / 2) ≤ ∑ s : Fin n → Bool, |∑ j, sgn (s j) * a j| ^ p / 2 ^ n ∧
      ∑ s : Fin n → Bool, |∑ j, sgn (s j) * a j| ^ p / 2 ^ n ≤
        B ^ p * (∑ j, a j ^ 2) ^ (p / 2) := by
  obtain ⟨A, B, hA, hB, h⟩ := MetaMathlibExt.khintchine_inequality p hp
  refine ⟨A, B, hA, hB, fun n a => ?_⟩
  have := isProbabilityMeasure_coin
  have hind : iIndepFun (fun j (s : Fin n → Bool) => sgn (s j))
      (Measure.pi fun _ : Fin n => coin) :=
    iIndepFun_pi (X := fun _ b => sgn b) fun j => (measurable_of_countable _).aemeasurable
  obtain ⟨h1, h2⟩ := h n a (Fin n → Bool) (Measure.pi fun _ : Fin n => coin)
    (fun j s => sgn (s j)) (fun j => measurable_of_countable _)
    (fun j => Filter.Eventually.of_forall fun s => by
      simp only [sgn]
      split_ifs <;> simp)
    integral_sgn hind
  set I := ∑ s : Fin n → Bool, |∑ j, sgn (s j) * a j| ^ p / 2 ^ n with hI
  have hIeq : ∫ s, Real.rpow |∑ j, a j * sgn (s j)| p ∂(Measure.pi fun _ : Fin n => coin) = I := by
    rw [integral_signs, hI]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_comm (a _)]
    rfl
  rw [hIeq] at h1 h2
  have hI0 : 0 ≤ I := sum_nonneg fun s _ => by positivity
  have hσ : 0 ≤ ∑ j, a j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hpow : ∀ c : ℝ, 0 ≤ c → (c * Real.sqrt (∑ j, a j ^ 2)) ^ p =
      c ^ p * (∑ j, a j ^ 2) ^ (p / 2) := fun c hc => by
    rw [Real.mul_rpow hc (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hσ]
    ring_nf
  have hII : (I ^ (1 / p)) ^ p = I := by
    rw [one_div, Real.rpow_inv_rpow hI0 hp.ne']
  constructor
  · rw [← hpow A hA.le, ← hII]
    exact Real.rpow_le_rpow (by positivity) h1 hp.le
  · rw [← hpow B hB.le, ← hII]
    exact Real.rpow_le_rpow (by positivity) h2 hp.le


/-! ### Symmetrization on the product of the laws -/

-- The coordinates are in `L^p` under the product of the laws.
private theorem memLp_coord {n : ℕ} {ν : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {p : ENNReal} (h : ∀ j, MemLp id p (ν j)) (j : Fin n) :
    MemLp (fun x : Fin n → ℝ => x j) p (Measure.pi ν) :=
  (h j).comp_measurePreserving (measurePreserving_eval ν j)

-- A signed sum of the coordinates is in `L^p`.
private theorem memLp_signed {n : ℕ} {ν : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {p : ENNReal} (h : ∀ j, MemLp id p (ν j)) (s : Fin n → Bool) :
    MemLp (fun x : Fin n → ℝ => ∑ j, sgn (s j) * x j) p (Measure.pi ν) :=
  memLp_finsetSum _ fun j _ => (memLp_coord h j).const_mul (sgn (s j))

-- A signed sum of centred coordinates has mean `0`.
private theorem integral_signed {n : ℕ} {ν : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    (h1 : ∀ j, Integrable id (ν j)) (h0 : ∀ j, ∫ x, x ∂(ν j) = 0) (s : Fin n → Bool) :
    ∫ x, ∑ j, sgn (s j) * x j ∂(Measure.pi ν) = 0 := by
  have hc : ∀ j, Integrable (fun x : Fin n → ℝ => x j) (Measure.pi ν) := fun j =>
    (memLp_coord (fun k => memLp_one_iff_integrable.2 (h1 k)) j).integrable le_rfl
  rw [integral_finsetSum _ fun j _ => (hc j).const_mul _]
  refine sum_eq_zero fun j _ => ?_
  have hm : ∫ a : Fin n → ℝ, a j ∂Measure.pi ν = ∫ x, x ∂(ν j) := by
    conv_rhs => rw [← (measurePreserving_eval ν j).map_eq]
    exact (integral_map (μ := Measure.pi ν) (measurable_pi_apply j).aemeasurable
      (aestronglyMeasurable_id (μ := Measure.map (fun f : Fin n → ℝ => f j)
        (Measure.pi ν)))).symm
  rw [integral_const_mul, hm, h0 j, mul_zero]

-- Exchanging the two copies in the coordinates where a sign is negative preserves the law.
private theorem integral_exchange {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (s : Fin n → Bool) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ z, F (∑ j, sgn (s j) * (z.1 j - z.2 j)) ∂(Measure.pi ν).prod (Measure.pi ν) =
      ∫ z, F (∑ j, (z.1 j - z.2 j)) ∂(Measure.pi ν).prod (Measure.pi ν) := by
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) ν ν
  set f : Fin n → ℝ × ℝ → ℝ × ℝ := fun j => if s j then id else Prod.swap
  have hf : ∀ j, MeasurePreserving (f j) ((ν j).prod (ν j)) ((ν j).prod (ν j)) := fun j => by
    simp only [f]
    split_ifs
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_swap
  have hτ := measurePreserving_pi _ _ hf
  have key : ∀ G : (Fin n → ℝ × ℝ) → ℝ, Continuous G →
      ∫ z, G z ∂(Measure.pi fun j => (ν j).prod (ν j)) =
        ∫ z, G (fun j => f j (z j)) ∂(Measure.pi fun j => (ν j).prod (ν j)) := fun G hG => by
    conv_lhs => rw [← hτ.map_eq]
    exact integral_map hτ.measurable.aemeasurable hG.aestronglyMeasurable
  have he1 : ∀ x : Fin n → ℝ × ℝ, MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n) x =
      ((fun j => (x j).1), (fun j => (x j).2)) := fun x => rfl
  rw [← he.integral_comp', ← he.integral_comp']
  simp only [he1]
  rw [key (fun z => F (∑ j, ((z j).1 - (z j).2))) (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [f]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hs : s j <;> simp [hs, sgn]


-- Subtracting an independent copy does not decrease the `p`-th moment of a signed sum.
private theorem jensen_step {n : ℕ} {ν : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {p : ℝ} (hp : 1 ≤ p) (hmem : ∀ j, MemLp id (ENNReal.ofReal p) (ν j))
    (h0 : ∀ j, ∫ x, x ∂(ν j) = 0) (s : Fin n → Bool) :
    ∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν) ≤
      ∫ z, |∑ j, sgn (s j) * (z.1 j - z.2 j)| ^ p ∂(Measure.pi ν).prod (Measure.pi ν) := by
  have hp0 : 0 < p := by linarith
  have h1q : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have h1 : ∀ j, Integrable id (ν j) := fun j => (hmem j).integrable h1q
  have h := MathlibExt.Complexity.independent_copy_symmetrization (Measure.pi ν)
    (fun x => ∑ j, sgn (s j) * x j) p hp (memLp_signed hmem s) (integral_signed h1 h0 s) 0
  have e : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
      ∑ j, sgn (s j) * z.1 j - ∑ j, sgn (s j) * z.2 j = ∑ j, sgn (s j) * (z.1 j - z.2 j) :=
    fun z => by rw [← sum_sub_distrib]; simp only [mul_sub]
  simp only [zero_add, e] at h
  have hA : 0 ≤ ∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν) :=
    integral_nonneg fun x => by positivity
  have hB : 0 ≤ ∫ z, |∑ j, sgn (s j) * (z.1 j - z.2 j)| ^ p
      ∂(Measure.pi ν).prod (Measure.pi ν) := integral_nonneg fun z => by positivity
  have h2 := Real.rpow_le_rpow (by positivity) h hp0.le
  rwa [one_div, Real.rpow_inv_rpow hA hp0.ne', Real.rpow_inv_rpow hB hp0.ne'] at h2

-- The difference of two independent copies has at most `2^p` times the `p`-th moment.
private theorem triangle_step {n : ℕ} {ν : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {p : ℝ} (hp : 1 ≤ p) (hmem : ∀ j, MemLp id (ENNReal.ofReal p) (ν j)) (s : Fin n → Bool) :
    ∫ z, |∑ j, sgn (s j) * (z.1 j - z.2 j)| ^ p ∂(Measure.pi ν).prod (Measure.pi ν) ≤
      2 ^ p * ∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν) := by
  have hp0 : 0 < p := by linarith
  set Z : (Fin n → ℝ) → ℝ := fun x => ∑ j, sgn (s j) * x j with hZdef
  have hZ : MemLp Z (ENNReal.ofReal p) (Measure.pi ν) := memLp_signed hmem s
  have hpow : ∀ {α : Type} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m] (g : α → ℝ),
      MemLp g (ENNReal.ofReal p) m → Integrable (fun x => |g x| ^ p) m := fun g hg => by
    have := hg.integrable_norm_rpow'
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using this
  have h1 : MemLp (fun z : (Fin n → ℝ) × (Fin n → ℝ) => Z z.1) (ENNReal.ofReal p)
      ((Measure.pi ν).prod (Measure.pi ν)) := hZ.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun z : (Fin n → ℝ) × (Fin n → ℝ) => Z z.2) (ENNReal.ofReal p)
      ((Measure.pi ν).prod (Measure.pi ν)) := hZ.comp_measurePreserving measurePreserving_snd
  have hD := hpow _ (h1.sub h2)
  have hF := (hpow _ h1).add (hpow _ h2)
  have e : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
      ∑ j, sgn (s j) * (z.1 j - z.2 j) = Z z.1 - Z z.2 := fun z => by
    simp only [hZdef, ← sum_sub_distrib, mul_sub]
  have hpt : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), |∑ j, sgn (s j) * (z.1 j - z.2 j)| ^ p ≤
      2 ^ (p - 1) * (|Z z.1| ^ p + |Z z.2| ^ p) := fun z => by
    rw [e]
    calc |Z z.1 - Z z.2| ^ p ≤ (|Z z.1| + |Z z.2|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp0.le
      _ ≤ _ := add_rpow_le (abs_nonneg _) (abs_nonneg _) hp
  calc ∫ z, |∑ j, sgn (s j) * (z.1 j - z.2 j)| ^ p ∂(Measure.pi ν).prod (Measure.pi ν)
      ≤ ∫ z, 2 ^ (p - 1) * (|Z z.1| ^ p + |Z z.2| ^ p) ∂(Measure.pi ν).prod (Measure.pi ν) :=
        integral_mono (by simpa only [e, Pi.sub_apply] using hD) (hF.const_mul _) hpt
    _ = 2 ^ p * ∫ x, |Z x| ^ p ∂(Measure.pi ν) := by
        rw [integral_const_mul, integral_add (hpow _ h1) (hpow _ h2)]
        rw [integral_fun_fst (fun x => |Z x| ^ p), integral_fun_snd (fun x => |Z x| ^ p)]
        simp only [probReal_univ, one_smul, Real.rpow_sub_one two_ne_zero]
        ring


-- The square-function inequality on the product of the laws, with the Khintchine constants.
private theorem square_function_pi {p : ℝ} (hp : 1 ≤ p) {A B : ℝ} (hA : 0 < A)
    (hK : ∀ (n : ℕ) (a : Fin n → ℝ),
      A ^ p * (∑ j, a j ^ 2) ^ (p / 2) ≤ ∑ s : Fin n → Bool, |∑ j, sgn (s j) * a j| ^ p / 2 ^ n ∧
      ∑ s : Fin n → Bool, |∑ j, sgn (s j) * a j| ^ p / 2 ^ n ≤
        B ^ p * (∑ j, a j ^ 2) ^ (p / 2))
    {n : ℕ} (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (hmem : ∀ j, MemLp id (ENNReal.ofReal p) (ν j)) (h0 : ∀ j, ∫ x, x ∂(ν j) = 0) :
    A ^ p / 2 ^ p * ∫ x, (∑ j, x j ^ 2) ^ (p / 2) ∂(Measure.pi ν) ≤
        ∫ x, |∑ j, x j| ^ p ∂(Measure.pi ν) ∧
      ∫ x, |∑ j, x j| ^ p ∂(Measure.pi ν) ≤
        2 ^ p * B ^ p * ∫ x, (∑ j, x j ^ 2) ^ (p / 2) ∂(Measure.pi ν) := by
  have hp0 : 0 < p := by linarith
  set D : ℝ := ∫ z, |∑ j, (z.1 j - z.2 j)| ^ p ∂(Measure.pi ν).prod (Measure.pi ν) with hDdef
  have hint : ∀ s : Fin n → Bool,
      Integrable (fun x : Fin n → ℝ => |∑ j, sgn (s j) * x j| ^ p) (Measure.pi ν) := fun s => by
    have := (memLp_signed hmem s).integrable_norm_rpow'
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using this
  have hcont : Continuous fun t : ℝ => |t| ^ p :=
    continuous_abs.rpow_const fun _ => Or.inr hp0.le
  have hex : ∀ s : Fin n → Bool,
      ∫ z, |∑ j, sgn (s j) * (z.1 j - z.2 j)| ^ p ∂(Measure.pi ν).prod (Measure.pi ν) = D :=
    fun s => integral_exchange ν s (fun t => |t| ^ p) hcont
  have hD1 : ∀ s : Fin n → Bool, ∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν) ≤ D :=
    fun s => by
    rw [← hex s]
    exact jensen_step hp hmem h0 s
  have hD2 : ∀ s : Fin n → Bool, D ≤ 2 ^ p * ∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν) :=
    fun s => by
    rw [← hex s]
    exact triangle_step hp hmem s
  have hcard : ∀ c : ℝ, ∑ _s : Fin n → Bool, c / 2 ^ n = c := fun c => by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hintavg : Integrable (fun x : Fin n → ℝ =>
      ∑ s : Fin n → Bool, |∑ j, sgn (s j) * x j| ^ p / 2 ^ n) (Measure.pi ν) :=
    integrable_finsetSum _ fun s _ => (hint s).div_const _
  have havg : ∫ x, ∑ s : Fin n → Bool, |∑ j, sgn (s j) * x j| ^ p / 2 ^ n ∂(Measure.pi ν) =
      ∑ s : Fin n → Bool, (∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν)) / 2 ^ n := by
    rw [integral_finsetSum _ fun s _ => (hint s).div_const _]
    simp only [integral_div]
  have hsqc : Continuous fun x : Fin n → ℝ => (∑ j, x j ^ 2) ^ (p / 2) :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).rpow_const
      fun _ => Or.inr (by positivity)
  have hintsq : Integrable (fun x : Fin n → ℝ => (∑ j, x j ^ 2) ^ (p / 2)) (Measure.pi ν) := by
    refine (hintavg.const_mul (A ^ p)⁻¹).mono' hsqc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sum_nonneg fun j _ => sq_nonneg _) _),
      le_inv_mul_iff₀ (by positivity)]
    exact (hK n x).1
  have hS : ∫ x, |∑ j, x j| ^ p ∂(Measure.pi ν) =
      ∫ x, |∑ j, sgn ((fun _ => true) j) * x j| ^ p ∂(Measure.pi ν) := by
    simp [sgn]
  constructor
  · have h1 : A ^ p * ∫ x, (∑ j, x j ^ 2) ^ (p / 2) ∂(Measure.pi ν) ≤
        ∫ x, ∑ s : Fin n → Bool, |∑ j, sgn (s j) * x j| ^ p / 2 ^ n ∂(Measure.pi ν) := by
      rw [← integral_const_mul]
      exact integral_mono (hintsq.const_mul _) hintavg fun x => (hK n x).1
    have h2 : ∑ s : Fin n → Bool, (∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν)) / 2 ^ n ≤
        D := by
      calc _ ≤ ∑ _s : Fin n → Bool, D / 2 ^ n :=
            sum_le_sum fun s _ => div_le_div_of_nonneg_right (hD1 s) (by positivity)
        _ = D := hcard D
    have h3 : D ≤ 2 ^ p * ∫ x, |∑ j, x j| ^ p ∂(Measure.pi ν) := by
      rw [hS]
      exact hD2 _
    rw [havg] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · have h1 : ∫ x, |∑ j, x j| ^ p ∂(Measure.pi ν) ≤ D := by
      rw [hS]
      exact hD1 _
    have h2 : D ≤ 2 ^ p *
        ∑ s : Fin n → Bool, (∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν)) / 2 ^ n := by
      calc D = ∑ _s : Fin n → Bool, D / 2 ^ n := (hcard D).symm
        _ ≤ ∑ s : Fin n → Bool,
            2 ^ p * (∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν)) / 2 ^ n :=
            sum_le_sum fun s _ => div_le_div_of_nonneg_right (hD2 s) (by positivity)
        _ = _ := by
            rw [mul_sum]
            simp only [mul_div_assoc]
    have h3 : ∫ x, ∑ s : Fin n → Bool, |∑ j, sgn (s j) * x j| ^ p / 2 ^ n ∂(Measure.pi ν) ≤
        B ^ p * ∫ x, (∑ j, x j ^ 2) ^ (p / 2) ∂(Measure.pi ν) := by
      rw [← integral_const_mul]
      exact integral_mono hintavg (hintsq.const_mul _) fun x => (hK n x).2
    rw [havg] at h3
    calc ∫ x, |∑ j, x j| ^ p ∂(Measure.pi ν)
        ≤ 2 ^ p * ∑ s : Fin n → Bool,
            (∫ x, |∑ j, sgn (s j) * x j| ^ p ∂(Measure.pi ν)) / 2 ^ n := h1.trans h2
      _ ≤ 2 ^ p * (B ^ p * ∫ x, (∑ j, x j ^ 2) ^ (p / 2) ∂(Measure.pi ν)) := by gcongr
      _ = _ := by ring

/-- **For every real $p \ge 1$ there are constants $c, C > 0$ such that for every $n$ and all
mutually independent measurable random variables $X_1, \dots, X_n$ with mean $0$ and finite moments
of order $p$ on a probability space,
$c\,\mathbb E[(\sum_j X_j^2)^{p/2}] \le \mathbb E|\sum_j X_j|^p$ and
$\mathbb E|\sum_j X_j|^p \le C\,\mathbb E[(\sum_j X_j^2)^{p/2}]$.** Let $p \ge 1$ be real. There are
reals $c > 0$ and $C > 0$ such that the following holds for every natural number $n$ and every
probability space. Let $X_1, \dots, X_n$ be mutually independent measurable real random variables
with $\mathbb E|X_j|^p < \infty$ and $\mathbb E X_j = 0$ for every $j$. Then

$$c\,\mathbb E\Big[\Big(\sum_j X_j^2\Big)^{p/2}\Big] \le \mathbb E\Big|\sum_j X_j\Big|^p
\le C\,\mathbb E\Big[\Big(\sum_j X_j^2\Big)^{p/2}\Big].$$

Source: for $p > 1$, the two inequalities are Théorème 13 of J. Marcinkiewicz and A. Zygmund, *Sur
les fonctions indépendantes*, Fundamenta Mathematicae 29 (1937), 60–90, Section 8, equation (8.1),
p. 87, with its proof on pp. 87–89, for constants that depend only on $p$; the case $X_j = a_j
\varepsilon_j$, with real numbers $a_j$ and mutually independent signs $\varepsilon_j$ equal to $1$
or $-1$ with mean $0$, is the Khintchine inequality: A. Khintchine, *Über dyadische Brüche*,
Mathematische Zeitschrift 18 (1923), 109–116. Derived here: the case $p = 1$, with its proof, and
the proof for $p > 1$. -/
theorem square_function {p : ℝ} (hp : 1 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (X : Fin n → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
        (∀ j, MemLp (X j) (ENNReal.ofReal p) μ) → (∀ j, ∫ ω, X j ω ∂μ = 0) →
        c * ∫ ω, (∑ j, X j ω ^ 2) ^ (p / 2) ∂μ ≤ ∫ ω, |∑ j, X j ω| ^ p ∂μ ∧
          ∫ ω, |∑ j, X j ω| ^ p ∂μ ≤ C * ∫ ω, (∑ j, X j ω ^ 2) ^ (p / 2) ∂μ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, B, hA, hB, hK⟩ := khintchine_signs hp0
  refine ⟨A ^ p / 2 ^ p, 2 ^ p * B ^ p, by positivity, by positivity, ?_⟩
  intro Ω _ μ _ n X hX hind hmem h0
  set ν : Fin n → Measure ℝ := fun j => μ.map (X j) with hνdef
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    rw [hνdef]
    infer_instance
  have hXm : Measurable fun ω j => X j ω := measurable_pi_iff.2 hX
  have hmap : μ.map (fun ω j => X j ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map fun j => (hX j).aemeasurable).1 hind
  have htr : ∀ F : (Fin n → ℝ) → ℝ, Continuous F →
      ∫ ω, F (fun j => X j ω) ∂μ = ∫ x, F x ∂(Measure.pi ν) := fun F hF => by
    rw [← hmap, integral_map hXm.aemeasurable hF.aestronglyMeasurable]
  have hmemν : ∀ j, MemLp id (ENNReal.ofReal p) (ν j) := fun j =>
    (memLp_map_measure_iff aestronglyMeasurable_id (hX j).aemeasurable).2 (hmem j)
  have h0ν : ∀ j, ∫ x, x ∂(ν j) = 0 := fun j => by
    exact (integral_map (μ := μ) (hX j).aemeasurable
      (aestronglyMeasurable_id (μ := μ.map (X j)))).trans (h0 j)
  obtain ⟨h1, h2⟩ := square_function_pi hp hA hK ν hmemν h0ν
  have c1 : Continuous fun x : Fin n → ℝ => (∑ j, x j ^ 2) ^ (p / 2) :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).rpow_const
      fun _ => Or.inr (by positivity)
  have c2 : Continuous fun x : Fin n → ℝ => |∑ j, x j| ^ p :=
    (continuous_finsetSum _ fun j _ => continuous_apply j).abs.rpow_const
      fun _ => Or.inr hp0.le
  rw [htr _ c1, htr _ c2]
  exact ⟨h1, h2⟩

/-- **For every real $p \ge 2$ there are constants $k, K > 0$ such that for every $n$ and all
mutually independent measurable random variables $X_1, \dots, X_n$ with mean $0$ and finite moments
of order $p$ on a probability space, with $T = \sum_j \mathbb E|X_j|^p$ and
$U = \sum_j \mathbb E X_j^2$, $k\max(T, U^{p/2}) \le \mathbb E|\sum_j X_j|^p \le K(T + U^{p/2})$.**
Let $p \ge 2$ be real. There are reals $k > 0$ and $K > 0$ such that the following holds for every
natural number $n$ and every probability space. Let $X_1, \dots, X_n$ be mutually independent
measurable real random variables with $\mathbb E|X_j|^p < \infty$ and $\mathbb E X_j = 0$ for every
$j$, and let $T = \sum_j \mathbb E|X_j|^p$ and $U = \sum_j \mathbb E X_j^2$. Then

1. $k \max(T, U^{p/2}) \le \mathbb E|\sum_j X_j|^p$;
2. $\mathbb E|\sum_j X_j|^p \le K (T + U^{p/2})$.

Source: for $p > 2$ the two inequalities are Rosenthal's inequality, H. P. Rosenthal, *On the
subspaces of $L^p$ ($p > 2$) spanned by sequences of independent random variables*, Israel Journal
of Mathematics 8 (1970), 273–303 (not read; unverified); the case $X_j = a_j \varepsilon_j$ with
real numbers $a_j$ and mutually independent signs $\varepsilon_j$ equal to $1$ or $-1$ with mean $0$
contains the Khintchine inequality for $p \ge 2$, cited as:
https://en.wikipedia.org/wiki/Khintchine_inequality (not read; unverified). -/
theorem moments_and_variances {p : ℝ} (hp : 2 ≤ p) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (X : Fin n → Ω → ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
        (∀ j, MemLp (X j) (ENNReal.ofReal p) μ) → (∀ j, ∫ ω, X j ω ∂μ = 0) →
        k * max (∑ j, ∫ ω, |X j ω| ^ p ∂μ) ((∑ j, ∫ ω, X j ω ^ 2 ∂μ) ^ (p / 2)) ≤
            ∫ ω, |∑ j, X j ω| ^ p ∂μ ∧
          ∫ ω, |∑ j, X j ω| ^ p ∂μ ≤
            K * (∑ j, ∫ ω, |X j ω| ^ p ∂μ + (∑ j, ∫ ω, X j ω ^ 2 ∂μ) ^ (p / 2)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨c, C, hc, hC, hsq⟩ := square_function hp1
  have hq : 1 ≤ p / 2 := by linarith
  refine ⟨c, C * 2 ^ (p / 2 * (p / 2 - 1)), hc, by positivity, ?_⟩
  intro Ω _ μ _ n X hX hind hmem h0
  obtain ⟨h1, h2⟩ := hsq μ n X hX hind hmem h0
  -- the squares `Y_j = X_j^2` are nonnegative, independent and in `L^(p/2)`
  set Y : Fin n → Ω → ℝ := fun j ω => X j ω ^ 2 with hYdef
  have hYm : ∀ j, Measurable (Y j) := fun j => (hX j).pow_const 2
  have hYnn : ∀ j ω, 0 ≤ Y j ω := fun j ω => sq_nonneg _
  have hYmem : ∀ j, MemLp (Y j) (ENNReal.ofReal (p / 2)) μ := fun j => by
    have h := (hmem j).norm_rpow_div 2
    have e : ENNReal.ofReal p / 2 = ENNReal.ofReal (p / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [e] at h
    refine h.congr_norm (hYm j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    simp [hYdef, Real.norm_eq_abs, sq_abs]
  have hYind : iIndepFun Y μ :=
    hind.comp (fun _ x => x ^ 2) (fun _ => measurable_id.pow_const 2)
  obtain ⟨hlow, hup2, hup⟩ := nonnegative_sums hq hYm hYnn hYmem
  have e1 : ∀ j ω, Y j ω ^ (p / 2) = |X j ω| ^ p := fun j ω => by
    rw [hYdef]
    simp only
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
    ring_nf
  have h1Y : ∀ j, Integrable (Y j) μ := fun j =>
    (hYmem j).integrable (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq)
  have e2 : ∫ ω, ∑ j, Y j ω ∂μ = ∑ j, ∫ ω, X j ω ^ 2 ∂μ :=
    integral_finsetSum _ fun j _ => h1Y j
  simp only [e1, e2] at hlow hup2 hup
  set T := ∑ j, ∫ ω, |X j ω| ^ p ∂μ with hT
  set U := ∑ j, ∫ ω, X j ω ^ 2 ∂μ with hU
  set W := ∫ ω, (∑ j, X j ω ^ 2) ^ (p / 2) ∂μ with hW
  have hT0 : 0 ≤ T := sum_nonneg fun j _ => integral_nonneg fun ω => by positivity
  have hU0 : 0 ≤ U := sum_nonneg fun j _ => integral_nonneg fun ω => by positivity
  have hE : 1 ≤ (2 : ℝ) ^ (p / 2 * (p / 2 - 1)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (by linarith))
  -- `W ≤ 2^(q(q - 1)) (T + U^q)` with `q = p/2`
  have hWle : W ≤ 2 ^ (p / 2 * (p / 2 - 1)) * (T + U ^ (p / 2)) := by
    rcases le_or_gt (p / 2) 2 with hq2 | hq2
    · have := hup2 hYind hq2
      nlinarith [Real.rpow_nonneg hU0 (p / 2)]
    · have h := hup hYind hq2.le
      have e3 : (2 : ℝ) * 2 ^ (p / 2 - 2) = 2 ^ (p / 2 - 1) := by
        rw [show p / 2 - 1 = (p / 2 - 2) + 1 by ring, Real.rpow_add_one two_ne_zero]
        ring
      have e4 : (2 * (2 ^ (p / 2 - 2) * U)) ^ (p / 2) =
          2 ^ (p / 2 * (p / 2 - 1)) * U ^ (p / 2) := by
        rw [← mul_assoc, e3, Real.mul_rpow (by positivity) hU0, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have e5 : (2 : ℝ) ^ (p / 2 - 1) ≤ 2 ^ (p / 2 * (p / 2 - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      rw [← mul_assoc, e3, e4] at h
      have h' := h.trans (max_le_add_of_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hU0 _)))
      nlinarith [Real.rpow_nonneg hU0 (p / 2)]
  constructor
  · calc c * max T (U ^ (p / 2)) ≤ c * W := by gcongr
      _ ≤ _ := h1
  · calc ∫ ω, |∑ j, X j ω| ^ p ∂μ ≤ C * W := h2
      _ ≤ C * (2 ^ (p / 2 * (p / 2 - 1)) * (T + U ^ (p / 2))) := by gcongr
      _ = _ := by ring

/-- **For every real $p \ge 2$ there is a constant $L > 0$ such that for every $n$, all mutually
independent measurable random variables $X_1, \dots, X_n$ with mean $0$ and finite moments of order
$p$ on a probability space and all reals $M$ and $V$ with $\mathbb E|X_j|^p \le M$ and
$\mathbb E X_j^2 \le V$ for every $j$, the mean $\bar X = \frac1n\sum_j X_j$ satisfies
$\mathbb E|\bar X|^p \le L(n^{1-p}M + n^{-p/2}V^{p/2})$, $\mathbb E|\bar X|^p \le 2Ln^{-p/2}M$ and
$P(|\bar X| \ge t) \le 2LM/(\sqrt n\,t)^p$ for every $t > 0$.** Let $p \ge 2$ be real. There is a
real $L > 0$ such that the following holds for every natural number $n$ and every probability space.
Let $X_1, \dots, X_n$ be mutually independent measurable real random variables with
$\mathbb E|X_j|^p < \infty$ and $\mathbb E X_j = 0$ for every $j$, let $M$ and $V$ be reals with
$\mathbb E|X_j|^p \le M$ and $\mathbb E X_j^2 \le V$ for every $j$, and let
$\bar X = \frac1n \sum_j X_j$, with $x/0 = 0$ and $0^x = 0$ for $x \ne 0$. Then:

1. $\mathbb E|\bar X|^p \le L\big(n^{1-p} M + n^{-p/2} V^{p/2}\big)$;
2. $\mathbb E|\bar X|^p \le 2L n^{-p/2} M$;
3. $P(|\bar X| \ge t) \le 2LM/(\sqrt n\, t)^p$ for every real $t > 0$.

Source: derived here, except that for $X_j = \varepsilon_j$, mutually independent signs equal to $1$
or $-1$ with mean $0$, item 2 is a case of the upper bound in the Khintchine inequality, cited as:
https://en.wikipedia.org/wiki/Khintchine_inequality (not read; unverified). -/
theorem sample_mean {p : ℝ} (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
        (X : Fin n → Ω → ℝ) (M V : ℝ), (∀ j, Measurable (X j)) → iIndepFun X μ →
        (∀ j, MemLp (X j) (ENNReal.ofReal p) μ) → (∀ j, ∫ ω, X j ω ∂μ = 0) →
        (∀ j, ∫ ω, |X j ω| ^ p ∂μ ≤ M) → (∀ j, ∫ ω, X j ω ^ 2 ∂μ ≤ V) →
        ∫ ω, |(∑ j, X j ω) / n| ^ p ∂μ ≤
            K * ((n : ℝ) ^ (1 - p) * M + (n : ℝ) ^ (-(p / 2)) * V ^ (p / 2)) ∧
          ∫ ω, |(∑ j, X j ω) / n| ^ p ∂μ ≤ 2 * K * (n : ℝ) ^ (-(p / 2)) * M ∧
          ∀ t : ℝ, 0 < t →
            μ.real {ω | t ≤ |(∑ j, X j ω) / n|} ≤ 2 * K * M / (Real.sqrt n * t) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨k, K, hk, hK, hros⟩ := moments_and_variances hp
  refine ⟨K, hK, ?_⟩
  intro Ω _ μ _ n X M V hX hind hmem h0 hM hV
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no sample: the mean is `0` by the convention `x / 0 = 0`
    have hz1 : ((0 : ℕ) : ℝ) ^ (1 - p) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
    have hz2 : ((0 : ℕ) : ℝ) ^ (-(p / 2)) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
    have hz3 : ∀ t : ℝ, (Real.sqrt ((0 : ℕ) : ℝ) * t) ^ p = 0 := fun t => by
      rw [Nat.cast_zero, Real.sqrt_zero, zero_mul, Real.zero_rpow hp0.ne']
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · rw [hz1, hz2]
      simp [Real.zero_rpow hp0.ne']
    · rw [hz2]
      simp [Real.zero_rpow hp0.ne']
    · have he : {ω : Ω | t ≤ |(∑ j : Fin 0, X j ω) / ((0 : ℕ) : ℝ)|} = ∅ := by
        ext ω
        simp [ht]
      rw [he, hz3]
      simp
  obtain ⟨-, hup⟩ := hros μ n X hX hind hmem h0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set j0 : Fin n := ⟨0, hn⟩
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => by positivity).trans (hM j0)
  have hV0 : 0 ≤ V := (integral_nonneg fun ω => by positivity).trans (hV j0)
  -- the moment of the mean is the moment of the sum divided by `n^p`
  have hdiv : ∫ ω, |(∑ j, X j ω) / n| ^ p ∂μ = (n : ℝ) ^ (-p) * ∫ ω, |∑ j, X j ω| ^ p ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [abs_div, abs_of_pos hn0, Real.div_rpow (abs_nonneg _) hn0.le, Real.rpow_neg hn0.le]
    ring
  -- the bound with the second moments bounded by `V'`
  have hgen : ∀ V' : ℝ, 0 ≤ V' → (∀ j, ∫ ω, X j ω ^ 2 ∂μ ≤ V') →
      ∫ ω, |(∑ j, X j ω) / n| ^ p ∂μ ≤
        K * ((n : ℝ) ^ (1 - p) * M + (n : ℝ) ^ (-(p / 2)) * V' ^ (p / 2)) := fun V' hV'0 hV' => by
    have hT : ∑ j, ∫ ω, |X j ω| ^ p ∂μ ≤ n * M := by
      calc ∑ j, ∫ ω, |X j ω| ^ p ∂μ ≤ ∑ _j : Fin n, M := sum_le_sum fun j _ => hM j
        _ = n * M := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hU : ∑ j, ∫ ω, X j ω ^ 2 ∂μ ≤ n * V' := by
      calc ∑ j, ∫ ω, X j ω ^ 2 ∂μ ≤ ∑ _j : Fin n, V' := sum_le_sum fun j _ => hV' j
        _ = n * V' := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hU0 : 0 ≤ ∑ j, ∫ ω, X j ω ^ 2 ∂μ :=
      sum_nonneg fun j _ => integral_nonneg fun ω => by positivity
    have hU' : (∑ j, ∫ ω, X j ω ^ 2 ∂μ) ^ (p / 2) ≤ (n : ℝ) ^ (p / 2) * V' ^ (p / 2) := by
      rw [← Real.mul_rpow hn0.le hV'0]
      exact Real.rpow_le_rpow hU0 hU (by positivity)
    rw [hdiv]
    calc (n : ℝ) ^ (-p) * ∫ ω, |∑ j, X j ω| ^ p ∂μ
        ≤ (n : ℝ) ^ (-p) * (K * (n * M + (n : ℝ) ^ (p / 2) * V' ^ (p / 2))) := by
          gcongr
          exact hup.trans (by gcongr)
      _ = K * ((n : ℝ) ^ (-p) * n * M + (n : ℝ) ^ (-p) * (n : ℝ) ^ (p / 2) * V' ^ (p / 2)) := by
          ring
      _ = _ := by
          rw [show (n : ℝ) ^ (-p) * n = (n : ℝ) ^ (1 - p) by
              rw [Real.rpow_sub hn0, Real.rpow_one, Real.rpow_neg hn0.le]; ring,
            ← Real.rpow_add hn0, show -p + p / 2 = -(p / 2) by ring]
  -- the second moments are at most `M^(2/p)`
  have hV2 : ∀ j, ∫ ω, X j ω ^ 2 ∂μ ≤ M ^ (2 / p) := fun j => by
    have hq : 1 ≤ p / 2 := by linarith
    have h2p : (2 : ENNReal) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal hp
    have hint2 : Integrable (fun ω => X j ω ^ 2) μ := ((hmem j).mono_exponent h2p).integrable_sq
    have hintp : Integrable (fun ω => |X j ω| ^ p) μ := by
      have := (hmem j).integrable_norm_rpow'
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using this
    have e : ∀ ω, (X j ω ^ 2) ^ (p / 2) = |X j ω| ^ p := fun ω => by
      rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
      ring_nf
    have hJ : (∫ ω, X j ω ^ 2 ∂μ) ^ (p / 2) ≤ ∫ ω, |X j ω| ^ p ∂μ := by
      have h := (convexOn_rpow hq).map_integral_le
        (continuousOn_id.rpow_const fun x _ => Or.inr (by linarith)) isClosed_Ici
        (Filter.Eventually.of_forall fun ω => sq_nonneg (X j ω)) hint2
        (hintp.congr (Filter.Eventually.of_forall fun ω => (e ω).symm))
      simpa only [e] using h
    have h0' : 0 ≤ ∫ ω, X j ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    calc ∫ ω, X j ω ^ 2 ∂μ = ((∫ ω, X j ω ^ 2 ∂μ) ^ (p / 2)) ^ (2 / p) := by
          rw [← Real.rpow_mul h0', show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
      _ ≤ M ^ (2 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg h0' _) (hJ.trans (hM j)) (by positivity)
  have hMM : (M ^ (2 / p)) ^ (p / 2) = M := by
    rw [← Real.rpow_mul hM0, show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
  have hbound : ∫ ω, |(∑ j, X j ω) / n| ^ p ∂μ ≤ 2 * K * (n : ℝ) ^ (-(p / 2)) * M := by
    have h := hgen (M ^ (2 / p)) (Real.rpow_nonneg hM0 _) hV2
    rw [hMM] at h
    have hnp : (n : ℝ) ^ (1 - p) ≤ (n : ℝ) ^ (-(p / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc _ ≤ _ := h
      _ ≤ K * ((n : ℝ) ^ (-(p / 2)) * M + (n : ℝ) ^ (-(p / 2)) * M) := by gcongr
      _ = _ := by ring
  refine ⟨hgen V hV0 hV, hbound, fun t ht => ?_⟩
  -- Markov's inequality for the `p`-th power
  have hSmem : MemLp (fun ω => (∑ j, X j ω) / n) (ENNReal.ofReal p) μ := by
    simpa only [div_eq_inv_mul] using
      (memLp_finsetSum univ fun j _ => hmem j).const_mul ((n : ℝ)⁻¹)
  have hint : Integrable (fun ω => |(∑ j, X j ω) / n| ^ p) μ := by
    have := hSmem.integrable_norm_rpow'
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using this
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg _) p) hint (t ^ p)
  have hset : {ω | t ^ p ≤ |(∑ j, X j ω) / n| ^ p} = {ω | t ≤ |(∑ j, X j ω) / n|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    exact Real.rpow_le_rpow_iff ht.le (abs_nonneg _) hp0
  rw [hset] at hmk
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hsq : (Real.sqrt n * t) ^ p = (n : ℝ) ^ (p / 2) * t ^ p := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) ht.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
    ring_nf
  rw [hsq, le_div_iff₀ (by positivity)]
  have hneg : (n : ℝ) ^ (-(p / 2)) * (n : ℝ) ^ (p / 2) = 1 := by
    rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  have hb := mul_le_mul_of_nonneg_left (hmk.trans hbound)
    (Real.rpow_nonneg hn0.le (p / 2))
  have e1 : (n : ℝ) ^ (p / 2) * (2 * K * (n : ℝ) ^ (-(p / 2)) * M) =
      2 * K * M * ((n : ℝ) ^ (-(p / 2)) * (n : ℝ) ^ (p / 2)) := by ring
  have e2 : μ.real {ω | t ≤ |(∑ j, X j ω) / n|} * ((n : ℝ) ^ (p / 2) * t ^ p) =
      (n : ℝ) ^ (p / 2) * (t ^ p * μ.real {ω | t ≤ |(∑ j, X j ω) / n|}) := by ring
  rw [e1, hneg, mul_one] at hb
  rw [e2]
  exact hb

end MathlibExt.Probability.MomentsOfSums
