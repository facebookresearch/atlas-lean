/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryTestKLConverse
import MathlibExt.InformationTheory.SharpKLAffinityGap
import MathlibExt.InformationTheory.BoundedDensityDivergences
import MathlibExt.InformationTheory.ChernoffInformation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small divergence steps and the probability of an event

A law is changed by a sequence of updates, each of which may move it by a relative entropy of at
most $\delta$, in nats, as when a policy is trained under a trust region. An event, for instance the
set of right answers, has a small probability $p$ under the first law. How many updates are needed
at least before the event has probability $1/2$, and how many are enough? Write
$\theta(x) = \arcsin \sqrt x \in [0, \pi/2]$ for the angle of a number $x \in [0, 1]$, and
$\mathrm{KL}(P \,\|\, Q)$ for the relative entropy of $P$ with respect to $Q$.

* `abs_arcsin_sqrt_sub_le`: for probability measures $P, Q$ and an event $A$, if
  $\mathrm{KL}(P \,\|\, Q) \le \delta$ or $\mathrm{KL}(Q \,\|\, P) \le \delta$, then
  $|\theta(P(A)) - \theta(Q(A))| \le \sqrt\delta$ and $|\sqrt{P(A)} - \sqrt{Q(A)}| \le \sqrt\delta$.
* `abs_arcsin_sqrt_sub_le_of_chain`: along probability measures $P_0, \dots, P_n$ with each update
  of divergence at most $\delta$ in one direction or the other,
  $|\theta(P_n(A)) - \theta(P_0(A))| \le n \sqrt\delta$ and
  $\sqrt{P_n(A)} \le \sqrt{P_0(A)} + n\sqrt\delta$; if $P_n(A) \ge 1/2$, then
  $n \sqrt\delta \ge \pi/4 - \theta(P_0(A))$.
* `exists_equal_angle_steps`: for $0 \le p \le 1/2$, $\delta \ge 0$ and $n$ with
  $2(\pi/4 - \theta(p)) \le n\sqrt\delta$, laws on two points with equal steps of the angle go from
  probability $p$ to $1/2$ in $n$ updates with $\mathrm{KL}(P_k \,\|\, P_{k+1}) \le \delta$.
* `exists_equal_angle_steps_rev`: the same with $\mathrm{KL}(P_{k+1} \,\|\, P_k) \le \delta$ when
  $3(\pi/4 - \theta(p)) \le n\sqrt\delta$ and $\sqrt\delta \le 3\theta(p)$.
* `klDiv_ge_of_measureReal_eq_half`: if $P(A) = 1/2$ and $Q(A) = p \in (0, 1)$, then
  $\mathrm{KL}(P \,\|\, Q) \ge \frac12 \log\frac{1}{4p(1-p)}$, so
  $\mathrm{KL}(P \,\|\, Q) \le \delta$ with $\delta \ge 0$ forces $p(1 - p) \ge e^{-2\delta}/4$.

**Reading.** For updates of relative entropy at most $\delta \ge 0$ each, in either direction, the
square root and the angle of the probability of every event change by at most $\sqrt\delta$ per
update; for $\delta = 0$ the probability cannot change. For $\delta > 0$, going from probability
$p < 1/2$ to $1/2$ takes at least $(\pi/4 - \theta(p))/\sqrt\delta$ updates, close to
$(\pi/4)/\sqrt\delta \approx 0.785/\sqrt\delta$ when $p$ is close to $0$; for $\delta = 1/100$ and
$p = 10^{-4}$ that is more than $7.75$, so at least $8$ updates. On two points and for
$0 \le p \le 1/2$, $n$ updates with $n \sqrt\delta \ge \pi/2$ are enough when the old law comes
first in the divergence, however small $p$ is; for $\delta = 1/100$ these are $16$ updates. With the
new law first and $0 < p < 1$, a single update with
$\mathrm{KL}(\text{new} \,\|\, \text{old}) \le \delta$ cannot reach $1/2$ when
$p(1 - p) < e^{-2\delta}/4$.

**Not claimed:** that a gradient method finds the direction of the construction; means of the
divergence over prompts; other penalties.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024, §14.3, Theorem 14.8, p. 282, with the binary divergence of (2.6) (not read; unverified).
* Chen, Kamath, Suh and Tse, \"Community Recovery in Graphs with Locality\", ICML 2016;
  arXiv:1602.03828, Section 2.4, equation (4) (not read; unverified).
* J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*,
  arXiv:1502.05477v5, Section 3; Proceedings of the 32nd International Conference on Machine
  Learning (ICML 2015), PMLR 37 (not read; unverified): policy updates whose relative entropy is
  bounded by a trust region.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open Real (arcsin sin cos log exp sqrt pi)
open scoped ENNReal Real

namespace MathlibExt.InformationTheory

/-! ### The angle of a probability -/

-- `log (cos t) ≤ - t ^ 2 / 2` for `0 ≤ t < π / 2`.
private theorem log_cos_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t < π / 2) : log (cos t) ≤ -(t ^ 2 / 2) := by
  set g : ℝ → ℝ := fun u ↦ log (cos u) + u ^ 2 / 2 with hg
  have hcos : ∀ u ∈ Ico (0 : ℝ) (π / 2), 0 < cos u := fun u hu ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have hderiv : ∀ u ∈ Ico (0 : ℝ) (π / 2), HasDerivAt g (-(Real.tan u) + u) u := by
    intro u hu
    have h1 := (Real.hasDerivAt_cos u).log (hcos u hu).ne'
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_id u).pow 2).div_const 2
    convert h1.add h2 using 1
    rw [Real.tan_eq_sin_div_cos]; ring
  have hanti : AntitoneOn g (Ico 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 (π / 2))
    · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      exact (hderiv u (Ioo_subset_Ico_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hderiv u (Ioo_subset_Ico_self hu)).deriv]
      linarith [Real.le_tan hu.1.le hu.2]
  have h := hanti ⟨le_rfl, by positivity⟩ ⟨ht0, ht⟩ ht0
  simp only [hg, Real.cos_zero, Real.log_one, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h
  linarith

-- The angle of a number of `[0, 1]` lies in `[0, π / 2]`.
private theorem arcsin_sqrt_mem (x : ℝ) : 0 ≤ arcsin √x ∧ arcsin √x ≤ π / 2 :=
  ⟨Real.arcsin_nonneg.2 (Real.sqrt_nonneg x), Real.arcsin_le_pi_div_two _⟩

-- The sine of the angle of `x ≤ 1` is `√x`.
private theorem sin_arcsin_sqrt {x : ℝ} (hx1 : x ≤ 1) : sin (arcsin √x) = √x :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) (Real.sqrt_le_one.2 hx1)

-- The cosine of the angle of `x ≥ 0` is `√(1 - x)`.
private theorem cos_arcsin_sqrt {x : ℝ} (hx0 : 0 ≤ x) : cos (arcsin √x) = √(1 - x) := by
  rw [Real.cos_arcsin, Real.sq_sqrt hx0]

-- Two points: the binary relative entropy is at least the squared difference of the angles.
private theorem sq_sub_le_binaryRelativeEntropy (x y : unitInterval) :
    ENNReal.ofReal ((arcsin √(x : ℝ) - arcsin √(y : ℝ)) ^ 2) ≤ binaryRelativeEntropy x y := by
  by_cases htop : binaryRelativeEntropy x y = ∞
  · rw [htop]; exact le_top
  rw [binaryRelativeEntropy_eq_top_iff] at htop
  push Not at htop
  obtain ⟨h0, h1⟩ := htop
  have hx0 := x.2.1
  have hx1 := x.2.2
  have hy0 := y.2.1
  have hy1 := y.2.2
  rcases hy0.eq_or_lt with hy | hy
  · have : y = 0 := Subtype.ext hy.symm
    have hx : x = 0 := h0 this
    simp [hx, this]
  rcases hy1.lt_or_eq with hy' | hy'
  swap
  · have : y = 1 := Subtype.ext hy'
    have hx : x = 1 := h1 this
    simp [hx, this]
  rw [binaryRelativeEntropy_eq_ofReal x y (fun h ↦ by simp [h] at hy)
    (fun h ↦ by simp [h] at hy')]
  apply ENNReal.ofReal_le_ofReal
  -- the affinity bound on two points
  obtain ⟨hB0, -, -, hB, -⟩ := InformationTheory.sharp_kl_affinity_gap
    (fun b : Bool ↦ if b then (x : ℝ) else 1 - x) (fun b : Bool ↦ if b then (y : ℝ) else 1 - y)
    (Bool.forall_bool.2 ⟨by simp only [Bool.false_eq_true, ite_false]; linarith,
      by simp only [ite_true]; linarith⟩)
    (Bool.forall_bool.2 ⟨by simp only [Bool.false_eq_true, ite_false]; linarith,
      by simp only [ite_true]; linarith⟩)
    (by simp) (by simp)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at hB0 hB
  -- the affinity is the cosine of the difference of the angles
  set t := arcsin √(x : ℝ) - arcsin √(y : ℝ) with ht
  have hcos : cos t = √((x : ℝ) * y) + √((1 - x) * (1 - y)) := by
    rw [ht, Real.cos_sub, sin_arcsin_sqrt hx1, sin_arcsin_sqrt hy1,
      cos_arcsin_sqrt hx0, cos_arcsin_sqrt hy0, Real.sqrt_mul hx0, Real.sqrt_mul (by linarith)]
    ring
  rw [← hcos] at hB0 hB
  have hxm := arcsin_sqrt_mem (x : ℝ)
  have hym := arcsin_sqrt_mem (y : ℝ)
  have habs : |t| < π / 2 := by
    have hle : |t| ≤ π / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [← Real.cos_abs, h, Real.cos_pi_div_two] at hB0
      exact absurd hB0 (lt_irrefl 0)
  have hlog := log_cos_le (abs_nonneg t) habs
  rw [Real.cos_abs, sq_abs] at hlog
  linarith

/-! ### Small updates move the angle little -/

-- Data processing to one event, in both directions.
private theorem binaryRelativeEntropy_event_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) :
    binaryRelativeEntropy ⟨P.real A, measureReal_nonneg, measureReal_le_one⟩
        ⟨Q.real A, measureReal_nonneg, measureReal_le_one⟩ ≤ InformationTheory.klDiv P Q ∧
      binaryRelativeEntropy ⟨Q.real A, measureReal_nonneg, measureReal_le_one⟩
        ⟨P.real A, measureReal_nonneg, measureReal_le_one⟩ ≤ InformationTheory.klDiv Q P := by
  classical
  have hf : Measurable (fun x : Ω ↦ decide (x ∈ A)) :=
    measurable_to_countable' fun b ↦ by
      cases b
      · convert hA.compl using 1; ext x; simp
      · convert hA using 1; ext x; simp
  have h := InformationTheory.weak_converse_binary_test P Q (Kernel.deterministic _ hf)
  have hreal : ∀ R : Measure Ω, (Kernel.deterministic _ hf ∘ₘ R).real {true} = R.real A := by
    intro R
    rw [Measure.deterministic_comp_eq_map, map_measureReal_apply hf (measurableSet_singleton _)]
    congr 1
    ext x; simp
  simp only [hreal] at h
  exact h

/-- **For probability measures $P, Q$, an event $A$ and $\delta \ge 0$, if
$\mathrm{KL}(P \,\|\, Q) \le \delta$ or $\mathrm{KL}(Q \,\|\, P) \le \delta$, then
$|\arcsin\sqrt{P(A)} - \arcsin\sqrt{Q(A)}| \le \sqrt\delta$ and
$|\sqrt{P(A)} - \sqrt{Q(A)}| \le \sqrt\delta$.** Let $P$ and $Q$ be probability measures on a
measurable space, $A$ a measurable set, $\delta \ge 0$, and $\mathrm{KL}$ the relative entropy in
nats, with values in $[0, \infty]$. If $\mathrm{KL}(P \,\|\, Q) \le \delta$ or
$\mathrm{KL}(Q \,\|\, P) \le \delta$, then

1. $|\arcsin\sqrt{P(A)} - \arcsin\sqrt{Q(A)}| \le \sqrt\delta$;
2. $|\sqrt{P(A)} - \sqrt{Q(A)}| \le \sqrt\delta$.

Source: derived here. -/
theorem abs_arcsin_sqrt_sub_le {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A) {δ : ℝ}
    (hδ : InformationTheory.klDiv P Q ≤ ENNReal.ofReal δ ∨
      InformationTheory.klDiv Q P ≤ ENNReal.ofReal δ) :
    |arcsin √(P.real A) - arcsin √(Q.real A)| ≤ √δ ∧ |√(P.real A) - √(Q.real A)| ≤ √δ := by
  have hev := binaryRelativeEntropy_event_le P Q hA
  have hsq : (arcsin √(P.real A) - arcsin √(Q.real A)) ^ 2 ≤ δ ∨
      (arcsin √(P.real A) - arcsin √(Q.real A)) ^ 2 ≤ 0 := by
    rcases hδ with h | h
    · have := (sq_sub_le_binaryRelativeEntropy _ _).trans (hev.1.trans h)
      exact (ENNReal.ofReal_le_ofReal_iff').1 this
    · have := (sq_sub_le_binaryRelativeEntropy _ _).trans (hev.2.trans h)
      rw [← sq_abs, abs_sub_comm, sq_abs] at this
      exact (ENNReal.ofReal_le_ofReal_iff').1 this
  have h1 : |arcsin √(P.real A) - arcsin √(Q.real A)| ≤ √δ := by
    rcases hsq with h | h
    · exact Real.abs_le_sqrt h
    · have : arcsin √(P.real A) - arcsin √(Q.real A) = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (sq_nonneg _))
      rw [this, abs_zero]; exact Real.sqrt_nonneg _
  refine ⟨h1, le_trans ?_ h1⟩
  have := Real.abs_sin_sub_sin_le (arcsin √(P.real A)) (arcsin √(Q.real A))
  rwa [sin_arcsin_sqrt (measureReal_le_one : P.real A ≤ 1),
    sin_arcsin_sqrt (measureReal_le_one : Q.real A ≤ 1)] at this

-- The angle of `1 / 2` is `π / 4`.
private theorem arcsin_sqrt_half : arcsin √(1 / 2 : ℝ) = π / 4 := by
  have h : √(1 / 2 : ℝ) = sin (π / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_div' 1 (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- **For probability measures $P_0, \dots, P_n$, an event $A$ and $\delta \ge 0$ such that each
update satisfies $\mathrm{KL}(P_k \,\|\, P_{k+1}) \le \delta$ or
$\mathrm{KL}(P_{k+1} \,\|\, P_k) \le \delta$, the angle $\arcsin\sqrt{P_k(A)}$ moves by at most
$n\sqrt\delta$, $\sqrt{P_n(A)} \le \sqrt{P_0(A)} + n\sqrt\delta$, and $P_n(A) \ge 1/2$ forces
$n\sqrt\delta \ge \pi/4 - \arcsin\sqrt{P_0(A)}$.** Let $P_0, P_1, \dots$ be probability measures on
a measurable space, $A$ a measurable set, $\delta \ge 0$ and $n \ge 0$, and suppose that for every
$k < n$, $\mathrm{KL}(P_k \,\|\, P_{k+1}) \le \delta$ or
$\mathrm{KL}(P_{k+1} \,\|\, P_k) \le \delta$, with $\mathrm{KL}$ the relative entropy in nats; the
direction may change from one update to the next. Write $\theta(x) = \arcsin \sqrt x$. Then:

1. $|\theta(P_n(A)) - \theta(P_0(A))| \le n \sqrt\delta$;
2. $\sqrt{P_n(A)} \le \sqrt{P_0(A)} + n \sqrt\delta$;
3. if $P_n(A) \ge 1/2$, then $\pi/4 - \theta(P_0(A)) \le n \sqrt\delta$; so for $\delta > 0$ and
   $P_0(A) = p < 1/2$, at least $(\pi/4 - \theta(p))/\sqrt\delta$ updates are needed.

Source: derived here. -/
theorem abs_arcsin_sqrt_sub_le_of_chain {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (P k)] {A : Set Ω} (hA : MeasurableSet A) {δ : ℝ} (n : ℕ)
    (hstep : ∀ k < n, InformationTheory.klDiv (P k) (P (k + 1)) ≤ ENNReal.ofReal δ ∨
      InformationTheory.klDiv (P (k + 1)) (P k) ≤ ENNReal.ofReal δ) :
    |arcsin √((P n).real A) - arcsin √((P 0).real A)| ≤ n * √δ ∧
      √((P n).real A) ≤ √((P 0).real A) + n * √δ ∧
      (1 / 2 ≤ (P n).real A → π / 4 - arcsin √((P 0).real A) ≤ n * √δ) := by
  have hθ : |arcsin √((P n).real A) - arcsin √((P 0).real A)| ≤ n * √δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (abs_arcsin_sqrt_sub_le (P (n + 1)) (P n) hA
        (hstep n (Nat.lt_succ_self n)).symm).1
      have h2 := ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      calc |arcsin √((P (n + 1)).real A) - arcsin √((P 0).real A)|
          ≤ |arcsin √((P (n + 1)).real A) - arcsin √((P n).real A)| +
            |arcsin √((P n).real A) - arcsin √((P 0).real A)| := abs_sub_le _ _ _
        _ ≤ √δ + n * √δ := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * √δ := by push_cast; ring
  refine ⟨hθ, ?_, fun hn ↦ ?_⟩
  · have := Real.abs_sin_sub_sin_le (arcsin √((P n).real A)) (arcsin √((P 0).real A))
    rw [sin_arcsin_sqrt (measureReal_le_one : (P n).real A ≤ 1),
      sin_arcsin_sqrt (measureReal_le_one : (P 0).real A ≤ 1)] at this
    have := (le_abs_self _).trans (this.trans hθ)
    linarith
  · have hmono : π / 4 ≤ arcsin √((P n).real A) := by
      rw [← arcsin_sqrt_half]
      exact Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hn)
    linarith [le_abs_self (arcsin √((P n).real A) - arcsin √((P 0).real A))]

/-! ### Equal steps of the angle on two points -/

-- Two points: the binary relative entropy is at most the chi-square divergence.
private theorem binaryRelativeEntropy_le_chiSq {x y : unitInterval} (hx1 : (x : ℝ) < 1)
    (hy0 : 0 < (y : ℝ)) (hy1 : (y : ℝ) < 1) :
    binaryRelativeEntropy x y ≤ ENNReal.ofReal (((x : ℝ) - y) ^ 2 / (y * (1 - y))) := by
  have hy0' : (y : unitInterval) ≠ 0 := fun h ↦ by simp [h] at hy0
  have hy1' : (y : unitInterval) ≠ 1 := fun h ↦ by simp [h] at hy1
  rw [binaryRelativeEntropy_eq_ofReal x y (fun h ↦ absurd h hy0') (fun h ↦ absurd h hy1')]
  apply ENNReal.ofReal_le_ofReal
  have hx0 := x.2.1
  have hchi : ((x : ℝ) - y) ^ 2 / (y * (1 - y)) =
      ((x : ℝ) - y) ^ 2 / y + ((1 - x) - (1 - y)) ^ 2 / (1 - y) := by
    field_simp [hy0.ne', (sub_pos.2 hy1).ne']
    ring
  rw [hchi]
  rcases hx0.eq_or_lt with h0 | h0
  · -- the first law puts no mass on the first point
    rw [← h0]
    have hy1' : (0 : ℝ) < 1 - y := sub_pos.2 hy1
    have e1 : (0 : ℝ) * log (0 / y) + (1 - 0) * log ((1 - 0) / (1 - y)) = log (1 / (1 - y)) := by
      simp
    have e2 : ((0 : ℝ) - y) ^ 2 / y + ((1 - 0) - (1 - y)) ^ 2 / (1 - y) = 1 / (1 - y) - 1 := by
      field_simp [hy0.ne', hy1'.ne']
      ring
    rw [e1, e2]
    exact Real.log_le_sub_one_of_pos (div_pos one_pos hy1')
  · -- both laws are interior: the bound of bounded densities
    set c := min (min (x : ℝ) (1 - x)) (min (y : ℝ) (1 - y)) with hcdef
    have hc : 0 < c := lt_min (lt_min h0 (by linarith)) (lt_min hy0 (by linarith))
    have hf : ∀ b : Bool, c ≤ (if b then (x : ℝ) else 1 - x) ∧
        (if b then (x : ℝ) else 1 - x) ≤ 1 := by
      refine Bool.forall_bool.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · linarith
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact x.2.2
    have hg : ∀ b : Bool, c ≤ (if b then (y : ℝ) else 1 - y) ∧
        (if b then (y : ℝ) else 1 - y) ≤ 1 := by
      refine Bool.forall_bool.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp only [Bool.false_eq_true, ite_false, ite_true]
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · linarith
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact y.2.2
    obtain ⟨-, -, hD, -⟩ := InformationTheory.bounded_density_divergences
      (fun _ : Bool ↦ (1 : ℝ)) _ _ (fun _ ↦ zero_le_one) hc hf hg (by simp) (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul] at hD
    linarith

-- `sin² a - sin² b = sin (a + b) sin (a - b)`.
private theorem sin_sq_sub_sin_sq (a b : ℝ) :
    sin a ^ 2 - sin b ^ 2 = sin (a + b) * sin (a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (-(sin a ^ 2)) * Real.sin_sq_add_cos_sq b +
    sin b ^ 2 * Real.sin_sq_add_cos_sq a

-- `sin² b (1 - sin² b) = sin² (2 b) / 4`.
private theorem sin_sq_mul_one_sub (b : ℝ) : sin b ^ 2 * (1 - sin b ^ 2) = sin (2 * b) ^ 2 / 4 := by
  rw [Real.sin_two_mul]
  linear_combination (-(sin b ^ 2)) * Real.sin_sq_add_cos_sq b

-- One step of the angle, old law first: the squared difference of the probabilities is at most
-- `4 s²` times the variance of the new one.
private theorem sq_sub_le_forward {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (has : a + s ≤ π / 4) :
    (sin a ^ 2 - sin (a + s) ^ 2) ^ 2 ≤
      4 * s ^ 2 * (sin (a + s) ^ 2 * (1 - sin (a + s) ^ 2)) := by
  rw [sin_sq_sub_sin_sq, sin_sq_mul_one_sub, show a - (a + s) = -s by ring, Real.sin_neg,
    show a + (a + s) = 2 * a + s by ring]
  have h1 : 0 ≤ sin (2 * a + s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 : sin (2 * a + s) ≤ sin (2 * (a + s)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have h3 : 0 ≤ sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith [Real.pi_pos])
  have h4 : sin s ≤ s := Real.sin_le hs
  have h5 : sin (2 * a + s) ^ 2 ≤ sin (2 * (a + s)) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have h6 : sin s ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h3 h4 2
  calc (sin (2 * a + s) * -sin s) ^ 2 = sin (2 * a + s) ^ 2 * sin s ^ 2 := by ring
    _ ≤ sin (2 * (a + s)) ^ 2 * s ^ 2 :=
        mul_le_mul h5 h6 (sq_nonneg _) (sq_nonneg _)
    _ = 4 * s ^ 2 * (sin (2 * (a + s)) ^ 2 / 4) := by ring

-- `sin (2 a + s) ≤ (3 / 2) sin (2 a)` for `0 ≤ s ≤ a` and `a + s ≤ π / 4`.
private theorem sin_two_mul_add_le {a s : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) (has : a + s ≤ π / 4) :
    sin (2 * a + s) ≤ 3 / 2 * sin (2 * a) := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, add_zero]
    have : 0 ≤ sin (2 * a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    linarith
  -- `sin (2 a + s) sin (2 s) ≤ sin (3 s) sin (2 a)`
  have hprod : sin (2 * a + s) * sin (2 * s) ≤ sin (3 * s) * sin (2 * a) := by
    have e1 : sin (2 * a + s) * sin (2 * s) = (cos (2 * a - s) - cos (2 * a + 3 * s)) / 2 := by
      rw [show 2 * a - s = (2 * a + s) - 2 * s by ring,
        show 2 * a + 3 * s = (2 * a + s) + 2 * s by ring, Real.cos_sub (2 * a + s) (2 * s),
        Real.cos_add (2 * a + s) (2 * s)]
      ring
    have e2 : sin (3 * s) * sin (2 * a) = (cos (2 * a - 3 * s) - cos (2 * a + 3 * s)) / 2 := by
      rw [Real.cos_sub (2 * a) (3 * s), Real.cos_add (2 * a) (3 * s)]
      ring
    rw [e1, e2]
    have : cos (2 * a - s) ≤ cos (2 * a - 3 * s) := by
      rw [← Real.cos_abs (2 * a - 3 * s)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith
  -- `sin (3 s) ≤ (3 / 2) sin (2 s)`
  have h3 : sin (3 * s) ≤ 3 / 2 * sin (2 * s) := by
    rw [Real.sin_three_mul, Real.sin_two_mul]
    have hss : 0 ≤ sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith [Real.pi_pos])
    have hc1 : cos s ≤ 1 := Real.cos_le_one s
    have hc0 : 0 ≤ cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by
      linarith [Real.pi_pos]⟩
    have hsq := Real.sin_sq_add_cos_sq s
    nlinarith [mul_nonneg hss (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * cos s + 1)
      (by linarith : (0 : ℝ) ≤ 1 - cos s))]
  have h2s : 0 < sin (2 * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have h2a : 0 ≤ sin (2 * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have := hprod.trans (mul_le_mul_of_nonneg_right h3 h2a)
  nlinarith

-- One step of the angle, new law first: the squared difference of the probabilities is at most
-- `9 s²` times the variance of the old one.
private theorem sq_sub_le_reverse {a s : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) (has : a + s ≤ π / 4) :
    (sin (a + s) ^ 2 - sin a ^ 2) ^ 2 ≤ 9 * s ^ 2 * (sin a ^ 2 * (1 - sin a ^ 2)) := by
  rw [sin_sq_sub_sin_sq, sin_sq_mul_one_sub, show a + s - a = s by ring,
    show a + s + a = 2 * a + s by ring]
  have h1 : 0 ≤ sin (2 * a + s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h2 := sin_two_mul_add_le hs hsa has
  have h3 : 0 ≤ sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith [Real.pi_pos])
  have h4 : sin s ≤ s := Real.sin_le hs
  have h5 : sin (2 * a + s) ^ 2 ≤ (3 / 2 * sin (2 * a)) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have h6 : sin s ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h3 h4 2
  calc (sin (2 * a + s) * sin s) ^ 2 = sin (2 * a + s) ^ 2 * sin s ^ 2 := by ring
    _ ≤ (3 / 2 * sin (2 * a)) ^ 2 * s ^ 2 := mul_le_mul h5 h6 (sq_nonneg _) (sq_nonneg _)
    _ = 9 * s ^ 2 * (sin (2 * a) ^ 2 / 4) := by ring

-- The probability `sin² (θ(p) + k s)` of the `k`-th law of the chain, `s = (π/4 - θ(p))/n`.
private noncomputable def angleStep (p : ℝ) (n k : ℕ) : unitInterval :=
  ⟨sin (arcsin √p + k * ((π / 4 - arcsin √p) / n)) ^ 2, sq_nonneg _, Real.sin_sq_le_one _⟩

-- The facts on the chain of angles used by both constructions.
private theorem angleStep_facts {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (n : ℕ)
    (hn : n = 0 → π / 4 ≤ arcsin √p) :
    ((angleStep p n 0 : ℝ) = p ∧ (angleStep p n n : ℝ) = 1 / 2) ∧
    ∀ k < n, 0 ≤ (π / 4 - arcsin √p) / n ∧ 0 ≤ arcsin √p + k * ((π / 4 - arcsin √p) / n) ∧
      arcsin √p + k * ((π / 4 - arcsin √p) / n) + (π / 4 - arcsin √p) / n ≤ π / 4 := by
  have hθ0 := (arcsin_sqrt_mem p).1
  have hθ : arcsin √p ≤ π / 4 := by
    rw [← arcsin_sqrt_half]; exact Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hp)
  have hsin4 : sin (π / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨⟨?_, ?_⟩, fun k hk ↦ ?_⟩
  · simp only [angleStep, Nat.cast_zero, zero_mul, add_zero]
    rw [sin_arcsin_sqrt (by linarith), Real.sq_sqrt hp0]
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · have : arcsin √p = π / 4 := le_antisymm hθ (hn h0)
      subst h0
      simp only [angleStep, Nat.cast_zero, zero_mul, add_zero, this, hsin4]
    · simp only [angleStep]
      rw [mul_div_cancel₀ _ (by exact_mod_cast h0.ne' : (n : ℝ) ≠ 0),
        show arcsin √p + (π / 4 - arcsin √p) = π / 4 by ring, hsin4]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
    have hs : 0 ≤ (π / 4 - arcsin √p) / n := div_nonneg (by linarith) hn0.le
    refine ⟨hs, by positivity, ?_⟩
    have hk1 : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
    have : (k : ℝ) * ((π / 4 - arcsin √p) / n) + (π / 4 - arcsin √p) / n ≤
        n * ((π / 4 - arcsin √p) / n) := by
      rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right hk1 hs
    rw [mul_div_cancel₀ _ hn0.ne'] at this
    linarith

-- For `0 < u ≤ π / 4`, `0 < sin² u ≤ 1 / 2`.
private theorem sin_sq_mem {u : ℝ} (hu0 : 0 < u) (hu : u ≤ π / 4) :
    0 < sin u ^ 2 ∧ sin u ^ 2 ≤ 1 / 2 := by
  have h1 : 0 < sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.pi_pos])
  have h2 : sin u ≤ sin (π / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      hu
  have h4 : sin (π / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨by positivity, h4 ▸ pow_le_pow_left₀ h1.le h2 2⟩

/-- **For $0 \le p \le 1/2$, $\delta \ge 0$ and $n \ge 0$ with
$2(\pi/4 - \arcsin\sqrt p) \le n\sqrt\delta$, there are probability laws $P_0, P_1, \dots$ on two
points with $P_0(A) = p$, $P_n(A) = 1/2$ and $\mathrm{KL}(P_k \,\|\, P_{k+1}) \le \delta$ for every
$k < n$, where $A$ is one of the points; for $k \le n$ their probabilities
$P_k(A) = \sin^2(\arcsin\sqrt p + k s)$ take equal steps $s = (\pi/4 - \arcsin\sqrt p)/n$ of the
angle.** Let $0 \le p \le 1/2$, $\delta \ge 0$ and $n \ge 0$ with
$2(\pi/4 - \theta(p)) \le n\sqrt\delta$, where $\theta(p) = \arcsin\sqrt p$, and let
$s = (\pi/4 - \theta(p))/n$, with $s = 0$ for $n = 0$. Then there are probability measures
$P_0, P_1, \dots$ on $\{\mathrm{false}, \mathrm{true}\}$ such that, with $A = \{\mathrm{true}\}$:

1. $P_k(A) = \sin^2(\theta(p) + k s)$ for every $k$;
2. $P_0(A) = p$ and $P_n(A) = 1/2$;
3. $\mathrm{KL}(P_k \,\|\, P_{k+1}) \le \delta$ for every $k < n$, with $\mathrm{KL}$ the relative
   entropy in nats.

For $0 \le k \le n$ the angle of $P_k(A)$ is $\theta(p) + k s$; for $k > n$ item 1 still gives the
probability, but neither its angle nor a bound on the divergence. Since $\theta(p) \ge 0$, the
condition holds whenever $n\sqrt\delta \ge \pi/2$, whatever $p$ is.

Source: derived here. -/
theorem exists_equal_angle_steps {p δ : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (n : ℕ)
    (hn : 2 * (π / 4 - arcsin √p) ≤ n * √δ) :
    ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
      (∀ k, (P k).real {true} = sin (arcsin √p + k * ((π / 4 - arcsin √p) / n)) ^ 2) ∧
      (P 0).real {true} = p ∧ (P n).real {true} = 1 / 2 ∧
      ∀ k < n, InformationTheory.klDiv (P k) (P (k + 1)) ≤ ENNReal.ofReal δ := by
  set θ := arcsin √p with hθdef
  set s := (π / 4 - θ) / n with hsdef
  have hθ0 := (arcsin_sqrt_mem p).1
  have hreal : ∀ k, (bernoulliMeasure true false (angleStep p n k)).real {true} =
      angleStep p n k := fun k ↦
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)
  have hfacts := angleStep_facts hp0 hp n (fun h0 ↦ by
    subst h0; simp only [Nat.cast_zero, zero_mul] at hn; linarith)
  refine ⟨fun k ↦ bernoulliMeasure true false (angleStep p n k), fun k ↦ inferInstance,
    fun k ↦ hreal k, by rw [hreal]; exact hfacts.1.1, by rw [hreal]; exact hfacts.1.2,
    fun k hk ↦ ?_⟩
  obtain ⟨hs, ha, has⟩ := hfacts.2 k hk
  simp only [← hθdef, ← hsdef] at hs ha has
  change binaryRelativeEntropy (angleStep p n k) (angleStep p n (k + 1)) ≤ ENNReal.ofReal δ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have h2s : 2 * s ≤ √δ := by
    rw [hsdef, mul_div_assoc', div_le_iff₀ hn0]; linarith
  rcases hs.eq_or_lt with h0 | h0
  · -- equal laws
    have : angleStep p n (k + 1) = angleStep p n k := by
      apply Subtype.ext
      simp only [angleStep, ← hθdef, ← hsdef]
      rw [← h0]; simp
    rw [this, binaryRelativeEntropy, InformationTheory.klDiv_self]
    exact zero_le
  set a := θ + k * s with ha_def
  have hnext : (angleStep p n (k + 1) : ℝ) = sin (a + s) ^ 2 := by
    simp only [angleStep, ← hθdef, ← hsdef, ha_def]; push_cast; ring_nf
  have hcur : (angleStep p n k : ℝ) = sin a ^ 2 := by
    simp only [angleStep, ← hθdef, ← hsdef]; rfl
  obtain ⟨hy0, hy1⟩ := sin_sq_mem (by linarith) has
  have hx1 : sin a ^ 2 < 1 := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, Real.sin_zero]; norm_num
    · linarith [(sin_sq_mem h (by linarith)).2]
  have hchi := binaryRelativeEntropy_le_chiSq (x := angleStep p n k) (y := angleStep p n (k + 1))
    (by rw [hcur]; exact hx1) (by rw [hnext]; exact hy0) (by rw [hnext]; linarith)
  refine hchi.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcur, hnext, div_le_iff₀ (by nlinarith)]
  have hstep := sq_sub_le_forward ha hs has
  have hδ0 : 0 ≤ δ := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (not_le.1 h).le] at h2s
    linarith
  have hδ : 4 * s ^ 2 ≤ δ := by
    have hsq : (2 * s) ^ 2 ≤ √δ ^ 2 := pow_le_pow_left₀ (by linarith) h2s 2
    rw [Real.sq_sqrt hδ0] at hsq
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hδ (by nlinarith : (0 : ℝ) ≤ sin (a + s) ^ 2 *
    (1 - sin (a + s) ^ 2))]

/-- **For $0 \le p \le 1/2$, $\delta \ge 0$ and $n \ge 0$ with
$3(\pi/4 - \arcsin\sqrt p) \le n\sqrt\delta$ and $\sqrt\delta \le 3\arcsin\sqrt p$, there are
probability laws $P_0, P_1, \dots$ on two points with $P_0(A) = p$, $P_n(A) = 1/2$ and
$\mathrm{KL}(P_{k+1} \,\|\, P_k) \le \delta$ for every $k < n$, where $A$ is one of the points; for
$k \le n$ their probabilities take equal steps of the angle.** Let $0 \le p \le 1/2$, $\delta \ge 0$
and $n \ge 0$ with $3(\pi/4 - \theta(p)) \le n\sqrt\delta$ and $\sqrt\delta \le 3\theta(p)$, where
$\theta(p) = \arcsin\sqrt p$, and let $s = (\pi/4 - \theta(p))/n$, with $s = 0$ for $n = 0$. Then
there are probability measures $P_0, P_1, \dots$ on $\{\mathrm{false}, \mathrm{true}\}$ such that,
with $A = \{\mathrm{true}\}$:

1. $P_k(A) = \sin^2(\theta(p) + k s)$ for every $k$;
2. $P_0(A) = p$ and $P_n(A) = 1/2$;
3. $\mathrm{KL}(P_{k+1} \,\|\, P_k) \le \delta$ for every $k < n$, with $\mathrm{KL}$ the relative
   entropy in nats.

For $0 \le k \le n$ the angle of $P_k(A)$ is $\theta(p) + k s$; for $k > n$ item 1 still gives the
probability, but neither its angle nor a bound on the divergence.

Source: derived here. -/
theorem exists_equal_angle_steps_rev {p δ : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (n : ℕ)
    (hn : 3 * (π / 4 - arcsin √p) ≤ n * √δ) (hθ : √δ ≤ 3 * arcsin √p) :
    ∃ P : ℕ → Measure Bool, (∀ k, IsProbabilityMeasure (P k)) ∧
      (∀ k, (P k).real {true} = sin (arcsin √p + k * ((π / 4 - arcsin √p) / n)) ^ 2) ∧
      (P 0).real {true} = p ∧ (P n).real {true} = 1 / 2 ∧
      ∀ k < n, InformationTheory.klDiv (P (k + 1)) (P k) ≤ ENNReal.ofReal δ := by
  set θ := arcsin √p with hθdef
  set s := (π / 4 - θ) / n with hsdef
  have hθ0 := (arcsin_sqrt_mem p).1
  have hreal : ∀ k, (bernoulliMeasure true false (angleStep p n k)).real {true} =
      angleStep p n k := fun k ↦
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)
  have hfacts := angleStep_facts hp0 hp n (fun h0 ↦ by
    subst h0; simp only [Nat.cast_zero, zero_mul] at hn; linarith)
  refine ⟨fun k ↦ bernoulliMeasure true false (angleStep p n k), fun k ↦ inferInstance,
    fun k ↦ hreal k, by rw [hreal]; exact hfacts.1.1, by rw [hreal]; exact hfacts.1.2,
    fun k hk ↦ ?_⟩
  obtain ⟨hs, ha, has⟩ := hfacts.2 k hk
  simp only [← hθdef, ← hsdef] at hs ha has
  change binaryRelativeEntropy (angleStep p n (k + 1)) (angleStep p n k) ≤ ENNReal.ofReal δ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have h3s : 3 * s ≤ √δ := by
    rw [hsdef, mul_div_assoc', div_le_iff₀ hn0]; linarith
  rcases hs.eq_or_lt with h0 | h0
  · -- equal laws
    have : angleStep p n (k + 1) = angleStep p n k := by
      apply Subtype.ext
      simp only [angleStep, ← hθdef, ← hsdef]
      rw [← h0]; simp
    rw [this, binaryRelativeEntropy, InformationTheory.klDiv_self]
    exact zero_le
  set a := θ + k * s with ha_def
  have hsa : s ≤ a := by
    have : (0 : ℝ) ≤ k * s := by positivity
    linarith
  have hnext : (angleStep p n (k + 1) : ℝ) = sin (a + s) ^ 2 := by
    simp only [angleStep, ← hθdef, ← hsdef, ha_def]; push_cast; ring_nf
  have hcur : (angleStep p n k : ℝ) = sin a ^ 2 := by
    simp only [angleStep, ← hθdef, ← hsdef]; rfl
  obtain ⟨hy0, hy1⟩ := sin_sq_mem (u := a + s) (by linarith) has
  obtain ⟨hx0, hx1⟩ := sin_sq_mem (u := a) (by linarith) (by linarith)
  have hchi := binaryRelativeEntropy_le_chiSq (x := angleStep p n (k + 1)) (y := angleStep p n k)
    (by rw [hnext]; linarith) (by rw [hcur]; exact hx0) (by rw [hcur]; linarith)
  refine hchi.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcur, hnext, div_le_iff₀ (by nlinarith)]
  have hstep := sq_sub_le_reverse hs hsa has
  have hδ0 : 0 ≤ δ := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (not_le.1 h).le] at h3s
    linarith
  have hδ : 9 * s ^ 2 ≤ δ := by
    have hsq : (3 * s) ^ 2 ≤ √δ ^ 2 := pow_le_pow_left₀ (by linarith) h3s 2
    rw [Real.sq_sqrt hδ0] at hsq
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hδ (by nlinarith : (0 : ℝ) ≤ sin a ^ 2 *
    (1 - sin a ^ 2))]

/-! ### One update, new law first -/

/-- **For probability measures $P, Q$ and an event $A$ with $P(A) = 1/2$ and $Q(A) = p$,
$0 < p < 1$, $\mathrm{KL}(P \,\|\, Q) \ge \frac12 \log\frac{1}{4p(1 - p)}$; so
$\mathrm{KL}(P \,\|\, Q) \le \delta$ with $\delta \ge 0$ forces $p(1 - p) \ge e^{-2\delta}/4$.** Let
$P$ and $Q$ be probability measures on a measurable space and $A$ a measurable set with $P(A) = 1/2$
and $Q(A) = p$, $0 < p < 1$, and let $\mathrm{KL}$ be the relative entropy in nats. Then:

1. $\mathrm{KL}(P \,\|\, Q) \ge \frac12 \log \frac{1}{4 p (1 - p)}$;
2. for every $\delta \ge 0$ with $\mathrm{KL}(P \,\|\, Q) \le \delta$,
   $p(1 - p) \ge e^{-2\delta}/4$.

Source: derived here, except that item 1 combines two known facts. With $d(a, b)$ the relative
entropy of the law on two points with probabilities $a, 1 - a$ with respect to the one with
$b, 1 - b$, the inequality $d(P(A), Q(A)) \le \mathrm{KL}(P \,\|\, Q)$ is the case of the test that
accepts on $A$ of the weak converse for binary testing: Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, author edition of August 16, 2024, §14.3, Theorem 14.8, p. 282,
with the binary divergence of (2.6) (not read; unverified); and the closed form
$d(1/2, p) = -\log(2\sqrt{p(1 - p)}) = \frac12 \log\frac{1}{4p(1 - p)}$ is: Chen, Kamath, Suh and
Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.4,
equation (4) (not read; unverified). Item 2 follows from item 1. -/
theorem klDiv_ge_of_measureReal_eq_half {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    {p : ℝ} (hPA : P.real A = 1 / 2) (hQA : Q.real A = p) (hp0 : 0 < p) (hp1 : p < 1) :
    ENNReal.ofReal (log (1 / (4 * p * (1 - p))) / 2) ≤ InformationTheory.klDiv P Q ∧
      ∀ δ : ℝ, 0 ≤ δ → InformationTheory.klDiv P Q ≤ ENNReal.ofReal δ →
        exp (-2 * δ) / 4 ≤ p * (1 - p) := by
  have hev := (binaryRelativeEntropy_event_le P Q hA).1
  have hp0' : (⟨Q.real A, measureReal_nonneg, measureReal_le_one⟩ : unitInterval) ≠ 0 :=
    fun h ↦ by have := congrArg Subtype.val h; simp only [Set.Icc.coe_zero] at this; linarith
  have hp1' : (⟨Q.real A, measureReal_nonneg, measureReal_le_one⟩ : unitInterval) ≠ 1 :=
    fun h ↦ by have := congrArg Subtype.val h; simp only [Set.Icc.coe_one] at this; linarith
  rw [binaryRelativeEntropy_eq_ofReal _ _ (fun h ↦ absurd h hp0') (fun h ↦ absurd h hp1')] at hev
  simp only [hPA, hQA] at hev
  have hform : 1 / 2 * log (1 / 2 / p) + (1 - 1 / 2) * log ((1 - 1 / 2) / (1 - p)) =
      log (1 / (4 * p * (1 - p))) / 2 := by
    have h1 : (0 : ℝ) < 1 - p := sub_pos.2 hp1
    refine (bernoulliKL_half_eq hp0 hp1).trans ?_
    rw [one_div, Real.log_inv, show 4 * p * (1 - p) = 2 ^ 2 * (p * (1 - p)) by ring,
      Real.log_mul (by norm_num) (mul_pos hp0 h1).ne', Real.log_mul two_ne_zero
        (Real.sqrt_pos.2 (mul_pos hp0 h1)).ne', Real.log_sqrt (mul_pos hp0 h1).le, Real.log_pow]
    push_cast
    ring
  rw [hform] at hev
  refine ⟨hev, fun δ hδ hKL ↦ ?_⟩
  have h := (ENNReal.ofReal_le_ofReal_iff hδ).1 (hev.trans hKL)
  have hpos : 0 < 4 * p * (1 - p) := by have := sub_pos.2 hp1; positivity
  have h2 : log (1 / (4 * p * (1 - p))) ≤ 2 * δ := by linarith
  rw [Real.log_le_iff_le_exp (by positivity), one_div, inv_le_comm₀ hpos (Real.exp_pos _),
    ← Real.exp_neg] at h2
  rw [show -2 * δ = -(2 * δ) by ring]
  linarith

end MathlibExt.InformationTheory
