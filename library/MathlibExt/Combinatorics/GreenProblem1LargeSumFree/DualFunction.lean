/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.Fourier.AddCircle.FejerKernel
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Exponential sums and bounded functions that are small on grids

Let `D`, `R` and `t` be natural numbers. Let `s` be a finite set of integers any two of which differ
by at most $2^D$, let `P` be a finite set of primes, let $u > 0$ and $2u^2 \le R$, and let
$64^t R \le |s|$. The main result, `exists_dual_small_on_grids`, gives a continuous function on the
circle $\mathbb{R}/2\pi\mathbb{Z}$ that is bounded by one, whose product with the conjugate of the
exponential sum of `s` has a real part with integral at least $t/5$, and whose absolute value has
mean at most $t/u$ over the points $x + 2\pi j/p$, $0 \le j < p$, for every `x` and all but at most
$2tu^2D$ of the primes `p` in `P`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LargeSumFreeSubsets

open AddCircle MeasureTheory Complex Finset
open scoped ComplexConjugate

noncomputable section

local notation "𝕋" => AddCircle (2 * Real.pi)

/-! ### The circle and exponential sums -/

/-- The number $2\pi$ is positive, as an instance for the circle of length $2\pi$. -/
local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- A continuous function on the circle $\mathbb{R}/2\pi\mathbb{Z}$ with values in a normed additive
commutative group is integrable for the normalized Haar measure. -/
lemma integrable_of_cont {E : Type*} [NormedAddCommGroup E] {f : AddCircle (2 * Real.pi) → E}
    (h : Continuous f) : Integrable f haarAddCircle :=
  integrableOn_univ.mp (h.continuousOn.integrableOn_compact isCompact_univ)

/-- The exponential sum $x \mapsto \sum_{n \in s} e^{inx}$ of a finite set $s$ of integers, as a
continuous function on the circle $\mathbb{R}/2\pi\mathbb{Z}$. -/
def expSum (s : Finset ℤ) : C(AddCircle (2 * Real.pi), ℂ) := ∑ n ∈ s, fourier n

/-- The value of `expSum s` at `x` is $\sum_{n \in s} e^{inx}$. -/
private lemma expSum_apply (s : Finset ℤ) (x : 𝕋) : expSum s x = ∑ n ∈ s, fourier n x :=
  ContinuousMap.sum_apply ..

/-- If $t \subseteq s$ are finite sets of integers with exponential sums $S_t$ and $S_s$, then
$\int \operatorname{Re}(\overline{S_s} S_t) = |t|$ for the normalized Haar measure of the circle. -/
theorem integral_conj_expSum_mul_expSum {s t : Finset ℤ} (h : t ⊆ s) :
    ∫ x, (conj (expSum s x) * expSum t x).re ∂haarAddCircle = t.card := by
  have hx (x : 𝕋) : conj (expSum s x) * expSum t x = ∑ n ∈ t, ∑ m ∈ s, fourier (n - m) x := by
    simp only [expSum_apply, map_sum, mul_comm, sum_mul_sum, sub_eq_add_neg, fourier_add,
      fourier_neg]
  have hi (n : ℤ) : Integrable (fourier n : C(𝕋, ℂ)) haarAddCircle :=
    integrable_of_cont (fourier n).continuous
  refine (integral_re (𝕜 := ℂ) (integrable_of_cont (by fun_prop))).trans ?_
  simp_rw [hx]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hi _]
  simp_rw [integral_finsetSum _ fun m _ => hi _, integral_fourier, sub_eq_zero]
  simp +contextual [sum_ite_eq, h _]

/-- If $S$ is the exponential sum of a finite set $s$ of integers, then $\int |S|^2 = |s|$ for the
normalized Haar measure of the circle. -/
private lemma integral_sq_norm_expSum (s : Finset ℤ) :
    ∫ x, ‖expSum s x‖ ^ 2 ∂haarAddCircle = s.card := by
  simpa [Complex.conj_mul', ← ofReal_pow] using integral_conj_expSum_mul_expSum (Subset.refl s)

/-! ### Entire functions on the unit circle -/

/-- If $\Phi$ is an entire function, then the mean of $\Phi(e^{ix})$ over the circle is $\Phi(0)$.
-/
private lemma integral_comp_fourier_one {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) :
    ∫ x : 𝕋, Φ (fourier 1 x) ∂haarAddCircle = Φ 0 := by
  rw [← (hΦ.diffContOnCl (s := Metric.ball 0 |1|)).circleAverage, Real.circleAverage,
    integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]
  simp [circleMap, toCircle]

/-- If $\Phi$ is an entire function and $\Phi(0)$ is real, then the integral of $|\Phi(e^{ix})|^2$
over the circle is at most twice that of $(\operatorname{Re} \Phi(e^{ix}))^2$. -/
private lemma integral_sq_norm_comp_le {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (h0 : (Φ 0).im = 0) :
    ∫ x : 𝕋, ‖Φ (fourier 1 x)‖ ^ 2 ∂haarAddCircle ≤
      2 * ∫ x : 𝕋, (Φ (fourier 1 x)).re ^ 2 ∂haarAddCircle := by
  have hc := hΦ.continuous
  have h : ∫ x : 𝕋, (Φ (fourier 1 x) ^ 2).re ∂haarAddCircle = (Φ 0 ^ 2).re :=
    (integral_re (𝕜 := ℂ) (integrable_of_cont (by fun_prop))).trans
      (congrArg Complex.re (integral_comp_fourier_one (hΦ.pow 2)))
  have he (z : ℂ) : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by
    rw [sq, mul_re]; linarith [Complex.sq_norm_sub_sq_re z]
  simp_rw [he] at h
  rw [integral_sub (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)),
    integral_const_mul, ← Complex.sq_norm_sub_sq_im, h0] at h
  linarith [sq_nonneg ‖Φ 0‖]

/-- For every continuous real function `g` on the circle and every `δ > 0` there is an entire
function $\Phi$ with $\Phi(0)$ real such that, for every `x`, the real part of $\Phi(e^{ix})$
differs from `g x` by less than `δ`. -/
private lemma exists_entire_re_near {g : 𝕋 → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧ (Φ 0).im = 0 ∧ ∀ x, |g x - (Φ (fourier 1 x)).re| < δ := by
  obtain ⟨q, hq, hgq⟩ := (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    span_fourier_closure_eq_top).exists_dist_lt (⟨fun x => (g x : ℂ), by fun_prop⟩ : C(𝕋, ℂ)) hδ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let Φ (z : ℂ) := ∑ n ∈ c.support, (if 0 ≤ n then c n else conj (c n)) * z ^ n.natAbs
  have hΦ (x : 𝕋) : ((c.sum fun n a => a • fourier n : C(𝕋, ℂ)) x).re = (Φ (fourier 1 x)).re := by
    simp only [Φ, Finsupp.sum, ContinuousMap.sum_apply, re_sum]
    refine sum_congr rfl fun n _ => ?_
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [toCircle_nsmul]
    · rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · simp [toCircle_nsmul, toCircle_neg, hk.ne']
  refine ⟨fun z => Φ z - (Φ 0).im * I, by fun_prop, by simp, fun x => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist x).trans_lt hgq
  rw [dist_eq_norm] at h
  simpa [hΦ] using (abs_re_le_norm _).trans_lt h

/-- If the real part of `w` is nonnegative, then $|1 - e^{-w}| \le |w|$. -/
private lemma norm_one_sub_exp_neg_le {w : ℂ} (hw : 0 ≤ w.re) : ‖1 - exp (-w)‖ ≤ ‖w‖ := by
  simpa using (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le (f := exp) (C := 1)
    (x := -w) (y := 0) (fun _ _ => differentiableAt_exp)
    (fun z hz => by simpa [norm_exp] using hz) (by simpa using hw) (by simp)

/-- If $c$ is a nonempty finite set of integers with exponential sum $S$, then there is an entire
function $\Psi$ such that $|\Psi(e^{ix})| + |S(x)| / (2|c|) \le 1$ for every $x$ and
$\int |1 - \Psi(e^{ix})|^2 \le 3/|c|$ for the normalized Haar measure of the circle. -/
private lemma exists_entire_norm_add_le {c : Finset ℤ} (hc : c.Nonempty) :
    ∃ Ψ : ℂ → ℂ, Differentiable ℂ Ψ ∧
      (∀ x : 𝕋, ‖Ψ (fourier 1 x)‖ + ‖expSum c x‖ / (2 * c.card) ≤ 1) ∧
      ∫ x : 𝕋, ‖1 - Ψ (fourier 1 x)‖ ^ 2 ∂haarAddCircle ≤ 3 / c.card := by
  have hN : (1 : ℝ) ≤ c.card := Nat.one_le_cast.mpr hc.card_pos
  set N := (c.card : ℝ)
  let r (x : 𝕋) : ℝ := ‖expSum c x‖ / N
  have hr0 (x : 𝕋) : 0 ≤ r x := by positivity
  have hr1 (x : 𝕋) : r x ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    simpa [expSum_apply] using norm_sum_le c fun n => fourier n x
  have hr2 : ∫ x, r x ^ 2 ∂haarAddCircle = 1 / N := by
    simp only [r, div_pow, integral_div, integral_sq_norm_expSum]
    change N / N ^ 2 = 1 / N; field_simp
  let δ := 1 / (16 * N)
  have hδ : δ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨Φ, hΦ, h0, hre⟩ := exists_entire_re_near (g := fun x => r x + δ) (by fun_prop)
    (show 0 < δ by positivity)
  have hΦc := hΦ.continuous
  have hle (x : 𝕋) : r x ≤ (Φ (fourier 1 x)).re := by linarith [(abs_lt.mp (hre x)).2]
  refine ⟨fun z => exp (-Φ z), by fun_prop, fun x => ?_, ?_⟩
  · have h : Real.exp (-r x) * (1 + r x) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      linarith [Real.add_one_le_exp (r x)]
    have h' := Real.exp_le_exp.mpr (neg_le_neg (hle x))
    rw [norm_exp, neg_re, show ‖expSum c x‖ / (2 * N) = r x / 2 by simp only [r]; ring]
    nlinarith [hr0 x, hr1 x]
  · have h1 : ∫ x : 𝕋, ‖1 - exp (-Φ (fourier 1 x))‖ ^ 2 ∂haarAddCircle ≤
        ∫ x : 𝕋, ‖Φ (fourier 1 x)‖ ^ 2 ∂haarAddCircle :=
      integral_mono (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)) fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_exp_neg_le ((hr0 x).trans (hle x))) 2
    have h2 : ∫ x : 𝕋, (Φ (fourier 1 x)).re ^ 2 ∂haarAddCircle ≤
        ∫ x, (r x ^ 2 + 8 * δ) ∂haarAddCircle := by
      refine integral_mono (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop))
        fun x => ?_
      dsimp only
      nlinarith [hr0 x, hr1 x, hle x, (abs_lt.mp (hre x)).1]
    rw [integral_add (integrable_of_cont (by fun_prop)) (integrable_const _), hr2] at h2
    have h3 : 2 * (1 / N + 8 * δ) = 3 / N := by simp only [δ]; field_simp; norm_num
    simp only [integral_const, probReal_univ, one_smul] at h2
    linarith [integral_sq_norm_comp_le hΦ h0]

/-! ### Sums of characters multiplied by entire functions -/

/-- The function $x \mapsto \sum_{n \in s} e^{inx} \Phi_n(e^{ix})$. -/
private def twistedSum (s : Finset ℤ) (Φ : ℤ → ℂ → ℂ) (x : 𝕋) : ℂ :=
  ∑ n ∈ s, fourier n x * Φ n (fourier 1 x)

/-- If the functions `Φ n` are entire, then `twistedSum s Φ` is continuous. -/
private lemma continuous_twistedSum (s : Finset ℤ) {Φ : ℤ → ℂ → ℂ}
    (hΦ : ∀ n, Differentiable ℂ (Φ n)) : Continuous (twistedSum s Φ) := by
  have hc (n : ℤ) := (hΦ n).continuous
  unfold twistedSum; fun_prop

/-- Let every element of `c` be less than every element of `a`, and let the functions `Φ n` be
entire. Then the integral of the product of `twistedSum a Φ` and the conjugate of the exponential
sum of `c` is zero. -/
private lemma integral_conj_expSum_mul_twistedSum {a c : Finset ℤ} (h : ∀ i ∈ c, ∀ j ∈ a, i < j)
    {Φ : ℤ → ℂ → ℂ} (hΦ : ∀ n, Differentiable ℂ (Φ n)) :
    ∫ x, conj (expSum c x) * twistedSum a Φ x ∂haarAddCircle = 0 := by
  have hc (n : ℤ) := (hΦ n).continuous
  simp only [expSum_apply, twistedSum, map_sum, sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_of_cont (by fun_prop)]
  refine sum_eq_zero fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => integrable_of_cont (by fun_prop)]
  refine sum_eq_zero fun j hj => ?_
  have hij := h i hi j hj
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hij.le)
  have he (x : 𝕋) : conj (fourier i x) * (fourier j x * Φ j (fourier 1 x)) =
      (fun z => z ^ k * Φ j z) (fourier 1 x) := by
    rw [← fourier_neg, ← mul_assoc, ← fourier_add, neg_add_eq_sub, hk]
    simp [toCircle_nsmul]
  have hd : Differentiable ℂ fun z => z ^ k * Φ j z := by fun_prop
  exact (integral_congr_ae (.of_forall he)).trans
    ((integral_comp_fourier_one hd).trans (by simp [show k ≠ 0 by omega]))

/-- Let $a$ and $b$ be finite sets of integers, $b$ nonempty, such that every element of $b$ is less
than every element of $a$ and $63|a| \le |b|$. Let $F(x) = \sum_{n \in a} e^{inx} \Phi_n(e^{ix})$
with entire functions $\Phi_n$, and let $|F| \le 1$ everywhere. Then there are entire functions
$\Phi'_n$ such that $F'(x) = \sum_{n \in b \cup a} e^{inx} \Phi'_n(e^{ix})$ satisfies $|F'| \le 1$
and $|F'| \le |F| + |S_b|/|b|$ everywhere and
$\int \operatorname{Re}(\overline{S_{b \cup a}} F') \ge
\int \operatorname{Re}(\overline{S_a} F) + 1/5$. Here $S_c$ is the exponential sum of $c$, and the
integrals are for the normalized Haar measure of the circle. -/
private lemma exists_twistedSum_union {a b : Finset ℤ} (hb : b.Nonempty)
    (hlt : ∀ i ∈ b, ∀ j ∈ a, i < j) (hab : 63 * a.card ≤ b.card) {Φ : ℤ → ℂ → ℂ}
    (hΦ : ∀ n, Differentiable ℂ (Φ n)) (hF1 : ∀ x, ‖twistedSum a Φ x‖ ≤ 1) :
    ∃ Φ' : ℤ → ℂ → ℂ, (∀ n, Differentiable ℂ (Φ' n)) ∧ (∀ x, ‖twistedSum (b ∪ a) Φ' x‖ ≤ 1) ∧
      (∀ x, ‖twistedSum (b ∪ a) Φ' x‖ ≤ ‖twistedSum a Φ x‖ + ‖expSum b x‖ / b.card) ∧
      ∫ x, (conj (expSum a x) * twistedSum a Φ x).re ∂haarAddCircle + 1 / 5 ≤
        ∫ x, (conj (expSum (b ∪ a) x) * twistedSum (b ∪ a) Φ' x).re ∂haarAddCircle := by
  have hd : Disjoint b a := disjoint_left.mpr fun i hi hj => (hlt i hi i hj).false
  obtain ⟨Ψ, hΨ, hΨ1, hΨ2⟩ := exists_entire_norm_add_le hb
  have hN : 0 < (b.card : ℝ) := Nat.cast_pos.mpr hb.card_pos
  have hNa : 63 * (a.card : ℝ) ≤ b.card := by exact_mod_cast hab
  set N := (b.card : ℝ)
  let F := twistedSum a Φ
  let G (x : 𝕋) := Ψ (fourier 1 x)
  have hF : Continuous F := continuous_twistedSum a hΦ
  have hG : Continuous G := hΨ.continuous.comp (fourier 1).continuous
  let Φ' (n : ℤ) (z : ℂ) : ℂ := if n ∈ a then Φ n z * Ψ z else 1 / ((2 * b.card : ℕ) : ℂ)
  have hΦ' (n : ℤ) : Differentiable ℂ (Φ' n) := by
    by_cases hn : n ∈ a
    · simp only [Φ', hn, ite_true]; exact (hΦ n).mul hΨ
    · simp [Φ', hn]
  have hF' (x : 𝕋) : twistedSum (b ∪ a) Φ' x =
      F x * G x + expSum b x / ((2 * b.card : ℕ) : ℂ) := by
    rw [twistedSum, sum_union hd, add_comm, expSum_apply, sum_div]
    refine congrArg₂ _ ?_ (sum_congr rfl fun n hn => ?_)
    · simp only [F, G, twistedSum, sum_mul]
      exact sum_congr rfl fun n hn => by simp [Φ', hn, mul_assoc]
    · simp [Φ', disjoint_left.mp hd hn, div_eq_mul_inv]
  have hle (x : 𝕋) : ‖twistedSum (b ∪ a) Φ' x‖ ≤ ‖F x‖ * ‖G x‖ + ‖expSum b x‖ / (2 * N) := by
    rw [hF']; exact (norm_add_le _ _).trans_eq (by simp [N])
  refine ⟨Φ', hΦ', fun x => ?_, fun x => ?_, ?_⟩
  · refine (hle x).trans (le_trans ?_ (hΨ1 x))
    gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (hF1 x)
  · refine (hle x).trans (add_le_add (mul_le_of_le_one_right (norm_nonneg _) ?_) ?_)
    · exact (le_add_of_nonneg_right (by positivity)).trans (hΨ1 x)
    · gcongr; linarith
  have h0 : ∫ x, (conj (expSum b x) * (F x * G x)).re ∂haarAddCircle = 0 := by
    have hFG (x : 𝕋) : F x * G x = twistedSum a (fun n z => Φ n z * Ψ z) x := by
      simp [F, G, twistedSum, sum_mul, mul_assoc]
    refine (integral_re (𝕜 := ℂ) (integrable_of_cont (by fun_prop))).trans ?_
    simp_rw [hFG]
    exact congrArg Complex.re (integral_conj_expSum_mul_twistedSum hlt fun n => (hΦ n).mul hΨ)
  have hp (x : 𝕋) : (conj (expSum a x) * F x).re
      - (5 / N * ‖expSum a x‖ ^ 2 + N / 20 * ‖1 - G x‖ ^ 2) + (conj (expSum b x) * (F x * G x)).re
      + (conj (expSum (b ∪ a) x) * expSum b x).re / ((2 * b.card : ℕ) : ℝ) ≤
      (conj (expSum (b ∪ a) x) * twistedSum (b ∪ a) Φ' x).re := by
    have hS : expSum (b ∪ a) x = expSum b x + expSum a x := by
      simp only [expSum_apply, sum_union hd]
    have h1 : conj (expSum (b ∪ a) x) * twistedSum (b ∪ a) Φ' x = conj (expSum a x) * F x
        - conj (expSum a x) * F x * (1 - G x) + conj (expSum b x) * (F x * G x)
        + conj (expSum (b ∪ a) x) * expSum b x / ((2 * b.card : ℕ) : ℂ) := by
      rw [hF', mul_add, ← mul_div_assoc, hS, map_add]; ring
    have h2 : (conj (expSum a x) * F x * (1 - G x)).re ≤ ‖expSum a x‖ * ‖1 - G x‖ := by
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_conj]
      gcongr; exact mul_le_of_le_one_right (norm_nonneg _) (hF1 x)
    have h3 : ‖expSum a x‖ * ‖1 - G x‖ ≤
        5 / N * ‖expSum a x‖ ^ 2 + N / 20 * ‖1 - G x‖ ^ 2 := by
      field_simp; nlinarith [sq_nonneg (10 * ‖expSum a x‖ - N * ‖1 - G x‖)]
    rw [h1, add_re, add_re, sub_re, div_natCast_re]
    linarith
  have hc := continuous_twistedSum (b ∪ a) hΦ'
  have hI := integral_mono (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)) hp
  rw [integral_add (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)),
    integral_add (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)),
    integral_sub (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)),
    integral_add (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_div, h0, integral_sq_norm_expSum,
    integral_conj_expSum_mul_expSum subset_union_left] at hI
  have h1 : 5 / N * (a.card : ℝ) ≤ 5 / 63 := by field_simp; linarith
  have h2 : N / 20 * ∫ x, ‖1 - G x‖ ^ 2 ∂haarAddCircle ≤ 3 / 20 :=
    (mul_le_mul_of_nonneg_left hΨ2 (by positivity)).trans_eq (by field_simp)
  have h3 : (b.card : ℝ) / ((2 * b.card : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
  rw [h3] at hI
  linarith

/-- Every finite set `s` of integers has, for every `k ≤ |s|`, a subset `a` of `k` elements such
that every element of `s` that is not in `a` is less than every element of `a`. -/
private lemma exists_subset_card_eq_forall_lt (s : Finset ℤ) {k : ℕ} (hk : k ≤ s.card) :
    ∃ a ⊆ s, a.card = k ∧ ∀ i ∈ s \ a, ∀ j ∈ a, i < j := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨∅, Subset.rfl, (Nat.le_zero.mp hk).symm, by simp⟩
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => (hm m h).false
    rw [card_insert_of_notMem hms] at hk
    rcases hk.lt_or_eq with h | rfl
    · obtain ⟨a, ha, hc, hlt⟩ := ih (Nat.lt_succ_iff.mp h)
      refine ⟨a, ha.trans (subset_insert _ _), hc, fun i hi j hj => ?_⟩
      obtain ⟨h, hi⟩ := mem_sdiff.mp hi
      rcases mem_insert.mp h with rfl | h
      · exact hm j (ha hj)
      · exact hlt i (mem_sdiff.mpr ⟨h, hi⟩) j hj
    · exact ⟨insert m s, Subset.rfl, card_insert_of_notMem hms, by simp⟩

/-- Let $R$ and $t$ be natural numbers, $R > 0$, and let $s$ be a finite set of integers with
$64^t R \le |s|$ and exponential sum $S$. Then there are subsets $c_i$ of $s$ for $0 \le i < t$,
each with at least $R$ elements, and entire functions $\Phi_n$ such that
$F(x) = \sum_{n \in s} e^{inx} \Phi_n(e^{ix})$ satisfies $|F| \le 1$ and
$|F| \le \sum_{0 \le i < t} |S_i| / |c_i|$ everywhere, where $S_i$ is the exponential sum of $c_i$,
and $\int \operatorname{Re}(\overline{S} F) \ge t/5$ for the normalized Haar measure of the circle.
-/
private lemma exists_dual_twistedSum {R : ℕ} (hR : 0 < R) (t : ℕ) (s : Finset ℤ)
    (hs : 64 ^ t * R ≤ s.card) :
    ∃ (c : ℕ → Finset ℤ) (Φ : ℤ → ℂ → ℂ), (∀ i < t, c i ⊆ s ∧ R ≤ (c i).card) ∧
      (∀ n, Differentiable ℂ (Φ n)) ∧ (∀ x, ‖twistedSum s Φ x‖ ≤ 1) ∧
      (∀ x, ‖twistedSum s Φ x‖ ≤ ∑ i ∈ range t, ‖expSum (c i) x‖ / (c i).card) ∧
      (t : ℝ) / 5 ≤ ∫ x, (conj (expSum s x) * twistedSum s Φ x).re ∂haarAddCircle := by
  induction t generalizing s with
  | zero =>
    exact ⟨fun _ => ∅, 0, by simp, fun _ => differentiable_const 0, by simp [twistedSum],
      by simp [twistedSum], by simp [twistedSum]⟩
  | succ t ih =>
    rw [pow_succ', mul_assoc] at hs
    have hR' : R ≤ 64 ^ t * R := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨a, ha, hac, hlt⟩ := exists_subset_card_eq_forall_lt s (Nat.div_le_self s.card 64)
    have hb : (s \ a).card = s.card - s.card / 64 := by rw [card_sdiff_of_subset ha, hac]
    obtain ⟨c, Φ, hc, hΦ, hF1, hF2, hF3⟩ := ih a (by omega)
    obtain ⟨Φ', hΦ', h1, h2, h3⟩ :=
      exists_twistedSum_union (b := s \ a) (card_pos.mp (by omega)) hlt (by omega) hΦ hF1
    rw [sdiff_union_of_subset ha] at h1 h2 h3
    refine ⟨fun | 0 => s \ a | i + 1 => c i, Φ', ?_, hΦ', h1, fun x => ?_, ?_⟩
    · rintro (_ | i) hi
      · exact ⟨sdiff_subset, by dsimp only; omega⟩
      · exact ⟨(hc i (by omega)).1.trans ha, (hc i (by omega)).2⟩
    · rw [sum_range_succ']
      exact (h2 x).trans (add_le_add (hF2 x) le_rfl)
    · push_cast; linarith

/-! ### Exponential sums on grids -/

/-- The point $2\pi j/p$ of the circle $\mathbb{R}/2\pi\mathbb{Z}$; it is $0$ if $p = 0$. -/
def gridPoint (p j : ℕ) : AddCircle (2 * Real.pi) := (((j : ℝ) * (2 * Real.pi) / (p : ℝ) : ℝ) : 𝕋)

/-- If the positive integer $p$ does not divide $n$, then
$\sum_{0 \le j < p} e^{in(x + 2\pi j/p)} = 0$ for every $x$. -/
lemma sum_fourier_add_gridPoint (x : AddCircle (2 * Real.pi)) (n : ℤ) {p : ℕ} (hp : 0 < p)
    (hn : ¬ (p : ℤ) ∣ n) :
    ∑ j ∈ range p, fourier n (x + gridPoint p j) = 0 := by
  let z := Complex.exp (2 * Real.pi * I / p)
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp _ hp.ne'
  have h₁ : z ^ n ≠ 1 := mt (hz.zpow_eq_one_iff_dvd n).mp hn
  have h₂ : (z ^ n) ^ p = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    zpow_natCast, hz.pow_eq_one, one_zpow]
  have hs : (∑ j ∈ range p, (z ^ n) ^ j) = 0 := by
    have h := geom_sum_mul (z ^ n) p
    rw [h₂, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h₁)
  have hgrid (j : ℕ) : fourier n (x + gridPoint p j) = fourier n x * (z ^ n) ^ j := by
    have hh : fourier n (gridPoint p j) = (z ^ n) ^ j := by
      rw [gridPoint, fourier_coe_apply, show z = _ from rfl, ← Complex.exp_int_mul,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; field_simp [Real.pi_ne_zero]
    rw [← hh]
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  simp_rw [hgrid, ← Finset.mul_sum, hs, mul_zero]

/-- The set of the pairs of elements of `c` whose difference is divisible by `p`. -/
private def congruentPairs (c : Finset ℤ) (p : ℕ) : Finset (ℤ × ℤ) :=
  {q ∈ c ×ˢ c | (p : ℤ) ∣ q.2 - q.1}

/-- For `p > 0`, the sum of `‖expSum c‖ ^ 2` over the points $x + 2\pi j/p$, $0 \le j < p$, is at
most `p * |congruentPairs c p|`. -/
private lemma sum_sq_norm_expSum_le (c : Finset ℤ) {p : ℕ} (hp : 0 < p) (x : 𝕋) :
    ∑ j ∈ range p, ‖expSum c (x + gridPoint p j)‖ ^ 2 ≤ p * (congruentPairs c p).card := by
  have he (y : 𝕋) : (‖expSum c y‖ ^ 2 : ℂ) = ∑ q ∈ c ×ˢ c, fourier (q.2 - q.1) y := by
    rw [← Complex.conj_mul', expSum_apply, map_sum, sum_mul_sum, sum_product]
    simp only [← fourier_neg, ← fourier_add, neg_add_eq_sub]
  have h : ((∑ j ∈ range p, ‖expSum c (x + gridPoint p j)‖ ^ 2 : ℝ) : ℂ) =
      ∑ q ∈ congruentPairs c p, ∑ j ∈ range p, fourier (q.2 - q.1) (x + gridPoint p j) := by
    push_cast
    simp_rw [he]
    rw [sum_comm, congruentPairs, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · rfl
    · exact sum_fourier_add_gridPoint x _ hp hq
  refine (Real.le_norm_self _).trans ?_
  rw [← Complex.norm_real, h]
  refine (norm_sum_le_of_le _ fun q _ => norm_sum_le _ _).trans_eq ?_
  simp [mul_comm]

/-- Let `u > 0`, `D ≥ 0` and `2 * u ^ 2 ≤ |c|`, let the members of `P` be positive, and, for each
pair of distinct `i` and `j` in `c`, let at most `D` of them divide `j - i`. Then, for some set `T`
of at most `2 * u ^ 2 * D` numbers, every `p` in `P` but not in `T` and every `x`, the sum of
`‖expSum c‖` over the points $x + 2\pi j/p$, $0 \le j < p$, multiplied by `u`, is at most `p * |c|`.
-/
private lemma exists_card_le_forall_sum_le (c : Finset ℤ) {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p) (hc : 2 * u ^ 2 ≤ c.card)
    (hd : ∀ i ∈ c, ∀ j ∈ c, i ≠ j → (({p ∈ P | (p : ℤ) ∣ j - i} : Finset ℕ).card : ℝ) ≤ D) :
    ∃ T : Finset ℕ, (T.card : ℝ) ≤ 2 * u ^ 2 * D ∧ ∀ p ∈ P \ T, ∀ x : 𝕋,
      u * ∑ j ∈ range p, ‖expSum c (x + gridPoint p j)‖ ≤ p * c.card := by
  have hc0 : 0 < (c.card : ℝ) := lt_of_lt_of_le (by positivity) hc
  let T := {p ∈ P | (c.card : ℝ) ^ 2 < u ^ 2 * (congruentPairs c p).card}
  refine ⟨T, ?_, fun p hpT x => ?_⟩
  · have hsum : ∑ p ∈ T, ((congruentPairs c p).card : ℝ) ≤ T.card * c.card + D * c.card ^ 2 := by
      have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := c ×ˢ c)
        fun (p : ℕ) (q : ℤ × ℤ) => (p : ℤ) ∣ q.2 - q.1
      calc ∑ p ∈ T, ((congruentPairs c p).card : ℝ)
          = ∑ q ∈ c ×ˢ c, (({p ∈ T | (p : ℤ) ∣ q.2 - q.1} : Finset ℕ).card : ℝ) := by
            exact_mod_cast h
        _ ≤ ∑ q ∈ c ×ˢ c, ((if q.1 = q.2 then (T.card : ℝ) else 0) + D) := by
            refine sum_le_sum fun q hq => ?_
            obtain ⟨h1, h2⟩ := mem_product.mp hq
            split_ifs with h
            · exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (le_add_of_nonneg_right hD)
            · rw [zero_add]
              exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
                (filter_subset _ _)))).trans (hd _ h1 _ h2 h)
        _ = _ := by rw [sum_add_distrib, sum_product]; simp; ring
    have h : T.card * (c.card : ℝ) ^ 2 ≤ u ^ 2 * ∑ p ∈ T, ((congruentPairs c p).card : ℝ) := by
      rw [Finset.mul_sum, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun p h => (mem_filter.mp h).2.le
    refine le_of_mul_le_mul_right (a := (c.card : ℝ) ^ 2) ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg u),
      mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (T.card : ℝ) * c.card)]
  · obtain ⟨hpP, hpT⟩ := mem_sdiff.mp hpT
    have h : u ^ 2 * (congruentPairs c p).card ≤ (c.card : ℝ) ^ 2 :=
      not_lt.mp fun h => hpT (mem_filter.mpr ⟨hpP, h⟩)
    have h1 := sq_sum_le_card_mul_sum_sq (s := range p)
      (f := fun j => ‖expSum c (x + gridPoint p j)‖)
    have h2 := sum_sq_norm_expSum_le c (hp p hpP) x
    rw [card_range] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ u ^ 2 * (p * (p * (congruentPairs c p).card)) := by
          rw [mul_pow]; gcongr; exact h1.trans (by gcongr)
      _ = p ^ 2 * (u ^ 2 * (congruentPairs c p).card) := by ring
      _ ≤ _ := by rw [mul_pow]; gcongr

/-! ### Bounded functions that are small on grids -/

/-- If `P` is a finite set of primes and `n` is a nonzero integer with `|n| ≤ 2 ^ D`, then at most
`D` members of `P` divide `n`. -/
private lemma card_filter_dvd_le {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) {n : ℤ} (hn : n ≠ 0)
    {D : ℕ} (hD : n.natAbs ≤ 2 ^ D) : ({p ∈ P | (p : ℤ) ∣ n} : Finset ℕ).card ≤ D := by
  have hs : ({p ∈ P | (p : ℤ) ∣ n} : Finset ℕ) ⊆ n.natAbs.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1, Int.natCast_dvd.mp (mem_filter.mp h).2,
      Int.natAbs_ne_zero.mpr hn⟩
  refine (card_le_card hs).trans ((Nat.pow_le_pow_iff_right one_lt_two).mp ?_)
  calc
    _ ≤ ∏ p ∈ n.natAbs.primeFactors, p :=
      pow_card_le_prod _ _ _ fun p h => (Nat.prime_of_mem_primeFactors h).two_le
    _ ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := hD

/-- Let $s$ be a finite set of integers any two of which differ by at most $2^D$ for a natural
number $D$, let $P$ be a finite set of primes, let $u > 0$, and let $R$ and $t$ be natural numbers
with $2u^2 \le R$ and $64^t R \le |s|$. Then there are a set $T$ of at most $2tu^2D$ natural numbers
and a continuous function $F$ on the circle such that: the mean of $|F|$ over the points
$x + 2\pi j/p$, $0 \le j < p$, is at most $t/u$ for every $x$ and every $p$ in $P$ but not in $T$;
$|F| \le 1$ everywhere; and $\int \operatorname{Re}(\overline{S} F) \ge t/5$ for the normalized Haar
measure, where $S$ is the exponential sum of $s$. -/
theorem exists_dual_small_on_grids (s : Finset ℤ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (D : ℕ) (hd : ∀ i ∈ s, ∀ j ∈ s, (j - i).natAbs ≤ 2 ^ D)
    {u : ℝ} (hu : 0 < u) (R : ℕ) (hR : 2 * u ^ 2 ≤ (R : ℝ)) (t : ℕ) (hN : 64 ^ t * R ≤ s.card) :
    ∃ (T : Finset ℕ) (F : C(AddCircle (2 * Real.pi), ℂ)), (T.card : ℝ) ≤ t * (2 * u ^ 2 * D) ∧
      (∀ p ∈ P \ T, ∀ x, u * ∑ j ∈ range p, ‖F (x + gridPoint p j)‖ ≤ p * t) ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      (t : ℝ) / 5 ≤ ∫ x, (conj (expSum s x) * F x).re ∂haarAddCircle := by
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨c, Φ, hc, hΦ, hF1, hF2, hF3⟩ := exists_dual_twistedSum (Nat.cast_pos.mp hR0) t s hN
  have hT (i : ℕ) (hi : i < t) := exists_card_le_forall_sum_le (c i) hu (Nat.cast_nonneg D) P
    (fun p h => (hp p h).pos) (hR.trans (Nat.cast_le.mpr (hc i hi).2)) fun j hj k hk hjk =>
      Nat.cast_le.mpr (card_filter_dvd_le hp (sub_ne_zero.mpr hjk.symm)
        (hd j ((hc i hi).1 hj) k ((hc i hi).1 hk)))
  choose! T hT hsmall using hT
  refine ⟨(range t).biUnion T, ⟨twistedSum s Φ, continuous_twistedSum s hΦ⟩, ?_, fun p hpT x => ?_,
    hF1, hF3⟩
  · calc
      _ ≤ ∑ i ∈ range t, ((T i).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ range t, 2 * u ^ 2 * D := sum_le_sum fun i hi => hT i (mem_range.mp hi)
      _ = _ := by simp
  · obtain ⟨hpP, hpT⟩ := mem_sdiff.mp hpT
    calc
      _ ≤ u * ∑ j ∈ range p, ∑ i ∈ range t, ‖expSum (c i) (x + gridPoint p j)‖ / (c i).card := by
        gcongr; exact hF2 _
      _ = ∑ i ∈ range t, u * (∑ j ∈ range p, ‖expSum (c i) (x + gridPoint p j)‖) / (c i).card := by
        rw [sum_comm, Finset.mul_sum]; simp only [sum_div, mul_div_assoc]
      _ ≤ ∑ _i ∈ range t, (p : ℝ) := sum_le_sum fun i hi =>
        div_le_of_le_mul₀ (by positivity) (by positivity) (hsmall i (mem_range.mp hi) p
          (mem_sdiff.mpr ⟨hpP, fun h => hpT (mem_biUnion.mpr ⟨i, hi, h⟩)⟩) x)
      _ = _ := by simp [mul_comm]

end

end MathlibExt.Combinatorics.LargeSumFreeSubsets
