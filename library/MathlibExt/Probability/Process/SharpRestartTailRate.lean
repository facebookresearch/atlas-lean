/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Reliability.IntegratedHazardClock
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tail decay under deterministic restart

A time has a whole number of failed attempts followed by a fractional period. The latter
leaves a bounded, generally nonconstant correction to the logarithmic decay. Tail comparison
uses strict survival (completion at the timer wins); no mean completion time is compared.
-/

noncomputable section

namespace ProbabilityTheory.RestartTail

open MeasureTheory Filter Set Real Finset
open scoped Topology ENNReal

private abbrev blocks (a t : ℝ) := ⌊t / a⌋₊
private abbrev phase (a t : ℝ) := t - (blocks a t : ℝ) * a

/-- **Survival through repeated deterministic deadlines.** Write $t=na+u$ with $0\le u<a$.
For iid attempts, the first $n$ must exceed $a$ and the next must exceed $u$. Use for
$a>0$, $t\ge0$ and a strict survival function $S$.

Source: I. Eliazar and S. Reuveni, *Tail-behavior roadmap for sharp restart*,
[§3, (2), p. 5](https://arxiv.org/pdf/2004.09289v2#page=5). -/
@[expose] public def survival (S : ℝ → ℝ) (a t : ℝ) : ℝ :=
  S a ^ ⌊t / a⌋₊ * S (t - (⌊t / a⌋₊ : ℝ) * a)

/-- **Decay rate set by one restart period.** The negative logarithm of survival through
one whole trial, divided by the timer length. Use with positive timer and positive survival
at the timer; no density is required. For a hazard clock this is its mean hazard on $[0,a]$.

Source: Eliazar and Reuveni,
[§6, (8), p. 10](https://arxiv.org/pdf/2004.09289v2#page=10). -/
@[expose] public def rate (S : ℝ → ℝ) (a : ℝ) : ℝ := -log (S a) / a

private lemma range_phase {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : phase a t ∈ Ico 0 a := by
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))), ?_⟩
  have H := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t / a)); dsimp only [phase, blocks]; linarith

private lemma phase_blocks {a u : ℝ} (ha : 0 < a) (hu : u ∈ Ico 0 a) (n : ℕ) :
    blocks a (n * a + u) = n ∧ phase a (n * a + u) = u := by
  have e : ((n : ℝ) * a + u) / a = u / a + n := by field_simp; ring
  have f : ⌊u / a⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one ha).mpr hu.2)
  have h : blocks a (n * a + u) = n := by
    change ⌊(_ + _) / a⌋₊ = n; rw [e, Nat.floor_add_natCast (div_nonneg hu.1 ha.le), f, zero_add]
  exact ⟨h, by unfold phase; rw [h]; ring⟩

/-- **Survival event for independent attempts.** With iid trial durations, the event of
surviving all full periods and the last partial one has exactly the block survival probability.
The strict inequalities also cover atoms at the deadline, and a zero chance of success per
trial does not assign a spurious finite completion time.

Source: Eliazar and Reuveni,
[§3, (2), p. 5](https://arxiv.org/pdf/2004.09289v2#page=5),
proved here for real-valued iid trial durations without a density. -/
public theorem attempts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (X : ℕ → Ω → ℝ) (ind : iIndepFun X P)
    (iid : ∀ i, MeasurePreserving (X i) P μ) (a t : ℝ) :
    P.real {ω | (∀ i < ⌊t / a⌋₊, a < X i ω) ∧ t - (⌊t / a⌋₊:ℝ) * a < X ⌊t / a⌋₊ ω} =
      survival (fun s ↦ μ.real (Ioi s)) a t := by
  let n := blocks a t
  let b (i : ℕ) := if i = n then phase a t else a
  have E : {ω | (∀ i < n, a < X i ω) ∧ phase a t < X n ω} =
      ⋂ i ∈ Finset.range (n + 1), X i ⁻¹' Ioi (b i) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · rintro ⟨h, k⟩ i hi; by_cases e : i = n
      · simpa [e, b] using k
      · simpa [b, e] using h i (by omega)
    · intro h; exact ⟨fun i hi ↦ by simpa [b, hi.ne] using h i (by omega),
        by simpa [b] using h n (by omega)⟩
  change P.real _ = μ.real (Ioi a) ^ n * μ.real (Ioi (phase a t))
  rw [E, measureReal_def, ind.measure_inter_preimage_eq_mul _ (fun _ _ ↦ measurableSet_Ioi),
    ENNReal.toReal_prod]
  simp_rw [(iid _).measure_preimage measurableSet_Ioi.nullMeasurableSet, ← measureReal_def]
  rw [prod_range_succ, prod_congr rfl (g := fun _ ↦ μ.real (Ioi a))
    (fun i hi ↦ by simp [b, (mem_range.mp hi).ne])]; simp [b]

private lemma factored {S : ℝ → ℝ} {a t : ℝ} (ha : 0 < a) (sa : 0 < S a) :
    survival S a t = exp (-rate S a * t) * (exp (rate S a * phase a t) * S (phase a t)) := by
  rw [survival, ← mul_assoc, ← exp_add,
    show -rate S a * t + rate S a * phase a t = (blocks a t : ℝ) * log (S a) by
    unfold phase rate; field_simp; ring, exp_nat_mul, exp_log sa]

private lemma log_shift {S : ℝ → ℝ} {a t : ℝ} (ha : 0 < a) (sa : 0 < S a) (su : 0 < S (phase a t)) :
    log (survival S a t) + rate S a * t = log (S (phase a t)) + rate S a * phase a t := by
  rw [factored ha sa, log_mul (exp_pos _).ne' (mul_pos (exp_pos _) su).ne',
    log_mul (exp_pos _).ne' su.ne', log_exp, log_exp]; ring

/-- **Uniform logarithmic error and exact long-time decay.** For a nonincreasing survival
curve with $S(0)\le1$ and $S(a)>0$, the distance of $\log S_R(t)$ from the line
$-rt$, $r=-\log S(a)/a$, never exceeds $-\log S(a)$. Consequently $-\log S_R(t)/t\to r$,
including the zero-success case $S(a)=1$.

Source: Eliazar and Reuveni,
[§6 and §9.1, (8)–(10), pp. 10, 21–22](https://arxiv.org/pdf/2004.09289v2#page=10).
The uniform finite-time remainder follows here directly from (2), also for atoms. -/
public theorem decay {S : ℝ → ℝ} (mono : AntitoneOn S (Ici 0)) (one : S 0 ≤ 1)
    {a : ℝ} (ha : 0 < a) (sa : 0 < S a) :
    (∀ t ≥ 0, |log (survival S a t) + rate S a * t| ≤ -log (S a)) ∧
      Tendsto (fun t ↦ -log (survival S a t) / t) atTop (𝓝 (rate S a)) := by
  have non : 0 ≤ rate S a :=
    div_nonneg (neg_nonneg.mpr (log_nonpos sa.le ((mono le_rfl ha.le ha.le).trans one))) ha.le
  have bound t (ht : 0 ≤ t) : |log (survival S a t) + rate S a * t| ≤ -log (S a) := by
    have u := range_phase ha ht
    have lower := mono u.1 ha.le u.2.le
    have upper := (mono le_rfl u.1 u.1).trans one
    have z := log_nonpos (sa.le.trans lower) upper
    have cap : rate S a * a = -log (S a) := div_mul_cancel₀ _ ha.ne'
    rw [log_shift ha sa (sa.trans_le lower), abs_le]; constructor
    · linarith [Real.log_le_log sa lower, mul_nonneg non u.1]
    · linarith [mul_le_mul_of_nonneg_left u.2.le non]
  refine ⟨bound, ?_⟩
  have B := tendsto_bdd_div_atTop_nhds_zero
    (f := fun t ↦ log (survival S a t) + rate S a * t) (g := id)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (abs_le.mp (bound t ht)).1)
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (abs_le.mp (bound t ht)).2)
    tendsto_id
  apply (sub_zero (rate S a)) ▸ (tendsto_const_nhds.sub B).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change rate S a - (_ + _ * t) / t = _; field_simp; ring

private lemma survival_pos {S : ℝ → ℝ} {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (pos : ∀ s ≥ 0, 0 < S s) : 0 < survival S a t :=
  mul_pos (pow_pos (pos _ ha.le) _) (pos _ (range_phase ha ht).1)

private lemma quotient_top {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (H : Tendsto (fun t ↦ f t / t) atTop (𝓝 c)) : Tendsto f atTop atTop := by
  apply (tendsto_id.atTop_mul_pos hc H).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; change t * (f t / t) = _; field_simp

/-- **Tail comparison by the two exponents.** Suppose the input survival is positive and
has long-time decay exponent $c$. The log of restarted survival divided by input survival,
per unit time, tends to $c-r$, where $r=-\log S(a)/a$. The ratio itself tends to zero if
$r>c$, and to infinity if $r<c$. Equality of the exponents alone gives neither conclusion.

Source: Eliazar and Reuveni,
[§6, (10)–(12), p. 10](https://arxiv.org/pdf/2004.09289v2#page=10),
for a limiting hazard. This formulation, which requires only the input log-tail limit, is
proved here. -/
public theorem comparison {S : ℝ → ℝ} (mono : AntitoneOn S (Ici 0)) (one : S 0 ≤ 1)
    (pos : ∀ t ≥ 0, 0 < S t) {a c : ℝ} (ha : 0 < a)
    (input : Tendsto (fun t ↦ -log (S t) / t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ log (survival S a t / S t) / t) atTop (𝓝 (c - rate S a)) ∧
      (c < rate S a → Tendsto (fun t ↦ survival S a t / S t) atTop (𝓝 0)) ∧
      (rate S a < c → Tendsto (fun t ↦ survival S a t / S t) atTop atTop) := by
  let Q t := survival S a t / S t
  have H : Tendsto (fun t ↦ log (Q t) / t) atTop (𝓝 (c - rate S a)) := by
    apply (input.sub (decay mono one ha (pos _ ha.le)).2).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; unfold Q
    rw [log_div (survival_pos ha ht pos).ne' (pos _ ht).ne']; ring
  have E : (fun t ↦ exp (log (Q t))) =ᶠ[atTop] Q := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact exp_log (div_pos (survival_pos ha ht pos) (pos _ ht))
  refine ⟨H, fun lt ↦ ?_,
    fun gt ↦ (tendsto_exp_atTop.comp (quotient_top (sub_pos.mpr gt) H)).congr' E⟩
  have L : Tendsto (fun t ↦ -log (Q t) / t) atTop (𝓝 (-(c - rate S a))) := by
    simpa [neg_div] using H.neg
  have neg := tendsto_neg_atTop_atBot.comp (quotient_top (neg_pos.mpr (sub_neg.mpr lt)) L)
  apply (tendsto_exp_atBot.comp _).congr' E; simpa only [Function.comp_def, neg_neg] using neg

private abbrev total (h : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, h s
private abbrev clock (h : ℝ → ℝ) := IntegratedHazardClock.survival h 0
private abbrev localInt (h : ℝ → ℝ) := ∀ t ≥ 0, IntervalIntegrable h volume 0 t

private lemma clock_mono {h : ℝ → ℝ} (nn : ∀ t ≥ 0, 0 ≤ h t) (hi : localInt h) :
    AntitoneOn (clock h) (Ici 0) := by
  intro x hx y hy le; apply exp_le_exp.mpr; apply neg_le_neg
  have eq := intervalIntegral.integral_add_adjacent_intervals (hi x hx)
    ((hi x hx).symm.trans (hi y hy))
  change total h x ≤ total h y
  have z := intervalIntegral.integral_nonneg (μ := volume) (f := h) le
    (fun t ht ↦ nn _ (hx.trans ht.1))
  linarith

private lemma avg_lower {h : ℝ → ℝ} (hi : localInt h) {d b : ℝ} (db : d < b)
    (hb : ∀ᶠ t in atTop, b ≤ h t) : ∀ᶠ t in atTop, d < total h t / t := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hb.and (eventually_ge_atTop (0 : ℝ)))
  have m := (hM M le_rfl).2
  let C := total h M - b * M
  have lim : Tendsto (fun t : ℝ ↦ b + C / t) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (g := id) tendsto_id) :
      Tendsto (fun t : ℝ ↦ b + C / t) atTop (𝓝 (b + 0)))
  filter_upwards [lim.eventually (lt_mem_nhds db), eventually_ge_atTop M,
    eventually_gt_atTop (0 : ℝ)] with t low mt ht
  have it := (hi M m).symm.trans (hi t ht.le)
  have eq := intervalIntegral.integral_add_adjacent_intervals (hi M m) it
  have ge := intervalIntegral.integral_mono_on (μ := volume) mt
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ b) volume M t) it
    (fun x hx ↦ (hM x hx.1).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at ge
  apply low.trans_le; rw [le_div_iff₀ ht]; dsimp [C]; field_simp; linarith

private lemma avg_lim {h : ℝ → ℝ} (hi : localInt h) {c : ℝ} (H : Tendsto h atTop (𝓝 c)) :
    Tendsto (fun t ↦ total h t / t) atTop (𝓝 c) := by
  apply tendsto_order.mpr; constructor
  · intro d hd; obtain ⟨b, db, bc⟩ := exists_between hd
    exact avg_lower hi db ((H.eventually (lt_mem_nhds bc)).mono (fun _ lt ↦ lt.le))
  · intro d cd; obtain ⟨b, cb, bd⟩ := exists_between cd
    have L := avg_lower (h := fun t ↦ -h t) (fun t ht ↦ (hi t ht).neg) (neg_lt_neg bd)
      ((H.eventually (gt_mem_nhds cb)).mono (fun _ lt ↦ neg_le_neg lt.le))
    filter_upwards [L] with t ht; simpa [total, intervalIntegral.integral_neg, neg_div] using ht

/-- **Average hazard versus limiting hazard.** For a nonnegative, locally integrable hazard
$h$ tending to $c$, the input decay exponent is $c$ and the restarted log-survival ratio
per time tends to $c-a^{-1}\int_0^a h$. Thus a strict comparison of these hazards decides
which survival is negligible relative to the other. Continuity of $h$ is not required.

Source: Eliazar and Reuveni,
[§6, (8)–(12), p. 10; §9.1](https://arxiv.org/pdf/2004.09289v2#page=10). The version for a
locally integrable hazard, without continuity, is proved here. -/
public theorem hazard_comparison {h : ℝ → ℝ} (nn : ∀ t ≥ 0, 0 ≤ h t)
    (hi : ∀ t ≥ 0, IntervalIntegrable h volume 0 t) {a c : ℝ} (ha : 0 < a)
    (H : Tendsto h atTop (𝓝 c)) :
    let S := IntegratedHazardClock.survival h 0
    let r := (∫ s in (0 : ℝ)..a, h s) / a
    Tendsto (fun t ↦ log (survival S a t / S t) / t) atTop (𝓝 (c - r)) ∧
      (c < r → Tendsto (fun t ↦ survival S a t / S t) atTop (𝓝 0)) ∧
      (r < c → Tendsto (fun t ↦ survival S a t / S t) atTop atTop) := by
  simpa only [rate, IntegratedHazardClock.survival, log_exp, neg_neg] using
    comparison (S := clock h) (clock_mono nn hi) (by simp [IntegratedHazardClock.survival])
      (fun _ _ ↦ exp_pos _) ha (by simpa [IntegratedHazardClock.survival] using avg_lim hi H)

/-- **Diverging input hazard.** If $h(t)\to+\infty$, the log survival ratio per unit time
tends to infinity for every positive finite timer, and so does the survival ratio itself.
The restarted law has a finite exponential rate even against this superexponential input.

Source: Eliazar and Reuveni,
[§§6–7.1, (10)–(11), pp. 10–11](https://arxiv.org/pdf/2004.09289v2#page=11). -/
public theorem diverging_hazard {h : ℝ → ℝ} (nn : ∀ t ≥ 0, 0 ≤ h t)
    (hi : ∀ t ≥ 0, IntervalIntegrable h volume 0 t) {a : ℝ} (ha : 0 < a)
    (H : Tendsto h atTop atTop) :
    let S := IntegratedHazardClock.survival h 0
    Tendsto (fun t ↦ log (survival S a t / S t) / t) atTop atTop ∧
      Tendsto (fun t ↦ survival S a t / S t) atTop atTop := by
  have A : Tendsto (fun t ↦ total h t / t) atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    exact (avg_lower hi (lt_add_one b) (H.eventually_ge_atTop (b + 1))).mono (fun _ x ↦ x.le)
  let S := clock h
  let Q t := survival S a t / S t
  have pos (t : ℝ) (_ : 0 ≤ t) : 0 < S t := exp_pos _
  have D := (decay (S := S) (clock_mono nn hi)
    (by simp [S, IntegratedHazardClock.survival]) ha (pos a ha.le)).2
  have L : Tendsto (fun t ↦ log (Q t) / t) atTop atTop := by
    apply (A.atTop_add D.neg).congr'; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold Q; rw [log_div (survival_pos ha ht pos).ne' (pos _ ht).ne']
    change total h t / t + -(-log (survival S a t) / t) =
      (log (survival S a t) - log (exp (-total h t))) / t
    rw [log_exp]; ring
  refine ⟨L, ?_⟩
  have G : Tendsto (fun t ↦ log (Q t)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [L.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with t ht tpos
    simpa using (le_div_iff₀ tpos).mp ht
  apply (tendsto_exp_atTop.comp G).congr'; filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact exp_log (div_pos (survival_pos ha ht pos) (pos _ ht))

/-- **Tail comparison for all sufficiently large timers.** If the limiting hazard is $c$
and $h-c$ is absolutely integrable, then if its total integral is nonzero, its sign
decides the eventual effect of every long timer. A positive integral makes the
restarted tail negligible; a negative one makes the original tail negligible.

Source: Eliazar and Reuveni,
[§7.3, (14), p. 13](https://arxiv.org/pdf/2004.09289v2#page=13),
with absolute integrability guaranteeing convergence of the improper integral. -/
public theorem long_timers {h : ℝ → ℝ} (nn : ∀ t ≥ 0, 0 ≤ h t)
    (hi : ∀ t ≥ 0, IntervalIntegrable h volume 0 t) {c : ℝ} (lim : Tendsto h atTop (𝓝 c))
    (excess : IntegrableOn (fun t ↦ h t - c) (Set.Ioi 0)) :
    let S := IntegratedHazardClock.survival h 0
    let D := ∫ t in Set.Ioi (0 : ℝ), h t - c
    Tendsto (fun a ↦ a * (rate S a - c)) atTop (𝓝 D) ∧
      (0 < D → ∀ᶠ a in atTop, Tendsto (fun t ↦ survival S a t / S t) atTop (𝓝 0)) ∧
      (D < 0 → ∀ᶠ a in atTop, Tendsto (fun t ↦ survival S a t / S t) atTop atTop) := by
  let S := clock h
  have R (a : ℝ) : rate S a = total h a / a := by simp [rate, S, IntegratedHazardClock.survival]
  have L := intervalIntegral_tendsto_integral_Ioi 0 excess tendsto_id
  have E : (fun a ↦ ∫ t in (0 : ℝ)..a, h t - c) =ᶠ[atTop] (fun a ↦ a * (rate S a - c)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [intervalIntegral.integral_sub (hi _ ha.le) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, R]
    unfold total; field_simp; ring
  have K := L.congr' E
  refine ⟨K, fun pos ↦ ?_, fun neg ↦ ?_⟩
  · filter_upwards [K.eventually (lt_mem_nhds pos), eventually_gt_atTop (0 : ℝ)] with a high ha
    apply (hazard_comparison nn hi ha lim).2.1
    change 0 < a * (rate S a - c) at high; rw [R] at high
    exact sub_pos.mp ((mul_pos_iff_of_pos_left ha).mp high)
  · filter_upwards [K.eventually (gt_mem_nhds neg), eventually_gt_atTop (0 : ℝ)] with a low ha
    apply (hazard_comparison nn hi ha lim).2.2
    change a * (rate S a - c) < 0 at low; rw [R] at low; nlinarith only [low, ha]

/-- **Phase criterion when the decay rates tie.** Suppose that $e^{rt}S(t)\to C>0$, where
$r=-\log S(a)/a$. At time $na+u$ with fixed $0\le u<a$, the survival ratio tends to
$e^{ru}S(u)/C$. It converges to a prescribed value $d$ on the entire ray if and only if
$e^{ru}S(u)=Cd$ on the first period. This is not a test for equality of the full laws.

Source: deduced here from Eliazar and Reuveni,
[§3, (2), p. 5 and §6, (10), p. 10](https://arxiv.org/pdf/2004.09289v2#page=10).
Their strict-exponent comparison does not decide a tie. -/
public theorem tied_phase {S : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (sa : 0 < S a) (pos : 0 < C)
    (profile : Tendsto (fun t ↦ exp (rate S a * t) * S t) atTop (𝓝 C)) (d : ℝ) :
    (∀ u ∈ Ico 0 a, Tendsto (fun n : ℕ ↦ survival S a (n * a + u) / S (n * a + u)) atTop
      (𝓝 (exp (rate S a * u) * S u / C))) ∧
    (Tendsto (fun t ↦ survival S a t / S t) atTop (𝓝 d) ↔
      ∀ u ∈ Ico 0 a, exp (rate S a * u) * S u = C * d) := by
  let r := rate S a
  let F u := exp (r * u) * S u
  have eq t : survival S a t / S t = F (phase a t) / F t := by
    rw [factored ha sa]; unfold F r; rw [neg_mul, exp_neg]; ring
  have ray (u : ℝ) : Tendsto (fun n : ℕ ↦ (n : ℝ) * a + u) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const ha).atTop_add tendsto_const_nhds
  have Q (u : ℝ) (hu : u ∈ Ico 0 a) :
      Tendsto (fun n : ℕ ↦ survival S a (n * a + u) / S (n * a + u)) atTop (𝓝 (F u / C)) := by
    apply (tendsto_const_nhds.div (profile.comp (ray u)) pos.ne').congr; intro n
    rw [eq, (phase_blocks ha hu n).2]; rfl
  refine ⟨Q, ?_, ?_⟩
  · intro H u hu
    have e := tendsto_nhds_unique (Q u hu) (H.comp (ray u))
    exact ((div_eq_iff pos.ne').mp e).trans (mul_comm _ _)
  · intro all
    have E : (fun t ↦ C * d / F t) =ᶠ[atTop] (fun t ↦ survival S a t / S t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [eq, show F (phase a t) = C * d from all _ (range_phase ha ht)]
    simpa [mul_div_cancel_left₀ _ pos.ne'] using (tendsto_const_nhds.div profile pos.ne').congr' E

/-- **Sure success and sure failure at the deadline.** If $S(a)=0$, restarted survival
vanishes at and beyond $a$; the finite-log rate formula is not used at zero survival.
If $S(a)=1$ for a survival curve with $S(0)\le1$, every attempt fails and restarted
survival is one for all nonnegative times.

Source: boundary cases of Eliazar and Reuveni,
[§3, (2), p. 5 and §7.1, footnote 4, p. 11](https://arxiv.org/pdf/2004.09289v2#page=11). These
two boundary statements are not stated there and are derived here from (2). -/
public theorem endpoint_timers {S : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    (S a = 0 → ∀ t ≥ a, survival S a t = 0) ∧
      (AntitoneOn S (Ici 0) → S 0 ≤ 1 → S a = 1 → ∀ t ≥ 0, survival S a t = 1) := by
  constructor
  · intro zero t ht; have pos : 0 < blocks a t := Nat.floor_pos.mpr ((one_le_div ha).mpr ht)
    simp [survival, zero, show ⌊t / a⌋₊ ≠ 0 from pos.ne']
  · intro mono one full t ht; have u := range_phase ha ht
    have upper := (mono le_rfl u.1 u.1).trans one
    have lower := mono u.1 ha.le u.2.le
    rw [full] at lower; change S a ^ _ * S (phase a t) = 1
    rw [full, one_pow, one_mul]; exact upper.antisymm lower

end ProbabilityTheory.RestartTail
