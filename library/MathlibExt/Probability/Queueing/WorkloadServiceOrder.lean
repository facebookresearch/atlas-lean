/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Work conservation for locally finite single-server input paths -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace WantedExt.Probability.WorkloadServiceOrder

/-- **Single-server workload.** The workload at time $t$ is the real sum of the remaining service
requirements over all customers, with value zero if the family is not summable.

Source: I. Adan and J. Resing, *Queueing Systems* (March 2015),
[§3.3, p. 25](https://www.win.tue.nl/~iadan/queueing.pdf#page=25), for the sum of remaining work.
The zero value for a nonsummable family is a convention of the real sum used here. -/
@[expose] public noncomputable def workload {ι : Type*} (r : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' i, r i t

/-- **Work arriving in a time interval.** For arrival times $a_i$ and service requirements $b_i$,
the work arriving in $(s,t]$ is the real sum of the requirements with $s<a_i\le t$. The value is
zero if this family is not summable.

Source: I. Adan and J. Resing, *Queueing Systems* (March 2015),
[§9.4, p. 94, after (9.8)](https://www.win.tue.nl/~iadan/queueing.pdf#page=94), for the workload
increase at arrivals. The interval and nonsummable-sum conventions are specified here. -/
@[expose] public noncomputable def arrivalWork {ι : Type*} (a b : ι → ℝ) (s t : ℝ) : ℝ :=
  ∑' i, if s < a i ∧ a i ≤ t then b i else 0

/-- **Work conservation for single-server residual requirements.** Each residual requirement lies
between zero and its original demand, vanishes before arrival, and is nonincreasing after
arrival. Total workload is measurable. Its change on $0\le s\le t$ is the work arriving in
$(s,t]$ less the time spent at positive workload in that interval.

Source: I. Adan and J. Resing, *Queueing Systems* (March 2015),
[§9.4, p. 94, discussion of (9.8)](https://www.win.tue.nl/~iadan/queueing.pdf#page=94),
for unit-speed workload balance. The residual-requirement formulation permits preemption. -/
@[expose] public def IsWorkConserving {ι : Type*} (a b : ι → ℝ) (r : ι → ℝ → ℝ) : Prop :=
  (∀ i t, 0 ≤ r i t ∧ r i t ≤ b i ∧ (t < a i → r i t = 0)) ∧
  (∀ i s t, a i ≤ s → s ≤ t → r i t ≤ r i s) ∧
  Measurable (workload r) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    workload r t = workload r s + arrivalWork a b s t -
      ∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0)

/-- **Busy times of a single server.** These are the nonnegative times at which total remaining
work is strictly positive.

Source: I. Adan and J. Resing, *Queueing Systems* (March 2015),
[§3.3, p. 25](https://www.win.tue.nl/~iadan/queueing.pdf#page=25), for continuous service during
a busy period. The precise set $\{t\ge0:V(t)>0\}$ for workload $V$ is the convention used here. -/
@[expose] public def busyTimes {ι : Type*} (r : ι → ℝ → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ 0 < workload r t}

private noncomputable abbrev busy (V : ℝ → ℝ) (u : ℝ) : ℝ := if 0 < V u then 1 else 0

private lemma busy_bounds {V : ℝ → ℝ} (hm : Measurable V) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ (∫ u in s..t, busy V u) ∧ (∫ u in s..t, busy V u) ≤ t - s := by
  have hbusy : Measurable (busy V) :=
    Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have hi : IntervalIntegrable (busy V) volume s t :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      hbusy.aestronglyMeasurable (ae_of_all _ fun u ↦ by dsimp [busy]; split <;> norm_num)
  constructor
  · apply intervalIntegral.integral_nonneg hst; intro u _; dsimp [busy]; split <;> norm_num
  · apply (intervalIntegral.integral_mono_on (g := fun _ ↦ (1 : ℝ)) hst hi intervalIntegrable_const
      (fun u _ ↦ by dsimp [busy]; split <;> norm_num)).trans_eq
    simp

private lemma empty_arrivals {ι : Type*} {a b : ι → ℝ} {s t : ℝ}
    (h : ∀ i, a i ∈ Ioc s t → b i = 0) : arrivalWork a b s t = 0 := by
  unfold arrivalWork
  have he (i : ι) : (if s < a i ∧ a i ≤ t then b i else 0) = 0 := by
    split <;> first | exact h i ‹_› | rfl
  simp_rw [he]; simp

private lemma drain {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ} (hw : IsWorkConserving a b r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hempty : ∀ i, a i ∈ Ioc s t → b i = 0) :
    workload r t = max 0 (workload r s - (t - s)) := by
  let W := workload r
  have hbal {u : ℝ} (hu : u ∈ Icc s t) : W t = W u - ∫ v in u..t, busy W v := by
    have h := hw.2.2.2 u t (hs.trans hu.1) hu.2
    rw [empty_arrivals (fun i h ↦ hempty i ⟨hu.1.trans_lt h.1, h.2⟩), add_zero] at h
    exact h
  have hn : 0 ≤ W t := tsum_nonneg fun i ↦ (hw.1 i t).1
  have h := hbal ⟨le_rfl, hst⟩
  change W t = _
  by_cases hp : 0 < W t
  · have h1 (u : ℝ) (hu : u ∈ Icc s t) : busy W u = 1 := by
      have h0 := (busy_bounds hw.2.2.1 hu.2).1
      rw [busy, ite_eq_left (by linarith [hbal hu] : 0 < W u)]
    have he : EqOn (busy W) (fun _ ↦ (1 : ℝ)) (uIcc s t) := by
      rw [uIcc_of_le hst]; exact fun u hu ↦ h1 u hu
    have eqn := intervalIntegral.integral_congr (μ := volume) he
    rw [eqn, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
    exact h.trans (max_eq_right (h ▸ hn)).symm
  · have hz := le_antisymm (le_of_not_gt hp) hn
    have hu := (busy_bounds hw.2.2.1 hst).2
    change W t = max 0 (W s - (t - s)); rw [hz, max_eq_left (by linarith)]

private noncomputable abbrev batch {ι : Type*} (a b : ι → ℝ) (t : ℝ) :=
  ∑' i, if a i = t then b i else 0

-- Only the batch at t contributes work on (u,t] for u in the last open gap. The service
-- delivered there is trapped between zero and t - u, which tends to zero from the left.
private lemma before_batch {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hgap : ∀ i, a i ∈ Ioo s t → b i = 0) :
    Tendsto (workload r) (𝓝[<] t) (𝓝 (workload r t - batch a b t)) ∧
    workload r t = max 0 (workload r s - (t - s)) + batch a b t := by
  have hnear : ∀ᶠ u in 𝓝[<] t, u ∈ Ioo s t := Ioo_mem_nhdsLT hst
  let v := workload r t - batch a b t
  have hbound : ∀ᶠ u in 𝓝[<] t, v ≤ workload r u ∧ workload r u ≤ v + (t - u) := by
    filter_upwards [hnear] with u hu
    have he : arrivalWork a b u t = batch a b t := by
      apply tsum_congr; intro i; by_cases h : a i = t
      · simp [h, hu.2]
      · by_cases hi : u < a i ∧ a i ≤ t
        · simp [h, hi, hgap i ⟨hu.1.trans hi.1, lt_of_le_of_ne hi.2 h⟩]
        · simp [h, hi]
    have hh := hw.2.2.2 u t (hs.trans hu.1.le) hu.2.le
    rw [he] at hh
    obtain ⟨hl, hr⟩ := busy_bounds hw.2.2.1 hu.2.le
    change workload r t = workload r u + batch a b t - (∫ x in u..t, busy (workload r) x) at hh
    dsimp [v]; constructor <;> linarith
  have hlim : Tendsto (workload r) (𝓝[<] t) (𝓝 v) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
    simpa using (tendsto_const_nhds (x := v)).add
      ((tendsto_const_nhds (x := t)).sub (continuousWithinAt_id.tendsto (x := t) (s := Iio t)))
  have hd : Tendsto (workload r) (𝓝[<] t) (𝓝 (max 0 (workload r s - (t - s)))) := by
    have hc : Continuous (fun u : ℝ ↦ max 0 (workload r s - (u - s))) := by fun_prop
    apply hc.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [hnear] with u hu using
      (drain hw hs hu.1.le (fun i hi ↦ hgap i ⟨hi.1, hi.2.trans_lt hu.2⟩)).symm
  exact ⟨hlim, sub_eq_iff_eq_add.mp (tendsto_nhds_unique hlim hd)⟩

-- Select the last strictly earlier positive arrival (zero serves as the initial endpoint).
private lemma previous {ι : Type*} (a b : ι → ℝ) (G : Finset ℝ) {t : ℝ} (ht : 0 < t)
    (cover : ∀ i, 0 < b i → a i ∈ Ioo 0 t → a i ∈ G) :
    ∃ s, 0 ≤ s ∧ s < t ∧ (∀ i, 0 < b i → a i ∉ Ioo s t) ∧ (s = 0 ∨ s ∈ G) := by
  classical
  let P := G.filter (fun x ↦ x ∈ Ioo 0 t)
  by_cases h : P.Nonempty
  · let s := P.max' h
    have hs := Finset.mem_filter.mp (P.max'_mem h)
    refine ⟨s, hs.2.1.le, hs.2.2, ?_, Or.inr hs.1⟩
    intro i hpos hi
    have hb : a i ∈ Ioo 0 t := ⟨hs.2.1.trans hi.1, hi.2⟩
    exact hi.1.not_ge (P.le_max' _ (Finset.mem_filter.mpr ⟨cover i hpos hb, hb⟩))
  · refine ⟨0, le_rfl, ht, ?_, Or.inl rfl⟩
    intro i hpos hi; exact h ⟨a i, Finset.mem_filter.mpr ⟨cover i hpos hi, hi⟩⟩

private lemma unique {ι : Type*} {a b : ι → ℝ} {r q : ι → ℝ → ℝ}
    (hn : ∀ i, 0 ≤ b i) (hr : IsWorkConserving a b r) (hq : IsWorkConserving a b q)
    (h0 : workload r 0 = workload q 0) (G : Finset ℝ) (t : ℝ) (ht : 0 ≤ t)
    (cover : ∀ i, 0 < b i → a i ∈ Ioo 0 t → a i ∈ G) : workload r t = workload q t := by
  classical
  induction G using Finset.strongInductionOn generalizing t with
  | _ G ih =>
    obtain rfl | ht := ht.eq_or_lt
    · exact h0
    obtain ⟨s, hs, hst, he, hmem⟩ := previous a b G ht cover
    have hz i (hi : a i ∈ Ioo s t) : b i = 0 :=
      le_antisymm (le_of_not_gt (fun h ↦ he i h hi)) (hn i)
    rw [(before_batch hr hs hst hz).2, (before_batch hq hs hst hz).2]
    have hagree : workload r s = workload q s := by
      rcases hmem with rfl | hm
      · exact h0
      · exact ih (G.erase s) (Finset.erase_ssubset hm) s hs fun i hp hi ↦
          Finset.mem_erase.mpr ⟨hi.2.ne, cover i hp ⟨hi.1, hi.2.trans hst⟩⟩
    rw [hagree]

-- Countability and probability normalization are part of the original Wanted interface.
/-- **Workload is independent of work-conserving service order.**
For two unit-speed work-conserving disciplines with the same post-arrival initial workload,
arrival times and service requirements, the total remaining workloads agree at every nonnegative
time on every sample path. The customers are countable, only finitely many have arrived by each
finite time, and demands are finite. Residual requirements are between zero and the demand (so
demands are nonnegative), vanish before arrival and are nonincreasing afterwards. Workload is
measurable and its change equals incoming work minus elapsed busy time. At each positive time the
jump equals the total arriving demand. On an arrival-free interval $(s,t]$ the workload at $t$ is
$\max(0,V(s)-(t-s))$. Both disciplines have the same busy-period components. If the first has
time-independent one-time marginals, both have the same constant extended nonnegative mean.

Source: I. Adan and J. Resing, *Queueing Systems* (March 2015),
[§9.4, p. 94, after (9.8)](https://www.win.tue.nl/~iadan/queueing.pdf#page=94), for the workload
observation under stable, nonpreemptive service with selection independent of service times. The
pathwise balance used here also covers preemption without loss of work. -/
@[nolint unusedArguments]
public theorem workloadIndependentOfServiceOrder
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → ι → ℝ) (R : Fin 2 → Ω → ι → ℝ → ℝ)
    (harrivals : ∀ ω t, 0 ≤ t → Set.Finite {i | a ω i ≤ t})
    (hwork : ∀ k ω, IsWorkConserving (a ω) (b ω) (R k ω))
    (hinitial : ∀ ω, workload (R 0 ω) 0 = workload (R 1 ω) 0) :
    (∀ ω,
      (∀ t : ℝ, 0 ≤ t → workload (R 0 ω) t = workload (R 1 ω) t) ∧
      (∀ (k : Fin 2) (t : ℝ), 0 < t →
        Tendsto (workload (R k ω)) (𝓝[<] t)
          (𝓝 (workload (R k ω) t - ∑' i, if a ω i = t then b ω i else 0))) ∧
      (∀ (k : Fin 2) (s t : ℝ), 0 ≤ s → s ≤ t →
        (∀ i, a ω i ∉ Set.Ioc s t) →
        workload (R k ω) t = max 0 (workload (R k ω) s - (t - s))) ∧
      (∀ t : ℝ, connectedComponentIn (busyTimes (R 0 ω)) t =
        connectedComponentIn (busyTimes (R 1 ω)) t)) ∧
    ((∀ t : ℝ, 0 ≤ t →
        IdentDistrib (fun ω => workload (R 0 ω) t)
          (fun ω => workload (R 0 ω) 0) μ μ) →
      ∀ (k : Fin 2) (t : ℝ), 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal (workload (R k ω) t) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (workload (R 0 ω) 0) ∂μ) := by
  classical
  -- Demands are nonnegative: they bound a residual requirement, which is nonnegative.
  have hservice : ∀ ω i, 0 ≤ b ω i := fun ω i =>
    ((hwork 0 ω).1 i 0).1.trans ((hwork 0 ω).1 i 0).2.1
  have grid (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
      ∃ G : Finset ℝ, ∀ i, 0 < b ω i → a ω i ∈ Ioo 0 t → a ω i ∈ G := by
    refine ⟨((harrivals ω t ht).toFinset.filter (fun i ↦ 0 < b ω i)).image (a ω), fun i hp hi ↦ ?_⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨(harrivals ω t ht).mem_toFinset.mpr hi.2.le, hp⟩, rfl⟩
  have agree (ω : Ω) (t : ℝ) (ht : 0 ≤ t) : workload (R 0 ω) t = workload (R 1 ω) t := by
    obtain ⟨G, hG⟩ := grid ω ht
    exact unique (hservice ω) (hwork 0 ω) (hwork 1 ω) (hinitial ω) G t ht hG
  refine ⟨fun ω ↦ ⟨agree ω, ?_, fun k _ _ hs hst hgap ↦
    drain (hwork k ω) hs hst (fun i hi ↦ (hgap i hi).elim), ?_⟩, ?_⟩
  · intro k t ht; obtain ⟨G, hG⟩ := grid ω ht.le
    obtain ⟨s, hs, hst, he, _⟩ := previous (a ω) (b ω) G ht hG
    exact (before_batch (hwork k ω) hs hst (fun i hi ↦
      le_antisymm (le_of_not_gt (fun h ↦ he i h hi)) (hservice ω i))).1
  · have hb : busyTimes (R 0 ω) = busyTimes (R 1 ω) := by
      ext t; change (0 ≤ t ∧ _) ↔ (0 ≤ t ∧ _)
      exact and_congr_right fun ht ↦ by rw [agree ω t ht]
    rw [hb]; exact fun _ ↦ rfl
  · intro hstation k t ht
    have eqn : (fun ω ↦ workload (R k ω) t) = fun ω ↦ workload (R 0 ω) t := by
      fin_cases k
      · rfl
      · exact funext fun ω ↦ (agree ω t ht).symm
    calc _ = ∫⁻ ω, ENNReal.ofReal (workload (R 0 ω) t) ∂μ := by
               apply lintegral_congr; intro ω; rw [congrFun eqn ω]
         _ = _ := ((hstation t ht).comp ENNReal.measurable_ofReal).lintegral_eq

end WantedExt.Probability.WorkloadServiceOrder
