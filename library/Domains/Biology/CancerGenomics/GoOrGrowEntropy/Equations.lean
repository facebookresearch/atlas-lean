/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Testing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passage to the three weak equations

The strong `L²` factors in the flux use `√(1+m)` and `√m` rather than `m` itself. In particular,
the transport terms pair `√m` times a bounded coefficient with the weak limit of the weighted
gradient, not with an unweighted derivative of the migrating density.
-/

open Filter Set MeasureTheory Topology Real
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

section Multipliers

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : ℕ → X → ℝ} {u v : X → ℝ}

private structure Multiplier (μ : Measure X) (f : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  meas : ∀ i, AEStronglyMeasurable (f i) μ
  bound : ∃ B : ℝ, ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ B
  tend : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (u x))

private lemma constant (μ : Measure X) (a : ℝ) :
    Multiplier μ (fun _ _ => a) (fun _ => a) :=
  ⟨fun _ => aestronglyMeasurable_const, ⟨|a|, fun _ => ae_of_all _ fun _ => le_rfl⟩,
    ae_of_all _ fun _ => tendsto_const_nhds⟩

private lemma Multiplier.mul (h : Multiplier μ f u) (k : Multiplier μ g v) :
    Multiplier μ (fun i x => f i x * g i x) (fun x => u x * v x) := by
  obtain ⟨A, ha⟩ := h.bound
  obtain ⟨B, hb⟩ := k.bound
  refine ⟨fun i => (h.meas i).mul (k.meas i), ⟨A * B, ?_⟩, ?_⟩
  · intro i
    filter_upwards [ha i, hb i] with x hx hy
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  · filter_upwards [h.tend, k.tend] with x hx hy
    exact hx.mul hy

private lemma Multiplier.sub (h : Multiplier μ f u) (k : Multiplier μ g v) :
    Multiplier μ (fun i x => f i x - g i x) (fun x => u x - v x) := by
  obtain ⟨A, ha⟩ := h.bound
  obtain ⟨B, hb⟩ := k.bound
  refine ⟨fun i => (h.meas i).sub (k.meas i), ⟨A + B, ?_⟩, ?_⟩
  · intro i
    filter_upwards [ha i, hb i] with x hx hy
    exact (abs_sub _ _).trans (add_le_add hx hy)
  · filter_upwards [h.tend, k.tend] with x hx hy
    exact hx.sub hy

private lemma Multiplier.limit (h : Multiplier μ f u) : MemLp u ⊤ μ := by
  obtain ⟨A, ha⟩ := h.bound
  apply memLp_top_of_bound (aestronglyMeasurable_of_tendsto_ae atTop h.meas h.tend) A
  filter_upwards [h.tend, ae_all_iff.mpr ha] with x hx hy
  exact le_of_tendsto hx.norm (Eventually.of_forall hy)

private lemma Multiplier.two (h : Multiplier μ f u) (k : StrongTwo μ g v) :
    StrongTwo μ (fun i x => g i x * f i x) (fun x => v x * u x) := by
  obtain ⟨_, hb⟩ := h.bound
  exact k.mul_bounded h.meas h.limit.aestronglyMeasurable hb h.tend

private lemma Multiplier.one (h : Multiplier μ f u) (k : StrongOne μ g v) :
    StrongOne μ (fun i x => g i x * f i x) (fun x => v x * u x) := by
  obtain ⟨_, hb⟩ := h.bound
  exact k.mul_bounded h.meas h.limit.aestronglyMeasurable hb h.tend

end Multipliers

variable {n : ℕ} {M : EntropyModel n} {P : M.Probes} {F : M.Approximation P}
    {L : FieldLimit F} {T : ℝ} {ψ : E n → ℝ → ℝ} {m₀ p₀ v₀ : E n → ℝ}

namespace CylinderLimit

variable (W : CylinderLimit L T)

private noncomputable def left (j : ℕ) (z : E n × ℝ) : E n × ℝ :=
  (z.1, ⌊z.2 / F.h (W.idx j)⌋₊ * F.h (W.idx j))

private lemma on_grid {f : E n × ℝ → ℝ} (hf : Continuous f) :
    Multiplier (M.cylinder T) (fun j z => f (W.left j z)) f := by
  have hs := M.domain.2.2.2.1.isCompact_closure.prod (isCompact_Icc (a := 0) (b := T))
  obtain ⟨B, hb⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  have hm (j) : Measurable (W.left j) :=
    measurable_fst.prodMk ((measurable_of_countable (fun i : ℕ => i * F.h (W.idx j))).comp
      (measurable_snd.div_const (F.h (W.idx j))).nat_floor)
  have hh (j) := (F.path (W.idx j)).step.pos
  have he (j) (s : ℝ) (hs : 0 ≤ s) :
      (⌊s / F.h (W.idx j)⌋₊ : ℝ) * F.h (W.idx j) ≤ s :=
    (le_div_iff₀ (hh j)).mp (Nat.floor_le (div_nonneg hs (hh j).le))
  refine ⟨fun j => (hf.measurable.comp (hm j)).aestronglyMeasurable, ⟨B, ?_⟩, ?_⟩
  · intro j
    apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
    intro z hz
    exact hb _ ⟨subset_closure hz.1, mul_nonneg (Nat.cast_nonneg _) (hh j).le,
      (he j z.2 hz.2.1.le).trans hz.2.2.le⟩
  apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
  intro z hz
  have h := tendsto_const_nhds (x := z.2) (f := atTop (α := ℕ))
  have hl := h.sub (F.mesh.comp W.strict_idx.tendsto_atTop)
  rw [sub_zero] at hl
  have ht : Tendsto (fun j => (W.left j z).2) atTop (𝓝 z.2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl h ?_ (fun j => he j _ hz.2.1.le)
    intro j
    have hfloor := (div_lt_iff₀ (hh j)).mp (Nat.lt_floor_add_one (z.2 / F.h (W.idx j)))
    change z.2 - F.h (W.idx j) ≤ (⌊z.2 / F.h (W.idx j)⌋₊ : ℝ) * F.h (W.idx j)
    linarith only [hfloor]
  exact (hf.tendsto z).comp (tendsto_const_nhds.prodMk_nhds ht)

private lemma fixed {f : E n × ℝ → ℝ} (hf : Continuous f) :
    Multiplier (M.cylinder T) (fun _ => f) f := by
  have hs := M.domain.2.2.2.1.isCompact_closure.prod (isCompact_Icc (a := 0) (b := T))
  obtain ⟨B, hb⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨fun _ => hf.aestronglyMeasurable, ⟨B, ?_⟩, ae_of_all _ fun _ => tendsto_const_nhds⟩
  exact fun _ => ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
    fun z hz => hb z ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩

private lemma bounded_field (c : Component) (hc : c ≠ .migrating) (a : Bool) :
    Multiplier (M.cylinder T) (fun j => F.density a c (W.idx j)) (L.v c) := by
  have he := W.strong c a (fun h => False.elim (hc h))
  refine ⟨fun j => (he.terms j).aestronglyMeasurable, ⟨max M.A M.L, ?_⟩,
    W.point.mono fun _ hz => hz c a (fun h => False.elim (hc h))⟩
  intro j
  apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
  intro z hz
  let u := (F.path (W.idx j)).sample a ⌊z.2 / F.h (W.idx j)⌋₊
  have hx := subset_closure hz.1
  change |u.value c z.1| ≤ _
  rw [abs_of_nonneg (u.value_nonneg _ hx)]
  cases c with
  | migrating => exact False.elim (hc rfl)
  | proliferating => exact (u.bp _ hx).2.trans (le_max_left _ _)
  | tissue => exact (u.bv _ hx).2.trans (le_max_right _ _)

private lemma diffusivity :
    Multiplier (M.cylinder T) (fun j z => M.D (W.current .migrating j z)
      (W.current .proliferating j z) (W.current .tissue j z))
      (fun z => M.D (L.v .migrating z) (L.v .proliferating z) (L.v .tissue z)) := by
  let d (q : ℝ × ℝ × ℝ) := M.D (max q.1 0) (max q.2.1 0) (max q.2.2 0)
  have hd : Continuous d := M.diffusion.1.continuousOn.comp_continuous
    (f := fun q : ℝ × ℝ × ℝ => (max q.1 0, max q.2.1 0, max q.2.2 0))
    (by fun_prop) (fun _ => ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩)
  let q (j) (z : E n × ℝ) :=
    (W.current .migrating j z, W.current .proliferating j z, W.current .tissue j z)
  have hm (c j) : AEStronglyMeasurable (W.current c j) (M.cylinder T) :=
    ((W.strong c true (fun _ => rfl)).terms j).aestronglyMeasurable
  have he (j) (z : E n × ℝ) (hz : z.1 ∈ M.Ω) :
      d (q j z) = M.D (q j z).1 (q j z).2.1 (q j z).2.2 := by
    let u := (F.path (W.idx j)).sample true ⌊z.2 / F.h (W.idx j)⌋₊
    have hx := subset_closure hz
    change M.D (max (u.m z.1) 0) (max (u.p z.1) 0) (max (u.v z.1) 0) = _
    rw [max_eq_left (u.bm _ hx).1, max_eq_left (u.bp _ hx).1, max_eq_left (u.bv _ hx).1]
    rfl
  have hbox := M.open_domain.measurableSet.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  obtain ⟨B, _, _, hpos, hb⟩ := (M.diffusion.2 M.A M.L (pBound_pos _ _ _)
    (one_pos.trans_le (one_le_vBound _ _))).2
  refine ⟨?_, ⟨B, ?_⟩, ?_⟩
  · intro j
    have hq : AEStronglyMeasurable (q j) (M.cylinder T) :=
      (hm _ j).prodMk ((hm _ j).prodMk (hm _ j))
    exact (hd.comp_aestronglyMeasurable hq).congr
      (ae_restrict_of_forall_mem hbox fun z hz => he j z hz.1)
  · intro j
    apply ae_restrict_of_forall_mem hbox
    intro z hz
    let u := (F.path (W.idx j)).sample true ⌊z.2 / F.h (W.idx j)⌋₊
    have hx := subset_closure hz.1
    have h := hb _ _ _ (u.bm _ hx).1 (u.bp _ hx) (u.bv _ hx)
    exact (abs_of_nonneg (hpos.le.trans h.1)).trans_le h.2
  filter_upwards [W.boxes, W.point, ae_restrict_mem hbox] with z hz ht hx
  let r := (L.v .migrating z, L.v .proliferating z, L.v .tissue z)
  have hq : Tendsto (fun j => q j z) atTop (𝓝 r) :=
    (ht .migrating true (fun _ => rfl)).prodMk_nhds
      ((ht .proliferating true (fun _ => rfl)).prodMk_nhds (ht .tissue true (fun _ => rfl)))
  have h := (hd.tendsto r).comp hq
  have hr : d r = M.D (L.v .migrating z) (L.v .proliferating z) (L.v .tissue z) := by
    simp only [d, r, max_eq_left hz.1, max_eq_left hz.2.1.1, max_eq_left hz.2.2.1]
  rw [hr] at h
  exact h.congr' (Eventually.of_forall fun j => he j z hx.1)

private lemma cutoff (hr : Refines F m₀ p₀ v₀) :
    Multiplier (M.cylinder T) (fun j z => 1 - W.current .migrating j z / F.K (W.idx j))
      (fun _ => 1) := by
  have hm := W.strong .migrating true (fun _ => rfl)
  refine ⟨fun j => aestronglyMeasurable_const.sub
    ((hm.terms j).aemeasurable.div aemeasurable_const).aestronglyMeasurable, ⟨1, ?_⟩, ?_⟩
  · intro j
    apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
    intro z hz
    let u := (F.path (W.idx j)).sample true ⌊z.2 / F.h (W.idx j)⌋₊
    have h := u.bm z.1 (subset_closure hz.1)
    change |1 - u.m z.1 / F.K (W.idx j)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one u.pos).mpr h.2))]
    exact sub_le_self _ (div_nonneg h.1 u.pos.le)
  filter_upwards [W.point] with z hz
  have h := (hz .migrating true (fun _ => rfl)).div_atTop
    (hr.cutoffs.comp W.strict_idx.tendsto_atTop)
  have h' := h.const_sub 1
  rw [sub_zero] at h'
  exact h'

private lemma sensitivity :
    Multiplier (M.cylinder T) (fun j z => M.P.c₁ * W.current .tissue j z /
      (1 + W.current .tissue j z)) (fun z => M.P.c₁ * L.v .tissue z / (1 + L.v .tissue z)) := by
  have hv := W.bounded_field .tissue (by decide) true
  refine ⟨fun j => ((aemeasurable_const.mul (hv.meas j).aemeasurable).div
    (aemeasurable_const.add (hv.meas j).aemeasurable)).aestronglyMeasurable, ⟨M.P.c₁, ?_⟩, ?_⟩
  · intro j
    apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
    intro z hz
    have hp : 0 ≤ W.current .tissue j z :=
      (((F.path (W.idx j)).sample true ⌊z.2 / F.h (W.idx j)⌋₊).bv z.1 (subset_closure hz.1)).1
    have hc := M.P.c₁_pos
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith only [hc]
  filter_upwards [hv.tend, W.boxes] with z hz hb
  exact (hz.const_mul _).div (hz.const_add _) (add_pos_of_pos_of_nonneg one_pos hb.2.2.1).ne'

private lemma initial {c : Component} {a : E n → ℝ} (ha : ContinuousOn a (closure M.Ω))
    (hi : TendstoUniformlyOn (fun l => ((F.path l).u 0).value c) a atTop (closure M.Ω))
    (hψ : IsTestFunction T ψ) :
    Tendsto (fun j => ((F.path (W.idx j)).u 0).moment c (fun x => ψ x 0)) atTop
      (𝓝 (∫ x in M.Ω, a x * ψ x 0)) := by
  have hc := M.domain.2.2.2.1.isCompact_closure
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn ha
  have ht := (slice_smooth hψ 0).continuous
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn ht.continuousOn
  have hμ : IsFiniteMeasure (volume.restrict M.Ω) :=
    isFiniteMeasure_restrict.mpr M.domain.2.2.2.1.measure_lt_top.ne
  unfold State.moment
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 + A) * B)
  · exact Eventually.of_forall fun i => (((F.path (W.idx i)).u 0).integrable_moment c
      (slice_smooth hψ 0).contDiffOn).aestronglyMeasurable
  · filter_upwards [W.strict_idx.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.mp hi 1 one_pos)] with j hj
    apply ae_restrict_of_forall_mem M.open_domain.measurableSet
    intro x hx
    have h := subset_closure hx
    have h₁ := hj x h
    rw [dist_comm, dist_eq_norm] at h₁
    have h₂ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁.le (hA x h))
    rw [norm_mul]
    exact mul_le_mul h₂ (hB x h) (norm_nonneg _) ((norm_nonneg _).trans h₂)
  · exact integrable_const _
  · exact ae_restrict_of_forall_mem M.open_domain.measurableSet fun x hx =>
      ((hi.tendsto_at (subset_closure hx)).comp W.strict_idx.tendsto_atTop).mul_const _

private lemma tested {c : Component} {a : E n → ℝ} (ha : ContinuousOn a (closure M.Ω))
    (hi : TendstoUniformlyOn (fun l => ((F.path l).u 0).value c) a atTop (closure M.Ω))
    (hr : Refines F m₀ p₀ v₀) (hψ : IsTestFunction T ψ) :
    Tendsto (fun j => ∫ z, F.sampled c ψ (W.idx j) z ∂M.cylinder T) atTop
      (𝓝 (-(∫ z, L.v c z * deriv (ψ z.1) z.2 ∂M.cylinder T) - ∫ x in M.Ω, a x * ψ x 0)) := by
  have ht := (fixed (M := M) (T := T) (time_continuous hψ)).one (W.strong c true (fun _ => rfl))
  have h := (ht.integral.neg.sub (W.initial ha hi hψ)).sub
    ((F.vanishing_defect hr W.pos hψ c).comp W.strict_idx.tendsto_atTop)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [W.strict_idx.tendsto_atTop.eventually (F.discrete_test W.pos hψ c)] with j hj
  dsimp only [Function.comp_apply]
  rw [hj, add_sub_cancel_right]

end CylinderLimit

section Pairings

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : ℕ → X → ℝ} {a b : ℝ}

private structure IntegralLimit (μ : Measure X) (f : ℕ → X → ℝ) (a : ℝ) : Prop where
  terms : ∀ j, Integrable (f j) μ
  tends : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 a)

private lemma IntegralLimit.sub (hf : IntegralLimit μ f a) (hg : IntegralLimit μ g b) :
    IntegralLimit μ (fun j x => f j x - g j x) (a - b) := by
  refine ⟨fun j => (hf.terms j).sub (hg.terms j), ?_⟩
  simp_rw [integral_sub (hf.terms _) (hg.terms _)]
  exact hf.tends.sub hg.tends

private lemma IntegralLimit.add (hf : IntegralLimit μ f a) (hg : IntegralLimit μ g b) :
    IntegralLimit μ (fun j x => f j x + g j x) (a + b) := by
  refine ⟨fun j => (hf.terms j).add (hg.terms j), ?_⟩
  simp_rw [integral_add (hf.terms _) (hg.terms _)]
  exact hf.tends.add hg.tends

private lemma IntegralLimit.scale (hf : IntegralLimit μ f a) (r : ℝ) :
    IntegralLimit μ (fun j x => r * f j x) (r * a) := by
  refine ⟨fun j => (hf.terms j).const_mul r, ?_⟩
  simp_rw [integral_const_mul]
  exact hf.tends.const_mul r

private lemma IntegralLimit.congr (hf : IntegralLimit μ f a) (h : ∀ j, f j =ᵐ[μ] g j)
    (he : a = b) : IntegralLimit μ g b := by
  subst b
  exact ⟨fun j => (hf.terms j).congr (h j),
    hf.tends.congr' (Eventually.of_forall fun j => integral_congr_ae (h j))⟩

private lemma two_terms {u v w : X → ℝ} {r : ℕ → X → ℝ}
    (hf : StrongOne μ f u) (hg : StrongOne μ g v)
    (he : ∀ j x, f j x - g j x = r j x) (hl : ∀ x, u x - v x = w x) :
    IntegralLimit μ r (∫ x, w x ∂μ) := by
  have h : IntegralLimit μ f (∫ x, u x ∂μ) := ⟨hf.terms, hf.integral⟩
  have k : IntegralLimit μ g (∫ x, v x ∂μ) := ⟨hg.terms, hg.integral⟩
  apply (h.sub k).congr (fun j => ae_of_all _ (he j))
  rw [← integral_sub hf.limit hg.limit]
  exact integral_congr_ae (ae_of_all _ hl)

private lemma pair_sum {u : X → ℝ} {G H : Fin n → ℕ → X → ℝ} {v w : Fin n → X → ℝ}
    (hf : StrongTwo μ f u) (hg : ∀ i, WeakTwo μ (G i) (v i))
    (hh : ∀ i, Multiplier μ (H i) (w i)) :
    IntegralLimit μ (fun j x => f j x * ∑ i, G i j x * H i j x)
      (∫ x, u x * ∑ i, v i x * w i x ∂μ) := by
  have ht (i) := (hh i).two hf
  have hi (i j) : Integrable (fun x => G i j x * (f j x * H i j x)) μ :=
    ((hg i).terms j).integrable_mul ((ht i).terms j)
  have hl (i) : Integrable (fun x => v i x * (u x * w i x)) μ :=
    (hg i).limit.integrable_mul (ht i).limit
  have h (i) := (hg i).pair (ht i)
  have he (s : X → ℝ) (a b : Fin n → X → ℝ) (x : X) :
      s x * (∑ i, a i x * b i x) = ∑ i, a i x * (s x * b i x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he (f _) (fun i => G i _) (fun i => H i _), he u v w]
  refine ⟨fun j => integrable_finsetSum _ (fun i _ => hi i j), ?_⟩
  simp_rw [integral_finsetSum _ (fun i _ => hi i _), integral_finsetSum _ (fun i _ => hl i)]
  exact tendsto_finsetSum _ fun i _ => h i

end Pairings

namespace CylinderLimit

variable (W : CylinderLimit L T)

private noncomputable def reaction (c : Component) (ψ : E n → ℝ → ℝ) (j : ℕ) (z : E n × ℝ) :=
  let l := W.idx j
  let i := ⌊z.2 / F.h l⌋₊
  ((F.path l).u i).reaction ((F.path l).u (i + 1)) c z.1 * ψ z.1 (W.left j z).2

private noncomputable def source (M : EntropyModel n) (c : Component) (m p v : ℝ) : ℝ :=
  match c with
  | .migrating => M.P.lam * p - M.P.γ * m
  | .proliferating => M.P.μ * p * (1 - (m + p) - M.P.η₁ * v) - M.P.lam * p + M.P.γ * m
  | .tissue => -M.P.α * m * v - M.P.β * p * v + M.P.μv * v * (1 - v)

private lemma reactions (c : Component) (hψ : IsTestFunction T ψ) :
    IntegralLimit (M.cylinder T) (W.reaction c ψ)
      (∫ z, source M c (L.v .migrating z) (L.v .proliferating z) (L.v .tissue z) * ψ z.1 z.2
        ∂M.cylinder T) := by
  have test := W.on_grid hψ.1.continuous
  have hm := W.strong .migrating true (fun _ => rfl)
  have hp := W.strong .proliferating true (fun _ => rfl)
  have hv := W.strong .tissue true (fun _ => rfl)
  have p := W.bounded_field .proliferating (by decide) true
  have v := W.bounded_field .tissue (by decide) true
  have oldp := W.bounded_field .proliferating (by decide) false
  have oldv := W.bounded_field .tissue (by decide) false
  have k := constant (M.cylinder T)
  cases c with
  | migrating =>
    apply two_terms (((k M.P.lam).mul test).one hp) (((k M.P.γ).mul test).one hm)
    · intro j z
      simp only [reaction, left, Approximation.density, Trajectory.sample, State.reaction,
        State.value, ↓reduceIte]
      ring
    · intro z; unfold source; ring
  | proliferating =>
    have a := ((k M.P.μ).mul (((k 1).sub p).sub ((k M.P.η₁).mul oldv))).sub (k M.P.lam)
    have b := ((k M.P.μ).mul p).sub (k M.P.γ)
    apply two_terms ((a.mul test).one hp) ((b.mul test).one hm)
    · intro j z
      simp only [reaction, left, Approximation.density, Trajectory.sample, State.reaction,
        State.value, Bool.false_eq_true, ↓reduceIte]
      ring
    · intro z; unfold source; ring
  | tissue =>
    have a := ((k M.P.μv).mul ((k 1).sub v)).sub ((k M.P.β).mul oldp)
    have b := (k M.P.α).mul v
    apply two_terms ((a.mul test).one hv) ((b.mul test).one hm)
    · intro j z
      simp only [reaction, left, Approximation.density, Trajectory.sample, State.reaction,
        State.value, Bool.false_eq_true, ↓reduceIte]
      ring
    · intro z; unfold source; ring

private noncomputable def slope (ψ : E n → ℝ → ℝ) (i : Fin n) (z : E n × ℝ) :=
  partialDeriv i (fun x => ψ x z.2) z.1

private noncomputable def dot (ψ : E n → ℝ → ℝ) (c : Component) (z : E n × ℝ) :=
  ∑ i, W.G c i false z * slope ψ i z

private noncomputable def frozen (ψ : E n → ℝ → ℝ) (c : Component) (j : ℕ) (z : E n × ℝ) :=
  ∑ i, F.grad c i (decide (c ≠ .migrating)) (W.idx j) z * slope ψ i (W.left j z)

private lemma diffusion_pair (hψ : IsTestFunction T ψ) :
    IntegralLimit (M.cylinder T) (fun j z => √(1 + W.current .migrating j z) *
      M.D (W.current .migrating j z) (W.current .proliferating j z) (W.current .tissue j z) *
        W.frozen ψ .migrating j z)
      (∫ z, M.D (L.v .migrating z) (L.v .proliferating z) (L.v .tissue z) *
        √(1 + L.v .migrating z) * W.dot ψ .migrating z ∂M.cylinder T) := by
  have ht (i) : Multiplier (M.cylinder T) (fun j z => slope ψ i (W.left j z)) (slope ψ i) :=
    W.on_grid (partial_continuous hψ i)
  have he := pair_sum (W.diffusivity.two (W.strong_root zero_le_one))
    (fun i => W.weak .migrating i false) ht
  apply he.congr (fun _ => EventuallyEq.rfl)
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp only [dot]; rw [mul_comm (√_)]

private lemma transport_pair (hr : Refines F m₀ p₀ v₀) (hψ : IsTestFunction T ψ)
    (c : Component) (hc : c ≠ .migrating) {f : ℕ → E n × ℝ → ℝ} {g : E n × ℝ → ℝ}
    (hf : Multiplier (M.cylinder T) f g) :
    IntegralLimit (M.cylinder T) (fun j z => √(W.current .migrating j z) *
      (f j z * (1 - W.current .migrating j z / F.K (W.idx j))) * W.frozen ψ c j z)
      (∫ z, g z * L.v .migrating z * W.dot ψ c z ∂M.cylinder T) := by
  have ht (i) : Multiplier (M.cylinder T) (fun j z => slope ψ i (W.left j z)) (slope ψ i) :=
    W.on_grid (partial_continuous hψ i)
  have hs : StrongTwo (M.cylinder T) (fun j z => √(W.current .migrating j z))
      (fun z => √(L.v .migrating z)) := by simpa only [zero_add] using W.strong_root le_rfl
  have he := pair_sum ((hf.mul (W.cutoff hr)).two hs) (W.weighted c hc) ht
  apply he.congr
  · intro j
    exact ae_of_all _ fun z => by simp [frozen, hc]
  apply integral_congr_ae
  filter_upwards [W.boxes] with z hz
  unfold dot
  simp only [Finset.mul_sum, mul_one]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination g z * W.G c i false z * slope ψ i z * sq_sqrt hz.1

private lemma migration (hr : Refines F m₀ p₀ v₀) (hψ : IsTestFunction T ψ) :
    Tendsto (fun j => ∫ z, F.sampled .migrating ψ (W.idx j) z ∂M.cylinder T) atTop
      (𝓝 (-2 * (∫ z, M.D (L.v .migrating z) (L.v .proliferating z) (L.v .tissue z) *
          √(1 + L.v .migrating z) * W.dot ψ .migrating z ∂M.cylinder T) +
        (∫ z, M.P.c₁ * L.v .tissue z / (1 + L.v .tissue z) * L.v .migrating z *
          W.dot ψ .tissue z ∂M.cylinder T) -
        (∫ z, M.P.c₂ * L.v .migrating z * W.dot ψ .proliferating z ∂M.cylinder T) +
        ∫ z, source M .migrating (L.v .migrating z) (L.v .proliferating z) (L.v .tissue z) *
          ψ z.1 z.2 ∂M.cylinder T)) := by
  have hd := (W.diffusion_pair hψ).scale (-2)
  have hv := W.transport_pair hr hψ .tissue (by decide) W.sensitivity
  have hp := W.transport_pair hr hψ .proliferating (by decide) (constant _ M.P.c₂)
  have h := ((hd.add hv).sub hp).add (W.reactions .migrating hψ)
  apply h.tends.congr'
  refine Eventually.of_forall fun j => integral_congr_ae ?_
  apply ae_restrict_of_forall_mem (M.open_domain.measurableSet.prod measurableSet_Ioo)
  intro z hz
  let l := W.idx j
  let t := F.path l
  let k := ⌊z.2 / F.h l⌋₊
  let u := t.u (k + 1)
  let s := fun x => ψ x (k * F.h l)
  let x := z.1
  let D := M.D (u.m x) (u.p x) (u.v x)
  let b := M.P.c₁ * u.v x / (1 + u.v x)
  let r := 1 - u.m x / F.K l
  have hx : x ∈ M.Ω := hz.1
  have hm := (u.bm x (subset_closure hx)).1
  have hd (i) : 2 * √(1 + u.m x) * M.dx (fun y => √(1 + u.m y)) i x =
      u.m x * r * M.dx (t.q k) i x := by
    have hs : 0 < 2 * √(1 + u.m x) := by positivity
    rw [mul_comm]
    exact (eq_div_iff hs.ne').mp (t.dx_sqrt k zero_le_one i hx)
  have hs (i) : slope ψ i (W.left j z) = M.dx s i x := by
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (M.hasFDerivAt_interior (slice_smooth hψ _).contDiffOn hx).fderiv
  let a := (t.u k).reaction u .migrating x * s x
  change -2 * (√(1 + u.m x) * D * W.frozen ψ .migrating j z) +
    √(u.m x) * (b * r) * W.frozen ψ .tissue j z -
    √(u.m x) * (M.P.c₂ * r) * W.frozen ψ .proliferating j z + a =
    a - if Component.migrating = .migrating then ∑ i, u.flux (t.q k) i x * M.dx s i x else 0
  rw [ite_eq_left rfl, sub_eq_neg_add a]
  apply congrArg (· + a)
  unfold frozen
  simp only [hs, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -2 * (√(1 + u.m x) * D * (M.dx (fun y => √(1 + u.m y)) i x * M.dx s i x)) +
    √(u.m x) * (b * r) * (√(u.m x) * M.dx u.v i x * M.dx s i x) -
    √(u.m x) * (M.P.c₂ * r) * (√(u.m x) * M.dx u.p i x * M.dx s i x) =
    -((D * (u.m x * r) * M.dx (t.q k) i x - b * (u.m x * r) * M.dx u.v i x +
      M.P.c₂ * (u.m x * r) * M.dx u.p i x) * M.dx s i x)
  linear_combination -D * M.dx s i x * hd i +
    (b * r * M.dx u.v i x - M.P.c₂ * r * M.dx u.p i x) * M.dx s i x * sq_sqrt hm

/-- In dimension at most three, suppose an `Approximation` refines the given `InitialData`.
For any `CylinderLimit` on a positive finite horizon, its limiting fields form a weak solution
on that horizon. -/
theorem solves (hn : n ≤ 3) (h₀ : InitialData M.Ω m₀ p₀ v₀)
    (hr : Refines F m₀ p₀ v₀) (W : CylinderLimit L T) :
    IsWeakSolution M.Ω M.P M.D m₀ p₀ v₀ T (fun x t => L.v .migrating (x, t))
      (fun x t => L.v .proliferating (x, t)) (fun x t => L.v .tissue (x, t)) := by
  obtain ⟨hm, hp, hv⟩ := InitialData.integrableOn M.domain.2.2.2.1 h₀
  obtain ⟨hs, hi⟩ := W.migrating_slices hn
  have hb (c) (hc : c ≠ .migrating) := (W.bounded_field c hc true).limit
  refine ⟨hm, hp, hv, W.boxes.mono (fun _ h => ⟨h.1, h.2.1.1, h.2.2.1⟩),
    (W.strong .migrating true (fun _ => rfl)).limit.aestronglyMeasurable, hs, hi,
    hb .proliferating (by decide), hb .tissue (by decide), W.diffusivity.limit,
    _, _, _, W.carrier_mem .migrating, W.carrier_mem .proliferating, W.carrier_mem .tissue,
    fun i => (W.weighted .proliferating (by decide) i).limit,
    fun i => (W.weighted .tissue (by decide) i).limit, ?_⟩
  intro ψ hψ
  have h₁ := W.tested (c := .migrating) h₀.1 hr.init_m hr hψ
  have h₂ := W.tested (c := .proliferating) h₀.2.1 hr.init_p hr hψ
  have h₃ := W.tested (c := .tissue) h₀.2.2.1 hr.init_v hr hψ
  have hother (c) (hc : c ≠ .migrating) (j) (z) :
      F.sampled c ψ (W.idx j) z = W.reaction c ψ j z := by
    simp [Approximation.sampled, Trajectory.rhs, State.testRhs, hc, reaction, left]
  simp_rw [hother .proliferating (by decide)] at h₂
  simp_rw [hother .tissue (by decide)] at h₃
  exact ⟨tendsto_nhds_unique h₁ (W.migration hr hψ),
    tendsto_nhds_unique h₂ (W.reactions .proliferating hψ).tends,
    tendsto_nhds_unique h₃ (W.reactions .tissue hψ).tends⟩

end CylinderLimit

/-- For an entropy model in dimension at most three, assume `InitialData` and `ApproxData`,
with uniform upper bounds on both nondiffusing initial families on `Ω` for parameters in
`(0,1)`. There is a global weak solution with uniformly bounded `L¹` migrating mass for almost
every positive time and globally essentially bounded nondiffusing fields. -/
theorem weak_existence (M : EntropyModel n) (hn : n ≤ 3) {m₀ε : ℝ → E n → ℝ}
    (h₀ : InitialData M.Ω m₀ p₀ v₀) (hε : ApproxData M.Ω M.ρ m₀ p₀ v₀ m₀ε M.p₀ε M.v₀ε)
    (hp : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.p₀ε a x = y})
    (hv : BddAbove {y | ∃ a ∈ Ioo (0 : ℝ) 1, ∃ x ∈ M.Ω, M.v₀ε a x = y}) :
    ∃ m p v : E n → ℝ → ℝ, IsGlobalWeakSolution M.Ω M.P M.D m₀ p₀ v₀ m p v ∧
      (∃ K : ℝ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        MemLp (fun x => m x t) 1 (volume.restrict M.Ω) ∧ (∫ x in M.Ω, ‖m x t‖) ≤ K) ∧
      MemLp (fun z : E n × ℝ => p z.1 z.2) ⊤ (volume.restrict (M.Ω ×ˢ Ioi 0)) ∧
      MemLp (fun z : E n × ℝ => v z.1 z.2) ⊤ (volume.restrict (M.Ω ×ˢ Ioi 0)) := by
  obtain ⟨P⟩ := M.exists_probes
  obtain ⟨F, hr⟩ := M.exists_refinement P h₀ hε hp hv
  obtain ⟨L⟩ := F.fieldLimit hn
  refine ⟨fun x t => L.v .migrating (x, t), fun x t => L.v .proliferating (x, t),
    fun x t => L.v .tissue (x, t), ?_, ⟨_, L.global_mass hr⟩,
    L.global_bounded .proliferating (by decide), L.global_bounded .tissue (by decide)⟩
  intro T hT
  obtain ⟨W⟩ := L.extract hT
  exact W.solves hn h₀ hr

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
