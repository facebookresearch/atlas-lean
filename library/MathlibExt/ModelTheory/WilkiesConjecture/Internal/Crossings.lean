/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Elimination

/-!
# Regular levels and oriented boundary points of a compact curve
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

noncomputable section

variable {E : Type} [TopologicalSpace E] {p : E → ℝ} {S L R : Set E} {x : E}

private theorem compact_component [T2Space E] (hc : IsCompact S) (hx : x ∈ S) :
    IsCompact (connectedComponentIn S x) := by
  have h : closure (connectedComponentIn S x) ⊆ connectedComponentIn S x :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hc.isClosed)
  exact hc.of_isClosed_subset (isClosed_of_closure_subset h) (connectedComponentIn_subset _ _)

private theorem min_iff (hp : Continuous p) (hx : x ∈ S) :
    IsMinOn p (connectedComponentIn S x) x ↔
    ∀ᶠ t in 𝓝[<] (p x), t ∉ p '' connectedComponentIn S x := by
  constructor
  · intro h
    filter_upwards [self_mem_nhdsWithin] with t ht
    rintro ⟨z, hz, rfl⟩; exact (show p z < p x from ht).not_ge (h hz)
  · intro h z hz
    by_contra hn'
    have hn := lt_of_not_ge hn'
    obtain ⟨t, ht, ht'⟩ := (h.and (show ∀ᶠ t in 𝓝[<] (p x), t ∈ Ioo (p z) (p x) from
      Ioo_mem_nhdsLT hn)).exists
    exact ht (isPreconnected_connectedComponentIn.intermediate_value hz
      (mem_connectedComponentIn hx) hp.continuousOn ⟨ht'.1.le, ht'.2.le⟩)

private theorem max_iff (hp : Continuous p) (hx : x ∈ S) :
    IsMaxOn p (connectedComponentIn S x) x ↔
    ∀ᶠ t in 𝓝[>] (p x), t ∉ p '' connectedComponentIn S x := by
  constructor
  · intro h
    filter_upwards [self_mem_nhdsWithin] with t ht
    rintro ⟨z, hz, rfl⟩; exact (show p x < p z from ht).not_ge (h hz)
  · intro h z hz
    by_contra hn'
    have hn := lt_of_not_ge hn'
    obtain ⟨t, ht, ht'⟩ := (h.and (show ∀ᶠ t in 𝓝[>] (p x), t ∈ Ioo (p x) (p z) from
      Ioo_mem_nhdsGT hn)).exists
    exact ht (isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hx) hz hp.continuousOn ⟨ht'.1.le, ht'.2.le⟩)

private theorem image_component [T2Space E] (hc : IsCompact S) (hp : Continuous p)
    (hs : L ⊆ S) (hL : ∀ x ∈ S, x ∈ L ↔ IsMinOn p (connectedComponentIn S x) x)
    (hi : ∀ x ∈ S, InjOn p (connectedComponentIn S x)) :
    BijOn (connectedComponentIn S) L (connectedComponentIn S '' S) := by
  refine ⟨fun x hx => mem_image_of_mem _ (hs hx), ?_, ?_⟩
  · intro x hx y hy h
    have h₁ := (hL x (hs hx)).mp hx
    have h₂ := (hL y (hs hy)).mp hy
    have hx' := mem_connectedComponentIn (hs hx)
    have hy' := mem_connectedComponentIn (hs hy)
    rw [← h] at hy' h₂
    exact hi x (hs hx) hx' hy' (le_antisymm (h₁ hy') (h₂ hx'))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hm⟩ := (compact_component hc hx).exists_isMinOn
      ⟨_, mem_connectedComponentIn hx⟩ hp.continuousOn
    have he := connectedComponentIn_eq hy
    exact ⟨y, (hL y (connectedComponentIn_subset _ _ hy)).mpr (he ▸ hm), he.symm⟩

-- In a compact subset of a Hausdorff space on whose components the continuous function `p` is
-- injective, the sets of left ends and of right ends of the components have equal `ncard`.
private theorem paired_ends [T2Space E] (hc : IsCompact S) (hp : Continuous p)
    (hi : ∀ x ∈ S, InjOn p (connectedComponentIn S x))
    (hl : L ⊆ S) (hr : R ⊆ S)
    (hL : ∀ x ∈ S, ∀ᶠ t in 𝓝[<] (p x), t ∈ p '' connectedComponentIn S x ↔ x ∉ L)
    (hR : ∀ x ∈ S, ∀ᶠ t in 𝓝[>] (p x), t ∈ p '' connectedComponentIn S x ↔ x ∉ R) :
    L.ncard = R.ncard := by
  have h₁ : ∀ x ∈ S, x ∈ L ↔ IsMinOn p (connectedComponentIn S x) x := by
    intro x hx; rw [min_iff hp hx]
    exact ⟨fun he => (hL x hx).mono fun _ h h' => h.mp h' he, fun h => by
      obtain ⟨t, ht, ht'⟩ := (h.and (hL x hx)).exists
      exact of_not_not fun he => ht (ht'.mpr he)⟩
  have h₂ : ∀ x ∈ S, x ∈ R ↔ IsMinOn (-p) (connectedComponentIn S x) x := by
    intro x hx
    have he : IsMinOn (-p) (connectedComponentIn S x) x ↔
        IsMaxOn p (connectedComponentIn S x) x := by
          simp [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter]
    rw [he, max_iff hp hx]
    exact ⟨fun he => (hR x hx).mono fun _ h h' => h.mp h' he, fun h => by
      obtain ⟨t, ht, ht'⟩ := (h.and (hR x hx)).exists
      exact of_not_not fun he => ht (ht'.mpr he)⟩
  exact (image_component hc hp hl h₁ hi).ncard_eq.trans
    (image_component hc hp.neg hr h₂ (fun x hx a ha b hb he =>
      hi x hx ha hb (neg_injective he))).ncard_eq.symm

-- Let `x ∈ S ⊆ T`, let `p` be injective on the component of `x` in `T`, and let `u` be a local
-- section of `p` through `x` in that component, continuous near `p x`. If `u t ∈ S` has the
-- constant truth value `P` for `t` just to the right of `p x`, then so has the statement that `p`
-- attains `t` on the component of `x` in `S`.
private theorem component_right {T : Set E} {u : ℝ → E} (hx : x ∈ S) (hst : S ⊆ T)
    (hi : InjOn p (connectedComponentIn T x)) (he : u (p x) = x)
    (hu : ∀ᶠ t in 𝓝 (p x), u t ∈ connectedComponentIn T x ∧ p (u t) = t ∧ ContinuousAt u t)
    {P : Prop} (hh : ∀ᶠ t in 𝓝[>] (p x), u t ∈ S ↔ P) :
    ∀ᶠ t in 𝓝[>] (p x), t ∈ p '' connectedComponentIn S x ↔ P := by
  have hsub := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) ((connectedComponentIn_subset S x).trans hst)
  obtain ⟨b, hb, hs⟩ := (nhdsGT_basis _).mem_iff.mp
    ((eventually_nhdsWithin_of_eventually_nhds hu).and hh)
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  constructor
  · rintro ⟨y, hy, hpy⟩
    have hyt := hi (hsub hy) (hs ht).1.1 (hpy.trans (hs ht).1.2.1.symm)
    exact (hs ht).2.mp (hyt ▸ connectedComponentIn_subset _ _ hy)
  · intro h
    have h₀ : ∀ r ∈ Ico (p x) b, u r ∈ S ∧ ContinuousAt u r := by
      intro r hr
      rcases hr.1.eq_or_lt with hr' | hr'
      · subst r; exact ⟨he.symm ▸ hx, hu.self_of_nhds.2.2⟩
      exact ⟨(hs ⟨hr', hr.2⟩).2.mpr h, (hs ⟨hr', hr.2⟩).1.2.2⟩
    have hpre := (isPreconnected_Ico.image u (fun r hr => (h₀ r hr).2.continuousWithinAt))
    have hsub' := hpre.subset_connectedComponentIn (show x ∈ u '' Ico (p x) b from
      ⟨_, ⟨le_rfl, hb⟩, he⟩) (image_subset_iff.mpr fun r hr => (h₀ r hr).1)
    exact ⟨u t, hsub' (mem_image_of_mem _ ⟨ht.1.le, ht.2⟩), (hs ht).1.2.1⟩

-- The statement of `component_right` with `t` just to the left of `p x` in the hypothesis and the
-- conclusion.
private theorem component_left {T : Set E} {u : ℝ → E} (hx : x ∈ S) (hst : S ⊆ T)
    (hi : InjOn p (connectedComponentIn T x)) (he : u (p x) = x)
    (hu : ∀ᶠ t in 𝓝 (p x), u t ∈ connectedComponentIn T x ∧ p (u t) = t ∧ ContinuousAt u t)
    {P : Prop} (hh : ∀ᶠ t in 𝓝[<] (p x), u t ∈ S ↔ P) :
    ∀ᶠ t in 𝓝[<] (p x), t ∈ p '' connectedComponentIn S x ↔ P := by
  have hsub := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) ((connectedComponentIn_subset S x).trans hst)
  obtain ⟨b, hb, hs⟩ := (nhdsLT_basis _).mem_iff.mp
    ((eventually_nhdsWithin_of_eventually_nhds hu).and hh)
  filter_upwards [Ioo_mem_nhdsLT hb] with t ht
  constructor
  · rintro ⟨y, hy, hpy⟩
    have hyt := hi (hsub hy) (hs ht).1.1 (hpy.trans (hs ht).1.2.1.symm)
    exact (hs ht).2.mp (hyt ▸ connectedComponentIn_subset _ _ hy)
  · intro h
    have h₀ : ∀ r ∈ Ioc b (p x), u r ∈ S ∧ ContinuousAt u r := by
      intro r hr
      rcases hr.2.eq_or_lt with hr' | hr'
      · subst r; exact ⟨he.symm ▸ hx, hu.self_of_nhds.2.2⟩
      exact ⟨(hs ⟨hr.1, hr'⟩).2.mpr h, (hs ⟨hr.1, hr'⟩).1.2.2⟩
    have hpre := (isPreconnected_Ioc.image u (fun r hr => (h₀ r hr).2.continuousWithinAt))
    have hsub' := hpre.subset_connectedComponentIn (show x ∈ u '' Ioc b (p x) from
      ⟨_, ⟨hb, le_rfl⟩, he⟩) (image_subset_iff.mpr fun r hr => (h₀ r hr).1)
    exact ⟨u t, hsub' (mem_image_of_mem _ ⟨ht.1, ht.2.le⟩), (hs ht).1.2.1⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MeasureTheory

noncomputable section

variable {n d : ℕ} {G : Vec (n + 1) → Vec n} {H : Vec (n + 1) → ℝ} {x : Vec (n + 1)}
  {s : Finset (Fin (n + 1))}

-- The map collecting the exponential level and the equations of the lifted system.
def sweep (i : Fin n) (G : Vec (n + 1) → Vec n) (x : Vec (n + 1)) := prepend (level i x) (G x)

-- The regular locus of the lifted curve.
def locus (i : Fin n) (G : Vec (n + 1) → Vec n) := {x | G x = 0} ∩ {x | augDet i G x ≠ 0}

-- The rate of change of an observable in the exponential level parameter.
def rate (i : Fin n) (G : Vec (n + 1) → Vec n) (H : Vec (n + 1) → ℝ) (x : Vec (n + 1)) :=
  fderiv ℝ H x (velocity (sweep i G) (axis n 1) x)

variable (i : Fin n)

private theorem sweep_smooth (hG : ContDiff ℝ 1 G) : ContDiff ℝ 1 (sweep i G) := by
  apply contDiff_pi.mpr; intro j
  cases j using Fin.cases with
  | zero => exact level_smooth i
  | succ j => simp only [sweep, Fin.cons_succ]; exact contDiff_pi.mp hG j

-- For a system of bounded degree, the level is injective on each preconnected part of the regular
-- locus.
private theorem level_inj (hG : ∀ j, Cost s d fun z => G z j) {T : Set (Vec (n + 1))}
    (hc : IsPreconnected T) (ht : T ⊆ locus i G) : InjOn (level i) T := by
  have h : ContDiff ℝ 1 G := contDiff_pi.mpr fun j => (hG j).smooth
  exact injOn_regular_curve (level i) G (level_smooth i).continuous (sweep_smooth i h)
    (isOpen_ne_fun (aug_cost i hG).diff.continuous continuous_const)
    (aug_regular i (h.differentiable one_ne_zero)) hc ht

-- For a system of bounded degree, a local parametrisation by the level through a regular point
-- stays on its connected component.
private theorem sweep_path (hG : ∀ j, Cost s d fun z => G z j) (hx : x ∈ locus i G) :
    ∃ u : ℝ → Vec (n + 1), u (level i x) = x ∧
      HasDerivAt u (velocity (sweep i G) (axis n 1) x) (level i x) ∧
      ∀ᶠ t in 𝓝 (level i x), u t ∈ connectedComponentIn (locus i G) x ∧
        level i (u t) = t ∧ ContinuousAt u t := by
  have h : ContDiff ℝ 1 G := contDiff_pi.mpr fun j => (hG j).smooth
  have hn : detJac (sweep i G) x ≠ 0 := by
    rw [detJac_eq]; exact aug_regular i (h.differentiable one_ne_zero) x hx.2
  have he : sweep i G x = axis n (level i x) := congrArg (prepend _) hx.1
  obtain ⟨u, hu, hd, ht⟩ := inverse_branch (sweep_smooth i h) hn (axis_deriv (level i x))
    (Continuous.finCons continuous_id continuous_const) he
  have hne : ∀ᶠ t in 𝓝 (level i x), augDet i G (u t) ≠ 0 :=
    ((aug_cost i hG).diff.continuous.continuousAt.comp hd.continuousAt).eventually_ne
      (by simp only [Function.comp_apply, hu]; exact hx.2)
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht.and hne)
  have hs' : u '' Ioo a b ⊆ locus i G := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, (hs ht).2⟩
    have h₀ := congrArg drop (hs ht).1.1.1
    simpa only [mem_ofPred_eq, sweep, axis, Fin.tail_cons] using h₀
  have hc := isPreconnected_Ioo.image u (fun t h => (hs h).1.2.continuousWithinAt)
  have hsub := hc.subset_connectedComponentIn (show x ∈ u '' Ioo a b from ⟨_, hab, hu⟩) hs'
  refine ⟨u, hu, hd, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hab] with t ht
  exact ⟨hsub (mem_image_of_mem _ ht), congrFun (hs ht).1.1.1 0, (hs ht).1.2⟩

private theorem sard_piece (hG : ∀ j, Cost s d fun z => G z j) (hH : Differentiable ℝ H)
    {T : Set (Vec (n + 1))} (hc : IsPreconnected T) (ht : T ⊆ locus i G) :
    volume (H '' {z ∈ T | rate i G H z = 0}) = 0 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  let U := connectedComponentIn (locus i G) x
  let f := Function.invFunOn (level i) U
  have hh : T ⊆ U := hc.subset_connectedComponentIn hx ht
  have hinj : InjOn (level i) U := level_inj i hG isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _)
  have h₀ : volume ((H ∘ f) '' {t | HasDerivAt (H ∘ f) 0 t}) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro t h
      have hd : HasDerivAt (H ∘ f) 0 t := h
      simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := {t | HasDerivAt (H ∘ f) 0 t})
    · intro t _; simp
  refine measure_mono_null ?_ h₀
  rintro _ ⟨z, ⟨hz, hr⟩, rfl⟩
  have he : f (level i z) = z := hinj.leftInvOn_invFunOn (hh hz)
  refine ⟨level i z, ?_, congrArg H he⟩
  obtain ⟨u, hu, hd, hs⟩ := sweep_path i hG (ht hz)
  have hd' := (hH _).hasFDerivAt.comp_hasDerivAt _ hd
  unfold rate at hr
  rw [hu, hr] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [hs] with t ht'
  have hut : u t ∈ U := by unfold U; rw [connectedComponentIn_eq (hh hz)]; exact ht'.1
  exact congrArg H ((congrArg f ht'.2.1.symm).trans (hinj.leftInvOn_invFunOn hut))

-- For a system of bounded degree, the critical values of a differentiable function on the regular
-- locus form a null set.
theorem sweep_sard (hG : ∀ j, Cost s d fun z => G z j) (hH : Differentiable ℝ H) :
    volume (H '' {z ∈ locus i G | rate i G H z = 0}) = 0 := by
  let D := augDet i G
  have hcost : Cost (shift s) (liftDegree n d) (slack G D) := cost_slack hG (aug_cost i hG)
  obtain ⟨C, hC, hc⟩ := (simple_bound (s := shift s) rfl (stepDegree n d)).pieces hcost
  let T := fun j => drop '' C j
  have hT : ∀ j, T j ⊆ locus i G := by
    rintro j _ ⟨z, hz, rfl⟩
    have hh : slack G D z = 0 :=
      show z ∈ {z | slack G D z = 0} by rw [hC]; exact mem_iUnion.mpr ⟨j, hz⟩
    obtain ⟨ha, hb⟩ := slack_eq_zero.mp hh
    exact ⟨ha, right_ne_zero_of_mul_eq_one hb⟩
  have h₀ : volume (⋃ j, H '' {z ∈ T j | rate i G H z = 0}) = 0 :=
    measure_iUnion_null fun j => sard_piece i hG hH
        ((hc j).image drop continuous_id.finTail.continuousOn) (hT j)
  refine measure_mono_null ?_ h₀
  rintro _ ⟨z, ⟨hz, hr⟩, rfl⟩
  have h : prepend (D z)⁻¹ z ∈ {w | slack G D w = 0} := by
    rw [mem_ofPred_eq, slack_eq_zero]; simp only [Fin.tail_cons, Fin.cons_zero]
    exact ⟨hz.1, inv_mul_cancel₀ hz.2⟩
  rw [hC] at h
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨j, z, ⟨⟨_, hj, Fin.tail_cons _ _⟩, hr⟩, rfl⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

noncomputable section

variable {n d : ℕ} {G : Vec (n + 1) → Vec n} {H : Vec (n + 1) → ℝ} {x : Vec (n + 1)}
  {s : Finset (Fin (n + 1))} {δ : ℝ}

private theorem sides {f : ℝ → ℝ} {a r : ℝ} (hf : HasDerivAt f r a) (h : δ ≤ f a)
    (hn : f a = δ → r ≠ 0) :
    (∀ᶠ t in 𝓝[<] a, δ ≤ f t ↔ ¬ (f a = δ ∧ 0 < r)) ∧
    (∀ᶠ t in 𝓝[>] a, δ ≤ f t ↔ ¬ (f a = δ ∧ r < 0)) := by
  rcases h.eq_or_lt with h | h
  · subst δ
    have h₀ : ∀ᶠ t in 𝓝[≠] a, (0 < _root_.slope f a t ∧ 0 < r) ∨
        (_root_.slope f a t < 0 ∧ r < 0) := by
      rcases (hn rfl).lt_or_gt with hr | hr
      · exact (hf.tendsto_slope.eventually (eventually_lt_nhds hr)).mono fun _ ht => Or.inr ⟨ht, hr⟩
      · exact (hf.tendsto_slope.eventually (eventually_gt_nhds hr)).mono fun _ ht => Or.inl ⟨ht, hr⟩
    constructor
    · filter_upwards [self_mem_nhdsWithin, h₀.filter_mono (nhdsWithin_mono a
        (show Iio a ⊆ {a}ᶜ from fun _ hz => ne_of_lt hz))] with t ht he
      have hlt : t - a < 0 := sub_neg.mpr ht
      rw [slope_def_field] at he
      rcases he with ⟨he, hr⟩ | ⟨he, hr⟩
      · have := (lt_div_iff_of_neg hlt).mp he; simp only [true_and]; grind
      · have := (div_lt_iff_of_neg hlt).mp he; simp only [true_and]; grind
    · filter_upwards [self_mem_nhdsWithin, h₀.filter_mono (nhdsWithin_mono a
        (show Ioi a ⊆ {a}ᶜ from fun _ hz => ne_of_gt hz))] with t ht he
      have hlt : 0 < t - a := sub_pos.mpr ht
      rw [slope_def_field] at he
      rcases he with ⟨he, hr⟩ | ⟨he, hr⟩
      · have := (lt_div_iff₀ hlt).mp he; simp only [true_and]; grind
      · have := (div_lt_iff₀ hlt).mp he; simp only [true_and]; grind
  · have ht : ∀ᶠ t in 𝓝 a, δ < f t := hf.continuousAt.eventually (eventually_gt_nhds h)
    exact ⟨eventually_nhdsWithin_of_eventually_nhds (ht.mono fun _ he => iff_of_true he.le
      (fun hh => h.ne' hh.1)), eventually_nhdsWithin_of_eventually_nhds (ht.mono fun _ he =>
        iff_of_true he.le (fun hh => h.ne' hh.1))⟩

-- The part of the regular locus at or above level one where the guard is at least `δ`.
def region (i : Fin n) (G : Vec (n + 1) → Vec n) (H : Vec (n + 1) → ℝ) (δ : ℝ) :=
  {z ∈ locus i G | 1 ≤ level i z ∧ δ ≤ H z}

-- The points at level one on the regular locus.
def crossings (i : Fin n) (G : Vec (n + 1) → Vec n) := {z ∈ locus i G | level i z = 1}

-- The points of the regular locus strictly above level one where the guard equals `δ` and `a` times
-- its rate of change is strictly positive.
def hits (i : Fin n) (G : Vec (n + 1) → Vec n) (H : Vec (n + 1) → ℝ) (δ a : ℝ) :=
  {z ∈ locus i G | 1 < level i z ∧ H z = δ ∧ 0 < a * rate i G H z}

variable (i : Fin n)

private theorem region_sides (hG : ∀ j, Cost s d fun z => G z j) (hH : Differentiable ℝ H)
    (hbound : ∀ z ∈ crossings i G, δ < H z)
    (hreg : ∀ z ∈ locus i G, H z = δ → rate i G H z ≠ 0)
    (hx : x ∈ region i G H δ) :
    (∀ᶠ t in 𝓝[<] (level i x), t ∈ level i '' connectedComponentIn (region i G H δ) x ↔
      x ∉ crossings i G ∪ hits i G H δ 1) ∧
    (∀ᶠ t in 𝓝[>] (level i x), t ∈ level i '' connectedComponentIn (region i G H δ) x ↔
      x ∉ hits i G H δ (-1)) := by
  obtain ⟨u, hu, hd, ht⟩ := sweep_path i hG hx.1
  have hs : HasDerivAt (H ∘ u) (rate i G H x) (level i x) := by
    have h := (hH _).hasFDerivAt.comp_hasDerivAt _ hd
    rw [hu] at h; exact h
  have h₀ : (H ∘ u) (level i x) = H x := congrArg H hu
  have hlr := sides hs (δ := δ) (by rw [h₀]; exact hx.2.2) (by rw [h₀]; exact hreg x hx.1)
  rw [h₀] at hlr
  have hm : ∀ᶠ t in 𝓝 (level i x), u t ∈ region i G H δ ↔ 1 ≤ t ∧ δ ≤ (H ∘ u) t := by
    filter_upwards [ht] with t he
    have hloc := connectedComponentIn_subset _ _ he.1
    simp only [region, mem_ofPred_eq, hloc, true_and, he.2.1, Function.comp_apply]
  have hl : ∀ᶠ t in 𝓝[<] (level i x), 1 ≤ t ↔ 1 < level i x := by
    rcases hx.2.1.eq_or_lt with he | he
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact iff_of_false (not_le.mpr ((show t < level i x from ht').trans_eq he.symm))
          (lt_irrefl _ ∘ fun h => he ▸ h)
    · filter_upwards [Ioo_mem_nhdsLT he] with t ht'; exact iff_of_true ht'.1.le he
  have hsub : region i G H δ ⊆ locus i G := fun _ h => h.1
  have hi := level_inj i hG (T := connectedComponentIn (locus i G) x)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
  constructor
  · apply component_left hx hsub hi hu ht
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hm, hlr.1, hl] with t he he' ht'
    rw [he, he', ht']
    simp only [mem_union, crossings, hits, mem_ofPred_eq, hx.1, true_and, one_mul]
    rcases hx.2.1.eq_or_lt with h | h
    · simp [h]
    · simp [h, h.ne']
  · apply component_right hx hsub hi hu ht
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hm, hlr.2, self_mem_nhdsWithin]
      with t he he' ht'
    have h₁ := hx.2.1.trans (show level i x < t from ht').le
    rw [he, he']
    simp only [h₁, true_and, hits, mem_ofPred_eq, hx.1, neg_one_mul, neg_pos]
    rcases hx.2.1.eq_or_lt with h | h
    · have h₂ := (hbound x ⟨hx.1, h.symm⟩).ne'; simp [h₂, h]
    · simp [h]

-- For a system of bounded degree and a differentiable guard: if the region is compact, the
-- crossings and the hits with positive rate are finite in number, the crossings are strictly inside
-- the guard and the guard is transverse at level `δ`, then the hits with negative rate are as many
-- as the crossings and the hits with positive rate together.
theorem crossing_count (hG : ∀ j, Cost s d fun z => G z j) (hH : Differentiable ℝ H)
    (hbound : ∀ z ∈ crossings i G, δ < H z)
    (hreg : ∀ z ∈ locus i G, H z = δ → rate i G H z ≠ 0)
    (hc : IsCompact (region i G H δ)) (hf : (crossings i G).Finite)
    (hf' : (hits i G H δ 1).Finite) :
    (hits i G H δ (-1)).ncard = (crossings i G).ncard + (hits i G H δ 1).ncard := by
  have hsub : region i G H δ ⊆ locus i G := fun _ hz => hz.1
  have hs : ∀ a, hits i G H δ a ⊆ region i G H δ :=
    fun _ _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.1.ge⟩
  have he := paired_ends (L := crossings i G ∪ hits i G H δ 1) (R := hits i G H δ (-1))
    hc (level_smooth i).continuous (fun x _ => level_inj i hG isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans hsub)) (union_subset (fun z hz =>
        ⟨hz.1, hz.2.ge, (hbound z hz).le⟩) (hs _)) (hs _)
    (fun _ hx => (region_sides i hG hH hbound hreg hx).1)
    (fun _ hx => (region_sides i hG hH hbound hreg hx).2)
  exact he.symm.trans (ncard_union_eq (disjoint_left.mpr fun _ h h' => h'.2.1.ne' h.2) hf hf')

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology MeasureTheory

noncomputable section

variable {n d : ℕ} {G : Vec (n + 1) → Vec n} {H : Vec (n + 1) → ℝ} {x : Vec (n + 1)}
  {s : Finset (Fin (n + 1))} {δ R : ℝ}

-- A square system for the boundary of a guard.
def edge (G : Vec (n + 1) → Vec n) (H : Vec (n + 1) → ℝ) (δ : ℝ) (z : Vec (n + 1)) :=
  prepend (H z - δ) (G z)

-- The radius slack times the squared determinant, which is positive only inside the ball and off
-- the singular locus.
def sweepGuard (i : Fin n) (G : Vec (n + 1) → Vec n) (R : ℝ) (z : Vec (n + 1)) :=
  (R - sumSq z) * augDet i G z ^ 2

variable (i : Fin n)

-- For differentiable `G`, lifting an exponential maps the simple zeros bijectively to the regular
-- crossings.
theorem lift_bij (hG : Differentiable ℝ G) :
    BijOn (liftExp i) (SimpleZeros (G ∘ liftExp i)) (crossings i G) := by
  refine ⟨fun z hz => ⟨⟨hz.1, aug_lift i hG _ hz.2⟩, level_liftExp _ _⟩,
    fun a _ b _ h => by simpa only [liftExp, Fin.tail_cons] using congrArg drop h, ?_⟩
  intro x hx
  have he : liftExp i (drop x) = x := by
    have ht := hx.2
    rw [level, Real.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Real.exp_ne_zero _)] at ht
    unfold liftExp; change prepend (Real.exp (x i.succ)) (drop x) = x
    rw [← ht]; exact Fin.cons_self_tail _
  refine ⟨drop x, ⟨by rw [Function.comp_apply, he]; exact hx.1.1, ?_⟩, he⟩
  rw [det_ne_iff]; intro v hv
  have h₁ : fderiv ℝ G x (prepend (x 0 * v i) v) = 0 := by
    have ht : x 0 = Real.exp (drop x i) := (congrFun he 0).symm
    rw [((hG _).hasFDerivAt.comp (drop x) (diff_liftExp i _).hasFDerivAt).fderiv] at hv
    change fderiv ℝ G (liftExp i (drop x)) (fderiv ℝ (liftExp i) (drop x) v) = 0 at hv
    rwa [fderiv_liftExp, he, ← ht] at hv
  have hz := (aug_ne i x).mp hx.1.2 _ (by simp) h₁
  simpa only [Fin.tail_cons, show drop (0 : Vec (n + 1)) = 0 from rfl] using congrArg drop hz

-- For differentiable `G`, the velocity at a regular point is the only tangent vector with unit
-- derivative of the level.
theorem velocity_iff (hG : Differentiable ℝ G) (hx : augDet i G x ≠ 0) (v : Vec (n + 1)) :
    v = velocity (sweep i G) (axis n 1) x ↔
      v 0 - x 0 * v i.succ = Real.exp (x i.succ) ∧ fderiv ℝ G x v = 0 := by
  have h : detJac (sweep i G) x ≠ 0 := by rw [detJac_eq]; exact aug_regular i hG x hx
  have hi : Function.Injective (fderiv ℝ (sweep i G) x) := by
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ((det_ne_iff _).mp
      (show (fderiv ℝ (sweep i G) x).det ≠ 0 by rwa [← detJac_eq])))
  rw [← hi.eq_iff, jac_velocity _ _ h]
  unfold sweep axis
  rw [fderiv_prepend ((level_smooth i).differentiable one_ne_zero _) (hG _), fderiv_level]
  have he : ∀ (a b : ℝ) (u w : Vec n), prepend a u = prepend b w ↔ a = b ∧ u = w := by
    intro a b u w
    exact ⟨fun h => ⟨congrFun h 0, by simpa using congrArg drop h⟩,
      fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
  rw [he, Real.exp_neg, mul_comm (Real.exp (x i.succ))⁻¹, ← div_eq_mul_inv,
    div_eq_one_iff_eq (Real.exp_ne_zero _)]

-- For differentiable `G` and `H`, every oriented hit is a simple zero of the boundary equations.
theorem hit_simple (hG : Differentiable ℝ G) (hH : Differentiable ℝ H) (a : ℝ)
    (hx : x ∈ hits i G H δ a) : x ∈ SimpleZeros (edge G H δ) := by
  have hn : rate i G H x ≠ 0 := right_ne_zero_of_mul (ne_of_gt hx.2.2.2)
  have hd := aug_regular i hG x hx.1.2
  let V := velocity (sweep i G) (axis n 1) x
  refine ⟨?_, (det_ne_iff _).mpr fun v he => ?_⟩
  · simp only [edge, hx.2.2.1, sub_self, show G x = 0 from hx.1.1]
    funext j; cases j using Fin.cases <;> simp
  unfold edge at he
  rw [fderiv_prepend ((hH x).sub_const δ) (hG x), fderiv_sub_const] at he
  have h₁ : fderiv ℝ H x v = 0 := congrFun he 0
  have h₂ : fderiv ℝ G x v = 0 := by
    have h := congrArg drop he; simp only [Fin.tail_cons] at h; exact h
  let t := fderiv ℝ (level i) x v
  have heq : v = t • V := by
    apply sub_eq_zero.mp
    apply (det_ne_iff _).mp hd
    rw [map_sub, map_smul]
    have hd' : detJac (sweep i G) x ≠ 0 := by rw [detJac_eq]; exact hd
    have hvel := jac_velocity (axis n 1) x hd'
    change fderiv ℝ (sweep i G) x v - t • fderiv ℝ (sweep i G) x V = 0
    rw [show fderiv ℝ (sweep i G) x V = axis n 1 from hvel]
    unfold sweep; rw [fderiv_prepend ((level_smooth i).differentiable one_ne_zero _) (hG _), h₂]
    funext j; cases j using Fin.cases <;> simp [axis, t]
  rw [heq, map_smul, smul_eq_mul] at h₁
  rw [heq, (mul_eq_zero.mp h₁).resolve_right hn, zero_smul]

-- For a system of bounded degree and `δ > 0`, the region cut out by the guard `sweepGuard` is
-- compact.
theorem region_compact (hG : ∀ j, Cost s d fun z => G z j) (R : ℝ) (hδ : 0 < δ) :
    IsCompact (region i G (sweepGuard i G R) δ) := by
  have hgc : Continuous G := continuous_pi fun j => (hG j).diff.continuous
  have hc : Continuous (sweepGuard i G R) :=
    (continuous_const.sub continuous_sumSq).mul ((aug_cost i hG).diff.continuous.pow 2)
  let S := {x | G x = 0} ∩ {x | 1 ≤ level i x} ∩ {x | δ ≤ sweepGuard i G R x}
  have hs : IsClosed S := ((isClosed_eq hgc continuous_const).inter
    (isClosed_le continuous_const (level_smooth i).continuous)).inter
        (isClosed_le continuous_const hc)
  have he : region i G (sweepGuard i G R) δ = S ∩ {x | sumSq x ≤ R} := by
    ext x; constructor
    · rintro ⟨⟨hg, hd⟩, hl, hb⟩
      have h₀ : 0 < (R - sumSq x) * augDet i G x ^ 2 := hδ.trans_le hb
      exact ⟨⟨⟨hg, hl⟩, hb⟩, (sub_pos.mp (pos_of_mul_pos_left h₀ (sq_nonneg _))).le⟩
    · rintro ⟨⟨⟨hg, hl⟩, hb⟩, _⟩
      refine ⟨⟨hg, ?_⟩, hl, hb⟩
      have h₀ : 0 < (R - sumSq x) * augDet i G x ^ 2 := hδ.trans_le hb
      intro h; simp [h] at h₀
  rw [he]; exact isCompact_sumSq_le hs R

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
