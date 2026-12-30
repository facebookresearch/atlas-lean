/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.Normal
public import Domains.Biology.SmallEquilibriumBranch.Model
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar solution on the original domain

The value and gradient of the variational solution have continuous representatives by the
patch estimate. The closed graph theorem gives continuous dependence in the uniform norm.
The second derivative argument requires a square-root modulus for the load only in the
individual coordinate charts.
-/

open Filter Set Metric MeasureTheory
open scoped RealInnerProductSpace Topology InnerProduct ENNReal ContDiff
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE
open DirichletRegularity.Dirichlet DirichletRegularity.Frozen
open DirichletRegularity.Regularity DirichletRegularity.Scalar DirichletRegularity.Excess
open DirichletRegularity.Tangential DirichletRegularity.Normal

noncomputable section
namespace SmallEquilibriumBranch.Classical

variable {d : ℕ} {Ω : Set (E d)} {a c r s : ℝ} {n p : E d} {D f v : E d → ℝ}
  {g : E d → E d} {u F : Jet d}

/-- A bounded open set in positive dimension with local `C³` defining functions whose gradients
are nonzero at the respective boundary points. -/
public structure Domain (Ω : Set (E d)) : Prop where
  dim : 0 < d
  op : IsOpen Ω
  compact : IsCompact (closure Ω)
  boundary : ∀ x ∈ frontier Ω, ∃ ρ : E d → ℝ, ContDiffAt ℝ 3 ρ x ∧ ρ x = 0 ∧
    gradient ρ x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0

private structure Chart (Ω : Set (E d)) (p : E d) where
  n : E d
  e : E d ≃ₜ E d
  r : ℝ
  unit : n = 0 ∨ ‖n‖ = 1
  center : e 0 = p
  smooth : ContDiff ℝ 3 e
  inverse : ContDiff ℝ 3 e.symm
  volume_eq : MeasurePreserving e volume volume
  pos : 0 < r
  side : ∀ y, ‖y‖ < r → (e y ∈ Ω ↔ n = 0 ∨ 0 < ⟪n, y⟫)
  maps : MapsTo e (cap n r) (closure Ω)

private def Domain.chart (h : Domain Ω) (x : closure Ω) : Chart Ω x := by
  apply Classical.choice
  obtain ⟨n, e, r, hn, he, hs, hi, hm, hr, ht, hc⟩ := coordinates h.op h.boundary x.property
  exact ⟨⟨n, e, r, hn, he, hs, hi, hm, hr, ht, hc⟩⟩

/-- The closure of a domain with regular defining functions admits unique derivatives.
Each closure point is the image of the center of a cap under a local diffeomorphism. -/
public lemma Domain.unique (H : Domain Ω) : UniqueDiffOn ℝ (closure Ω) := by
  intro p hp
  let X := H.chart ⟨p, hp⟩
  have hd := (X.smooth.differentiable (by norm_num) 0).hasFDerivAt
  have hsur : Function.Surjective (fderiv ℝ X.e 0) := by
    have h := fderiv_comp (X.e 0) (X.smooth.differentiable (by norm_num) (X.e.symm (X.e 0)))
      (X.inverse.differentiable (by norm_num) (X.e 0))
    rw [X.e.symm_apply_apply, show ⇑X.e ∘ ⇑X.e.symm = id by ext; simp, fderiv_id] at h
    exact fun y => ⟨fderiv ℝ X.e.symm (X.e 0) y, congrArg (fun T : E d →L[ℝ] E d => T y) h.symm⟩
  have hzero : (0 : E d) ∈ cap X.n X.r := by simp [cap, X.pos.le]
  have h := (hd.hasFDerivWithinAt.uniqueDiffWithinAt (unique_cap X.n X.pos 0 hzero)
    hsur.denseRange).mono X.maps.image_subset
  rwa [X.center] at h

variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def Half (S : Set (E d)) (f : E d → V) : Prop :=
  ContinuousOn f S ∧ ∃ K ≥ (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ K * √(dist x y)

/-- In every volume-preserving `C³` chart with `C³` inverse centered at a closure point and
identifying the domain locally with a ball or a flat half-ball, the pullback of the field
is continuous with a square-root modulus on some positive-radius closed cap. -/
public def Nice (Ω : Set (E d)) (f : E d → V) : Prop :=
  ∀ p ∈ closure Ω, ∀ X : Chart Ω p, ∃ s ∈ Ioc 0 X.r, Half (cap X.n s) (f ∘ X.e)

omit [NormedSpace ℝ V] in
private lemma Half.mono {S T : Set (E d)} {h : E d → V} (hh : Half S h) (hst : T ⊆ S) :
    Half T h := by
  obtain ⟨hc, K, hK, h⟩ := hh
  exact ⟨hc.mono hst, K, hK, fun x hx y hy => h _ (hst hx) _ (hst hy)⟩

omit [NormedSpace ℝ V] in
private lemma Half.congr {S : Set (E d)} {h k : E d → V} (hh : Half S h) (he : EqOn k h S) :
    Half S k := by
  obtain ⟨hc, K, hK, h⟩ := hh
  refine ⟨hc.congr he, K, hK, fun x hx y hy => ?_⟩
  rw [he hx, he hy]
  exact h _ hx _ hy

private lemma half_smooth {h : E d → V} (hh : ContDiffOn ℝ 1 h (cap n r)) : Half (cap n r) h := by
  obtain ⟨K, hK, hm⟩ := modulus hh
  exact ⟨hh.continuousOn, K, hK, fun x hx y hy => by rw [dist_comm]; exact hm x hx y hy⟩

omit [NormedSpace ℝ V] in
private lemma Half.sub {S : Set (E d)} {h k : E d → V} (hh : Half S h) (hk : Half S k) :
    Half S (fun x => h x - k x) := by
  obtain ⟨hc, K, hK, hm⟩ := hh
  obtain ⟨hd, L, hL, hl⟩ := hk
  refine ⟨hc.sub hd, K + L, by positivity, fun x hx y hy => ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hm x hx y hy) (hl x hx y hy))

private lemma Half.apply {h : E d → V →L[ℝ] W} {k : E d → V}
    (hh : Half (cap n r) h) (hk : Half (cap n r) k) : Half (cap n r) (fun x => h x (k x)) := by
  obtain ⟨hc, K, hK, hm⟩ := hh
  obtain ⟨hd, L, hL, hl⟩ := hk
  obtain ⟨A, hA⟩ := (cap_compact n r).exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := (cap_compact n r).exists_bound_of_continuousOn hd
  refine ⟨hc.clm_apply hd, |A| * L + K * |B|, by positivity, fun x hx y hy => ?_⟩
  rw [show h x (k x) - h y (k y) = h x (k x - k y) + (h x - h y) (k y) by
    rw [map_sub, sub_apply, sub_add_sub_cancel], add_mul, mul_assoc |A|, mul_right_comm K]
  exact (norm_add_le _ _).trans (add_le_add
    (((h x).le_opNorm _).trans (mul_le_mul ((hA x hx).trans (le_abs_self _))
      (hl x hx y hy) (norm_nonneg _) (abs_nonneg _)))
    (((h x - h y).le_opNorm _).trans (mul_le_mul (hm x hx y hy)
      ((hB y hy).trans (le_abs_self _)) (norm_nonneg _) (by positivity))))

private lemma Half.map {h : E d → V} (hh : Half (cap n r) h) (L : V →L[ℝ] W) :
    Half (cap n r) (fun x => L (h x)) :=
  (half_smooth (h := fun _ => L) contDiffOn_const).apply hh

/-- A continuously differentiable field on the closure has a local square-root modulus in
all the coordinates above. -/
public lemma nice_of_c1 {h : E d → V} (hh : ContDiffOn ℝ 1 h (closure Ω)) : Nice Ω h := by
  intro p _ X
  exact ⟨X.r, ⟨X.pos, le_rfl⟩, half_smooth (hh.comp (X.smooth.of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffOn X.maps)⟩

omit [NormedSpace ℝ V] in
/-- The local modulus depends only on the restriction to the closure. -/
public lemma Nice.congr {h k : E d → V} (hh : Nice Ω h) (he : EqOn k h (closure Ω)) : Nice Ω k := by
  intro p hp X
  obtain ⟨s, hs, hm⟩ := hh p hp X
  exact ⟨s, hs, hm.congr fun _ hx => he (X.maps (cap_mono hs.2 _ hx))⟩

omit [NormedSpace ℝ V] in
/-- The class of fields with local square-root moduli is closed under subtraction. -/
public lemma Nice.sub {h k : E d → V} (hh : Nice Ω h) (hk : Nice Ω k) :
    Nice Ω (fun x => h x - k x) := by
  intro p hp X
  obtain ⟨s, hs, h⟩ := hh p hp X
  obtain ⟨t, ht, k⟩ := hk p hp X
  exact ⟨min s t, ⟨lt_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩,
    (h.mono (cap_mono (min_le_left _ _) _)).sub (k.mono (cap_mono (min_le_right _ _) _))⟩

/-- Applying a fixed continuous bilinear map preserves the local square-root modulus. -/
public lemma Nice.bilin {h : E d → V} {k : E d → W} (hh : Nice Ω h) (hk : Nice Ω k)
    (L : V →L[ℝ] W →L[ℝ] Y) : Nice Ω (fun x => L (h x) (k x)) := by
  intro p hp X
  obtain ⟨s, hs, h⟩ := hh p hp X
  obtain ⟨t, ht, k⟩ := hk p hp X
  exact ⟨min s t, ⟨lt_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩,
    ((h.mono (cap_mono (min_le_left _ _) _)).map L).apply (k.mono (cap_mono (min_le_right _ _) _))⟩

private def coeff (D : E d → ℝ) := fun x => D x • ContinuousLinearMap.id ℝ (E d)

private structure Problem (Ω : Set (E d)) (D : E d → ℝ) (c : ℝ) : Prop extends Domain Ω where
  mass : 0 < c
  smooth : ContDiffOn ℝ 2 D (closure Ω)
  elliptic : ∃ a > 0, ∀ x, a ≤ D x
  bounded : MemLp (coeff D) ∞ volume

private structure Weak (Ω : Set (E d)) (D : E d → ℝ) (c : ℝ) (f : E d → ℝ) (u : Jet d) : Prop where
  data : ContinuousOn f (closure Ω)
  solves : ∃ F : Jet d, F.snd = 0 ∧ (⇑F.fst =ᵐ[volume] Ω.indicator f) ∧ Solves Ω (coeff D) c F u

private def Represents (Ω : Set (E d)) (f : E d → V) (u : E d → V) :=
  ContinuousOn f (closure Ω) ∧ (u =ᵐ[volume] Ω.indicator f)

private lemma cap_in_patch (n : E d) (h : s < r) : cap n s ⊆ closure (patch n r) := by
  intro x hx
  have hxr := hx.1.trans_lt h
  by_cases hn : n = 0
  · exact subset_closure ⟨hxr, Or.inl hn⟩
  have ht : Tendsto (fun t : ℝ => x + t • n) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • n := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, ht.norm.eventually (gt_mem_nhds hxr)] with t ht' ht''
  refine ⟨ht'', Or.inr ?_⟩
  rw [inner_add_right, real_inner_smul_right]
  exact add_pos_of_nonneg_of_pos hx.2 (mul_pos ht' (real_inner_self_pos.mpr hn))

private lemma Chart.cap_mem (X : Chart Ω p) (hs : s ≤ X.r) (hr : 0 < s) :
    X.e.symm ⁻¹' cap X.n s ∈ 𝓝[closure Ω] p := by
  have h0 : X.e.symm p = 0 := (congrArg X.e.symm X.center.symm).trans (X.e.symm_apply_apply _)
  have hb := X.e.symm.continuous.continuousAt.preimage_mem_nhds
    (show ball (0 : E d) s ∈ 𝓝 (X.e.symm p) by rw [h0]; exact ball_mem_nhds _ hr)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, hb, ?_⟩
  rintro x ⟨hx, hΩ⟩
  have h1 : X.e.symm x ∈ closure (X.e ⁻¹' Ω) := by
    rw [← X.e.preimage_closure, mem_preimage, X.e.apply_symm_apply]; exact hΩ
  have h2 := isOpen_ball.inter_closure (show X.e.symm x ∈ ball 0 s ∩ closure (X.e ⁻¹' Ω) from
    ⟨hx, h1⟩)
  refine closure_minimal (t := cap X.n s) ?_ (cap_compact _ _).isClosed h2
  intro y hy
  have hy' := mem_ball_zero_iff.mp hy.1
  exact patch_cap _ _ ⟨hy', (X.side y (hy'.trans_le hs)).mp hy.2⟩

private lemma inside_neBot (ho : IsOpen Ω) (hp : p ∈ closure Ω) :
    (𝓝[Ω] p ⊓ ae (volume : Measure (E d))).NeBot := by
  rw [inf_neBot_iff]
  intro A hA B hB
  obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨V, hV, hvo, hvp⟩ := _root_.mem_nhds_iff.mp hU
  have hpos := (hvo.inter ho).measure_pos volume (mem_closure_iff.mp hp V hvo hvp)
  by_contra hn
  have ht : V ∩ Ω ⊆ Bᶜ := fun x hx hxB => hn ⟨x, hs ⟨hV hx.1, hx.2⟩, hxB⟩
  exact (ne_of_gt hpos) (measure_mono_null ht (mem_ae_iff.mp hB))

private def rep (Ω : Set (E d)) (w : E d → V) (x : E d) :=
  limUnder (𝓝[Ω] x ⊓ ae volume) w

omit [NormedSpace ℝ V] in
private lemma rep_on {w h : E d → V} (ho : IsOpen Ω) {A : Set (E d)} (hc : ContinuousOn h A)
    (he : ∀ᵐ x, x ∈ A → w x = h x) (hp : p ∈ closure Ω) (ha : A ∈ 𝓝[closure Ω] p) :
    rep Ω w p = h p := by
  have := inside_neBot ho hp
  apply Tendsto.limUnder_eq
  have hsub : 𝓝[Ω] p ⊓ ae volume ≤ 𝓝[A] p := inf_le_left.trans
    ((nhdsWithin_mono _ subset_closure).trans (nhdsWithin_le_of_mem ha))
  refine ((hc p (mem_of_mem_nhdsWithin hp ha)).mono_left hsub).congr' ?_
  filter_upwards [hsub self_mem_nhdsWithin, (inf_le_right (a := 𝓝[Ω] p)) he] with x hx hx'
  exact (hx' hx).symm

omit [NormedSpace ℝ V] in
private lemma represent {w : E d → V} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hz : ∀ᵐ x, x ∉ Ω → w x = 0)
    (h : ∀ p ∈ closure Ω, ∃ (A : Set (E d)) (k : E d → V), A ∈ 𝓝[closure Ω] p ∧
      ContinuousOn k A ∧ ∀ᵐ x, x ∈ A → w x = k x) : Represents Ω (rep Ω w) w := by
  have local_eq (p) (hp : p ∈ closure Ω) : ∃ A ∈ 𝓝[closure Ω] p,
      ContinuousOn (rep Ω w) A ∧ ∀ᵐ x, x ∈ A → w x = rep Ω w x := by
    obtain ⟨A, k, ha, hk, he⟩ := h p hp
    let B := {x | x ∈ closure Ω ∧ A ∈ 𝓝[closure Ω] x}
    have hs : B ⊆ A := fun x hx => mem_of_mem_nhdsWithin hx.1 hx.2
    have e : EqOn (rep Ω w) k B := fun _ hx => rep_on ho hk he hx.1 hx.2
    refine ⟨B, inter_mem self_mem_nhdsWithin (eventually_eventually_nhdsWithin.mpr ha),
      (hk.mono hs).congr e, ?_⟩
    filter_upwards [he] with x hx hxB using (hx (hs hxB)).trans (e hxB).symm
  constructor
  · intro x hx
    obtain ⟨A, ha, hA, _⟩ := local_eq _ hx
    exact (hA x (mem_of_mem_nhdsWithin hx ha)).mono_of_mem_nhdsWithin ha
  have h' : ∀ᵐ x, x ∈ closure Ω → w x = rep Ω w x := by
    refine hc.induction_on (p := fun A => ∀ᵐ x, x ∈ A → w x = rep Ω w x) (by simp) ?_ ?_ ?_
    · exact fun _ _ h ht => ht.mono fun x hx h' => hx (h h')
    · intro A B hA hB
      filter_upwards [hA, hB] with x hx hy h using h.elim hx hy
    · intro x hx
      obtain ⟨A, ha, _, he⟩ := local_eq _ hx
      exact ⟨A, ha, he⟩
  filter_upwards [hz, h'] with x hx hy
  by_cases hx' : x ∈ Ω
  · rw [indicator_of_mem hx', hy (subset_closure hx')]
  rw [indicator_of_notMem hx', hx hx']

private def back (X : Chart Ω p) (G : E d → E d) (y : E d) :=
  ((fderiv ℝ X.e.symm (X.e y))†) (G y)

private structure Patch (X : Chart Ω p) (D : E d → ℝ) (c : ℝ) (f : E d → ℝ)
    (u w : Jet d) (v : E d → ℝ) (G : E d → E d) (s : ℝ) : Prop where
  pos : 0 < s
  le : s ≤ X.r
  trace : w ∈ zeroTrace (X.e ⁻¹' Ω)
  val : ⇑w.fst =ᵐ[volume] v
  grad : ∀ᵐ y, y ∈ cap X.n s → w.snd y = G y
  val_e : (u.fst ∘ X.e) =ᵐ[volume] v
  grad_e : ∀ᵐ y, y ∈ cap X.n s → u.snd (X.e y) = back X G y
  smooth : ContDiffOn ℝ 1 v (cap X.n s)
  first : ∀ y ∈ patch X.n s, HasGradientAt v (G y) y
  zero : X.n ≠ 0 → v 0 = 0
  modulus : Half (cap X.n s) G
  eqn : ∀ z ∈ zeroTrace (patch X.n s),
    (∫ y, ⟪matrix X.e D y (w.snd y), z.snd y⟫) = ∫ y, (f (X.e y) - c * v y) * z.fst y

private lemma Weak.bounded (H : Problem Ω D c) (h : Weak Ω D c f u)
    (hf : F.snd = 0) (he : ⇑F.fst =ᵐ[volume] Ω.indicator f)
    (hu : Solves Ω (coeff D) c F u) :
    ∃ M ≥ (0 : ℝ), ∀ᵐ x, |F.fst x - c * u.fst x| ≤ M := by
  obtain ⟨K, hK⟩ := H.compact.exists_bound_of_continuousOn h.data
  obtain ⟨a, ha, hall⟩ := H.elliptic
  have hc := H.mass
  have hb : ∀ᵐ x, |F.fst x| ≤ |K| := by
    filter_upwards [he] with x hx
    rw [hx]
    by_cases hx' : x ∈ Ω
    · rw [indicator_of_mem hx', ← Real.norm_eq_abs]
      exact (hK _ (subset_closure hx')).trans (le_abs_self _)
    simp [hx']
  have hp : ∀ᵐ x, ∀ v, 0 ≤ ⟪coeff D x v, v⟫ := by
    filter_upwards with x v
    have hD := ha.trans_le (hall x)
    simp only [coeff, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    positivity
  have hz := hu.ae_bound H.bounded hp hc hf (div_nonneg (abs_nonneg K) hc.le)
    (by rw [mul_div_cancel₀ _ hc.ne']; exact hb)
  refine ⟨|K| + |K|, by positivity, ?_⟩
  filter_upwards [hb, hz] with x hx hx'
  apply (abs_sub _ _).trans (add_le_add hx _)
  rw [abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hx' hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

private lemma compact_chart (H : Domain Ω) (X : Chart Ω p) : IsCompact (closure (X.e ⁻¹' Ω)) := by
  rw [← X.e.preimage_closure]
  exact X.e.isCompact_preimage.mpr H.compact

private lemma local_patch (H : Problem Ω D c) (h : Weak Ω D c f u) (X : Chart Ω p) :
    ∃ w v G s, Patch X D c f u w v G s := by
  obtain ⟨F, hf, he, hu⟩ := h.solves
  obtain ⟨M, hM, hbound⟩ := Weak.bounded H h hf he hu
  obtain ⟨w, hw, hwv, hwg, heq⟩ := hu.in_chart hf H.op H.compact X.smooth X.inverse X.volume_eq
  let U := X.e ⁻¹' Ω
  let b := fun y => F.fst (X.e y) - c * w.fst y
  have hb : ∀ᵐ y ∂volume.restrict U, ‖b y‖ ≤ M := by
    apply ae_restrict_of_ae
    filter_upwards [hwv, X.volume_eq.quasiMeasurePreserving.ae hbound] with y hy hy'
    unfold b
    rw [hy, Real.norm_eq_abs]; exact hy'
  have hm : AEStronglyMeasurable b (volume.restrict U) :=
    ((Lp.aestronglyMeasurable F.fst).comp_quasiMeasurePreserving
      X.volume_eq.quasiMeasurePreserving).restrict.sub
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable w.fst).restrict)
  have hd := H.smooth.comp (X.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn X.maps
  obtain ⟨a, ha, hD⟩ := H.elliptic
  obtain ⟨t, C, ht, ht', hC, hr⟩ := scalar_patch H.dim X.unit X.pos X.smooth X.inverse hd
    (fun x _ => ha.trans_le (hD _))
  obtain ⟨v, G, hv, hg, h1, h2, hz, _, hgh⟩ := hr U w b M (X.e.isOpen_preimage.mpr H.op)
    (compact_chart H.toDomain X) hw hM X.side hm hb heq
  let s := t / 2
  have hs := half_pos ht
  have hst := cap_mono (half_lt_self ht).le X.n
  have hgs : Half (cap X.n s) G := ⟨(continuous_of_modulus hgh).mono hst,
    C * (‖w.snd‖ + M), by positivity, fun x hx y hy => hgh _ (hst hx) _ (hst hy)⟩
  refine ⟨w, v, G, s, hs, (half_lt_self ht).le.trans ht', hw, hv,
    hg.mono (fun _ h hx => h (hst hx)), hwv.symm.trans hv, ?_,
    h1.mono (cap_in_patch _ (half_lt_self ht)), ?_,
    fun hn => hz hn _ (mem_ball_self ht) (inner_zero_right _), hgs, ?_⟩
  · filter_upwards [hwg, hg] with y hy hy' hys
    rw [back, ← hy' (hst hys), hy, undo_chart X.smooth X.inverse]
  · intro y hy
    have hy' : y ∈ patch X.n t := ⟨hy.1.trans (half_lt_self ht), hy.2⟩
    exact hasGradientAt_iff_hasFDerivAt.mpr ((h2 y (subset_closure hy')).hasFDerivWithinAt
      |>.hasFDerivAt (mem_of_superset ((open_patch _ _).mem_nhds hy') subset_closure))
  · intro z hz
    have hsub : patch X.n s ⊆ U := fun y hy =>
      (X.side y (hy.1.trans_le ((half_lt_self ht).le.trans ht'))).mpr hy.2
    refine (heq z (graph_mono hsub hz)).trans (integral_congr_ae ?_)
    filter_upwards [X.volume_eq.quasiMeasurePreserving.ae he, hv, zero_outside hz] with y h1 h2 h3
    by_cases hys : y ∈ patch X.n s
    · rw [h1, indicator_of_mem (show X.e y ∈ Ω from hsub hys), h2]
    simp [(h3 hys).1]

private lemma back_half (X : Chart Ω p) {G : E d → E d} (hG : Half (cap X.n s) G) :
    Half (cap X.n s) (back X G) :=
  (half_smooth ((adjoint_smooth X.smooth X.inverse).of_le (by norm_num :
    (1 : WithTop ℕ∞) ≤ 2)).contDiffOn).apply hG

private lemma representatives (H : Problem Ω D c) (h : Weak Ω D c f u) :
    ∃ v g, Represents Ω v u.fst ∧ Represents Ω g u.snd := by
  obtain ⟨_, _, _, hu⟩ := h.solves
  refine ⟨rep Ω u.fst, rep Ω u.snd,
    represent H.op H.compact ((zero_outside hu.1).mono fun _ h hx => (h hx).1) ?_,
    represent H.op H.compact ((zero_outside hu.1).mono fun _ h hx => (h hx).2) ?_⟩
  · intro p hp
    let X := H.toDomain.chart ⟨p, hp⟩
    obtain ⟨w, v, G, s, hw⟩ := local_patch H h X
    refine ⟨_, v ∘ X.e.symm, X.cap_mem hw.le hw.pos,
      hw.smooth.continuousOn.comp X.e.symm.continuous.continuousOn (fun _ h => h), ?_⟩
    have hm : MeasurePreserving X.e.symm volume volume := X.volume_eq.symm X.e.toMeasurableEquiv
    filter_upwards [hm.quasiMeasurePreserving.ae hw.val_e] with x hx _
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hx
  · intro p hp
    let X := H.toDomain.chart ⟨p, hp⟩
    obtain ⟨w, v, G, s, hw⟩ := local_patch H h X
    refine ⟨_, back X G ∘ X.e.symm, X.cap_mem hw.le hw.pos,
      (back_half X hw.modulus).1.comp X.e.symm.continuous.continuousOn (fun _ h => h), ?_⟩
    have hm : MeasurePreserving X.e.symm volume volume := X.volume_eq.symm X.e.toMeasurableEquiv
    filter_upwards [hm.quasiMeasurePreserving.ae hw.grad_e] with x hx hx'
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hx hx'

variable {X : Chart Ω p} {w : Jet d} {z : E d → ℝ} {G : E d → E d}

omit [NormedSpace ℝ V] in
private lemma identify {h k l : E d → V} (hs : s ≤ X.r)
    (hh : Represents Ω h l) (hk : ContinuousOn k (cap X.n s))
    (he : ∀ᵐ y, y ∈ cap X.n s → l (X.e y) = k y) {t : ℝ} (ht : t < s) :
    EqOn (h ∘ X.e) k (cap X.n t) := by
  have hc := hh.1.comp X.e.continuous.continuousOn (X.maps.mono_left (cap_mono hs X.n))
  have hopen := open_patch X.n s
  have hsub := patch_cap X.n s
  have heq : EqOn (h ∘ X.e) k (patch X.n s) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hopen (hc.mono hsub) (hk.mono hsub)
    apply (ae_restrict_iff' hopen.measurableSet).mpr
    filter_upwards [he, X.volume_eq.quasiMeasurePreserving.ae hh.2] with y hy he' hp
    have hy' := (X.side _ (hp.1.trans_le hs)).mpr hp.2
    rw [Function.comp_apply, ← hy (hsub hp), he', indicator_of_mem hy']
  have hcl := closure_minimal hsub (cap_compact _ _).isClosed
  exact (heq.of_subset_closure (hc.mono hcl) (hk.mono hcl) subset_closure Subset.rfl).mono
    (cap_in_patch _ ht)

private lemma Patch.strong (H : Problem Ω D c) (P : Patch X D c f u w z G s)
    (hf : Nice Ω f) (hp : p ∈ closure Ω) :
    ∃ t ∈ Ioo 0 s, ContDiffOn ℝ 2 z (cap X.n t) := by
  obtain ⟨a, ha, hD⟩ := H.elliptic
  obtain ⟨q, hq, hqf⟩ := hf p hp X
  let r := min q s
  have hr : 0 < r := lt_min hq.1 P.pos
  have hrs : r ≤ s := min_le_right _ _
  have hrX := hrs.trans P.le
  have hsub := cap_mono hrs X.n
  have hd := H.smooth.comp (X.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
    (X.maps.mono_left (cap_mono hrX X.n))
  obtain ⟨hB, L, α, _, hL, hα, _, hS, hell, _⟩ := matrix_bounds X.smooth X.inverse hd
    (fun x _ => ha.trans_le (hD _))
  let b := fun y => f (X.e y) - c * z y
  have hcz : ContDiffOn ℝ 1 (fun y => c * z y) (cap X.n r) :=
    contDiffOn_const.mul (P.smooth.mono hsub)
  have hb : Half (cap X.n r) b := (hqf.mono (cap_mono (min_le_left _ _) _)).sub
    (half_smooth hcz)
  obtain ⟨M, hM, hbm⟩ := hb.2
  obtain ⟨N, hN, hgm⟩ := (P.modulus.mono hsub).2
  have he (t : ℝ) (ht : t ≤ s) (y : Jet d) (hy : y ∈ zeroTrace (patch X.n t)) :
      (∫ x, ⟪matrix X.e D x (w.snd x), y.snd x⟫) = ∫ x, b x * y.fst x :=
    P.eqn _ (graph_mono (fun _ (h : _ ∈ patch X.n t) => ⟨h.1.trans_le ht, h.2⟩) hy)
  obtain ⟨t, ht, htang⟩ := tangent_c1 H.dim X.unit hr hL hα hM hN hB hS hell hb.1 hbm hgm
    P.trace (compact_chart H.toDomain X) (fun y hy => X.side y (hy.trans_le hrX))
    (P.grad.mono fun _ h hx => h (hsub hx)) (he r hrs)
  have hl := ht.2.le.trans hrs
  have hcl := (closure_minimal (patch_cap X.n t) (cap_compact _ _).isClosed).trans
    (cap_mono ht.2.le X.n)
  have hsub' : patch X.n t ⊆ patch X.n s := fun _ h => ⟨h.1.trans_le hl, h.2⟩
  refine ⟨t / 2, ⟨half_pos ht.1, (half_lt_self ht.1).trans_le hl⟩, ?_⟩
  apply ContDiffOn.mono _ (cap_in_patch _ (half_lt_self ht.1))
  refine upgrade ht.1 X.unit (P.smooth.continuousOn.mono (hcl.trans hsub))
    (fun y hy => P.first y (hsub' hy)) (P.modulus.1.mono (hcl.trans hsub))
    (hB.mono hcl) (hb.1.mono hcl) ?_ htang ?_
  · intro y hy v hv
    exact lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hv))) (hell _ (hcl hy) _)
  intro φ hφ
  obtain ⟨y, hy, hv, hg⟩ := test_mem hφ
  refine Eq.trans (integral_congr_ae ?_) ((he _ hl _ hy).trans (integral_congr_ae ?_))
  · filter_upwards [P.grad, hg] with x hx heq
    rw [heq, real_inner_comm, inner_gradient_left]
    by_cases hx' : x ∈ patch X.n t
    · rw [hx (patch_cap _ _ (hsub' hx'))]
    simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hx' (hφ.2.2 h))]
  · filter_upwards [hv] with x hx; rw [hx]

private lemma regularity (H : Problem Ω D c) (h : Weak Ω D c f u)
    (hv : Represents Ω v u.fst) (hg : Represents Ω g u.snd) :
    Nice Ω v ∧ Nice Ω g ∧ (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ Ω, HasGradientAt v (g x) x) ∧ (Nice Ω f → ContDiffOn ℝ 2 v (closure Ω)) := by
  have val {p : E d} {X : Chart Ω p} {w z G s} (P : Patch X D c f u w z G s) {t : ℝ}
      (ht : t < s) : EqOn (v ∘ X.e) z (cap X.n t) :=
    identify P.le hv P.smooth.continuousOn (P.val_e.mono fun _ h _ => h) ht
  have grad {p : E d} {X : Chart Ω p} {w z G s} (P : Patch X D c f u w z G s) {t : ℝ}
      (ht : t < s) : EqOn (g ∘ X.e) (back X G) (cap X.n t) :=
    identify P.le hg (back_half X P.modulus).1 P.grad_e ht
  have localize {p : E d} {X : Chart Ω p} {w z G s} (P : Patch X D c f u w z G s) {t : ℝ}
      (ht : t ∈ Ioo 0 s) : v =ᶠ[𝓝[closure Ω] p] z ∘ X.e.symm := by
    filter_upwards [X.cap_mem (ht.2.le.trans P.le) ht.1] with x hx
    simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using
      val P ht.2 (show X.e.symm x ∈ cap X.n t from hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _ X
    obtain ⟨w, z, G, s, P⟩ := local_patch H h X
    exact ⟨s / 2, ⟨half_pos P.pos, (half_lt_self P.pos).le.trans P.le⟩,
      ((half_smooth P.smooth).mono (cap_mono (half_lt_self P.pos).le _)).congr
        (val P (half_lt_self P.pos))⟩
  · intro p _ X
    obtain ⟨w, z, G, s, P⟩ := local_patch H h X
    exact ⟨s / 2, ⟨half_pos P.pos, (half_lt_self P.pos).le.trans P.le⟩,
      ((back_half X P.modulus).mono (cap_mono (half_lt_self P.pos).le _)).congr
        (grad P (half_lt_self P.pos))⟩
  · intro p hp
    let X := H.toDomain.chart ⟨p, frontier_subset_closure hp⟩
    obtain ⟨w, z, G, s, P⟩ := local_patch H h X
    have hn : X.n ≠ 0 := by
      intro hn
      have hx := (X.side 0 (by simpa using X.pos)).mpr (Or.inl hn)
      rw [X.center] at hx
      exact hp.2 (H.op.interior_eq.symm ▸ hx)
    have h0 : (0 : E d) ∈ cap X.n (s / 2) := by simp [cap, (half_pos P.pos).le]
    simpa only [Function.comp_apply, X.center, P.zero hn] using val P (half_lt_self P.pos) h0
  · intro p hp
    let X := H.toDomain.chart ⟨p, subset_closure hp⟩
    obtain ⟨w, z, G, s, P⟩ := local_patch H h X
    have hn := (X.side 0 (by simpa using X.pos)).mp (by rw [X.center]; exact hp)
    have hd := P.first 0 ⟨by simpa using P.pos, hn⟩
    have h0 : (0 : E d) ∈ cap X.n (s / 2) := by simp [cap, (half_pos P.pos).le]
    have hg0 := grad P (half_lt_self P.pos) h0
    have h0' : X.e.symm p = 0 := (congrArg X.e.symm X.center.symm).trans (X.e.symm_apply_apply _)
    have hz : HasGradientAt z (G 0) (X.e.symm p) := h0'.symm ▸ hd
    have hd' := hz.hasFDerivAt.comp p (X.inverse.differentiable (by norm_num) p).hasFDerivAt
    have he : (InnerProductSpace.toDual ℝ (E d) (G 0)).comp (fderiv ℝ X.e.symm p) =
        InnerProductSpace.toDual ℝ (E d) (g p) := by
      simp only [Function.comp_apply, back, X.center] at hg0
      ext a
      rw [hg0, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [he] at hd'
    have heq := localize P (show s / 2 ∈ Ioo 0 s from ⟨half_pos P.pos, half_lt_self P.pos⟩)
    rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (H.op.mem_nhds hp) subset_closure)] at heq
    exact hasGradientAt_iff_hasFDerivAt.mpr (hd'.congr_of_eventuallyEq heq)
  · intro hf p hp
    let X := H.toDomain.chart ⟨p, hp⟩
    obtain ⟨w, z, G, s, P⟩ := local_patch H h X
    obtain ⟨t, ht, h2⟩ := P.strong H hf hp
    have hA := X.cap_mem (ht.2.le.trans P.le) ht.1
    have hc := h2.comp (X.inverse.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
      (show MapsTo X.e.symm (X.e.symm ⁻¹' cap X.n t) (cap X.n t) from fun _ h => h)
    exact ((hc p (mem_of_mem_nhdsWithin hp hA)).mono_of_mem_nhdsWithin hA)
      |>.congr_of_eventuallyEq_of_mem (localize P ht) hp

/-- A continuous field on the closure, extended by zero outside the closure. -/
@[expose] public def field (h : C(↥(closure Ω), V)) (x : E d) : V := by
  classical
  exact if hx : x ∈ closure Ω then h ⟨x, hx⟩ else 0

omit [NormedSpace ℝ V] in
/-- On the closure the extension agrees with the original field. -/
public lemma field_of_mem (h : C(↥(closure Ω), V)) {x : E d} (hx : x ∈ closure Ω) :
    field h x = h ⟨x, hx⟩ := by simp [field, hx]

omit [NormedSpace ℝ V] in
/-- The zero extension of a continuous field is continuous on the closure. -/
public lemma field_cont (h : C(↥(closure Ω), V)) : ContinuousOn (field h) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.continuous.congr fun x => (field_of_mem h x.property).symm

section Operators

variable [CompactSpace (closure Ω)]

private abbrev Sq (d : ℕ) (V : Type) [NormedAddCommGroup V] := Lp V 2 (volume : Measure (E d))

private lemma embed (H : Domain Ω) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ J : C(↥(closure Ω), V) →L[ℝ] Sq d V, Function.Injective J ∧
      ∀ h, ⇑(J h) =ᵐ[volume] Ω.indicator (field h) := by
  have hfin : volume Ω < ⊤ := (measure_mono subset_closure).trans_lt H.compact.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm (h : C(↥(closure Ω), V)) : MemLp (Ω.indicator (field h)) 2 volume := by
    apply (memLp_indicator_iff_restrict H.op.measurableSet.nullMeasurableSet).mpr
    apply MemLp.of_bound (((field_cont h).mono subset_closure).aestronglyMeasurable
      H.op.measurableSet) ‖h‖
    filter_upwards [ae_restrict_mem H.op.measurableSet] with x hx
    rw [field_of_mem h (subset_closure hx)]
    exact h.norm_coe_le_norm _
  let j := fun h => (hm h).toLp _
  have he (h) : ⇑(j h) =ᵐ[volume] Ω.indicator (field h) := (hm h).coeFn_toLp
  let L : C(↥(closure Ω), V) →ₗ[ℝ] Sq d V :=
    { toFun := j
      map_add' := by
        intro h k
        apply Lp.ext
        refine (he _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (j h) (j k)).symm)
        filter_upwards [he h, he k] with x hx hy
        by_cases hx' : x ∈ Ω
        · simp [hx, hy, hx', field_of_mem _ (subset_closure hx')]
        simp [hx, hy, hx']
      map_smul' := by
        intro c h
        apply Lp.ext
        refine (he _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (j h)).symm)
        filter_upwards [he h] with x hx
        by_cases hx' : x ∈ Ω
        · simp [hx, hx', field_of_mem _ (subset_closure hx')]
        simp [hx, hx'] }
  let w := indicatorConstLp 2 H.op.measurableSet hfin.ne (1 : ℝ)
  have hw : ⇑w =ᵐ[volume] Ω.indicator (fun _ => 1) := indicatorConstLp_coeFn
  have hb (h) : ‖L h‖ ≤ ‖w‖ * ‖h‖ := by
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    change ∀ᵐ x, ‖j h x‖ ≤ ‖h‖ * ‖w x‖
    filter_upwards [he h, hw] with x hx hx'
    by_cases hΩ : x ∈ Ω
    · rw [hx, hx', indicator_of_mem hΩ, indicator_of_mem hΩ, norm_one, mul_one,
        field_of_mem _ (subset_closure hΩ)]
      exact h.norm_coe_le_norm _
    simp [hx, hx', hΩ]
  refine ⟨L.mkContinuous ‖w‖ hb, ?_, he⟩
  intro h k hk
  change j h = j k at hk
  have heq : EqOn (field h) (field k) Ω := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ H.op ((field_cont h).mono subset_closure)
      ((field_cont k).mono subset_closure)
    apply (ae_restrict_iff' H.op.measurableSet).mpr
    have hh := he h
    rw [hk] at hh
    filter_upwards [hh, he k] with x hx hx' hΩ
    simpa only [indicator_of_mem hΩ] using hx.symm.trans hx'
  ext x
  have ht := heq.of_subset_closure (field_cont h) (field_cont k) subset_closure Subset.rfl
    x.property
  simpa only [field_of_mem _ x.property, Subtype.coe_eta] using ht

private lemma lift_rep (H : Domain Ω) [CompleteSpace V]
    (T : C(↥(closure Ω), ℝ) →L[ℝ] Sq d V) (he : ∀ f, ∃ v, Represents Ω v (T f)) :
    ∃ R : C(↥(closure Ω), ℝ) →L[ℝ] C(↥(closure Ω), V), ∀ f, Represents Ω (field (R f)) (T f) := by
  obtain ⟨J, hi, hj⟩ := embed H V
  have h (f) : ∃ v, J v = T f := by
    obtain ⟨v, hc, hv⟩ := he f
    let g : C(↥(closure Ω), V) := ⟨_, hc.domRestrict⟩
    refine ⟨g, Lp.ext ((hj g).trans (EventuallyEq.trans ?_ hv.symm))⟩
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx, field_of_mem _ (subset_closure hx)]; rfl
    simp [hx]
  choose R hr using h
  let L : C(↥(closure Ω), ℝ) →ₗ[ℝ] C(↥(closure Ω), V) :=
    { toFun := R
      map_add' := fun x y => hi (by rw [hr, map_add, map_add, hr, hr])
      map_smul' := fun c x => hi (by simp only [hr, map_smul, RingHom.id_apply]) }
  have hc : Continuous L := by
    apply L.continuous_of_isClosed_graph
    have hg : (L.graph : Set (C(↥(closure Ω), ℝ) × C(↥(closure Ω), V))) =
        {z | J z.2 = T z.1} := by
      ext z
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq, ← hr, hi.eq_iff]; rfl
    rw [hg]
    exact isClosed_eq (J.continuous.comp continuous_snd) (T.continuous.comp continuous_fst)
  exact ⟨⟨L, hc⟩, fun f => ⟨field_cont _, by rw [← hr]; exact hj (R f)⟩⟩

private lemma maps (H : Problem Ω D c) :
    ∃ (T : C(↥(closure Ω), ℝ) →L[ℝ] C(↥(closure Ω), ℝ))
      (G : C(↥(closure Ω), ℝ) →L[ℝ] C(↥(closure Ω), E d)),
      ∀ f, ∃ u, Weak Ω D c (field f) u ∧ Represents Ω (field (T f)) u.fst ∧
        Represents Ω (field (G f)) u.snd := by
  obtain ⟨a, ha, hD⟩ := H.elliptic
  have hell : ∀ᵐ x, ∀ y, a * ‖y‖ ^ 2 ≤ ⟪coeff D x y, y⟫ := by
    filter_upwards with x y
    simp only [coeff, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (hD x) (sq_nonneg _)
  obtain ⟨S, hS⟩ := solution_map Ω H.bounded ha hell H.mass
  obtain ⟨J, _, hj⟩ := embed H.toDomain ℝ
  let I : C(↥(closure Ω), ℝ) →L[ℝ] Jet d :=
    { toFun := fun f => WithLp.toLp 2 (J f, 0)
      map_add' := by
        intro f g
        rw [map_add]
        change WithLp.toLp 2 (J f + J g, (0 : Sq d (E d))) = WithLp.toLp 2 (J f + J g, 0 + 0)
        rw [add_zero]
      map_smul' := by
        intro c f
        rw [map_smul]
        change WithLp.toLp 2 (c • J f, (0 : Sq d (E d))) =
          WithLp.toLp 2 (c • J f, c • (0 : Sq d (E d)))
        rw [smul_zero]
      cont := (WithLp.prod_continuous_toLp _ _ _).comp (J.continuous.prodMk continuous_const) }
  let T := S.comp I
  have h (f) : Weak Ω D c (field f) (T f) :=
    ⟨field_cont _, I f, rfl, hj f, hS (I f)⟩
  obtain ⟨R, hR⟩ := lift_rep H.toDomain ((WithLp.fstL 2 ℝ _ _).comp T) fun f => by
    obtain ⟨v, _, hv, _⟩ := representatives H (h f)
    exact ⟨v, hv⟩
  obtain ⟨G, hG⟩ := lift_rep H.toDomain ((WithLp.sndL 2 ℝ _ _).comp T) fun f => by
    obtain ⟨_, g, _, hg⟩ := representatives H (h f)
    exact ⟨g, hg⟩
  exact ⟨R, G, fun f => ⟨T f, h f, hR f, hG f⟩⟩

end Operators

open WantedExt.Biology.SmallTumourEquilibriumWanted renaming fluxDivergence → divergence

/-- The gradient of a twice continuously differentiable scalar on an open set is `C¹` there. -/
public lemma gradient_c1 (ho : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) :
    ContDiffOn ℝ 1 (gradient v) Ω :=
  (InnerProductSpace.toDual ℝ (E d)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hv.fderiv_of_isOpen ho (by norm_num))

/-- The divergence of a continuously differentiable field is continuous on an open set. -/
public lemma divergence_continuous (ho : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω) :
    ContinuousOn (divergence g) Ω := by
  apply continuousOn_finsetSum
  intro i _
  have hd := (hg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
    (continuousOn_const (c := EuclideanSpace.single i (1 : ℝ)))
  exact (EuclideanSpace.proj i).continuous.comp_continuousOn hd

private lemma integral_test {φ : E d → ℝ} (hφ : IsTestFunctionOn Ω φ) (hf : ContinuousOn f Ω) :
    Integrable (fun x => f x * φ x) := by
  have h := ((hf.mono hφ.2.2).mul hφ.1.continuous.continuousOn).integrableOn_compact
    (μ := volume) hφ.2.1
  exact h.integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

private lemma scalar_pair {φ : E d → ℝ} (hφ : IsTestFunctionOn Ω φ)
    {w : Sq d ℝ} {k : Sq d ℝ} (hw : ⇑w =ᵐ[volume] Ω.indicator f) (hk : ⇑k =ᵐ[volume] φ) :
    ⟪w, k⟫ = ∫ x, f x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw, hk] with x hx hy
  rw [Real.inner_apply, hx, hy]
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h]
  simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun ht => h (hφ.2.2 ht))]

private lemma equation (H : Problem Ω D c) (h : Weak Ω D c f u)
    (hv : Represents Ω v u.fst) (hg : Represents Ω g u.snd)
    (hd : ∀ x ∈ Ω, HasGradientAt v (g x) x) (h2 : ContDiffOn ℝ 2 v (closure Ω)) :
    ∀ x ∈ Ω, c * v x - divergence (fun y => D y • gradient v y) x = f x := by
  let P := fun y => D y • gradient v y
  let Q := fun x => c * v x - divergence P x - f x
  have hp : ContDiffOn ℝ 1 P Ω :=
    ((H.smooth.mono subset_closure).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).smul
      (gradient_c1 H.op (h2.mono subset_closure))
  have hv' := hv.1.mono (subset_closure (s := Ω))
  have hf' := h.data.mono (subset_closure (s := Ω))
  have hdiv := divergence_continuous H.op hp
  have hc : ContinuousOn Q Ω := ((continuousOn_const.mul hv').sub hdiv).sub hf'
  suffices ha : ∀ᵐ x, x ∈ Ω → Q x = 0 by
    have e : EqOn Q (fun _ => 0) Ω := Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' H.op.measurableSet).mpr ha) H.op hc continuousOn_const
    exact fun _ hx => sub_eq_zero.mp (e hx)
  apply H.op.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hc.locallyIntegrableOn H.op.measurableSet)
  intro φ hφ hcφ hs
  have ht : IsTestFunctionOn Ω φ := ⟨hφ, hcφ, hs⟩
  obtain ⟨F, hF, heF, hu⟩ := h.solves
  obtain ⟨y, hy, hyv, hyg⟩ := test_mem ht
  have he := hu.2 y hy
  have heq : (∫ x, ⟪coeff D x (u.snd x), y.snd x⟫) = -∫ x, divergence P x * φ x := by
    refine Eq.trans (integral_congr_ae ?_) (divergence_test H.op hp ht)
    filter_upwards [hyg, hg.2] with x hx hx'
    rw [hx, real_inner_comm, inner_gradient_left]
    by_cases hΩ : x ∈ Ω
    · rw [hx', indicator_of_mem hΩ]
      unfold P
      rw [(hd x hΩ).gradient]; rfl
    simp [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h => hΩ (hs h))]
  have hp' : ⟪F, y⟫ = ⟪F.fst, y.fst⟫ + ⟪F.snd, y.snd⟫ := WithLp.prod_inner_apply F y
  rw [hp', hF, inner_zero_left, add_zero, heq,
    scalar_pair ht hv.2 hyv, scalar_pair ht heF hyv] at he
  have him : Integrable (fun x => c * v x * φ x) :=
    integral_test ht (continuousOn_const.mul hv')
  have hid := integral_test ht hdiv
  have hi (x : E d) : φ x • Q x = c * v x * φ x - divergence P x * φ x - f x * φ x := by
    simp only [Q, smul_eq_mul]; ring
  simp_rw [hi]
  have hi' : Integrable (fun x => c * v x * φ x - divergence P x * φ x) := him.sub hid
  rw [integral_sub hi' (integral_test ht hf'), integral_sub him hid]
  simp_rw [mul_assoc c, integral_const_mul]
  linarith

/-- On a bounded open domain of positive dimension with regular `C³` boundary, let `D` be
`C²` and bounded below by a positive constant on the closure, and let `c > 0`. Continuous
scalar loads give a continuous linear value and gradient on the closure. They have local
square-root moduli and the value vanishes on the boundary. For loads with such moduli the
value is `C²` up to the boundary and solves `c v - div (D ∇v) = f` in the interior. -/
public theorem resolver [CompactSpace (closure Ω)] (H : Domain Ω)
    (hD : ContDiffOn ℝ 2 D (closure Ω))
    (ha : 0 < a) (hell : ∀ x ∈ closure Ω, a ≤ D x) (hc : 0 < c) :
    ∃ (T : C(↥(closure Ω), ℝ) →L[ℝ] C(↥(closure Ω), ℝ))
      (G : C(↥(closure Ω), ℝ) →L[ℝ] C(↥(closure Ω), E d)),
      ∀ f, Nice Ω (field (T f)) ∧ Nice Ω (field (G f)) ∧
        (∀ x ∈ frontier Ω, field (T f) x = 0) ∧
        (∀ x ∈ Ω, HasGradientAt (field (T f)) (field (G f) x) x) ∧
        (Nice Ω (field f) → ContDiffOn ℝ 2 (field (T f)) (closure Ω) ∧
          ∀ x ∈ Ω, c * field (T f) x -
            divergence (fun y => D y • gradient (field (T f)) y) x = field f x) := by
  classical
  let A := (closure Ω).piecewise D (fun _ => a)
  have he : EqOn A D (closure Ω) := fun _ hx => by simp [A, hx]
  have hp : Problem Ω A c := by
    refine ⟨H, hc, hD.congr he, ⟨a, ha, fun x => ?_⟩, ?_⟩
    · by_cases hx : x ∈ closure Ω
      · rw [he hx]; exact hell x hx
      simp [A, hx]
    obtain ⟨K, hK⟩ := H.compact.exists_bound_of_continuousOn hD.continuousOn
    have hm : MemLp A ∞ volume := by
      have hmeas : AEStronglyMeasurable A volume := by
        have hi := hD.continuousOn.aestronglyMeasurable (μ := volume)
          isClosed_closure.measurableSet
        exact AEStronglyMeasurable.piecewise isClosed_closure.measurableSet.nullMeasurableSet hi
          aestronglyMeasurable_const
      apply memLp_top_of_bound hmeas (max K ‖a‖)
      filter_upwards with x
      by_cases hx : x ∈ closure Ω
      · rw [he hx]; exact (hK x hx).trans (le_max_left _ _)
      simp [A, hx]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ (E d))).comp_memLp' hm
  obtain ⟨T, G, h⟩ := maps hp
  refine ⟨T, G, fun f => ?_⟩
  obtain ⟨u, hu, hv, hg⟩ := h f
  obtain ⟨ht, hg', hz, hd, h2⟩ := regularity hp hu hv hg
  refine ⟨ht, hg', hz, hd, fun hf => ⟨h2 hf, ?_⟩⟩
  intro x hx
  have eq := equation hp hu hv hg hd (h2 hf) x hx
  have hloc : (fun y => A y • gradient (field (T f)) y) =ᶠ[𝓝 x]
      fun y => D y • gradient (field (T f)) y := by
    filter_upwards [H.op.mem_nhds hx] with y hy
    rw [he (subset_closure hy)]
  unfold divergence at *
  rwa [hloc.fderiv_eq] at eq

end SmallEquilibriumBranch.Classical
