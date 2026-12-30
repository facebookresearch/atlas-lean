/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
public import MathlibExt.Analysis.FriedrichsMollifier
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The spatial energy space

The graph of the weak gradient is the intersection of the kernels of the interior test
functionals. Its projection onto scalar fields is injective and has dense range on an open
set of finite volume. For a bounded domain with a regular `C²` defining function, average
the zero extensions along inward directions and join the local approximations with smooth
cutoffs. This proves density of smooth restrictions without imposing a boundary value.
-/

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

variable {N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin N)
variable {Ω : Set (EuclideanSpace ℝ (Fin N))}
local notation "ν" => volume.restrict Ω
local notation "H" => Lp ℝ 2 ν
local notation "G" => Lp X 2 ν
local notation "P" => WithLp 2 (H × G)

/-- The weak gradient identity is invariant under almost-everywhere changes of both fields. -/
public theorem weak_congr {u v : X → ℝ} {a b : X → X}
    (hu : IsWeakGradientOn Ω u a) (he : u =ᵐ[ν] v) (hd : a =ᵐ[ν] b) :
    IsWeakGradientOn Ω v b := by
  refine ⟨hu.1.congr he, hu.2.1.congr hd, fun ψ hp hs w => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) ((hu.2.2 ψ hp hs w).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [he] with x hx
    rw [hx]
  · filter_upwards [hd] with x hx
    rw [hx]

private lemma integrable_test {a : X → X} (ha : LocallyIntegrableOn a Ω)
    {ψ : X → ℝ} (hp : IsTestFunction ψ) (hs : tsupport ψ ⊆ Ω) :
    Integrable (fun x => ψ x • a x) ν := by
  have hi := ha.integrableOn_compact_subset hs hp.2.isCompact
  have hk := hi.continuousOn_smul hp.1.continuous.continuousOn hp.2.isCompact
  apply Integrable.integrableOn
  apply hk.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- Weak gradients of almost-everywhere equal functions on an open set coincide almost
everywhere on that set. Neither gradient needs to be square-integrable. -/
public theorem weak_unique (ho : IsOpen Ω) {u v : X → ℝ} {a b : X → X}
    (ha : IsWeakGradientOn Ω u a) (hb : IsWeakGradientOn Ω v b) (he : u =ᵐ[ν] v) :
    a =ᵐ[ν] b := by
  have ha' := weak_congr ha he EventuallyEq.rfl
  have hz : ∀ᵐ x ∂ν, (a - b) x = 0 := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha.2.1.sub hb.2.1)
    intro ψ hψ hψc hs
    have hp : IsTestFunction ψ := ⟨hψ, hψc⟩
    have hi := integrable_test ha.2.1 hp hs
    have hj := integrable_test hb.2.1 hp hs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_smul])]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi hj, sub_eq_zero]
    apply ext_inner_left ℝ
    intro w
    rw [← integral_inner hi, ← integral_inner hj]
    simp_rw [real_inner_smul_right, real_inner_comm _ w, mul_comm (ψ _)]
    exact neg_injective ((ha'.2.2 ψ hp hs w).symm.trans (hb.2.2 ψ hp hs w))
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

private def directionTest (U : Set X) {ψ : X → ℝ} (hp : IsTestFunction ψ) (v : X) :
    WithLp 2 (Lp ℝ 2 (volume.restrict U) × Lp X 2 (volume.restrict U)) :=
  WithLp.toLp 2 (((hp.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := v))).memLp_of_hasCompactSupport
      (hp.2.fderiv_apply (𝕜 := ℝ) v) |>.toLp _,
    (hp.1.continuous.smul (continuous_const (y := v)) |>.memLp_of_hasCompactSupport
      hp.2.smul_right).toLp _)

private lemma direction_inner {ψ : X → ℝ} (hp : IsTestFunction ψ) (v : X) (p : P) :
    ⟪p, directionTest Ω hp v⟫ = (∫ x in Ω, p.fst x * fderiv ℝ ψ x v) +
      ∫ x in Ω, ⟪p.snd x, v⟫ * ψ x := by
  have h₁ : MemLp (fun x => fderiv ℝ ψ x v) 2 ν :=
    ((hp.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hp.2.fderiv_apply (𝕜 := ℝ) v)
  have h₂ : MemLp (fun x => ψ x • v) 2 ν :=
    (hp.1.continuous.smul continuous_const).memLp_of_hasCompactSupport hp.2.smul_right
  change ⟪p.fst, h₁.toLp _⟫ + ⟪p.snd, h₂.toLp _⟫ = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [h₁.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply]
  · apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx, real_inner_smul_right, mul_comm]

/-- The Hilbert subspace of scalar and vector fields orthogonal to every interior
weak-gradient test, with the squared-sum norm. -/
@[expose] public def energySpace (U : Set X) :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 (volume.restrict U) × Lp X 2 (volume.restrict U))) where
  carrier := {p | ∀ ψ, IsTestFunction ψ → tsupport ψ ⊆ U → ∀ v : X,
    (∫ x in U, p.fst x * fderiv ℝ ψ x v) + (∫ x in U, ⟪p.snd x, v⟫ * ψ x) = 0}
  zero_mem' := by
    intro ψ hp _ v
    rw [← direction_inner hp, inner_zero_left]
  add_mem' := by
    intro p q h k ψ hp hs v
    rw [← direction_inner hp, inner_add_left, direction_inner, direction_inner,
      h ψ hp hs, k ψ hp hs, add_zero]
  smul_mem' := by
    intro c p h ψ hp hs v
    rw [← direction_inner hp, real_inner_smul_left, direction_inner, h ψ hp hs, mul_zero]

/-- The intersection of the weak-gradient test kernels is complete. -/
public instance energySpace_complete : CompleteSpace (energySpace Ω) := by
  have hc : IsClosed (energySpace Ω : Set P) := by
    change IsClosed {p : P | ∀ ψ, IsTestFunction ψ → tsupport ψ ⊆ Ω → ∀ v : X,
      (∫ x in Ω, p.fst x * fderiv ℝ ψ x v) + (∫ x in Ω, ⟪p.snd x, v⟫ * ψ x) = 0}
    simp only [ofPred_forall]
    refine isClosed_iInter fun ψ => isClosed_iInter fun hp => isClosed_iInter fun _ =>
      isClosed_iInter fun v => ?_
    simp_rw [← direction_inner hp]
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact hc.completeSpace_coe

/-- The value projection on the weak-gradient graph. -/
@[expose] public def value (U : Set X) : energySpace U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (WithLp.fstL 2 ℝ _ _).comp (energySpace U).subtypeL

/-- The gradient projection on the weak-gradient graph. -/
@[expose] public def slope (U : Set X) : energySpace U →L[ℝ] Lp X 2 (volume.restrict U) :=
  (WithLp.sndL 2 ℝ _ _).comp (energySpace U).subtypeL

/-- By `WithLp.prod_norm_sq_eq_of_L2`, the squared graph norm is the sum of the
squared norms of the value and the gradient. -/
public theorem norm_sq (u : energySpace Ω) :
    ‖u‖ ^ 2 = ‖value Ω u‖ ^ 2 + ‖slope Ω u‖ ^ 2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 u.val

/-- In finite volume the graph condition is equivalent to the weak gradient identity for
any pair of square-integrable representatives. -/
public theorem mem_energy_iff [IsFiniteMeasure ν] (p : P) :
    p ∈ energySpace Ω ↔ IsWeakGradientOn Ω p.fst p.snd := by
  have hi : IntegrableOn p.fst Ω := (Lp.memLp _).integrable (by norm_num)
  have hj : IntegrableOn p.snd Ω := (Lp.memLp _).integrable (by norm_num)
  constructor
  · intro h
    exact ⟨hi.locallyIntegrableOn, hj.locallyIntegrableOn, fun ψ hp hs v =>
      eq_neg_of_add_eq_zero_left (h ψ hp hs v)⟩
  · intro h ψ hp hs v
    rw [h.2.2 ψ hp hs, neg_add_cancel]

/-- On a finite-volume open set the value determines a graph element uniquely. -/
public theorem value_injective [IsFiniteMeasure ν] (ho : IsOpen Ω) :
    Function.Injective (value Ω) := by
  intro u v huv
  have he : u.val.fst = v.val.fst := huv
  have hg : u.val.snd = v.val.snd := Lp.ext (weak_unique ho
    ((mem_energy_iff _).mp u.property) ((mem_energy_iff _).mp v.property) (by rw [he]))
  apply Subtype.ext
  exact congrArg (WithLp.toLp 2) (Prod.ext he hg)

/-- On a finite-volume set, a square-integrable function with a square-integrable weak
gradient gives a graph element with the prescribed representatives almost everywhere. -/
public theorem exists_energy [IsFiniteMeasure ν] {u : X → ℝ} {a : X → X}
    (hu : MemLp u 2 ν) (ha : MemLp a 2 ν) (h : IsWeakGradientOn Ω u a) :
    ∃ w : energySpace Ω, (value Ω w : X → ℝ) =ᵐ[ν] u ∧ (slope Ω w : X → X) =ᵐ[ν] a := by
  let p : P := WithLp.toLp 2 (hu.toLp u, ha.toLp a)
  have hp : p ∈ energySpace Ω :=
    (mem_energy_iff p).mpr (weak_congr h hu.coeFn_toLp.symm ha.coeFn_toLp.symm)
  exact ⟨⟨p, hp⟩, hu.coeFn_toLp, ha.coeFn_toLp⟩

/-- Global smooth compactly supported tests and their gradients restrict to elements of the
full energy graph on a finite-volume set. -/
public theorem test_energy_exists [IsFiniteMeasure ν] {ψ : X → ℝ} (hp : IsTestFunction ψ) :
    ∃ w : energySpace Ω, (value Ω w : X → ℝ) =ᵐ[ν] ψ ∧
      (slope Ω w : X → X) =ᵐ[ν] gradient ψ := by
  have hc : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hp.1.continuous_fderiv (by simp))
  have hs : HasCompactSupport (gradient ψ) :=
    (hp.2.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ X).symm) (map_zero _)
  refine exists_energy (hp.1.continuous.memLp_of_hasCompactSupport hp.2)
    (hc.memLp_of_hasCompactSupport hs) (isWeakGradientOn_of_hasFDerivAt ?_ hc Ω)
  exact fun x => (hp.1.differentiable (by simp) x).hasGradientAt.hasFDerivAt

/-- The value projection has dense range in spatial `L²` on a finite-volume open set. -/
public theorem value_dense [IsFiniteMeasure ν] (ho : IsOpen Ω) : DenseRange (value Ω) := by
  have ht : (value Ω).range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro u hu
    change u = 0
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 ν).symm
    apply (ae_restrict_iff' ho.measurableSet).mpr
    have hloc : IntegrableOn u Ω := (Lp.memLp u).integrable (by norm_num)
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc.locallyIntegrableOn
    intro ψ hψ hψc hψs
    obtain ⟨w, hw, _⟩ := test_energy_exists (Ω := Ω) ⟨hψ, hψc⟩
    have he := (Submodule.mem_orthogonal (value Ω).range u).mp hu _ ⟨w, rfl⟩
    rw [L2.inner_def] at he
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hψs ht)), zero_smul])]
    refine (integral_congr_ae ?_).trans he
    filter_upwards [hw] with x hx
    change ψ x • u x = ⟪value Ω w x, u x⟫
    rw [hx, Real.inner_apply, smul_eq_mul]
  intro x
  change x ∈ closure ((value Ω).range : Set H)
  rw [← Submodule.topologicalClosure_coe, ht]
  exact Submodule.mem_top

/-! ## Kernels pointing into the domain -/

private lemma inward_directions {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ) {x : X}
    (hx : x ∈ closure Ω) :
    ∃ U ∈ 𝓝 x, ∃ v : X, ∃ V ∈ 𝓝 v, ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ Ω ∩ U, ∀ w ∈ V, ∀ t ∈ Ioc 0 d, y - t • w ∈ Ω := by
  have hc := hΩ.2.2.1
  have hset : ∀ y, y ∈ Ω ↔ ρ y < 0 := fun y => by rw [hΩ.2.2.2.1]; rfl
  have hc' : Continuous (fun p : X × X × ℝ => p.1 - p.2.2 • p.2.1) := by fun_prop
  by_cases hi : ρ x < 0
  · have ho : IsOpen Ω := by rw [hΩ.2.2.2.1]; exact isOpen_lt hc.continuous continuous_const
    have h := hc'.continuousAt (x := (x, 0, 0))
    obtain ⟨U, hu, B, hb, hsub⟩ := mem_nhds_prod_iff.mp
      (h.preimage_mem_nhds (ho.mem_nhds (by simpa using (hset x).mpr hi)))
    obtain ⟨V, hv, I, hi', hiB⟩ := mem_nhds_prod_iff.mp hb
    obtain ⟨d, hd, hdI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi'
    refine ⟨U, hu, 0, V, hv, d, hd, fun y hy w hw t ht => ?_⟩
    have hti : t ∈ I := by
      apply hdI
      simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_pos ht.1] using ht.2
    exact hsub (show (y, w, t) ∈ U ×ˢ B from ⟨hy.2, hiB ⟨hw, hti⟩⟩)
  have hx0 : ρ x = 0 := by
    have hm : closure Ω ⊆ {y | ρ y ≤ 0} := closure_minimal
      (fun y hy => ((hset y).mp hy).le) (isClosed_le hc.continuous continuous_const)
    exact le_antisymm (hm hx) (le_of_not_gt hi)
  have hv : ∃ v, 0 < fderiv ℝ ρ x v := by
    by_contra! hn
    apply hΩ.2.2.2.2 x hx0
    ext v
    have h := hn (-v)
    rw [map_neg] at h
    exact le_antisymm (hn v) (neg_nonpos.mp h)
  obtain ⟨v, hv⟩ := hv
  have hd : Continuous (fun p : X × X × ℝ => fderiv ℝ ρ (p.1 - p.2.2 • p.2.1) p.2.1) :=
    ((hc.continuous_fderiv (by norm_num)).comp hc').clm_apply continuous_snd.fst
  have hn := (isOpen_lt continuous_const hd).mem_nhds (x := (x, v, 0))
    (show 0 < fderiv ℝ ρ (x - (0 : ℝ) • v) v from by simpa)
  obtain ⟨U, hu, B, hb, hsub⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨V, hv', I, hi', hiB⟩ := mem_nhds_prod_iff.mp hb
  obtain ⟨d, hd', hdI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi'
  refine ⟨U, hu, v, V, hv', d, hd', fun y hy w hw t ht => (hset _).mpr ?_⟩
  let f (s : ℝ) := ρ (y - s • w)
  let g (s : ℝ) := -fderiv ℝ ρ (y - s • w) w
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    have he := ((hc.differentiable (by norm_num) (y - s • w)).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const w).const_sub y))
    simp only [one_smul, map_neg] at he
    exact he
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn (fun s _ => hf s)
  have hsi : s ∈ I := by
    apply hdI
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_pos hs.1] using hs.2.le.trans ht.2
  have hpos : 0 < fderiv ℝ ρ (y - s • w) w :=
    hsub (show (y, w, s) ∈ U ×ˢ B from ⟨hy.2, hiB ⟨hw, hsi⟩⟩)
  have heq := (eq_div_iff (sub_pos.mpr ht.1).ne').mp hs'
  have hneg : g s * (t - 0) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) (sub_pos.mpr ht.1)
  have hy' : f 0 < 0 := by simpa [f] using (hset _).mp hy.1
  change f t < 0
  linarith

/-- For a bounded domain with a regular `C²` defining function, each point of the closure
has a neighborhood with a smooth nonnegative compactly supported kernel of mass one.
Subtracting any direction in its closed support, scaled by any sufficiently small positive
factor, takes points of the domain in this neighborhood into the domain. -/
public theorem inward_kernel {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ) {x : X}
    (hx : x ∈ closure Ω) :
    ∃ U ∈ 𝓝 x, ∃ K : X → ℝ, IsTestFunction K ∧ (∀ w, 0 ≤ K w) ∧ (∫ w, K w) = 1 ∧
      ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Ω ∩ U, ∀ w ∈ tsupport K, ∀ t ∈ Ioc 0 d, y - t • w ∈ Ω := by
  obtain ⟨U, hu, v, V, hv, d, hd, h⟩ := inward_directions hΩ hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let B : ContDiffBump v := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨U, hu, B.normed volume, ⟨B.contDiff_normed, B.hasCompactSupport_normed⟩,
    B.nonneg_normed, B.integral_normed, d, hd, fun y hy w hw => h y hy w (hsub ?_)⟩
  rwa [B.tsupport_normed_eq] at hw

/-- The spatial kernel rescaling
`MathlibExt.Analysis.FriedrichsMollifierWanted.mollifierRescaled`. -/
public abbrev scaled (K : X → ℝ) (t : ℝ) : X → ℝ :=
  MathlibExt.Analysis.FriedrichsMollifierWanted.mollifierRescaled K t

/-- A positive rescaling preserves smooth compact support, nonnegativity and unit mass.
Each point of the new closed support is a rescaled point of the original closed support. -/
public theorem scaled_test {K : X → ℝ} (hk : IsTestFunction K) (hn : ∀ w, 0 ≤ K w)
    (hm : (∫ w, K w) = 1) {t : ℝ} (ht : 0 < t) :
    IsTestFunction (scaled K t) ∧ (∀ w, 0 ≤ scaled K t w) ∧ (∫ w, scaled K t w) = 1 ∧
      ∀ w ∈ tsupport (scaled K t), ∃ v ∈ tsupport K, w = t • v := by
  let e := Homeomorph.smulOfNeZero (α := X) (t⁻¹) (inv_ne_zero ht.ne')
  have h : tsupport (scaled K t) ⊆ tsupport (K ∘ e) :=
    tsupport_smul_subset_right (fun _ => (t ^ N)⁻¹) (K ∘ e)
  have hcs := hk.2.comp_homeomorph e
  refine ⟨⟨contDiff_const.mul (hk.1.comp (contDiff_const_smul (𝕜 := ℝ) t⁻¹)),
    hcs.isCompact.of_isClosed_subset (isClosed_tsupport _) h⟩,
    fun w => mul_nonneg (by positivity) (hn _), ?_, ?_⟩
  · unfold scaled MathlibExt.Analysis.FriedrichsMollifierWanted.mollifierRescaled
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume K ht.le,
      finrank_euclideanSpace_fin, smul_eq_mul, hm, mul_one, inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
  · intro w hw
    have hs := h hw
    rw [tsupport_comp_eq_preimage] at hs
    exact ⟨t⁻¹ • w, hs, (smul_inv_smul₀ ht.ne' w).symm⟩

private lemma translated_test {K : X → ℝ} (hk : IsTestFunction K) (x : X)
    (hs : ∀ w ∈ tsupport K, x - w ∈ Ω) :
    IsTestFunction (fun y => K (x - y)) ∧ tsupport (fun y => K (x - y)) ⊆ Ω ∧
      ∀ y v, fderiv ℝ (fun z => K (x - z)) y v = -fderiv ℝ K (x - y) v := by
  refine ⟨⟨hk.1.comp (contDiff_const.sub contDiff_id),
    hk.2.comp_homeomorph (Homeomorph.subLeft x)⟩, ?_, ?_⟩
  · change tsupport (K ∘ Homeomorph.subLeft x) ⊆ Ω
    rw [tsupport_comp_eq_preimage]
    intro y hy
    simpa using hs (x - y) hy
  · intro y v
    have hd := (hk.1.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    change fderiv ℝ (K ∘ (fun z => x - z)) y v = _
    rw [hd.fderiv]
    simp

open scoped Convolution

/-- Let `u` be integrable on an open set with weak gradient `a`. Where the translated
smooth compactly supported kernel is an interior test, the directional derivative of the
convolution with the zero extension is the corresponding component of the convolution with `a`. -/
public theorem inward_derivative (ho : IsOpen Ω) {u : X → ℝ} {a : X → X}
    (hu : Integrable u ν) (hw : IsWeakGradientOn Ω u a) {K : X → ℝ} (hk : IsTestFunction K)
    (x : X) (hs : ∀ w ∈ tsupport K, x - w ∈ Ω) (v : X) :
    fderiv ℝ (fun z => ∫ y in Ω, u y * K (z - y)) x v =
      ∫ y in Ω, ⟪a y, v⟫ * K (x - y) := by
  obtain ⟨hp, hs', hd⟩ := translated_test hk x hs
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hi : Integrable (Ω.indicator u) := (integrable_indicator_iff ho.measurableSet).mpr hu
  have eqn (f : X → ℝ) (z : X) :
      (Ω.indicator u ⋆[L, volume] f) z = ∫ y in Ω, u y * f (z - y) := by
    rw [← integral_indicator ho.measurableSet, convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ω <;> simp [L, hy]
  have he : (fun z => ∫ y in Ω, u y * K (z - y)) = Ω.indicator u ⋆[L, volume] K :=
    (funext (eqn K)).symm
  have hder := hk.2.hasFDerivAt_convolution_right L hi.locallyIntegrable
    (hk.1.of_le (by simp)) x
  rw [he, hder.fderiv, convolution_precompR_apply L hi.locallyIntegrable
    (hk.2.fderiv (𝕜 := ℝ)) (hk.1.continuous_fderiv (by simp)), eqn]
  have h := hw.2.2 _ hp hs' v
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_injective h

/-! ## Square-integrable spatial averages -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

private lemma weighted_sq {K : X → ℝ} (hk : Integrable K) (hn : ∀ w, 0 ≤ K w)
    (hm : (∫ w, K w) = 1) {u : X → W} (hi : Integrable (fun y => K y • u y))
    (hi₂ : Integrable (fun y => K y * ‖u y‖ ^ 2)) :
    ‖∫ y, K y • u y‖ ^ 2 ≤ ∫ y, K y * ‖u y‖ ^ 2 := by
  let m : W := ∫ y, K y • u y
  have h₁ : Integrable (fun y => 2 * ⟪m, K y • u y⟫) :=
    (hi.const_inner (𝕜 := ℝ) m).const_mul _
  have h₂ : Integrable (fun y => K y * ‖m‖ ^ 2 + K y * ‖u y‖ ^ 2) :=
    (hk.mul_const _).add hi₂
  have h : (∫ y, 2 * ⟪m, K y • u y⟫) ≤ ∫ y, K y * ‖m‖ ^ 2 + K y * ‖u y‖ ^ 2 := by
    apply integral_mono h₁ h₂
    intro y
    dsimp only
    rw [real_inner_smul_right]
    have hpos := sq_nonneg ‖m - u y‖
    rw [norm_sub_sq_real] at hpos
    linarith [mul_nonneg (hn y) hpos]
  rw [integral_const_mul, integral_inner hi, integral_add (hk.mul_const _) hi₂,
    integral_mul_const, hm, one_mul] at h
  change 2 * ⟪m, m⟫ ≤ ‖m‖ ^ 2 + _ at h
  rw [real_inner_self_eq_norm_sq] at h
  change ‖m‖ ^ 2 ≤ _
  linarith

private lemma kernel_smoothing_bound {K : X → ℝ} (hk : IsTestFunction K)
    (hn : ∀ w, 0 ≤ K w) (hm : (∫ w, K w) = 1) {M : ℝ} (hb : ∀ w, K w ≤ M)
    {u : X → W} (hu : MemLp u 2) (hi : Integrable u) (x : X) :
    ‖∫ y, K y • u (x - y)‖ ^ 2 ≤ M * ∫ y, ‖u y‖ ^ 2 := by
  have hk' := hk.1.continuous.integrable_of_hasCompactSupport (μ := volume) hk.2
  have hx : Integrable (fun y => K y • u (x - y)) :=
    hk.2.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk.1.continuous
      hi.locallyIntegrable x
  have hs : Integrable (fun y => ‖u y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hs' := hs.comp_sub_left x
  have hi₂ : Integrable (fun y => K y * ‖u (x - y)‖ ^ 2) :=
    hs'.bdd_mul (c := M) hk.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hn y)]; exact hb y)
  refine (weighted_sq hk' hn hm hx hi₂).trans ?_
  have he := integral_sub_left_eq_self (fun y => ‖u y‖ ^ 2) volume x
  rw [← he, ← integral_const_mul]
  exact integral_mono hi₂ (hs'.const_mul M) fun y =>
    mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)

/-- Let the field be integrable and square-integrable on an open set, with values in a real
Hilbert space. For a nonnegative smooth compactly supported kernel of mass one bounded by `M`,
the squared norm of each average of the zero extension at positive scale `t` is bounded by
`M / tⁿ` times the integral of the squared norm of the field over the set. -/
public theorem scaled_average_bound (ho : IsOpen Ω) {K : X → ℝ} (hk : IsTestFunction K)
    (hn : ∀ w, 0 ≤ K w) (hm : (∫ w, K w) = 1) {M : ℝ} (hb : ∀ w, K w ≤ M)
    {u : X → W} (hu : MemLp u 2 ν) (hi : Integrable u ν) (x : X) {t : ℝ} (ht : 0 < t) :
    ‖∫ y, scaled K t y • Ω.indicator u (x - y)‖ ^ 2 ≤
      ((t ^ N)⁻¹ * M) * ∫ y in Ω, ‖u y‖ ^ 2 := by
  obtain ⟨hs, hs₀, hs₁, _⟩ := scaled_test hk hn hm ht
  have hM (y : X) : scaled K t y ≤ (t ^ N)⁻¹ * M :=
    mul_le_mul_of_nonneg_left (hb _) (by positivity)
  have hi' := (integrable_indicator_iff ho.measurableSet).mpr hi
  have hu' := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hu
  refine (kernel_smoothing_bound hs hs₀ hs₁ hM hu' hi' x).trans (le_of_eq ?_)
  rw [← integral_indicator ho.measurableSet]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ω <;> simp [hy]

omit [CompleteSpace W] in
private lemma translation_sq (u : X → W) (hu : MemLp u 2) :
    Tendsto (fun y => ∫ x, ‖u (x - y) - u x‖ ^ 2) (𝓝 0) (𝓝 0) := by
  let τ (y : X) : C(X, X) := ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have ht : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  let f := hu.toLp u
  have hp (y : X) : MeasurePreserving (τ y) volume volume := measurePreserving_sub_right _ y
  let S (y : X) := Lp.compMeasurePreserving (τ y) (hp y) f
  have hc : Continuous S := (continuous_const (y := f)).compMeasurePreservingLp ht hp (by simp)
  have he (y : X) : ∀ᵐ x ∂volume, (S y - f) x = u (x - y) - u x := by
    filter_upwards [Lp.coeFn_sub (S y) f, Lp.coeFn_compMeasurePreserving f (hp y),
      (hp y).quasiMeasurePreserving.ae hu.coeFn_toLp, hu.coeFn_toLp] with x hx hy hxy hux
    change S y x = f (x - y) at hy
    change f (x - y) = u (x - y) at hxy
    rw [hx, Pi.sub_apply, hy, hxy]
    exact congrArg (fun w => u (x - y) - w) hux
  have h0 : S 0 - f = 0 := by
    apply Lp.ext
    filter_upwards [he 0, Lp.coeFn_zero W 2 (volume : Measure X)] with x hx hz
    rw [hx, hz, sub_zero, sub_self, Pi.zero_apply]
  have hall (y : X) : (∫ x, ‖u (x - y) - u x‖ ^ 2) = ‖S y - f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he y] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  simp_rw [hall]
  have h : Continuous (fun y => ‖S y - f‖ ^ 2) := (hc.sub (continuous_const (y := f))).norm.pow 2
  simpa only [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h.tendsto (0 : X)

/-- For an integrable, square-integrable real Hilbert space field, a nonnegative smooth
compactly supported average of mass one preserves any common upper bound on the squared
`L²` translation errors over a set for shifts in the closed support of the kernel. -/
public theorem average_sq_le {u : X → W} (hu : MemLp u 2) (hi : Integrable u)
    {K : X → ℝ} (hk : IsTestFunction K) (hn : ∀ w, 0 ≤ K w) (hm : (∫ w, K w) = 1)
    {b : ℝ} (hb : ∀ w ∈ tsupport K, (∫ x in Ω, ‖u (x - w) - u x‖ ^ 2) ≤ b) :
    (∫ x in Ω, ‖(∫ y, K y • u (x - y)) - u x‖ ^ 2) ≤ b := by
  let D (x y : X) := u (x - y) - u x
  let F (x y : X) := K y * ‖D x y‖ ^ 2
  have hik : Integrable K := hk.1.continuous.integrable_of_hasCompactSupport hk.2
  have hiD (y : X) : Integrable (fun x => ‖D x y‖ ^ 2) ν := by
    have h := (hu.comp_measurePreserving (measurePreserving_sub_right volume y)).sub hu
    exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).integrableOn
  have hiF (y : X) : Integrable (fun x => F x y) ν := (hiD y).const_mul _
  have hF (x y : X) : 0 ≤ F x y := mul_nonneg (hn _) (sq_nonneg _)
  have hbound (y : X) : (∫ x in Ω, F x y) ≤ K y * b := by
    unfold F
    rw [integral_const_mul]
    by_cases hy : y ∈ tsupport K
    · exact mul_le_mul_of_nonneg_left (hb y hy) (hn _)
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((ν).prod volume) := by
    have hs : AEStronglyMeasurable (fun p : X × X => u (p.1 - p.2)) (volume.prod volume) :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub _ _)
    have hf : AEStronglyMeasurable (fun p : X × X => u p.1) (volume.prod volume) :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hk' : Continuous (fun p : X × X => K p.2) := hk.1.continuous.comp continuous_snd
    exact (hk'.aestronglyMeasurable.mul ((hs.sub hf).norm.pow 2)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hprod : Integrable (Function.uncurry F) ((ν).prod volume) := by
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall hiF, ?_⟩
    apply (hik.mul_const b).mono' hmeas.prod_swap.norm.integral_prod_right'
    filter_upwards with y
    change ‖∫ x in Ω, ‖F x y‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (hF _ y)]
    exact hbound y
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    hprod.integral_prod_left ?_) ?_
  · filter_upwards [hprod.prod_right_ae] with x hx
    have hi₁ : Integrable (fun y => K y • u (x - y)) :=
      hk.2.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk.1.continuous
        hi.locallyIntegrable x
    have hi₂ : Integrable (fun y => K y • D x y) := by
      simp only [D, smul_sub]
      exact hi₁.sub (hik.smul_const _)
    have he : (∫ y, K y • D x y) = (∫ y, K y • u (x - y)) - u x := by
      simp only [D, smul_sub]
      rw [integral_sub hi₁ (hik.smul_const _), integral_smul_const, hm, one_smul]
    rw [← he]
    exact weighted_sq hik hn hm hi₂ hx
  · change (∫ x in Ω, ∫ y, F x y) ≤ b
    rw [integral_integral_swap hprod]
    exact (integral_mono hprod.integral_prod_right (hik.mul_const b) hbound).trans
      (by rw [integral_mul_const, hm, one_mul])

/-- Spatial averages of integrable, square-integrable Hilbert space fields by the
rescalings of a smooth nonnegative compactly supported kernel of mass one converge in
mean square on every set as the scale tends to zero from above. -/
public theorem average_sq_tendsto (U : Set X) {u : X → W} (hu : MemLp u 2) (hi : Integrable u)
    {K : X → ℝ} (hk : IsTestFunction K) (hn : ∀ w, 0 ≤ K w) (hm : (∫ w, K w) = 1) :
    Tendsto (fun t : ℝ => ∫ x in U, ‖(∫ y, scaled K t y • u (x - y)) - u x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp
    ((translation_sq u hu).eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨C, hc⟩ := hk.2.isCompact.exists_bound_of_continuousOn (continuousOn_id)
  have hp : 0 < δ / (|C| + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hp] with t ht
  obtain ⟨hs, hsn, hsm, hss⟩ := scaled_test hk hn hm ht.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply average_sq_le hu hi hs hsn hsm
  intro w hw
  have hδ' : dist w 0 < δ := by
    obtain ⟨v, hv, rfl⟩ := hss w hw
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hv' : ‖v‖ ≤ |C| + 1 := (hc v hv).trans (by linarith [le_abs_self C])
    exact (mul_le_mul_of_nonneg_left hv' ht.1.le).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp ht.2)
  have hmem := (hu.comp_measurePreserving (measurePreserving_sub_right volume w)).sub hu
  have hint : Integrable (fun x => ‖u (x - w) - u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact (setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)).trans
    (he hδ').le

omit [CompleteSpace W] in
private lemma average_indicator (ho : IsOpen Ω) (u : X → W) (K : X → ℝ) (x : X) :
    (∫ y, K y • Ω.indicator u (x - y)) = ∫ y in Ω, K (x - y) • u y := by
  rw [← integral_sub_left_eq_self (fun y => K y • Ω.indicator u (x - y)) volume x,
    ← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ω <;> simp [hy]

private lemma average_gradient (ho : IsOpen Ω) {u : X → ℝ} {a : X → X}
    (hu : Integrable u ν) (ha : Integrable a ν) (hw : IsWeakGradientOn Ω u a)
    {K : X → ℝ} (hk : IsTestFunction K) (x : X) (hs : ∀ w ∈ tsupport K, x - w ∈ Ω) :
    gradient (fun z => ∫ y, K y • Ω.indicator u (z - y)) x =
      ∫ y, K y • Ω.indicator a (x - y) := by
  have he : (fun z => ∫ y, K y • Ω.indicator u (z - y)) =
      (fun z => ∫ y in Ω, u y * K (z - y)) := by
    funext z
    rw [average_indicator ho]
    simp_rw [smul_eq_mul, mul_comm (u _)]
  have hi : Integrable (fun y => K (x - y) • a y) ν := by
    obtain ⟨hp, hs', _⟩ := translated_test hk x hs
    exact integrable_test (IntegrableOn.locallyIntegrableOn ha) hp hs'
  rw [he, average_indicator ho]
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, inward_derivative ho hu hw hk x hs, real_inner_comm v,
    ← integral_inner hi]
  simp_rw [real_inner_smul_right, real_inner_comm _ v, mul_comm (K _)]

private lemma test_average (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : X → ℝ} (hu : Integrable u ν) {K : X → ℝ} (hk : IsTestFunction K) :
    IsTestFunction (fun z => ∫ y, K y • Ω.indicator u (z - y)) := by
  have hi : Integrable (Ω.indicator u) := (integrable_indicator_iff ho.measurableSet).mpr hu
  have hc : HasCompactSupport (Ω.indicator u) := by
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨closure Ω, hb.isCompact_closure, fun x hx => ?_⟩
    exact indicator_of_notMem (fun h => hx (subset_closure h)) _
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  exact ⟨hk.2.contDiff_convolution_left L hk.1 hi.locallyIntegrable,
    hk.2.convolution L hc⟩

private lemma local_approximation [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    {x : X} (hx : x ∈ closure Ω) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ∀ (u : X → ℝ) (a : X → X), IsW1With 2 Ω u a →
      ∀ ε : ℝ, 0 < ε → ∃ ψ, IsTestFunction ψ ∧
        (∫ y in Ω ∩ U, ‖ψ y - u y‖ ^ 2) < ε ∧ (∫ y in Ω ∩ U, ‖gradient ψ y - a y‖ ^ 2) < ε := by
  have ho : IsOpen Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  obtain ⟨U, hu, K, hk, hn, hm, d, hd, hc⟩ := inward_kernel hΩ hx
  obtain ⟨V, hv, hv', hxv⟩ := mem_nhds_iff.mp hu
  refine ⟨V, hv'.mem_nhds hxv, hv', fun u a hw ε hε => ?_⟩
  have hi := hw.1.integrable (by norm_num)
  have hj := hw.2.2.integrable (by norm_num)
  have h₁ := average_sq_tendsto (Ω ∩ V)
    ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hw.1)
    ((integrable_indicator_iff ho.measurableSet).mpr hi) hk hn hm
  have h₂ := average_sq_tendsto (Ω ∩ V)
    ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hw.2.2)
    ((integrable_indicator_iff ho.measurableSet).mpr hj) hk hn hm
  obtain ⟨t, ht, h₃, h₄⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and
    ((h₁.eventually (gt_mem_nhds hε)).and (h₂.eventually (gt_mem_nhds hε)))).exists
  obtain ⟨hs, _, _, hss⟩ := scaled_test hk hn hm ht.1
  refine ⟨_, test_average ho hΩ.2.1 hi hs, ?_, ?_⟩
  · apply lt_of_eq_of_lt _ h₃
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (ho.inter hv').measurableSet] with y hy
    rw [indicator_of_mem hy.1]
  · apply lt_of_eq_of_lt _ h₄
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (ho.inter hv').measurableSet] with y hy
    rw [indicator_of_mem hy.1, average_gradient ho hi hj hw.2.1 hs y]
    intro w hw'
    obtain ⟨v, hvK, rfl⟩ := hss w hw'
    exact hc y ⟨hy.1, hv hy.2⟩ v hvK t ⟨ht.1, ht.2.le⟩

/-! ## Joining the local approximations -/

private def Approximable (U : Set X) (u : X → ℝ) (a : X → X) (b : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (ψ : X → ℝ) (B : X → ℝ), IsTestFunction ψ ∧ IntegrableOn B U ∧
    (∫ x in U, B x) < ε ∧ ∀ x ∈ U,
      ‖ψ x - b x * u x‖ ^ 2 +
        ‖gradient ψ x - (b x • a x + u x • gradient b x)‖ ^ 2 ≤ B x

/-- The norm triangle inequality followed by `add_sq_le`. -/
private lemma sq_sum {Y : Type*} [NormedAddCommGroup Y] (x y : Y) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans add_sq_le

/-- The gradient product rule follows from `fderiv_fun_mul` by pairing with each direction. -/
private lemma grad_mul {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, fderiv_fun_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  rfl

private lemma approx_add {u : X → ℝ} {a : X → X} {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Approximable Ω u a f) (k : Approximable Ω u a g) :
    Approximable Ω u a (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨p, B, hp, hB, iB, h₁⟩ := h (ε / 4) (by positivity)
  obtain ⟨q, C, hq, hC, iC, h₂⟩ := k (ε / 4) (by positivity)
  have hgrad {r s : X → ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s) (x : X) :
      gradient (fun y => r y + s y) x = gradient r x + gradient s x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, fderiv_fun_add (hr.differentiable (by simp) x)
      (hs.differentiable (by simp) x), inner_add_left, inner_gradient_left, inner_gradient_left]
    rfl
  have hi : Integrable (fun x => B x + C x) ν := hB.add hC
  refine ⟨fun x => p x + q x, fun x => 2 * (B x + C x),
    ⟨hp.1.add hq.1, hp.2.add hq.2⟩, hi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_add hB hC]
    linarith
  intro x hx
  rw [hgrad hp.1 hq.1, hgrad hf hg, add_mul, add_smul, smul_add,
    add_sub_add_comm (p x) (q x), add_add_add_comm (f x • a x),
    add_sub_add_comm (gradient p x) (gradient q x)]
  refine (add_le_add (sq_sum _ _) (sq_sum _ _)).trans ?_
  linarith [h₁ x hx, h₂ x hx]

private lemma approx_patch [IsFiniteMeasure ν] {U : Set X} (ho : IsOpen U)
    {u : X → ℝ} {a : X → X} (hw : IsW1With 2 Ω u a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ ψ, IsTestFunction ψ ∧
      (∫ y in Ω ∩ U, ‖ψ y - u y‖ ^ 2) < ε ∧ (∫ y in Ω ∩ U, ‖gradient ψ y - a y‖ ^ 2) < ε)
    {b : X → ℝ} (hb : IsTestFunction b) (hs : tsupport b ⊆ U) : Approximable Ω u a b := by
  intro ε hε
  have hgc : Continuous (gradient b) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hb.1.continuous_fderiv (by simp))
  obtain ⟨C, hc⟩ := hb.2.isCompact.exists_bound_of_continuousOn hb.1.continuous.continuousOn
  obtain ⟨D, hd⟩ := hb.2.isCompact.exists_bound_of_continuousOn hgc.continuousOn
  let M := 3 * C ^ 2 + 2 * D ^ 2 + 1
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨ψ, hp, h₁, h₂⟩ := h (ε / (2 * M)) (by positivity)
  let R (x : X) := ‖ψ x - u x‖ ^ 2 + ‖gradient ψ x - a x‖ ^ 2
  obtain ⟨q, he, hg⟩ := test_energy_exists (Ω := Ω) hp
  have hv : MemLp ψ 2 ν := (Lp.memLp (value Ω q)).ae_eq he
  have ha : MemLp (gradient ψ) 2 ν := (Lp.memLp (slope Ω q)).ae_eq hg
  have hV : IntegrableOn (fun x => ‖ψ x - u x‖ ^ 2) Ω :=
    (memLp_two_iff_integrable_sq_norm (hv.sub hw.1).aestronglyMeasurable).mp (hv.sub hw.1)
  have hA : IntegrableOn (fun x => ‖gradient ψ x - a x‖ ^ 2) Ω :=
    (memLp_two_iff_integrable_sq_norm (ha.sub hw.2.2).aestronglyMeasurable).mp (ha.sub hw.2.2)
  have hR : IntegrableOn R Ω := hV.add hA
  refine ⟨fun x => b x * ψ x, fun x => M * U.indicator R x,
    ⟨hb.1.mul hp.1, hb.2.mul_right⟩, (hR.indicator ho.measurableSet).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, setIntegral_indicator ho.measurableSet]
    unfold R
    rw [integral_add (hV.mono_set inter_subset_left) (hA.mono_set inter_subset_left)]
    have hsum := add_lt_add h₁ h₂
    have ht : ε / (2 * M) + ε / (2 * M) = ε / M := by field_simp; ring
    rw [ht, lt_div_iff₀ hm] at hsum
    rwa [mul_comm]
  intro x hx
  dsimp only
  rw [grad_mul hb.1 hp.1]
  by_cases hxb : x ∈ tsupport b
  · rw [indicator_of_mem (hs hxb), ← mul_sub, add_sub_add_comm, ← smul_sub, ← sub_smul]
    refine (add_le_add le_rfl (sq_sum _ _)).trans ?_
    rw [norm_mul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow]
    have hb₂ := pow_le_pow_left₀ (norm_nonneg _) (hc x hxb) 2
    have hd₂ := pow_le_pow_left₀ (norm_nonneg _) (hd x hxb) 2
    have hm₁ : ‖b x‖ ^ 2 + 2 * ‖gradient b x‖ ^ 2 ≤ M := by
      unfold M
      linarith [sq_nonneg C]
    have hm₂ : 2 * ‖b x‖ ^ 2 ≤ M := by unfold M; linarith [sq_nonneg C, sq_nonneg D]
    unfold R
    linarith [mul_le_mul_of_nonneg_right hm₁ (sq_nonneg ‖ψ x - u x‖),
      mul_le_mul_of_nonneg_right hm₂ (sq_nonneg ‖gradient ψ x - a x‖)]
  · have hz : gradient b x = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hxb).gradient_eq]
      change (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (fun _ : X => (0 : ℝ)) x) = 0
      simp
    have hr : 0 ≤ U.indicator R x := by
      by_cases hxu : x ∈ U
      · rw [indicator_of_mem hxu]
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · simp [hxu]
    simpa [hz, image_eq_zero_of_notMem_tsupport hxb] using mul_nonneg hm.le hr

private lemma approx_cover [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    {u : X → ℝ} {a : X → X} (hw : IsW1With 2 Ω u a) :
    ∃ b : X → ℝ, (∀ x ∈ Ω, b =ᶠ[𝓝 x] 1) ∧ Approximable Ω u a b := by
  let Good (s : Set X) := ∃ b : X → ℝ, ContDiff ℝ ∞ b ∧ (∀ x ∈ s, b =ᶠ[𝓝 x] 1) ∧
    ∀ f : X → ℝ, ContDiff ℝ ∞ f → Approximable Ω u a (fun x => f x * b x)
  have hgood : Good (closure Ω) := by
    apply hΩ.2.1.isCompact_closure.induction_on (p := Good)
    · refine ⟨fun _ => 0, contDiff_const, by simp, fun f hf => ?_⟩
      simp only [mul_zero]
      intro ε hε
      refine ⟨fun _ => 0, fun _ => 0,
        ⟨contDiff_const, hasCompactSupport_iff_eventuallyEq.mpr EventuallyEq.rfl⟩,
        integrable_zero _ _ _, by simpa using hε, fun x _ => ?_⟩
      have hz : gradient (fun _ : X => (0 : ℝ)) x = 0 := by
        change (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (fun _ : X => (0 : ℝ)) x) = 0
        simp
      simp [hz]
    · rintro s t hst ⟨b, hb, he, hf⟩
      exact ⟨b, hb, fun x hx => he x (hst hx), hf⟩
    · rintro s t ⟨b, hb, hbs, h₁⟩ ⟨c, hc, hct, h₂⟩
      refine ⟨fun x => b x + (1 - b x) * c x,
        hb.add ((contDiff_const.sub hb).mul hc), ?_, ?_⟩
      · rintro x (hx | hx)
        · filter_upwards [hbs x hx] with y hy
          simp [hy]
        · filter_upwards [hct x hx] with y hy
          simp [hy]
      intro f hf
      have hr : ContDiff ℝ ∞ (fun x => f x * (1 - b x)) := hf.mul (contDiff_const.sub hb)
      simp_rw [mul_add, ← mul_assoc]
      exact approx_add (hf.mul hb) (hr.mul hc) (h₁ f hf) (h₂ _ hr)
    · intro x hx
      obtain ⟨U, hu, ho, hp⟩ := local_approximation hΩ hx
      obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
      let B : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
      refine ⟨Metric.ball x B.rIn, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ B.rIn_pos),
        B, B.contDiff, fun y hy => B.eventuallyEq_one_of_mem_ball hy, fun f hf => ?_⟩
      apply approx_patch ho hw (hp u a hw) ⟨hf.mul B.contDiff, B.hasCompactSupport.mul_left⟩
      exact tsupport_mul_subset_right.trans (by rw [B.tsupport_eq]; exact hrU)
  obtain ⟨b, _, he, h⟩ := hgood
  refine ⟨b, fun x hx => he x (subset_closure hx), ?_⟩
  simpa only [one_mul] using h (fun _ => 1) contDiff_const

omit [CompleteSpace W] in
private lemma sq_l2_sub (q p : Lp W 2 ν) {f : X → W}
    (he : (q : X → W) =ᵐ[ν] f) :
    ‖q - p‖ ^ 2 = ∫ x in Ω, ‖f x - p x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he, Lp.coeFn_sub q p] with x hx hy
  rw [hy, Pi.sub_apply, hx, real_inner_self_eq_norm_sq]

set_option maxHeartbeats 600000 in
-- Comparing both L² representatives with the graph subtype exceeds the default reduction budget.
private lemma graph_error (p q : energySpace Ω)
    {ψ : X → ℝ} (he : (value Ω q : X → ℝ) =ᵐ[ν] ψ)
    (hd : (slope Ω q : X → X) =ᵐ[ν] gradient ψ) :
    ‖q - p‖ ^ 2 = ∫ x in Ω, ‖ψ x - value Ω p x‖ ^ 2 +
      ‖gradient ψ x - slope Ω p x‖ ^ 2 := by
  have h₁ := ((Lp.memLp (value Ω q)).ae_eq he).sub (Lp.memLp (value Ω p))
  have h₂ := ((Lp.memLp (slope Ω q)).ae_eq hd).sub (Lp.memLp (slope Ω p))
  have hi : Integrable (fun x => ‖ψ x - value Ω p x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  have hj : Integrable (fun x => ‖gradient ψ x - slope Ω p x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).mp h₂
  rw [norm_sq, map_sub, map_sub, sq_l2_sub _ _ he, sq_l2_sub _ _ hd, integral_add hi hj]

set_option maxHeartbeats 600000 in
-- Elaborating the projected graph fields as representatives in the integral takes extra reductions.
/-- On a bounded domain described by the given `C²` defining function, restrictions of
smooth compactly supported functions and their gradients are dense in the full energy graph. -/
public theorem smooth_dense [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (p : energySpace Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ (ψ : X → ℝ) (q : energySpace Ω), IsTestFunction ψ ∧
      (value Ω q : X → ℝ) =ᵐ[ν] ψ ∧ (slope Ω q : X → X) =ᵐ[ν] gradient ψ ∧ ‖q - p‖ < ε := by
  have hw : IsW1With 2 Ω (value Ω p) (slope Ω p) := by
    have h := (mem_energy_iff p.val).mp p.property
    exact ⟨Lp.memLp (value Ω p), h, Lp.memLp (slope Ω p)⟩
  obtain ⟨b, hb, h⟩ := approx_cover hΩ hw
  obtain ⟨ψ, B, hp, hi, hlt, hB⟩ := h (ε ^ 2) (by positivity)
  obtain ⟨q, he, hd⟩ := test_energy_exists (Ω := Ω) hp
  refine ⟨ψ, q, hp, he, hd, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [graph_error p q he hd]
  refine lt_of_le_of_lt ?_ hlt
  refine integral_mono_of_nonneg ?_ hi ?_
  · exact Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ho : IsOpen Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have h1 : gradient b x = 0 := by
    rw [(hb x hx).gradient_eq]
    change (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (fun _ : X => (1 : ℝ)) x) = 0
    simp
  simpa only [(hb x hx).eq_of_nhds, Pi.one_apply, h1, one_mul, one_smul, smul_zero,
    add_zero] using hB x hx

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
