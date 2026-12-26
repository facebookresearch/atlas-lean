/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# Saddles rule out periodic orbits in rank-two mass-action networks

`rankTwo_saddles_noNonnegPeriodicOrbit` excludes nonconstant periodic solutions in the closed
nonnegative orthant when the reduced Jacobian determinant at each positive equilibrium is negative.
-/

@[expose] public section

namespace WantedExt.Biology.ThreeReactionJacobianOrientationWanted

open Filter Function Set Topology
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- The stoichiometric matrix of a network: column `j` is the reaction vector
`prod j - src j`. -/
def stoichMatrix {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (N.prod j i : ℝ) - N.src j i

/-- The reduced Jacobian determinant: the determinant of the Jacobian of the mass-action field
with rate constants `κ` at `xbar`, acting on the stoichiometric subspace. It is `0` when the
Jacobian does not map that subspace into itself. -/
noncomputable def reducedJacobianDet {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (xbar : Fin n → ℝ) : ℝ := by
  classical
  exact
    let J := (fderiv ℝ (N.massActionField κ) xbar).toLinearMap
    let S := N.stoichiometricSubspace
    if hJ : ∀ v ∈ S, J v ∈ S then
      LinearMap.det (LinearMap.codRestrict S (J.comp S.subtype) (fun c => hJ _ c.2))
    else 0

/-- The autonomous system `ẋ = f x` has a periodic orbit in the nonnegative orthant: a
nonconstant `T`-periodic global integral curve taking values in the closed nonnegative
orthant, boundary included. -/
def HasNonnegPeriodicOrbit {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ T : ℝ, ∃ γ : ℝ → Fin n → ℝ, 0 < T ∧ IsIntegralCurve γ (fun _ x => f x) ∧
    (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t i, 0 ≤ γ t i

private theorem field_contDiff {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) : ContDiff ℝ 1 (N.massActionField κ) := by
  apply contDiff_pi.2
  intro i
  unfold ReactionNetwork.massActionField
  apply ContDiff.sum
  intro j _
  fun_prop

private theorem field_mem {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (x : Fin n → ℝ) : N.massActionField κ x ∈ N.stoichiometricSubspace := by
  have he : N.massActionField κ x =
      ∑ j : Fin m, (κ j * ∏ i, x i ^ N.src j i) • (fun i => stoichMatrix N i j) := by
    funext i
    simp [ReactionNetwork.massActionField, Finset.sum_apply, stoichMatrix]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self j))

private theorem solutions_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ContDiff ℝ 1 F) {u v : ℝ → E}
    (hu : IsIntegralCurve u (fun _ x => F x)) (hv : IsIntegralCurve v (fun _ x => F x))
    {t₀ : ℝ} (h₀ : u t₀ = v t₀) : u = v := by
  have hc : IsClopen {t | u t = v t} := by
    refine ⟨isClosed_eq hu.continuous hv.continuous, isOpen_iff_mem_nhds.2 ?_⟩
    intro t ht
    obtain ⟨K, s, hs, hLip⟩ := hF.contDiffAt.exists_lipschitzOnWith
      (x := u t)
    have hus : ∀ᶠ a in 𝓝 t, u a ∈ s := hu.continuous.continuousAt.preimage_mem_nhds hs
    have hvs : ∀ᶠ a in 𝓝 t, v a ∈ s :=
      hv.continuous.continuousAt.preimage_mem_nhds (show s ∈ 𝓝 (v t) from ht ▸ hs)
    exact ODE_solution_unique_of_eventually (v := fun _ x => F x)
      (Eventually.of_forall fun _ => hLip)
      (hus.mono fun a ha => ⟨hu a, ha⟩) (hvs.mono fun a ha => ⟨hv a, ha⟩) ht
  have hAll := hc.eq_univ ⟨t₀, h₀⟩
  exact funext fun t => show t ∈ {t | u t = v t} from hAll ▸ mem_univ t

private theorem displacement_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) {u v : ℝ → E}
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : ∀ t, v t ∈ S) (t : ℝ) :
    u t - u 0 ∈ S := by
  let _ : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  have hd (a : ℝ) : HasDerivAt (fun r => S.mkQL (u r)) 0 a := by
    have he : S.mkQL (v a) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hv a)
    have hd := S.mkQL.hasFDerivAt.comp_hasDerivAt a (hu a)
    rw [he] at hd
    exact hd
  have h := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
    (fun a => (hd a).deriv) t 0
  have hz : S.mkQ (u t - u 0) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact h
  exact (Submodule.Quotient.mk_eq_zero S).mp hz

/-- The rate of consumption of coordinate `i`, after factoring out one copy of `x i`. -/
private noncomputable def consumption {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, if N.src j i = 0 then 0 else
    κ j * (x i ^ (N.src j i - 1) * ∏ s ∈ Finset.univ.erase i, x s ^ N.src j s) *
      (N.src j i : ℝ)

private theorem continuous_consumption {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (i : Fin n) : Continuous (consumption N κ i) := by
  unfold consumption
  apply continuous_finsetSum
  intro j _
  by_cases hj : N.src j i = 0
  · simpa only [ite_eq_left hj] using (continuous_const (y := (0 : ℝ)))
  · simp only [ite_eq_right hj]
    fun_prop

private theorem neg_consumption_le_field {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (hκ : ∀ j, 0 < κ j) (i : Fin n) (x : Fin n → ℝ)
    (hx : ∀ s, 0 ≤ x s) :
    -(consumption N κ i x * x i) ≤ N.massActionField κ x i := by
  unfold consumption ReactionNetwork.massActionField
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 ≤ κ j * ∏ s, x s ^ N.src j s :=
    mul_nonneg (hκ j).le (Finset.prod_nonneg fun s _ => pow_nonneg (hx s) _)
  have hc : (if N.src j i = 0 then 0 else
      κ j * (x i ^ (N.src j i - 1) * ∏ s ∈ Finset.univ.erase i, x s ^ N.src j s) *
        (N.src j i : ℝ)) * x i = (κ j * ∏ s, x s ^ N.src j s) * N.src j i := by
    by_cases hj : N.src j i = 0
    · simp [hj]
    have hi : x i ^ N.src j i = x i ^ (N.src j i - 1) * x i := by
      conv_lhs => rw [show N.src j i = (N.src j i - 1) + 1 from by omega, pow_succ]
    rw [ite_eq_right hj, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hi]
    ring
  rw [hc, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (N.prod j i)]) hp

private theorem coordinate_zero_of_periodic {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (hκ : ∀ j, 0 < κ j) {γ : ℝ → Fin n → ℝ}
    (hγ : IsIntegralCurve γ (fun _ x => N.massActionField κ x))
    {T : ℝ} (hT : 0 < T) (hper : Periodic γ T) (hn : ∀ t i, 0 ≤ γ t i)
    {i : Fin n} {t₀ : ℝ} (hz : γ t₀ i = 0) : ∀ t, γ t i = 0 := by
  let a : ℝ → ℝ := fun t => consumption N κ i (γ t)
  have ha : Continuous a := (continuous_consumption N κ i).comp hγ.continuous
  let A : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, a r
  have hA (t : ℝ) : HasDerivAt A (a t) t := (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  let u : ℝ → ℝ := fun t => Real.exp (A t) * γ t i
  have hu (t : ℝ) : HasDerivAt u
      (Real.exp (A t) * (a t * γ t i + N.massActionField κ (γ t) i)) t := by
    let P : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hi := P.hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hd : HasDerivAt (fun s => γ s i) (N.massActionField κ (γ t) i) t := hi
    convert (hA t).exp.mul hd using 1
    ring
  have hm := monotone_of_hasDerivAt_nonneg hu fun t =>
    mul_nonneg (Real.exp_pos _).le (by
      have h := neg_consumption_le_field N κ hκ i (γ t) (hn t)
      change -(a t * γ t i) ≤ _ at h
      linarith)
  intro t
  obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico hT t t₀
  have hupper : u s ≤ u (t₀ + T) := hm hs.2.le
  have hzero : u (t₀ + T) = 0 := by simp [u, hper t₀, hz]
  rw [hzero] at hupper
  rw [hst]
  exact le_antisymm (nonpos_of_mul_nonpos_right hupper (Real.exp_pos _)) (hn s i)

private theorem periodic_field_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ContDiff ℝ 1 F) {γ : ℝ → E}
    (hγ : IsIntegralCurve γ (fun _ x => F x)) (hn : ∃ t, γ t ≠ γ 0) (t : ℝ) :
    F (γ t) ≠ 0 := by
  intro hz
  have he : γ = fun _ => γ t := solutions_eq hF hγ
    (fun s => by simpa [hz] using hasDerivAt_const s (γ t)) rfl
  obtain ⟨s, hs⟩ := hn
  exact hs ((congrFun he s).trans (congrFun he 0).symm)

private theorem periodic_positive {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (hr : Module.finrank ℝ N.stoichiometricSubspace = 2)
    (hrow : ∀ i, ∃ j, stoichMatrix N i j ≠ 0) (hκ : ∀ j, 0 < κ j)
    {γ : ℝ → Fin n → ℝ} (hγ : IsIntegralCurve γ (fun _ x => N.massActionField κ x))
    {T : ℝ} (hT : 0 < T) (hper : Periodic γ T) (hne : ∃ t, γ t ≠ γ 0)
    (hn : ∀ t i, 0 ≤ γ t i) : ∀ t i, 0 < γ t i := by
  intro t i
  by_contra! hi
  have hzi := coordinate_zero_of_periodic N κ hκ hγ hT hper hn (le_antisymm hi (hn t i))
  let S := N.stoichiometricSubspace
  let ev (k : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let L : S →ₗ[ℝ] ℝ := (ev i).toLinearMap.comp S.subtype
  have hL : L ≠ 0 := by
    obtain ⟨j, hj⟩ := hrow i
    let v : S := ⟨fun k => stoichMatrix N k j, Submodule.subset_span (mem_range_self j)⟩
    intro he
    exact hj (show L v = 0 from he ▸ rfl)
  have hrange : 0 < Module.finrank ℝ L.range :=
    (Module.finrank_pos_iff_of_free ℝ L.range).2
      (Submodule.nontrivial_iff_ne_bot.2 (by simpa [LinearMap.range_eq_bot] using hL))
  have hk : Module.finrank ℝ L.ker ≤ 1 := by
    have hd := L.finrank_range_add_finrank_ker
    rw [show Module.finrank ℝ S = 2 from hr] at hd
    omega
  have hvel (s : ℝ) : (⟨N.massActionField κ (γ s), field_mem N κ (γ s)⟩ : S) ∈ L.ker := by
    rw [LinearMap.mem_ker]
    have hd := (ev i).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have he : (ev i) ∘ γ = fun _ => (0 : ℝ) := funext hzi
    rw [he] at hd
    exact (hd.unique (hasDerivAt_const s 0))
  let v : S := ⟨N.massActionField κ (γ 0), field_mem N κ (γ 0)⟩
  have hvne : (v : Fin n → ℝ) ≠ 0 :=
    periodic_field_ne_zero (field_contDiff N κ) hγ hne 0
  have hv : v ≠ 0 := fun h => hvne (congrArg Subtype.val h)
  have hspan : Submodule.span ℝ {v} = L.ker := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.2 (singleton_subset_iff.2 (hvel 0))
    · rw [finrank_span_singleton hv]
      exact hk
  obtain ⟨k, hkv⟩ : ∃ k, (v : Fin n → ℝ) k ≠ 0 := by
    by_contra! h
    exact hvne (funext h)
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.le)
    ((ev k).continuous.comp hγ.continuous).continuousOn
  have hm : IsLocalMax (fun a => ev k (γ a)) s := by
    apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
    intro a _
    obtain ⟨b, hb, hab⟩ := hper.exists_mem_Ico₀ hT a
    change ev k (γ a) ≤ ev k (γ s)
    rw [hab]
    exact hmax (Ico_subset_Icc_self hb)
  have hd := (ev k).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hzero : N.massActionField κ (γ s) k = 0 := hd.deriv.symm.trans hm.deriv_eq_zero
  have hw := hvel s
  rw [← hspan] at hw
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  have hc' := congrArg (fun w : S => (w : Fin n → ℝ)) hc
  have hck : c * (v : Fin n → ℝ) k = 0 := (congrFun hc' k).trans hzero
  have hc0 := (mul_eq_zero.mp hck).resolve_right hkv
  exact periodic_field_ne_zero (field_contDiff N κ) hγ hne s (by simpa [hc0] using hc'.symm)


private theorem compact_periodic_range {E : Type*} [TopologicalSpace E] {z : ℝ → E}
    (hc : Continuous z) {T : ℝ} (hT : 0 < T) (hper : Periodic z T) : IsCompact (range z) := by
  have he : range z = z '' Icc 0 T := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hT t
    exact ⟨s, Ico_subset_Icc_self hs, he.symm⟩
  rw [he]
  exact isCompact_Icc.image hc

private theorem exists_simple_period {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) {z : ℝ → ℂ}
    (hz : IsIntegralCurve z (fun _ x => F x)) (hne : ∃ t, z t ≠ z 0)
    {T : ℝ} (hT : 0 < T) (hper : Periodic z T) :
    ∃ L > 0, Periodic z L ∧ ∀ s t, s < t → t < s + L → z s ≠ z t := by
  have ha := (hz 0).eventually_ne (c := z 0) (periodic_field_ne_zero hF hz hne 0)
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), z t = z 0 → t = 0 := by
    rw [eventually_nhdsWithin_iff] at ha
    filter_upwards [ha] with t ht h
    by_contra h₀
    exact ht h₀ h
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp hb
  let K := Icc (min ε T) T ∩ {t | z t = z 0}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hz.continuous continuous_const)
  have hTK : T ∈ K := ⟨⟨min_le_right _ _, le_rfl⟩, hper.eq⟩
  obtain ⟨L, hLK, hLmin⟩ := hK.exists_isMinOn ⟨T, hTK⟩ continuousOn_id
  have hL : 0 < L := (lt_min hε hT).trans_le hLK.1.1
  have hshift (s : ℝ) : IsIntegralCurve (fun t => z (t + s)) (fun _ x => F x) := by
    intro t
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hz (id t + s)).scomp t ((hasDerivAt_id t).add_const s)
  have hp : Periodic z L := by
    have he := solutions_eq hF (hshift L) hz (t₀ := 0) (by simpa using hLK.2)
    exact congrFun he
  refine ⟨L, hL, hp, fun s t hst htL he => ?_⟩
  have hh := congrFun (solutions_eq hF (hshift s) (hshift t) (t₀ := 0) (by simpa using he)) (-s)
  have hret : z (t - s) = z 0 := by simpa [sub_eq_neg_add] using hh.symm
  have hpos : 0 < t - s := sub_pos.mpr hst
  have hlt : t - s < L := by linarith
  by_cases hm : min ε T ≤ t - s
  · exact hlt.not_ge (hLmin (show t - s ∈ K from ⟨⟨hm, hlt.le.trans hLK.1.2⟩, hret⟩))
  · exact hpos.ne' (hε' _ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact (lt_of_not_ge hm).trans_le (min_le_left _ _)) hret)

/-- The direction of a nonzero complex vector, with an arbitrary value at zero. -/
private noncomputable def direction (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else
    ⟨w / (‖w‖ : ℂ), by
      change w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right,
        norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]⟩

private theorem coe_direction {w : ℂ} (hw : w ≠ 0) : (direction w : ℂ) = w / (‖w‖ : ℂ) := by
  simp [direction, hw]

private theorem direction_continuousAt {w : ℂ} (hw : w ≠ 0) : ContinuousAt direction w := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.2
  have hc : ContinuousAt (fun v : ℂ => v / (‖v‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.2 hw)
  apply hc.congr
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  exact (coe_direction hv).symm

private theorem direction_mul {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    direction (v * w) = direction v * direction w := by
  apply Subtype.ext
  rw [coe_direction (mul_ne_zero hv hw), Circle.coe_mul, coe_direction hv, coe_direction hw,
    norm_mul, Complex.ofReal_mul, div_mul_div_comm]

private theorem direction_smul {w : ℂ} (hw : w ≠ 0) {a : ℝ} (ha : 0 < a) :
    direction (a • w) = direction w := by
  rw [Complex.real_smul, direction_mul (by exact_mod_cast ha.ne') hw]
  have h : direction (a : ℂ) = 1 := by
    apply Subtype.ext
    rw [coe_direction (by exact_mod_cast ha.ne'), Circle.coe_one, Complex.norm_real,
      Real.norm_of_nonneg ha.le, div_self (by exact_mod_cast ha.ne')]
  rw [h, one_mul]

private theorem direction_neg {w : ℂ} (hw : w ≠ 0) :
    direction (-w) = -direction w := by
  apply Subtype.ext
  rw [coe_direction (neg_ne_zero.2 hw), Circle.coe_neg, coe_direction hw, norm_neg, neg_div]

private theorem direction_arg {w : ℂ} (hw : w ≠ 0) :
    Circle.exp (Complex.arg w) = direction w := by
  apply Subtype.ext
  rw [coe_direction hw, Circle.coe_exp, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.2 hw),
    mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- A continuous real argument for a path of nonzero complex vectors. -/
private def Angle {A : Type*} [TopologicalSpace A] (f : A → ℂ) (θ : A → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, Circle.exp (θ t) = direction (f t)

private theorem exists_angle {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (x : A) {f : A → ℂ} (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) : ∃ θ, Angle f θ := by
  let g : C(A, Circle) := ⟨direction ∘ f, continuous_iff_continuousAt.2 fun t =>
    (direction_continuousAt (hn t)).comp hf.continuousAt⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (g x)
  obtain ⟨α, ⟨_, hα⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g x a ha
  exact ⟨α, α.continuous, congrFun hα⟩

private theorem equal_angle_changes {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, Circle.exp (f x) = Circle.exp (g x)) (x y : A) :
    f y - f x = g y - g x := by
  have hc : Circle.exp ∘ (fun t => f t - g t) = fun _ => 1 := by
    funext t
    simp [Circle.exp_sub, he t]
  have hh := Circle.isCoveringMap_exp.const_of_comp (hf.sub hg)
    (fun a b => (congrFun hc a).trans (congrFun hc b).symm) x y
  dsimp at hh
  linarith

private theorem angle_period_shift {f : ℝ → ℂ} {θ : ℝ → ℝ} (hθ : Angle f θ)
    {L : ℝ} (hp : Periodic f L) (b : ℝ) : θ (b + L) - θ b = θ L - θ 0 := by
  have hc : Continuous (fun t => θ (t + L)) :=
    hθ.1.comp (continuous_id.add continuous_const)
  have hh := equal_angle_changes hc hθ.1
    (fun t => by rw [hθ.2, hθ.2, hp t]) 0 b
  rw [zero_add] at hh
  linarith

/-- A continuous extension of the secant slope to the diagonal. -/
private noncomputable def averageVelocity (z : ℝ → ℂ) (s t : ℝ) : ℂ :=
  ∫ a in (0 : ℝ)..1, deriv z (s + a * (t - s))

private theorem continuous_averageVelocity {z : ℝ → ℂ} (hz : Continuous (deriv z)) :
    Continuous fun p : ℝ × ℝ => averageVelocity z p.1 p.2 := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) (a : ℝ) => deriv z (p.1 + a * (p.2 - p.1)))
    (hz.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1)))
    0 1

private theorem averageVelocity_diag (z : ℝ → ℂ) (s : ℝ) :
    averageVelocity z s s = deriv z s := by simp [averageVelocity]

private theorem sub_eq_smul_averageVelocity {z : ℝ → ℂ}
    (hz : Differentiable ℝ z) (hz' : Continuous (deriv z)) (s t : ℝ) :
    z t - z s = (t - s) • averageVelocity z s t := by
  rcases eq_or_ne t s with rfl | hts
  · simp
  have hc : t - s ≠ 0 := sub_ne_zero.mpr hts
  have h₁ := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun u => deriv z u) hc s
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h₁
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun x _ => (hz x).hasDerivAt) (hz'.intervalIntegrable s t)
  unfold averageVelocity
  rw [show (fun a => deriv z (s + a * (t - s))) = fun a => deriv z ((t - s) * a + s) by
    funext a; congr 1; ring, h₁, h₂, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The chord from time `s` to time `t`, extended to both ends of `s ≤ t ≤ s + L`
as in Hopf's secant argument. -/
private noncomputable def chord (z : ℝ → ℂ) (L s t : ℝ) : ℂ :=
  averageVelocity z s t - averageVelocity z t (s + L)

private theorem chord_eq_pos_smul {z : ℝ → ℂ} (hz : Differentiable ℝ z)
    (hz' : Continuous (deriv z)) {L : ℝ} (hp : Periodic z L) {s t : ℝ}
    (h₀ : s < t) (h₁ : t < s + L) :
    ∃ k > (0 : ℝ), chord z L s t = k • (z t - z s) := by
  have hs := sub_pos.mpr h₀
  have ht := sub_pos.mpr h₁
  have he₁ := sub_eq_smul_averageVelocity hz hz' s t
  have he₂ := sub_eq_smul_averageVelocity hz hz' t (s + L)
  rw [hp s] at he₂
  refine ⟨(t - s)⁻¹ + (s + L - t)⁻¹, by positivity, ?_⟩
  unfold chord
  rw [show averageVelocity z s t = (t - s)⁻¹ • (z t - z s) by
    rw [he₁, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]]
  rw [show averageVelocity z t (s + L) = (s + L - t)⁻¹ • (z s - z t) by
    rw [he₂, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]]
  rw [← neg_sub (z t) (z s), smul_neg, sub_neg_eq_add, add_smul]

private theorem chord_ends {z : ℝ → ℂ} (hz : Differentiable ℝ z)
    (hz' : Continuous (deriv z)) {L : ℝ} (hL : 0 < L) (hp : Periodic z L) (s : ℝ) :
    chord z L s s = deriv z s ∧ chord z L s (s + L) = -deriv z (s + L) := by
  have h := sub_eq_smul_averageVelocity hz hz' s (s + L)
  rw [hp s, sub_self, add_sub_cancel_left, eq_comm, smul_eq_zero] at h
  simp [chord, averageVelocity_diag, h.resolve_left hL.ne']


/-- A regular, simple parametrization of a closed plane curve over one period. -/
private structure RegularLoop (z : ℝ → ℂ) (L : ℝ) : Prop where
  pos : 0 < L
  diff : Differentiable ℝ z
  vel_cont : Continuous (deriv z)
  vel_ne : ∀ t, deriv z t ≠ 0
  periodic : Periodic z L
  simple : ∀ s t, s < t → t < s + L → z s ≠ z t

private theorem RegularLoop.deriv_periodic {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L) :
    Periodic (deriv z) L := by
  intro t
  have hi : HasDerivAt (fun x => z (x + L)) (deriv z (t + L)) t := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (h.diff (id t + L)).hasDerivAt.scomp t ((hasDerivAt_id t).add_const L)
  rw [show (fun x => z (x + L)) = z from funext h.periodic] at hi
  exact hi.deriv.symm

private theorem RegularLoop.chord_ne {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L)
    {s t : ℝ} (hs : s ≤ t) (ht : t ≤ s + L) : chord z L s t ≠ 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [(chord_ends h.diff h.vel_cont h.pos h.periodic s).1]
    exact h.vel_ne s
  rcases ht.eq_or_lt with rfl | ht
  · rw [(chord_ends h.diff h.vel_cont h.pos h.periodic s).2, neg_ne_zero]
    exact h.vel_ne _
  obtain ⟨c, hc, he⟩ := chord_eq_pos_smul h.diff h.vel_cont h.periodic hs ht
  exact he ▸ smul_ne_zero hc.ne' (sub_ne_zero.mpr (h.simple s t hs ht).symm)

private theorem exp_pi_eq_neg_one : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The angular change along the chord from a fixed point on the curve is half the
angular change of the tangent. The secants on the triangle give a common lift. -/
private theorem RegularLoop.chord_angle {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L)
    {α : ℝ → ℝ} (hα : Angle (deriv z) α) (b : ℝ) :
    ∃ θ : unitInterval → ℝ, Angle (fun a : unitInterval => chord z L b (b + L * (a : ℝ))) θ ∧
      θ 1 - θ 0 = (α L - α 0) / 2 := by
  let H : unitInterval × unitInterval → ℂ := fun p =>
    chord z L (b + L * p.1 * p.2) (b + L * p.1)
  have hHc : Continuous H := by
    have hd := continuous_averageVelocity h.vel_cont
    exact
      (hd.comp (by fun_prop : Continuous fun p : unitInterval × unitInterval =>
        (b + L * (p.1 : ℝ) * (p.2 : ℝ), b + L * (p.1 : ℝ)))).sub
      (hd.comp (by fun_prop : Continuous fun p : unitInterval × unitInterval =>
        (b + L * (p.1 : ℝ), b + L * (p.1 : ℝ) * (p.2 : ℝ) + L)))
  have hHn (p : unitInterval × unitInterval) : H p ≠ 0 := by
    apply h.chord_ne
    · nlinarith [mul_le_mul_of_nonneg_left p.2.2.2 (mul_nonneg h.pos.le p.1.2.1)]
    · linarith [mul_le_mul_of_nonneg_left p.1.2.2 h.pos.le,
        mul_nonneg (mul_nonneg h.pos.le p.1.2.1) p.2.2.1]
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  let _ : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨Θ, hΘ⟩ := exists_angle (0, 0) hHc hHn
  have hleft (c : unitInterval) : H (0, c) = deriv z b := by
    simpa [H] using (chord_ends h.diff h.vel_cont h.pos h.periodic b).1
  have hdiag (a : unitInterval) : H (a, 1) = deriv z (b + L * a) := by
    simpa [H] using (chord_ends h.diff h.vel_cont h.pos h.periodic (b + L * a)).1
  have hedge (c : unitInterval) : direction (H (1, c)) = -direction (H (c, 0)) := by
    have hcoe : H (1, c) = chord z L (b + L * c) (b + L) := by simp [H]
    have hcoe' : H (c, 0) = chord z L b (b + L * c) := by simp [H]
    rcases c.2.1.eq_or_lt with hc | hc
    · have hc' : c = 0 := Subtype.ext hc.symm
      subst c
      rw [hcoe, hcoe']
      simp only [Set.Icc.coe_zero, mul_zero, add_zero]
      rw [(chord_ends h.diff h.vel_cont h.pos h.periodic b).1,
        (chord_ends h.diff h.vel_cont h.pos h.periodic b).2, h.deriv_periodic b,
        direction_neg (h.vel_ne b)]
    rcases c.2.2.eq_or_lt with hc' | hc'
    · have hc₁ : c = 1 := Subtype.ext hc'
      subst c
      rw [hcoe, hcoe']
      simp only [Set.Icc.coe_one, mul_one]
      rw [(chord_ends h.diff h.vel_cont h.pos h.periodic (b + L)).1,
        (chord_ends h.diff h.vel_cont h.pos h.periodic b).2,
        direction_neg (h.vel_ne _), neg_neg]
    have htt : b < b + L * (c : ℝ) := by linarith [mul_pos h.pos hc]
    have htt' : b + L * (c : ℝ) < b + L := by linarith [mul_lt_mul_of_pos_left hc' h.pos]
    obtain ⟨k, hk, e⟩ := chord_eq_pos_smul h.diff h.vel_cont h.periodic htt htt'
    obtain ⟨k', hk', e'⟩ := chord_eq_pos_smul h.diff h.vel_cont h.periodic htt'
      (show b + L < b + L * (c : ℝ) + L by linarith)
    have hn := sub_ne_zero.mpr (h.simple _ _ htt htt').symm
    rw [hcoe, hcoe', e, e', h.periodic b, ← neg_sub (z (b + L * c)) (z b),
      direction_smul hn hk, direction_smul (neg_ne_zero.2 hn) hk', direction_neg hn]
  have hleft' : Θ (0, 1) = Θ (0, 0) := by
    apply Circle.isCoveringMap_exp.const_of_comp
      (g := fun c : unitInterval => Θ (0, c))
      (hΘ.1.comp (continuous_const.prodMk continuous_id)) _ 1 0
    intro c c'
    rw [hΘ.2, hΘ.2, hleft, hleft]
  have he := equal_angle_changes
    (f := fun c : unitInterval => Θ (1, c))
    (g := fun c => Θ (c, 0) + Real.pi)
    (hΘ.1.comp (continuous_const.prodMk continuous_id))
    ((hΘ.1.comp (continuous_id.prodMk continuous_const)).add continuous_const)
    (fun c => by rw [Circle.exp_add, hΘ.2, hΘ.2, exp_pi_eq_neg_one, hedge, mul_neg_one]) 0 1
  have hd := equal_angle_changes
    (f := fun a : unitInterval => Θ (a, 1))
    (g := fun a => α (b + L * a))
    (hΘ.1.comp (continuous_id.prodMk continuous_const))
    (hα.1.comp (by fun_prop)) (fun a => by rw [hΘ.2, hdiag, hα.2]) 0 1
  have hshift := angle_period_shift hα h.deriv_periodic b
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, add_zero] at hd
  refine ⟨fun a => Θ (a, 0), ⟨hΘ.1.comp (continuous_id.prodMk continuous_const), ?_⟩, ?_⟩
  · intro a
    simpa [H] using hΘ.2 (a, 0)
  · linarith

private theorem slitPlane_of_re_zero {w : ℂ} (hr : w.re = 0) (hn : w ≠ 0) :
    w ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.2
  exact Or.inr fun hi => hn (Complex.ext (by simpa using hr) (by simpa using hi))

private theorem closest_orthogonal {z : ℝ → ℂ} (hz : Differentiable ℝ z) {p : ℂ}
    {b : ℝ} (hb : ∀ t, ‖z b - p‖ ≤ ‖z t - p‖) :
    (deriv z b * star (z b - p)).re = 0 := by
  have hm : IsLocalMin (fun t => ‖z t - p‖ ^ 2) b := by
    apply IsMinOn.isLocalMin (s := univ) _ univ_mem
    intro t _
    exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2
  have hd := (((hz b).hasDerivAt).sub_const p).norm_sq
  have he := hd.deriv.symm.trans hm.deriv_eq_zero
  change 2 * @inner ℝ ℂ _ (z b - p) (deriv z b) = 0 at he
  change 2 * (deriv z b * star (z b - p)).re = 0 at he
  linarith

private theorem closest_chord_quotient {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L)
    {p : ℂ} (hp : ∀ t, z t ≠ p) {b : ℝ} (hb : ∀ t, ‖z b - p‖ ≤ ‖z t - p‖)
    (a : unitInterval) :
    (z (b + L * a) - p) / chord z L b (b + L * a) ∈ Complex.slitPlane := by
  have hq : z b - p ≠ 0 := sub_ne_zero.mpr (hp b)
  have hd := h.vel_ne b
  have hro : ((z b - p) / deriv z b).re = 0 := by
    have he := closest_orthogonal h.diff hb
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at he
    rw [Complex.div_re, ← add_div]
    have H : (z b - p).re * (deriv z b).re + (z b - p).im * (deriv z b).im = 0 := by
      linear_combination he
    rw [H, zero_div]
  have hsl : (z b - p) / deriv z b ∈ Complex.slitPlane :=
    slitPlane_of_re_zero hro (div_ne_zero hq hd)
  rcases a.2.1.eq_or_lt with ha | ha
  · have : a = 0 := Subtype.ext ha.symm
    subst a
    simpa [(chord_ends h.diff h.vel_cont h.pos h.periodic b).1] using hsl
  rcases a.2.2.eq_or_lt with ha' | ha'
  · have : a = 1 := Subtype.ext ha'
    subst a
    simp only [Set.Icc.coe_one, mul_one, (chord_ends h.diff h.vel_cont h.pos h.periodic b).2,
      h.periodic b, h.deriv_periodic b, div_neg]
    exact slitPlane_of_re_zero (by rw [Complex.neg_re, hro, neg_zero])
      (neg_ne_zero.2 (div_ne_zero hq hd))
  let t : ℝ := b + L * a
  have ht : b < t := by dsimp [t]; linarith [mul_pos h.pos ha]
  have ht' : t < b + L := by dsimp [t]; linarith [mul_lt_mul_of_pos_left ha' h.pos]
  obtain ⟨k, hk, he⟩ := chord_eq_pos_smul h.diff h.vel_cont h.periodic ht ht'
  let v := z t - z b
  have hv : v ≠ 0 := sub_ne_zero.mpr (h.simple b t ht ht').symm
  have hs : chord z L b t ≠ 0 := h.chord_ne ht.le ht'.le
  let u := (z t - p) / chord z L b t
  change u ∈ Complex.slitPlane
  by_contra hneg
  have hn := not_or.mp (Complex.mem_slitPlane_iff.not.mp hneg)
  let r : ℝ := u.re * k
  have hr : r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn.1) hk.le
  have hreal : (u.re : ℂ) = u := Complex.ext (by simp) (by simpa using (not_not.mp hn.2).symm)
  have hw : z t - p = r • v := by
    have hh := (div_mul_cancel₀ (z t - p) hs).symm
    rw [← show u = (z t - p) / chord z L b t from rfl, ← hreal, he] at hh
    simpa only [r, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using hh
  have hb' : z b - p = (r - 1) • v := by
    rw [sub_smul, one_smul, ← hw]
    dsimp [v]
    abel
  have hmin := hb t
  rw [hb', hw, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos hr, abs_of_nonpos (by linarith : r - 1 ≤ 0)] at hmin
  linarith [norm_pos_iff.2 hv]

private theorem RegularLoop.point_angle {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L)
    {α : ℝ → ℝ} (hα : Angle (deriv z) α) {p : ℂ} (hp : ∀ t, z t ≠ p)
    {φ : ℝ → ℝ} (hφ : Angle (fun t => z t - p) φ) :
    φ L - φ 0 = (α L - α 0) / 2 + Real.pi ∨
    φ L - φ 0 = (α L - α 0) / 2 - Real.pi := by
  obtain ⟨b, _, hb⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h.pos.le)
    ((h.diff.continuous.sub continuous_const).norm).continuousOn
    (f := fun t => ‖z t - p‖)
  have hmin (t : ℝ) : ‖z b - p‖ ≤ ‖z t - p‖ := by
    obtain ⟨s, hs, ht⟩ := h.periodic.exists_mem_Ico₀ h.pos t
    rw [ht]
    exact hb (Ico_subset_Icc_self hs)
  obtain ⟨θ, hθ, hθend⟩ := h.chord_angle hα b
  let u : unitInterval → ℂ := fun a => (z (b + L * a) - p) / chord z L b (b + L * a)
  have hc (a : unitInterval) : chord z L b (b + L * a) ≠ 0 := h.chord_ne
    (by linarith [mul_nonneg h.pos.le a.2.1])
    (by linarith [mul_le_mul_of_nonneg_left a.2.2 h.pos.le])
  have hu (a : unitInterval) : u a ∈ Complex.slitPlane := closest_chord_quotient h hp hmin a
  have huc : Continuous u := by
    have hcc := continuous_averageVelocity h.vel_cont
    apply Continuous.div ((h.diff.continuous.comp (by fun_prop)).sub continuous_const) _ hc
    exact
      (hcc.comp (by fun_prop : Continuous fun a : unitInterval => (b, b + L * (a : ℝ)))).sub
      (hcc.comp (by fun_prop : Continuous fun a : unitInterval => (b + L * (a : ℝ), b + L)))
  have harg : Continuous (Complex.arg ∘ u) :=
    continuous_iff_continuousAt.2 fun a => (Complex.continuousAt_arg (hu a)).comp huc.continuousAt
  have hh := equal_angle_changes
    (f := fun a : unitInterval => φ (b + L * a))
    (g := fun a => Complex.arg (u a) + θ a)
    (hφ.1.comp (by fun_prop)) (harg.add hθ.1) (fun a => by
      rw [Circle.exp_add, hφ.2, hθ.2, direction_arg (Complex.slitPlane_ne_zero (hu a)),
        ← direction_mul (Complex.slitPlane_ne_zero (hu a)) (hc a)]
      dsimp [u]
      rw [div_mul_cancel₀ _ (hc a)]) 0 1
  have hshift := angle_period_shift hφ (L := L) (fun t => by
    change z (t + L) - p = z t - p
    rw [h.periodic t]) b
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_one, mul_zero, add_zero] at hh
  have hneg : u 1 = -u 0 := by
    simp [u, (chord_ends h.diff h.vel_cont h.pos h.periodic b).1,
      (chord_ends h.diff h.vel_cont h.pos h.periodic b).2, h.periodic b, h.deriv_periodic b,
      div_neg]
  have hne : (u 0).im ≠ 0 := by
    intro he
    have hl := (Complex.mem_slitPlane_iff.mp (hu 0)).resolve_right (not_not.mpr he)
    have hr := Complex.mem_slitPlane_iff.mp (hu 1)
    rw [hneg, Complex.neg_re, Complex.neg_im, he, neg_zero] at hr
    exact (not_lt_of_ge hl.le) (by simpa using hr)
  rcases lt_or_gt_of_ne hne with hn | hn
  · have he := Complex.arg_neg_eq_arg_add_pi_of_im_neg hn
    rw [hneg, he] at hh
    left
    linarith
  · have he := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hn
    rw [hneg, he] at hh
    right
    linarith

private theorem RegularLoop.tangent_angle {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L)
    {α : ℝ → ℝ} (hα : Angle (deriv z) α) :
    α L - α 0 ≠ 0 ∧ ∀ p, (∀ t, z t ≠ p) → ∀ φ, Angle (fun t => z t - p) φ →
      φ L - φ 0 = 0 ∨ φ L - φ 0 = α L - α 0 := by
  have hm := compact_periodic_range h.diff.continuous h.pos h.periodic
  obtain ⟨w, _, hw⟩ := hm.exists_isMaxOn (range_nonempty z) Complex.continuous_re.continuousOn
  let p : ℂ := (w.re + 1 : ℝ)
  have hpos (t : ℝ) : 0 < (p - z t).re := by
    have hi := hw (mem_range_self t)
    change (z t).re ≤ w.re at hi
    change 0 < w.re + 1 - (z t).re
    linarith
  have hp (t : ℝ) : z t ≠ p := by
    intro he
    simpa [he] using hpos t
  let φ : ℝ → ℝ := fun t => Complex.arg (p - z t) + Real.pi
  have hφ : Angle (fun t => z t - p) φ := by
    refine ⟨(continuous_iff_continuousAt.2 fun t => ?_).add continuous_const, fun t => ?_⟩
    · exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hpos t)))).comp
        (f := fun s => p - z s) (continuous_const.sub h.diff.continuous).continuousAt
    · rw [Circle.exp_add, exp_pi_eq_neg_one, mul_neg_one,
        direction_arg (sub_ne_zero.mpr (hp t).symm),
        ← direction_neg (sub_ne_zero.mpr (hp t).symm), neg_sub]
  have hφend : φ L - φ 0 = 0 := by
    dsimp [φ]
    rw [h.periodic.eq, sub_self]
  have hrot := h.point_angle hα hp hφ
  rw [hφend] at hrot
  refine ⟨?_, fun q hq ψ hψ => ?_⟩
  · rcases hrot with hrot | hrot <;> linarith [Real.pi_pos]
  · rcases hrot with hrot | hrot <;> rcases h.point_angle hα hq hψ with hs | hs <;>
      first | (left; linarith) | (right; linarith)


/-- An orientation-reversing derivative in its complex-linear and conjugate-linear parts. -/
private def ReversingAt (F : ℂ → ℂ) (p : ℂ) : Prop :=
  ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt F D p ∧
    ∃ a b : ℂ, ‖a‖ < ‖b‖ ∧ ∀ v, D v = a * v + b * star v

private theorem reversingAt_of_det_neg {F : ℂ → ℂ} {p : ℂ} (hF : DifferentiableAt ℝ F p)
    (hdet : (fderiv ℝ F p).toLinearMap.det < 0) : ReversingAt F p := by
  let D := fderiv ℝ F p
  let x := D 1
  let y := D Complex.I
  let a := (x - Complex.I * y) / 2
  let b := (x + Complex.I * y) / 2
  have hdet' : x.re * y.im - y.re * x.im < 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hdet
    simpa [D, x, y, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
      using hdet
  refine ⟨D, hF.hasFDerivAt, a, b, ?_, fun v => ?_⟩
  · have hsq : ‖a‖ ^ 2 - ‖b‖ ^ 2 = x.re * y.im - y.re * x.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [a, b, Complex.normSq_apply, Complex.normSq_ofNat,
        Complex.mul_re, Complex.mul_im]
      ring
    by_contra! h
    have hc := pow_le_pow_left₀ (norm_nonneg b) h 2
    linarith
  · have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul]
    calc D v = v.re • x + v.im • y := by conv_lhs => rw [hv, map_add, map_smul, map_smul]
         _ = a * v + b * star v := by
          apply Complex.ext <;>
            simp [a, b, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

private theorem ReversingAt.quotient_estimate {F : ℂ → ℂ} {p : ℂ} (h : ReversingAt F p)
    (hp : F p = 0) :
    ∃ b : ℂ, ∃ r : ℝ, 0 ≤ r ∧ r < ‖b‖ ∧
      ∀ᶠ x in 𝓝[≠] p, ‖F x / star (x - p) - b‖ ≤ r := by
  obtain ⟨D, hD, a, b, hab, hval⟩ := h
  let δ := (‖b‖ - ‖a‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨b, ‖a‖ + δ, by positivity, by dsimp [δ]; linarith, ?_⟩
  filter_upwards [hD.isLittleO.def hδ |>.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with x hx hx'
  have hn : x - p ≠ 0 := sub_ne_zero.mpr hx'
  have hs : star (x - p) ≠ 0 := star_ne_zero.mpr hn
  let q : ℂ := F x - D (x - p)
  have he : F x / star (x - p) - b = q / star (x - p) + a * ((x - p) / star (x - p)) := by
    have hq : D (x - p) / star (x - p) = a * ((x - p) / star (x - p)) + b := by
      rw [hval, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hs]
    change _ = (F x - D (x - p)) / star (x - p) + _
    rw [sub_div, hq]
    ring
  have hnorm : ‖star (x - p)‖ = ‖x - p‖ := Complex.norm_conj _
  have hq : ‖q / star (x - p)‖ ≤ δ := by
    rw [norm_div, hnorm, div_le_iff₀ (norm_pos_iff.2 hn)]
    simpa [hp, q] using hx
  have ha : ‖a * ((x - p) / star (x - p))‖ = ‖a‖ := by
    rw [norm_mul, norm_div, hnorm, div_self (norm_ne_zero_iff.2 hn), mul_one]
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

private theorem ReversingAt.eventually_ne_zero {F : ℂ → ℂ} {p : ℂ} (h : ReversingAt F p)
    (hp : F p = 0) : ∀ᶠ x in 𝓝[≠] p, F x ≠ 0 := by
  obtain ⟨b, r, _, hr, hq⟩ := h.quotient_estimate hp
  filter_upwards [hq] with x hx hz
  exact hr.not_ge (by simpa [hz] using hx)

private theorem compact_zeros_finite {F : ℂ → ℂ} (hF : Continuous F)
    {K : Set ℂ} (hK : IsCompact K) (hr : ∀ p ∈ K, F p = 0 → ReversingAt F p) :
    (K ∩ {p | F p = 0}).Finite := by
  apply (hK.inter_right (isClosed_eq hF continuous_const)).finite
  refine isDiscrete_iff_nhdsNE.2 fun p hp => ?_
  rw [Filter.inf_principal_eq_bot]
  exact ((hr p hp.1 hp.2).eventually_ne_zero hp.2).mono fun _ hn hh => hn hh.2

private theorem direction_star {z : ℂ} (hz : z ≠ 0) :
    direction (star z) = (direction z)⁻¹ := by
  apply Subtype.ext
  rw [coe_direction (star_ne_zero.mpr hz), Circle.coe_inv_eq_conj, coe_direction hz]
  simp

/-- Divide out a conjugate-linear zero. Near the zero the quotient lies in a disk
avoiding zero, so it can be interpolated to the center of that disk. -/
private theorem remove_zero {F : ℂ → ℂ} (hF : Continuous F) {K C : Set ℂ}
    (hC : IsClosed C) {p : ℂ} (hpC : p ∉ C) (hp : F p = 0)
    (hrev : ReversingAt F p) (hr : ∀ x ∈ K, F x = 0 → ReversingAt F x) :
    ∃ G : ℂ → ℂ, Continuous G ∧
      (∀ x ∈ C, F x = G x * star (x - p)) ∧
      (∀ x, G x = 0 ↔ F x = 0 ∧ x ≠ p) ∧
      (∀ x ∈ K, G x = 0 → ReversingAt G x) := by
  obtain ⟨b, r, hr₀, hrb, hB⟩ := hrev.quotient_estimate hp
  have hb : b ≠ 0 := norm_pos_iff.mp (hr₀.trans_lt hrb)
  rw [eventually_nhdsWithin_iff] at hB
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hB.and (show ∀ᶠ x in 𝓝 p, x ∈ Cᶜ from hC.isOpen_compl.mem_nhds hpC))
  let Q : ℂ → ℂ := fun x => F x / star (x - p)
  let a : ℂ → ℝ := fun x => min 1 (max 0 (4 * dist x p / ε - 1))
  let G : ℂ → ℂ := fun x => b + a x • (Q x - b)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have ha0 (x : ℂ) : 0 ≤ a x := le_min zero_le_one (le_max_left _ _)
  have ha1 (x : ℂ) : a x ≤ 1 := min_le_left _ _
  have ha_eq (x : ℂ) (hx : ε / 2 ≤ dist x p) : a x = 1 := by
    dsimp [a]
    have h : 1 ≤ 4 * dist x p / ε - 1 := by
      have hh : 2 ≤ 4 * dist x p / ε := (le_div_iff₀ hε).2 (by linarith)
      linarith
    rw [min_eq_left (h.trans (le_max_right _ _))]
  have hG_eq (x : ℂ) (hx : ε / 2 ≤ dist x p) : G x = Q x := by
    simp [G, ha_eq x hx]
  have hG_near (x : ℂ) (hx : dist x p < ε / 4) : G x = b := by
    have h : 4 * dist x p / ε < 1 := (div_lt_iff₀ hε).2 (by linarith)
    have he : a x = 0 := by
      simp [a, max_eq_left (by linarith : 4 * dist x p / ε - 1 ≤ 0)]
    simp [G, he]
  have hGc : Continuous G := by
    apply continuous_iff_continuousAt.2
    intro x
    rcases eq_or_ne x p with rfl | hx
    · refine (continuousAt_const (y := b)).congr ?_
      have he : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x (ε / 4) :=
        Metric.ball_mem_nhds x (by positivity)
      exact he.mono fun y hy => (hG_near y hy).symm
    · have hc : ContinuousAt Q x := hF.continuousAt.div
        (by dsimp [Q]; fun_prop) (star_ne_zero.mpr (sub_ne_zero.mpr hx))
      exact continuousAt_const.add (ha.continuousAt.smul (hc.sub continuousAt_const))
  have hG_local (x : ℂ) (hx : dist x p < ε) : G x ≠ 0 := by
    rcases eq_or_ne x p with rfl | hxp
    · exact (hG_near x (by simpa using (show 0 < ε / 4 by positivity))).trans_ne hb
    · have hq : ‖Q x - b‖ ≤ r := (hε' x hx).1 hxp
      have hg : ‖G x - b‖ ≤ r := by
        rw [show G x - b = a x • (Q x - b) by dsimp [G]; abel, norm_smul,
          Real.norm_of_nonneg (ha0 x)]
        exact (mul_le_mul_of_nonneg_left hq (ha0 x)).trans
          (by simpa using (mul_le_mul_of_nonneg_right (ha1 x) hr₀))
      intro he
      exact hrb.not_ge (by simpa [he] using hg)
  have hF_local (x : ℂ) (hx : dist x p < ε) (hxp : x ≠ p) : F x ≠ 0 := by
    intro hz
    have hh := (hε' x hx).1 hxp
    exact hrb.not_ge (by simpa [hz] using hh)
  have hzeros (x : ℂ) : G x = 0 ↔ F x = 0 ∧ x ≠ p := by
    by_cases hx : dist x p < ε
    · exact iff_of_false (hG_local x hx) (fun hh => hF_local x hx hh.2 hh.1)
    · have hxp : x ≠ p := by rintro rfl; simp [hε] at hx
      rw [hG_eq x (by linarith), and_iff_left hxp]
      exact ⟨fun hz => (div_eq_zero_iff.mp hz).resolve_right
          (star_ne_zero.mpr (sub_ne_zero.mpr hxp)), fun hz => by simp [Q, hz]⟩
  refine ⟨G, hGc, fun x hx => ?_, hzeros, fun x hx hg => ?_⟩
  · have hd : ε ≤ dist x p := le_of_not_gt fun h => (hε' x h).2 hx
    have hxp : x ≠ p := by rintro rfl; simp at hd; linarith
    rw [hG_eq x (by linarith)]
    exact (div_mul_cancel₀ _ (star_ne_zero.mpr (sub_ne_zero.mpr hxp))).symm
  · obtain ⟨hf, hxne⟩ := (hzeros x).1 hg
    obtain ⟨D, hD, c, d, hcd, hval⟩ := hr x hx hf
    have hx' : ε ≤ dist x p := le_of_not_gt fun hh => hG_local x hh hg
    have hn : star (x - p) ≠ 0 := star_ne_zero.mpr (sub_ne_zero.mpr hxne)
    let w := (star (x - p))⁻¹
    have hw : w ≠ 0 := inv_ne_zero hn
    have hd : HasFDerivAt (fun y => star (y - p)) Complex.conjCLE.toContinuousLinearMap x := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq,
        Complex.conjCLE_apply, Complex.star_def] using
        Complex.conjCLE.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    have hQ : HasFDerivAt Q (w • D) x := by
      have hi := (hasFDerivAt_inv' (𝕜 := ℝ) hn).comp x hd
      simpa only [Q, div_eq_mul_inv, hf, w, Function.comp_def,
        zero_smul, zero_add, add_zero] using hD.fun_mul hi
    have hclose : G =ᶠ[𝓝 x] Q := by
      have hc : Continuous (fun y : ℂ => dist y p) := continuous_id.dist continuous_const
      have hd' : ∀ᶠ y in 𝓝 x, ε / 2 < dist y p :=
        hc.continuousAt (Ioi_mem_nhds (show ε / 2 < dist x p by linarith))
      exact hd'.mono fun y hy => hG_eq y hy.le
    refine ⟨w • D, hQ.congr_of_eventuallyEq hclose, w * c, w * d, ?_, fun v => ?_⟩
    · simpa [norm_mul] using mul_lt_mul_of_pos_left hcd (norm_pos_iff.2 hw)
    · change w * D v = _
      rw [hval]
      ring

private theorem angle_cancel {z : ℝ → ℂ} {L : ℝ} (h : RegularLoop z L)
    {α : ℝ → ℝ} (hα : Angle (deriv z) α) {K : Set ℂ} (hK : Convex ℝ K)
    (hzK : ∀ t, z t ∈ K) {F : ℂ → ℂ} (hF : Continuous F)
    (hn : ∀ t, F (z t) ≠ 0) (hr : ∀ p ∈ K, F p = 0 → ReversingAt F p)
    {φ : ℝ → ℝ} (hφ : Angle (F ∘ z) φ)
    (hfin : (K ∩ {p | F p = 0}).Finite) :
    ∃ k : ℕ, φ L - φ 0 = -(k : ℝ) * (α L - α 0) := by
  classical
  generalize hS : K ∩ {p | F p = 0} = S at hfin
  induction S, hfin using Set.Finite.induction_on generalizing F φ with
  | empty =>
    let _ : ContractibleSpace K := hK.contractibleSpace ⟨z 0, hzK 0⟩
    let _ : LocallyPathConnectedSpace K := hK.locallyPathConnectedSpace
    obtain ⟨ψ, hψ⟩ := exists_angle (⟨z 0, hzK 0⟩ : K) (hF.comp continuous_subtype_val)
      (fun x hx => show (x : ℂ) ∈ (∅ : Set ℂ) from hS ▸ ⟨x.2, hx⟩)
    let zz : ℝ → K := fun t => ⟨z t, hzK t⟩
    have hzz : Continuous zz := h.diff.continuous.subtype_mk _
    have he := equal_angle_changes hφ.1 (hψ.1.comp hzz)
      (fun t => (hφ.2 t).trans (hψ.2 (zz t)).symm) 0 L
    have hp : zz L = zz 0 := Subtype.ext h.periodic.eq
    refine ⟨0, ?_⟩
    simpa [Function.comp_apply, hp] using he
  | @insert p S hp hSfin ih =>
    have hmem : p ∈ K ∩ {p | F p = 0} := by rw [hS]; exact mem_insert p S
    have hpC : p ∉ range z := fun ⟨t, ht⟩ => hn t (ht ▸ hmem.2)
    have hp' (t : ℝ) : z t ≠ p := fun he => hpC ⟨t, he⟩
    have hcompact := compact_periodic_range h.diff.continuous h.pos h.periodic
    obtain ⟨G, hG, he, hGzero, hGrev⟩ := remove_zero hF hcompact.isClosed hpC hmem.2
      (hr p hmem.1 hmem.2) hr
    have hSn : K ∩ {p | G p = 0} = S := by
      ext x
      change (x ∈ K ∧ G x = 0) ↔ x ∈ S
      rw [hGzero]
      have h₁ : x = p ∨ x ∈ S ↔ x ∈ K ∧ F x = 0 := by
        rw [← mem_insert_iff, ← hS]
        exact Iff.rfl
      constructor
      · rintro ⟨hx, hfx, hxp⟩
        exact ((h₁.2 ⟨hx, hfx⟩).resolve_left hxp)
      · intro hx
        obtain ⟨hxK, hfx⟩ := h₁.1 (Or.inr hx)
        exact ⟨hxK, hfx, fun e => hp (e ▸ hx)⟩
    have hGn (t : ℝ) : G (z t) ≠ 0 := fun hz => hn t ((hGzero _).1 hz).1
    obtain ⟨ψ, hψ⟩ := exists_angle 0 (hG.comp h.diff.continuous) hGn
    obtain ⟨θ, hθ⟩ := exists_angle 0 (h.diff.continuous.sub continuous_const)
      (fun t => sub_ne_zero.mpr (hp' t))
    obtain ⟨k, hk⟩ := ih hG hGn hGrev hψ hSn
    have hturn := (h.tangent_angle hα).2 p hp' θ hθ
    have hdiff := equal_angle_changes hφ.1 (hψ.1.sub hθ.1) (fun t => by
      change Circle.exp (φ t) = Circle.exp (ψ t - θ t)
      rw [hφ.2, Circle.exp_sub, hψ.2, hθ.2]
      change direction (F (z t)) = _
      have hsub := sub_ne_zero.mpr (hp' t)
      rw [he _ (mem_range_self t), direction_mul (hGn t) (star_ne_zero.mpr hsub),
        direction_star hsub, div_eq_mul_inv]
      rfl) 0 L
    change φ L - φ 0 = (ψ L - θ L) - (ψ 0 - θ 0) at hdiff
    rcases hturn with he₀ | he₁
    · exact ⟨k, by linarith⟩
    · refine ⟨k + 1, ?_⟩
      push_cast
      linarith

private theorem planar_no_periodic {F : ℂ → ℂ} (hF : ContDiff ℝ 1 F) {z : ℝ → ℂ}
    (hz : IsIntegralCurve z (fun _ x => F x)) (hne : ∃ t, z t ≠ z 0)
    {T : ℝ} (hT : 0 < T) (hper : Periodic z T)
    {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K) (hzk : ∀ t, z t ∈ K)
    (hdet : ∀ p ∈ K, F p = 0 → (fderiv ℝ F p).toLinearMap.det < 0) : False := by
  obtain ⟨L, hL, hp, hs⟩ := exists_simple_period hF hz hne hT hper
  have hvel : deriv z = F ∘ z := funext fun t => (hz t).deriv
  have hn := periodic_field_ne_zero hF hz hne
  have hv : Continuous (deriv z) := hvel ▸ hF.continuous.comp hz.continuous
  have hloop : RegularLoop z L :=
    ⟨hL, fun t => (hz t).differentiableAt, hv, by simpa [hvel] using hn, hp, hs⟩
  obtain ⟨α, hα⟩ := exists_angle 0 hv hloop.vel_ne
  have hr p (hpK : p ∈ K) (hpF : F p = 0) : ReversingAt F p :=
    reversingAt_of_det_neg (hF.differentiable one_ne_zero p) (hdet p hpK hpF)
  obtain ⟨k, hk⟩ := angle_cancel hloop hα hconv hzk hF.continuous hn hr
    (hvel ▸ hα) (compact_zeros_finite hF.continuous hK hr)
  have hh : (1 + (k : ℝ)) * (α L - α 0) = 0 := by linear_combination hk
  exact (hloop.tangent_angle hα).1 ((mul_eq_zero.mp hh).resolve_left (by positivity))


private theorem field_fderiv_mem {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (κ : Fin m → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (N.massActionField κ) x v ∈ N.stoichiometricSubspace := by
  let S := N.stoichiometricSubspace
  let _ : IsClosed (S : Set (Fin n → ℝ)) := S.isClosed_of_finiteDimensional
  have hd := (S.mkQL.hasFDerivAt (x := N.massActionField κ x)).comp x
    (((field_contDiff N κ).differentiable one_ne_zero x).hasFDerivAt)
  have hQ : S.mkQL ∘ N.massActionField κ = fun _ => 0 := by
    funext y
    exact (Submodule.Quotient.mk_eq_zero S).mpr (field_mem N κ y)
  rw [hQ] at hd
  have he := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) ⧸ S) => L v)
    (hd.unique (hasFDerivAt_const (c := (0 : (Fin n → ℝ) ⧸ S)) x))
  exact (Submodule.Quotient.mk_eq_zero S).mp he

/-- **Saddles rule out periodic orbits in rank-two mass-action networks.** Let `N` be a
mass-action network with nonnegative-integer source and product complexes, any number of
reactions, a stoichiometric subspace of dimension two, no trivial species (every row of the
stoichiometric matrix is nonzero) and positive rate constants `κ`. If the reduced Jacobian
determinant is negative at every positive equilibrium, so that every positive equilibrium is a
saddle, then the system has no periodic orbit in the closed nonnegative orthant.

Source: M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic
mass-action systems", Studies in Applied Mathematics (2024), Section 3.1,
https://doi.org/10.1111/sapm.12639. -/
public theorem rankTwo_saddles_noNonnegPeriodicOrbit :
    ∀ (n m : ℕ) (N : ReactionNetwork (Fin n) (Fin m)) (κ : Fin m → ℝ),
      Module.finrank ℝ N.stoichiometricSubspace = 2 →
      (∀ i, ∃ j, stoichMatrix N i j ≠ 0) →
      (∀ j, 0 < κ j) →
      (∀ (xbar : Fin n → ℝ),
        (∀ i, 0 < xbar i) →
        N.massActionField κ xbar = 0 →
        DifferentiableAt ℝ (N.massActionField κ) xbar →
        reducedJacobianDet N κ xbar < 0) →
      ¬ HasNonnegPeriodicOrbit (N.massActionField κ)
    := by
  intro n m N κ hr hrow hκ hs ⟨T, γ, hT, hγ, hper, hne, hn⟩
  classical
  have hpos := periodic_positive N κ hr hrow hκ hγ hT hper hne hn
  let S := N.stoichiometricSubspace
  obtain ⟨e₀⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank ℝ S = Module.finrank ℝ ℂ from hr.trans Complex.finrank_real_complex.symm)
  let e := e₀.toContinuousLinearEquiv
  obtain ⟨R, hR⟩ := S.exists_isCompl
  let P := (S.projectionOnto R hR).toContinuousLinearMap
  let I := S.subtypeL.comp e.symm.toContinuousLinearMap
  let J := e.toContinuousLinearMap.comp P
  have hPJ (v : S) : P v = v := S.projectionOnto_apply_left hR v
  have hIJ (v : Fin n → ℝ) (hv : v ∈ S) : I (J v) = v := by
    change ((e.symm (e (P v)) : S) : Fin n → ℝ) = v
    rw [e.symm_apply_apply, show P v = ⟨v, hv⟩ from hPJ ⟨v, hv⟩]
  let g : ℂ → Fin n → ℝ := fun v => γ 0 + I v
  let F : ℂ → ℂ := fun v => J (N.massActionField κ (g v))
  let z : ℝ → ℂ := fun t => J (γ t - γ 0)
  have hg (t : ℝ) : g (z t) = γ t := by
    change γ 0 + I (J (γ t - γ 0)) = γ t
    rw [hIJ _ (displacement_mem S hγ (fun t => field_mem N κ (γ t)) t)]
    abel
  have hgc : ContDiff ℝ 1 g := contDiff_const.add I.contDiff
  have hF : ContDiff ℝ 1 F := J.contDiff.comp ((field_contDiff N κ).comp hgc)
  have hz : IsIntegralCurve z (fun _ x => F x) := by
    intro t
    have hd := J.hasFDerivAt.comp_hasDerivAt t ((hγ t).sub_const (γ 0))
    change HasDerivAt z (F (z t)) t
    change HasDerivAt z (J (N.massActionField κ (g (z t)))) t
    rw [hg t]
    exact hd
  have hperz : Periodic z T := fun t => by simp [z, hper t]
  have hnez : ∃ t, z t ≠ z 0 := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, fun he => ht ((hg t).symm.trans ((congrArg g he).trans (hg 0)))⟩
  have hc := compact_periodic_range hz.continuous hT hperz
  let K := closedConvexHull ℝ (range z)
  have hconv : Convex ℝ K := convex_closedConvexHull
  have hzk (t : ℝ) : z t ∈ K := subset_closedConvexHull (mem_range_self t)
  obtain ⟨r, hball⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
    isClosed_closedConvexHull
    (closedConvexHull_min hball (convex_closedBall _ _) Metric.isClosed_closedBall)
  have hpositive (v : ℂ) (hv : v ∈ K) (i : Fin n) : 0 < g v i := by
    let L : ℂ →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp I
    have hgi : Continuous (fun w => g w i) :=
      (continuous_apply i).comp hgc.continuous
    obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn (range_nonempty z) hgi.continuousOn
    have hwi : 0 < g w i := by
      obtain ⟨t, rfl⟩ := hw
      rw [hg t]
      exact hpos t i
    have hsub : K ⊆ {u | g w i ≤ g u i} := by
      apply closedConvexHull_min hmin
      · have he : {u | g w i ≤ g u i} = L ⁻¹' Ici (g w i - γ 0 i) := by
          ext u
          change g w i ≤ γ 0 i + I u i ↔ g w i - γ 0 i ≤ I u i
          constructor <;> intro h <;> linarith
        rw [he]
        exact (convex_Ici _).linear_preimage L.toLinearMap
      · exact isClosed_le continuous_const hgi
    exact hwi.trans_le (hsub hv)
  apply planar_no_periodic hF hz hnez hT hperz hK hconv hzk
  intro u hu hFu
  let x := g u
  have hfx : N.massActionField κ x = 0 := by
    rw [← hIJ _ (field_mem N κ x)]
    change I (F u) = 0
    rw [hFu, map_zero]
  have hdf := (field_contDiff N κ).differentiable one_ne_zero x
  have hD := hs x (hpositive u hu) hfx hdf
  let D := fderiv ℝ (N.massActionField κ) x
  have hmap : ∀ v ∈ S, D v ∈ S := fun v _ => field_fderiv_mem N κ x v
  let E := LinearMap.codRestrict S (D.toLinearMap.comp S.subtype) (fun v => hmap _ v.2)
  have hE : E.det < 0 := by
    unfold reducedJacobianDet at hD
    have hmap' : ∀ v ∈ N.stoichiometricSubspace,
        (fderiv ℝ (N.massActionField κ) x).toLinearMap v ∈ N.stoichiometricSubspace := hmap
    rw [dite_eq_left hmap'] at hD
    exact hD
  have hgd : HasFDerivAt g I u := by simpa [g] using I.hasFDerivAt.const_add (γ 0)
  have hd : HasFDerivAt (N.massActionField κ) D (g u) := hdf.hasFDerivAt
  have hd' : HasFDerivAt F (J.comp (D.comp I)) u :=
    (J.hasFDerivAt (x := N.massActionField κ (g u))).comp u (hd.comp u hgd)
  have hFD := hd'.fderiv
  rw [hFD]
  have hconj : (J.comp (D.comp I)).toLinearMap = e₀.conj E := by
    ext v
    change e (P (D (I v))) = e (E (e.symm v))
    rw [show P (D (I v)) = E (e.symm v) from hPJ (E (e.symm v))]
  rw [hconj]
  change LinearMap.det (e₀.toLinearMap.comp (E.comp e₀.symm.toLinearMap)) < 0
  exact (LinearMap.det_conj E e₀).trans_lt hE

end WantedExt.Biology.ThreeReactionJacobianOrientationWanted
