/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.MultistationarityDegreeCriterion
import Domains.Biology.GlobalDeterminantCriterion.Euclidean
import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanPair.FlowHomotopy
import MathlibExt.LinearAlgebra.Basis.OrientationPath

/-!
# Uniqueness from the determinant signs at equilibria

For an admissible, dissipative reaction system with row-reduced conservation matrix, fix a class
with a positive point and no boundary equilibria. If the augmented Jacobian determinant has sign
`(-1)^rank(N)` at each positive equilibrium in this class, the class has exactly one equilibrium,
and it is nondegenerate.

## References

* [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
  multistationarity* (Theorem 1 (A′); Supporting Information,
  Theorem 4)][conradi2017multistationarity]
-/

noncomputable section

open Set Filter Topology Metric MathlibExt.AlgebraicTopology.EuclideanPair

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ}

-- Passing to Euclidean coordinates conjugates the derivative by `eucl piv`.
private theorem det_fderiv_FV {G : ReactionSystem n ℓ} (hG : G.Admissible)
    {W : Matrix (Fin d) (Fin n) ℝ} {piv : Fin d → Fin n} (hW : IsRowReducedConservation G.N W piv)
    (c : Fin d → ℝ) (v : ClassSpace piv) :
    (fderiv ℝ (FV G W piv c) v).det = (G.M W piv (xOf W piv c v)).det := by
  classical
  let e := eucl piv
  let L := fderiv ℝ (classField G W piv c) (e v)
  have hf := (ReactionSystem.contDiff_f hG).differentiable one_ne_zero (xOf W piv c v)
  have hL : HasFDerivAt (classField G W piv c) L (e v) :=
    (hasFDerivAt_classField hf).differentiableAt.hasFDerivAt
  have h := e.symm.hasFDerivAt.comp v (hL.comp v e.hasFDerivAt)
  change (fderiv ℝ (e.symm ∘ classField G W piv c ∘ e) v).det = _
  rw [h.fderiv]
  calc
    _ = L.det := LinearMap.det_conj L.toLinearMap e.symm.toLinearEquiv
    _ = (classJac G W piv c (e v)).det := (LinearMap.det_toMatrix' L.toLinearMap).symm
    _ = _ := (det_M_classPoint hW hf).symm

-- Compare the images of an ordered basis, not the Jacobians along a segment of concentrations:
-- the latter can be singular away from equilibria.
private theorem path_of_same_sign {s : ℕ} (A B : EuclideanSpace ℝ (Fin s) →L[ℝ]
    EuclideanSpace ℝ (Fin s)) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hs : SignType.sign A.det = SignType.sign B.det) :
    ∃ γ : C(unitInterval, EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin s)),
      γ 0 = A ∧ γ 1 = B ∧ ∀ t, Function.Injective (γ t) := by
  let b := (EuclideanSpace.basisFun (Fin s) ℝ).toBasis
  let a := A.toLinearMap.equivOfDetNeZero hA
  let c := B.toLinearMap.equivOfDetNeZero hB
  have ho : (b.map a).orientation = (b.map c).orientation := by
    rcases lt_or_gt_of_ne hA with hn | hp
    · have hn' : B.det < 0 := sign_eq_neg_one_iff.mp (hs.symm.trans (sign_neg hn))
      exact ((b.orientation_comp_linearEquiv_eq_neg_iff_det_neg a).2 hn).trans
        ((b.orientation_comp_linearEquiv_eq_neg_iff_det_neg c).2 hn').symm
    · have hp' : 0 < B.det := sign_eq_one_iff.mp (hs.symm.trans (sign_pos hp))
      exact ((b.orientation_comp_linearEquiv_eq_iff_det_pos a).2 hp).trans
        ((b.orientation_comp_linearEquiv_eq_iff_det_pos c).2 hp').symm
  obtain ⟨p, h0, h1, hp⟩ := (Module.Basis.orientation_eq_iff_exists_continuous_family _ _).1 ho
  let γ (t : unitInterval) :=
    ((b.equiv (p t) (Equiv.refl _)).toContinuousLinearEquiv).toContinuousLinearMap
  have evalBasis (t : unitInterval) (i : Fin s) : γ t (b i) = p t i :=
    b.equiv_apply i (p t) (Equiv.refl _)
  have hcont : Continuous γ := by
    apply continuous_clm_apply.mpr
    intro x
    conv => enter [1, t]; rw [← b.sum_repr x, map_sum]
    simp only [map_smul, evalBasis]
    exact continuous_finsetSum _ fun i _ => (hp i).const_smul (b.repr x i)
  refine ⟨⟨γ, hcont⟩, ?_, ?_, fun t => (b.equiv (p t) (Equiv.refl _)).injective⟩
  · apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact (evalBasis 0 i).trans (by rw [h0]; rfl)
  · apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact (evalBasis 1 i).trans (by rw [h1]; rfl)

/-- **Uniqueness criterion** (Conradi, Feliu, Mincheva and Wiuf 2017, Theorem 1 (A′); Supporting
Information, Theorem 4): for
an admissible reaction system (`C¹` rates, nonnegative on the nonnegative orthant, satisfying
condition (22)) with stoichiometric matrix of rank `s`, a row-reduced conservation matrix `W`
with pivots `piv`, and `c` with `P_c^+ ≠ ∅`, if the semiflow is dissipative, there are no boundary
equilibria in `P_c`, and `sign det M(x) = (-1)^s` at every positive equilibrium `x ∈ P_c^+`, then
there is exactly one positive equilibrium in `P_c`, and it is nondegenerate.

Source: Conradi, Feliu, Mincheva and Wiuf (2017), arXiv:1608.03993, Theorem 1 (A′)
(Supporting Information, Theorem 4). -/
public theorem existsUnique_equilibrium (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (c : Fin d → ℝ)
    (hne : (posClassSet W c).Nonempty) (hdiss : G.Dissipative W)
    (hbd : ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    (hsign : ∀ x ∈ posClassSet W c, G.f x = 0 →
      SignType.sign (G.M W piv x).det = (-1) ^ G.N.rank) :
    (∃! x, x ∈ posClassSet W c ∧ G.f x = 0) ∧
      ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x := by
  have hWN : W * G.N = 0 := hW.2.1
  have hdet (x) (hx : x ∈ posClassSet W c) (hf : G.f x = 0) : (G.M W piv x).det ≠ 0 := by
    intro h
    have hs := hsign x hx hf
    rw [h, sign_zero] at hs
    exact pow_ne_zero _ (by decide : (-1 : SignType) ≠ 0) hs.symm
  refine ⟨?_, fun x hx hf => G.nondegenerate_of_det_M_ne_zero hWN x (hdet x hx hf)⟩
  obtain ⟨K, hKc, hK, hdissc⟩ := hdiss c hne
  have hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y := fun x hx => (hdissc x hx).1
  have habs : ∀ x ∈ classSet W c, ∀ᶠ t in atTop, G.flow t x ∈ K := fun x hx =>
    (hdissc x hx).2 _ (G.isTrajectory_flow (hex x hx))
  obtain ⟨x₀, hx₀⟩ := hne
  set p := vOf piv x₀ with hpdef
  have hpU : p ∈ UV W piv c := vOf_mem_UV hW hx₀
  have hpP : p ∈ PV W piv c := UV_subset_PV hpU
  let D : FlowData (classDim piv) :=
    { P := PV W piv c
      Φ := flowV G W piv c
      F := FV G W piv c
      isClosed_P := isClosed_PV
      convex_P := convex_PV
      nonempty_P := ⟨p, hpP⟩
      continuous_F := (contDiff_FV hG).continuous
      continuousOn_Φ := continuousOn_flowV hG hW hex
      mapsTo_Φ := fun t ht v hv => flowV_mem_PV hG hW hex hv ht
      small := fun C hC hCP ε hε => flowV_sub_le hG hW hex hC hCP hε
      tangent := fun q hq ν hν => inner_FV_nonpos hG hW hex hq hν }
  obtain ⟨A, hAc, -, hKA, habsA⟩ := exists_absorbingV hG hW hex habs hK hKc
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, A ⊆ ball p R₀ := hAc.isBounded.subset_ball p
  set R := max R₀ 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hAR : A ⊆ ball p R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  obtain ⟨T₁, hT₁⟩ := habsA (PV W piv c ∩ closedBall p R)
    ((isCompact_closedBall p R).inter_left isClosed_PV) inter_subset_left
  set T := max T₁ 1 with hTdef
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKball : vOf piv '' K ⊆ ball p R := hKA.trans hAR
  have hFK : ∀ u ∈ D.P, D.F u = 0 → u ∈ vOf piv '' K := fun u hu hF =>
    mem_image_of_FV_eq_zero hG hW hex habs hu hF
  have hΦK : ∀ u ∈ D.P, ∀ τ, 0 < τ → D.Φ τ u = u → u ∈ vOf piv '' K := fun u hu τ hτ h =>
    mem_image_of_flowV_eq_self hG hW hex habs hu hτ h
  have hΦT : ∀ u ∈ D.P, dist u p = R → D.Φ T u ∈ ball p R := fun u hu hd =>
    hAR (hT₁ T (le_max_left _ _) u ⟨hu, by rw [mem_closedBall, hd]⟩)
  have hB : MapsTo (D.J0map p hR) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin (classDim piv))))ᶜ := by
    intro v hv h
    obtain ⟨hu, hF⟩ := D.G0_eq_zero h
    have hinner := hKball (hFK _ hu hF)
    rw [mem_ball, dist_ballRet_of_not_mem hR hv] at hinner
    exact lt_irrefl _ hinner
  have hτ : MapsTo (MathlibExt.AlgebraicTopology.EuclideanPair.translate p) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin (classDim piv))))ᶜ := by
    intro v hv h
    apply hv
    rw [show v = p by simpa [sub_eq_zero] using h]
    exact mem_closedBall_self hR.le
  have hJτ := D.Hs_map_G0_eq hpP hR hT hKball hFK hΦK hΦT hB hτ
  -- The zeros are interior by the boundary hypothesis, compact by dissipation, and isolated.
  set Zset := {v | v ∈ PV W piv c ∧ FV G W piv c v = 0} with hZsetdef
  have hZU : Zset ⊆ UV W piv c := by
    intro v hv i
    have hx := mem_classSet_xOf hW hv.1
    have hf : G.f (xOf W piv c v) = 0 := (FV_eq_zero_iff hW hWN v).1 hv.2
    by_contra hneg
    have h0 : xOf W piv c v i = 0 := le_antisymm (not_lt.1 hneg) (hx.1 i)
    exact hbd _ hx ⟨i, h0⟩ hf
  have hZK : Zset ⊆ vOf piv '' K := fun v hv => hFK v hv.1 hv.2
  have hZclosed : IsClosed Zset :=
    isClosed_PV.inter (isClosed_eq (contDiff_FV hG).continuous continuous_const)
  have hZcpt : IsCompact Zset := (hK.image continuous_vOf).of_isClosed_subset hZclosed hZK
  have hderiv : ∀ z ∈ Zset, HasFDerivAt (FV G W piv c) (fderiv ℝ (FV G W piv c) z) z :=
    fun z _ => ((contDiff_FV hG).differentiable one_ne_zero z).hasFDerivAt
  have hsignZ (z) (hz : z ∈ Zset) :
      SignType.sign (fderiv ℝ (FV G W piv c) z).det = (-1) ^ G.N.rank := by
    rw [det_fderiv_FV hG hW]
    exact hsign _ (mem_posClassSet_xOf hW (hZU hz)) ((FV_eq_zero_iff hW hWN z).1 hz.2)
  have hdetZ (z) (hz : z ∈ Zset) : (fderiv ℝ (FV G W piv c) z).det ≠ 0 := by
    rw [det_fderiv_FV hG hW]
    exact hdet _ (mem_posClassSet_xOf hW (hZU hz)) ((FV_eq_zero_iff hW hWN z).1 hz.2)
  have hdisc : IsDiscrete Zset := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun z hz => ?_
    let J := fderiv ℝ (FV G W piv c) z
    have hi : Function.Injective J := (J.toContinuousLinearEquivOfDetNeZero (hdetZ z hz)).injective
    obtain ⟨L, -, hL⟩ := (LinearMap.injective_iff_antilipschitz J.toLinearMap).1 hi
    obtain ⟨u, hu, huo, hzu⟩ := _root_.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 ((hderiv z hz).eventually_ne (c := 0) ⟨L, hL⟩))
    refine ⟨u, huo, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hzu, hz⟩, fun v hv => ?_⟩⟩
    by_contra hne
    exact hu v hv.1 hne hv.2.2
  have hfin : Zset.Finite := hZcpt.finite hdisc
  set Z := hfin.toFinset with hZdef
  have hZball : ∀ v ∈ Zset, v ∈ ball p R := fun v hv => hKball (hZK hv)
  have hJzero : ∀ y, D.J0map p hR y = 0 ↔ y ∈ Z := by
    intro y
    rw [Set.Finite.mem_toFinset]
    constructor
    · intro h
      obtain ⟨hu, hF⟩ := D.G0_eq_zero h
      have hb := hZball _ ⟨hu, hF⟩
      have hy : y ∈ closedBall p R := by
        by_contra hy
        rw [mem_ball, dist_ballRet_of_not_mem hR hy] at hb
        exact lt_irrefl _ hb
      rw [ballRet_eq_self hR hy] at hu hF
      exact ⟨hu, hF⟩
    · intro hy
      have hyb := ball_subset_closedBall (hZball y hy)
      change D.G0 (ballRet p R y) = 0
      rw [ballRet_eq_self hR hyb, FlowData.G0, D.r_eq_self hy.1, sub_self, zero_sub, neg_eq_zero]
      exact hy.2
  have hZp : ∀ z ∈ Z, z ∈ ball p R := fun z hz =>
    hZball z ((Set.Finite.mem_toFinset hfin).1 hz)
  have hA : ∀ z ∈ Z, HasFDerivAt (D.J0map p hR) (-(fderiv ℝ (FV G W piv c) z)) z := by
    intro z hz
    have hz' := (Set.Finite.mem_toFinset hfin).1 hz
    have hev : (fun v => -(FV G W piv c v)) =ᶠ[𝓝 z] D.J0map p hR := by
      filter_upwards [isOpen_UV.mem_nhds (hZU hz'), isOpen_ball.mem_nhds (hZp z hz)]
        with v hvU hvB
      change -(FV G W piv c v) = D.G0 (ballRet p R v)
      rw [ballRet_eq_self hR (ball_subset_closedBall hvB), FlowData.G0,
        D.r_eq_self (UV_subset_PV hvU), sub_self, zero_sub]
    exact ((hderiv z hz').neg).congr_of_eventuallyEq hev.symm
  have hjoin : ∀ z ∈ Z, ∀ z' ∈ Z, ∃ γ : C(unitInterval,
      EuclideanSpace ℝ (Fin (classDim piv)) →L[ℝ] EuclideanSpace ℝ (Fin (classDim piv))),
      γ 0 = -(fderiv ℝ (FV G W piv c) z) ∧ γ 1 = -(fderiv ℝ (FV G W piv c) z') ∧
        ∀ t, Function.Injective (γ t) := by
    intro z hz z' hz'
    have hzSet := (Set.Finite.mem_toFinset hfin).1 hz
    have hz'Set := (Set.Finite.mem_toFinset hfin).1 hz'
    obtain ⟨γ, h0, h1, hi⟩ := path_of_same_sign _ _ (hdetZ z hzSet) (hdetZ z' hz'Set)
      ((hsignZ z hzSet).trans (hsignZ z' hz'Set).symm)
    exact ⟨-γ, by simp [h0], by simp [h1], fun t u v huv => hi t (neg_injective huv)⟩
  have hcard := card_eq_one_of_Hs_map_eq p hR (D.J0map p hR) Z hJzero hZp hB hτ hJτ
    (fun z => -(fderiv ℝ (FV G W piv c) z)) hA hjoin
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.1 hcard
  have hz₀Z : z₀ ∈ Zset := (Set.Finite.mem_toFinset hfin).1
    (show z₀ ∈ Z by rw [hz₀]; exact Finset.mem_singleton_self _)
  refine ⟨xOf W piv c z₀, ⟨mem_posClassSet_xOf hW (hZU hz₀Z),
    (FV_eq_zero_iff hW hWN z₀).1 hz₀Z.2⟩, fun x hx => ?_⟩
  have hv : vOf piv x ∈ Zset := by
    refine ⟨vOf_mem_PV hW ⟨fun i => (hx.1.1 i).le, hx.1.2⟩, ?_⟩
    rw [FV_eq_zero_iff hW hWN, xOf_vOf hW hx.1.2]
    exact hx.2
  have : vOf piv x = z₀ := by
    have h : vOf piv x ∈ Z := (Set.Finite.mem_toFinset hfin).2 hv
    rw [hz₀] at h
    exact Finset.mem_singleton.1 h
  rw [← this, xOf_vOf hW hx.1.2]

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
