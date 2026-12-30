/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Dynamics.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Calculus.LocalInverseBridge
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain
import MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Domains.Biology.Biophysics.MultistationarityDegreeCriterion

/-!
# Multiple equilibria in a stoichiometric class

For an admissible dissipative reaction system without boundary equilibria in the class,
an equilibrium with the opposite Jacobian sign forces a second positive equilibrium.
The first equilibrium is nondegenerate. If every positive equilibrium is nondegenerate,
there are finitely many, and their number is odd and at least three.

The flow gives a compact perturbation of the identity with the prescribed equilibria as zeros.
Integration of a pullback volume form computes the signed count of its regular zeros.

Conradi, Feliu, Mincheva and Wiuf (2017), arXiv:1608.03993, Theorem 1 (B′)
(Supporting Information, Theorem 4).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

open Filter
open scoped Manifold Topology NNReal

variable {n ℓ d : ℕ}

private theorem sum_smul_single (z : Fin n → ℝ) : ∑ j, z j • Pi.single j (1 : ℝ) = z := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem nondegenerate_of_det_ne_zero
    (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hWN : W * G.N = 0) (x : Fin n → ℝ) (hdet : (G.M W piv x).det ≠ 0) :
    G.Nondegenerate x := by
  classical
  intro u hu
  let z := G.N.mulVec u
  have hWz : W.mulVec z = 0 := by
    rw [Matrix.mulVec_mulVec, hWN, Matrix.zero_mulVec]
  have hz : (G.M W piv x).mulVec z = 0 := by
    funext i
    by_cases hp : ∃ k, piv k = i
    · simpa only [Matrix.mulVec, dotProduct, ReactionSystem.M, dite_eq_left hp, Pi.zero_apply]
        using congrFun hWz hp.choose
    · calc
        (G.M W piv x).mulVec z i =
            (∑ j, z j • fderiv ℝ G.f x (Pi.single j 1)) i := by
          simp only [Matrix.mulVec, dotProduct, ReactionSystem.M, dite_eq_right hp,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        _ = fderiv ℝ G.f x z i := by
          simpa only [map_sum, map_smul]
            using congrArg (fun w => fderiv ℝ G.f x w i) (sum_smul_single z)
        _ = 0 := congrFun hu i
  calc
    z = (G.M W piv x)⁻¹.mulVec ((G.M W piv x).mulVec z) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    _ = 0 := by rw [hz, Matrix.mulVec_zero]

private noncomputable def matrixCLM {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    (Fin b → ℝ) →L[ℝ] (Fin a → ℝ) :=
  ⟨A.mulVecLin, A.mulVecLin.continuous_of_finiteDimensional⟩

private theorem contDiff_f (G : ReactionSystem n ℓ) (hG : G.Admissible) :
    ContDiff ℝ 1 G.f :=
  (matrixCLM G.N).contDiff.comp hG.1

private theorem conservation_f (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ)
    (hWN : W * G.N = 0) (x : Fin n → ℝ) : W.mulVec (G.f x) = 0 := by
  rw [ReactionSystem.f, Matrix.mulVec_mulVec, hWN, Matrix.zero_mulVec]

private theorem inward_f (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin n) (hi : x i = 0) :
    0 ≤ G.f x i := by
  change 0 ≤ ∑ j, G.N i j * G.v x j
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : 0 < G.α i j
  · rw [hG.2.2 x hx j i hi hj, mul_zero]
  · have hz : G.α i j = 0 := Nat.eq_zero_of_not_pos hj
    exact mul_nonneg (by simp [ReactionSystem.N, hz]) (hG.2.1 x hx j)

private theorem trajectory_mem_class (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ) (hWN : W * G.N = 0)
    {x : Fin n → ℝ} (hx : x ∈ classSet W c) {y : ℝ → Fin n → ℝ}
    (hy : G.IsTrajectory x y) {t : ℝ} (ht : 0 ≤ t) : y t ∈ classSet W c := by
  refine ⟨?_, ?_⟩
  · exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg
      (contDiff_f G hG).locallyLipschitz (inward_f G hG)
      (convex_Ici (0 : ℝ)) hy.2 (t₀ := 0) le_rfl (hy.1.symm ▸ hx.1) t ht ht
  · funext k
    have h := MetaMathlibExt.linear_invariant_of_hasDerivAt
      (w := W k) (fun z => congrFun (conservation_f G W hWN z) k)
      (convex_Ici (0 : ℝ)) hy.2 t ht 0 le_rfl
    change W.mulVec (y t) k = W.mulVec (y 0) k at h
    exact h.trans (by rw [hy.1, hx.2])

private theorem exists_classFlow (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ) (hWN : W * G.N = 0)
    (htraj : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y) :
    ∃ φ : Flow ℝ≥0 (classSet W c),
      ∃ γ : (classSet W c) → ℝ → (Fin n → ℝ),
        (∀ x, G.IsTrajectory x.val (γ x)) ∧
          ∀ t x, (φ t x).val = γ x t := by
  classical
  let E := Fin n → ℝ
  let v (x : E) : TangentSpace 𝓘(ℝ, E) x := G.f x
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x : E ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := v)).mpr (contDiff_f G hG)
  let γ (x : classSet W c) := maximalMIntegralCurve v x.val
  have agrees (x : classSet W c) :
      Set.Ici 0 ⊆ maximalMIntegralCurveDomain v x.val ∧
        ∃ y, G.IsTrajectory x.val y ∧ Set.EqOn (γ x) y (Set.Ici 0) := by
    obtain ⟨y, hy⟩ := htraj x.val x.property
    have h0 := zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt (hv.contMDiffAt (x := x.val))
    obtain ⟨g, hg0, a, b, hab, -, hg⟩ := h0
    let z := (Set.Ici (0 : ℝ)).piecewise y g
    have hz0 : z 0 = x.val := by simpa [z] using hy.1
    have hgd {t : ℝ} (ht : t ∈ Set.Ioo a b) : HasDerivAt g (G.f (g t)) t :=
      hasDerivAt_iff_hasFDerivAt.mpr
        (hasMFDerivAt_iff_hasFDerivAt.mp ((hg t ht).hasMFDerivAt (Ioo_mem_nhds ht.1 ht.2)))
    have hz : IsMIntegralCurveOn z v (Set.Ioi a) := by
      intro t ht
      have hd : HasDerivAt z (G.f (z t)) t := by
        rcases lt_trichotomy t 0 with hn | rfl | hp
        · have hzt : z t = g t := by simp [z, hn.not_ge]
          rw [hzt]
          apply (hgd ⟨ht, hn.trans hab.2⟩).congr_of_eventuallyEq
          filter_upwards [Iio_mem_nhds hn] with s hs
          simp [z, not_le_of_gt hs]
        · have hzg : z 0 = g 0 := hz0.trans hg0.symm
          have hzy : z 0 = y 0 := hz0.trans hy.1.symm
          have hleft : HasDerivWithinAt z (G.f (z 0)) (Set.Iic 0) 0 := by
            rw [hzg]
            refine (hgd hab).hasDerivWithinAt.congr (fun s hs => ?_) hzg
            rcases lt_or_eq_of_le hs with h | rfl
            · simp [z, h.not_ge]
            · exact hzg
          have hright : HasDerivWithinAt z (G.f (z 0)) (Set.Ici 0) 0 := by
            rw [hzy]
            exact (hy.2 0 le_rfl).hasDerivWithinAt.congr
              (fun _ hs => Set.piecewise_eq_of_mem _ _ _ hs) hzy
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
          exact hleft.union hright
        · rw [show z t = y t by simp [z, hp.le]]
          apply (hy.2 t hp.le).congr_of_eventuallyEq
          filter_upwards [Ioi_mem_nhds hp] with s hs
          simp [z, hs.le]
      exact (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).hasMFDerivWithinAt
    have hs := subset_maximalMIntegralCurveDomain isOpen_Ioi Set.ordConnected_Ioi hab.1 hz0 hz
    have hzs := eqOn_maximalMIntegralCurve hv isOpen_Ioi Set.ordConnected_Ioi hab.1 hz0 hz
    refine ⟨fun t ht => hs (hab.1.trans_le ht), y, hy, fun t ht => ?_⟩
    exact (hzs (hab.1.trans_le ht)).trans (Set.piecewise_eq_of_mem _ _ _ ht)
  have hdom (t : ℝ≥0) (x : classSet W c) :
      ((t : ℝ), x.val) ∈ maximalMFlowDomain v := (agrees x).1 t.property
  have hg (x : classSet W c) : G.IsTrajectory x.val (γ x) := by
    refine ⟨maximalMIntegralCurve_zero _ _, fun t ht => ?_⟩
    have hm := (agrees x).1 ht
    have h := isMIntegralCurveOn_maximalMIntegralCurve hv x.val t hm
    exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp
      (h.hasMFDerivAt ((isOpen_maximalMIntegralCurveDomain _ _).mem_nhds hm)))
  let Φ (p : ℝ≥0 × (classSet W c)) : classSet W c :=
    ⟨γ p.2 p.1, trajectory_mem_class G hG W c hWN p.2.property (hg p.2) p.1.property⟩
  have hc : Continuous Φ := by
    apply Continuous.subtype_mk
    exact (continuousOn_maximalMFlow hv).comp_continuous
      ((NNReal.continuous_coe.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => hdom p.1 p.2)
  refine ⟨{ toFun := fun t x => Φ (t, x)
            cont' := hc
            map_zero' := fun x => Subtype.ext (hg x).1
            map_add' := fun t s x =>
              Subtype.ext (maximalMFlow_add hv (hdom s x) (hdom (t + s) x)).symm },
    γ, hg, fun _ _ => rfl⟩

private theorem first_visit_on_compact {X : Type*} [TopologicalSpace X]
    (φ : Flow ℝ≥0 X) {U V : Set X} (hU : IsOpen U) (hV : IsCompact V)
    (hvisit : ∀ x, ∃ k : ℕ, 0 < k ∧ φ k x ∈ U) :
    ∃ N : ℕ, ∀ x ∈ V, ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ φ k x ∈ U := by
  classical
  let A (k : {k : ℕ // 0 < k}) := φ (k.val : ℝ≥0) ⁻¹' U
  have hc : V ⊆ ⋃ k, A k := by
    intro x _
    obtain ⟨k, hk, hx⟩ := hvisit x
    exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hx⟩
  obtain ⟨s, hs⟩ := hV.elim_finite_subcover A
    (fun k => hU.preimage (φ.continuous_toFun k.val)) hc
  refine ⟨s.sup Subtype.val, fun x hx => ?_⟩
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨k.val, k.property, Finset.le_sup (f := Subtype.val) hk, hxk⟩

private theorem bounded_late_images {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] (φ : Flow ℝ≥0 X) {j : X → E} (hj : Continuous j)
    {r : ℝ} (hr : IsCompact {x : X | ‖j x‖ ≤ r})
    (hvisit : ∀ x, ∃ k : ℕ, 0 < k ∧ ‖j (φ k x)‖ < r) :
    ∃ R > r, ∀ V : Set X, IsCompact V →
      ∀ᶠ k : ℕ in atTop, ∀ x ∈ V, ‖j (φ k x)‖ < R := by
  let U : Set X := {x | ‖j x‖ < r}
  let B : Set X := {x | ‖j x‖ ≤ r}
  have hU : IsOpen U := isOpen_lt hj.norm continuous_const
  obtain ⟨N, hN⟩ := first_visit_on_compact φ hU hr hvisit
  have hc : IsCompact ((fun p : ℝ≥0 × X => j (φ p.1 p.2)) ''
      (Set.Icc 0 (N : ℝ≥0) ×ˢ B)) :=
    (isCompact_Icc.prod hr).image (hj.comp (φ.continuous continuous_fst continuous_snd))
  obtain ⟨b, hb⟩ := hc.isBounded.exists_norm_le
  let R := max b r + 1
  have hR : r < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hbR : b < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hstep (k : ℕ) : ∀ x ∈ B, ‖j (φ k x)‖ < R := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx
      by_cases hk : k ≤ N
      · exact (hb _ ⟨(k, x), ⟨⟨zero_le, Nat.cast_le.mpr hk⟩, hx⟩, rfl⟩).trans_lt hbR
      · obtain ⟨i, hi, hiN, hxi⟩ := hN x hx
        have hik : i ≤ k := hiN.trans (le_of_not_ge hk)
        have hsum : ((k - i : ℕ) : ℝ≥0) + (i : ℝ≥0) = k := by
          exact_mod_cast Nat.sub_add_cancel hik
        have hxi' : ‖j (φ i x)‖ < r := hxi
        have h := ih (k - i) (Nat.sub_lt (hi.trans_le hik) hi) (φ i x) hxi'.le
        rwa [← φ.map_add, hsum] at h
  refine ⟨R, hR, fun V hV => ?_⟩
  obtain ⟨M, hM⟩ := first_visit_on_compact φ hU hV hvisit
  refine eventually_atTop.mpr ⟨M, fun k hk x hx => ?_⟩
  obtain ⟨i, _, hiM, hxi⟩ := hM x hx
  have hsum : ((k - i : ℕ) : ℝ≥0) + (i : ℝ≥0) = k := by
    exact_mod_cast Nat.sub_add_cancel (hiM.trans hk)
  have hxi' : ‖j (φ i x)‖ < r := hxi
  have h := hstep (k - i) (φ i x) hxi'.le
  rwa [← φ.map_add, hsum] at h

private theorem exists_average_velocity {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (φ : Flow ℝ≥0 X) {j : X → E} (hj : Continuous j) {f : E → E}
    (hf : Continuous f) {γ : X → ℝ → E}
    (hγ : ∀ (t : ℝ≥0) x, j (φ t x) = γ x (t : ℝ))
    (hderiv : ∀ x t, 0 ≤ t → HasDerivAt (γ x) (f (γ x t)) t) :
    ∃ v : ℝ≥0 × X → E, Continuous v ∧
      (∀ x, v (0, x) = f (j x)) ∧
      ∀ (t : ℝ≥0) x, (t : ℝ) • v (t, x) = j (φ t x) - j x := by
  let w (p : (ℝ≥0 × X) × ℝ) := f (j (φ ((p.1.1 : ℝ) * p.2).toNNReal p.1.2))
  have hw : Continuous w := hf.comp (hj.comp (φ.continuous
    (continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp
      (continuous_fst.comp continuous_fst)).mul continuous_snd))
    (continuous_snd.comp continuous_fst)))
  let v (p : ℝ≥0 × X) := ∫ s in (0 : ℝ)..1, w (p, s)
  refine ⟨v, intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hw 0 1,
    fun x => ?_, fun t x => ?_⟩
  · simp [v, w, φ.map_zero]
  have hd (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => γ x ((t : ℝ) * u)) ((t : ℝ) • w ((t, x), s)) s := by
    have hst : 0 ≤ (t : ℝ) * s := mul_nonneg t.property
      ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs).1)
    have he : ((t : ℝ) * s).toNNReal.toReal = (t : ℝ) * s := Real.coe_toNNReal _ hst
    change HasDerivAt (fun u => γ x ((t : ℝ) * u))
      ((t : ℝ) • f (j (φ ((t : ℝ) * s).toNNReal x))) s
    rw [hγ, he]
    simpa only [Function.comp_def, mul_one, id_eq] using
      (hderiv x _ hst).scomp s ((hasDerivAt_id s).const_mul (t : ℝ))
  have hc : Continuous (fun s => (t : ℝ) • w ((t, x), s)) :=
    continuous_const.smul (hw.comp (continuous_const.prodMk continuous_id))
  have hzero : γ x 0 = j x := by simpa using (hγ 0 x).symm
  simpa [v, intervalIntegral.integral_smul, hzero, ← hγ, φ.map_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable ..)

private theorem equilibrium_mem_trapping (G : ReactionSystem n ℓ)
    (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ)
    (hne : (posClassSet W c).Nonempty) (hdiss : G.Dissipative W) :
    ∃ K ⊆ classSet W c, IsCompact K ∧ ∀ x ∈ classSet W c, G.f x = 0 → x ∈ K := by
  obtain ⟨K, hsub, hK, h⟩ := hdiss c hne
  refine ⟨K, hsub, hK, ?_⟩
  intro x hx hfx
  have hconstant : G.IsTrajectory x (fun _ => x) := by
    refine ⟨rfl, fun t _ => ?_⟩
    rw [hfx]
    exact hasDerivAt_const t x
  obtain ⟨t, ht⟩ := ((h x hx).2 _ hconstant).exists
  exact ht

private theorem compact_equilibria (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ)
    (hne : (posClassSet W c).Nonempty) (hdiss : G.Dissipative W)
    (hbd : ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0) :
    IsCompact {x | x ∈ posClassSet W c ∧ G.f x = 0} := by
  obtain ⟨K, hsub, hK, h⟩ := equilibrium_mem_trapping G W c hne hdiss
  have heq : {x | x ∈ posClassSet W c ∧ G.f x = 0} = K ∩ G.f ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨hx, hf⟩
      exact ⟨h x ⟨fun i => (hx.1 i).le, hx.2⟩ hf, hf⟩
    · rintro ⟨hx, (hf : G.f x = 0)⟩
      have hc := hsub hx
      refine ⟨⟨fun i => (hc.1 i).lt_of_ne' ?_, hc.2⟩, hf⟩
      exact fun hi => hbd x hc ⟨i, hi⟩ hf
  rw [heq]
  exact hK.inter_right (isClosed_singleton.preimage (contDiff_f G hG).continuous)

private theorem mem_range_of_conservation_zero (N : Matrix (Fin n) (Fin ℓ) ℝ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation N W piv) (z : Fin n → ℝ) (hz : W.mulVec z = 0) :
    z ∈ LinearMap.range N.mulVecLin := by
  classical
  let S := LinearMap.range N.mulVecLin
  by_contra h
  have hq : S.mkQ z ≠ 0 := fun he => h ((Submodule.Quotient.mk_eq_zero S).mp he)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ hq
  let l := φ.comp S.mkQ
  let w := fun i => l (Pi.single i 1)
  have hw (u : Fin n → ℝ) : ∑ i, w i * u i = l u := by
    simpa only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
      using congrArg l (sum_smul_single u)
  have hcol (j : Fin ℓ) : ∑ i, w i * N i j = 0 := by
    change ∑ i, w i * N.col j i = 0
    rw [hw (N.col j)]
    have hm : N.col j ∈ S := by
      refine ⟨Pi.single j 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    change φ (S.mkQ (N.col j)) = 0
    have hzero : S.mkQ (N.col j) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hm
    rw [hzero, map_zero]
  have hwspan := hW.2.2.1 w hcol
  have hD : ∀ u ∈ Submodule.span ℝ (Set.range W), ∑ i, u i * z i = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      exact congrFun hz k
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv, add_zero]
    | smul r u _ hu =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu, mul_zero]
  exact hφ ((hw z).symm.trans (hD w hwspan))

private theorem finite_equilibria (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (c : Fin d → ℝ)
    (hne : (posClassSet W c).Nonempty) (hdiss : G.Dissipative W)
    (hbd : ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    (hnon : ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x) :
    Set.Finite {x | x ∈ posClassSet W c ∧ G.f x = 0} := by
  apply (compact_equilibria G hG W c hne hdiss hbd).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let L := matrixCLM W
  have hd : DifferentiableAt ℝ G.f x :=
    (contDiff_f G hG).differentiable (by decide) x
  let D := (fderiv ℝ G.f x).prod L
  have hD : Function.Injective D := by
    change Function.Injective D.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    have hz' : fderiv ℝ G.f x z = 0 ∧ W.mulVec z = 0 :=
      ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
    obtain ⟨u, rfl⟩ := mem_range_of_conservation_zero G.N W piv hW z hz'.2
    exact hnon x hx.1 hx.2 u hz'.1
  obtain ⟨s, hs, hinj⟩ :=
    MathlibExt.Analysis.Calculus.LocalInverseBridge.exists_mem_nhds_injOn_of_contDiffAt_injective
      ((contDiff_f G hG).prodMk L.contDiff).contDiffAt
      (hd.hasFDerivAt.prodMk L.hasFDerivAt) (by decide) hD
  obtain ⟨U, hUs, ho, hxu⟩ := mem_nhds_iff.mp hs
  refine ⟨U, ho, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hxu, hx⟩)⟩
  intro y hy
  exact hinj (hUs hy.1) (hUs hxu) (Prod.ext (hy.2.2.trans hx.2.symm)
    (hy.2.1.2.trans hx.1.2.symm))

private def pivotColumns (piv : Fin d → Fin n) : Matrix (Fin n) (Fin d) ℝ :=
  fun i k => if piv k = i then 1 else 0

private theorem conservation_mul_pivotColumns (N : Matrix (Fin n) (Fin ℓ) ℝ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation N W piv) : W * pivotColumns piv = 1 := by
  ext k l
  have he : (W * pivotColumns piv) k l = W k (piv l) := by
    simp [Matrix.mul_apply, pivotColumns, mul_ite]
  rw [he, Matrix.one_apply]
  by_cases h : k = l
  · subst l
    simp [hW.2.2.2.2.1 k]
  · simp [h, hW.2.2.2.2.2.2 l k h]

private noncomputable def affineProjection (W : Matrix (Fin d) (Fin n) ℝ)
    (piv : Fin d → Fin n) (c : Fin d → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  x + (pivotColumns piv).mulVec (c - W.mulVec x)

private theorem conservation_affineProjection (N : Matrix (Fin n) (Fin ℓ) ℝ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation N W piv) (c : Fin d → ℝ) (x : Fin n → ℝ) :
    W.mulVec (affineProjection W piv c x) = c := by
  rw [affineProjection, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    conservation_mul_pivotColumns N W piv hW, Matrix.one_mulVec, add_sub_cancel]

private theorem affineProjection_eq_self (W : Matrix (Fin d) (Fin n) ℝ)
    (piv : Fin d → Fin n) (c : Fin d → ℝ) {x : Fin n → ℝ} (hx : W.mulVec x = c) :
    affineProjection W piv c x = x := by
  simp [affineProjection, hx]

private theorem continuous_affineProjection (W : Matrix (Fin d) (Fin n) ℝ)
    (piv : Fin d → Fin n) (c : Fin d → ℝ) : Continuous (affineProjection W piv c) :=
  continuous_id.add ((matrixCLM (pivotColumns piv)).continuous.comp
    (continuous_const.sub (matrixCLM W).continuous))

private theorem exists_class_retraction (N : Matrix (Fin n) (Fin ℓ) ℝ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation N W piv) (c : Fin d → ℝ) {a : Fin n → ℝ}
    (ha : a ∈ posClassSet W c) :
    ∃ r : (Fin n → ℝ) → classSet W c, Continuous r ∧
      (∀ x, (∀ i, 0 ≤ affineProjection W piv c x i) →
        (r x).val = affineProjection W piv c x) ∧
      ∀ x, W.mulVec x = c → (∃ i, x i < 0) → ∃ i, x i < 0 ∧ (r x).val i = 0 := by
  let P := affineProjection W piv c
  let f (x : Fin n → ℝ) (i : Fin n) := (1 - P x i / a i).toNNReal
  let m (x : Fin n → ℝ) := Finset.univ.sup (f x)
  let D (x : Fin n → ℝ) := max 1 (m x : ℝ)
  have hD (x : Fin n → ℝ) : 0 < D x := zero_lt_one.trans_le (le_max_left _ _)
  let q (x : Fin n → ℝ) := a + (D x)⁻¹ • (P x - a)
  have hf (i : Fin n) : Continuous (fun x => f x i) :=
    continuous_real_toNNReal.comp (continuous_const.sub
      (((continuous_apply i).comp (continuous_affineProjection W piv c)).div_const (a i)))
  have hm : Continuous m := by
    suffices ∀ s : Finset (Fin n), Continuous (fun x => s.sup (f x)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact continuous_const
    | insert i s hi ih =>
      simp only [Finset.sup_insert]
      exact (hf i).sup ih
  have hDc : Continuous D := continuous_const.max (NNReal.continuous_coe.comp hm)
  have hqc : Continuous q := continuous_const.add ((hDc.inv₀ fun x => (hD x).ne').smul
    ((continuous_affineProjection W piv c).sub continuous_const))
  have hcoord (x : Fin n → ℝ) (i : Fin n) :
      q x i = (D x * a i + P x i - a i) / D x := by
    simp only [q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [(hD x).ne']
    ring
  have hcoord_le (x : Fin n → ℝ) (i : Fin n) : 1 - P x i / a i ≤ D x := by
    exact (Real.le_coe_toNNReal _).trans
      ((NNReal.coe_le_coe.mpr (Finset.le_sup (f := f x) (Finset.mem_univ i))).trans
        (le_max_right _ _))
  have hq (x : Fin n → ℝ) : q x ∈ classSet W c := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hcoord]
      apply div_nonneg ?_ (hD x).le
      have hi := (div_le_iff₀ (ha.1 i)).mp (show -P x i / a i ≤ D x - 1 from by
        rw [neg_div]; linarith [hcoord_le x i])
      nlinarith only [hi]
    · change W.mulVec (a + (D x)⁻¹ • (P x - a)) = c
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        conservation_affineProjection N W piv hW c x, ha.2, sub_self, smul_zero, add_zero]
  refine ⟨fun x => ⟨q x, hq x⟩, hqc.subtype_mk _, ?_, ?_⟩
  · intro x hx
    have hm' : m x ≤ 1 := by
      apply Finset.sup_le
      intro i _
      have hi : 1 - P x i / a i ≤ 1 := sub_le_self _ (div_nonneg (hx i) (ha.1 i).le)
      simpa only [Real.toNNReal_one] using Real.toNNReal_le_toNNReal hi
    have he : D x = 1 := max_eq_left (by exact_mod_cast hm')
    simp [q, he, P]
  · rintro x hx ⟨j, hj⟩
    have hp : P x = x := affineProjection_eq_self W piv c hx
    have hj' : 1 < 1 - P x j / a j := by rw [hp]; linarith [div_neg_of_neg_of_pos hj (ha.1 j)]
    have hm' : 1 < (m x : ℝ) := hj'.trans_le
      ((Real.le_coe_toNNReal _).trans
        (NNReal.coe_le_coe.mpr (Finset.le_sup (f := f x) (Finset.mem_univ j))))
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩ (f x)
    change m x = f x i at hi
    have hden : D x = (m x : ℝ) := max_eq_right hm'.le
    have hraw : 1 - P x i / a i = (m x : ℝ) := by
      have ht : 0 ≤ 1 - P x i / a i := by
        by_contra! hn
        exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)) (by
          simpa [hi, f, Real.toNNReal_of_nonpos hn.le] using hm')
      simp [hi, f, Real.coe_toNNReal _ ht]
    have hneg : P x i / a i < 0 := by linarith only [hraw, hm']
    refine ⟨i, ?_, ?_⟩
    · rw [hp] at hneg
      exact lt_of_not_ge fun hi => (div_nonneg hi (ha.1 i).le).not_gt hneg
    change q x i = 0
    rw [hcoord, hden, ← hraw]
    field_simp [(ha.1 i).ne']
    ring

open MeasureTheory

private theorem integral_extDeriv_frame {k : ℕ}
    (η : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (v : Fin (k + 1) → Fin n → ℝ) :
    (∫ x, extDeriv η x v) = 0 := by
  let g (i : Fin (k + 1)) (x : Fin n → ℝ) := η x (i.removeNth v)
  have hg (i) : ContDiff ℝ 1 (g i) :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth v)).contDiff.comp hη
  have hgc (i) : HasCompactSupport (g i) :=
    hc.comp_left (g := ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth v)) (map_zero _)
  have hint (i) : Integrable (fun x => fderiv ℝ (g i) x (v i)) :=
    (Continuous.integrable_of_hasCompactSupport
      (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hgc i).fderiv_apply (𝕜 := ℝ) (v i)))
  have hzero (i) : (∫ x, fderiv ℝ (g i) x (v i)) = 0 := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := g i) (v := v i)
      (by simp) (by simpa using hint i)
      (by simpa using (hg i).continuous.integrable_of_hasCompactSupport (hgc i))
      (fun _ _ => differentiableAt_const _) (fun x _ => (hg i).differentiable one_ne_zero x)
  simp_rw [extDeriv_apply (hη.differentiable one_ne_zero _) v]
  change (∫ x, ∑ i, (-1 : ℤ) ^ i.val • fderiv ℝ (g i) x (v i)) = 0
  rw [integral_finsetSum (f := fun (i : Fin (k + 1)) x =>
    (-1 : ℤ) ^ i.val • fderiv ℝ (g i) x (v i)) _
    (fun i _ => (hint i).smul ((-1 : ℤ) ^ i.val))]
  simp [integral_const_mul, hzero]

private theorem integral_pullback_sub {k : ℕ}
    {f : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    {K : Set (Fin (k + 1) → ℝ)} (hK : IsCompact K) (hout : Set.EqOn f id Kᶜ)
    {w : (Fin (k + 1) → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫ x, w (f x) * (fderiv ℝ f x).det - w x) = 0 := by
  let E := Fin (k + 1) → ℝ
  let b := Pi.basisFun ℝ (Fin (k + 1))
  let V : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    { toAlternatingMap := b.det
      cont := by
        change Continuous (fun v : Fin (k + 1) → E => b.det v)
        simp only [b, Pi.basisFun_det_apply]
        exact continuous_id.matrix_det }
  let ω (x : E) := w x • V
  -- The top form has a primitive. Subtracting the primitive from its pullback gives
  -- a compactly supported form because the two coincide wherever the map is the identity.
  have hc : extDeriv ω = 0 := by
    ext x v
    apply (extDeriv ω x).toAlternatingMap.map_linearDependent
    intro h
    have hle := h.fintype_card_le_finrank
    simp [E] at hle
  obtain ⟨η, hη, hηω⟩ := DifferentialForm.exists_contDiff_extDeriv_eq_of_extDeriv_eq_zero
    (n := 1) le_rfl (hw.smul (contDiff_const (c := V))) hc
  change extDeriv η = ω at hηω
  let p (x : E) := (η (f x)).compContinuousLinearMap (fderiv ℝ f x)
  have hp : ContDiff ℝ 1 p :=
    ((ContinuousAlternatingMap.analyticOnNhd_compContinuousLinearMapCLM (ι := Fin k) (G := ℝ)
      Set.univ).contDiff.comp (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).clm_apply
      (hη.comp (hf.of_le (by norm_num)))
  have hs : HasCompactSupport (p - η) := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra h
    have he : f =ᶠ[𝓝 x] id :=
      Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds h) hout
    apply hx
    ext v
    simp [p, he.self_of_nhds, he.fderiv_eq, id_eq]
  convert integral_extDeriv_frame (p - η) (hp.sub hη) hs b using 1
  congr 1
  funext x
  have hdiff : extDeriv (p - η) x = extDeriv p x - extDeriv η x := by
    simp only [extDeriv, fderiv_sub (hp.differentiable one_ne_zero x)
      (hη.differentiable one_ne_zero x)]
    exact map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) _ _
  rw [hdiff, show extDeriv p x = (ω (f x)).compContinuousLinearMap (fderiv ℝ f x) from by
    rw [← hηω]; exact extDeriv_pullback (hη.differentiable one_ne_zero _) hf.contDiffAt (by simp),
    hηω]
  change w (f x) * _ - _ =
    w (f x) * b.det ((fderiv ℝ f x).toLinearMap ∘ b) - w x * b.det b
  rw [b.det_comp, b.det_self, mul_one, mul_one]

open Set Metric

private theorem small_values_near_zeros {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} (hg : Continuous g) {K U : Set E} (hK : IsCompact K)
    (hout : EqOn g id Kᶜ) (hU : IsOpen U) (hz : ∀ x, g x = 0 → x ∈ U) :
    ∀ᶠ y in 𝓝 (0 : E), ∀ x, g x = y → x ∈ U := by
  let C := (K ∪ closedBall 0 1) \ U
  have hC : IsCompact C := (hK.union (isCompact_closedBall _ _)).diff hU
  have hn : 0 ∉ g '' C := by
    rintro ⟨x, hx, he⟩
    exact hx.2 (hz x he)
  filter_upwards [(hC.image hg).isClosed.isOpen_compl.mem_nhds hn,
    ball_mem_nhds (0 : E) zero_lt_one] with y hy hy' x hxy
  by_contra hx
  apply hy
  refine ⟨x, ⟨?_, hx⟩, hxy⟩
  by_cases h : x ∈ K
  · exact Or.inl h
  · have he : g x = x := hout h
    rw [← he, hxy]
    exact Or.inr (ball_subset_closedBall hy')

private theorem integral_affine_weight {z : Fin n → ℝ}
    (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) :
    (∫ x, w (L (x - z)) * L.toContinuousLinearMap.det) =
      (if 0 < L.toContinuousLinearMap.det then 1 else -1 : ℝ) * ∫ x, w x := by
  let A (x : Fin n → ℝ) := L (x - z)
  have hd (x) : HasFDerivAt A L.toContinuousLinearMap x := by
    simpa [A] using L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  have hsur : Function.Surjective A := fun y => ⟨L.symm y + z, by simp [A]⟩
  have hinj : Function.Injective A :=
    fun x y h => sub_left_inj.mp (L.injective h)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f' := fun _ => L.toContinuousLinearMap) MeasurableSet.univ
    (fun x _ => (hd x).hasFDerivWithinAt) hinj.injOn w
  simp only [image_univ, hsur.range_eq, Measure.restrict_univ, smul_eq_mul,
    integral_const_mul] at he
  rw [integral_mul_const, he]
  split_ifs with hp
  · rw [abs_of_pos hp]
    ring
  · rw [abs_of_nonpos (le_of_not_gt hp)]
    ring

private def cellAt {E : Type*} [MetricSpace E] {Z : Finset E} (z : Z) : Set E :=
  interior {x | ∀ j : Z, j ≠ z → dist x z.val < dist x j.val}

private theorem cellAt_mem {E : Type*} [MetricSpace E] {Z : Finset E} (z : Z) :
    z.val ∈ cellAt z := by
  apply mem_interior_iff_mem_nhds.mpr
  apply eventually_all.mpr
  intro j
  by_cases h : j = z
  · exact .of_forall fun _ hn => (hn h).elim
  · have hn : z.val ≠ j.val := fun he => h (Subtype.ext he.symm)
    exact ((continuous_id.dist continuous_const).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt
      (show dist z.val z.val < dist z.val j.val by simpa using dist_pos.mpr hn)).mono
      fun _ hlt _ => hlt

private theorem cellAt_unique {E : Type*} [MetricSpace E] {Z : Finset E} {j z : Z} {x : E}
    (hj : x ∈ cellAt j) (hz : x ∈ cellAt z) : j = z := by
  by_contra hn
  exact (interior_subset hj z (Ne.symm hn)).not_gt (interior_subset hz j hn)

private theorem smooth_signed_count {k : ℕ}
    {g : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ} (hg : ContDiff ℝ 2 g)
    {K : Set (Fin (k + 1) → ℝ)} (hK : IsCompact K) (hout : EqOn g id Kᶜ)
    (Z : Finset (Fin (k + 1) → ℝ)) (hz : ∀ x, g x = 0 → x ∈ Z)
    (L : Z → (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (hloc : ∀ z : Z, g =ᶠ[𝓝 z.val] fun x => L z (x - z.val)) :
    (∑ z : Z, if 0 < (L z).toContinuousLinearMap.det then 1 else -1 : ℝ) = 1 := by
  classical
  let E := Fin (k + 1) → ℝ
  let A (z : Z) (x : E) := L z (x - z.val)
  let U (z : Z) := cellAt z ∩ interior {x | g x = A z x}
  have hop (z : Z) : IsOpen (U z) := isOpen_interior.inter isOpen_interior
  have hmem (z : Z) : z.val ∈ U z :=
    ⟨cellAt_mem z, mem_interior_iff_mem_nhds.mpr (hloc z)⟩
  have hnear := small_values_near_zeros hg.continuous hK hout (isOpen_iUnion hop)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hz x hx⟩, hmem _⟩)
  have hinv : ∀ᶠ y in 𝓝 (0 : E), ∀ z : Z, (L z).symm y + z.val ∈ U z := by
    apply eventually_all.mpr
    intro z
    exact ((L z).symm.continuous.add continuous_const).continuousAt.eventually_mem
      ((hop z).mem_nhds (by simpa using hmem z))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (hnear.and hinv)
  -- Every preimage of the support lies in an affine neighborhood. Integrating there
  -- by change of variables leaves just the sign of that affine map's determinant.
  let w : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hw {y : E} (hy : w y ≠ 0) : y ∈ ball 0 δ :=
    w.support_eq ▸ (show y ∈ Function.support w from hy)
  let det (z : Z) := (L z).toContinuousLinearMap.det
  let v (z : Z) (x : E) := w (A z x) * det z
  have hv (z : Z) : Integrable (v z) := by
    let e := (Homeomorph.addRight (-z.val)).trans (L z).toHomeomorph
    have hs := w.hasCompactSupport.comp_homeomorph e
    have hc := w.continuous.comp e.continuous
    simpa [e, v, A, sub_eq_add_neg, Function.comp_def] using
      (hc.integrable_of_hasCompactSupport hs).mul_const (det z)
  have hsum (x : E) : w (g x) * (fderiv ℝ g x).det = ∑ z : Z, v z x := by
    have hin (z : Z) (h : w (A z x) ≠ 0) : x ∈ U z := by
      simpa [A] using (hb (hw h)).2 z
    by_cases h : ∃ z, x ∈ U z
    · obtain ⟨z, hz⟩ := h
      have he : g =ᶠ[𝓝 x] A z :=
        Filter.mem_of_superset ((hop z).mem_nhds hz) fun _ hx => interior_subset hx.2
      have hd : HasFDerivAt (A z) (L z).toContinuousLinearMap x := by
        simpa [A] using (L z).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z.val)
      rw [Finset.sum_eq_single z, he.self_of_nhds, he.fderiv_eq, hd.fderiv]
      · intro j _ hj
        have hn : w (A j x) = 0 :=
          not_ne_iff.mp fun h => hj (cellAt_unique (hin j h).1 hz.1)
        simp [v, hn]
      · simp
    · have hn : w (g x) = 0 := not_ne_iff.mp fun hh =>
        h (mem_iUnion.mp ((hb (hw hh)).1 x rfl))
      rw [hn, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have h0 : w (A j x) = 0 := not_ne_iff.mp fun hh => h ⟨j, hin j hh⟩
      simp [v, h0]
  have hp := integral_pullback_sub hg hK hout (w.contDiff (n := 1))
  simp_rw [hsum] at hp
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hv i)) w.integrable,
    integral_finsetSum _ (fun i _ => hv i)] at hp
  have hlocint (z : Z) : (∫ x, v z x) =
      (if 0 < det z then 1 else -1 : ℝ) * ∫ x, w x :=
    integral_affine_weight (L z) w
  simp_rw [hlocint] at hp
  rw [← Finset.sum_mul] at hp
  exact (mul_right_cancel₀ w.integral_pos.ne') (by simpa using sub_eq_zero.mp hp)

private theorem linear_approximation_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {z : E} (L : E ≃L[ℝ] E) (h : HasFDerivAt F L.toContinuousLinearMap z)
    (hz : F z = 0) :
    ∀ᶠ x in 𝓝 z, dist (L (x - z)) (F x) ≤ ‖F x‖ / 2 := by
  let C := ‖L.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [h.isLittleO.bound (show 0 < (4 * C)⁻¹ by positivity)] with x hx
  simp only [hz, sub_zero] at hx
  have hL : ‖x - z‖ ≤ C * ‖L (x - z)‖ := by
    calc
      ‖x - z‖ = ‖L.symm (L (x - z))‖ := by rw [L.symm_apply_apply]
      _ ≤ _ := (L.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [dist_comm, dist_eq_norm]
  change ‖F x - L (x - z)‖ ≤ (4 * C)⁻¹ * ‖x - z‖ at hx
  have hscale := hx.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have he : (4 * C)⁻¹ * (C * ‖L (x - z)‖) = ‖L (x - z)‖ / 4 := by
    field_simp [hC.ne']
  rw [he] at hscale
  have ht := norm_sub_le (F x) (F x - L (x - z))
  rw [sub_sub_cancel] at ht
  linarith only [ht, hscale, norm_nonneg (F x)]

private theorem signed_count {k : ℕ} {F : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    (hc : Continuous F) {K : Set (Fin (k + 1) → ℝ)} (hK : IsCompact K) (hout : EqOn F id Kᶜ)
    (Z : Finset (Fin (k + 1) → ℝ)) (hz : ∀ x, x ∈ Z ↔ F x = 0)
    (L : Z → (Fin (k + 1) → ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (hderiv : ∀ z : Z, HasFDerivAt F (L z).toContinuousLinearMap z.val) :
    (∑ z : Z, if 0 < (L z).toContinuousLinearMap.det then 1 else -1 : ℝ) = 1 := by
  classical
  let E := Fin (k + 1) → ℝ
  let A (z : Z) (x : E) := L z (x - z.val)
  let V (z : Z) := cellAt z ∩ interior {x | dist (A z x) (F x) ≤ ‖F x‖ / 2}
  have hV (z : Z) : V z ∈ 𝓝 z.val := by
    apply inter_mem (isOpen_interior.mem_nhds (cellAt_mem z))
    exact interior_mem_nhds.mpr
      (linear_approximation_at_zero (L z) (hderiv z) ((hz z).mp z.property))
  choose r hr hsub using fun z : Z => Metric.nhds_basis_closedBall.mem_iff.mp (hV z)
  let B (z : Z) := closedBall z.val (r z)
  have hC : IsCompact (K ∪ ⋃ z : Z, B z) :=
    hK.union (isCompact_iUnion fun z => isCompact_closedBall _ _)
  obtain ⟨b, hb⟩ := hC.isBounded.exists_norm_le
  -- Smooth selection in these convex sets preserves the zeros, prescribes the linear
  -- approximation near each zero, and preserves the identity outside a compact set.
  let t (x : E) : Set E := closedBall (F x) (‖F x‖ / 2) ∩
    (⋂ z : Z, {y | x ∈ B z → y = A z x}) ∩ {y | b + 1 ≤ ‖x‖ → y = x}
  have hconv (x) : Convex ℝ (t x) :=
    ((convex_closedBall ..).inter (convex_iInter fun _ =>
      (convex_singleton _).setOfPred_const_imp)).inter (convex_singleton _).setOfPred_const_imp
  have make_mem {x y : E} (h : dist y (F x) ≤ ‖F x‖ / 2)
      (hj : ∀ j, x ∈ B j → y = A j x) (ho : b + 1 ≤ ‖x‖ → y = x) : y ∈ t x :=
    ⟨⟨h, mem_iInter.mpr hj⟩, ho⟩
  have hbounded (x : E) (z : Z) (hx : x ∈ B z) : ‖x‖ ≤ b :=
    hb x (Or.inr (mem_iUnion.mpr ⟨z, hx⟩))
  have hlocal (x : E) : ∃ U ∈ 𝓝 x, ∃ g : E → E, ContDiffOn ℝ 2 g U ∧
      ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : ∃ z, x ∈ B z
    · obtain ⟨z, hx⟩ := hx
      have hnb : V z ∩ {y : E | ‖y‖ < b + 1} ∈ 𝓝 x :=
        inter_mem ((isOpen_interior.inter isOpen_interior).mem_nhds (hsub z hx))
          (continuous_norm.continuousAt.eventually_lt continuousAt_const
            ((hbounded x z hx).trans_lt (lt_add_one _)))
      refine ⟨_, hnb, A z, ((L z).contDiff.comp
        (contDiff_id.sub contDiff_const)).contDiffOn, ?_⟩
      intro y hy
      apply make_mem (interior_subset hy.1.2) _ (fun h => (hy.2.not_ge h).elim)
      intro j hj
      have he := cellAt_unique hy.1.1 (hsub j hj).1
      rw [he]
    · have hnb : ∀ᶠ y in 𝓝 x, ∀ z, y ∉ B z :=
        eventually_all.mpr fun z => isClosed_closedBall.isOpen_compl.mem_nhds
          (fun h => hx ⟨z, h⟩)
      by_cases hlarge : b < ‖x‖
      · have hgood : ∀ᶠ y in 𝓝 x, b < ‖y‖ ∧ ∀ z, y ∉ B z :=
          (continuousAt_const.eventually_lt continuous_norm.continuousAt hlarge).and hnb
        refine ⟨_, hgood, id, contDiffOn_id, fun y hy => ?_⟩
        have he : F y = y := hout fun h => hy.1.not_ge (hb y (Or.inl h))
        exact make_mem (by simpa [he] using div_nonneg (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 2))
          (fun j hj => (hy.2 j hj).elim) (fun _ => rfl)
      · have hn : F x ≠ 0 := fun h => hx ⟨⟨x, (hz x).mpr h⟩, mem_closedBall_self (hr _).le⟩
        have he : dist (F x) (F x) < ‖F x‖ / 2 := by simpa using half_pos (norm_pos_iff.mpr hn)
        have hgood := ((continuous_const.dist hc).continuousAt.eventually_lt
          (hc.norm.div_const 2).continuousAt he).and (hnb.and
          (continuous_norm.continuousAt.eventually_lt continuousAt_const
            ((le_of_not_gt hlarge).trans_lt (lt_add_one _))))
        refine ⟨_, hgood, fun _ => F x, contDiffOn_const, fun y hy => ?_⟩
        exact make_mem hy.1.le (fun j hj => (hy.2.1 j hj).elim) (fun h => (hy.2.2.not_ge h).elim)
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := 2) 𝓘(ℝ, E) hconv (by
    intro x
    obtain ⟨U, hU, g, hgs, hgt⟩ := hlocal x
    exact ⟨U, hU, g, hgs.contMDiffOn, hgt⟩)
  apply smooth_signed_count g.contMDiff.contDiff (isCompact_closedBall 0 (b + 1)) _ Z _ L
  · intro z
    filter_upwards [closedBall_mem_nhds z.val (hr z)] with x hx
    exact mem_iInter.mp (hg x).1.2 z hx
  · intro x hx
    exact (hg x).2 (le_of_lt (by simpa [mem_closedBall] using hx))
  · intro x hx
    apply (hz x).mpr
    have h : dist (g x) (F x) ≤ ‖F x‖ / 2 := (hg x).1.1
    rw [hx, dist_zero_left] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg (F x)])

private theorem periodic_mem_absorbing {X : Type*} [TopologicalSpace X] (φ : Flow ℝ≥0 X)
    (x : X) {S : Set X} (hS : ∀ᶠ t : ℝ in atTop, φ t.toNNReal x ∈ S)
    {t : ℝ≥0} (ht : 0 < t) (hx : φ t x = x) : x ∈ S := by
  have he (k : ℕ) : φ (k * t) x = x := by
    induction k with
    | zero => simp
    | succ k ih => simp [Nat.cast_succ, add_mul, φ.map_add, hx, ih]
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show (0 : ℝ) < t from ht)
  obtain ⟨k, hk⟩ := (hl.eventually hS).exists
  change φ ((k : ℝ) * (t : ℝ)).toNNReal x ∈ S at hk
  have hcoe : ((k : ℝ) * (t : ℝ)).toNNReal = (k : ℝ≥0) * t := by
    ext
    simp [mul_nonneg]
  rwa [hcoe, he] at hk

private theorem class_isClosed (W : Matrix (Fin d) (Fin n) ℝ) (c : Fin d → ℝ) :
    IsClosed (classSet W c) :=
  by
    change IsClosed ({x : Fin n → ℝ | ∀ i, 0 ≤ x i} ∩ {x | W.mulVec x = c})
    rw [ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (matrixCLM W).continuous continuous_const)

private theorem velocity_extension (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (c : Fin d → ℝ)
    {a : Fin n → ℝ} (ha : a ∈ posClassSet W c)
    (hdiss : G.Dissipative W) :
    ∃ (H : ℝ≥0 × (Fin n → ℝ) → Fin n → ℝ) (K : Set (Fin n → ℝ)),
      Continuous H ∧ IsCompact K ∧
      (∀ x, H (0, x) = x ↔ x ∈ classSet W c ∧ G.f x = 0) ∧
      (∀ x ∈ posClassSet W c, (fun y => H (0, y)) =ᶠ[𝓝 x]
        fun y => affineProjection W piv c y + G.f y) ∧
      (∀ t x, H (t, x) = x → x ∈ K) ∧
      ∃ R : ℝ, ∀ C : Set (Fin n → ℝ), IsCompact C →
        ∀ᶠ k : ℕ in atTop, ∀ x ∈ C, ‖H (k, x)‖ < R := by
  let E := Fin n → ℝ
  let X := classSet W c
  let j : X → E := Subtype.val
  obtain ⟨K, hKsub, hK, hd⟩ := hdiss c ⟨a, ha⟩
  obtain ⟨φ, γ, hγ, hjγ⟩ := exists_classFlow G hG W c hW.2.1 (fun x hx => (hd x hx).1)
  obtain ⟨v, hv, hv0, hva⟩ := exists_average_velocity φ continuous_subtype_val
    (contDiff_f G hG).continuous hjγ (fun x => (hγ x).2)
  obtain ⟨r, hr, hrpos, hrneg⟩ := exists_class_retraction G.N W piv hW c ha
  let P := affineProjection W piv c
  have hfp {x : E} (hx : x ∈ X) : (r x).val = x := by
    have hP := affineProjection_eq_self W piv c hx.2
    exact (hrpos x (by simpa [hP] using hx.1)).trans hP
  let D (x : E) := G.f (j (r x) + (x - P x)) - G.f (j (r x))
  -- At time zero the average velocity is the vector field. At times at least one,
  -- multiplying the average by the elapsed time recovers the flow displacement.
  -- The correction D vanishes on the conservation plane and restores the ambient derivative.
  let H (p : ℝ≥0 × E) := j (r p.2) + max 1 (p.1 : ℝ) • v (p.1, r p.2) +
    max 0 (1 - (p.1 : ℝ)) • D p.2
  have hcj : Continuous j := continuous_subtype_val
  have hcf := (contDiff_f G hG).continuous
  have hcD : Continuous D := (hcf.comp ((hcj.comp hr).add
    (continuous_id.sub (continuous_affineProjection W piv c)))).sub (hcf.comp (hcj.comp hr))
  have hcH : Continuous H := by
    have hct := NNReal.continuous_coe.comp (continuous_fst (X := ℝ≥0) (Y := E))
    exact (((hcj.comp hr).comp continuous_snd).add ((continuous_const.max hct).smul
      (hv.comp (continuous_fst.prodMk (hr.comp continuous_snd))))).add
      ((continuous_const.max (continuous_const.sub hct)).smul (hcD.comp continuous_snd))
  have hWv (t : ℝ≥0) (x : X) : W.mulVec (v (t, x)) = 0 := by
    by_cases ht : t = 0
    · rw [ht, hv0]
      exact conservation_f G W hW.2.1 _
    · have h := congrArg W.mulVec (hva t x)
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, (φ t x).property.2, x.property.2,
        sub_self, smul_eq_zero] at h
      exact h.resolve_left (by exact_mod_cast ht)
  have hWD (x : E) : W.mulVec (D x) = 0 := by
    simp [D, Matrix.mulVec_sub, conservation_f G W hW.2.1]
  have hfix {t : ℝ≥0} {x : E} (hx : H (t, x) = x) :
      x ∈ X ∧ v (t, r x) = 0 := by
    have hWx : W.mulVec x = c := by
      conv_lhs => rw [← hx]
      dsimp only [H]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hWv, hWD, smul_zero, smul_zero, add_zero, add_zero]
      exact (r x).property.2
    have hp := affineProjection_eq_self W piv c hWx
    have hzD : D x = 0 := by simp [D, P, hp]
    have hh : j (r x) + max 1 (t : ℝ) • v (t, r x) = x := by simpa [H, hzD] using hx
    have hnn : ∀ i, 0 ≤ x i := by
      intro i
      by_contra! hi
      obtain ⟨b, hb, hbr⟩ := hrneg x hWx ⟨i, hi⟩
      have hvel : 0 ≤ v (t, r x) b := by
        by_cases h : t = 0
        · rw [h, hv0]
          exact inward_f G hG _ (r x).property.1 b hbr
        · have he := congrFun (hva t (r x)) b
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hbr, sub_zero] at he
          have hn := (φ t (r x)).property.1 b
          rw [← he] at hn
          exact nonneg_of_mul_nonneg_right hn (by exact_mod_cast pos_iff_ne_zero.mpr h)
      have he := congrFun hh b
      change (r x).val b + max 1 (t : ℝ) * v (t, r x) b = x b at he
      rw [hbr, zero_add] at he
      exact hb.not_ge (he ▸ mul_nonneg (zero_le_one.trans (le_max_left _ _)) hvel)
    have hclass : x ∈ X := ⟨hnn, hWx⟩
    change (r x).val + _ = x at hh
    rw [hfp hclass, add_eq_left, smul_eq_zero] at hh
    exact ⟨hclass, hh.resolve_left (zero_lt_one.trans_le (le_max_left _ _)).ne'⟩
  have hzero (x : E) : H (0, x) = (r x).val + G.f (j (r x) + (x - P x)) := by
    simp [H, D, hv0, j]
  have hlate (x : X) : ∀ᶠ t : ℝ in atTop, (φ t.toNNReal x).val ∈ K := by
    filter_upwards [(hd x.val x.property).2 _ (hγ x), eventually_ge_atTop (0 : ℝ)] with t h ht
    rwa [hjγ, Real.coe_toNNReal _ ht]
  have hlarge (t : ℝ≥0) (ht : 1 ≤ t) (x : E) : H (t, x) = (φ t (r x)).val := by
    have ht' : (1 : ℝ) ≤ t := ht
    simp [H, max_eq_right ht', max_eq_left (sub_nonpos.mpr ht'), hva, j]
  refine ⟨H, K, hcH, hK, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      obtain ⟨hx, hvx⟩ := hfix h
      exact ⟨hx, by simpa [hv0, hfp hx] using hvx⟩
    · rintro ⟨hx, he⟩
      simp [hzero, j, hfp hx, P, affineProjection_eq_self W piv c hx.2, he]
  · intro x hx
    have hPx : P x = x := affineProjection_eq_self W piv c hx.2
    have hpos : ∀ᶠ y in 𝓝 x, ∀ i, 0 < P y i := by
      apply eventually_all.mpr
      intro i
      have hcont := (continuous_apply i).comp (continuous_affineProjection W piv c)
      exact hcont.continuousAt.eventually
        (lt_mem_nhds (by simpa [P] using (show 0 < P x i by rw [hPx]; exact hx.1 i)))
    filter_upwards [hpos] with y hy
    rw [hzero, show j (r y) = P y from hrpos y (fun i => (hy i).le),
      show (r y).val = P y from hrpos y (fun i => (hy i).le)]
    rw [add_comm (P y) (y - P y), sub_add_cancel]
  · intro t x hh
    obtain ⟨hx, hvx⟩ := hfix hh
    by_cases ht : t = 0
    · subst t
      have hf : G.f x = 0 := by simpa [hv0, hfp hx] using hvx
      have htraj : G.IsTrajectory x (fun _ => x) :=
        ⟨rfl, fun s _ => by rw [hf]; exact hasDerivAt_const s x⟩
      exact ((hd x hx).2 _ htraj).exists.choose_spec
    · have he := hva t (r x)
      rw [hvx, smul_zero, eq_comm, sub_eq_zero] at he
      have hper : φ t (r x) = r x := Subtype.ext he
      have h := periodic_mem_absorbing φ (r x) (S := j ⁻¹' K) (hlate _) (pos_iff_ne_zero.mpr ht)
        hper
      simpa only [mem_preimage, j, hfp hx] using h
  · obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
    have hcompact : IsCompact {x : X | ‖j x‖ ≤ b + 1} :=
      ((class_isClosed W c).isClosedEmbedding_subtypeVal).isCompact_preimage <|
        show IsCompact {x : E | ‖x‖ ≤ b + 1} by
          convert isCompact_closedBall (0 : E) (b + 1) using 1
          ext x
          simp [mem_closedBall]
    obtain ⟨R, -, hR⟩ := bounded_late_images φ hcj hcompact (by
      intro x
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hlate x)
      obtain ⟨k, hk, hmem⟩ := (h.and (eventually_gt_atTop 0)).exists
      refine ⟨k, hmem, (hb _ ?_).trans_lt (lt_add_one _)⟩
      simpa using hk)
    refine ⟨R, fun C hC => ?_⟩
    filter_upwards [hR (r '' C) (hC.image hr), eventually_ge_atTop 1] with k hk hk1 x hx
    rw [hlarge k (by exact_mod_cast hk1)]
    exact hk _ (mem_image_of_mem _ hx)

private theorem compact_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {H : ℝ≥0 × E → E} (hc : Continuous H) {K : Set E} (hK : IsCompact K)
    (hfix : ∀ t x, H (t, x) = x → x ∈ K) {R : ℝ}
    (hlate : ∀ C : Set E, IsCompact C → ∀ᶠ k : ℕ in atTop, ∀ x ∈ C, ‖H (k, x)‖ < R) :
    ∃ (F : E → E) (C : Set E), Continuous F ∧ IsCompact C ∧ EqOn F id Cᶜ ∧
      (∀ x, F x = 0 ↔ H (0, x) = x) ∧
      ∀ x, H (0, x) = x → F =ᶠ[𝓝 x] fun y => y - H (0, y) := by
  obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
  let S := max 0 (max b R) + 1
  have hS : 0 < S := (le_max_left ..).trans_lt (lt_add_one _)
  have hbS : b < S := ((le_max_left ..).trans (le_max_right ..)).trans_lt (lt_add_one _)
  have hRS : R < S := ((le_max_right ..).trans (le_max_right ..)).trans_lt (lt_add_one _)
  obtain ⟨k, hk⟩ := (hlate _ (isCompact_closedBall (0 : E) (S + 2))).exists
  -- Increase the flow time on the first annulus. On the second annulus its image
  -- lies inside the inner ball, so cutting it off introduces no fixed point.
  let α (x : E) := min 1 (max 0 (S + 2 - ‖x‖))
  let τ (x : E) := (k : ℝ≥0) * min 1 (‖x‖ - S).toNNReal
  let F (x : E) := x - α x • H (τ x, x)
  have hτ : Continuous τ := continuous_const.mul (continuous_const.min
    (continuous_real_toNNReal.comp (continuous_norm.sub continuous_const)))
  have hcF : Continuous F := continuous_id.sub
    ((continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))).smul
      (hc.comp (hτ.prodMk continuous_id)))
  have hα {x : E} (h : ‖x‖ ≤ S + 1) : α x = 1 :=
    min_eq_left (le_max_of_le_right (by linarith))
  have hsmall {x : E} (hx : ‖x‖ ≤ S) : F x = x - H (0, x) := by
    simp [F, hα (x := x) (by linarith), τ, Real.toNNReal_of_nonpos (sub_nonpos.mpr hx)]
  have hbig {x : E} (hx : S + 2 ≤ ‖x‖) : F x = x := by
    simp [F, α, max_eq_left (sub_nonpos.mpr hx)]
  refine ⟨F, closedBall 0 (S + 2), hcF, isCompact_closedBall .., ?_, ?_, ?_⟩
  · intro x hx
    exact hbig ((not_le.mp (by simpa [mem_closedBall] using hx)).le)
  · intro x
    constructor
    · intro hf
      by_cases ha : ‖x‖ ≤ S + 1
      · have he : H (τ x, x) = x := by symm; simpa [F, hα ha, sub_eq_zero] using hf
        have hx := hb x (hfix _ _ he)
        exact (sub_eq_zero.mp ((hsmall (hx.trans hbS.le)).symm.trans hf)).symm
      · exfalso
        by_cases h : S + 2 ≤ ‖x‖
        · have hx : x = 0 := (hbig h).symm.trans hf
          simp [hx] at ha
          linarith
        · have ht : τ x = k := by
            have h1 : (1 : ℝ) ≤ ‖x‖ - S := by linarith only [not_le.mp ha]
            simp [τ, min_eq_left (show (1 : ℝ≥0) ≤ (‖x‖ - S).toNNReal by
              simpa using Real.toNNReal_le_toNNReal h1)]
          have he := sub_eq_zero.mp hf
          change x = α x • H (τ x, x) at he
          have hbnd := hk x (by simpa [mem_closedBall] using (lt_of_not_ge h).le)
          have hαpos : 0 ≤ α x := le_min zero_le_one (le_max_left ..)
          have hle : ‖x‖ ≤ ‖H (k, x)‖ := calc
            ‖x‖ = α x * ‖H (k, x)‖ := by
              simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαpos, ht] using congrArg norm he
            _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (min_le_left ..)
          linarith
    · intro hx
      rw [hsmall ((hb x (hfix _ _ hx)).trans hbS.le), hx, sub_self]
  · intro x hx
    exact (continuous_norm.continuousAt.eventually_lt continuousAt_const
      ((hb x (hfix _ _ hx)).trans_lt hbS)).mono fun _ hy => hsmall hy.le

private noncomputable def augmentedDerivative (G : ReactionSystem n ℓ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) (x : Fin n → ℝ) :=
  (matrixCLM (pivotColumns piv)).comp (matrixCLM W) - fderiv ℝ G.f x

private theorem exists_degree_map (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (c : Fin d → ℝ)
    {a : Fin n → ℝ} (ha : a ∈ posClassSet W c) (hdiss : G.Dissipative W)
    (hbd : ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0) :
    ∃ (F : (Fin n → ℝ) → Fin n → ℝ) (C : Set (Fin n → ℝ)), Continuous F ∧ IsCompact C ∧
      EqOn F id Cᶜ ∧ (∀ x, F x = 0 ↔ x ∈ posClassSet W c ∧ G.f x = 0) ∧
      ∀ x, F x = 0 → HasFDerivAt F (augmentedDerivative G W piv x) x := by
  obtain ⟨H, K, hc, hK, hzero, hloc, hfix, R, hlate⟩ := velocity_extension G hG W piv hW c ha hdiss
  obtain ⟨F, C, hF, hC, hout, hz, hd⟩ := compact_perturbation hc hK hfix hlate
  have he (x) : F x = 0 ↔ x ∈ posClassSet W c ∧ G.f x = 0 := by
    rw [hz, hzero]
    constructor
    · rintro ⟨hx, hf⟩
      exact ⟨⟨fun i => (hx.1 i).lt_of_ne' (fun hi => hbd x hx ⟨i, hi⟩ hf), hx.2⟩, hf⟩
    · rintro ⟨hx, hf⟩
      exact ⟨⟨fun i => (hx.1 i).le, hx.2⟩, hf⟩
  refine ⟨F, C, hF, hC, hout, he, fun x hx => ?_⟩
  have heq : F =ᶠ[𝓝 x] fun y => (pivotColumns piv).mulVec (W.mulVec y - c) - G.f y := by
    filter_upwards [hd x ((hz x).mp hx), hloc x ((he x).mp hx).1] with y hy hy'
    rw [hy, hy', affineProjection, ← neg_sub (W.mulVec y) c, Matrix.mulVec_neg]
    abel
  apply HasFDerivAt.congr_of_eventuallyEq _ heq
  exact ((matrixCLM (pivotColumns piv)).hasFDerivAt.comp x
    ((matrixCLM W).hasFDerivAt.sub_const c)).sub
    (((contDiff_f G hG).differentiable one_ne_zero x).hasFDerivAt)

private theorem conservation_augmentedDerivative (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (x u : Fin n → ℝ) :
    W.mulVec (augmentedDerivative G W piv x u) = W.mulVec u := by
  have hd := (matrixCLM W).hasFDerivAt.comp x
    (((contDiff_f G hG).differentiable one_ne_zero x).hasFDerivAt)
  have hz : (fun y => W.mulVec (G.f y)) = fun _ => 0 :=
    funext (conservation_f G W hW.2.1)
  have h : (matrixCLM W).comp (fderiv ℝ G.f x) = 0 := by
    change HasFDerivAt (fun y => W.mulVec (G.f y)) _ x at hd
    rw [hz] at hd
    exact hd.unique (hasFDerivAt_const ..)
  change W.mulVec ((pivotColumns piv).mulVec (W.mulVec u) - fderiv ℝ G.f x u) = W.mulVec u
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, conservation_mul_pivotColumns G.N W piv hW,
    Matrix.one_mulVec, show W.mulVec (fderiv ℝ G.f x u) = 0 from congrArg (fun l => l u) h,
    sub_zero]

private theorem augmentedDerivative_injective (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (x : Fin n → ℝ) (hx : G.Nondegenerate x) :
    Function.Injective (augmentedDerivative G W piv x) := by
  change Function.Injective (augmentedDerivative G W piv x).toLinearMap
  apply LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr ?_)
  intro u hu
  change augmentedDerivative G W piv x u = 0 at hu
  have h := conservation_augmentedDerivative G hG W piv hW x u
  rw [hu, Matrix.mulVec_zero] at h
  change (pivotColumns piv).mulVec (W.mulVec u) - fderiv ℝ G.f x u = 0 at hu
  rw [← h, Matrix.mulVec_zero, zero_sub, neg_eq_zero] at hu
  obtain ⟨v, hv⟩ := mem_range_of_conservation_zero G.N W piv hW u h.symm
  change G.N.mulVec v = u at hv
  exact hv ▸ hx v (hv.symm ▸ hu)

private theorem conservation_rank (N : Matrix (Fin n) (Fin ℓ) ℝ)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) (hW : IsRowReducedConservation N W piv) :
    n - d = N.rank := by
  have he : LinearMap.ker W.mulVecLin = LinearMap.range N.mulVecLin := by
    ext x
    constructor
    · exact mem_range_of_conservation_zero N W piv hW x
    · rintro ⟨v, rfl⟩
      change W.mulVec (N.mulVec v) = 0
      rw [Matrix.mulVec_mulVec, hW.2.1, Matrix.zero_mulVec]
  have hs : LinearMap.range W.mulVecLin = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    refine ⟨(pivotColumns piv).mulVec z, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, conservation_mul_pivotColumns N W piv hW,
      Matrix.one_mulVec]
  have h := W.mulVecLin.finrank_range_add_finrank_ker
  rw [he, hs] at h
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  change n - d = Module.finrank ℝ (LinearMap.range N.mulVecLin)
  omega

private theorem det_augmentedDerivative (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (x : Fin n → ℝ) :
    (augmentedDerivative G W piv x).det = (-1) ^ G.N.rank * (G.M W piv x).det := by
  classical
  let D := augmentedDerivative G W piv x
  let T : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if h : ∃ k, piv k = i then W h.choose j else (1 : Matrix (Fin n) (Fin n) ℝ) i j
  have htri : T.IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    dsimp only [T]
    split_ifs with h
    · exact hW.2.2.2.2.2.1 _ _ (h.choose_spec.symm ▸ hj)
    · simp [hj.ne']
  have hdiag (i) : T i i = 1 := by
    dsimp only [T]
    split_ifs with h
    · exact (congrArg (W h.choose) h.choose_spec.symm).trans (hW.2.2.2.2.1 h.choose)
    · simp
  have hT : T.det = 1 := by simp [Matrix.det_of_isUpperTriangular htri, hdiag]
  let mask (i : Fin n) : ℝ := if ∃ k, piv k = i then 1 else -1
  have hmat : T * LinearMap.toMatrix' D.toLinearMap = Matrix.diagonal mask * G.M W piv x := by
    ext i j
    let u : Fin n → ℝ := Pi.single j 1
    rw [Matrix.diagonal_mul]
    change T.mulVec (D u) i = mask i * G.M W piv x i j
    by_cases hi : ∃ k, piv k = i
    · have hr : T.mulVec (D u) i = W.mulVec (D u) hi.choose := by
        simp only [Matrix.mulVec, dotProduct, T, dite_eq_left hi]
      rw [hr, conservation_augmentedDerivative G hG W piv hW, Matrix.mulVec_single_one]
      simp [mask, ReactionSystem.M, hi, Matrix.col]
    · have hr : T.mulVec (D u) i = D u i := by
        simpa only [Matrix.mulVec, dotProduct, T, dite_eq_right hi] using
          congrFun (Matrix.one_mulVec (D u)) i
      have hn : (pivotColumns piv).mulVec (W.mulVec u) i = 0 := by
        have hp (j) : piv j ≠ i := fun h => hi ⟨j, h⟩
        simp [Matrix.mulVec, dotProduct, pivotColumns, hp]
      rw [hr]
      change (pivotColumns piv).mulVec (W.mulVec u) i - _ = _
      rw [hn]
      simp [mask, ReactionSystem.M, hi, u]
  let P := Finset.univ.image piv
  have hmask (i) : mask i = if i ∈ P then 1 else -1 := by simp [mask, P]
  have hc : P.card = d := by simp [P, Finset.card_image_of_injective _ hW.2.2.2.1.injective]
  have hprod : ∏ i, mask i = (-1) ^ G.N.rank := by
    simp_rw [hmask]
    rw [Finset.prod_ite]
    simp [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ P),
      hc, conservation_rank G.N W piv hW]
  have h := congrArg Matrix.det hmat
  rwa [Matrix.det_mul, Matrix.det_mul, hT, one_mul, LinearMap.det_toMatrix', Matrix.det_diagonal,
    hprod] at h

private theorem cardinal_of_signed_count {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (h : (∑ z, if p z then 1 else -1 : ℝ) = 1) (hn : ∃ z, ¬p z) :
    3 ≤ Fintype.card α ∧ Odd (Fintype.card α) := by
  let A := Finset.univ.filter p
  let B := Finset.univ.filter (fun i => ¬p i)
  have he : (A.card : ℝ) - B.card = 1 := by
    simpa [Finset.sum_ite, A, B, sub_eq_add_neg] using h
  have he' : A.card = B.card + 1 := by
    exact_mod_cast (show (A.card : ℝ) = B.card + 1 by linarith)
  have hc : A.card + B.card = Fintype.card α :=
    Finset.card_filter_add_card_filter_not ..
  have hb : 0 < B.card := by
    obtain ⟨z, hz⟩ := hn
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  exact ⟨by omega, B.card, by omega⟩

/-- **Multistationarity criterion** (Conradi, Feliu, Mincheva and Wiuf 2017, Theorem 1 (B′);
Supporting Information, Theorem 4): for an admissible reaction system (`C¹` rates, nonnegative on
the nonnegative orthant, satisfying condition (22)) with stoichiometric matrix of rank `s`, a
row-reduced conservation matrix `W` with pivots `piv`, and `c` with `P_c^+ ≠ ∅`, if the semiflow is
dissipative, there are no boundary equilibria in `P_c`, and `sign det M(x₁) = (-1)^{s+1}` at some
positive equilibrium `x₁ ∈ P_c^+`, then there are two distinct positive equilibria in `P_c`, at
least one positive equilibrium in `P_c` is nondegenerate, and if every positive equilibrium in `P_c`
is nondegenerate then the set of positive equilibria in `P_c` is finite with an odd number `≥ 3` of
elements.

Source: Conradi, Feliu, Mincheva and Wiuf (2017), arXiv:1608.03993, Theorem 1 (B′)
(Supporting Information, Theorem 4). -/
public theorem multiple_equilibria (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (c : Fin d → ℝ)
    (hne : (posClassSet W c).Nonempty) (hdiss : G.Dissipative W)
    (hbd : ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    (x₁ : Fin n → ℝ) (hx₁ : x₁ ∈ posClassSet W c) (hf₁ : G.f x₁ = 0)
    (hsign : SignType.sign (G.M W piv x₁).det = (-1) ^ (G.N.rank + 1)) :
    (∃ x ∈ posClassSet W c, ∃ y ∈ posClassSet W c, x ≠ y ∧ G.f x = 0 ∧ G.f y = 0) ∧
      (∃ x ∈ posClassSet W c, G.f x = 0 ∧ G.Nondegenerate x) ∧
      ((∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x) →
        ∃ E : Finset (Fin n → ℝ), (∀ x, x ∈ E ↔ x ∈ posClassSet W c ∧ G.f x = 0) ∧
          3 ≤ E.card ∧ Odd E.card) := by
  classical
  let D := augmentedDerivative G W piv
  have hneg : (D x₁).det < 0 := by
    rw [← sign_eq_neg_one_iff, det_augmentedDerivative G hG W piv hW, sign_mul,
      sign_pow, hsign, pow_succ, ← mul_assoc]
    rw [show SignType.sign (-1 : ℝ) = -1 by norm_num, ← mul_pow]
    simp
  have hxnd : G.Nondegenerate x₁ := by
    apply nondegenerate_of_det_ne_zero G W piv hW.2.1
    intro hz
    have he := det_augmentedDerivative G hG W piv hW x₁
    rw [hz, mul_zero] at he
    exact hneg.ne he
  have hcount (hall : ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x) :
      ∃ E : Finset (Fin n → ℝ), (∀ x, x ∈ E ↔ x ∈ posClassSet W c ∧ G.f x = 0) ∧
        3 ≤ E.card ∧ Odd E.card := by
    cases n with
    | zero =>
      have he : (D x₁).det = 1 := by
        change LinearMap.det (D x₁).toLinearMap = 1
        rw [← LinearMap.det_toMatrix']
        exact Matrix.det_isEmpty
      linarith
    | succ k =>
      obtain ⟨F, C, hF, hC, hout, hz, hd⟩ := exists_degree_map G hG W piv hW c hx₁ hdiss hbd
      let Z := (finite_equilibria G hG W piv hW c hne hdiss hbd hall).toFinset
      have hZ (x) : x ∈ Z ↔ x ∈ posClassSet W c ∧ G.f x = 0 := Set.Finite.mem_toFinset _
      have hinj (z : Z) : Function.Injective (D z) :=
        augmentedDerivative_injective G hG W piv hW _ (hall _ ((hZ _).mp z.property).1
          ((hZ _).mp z.property).2)
      let L (z : Z) :=
        (LinearEquiv.ofInjectiveEndo (D z).toLinearMap (hinj z)).toContinuousLinearEquiv
      have hL (z : Z) : (L z).toContinuousLinearMap = D z := rfl
      have hsum := signed_count hF hC hout Z (fun x => (hZ x).trans (hz x).symm) L
        (fun z => hL z ▸ hd _ ((hz _).mpr ((hZ _).mp z.property)))
      let z₁ : Z := ⟨x₁, (hZ _).mpr ⟨hx₁, hf₁⟩⟩
      have hn : ¬0 < (L z₁).toContinuousLinearMap.det := hneg.not_gt
      have hncard := cardinal_of_signed_count (fun z : Z => 0 < (L z).toContinuousLinearMap.det)
        hsum ⟨z₁, hn⟩
      exact ⟨Z, hZ, by simpa only [Fintype.card_coe] using hncard⟩
  refine ⟨?_, ⟨x₁, hx₁, hf₁, hxnd⟩, hcount⟩
  by_cases hall : ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x
  · obtain ⟨E, hE, hthree, -⟩ := hcount hall
    obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < E.card)
    exact ⟨x, ((hE x).mp hx).1, y, ((hE y).mp hy).1, hxy, ((hE x).mp hx).2, ((hE y).mp hy).2⟩
  · push Not at hall
    obtain ⟨y, hy, hfy, hnd⟩ := hall
    exact ⟨x₁, hx₁, y, hy, fun he => hnd (he ▸ hxnd), hf₁, hfy⟩

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
