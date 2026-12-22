/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GlobalDeterminantCriterion.Euclidean
public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanPair.FlowHomotopy

/-!
# The global determinant criterion

For an admissible reaction system with a row-reduced conservation matrix, a dissipative semiflow
and no boundary equilibria in the classes with positive points, if `det M(x)` has the sign
`(-1)^rank(N)` at every positive point, then every such class has exactly one positive
equilibrium, and it is nondegenerate.

## Proof

Nondegeneracy follows from `det M(x) ≠ 0`. For uniqueness and existence, parametrize the class
`P_c` by its non-pivot coordinates in Euclidean space, where it becomes a closed convex set `P`
carrying a semiflow `Φ` with generator `F`, and `det M` becomes the Jacobian determinant of `F`.

* Dissipativity gives a compact set `A ⊆ P` absorbing every compact subset of `P`. All
  equilibria and all fixed points of the time-`τ` maps lie in `A`; this uses a return-time
  argument, not a convex absorbing set.
* With `r` the nearest-point retraction onto `P`, the zeros of
  `G₀ v = (v - r v) - F (r v)` are the equilibria. The map `G₀` is deformed through
  `v ↦ (v - r v) + τ⁻¹ (r v - Φ_τ (r v))`, whose zeros are fixed points of `Φ_τ`, and then to
  `v ↦ v - p`. This is done inside a ball `B(p, R) ⊇ A`, after composing with the radial
  retraction onto the closed ball.
* So `G₀` and `v ↦ v - p` induce the same map on `H_s(ℝˢ, ℝˢ ∖ closedBall p R)`, which carries a
  generator to a generator. The equilibria are finitely many and nondegenerate, and their
  Jacobians are joined by Jacobians along segments of the convex positive class. Excision and
  additivity then write the same map as their number times one local contribution. Hence there
  is exactly one equilibrium.

The sign of the determinant enters only through `det M(x) ≠ 0`.

## References

* [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
  multistationarity* (main text, Eqs. (2)–(6), Theorem 1 and Corollary
  1)][conradi2017multistationarity]
* [C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, *Identifying parameter regions for
  multistationarity* (Supporting Information, §3.2, Definition 2, and §3.3, proof of Theorem
  3)][conradi2017multistationarity]
* [A. Hatcher, *Algebraic Topology* (§2.2, Proposition 2.30, p. 136)][hatcher2022online]
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MathlibExt.AlgebraicTopology.EuclideanPair

namespace WantedExt.Biology.GlobalDeterminantCriterionWanted

open WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

/-- **Global determinant criterion**: for an admissible reaction system with a row-reduced
conservation matrix `W` and pivots `piv`, assume the semiflow is dissipative and every class
`P_c` whose positive part is nonempty has no boundary equilibria. If
`sign det M(x) = (-1)^rank(N)` at every strictly positive point, then every such class contains
exactly one positive equilibrium, and it is nondegenerate.

Source: C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
multistationarity", PLoS Computational Biology 13 (2017), e1005751, Eqs. (2)-(6), Theorem 1
and Corollary 1, https://doi.org/10.1371/journal.pcbi.1005751. -/
public theorem existsUnique_equilibrium_in_every_class {n ℓ d : ℕ}
    (G : ReactionSystem n ℓ) (hG : G.Admissible)
    (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (hW : IsRowReducedConservation G.N W piv) (hdiss : G.Dissipative W)
    (hbd : ∀ c : Fin d → ℝ, (posClassSet W c).Nonempty →
      ∀ x ∈ classSet W c, (∃ i, x i = 0) → G.f x ≠ 0)
    (hsign : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      SignType.sign (G.M W piv x).det = (-1) ^ G.N.rank) :
    ∀ c : Fin d → ℝ, (posClassSet W c).Nonempty →
      (∃! x, x ∈ posClassSet W c ∧ G.f x = 0) ∧
        ∀ x ∈ posClassSet W c, G.f x = 0 → G.Nondegenerate x := by
  intro c hc
  have hWN : W * G.N = 0 := hW.2.1
  have hdet : ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → (G.M W piv x).det ≠ 0 := by
    intro x hx h
    have := hsign x hx
    rw [h, sign_zero] at this
    exact pow_ne_zero _ (by decide : (-1 : SignType) ≠ 0) this.symm
  refine ⟨?_, fun x hx _ => ReactionSystem.nondegenerate_of_det_M_ne_zero G hWN x (hdet x hx.1)⟩
  obtain ⟨K, hKc, hK, hdissc⟩ := hdiss c hc
  have hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y := fun x hx => (hdissc x hx).1
  have habs : ∀ x ∈ classSet W c, ∀ᶠ t in atTop, G.flow t x ∈ K := fun x hx =>
    (hdissc x hx).2 _ (G.isTrajectory_flow (hex x hx))
  obtain ⟨x₀, hx₀⟩ := hc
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
  obtain ⟨A, hAc, hAP, hKA, habsA⟩ := exists_absorbingV hG hW hex habs hK hKc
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
    have := hKball (hFK _ hu hF)
    rw [mem_ball, dist_ballRet_of_not_mem hR hv] at this
    exact lt_irrefl _ this
  have hτ : MapsTo (translate p) (closedBall p R)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin (classDim piv))))ᶜ := by
    intro v hv h
    apply hv
    rw [show v = p by simpa [sub_eq_zero] using h]
    exact mem_closedBall_self hR.le
  have hJτ := D.Hs_map_G0_eq hpP hR hT hKball hFK hΦK hΦT hB hτ
  -- the zeros
  set Zset := {v | v ∈ PV W piv c ∧ FV G W piv c v = 0} with hZsetdef
  have hZU : Zset ⊆ UV W piv c := by
    intro v hv i
    have hx := mem_classSet_xOf hW hv.1
    have hf : G.f (xOf W piv c v) = 0 := (FV_eq_zero_iff hW hWN v).1 hv.2
    by_contra hneg
    have h0 : xOf W piv c v i = 0 := le_antisymm (not_lt.1 hneg) (hx.1 i)
    exact hbd c ⟨x₀, hx₀⟩ _ hx ⟨i, h0⟩ hf
  have hZK : Zset ⊆ vOf piv '' K := fun v hv => hFK v hv.1 hv.2
  have hZclosed : IsClosed Zset :=
    isClosed_PV.inter (isClosed_eq (contDiff_FV hG).continuous continuous_const)
  have hZcpt : IsCompact Zset := (hK.image continuous_vOf).of_isClosed_subset hZclosed hZK
  have hderiv : ∀ z ∈ Zset, HasFDerivAt (FV G W piv c) (fderiv ℝ (FV G W piv c) z) z :=
    fun z _ => ((contDiff_FV hG).differentiable one_ne_zero z).hasFDerivAt
  have hinjZ : ∀ z ∈ UV W piv c, Function.Injective (fderiv ℝ (FV G W piv c) z) :=
    fun z hz => injective_fderiv_FV hG hW (hdet _ hz)
  have hdisc : IsDiscrete Zset := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun z hz => ?_
    obtain ⟨L, -, hL⟩ := (LinearMap.injective_iff_antilipschitz
      (fderiv ℝ (FV G W piv c) z).toLinearMap).1 (hinjZ z (hZU hz))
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
    have hzU := hZU ((Set.Finite.mem_toFinset hfin).1 hz)
    have hz'U := hZU ((Set.Finite.mem_toFinset hfin).1 hz')
    have hcont : Continuous (fderiv ℝ (FV G W piv c)) :=
      (contDiff_FV hG).continuous_fderiv one_ne_zero
    refine ⟨⟨fun t => -(fderiv ℝ (FV G W piv c) ((1 - (t : ℝ)) • z + (t : ℝ) • z')),
      by fun_prop⟩, by simp, by simp, fun t => ?_⟩
    have hmem : (1 - (t : ℝ)) • z + (t : ℝ) • z' ∈ UV W piv c :=
      convex_UV hzU hz'U (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    intro a b hab
    exact hinjZ _ hmem (neg_injective hab)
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

end WantedExt.Biology.GlobalDeterminantCriterionWanted
