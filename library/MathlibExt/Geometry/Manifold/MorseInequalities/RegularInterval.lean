/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.MorseInequalities.Basic
public import MathlibExt.Geometry.MorseTheorySharedDefs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import MathlibExt.AlgebraicTopology.SingularHomology.EilenbergSteenrod
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerData
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerGrading

/-!
# Sublevel sets across an interval of regular values

Let $M$ be a compact Hausdorff smooth manifold without boundary, modelled on a
finite-dimensional real vector space, and let $g : M \to \mathbb{R}$ be smooth. Write
$M^t = \{x \in M \mid g(x) \le t\}$ for the sublevel sets. If $a \le b$ and $g$ has no critical
point in $g^{-1}[a, b]$, then the relative real singular homology
$H_k(M^b, M^a; \mathbb{R})$ vanishes in every degree.

This is the homological content of Milnor's Theorem 3.1, which states that $M^a$ is then a
deformation retract of $M^b$ (indeed $M^a$ and $M^b$ are diffeomorphic).

## Strategy

We follow Milnor's proof, with a gradient-like vector field in place of the rescaled gradient.

1. A partition of unity glues local vector fields into a $C^1$ vector field $v$ with
   $dg(v) \le 0$ everywhere and $dg(v) \le -1$ on the compact set $K = g^{-1}[a, b]$. Near a point
   of $K$ the local field is a constant vector in a trivialization of the tangent bundle, chosen so
   that $dg$ of it is $-2$ at the point; away from $K$ it is zero.
2. On a compact manifold the flow $\Phi$ of $v$ is defined on all of $\mathbb{R} \times M$ and is
   continuous.
3. Along an integral curve $\gamma$, $(g \circ \gamma)' = dg(v)$, so $g \circ \gamma$ decreases,
   and decreases at rate at least $1$ while $\gamma$ stays in $K$. Hence for $a < g(x) \le b$ the
   point $\Phi(g(x) - a, x)$ lies in $M^a$.
4. The map $r(s, x) = \Phi(s \max(0, g(x) - a), x)$ is a homotopy of maps of pairs
   $(M^b, M^a) \to (M^b, M^a)$ from the identity to a map sending $M^b$ into $M^a$. The latter
   factors through the pair $(M^b, M^b)$, whose relative homology vanishes, so the identity of
   $H_k(M^b, M^a; \mathbb{R})$ is zero.

## References

* [J. Milnor, *Morse Theory* (§3, Theorem 3.1 and its proof)][milnor1963morse]
-/

@[expose] public section

open scoped ContDiff Manifold Topology

open Set CategoryTheory Limits AlgebraicTopology Bundle

namespace MathlibExt.Geometry.Manifold.MorseInequalities

open MathlibExt.Geometry.MorseTheoryShared

section Homology

-- A deformation of `X` that keeps `X ∩ A` in `A` and ends inside `A` kills the relative homology.
private lemma isAcyclicPair_of_deformation {M : Type} [TopologicalSpace M] {X A : Set M}
    (R : ℝ × M → M) (hR : Continuous R) (hR0 : ∀ x, R (0, x) = x)
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, R (s, x) ∈ X)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, x ∈ A → R (s, x) ∈ A)
    (h1 : ∀ x ∈ X, R (1, x) ∈ A) : IsAcyclicPair X A := by
  intro k
  let P := TopPair.ofSubset (X := TopCat.of X) {x : X | (x : M) ∈ A}
  let Q := TopPair.ofSubset (X := TopCat.of X) (univ : Set X)
  have hRX : Continuous fun x : X ↦ (⟨R (1, x), hX 1 ⟨zero_le_one, le_rfl⟩ x x.2⟩ : X) :=
    (hR.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  let ρ : C(X, X) := ⟨fun x ↦ ⟨R (1, x), hX 1 ⟨zero_le_one, le_rfl⟩ x x.2⟩, hRX⟩
  let i : P ⟶ Q := TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, trivial⟩, continuous_subtype_val.subtype_mk _⟩) (by ext; rfl)
  let j : Q ⟶ P := TopPair.ofHom (TopCat.ofHom ρ)
    (TopCat.ofHom ⟨fun x ↦ ⟨ρ x.1, h1 _ x.1.2⟩,
      (hRX.comp continuous_subtype_val).subtype_mk _⟩) (by ext; rfl)
  let F : TopPair.Homotopy (𝟙 P) (i ≫ j) :=
    { fst :=
        { toFun := fun z ↦
            let y : X := z.2
            ⟨R (z.1, y.1), hX z.1 z.1.2 _ y.2⟩
          continuous_toFun := (hR.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun x ↦ Subtype.ext (hR0 _)
          map_one_left := fun x ↦ rfl }
      snd :=
        { toFun := fun z ↦
            let y : {x : X | (x : M) ∈ A} := z.2
            ⟨⟨R (z.1, y.1.1), hX z.1 z.1.2 _ y.1.2⟩, hA z.1 z.1.2 _ y.1.2 y.2⟩
          continuous_toFun := ((hR.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk
              _).subtype_mk _
          map_zero_left := fun x ↦ Subtype.ext (Subtype.ext (hR0 _))
          map_one_left := fun x ↦ rfl }
      w := rfl }
  have e1 := relativeSingularHomologyFunctor_map_eq_of_homotopy (C := ModuleCat.{0} ℝ)
    (ModuleCat.of ℝ ℝ) F k
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp] at e1
  have hQ : IsZero ((relativeSingularHomologyFunctor (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k).obj
      Q) := by
    let c : Q.snd ≅ Q.fst := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
    have : IsIso Q.map := c.isIso_hom
    let Hd := singularHomologyIntData (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ)
    have hz := TopPair.HomologyTheoryData.IsExact.isZero_relative_of_isIso_map Hd (k : ℤ) Q
    exact hz.of_iso
      ((relativeSingularHomologyNatToIntIso (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k).app Q).symm
  rw [IsZero.iff_id_eq_zero]
  exact e1.trans (by rw [hQ.eq_of_src
    ((relativeSingularHomologyFunctor (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k).map j) 0,
    Limits.comp_zero])

end Homology

section RealLine

-- A function with nonpositive derivative, at most `-1` while its value lies in `[a, b]`,
-- drops from `h 0 ≤ b` to at most `a` by time `h 0 - a`.
private lemma le_of_hasDerivAt_le {h d : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (d t) t)
    (hle : ∀ t, d t ≤ 0) {a b : ℝ} (hK : ∀ t, a ≤ h t → h t ≤ b → d t ≤ -1) (hb : h 0 ≤ b)
    (hT : 0 ≤ h 0 - a) : h (h 0 - a) ≤ a := by
  have hanti : Antitone h := antitone_of_deriv_nonpos (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv ▸ hle t)
  by_contra hc
  rw [not_le] at hc
  have hd' : ∀ t, HasDerivAt (fun t ↦ h t + t) (d t + 1) t := fun t ↦ (hd t).add (hasDerivAt_id' t)
  have hf : AntitoneOn (fun t ↦ h t + t) (Icc 0 (h 0 - a)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ ↦ (hd' t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hd' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd' t).deriv]
      have : d t ≤ -1 := hK t (hc.le.trans (hanti ht.2.le)) ((hanti ht.1.le).trans hb)
      linarith
  have := hf ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only at this
  linarith

end RealLine

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
-- The derivative of `g` at `x` in the direction `w`, as a real number.
private noncomputable def slope (g : M → ℝ) (x : M) (w : TangentSpace I x) : ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) g x w

omit [FiniteDimensional ℝ E] in
-- Near a regular point there is a `C¹` local vector field along which `g` decreases at rate `≥ 1`.
private lemma exists_local_descent {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (x₀ : M)
    (hx₀ : mfderiv I 𝓘(ℝ, ℝ) g x₀ ≠ 0) :
    ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1 (fun x ↦ TotalSpace.mk' E x (s x)) U ∧
      ∀ y ∈ U, slope I g y (s y) ≤ -1 := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨u₀, hu₀⟩ : ∃ u, slope I g x₀ u ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx₀ (ContinuousLinearMap.ext h)
  set c : ℝ := slope I g x₀ u₀
  let u : TangentSpace I x₀ := (-2 / c) • u₀
  have hu : slope I g x₀ u = -2 := by
    change slope I g x₀ ((-2 / c) • u₀) = -2
    unfold slope
    rw [map_smul]
    change (-2 / c) * c = -2
    rw [div_mul_cancel₀ _ hu₀]
  let w : E := (e ⟨x₀, u⟩).2
  let s : (x : M) → TangentSpace I x := fun x ↦ e.symm x w
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1 (fun x ↦ TotalSpace.mk' E x (s x)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff]
    exact (contMDiffOn_const (c := w)).congr fun x hx ↦ by simp [s, e.apply_mk_symm hx]
  let φ : M → ℝ := fun x ↦ slope I g x (s x)
  have hφ : ContinuousOn φ e.baseSet := by
    have h1 : Continuous (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ p.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := 0) ℝ 𝓘(ℝ, ℝ)).continuous
    have h2 := hg.continuous_tangentMap (by norm_num)
    exact (h1.comp h2).comp_continuousOn hs.continuousOn
  have hφx₀ : φ x₀ = -2 := by
    change slope I g x₀ (e.symm x₀ (e ⟨x₀, u⟩).2) = -2
    rw [e.symm_apply_apply_mk hx₀e, hu]
  refine ⟨e.baseSet ∩ φ ⁻¹' Iio (-1), ?_, s, hs.mono inter_subset_left,
    fun y hy ↦ le_of_lt hy.2⟩
  exact Filter.inter_mem (e.open_baseSet.mem_nhds hx₀e)
    ((hφ.continuousAt (e.open_baseSet.mem_nhds hx₀e)) (Iio_mem_nhds (by rw [hφx₀]; norm_num)))

-- A global `C¹` vector field along which `g` never increases and decreases at rate `≥ 1` on `K`.
private lemma exists_descent_field [CompactSpace M] [T2Space M] {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {K : Set M} (hK : IsClosed K)
    (hreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) g x ≠ 0) :
    ∃ v : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (fun x ↦ TotalSpace.mk' E x (v x)) ∧
      (∀ x, slope I g x (v x) ≤ 0) ∧
      ∀ x ∈ K, slope I g x (v x) ≤ -1 := by
  let t : (x : M) → Set (TangentSpace I x) := fun x ↦
    {w | slope I g x w ≤ 0 ∧ (x ∈ K → slope I g x w ≤ -1)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x w₁ hw₁ w₂ hw₂ α β hα hβ hαβ
    have key : slope I g x (α • w₁ + β • w₂) =
        α * slope I g x w₁ + β * slope I g x w₂ := by
      unfold slope
      rw [map_add, map_smul, map_smul]
      rfl
    refine ⟨?_, fun hx ↦ ?_⟩
    · rw [key]
      nlinarith [hw₁.1, hw₂.1]
    · rw [key]
      nlinarith [hw₁.2 hx, hw₂.2 hx]
  have Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : ℕ∞) (fun x ↦ TotalSpace.mk' E x (s x)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · obtain ⟨U, hU, s, hs, hsU⟩ := exists_local_descent hg x₀ (hreg x₀ hx₀)
      exact ⟨U, hU, s, hs, fun y hy ↦ ⟨(hsU y hy).trans (by norm_num), fun _ ↦ hsU y hy⟩⟩
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ ↦ 0,
        (contMDiff_zeroSection (𝕜 := ℝ) (E := TangentSpace I) (F := E) (IB := I)).contMDiffOn,
        fun y hy ↦ ⟨le_of_eq ?_, fun h ↦ absurd h hy⟩⟩
      unfold slope
      exact map_zero _
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I) t ht
    Hloc
  exact ⟨fun x ↦ s x, s.contMDiff, fun x ↦ (hs x).1, fun x hx ↦ (hs x).2 hx⟩

variable [I.Boundaryless] [CompactSpace M] [T2Space M]

-- The derivative of `g` along an integral curve of a complete field.
private lemma hasDerivAt_comp_maximalMIntegralCurve {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) (t : ℝ) :
    HasDerivAt (fun t ↦ g (maximalMIntegralCurve v x t))
      (slope I g (maximalMIntegralCurve v x t) (v (maximalMIntegralCurve v x t))) t := by
  have hdom := maximalMIntegralCurveDomain_eq_univ_of_hasCompactSupport hv
    (HasCompactSupport.of_compactSpace _) x
  have hγ := isMIntegralCurveOn_maximalMIntegralCurve hv x
  rw [hdom] at hγ
  have h1 := hasMFDerivWithinAt_univ.mp (hγ t trivial)
  have h2 := (hg.mdifferentiableAt (by simp)
    (x := maximalMIntegralCurve v x t)).hasMFDerivAt
  set p := maximalMIntegralCurve v x t
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ maximalMIntegralCurve v x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (slope I g p (v p))) := by
    refine (h2.comp t h1).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    change slope I g p ((show ℝ from r) • v p) = (show ℝ from r) * slope I g p (v p)
    unfold slope
    rw [map_smul]
    rfl
  exact hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp h3)

end Geometry

/-- **Regular-interval lemma for real homology.** Let $M$ be a compact Hausdorff smooth manifold
without boundary, modelled on a finite-dimensional real vector space, and let
$g : M \to \mathbb{R}$ be smooth. Let $a, b \in \mathbb{R}$ and suppose $g$ has no critical
point in $g^{-1}[a, b]$. Then, writing $M^t = \{x \mid g(x) \le t\}$,
$$H_k(M^b, M^a; \mathbb{R}) = 0 \quad \text{for every } k \in \mathbb{N}.$$

Source: [J. Milnor, *Morse Theory* (§3, Theorem 3.1)][milnor1963morse]. -/
theorem isAcyclicPair_sublevel_of_noCritical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {g : M → ℝ}
    (hg : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ g) {a b : ℝ}
    (hreg : ∀ x, a ≤ g x → g x ≤ b → ¬ IsCriticalPoint I g x) :
    IsAcyclicPair {x | g x ≤ b} {x | g x ≤ a} := by
  have hgc : Continuous g := hg.continuous
  obtain ⟨v, hv, hle, hK⟩ := exists_descent_field hg (K := {x | a ≤ g x ∧ g x ≤ b})
    ((isClosed_le continuous_const hgc).inter (isClosed_le hgc continuous_const))
    (fun x hx ↦ hreg x hx.1 hx.2)
  have hv' : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv
  have hΦ : Continuous (maximalMFlow v) := by
    rw [← continuousOn_univ, ← maximalMFlowDomain_eq_univ_of_compactSpace hv']
    exact continuousOn_maximalMFlow hv'
  -- Facts about a single trajectory started in `M^b`.
  have hanti : ∀ x, Antitone (fun t ↦ g (maximalMIntegralCurve v x t)) := fun x ↦
    antitone_of_deriv_nonpos
      (fun t ↦ (hasDerivAt_comp_maximalMIntegralCurve hg hv' x t).differentiableAt)
      (fun t ↦ (hasDerivAt_comp_maximalMIntegralCurve hg hv' x t).deriv ▸ hle _)
  have hdrop : ∀ x, g x ≤ b → a < g x → g (maximalMIntegralCurve v x (g x - a)) ≤ a := by
    intro x hxb hxa
    have := le_of_hasDerivAt_le (h := fun t ↦ g (maximalMIntegralCurve v x t))
      (hasDerivAt_comp_maximalMIntegralCurve hg hv' x) (fun t ↦ hle _)
      (fun t h₁ h₂ ↦ hK _ ⟨h₁, h₂⟩) (by simpa using hxb) (by simpa using hxa.le)
    simpa using this
  let T : M → ℝ := fun x ↦ max 0 (g x - a)
  let R : ℝ × M → M := fun q ↦ maximalMFlow v (q.1 * T q.2, q.2)
  have hR : Continuous R := hΦ.comp (by fun_prop)
  have hRa : ∀ s x, g x ≤ a → R (s, x) = x := by
    intro s x hx
    simp [R, T, max_eq_left (sub_nonpos.mpr hx)]
  refine isAcyclicPair_of_deformation R hR (fun x ↦ by simp [R]) ?_ ?_ ?_
  · intro s hs x hx
    have h0 : 0 ≤ s * T x := mul_nonneg hs.1 (le_max_left _ _)
    have := hanti x h0
    simp only [maximalMIntegralCurve_zero] at this
    exact this.trans hx
  · intro s _ x _ hx
    rw [hRa s x hx]
    exact hx
  · intro x hx
    by_cases hxa : g x ≤ a
    · rw [hRa 1 x hxa]
      exact hxa
    · rw [not_le] at hxa
      have hT : T x = g x - a := max_eq_right (sub_nonneg.mpr hxa.le)
      change g (maximalMFlow v (1 * T x, x)) ≤ a
      rw [one_mul, hT, maximalMFlow_apply]
      exact hdrop x hx hxa

end MathlibExt.Geometry.Manifold.MorseInequalities
