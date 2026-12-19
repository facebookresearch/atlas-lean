/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothBundleLocalCoordinates
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Native smooth bundle section calculus

For a smooth complex vector bundle over a manifold modelled on `ℂⁿ`, sections that are real-smooth
in each frame are closed under zero, addition, constant complex scalar multiplication, and
restriction to open subsets. On each open intersection of a section domain with a frame, the
connection formula `d s + A s` has the corresponding linearity and restriction laws. The
matrix-valued coefficient `A` is arbitrary; no flatness or regularity of `A` is needed.

## References

* The coordinate calculation follows the linear coordinate-change argument of
  `native_smooth_bundle_section_multiplication` in
  `MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeSmoothBundleSectionMultiplication`.
* Carlos Simpson, *The Hodge filtration on nonabelian cohomology*, 1996, §2,
  https://arxiv.org/abs/alg-geom/9604005, provides background on connections and horizontal
  sections. The local calculation here is not a numbered result of that paper.
-/

open TopologicalSpace Set
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {r : ℕ} (B : SmoothComplexBundle n M r)

private theorem coordinates_zero (i : Fin B.count) (U : Opens M) :
    coordinateSection B i U 0 = 0 := by
  classical
  funext x
  by_cases hx : x ∈ U
  · simp only [coordinateSection, dite_eq_left hx, VectorBundleCore.localTriv_apply]
    exact map_zero (B.core.coordChange (B.core.indexAt x) i x)
  · simp [coordinateSection, hx]

private theorem coordinates_add (i : Fin B.count) (U : Opens M) (s t : RoughSection B U) :
    coordinateSection B i U (s + t) = coordinateSection B i U s + coordinateSection B i U t := by
  classical
  funext x
  by_cases hx : x ∈ U
  · simp only [coordinateSection, dite_eq_left hx, VectorBundleCore.localTriv_apply, Pi.add_apply]
    exact map_add (B.core.coordChange (B.core.indexAt x) i x) _ _
  · simp [coordinateSection, hx]

private theorem coordinates_smul (i : Fin B.count) (U : Opens M) (c : ℂ) (s : RoughSection B U) :
    coordinateSection B i U (c • s) = c • coordinateSection B i U s := by
  classical
  funext x
  by_cases hx : x ∈ U
  · simp only [coordinateSection, dite_eq_left hx, VectorBundleCore.localTriv_apply, Pi.smul_apply]
    exact map_smul (B.core.coordChange (B.core.indexAt x) i x) c _
  · simp [coordinateSection, hx]

private theorem coordinates_restrict_repr (i : Fin B.count) {U V : Opens M} (h : V ≤ U)
    (s : RoughSection B U) (x : V) (hx : x.val ∈ B.core.baseSet i) :
    coordinateSection B i U s x.val =
      ((B.core.localTriv i) ⟨x.val, restrictSection B h s x⟩).2 := by
  classical
  refine localTriv_restrictSection B i h s (coordinateSection B i U s) ?_ x hx
  intro y _
  simp only [coordinateSection, dite_eq_left y.property]

/-- **Native smooth bundle section calculus.** Let $M$ be a topological space with charts to
$\mathbb C^n$, not assumed smoothly compatible, and let $B$ be a rank-$r$ complex vector bundle on
$M$ given by finitely many local trivializations $i$ over open sets $U_i$, with real $C^\infty$
transition maps on the overlaps. Call a section $s$ of $B$ over an open set $U$ smooth when, for
each $i$, its coordinate function $s_i$ in trivialization $i$ is real $C^\infty$ on $U \cap U_i$,
read in the chosen charts of $M$. Let $A$ assign to each trivialization $i$, point $x \in M$ and
vector $u \in \mathbb C^n$ an $r \times r$ complex matrix $A_i(x, u)$, with no further condition,
and for $x \in U \cap U_i$ set $(\nabla_u s)_i(x) = Ds_i(x)(u) + A_i(x, u)\, s_i(x)$, where
$Ds_i(x)$ is the real derivative of the coordinate representative of $s_i$ in the chosen chart of
$M$ at $x$, within the image of $U \cap U_i$. These base charts are the charts that $M$ assigns to
its points, not the bundle trivializations indexed by $i$. Then over every open set the zero section
is smooth, and sums, constant complex multiples and restrictions to smaller open sets of smooth
sections are smooth. In every trivialization $i$, $\nabla_u$ vanishes on the zero section and, on
smooth sections, is additive, commutes with multiplication by a constant complex scalar, and
commutes with restriction: for an open $V \subseteq U$ and $x \in V \cap U_i$, $\nabla_u$ of the
restriction of $s$ to $V$ takes at $x$ the value $(\nabla_u s)_i(x)$. -/
public theorem native_smooth_bundle_section_calculus {r : ℕ} (B : SmoothComplexBundle n M r)
    (A : OneFormValue B) : SectionCalculus B A where
  smooth_zero U i := by
    rw [coordinates_zero]
    exact contMDiffOn_const
  smooth_add U s t hs ht i := by
    rw [coordinates_add]
    exact (hs i).add (ht i)
  smooth_smul U c s hs i := by
    rw [coordinates_smul]
    let L : FiberCoordinates r →L[ℝ] FiberCoordinates r := c • ContinuousLinearMap.id ℝ _
    exact L.contMDiff.comp_contMDiffOn (hs i)
  smooth_restrict U V h s hs := by
    apply (isSmoothSection_iff_of_localTriv B V (restrictSection B h s)
      (fun i ↦ coordinateSection B i U s) (fun i ↦ coordinates_restrict_repr B i h s)).2
    exact fun i ↦ (hs i).mono (inter_subset_inter h Subset.rfl)
  zero i U x hx u := by
    unfold connectionValue
    rw [coordinates_zero, mfderivWithin_of_isOpen (U.isOpen.inter (B.core.isOpen_baseSet i))
      ⟨x.property, hx⟩]
    change (show FiberCoordinates r from mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
      (fun _ ↦ (0 : FiberCoordinates r)) x.val u) + A i x.val u *ᵥ 0 = 0
    rw [mfderiv_const, Matrix.mulVec_zero]
    exact zero_add _
  add i U s t hs ht x hx u := by
    have hopen := U.isOpen.inter (B.core.isOpen_baseSet i)
    have hmem : x.val ∈ (U : Set M) ∩ B.core.baseSet i := ⟨x.property, hx⟩
    have hs' := ((hs i).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
    have ht' := ((ht i).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
    unfold connectionValue
    rw [coordinates_add, mfderivWithin_of_isOpen hopen hmem, mfderiv_add hs' ht',
      mfderivWithin_of_isOpen hopen hmem, mfderivWithin_of_isOpen hopen hmem]
    let ds : FiberCoordinates r := (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
      (coordinateSection B i U s) x.val) u
    let dt : FiberCoordinates r := (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
      (coordinateSection B i U t) x.val) u
    change ds + dt + A i x.val u *ᵥ (coordinateSection B i U s x.val +
      coordinateSection B i U t x.val) =
      (ds + A i x.val u *ᵥ coordinateSection B i U s x.val) +
        (dt + A i x.val u *ᵥ coordinateSection B i U t x.val)
    rw [Matrix.mulVec_add, add_add_add_comm]
  smul i U c s hs x hx u := by
    have hopen := U.isOpen.inter (B.core.isOpen_baseSet i)
    have hmem : x.val ∈ (U : Set M) ∩ B.core.baseSet i := ⟨x.property, hx⟩
    have hs' := ((hs i).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
    let L : FiberCoordinates r →L[ℝ] FiberCoordinates r := c • ContinuousLinearMap.id ℝ _
    have hsmul : HasMFDerivAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
        (c • coordinateSection B i U s) x.val
        (L.comp (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
          (coordinateSection B i U s) x.val)) :=
      L.hasMFDerivAt.comp x.val hs'.hasMFDerivAt
    unfold connectionValue
    rw [coordinates_smul, mfderivWithin_of_isOpen hopen hmem, hsmul.mfderiv,
      mfderivWithin_of_isOpen hopen hmem]
    let ds : FiberCoordinates r := (mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, FiberCoordinates r)
      (coordinateSection B i U s) x.val) u
    change c • ds + A i x.val u *ᵥ (c • coordinateSection B i U s x.val) =
      c • (ds + A i x.val u *ᵥ coordinateSection B i U s x.val)
    rw [Matrix.mulVec_smul, smul_add]
  restriction i U V h s _ x hx u := by
    rw [connectionValue_eq_of_localTriv B A i V (restrictSection B h s)
      (coordinateSection B i U s) (coordinates_restrict_repr B i h s) x hx u]
    unfold connectionValue
    rw [mfderivWithin_of_isOpen (U.isOpen.inter (B.core.isOpen_baseSet i)) ⟨h x.property, hx⟩]
