/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.TropicalVariety
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Geometry.Polytope.Faces

/-!
# Tropical polynomials and regular Newton subdivisions

Let `K` be a field with an additive valuation `v : K → WithTop ℝ`. A nonzero Laurent polynomial
over `K` tropicalizes to a concave piecewise-linear function. Its bend locus is the tropical
hypersurface, and the lower faces of the lifted support polyhedron project to the regular
subdivision of its Newton polytope.

## References

* [D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*
  (§§1.1, 2.3, 3.1)][maclaganSturmfels2015tropical] (not read; unverified).
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.TropicalVarietyWanted

variable {K : Type*} [Field K] {n : ℕ}

@[expose] public section

/-- **Newton polytope of a Laurent polynomial.** `Newt(f) = conv(supp f) ⊂ ℝⁿ`, the convex hull
of the exponent vectors viewed as real points. This is the Laurent analogue of
`NewtonPolygon.newtonPolygon`, which takes a bivariate polynomial with exponents in `ℕ²`. -/
def newtonPolytope (f : LaurentPoly K n) : Set (Fin n → ℝ) :=
  convexHull ℝ ((fun u : Fin n → ℤ ↦ fun i ↦ (u i : ℝ)) '' (f.coeff.support : Set (Fin n → ℤ)))

/-- **Lifted support.** `{(u, v(c_u)) : u ∈ supp f} ⊂ ℝⁿ × ℝ`, the exponent vectors paired with
the valuations of their coefficients, with `untopD 0` reading the finite value. -/
def liftedSupport (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∃ u ∈ f.coeff.support, (∀ i, p.1 i = (u i : ℝ)) ∧ p.2 = (v (f.coeff u)).untopD 0}

/-- **Lifted polyhedron.** `conv{(u, v(c_u))} + {0} × ℝ≥0 ⊂ ℝⁿ⁺¹`, the convex hull of
`liftedSupport v f` swept upward in the last coordinate. -/
def liftedPolyhedron (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | ∃ s ∈ convexHull ℝ (liftedSupport v f), ∃ t : ℝ, 0 ≤ t ∧ p = ⟨s.1, s.2 + t⟩}

/-- **Lower faces.** `F` is a lower face of `P ⊂ ℝⁿ × ℝ` when some linear functional `φ` exposes
`F = {p ∈ P | φ p = c}` as its minimizers over `P`, with positive vertical component
`0 < φ ⟨0, 1⟩`, and the constant `c` is attained on `P`. The attainment conjunct excludes the
empty set, which would otherwise satisfy the definition with `c` below the minimum. -/
def IsLowerFace (P F : Set ((Fin n → ℝ) × ℝ)) : Prop :=
  ∃ φ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ, ∃ c : ℝ,
    F = {p ∈ P | φ p = c} ∧ (∀ p ∈ P, c ≤ φ p) ∧ 0 < φ ⟨0, 1⟩ ∧ (∃ p ∈ P, φ p = c)

/-- **Regular Newton subdivision.** `Δ_v(f)`, the collection of projections to `ℝⁿ` of the lower
faces of `liftedPolyhedron v f`. Each cell is `Prod.fst '' F` for a lower face `F`. -/
def regularNewtonSubdivision (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    Set (Set (Fin n → ℝ)) :=
  {C | ∃ F, IsLowerFace (liftedPolyhedron v f) F ∧ C = Prod.fst '' F}

/-- **Piecewise-linear functions on `ℝⁿ`.** `g` is piecewise-linear when it agrees pointwise with
one of finitely many affine functions `w ↦ φ w + c`. -/
def IsPiecewiseLinear (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ S : Finset (((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ), ∀ w, ∃ φ ∈ S, g w = φ.1 w + φ.2

end

open Filter Set
open scoped Topology

private abbrev Weights (n : ℕ) := Fin n → ℝ

private abbrev slope (u : Fin n → ℤ) : Weights n →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ (fun i ↦ (u i : ℝ))

private lemma weight_deriv (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n)
    (u : Fin n → ℤ) (w : Weights n) :
    HasFDerivAt (weight v f u) (LinearMap.toContinuousLinearMap (slope u)) w :=
  (LinearMap.toContinuousLinearMap (slope u)).hasFDerivAt.const_add _

private lemma bend_locus (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n)
    (g : Weights n → ℝ) (hle : ∀ w u, u ∈ f.coeff.support → g w ≤ weight v f u w)
    (hatt : ∀ w, ∃ u ∈ f.coeff.support, g w = weight v f u w) :
    {w | ¬ DifferentiableAt ℝ g w} = tropicalHypersurface v f := by
  classical
  ext w
  change (¬ DifferentiableAt ℝ g w) ↔ w ∈ tropicalHypersurface v f
  constructor
  · intro hn
    by_contra hw
    apply hn
    obtain ⟨u, hu, he⟩ := hatt w
    have near : ∀ᶠ z in 𝓝 w, ∀ b ∈ f.coeff.support, weight v f u z ≤ weight v f b z := by
      apply (eventually_all_finset _).mpr
      intro b hb
      by_cases h : u = b
      · simp [h]
      have hlt : weight v f u w < weight v f b w := by
        refine ((he ▸ hle w b hb) : weight v f u w ≤ _).lt_of_ne fun hEq ↦ hw ?_
        refine ⟨u, hu, b, hb, h, ?_, fun a ha ↦ ?_⟩
        · rw [← coe_weight v f hu, ← coe_weight v f hb, hEq]
        · rw [← coe_weight v f hu, ← coe_weight v f ha, WithTop.coe_le_coe, ← he]
          exact hle w a ha
      exact ((weight_deriv v f u w).continuousAt.eventually_lt
        (weight_deriv v f b w).continuousAt hlt).mono fun _ h' ↦ h'.le
    apply (weight_deriv v f u w).differentiableAt.congr_of_eventuallyEq
    filter_upwards [near] with z hz
    obtain ⟨b, hb, heq⟩ := hatt z
    exact (hle z u hu).antisymm (heq ▸ hz b hb)
  · rintro ⟨u, hu, b, hb, hne, heq, hm⟩ hd
    have active (a) (ha : a ∈ f.coeff.support) (h : g w = weight v f a w) :
        LinearMap.toContinuousLinearMap (slope a) = fderiv ℝ g w := by
      have hmin : IsLocalMin (fun z ↦ weight v f a z - g z) w := by
        apply Filter.Eventually.of_forall
        intro z
        change weight v f a w - g w ≤ weight v f a z - g z
        rw [← h, sub_self]
        exact sub_nonneg.mpr (hle z a ha)
      exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero ((weight_deriv v f a w).sub hd.hasFDerivAt))
    obtain ⟨a, ha, haeq⟩ := hatt w
    have huEq : g w = weight v f u w := by
      apply (hle w u hu).antisymm
      rw [haeq, ← WithTop.coe_le_coe (α := ℝ), coe_weight v f hu, coe_weight v f ha]
      exact hm a ha
    rw [← coe_weight v f hu, ← coe_weight v f hb, WithTop.coe_inj] at heq
    have hlin := LinearMap.toContinuousLinearMap.injective
      ((active u hu huEq).trans (active b hb (huEq.trans heq)).symm)
    have hu_b := dotProduct_eq (fun i ↦ (u i : ℝ)) (fun i ↦ (b i : ℝ)) (LinearMap.congr_fun hlin)
    exact hne (funext fun i ↦ Int.cast_injective (congrFun hu_b i))

private abbrev Lift (n : ℕ) := Weights n × ℝ

-- At a lowest point of a vertical fiber, the cone of feasible directions misses the down ray.
private lemma down_not_mem {S : Set (Lift n)} {p : Lift n} (hp : p ∈ convexHull ℝ S)
    (hmin : ∀ q ∈ convexHull ℝ S, q.1 = p.1 → p.2 ≤ q.2) :
    ((0, -1) : Lift n) ∉ PointedCone.hull ℝ ((fun q ↦ -p + q) '' S) := by
  let B := (fun q ↦ -p + q) '' convexHull ℝ S
  let D := ConvexCone.hull ℝ B
  have hzero : D.Pointed := ConvexCone.subset_hull ⟨p, hp, neg_add_cancel p⟩
  have hsub : PointedCone.hull ℝ ((fun q ↦ -p + q) '' S) ≤ D.toPointedCone hzero :=
    Submodule.span_le.mpr ((image_mono (subset_convexHull ℝ S)).trans ConvexCone.subset_hull)
  intro h
  obtain ⟨r, hr, _, ⟨q, hq, rfl⟩, he⟩ :=
    (ConvexCone.mem_hull_of_convex ((convex_convexHull ℝ S).translate (-p))).mp (hsub h)
  have hx : r • (-p.1 + q.1) = 0 := congrArg Prod.fst he
  have hz : r * (-p.2 + q.2) = -1 := congrArg Prod.snd he
  have hx' := (smul_eq_zero.mp hx).resolve_left hr.ne'
  have hle := hmin q hq (by simpa using (neg_add_eq_zero.mp hx').symm)
  linarith [mul_nonneg hr.le (show 0 ≤ -p.2 + q.2 by linarith)]

private lemma lower_support {S : Set (Lift n)} (hS : S.Finite) {p : Lift n}
    (hp : p ∈ convexHull ℝ S) (hmin : ∀ q ∈ convexHull ℝ S, q.1 = p.1 → p.2 ≤ q.2) :
    ∃ φ : Lift n →ₗ[ℝ] ℝ, 0 < φ (0, 1) ∧ ∀ q ∈ convexHull ℝ S, φ p ≤ φ q := by
  classical
  let T := (fun q ↦ -p + q) '' S
  have hT := hS.image (fun q ↦ -p + q)
  have hclosed : IsClosed (PointedCone.hull ℝ T : Set (Lift n)) := by
    change IsClosed (PointedCone.hull ℝ ((fun q ↦ -p + q) '' S) : Set (Lift n))
    rw [← hT.coe_toFinset]
    exact PointedCone.isClosed_hull_finset _
  let C : ProperCone ℝ (Lift n) := ⟨PointedCone.hull ℝ T, hclosed⟩
  obtain ⟨l, hpos, hneg⟩ := C.hyperplane_separation_point (down_not_mem hp hmin)
  refine ⟨l.toLinearMap, ?_, convexHull_min (t := {q | l p ≤ l q}) ?_
    (convex_halfSpace_ge l.toLinearMap.isLinear (l p))⟩
  · change 0 < l (0, 1)
    rwa [show ((0, -1) : Lift n) = -(0, 1) by simp, map_neg, neg_lt_zero] at hneg
  · intro q hq
    have h := hpos (-p + q) (PointedCone.subset_hull (s := T) ⟨q, hq, rfl⟩)
    simpa [map_add, map_neg] using h

private def liftedPoint (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n)
    (u : Fin n → ℤ) : Lift n := (fun i ↦ (u i : ℝ), (v (f.coeff u)).untopD 0)

private lemma liftedSupport_image (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    liftedSupport v f = liftedPoint v f '' (f.coeff.support : Set (Fin n → ℤ)) := by
  ext p
  constructor
  · rintro ⟨u, hu, hx, hz⟩
    exact ⟨u, hu, Prod.ext (funext hx).symm hz.symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, fun _ ↦ rfl, rfl⟩

private lemma height_add (φ : Lift n →ₗ[ℝ] ℝ) (s : Lift n) (t : ℝ) :
    φ (s.1, s.2 + t) = φ s + t * φ (0, 1) := by
  rw [show (s.1, s.2 + t) = s + t • ((0, 1) : Lift n) by ext <;> simp, map_add, map_smul]
  rfl

private lemma hull_subset_lift (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    convexHull ℝ (liftedSupport v f) ⊆ liftedPolyhedron v f := by
  intro p hp
  exact ⟨p, hp, 0, le_rfl, by simp⟩

private lemma subdivision_cover (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n) :
    sUnion (regularNewtonSubdivision v f) = newtonPolytope f := by
  let S := liftedSupport v f
  have hfin : S.Finite := by
    rw [show S = _ from liftedSupport_image v f]
    exact f.coeff.support.finite_toSet.image _
  have hproj : Prod.fst '' convexHull ℝ S = newtonPolytope f := by
    calc
      _ = convexHull ℝ (Prod.fst '' S) := (LinearMap.fst ℝ (Weights n) ℝ).image_convexHull S
      _ = newtonPolytope f := by rw [show S = _ from liftedSupport_image v f, image_image]; rfl
  rw [← hproj]
  ext x
  constructor
  · rintro ⟨C, ⟨F, ⟨φ, c, rfl, _⟩, rfl⟩, p, ⟨⟨s, hs, t, ht, rfl⟩, _⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    let B := convexHull ℝ S ∩ {p | p.1 = q.1}
    have hcompact : IsCompact B := (hfin.isCompact_convexHull ℝ).inter_right
      (isClosed_eq continuous_fst continuous_const)
    obtain ⟨p, ⟨hp, hx⟩, hmin⟩ := hcompact.exists_isMinOn ⟨q, hq, rfl⟩ continuous_snd.continuousOn
    obtain ⟨φ, hv, hφ⟩ := lower_support hfin hp fun z hz he ↦ hmin ⟨hz, he.trans hx⟩
    let F := {z ∈ liftedPolyhedron v f | φ z = φ p}
    have hpF : p ∈ F := ⟨hull_subset_lift v f hp, rfl⟩
    refine ⟨Prod.fst '' F, ⟨F, ⟨φ, φ p, rfl, ?_, hv, p, hpF⟩, rfl⟩, p, hpF, hx⟩
    rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [height_add]
    exact (hφ s hs).trans (le_add_of_nonneg_right (mul_nonneg ht hv.le))

private lemma cell_hull (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n)
    {C : Set (Weights n)} (hC : C ∈ regularNewtonSubdivision v f) :
    ∃ T : Finset (Weights n), ↑T ⊆ (fun u : Fin n → ℤ ↦ fun i ↦ (u i : ℝ)) ''
      (f.coeff.support : Set (Fin n → ℤ)) ∧ C = convexHull ℝ (T : Set _) := by
  classical
  obtain ⟨F, ⟨φ, c, hF, hmin, hv, _⟩, rfl⟩ := hC
  let S := liftedSupport v f
  have hfin : S.Finite := by
    rw [show S = _ from liftedSupport_image v f]
    exact f.coeff.support.finite_toSet.image _
  have hT := (hfin.subset (inter_subset_right (s := F))).image Prod.fst
  have hcut : F = {p ∈ convexHull ℝ S | φ p = c} := by
    rw [hF]
    ext p
    constructor
    · rintro ⟨⟨s, hs, t, ht, rfl⟩, heq⟩
      have hle := hmin s (hull_subset_lift v f hs)
      rw [height_add] at heq
      have ht0 : t = 0 := by
        by_contra h
        linarith [mul_pos (lt_of_le_of_ne ht (Ne.symm h)) hv]
      simpa [ht0] using And.intro hs (by simpa [ht0] using heq : φ s = c)
    · rintro ⟨hp, he⟩
      exact ⟨hull_subset_lift v f hp, he⟩
  have exposed : F ∈ MathlibExt.Geometry.Polytope.faces hfin.toFinset := by
    change IsExposed ℝ (convexHull ℝ (hfin.toFinset : Set _)) F
    rw [hfin.coe_toFinset, hcut]
    rintro ⟨w, hw, hwc⟩
    refine ⟨-LinearMap.toContinuousLinearMap φ, Set.ext fun x ↦ ?_⟩
    change (_ ∧ φ x = c) ↔ _ ∧ ∀ y ∈ convexHull ℝ S, -φ y ≤ -φ x
    constructor
    · rintro ⟨hx, he⟩
      exact ⟨hx, fun y hy ↦ neg_le_neg (he.trans_le (hmin y (hull_subset_lift v f hy)))⟩
    · rintro ⟨hx, hmax⟩
      exact ⟨hx, ((neg_le_neg_iff.mp (hmax w hw)).trans_eq hwc).antisymm
        (hmin x (hull_subset_lift v f hx))⟩
  have hface := MathlibExt.Geometry.Polytope.eq_convexHull_inter_of_mem_faces exposed
  rw [hfin.coe_toFinset] at hface
  refine ⟨hT.toFinset, ?_, ?_⟩
  · rw [hT.coe_toFinset]
    rintro _ ⟨p, ⟨_, ⟨u, hu, hx, _⟩⟩, rfl⟩
    exact ⟨u, hu, (funext hx).symm⟩
  · rw [hT.coe_toFinset]
    calc
      _ = Prod.fst '' convexHull ℝ (F ∩ S) := congrArg (Prod.fst '' ·) hface
      _ = _ := (LinearMap.fst ℝ (Weights n) ℝ).image_convexHull (F ∩ S)

-- Normalize the vertical coefficient to one: the lower face is a graph over its projection.
private lemma lower_graph {P F : Set (Lift n)} (hF : IsLowerFace P F) :
    ∃ (L : Weights n →ₗ[ℝ] ℝ) (a : ℝ), (∀ p ∈ P, a ≤ L p.1 + p.2) ∧
      ∀ x, x ∈ Prod.fst '' F ↔ (x, a - L x) ∈ P := by
  obtain ⟨φ, c, rfl, hmin, hv, _⟩ := hF
  let k := φ (0, 1)
  let L := k⁻¹ • φ.comp (LinearMap.inl ℝ (Weights n) ℝ)
  have split (x : Weights n) (z : ℝ) : φ (x, z) / k = L x + z := by
    have he := height_add φ (x, 0) z
    simp only [zero_add] at he
    rw [he, add_div, mul_div_cancel_right₀ _ hv.ne']
    simp [L, div_eq_inv_mul]
  have active (x : Weights n) (z : ℝ) : φ (x, z) = c ↔ z = c / k - L x := by
    rw [← div_left_inj₀ (show k ≠ 0 from hv.ne'), split]
    constructor <;> intro h <;> linarith
  refine ⟨L, c / k, fun p hp ↦ ?_, fun x ↦ ?_⟩
  · rw [← split]
    exact div_le_div_of_nonneg_right (hmin p hp) hv.le
  · constructor
    · rintro ⟨⟨x, z⟩, ⟨hp, he⟩, rfl⟩
      rwa [← (active x z).mp he]
    · intro hp
      exact ⟨_, ⟨hp, (active _ _).mpr rfl⟩, rfl⟩

private lemma exposed_overlap {P F G : Set (Lift n)} (hF : IsLowerFace P F)
    (hG : IsLowerFace P G) :
    IsExposed ℝ (Prod.fst '' F) ((Prod.fst '' F) ∩ (Prod.fst '' G)) := by
  obtain ⟨L, a, hL, hF⟩ := lower_graph hF
  obtain ⟨M, b, hM, hG⟩ := lower_graph hG
  let D := LinearMap.toContinuousLinearMap (L - M)
  have bound {x} (hx : x ∈ Prod.fst '' F) : D x ≤ a - b := by
    have h : b ≤ M x + (a - L x) := hM _ ((hF x).mp hx)
    change L x - M x ≤ a - b
    linarith
  have tight {x} (hx : x ∈ Prod.fst '' F) : x ∈ Prod.fst '' G ↔ D x = a - b := by
    constructor
    · intro hy
      have h : a ≤ L x + (b - M x) := hL _ ((hG x).mp hy)
      exact (bound hx).antisymm (by change a - b ≤ L x - M x; linarith)
    · intro he
      change L x - M x = a - b at he
      rw [hG, show b - M x = a - L x by linarith]
      exact (hF x).mp hx
  rintro ⟨w, hwF, hwG⟩
  refine ⟨D, Set.ext fun x ↦ ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, fun y hy' ↦ (bound hy').trans_eq ((tight hx).mp hy).symm⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, (tight hx).mpr ((bound hx).antisymm (((tight hwF).mp hwG) ▸ hmax w hwF))⟩

@[expose] public section

/-- **Tropical polynomial and regular Newton subdivision** (Maclagan–Sturmfels,
*Introduction to Tropical Geometry*, AMS Graduate Studies in Mathematics 161 (2015),
Section 1.1, Section 2.3 (Definition 2.3.8) and Section 3.1 (Definition 3.1.1), pp. 1–6,
63–65, 94–96; https://doi.org/10.1090/gsm/161). Over the min-plus tropical semiring
`(𝕋, ⊕, ⊙) = (ℝ ∪ {∞}, min, +)`, a nonzero Laurent polynomial `f = ∑_u c_u x^u` over a field
with a real-valued valuation `v : K → ℝ ∪ {∞}` tropicalizes to
`trop(f)(w) = min_u (v(c_u) + u · w)`. The function `g` is characterized pointwise: for every
`w`, `g w` is at most `(tropTerm v f w u).untopD 0` for every `u` in the support and equals it
for some `u` in the support. On the support `c_u ≠ 0`, so `v(c_u)` is finite and `untopD 0`
reads the true value. `g` is concave (`ConcaveOn`) and piecewise-linear (`IsPiecewiseLinear`);
its bend (non-differentiability) locus is `tropicalHypersurface v f`. `newtonPolytope f` is
`conv(supp f)`, the Laurent analogue of `NewtonPolygon.newtonPolygon`, and
`regularNewtonSubdivision v f` collects the projections to `ℝⁿ` of the lower faces of
`liftedPolyhedron v f = conv{(u, v(c_u))} + {0} × ℝ≥0`; its cells cover `newtonPolytope f`,
each cell is the convex hull of finitely many exponent points, and any two cells meet in a
common exposed face (`IsExposed`). -/
def tropicalPolynomial (v : AddValuation K (WithTop ℝ)) (f : LaurentPoly K n)
    (_hf : f ≠ 0) :
    {g : (Fin n → ℝ) → ℝ //
      (∀ w,
        (∀ u ∈ f.coeff.support, g w ≤ (tropTerm v f w u).untopD 0) ∧
        ∃ u ∈ f.coeff.support, g w = (tropTerm v f w u).untopD 0) ∧
      ConcaveOn ℝ Set.univ g ∧
      IsPiecewiseLinear g ∧
      {w | ¬ DifferentiableAt ℝ g w} = tropicalHypersurface v f ∧
      Set.sUnion (regularNewtonSubdivision v f) = newtonPolytope f ∧
      (∀ C ∈ regularNewtonSubdivision v f, ∃ T : Finset (Fin n → ℝ),
        (T : Set _) ⊆ (fun u : Fin n → ℤ ↦ fun i ↦ (u i : ℝ)) '' (f.coeff.support : Set (Fin n →
          ℤ)) ∧
        C = convexHull ℝ (T : Set _)) ∧
      ∀ C₁ ∈ regularNewtonSubdivision v f, ∀ C₂ ∈ regularNewtonSubdivision v f,
        IsExposed ℝ C₁ (C₁ ∩ C₂) ∧ IsExposed ℝ C₂ (C₁ ∩ C₂)} := by
  classical
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h ↦ _hf (AddMonoidAlgebra.coeff_injective h))
  let g (w : Fin n → ℝ) := f.coeff.support.inf' hne fun u ↦ (tropTerm v f w u).untopD 0
  exact ⟨g, by
    have spec (w : Weights n) : (∀ u ∈ f.coeff.support, g w ≤ (tropTerm v f w u).untopD 0) ∧
        ∃ u ∈ f.coeff.support, g w = (tropTerm v f w u).untopD 0 :=
      ⟨fun _ hu ↦ Finset.inf'_le _ hu, Finset.exists_mem_eq_inf' hne _⟩
    have realTerm w u (hu : u ∈ f.coeff.support) :
        (tropTerm v f w u).untopD 0 = weight v f u w := by
      simp only [← coe_weight v f hu, WithTop.untopD_coe]
    have lePiece w u (hu : u ∈ f.coeff.support) : g w ≤ weight v f u w :=
      ((spec w).1 u hu).trans_eq (realTerm w u hu)
    have attains w : ∃ u ∈ f.coeff.support, g w = weight v f u w := by
      obtain ⟨u, hu, he⟩ := (spec w).2
      exact ⟨u, hu, he.trans (realTerm w u hu)⟩
    refine ⟨spec, ⟨convex_univ, ?_⟩, ?_, bend_locus v f g lePiece attains,
      subdivision_cover v f, fun _ hC ↦ cell_hull v f hC, ?_⟩
    · intro x _ y _ a b ha hb hab
      obtain ⟨u, hu, he⟩ := attains (a • x + b • y)
      have hconc : ConcaveOn ℝ univ (weight v f u) :=
        (concaveOn_const _ convex_univ).add ((slope u).concaveOn convex_univ)
      rw [he]
      exact (add_le_add (smul_le_smul_of_nonneg_left (lePiece x u hu) ha)
        (smul_le_smul_of_nonneg_left (lePiece y u hu) hb)).trans
        (hconc.2 (mem_univ x) (mem_univ y) ha hb hab)
    · refine ⟨f.coeff.support.image (fun u ↦ (slope u, (v (f.coeff u)).untopD 0)), fun w ↦ ?_⟩
      obtain ⟨u, hu, he⟩ := attains w
      exact ⟨_, Finset.mem_image_of_mem _ hu, he.trans (add_comm _ _)⟩
    · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
      exact ⟨exposed_overlap hF hG, inter_comm (Prod.fst '' F) _ ▸ exposed_overlap hG hF⟩⟩

end

end MathlibExt.AlgebraicGeometry.TropicalVarietyWanted
