/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Algebra.Order.Nonneg.Ring
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Regular polygonal tori and isometric embeddings of simplices

A regular polygonal torus is a finite product of centered regular polygon vertex sets, with the
Euclidean metric. Miltiadis Karamanlis proved that every simplex embeds into such a torus in
*Simplices and regular polygonal tori in Euclidean Ramsey theory*, arXiv:2105.07689v3, Theorem 1.2.

The proof is promoted from this repository's FormalizedPapers formalization of Karamanlis's theorem
in `FormalizedPapers.Combinatorics.Karamanlis2021.SimplexPolygonalTorus.Main`. It uses separation
of the cone of squared-distance vectors realized by polygonal tori.
-/

public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace EuclideanGeometry

/-- The Euclidean product of the centered regular polygon vertex sets with side counts `m`
and scales `r`, each obtained by scaling the complex roots of unity. A zero side count gives
an empty factor. -/
@[expose] def regularPolygonalTorus {n : ℕ} (m : Fin n → ℕ) (r : Fin n → ℝ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  WithLp.ofLp ⁻¹' univ.pi
    (fun i => (fun w : ℂ => (r i : ℂ) * w) '' (↑(Polynomial.nthRootsFinset (m i) (1 : ℂ)) : Set ℂ))

/-- A point belongs to the torus exactly when each coordinate lies in its scaled polygon. -/
theorem mem_regularPolygonalTorus {n : ℕ} {m : Fin n → ℕ} {r : Fin n → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ regularPolygonalTorus m r ↔ ∀ i, ∃ w ∈ Polynomial.nthRootsFinset (m i) (1 : ℂ),
      (r i : ℂ) * w = z i := by
  simp only [regularPolygonalTorus, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_image,
    Finset.mem_coe]

/-- A product of regular polygon vertex sets is nonempty exactly when every factor has
positive side count. In particular, the empty product is nonempty. -/
theorem regularPolygonalTorus_nonempty_iff {n : ℕ} {m : Fin n → ℕ} {r : Fin n → ℝ} :
    (regularPolygonalTorus m r).Nonempty ↔ ∀ i, 0 < m i := by
  constructor
  · rintro ⟨z, hz⟩ i
    obtain ⟨w, hw, _⟩ := mem_regularPolygonalTorus.mp hz i
    by_contra! hi
    simp [Nat.eq_zero_of_le_zero hi, Polynomial.nthRootsFinset_zero] at hw
  · intro hm
    refine ⟨WithLp.toLp 2 (fun i => (r i : ℂ)), mem_regularPolygonalTorus.mpr ?_⟩
    exact fun i => ⟨1, Polynomial.one_mem_nthRootsFinset (hm i), mul_one _⟩

/-- The squared Euclidean norm of a torus point is the sum of the squared radii. -/
theorem norm_sq_of_mem_regularPolygonalTorus {n : ℕ} {m : Fin n → ℕ} {r : Fin n → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ regularPolygonalTorus m r) :
    ‖z‖ ^ 2 = ∑ i, r i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨w, hw, hcoord⟩ := mem_regularPolygonalTorus.mp hz i
  have hi := regularPolygonalTorus_nonempty_iff.mp ⟨z, hz⟩ i
  have hw' := Complex.norm_eq_one_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hi 1).mp hw) hi.ne'
  change ‖z i‖ ^ 2 = _
  rw [← hcoord, norm_mul, hw', mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private abbrev Edge (k : ℕ) := {e : Fin k × Fin k // e.1 < e.2}

private abbrev Distances (k : ℕ) := Edge k → ℝ

private def lineDistances {k : ℕ} (x : Fin k → ℝ) : Distances k :=
  fun e => (x e.val.1 - x e.val.2) ^ 2

private def planeDistances {k : ℕ} (x : Fin k → ℂ) : Distances k :=
  fun e => dist (x e.val.1) (x e.val.2) ^ 2

-- A subtype keeps the sample and its projections out of the downstream namespace table.
private abbrev PolygonSample (k : ℕ) :=
  {s : ℕ × ℝ × (Fin k → ℂ) // 2 ≤ s.1 ∧ 0 < s.2.1 ∧ ∀ i, (s.2.2 i / (s.2.1 : ℂ)) ^ s.1 = 1}

private abbrev sampleSides {k : ℕ} (s : PolygonSample k) : ℕ := s.val.1

private abbrev sampleRadius {k : ℕ} (s : PolygonSample k) : ℝ := s.val.2.1

private abbrev samplePoint {k : ℕ} (s : PolygonSample k) : Fin k → ℂ := s.val.2.2

private def torusCone (k : ℕ) : PointedCone ℝ (Distances k) :=
  PointedCone.hull ℝ (Set.range fun s : PolygonSample k => planeDistances (samplePoint s))

private def crossDistances {k : ℕ} (x y : Fin k → ℝ) : Distances k :=
  fun e => (x e.val.1 - x e.val.2) * (y e.val.1 - y e.val.2)

private def distanceForm {k : ℕ} (f : Distances k →ₗ[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (Fin k → ℝ) where
  toFun x :=
    { toFun := fun y => f (crossDistances x y)
      map_add' := by
        intro y z
        rw [← map_add]
        congr 1
        ext e
        simp only [crossDistances, Pi.add_apply]
        ring
      map_smul' := by
        intro a y
        rw [← map_smul]
        congr 1
        ext e
        simp only [crossDistances, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change f (crossDistances (x + y) z) = f (crossDistances x z) + f (crossDistances y z)
    rw [← map_add]
    congr 1
    ext e
    simp only [crossDistances, Pi.add_apply]
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    change f (crossDistances (a • x) y) = a * f (crossDistances x y)
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext e
    simp only [crossDistances, Pi.smul_apply, smul_eq_mul]
    ring

private theorem distanceForm_self {k : ℕ} (f : Distances k →ₗ[ℝ] ℝ) (x : Fin k → ℝ) :
    distanceForm f x x = f (lineDistances x) := by
  change f (crossDistances x x) = _
  congr 1
  ext e
  simp [crossDistances, lineDistances, pow_two]

private theorem distanceForm_symm {k : ℕ} (f : Distances k →ₗ[ℝ] ℝ) :
    LinearMap.IsSymm (distanceForm f) := by
  constructor
  intro x y
  change f (crossDistances x y) = f (crossDistances y x)
  congr 1
  ext e
  exact mul_comm _ _

private theorem crossDistances_single {k : ℕ} (e : Edge k) :
    crossDistances (Pi.single e.val.1 1) (Pi.single e.val.2 1) =
      -Pi.single e 1 := by
  classical
  ext b
  have he : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  have hb : b.val.1 ≠ b.val.2 := ne_of_lt b.property
  by_cases h₁ : b.val.1 = e.val.1
  · by_cases h₂ : b.val.2 = e.val.2
    · have hbe : b = e := Subtype.ext (Prod.ext h₁ h₂)
      subst b
      simp [crossDistances, he, he.symm]
    · have hbe : b ≠ e := fun h => h₂ (congrArg (fun a : Edge k => a.val.2) h)
      have h₃ : b.val.2 ≠ e.val.1 := by simpa [h₁] using hb.symm
      simp [crossDistances, h₁, h₂, h₃, hbe, he]
  · by_cases h₂ : b.val.2 = e.val.1
    · have h₃ : b.val.1 ≠ e.val.2 := by
        intro h₃
        have := b.property
        rw [h₂, h₃] at this
        exact (lt_asymm this e.property)
      have hbe : b ≠ e := fun h => h₁ (congrArg (fun a : Edge k => a.val.1) h)
      simp [crossDistances, h₁, h₂, h₃, hbe, he]
    · have hbe : b ≠ e := fun h => h₁ (congrArg (fun a : Edge k => a.val.1) h)
      simp [crossDistances, Pi.single_apply, h₁, h₂, hbe]

private theorem functional_eq_zero {k : ℕ} (f : Distances k →ₗ[ℝ] ℝ)
    (hf : ∀ x, f (lineDistances x) = 0) : f = 0 := by
  classical
  have hB : distanceForm f = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have hxy := hf (x + y)
    rw [← distanceForm_self] at hxy
    simp only [map_add, LinearMap.add_apply] at hxy
    have hsym : distanceForm f y x = distanceForm f x y := (distanceForm_symm f).eq y x
    rw [distanceForm_self, distanceForm_self, hf, hf, hsym] at hxy
    change distanceForm f x y = 0
    exact add_self_eq_zero.mp (by simpa only [zero_add, add_zero] using hxy)
  have hs (e : Edge k) : f (Pi.single e 1) = 0 := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hB
      (Pi.single e.val.1 1)) (Pi.single e.val.2 1)
    change f (crossDistances _ _) = 0 at h
    rw [crossDistances_single, map_neg] at h
    exact neg_eq_zero.mp h
  apply LinearMap.ext
  intro a
  rw [LinearMap.pi_apply_eq_sum_univ]
  change (∑ e, a e • f (fun j => if e = j then 1 else 0)) = 0
  apply Finset.sum_eq_zero
  intro e he
  have hh : (fun j => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [hh, hs, smul_zero]

private theorem rationalCircle_mem {k : ℕ} (q : Fin k → ℚ) {r : ℝ} (hr : 0 < r) :
    planeDistances (fun i => (r : ℂ) * Complex.exp (2 * Real.pi * (q i : ℂ) * Complex.I)) ∈
      torusCone k := by
  have hfin (i : Fin k) :
      IsOfFinOrder (Complex.exp (2 * Real.pi * (q i : ℂ) * Complex.I)) := by
    rw [mul_right_comm (2 * (Real.pi : ℂ)) (q i : ℂ) Complex.I]
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨(q i).den, (q i).pos, (Complex.isPrimitiveRoot_exp_rat (q i)).pow_eq_one⟩
  obtain ⟨N, hN, hpow⟩ := (IsOfFinOrder.pi hfin).exists_pow_eq_one
  let s : PolygonSample k := by
    refine ⟨⟨N * 2, r, fun i => (r : ℂ) * Complex.exp (2 * Real.pi * (q i : ℂ) * Complex.I)⟩, ?_, hr, ?_⟩
    · simpa using Nat.mul_le_mul_right 2 hN
    · intro i
      rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), pow_mul]
      have hi := congrFun hpow i
      change Complex.exp (2 * Real.pi * (q i : ℂ) * Complex.I) ^ N = 1 at hi
      rw [hi, one_pow]
  exact PointedCone.subset_hull ⟨s, rfl⟩

private theorem realCircle_mem_closure {k : ℕ} (a : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    planeDistances (fun i => (r : ℂ) * Complex.exp (2 * Real.pi * (a i : ℂ) * Complex.I)) ∈
      closure (torusCone k : Set (Distances k)) := by
  let F : (Fin k → ℝ) → Distances k := fun a =>
    planeDistances (fun i => (r : ℂ) * Complex.exp (2 * Real.pi * (a i : ℂ) * Complex.I))
  have hc : Continuous F := by
    apply continuous_pi
    intro e
    dsimp [F, planeDistances]
    fun_prop
  have hd : DenseRange (fun q : Fin k → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  apply closure_minimal (s := Set.range (fun q : Fin k → ℚ => fun i => (q i : ℝ)))
    (t := F ⁻¹' closure (torusCone k : Set (Distances k))) ?_
    (isClosed_closure.preimage hc) (hd a)
  rintro _ ⟨q, rfl⟩
  simpa [F] using subset_closure (rationalCircle_mem q hr)

private theorem circle_mem_closure {k : ℕ} (a : Fin k → ℝ) {r : ℝ} (hr : 0 < r) :
    planeDistances (fun i => (r : ℂ) * Complex.exp ((a i : ℂ) * Complex.I)) ∈
      closure (torusCone k : Set (Distances k)) := by
  convert realCircle_mem_closure (fun i => a i / (2 * Real.pi)) hr using 1
  congr 1
  funext i
  congr 2
  push_cast
  field_simp

private theorem exp_slope_limit (a : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp ((t : ℂ) * a * Complex.I) - 1))
      (𝓝[>] 0) (𝓝 ((a : ℂ) * Complex.I)) := by
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (z * a * Complex.I))
      ((a : ℂ) * Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const (a : ℂ)).mul_const Complex.I).cexp
  simpa using hd.comp_ofReal.tendsto_slope_zero_right

private theorem lineDistances_mem_closure {k : ℕ} (a : Fin k → ℝ) :
    lineDistances a ∈ closure (torusCone k : Set (Distances k)) := by
  let F : ℝ → Distances k := fun t =>
    planeDistances (fun i => (t⁻¹ : ℝ) • Complex.exp ((t : ℂ) * a i * Complex.I))
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (lineDistances a)) := by
    apply tendsto_pi_nhds.mpr
    intro e
    have h := ((exp_slope_limit (a e.val.1)).sub
      (exp_slope_limit (a e.val.2))).norm.pow 2
    have he : ‖(a e.val.1 : ℂ) * Complex.I - a e.val.2 * Complex.I‖ ^ 2 =
        (a e.val.1 - a e.val.2) ^ 2 := by
      rw [← sub_mul, norm_mul]
      simp [← Complex.ofReal_sub, Real.norm_eq_abs, sq_abs]
    rw [he] at h
    convert h using 1
    · funext t
      dsimp [F, planeDistances]
      rw [dist_eq_norm]
      congr 2
      ring
    · rfl
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ∈ closure (torusCone k : Set (Distances k)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    simpa [F, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
      circle_mem_closure (fun i => t * a i) (inv_pos.mpr hp)
  exact isClosed_closure.mem_of_tendsto ht hm

private theorem linearMap_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem coordinate_span {k d : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin d))
    (hp : AffineIndependent ℝ p) :
    Submodule.span ℝ (insert (1 : Fin k → ℝ)
      (Set.range fun j : Fin d => fun i => p i j)) = ⊤ := by
  classical
  by_contra h
  obtain ⟨f, hf, hker⟩ := (Submodule.span ℝ
    (insert (1 : Fin k → ℝ) (Set.range fun j : Fin d => fun i => p i j))).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr h)
  let w : Fin k → ℝ := fun i => f (Pi.single i 1)
  have hsum : ∑ i, w i = 0 := by
    have hz := hker (Submodule.subset_span (Set.mem_insert _ _))
    change f 1 = 0 at hz
    rw [linearMap_pi] at hz
    simpa [w] using hz
  have hvec : ∑ i, w i • p i = 0 := by
    ext j
    have hz := hker (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
    change f (fun i => p i j) = 0 at hz
    rw [linearMap_pi] at hz
    simpa [w, mul_comm] using hz
  have hw (i : Fin k) : w i = 0 :=
    hp.eq_zero_of_sum_eq_zero hsum hvec i (Finset.mem_univ i)
  apply hf
  apply LinearMap.ext
  intro x
  rw [linearMap_pi]
  change (∑ i, x i * w i) = 0
  simp [hw]

private def spaceDistances {k d : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin d)) : Distances k :=
  fun e => dist (p e.val.1) (p e.val.2) ^ 2

private theorem spaceDistances_sum {k d : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin d)) :
    spaceDistances p = ∑ j : Fin d, lineDistances (fun i => p i j) := by
  ext e
  simp only [spaceDistances, EuclideanSpace.dist_sq_eq, Finset.sum_apply, lineDistances,
    Real.dist_eq, sq_abs]

private theorem functional_strict {k d : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin d))
    (hp : AffineIndependent ℝ p) (f : Distances k →ₗ[ℝ] ℝ)
    (hf : ∀ x : Fin k → ℝ, 0 ≤ f (lineDistances x)) (hne : f ≠ 0) :
    0 < f (spaceDistances p) := by
  have hnon : 0 ≤ f (spaceDistances p) := by
    rw [spaceDistances_sum, map_sum]
    exact Finset.sum_nonneg fun _ _ => hf _
  by_contra hh
  have hz : f (spaceDistances p) = 0 := le_antisymm (le_of_not_gt hh) hnon
  have hzj (j : Fin d) : f (lineDistances (fun i => p i j)) = 0 := by
    rw [spaceDistances_sum, map_sum] at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf (fun i => p i j))).mp hz
      j (Finset.mem_univ j)
  have hpos : ∀ x, 0 ≤ distanceForm f x x := by
    intro x
    rw [distanceForm_self]
    exact hf x
  have hone : (1 : Fin k → ℝ) ∈ LinearMap.ker (distanceForm f) := by
    apply ((distanceForm f).apply_apply_same_eq_zero_iff hpos (distanceForm_symm f)).mp
    rw [distanceForm_self]
    have : lineDistances (1 : Fin k → ℝ) = 0 := by ext e; simp [lineDistances]
    rw [this, map_zero]
  have hcoord (j : Fin d) : (fun i => p i j) ∈ LinearMap.ker (distanceForm f) := by
    apply ((distanceForm f).apply_apply_same_eq_zero_iff hpos (distanceForm_symm f)).mp
    rw [distanceForm_self]
    exact hzj j
  have hk : LinearMap.ker (distanceForm f) = ⊤ := by
    apply top_unique
    rw [← coordinate_span p hp]
    apply Submodule.span_le.mpr
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hone
    · exact hcoord j
  apply hne
  apply functional_eq_zero
  intro x
  rw [← distanceForm_self]
  have hx : x ∈ LinearMap.ker (distanceForm f) := by rw [hk]; trivial
  have hxe : distanceForm f x = 0 := hx
  rw [hxe, LinearMap.zero_apply]

private theorem torusCone_span (k : ℕ) :
    Submodule.span ℝ (torusCone k : Set (Distances k)) = ⊤ := by
  by_contra hh
  obtain ⟨f, hf, hker⟩ := (Submodule.span ℝ (torusCone k : Set (Distances k))).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hh)
  apply hf
  apply functional_eq_zero
  intro x
  have hc : Continuous f := f.continuous_of_finiteDimensional
  exact closure_minimal (fun y hy => hker (Submodule.subset_span hy))
    (isClosed_eq hc continuous_const) (lineDistances_mem_closure x)

private theorem torusCone_interior_nonempty (k : ℕ) :
    (interior (torusCone k : Set (Distances k))).Nonempty := by
  apply (torusCone k).convex.interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Distances k) (Distances k)
    ⟨0, (torusCone k).zero_mem⟩]
  rw [vectorSpan_eq_span_vsub_set_right ℝ (torusCone k).zero_mem]
  simpa only [vsub_eq_sub, sub_zero, Set.image_id'] using torusCone_span k

private theorem spaceDistances_mem {k d : ℕ} (p : Fin k → EuclideanSpace ℝ (Fin d))
    (hp : AffineIndependent ℝ p) : spaceDistances p ∈ torusCone k := by
  apply interior_subset
  by_contra hh
  obtain ⟨f, hf, hsep⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (torusCone k).convex hh (torusCone_interior_nonempty k)
  have hnonpos : ∀ y ∈ torusCone k, f y ≤ 0 := by
    intro y hy
    by_contra h
    have hpos : 0 < f y := lt_of_not_ge h
    let a : ℝ := (|f (spaceDistances p)| + 1) / f y
    have ha : 0 ≤ a := le_of_lt (div_pos
      (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one) hpos)
    have hs := hsep (a • y) ((torusCone k).smul_mem ha hy)
    rw [map_smul, smul_eq_mul] at hs
    dsimp [a] at hs
    rw [div_mul_cancel₀ _ hpos.ne'] at hs
    exact (not_le_of_gt (lt_add_one _)) (hs.trans (le_abs_self (f (spaceDistances p))))
  have hline (x : Fin k → ℝ) : f (lineDistances x) ≤ 0 :=
    closure_minimal (t := {y | f y ≤ 0}) (fun y hy => hnonpos y hy)
      (isClosed_le f.continuous continuous_const) (lineDistances_mem_closure x)
  have hneg : (-f.toLinearMap) ≠ 0 := by
    intro hz
    apply hf
    ext y
    have h := LinearMap.congr_fun hz y
    simpa using h
  have hstrict := functional_strict p hp (-f.toLinearMap) (fun x => by
    change 0 ≤ -f (lineDistances x)
    exact neg_nonneg.mpr (hline x)) hneg
  have hzero := hsep 0 (torusCone k).zero_mem
  change 0 < -f (spaceDistances p) at hstrict
  rw [map_zero] at hzero
  exact (not_le_of_gt (neg_pos.mp hstrict)) hzero

private def scaledSample {k : ℕ} (s : PolygonSample k) (a : ℝ) (ha : 0 < a) : PolygonSample k := by
  refine ⟨⟨sampleSides s, Real.sqrt a * sampleRadius s, fun i => (Real.sqrt a : ℂ) * samplePoint s i⟩,
    s.property.1, mul_pos (Real.sqrt_pos.mpr ha) s.property.2.1, ?_⟩
  intro i
  rw [Complex.ofReal_mul, mul_div_mul_left _ _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')]
  exact s.property.2.2 i

private theorem planeDistances_scaledSample {k : ℕ} (s : PolygonSample k) (a : ℝ) (ha : 0 < a) :
    planeDistances (samplePoint (scaledSample s a ha)) = a • planeDistances (samplePoint s) := by
  ext e
  dsimp [planeDistances, scaledSample]
  rw [dist_eq_norm, ← mul_sub, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg a), Real.sq_sqrt ha.le]
  rw [dist_eq_norm]

private theorem sum_sample_scale {k : ℕ} (l : List (PolygonSample k)) (a : ℝ) (ha : 0 < a) :
    ((l.map fun s => scaledSample s a ha).map fun s => planeDistances (samplePoint s)).sum =
      a • (l.map fun s => planeDistances (samplePoint s)).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, planeDistances_scaledSample, smul_add, ih]

private theorem samples_of_mem {k : ℕ} {D : Distances k} (hD : D ∈ torusCone k) :
    ∃ l : List (PolygonSample k), (l.map fun s => planeDistances (samplePoint s)).sum = D := by
  change D ∈ Submodule.span (Nonneg ℝ)
    (Set.range fun s : PolygonSample k => planeDistances (samplePoint s)) at hD
  induction hD using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨[s], by simp⟩
  | zero => exact ⟨[], by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨l, hl⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    exact ⟨l ++ m, by simp [hl, hm]⟩
  | smul a x hx ih =>
    obtain ⟨l, hl⟩ := ih
    rcases eq_or_lt_of_le a.property with ha | ha
    · refine ⟨[], ?_⟩
      change (0 : Distances k) = (a : ℝ) • x
      rw [← ha, zero_smul]
    · refine ⟨l.map (fun s => scaledSample s a ha), ?_⟩
      rw [sum_sample_scale, hl]
      rfl

private def dummySample (k : ℕ) : PolygonSample k := by
  refine ⟨⟨2, 1, fun _ => 1⟩, le_rfl, zero_lt_one, ?_⟩
  intro i
  simp

private theorem dummySample_distances (k : ℕ) : planeDistances (samplePoint (dummySample k)) = 0 := by
  ext e
  simp [planeDistances, dummySample]

private theorem list_sum_get {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (∑ j : Fin l.length, f (l.get j)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Fin.sum_univ_succ]

private theorem list_sum_eval {ι : Type*} (l : List (ι → ℝ)) (i : ι) :
    l.sum i = (l.map (fun f => f i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.sum_cons, Pi.add_apply, List.map_cons, ih]

private theorem realization {k : ℕ} {D : Distances k} (hD : D ∈ torusCone k) :
    ∃ (n : ℕ) (_ : 0 < n) (m : Fin n → ℕ) (r : Fin n → ℝ)
      (v : Fin k → EuclideanSpace ℂ (Fin n)),
      (∀ j, 2 ≤ m j) ∧ (∀ j, 0 < r j) ∧
      (∀ i, v i ∈ regularPolygonalTorus m r) ∧
      (∀ e : Edge k, dist (v e.val.1) (v e.val.2) ^ 2 = D e) := by
  obtain ⟨l₀, hl₀⟩ := samples_of_mem hD
  let l := dummySample k :: l₀
  have hl : (l.map fun s => planeDistances (samplePoint s)).sum = D := by
    simp [l, dummySample_distances, hl₀]
  let m : Fin l.length → ℕ := fun j => sampleSides (l.get j)
  let r : Fin l.length → ℝ := fun j => sampleRadius (l.get j)
  let v : Fin k → EuclideanSpace ℂ (Fin l.length) :=
    fun i => WithLp.toLp 2 (fun j => samplePoint (l.get j) i)
  refine ⟨l.length, by simp [l], m, r, v, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (l.get j).property.1
  · intro j
    exact (l.get j).property.2.1
  · intro i
    apply mem_regularPolygonalTorus.mpr
    intro j
    let s := l.get j
    refine ⟨samplePoint s i / (sampleRadius s : ℂ), ?_, ?_⟩
    · exact (Polynomial.mem_nthRootsFinset (Nat.zero_lt_two.trans_le s.property.1) 1).mpr (s.property.2.2 i)
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr s.property.2.1.ne')
  · intro e
    rw [EuclideanSpace.dist_sq_eq]
    change (∑ j : Fin l.length, planeDistances (samplePoint (l.get j)) e) = D e
    rw [list_sum_get l (fun s : PolygonSample k => planeDistances (samplePoint s) e)]
    have he := congrFun hl e
    simpa only [list_sum_eval, List.map_map, Function.comp_def] using he

/-- A finite affinely independent set embeds isometrically into a product of one or more
regular polygons, each with at least two vertices and positive circumradius. -/
theorem exists_isometry_mem_regularPolygonalTorus
    {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hX : AffineIndependent ℝ (fun x : X => (x : EuclideanSpace ℝ (Fin d)))) :
    ∃ (n : ℕ) (_ : 0 < n) (m : Fin n → ℕ) (r : Fin n → ℝ)
      (f : X → EuclideanSpace ℂ (Fin n)),
      (∀ i, 2 ≤ m i) ∧ (∀ i, 0 < r i) ∧ Isometry f ∧
      ∀ x, f x ∈ regularPolygonalTorus m r := by
  classical
  let e : X ≃ Fin X.card := X.equivFin
  let p : Fin X.card → EuclideanSpace ℝ (Fin d) := fun i => (e.symm i).val
  have hp : AffineIndependent ℝ p := hX.comp_embedding e.symm.toEmbedding
  obtain ⟨n, hn, m, r, v, hm, hr, hv, hdist⟩ :=
    realization (spaceDistances_mem p hp)
  refine ⟨n, hn, m, r, fun x => v (e x), hm, hr, ?_, fun x => hv (e x)⟩
  apply Isometry.of_dist_eq
  intro x y
  have heq (i j : Fin X.card) : dist (v i) (v j) ^ 2 = dist (p i) (p j) ^ 2 := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact hdist ⟨(i, j), hij⟩
    · simp [hij]
    · simpa only [spaceDistances, dist_comm] using hdist ⟨(j, i), hij⟩
  have hh := heq (e x) (e y)
  have hh' : dist (v (e x)) (v (e y)) = dist (p (e x)) (p (e y)) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hh
  simpa [p, Subtype.dist_eq] using hh'

end EuclideanGeometry
