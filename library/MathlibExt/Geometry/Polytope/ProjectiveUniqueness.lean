/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Projectively unique polytopes

We use homogeneous generators to certify projective uniqueness. It suffices to reconstruct
these generators up to a change of basis and positive rescaling from the zero patterns of
nonnegative linear forms on them. The passage from facets to all such patterns is proved
by enlarging an exposed set while avoiding a specified vertex.
-/

@[expose] public section

namespace MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

/-!
Source: G. M. Ziegler (joint work with K. Adiprasito), Polytopes with low-dimensional realization
spaces, in Discrete Geometry, Oberwolfach Reports 8 (2011), Report 44/2011, pp. 2522-2525, Question
1, DOI 10.4171/OWR/2011/44. UnsolvedMath record UM-30001891 (`OWR-11136-019`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

We use the formulation for projectively unique polytopes, not for unrestricted polytopes.
Realizations are labelled: one matrix must realize the specified bijection of the vertices,
not just take the set of vertices onto the other set.
-/

/-- `V` is the vertex set of a `d`-dimensional convex polytope in `ℝ^d`: a finite set whose affine
span is all of `ℝ^d` and which is in convex position (Mathlib's `ConvexIndependent`: no point of `V`
lies in the convex hull of the others). -/
def IsPolytopeVertexSet {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) = ⊤ ∧
    ConvexIndependent ℝ ((↑) : ↥(V : Set (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))

/-- `F` is the vertex set of a facet of the polytope with vertex set `V`: the nonempty set of all
points of `V` at which some nonzero linear functional attains its maximum over `V`, spanning an
affine subspace of dimension `d - 1`. Nonemptiness says that the functional attains its bound `c`
on `V`; without it the empty set would pass for a facet of a segment. In dimension `0` there are no
facets. -/
def IsFacetVertexSet {d : ℕ} (V F : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  F ⊆ V ∧ F.Nonempty ∧ (∃ (ℓ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ), ℓ ≠ 0 ∧
    (∀ v ∈ V, ℓ v ≤ c) ∧ ∀ v ∈ V, (v ∈ F ↔ ℓ v = c)) ∧
    Module.finrank ℝ (vectorSpan ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) + 1 = d

/-- `f` is a bijection of `V` onto `W` carrying facets exactly onto facets (`IsFacetVertexSet`). -/
def IsCombinatorialEquivalence {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V W : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  Set.BijOn f V W ∧ ∀ F ⊆ V, (IsFacetVertexSet V F ↔ IsFacetVertexSet W (F.image f))

/-- Homogeneous coordinates `(x, 1) ∈ ℝ^{d+1}` of a point `x ∈ ℝ^d`. -/
def homog {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.snoc (fun i => x i) 1

/-- The projective transformation of `ℝ^d` given by an invertible `(d+1) × (d+1)` matrix `M`:
`x ↦ (M (x, 1))_{≤ d} / (M (x, 1))_{d+1}`. -/
noncomputable def projMap {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i =>
    (M.mulVec (homog x)) i.castSucc / (M.mulVec (homog x)) (Fin.last d)

/-- The polytope with vertex set `V` is projectively unique: every combinatorial equivalence onto
the vertex set of another `d`-polytope is induced by an admissible projective transformation
(invertible matrix, denominator positive on `V`, hence on the polytope). -/
def IsProjectivelyUnique {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (W : Finset (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    IsPolytopeVertexSet W → IsCombinatorialEquivalence f V W →
      ∃ M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, M.det ≠ 0 ∧
        (∀ v ∈ V, 0 < (M.mulVec (homog v)) (Fin.last d)) ∧ ∀ v ∈ V, projMap M v = f v

/-- Problem of Perles and Shephard (Question 1 of Oberwolfach Report 44/2011): for each fixed
dimension `d`, there are only finitely many combinatorial types of projectively unique
`d`-polytopes, i.e. finitely many of them represent every type. -/
def finitelyManyProjectivelyUniqueTypes : Prop :=
  ∀ d : ℕ, ∃ L : Finset (Finset (EuclideanSpace ℝ (Fin d))),
    ∀ V : Finset (EuclideanSpace ℝ (Fin d)), IsPolytopeVertexSet V → IsProjectivelyUnique V →
      ∃ W ∈ L, ∃ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCombinatorialEquivalence f V W

end MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

end

namespace MathlibExt.Geometry.Polytope.ProjectiveRigidity

open Module MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {V W : Finset (Space d)}

/-- Every nonempty exposed set missing `x` lies in a facet missing `x`. -/
private theorem separating_facet (hV : IsPolytopeVertexSet V) {x : Space d} (hx : x ∈ V)
    (l : Space d →ₗ[ℝ] ℝ) (c : ℝ) (hle : ∀ v ∈ V, l v ≤ c) (hlt : l x < c)
    (he : ∃ v ∈ V, l v = c) :
    ∃ F, IsFacetVertexSet V F ∧ x ∉ F ∧ ∀ v ∈ V, l v = c → v ∈ F := by
  classical
  let A := V.powerset.filter fun F => ∃ (f : Space d →ₗ[ℝ] ℝ) (b : ℝ),
    f x < b ∧ (∀ v ∈ V, f v ≤ b) ∧ ∀ v ∈ V, (v ∈ F ↔ f v = b)
  have hA : V.filter (fun v => l v = c) ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      l, c, hlt, hle, fun v hv => ?_⟩
    simp [hv]
  obtain ⟨F, hs, hm⟩ := A.exists_le_maximal hA
  obtain ⟨hFV, f, b, hxb, hb, hF⟩ := Finset.mem_filter.mp hm.prop
  have hsub := Finset.mem_powerset.mp hFV
  obtain ⟨a, haV, ha⟩ := he
  have haF := hs (Finset.mem_filter.mpr ⟨haV, ha⟩)
  have hfa := (hF a haV).mp haF
  have hf : f ≠ 0 := by intro eq; simp [eq] at hfa hxb; linarith
  refine ⟨F, ⟨hsub, ⟨a, haF⟩, ⟨f.toContinuousLinearMap, b, fun h => hf ?_, hb, hF⟩,
    le_antisymm ?_ ?_⟩, mt (hF x hx).mp hxb.ne,
    fun v hv hv' => hs (Finset.mem_filter.mpr ⟨hv, hv'⟩)⟩
  · exact LinearMap.ext fun v => DFunLike.congr_fun h v
  · have hk : vectorSpan ℝ (F : Set (Space d)) ≤ f.ker := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr haF), Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      change f (v - a) = 0
      rw [map_sub, hfa, (hF v (hsub hv)).mp hv, sub_self]
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [finrank_euclideanSpace_fin] at this
    exact (Nat.add_le_add_right (Submodule.finrank_mono hk) 1).trans_eq this
  -- Otherwise there is room to tilt the supporting hyperplane about F and x.
  by_contra! hd
  let T : Set (Space d) := insert x (F : Set (Space d))
  have hT : affineSpan ℝ T ≠ ⊤ := by
    intro eq
    have h := finrank_vectorSpan_insert_le_set ℝ (F : Set (Space d)) x
    change finrank ℝ (vectorSpan ℝ T) ≤ _ at h
    rw [← direction_affineSpan, eq, AffineSubspace.direction_top, finrank_top,
      finrank_euclideanSpace_fin] at h
    exact (not_le.mpr hd) h
  obtain ⟨z, hzV, hz⟩ : ∃ z ∈ V, z ∉ affineSpan ℝ T := by
    by_contra! h
    exact hT (top_unique (hV.1 ▸ (affineSpan_le.mpr h)))
  have haT : a ∈ T := Set.mem_insert_of_mem _ haF
  have hn : z - a ∉ vectorSpan ℝ T := by
    rw [← direction_affineSpan]
    exact mt (AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ haT) z).mp hz
  obtain ⟨g, hg, hgz⟩ := LinearMap.exists_extend_of_notMem (0 : vectorSpan ℝ T →ₗ[ℝ] ℝ) hn 1
  have hgT (v) (hv : v ∈ T) : g v = g a := by
    have hh : g (v - a) = 0 := DFunLike.congr_fun hg ⟨_, vsub_mem_vectorSpan ℝ hv haT⟩
    exact sub_eq_zero.mp ((map_sub g v a).symm.trans hh)
  rw [map_sub] at hgz
  let B := V.filter fun v => g a < g v
  let ratio := fun v => (b - f v) / (g v - g a)
  obtain ⟨y, hy, hymin⟩ := B.exists_min_image ratio
    ⟨z, Finset.mem_filter.mpr ⟨hzV, by linarith⟩⟩
  obtain ⟨hyV, hgy⟩ := Finset.mem_filter.mp hy
  let r := ratio y
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hb y hyV)) (sub_nonneg.mpr hgy.le)
  let k := f + r • g
  let t := b + r * g a
  have hk (v) : k v = f v + r * g v := rfl
  have hkt (v) (hv : v ∈ V) : k v ≤ t := by
    rw [hk]
    dsimp [t]
    by_cases h : g a < g v
    · have : r * (g v - g a) ≤ b - f v :=
        (le_div_iff₀ (sub_pos.mpr h)).mp (hymin v (Finset.mem_filter.mpr ⟨hv, h⟩))
      linarith
    exact add_le_add (hb v hv) (mul_le_mul_of_nonneg_left (le_of_not_gt h) hr)
  let G := V.filter fun v => k v = t
  have hG : G ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      k, t, ?_, hkt, fun v hv => by simp [G, hv]⟩
    rw [hk, hgT x (Set.mem_insert _ _)]
    exact add_lt_add_left hxb _
  have hFG : F ⊆ G := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨hsub hv, by
      rw [hk, (hF v (hsub hv)).mp hv, hgT v (Set.mem_insert_of_mem _ hv)]⟩
  have hyG : y ∈ G := by
    have : r * (g y - g a) = b - f y := div_mul_cancel₀ _ (sub_ne_zero.mpr hgy.ne')
    exact Finset.mem_filter.mpr ⟨hyV, by rw [hk]; dsimp [t]; linarith⟩
  exact hgy.ne' (hgT y (Set.mem_insert_of_mem _ (hm.le_of_ge hG hFG hyG)))

private abbrev Pt (d : ℕ) := Space d × ℝ

/-- Facet preservation transfers every nonnegative row, with its strict inequalities. -/
private theorem transfer (hV : IsPolytopeVertexSet V) {f : Space d → Space d}
    (hf : IsCombinatorialEquivalence f V W) (p : Pt d →ₗ[ℝ] ℝ)
    (hp : ∀ v ∈ V, 0 ≤ p (v, 1)) :
    ∃ q : Pt d →ₗ[ℝ] ℝ, ∀ v ∈ V, (p (v, 1) = 0 → q (f v, 1) = 0) ∧
      (0 < p (v, 1) → 0 < q (f v, 1)) := by
  classical
  by_cases he : ∃ a ∈ V, p (a, 1) = 0
  swap
  · refine ⟨LinearMap.snd .., fun v hv => ⟨fun h => (he ⟨v, hv, h⟩).elim, fun _ => one_pos⟩⟩
  let l := -(p.comp (LinearMap.inl ℝ (Space d) ℝ))
  let c := p (0, 1)
  have hpc (v : Space d) : p (v, 1) = c - l v := by
    change p (v, 1) = p (0, 1) - -p (v, 0)
    rw [sub_neg_eq_add, ← map_add]; simp
  let B := V.filter fun v => 0 < p (v, 1)
  have aux (x : ↥B) : ∃ q : Pt d →ₗ[ℝ] ℝ, 0 < q (f x, 1) ∧
      ∀ v ∈ V, 0 ≤ q (f v, 1) ∧ (p (v, 1) = 0 → q (f v, 1) = 0) := by
    obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp x.property
    obtain ⟨a, ha, hpa⟩ := he
    obtain ⟨F, hF, hxF, hsub⟩ := separating_facet hV hx l c
      (fun v hv => sub_nonneg.mp ((hpc v) ▸ hp v hv)) (sub_pos.mp ((hpc x) ▸ hpx))
      ⟨a, ha, (sub_eq_zero.mp ((hpc a).symm.trans hpa)).symm⟩
    obtain ⟨_, _, ⟨g, b, _, hg, hfg⟩, _⟩ := (hf.2 F hF.1).mp hF
    have hlt : g (f x) < b := by
      refine lt_of_le_of_ne (hg _ (hf.1.mapsTo hx)) fun eq => ?_
      obtain ⟨v, hvF, hvx⟩ := Finset.mem_image.mp ((hfg _ (hf.1.mapsTo hx)).mpr eq)
      exact hxF ((hf.1.injOn (hF.1 hvF) hx hvx) ▸ hvF)
    let q := (LinearMap.snd ℝ (Space d) ℝ).smulRight b -
      g.toLinearMap.comp (LinearMap.fst ℝ _ ℝ)
    have hq (v : Space d) : q (v, 1) = b - g v := by simp [q]
    refine ⟨q, by rw [hq]; exact sub_pos.mpr hlt, fun v hv => ?_⟩
    rw [hq]
    refine ⟨sub_nonneg.mpr (hg _ (hf.1.mapsTo hv)), fun hv0 => sub_eq_zero.mpr ?_⟩
    exact ((hfg _ (hf.1.mapsTo hv)).mp (Finset.mem_image_of_mem _
      (hsub v hv (sub_eq_zero.mp ((hpc v).symm.trans hv0)).symm))).symm
  choose q hq hq' using aux
  refine ⟨∑ x, q x, fun v hv => ?_⟩
  rw [LinearMap.sum_apply]
  exact ⟨fun h => Finset.sum_eq_zero fun i _ => (hq' i v hv).2 h, fun h =>
    Finset.sum_pos' (fun i _ => (hq' i v hv).1) ⟨⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩,
      Finset.mem_univ _, hq _⟩⟩

private noncomputable def snocEquiv (d : ℕ) : Pt d ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun x := Fin.snoc (fun i => x.1 i) x.2
  invFun y := ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i => y i.castSucc, y (Fin.last d))
  left_inv x := by ext <;> simp
  right_inv x := by funext i; cases i using Fin.lastCases <;> simp
  map_add' x y := by funext i; cases i using Fin.lastCases <;> simp
  map_smul' r x := by funext i; cases i using Fin.lastCases <;> simp

private theorem projectivity {f : Space d → Space d} (e : Pt d ≃ₗ[ℝ] Pt d)
    (he : ∀ v ∈ V, ∃ r : ℝ, 0 < r ∧ e (v, 1) = r • (f v, (1 : ℝ))) :
    ∃ M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ, M.det ≠ 0 ∧
      (∀ v ∈ V, 0 < (M.mulVec (homog v)) (Fin.last d)) ∧ ∀ v ∈ V, projMap M v = f v := by
  let T := (snocEquiv d).symm.trans (e.trans (snocEquiv d))
  let M := LinearMap.toMatrix' T.toLinearMap
  have hu : IsUnit M := LinearMap.isUnit_toMatrix'_iff.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr T.injective))
  have h (v) (hv : v ∈ V) : ∃ r : ℝ, 0 < r ∧ M.mulVec (homog v) = r • homog (f v) := by
    obtain ⟨r, hr, h⟩ := he v hv
    refine ⟨r, hr, ?_⟩
    rw [LinearMap.toMatrix'_mulVec]
    change snocEquiv d (e ((snocEquiv d).symm (snocEquiv d (v, 1)))) = _
    rw [LinearEquiv.symm_apply_apply, h, map_smul]; rfl
  refine ⟨M, ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨r, hr, h⟩ := h v hv
    rw [h]; simpa [homog] using hr
  obtain ⟨r, hr, h⟩ := h v hv
  ext i
  simp only [projMap, h]
  simp [homog, mul_div_cancel_left₀ _ hr.ne']

variable {E I : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [Nonempty I]

/-- Take an affine chart at a linear form strictly positive on the generators. -/
private theorem chart (X : I → E) (hd : finrank ℝ E = d + 1) (l : E →ₗ[ℝ] ℝ)
    (hl : ∀ i, 0 < l (X i)) :
    ∃ (e : E ≃ₗ[ℝ] Pt d) (v : I → Space d), ∀ i, e (X i) = l (X i) • (v i, (1 : ℝ)) := by
  let a := Classical.arbitrary I
  let u := (l (X a))⁻¹ • X a
  have hu : l u = 1 := by simp [u, (hl a).ne']
  have hn : l ≠ 0 := by intro he; simp [he] at hu
  let b : l.ker ≃ₗ[ℝ] Space d := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_euclideanSpace_fin]; exact Nat.add_right_cancel
      ((Module.Dual.finrank_ker_add_one_of_ne_zero hn).trans hd))
  let p : E →ₗ[ℝ] l.ker := (LinearMap.id - l.smulRight u).codRestrict l.ker
    (by intro x; simp [LinearMap.mem_ker, hu])
  let m := (b.toLinearMap.comp p).prod l
  have hm : Function.Injective m := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hx' : l x = 0 := congrArg Prod.snd hx
    have he : b (p x) = 0 := congrArg Prod.fst hx
    have hp := (map_eq_zero_iff b b.injective).mp he
    have : x - l x • u = 0 := congrArg Subtype.val hp
    simpa [hx'] using this
  let e := LinearEquiv.ofInjectiveOfFinrankEq m hm (by simp [Space, finrank_prod, hd])
  exact ⟨e, fun i => (l (X i))⁻¹ • (e (X i)).1, fun i => Prod.ext
    (smul_inv_smul₀ (hl i).ne' _).symm (mul_one _).symm⟩

/-- **Rigidity criterion in homogeneous coordinates.** Suppose a nonempty finite family `X`
spans a real vector space of dimension `d + 1`, a linear form is positive on `X`, and each
member is the unique zero among the generators of a nonnegative linear form. Suppose also
that every configuration in that space supporting the same nonnegative rows (up to their zero
patterns, possibly with additional rows) maps to `X` by a linear automorphism and positive
rescalings of individual generators. Then there is a projectively unique `d`-polytope
with as many vertices as there are generators. -/
public theorem exists_projectivelyUnique_of_rigid [Fintype I] (X : I → E)
    (hd : finrank ℝ E = d + 1)
    (span : ∀ p : E →ₗ[ℝ] ℝ, (∀ i, p (X i) = 0) → p = 0)
    (l : E →ₗ[ℝ] ℝ) (hl : ∀ i, 0 < l (X i))
    (exposed : ∀ i, ∃ p : E →ₗ[ℝ] ℝ, p (X i) = 0 ∧ ∀ j, j ≠ i → 0 < p (X j))
    (rigid : ∀ Y : I → E,
      (∀ p : E →ₗ[ℝ] ℝ, (∀ i, 0 ≤ p (X i)) → ∃ q : E →ₗ[ℝ] ℝ,
        ∀ i, (p (X i) = 0 → q (Y i) = 0) ∧ (0 < p (X i) → 0 < q (Y i))) →
      ∃ e : E ≃ₗ[ℝ] E, ∀ i, ∃ t : ℝ, 0 < t ∧ e (Y i) = t • X i) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin d)), IsPolytopeVertexSet V ∧
      IsProjectivelyUnique V ∧ V.card = Fintype.card I := by
  classical
  obtain ⟨e, v, hv⟩ := chart X hd l hl
  let V := Finset.univ.image v
  have hmem (i) : v i ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have unique (i) : ∃ p : Space d →ₗ[ℝ] ℝ, ∀ j, j ≠ i → p (v i) < p (v j) := by
    obtain ⟨p, h0, hp⟩ := exposed i
    let q := p.comp e.symm.toLinearMap
    let g := q.comp (LinearMap.inl ℝ (Space d) ℝ)
    have eq (j) : p (X j) = l (X j) * (g (v j) + q (0, 1)) := by
      have H : p (X j) = q (e (X j)) := by simp [q]
      rw [H, hv, map_smul, smul_eq_mul]
      change _ = _ * (q (v j, 0) + q (0, 1))
      rw [← map_add]; simp
    rw [eq, mul_eq_zero] at h0
    refine ⟨g, fun j hj => ?_⟩
    have H := hp j hj
    rw [eq] at H
    linarith [h0.resolve_left (hl i).ne', pos_of_mul_pos_right H (hl j).le]
  have inj : Function.Injective v := by
    intro i j h
    obtain ⟨p, hp⟩ := unique j
    exact by_contra fun hij => (hp i hij).ne (congrArg p h.symm)
  have hV : IsPolytopeVertexSet V := by
    constructor
    · let a := Classical.arbitrary I
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨v a, mem_affineSpan ℝ (Finset.mem_coe.mpr (hmem a))⟩, direction_affineSpan]
      by_contra hn
      obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
      let m := LinearMap.fst ℝ (Space d) ℝ - (LinearMap.snd ℝ (Space d) ℝ).smulRight (v a)
      have he : (g.comp m).comp e.toLinearMap = 0 := by
        apply span
        intro i
        have hz : g (v i - v a) = 0 := hk (vsub_mem_vectorSpan ℝ
          (Finset.mem_coe.mpr (hmem i)) (Finset.mem_coe.mpr (hmem a)))
        simp [m, hv, ← smul_sub, hz]
      apply hg
      refine LinearMap.ext fun x => ?_
      simpa [m] using DFunLike.congr_fun he (e.symm (x, 0))
    · apply convexIndependent_iff_notMem_convexHull_sdiff.mpr
      intro x s
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
      obtain ⟨p, hp⟩ := unique i
      have h : (Subtype.val '' (s \ {x})) ⊆ {z | p (v i) < p z} := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.property
        rw [← hj]
        exact hp j fun h => hy.2 (Subtype.ext (hj.symm.trans ((congrArg v h).trans hi)))
      exact fun hx => (show p (v i) < p x from convexHull_min h
        (convex_halfSpace_gt p.isLinear _) hx).ne (congrArg p hi)
  refine ⟨V, hV, ?_, (Finset.card_image_of_injective _ inj).trans (Finset.card_univ)⟩
  intro W f _ hf
  let Y := fun i => e.symm (f (v i), 1)
  have rows (p : E →ₗ[ℝ] ℝ) (hp : ∀ i, 0 ≤ p (X i)) :
      ∃ q : E →ₗ[ℝ] ℝ, ∀ i, (p (X i) = 0 → q (Y i) = 0) ∧ (0 < p (X i) → 0 < q (Y i)) := by
    let u := p.comp e.symm.toLinearMap
    have hu (i) : p (X i) = l (X i) * u (v i, 1) := by
      calc
        _ = u (e (X i)) := by simp [u]
        _ = _ := by rw [hv, map_smul, smul_eq_mul]
    obtain ⟨q, hq⟩ := transfer hV hf u (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact nonneg_of_mul_nonneg_right ((hu i) ▸ hp i) (hl i))
    refine ⟨q.comp e.toLinearMap, fun i => ?_⟩
    simp only [Y, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hu]
    exact ⟨fun h => (hq _ (hmem i)).1 ((mul_eq_zero.mp h).resolve_left (hl i).ne'),
      fun h => (hq _ (hmem i)).2 (pos_of_mul_pos_right h (hl i).le)⟩
  obtain ⟨T, hT⟩ := rigid Y rows
  apply projectivity (e.symm.trans (T.symm.trans e))
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t, ht, h⟩ := hT i
  refine ⟨(t * l (X i))⁻¹, inv_pos.mpr (mul_pos ht (hl i)), ?_⟩
  have he : (e.symm.trans (T.trans e)) (f (v i), 1) = (t * l (X i)) • (v i, (1 : ℝ)) := by
    change e (T (Y i)) = _
    rw [h, map_smul, hv, mul_smul]
  apply (e.symm.trans (T.trans e)).injective
  rw [map_smul, he, inv_smul_smul₀ (mul_pos ht (hl i)).ne']
  simp

end MathlibExt.Geometry.Polytope.ProjectiveRigidity
