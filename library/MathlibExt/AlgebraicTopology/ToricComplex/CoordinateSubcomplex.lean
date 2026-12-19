/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Connected

/-!
# Coordinate subcomplexes of the torus

We keep the vertex set of the ambient coordinate simplex fixed; an individual subcomplex
can omit vertices. The all-zero torus point belongs to each toric subspace even when the
simplicial complex has no faces.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  Example 3.23, pp. 227–228. Page numbers here are those of that edition.
-/

public noncomputable section

open Set Function Topology Convexity

namespace AlgebraicTopology.CoordinateTorus

variable {ι : Type*} [Fintype ι]

/-- **Nonbasepoint coordinates of a torus point.**
The support of a point of a finite torus is the set of indices where its coordinate differs
from the basepoint of the corresponding circle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the product cells. The support notation
records their labels. -/
def support (x : UnitAddTorus ι) : Finset ι := by
  classical exact Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem mem_support {x : UnitAddTorus ι} {i : ι} : i ∈ support x ↔ x i ≠ 0 := by
  classical simp [support]

@[simp] theorem support_zero : support (0 : UnitAddTorus ι) = ∅ := by classical ext; simp

/-- **Coordinate cells in the product cell structure of a torus.**
In a finite product of circles $\mathbb R/\mathbb Z$, the cell labeled by a subset $s$ consists
of the points with precisely the coordinates in $s$ different from the circle basepoint $0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the minimal circle cell structure and
its product cells. -/
@[expose] def cell (s : Finset ι) : Set (UnitAddTorus ι) := {x | support x = s}

private lemma mem_cell {s : Finset ι} {x : UnitAddTorus ι} :
    x ∈ cell s ↔ ∀ i, i ∈ s ↔ x i ≠ 0 := by
  change support x = s ↔ _
  rw [Finset.ext_iff]; simp only [mem_support, iff_comm]

private lemma half_ne : (((1 / 2 : ℝ) : UnitAddCircle)) ≠ 0 := by
  exact fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)).mp h)

private def sample (s : Finset ι) : UnitAddTorus ι := by
  classical exact fun i => if i ∈ s then ((1 / 2 : ℝ) : UnitAddCircle) else 0

private lemma sample_mem (s : Finset ι) : sample s ∈ cell s := by
  classical
  apply mem_cell.mpr; intro i; by_cases hi : i ∈ s
  · simp only [sample, hi, true_iff]; exact half_ne
  · simp [sample, hi]

/-- **Closure of a coordinate cell of a torus.**
The closure of the cell labeled by $s$ is the coordinate subtorus: it consists of all points
whose nonzero coordinates form a subset of $s$. In particular it contains every cell indexed
by a subset of $s$ and no other cells.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the product cells and their faces.
The closure formula in support coordinates is derived here. -/
theorem closure_cell (s : Finset ι) : closure (cell s) = {x | support x ⊆ s} := by
  classical
  let W (i : ι) : Set UnitAddCircle := if i ∈ s then {0}ᶜ else {0}
  have eq : cell s = univ.pi W := by
    ext x; rw [mem_cell]; simp only [mem_pi, mem_univ, forall_true_left]
    exact forall_congr' fun i => by by_cases h : i ∈ s <;> simp [W, h]
  have : Nontrivial UnitAddCircle := ⟨⟨_, _, half_ne⟩⟩
  rw [eq, closure_pi_set]; ext x
  simp only [mem_pi, mem_univ, forall_true_left, mem_ofPred_eq, Finset.subset_iff, mem_support]
  apply forall_congr'; intro i; by_cases h : i ∈ s <;> simp [W, h]

private def circleChart : Ioo (0 : ℝ) 1 ≃ₜ {x : UnitAddCircle // x ≠ 0} :=
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0
  (Homeomorph.setCongr (show Ioo (0 : ℝ) 1 = e.source by simp [e])).trans
    (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr (show e.target = {x | x ≠ 0} by
      ext x; change (x ≠ ((0 : ℝ) : UnitAddCircle)) ↔ x ≠ 0; rw [AddCircle.coe_zero])))

private def fill (s : Finset ι) (y : s → UnitAddCircle) : UnitAddTorus ι := by
  classical exact fun i => if hi : i ∈ s then y ⟨i, hi⟩ else 0

omit [Fintype ι] in
private lemma continuous_fill (s : Finset ι) : Continuous (fill s) := by
  classical apply continuous_pi; intro i; by_cases hi : i ∈ s
  · simpa only [fill, dite_eq_left hi] using (continuous_apply (⟨i, hi⟩ : s))
  · simpa only [fill, dite_eq_right hi] using (continuous_const (y := (0 : UnitAddCircle)))

/-- **A torus cell is parametrized by an open cube.**
The coordinate cell labeled by $s$ is homeomorphic to $(0,1)^s$. The forward map reduces the
coordinates in $s$ modulo one and sets all remaining circle coordinates to zero. For empty
$s$ this parametrizes the single vertex.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the product cells of the torus and its
cube quotient. The explicit open-cube homeomorphism is derived here. -/
def cellChart (s : Finset ι) : (s → Ioo (0 : ℝ) 1) ≃ₜ cell s := by
  classical
  let E := Homeomorph.piCongrRight fun _ : s => circleChart
  let coord (x : cell s) (i : s) : {z : UnitAddCircle // z ≠ 0} :=
    ⟨x.val i, (mem_cell.mp x.property i).mp i.property⟩
  let pad (y : s → {z : UnitAddCircle // z ≠ 0}) : cell s :=
    ⟨fill s (fun i => (y i).val), by
      apply mem_cell.mpr; intro i; by_cases hi : i ∈ s
      · simp only [fill, hi, dite_true, true_iff]; exact (y ⟨i, hi⟩).property
      · simp [fill, hi]⟩
  refine E.trans { toFun := pad, invFun := coord, left_inv := ?_, right_inv := ?_,
                   continuous_toFun := ?_, continuous_invFun := ?_ }
  · intro y; funext i; apply Subtype.ext; simp [coord, pad, fill, i.property]
  · intro x; apply Subtype.ext; funext i; by_cases hi : i ∈ s
    · simp [pad, coord, fill, hi]
    · have hx : x.val i = 0 := not_ne_iff.mp (fun hn => hi ((mem_cell.mp x.property i).mpr hn))
      simp [pad, fill, hi, hx]
  · apply Continuous.subtype_mk
    exact (continuous_fill s).comp (continuous_pi fun i => continuous_subtype_val.comp
      (continuous_apply i))
  · exact continuous_pi fun i => ((continuous_apply i.val).comp continuous_subtype_val).subtype_mk _

/-- **The closed cube on a finite set of torus coordinates.**
Let $I$ be an index set and $s\subseteq I$ finite. This is the continuous map
$[0,1]^s\to(\mathbb R/\mathbb Z)^I$ that reduces each coordinate in $s$ modulo one and sets
every coordinate outside $s$ to zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the finite torus as a cube with opposite
faces identified. The map into a product with arbitrary index set is defined here. -/
def cubeMap (s : Finset ι) : C(s → Icc (0 : ℝ) 1, UnitAddTorus ι) :=
  ⟨fun u => fill s (fun i => ((u i : ℝ) : UnitAddCircle)), (continuous_fill s).comp
    (continuous_pi fun i => (AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp (continuous_apply i)))⟩

omit [Fintype ι] in
@[simp] theorem cubeMap_active (s : Finset ι) (u : s → Icc (0 : ℝ) 1) (i : s) :
    cubeMap s u i = ((u i : ℝ) : UnitAddCircle) := by classical simp [cubeMap, fill, i.property]

omit [Fintype ι] in
@[simp] theorem cubeMap_inactive (s : Finset ι) (u : s → Icc (0 : ℝ) 1) {i : ι} (hi : i ∉ s) :
    cubeMap s u i = 0 := by classical simp [cubeMap, fill, hi]

/-- **The image of the characteristic cube of a torus cell.**
Let $I$ be a finite index set and $s\subseteq I$. The image in the torus
$(\mathbb R/\mathbb Z)^I$ of the closed cube $[0,1]^s$ under the cube map is exactly the
closure of the cell labeled by $s$. Endpoints are identified modulo one, not retained as
distinct boundary points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the opposite-face quotient and its
product cells. The image formula is derived here. -/
theorem range_cubeMap (s : Finset ι) : range (cubeMap s) = closure (cell s) := by
  classical
  rw [closure_cell]; ext x; constructor
  · rintro ⟨u, rfl⟩ i hi; by_contra hn; exact mem_support.mp hi (by simp [cubeMap, fill, hn])
  · intro hx; change support x ⊆ s at hx
    have hr (i : s) := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (x i)
    choose r hI heq using hr
    refine ⟨fun i => ⟨r i, Ico_subset_Icc_self (hI i)⟩, ?_⟩
    funext i; by_cases hi : i ∈ s
    · simpa [cubeMap, fill, hi] using heq ⟨i, hi⟩
    · have hz : x i = 0 := not_ne_iff.mp (fun hn => hi (hx (mem_support.mpr hn)))
      simp [cubeMap, fill, hi, hz]

@[simp] theorem cellChart_apply (s : Finset ι) (u : s → Ioo (0 : ℝ) 1) :
    (cellChart s u).val = cubeMap s (fun i => ⟨(u i).val, Ioo_subset_Icc_self (u i).property⟩) := by
  unfold cellChart circleChart cubeMap; rfl

/-- **The toric subspace of a simplicial complex.**
For a simplicial subcomplex $K$ of a simplex on a finite set of vertices, its toric subspace
is the union of the basepoint and the cells whose coordinate supports are nonempty faces of
$K$. Vertices of the ambient simplex may be absent from $K$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228. -/
@[expose] def carrier (K : PreAbstractSimplicialComplex ι) : Set (UnitAddTorus ι) :=
  {x | support x = ∅ ∨ support x ∈ K}

omit [Fintype ι] in
private lemma face_or_empty {K : PreAbstractSimplicialComplex ι} {s t : Finset ι}
    (hs : s = ∅ ∨ s ∈ K) (ht : t ⊆ s) : t = ∅ ∨ t ∈ K := by
  rcases hs with rfl | h
  · exact Or.inl (Finset.subset_empty.mp ht)
  · by_cases e : t = ∅
    · exact Or.inl e
    · exact Or.inr ((K.isRelLowerSet_faces h).2 ht (Finset.nonempty_iff_ne_empty.mpr e))

/-- **The toric subspace of a finite simplicial complex is closed.**
In the finite coordinate torus, the union of the vertex and the cells labeled by the faces
of a simplicial complex is a closed subspace.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the coordinate subcomplexes. The
closedness assertion follows here from the cell-closure formula. -/
theorem isClosed_carrier (K : PreAbstractSimplicialComplex ι) : IsClosed (carrier K) := by
  classical
  have h : carrier K = ⋃ s : {s : Finset ι // s = ∅ ∨ s ∈ K}, closure (cell s.val) := by
    ext x; simp only [mem_iUnion, closure_cell, mem_ofPred_eq]
    exact ⟨fun hx => ⟨⟨support x, hx⟩, Finset.Subset.rfl⟩,
      fun ⟨s, hs⟩ => face_or_empty s.property hs⟩
  rw [h]; exact isClosed_iUnion_of_finite fun _ => isClosed_closure

/-- **Closed cellular subspaces of the coordinate torus.**
A based coordinate-cell union is a closed subset of the finite torus containing the vertex
and containing the whole coordinate cell through each of its points.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for subcomplexes of the product cell
structure. The closed-set formulation is used here. -/
abbrev CellUnions (ι : Type*) [Fintype ι] :=
  {U : Set (UnitAddTorus ι) // IsClosed U ∧ 0 ∈ U ∧ ∀ x ∈ U, cell (support x) ⊆ U}

private def faces (U : CellUnions ι) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ cell s ⊆ U.val}
  isRelLowerSet_faces := by
    intro s hs; refine ⟨hs.1, ?_⟩; intro t hts ht
    refine ⟨ht, fun x hx => closure_minimal hs.2 U.property.1 ?_⟩
    rw [closure_cell]; change support x ⊆ s; rwa [show support x = t from hx]

/-- **Simplicial classification of coordinate subcomplexes of a finite torus.**
The simplicial subcomplexes of a coordinate simplex, ordered by inclusion, correspond to
the closed unions of whole coordinate cells in the torus containing its basepoint. The map
sends a complex to its toric subspace, and its inverse retains exactly the nonempty labels
of the cells it contains. Both maps preserve inclusion, including for the complex without faces.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, pp. 227–228, for the correspondence in the product cell
structure. The order isomorphism with closed unions of coordinate cells is derived here. -/
def classification : PreAbstractSimplicialComplex ι ≃o CellUnions ι where
  toFun K := ⟨carrier K, isClosed_carrier K, Or.inl support_zero, fun x hx y hy => by
    change support y = support x at hy
    change support y = ∅ ∨ support y ∈ K; rwa [hy]⟩
  invFun := faces
  left_inv K := by
    apply SetLike.coe_injective; ext s; change (s.Nonempty ∧ cell s ⊆ carrier K) ↔ s ∈ K
    constructor
    · rintro ⟨hs, h⟩
      have ht := h (sample_mem s)
      change support (sample s) = ∅ ∨ support (sample s) ∈ K at ht
      rw [show support (sample s) = s from sample_mem s] at ht
      exact ht.resolve_left hs.ne_empty
    · intro h; refine ⟨(K.isRelLowerSet_faces h).1, fun x hx => ?_⟩
      exact Or.inr ((show support x = s from hx) ▸ h)
  right_inv U := by
    apply Subtype.ext; ext x; change (support x = ∅ ∨ _ ∧ cell (support x) ⊆ U.val) ↔ _
    constructor
    · rintro (he | ⟨_, h⟩)
      · have hx : x = 0 := by
          funext i; by_contra hn
          have hm : i ∈ support x := mem_support.mpr hn
          simp [he] at hm
        exact hx ▸ U.property.2.1
      · exact h rfl
    · intro hx; by_cases he : support x = ∅
      · exact Or.inl he
      · exact Or.inr ⟨Finset.nonempty_iff_ne_empty.mpr he, U.property.2.2 x hx⟩
  map_rel_iff' := by
    intro K L; constructor
    · intro h s hs
      have hm : support (sample s) = s := sample_mem s
      have hmem : sample s ∈ carrier K := Or.inr (hm.symm ▸ hs)
      have ht := h hmem
      change support (sample s) = ∅ ∨ support (sample s) ∈ L at ht
      rw [show support (sample s) = s from sample_mem s] at ht
      exact ht.resolve_left (K.isRelLowerSet_faces hs).1.ne_empty
    · intro h x hx; exact hx.imp_right (fun hs => h hs)

@[simp] theorem classification_val (K : PreAbstractSimplicialComplex ι) :
    (classification K).val = carrier K := by unfold classification; rfl

/-- **A small simplex slice in the quotient cube of a torus.**
For an index set $I$ and a real number $\epsilon$, this is the continuous map sending finitely
supported nonnegative barycentric weights $t_i$ of sum one to $(\epsilon t_i\bmod 1)_{i\in I}$.
For finite $I$ and $0<\epsilon<1$ it is a closed embedding (`isClosedEmbedding_slice`), and the
inverse image of the toric subspace of a simplicial complex $K$ consists of the weights whose
support is a face of $K$ (`preimage_carrier`).

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, p. 228, for a small positive slice of a finite cube.
The formula for arbitrary index sets and real scales is given here. -/
@[expose] def slice (ε : ℝ) : C(StdSimplex ℝ ι, UnitAddTorus ι) :=
  ⟨fun t i => ((ε * t.weights i : ℝ) : UnitAddCircle), continuous_pi fun i =>
    (AddCircle.continuous_mk' 1).comp (continuous_const.mul
      (StdSimplex.continuous_weights_apply ℝ i))⟩

omit [Fintype ι] in
private lemma scaled_mem {ε : ℝ} (hε : ε ∈ Ioo 0 1) (t : StdSimplex ℝ ι) (i : ι) :
    ε * t.weights i ∈ Ico 0 (0 + 1) := by
  refine ⟨mul_nonneg hε.1.le (t.weights_nonneg i), ?_⟩
  simpa only [zero_add] using
    (mul_le_of_le_one_right hε.1.le (t.weights_apply_le_one i)).trans_lt hε.2

omit [Fintype ι] in
/-- **The small simplex embeds in the torus.**
For $0<\epsilon<1$, reducing the scaled barycentric coordinates of a finite standard simplex
modulo one is a closed embedding into the torus.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, p. 228, for the small positive slice of the finite cube.
The closed embedding for every $0<\epsilon<1$ is derived here. -/
theorem isClosedEmbedding_slice [Finite ι] {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    IsClosedEmbedding (slice (ι := ι) ε) := by
  apply (slice ε).continuous.isClosedEmbedding
  intro x y h; apply StdSimplex.ext; ext i
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (scaled_mem hε x i) (scaled_mem hε y i)).mp
    (congrFun h i)
  exact mul_left_cancel₀ hε.1.ne' he

@[simp] theorem support_slice {ε : ℝ} (hε : ε ∈ Ioo 0 1) (t : StdSimplex ℝ ι) :
    support (slice ε t) = t.weights.support := by
  classical ext i
  simp only [mem_support, Finsupp.mem_support_iff]
  apply not_congr
  change ((ε * t.weights i : ℝ) : UnitAddCircle) = 0 ↔ t.weights i = 0
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by simpa using scaled_mem hε t i)]
  simp [hε.1.ne']

/-- **The simplex slice recovers the simplicial subcomplex.**
For $0<\epsilon<1$, the inverse image of the toric subspace of $K$ under the small-simplex
embedding is precisely the union of its simplex faces: the support of the barycentric
weights must be a face of $K$. The torus vertex does not add an empty face to this slice.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, p. 228, for recovery by a small positive slice.
The support formula for every $0<\epsilon<1$ is derived here. -/
theorem preimage_carrier (K : PreAbstractSimplicialComplex ι) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    slice ε ⁻¹' carrier K = {t | t.weights.support ∈ K} := by
  ext t; change (support (slice ε t) = ∅ ∨ support (slice ε t) ∈ K) ↔ _
  simp only [support_slice hε, t.support_weights_nonempty.ne_empty, false_or, mem_ofPred_eq]

/-- **Reading the faces of a toric subcomplex at slice barycenters.**
For a nonempty label $s$ and $0<\epsilon<1$, the slice image of the barycenter of the simplex
face on $s$ belongs to the toric subspace of $K$ if and only if $s$ is a face of $K$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.2, Example 3.23, p. 228, for recovery by a small positive slice.
The barycenter test for every $0<\epsilon<1$ is derived here. -/
theorem slice_subBarycenter_mem (K : PreAbstractSimplicialComplex ι) {ε : ℝ}
    (hε : ε ∈ Ioo 0 1) (s : Finset ι) (hs : s.Nonempty) :
    slice ε (StdSimplex.subBarycenter s hs) ∈ carrier K ↔ s ∈ K := by
  classical
  let b := StdSimplex.subBarycenter (K := ℝ) s hs
  change b ∈ slice ε ⁻¹' carrier K ↔ _
  rw [preimage_carrier K hε]; change b.weights.support ∈ K ↔ _
  suffices b.weights.support = s by rw [this]
  ext i; rw [Finsupp.mem_support_iff]; by_cases hi : i ∈ s
  · have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    simp [b, StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, hi, hpos.ne']
  · simp [b, hi, StdSimplex.subBarycenter_weights_apply_eq_zero s hs i hi]

end AlgebraicTopology.CoordinateTorus
