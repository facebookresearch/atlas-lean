/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.OrbitDivisors
public import MathlibExt.RingTheory.OrbitSeries.ScalarQuotients
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The two lattices from a frame

A tuple of coefficients gives a linear combination of the orbit columns. Reversing the row
index and substituting by that row interchanges a scalar multiplier and the argument of a
column. Thus the same nonsingular matrix proves independence of both types of combination.
Cramer denominators control the cokernel and also the inverse image of a second frame.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

variable {p n : ℕ} {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "K" => ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "Gr" => Subgroup (GL (Fin n) (ZMod p))
local notation "H" => homogeneousSubmodule (Fin n) (ZMod p)

/-- Degree `m` within the fixed subalgebra, as a subspace of that algebra itself. -/
def fixedPiece (G : Gr) (m : ℕ) : Submodule K (fixedRing G) :=
  (H m).comap (fixedRing G).val.toLinearMap

variable [Fact p.Prime]

/-- The space of polynomial tuples all of whose entries have degree `m` in the homogeneous
sense. The zero polynomial is allowed in every coordinate. -/
def rowPiece (G : Gr) := shiftedPi (0 : G → ℕ) H

/-- Membership in the polynomial row space is tested on each coordinate. -/
theorem mem_rowPiece {m : ℕ} {v : G → S} : v ∈ rowPiece G m ↔ ∀ g, (v g).IsHomogeneous m := by
  simp [rowPiece, mem_shiftedPi]

/-- Multiplication by a homogeneous polynomial adds its degree to the specified row degree,
by `MvPolynomial.IsHomogeneous.mul` in each coordinate. -/
theorem row_smul {m r : ℕ} {v : G → S} {a : S} (ha : a.IsHomogeneous r) (hv : v ∈ rowPiece G m) :
    a • v ∈ rowPiece G (r + m) := mem_rowPiece.mpr fun i => ha.mul (mem_rowPiece.mp hv i)

/-- The twist sends a tuple `v` to the tuple with entry `substBy g (v g⁻¹)` in row `g`. -/
def twist (G : Gr) : (G → S) →ₗ[K] (G → S) where
  toFun v g := substBy g (v g⁻¹)
  map_add' _ _ := funext fun g => map_add (substBy g) _ _
  map_smul' r v := funext fun g => map_smul (substBy g).toLinearMap r (v g⁻¹)

/-- Reversing and substituting twice fixes every tuple. -/
@[simp] theorem twist_twice (v : G → S) : twist G (twist G v) = v := by
  funext g
  change substBy g (substBy g⁻¹ (v g⁻¹⁻¹)) = _
  rw [inv_inv, ← substBy_mul, inv_mul_cancel, substBy_one]

/-- Reversing and substituting interchanges a column's argument and its polynomial multiplier. -/
theorem twist_column (G : Gr) (a b : S) : twist G (a • column G b) = b • column G a := by
  funext g
  change substBy g (a * substBy g⁻¹ b) = b * substBy g a
  rw [map_mul, ← substBy_mul, inv_mul_cancel, substBy_one, mul_comm]

/-- The twist preserves and reflects homogeneous degree in all coordinates. -/
theorem twist_mem {m : ℕ} {v : G → S} : twist G v ∈ rowPiece G m ↔ v ∈ rowPiece G m := by
  have h (w : G → S) (hw : w ∈ rowPiece G m) : twist G w ∈ rowPiece G m :=
    mem_rowPiece.mpr fun g => substBy_homogeneous g (mem_rowPiece.mp hw g⁻¹)
  exact ⟨fun hv => by simpa only [twist_twice] using h _ hv, h _⟩

/-- Degree pieces of a polynomial ring in `n` variables over the prime field are independent,
by `DirectSum.IsInternal.submodule_iSupIndep` applied to `MvPolynomial.decomposition`. -/
theorem poly_independent (p n : ℕ) [Fact p.Prime] :
    iSupIndep (homogeneousSubmodule (Fin n) (ZMod p)) := by
  let _ := MvPolynomial.decomposition (σ := Fin n) (R := ZMod p)
  exact (DirectSum.Decomposition.isInternal _).submodule_iSupIndep

/-- Each homogeneous piece of the polynomial ring over the prime field is finite-dimensional,
by `MvPolynomial.homogeneousSubmodule_fg`. -/
theorem poly_finite (p n m : ℕ) [Fact p.Prime] :
    FiniteDimensional (ZMod p) (homogeneousSubmodule (Fin n) (ZMod p) m) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ m)

private theorem degree_divide {i m : ℕ} {a b : S} (ha : a.IsHomogeneous i) (ha' : a ≠ 0)
    (hab : (a * b).IsHomogeneous m) (hb : b ≠ 0) : i ≤ m ∧ b.IsHomogeneous (m - i) := by
  have he := hab.totalDegree (mul_ne_zero ha' hb)
  rw [totalDegree_mul_of_isDomain ha' hb, ha.totalDegree ha'] at he
  refine ⟨by omega, ?_⟩
  rw [show m - i = b.totalDegree by omega]
  exact homogeneous_of_dvd hab (mul_ne_zero ha' hb) (dvd_mul_left _ _)

/-- In positive dimension over the prime field, the polynomial grading satisfies the scalar
hypotheses with pole bound equal to the number of variables. -/
theorem poly_data (p n : ℕ) [Fact p.Prime] :
    ScalarData (homogeneousSubmodule (Fin (n + 1)) (ZMod p)) (n + 1) := by
  refine ⟨isHomogeneous_one _ _, fun m => poly_finite _ _ m, ?_, ?_, ?_,
    ⟨1, 0, polynomial_jet p n⟩⟩
  · intro i j a b ha hb
    exact IsHomogeneous.mul ha hb
  · intro i m a b ha ha' hab hb
    exact degree_divide ha ha' hab hb
  · exact ⟨Fin (n + 1), inferInstance, X, fun _ => 1, adjoin_range_X, fun _ => Nat.one_pos,
      fun j => isHomogeneous_X _ j⟩

/-- The fixed-algebra pieces have exactly the Poincaré series of the invariant components. -/
theorem hilbert_fixedPiece (G : Gr) : hilbert (fixedPiece G) = poincareSeries G := by
  have hf : Function.Injective (fixedRing G).val.toLinearMap := fun _ _ => Subtype.ext
  rw [← hilbert_map (fixedPiece G) hf]
  have eq : (fun m => (fixedPiece G m).map (fixedRing G).val.toLinearMap) =
      invariantComponent G := by
    funext m
    ext f
    rw [mem_invariantComponent]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨ha, a.property⟩,
      fun h => ⟨⟨f, h.2⟩, h.1, rfl⟩⟩
  rw [eq]; rfl

/-- For every matrix subgroup in positive dimension over the prime field the fixed pieces
satisfy the scalar hypotheses with pole bound equal to the number of variables. -/
theorem fixed_data (G : Subgroup (GL (Fin (n + 1)) (ZMod p))) :
    ScalarData (fixedPiece G) (n + 1) := by
  refine ⟨isHomogeneous_one _ _, ?_, ?_, ?_, homogeneous_generators G, ?_⟩
  · intro m
    have := poly_finite p (n + 1) m
    let f : fixedPiece G m →ₗ[ZMod p] homogeneousSubmodule (Fin (n + 1)) (ZMod p) m :=
      ((fixedRing G).val.toLinearMap.domRestrict (fixedPiece G m)).codRestrict _
        (fun v => v.property)
    apply Module.Finite.of_injective f
    intro x y e
    have e' := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext e')
  · intro i j a b ha hb
    exact IsHomogeneous.mul (φ := a.val) (ψ := b.val) ha hb
  · intro i m a b ha ha' hab hb
    exact degree_divide (a := a.val) (b := b.val) ha (fun e => ha' (Subtype.ext e)) hab
      (fun e => hb (Subtype.ext e))
  · rw [hilbert_fixedPiece]; exact invariant_poleBound G

/-- Relatively prime polynomials fixed by `G` satisfy cancellation of the second factor
modulo the first inside the fixed algebra, provided the first is nonzero. -/
theorem fixed_regular {a b : fixedRing G} (ha : (a : S) ≠ 0) (h : IsRelPrime (a : S) (b : S))
    (x : fixedRing G) (hx : a ∣ b * x) : a ∣ x := by
  have hd : (a : S) ∣ (b : S) * (x : S) := map_dvd (fixedRing G).val hx
  obtain ⟨y, hy⟩ := h.dvd_of_dvd_mul_left hd
  have hf : y ∈ fixedRing G := by
    rw [mem_fixedRing]
    intro g
    have he := congrArg (substBy g) hy
    rw [mem_fixedRing.mp x.property g, map_mul, mem_fixedRing.mp a.property g, hy] at he
    exact mul_left_cancel₀ ha he.symm
  exact ⟨⟨y, hf⟩, Subtype.ext hy⟩

namespace Frame

variable [Fintype G] [DecidableEq G]

/-- The fixed-algebra span of the inputs of a frame. -/
def base (c : Frame G) : Submodule (fixedRing G) S :=
  Submodule.span (fixedRing G) (Set.range c.b)

/-- The polynomial span of the orbit columns of the frame. -/
def rows (c : Frame G) : Submodule S (G → S) :=
  Submodule.span S (Set.range fun j => column G (c.b j))

/-- Polynomial linear combination of the substitution columns, viewed over the base field. -/
def combine (c : Frame G) : (G → S) →ₗ[K] (G → S) :=
  (orbitMatrix c.b).mulVecLin.restrictScalars K

/-- The comparison map obtained by twisting the column combination. -/
def compareMap (c : Frame G) : (G → S) →ₗ[K] (G → S) := (twist G).comp c.combine

/-- The column combination is injective by `Matrix.mulVec_injective_of_det_ne_zero`. -/
theorem combine_injective (c : Frame G) : Function.Injective c.combine :=
  Matrix.mulVec_injective_of_det_ne_zero c.regular

/-- The twisted combination is injective as well. -/
theorem compare_injective (c : Frame G) : Function.Injective c.compareMap :=
  (Function.LeftInverse.injective (twist_twice (G := G))).comp c.combine_injective

/-- In the column combination only the frame inputs are substituted, by
`Matrix.vecMul_transpose` and `Matrix.vecMul_eq_sum`. -/
theorem combine_apply (c : Frame G) (u : G → S) :
    c.combine u = ∑ i, u i • column G (c.b i) := by
  exact (Matrix.vecMul_transpose (orbitMatrix c.b) u).symm.trans (Matrix.vecMul_eq_sum u _)

/-- In the twisted combination the frame inputs are outside the substitution. -/
theorem compare_apply (c : Frame G) (u : G → S) :
    c.compareMap u = ∑ i, c.b i • column G (u i) := by
  rw [compareMap, LinearMap.comp_apply, combine_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => twist_column _ _ _

/-- Over the fixed subalgebra the comparison map commutes with scalar multiplication. -/
theorem compare_smul (c : Frame G) (a : fixedRing G) (u : G → S) :
    c.compareMap (a • u) = a • c.compareMap u := by
  rw [compare_apply, compare_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext g
  change c.b i * substBy g (a.val * u i) = a.val * (c.b i * substBy g (u i))
  rw [map_mul, mem_fixedRing.mp a.property g, mul_left_comm]

/-- For a frame `c` of a matrix subgroup over the prime field, a tuple `v` belongs to
`c.rows` exactly when there exists a polynomial tuple `u` with `c.combine u = v`, by
`Submodule.mem_span_range_iff_exists_fun`. -/
theorem mem_rows (c : Frame G) {v : G → S} : v ∈ c.rows ↔ ∃ u, c.combine u = v := by
  rw [rows, Submodule.mem_span_range_iff_exists_fun]
  simp only [combine_apply]

/-- A combination has homogeneous degree `m` exactly when the coefficients have the
complementary degrees, with zero coefficients required for frame degrees exceeding `m`. -/
theorem combine_mem (c : Frame G) {m : ℕ} {u : G → S} :
    c.combine u ∈ rowPiece G m ↔ u ∈ shiftedPi c.d H m := by
  let _ : GradedAlgebra H := MvPolynomial.gradedAlgebra
  let w (j : G) := if c.d j ≤ m then homogeneousComponent (m - c.d j) (u j) else 0
  have proj (g : G) : homogeneousComponent m (c.combine u g) = c.combine w g := by
    change homogeneousComponent m ((orbitMatrix c.b).mulVec u g) = (orbitMatrix c.b).mulVec w g
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : orbitMatrix c.b g j ∈ H (c.d j) := substBy_homogeneous g (c.hom j)
    have eq := DirectSum.coe_decompose_mul_of_left_mem H (b := u j) m h
    have e (a : S) (d : ℕ) : ((DirectSum.decompose H a d : H d) : S) =
        homogeneousComponent d a := MvPolynomial.decomposition.decompose'_apply a d
    simp only [e] at eq
    rw [eq]; unfold w; split <;> simp
  have iff : c.combine u ∈ rowPiece G m ↔ w = u := by
    rw [mem_rowPiece]
    constructor
    · intro h
      apply c.combine_injective
      exact funext fun g => (proj g).symm.trans (homogeneousComponent_eq_self (h g))
    · intro e g
      have he := proj g
      rw [e] at he
      exact he ▸ homogeneousComponent_isHomogeneous m (c.combine u g)
  rw [iff, funext_iff, mem_shiftedPi]
  apply forall_congr'
  intro j
  unfold w
  split
  · exact ⟨fun he => he ▸ homogeneousComponent_mem _ _, homogeneousComponent_eq_self⟩
  · exact eq_comm

/-- The comparison map has the same degree shifts as the original column combination. -/
theorem compare_mem (c : Frame G) {m : ℕ} {u : G → S} :
    c.compareMap u ∈ rowPiece G m ↔ u ∈ shiftedPi c.d H m :=
  twist_mem.trans c.combine_mem

/-- For a frame `c` of a matrix subgroup `G` over the prime field, if `γ` is invariant and
clears the Cramer denominators of `c`, then for every polynomial `v` there exist coefficients
`u i` in the fixed ring of `G` with `∑ i, u i • c.b i = γ * v`. -/
theorem express (c : Frame G) {γ : S} (fix : γ ∈ fixedRing G) (clear : c.Clears γ) (v : S) :
    ∃ u : G → fixedRing G, ∑ i, u i • c.b i = γ * v := by
  choose y hy using clear v
  let D := (orbitMatrix c.b).det
  let C := (orbitMatrix c.b).cramer (column G v)
  have hn : D ≠ 0 := c.regular
  have hf (i : G) : y i ∈ fixedRing G := by
    have hi : D * C i ∈ fixedRing G := by
      unfold C; rw [cramer_column]; exact orbit_det_mul_mem _ _
    have hd : D * D ∈ fixedRing G := orbit_det_mul_mem _ _
    have he : D * D * y i = γ * (D * C i) := by
      rw [mul_assoc, ← show γ * C i = D * y i from hy i, mul_left_comm]
    have hv := he.symm ▸ (fixedRing G).mul_mem fix hi
    rw [mem_fixedRing]
    intro g
    have e := mem_fixedRing.mp hv g
    rw [map_mul, mem_fixedRing.mp hd g] at e
    exact mul_left_cancel₀ (mul_ne_zero hn hn) e
  refine ⟨fun i => ⟨y i, hf i⟩, ?_⟩
  change ∑ i, y i * c.b i = γ * v
  apply mul_left_cancel₀ hn
  rw [mul_left_comm D γ, show D * v = ∑ i, c.b i * C i from (cramer_sum c.b v).symm,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← show γ * C i = D * y i from hy i, mul_assoc, mul_comm (C i)]

/-- A comparison tuple with entries in the base of `b` maps into the column span of `b`. -/
theorem compare_base (c b : Frame G) {u : G → S} (hu : ∀ j, u j ∈ b.base) :
    c.compareMap u ∈ b.rows := by
  rw [compare_apply]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun (fixedRing G)).mp (hu j)
  apply (Submodule.mem_span_range_iff_exists_fun S).mpr
  refine ⟨fun i => (t i).val, ?_⟩
  rw [← ht, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  funext g
  change (t i).val * substBy g (b.b i) = substBy g ((t i).val * b.b i)
  rw [map_mul, mem_fixedRing.mp (t i).property g]

private theorem lift_span (c : Frame G) {γ : S} (fix : γ ∈ fixedRing G) (clear : c.Clears γ)
    {s : Set (G → S)} (U : Submodule (fixedRing G) S)
    (hs : ∀ v ∈ s, ∃ u ∈ U, column G u = v) {v : G → S} (hv : v ∈ Submodule.span S s) :
    ∃ u : G → S, (∀ j, u j ∈ U) ∧ c.compareMap u = γ • v := by
  suffices ∀ a : S, ∃ u : G → S, (∀ j, u j ∈ U) ∧ c.compareMap u = γ • (a • v) by
    simpa only [one_smul] using this 1
  induction hv using Submodule.span_induction with
  | mem v hv =>
    intro a
    obtain ⟨x, hx, rfl⟩ := hs v hv
    obtain ⟨y, hy⟩ := c.express fix clear a
    refine ⟨fun i => y i • x, fun i => U.smul_mem _ hx, ?_⟩
    rw [compare_apply, ← mul_smul, ← hy, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext g
    change c.b i * substBy g ((y i).val * x) = ((y i).val * c.b i) * substBy g x
    rw [map_mul, mem_fixedRing.mp (y i).property g, mul_left_comm, mul_assoc]
  | zero => exact fun _ => ⟨0, fun _ => U.zero_mem, by simp⟩
  | add x y _ _ h₁ h₂ =>
    intro a
    obtain ⟨u, hu, e⟩ := h₁ a
    obtain ⟨w, hw, e'⟩ := h₂ a
    exact ⟨u + w, fun i => U.add_mem (hu i) (hw i), by rw [map_add, e, e', smul_add, smul_add]⟩
  | smul b v _ ih => intro a; rw [← mul_smul a b v]; exact ih (a * b)

/-- For a frame `c` of a matrix subgroup `G` over the prime field, suppose `γ` is invariant
and clears the Cramer denominators of `c`. For each `v ∈ columnSpan G` there exists a
polynomial tuple `u` with `c.compareMap u = γ • v`. -/
theorem lift_all (c : Frame G) {γ : S} (fix : γ ∈ fixedRing G) (clear : c.Clears γ)
    {v : G → S} (hv : v ∈ columnSpan G) : ∃ u, c.compareMap u = γ • v := by
  obtain ⟨u, _, hu⟩ := c.lift_span fix clear ⊤ (by
    rintro _ ⟨a, _, _, rfl⟩; exact ⟨a, Submodule.mem_top, rfl⟩) hv
  exact ⟨u, hu⟩

/-- Let `c` and `b` be frames of the same matrix subgroup over the prime field. If `γ` is
invariant and clears the Cramer denominators of `c`, then for each `v ∈ b.rows` there exists
a tuple `u` with entries in the fixed-algebra span of the inputs of `b` and
`c.compareMap u = γ • v`. -/
theorem lift_rows (c b : Frame G) {γ : S} (fix : γ ∈ fixedRing G) (clear : c.Clears γ)
    {v : G → S} (hv : v ∈ b.rows) :
    ∃ u : G → S, (∀ j, u j ∈ b.base) ∧ c.compareMap u = γ • v := by
  exact c.lift_span fix clear b.base (by
    rintro _ ⟨i, rfl⟩; exact ⟨b.b i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩) hv

end Frame

end MathlibExt.OrbitSeries
