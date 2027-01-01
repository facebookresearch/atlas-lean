/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsBasisCoordinates

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Frames

/-!
# Frames of the signed determinant words

Over a commutative ring with projective determinant sources, fix a term assembly, normalized
exact determinant comparisons, and free bases of every subset term. The assembled and signed
pairing lines have frames; the chart comparison takes the assembled generator for these bases to
the corresponding pairing generator.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry
open ProjectiveDeterminantModules BoundedProjectiveDeterminants CanonicalKoszulDeterminants
open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R : Type} [CommRing R]

/-- The exterior-annihilator determinant module as an object of the module category. -/
abbrev detLine (M : ModuleCat.{0} R) := ModuleCat.of R (determinantModule R M)
/-- The module-category object of scalar-valued linear functionals on a module. -/
abbrev dualLine (M : ModuleCat.{0} R) := ModuleCat.of R (Module.Dual R M)

/-- The frame of the determinant line consisting of a top exterior wedge and its coordinate. -/
def wedgeFrame [P : ProjectiveSources R] {M : ModuleCat.{0} R} [Module.Finite R M]
    [Module.Projective R M]
    {r : ℕ} (b : Module.Basis (Fin r) R M) (hm : ExteriorAlgebra.ιMulti R r b ∈
      determinantSubmodule R M) :
    Frame (detLine M) := by
  have h := P.invertible M inferInstance inferInstance
  exact Frame.ofLine (basisWedge R b hm) (basisCoordinate R b) (basisCoordinate_basisWedge b hm)

/-- Transport a frame across equality of module-category objects. -/
def transportFrame {L P : ModuleCat.{0} R} (h : L = P) (a : Frame P) : Frame L := h.symm ▸ a

/-- The generator of a transported frame is the cast of the original generator. -/
theorem transport_vec {L P : ModuleCat.{0} R} (h : L = P) (a : Frame P) :
    (transportFrame h a).vec = cast (congrArg (fun X : ModuleCat.{0} R ↦ ↥X) h.symm) a.vec := by
  subst h
  rfl

/-- The coordinate of a transported frame is the cast of the original coordinate. -/
theorem transport_coord {L P : ModuleCat.{0} R} (h : L = P) (a : Frame P) :
    (transportFrame h a).coord = cast (congrArg (fun X : ModuleCat.{0} R ↦ Module.Dual R X)
      h.symm) a.coord := by
  subst h
  rfl

/-- Transport across an equality of objects does not change the ratio of two frames. -/
theorem transport_ratio {L P : ModuleCat.{0} R} (h : L = P) (a b : Frame P) :
    Frame.ratio (transportFrame h a) (transportFrame h b) = Frame.ratio a b := by subst h; rfl

/-- Use a frame in positive parity and its dual in negative parity, transporting to the specified
object. -/
def signedFrame {L P : ModuleCat.{0} R} {p : Prop} (hp : p → L = P) (hn : ¬p → L = dualLine P)
    (a : Frame P) : Frame L := by
  classical
  exact if h : p then transportFrame (hp h) a else transportFrame (hn h) a.dual

/-- Changing a frame contributes its ratio in positive parity and the inverse ratio in negative
parity. -/
theorem signed_ratio {L P : ModuleCat.{0} R} {p : Prop} [Decidable p]
    (hp : p → L = P) (hn : ¬p → L = dualLine P) (a b : Frame P) :
    Frame.ratio (signedFrame hp hn a) (signedFrame hp hn b) =
      if p then Frame.ratio a b else (Frame.ratio a b)⁻¹ := by
  by_cases h : p <;> simp [signedFrame, h, transport_ratio]

variable [ProjectiveSources R] (C : BoundedProjectiveDeterminants.Complex R) (B : FreeBases R C)

/-- The signed determinant frame of a single based cochain term. -/
def degreeFrame (i : ℤ) : Frame (term R C i) := signedFrame
  (fun h : Even i ↦ by simp [term, h]) (fun h ↦ by simp [term, h, dualLine, detLine])
  (wedgeFrame (B.basis i) (B.wedge_mem i))

/-- The signed degree frame has the prescribed exterior or dual term vector as its generator. -/
@[simp] theorem degree_vec (i : ℤ) : (degreeFrame C B i).vec = termVector R C B i := by
  classical
  by_cases h : Even i <;> simp only [degreeFrame, signedFrame, h, dite_true, dite_false,
    transport_vec, termVector] <;> rfl

/-- The signed degree frame has the prescribed term coordinate as its functional. -/
@[simp] theorem degree_coord (i : ℤ) : (degreeFrame C B i).coord = termCoordinate R C B i := by
  classical
  by_cases h : Even i <;> simp only [degreeFrame, signedFrame, h, dite_true, dite_false,
    transport_coord, termCoordinate] <;> rfl

/-- Tensor the based degree frames in the supplied order, starting from the scalar unit at the
empty list. -/
def tensorFrame : (is : List ℤ) → Frame (tensorTerms R C is)
  | [] => Frame.unit R
  | i :: is => (degreeFrame C B i).tensor (tensorFrame is)

/-- The generator of a tensor of degree frames is the ordered pure tensor of the term vectors. -/
@[simp] theorem tensor_vec (is : List ℤ) : (tensorFrame C B is).vec = tensorVector R C B is := by
  induction is with
  | nil => rfl
  | cons i is ih => change _ ⊗ₜ[R] _ = _ ⊗ₜ[R] _; rw [degree_vec, ih]

/-- The coordinate of a tensor of degree frames is the iterated tensor coordinate. -/
@[simp] theorem tensor_coord (is : List ℤ) : (tensorFrame C B is).coord = tensorCoordinate R
    C B is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change TensorProduct.lift ((degreeFrame C B i).coord.smulRight (tensorFrame C B is).coord) = _
    rw [degree_coord, ih]
    rfl

/-- The unsigned determinant frame of a based cochain term before applying cochain parity. -/
def atDegree (i : ℤ) := wedgeFrame (B.basis i) (B.wedge_mem i)

variable {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
  (U : FreeSubsetBases R Q)

/-- The frame of the tensor product of unsigned determinants of a list of shifted subset terms. -/
def sumFrame (i : ℤ) : (ss : List (Finset (Fin m))) → Frame (sumDeterminants R Q i ss)
  | [] => Frame.unit R
  | t :: ss => (atDegree (Q t) (U t) (i - subsetDegree t)).tensor (sumFrame i ss)

/-- The sum frame's generator is the tensor of the original subset wedges in list order. -/
@[simp] theorem sum_vec (i : ℤ) (ss : List (Finset (Fin m))) :
    (sumFrame Q U i ss).vec = sumVector R Q U i ss := by
  induction ss with
  | nil => rfl
  | cons t ss ih => change _ ⊗ₜ[R] _ = _ ⊗ₜ[R] _; rw [ih]; rfl

/-- The sum frame's coordinate is the prescribed tensor of the subset coordinates. -/
@[simp] theorem sum_coord (i : ℤ) (ss : List (Finset (Fin m))) :
    (sumFrame Q U i ss).coord = sumCoordinate R Q U i ss := by
  induction ss with
  | nil => rfl
  | cons t ss ih =>
    change TensorProduct.lift (basisCoordinate R _ |>.smulRight (sumFrame Q U i ss).coord) = _
    rw [ih]
    rfl

variable (E : SumExactSources R Q) (T : TermAssembly R C Q)

/-- Transport the ordered sum frame back through the term determinant comparison and apply the
degree sign. -/
def assembledDegreeFrame (i : ℤ) : Frame (term R C i) := signedFrame
  (fun h : Even i ↦ by simp [term, h]) (fun h ↦ by simp [term, h, dualLine])
  ((sumFrame Q U i (subsets m)).map (termAssemblyDeterminant R C Q E T i).symm)

/-- The generator of the assembled degree frame is the normalized assembled term vector. -/
@[simp] theorem assembledDegree_vec (i : ℤ) : (assembledDegreeFrame C Q U E T i).vec =
    assembledTermVector R C Q E T U i := by
  classical
  by_cases h : Even i
  · simp only [assembledDegreeFrame, signedFrame, h, dite_true, transport_vec,
      Frame.map, sum_vec, Iso.symm_hom, assembledTermVector]
    rfl
  · simp only [assembledDegreeFrame, signedFrame, h, dite_false, transport_vec,
      Frame.dual, Frame.map, sum_coord, Iso.symm_inv, assembledTermVector]
    rfl

/-- The tensor product of assembled degree frames over an ordered degree list. -/
def assembledFrame : (is : List ℤ) → Frame (tensorTerms R C is)
  | [] => Frame.unit R
  | i :: is => (assembledDegreeFrame C Q U E T i).tensor (assembledFrame is)

/-- The generator of the assembled frame is the recursively defined assembled tensor. -/
@[simp] theorem assembled_vec (is : List ℤ) : (assembledFrame C Q U E T is).vec =
    assembledTensorVector R C Q E T U is := by
  induction is with
  | nil => rfl
  | cons i is ih => change _ ⊗ₜ[R] _ = _ ⊗ₜ[R] _; rw [assembledDegree_vec, ih]

/-- The signed frame of one subset determinant, using the parity of the complementary subset. -/
def subsetFrame (t : Finset (Fin m)) : Frame (signedFactor R Q t) := signedFrame
  (fun h : RelativeDeterminantPairings.IsPositive t ↦ by simp [signedFactor, h, determinantObject])
  (fun h ↦ by simp only [signedFactor, ite_eq_right h]; rfl)
  (tensorFrame (Q t) (U t) (degrees R (Q t)))

/-- The generator of the signed subset frame is the prescribed pairing factor vector. -/
@[simp] theorem subset_vec (t : Finset (Fin m)) : (subsetFrame Q U t).vec = factorVector R Q
    U t := by
  classical
  by_cases h : RelativeDeterminantPairings.IsPositive t
  · simp only [subsetFrame, signedFrame, h, dite_true, transport_vec, tensor_vec, factorVector,
    determinantVector]
    rfl
  · simp only [subsetFrame, signedFrame, h, dite_false, transport_vec, Frame.dual, tensor_coord,
    factorVector, determinantCoordinate]
    rfl

/-- The tensor of the signed subset frames in the original subset order. -/
def pairingFrame : (ss : List (Finset (Fin m))) → Frame (pairingFold R Q ss)
  | [] => Frame.unit R
  | t :: ss => (subsetFrame Q U t).tensor (pairingFrame ss)

/-- The generator of the pairing frame is the ordered pairing vector. -/
@[simp] theorem pairing_vec (ss : List (Finset (Fin m))) : (pairingFrame Q U ss).vec =
    pairingVector R Q U ss := by
  induction ss with
  | nil => rfl
  | cons t ss ih => change _ ⊗ₜ[R] _ = _ ⊗ₜ[R] _; rw [subset_vec, ih]

/-- The isomorphism sending the assembled generator of a free chart to its pairing generator. -/
def chartComparison : determinantObject R C ≅ pairingObject R Q :=
  ((assembledFrame C Q U E T (degrees R C)).iso (pairingFrame Q U (subsets m))).toModuleIso

/-- The chart comparison sends the generator used to construct it to the corresponding pairing
vector. -/
theorem chartComparison_own : (chartComparison C Q U E T).hom (assembledVector R C Q E T U) =
    pairingVector R Q U (subsets m) := by
  rw [assembledVector, ← assembled_vec, ← pairing_vec]
  change (assembledFrame C Q U E T (degrees R C)).coord (assembledFrame C Q U E T
    (degrees R C)).vec •
    (pairingFrame Q U (subsets m)).vec = (pairingFrame Q U (subsets m)).vec
  rw [Frame.one, one_smul]

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
