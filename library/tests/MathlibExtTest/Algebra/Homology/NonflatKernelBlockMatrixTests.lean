/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassWeightedKernel
public import MathlibExtTest.Algebra.Homology.NonflatSourceRetractCoefficientTests
public import MathlibExtTest.Algebra.Homology.SourceRetractMatrixClassesTests
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic

/-!
# The kernel block lost under actual mod-four scalar change

On the original two-coordinate source retract, use the source map
\((x,y)\mapsto(x,4y)\). Its smaller map is identity, so its actual
quotient-Hom comparison is identity. Its kernel block is multiplication by four.

For \(M_2(\mathbb Z)\), that block is injective. For \(M_2(\mathbb Z/4)\),
it is zero and kills a nonzero matrix kernel element, while the quotient
comparison remains identity. The original native class kernels in positive
and negative degrees retain their smaller-plus-kernel coordinates.

A nonzero matrix-valued tensor witness gives the actual scalar-change failure:
the original injective integer-matrix multiplication by four loses injectivity
after native tensoring with \(\mathbb Z/4\). No expected kernel defect is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel CochainComplex.HomComplex
open NonflatSourceRetractCoefficients
open scoped TensorProduct

namespace NonflatKernelBlockMatrix

universe u

/-- **The original larger source map fixes the first coordinate and weights the second.**
For any ring \(T\), use the actual integer-linear map \((x,y)\mapsto(x,4y)\).

Source: derived here.
-/
def weightedPairMap (T : Type u) [Ring T] : End (ModuleCat.of ℤ (T × T)) :=
  End.of (ModuleCat.ofHom
    ((LinearMap.fst ℤ T T).prod
      (((4 : ℤ) • (LinearMap.id : T →ₗ[ℤ] T)).comp (LinearMap.snd ℤ T T))))

/-- **The original weighted source map has its actual projector formula.**
For the first-coordinate retract, \(w=p+4(1-p)\) holds on the original module.

Source: derived here.
-/
theorem weightedPairMap_formula (T : Type u) [Ring T] :
    (weightedPairMap T).asHom = (retractEndProjector (pairRetract T)).asHom +
      (4 : ℤ) • (𝟙 _ - (retractEndProjector (pairRetract T)).asHom) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.1, (4 : ℤ) • x.2) =
    (x.1 + (4 : ℤ) • (x.1 - x.1), 0 + (4 : ℤ) • (x.2 - 0))
  rw [sub_self, smul_zero, add_zero, sub_zero, zero_add]

/-- **The weighted source map has the actual identity smaller arrow retract.**
The original first-coordinate maps give a native retract of the identity
smaller map and the actual larger map \((x,y)\mapsto(x,4y)\).

Source: derived here.
-/
def weightedPairArrow (T : Type u) [Ring T] :
    RetractArrow (𝟙 (ModuleCat.of ℤ T)) (weightedPairMap T).asHom where
  i := Arrow.homMk (pairRetract T).i (pairRetract T).i (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x, (4 : ℤ) • (0 : T)) = (x, 0)
    rw [smul_zero])
  r := Arrow.homMk (pairRetract T).r (pairRetract T).r (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)
  retract := by
    apply Arrow.hom_ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x <;> rfl

/-- **Original diagonal coefficients intertwine the actual weighted source map.**
Every right-multiplication diagonal commutes with integer weighting by four,
because its native integer-linear map preserves the original scalar action.

Source: derived here.
-/
theorem weightedPair_coefficient_square (T : Type u) [Ring T] (a : Tᵐᵒᵖ × Tᵐᵒᵖ) :
    (diagonalRing T a).val.asHom ≫ (weightedPairMap T).asHom =
      (weightedPairMap T).asHom ≫ (diagonalRing T a).val.asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · change (4 : ℤ) • rightZ a.2.unop x.2 = rightZ a.2.unop ((4 : ℤ) • x.2)
    exact ((rightZ a.2.unop).map_smul (4 : ℤ) x.2).symm

section WeightedModels

variable (T : Type u) [Ring T]

local instance largeCoefficients :
    Module (Tᵐᵒᵖ × Tᵐᵒᵖ)ᵐᵒᵖ
      (ModuleCat.of ℤ (T × T) ⟶ ModuleCat.of ℤ T) :=
  largerSourceCoefficients (pairRetract T) (ModuleCat.of ℤ T) (diagonalRing T)

local instance smallCoefficients :
    Module (Tᵐᵒᵖ × Tᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ T ⟶ ModuleCat.of ℤ T) :=
  smallerSourceCoefficients (pairRetract T) (ModuleCat.of ℤ T) (diagonalRing T)

/-- **The actual weighted kernel comparison is multiplication by four.**
Its original kernel component retains the scalar reader from the actual projector formula.

Source: derived here.
-/
theorem weightedPair_kernel_reader :
    ∀ x : (restrictSourceCoefficients (pairRetract T) (ModuleCat.of ℤ T) (diagonalRing T)).ker,
      (sourceKernelComparison (ModuleCat.of ℤ T) (weightedPairArrow T)
        (diagonalRing T) (diagonalRing T) (RingHom.id _)
        (weightedPair_coefficient_square T) x).val =
          (4 : ℤ) • x.val := by
  exact weightedSourceKernelComparison_val (Z := ModuleCat.of ℤ T) (h := weightedPairArrow T)
    (ρ' := diagonalRing T) (σ := diagonalRing T) (χ := RingHom.id _)
    (hv := weightedPair_coefficient_square T) (n := 4) (hw := weightedPairMap_formula T)

/-- **The actual original weighted quotient comparison is identity.**
The smaller source arrow is the original identity, so the native quotient
charts identify the comparison with identity, irrespective of its kernel block.

Source: derived here.
-/
theorem weightedPair_quotient_identity :
    sourceQuotientComparison (weightedPairArrow T) (diagonalRing T) (diagonalRing T)
      (RingHom.id _) (weightedPair_coefficient_square T) (ModuleCat.of ℤ T) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (sourceCoefficientsQuotientEquiv (pairRetract T) (ModuleCat.of ℤ T)
    (diagonalRing T)).injective
  rw [sourceQuotientComparison_chart]
  exact Category.id_comp _

end WeightedModels

/-- **The actual matrix integer map is multiplication by four.**
Use the native integer-linear scalar multiple of identity on \(M_2(\mathbb Z)\).

Source: derived here.
-/
def matrixFour : R →ₗ[ℤ] R := (4 : ℤ) • LinearMap.id

/-- **The original matrix multiplication-by-four map is injective.**
Each original integer entry satisfies \(4a_{ij}=4b_{ij}\Rightarrow a_{ij}=b_{ij}\).

Source: derived here.
-/
theorem matrixFour_injective : Function.Injective matrixFour := by
  intro a b h
  apply Matrix.ext
  intro i j
  have hv := congrArg (fun x : R => x i j) h
  change (4 : ℤ) * a i j = 4 * b i j at hv
  omega

local instance integerLargeCoefficients :
    Module (Rᵐᵒᵖ × Rᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ R) :=
  largerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)

local instance integerSmallCoefficients :
    Module (Rᵐᵒᵖ × Rᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ R ⟶ ModuleCat.of ℤ R) :=
  smallerSourceCoefficients (pairRetract R) (ModuleCat.of ℤ R) (diagonalRing R)

/-- **The actual original integer-matrix kernel comparison is injective.**
Its scalar-four reader is torsion-free: evaluation of each original hom
at any input is an integer matrix, and the native integer map is injective.

Source: derived here.
-/
theorem integer_kernel_comparison_injective :
    Function.Injective (sourceKernelComparison (ModuleCat.of ℤ R) (weightedPairArrow R)
      (diagonalRing R) (diagonalRing R) (RingHom.id _) (weightedPair_coefficient_square R)) := by
  apply (weightedSourceKernelComparison_injective_iff (Z := ModuleCat.of ℤ R)
    (h := weightedPairArrow R) (ρ' := diagonalRing R) (σ := diagonalRing R)
    (χ := RingHom.id _) (hv := weightedPair_coefficient_square R) (n := 4)
    (hw := weightedPairMap_formula R)).2
  intro x hx
  apply Subtype.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let ev : (ModuleCat.of ℤ (R × R) ⟶ ModuleCat.of ℤ R) →+ R :=
    { toFun := fun f => f.hom y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev hx
  rw [map_zsmul, map_zero] at he
  apply matrixFour_injective
  change matrixFour (x.val.hom y) = matrixFour 0
  exact he.trans (map_zero matrixFour).symm

/-- **The original whole integer-matrix comparison is injective before scalar change.**
Its smaller component is identity and its actual kernel component is injective,
so the native two-block criterion gives whole equality reflection.

Source: derived here.
-/
theorem integer_whole_comparison_injective :
    Function.Injective (largerSourceComparison (weightedPairArrow R)
      (diagonalRing R) (diagonalRing R) (RingHom.id _) (weightedPair_coefficient_square R)
      (ModuleCat.of ℤ R)) :=
  (largerSourceComparison_injective_iff_blocks (weightedPairArrow R)
    (diagonalRing R) (diagonalRing R) (RingHom.id _) (weightedPair_coefficient_square R)
    (ModuleCat.of ℤ R)).2
      ⟨smallerSourceComparison_injective (weightedPairArrow R)
        (diagonalRing R) (diagonalRing R) (RingHom.id _) (weightedPair_coefficient_square R)
        (ModuleCat.of ℤ R), integer_kernel_comparison_injective⟩

local instance reducedLargeCoefficients :
    Module (Sᵐᵒᵖ × Sᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ (S × S) ⟶ ModuleCat.of ℤ S) :=
  largerSourceCoefficients (pairRetract S) (ModuleCat.of ℤ S) (diagonalRing S)

local instance reducedSmallCoefficients :
    Module (Sᵐᵒᵖ × Sᵐᵒᵖ)ᵐᵒᵖ (ModuleCat.of ℤ S ⟶ ModuleCat.of ℤ S) :=
  smallerSourceCoefficients (pairRetract S) (ModuleCat.of ℤ S) (diagonalRing S)

private theorem reduced_four_zero (x : S) : (4 : ℤ) • x = 0 := by
  apply Matrix.ext
  intro i j
  change (4 : ℤ) • x i j = 0
  rw [zsmul_eq_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul]

private theorem reduced_four_hom_zero (f : ModuleCat.of ℤ (S × S) ⟶ ModuleCat.of ℤ S) :
    (4 : ℤ) • f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let ev : (ModuleCat.of ℤ (S × S) ⟶ ModuleCat.of ℤ S) →+ S :=
    { toFun := fun g => g.hom y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev ((4 : ℤ) • f) = 0
  rw [map_zsmul]
  exact reduced_four_zero (ev f)

/-- **The actual reduced matrix kernel comparison is zero.**
Every original reduced target value is killed by four, so the scalar reader
makes the entire native kernel block zero after mod-four scalar change.

Source: derived here.
-/
theorem reduced_kernel_comparison_zero :
    sourceKernelComparison (ModuleCat.of ℤ S) (weightedPairArrow S)
      (diagonalRing S) (diagonalRing S) (RingHom.id _) (weightedPair_coefficient_square S) = 0 :=
  weightedSourceKernelComparison_eq_zero (Z := ModuleCat.of ℤ S)
    (h := weightedPairArrow S) (ρ' := diagonalRing S) (σ := diagonalRing S)
    (χ := RingHom.id _) (hv := weightedPair_coefficient_square S) (n := 4)
    (hw := weightedPairMap_formula S) reduced_four_hom_zero

/-- **The actual reduced kernel has an original nonzero off-diagonal row.**
Use \((x,y)\mapsto yE_{12}\), whose original first-coordinate restriction is zero.

Source: derived here.
-/
def reducedKernelWitness :
    (restrictSourceCoefficients (pairRetract S) (ModuleCat.of ℤ S) (diagonalRing S)).ker :=
  ⟨ModuleCat.ofHom ((rightZ (!![0, 1; 0, 0] : S)).comp (LinearMap.snd ℤ S S)), by
    change (pairRetract S).i ≫
      ModuleCat.ofHom ((rightZ (!![0, 1; 0, 0] : S)).comp (LinearMap.snd ℤ S S)) = 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (0 : S) * !![0, 1; 0, 0] = 0
    exact zero_mul _⟩

/-- **The original reduced kernel witness is nonzero.**
Its value on \((0,I)\) is \(E_{12}\ne0\) in the actual mod-four matrix ring.

Source: derived here.
-/
theorem reducedKernelWitness_ne_zero : reducedKernelWitness ≠ 0 := by
  intro h
  have hv := congrArg
    (fun x => x.val.hom ((0 : S), (1 : S))) h
  change (1 : S) * !![0, 1; 0, 0] = 0 at hv
  exact (by decide : (!![0, 1; 0, 0] : S) ≠ 0) (by simpa only [one_mul] using hv)

/-- **The whole original reduced comparison loses injectivity in its actual kernel block.**
Its quotient comparison is still identity, but the zero kernel block kills
the original nonzero off-diagonal row.

Source: derived here.
-/
theorem reduced_whole_comparison_not_injective :
    ¬ Function.Injective (largerSourceComparison (weightedPairArrow S)
      (diagonalRing S) (diagonalRing S) (RingHom.id _) (weightedPair_coefficient_square S)
      (ModuleCat.of ℤ S)) := by
  intro h
  have hk := ((largerSourceComparison_injective_iff_blocks (weightedPairArrow S)
    (diagonalRing S) (diagonalRing S) (RingHom.id _) (weightedPair_coefficient_square S)
    (ModuleCat.of ℤ S)).1 h).2
  apply reducedKernelWitness_ne_zero
  apply hk
  rw [reduced_kernel_comparison_zero]

/-- **The actual matrix scalar reduction intertwines the original weighted source maps.**
The before and after maps retain the same integer weight; reduction respects
that native scalar action by its original integer-linear map.

Source: derived here.
-/
theorem reduction_weighted_source_square :
    (weightedPairMap R).asHom ≫ largerReduction =
      largerReduction ≫ (weightedPairMap S).asHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · change reduction ((4 : ℤ) • x.2) = (4 : ℤ) • reduction x.2
    exact reduction.toAddMonoidHom.toIntLinearMap.map_smul (4 : ℤ) x.2

/-- **The actual matrix unit inclusion is a native integer-linear map.**
Use \(z\mapsto zE_{11}\) through native Matrix.singleLinearMap.

Source: derived here.
-/
def matrixUnitInclusion : ℤ →ₗ[ℤ] R :=
  Matrix.singleLinearMap ℤ (0 : Fin 2) (0 : Fin 2)

/-- **The actual matrix unit projection reads the original first diagonal entry.**
Use the native integer-linear entry reader \(A\mapsto A_{00}\).

Source: derived here.
-/
def matrixUnitProjection : R →ₗ[ℤ] ℤ where
  toFun x := x 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The matrix-valued scalar-change tensor has an actual nonzero unit witness.**
Apply the native tensor map of the original matrix unit inclusion to the
published \(1\otimes1\) tensor witness.

Source: derived here.
-/
def matrixTensorWitness : ZMod 4 ⊗[ℤ] R :=
  TensorProduct.map (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4) matrixUnitInclusion tensorWitness

/-- **The original matrix tensor witness is nonzero.**
The native tensor map of the actual entry projection returns the published
nonzero \(1\otimes1\) witness, by the original matrix unit identity.

Source: derived here.
-/
theorem matrixTensorWitness_ne_zero : matrixTensorWitness ≠ 0 := by
  have hp : TensorProduct.map (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4)
      matrixUnitProjection matrixTensorWitness = tensorWitness := by
    change (1 : ZMod 4) ⊗ₜ[ℤ] (matrixUnitProjection (matrixUnitInclusion (1 : ℤ))) =
      (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ)
    have hu : matrixUnitProjection (matrixUnitInclusion (1 : ℤ)) = 1 := by
      change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) 0 0 = 1
      exact Matrix.single_apply_same _ _ _
    rw [hu]
  intro h
  have hz := congrArg
    (TensorProduct.map (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4) matrixUnitProjection) h
  rw [hp, map_zero] at hz
  exact tensorWitness_ne_zero hz

/-- **The actual matrix scalar-change tensor map is the tensor of multiplication by four.**
Tensor the original matrix integer map with the identity of \(\mathbb Z/4\).

Source: derived here.
-/
def matrixTensorFour : ZMod 4 ⊗[ℤ] R →ₗ[ℤ] ZMod 4 ⊗[ℤ] R :=
  TensorProduct.map (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4) matrixFour

/-- **The actual matrix tensor map kills the nonzero original matrix witness.**
The native balanced tensor identity moves the integer four to the
\(\mathbb Z/4\) factor, where \(4\cdot1=0\).

Source: derived here.
-/
theorem matrixTensorFour_witness_zero : matrixTensorFour matrixTensorWitness = 0 := by
  change (1 : ZMod 4) ⊗ₜ[ℤ]
    ((4 : ℤ) • matrixUnitInclusion (1 : ℤ)) = 0
  rw [← TensorProduct.smul_tmul, show (4 : ℤ) • (1 : ZMod 4) = 0 by decide,
    TensorProduct.zero_tmul]

/-- **The original matrix injection becomes noninjective under native scalar-change tensor.**
The original matrix integer map is injective, while its actual tensor map
kills a nonzero matrix-valued witness. This is a genuine nonflat coefficient defect.

Source: derived here.
-/
theorem matrixTensorFour_not_injective : ¬ Function.Injective matrixTensorFour := by
  intro h
  apply matrixTensorWitness_ne_zero
  apply h
  exact matrixTensorFour_witness_zero.trans (map_zero matrixTensorFour).symm


namespace ClassControls

open SourceRetractMatrixClasses

variable (T : Type u) [Ring T] (n : ℤ)

local instance smallerCoefficients :
    Module (Subring.centralizer ({retractEndProjector (homotopyRetract T)} :
      Set (End ((HomotopyCategory.quotient (C T) (.up ℤ)).obj (P T)))))ᵐᵒᵖ
      (CohomologyClass (K T) (K T) n) :=
  smallerClassCoefficients (K T) (P T) (K T) n (homotopyRetract T) (RingHom.id _)

local instance largerCoefficients :
    Module (Subring.centralizer ({retractEndProjector (homotopyRetract T)} :
      Set (End ((HomotopyCategory.quotient (C T) (.up ℤ)).obj (P T)))))ᵐᵒᵖ
      (CohomologyClass (P T) (K T) n) :=
  largerClassCoefficients (K T) (P T) (K T) n (homotopyRetract T) (RingHom.id _)

/-- **The original second-coordinate class is an actual reindexed source kernel class.**
For any ring \(T\) and integer degree \(n\), use the original row class
\((0,b)\) and its proved zero first-coordinate restriction.

Source: derived here.
-/
def rowKernel (b : T) :
    (restrictClassCoefficients (K T) (P T) (K T) n
      (homotopyRetract T) (RingHom.id _)).ker := by
  refine ⟨rowClass (0 : T) b n, ?_⟩
  change sourceRetractClassRestrict (K T) (P T) (K T) n
    (homotopyRetract T) (rowClass (0 : T) b n) = 0
  rw [restrict_rowClass, (smallerClass_eq_zero_iff (0 : T) n).2 rfl]

/-- **A nonzero second-coordinate coefficient gives a nonzero original kernel class.**
For \(b\ne0\), the original zero-differential class chart detects \((0,b)\)
in every integer degree, including positive and negative degrees.

Source: derived here.
-/
theorem rowKernel_ne_zero (b : T) (hb : b ≠ 0) : rowKernel T n b ≠ 0 := by
  intro h
  have hz := congrArg Subtype.val h
  exact hb ((rowClass_eq_zero_iff (0 : T) b n).1 hz).2

/-- **The genuine class splitting retains the original kernel class exactly.**
The canonical smaller-plus-kernel linear equivalence sends the original
row class \((0,b)\) to \((0,\operatorname{rowKernel}(b))\).

Source: derived here.
-/
theorem rowClass_split_coordinates (b : T) :
    sourceClassSplitEquiv (K T) (P T) (K T) n (homotopyRetract T) (RingHom.id _)
      (rowClass (0 : T) b n) = (0, rowKernel T n b) := by
  rw [sourceClassSplitEquiv_apply]
  apply Prod.ext
  · exact LinearMap.mem_ker.mp (rowKernel T n b).property
  · exact classKernelPart_kernel (K T) (P T) (K T) n
      (homotopyRetract T) (RingHom.id _) (rowKernel T n b)

/-- **The actual homotopy projector kills the original class kernel.**
The native chart of \((0,b)\) precomposed by the original source projector
is zero. This is the zero-weight case of the general weighted kernel law,
with the same original complex, retract and arbitrary integer degree.

Source: derived here.
-/
theorem rowClass_projector_zero (b : T) :
    (CohomologyClass.homAddEquiv (P T) (K T) n).symm
      ((retractEndProjector (homotopyRetract T)).asHom ≫
        CohomologyClass.homAddEquiv (P T) (K T) n (rowClass (0 : T) b n)) = 0 := by
  have h := weightedSourceClassKernel_original (K T) (P T) (K T) n
    (homotopyRetract T) (RingHom.id _) (0 : ℤ)
    (retractEndProjector (homotopyRetract T)).asHom
    (by simp only [zero_smul, add_zero]) (rowKernel T n b)
  simpa only [zero_smul] using h

/-- **The noncommutative matrix kernel remains nonzero after exact class splitting.**
For \(T=M_2(\mathbb Z/4)\), the original \(E_{12}\) kernel class is nonzero,
its actual smaller class is zero and the native source projector kills it.
The statement holds in every integer degree; in particular it includes
\(n=1\) and \(n=-2\) with the original complex and class charts.

Source: derived here.
-/
theorem matrix_split_kernel_and_projector (m : ℤ) :
    rowKernel SourceRetractMatrixClasses.S m E12 ≠ 0 ∧
      (sourceClassSplitEquiv (K SourceRetractMatrixClasses.S)
        (P SourceRetractMatrixClasses.S) (K SourceRetractMatrixClasses.S) m
        (homotopyRetract SourceRetractMatrixClasses.S) (RingHom.id _)
          (rowClass (0 : SourceRetractMatrixClasses.S) E12 m)).1 = 0 ∧
      (CohomologyClass.homAddEquiv (P SourceRetractMatrixClasses.S)
        (K SourceRetractMatrixClasses.S) m).symm
          ((retractEndProjector (homotopyRetract SourceRetractMatrixClasses.S)).asHom ≫
            CohomologyClass.homAddEquiv (P SourceRetractMatrixClasses.S)
              (K SourceRetractMatrixClasses.S) m
                (rowClass (0 : SourceRetractMatrixClasses.S) E12 m)) = 0 := by
  refine ⟨rowKernel_ne_zero SourceRetractMatrixClasses.S m E12 (by decide), ?_,
    rowClass_projector_zero SourceRetractMatrixClasses.S m E12⟩
  rw [rowClass_split_coordinates]

end ClassControls

end NonflatKernelBlockMatrix
