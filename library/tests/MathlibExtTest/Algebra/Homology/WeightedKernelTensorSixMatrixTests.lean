/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorNaturality
public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelIdempotentFunctor
public import MathlibExtTest.Algebra.Homology.WeightedMatrixKernelProjectorTests
public import MathlibExtTest.Algebra.Homology.TensorSixCoefficientExtObjectTests
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Actual weighted projector kernels under a nonexact tensor-six coefficient functor

Let $M=M_2(\mathbb Z)$ as an integer module and let $F(M)=(\mathbb Z/6)\otimes M$
with its original underlying abelian group. Right multiplication by $E_{11},E_{22}$ gives
complementary actual idempotents, so their kernels are preserved by $F$ using the existing
canonical split pairs. The weighted kernel decomposition is therefore transported even
though $F$ sends the original multiplication-by-six monomorphism to zero. Matrix units and
the tensor-six coefficient functor are reused from their existing source owners.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeightedKernelTensorSixMatrixTests

/-- **The original noncommutative matrix coefficient ring.** Use $R=M_2(\mathbb Z)$ with
its given ordered matrix multiplication.

Source: derived here.
-/
abbrev R := WeightedMatrixKernelProjectorTests.R
/-- **The original matrix units.** In $R=M_2(\mathbb Z)$, the matrix $E_{ij}$ has its
single entry one at $(i,j)$ and all other entries zero.

Source: derived here.
-/
abbrev E := WeightedMatrixKernelProjectorTests.E
/-- **The original source category.** Use small integer modules for the actual tensor-six
coefficient construction and its matrix-module input.

Source: derived here.
-/
abbrev C := MathlibExtTest.TensorSixCoefficientExtObject.C
/-- **The original coefficient target category.** Use small abelian groups for the underlying
group of the tensor-six image.

Source: derived here.
-/
abbrev D := MathlibExtTest.TensorSixCoefficientExtObject.D
/-- **The actual nonexact tensor-six coefficient functor.** For an integer module $N$, let
$F(N)$ be the underlying group of $(\mathbb Z/6)\otimes_{\mathbb Z}N$.

Source: derived here.
-/
abbrev F := MathlibExtTest.TensorSixCoefficientExtObject.F
/-- **The original integer matrix-module input.** Regard $M=M_2(\mathbb Z)$ as an integer
module, retaining its noncommutative matrix multiplication for the right operators.

Source: derived here.
-/
abbrev M : C := ModuleCat.of ℤ R

/-- **The original matrix coefficient acts by actual right multiplication.**
On $M=M_2(\mathbb Z)$ viewed as an integer module, right multiplication by $a$ is an
integer-linear endomorphism. Its order is retained without any linearity assumption on
the nonexact tensor-six coefficient functor over the noncommutative matrix ring.

Source: derived here.
-/
def rightEnd (a : R) : End M := End.of (ModuleCat.ofHom (LinearMap.mulRight ℤ a))

/-- **Right-multiplication endomorphisms retain the opposite ordered product.**
For $a,b\in M_2(\mathbb Z)$ on the integer module $M$, the endomorphism product is
$\rho_a\rho_b=\rho_{ba}$, since native endomorphism multiplication composes $b$ first.

Source: derived here.
-/
theorem rightEnd_mul (a b : R) : rightEnd a * rightEnd b = rightEnd (b * a) := by
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x * b) * a = x * (b * a)
  exact mul_assoc x b a

/-- **Actual right multiplication is additive in the matrix coefficient.**
On the original integer module $M=M_2(\mathbb Z)$, one has
$\rho_a+\rho_b=\rho_{a+b}$ by distributivity in the given matrix ring.

Source: derived here.
-/
theorem rightEnd_add (a b : R) : rightEnd a + rightEnd b = rightEnd (a + b) := by
  apply End.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x * a + x * b = x * (a + b)
  exact (mul_add x a b).symm

/-- **The original zero and identity matrix coefficients give zero and identity maps.**
On $M=M_2(\mathbb Z)$ as an integer module, right multiplication by zero is zero and
right multiplication by one is the actual identity endomorphism.

Source: derived here.
-/
theorem rightEnd_zero_one : rightEnd 0 = 0 ∧ rightEnd 1 = 1 := by
  constructor
  · apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * 0 = 0
    exact mul_zero x
  · apply End.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x * 1 = x
    exact mul_one x

/-- **The first original diagonal operator.** On the integer module $M=M_2(\mathbb Z)$,
$A$ is actual right multiplication by $E_{11}$.

Source: derived here.
-/
abbrev A : End M := rightEnd (E 0 0)
/-- **The second original diagonal operator.** On the integer module $M=M_2(\mathbb Z)$,
$B$ is actual right multiplication by $E_{22}$.

Source: derived here.
-/
abbrev B : End M := rightEnd (E 1 1)
/-- **The first original off-diagonal operator.** On $M=M_2(\mathbb Z)$ as an integer
module, $X_{12}$ is right multiplication by $E_{12}$.

Source: derived here.
-/
abbrev X12 : End M := rightEnd (E 0 1)
/-- **The reverse original off-diagonal operator.** On $M=M_2(\mathbb Z)$ as an integer
module, $X_{21}$ is right multiplication by $E_{21}$.

Source: derived here.
-/
abbrev X21 : End M := rightEnd (E 1 0)

/-- **The two original diagonal operators are actual complementary idempotents.**
For $A=\rho_{E_{11}}$ and $B=\rho_{E_{22}}$ on $M=M_2(\mathbb Z)$, both are
idempotent, both ordered cross products are zero, and $A+B=1$.

Source: derived here.
-/
theorem diagonal_relations :
    A * A = A ∧ B * B = B ∧ A * B = 0 ∧ B * A = 0 ∧ A + B = 1 := by
  have h00 := WeightedMatrixKernelProjectorTests.E_mul 0 0 0 0
  have h11 := WeightedMatrixKernelProjectorTests.E_mul 1 1 1 1
  have h10 := WeightedMatrixKernelProjectorTests.E_mul 1 1 0 0
  have h01 := WeightedMatrixKernelProjectorTests.E_mul 0 0 1 1
  simp only [if_pos rfl] at h00 h11
  norm_num at h10 h01
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [A, rightEnd_mul, h00]
  · simpa only [B, rightEnd_mul, h11]
  · simpa only [A, B, rightEnd_mul, h10] using rightEnd_zero_one.1
  · simpa only [A, B, rightEnd_mul, h01] using rightEnd_zero_one.1
  · simpa only [A, B, rightEnd_add, WeightedMatrixKernelProjectorTests.E_diagonal_total]
      using rightEnd_zero_one.2

/-- **The finite primary operators and cofactors are the original complementary matrices.**
For the two indices, take $(A_0,A_1)=(A,B)$, $(T_0,T_1)=(B,A)$, and both weights equal
one. Their common product is the actual zero endomorphism of the integer matrix module.

Source: derived here.
-/
def factors (i : Fin 2) : End M := if i = 0 then A else B

/-- **The actual complementary matrix cofactors.** For the ordered diagonal operators
$(A,B)$ on $M=M_2(\mathbb Z)$, use cofactors $(B,A)$, so both ordered factor products
are the original zero endomorphism.

Source: derived here.
-/
def tails (i : Fin 2) : End M := if i = 0 then B else A

/-- **The original identity weights.** For the two complementary matrix cofactors on
the integer module $M=M_2(\mathbb Z)$, each weight is its actual identity endomorphism.

Source: derived here.
-/
def weights (_ : Fin 2) : End M := 1

/-- **The original two factors give the structural weighted factorization of zero.**
On $M=M_2(\mathbb Z)$, the chosen cofactors satisfy $A_iT_i=T_iA_i=0$, the weights
commute with the factors, distinct cofactors are divisible by the opposite factors, and
$\sum_iW_iT_i=1$. These are concrete identities in the original endomorphism ring.

Source: derived here.
-/
theorem factor_data :
    (∀ i, factors i * tails i = 0) ∧ (∀ i, tails i * factors i = 0) ∧
    (∀ i, Commute (factors i) (weights i)) ∧
    (∀ i j, i ≠ j → ∃ d : End M, tails j = d * factors i) ∧
    (∑ i, weights i * tails i = 1) := by
  obtain ⟨hAA, hBB, hAB, hBA, hsum⟩ := diagonal_relations
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [factors, tails, hAB, hBA]
  · intro i
    fin_cases i <;> simp [factors, tails, hAB, hBA]
  · intro i
    change factors i * 1 = 1 * factors i
    simp
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · refine ⟨1, ?_⟩
      simp [factors, tails]
    · refine ⟨1, ?_⟩
      simp [factors, tails]
    · exact False.elim (hij rfl)
  · simpa only [Fin.sum_univ_two, weights, one_mul, tails, if_pos rfl,
    if_neg (by decide : (1 : Fin 2) ≠ 0)]
      using (add_comm B A).trans hsum

/-- **Each actual factor is idempotent before applying the nonexact coefficient functor.**
The factor endomorphisms $A,B$ on the original integer matrix module satisfy $A_i^2=A_i$;
therefore their actual kernel preservation follows from the existing canonical split pair.

Source: derived here.
-/
theorem factors_idempotent (i : Fin 2) : factors i * factors i = factors i := by
  fin_cases i
  · simpa only [factors, if_pos rfl] using diagonal_relations.1
  · simpa only [factors, if_neg (by decide : (1 : Fin 2) ≠ 0)]
      using diagonal_relations.2.1

local instance productKernelPreserved :
    PreservesLimit (parallelPair (0 : M ⟶ M) 0) F := by infer_instance

local instance factorKernelPreserved (i : Fin 2) :
    PreservesLimit (parallelPair (factors i).asHom 0) F :=
  WeightedKernel.preservesKernel_idempotent F (factors i).asHom
    (by simpa only [End.mul_asHom] using congrArg End.asHom (factors_idempotent i))

/-- **The original weighted matrix kernel decomposition survives tensor-six coefficients.**
For $F(M)=(\mathbb Z/6)\otimes M$ with its underlying abelian group, the actual
zero-product and diagonal-factor kernels are preserved. The native comparisons therefore
give $\ker F(0)\cong\ker F(A)\oplus\ker F(B)$ through the original weighted maps.

Source: derived here.
-/
def tensorKernelIso :
    kernel (F.map (0 : M ⟶ M)) ≅ ⨁ fun i => kernel (F.map (factors i).asHom) :=
  WeightedKernel.mapFamilyIso F (0 : End M) factors tails weights
    factor_data.1 factor_data.2.1 factor_data.2.2.1 factor_data.2.2.2.1
    factor_data.2.2.2.2

/-- **The original integer-six source endomorphism is a genuine monomorphism on matrices.**
Multiplication by six on the integer module $M=M_2(\mathbb Z)$ is injective entrywise;
this is the original input map before applying the nonexact tensor-six coefficient functor.

Source: derived here.
-/
theorem original_six_mono :
    Mono ((MathlibExtTest.TensorSixCoefficientExtObject.scalar 6).asHom.app M) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change (6 : ℤ) • x = (6 : ℤ) • y at h
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun z : R => z i j) h
  change (6 : ℤ) • (x i j) = (6 : ℤ) • (y i j) at hij
  simp only [zsmul_eq_mul] at hij
  omega

/-- **The same original integer-six matrix endomorphism is killed by tensor coefficients.**
For the fixed $F(M)=(\mathbb Z/6)\otimes M$, mapping the actual multiplication-by-six
arrow on $M_2(\mathbb Z)$ gives zero, using the existing tensor-six scalar identity.

Source: derived here.
-/
theorem mapped_six_zero :
    F.map ((MathlibExtTest.TensorSixCoefficientExtObject.scalar 6).asHom.app M) = 0 := by
  change (forget₂ C D).map (MathlibExtTest.TensorSixCoefficientExtObject.T.map
    ((MathlibExtTest.TensorSixCoefficientExtObject.scalar 6).asHom.app M)) = 0
  rw [MathlibExtTest.TensorSixCoefficientExtObject.tensor_scalar_six, Functor.map_zero]

/-- **Integer seven remains the identity on the same nonexact tensor image.**
For the fixed tensor-six coefficient functor, mapping the original multiplication-by-seven
arrow on the integer matrix module gives the actual identity of $F(M)$.

Source: derived here.
-/
theorem mapped_seven_identity :
    F.map ((MathlibExtTest.TensorSixCoefficientExtObject.scalar 7).asHom.app M) =
      𝟙 (F.obj M) := by
  change (forget₂ C D).map (MathlibExtTest.TensorSixCoefficientExtObject.T.map
    ((MathlibExtTest.TensorSixCoefficientExtObject.scalar 7).asHom.app M)) = 𝟙 (F.obj M)
  rw [MathlibExtTest.TensorSixCoefficientExtObject.tensor_scalar_seven, Functor.map_id]

/-- **The coefficient functor is nonexact despite preserving these actual projector kernels.**
The original tensor-six functor already destroys an integer-six monomorphism. Its failure
to preserve all monomorphisms is retained alongside the actual preserved matrix-projector
kernels; no global exactness premise is added to the weighted decomposition.

Source: derived here.
-/
theorem tensor_not_preservesMonomorphisms : ¬ F.PreservesMonomorphisms :=
  MathlibExtTest.TensorSixCoefficientExtObject.mapped_source_not_preservesMonomorphisms

/-- **The original off-diagonal operators retain their distinct ordered matrix coefficients.**
On the integer module $M=M_2(\mathbb Z)$, $X_{12}X_{21}=B$ and $X_{21}X_{12}=A$.
The two products remain different actual source endomorphisms, rather than imposing
commutation of the noncommutative matrix coefficients.

Source: derived here.
-/
theorem offDiagonal_products : X12 * X21 = B ∧ X21 * X12 = A := by
  constructor
  · simpa only [X12, X21, B, rightEnd_mul, if_pos rfl] using
      congrArg rightEnd (WeightedMatrixKernelProjectorTests.E_mul 1 0 0 1)
  · simpa only [X12, X21, A, rightEnd_mul, if_pos rfl] using
      congrArg rightEnd (WeightedMatrixKernelProjectorTests.E_mul 0 1 1 0)

/-- **The original integer generator enters the specified matrix corner.**
For $M=M_2(\mathbb Z)$ as an integer module, the native singleton-span linear map sends
$z$ to $zE_{11}$. This map retains the original integer input before tensor coefficients.

Source: derived here.
-/
def insert00 : MathlibExtTest.TensorSixCoefficientExtObject.regular ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ R (E 0 0))

/-- **The original matrix corner is read as an integer.**
On the integer module $M=M_2(\mathbb Z)$, reading the $(1,1)$ entry is integer-linear
and is the actual retraction of the singleton-span inclusion of $E_{11}$.

Source: derived here.
-/
def entry00 : M ⟶ MathlibExtTest.TensorSixCoefficientExtObject.regular :=
  ModuleCat.ofHom
    { toFun := fun x => x 0 0
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }

/-- **The original integer corner inclusion and reader form a literal split pair.**
For $z\mapsto zE_{11}$ on $M=M_2(\mathbb Z)$, reading the $(1,1)$ entry returns
$z$. The composite is the identity on the original integer module.

Source: derived here.
-/
theorem insert00_entry00 : insert00 ≫ entry00 =
    𝟙 MathlibExtTest.TensorSixCoefficientExtObject.regular := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (z • E 0 0) 0 0 = z
  simp [E, WeightedMatrixKernelProjectorTests.E, zsmul_eq_mul]

/-- **The actual tensor image retains the original matrix-unit input.**
The existing tensor unitor identifies $F(\mathbb Z)$ with $\mathbb Z/6$. Send its
original element one through the mapped inclusion $z\mapsto zE_{11}$ to obtain an
actual element of $F(M_2(\mathbb Z))$.

Source: derived here.
-/
def mappedMatrixUnit : F.obj M :=
  (F.map insert00) (MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv
    (1 : ZMod 6))

/-- **The mapped matrix unit has the original residue-one corner readout.**
For the actual tensor-six image of the $E_{11}$ inclusion, its mapped corner reader
followed by the existing tensor unitor gives exactly one in $\mathbb Z/6$.
This records an actual nonzero original input without an assumed tensor comparison.

Source: derived here.
-/
theorem mappedMatrixUnit_entry :
    MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.hom
      ((F.map entry00) mappedMatrixUnit) = (1 : ZMod 6) := by
  have hid : F.map insert00 ≫ F.map entry00 =
      𝟙 (F.obj MathlibExtTest.TensorSixCoefficientExtObject.regular) := by
    rw [← F.map_comp, insert00_entry00, F.map_id]
  have hv := congrArg
    (fun m : F.obj MathlibExtTest.TensorSixCoefficientExtObject.regular ⟶
      F.obj MathlibExtTest.TensorSixCoefficientExtObject.regular =>
      m (MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv (1 : ZMod 6))) hid
  change (F.map entry00) mappedMatrixUnit =
    MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv (1 : ZMod 6) at hv
  have hu := congrArg
    (fun m : MathlibExtTest.TensorSixCoefficientExtObject.target ⟶
      MathlibExtTest.TensorSixCoefficientExtObject.target => m (1 : ZMod 6))
    MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv_hom_id
  change MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.hom
    (MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv (1 : ZMod 6)) = 1 at hu
  rw [hv]
  exact hu

/-- **The nonexact tensor image contains a nonzero original matrix unit.**
For $F(M)=(\mathbb Z/6)\otimes M$ and the original $E_{11}$ inclusion, the mapped
corner reader sends the actual tensor image of one back to one in $\mathbb Z/6$.
Consequently this actual element of $F(M_2(\mathbb Z))$ is nonzero.

Source: derived here.
-/
theorem mappedMatrixUnit_ne_zero : mappedMatrixUnit ≠ 0 := by
  intro hz
  have h := mappedMatrixUnit_entry
  rw [hz] at h
  norm_num at h

/-- **The tensor-six image destroys the actual integer-six matrix monomorphism.**
The original multiplication-by-six map on $M=M_2(\mathbb Z)$ is injective, whereas its
image under the fixed tensor functor is zero on a group containing the nonzero mapped
$E_{11}$ input. Thus this particular mapped matrix map is not a monomorphism.

Source: derived here.
-/
theorem mapped_six_not_mono :
    ¬ Mono (F.map ((MathlibExtTest.TensorSixCoefficientExtObject.scalar 6).asHom.app M)) := by
  intro hm
  have hi := (AddCommGrpCat.mono_iff_injective _).mp hm
  apply mappedMatrixUnit_ne_zero
  apply hi
  rw [mapped_six_zero]
  simp

/-- **The two ordered off-diagonal composites have distinct original corner readouts.**
On the integer module $M=M_2(\mathbb Z)$, the $E_{11}$ inclusion followed by right
$E_{12}$ and right $E_{21}$ returns that inclusion, while the reverse order is zero.
These are literal source morphism equations before applying the coefficient functor.

Source: derived here.
-/
theorem insert00_offDiagonal_orders :
    insert00 ≫ X12.asHom ≫ X21.asHom = insert00 ∧
      insert00 ≫ X21.asHom ≫ X12.asHom = 0 := by
  constructor
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((z • E 0 0) * E 0 1) * E 1 0 = z • E 0 0
    simp only [smul_mul_assoc]
    rw [WeightedMatrixKernelProjectorTests.E_mul,
      WeightedMatrixKernelProjectorTests.E_mul]
    simp
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((z • E 0 0) * E 1 0) * E 0 1 = 0
    simp only [smul_mul_assoc]
    rw [WeightedMatrixKernelProjectorTests.E_mul]
    norm_num

/-- **The nonexact coefficient functor preserves the distinct ordered matrix readouts.**
On the actual nonzero tensor image of the original $E_{11}$ input, applying mapped right
$E_{12}$ then right $E_{21}$ returns the input, while the reverse order gives zero.
The coefficient functor remains nonexact and no commutation premise is supplied.

Source: derived here.
-/
theorem mapped_offDiagonal_orders :
    (F.map X21.asHom) ((F.map X12.asHom) mappedMatrixUnit) = mappedMatrixUnit ∧
      (F.map X12.asHom) ((F.map X21.asHom) mappedMatrixUnit) = 0 := by
  constructor
  · have h := congrArg (fun m => F.map m) insert00_offDiagonal_orders.1
    simp only [F.map_comp] at h
    have hv := congrArg
      (fun m : F.obj MathlibExtTest.TensorSixCoefficientExtObject.regular ⟶ F.obj M =>
        m (MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv (1 : ZMod 6))) h
    exact hv
  · have h := congrArg (fun m => F.map m) insert00_offDiagonal_orders.2
    simp only [F.map_comp, F.map_zero] at h
    have hv := congrArg
      (fun m : F.obj MathlibExtTest.TensorSixCoefficientExtObject.regular ⟶ F.obj M =>
        m (MathlibExtTest.TensorSixCoefficientExtObject.sourceIso.inv (1 : ZMod 6))) h
    exact hv

/-- **The two actual mapped off-diagonal composites remain noncommuting.**
For tensor-six coefficients on $M=M_2(\mathbb Z)$, the ordered right-multiplication
composites distinguish the nonzero mapped $E_{11}$ input from zero. Their native mapped
morphisms are therefore unequal even though the functor kills integer six.

Source: derived here.
-/
theorem mapped_offDiagonal_comp_ne :
    F.map X12.asHom ≫ F.map X21.asHom ≠ F.map X21.asHom ≫ F.map X12.asHom := by
  intro h
  have hv := congrArg (fun m : F.obj M ⟶ F.obj M => m mappedMatrixUnit) h
  change (F.map X21.asHom) ((F.map X12.asHom) mappedMatrixUnit) =
    (F.map X12.asHom) ((F.map X21.asHom) mappedMatrixUnit) at hv
  rw [mapped_offDiagonal_orders.1, mapped_offDiagonal_orders.2] at hv
  exact mappedMatrixUnit_ne_zero hv

end WeightedKernelTensorSixMatrixTests
