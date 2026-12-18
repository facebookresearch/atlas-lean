/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteMatrixAdditiveFunctor
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalIntegerCokernel
public import Mathlib.Algebra.Category.ModuleCat.Products
public meta import Mathlib.Tactic.Ring
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Non-surjective original integer product perturbations with identity cokernel map

On the published original doubling tower, the actual elementary homotopy
is three times the row-one, column-zero matrix. Both perturbed product
maps are non-surjective, while their actual cokernel endpoint is identity
and preserves the published nonzero alternating class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace FiniteMatrixIntegerPerturbation

open CofinalIntegerCokernel (Z twice tower pulseClass)

/-- **Concrete coordinates of the original integer product.**
Here $A$ is the published integer tower with $A_n=\mathbb Z$ and bonds $2$.
The native product chart gives $\operatorname{coords}:P(A)\to\mathbb Z^{\mathbb N}$.

Source: derived here.
-/
def coords (x : sequentialProduct tower) : ℕ → ℤ :=
  (ModuleCat.piIsoPi (fun n : ℕ => tower.obj (op n))).hom.hom x

/-- **Actual original product vector with prescribed integer coordinates.**
Here $A$ is the original doubling tower and $y:\mathbb N\to\mathbb Z$.
The native inverse product chart gives $\operatorname{vector}(y)\in P(A)$.

Source: derived here.
-/
def vector (y : ℕ → ℤ) : sequentialProduct tower :=
  (ModuleCat.piIsoPi (fun n : ℕ => tower.obj (op n))).inv.hom y

/-- **Concrete coordinates are the actual native original product projections.**
Here $A$ is the original doubling tower, $x\in P(A)$ and $n\in\mathbb N$.
Then $\operatorname{coords}(x)_n=\pi_n^A(x)$.

Source: derived here.
-/
theorem coords_projection (x : sequentialProduct tower) (n : ℕ) :
    coords x n = (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom x := by
  exact congrArg (fun f : sequentialProduct tower ⟶ ModuleCat.of ℤ ℤ => f.hom x)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun n : ℕ => tower.obj (op n)) n)

/-- **The concrete product vector has its specified coordinates.**
Here $A$ is the original doubling tower, $y:\mathbb N\to\mathbb Z$ and $n\in\mathbb N$.
Then $\operatorname{coords}(\operatorname{vector}(y))_n=y_n$.

Source: derived here.
-/
@[simp]
theorem coords_vector (y : ℕ → ℤ) (n : ℕ) : coords (vector y) n = y n := by
  rw [coords_projection]
  exact congrArg (fun f : ModuleCat.of ℤ (ℕ → ℤ) ⟶ Z => f.hom y)
    (ModuleCat.piIsoPi_inv_kernel_ι (fun n : ℕ => tower.obj (op n)) n)

private theorem coords_add (x y : sequentialProduct tower) (n : ℕ) :
    coords (x + y) n = coords x n + coords y n := by
  simp only [coords, map_add, Pi.add_apply]

private theorem coords_zero (n : ℕ) : coords 0 n = 0 := by
  simp only [coords, map_zero, Pi.zero_apply]

private theorem original_step (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op = twice := by
  simpa only [CofinalIntegerCokernel.tower] using
    Functor.ofOpSequence_map_homOfLE_succ (fun _ => twice) n

private theorem twice_value (z : ℤ) : twice.hom z = 2 * z := by
  simp only [CofinalIntegerCokernel.twice, ModuleCat.hom_nsmul,
    LinearMap.nsmul_apply, ModuleCat.hom_id, LinearMap.id_apply, nsmul_eq_mul]

private theorem difference_coords (x : sequentialProduct tower) (n : ℕ) :
    coords ((sequentialDifference tower).hom x) n = coords x n - 2 * coords x (n + 1) := by
  have h := congrArg (fun f : sequentialProduct tower ⟶ Z => f.hom x)
    (sequentialDifference_π tower n)
  change (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom
      ((sequentialDifference tower).hom x) =
    (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom x -
      (tower.map (homOfLE (Nat.le_succ n)).op).hom
        ((Pi.π (fun n : ℕ => tower.obj (op n)) (n + 1)).hom x) at h
  simpa only [← coords_projection, original_step, twice_value] using h

/-- **Every scalar elementary integer matrix has its actual row characteristic.**
Here $A$ is the original doubling tower, $i,j,c,n\in\mathbb N$ and $x\in P(A)$.
Then $(E_{i,j}(c\cdot1)x)_n=cx_j$ if $n=i$, and zero otherwise.

Source: derived here.
-/
theorem elementary_coords (i j c n : ℕ) (x : sequentialProduct tower) :
    coords ((elementaryRoosMatrix i j (c • 𝟙 Z)).hom x) n =
      if n = i then (c : ℤ) * coords x j else 0 := by
  rw [coords_projection]
  by_cases hn : n = i
  · subst n
    have h := congrArg (fun f : sequentialProduct tower ⟶ Z => f.hom x)
      (elementaryRoosMatrix_row i j (c • 𝟙 Z))
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_nsmul, LinearMap.nsmul_apply,
      ModuleCat.hom_id, LinearMap.id_apply, nsmul_eq_mul, ← coords_projection,
      if_pos rfl] using h
  · have h := congrArg (fun f : sequentialProduct tower ⟶ Z => f.hom x)
      (elementaryRoosMatrix_other i j n (c • 𝟙 Z) (Ne.symm hn))
    simpa only [ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      if_neg hn] using h

/-- **The actual original elementary integer homotopy.**
Here $A$ is the original doubling tower. Put
$H=E_{1,0}(3\cdot1_{\mathbb Z}):P(A)\to P(A)$, with its native product insertion.

Source: derived here.
-/
def homotopy : sequentialProduct tower ⟶ sequentialProduct tower :=
  elementaryRoosMatrix 1 0 ((3 : ℕ) • 𝟙 Z)

private theorem three_value (z : ℤ) : ((3 : ℕ) • 𝟙 Z).hom z = 3 * z := by
  simp only [ModuleCat.hom_nsmul, LinearMap.nsmul_apply, ModuleCat.hom_id,
    LinearMap.id_apply, nsmul_eq_mul]

/-- **The actual homotopy has one original nonzero row.**
Here $A,H$ have the preceding data, $x\in P(A)$ and $n\in\mathbb N$.
Then $(Hx)_n=3x_0$ if $n=1$, and zero otherwise, in native product coordinates.

Source: derived here.
-/
theorem homotopy_coords (x : sequentialProduct tower) (n : ℕ) :
    coords (homotopy.hom x) n = if n = 1 then 3 * coords x 0 else 0 := by
  rw [coords_projection]
  by_cases hn : n = 1
  · subst n
    have h := congrArg (fun f : sequentialProduct tower ⟶ Z => f.hom x)
      (elementaryRoosMatrix_row 1 0 ((3 : ℕ) • 𝟙 Z))
    simpa only [ModuleCat.comp_apply, homotopy, three_value, ← coords_projection,
      if_pos rfl] using h
  · have h := congrArg (fun f : sequentialProduct tower ⟶ Z => f.hom x)
      (elementaryRoosMatrix_other 1 0 n ((3 : ℕ) • 𝟙 Z) (Ne.symm hn))
    simpa only [ModuleCat.comp_apply, homotopy, ModuleCat.hom_zero, LinearMap.zero_apply,
      if_neg hn] using h

/-- **The source derivative has an actual nonzero original row.**
Here $A,H$ have the preceding data and $x\in P(A)$.
Then $(D_AHx)_1=3(x_0-2x_1)$, using Lean's composition order $D_A;H$.

Source: derived here.
-/
theorem sourceDerivative_row (x : sequentialProduct tower) :
    coords ((sequentialDifference tower ≫ homotopy).hom x) 1 =
      3 * (coords x 0 - 2 * coords x 1) := by
  change coords (homotopy.hom ((sequentialDifference tower).hom x)) 1 = _
  simp only [homotopy_coords, if_pos rfl, difference_coords, zero_add]

/-- **The target derivative has its signed original row-zero value.**
Here $A,H$ have the preceding data and $x\in P(A)$.
Then $((H;D_A)x)_0=-6x_0$.

Source: derived here.
-/
theorem targetDerivative_row_zero (x : sequentialProduct tower) :
    coords ((homotopy ≫ sequentialDifference tower).hom x) 0 = -6 * coords x 0 := by
  change coords ((sequentialDifference tower).hom (homotopy.hom x)) 0 = _
  rw [difference_coords]
  simp only [homotopy_coords, zero_add, if_neg (by decide : (0 : ℕ) ≠ 1), if_pos rfl]
  ring

/-- **The target derivative has its original row-one value.**
Here $A,H$ have the preceding data and $x\in P(A)$.
Then $((H;D_A)x)_1=3x_0$.

Source: derived here.
-/
theorem targetDerivative_row_one (x : sequentialProduct tower) :
    coords ((homotopy ≫ sequentialDifference tower).hom x) 1 = 3 * coords x 0 := by
  change coords ((sequentialDifference tower).hom (homotopy.hom x)) 1 = _
  rw [difference_coords]
  simp only [homotopy_coords, if_pos rfl, if_neg (by decide : (2 : ℕ) ≠ 1),
    mul_zero, sub_zero]

/-- **The perturbed original degree-zero product map.**
Here $A$ is the original doubling tower and $H=3E_{1,0}$ as above.
Put $R=R(1_A,H)=1_{P(A)}+D_A;H$.

Source: derived here.
-/
def productPerturbation : sequentialProduct tower ⟶ sequentialProduct tower :=
  originalCoefficientProduct (𝟙 tower) homotopy

/-- **The perturbed original degree-one product map.**
Here $A,H$ have the preceding data. Put
$Q=Q(1_A,H)=1_{P(A)}+H;D_A$.

Source: derived here.
-/
def defectPerturbation : sequentialProduct tower ⟶ sequentialProduct tower :=
  originalCoefficientDefect (𝟙 tower) homotopy

/-- **The original row-zero degree-zero component is unchanged.**
Here $A,H,R$ have the preceding data and $x\in P(A)$. Then $(Rx)_0=x_0$.

Source: derived here.
-/
theorem productPerturbation_zero (x : sequentialProduct tower) :
    coords (productPerturbation.hom x) 0 = coords x 0 := by
  unfold productPerturbation
  rw [originalCoefficientProduct, sequentialProductMap_id]
  change coords (x + homotopy.hom ((sequentialDifference tower).hom x)) 0 = _
  rw [coords_add]
  simp only [homotopy_coords, if_neg (by decide : (0 : ℕ) ≠ 1), add_zero]

/-- **The original row-one degree-zero component has a nonunit integer coefficient.**
Here $A,H,R$ have the preceding data and $x\in P(A)$.
Then $(Rx)_1=3x_0-5x_1$.

Source: derived here.
-/
theorem productPerturbation_one (x : sequentialProduct tower) :
    coords (productPerturbation.hom x) 1 = 3 * coords x 0 - 5 * coords x 1 := by
  unfold productPerturbation
  rw [originalCoefficientProduct, sequentialProductMap_id]
  change coords (x + homotopy.hom ((sequentialDifference tower).hom x)) 1 = _
  rw [coords_add]
  simp only [homotopy_coords, if_pos rfl, difference_coords, zero_add]
  ring

/-- **The original row-zero degree-one component is multiplication by minus five.**
Here $A,H,Q$ have the preceding data and $x\in P(A)$. Then $(Qx)_0=-5x_0$.

Source: derived here.
-/
theorem defectPerturbation_zero (x : sequentialProduct tower) :
    coords (defectPerturbation.hom x) 0 = -5 * coords x 0 := by
  unfold defectPerturbation
  rw [originalCoefficientDefect, sequentialProductMap_id]
  change coords (x + (sequentialDifference tower).hom (homotopy.hom x)) 0 = _
  rw [coords_add, difference_coords]
  simp only [homotopy_coords, zero_add, if_neg (by decide : (0 : ℕ) ≠ 1), if_pos rfl]
  ring

/-- **The original row-one degree-one component retains the ordered cross term.**
Here $A,H,Q$ have the preceding data and $x\in P(A)$.
Then $(Qx)_1=x_1+3x_0$.

Source: derived here.
-/
theorem defectPerturbation_one (x : sequentialProduct tower) :
    coords (defectPerturbation.hom x) 1 = coords x 1 + 3 * coords x 0 := by
  unfold defectPerturbation
  rw [originalCoefficientDefect, sequentialProductMap_id]
  change coords (x + (sequentialDifference tower).hom (homotopy.hom x)) 1 = _
  rw [coords_add, difference_coords]
  simp only [homotopy_coords, if_pos rfl, if_neg (by decide : (2 : ℕ) ≠ 1),
    mul_zero, sub_zero]

/-- **The actual integer homotopy is nonzero.**
Here $A,H$ have the preceding data. The original vector with coordinate one at zero
and zero elsewhere has row-one image $3$, so $H\ne0$ as an actual product morphism.

Source: derived here.
-/
theorem homotopy_nonzero : homotopy ≠ 0 := by
  intro h
  have e := homotopy_coords (vector (fun n => if n = 0 then 1 else 0)) 1
  rw [h] at e
  norm_num [ModuleCat.hom_zero, coords_zero] at e

/-- **The actual source derivative is nonzero.**
Here $A,H$ have the preceding data. On the original vector supported at zero,
the row-one value of $D_A;H$ is $3$; hence this derivative is nonzero.

Source: derived here.
-/
theorem sourceDerivative_nonzero : sequentialDifference tower ≫ homotopy ≠ 0 := by
  intro h
  have e := sourceDerivative_row (vector (fun n => if n = 0 then 1 else 0))
  rw [h] at e
  norm_num [ModuleCat.hom_zero, coords_zero] at e

/-- **The actual target derivative is nonzero.**
Here $A,H$ have the preceding data. On the original vector supported at zero,
the row-zero value of $H;D_A$ is $-6$; hence this derivative is nonzero.

Source: derived here.
-/
theorem targetDerivative_nonzero : homotopy ≫ sequentialDifference tower ≠ 0 := by
  intro h
  have e := targetDerivative_row_zero (vector (fun n => if n = 0 then 1 else 0))
  rw [h] at e
  norm_num [ModuleCat.hom_zero, coords_zero] at e

/-- **The actual degree-zero product perturbation is not surjective.**
Here $A,H,R$ have the preceding data. The vector supported at row one with value one
has no preimage: its row zero forces $x_0=0$, then row one forces $-5x_1=1$.

Source: derived here.
-/
theorem productPerturbation_not_surjective : ¬ Function.Surjective productPerturbation.hom := by
  intro h
  obtain ⟨x, hx⟩ := h (vector (fun n => if n = 1 then 1 else 0))
  have h0 := congrArg (fun y => coords y 0) hx
  have h1 := congrArg (fun y => coords y 1) hx
  rw [productPerturbation_zero, coords_vector] at h0
  rw [productPerturbation_one, coords_vector] at h1
  norm_num only [if_neg (by decide : (0 : ℕ) ≠ 1), if_pos rfl] at h0 h1
  omega

/-- **The actual degree-one product perturbation is not surjective.**
Here $A,H,Q$ have the preceding data. The vector supported at row zero with value one
has no preimage, because its row-zero equation would be $-5x_0=1$.

Source: derived here.
-/
theorem defectPerturbation_not_surjective : ¬ Function.Surjective defectPerturbation.hom := by
  intro h
  obtain ⟨x, hx⟩ := h (vector (fun n => if n = 0 then 1 else 0))
  have h0 := congrArg (fun y => coords y 0) hx
  rw [defectPerturbation_zero, coords_vector] at h0
  norm_num only [if_pos rfl] at h0
  omega

/-- **Both actual non-surjective product maps satisfy the original difference square.**
Here $A,H,R,Q$ have the preceding data. Then $D_A;Q=R;D_A$.

Source: derived here.
-/
theorem actual_difference_square :
    sequentialDifference tower ≫ defectPerturbation =
      productPerturbation ≫ sequentialDifference tower :=
  originalCoefficient_difference (𝟙 tower) homotopy

/-- **The actual cokernel map of the non-surjective perturbation is identity.**
Here $A,H,R,Q$ have the preceding data. Native descent of their actual difference square
gives $L^1(1_A,H)=1_{L^1(A)}$, although neither product component is surjective.

Source: derived here.
-/
theorem actual_cokernel_identity :
    originalCoefficientCokernelMap (𝟙 tower) homotopy = 𝟙 (sequentialLimOne tower) :=
  originalCoefficientCokernelMap_id homotopy

/-- **The nonzero original alternating class is preserved by the actual perturbation.**
Here $A,H$ have the preceding data and $\xi$ is the published nonzero alternating
class in the actual cokernel $L^1(A)$. Then $L^1(1_A,H)(\xi)=\xi\ne0$.

Source: derived here.
-/
theorem actual_nonzero_class_preserved :
    (originalCoefficientCokernelMap (𝟙 tower) homotopy).hom pulseClass = pulseClass ∧
      (originalCoefficientCokernelMap (𝟙 tower) homotopy).hom pulseClass ≠ 0 := by
  constructor
  · simpa only [actual_cokernel_identity, ModuleCat.hom_id, LinearMap.id_apply] using
      (rfl : pulseClass = pulseClass)
  · simpa only [actual_cokernel_identity, ModuleCat.hom_id, LinearMap.id_apply] using
      CofinalIntegerCokernel.pulseClass_nonzero

/-- **The target derivative is an actual boundary in the original cokernel.**
Here $A,H$ have the preceding data and $x\in P(A)$.
Then $\pi_A(((H;D_A)x))=0$; the product derivative itself is nonzero.

Source: derived here.
-/
theorem targetDerivative_actual_boundary (x : sequentialProduct tower) :
    (sequentialLimOneπ tower).hom ((homotopy ≫ sequentialDifference tower).hom x) = 0 := by
  have h := originalCokernel_homotopy_zero homotopy
  exact congrArg (fun f : sequentialProduct tower ⟶ sequentialLimOne tower => f.hom x) h

end FiniteMatrixIntegerPerturbation
