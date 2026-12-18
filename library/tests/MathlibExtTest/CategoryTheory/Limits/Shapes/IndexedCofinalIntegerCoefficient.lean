/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIndexedCofinalCoherence
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalIntegerCokernel
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A genuine indexed scalar kills the original nonzero integer Roos class

The scalar-three tower morphism is actual and noninvertible. Its original
product image of the alternating class is the difference of an explicit
period-two integer product element. The indexed comparison therefore kills
the earlier nonzero cokernel class, with all original maps retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace IndexedCofinalIntegerCoefficient

local notation "A" => CofinalIntegerCokernel.tower
local notation "Z" => CofinalIntegerCokernel.Z

/-- **The actual scalar-three coefficient of the original integer tower.**
For $A_n=\mathbb Z$ with successor multiplication by two, the natural
transformation $a=3\cdot1_A$ has every original component multiplication by three.

Source: derived here.
-/
def scalarThree : A ⟶ A := (3 : ℕ) • 𝟙 A

private theorem scalarThree_apply (n : ℕ) (x : ℤ) :
    (scalarThree.app (op n)).hom x = 3 * x := by
  change (3 : ℕ) • x = (3 : ℤ) * x
  simp only [nsmul_eq_mul]

/-- **The original period-two integer boundary coordinates.**
Define $b_n=-1$ for even $n$ and $b_n=-2$ for odd $n$.
They satisfy $b_n-2b_{n+1}=3y_n$ for the original alternating $y_n=1,0$.

Source: derived here.
-/
def boundaryCoordinate (n : ℕ) : ℤ := if n % 2 = 0 then -1 else -2

private theorem boundaryCoordinate_difference (n : ℕ) :
    boundaryCoordinate n - 2 * boundaryCoordinate (n + 1) =
      3 * CofinalIntegerCokernel.pulse n := by
  by_cases h : n % 2 = 0
  · have hs : (n + 1) % 2 ≠ 0 := by omega
    norm_num [boundaryCoordinate, CofinalIntegerCokernel.pulse, h, hs]
  · have hs : (n + 1) % 2 = 0 := by omega
    norm_num [boundaryCoordinate, CofinalIntegerCokernel.pulse, h, hs]

/-- **The actual original product boundary element.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ with successor multiplication by
two, and $y_n=1,0$ in alternating degrees.
The native inverse product chart gives $b\in P(A)$ with coordinates
$(-1,-2,-1,-2,\ldots)$.

Source: derived here.
-/
def boundaryVector : sequentialProduct A :=
  (ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))).inv.hom boundaryCoordinate

private theorem product_inverse_coordinate (x : ℕ → ℤ) (n : ℕ) :
    (Pi.π (fun n : ℕ => A.obj (op n)) n).hom
      ((ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))).inv.hom x) = x n := by
  have h := congrArg
    (fun f : ModuleCat.of ℤ (ℕ → ℤ) ⟶ Z => f.hom x)
    (ModuleCat.piIsoPi_inv_kernel_ι (Z := fun n : ℕ => A.obj (op n)) n)
  exact h

private theorem chart_coordinate (x : sequentialProduct A) (n : ℕ) :
    (ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))).hom.hom x n =
      (Pi.π (fun n : ℕ => A.obj (op n)) n).hom x := by
  have h := congrArg (fun f : sequentialProduct A ⟶ Z => f.hom x)
    (ModuleCat.piIsoPi_hom_ker_subtype (Z := fun n : ℕ => A.obj (op n)) n)
  exact h

private theorem chart_injective : Function.Injective
    (ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))).hom.hom := by
  intro x y h
  let e := ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))
  have hr (z : sequentialProduct A) : e.inv.hom (e.hom.hom z) = z := by
    have hi := congrArg (fun f : sequentialProduct A ⟶ sequentialProduct A => f.hom z)
      e.hom_inv_id
    exact hi
  have hi := congrArg e.inv.hom h
  rw [hr, hr] at hi
  exact hi

private theorem difference_coordinate (x : sequentialProduct A) (n : ℕ) :
    (Pi.π (fun n : ℕ => A.obj (op n)) n).hom ((sequentialDifference A).hom x) =
      (Pi.π (fun n : ℕ => A.obj (op n)) n).hom x -
        2 * (Pi.π (fun n : ℕ => A.obj (op n)) (n + 1)).hom x := by
  have h := congrArg (fun f : sequentialProduct A ⟶ Z => f.hom x)
    (sequentialDifference_π A n)
  have ht : A.map (homOfLE (Nat.le_succ n)).op = CofinalIntegerCokernel.twice :=
    Functor.ofOpSequence_map_homOfLE_succ (fun _ => CofinalIntegerCokernel.twice) n
  change (Pi.π (fun n : ℕ => A.obj (op n)) n).hom ((sequentialDifference A).hom x) =
    (Pi.π (fun n : ℕ => A.obj (op n)) n).hom x -
      (A.map (homOfLE (Nat.le_succ n)).op).hom
        ((Pi.π (fun n : ℕ => A.obj (op n)) (n + 1)).hom x) at h
  rw [ht] at h
  simpa only [CofinalIntegerCokernel.twice, two_nsmul, two_mul] using h

/-- **Scalar-three of the original alternating product is an actual boundary.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ with successor multiplication by
two, and $y_n=1,0$ in alternating degrees.
For the original product maps, $P(a)(y)=D_A(b)$ with the explicit native
product element $b$ above.

Source: derived here.
-/
theorem scalarThree_product_boundary :
    (sequentialProductMap scalarThree).hom CofinalIntegerCokernel.pulseVector =
      (sequentialDifference A).hom boundaryVector := by
  apply chart_injective
  funext n
  rw [chart_coordinate, chart_coordinate, difference_coordinate]
  have hm := congrArg
    (fun f : sequentialProduct A ⟶ Z => f.hom CofinalIntegerCokernel.pulseVector)
    (sequentialProductMap_π scalarThree n)
  change (Pi.π (fun n : ℕ => A.obj (op n)) n).hom
      ((sequentialProductMap scalarThree).hom CofinalIntegerCokernel.pulseVector) =
    (scalarThree.app (op n)).hom
      ((Pi.π (fun n : ℕ => A.obj (op n)) n).hom CofinalIntegerCokernel.pulseVector) at hm
  rw [hm, scalarThree_apply]
  simp only [CofinalIntegerCokernel.pulseVector, boundaryVector, product_inverse_coordinate]
  exact (boundaryCoordinate_difference n).symm

/-- **The original nonzero integer cokernel class is killed by an actual scalar.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ with successor multiplication by
two, and $y_n=1,0$ in alternating degrees.
The actual map $L^1(a)$ sends the earlier nonzero class $[y]$ to zero,
because its product representative is the original boundary $D_A(b)$.

Source: derived here.
-/
theorem scalarThree_kills_class :
    (sequentialLimOneMap scalarThree).hom CofinalIntegerCokernel.pulseClass = 0 := by
  have hp := congrArg
    (fun f : sequentialProduct A ⟶ sequentialLimOne A => f.hom CofinalIntegerCokernel.pulseVector)
    (sequentialLimOneπ_comp_map scalarThree)
  change (sequentialLimOneMap scalarThree).hom CofinalIntegerCokernel.pulseClass =
    (sequentialLimOneπ A).hom
      ((sequentialProductMap scalarThree).hom CofinalIntegerCokernel.pulseVector) at hp
  rw [scalarThree_product_boundary] at hp
  have hz := congrArg
    (fun f : sequentialProduct A ⟶ sequentialLimOne A => f.hom boundaryVector)
    (sequentialDifference_comp_limOneπ A)
  exact hp.trans hz

/-- **The actual indexed even scalar comparison recovers that class loss.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ with successor multiplication by
two, and $y_n=1,0$ in alternating degrees.
For the original even schedule $r(n)=2n$, use $f=r^*a$ and the actual upper
back-choice $t=\mathrm{id}$. Its transferred map sends $[y]$ to zero.

Source: derived here.
-/
theorem indexed_even_scalar_kills_class :
    (indexedCofinalLimOneMap CofinalIntegerCokernel.evenIndex
      CofinalIntegerCokernel.evenIndex id CofinalIntegerCokernel.even_monotone
      CofinalIntegerCokernel.even_monotone monotone_id
      (fun n => show n ≤ CofinalIntegerCokernel.evenIndex n by
        dsimp [CofinalIntegerCokernel.evenIndex]; omega)
      (Functor.whiskerLeft CofinalIntegerCokernel.even_monotone.functor.op scalarThree)).hom
        CofinalIntegerCokernel.pulseClass = 0 := by
  rw [indexedCofinalLimOneMap_recovery]
  exact scalarThree_kills_class

/-- **The indexed scalar coefficient has a genuine nonzero kernel class.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ with successor multiplication by
two, and $y_n=1,0$ in alternating degrees.
The original integer class $[y]$ is nonzero, while its actual scalar-three
cokernel image is zero.

Source: derived here.
-/
theorem actual_scalar_kernel_class :
    CofinalIntegerCokernel.pulseClass ≠ 0 ∧
      (sequentialLimOneMap scalarThree).hom CofinalIntegerCokernel.pulseClass = 0 :=
  ⟨CofinalIntegerCokernel.pulseClass_nonzero, scalarThree_kills_class⟩

end IndexedCofinalIntegerCoefficient
