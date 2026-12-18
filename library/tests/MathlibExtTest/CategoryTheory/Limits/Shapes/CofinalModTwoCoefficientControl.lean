/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalIntegerCokernel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Mod-two loss of an original nonzero cokernel class and a nonflat tensor control

Reduction is an actual morphism from the original doubling tower to the
zero-bonding mod-two tower. The latter has identity Roos difference, so the
nonzero integer class maps to zero. Independently, tensoring the original
injective doubling map with mod-two coefficients kills a genuine nonzero word.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence
open scoped TensorProduct

namespace CofinalModTwoCoefficientControl

/-- **The original mod-two coefficient object.**
Let $M$ be the native integer-module object with carrier $\mathbb Z/2\mathbb Z$.

Source: derived here.
-/
def M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- **Actual zero-bonding coefficient tower.**
The native inverse-sequence constructor forms $B$ with $B_n=M$ and every
successor map zero. These are the images of the original doubling bonds under reduction.

Source: derived here.
-/
def zeroTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofOpSequence (X := fun _ => M) (fun _ => 0)

private theorem zeroTower_step (n : ℕ) :
    zeroTower.map (homOfLE (Nat.le_succ n)).op = 0 :=
  Functor.ofOpSequence_map_homOfLE_succ (fun _ => 0) n

/-- **The original coefficient reduction morphism.**
The map $\rho:\mathbb Z\to\mathbb Z/2\mathbb Z$ is the native integer cast,
reinterpreted as an integer-linear morphism.

Source: derived here.
-/
def reduction : CofinalIntegerCokernel.Z ⟶ M :=
  ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- **Coefficient reduction is an actual morphism of the original towers.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$, $A_n=\mathbb Z$ with successor multiplication by
two, and $B_n=\mathbb Z/2$ with successor zero.
The componentwise map $\rho:A\to B$ satisfies $2;\rho=\rho;0$ at every
successor, and the native sequence constructor gives all naturality equations.

Source: derived here.
-/
def reduceTower : CofinalIntegerCokernel.tower ⟶ zeroTower :=
  NatTrans.ofOpSequence (fun _ => reduction) fun n => by
    have ht : CofinalIntegerCokernel.tower.map
        (homOfLE (Nat.le_succ n)).op = CofinalIntegerCokernel.twice :=
      Functor.ofOpSequence_map_homOfLE_succ (fun _ => CofinalIntegerCokernel.twice) n
    rw [ht, zeroTower_step, Category.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    norm_num [reduction, CofinalIntegerCokernel.twice, two_nsmul, ← two_mul]

/-- **The reduced tower has the actual identity Roos difference.**

Here $B_n=\mathbb Z/2$ in integer modules and every successor bonding map is zero.
Since every successor of $B$ is zero, each coordinate of $D_B$ is the original
projection; thus $D_B=1_{P_B}$.

Source: derived here.
-/
theorem zeroTower_difference : sequentialDifference zeroTower = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  rw [sequentialDifference_π, zeroTower_step]
  simp only [Category.comp_zero, sub_zero, Category.id_comp]

/-- **The actual reduced cokernel projection is zero.**

Here $B_n=\mathbb Z/2$ in integer modules with zero successor maps, and $\pi_B$ is the actual
cokernel projection of $D_B$.
The original equation $D_B;\pi_B=0$ and $D_B=1$ give $\pi_B=0$.

Source: derived here.
-/
theorem zeroTower_projection : sequentialLimOneπ zeroTower = 0 := by
  have h := sequentialDifference_comp_limOneπ zeroTower
  rw [zeroTower_difference, Category.id_comp] at h
  exact h

/-- **The original nonzero integer class is killed by the coefficient map.**

Here $A_n=\mathbb Z$ has successor multiplication by two, $B_n=\mathbb Z/2$ has successor zero,
$\rho_n$ is reduction, and $y_n=1,0$ in alternating degrees.
For the actual tower morphism $\rho:A\to B$ and the original class $[y]$,
$L^1(\rho)([y])=0$, although $[y]\ne0$ over the integers.

Source: derived here.
-/
theorem reduction_kills_integer_class :
    (sequentialLimOneMap reduceTower).hom CofinalIntegerCokernel.pulseClass = 0 := by
  have h := congrArg
    (fun f : sequentialProduct CofinalIntegerCokernel.tower ⟶
      sequentialLimOne zeroTower => f.hom CofinalIntegerCokernel.pulseVector)
    (sequentialLimOneπ_comp_map reduceTower)
  change (sequentialLimOneMap reduceTower).hom CofinalIntegerCokernel.pulseClass =
    (sequentialLimOneπ zeroTower).hom
      ((sequentialProductMap reduceTower).hom CofinalIntegerCokernel.pulseVector) at h
  rw [zeroTower_projection] at h
  exact h

/-- **Reduction is a genuine noninjective coefficient.**
The original map $\rho$ identifies the distinct integers $2$ and $0$.

Source: derived here.
-/
theorem reduction_not_injective : ¬ Function.Injective reduction.hom := by
  intro h
  have he : reduction.hom (2 : ℤ) = reduction.hom 0 := by
    norm_num [reduction]
  have hf := h he
  norm_num at hf

/-- **The coefficient example retains a nonzero original class.**

Here $A_n=\mathbb Z$ has successor multiplication by two, $B_n=\mathbb Z/2$ has successor zero,
and $[y]$ is the original alternating defect class.
The original integer cokernel class is nonzero and its actual coefficient image is zero.

Source: derived here.
-/
theorem actual_class_loss :
    CofinalIntegerCokernel.pulseClass ≠ 0 ∧
      (sequentialLimOneMap reduceTower).hom CofinalIntegerCokernel.pulseClass = 0 :=
  ⟨CofinalIntegerCokernel.pulseClass_nonzero, reduction_kills_integer_class⟩

/-- **The original integer doubling map is injective.**
The actual morphism $t=2\cdot1_Z$ has injective underlying linear map.

Source: derived here.
-/
theorem integer_twice_injective : Function.Injective CofinalIntegerCokernel.twice.hom := by
  intro x y h
  simp only [CofinalIntegerCokernel.twice, two_nsmul] at h
  change x + x = y + y at h
  omega

/-- **Actual tensor image of the original injection.**
On $T=(\mathbb Z/2)\otimes_{\mathbb Z}\mathbb Z$, the linear map is
$1\otimes t$, formed by the native tensor map with the original doubling morphism.

Source: derived here.
-/
def tensorTwice : (ZMod 2) ⊗[ℤ] ℤ →ₗ[ℤ] (ZMod 2) ⊗[ℤ] ℤ :=
  TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) CofinalIntegerCokernel.twice.hom

/-- **A genuine original nonzero tensor word.**
The element $u=\overline1\otimes1\in T$ is sent to $\overline1$ by the native
right-unit linear equivalence, and is therefore nonzero.

Source: derived here.
-/
def tensorWord : (ZMod 2) ⊗[ℤ] ℤ := (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)

/-- **The original tensor word is nonzero.**
For $T=(\mathbb Z/2)\otimes_{\mathbb Z}\mathbb Z$ and
$u=\overline1\otimes1$, the native right-unit equivalence gives $u\ne0$.

Source: derived here.
-/
theorem tensorWord_nonzero : tensorWord ≠ 0 := by
  intro h
  have he := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  simp only [tensorWord, TensorProduct.rid_tmul, one_smul, map_zero] at he
  norm_num at he

/-- **The tensor image kills that original word.**
The actual map $1\otimes t$ sends $u$ to $\overline1\otimes2=0$, by the
original tensor balancing equation and $2\overline1=0$.

Source: derived here.
-/
theorem tensorTwice_kills_word : tensorTwice tensorWord = 0 := by
  change TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)
      CofinalIntegerCokernel.twice.hom ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = 0
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  have ht : CofinalIntegerCokernel.twice.hom (1 : ℤ) = 2 := by
    norm_num [CofinalIntegerCokernel.twice, two_nsmul]
  rw [ht]
  have h := TensorProduct.tmul_smul (R := ℤ) (R' := ℤ)
    (2 : ℤ) (1 : ZMod 2) (1 : ℤ)
  have hi : (2 : ℤ) • (1 : ℤ) = 2 := by decide
  have hm : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
  rw [hi, hm, TensorProduct.zero_tmul] at h
  exact h

/-- **Nonflat coefficients fail to preserve the original injection.**
The map $t$ is injective, while its actual tensor image $1\otimes t$ is not:
it identifies the original nonzero word $u$ with zero.

Source: derived here.
-/
theorem tensorTwice_not_injective : ¬ Function.Injective tensorTwice := by
  intro h
  apply tensorWord_nonzero
  apply h
  rw [tensorTwice_kills_word, map_zero]

/-- **A genuine injection loses injectivity under the original tensor map.**
For the actual integer doubling morphism $t$ and mod-two tensor coefficient,
$t$ is injective while $1\otimes t$ is not injective.

Source: derived here.
-/
theorem actual_injective_tensor_failure :
    Function.Injective CofinalIntegerCokernel.twice.hom ∧
      ¬ Function.Injective tensorTwice :=
  ⟨integer_twice_injective, tensorTwice_not_injective⟩

end CofinalModTwoCoefficientControl
