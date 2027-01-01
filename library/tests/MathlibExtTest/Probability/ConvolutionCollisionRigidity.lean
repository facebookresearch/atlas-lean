/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConvolutionCollisionRigidity
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

/-!
# Collision preserved under coset-supported noise, but stationarity need not hold

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, proof of Theorem 6.18, pp. 179–180, uses collision probability for
hashing. These four-element convolution computations are separate diagnostics.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.Probability.ConvolutionCollisionRigidity Finset
open scoped DiscreteConvolution

namespace ConvolutionCollisionRigidityTest

local notation "F" => ZMod 2
private lemma two (f : F → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

/-- **Same nonuniform noise, two different outcomes.** On the binary plane, give the two
points with first coordinate one masses $1/3$ and $2/3$. The noise is supported on a coset,
not a subgroup. A law with masses $3/8$ on each point of the other coset and $1/8$ on each
point of this one has collision energy $5/16$ before and after convolution, though its masses
are swapped. A point source instead loses $4/9$ in collision energy under exactly this noise.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Lemma 6.8, p. 172, uses entropy and uniformity on support. The coset
test and these numerical equality and strict-loss examples are local. -/
theorem coset_noise :
    let p := fun x : F × F ↦ if x.1 = 0 then (3/8 : ℝ) else 1/8
    let q := fun x : F × F ↦ if x.1 = 0 then (0 : ℝ) else if x.2 = 0 then 1/3 else 2/3
    let u := fun x : F × F ↦ if x = 0 then (1 : ℝ) else 0
    (∀ x, 0 ≤ p x ∧ 0 ≤ q x) ∧ (∑ x, p x) = 1 ∧ (∑ x, q x) = 1 ∧
      (∀ x, 0 < q x ↔ x.1 = 1) ∧ cp p = 5/16 ∧ cp (p ⋆ᵣ₊ q) = 5/16 ∧ (p ⋆ᵣ₊ q) ≠ p ∧
        cp u - cp (u ⋆ᵣ₊ q) = 4/9 := by
  intro p q u
  have bit (x : F) : x = 0 ∨ x = 1 := by decide +revert
  have swap (x : F × F) : (p ⋆ᵣ₊ q) x = if x.1 = 0 then 1/8 else 3/8 := by
    rw [addRingConvolution_eq_sum_shift]
    obtain ⟨s,t⟩ := x; rcases bit s with rfl|rfl <;>
      norm_num [shift,p,q,two,Fintype.sum_prod_type,Prod.fst_sub]
  have hu : (u ⋆ᵣ₊ q) = q := by
    funext x; rw [addRingConvolution_eq_sum_shift]; simp [shift,u,sub_eq_zero,mul_ite]
  refine ⟨fun x ↦ by dsimp [p,q]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [two,Fintype.sum_prod_type,p]
  · norm_num [two,Fintype.sum_prod_type,q]
  · rintro ⟨s,t⟩; rcases bit s with rfl|rfl <;> rcases bit t with rfl|rfl <;> norm_num [q]
  · norm_num [cp, MathlibExt.InformationTheory.CollisionSeedObstruction.collision,two,Fintype.sum_prod_type,p]
  · simp only [cp, MathlibExt.InformationTheory.CollisionSeedObstruction.collision,swap]; norm_num [two,Fintype.sum_prod_type]
  · intro h; have H := congrFun h 0; rw [swap] at H; norm_num [p] at H
  · have hc : #{x : F × F | x.1 = 0 ∧ x.2 = 0} = 1 := by decide
    rw [hu]; norm_num [cp, MathlibExt.InformationTheory.CollisionSeedObstruction.collision,two,Fintype.sum_prod_type,u,q,Prod.ext_iff,hc]

/-- **A proper subgroup law is stationary under itself.** On the binary plane take the
uniform law on the axis with second coordinate zero. Its two atoms each have mass one half
and its self-convolution leaves them unchanged, unlike the preceding coset-supported noise.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, proof of Theorem 6.18, pp. 179–180, uses collision probability with
an independent copy, not convolution idempotence. This subgroup example is checked here. -/
theorem axis :
    let p := fun x : F × F ↦ if x.2 = 0 then (1/2 : ℝ) else 0
    cp p = 1/2 ∧ p ⋆ᵣ₊ p = p := by
  intro p; have hp x : 0 ≤ p x := by dsimp [p]; split_ifs <;> norm_num
  have hn : ∑ x, p x = 1 := by norm_num [p,two,Fintype.sum_prod_type]
  refine ⟨by norm_num [cp, MathlibExt.InformationTheory.CollisionSeedObstruction.collision,p,two,Fintype.sum_prod_type], (stationary p p hp hn).2.mpr ?_⟩
  intro a ha x; have he : a.2 = 0 := by by_contra h; simp [p,h] at ha
  simp [p,he]

section FactorOrder

open Equiv

local notation "S3" => Additive (Perm (Fin 3))
def s : S3 := Additive.ofMul (swap 0 1)
def b : S3 := Additive.ofMul (finRotate 3)
def a : S3 := s + b

/-- **The order of the factors matters.** In the symmetric group on three letters (written
additively) let $H = \{0, s\}$ for the transposition $s$, let $b$ be a three-cycle and
$a = s + b$, so that $a - b \in H$ but $-b + a \notin H$. For $p$ uniform on $H$ and $q$ with
$q(b) = 1/3$, $q(a) = 2/3$, the convolution $p * q$ keeps the collision energy $1/2$ of $p$,
while $q * p$ has collision energy $5/18$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, proof of Theorem 6.18, pp. 179–180, uses collision probability for
hashing. This noncommutative computation is a separate diagnostic. -/
theorem factor_order :
    let p := fun x : S3 ↦ if x = 0 ∨ x = s then (1/2 : ℝ) else 0
    let q := fun x : S3 ↦ if x = b then (1/3 : ℝ) else if x = a then 2/3 else 0
    a - b = s ∧ -b + a ≠ 0 ∧ -b + a ≠ s ∧
      cp p = 1/2 ∧ cp (p ⋆ᵣ₊ q) = 1/2 ∧ cp (q ⋆ᵣ₊ p) = 5/18 := by
  intro p q
  have hu : (univ : Finset S3) = {0, s, b, a, b + b, s + b + b} := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [cp, MathlibExt.InformationTheory.CollisionSeedObstruction.collision, funext (addRingConvolution_eq_sum_shift _ _), shift, hu, p, q]
  simp (config := {decide := true}) [s, b, a]
  norm_num

end FactorOrder

end ConvolutionCollisionRigidityTest
