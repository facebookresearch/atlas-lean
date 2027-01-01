/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-!
# What a pair of parity syndromes identifies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5, parity checks, pp. 161–162; §3.5.5, independence, pp. 72–73. Vadhan defines
binary codes by parity checks and discusses independence. The two-check block-bias fibers are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PairedSyndromeBlockBiases

/-- **A two-check syndrome cell from the three independent block sign biases.**
The exclusive blocks have biases $a,b$ and the shared block has bias $c$. Independent block
parities give output signs $AC,BC$ with means $ac,bc$ and product mean $ab$. The arguments
$u,v$ are the reported signs, each valued in $\{-1,1\}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5, parity checks, pp. 161–162; §3.5.5, independence, pp. 72–73. Vadhan defines
binary parity checks. The cell formula for independent block signs is defined here. -/
noncomputable def cell (a b c u v : ℝ) := (1+u*a*c+v*b*c+u*v*a*b)/4

/-- **Two-check readings identify the block biases up to sign except at fair blocks.**
The four joint syndrome probabilities determine three pair products. With no zero bias,
there are exactly the two alternatives given by a simultaneous sign choice. With exactly
one zero bias, that block is identified and only the product of the other two biases is
fixed (the displayed case uses the shared block). All three products vanish exactly when
at least two blocks are fair. The readings need not determine individual bit biases within a block.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5, parity checks, pp. 161–162; §3.5.5, independence, pp. 72–73. Vadhan discusses
mod-two checks and independent inputs. The singular fibers and the global sign ambiguity for the
paired checks are proved here. -/
theorem classify (a b c x y z : ℝ) :
    let matchCells := ∀ u∈({-1,1} : Finset ℝ),∀ v∈({-1,1} : Finset ℝ),cell a b c u v=cell x y z u v
    (matchCells ↔ a*c=x*z ∧ b*c=y*z ∧ a*b=x*y) ∧
      (a*b*c ≠ 0 → (matchCells ↔ (x=a ∧ y=b ∧ z=c) ∨ (x= -a ∧ y= -b ∧ z= -c))) ∧
      (a*b ≠ 0 → c=0 → (matchCells ↔ z=0 ∧ x*y=a*b)) ∧
      ((∀ u∈({-1,1} : Finset ℝ),∀ v∈({-1,1} : Finset ℝ),cell a b c u v=1/4) ↔
        (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0)) ∧
      ∃ r s t h : ℝ,0 < r ∧ r < 1 ∧ 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ 0 < h ∧ h < 1 ∧
        r ≠ t ∧ ∀ u v,cell r s 0 u v=cell t h 0 u v := by
  classical
  intro matchCells
  have inv : matchCells ↔ a*c=x*z ∧ b*c=y*z ∧ a*b=x*y := by
    constructor
    · intro h; have p := h 1 (by simp) 1 (by simp); have q := h 1 (by simp) (-1) (by simp)
      have r := h (-1) (by simp) 1 (by simp); dsimp [cell] at p q r
      exact ⟨by linarith only [p,q,r],by linarith only [p,q,r],by linarith only [p,q,r]⟩
    · rintro ⟨h,k,l⟩ u _ v _; dsimp [cell]; linear_combination u*h/4+v*k/4+u*v*l/4
  refine ⟨inv,?_,?_,?_,?_⟩
  · intro nz; rw [inv]; constructor
    · rintro ⟨p,q,r⟩; have nzab := left_ne_zero_of_mul nz
      have eq : a*b*c^2=a*b*z^2 := by linear_combination (b*c)*p+(x*z)*q-z^2*r
      have fact : (c-z)*(c+z)=0 := by apply mul_left_cancel₀ nzab; linear_combination eq
      rcases mul_eq_zero.mp fact with pos|neg
      · have e := sub_eq_zero.mp pos; subst z; left
        exact ⟨(mul_right_cancel₀ (right_ne_zero_of_mul nz) p).symm,
          (mul_right_cancel₀ (right_ne_zero_of_mul nz) q).symm,rfl⟩
      · have e := eq_neg_of_add_eq_zero_right neg; subst z; right
        refine ⟨?_,?_,rfl⟩ <;> apply mul_right_cancel₀ (right_ne_zero_of_mul nz) <;>
          first | linear_combination p | linear_combination q
    · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp
  · intro non eq; rw [inv,eq]; constructor
    · rintro ⟨p,_,r⟩; have xx := left_ne_zero_of_mul (r ▸ non : x*y ≠ 0)
      exact ⟨(mul_eq_zero.mp (by simpa using p.symm)).resolve_left xx,r.symm⟩
    · rintro ⟨rfl,h⟩; simp [h]
  · constructor
    · intro h; have p := h 1 (by simp) 1 (by simp); have q := h 1 (by simp) (-1) (by simp)
      have r := h (-1) (by simp) 1 (by simp); dsimp [cell] at p q r
      have ab : a*b=0 := by linarith
      have ac : a*c=0 := by linarith
      have bc : b*c=0 := by linarith
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> intros <;> simp [cell]
  · refine ⟨1/2,1/3,1/4,2/3,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,?_⟩; intro u v; dsimp [cell]; ring

end MathlibExt.InformationTheory.PairedSyndromeBlockBiases
