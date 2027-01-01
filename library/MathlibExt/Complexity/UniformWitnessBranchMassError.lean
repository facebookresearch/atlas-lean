/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

/-! # Local bias and global mass error in a binary witness tree -/

@[expose] public section
namespace BranchMass

open BinaryTree (numLeaves)

/-! **A binary witness tree stores a rational parameter $p$ at each fork.**
For `Valid` trees the left and right branch probabilities are $p$ and $1-p$. Leaves are
positional witnesses and carry no additional weights. A one-leaf tree has no branch parameter.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text discusses choosing branches of
a witness search. We use `BinaryTree ℚ`, with a rational parameter at each node. -/

/-- **A valid choice tree has every left probability between zero and one inclusive.**
Thus, for nonnegative incoming mass, edge masses are nonnegative and their sum equals the
incoming mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random choices in
probabilistic computation. Defined here. -/
def Valid : BinaryTree ℚ → Prop
  | .nil => True | .node p l r => 0≤p ∧ p≤1 ∧ Valid l ∧ Valid r

/-! **The number of witnesses counts leaf occurrences, not distinct labels.**
Each subtree has at least one witness.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source presents the witness-search
setting. The witness count is `BinaryTree.numLeaves`. -/

/-- **With incoming mass $w$, the loss sums the absolute deviations from one unit at each leaf.**
For a valid tree at root mass equal to the leaf count, dividing this loss by that count gives the
sum of absolute probability errors relative to the uniform law on positional witnesses.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes randomized choices
during a computation. Defined here. -/
def loss : BinaryTree ℚ → ℚ → ℚ
  | .nil,w => |w-1| | .node p l r,w => loss l (w*p)+loss r (w*(1-p))

/-- **The local error budget measures the discrepancy at each fork under uniform visitation.**
A fork with $N$ descendant leaves and $L$ on the left contributes $2|Np-L|$. Dividing the
total by the root leaf count weights its bias error by twice its uniform visitation probability.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the random-choice
setting. Defined here. -/
def budget : BinaryTree ℚ → ℚ
  | .nil => 0 | .node p l r => 2*|((numLeaves l+numLeaves r:Nat):ℚ)*p-numLeaves l|+budget l+budget r

/-- **A valid tree routes uniformly exactly at the subtree-size biases, with a global error bound.**
For any incoming mass the error dominates the discrepancy in total mass and exceeds that
discrepancy by at most the local error budget. At the natural root mass, zero loss is
equivalent to zero budget, so every fork must allocate the uniform masses of its children.
There is no assumption that a tree or its branch counts can be computed efficiently.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source motivates the witness and
random-choice models. Proved here. -/
theorem routing (t : BinaryTree ℚ) (h : Valid t) (w : ℚ) :
    |w-numLeaves t|≤loss t w ∧ loss t w≤|w-numLeaves t|+budget t ∧
    (loss t w=0 ↔ w=numLeaves t ∧ budget t=0) := by
  induction t generalizing w with
  | nil => simp [numLeaves,loss,budget,sub_eq_zero]
  | node p l r il ir =>
    obtain ⟨nn,le,vl,vr⟩ := h; let L : ℚ := numLeaves l; let R : ℚ := numLeaves r; let N := L+R
    have qn : 0≤1-p := by linarith
    obtain ⟨ll,ul,zl⟩ := il vl (w*p); obtain ⟨lr,ur,zr⟩ := ir vr (w*(1-p))
    have total : (w*p-L)+(w*(1-p)-R)=w-N := by dsimp [N]; ring
    have lower := abs_add_le (w*p-L) (w*(1-p)-R); rw [total] at lower
    have bend : |N*(1-p)-R|=|N*p-L| := by rw [show N*(1-p)-R= -(N*p-L) by dsimp [N]; ring,abs_neg]
    have left := abs_add_le ((w-N)*p) (N*p-L)
    have right := abs_add_le ((w-N)*(1-p)) (N*(1-p)-R)
    rw [show (w-N)*p+(N*p-L)=w*p-L by ring,abs_mul,abs_of_nonneg nn] at left
    rw [show (w-N)*(1-p)+(N*(1-p)-R)=w*(1-p)-R by ring,abs_mul,abs_of_nonneg qn,bend] at right
    simp only [numLeaves,loss,budget,Nat.cast_add]; change |w-N|≤_ ∧ _≤|w-N|+_ ∧ (_ ↔ w=N ∧ _)
    change |w*p-L|≤_ at ll; change |w*(1-p)-R|≤_ at lr
    change _≤|w*p-L|+_ at ul; change _≤|w*(1-p)-R|+_ at ur
    refine ⟨by linarith,by nlinarith,?_⟩; constructor
    · intro z; have l0 := abs_nonneg (w*p-L); have r0 := abs_nonneg (w*(1-p)-R)
      have e1 : loss l (w*p)=0 := by linarith
      have e2 : loss r (w*(1-p))=0 := by linarith
      obtain ⟨a,b⟩ := zl.mp e1; obtain ⟨c,d⟩ := zr.mp e2
      change w*p=L at a; change w*(1-p)=R at c
      have wn : w=N := by dsimp [N]; linarith
      refine ⟨wn,?_⟩; change 2*|N*p-L|+budget l+budget r=0; rw [←wn,a,sub_self,abs_zero,b,d]; ring
    · rintro ⟨wn,b⟩; change 2*|N*p-L|+budget l+budget r=0 at b
      have a := abs_nonneg (w-N); have z : |w-N|=0 := by simp [wn]
      have low : 0≤loss l (w*p)+loss r (w*(1-p)) := by
        linarith [abs_nonneg (w*p-L),abs_nonneg (w*(1-p)-R)]
      nlinarith

/-- **Uniform branch biases assign the ratio of left leaves to all descendant leaves.**
This replaces the original biases while preserving all forks and leaf positions. The
two child sizes in a denominator have positive sum.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies witness search and
random choices. Defined here. -/
def uniform : BinaryTree ℚ → BinaryTree ℚ
  | .nil => .nil
  | .node _ l r => .node ((numLeaves l:ℚ)/(numLeaves l+numLeaves r)) (uniform l) (uniform r)

/-- **On a fixed tree the uniform replacement is valid and is the unique exact choice of biases.**
With one unit of initial mass per leaf, the replacement incurs zero leaf error. A valid
original table already has zero error precisely when the replacement leaves it unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §2.5, decision versus search, pp. 55–56; §7.1, random choices, pp. 116–117,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text motivates witness search and
probabilistic choice. Proved here. -/
theorem exactBias (t : BinaryTree ℚ) : numLeaves (uniform t)=numLeaves t ∧ Valid (uniform t) ∧
    loss (uniform t) (numLeaves t)=0 ∧ (Valid t → (loss t (numLeaves t)=0 ↔ t=uniform t)) := by
  have positive (u : BinaryTree ℚ) : 0 < (numLeaves u : ℚ) := by
    exact_mod_cast BinaryTree.numLeaves_pos u
  have nonneg (u : BinaryTree ℚ) : 0≤budget u := by
    induction u with | nil => simp [budget] | node p l r il ir => simp only [budget]; positivity
  have cert (u : BinaryTree ℚ) : numLeaves (uniform u)=numLeaves u ∧
      Valid (uniform u) ∧ budget (uniform u)=0 ∧
      (budget u=0 ↔ u=uniform u) := by
    induction u with
    | nil => simp [uniform,numLeaves,Valid,budget]
    | node p l r il ir =>
      obtain ⟨sl,vl,bl,el⟩ := il; obtain ⟨sr,vr,br,er⟩ := ir
      have pos : 0<(numLeaves l:ℚ)+numLeaves r := add_pos (positive l) (positive r)
      have div : ((numLeaves l:ℚ)+numLeaves r) *
          ((numLeaves l:ℚ)/(numLeaves l+numLeaves r)) = numLeaves l := by field_simp
      simp only [uniform,numLeaves,Valid,budget,sl,sr,Nat.cast_add,bl,br,div,sub_self,abs_zero,
        mul_zero,add_zero,BinaryTree.node.injEq]
      refine ⟨trivial,⟨div_nonneg (positive l).le pos.le,
        (div_le_one pos).2 (by linarith [positive r]),
        vl,vr⟩,trivial,?_⟩
      constructor
      · intro eq; have a := abs_nonneg (((numLeaves l:ℚ)+numLeaves r)*p-numLeaves l)
        have z : |((numLeaves l:ℚ)+numLeaves r)*p-numLeaves l|=0 := by linarith [nonneg l,nonneg r]
        refine ⟨(eq_div_iff pos.ne').2 ?_,
          el.mp (by linarith [nonneg l,nonneg r]),er.mp (by linarith [nonneg l,nonneg r])⟩
        rw [abs_eq_zero,sub_eq_zero] at z; simpa [mul_comm] using z
      · rintro ⟨rfl,hl,hr⟩; rw [div,sub_self,abs_zero,el.mpr hl,er.mpr hr]; ring
  obtain ⟨sz,val,b,eq⟩ := cert t
  refine ⟨sz,val,((routing _ val _).2.2).2 ⟨by rw [sz],b⟩,?_⟩
  intro h; rw [(routing _ h _).2.2]; simpa using eq

end BranchMass
