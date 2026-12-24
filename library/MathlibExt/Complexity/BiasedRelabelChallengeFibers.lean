/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # What a relabeling challenge reveals under nonuniform relabelings -/

@[expose] public section
namespace RelabelChallenge

/-- **Count weighted relabelings giving a particular observed object.**
Take a finite group action and nonnegative integer weights on group elements. For graphs,
the action can be vertex relabeling and the object the labeled graph. Integer weights
permit multiplicities in the relabeling source without assuming uniformity.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.3, graph nonisomorphism challenge, pp. 150–151,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This replaces the textbook verifier's
uniform relabeling by a weighted finite table. -/
def mass {G X : Type*} [Group G] [Fintype G] [MulAction G X] [DecidableEq X]
    (w : G → Nat) (x y : X) := ∑ g, if g • x=y then w g else 0

/-- **Optimal side-guessing score in a weighted relabeling challenge.**
Let the two starting objects be $x$ and $h\cdot x$, and score a guessing rule by the weighted
number of relabelings on which it names the correct side, counting both sides once. Some rule
attains the largest score, and twice that score equals twice the total weight plus the sum over
observations of the distance between the two fiber weights. The fiber weights of $h\cdot x$ are
those of $x$ under the right-translated weights $g \mapsto w(gh^{-1})$. If the orbit map of $x$
is injective, the two fiber weights agree at every observation exactly when $w(g) = w(gh^{-1})$
for every $g$. Counts are unnormalized.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.3, graph nonisomorphism challenge, pp. 150–151,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source's graph nonisomorphism
challenge has uniform relabelings. The exact weighted-fiber test and the injective-orbit
converse here concern arbitrary finite actions. -/
theorem distinguish {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X] [DecidableEq X]
    (w : G → Nat) (x : X) (h : G) :
    let A := mass w x; let B := mass w (h • x)
    let score := fun (guess : X → Bool) => ∑ y, if guess y then B y else A y
    (∃ best, (∀ guess, score guess≤score best) ∧
      2*score best=2*(∑ g,w g)+∑ y,Nat.dist (A y) (B y)) ∧
    (∀ y, B y=mass (fun g => w (g*h⁻¹)) x y) ∧
    (Function.Injective (fun g : G => g • x) → ((∀ y,A y=B y) ↔ ∀ g,w g=w (g*h⁻¹))) := by
  classical
  intro A B score
  have total (v : X) : (∑ y,mass w v y)=∑ g,w g := by
    unfold mass; rw [Finset.sum_comm]; simp
  have translate (y : X) : B y=mass (fun g => w (g*h⁻¹)) x y := by
    dsimp [B,mass]; simp only [←mul_smul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => by simp)
  have atom (v : G → Nat) (g : G) (inj : Function.Injective (fun j : G => j • x)) :
      mass v x (g • x)=v g := by simp [mass,inj.eq_iff]
  refine ⟨?_,translate,fun inj => ⟨?_,?_⟩⟩
  · let best := fun y => decide (A y ≤ B y)
    have opt : score best=∑ y,max (A y) (B y) := by simp [score,best,max_def]
    refine ⟨best,fun guess => ?_,?_⟩
    · rw [opt]; apply Finset.sum_le_sum; intro y _; split <;> simp
    · have eq (y : X) : 2*max (A y) (B y)=A y+B y+Nat.dist (A y) (B y) := by
        simp [Nat.dist]; omega
      rw [opt,Finset.mul_sum]; simp_rw [eq]; rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        show (∑ y,A y)=_ from total x,show (∑ y,B y)=_ from total (h • x)]; omega
  · intro same g; have z := same (g • x); rw [translate,show A (g • x)=_ from atom w g inj,
      atom _ g inj] at z; exact z
  · intro same y; rw [translate]; simp [A,←same]

end RelabelChallenge
