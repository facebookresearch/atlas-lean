/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Even-step kernels measure collisions of walk endpoints -/

@[expose] public section
namespace WalkCollision

/-- **Pair two endpoint profiles by summing the products of their masses.** The kernel is a square
matrix with rational entries. For the rows of a stochastic transition power, this is the probability
that independent walks started at the indicated vertices end at the same vertex. Symmetry is not
needed for this definition, and the algebra also makes sense for unnormalized rational kernels.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.A.1, random-walk transition powers, p. 135,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This pairs distributions obtained by
iterating the walk matrix in the text. -/
def overlap {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℚ) (t : Nat) (i j : V) :=
  ∑ k, (P^t) i k * (P^t) j k

/-- **Even-time return and crossing entries determine whether two endpoint profiles agree.** On a
finite vertex set, at time $2t$ an entry of a symmetric rational kernel equals the overlap of the
two time-$t$ rows. The sum of the two diagonal entries less twice the crossing entry is a sum of
squares, hence is nonnegative. Equality holds exactly when every endpoint receives identical mass
from the two starts. This applies also at time zero and does not require a spectral gap.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.A.1, random-walk transition powers, p. 135,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The section identifies transition
powers with walk distributions on a regular undirected graph. The collision identity and
equality criterion here follow by multiplication. -/
theorem certificate {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℚ) (s : P.IsSymm)
    (t : Nat) (i j : V) :
    let K := P^(2*t)
    let gap := K i i+K j j-2*K i j
    K i j=overlap P t i j ∧ gap=(∑ k, ((P^t) i k-(P^t) j k)^2) ∧
      0 ≤ gap ∧ (gap=0 ↔ ∀ k, (P^t) i k=(P^t) j k) := by
  intro K gap
  have cross (a b : V) : K a b=overlap P t a b := by
    dsimp [K,overlap]; rw [two_mul,pow_add,Matrix.mul_apply]; apply Finset.sum_congr rfl
    intro k _; rw [(s.pow t).apply b k]
  have sep : gap=∑ k, ((P^t) i k-(P^t) j k)^2 := by
    dsimp [gap]; rw [cross,cross,cross]; unfold overlap
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [sep]; refine ⟨cross ..,rfl,Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

end WalkCollision
