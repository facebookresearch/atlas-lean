/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private abbrev Face := Bool × Bool × Bool × Bool
private def edge (x y : Bool) : ℕ := if x=y then 0 else 1
private def hor (z : Face) := edge z.1 z.2.1 + edge z.2.2.1 z.2.2.2
private def ver (z : Face) := edge z.1 z.2.2.1 + edge z.2.1 z.2.2.2

/-- **Directional edge counts on uniform square faces have a joint generating polynomial.**
Let $s \ge 0$ and label the four corners $(z_1, z_2, z_3, z_4)$ of each of $s$ square faces by
bits, all $16^s$ labellings being equally likely. On each face the horizontal edges join $z_1$
to $z_2$ and $z_3$ to $z_4$, and the vertical edges join $z_1$ to $z_3$ and $z_2$ to $z_4$. Let
$A$ and $B$ be the numbers of horizontal and of vertical edges, over all faces, whose two ends
carry different bits. Then for all real $u, v$ (with $0^0 = 1$) the average of $u^A v^B$ over
the labellings is $((1+u^2+v^2+u^2v^2+4uv)/8)^s$, and for every labelling $A$ and $B$ have the
same parity.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.12, p. 62, which asks for expected single-coordinate and
total influences of a uniformly random sign table. The bivariate probability generating function
of the two directional edge counts on independently labeled square faces, and the parity
constraint, are proved here; the exercise does not state their joint law. -/
theorem joint_directional_influence_enumerator (s : ℕ) (u v : ℝ) :
    let A := fun z : Fin s → Bool × Bool × Bool × Bool => ∑ i,
      ((if (z i).1 = (z i).2.1 then 0 else 1) + (if (z i).2.2.1 = (z i).2.2.2 then 0 else 1))
    let B := fun z : Fin s → Bool × Bool × Bool × Bool => ∑ i,
      ((if (z i).1 = (z i).2.2.1 then 0 else 1) + (if (z i).2.1 = (z i).2.2.2 then 0 else 1))
    (𝔼 z, u^(A z)*v^(B z)) = ((1+u^2+v^2+u^2*v^2+4*u*v)/8)^s ∧
      ∀ z, A z % 2 = B z % 2 := by
  classical
  intro A B
  let f := fun z : Face => u^(hor z)*v^(ver z)
  have one : (∑ z : Face,f z) = 2*(1+u^2+v^2+u^2*v^2+4*u*v) := by
    simp only [Face,Fintype.sum_prod_type,Fintype.sum_bool,f,hor,ver,edge]; norm_num; ring
  have total z : u^(A z)*v^(B z) = ∏ i, f (z i) := by
    change u^(∑ i,hor (z i))*v^(∑ i,ver (z i)) = _
    rw [←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  constructor
  · simp_rw [total]
    rw [Fintype.expect_eq_sum_div_card,← Fintype.prod_sum (fun (_ : Fin s) k => f k)]
    simp only [one,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,Face,Fintype.card_prod,
      Fintype.card_bool,Nat.cast_pow]; norm_num; rw [←div_pow]; congr 1; ring
  · have parity (z : Face) : hor z % 2 = ver z % 2 := by
      obtain ⟨a,b,c,d⟩ := z; cases a <;> cases b <;> cases c <;> cases d <;> decide
    intro z; change (∑ i,hor (z i))%2 = (∑ i,ver (z i))%2
    simpa [Nat.ModEq] using Nat.ModEq.sum (s := (univ : Finset (Fin s))) (fun i _ => parity (z i))

end BooleanCube
