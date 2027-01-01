/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **One pooled tie audit measures the full change in two bracketed latent tie weights.**
Draw independently from the two positive source profiles on four labels, forget the order,
and orient the pair by a fair coin. Write $J(i,j)$ for twice its randomly oriented cell
weight; a common normalization may be absorbed into the
profiles. Two fits give the same off-diagonal weights. The odds of a label are the ratio of
its two source weights. In each fit the odds of label zero lie strictly between the odds
of the two anchors (labels two and three), whereas the odds of label one lie strictly
outside them. Within either fit, exchanging the sources does not change these conditions.
For any two positive audit weights, the absolute change in their pooled tie readout equals
the weighted sum of absolute changes in the two individual tie masses. Thus cancellation
cannot hide a tie error, even though one does not read the tie cells separately.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.5, p. 266, considers a finite-alphabet source.
Proved here: the lossless pooled tie audit under an ordinal constraint on the four odds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bracketed_tie_pool_isometry (u v U V : Fin 4 → ℝ) (p q : ℝ)
    (weights : 0 < p ∧ 0 < q) (live : ∀ i, 0 < u i ∧ 0 < v i ∧ 0 < U i ∧ 0 < V i) :
    let J := fun (x y : Fin 4 → ℝ) i j => x i*y j+y i*x j
    let K := fun (x y : Fin 4 → ℝ) i => (x i*y 2-x 2*y i)*(x i*y 3-x 3*y i)
    (K u v 0<0 ∧ 0<K u v 1) → (K U V 0<0 ∧ 0<K U V 1) →
      (∀ i j,i≠j → J u v i j=J U V i j) →
      let X := J u v 0 0-J U V 0 0; let Y := J u v 1 1-J U V 1 1
      |p*X+q*Y|=p*|X|+q*|Y| := by
  intro J K h H off X Y; obtain ⟨pp,qp⟩ := weights
  let e:=J u v 2 3
  have ep : 0<e := add_pos (mul_pos (live 2).1 (live 3).2.1) (mul_pos (live 2).2.1 (live 3).1)
  let L := fun (x y : Fin 4 → ℝ) i => J x y i i*J x y 2 3-J x y i 2*J x y i 3
  have orient x y i : L x y i= -K x y i := by dsimp only [L,J,K]; ring
  have key (x y : Fin 4 → ℝ) : L x y 0*L x y 1=
      (J x y 0 1*J x y 2 3-J x y 0 2*J x y 1 3)*
      (J x y 0 1*J x y 2 3-J x y 0 3*J x y 1 2) := by dsimp only [L,J]; ring
  have same : L u v 0*L u v 1=L U V 0*L U V 1 := by
    rw [key,key,off 0 1 (by decide),off 2 3 (by decide),off 0 2 (by decide),off 1 3 (by decide),
      off 0 3 (by decide),off 1 2 (by decide)]
  have dx : L u v 0-L U V 0=e*X := by
    dsimp only [L,X,e]; rw [off 2 3 (by decide),off 0 2 (by decide),off 0 3 (by decide)]; ring
  have dy : L u v 1-L U V 1=e*Y := by
    dsimp only [L,Y,e]; rw [off 2 3 (by decide),off 1 2 (by decide),off 1 3 (by decide)]; ring
  have eq : (-L u v 1)*X=L U V 0*Y := by
    apply mul_left_cancel₀ ep.ne'; linear_combination -same+(L u v 1)*dx+(L U V 0)*dy
  have left : 0< -L u v 1 := by rw [orient,neg_neg]; exact h.2
  have right : 0<L U V 0 := by rw [orient]; exact neg_pos.mpr H.1
  by_cases pos : 0≤X
  · have py : 0≤Y := nonneg_of_mul_nonneg_right (eq ▸ mul_nonneg left.le pos) right
    rw [abs_of_nonneg pos,abs_of_nonneg py,abs_of_nonneg (add_nonneg (mul_nonneg pp.le pos)
      (mul_nonneg qp.le py))]
  · have nx : X≤0 := le_of_not_ge pos
    have ny : Y≤0 :=
      nonpos_of_mul_nonpos_right (eq ▸ mul_nonpos_of_nonneg_of_nonpos left.le nx) right
    rw [abs_of_nonpos nx,abs_of_nonpos ny,abs_of_nonpos (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos pp.le nx) (mul_nonpos_of_nonneg_of_nonpos qp.le ny))]; ring

end InformationTheory
