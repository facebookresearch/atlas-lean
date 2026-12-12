/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

private abbrev Edge := Fin 4 × Fin 4
private def matching (a b c d : Fin 4) : Finset Edge :=
  {(min a b,max a b),(min c d,max c d)}
private def leftPairs (π : Equiv.Perm (Fin 4)) := matching (π 0) (π 1) (π 2) (π 3)
private def rightPairs (π : Equiv.Perm (Fin 4)) := matching (π 0) (π 2) (π 1) (π 3)
private def partitions : Fin 3 → Finset Edge :=
  ![matching 0 1 2 3,matching 0 2 1 3,matching 0 3 1 2]
private lemma classify (π : Equiv.Perm (Fin 4)) : ∃ i j : Fin 3,
    i≠j ∧ leftPairs π=partitions i ∧ rightPairs π=partitions j := by
  exact (by decide : ∀ π : Equiv.Perm (Fin 4), ∃ i j : Fin 3,
    i≠j ∧ leftPairs π=partitions i ∧ rightPairs π=partitions j) π

/-- **Optimal assignment of four ordered scalar levels to two binary descriptions.**
The four levels are equiprobable and both bits together identify the source. Exactly one
bit is received; the first is received with probability $w\ge1/2$. A label assignment is
any permutation of the four bit patterns, and the side decoders may use arbitrary real
reconstructions. The minimum squared error is one eighth of the $w,1-w$ weighted sum of
the squared within-pair gaps for the adjacent and interlaced partitions, respectively.
The natural binary order with midpoint reconstructions attains it. Repeated levels and
equal description weights are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1, pp. 477–481 (scalar quantization).
Proved here: the two-description assignment and its exact side distortion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_description_four_levels (a b c d w : ℝ) (ab : a ≤ b) (bc : b ≤ c)
    (cd : c ≤ d) (hw : w ∈ Set.Icc (1 / 2 : ℝ) 1) :
    let X : Fin 4 → ℝ := ![a,b,c,d]
    let pairs := fun i j k l : Fin 4 =>
      ({(min i j,max i j),(min k l,max k l)} : Finset (Fin 4 × Fin 4))
    let E := fun (P : Finset (Fin 4 × Fin 4)) (f : Fin 4 × Fin 4 → ℝ) =>
      (∑ e ∈ P, ((X e.1-f e)^2+(X e.2-f e)^2))/4
    let R := fun (π : Equiv.Perm (Fin 4)) f g => w*E (pairs (π 0) (π 1) (π 2) (π 3)) f+
      (1-w)*E (pairs (π 0) (π 2) (π 1) (π 3)) g
    let m := fun e : Fin 4 × Fin 4 => (X e.1+X e.2)/2
    let V := (w*((a-b)^2+(c-d)^2)+(1-w)*((a-c)^2+(b-d)^2))/8
    R (Equiv.refl _) m m=V ∧ IsLeast {z | ∃ π f g, R π f g=z} V := by
  intro X pairs E R m V
  let D := fun (S : Finset Edge) => ∑ e ∈ S,(X e.1-X e.2)^2
  have opt S (f : Edge → ℝ) : D S/8 ≤ E S f ∧ E S m=D S/8 := by
    have eq (g : Edge → ℝ) : E S g=D S/8+(∑ e ∈ S,(g e-m e)^2)/2 := by
      dsimp only [D,E]; rw [sum_div,sum_div,sum_div,←sum_add_distrib]
      apply sum_congr rfl; intro e _; dsimp [m]; ring
    rw [eq f,eq m]; simp only [sub_self,zero_pow (by decide : 2≠0),sum_const_zero,zero_div,add_zero]
    exact ⟨le_add_of_nonneg_right (by positivity),True.intro⟩
  let v : Fin 3 → ℝ := ![(a-b)^2+(c-d)^2,(a-c)^2+(b-d)^2,(a-d)^2+(b-c)^2]
  have lookup i : D (partitions i)=v i := by
    fin_cases i <;> norm_num [D,partitions,matching,X,v,min_def,max_def]
  have h01 : v 0 ≤ v 1 := by
    dsimp [v]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr (ab.trans (bc.trans cd)))]
  have h12 : v 1 ≤ v 2 := by
    dsimp [v]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)]
  have wpos : 0 ≤ w := by linarith only [hw.1]
  have vbest (i j : Fin 3) (ne : i≠j) : w*v 0+(1-w)*v 1 ≤ w*v i+(1-w)*v j := by
    have swap : w*v 0+(1-w)*v 1 ≤ w*v 1+(1-w)*v 0 := by
      nlinarith only [mul_nonneg (show 0 ≤ 2*w-1 by linarith only [hw.1]) (sub_nonneg.mpr h01)]
    have r1 := mul_le_mul_of_nonneg_left h12 (sub_nonneg.mpr hw.2)
    have l1 := mul_le_mul_of_nonneg_left h12 wpos
    have r0 := mul_le_mul_of_nonneg_left h01 (sub_nonneg.mpr hw.2)
    have l0 := mul_le_mul_of_nonneg_left h01 wpos
    have all (h : Fin 3) : h=0 ∨ h=1 ∨ h=2 := by omega
    rcases all i with rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | linarith only [swap,r1,l1,r0,l0]
  have natural : R (Equiv.refl _) m m=V := by
    change w*E (partitions 0) m+(1-w)*E (partitions 1) m=V
    rw [(opt _ m).2,(opt _ m).2,lookup,lookup]; dsimp only [v,V]; simp; ring
  refine ⟨natural,⟨⟨_,_,_,natural⟩,?_⟩⟩; rintro _ ⟨π,f,g,rfl⟩
  obtain ⟨i,j,ne,li,rj⟩ := classify π
  change V ≤ w*E (leftPairs π) f+(1-w)*E (rightPairs π) g
  rw [li,rj]; have bound := add_le_add (mul_le_mul_of_nonneg_left (opt (partitions i) f).1 wpos)
    (mul_le_mul_of_nonneg_left (opt (partitions j) g).1 (sub_nonneg.mpr hw.2))
  apply le_trans _ bound; rw [lookup,lookup]; change (w*v 0+(1-w)*v 1)/8 ≤ _
  linarith only [vbest i j ne]

end InformationTheory
