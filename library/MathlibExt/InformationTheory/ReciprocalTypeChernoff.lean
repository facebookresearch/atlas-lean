/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.InformationTheory.ChernoffInformation
import MathlibExt.InformationTheory.BinaryTypeChernoffDistance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace InformationTheory

open Real Finset Set
open MathlibExt.InformationTheory (chernoffCoeff chernoffInformation)

/-- **Half tilt minimizes Chernoff overlap for binary words of equal composition.**
Fix two binary words on a finite set of positions with the same number of ones. Pass either
through the same memoryless channel, given by two rows of positive numbers on a finite
nonempty alphabet, each summing to $1$. Then the resulting word laws $P,Q$ each sum to $1$,
and the Chernoff coefficient $Z(t)=\sum_y P(y)^tQ(y)^{1-t}$ (`chernoffCoeff`) satisfies
$Z(t)=Z(1-t)$ for every real $t$. Let $B$ be the sum over coordinates of the negative log
row affinities, where an affinity is the sum of square roots of products of the two row
masses. Then $-\log Z(1/2)=B$, $B$ is the maximum of $-\log Z$ on $[0,1]$, and the Chernoff
information of $P$ and $Q$ in nats (`chernoffInformation`) equals $B$.

Source: [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (Remark 16.2 and
(16.3), pp. 315–316)][polyanskiy2024itbook]: the remark gives the output laws as products of the
channel rows, the invariance under $t\leftrightarrow 1-t$, the optimality of $t=1/2$ and the value
as the sum of the coordinate Bhattacharyya distances. The factorization of the word coefficient
into the coordinate coefficients is the tensorization of Rényi divergence in
[Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (§7.12, (7.79),
p. 145)][polyanskiy2024itbook] (not read; unverified). Positive rows are an added hypothesis:
the remark allows zero transition probabilities. -/
public theorem reciprocal_type_chernoff {J Y : Type*} [Fintype J] [DecidableEq J]
    [Fintype Y] [Nonempty Y]
    (a b : J → Bool) (W : Bool → Y → ℝ) (wp : ∀ i y, 0 < W i y) (wn : ∀ i, ∑ y, W i y = 1)
    (same : (∑ i, if a i then (1 : ℝ) else 0) = ∑ i, if b i then 1 else 0) :
    let P := fun z : J → Y => ∏ i, W (a i) (z i)
    let Q := fun z : J → Y => ∏ i, W (b i) (z i)
    let Z := chernoffCoeff P Q
    let B := -∑ i, log (∑ y, √(W (a i) y * W (b i) y))
    (∑ z, P z) = 1 ∧ (∑ z, Q z) = 1 ∧ (∀ t, Z t = Z (1 - t)) ∧
      -log (Z (1 / 2)) = B ∧ IsGreatest ((fun t => -log (Z t)) '' Icc 0 1) B ∧
      chernoffInformation P Q = B := by
  classical
  intro P Q Z B
  let k := fun (t : ℝ) i j => ∑ y, W i y^t*W j y^(1-t)
  have kp t i j : 0<k t i j := sum_pos (fun y _ =>
    mul_pos (rpow_pos_of_pos (wp _ _) _) (rpow_pos_of_pos (wp _ _) _)) univ_nonempty
  have prod (w : J → Y → ℝ) (w0 : ∀ i y,0<w i y) (z : J → Y) (t : ℝ) :
      (∏ i,w i (z i))^t = ∏ i,w i (z i)^t := by
    generalize (univ : Finset J) = S; induction S using Finset.induction_on with
    | empty => simp
    | @insert j S h ih => rw [prod_insert h,prod_insert h,
        mul_rpow (w0 _ _).le (prod_nonneg fun i _ => (w0 i _).le),ih]
  have factor t : Z t=∏ i,k t (a i) (b i) := by
    dsimp only [Z,P,Q,chernoffCoeff]; simp_rw [prod (fun i => W (a i)) (fun _ _ => wp _ _),
      prod (fun i => W (b i)) (fun _ _ => wp _ _),← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y => W (a i) y^t*W (b i) y^(1-t))).symm
  have lz t : log (Z t)=∑ i,log (k t (a i) (b i)) := by
    rw [factor,log_prod (fun i _ => (kp _ _ _).ne')]
  have zp t : 0<Z t := by rw [factor]; exact prod_pos fun i _ => kp _ _ _
  have flip t i j : k (1-t) i j=k t j i := by
    dsimp [k]; simp only [sub_sub_cancel]; apply sum_congr rfl; intro y _; ring
  have sym t : Z t=Z (1-t) := by
    apply (log_injOn_pos (zp _) (zp _)); rw [lz,lz]; simp_rw [flip]
    let c := log (k t false true)-log (k t true false)
    have row (i j : Bool) : log (k t i j)-log (k t j i)=
        ((if j then (1:ℝ) else 0)-(if i then 1 else 0))*c := by cases i <;> cases j <;> simp [c]
    apply sub_eq_zero.mp; rw [← sum_sub_distrib]
    simp_rw [row,← sum_mul,sum_sub_distrib,same,sub_self,zero_mul]
  -- The value and the lower bound come from `binary_type_chernoff_distance`, after
  -- reindexing the positions by `Fin n`.
  let e := Fintype.equivFin J
  let u := fun j => a (e.symm j)
  let v := fun j => b (e.symm j)
  have cnt (c : J → Bool) :
      (univ.filter fun j => c (e.symm j) = true).card = (univ.filter fun i => c i = true).card :=
    Finset.card_equiv e.symm (fun j => by simp)
  have eq : (univ.filter fun j => u j = true).card = (univ.filter fun j => v j = true).card := by
    have h := same; simp only [sum_boole, Nat.cast_inj] at h
    exact (cnt a).trans (h.trans (cnt b).symm)
  have hb := binary_type_chernoff_distance W wp wn u v eq
  dsimp only at hb
  obtain ⟨h1, h2⟩ := hb
  have reidx t : Z t = chernoffCoeff (fun y : Fin (Fintype.card J) → Y => ∏ i, W (u i) (y i))
      (fun y => ∏ i, W (v i) (y i)) t := by
    dsimp only [Z, P, Q, chernoffCoeff]
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Y)) _ _ fun z => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, u, v]
    rw [e.symm.prod_comp (fun i => W (a i) (z i)), e.symm.prod_comp (fun i => W (b i) (z i))]
  let Bb := ∑ y, √(W false y * W true y)
  have aff (x x' : Bool) : ∑ y, √(W x y * W x' y) = if x = x' then 1 else Bb := by
    cases x <;> cases x' <;> simp [Bb, sqrt_mul_self (wp _ _).le, wn, mul_comm]
  have affp i : 0 < ∑ y, √(W (a i) y * W (b i) y) :=
    sum_pos (fun y _ => sqrt_pos.mpr (mul_pos (wp _ _) (wp _ _))) univ_nonempty
  have val : -log (Z (1 / 2)) = B := by
    rw [reidx, h1]
    have hprod : (∏ i, ∑ y, √(W (a i) y * W (b i) y)) =
        Bb ^ (univ.filter fun j => u j ≠ v j).card := by
      rw [← e.symm.prod_comp (fun i => ∑ y, √(W (a i) y * W (b i) y))]
      simp only [aff, prod_ite, prod_const_one, one_mul, prod_const, u, v]
    dsimp only [B]; rw [← log_prod (fun i _ => (affp i).ne'), hprod]
  have bound t : Z (1 / 2) ≤ Z t := by rw [reidx, reidx, h1]; exact h2 t
  have norm (c : J → Bool) : (∑ z : J → Y,∏ i,W (c i) (z i))=1 := by
    rw [← Fintype.prod_sum]; simp [wn]
  have ci : chernoffInformation P Q = B := by
    have hinf : (⨅ τ : Icc (0 : ℝ) 1, log (Z τ)) = log (Z (1/2)) := by
      apply le_antisymm
      · exact ciInf_le ⟨log (Z (1/2)), by
          rintro _ ⟨τ, rfl⟩; exact log_le_log (zp _) (bound τ)⟩
          (⟨1/2, by constructor <;> norm_num⟩ : Icc (0 : ℝ) 1)
      · exact le_ciInf fun τ => log_le_log (zp _) (bound τ)
    rw [← val]; exact congrArg Neg.neg hinf
  refine ⟨norm a,norm b,sym,val,⟨⟨1/2,by constructor <;> norm_num,val⟩,?_⟩,ci⟩
  rintro _ ⟨t,_,rfl⟩; rw [← val]; exact neg_le_neg (log_le_log (zp _) (bound t))

end InformationTheory
