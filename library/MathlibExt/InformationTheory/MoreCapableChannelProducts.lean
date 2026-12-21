/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod

namespace InformationTheory

open Finset Real
universe u

private noncomputable def info {X Y : Type u} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) (p : X → ℝ) :=
  (∑ y, negMulLog (∑ x, p x * W x y)) - ∑ x, p x * ∑ y, negMulLog (W x y)

private def par {X B Y Z : Type u} (K : X → Y → ℝ) (L : B → Z → ℝ) :=
  fun (i : X × B) (j : Y × Z) => K i.1 j.1 * L i.2 j.2

private lemma homogeneous {X Y : Type u} [Fintype X] [Fintype Y] (W : X → Y → ℝ)
    (n : ∀ x, ∑ y, W x y = 1) (p : X → ℝ) (hn : ∑ x, p x = 1) (c : ℝ) :
    info W (fun x => c * p x) = c * info W p + negMulLog c := by
  have norm : (∑ y, ∑ x, p x * W x y)=1 := by rw [sum_comm]; simp_rw [← mul_sum,n,mul_one,hn]
  dsimp only [info]
  simp_rw [mul_assoc,← mul_sum,negMulLog_mul,sum_add_distrib,← sum_mul,norm,one_mul]
  rw [← mul_sum]
  ring

private lemma replaceFirst {X B Y V Z : Type u} [Fintype X] [Fintype B] [Fintype Y] [Fintype V]
    [Fintype Z] (K : X → Y → ℝ) (L : X → V → ℝ) (N : B → Z → ℝ) (kn : ∀ x, ∑ y, K x y = 1)
    (ln : ∀ x, ∑ y, L x y = 1) (nn : ∀ x, ∑ y, N x y = 1) (n0 : ∀ x y, 0 ≤ N x y)
    (p : X × B → ℝ) (p0 : ∀ i, 0 ≤ p i)
    (h : ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → ∑ x, q x = 1 → info K q ≤ info L q) :
    info (par K N) p ≤ info (par L N) p := by
  let r := fun z x => ∑ b, p (x,b)*N b z
  have r0 z x : 0 ≤ r z x := sum_nonneg fun b _ => mul_nonneg (p0 _) (n0 _ _)
  have slice z : info K (r z) ≤ info L (r z) := by
    let m := ∑ x, r z x; have m0 : 0 ≤ m := sum_nonneg fun x _ => r0 z x
    rcases m0.eq_or_lt with e|e
    · have zero x := (sum_eq_zero_iff_of_nonneg (fun x _ => r0 z x)).mp e.symm x (mem_univ _)
      simp [info,zero]
    · let q := fun x => r z x/m
      have qn : ∑ x, q x = 1 := by dsimp [q]; rw [← sum_div]; exact div_self e.ne'
      have eq : r z=fun x => m*q x := funext fun x => by dsimp [q]; field_simp
      rw [eq,homogeneous K kn q qn,homogeneous L ln q qn]
      gcongr
      exact h q (fun x => div_nonneg (r0 _ _) e.le) qn
  have splitI {Y : Type u} [Fintype Y] (A : X → Y → ℝ) (an : ∀ x, ∑ y, A x y = 1) :
      info (par A N) p = (∑ z, info A (r z)) - ∑ i, p i*∑ z, negMulLog (N i.2 z) := by
    have mix y z : (∑ i : X × B, p i*par A N i (y,z)) = ∑ x, r z x*A x y := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      dsimp only [r,par]
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      ring
    have row i : (∑ j : Y × Z, negMulLog (par A N i j)) = (∑ y, negMulLog (A i.1 y)) +
        ∑ z, negMulLog (N i.2 z) := by
      rw [Fintype.sum_prod_type]
      dsimp only [par]
      simp_rw [negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,nn,one_mul]
      rw [← sum_mul,an,one_mul]
    have cond : (∑ z, ∑ x, r z x*(∑ y, negMulLog (A x y))) = ∑ i : X × B, p i*∑ y, negMulLog
        (A i.1 y) := by
      rw [sum_comm,Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [← sum_mul]
      dsimp only [r]
      rw [sum_comm]
      simp_rw [← mul_sum,nn,mul_one]
      rw [sum_mul]
    dsimp only [info]
    rw [Fintype.sum_prod_type (f := fun j => negMulLog (∑ i, p i*par A N i j))]
    simp_rw [mix,row,mul_add]
    rw [sum_add_distrib,sum_sub_distrib,cond,sum_comm (f := fun y z => negMulLog
        (∑ x, r z x*A x y))]
    ring
  rw [splitI K kn,splitI L ln]; exact sub_le_sub_right (sum_le_sum fun z _ => slice z) _

private lemma swapInfo {X B Y Z : Type u} [Fintype X] [Fintype B] [Fintype Y] [Fintype Z]
    (A : X → Y → ℝ) (N : B → Z → ℝ) (p : X × B → ℝ) :
    info (par A N) p = info (par N A) (fun i => p i.swap) := by
  have inner j : (∑ i : B × X, p i.swap*par N A i j) = ∑ i : X × B, p i*par A N i j.swap := by
    rw [← Equiv.sum_comp (Equiv.prodComm X B)]
    dsimp [par]
    simp only [Prod.swap_swap,mul_comm (N _ _)]
  dsimp only [info]; simp_rw [inner]; congr 1
  · exact (Equiv.sum_comp (Equiv.prodComm Z Y) (fun j => negMulLog (∑ i, p i*par A N i j))).symm
  · rw [← Equiv.sum_comp (Equiv.prodComm X B) (fun i => p i.swap*∑ j, negMulLog (par N A i j))]
    apply sum_congr rfl
    intro i _
    dsimp only [Equiv.prodComm_apply,Prod.swap_swap]
    congr 1
    rw [← Equiv.sum_comp (Equiv.prodComm Y Z)]; dsimp [par]; simp only [mul_comm (A _ _)]

/-- **The more-capable comparison survives independent channel products.**
For two pairs of finite channels, assume that in each pair $V_i$ conveys at least as much
mutual information as $W_i$ for every distribution on its input alphabet. The parallel
channel $V_1\otimes V_2$ then conveys at least as much as $W_1\otimes W_2$ for every
joint input law, even a correlated one. Parallel channels sample their output coordinates
independently given the input pair. All channel rows are probability vectors, and mutual
information is output entropy minus mean row entropy, measured in nats.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.7, Proposition 33.17, pp. 647–648, for the more-capable comparison.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem more_capable_channel_products {X B Y Z V H : Type u} [Fintype X] [Fintype B]
    [Fintype Y] [Fintype Z] [Fintype V] [Fintype H] (W : X → Y → ℝ) (K : B → Z → ℝ)
    (A : X → V → ℝ) (N : B → H → ℝ) :
    let channel := fun {I O : Type u} [Fintype O] (M : I → O → ℝ) =>
      (∀ i o, 0 ≤ M i o) ∧ ∀ i, ∑ o, M i o = 1
    let J := fun {I O : Type u} [Fintype I] [Fintype O] (M : I → O → ℝ) (q : I → ℝ) =>
      (∑ o, negMulLog (∑ i, q i * M i o)) - ∑ i, q i * ∑ o, negMulLog (M i o)
    let prodK := fun {I O S T : Type u} (M : I → O → ℝ) (L : S → T → ℝ) (i : I × S)
        (o : O × T) => M i.1 o.1 * L i.2 o.2
    channel W → channel K → channel A → channel N →
      (∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → J W q ≤ J A q) →
      (∀ q, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → J K q ≤ J N q) →
      ∀ p, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → J (prodK W K) p ≤ J (prodK A N) p := by
  intro channel J prodK hw hk ha hn h₁ h₂ p hp _
  calc _ ≤ info (par A K) p := replaceFirst W A K hw.2 ha.2 hk.2 hk.1 p hp h₁
       _ = _ := swapInfo A K p
       _ ≤ info (par N A) (fun i => p i.swap) := replaceFirst K N A hk.2 hn.2 ha.2 ha.1 _
           (fun i => hp i.swap) h₂
       _ = _ := (swapInfo A N p).symm

end InformationTheory
