/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

namespace InformationTheory

open Finset

/-- **One binary mixture represents every finite likelihood-ratio divergence.**
Let $P,Q$ be laws on a finite alphabet with $Q$ positive throughout. The distribution of
$P_x/Q_x$ under $Q$ is a finite mixture of two-point laws, each itself a nonnegative
likelihood ratio of mean one. The same mixture works for every real generator $f$: averaging
$f$ first over each binary law and then over the mixture gives $\sum_xQ_x f(P_x/Q_x)$.
Thus the mixture weights do not depend on which divergences are compared.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.4, proof of Claim 2 of Theorem 7.13 (Harremoës–Vajda), pp. 128–130. The
proof decomposes a finite pair of laws into binary components to compare two divergences. For
positive reference weights, this formalization constructs a common mixture explicitly and proves
its identity for every real function of the likelihood ratio.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_divergence_mixtures {X : Type*} [Fintype X] (P Q : X → ℝ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 < Q x) (pn : ∑ x, P x = 1) (qn : ∑ x, Q x = 1) :
    ∃ (w b l u : Option (X × X) → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ 1 ∧ 0 ≤ l i ∧ 0 ≤ u i ∧ b i*l i+(1-b i)*u i = 1) ∧
      ∀ f : ℝ → ℝ, ∑ x, Q x*f (P x/Q x) = ∑ i, w i*(b i*f (l i)+(1-b i)*f (u i)) := by
  classical
  let r := fun i => P i/Q i
  let L := fun i => if r i<1 then Q i else 0
  let U := fun i => if 1<r i then Q i else 0
  let E := fun i => if r i=1 then Q i else 0
  let a := fun i => L i*(1-r i); let c := fun i => U i*(r i-1)
  let S := ∑ i, a i
  have r0 i : 0 ≤ r i := div_nonneg (hp i) (hq i).le
  have l0 i : 0 ≤ L i := by dsimp [L]; split <;> simp [(hq i).le]
  have u0 i : 0 ≤ U i := by dsimp [U]; split <;> simp [(hq i).le]
  have e0 i : 0 ≤ E i := by dsimp [E]; split <;> simp [(hq i).le]
  have a0 i : 0 ≤ a i := by dsimp [a,L]; split <;> rename_i h <;> simp [*,le_of_lt]
  have c0 i : 0 ≤ c i := by dsimp [c,U]; split <;> rename_i h <;> simp [*,le_of_lt]
  have point i : a i-c i = Q i-P i := by
    have eq : Q i*r i=P i := mul_div_cancel₀ _ (hq i).ne'
    rcases lt_trichotomy (r i) 1 with h|h|h
    · simp [a,c,L,U,h,not_lt.mpr h.le]; nlinarith [eq]
    · rw [h,mul_one] at eq; simp [a,c,L,U,h,eq]
    · simp [a,c,L,U,h,not_lt.mpr h.le]; nlinarith [eq]
  have cs : ∑ i, c i = S := by
    have h := sum_congr (s₁ := univ) rfl fun i _ => point i
    rw [sum_sub_distrib,sum_sub_distrib,qn,pn] at h; dsimp [S]; linarith
  by_cases z : S=0
  · have aa i := (sum_eq_zero_iff_of_nonneg (fun j _ => a0 j)).mp z i (mem_univ _)
    have cc i := (sum_eq_zero_iff_of_nonneg (fun j _ => c0 j)).mp (cs.trans z) i (mem_univ _)
    have same i : P i/Q i=1 := by rw [div_eq_one_iff_eq (hq i).ne']; linarith [point i,aa i,cc i]
    refine ⟨fun i => if i=none then 1 else 0,fun _ => 1,fun _ => 1,fun _ => 1,?_,by simp,by simp,?_⟩
    · intro i; by_cases h : i=none <;> simp [h]
    · intro f; simp_rw [same,← sum_mul,qn]; simp
  have s0 : 0<S := lt_of_le_of_ne (sum_nonneg fun i _ => a0 i) (Ne.symm z)
  let A := fun i j => L i*c j/S
  let B := fun i j => U j*a i/S
  let w := fun i j => A i j+B i j
  let b := fun i j => A i j/w i j
  let l := fun i j => if w i j=0 then 1 else r i
  let u := fun i j => if w i j=0 then 1 else r j
  have A0 i j : 0 ≤ A i j := div_nonneg (mul_nonneg (l0 _) (c0 _)) s0.le
  have B0 i j : 0 ≤ B i j := div_nonneg (mul_nonneg (u0 _) (a0 _)) s0.le
  have w0 i j : 0 ≤ w i j := add_nonneg (A0 _ _) (B0 _ _)
  have balance i j : A i j*(1-r i)=B i j*(r j-1) := by dsimp [A,B,a,c]; ring
  have ok i j : 0 ≤ b i j ∧ b i j ≤ 1 ∧ 0 ≤ l i j ∧ 0 ≤ u i j ∧ b i j*l i j+(1-b i j)*u i j=1 := by
    by_cases zero : w i j=0
    · simp [b,l,u,zero]
    · have pos := lt_of_le_of_ne (w0 i j) (Ne.symm zero)
      refine ⟨div_nonneg (A0 _ _) pos.le,(div_le_one pos).mpr (le_add_of_nonneg_right (B0 _ _)),
        by simp [l,zero,r0],by simp [u,zero,r0],?_⟩
      simp only [l,u,b,zero,ite_false]; field_simp [zero]; dsimp only [w]; nlinarith [balance i j]
  have Arow i : ∑ j, A i j=L i := by
    dsimp only [A]; rw [← sum_div,← mul_sum,cs,mul_div_cancel_right₀ _ z]
  have Bcol j : ∑ i, B i j=U j := by
    dsimp only [B]; rw [← sum_div,← mul_sum,mul_div_cancel_right₀ _ z]
  have atom i j (f : ℝ → ℝ) : w i j*(b i j*f (l i j)+(1-b i j)*f (u i j)) =
      A i j*f (r i)+B i j*f (r j) := by
    by_cases h : w i j=0
    · have eq : A i j+B i j=0 := h; have x : A i j=0 := by linarith [A0 i j,B0 i j]
      have y : B i j=0 := by linarith
      simp [h,x,y]
    · simp only [l,u,b,h,ite_false]; field_simp [h]; dsimp only [w]; ring
  let W := fun k : Option (X×X) => k.elim (∑ i, E i) (fun ij => w ij.1 ij.2)
  let lift := fun (g : X → X → ℝ) (k : Option (X×X)) => k.elim 1 (fun ij => g ij.1 ij.2)
  have rep (f : ℝ → ℝ) :
      ∑ k, W k*(lift b k*f (lift l k)+(1-lift b k)*f (lift u k)) = ∑ i, Q i*f (r i) := by
    rw [Fintype.sum_option,Fintype.sum_prod_type]; dsimp only [W,lift,Option.elim]
    simp_rw [atom,sum_add_distrib]
    simp only [sub_self,zero_mul,add_zero,one_mul]; rw [sum_comm (f := fun i j => B i j*f (r j))]
    simp_rw [← sum_mul,Arow,Bcol]
    rw [sum_mul,← sum_add_distrib,← sum_add_distrib]; apply sum_congr rfl; intro i _
    rcases lt_trichotomy (r i) 1 with h|h|h
    · simp [E,L,U,h,h.ne,not_lt.mpr h.le]
    · simp [E,L,U,h]
    · simp [E,L,U,h,h.ne',not_lt.mpr h.le]
  refine ⟨W,lift b,lift l,lift u,?_,?_,?_,fun f => (rep f).symm⟩
  · intro k; cases k with | none => exact sum_nonneg fun i _ => e0 i | some ij => exact w0 _ _
  · simpa [qn] using rep (fun _ => 1)
  · intro k; cases k with | none => simp [lift] | some ij => exact ok _ _

end InformationTheory
