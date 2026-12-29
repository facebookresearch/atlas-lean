/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Module

private lemma binary (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma diffBit (a b : ZMod 2) : a ≠ b ↔ a - b = 1 := by
  rw [← sub_ne_zero]; rcases binary (a-b) with h|h <;> simp [h]

private lemma countOne {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (L : V →ₗ[ZMod 2] ZMod 2) (hne : L ≠ 0) :
    2*(univ.filter (fun x => L x=1)).card=Fintype.card V := by
  classical
  have ex : ∃ z,L z≠0 := by by_contra! h; apply hne; ext; simp [h]
  obtain ⟨z,hz⟩ := ex; have one := (binary (L z)).resolve_left hz
  have eq : (univ.filter (fun x => L x=0)).card=(univ.filter (fun x => L x=1)).card := by
    apply card_bij (fun x _ => x+z)
    · intro x h; simp only [mem_filter,mem_univ,true_and] at h ⊢; simp [h,one]
    · intro x _ y _ e; exact add_right_cancel e
    · intro x hx; refine ⟨x-z,?_,by simp⟩
      simp only [mem_filter,mem_univ,true_and] at hx ⊢; simp [hx,one]
  have all := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => L x=0)
  have split : (univ.filter (fun x => ¬L x=0))=univ.filter (fun x => L x=1) := by
    ext x; simp only [mem_filter,mem_univ,true_and]; rcases binary (L x) with h|h <;> simp [h]
  rw [split,eq,card_univ] at all; omega

/-- **The rank of a binary bilinear discrepancy gives its exact disagreement probability.**
Let $B,C$ be bilinear forms on two finite binary vector spaces. For independent uniform
$x,y$ the probability that $B(x,y)\ne C(x,y)$ is $(1-2^{-r})/2$, where $r$ is the
rank of $x\mapsto(B-C)(x,\cdot)$. Rank zero gives certainty of agreement, rank one
has error $1/4$, and every nonzero rank has error at least $1/4$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 7.18(b), p. 198, which asks for certain acceptance when the
tested form equals the rank-one form $\gamma\gamma^{\top}$ (including $\gamma = 0$) and acceptance
at most three quarters otherwise. In that matching case the discrepancy $B-C$ is zero, so it has
rank zero, even when $\gamma\gamma^{\top}$ itself has rank one. The exact error $(1-2^{-r})/2$ as a
function of the discrepancy rank, for any two bilinear forms on finite binary spaces, is derived
here; no property-testing algorithm or hardness reduction is claimed. -/
theorem binary_bilinear_mismatch_rank {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype V] [Fintype W]
    (B C : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2) :
    let D := B-C
    let r := finrank (ZMod 2) (LinearMap.range D)
    let err := (∑ x : V, ∑ y : W, if B x y≠C x y then (1:ℝ) else 0)/
      ((Fintype.card V:ℝ)*(Fintype.card W:ℝ))
    err=(1-1/(2:ℝ)^r)/2 ∧ (r=0 → err=0) ∧ (r=1 → err=1/4) ∧ (0<r → 1/4≤err) := by
  classical
  intro D r err
  have row x : (∑ y : W,if B x y≠C x y then (1:ℝ) else 0)=
      if x∈LinearMap.ker D then 0 else (Fintype.card W:ℝ)/2 := by
    have iff1 y : B x y≠C x y ↔ D x y=1 := by
      exact diffBit _ _
    simp_rw [iff1,← sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]; split_ifs with h
    · have z := LinearMap.mem_ker.mp h; simp [z]
    · have z : D x≠0 := fun e => h (LinearMap.mem_ker.mpr e)
      have e := countOne (D x) z; apply (eq_div_iff (by norm_num)).mpr
      exact_mod_cast (by omega : (univ.filter fun y => D x y=1).card*2=Fintype.card W)
  let ker := LinearMap.ker D
  have dk : (univ.filter fun x => x∈ker).card=Fintype.card ker := by simp [Fintype.card_subtype]
  have e := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => x∈ker)
  rw [dk,card_univ] at e
  have dim := D.finrank_range_add_finrank_ker
  have count : (Fintype.card V:ℝ)=2^r*(Fintype.card ker:ℝ) := by
    exact_mod_cast (show Fintype.card V=2^r*Fintype.card ker by
      rw [Module.card_eq_pow_finrank (K := ZMod 2),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := ker),← dim]; simp [r,ker,pow_add])
  have vp : 0<(Fintype.card V:ℝ) := by positivity
  have wp : 0<(Fintype.card W:ℝ) := by positivity
  have exactE : err=(1-1/(2:ℝ)^r)/2 := by
    dsimp only [err]; simp_rw [row,sum_ite]
    simp only [sum_const_zero,zero_add,sum_const,nsmul_eq_mul]
    have rest : ((univ.filter fun x => x∉ker).card:ℝ)=Fintype.card V-Fintype.card ker := by
      apply eq_sub_of_add_eq; exact_mod_cast (by omega :
        (univ.filter fun x => x∉ker).card+Fintype.card ker=Fintype.card V)
    change _ / _ = _; rw [rest]; field_simp; nlinarith only [count]
  refine ⟨exactE,?_,?_,?_⟩
  · intro z; rw [exactE,z]; norm_num
  · intro z; rw [exactE,z]; norm_num
  · intro h; rw [exactE]; have bound : (2:ℝ)≤2^r := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤r by omega)
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) bound; linarith

end MathlibExt.Complexity
