/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Idle and named singleton observations of an independent contention slot -/

@[expose] public section
namespace SoloSlot
open Finset

/-- **Idle mass is the product of all stations' silence probabilities.**
The parameters are silence probabilities, so a parameter zero means certain transmission.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives probabilistic paths. The
slot readout is local. Defined here. -/
def idle {I : Type*} [Fintype I] (q : I → ℝ) := ∏ i,q i

/-- **One named station succeeds if it transmits and every other station stays silent.**
Observations from two or more transmitters are merged into a single collision report.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives independent random
choices. The singleton readout is local. Defined here. -/
def solo {I : Type*} [Fintype I] [DecidableEq I] (q : I → ℝ) (i : I) :=
  (1-q i)*∏ j ∈ univ.erase i,q j

/-- **Idle and singleton masses identify all silence probabilities when idle slots are possible.**
When the idle mass is positive, adding it to one station's singleton mass gives the
probability that everyone else is silent. The ratio recovers that station's silence
probability, and a single product equality tests whether the proposed data fit.
At zero idle, one certain transmitter can give a positive singleton only under its
own name. Two or more certain transmitters erase all singleton signals. These cases
describe full fibers, not only generic identifiability.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook gives independent paths.
This censored inverse is local. Proved here. -/
theorem inverse {I : Type*} [Fintype I] [DecidableEq I] (z : ℝ) (s : I → ℝ)
    (nonneg : ∀ i, 0 ≤ s i) :
    let valid := fun q : I → ℝ => ∀ i,0 ≤ q i ∧ q i ≤ 1
    let fits := fun q : I → ℝ => valid q ∧ idle q=z ∧ solo q=s
    let guess := fun i => z/(z+s i)
    (0 < z → ((∃ q,fits q) ↔ (∏ i,(z+s i))*z=z^(Fintype.card I)) ∧
      ∀ q,fits q → q=guess) ∧
    (z=0 → ∀ q,fits q ↔ valid q ∧
      ((∃ i,q i=0 ∧ (∀ j,j≠i → 0 < q j) ∧
        s i=∏ j ∈ univ.erase i,q j ∧ ∀ j,j≠i → s j=0) ∨
      (∃ i j,i≠j ∧ q i=0 ∧ q j=0) ∧ ∀ i,s i=0)) := by
  classical
  intro valid fits guess
  let rest := fun (q : I → ℝ) i => ∏ j ∈ univ.erase i,q j
  have all' (q : I → ℝ) i : rest q i*q i=idle q := prod_erase_mul _ _ (mem_univ i)
  have relation (q : I → ℝ) i : solo q i+idle q=rest q i := by
    rw [←all' q i]; change (1-q i)*rest q i+rest q i*q i=_; ring
  constructor
  · intro pos
    have den i : 0 < z+s i := by linarith [nonneg i]
    have uniq (q : I → ℝ) (h : fits q) : q=guess := by
      funext i; apply (eq_div_iff (den i).ne').2
      have eq : rest q i=z+s i := by rw [←relation,h.2.1,h.2.2]; ring
      rw [←eq,mul_comm,all',h.2.1]
    have prodGuess : idle guess=(z^(Fintype.card I))/(∏ i,(z+s i)) := by
      simp [idle,guess,prod_div_distrib]
    have nz : (∏ i,(z+s i))≠0 := (prod_pos (fun i _ => den i)).ne'
    refine ⟨⟨?_,?_⟩,uniq⟩
    · rintro ⟨q,h⟩; have eq := h.2.1; rw [uniq q h,prodGuess] at eq
      have e := (div_eq_iff nz).1 eq; linarith only [e, mul_comm z (∏ i,(z+s i))]
    · intro obs
      have eq : idle guess=z := by rw [prodGuess]; apply (div_eq_iff nz).2; rw [←obs,mul_comm]
      refine ⟨guess,fun i => ⟨div_nonneg pos.le (den i).le,
        (div_le_one (den i)).2 (by linarith [nonneg i])⟩,eq,?_⟩
      funext i; have qpos : 0 < guess i := div_pos pos (den i)
      have cancel : (z+s i)*guess i=z := by dsimp [guess]; field_simp [(den i).ne']
      have restEq : rest guess i=z+s i := by
        apply mul_right_cancel₀ qpos.ne'; rw [all',eq,cancel]
      linarith [relation guess i,restEq]
  · rintro rfl q
    have erased (i j : I) (ne : j≠i) (zero : q j=0) : rest q i=0 :=
      prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩) zero
    have atZero (i) (zero : q i=0) : solo q i=rest q i := by simp [solo,rest,zero]
    have atOther (i j) (ne : j≠i) (zero : q j=0) : solo q i=0 := by
      change (1-q i)*rest q i=0; rw [erased i j ne zero,mul_zero]
    constructor
    · rintro ⟨v,h,out⟩; obtain ⟨i,_,z⟩ := prod_eq_zero_iff.mp h
      refine ⟨v,?_⟩; by_cases another : ∃ j,j≠i ∧ q j=0
      · obtain ⟨j,ne,e⟩ := another; refine Or.inr ⟨⟨i,j,Ne.symm ne,z,e⟩,?_⟩; intro b
        rw [←out]; by_cases bi : b=i
        · subst b; exact atOther i j ne e
        · exact atOther b i (Ne.symm bi) z
      · refine Or.inl ⟨i,z,?_,by rw [←out]; exact atZero i z,?_⟩
        · intro j ne; exact lt_of_le_of_ne (v j).1 (Ne.symm (fun e => another ⟨j,ne,e⟩))
        · intro j ne; rw [←out]; exact atOther j i (Ne.symm ne) z
    · rintro ⟨v,one|many⟩
      · obtain ⟨i,z,_,si,sj⟩ := one; refine ⟨v,prod_eq_zero (mem_univ i) z,?_⟩
        funext b; by_cases bi : b=i
        · subst b; exact (atZero i z).trans si.symm
        · rw [sj b bi]; exact atOther b i (Ne.symm bi) z
      · obtain ⟨⟨i,j,ne,zi,zj⟩,out⟩ := many; refine ⟨v,prod_eq_zero (mem_univ i) zi,?_⟩
        funext b; rw [out]; by_cases bi : b=i
        · subst b; exact atOther i j (Ne.symm ne) zj
        · exact atOther b i (Ne.symm bi) zi

end SoloSlot
