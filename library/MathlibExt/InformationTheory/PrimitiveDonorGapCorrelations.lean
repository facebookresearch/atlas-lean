/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Primitive gaps between informative two-secret questions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret oracle, p. 163. Vadhan asks about an oracle that can use either
secret. The noisy switching donor, hidden primitive clock and correlation inverse are derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PrimitiveDonorGapCorrelations
open Finset

/-- **Unsigned adjacent-answer correlation between two informative questions.**
The donor is a stationary symmetric two-state Markov sign chain. At each hidden tick,
the conditional mean of the next sign is $r>0$ times the current sign. Opposed
question orientations can reverse signs but do not affect the magnitude. An unknown
common positive attenuation $a$ multiplies every pair measurement. Only adjacent
questions are paired; no figure at a skipped question or at a known lag is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret oracle, p. 163. Vadhan asks about answers from either of two
secrets. This persistent donor and its adjacent-only readout on an unknown clock are defined
here. -/
def report (a r : ℝ) (d : ℕ) := a*r^d

/-- **Primitive differences and a total clock budget resolve all hidden donor intervals.**
Use any finite family of positive gaps with a known total. At three named gaps the
last two strictly exceed the first, and their differences from the first are coprime
in each candidate. A strictly interior persistence and a positive common attenuation
are unknown. Equal unsigned adjacent correlations then identify every gap and both
parameters. Without the primitive condition two positive three-gap clocks with the
same total can yield exactly the same readings despite different persistences.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret oracle, p. 163. Vadhan poses the two-secret question model. The
calibrated primitive-difference clock and the equal-budget dilation ambiguity are derived here.
-/
theorem identify {I : Type*} [Fintype I] (d e : I → ℕ) (i j k : I) (a r A R : ℝ)
    (pos : 0 < r ∧ r < 1 ∧ 0 < R ∧ R < 1 ∧ 0 < a ∧ 0 < A)
    (budget : ∑ s, d s = ∑ s, e s) (order : d i < d j ∧ d i < d k ∧ e i < e j ∧ e i < e k)
    (primitive : Nat.Coprime (d j - d i) (d k - d i) ∧ Nat.Coprime (e j - e i) (e k - e i)) :
    ((∀ s,report a r (d s)=report A R (e s)) ↔ a=A ∧ r=R ∧ d=e) ∧
      (let u : Fin 3 → ℕ := ![2,3,4]; let v : Fin 3 → ℕ := ![1,3,5]
       (∑ i,u i)=∑ i,v i ∧ ∀ i,report (1/2) (1/4) (u i)=report (1/16) (1/2) (v i)) := by
  constructor
  · constructor
    · intro h; obtain ⟨pr,lr,pR,lR,pa,_⟩ := pos; obtain ⟨dj,dk,ej,ek⟩ := order
      change ∀ s,a*r^(d s)=A*R^(e s) at h
      have bridge s : r^(d s)*R^(e i)=r^(d i)*R^(e s) := by
        apply mul_left_cancel₀ pa.ne'; linear_combination R^(e i)*h s-R^(e s)*h i
      have gap s (l : d i<d s) (L : e i<e s) : r^(d s-d i)=R^(e s-e i) := by
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (d i) pr.ne') (pow_ne_zero (e i) pR.ne'))
        have b := bridge s
        rw [show d s=d i+(d s-d i) by omega,show e s=e i+(e s-e i) by omega,pow_add,pow_add] at b
        linear_combination b
      let m := d j-d i; let n := d k-d i; let M := e j-e i; let N := e k-e i
      have h1 : r^m=R^M := gap j dj ej; have h2 : r^n=R^N := gap k dk ek
      have cross : m*N=n*M := by
        apply (pow_right_strictAnti₀ pr lr).injective
        change r^(m*N)=r^(n*M)
        rw [pow_mul,pow_mul,h1,h2,←pow_mul,←pow_mul,Nat.mul_comm M N]
      have mEq : m=M := Nat.dvd_antisymm
        (primitive.1.dvd_of_dvd_mul_left (cross ▸ dvd_mul_right m N))
        (primitive.2.dvd_of_dvd_mul_right (cross ▸ dvd_mul_left M n))
      have rate := (pow_left_inj₀ pr.le pR.le (show m≠0 by dsimp [m]; omega)).mp (mEq ▸ h1)
      subst R; have offset s : d s+e i=d i+e s := by
        apply (pow_right_strictAnti₀ pr lr).injective; change r^(d s+e i)=r^(d i+e s)
        rw [pow_add,pow_add]; exact bridge s
      have same : d=e := by
        by_cases z : d i=e i
        · funext s; have u := offset s; omega
        · have hn : (univ : Finset I).Nonempty := ⟨i,mem_univ _⟩
          rcases lt_or_gt_of_ne z with l|l
          · have u := sum_lt_sum_of_nonempty hn
              (fun s _ ↦ show d s<e s by have v := offset s; omega)
            omega
          · have u := sum_lt_sum_of_nonempty hn
              (fun s _ ↦ show e s<d s by have v := offset s; omega)
            omega
      subst e; exact ⟨mul_right_cancel₀ (pow_ne_zero _ pr.ne') (h i),rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩ _; rfl
  · dsimp only; constructor
    · decide
    · intro i; fin_cases i <;> norm_num [report]

end MathlibExt.InformationTheory.PrimitiveDonorGapCorrelations
