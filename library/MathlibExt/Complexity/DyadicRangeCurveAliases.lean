/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private def digits {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ i,if b i then 2^i.val else 0
private theorem digits_injective (n : ℕ) : Function.Injective (@digits n) := by
  induction n with
  | zero => intro f g _; funext i; exact Fin.elim0 i
  | succ n ih =>
    have rec' (f : Fin (n+1) → Bool) : digits f=(if f 0 then 1 else 0)+2*digits (Fin.tail f) := by
      dsimp only [digits]; rw [Fin.sum_univ_succ,mul_sum]; congr 1
      apply sum_congr rfl; intro i _; dsimp only [Fin.tail,Fin.val_succ]
      split_ifs with h <;> simp [pow_succ,mul_comm,h]
    intro f g e; rw [rec',rec'] at e
    have same : f 0=g 0 ∧ digits (Fin.tail f)=digits (Fin.tail g) := by
      cases a : f 0 <;> cases b : g 0 <;> simp [a,b] at e ⊢ <;> omega
    have tail := ih same.2; funext i; refine Fin.cases same.1 (fun j => ?_) i; exact congrFun tail j

/-- **Every sample size can miss exponentially many grid-law differences in mean range.**
For $n\ge 4$, start with the cuts $1/2+2^i/(4\cdot 2^n)$ for $0\le i<n$ and choose
independently whether to reflect each cut about $1/2$. In each sample draw independent
uniform ranks on $[0,1]$. Each rank produces an integer score by counting the cuts it
exceeds. Distinct interior cuts give positive probability to every score from zero through
$n$. Every resulting source has the same mean sample range for every positive sample
size, but even a single
oriented population mean separates all $2^n$ choices. This separation survives error strictly
below half the dyadic spacing, and fails at that error itself. The cut formula below sums the
chances of crossing each cut in the sample range.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses iid uniform points and their ordering.
The construction of mean-range aliases is proved here. -/
theorem dyadic_range_curve_aliases (n : ℕ) (many : 4 ≤ n) :
    let z : ℝ := 4*2^n
    let U := fun (b : Fin n → Bool) (i : Fin n) => 1/2+(if b i then (2:ℝ)^i.val else -(2:ℝ)^i.val)/z
    let M := fun b => ∑ i,(1-U b i)
    let R := fun b (k : ℕ) => ∑ i,(1-(U b i)^k-(1-U b i)^k)
    (∀ b,Function.Injective (U b) ∧ ∀ i,U b i∈Ioo (0:ℝ) 1) ∧ Function.Injective M ∧
      (∀ b c k,R b k=R c k) ∧ ∀ e≥0,
        (∀ b c x,|M b-x|≤e → |M c-x|≤e → b=c) ↔ e<1/z := by
  intro z U M R; have hn : 0<n := by omega
  have pos : 0<z := by dsimp only [z]; positivity
  have offset b (i : Fin n) : |U b i-1/2|=(2:ℝ)^i.val/z := by
    dsimp only [U]; rw [add_sub_cancel_left,abs_div,abs_of_pos pos]
    split_ifs <;> simp [abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) i.val)]
  have sum b : z*M b=∑ i : Fin n,(z/2+(2:ℝ)^i.val)-2*(digits b:ℝ) := by
    dsimp only [M,digits]; push_cast; rw [mul_sum,mul_sum,←sum_sub_distrib]; apply sum_congr rfl
    intro i _; dsimp only [U]; split_ifs <;> field_simp <;> ring
  constructor
  · intro b; constructor
    · intro i j h; have eq := congrArg (fun t : ℝ => |t-1/2|) h
      change |U b i-1/2|=|U b j-1/2| at eq; rw [offset,offset] at eq
      apply Fin.ext; apply Nat.pow_right_injective (by norm_num : 2≤2)
      exact_mod_cast (div_left_inj₀ pos.ne').mp eq
    · intro i; have bound : (2:ℝ)^i.val≤2^n := pow_le_pow_right₀ (by norm_num) i.isLt.le
      have less : (2:ℝ)^i.val/z<1/2 := by
        apply (div_lt_iff₀ pos).mpr; dsimp only [z]
        nlinarith only [bound,pow_pos (by norm_num : (0:ℝ)<2) n]
      have both := abs_lt.mp ((offset b i).trans_lt less)
      exact ⟨by linarith only [both.1],by linarith only [both.2]⟩
  · constructor
    · intro b c eq; apply digits_injective n
      have h := congrArg (fun m : ℝ => z*m) eq; change z*M b=z*M c at h; rw [sum,sum] at h
      exact_mod_cast (show (digits b:ℝ)=digits c by linarith only [h])
    · constructor
      · intro b c k; apply sum_congr rfl; intro i _; dsimp only [U]
        by_cases e : b i=c i
        · rw [e]
        · have swap (v : ℝ) : (1-(1/2+v)^k-(1-(1/2+v))^k)=(1-(1/2-v)^k-(1-(1/2-v))^k) := by
            rw [show (1:ℝ)-(1/2+v)=1/2-v by ring,show (1:ℝ)-(1/2-v)=1/2+v by ring]; ring
          cases h : b i <;> cases l : c i <;>
            simp only [Bool.false_eq_true,ite_false,ite_true,neg_div,←sub_eq_add_neg] <;>
            first | exact swap _ | exact (swap _).symm
      · intro e pe; constructor
        · intro unique; by_contra! no; let o : Fin n := ⟨0,hn⟩
          let b := fun _ : Fin n => false; let c := fun i : Fin n => decide (i=o)
          have b0 : digits b=0 := by simp [digits,b]
          have c1 : digits c=1 := by simp [digits,c,o]
          have d : M b-M c=2/z := by
            apply (eq_div_iff pos.ne').mpr; have f := sum b; have g := sum c
            rw [b0] at f; rw [c1] at g; push_cast at f g; linear_combination f-g
          have l : M b-(M b+M c)/2=1/z := by linear_combination d/2
          have r : M c-(M b+M c)/2= -(1/z) := by linear_combination -d/2
          have same := unique b c ((M b+M c)/2) (by rw [l,abs_of_pos (by positivity)]; exact no)
            (by rw [r,abs_neg,abs_of_pos (by positivity)]; exact no)
          have eq := congrFun same o; simp [b,c] at eq
        · intro he b c x left right; apply digits_injective n
          have bound : z*e<1 := by have h := (lt_div_iff₀ pos).mp he; linarith only [h]
          obtain ⟨bl,bu⟩ := abs_le.mp left; obtain ⟨cl,cu⟩ := abs_le.mp right
          rcases lt_trichotomy (digits b) (digits c) with h|h|h
          · have sep : (digits b:ℝ)+1≤digits c := by exact_mod_cast h
            nlinarith only [sum b,sum c,sep,bound,mul_le_mul_of_nonneg_left bu pos.le,
              mul_le_mul_of_nonneg_left cl pos.le]
          · exact h
          · have sep : (digits c:ℝ)+1≤digits b := by exact_mod_cast h
            nlinarith only [sum b,sum c,sep,bound,mul_le_mul_of_nonneg_left cu pos.le,
              mul_le_mul_of_nonneg_left bl pos.le]

end MathlibExt.Probability
