/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# A relocation channel with residual substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and received words, pp. 132–134. Vadhan counts errors at word positions.
The rightward move model and its agreement scan are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RightwardSymbolRelocationScan
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Moving one symbol to a later site.** At a destination $b≥a$ place the old
symbol from $a$, shift the intervening symbols one site left, and leave all other sites
unchanged. Only the first $n$ positions will be scored.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and received words, pp. 132–134. Vadhan treats words as indexed symbol
sequences. This order-preserving relocation of a letter is defined here. -/
def move (x : ℕ → A) (a b i : ℕ) :=
  if a ≤ i ∧ i < b then x (i+1) else if i=b then x a else x i

/-- **An exact scan for relocation followed by bounded substitutions.** Take two
words of equal finite length. For each prefix record the change in agreements from reading
the next source letter instead of the current one. At a fixed destination the best score is
determined by the smallest prefix balance up to that destination and the smallest one among
starts carrying its requested symbol, if any. The resulting threshold test permits the move
to be empty and counts only the substitutions still required afterward. No assumption of
distinct alphabet symbols is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinate errors and received words, pp. 132–134. Vadhan measures errors by disagreement
at corresponding sites. The relocation readout and its two-prefix-minimum criterion are proved
here. -/
theorem scan (x y : ℕ → A) (n : ℕ) :
    let eq := fun u v : A ↦ if u=v then (1:ℤ) else 0
    let score := fun w : ℕ → A ↦ ∑ i ∈ range n,eq (w i) (y i)
    let P := fun b ↦ ∑ i ∈ range b,(eq (x (i+1)) (y i)-eq (x i) (y i))
    (∀ a b,a ≤ b → b < n → score (move x a b)-score x=P b-P a+eq (x a) (y b)-eq (x b) (y b)) ∧
      ∀ b < n,∀ e : ℕ,
        let starts := range (b+1); let good := starts.filter (fun a ↦ x a=y b)
        let cut := score x+P b-eq (x b) (y b)-(n:ℤ)+e
        (∃ a ≤ b,(n:ℤ)-score (move x a b) ≤ e) ↔ starts.inf' (by simp [starts]) P ≤ cut ∨
          ∃ h : good.Nonempty,good.inf' h P ≤ cut+1 := by
  classical
  intro eq score P
  have ledger a b (ab : a ≤ b) (bn : b < n) : score (move x a b)-score x=
      P b-P a+eq (x a) (y b)-eq (x b) (y b) := by
    let delta := fun i ↦ eq (x (i+1)) (y i)-eq (x i) (y i)
    let extra := eq (x a) (y b)-eq (x b) (y b)
    have cell i : eq (move x a b i) (y i)-eq (x i) (y i)=
        (if a ≤ i ∧ i < b then delta i else 0)+(if i=b then extra else 0) := by
      dsimp [move,delta,extra]; by_cases cut : a ≤ i ∧ i < b
      · have ne : i≠b := by omega
        simp [cut,ne]
      · by_cases e : i=b <;> simp [cut,e]
    have block : (range n).filter (fun i ↦ a ≤ i ∧ i < b)=Ico a b := by ext i; simp; omega
    dsimp only [score]; rw [← sum_sub_distrib]; simp_rw [cell,sum_add_distrib]
    rw [← sum_filter,block,sum_Ico_eq_sub _ ab]; simp [bn,delta,extra,P]; ring
  refine ⟨ledger,?_⟩; intro b bn e starts good cut; constructor
  · rintro ⟨a,ab,budget⟩; have l := ledger a b ab bn
    have mem : a∈starts := mem_range.mpr (by omega)
    by_cases hit : x a=y b
    · right; have g : a∈good := mem_filter.mpr ⟨mem,hit⟩; refine ⟨⟨a,g⟩,?_⟩
      have v := inf'_le P g; dsimp [cut]; simp [eq,hit] at l; linarith
    · left; have v := inf'_le P mem; simp [eq,hit] at l; dsimp [cut]; linarith
  · rintro (min|⟨non,min⟩)
    · obtain ⟨a,mem,best⟩ := exists_mem_eq_inf' (s := starts) (by simp [starts]) P
      have ab : a ≤ b := by have v := mem_range.mp mem; omega
      refine ⟨a,ab,?_⟩; have l := ledger a b ab bn
      have nn : 0 ≤ eq (x a) (y b) := by dsimp [eq]; split_ifs <;> decide
      dsimp [cut] at min; linarith only [l,best,min,nn]
    · obtain ⟨a,mem,best⟩ := exists_mem_eq_inf' non P
      obtain ⟨inside,hit⟩ := mem_filter.mp mem
      have ab : a ≤ b := by have h := mem_range.mp inside; omega
      refine ⟨a,ab,?_⟩; have l := ledger a b ab bn; simp only [eq,ite_eq_left hit] at l
      dsimp [cut] at min; linarith only [min,best,l]

end MathlibExt.InformationTheory.RightwardSymbolRelocationScan
