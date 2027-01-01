/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Spacing ambiguities of a translate-deletion experiment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering by translates, p. 57. Vadhan covers a seed space with translates. The cyclic
interval withdrawal experiment and its ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RemovedTranslateGapFibers

/-- **Coverage lost on withdrawing one translate at a named cyclic origin.** A gap
of length $a$ after a marked point contributes $\min(a,w)$ covered sites at interval
length $w$. Withdrawing the mark between positive gaps $a,b$ merges them into one
of length $a+b$. The loss is measured in sites, not probabilities. The theorem concerns the
formal two-gap statistic; it measures actual withdrawal only when the cycle has at least two marks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering by translates, p. 57. Vadhan uses translates of an accepting set to cover a seed
space. The cyclic withdrawal experiment is defined here. -/
def loss (a b w : ℕ) := min a w+min b w-min (a+b) w

/-- **Named withdrawal curves identify cyclic gaps up to a global alternating exchange.**
Let a single cyclic permutation order the named gaps, all of positive length in both
candidate layouts. Measure the loss on merging each gap with its successor for every
interval length. The two layouts agree on all observations exactly when they agree
pointwise, or each comparison gap is the next reference gap and the reference values
repeat with period two. An alternating exchange need not be distinct if all gaps agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, covering by translates, p. 57. Vadhan covers by translates. The cyclic gap-identification
criterion from named withdrawal curves is derived here. -/
theorem fibers {I : Type*} (e : I → I) (cycle : ∀ i j : I, ∃ n : ℕ, (e^[n]) i = j)
    (x y : I → ℕ) (pos : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    (∀ i w,loss (x i) (x (e i)) w=loss (y i) (y (e i)) w) ↔
      x=y ∨ (∀ i,y i=x (e i)) ∧ ∀ i,x (e (e i))=x i := by
  have pair (a b c d : ℕ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
      (h : ∀ w,loss a b w=loss c d w) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
    have support (x y w : ℕ) (px : 0<x) (py : 0<y) (pw : 0<w) : 0<loss x y w ↔ w<x+y := by
      dsimp [loss]; omega
    have sum : a+b=c+d := by
      rcases lt_trichotomy (a+b) (c+d) with l|l|l
      · have z := (support c d _ pc pd (by omega)).mpr l
        rw [← h] at z; dsimp [loss] at z; omega
      · exact l
      · have z := (support a b _ pa pb (by omega)).mpr l
        rw [h] at z; dsimp [loss] at z; omega
    have small : min a b=min c d := by
      have H := h (min a b); have K := h (min c d); dsimp [loss] at H K; omega
    omega
  constructor
  · intro obs; by_cases same : x=y
    · exact Or.inl same
    right; obtain ⟨o,ne⟩ : ∃ i,x i≠y i := by by_contra! h; exact same (funext h)
    have edges i := pair _ _ _ _ (pos i) (pos (e i)) (py i) (py (e i)) (obs i)
    have move i (h : x i≠y i) : x i=y (e i) ∧ x (e i)=y i ∧ x (e i)≠y (e i) := by
      rcases edges i with eq|sw
      · exact (h eq.1).elim
      · exact ⟨sw.1,sw.2,fun k ↦ h (sw.1.trans (k.symm.trans sw.2))⟩
    have all i : x i≠y i := by
      obtain ⟨n,rfl⟩ := cycle o i
      induction n with
      | zero => exact ne
      | succ n ih => rw [Function.iterate_succ_apply']; exact (move _ ih).2.2
    exact ⟨fun i ↦ (move i (all i)).2.1.symm,
      fun i ↦ (move _ (all (e i))).2.1.trans (move i (all i)).1.symm⟩
  · rintro (rfl|⟨sw,per⟩) i w
    · rfl
    · rw [sw,sw,per]; simp [loss,add_comm]

end MathlibExt.Combinatorics.RemovedTranslateGapFibers
