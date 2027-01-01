/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Survival probabilities from fixed-cutoff restart prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, expected running time, pp. 19–21; §2.2.3, independent repetitions, pp. 22–23. Vadhan
discusses randomized running times and independent repetitions. The pricing inverse and its
finite-cutoff feasibility criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CutoffRestartPriceInversion
open Finset

/-- **Reconstructed cost of one truncated attempt.** Price index zero corresponds to
a one-tick cutoff. The initial one-tick cost is one; each longer attempt pays the preceding
cost plus the candidate survival fraction at that cutoff, which is a probability only for
feasible price data.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, expected running time, pp. 19–21; §2.2.3, independent repetitions, pp. 22–23. Vadhan
discusses expected running time. This recurrence for interpreting a table of expected
fixed-cutoff retry costs is defined here. -/
noncomputable def spent (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => spent c n+(1-spent c n/c n)

/-- **Finite inverse and feasibility of retry prices.** Fix positive prices at the
first $N$ cutoffs of a fresh repeated attempt with positive integer duration. The survivor
at each cutoff is uniquely determined. Feasibility means that the current price is at least
the reconstructed truncated cost, and that its success fraction is no smaller than at the
preceding cutoff. No terminal success is required by the last observed cutoff: its remaining
mass may be placed later. The expected completed cost obeys the standard independent-restart
balance, with no additional setup cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, expected running time, pp. 19–21; §2.2.3, independent repetitions, pp. 22–23. Vadhan
treats expected running time and independent repetitions. The reconstruction and finite price
consistency conditions are proved here. -/
theorem invert (N : ℕ) (c : ℕ → ℝ) (pos : ∀ k < N, 0 < c k) :
    let H := fun k ↦ 1-spent c k/c k
    let A := fun (s : ℕ → ℝ) k ↦ 1+∑ j ∈ range k,s j
    let fit := fun s ↦ (∀ k<N,0≤s k ∧ s k<1) ∧ (∀ k,k+1<N → s (k+1)≤s k) ∧
      ∀ k<N,c k=A s k+s k*c k
    (∀ s,fit s → ∀ k<N,s k=H k ∧ A s k=spent c k) ∧
      ((∃ s,fit s) ↔ (∀ k<N,spent c k≤c k) ∧
        ∀ k,k+1<N → spent c k*c (k+1)≤spent c (k+1)*c k) ∧
      ((∃ s,fit s) → fit H ∧ ∀ k<N, (if k=0 then 1 else H (k-1))-H k≥0) := by
  intro H A fit
  have ident s (h : fit s) k (small : k<N) : s k=H k ∧ A s k=spent c k := by
    have costs (j : ℕ) (hj : j<N) : A s j=spent c j := by
      induction j with
      | zero => simp [A,spent]
      | succ i ih =>
        have lim : i<N := by omega
        have bal := h.2.2 i lim; rw [ih lim] at bal
        have eq : s i=H i := by
          dsimp [H]; field_simp [(pos i lim).ne']; linarith only [bal]
        dsimp [A]; rw [sum_range_succ]; change _=spent c i+H i; rw [← ih lim,← eq]; dsimp [A]; ring
    have eq := costs k small; have bal := h.2.2 k small; rw [eq] at bal
    refine ⟨?_,eq⟩; dsimp [H]; field_simp [(pos k small).ne']; linarith only [bal]
  have forward s (h : fit s) : (∀ k<N,spent c k≤c k) ∧
      ∀ k,k+1<N → spent c k*c (k+1)≤spent c (k+1)*c k := by
    have active k (hk : k<N) : 0≤H k := (ident s h k hk).1 ▸ (h.1 k hk).1
    constructor
    · intro k hk; have v := active k hk; dsimp [H] at v
      exact (div_le_one (pos k hk)).mp (by linarith only [v])
    · intro k hk; have lo : k<N := by omega
      have cmp :=  h.2.1 k hk
      rw [(ident s h k lo).1,(ident s h (k+1) hk).1] at cmp; dsimp [H] at cmp
      exact (div_le_div_iff₀ (pos k lo) (pos (k+1) hk)).mp (by linarith only [cmp])
  have backward (lo : ∀ k<N,spent c k≤c k)
      (inc : ∀ k,k+1<N → spent c k*c (k+1)≤spent c (k+1)*c k) : fit H := by
    have nn k (hk : k<N) : 0≤H k := sub_nonneg.mpr ((div_le_one (pos k hk)).mpr (lo k hk))
    have cp k (hk : k<N) : 0<spent c k := by
      induction k with
      | zero => simp [spent]
      | succ k ih =>
        have lh : k<N := by omega
        exact add_pos_of_pos_of_nonneg (ih lh) (nn k lh)
    have cs k : A H k=spent c k := by
      induction k with
      | zero => simp [A,spent]
      | succ k ih =>
        dsimp [A]; rw [sum_range_succ]; change _=spent c k+H k
        rw [← ih]; dsimp [A]; ring
    refine ⟨fun k hk ↦ ⟨nn k hk,sub_lt_self _ (div_pos (cp k hk) (pos k hk))⟩,?_,?_⟩
    · intro k hk
      exact sub_le_sub_left ((div_le_div_iff₀ (pos k (by omega)) (pos _ hk)).mpr (inc k hk)) 1
    · intro k hk; rw [cs]; dsimp [H]; field_simp [(pos k hk).ne']; ring
  refine ⟨ident,⟨fun ⟨s,h⟩ ↦ forward s h,fun ⟨l,i⟩ ↦ ⟨H,backward l i⟩⟩,?_⟩
  rintro ⟨s,h⟩; have b := (forward s h); have fh := backward b.1 b.2; refine ⟨fh,?_⟩
  intro k hk; cases k with
  | zero => exact sub_nonneg.mpr (fh.1 0 hk).2.le
  | succ k => simpa using sub_nonneg.mpr (fh.2.1 k hk)

end MathlibExt.Probability.CutoffRestartPriceInversion
