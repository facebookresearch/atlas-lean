/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Curvature of a finite best-of-batch readout

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24. Vadhan samples an oracle to estimate its mean. The
random-order maximum, its second differences and optimal fixed read budget are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BestInspectionBudgetCurvature
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Best score retained through a specified prefix.** Starting at a baseline,
read the positions in order according to a permutation of the population labels, keeping
the larger value on each read. Only the stated distinct prefix is assumed usable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24. Vadhan samples finite oracle values. This statistic tracks
a prefix maximum rather than an average. -/
noncomputable def best (loc : ℕ → I) (x : I → ℝ) (b : ℝ) (σ : Equiv.Perm I) : ℕ → ℝ
  | 0 => b
  | n+1 => max (best loc x b σ n) (x (σ (loc n)))

/-- **Finite-population curvature and the price of another inspection.** Read a
uniformly permuted table without replacement for at most $N$ reads, retaining the best
score or the initial baseline. The drop in expected gain between successive reads is
the expected positive excess of the smaller of the next two scores above the old best.
In particular marginal gains are nonincreasing. To maximize expected retained score minus
a linear cost over all fixed budgets, it suffices and is necessary that the last included
gain be at least the price and the first excluded gain be at most the price, ignoring
missing neighbors at the endpoints. Sums over permutations below are not divided by the
number of orders; the price $c$ uses this same scale.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24. Vadhan samples bounded oracles. The without-replacement
maximum, exact second difference and fixed-budget criterion are proved here. -/
theorem budget (loc : ℕ → I) (N : ℕ) (distinct : ∀ i j, i < N → j < N → loc i = loc j → i = j)
    (x : I → ℝ) (b c : ℝ) :
    let M := best loc x b; let E := fun n ↦ ∑ σ : Equiv.Perm I,M σ n
    let g := fun n ↦ E (n+1)-E n
    (∀ n,n+1<N → g n-g (n+1)=∑ σ,max 0 (min (x (σ (loc n))) (x (σ (loc (n+1))))-M σ n)) ∧
      ∀ k≤N,(∀ j≤N,E j-c*j≤E k-c*k) ↔ (0<k → c≤g (k-1)) ∧ (k<N → g k≤c) := by
  classical
  intro M E g
  have curvature n (hn : n+1<N) :
      g n-g (n+1)=∑ σ,max 0 (min (x (σ (loc n))) (x (σ (loc (n+1))))-M σ n) := by
    let t := Equiv.swap (loc n) (loc (n+1))
    let tr : Equiv.Perm (Equiv.Perm I) :=
      ⟨fun σ ↦ t.trans σ,fun σ ↦ t.symm.trans σ,fun σ ↦ by ext; simp,fun σ ↦ by ext; simp⟩
    have old (σ : Equiv.Perm I) j (hj : j≤n) : M (tr σ) j=M σ j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have l : loc j≠loc n := fun eq ↦ by have := distinct j n (by omega) (by omega) eq; omega
        have r : loc j≠loc (n+1) := fun eq ↦ by have := distinct j (n+1) (by omega) hn eq; omega
        change max (M (tr σ) j) (x (σ (t (loc j))))=max (M σ j) (x (σ (loc j)))
        rw [ih (by omega),Equiv.swap_apply_of_ne_of_ne l r]
    have swap : (∑ σ : Equiv.Perm I,max (M σ n) (x (σ (loc (n+1)))))=E (n+1) := by
      have z := Equiv.sum_comp tr (fun σ ↦ M σ (n+1)); change _=E (n+1) at z
      rw [← z]; apply sum_congr rfl; intro σ _
      change _=max (M (tr σ) n) (x (σ (t (loc n)))); rw [old σ n le_rfl,Equiv.swap_apply_left]
    have term (σ : Equiv.Perm I) : M σ (n+1)+max (M σ n) (x (σ (loc (n+1))))-M σ n-M σ (n+2)=
        max 0 (min (x (σ (loc n))) (x (σ (loc (n+1))))-M σ n) := by
      change max (M σ n) _+max (M σ n) _-M σ n-max (max (M σ n) _) _=_
      rcases le_total (x (σ (loc n))) (x (σ (loc (n+1)))) with h|h <;>
        simp only [max_def,min_def] <;> split_ifs <;> linarith
    have total := sum_congr (s₁ := univ) rfl (fun σ _ ↦ term σ)
    simp_rw [sum_sub_distrib,sum_add_distrib] at total; rw [swap] at total
    change E (n+1)+E (n+1)-E n-E (n+2)=_ at total; dsimp only [g]; linarith
  have decrease n (hn : n+1<N) : g (n+1)≤g n := by
    have nn := sum_nonneg (s := univ) (fun σ _ ↦
      le_max_left 0 (min (x (σ (loc n))) (x (σ (loc (n+1))))-M σ n))
    linarith [curvature n hn]
  have order i j (ij : i≤j) (jN : j<N) : g j≤g i := by
    induction j,ij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (decrease j jN).trans (ih (by omega))
  let V := fun n : ℕ ↦ E n-c*n
  have gain n : V (n+1)-V n=g n-c := by dsimp [V,g]; push_cast; ring
  refine ⟨curvature,?_⟩; intro k kN; constructor
  · intro opt; change ∀ j≤N,V j≤V k at opt; constructor
    · intro nz; have h := opt (k-1) (by omega); have z := gain (k-1)
      rw [Nat.sub_add_cancel (by omega : 1≤k)] at z; linarith
    · intro room; linarith [opt (k+1) room,gain k]
  · rintro ⟨left,right⟩ j jN; change V j≤V k; rcases le_total j k with le|le
    · have inc i (hi : i<k) : V i≤V (i+1) := by
        have h := order i (k-1) (by omega) (by omega); linarith [left (by omega),gain i]
      have proof l (jl : j≤l) (lk : l≤k) : V j≤V l := by
        induction l,jl using Nat.le_induction with
        | base => rfl
        | succ l h ih => exact (ih (by omega)).trans (inc _ (by omega))
      exact proof k le le_rfl
    · have dec i (ki : k ≤ i) (hi : i<N) : V (i+1)≤V i := by
        have h := order k i ki hi; linarith [right (by omega),gain i]
      induction j,le using Nat.le_induction with
      | base => rfl
      | succ l h ih => exact (dec l h (by omega)).trans (ih (by omega))

end MathlibExt.Probability.BestInspectionBudgetCurvature
