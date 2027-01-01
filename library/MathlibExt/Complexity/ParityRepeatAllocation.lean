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

/-- **Even repeat counts can make equal allocation strictly worse for recovering a parity.**
For a fixed nonadaptive allocation, read independent fair bits through a binary symmetric
channel of accuracy $1/2<p<1$. Errors are independent across all reads and sites and
independent of the bits. With $2j+1$ reads the optimal sign advantage is $A_j$: the first
gain from an extra pair is $2(2p-1)p(1-p)$,
and the successive majority gains have the ratio below. Independent posterior signs factor the
parity advantage. Over finitely many sites, allocate one read per site plus the displayed extra
reads. To maximize it, the number of sites with an even total must equal the unavoidable budget
remainder, and the numbers of effective extra pairs must be balanced. In particular equal totals
can be strictly suboptimal.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines odd-panel majority. The optimal
allocation of repeated reads for a latent parity is proved here. -/
theorem parity_repeat_allocation (p : ℝ) (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    let D := fun k : ℕ => Nat.rec (motive := fun _ => ℝ) (2*(2*p-1)*p*(1-p))
      (fun j z => z*((4*(j:ℝ)+6)/(j+2)*p*(1-p))) k
    let A := fun k : ℕ => (2*p-1)+∑ j∈range k,D j
    ∀ (I : Type) [Fintype I] (reads : I → ℕ) (k r z : ℕ),z≤1 →
      r<Fintype.card I → (∑ i,reads i)=2*(Fintype.card I*k+r)+z →
        (∏ i,A (reads i/2))≤A k^(Fintype.card I)*(A (k+1)/A k)^r ∧
          ((∏ i,A (reads i/2))=A k^(Fintype.card I)*(A (k+1)/A k)^r ↔
            (∑ i,reads i%2)=z ∧ ∀ i,reads i/2=k ∨ reads i/2=k+1) := by
  intro D A
  have pb : 0<p := by linarith only [hp.1]
  have err := sub_pos.mpr hp.2
  have base : 0<2*p-1 := by linarith only [hp.1]
  have mul (k : ℕ) : 0<(4*(k:ℝ)+6)/(k+2)*p*(1-p) ∧ (4*(k:ℝ)+6)/(k+2)*p*(1-p)<1 := by
    have nk : 0≤(k:ℝ) := Nat.cast_nonneg _; have den : 0<(k:ℝ)+2 := by positivity
    refine ⟨by positivity,?_⟩; field_simp
    nlinarith only [sq_nonneg (p-1/2),mul_nonneg nk (sq_nonneg (p-1/2))]
  have pd k : 0<D k := by
    induction k with
    | zero => exact mul_pos (mul_pos (mul_pos (by norm_num) base) pb) err
    | succ k ih => exact mul_pos ih (mul k).1
  have dec k : D (k+1)<D k := mul_lt_of_lt_one_right (pd k) (mul k).2
  have pos k : 0<A k := add_pos_of_pos_of_nonneg base (sum_nonneg fun j _ => (pd j).le)
  have step k : A (k+1)=A k+D k := by dsimp [A]; rw [sum_range_succ]; ring
  let R := fun k => A (k+1)/A k
  have anti : StrictAnti R := by
    apply strictAnti_nat_of_succ_lt; intro k
    have below : D (k+1)/A (k+1)<D k/A k := by
      apply (div_lt_div_iff₀ (pos _) (pos _)).mpr; rw [step]
      nlinarith only [mul_lt_mul_of_pos_right (dec k) (pos k),sq_nonneg (D k)]
    have ratio j : R j=1+D j/A j := by dsimp only [R]; rw [step]; field_simp [(pos j).ne']
    rw [ratio,ratio]; linarith only [below]
  intro I _ reads k r z bit _ budget
  let s := fun i => reads i/2
  let N := ∑ i,s i; let J := Fintype.card I*k+r
  have bookkeeping : (∑ i,reads i%2)+2*N=2*J+z := by
    rw [←budget]; dsimp only [N,s]; rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.mod_add_div (reads i) 2
  have atMost : N≤J := by omega
  have unitBudget : N=J ↔ (∑ i,reads i%2)=z := by omega
  let g := fun j => A j/(R k)^j
  have pr j : 0<R j := div_pos (pos _) (pos _)
  have sign j : (g j<g (j+1) ↔ R k<R j) ∧ (g j=g (j+1) ↔ R k=R j) ∧
      (g (j+1)<g j ↔ R j<R k) := by
    have recur : g (j+1)=g j*(R j/R k) := by
      dsimp only [g]; rw [pow_succ]; dsimp only [R]
      field_simp [(pos j).ne',(pos k).ne',(pos (k+1)).ne']
    have gp : 0<g j := div_pos (pos j) (pow_pos (pr _) _)
    rw [recur]; nth_rw 1 [←mul_one (g j)]
    constructor
    · rw [mul_lt_mul_iff_right₀ gp,one_lt_div (pr k)]
    · constructor
      · nth_rw 1 [←mul_one (g j)]; rw [mul_right_inj' gp.ne',eq_div_iff (pr k).ne',one_mul]
      · nth_rw 2 [←mul_one (g j)]; rw [mul_lt_mul_iff_right₀ gp,div_lt_one (pr k)]
  have tied : g k=g (k+1) := (sign k).2.1.mpr rfl
  have up (i j : ℕ) (lt : i<j) (bound : j≤k) : g i<g j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (sign j).1.mpr (anti (by omega : j<k))
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
      · exact step
      · exact (ih h (by omega)).trans step
  have down (i j : ℕ) (low : k < i) (lt : i<j) : g j<g i := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := (sign j).2.2.mpr (anti (by omega : k<j))
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|h
      · exact step
      · exact step.trans (ih h)
  have max j : g j≤g k ∧ (g j=g k ↔ j=k ∨ j=k+1) := by
    rcases lt_trichotomy j k with l|l|l
    · have less := up _ _ l le_rfl
      exact ⟨less.le,by constructor <;> intro h <;> first | exact (less.ne h).elim | omega⟩
    · subst j; simp
    · rcases Nat.eq_or_lt_of_le (show k+1≤j from l) with equal|big
      · rw [show j=k+1 by omega,tied]; simp
      · have less := (down (k+1) j (by omega) big).trans_eq tied.symm
        exact ⟨less.le,by constructor <;> intro h <;> first | exact (less.ne h).elim | omega⟩
  have gp j : 0<g j := div_pos (pos j) (pow_pos (pr _) _)
  have localBound : ∏ i,g (s i)≤∏ _ : I,g k :=
    prod_le_prod₀ (fun i _ => (gp _).le) fun i _ => (max _).1
  have lift : (∏ i,g (s i))=(∏ i,A (s i))/(R k)^(∑ i,s i) := by
    simp only [g,prod_div_distrib,prod_pow_eq_pow_sum]
  have top : (∏ _ : I,g k)=A k^(Fintype.card I)/(R k)^(Fintype.card I*k) := by
    simp [g,pow_mul,Nat.mul_comm]
  have eq : (∏ i,A (s i))=(∏ i,g (s i))*(R k)^N := by
    rw [lift]; dsimp only [N]; field_simp [(pr k).ne']
  have cap : A k^(Fintype.card I)*(R k)^r=(∏ _ : I,g k)*(R k)^J := by
    rw [top]; dsimp only [J]; rw [pow_add]; field_simp [(pr k).ne']
  have baseLt : 1<R k := (one_lt_div (pos k)).mpr (step k ▸ lt_add_of_pos_right _ (pd k))
  have capPos : 0<∏ _ : I,g k := prod_pos fun _ _ => gp _
  have grow : (R k)^N≤(R k)^J := pow_le_pow_right₀ baseLt.le atMost
  have exactGood : (∏ i,g (s i))=(∏ _ : I,g k) ↔ ∀ i,s i=k ∨ s i=k+1 := by
    constructor
    · intro e i; apply (max _).2.mp; by_contra ne
      have h := prod_lt_prod₀ (s := univ) (fun j _ => gp (s j)) (fun j _ => (max (s j)).1)
        ⟨i,mem_univ _,lt_of_le_of_ne (max (s i)).1 ne⟩
      exact h.ne e
    · intro h; exact prod_congr rfl fun i _ => (max _).2.mpr (h i)
  change (∏ i,A (s i))≤A k^_*(R k)^r ∧ ((∏ i,A (s i))=A k^_*(R k)^r ↔ _)
  rw [cap,eq]; refine ⟨mul_le_mul localBound grow (pow_pos (pr k) _).le capPos.le,⟨?_,?_⟩⟩
  · intro tie; have full : N=J := by
      by_contra ne; have strict := pow_lt_pow_right₀ baseLt (lt_of_le_of_ne atMost ne)
      exact ((mul_le_mul_of_nonneg_right localBound (pow_pos (pr k) _).le).trans_lt
        (mul_lt_mul_of_pos_left strict capPos)).ne tie
    rw [full] at tie
    exact ⟨unitBudget.mp full,exactGood.mp (mul_right_cancel₀ (pow_pos (pr k) _).ne' tie)⟩
  · rintro ⟨h,sites⟩; rw [unitBudget.mpr h,exactGood.mpr sites]

end MathlibExt.Probability
