/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First-only readout of a discordant sample pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §6.2.1, matching or differing independent copies, pp.
179–180. Vadhan studies independent draws and their collision probability. The label-only readout
with a public rejection and its complete ambiguity classification are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DiscordantFirstLabelReconstruction
open Finset
variable {I : Type*} [Fintype I]

/-- **First-label mass on discordant pairs.** For two independent draws from the same
nonnegative finite vector $p$ of sum one, this is the unconditioned probability that the first
draw has label $i$ and the second draw is different. Rejection is the complement of the total of
these masses, not a second output, so they are not normalized by acceptance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §6.2.1, matching or differing independent copies, pp.
179–180. Vadhan compares two independent copies to define collision probability. The labelled
readout omits the second copy on discordance. -/
noncomputable def report (p : I → ℝ) (i : I) := p i*(1-p i)

private theorem outside {p : I → ℝ} (nn : ∀ i, 0 ≤ p i) (norm : (∑ i, p i) = 1)
    {a b : I} (ne : a ≠ b) (eq : p a + p b = 1) {i : I} (ia : i ≠ a) (ib : i ≠ b) : p i = 0 := by
  classical
  have h : (∑ j ∈ ({a,b,i} : Finset I),p j)≤∑ j,p j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ nn j)
  simp [ne,ia.symm,ib.symm,norm] at h; linarith [nn i]

/-- **Complete ambiguity of a first-only discordance report.** For two normalized
nonnegative finite laws, the same labelled success masses mean that the laws are identical
or supported on the same pair of labels with their two probabilities interchanged. This also
covers distinct point masses, which both always reject. In particular, three positive labels
suffice for unique recovery without observing a second label or an ordered pair table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent oracle samples, p. 24; §6.2.1, matching or differing independent copies, pp.
179–180. Vadhan treats independent samples and their collision event. The exact ambiguity class
after retaining just one label with a public reject is proved here. -/
theorem identify (p q : I → ℝ) (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i)
    (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    let swap := ∃ a b,a≠b ∧ q a=p b ∧ q b=p a ∧ ∀ i,i≠a → i≠b → p i=0 ∧ q i=0
    (report p=report q ↔ p=q ∨ swap) ∧ (2<(univ.filter (fun i ↦ 0<p i)).card →
      (report p=report q ↔ p=q)) := by
  classical
  intro swap
  have char : report p=report q ↔ p=q ∨ swap := by
    constructor
    · intro eq; by_cases same : p=q; · exact Or.inl same
      have roots i : p i=q i ∨ p i+q i=1 := by
        have h := congrFun eq i; dsimp [report] at h
        have z : (p i-q i)*(p i+q i-1)=0 := by linarith only [h]
        rcases mul_eq_zero.mp z with z|z
        · exact Or.inl (sub_eq_zero.mp z)
        · exact Or.inr (by linarith only [z])
      have crossing {x y : I → ℝ} (sx : (∑ i,x i)=1) (sy : (∑ i,y i)=1) (ne : x≠y) :
          ∃ i,x i<y i := by
        by_contra! le; have h := sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i ↦ x i-y i)
          (fun i _ ↦ sub_nonneg.mpr (le i)); apply ne; funext i
        exact sub_eq_zero.mp (h.mp (by rw [sum_sub_distrib,sx,sy,sub_self]) i (mem_univ _))
      obtain ⟨a,ha⟩ := crossing sp sq same; obtain ⟨b,hb⟩ := crossing sq sp (Ne.symm same)
      have ab : a≠b := by rintro rfl; linarith
      have complementA := (roots a).resolve_left ha.ne
      have complementB := (roots b).resolve_left hb.ne.symm
      have pairSum (w : I → ℝ) (nn : ∀ i,0≤w i) (one : (∑ i,w i)=1) : w a+w b≤1 := by
        have h := sum_le_sum_of_subset_of_nonneg (subset_univ ({a,b} : Finset I)) (fun i _ _ ↦ nn i)
        simpa [ab,one] using h
      have bp : p a+p b=1 := by linarith [pairSum p np sp,pairSum q nq sq]
      have bq : q a+q b=1 := by linarith
      exact Or.inr ⟨a,b,ab,by linarith,by linarith,fun i ia ib ↦
        ⟨outside np sp ab bp ia ib,outside nq sq ab bq ia ib⟩⟩
    · rintro (rfl|⟨a,b,ab,qa,qb,off⟩); · rfl
      have total : (∑ i ∈ ({a,b} : Finset I),p i)=∑ i,p i := by
        apply sum_subset (subset_univ _); intro i _ h
        obtain ⟨ia,ib⟩ := (show i≠a ∧ i≠b by simpa using h)
        exact (off i ia ib).1
      simp [ab,sp] at total; funext i; by_cases ia : i=a
      · subst i; dsimp [report]
        rw [qa,show 1-p a=p b by linarith,show 1-p b=p a by linarith,mul_comm]
      by_cases ib : i=b
      · subst i; dsimp [report]
        rw [qb,show 1-p a=p b by linarith,show 1-p b=p a by linarith,mul_comm]
      simp [report,(off i ia ib).1,(off i ia ib).2]
  refine ⟨char,?_⟩; intro pos; rw [char]; constructor
  · rintro (eq|⟨a,b,ab,_,_,off⟩); · exact eq
    have sub : univ.filter (fun i ↦ 0<p i) ⊆ ({a,b} : Finset I) := by
      intro i hi; by_contra h; obtain ⟨ia,ib⟩ := (show i≠a ∧ i≠b by simpa using h)
      have lt := (mem_filter.mp hi).2; rw [(off i ia ib).1] at lt; exact lt_irrefl _ lt
    have h := card_le_card sub; simp [ab] at h; omega
  · exact Or.inl

end MathlibExt.Probability.DiscordantFirstLabelReconstruction
