/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.UnorderedProductSquareRootRepair
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification from anonymous independent pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, laws of finite observations, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite
observation laws. The symmetrized two-source model, realization test and identifiability statement
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnlabelledIndependentPairLaw
open Finset
variable {I : Type*} [Fintype I]

/-- **Symmetrized independent pair.** Draw independently from two finite sources
and apply an independent fair swap. The diagonal is unchanged, and an unordered off-diagonal
pair is represented by its total mass split equally between the two orders.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, laws of finite observations, Definition 6.2 and Lemma 6.3, p. 169. Vadhan discusses laws
of finite observations. The observation that hides the order of independent draws is
`UnorderedProductSquareRootRepair.panel`, abbreviated here. -/
noncomputable abbrev table (p q : I → ℝ) (i j : I) :=
  MathlibExt.Probability.UnorderedProductSquareRootRepair.panel p q i j

/-- **Realizability and source identification from hidden order.** For a normalized
symmetric pair table with row marginal $m$, the table comes from two independent draws
with hidden order exactly when its defect from $m\otimes m$ has a real outer-product
factor $d\otimes d$ with $|d_i|\le m_i$ and zero sum. The factors give source laws
$m+d$ and $m-d$. Any other normalized nonnegative source pair is identical to the first
up to one global exchange; signs cannot be selected independently at different labels.
The algebraic equivalence also tests input tables not assumed symmetric in advance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, laws of finite observations, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares
distributions of finite observations. The realizability test and recovery up to source exchange
are proved here. -/
theorem recognize (T : I → I → ℝ) (norm : (∑ i, ∑ j, T i j) = 1) :
    let law := fun (p : I → ℝ) ↦ (∀ i,0≤p i) ∧ (∑ i,p i)=1
    let m := fun i ↦ ∑ j,T i j
    ((∃ p q,law p ∧ law q ∧ T=table p q) ↔ ∃ d : I → ℝ,(∑ i,d i)=0 ∧
      (∀ i,|d i|≤m i) ∧ ∀ i j,m i*m j-T i j=d i*d j) ∧
      ∀ p q u v,law p → law q → law u → law v → T=table p q → T=table u v →
        (p=u ∧ q=v) ∨ (p=v ∧ q=u) := by
  intro law m
  let dif := fun (p q : I → ℝ) i ↦ (p i-q i)/2
  have row (p q : I → ℝ) (hp : law p) (hq : law q) (t : T=table p q) i : m i=(p i+q i)/2 := by
    dsimp [m]; rw [t]; dsimp [table,UnorderedProductSquareRootRepair.panel]
    rw [← sum_div,sum_add_distrib,← mul_sum,← mul_sum,hp.2,hq.2]; ring
  have factor p q (hp : law p) (hq : law q) (t : T=table p q) i j :
      m i*m j-T i j=dif p q i*dif p q j := by
    rw [row _ _ hp hq t i,row _ _ hp hq t j,t]
    dsimp [table,UnorderedProductSquareRootRepair.panel,dif]; ring
  constructor
  · constructor
    · rintro ⟨p,q,hp,hq,t⟩; refine ⟨dif p q,?_,?_,factor _ _ hp hq t⟩
      · dsimp [dif]; rw [← sum_div,sum_sub_distrib,hp.2,hq.2]; norm_num
      · intro i; rw [row _ _ hp hq t,abs_le]; dsimp [dif]; constructor <;> linarith [hp.1 i,hq.1 i]
    · rintro ⟨d,ds,cap,f⟩; refine ⟨fun i ↦ m i+d i,fun i ↦ m i-d i,?_,?_,?_⟩
      · exact ⟨fun i ↦ by linarith [(abs_le.mp (cap i)).1],by
          rw [sum_add_distrib,ds,add_zero]; exact norm⟩
      · exact ⟨fun i ↦ by linarith [(abs_le.mp (cap i)).2],by
          rw [sum_sub_distrib,ds,sub_zero]; exact norm⟩
      · funext i j; dsimp only [table,UnorderedProductSquareRootRepair.panel]; linarith [f i j]
  · intro p q u v hp hq hu hv t t'
    have sums i : p i+q i=u i+v i := by linarith [row _ _ hp hq t i,row _ _ hu hv t' i]
    have gram i j : (p i-q i)*(p j-q j)=(u i-v i)*(u j-v j) := by
      have h := (factor _ _ hp hq t i j).symm.trans (factor _ _ hu hv t' i j)
      dsimp [dif] at h; linarith
    by_cases nz : ∃ i,p i≠q i
    · obtain ⟨i,ne⟩ := nz
      have sqr := gram i i
      rcases mul_eq_zero.mp
        (show (p i-q i-(u i-v i))*(p i-q i+(u i-v i))=0 by nlinarith) with same|neg
      · have delta j : p j-q j=u j-v j := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr ne); have h := gram i j
          rwa [show u i-v i=p i-q i by linarith] at h
        exact Or.inl ⟨funext fun j ↦ by linarith [sums j,delta j],
          funext fun j ↦ by linarith [sums j,delta j]⟩
      · have delta j : p j-q j= -(u j-v j) := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr ne); have h := gram i j
          rw [show u i-v i= -(p i-q i) by linarith] at h; linarith
        exact Or.inr ⟨funext fun j ↦ by linarith [sums j,delta j],
          funext fun j ↦ by linarith [sums j,delta j]⟩
    · push Not at nz; have same j : u j=v j := by
        have h := gram j j; rw [nz j,sub_self,zero_mul] at h; nlinarith [sq_nonneg (u j-v j)]
      exact Or.inl ⟨funext fun j ↦ by linarith [sums j,nz j,same j],
        funext fun j ↦ by linarith [sums j,nz j,same j]⟩

end MathlibExt.Probability.UnlabelledIndependentPairLaw
