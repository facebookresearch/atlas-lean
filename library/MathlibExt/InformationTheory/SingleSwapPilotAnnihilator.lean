/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.DiscreteGaussianFreeField
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Calibrating an unknown single swap from pilot means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed received words, pp. 132–134; §3.5.4, finite sampling, pp. 68–69. Vadhan describes
coordinatewise word comparison and sampling. The transposition design criterion and explicit
indistinguishable rates are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleSwapPilotAnnihilator
open Finset
variable {I : Type*} [Fintype I]

open Classical in
/-- **Change of coordinate mean under a single random swap.** The table assigns
one probability to each unordered pair, represented symmetrically with zero diagonal. The
unused probability is the identity move. A known real score may be attached to each pilot symbol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed received words, pp. 132–134; §3.5.4, finite sampling, pp. 68–69. Vadhan compares
finite words by coordinates. The per-site mean shift is the conductance Laplacian on the complete graph.
-/
noncomputable abbrev drift (W : I → I → ℝ) (f : I → ℝ) i :=
  WantedExt.Probability.DiscreteGaussianFreeField.laplacian (⊤ : SimpleGraph I) W f i

private lemma drift_eq_sum (W : I → I → ℝ) (f : I → ℝ) (i : I) :
    drift W f i = ∑ j, W i j * (f j - f i) := by
  classical
  unfold drift WantedExt.Probability.DiscreteGaussianFreeField.laplacian
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp
  · simp [SimpleGraph.top_adj, h]

/-- **Exactly the pilots spanning modulo constants identify every single-swap law.**
On a finite set of sites, all nonnegative symmetric edge-probability tables with zero diagonal
and total unordered mass at most one are eligible. Their coordinate means on the supplied
pilots identify every table iff no nonzero vector is orthogonal to every pilot and to the
constant vector. An invisible direction yields two valid probability tables, rather than
only a signed formal perturbation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, indexed received words, pp. 132–134; §3.5.4, finite sampling, pp. 68–69. Vadhan uses
probabilities of changes at indexed sites. The pilot criterion and normalized ambiguity
construction are proved here. -/
theorem criterion {J : Type*} (f : J → I → ℝ) :
    let eligible := fun W : I → I → ℝ ↦ (∀ i,W i i=0) ∧ (∀ i j,W i j=W j i) ∧
      (∀ i j,0 ≤ W i j) ∧ (∑ i,∑ j,W i j) ≤ 2
    ((∀ W V,eligible W → eligible V → (∀ a i,drift W (f a) i=drift V (f a) i) → W=V) ↔
      ∀ z : I → ℝ,(∑ i,z i)=0 → (∀ a,(∑ i,z i*f a i)=0) → z=0) := by
  classical
  intro eligible
  constructor
  · intro id z total ortho; by_contra ne
    let E := fun i j ↦ if i=j then 0 else z i*z j
    let N := fun i j ↦ |E i j|
    let c := 1+(∑ i,∑ j,2*N i j)
    have nn i j : 0 ≤ N i j := abs_nonneg _
    have sumNN : 0 ≤ ∑ i,∑ j,2*N i j :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by positivity [nn i j]
    have pc : 0 < c := by dsimp only [c]; linarith
    have sym i j : E i j=E j i := by
      by_cases e : i=j
      · subst j; rfl
      · simp [E,e,Ne.symm e,mul_comm]
    have elig (s : ℝ) (hs : s=0 ∨ s=1) : eligible (fun i j ↦ (N i j+s*E i j)/c) := by
      refine ⟨fun i ↦ by simp [N,E],fun i j ↦ by dsimp [N]; rw [sym i j],?_,?_⟩
      · intro i j; apply div_nonneg _ pc.le; rcases hs with rfl|rfl <;> dsimp [N] <;>
          linarith [neg_abs_le (E i j),abs_nonneg (E i j)]
      · simp_rw [← sum_div]; apply (div_le_iff₀ pc).mpr
        have le : (∑ i,∑ j,(N i j+s*E i j)) ≤ ∑ i,∑ j,2*N i j := by
          apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; rcases hs with rfl|rfl <;>
            dsimp [N] <;> linarith [abs_nonneg (E i j),le_abs_self (E i j)]
        dsimp only [c]; linarith
    have obs a i : drift E (f a) i=0 := by
      have term j : E i j*(f a j-f a i)=z i*(z j*f a j-z j*f a i) := by
        by_cases eq : i=j
        · subst j; simp
        · simp [E,eq]; ring
      rw [drift_eq_sum]; simp_rw [term,← mul_sum,sum_sub_distrib,← sum_mul,total,ortho,
        zero_mul,sub_zero,mul_zero]
    let W := fun i j ↦ (N i j+0*E i j)/c
    let V := fun i j ↦ (N i j+1*E i j)/c
    have agree a i : drift W (f a) i=drift V (f a) i := by
      have o := obs a i; rw [drift_eq_sum] at o
      rw [drift_eq_sum, drift_eq_sum]; dsimp only [W,V]; simp only [zero_mul,add_zero,one_mul,div_mul_eq_mul_div,
        add_mul,add_div,sum_add_distrib,← sum_div,o,zero_div,add_zero]
    have eq := id W V (elig 0 (Or.inl rfl)) (elig 1 (Or.inr rfl)) agree
    obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by simpa [funext_iff] using ne
    have others j (hj : j≠i) : z j=0 := by
      have q := congrFun (congrFun eq i) j; dsimp only [W,V] at q; field_simp [pc.ne'] at q
      have e : E i j=0 := by linarith only [q]
      exact (mul_eq_zero.mp (by simpa [E,hj.symm] using e : z i*z j=0)).resolve_left hi
    have s := sum_eq_single i (fun j _ hj ↦ others j hj) (fun h ↦ (h (mem_univ i)).elim)
    exact hi (s.symm.trans total)
  · intro basis W V w v obs; funext i
    let q := fun j ↦ W i j-V i j; let z := fun j ↦ q j-(if j=i then ∑ k,q k else 0)
    have s : (∑ j,z j)=0 := by simp [z,sum_sub_distrib]
    have orth a : (∑ j,z j*f a j)=0 := by
      have h := obs a i; rw [drift_eq_sum, drift_eq_sum] at h
      dsimp [z,q]
      simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
      simp only [mul_sub,sum_sub_distrib,← sum_mul] at h; linarith only [h]
    have zz := basis z s orth; funext j; by_cases eq : j=i
    · subst j; rw [w.1,v.1]
    · exact sub_eq_zero.mp (by simpa [z,q,eq] using congrFun zz j)

end MathlibExt.InformationTheory.SingleSwapPilotAnnihilator
