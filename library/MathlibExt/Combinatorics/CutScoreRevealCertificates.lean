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
# Certificates for the exact score of a partially revealed cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut objective and random vertex labels, pp. 31–32; §3.4, fixing coin prefixes, pp. 59–60.
Vadhan counts edges between different labels and considers fixing random bits. The certificate for
arbitrary completions of a partial labeling is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CutScoreRevealCertificates
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Weighted score of a cut.** Sum the weights of ordered crossing pairs and divide
by two, so a symmetric edge contributes its weight just once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut objective and random vertex labels, pp. 31–32; §3.4, fixing coin prefixes, pp. 59–60.
Vadhan considers the size of a cut under vertex labels. This weighted finite score is defined
here. -/
noncomputable def score (W : V → V → ℝ) (c : V → Bool) :=
  (∑ i,∑ j,if c i=c j then 0 else W i j)/2

/-- **Exact certificates among the revealed vertices.** For a symmetric real weight
table with zero diagonal, hide any subset of the labels of a fixed cut. Its score is fixed
by the remaining labels exactly when each hidden vertex individually has zero flip gain and
all edges internal to the hidden set have zero weight. The formula also gives the exact
score change for each simultaneous flip, not just a worst-case bound. The weights may be signed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut objective and random vertex labels, pp. 31–32; §3.4, fixing coin prefixes, pp. 59–60.
Vadhan studies cuts and fixing partial random choices. The flip interaction and characterization
of every score-preserving subcube are proved here. -/
theorem certificate (W : V → V → ℝ) (symm : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0)
    (c : V → Bool) (U : Finset V) :
    let b := fun i j ↦ if c i=c j then W i j else -W i j
    let g := fun i ↦ ∑ j,b i j
    let flip := fun (T : Finset V) i ↦ if i∈T then !(c i) else c i
    (∀ T,score W (flip T)-score W c=(∑ i ∈ T,g i)-∑ i ∈ T,∑ j ∈ T,b i j) ∧
      ((∀ y,(∀ i,i∉U → y i=c i) → score W y=score W c) ↔
        (∀ i∈U,g i=0) ∧ ∀ i∈U,∀ j∈U,i≠j → W i j=0) := by
  classical
  intro b g flip; have sym i j : b i j=b j i := by
    simp only [b,symm i j,eq_comm (a := c i) (b := c j)]
  have z i : b i i=0 := by simp [b,diag]
  have eqn (T : Finset V) : score W (flip T)-score W c=(∑ i ∈ T,g i)-∑ i ∈ T,∑ j ∈ T,b i j := by
    let d := fun i ↦ if i∈T then (1:ℝ) else 0
    have cell i j : (if flip T i=flip T j then 0 else W i j)-(if c i=c j then 0 else W i j)=
        d i*b i j+d j*b j i-2*(d i*(d j*b i j)) := by
      rw [sym j i]; by_cases a : i∈T <;> by_cases e : j∈T <;> cases h : c i <;> cases k : c j <;>
        simp [flip,d,b,a,e,h,k] <;> ring
    have lin : (∑ i,∑ j,d i*b i j)=∑ i ∈ T,g i := by
      simp_rw [← mul_sum]; change (∑ i,d i*g i)=_; dsimp [d]; simp [ite_mul]
    have cross : (∑ i,∑ j,d i*(d j*b i j))=∑ i ∈ T,∑ j ∈ T,b i j := by
      simp_rw [← mul_sum]; dsimp only [d]; simp [ite_mul]
    have l := sum_congr (s₁ := univ) rfl (fun i _ ↦ sum_congr (s₁ := univ) rfl (fun j _ ↦ cell i j))
    simp only [sum_sub_distrib,sum_add_distrib] at l
    have extract : (∑ i,∑ j,2*(d i*(d j*b i j)))=2*(∑ i,∑ j,d i*(d j*b i j)) := by
      simp only [mul_sum]
    rw [extract] at l
    have swap : (∑ i,∑ j,d j*b j i)=∑ i ∈ T,g i := by rw [sum_comm]; exact lin
    dsimp only [score]; linear_combination (l+lin+swap-2*cross)/2
  refine ⟨eqn,?_⟩
  have localTest : (∀ y,(∀ i,i∉U → y i=c i) → score W y=score W c) ↔
      ∀ T ⊆ U,score W (flip T)-score W c=0 := by
    constructor
    · intro all T sub; apply sub_eq_zero.mpr; apply all; intro i hi
      have out : i∉T := fun h ↦ hi (sub h)
      simp [flip,out]
    · intro all y same; let T := univ.filter (fun i ↦ y i≠c i)
      have sub : T⊆U := by intro i h; by_contra no; exact (mem_filter.mp h).2 (same i no)
      have eq : y=flip T := by funext i; cases a : y i <;> cases e : c i <;> simp [T,flip,a,e]
      rw [eq]; exact sub_eq_zero.mp (all T sub)
  rw [localTest]; simp_rw [eqn]; constructor
  · intro all; have neutral i (hi : i∈U) : g i=0 := by
      simpa [z] using all {i} (singleton_subset_iff.mpr hi)
    refine ⟨neutral,?_⟩; intro i hi j hj ne
    have h := all {i,j} (insert_subset hi (singleton_subset_iff.mpr hj))
    simp [ne,z,neutral i hi,neutral j hj,sym j i] at h
    by_cases q : c i=c j <;> simp [b,q] at h <;> linarith
  · rintro ⟨neutral,edges⟩ T sub; have v i (hi : i∈T) j (hj : j∈T) : b i j=0 := by
      by_cases e : i=j; · subst j; exact z i
      simp [b,edges i (sub hi) j (sub hj) e]
    rw [sum_eq_zero (fun i hi ↦ neutral i (sub hi)),
      sum_eq_zero (fun i hi ↦ sum_eq_zero (v i hi)),sub_self]

end MathlibExt.Combinatorics.CutScoreRevealCertificates
