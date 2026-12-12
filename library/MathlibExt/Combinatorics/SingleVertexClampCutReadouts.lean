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
# Reconstruction from one-vertex cut clamps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, randomized cut labels, pp. 31–32. Vadhan sums expected crossing contributions for random
labels. The biased clamp experiment and exact null directions are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SingleVertexClampCutReadouts
open Finset
variable {I : Type*} [Fintype I]

/-- **Expected weighted cut for independent signs.** On a finite graph with a symmetric
zero-diagonal weight table, sum over ordered pairs
and divide by four to count each undirected edge once and convert sign correlation to
crossing probability. A loopless symmetric weight table is used in the identification result.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, randomized cut labels, pp. 31–32. Vadhan obtains a cut expectation from individual edges.
This biased-sign score is defined here. -/
noncomputable def score (W : I → I → ℝ) (p : I → ℝ) := (∑ i,∑ j,W i j*(1-p i*p j))/4

/-- **Single-vertex clamps identify all neighbor sums and all biases at nonneutral vertices;
ambiguity is exactly a kernel perturbation supported on neutral vertices.**
Observe the baseline score and the scores when each one vertex is forced in turn to either
sign. On a known symmetric loopless weighted graph these reports determine every weighted
neighbor sum. Where that sum is nonzero they also determine the original mean at the vertex.
These conditions are sufficient: two tables are indistinguishable precisely when their
bias difference lies in the weight matrix kernel and is supported on the neutral vertices.
For an independent sign law each bias lies in the unit sign interval; the identities extend
to arbitrary real biases and weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, randomized cut labels, pp. 31–32. Vadhan computes cut scores from differing vertex
labels. This one-vertex intervention and complete identifiability criterion are proved here. -/
theorem clamps [DecidableEq I] (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i)
    (loop : ∀ i, W i i = 0) (p q : I → ℝ) :
    let N := fun (r : I → ℝ) i ↦ ∑ j,W i j*r j
    let pin := fun (r : I → ℝ) i (s : ℝ) ↦ score W (Function.update r i s)
    (∀ i s,2*(pin p i s-score W p)=(p i-s)*N p i) ∧
      ((score W p=score W q ∧ ∀ i,pin p i 1=pin q i 1 ∧ pin p i (-1)=pin q i (-1)) ↔
        N p=N q ∧ ∀ i,N p i≠0 → p i=q i) := by
  classical
  intro N pin
  let E := fun (r s : I → ℝ) ↦ ∑ i,∑ j,W i j*r i*s j
  have form (r : I → ℝ) : 4*score W r=(∑ i,∑ j,W i j)-E r r := by
    dsimp [score,E]; simp_rw [mul_sub,mul_one,sum_sub_distrib,mul_assoc]; ring
  have dot (r s : I → ℝ) : E r s=∑ i,r i*N s i := by
    dsimp [E,N]; simp_rw [mul_sum]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have symmetric (r s : I → ℝ) : E r s=E s r := by
    dsimp [E]; rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [sym j i]; ring
  have change1 (r s : I → ℝ) i v : E (Function.update r i v) s-E r s=(v-r i)*N s i := by
    rw [dot,dot,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ i)]
    · simp [sub_mul]
    · intro j _ ji; simp [Function.update_of_ne ji]
  have change2 (r : I → ℝ) i v : 2*(pin r i v-score W r)=(r i-v)*N r i := by
    let f := Function.update r i v
    have same : N f i=N r i := by
      apply sum_congr rfl; intro j _; by_cases ji : j=i
      · subst j; simp [loop]
      · simp [f,Function.update_of_ne ji]
    have a := change1 r f i v; change E f f-E r f=_ at a
    have b := change1 r r i v; change E f r-E r r=_ at b
    rw [same] at a; rw [symmetric r f] at a; change 2*(score W f-score W r)=_
    linarith only [a,b,form f,form r]
  refine ⟨change2 p,⟨?_,?_⟩⟩
  · rintro ⟨base,h⟩; have pw i := change2 p i 1; have mw i := change2 p i (-1)
    have eqN i : N p i=N q i := by
      have a := pw i; have b := mw i; rw [base,(h i).1] at a; rw [base,(h i).2] at b
      linarith only [a,b,change2 q i 1,change2 q i (-1)]
    refine ⟨funext eqN,?_⟩; intro i nz; apply mul_right_cancel₀ nz
    have a := pw i; have b := change2 q i 1; rw [base,(h i).1] at a; rw [← eqN i] at b
    linarith only [a,b]
  · rintro ⟨eq,atNon⟩; have prod i : p i*N p i=q i*N q i := by
      by_cases z : N p i=0; · rw [← eq,z,mul_zero,mul_zero]
      rw [atNon i z,eq]
    have base : score W p=score W q := by
      have e : E p p=E q q := by rw [dot,dot,sum_congr rfl (fun i _ ↦ prod i)]
      linarith only [e,form p,form q]
    refine ⟨base,?_⟩; intro i; have hit s : pin p i s=pin q i s := by
      have a := change2 p i s; have b := change2 q i s; have c := prod i
      rw [eq] at a c; linarith only [a,b,c,base]
    exact ⟨hit 1,hit (-1)⟩

end MathlibExt.Combinatorics.SingleVertexClampCutReadouts
