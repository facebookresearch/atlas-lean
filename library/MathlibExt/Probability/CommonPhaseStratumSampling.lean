/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Shared phases and cyclic offsets for stratified samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan computes sampling variance under pairwise independence. Here the only randomness
once offsets have been fixed is one shared phase, and the averaging argument selects the offsets.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonPhaseStratumSampling
open Finset
variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]

/-- **Risk summed across common phases.** Each row is a stratum of centered scores on
a finite additive phase group. With offsets $d_i$ fixed, one uniform phase $t$ selects
column $t+d_i$ in every row. The numerator of mean squared error is the sum over $t$ of
the squared total score. Weights may already be included in the scores.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. The source samples oracle values for a mean. Here each stratum is sampled once but all
strata share their phase. -/
noncomputable def risk (f : I → G → ℝ) (d : I → G) := ∑ t : G,(∑ i,f i (t+d i))^2

/-- **Averaging offsets recovers independent-phase risk.** For centered finite stratum
rows on a finite abelian group, the average shared-phase risk numerator over all offset
tables is the sum of the individual squared-score sums. Thus at least one fixed table of
offsets performs no worse than independent phases, although it uses only one random group
element per run. All normalizers are kept outside the sums; dividing by the group size
turns a risk numerator into expected squared error. Merely taking every offset zero does
not in general have this guarantee.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp.
68–69. Vadhan uses lack of cross-correlation under independent sampling. The offset identity and
existence of a fixed common-phase arrangement are derived here. -/
theorem averaged (f : I → G → ℝ) (center : ∀ i, (∑ t, f i t) = 0) :
    let D := Fintype.card (I → G); let target := ∑ i,∑ t,(f i t)^2
    (∑ d : I → G,risk f d)=(D:ℝ)*target ∧ ∃ d,risk f d ≤ target := by
  classical
  intro D target
  have shift t (g : G → ℝ) : (∑ x,g (t+x))=∑ x,g x := Equiv.sum_comp (Equiv.addLeft t) g
  have cross (i j : I) (ne : i ≠ j) (t : G) : (∑ d : I → G,f i (t+d i)*f j (t+d j))=0 := by
    let e := Equiv.piSplitAt i (fun _ : I ↦ G)
    rw [← e.symm.sum_comp,Fintype.sum_prod_type,sum_comm]; apply sum_eq_zero; intro rest _
    simp only [e,Equiv.piSplitAt_symm_apply,dite_true,dite_eq_right (Ne.symm ne)]
    rw [← sum_mul,shift,center,zero_mul]
  have diag (i : I) : (∑ d : I → G,∑ t,(f i (t+d i))^2)=(D:ℝ)*∑ t,(f i t)^2 := by
    have equal (d : I → G) : (∑ t,(f i (t+d i))^2)=∑ t,(f i t)^2 :=
      Equiv.sum_comp (Equiv.addRight (d i)) (fun t ↦ (f i t)^2)
    simp_rw [equal,sum_const,card_univ,nsmul_eq_mul]; rfl
  have eq : (∑ d : I → G,risk f d)=(D:ℝ)*target := by
    have localEq t : (∑ d : I → G,(∑ i,f i (t+d i))^2)=∑ i,∑ d : I → G,(f i (t+d i))^2 := by
      simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
      rw [sum_comm,sum_eq_single i]
      · intro j _ ne; exact cross i j (Ne.symm ne) t
      · simp
    dsimp only [risk,target]; rw [sum_comm]; simp_rw [localEq]; rw [sum_comm,mul_sum]
    apply sum_congr rfl; intro i _; rw [sum_comm]; exact diag i
  refine ⟨eq,?_⟩; by_contra! none
  have strict := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (I → G)).Nonempty)
    (fun d _ ↦ none d)
  simp only [sum_const,card_univ,nsmul_eq_mul] at strict
  change (D:ℝ)*target < _ at strict; linarith

end MathlibExt.Probability.CommonPhaseStratumSampling
