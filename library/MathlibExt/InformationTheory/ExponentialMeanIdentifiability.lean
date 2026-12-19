/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteExponentialFamily
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace InformationTheory

open Finset Real MathlibExt.Probability.FiniteExponentialFamily

/-- **The mean identifies a finite exponential law even in a redundant parametrization.**
On a nonempty finite alphabet let the mass at $x$ be proportional to
$\exp\langle\phi(x),\theta\rangle$. The inner product of two parameters' difference with
their mean difference equals the sum of their two directed KL divergences in nats, so it is
nonnegative. It is positive exactly when $\langle\phi(x), a-b\rangle$ depends on $x$, where
$a,b$ are the two parameters. Equal means are equivalent to identical laws, and both hold
exactly when $\langle\phi(x), a-b\rangle$ does not depend on $x$; the statement does not
conclude $a = b$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, discussion of Theorem 15.16, (15.35)–(15.37), p. 310, states strict
monotonicity under an independence assumption on the statistics. The finite counting-measure
identity and the exact criterion in the redundant case are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_mean_identifiability {X E : Type*} [Fintype X] [Nonempty X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ : X → E) (a b : E) :
    let p := density φ a
    let q := density φ b
    let m := meanParameter φ a - meanParameter φ b
    let H := inner ℝ m (a-b)
    let D := fun u v : X → ℝ => ∑ x, u x * log (u x / v x)
    let flat := ∃ c : ℝ, ∀ x, inner ℝ (φ x) (a-b) = c
    H = D p q + D q p ∧ 0 ≤ H ∧ (0 < H ↔ ¬flat) ∧
      (meanParameter φ a = meanParameter φ b ↔ p = q) ∧ (p = q ↔ flat) := by
  classical
  intro p q m H D flat
  let h := fun x => inner ℝ (φ x) (a-b)
  let c := logPartition φ a-logPartition φ b
  have pa := density_pos_and_sum_eq_one φ a
  have pb := density_pos_and_sum_eq_one φ b
  change (∀ x,0 < p x) ∧ ∑ x,p x=1 at pa
  change (∀ x,0 < q x) ∧ ∑ x,q x=1 at pb
  have logr x : log (p x)-log (q x)=h x-c := by
    dsimp only [p,q,density,h,c,logPartition]
    rw [log_div (exp_pos _).ne' (partitionSum_pos φ a).ne',
      log_div (exp_pos _).ne' (partitionSum_pos φ b).ne',log_exp,log_exp,inner_sub_right];ring
  have dual : H=∑ x,(p x-q x)*h x := by
    dsimp only [H,m,meanParameter];rw [inner_sub_left,sum_inner,sum_inner]
    simp only [real_inner_smul_left,sub_mul,sum_sub_distrib,h,p,q]
  let g := fun x => (p x-q x)*(log (p x)-log (q x))
  have sumg : (∑ x,g x) = H := by
    rw [dual];dsimp only [g];simp_rw [logr,mul_sub];rw [sum_sub_distrib,← sum_mul,
      sum_sub_distrib,pa.2,pb.2,sub_self,zero_mul,sub_zero]
  have non x : 0 ≤ g x := by
    rcases le_total (q x) (p x) with hh | hh
    · exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (log_le_log (pb.1 x) hh))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh)
        (sub_nonpos.mpr (log_le_log (pa.1 x) hh))
  have Hz : H=0 ↔ p=q := by
    rw [← sumg,sum_eq_zero_iff_of_nonneg (fun x _ => non x)]
    constructor
    · intro all;funext x
      rcases mul_eq_zero.mp (all x (mem_univ _)) with e | e
      · exact sub_eq_zero.mp e
      · exact log_injOn_pos (pa.1 x) (pb.1 x) (sub_eq_zero.mp e)
    · intro eq x _;simp only [g,eq,sub_self,zero_mul]
  have id : H=D p q+D q p := by
    rw [← sumg];dsimp only [D];rw [← sum_add_distrib];apply sum_congr rfl;intro x _
    rw [log_div (pa.1 x).ne' (pb.1 x).ne',log_div (pb.1 x).ne' (pa.1 x).ne'];dsimp only [g];ring
  have eqFlat : p=q ↔ flat := by
    constructor
    · intro e;refine ⟨c,fun x => ?_⟩;have l := logr x
      rw [e,sub_self] at l;exact sub_eq_zero.mp l.symm
    · rintro ⟨d,hd⟩;apply Hz.mp;rw [dual]
      change ∀ x,h x=d at hd
      simp_rw [hd];rw [← sum_mul,sum_sub_distrib,pa.2,pb.2,sub_self,zero_mul]
  have hpH := (sum_nonneg (fun x _ => non x)).trans_eq sumg
  refine ⟨id,hpH,?_,?_,eqFlat⟩
  · rw [← eqFlat,← Hz];exact ⟨fun z => z.ne',fun z => lt_of_le_of_ne hpH (Ne.symm z)⟩
  · constructor
    · intro e;apply Hz.mp;dsimp only [H,m];rw [e,sub_self];simp
    · intro e;change (∑ x,p x • φ x) = ∑ x,q x • φ x;rw [e]

end InformationTheory
