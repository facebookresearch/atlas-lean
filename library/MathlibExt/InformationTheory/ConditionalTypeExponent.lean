/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MethodOfTypes
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real MathlibExt.InformationTheory.MethodOfTypes

private lemma type_fiber {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    (n : I → ℕ) (q : I → Y → ℝ) (s : (i : I) → Sym Y (n i)) :
    (∑ w : (i : I) → Fin (n i) → Y,
      if (fun i => seqType (w i)) = s then ∏ i, ∏ j, q i (w i j) else 0) =
      ∏ i, iidProb (q i) (typeClass (s i)) := by
  classical
  let a := fun i (z : Fin (n i) → Y) => if seqType z = s i then ∏ j, q i (z j) else 0
  have row i : iidProb (q i) (typeClass (s i)) = ∑ z, a i z := by
    simp only [iidProb,typeClass,sum_filter,a]
  simp_rw [row];rw [Fintype.prod_sum]
  apply sum_congr rfl;intro w _;dsimp only [a]
  rw [Fintype.prod_ite_zero];by_cases h : (fun i => seqType (w i))=s
  · have h' i : seqType (w i)=s i := congrFun h i
    simp [h']
  · have h' : ¬∀ i,seqType (w i)=s i := fun g => h (funext g)
    simp [h,h']

/-- **The least conditional type divergence controls fixed-composition event probabilities.**
Group the uses of a finite channel by input letter $i$, with $n_i>0$ positions in each
row. Independently draw outputs with positive row probabilities $q_i$. For any nonempty
family $G$ of row-type profiles, let $J$ minimize $\sum_i n_iD(s_i\Vert q_i)$ over $G$,
using empirical distributions and natural logarithms. With $C=\prod_i(n_i+1)^{|Y|}$, the
probability that the row-type profile lies in $G$ is between $e^{-J}/C$ and $|G|e^{-J}$.
Thus its log differs from $-J$ by at most $\log C$. The product law of the outputs also has
total mass $1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.13, p. 332, asks for the conditional large-deviation
exponent of a fixed-composition channel score. The finite-block bounds over attainable types
are proved here; no approximation by a continuous constrained minimizer is assumed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_type_exponent {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y] (n : I → ℕ) (hn : ∀ i, 0 < n i)
    (q : I → Y → ℝ) (hq : ∀ i y, 0 < q i y)
    (qn : ∀ i, ∑ y, q i y = 1) (G : Finset ((i : I) → Sym Y (n i))) (hG : G.Nonempty) :
    let m := fun (w : (i : I) → Fin (n i) → Y) => ∏ i, ∏ j, q i (w i j)
    let P := ∑ w, if (fun i => seqType (w i)) ∈ G then m w else 0
    let E := fun s : (i : I) → Sym Y (n i) => ∑ i, (n i:ℝ) *
      ∑ y, empirical (s i) y * log (empirical (s i) y/q i y)
    let C := ∏ i, ((n i:ℝ)+1)^Fintype.card Y
    (∑ w,m w)=1 ∧ ∃ t ∈ G, (∀ s ∈ G,E t ≤ E s) ∧ exp (-E t)/C ≤ P ∧
      P ≤ G.card*exp (-E t) ∧ |log P + E t| ≤ log C := by
  classical
  intro m P E C
  have one i : (∑ w : Fin (n i) → Y,∏ j,q i (w j))=1 := by
    rw [← Fintype.prod_sum];simp [qn]
  refine ⟨?_,?_⟩
  · dsimp only [m]
    rw [← Fintype.prod_sum (fun i (z : Fin (n i) → Y) => ∏ j,q i (z j))]
    simp only [one,prod_const_one]
  obtain ⟨t,ht,least⟩ := G.exists_min_image E hG
  let S := fun (s : (i : I) → Sym Y (n i)) => ∏ i,iidProb (q i) (typeClass (s i))
  have prob : P=∑ s ∈ G,S s := by
    dsimp only [S];simp_rw [← type_fiber];rw [sum_comm];apply sum_congr rfl;intro w _
    dsimp only [m]
    simp [eq_comm (a := (fun i => seqType (w i)))]
  have sn (s) : 0 ≤ S s := prod_nonneg fun i _ => iidProb_nonneg (fun y => (hq i y).le) _
  have up s : S s ≤ exp (-E s) := by
    dsimp only [S,E];rw [← sum_neg_distrib,exp_sum];apply prod_le_prod₀ (fun i _ =>
      iidProb_nonneg (fun y => (hq i y).le) _) (fun i _ => ?_)
    simpa only [neg_mul] using iidProb_typeClass_le_exp (hn i).ne' (s i) (fun y => (hq i y).le)
  have cp : 0<C := prod_pos fun i _ => pow_pos (by positivity) _
  have low : exp (-E t)/C ≤ P := by
    apply (div_le_iff₀ cp).mpr;rw [mul_comm,prob]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (fun s _ => sn s) ht) cp.le)
    dsimp only [C,S,E];rw [← prod_mul_distrib,← sum_neg_distrib,exp_sum]
    apply prod_le_prod₀ (fun i _ => (exp_pos _).le) (fun i _ => ?_)
    simpa only [neg_mul] using exp_le_pow_mul_iidProb_typeClass (hn i).ne' (t i)
      (fun y => (hq i y).le) (fun y _ => hq i y)
  have upper : P≤G.card*exp (-E t) := by
    rw [prob];calc _ ≤ ∑ _s ∈ G, exp (-E t) := sum_le_sum fun s hs =>
                       (up s).trans (exp_le_exp.mpr (neg_le_neg (least s hs)))
                   _ = _ := by simp [nsmul_eq_mul]
  refine ⟨t,ht,least,low,upper,?_⟩
  have gp : (G.card:ℝ)≤C := by
    have h := card_le_univ G
    rw [Fintype.card_pi] at h
    apply (Nat.cast_le.mpr h).trans
    push_cast;apply prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => ?_)
    exact_mod_cast (card_sym_le_pow (α := Y) (n := n i))
  have lp := log_le_log (div_pos (exp_pos _) cp) low
  have hi := log_le_log ((div_pos (exp_pos _) cp).trans_le low)
    (upper.trans (mul_le_mul_of_nonneg_right gp (exp_pos _).le))
  rw [log_div (exp_ne_zero _) cp.ne', log_exp] at lp
  rw [log_mul cp.ne' (exp_ne_zero _),log_exp] at hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end InformationTheory
