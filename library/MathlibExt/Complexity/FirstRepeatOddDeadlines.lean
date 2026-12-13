/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **Among odd deadlines, precisely a final segment can be strictly optimal for a
first-repeat audit.**
With sterile-to-productive odds $s>0$, a trial either alternates signs forever or gives iid
binary draws of bias $p$, with $v=p(1-p)$ strictly between zero and one quarter. Stop at the
first two equal consecutive signs or a deterministic deadline of at least two ticks. Reward
a detected repeat by one and charge a fixed positive price for each inspected tick. Index
an even deadline by $i$ for $2i+2$, and an odd deadline by $i$ for $2i+3$. The odd deadline
at $k$ is strictly better than every other deadline for some price if and only if
$2vs>(1-4v)v^{k+1}$. At equality it cannot be a strict winner. Scores below omit the
common first two ticks and multiply by $1+s$. On a productive trial the survival
probabilities after $2i+2$ and $2i+3$ ticks are $2v^{i+1}$ and $v^{i+1}$. The regression
counts real sign words where the first odd deadline fails this test and the next passes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The strict deadline exposure threshold is derived here. -/
theorem first_repeat_odd_deadlines (v s : ℝ) (pv : 0 < v) (cap : v < 1 / 4) (ps : 0 < s) (k : ℕ) :
    let x := fun i : ℕ => v^(i+1)
    let a := fun c i => x i-c*(s+2*x i)
    let b := fun c i => (1-2*v)*x i-c*(s+x i)
    let even := fun c n => ∑ i∈range n,(a c i+b c i)
    let score := fun c n (odd : Bool) => even c n+(if odd then a c n else 0)
    (∃ c>0,∀ i odd,i≠k ∨ odd=false → score c i odd<score c k true) ↔
      2*v*s>(1-4*v)*x k := by
  intro x a b even score
  have X i : 0<x i := pow_pos pv _
  have dec {i j : ℕ} (ij : i<j) : x j<x i :=
    pow_lt_pow_right_of_lt_one₀ pv (by linarith only [cap]) (by omega : i+1<j+1)
  let A := fun i => x i/(s+2*x i); let B := fun i => (1-2*v)*x i/(s+x i)
  have da i : 0<s+2*x i := by positivity [X i]
  have db i : 0<s+x i := add_pos ps (X i)
  have pos : 0<1-2*v := by linarith only [cap]
  have antA {i j : ℕ} (h : i<j) : A j<A i := (div_lt_div_iff₀ (da j) (da i)).mpr (by
    nlinarith only [mul_pos ps (sub_pos.mpr (dec h))])
  have antB {i j : ℕ} (h : i<j) : B j<B i := (div_lt_div_iff₀ (db j) (db i)).mpr (by
    nlinarith only [mul_pos (mul_pos pos ps) (sub_pos.mpr (dec h))])
  have cross i : A (i+1)<B i := by
    apply (div_lt_div_iff₀ (da _) (db _)).mpr; have step : x (i+1)=x i*v := pow_succ _ _
    rw [step]; nlinarith only [mul_pos (mul_pos ps (X i)) (show 0<1-3*v by linarith only [cap]),
      mul_pos (mul_pos pv (sq_pos_of_pos (X i))) (show 0<1-4*v by linarith only [cap])]
  have meet : B k<A k ↔ 2*v*s>(1-4*v)*x k := by
    rw [show (B k<A k) ↔ _ from div_lt_div_iff₀ (db k) (da k)]
    constructor
    · intro e; apply (mul_lt_mul_iff_right₀ (X k)).mp; nlinarith only [e]
    · intro e; nlinarith only [mul_pos (X k) (sub_pos.mpr e)]
  have plus c i : 0<a c i ↔ c<A i := by rw [lt_div_iff₀ (da i)]; exact sub_pos
  have minus c i : b c i<0 ↔ B i<c := by rw [div_lt_iff₀ (db i)]; exact sub_neg
  have next c i : even c (i+1)=even c i+(a c i+b c i) := sum_range_succ _ _
  constructor
  · rintro ⟨c,_,h⟩; have L := h k false (Or.inr rfl); have R := h (k+1) false (Or.inr rfl)
    simp only [score,Bool.false_eq_true,ite_false,ite_true,add_zero] at L R
    rw [next] at R; exact meet.mp (((minus c k).mp (by linarith only [R])).trans
      ((plus c k).mp (by linarith only [L])))
  · intro h; have gap := meet.mpr h; let c := (A k+B k)/2
    have low : B k<c := by dsimp only [c]; linarith only [gap]
    have high : c<A k := by dsimp only [c]; linarith only [gap]
    have price := (div_pos (mul_pos pos (X k)) (db k)).trans low
    have left i (h : i<k) : 0<a c i ∧ 0<b c i := by
      have e : A k≤A (i+1) := by
        rcases (Nat.succ_le_of_lt h).eq_or_lt with eq|lt; · exact le_of_eq (congrArg A eq.symm)
        exact (antA lt).le
      exact ⟨(plus _ _).mpr (high.trans (antA h)),sub_pos.mpr ((lt_div_iff₀ (db i)).mp
        (high.trans (e.trans_lt (cross i))))⟩
    have right i (h : k < i) : a c i<0 ∧ b c i<0 := by
      have e : A i≤A (k+1) := by
        rcases (Nat.succ_le_of_lt h).eq_or_lt with eq|lt; · exact le_of_eq (congrArg A eq.symm)
        exact (antA lt).le
      exact ⟨sub_neg.mpr ((div_lt_iff₀ (da i)).mp (e.trans_lt ((cross k).trans low))),
        (minus _ _).mpr ((antB h).trans low)⟩
    have up i j (ij : i≤j) (jk : j≤k) : even c i≤even c j := by
      induction j,ij using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        rw [next]; have z := left n (by omega); linarith only [ih (by omega),z.1,z.2]
    have down i j (ki : k < i) (ij : i≤j) : even c j≤even c i := by
      induction j,ij using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => rw [next]; have z := right n (by omega); linarith only [ih,z.1,z.2]
    have ak := (plus _ _).mpr high; have bk := (minus _ _).mpr low
    refine ⟨c,price,?_⟩; intro i odd ne
    rcases lt_trichotomy i k with lt|rfl|gt
    · have e := up (i+1) k (by omega) le_rfl; rw [next] at e; have z := left i lt
      cases odd <;> simp only [score,Bool.false_eq_true,ite_false,ite_true,add_zero] <;>
        linarith only [e,z.1,z.2,ak]
    · have oo := ne.resolve_left (by simp); subst odd; simpa [score] using ak
    · have e := down (k+1) i (by omega) (by omega); rw [next] at e; have z := right i gt
      cases odd <;> simp only [score,Bool.false_eq_true,ite_false,ite_true,add_zero] <;>
        linarith only [e,bk,z.1]

end MathlibExt.Probability
