/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Identifying a stochastic increment counter from its mean trajectory -/

@[expose] public section
namespace BirthTrace
open Finset

/-- **The expected terminal payoff recurses over a hold or an increment at the current level.**
For rates between zero and one these are ordinary probabilities; the rational
identities also hold for signed parameters. One update advances by at most one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
computations. The counter observable is local. Defined here. -/
def run (p f : Nat → ℚ) : Nat → Nat → ℚ
  | 0,i => f i | k+1,i => (1-p i)*run p f k i+p i*run p f k (i+1)

/-- **The time-indexed mean identifies exactly the reachable increment rates below the horizon.**
Starting at zero, two counters agreeing on all earlier rates can differ on tick
$k+1$, the first possible tick, only on trajectories reaching level $k$ in $k$ ticks.
On that tick the mean difference is the local rate difference times the product of the earlier
rates. A zero rate hides everything beyond it; positive rates have no such ambiguity.
The full payoff difference on that first possible tick is also specified.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies randomized
computation. The finite-horizon inverse is local. Proved here. -/
theorem identify (p q : Nat → ℚ) (n : Nat) :
    let visible := fun k => ∀ j<k,p j≠0
    ((∀ t≤n,run p (fun j => j) t 0=run q (fun j => j) t 0) ↔
        ∀ k<n,visible k → p k=q k) ∧
      ∀ k,(∀ j<k,p j=q j) → ∀ f,run p f (k+1) 0-run q f (k+1) 0=
        (∏ j ∈ range k,p j)*(p k-q k)*(f (k+1)-f k) := by
  intro visible
  have horizon f t s (ok : ∀ i<t,p (s+i)=q (s+i)) : run p f t s=run q f t s := by
    induction t generalizing s with
    | zero => rfl
    | succ t ih => have here := ok 0 (by omega); simp only [Nat.add_zero] at here
                   rw [run,run,here,ih s (fun i m => ok i (by omega)),ih (s+1) (by
                     intro i m; rw [Nat.add_right_comm]; exact ok (i+1) (by omega))]
  have delta f k s (agree : ∀ j<k,p (s+j)=q (s+j)) :
      run p f (k+1) s-run q f (k+1) s=(∏ j ∈ range k,p (s+j))*(p (s+k)-q (s+k))*
        (f (s+k+1)-f (s+k)) := by
    induction k generalizing s with
    | zero => simp [run]; ring
    | succ k ih =>
      have same := agree 0 (by omega); simp only [Nat.add_zero] at same
      have hold' := horizon f (k+1) s agree
      have rest := ih (s+1) (by intro j m; rw [Nat.add_right_comm]; exact agree (j+1) (by omega))
      change (1-p s)*run p f (k+1) s+p s*run p f (k+1) (s+1)-
        ((1-q s)*run q f (k+1) s+q s*run q f (k+1) (s+1))=_
      rw [hold',same,prod_range_succ']; simp only [Nat.add_zero]
      have eq : (∏ j ∈ range k,p (s+(j+1)))=∏ j ∈ range k,p (s+1+j) := by
        apply prod_congr rfl; intro j _; congr 1; omega
      rw [eq,show s+(k+1)=s+1+k by omega,same]; linear_combination q s*rest
  have first k (eq : ∀ j<k,p j=q j) f := by
    simpa only [Nat.zero_add] using delta f k 0 (by simpa using eq)
  refine ⟨⟨?_,?_⟩,first⟩
  · intro means k kn v
    have all' j (jk : j≤k) : p j=q j := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        have diff := first j (fun i ij => ih i ij (by omega)) (fun i => (i:ℚ))
        have non : (∏ i ∈ range j,p i)≠0 :=
          prod_ne_zero_iff.mpr (fun i im => v i (by have := mem_range.mp im; omega))
        rw [means _ (by omega),sub_self] at diff; push_cast at diff
        have e : (∏ i ∈ range j,p i)*(p j-q j)=0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left non)
    exact all' _ le_rfl
  · intro eq t tn
    have eval (k s : Nat) (ok : ∀ j<k,(∀ i<j,p (s+i)≠0) → p (s+j)=q (s+j)) :
        run p (fun j => j) k s=run q (fun j => j) k s := by
      induction k generalizing s with
      | zero => rfl
      | succ k ih =>
        have ps := ok 0 (by omega) (by simp); simp only [Nat.add_zero] at ps
        have stay := ih s (fun j m => ok j (by omega))
        rw [run,run,ps,stay]; by_cases z : p s=0
        · simp [←ps,z]
        · rw [ih (s+1) (by
            intro j m live; have a := ok (j+1) (by omega) (by
              intro i lt; cases i with
              | zero => simpa using z
              | succ i =>
                simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using live i (by omega))
            simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using a)]
    exact eval t 0 (by intro j jt h; simpa using eq j (by omega) (by simpa [visible] using h))

end BirthTrace
