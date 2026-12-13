/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # A moment inverse for one-level random counters -/

@[expose] public section
namespace BirthCount

/-- **One counter tick either stays at the current level or advances to the next.**
Apply the tick to a payoff on terminal levels to obtain its conditional expectation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite random
computations. The state-dependent tick is local. Defined here. -/
def tick (p h : Nat → ℚ) (i : Nat) := (1-p i)*h i+p i*h (i+1)

/-- **Iterate the counter expectation for a prescribed number of ticks.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies random choices. The
finite-horizon mean readout is local. Defined here. -/
def mean (p : Nat → ℚ) : Nat → (Nat → ℚ) → Nat → ℚ
  | 0,h => h | n+1,h => tick p (mean p n h)

/-- **Clocked first and second moments force each reachable counter spacing and promotion rate.**
All promotion probabilities are positive and at most one. Only the means and
variances from the zero start are supplied, through clock $N$, inclusive. If the
mean reports the clock and the variance is $A n(n-1)/2+B n$, then below level
$N$ every next decoded gap equals $1+B+A f(i)$, where $f(i)$ is the current
reading, and the promotion probability is its reciprocal. No stationary
law or observation from an interior starting level is supplied. The statement
is an inverse, not a forward variance calculation for one chosen design.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite randomized
steps. Read for the fixed base-two counter: the base ATLAS MorrisCounter module. Historical
credit: Robert Morris, "Counting Large Numbers of Events in Small Registers" (1978) (not read;
unverified). The finite-horizon inverse is local. Proved here. -/
theorem rigidity (N : Nat) (p f : Nat → ℚ) (prob : ∀ i, 0 < p i ∧ p i ≤ 1) (A B : ℚ)
    (first : ∀ n ≤ N, mean p n f 0 = n)
    (variance : ∀ n ≤ N, mean p n (fun i => f i ^ 2) 0 - (mean p n f 0) ^ 2 =
      A * (n : ℚ) * (n - 1) / 2 + B * n) : f 0=0 ∧ ∀ i<N,
      f (i+1)-f i=1+B+A*f i ∧ p i*(1+B+A*f i)=1 := by
  have shift h n i : mean p n (tick p h) i=mean p (n+1) h i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => change (1-p i)*_+p i*_= (1-p i)*_+p i*_; rw [ih,ih]
  have affine h g a b c n i : mean p n (fun j => a*h j+b*g j+c) i=
      a*mean p n h i+b*mean p n g i+c := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => change (1-p i)*_+p i*_=_; rw [ih,ih]; simp only [mean,tick]; ring
  have visible {h g : Nat → ℚ} k i (eq : ∀ n≤k,mean p n h i=mean p n g i) :
      ∀ j≤k,h (i+j)=g (i+j) := by
    induction k generalizing i with
    | zero =>
      intro j hj; have h0 := eq 0 le_rfl; obtain rfl : j=0 := by omega
      simpa [mean] using h0
    | succ k ih =>
      intro j hj; cases j with
      | zero => simpa [mean] using eq 0 (by omega)
      | succ j =>
        have next n (hn : n≤k) : mean p n h (i+1)=mean p n g (i+1) := by
          have v := eq (n+1) (by omega); simp only [mean,tick,eq n (by omega)] at v
          exact mul_left_cancel₀ (prob i).1.ne' (add_left_cancel v)
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih (i+1) next j (by omega)
  refine ⟨by simpa [mean] using first 0 (Nat.zero_le _),?_⟩; intro i hi
  have inc : ∀ n ≤ i,mean p n (tick p f) 0=mean p n (fun j => 1*f j+0*f j+1) 0 := by
    intro n hn; rw [shift,affine,first _ (by omega),first _ (by omega)]; push_cast; ring
  have e := visible i 0 inc i le_rfl
  change tick p f (0+i)=1*f (0+i)+0*f (0+i)+1 at e; simp only [Nat.zero_add,tick] at e
  let sq := fun j => f j^2
  have second n (hn : n≤N) : mean p n sq 0=(n:ℚ)^2+A*n*(n-1)/2+B*n := by
    have q := variance n hn; rw [first _ hn] at q; dsimp [sq]; linarith
  have inc2 : ∀ n ≤ i,mean p n (tick p sq) 0=mean p n (fun j => 1*sq j+(2+A)*f j+(1+B)) 0 := by
    intro n hn; rw [shift,affine,second _ (by omega),second _ (by omega),first _ (by omega)]
    push_cast; ring
  have g := visible i 0 inc2 i le_rfl; simp only [Nat.zero_add,tick,sq] at g
  have gap : p i*(f (i+1)-f i)=1 := by linear_combination e
  have sp : f (i+1)-f i=1+B+A*f i := by
    linear_combination g-(f (i+1)+f i)*gap
  exact ⟨sp,by rw [←sp]; exact gap⟩

end BirthCount
