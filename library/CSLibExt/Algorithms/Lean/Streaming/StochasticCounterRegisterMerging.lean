/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Law-preserving combination of independently counted stream segments -/

@[expose] public section
namespace CountMerge

/-- **One counter transition increments with the current level's probability.**
For $0<p_i\le1$ nonincreasing in $i$, the operator returns the next expected value of a
supplied terminal payoff.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes probabilistic
transitions. Defined here. -/
def step (p : Nat → Rat) (f : Nat → Rat) (i : Nat) := (1-p i)*f i+p i*f (i+1)

/-- **A merge tick thins a successful update of the second register.**
For $0<p_i\le1$ nonincreasing in $i$ and $j\le i$: when that register advanced from level $j$,
the combined register at $i$ advances with conditional probability $p_i/p_j$. It starts no
lower than the second register.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives a random-choice
computation model. Defined here. -/
def thin (p : Nat → Rat) (j : Nat) (f : Nat → Rat) (i : Nat) :=
  (1-p i/p j)*f i+(p i/p j)*f (i+1)

/-- **The merge payoff replays only the successful register levels, not the stream itself.**
The auxiliary level starts at $j$ and climbs for $b$ replay ticks. In the merge of
independent segments it starts at zero and $b$ is the second terminal register.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives probabilistic choices.
Defined here. -/
def replay (p : Nat → Rat) (j : Nat) : Nat → (Nat → Rat) → Nat → Rat
  | 0,f => f | b+1,f => thin p j (replay p (j+1) b f)

/-- **Merging two independent terminal registers reproduces the entire serial counter law.**
The positive rational increment probabilities are at most one and nonincreasing by
level. Start the first segment at $x$ and the second, independent of it, at zero, and make
transitions according to the given Markov kernel. Then start the combined register at the
first terminal level and replay the successful levels of the second register using the
thinning rule with fresh thinning draws. For every rational payoff the expectation over
both segments and the thinning draws equals that of one serial run from $x$ on both segments,
including zero-length segments. This is unconditional: it is not a serial law conditional
on fixed terminal registers. On the eligible levels the thinning weights lie in the unit
interval and keep nonnegative payoffs nonnegative.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes transitions chosen
by fair coin flips. Proved here. -/
theorem concatenate (p : Nat → Rat) (pos : ∀ i, 0 < p i) (cap : ∀ i, p i ≤ 1) (down : Antitone p)
    (a b x : Nat) (f : Nat → Rat) :
    (∀ j i,j ≤ i → 0≤p i/p j ∧ p i/p j≤1) ∧
    (∀ j t i,j ≤ i → (∀ z,i ≤ z → 0≤f z) → 0≤replay p j t f i) ∧
    (step p)^[a] (fun i => (step p)^[b] (fun y => replay p 0 y f i) 0) x=
      (step p)^[a+b] f x ∧ ((∀ i,0≤f i) → ∀ i,0≤step p f i) := by
  have rate (j i) (le : j ≤ i) : 0≤p i/p j ∧ p i/p j≤1 :=
    ⟨div_nonneg (pos i).le (pos j).le,(div_le_one (pos j)).2 (down le)⟩
  have positive (j t i) (le : j ≤ i) (hf : ∀ z,i ≤ z → 0≤f z) : 0≤replay p j t f i := by
    induction t generalizing i j with
    | zero => exact hf i le_rfl
    | succ t ih =>
      dsimp only [replay,thin]; obtain ⟨low,high⟩ := rate j i le
      by_cases eq : j=i
      · subst i; simp [ne_of_gt (pos j),ih (j+1) (j+1) le_rfl (fun z hz => hf z (by omega))]
      · exact add_nonneg (mul_nonneg (by linarith) (ih (j+1) i (by omega) hf))
          (mul_nonneg low (ih (j+1) (i+1) (by omega) (fun z hz => hf z (by omega))))
  have commute (j k) (g : Nat → Rat) : thin p j (thin p k g)=thin p k (thin p j g) := by
    funext i; simp only [thin]; ring
  have push (j y) (g : Nat → Rat) : replay p j (y+1) g=thin p (j+y) (replay p j y g) := by
    induction y generalizing j with
    | zero => simp [replay]
    | succ y ih =>
      change thin p j (replay p (j+1) (y+1) g)=thin p (j+(y+1)) (thin p j (replay p (j+1) y g))
      rw [ih (j+1),commute j (j+1+y),show j+1+y=j+(y+1) by omega]
  have commuteStep (j) (g : Nat → Rat) : step p (thin p j g)=thin p j (step p g) := by
    funext i; simp only [step,thin]; ring
  have commuteRep (j y) (g : Nat → Rat) : step p (replay p j y g)=replay p j y (step p g) := by
    induction y generalizing j with
    | zero => rfl
    | succ y ih => simp only [replay,commuteStep,ih]
  have kernel (g : Nat → Rat) (i y) :
      step p (fun z => replay p 0 z g i) y=replay p 0 y (step p g) i := by
    rw [←commuteRep]; dsimp only [step]; rw [push,zero_add]; dsimp only [thin]
    field_simp [ne_of_gt (pos y)]; ring
  have full (t) (g : Nat → Rat) (i y : Nat) :
      (step p)^[t] (fun z => replay p 0 z g i) y=replay p 0 y ((step p)^[t] g) i := by
    induction t generalizing g i y with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply',step,ih,ih]; change step p (fun z => replay p 0 z _ i) y=_
      rw [kernel,Function.iterate_succ_apply']
  refine ⟨rate,positive,?_,?_⟩
  · simp only [full,replay,Function.iterate_add_apply]
  · intro h i; exact add_nonneg (mul_nonneg (by have := cap i; linarith) (h i))
      (mul_nonneg (pos i).le (h (i+1)))

end CountMerge
