/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import MathlibExt.Complexity.AdaptiveCoinUnreadSuffixFibers
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Collision probability of a binary source with adaptive conditional biases -/

@[expose] public section
namespace CoinEnvelope

/-- **Probability of one output word under history-dependent binary choices.**
The history argument is newest bit first. The parameter at each history is the probability
of true, so the next branch may use a different bias depending on every previous choice.
An empty remaining output has conditional probability one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.6.1, Definition 16.36 and Example 16.37, pp. 305–306,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the explicit prefix-product
model of the conditional bias example. -/
def mass (p : List Bool → ℚ) : List Bool → List Bool → ℚ
  | _,[] => 1
  | h,b::w => (if b then p h else 1-p h)*mass p (b::h) w

/-! **Enumerate each binary word of prescribed length once.**
The two copies of the smaller list have disjoint leading bits. This enumeration is used to
sum source probabilities and their squares at a fixed horizon.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.6.1, Definition 16.36 and Example 16.37, pp. 305–306,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This finite indexing supplies the
atomic sums in the weak-source calculation. -/
private def moment (p : List Bool → ℚ) (h : List Bool) (n e : Nat) :=
  ((UnreadCoins.tapes n).map fun w => (mass p h w)^e).sum
private theorem recur (p : List Bool → ℚ) (h : List Bool) (n e : Nat) :
    moment p h (n+1) e = (1-p h)^e*moment p (false::h) n e + (p h)^e*moment p (true::h) n e := by
  have scale (c : ℚ) (xs : List ℚ) : (xs.map (c*·)).sum = c*xs.sum := by
    induction xs with | nil => simp | cons x xs ih => simp [ih,mul_add]
  have left := scale ((1-p h)^e) ((UnreadCoins.tapes n).map (fun w => (mass p (false::h) w)^e))
  have right := scale ((p h)^e) ((UnreadCoins.tapes n).map (fun w => (mass p (true::h) w)^e))
  simpa [moment,UnreadCoins.tapes,mass,List.map_map,Function.comp_def,mul_pow] using
    congrArg₂ (·+·) left right

/-- **Uniform conditional bias limits give sharp atom and collision envelopes.**
Assume $0\le\delta\le1/2$ and each conditional true probability is in
$[\delta,1-\delta]$. At length $n$ the probabilities sum to one, every atom is at most
$(1-\delta)^n$, and their squared sum is at most $(\delta^2+(1-\delta)^2)^n$. The last
sum is the probability two independent executions return the same word. A constant bias
at the endpoint attains the collision envelope and the all-false atom bound exactly.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §16.6.1, Definition 16.36 and Example 16.37, pp. 305–306,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The example gives the source model;
these finite bounds follow from the branch probabilities without assuming independent bits or
identifying min-entropy with Shannon entropy. -/
theorem sharp (p : List Bool → ℚ) (δ : ℚ) (nn : 0 ≤ δ) (half : δ ≤ 1 / 2)
    (bias : ∀ h, δ ≤ p h ∧ p h ≤ 1 - δ) (n : Nat) :
    let B := δ^2+(1-δ)^2
    ((UnreadCoins.tapes n).map (mass p [])).sum=1 ∧ (∀ w, w.length=n → mass p [] w ≤ (1-δ)^n) ∧
    ((UnreadCoins.tapes n).map (fun w => (mass p [] w)^2)).sum ≤ B^n ∧
    ((UnreadCoins.tapes n).map (fun w => (mass (fun _ => δ) [] w)^2)).sum = B^n ∧
    mass (fun _ => δ) [] (List.replicate n false) = (1-δ)^n := by
  intro B
  have base : 0 ≤ 1-δ := by linarith
  have massBound (w h) : mass p h w ≤ (1-δ)^w.length := by
    induction w generalizing h with
    | nil => simp [mass]
    | cons b s ih =>
      have z := bias h; cases b <;>
        simp only [mass,List.length_cons,Bool.false_eq_true,↓reduceIte,pow_succ] <;>
        rw [mul_comm ((1-δ)^s.length)] <;>
        apply mul_le_mul_of_nonneg_left (ih _) (by linarith) |>.trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have both (m : Nat) (h : List Bool) : moment p h m 1=1 ∧ moment p h m 2 ≤ B^m ∧
      moment (fun _ => δ) h m 2 = B^m := by
    induction m generalizing h with
    | zero => simp [moment,UnreadCoins.tapes,mass]
    | succ m ih =>
      obtain ⟨a,b,c⟩ := ih (false::h); obtain ⟨x,y,z⟩ := ih (true::h)
      have scalar : (1-p h)^2+(p h)^2 ≤ B := by
        have e := mul_nonneg (sub_nonneg.mpr (bias h).1) (sub_nonneg.mpr (bias h).2)
        dsimp [B]; nlinarith
      simp only [recur,a,x,pow_one,mul_one,c,z,pow_succ B]; refine ⟨by ring,?_,by dsimp [B]; ring⟩
      have u := mul_le_mul_of_nonneg_left b (sq_nonneg (1-p h))
      have v := mul_le_mul_of_nonneg_left y (sq_nonneg (p h))
      have q := mul_le_mul_of_nonneg_right scalar (show 0 ≤ B^m by dsimp [B]; positivity)
      nlinarith
  obtain ⟨u,v,z⟩ := both n []
  have eq (m : Nat) (h : List Bool) : mass (fun _ => δ) h (List.replicate m false)=(1-δ)^m := by
    induction m generalizing h with
    | zero => simp [mass]
    | succ m ih => simp [List.replicate_succ,mass,ih,pow_succ,mul_comm]
  exact ⟨by simpa [moment] using u,fun w e => e ▸ massBound w [],v,z,eq _ _⟩

end CoinEnvelope
