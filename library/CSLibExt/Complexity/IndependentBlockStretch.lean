/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

/-!
# Two independent blocks of a graph generator

A seed consists of two independently chosen words. After each word, emit a bit determined by
that word alone. A circuit looking at the second word may already know the first word *and*
its label; hardwiring them does not require a circuit computing the label. Replacing one
augmented block at a time gives a two-term bound on the distinguishing advantage.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
author draft, Lemma 16.15, printed p. 289, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The results here are finite circuit statements, not a uniform running-time theorem.
-/

public section

namespace Cslib.Circuits.IndependentBlocks

open Finset
open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool

private def zerosOnes (n : ℕ) : Program Boolean.signature n 2 :=
  .gate (.gate .empty ⟨.const false, Fin.elim0⟩) ⟨.const true, Fin.elim0⟩

private def constWire {n : ℕ} (b : Bool) : Wire n 2 := .gate (if b then 1 else 0)

private theorem read_const {n : ℕ} (x : Word n) (b : Bool) :
    (zerosOnes n).trace Boolean.interpretation x (constWire b) = b := by cases b <;> rfl

private def feedLeft {m n : ℕ} (a : Word m) : Circuit Boolean.signature n (m + n) :=
  ⟨zerosOnes n, Fin.append (constWire ∘ a) Wire.input⟩

private def feedRight {m n : ℕ} (b : Word n) : Circuit Boolean.signature m (m + n) :=
  ⟨zerosOnes m, Fin.append Wire.input (constWire ∘ b)⟩

private theorem eval_left {m n : ℕ} (a : Word m) (x : Word n) :
    (feedLeft a).eval Boolean.interpretation x = Fin.append a x := by
  funext i; induction i using Fin.addCases with
  | left i => simp [feedLeft, Circuit.eval, read_const]
  | right i => simp [feedLeft, Circuit.eval]

private theorem eval_right {m n : ℕ} (x : Word m) (b : Word n) :
    (feedRight b).eval Boolean.interpretation x = Fin.append x b := by
  funext i; induction i using Fin.addCases with
  | left i => simp [feedRight, Circuit.eval]
  | right i => simp [feedRight, Circuit.eval, read_const]

/-- **Hardwiring an independent labelled prefix preserves some predictor's success.**
Let the two seed halves $x,y$ be independent uniform $n$-bit strings. For every Boolean circuit
predicting $f(y)$ from $(x,f(x),y)$, there is a fixed $x$ and an $n$-input circuit having at
least the original success probability and computing that restriction on every $y$. Its gate
count increases by only two shared constant gates, even if $f$ itself is expensive. The word
of length zero is allowed.

Source: Arora and Barak, 8 January 2007 draft, Lemma 16.15, equations (2)–(3), p. 289,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The averaging and hardwiring argument is
from the source; the exact overhead uses the Boolean basis with shared constant gates. -/
theorem fix_labelled_prefix {n : ℕ} (f : (Fin n → Bool) → Bool)
    (C : Circuit Boolean.signature ((n + 1) + n) 1) :
    ∃ (x : Fin n → Bool) (D : Circuit Boolean.signature n 1), D.size = 2 + C.size ∧
      (∀ y, D.eval Boolean.interpretation y =
        C.eval Boolean.interpretation (Fin.append (Fin.snoc x (f x)) y)) ∧
      (𝔼 a : Fin n → Bool, 𝔼 y : Fin n → Bool,
        if C.eval Boolean.interpretation (Fin.append (Fin.snoc a (f a)) y) 0 = f y
          then (1 : ℚ) else 0) ≤
      𝔼 y : Fin n → Bool, if D.eval Boolean.interpretation y 0 = f y then (1 : ℚ) else 0 := by
  let score (a : Word n) := 𝔼 y : Word n,
    if C.eval Boolean.interpretation (Fin.append (Fin.snoc a (f a)) y) 0 = f y then (1 : ℚ) else 0
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect (f := score) univ_nonempty le_rfl
  let labelled : Word (n + 1) := Fin.snoc a (f a)
  refine ⟨a, C.comp (feedLeft labelled), rfl, fun y ↦ by rw [Circuit.eval_comp, eval_left], ?_⟩
  simpa only [Circuit.eval_comp, eval_left, labelled, score] using ha

private theorem mean_gap {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℚ) (e : ℚ)
    (h : ∀ a, |f a - g a| ≤ e) : |(𝔼 a, f a) - 𝔼 a, g a| ≤ e := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty (fun a _ ↦ h a))

/-- **Two independent augmented blocks lose at most twice the single-block error.**
Suppose each Boolean circuit on an $(n+1)$-bit block with at most $s+2$ gates distinguishes
$(x,f(x))$ from uniform with absolute acceptance gap at most $e$. A test with at most $s$ gates
has gap at most $2e$ on the concatenation of two independent such blocks versus two independent
uniform blocks. Both probabilities are exact finite averages, also for $n=0$. This statement
uses fresh seed halves, not repeated iteration on a recycled seed.

Source: Arora and Barak, 8 January 2007 draft, Lemma 16.15, p. 289,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The block layout and fixing the other
labelled block come from the source. The direct acceptance-gap hybrid and gate budget express
the finite reduction; this does not assert the source's asymptotic time or hardness hypothesis. -/
theorem two_block_gap {n s : ℕ} (f : (Fin n → Bool) → Bool) (e : ℚ)
    (hard : ∀ D : Circuit Boolean.signature (n + 1) 1, D.size ≤ s + 2 →
      |(𝔼 x : Fin n → Bool, if D.eval Boolean.interpretation (Fin.snoc x (f x)) 0
          then (1 : ℚ) else 0) -
        𝔼 z : Fin (n + 1) → Bool, if D.eval Boolean.interpretation z 0 then (1 : ℚ) else 0| ≤ e)
    (C : Circuit Boolean.signature ((n + 1) + (n + 1)) 1) (hc : C.size ≤ s) :
    |(𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool,
        if C.eval Boolean.interpretation (Fin.append (Fin.snoc x (f x)) (Fin.snoc y (f y))) 0
          then (1 : ℚ) else 0) -
      𝔼 a : Fin (n + 1) → Bool, 𝔼 b : Fin (n + 1) → Bool,
        if C.eval Boolean.interpretation (Fin.append a b) 0 then (1 : ℚ) else 0| ≤ 2 * e := by
  let G (x : Word n) : Word (n + 1) := Fin.snoc x (f x)
  let T (a b : Word (n + 1)) := if C.eval Boolean.interpretation (Fin.append a b) 0 then (1 : ℚ)
    else 0
  have hL (a : Word (n + 1)) : |(𝔼 y, T a (G y)) - 𝔼 b, T a b| ≤ e := by
    have h := hard (C.comp (feedLeft a)) (by change 2 + C.size ≤ s + 2; omega)
    simpa only [Circuit.eval_comp, eval_left, T, G] using h
  have hR (b : Word (n + 1)) : |(𝔼 x, T (G x) b) - 𝔼 a, T a b| ≤ e := by
    have h := hard (C.comp (feedRight b)) (by change 2 + C.size ≤ s + 2; omega)
    simpa only [Circuit.eval_comp, eval_right, T, G] using h
  let H := 𝔼 x, 𝔼 b, T (G x) b
  let U := 𝔼 a, 𝔼 b, T a b
  have h₁ : |(𝔼 x, 𝔼 y, T (G x) (G y)) - H| ≤ e := mean_gap _ _ e (fun x ↦ hL (G x))
  have h₂ : |H - U| ≤ e := by
    dsimp only [H, U]
    rw [Finset.expect_comm _ _ (fun x b ↦ T (G x) b), Finset.expect_comm _ _ T]
    exact mean_gap _ _ e hR
  exact (abs_sub_le _ H _).trans (by linarith)

private def bitValue (b : Bool) : ℚ := if b then 1 else 0

private def invert : Circuit Boolean.signature 1 1 :=
  ⟨.gate .empty ⟨.not, fun _ ↦ .input 0⟩, fun _ ↦ .gate 0⟩

private theorem uniform_snoc {n : ℕ} (t : Word (n + 1) → ℚ) :
    (𝔼 z, t z) =
      ((𝔼 x : Word n, t (Fin.snoc x true)) + 𝔼 x : Word n, t (Fin.snoc x false)) / 2 := by
  let E := Fin.snocEquiv (n := n) (fun _ ↦ Bool)
  have h := Fintype.expect_equiv E (fun a ↦ t (E a)) t (fun _ ↦ rfl)
  rw [← h, ← Finset.univ_product_univ, Finset.expect_product]
  change (𝔼 b : Bool, 𝔼 x : Word n, t (Fin.snoc x b)) = _
  rw [Finset.expect, Fintype.sum_bool]
  simp [NNRat.smul_def]; ring

private theorem graph_from_prediction {n s : ℕ} (f : Word n → Bool) (e : ℚ)
    (hard : ∀ P : Circuit Boolean.signature n 1, P.size ≤ s + 3 →
      (𝔼 x, bitValue (P.eval Boolean.interpretation x 0 == f x)) ≤ 1 / 2 + e)
    (D : Circuit Boolean.signature (n + 1) 1) (hd : D.size ≤ s) :
    |(𝔼 x, bitValue (D.eval Boolean.interpretation (Fin.snoc x (f x)) 0)) -
      𝔼 z, bitValue (D.eval Boolean.interpretation z 0)| ≤ e := by
  let t (x : Word n) (b : Bool) := D.eval Boolean.interpretation (Fin.snoc x b) 0
  let win (b neg : Bool) (x : Word n) := bitValue ((if neg then !(t x b) else t x b) == f x)
  have hwin (b neg : Bool) : (𝔼 x, win b neg x) ≤ 1 / 2 + e := by
    let fixed : Word 1 := Fin.cons b Fin.elim0
    let P := D.comp (feedRight (m := n) fixed)
    have run (x : Word n) : P.eval Boolean.interpretation x 0 = t x b := by
      simp only [P, Circuit.eval_comp, eval_right, t, Fin.snoc_eq_append, fixed]
    cases neg with
    | false =>
      simpa only [win, Bool.false_eq_true, ite_false, ← run] using
        (hard P (by change 2 + D.size ≤ s + 3; omega))
    | true =>
      have hn (x : Word n) : (invert.comp P).eval Boolean.interpretation x 0 = !(t x b) := by
        rw [Circuit.eval_comp, ← run]; rfl
      simpa only [win, ite_true, ← hn] using
        hard (invert.comp P) (by change 2 + D.size + 1 ≤ s + 3; omega)
  let g (x : Word n) := bitValue (t x (f x))
  let a (x : Word n) := bitValue (t x true)
  let b (x : Word n) := bitValue (t x false)
  have posId (x : Word n) : win true false x + win false true x = 1 + g x + g x - a x - b x := by
    simp only [win, g, a, b]
    cases f x <;> cases t x true <;> cases t x false <;> norm_num [bitValue]
  have negId (x : Word n) : win true true x + win false false x = 1 - g x - g x + a x + b x := by
    simp only [win, g, a, b]
    cases f x <;> cases t x true <;> cases t x false <;> norm_num [bitValue]
  have hp := congrArg (fun k : Word n → ℚ ↦ 𝔼 x, k x) (funext posId)
  have hn := congrArg (fun k : Word n → ℚ ↦ 𝔼 x, k x) (funext negId)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const] at hp hn
  rw [uniform_snoc]
  change |(𝔼 x, g x) - ((𝔼 x, a x) + 𝔼 x, b x) / 2| ≤ e
  rw [abs_le]
  constructor <;> linarith [hwin true false, hwin false true, hwin true true, hwin false false]

/-- **Quartic prediction hardness gives two bits of stretch.**
For $n\ge32$, suppose every predictor with at most $n^4$ gates agrees with $f$ on strictly less
than a $1/2+1/n^4$ fraction of uniform $n$-bit words. Append the label to each of two independent
$n$-bit seed words. Every test with at most $(2n+2)^3$ gates has acceptance gap strictly less
than $1/10$ from two uniform $(n+1)$-bit words. All circuits use binary AND/OR, unary NOT and
counted constant gates. There is no restriction on how the label itself is computed.

Source: Arora and Barak, 8 January 2007 draft, Definition 16.7 and Lemma 16.15, pp. 286, 289,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the finite security of the
displayed generator for even seed length. The explicit width cutoff and direct hybrid proof are
supplied here; the theorem does not assert uniform running time or existence of a hard predicate. -/
theorem two_bit_stretch {n : ℕ} (hn : 32 ≤ n) (f : (Fin n → Bool) → Bool)
    (hard : ∀ P : Circuit Boolean.signature n 1, P.size ≤ n ^ 4 →
      (𝔼 x : Fin n → Bool, if P.eval Boolean.interpretation x 0 = f x then (1 : ℚ) else 0) <
        1 / 2 + 1 / (n : ℚ) ^ 4)
    (C : Circuit Boolean.signature ((n + 1) + (n + 1)) 1) (hc : C.size ≤ (2 * n + 2) ^ 3) :
    |(𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool,
        if C.eval Boolean.interpretation (Fin.append (Fin.snoc x (f x)) (Fin.snoc y (f y))) 0
          then (1 : ℚ) else 0) -
      𝔼 a : Fin (n + 1) → Bool, 𝔼 b : Fin (n + 1) → Bool,
        if C.eval Boolean.interpretation (Fin.append a b) 0 then (1 : ℚ) else 0| < 1 / 10 := by
  have hbase : 2 * n + 2 ≤ 3 * n := by omega
  have h₁ := Nat.pow_le_pow_left hbase 3
  have h₂ := Nat.mul_le_mul_right (n ^ 3) (show 28 ≤ n by omega)
  have h₃ := Nat.pow_le_pow_left (show 2 ≤ n by omega) 3
  have budget : (2 * n + 2) ^ 3 + 5 ≤ n ^ 4 := by nlinarith
  have hs := two_block_gap f (1 / (n : ℚ) ^ 4) (fun D hd ↦ ?_) C hc
  · apply hs.trans_lt
    have hq : (32 : ℚ) ≤ n := by exact_mod_cast hn
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 32) hq 4
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · apply graph_from_prediction f _ _ D hd
    intro P hp
    simpa only [bitValue, beq_iff_eq] using (hard P (by omega)).le

end Cslib.Circuits.IndependentBlocks
