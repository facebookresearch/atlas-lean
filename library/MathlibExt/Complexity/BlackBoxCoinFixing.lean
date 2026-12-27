/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic

/-!
# Fixing the randomness of a black-box reconstruction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65 and Proposition 7.66, pp. 261–262. Vadhan gives an asymptotic nonuniform
hardness-to-fooling implication with soft-order overhead. The explicit repetition budget, measured
circuit model, and resulting finite sufficient size inequality are proved here.
-/

@[expose] public section

open Finset

namespace BlackBoxCoinFixing

/-- **Vote on a fixed roster.** For a natural number `n` and `n` Boolean ballots, output true
only when strictly more than half are true. A tie therefore returns false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, p. 262, discusses repetition for reconstruction. The strict threshold and tie convention
are used here. -/
def vote {n : ℕ} (v : Fin n → Bool) : Bool := decide (n / 2 < #{i | v i = true})

private theorem many_wrong {m : ℕ} (v : Fin (2 * m) → Bool) (b : Bool) (h : vote v ≠ b) :
    m ≤ #{i | v i ≠ b} := by
  have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m))))
    (fun i => v i = true)
  simp only [card_univ, Fintype.card_fin] at hp
  simp only [Bool.not_eq_true] at hp
  cases b <;> simp [vote] at h ⊢ <;> omega

private def weight {X R : Type*} (a : X → R → Bool) (f : X → Bool) (x : X) (r : R) : ℕ :=
  if a x r = f x then 3 else 6

private theorem bad_weight {X R : Type*} {m : ℕ} (a : X → R → Bool) (f : X → Bool)
    (x : X) (r : Fin (2 * m) → R) (h : vote (fun i => a x (r i)) ≠ f x) :
    18 ^ m ≤ ∏ i, weight a f x (r i) := by
  have he (i : Fin (2 * m)) : weight a f x (r i) =
      3 * (if a x (r i) ≠ f x then 2 else 1) := by simp [weight]
  rw [show (18 : ℕ) = 3 ^ 2 * 2 by decide, mul_pow, ← pow_mul]
  simp only [he, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_ite, one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (many_wrong _ _ h))

/-- **Failure fraction of the whole coin roster.** With `2m` iid uniform draws from a finite
coin set `R`, consider every input `x` in a finite set `X` and a Boolean target `f`. If each
single prediction has success at least two thirds at each `x`, the fraction of ordered rosters
whose majority is wrong *somewhere* is at most $|X|(8/9)^m$. The count form avoids division.
Different inputs are evaluated on exactly the same roster.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, pp. 261–262, uses pointwise reconstruction; the joint bad-roster bound with this explicit
constant is derived here by weighting independent draws. -/
theorem roster_bound {X R : Type*} [Fintype X] [Fintype R] (m : ℕ)
    (a : X → R → Bool) (f : X → Bool)
    (ha : ∀ x, 2 * Fintype.card R ≤ 3 * #{r | a x r = f x}) :
    #{rs : Fin (2 * m) → R | ∃ x, vote (fun i => a x (rs i)) ≠ f x} * 18 ^ m ≤
      Fintype.card X * (16 ^ m * Fintype.card R ^ (2 * m)) := by
  classical
  have single (x : X) : ∑ r, weight a f x r ≤ 4 * Fintype.card R := by
    have hu := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun r => a x r = f x)
    simp only [weight, sum_ite, sum_const, smul_eq_mul, card_univ] at *
    have := ha x
    omega
  let W (x : X) (rs : Fin (2 * m) → R) := ∏ i, weight a f x (rs i)
  have upper (x : X) : ∑ rs, W x rs ≤ (4 * Fintype.card R) ^ (2 * m) := by
    simp only [W, ← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (single x) _
  let B := {rs : Fin (2 * m) → R | ∃ x, vote (fun i => a x (rs i)) ≠ f x}.toFinset
  have hc := calc
    ∑ _rs ∈ B, 18 ^ m ≤ ∑ rs ∈ B, ∑ x, W x rs := by
      apply sum_le_sum
      intro rs hrs
      obtain ⟨x, hx⟩ := Set.mem_toFinset.mp hrs
      exact (bad_weight a f x rs hx).trans
        (single_le_sum (f := fun u => W u rs) (fun _ _ => Nat.zero_le _) (mem_univ x))
    _ ≤ ∑ rs, ∑ x, W x rs := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ x, ∑ rs, W x rs := sum_comm
    _ ≤ ∑ _x : X, (4 * Fintype.card R) ^ (2 * m) := sum_le_sum fun x _ => upper x
  simpa [B, Set.toFinset_ofPred, mul_pow, pow_mul (4 : ℕ)] using hc

/-- **One deterministic roster works on every input.** Let `X` be a finite input set, `R` a
nonempty finite set of equally likely coins, and `a x r` a Boolean prediction of `f x`. Assume
that at each input at least two thirds of coins are correct. If $|X|16^m<18^m$, some single
roster of `2m` coins has correct majority everywhere; the roster need not contain distinct
coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65 and Proposition 7.66, pp. 261–262. The source uses pointwise
reconstruction with advice; the finite simultaneous-roster criterion is proved here. -/
theorem common_roster {X R : Type*} [Fintype X] [Fintype R] [Nonempty R] {m : ℕ}
    (a : X → R → Bool) (f : X → Bool)
    (ha : ∀ x, 2 * Fintype.card R ≤ 3 * #{r | a x r = f x})
    (hm : Fintype.card X * 16 ^ m < 18 ^ m) :
    ∃ r : Fin (2 * m) → R, ∀ x, vote (fun i => a x (r i)) = f x := by
  by_contra! hn
  have hc := roster_bound m a f ha
  have hc' : Fintype.card R ^ (2*m) * 18 ^ m ≤
      Fintype.card X * (16 ^ m * Fintype.card R ^ (2*m)) := by simpa [hn] using hc
  have hd := Nat.mul_lt_mul_of_pos_right hm (pow_pos (Fintype.card_pos (α := R)) (2 * m))
  exact (not_le_of_gt hd) (by simpa [mul_comm, mul_left_comm, mul_assoc] using hc')

/-- **A repetition count linear in input bits.** For a Boolean input of length `l`, taking
$m=6(l+1)$ makes $2^l16^m<18^m$, so the finite roster criterion uses $12(l+1)$ ballots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, p. 262 n. 7, mentions repetition for coin-dependent advice. The fixed-advice bound and
its constant are derived here. -/
theorem repetitions (l : ℕ) : 2 ^ l * 16 ^ (6 * (l + 1)) < 18 ^ (6 * (l + 1)) := by
  rw [pow_mul, pow_mul, pow_succ, pow_succ, ← mul_assoc, ← mul_pow]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2 * 16 ^ 6 ≤ 18 ^ 6) _)
    (by decide) (Nat.pow_pos (by decide : 0 < 18 ^ 6))

/-- **Finite Boolean wiring with test calls.** With input and output wire types `I,O`, an oracle
label from `K` denotes a Boolean test on `w` bits. A net can route constants or existing wires,
use NAND and strict majority, call a test, compose in series, or collect a finite bank of bits.
The empty label type rules out oracle calls. Composition allows adaptive query addresses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Proposition 7.66, p. 262. This gate model for the finite simulation is specified here
rather than identified with the source's time model. -/
inductive Net (w : ℕ) (K : Type) : Type → Type → Type 1
  | wire {I O} [Finite O] (s : O → Bool ⊕ I) : Net w K I O
  | nand : Net w K Bool Unit
  | threshold (n : ℕ) : Net w K (Fin n) Unit
  | ask (k : K) : Net w K (Fin w) Unit
  | seq {I J O} (a : Net w K I J) (b : Net w K J O) : Net w K I O
  | bank {I} (n : ℕ) (v : Fin n → Net w K I Unit) : Net w K I (Fin n)

namespace Net

variable {w : ℕ} {K I O Z R : Type}

/-- **Boolean values on circuit outputs.** Given tests for the oracle labels and Boolean input
wires, evaluate all output wires, feeding intermediate values into downstream gates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, pp. 261–262, uses oracle algorithms. These are the evaluation rules for the finite gate
model used here. -/
def run (T : K → (Fin w → Bool) → Bool) :
    {I O : Type} → Net w K I O → (I → Bool) → O → Bool
  | _, _, @Net.wire _ _ _ _ _ s, x, j => (s j).elim id x
  | _, _, .nand, x, _ => !(x false && x true)
  | _, _, .threshold _, x, _ => vote x
  | _, _, .ask k, x, _ => T k x
  | _, _, .seq a b, x, j => b.run T (a.run T x) j
  | _, _, .bank _ v, x, j => (v j).run T x ()

/-- **Weighted gate count.** For a net with test labels `K`, charge `p k` for a call to label
`k`, one per NAND or strict-majority gate, and zero for constants and wiring. Count each bank
member once. In particular this counts gates, not bit operations for a threshold gate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Proposition 7.66, p. 262, uses asymptotic overhead. The gate charges here define a
separate finite size measure. -/
def cost (p : K → ℕ) : {I O : Type} → Net w K I O → ℕ
  | _, _, @Net.wire _ _ _ _ _ _ => 0
  | _, _, .nand | _, _, .threshold _ => 1
  | _, _, .ask k => p k
  | _, _, .seq a b => a.cost p + b.cost p
  | _, _, .bank _ v => ∑ j, (v j).cost p

/-- **Number of oracle calls.** In a finite oracle net, each query gate is one call, including
later calls whose address is determined by earlier answers. Wiring and Boolean gates are free
for this count, and every member of a parallel bank is evaluated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, pp. 261–262, uses oracle running time. Here this counts only query sites in the specified
straight-line circuit. -/
def queries : {I O : Type} → Net w K I O → ℕ
  | _, _, .ask _ => 1
  | _, _, .seq a b => a.queries + b.queries
  | _, _, .bank _ v => ∑ i, (v i).queries
  | _, _, @Net.wire _ _ _ _ _ _ | _, _, .nand | _, _, .threshold _ => 0

/-- **Cost as local gates plus test invocations.** When every query costs `d`, the weighted
cost of a finite oracle net is its NAND and threshold count plus `d` per query site.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Proposition 7.66, p. 262. This exact substitution accounting is for the gate model here,
not the proposition's asymptotic simulation bound. -/
theorem cost_split (a : Net w K I O) (d : ℕ) :
    a.cost (fun _ => d) = a.cost (fun _ => 0) + a.queries * d := by
  induction a <;> simp_all [cost, queries, add_mul, sum_mul, sum_add_distrib]; omega

/-- **Inlining a test.** Given an oracle net with one test label and a closed Boolean circuit
on `w` input bits with one output, substitute that circuit at every query gate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Proposition 7.66, p. 262, uses a distinguisher as a subroutine. The syntactic
substitution for this gate set is defined here. -/
def inline (t : Net w Empty (Fin w) Unit) : {I O : Type} → Net w Unit I O → Net w Empty I O
  | _, _, @Net.wire _ _ _ _ h s => @Net.wire _ _ _ _ h s
  | _, _, .nand => .nand
  | _, _, .threshold n => .threshold n
  | _, _, .ask _ => t
  | _, _, .seq a b => .seq (inline t a) (inline t b)
  | _, _, .bank n v => .bank n (fun i => inline t (v i))

private theorem inline_run (t : Net w Empty (Fin w) Unit) (a : Net w Unit I O) :
    (inline t a).run Empty.elim = a.run (fun _ x => t.run Empty.elim x ()) := by
  induction a <;> simp_all [inline, run]

private theorem inline_cost (t : Net w Empty (Fin w) Unit) (a : Net w Unit I O) :
    (inline t a).cost Empty.elim = a.cost (fun _ => t.cost Empty.elim) := by
  induction a <;> simp_all [inline, cost]

private def args (x : I → Bool) (z : Z → Bool) (r : R → Bool) : I ⊕ Z ⊕ R → Bool :=
  Sum.elim x (Sum.elim z r)

/-- **Hardwired majority evaluator.**
With finitely many input, advice and coin wires, fix one reconstruction net `a`, a closed
distinguisher `t`, advice bits `z` and a roster `r` of `n` coin strings. All copies share the
free input wires; only advice and coins become constants. The output is the majority of the
inlined copies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, pp. 261–262, uses nonuniform reconstruction. This fixed-roster threshold circuit is
constructed here. -/
def fixed [Finite I] [Finite Z] [Finite R] {n : ℕ} (a : Net w Unit (I ⊕ Z ⊕ R) Unit)
    (t : Net w Empty (Fin w) Unit)
    (z : Z → Bool) (r : Fin n → R → Bool) : Net w Empty I Unit :=
  .seq (.bank n fun i => .seq (.wire (Sum.elim Sum.inr (fun j : Z ⊕ R => .inl (j.elim z (r i)))))
    (inline t a)) (.threshold n)

private theorem fixed_run [Finite I] [Finite Z] [Finite R] {n : ℕ}
    (a : Net w Unit (I ⊕ Z ⊕ R) Unit)
    (t : Net w Empty (Fin w) Unit) (z : Z → Bool) (r : Fin n → R → Bool) (x : I → Bool) :
    (fixed a t z r).run Empty.elim x () = vote (fun i =>
      a.run (fun _ y => t.run Empty.elim y ()) (args x z (r i)) ()) := by
  simp only [fixed, run, inline_run]
  congr 1
  funext i
  congr 2
  funext j
  rcases j with j | j <;> rfl

/-- **Exact deterministic implementation of pointwise reconstruction.** Fix a Boolean target
on finitely many input bits, a closed distinguisher `t`, a reconstruction net `a` and a *single*
advice string `z`. Suppose at least two thirds of the uniform coin strings make `a` with oracle
`t` compute the right bit at each input. If $2^{|I|}16^m<18^m$, one roster of $2m$ coin strings
makes the fixed circuit correct everywhere. Its size is one threshold gate plus $2m$ times the
cost of `a` charging each query the actual size of `t`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65 and Proposition 7.66, pp. 261–262. The source separates advice from coins
in its reconstruction; the roster and gate accounting are proved here. -/
theorem implement [Fintype I] [Finite Z] [Fintype R] [DecidableEq R] {m : ℕ}
    (a : Net w Unit (I ⊕ Z ⊕ R) Unit) (t : Net w Empty (Fin w) Unit)
    (f : (I → Bool) → Bool) (z : Z → Bool)
    (h : ∀ x, 2 * Fintype.card (R → Bool) ≤ 3 * #{r : R → Bool |
      a.run (fun _ y => t.run Empty.elim y ()) (Sum.elim x (Sum.elim z r)) () = f x})
    (hm : 2 ^ Fintype.card I * 16 ^ m < 18 ^ m) :
    ∃ r : Fin (2 * m) → R → Bool,
      (∀ x, (a.fixed t z r).run Empty.elim x () = f x) ∧
      (a.fixed t z r).cost Empty.elim = 2 * m * a.cost (fun _ => t.cost Empty.elim) + 1 := by
  classical
  obtain ⟨r, hr⟩ := common_roster _ f h (by simpa using hm)
  exact ⟨r, fun x => (fixed_run _ _ _ _ _).trans (hr x), by simp [fixed, cost, inline_cost]⟩

end Net

/-- **Acceptance gap for a finite generator.** For a seed type `S` with uniform distribution,
a generator `g` returning `w` bits and a Boolean test `T`, subtract its uniform-word acceptance
probability from its generated-word acceptance probability. This is a signed, one-sided gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Definition 7.65, pp. 261–262, uses this strict one-sided test. Here acceptance
probabilities are finite averages. -/
noncomputable def gap {S : Type} [Fintype S] {w : ℕ} (g : S → Fin w → Bool)
    (T : (Fin w → Bool) → Bool) : ℝ :=
  (#{s | T (g s) = true} : ℝ) / Fintype.card S -
    (#{y | T y = true} : ℝ) / Fintype.card (Fin w → Bool)

/-- **Worst-case hardness rules out a distinguisher.** Fix a Boolean target `f` on `l` bits,
a generator `g` for that target on a finite seed space, and a reconstruction circuit
`a`. Assume that whenever an oracle test has signed gap strictly over `ε`, a *single* advice
string makes `a` correct on each input on at least two thirds of its uniform coins. Suppose
every closed circuit of size at most `s` fails somewhere on `f`. Then any closed test `t` for
which one threshold and $12(l+1)$ copies of the test-inlined reconstruction fit in `s` has gap
at most `ε`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.7.1, Proposition 7.66, p. 262. The book gives an asymptotic nonuniform hardness transfer for
black-box constructions. Here the implication is at one length for a supplied generator and
reconstruction, in the stated threshold-gate model only. -/
theorem hardness_transfer {l w s k : ℕ} {R S : Type} [Fintype S]
    [Fintype R] [DecidableEq R] (f : (Fin l → Bool) → Bool) (g : S → Fin w → Bool) (ε : ℝ)
    (a : Net w Unit (Fin l ⊕ Fin k ⊕ R) Unit)
    (hred : ∀ T, ε < gap g T → ∃ z : Fin k → Bool, ∀ x,
      2 * Fintype.card (R → Bool) ≤ 3 * #{r : R → Bool |
        a.run (fun _ => T) (Sum.elim x (Sum.elim z r)) () = f x})
    (hard : ∀ c : Net w Empty (Fin l) Unit, c.cost Empty.elim ≤ s →
      ∃ x, c.run Empty.elim x () ≠ f x) (t : Net w Empty (Fin w) Unit)
    (hs : 12 * (l + 1) * (a.cost (fun _ => 0) + a.queries * t.cost Empty.elim) + 1 ≤ s) :
    gap g (fun y => t.run Empty.elim y ()) ≤ ε := by
  by_contra! h
  obtain ⟨z, hz⟩ := hred _ h
  obtain ⟨r, hr, hc⟩ := a.implement t f z hz (by simpa using repetitions l)
  rw [a.cost_split (t.cost Empty.elim)] at hc
  obtain ⟨x, hx⟩ := hard (a.fixed t z r) (by rw [hc]; convert hs using 1; ring)
  exact hx (hr x)

end BlackBoxCoinFixing
