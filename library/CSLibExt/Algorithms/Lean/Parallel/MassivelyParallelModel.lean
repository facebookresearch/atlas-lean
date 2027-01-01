/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators

/-!
# Massively parallel computation

A resource specification for synchronous executions. Each operation sees only one machine's
bank when sending. Delivery precedes the next state and preserves the sender of each packet.
The cost of an execution is its number of rounds, not the work done inside an operation.
`IsMPC` constrains resources, not output correctness or how a stopping time is chosen.

Graph sizes are measured in words. `MatchingBitLowerBound` explains why a linear bound on
the number of words does not give a linear bound on the number of bits.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Parallel.MPC

open Filter Asymptotics Finset

/-- A word of `w` bits. -/
abbrev Word (w : ℕ) := Fin w → Bool

/-- One machine's persistent store of `s` words of width `w`. -/
abbrev Bank (s w : ℕ) := Fin s → Word w

/-- Local operations for one round on `m` machines, with `s` words of `w` bits per machine. -/
structure Round (m s w : ℕ) where
  /-- Compute a packet for each destination from the sender's index and old bank. -/
  send : Fin m → Bank s w → Fin m → List (Word w)
  /-- Form a new bank from the recipient's index, old bank and packets indexed by sender. -/
  update : Fin m → Bank s w → (Fin m → List (Word w)) → Bank s w

variable {m s w : ℕ}

/-- Packet from machine `i` to machine `j` in round `r` on state `x`. -/
def mail (r : Round m s w) (x : Fin m → Bank s w) (i j : Fin m) : List (Word w) :=
  r.send i (x i) j

/-- Synchronous update: every outgoing packet is computed from the old state `x`. -/
def step (r : Round m s w) (x : Fin m → Bank s w) : Fin m → Bank s w :=
  fun j => r.update j (x j) (fun i => mail r x i j)

/-- No self-messages, and at most `c * s` words sent and at most `c * s` words received by
each machine in this round on `x`. Local data need not travel through the network. -/
def bounded (r : Round m s w) (x : Fin m → Bank s w) (c : ℕ) : Prop :=
  (∀ i, mail r x i i = []) ∧
  (∀ i, ∑ j, (mail r x i j).length ≤ c * s) ∧
  (∀ j, ∑ i, (mail r x i j).length ≤ c * s)

/-- A finite trace of synchronous rounds with a state before and after each round. -/
structure Execution (m s w : ℕ) where
  /-- The cost, in rounds. -/
  rounds : ℕ
  /-- The operation performed in each round. -/
  op : Fin rounds → Round m s w
  /-- Initial state followed by the successive states. -/
  state : Fin (rounds + 1) → Fin m → Bank s w
  /-- Each transition delivers the packets of that round. -/
  next : ∀ i : Fin rounds, state i.succ = step (op i) (state i.castSucc)

/-- Resources indexed by the length of the input in words. -/
structure Model where
  /-- Number of machines. -/
  machines : ℕ → ℕ
  /-- Number of local words per machine. -/
  localWords : ℕ → ℕ
  /-- Number of bits per word. -/
  bits : ℕ → ℕ

/-- Total storage in words for an input of `n` words. -/
def Model.globalWords (a : Model) (n : ℕ) : ℕ := a.machines n * a.localWords n

/-- For a family indexed by input size `n` in words, the word width is `O(log n)`. A fixed
placement for each size loads the input and zeroes unused slots. For positive sizes, local
capacity is positive, global capacity covers the input, and one word can name each input
position. At those positive sizes, all inputs follow the common schedule `ops` for the rounds
executed. One constant `c` bounds both words sent and words received by `c` times local
capacity at each machine in every such round, with no self-messages. -/
def IsMPC (a : Model) (ops : ∀ n, ℕ → Round (a.machines n) (a.localWords n) (a.bits n))
    (run : ∀ n, (Fin n → Word (a.bits n)) → Execution (a.machines n) (a.localWords n) (a.bits n)) :
    Prop :=
  (∀ n, 0 < n → 0 < a.localWords n ∧ n ≤ a.globalWords n ∧ n ≤ 2 ^ a.bits n) ∧
  ((fun n => (a.bits n : ℝ)) =O[atTop] (fun n => (Nat.log 2 n : ℝ))) ∧
  (∀ n, ∃ loc : Fin n ↪ Fin (a.machines n) × Fin (a.localWords n),
    ∀ u, (∀ i, (run n u).state 0 (loc i).1 (loc i).2 = u i) ∧
      ∀ i j, (i, j) ∉ Set.range loc → (run n u).state 0 i j = fun _ => false) ∧
  ∃ c : ℕ, ∀ n, 0 < n → ∀ u, ∀ i : Fin (run n u).rounds,
    (run n u).op i = ops n i.val ∧ bounded ((run n u).op i) ((run n u).state i.castSucc) c

/-- A word budget bounded by size times a fixed power of the binary logarithm. Use input
words for global memory, or vertices for the local memory of a graph algorithm. -/
def NearLinear (budget : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, (fun n => (budget n : ℝ)) =O[atTop] (fun n => (n : ℝ) * (Nat.log 2 n : ℝ) ^ k)

/-- Global word capacity is bounded by a fixed power of the input size in words. -/
def PolynomialGlobal (a : Model) : Prop :=
  ∃ k : ℕ, (fun n => (a.globalWords n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k)

/-- For every positive vertex count `n`, local memory is `n^(1+ε)` words rounded up,
with one fixed `ε > 0`. -/
def StronglySuperlinear (budget : ℕ → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → budget n = ⌈(n : ℝ) ^ (1 + ε)⌉₊

/-- For every positive vertex count `n`, local memory is `n^α` words rounded up,
with one fixed `0 < α < 1`. -/
def StronglySublinear (budget : ℕ → ℕ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ n : ℕ, 0 < n → budget n = ⌈(n : ℝ) ^ α⌉₊

/-- Total words sent equal total words received, and the per-machine caps bound this
volume by `m * (c * s)` on a bounded round. -/
theorem bounded.volume {r : Round m s w} {x : Fin m → Bank s w} {c : ℕ} (h : bounded r x c) :
    (∑ i, ∑ j, (mail r x i j).length) = (∑ j, ∑ i, (mail r x i j).length) ∧
    (∑ i, ∑ j, (mail r x i j).length) ≤ m * (c * s) := by
  refine ⟨sum_comm, ?_⟩
  simpa using sum_le_sum (s := univ) (fun i _ => h.2.1 i)

/-- For `n ≥ 2`, `⌊log₂ n⌋ + 1` bits cover the counter values from `0` through `n`, and
this width is at most twice the binary logarithm rounded down. -/
theorem word_bound {n : ℕ} (hn : 2 ≤ n) :
    n < 2 ^ (Nat.log 2 n + 1) ∧ Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by
  have := Nat.log_pos (by decide) hn
  exact ⟨Nat.lt_pow_succ_log_self (by decide) _, by omega⟩

/-- If `n ≤ 2^w`, the `n` distinct labels can be stored in `w`-bit words, by
`Function.Embedding.nonempty_of_card_le`. -/
theorem labels_fit {n : ℕ} (h : n ≤ 2 ^ w) : Nonempty (Fin n ↪ Word w) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Word, Fintype.card_fun] using h

/-- Write the vertex list followed by both endpoints of each edge, one word per label. -/
def graphWords {n : ℕ} (label : Fin n ↪ Word w) (vs : List (Fin n))
    (es : List (Fin n × Fin n)) : List (Word w) :=
  vs.map label ++ es.flatMap fun e => [label e.1, label e.2]

/-- With the vertex list length known, the words determine both lists, including their order. -/
theorem graphWords_injective {n : ℕ} (label : Fin n ↪ Word w) {vs vs' : List (Fin n)}
    {es es' : List (Fin n × Fin n)} (hv : vs.length = vs'.length)
    (h : graphWords label vs es = graphWords label vs' es') : vs = vs' ∧ es = es' := by
  unfold graphWords at h
  obtain ⟨hvs, hes⟩ := List.append_inj h (by simpa using hv)
  refine ⟨List.map_injective_iff.mpr label.injective hvs, ?_⟩
  clear h
  induction es generalizing es' with
  | nil =>
    cases es' with
    | nil => rfl
    | cons => simp at hes
  | cons e es ih =>
    cases es' with
    | nil => simp at hes
    | cons e' es' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at hes
      exact congrArg₂ List.cons (Prod.ext (label.injective hes.1) (label.injective hes.2.1))
        (ih hes.2.2)

/-- A list of `v` vertices and `e` edges uses `v + 2e ≤ 2(v + e)` words. -/
theorem graphWords_length {n : ℕ} (label : Fin n ↪ Word w) (vs : List (Fin n))
    (es : List (Fin n × Fin n)) :
    (graphWords label vs es).length = vs.length + 2 * es.length ∧
    (graphWords label vs es).length ≤ 2 * (vs.length + es.length) := by
  have h : (graphWords label vs es).length = vs.length + 2 * es.length := by
    unfold graphWords
    rw [List.length_append, List.length_map]
    congr 1
    induction es with
    | nil => simp
    | cons e es ih => simp [ih, Nat.mul_add]
  exact ⟨h, by omega⟩

end Cslib.Algorithms.Lean.Parallel.MPC
