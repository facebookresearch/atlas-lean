/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree.LCPCartesianTree
public import CSLibExt.Computability.Machines.WordRAM
import Mathlib.Data.List.GetD

/-!
# Building the suffix tree from the suffix array and the LCP array on a word RAM

`buildProgram` is a fixed word-RAM program that builds the suffix tree of a text from its suffix
array and its LCP array. For a text `T` whose last letter is smaller than every other letter, and a
memory with room for three times the input, `runsIn_buildProgram` proves that it halts within
`33 * |T|` steps with the suffix tree of `T` in memory.

## The algorithm

The program reads the LCP values from right to left and builds the Cartesian tree in which each node
holds all the minima of its range. It keeps the open nodes, whose values increase from the root to
the top of a stack, and a finished tree `cur` left of their children. To read a value `l`, it closes
every open node with a larger value: the node takes `cur` as its first child and becomes `cur`. If
the top of the stack then has a value smaller than `l`, a new node with value `l` is opened. The top
takes `cur` as its first child, and `cur` becomes the leaf of the row before `l`. A last round with
`l = 0` leaves only the root open.

## Memory layout

Write `n` for `|T|`. Address `0` is the null pointer.

* Cell `0` holds `n`, cells `1, …, n` hold the suffix array and cells `n + 1, …, 2n - 1` the LCP
  array. These cells and cell `2n`, which holds `0`, do not change.
* A leaf is the address of its entry of the suffix array. An internal node is an address in
  `n + 1, …, 2n` whose cell holds its letter depth: that of an LCP value, or `2n` for the root.
* For an internal node `v`, cell `v - n` holds the start of a suffix that passes through `v`.
* Cell `2n + v` holds the next sibling of `v`, and cell `3n + v` the first child of an internal node
  `v`. While a node is open, its cell for the next sibling holds the open node below it.

Register `0` is zero, registers `1, …, 4` hold `n`, `1`, `2n` and `3n`, register `5` holds `cur`,
register `6` the top of the stack, register `7` the address of the value being read, register `8`
the value `l`, and registers `9, …, 13` are temporary.

## The number of steps

Closing a node takes 12 steps, and at most `n - 1` nodes are closed, since each of them was opened
by reading a value. Apart from that, each of the `n` rounds takes at most 21 steps, and the setup
takes 7.

## References

* E. Demaine, *6.851: Advanced Data Structures*, Lecture 16 "Strings" (scribe notes), MIT,
  Section 4.2.2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuffixTree

open Cslib.Computability.Machines.WordRAM

universe u

/-- **Program that builds a suffix tree from a suffix array and an LCP array.** A fixed list of 37
word-RAM instructions, described in the overview of this module. It expects its input in the first
memory cells as `wordRAMInput` lays it out, and zeros in the other cells and in the registers. What
it does on the input of a text whose last letter is smaller than every other letter is stated by
`runsIn_buildProgram`. -/
def buildProgram : List Instruction := [
  -- `r₁ = n`, `r₂ = 1`, `r₃ = 2n`, `r₄ = 3n`; `cur = n`, `top = p = 2n`.
  .load 1 0, .literal 2 1, .compute 3 .add 1 1, .compute 4 .add 3 1, .compute 5 .add 1 0,
  .compute 6 .add 3 0, .compute 7 .add 3 0,
  -- 7: `p := p - 1`; `l := if n < p then mem[p] else 0`.
  .compute 7 .sub 7 2, .literal 8 0, .compute 10 .lt 1 7, .branch 10 12 11, .load 8 7,
  -- 12: `d := mem[top]`; leave the inner loop unless `l < d`.
  .load 9 6, .compute 10 .lt 8 9, .branch 10 24 15,
  -- 15: attach `cur` to `top`, then `cur := top` and `top := next[top]`.
  .compute 11 .add 4 6, .load 12 11, .compute 13 .add 3 5, .store 13 12, .store 11 5,
  .compute 5 .add 6 0, .compute 13 .add 3 6, .load 6 13, .branch 0 12 12,
  -- 24: unless `d = l`, push the node at `p`.
  .compute 10 .eq 9 8, .branch 10 26 29, .compute 13 .add 3 7, .store 13 6, .compute 6 .add 7 0,
  -- 29: attach `cur` to `top`, then `cur := p - n`; loop while `n < p`.
  .compute 11 .add 4 6, .load 12 11, .compute 13 .add 3 5, .store 13 12, .store 11 5,
  .compute 5 .sub 7 1, .compute 10 .lt 1 7, .branch 10 37 7]

/-- **Number at an address.** For a memory of $S$ cells of $w$ bits and a natural number $a$, this
is the unsigned number in cell $a$ when $a < S$, and $0$ otherwise. -/
def wordAt {w S : ℕ} (mem : Fin S → BitVec w) (a : ℕ) : ℕ :=
  if h : a < S then (mem ⟨a, h⟩).toNat else 0

/-- **Input of the suffix-tree program.** For a text $T$ over a linearly ordered alphabet and a word
width $w$, the input has $2|T|$ words. For nonempty $T$ they are the length $|T|$, the $|T|$ entries
of the suffix array of $T$ and the $|T| - 1$ entries of the LCP array of $T$, in this order, each
reduced modulo $2^w$. -/
def wordRAMInput {α : Type u} [LinearOrder α] (T : List α) (w : ℕ) :
    Fin (2 * T.length) → BitVec w := fun a =>
  BitVec.ofNat w ((T.length :: (SuffixArray.suffixArray T ++ SuffixArray.lcpArray T)).getD a 0)

mutual

/-- **Edge of a trie in memory.** Let $T$ be a text and let $M(a)$ be the number at address $a$. The
relation says that the cells $M$ hold, at the address $v$, an edge below a node of letter depth $d$;
the edge is a pair of a label and a radix trie with natural-number values. It is defined together
with the relation for a list of sibling edges, by two cases. Write $T_{\ge i}$ for $T$ with its
first $i$ letters removed.

- **Leaf:** $0 < v \le |T|$. The label is $T_{\ge i}$ without its first $d$ letters, where
  $i = M(v)$, and the trie is a node without children that stores $i$.
- **Internal node:** $|T| < v \le 2|T|$. With $m = M(v)$ and $i = M(v - |T|)$, we have
  $d \le m \le |T_{\ge i}|$. The label is the list of the $m - d$ letters of $T_{\ge i}$ that follow
  its first $d$ letters, so the node is at letter depth $m$. The trie is a node without a value
  whose child edges are held by the list of siblings that starts at the address $M(3|T| + v)$, below
  letter depth $m$. -/
inductive StoresEdge {α : Type u} (T : List α) (M : ℕ → ℕ) :
    ℕ → ℕ → List α × RadixTrie α ℕ → Prop where
  | leaf {d v : ℕ} (pos : 0 < v) (le : v ≤ T.length) :
      StoresEdge T M d v ((T.drop (M v)).drop d, .node (some (M v)) [])
  | node {d v : ℕ} {es : List (List α × RadixTrie α ℕ)} (lt : T.length < v)
      (le : v ≤ 2 * T.length) (depth : d ≤ M v)
      (length : M v ≤ (T.drop (M (v - T.length))).length)
      (children : StoresEdges T M (M v) (M (3 * T.length + v)) es) :
      StoresEdge T M d v (((T.drop (M (v - T.length))).take (M v)).drop d, .node none es)

/-- **Sibling edges of a trie in memory.** Let $T$ be a text and let $M(a)$ be the number at address
$a$. The relation says that the cells $M$ hold a list of edges, below a node of letter depth $d$, as
a linked list that starts at the address $v$. The list is empty when $v = 0$; otherwise its first
edge is the one held at the address $v$, and the other edges are held by the linked list that starts
at the address $M(2|T| + v)$. -/
inductive StoresEdges {α : Type u} (T : List α) (M : ℕ → ℕ) :
    ℕ → ℕ → List (List α × RadixTrie α ℕ) → Prop where
  | nil {d : ℕ} : StoresEdges T M d 0 []
  | cons {d v : ℕ} {e : List α × RadixTrie α ℕ} {es : List (List α × RadixTrie α ℕ)}
      (head : StoresEdge T M d v e) (tail : StoresEdges T M d (M (2 * T.length + v)) es) :
      StoresEdges T M d v (e :: es)

end

/-! ### Executions on natural-number registers and cells -/

section Exec

variable {w S : ℕ}

-- The state `s` is at `pc` and holds the numbers `R` in its registers and `M` in its cells.
private def Sim (s : State w S) (pc : ℕ) (R M : ℕ → ℕ) : Prop :=
  s.pc = pc ∧ (∀ r, (s.reg r).toNat = R r) ∧ ∀ a, wordAt s.mem a = M a

-- The program `P` takes `s` to `s'` in `t` steps, whether or not it halts there.
private def Reach (P : List Instruction) : ℕ → State w S → State w S → Prop
  | 0, s, s' => s = s'
  | t + 1, s, s' => ∃ i m, P[s.pc]? = some i ∧ step i s = some m ∧ Reach P t m s'

private theorem Reach.trans {P : List Instruction} : ∀ {t t' : ℕ} {s s' s'' : State w S},
    Reach P t s s' → Reach P t' s' s'' → Reach P (t + t') s s''
  | 0, t', s, s', s'', h, h' => by
      simp only [Reach] at h
      subst h
      simpa using h'
  | t + 1, t', s, s', s'', h, h' => by
      simp only [Reach] at h
      obtain ⟨i, m, h1, h2, h3⟩ := h
      rw [show t + 1 + t' = (t + t') + 1 by omega]
      simp only [Reach]
      exact ⟨i, m, h1, h2, h3.trans h'⟩

private theorem Reach.runExact {P : List Instruction} : ∀ {t : ℕ} {s s' : State w S},
    Reach P t s s' → P.length ≤ s'.pc → runExact P t s = some s'
  | 0, s, s', h, h' => by
      simp only [Reach] at h
      subst h
      rw [runExact_zero, ite_eq_left h']
  | t + 1, s, s', h, h' => by
      simp only [Reach] at h
      obtain ⟨i, m, h1, h2, h3⟩ := h
      rw [runExact_succ, h1, Option.bind_some, h2, Option.bind_some, h3.runExact h']

-- `Exec w S t (pc, R, M) (pc', R', M')`: from every machine state holding the registers `R` and
-- the cells `M` at `pc`, the program reaches in `t` steps one holding `R'` and `M'` at `pc'`.
private def Exec (w S : ℕ) (t : ℕ) (c c' : ℕ × (ℕ → ℕ) × (ℕ → ℕ)) : Prop :=
  ∀ s : State w S, Sim s c.1 c.2.1 c.2.2 →
    ∃ s', Reach buildProgram t s s' ∧ Sim s' c'.1 c'.2.1 c'.2.2

private theorem Exec.trans {t t' : ℕ} {c c' c'' : ℕ × (ℕ → ℕ) × (ℕ → ℕ)}
    (h : Exec w S t c c') (h' : Exec w S t' c' c'') : Exec w S (t + t') c c'' := by
  intro s hs
  obtain ⟨m, h1, h2⟩ := h s hs
  obtain ⟨s', h3, h4⟩ := h' m h2
  exact ⟨s', h1.trans h3, h4⟩

variable {pc : ℕ} {R M : ℕ → ℕ}

private theorem Exec.congr {t pc' : ℕ} {c : ℕ × (ℕ → ℕ) × (ℕ → ℕ)} {R' M' M'' : ℕ → ℕ}
    (h : Exec w S t c (pc', R', M')) (hM : M' = M'') : Exec w S t c (pc', R', M'') :=
  hM ▸ h

private theorem exec_write {i : Instruction} {d v : ℕ} (hi : buildProgram[pc]? = some i)
    (h : ∀ s : State w S, Sim s pc R M → ∃ b : BitVec w, b.toNat = v ∧
      step i s = some { s with pc := s.pc + 1, reg := Function.update s.reg d b }) :
    Exec w S 1 (pc, R, M) (pc + 1, Function.update R d v, M) := by
  intro s hs
  obtain ⟨b, hb, h1⟩ := h s hs
  obtain ⟨rfl, h2, h3⟩ := hs
  refine ⟨_, ⟨i, _, hi, h1, rfl⟩, rfl, fun r => ?_, h3⟩
  by_cases hr : r = d
  · subst hr; simp [hb]
  · simp [hr, h2]

private theorem exec_literal {d v : ℕ} (hi : buildProgram[pc]? = some (.literal d v))
    (hv : v < 2 ^ w) : Exec w S 1 (pc, R, M) (pc + 1, Function.update R d v, M) :=
  exec_write hi fun s _ => ⟨BitVec.ofNat w v, by simpa using Nat.mod_eq_of_lt hv, step_literal ..⟩

private theorem exec_add {d a b : ℕ} (hi : buildProgram[pc]? = some (.compute d .add a b))
    (hv : R a + R b < 2 ^ w) :
    Exec w S 1 (pc, R, M) (pc + 1, Function.update R d (R a + R b), M) :=
  exec_write hi fun s hs => ⟨_, by
    rw [Op.eval_add, BitVec.toNat_add, hs.2.1, hs.2.1, Nat.mod_eq_of_lt hv], step_compute ..⟩

private theorem exec_sub {d a b : ℕ} (hi : buildProgram[pc]? = some (.compute d .sub a b))
    (hv : R b ≤ R a) : Exec w S 1 (pc, R, M) (pc + 1, Function.update R d (R a - R b), M) :=
  exec_write hi fun s hs => ⟨_, by
    rw [Op.eval_sub, BitVec.toNat_sub_of_le (by rwa [BitVec.le_def, hs.2.1, hs.2.1]), hs.2.1,
      hs.2.1], step_compute ..⟩

private theorem exec_lt {d a b : ℕ} (hi : buildProgram[pc]? = some (.compute d .lt a b))
    (hw : 1 < 2 ^ w) : Exec w S 1 (pc, R, M)
      (pc + 1, Function.update R d (if R a < R b then 1 else 0), M) :=
  exec_write hi fun s hs => ⟨_, by
    rw [Op.eval_lt, hs.2.1, hs.2.1]
    split_ifs
    · simpa using Nat.mod_eq_of_lt hw
    · simp, step_compute ..⟩

private theorem exec_eq {d a b : ℕ} (hi : buildProgram[pc]? = some (.compute d .eq a b))
    (hw : 1 < 2 ^ w) : Exec w S 1 (pc, R, M)
      (pc + 1, Function.update R d (if R a = R b then 1 else 0), M) :=
  exec_write hi fun s hs => ⟨_, by
    rw [Op.eval_eq]
    simp only [← BitVec.toNat_inj, hs.2.1]
    split_ifs
    · simpa using Nat.mod_eq_of_lt hw
    · simp, step_compute ..⟩

private theorem exec_load {d a : ℕ} (hi : buildProgram[pc]? = some (.load d a)) (ha : R a < S) :
    Exec w S 1 (pc, R, M) (pc + 1, Function.update R d (M (R a)), M) :=
  exec_write hi fun s hs => by
    have h1 : (s.reg a).toNat < S := by rwa [hs.2.1]
    refine ⟨s.mem ⟨_, h1⟩, ?_, by rw [step_load, dite_eq_left h1]⟩
    rw [← hs.2.2, ← hs.2.1, wordAt, dite_eq_left h1]

private theorem exec_store {a b : ℕ} (hi : buildProgram[pc]? = some (.store a b)) (ha : R a < S) :
    Exec w S 1 (pc, R, M) (pc + 1, R, Function.update M (R a) (R b)) := by
  intro s hs
  obtain ⟨rfl, h2, h3⟩ : s.pc = pc ∧ (∀ r, (s.reg r).toNat = R r) ∧ ∀ a, wordAt s.mem a = M a := hs
  have h1 : (s.reg a).toNat < S := by rwa [h2]
  refine ⟨{ s with pc := s.pc + 1, mem := Function.update s.mem ⟨_, h1⟩ (s.reg b) },
    ⟨_, _, hi, by rw [step_store, dite_eq_left h1], rfl⟩, rfl, h2, fun c => ?_⟩
  change wordAt (Function.update s.mem ⟨_, h1⟩ (s.reg b)) c = Function.update M (R a) (R b) c
  by_cases hc : c = R a
  · subst hc
    rw [Function.update_self, wordAt, dite_eq_left ha, ← h2 b]
    simp only [← h2, Function.update_self]
  · rw [Function.update_of_ne hc, ← h3]
    simp only [wordAt]
    split_ifs with h
    · rw [Function.update_of_ne]
      intro h4
      exact hc (by simpa [h2] using congrArg Fin.val h4)
    · rfl

private theorem exec_branch_zero {c z nz : ℕ} (hi : buildProgram[pc]? = some (.branch c z nz))
    (hc : R c = 0) : Exec w S 1 (pc, R, M) (z, R, M) := by
  intro s hs
  obtain ⟨rfl, h2, h3⟩ : s.pc = pc ∧ (∀ r, (s.reg r).toNat = R r) ∧ ∀ a, wordAt s.mem a = M a := hs
  refine ⟨_, ⟨_, _, hi, step_branch .., rfl⟩, ?_, h2, h3⟩
  exact ite_eq_left (by rw [← BitVec.toNat_inj, h2, hc]; simp)

private theorem exec_branch_ne {c z nz : ℕ} (hi : buildProgram[pc]? = some (.branch c z nz))
    (hc : R c ≠ 0) : Exec w S 1 (pc, R, M) (nz, R, M) := by
  intro s hs
  obtain ⟨rfl, h2, h3⟩ : s.pc = pc ∧ (∀ r, (s.reg r).toNat = R r) ∧ ∀ a, wordAt s.mem a = M a := hs
  refine ⟨_, ⟨_, _, hi, step_branch .., rfl⟩, ?_, h2, h3⟩
  exact ite_eq_right (fun h => hc (by rw [← h2, h]; simp))

/-! ### The straight-line blocks of the program -/

-- The registers that stay fixed after the setup.
private def Fixed (n : ℕ) (R : ℕ → ℕ) : Prop :=
  R 0 = 0 ∧ R 1 = n ∧ R 2 = 1 ∧ R 3 = 2 * n ∧ R 4 = 3 * n

private theorem Fixed.update {n d v : ℕ} (h : Fixed n R) (hd : 4 < d) :
    Fixed n (Function.update R d v) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rwa [Function.update_of_ne (by omega)]

variable {n : ℕ}

-- The setup, at `0`: the constants, the last leaf as the current tree and the root as the stack.
private theorem exec_setup (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n) (hM : M 0 = n) :
    ∃ R, Fixed n R ∧ R 5 = n ∧ R 6 = 2 * n ∧ R 7 = 2 * n ∧
      Exec w S 7 (0, fun _ => 0, M) (7, R, M) := by
  have e1 : Exec w S 1 (0, fun _ => 0, M) (1, Function.update (fun _ => 0) 1 n, M) := by
    simpa only [hM] using exec_load (pc := 0) (R := fun _ => 0) (M := M) rfl (by omega)
  refine ⟨_, ?_, ?_, ?_, ?_, e1.trans ((exec_literal rfl (by omega)).trans
    ((exec_add rfl ?_).trans ((exec_add rfl ?_).trans ((exec_add rfl ?_).trans
      ((exec_add rfl ?_).trans (exec_add rfl ?_))))))⟩ <;>
  simp [Fixed] <;> omega

-- The start of a round, at `7`: the next LCP value, or `0` in the last round.
private theorem exec_fetch {k : ℕ} (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n) (hk : k < n)
    (hR : Fixed n R) (h7 : R 7 = n + 1 + k) :
    ∃ t R', t ≤ 5 ∧ Fixed n R' ∧ R' 5 = R 5 ∧ R' 6 = R 6 ∧ R' 7 = n + k ∧
      R' 8 = (if k = 0 then 0 else M (n + k)) ∧ Exec w S t (7, R, M) (12, R', M) := by
  have hR' := hR
  obtain ⟨-, h1, h2, -, -⟩ := hR
  have e1 : Exec w S 1 (7, R, M) (8, Function.update R 7 (n + k), M) := by
    have := exec_sub (w := w) (S := S) (pc := 7) (R := R) (M := M) (d := 7) (a := 7) (b := 2) rfl
      (by omega)
    rwa [h7, h2, show n + 1 + k - 1 = n + k by omega] at this
  have e2 := e1.trans (exec_literal rfl (show 0 < 2 ^ w by omega))
  have e3 := e2.trans (exec_lt rfl (by omega))
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨_, _, ?_, ((hR'.update ?_).update ?_).update ?_, ?_, ?_, ?_, ?_,
      e3.trans (exec_branch_zero rfl ?_)⟩ <;> simp [h1]
  · refine ⟨_, _, ?_, (((hR'.update ?_).update ?_).update ?_).update ?_, ?_, ?_, ?_, ?_,
      (e3.trans (exec_branch_ne rfl ?_)).trans (exec_load rfl ?_)⟩ <;>
      simp [h1] <;> omega

-- The test of the inner loop, at `12`.
private theorem exec_test (hw : S ≤ 2 ^ w) (hR : Fixed n R) (h6 : R 6 < S) (hS : 1 < S) :
    ∃ R', Fixed n R' ∧ R' 5 = R 5 ∧ R' 6 = R 6 ∧ R' 7 = R 7 ∧ R' 8 = R 8 ∧ R' 9 = M (R 6) ∧
      Exec w S 3 (12, R, M) (if R 8 < M (R 6) then 15 else 24, R', M) := by
  have e1 := (exec_load (w := w) (pc := 12) (M := M) (d := 9) (a := 6) rfl h6).trans
    (exec_lt rfl (by omega))
  split_ifs with h
  · refine ⟨_, (hR.update ?_).update ?_, ?_, ?_, ?_, ?_, ?_, e1.trans (exec_branch_ne rfl ?_)⟩ <;>
      simp [h]
  · refine ⟨_, (hR.update ?_).update ?_, ?_, ?_, ?_, ?_, ?_, e1.trans (exec_branch_zero rfl ?_)⟩ <;>
      simp [h]

-- The cells after the tree with address `c` becomes the first child of the node with address `v`.
private def linkFirst (n : ℕ) (M : ℕ → ℕ) (c v : ℕ) : ℕ → ℕ :=
  Function.update (Function.update M (2 * n + c) (M (3 * n + v))) (3 * n + v) c

-- The five instructions at `15` and at `29`: the current tree becomes the first child of the top.
private theorem exec_attach (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n)
    (hR : Fixed n R) (h5 : R 5 ≤ 2 * n) (h6 : R 6 ≤ 2 * n) (hpc : pc = 15 ∨ pc = 29) :
    ∃ R', Fixed n R' ∧ R' 5 = R 5 ∧ R' 6 = R 6 ∧ R' 7 = R 7 ∧ R' 8 = R 8 ∧
      Exec w S 5 (pc, R, M) (pc + 5, R', linkFirst n M (R 5) (R 6)) := by
  have hR' := hR
  obtain ⟨-, -, -, h3, h4⟩ := hR
  have i1 : buildProgram[pc]? = some (.compute 11 .add 4 6) := by rcases hpc with rfl | rfl <;> rfl
  have i2 : buildProgram[pc + 1]? = some (.load 12 11) := by rcases hpc with rfl | rfl <;> rfl
  have i3 : buildProgram[pc + 1 + 1]? = some (.compute 13 .add 3 5) := by
    rcases hpc with rfl | rfl <;> rfl
  have i4 : buildProgram[pc + 1 + 1 + 1]? = some (.store 13 12) := by
    rcases hpc with rfl | rfl <;> rfl
  have i5 : buildProgram[pc + 1 + 1 + 1 + 1]? = some (.store 11 5) := by
    rcases hpc with rfl | rfl <;> rfl
  have e1 := exec_add (w := w) (S := S) (R := R) (M := M) i1 (by omega)
  have e2 := e1.trans (exec_load i2 (by simp; omega))
  have e3 := e2.trans (exec_add i3 (by simp; omega))
  have e4 := e3.trans (exec_store i4 (by simp; omega))
  have e5 := e4.trans (exec_store i5 (by simp; omega))
  exact ⟨_, ((hR'.update (by omega)).update (by omega)).update (by omega), by simp, by simp,
    by simp, by simp, e5.congr (by simp [linkFirst, h3, h4])⟩

-- The end of the inner loop, at `20`: the top becomes the current tree and leaves the stack.
private theorem exec_pop (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n)
    (hR : Fixed n R) (h6 : R 6 ≤ 2 * n) :
    ∃ R', Fixed n R' ∧ R' 5 = R 6 ∧ R' 6 = M (2 * n + R 6) ∧ R' 7 = R 7 ∧ R' 8 = R 8 ∧
      Exec w S 4 (20, R, M) (12, R', M) := by
  have hR' := hR
  obtain ⟨h0, -, -, h3, h4⟩ := hR
  have e1 := exec_add (w := w) (S := S) (pc := 20) (R := R) (M := M) (d := 5) (a := 6) (b := 0) rfl
    (by omega)
  have e2 := e1.trans (exec_add rfl (by simp; omega))
  have e3 := e2.trans (exec_load rfl (by simp; omega))
  have e4 := e3.trans (exec_branch_zero rfl (by simp [h0]))
  exact ⟨_, ((hR'.update (by omega)).update (by omega)).update (by omega), by simp [h0],
    by simp [h3], by simp, by simp, e4⟩

-- The test at `24`: whether the top holds the LCP value of the round.
private theorem exec_compare (hw : 1 < 2 ^ w) (hR : Fixed n R) :
    ∃ R', Fixed n R' ∧ R' 5 = R 5 ∧ R' 6 = R 6 ∧ R' 7 = R 7 ∧
      Exec w S 2 (24, R, M) (if R 9 = R 8 then 29 else 26, R', M) := by
  have e1 := exec_eq (w := w) (S := S) (pc := 24) (R := R) (M := M) (d := 10) (a := 9) (b := 8) rfl
    hw
  split_ifs with h
  · exact ⟨_, hR.update (by omega), by simp, by simp, by simp,
      e1.trans (exec_branch_ne rfl (by simp [h]))⟩
  · exact ⟨_, hR.update (by omega), by simp, by simp, by simp,
      e1.trans (exec_branch_zero rfl (by simp [h]))⟩

-- The opening of the node at the address of the LCP value, at `26`.
private theorem exec_push (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n)
    (hR : Fixed n R) (h7 : R 7 ≤ 2 * n) :
    ∃ R', Fixed n R' ∧ R' 5 = R 5 ∧ R' 6 = R 7 ∧ R' 7 = R 7 ∧
      Exec w S 3 (26, R, M) (29, R', Function.update M (2 * n + R 7) (R 6)) := by
  have hR' := hR
  obtain ⟨h0, -, -, h3, h4⟩ := hR
  have e1 := exec_add (w := w) (S := S) (pc := 26) (R := R) (M := M) (d := 13) (a := 3) (b := 7) rfl
    (by omega)
  have e2 := e1.trans (exec_store rfl (by simp; omega))
  have e3 := e2.trans (exec_add rfl (by simp; omega))
  exact ⟨_, (hR'.update (by omega)).update (by omega), by simp, by simp [h0], by simp,
    e3.congr (by simp [h3])⟩

-- The end of a round, at `34`: the next leaf, and whether another round follows.
private theorem exec_next (hw : 1 < 2 ^ w) (hR : Fixed n R) (h7 : n ≤ R 7) :
    ∃ R', Fixed n R' ∧ R' 5 = R 7 - n ∧ R' 6 = R 6 ∧ R' 7 = R 7 ∧
      Exec w S 3 (34, R, M) (if R 7 = n then 37 else 7, R', M) := by
  have hR' := hR
  obtain ⟨h0, h1, -, h3, h4⟩ := hR
  have e1 := exec_sub (w := w) (S := S) (pc := 34) (R := R) (M := M) (d := 5) (a := 7) (b := 1) rfl
    (by omega)
  have e2 := e1.trans (exec_lt rfl hw)
  split_ifs with h
  · exact ⟨_, (hR'.update (by omega)).update (by omega), by simp [h1], by simp, by simp,
      e2.trans (exec_branch_zero rfl (by simp [h1, h]))⟩
  · exact ⟨_, (hR'.update (by omega)).update (by omega), by simp [h1], by simp, by simp,
      e2.trans (exec_branch_ne rfl (by simp [h1]; omega))⟩

end Exec

/-! ### Trees and the stack in memory -/

local notation "LCPTree" => CartesianTree.MultiwayTree ℕ ℕ

section Heap

variable (n : ℕ) (M : ℕ → ℕ)

-- The address of the root of a tree over the rows of the suffix array.
private def addr : LCPTree → ℕ
  | .leaf j => j + 1
  | .node j _ => n + 1 + j

mutual

-- The cells `M` hold the children of every internal node of the tree as a linked list.
private def Heap : LCPTree → Prop
  | .leaf _ => True
  | .node j cs => HeapList cs (M (3 * n + (n + 1 + j)))

-- The cells `M` hold the trees as a linked list that starts at the given address.
private def HeapList : List LCPTree → ℕ → Prop
  | [], p => p = 0
  | c :: cs, p => p = addr n c ∧ Heap c ∧ HeapList cs (M (2 * n + addr n c))

end

mutual

-- The addresses of the nodes of a tree, its root first.
private def addrs : LCPTree → List ℕ
  | .leaf j => [j + 1]
  | .node j cs => (n + 1 + j) :: addrsList cs

private def addrsList : List LCPTree → List ℕ
  | [] => []
  | c :: cs => addrs c ++ addrsList cs

end

-- The stack of open nodes, from the top at the given address to the root; the cell for the next
-- sibling of an open node holds the address of the node below it on the stack.
private def StackHeap : List (ℕ × List LCPTree) → ℕ → Prop
  | [], _ => False
  | (v, cs) :: st, p =>
      p = n + 1 + v ∧ HeapList n M cs (M (3 * n + p)) ∧ (st = [] ∨ StackHeap st (M (2 * n + p)))

private def stackAddrs : List (ℕ × List LCPTree) → List ℕ
  | [] => []
  | (v, cs) :: st => (n + 1 + v) :: (addrsList n cs ++ stackAddrs st)

variable {n M} {M' : ℕ → ℕ}

private theorem addr_mem (t : LCPTree) : addr n t ∈ addrs n t := by
  cases t <;> simp [addr, addrs]

-- The cells that belong to the nodes at the addresses `l` are the same in `M` and `M'`.
private def Same (n : ℕ) (M M' : ℕ → ℕ) (l : List ℕ) : Prop :=
  ∀ u ∈ l, M' (2 * n + u) = M (2 * n + u) ∧ (n < u → M' (3 * n + u) = M (3 * n + u))

mutual

private theorem Heap.frame : ∀ {t : LCPTree}, Heap n M t →
    (∀ u ∈ addrs n t, n < u → M' (3 * n + u) = M (3 * n + u)) →
    (∀ u ∈ (addrs n t).tail, M' (2 * n + u) = M (2 * n + u)) → Heap n M' t
  | .leaf j, _, _, _ => by simp only [Heap]
  | .node j cs, h, h1, h2 => by
      simp only [Heap] at h ⊢
      simp only [addrs, List.mem_cons, List.tail_cons] at h1 h2
      rw [h1 _ (.inl rfl) (by omega)]
      exact h.frame fun u hu => ⟨h2 u hu, h1 u (.inr hu)⟩

private theorem HeapList.frame : ∀ {cs : List LCPTree} {p : ℕ}, HeapList n M cs p →
    Same n M M' (addrsList n cs) → HeapList n M' cs p
  | [], p, h, _ => by simpa only [HeapList] using h
  | c :: cs, p, h, h1 => by
      simp only [HeapList] at h ⊢
      simp only [Same, addrsList, List.mem_append] at h1
      obtain ⟨rfl, hc, hcs⟩ := h
      refine ⟨rfl, hc.frame (fun u hu => (h1 u (.inl hu)).2)
        (fun u hu => (h1 u (.inl (List.mem_of_mem_tail hu))).1), ?_⟩
      rw [(h1 _ (.inl (addr_mem c))).1]
      exact hcs.frame fun u hu => h1 u (.inr hu)

end

private theorem StackHeap.frame : ∀ {st : List (ℕ × List LCPTree)} {p : ℕ}, StackHeap n M st p →
    Same n M M' (stackAddrs n st) → StackHeap n M' st p
  | (v, cs) :: st, p, h, h1 => by
      simp only [StackHeap] at h ⊢
      simp only [Same, stackAddrs, List.mem_cons, List.mem_append] at h1
      obtain ⟨rfl, hcs, hst⟩ := h
      obtain ⟨h2, h3⟩ := h1 _ (.inl rfl)
      rw [h2, h3 (by omega)]
      exact ⟨rfl, hcs.frame fun u hu => h1 u (.inr (.inl hu)),
        hst.imp_right fun h => h.frame fun u hu => h1 u (.inr (.inr hu))⟩

private theorem linkFirst_next {c p u : ℕ} (hu : u ≤ 2 * n) (hp : n < p) (huc : u ≠ c) :
    linkFirst n M c p (2 * n + u) = M (2 * n + u) := by
  rw [linkFirst, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem linkFirst_first {c p u : ℕ} (hu : n < u) (hc : c ≤ 2 * n) (hup : u ≠ p) :
    linkFirst n M c p (3 * n + u) = M (3 * n + u) := by
  rw [linkFirst, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem linkFirst_low {c p a : ℕ} (ha : a ≤ 2 * n) (hc : 0 < c) (hp : 0 < p) :
    linkFirst n M c p a = M a := by
  rw [linkFirst, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

-- Attaching a tree to the top of the stack makes it the first child of the top.
private theorem StackHeap.attach {c : LCPTree} {v p : ℕ} {cs : List LCPTree}
    {st : List (ℕ × List LCPTree)} (hc : Heap n M c) (hs : StackHeap n M ((v, cs) :: st) p)
    (nd : (addrs n c ++ stackAddrs n ((v, cs) :: st)).Nodup)
    (hb : ∀ u ∈ addrs n c ++ stackAddrs n ((v, cs) :: st), 0 < u ∧ u ≤ 2 * n) :
    StackHeap n (linkFirst n M (addr n c) p) ((v, c :: cs) :: st) p := by
  simp only [StackHeap] at hs ⊢
  obtain ⟨rfl, hcs, hst⟩ := hs
  have hac := hb _ (List.mem_append_left _ (addr_mem c))
  have hvb := hb (n + 1 + v) (by simp [stackAddrs])
  rw [List.nodup_append] at nd
  obtain ⟨nc, ns, disj⟩ := nd
  have hne : addr n c ≠ n + 1 + v := disj _ (addr_mem c) _ (by simp [stackAddrs])
  have hns := (List.nodup_cons.mp ns).1
  have same : Same n M (linkFirst n M (addr n c) (n + 1 + v))
      (addrsList n cs ++ stackAddrs n st) := by
    intro u hu
    have h1 := hb u (List.mem_append_right _ (List.mem_cons_of_mem _ hu))
    exact ⟨linkFirst_next h1.2 (by omega) (disj _ (addr_mem c) u (List.mem_cons_of_mem _ hu)).symm,
      fun h => linkFirst_first h hac.2 (fun h => hns (h ▸ hu))⟩
  refine ⟨rfl, ?_, ?_⟩
  · simp only [HeapList]
    refine ⟨by rw [linkFirst, Function.update_self], hc.frame ?_ ?_, ?_⟩
    · intro u hu h
      exact linkFirst_first h hac.2 (disj u hu _ (by simp [stackAddrs]))
    · intro u hu
      refine linkFirst_next (hb u (List.mem_append_left _ (List.mem_of_mem_tail hu))).2
        (by omega) ?_
      rintro rfl
      have h1 : addrs n c = addr n c :: (addrs n c).tail := by cases c <;> simp [addr, addrs]
      rw [h1] at nc
      exact (List.nodup_cons.mp nc).1 hu
    · rw [linkFirst, Function.update_of_ne (by omega), Function.update_self]
      exact hcs.frame fun u hu => same u (List.mem_append_left _ hu)
  · refine hst.imp_right fun h => ?_
    rw [linkFirst_next hvb.2 (by omega) hne.symm]
    exact h.frame fun u hu => same u (List.mem_append_right _ hu)

end Heap

/-! ### The ranges covered by the stack -/

section CoversRows

variable (L : ℕ → ℕ) (n : ℕ)

-- The open nodes of the stack cover the rows after `e`: each holds its LCP value, larger than that
-- of the node below, and its children so far; the last one is the root.
private def StackCovers : List (ℕ × List LCPTree) → ℕ → Prop
  | [], _ => False
  | [(v, cs)], e => v = n - 1 ∧ (cs ≠ [] → L e = L v) ∧ CoversRowsList L (L v) cs (e + 1) (n - 1)
  | (v, cs) :: q :: st, e => cs ≠ [] ∧ L e = L v ∧ L q.1 < L v ∧ e ≤ v ∧
      ∃ hi, v < hi ∧ CoversRowsList L (L v) cs (e + 1) hi ∧ StackCovers (q :: st) hi

variable {L n}

private theorem CoversRowsList.lo_le {m : ℕ} : ∀ {cs : List LCPTree} {lo hi : ℕ},
    CoversRowsList L m cs lo hi → lo ≤ hi + 1
  | [], lo, hi, h => by simp only [CoversRowsList] at h; omega
  | c :: cs, lo, hi, h => by
      simp only [CoversRowsList] at h
      obtain ⟨e, h1, h2, -⟩ := h
      omega

private theorem CoversRowsList.cons {c : LCPTree} {cs : List LCPTree} {m k e hi : ℕ} (hke : k ≤ e)
    (hc : CoversRows L c k e) (hin : ∀ i, k ≤ i → i < e → m < L i) (he : cs ≠ [] → L e = m)
    (h : CoversRowsList L m cs (e + 1) hi) : CoversRowsList L m (c :: cs) k hi := by
  have := h.lo_le
  simp only [CoversRowsList]
  exact ⟨e, hke, by omega, hc, hin, he, h⟩

end CoversRows

/-! ### The loops -/

section Loops

-- The state at the test of the inner loop: `c` is a finished tree over the rows `k, …, e`, the
-- stack `st`, with its top at the address `p`, covers the rows after `e`, no node lies at a
-- position below `k`, and the cells `M` agree with the initial cells `M₀` up to the address `2n`.
private structure Inv (L M₀ : ℕ → ℕ) (n k : ℕ) (c : LCPTree) (e : ℕ)
    (st : List (ℕ × List LCPTree)) (M : ℕ → ℕ) (p : ℕ) : Prop where
  ke : k ≤ e
  en : e < n
  cov : CoversRows L c k e
  inner : ∀ q ∈ st.head?, ∀ i, k ≤ i → i < e → L q.1 < L i
  stack : StackCovers L n st e
  heap : Heap n M c
  sheap : StackHeap n M st p
  nodup : (addrs n c ++ stackAddrs n st).Nodup
  bounds : ∀ u ∈ addrs n c ++ stackAddrs n st,
    (k + 1 ≤ u ∧ u ≤ n) ∨ (n + 1 + k ≤ u ∧ u ≤ 2 * n)
  fresh : ∀ i < k, M (3 * n + (n + 1 + i)) = 0
  const : ∀ a ≤ 2 * n, M a = M₀ a

variable {L M₀ M : ℕ → ℕ} {n k e v p : ℕ} {c : LCPTree} {cs : List LCPTree}
  {st : List (ℕ × List LCPTree)}

private theorem Inv.top_eq (h : Inv L M₀ n k c e ((v, cs) :: st) M p) :
    p = n + 1 + v ∧ k ≤ v ∧ p ≤ 2 * n := by
  have h1 := h.bounds (n + 1 + v) (by simp [stackAddrs])
  have h2 := h.sheap
  simp only [StackHeap] at h2
  omega

private theorem Inv.pos_le (h : Inv L M₀ n k c e st M p) :
    ∀ u ∈ addrs n c ++ stackAddrs n st, 0 < u ∧ u ≤ 2 * n := by
  intro u hu
  have := h.bounds u hu
  omega

-- Closing the top of the stack: it takes the current tree as its first child and becomes the
-- current tree.
private theorem Inv.pop (h : Inv L M₀ n k c e ((v, cs) :: st) M p) (h0 : L (n - 1) = 0)
    (hv : 0 < L v) : ∃ e', Inv L M₀ n k (.node v (c :: cs)) e' st (linkFirst n M (addr n c) p)
      (linkFirst n M (addr n c) p (2 * n + p)) ∧ ∀ i, k ≤ i → i < e' → L v ≤ L i := by
  obtain ⟨rfl, hkv, hp⟩ := h.top_eq
  have hs := h.sheap.attach h.heap h.nodup h.pos_le
  have hcov := h.stack
  rcases st with _ | ⟨q, st⟩
  · simp only [StackCovers] at hcov
    rw [hcov.1, h0] at hv
    exact absurd hv (lt_irrefl _)
  simp only [StackCovers] at hcov
  obtain ⟨-, h1, h2, h3, hi, h4, h5, h6⟩ := hcov
  have hcs := CoversRowsList.cons h.ke h.cov (h.inner _ rfl) (fun _ => h1) h5
  have hlo := h5.lo_le
  have hhi : hi < n := by
    have : ∀ (st : List (ℕ × List LCPTree)) (e : ℕ), StackCovers L n st e → e ≤ n - 1 := by
      intro st
      induction st with
      | nil => intro e he; simp only [StackCovers] at he
      | cons q st ih =>
        intro e he
        rcases st with _ | ⟨q', st⟩
        · simp only [StackCovers] at he
          have := he.2.2.lo_le
          omega
        · simp only [StackCovers] at he
          obtain ⟨-, -, -, h1, hi, h2, -, h3⟩ := he
          have := ih hi h3
          omega
    have := this _ _ h6
    omega
  have hac := h.pos_le _ (List.mem_append_left _ (addr_mem c))
  simp only [StackHeap] at hs
  refine ⟨hi, ⟨by have := h.ke; omega, hhi, ?_, ?_, h6, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcs.le⟩
  · simp only [CoversRows]
    exact ⟨hkv, h4, hcs⟩
  · intro q' hq' i hi hi'
    obtain rfl := Option.some.inj hq'
    exact h2.trans_le (hcs.le i hi hi')
  · simp only [Heap]
    exact hs.2.1
  · exact hs.2.2.resolve_left (by simp)
  · refine (List.Perm.nodup_iff ?_).mp h.nodup
    simp only [addrs, addrsList, stackAddrs, List.cons_append, List.append_assoc]
    exact List.perm_middle
  · intro u hu
    refine h.bounds u ?_
    simp only [addrs, addrsList, stackAddrs, List.cons_append, List.append_assoc, List.mem_cons,
      List.mem_append] at hu ⊢
    tauto
  · intro i hi
    rw [linkFirst_first (by omega) hac.2 (by omega)]
    exact h.fresh i hi
  · intro a ha
    rw [linkFirst_low ha hac.1 (by omega)]
    exact h.const a ha

-- Opening a new node at position `k` for the current tree, before the tree is attached to it.
private theorem Inv.push (h : Inv L M₀ n (k + 1) c e st M p) :
    let M' := Function.update M (2 * n + (n + 1 + k)) p
    Heap n M' c ∧ StackHeap n M' ((k, []) :: st) (n + 1 + k) ∧
      (addrs n c ++ stackAddrs n ((k, []) :: st)).Nodup ∧
      (∀ u ∈ addrs n c ++ stackAddrs n ((k, []) :: st),
        (k + 2 ≤ u ∧ u ≤ n) ∨ (n + 1 + k ≤ u ∧ u ≤ 2 * n)) ∧
      (∀ i < k, M' (3 * n + (n + 1 + i)) = 0) ∧ ∀ a ≤ 2 * n, M' a = M₀ a := by
  intro M'
  have hk : k + 1 < n := by have := h.ke; have := h.en; omega
  have old : ∀ a, a ≠ 2 * n + (n + 1 + k) → M' a = M a := fun a ha => Function.update_of_ne ha _ _
  have new : M' (2 * n + (n + 1 + k)) = p := Function.update_self ..
  have same : Same n M M' (addrs n c ++ stackAddrs n st) := by
    intro u hu
    have := h.bounds u hu
    exact ⟨old _ (by omega), fun _ => old _ (by omega)⟩
  refine ⟨h.heap.frame (fun u hu => (same u (List.mem_append_left _ hu)).2)
    (fun u hu => (same u (List.mem_append_left _ (List.mem_of_mem_tail hu))).1), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [StackHeap, HeapList]
    refine ⟨trivial, ?_, .inr ?_⟩
    · rw [old _ (by omega)]
      exact h.fresh k (by omega)
    · rw [new]
      exact h.sheap.frame fun u hu => same u (List.mem_append_right _ hu)
  · simp only [stackAddrs, addrsList, List.nil_append]
    refine (List.Perm.nodup_iff List.perm_middle).mpr (List.nodup_cons.mpr ⟨fun hu => ?_, h.nodup⟩)
    have := h.bounds _ hu
    omega
  · intro u hu
    simp only [stackAddrs, addrsList, List.nil_append, List.mem_append, List.mem_cons] at hu
    have h1 := h.bounds u
    rw [List.mem_append] at h1
    rcases hu with hu | rfl | hu
    · have := h1 (.inl hu)
      omega
    · omega
    · have := h1 (.inr hu)
      omega
  · intro i hi
    rw [old _ (by omega)]
    exact h.fresh i (by omega)
  · intro a ha
    rw [old _ (by omega)]
    exact h.const a ha

-- Attaching the current tree to the top of the stack and starting again from the leaf of row `k`.
private theorem Inv.of_attach (hk : k < n) (hc : Heap n M c)
    (hs : StackHeap n M ((v, cs) :: st) p) (nd : (addrs n c ++ stackAddrs n ((v, cs) :: st)).Nodup)
    (hb : ∀ u ∈ addrs n c ++ stackAddrs n ((v, cs) :: st),
      (k + 2 ≤ u ∧ u ≤ n) ∨ (n + 1 + k ≤ u ∧ u ≤ 2 * n))
    (hf : ∀ i < k, M (3 * n + (n + 1 + i)) = 0) (hM : ∀ a ≤ 2 * n, M a = M₀ a)
    (hcov : StackCovers L n ((v, c :: cs) :: st) k) :
    Inv L M₀ n k (.leaf k) k ((v, c :: cs) :: st) (linkFirst n M (addr n c) p) p := by
  have hb' : ∀ u ∈ addrs n c ++ stackAddrs n ((v, cs) :: st), 0 < u ∧ u ≤ 2 * n := by
    intro u hu
    have := hb u hu
    omega
  have hac := hb' _ (List.mem_append_left _ (addr_mem c))
  have hp : p = n + 1 + v ∧ k ≤ v := by
    have h1 := hb (n + 1 + v) (by simp [stackAddrs])
    simp only [StackHeap] at hs
    omega
  have mem : ∀ u, u ∈ stackAddrs n ((v, c :: cs) :: st) →
      u ∈ addrs n c ++ stackAddrs n ((v, cs) :: st) := by
    intro u hu
    simp only [addrsList, stackAddrs, List.append_assoc, List.mem_cons, List.mem_append] at hu ⊢
    tauto
  refine ⟨le_rfl, hk, by simp only [CoversRows, and_self], fun _ _ i hi hi' => by omega, hcov,
    by simp only [Heap], hs.attach hc nd hb', ?_, ?_, ?_, ?_⟩
  · simp only [addrs, List.singleton_append]
    refine List.nodup_cons.mpr ⟨fun hu => ?_, ?_⟩
    · have := hb _ (mem _ hu)
      omega
    · refine (List.Perm.nodup_iff ?_).mp nd
      simp only [addrsList, stackAddrs, List.append_assoc]
      exact List.perm_middle
  · intro u hu
    simp only [addrs, List.singleton_append, List.mem_cons] at hu
    rcases hu with rfl | hu
    · omega
    · have := hb _ (mem _ hu)
      omega
  · intro i hi
    rw [linkFirst_first (by omega) hac.2 (by omega)]
    exact hf i hi
  · intro a ha
    rw [linkFirst_low ha hac.1 (by omega)]
    exact hM a ha

variable {w S : ℕ} {R : ℕ → ℕ}

-- The inner loop closes every open node whose LCP value is larger than `l`.
private theorem exec_inner (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n) (h0 : L (n - 1) = 0)
    (hML : ∀ j < n, M₀ (n + 1 + j) = L j) {l : ℕ} :
    ∀ {st : List (ℕ × List LCPTree)} {c : LCPTree} {e : ℕ} {M R : ℕ → ℕ} {p : ℕ},
      Inv L M₀ n k c e st M p → Fixed n R → R 5 = addr n c → R 6 = p → R 7 = n + k → R 8 = l →
      (∀ i, k ≤ i → i < e → l < L i) →
      ∃ t c' e' v cs st' M' R' p', Exec w S t (12, R, M) (24, R', M') ∧
        Inv L M₀ n k c' e' ((v, cs) :: st') M' p' ∧ Fixed n R' ∧ R' 5 = addr n c' ∧ R' 6 = p' ∧
        R' 7 = n + k ∧ R' 8 = l ∧ R' 9 = L v ∧ L v ≤ l ∧ (∀ i, k ≤ i → i < e' → l < L i) ∧
        t + 12 * (st'.length + 1) ≤ 3 + 12 * st.length := by
  intro st
  induction st with
  | nil =>
    intro c e M R p h
    have := h.stack
    simp only [StackCovers] at this
  | cons q st ih =>
    intro c e M R p h hR h5 h6 h7 h8 hl
    obtain ⟨v, cs⟩ := q
    obtain ⟨hp, hkv, hp2⟩ := h.top_eq
    have hMp : M (R 6) = L v := by
      rw [h6, h.const p hp2, hp]
      exact hML v (by omega)
    have hac := h.pos_le _ (List.mem_append_left _ (addr_mem c))
    obtain ⟨R₁, hR₁, g5, g6, g7, g8, g9, e1⟩ := exec_test (w := w) (S := S) (M := M) hw hR
      (by omega) (by omega)
    rw [hMp, h8] at e1
    rw [hMp] at g9
    split_ifs at e1 with hlv
    · obtain ⟨R₂, hR₂, k5, k6, k7, k8, e2⟩ := exec_attach (w := w) (S := S) (M := M) (pc := 15)
        hS hw hn hR₁ (by omega) (by omega) (.inl rfl)
      obtain ⟨R₃, hR₃, m5, m6, m7, m8, e3⟩ := exec_pop (w := w) (S := S)
        (M := linkFirst n M (R₁ 5) (R₁ 6)) hS hw hn hR₂ (by omega)
      rw [k6, g5, g6, h5, h6] at m6
      rw [g5, g6, h5, h6] at e2 e3
      obtain ⟨e', h', hle⟩ := h.pop h0 (by omega)
      rw [← m6] at h'
      obtain ⟨t, c', e'', v', cs', st', M', R', p', e4, h1, h2, h3, h4, h9, h10, h11, h12, h13,
        h14⟩ := ih h' hR₃ (by rw [m5, k6, g6, h6, hp]; rfl) rfl (by rw [m7, k7, g7, h7])
          (by rw [m8, k8, g8, h8]) (fun i hi hi' => hlv.trans_le (hle i hi hi'))
      refine ⟨_, c', e'', v', cs', st', M', R', p', ((e1.trans e2).trans e3).trans e4, h1, h2, h3,
        h4, h9, h10, h11, h12, h13, ?_⟩
      simp only [List.length_cons]
      omega
    · exact ⟨3, c, e, v, cs, st, M, R₁, p, e1, h, hR₁, by rw [g5, h5], by rw [g6, h6],
        by rw [g7, h7], by rw [g8, h8], g9, by omega, hl, by simp only [List.length_cons]; omega⟩

-- The outer loop, from the leaf of row `k` on: it halts with the children of the root.
private theorem exec_outer (hS : 6 * n ≤ S) (hw : S ≤ 2 ^ w) (hn : 0 < n) (h0 : L (n - 1) = 0)
    (hML : ∀ j < n, M₀ (n + 1 + j) = L j) :
    ∀ {k : ℕ} {st : List (ℕ × List LCPTree)} {M R : ℕ → ℕ} {p : ℕ}, k < n →
      Inv L M₀ n k (.leaf k) k st M p → Fixed n R → R 5 = k + 1 → R 6 = p → R 7 = n + 1 + k →
      ∃ t cs M' R', Exec w S t (7, R, M) (37, R', M') ∧ CoversRowsList L 0 cs 0 (n - 1) ∧
        HeapList n M' cs (M' (5 * n)) ∧ (∀ a ≤ 2 * n, M' a = M₀ a) ∧
        t + 12 ≤ 21 * (k + 1) + 12 * (k + st.length) := by
  intro k
  induction k with
  | zero =>
    intro st M R p hk h hR h5 h6 h7
    obtain ⟨t₁, R₁, ht₁, hR₁, g5, g6, g7, g8, e1⟩ := exec_fetch (w := w) (S := S) (M := M) hS hw hn
      hk hR h7
    have hl : R₁ 8 = 0 := by rw [g8, ite_eq_left rfl]
    obtain ⟨t₂, c, e, v, cs, st', M', R₂, p', e2, h', hR₂, m5, m6, m7, m8, m9, hv, hle, ht₂⟩ :=
      exec_inner (w := w) (S := S) hS hw hn h0 hML h hR₁ (by rw [g5, h5]; rfl) (by rw [g6, h6]) g7
        hl (fun i hi hi' => by omega)
    obtain ⟨hp, hkv, hp2⟩ := h'.top_eq
    have hac := h'.pos_le _ (List.mem_append_left _ (addr_mem c))
    obtain ⟨R₃, hR₃, r5, r6, r7, e3⟩ := exec_compare (w := w) (S := S) (M := M') (by omega) hR₂
    rw [m8, m9, ite_eq_left (by omega)] at e3
    obtain ⟨R₄, hR₄, q5, q6, q7, -, e4⟩ := exec_attach (w := w) (S := S) (M := M') (pc := 29)
      hS hw hn hR₃ (by omega) (by omega) (.inr rfl)
    obtain ⟨R₅, hR₅, -, -, -, e5⟩ := exec_next (w := w) (S := S)
      (M := linkFirst n M' (R₃ 5) (R₃ 6)) (by omega) hR₄ (by omega)
    rw [ite_eq_left (by omega)] at e5
    have hst : st' = [] := by
      have h1 := h'.stack
      rcases st' with _ | ⟨q, st'⟩
      · rfl
      · simp only [StackCovers] at h1
        omega
    subst hst
    have hs := h'.sheap.attach h'.heap h'.nodup h'.pos_le
    have hcov := h'.stack
    simp only [StackCovers] at hcov
    have hLv : L v = 0 := by omega
    have hvn : 3 * n + p' = 5 * n := by omega
    rw [r5, r6, m5, m6] at e4 e5
    refine ⟨_, c :: cs, _, R₅, (((e1.trans e2).trans e3).trans e4).trans e5, ?_, ?_, ?_, ?_⟩
    · have h1 := CoversRowsList.cons h'.ke h'.cov (h'.inner _ rfl) hcov.2.1 hcov.2.2
      rwa [hLv] at h1
    · simp only [StackHeap] at hs
      rw [← hvn]
      exact hs.2.1
    · intro a ha
      rw [linkFirst_low ha hac.1 (by omega)]
      exact h'.const a ha
    · simp only [List.length_nil] at ht₂
      omega
  | succ k ih =>
    intro st M R p hk h hR h5 h6 h7
    obtain ⟨t₁, R₁, ht₁, hR₁, g5, g6, g7, g8, e1⟩ := exec_fetch (w := w) (S := S) (M := M) hS hw hn
      hk hR h7
    have hl : R₁ 8 = L k := by
      rw [g8, ite_eq_right (by omega), h.const _ (by omega), show n + (k + 1) = n + 1 + k by omega]
      exact hML k (by omega)
    obtain ⟨t₂, c, e, v, cs, st', M', R₂, p', e2, h', hR₂, m5, m6, m7, m8, m9, hv, hle, ht₂⟩ :=
      exec_inner (w := w) (S := S) hS hw hn h0 hML h hR₁ (by rw [g5, h5]; rfl) (by rw [g6, h6]) g7
        hl (fun i hi hi' => by omega)
    obtain ⟨hp, hkv, hp2⟩ := h'.top_eq
    have hac := h'.pos_le _ (List.mem_append_left _ (addr_mem c))
    obtain ⟨R₃, hR₃, r5, r6, r7, e3⟩ := exec_compare (w := w) (S := S) (M := M') (by omega) hR₂
    rw [m8, m9] at e3
    split_ifs at e3 with hvl
    · obtain ⟨R₄, hR₄, q5, q6, q7, -, e4⟩ := exec_attach (w := w) (S := S) (M := M') (pc := 29)
        hS hw hn hR₃ (by omega) (by omega) (.inr rfl)
      obtain ⟨R₅, hR₅, s5, s6, s7, e5⟩ := exec_next (w := w) (S := S)
        (M := linkFirst n M' (R₃ 5) (R₃ 6)) (by omega) hR₄ (by omega)
      rw [ite_eq_right (by omega)] at e5
      rw [r5, r6, m5, m6] at e4 e5
      have hcov : StackCovers L n ((v, c :: cs) :: st') k := by
        have h1 := h'.stack
        have hke := h'.ke
        have hin := h'.inner _ rfl
        rcases st' with _ | ⟨q, st'⟩
        · simp only [StackCovers] at h1 ⊢
          exact ⟨h1.1, fun _ => hvl.symm, CoversRowsList.cons hke h'.cov hin h1.2.1 h1.2.2⟩
        · simp only [StackCovers] at h1 ⊢
          obtain ⟨-, h2, h3, h4, hi, h9, h10, h11⟩ := h1
          exact ⟨by simp, hvl.symm, h3, by omega, hi, h9,
            CoversRowsList.cons hke h'.cov hin (fun _ => h2) h10, h11⟩
      have hinv := Inv.of_attach (M₀ := M₀) (by omega : k < n) h'.heap h'.sheap h'.nodup
        (fun u hu => by have := h'.bounds u hu; omega) (fun i hi => h'.fresh i (by omega)) h'.const
        hcov
      obtain ⟨t₃, cs', M₃, R₆, e6, i1, i2, i3, i4⟩ := ih (by omega) hinv hR₅ (by omega) (by omega)
        (by omega)
      refine ⟨_, cs', M₃, R₆, ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6, i1, i2, i3,
        ?_⟩
      simp only [List.length_cons] at i4 ht₂
      omega
    · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := h'.push
      obtain ⟨R₄, hR₄, q5, q6, q7, e4⟩ := exec_push (w := w) (S := S) (M := M') hS hw hn hR₃
        (by omega)
      rw [r7, m7, r6, m6, show n + (k + 1) = n + 1 + k by omega] at e4
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = Function.update M' (2 * n + (n + 1 + k)) p' := ⟨_, rfl⟩
      rw [← hM₁] at e4 j1 j2 j5 j6
      obtain ⟨R₅, hR₅, s5, s6, s7, -, e5⟩ := exec_attach (w := w) (S := S) (M := M₁) (pc := 29)
        hS hw hn hR₄ (by omega) (by omega) (.inr rfl)
      obtain ⟨R₆, hR₆, u5, u6, u7, e6⟩ := exec_next (w := w) (S := S)
        (M := linkFirst n M₁ (R₄ 5) (R₄ 6)) (by omega) hR₅ (by omega)
      rw [ite_eq_right (by omega)] at e6
      have hr5 : R₄ 5 = addr n c := by omega
      have hr6 : R₄ 6 = n + 1 + k := by omega
      rw [hr5, hr6] at e5 e6
      have hcov : StackCovers L n ((k, [c]) :: (v, cs) :: st') k := by
        have hke := h'.ke
        have hen := h'.en
        simp only [StackCovers]
        exact ⟨by simp, trivial, by omega, le_rfl, e, by omega,
          CoversRowsList.cons hke h'.cov hle (fun h => absurd rfl h)
            (by simp only [CoversRowsList]),
          h'.stack⟩
      have hinv := Inv.of_attach (M₀ := M₀) (by omega : k < n) j1 j2 j3 j4 j5 j6 hcov
      obtain ⟨t₃, cs', M₃, R₇, e7, i1, i2, i3, i4⟩ := ih (by omega) hinv hR₆ (by omega) (by omega)
        (by omega)
      refine ⟨_, cs', M₃, R₇, (((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7,
        i1, i2, i3, ?_⟩
      simp only [List.length_cons] at i4 ht₂
      omega

end Loops

/-! ### The suffix tree in memory -/

section Main

variable {α : Type u} [LinearOrder α] {T x : List α} {a : α} {M : ℕ → ℕ}

-- The suffix in row `k` of the suffix array, the row's starting index, and the LCP value of the
-- rows `k` and `k + 1`.
private def rowIndex (T : List α) (k : ℕ) : ℕ := (SuffixArray.suffixArray T).getD k 0
private def rowSuffix (T : List α) (k : ℕ) : List α := T.drop (rowIndex T k)
private def rowLCP (T : List α) (k : ℕ) : ℕ := (SuffixArray.lcpArray T).getD k 0

private theorem rowLCP_le_length {j : ℕ} (hj : j + 1 < T.length) :
    rowLCP T j ≤ (rowSuffix T j).length := by
  rw [rowLCP, SuffixArray.lcpArray, SuffixArray.getD_adjLcp_eq_lcp _ _ _
    (by rwa [SuffixArray.suffixArray_length])]
  exact SuffixArray.lcp_le_left _ _

mutual

private theorem CoversRows.storesEdge {L : ℕ → ℕ} (hL : L = rowLCP T)
    (hA : ∀ j < T.length, M (j + 1) = rowIndex T j)
    (hM : ∀ j < T.length, M (T.length + 1 + j) = L j)
    (hS : ∀ j, j + 1 < T.length → L j ≤ (rowSuffix T j).length) :
    ∀ {t : LCPTree} {d lo hi : ℕ}, CoversRows L t lo hi → hi < T.length →
      (∀ k, lo ≤ k → k < hi → d < L k) → Heap T.length M t →
      StoresEdge T M d (addr T.length t) (rowEdge (rowSuffix T) L (rowIndex T) d t)
  | .leaf j, d, lo, hi, h, hhi, _, _ => by
      simp only [CoversRows] at h
      simp only [addr, rowEdge, rowSuffix]
      rw [← hA j (by omega)]
      exact .leaf (by omega) (by omega)
  | .node j cs, d, lo, hi, h, hhi, hd, hp => by
      simp only [CoversRows] at h
      simp only [Heap] at hp
      obtain ⟨hj, hj', hcs⟩ := h
      have h1 := hcs.storesEdges hL hA hM hS hhi hp
      rw [← hM j (by omega)] at h1
      have h2 : M (T.length + 1 + j - T.length) = rowIndex T j := by
        rw [show T.length + 1 + j - T.length = j + 1 by omega, hA j (by omega)]
      have h3 := StoresEdge.node (d := d) (by omega) (by omega)
        (by rw [hM j (by omega)]; exact (hd j hj hj').le)
        (by rw [hM j (by omega), h2]; exact hS j (by omega)) h1
      rw [h2, hM j (by omega)] at h3
      simpa only [addr, rowEdge, rowSuffix] using h3

private theorem CoversRowsList.storesEdges {L : ℕ → ℕ} (hL : L = rowLCP T)
    (hA : ∀ j < T.length, M (j + 1) = rowIndex T j)
    (hM : ∀ j < T.length, M (T.length + 1 + j) = L j)
    (hS : ∀ j, j + 1 < T.length → L j ≤ (rowSuffix T j).length) :
    ∀ {cs : List LCPTree} {m p lo hi : ℕ}, CoversRowsList L m cs lo hi → hi < T.length →
      HeapList T.length M cs p →
      StoresEdges T M m p (rowEdges (rowSuffix T) L (rowIndex T) m cs)
  | [], m, p, lo, hi, _, _, hp => by
      simp only [HeapList] at hp
      subst hp
      exact .nil
  | c :: cs, m, p, lo, hi, h, hhi, hp => by
      simp only [CoversRowsList] at h
      simp only [HeapList] at hp
      obtain ⟨e, he, he', hc, hin, -, hcs⟩ := h
      obtain ⟨rfl, hpc, hpcs⟩ := hp
      exact .cons (hc.storesEdge hL hA hM hS (by omega) hin hpc)
        (hcs.storesEdges hL hA hM hS hhi hpcs)

end

-- The initial cells: the length, the suffix array and the LCP array, then zeros.
private def initial (T : List α) (a : ℕ) : ℕ :=
  (T.length :: (SuffixArray.suffixArray T ++ SuffixArray.lcpArray T)).getD a 0

private theorem initial_index {j : ℕ} (hj : j < T.length) : initial T (j + 1) = rowIndex T j := by
  rw [initial, List.getD_cons_succ, List.getD_append _ _ _ _ (by simpa using hj), rowIndex]

private theorem initial_lcp (j : ℕ) : initial T (T.length + 1 + j) = rowLCP T j := by
  rw [initial, show T.length + 1 + j = T.length + j + 1 by omega, List.getD_cons_succ,
    List.getD_append_right _ _ _ _ (by simp), rowLCP]
  simp

private theorem initial_eq_zero {c : ℕ} (hT : 0 < T.length) (hc : 2 * T.length ≤ c) :
    initial T c = 0 := by
  rw [initial, List.getD_eq_default]
  simp only [List.length_cons, List.length_append, SuffixArray.suffixArray_length,
    SuffixArray.lcpArray_length]
  omega

private theorem initial_le (c : ℕ) : initial T c ≤ T.length := by
  have h : ∀ y ∈ T.length :: (SuffixArray.suffixArray T ++ SuffixArray.lcpArray T),
      y ≤ T.length := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · rcases List.mem_append.mp hy with hy | hy
      · exact (SuffixArray.mem_suffixArray_iff.mp hy).le
      · exact SuffixArray.le_of_mem_lcpArray hy
  rw [initial]
  rcases Nat.lt_or_ge c
    (T.length :: (SuffixArray.suffixArray T ++ SuffixArray.lcpArray T)).length with hc | hc
  · rw [← List.getElem_eq_getD (h := hc) 0]
    exact h _ (List.getElem_mem hc)
  · rw [List.getD_eq_default _ _ hc]
    exact Nat.zero_le _

private theorem inv_initial (hn : 0 < T.length) :
    Inv (rowLCP T) (initial T) T.length (T.length - 1) (.leaf (T.length - 1)) (T.length - 1)
      [(T.length - 1, [])] (initial T) (2 * T.length) := by
  refine ⟨le_rfl, by omega, by simp only [CoversRows, and_self], fun _ _ i hi hi' => by omega, ?_,
    by simp only [Heap], ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · simp only [StackCovers, CoversRowsList]
    exact ⟨trivial, fun h => absurd rfl h, trivial⟩
  · simp only [StackHeap, HeapList]
    exact ⟨by omega, initial_eq_zero hn (by omega), .inl trivial⟩
  · simp only [addrs, stackAddrs, addrsList, List.nil_append, List.singleton_append,
      List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, and_true]
    omega
  · intro u hu
    simp only [addrs, stackAddrs, addrsList, List.nil_append, List.singleton_append,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    omega
  · intro i hi
    exact initial_eq_zero hn (by omega)

/-- **Suffix tree from the suffix array and the LCP array.** Let $T = x a$ be a text over a linearly
ordered alphabet whose last letter $a$ is smaller than every letter of $x$, so that $a$ occurs only
once in $T$. Let a word RAM have $S(m)$ cells of $w(m)$ bits on inputs of $m$ words, with
$3m \le S(m) \le 2^{w(m)}$ for every $m$: addresses fit in a word, and the memory has room for three
times the input. Given the length, the suffix array and the LCP array of $T$, the program
`buildProgram`, which is the same for all texts, alphabets, widths and memory sizes, halts after at
most $33 |T|$ steps, and its final memory holds a trie $t$ as follows.

- The trie $t$ is the suffix tree of $T$: the compacted trie of the nonempty suffixes of $T$, each
  stored with its starting index, with the children of each node ordered by the first letters of
  their edges.
- The memory holds $t$ in the layout of `StoresEdge`, as an edge with empty label into the root at
  the address $2|T|$: child edges form linked lists, the cell of each internal node holds its letter
  depth, and an edge label is given by its place in $T$.
- If $|T| \ge 2$, the internal nodes of $t$ form the Cartesian tree of the LCP array in which each
  node holds all the minima of its range, the letter depth of an internal node is the LCP value it
  holds, and the leaves of $t$ store the entries of the suffix array, in order. If $|T| = 1$, the
  LCP array is empty, and $t$ is the root, at letter depth $0$, with the only entry of the suffix
  array as its only leaf.

Source: E. Demaine, *6.851: Advanced Data Structures*, Lecture 16 "Strings" (scribe notes), MIT,
Section 4.2.2, for the linear-time construction (not read; unverified). The program, its memory
layout and the bound $33 |T|$ are derived here. -/
theorem runsIn_buildProgram {w S : ℕ → ℕ} (hS : ∀ m, 3 * m ≤ S m ∧ S m ≤ 2 ^ w m)
    (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b) :
    ∃ (t : ℕ) (s : State (w (2 * T.length)) (S (2 * T.length))) (tree : RadixTrie α ℕ),
      t ≤ 33 * T.length ∧
      RunsIn buildProgram w S (wordRAMInput T (w (2 * T.length))) t s ∧
      StoresEdge T (wordAt s.mem) 0 (2 * T.length) ([], tree) ∧
      IsSuffixTree T tree ∧
      (2 ≤ T.length → HasLetterDepths 0 tree (CartesianTree.buildAllMinima
        (SuffixArray.lcpArray T) (SuffixArray.suffixArray T))) ∧
      (T.length = 1 → HasLetterDepths 0 tree (.node 0 [CartesianTree.buildAllMinima
        (SuffixArray.lcpArray T) (SuffixArray.suffixArray T)])) := by
  have hn : 0 < T.length := by rw [hT]; simp
  obtain ⟨hS1, hw⟩ := hS (2 * T.length)
  have hS6 : 6 * T.length ≤ S (2 * T.length) := by omega
  have h0 : rowLCP T (T.length - 1) = 0 := by
    rw [rowLCP, List.getD_eq_default]
    simp
  obtain ⟨R, hR, r5, r6, r7, e1⟩ := exec_setup (M := initial T) hS6 hw hn (by simp [initial])
  obtain ⟨t, cs, M', R', e2, h1, h2, h3, h4⟩ := exec_outer (M₀ := initial T) (k := T.length - 1)
    hS6 hw hn h0 (fun j _ => initial_lcp j) (by omega) (inv_initial hn) hR (by omega) r6 (by omega)
  have hsim : Sim (S := S (2 * T.length)) (w := w (2 * T.length)) {
      pc := 0
      reg := fun _ => 0
      mem := fun c => if h : c.val < 2 * T.length then wordRAMInput T _ ⟨c.val, h⟩ else 0 }
      0 (fun _ => 0) (initial T) := by
    refine ⟨rfl, fun r => by simp, fun c => ?_⟩
    simp only [wordAt]
    split_ifs with g1 g2
    · simp only [wordRAMInput, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt ((initial_le c).trans_lt (by omega))
    · rw [initial_eq_zero hn (by omega)]
      simp
    · rw [initial_eq_zero hn (by omega)]
  obtain ⟨s, hs, hpc, -, hmem⟩ := (e1.trans e2) _ hsim
  have hM : wordAt s.mem = M' := funext hmem
  have g1 : IsSuffixTree T
      (.node none (rowEdges (rowSuffix T) (rowLCP T) (rowIndex T) 0 cs)) :=
    isSuffixTree_rowEdges hT ha h1
  refine ⟨7 + t, s, _, ?_, (runsIn_iff ..).mpr ⟨fun m => ⟨by have := (hS m).1; omega, (hS m).2⟩,
    hs.runExact (by rw [hpc]; exact le_refl 37)⟩, ?_, g1, g1.hasLetterDepths hT ha⟩
  · simp only [List.length_singleton] at h4
    omega
  · have k1 : ∀ j < T.length, M' (j + 1) = rowIndex T j := fun j hj => by
      rw [h3 _ (by omega), initial_index hj]
    have k2 : ∀ j < T.length, M' (T.length + 1 + j) = rowLCP T j := fun j hj => by
      rw [h3 _ (by omega), initial_lcp]
    have k3 : M' (2 * T.length) = 0 := by
      rw [h3 _ le_rfl, initial_eq_zero hn le_rfl]
    have k4 := h1.storesEdges rfl k1 k2
      (fun j hj => rowLCP_le_length hj) (by omega) h2
    rw [hM]
    have k5 := StoresEdge.node (T := T) (M := M') (d := 0) (v := 2 * T.length) (by omega) le_rfl
      (Nat.zero_le _) (by rw [k3]; exact Nat.zero_le _)
      (by rwa [k3, show 3 * T.length + 2 * T.length = 5 * T.length by omega])
    simpa only [k3, List.take_zero, List.drop_zero] using k5

end Main

end Cslib.Algorithms.Lean.SuffixTree
