/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Lexing.MaximalMunch
public import Mathlib.Computability.NFA
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The cost of backtracking to the last accepting position in maximal-munch lexing -/

@[expose] public section

namespace Cslib.Language.Lexing

variable {α σ Label : Type*}

/-- Number of characters the scanner can read before running out of input or transitions.
A prefix is readable if some run reaches its end. A deterministic machine can be used via
`DFA.toNFA`. -/
noncomputable def scanLength (M : NFA α σ) (w : List α) : ℕ := by
  classical
  exact Nat.findGreatest (fun n => (M.eval (w.take n)).Nonempty) w.length

/-- For a successful tokenization, count forward reads and characters rewound by the
backtracking algorithm. Each scan starts just after the previous lexeme and advances as
far as possible. Only the accepted prefix is consumed. The second count charges one pop
per character beyond it when searching a stack of visited states. -/
noncomputable def backtrackingCost (M : NFA α σ) :
    List α → List (List α × Label) → ℕ × ℕ
  | _, [] => (0, 0)
  | w, (p, _) :: ts =>
    let n := scanLength M w
    let rest := backtrackingCost M (w.drop p.length) ts
    (n + rest.1, (n - p.length) + rest.2)

namespace Backtracking

open RegularExpression

/-- The expression matching just the three letters `abc`. -/
def abc : RegularExpression Char := char 'a' * char 'b' * char 'c'

/-- The two ordered token classes `abc` and `(abc)*d`, labeled false and true. -/
def rules : List (RegularExpression Char × Bool) :=
  [(abc, false), (abc.star * char 'd', true)]

/-- The input consisting of `m` copies of `abc`. -/
def input (m : ℕ) : List Char := (List.replicate m ['a', 'b', 'c']).flatten

private theorem mem_abc (w : List Char) : w ∈ abc.matches' ↔ w = ['a', 'b', 'c'] := by
  have elem (x : Char) (u : List Char) : u ∈ (char x).matches' ↔ u = [x] := Iff.rfl
  simp only [abc, matches'_mul, Language.mem_mul, elem]
  simp [eq_comm]

/-- Every remaining input at a token boundary extends by one letter to a word of
the second token class, including the empty input. -/
theorem append_d_mem (m : ℕ) : input m ++ ['d'] ∈ (abc.star * char 'd').matches' := by
  rw [matches'_mul, matches'_star]
  refine Language.append_mem_mul (Language.join_mem_kstar ?_) rfl
  intro x hx
  exact (mem_abc x).mpr (List.mem_replicate.mp hx).2

variable {M : NFA Char σ} (hM : M.accepts = (abc + abc.star * char 'd').matches')

include hM in
/-- Every prefix of a string of complete blocks has at least one reachable state
in any automaton recognizing the union of the two token classes. -/
theorem reachable (m : ℕ) {p : List Char} (hp : p <+: input m) : (M.eval p).Nonempty := by
  have h : input m ++ ['d'] ∈ M.accepts := by
    rw [hM, matches'_add, Language.mem_add]
    exact .inr (append_d_mem m)
  obtain ⟨u, hu⟩ := hp
  rw [← hu, List.append_assoc, NFA.accepts_eq_acceptsFrom_start, NFA.append_mem_acceptsFrom] at h
  obtain ⟨_, _, hs⟩ := NFA.mem_acceptsFrom.mp h
  obtain ⟨s, hs, _⟩ := NFA.mem_evalFrom_iff_exists.mp hs
  exact ⟨s, hs⟩

include hM in
private theorem scan_input (m : ℕ) : scanLength M (input m) = (input m).length := by
  classical
  unfold scanLength
  apply Nat.findGreatest_eq
  exact reachable hM m (List.take_prefix _ _)

private theorem input_succ (m : ℕ) : input (m + 1) = ['a', 'b', 'c'] ++ input m := by
  rw [input, List.replicate_succ, List.flatten_cons]
  rfl

private theorem input_spec (m : ℕ) : (input m).length = 3 * m ∧ 'd' ∉ input m := by
  induction m with
  | zero => simp [input]
  | succ m ih =>
    simp [input_succ, ih.1, ih.2]
    omega

/-- Neither rule accepts the empty word. -/
theorem nil_not_mem (i : Fin rules.length) : [] ∉ rules[i].1.matches' := by
  change Fin 2 at i
  fin_cases i <;> decide

private theorem first (j : ℕ) :
    IsMaximalMunchToken rules (input (j + 1)) ['a', 'b', 'c'] false := by
  refine ⟨by decide, ⟨input j, (input_succ j).symm⟩, ⟨0, by decide⟩, rfl,
    (mem_abc _).mpr rfl, fun _ _ => Nat.zero_le _, ?_⟩
  intro q i hq hm
  change Fin 2 at i
  fin_cases i
  · rw [(mem_abc q).mp hm]
  · change q ∈ (abc.star * char 'd').matches' at hm
    rw [matches'_mul, Language.mem_mul] at hm
    obtain ⟨u, _, v, hv, he⟩ := hm
    have hv' : v = ['d'] := hv
    exact ((input_spec _).2 (hq.subset (by rw [← he, hv']; simp))).elim

/-- The complete maximal-munch output on `m` blocks consists of `m` first-rule tokens. -/
theorem tokenization (m : ℕ) :
    IsMaximalMunchTokenization rules (input m) (List.replicate m (['a', 'b', 'c'], false)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    exact ⟨input m, input_succ m, first m, ih⟩

include hM in
/-- With `j + 1` blocks left, the scan reaches the end, the last accepting position
is after the first block, and the rewind passes over the remaining `3 * j` letters. -/
theorem scan_pass (j : ℕ) :
    scanLength M (input (j + 1)) = 3 * (j + 1) ∧
    IsMaximalMunchToken rules (input (j + 1)) ['a', 'b', 'c'] false ∧
    scanLength M (input (j + 1)) - 3 = 3 * j := by
  rw [scan_input hM, (input_spec _).1]
  exact ⟨rfl, first j, by omega⟩

include hM in
private theorem cost (m : ℕ) :
    let c := backtrackingCost M (input m) (List.replicate m (['a', 'b', 'c'], false))
    2 * c.1 = 3 * m * (m + 1) ∧ 2 * c.2 + 3 * m = 3 * m * m := by
  induction m with
  | zero => simp [backtrackingCost]
  | succ m ih =>
    obtain ⟨hread, hrewind⟩ := ih
    have drop : (input (m + 1)).drop 3 = input m := by rw [input_succ]; rfl
    have h := scan_pass hM m
    dsimp only
    rw [List.replicate_succ, backtrackingCost]
    simp only [List.length_cons, List.length_nil, drop, h.2.2]
    rw [h.1]
    constructor <;> linarith

include hM in
/-- **Quadratic cost of backtracking maximal munch.** For any automaton recognizing
exactly the union of `abc` and `(abc)*d`, the input `(abc)^m` has length $3m$ and tokenizes
into $m$ copies of `abc`. For every full tokenization the backtracking scanner reads
$3m(m+1)/2$ characters and rewinds over $3m(m-1)/2$. Thus even with direct resets it
reads at least $m^2$ characters, and counting stack pops as well gives exactly $3m^2$ steps.
This counts reads and pops for a fixed machine, including a DFA via `DFA.toNFA`.

Source: T. Reps, *‘Maximal-munch’ tokenization in linear time*, ACM Transactions on
Programming Languages and Systems, 1998, author's version at
<https://research.cs.wisc.edu/wpis/papers/toplas98b.pdf> (Section 1, the backtracking
method, the example with `abc` and `(abc)*d` on input `(abc)^m`, footnote 2 on `a`
and `a*b`, and the remark with footnote 3 on the two backtracking methods) (not read; unverified)
-/
theorem backtracking_quadratic (m : ℕ) :
    (input m).length = 3 * m ∧
    IsMaximalMunchTokenization rules (input m) (List.replicate m (['a', 'b', 'c'], false)) ∧
    ∀ ts, IsMaximalMunchTokenization rules (input m) ts →
      let c := backtrackingCost M (input m) ts
      2 * c.1 = 3 * m * (m + 1) ∧ 2 * c.2 + 3 * m = 3 * m * m ∧
      m * m ≤ c.1 ∧ c.1 + c.2 = 3 * m * m := by
  refine ⟨(input_spec m).1, tokenization m, fun ts ht => ?_⟩
  rw [maximalMunchTokenization_unique ht (tokenization m)]
  obtain ⟨hr, hb⟩ := cost hM m
  exact ⟨hr, hb, by nlinarith, by linarith⟩

end Backtracking

end Cslib.Language.Lexing
