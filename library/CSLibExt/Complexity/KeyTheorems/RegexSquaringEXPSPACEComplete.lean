/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Set.Finite.List

/-!
# Regular expressions with squaring: universality is EXPSPACE-complete

Universality of regular expressions with squaring is `EXPSPACE`-complete. Regular expressions
are encoded in postfix token form over the natural numbers: `0` empty, `1` epsilon, `2`/`3` the
two characters, `4` concatenation, `5` union, `6` star, `7` squaring (`L·L`). The language is
evaluated on a stack of languages; the question is whether the result is every bitstring.

The names below live in the namespace
`MetaMathlibExt.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete`.

## Main definitions

* `starLang` and `concatLang`: Kleene star and concatenation of languages of bitstrings.
* `evalPostfix`: evaluation of a token list on a stack of languages.
* `regexUnivDec`: the decision problem of universality.

## Main results

* `regex_squaring_expspace_complete`: `regexUnivDec` belongs to `EXPSPACE`, and every decision
  problem in `EXPSPACE` has a polynomial-time many-one reduction to it.

## Proof outline

Membership. A bitstring is matched by a stack of pending subexpressions, each of them in one of two
phases, and the pending subexpressions strictly increase along the stack. Hence exponentially many
stacks suffice, a set of stacks is a number with exponentially many bits, and the expression misses
some bitstring exactly when a set without the empty stack can be reached from the initial set. This
reachability is decided by recursive halving of the path. Space bounds come from a small language
of programs over registers holding natural numbers: its programs run on multi-tape machines in the
space that the registers need, and the functions they compute with registers of polynomial length
are closed under bounded primitive recursion and bounded quantification.

Hardness. A rejecting run of a machine using exponential space yields a locally consistent prefix
(of length `r * W + 1`, stopping after the first cell of the rejecting row) of concatenated
configurations padded to a common exponential width `W`, over a finite alphabet written in binary
blocks of fixed length. For an input of length `n`, a token list written in polynomial time
describes the words that are not locally consistent or contain no rejecting cell. Squaring
describes the exponential distance between consecutive rows by polynomially many tokens. The
resulting expression is universal exactly when the machine accepts.

Source: A. R. Meyer and L. J. Stockmeyer, "The equivalence problem for regular expressions with
squaring requires exponential space", Proceedings of the Thirteenth Annual Symposium on
Switching and Automata Theory (1972), 125-129 (not read; unverified). (The exponential-time word
problem in Stockmeyer-Meyer (STOC 1973) is membership, not universality (not read; unverified).)
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

@[expose] public section

/-- **Kleene star of a bitstring language.** For a set $S$ of bitstrings, its Kleene star is the
set of all concatenations $u_1 u_2 \cdots u_k$, for $k \ge 0$, of bitstrings
$u_1, \dots, u_k \in S$; the empty concatenation ($k = 0$) is the empty bitstring. -/
def starLang (S : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ l : List (List Bool), w = l.flatten ∧ ∀ u ∈ l, u ∈ S}

/-- **Concatenation of bitstring languages.** For sets $S$ and $T$ of bitstrings, their
concatenation is the set of all bitstrings $uv$ with $u \in S$ and $v \in T$. -/
def concatLang (S T : Set (List Bool)) : Set (List Bool) :=
  {w | ∃ u v, w = u ++ v ∧ u ∈ S ∧ v ∈ T}

/-- **Evaluation of postfix regular expressions with squaring.** A list of natural-number tokens
is evaluated from left to right on a given stack of languages of bitstrings. Token $0$ pushes the
empty language, token $1$ pushes the language containing only the empty bitstring, and tokens $2$
and $3$ push the languages containing only the one-letter bitstring false, respectively true.
Token $4$ pops the top language $S$ and the language $T$ below it and pushes the concatenation
$TS$; token $5$ pops $S$ and $T$ in the same way and pushes $T \cup S$; token $6$ pops $S$ and
pushes its Kleene star; token $7$ pops $S$ and pushes its square $SS$. When the tokens run out,
the evaluation returns the language on the stack if the stack holds exactly one language. It
fails if the stack holds any other number of languages at the end, if a token is larger than
$7$, or if an operator token finds too few languages on the stack. -/
noncomputable def evalPostfix : List ℕ → List (Set (List Bool)) → Option (Set (List Bool))
  | [], [S] => some S
  | [], _ => none
  | 0 :: rest, stack => evalPostfix rest (∅ :: stack)
  | 1 :: rest, stack => evalPostfix rest ({[]} :: stack)
  | 2 :: rest, stack => evalPostfix rest ({[false]} :: stack)
  | 3 :: rest, stack => evalPostfix rest ({[true]} :: stack)
  | 4 :: rest, S :: T :: stack => evalPostfix rest (concatLang T S :: stack)
  | 5 :: rest, S :: T :: stack => evalPostfix rest (Set.union T S :: stack)
  | 6 :: rest, S :: stack => evalPostfix rest (starLang S :: stack)
  | 7 :: rest, S :: stack => evalPostfix rest (concatLang S S :: stack)
  | _, _ => none

open Classical in
/-- **Universality of postfix regular expressions with squaring.** This is the decision problem
that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of
lists of natural numbers, to a token list whose evaluation as a postfix regular expression with
squaring, started on the empty stack, succeeds and returns the set of all bitstrings. A bitstring
that does not decode to a list of natural numbers is rejected. -/
noncomputable def regexUnivDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List ℕ) x with
  | some toks => decide (evalPostfix toks [] = some Set.univ)
  | none => false

end

namespace Squaring

/-! ### Programs over registers -/

/-- Programs over registers holding natural numbers. `loop r p` repeats: while register `r` is
positive, decrement it and run `p`. -/
private inductive Prog where
  | skip : Prog
  | inc (r : ℕ) : Prog
  | loop (r : ℕ) (p : Prog) : Prog
  | seq (p q : Prog) : Prog

/-- Bounded execution of a register program: every increment stays within `B` (so each register
stays bounded by `max B (s r)` via `Run.le`). -/
private inductive Run (B : ℕ) : Prog → (ℕ → ℕ) → (ℕ → ℕ) → Prop where
  | skip (s) : Run B .skip s s
  | inc (r s) (h : s r + 1 ≤ B) : Run B (.inc r) s (Function.update s r (s r + 1))
  | loopZ (r p s) (h : s r = 0) : Run B (.loop r p) s s
  | loopS (r p s n t u) (h : s r = n + 1) (h₁ : Run B p (Function.update s r n) t)
      (h₂ : Run B (.loop r p) t u) : Run B (.loop r p) s u
  | seq (p q s t u) (h₁ : Run B p s t) (h₂ : Run B q t u) : Run B (.seq p q) s u

private theorem Run.mono {B C : ℕ} (hBC : B ≤ C) {p s t} (h : Run B p s t) : Run C p s t := by
  induction h with
  | skip s => exact .skip s
  | inc r s h => exact .inc r s (h.trans hBC)
  | loopZ r p s h => exact .loopZ r p s h
  | loopS r p s n t u h _ _ ih₁ ih₂ => exact .loopS r p s n t u h ih₁ ih₂
  | seq p q s t u _ _ ih₁ ih₂ => exact .seq p q s t u ih₁ ih₂

/-! ### Register programs on binary tapes -/

section

open Turing

/-- Value of a bit list, least significant bit first. -/
private def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

/-- The tape holding `l` from cell `0` on, blank elsewhere. -/
private def tapeOf (l : List Bool) : ℤ → Option Bool := fun z => if 0 ≤ z then l[z.toNat]? else none

/-- Tape contents and head positions, for tapes indexed by `ℕ`. -/
private abbrev Tp := (ℕ → ℤ → Option Bool) × (ℕ → ℤ)

/-- An action on the single tape `r`: optional bit to write, move, next state. -/
private structure Act1 (S : Type) where
  r : ℕ
  wr : Option Bool
  mv : SignType
  nx : Option S

/-- Control states of a program. -/
private inductive St : Prog → Type where
  | skip : St .skip
  | fwd {r : ℕ} : St (.inc r)
  | back {r : ℕ} : St (.inc r)
  | test {r : ℕ} {p : Prog} : St (.loop r p)
  | yes {r : ℕ} {p : Prog} : St (.loop r p)
  | no {r : ℕ} {p : Prog} : St (.loop r p)
  | body {r : ℕ} {p : Prog} (s : St p) : St (.loop r p)
  | fst {p q : Prog} (s : St p) : St (.seq p q)
  | snd {p q : Prog} (s : St q) : St (.seq p q)

/-- Entry state of a program. -/
private def ent : (p : Prog) → St p
  | .skip => .skip
  | .inc _ => .fwd
  | .loop _ _ => .test
  | .seq p _ => .fst (ent p)

/-- Transition function of a program; `nx = none` means that the program is finished. -/
private def act : {p : Prog} → St p → (ℕ → Option Bool) → Act1 (St p)
  | _, .skip, _ => ⟨0, none, 0, none⟩
  | .inc r, .fwd, h => if h r = some true then ⟨r, some false, 1, some .fwd⟩
      else ⟨r, some true, -1, some .back⟩
  | .inc r, .back, h => if h r = none then ⟨r, none, 1, none⟩ else ⟨r, none, -1, some .back⟩
  | .loop r _, .test, h => if h r = some true then ⟨r, some false, -1, some .yes⟩
      else if h r = some false then ⟨r, some true, 1, some .test⟩
      else ⟨r, none, -1, some .no⟩
  | .loop r p, .yes, h => if h r = none then ⟨r, none, 1, some (.body (ent p))⟩
      else ⟨r, none, -1, some .yes⟩
  | .loop r _, .no, h => if h r = none then ⟨r, none, 1, none⟩
      else ⟨r, some false, -1, some .no⟩
  | .loop _ _, .body s, h => ⟨(act s h).r, (act s h).wr, (act s h).mv,
      some ((act s h).nx.elim .test .body)⟩
  | .seq _ q, .fst s, h => ⟨(act s h).r, (act s h).wr, (act s h).mv,
      some ((act s h).nx.elim (.snd (ent q)) .fst)⟩
  | .seq _ _, .snd s, h => ⟨(act s h).r, (act s h).wr, (act s h).mv, (act s h).nx.map .snd⟩

private theorem act_fwd_t {r : ℕ} {h : ℕ → Option Bool} (e : h r = some true) :
    act (.fwd : St (.inc r)) h = ⟨r, some false, 1, some .fwd⟩ := by simp [act, e]

private theorem act_fwd_f {r : ℕ} {h : ℕ → Option Bool} (e : h r ≠ some true) :
    act (.fwd : St (.inc r)) h = ⟨r, some true, -1, some .back⟩ := by simp [act, e]

private theorem act_test_t {r : ℕ} {p : Prog} {h : ℕ → Option Bool} (e : h r = some true) :
    act (.test : St (.loop r p)) h = ⟨r, some false, -1, some .yes⟩ := by simp [act, e]

private theorem act_test_f {r : ℕ} {p : Prog} {h : ℕ → Option Bool} (e : h r = some false) :
    act (.test : St (.loop r p)) h = ⟨r, some true, 1, some .test⟩ := by simp [act, e]

private theorem act_test_n {r : ℕ} {p : Prog} {h : ℕ → Option Bool} (e : h r = none) :
    act (.test : St (.loop r p)) h = ⟨r, none, -1, some .no⟩ := by simp [act, e]

private theorem act_no_n {r : ℕ} {p : Prog} {h : ℕ → Option Bool} (e : h r = none) :
    act (.no : St (.loop r p)) h = ⟨r, none, 1, none⟩ := by simp [act, e]

private theorem act_no_s {r : ℕ} {p : Prog} {h : ℕ → Option Bool} (e : h r ≠ none) :
    act (.no : St (.loop r p)) h = ⟨r, some false, -1, some .no⟩ := by simp [act, e]

/-- A strict upper bound on the registers a program uses. -/
private def bd : Prog → ℕ
  | .skip => 1
  | .inc r => r + 1
  | .loop r p => max (r + 1) (bd p)
  | .seq p q => max (bd p) (bd q)

private theorem act_r_lt {p : Prog} (s : St p) (h : ℕ → Option Bool) : (act s h).r < bd p := by
  induction s with
  | skip => simp [act, bd]
  | fwd | back | test | yes | no => simp only [act, bd]; split_ifs <;> simp
  | body s ih => simp only [act, bd]; omega
  | fst s ih => simp only [act, bd]; omega
  | snd s ih => simp only [act, bd]; omega

private theorem finite_St : ∀ p : Prog, Finite (St p) := by
  intro p
  induction p with
  | skip => exact .of_surjective (fun _ : Unit => St.skip) fun s => ⟨(), by cases s; rfl⟩
  | inc r =>
    refine .of_surjective (fun b : Bool => (if b then St.fwd else St.back : St (.inc r)))
      fun s => ?_
    cases s
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  | loop r p ih =>
    refine .of_surjective (fun b : Option (Option (Option (St p))) =>
      (match b with
        | none => .test | some none => .yes | some (some none) => .no
        | some (some (some s)) => .body s : St (.loop r p))) fun s => ?_
    cases s with
    | test => exact ⟨none, rfl⟩
    | yes => exact ⟨some none, rfl⟩
    | no => exact ⟨some (some none), rfl⟩
    | body s => exact ⟨some (some (some s)), rfl⟩
  | seq p q ihp ihq =>
    refine .of_surjective (fun b : St p ⊕ St q =>
      (match b with | .inl s => .fst s | .inr s => .snd s : St (.seq p q))) fun s => ?_
    cases s with
    | fst s => exact ⟨.inl s, rfl⟩
    | snd s => exact ⟨.inr s, rfl⟩

/-- Effect of a single-tape action. -/
private def ap {S : Type} (a : Act1 S) (T : Tp) : Option S × Tp :=
  (a.nx, a.wr.elim T.1 (fun b => Function.update T.1 a.r
    (Function.update (T.1 a.r) (T.2 a.r) (some b))), Function.update T.2 a.r (T.2 a.r + a.mv))

/-- Symbols under the heads. -/
private def rd (T : Tp) : ℕ → Option Bool := fun r => T.1 r (T.2 r)

/-- One step of a running program with all heads staying in `[-1, M]`. -/
private def Mv1 (M : ℕ) (p : Prog) (x y : Option (St p) × Tp) : Prop :=
  ∃ s, x.1 = some s ∧ y = ap (act s (rd x.2)) x.2 ∧ ∀ r, -1 ≤ y.2.2 r ∧ y.2.2 r ≤ M

/-- Tape `r` holds the value `s r`, on at most `M` cells, with its head at cell `0`. -/
private def Good (M : ℕ) (s : ℕ → ℕ) (T : Tp) : Prop :=
  ∀ r, (∃ l : List Bool, l.length ≤ M ∧ bval l = s r ∧ T.1 r = tapeOf l) ∧ T.2 r = 0

/-- The tapes `T` with tape `r` replaced by the contents `l` and the head position `j`. -/
private def onR (T : Tp) (r : ℕ) (l : List Bool) (j : ℤ) : Tp :=
  (Function.update T.1 r (tapeOf l), Function.update T.2 r j)

private theorem tapeOf_append_length (pre suf : List Bool) :
    tapeOf (pre ++ suf) (pre.length : ℤ) = suf.head? := by
  simp [tapeOf, List.getElem?_append_right, List.head?_eq_getElem?]

private theorem tapeOf_neg_one (l : List Bool) : tapeOf l (-1) = none := by simp [tapeOf]

private theorem tapeOf_isSome (l : List Bool) {j : ℤ} (h0 : 0 ≤ j) (h : j < l.length) :
    tapeOf l j ≠ none := by
  have : j.toNat < l.length := by omega
  simp [tapeOf, h0, this]

private theorem update_tapeOf (pre suf : List Bool) (b : Bool) :
    Function.update (tapeOf (pre ++ suf)) (pre.length : ℤ) (some b) =
      tapeOf (pre ++ b :: suf.tail) := by
  funext z
  by_cases hz : z = pre.length
  · subst hz; simp [tapeOf_append_length]
  · rw [Function.update_of_ne hz]
    unfold tapeOf
    split_ifs with h0
    · rcases lt_or_ge z.toNat pre.length with h | h
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
      · rw [List.getElem?_append_right h, List.getElem?_append_right h]
        have : z.toNat - pre.length = (z.toNat - pre.length - 1) + 1 := by omega
        rw [this]
        cases suf <;> simp
    · rfl

private theorem rd_onR (T : Tp) (r : ℕ) (l : List Bool) (j : ℤ) :
    rd (onR T r l j) r = tapeOf l j := by
  simp [rd, onR]

private theorem ap_onR_none {S : Type} (T : Tp) (r : ℕ) (l : List Bool) (j : ℤ) (m : SignType)
    (n : Option S) : ap ⟨r, none, m, n⟩ (onR T r l j) = (n, onR T r l (j + m)) := by
  simp [ap, onR]

private theorem ap_onR_some {S : Type} (T : Tp) (r : ℕ) (pre suf : List Bool) (b : Bool)
    (m : SignType)
    (n : Option S) : ap ⟨r, some b, m, n⟩ (onR T r (pre ++ suf) pre.length) =
      (n, onR T r (pre ++ b :: suf.tail) (pre.length + m)) := by
  simp [ap, onR, update_tapeOf]

private theorem onR_bound {M : ℕ} {T : Tp} (hT : ∀ r, -1 ≤ T.2 r ∧ T.2 r ≤ M) (r : ℕ)
    (l : List Bool)
    {j : ℤ} (h0 : -1 ≤ j) (h1 : j ≤ M) : ∀ i, -1 ≤ (onR T r l j).2 i ∧ (onR T r l j).2 i ≤ M := by
  intro i
  by_cases hi : i = r
  · subst hi; simp [onR, h0, h1]
  · simp [onR, hi, hT i]

private theorem onR_self {T : Tp} {r : ℕ} {l : List Bool} (h : T.1 r = tapeOf l) (h0 : T.2 r = 0) :
    onR T r l 0 = T := by
  unfold onR
  rw [← h, ← h0]
  simp

private theorem Good.bound {M : ℕ} {s : ℕ → ℕ} {T : Tp} (h : Good M s T) (r : ℕ) :
    -1 ≤ T.2 r ∧ T.2 r ≤ M := by
  rw [(h r).2]; omega

private theorem Good.onR {M : ℕ} {s : ℕ → ℕ} {T : Tp} (h : Good M s T) (r : ℕ) (l : List Bool)
    (v : ℕ)
    (hl : l.length ≤ M) (hv : bval l = v) : Good M (Function.update s r v) (onR T r l 0) := by
  intro i
  by_cases hi : i = r
  · subst hi; exact ⟨⟨l, hl, by simp [hv], by simp [Squaring.onR]⟩, by simp [Squaring.onR]⟩
  · simpa [Squaring.onR, hi] using h i

open Relation in
/-- Rewinding: a state that moves left on bits and leaves at the first blank. -/
private theorem rewind {M : ℕ} {p : Prog} {T : Tp} (hT : ∀ r, -1 ≤ T.2 r ∧ T.2 r ≤ M) {r : ℕ}
    {q : St p} {n : Option (St p)}
    (h1 : ∀ h, h r = none → act q h = ⟨r, none, 1, n⟩)
    (h2 : ∀ h, h r ≠ none → act q h = ⟨r, none, -1, some q⟩)
    {l : List Bool} (hl : l.length ≤ M) :
    ∀ (k : ℕ) (j : ℤ), j = (k : ℤ) - 1 → j < l.length →
      ReflTransGen (Mv1 M p) (some q, onR T r l j) (n, onR T r l 0) := by
  intro k
  induction k with
  | zero =>
    intro j hj _
    obtain rfl : j = -1 := by omega
    refine .single ⟨q, rfl, ?_, onR_bound hT r l (by omega) (by omega)⟩
    rw [h1 _ (by rw [rd_onR, tapeOf_neg_one]), ap_onR_none]
    simp
  | succ k ih =>
    intro j hj hjl
    refine .head ⟨q, rfl, ?_, onR_bound hT r l (j := j - 1) (by omega) (by omega)⟩
      (ih (j - 1) (by omega) (by omega))
    rw [h2 _ (by rw [rd_onR]; exact tapeOf_isSome l (by omega) hjl), ap_onR_none]
    simp [sub_eq_add_neg]

/-- Binary increment. -/
private def incL : List Bool → List Bool
  | [] => [true]
  | true :: l => false :: incL l
  | false :: l => true :: l

private theorem bval_incL (l : List Bool) : bval (incL l) = bval l + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [incL, bval, ih] <;> omega

private theorem length_incL_le {M : ℕ} (l : List Bool) (hl : l.length ≤ M)
    (h : bval l + 1 < 2 ^ M) :
    (incL l).length ≤ M := by
  induction l generalizing M with
  | nil =>
    cases M with
    | zero => simp [bval] at h
    | succ M => simp [incL]
  | cons b l ih =>
    cases M with
    | zero => simp at hl
    | succ M =>
      cases b
      · simpa [incL] using hl
      · simp only [incL, List.length_cons]
        have := ih (M := M) (by simpa using hl) (by simp [bval, pow_succ] at h; omega)
        omega

/-- Binary decrement of a positive number. -/
private def decL : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: decL l

private theorem bval_decL {n : ℕ} (l : List Bool) (h : bval l = n + 1) : bval (decL l) = n := by
  induction l generalizing n with
  | nil => simp [bval] at h
  | cons b l ih =>
    cases b
    · simp only [bval, Bool.toNat_false, zero_add] at h
      have := ih (n := bval l - 1) (by omega)
      simp only [decL, bval, this, Bool.toNat_true]; omega
    · simp [decL, bval] at h ⊢; omega

private theorem length_decL (l : List Bool) : (decL l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [decL, ih]

private theorem bval_replicate_false (n : ℕ) : bval (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bval, ih]

open Relation in
private theorem run_inc {M r : ℕ} {T : Tp} (hT : ∀ r, -1 ≤ T.2 r ∧ T.2 r ≤ M) (suf : List Bool) :
    ∀ pre : List Bool, (pre ++ suf).length ≤ M → (pre ++ incL suf).length ≤ M →
      ReflTransGen (Mv1 M (.inc r)) (some .fwd, onR T r (pre ++ suf) pre.length)
        (none, onR T r (pre ++ incL suf) 0) := by
  have back (l : List Bool) (hl : l.length ≤ M) (k : ℕ) (hk : k ≤ l.length) :
      ReflTransGen (Mv1 M (.inc r)) (some .back, onR T r l ((k : ℤ) - 1)) (none, onR T r l 0) :=
    rewind hT (q := .back) (fun h hh => by simp [act, hh]) (fun h hh => by simp [act, hh]) hl k _
      rfl (by omega)
  induction suf with
  | nil =>
    intro pre h1 h2
    refine .head ⟨.fwd, rfl, ?_, onR_bound hT r (pre ++ [true]) (j := (pre.length : ℤ) - 1)
      (by omega) (by simp at h1; omega)⟩ (back _ h2 pre.length (by simp))
    have h : rd (onR T r (pre ++ []) pre.length) r = none := by
      rw [rd_onR, tapeOf_append_length]; rfl
    rw [act_fwd_f (by rw [h]; simp), ap_onR_some]
    simp [sub_eq_add_neg, incL]
  | cons b suf ih =>
    intro pre h1 h2
    cases b
    · refine .head ⟨.fwd, rfl, ?_, onR_bound hT r (pre ++ true :: suf) (j := (pre.length : ℤ) - 1)
        (by omega) (by simp at h1; omega)⟩ (back _ h2 pre.length (by simp))
      have h : rd (onR T r (pre ++ false :: suf) pre.length) r = some false := by
        rw [rd_onR, tapeOf_append_length]; rfl
      rw [act_fwd_f (by rw [h]; simp), ap_onR_some]
      simp [sub_eq_add_neg, incL]
    · have := ih (pre ++ [false]) (by simpa using h1) (by simpa [incL] using h2)
      rw [List.append_assoc, List.append_assoc] at this
      refine .head ⟨.fwd, rfl, ?_, onR_bound hT r (pre ++ false :: suf)
        (j := ((pre ++ [false]).length : ℤ)) (by omega) (by simp at h1 ⊢; omega)⟩ this
      have h : rd (onR T r (pre ++ true :: suf) pre.length) r = some true := by
        rw [rd_onR, tapeOf_append_length]; rfl
      rw [act_fwd_t h, ap_onR_some]
      simp

open Relation in
private theorem run_loop_pos {M r : ℕ} {p : Prog} {T : Tp} (hT : ∀ r, -1 ≤ T.2 r ∧ T.2 r ≤ M)
    (suf : List Bool) : ∀ pre : List Bool, (pre ++ suf).length ≤ M → 0 < bval suf →
      ReflTransGen (Mv1 M (.loop r p)) (some .test, onR T r (pre ++ suf) pre.length)
        (some (.body (ent p)), onR T r (pre ++ decL suf) 0) := by
  induction suf with
  | nil => intro pre _ h; simp [bval] at h
  | cons b suf ih =>
    intro pre h1 h2
    cases b
    · have := ih (pre ++ [true]) (by simpa using h1) (by simpa [bval] using h2)
      rw [List.append_assoc, List.append_assoc] at this
      refine .head ⟨.test, rfl, ?_, onR_bound hT r (pre ++ true :: suf)
        (j := ((pre ++ [true]).length : ℤ)) (by omega) (by simp at h1 ⊢; omega)⟩ this
      have h : rd (onR T r (pre ++ false :: suf) pre.length) r = some false := by
        rw [rd_onR, tapeOf_append_length]; rfl
      rw [act_test_f h, ap_onR_some]
      simp
    · refine .head ⟨.test, rfl, ?_, onR_bound hT r (pre ++ false :: suf)
        (j := (pre.length : ℤ) - 1) (by omega) (by simp at h1; omega)⟩
        (rewind hT (q := .yes) (fun h hh => by simp [act, hh]) (fun h hh => by simp [act, hh])
          (l := pre ++ false :: suf) (by simpa using h1) pre.length _ rfl (by simp; omega))
      have h : rd (onR T r (pre ++ true :: suf) pre.length) r = some true := by
        rw [rd_onR, tapeOf_append_length]; rfl
      rw [act_test_t h, ap_onR_some]
      simp [sub_eq_add_neg]

open Relation in
private theorem run_loop_zero {M r : ℕ} {p : Prog} {T : Tp} (hT : ∀ r, -1 ≤ T.2 r ∧ T.2 r ≤ M)
    (suf : List Bool) : ∀ pre : List Bool, (pre ++ suf).length ≤ M → bval suf = 0 →
      ReflTransGen (Mv1 M (.loop r p)) (some .test, onR T r (pre ++ suf) pre.length)
        (none, onR T r (List.replicate (pre ++ suf).length false) 0) := by
  have back : ∀ (l m : List Bool), (l ++ m).length ≤ M →
      ReflTransGen (Mv1 M (.loop r p)) (some .no, onR T r (l ++ m) ((l.length : ℤ) - 1))
        (none, onR T r (List.replicate l.length false ++ m) 0) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro m hm
      refine .single ⟨.no, rfl, ?_, onR_bound hT r _ (by omega) (by omega)⟩
      have h : rd (onR T r ([] ++ m) ((([] : List Bool).length : ℤ) - 1)) r = none := by
        rw [rd_onR]; exact tapeOf_neg_one _
      rw [act_no_n h, ap_onR_none]
      simp
    | append_singleton l b ih =>
      intro m hm
      have := ih (false :: m) (by simpa using hm)
      have e : List.replicate (l ++ [b]).length false ++ m =
          List.replicate l.length false ++ false :: m := by
        simp [List.replicate_succ']
      rw [e]
      refine .head ⟨.no, rfl, ?_, onR_bound hT r (l ++ false :: m) (j := (l.length : ℤ) - 1)
        (by omega) (by simp at hm; omega)⟩ this
      have e2 : (((l ++ [b]).length : ℤ) - 1) = l.length := by simp
      rw [e2, List.append_assoc]
      have h : rd (onR T r (l ++ ([b] ++ m)) l.length) r = some b := by
        rw [rd_onR, tapeOf_append_length]; rfl
      rw [act_no_s (by rw [h]; simp), ap_onR_some]
      simp [sub_eq_add_neg]
  induction suf with
  | nil =>
    intro pre h1 _
    have hb := back pre [] h1
    simp only [List.append_nil] at hb h1 ⊢
    refine .head ⟨.test, rfl, ?_, onR_bound hT r pre (j := (pre.length : ℤ) - 1)
      (by omega) (by omega)⟩ hb
    have h : rd (onR T r pre pre.length) r = none := by
      rw [rd_onR]; have := tapeOf_append_length pre []; simpa using this
    rw [act_test_n h, ap_onR_none]
    simp [sub_eq_add_neg]
  | cons b suf ih =>
    intro pre h1 h2
    cases b
    · have := ih (pre ++ [true]) (by simpa using h1) (by simpa [bval] using h2)
      have e : (pre ++ [true] ++ suf).length = (pre ++ false :: suf).length := by simp
      rw [e, List.append_assoc] at this
      refine .head ⟨.test, rfl, ?_, onR_bound hT r (pre ++ true :: suf)
        (j := ((pre ++ [true]).length : ℤ)) (by omega) (by simp at h1 ⊢; omega)⟩ this
      have h : rd (onR T r (pre ++ false :: suf) pre.length) r = some false := by
        rw [rd_onR, tapeOf_append_length]; rfl
      rw [act_test_f h, ap_onR_some]
      simp
    · simp [bval] at h2

open Relation in
/-- The control program simulates the big-step semantics. -/
private theorem simulate {B M : ℕ} (hB : B < 2 ^ M) {p : Prog} {s t : ℕ → ℕ} (h : Run B p s t) :
    ∀ T, Good M s T → ∃ T', Good M t T' ∧
      ReflTransGen (Mv1 M p) (some (ent p), T) (none, T') := by
  induction h with
  | skip s =>
    intro T hT
    refine ⟨T, hT, .single ⟨.skip, rfl, ?_, hT.bound⟩⟩
    simp [ap, act]
  | inc r s hs =>
    intro T hT
    obtain ⟨⟨l, hl, hv, hc⟩, h0⟩ := hT r
    have hl' := length_incL_le (M := M) l hl (by omega)
    refine ⟨onR T r (incL l) 0, hT.onR r _ _ hl' (by rw [bval_incL, hv]), ?_⟩
    have := run_inc (r := r) hT.bound l [] (by simpa using hl) (by simpa using hl')
    simpa [onR_self hc h0, ent] using this
  | loopZ r p s hs =>
    intro T hT
    obtain ⟨⟨l, hl, hv, hc⟩, h0⟩ := hT r
    refine ⟨onR T r (List.replicate l.length false) 0, ?_, ?_⟩
    · have := hT.onR r (List.replicate l.length false) (s r) (by simpa using hl)
        (by rw [bval_replicate_false, hs])
      simpa using this
    · have := run_loop_zero (r := r) (p := p) hT.bound l [] (by simpa using hl) (by simp [hv, hs])
      simpa [onR_self hc h0, ent] using this
  | loopS r p s n t u hs _ _ ih₁ ih₂ =>
    intro T hT
    obtain ⟨⟨l, hl, hv, hc⟩, h0⟩ := hT r
    obtain ⟨T₁, hT₁, hr₁⟩ := ih₁ (onR T r (decL l) 0) (hT.onR r _ _ (by rwa [length_decL])
      (bval_decL l (by rw [hv, hs])))
    obtain ⟨T₂, hT₂, hr₂⟩ := ih₂ T₁ hT₁
    refine ⟨T₂, hT₂, ?_⟩
    have h1 := run_loop_pos (r := r) (p := p) hT.bound l [] (by simpa using hl) (by omega)
    have h1 : ReflTransGen (Mv1 M (.loop r p)) (some .test, T)
        (some (.body (ent p)), onR T r (decL l) 0) := by simpa [onR_self hc h0] using h1
    refine h1.trans (.trans ?_ hr₂)
    refine ReflTransGen.lift (p := Mv1 M (.loop r p)) (fun x : Option (St p) × Tp =>
      ((some (x.1.elim .test .body) : Option (St (.loop r p))), x.2)) ?_ _ _ hr₁
    rintro ⟨x, X⟩ ⟨y, Y⟩ ⟨q, hq, hy, hb⟩
    obtain rfl : x = some q := hq
    refine ⟨.body q, rfl, ?_, hb⟩
    simp only [ap, Prod.mk.injEq] at hy ⊢
    obtain ⟨rfl, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  | seq p q s t u _ _ ih₁ ih₂ =>
    intro T hT
    obtain ⟨T₁, hT₁, hr₁⟩ := ih₁ T hT
    obtain ⟨T₂, hT₂, hr₂⟩ := ih₂ T₁ hT₁
    refine ⟨T₂, hT₂, ?_⟩
    have h1 := ReflTransGen.lift (p := Mv1 M (.seq p q)) (fun x : Option (St p) × Tp =>
      ((some (x.1.elim (.snd (ent q)) .fst) : Option (St (.seq p q))), x.2)) (by
        rintro ⟨x, X⟩ ⟨y, Y⟩ ⟨q', hq, hy, hb⟩
        obtain rfl : x = some q' := hq
        refine ⟨.fst q', rfl, ?_, hb⟩
        simp only [ap, Prod.mk.injEq] at hy ⊢
        obtain ⟨rfl, rfl⟩ := hy
        exact ⟨rfl, rfl⟩) _ _ hr₁
    have h2 := ReflTransGen.lift (p := Mv1 M (.seq p q)) (fun x : Option (St q) × Tp =>
      ((x.1.map .snd : Option (St (.seq p q))), x.2)) (by
        rintro ⟨x, X⟩ ⟨y, Y⟩ ⟨q', hq, hy, hb⟩
        obtain rfl : x = some q' := hq
        refine ⟨.snd q', rfl, ?_, hb⟩
        simp only [ap, Prod.mk.injEq] at hy ⊢
        obtain ⟨rfl, rfl⟩ := hy
        exact ⟨rfl, rfl⟩) _ _ hr₂
    exact h1.trans h2

end

/-! ### Register programs as multi-tape machines -/

section

open Turing Cslib.Turing.MultiTapeTM Relation

/-- Control states of the machine of a program: loading the input, rewinding, running, output. -/
private inductive MSt (p : Prog) : Type where
  | load : MSt p
  | rew : MSt p
  | run (s : St p) : MSt p
  | out : MSt p

private theorem finite_MSt (p : Prog) : Finite (MSt p) := by
  have := finite_St p
  refine .of_surjective (fun b : Option (Option (Option (St p))) =>
    (match b with
      | none => .load | some none => .rew | some (some none) => .out
      | some (some (some s)) => .run s : MSt p)) fun s => ?_
  cases s with
  | load => exact ⟨none, rfl⟩
  | rew => exact ⟨some none, rfl⟩
  | out => exact ⟨some (some none), rfl⟩
  | run s => exact ⟨some (some (some s)), rfl⟩

/-- Extend a finite family to `ℕ` by a default value. -/
private def xt {α : Type*} {k : ℕ} (f : Fin k → α) (d : α) (r : ℕ) : α := if h :
    r < k then f ⟨r, h⟩ else d

/-- A single-tape action as an action of a `k`-tape machine. -/
private def mk1 {S : Type} (k : ℕ) (m : SignType) (a : Act1 S) (o : Option Bool) :
    Action k Bool S :=
  ⟨m, fun j => if j.1 = a.r then (a.wr.map some, a.mv) else (none, 0), o, a.nx⟩

/-- Transition function of the machine of a program. -/
private def mtr (k : ℕ) (p : Prog) :
    MSt p → Option Bool → (Fin k → Option Bool) → Action k Bool (MSt p)
  | .load, some b, _ => mk1 k 1 ⟨0, some b, 1, some .load⟩ none
  | .load, none, _ => mk1 k 0 ⟨0, some true, -1, some .rew⟩ none
  | .rew, _, w => if xt w none 0 = none then mk1 k 0 ⟨0, none, 1, some (.run (ent p))⟩ none
      else mk1 k 0 ⟨0, none, -1, some .rew⟩ none
  | .run s, _, w => mk1 k 0 ⟨(act s (xt w none)).r, (act s (xt w none)).wr, (act s (xt w none)).mv,
      some ((act s (xt w none)).nx.elim .out .run)⟩ none
  | .out, _, w => mk1 k 0 ⟨0, none, 0, none⟩ (some (xt w none 0 == some true))

/-- The tapes of a configuration. -/
private def tpOf {k : ℕ} {S : Type} {w : List Bool} (c : Cfg k Bool S w) : Tp :=
  (xt c.workTapes (fun _ => none), xt c.workTapePos 0)

private theorem tpOf_mk1 {k : ℕ} {S : Type} {w : List Bool} (c : Cfg k Bool S w) (m : SignType)
    (a : Act1 S) (o : Option Bool) (ha : a.r < k) :
    tpOf ((mk1 k m a o).apply c) = (ap a (tpOf c)).2 := by
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · by_cases hr : r < k
    · by_cases e : r = a.r
      · subst e
        cases hw : a.wr <;> simp [tpOf, xt, mk1, Action.apply, ap, hr, hw]
      · cases hw : a.wr <;> simp [tpOf, xt, mk1, Action.apply, ap, hr, hw, e]
    · have e : r ≠ a.r := by omega
      cases hw : a.wr <;> simp [tpOf, xt, ap, hr, hw, e]
  · by_cases hr : r < k
    · by_cases e : r = a.r
      · subst e; simp [tpOf, xt, mk1, Action.apply, ap, hr]
      · simp [tpOf, xt, mk1, Action.apply, ap, hr, e]
    · have e : r ≠ a.r := by omega
      simp [tpOf, xt, ap, hr, e]

private theorem xt_symbols {k : ℕ} {S : Type} {w : List Bool} (c : Cfg k Bool S w) :
    xt c.workTapeSymbols none = rd (tpOf c) := by
  funext r
  by_cases hr : r < k <;> simp [xt, rd, tpOf, Cfg.workTapeSymbols, hr]

/-- One step whose destination work-tape head positions (`tpOf`) stay in `[-1, M]`. -/
private def Mv (k : ℕ) (p : Prog) (M : ℕ) {w : List Bool} (c c' : Cfg k Bool (MSt p) w) : Prop :=
  stepWith (mtr k p) c = c' ∧ ∀ r, -1 ≤ (tpOf c').2 r ∧ (tpOf c').2 r ≤ M

section
variable {k : ℕ} {p : Prog} {M : ℕ} {w : List Bool}

private theorem Mv.of_mk1 {c : Cfg k Bool (MSt p) w} {q : MSt p} (hq : c.state = some q)
    {m : SignType}
    {a : Act1 (MSt p)} {o : Option Bool} (hk : a.r < k)
    (ha : mtr k p q c.inputSymbol c.workTapeSymbols = mk1 k m a o)
    (hb : ∀ r, -1 ≤ (ap a (tpOf c)).2.2 r ∧ (ap a (tpOf c)).2.2 r ≤ M) :
    Mv k p M c ((mk1 k m a o).apply c) := by
  refine ⟨by simp only [stepWith, hq, ha], ?_⟩
  rw [tpOf_mk1 c m a o hk]
  exact hb

/-- The initial tapes. -/
private abbrev T0 : Tp := (fun _ _ => none, fun _ => 0)

private theorem T0_bound (r : ℕ) : -1 ≤ T0.2 r ∧ T0.2 r ≤ (M : ℤ) := by simp

private theorem load_run (hk : 0 < k) (hM : w.length + 1 ≤ M) (suf : List Bool) :
    ∀ (pre : List Bool) (c : Cfg k Bool (MSt p) w), pre ++ suf = w → c.state = some .load →
      c.inputPos.val = pre.length + 1 → tpOf c = onR T0 0 pre pre.length → c.output = [] →
      ∃ c', ReflTransGen (Mv k p M) c c' ∧ c'.state = some .rew ∧
        tpOf c' = onR T0 0 (w ++ [true]) ((w.length : ℤ) - 1) ∧ c'.output = [] := by
  induction suf with
  | nil =>
    intro pre c hw hs hi ht ho
    rw [List.append_nil] at hw
    subst hw
    have hin : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (Or.inr hi)
    have e : ap ⟨0, some true, -1, some (MSt.rew : MSt p)⟩ (tpOf c) =
        (some .rew, onR T0 0 (pre ++ [true]) ((pre.length : ℤ) - 1)) := by
      rw [ht]
      have := ap_onR_some (S := MSt p) T0 0 pre [] true (-1) (some .rew)
      simpa [sub_eq_add_neg] using this
    refine ⟨_, .single (Mv.of_mk1 (m := 0) (a := ⟨0, some true, -1, some .rew⟩) (o := none) hs hk
      (by rw [hin]; rfl) ?_), rfl, ?_, by simp [mk1, Action.apply, ho]⟩
    · rw [e]
      exact onR_bound T0_bound 0 _ (by omega) (by omega)
    · rw [tpOf_mk1 _ _ _ _ hk, e]
  | cons b suf ih =>
    intro pre c hw hs hi ht ho
    have hlen : pre.length + (suf.length + 1) = w.length := by rw [← hw]; simp
    have hin : c.inputSymbol = some b := by
      rw [inputSymbolInner pre.length (by omega) (by omega)]
      simp [← hw]
    have e : ap ⟨0, some b, 1, some (MSt.load : MSt p)⟩ (tpOf c) =
        (some .load, onR T0 0 (pre ++ [b]) ((pre ++ [b]).length : ℤ)) := by
      rw [ht]
      have := ap_onR_some (S := MSt p) T0 0 pre [] b 1 (some .load)
      simpa using this
    have hmv : Mv k p M c ((mk1 k 1 ⟨0, some b, 1, some .load⟩ none).apply c) :=
      Mv.of_mk1 hs hk (by rw [hin]; rfl) (by
        rw [e]; exact onR_bound T0_bound 0 _ (by omega) (by simp; omega))
    obtain ⟨c', h1, h2⟩ := ih (pre ++ [b]) ((mk1 k 1 ⟨0, some b, 1, some .load⟩ none).apply c)
      (by simp [hw]) rfl (by
        have := moveInputPos_pos_of_ne_right c.inputPos (by omega)
        change (moveInputPos c.inputPos 1).val = _
        have e1 : (1 : SignType) = .pos := rfl
        rw [e1, this]; simp [hi]) (by rw [tpOf_mk1 _ _ _ _ hk, e])
      (by simp [mk1, Action.apply, ho])
    exact ⟨c', .head hmv h1, h2⟩

private theorem rew_run (hk : 0 < k) {l : List Bool} (hl : l.length ≤ M) :
    ∀ (n : ℕ) (j : ℤ), j = (n : ℤ) - 1 → j < l.length → ∀ c : Cfg k Bool (MSt p) w,
      c.state = some .rew → tpOf c = onR T0 0 l j → c.output = [] →
      ∃ c', ReflTransGen (Mv k p M) c c' ∧ c'.state = some (.run (ent p)) ∧
        tpOf c' = onR T0 0 l 0 ∧ c'.output = [] := by
  intro n
  induction n with
  | zero =>
    intro j hj hjl c hs ht ho
    obtain rfl : j = -1 := by omega
    have e : ap ⟨0, none, 1, some (.run (ent p) : MSt p)⟩ (tpOf c) =
        (some (.run (ent p)), onR T0 0 l 0) := by
      rw [ht, ap_onR_none]; simp
    refine ⟨_, .single (Mv.of_mk1 (m := 0) (a := ⟨0, none, 1, some (.run (ent p))⟩) (o := none)
      hs hk ?_ ?_), rfl, ?_, by simp [mk1, Action.apply, ho]⟩
    · simp only [mtr]
      rw [ite_eq_left]
      rw [xt_symbols, ht, rd_onR, tapeOf_neg_one]
    · rw [e]
      exact onR_bound T0_bound 0 _ (by omega) (by omega)
    · rw [tpOf_mk1 _ _ _ _ hk, e]
  | succ n ih =>
    intro j hj hjl c hs ht ho
    have e : ap ⟨0, none, -1, some (.rew : MSt p)⟩ (tpOf c) =
        (some .rew, onR T0 0 l (j - 1)) := by
      rw [ht, ap_onR_none]; simp [sub_eq_add_neg]
    have hmv : Mv k p M c ((mk1 k 0 ⟨0, none, -1, some .rew⟩ none).apply c) := by
      refine Mv.of_mk1 hs hk ?_ ?_
      · simp only [mtr]
        rw [ite_eq_right]
        rw [xt_symbols, ht, rd_onR]
        exact tapeOf_isSome l (by omega) hjl
      · rw [e]
        exact onR_bound T0_bound 0 _ (by omega) (by omega)
    obtain ⟨c', h1, h2⟩ := ih (j - 1) (by omega) (by omega) _ (rfl :
      ((mk1 k 0 ⟨0, none, -1, some .rew⟩ none).apply c).state = some .rew)
      (by rw [tpOf_mk1 _ _ _ _ hk, e]) (by simp [mk1, Action.apply, ho])
    exact ⟨c', .head hmv h1, h2⟩

private theorem prog_run (hk : bd p ≤ k) {x y : Option (St p) × Tp}
    (h : ReflTransGen (Mv1 M p) x y) :
    ∀ c : Cfg k Bool (MSt p) w, c.state = some (x.1.elim .out .run) → tpOf c = x.2 →
      c.output = [] → ∃ c', ReflTransGen (Mv k p M) c c' ∧ c'.state = some (y.1.elim .out .run) ∧
        tpOf c' = y.2 ∧ c'.output = [] := by
  induction h using ReflTransGen.head_induction_on with
  | refl => intro c h1 h2 h3; exact ⟨c, .refl, h1, h2, h3⟩
  | head h _ ih =>
    rename_i x z _
    intro c h1 h2 h3
    obtain ⟨s, hs, hz, hb⟩ := h
    rw [hs] at h1
    have hr : (act s (rd (tpOf c))).r < k := (act_r_lt s _).trans_le hk
    have e : (ap ⟨(act s (rd (tpOf c))).r, (act s (rd (tpOf c))).wr, (act s (rd (tpOf c))).mv,
        some (((act s (rd (tpOf c))).nx).elim MSt.out MSt.run)⟩ (tpOf c)).2 = z.2 := by
      rw [hz, h2]; rfl
    have hmv : Mv k p M c ((mk1 k 0 ⟨(act s (rd (tpOf c))).r, (act s (rd (tpOf c))).wr,
        (act s (rd (tpOf c))).mv,
          some (((act s (rd (tpOf c))).nx).elim .out .run)⟩ none).apply c) :=
      Mv.of_mk1 h1 hr (by simp only [mtr, Option.elim, xt_symbols]) (by rw [e]; exact hb)
    obtain ⟨c', h4, h5⟩ := ih ((mk1 k 0 ⟨(act s (rd (tpOf c))).r, (act s (rd (tpOf c))).wr,
        (act s (rd (tpOf c))).mv, some (((act s (rd (tpOf c))).nx).elim .out .run)⟩ none).apply c)
      (by rw [hz, h2]; rfl) ((tpOf_mk1 c 0 ⟨(act s (rd (tpOf c))).r, (act s (rd (tpOf c))).wr,
        (act s (rd (tpOf c))).mv,
          some (((act s (rd (tpOf c))).nx).elim .out .run)⟩ none hr).trans e)
      (by simp [mk1, Action.apply, h3])
    exact ⟨c', .head hmv h4, h5⟩

private theorem exists_time {c c' : Cfg k Bool (MSt p) w} (h : ReflTransGen (Mv k p M) c c') :
    ∃ t, (stepWith (mtr k p))^[t] c = c' ∧ ∀ s ≤ t, s = 0 ∨
      ∀ r, -1 ≤ (tpOf ((stepWith (mtr k p))^[s] c)).2 r ∧
        (tpOf ((stepWith (mtr k p))^[s] c)).2 r ≤ M := by
  induction h with
  | refl => exact ⟨0, rfl, fun s hs => Or.inl (by omega)⟩
  | tail _ h ih =>
    obtain ⟨t, h1, h2⟩ := ih
    refine ⟨t + 1, by rw [Function.iterate_succ_apply', h1]; exact h.1, fun s hs => ?_⟩
    rcases Nat.lt_or_ge t s with h3 | h3
    · obtain rfl : s = t + 1 := by omega
      right
      rw [Function.iterate_succ_apply', h1, h.1]
      exact h.2
    · exact h2 s h3

end

/-- The registers at the start: register `0` holds the input, coded with a leading one. -/
private def ini (x : List Bool) : ℕ → ℕ := Function.update (fun _ => 0) 0 (bval (x ++ [true]))

/-- The machine of a program halts with the parity of register `0`, on small tapes. -/
private theorem machine_run {k : ℕ} {p : Prog} (hk : bd p ≤ k) (hk0 : 0 < k) {M B : ℕ}
    {w : List Bool}
    (hM : w.length + 1 ≤ M) (hB : B < 2 ^ M) {t : ℕ → ℕ} (h : Run B p (ini w) t) (ht : t 0 ≤ 1) :
    ∃ n, ((stepWith (mtr k p))^[n] (Cfg.init MSt.load w)).state = none ∧
      ((stepWith (mtr k p))^[n] (Cfg.init MSt.load w)).output = [decide (t 0 = 1)] ∧
      ∀ s, ∀ i, -1 ≤ ((stepWith (mtr k p))^[s] (Cfg.init MSt.load w)).workTapePos i ∧
        ((stepWith (mtr k p))^[s] (Cfg.init MSt.load w)).workTapePos i ≤ M := by
  have ht0 : tpOf (Cfg.init MSt.load w : Cfg k Bool (MSt p) w) = T0 := by
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_) <;> simp [tpOf, xt]
  have hT0 : onR T0 0 [] 0 = T0 := by
    refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
    · by_cases hr : r = 0
      · subst hr; funext z; simp [onR, tapeOf]
      · simp [onR, hr]
    · simp [onR]
  obtain ⟨c₁, h1, hs1, ht1, ho1⟩ := load_run (k := k) (p := p) hk0 hM w [] (Cfg.init .load w) rfl
    rfl (by simp) (by rw [ht0]; simpa using hT0.symm) rfl
  obtain ⟨c₂, h2, hs2, ht2, ho2⟩ := rew_run (k := k) (p := p) (w := w) hk0 (l := w ++ [true])
    (by simpa using hM) w.length _ rfl (by simp) c₁ hs1 ht1 ho1
  have hg : Good M (ini w) (onR T0 0 (w ++ [true]) 0) := by
    refine Good.onR (s := fun _ => 0) (T := T0) (fun r => ⟨⟨[], by simp, rfl, ?_⟩, rfl⟩) 0 _ _
      (by simpa using hM) rfl
    funext z; simp [tapeOf]
  obtain ⟨T', hg', hr⟩ := simulate hB h _ hg
  obtain ⟨c₃, h3, hs3, ht3, ho3⟩ := prog_run (k := k) (w := w) hk hr c₂ hs2 ht2 ho2
  have h4 : Mv k p M c₃ ((mk1 k 0 ⟨0, none, 0, none⟩ (some (decide (t 0 = 1)))).apply c₃) := by
    refine Mv.of_mk1 hs3 hk0 ?_ ?_
    · simp only [mtr, xt_symbols, ht3, Option.elim]
      congr 2
      obtain ⟨⟨l, hl, hv, hc⟩, h0⟩ := hg' 0
      simp only [rd, hc, h0]
      rw [← hv] at ht ⊢
      cases l with
      | nil => simp [tapeOf, bval]
      | cons b l =>
        cases b
        · simp only [bval, Bool.toNat_false] at ht ⊢
          have : bval l = 0 := by omega
          simp [tapeOf, this]
        · simp only [bval, Bool.toNat_true] at ht ⊢
          simp [tapeOf]; omega
    · intro r
      simpa [ap, ht3] using hg'.bound r
  obtain ⟨n, hn, hb⟩ := exists_time ((h1.trans h2).trans (h3.tail h4))
  refine ⟨n, by rw [hn]; rfl, by rw [hn]; simp [mk1, Action.apply, ho3], fun s i => ?_⟩
  have key : ∀ s ≤ n, ∀ i, -1 ≤ ((stepWith (mtr k p))^[s] (Cfg.init MSt.load w)).workTapePos i ∧
        ((stepWith (mtr k p))^[s] (Cfg.init MSt.load w)).workTapePos i ≤ M := by
    intro s hs i
    rcases hb s hs with rfl | h
    · simp
    · simpa [tpOf, xt] using h i
  rcases Nat.lt_or_ge n s with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : (stepWith (mtr k p))^[n + d + 1] (Cfg.init MSt.load w) =
        (stepWith (mtr k p))^[n] (Cfg.init MSt.load w) := by
      rw [show n + d + 1 = (d + 1) + n by omega, Function.iterate_add_apply, hn]
      exact Function.iterate_fixed (by simp [stepWith, mk1, Action.apply]) _
    rw [this]
    exact key n le_rfl i
  · exact key s h i

/-- A language decided by a program whose registers have at most `M n` bits is in `DSPACE`. -/
private theorem mem_DSPACE_of_prog {L : List Bool → Bool} (p : Prog) {M σ : ℕ → ℕ} {C : ℕ}
    (hM : ∀ n, M n ≤ C * σ n)
    (h : ∀ x : List Bool, ∃ B t, x.length + 1 ≤ M x.length ∧ B < 2 ^ M x.length ∧
      Run B p (ini x) t ∧ t 0 ≤ 1 ∧ (L x = true ↔ t 0 = 1)) :
    {x | L x = true} ∈ DSPACE σ := by
  classical
  let k := bd p + 1
  let tm : MultiTapeTM k Bool (MSt p) := MultiTapeTM.ofTr .load (mtr k p)
  have hrun : ∀ w n, tm.runFrom (tm.initCfg w) n =
      (stepWith (mtr k p))^[n] (Cfg.init MSt.load w) := fun w n => runFrom_ofTr _ _ _ _
  have key : ∀ w : List Bool, ∃ n, (tm.runFrom (tm.initCfg w) n).Halted ∧
      (tm.runFrom (tm.initCfg w) n).output = [L w] ∧ ∀ s, ∀ i,
        -1 ≤ (tm.runFrom (tm.initCfg w) s).workTapePos i ∧
        (tm.runFrom (tm.initCfg w) s).workTapePos i ≤ (M w.length : ℤ) := by
    intro w
    obtain ⟨B, t, h1, h2, h3, h4, h5⟩ := h w
    obtain ⟨n, a, b, d⟩ := machine_run (k := k) (Nat.le_succ _) (Nat.succ_pos _) h1 h2 h3 h4
    refine ⟨n, by rw [hrun]; exact a, ?_, fun s i => by rw [hrun]; exact d s i⟩
    rw [hrun, b]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h5]
  refine mem_DSPACE_iff.mpr ⟨k * C, k * 2, k, MSt p, finite_MSt p, tm, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨n, h1, h2, _⟩ := key w
    refine ⟨n, h1, h2.trans ?_⟩
    congr 1
    simp [MultiTapeTM.indicator]
  · intro w q
    obtain ⟨n, h1, h2, h3⟩ := key w
    have hc : q.space ≤ ∑ _i : Fin k, (Finset.Icc (-1 : ℤ) (M w.length : ℤ)).card := by
      refine MultiTapeNTM.RunPath.space_le_sum_card _ fun x hx i => ?_
      obtain ⟨j, rfl⟩ := hx
      rw [MultiTapeTM.runPath_apply_eq_runFrom, q.head_eq]
      exact Finset.mem_Icc.mpr (h3 j i)
    refine hc.trans ?_
    simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have e : ((M w.length : ℤ) + 1 - -1).toNat = M w.length + 2 := by omega
    rw [e, Nat.mul_add, Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hM _)) _
  · choose n hn using key
    refine ⟨fun m => Finset.univ.sup fun v : Fin m → Bool => n (List.ofFn v), fun w => ?_⟩
    refine runsInTime_iff_halted.mpr (halted_runFrom_mono ?_ (hn w).1)
    have := Finset.le_sup (f := fun v : Fin w.length → Bool => n (List.ofFn v))
      (Finset.mem_univ fun i => w[i])
    simpa using this

end

/-! ### Polynomially bounded functions of the lengths of the variables -/

/-- Push a value on an environment. -/
private def push (v : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => v
  | i + 1 => s i

/-- Total binary length of the first `k` variables. -/
private def wt (k : ℕ) (s : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range k, (s i).size

/-- Polynomially bounded functions of the lengths of finitely many variables. -/
private def PB (b : (ℕ → ℕ) → ℕ) : Prop := ∃ c k, ∀ s, b s ≤ (wt k s + c) ^ c

private theorem wt_mono {k k' : ℕ} (h : k ≤ k') (s : ℕ → ℕ) : wt k s ≤ wt k' s :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem PB.mono {a b : (ℕ → ℕ) → ℕ} (h : PB b) (hab : ∀ s, a s ≤ b s) : PB a := by
  obtain ⟨c, k, h⟩ := h
  exact ⟨c, k, fun s => (hab s).trans (h s)⟩

private theorem PB.const (n : ℕ) : PB fun _ => n :=
  ⟨n + 1, 0, fun _ => (Nat.le_succ n).trans ((Nat.le_add_left _ _).trans
    (Nat.le_self_pow (Nat.succ_ne_zero n) _))⟩

private theorem PB.mul {a b : (ℕ → ℕ) → ℕ} (ha : PB a) (hb : PB b) : PB fun s => a s * b s := by
  obtain ⟨c, k, ha⟩ := ha
  obtain ⟨c', k', hb⟩ := hb
  refine ⟨c + c', max k k', fun s => (Nat.mul_le_mul (ha s) (hb s)).trans ?_⟩
  rw [pow_add]
  have h1 := wt_mono (le_max_left k k') s
  have h2 := wt_mono (le_max_right k k') s
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

private theorem PB.succ {a : (ℕ → ℕ) → ℕ} (ha : PB a) : PB fun s => a s + 1 := by
  obtain ⟨c, k, ha⟩ := ha
  refine ⟨c + 2, k, fun s => (Nat.succ_le_succ (ha s)).trans ?_⟩
  have h1 : (wt k s + c) ^ c ≤ (wt k s + (c + 2)) ^ c := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ (wt k s + (c + 2)) ^ c := Nat.one_le_pow _ _ (by omega)
  have h3 : 2 * 2 ≤ (wt k s + (c + 2)) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  rw [pow_add]
  calc (wt k s + c) ^ c + 1 ≤ (wt k s + (c + 2)) ^ c * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem PB.add {a b : (ℕ → ℕ) → ℕ} (ha : PB a) (hb : PB b) : PB fun s => a s + b s :=
  (ha.succ.mul hb.succ).mono fun s => by
    nlinarith [Nat.zero_le (a s * b s)]

private theorem PB.pow {a : (ℕ → ℕ) → ℕ} (ha : PB a) (n : ℕ) : PB fun s => a s ^ n := by
  induction n with
  | zero => simpa using PB.const 1
  | succ n ih => simpa [pow_succ] using ih.mul ha

private theorem PB.size (i : ℕ) : PB fun s => (s i).size :=
  ⟨1, i + 1, fun s => by
    have : (s i).size ≤ wt (i + 1) s :=
      Finset.single_le_sum (f := fun i => (s i).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))
    simpa using this.trans (Nat.le_succ _)⟩

private theorem PB.sum {a : ℕ → (ℕ → ℕ) → ℕ} (h : ∀ i, PB (a i)) (k : ℕ) :
    PB fun s => ∑ i ∈ Finset.range k, a i s := by
  induction k with
  | zero => simpa using PB.const 0
  | succ k ih => simpa [Finset.sum_range_succ] using ih.add (h k)

private theorem PB.subst {b : (ℕ → ℕ) → ℕ} (hb : PB b) {g : ℕ → (ℕ → ℕ) → ℕ}
    (hg : ∀ i, PB fun s => (g i s).size) : PB fun s => b fun i => g i s := by
  obtain ⟨c, k, hb⟩ := hb
  exact (((PB.sum hg k).add (.const c)).pow c).mono fun s => hb _

private theorem PB.rename {b : (ℕ → ℕ) → ℕ} (hb : PB b) (σ : ℕ → ℕ) :
    PB fun s => b fun i => s (σ i) :=
  hb.subst fun i => PB.size (σ i)

private theorem PB.push {b g : (ℕ → ℕ) → ℕ} (hb : PB b) (hg : PB fun s => (g s).size) :
    PB fun s => b (Squaring.push (g s) s) := by
  have := hb.subst (g := fun i s => Squaring.push (g s) s i) (by
    rintro (_ | i)
    exacts [hg, PB.size i])
  exact this

/-- A uniform bound under two pushed values of bounded length. -/
private theorem PB.push₂ {b b₁ b₂ : (ℕ → ℕ) → ℕ} (hb : PB b) (h1 : PB b₁) (h2 : PB b₂) :
    ∃ b', PB b' ∧ ∀ s v w, v.size ≤ b₁ s → w.size ≤ b₂ s →
      b (Squaring.push v (Squaring.push w s)) ≤ b' s := by
  obtain ⟨c, k, hb⟩ := hb
  refine ⟨fun s => (b₁ s + b₂ s + (∑ i ∈ Finset.range k, (s i).size) + c) ^ c,
    (((h1.add h2).add (.sum PB.size k)).add (.const c)).pow c, fun s v w hv hw => ?_⟩
  refine (hb _).trans (Nat.pow_le_pow_left ?_ _)
  have h3 : wt k (Squaring.push v (Squaring.push w s)) ≤
      wt (k + 2) (Squaring.push v (Squaring.push w s)) :=
    wt_mono (by omega) _
  have h4 : wt (k + 2) (Squaring.push v (Squaring.push w s)) =
      (∑ i ∈ Finset.range k, (s i).size) + w.size + v.size := by
    simp [wt, Finset.sum_range_succ', Squaring.push]
  omega

/-! ### Program pieces -/

private theorem Run.le {B p s t} (h : Run B p s t) (r : ℕ) : t r ≤ max B (s r) := by
  induction h with
  | skip s => exact le_max_right _ _
  | inc i s h =>
    by_cases e : r = i
    · subst e; rw [Function.update_self]; omega
    · simp [e]
  | loopZ r p s h => exact le_max_right _ _
  | loopS i p s n t u h _ _ ih₁ ih₂ =>
    by_cases e : r = i
    · subst e; simp only [Function.update_self] at ih₁; omega
    · simp only [Function.update_of_ne e] at ih₁; omega
  | seq p q s t u _ _ ih₁ ih₂ => omega

private theorem Run.to {B p s t t'} (h : Run B p s t) (e : t = t') : Run B p s t' := e ▸ h

private theorem Run.from' {B p s s' t} (h : Run B p s t) (e : s = s') : Run B p s' t := e ▸ h

private theorem run_loop {B r : ℕ} {p : Prog} :
    ∀ (n : ℕ) (f : ℕ → ℕ → ℕ), (∀ j ≤ n, f j r = n - j) →
    (∀ j < n, Run B p (Function.update (f j) r (n - j - 1)) (f (j + 1))) →
    Run B (.loop r p) (f 0) (f n) := by
  intro n
  induction n with
  | zero => intro f h0 _; exact .loopZ _ _ _ (h0 0 le_rfl)
  | succ n ih =>
    intro f h0 h
    refine .loopS _ _ _ n (f 1) _ (h0 0 (Nat.zero_le _)) (h 0 (Nat.succ_pos n)) ?_
    refine ih (fun j => f (j + 1)) (fun j hj => ?_) fun j hj => ?_
    · have := h0 (j + 1) (by omega); simp only [this]; omega
    · have := h (j + 1) (by omega)
      rwa [show n + 1 - (j + 1) - 1 = n - j - 1 by omega] at this

/-- Closing goals between iterated register updates. -/
local macro "upd" : tactic => `(tactic| (funext x; simp only [Function.update_apply]; split_ifs <;>
  first | rfl | omega | (subst_vars; first | rfl | omega | simp_all) | simp_all))

private theorem run_clear {B : ℕ} (r : ℕ) (g : ℕ → ℕ) :
    Run B (.loop r .skip) g (Function.update g r 0) := by
  have := run_loop (B := B) (r := r) (p := .skip) (g r) (fun j => Function.update g r (g r - j))
    (fun j _ => by simp) fun j hj => by
      have e : Function.update (Function.update g r (g r - j)) r (g r - j - 1) =
        Function.update g r (g r - (j + 1)) := by simp; rfl
      rw [e]; exact .skip _
  simpa using this

private theorem run_move {B r d : ℕ} (hrd : r ≠ d) (g : ℕ → ℕ) (hB : g d + g r ≤ B) :
    Run B (.loop r (.inc d)) g (Function.update (Function.update g r 0) d (g d + g r)) := by
  have := run_loop (B := B) (r := r) (p := .inc d) (g r)
    (fun j => Function.update (Function.update g r (g r - j)) d (g d + j))
    (fun j _ => by simp [hrd]) fun j hj => by
      have := Run.inc (B := B) d (Function.update (Function.update (Function.update g r (g r - j)) d
        (g d + j)) r (g r - j - 1)) (by simp [hrd.symm]; omega)
      convert this using 1
      funext x
      by_cases h1 : x = d
      · subst h1; simp [hrd.symm]; omega
      · by_cases h2 : x = r
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
  simpa using this

private theorem run_copy {B r d : ℕ} (hrd : r < d) (g : ℕ → ℕ) (h0 : g d = 0) (h1 : g (d + 1) = 0)
    (hB : g r ≤ B) :
    Run B (.seq (.loop r (.seq (.inc d) (.inc (d + 1)))) (.loop (d + 1) (.inc r))) g
      (Function.update g d (g r)) := by
  have a := run_loop (B := B) (r := r) (p := .seq (.inc d) (.inc (d + 1))) (g r)
    (fun j => Function.update (Function.update (Function.update g r (g r - j)) d j) (d + 1) j)
    (fun j _ => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    fun j hj => by
      refine .seq _ _ _ _ _ (.inc _ _ ?_) ?_
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]; omega
      · refine (Run.inc (B := B) (d + 1) _ ?_).to ?_
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]; omega
        · funext x
          by_cases h1 : x = d + 1
          · subst h1
            rw [Function.update_self, Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
            by_cases h2 : x = d
            · subst h2
              rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self]
            · rw [Function.update_of_ne h2, Function.update_of_ne h2]
              by_cases h3 : x = r
              · subst h3; rw [Function.update_self, Function.update_self]; omega
              · rw [Function.update_of_ne h3, Function.update_of_ne h3, Function.update_of_ne h1,
                  Function.update_of_ne h2, Function.update_of_ne h3]
  have b := run_move (B := B) (r := d + 1) (d := r) (by omega) (Function.update (Function.update
    (Function.update g r (g r - g r)) d (g r)) (d + 1) (g r)) (by
      rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]; omega)
  refine .seq _ _ _ _ _ (a.from' ?_) (b.to ?_)
  · funext x
    by_cases h1' : x = d + 1
    · subst h1'; simp [h1]
    · by_cases h2 : x = d
      · subst h2; simp [h0]
      · by_cases h3 : x = r
        · subst h3; simp [h1', h2]
        · simp [h1', h2]
  · funext x
    by_cases h3 : x = r
    · subst h3
      rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self, Function.update_of_ne (by omega)]
      omega
    · rw [Function.update_of_ne h3]
      by_cases h1' : x = d + 1
      · subst h1'; rw [Function.update_self, Function.update_of_ne (by omega), h1]
      · rw [Function.update_of_ne h1', Function.update_of_ne h1']
        by_cases h2 : x = d
        · subst h2; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h3]

/-! ### Functions computed with registers of polynomial length -/

/-- Functions computed by a program with polynomially long registers. The variables sit in the
registers `ρ i < d`; the program puts the value into register `d` and restores the rest. -/
private def PS (f : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ k, ∀ (d : ℕ) (ρ : ℕ → ℕ), (∀ i < k, ρ i < d) → ∃ (p : Prog) (b : (ℕ → ℕ) → ℕ), PB b ∧
    ∀ s g : ℕ → ℕ, (∀ i < k, g (ρ i) = s i) → (∀ r, d ≤ r → g r = 0) →
      Run (2 ^ b s) p g (Function.update g d (f s))

private theorem PS.pb {f : (ℕ → ℕ) → ℕ} (h : PS f) : PB fun s => (f s).size := by
  obtain ⟨k, h⟩ := h
  obtain ⟨p, b, hb, h⟩ := h k id fun i hi => hi
  refine hb.succ.mono fun s => ?_
  have := (h s (fun i => if i < k then s i else 0) (fun i hi => by simp [hi])
    (fun r hr => by simp [not_lt.mpr hr])).le k
  simp only [Function.update_self, lt_self_iff_false, ite_false] at this
  rw [Nat.size_le, pow_succ]
  have := Nat.pos_of_ne_zero (pow_ne_zero (b s) (two_ne_zero (α := ℕ)))
  omega

private theorem PS.congr {f f' : (ℕ → ℕ) → ℕ} (h : PS f) (e : ∀ s, f s = f' s) : PS f' :=
  (funext e : f = f') ▸ h

private theorem PS.zero : PS fun _ => 0 :=
  ⟨0, fun d ρ _ => ⟨.skip, fun _ => 0, .const 0, fun s g _ h => by
    rw [← h d le_rfl, Function.update_eq_self]; exact .skip g⟩⟩

private theorem PS.succ {f : (ℕ → ℕ) → ℕ} (h : PS f) : PS fun s => f s + 1 := by
  obtain ⟨k, h⟩ := h
  refine ⟨k, fun d ρ hρ => ?_⟩
  obtain ⟨p, b, hb, h⟩ := h d ρ hρ
  refine ⟨.seq p (.inc d), fun s => b s + 1, hb.succ, fun s g h1 h2 => ?_⟩
  have h3 := h s g h1 h2
  have h4 := h3.le d
  rw [Function.update_self, h2 d le_rfl] at h4
  have h5 : 0 < 2 ^ b s := by positivity
  refine .seq _ _ _ _ _ (h3.mono (Nat.pow_le_pow_right two_pos (Nat.le_succ _))) ?_
  refine (Run.inc d _ ?_).to ?_
  · rw [Function.update_self, pow_succ]; omega
  · simp

private theorem PS.get (i : ℕ) : PS fun s => s i := by
  refine ⟨i + 1, fun d ρ hρ => ⟨.seq (.loop (ρ i) (.seq (.inc d) (.inc (d + 1))))
    (.loop (d + 1) (.inc (ρ i))), fun s => (s i).size, PB.size i, fun s g h1 h2 => ?_⟩⟩
  have := run_copy (B := 2 ^ (s i).size) (hρ i (Nat.lt_succ_self i)) g (h2 d le_rfl)
    (h2 _ (Nat.le_succ d)) (by rw [h1 i (Nat.lt_succ_self i)]; exact (Nat.lt_size_self _).le)
  rwa [h1 i (Nat.lt_succ_self i)] at this

private theorem PS.rename {f : (ℕ → ℕ) → ℕ} (h : PS f) (σ : ℕ → ℕ) :
    PS fun s => f fun i => s (σ i) := by
  obtain ⟨k, h⟩ := h
  refine ⟨(Finset.range k).sup σ + 1, fun d ρ hρ => ?_⟩
  have hσ : ∀ i < k, σ i < (Finset.range k).sup σ + 1 := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := σ) (Finset.mem_range.mpr hi))
  obtain ⟨p, b, hb, h⟩ := h d (fun i => ρ (σ i)) fun i hi => hρ _ (hσ i hi)
  exact ⟨p, _, hb.rename σ, fun s g h1 h2 => h _ g (fun i hi => h1 _ (hσ i hi)) h2⟩

/-- Overwriting register `d` by register `d + 1`. -/
private theorem run_over {B d : ℕ} (g : ℕ → ℕ) (hB : g (d + 1) ≤ B) :
    Run B (.seq (.loop d .skip) (.loop (d + 1) (.inc d))) g
      (Function.update (Function.update g (d + 1) 0) d (g (d + 1))) := by
  refine .seq _ _ _ _ _ (run_clear d g) ((run_move (by omega) _ ?_).to ?_)
  · rw [Function.update_self, Function.update_of_ne (by omega)]; omega
  · funext x
    by_cases h1 : x = d
    · subst h1; simp
    · by_cases h2 : x = d + 1
      · subst h2; simp
      · simp [h1, h2]

private theorem PS.bind {f g : (ℕ → ℕ) → ℕ} (hf : PS f) (hg : PS g) :
    PS fun s => f (push (g s) s) := by
  have hpb := hg.pb
  obtain ⟨k, hf⟩ := hf
  obtain ⟨k', hg⟩ := hg
  refine ⟨max k k', fun d ρ hρ => ?_⟩
  obtain ⟨p, b, hb, h⟩ := hg d ρ fun i hi => hρ i (lt_of_lt_of_le hi (le_max_right _ _))
  obtain ⟨p', b', hb', h'⟩ := hf (d + 1) (push d ρ) (by
    rintro (_ | i) hi
    · exact Nat.lt_succ_self d
    · exact (hρ i (lt_of_lt_of_le (by omega) (le_max_left _ _))).trans (Nat.lt_succ_self d))
  refine ⟨.seq (.seq p p') (.seq (.loop d .skip) (.loop (d + 1) (.inc d))),
    fun s => b s + b' (push (g s) s), hb.add (hb'.push hpb), fun s r h1 h2 => ?_⟩
  have a1 := (h s r (fun i hi => h1 i (lt_of_lt_of_le hi (le_max_right _ _))) h2).mono
    (Nat.pow_le_pow_right two_pos (Nat.le_add_right (b s) (b' (push (g s) s))))
  have a2 := (h' (push (g s) s) (Function.update r d (g s)) (by
    rintro (_ | i) hi
    · simp [push]
    · have h3 := hρ i (lt_of_lt_of_le (show i < k by omega) (le_max_left _ _))
      simp only [push]
      rw [Function.update_of_ne (by omega), h1 i (lt_of_lt_of_le (by omega) (le_max_left _ _))])
    (fun i hi => by rw [Function.update_of_ne (by omega), h2 i (by omega)])).mono
    (Nat.pow_le_pow_right two_pos (Nat.le_add_left (b' (push (g s) s)) (b s)))
  refine .seq _ _ _ _ _ (.seq _ _ _ _ _ a1 a2) ((run_over _ ?_).to ?_)
  · have e0 : Function.update r d (g s) (d + 1) = 0 := by
      rw [Function.update_of_ne (by omega), h2 (d + 1) (by omega)]
    have := a2.le (d + 1)
    rw [e0] at this
    exact this.trans (by simp)
  · funext x
    by_cases h3 : x = d
    · subst h3; simp
    · by_cases h4 : x = d + 1
      · subst h4; simp [h2]
      · simp [h3, h4]

/-- Primitive recursion on the number of steps; `h` sees the accumulator, then the index. -/
private def pr (z h : (ℕ → ℕ) → ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => z s
  | j + 1 => h (push (pr z h s j) (push j s))

private theorem PS.prec {z n h : (ℕ → ℕ) → ℕ} (hz : PS z) (hn : PS n) (hh : PS h)
    {b₀ : (ℕ → ℕ) → ℕ} (hb₀ : PB b₀) (hF : ∀ s, ∀ j ≤ n s, (pr z h s j).size ≤ b₀ s) :
    PS fun s => pr z h s (n s) := by
  have hpb := hn.pb
  obtain ⟨k₁, hz⟩ := hz
  obtain ⟨k₂, hn⟩ := hn
  obtain ⟨k₃, hh⟩ := hh
  refine ⟨max k₁ (max k₂ k₃), fun d ρ hρ => ?_⟩
  obtain ⟨p₂, b₂, hb₂, h₂⟩ := hn d ρ fun i hi => hρ i (by omega)
  obtain ⟨p₁, b₁, hb₁, h₁⟩ := hz (d + 2) ρ fun i hi => (hρ i (by omega)).trans (by omega)
  obtain ⟨p₃, b₃, hb₃, h₃⟩ := hh (d + 3) (push (d + 2) (push (d + 1) ρ)) (by
    rintro (_ | _ | i) hi
    · simp [push]
    · simp [push]
    · exact (hρ i (by omega)).trans (by omega))
  obtain ⟨b₄, hb₄, h₄⟩ := hb₃.push₂ hb₀ hpb
  refine ⟨.seq (.seq p₂ p₁) (.seq (.loop d (.seq (.seq p₃ (.seq (.loop (d + 2) .skip)
    (.loop (d + 2 + 1) (.inc (d + 2))))) (.inc (d + 1)))) (.seq (.loop (d + 1) .skip)
      (.loop (d + 2) (.inc d)))),
    fun s => b₁ s + b₂ s + b₄ s + b₀ s + (n s).size, (((hb₁.add hb₂).add hb₄).add hb₀).add hpb,
    fun s g h1 h2 => ?_⟩
  generalize hB : b₁ s + b₂ s + b₄ s + b₀ s + (n s).size = B
  have pw : ∀ {b}, b ≤ B → 2 ^ b ≤ 2 ^ B := fun h => Nat.pow_le_pow_right two_pos h
  have a2 := (h₂ s g (fun i hi => h1 i (by omega)) h2).mono (pw (b := b₂ s) (by omega))
  have a1 := (h₁ s (Function.update g d (n s)) (fun i hi => by
    have := hρ i (by omega)
    rw [Function.update_of_ne (by omega), h1 i (by omega)]) (fun i hi => by
    rw [Function.update_of_ne (by omega), h2 i (by omega)])).mono (pw (b := b₁ s) (by omega))
  have hval : ∀ j ≤ n s, pr z h s j ≤ 2 ^ B := fun j hj =>
    (Nat.lt_size_self _).le.trans (pw ((hF s j hj).trans (by omega)))
  have hnv : n s ≤ 2 ^ B := (Nat.lt_size_self _).le.trans (pw (by omega))
  let F : ℕ → ℕ → ℕ := fun j => Function.update (Function.update (Function.update g d (n s - j))
    (d + 1) j) (d + 2) (pr z h s j)
  have loop := run_loop (B := 2 ^ B) (r := d) (p := .seq (.seq p₃ (.seq (.loop (d + 2) .skip)
    (.loop (d + 2 + 1) (.inc (d + 2))))) (.inc (d + 1))) (n s) F (fun j _ => by simp [F]) (by
    intro j hj
    have a3 := (h₃ (push (pr z h s j) (push j s)) (Function.update (F j) d (n s - j - 1)) (by
      rintro (_ | _ | i) hi
      · simp [push, F]
      · simp [push, F]
      · have := hρ i (by omega)
        simp only [push, F]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), h1 i (by omega)])
      (fun i hi => by
        simp only [F]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            h2 i (by omega)])).mono
      (pw (b := b₃ (push (pr z h s j) (push j s))) ((h₄ s _ _ (hF s j hj.le)
        (Nat.size_le_size hj.le)).trans (by omega)))
    refine .seq _ _ _ _ _ (.seq _ _ _ _ _ a3 (run_over _ ?_)) ((Run.inc _ _ ?_).to ?_)
    · rw [Function.update_self]; exact hval (j + 1) hj
    · simp [F]; omega
    · funext x
      by_cases e1 : x = d
      · subst e1; simp [F]; omega
      · by_cases e2 : x = d + 1
        · subst e2; simp [F]
        · by_cases e3 : x = d + 2
          · subst e3; simp [F, pr]
          · by_cases e4 : x = d + 2 + 1
            · subst e4; simpa [F, Function.update_of_ne e1] using (h2 _ (by omega)).symm
            · simp [F, e1, e2, e3, e4])
  change Run (2 ^ (b₁ s + b₂ s + b₄ s + b₀ s + (n s).size)) _ _ _
  rw [hB]
  refine .seq _ _ _ _ _ (.seq _ _ _ _ _ a2 a1) (.seq _ _ _ _ _ (loop.from' ?_)
    (.seq _ _ _ _ _ (run_clear _ _) ((run_move (by omega) _ ?_).to ?_)))
  · funext x
    by_cases e1 : x = d
    · subst e1; simp [F]
    · by_cases e2 : x = d + 1
      · subst e2; simp [F, h2]
      · by_cases e3 : x = d + 2
        · subst e3; simp [F, pr]
        · simp [F, e1, e2, e3]
  · simpa [F] using hval (n s) le_rfl
  · funext x
    by_cases e1 : x = d
    · subst e1; simp [F]
    · by_cases e2 : x = d + 1
      · subst e2; simp [F, h2]
      · by_cases e3 : x = d + 2
        · subst e3; simp [F, h2]
        · simp [F, e1, e2, e3]

/-! ### Arithmetic and predicates in polynomial space -/

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ, pow_add]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  nlinarith [Nat.one_le_two_pow (n := a.size), Nat.one_le_two_pow (n := b.size)]

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- The environment without its first entry. -/
private abbrev tl (s : ℕ → ℕ) : ℕ → ℕ := fun i => s (i + 1)

private theorem PS.tl {f : (ℕ → ℕ) → ℕ} (h : PS f) :
    PS fun s => f (Squaring.tl s) := h.rename (· + 1)

private theorem PS.const (n : ℕ) : PS fun _ => n := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.succ

private theorem PS.comp₁ {F : ℕ → ℕ} {a : (ℕ → ℕ) → ℕ} (hF : PS fun s => F (s 0)) (ha : PS a) :
    PS fun s => F (a s) := hF.bind ha

private theorem PS.comp₂ {F : ℕ → ℕ → ℕ} {a b : (ℕ → ℕ) → ℕ} (hF : PS fun s => F (s 0) (s 1))
    (ha : PS a) (hb : PS b) : PS fun s => F (a s) (b s) := (hF.bind ha.tl).bind hb

private theorem PS.comp₃ {F : ℕ → ℕ → ℕ → ℕ} {a b c : (ℕ → ℕ) → ℕ}
    (hF : PS fun s => F (s 0) (s 1) (s 2))
    (ha : PS a) (hb : PS b) (hc : PS c) : PS fun s => F (a s) (b s) (c s) :=
  ((hF.bind ha.tl.tl).bind hb.tl).bind hc

private theorem PS.comp₄ {F : ℕ → ℕ → ℕ → ℕ → ℕ} {a b c d : (ℕ → ℕ) → ℕ}
    (hF : PS fun s => F (s 0) (s 1) (s 2) (s 3))
    (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) : PS fun s => F (a s) (b s) (c s) (d s) :=
  (((hF.bind ha.tl.tl.tl).bind hb.tl.tl).bind hc.tl).bind hd

private theorem PS.pred {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun s => a s - 1 := by
  have e : ∀ s j, pr (fun _ => 0) (fun s => s 1) s j = j - 1 := by
    intro s j; cases j <;> simp [pr, push]
  refine (PS.prec .zero ha (.get 1) ha.pb fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact Nat.size_le_size (by omega)

private theorem PS.add {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun s => a s + b s := by
  have e : ∀ s j, pr a (fun s => s 0 + 1) s j = a s + j := by
    intro s j; induction j with
    | zero => rfl
    | succ j ih => simp only [pr, push, ih]; rfl
  refine (PS.prec ha hb (PS.get 0).succ ((ha.pb.add hb.pb).add (.const 1)) fun s j hj => ?_).congr
    fun s => e s _
  rw [e]; exact (Nat.size_le_size (by omega)).trans (size_add_le _ _)

private theorem PS.sub {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun s => a s - b s := by
  have e : ∀ s j, pr a (fun s => s 0 - 1) s j = a s - j := by
    intro s j; induction j with
    | zero => rfl
    | succ j ih => simp only [pr, push, ih]; omega
  refine (PS.prec ha hb (PS.get 0).pred ha.pb fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact Nat.size_le_size (by omega)

private theorem PS.mul {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun s => a s * b s := by
  have e : ∀ s j, pr (fun _ => 0) (fun s => s 0 + a fun i => s (i + 2)) s j = a s * j := by
    intro s j; induction j with
    | zero => rfl
    | succ j ih => simp only [pr, push, ih]; rfl
  refine (PS.prec .zero hb ((PS.get 0).add (ha.rename (· + 2))) (ha.pb.add hb.pb)
    fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact (Nat.size_le_size (Nat.mul_le_mul_left _ hj)).trans (size_mul_le _ _)

/-- Predicates decided in polynomial space. -/
private def PP (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ f, PS f ∧ (∀ s, P s → f s = 1) ∧ ∀ s, ¬ P s → f s = 0

private theorem PP.congr {P Q : (ℕ → ℕ) → Prop} (h : PP P) (e : ∀ s, P s ↔ Q s) : PP Q :=
  (funext fun s => propext (e s) : P = Q) ▸ h

private theorem PP.rename {P : (ℕ → ℕ) → Prop} (h : PP P) (σ : ℕ → ℕ) :
    PP fun s => P fun i => s (σ i) := by
  obtain ⟨f, hf, h1, h2⟩ := h
  exact ⟨_, hf.rename σ, fun s => h1 _, fun s => h2 _⟩

private theorem PP.bind {P : (ℕ → ℕ) → Prop} (h : PP P) {g : (ℕ → ℕ) → ℕ} (hg : PS g) :
    PP fun s => P (push (g s) s) := by
  obtain ⟨f, hf, h1, h2⟩ := h
  exact ⟨_, hf.bind hg, fun s => h1 _, fun s => h2 _⟩

private theorem PP.comp₁ {F : ℕ → Prop} {a : (ℕ → ℕ) → ℕ} (hF : PP fun s => F (s 0)) (ha : PS a) :
    PP fun s => F (a s) := hF.bind ha

private theorem PP.comp₂ {F : ℕ → ℕ → Prop} {a b : (ℕ → ℕ) → ℕ} (hF : PP fun s => F (s 0) (s 1))
    (ha : PS a) (hb : PS b) : PP fun s => F (a s) (b s) := (hF.bind ha.tl).bind hb

private theorem PP.comp₃ {F : ℕ → ℕ → ℕ → Prop} {a b c : (ℕ → ℕ) → ℕ}
    (hF : PP fun s => F (s 0) (s 1) (s 2)) (ha : PS a) (hb : PS b) (hc : PS c) :
    PP fun s => F (a s) (b s) (c s) :=
  ((hF.bind ha.tl.tl).bind hb.tl).bind hc

private theorem PP.comp₄ {F : ℕ → ℕ → ℕ → ℕ → Prop} {a b c d : (ℕ → ℕ) → ℕ}
    (hF : PP fun s => F (s 0) (s 1) (s 2) (s 3))
    (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) : PP fun s => F (a s) (b s) (c s) (d s) :=
  (((hF.bind ha.tl.tl.tl).bind hb.tl.tl).bind hc.tl).bind hd

private theorem PP.comp₅ {F : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {a b c d e : (ℕ → ℕ) → ℕ}
    (hF : PP fun s => F (s 0) (s 1) (s 2) (s 3) (s 4))
    (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) (he : PS e) :
    PP fun s => F (a s) (b s) (c s) (d s) (e s) :=
  ((((hF.bind ha.tl.tl.tl.tl).bind hb.tl.tl.tl).bind hc.tl.tl).bind hd.tl).bind he

private theorem PS.ite {P : (ℕ → ℕ) → Prop} [∀ s, Decidable (P s)] {a b : (ℕ → ℕ) → ℕ} (hP : PP P)
    (ha : PS a) (hb : PS b) : PS fun s => if P s then a s else b s := by
  obtain ⟨f, hf, h1, h2⟩ := hP
  refine (PS.prec hb hf (ha.rename (· + 2)) (ha.pb.add hb.pb) fun s j hj => ?_).congr fun s => ?_
  · cases j with
    | zero => exact Nat.le_add_left _ _
    | succ j => exact Nat.le_add_right _ _
  · by_cases h : P s
    · rw [h1 s h]; simp [pr, push, h]
    · rw [h2 s h]; simp [pr, h]

private theorem PP.not {P : (ℕ → ℕ) → Prop} (h : PP P) : PP fun s => ¬ P s := by
  obtain ⟨f, hf, h1, h2⟩ := h
  exact ⟨fun s => 1 - f s, (PS.const 1).sub hf, fun s hs => by simp [h2 s hs],
    fun s hs => by simp [h1 s (not_not.mp hs)]⟩

private theorem PP.and {P Q : (ℕ → ℕ) → Prop} (h : PP P) (h' : PP Q) : PP fun s => P s ∧ Q s := by
  obtain ⟨f, hf, h1, h2⟩ := h
  obtain ⟨g, hg, h3, h4⟩ := h'
  refine ⟨fun s => f s * g s, hf.mul hg, fun s hs => by simp [h1 s hs.1, h3 s hs.2], fun s hs => ?_⟩
  by_cases hp : P s
  · simp [h4 s fun hq => hs ⟨hp, hq⟩]
  · simp [h2 s hp]

private theorem PP.or {P Q : (ℕ → ℕ) → Prop} (h : PP P) (h' : PP Q) : PP fun s => P s ∨ Q s :=
  (h.not.and h'.not).not.congr fun s => by tauto

private theorem PP.imp {P Q : (ℕ → ℕ) → Prop} (h : PP P) (h' : PP Q) : PP fun s => P s → Q s :=
  (h.not.or h').congr fun s => by tauto

private theorem PP.iff {P Q : (ℕ → ℕ) → Prop} (h : PP P) (h' : PP Q) : PP fun s => (P s ↔ Q s) :=
  ((h.imp h').and (h'.imp h)).congr fun s => by tauto

private theorem PP.le {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PP fun s => a s ≤ b s :=
  ⟨fun s => (1 - (a s - b s)), (PS.const 1).sub (ha.sub hb),
    fun s (h : a s ≤ b s) => by simp [h], fun s (h : ¬ a s ≤ b s) => by simp; omega⟩

private theorem PP.lt {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PP fun s => a s < b s :=
  PP.le ha.succ hb

private theorem PP.eq {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PP fun s => a s = b s :=
  ((PP.le ha hb).and (PP.le hb ha)).congr fun s => by omega

private theorem PP.const (P : Prop) : PP fun _ => P := by
  by_cases h : P
  · exact ⟨fun _ => 1, .const 1, fun _ _ => rfl, fun _ h' => absurd h h'⟩
  · exact ⟨fun _ => 0, .zero, fun _ h' => absurd h' h, fun _ _ => rfl⟩

private theorem succ_mod (j m : ℕ) : (j + 1) % m = if j % m + 1 = m then 0 else j % m + 1 := by
  have h := Nat.div_add_mod j m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 := Nat.mod_lt j hm
  have e : j + 1 = m * (j / m) + (j % m + 1) := by omega
  conv_lhs => rw [e, Nat.mul_add_mod]
  split_ifs with h2
  · rw [h2, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem PS.mod {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun s => a s % b s := by
  have e : ∀ s j, pr (fun _ => 0) (fun s => if s 0 + 1 = b (fun i => s (i + 2)) then 0
      else s 0 + 1) s j = j % b s := by
    intro s j; induction j with
    | zero => simp [pr]
    | succ j ih =>
      simp only [pr, push, ih]
      rw [succ_mod]
  refine (PS.prec .zero ha (.ite (.eq (PS.get 0).succ (hb.rename (· + 2))) .zero (PS.get 0).succ)
    ha.pb fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact Nat.size_le_size ((Nat.mod_le _ _).trans hj)

private theorem PS.div {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) : PS fun s => a s / b s := by
  have e : ∀ s j, pr (fun _ => 0) (fun s => if (s 1 + 1) % b (fun i => s (i + 2)) = 0 then s 0 + 1
      else s 0) s j = j / b s := by
    intro s j; induction j with
    | zero => simp [pr]
    | succ j ih =>
      simp only [pr, push, ih]
      rw [Nat.succ_div]
      simp only [Nat.dvd_iff_mod_eq_zero]
      split_ifs <;> simp
  refine (PS.prec .zero ha (.ite (.eq ((PS.get 1).succ.mod (hb.rename (· + 2))) .zero)
    (PS.get 0).succ (.get 0)) ha.pb fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact Nat.size_le_size ((Nat.div_le_self _ _).trans hj)

/-- Iterated division: no bound on the exponent is needed. -/
private theorem PS.divpow {a b c : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) :
    PS fun s => a s / b s ^ c s := by
  have e : ∀ s j, pr a (fun s => s 0 / b (fun i => s (i + 2))) s j = a s / b s ^ j := by
    intro s j; induction j with
    | zero => simp [pr]
    | succ j ih =>
      simp only [pr, push, ih]
      rw [Nat.div_div_eq_div_mul, pow_succ]
  refine (PS.prec ha hc ((PS.get 0).div (hb.rename (· + 2))) ha.pb fun s j hj => ?_).congr
    fun s => e s _
  rw [e]; exact Nat.size_le_size (Nat.div_le_self _ _)

private theorem PS.pow {a c : (ℕ → ℕ) → ℕ} (ha : PS a) (hc : PS c) (hb : PB c) :
    PS fun s => a s ^ c s := by
  have e : ∀ s j, pr (fun _ => 1) (fun s => s 0 * a (fun i => s (i + 2))) s j = a s ^ j := by
    intro s j; induction j with
    | zero => simp [pr]
    | succ j ih => simp only [pr, push, ih]; rw [pow_succ]
  refine (PS.prec (.const 1) hc ((PS.get 0).mul (ha.rename (· + 2)))
    ((hb.mul ha.pb).add (.const 1)) fun s j hj => ?_).congr fun s => e s _
  rw [e]
  have : ∀ j, (a s ^ j).size ≤ j * (a s).size + 1 := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.succ_mul]; have := size_mul_le (a s ^ j) (a s); omega
  exact (this j).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hj))

private theorem PP.testBit {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) :
    PP fun s => (a s).testBit (b s) = true :=
  (PP.eq ((ha.divpow (.const 2) hb).mod (.const 2)) (.const 1)).congr fun s => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp

private theorem PP.ex {P : ℕ → (ℕ → ℕ) → Prop} {n : (ℕ → ℕ) → ℕ} (hn : PS n)
    (hP : PP fun s => P (s 0) fun i => s (i + 1)) : PP fun s => ∃ i < n s, P i s := by
  classical
  have e : ∀ s j, pr (fun _ => 0) (fun s => if P (s 1) (fun i => s (i + 2)) then 1 else s 0) s j =
      if ∃ i < j, P i s then 1 else 0 := by
    intro s j; induction j with
    | zero => simp [pr]
    | succ j ih =>
      simp only [pr, push, ih]
      by_cases h : P j s
      · rw [ite_eq_left h, ite_eq_left ⟨j, Nat.lt_succ_self j, h⟩]
      · rw [ite_eq_right h]
        congr 1
        refine propext ⟨fun ⟨i, hi, h'⟩ => ⟨i, by omega, h'⟩, fun ⟨i, hi, h'⟩ => ⟨i, ?_, h'⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
        exacts [h1, absurd h' h]
  refine ⟨_, PS.prec .zero hn (.ite (hP.rename (· + 1)) (.const 1) (.get 0)) (.const 1)
    fun s j hj => ?_, fun s h => ?_, fun s h => ?_⟩
  · rw [e]; split_ifs <;> simp
  · rw [e, ite_eq_left h]
  · rw [e, ite_eq_right h]

private theorem PP.all {P : ℕ → (ℕ → ℕ) → Prop} {n : (ℕ → ℕ) → ℕ} (hn : PS n)
    (hP : PP fun s => P (s 0) fun i => s (i + 1)) : PP fun s => ∀ i < n s, P i s :=
  (PP.ex (P := fun i s => ¬ P i s) hn hP.not).not.congr fun s => by push Not; rfl

/-- The least `i < n` with `P i`, or `n`. -/
private noncomputable def lst (P : ℕ → Prop) (n : ℕ) : ℕ := sInf {i | P i ∨ n ≤ i}

private theorem lst_le (P : ℕ → Prop) (n : ℕ) : lst P n ≤ n := Nat.sInf_le (Or.inr le_rfl)

private theorem lst_spec {P : ℕ → Prop} {n : ℕ} (h : lst P n < n) : P (lst P n) :=
  (Nat.sInf_mem (s := {i | P i ∨ n ≤ i}) ⟨n, Or.inr le_rfl⟩).resolve_right (by exact not_le.mpr h)

private theorem lst_min {P : ℕ → Prop} {n i : ℕ} (h : i < lst P n) : ¬ P i :=
  fun hp => absurd (Nat.sInf_le (s := {i | P i ∨ n ≤ i}) (Or.inl hp)) (not_le.mpr h)

private theorem lst_eq {P : ℕ → Prop} {n i : ℕ} (hi : i < n) (h : P i) (h' : ∀ j < i, ¬ P j) :
    lst P n = i := by
  rcases Nat.lt_trichotomy (lst P n) i with h1 | h1 | h1
  · exact absurd (lst_spec (h1.trans hi)) (h' _ h1)
  · exact h1
  · exact absurd h (lst_min h1)

private theorem PS.lst {P : ℕ → (ℕ → ℕ) → Prop} {n : (ℕ → ℕ) → ℕ} (hn : PS n)
    (hP : PP fun s => P (s 0) fun i => s (i + 1)) :
    PS fun s => Squaring.lst (fun i => P i s) (n s) := by
  classical
  have e : ∀ s j, pr (fun _ => 0) (fun s => if s 0 = s 1 ∧ ¬ P (s 1) (fun i => s (i + 2))
      then s 1 + 1 else s 0) s j = Squaring.lst (fun i => P i s) j := by
    intro s j; induction j with
    | zero => exact (Nat.le_zero.mp (lst_le _ 0)).symm
    | succ j ih =>
      simp only [pr, push, ih]
      have h1 := lst_le (fun i => P i s) j
      by_cases h : Squaring.lst (fun i => P i s) j = j
      · by_cases h2 : P j s
        · rw [ite_eq_right (by tauto), h]
          exact (lst_eq (Nat.lt_succ_self j) h2 fun i hi =>
            lst_min (P := fun i => P i s) (n := j) (by rw [h]; exact hi)).symm
        · rw [ite_eq_left ⟨h, h2⟩]
          have h3 := lst_le (fun i => P i s) (j + 1)
          rcases Nat.lt_or_ge (Squaring.lst (fun i => P i s) (j + 1)) (j + 1) with h4 | h4
          · have h5 := lst_spec h4
            rcases Nat.lt_succ_iff_lt_or_eq.mp h4 with h6 | h6
            · exact absurd h5 (lst_min (P := fun i => P i s) (n := j) (by omega))
            · rw [h6] at h5; exact absurd h5 h2
          · omega
      · rw [ite_eq_right (by tauto)]
        have h2 : Squaring.lst (fun i => P i s) j < j := by omega
        exact (lst_eq (by omega) (lst_spec h2) fun i hi => lst_min hi).symm
  refine (PS.prec .zero hn (.ite ((PP.eq (.get 0) (.get 1)).and (hP.rename (· + 1)).not)
    (PS.get 1).succ (.get 0)) hn.pb fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact Nat.size_le_size ((lst_le _ _).trans hj)

private theorem PS.of_graph {f b : (ℕ → ℕ) → ℕ} (hb : PS b) (hf : ∀ s, f s ≤ b s)
    (h : PP fun s => s 0 = f fun i => s (i + 1)) : PS f :=
  (PS.lst (P := fun v s => v = f s) hb.succ h).congr fun s =>
    lst_eq (Nat.lt_succ_of_le (hf s)) rfl fun _ hj => hj.ne

private theorem PS.pair {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) :
    PS fun s => Nat.pair (a s) (b s) := by
  unfold Nat.pair
  exact .ite (.lt ha hb) ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)

private theorem PS.unpair₁ {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun s => (a s).unpair.1 := by
  refine PS.comp₁ (F := fun a => a.unpair.1) (PS.of_graph (.get 0) (fun s => Nat.unpair_left_le _)
    ((PP.ex (P := fun w s => Nat.pair (s 0) w = s 1) (PS.get 1).succ
      (.eq (.pair (.get 1) (.get 0)) (.get 2))).congr fun s => ?_)) ha
  constructor
  · rintro ⟨w, _, h⟩; change s 0 = (s 1).unpair.1; rw [← h]; simp
  · intro h; exact ⟨(s 1).unpair.2, Nat.lt_succ_of_le (Nat.unpair_right_le _), by rw [h]; simp⟩

private theorem PS.unpair₂ {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun s => (a s).unpair.2 := by
  refine PS.comp₁ (F := fun a => a.unpair.2) (PS.of_graph (.get 0) (fun s => Nat.unpair_right_le _)
    ((PP.ex (P := fun w s => Nat.pair w (s 0) = s 1) (PS.get 1).succ
      (.eq (.pair (.get 0) (.get 1)) (.get 2))).congr fun s => ?_)) ha
  constructor
  · rintro ⟨w, _, h⟩; change s 0 = (s 1).unpair.2; rw [← h]; simp
  · intro h; exact ⟨(s 1).unpair.1, Nat.lt_succ_of_le (Nat.unpair_left_le _), by rw [h]; simp⟩

private theorem PS.size {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun s => (a s).size := by
  refine PS.comp₁ (F := fun a => a.size) ((PS.lst (P := fun v s => s 0 / 2 ^ v = 0) (PS.get 0).succ
    (.eq (.divpow (.get 1) (.const 2) (.get 0)) .zero)).congr fun s => ?_) ha
  have h1 : (s 0).size ≤ s 0 := by rw [Nat.size_le]; exact Nat.lt_two_pow_self
  refine lst_eq (Nat.lt_succ_of_le h1) ?_ fun j hj => ?_
  · rw [Nat.div_eq_zero_iff]; exact Or.inr (Nat.lt_size_self _)
  · rw [Nat.div_eq_zero_iff]
    have := Nat.lt_size.mp hj
    simpa using this

/-- Counting. -/
private noncomputable def cnt (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | j + 1 => open Classical in if P j then cnt P j + 1 else cnt P j

private theorem cnt_le (P : ℕ → Prop) (n : ℕ) : cnt P n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [cnt]; split_ifs <;> omega

private theorem PS.cnt {P : ℕ → (ℕ → ℕ) → Prop} {n : (ℕ → ℕ) → ℕ} (hn : PS n)
    (hP : PP fun s => P (s 0) fun i => s (i + 1)) :
    PS fun s => Squaring.cnt (fun i => P i s) (n s) := by
  classical
  have e : ∀ s j, pr (fun _ => 0) (fun s => if P (s 1) (fun i => s (i + 2))
      then s 0 + 1 else s 0) s j = Squaring.cnt (fun i => P i s) j := by
    intro s j; induction j with
    | zero => rfl
    | succ j ih => simp only [pr, push, ih, Squaring.cnt]
  refine (PS.prec .zero hn (.ite (hP.rename (· + 1)) (PS.get 0).succ (.get 0)) hn.pb
    fun s j hj => ?_).congr fun s => e s _
  rw [e]; exact Nat.size_le_size ((cnt_le _ _).trans hj)

/-! ### Exponential space from an input padded to exponential length -/

/-- The number coding a bit string: its bits, then a leading one. -/
private def cd (x : List Bool) : ℕ := bval (x ++ [true])

private theorem cd_bounds (x : List Bool) : 2 ^ x.length ≤ cd x ∧ cd x < 2 ^ (x.length + 1) := by
  induction x with
  | nil => simp [cd, bval]
  | cons b x ih =>
    have e : cd (b :: x) = b.toNat + 2 * cd x := rfl
    have hb := Bool.toNat_le b
    rw [e, List.length_cons, pow_succ, pow_succ]
    rw [pow_succ] at ih
    omega

private theorem PB.pow_bound {b : (ℕ → ℕ) → ℕ} (hb : PB b) :
    ∃ C, ∀ s X, 2 ≤ X → (∀ i, (s i).size ≤ X) → b s ≤ X ^ C := by
  obtain ⟨c, k, hb⟩ := hb
  refine ⟨(k + c + 1) * c, fun s X hX hs => (hb s).trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  have h1 : wt k s ≤ k * X := by
    refine (Finset.sum_le_card_nsmul _ _ X fun i _ => hs i).trans ?_
    simp
  have h2 : k + c ≤ X ^ (k + c) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX _)
  calc wt k s + c ≤ k * X + c * X := by nlinarith
    _ = (k + c) * X := by ring
    _ ≤ X ^ (k + c) * X := Nat.mul_le_mul_right _ h2
    _ = X ^ (k + c + 1) := (pow_succ _ _).symm

/-- Doubling register `2` with the help of register `3`. -/
private theorem run_double {B : ℕ} (g : ℕ → ℕ) (h3 : g 3 = 0) (hB : 2 * g 2 ≤ B) :
    Run B (.seq (.loop 2 (.seq (.inc 3) (.inc 3))) (.loop 3 (.inc 2))) g
      (Function.update g 2 (2 * g 2)) := by
  have a := run_loop (B := B) (r := 2) (p := .seq (.inc 3) (.inc 3)) (g 2)
    (fun j => Function.update (Function.update g 2 (g 2 - j)) 3 (2 * j))
    (fun j _ => by simp) fun j hj => by
      refine .seq _ _ _ _ _ (.inc _ _ ?_) ((Run.inc _ _ ?_).to ?_)
      · simp; omega
      · simp; omega
      · upd
  have b := run_move (B := B) (r := 3) (d := 2) (by omega)
    (Function.update (Function.update g 2 (g 2 - g 2)) 3 (2 * g 2)) (by simp; omega)
  refine .seq _ _ _ _ _ (a.from' ?_) (b.to ?_)
  · upd
  · upd

private theorem run_pad {B c E : ℕ} (g : ℕ → ℕ)
    (hg : g = Function.update (Function.update (fun _ => 0) 0 c) 1 E)
    (hB : 2 ^ E ≤ B) :
    Run B (.seq (.inc 2) (.loop 1 (.seq (.loop 2 (.seq (.inc 3) (.inc 3))) (.loop 3 (.inc 2))))) g
      (Function.update (Function.update (fun _ => 0) 0 c) 2 (2 ^ E)) := by
  subst hg
  have h1 : 1 ≤ B := Nat.one_le_two_pow.trans hB
  have a := run_loop (B := B) (r := 1)
    (p := .seq (.loop 2 (.seq (.inc 3) (.inc 3))) (.loop 3 (.inc 2))) E
    (fun j => Function.update (Function.update (Function.update (fun _ => 0) 0 c) 1 (E - j)) 2
      (2 ^ j)) (fun j _ => by simp) fun j hj => by
      refine (run_double _ (by simp) ?_).to ?_
      · have : 2 ^ (j + 1) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos hj
        rw [pow_succ] at this
        simp; omega
      · funext x
        by_cases h1 : x = 2
        · subst h1; simp [pow_succ, mul_comm]
        · by_cases h2 : x = 1
          · subst h2; simp; omega
          · simp [h1, h2]
  refine .seq _ _ _ _ _ (.inc _ _ (by simpa using h1)) ((a.from' ?_).to ?_)
  · upd
  · upd

open Cslib.Turing.MultiTapeTM in
/-- Predicates computed in polynomial space from the input and a number of exponential length are
decided in exponential space. -/
private theorem mem_DSPACE_of_PS {L : List Bool → Bool} {f : (ℕ → ℕ) → ℕ} (hf : PS f)
    (h : ∀ x : List Bool, f (push (cd x) (push (2 ^ (2 * cd x + 2) ^ (cd x).size) fun _ => 0)) =
      if L x = true then 1 else 0) :
    {x | L x = true} ∈ DSPACE fun n => 2 ^ n ^ 3 := by
  have hE : PS fun s => (2 * s 0 + 2) ^ (s 0).size :=
    PS.pow (((PS.const 2).mul (.get 0)).add (.const 2)) (.size (.get 0)) (PB.size 0)
  obtain ⟨k₁, hE⟩ := hE
  obtain ⟨p₁, b₁, hb₁, h₁⟩ := hE 1 (fun _ => 0) fun _ _ => Nat.zero_lt_one
  obtain ⟨k₂, hf⟩ := hf
  obtain ⟨p₂, b₂, hb₂, h₂⟩ := hf 3 (push 0 (push 2 fun _ => 1)) (by
    rintro (_ | _ | i) _ <;> simp [push])
  obtain ⟨C₁, hC₁⟩ := hb₁.pow_bound
  obtain ⟨C₂, hC₂⟩ := hb₂.pow_bound
  refine mem_DSPACE_of_prog (M := fun n => 2 ^ ((n + 3) ^ 2 * (C₁ + C₂ + 3)))
    (C := 2 ^ ((16 * (C₁ + C₂ + 3) + 3) ^ 2 * (C₁ + C₂ + 3)))
    (.seq (.seq (.seq p₁ (.seq (.inc 2) (.loop 1 (.seq (.loop 2 (.seq (.inc 3) (.inc 3)))
      (.loop 3 (.inc 2)))))) p₂) (.seq (.loop 0 .skip) (.loop 3 (.inc 0)))) (fun n => ?_)
      fun x => ?_
  · rw [← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    generalize hD : C₁ + C₂ + 3 = D
    rcases Nat.lt_or_ge n (16 * D) with hn | hn
    · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)).trans (Nat.le_add_right _ _)
    · have h1 : (n + 3) ^ 2 ≤ 16 * n ^ 2 := by nlinarith
      calc (n + 3) ^ 2 * D ≤ 16 * n ^ 2 * D := Nat.mul_le_mul_right _ h1
        _ = 16 * D * n ^ 2 := by ring
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
        _ = n ^ 3 := by ring
        _ ≤ _ := Nat.le_add_left _ _
  · have hc := cd_bounds x
    generalize hcd : cd x = c at hc h
    generalize hEE : (2 * c + 2) ^ c.size = E
    have hsz : c.size ≤ x.length + 1 := Nat.size_le.mpr hc.2
    have h2c : 2 * c + 2 ≤ 2 ^ (x.length + 3) := by
      rw [show x.length + 3 = x.length + 1 + 2 from rfl, pow_add]; omega
    have hE1 : E ≤ 2 ^ ((x.length + 3) * (x.length + 1)) := by
      rw [← hEE, pow_mul]
      exact (Nat.pow_le_pow_left h2c _).trans (Nat.pow_le_pow_right (by positivity) hsz)
    have hX' : 2 ≤ 2 ^ (x.length + 3) ^ 2 := Nat.le_self_pow (by positivity) 2
    have hE2 : E + 1 ≤ 2 ^ (x.length + 3) ^ 2 := by
      have h1 : 2 ^ ((x.length + 3) * (x.length + 1) + 1) ≤ 2 ^ (x.length + 3) ^ 2 :=
        Nat.pow_le_pow_right two_pos (by nlinarith)
      have h2 : 1 ≤ 2 ^ ((x.length + 3) * (x.length + 1)) := Nat.one_le_two_pow
      rw [pow_succ] at h1
      omega
    have hcs : c.size ≤ 2 ^ (x.length + 3) ^ 2 :=
      hsz.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
    have hB1 := hC₁ (fun _ => c) _ hX' fun _ => hcs
    have hB2 := hC₂ (push c (push (2 ^ E) fun _ => 0)) _ hX' (by
      rintro (_ | _ | i)
      · exact hcs
      · simpa [push, Nat.size_pow] using hE2
      · simp [push])
    have hYM : 2 ^ ((x.length + 3) ^ 2 * (C₁ + C₂ + 3)) =
        (2 ^ (x.length + 3) ^ 2) ^ (C₁ + C₂ + 3) := pow_mul _ _ _
    generalize 2 ^ (x.length + 3) ^ 2 = Y at *
    have hbig : b₁ (fun _ => c) + b₂ (push c (push (2 ^ E) fun _ => 0)) + E + 1 <
        Y ^ (C₁ + C₂ + 3) := by
      have e1 : 1 ≤ Y ^ C₁ := Nat.one_le_pow _ _ (by omega)
      have e2 : 1 ≤ Y ^ C₂ := Nat.one_le_pow _ _ (by omega)
      have e3 : Y ^ C₁ + Y ^ C₂ ≤ 2 * (Y ^ C₁ * Y ^ C₂) := by nlinarith
      have e4 : 1 ≤ Y ^ C₁ * Y ^ C₂ := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have e5 : Y ^ (C₁ + C₂ + 3) = Y ^ C₁ * Y ^ C₂ * Y * (Y * Y) := by
        rw [pow_add, pow_add]; ring
      rw [e5]
      have e6 : Y ≤ Y ^ C₁ * Y ^ C₂ * Y := Nat.le_mul_of_pos_left _ e4
      have e7 : 2 * (Y ^ C₁ * Y ^ C₂) ≤ Y ^ C₁ * Y ^ C₂ * Y := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hX'
      have e8 : 4 ≤ Y * Y := Nat.mul_le_mul hX' hX'
      have e9 := Nat.mul_le_mul_left (Y ^ C₁ * Y ^ C₂ * Y) e8
      omega
    have pw : ∀ {b}, b ≤ b₁ (fun _ => c) + b₂ (push c (push (2 ^ E) fun _ => 0)) + E + 1 →
        2 ^ b ≤ 2 ^ (b₁ (fun _ => c) + b₂ (push c (push (2 ^ E) fun _ => 0)) + E + 1) :=
      fun h => Nat.pow_le_pow_right two_pos h
    have hx := h x
    rw [hcd, hEE] at hx
    have hfle : f (push c (push (2 ^ E) fun _ => 0)) ≤ 1 := by rw [hx]; split_ifs <;> omega
    have r1 := (h₁ (fun _ => c) (Function.update (fun _ => 0) 0 c) (fun i _ => by simp)
      (fun r hr => Function.update_of_ne (by omega) _ _)).mono (pw (by omega))
    simp only [hEE] at r1
    have r2 := run_pad (c := c) (E := E) _ rfl (pw (b := E) (by omega))
    have r3 := (h₂ (push c (push (2 ^ E) fun _ => 0))
      (Function.update (Function.update (fun _ => 0) 0 c) 2 (2 ^ E)) (by
        rintro (_ | _ | i) _ <;> simp [push]) (fun r hr => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])).mono
      (pw (by omega))
    generalize f (push c (push (2 ^ E) fun _ => 0)) = v at *
    refine ⟨_, _, ?_, Nat.pow_lt_pow_right one_lt_two (hYM ▸ hbig), .seq _ _ _ _ _ (.seq _ _ _ _ _
      (.seq _ _ _ _ _ ?_ r2) r3)
        (.seq _ _ _ _ _ (run_clear _ _) (run_move (by omega) _ ?_)), ?_, ?_⟩
    · have h1 : x.length + 1 ≤ 2 ^ (x.length + 1) := Nat.lt_two_pow_self.le
      refine h1.trans (Nat.pow_le_pow_right two_pos ?_)
      nlinarith [Nat.zero_le (C₁ + C₂), Nat.zero_le x.length,
        Nat.zero_le ((x.length + 3) ^ 2 * (C₁ + C₂))]
    · simpa [ini, cd] using hcd ▸ r1
    · simpa using hfle.trans Nat.one_le_two_pow
    · simpa using hfle
    · simp [hx]

section

/-! ### Reachability in polynomial space -/

open Relation

/-- Reachability in at most `2 ^ k` steps through numbers below `M`. -/
private def Rch (E : ℕ → ℕ → Prop) (M : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v ∨ E u v
  | k + 1, u, v => ∃ m < M, Rch E M k u m ∧ Rch E M k m v

section
variable {E : ℕ → ℕ → Prop} {M : ℕ}

private theorem Rch.sound {k u v : ℕ} (h : Rch E M k u v) : ReflTransGen E u v := by
  induction k generalizing u v with
  | zero =>
    rcases h with rfl | h
    exacts [.refl, .single h]
  | succ k ih =>
    obtain ⟨m, _, h1, h2⟩ := h
    exact (ih h1).trans (ih h2)

private theorem Rch.of_path : ∀ (k n : ℕ), n ≤ 2 ^ k → ∀ f : ℕ → ℕ, (∀ i ≤ n, f i < M) →
    (∀ i < n, E (f i) (f (i + 1))) → Rch E M k (f 0) (f n) := by
  intro k
  induction k with
  | zero =>
    intro n hn f _ h
    rw [pow_zero] at hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    exacts [Or.inl rfl, Or.inr (h 0 one_pos)]
  | succ k ih =>
    intro n hn f h1 h2
    rw [pow_succ] at hn
    have h3 := ih (min n (2 ^ k)) (min_le_right _ _) f (fun i hi => h1 i (by omega))
      fun i hi => h2 i (by omega)
    have h4 := ih (n - min n (2 ^ k)) (by omega) (fun i => f (min n (2 ^ k) + i))
      (fun i hi => h1 _ (by omega)) fun i hi => h2 _ (by omega)
    refine ⟨f (min n (2 ^ k)), h1 _ (min_le_left _ _), h3, ?_⟩
    simpa [Nat.add_sub_cancel' (min_le_left n (2 ^ k))] using h4

private theorem exists_short (hE : ∀ a b, E a b → b < M) {u v : ℕ} (hu : u < M)
    (h : ReflTransGen E u v) :
    ∃ n < M, ∃ f : ℕ → ℕ, f 0 = u ∧ f n = v ∧ (∀ i ≤ n, f i < M) ∧
      ∀ i < n, E (f i) (f (i + 1)) := by
  classical
  have h1 : ∃ n, ∃ f : ℕ → ℕ, f 0 = u ∧ f n = v ∧ ∀ i < n, E (f i) (f (i + 1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, f, h1, h2, h3⟩ := ih
      refine ⟨n + 1, fun i => if i ≤ n then f i else c, by simp [h1], by simp, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i n with h | h
      · simpa [h.le, Nat.succ_le_of_lt h] using h3 i h
      · obtain rfl : i = n := by omega
        simpa [h2] using hbc
  obtain ⟨f, h2, h3, h4⟩ := Nat.find_spec h1
  have hmin := fun m (hm : m < Nat.find h1) => Nat.find_min h1 hm
  generalize Nat.find h1 = n at *
  have hb : ∀ i ≤ n, f i < M := by
    intro i hi
    cases i with
    | zero => rw [h2]; exact hu
    | succ i => exact hE _ _ (h4 i (by omega))
  have inj : ∀ i j, i < j → j ≤ n → f i ≠ f j := by
    intro i j hij hj e
    refine hmin (n - (j - i)) (by omega)
      ⟨fun t => if t ≤ i then f t else f (t + (j - i)), by simp [h2], ?_, ?_⟩
    · beta_reduce
      split_ifs with h
      · obtain rfl : j = n := by omega
        rw [show j - (j - i) = i by omega, e, h3]
      · rw [show n - (j - i) + (j - i) = n by omega, h3]
    · intro t ht
      beta_reduce
      rcases Nat.lt_trichotomy t i with h | rfl | h
      · rw [ite_eq_left h.le, ite_eq_left (by omega)]; exact h4 t (by omega)
      · rw [ite_eq_left le_rfl, ite_eq_right (by omega), e, show t + 1 + (j - t) = j + 1 by omega]
        exact h4 j (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact h4 _ (by omega)
  refine ⟨n, ?_, f, h2, h3, hb, h4⟩
  have := Fintype.card_le_of_injective (fun i : Fin (n + 1) => (⟨f i, hb i (by omega)⟩ : Fin M))
    fun i j hij => by
      have e : f i = f j := congrArg Fin.val hij
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd e (inj i j h (by omega))
      · exact Fin.ext h
      · exact absurd e.symm (inj j i h (by omega))
  simpa using this

private theorem rch_iff (hE : ∀ a b, E a b → b < M) {u v k : ℕ} (hu : u < M) (hk : M ≤ 2 ^ k) :
    Rch E M k u v ↔ ReflTransGen E u v := by
  refine ⟨Rch.sound, fun h => ?_⟩
  obtain ⟨n, hn, f, h1, h2, h3, h4⟩ := exists_short hE hu h
  rw [← h1, ← h2]
  exact .of_path k n (by omega) f h3 h4

end

/-! ### Depth-first search with a stack in one number -/

/-- One step of the search: a leaf returns its value to the node below it. -/
private noncomputable def dfs (B : ℕ) (lf vl : ℕ → Prop) (a b c : ℕ → ℕ) (w : ℕ) : ℕ :=
  open Classical in
  if lf (w % B) then
    if w / B = 0 then w
    else (if vl (w % B) then b (w / B % B) else c (w / B % B)) + B * (w / B / B)
  else a (w % B) + B * w

/-- The step, cut off at `T`. -/
private noncomputable def dfsT (B T : ℕ) (lf vl : ℕ → Prop) (a b c : ℕ → ℕ) (w : ℕ) : ℕ :=
  if dfs B lf vl a b c w < T then dfs B lf vl a b c w else w

/-- The search from `z` returns the truth value `β` within `n` steps. -/
private def Ev (B T : ℕ) (lf vl : ℕ → Prop) (a b c : ℕ → ℕ) (d z n : ℕ) (β : Prop) : Prop :=
  ∀ st < B ^ d, ∃ z', 0 < z' ∧ z' < B ∧ lf z' ∧ (vl z' ↔ β) ∧
    ∃ m ≤ n, (dfsT B T lf vl a b c)^[m] (z + B * st) = z' + B * st

section
variable {B T : ℕ} {lf vl : ℕ → Prop} {a b c : ℕ → ℕ}

private theorem Ev.mono {d z n n' : ℕ} {β β' : Prop} (h : Ev B T lf vl a b c d z n β) (hn : n ≤ n')
    (hβ : β ↔ β') : Ev B T lf vl a b c d z n' β' := by
  intro st hst
  obtain ⟨z', h1, h2, h3, h4, m, h5, h6⟩ := h st hst
  exact ⟨z', h1, h2, h3, h4.trans hβ, m, h5.trans hn, h6⟩

private theorem Ev.leaf {d z n : ℕ} {β : Prop} (h0 : 0 < z) (h1 : z < B) (h2 : lf z)
    (h3 : vl z ↔ β) :
    Ev B T lf vl a b c d z n β := fun _ _ => ⟨z, h0, h1, h2, h3, 0, Nat.zero_le _, rfl⟩

private theorem add_mul_mod' {z st : ℕ} (h : z < B) : (z + B * st) % B = z := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private theorem add_mul_div' {z st : ℕ} (h : z < B) : (z + B * st) / B = st := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

private theorem add_mul_lt {z st d : ℕ} (h : z < B) (hs : st < B ^ d) :
    z + B * st < B ^ (d + 1) := by
  rw [pow_succ, mul_comm (B ^ d)]
  calc z + B * st < B + B * st := by omega
    _ = B * (st + 1) := by ring
    _ ≤ B * B ^ d := Nat.mul_le_mul_left _ hs

private theorem Ev.node {d z n n' : ℕ} {α β : Prop} (h0 : 0 < z) (h1 : z < B) (h2 : ¬ lf z)
    (ha : a z < B)
    (hb : b z < B) (hc : c z < B) (hT : B ^ (d + 2) ≤ T)
    (h3 : Ev B T lf vl a b c (d + 1) (a z) n α) (h4 : α → Ev B T lf vl a b c d (b z) n' β)
    (h5 : ¬ α → Ev B T lf vl a b c d (c z) n' β) : Ev B T lf vl a b c d z (n + n' + 2) β := by
  intro st hst
  have hw := add_mul_lt h1 hst
  have s1 : dfsT B T lf vl a b c (z + B * st) = a z + B * (z + B * st) := by
    have : dfs B lf vl a b c (z + B * st) = a z + B * (z + B * st) := by
      unfold dfs; rw [add_mul_mod' h1, ite_eq_right h2]
    unfold dfsT
    rw [this, ite_eq_left ((add_mul_lt ha hw).trans_le hT)]
  obtain ⟨z₁, g1, g2, g3, g4, m₁, g5, g6⟩ := h3 _ hw
  have hT' : B ^ (d + 1) ≤ T := (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)).trans hT
  have key : ∀ y, y < B → (open Classical in if vl z₁ then b z else c z) = y →
      Ev B T lf vl a b c d y n' β → ∃ z', 0 < z' ∧ z' < B ∧ lf z' ∧ (vl z' ↔ β) ∧
        ∃ m ≤ n + n' + 2, (dfsT B T lf vl a b c)^[m] (z + B * st) = z' + B * st := by
    intro y hy e h
    obtain ⟨z', k1, k2, k3, k4, m₂, k5, k6⟩ := h st hst
    have s2 : dfsT B T lf vl a b c (z₁ + B * (z + B * st)) = y + B * st := by
      have : dfs B lf vl a b c (z₁ + B * (z + B * st)) = y + B * st := by
        unfold dfs
        rw [add_mul_mod' g2, add_mul_div' g2, ite_eq_left g3, ite_eq_right (by omega),
          add_mul_mod' h1,
          add_mul_div' h1, e]
      unfold dfsT
      rw [this, ite_eq_left ((add_mul_lt hy hst).trans_le hT')]
    refine ⟨z', k1, k2, k3, k4, m₂ + ((m₁ + 1) + 1), by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_succ_apply, s1,
      g6, s2, k6]
  by_cases hα : α
  · exact key _ hb (ite_eq_left (g4.mpr hα)) (h4 hα)
  · exact key _ hc (ite_eq_right fun h => hα (g4.mp h)) (h5 hα)

private theorem Ev.done {z n N : ℕ} {β : Prop} (h : Ev B T lf vl a b c 0 z n β) (hN : n ≤ N) :
    vl ((dfsT B T lf vl a b c)^[N] z) ↔ β := by
  obtain ⟨z', h1, h2, h3, h4, m, h5, h6⟩ := h 0 (by simp)
  rw [mul_zero, add_zero, add_zero] at h6
  have hf : dfsT B T lf vl a b c z' = z' := by
    have : dfs B lf vl a b c z' = z' := by
      unfold dfs
      rw [Nat.mod_eq_of_lt h2, ite_eq_left h3, ite_eq_left (Nat.div_eq_of_lt h2)]
    unfold dfsT
    rw [this, ite_self]
  rw [show N = (N - m) + m by omega, Function.iterate_add_apply, h6, Function.iterate_fixed hf]
  exact h4

end

/-- A node of the search: level, rank, and the two ends. -/
private def nd (k r u v : ℕ) : ℕ := Nat.pair (Nat.pair k r) (Nat.pair u v) + 1

/-- Level of a node. -/
private def nk (z : ℕ) : ℕ := (z - 1).unpair.1.unpair.1
/-- Rank of a node. -/
private def nr (z : ℕ) : ℕ := (z - 1).unpair.1.unpair.2
/-- First end of a node. -/
private def nu (z : ℕ) : ℕ := (z - 1).unpair.2.unpair.1
/-- Second end of a node. -/
private def nv (z : ℕ) : ℕ := (z - 1).unpair.2.unpair.2

section
variable (k r u v : ℕ)

private theorem nk_nd : nk (nd k r u v) = k := by simp [nk, nd]

private theorem nr_nd : nr (nd k r u v) = r := by simp [nr, nd]

private theorem nu_nd : nu (nd k r u v) = u := by simp [nu, nd]

private theorem nv_nd : nv (nd k r u v) = v := by simp [nv, nd]

end

private theorem nd_lt {P k r u v : ℕ} (hk : k < P) (hr : r < P) (hu : u < P) (hv : v < P) :
    nd k r u v < P ^ 4 + 1 := by
  have h1 : Nat.pair k r < P ^ 2 := (Nat.pair_lt_max_add_one_sq _ _).trans_le
    (Nat.pow_le_pow_left (by omega) 2)
  have h2 : Nat.pair u v < P ^ 2 := (Nat.pair_lt_max_add_one_sq _ _).trans_le
    (Nat.pow_le_pow_left (by omega) 2)
  have h3 : Nat.pair (Nat.pair k r) (Nat.pair u v) < (P ^ 2) ^ 2 :=
    (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)
  rw [← pow_mul] at h3
  exact Nat.succ_lt_succ h3

/-- Values of the leaves. -/
private def lv (E : ℕ → ℕ → Prop) (z : ℕ) : Prop := nr z ≠ 0 ∧ (nu z = nv z ∨ E (nu z) (nv z))
/-- The subproblem of a node. -/
private def na (M z : ℕ) : ℕ :=
  if nr z % 2 = 1 then nd (nk z - 1) (2 * M - 1) (nu z) (nr z / 2)
  else nd (nk z - 1) (2 * M - 1) (nr z / 2) (nv z)
/-- Continuation after success. -/
private def nb (z : ℕ) :
    ℕ := if nr z % 2 = 1 then nd (nk z) (nr z - 1) (nu z) (nv z) else nd 0 1 0 0
/-- Continuation after failure. -/
private def nc (z : ℕ) : ℕ :=
  if nr z / 2 = 0 then nd 0 0 0 0
  else nd (nk z) (if nr z % 2 = 1 then nr z - 2 else nr z - 1) (nu z) (nv z)

/-- Number of steps on level `k`. -/
private def cst (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * M * (cst M k + 2)

private theorem cst_le (M k : ℕ) : cst M k + 2 ≤ 2 * (2 * M + 2) ^ k := by
  induction k with
  | zero => simp [cst]
  | succ k ih =>
    rw [cst, pow_succ]
    have h1 := Nat.mul_le_mul_left (2 * M) ih
    have h2 : 1 ≤ (2 * M + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith

section
variable {E : ℕ → ℕ → Prop} {M K : ℕ}

private theorem ev_rch (hM : 0 < M) (k : ℕ) : ∀ d, d + k ≤ K → ∀ u < M, ∀ v < M,
    Ev ((2 * M + K + 2) ^ 4 + 1) (((2 * M + K + 2) ^ 4 + 1) ^ (K + 2)) (fun z => nk z = 0) (lv E)
      (na M) nb nc d (nd k (2 * M - 1) u v) (cst M k) (Rch E M k u v) := by
  induction k with
  | zero =>
    intro d hd u hu v hv
    refine .leaf (Nat.succ_pos _) (nd_lt (by omega) (by omega) (by omega) (by omega)) (nk_nd ..) ?_
    unfold lv
    rw [nr_nd, nu_nd, nv_nd]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  | succ k ih =>
    intro d hd u hu v hv
    have key : ∀ r < 2 * M, Ev ((2 * M + K + 2) ^ 4 + 1) (((2 * M + K + 2) ^ 4 + 1) ^ (K + 2))
        (fun z => nk z = 0) (lv E) (na M) nb nc d (nd (k + 1) r u v) ((r + 1) * (cst M k + 2))
        ((r % 2 = 0 ∧ Rch E M k (r / 2) v) ∨
          ∃ m, 2 * m + 1 ≤ r ∧ Rch E M k u m ∧ Rch E M k m v) := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r IH =>
        intro hr
        have e : (r + 1) * (cst M k + 2) = cst M k + r * (cst M k + 2) + 2 := by ring
        rw [e]
        have mon : ∀ r' < r, (r' + 1) * (cst M k + 2) ≤ r * (cst M k + 2) := fun r' h =>
          Nat.mul_le_mul_right _ h
        have hT : ((2 * M + K + 2) ^ 4 + 1) ^ (d + 2) ≤ ((2 * M + K + 2) ^ 4 + 1) ^ (K + 2) :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
        · have ea : na M (nd (k + 1) r u v) = nd k (2 * M - 1) (r / 2) v := by
            unfold na; rw [nr_nd, nk_nd, nv_nd, h2]; rfl
          have eb : nb (nd (k + 1) r u v) = nd 0 1 0 0 := by unfold nb; rw [nr_nd, h2]; rfl
          refine Ev.node (α := Rch E M k (r / 2) v) (Nat.succ_pos _)
            (nd_lt (by omega) (by omega) (by omega) (by omega)) (by rw [nk_nd]; omega)
            (by rw [ea]; exact nd_lt (by omega) (by omega) (by omega) (by omega))
            (by rw [eb]; exact nd_lt (by omega) (by omega) (by omega) (by omega)) ?_ hT
            (by rw [ea]; exact ih (d + 1) (by omega) _ (by omega) _ hv) (fun h => ?_) fun h => ?_
          · unfold nc
            split_ifs <;> exact nd_lt (by first | omega | (simp only [nk_nd]; omega))
              (by first | omega | (simp only [nr_nd]; omega))
              (by first | omega | (simp only [nu_nd]; omega))
              (by first | omega | (simp only [nv_nd]; omega))
          · rw [eb]
            refine .leaf (Nat.succ_pos _) (nd_lt (by omega) (by omega) (by omega) (by omega))
              (nk_nd ..) ?_
            unfold lv
            rw [nr_nd, nu_nd, nv_nd]
            exact ⟨fun _ => Or.inl ⟨h2, h⟩, fun _ => ⟨one_ne_zero, Or.inl rfl⟩⟩
          · unfold nc
            rw [nr_nd, nk_nd, nu_nd, nv_nd]
            split_ifs with h3 h4
            · refine .leaf (Nat.succ_pos _) (nd_lt (by omega) (by omega) (by omega) (by omega))
                (nk_nd ..) ?_
              unfold lv
              rw [nr_nd]
              refine ⟨fun h' => absurd rfl h'.1, ?_⟩
              rintro (h' | ⟨m, h', _⟩)
              exacts [absurd h'.2 h, by omega]
            · omega
            · refine (IH (r - 1) (by omega) (by omega)).mono (mon _ (by omega)) ?_
              constructor
              · rintro (h' | ⟨m, h', h5⟩)
                exacts [by omega, Or.inr ⟨m, by omega, h5⟩]
              · rintro (h' | ⟨m, h', h5⟩)
                exacts [absurd h'.2 h, Or.inr ⟨m, by omega, h5⟩]
        · have ea : na M (nd (k + 1) r u v) = nd k (2 * M - 1) u (r / 2) := by
            unfold na; rw [nr_nd, nk_nd, nu_nd, h2]; rfl
          have eb : nb (nd (k + 1) r u v) = nd (k + 1) (r - 1) u v := by
            unfold nb; rw [nr_nd, nk_nd, nu_nd, nv_nd, h2]; rfl
          refine Ev.node (α := Rch E M k u (r / 2)) (Nat.succ_pos _)
            (nd_lt (by omega) (by omega) (by omega) (by omega)) (by rw [nk_nd]; omega)
            (by rw [ea]; exact nd_lt (by omega) (by omega) (by omega) (by omega))
            (by rw [eb]; exact nd_lt (by omega) (by omega) (by omega) (by omega)) ?_ hT
            (by rw [ea]; exact ih (d + 1) (by omega) _ hu _ (by omega)) (fun h => ?_) fun h => ?_
          · unfold nc
            split_ifs <;> exact nd_lt (by first | omega | (simp only [nk_nd]; omega))
              (by first | omega | (simp only [nr_nd]; omega))
              (by first | omega | (simp only [nu_nd]; omega))
              (by first | omega | (simp only [nv_nd]; omega))
          · rw [eb]
            refine (IH (r - 1) (by omega) (by omega)).mono (mon _ (by omega)) ?_
            have e2 : (r - 1) / 2 = r / 2 := by omega
            rw [e2]
            constructor
            · rintro (h' | ⟨m, h', h5⟩)
              exacts [Or.inr ⟨r / 2, by omega, h, h'.2⟩, Or.inr ⟨m, by omega, h5⟩]
            · rintro (h' | ⟨m, h', h5⟩)
              · omega
              · rcases Nat.lt_or_ge m (r / 2) with h6 | h6
                · exact Or.inr ⟨m, by omega, h5⟩
                · obtain rfl : m = r / 2 := by omega
                  exact Or.inl ⟨by omega, h5.2⟩
          · unfold nc
            rw [nr_nd, nk_nd, nu_nd, nv_nd]
            split_ifs with h3
            · refine .leaf (Nat.succ_pos _) (nd_lt (by omega) (by omega) (by omega) (by omega))
                (nk_nd ..) ?_
              unfold lv
              rw [nr_nd]
              refine ⟨fun h' => absurd rfl h'.1, ?_⟩
              rintro (h' | ⟨m, h', h5⟩)
              · omega
              · obtain rfl : m = r / 2 := by omega
                exact absurd h5.1 h
            · refine (IH (r - 2) (by omega) (by omega)).mono (mon _ (by omega)) ?_
              constructor
              · rintro (h' | ⟨m, h', h5⟩)
                exacts [by omega, Or.inr ⟨m, by omega, h5⟩]
              · rintro (h' | ⟨m, h', h5⟩)
                · omega
                · rcases Nat.lt_or_ge m (r / 2) with h6 | h6
                  · exact Or.inr ⟨m, by omega, h5⟩
                  · obtain rfl : m = r / 2 := by omega
                    exact absurd h5.1 h
    refine (key (2 * M - 1) (by omega)).mono
      (by rw [cst]; exact Nat.mul_le_mul_right _ (by omega)) ?_
    constructor
    · rintro (h | ⟨m, h, h'⟩)
      exacts [by omega, ⟨m, by omega, h'⟩]
    · rintro ⟨m, h, h'⟩
      exact Or.inr ⟨m, by omega, h'⟩

end

/-! ### The search as a bounded recursion -/

private theorem PP.par₂ {E : ℕ → ℕ → (ℕ → ℕ) → Prop}
    (hE : PP fun s => E (s 0) (s 1) fun i => s (i + 2))
    {a b : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (σ : ℕ → ℕ) :
    PP fun s => E (a s) (b s) fun i => s (σ i) :=
  ((hE.rename (fun i => match i with | 0 => 0 | 1 => 1 | i + 2 => σ i + 2)).bind ha.tl).bind hb

section
variable {a : (ℕ → ℕ) → ℕ} (ha : PS a)
include ha

private theorem PS.nk : PS fun s => nk (a s) := (ha.sub (.const 1)).unpair₁.unpair₁

private theorem PS.nr : PS fun s => nr (a s) := (ha.sub (.const 1)).unpair₁.unpair₂

private theorem PS.nu : PS fun s => nu (a s) := (ha.sub (.const 1)).unpair₂.unpair₁

private theorem PS.nv : PS fun s => nv (a s) := (ha.sub (.const 1)).unpair₂.unpair₂

end

private theorem PS.nd {a b c d : (ℕ → ℕ) → ℕ} (ha : PS a) (hb : PS b) (hc : PS c) (hd : PS d) :
    PS fun s => nd (a s) (b s) (c s) (d s) := ((ha.pair hb).pair (hc.pair hd)).succ

private theorem PP.rch {E : ℕ → ℕ → (ℕ → ℕ) → Prop} {M K u v : (ℕ → ℕ) → ℕ} (hM : PS M) (hK : PS K)
    (hKb : PB K) (hu : PS u) (hv : PS v) (hE : PP fun s => E (s 0) (s 1) fun i => s (i + 2)) :
    PP fun s => u s < M s ∧ v s < M s ∧ Rch (fun x y => E x y s) (M s) (K s) (u s) (v s) := by
  classical
  let Bf : (ℕ → ℕ) → ℕ := fun s => (2 * M s + K s + 2) ^ 4 + 1
  let Tf : (ℕ → ℕ) → ℕ := fun s => Bf s ^ (K s + 2)
  let z : (ℕ → ℕ) → ℕ := fun s => nd (K s) (2 * M s - 1) (u s) (v s)
  have hB : PS Bf :=
    (PS.pow ((((PS.const 2).mul hM).add hK).add (.const 2)) (.const 4) (.const 4)).succ
  have hT : PS Tf := PS.pow hB (hK.add (.const 2)) (hKb.add (.const 2))
  have hz : PS z := .nd hK (((PS.const 2).mul hM).sub (.const 1)) hu hv
  let G : (ℕ → ℕ) → ℕ → ℕ := fun s => dfsT (Bf s) (Tf s) (fun z => nk z = 0) (lv fun x y => E x y s)
    (na (M s)) nb nc
  have hlv : ∀ {a : (ℕ → ℕ) → ℕ} (_ : PS a) (σ : ℕ → ℕ),
      PP fun s => lv (fun x y => E x y fun i => s (σ i)) (a s) := fun ha σ =>
    (PP.eq ha.nr .zero).not.and ((PP.eq ha.nu ha.nv).or (hE.par₂ ha.nu ha.nv σ))
  have hG : PS fun s => G (fun i => s (i + 2)) (s 0) := by
    have hB' := hB.rename (· + 2)
    have hT' := hT.rename (· + 2)
    have hM' := hM.rename (· + 2)
    have h0 : PS fun s => s 0 % Bf fun i => s (i + 2) := (PS.get 0).mod hB'
    have h1 : PS fun s => s 0 / Bf fun i => s (i + 2) := (PS.get 0).div hB'
    have h2 := h1.mod hB'
    have h3 := h1.div hB'
    have ena : PS fun s => na (M fun i => s (i + 2)) (s 0 % Bf fun i => s (i + 2)) :=
      .ite (.eq (h0.nr.mod (.const 2)) (.const 1))
        (.nd (h0.nk.sub (.const 1)) (((PS.const 2).mul hM').sub (.const 1)) h0.nu
          (h0.nr.div (.const 2)))
        (.nd (h0.nk.sub (.const 1)) (((PS.const 2).mul hM').sub (.const 1)) (h0.nr.div (.const 2))
          h0.nv)
    have enb : PS fun s => nb ((s 0 / Bf fun i => s (i + 2)) % Bf fun i => s (i + 2)) :=
      .ite (.eq (h2.nr.mod (.const 2)) (.const 1)) (.nd h2.nk (h2.nr.sub (.const 1)) h2.nu h2.nv)
        (.const _)
    have enc : PS fun s => nc ((s 0 / Bf fun i => s (i + 2)) % Bf fun i => s (i + 2)) :=
      .ite (.eq (h2.nr.div (.const 2)) .zero) (.const _)
        (.nd h2.nk (.ite (.eq (h2.nr.mod (.const 2)) (.const 1)) (h2.nr.sub (.const 2))
          (h2.nr.sub (.const 1))) h2.nu h2.nv)
    have hd : PS fun s => dfs (Bf fun i => s (i + 2)) (fun z => nk z = 0)
        (lv fun x y => E x y fun i => s (i + 2)) (na (M fun i => s (i + 2))) nb nc (s 0) :=
      @PS.ite _ (fun _ => Classical.propDecidable _) _ _ (.eq h0.nk .zero)
        (.ite (.eq h1 .zero) (.get 0)
        ((PS.ite (hlv h0 (· + 2)) enb enc).add (hB'.mul h3))) (ena.add (hB'.mul (.get 0)))
    exact .ite (.lt hd hT') hd (.get 0)
  have hN : PS fun s => 2 * (2 * M s + 2) ^ K s :=
    (PS.const 2).mul (PS.pow (((PS.const 2).mul hM).add (.const 2)) hK hKb)
  have hpr : ∀ s j, pr z (fun s => G (fun i => s (i + 2)) (s 0)) s j = (G s)^[j] (z s) := by
    intro s j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ← ih]; rfl
  have hle : ∀ s j, (G s)^[j] (z s) ≤ Tf s + z s := by
    intro s j
    induction j with
    | zero => exact Nat.le_add_left _ _
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change (if _ then _ else _) ≤ _
      split_ifs with h
      · exact h.le.trans (Nat.le_add_right _ _)
      · exact ih
  have hr := PS.prec hz hN hG (hT.add hz).pb fun s j _ => by
    rw [hpr]; exact Nat.size_le_size (hle s j)
  have hfin := hlv hr id
  refine ((PP.lt hu hM).and ((PP.lt hv hM).and hfin)).congr fun s => ?_
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [hpr]
  exact (ev_rch (E := fun x y => E x y s) (K := K s) (by omega) (K s) 0 (by omega) _ h1 _ h2).done
    ((Nat.le_add_right _ 2).trans (cst_le _ _))

end

/-! ### Matching with a stack of pending nodes in one number -/

/-- Push the digit `a + 1` in base `B`. -/
private def cn (B a r : ℕ) : ℕ := a + 1 + B * r

private theorem cn_mod {B a r : ℕ} (h : a + 1 < B) : cn B a r % B = a + 1 := by
  unfold cn; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private theorem cn_div {B a r : ℕ} (h : a + 1 < B) : cn B a r / B = r := by
  unfold cn; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

private theorem cn_pos (B a r : ℕ) : 0 < cn B a r := by unfold cn; omega

/-- The language of node `i`, given the operations `tk` and the operand nodes `f` (last) and `g`
(first). -/
private def V (tk f g : ℕ → ℕ) (i : ℕ) : Set (List Bool) :=
  match tk i with
  | 1 => {[]}
  | 2 => {[false]}
  | 3 => {[true]}
  | 4 => concatLang (if _h : g i < i then V tk f g (g i) else ∅)
      (if _h : f i < i then V tk f g (f i) else ∅)
  | 5 => (if _h : g i < i then V tk f g (g i) else ∅) ∪ (if _h : f i < i then V tk f g (f i) else ∅)
  | 6 => starLang (if _h : f i < i then V tk f g (f i) else ∅)
  | 7 => concatLang (if _h : f i < i then V tk f g (f i) else ∅)
      (if _h : f i < i then V tk f g (f i) else ∅)
  | _ => ∅
termination_by i

/-- Operand nodes come before their operator. -/
private structure Wf (tk f g : ℕ → ℕ) (n : ℕ) : Prop where
  hf : ∀ i < n, tk i = 4 ∨ tk i = 5 ∨ tk i = 6 ∨ tk i = 7 → f i < i
  hg : ∀ i < n, tk i = 4 ∨ tk i = 5 → g i < i

/-- Moves that read nothing. The digit `2 * i + 1` stands for node `i`, the digit `2 * i + 2` for
the rest of node `i` after its first part. -/
private def Es (tk f g : ℕ → ℕ) (B σ σ' : ℕ) : Prop :=
  σ % B ≠ 0 ∧ (((σ % B - 1) % 2 = 0 ∧ ((tk ((σ % B - 1) / 2) = 1 ∧ σ' = σ / B) ∨
    (tk ((σ % B - 1) / 2) = 4 ∧
      σ' = cn B (2 * g ((σ % B - 1) / 2)) (cn B (2 * ((σ % B - 1) / 2) + 1) (σ / B))) ∨
    (tk ((σ % B - 1) / 2) = 5 ∧ (σ' = cn B (2 * g ((σ % B - 1) / 2)) (σ / B) ∨
      σ' = cn B (2 * f ((σ % B - 1) / 2)) (σ / B))) ∨
    (tk ((σ % B - 1) / 2) = 6 ∧ σ' = cn B (2 * ((σ % B - 1) / 2) + 1) (σ / B)) ∨
    (tk ((σ % B - 1) / 2) = 7 ∧
      σ' = cn B (2 * f ((σ % B - 1) / 2)) (cn B (2 * ((σ % B - 1) / 2) + 1) (σ / B))))) ∨
  ((σ % B - 1) % 2 = 1 ∧ ((tk ((σ % B - 1) / 2) = 4 ∧ σ' = cn B (2 * f ((σ % B - 1) / 2)) (σ / B)) ∨
    (tk ((σ % B - 1) / 2) = 6 ∧ (σ' = σ / B ∨
      σ' = cn B (2 * f ((σ % B - 1) / 2)) (cn B (2 * ((σ % B - 1) / 2) + 1) (σ / B)))) ∨
    (tk ((σ % B - 1) / 2) = 7 ∧ σ' = cn B (2 * f ((σ % B - 1) / 2)) (σ / B)))))

/-- Moves that read the bit `b`. -/
private def Ls (tk : ℕ → ℕ) (B : ℕ) (b : Bool) (σ σ' : ℕ) : Prop :=
  σ % B ≠ 0 ∧ (σ % B - 1) % 2 = 0 ∧ tk ((σ % B - 1) / 2) = (if b then 3 else 2) ∧ σ' = σ / B

/-- Runs from `σ₀`. -/
private inductive Rn (tk f g : ℕ → ℕ) (B σ₀ : ℕ) : List Bool → ℕ → Prop
  | start : Rn tk f g B σ₀ [] σ₀
  | eps {w σ σ'} : Rn tk f g B σ₀ w σ → Es tk f g B σ σ' → Rn tk f g B σ₀ w σ'
  | bit {w σ σ' b} : Rn tk f g B σ₀ w σ → Ls tk B b σ σ' → Rn tk f g B σ₀ (w ++ [b]) σ'

/-- Stacks with nodes from `m` up, increasing from the top, all below `n`. -/
private inductive Ok (B n : ℕ) : ℕ → ℕ → Prop
  | nil {m} : Ok B n m 0
  | cons {m i φ r} : m ≤ i → i < n → φ < 2 → Ok B n (i + 1) r → Ok B n m (cn B (2 * i + φ) r)

/-- The language of a stack. -/
private inductive Ws (tk f g : ℕ → ℕ) (B n : ℕ) : ℕ → List Bool → Prop
  | nil : Ws tk f g B n 0 []
  | cons {i r u v} : i < n → u ∈ V tk f g i → Ws tk f g B n r v →
      Ws tk f g B n (cn B (2 * i) r) (u ++ v)
  | snd {i r u v} : i < n → (tk i = 4 ∨ tk i = 7) → u ∈ V tk f g (f i) → Ws tk f g B n r v →
      Ws tk f g B n (cn B (2 * i + 1) r) (u ++ v)
  | star {i r u v} : i < n → tk i = 6 → u ∈ starLang (V tk f g (f i)) → Ws tk f g B n r v →
      Ws tk f g B n (cn B (2 * i + 1) r) (u ++ v)

section
variable {tk f g : ℕ → ℕ} {B n : ℕ}

private theorem Ok.lt (hB : 2 * n < B) {m σ : ℕ} (h : Ok B n m σ) (hm : m ≤ n) :
    σ < B ^ (n - m) := by
  induction h with
  | nil => exact Nat.pow_pos (by omega)
  | @cons m i φ r h1 h2 h3 _ ih =>
    have h4 := ih (by omega)
    have h5 : B ^ (n - i) ≤ B ^ (n - m) := Nat.pow_le_pow_right (by omega) (by omega)
    refine lt_of_lt_of_le ?_ h5
    rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ, Nat.mul_comm (B ^ (n - (i + 1))) B]
    have h6 := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h4)
    rw [Nat.succ_eq_add_one, Nat.mul_add] at h6
    unfold cn
    omega

private theorem Ok.mono {m m' σ : ℕ} (h : Ok B n m σ) (hm : m' ≤ m) : Ok B n m' σ := by
  cases h with
  | nil => exact .nil
  | cons h1 h2 h3 h4 => exact .cons (hm.trans h1) h2 h3 h4

private theorem es_cn (hB : 2 * n < B) {i r σ' : ℕ} (hi : i < n) : Es tk f g B (cn B (2 * i) r) σ' ↔
    ((tk i = 1 ∧ σ' = r) ∨ (tk i = 4 ∧ σ' = cn B (2 * g i) (cn B (2 * i + 1) r)) ∨
    (tk i = 5 ∧ (σ' = cn B (2 * g i) r ∨ σ' = cn B (2 * f i) r)) ∨
    (tk i = 6 ∧ σ' = cn B (2 * i + 1) r) ∨
    (tk i = 7 ∧ σ' = cn B (2 * f i) (cn B (2 * i + 1) r))) := by
  unfold Es
  rw [cn_mod (by omega), cn_div (by omega)]
  have e1 : (2 * i + 1 - 1) / 2 = i := by omega
  have e2 : (2 * i + 1 - 1) % 2 = 0 := by omega
  rw [e1, e2]
  simp

private theorem es_cn' (hB : 2 * n < B) {i r σ' : ℕ} (hi : i < n) :
    Es tk f g B (cn B (2 * i + 1) r) σ' ↔
    ((tk i = 4 ∧ σ' = cn B (2 * f i) r) ∨
    (tk i = 6 ∧ (σ' = r ∨ σ' = cn B (2 * f i) (cn B (2 * i + 1) r))) ∨
    (tk i = 7 ∧ σ' = cn B (2 * f i) r)) := by
  unfold Es
  rw [cn_mod (by omega), cn_div (by omega)]
  have e1 : (2 * i + 1 + 1 - 1) / 2 = i := by omega
  have e2 : (2 * i + 1 + 1 - 1) % 2 = 1 := by omega
  rw [e1, e2]
  simp

private theorem ls_cn (hB : 2 * n < B) {i r σ' : ℕ} {b : Bool} (hi : i < n) :
    Ls tk B b (cn B (2 * i) r) σ' ↔ tk i = (if b then 3 else 2) ∧ σ' = r := by
  unfold Ls
  rw [cn_mod (by omega), cn_div (by omega)]
  have e1 : (2 * i + 1 - 1) / 2 = i := by omega
  have e2 : (2 * i + 1 - 1) % 2 = 0 := by omega
  rw [e1, e2]
  simp

private theorem ls_cn' (hB : 2 * n < B) {i r σ' : ℕ} {b : Bool} (hi : i < n) :
    ¬ Ls tk B b (cn B (2 * i + 1) r) σ' := by
  unfold Ls
  rw [cn_mod (by omega)]
  rintro ⟨_, h, _⟩
  omega

private theorem Ok.es (hB : 2 * n < B) (hw : Wf tk f g n) {σ σ' : ℕ} (h : Ok B n 0 σ)
    (he : Es tk f g B σ σ') : Ok B n 0 σ' := by
  cases h with
  | nil => exact absurd (Nat.zero_mod B) he.1
  | @cons _ i φ r _ hi hφ hr =>
    have hr0 : Ok B n 0 r := hr.mono (Nat.zero_le _)
    have hs : Ok B n i (cn B (2 * i + 1) r) := .cons le_rfl hi one_lt_two hr
    have two : ∀ {j τ}, j < i → Ok B n (j + 1) τ → Ok B n 0 (cn B (2 * j) τ) := fun hj h =>
      Ok.cons (φ := 0) (Nat.zero_le _) (hj.trans hi) two_pos h
    obtain rfl | rfl : φ = 0 ∨ φ = 1 := by omega
    · rcases (es_cn hB hi).mp he with ⟨_, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact hr0
      · exact two (hw.hg i hi (by omega)) (hs.mono (hw.hg i hi (by omega)))
      · exact two (hw.hg i hi (by omega)) (hr.mono (by have := hw.hg i hi (by omega); omega))
      · exact two (hw.hf i hi (by omega)) (hr.mono (by have := hw.hf i hi (by omega); omega))
      · exact hs.mono (Nat.zero_le _)
      · exact two (hw.hf i hi (by omega)) (hs.mono (hw.hf i hi (by omega)))
    · rcases (es_cn' hB hi).mp he with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩
      · exact two (hw.hf i hi (by omega)) (hr.mono (by have := hw.hf i hi (by omega); omega))
      · exact hr0
      · exact two (hw.hf i hi (by omega)) (hs.mono (hw.hf i hi (by omega)))
      · exact two (hw.hf i hi (by omega)) (hr.mono (by have := hw.hf i hi (by omega); omega))

private theorem Ok.ls (hB : 2 * n < B) {σ σ' : ℕ} {b : Bool} (h : Ok B n 0 σ)
    (he : Ls tk B b σ σ') :
    Ok B n 0 σ' := by
  cases h with
  | nil => exact absurd (Nat.zero_mod B) he.1
  | @cons _ i φ r _ hi hφ hr =>
    obtain rfl | rfl : φ = 0 ∨ φ = 1 := by omega
    · obtain ⟨_, rfl⟩ := (ls_cn hB hi).mp he
      exact hr.mono (Nat.zero_le _)
    · exact absurd he (ls_cn' hB hi)

private theorem Rn.ok (hB : 2 * n < B) (hw : Wf tk f g n) {σ₀ σ : ℕ} {w : List Bool}
    (h0 : Ok B n 0 σ₀)
    (h : Rn tk f g B σ₀ w σ) : Ok B n 0 σ := by
  induction h with
  | start => exact h0
  | eps _ h ih => exact ih.es hB hw h
  | bit _ h ih => exact ih.ls hB h

private theorem ws_inv (hB : 2 * n < B) {i r : ℕ} {w : List Bool} (hi : i < n)
    (h : Ws tk f g B n (cn B (2 * i) r) w) :
    ∃ u v, w = u ++ v ∧ u ∈ V tk f g i ∧ Ws tk f g B n r v := by
  generalize hσ : cn B (2 * i) r = σ at h
  cases h with
  | nil => exact absurd hσ (cn_pos ..).ne'
  | @cons i' r' u v hi' hu hv =>
    have h1 := congrArg (· % B) hσ
    have h2 := congrArg (· / B) hσ
    rw [cn_mod (by omega), cn_mod (by omega)] at h1
    rw [cn_div (by omega), cn_div (by omega)] at h2
    obtain rfl : i = i' := by omega
    subst h2
    exact ⟨u, v, rfl, hu, hv⟩
  | snd hi' | star hi' =>
    have h1 := congrArg (· % B) hσ
    rw [cn_mod (by omega), cn_mod (by omega)] at h1
    omega

private theorem v1 {i : ℕ} (h : tk i = 1) : V tk f g i = {[]} := by rw [V]; simp only [h]

private theorem v2 {i : ℕ} (h : tk i = 2) : V tk f g i = {[false]} := by rw [V]; simp only [h]

private theorem v3 {i : ℕ} (h : tk i = 3) : V tk f g i = {[true]} := by rw [V]; simp only [h]

private theorem v4 {i : ℕ} (h : tk i = 4) (hf : f i < i) (hg : g i < i) :
    V tk f g i = concatLang (V tk f g (g i)) (V tk f g (f i)) := by
  rw [V]; simp only [h, hf, hg, dite_true]

private theorem v5 {i : ℕ} (h : tk i = 5) (hf : f i < i) (hg : g i < i) :
    V tk f g i = V tk f g (g i) ∪ V tk f g (f i) := by
  rw [V]; simp only [h, hf, hg, dite_true]

private theorem v6 {i : ℕ} (h : tk i = 6) (hf : f i < i) :
    V tk f g i = starLang (V tk f g (f i)) := by
  rw [V]; simp only [h, hf, dite_true]

private theorem v7 {i : ℕ} (h : tk i = 7) (hf : f i < i) :
    V tk f g i = concatLang (V tk f g (f i)) (V tk f g (f i)) := by
  rw [V]; simp only [h, hf, dite_true]

private theorem v0 {i : ℕ} (h : tk i = 0 ∨ 7 < tk i) : V tk f g i = ∅ := by
  rw [V]
  split <;> first | rfl | omega

private theorem Es.sound (hB : 2 * n < B) (hw : Wf tk f g n) {σ σ' : ℕ} {v : List Bool}
    (h : Ok B n 0 σ)
    (he : Es tk f g B σ σ') (hv : Ws tk f g B n σ' v) : Ws tk f g B n σ v := by
  cases h with
  | nil => exact absurd (Nat.zero_mod B) he.1
  | @cons _ i φ r _ hi hφ hr =>
    obtain rfl | rfl : φ = 0 ∨ φ = 1 := by omega
    · have snd : ∀ {v}, tk i = 4 ∨ tk i = 7 → Ws tk f g B n (cn B (2 * i + 1) r) v →
          ∃ a b, v = a ++ b ∧ a ∈ V tk f g (f i) ∧ Ws tk f g B n r b := by
        intro v ht h
        generalize hσ : cn B (2 * i + 1) r = σ at h
        cases h with
        | nil => exact absurd hσ (cn_pos ..).ne'
        | cons hi' =>
          have h1 := congrArg (· % B) hσ
          rw [cn_mod (by omega), cn_mod (by omega)] at h1
          omega
        | @snd i' r' u v hi' _ hu hv | @star i' r' u v hi' _ hu hv =>
          have h1 := congrArg (· % B) hσ
          have h2 := congrArg (· / B) hσ
          rw [cn_mod (by omega), cn_mod (by omega)] at h1
          rw [cn_div (by omega), cn_div (by omega)] at h2
          obtain rfl : i = i' := by omega
          subst h2
          first | exact ⟨u, v, rfl, hu, hv⟩ | omega
      rcases (es_cn hB hi).mp he with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact Ws.cons (u := []) hi (by rw [v1 h]; rfl) hv
      · have hf := hw.hf i hi (by omega)
        have hg := hw.hg i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        obtain ⟨c, d, rfl, hc, hd⟩ := snd (Or.inl h) hb
        rw [← List.append_assoc]
        exact .cons hi (by rw [v4 h hf hg]; exact ⟨a, c, rfl, ha, hc⟩) hd
      · have hf := hw.hf i hi (by omega)
        have hg := hw.hg i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        exact .cons hi (by rw [v5 h hf hg]; exact Or.inl ha) hb
      · have hf := hw.hf i hi (by omega)
        have hg := hw.hg i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        exact .cons hi (by rw [v5 h hf hg]; exact Or.inr ha) hb
      · have hf := hw.hf i hi (by omega)
        generalize hσ : cn B (2 * i + 1) r = σ at hv
        cases hv with
        | nil => exact absurd hσ (cn_pos ..).ne'
        | cons hi' =>
          have h1 := congrArg (· % B) hσ
          rw [cn_mod (by omega), cn_mod (by omega)] at h1
          omega
        | @snd i' r' u v hi' _ hu hv | @star i' r' u v hi' _ hu hv =>
          have h1 := congrArg (· % B) hσ
          have h2 := congrArg (· / B) hσ
          rw [cn_mod (by omega), cn_mod (by omega)] at h1
          rw [cn_div (by omega), cn_div (by omega)] at h2
          obtain rfl : i = i' := by omega
          subst h2
          first | exact .cons hi (by rw [v6 h hf]; exact hu) hv | omega
      · have hf := hw.hf i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        obtain ⟨c, d, rfl, hc, hd⟩ := snd (Or.inr h) hb
        rw [← List.append_assoc]
        exact .cons hi (by rw [v7 h hf]; exact ⟨a, c, rfl, ha, hc⟩) hd
    · rcases (es_cn' hB hi).mp he with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩
      · have hf := hw.hf i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        exact .snd hi (Or.inl h) ha hb
      · exact Ws.star (u := []) hi h ⟨[], rfl, by simp⟩ hv
      · have hf := hw.hf i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        generalize hσ : cn B (2 * i + 1) r = σ at hb
        cases hb with
        | nil => exact absurd hσ (cn_pos ..).ne'
        | cons hi' =>
          have h1 := congrArg (· % B) hσ
          rw [cn_mod (by omega), cn_mod (by omega)] at h1
          omega
        | @snd i' r' u v hi' _ hu hv | @star i' r' u v hi' _ hu hv =>
          have h1 := congrArg (· % B) hσ
          have h2 := congrArg (· / B) hσ
          rw [cn_mod (by omega), cn_mod (by omega)] at h1
          rw [cn_div (by omega), cn_div (by omega)] at h2
          obtain rfl : i = i' := by omega
          subst h2
          first
          | omega
          | have hv' := hv
            obtain ⟨l, rfl, hl⟩ := hu
            rw [← List.append_assoc]
            exact .star hi h ⟨a :: l, rfl, by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu
              exacts [ha, hl u hu]⟩ hv'
      · have hf := hw.hf i hi (by omega)
        obtain ⟨a, b, rfl, ha, hb⟩ := ws_inv hB (by omega) hv
        exact .snd hi (Or.inr h) ha hb

private theorem Ls.sound (hB : 2 * n < B) {σ σ' : ℕ} {b : Bool} {v : List Bool} (h : Ok B n 0 σ)
    (he : Ls tk B b σ σ') (hv : Ws tk f g B n σ' v) : Ws tk f g B n σ (b :: v) := by
  cases h with
  | nil => exact absurd (Nat.zero_mod B) he.1
  | @cons _ i φ r _ hi hφ hr =>
    obtain rfl | rfl : φ = 0 ∨ φ = 1 := by omega
    · obtain ⟨h, rfl⟩ := (ls_cn hB hi).mp he
      refine Ws.cons (u := [b]) hi ?_ hv
      cases b
      · rw [v2 h]; rfl
      · rw [v3 h]; rfl
    · exact absurd he (ls_cn' hB hi)

private theorem Rn.sound (hB : 2 * n < B) (hw : Wf tk f g n) {σ₀ σ : ℕ} {w : List Bool}
    (h0 : Ok B n 0 σ₀)
    (h : Rn tk f g B σ₀ w σ) : ∀ v, Ws tk f g B n σ v → Ws tk f g B n σ₀ (w ++ v) := by
  induction h with
  | start => exact fun v h => h
  | eps h' h ih => exact fun v hv => ih v (h.sound hB hw (h'.ok hB hw h0) hv)
  | @bit w _ _ b h' h ih =>
    intro v hv
    rw [List.append_assoc]
    exact ih _ (h.sound hB (h'.ok hB hw h0) hv)

private theorem Rn.complete (hB : 2 * n < B) (hw : Wf tk f g n) {σ₀ : ℕ} (i : ℕ) : i < n →
    ∀ w ∈ V tk f g i, ∀ (u : List Bool) (r : ℕ), Rn tk f g B σ₀ u (cn B (2 * i) r) →
      Rn tk f g B σ₀ (u ++ w) r := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi w hwV u r hu
    have E := fun {σ'} => (es_cn (tk := tk) (f := f) (g := g) (r := r) (σ' := σ') hB hi).mpr
    have E' := fun {σ'} => (es_cn' (tk := tk) (f := f) (g := g) (r := r) (σ' := σ') hB hi).mpr
    rcases (by omega : (tk i = 0 ∨ 7 < tk i) ∨ tk i = 1 ∨ tk i = 2 ∨ tk i = 3 ∨ tk i = 4 ∨
      tk i = 5 ∨
      tk i = 6 ∨ tk i = 7) with h | h | h | h | h | h | h | h
    · rw [v0 h] at hwV; exact hwV.elim
    · rw [v1 h] at hwV
      obtain rfl := hwV
      rw [List.append_nil]
      exact hu.eps (E (Or.inl ⟨h, rfl⟩))
    · rw [v2 h] at hwV
      obtain rfl := hwV
      exact hu.bit ((ls_cn hB hi).mpr ⟨h, rfl⟩)
    · rw [v3 h] at hwV
      obtain rfl := hwV
      exact hu.bit ((ls_cn hB hi).mpr ⟨h, rfl⟩)
    · have hf := hw.hf i hi (by omega)
      have hg := hw.hg i hi (by omega)
      rw [v4 h hf hg] at hwV
      obtain ⟨a, b, rfl, ha, hb⟩ := hwV
      rw [← List.append_assoc]
      refine ih _ hf (by omega) b hb _ _ (.eps ?_ (E' (Or.inl ⟨h, rfl⟩)))
      exact ih _ hg (by omega) a ha _ _ (hu.eps (E (Or.inr (Or.inl ⟨h, rfl⟩))))
    · have hf := hw.hf i hi (by omega)
      have hg := hw.hg i hi (by omega)
      rw [v5 h hf hg] at hwV
      rcases hwV with hwV | hwV
      · exact ih _ hg (by omega) w hwV _ _
          (hu.eps (E (Or.inr (Or.inr (Or.inl ⟨h, Or.inl rfl⟩)))))
      · exact ih _ hf (by omega) w hwV _ _
          (hu.eps (E (Or.inr (Or.inr (Or.inl ⟨h, Or.inr rfl⟩)))))
    · have hf := hw.hf i hi (by omega)
      rw [v6 h hf] at hwV
      obtain ⟨l, rfl, hl⟩ := hwV
      have h1 := hu.eps (E (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))
      clear hu
      induction l generalizing u with
      | nil =>
        rw [List.flatten_nil, List.append_nil]
        exact h1.eps (E' (Or.inr (Or.inl ⟨h, Or.inl rfl⟩)))
      | cons a l ihl =>
        rw [List.flatten_cons, ← List.append_assoc]
        refine ihl _ (fun u hu => hl u (by simp [hu])) ?_
        exact ih _ hf (by omega) a (hl a (by simp)) _ _
          (h1.eps (E' (Or.inr (Or.inl ⟨h, Or.inr rfl⟩))))
    · have hf := hw.hf i hi (by omega)
      rw [v7 h hf] at hwV
      obtain ⟨a, b, rfl, ha, hb⟩ := hwV
      rw [← List.append_assoc]
      refine ih _ hf (by omega) b hb _ _ (.eps ?_ (E' (Or.inr (Or.inr ⟨h, rfl⟩))))
      exact ih _ hf (by omega) a ha _ _
        (hu.eps (E (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩))))))

/-- A word belongs to the language of a node exactly when some run reads it and empties the
stack. -/
private theorem mem_V_iff (hB : 2 * n < B) (hw : Wf tk f g n) {i : ℕ} (hi : i < n) (w : List Bool) :
    w ∈ V tk f g i ↔ Rn tk f g B (cn B (2 * i) 0) w 0 := by
  constructor
  · intro h
    have := Rn.complete hB hw i hi w h [] 0 .start
    rwa [List.nil_append] at this
  · intro h
    have h0 : Ok B n 0 (cn B (2 * i) 0) := Ok.cons (φ := 0) (Nat.zero_le _) hi two_pos .nil
    have h1 := h.sound hB hw h0 [] .nil
    obtain ⟨u, v, e, hu, hv⟩ := ws_inv hB hi h1
    generalize h2 : (0 : ℕ) = z at hv
    cases hv with
    | nil => rw [List.append_nil, List.append_nil] at e; rwa [e]
    | cons | snd | star => exact absurd h2 (cn_pos ..).ne

private theorem Rn.lt (hB : 2 * n < B) (hw : Wf tk f g n) {i : ℕ} (hi : i < n) {w : List Bool}
    {σ : ℕ}
    (h : Rn tk f g B (cn B (2 * i) 0) w σ) : σ < B ^ n :=
  (h.ok hB hw (Ok.cons (φ := 0) (Nat.zero_le _) hi two_pos .nil)).lt hB (Nat.zero_le _)

end

/-! ### Sets of stacks as numbers -/

section
variable {tk f g : ℕ → ℕ} {B n i D : ℕ}

/-- Closed sets of stacks below `D`. -/
private def Cld (tk f g : ℕ → ℕ) (B D Y : ℕ) : Prop :=
  ∀ σ < D, Y.testBit σ = true → ∀ σ' < D, Es tk f g B σ σ' → Y.testBit σ' = true

/-- The least closed set containing the stacks `A`. -/
private def Lcl (tk f g : ℕ → ℕ) (B D : ℕ) (A : ℕ → Prop) (X : ℕ) : Prop :=
  ∀ τ < D, (X.testBit τ = true ↔ ∀ Y < 2 ^ D, Cld tk f g B D Y →
    (∀ σ < D, A σ → Y.testBit σ = true) →
    Y.testBit τ = true)

/-- `X` is the set of stacks reached by `w`. -/
private def Rep (tk f g : ℕ → ℕ) (B D σ₀ : ℕ) (w : List Bool) (X : ℕ) : Prop :=
  X < 2 ^ D ∧ ∀ τ < D, (X.testBit τ = true ↔ Rn tk f g B σ₀ w τ)

private theorem exists_num (D : ℕ) (P : ℕ → Prop) :
    ∃ X < 2 ^ D, ∀ τ < D, (X.testBit τ = true ↔ P τ) := by
  classical
  refine ⟨Nat.ofBits fun j : Fin D => decide (P j), Nat.ofBits_lt_two_pow _, fun τ h => ?_⟩
  rw [Nat.testBit_ofBits_lt _ _ h, decide_eq_true_iff]

private theorem lcl_rep {σ₀ : ℕ} {w : List Bool} {A : ℕ → Prop}
    (hb : ∀ w τ, Rn tk f g B σ₀ w τ → τ < D)
    (h1 : ∀ τ, A τ → Rn tk f g B σ₀ w τ)
    (h3 : ∀ P : ℕ → Prop, (∀ τ, A τ → P τ) → (∀ σ σ', Rn tk f g B σ₀ w σ → P σ →
      Es tk f g B σ σ' → P σ') → ∀ τ, Rn tk f g B σ₀ w τ → P τ) {X : ℕ} (hX : X < 2 ^ D) :
    Lcl tk f g B D A X ↔ Rep tk f g B D σ₀ w X := by
  have key : ∀ τ < D, (∀ Y < 2 ^ D, Cld tk f g B D Y → (∀ σ < D, A σ → Y.testBit σ = true) →
      Y.testBit τ = true) ↔ Rn tk f g B σ₀ w τ := by
    intro τ hτ
    constructor
    · intro h
      obtain ⟨Y, hY, hY'⟩ := exists_num D fun τ => Rn tk f g B σ₀ w τ
      exact (hY' τ hτ).mp (h Y hY
        (fun σ hσ h2 σ' hσ' he => (hY' σ' hσ').mpr (((hY' σ hσ).mp h2).eps he))
        fun σ hσ ha => (hY' σ hσ).mpr (h1 σ ha))
    · intro h Y _ hY hA
      exact h3 (fun τ => Y.testBit τ = true) (fun τ ha => hA τ (hb _ _ (h1 τ ha)) ha)
        (fun σ σ' hr hp he => hY σ (hb _ _ hr) hp σ' (hb _ _ (hr.eps he)) he) τ h
  constructor
  · exact fun h => ⟨hX, fun τ hτ => (h τ hτ).trans (key τ hτ)⟩
  · exact fun h τ hτ => (h.2 τ hτ).trans (key τ hτ).symm

private theorem lcl_start {σ₀ : ℕ} (hb : ∀ w τ, Rn tk f g B σ₀ w τ → τ < D) {X : ℕ}
    (hX : X < 2 ^ D) :
    Lcl tk f g B D (fun τ => τ = σ₀) X ↔ Rep tk f g B D σ₀ [] X := by
  refine lcl_rep hb (fun τ h => h ▸ .start) (fun P h1 h2 τ h => ?_) hX
  generalize hw : ([] : List Bool) = w at h
  induction h with
  | start => exact h1 _ rfl
  | eps h h' ih => subst hw; exact h2 _ _ h (ih rfl) h'
  | bit => simp at hw

private theorem lcl_next {σ₀ : ℕ} (hb : ∀ w τ, Rn tk f g B σ₀ w τ → τ < D) {w : List Bool}
    {b : Bool}
    {X X' : ℕ} (hr : Rep tk f g B D σ₀ w X) (hX : X' < 2 ^ D) :
    Lcl tk f g B D (fun τ => ∃ σ < D, X.testBit σ = true ∧ Ls tk B b σ τ) X' ↔
      Rep tk f g B D σ₀ (w ++ [b]) X' := by
  refine lcl_rep hb ?_ (fun P h1 h2 τ h => ?_) hX
  · rintro τ ⟨σ, hσ, h, h'⟩
    exact ((hr.2 σ hσ).mp h).bit h'
  · generalize hw : w ++ [b] = w' at h
    induction h with
    | start => simp at hw
    | eps h h' ih => subst hw; exact h2 _ _ h (ih rfl) h'
    | bit h h' =>
      obtain ⟨rfl, e⟩ := List.append_inj' hw rfl
      obtain rfl : b = _ := by simpa using e
      exact h1 _ ⟨_, hb _ _ h, (hr.2 _ (hb _ _ h)).mpr h, h'⟩

/-- Reading one bit. -/
private def Nx (tk f g : ℕ → ℕ) (B D X X' : ℕ) : Prop := X' < 2 ^ D ∧ ∃ b : Bool,
  Lcl tk f g B D (fun τ => ∃ σ < D, X.testBit σ = true ∧ Ls tk B b σ τ) X'

open Relation in
/-- Some word is missing exactly when a set without the empty stack is reachable. -/
private theorem exists_not_mem_iff (hB : 2 * n < B) (hw : Wf tk f g n) (hi : i < n)
    (hD : B ^ n ≤ D) :
    (∃ w, w ∉ V tk f g i) ↔ ∃ X₀ < 2 ^ D, Lcl tk f g B D (fun τ => τ = cn B (2 * i) 0) X₀ ∧
      ∃ X < 2 ^ D, ReflTransGen (Nx tk f g B D) X₀ X ∧ ¬ X.testBit 0 = true := by
  have hb : ∀ w τ, Rn tk f g B (cn B (2 * i) 0) w τ → τ < D := fun w τ h =>
    (h.lt hB hw hi).trans_le hD
  have h0D : 0 < D := (Nat.pow_pos (by omega)).trans_le hD
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨X₀, h1, h2⟩ := exists_num D fun τ => Rn tk f g B (cn B (2 * i) 0) [] τ
    refine ⟨X₀, h1, (lcl_start hb h1).mpr ⟨h1, h2⟩, ?_⟩
    have key : ∀ w, ∃ X, Rep tk f g B D (cn B (2 * i) 0) w X ∧
        ReflTransGen (Nx tk f g B D) X₀ X := by
      intro w
      induction w using List.reverseRecOn with
      | nil => exact ⟨X₀, ⟨h1, h2⟩, .refl⟩
      | append_singleton w b ih =>
        obtain ⟨X, h3, h4⟩ := ih
        obtain ⟨X', h5, h6⟩ := exists_num D fun τ => Rn tk f g B (cn B (2 * i) 0) (w ++ [b]) τ
        exact ⟨X', ⟨h5, h6⟩, h4.tail ⟨h5, b, (lcl_next hb h3 h5).mpr ⟨h5, h6⟩⟩⟩
    obtain ⟨X, h3, h4⟩ := key w
    refine ⟨X, h3.1, h4, fun h5 => h ?_⟩
    exact (mem_V_iff hB hw hi w).mpr ((h3.2 0 h0D).mp h5)
  · rintro ⟨X₀, h1, h2, X, h3, h4, h5⟩
    have key : ∃ w, Rep tk f g B D (cn B (2 * i) 0) w X := by
      clear h3 h5
      induction h4 with
      | refl => exact ⟨[], (lcl_start hb h1).mp h2⟩
      | tail _ h ih =>
        obtain ⟨w, hr⟩ := ih
        obtain ⟨h6, b, h7⟩ := h
        exact ⟨w ++ [b], (lcl_next hb hr h6).mp h7⟩
    obtain ⟨w, hr⟩ := key
    exact ⟨w, fun h => h5 ((hr.2 0 h0D).mpr ((mem_V_iff hB hw hi w).mp h))⟩

end

section

/-! ### Scanning the encoded token list -/

open MetaMathlibExt.BitstringEncoding Computability

/-- Tokens of the input `y`, when the bits `p` of the current token have been read. -/
private def Tk : List Bool → List Bool → Option (List ℕ)
  | p, [] => if p = [] then some [] else none
  | p, false :: y => (Tk [] y).map (decodeNat p :: ·)
  | _, [true] => none
  | p, true :: b :: y => Tk (p ++ [b]) y

private theorem tk_und : ∀ (y p : List Bool), y ≠ [] → Tk p y =
    (undelimit y).bind fun q => (Tk [] q.2).map (decodeNat (p ++ q.1) :: ·)
  | [], _, h => absurd rfl h
  | false :: y, p, _ => by simp [Tk, undelimit]
  | [true], p, _ => by simp [Tk, undelimit]
  | [true, b], p, _ => by simp [Tk, undelimit]
  | true :: b :: c :: y, p, _ => by
    rw [Tk, tk_und (c :: y) (p ++ [b]) (by simp), undelimit]
    cases undelimit (c :: y) <;> simp

private theorem und_len : ∀ (y : List Bool) q, undelimit y = some q → q.2.length < y.length
  | [], _, h => by simp [undelimit] at h
  | false :: y, q, h => by
    simp only [undelimit, Option.some.injEq] at h
    subst h; simp
  | [true], _, h => by simp [undelimit] at h
  | true :: b :: y, q, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨q', h1, rfl⟩ := h
    have := und_len y q' h1
    simp only [List.length_cons]
    omega

private theorem tk_blocks (m : ℕ) : ∀ y : List Bool, y.length ≤ m →
    Tk [] y = (undelimitBlocksAux m y).bind (·.mapM (bitDecode (α := ℕ))) := by
  induction m with
  | zero =>
    intro y hy
    obtain rfl : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Tk, undelimitBlocksAux]
  | succ m ih =>
    intro y hy
    cases y with
    | nil => simp [Tk, undelimitBlocksAux]
    | cons a y =>
      rw [tk_und _ _ (by simp), undelimitBlocksAux]
      swap
      · simp
      cases hu : undelimit (a :: y) with
      | none => rfl
      | some q =>
        have h1 := und_len _ _ hu
        simp only [Option.bind_some, List.nil_append]
        rw [ih q.2 (by omega)]
        cases undelimitBlocksAux m q.2 with
        | none => rfl
        | some l =>
          have e : bitDecode (α := ℕ) q.1 = some (decodeNat q.1) := rfl
          simp only [Option.bind_some, Option.map_some, List.mapM_cons, e]
          cases l.mapM (bitDecode (α := ℕ)) <;> rfl

private theorem tk_decode (x : List Bool) : Tk [] x = bitDecode (α := List ℕ) x :=
  tk_blocks x.length x le_rfl

/-- The number of a bit string, with a leading one. -/
private def cdl : List Bool → ℕ
  | [] => 1
  | b :: l => b.toNat + 2 * cdl l

/-- The same number, cut off at `16`. -/
private def cdc (p : List Bool) : ℕ := if p.length < 4 then cdl p else 16

/-- Token of a clipped code. -/
private def vt : ℕ → ℕ
  | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | 6 => 2 | 7 => 3
  | 12 => 4 | 13 => 5 | 14 => 6 | 15 => 7
  | _ => 8

/-- Transition of the scanner: `2 * P` before a control bit, `2 * P + 1` before a data bit. -/
private def dq (Q : ℕ) (b : Bool) : ℕ :=
  if Q < 34 then
    if Q % 2 = 0 then (if b then Q + 1 else 2)
    else if Q < 16 then 2 * (Q / 2 + (if b then 2 else 1) * 2 ^ (Q / 2).log2) else 32
  else 0

private theorem pos_big : ∀ l : List Bool, 2 ^ l.length ≤ 2 * ((decodePosNum l : PosNum) : ℕ)
  | [] => by simp [decodePosNum]
  | false :: l => by
    have := pos_big l
    simp only [decodePosNum, List.length_cons, pow_succ, PosNum.cast_bit0]
    omega
  | true :: l => by
    have := pos_big l
    simp only [decodePosNum, List.length_cons, pow_succ]
    split_ifs with h
    · subst h; simp
    · simp only [PosNum.cast_bit1]; omega

private theorem nat_big {p : List Bool} (h : 4 ≤ p.length) : 8 ≤ decodeNat p := by
  have h1 := pos_big p
  have h2 : 2 ^ 4 ≤ 2 ^ p.length := Nat.pow_le_pow_right two_pos h
  have h3 : p ≠ [] := by rintro rfl; simp at h
  have h4 : decodeNat p = ((decodePosNum p : PosNum) : ℕ) := by
    simp [decodeNat, decodeNum, h3]
  omega

private theorem small {P : List Bool → Prop} (h0 : P []) (h1 : ∀ a, P [a]) (h2 : ∀ a b, P [a, b])
    (h3 : ∀ a b c, P [a, b, c]) (h4 : ∀ p : List Bool, 4 ≤ p.length → P p) (p : List Bool) :
    P p := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, p⟩⟩⟩⟩
  exacts [h0, h1 a, h2 a b, h3 a b c, h4 _ (by simp)]

private theorem vt_cdc (p : List Bool) : vt (cdc p) = min (decodeNat p) 8 := by
  induction p using small with
  | h0 => rfl
  | h1 a => cases a <;> rfl
  | h2 a b => cases a <;> cases b <;> rfl
  | h3 a b c => cases a <;> cases b <;> cases c <;> rfl
  | h4 p h =>
    rw [min_eq_right (nat_big h), cdc, ite_eq_right (by omega)]
    rfl

private theorem cdc_le (p : List Bool) : cdc p ≤ 16 := by
  induction p using small with
  | h0 => decide
  | h1 a => revert a; decide
  | h2 a b => revert a b; decide
  | h3 a b c => revert a b c; decide
  | h4 p h => rw [cdc, ite_eq_right (by omega)]

private theorem cdc_one (p : List Bool) : cdc p = 1 ↔ p = [] := by
  induction p using small with
  | h0 => decide
  | h1 a => revert a; decide
  | h2 a b => revert a b; decide
  | h3 a b c => revert a b c; decide
  | h4 p h =>
    rw [cdc, ite_eq_right (by omega)]
    refine ⟨by omega, ?_⟩
    rintro rfl
    simp at h

private theorem dq_data (p : List Bool) (b : Bool) : dq (2 * cdc p + 1) b = 2 * cdc (p ++ [b]) := by
  induction p using small with
  | h0 => revert b; decide
  | h1 a => revert a b; decide
  | h2 a c => revert a c b; decide
  | h3 a c d => revert a c d b; decide
  | h4 p h =>
    rw [cdc, ite_eq_right (by omega), cdc, ite_eq_right (by rw [List.length_append]; omega)]
    cases b <;> rfl

private theorem dq_go (p : List Bool) : dq (2 * cdc p) true = 2 * cdc p + 1 := by
  have := cdc_le p
  unfold dq
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left rfl]

private theorem dq_end (p : List Bool) : dq (2 * cdc p) false = 2 := by
  have := cdc_le p
  unfold dq
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  rfl

private theorem dq_lt (Q : ℕ) (b : Bool) : dq Q b < 34 := by
  by_cases h : Q < 34
  · interval_cases Q <;> cases b <;> decide
  · unfold dq; rw [ite_eq_right h]; omega

/-- State of the scanner before bit `j`. -/
private def qq (bt : ℕ → Bool) : ℕ → ℕ
  | 0 => 2
  | j + 1 => dq (qq bt j) (bt j)

/-- The token that ends at bit `j`, or `9`; the value `8` stands for an unknown token. -/
private def em (bt : ℕ → Bool) (j : ℕ) : ℕ :=
  if qq bt j % 2 = 0 ∧ bt j = false then vt (qq bt j / 2) else 9

/-- Effect of the token `t` at position `j` on the stack of node positions. -/
private def sst (B t j σ : ℕ) : ℕ :=
  if t ≤ 3 then cn B j σ else if t ≤ 5 then cn B j (σ / B / B) else
    if t ≤ 7 then cn B j (σ / B) else σ

/-- Stack of node positions before bit `j`. -/
private def SS (bt : ℕ → Bool) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sst B (em bt j) j (SS bt B j)

/-- Last operand of the node at `j`. -/
private def fo (bt : ℕ → Bool) (B j : ℕ) : ℕ := SS bt B j % B - 1

/-- First operand of the node at `j`. -/
private def go (bt : ℕ → Bool) (B j : ℕ) : ℕ := SS bt B j / B % B - 1

/-- The token at `t` is known and finds its operands. -/
private def Kt (bt : ℕ → Bool) (B t : ℕ) : Prop := em bt t ≠ 8 ∧
  (em bt t = 4 ∨ em bt t = 5 → SS bt B t / B ≠ 0) ∧ (em bt t = 6 ∨ em bt t = 7 → SS bt B t ≠ 0)

/-- The input from bit `j` on is well formed. -/
private def Vd (bt : ℕ → Bool) (B n j : ℕ) : Prop := (∀ t < n, j ≤ t → Kt bt B t) ∧ qq bt n = 2 ∧
  SS bt B n ≠ 0 ∧ SS bt B n / B = 0

/-- A stack of positions below `j` and its languages. -/
private inductive Stk (B : ℕ) (U : ℕ → Set (List Bool)) (j : ℕ) : ℕ → List (Set (List Bool)) → Prop
  | nil : Stk B U j 0 []
  | cons {i r ls} : i < j → Stk B U j r ls → Stk B U j (cn B i r) (U i :: ls)

private theorem Stk.mono {B j j' σ : ℕ} {U : ℕ → Set (List Bool)} {ls : List (Set (List Bool))}
    (h : Stk B U j σ ls) (hj : j ≤ j') : Stk B U j' σ ls := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.trans_le hj) ih

private theorem Stk.pop {B j σ : ℕ} {U : ℕ → Set (List Bool)} {ls : List (Set (List Bool))}
    (hB : j < B)
    (h : Stk B U j σ ls) : Stk B U j (σ / B) ls.tail := by
  cases h with
  | nil => rw [Nat.zero_div]; exact .nil
  | cons h1 h2 => rw [cn_div (by omega)]; exact h2

private theorem Stk.top {B j σ : ℕ} {U : ℕ → Set (List Bool)} {ls : List (Set (List Bool))}
    (hB : j < B)
    (h : Stk B U j σ ls) (h0 : σ ≠ 0) : σ % B - 1 < j ∧ ∃ ls', ls = U (σ % B - 1) :: ls' := by
  cases h with
  | nil => exact absurd rfl h0
  | cons h1 h2 =>
    rw [cn_mod (by omega), Nat.add_sub_cancel]
    exact ⟨h1, _, rfl⟩

private theorem Stk.zero {B j σ : ℕ} {U : ℕ → Set (List Bool)} {ls : List (Set (List Bool))}
    (h : Stk B U j σ ls) : σ = 0 ↔ ls = [] := by
  cases h with
  | nil => simp
  | cons h1 h2 => simp [(cn_pos _ _ _).ne']

section
variable {bt : ℕ → Bool} {B n : ℕ}

private theorem exists_stk (hB : n < B) (U : ℕ → Set (List Bool)) (j : ℕ) (hj : j ≤ n) :
    ∃ ls, Stk B U j (SS bt B j) ls := by
  induction j with
  | zero => exact ⟨[], .nil⟩
  | succ j ih =>
    obtain ⟨ls, h⟩ := ih (by omega)
    have h' := h.mono (Nat.le_succ j)
    rw [SS, sst]
    split_ifs
    · exact ⟨_, .cons (Nat.lt_succ_self j) h'⟩
    · exact ⟨_, .cons (Nat.lt_succ_self j) ((h'.pop (by omega)).pop (by omega))⟩
    · exact ⟨_, .cons (Nat.lt_succ_self j) (h'.pop (by omega))⟩
    · exact ⟨_, h'⟩

private theorem wf_of (hB : n < B) (h : ∀ t < n, Kt bt B t) : Wf (em bt) (fo bt B) (go bt B) n := by
  have key : ∀ i < n, em bt i = 4 ∨ em bt i = 5 ∨ em bt i = 6 ∨ em bt i = 7 → SS bt B i ≠ 0 := by
    intro i hi ht h0
    have h1 := h i hi
    rcases ht with ht | ht | ht | ht
    · exact h1.2.1 (Or.inl ht) (by rw [h0, Nat.zero_div])
    · exact h1.2.1 (Or.inr ht) (by rw [h0, Nat.zero_div])
    · exact h1.2.2 (Or.inl ht) h0
    · exact h1.2.2 (Or.inr ht) h0
  constructor
  · intro i hi ht
    obtain ⟨ls, hs⟩ := exists_stk (bt := bt) hB (fun _ => ∅) i hi.le
    exact (hs.top (by omega) (key i hi ht)).1
  · intro i hi ht
    obtain ⟨ls, hs⟩ := exists_stk (bt := bt) hB (fun _ => ∅) i hi.le
    exact ((hs.pop (by omega)).top (by omega) ((h i hi).2.1 ht)).1

private theorem vd_step {j : ℕ} (hj : j < n) : Vd bt B n j ↔ Kt bt B j ∧ Vd bt B n (j + 1) := by
  unfold Vd
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 j hj le_rfl, fun t ht h => h1 t ht (by omega), h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun t ht h => ?_, h2⟩
    rcases Nat.eq_or_lt_of_le h with rfl | h
    exacts [h0, h1 t ht h]

private theorem kt_nine {j : ℕ} (h : em bt j = 9) : Kt bt B j := by
  unfold Kt; rw [h]; simp

private theorem eval_big {v : ℕ} (hv : 8 ≤ v) (r : List ℕ) (ls : List (Set (List Bool))) :
    evalPostfix (v :: r) ls = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hv
  simp [evalPostfix]

/-- The scanner evaluates the token list. -/
private theorem scan (hB : n < B) : ∀ (y p : List Bool) (j : ℕ) (ls : List (Set (List Bool))),
    n = j + y.length → (∀ (t : ℕ) (b : Bool), y[t]? = some b → bt (j + t) = b) →
    qq bt j = 2 * cdc p → Stk B (V (em bt) (fo bt B) (go bt B)) j (SS bt B j) ls →
    ∀ U, (∃ toks, Tk p y = some toks ∧ evalPostfix toks ls = some U) ↔
      Vd bt B n j ∧ V (em bt) (fo bt B) (go bt B) (SS bt B n % B - 1) = U
  | [], p, j, ls, hn, _, hq, hs, U => by
    obtain rfl : n = j := by simpa using hn
    have h1 : qq bt n = 2 ↔ p = [] := by rw [hq, ← cdc_one p]; omega
    unfold Vd
    rw [h1]
    by_cases hp : p = []
    · simp only [Tk, hp, ite_true, Option.some.injEq, exists_eq_left', true_and]
      generalize SS bt B n = σ at hs ⊢
      cases hs with
      | nil => simp [evalPostfix]
      | cons h2 h3 =>
        rw [cn_div (by omega), cn_mod (by omega), Nat.add_sub_cancel]
        cases h3 with
        | nil => simp [evalPostfix, (cn_pos _ _ _).ne']; omega
        | cons h4 h5 => simp [evalPostfix, (cn_pos _ _ _).ne']
    · simp [Tk, hp]
  | [true], p, j, ls, hn, hb, hq, hs, U => by
    obtain rfl : n = j + 1 := by simpa using hn
    have h1 : bt j = true := hb 0 true rfl
    have h2 : qq bt (j + 1) = 2 * cdc p + 1 := by rw [qq, hq, h1, dq_go]
    constructor
    · rintro ⟨_, h, _⟩; simp [Tk] at h
    · rintro ⟨h, _⟩; have := h.2.1; omega
  | true :: b :: y, p, j, ls, hn, hb, hq, hs, U => by
    simp only [List.length_cons] at hn
    have h1 : bt j = true := hb 0 true rfl
    have h2 : bt (j + 1) = b := hb 1 b rfl
    have h3 : qq bt (j + 1) = 2 * cdc p + 1 := by rw [qq, hq, h1, dq_go]
    have h4 : qq bt (j + 2) = 2 * cdc (p ++ [b]) := by rw [qq, h3, h2, dq_data]
    have h5 : em bt j = 9 := by unfold em; rw [h1]; simp
    have h6 : em bt (j + 1) = 9 := by unfold em; rw [h3, ite_eq_right (by omega)]
    have h7 : SS bt B (j + 2) = SS bt B j := by
      rw [SS, h6, SS, h5]; rfl
    rw [vd_step (by omega), vd_step (by omega), Tk]
    have := scan hB y (p ++ [b]) (j + 2) ls (by omega) (fun t c h => by
      rw [show j + 2 + t = j + (t + 2) by omega]; exact hb (t + 2) c (by simpa using h)) h4
      (by rw [h7]; exact hs.mono (by omega)) U
    rw [this]
    simp [kt_nine h5, kt_nine h6]
  | false :: y, p, j, ls, hn, hb, hq, hs, U => by
    simp only [List.length_cons] at hn
    have h1 : bt j = false := hb 0 false rfl
    have h2 : qq bt (j + 1) = 2 * cdc [] := by rw [qq, hq, h1, dq_end]; rfl
    have h3 : em bt j = min (decodeNat p) 8 := by
      unfold em
      rw [hq, h1, ite_eq_left ⟨by omega, rfl⟩, Nat.mul_div_cancel_left _ two_pos, vt_cdc]
    have IH := fun ls' h => scan hB y [] (j + 1) ls' (by omega) (fun t c h => by
      rw [show j + 1 + t = j + (t + 1) by omega]; exact hb (t + 1) c (by simpa using h)) h2 h U
    have hl : (∃ toks, Tk p (false :: y) = some toks ∧ evalPostfix toks ls = some U) ↔
        ∃ toks, Tk [] y = some toks ∧ evalPostfix (decodeNat p :: toks) ls = some U := by
      rw [Tk]
      constructor
      · rintro ⟨_, h, h'⟩
        obtain ⟨toks, h4, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨toks, h4, h'⟩
      · rintro ⟨toks, h, h'⟩
        exact ⟨_, Option.map_eq_some_iff.mpr ⟨toks, h, rfl⟩, h'⟩
    rw [hl, vd_step (by omega)]
    have hs' := hs.mono (Nat.le_succ j)
    generalize decodeNat p = v at h3 ⊢
    have push : ∀ {r ls'}, SS bt B (j + 1) = cn B j r →
        Stk B (V (em bt) (fo bt B) (go bt B)) (j + 1) r ls' →
        Stk B (V (em bt) (fo bt B) (go bt B)) (j + 1) (SS bt B (j + 1))
          (V (em bt) (fo bt B) (go bt B) j :: ls') := by
      intro r ls' e h
      rw [e]
      exact .cons (Nat.lt_succ_self j) h
    rcases Nat.lt_or_ge v 8 with hv | hv
    swap
    · rw [min_eq_right hv] at h3
      constructor
      · rintro ⟨_, _, h⟩; rw [eval_big hv] at h; simp at h
      · rintro ⟨⟨h, _⟩, _⟩; exact absurd h3 h.1
    rw [min_eq_left hv.le] at h3
    have kt0 : v ≤ 3 → Kt bt B j := fun h => ⟨by omega, by omega, by omega⟩
    have e0 : v ≤ 3 → SS bt B (j + 1) = cn B j (SS bt B j) := fun h => by
      rw [SS, sst, h3, ite_eq_left h]
    have basic : v ≤ 3 → (∀ r, evalPostfix (v :: r) ls =
        evalPostfix r (V (em bt) (fo bt B) (go bt B) j :: ls)) →
        ((∃ toks, Tk [] y = some toks ∧ evalPostfix (v :: toks) ls = some U) ↔
          (Kt bt B j ∧ Vd bt B n (j + 1)) ∧
            V (em bt) (fo bt B) (go bt B) (SS bt B n % B - 1) = U) := by
      intro h h'
      simp only [h']
      rw [IH _ (push (e0 h) hs')]
      simp [kt0 h]
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ (v = 4 ∨ v = 5) ∨ (v = 6 ∨ v = 7)) with
      rfl | rfl | rfl | rfl | h | h
    · exact basic (by omega) fun r => by rw [v0 (Or.inl h3)]; simp [evalPostfix]
    · exact basic (by omega) fun r => by rw [v1 h3]; simp [evalPostfix]
    · exact basic (by omega) fun r => by rw [v2 h3]; simp [evalPostfix]
    · exact basic (by omega) fun r => by rw [v3 h3]; simp [evalPostfix]
    · have e1 : SS bt B (j + 1) = cn B j (SS bt B j / B / B) := by
        rw [SS, sst, h3, ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h0 : SS bt B j / B = 0
      · have hk : ¬ Kt bt B j := fun hk => hk.2.1 (by omega) h0
        have hl2 : ls.tail = [] := (hs.pop (by omega)).zero.mp h0
        have hnone : ∀ r, evalPostfix (v :: r) ls = none := by
          intro r
          rcases ls with _ | ⟨S, _ | ⟨T, ls⟩⟩
          · rcases h with rfl | rfl <;> simp [evalPostfix]
          · rcases h with rfl | rfl <;> simp [evalPostfix]
          · simp at hl2
        simp [hk, hnone]
      · have h00 : SS bt B j ≠ 0 := fun h => h0 (by rw [h, Nat.zero_div])
        have hk : Kt bt B j := ⟨by omega, fun _ => h0, fun _ => h00⟩
        obtain ⟨hf, ls', rfl⟩ := hs.top (by omega) h00
        obtain ⟨hg, ls'', hls⟩ := (hs.pop (by omega)).top (by omega) h0
        simp only [List.tail_cons] at hls
        subst hls
        have hp := (hs'.pop (by omega)).pop (by omega)
        simp only [List.tail_cons] at hp
        rw [← and_assoc.symm.trans (and_congr_right fun _ => Iff.rfl), ← IH _ (push e1 hp)]
        have hev : ∀ r, evalPostfix (v :: r) (V (em bt) (fo bt B) (go bt B) (SS bt B j % B - 1) ::
            V (em bt) (fo bt B) (go bt B) (SS bt B j / B % B - 1) :: ls'') =
            evalPostfix r (V (em bt) (fo bt B) (go bt B) j :: ls'') := by
          intro r
          rcases h with rfl | rfl
          · rw [v4 h3 hf hg]; simp [evalPostfix, fo, go]
          · rw [v5 h3 hf hg]; simp [evalPostfix, fo, go]; rfl
        simp only [hev]
        exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
    · have e1 : SS bt B (j + 1) = cn B j (SS bt B j / B) := by
        rw [SS, sst, h3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      by_cases h0 : SS bt B j = 0
      · have hk : ¬ Kt bt B j := fun hk => hk.2.2 (by omega) h0
        obtain rfl := hs.zero.mp h0
        have hnone : ∀ r, evalPostfix (v :: r) [] = none := by
          intro r
          rcases h with rfl | rfl <;> simp [evalPostfix]
        simp [hk, hnone]
      · have hk : Kt bt B j := ⟨by omega, by omega, fun _ => h0⟩
        obtain ⟨hf, ls', rfl⟩ := hs.top (by omega) h0
        have hp := hs'.pop (by omega)
        simp only [List.tail_cons] at hp
        rw [← and_assoc.symm.trans (and_congr_right fun _ => Iff.rfl), ← IH _ (push e1 hp)]
        have hev : ∀ r, evalPostfix (v :: r) (V (em bt) (fo bt B) (go bt B) (SS bt B j % B - 1) ::
            ls') = evalPostfix r (V (em bt) (fo bt B) (go bt B) j :: ls') := by
          intro r
          rcases h with rfl | rfl
          · rw [v6 h3 hf]; simp [evalPostfix, fo]
          · rw [v7 h3 hf]; simp [evalPostfix, fo]
        simp only [hev]
        exact ⟨fun h => ⟨hk, h⟩, fun h => h.2⟩
termination_by y => y.length

/-- Universality of the decoded expression in terms of the scanner. -/
private theorem univ_iff (x : List Bool) (hbt : ∀ (t : ℕ) (b : Bool), x[t]? = some b → bt t = b)
    (hB : x.length < B) : regexUnivDec x = true ↔ Vd bt B x.length 0 ∧
      ∀ w, w ∈ V (em bt) (fo bt B) (go bt B) (SS bt B x.length % B - 1) := by
  have h := scan (bt := bt) hB x [] 0 [] (by simp) (fun t b h => by rw [zero_add]; exact hbt t b h)
    rfl .nil Set.univ
  rw [Set.eq_univ_iff_forall] at h
  rw [← h, tk_decode]
  unfold regexUnivDec
  cases bitDecode (α := List ℕ) x with
  | none => simp
  | some toks => simp

end

end

/-! ### Universality in exponential space -/

/-- The bits of `c`, continued by ones. -/
private def Bt (c t : ℕ) : Bool := c.testBit t || decide (c.size ≤ t)

private theorem PS.tab (F : ℕ → ℕ) (N D : ℕ) : PS fun s => if s 0 < N then F (s 0) else D := by
  induction N with
  | zero => exact (PS.const D).congr fun s => by simp
  | succ N ih =>
    refine (PS.ite (.eq (.get 0) (.const N)) (.const (F N)) ih).congr fun s => ?_
    rcases Nat.lt_trichotomy (s 0) N with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_left h, ite_eq_left (by omega), h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem PS.dq (b : Bool) : PS fun s => dq (s 0) b := by
  refine (PS.tab (fun Q => Squaring.dq Q b) 34 0).congr fun s => ?_
  split_ifs with h
  · rfl
  · unfold Squaring.dq; rw [ite_eq_right h]

private theorem PS.vt {a : (ℕ → ℕ) → ℕ} (ha : PS a) : PS fun s => vt (a s) := by
  refine PS.comp₁ (F := Squaring.vt) ((PS.tab Squaring.vt 16 8).congr fun s => ?_) ha
  split_ifs with h
  · rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt h)
    rw [hk]; rfl

private theorem PP.bt {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PP fun s => Bt (c s) (a s) = true :=
  ((PP.testBit hc ha).or (.le hc.size ha)).congr fun s => by simp [Bt]

private theorem PS.qq {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PS fun s => qq (Bt (c s)) (a s) := by
  refine PS.comp₂ (F := fun c j => Squaring.qq (Bt c) j) ?_ hc ha
  have hh : PS fun s =>
      if Bt (s 2) (s 1) = true then Squaring.dq (s 0) true else Squaring.dq (s 0) false :=
    .ite (.bt (.get 2) (.get 1)) (.dq true) (.dq false)
  have e : ∀ s j, pr (fun _ => 2) (fun s => if Bt (s 2) (s 1) = true then Squaring.dq (s 0) true
      else Squaring.dq (s 0) false) s j = Squaring.qq (Bt (s 0)) j := by
    intro s j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pr, ih, Squaring.qq]
      simp only [push]
      by_cases hb : Bt (s 0) j = true <;> simp [hb]
  refine (PS.prec (.const 2) (.get 1) hh (PB.const 6) fun s j _ => ?_).congr fun s => e s _
  rw [e, Nat.size_le]
  cases j with
  | zero => simp [Squaring.qq]
  | succ j => exact (dq_lt _ _).trans (by norm_num)

private theorem PS.em {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PS fun s => em (Bt (c s)) (a s) :=
  .ite ((PP.eq ((PS.qq hc ha).mod (.const 2)) .zero).and
    ((PP.bt hc ha).not.congr fun s => by simp)) ((PS.qq hc ha).div (.const 2)).vt (.const 9)

private theorem PS.cn {b a r : (ℕ → ℕ) → ℕ} (hb : PS b) (ha : PS a) (hr : PS r) :
    PS fun s => cn (b s) (a s) (r s) := ha.succ.add (hb.mul hr)

private theorem PS.sst {b t j r : (ℕ → ℕ) → ℕ} (hb : PS b) (ht : PS t) (hj : PS j) (hr : PS r) :
    PS fun s => sst (b s) (t s) (j s) (r s) :=
  .ite (.le ht (.const 3)) (.cn hb hj hr) (.ite (.le ht (.const 5)) (.cn hb hj ((hr.div hb).div hb))
    (.ite (.le ht (.const 7)) (.cn hb hj (hr.div hb)) hr))

private theorem SS_lt (bt : ℕ → Bool) (B N j : ℕ) (hj : j ≤ N) : SS bt B j < (B + N + 2) ^ j := by
  induction j with
  | zero => simp [SS]
  | succ j ih =>
    have h1 := ih (by omega)
    rw [SS, pow_succ, mul_comm]
    generalize SS bt B j = σ at *
    have key : ∀ τ ≤ σ, cn B j τ < (B + N + 2) * (B + N + 2) ^ j := by
      intro τ hτ
      refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h1))
      unfold cn
      have h2 := Nat.mul_le_mul_left B hτ
      have h3 : (B + N + 2) * (σ + 1) = B * σ + B + (N + 2) * (σ + 1) := by ring
      have h4 : (N + 2) * 1 ≤ (N + 2) * (σ + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_eq_add_one, h3]
      omega
    unfold sst
    split_ifs
    · exact key _ le_rfl
    · exact key _ ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
    · exact key _ (Nat.div_le_self _ _)
    · exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (by omega))

private theorem SS_min (c B j : ℕ) :
    SS (Bt c) B j = SS (Bt c) B (if j ≤ c.size then j else c.size) := by
  split_ifs with h
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    clear h
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : em (Bt c) (c.size + k) = 9 := by simp [em, Bt]
      rw [← Nat.add_assoc, SS, h1, ← ih]
      rfl

/-- The base for the input code `c`. -/
private abbrev Bs (c : ℕ) : ℕ := 2 * c + 2

private theorem PS.bs {c : (ℕ → ℕ) → ℕ} (hc : PS c) : PS fun s => Bs (c s) :=
  ((PS.const 2).mul hc).add (.const 2)

private theorem PS.SS {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PS fun s => SS (Bt (c s)) (Bs (c s)) (a s) := by
  refine PS.comp₂ (F := fun c j => Squaring.SS (Bt c) (Bs c) j) ?_ hc ha
  have hn : PS fun s => if s 1 ≤ (s 0).size then s 1 else (s 0).size :=
    .ite (.le (.get 1) (PS.get 0).size) (.get 1) (PS.get 0).size
  have hnb : PB fun s => if s 1 ≤ (s 0).size then s 1 else (s 0).size :=
    (PB.size 0).mono fun s => by split_ifs <;> omega
  have hh : PS fun s => Squaring.sst (Bs (s 2)) (Squaring.em (Bt (s 2)) (s 1)) (s 1) (s 0) :=
    .sst (.bs (.get 2)) (.em (.get 2) (.get 1)) (.get 1) (.get 0)
  have e : ∀ s j, pr (fun _ => 0)
      (fun s => Squaring.sst (Bs (s 2)) (Squaring.em (Bt (s 2)) (s 1)) (s 1) (s 0)) s j =
        Squaring.SS (Bt (s 0)) (Bs (s 0)) j := by
    intro s j
    induction j with
    | zero => rfl
    | succ j ih => rw [pr, ih]; rfl
  refine (PS.prec .zero hn hh ((((PS.bs (.get 0)).add hn).add (.const 2)).pow hn hnb).pb
    fun s j hj => ?_).congr fun s => (e s _).trans (SS_min _ _ _).symm
  rw [e]
  exact Nat.size_le_size ((SS_lt _ _ _ j hj).le.trans (Nat.pow_le_pow_right (by omega) hj))

private theorem PS.fo {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PS fun s => fo (Bt (c s)) (Bs (c s)) (a s) := ((PS.SS hc ha).mod hc.bs).sub (.const 1)

private theorem PS.go {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PS fun s => go (Bt (c s)) (Bs (c s)) (a s) :=
  (((PS.SS hc ha).div hc.bs).mod hc.bs).sub (.const 1)

private theorem PP.kt {a c : (ℕ → ℕ) → ℕ} (hc : PS c) (ha : PS a) :
    PP fun s => Kt (Bt (c s)) (Bs (c s)) (a s) :=
  have he := PS.em hc ha
  (PP.eq he (.const 8)).not.and (((((PP.eq he (.const 4)).or (.eq he (.const 5))).imp
    (PP.eq ((PS.SS hc ha).div hc.bs) .zero).not)).and
    (((PP.eq he (.const 6)).or (.eq he (.const 7))).imp (PP.eq (PS.SS hc ha) .zero).not))

private theorem PP.vd : PP fun s => Vd (Bt (s 0)) (Bs (s 0)) ((s 0).size - 1) 0 := by
  have hn : PS fun s => (s 0).size - 1 := (PS.get 0).size.sub (.const 1)
  have h1 : PP fun s => ∀ t < (s 0).size - 1, Kt (Bt (s 0)) (Bs (s 0)) t :=
    PP.all (P := fun t s => Kt (Bt (s 0)) (Bs (s 0)) t) hn (.kt (.get 1) (.get 0))
  refine (h1.and ((PP.eq (PS.qq (.get 0) hn) (.const 2)).and
    ((PP.eq (PS.SS (.get 0) hn) .zero).not.and
      (.eq ((PS.SS (.get 0) hn).div (PS.get 0).bs) .zero)))).congr fun s => ?_
  unfold Vd
  simp

/-- Silent moves for the input code `c`. -/
private abbrev EsP (c σ σ' : ℕ) : Prop :=
  Es (em (Bt c)) (fo (Bt c) (Bs c)) (go (Bt c) (Bs c)) (Bs c) σ σ'

private theorem PP.es : PP fun s => EsP (s 0) (s 1) (s 2) := by
  have hB : PS fun s => Bs (s 0) := (PS.get 0).bs
  have hm : PS fun s => s 1 % Bs (s 0) := (PS.get 1).mod hB
  have hd : PS fun s => s 1 / Bs (s 0) := (PS.get 1).div hB
  have ha := hm.sub (.const 1)
  have hi := ha.div (.const 2)
  have ht := PS.em (.get 0) hi
  have hf := (PS.const 2).mul (PS.fo (.get 0) hi)
  have hg := (PS.const 2).mul (PS.go (.get 0) hi)
  have hs := PS.cn hB (((PS.const 2).mul hi).add (.const 1)) hd
  have h2 := PS.get 2
  exact (PP.eq hm .zero).not.and (((PP.eq (ha.mod (.const 2)) .zero).and
    (((PP.eq ht (.const 1)).and (.eq h2 hd)).or
    (((PP.eq ht (.const 4)).and (.eq h2 (.cn hB hg hs))).or
    (((PP.eq ht (.const 5)).and ((PP.eq h2 (.cn hB hg hd)).or (.eq h2 (.cn hB hf hd)))).or
    (((PP.eq ht (.const 6)).and (.eq h2 hs)).or ((PP.eq ht (.const 7)).and
      (.eq h2 (.cn hB hf hs)))))))).or ((PP.eq (ha.mod (.const 2)) (.const 1)).and
    (((PP.eq ht (.const 4)).and (.eq h2 (.cn hB hf hd))).or (((PP.eq ht (.const 6)).and
      ((PP.eq h2 hd).or (.eq h2 (.cn hB hf hs)))).or ((PP.eq ht (.const 7)).and
      (.eq h2 (.cn hB hf hd)))))))

private theorem PP.ls (b : Bool) : PP fun s => Ls (em (Bt (s 0))) (Bs (s 0)) b (s 1) (s 2) := by
  have hB : PS fun s => Bs (s 0) := (PS.get 0).bs
  have hm : PS fun s => s 1 % Bs (s 0) := (PS.get 1).mod hB
  have ha := hm.sub (.const 1)
  exact (PP.eq hm .zero).not.and ((PP.eq (ha.mod (.const 2)) .zero).and
    ((PP.eq (PS.em (.get 0) (ha.div (.const 2))) (.const _)).and
      (.eq (.get 2) ((PS.get 1).div hB))))

/-- Closed sets, with the length bound read off `W`. -/
private def CldP (Y c W : ℕ) : Prop := ∀ σ < W.size - 1, Y.testBit σ = true →
  ∀ σ' < W.size - 1, EsP c σ σ' → Y.testBit σ' = true

private theorem PS.wd {a : (ℕ → ℕ) → ℕ} (ha : PS a) :
    PS fun s => (a s).size - 1 := ha.size.sub (.const 1)

private theorem PP.cld : PP fun s => CldP (s 0) (s 1) (s 2) :=
  PP.all (P := fun σ s => (s 0).testBit σ = true →
    ∀ σ' < (s 2).size - 1, EsP (s 1) σ σ' → (s 0).testBit σ' = true) (PS.get 2).wd
    ((PP.testBit (.get 1) (.get 0)).imp
      (PP.all (P := fun σ' s => EsP (s 2) (s 0) σ' → (s 1).testBit σ' = true) (PS.get 3).wd
        ((PP.comp₃ PP.es (.get 3) (.get 1) (.get 0)).imp (.testBit (.get 2) (.get 0)))))

/-- Least closed sets, with the bounds read off `W`. -/
private def LclP (A : ℕ → Prop) (X c W : ℕ) : Prop := ∀ τ < W.size - 1, (X.testBit τ = true ↔
  ∀ Y < W, CldP Y c W → (∀ σ < W.size - 1, A σ → Y.testBit σ = true) → Y.testBit τ = true)

private theorem PP.lcl {Q : ℕ → ℕ → ℕ → ℕ → Prop} (hQ : PP fun s => Q (s 0) (s 1) (s 2) (s 3)) :
    PP fun s => LclP (fun σ => Q σ (s 0) (s 2) (s 3)) (s 1) (s 2) (s 3) :=
  PP.all (P := fun τ s => ((s 1).testBit τ = true ↔ ∀ Y < s 3, CldP Y (s 2) (s 3) →
    (∀ σ < (s 3).size - 1, Q σ (s 0) (s 2) (s 3) → Y.testBit σ = true) → Y.testBit τ = true))
    (PS.get 3).wd ((PP.testBit (.get 2) (.get 0)).iff
      (PP.all (P := fun Y s => CldP Y (s 3) (s 4) →
        (∀ σ < (s 4).size - 1, Q σ (s 1) (s 3) (s 4) → Y.testBit σ = true) → Y.testBit (s 0) = true)
        (PS.get 4) ((PP.comp₃ PP.cld (.get 0) (.get 4) (.get 5)).imp
          ((PP.all (P := fun σ s => Q σ (s 2) (s 4) (s 5) → (s 0).testBit σ = true) (PS.get 5).wd
            ((PP.comp₄ hQ (.get 0) (.get 3) (.get 5) (.get 6)).imp
              (.testBit (.get 1) (.get 0)))).imp
            (.testBit (.get 0) (.get 1))))))

/-- One bit read by a set of stacks. -/
private def NxP (X X' c W : ℕ) : Prop := X' < W ∧ ∃ b : Bool, LclP (fun τ => ∃ σ < W.size - 1,
  X.testBit σ = true ∧ Ls (em (Bt c)) (Bs c) b σ τ) X' c W

private theorem PP.nx : PP fun s => NxP (s 0) (s 1) (s 2) (s 3) := by
  have h : ∀ b, PP fun s => LclP (fun τ => ∃ σ < (s 3).size - 1,
      (s 0).testBit σ = true ∧ Ls (em (Bt (s 2))) (Bs (s 2)) b σ τ) (s 1) (s 2) (s 3) := fun b =>
    PP.lcl (Q := fun τ X c W => ∃ σ < W.size - 1, X.testBit σ = true ∧ Ls (em (Bt c)) (Bs c) b σ τ)
      (PP.ex (P := fun σ s => (s 1).testBit σ = true ∧ Ls (em (Bt (s 2))) (Bs (s 2)) b σ (s 0))
        (PS.get 3).wd ((PP.testBit (.get 2) (.get 0)).and
          (PP.comp₃ (F := fun c σ τ => Ls (em (Bt c)) (Bs c) b σ τ) (PP.ls b) (.get 3) (.get 0)
            (.get 1))))
  refine ((PP.lt (.get 1) (.get 3)).and ((h true).or (h false))).congr fun s => ?_
  unfold NxP
  rw [Bool.exists_bool, or_comm]

/-- Some set without the empty stack is reachable. -/
private def NUn (c W : ℕ) : Prop := ∃ X₀ < W, LclP (fun τ => τ = cn (Bs c)
    (2 * (SS (Bt c) (Bs c) (c.size - 1) % Bs c - 1)) 0) X₀ c W ∧
  ∃ X < W, (X₀ < W ∧ X < W ∧ Rch (fun x y => NxP x y c W) W (W.size - 1) X₀ X) ∧
    ¬ X.testBit 0 = true

private theorem PP.nun : PP fun s => NUn (s 0) (s 1) := by
  have h1 : PP fun s => LclP (fun τ => τ = cn (Bs (s 1))
      (2 * (Squaring.SS (Bt (s 1)) (Bs (s 1)) ((s 1).size - 1) % Bs (s 1) - 1)) 0)
        (s 0) (s 1) (s 2) :=
    PP.comp₄ (F := fun _ X c W => LclP (fun τ => τ = cn (Bs c)
      (2 * (Squaring.SS (Bt c) (Bs c) (c.size - 1) % Bs c - 1)) 0) X c W)
      (PP.lcl (Q := fun τ _ c _ => τ = cn (Bs c)
        (2 * (Squaring.SS (Bt c) (Bs c) (c.size - 1) % Bs c - 1)) 0)
        (.eq (.get 0) (.cn (PS.get 2).bs ((PS.const 2).mul
          (((PS.SS (.get 2) (PS.get 2).wd).mod (PS.get 2).bs).sub (.const 1))) .zero)))
      .zero (.get 0) (.get 1) (.get 2)
  have h2 : PP fun s => s 1 < s 3 ∧ s 0 < s 3 ∧
      Rch (fun x y => NxP x y (s 2) (s 3)) (s 3) ((s 3).size - 1) (s 1) (s 0) :=
    PP.rch (E := fun x y s => NxP x y (s 2) (s 3)) (.get 3) (PS.get 3).wd
      ((PB.size 3).mono fun s => Nat.sub_le _ _) (.get 1) (.get 0)
      (PP.comp₄ PP.nx (.get 0) (.get 1) (.get 4) (.get 5))
  exact PP.ex (P := fun X₀ s => LclP (fun τ => τ = cn (Bs (s 0))
      (2 * (Squaring.SS (Bt (s 0)) (Bs (s 0)) ((s 0).size - 1) % Bs (s 0) - 1)) 0) X₀ (s 0) (s 1) ∧
    ∃ X < s 1, (X₀ < s 1 ∧ X < s 1 ∧
      Rch (fun x y => NxP x y (s 0) (s 1)) (s 1) ((s 1).size - 1) X₀ X) ∧
      ¬ X.testBit 0 = true) (.get 1) (h1.and
    (PP.ex (P := fun X s => (s 0 < s 2 ∧ X < s 2 ∧
      Rch (fun x y => NxP x y (s 1) (s 2)) (s 2) ((s 2).size - 1) (s 0) X) ∧
        ¬ X.testBit 0 = true) (.get 2) (h2.and (PP.testBit (.get 0) .zero).not)))

private theorem cd_testBit :
    ∀ (x : List Bool) (t : ℕ) (b : Bool), x[t]? = some b → (cd x).testBit t = b
  | [], t, b, h => by simp at h
  | a :: x, 0, b, h => by
    obtain rfl : a = b := by simpa using h
    have e : cd (a :: x) = a.toNat + 2 * cd x := rfl
    rw [e, Nat.testBit_zero]
    cases a <;> simp
  | a :: x, t + 1, b, h => by
    have e : cd (a :: x) = a.toNat + 2 * cd x := rfl
    have e2 : cd (a :: x) / 2 = cd x := by have := Bool.toNat_le a; omega
    rw [Nat.testBit_succ, e2]
    exact cd_testBit x t b (by simpa using h)

/-- Universality is decided in exponential space. -/
private theorem regexUnivDec_mem :
    regexUnivDec ∈ Cslib.Complexity.Classes.EXPSPACE := by
  obtain ⟨φ, hφ, h1, h0⟩ := PP.vd.and PP.nun.not
  refine ⟨3, mem_DSPACE_of_PS hφ fun x => ?_⟩
  have hc := cd_bounds x
  have hbits := cd_testBit x
  generalize cd x = c at *
  have hsz : c.size = x.length + 1 :=
    le_antisymm (Nat.size_le.mpr hc.2) (Nat.lt_size.mpr hc.1)
  have hW : (2 ^ (2 * c + 2) ^ c.size).size - 1 = (2 * c + 2) ^ c.size := by
    rw [Nat.size_pow, Nat.add_sub_cancel]
  have hn : c.size - 1 = x.length := by omega
  have hB : 2 * x.length < Bs c := by
    have := Nat.lt_two_pow_self (n := x.length)
    unfold Bs; omega
  have hD : Bs c ^ x.length ≤ (2 * c + 2) ^ c.size := Nat.pow_le_pow_right (by omega) (by omega)
  have hbt : ∀ (t : ℕ) (b : Bool), x[t]? = some b → Bt c t = b := by
    intro t b h
    have := (List.getElem?_eq_some_iff.mp h).1
    unfold Bt
    rw [hbits t b h, decide_eq_false (by omega), Bool.or_false]
  have key : (Vd (Bt c) (Bs c) (c.size - 1) 0 ∧ ¬ NUn c (2 ^ (2 * c + 2) ^ c.size)) ↔
      regexUnivDec x = true := by
    rw [univ_iff (B := Bs c) x hbt (by omega), hn]
    refine and_congr_right fun hv => ?_
    rw [← not_iff_not, not_not, not_forall]
    have hw := wf_of (bt := Bt c) (B := Bs c) (n := x.length) (by omega)
      fun t ht => hv.1 t ht (Nat.zero_le _)
    obtain ⟨ls, hs⟩ := exists_stk (bt := Bt c) (B := Bs c) (n := x.length) (by omega) (fun _ => ∅) _
      le_rfl
    have hroot := (hs.top (by omega) hv.2.2.1).1
    rw [exists_not_mem_iff hB hw hroot hD]
    unfold NUn
    rw [hn]
    have hL : ∀ A X, LclP A X c (2 ^ (2 * c + 2) ^ c.size) ↔ Lcl (em (Bt c)) (fo (Bt c) (Bs c))
        (go (Bt c) (Bs c)) (Bs c) ((2 * c + 2) ^ c.size) A X := by
      intro A X
      unfold LclP Lcl CldP Cld
      rw [hW]
    have hN : (fun x y => NxP x y c (2 ^ (2 * c + 2) ^ c.size)) = Nx (em (Bt c)) (fo (Bt c) (Bs c))
        (go (Bt c) (Bs c)) (Bs c) ((2 * c + 2) ^ c.size) := by
      funext X X'
      unfold NxP Nx
      simp only [hL, hW]
    rw [hN, hW]
    refine exists_congr fun X₀ => and_congr_right fun hX₀ => and_congr (hL _ _) ?_
    refine exists_congr fun X => and_congr_right fun hX => ?_
    rw [rch_iff (fun _ _ h => h.1) hX₀ le_rfl]
    exact ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h => ⟨⟨hX₀, hX, h.1⟩, h.2⟩⟩
  by_cases hx : regexUnivDec x = true
  · rw [ite_eq_left hx]; exact h1 _ (key.mpr hx)
  · rw [ite_eq_right hx]; exact h0 _ fun h => hx (key.mp h)

/-! ### Token lists that denote a language -/

/-- The tokens `t` push the language `L`. -/
private def Den (t : List ℕ) (L : Set (List Bool)) : Prop :=
  ∀ r st, evalPostfix (t ++ r) st = evalPostfix r (L :: st)

private theorem Den.eval {t : List ℕ} {L : Set (List Bool)} (h : Den t L) :
    evalPostfix t [] = some L := by
  have := h [] []
  rwa [List.append_nil] at this

private theorem Den.congr {t : List ℕ} {L L' : Set (List Bool)} (h : Den t L) (e : L = L') :
    Den t L' :=
  e ▸ h

private theorem den_empty : Den [0] ∅ := fun r st => by simp [evalPostfix]

private theorem den_eps : Den [1] {[]} := fun r st => by simp [evalPostfix]

private theorem den_bit (b : Bool) : Den [if b then 3 else 2] {[b]} := fun r st => by
  cases b <;> simp [evalPostfix]

private theorem Den.cat {t t' : List ℕ} {L L' : Set (List Bool)} (h : Den t L) (h' : Den t' L') :
    Den (t ++ t' ++ [4]) (concatLang L L') := fun r st => by
  rw [List.append_assoc, List.append_assoc, h, h', List.singleton_append, evalPostfix]

private theorem Den.union {t t' : List ℕ} {L L' : Set (List Bool)} (h : Den t L) (h' : Den t' L') :
    Den (t ++ t' ++ [5]) (L ∪ L') := fun r st => by
  rw [List.append_assoc, List.append_assoc, h, h', List.singleton_append, evalPostfix]
  rfl

private theorem Den.star {t : List ℕ} {L : Set (List Bool)} (h : Den t L) :
    Den (t ++ [6]) (starLang L) := fun r st => by
  rw [List.append_assoc, h, List.singleton_append, evalPostfix]

private theorem Den.sq {t : List ℕ} {L : Set (List Bool)} (h : Den t L) :
    Den (t ++ [7]) (concatLang L L) := fun r st => by
  rw [List.append_assoc, h, List.singleton_append, evalPostfix]

private theorem concatLang_nil_right (L : Set (List Bool)) : concatLang L {[]} = L := by
  ext w
  constructor
  · rintro ⟨u, v, rfl, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨w, [], by simp, h, rfl⟩

private theorem concatLang_nil_left (L : Set (List Bool)) : concatLang {[]} L = L := by
  ext w
  constructor
  · rintro ⟨u, v, rfl, rfl, hv⟩; simpa using hv
  · intro h; exact ⟨[], w, by simp, rfl, h⟩

/-- Every single word is denoted. -/
private theorem exists_den_word (w : List Bool) : ∃ t, Den t {w} := by
  induction w with
  | nil => exact ⟨_, den_eps⟩
  | cons b w ih =>
    obtain ⟨t, h⟩ := ih
    refine ⟨_, ((den_bit b).cat h).congr ?_⟩
    ext v
    constructor
    · rintro ⟨u, u', rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[b], w, rfl, rfl, rfl⟩

/-- Every finite language is denoted. -/
private theorem exists_den_finite {L : Set (List Bool)} (h : L.Finite) : ∃ t, Den t L := by
  induction L, h using Set.Finite.induction_on with
  | empty => exact ⟨_, den_empty⟩
  | @insert w s _ _ ih =>
    obtain ⟨t, h⟩ := ih
    obtain ⟨t', h'⟩ := exists_den_word w
    exact ⟨_, (h'.union h).congr (Set.insert_eq w s).symm⟩

/-! ### Words over a finite alphabet in fixed-width binary code -/

/-- Bit strings that spell, in blocks of width `B` read by `d`, a word of `K`. -/
private def lft {A : Type} (B : ℕ) (d : List Bool → A) (K : Set (List A)) : Set (List Bool) :=
  {u | ∃ ws : List (List Bool), u = ws.flatten ∧ (∀ w ∈ ws, w.length = B) ∧ ws.map d ∈ K}

/-- Concatenation of languages over any alphabet. -/
private def ccat {A : Type} (K K' : Set (List A)) :
    Set (List A) := {w | ∃ u v, w = u ++ v ∧ u ∈ K ∧ v ∈ K'}

/-- One-letter words with letter in `S`. -/
private def one {A : Type} (S : Set A) : Set (List A) := {w | ∃ a ∈ S, w = [a]}

/-- Words with all letters in `S`. -/
private def al {A : Type} (S : Set A) : Set (List A) := {w | ∀ a ∈ w, a ∈ S}

/-- Words of length exactly `n`. -/
private def ex (A : Type) (n : ℕ) : Set (List A) := {w | w.length = n}

/-- Words of length at most `n`. -/
private def up (A : Type) (n : ℕ) : Set (List A) := {w | w.length ≤ n}

section
variable {A : Type} {B : ℕ} {d : List Bool → A}

private theorem lft_ccat (K K' : Set (List A)) :
    concatLang (lft B d K) (lft B d K') = lft B d (ccat K K') := by
  ext u
  constructor
  · rintro ⟨_, _, rfl, ⟨ws, rfl, h1, h2⟩, ⟨ws', rfl, h1', h2'⟩⟩
    refine ⟨ws ++ ws', by simp, fun w hw => ?_, _, _, List.map_append, h2, h2'⟩
    rcases List.mem_append.mp hw with h | h
    exacts [h1 w h, h1' w h]
  · rintro ⟨ws, rfl, h1, a, b, e, ha, hb⟩
    obtain ⟨l, l', rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp e
    exact ⟨_, _, List.flatten_append, ⟨l, rfl, fun w hw => h1 w (by simp [hw]), ha⟩,
      ⟨l', rfl, fun w hw => h1 w (by simp [hw]), hb⟩⟩

private theorem lft_union (K K' : Set (List A)) : lft B d K ∪ lft B d K' = lft B d (K ∪ K') := by
  ext u
  constructor
  · rintro (⟨ws, h, h1, h2⟩ | ⟨ws, h, h1, h2⟩)
    exacts [⟨ws, h, h1, Or.inl h2⟩, ⟨ws, h, h1, Or.inr h2⟩]
  · rintro ⟨ws, h, h1, h2 | h2⟩
    exacts [Or.inl ⟨ws, h, h1, h2⟩, Or.inr ⟨ws, h, h1, h2⟩]

private theorem lft_star (S : Set A) : starLang (lft B d (one S)) = lft B d (al S) := by
  ext u
  constructor
  · rintro ⟨l, rfl, h⟩
    induction l with
    | nil => exact ⟨[], rfl, by simp, by simp [al]⟩
    | cons a l ih =>
      obtain ⟨ws, h1, h2, h3⟩ := ih fun u hu => h u (by simp [hu])
      obtain ⟨vs, h1', h2', c, hc, h3'⟩ := h a (by simp)
      refine ⟨vs ++ ws, by simp [h1, h1'], fun w hw => ?_, fun e he => ?_⟩
      · rcases List.mem_append.mp hw with h | h
        exacts [h2' w h, h2 w h]
      · rw [List.map_append, h3'] at he
        rcases List.mem_append.mp he with h | h
        · rw [List.mem_singleton.mp h]; exact hc
        · exact h3 e h
  · rintro ⟨ws, rfl, h1, h2⟩
    refine ⟨ws, rfl, fun w hw => ⟨[w], by simp, by simpa using h1 w hw, d w, ?_, rfl⟩⟩
    exact h2 _ (List.mem_map_of_mem hw)

/-- The tokens `t` denote the code of the language `K`. -/
private def DA (B : ℕ) (d : List Bool → A) (t : List ℕ) (K : Set (List A)) :
    Prop := Den t (lft B d K)

private theorem DA.congr {t : List ℕ} {K K' : Set (List A)} (h : DA B d t K) (e : K = K') :
    DA B d t K' := e ▸ h

private theorem DA.cat {t t' : List ℕ} {K K' : Set (List A)} (h : DA B d t K) (h' : DA B d t' K') :
    DA B d (t ++ t' ++ [4]) (ccat K K') := (Den.cat h h').congr (lft_ccat K K')

private theorem DA.union {t t' : List ℕ} {K K' : Set (List A)} (h : DA B d t K)
    (h' : DA B d t' K') :
    DA B d (t ++ t' ++ [5]) (K ∪ K') := (Den.union h h').congr (lft_union K K')

private theorem DA.star {t : List ℕ} {S : Set A} (h : DA B d t (one S)) :
    DA B d (t ++ [6]) (al S) :=
  (Den.star h).congr (lft_star S)

private theorem DA.sq {t : List ℕ} {K : Set (List A)} (h : DA B d t K) :
    DA B d (t ++ [7]) (ccat K K) :=
  (Den.sq h).congr (lft_ccat K K)

private theorem da_empty : DA B d [0] ∅ := den_empty.congr (by ext; simp [lft])

private theorem da_eps : DA B d [1] {[]} := den_eps.congr (by
  ext u
  constructor
  · rintro rfl; exact ⟨[], rfl, by simp, rfl⟩
  · rintro ⟨ws, rfl, _, h⟩
    rw [Set.mem_singleton_iff, List.map_eq_nil_iff] at h
    subst h; rfl)

private theorem exists_da_one (S : Set A) : ∃ t, DA B d t (one S) := by
  refine exists_den_finite ((List.finite_length_eq Bool B).subset ?_)
  rintro u ⟨ws, rfl, h1, a, _, h2⟩
  obtain ⟨w, rfl, _⟩ := List.map_eq_singleton_iff.mp h2
  simpa using h1 w (by simp)

/-- Finite unions indexed by a finite type. -/
private theorem exists_da_iUnion {ι : Type} [Finite ι] {K : ι → Set (List A)}
    (h : ∀ i, ∃ t, DA B d t (K i))
    (P : Set ι) : ∃ t, DA B d t {w | ∃ i ∈ P, w ∈ K i} := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => exact ⟨_, da_empty.congr (by ext; simp)⟩
  | @insert i s _ _ ih =>
    obtain ⟨t, h1⟩ := ih
    obtain ⟨t', h2⟩ := h i
    refine ⟨_, (h2.union h1).congr ?_⟩
    ext w
    simp

private theorem DA.pow {t : List ℕ} {f : ℕ → Set (List A)} (h : DA B d t (f 1))
    (hf : ∀ n, ccat (f n) (f n) = f (n + n)) (q : ℕ) :
    DA B d (t ++ List.replicate q 7) (f (2 ^ q)) := by
  induction q with
  | zero => simpa using h
  | succ q ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    exact ih.sq.congr (by rw [hf, pow_succ, mul_two])

private theorem ccat_ex (m n : ℕ) : ccat (ex A m) (ex A n) = ex A (m + n) := by
  ext w
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    simp only [ex, Set.mem_ofPred_eq] at hu hv ⊢
    rw [List.length_append, hu, hv]
  · intro h
    simp only [ex, Set.mem_ofPred_eq] at h
    refine ⟨w.take m, w.drop m, (List.take_append_drop m w).symm, ?_, ?_⟩ <;>
      simp [ex, h]

private theorem ccat_up (m n : ℕ) : ccat (up A m) (up A n) = up A (m + n) := by
  ext w
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    simp only [up, Set.mem_ofPred_eq] at hu hv ⊢
    rw [List.length_append]; omega
  · intro h
    simp only [up, Set.mem_ofPred_eq] at h
    refine ⟨w.take m, w.drop m, (List.take_append_drop m w).symm, ?_, ?_⟩ <;>
      simp only [up, Set.mem_ofPred_eq, List.length_take, List.length_drop] <;> omega

private theorem ex_one : ex A 1 = one Set.univ := by
  ext w
  simp [ex, one, List.length_eq_one_iff]

private theorem up_one : up A 1 = one Set.univ ∪ {[]} := by
  ext w
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp [up, one]

/-- Bit strings whose length is not a multiple of `B` are denoted. -/
private theorem exists_den_ndvd (hB : 0 < B) : ∃ t, Den t {u : List Bool | ¬ B ∣ u.length} := by
  obtain ⟨t, h⟩ := exists_den_finite (List.finite_length_eq Bool B)
  obtain ⟨t', h'⟩ := exists_den_finite (L := {w : List Bool | 0 < w.length ∧ w.length < B})
    ((Set.finite_iUnion fun n : Fin B => List.finite_length_eq Bool n.1).subset fun w hw =>
      Set.mem_iUnion.mpr ⟨⟨w.length, hw.2⟩, rfl⟩)
  refine ⟨_, (h.star.cat h').congr ?_⟩
  ext u
  constructor
  · rintro ⟨_, v, rfl, ⟨l, rfl, hl⟩, h1, h2⟩ hd
    have : B ∣ l.flatten.length := by
      rw [List.length_flatten]
      exact List.dvd_sum fun n hn => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        rw [hl w hw]
    rw [List.length_append, Nat.dvd_add_right this] at hd
    exact absurd (Nat.le_of_dvd h1 hd) (by omega)
  · intro hu
    have key : ∀ n (u : List Bool), u.length = n * B →
        u ∈ starLang {w : List Bool | w.length = B} := by
      intro n
      induction n with
      | zero =>
        intro u hu
        rw [zero_mul, List.length_eq_zero_iff] at hu
        exact ⟨[], by simp [hu], by simp⟩
      | succ n ih =>
        intro u hu
        rw [Nat.succ_mul] at hu
        obtain ⟨l, h1, h2⟩ := ih (u.drop B) (by simp [hu])
        refine ⟨u.take B :: l, by rw [List.flatten_cons, ← h1, List.take_append_drop], ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | h
        · simp [hu]
        · exact h2 w h
    have h1 := Nat.div_add_mod u.length B
    have h2 := Nat.mod_lt u.length hB
    have h3 : 0 < u.length % B := Nat.pos_of_ne_zero fun h => hu (Nat.dvd_of_mod_eq_zero h)
    have h4 : u.length / B * B ≤ u.length := Nat.div_mul_le_self _ _
    refine ⟨u.take (u.length / B * B), u.drop (u.length / B * B),
      (List.take_append_drop _ u).symm, key (u.length / B) _ (by simp [h4]), ?_⟩
    simp only [Set.mem_ofPred_eq, List.length_drop]
    rw [mul_comm] at h1
    omega

private theorem flatten_inj (hB : 0 < B) {ws : List (List Bool)} (h : ∀ w ∈ ws, w.length = B) :
    ∀ {ws' : List (List Bool)}, (∀ w ∈ ws', w.length = B) →
      ws.flatten = ws'.flatten → ws = ws' := by
  induction ws with
  | nil =>
    intro ws' h' e
    cases ws' with
    | nil => rfl
    | cons w ws' =>
      have h1 := congrArg List.length e
      have h2 := h' w (by simp)
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at h1
      omega
  | cons w ws ih =>
    intro ws' h' e
    cases ws' with
    | nil =>
      have h1 := congrArg List.length e
      have h2 := h w (by simp)
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at h1
      omega
    | cons w' ws' =>
      rw [List.flatten_cons, List.flatten_cons] at e
      obtain ⟨h1, h2⟩ := List.append_inj e ((h w (by simp)).trans (h' w' (by simp)).symm)
      rw [h1, ih (fun v hv => h v (by simp [hv])) (fun v hv => h' v (by simp [hv])) h2]

/-- The bad strings together with the strings of wrong length cover everything exactly when all
words over the alphabet are bad. -/
private theorem lft_univ (hB : 0 < B) (hd : ∀ a, ∃ w : List Bool, w.length = B ∧ d w = a)
    (K : Set (List A)) :
    lft B d K ∪ {u : List Bool | ¬ B ∣ u.length} = Set.univ ↔ ∀ w, w ∈ K := by
  constructor
  · intro h w
    obtain ⟨ws, h1, h2⟩ : ∃ ws : List (List Bool), (∀ v ∈ ws, v.length = B) ∧ ws.map d = w := by
      induction w with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons a w ih =>
        obtain ⟨ws, h1, h2⟩ := ih
        obtain ⟨v, h3, h4⟩ := hd a
        exact ⟨v :: ws, by simpa [h3] using h1, by simp [h2, h4]⟩
    have hm : ws.flatten ∈ lft B d K ∪ {u : List Bool | ¬ B ∣ u.length} := h ▸ Set.mem_univ _
    rcases hm with ⟨ws', h3, h4, h5⟩ | h3
    · rwa [← h2, flatten_inj hB h1 h4 h3]
    · refine absurd ?_ h3
      rw [List.length_flatten]
      exact List.dvd_sum fun n hn => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
        rw [h1 w hw]
  · intro h
    ext u
    simp only [Set.mem_univ, iff_true]
    by_cases hu : B ∣ u.length
    · left
      obtain ⟨n, hn⟩ := hu
      obtain ⟨ws, h1, h2⟩ : ∃ ws : List (List Bool), u = ws.flatten ∧ ∀ w ∈ ws, w.length = B := by
        induction n generalizing u with
        | zero =>
          rw [mul_zero, List.length_eq_zero_iff] at hn
          exact ⟨[], by simp [hn], by simp⟩
        | succ n ih =>
          rw [Nat.mul_succ] at hn
          obtain ⟨l, h1, h2⟩ := ih (u.drop B) (by simp [hn])
          refine ⟨u.take B :: l, by rw [List.flatten_cons, ← h1, List.take_append_drop], ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | h
          · simp [hn]
          · exact h2 w h
      exact ⟨ws, h1, h2, h _⟩
    · exact Or.inr hu

end

/-- A finite nonempty type has a surjective fixed-width binary code. -/
private theorem exists_code (A : Type) [Finite A] [Nonempty A] :
    ∃ (B : ℕ) (d : List Bool → A), 0 < B ∧
    ∀ a, ∃ w : List Bool, w.length = B ∧ d w = a := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have hc : Nat.card A ≤ Nat.card (Fin (n + 1) → Bool) := by
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    exact (Nat.le_succ n).trans Nat.lt_two_pow_self.le
  have := Fintype.ofFinite A
  obtain ⟨f⟩ : Nonempty (A ↪ (Fin (n + 1) → Bool)) := by
    rw [Function.Embedding.nonempty_iff_card_le]
    simpa [Nat.card_eq_fintype_card] using hc
  refine ⟨n + 1, fun w => if h : ∃ a, List.ofFn (f a) = w then h.choose else Classical.arbitrary A,
    Nat.succ_pos n, fun a => ⟨List.ofFn (f a), by simp, ?_⟩⟩
  have h : ∃ b, List.ofFn (f b) = List.ofFn (f a) := ⟨a, rfl⟩
  simp only
  rw [dite_eq_left h]
  exact f.injective (List.ofFn_injective h.choose_spec)

/-! ### Histories of a multi-tape machine as words -/

/-- Configurations: state, tapes, heads. -/
@[ext]
private structure UC (Q T Y : Type) where
  q : Q
  tp : T → ℤ → Y
  hd : T → ℤ

/-- A letter of a history: the state and scanned symbols of its row, a mark on the first column,
and the symbol and head mark of every tape. -/
private structure Cell (Q T Y : Type) where
  q : Q
  sc : T → Y
  e : Bool
  y : T → Y
  h : T → Bool

section
variable {Q T Y : Type}

private instance instFiniteCell [Finite Q] [Finite T] [Finite Y] : Finite (Cell Q T Y) :=
  .of_injective (fun c => (c.q, c.sc, c.e, c.y, c.h)) fun a b h => by
    cases a; cases b; simp_all

/-- Scanned symbols. -/
private def UC.sc (c : UC Q T Y) : T → Y := fun t => c.tp t (c.hd t)

/-- One step. -/
private def ust [DecidableEq T] (δ : Q → (T → Y) → Q × (T → Y × SignType)) (c : UC Q T Y) :
    UC Q T Y :=
  ⟨(δ c.q c.sc).1, fun t => Function.update (c.tp t) (c.hd t) ((δ c.q c.sc).2 t).1,
    fun t => c.hd t + (((δ c.q c.sc).2 t).2 : ℤ)⟩

/-- Column `j` of the row of `c`, with tape cell `0` in column `o`. -/
private def cl (o : ℕ) (c : UC Q T Y) (j : ℕ) : Cell Q T Y :=
  ⟨c.q, c.sc, decide (j = 0), fun t => c.tp t ((j : ℤ) - o), fun t => decide (c.hd t = (j : ℤ) - o)⟩

/-- Agreement except for the scanned symbols. -/
private def weq (a b : Cell Q T Y) : Prop := a.q = b.q ∧ a.e = b.e ∧ a.y = b.y ∧ a.h = b.h

/-- The letter `d` one row below `b`, whose neighbours are `a` and `c`. -/
private def nx (δ : Q → (T → Y) → Q × (T → Y × SignType)) (a b c d : Cell Q T Y) : Prop :=
  d.q = (δ b.q b.sc).1 ∧ d.e = b.e ∧ ∀ t,
    d.y t = (if b.h t = true then ((δ b.q b.sc).2 t).1 else b.y t) ∧
    (d.h t = true ↔ (a.h t = true ∧ ((δ b.q b.sc).2 t).2 = 1) ∨
      (b.h t = true ∧ ((δ b.q b.sc).2 t).2 = 0) ∨ (c.h t = true ∧ ((δ b.q b.sc).2 t).2 = -1))

/-- The locally consistent words with first letters given by `I`. -/
private structure Vld (δ : Q → (T → Y) → Q × (T → Y × SignType)) (W : ℕ) (I : ℕ → Cell Q T Y → Prop)
    (w : List (Cell Q T Y)) : Prop where
  v1 : ∀ (i : ℕ) (a b : Cell Q T Y), w[i]? = some a → w[i + 1]? = some b → b.e = false →
    b.q = a.q ∧ b.sc = a.sc
  v2 : ∀ (i : ℕ) (a : Cell Q T Y), w[i]? = some a → ∀ t, a.h t = true → a.sc t = a.y t
  v3 : ∀ (i : ℕ) (a b c d : Cell Q T Y), w[i]? = some a → w[i + 1]? = some b → w[i + 2]? = some c →
    w[i + W + 1]? = some d → nx δ a b c d
  v4 : ∀ i ≤ W, ∀ a : Cell Q T Y, w[i]? = some a → I i a

variable [DecidableEq T] {δ : Q → (T → Y) → Q × (T → Y × SignType)} {W o : ℕ}

/-- The letters of the history. -/
private def Zc (δ : Q → (T → Y) → Q × (T → Y × SignType)) (W o : ℕ) (c₀ : UC Q T Y) (i : ℕ) :
    Cell Q T Y :=
  cl o ((ust δ)^[i / W] c₀) (i % W)

private theorem Zc_at (c₀ : UC Q T Y) (r : ℕ) {j : ℕ} (hj : j < W) :
    Zc δ W o c₀ (r * W + j) = cl o ((ust δ)^[r] c₀) j := by
  have hW : 0 < W := by omega
  unfold Zc
  rw [mul_comm, Nat.mul_add_div hW, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj,
    add_zero]

private theorem exists_at (hW : 0 < W) (i : ℕ) : ∃ r j, j < W ∧ i = r * W + j :=
  ⟨i / W, i % W, Nat.mod_lt _ hW, by rw [mul_comm]; exact (Nat.div_add_mod i W).symm⟩

private theorem Zc_nx {c₀ : UC Q T Y} (hW : 2 ≤ W)
    (hb : ∀ r t, 1 ≤ ((ust δ)^[r] c₀).hd t + o ∧ ((ust δ)^[r] c₀).hd t + o + 2 ≤ W) (i : ℕ) :
    nx δ (Zc δ W o c₀ i) (Zc δ W o c₀ (i + 1)) (Zc δ W o c₀ (i + 2)) (Zc δ W o c₀ (i + W + 1)) := by
  obtain ⟨r, j, hj, e⟩ := exists_at (W := W) (by omega) (i + 1)
  have hd : Zc δ W o c₀ (i + W + 1) = cl o ((ust δ)^[r + 1] c₀) j := by
    rw [show i + W + 1 = (r + 1) * W + j by rw [Nat.succ_mul]; omega, Zc_at _ _ hj]
  have ha : ∀ t, (Zc δ W o c₀ i).h t = decide (((ust δ)^[r] c₀).hd t = (j : ℤ) - 1 - o) := by
    intro t
    have h1 := hb r t
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := by
        cases r with
        | zero => omega
        | succ r => exact ⟨r, rfl⟩
      have h2 := hb r' t
      rw [show i = r' * W + (W - 1) by rw [Nat.succ_mul] at e; omega, Zc_at _ _ (by omega)]
      simp only [cl, decide_eq_decide]
      omega
    · rw [show i = r * W + (j - 1) by omega, Zc_at _ _ (by omega)]
      simp only [cl, decide_eq_decide]
      omega
  have hc : ∀ t, (Zc δ W o c₀ (i + 2)).h t = decide (((ust δ)^[r] c₀).hd t = (j : ℤ) + 1 - o) := by
    intro t
    have h1 := hb r t
    have h2 := hb (r + 1) t
    rcases Nat.lt_or_ge (j + 1) W with h0 | h0
    · rw [show i + 2 = r * W + (j + 1) by omega, Zc_at _ _ h0]
      simp only [cl, decide_eq_decide]
      omega
    · rw [show i + 2 = (r + 1) * W + 0 by rw [Nat.succ_mul]; omega, Zc_at _ _ (by omega)]
      simp only [cl, decide_eq_decide]
      omega
  rw [e, Zc_at _ _ hj, hd]
  refine ⟨?_, rfl, fun t => ⟨?_, ?_⟩⟩
  · rw [Function.iterate_succ_apply']; rfl
  · rw [Function.iterate_succ_apply']
    by_cases h : ((ust δ)^[r] c₀).hd t = (j : ℤ) - o
    · simp only [cl, ust, h, decide_true, ite_true, Function.update_self]
    · simp only [cl, ust, h, decide_false, Bool.false_eq_true, ite_false]
      rw [Function.update_of_ne (Ne.symm h)]
  · rw [ha, hc, Function.iterate_succ_apply']
    generalize (ust δ)^[r] c₀ = C
    simp only [cl, decide_eq_true_eq]
    simp only [ust]
    generalize ((δ C.q C.sc).2 t).2 = m
    rcases m with _ | _ | _
    · simp
    · simp
      omega
    · simp
      omega

private theorem vld_eq {c₀ : UC Q T Y} (hW : 2 ≤ W)
    (hb : ∀ r t, 1 ≤ ((ust δ)^[r] c₀).hd t + o ∧ ((ust δ)^[r] c₀).hd t + o + 2 ≤ W)
    {I : ℕ → Cell Q T Y → Prop} (hI : ∀ i ≤ W, ∀ a, I i a → weq a (Zc δ W o c₀ i))
    {w : List (Cell Q T Y)} (h : Vld δ W I w) (i : ℕ) :
    ∀ a, w[i]? = some a → weq a (Zc δ W o c₀ i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro d hd
    rcases Nat.lt_or_ge W i with hi | hi
    swap
    · exact hI i hi d (h.v4 i hi d hd)
    have hlen : i < w.length := (List.getElem?_eq_some_iff.mp hd).1
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + W + 1 := ⟨i - W - 1, by omega⟩
    have get : ∀ j, j < i₀ + W + 1 → ∃ a, w[j]? = some a ∧ weq a (Zc δ W o c₀ j) := by
      intro j hj
      have : w[j]? = some w[j] := List.getElem?_eq_getElem (by omega)
      exact ⟨_, this, ih j hj _ this⟩
    obtain ⟨a, ha, ea⟩ := get i₀ (by omega)
    obtain ⟨b, hb', eb⟩ := get (i₀ + 1) (by omega)
    obtain ⟨c, hc, ec⟩ := get (i₀ + 2) (by omega)
    obtain ⟨r, j, hj, e⟩ := exists_at (W := W) (by omega) (i₀ + 1)
    have row : ∀ j, j < W → r * W + j < i₀ + W + 1 := fun j' hj' => by omega
    -- all scanned symbols in row `r` agree
    have same : ∀ j', j' < W → ∀ a a', w[r * W + 0]? = some a → w[r * W + j']? = some a' →
        a'.sc = a.sc := by
      intro j'
      induction j' with
      | zero => intro _ a a' h1 h2; rw [h1] at h2; rw [Option.some.inj h2]
      | succ j' ih' =>
        intro hj' a a' h1 h2
        obtain ⟨a'', h3, _⟩ := get _ (row j' (by omega))
        obtain ⟨_, h4, e4⟩ := get _ (row (j' + 1) hj')
        rw [h2, Option.some.injEq] at h4
        subst h4
        refine (h.v1 _ _ _ h3 h2 ?_).2.trans (ih' (by omega) a a'' h1 h3)
        rw [e4.2.1, Zc_at _ _ hj']
        simp [cl]
    have hsc : b.sc = (Zc δ W o c₀ (i₀ + 1)).sc := by
      rw [e, Zc_at _ _ hj]
      funext t
      obtain ⟨a₀, h0, _⟩ := get _ (row 0 (by omega))
      have hbt := hb r t
      obtain ⟨j', hj'⟩ : ∃ j' : ℕ, (j' : ℤ) = ((ust δ)^[r] c₀).hd t + o :=
        ⟨(((ust δ)^[r] c₀).hd t + o).toNat, by omega⟩
      obtain ⟨a₁, h1, e1⟩ := get _ (row j' (by omega))
      rw [Zc_at _ _ (by omega)] at e1
      have h2 : a₁.h t = true := by
        rw [e1.2.2.2]
        simp only [cl, decide_eq_true_eq]
        omega
      rw [same j hj a₀ b h0 (by rw [← e]; exact hb'), ← same j' (by omega) a₀ a₁ h0 h1,
        h.v2 _ _ h1 t h2, e1.2.2.1]
      simp only [cl, UC.sc]
      congr 1
      omega
    have n1 := h.v3 i₀ a b c d ha hb' hc hd
    have n2 := Zc_nx (δ := δ) hW hb i₀
    unfold nx at n1 n2
    rw [eb.1, hsc, eb.2.1] at n1
    refine ⟨n1.1.trans n2.1.symm, n1.2.1.trans n2.2.1.symm, funext fun t => ?_, funext fun t => ?_⟩
    · rw [(n1.2.2 t).1, (n2.2.2 t).1, eb.2.2.1, eb.2.2.2]
    · rw [Bool.eq_iff_iff, (n1.2.2 t).2, (n2.2.2 t).2, ea.2.2.2, eb.2.2.2, ec.2.2.2]

/-- Some locally consistent word shows a state of `R` exactly when the machine reaches `R`. -/
private theorem vld_iff {c₀ : UC Q T Y} (hW : 2 ≤ W)
    (hb : ∀ r t, 1 ≤ ((ust δ)^[r] c₀).hd t + o ∧ ((ust δ)^[r] c₀).hd t + o + 2 ≤ W)
    {I : ℕ → Cell Q T Y → Prop} (hI : ∀ i ≤ W, ∀ a, I i a → weq a (Zc δ W o c₀ i))
    (hI' : ∀ i ≤ W, I i (Zc δ W o c₀ i)) (R : Set Q) :
    (∃ w : List (Cell Q T Y), Vld δ W I w ∧ ∃ a ∈ w, a.q ∈ R) ↔ ∃ r, ((ust δ)^[r] c₀).q ∈ R := by
  constructor
  · rintro ⟨w, h, a, ha, hR⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have := vld_eq hW hb hI h i _ (List.getElem?_eq_getElem hi)
    exact ⟨i / W, by rw [this.1] at hR; exact hR⟩
  · rintro ⟨r, hR⟩
    have get : ∀ i a, ((List.range (r * W + 1)).map (Zc δ W o c₀))[i]? = some a →
        a = Zc δ W o c₀ i := by
      intro i a h
      rw [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨j, h1, rfl⟩ := h
      rw [List.getElem?_eq_some_iff] at h1
      obtain ⟨_, h2⟩ := h1
      rw [List.getElem_range] at h2
      rw [h2]
    refine ⟨(List.range (r * W + 1)).map (Zc δ W o c₀), ⟨?_, ?_, ?_, ?_⟩,
      Zc δ W o c₀ (r * W + 0), List.mem_map_of_mem (by simp), ?_⟩
    · intro i a b ha hb' he
      rw [get _ _ ha, get _ _ hb'] at *
      obtain ⟨r', j, hj, e⟩ := exists_at (W := W) (by omega) (i + 1)
      rw [e, Zc_at _ _ hj] at he ⊢
      have h0 : j ≠ 0 := by simpa [cl] using he
      rw [show i = r' * W + (j - 1) by omega, Zc_at _ _ (by omega)]
      exact ⟨rfl, rfl⟩
    · intro i a ha t h
      rw [get _ _ ha] at h ⊢
      have h1 := of_decide_eq_true h
      simp only [Zc, cl, UC.sc] at h1 ⊢
      rw [h1]
    · intro i a b c d ha hb' hc hd
      rw [get _ _ ha, get _ _ hb', get _ _ hc, get _ _ hd]
      exact Zc_nx hW hb i
    · intro i hi a ha
      rw [get _ _ ha]
      exact hI' i hi
    · rw [Zc_at _ _ (by omega)]
      exact hR

end

/-! ### Token lists written in polynomial time -/

/-- The token list `t x` is written in polynomial time. -/
private def PT (t : List Bool → List ℕ) : Prop :=
  MetaMathlibExt.ComplexityTheory.IsPolyTime fun x =>
    MetaMathlibExt.BitstringEncoding.bitEncode (t x)

private theorem PT.const (t : List ℕ) : PT fun _ => t :=
  MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _

private theorem PT.append {t t' : List Bool → List ℕ} (h : PT t) (h' : PT t') :
    PT fun x => t x ++ t' x := by
  unfold PT at *
  simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_append]
  exact Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend h h'

private theorem poly_flatMap (f : Bool → List Bool) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime fun x : List Bool => x.flatMap f := by
  have h := Cslib.Complexity.PolynomialEncoding.StreamScan.polyScan
    (fun (_ : Unit) b => ((), f b)) (fun _ => []) ()
  rwa [funext (Cslib.Complexity.PolynomialEncoding.ZipXor.scan_const_eq_flatMap f)] at h

private theorem PT.flatMap (f : Bool → List ℕ) : PT fun x => x.flatMap f := by
  unfold PT
  simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_flatMap]
  exact poly_flatMap _

private theorem PT.rep (p : Polynomial ℕ) (a : ℕ) :
    PT fun x => List.replicate (p.eval x.length) a := by
  have h := MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize p)
    (poly_flatMap fun _ => MetaMathlibExt.BitstringEncoding.bitEncode [a])
  unfold PT
  convert h using 2 with x
  simp only [Function.comp_apply]
  induction p.eval x.length with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, ← ih,
      ← Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_append]
    rfl

/-! ### Languages depending on the input -/

section
variable {A : Type} {B : ℕ} {d : List Bool → A}

/-- The languages `K x` have denotations written in polynomial time. -/
private def FD (B : ℕ) (d : List Bool → A) (K : List Bool → Set (List A)) : Prop :=
  ∃ t, PT t ∧ ∀ x, DA B d (t x) (K x)

private theorem FD.const {K : Set (List A)} (h : ∃ t, DA B d t K) : FD B d fun _ => K := by
  obtain ⟨t, h⟩ := h
  exact ⟨fun _ => t, .const t, fun _ => h⟩

private theorem FD.congr {K K' : List Bool → Set (List A)} (h : FD B d K) (e : ∀ x, K x = K' x) :
    FD B d K' := (funext e : K = K') ▸ h

private theorem FD.cat {K K' : List Bool → Set (List A)} (h : FD B d K) (h' : FD B d K') :
    FD B d fun x => ccat (K x) (K' x) := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨t', h1', h2'⟩ := h'
  exact ⟨_, (h1.append h1').append (.const [4]), fun x => (h2 x).cat (h2' x)⟩

private theorem FD.union {K K' : List Bool → Set (List A)} (h : FD B d K) (h' : FD B d K') :
    FD B d fun x => K x ∪ K' x := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨t', h1', h2'⟩ := h'
  exact ⟨_, (h1.append h1').append (.const [5]), fun x => (h2 x).union (h2' x)⟩

private theorem FD.iUnion {ι : Type} [Finite ι] {K : ι → List Bool → Set (List A)}
    (h : ∀ i, FD B d (K i)) : FD B d fun x => {w | ∃ i, w ∈ K i x} := by
  have key : ∀ P : Set ι, FD B d fun x => {w | ∃ i ∈ P, w ∈ K i x} := by
    intro P
    induction P, P.toFinite using Set.Finite.induction_on with
    | empty => exact (FD.const (K := ∅) ⟨_, da_empty⟩).congr fun x => by ext w; simp
    | @insert i s _ _ ih =>
      refine ((h i).union ih).congr fun x => ?_
      ext w
      simp
  exact (key Set.univ).congr fun x => by ext w; simp

private theorem FD.one (S : Set A) : FD B d fun _ => one S := .const (exists_da_one S)

private theorem FD.al (S : Set A) : FD B d fun _ => al S := by
  obtain ⟨t, h⟩ := exists_da_one (B := B) (d := d) S
  exact .const ⟨_, h.star⟩

private theorem FD.ex_pow (p : Polynomial ℕ) : FD B d fun x => ex A (2 ^ p.eval x.length) := by
  obtain ⟨t, h⟩ := exists_da_one (B := B) (d := d) Set.univ
  exact ⟨_, (PT.const t).append (.rep p 7), fun x =>
    DA.pow (f := ex A) (h.congr ex_one.symm) (fun n => ccat_ex n n) _⟩

private theorem FD.up_pow (p : Polynomial ℕ) : FD B d fun x => up A (2 ^ p.eval x.length) := by
  obtain ⟨t, h⟩ := exists_da_one (B := B) (d := d) Set.univ
  exact ⟨_, (PT.const (t ++ [1] ++ [5])).append (.rep p 7), fun x =>
    DA.pow (f := up A) ((h.union da_eps).congr up_one.symm) (fun n => ccat_up n n) _⟩

private theorem FD.ex_len : FD B d fun x => ex A x.length := by
  obtain ⟨t, h⟩ := exists_da_one (B := B) (d := d) Set.univ
  refine ⟨fun x => [1] ++ x.flatMap fun _ => t ++ [4], (PT.const _).append (.flatMap _),
    fun x => ?_⟩
  induction x using List.reverseRecOn with
  | nil => simpa [ex, List.length_eq_zero_iff] using (da_eps (A := A) (B := B) (d := d))
  | append_singleton x b ih =>
    have := (ih.cat (h.congr ex_one.symm)).congr (ccat_ex _ _)
    simpa [List.flatMap_append, List.append_assoc] using this

private theorem FD.ex_const (n : ℕ) : FD B d fun _ => ex A n := by
  induction n with
  | zero => exact .const ⟨_, da_eps.congr (by ext w; simp [ex, List.length_eq_zero_iff])⟩
  | succ n ih =>
    exact (ih.cat (.one Set.univ)).congr fun _ => by rw [← ex_one, ccat_ex]

/-- Words that disagree with the letters prescribed by the input. -/
private def mism (X : Bool → Set A) (x : List Bool) : Set (List A) :=
  {w | ∃ (i : ℕ) (b : Bool) (a : A), x[i]? = some b ∧ w[i]? = some a ∧ a ∉ X b}

private theorem FD.mism (X : Bool → Set A) : FD B d (Squaring.mism X) := by
  obtain ⟨t, h⟩ := exists_da_one (B := B) (d := d) Set.univ
  obtain ⟨u, hu⟩ := (FD.cat (B := B) (d := d) (.one (X true)ᶜ) (.al Set.univ))
  obtain ⟨u', hu'⟩ := (FD.cat (B := B) (d := d) (.one (X false)ᶜ) (.al Set.univ))
  let g : Bool → List ℕ := fun b => if b then u [] else u' []
  have hg : ∀ b, DA B d (g b) (ccat (Squaring.one (X b)ᶜ) (Squaring.al Set.univ)) := by
    intro b
    cases b
    exacts [hu'.2 [], hu.2 []]
  refine ⟨fun x => (x.flatMap fun b => g b ++ t) ++ [0] ++ x.flatMap fun _ => [4, 5],
    ((PT.flatMap _).append (.const _)).append (.flatMap _), fun x => ?_⟩
  have comm : ∀ x : List Bool, (x.flatMap fun _ => [4, 5]) ++ [4, 5] =
      [4, 5] ++ x.flatMap fun _ => [4, 5] := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => simp only [List.flatMap_cons, List.append_assoc, ih]
  induction x with
  | nil => exact da_empty.congr (by ext w; simp [Squaring.mism])
  | cons b x ih =>
    have e : ((b :: x).flatMap fun b => g b ++ t) ++ [0] ++ ((b :: x).flatMap fun _ => [4, 5]) =
        g b ++ (t ++ ((x.flatMap fun b => g b ++ t) ++ [0] ++ x.flatMap fun _ => [4, 5]) ++ [4])
          ++ [5] := by
      have := comm x
      simp only [List.flatMap_cons, List.append_assoc] at this ⊢
      rw [← this]
      simp
    beta_reduce
    rw [e]
    refine ((hg b).union (h.cat ih)).congr ?_
    ext w
    constructor
    · rintro (⟨_, v, rfl, ⟨a, ha, rfl⟩, _⟩ | ⟨_, v, rfl, ⟨a, _, rfl⟩, i, b', a', h1, h2, h3⟩)
      · exact ⟨0, b, a, rfl, rfl, ha⟩
      · exact ⟨i + 1, b', a', by simpa using h1, by simpa using h2, h3⟩
    · rintro ⟨i, b', a, h1, h2, h3⟩
      cases w with
      | nil => simp at h2
      | cons c w =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1 h2
          exact Or.inl ⟨[c], w, rfl, ⟨c, h3, rfl⟩, fun _ _ => Set.mem_univ _⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at h1 h2
          exact Or.inr ⟨[c], w, rfl, ⟨c, Set.mem_univ _, rfl⟩, i, b', a, h1, h2, h3⟩

/-! ### Membership in the composed languages -/

private theorem mem_ccat_ex {n : ℕ} {K : Set (List A)} {w : List A} :
    w ∈ ccat (ex A n) K ↔ n ≤ w.length ∧ w.drop n ∈ K := by
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    simp only [ex, Set.mem_ofPred_eq] at hu
    subst hu
    simpa using hv
  · rintro ⟨h, h'⟩
    exact ⟨w.take n, w.drop n, (List.take_append_drop n w).symm, by simp [ex, h], h'⟩

private theorem mem_ccat_up {n : ℕ} {K : Set (List A)} {w : List A} :
    w ∈ ccat (up A n) K ↔ ∃ i ≤ n, i ≤ w.length ∧ w.drop i ∈ K := by
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨u.length, hu, by simp, by simpa using hv⟩
  · rintro ⟨i, h1, h2, h'⟩
    exact ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, by simp [up, h1], h'⟩

private theorem mem_ccat_al {K : Set (List A)} {w : List A} :
    w ∈ ccat (al Set.univ) K ↔ ∃ i ≤ w.length, w.drop i ∈ K := by
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact ⟨u.length, by simp, by simpa using hv⟩
  · rintro ⟨i, h1, h'⟩
    exact ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, fun _ _ => Set.mem_univ _, h'⟩

private theorem mem_ccat_one {S : Set A} {K : Set (List A)} {w : List A} :
    w ∈ ccat (one S) K ↔ ∃ a v, w = a :: v ∧ a ∈ S ∧ v ∈ K := by
  constructor
  · rintro ⟨_, v, rfl, ⟨a, ha, rfl⟩, hv⟩; exact ⟨a, v, rfl, ha, hv⟩
  · rintro ⟨a, v, rfl, ha, hv⟩; exact ⟨[a], v, rfl, ⟨a, ha, rfl⟩, hv⟩

private theorem drop_eq_cons {w : List A} {i : ℕ} {a : A} :
    (∃ v, w.drop i = a :: v) ↔ w[i]? = some a := by
  rw [← List.head?_drop]
  cases w.drop i <;> simp

private theorem mem_drop_one {S : Set A} {w : List A} {i : ℕ} :
    w.drop i ∈ ccat (one S) (al Set.univ) ↔ ∃ a, w[i]? = some a ∧ a ∈ S := by
  rw [mem_ccat_one]
  constructor
  · rintro ⟨a, v, h, ha, _⟩; exact ⟨a, drop_eq_cons.mp ⟨v, h⟩, ha⟩
  · rintro ⟨a, h, ha⟩
    obtain ⟨v, hv⟩ := drop_eq_cons.mpr h
    exact ⟨a, v, hv, ha, fun _ _ => Set.mem_univ _⟩

/-- A letter of `S` at position `n`. -/
private theorem mem_at {S : Set A} {n : ℕ} {w : List A} :
    w ∈ ccat (ex A n) (ccat (one S) (al Set.univ)) ↔ ∃ a, w[n]? = some a ∧ a ∈ S := by
  rw [mem_ccat_ex, mem_drop_one]
  constructor
  · exact fun h => h.2
  · rintro ⟨a, h, ha⟩
    exact ⟨(List.getElem?_eq_some_iff.mp h).1.le, a, h, ha⟩

/-- A letter of `S` at a position from `n` to `n + m`. -/
private theorem mem_range {S : Set A} {n m : ℕ} {w : List A} :
    w ∈ ccat (ex A n) (ccat (up A m) (ccat (one S) (al Set.univ))) ↔
      ∃ (i : ℕ) (a : A), n ≤ i ∧ i ≤ n + m ∧ w[i]? = some a ∧ a ∈ S := by
  rw [mem_ccat_ex, mem_ccat_up]
  constructor
  · rintro ⟨_, i, h1, _, h2⟩
    rw [List.drop_drop, mem_drop_one] at h2
    obtain ⟨a, h3, h4⟩ := h2
    exact ⟨n + i, a, by omega, by omega, h3, h4⟩
  · rintro ⟨i, a, h1, h2, h3, h4⟩
    have := (List.getElem?_eq_some_iff.mp h3).1
    refine ⟨by omega, i - n, by omega, by rw [List.length_drop]; omega, ?_⟩
    rw [List.drop_drop, mem_drop_one, show n + (i - n) = i by omega]
    exact ⟨a, h3, h4⟩

/-- A letter of `S` somewhere. -/
private theorem mem_some {S : Set A} {w : List A} :
    w ∈ ccat (al Set.univ) (ccat (one S) (al Set.univ)) ↔
      ∃ (i : ℕ) (a : A), w[i]? = some a ∧ a ∈ S := by
  rw [mem_ccat_al]
  constructor
  · rintro ⟨i, _, h⟩; exact ⟨i, mem_drop_one.mp h⟩
  · rintro ⟨i, a, h, ha⟩
    exact ⟨i, (List.getElem?_eq_some_iff.mp h).1.le, mem_drop_one.mpr ⟨a, h, ha⟩⟩

private theorem mem_two {a : A} {S : Set A} {w : List A} :
    w ∈ ccat (al Set.univ) (ccat (one {a}) (ccat (one S) (al Set.univ))) ↔
      ∃ (i : ℕ) (b : A), w[i]? = some a ∧ w[i + 1]? = some b ∧ b ∈ S := by
  rw [mem_ccat_al]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨a', v, h1, rfl, h2⟩ := mem_ccat_one.mp h
    have h3 : v = w.drop (i + 1) := by rw [← List.drop_drop, h1]; rfl
    rw [h3, mem_drop_one] at h2
    obtain ⟨b, h4, h5⟩ := h2
    exact ⟨i, b, drop_eq_cons.mp ⟨v, h1⟩, h4, h5⟩
  · rintro ⟨i, b, h1, h2, h3⟩
    obtain ⟨v, hv⟩ := drop_eq_cons.mpr h1
    have h4 : v = w.drop (i + 1) := by rw [← List.drop_drop, hv]; rfl
    refine ⟨i, (List.getElem?_eq_some_iff.mp h1).1.le, mem_ccat_one.mpr ⟨a, v, hv, rfl, ?_⟩⟩
    rw [h4]
    exact mem_drop_one.mpr ⟨b, h2, h3⟩

private theorem mem_four {a b c : A} {S : Set A} {m : ℕ} {w : List A} :
    w ∈ ccat (al Set.univ) (ccat (one {a}) (ccat (one {b}) (ccat (one {c}) (ccat (ex A m)
        (ccat (one S) (al Set.univ)))))) ↔
      ∃ (i : ℕ) (d : A), w[i]? = some a ∧ w[i + 1]? = some b ∧ w[i + 2]? = some c ∧
        w[i + (m + 2) + 1]? = some d ∧ d ∈ S := by
  rw [mem_ccat_al]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨_, v, h1, rfl, h⟩ := mem_ccat_one.mp h
    have e1 : v = w.drop (i + 1) := by rw [← List.drop_drop, h1]; rfl
    subst e1
    obtain ⟨_, v, h2, rfl, h⟩ := mem_ccat_one.mp h
    have e2 : v = w.drop (i + 2) := by
      rw [show i + 2 = (i + 1) + 1 from rfl, ← List.drop_drop, h2]; rfl
    subst e2
    obtain ⟨_, v, h3, rfl, h⟩ := mem_ccat_one.mp h
    have e3 : v = w.drop (i + 3) := by
      rw [show i + 3 = (i + 2) + 1 from rfl, ← List.drop_drop, h3]; rfl
    subst e3
    rw [mem_ccat_ex, List.drop_drop, mem_drop_one] at h
    obtain ⟨_, d, h4, h5⟩ := h
    exact ⟨i, d, drop_eq_cons.mp ⟨_, h1⟩, drop_eq_cons.mp ⟨_, h2⟩, drop_eq_cons.mp ⟨_, h3⟩,
      by rw [← h4]; congr 1; omega, h5⟩
  · rintro ⟨i, d, h1, h2, h3, h4, h5⟩
    obtain ⟨v, h1'⟩ := drop_eq_cons.mpr h1
    have e1 : v = w.drop (i + 1) := by rw [← List.drop_drop, h1']; rfl
    subst e1
    obtain ⟨v, h2'⟩ := drop_eq_cons.mpr h2
    have e2 : v = w.drop (i + 2) := by
      rw [show i + 2 = (i + 1) + 1 from rfl, ← List.drop_drop, h2']; rfl
    subst e2
    obtain ⟨v, h3'⟩ := drop_eq_cons.mpr h3
    have e3 : v = w.drop (i + 3) := by
      rw [show i + 3 = (i + 2) + 1 from rfl, ← List.drop_drop, h3']; rfl
    subst e3
    have hl := (List.getElem?_eq_some_iff.mp h4).1
    refine ⟨i, by omega, mem_ccat_one.mpr ⟨a, _, h1', rfl, mem_ccat_one.mpr ⟨b, _, h2', rfl,
      mem_ccat_one.mpr ⟨c, _, h3', rfl, ?_⟩⟩⟩⟩
    rw [mem_ccat_ex, List.drop_drop, mem_drop_one]
    exact ⟨by rw [List.length_drop]; omega, d, by rw [← h4]; congr 1; omega, h5⟩

end

section

open Turing Cslib.Turing.MultiTapeTM

/-! ### Multi-tape machines as history machines -/

section
variable {k : ℕ} {S : Type}

/-- States: a starting state, then the machine state (`none` when halted) and the last output. -/
private abbrev QQ (S : Type) := Option (Option S × Option Bool)

/-- Tapes: the input tape and the work tapes. -/
private abbrev TT (k : ℕ) := Option (Fin k)

/-- Symbols: a left end marker, or an optional bit. -/
private abbrev YY := Option (Option Bool)

/-- Moves of the input head stop at both ends. -/
private def clamp (s : YY) (m : SignType) : SignType :=
  if (s = none ∧ m = -1) ∨ (s = some none ∧ m = 1) then 0 else m

/-- The transition function; the first step only moves the input head to cell `1`. -/
private noncomputable def dl (tm : MultiTapeTM k Bool S) :
    QQ S → (TT k → YY) → QQ S × (TT k → YY × SignType)
  | none, s => (some (some tm.q₀, none), fun t => (s t, if t = none then 1 else 0))
  | some (none, o), s => (some (none, o), fun t => (s t, 0))
  | some (some q, o), s =>
    (some ((tm.tr q (s none).join fun i => (s (some i)).join).state,
      (tm.tr q (s none).join fun i => (s (some i)).join).output.or o), fun t => match t with
        | none => (s none, clamp (s none)
            (tm.tr q (s none).join fun i => (s (some i)).join).inputTape)
        | some i => (((tm.tr q (s none).join fun i => (s (some i)).join).workTapes i).1.elim
            (s (some i)) some, ((tm.tr q (s none).join fun i => (s (some i)).join).workTapes i).2))

/-- The input tape with a left end marker. -/
private def inp (x : List Bool) : ℤ → YY := fun p => if p ≤ 0 then none else some x[p.toNat - 1]?

/-- A configuration of the machine as a configuration of the history machine. -/
private def emb {x : List Bool} (c : Cfg k Bool S x) : UC (QQ S) (TT k) YY :=
  ⟨some (c.state, c.output.getLast?), fun t => match t with
    | none => inp x
    | some i => fun z => some (c.workTapes i z), fun t => match t with
    | none => ((c.inputPos : ℕ) : ℤ)
    | some i => c.workTapePos i⟩

/-- The start configuration. -/
private def ci (S : Type) (k : ℕ) (x : List Bool) : UC (QQ S) (TT k) YY :=
  ⟨none, fun t => match t with
    | none => inp x
    | some _ => fun _ => some none, fun _ => 0⟩

private theorem ust_ci (tm : MultiTapeTM k Bool S) (x : List Bool) :
    ust (dl tm) (ci S k x) = emb (tm.initCfg x) := by
  refine UC.ext rfl (funext fun t => ?_) (funext fun t => ?_)
  · have h : (ust (dl tm) (ci S k x)).tp t = (ci S k x).tp t := Function.update_eq_self _ _
    rw [h]
    cases t <;> rfl
  · cases t with
    | none => simp [ust, ci, dl, emb]
    | some i => simp [ust, ci, dl, emb]

private theorem inp_symbol {x : List Bool} (c : Cfg k Bool S x) :
    (inp x ((c.inputPos : ℕ) : ℤ)).join = c.inputSymbol := by
  have hlt := c.inputPos.isLt
  unfold inp
  split_ifs with h
  · rw [inputSymbol_eq_none_of_boundary (Or.inl (by omega))]; rfl
  · rcases Nat.lt_or_ge (c.inputPos : ℕ) (x.length + 1) with h1 | h1
    · rw [inputSymbolInner ((c.inputPos : ℕ) - 1) (by omega) (by omega)]
      rw [Int.toNat_natCast, List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [inputSymbol_eq_none_of_boundary (Or.inr (by omega)), Int.toNat_natCast,
        List.getElem?_eq_none (by omega)]
      rfl

private theorem inp_move {x : List Bool} (c : Cfg k Bool S x) (m : SignType) :
    ((c.inputPos : ℕ) : ℤ) + (clamp (inp x ((c.inputPos : ℕ) : ℤ)) m : ℤ) =
      ((moveInputPos c.inputPos m : ℕ) : ℤ) := by
  have hlt := c.inputPos.isLt
  rw [val_moveInputPos_eq]
  have e1 : inp x ((c.inputPos : ℕ) : ℤ) = none ↔ (c.inputPos : ℕ) = 0 := by
    unfold inp
    split_ifs with h
    · simp only [true_iff]; omega
    · simp only [false_iff]; omega
  have e2 : inp x ((c.inputPos : ℕ) : ℤ) = some none ↔ (c.inputPos : ℕ) = x.length + 1 := by
    unfold inp
    split_ifs with h
    · simp only [false_iff]; omega
    · rw [Int.toNat_natCast, Option.some.injEq, List.getElem?_eq_none_iff]; omega
  unfold clamp
  simp only [e1, e2]
  rcases m with _ | _ | _
  · simp; omega
  · by_cases h : (c.inputPos : ℕ) = 0
    · simp [h]; omega
    · simp [h]; omega
  · by_cases h : (c.inputPos : ℕ) = x.length + 1
    · simp [h]
    · simp [h]; omega

private theorem ust_emb (tm : MultiTapeTM k Bool S) {x : List Bool} (c : Cfg k Bool S x) :
    ust (dl tm) (emb c) = emb (tm.step c) := by
  cases hc : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt hc]
    have hq : (emb c).q = some (none, c.output.getLast?) := by simp [emb, hc]
    refine UC.ext ?_ (funext fun t => ?_) (funext fun t => ?_)
    · simp only [ust]; rw [hq]; rfl
    · simp only [ust]
      rw [hq]
      exact Function.update_eq_self _ _
    · simp only [ust]
      rw [hq]
      simp [dl]
  | some q =>
    rw [MultiTapeTM.step_of_state hc]
    have hq : (emb c).q = some (some q, c.output.getLast?) := by simp [emb, hc]
    have h1 : ((emb c).sc none).join = c.inputSymbol := inp_symbol c
    have h2 : (fun i => ((emb c).sc (some i)).join) = c.workTapeSymbols := rfl
    refine UC.ext ?_ (funext fun t => ?_) (funext fun t => ?_)
    · simp only [ust]
      rw [hq]
      simp only [dl, h1, h2]
      simp only [emb, Action.apply]
      cases (tm.tr q c.inputSymbol c.workTapeSymbols).output with
      | none => simp
      | some b => simp
    · simp only [ust]
      rw [hq]
      simp only [dl, h1, h2]
      cases t with
      | none => exact Function.update_eq_self _ _
      | some i =>
        simp only [emb, Action.apply]
        cases ((tm.tr q c.inputSymbol c.workTapeSymbols).workTapes i).1 with
        | none => exact Function.update_eq_self _ _
        | some s =>
          funext z
          by_cases hz : z = c.workTapePos i
          · subst hz; simp
          · simp [hz]
    · simp only [ust]
      rw [hq]
      simp only [dl, h1, h2]
      cases t with
      | none => exact inp_move c _
      | some i => rfl

private theorem iter_ust (tm : MultiTapeTM k Bool S) (x : List Bool) (r : ℕ) :
    (ust (dl tm))^[r + 1] (ci S k x) = emb (tm.runFrom (tm.initCfg x) r) := by
  induction r with
  | zero => exact ust_ci tm x
  | succ r ih => rw [Function.iterate_succ_apply', ih, ust_emb, MultiTapeTM.runFrom_succ]

/-- The machine rejects exactly when the history machine reaches the rejecting state. -/
private theorem reach_reject {tm : MultiTapeTM k Bool S} {x : List Bool} {b : Bool}
    (h : tm.Computes x [b]) :
    (∃ r, ((ust (dl tm))^[r] (ci S k x)).q ∈ ({some (none, some false)} : Set (QQ S))) ↔
      b = false := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero => exact absurd hr (by simp [ci])
    | succ r =>
      rw [iter_ust] at hr
      simp only [emb, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hr
      have := computes_unique h ⟨r, hr.1, rfl⟩
      rw [← this] at hr
      simpa using hr.2
  · rintro rfl
    obtain ⟨u, h1, h2⟩ := h
    refine ⟨u + 1, ?_⟩
    rw [iter_ust]
    simp only [emb, h2, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq]
    exact ⟨h1, rfl⟩

/-- Head bounds from the space bound. -/
private theorem head_bounds {tm : MultiTapeTM k Bool S} {x : List Bool} {s : ℕ}
    (h : tm.RunsInSpace x s)
    (r : ℕ) (t : TT k) : -(s : ℤ) ≤ ((ust (dl tm))^[r] (ci S k x)).hd t ∧
      ((ust (dl tm))^[r] (ci S k x)).hd t ≤ max s (x.length + 1) := by
  cases r with
  | zero => simp only [Function.iterate_zero, id, ci]; omega
  | succ r =>
    rw [iter_ust]
    cases t with
    | none =>
      have := (tm.runFrom (tm.initCfg x) r).inputPos.isLt
      simp only [emb]
      omega
    | some i =>
      have h1 := MultiTapeNTM.RunPath.inWindow_of_space_le
        (p := (MultiTapeNTM.ComputationPath.ofDeterministic tm x r).toRunPath) (fun _ => rfl)
        (h (MultiTapeNTM.ComputationPath.ofDeterministic tm x r)) (tm.runFrom (tm.initCfg x) r)
        ⟨Fin.last _, MultiTapeTM.computationPath_last_eq_runFrom _⟩ i
      rw [mem_window] at h1
      simp only [emb]
      omega

end

end

/-! ### The bad histories, described in polynomial time -/

section
variable {Q T Y : Type} [Finite Q] [Finite T] [Finite Y] {B : ℕ} {d : List Bool → Cell Q T Y}

/-- The prescribed first letters: a first column, `N + 1` letters `cL`, a letter `cO`, the letters
of the input, `N + 1` letters `cB`, and a letter of `SW`. -/
private structure Ist (cE cL cO cB : Cell Q T Y) (cX : Bool → Cell Q T Y) (SW : Set (Cell Q T Y))
    (N : ℕ)
    (x : List Bool) (i : ℕ) (a : Cell Q T Y) : Prop where
  i0 : i = 0 → a = cE
  i1 : 1 ≤ i → i ≤ 1 + N → a = cL
  i2 : i = N + 2 → a = cO
  i3 : ∀ j b, x[j]? = some b → i = N + 3 + j → a = cX b
  i4 : N + 3 + x.length ≤ i → i ≤ N + 3 + x.length + N → a = cB
  i5 : i = N + N + x.length + 4 → a ∈ SW

/-- The words that are not consistent histories showing a state of `R`. -/
private def Bad (δ : Q → (T → Y) → Q × (T → Y × SignType)) (cE cL cO cB : Cell Q T Y)
    (cX : Bool → Cell Q T Y) (SW : Set (Cell Q T Y)) (R : Set Q) (N : ℕ) (x : List Bool) :
    Set (List (Cell Q T Y)) :=
  {w | ¬ (Vld δ (N + N + x.length + 4) (Ist cE cL cO cB cX SW N x) w ∧ ∃ a ∈ w, a.q ∈ R)}

private theorem fd_bad (δ : Q → (T → Y) → Q × (T → Y × SignType)) (cE cL cO cB : Cell Q T Y)
    (cX : Bool → Cell Q T Y) (SW : Set (Cell Q T Y)) (R : Set Q) (p : Polynomial ℕ) :
    FD B d fun x => Bad δ cE cL cO cB cX SW R (2 ^ p.eval x.length) x := by
  have hN := FD.ex_pow (B := B) (d := d) p
  have hU := FD.up_pow (B := B) (d := d) p
  have hn := FD.ex_len (B := B) (d := d)
  have hc := fun n => FD.ex_const (B := B) (d := d) n
  have ha : FD B d fun _ => al (Set.univ : Set (Cell Q T Y)) := .al _
  have h1 := FD.iUnion (B := B) (d := d) fun a : Cell Q T Y => ha.cat ((FD.one {a}).cat
    ((FD.one {b | b.e = false ∧ ¬ (b.q = a.q ∧ b.sc = a.sc)}).cat ha))
  have h2 : FD B d _ :=
    ha.cat ((FD.one {a : Cell Q T Y | ∃ t, a.h t = true ∧ a.sc t ≠ a.y t}).cat ha)
  have h3 := FD.iUnion (B := B) (d := d) fun z : Cell Q T Y × Cell Q T Y × Cell Q T Y =>
    ha.cat ((FD.one {z.1}).cat ((FD.one {z.2.1}).cat ((FD.one {z.2.2}).cat
      ((((hN.cat hN).cat hn).cat (hc 2)).cat ((FD.one {d | ¬ nx δ z.1 z.2.1 z.2.2 d}).cat ha)))))
  have g0 : FD B d _ := (hc 0).cat ((FD.one {cE}ᶜ).cat ha)
  have g1 : FD B d _ := (hc 1).cat (hU.cat ((FD.one {cL}ᶜ).cat ha))
  have g2 : FD B d _ := (hN.cat (hc 2)).cat ((FD.one {cO}ᶜ).cat ha)
  have g3 : FD B d _ := (hN.cat (hc 3)).cat (FD.mism fun b => {cX b})
  have g4 : FD B d _ := ((hN.cat (hc 3)).cat hn).cat (hU.cat ((FD.one {cB}ᶜ).cat ha))
  have g5 : FD B d _ := (((hN.cat hN).cat hn).cat (hc 4)).cat ((FD.one SWᶜ).cat ha)
  have h5 : FD B d fun _ => al {a : Cell Q T Y | a.q ∉ R} := .al _
  refine (((((((((h1.union h2).union h3).union g0).union g1).union g2).union g3).union g4).union
    g5).union h5).congr fun x => ?_
  ext w
  simp only [ccat_ex, Set.mem_union, Set.mem_ofPred_eq, mem_two, mem_some, mem_four, mem_at,
    mem_range]
  generalize 2 ^ p.eval x.length = N
  have hm : w ∈ ccat (ex (Cell Q T Y) (N + 3)) (mism (fun b => {cX b}) x) ↔
      ∃ (j : ℕ) (b : Bool) (a : Cell Q T Y), x[j]? = some b ∧ w[N + 3 + j]? = some a ∧
        a ∉ ({cX b} : Set (Cell Q T Y)) := by
    rw [mem_ccat_ex]
    constructor
    · rintro ⟨_, j, b, a, h1, h2, h3⟩
      exact ⟨j, b, a, h1, by rwa [List.getElem?_drop] at h2, h3⟩
    · rintro ⟨j, b, a, h1, h2, h3⟩
      have := (List.getElem?_eq_some_iff.mp h2).1
      exact ⟨by omega, j, b, a, h1, by rwa [List.getElem?_drop], h3⟩
  rw [hm]
  constructor
  · intro h hv
    obtain ⟨⟨v1, v2, v3, v4⟩, c, hc, hR⟩ := hv
    rcases h with ((((((((⟨a, i, b, h1, h2, h3, h4⟩ | ⟨i, a, h1, t, h2, h3⟩) |
      ⟨z, i, d, h1, h2, h3, h4, h5⟩) | ⟨a, h1, h2⟩) | ⟨i, a, h1, h2, h3, h4⟩) | ⟨a, h1, h2⟩) |
      ⟨j, b, a, h1, h2, h3⟩) | ⟨i, a, h1, h2, h3, h4⟩) | ⟨a, h1, h2⟩) | h
    · exact h4 (v1 i a b h1 h2 h3)
    · exact h3 (v2 i a h1 t h2)
    · refine h5 (v3 i _ _ _ d h1 h2 h3 ?_)
      rw [← h4]
    · exact h2 ((v4 0 (by omega) a h1).i0 rfl)
    · exact h4 ((v4 i (by omega) a h3).i1 h1 h2)
    · exact h2 ((v4 _ (by omega) a h1).i2 rfl)
    · have := (List.getElem?_eq_some_iff.mp h1).1
      exact h3 ((v4 _ (by omega) a h2).i3 j b h1 rfl)
    · exact h4 ((v4 i (by omega) a h3).i4 h1 h2)
    · exact h2 ((v4 _ (by omega) a h1).i5 rfl)
    · exact h c hc hR
  · intro h
    by_contra hn
    simp only [not_or] at hn
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩, n5⟩ := hn
    refine h ⟨⟨fun i a b h1 h2 h3 => ?_, fun i a h1 t h2 => ?_, fun i a b c d h1 h2 h3 h4 => ?_,
      fun i hi a h1 => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
    · by_contra hc; exact n1 ⟨a, i, b, h1, h2, h3, hc⟩
    · by_contra hc; exact n2 ⟨i, a, h1, t, h2, hc⟩
    · by_contra hc
      exact n3 ⟨(a, b, c), i, d, h1, h2, h3, by rw [← h4], hc⟩
    · rintro rfl; by_contra hc; exact m0 ⟨a, h1, hc⟩
    · intro h2 h3; by_contra hc; exact m1 ⟨i, a, h2, h3, h1, hc⟩
    · rintro rfl; by_contra hc; exact m2 ⟨a, h1, hc⟩
    · rintro j b h2 rfl; by_contra hc; exact m3 ⟨j, b, a, h2, h1, hc⟩
    · intro h2 h3; by_contra hc; exact m4 ⟨i, a, h2, h3, h1, hc⟩
    · rintro rfl; by_contra hc; exact m5 ⟨a, h1, hc⟩
    · by_contra hc
      exact n5 fun a ha hR => hc ⟨a, ha, hR⟩

end

/-! ### Hardness -/

open Turing Cslib.Turing.MultiTapeTM in
/-- Every problem in exponential space reduces to universality. -/
private theorem hard (L : List Bool → Bool) (hL : L ∈ Cslib.Complexity.Classes.EXPSPACE) :
    Cslib.Complexity.PolyManyOneRed L regexUnivDec := by
  obtain ⟨e, hL⟩ := hL
  obtain ⟨c₁, c₂, k, S, hS, tm, hd, hs, t, ht⟩ := mem_DSPACE_iff.mp hL
  have := Fintype.ofFinite S
  -- the exponent of the row length
  let p : Polynomial ℕ := Polynomial.X ^ e + Polynomial.X + Polynomial.C (c₁ + c₂ + 2)
  have hp : ∀ n, c₁ * 2 ^ n ^ e + c₂ + n + 3 ≤ 2 ^ p.eval n := by
    intro n
    have e1 : p.eval n = n ^ e + n + (c₁ + c₂ + 2) := by simp [p]
    rw [e1, pow_add, pow_add, pow_add 2 (c₁ + c₂)]
    have h1 : c₁ + c₂ + 1 ≤ 2 ^ (c₁ + c₂) := Nat.lt_two_pow_self
    have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h3 : 1 ≤ 2 ^ n ^ e := Nat.one_le_two_pow
    generalize 2 ^ n ^ e = a at *
    generalize 2 ^ n = b at *
    generalize 2 ^ (c₁ + c₂) = c at *
    have h4 : 1 ≤ b := by omega
    have h5 : a * b * ((c₁ + c₂ + 1) * 2 ^ 2) ≤ a * b * (c * 2 ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
    refine le_trans ?_ h5
    have h6 : 1 ≤ a * b := Nat.mul_pos h3 h4
    have h7 : a ≤ a * b := Nat.le_mul_of_pos_right _ h4
    have h8 : b ≤ a * b := Nat.le_mul_of_pos_left _ h3
    have h9 : c₁ * a ≤ c₁ * (a * b) := Nat.mul_le_mul_left _ h7
    have h10 : c₂ * 1 ≤ c₂ * (a * b) := Nat.mul_le_mul_left _ h6
    have h11 : a * b * ((c₁ + c₂ + 1) * 2 ^ 2) =
        4 * (c₁ * (a * b)) + 4 * (c₂ * (a * b)) + 4 * (a * b) := by ring
    rw [h11]
    omega
  -- the prescribed letters of the first row
  let bl : TT k → YY := fun t => match t with | none => none | some _ => some none
  let mk : Bool → YY → Bool → Cell (QQ S) (TT k) YY := fun e y h =>
    ⟨none, bl, e, fun t => match t with | none => y | some _ => some none, fun _ => h⟩
  let SW : Set (Cell (QQ S) (TT k) YY) := {a | a.q = some (some tm.q₀, none) ∧ a.e = true ∧
    a.y = (fun t => match t with | none => none | some _ => some none) ∧ a.h = fun _ => false}
  have instLocalAuto1 : Nonempty (Cell (QQ S) (TT k) YY) := ⟨mk true none false⟩
  obtain ⟨B, d, hB, hcode⟩ := exists_code (Cell (QQ S) (TT k) YY)
  obtain ⟨tk, htk, hden⟩ := fd_bad (B := B) (d := d) (dl tm) (mk true none false)
    (mk false none false) (mk false none true) (mk false (some none) false)
    (fun b => mk false (some (some b)) false) SW {some (none, some false)} p
  obtain ⟨u, hu⟩ := exists_den_ndvd hB
  refine ⟨fun x => MetaMathlibExt.BitstringEncoding.bitEncode (tk x ++ u ++ [5]),
    (htk.append (.const u)).append (.const [5]), fun x => ?_⟩
  have hv := (Den.union (hden x) hu).eval
  have hreg : regexUnivDec (MetaMathlibExt.BitstringEncoding.bitEncode (tk x ++ u ++ [5])) = true ↔
      ∀ w, w ∈ Bad (dl tm) (mk true none false) (mk false none false) (mk false none true)
        (mk false (some none) false) (fun b => mk false (some (some b)) false) SW
        {some (none, some false)} (2 ^ p.eval x.length) x := by
    unfold regexUnivDec
    rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
    simp only
    rw [decide_eq_true_iff, hv, Option.some.injEq]
    exact lft_univ hB hcode _
  have hNx := hp x.length
  generalize 2 ^ p.eval x.length = N at hreg hNx
  have hbd := head_bounds (tm := tm) (x := x) (hs x)
  have hW : 2 ≤ N + N + x.length + 4 := by omega
  have hrow : ∀ r t, 1 ≤ ((ust (dl tm))^[r] (ci S k x)).hd t + ((N + 2 : ℕ) : ℤ) ∧
      ((ust (dl tm))^[r] (ci S k x)).hd t + ((N + 2 : ℕ) : ℤ) + 2 ≤
        ((N + N + x.length + 4 : ℕ) : ℤ) := by
    intro r t
    have h1 := hbd r t
    beta_reduce at h1
    generalize c₁ * 2 ^ x.length ^ e + c₂ = s at h1 hNx
    constructor
    · omega
    · push_cast
      have := h1.2
      omega
  have hsc : (ci S k x).sc = bl := by
    funext t
    cases t with
    | none => simp [UC.sc, ci, inp, bl]
    | some i => rfl
  have hZ0 : ∀ i < N + N + x.length + 4, Zc (dl tm) (N + N + x.length + 4) (N + 2) (ci S k x) i =
      cl (N + 2) (ci S k x) i := by
    intro i hi
    have := Zc_at (δ := dl tm) (W := N + N + x.length + 4) (o := N + 2) (ci S k x) 0 hi
    rwa [Nat.zero_mul, Nat.zero_add] at this
  have hZW : Zc (dl tm) (N + N + x.length + 4) (N + 2) (ci S k x) (N + N + x.length + 4) =
      cl (N + 2) (emb (tm.initCfg x)) 0 := by
    have := Zc_at (δ := dl tm) (W := N + N + x.length + 4) (o := N + 2) (ci S k x) 1 (j := 0)
      (by omega)
    rwa [Nat.one_mul, Nat.add_zero, Function.iterate_one, ust_ci] at this
  have hcl : ∀ (i : ℕ) (e : Bool) (y : YY) (h : Bool), decide (i = 0) = e →
      inp x ((i : ℤ) - ((N + 2 : ℕ) : ℤ)) = y →
      decide ((0 : ℤ) = (i : ℤ) - ((N + 2 : ℕ) : ℤ)) = h → cl (N + 2) (ci S k x) i = mk e y h := by
    rintro i e y h rfl rfl rfl
    unfold cl
    rw [hsc]
    refine congrArg₂ (fun a b => Cell.mk none bl (decide (i = 0)) a b) ?_ rfl
    funext t
    cases t <;> rfl
  have hinp0 : ∀ z : ℤ, z ≤ 0 → inp x z = none := fun z hz => ite_eq_left hz
  have hinp1 : ∀ (j : ℕ) (z : ℤ), z = j + 1 → inp x z = some x[j]? := by
    rintro j z rfl
    unfold inp
    rw [ite_eq_right (by omega), show ((j : ℤ) + 1).toNat - 1 = j by omega]
  have hSW : ∀ a : Cell (QQ S) (TT k) YY, a ∈ SW ↔ weq a (cl (N + 2) (emb (tm.initCfg x)) 0) := by
    intro a
    have e1 : (cl (N + 2) (emb (tm.initCfg x)) 0).y =
        fun t => match t with | none => none | some _ => some none := by
      funext t
      cases t with
      | none => exact hinp0 (((0 : ℕ) : ℤ) - ((N + 2 : ℕ) : ℤ)) (by push_cast; omega)
      | some i => rfl
    have e2 : (cl (N + 2) (emb (tm.initCfg x)) 0).h = fun _ => false := by
      funext t
      cases t with
      | none => simp [cl, emb]; omega
      | some i => simp [cl, emb]; omega
    unfold weq
    rw [e1, e2]
    rfl
  -- the letters below the first row
  have hlet : ∀ i < N + N + x.length + 4, ∀ a, Ist (mk true none false) (mk false none false)
      (mk false none true) (mk false (some none) false) (fun b => mk false (some (some b)) false) SW
        N x i a ↔ a = cl (N + 2) (ci S k x) i := by
    intro i hi a
    have hcase : i = 0 ∨ (1 ≤ i ∧ i ≤ 1 + N) ∨ i = N + 2 ∨ (∃ j < x.length, i = N + 3 + j) ∨
        (N + 3 + x.length ≤ i ∧ i ≤ N + 3 + x.length + N) := by
      by_cases h : N + 3 ≤ i ∧ i < N + 3 + x.length
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i - (N + 3), by omega, by omega⟩)))
      · omega
    rcases hcase with rfl | h | rfl | ⟨j, hj, rfl⟩ | h
    · rw [hcl 0 true none false rfl (hinp0 _ (by push_cast; omega)) (by simp; omega)]
      exact ⟨fun h => h.i0 rfl, fun h => ⟨fun _ => h, by omega, by omega, fun j b h1 h2 => by omega,
        by omega, by omega⟩⟩
    · rw [hcl i false none false (by simp; omega) (hinp0 _ (by push_cast; omega)) (by simp; omega)]
      exact ⟨fun h' => h'.i1 h.1 h.2, fun h' => ⟨by omega, fun _ _ => h', by omega,
        fun j b h1 h2 => by omega, by omega, by omega⟩⟩
    · rw [hcl _ false none true (by simp) (hinp0 _ (by push_cast; omega)) (by simp)]
      exact ⟨fun h' => h'.i2 rfl, fun h' => ⟨by omega, by omega, fun _ => h',
        fun j b h1 h2 => by omega, by omega, by omega⟩⟩
    · rw [hcl _ false (some (some x[j])) false (by simp)
        ((hinp1 j _ (by push_cast; omega)).trans (by rw [List.getElem?_eq_getElem hj]))
        (by simp; omega)]
      refine ⟨fun h' => h'.i3 j x[j] (List.getElem?_eq_getElem hj) rfl, fun h' => ⟨by omega,
        by omega, by omega, fun j' b h1 h2 => ?_, by omega, by omega⟩⟩
      obtain rfl : j = j' := by omega
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h1
      subst h1
      exact h'
    · rw [hcl i false (some none) false (by simp; omega)
        ((hinp1 (i - (N + 3)) _ (by omega)).trans (by rw [List.getElem?_eq_none (by omega)]))
        (by simp; omega)]
      refine ⟨fun h' => h'.i4 h.1 h.2, fun h' => ⟨by omega, by omega, by omega, fun j b h1 h2 => ?_,
        fun _ _ => h', by omega⟩⟩
      have := (List.getElem?_eq_some_iff.mp h1).1
      omega
  have hI : ∀ i ≤ N + N + x.length + 4, ∀ a, Ist (mk true none false) (mk false none false)
      (mk false none true) (mk false (some none) false) (fun b => mk false (some (some b)) false) SW
        N x i a → weq a (Zc (dl tm) (N + N + x.length + 4) (N + 2) (ci S k x) i) := by
    intro i hi a h
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · rw [hZ0 i hi, ← (hlet i hi a).mp h]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [hZW]
      exact (hSW a).mp (h.i5 rfl)
  have hI' : ∀ i ≤ N + N + x.length + 4, Ist (mk true none false) (mk false none false)
      (mk false none true) (mk false (some none) false) (fun b => mk false (some (some b)) false) SW
        N x i (Zc (dl tm) (N + N + x.length + 4) (N + 2) (ci S k x) i) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · rw [hZ0 i hi]
      exact (hlet i hi _).mpr rfl
    · rw [hZW]
      refine ⟨by omega, by omega, by omega, fun j b h1 h2 => ?_, by omega, fun _ => ?_⟩
      · have := (List.getElem?_eq_some_iff.mp h1).1
        omega
      · exact (hSW _).mpr ⟨rfl, rfl, rfl, rfl⟩
  have hfin := (vld_iff hW hrow hI hI' {some (none, some false)}).trans (reach_reject (hd x))
  rw [Bool.eq_iff_iff, hreg]
  have hind : MultiTapeTM.indicator (Cslib.Complexity.Classes.langOf L) x = L x := by
    cases h : L x <;> simp [MultiTapeTM.indicator, Cslib.Complexity.Classes.langOf, h]
  rw [hind] at hfin
  constructor
  · intro h w hw
    exact absurd (hfin.mp ⟨w, hw⟩) (by simp [h])
  · intro h
    by_contra hc
    obtain ⟨w, hw⟩ := hfin.mpr (by simpa using hc)
    exact h w hw

end Squaring

/-- **Regular expressions with squaring: universality is EXPSPACE-complete.** The universality
problem for postfix regular expressions with squaring belongs to $\mathsf{EXPSPACE}$, and every
decision problem in $\mathsf{EXPSPACE}$ reduces to it by a polynomial-time many-one reduction.
Here the universality problem accepts a bitstring exactly when it decodes to a list of
natural-number tokens whose postfix evaluation, started on the empty stack, returns the set of
all bitstrings.

Source: A. R.
Meyer and L. J. Stockmeyer, "The equivalence problem for regular expressions with squaring
requires exponential space", Proceedings of the Thirteenth Annual Symposium on Switching
and Automata Theory (1972), 125-129. (The exponential-time word problem in Stockmeyer-
Meyer (STOC 1973) is membership, not universality.) -/
public theorem regex_squaring_expspace_complete :
    regexUnivDec ∈ EXPSPACE ∧ ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ EXPSPACE → Cslib.CookLevin.PolyManyOneRed L regexUnivDec :=
  ⟨Squaring.regexUnivDec_mem, Squaring.hard⟩

end MetaMathlibExt.Complexity.KeyTheorems.RegexSquaringEXPSPACEComplete
