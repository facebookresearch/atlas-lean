/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# A grammar for the complement of the matched two-block language

Two recursive variables witness a strict excess, in opposite directions. The other branch
inserts an adjacent descent between two arbitrary binary strings. The proof below checks
soundness for unrestricted rewrites, not only the existence of intended derivations.
-/

@[expose] public section

namespace Cslib.Language.BlockComplement
open Symbol
private abbrev W := List Bool

/-- **The five variables of the unequal-block grammar.**
Besides the start variable, there are variables for an excess of ones, an excess of zeros, an
adjacent one-zero descent, and an arbitrary string. False is the terminal zero and true is one.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§3.2.3, pp. 97–98, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text uses a start symbol and four auxiliary variables. These constructors encode their
roles. -/
inductive Var where | start | moreOnes | moreZeros | descent | free
  deriving DecidableEq
open Var
private abbrev N (a : Var) : Symbol Bool Var := nonterminal a
private abbrev T (b : Bool) : Symbol Bool Var := terminal b
private abbrev rule (v : Var) (s : List (Symbol Bool Var)) : ContextFreeRule Bool Var := ⟨v,s⟩

/-- **Concrete grammar separating two excesses from a descent.**
The start chooses one of three branches. An excess branch starts with its excess letter and
adds either one more excess letter or a matching outside pair. The descent branch places a one
and a zero between two arbitrary words. Only the arbitrary-word variable can directly vanish.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§3.2.3, pp. 97–98, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source displays the five-variable grammar for the complement of the matched-block
language. The rule table here encodes those productions over bits. -/
abbrev grammar : ContextFreeGrammar Bool where
  NT := Var
  initial := start
  rules := {⟨start, [.nonterminal moreOnes]⟩,
    ⟨start, [.nonterminal moreZeros]⟩,
    ⟨start, [.nonterminal descent]⟩,
    ⟨moreOnes, [.terminal true]⟩,
    ⟨moreOnes, [.nonterminal moreOnes,.terminal true]⟩,
    ⟨moreOnes, [.terminal false,.nonterminal moreOnes,.terminal true]⟩,
    ⟨moreZeros, [.terminal false]⟩,
    ⟨moreZeros, [.terminal false,.nonterminal moreZeros]⟩,
    ⟨moreZeros, [.terminal false,.nonterminal moreZeros,.terminal true]⟩,
    ⟨descent, [.nonterminal free,.terminal true,.terminal false,.nonterminal free]⟩,
    ⟨free, []⟩,
    ⟨free, [.terminal false,.nonterminal free]⟩,
    ⟨free, [.terminal true,.nonterminal free]⟩}
private def blocks (m n : ℕ) := List.replicate m false ++ List.replicate n true
private theorem leading (m n) : false :: blocks m n = blocks (m+1) n := by
  simp [blocks,List.replicate_succ]
private theorem trailing (m n) : blocks m n ++ [true] = blocks m (n+1) := by
  simp [blocks,List.replicate_succ',List.append_assoc]

/-- **Canonical classifier for an ordered binary block word.**
Return both block lengths if the word has all zeros before all ones, allowing either block to
be empty. Return no pair at a one followed somewhere by a zero. The returned lengths, when
present, are unique; they need not be equal.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§3.2.3, pp. 97–98, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The source separates two unequal ordered-block cases from words with a descent. The executable
classifier and its conventions are defined here. -/
def counts : List Bool → Option (ℕ × ℕ)
  | [] => some (0,0)
  | b::s => do
    let (m,n) ← counts s
    if b then if m = 0 then some (0,n+1) else none else some (m+1,n)
private theorem count_ones (n) : counts (List.replicate n true) = some (0,n) := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,counts,ih]
private theorem count_blocks (m n) : counts (blocks m n) = some (m,n) := by
  induction m with
  | zero => simpa [blocks] using count_ones n
  | succ m ih => rw [←leading]; simp [counts,ih]
private theorem reconstruct (s : W) {m n} (h : counts s = some (m, n)) : s = blocks m n := by
  induction s generalizing m n with
  | nil => obtain ⟨rfl,rfl⟩ : 0 = m ∧ 0 = n := by simpa [counts] using h
           rfl
  | cons a s ih =>
    cases e : counts s with
    | none => simp [counts,e] at h
    | some p => rcases p with ⟨i,j⟩; cases a with
      | false =>
        obtain ⟨rfl,rfl⟩ : i+1 = m ∧ j = n := by simpa [counts,e] using h
        rw [ih e,leading]
      | true => by_cases hi : i = 0
                · subst i; obtain ⟨rfl,rfl⟩ : 0 = m ∧ j+1 = n := by simpa [counts,e] using h
                  rw [ih e]; simp [blocks,List.replicate_succ]
                · simp [counts,e,hi] at h
private def Drop (s : W) := ∃ p r : W, s = p ++ true :: false :: r
private theorem no_pair (s : W) : counts s = none ↔ Drop s := by
  constructor
  · intro fail; induction s with
    | nil => simp [counts] at fail
    | cons b s ih =>
      cases e : counts s with
      | none => obtain ⟨p,r,eq⟩ := ih e; exact ⟨b::p,r,by simp [eq]⟩
      | some pair =>
        rcases pair with ⟨m,n⟩; cases b <;> cases m <;> simp [counts,e] at fail
        rename_i m; exact ⟨[],blocks m n,by rw [reconstruct s e,←leading]; rfl⟩
  · rintro ⟨p,r,rfl⟩; induction p with
    | nil => cases e : counts r with
      | none => simp [counts,e]
      | some v => obtain ⟨m,n⟩ := v; simp [counts,e]
    | cons b p ih => simp [counts,ih]
private def One (s : W) := ∃ m n, m < n ∧ s = blocks m n
private def Zero (s : W) := ∃ m n, n < m ∧ s = blocks m n
private def semantics : Var → Language Bool
  | start => {s | One s ∨ Zero s ∨ Drop s}
  | moreOnes => {s | One s}
  | moreZeros => {s | Zero s}
  | descent => {s | Drop s}
  | free => ⊤
private theorem sound : IsValuation grammar semantics := by
  intro r hr s hs
  simp only [grammar,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [evalForm_cons,evalForm_nil,evalSymbol_nonterminal,evalSymbol_terminal,
      mul_one] at hs ⊢
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hs)
  · exact ⟨0,1,by decide,hs⟩
  · obtain ⟨u,⟨m,n,lt,rfl⟩,_,rfl,rfl⟩ := hs; exact ⟨m,n+1,by omega,trailing ..⟩
  · obtain ⟨_,rfl,_,⟨_,⟨m,n,lt,rfl⟩,_,rfl,rfl⟩,rfl⟩ := hs
    exact ⟨m+1,n+1,by omega,by simp [leading,trailing]⟩
  · exact ⟨1,0,by decide,hs⟩
  · obtain ⟨_,rfl,u,⟨m,n,lt,rfl⟩,rfl⟩ := hs; exact ⟨m+1,n,by omega,leading ..⟩
  · obtain ⟨_,rfl,_,⟨_,⟨m,n,lt,rfl⟩,_,rfl,rfl⟩,rfl⟩ := hs
    exact ⟨m+1,n+1,by omega,by simp [leading,trailing]⟩
  · obtain ⟨p,_,_,⟨_,rfl,_,⟨_,rfl,r,_,rfl⟩,rfl⟩,rfl⟩ := hs; exact ⟨p,r,rfl⟩
  all_goals trivial

private abbrev From (v : Var) (s : W) := Yields grammar [N v] s
private theorem terminalY (b : Bool) : Yields grammar [T b] [b] := .terminal _ .nil
private theorem applyR {v : Var} {out : List (Symbol Bool Var)} {s : W}
    (r : rule v out ∈ grammar.rules) (h : Yields grammar out s) : From v s := yields_of_rule r h
private theorem ones (m n) (lt : m < n) : From moreOnes (blocks m n) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction k with
    | zero => exact applyR (by decide) (terminalY true)
    | succ k ih =>
      rw [←trailing]; exact applyR (by decide) ((ih (by omega)).append (terminalY true))
  | succ m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [←leading,←trailing]
    exact applyR (by decide) (.terminal false ((ih k (by omega)).append (terminalY true)))
private theorem zeros (m n) (lt : n < m) : From moreZeros (blocks m n) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    induction k with
    | zero => exact applyR (by decide) (terminalY false)
    | succ k ih => rw [←leading]; exact applyR (by decide) (.terminal false (ih (by omega)))
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [←leading,←trailing]
    exact applyR (by decide) (.terminal false ((ih k (by omega)).append (terminalY true)))
private theorem anyWord (s : W) : From free s := by
  induction s with
  | nil => exact applyR (by decide) .nil
  | cons b s ih => cases b <;> exact applyR (by decide) (.terminal _ ih)
private theorem dropWord (p r : W) : From descent (p++true::false::r) :=
  applyR (by decide) ((anyWord p).append (.terminal true (.terminal false (anyWord r))))
private theorem complete (v : Var) (s : W) (h : s ∈ semantics v) : From v s := by
  cases v with
  | free => exact anyWord s
  | descent => obtain ⟨p,r,rfl⟩ := h; exact dropWord ..
  | moreZeros => obtain ⟨m,n,lt,rfl⟩ := h; exact zeros m n lt
  | moreOnes => obtain ⟨m,n,lt,rfl⟩ := h; exact ones m n lt
  | start => rcases h with ⟨m,n,lt,rfl⟩ | ⟨m,n,lt,rfl⟩ | ⟨p,r,rfl⟩
             · exact applyR (by decide) (ones _ _ lt)
             · exact applyR (by decide) (zeros _ _ lt)
             · exact applyR (by decide) (dropWord ..)
private theorem from_sound {v : Var} {s : W} (h : From v s) : s ∈ semantics v := by
  have le := evalForm_le_of_derives sound (derives_of_yields h)
  rw [evalForm_map_terminal] at le
  have hs : evalForm semantics [N v] = semantics v := by simp [N]
  rw [hs] at le; exact le rfl

/-- **Full terminal derivations from each of the five variables.**
The two excess variables derive precisely ordered-block words with the indicated strict count
inequality. The descent variable derives exactly words containing adjacent one-zero, and the free
variable every word. The start derives the union of the three branches. The equivalences cover
arbitrary rewrite orders and the empty word.

Source: Maheshwari–Smid, 29 August 2024, §3.2.3, pp. 97–98,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source displays
forward derivations and identifies the resulting language. Both directions are verified here. -/
theorem variables_exact (v : Var) (s : List Bool) :
    grammar.Derives [nonterminal v] (s.map terminal) ↔
    match v with
    | .start => counts s = none ∨ ∃ m n, counts s = some (m,n) ∧ m ≠ n
    | .moreOnes => ∃ m n, counts s = some (m,n) ∧ m < n
    | .moreZeros => ∃ m n, counts s = some (m,n) ∧ n < m
    | .descent => ∃ p r, s = p ++ true :: false :: r
    | .free => True := by
  rw [←yields_iff_derives]
  refine (show From v s ↔ s ∈ semantics v from ⟨from_sound,complete v s⟩).trans ?_
  have pair (m n : ℕ) : counts s = some (m,n) ↔ s = blocks m n :=
    ⟨reconstruct s,fun e => e ▸ count_blocks ..⟩
  cases v with
  | start =>
    change One s ∨ Zero s ∨ Drop s ↔ _
    rw [no_pair]; simp only [pair,One,Zero]; constructor
    · rintro (⟨m,n,lt,h⟩ | ⟨m,n,lt,h⟩ | h)
      · exact Or.inr ⟨m,n,h,lt.ne⟩
      · exact Or.inr ⟨m,n,h,lt.ne.symm⟩
      · exact Or.inl h
    · rintro (h | ⟨m,n,h,ne⟩)
      · exact Or.inr (Or.inr h)
      · rcases lt_or_gt_of_ne ne with lt | lt
        · exact Or.inl ⟨m,n,lt,h⟩
        · exact Or.inr (Or.inl ⟨m,n,lt,h⟩)
  | moreOnes => change One s ↔ _; simp only [One,pair,and_comm]
  | moreZeros => change Zero s ↔ _; simp only [Zero,pair,and_comm]
  | descent => rfl
  | free => exact iff_of_true trivial trivial

/-- **The grammar generates exactly the complement of matched zero-one blocks.**
A binary word is derivable from the start precisely if it is not $0^n1^n$ for any natural $n$.
The empty word is excluded by taking $n=0$. This proves context-freeness for this particular
complement without assuming a general complement closure for context-free languages.

Source: Maheshwari and Smid, *Introduction to Theory of Computation*, 29 August 2024,
§3.2.3, pp. 97–98, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The text identifies the generated language as precisely the complement of matched blocks. This
equality is proved here for the concrete binary grammar. -/
theorem language_exact (s : List Bool) : s ∈ grammar.language ↔
    ¬∃ n, s = List.replicate n false ++ List.replicate n true := by
  change grammar.Derives [nonterminal Var.start] (s.map terminal) ↔ _
  rw [variables_exact]; change _ ↔ ¬∃ n, s = blocks n n
  constructor
  · rintro (none | ⟨m,n,h,ne⟩) ⟨j,rfl⟩ <;> simp_all [count_blocks]; omega
  · intro no; cases e : counts s with
    | none => exact Or.inl rfl
    | some p =>
      obtain ⟨m,n⟩ := p; exact Or.inr ⟨m,n,rfl,fun eq => by subst m; exact no ⟨n,reconstruct s e⟩⟩

end Cslib.Language.BlockComplement
