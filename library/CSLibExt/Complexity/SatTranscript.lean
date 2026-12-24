/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.Fintype.Pi

/-!
# Removing adaptive satisfiability queries by a two-block transcript

The checker constructs each next query from the answers it has actually replayed. It never
consults a satisfiability oracle. A positive answer comes with its own satisfying assignment;
a purported negative answer must survive every assignment in the universal block. After a query
exceeds the cap, no remaining certificate field is inspected. The oracle is the repository's
SAT language `Cslib.CookLevin.satDec` on binary CNF codes (`Cslib.CookLevin.encodeCNF`). A row
of bits is read as an assignment by giving each variable the bit at the position of its first
literal occurrence in the decoded formula.
-/

@[expose] public section

namespace Cslib.Complexity.SatTranscript

open Cslib.Logic.LegacyPL Cslib.Complexity.Classes
open Cslib.CookLevin (satDec SATLang encodeCNF decodeCNF encodeClause encodeLit)
private abbrev Word := List Bool
private abbrev Hist := List (Word × Bool)
private abbrev Next := Word × Hist → Word
private abbrev Out := Word × Hist → Bool

-- A row `u` assigns each variable the bit of `u` at the position of its first literal
-- occurrence in the formula, and `false` past the end of the row.
private def occAssign {cap : ℕ} (φ : CNF) (u : Fin cap → Bool) (x : ℕ) : Bool :=
  if h : φ.flatten.findIdx (fun l => l.1 == x) < cap then u ⟨_, h⟩ else false

-- A row certifies a query when the query decodes to a CNF that `occAssign` satisfies.
private def check (q : Word) {cap : ℕ} (u : Fin cap → Bool) : Bool :=
  match decodeCNF q with
  | some φ => φ.all fun c => c.any fun l => occAssign φ u l.1 == l.2
  | none => false

private theorem cnfSat_iff (φ : CNF) : CNFSat φ ↔ ∃ v, φ.Satisfies v := by
  simp [CNFSat, CNF.Satisfies, CNFClause.Satisfies, CNFLiteral.Satisfies]

private theorem satDec_encode (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  unfold satDec
  constructor
  · intro h
    by_cases hm : encodeCNF φ ∈ SATLang
    · obtain ⟨ψ, he, hs⟩ := hm
      rwa [Cslib.CookLevin.encodeCNF_injective he] at hs
    · simp [hm] at h
  · intro h
    have hm : encodeCNF φ ∈ SATLang := ⟨φ, rfl, h⟩
    simp [hm]

private theorem flatten_le (φ : CNF) : φ.flatten.length ≤ (encodeCNF φ).length := by
  have hc (c : CNFClause) : c.length ≤ (encodeClause c).length := by
    simp [encodeClause]
  have h : φ.flatten.length ≤ (φ.flatMap encodeClause).length := by
    induction φ with
    | nil => simp
    | cons c φ ih =>
      simp only [List.flatten_cons, List.flatMap_cons, List.length_append]
      exact Nat.add_le_add (hc c) ih
  simp only [encodeCNF, List.length_append, List.length_cons]; omega

private theorem check_iff (q : Word) {cap : ℕ} (h : q.length ≤ cap) :
    satDec q = true ↔ ∃ u : Fin cap → Bool, check q u = true := by
  classical
  constructor
  · intro hq
    have hm : q ∈ SATLang := by
      by_contra hm; simp [satDec, hm] at hq
    obtain ⟨φ, rfl, v, hv⟩ := hm
    refine ⟨fun i => if hi : i.val < φ.flatten.length then v (φ.flatten[i.val]'hi).1
      else false, ?_⟩
    unfold check
    rw [Cslib.CookLevin.decodeCNF_encodeCNF]
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq]
    intro c hc
    obtain ⟨x, b, hxb, hvx⟩ := hv c hc
    refine ⟨(x, b), hxb, ?_⟩
    have hmem : (x, b) ∈ φ.flatten := List.mem_flatten.mpr ⟨c, hc, hxb⟩
    have hlt : φ.flatten.findIdx (fun l => l.1 == x) < φ.flatten.length :=
      List.findIdx_lt_length_of_exists ⟨(x, b), hmem, by simp⟩
    have hget := List.findIdx_getElem (w := hlt)
    have hcap : φ.flatten.findIdx (fun l => l.1 == x) < cap :=
      lt_of_lt_of_le hlt ((flatten_le φ).trans h)
    simp only [beq_iff_eq] at hget
    simp only [occAssign, hcap, ↓reduceDIte]
    simp only [hlt, ↓reduceDIte, hget, hvx]
  · rintro ⟨u, hu⟩
    unfold check at hu
    cases hd : decodeCNF q with
    | none => simp [hd] at hu
    | some φ =>
      rw [hd] at hu
      rw [Cslib.CookLevin.decodeCNF_eq_some_iff] at hd
      subst hd
      rw [satDec_encode]
      refine ⟨occAssign φ u, fun c hc => ?_⟩
      simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hu
      obtain ⟨l, hl, hv⟩ := hu c hc
      exact ⟨l.1, l.2, hl, hv⟩

/-- **Replay of a SAT-oracle computation without using the oracle.**
Fix a query-length cap, a next-query directory, a final decision function, the input, initial
history and round budget. Each round consumes a guessed answer and one row of `cap` bits. A
row satisfies a query $q$ when $q$ decodes (`Cslib.CookLevin.decodeCNF`) to a CNF $\varphi$
that is true under the assignment giving each variable the row bit at the index of its first
literal occurrence in the concatenated clauses of $\varphi$, and false if that index is at least
`cap`. An existential row must satisfy a claimed yes query; a universal row must not satisfy a
claimed no query. The next query sees this very answer. An oversized query stops before
appending anything. The counter charges one control test per attempted round and one scan per
in-cap query bit.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, Theorem 5.15 proof, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The capped history and scan count are
the implementation here. Directory and history manipulation costs are not included. -/
@[no_expose] def replay (cap : ℕ)
    (next : List Bool × List (List Bool × Bool) → List Bool)
    (final : List Bool × List (List Bool × Bool) → Bool) (x : List Bool) :
    (t : ℕ) → List (List Bool × Bool) → (Fin t → Bool) → (Fin t → Fin cap → Bool) →
      (Fin t → Fin cap → Bool) → Bool × ℕ
  | 0,h,_,_,_ => (final (x,h),0)
  | t+1,h,a,u,v => let q := next (x,h)
                   if q.length ≤ cap then
                     let b := a 0
                     let ok := if b then check q (u 0) else !(check q (v 0))
                     let r := replay cap next final x t (h++[(q,b)]) (a ∘ Fin.succ)
                       (u ∘ Fin.succ) (v ∘ Fin.succ)
                     (ok && r.1,1+q.length+r.2)
                   else (final (x,h),1)

private theorem transcriptsAux (cap : ℕ) (next : Next) (final : Out) (x : Word)
    (t : ℕ) (h : Hist) :
    evalOracle cap next final satDec x t h = true ↔ ∃ a u, ∀ v,
      (replay cap next final x t h a u v).1 = true := by
  induction t generalizing h with
  | zero => simp [replay,evalOracle]
  | succ t ih =>
    let q := next (x,h)
    by_cases inCap : q.length ≤ cap
    · change evalOracle cap next final satDec x (t+1) h = true ↔ _
      simp only [evalOracle,replay,show (next (x,h)).length ≤ cap from inCap,ite_true,
        Bool.and_eq_true]
      change evalOracle cap next final satDec x t (h++[(q,satDec q)]) = true ↔ _
      rw [ih]; constructor
      · rintro ⟨a,u,pass⟩; cases e : satDec q with
        | true =>
          obtain ⟨first,hf⟩ := (check_iff q inCap).mp e
          refine ⟨Fin.cons true a,Fin.cons first u,fun v => ?_⟩
          simpa [q,Fin.cons,Function.comp_def,e] using And.intro hf (pass (v ∘ Fin.succ))
        | false =>
          have no (v : Fin cap → Bool) : check q v = false := by
            cases ev : check q v with
            | false => rfl
            | true => exact Bool.noConfusion (e.symm.trans ((check_iff q inCap).mpr ⟨v,ev⟩))
          refine ⟨Fin.cons false a,Fin.cons (fun _ => false) u,fun v => ?_⟩
          simpa [Fin.cons,Function.comp_def,e,no,q] using pass (v ∘ Fin.succ)
      · rintro ⟨a,u,pass⟩
        have agree : a 0 = satDec q := by
          cases ea : a 0 with
          | false =>
            cases es : satDec q with
            | false => rfl
            | true => obtain ⟨w,hw⟩ := (check_iff q inCap).mp es
                      have bad := (pass (Fin.cons w (fun _ _ => false))).1
                      simp [q,ea,Fin.cons,hw] at bad
          | true =>
            have pos := (pass (fun _ _ => false)).1
            apply Eq.symm; apply (check_iff q inCap).mpr; exact ⟨u 0,by simpa [ea,q] using pos⟩
        refine ⟨a ∘ Fin.succ,u ∘ Fin.succ,fun v => ?_⟩
        have hh := (pass (Fin.cons (fun _ => false) v)).2
        simpa [q,agree,Fin.cons,Function.comp_def] using hh
    · simp [evalOracle,replay,show ¬(next (x,h)).length ≤ cap from inCap]

/-- **Adaptive SAT answers are equivalent to two bounded Boolean quantifier blocks.**
On input $x$ and starting history $h$, run the specified query and final functions for at most
$t$ rounds with query cap $k$. Acceptance with the SAT language `Cslib.CookLevin.satDec` as
oracle is equivalent to choosing $t$ answer bits and $tk$ positive witness bits such that the
replay `replay` passes against all $tk$ negative challenge bits.
Every replay charges at most $t(k+1)$ control tests and scanned query bits. This does not charge
the separately supplied directories or the cost of encoding and copying the history.

Source: Arora–Barak, 8 January 2007 joint web draft, §5.5, Theorem 5.15 proof, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The displayed level-two transcript is
proved here for a concrete capped evaluator and binary CNF codes, not for all levels of the
hierarchy. -/
theorem transcript_iff (k t : ℕ) (next : List Bool × List (List Bool × Bool) → List Bool)
    (final : List Bool × List (List Bool × Bool) → Bool) (x : List Bool)
    (h : List (List Bool × Bool)) :
    (evalOracle k next final satDec x t h = true ↔ ∃ a u, ∀ v, (replay k next final x t h a u v).1)
    ∧ ∀ a u v, (replay k next final x t h a u v).2 ≤ t * (k + 1) := by
  refine ⟨transcriptsAux ..,?_⟩
  induction t generalizing h with
  | zero => simp [replay]
  | succ t ih =>
    intro a u v; by_cases le : (next (x,h)).length ≤ k <;> simp only [replay,le,↓reduceIte]
    · have tail := ih (h++[(next (x,h),a 0)]) (a ∘ Fin.succ) (u ∘ Fin.succ) (v ∘ Fin.succ)
      rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega

/-- **Oracle-machine language membership with the SAT calls removed.**
For a language $L$ in `NPWithOracle` of the SAT language `Cslib.CookLevin.satDec`,
keep its original polynomials $p,k$, query and output directories, and bounded nondeterministic
choice string. On each input $x$ acceptance is exactly the existential choice of that string,
$p(|x|)$ answers and one $k(|x|)$-bit row per answer, followed by universal challenge rows.
The matrix replays the adaptive computation on the encoded input and choice string.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specializes the two-block formula
to polynomial-time query directories; it does not identify an independently defined PH class. -/
theorem language_transcript {L} (hL : L ∈ NPWithOracle satDec) :
    ∃ p k : Polynomial ℕ, ∃ next : List Bool × List (List Bool × Bool) → List Bool,
      ∃ final : List Bool × List (List Bool × Bool) → Bool,
      MetaMathlibExt.ComplexityTheory.IsPolyTime next ∧
      MetaMathlibExt.ComplexityTheory.IsPolyTime final ∧
      ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ ∃ a u, ∀ v,
        (replay (k.eval x.length) next final (MetaMathlibExt.BitstringEncoding.bitEncode (x,w))
          (p.eval x.length) [] a u v).1 = true := by
  obtain ⟨p,k,next,final,hn,hf,ok⟩ := hL
  refine ⟨p,k,next,final,hn,hf,fun x => ?_⟩; rw [ok]; simp_rw [(transcript_iff ..).1]

/-- **Fixing the leading variables of a clause.**
For $k$ Boolean values $u_0,\dots,u_{k-1}$, specialize a clause by reading its literals in order.
A literal $(j,b)$ with $j<k$ and $u_j=b$ is true, and the result is `none`, meaning the clause
is satisfied. A literal with $j<k$ and $u_j\ne b$ is false and is removed. A literal $(j,b)$ with
$j\ge k$ is kept as $(j-k,b)$. If no literal is true, the result is `some` of the kept literals,
in order; the empty clause gives `some []`.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The level-two argument fixes the
existential block of a formula; this clause operation is defined here. -/
def specializeClause {k : ℕ} (u : Fin k → Bool) : CNFClause → Option CNFClause
  | [] => some []
  | (j,b)::c => if h : j < k then
                  if u ⟨j,h⟩ = b then none else specializeClause u c
                else (specializeClause u c).map ((j-k,b) :: ·)

/-- **Fixing the leading variables of a CNF.**
For $k$ Boolean values $u$ and a CNF $f$, specialize every clause of $f$ with
`specializeClause`, drop the clauses whose result is `none` (satisfied by $u$), and keep the
other results in order. Variables $j\ge k$ are renamed $j-k$.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The level-two argument fixes the
existential block of a formula; this formula operation is defined here. -/
def specialize (k : ℕ) (f : CNF) (u : Fin k → Bool) : CNF :=
  f.filterMap (specializeClause u)

private def valPair {k} (u : Fin k → Bool) (v : ℕ → Bool) (j : ℕ) :=
  if h : j < k then u ⟨j,h⟩ else v (j-k)
private theorem clause_restrict {k} (u : Fin k → Bool) (v : ℕ → Bool) (c : CNFClause) :
    c.Satisfies (valPair u v) ↔ ∀ r ∈ specializeClause u c, CNFClause.Satisfies v r := by
  induction c with
  | nil => simp [specializeClause]
  | cons p c ih =>
    rcases p with ⟨j,b⟩
    rw [CNFClause.satisfies_cons,ih]; simp only [CNFLiteral.Satisfies,specializeClause,valPair]
    by_cases h : j < k
    · simp only [h,↓reduceDIte]; split_ifs <;> simp_all
    · cases specializeClause u c <;> simp [h]; grind
private theorem restricted {k} (u : Fin k → Bool) (v : ℕ → Bool) (f : CNF) :
    CNF.Satisfies v (f.filterMap (specializeClause u)) ↔ f.Satisfies (valPair u v) := by
  change (∀ c ∈ _, CNFClause.Satisfies v c) ↔ ∀ c ∈ f, CNFClause.Satisfies _ c
  simp_rw [clause_restrict]; constructor
  · intro h c hc r hr; exact h _ (List.mem_filterMap.mpr ⟨c,hc,hr⟩)
  · intro h r hr; obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hr; exact h c hc r he
private theorem clause_len (c : CNFClause) :
    (encodeClause c).length = c.length + 1 + (c.flatMap encodeLit).length := by
  simp [encodeClause]; omega
private theorem size_restrict {k} (u : Fin k → Bool) (c r : CNFClause)
    (eq : specializeClause u c = some r) : (encodeClause r).length ≤ (encodeClause c).length := by
  induction c generalizing r with
  | nil => simp [specializeClause] at eq; subst r; rfl
  | cons p c ih =>
    rcases p with ⟨j,b⟩; simp only [specializeClause] at eq
    have len (p : ℕ × Bool) (c : CNFClause) :
        (encodeClause (p::c)).length = (encodeClause c).length + 1 + (encodeLit p).length := by
      simp only [clause_len, List.flatMap_cons, List.length_append, List.length_cons]; omega
    rw [len]; split_ifs at eq with h ok
    · have := ih _ eq; omega
    · cases e : specializeClause u c with
      | none => simp [e] at eq
      | some c' =>
        simp only [e,Option.map_some,Option.some.injEq] at eq; subst r
        rw [len]; have := ih _ e
        have hl : (encodeLit (j-k,b)).length ≤ (encodeLit (j,b)).length := by
          simp only [Cslib.CookLevin.encodeLit_length,
            MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
          have := Nat.size_le_size (Nat.sub_le j k); omega
        omega
private theorem word_restrict {k} (u : Fin k → Bool) (f : CNF) :
    (encodeCNF (specialize k f u)).length ≤ (encodeCNF f).length := by
  have hb : ((f.filterMap (specializeClause u)).flatMap encodeClause).length ≤
      (f.flatMap encodeClause).length := by
    induction f with
    | nil => rfl
    | cons c f ih =>
      rw [List.flatMap_cons, List.length_append]
      cases he : specializeClause u c with
      | none => simp only [List.filterMap_cons,he]; omega
      | some r => simp only [List.filterMap_cons,he,List.flatMap_cons,List.length_append]
                  exact Nat.add_le_add (size_restrict _ _ _ he) ih
  have hn := List.length_filterMap_le (specializeClause u) f
  simp only [specialize, encodeCNF, List.length_append, List.length_replicate,
    List.length_cons]
  omega

/-- **A single negative SAT answer checks the universal block of a CNF.**
Fix $k$ and a CNF $f$. For every choice $u$ of the first $k$ variables, the binary code
(`encodeCNF`) of the specialized formula `specialize k f u` is no longer than the code of $f$,
and the SAT language `satDec` rejects it exactly when $f$ is false under every assignment that
gives variable $j<k$ the value $u_j$ and variable $j\ge k$ the value $v_{j-k}$, for an arbitrary
$v:\mathbb N\to\{\mathrm{false},\mathrm{true}\}$.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.5, proof of Theorem 5.15, pp. 98–99,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The converse direction here starts from
a CNF counterexample matrix; it does not assume or construct a general NP-completeness reduction. -/
theorem one_query (k : ℕ) (f : CNF) :
    (∀ u, (encodeCNF (specialize k f u)).length ≤ (encodeCNF f).length) ∧
      ∀ u, satDec (encodeCNF (specialize k f u)) = false ↔
        ∀ v : ℕ → Bool, ¬f.Satisfies (fun j => if h : j < k then u ⟨j,h⟩ else v (j-k)) := by
  refine ⟨fun u => word_restrict u f, fun u => ?_⟩
  rw [← Bool.not_eq_true, satDec_encode, cnfSat_iff]; push Not
  exact forall_congr' fun v => not_congr (restricted u v f)

end Cslib.Complexity.SatTranscript
