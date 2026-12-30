/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SMALLEST GRAMMAR is NP-complete

Source:
M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai, and A. Shelat, "The
smallest grammar problem", IEEE Transactions on Information Theory 51 (2005), 2554-2576,
doi:10.1109/TIT.2005.850116, Sections I, IV-A and V-A;
J. A. Storer and T. G. Szymanski, "Data compression via textual substitution", Journal of the
ACM 29 (1982), 928-951, doi:10.1145/322344.322346.
-/
module

public import CSLibExt.Complexity.NPComplete.SmallestGrammarDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Languages.ContextFree.Yields
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to SMALLEST GRAMMAR

INSTANCE: a string `w` over an alphabet `Σ` and a nonnegative integer `K`.
QUESTION: is there a context-free grammar that generates exactly the string `w` (its language is
`{w}`) whose size, the total number of symbols on the right sides of all rules, is at most `K`?

This is the decision version of the smallest grammar problem of Charikar et al., who state it in
Section I ("What is the smallest context-free grammar that generates exactly one given string?
... The size of a grammar is defined to be the total number of symbols on the right sides of all
rules ... the decision version of this problem is NP-complete") and prove that it cannot be
approximated within a small constant factor unless P = NP (Section V-A, Theorem 1, by a
reduction from vertex cover based on Storer and Szymanski). A grammar of size at most `K` for
`w`, written with one rule per nonterminal and acyclic as in their Section IV-A, is a short
certificate.

Grammars are Mathlib's `ContextFreeGrammar ℕ` (terminals `ℕ`, any type of nonterminals, a
`Finset` of rules), and the size of a grammar is the sum of the lengths of the right sides of its
rules. Charikar et al. consider grammars with exactly one rule per nonterminal and no cycles; a
smallest grammar whose language is `{w}` can always be brought to that form without growing (every
useful nonterminal generates a single string, so one rule each suffices), so both readings ask
the same question. The string is a list of symbols `ℕ` and `K` uses the canonical binary
encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings are no-instances.

Of the two halves of NP-completeness described in `WantedExt/README.md`, the module proves the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). The definitions are in
`CSLibExt.Complexity.NPComplete.SmallestGrammarDefs`, and `smallestGrammar_mem_NP` is proved in
`CSLibExt.Complexity.NPComplete.SmallestGrammarMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

open Cslib.Language

private abbrev Word := List ℕ

-- Every part is a letter or a word of `F`.
private def Parts (F : Finset Word) (T : List Word) : Prop := ∀ y ∈ T, y.length = 1 ∨ y ∈ F

/-! ### From a grammar for one word to a dictionary -/

-- The map `p` cuts each word of `D` into at least two shorter parts.
private structure Dict (D : Finset Word) (p : Word → List Word) : Prop where
  flat : ∀ d ∈ D, (p d).flatten = d
  two : ∀ d ∈ D, 2 ≤ (p d).length
  lt : ∀ d ∈ D, ∀ y ∈ p d, y.length < d.length
  parts : ∀ d ∈ D, Parts D (p d)

section

variable {g : ContextFreeGrammar ℕ} {w : Word}

-- One context completes everything that the form `u` yields to `w`.
private def InContext (g : ContextFreeGrammar ℕ) (w : Word) (u : List (Symbol ℕ g.NT)) : Prop :=
  ∃ x y, ∀ s, Yields g u s → x ++ s ++ y = w

private def Gives (g : ContextFreeGrammar ℕ) (w : Word) (A : g.NT) (d : Word) : Prop :=
  InContext g w [.nonterminal A] ∧ Yields g [.nonterminal A] d

private theorem Gives.unique {A : g.NT} {d e : Word} (hd : Gives g w A d) (he : Gives g w A e) :
    d = e := by
  obtain ⟨⟨x, y, h⟩, hd⟩ := hd
  exact List.append_cancel_left (List.append_cancel_right ((h d hd).trans (h e he.2).symm))

-- The left side of `r` gives `d`, and the right side cuts `d` into the parts `T`.
private structure Node (g : ContextFreeGrammar ℕ) (w : Word) (r : ContextFreeRule ℕ g.NT)
    (d : Word) (T : List Word) : Prop where
  mem : r ∈ g.rules
  gives : Gives g w r.input d
  flat : T.flatten = d
  two : 2 ≤ T.length
  le : T.length ≤ r.output.length
  nil : [] ∉ T
  parts : ∀ y ∈ T, y.length = 1 ∨ ∃ A, Gives g w A y

-- What `u` yields splits into nonempty parts, at most one for each symbol of `u`.
private theorem exists_parts {u : List (Symbol ℕ g.NT)} {s : Word} (h : Yields g u s)
    (hu : InContext g w u) : ∃ T : List Word, T.flatten = s ∧ T.length ≤ u.length ∧ [] ∉ T ∧
      ∀ y ∈ T, y.length = 1 ∨ (∃ A, Gives g w A y) ∧ ∃ r T', Node g w r y T' := by
  induction h with
  | nil => exact ⟨[], by simp⟩
  | @terminal a u s _ ih =>
    obtain ⟨x, y, hxy⟩ := hu
    obtain ⟨T, rfl, hT⟩ := ih ⟨x ++ [a], y, fun s h => by simpa using hxy _ (.terminal a h)⟩
    exact ⟨[a] :: T, by simpa using hT⟩
  | @nonterminal r hr u s t hs ht ihs iht =>
    obtain ⟨x, y, hxy⟩ := hu
    have hA : Gives g w r.input s :=
      ⟨⟨x, t ++ y, fun s h => by simpa using hxy _ (h.append ht)⟩, yields_of_rule hr hs⟩
    obtain ⟨T, rfl, hl, hn, hT⟩ := iht ⟨x ++ s, y, fun t h => by
      simpa using hxy _ (.nonterminal hr hs h)⟩
    obtain ⟨S, rfl, hl', hn', hS⟩ := ihs (hA.1.imp fun x h => h.imp fun y h s hs =>
      h s (yields_of_rule hr hs))
    match S with
    | [] => exact ⟨T, by simp, by simp; omega, hn, hT⟩
    | [z] => exact ⟨z :: T, by simp, by simpa using hl, by simp_all, by simp_all⟩
    | z :: z' :: S =>
      refine ⟨(z :: z' :: S).flatten :: T, by simp, by simpa using hl, by simp_all, ?_⟩
      exact List.forall_mem_cons.2 ⟨.inr ⟨⟨_, hA⟩, r, _, hr, hA, rfl, by simp, hl', hn',
        fun y hy => (hS y hy).imp_right (·.1)⟩, hT⟩

private theorem length_lt {Y : List Word} (h2 : 2 ≤ Y.length) (hn : [] ∉ Y) {y : Word}
    (hy : y ∈ Y) : y.length < Y.flatten.length := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
  by_contra h
  have h : A.flatten = [] ∧ B.flatten = [] := by
    simp only [← List.length_eq_zero_iff]
    simp only [List.flatten_append, List.flatten_cons, List.length_append] at h
    omega
  simp only [List.flatten_eq_nil_iff] at h
  have hA : A = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => hn (by simp [← h.1 a ha, ha])
  have hB : B = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => hn (by simp [← h.2 b hb, hb])
  simp [hA, hB] at h2

-- A grammar whose language is `{w}` gives a dictionary containing `w` that is no larger.
private theorem exists_dict (hg : g.language = {w}) (hw : 2 ≤ w.length) :
    ∃ D p, Dict D p ∧ w ∈ D ∧ ∑ d ∈ D, (p d).length ≤ grammarSize g := by
  classical
  have : Nonempty (ContextFreeRule ℕ g.NT) := ⟨⟨g.initial, []⟩⟩
  choose! r p h using fun (d : Word) (hd : ∃ r T, Node g w r d T) => hd
  have inj : Set.InjOn r {d | ∃ r T, Node g w r d T} := fun d hd e he hde =>
    (h d hd).gives.unique (hde ▸ (h e he).gives)
  have fin := Set.Finite.of_injOn (fun d hd => (h d hd).mem) inj g.rules.finite_toSet
  have node {d : Word} (hd : d ∈ fin.toFinset) := h d (fin.mem_toFinset.1 hd)
  have mem {A : g.NT} {d : Word} (hd : Gives g w A d) (h2 : 2 ≤ d.length) :
      d ∈ fin.toFinset := by
    obtain ⟨T, rfl, hl, -, hT⟩ := exists_parts hd.2 hd.1
    match T with
    | [] => simp at h2
    | [z] =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h2 ⊢
      exact fin.mem_toFinset.2 ((hT z (by simp)).resolve_left (by omega)).2
    | _ :: _ :: _ => simp at hl
  have hS (s : Word) : Yields g [.nonterminal g.initial] s ↔ s = w := by
    rw [← mem_language_iff_yields, hg]; rfl
  refine ⟨fin.toFinset, p, ⟨fun d hd => (node hd).flat, fun d hd => (node hd).two,
    fun d hd y hy => ?_, fun d hd y hy => ?_⟩,
    mem ⟨⟨[], [], fun s hs => by simpa using (hS s).1 hs⟩, (hS w).2 rfl⟩ hw, ?_⟩
  · simpa [(node hd).flat] using length_lt (node hd).two (node hd).nil hy
  · refine ((node hd).parts y hy).elim .inl fun ⟨A, hA⟩ => ?_
    have := List.length_pos_iff.2 (ne_of_mem_of_not_mem hy (node hd).nil)
    exact (by omega : y.length = 1 ∨ 2 ≤ y.length).imp_right (mem hA)
  · calc ∑ d ∈ fin.toFinset, (p d).length ≤ ∑ d ∈ fin.toFinset, (r d).output.length :=
          Finset.sum_le_sum fun d hd => (node hd).le
      _ = ∑ s ∈ fin.toFinset.image r, s.output.length := by
          rw [Finset.sum_image (fin.coe_toFinset.symm ▸ inj)]
      _ ≤ grammarSize g := Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hs
          exact (node hd).mem

end

/-! ### From parts to a grammar -/

-- A letter stands for itself, and `some y` for the word `y`.
private def symbol (y : Word) : Symbol ℕ (Option Word) :=
  if y.length = 1 then .terminal (y.headD 0) else .nonterminal (some y)

-- The start symbol `none` expands to `T`, and each word of `F` to its letters.
private abbrev wordGrammar (F : Finset Word) (T : List Word) : ContextFreeGrammar ℕ where
  NT := Option Word
  initial := none
  rules := insert ⟨none, T.map symbol⟩ (F.image fun d => ⟨some d, d.map .terminal⟩)

-- Parts that make up a word give a grammar for this word.
private theorem exists_grammar {F : Finset Word} {T : List Word} (hT : Parts F T) :
    ∃ g : ContextFreeGrammar ℕ, g.language = {T.flatten} ∧
      grammarSize g ≤ T.length + ∑ d ∈ F, d.length := by
  refine ⟨wordGrammar F T, le_antisymm ?_ ?_, ?_⟩
  · let V (A : Option Word) : Language ℕ := {A.getD T.flatten}
    refine language_le_of_valuation (g := wordGrammar F T) (V := V) fun r hr => ?_
    obtain rfl | hr := Finset.mem_insert.1 hr
    · have h (S : List Word) : evalForm V (S.map symbol) = {S.flatten} := by
        induction S with
        | nil => rfl
        | cons y S ih =>
          have hy : evalSymbol V (symbol y) = {y} := by
            unfold symbol
            split
            next h => obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h; rfl
            next => rfl
          rw [List.map_cons, evalForm_cons, hy, ih]
          exact Set.image2_singleton
      exact (h T).le
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hr
      exact (evalForm_map_terminal V d).le
  · rintro _ rfl
    refine mem_language_iff_yields.2 (yields_of_rule (g := wordGrammar F T)
      (r := ⟨none, T.map symbol⟩) (Finset.mem_insert_self _ _) ?_)
    change Yields (wordGrammar F T) (T.map symbol) T.flatten
    suffices h : ∀ S, Parts F S → Yields (wordGrammar F T) (S.map symbol) S.flatten from h T hT
    intro S hS
    induction S with
    | nil => exact .nil
    | cons y S ih =>
      obtain ⟨hy, hS⟩ := List.forall_mem_cons.1 hS
      refine Yields.append (u := [symbol y]) ?_ (ih hS)
      unfold symbol
      split
      next h =>
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
        exact .terminal _ .nil
      next h =>
        exact yields_of_rule (g := wordGrammar F T) (r := ⟨some y, y.map .terminal⟩)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hy.resolve_left h)))
          (yields_of_derives (.refl _))
  · unfold grammarSize wordGrammar
    rw [Finset.sum_insert (by simp), Finset.sum_image fun d _ e _ h => by simp_all]
    simp

/-! ### Words with separators -/

private abbrev Sep (a : ℕ) : Prop := a % 4 = 3

private abbrev Free (x : Word) : Prop := ∀ a ∈ x, ¬ Sep a

-- Cut `w` until every part is a letter or has no separator.
private theorem exists_flat {D : Finset Word} {p : Word → List Word} (h : Dict D p) {w : Word}
    (hD : w ∈ D) (hw : (w.filter Sep).Nodup) (hs : ¬ Free w) :
    ∃ T : List Word, T.flatten = w ∧ Parts (D.filter Free) T ∧
      T.length + 2 * (D.filter Free).card ≤ ∑ d ∈ D, (p d).length := by
  -- The words with separators that still lie in a part of `T`.
  let V (T : List Word) := D.filter fun d => ¬ Free d ∧ ∃ y ∈ T, d <:+: y
  have key (s : Finset Word) : ∀ T, V T = s → T.flatten = w → Parts D T → ∃ S : List Word,
      S.flatten = w ∧ Parts (D.filter Free) S ∧
        S.length ≤ T.length + ∑ d ∈ s, ((p d).length - 1) := by
    induction s using Finset.strongInduction with
    | H s ih =>
      rintro T rfl hT hP
      by_cases hy : ∃ y ∈ T, y ∈ D ∧ ¬ Free y
      · obtain ⟨y, hy, hyD, hyF⟩ := hy
        have hyV : y ∈ V T := Finset.mem_filter.2 ⟨hyD, hyF, y, hy, List.infix_refl y⟩
        obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
        have hsub : V (A ++ p y ++ B) ⊆ (V (A ++ y :: B)).erase y := by
          intro d hd
          obtain ⟨hdD, hdF, z, hz, hdz⟩ := Finset.mem_filter.1 hd
          simp only [List.mem_append] at hz
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hdD, hdF, ?_⟩⟩
          · rintro rfl
            obtain ⟨a, ha, hs⟩ : ∃ a ∈ d, Sep a := by simpa using hdF
            simp only [← hT, List.flatten_append, List.flatten_cons, List.filter_append,
              List.nodup_append', List.disjoint_append_right] at hw
            have hf {l : Word} (h : a ∈ l) : a ∈ l.filter Sep := List.mem_filter.2 ⟨h, by simpa⟩
            rcases hz with (hz | hz) | hz
            · exact hw.2.2.1 (hf (List.mem_flatten.2 ⟨z, hz, hdz.subset ha⟩)) (hf ha)
            · exact absurd hdz.length_le (h.lt d hyD z hz).not_ge
            · exact hw.2.1.2.2 (hf ha) (hf (List.mem_flatten.2 ⟨z, hz, hdz.subset ha⟩))
          · rcases hz with (hz | hz) | hz
            · exact ⟨z, by simp [hz], hdz⟩
            · exact ⟨y, by simp, hdz.trans (h.flat y hyD ▸ List.infix_of_mem_flatten hz)⟩
            · exact ⟨z, by simp [hz], hdz⟩
        obtain ⟨S, hS, hS', hl⟩ := ih _ (hsub.trans_ssubset (Finset.erase_ssubset hyV)) _ rfl
          (by simpa [h.flat y hyD] using hT) (by
            simp only [Parts, List.forall_mem_append, List.forall_mem_cons] at hP ⊢
            exact ⟨⟨hP.1, h.parts y hyD⟩, hP.2.2⟩)
        refine ⟨S, hS, hS', hl.trans ?_⟩
        have h1 := Finset.sum_le_sum_of_subset (f := fun d => (p d).length - 1) hsub
        have h2 := Finset.sum_erase_add _ (fun d => (p d).length - 1) hyV
        have h3 := h.two y hyD
        simp only [List.length_append, List.length_cons] at h1 h2 ⊢
        omega
      · exact ⟨T, hT, fun y hy' => (hP y hy').imp_right fun h => Finset.mem_filter.2
          ⟨h, not_not.1 fun hf => hy ⟨y, hy', h, hf⟩⟩, Nat.le_add_right _ _⟩
  obtain ⟨T, hT, hP, hl⟩ := key _ [w] rfl (by simp) (by simp [Parts, hD])
  refine ⟨T, hT, hP, ?_⟩
  have h1 : ∑ d ∈ V [w], ((p d).length - 1) < ∑ d ∈ D with ¬ Free d, (p d).length := by
    refine (Finset.sum_le_sum_of_subset fun d hd => ?_).trans_lt (Finset.sum_lt_sum
      (fun d _ => Nat.sub_le _ _) ⟨w, Finset.mem_filter.2 ⟨hD, hs⟩, ?_⟩)
    · exact Finset.mem_filter.2 ((Finset.mem_filter.1 hd).imp_right (·.1))
    · have := h.two w hD
      omega
  have h2 : (D.filter Free).card • 2 ≤ ∑ d ∈ D with Free d, (p d).length :=
    Finset.card_nsmul_le_sum _ _ _ fun d hd => h.two d (Finset.mem_filter.1 hd).1
  rw [← Finset.sum_filter_add_sum_filter_not D Free, mul_comm, add_comm]
  simp only [List.length_singleton] at hl
  exact Nat.add_le_add h2 (by omega)

-- The pieces in order, each followed by a separator of its own.
private def join (j : ℕ) (P : List Word) : Word :=
  (P.zipIdx j).flatMap fun x => x.1 ++ [4 * x.2 + 3]

private theorem join_cons (j : ℕ) (x : Word) (P : List Word) :
    join j (x :: P) = x ++ (4 * j + 3) :: join (j + 1) P := by
  simp [join, List.zipIdx_cons]

private theorem filter_join {P : List Word} (hP : ∀ x ∈ P, Free x) (j : ℕ) :
    (join j P).filter Sep = (List.range' j P.length).map (4 * · + 3) := by
  induction P generalizing j with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨hx, hP⟩ := List.forall_mem_cons.1 hP
    have h0 : x.filter Sep = [] := by simpa using hx
    rw [join_cons, List.filter_append, h0, List.filter_cons_of_pos (by simp [Sep]), ih hP]
    rfl

-- A separator is a part by itself, since the words of `F` have none.
private theorem split_at {F : Finset Word} (hF : ∀ d ∈ F, Free d) {s : ℕ} (hs : Sep s)
    {T : List Word} (hT : Parts F T) {x r : Word} (h : T.flatten = x ++ s :: r) :
    ∃ A B, T = A ++ [s] :: B ∧ A.flatten = x ∧ B.flatten = r := by
  have part {y : Word} (hy : y ∈ T) (hsy : s ∈ y) : y = [s] := by
    rcases hT y hy with h1 | h1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
      simpa [eq_comm] using hsy
    · exact absurd hs (hF y h1 s hsy)
  rcases List.flatten_eq_append_iff.1 h with ⟨A, B, rfl, rfl, hB⟩ | ⟨A, b, c, cs, B, rfl, rfl, hB⟩
  · obtain ⟨C, b, B, rfl, hC, rfl⟩ := List.flatten_eq_cons_iff.1 hB.symm
    have hb := part (y := s :: b) (by simp) (by simp)
    simp only [List.cons.injEq, true_and] at hb
    subst hb
    exact ⟨A ++ C, B, by simp, by simp [List.flatten_eq_nil_iff.2 hC], rfl⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hB
    have hb := part (y := b ++ s :: cs) (by simp) (by simp)
    obtain ⟨rfl, rfl⟩ : b = [] ∧ cs = [] := by
      have := congrArg List.length hb
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    exact ⟨A, B, by simp, by simp, by simp⟩

-- The least number of parts, letters or words of `F`, that make up `x`.
private noncomputable def cost (F : Finset Word) (x : Word) : ℕ :=
  sInf {m | ∃ T : List Word, T.flatten = x ∧ Parts F T ∧ T.length = m}

private theorem cost_le {F : Finset Word} {T : List Word} (hT : Parts F T) :
    cost F T.flatten ≤ T.length :=
  Nat.sInf_le ⟨T, rfl, hT, rfl⟩

private theorem exists_cost (F : Finset Word) (x : Word) :
    ∃ T : List Word, T.flatten = x ∧ Parts F T ∧ T.length = cost F x := by
  refine Nat.sInf_mem (s := {m | ∃ T : List Word, T.flatten = x ∧ Parts F T ∧ T.length = m})
    ⟨_, x.map ([·]), ?_, by simp [Parts], rfl⟩
  induction x <;> simp_all

private theorem sum_cost_le {F : Finset Word} (hF : ∀ d ∈ F, Free d) {P : List Word} {j : ℕ}
    {T : List Word} (hT : Parts F T) (h : T.flatten = join j P) :
    P.length + (P.map (cost F)).sum ≤ T.length := by
  induction P generalizing T j with
  | nil => simp
  | cons x P ih =>
    rw [join_cons] at h
    obtain ⟨A, B, rfl, rfl, hB⟩ := split_at hF (by simp [Sep]) hT h
    simp only [Parts, List.forall_mem_append, List.forall_mem_cons] at hT
    have h1 := cost_le hT.1
    have h2 := ih hT.2.2 hB
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.length_append]
    omega

private theorem cost_of_feasible {P : List Word} {K : ℕ} (hP : ∀ x ∈ P, Free x)
    (h2 : 2 ≤ (join 0 P).length) (h : SmallestGrammarFeasible (join 0 P, K)) :
    ∃ F : Finset Word, P.length + (P.map (cost F)).sum + 2 * F.card ≤ K := by
  obtain ⟨g, hg, hK⟩ := h
  obtain ⟨D, p, hD, hw, hs⟩ := exists_dict hg h2
  obtain ⟨T, hT, hT', hl⟩ := exists_flat hD hw (by
    rw [filter_join hP]
    exact (List.nodup_range' ..).map fun a b h => by simpa using h) (by
    cases P with
    | nil => simp [join] at h2
    | cons x P => exact fun hf => hf 3 (by simp [join_cons]) rfl)
  have := sum_cost_le (fun d hd => (Finset.mem_filter.1 hd).2) hT' hT
  exact ⟨D.filter Free, by dsimp only at hK; omega⟩

private theorem feasible_of_cost {P : List Word} {K : ℕ} {F : Finset Word}
    (hF : ∀ d ∈ F, d.length = 2) (h : P.length + (P.map (cost F)).sum + 2 * F.card ≤ K) :
    SmallestGrammarFeasible (join 0 P, K) := by
  have hT (j : ℕ) : ∃ T : List Word, T.flatten = join j P ∧ Parts F T ∧
      T.length = P.length + (P.map (cost F)).sum := by
    clear h
    induction P generalizing j with
    | nil => exact ⟨[], by simp [Parts, join]⟩
    | cons x P ih =>
      obtain ⟨S, rfl, hS, hl⟩ := exists_cost F x
      obtain ⟨T, hT, hT', hl'⟩ := ih (j + 1)
      refine ⟨S ++ [4 * j + 3] :: T, by simp [join_cons, hT], ?_, by simp [hl, hl']; omega⟩
      exact List.forall_mem_append.2 ⟨hS, List.forall_mem_cons.2 ⟨.inl rfl, hT'⟩⟩
  obtain ⟨T, hT, hT', hl⟩ := hT 0
  obtain ⟨g, hg, hs⟩ := exists_grammar hT'
  refine ⟨g, hg.trans (by rw [hT]), hs.trans ?_⟩
  rw [Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul, hl]
  dsimp only
  omega

/-! ### The pieces of a graph -/

-- The letters `4 * v` and `4 * v + 1` belong to the vertex `v`, and `4 * t + 2` to the pair at
-- position `t`. The separators have the remainder 3.
private def vertexPiece (v : ℕ) : Word := [4 * v, 4 * v + 1]

private def pairPieces (u v t : ℕ) : List Word :=
  [[4 * u + 1, 4 * t + 2], [4 * t + 2, 4 * v], [4 * u, 4 * u + 1, 4 * t + 2],
    [4 * u + 1, 4 * t + 2, 4 * v], [4 * t + 2, 4 * v, 4 * v + 1]]

private def pieces (n : ℕ) (es : List (ℕ × ℕ)) : List Word :=
  (List.range n).map vertexPiece ++ es.zipIdx.flatMap fun e => pairPieces e.1.1 e.1.2 e.2

private theorem free_pieces {n : ℕ} {es : List (ℕ × ℕ)} : ∀ x ∈ pieces n es, Free x := by
  simp only [pieces, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap]
  refine ⟨fun v _ => ?_, fun e _ => ?_⟩ <;> simp [vertexPiece, pairPieces, Free, Sep]

private theorem sum_pieces (n : ℕ) (es : List (ℕ × ℕ)) (φ : Word → ℕ) :
    ((pieces n es).map φ).sum = ((List.range n).map fun v => φ (vertexPiece v)).sum +
      (es.zipIdx.map fun e => ((pairPieces e.1.1 e.1.2 e.2).map φ).sum).sum := by
  rw [pieces, List.map_append, List.sum_append, List.map_map]
  congr 1
  induction es.zipIdx <;> simp_all

private theorem length_pieces (n : ℕ) (es : List (ℕ × ℕ)) :
    (pieces n es).length = n + 5 * es.length := by
  have := sum_pieces n es fun _ => 1
  simpa [pairPieces, mul_comm] using this

-- The letter `4 * s + 2` occurs exactly in the pieces of the pair at position `s`.
private theorem mem_pairPieces {u v t : ℕ} {x : Word} (h : x ∈ pairPieces u v t) (s : ℕ) :
    4 * s + 2 ∈ x ↔ s = t := by
  simp only [pairPieces, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem nodup_pieces (n : ℕ) (es : List (ℕ × ℕ)) : (pieces n es).Nodup := by
  refine List.nodup_append'.2 ⟨List.nodup_range.map fun a b h => ?_, ?_, fun x hx hy => ?_⟩
  · simpa [vertexPiece] using h
  · refine List.nodup_flatMap.2 ⟨fun e _ => by simp [pairPieces]; omega, ?_⟩
    refine (List.pairwise_map.1 (List.nodup_zipIdx_map_snd es)).imp fun {a b} hab x ha hb => hab ?_
    exact (mem_pairPieces hb a.2).1 ((mem_pairPieces ha a.2).2 rfl)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, -, hy⟩ := List.mem_flatMap.1 hy
    have := (mem_pairPieces hy e.2).2 rfl
    simp [vertexPiece] at this
    omega

/-! ### Independent sets and least costs -/

-- Some set of at least `k` vertices below `n` contains no pair of `es`.
private def Independent (n k : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∃ S ⊆ Finset.range n, k ≤ S.card ∧ ∀ e ∈ es, e.1 ∉ S ∨ e.2 ∉ S

-- The cost of a piece, and two more when the piece itself is a word of `F`.
private noncomputable def weight (F : Finset Word) (x : Word) : ℕ :=
  cost F x + 2 * if x ∈ F then 1 else 0

private theorem weight_pair (F : Finset Word) (a b : ℕ) :
    2 + (if [a, b] ∈ F then 1 else 0) ≤ weight F [a, b] := by
  obtain ⟨T, hT, hP, hl⟩ := exists_cost F [a, b]
  rw [weight, ← hl]
  match T with
  | [] => simp at hT
  | [y] =>
    obtain rfl : y = [a, b] := by simpa using hT
    simp [(hP [a, b] (by simp)).resolve_left (by simp)]
  | _ :: _ :: _ => split <;> simp

private theorem weight_triple (F : Finset Word) (a b c : ℕ) :
    (if [a, b] ∈ F ∨ [b, c] ∈ F then 2 else 3) ≤ weight F [a, b, c] := by
  obtain ⟨T, hT, hP, hl⟩ := exists_cost F [a, b, c]
  rw [weight, ← hl]
  match T with
  | [] => simp at hT
  | [y] =>
    obtain rfl : y = [a, b, c] := by simpa using hT
    simp only [(hP [a, b, c] (by simp)).resolve_left (by simp)]
    split <;> simp
  | [y, z] =>
    have hy := hP y (by simp)
    have hz := hP z (by simp)
    rcases y with _ | ⟨a', _ | ⟨b', _ | ⟨c', y⟩⟩⟩ <;> simp at hT <;> simp_all <;> split <;> omega
  | _ :: _ :: _ :: _ => simp only [List.length_cons]; split <;> omega

private theorem weight_pairPieces (F : Finset Word) (u v t : ℕ) :
    11 + (if vertexPiece u ∉ F ∧ vertexPiece v ∉ F then 1 else 0) ≤
      ((pairPieces u v t).map (weight F)).sum := by
  have h₁ := weight_pair F (4 * u + 1) (4 * t + 2)
  have h₂ := weight_pair F (4 * t + 2) (4 * v)
  have h₃ := weight_triple F (4 * u) (4 * u + 1) (4 * t + 2)
  have h₄ := weight_triple F (4 * u + 1) (4 * t + 2) (4 * v)
  have h₅ := weight_triple F (4 * t + 2) (4 * v) (4 * v + 1)
  simp only [pairPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vertexPiece]
  by_cases hu : [4 * u, 4 * u + 1] ∈ F <;> by_cases hv : [4 * v, 4 * v + 1] ∈ F <;>
    by_cases hl : [4 * u + 1, 4 * t + 2] ∈ F <;> by_cases hr : [4 * t + 2, 4 * v] ∈ F <;>
    simp_all <;> omega

-- Bound a sum below by a constant for each term and one more for each term satisfying `q`.
private theorem le_sum_map {ι β : Type*} (κ : ι → β) (q : β → Prop) [DecidablePred q] {c : ℕ}
    {φ : ι → ℕ} (h : ∀ a, c + (if q (κ a) then 1 else 0) ≤ φ a) (l : List ι) :
    c * l.length + ((l.map κ).filter q).length ≤ (l.map φ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    by_cases hq : q (κ a) <;> simp_all [mul_add] <;> omega

private theorem independent_of_cost {n k : ℕ} (hk : k ≤ n) {es : List (ℕ × ℕ)} {F : Finset Word}
    (h : (pieces n es).length + ((pieces n es).map (cost F)).sum + 2 * F.card ≤
      3 * n + 16 * es.length + (n - k)) : Independent n k es := by
  -- Leave out the vertices whose piece is in `F`, and the first of each pair without one.
  let V := (List.range n).filter (vertexPiece · ∈ F)
  let M := es.filter fun e => vertexPiece e.1 ∉ F ∧ vertexPiece e.2 ∉ F
  refine ⟨Finset.range n \ (V ++ M.map Prod.fst).toFinset, Finset.sdiff_subset,
    le_trans ?_ (Finset.le_card_sdiff _ _), fun e he => ?_⟩
  · have hC := List.toFinset_card_le (V ++ M.map Prod.fst)
    have h₁ := le_sum_map (φ := fun v => weight F (vertexPiece v)) id (vertexPiece · ∈ F)
      (fun v => weight_pair F _ _) (List.range n)
    have h₂ := le_sum_map Prod.fst (fun e => vertexPiece e.1 ∉ F ∧ vertexPiece e.2 ∉ F)
      (fun e => weight_pairPieces F _ _ e.2) es.zipIdx
    have h₃ : ((pieces n es).map fun x => if x ∈ F then 1 else 0).sum ≤ F.card := by
      rw [← List.sum_toFinset _ (nodup_pieces n es), Finset.sum_boole, Nat.cast_id]
      exact Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
    have h₄ : ((pieces n es).map (weight F)).sum = ((pieces n es).map (cost F)).sum +
        2 * ((pieces n es).map fun x => if x ∈ F then 1 else 0).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      rfl
    rw [sum_pieces] at h₄
    rw [length_pieces] at h
    simp only [List.map_id, List.length_range, List.zipIdx_map_fst, List.length_zipIdx,
      List.length_append, List.length_map, Finset.card_range, V, M] at *
    omega
  · simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append, List.mem_filter,
      List.mem_range, Finset.mem_range, List.mem_map, V, M, decide_eq_true_eq]
    grind

private theorem cost_of_independent {n k : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : Independent n k es) :
    ∃ F : Finset Word, (∀ d ∈ F, d.length = 2) ∧ (pieces n es).length +
      ((pieces n es).map (cost F)).sum + 2 * F.card ≤ 3 * n + 16 * es.length + (n - k) := by
  obtain ⟨S, hS, hk, hS'⟩ := h
  let pick (e : (ℕ × ℕ) × ℕ) : Word :=
    if e.1.1 ∈ S then [4 * e.1.1 + 1, 4 * e.2 + 2] else [4 * e.2 + 2, 4 * e.1.2]
  let F := (Finset.range n \ S).image vertexPiece ∪ (es.zipIdx.map pick).toFinset
  have hF : F.card ≤ (Finset.range n \ S).card + es.length := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
    simpa using List.toFinset_card_le (es.zipIdx.map pick)
  have hv {v : ℕ} (hv : v ∈ Finset.range n \ S) : vertexPiece v ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
  have pair (a b : ℕ) : cost F [a, b] ≤ 2 := cost_le (T := [[a], [b]]) (by simp [Parts])
  have one {x : Word} (h : x ∈ F) : cost F x ≤ 1 := by
    simpa using cost_le (F := F) (T := [x]) (by simp [Parts, h])
  have left {a b : ℕ} (h : [a, b] ∈ F) (c : ℕ) : cost F [a, b, c] ≤ 2 :=
    cost_le (T := [[a, b], [c]]) (by simp [Parts, h])
  have right (a : ℕ) {b c : ℕ} (h : [b, c] ∈ F) : cost F [a, b, c] ≤ 2 :=
    cost_le (T := [[a], [b, c]]) (by simp [Parts, h])
  have hV : ((List.range n).map fun v => cost F (vertexPiece v)).sum ≤
      (Finset.range n \ S).card * 1 + S.card * 2 := by
    change ∑ v ∈ Finset.range n, _ ≤ _
    rw [← Finset.sum_sdiff hS]
    exact Nat.add_le_add (Finset.sum_le_card_nsmul _ _ 1 fun v h => one (hv h))
      (Finset.sum_le_card_nsmul _ _ 2 fun v _ => pair _ _)
  have hE : (es.zipIdx.map fun e => ((pairPieces e.1.1 e.1.2 e.2).map (cost F)).sum).sum ≤
      es.length * 9 := by
    refine (List.sum_le_length_nsmul _ 9 fun x hx => ?_).trans (by simp)
    obtain ⟨⟨⟨u, v⟩, t⟩, he, rfl⟩ := List.mem_map.1 hx
    have hp : pick ((u, v), t) ∈ F := Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map_of_mem he))
    have he := List.fst_mem_of_mem_zipIdx he
    have hu (h : u ∉ S) := hv (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (hes _ he).1, h⟩)
    have hw (h : v ∉ S) := hv (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (hes _ he).2, h⟩)
    simp only [pairPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h : u ∈ S
    · simp only [pick, h, ↓reduceIte] at hp
      linarith [one hp, pair (4 * t + 2) (4 * v), right (4 * u) hp, left hp (4 * v),
        right (4 * t + 2) (hw ((hS' _ he).resolve_left (not_not.2 h)))]
    · simp only [pick, h, ↓reduceIte] at hp
      linarith [pair (4 * u + 1) (4 * t + 2), one hp, left (hu h) (4 * t + 2),
        right (4 * u + 1) hp, left hp (4 * v + 1)]
  refine ⟨F, fun d hd => ?_, ?_⟩
  · rcases Finset.mem_union.1 hd with hd | hd
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hd
      rfl
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hd)
      simp only [pick]
      split <;> rfl
  · have := Finset.card_sdiff_add_card_eq_card hS
    rw [Finset.card_range] at this
    rw [length_pieces, sum_pieces]
    omega

private def target (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : SmallestGrammarInstance :=
  (join 0 (pieces n es), 3 * n + 16 * es.length + (n - k))

-- The bound can be met exactly when some `k` vertices contain no pair of `es`.
private theorem feasible_iff {n k : ℕ} (hk : k ≤ n) {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    SmallestGrammarFeasible (target n es k) ↔ Independent n k es := by
  constructor
  · intro h
    cases n with
    | zero => exact ⟨∅, by simp, by simpa using hk, by simp⟩
    | succ n =>
      obtain ⟨F, hF⟩ := cost_of_feasible free_pieces (by
        simp [pieces, List.range_succ_eq_map, vertexPiece, join_cons]) h
      exact independent_of_cost hk hF
  · intro h
    obtain ⟨F, hF, hF'⟩ := cost_of_independent hes h
    exact feasible_of_cost hF hF'

/-! ### The reduction -/

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode polyEncode)

-- A clique is a set of vertices that contains no edge of the complement.
private theorem clique_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNClique k s) ↔ Independent n k (edgesOfBits n (bits.map not)) := by
  have mem {u v : ℕ} (huv : u < v) (hv : v < n) :
      (u, v) ∈ edgesOfBits n (bits.map not) ↔ adjBits n bits u v = false := by
    rw [mem_edges (by simpa) huv hv, adjBits_map_not hb huv.ne (huv.trans hv) hv, Bool.not_eq_true']
  rw [exists_natClique_iff]
  constructor
  · rintro ⟨S, hS, hk, h⟩
    refine ⟨S, fun v hv => Finset.mem_range.2 (hS v hv), hk.ge, fun e he => ?_⟩
    obtain ⟨huv, hv⟩ := edge_increasing he
    by_contra! hc
    exact Bool.false_ne_true (((mem huv hv).1 he).symm.trans (h _ hc.1 _ hc.2 huv))
  · rintro ⟨S, hS, hk, h⟩
    obtain ⟨s, hs, rfl⟩ := Finset.exists_subset_card_eq hk
    have hn (v : ℕ) (hv : v ∈ s) : v < n := Finset.mem_range.1 (hS (hs hv))
    refine ⟨s, hn, rfl, fun u hu v hv huv => ?_⟩
    by_contra hf
    exact (h _ ((mem huv (hn v hv)).2 (by simpa using hf))).elim (· (hs hu)) (· (hs hv))

-- SAT asks for `k` vertices below `n` that contain no pair of `es`. The converter
-- `cliqueToDensest` writes the complement of the graph from `reduceClique` as the list `es`.
private theorem exists_pairs (x : List Bool) : ∃ n es k,
    cliqueToDensest (flipKG (reduceClique x)) = bitEncode (n, es, k, k.choose 2) ∧
      n ≤ (reduceClique x).length ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
        (Cslib.CookLevin.satDec x = true ↔ Independent n k es) := by
  obtain ⟨k, n, bits, hb, hx⟩ : ∃ k n bits, bits.length = (pairs n).length ∧
      reduceClique x = encodeKG k n bits := by
    unfold reduceClique
    split
    · exact ⟨_, _, _, List.length_map _, rfl⟩
    · exact ⟨1, 0, [], rfl, rfl⟩
  refine ⟨n, edgesOfBits n (bits.map not), k, by simp [hx, flipKG, cliqueToDensest, hb],
    by simp [hx, encodeKG]; omega, fun e he => ?_, ?_⟩
  · have := edge_increasing he
    omega
  · rw [satDec_eq_cliqueDec_reduceClique, hx, cliqueDec, kgDec_encodeKG_eq_true, clique_iff hb,
      and_iff_right hb]

/-- **SAT reduces to SMALLEST GRAMMAR.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Charikar, Lehman, Liu, Panigrahy, Prabhakaran, Sahai, and
Shelat (2005); Storer and Szymanski (1982). -/
public theorem satDec_polyManyOneRed_smallestGrammar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec smallestGrammarDec := by
  choose n es k hx hn hes h using exists_pairs
  have h₀ : PolyRaw fun x => (n x, es x, k x, (k x).choose 2) := by
    refine .of_bits (polyDecode ?_)
    simp only [← hx]
    exact (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp isPolyTime_cliqueToDensest
  have h₁ : PolyRaw n := h₀.fst_comp
  have h₂ : PolyRaw es := h₀.snd_comp.fst_comp
  have h₃ : PolyRaw k := h₀.snd_comp.snd_comp.fst_comp
  -- `reduceClique x` writes `n x` in unary, so the numbers below `n x` can be listed.
  have h₄ : PolyRaw fun x => List.range (n x) := by
    obtain ⟨p, hp⟩ := (PolyRaw.of_bits isPolyTime_reduceClique).length_bound
    exact h₁.range p fun x => ((hn x).trans (PolyRaw.length_le_encode_list _)).trans (hp x)
  have h₅ : PolyRaw fun x => target (n x) (es x) (k x) := by
    unfold target join pieces vertexPiece pairPieces
    fun_prop
  refine ⟨fun x => if n x < k x then [] else bitEncode (target (n x) (es x) (k x)), ?_, fun x => ?_⟩
  · have := PolyRaw.of_bits (h₅.isPolyTime.comp polyEncode)
    exact PolyRaw.isPolyTime (by fun_prop)
  · rw [Bool.eq_iff_iff, h x]
    by_cases hk : n x < k x
    · refine iff_of_false (fun ⟨S, hS, hS', _⟩ => hk.not_ge ?_) ?_
      · simpa using hS'.trans (Finset.card_le_card hS)
      · simp [hk, show smallestGrammarDec [] = false from rfl]
    · simp [hk, smallestGrammarDec, feasible_iff (not_lt.1 hk) (hes x)]

end MetaMathlibExt.Complexity.NPComplete.SmallestGrammar
