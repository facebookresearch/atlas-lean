/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# UNIFICATION WITH COMMUTATIVE OPERATORS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN16] UNIFICATION
WITH COMMUTATIVE OPERATORS (credited there to R. Sethi, private communication,
1977);
F. Baader and W. Snyder, "Unification theory", in *Handbook of Automated
Reasoning*, vol. I, Elsevier (2001), 445-533,
doi:10.1016/B978-044450813-3/50010-2, Section 3.4 (commutativity `C_f`:
unification with constants is NP-complete; the hardness result is the one in
Garey and Johnson, attributed to Sethi).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnificationWithCommutativeOperatorsDefs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# UNIFICATION WITH COMMUTATIVE OPERATORS is NP-complete

INSTANCE: a set `V` of variables, a set `C` of constants, and ordered pairs `(eᵢ, fᵢ)`,
`1 ≤ i ≤ n`, of expressions, where an expression is either a variable from `V`, a constant
from `C`, or `(e + f)` where `e` and `f` are expressions. QUESTION: is there an assignment to
each `v ∈ V` of a variable-free expression `I(v)` such that, if `I(e)` denotes the expression
obtained by replacing each occurrence of each variable `v` in `e` by `I(v)`, then
`I(eᵢ) ≡ I(fᵢ)` for `1 ≤ i ≤ n`, where `e ≡ f` if and only
if `e = f`, or `e = (a + b)`, `f = (c + d)` and either `a ≡ c` and `b ≡ d`, or `a ≡ d` and
`b ≡ c`?

Expressions are the binary terms `Cslib.Unification.Term (Fin |C|)` (`var`, `const`, and
`node l r` for `(l + r)`), with variables `0, ..., |V| - 1` and constants `Fin |C|`; `I(e)` is
`Term.subst`, and "variable-free" is `Term.vars = ∅`. The equivalence `≡` is `CommEquiv`, the
least relation closed under the three clauses of the source's recursive definition (which is
well founded on the size of the expressions, so it has exactly one solution).

Each expression is given by its prefix (Polish) token list `tokens`, which determines the term
uniquely: `(0, v)` is the variable `v`, `(1, c)` the constant `c`, and `(2, 0)` is `+`, followed by
the tokens of its two operands.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

The definitions are in `CSLibExt.Complexity.NPComplete.UnificationWithCommutativeOperatorsDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators

open Cslib.Unification MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.ComplexityTheory.PolyTime (len_pair len_cons len_append length_le_len)

/-! ### Equality modulo commutativity and token lists -/

section

variable {C : Type}

private theorem commEquiv_node {a b c d : Term C} : CommEquiv (.node a b) (.node c d) ↔
    CommEquiv a c ∧ CommEquiv b d ∨ CommEquiv a d ∧ CommEquiv b c := by
  constructor
  · rintro (_ | ⟨h, k⟩ | ⟨h, k⟩)
    exacts [.inl ⟨.refl _, .refl _⟩, .inl ⟨h, k⟩, .inr ⟨h, k⟩]
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    exacts [.node h k, .swap h k]

private theorem commEquiv_const {c : C} {t : Term C} : CommEquiv (.const c) t ↔ t = .const c :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .refl _⟩

private theorem CommEquiv.symm {s t : Term C} (h : CommEquiv s t) : CommEquiv t s := by
  induction h with
  | refl => exact .refl _
  | node _ _ h k => exact .node h k
  | swap _ _ h k => exact .swap k h

private theorem CommEquiv.trans {s t u : Term C} (h : CommEquiv s t) (k : CommEquiv t u) :
    CommEquiv s u := by
  induction h generalizing u with
  | refl => exact k
  | node _ _ h₁ h₂ =>
    cases k with
    | refl => exact .node (h₁ (.refl _)) (h₂ (.refl _))
    | node k₁ k₂ => exact .node (h₁ k₁) (h₂ k₂)
    | swap k₁ k₂ => exact .swap (h₁ k₁) (h₂ k₂)
  | swap _ _ h₁ h₂ =>
    cases k with
    | refl => exact .swap (h₁ (.refl _)) (h₂ (.refl _))
    | node k₁ k₂ => exact .swap (h₁ k₂) (h₂ k₁)
    | swap k₁ k₂ => exact .node (h₁ k₂) (h₂ k₁)

private theorem CommEquiv.size_eq {s t : Term C} (h : CommEquiv s t) : s.size = t.size := by
  induction h with
  | refl => rfl
  | node _ _ h k => simp only [Term.size, h, k]
  | swap _ _ h k => simp only [Term.size, h, k, Nat.add_comm]

end

-- A token list determines its expression, even when other tokens follow.
private theorem tokens_append_inj {k : ℕ} : ∀ {s t : Term (Fin k)} {x y : List (ℕ × ℕ)},
    tokens s ++ x = tokens t ++ y → s = t ∧ x = y
  | .var _, t, _, _, h => by cases t <;> simp_all [tokens]
  | .const _, t, _, _, h => by cases t <;> simp_all [tokens, Fin.ext_iff]
  | .node a b, .var _, _, _, h => by simp [tokens] at h
  | .node a b, .const _, _, _, h => by simp [tokens] at h
  | .node a b, .node c d, x, y, h => by
    simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := tokens_append_inj h
    obtain ⟨rfl, h₂⟩ := tokens_append_inj h₁
    exact ⟨rfl, h₂⟩

private theorem tokens_injective {k : ℕ} : Function.Injective (tokens (k := k)) := fun s t h =>
  (tokens_append_inj (x := []) (y := []) (by simpa using h)).1

/-! ### Certificates -/

private abbrev Instance := UnificationWithCommutativeOperatorsInstance
private abbrev Word := List (ℕ × ℕ)

-- The rows `w.1` of a certificate `w` are pairs of a token list and the number of its value. The
-- value with number `n` is described by `w.2[n]`: `(1, c, 0)` is the constant `c`, and `(2, a, b)`
-- the sum of the values with numbers `a` and `b`.
private abbrev Cert := List (Word × ℕ) × List (ℕ × ℕ × ℕ)

-- The token list of the row `r` is a variable, a constant, or the sum of two rows with smaller
-- numbers, and in the last two cases the description of its number agrees. Quantifying over the
-- tokens `t` of `r` keeps the search for the variable or constant bounded.
private def Row (i : Instance) (w : Cert) (r : Word × ℕ) : Prop :=
  (∃ t ∈ r.1, r.1 = [(0, t.2)] ∧ t.2 < i.1) ∨
  (∃ t ∈ r.1, r.1 = [(1, t.2)] ∧ t.2 < i.2.1 ∧ w.2[r.2]? = some (1, t.2, 0)) ∨
  ∃ a ∈ w.1, ∃ b ∈ w.1, r.1 = (2, 0) :: (a.1 ++ b.1) ∧ (a.2 < r.2 ∧ b.2 < r.2) ∧
    (w.2[r.2]? = some (2, a.2, b.2) ∨ w.2[r.2]? = some (2, b.2, a.2))

-- What the verifier checks. A variable needs a variable-free value, so there must be a constant
-- unless there are no variables.
private def Valid (i : Instance) (w : Cert) : Prop :=
  (i.1 = 0 ∨ 0 < i.2.1) ∧ (∀ r ∈ w.1, Row i w r) ∧
  (∀ a ∈ w.1, ∀ b ∈ w.1, a.1 = b.1 → a.2 = b.2) ∧
  ∀ p ∈ i.2.2, ∃ a ∈ w.1, ∃ b ∈ w.1, a.1 = p.1 ∧ b.1 = p.2 ∧ a.2 = b.2

/-! ### An instance with a valid certificate is solvable -/

-- The value with number `n`. The default `d` stands for numbers without a proper description.
private def value {k : ℕ} (D : List (ℕ × ℕ × ℕ)) (d : Term (Fin k)) (n : ℕ) : Term (Fin k) :=
  match D[n]? with
  | some (1, c, _) => if h : c < k then .const ⟨c, h⟩ else d
  | some (2, a, b) => if _ : a < n ∧ b < n then .node (value D d a) (value D d b) else d
  | _ => d
termination_by n
decreasing_by all_goals omega

private theorem vars_value {k : ℕ} (D : List (ℕ × ℕ × ℕ)) {d : Term (Fin k)} (hd : d.vars = ∅)
    (n : ℕ) : (value D d n).vars = ∅ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [value]
    split
    · split <;> simp [Term.vars, hd]
    · split
      · next h => simp [Term.vars, ih _ h.1, ih _ h.2]
      · exact hd
    · exact hd

private theorem sound {i : Instance} {w : Cert} (h : Valid i w) :
    WellFormed i ∧ UnificationWithCommutativeOperatorsFeasible i := by
  obtain ⟨hc, hr, hu, hp⟩ := h
  obtain ⟨d, hd⟩ : ∃ d : Term (Fin i.2.1), i.1 = 0 ∨ d.vars = ∅ := by
    rcases hc with h | h
    · exact ⟨.var 0, .inl h⟩
    · exact ⟨.const ⟨0, h⟩, .inr rfl⟩
  -- The rows of a variable `v` all have the same number `f v`.
  have number (v : ℕ) : ∃ n, ∀ r ∈ w.1, r.1 = [(0, v)] → r.2 = n := by
    by_cases h : ∃ r ∈ w.1, r.1 = [(0, v)]
    · obtain ⟨r, hr, e⟩ := h
      exact ⟨r.2, fun s hs e' => hu s hs r hr (e'.trans e.symm)⟩
    · exact ⟨0, fun r hr e => (h ⟨r, hr, e⟩).elim⟩
  choose f hf using number
  let I : Subst (Fin i.2.1) := fun v => value w.2 d (f v)
  have parse (r : Word × ℕ) (h : r ∈ w.1) : ∃ t : Term (Fin i.2.1), tokens t = r.1 ∧
      (∀ x ∈ r.1, x.1 = 0 → x.2 < i.1) ∧ CommEquiv (t.subst I) (value w.2 d r.2) := by
    induction hl : r.1.length using Nat.strong_induction_on generalizing r with
    | ind l ih =>
      rcases hr r h with ⟨x, -, e, hx⟩ | ⟨x, -, e, hx, hD⟩ | ⟨a, ha, b, hb, e, hn, hD⟩
      · refine ⟨.var x.2, e.symm, by simp [e, hx], ?_⟩
        rw [hf x.2 r h e]
        exact .refl _
      · refine ⟨.const ⟨x.2, hx⟩, e.symm, by simp [e], ?_⟩
        rw [value, hD]
        simp only [hx, dite_true]
        exact .refl _
      · rw [e] at hl
        obtain ⟨s, hs, bs, es⟩ := ih _ (by simp [← hl]) a ha rfl
        obtain ⟨t, ht, bt, et⟩ := ih _ (by simp [← hl]) b hb rfl
        refine ⟨.node s t, by rw [e, ← hs, ← ht]; rfl, ?_, ?_⟩
        · rw [e]
          simp only [List.mem_cons, List.mem_append]
          rintro x (rfl | hx | hx)
          exacts [by simp, bs x hx, bt x hx]
        · rw [value]
          rcases hD with hD | hD <;> rw [hD] <;> simp only [hn, and_self, dite_true]
          exacts [.node es et, .swap es et]
  have solved : i.2.2 ∈ Set.range (List.map fun e : {e : Term (Fin i.2.1) × Term (Fin i.2.1) //
      CommEquiv (e.1.subst I) (e.2.subst I)} => (tokens e.1.1, tokens e.1.2)) := by
    rw [Set.range_list_map]
    intro p hp'
    obtain ⟨a, ha, b, hb, ea, eb, e⟩ := hp p hp'
    obtain ⟨s, hs, -, es⟩ := parse a ha
    obtain ⟨t, ht, -, et⟩ := parse b hb
    exact ⟨⟨(s, t), es.trans (e ▸ et.symm)⟩, Prod.ext (hs.trans ea) (ht.trans eb)⟩
  obtain ⟨es, he⟩ := solved
  have he : Pairs i (es.map Subtype.val) := by rwa [Pairs, List.map_map]
  refine ⟨⟨⟨_, he⟩, fun p hp' x hx => ?_⟩, _, he, I, fun v hv => ?_,
    List.forall_mem_map.mpr fun e _ => e.2⟩
  · obtain ⟨a, ha, b, hb, ea, eb, -⟩ := hp p hp'
    obtain ⟨-, -, ba, -⟩ := parse a ha
    obtain ⟨-, -, bb, -⟩ := parse b hb
    rcases List.mem_append.mp hx with hx | hx
    exacts [ba x (ea ▸ hx), bb x (eb ▸ hx)]
  · exact vars_value _ (hd.resolve_left (by omega)) _

/-! ### A solvable instance has a short valid certificate -/

section

variable {C : Type}

-- The occurrences of subexpressions of an expression.
private def subs : Term C → List (Term C)
  | .var v => [.var v]
  | .const c => [.const c]
  | .node l r => .node l r :: (subs l ++ subs r)

private theorem self_mem_subs (t : Term C) : t ∈ subs t := by
  cases t <;> simp [subs]

private theorem subs_node {l r t : Term C} (h : .node l r ∈ subs t) :
    l ∈ subs t ∧ r ∈ subs t := by
  induction t with
  | var => simp [subs] at h
  | const => simp [subs] at h
  | node a b iha ihb =>
    simp only [subs, List.mem_cons, List.mem_append, Term.node.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h | h
    · exact ⟨.inr (.inl (self_mem_subs _)), .inr (.inr (self_mem_subs _))⟩
    · exact ⟨.inr (.inl (iha h).1), .inr (.inl (iha h).2)⟩
    · exact ⟨.inr (.inr (ihb h).1), .inr (.inr (ihb h).2)⟩

private theorem exists_const {t : Term C} (h : t.vars = ∅) : Nonempty C := by
  induction t with
  | var => simp [Term.vars] at h
  | const c => exact ⟨c⟩
  | node l r hl _ => exact hl (Finset.union_eq_empty.mp h).1

-- `f` numbers the values in `S`, and `T` lists them by number. Values that are equal modulo `≡`
-- have the same number, and a smaller value has a smaller number.
private structure Numbering (S T : List (Term C)) (f : Term C → ℕ) : Prop where
  length : T.length = S.length
  le (u : Term C) : f u ≤ S.length
  congr {u v : Term C} : CommEquiv u v → f u = f v
  get {u : Term C} : u ∈ S → ∃ v, T[f u]? = some v ∧ CommEquiv v u
  lt {u v : Term C} : u ∈ S → v ∈ S → u.size < v.size → f u < f v

-- Sort the values by size, and number each by the first position of an equal one.
private theorem exists_numbering (S : List (Term C)) : ∃ T f, Numbering S T f := by
  classical
  let T := S.mergeSort fun u v => u.size ≤ v.size
  let f (u : Term C) := T.findIdx fun v => CommEquiv v u
  have hT : T.Pairwise fun u v => u.size ≤ v.size := by
    have h := List.pairwise_mergeSort (le := fun u v : Term C => decide (u.size ≤ v.size))
      (fun a b c => by simpa using Nat.le_trans) (fun a b => by simpa using Nat.le_total _ _) S
    simpa using h
  have hl : T.length = S.length := List.length_mergeSort _
  have hf {u : Term C} (hu : u ∈ S) : ∃ h : f u < T.length, CommEquiv T[f u] u := by
    have h : f u < T.length :=
      List.findIdx_lt_length_of_exists ⟨u, List.mem_mergeSort.mpr hu, by simpa using .refl u⟩
    exact ⟨h, by simpa using List.findIdx_getElem (w := h)⟩
  refine ⟨T, f, hl, fun u => hl ▸ List.findIdx_le_length, fun {u v} h => ?_, fun hu => ?_,
    fun {u v} hu hv h => ?_⟩
  · have e : (fun t => decide (CommEquiv t u)) = fun t => decide (CommEquiv t v) :=
      funext fun t => decide_eq_decide.mpr ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
    exact congrArg (fun p => T.findIdx p) e
  · obtain ⟨h, e⟩ := hf hu
    exact ⟨_, List.getElem?_eq_getElem h, e⟩
  · obtain ⟨hu', eu⟩ := hf hu
    obtain ⟨hv', ev⟩ := hf hv
    by_contra hn
    have hle : T[f v].size ≤ T[f u].size := by
      rcases (not_lt.mp hn).lt_or_eq with hn | hn
      · exact List.pairwise_iff_getElem.mp hT _ _ hv' hu' hn
      · simp [hn]
    rw [eu.size_eq, ev.size_eq] at hle
    omega

end

section

variable {k : ℕ}

private theorem length_subs (t : Term (Fin k)) : (subs t).length = (tokens t).length := by
  induction t with
  | var => rfl
  | const => rfl
  | node l r hl hr => simp [subs, tokens, hl, hr]

private theorem tokens_infix {s t : Term (Fin k)} (h : s ∈ subs t) : tokens s <:+: tokens t := by
  induction t with
  | var => rw [List.mem_singleton.mp h]
  | const => rw [List.mem_singleton.mp h]
  | node l r hl hr =>
    simp only [subs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.infix_rfl
    · exact ((hl h).trans (List.prefix_append _ _).isInfix).trans (List.suffix_cons _ _).isInfix
    · exact ((hr h).trans (List.suffix_append _ _).isInfix).trans (List.suffix_cons _ _).isInfix

-- The description of a value by the numbers `f`. A value is never a variable.
private def label (f : Term (Fin k) → ℕ) : Term (Fin k) → ℕ × ℕ × ℕ
  | .var _ => (0, 0, 0)
  | .const c => (1, c.val, 0)
  | .node a b => (2, f a, f b)

private def occ (es : List (Term (Fin k) × Term (Fin k))) : List (Term (Fin k)) :=
  es.flatMap fun p => subs p.1 ++ subs p.2

private theorem mem_occ {es : List (Term (Fin k) × Term (Fin k))} {t : Term (Fin k)} :
    t ∈ occ es ↔ ∃ p ∈ es, t ∈ subs p.1 ∨ t ∈ subs p.2 := by
  simp [occ]

private abbrev words (es : List (Term (Fin k) × Term (Fin k))) : List (Word × Word) :=
  es.map fun p => (tokens p.1, tokens p.2)

-- The certificate of a solution `I` for the pairs `es`, whose values are listed by `T` and `f`.
private def cert (es : List (Term (Fin k) × Term (Fin k))) (I : Subst (Fin k))
    (T : List (Term (Fin k))) (f : Term (Fin k) → ℕ) : Cert :=
  ((occ es).map fun t => (tokens t, f (t.subst I)), T.map (label f))

variable {n : ℕ} {es : List (Term (Fin k) × Term (Fin k))} {I : Subst (Fin k)}
  {T : List (Term (Fin k))} {f : Term (Fin k) → ℕ}

private theorem valid_cert (hf : Numbering ((occ es).map (·.subst I)) T f)
    (hn : ∀ p ∈ es, ∀ x ∈ tokens p.1 ++ tokens p.2, x.1 = 0 → x.2 < n)
    (hI : ∀ v < n, (I v).vars = ∅) (hs : ∀ p ∈ es, CommEquiv (p.1.subst I) (p.2.subst I)) :
    Valid (n, k, words es) (cert es I T f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · exact .inl h
    · obtain ⟨c⟩ := exists_const (hI 0 h)
      exact .inr (Nat.zero_lt_of_lt c.isLt)
  · refine List.forall_mem_map.mpr fun t ht => ?_
    obtain ⟨p, hp, hpt⟩ := mem_occ.mp ht
    obtain ⟨v, hv, e⟩ := hf.get (List.mem_map_of_mem ht)
    have hv : (cert es I T f).2[f (t.subst I)]? = some (label f v) := by simp [cert, hv]
    cases t with
    | var x =>
      refine .inl ⟨(0, x), by simp [tokens], rfl, hn p hp (0, x) ?_ rfl⟩
      have h := hpt.imp (fun h => (tokens_infix h).subset) (fun h => (tokens_infix h).subset)
      exact List.mem_append.mpr (h.imp (· (by simp [tokens])) (· (by simp [tokens])))
    | const c =>
      rw [commEquiv_const.mp e.symm] at hv
      exact .inr (.inl ⟨(1, c.val), by simp [tokens], rfl, c.isLt, hv⟩)
    | node l r =>
      have h := hpt.imp subs_node subs_node
      have hl : l ∈ occ es := mem_occ.mpr ⟨p, hp, h.imp And.left And.left⟩
      have hr : r ∈ occ es := mem_occ.mpr ⟨p, hp, h.imp And.right And.right⟩
      refine .inr (.inr ⟨_, List.mem_map_of_mem hl, _, List.mem_map_of_mem hr, rfl,
        ⟨hf.lt (List.mem_map_of_mem hl) (List.mem_map_of_mem ht) ?_,
          hf.lt (List.mem_map_of_mem hr) (List.mem_map_of_mem ht) ?_⟩, ?_⟩)
      · simp only [Term.subst_node, Term.size]
        omega
      · simp only [Term.subst_node, Term.size]
        omega
      dsimp only
      rw [hv]
      cases v with
      | var => cases e
      | const => cases e
      | node a b =>
        rcases commEquiv_node.mp e with ⟨h, k⟩ | ⟨h, k⟩
        · exact .inl (by rw [label, hf.congr h, hf.congr k])
        · exact .inr (by rw [label, hf.congr h, hf.congr k])
  · refine List.forall_mem_map.mpr fun s _ => List.forall_mem_map.mpr fun t _ h => ?_
    rw [tokens_injective h]
  · refine List.forall_mem_map.mpr fun p hp => ?_
    exact ⟨_, List.mem_map_of_mem (mem_occ.mpr ⟨p, hp, .inl (self_mem_subs _)⟩), _,
      List.mem_map_of_mem (mem_occ.mpr ⟨p, hp, .inr (self_mem_subs _)⟩), rfl, rfl,
      hf.congr (hs p hp)⟩

private theorem length_occ_le (es : List (Term (Fin k) × Term (Fin k))) :
    (occ es).length ≤ (bitEncode (words es)).length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons p es ih =>
    have h₁ := length_le_len (tokens p.1)
    have h₂ := length_le_len (tokens p.2)
    simp only [occ, words, List.flatMap_cons, List.length_append, length_subs, List.map_cons,
      len_cons, len_pair] at ih ⊢
    omega

private theorem length_tokens_le {t : Term (Fin k)} (h : t ∈ occ es) :
    (bitEncode (tokens t)).length ≤ (bitEncode (words es)).length := by
  have mono {u v : Word} (h : u <:+: v) : (bitEncode u).length ≤ (bitEncode v).length := by
    obtain ⟨x, y, rfl⟩ := h
    simp only [len_append]
    omega
  obtain ⟨p, hp, h⟩ := mem_occ.mp h
  obtain ⟨x, y, he⟩ : ∃ x y, words es = x ++ (tokens p.1, tokens p.2) :: y :=
    List.append_of_mem (List.mem_map_of_mem hp)
  rw [he, len_append, len_cons, len_pair]
  rcases h with h | h <;> have := mono (tokens_infix h) <;> omega

private theorem length_encode_le {m n : ℕ} (h : m ≤ n) : (bitEncode m).length ≤ n := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)

private theorem length_cert (hf : Numbering ((occ es).map (·.subst I)) T f) {N : ℕ}
    (hk : (bitEncode k).length ≤ N) (hN : (bitEncode (words es)).length ≤ N) :
    (bitEncode (cert es I T f)).length ≤ 3 * N * (6 * N + 13) + 1 := by
  have hL := (length_occ_le es).trans hN
  have number (u : Term (Fin k)) : (bitEncode (f u)).length ≤ N :=
    length_encode_le ((hf.le u).trans (by rwa [List.length_map]))
  have hR := MaximumWeightConnectedSubgraph.length_encode_list_le (3 * N + 6) (cert es I T f).1
    (List.forall_mem_map.mpr fun t ht => by
      have h₁ := length_tokens_le ht
      have h₂ := number (t.subst I)
      rw [len_pair]
      omega)
  have hD := MaximumWeightConnectedSubgraph.length_encode_list_le (3 * N + 6) (cert es I T f).2
    (List.forall_mem_map.mpr fun v _ => by
      have h₀ : (bitEncode (0 : ℕ)).length ≤ 0 := length_encode_le le_rfl
      have h₁ : (bitEncode (1 : ℕ)).length ≤ 1 := length_encode_le le_rfl
      have h₂ : (bitEncode (2 : ℕ)).length ≤ 2 := length_encode_le le_rfl
      cases v with
      | var => simp only [label, len_pair]; omega
      | const c =>
        have h : (bitEncode c.val).length ≤ (bitEncode k).length := by
          simpa using Nat.size_le_size c.isLt.le
        simp only [label, len_pair]
        omega
      | node a b =>
        have h₃ := number a
        have h₄ := number b
        simp only [label, len_pair]
        omega)
  have hl : (cert es I T f).1.length ≤ N ∧ (cert es I T f).2.length ≤ N := by
    simpa [cert, hf.length] using hL
  have h₁ := hR.trans (Nat.mul_le_mul_right _ hl.1)
  have h₂ := hD.trans (Nat.mul_le_mul_right _ hl.2)
  change (bitEncode ((cert es I T f).1, (cert es I T f).2)).length ≤ _
  rw [len_pair]
  linarith

end

private theorem complete {i : Instance} (hw : WellFormed i)
    (hi : UnificationWithCommutativeOperatorsFeasible i) : ∃ w : Cert, Valid i w ∧
      (bitEncode w).length ≤ 3 * (bitEncode i).length * (6 * (bitEncode i).length + 13) + 1 := by
  obtain ⟨n, k, ps⟩ := i
  obtain ⟨es, rfl, I, hI, hs⟩ : ∃ es : List (Term (Fin k) × Term (Fin k)), words es = ps ∧
    ∃ I : Subst (Fin k), (∀ v < n, (I v).vars = ∅) ∧
      ∀ p ∈ es, CommEquiv (p.1.subst I) (p.2.subst I) := hi
  obtain ⟨T, f, hf⟩ := exists_numbering ((occ es).map (·.subst I))
  refine ⟨cert es I T f, valid_cert hf (fun p hp => hw.2 _ (List.mem_map_of_mem hp)) hI hs,
    length_cert hf ?_ ?_⟩ <;> simp only [len_pair] <;> omega

/-! ### Certificates are checked in polynomial time -/

section

open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  {P Q : α → Prop}

-- Some polynomial-time test on canonical encodings decides `P`.
private def Decides (P : α → Prop) : Prop := ∃ p : α → Bool, PolyRaw p ∧ ∀ a, p a = true ↔ P a

private theorem Decides.congr (hp : Decides P) (h : ∀ a, P a ↔ Q a) : Decides Q := by
  obtain ⟨p, hp, k⟩ := hp
  exact ⟨p, hp, fun a => (k a).trans (h a)⟩

private theorem Decides.and (hp : Decides P) (hq : Decides Q) : Decides fun a => P a ∧ Q a := by
  obtain ⟨p, hp, h⟩ := hp
  obtain ⟨q, hq, k⟩ := hq
  exact ⟨_, .boolOp (· && ·) hp hq, fun a => by simp [h, k]⟩

private theorem Decides.or (hp : Decides P) (hq : Decides Q) : Decides fun a => P a ∨ Q a := by
  obtain ⟨p, hp, h⟩ := hp
  obtain ⟨q, hq, k⟩ := hq
  exact ⟨_, .boolOp (· || ·) hp hq, fun a => by simp [h, k]⟩

private theorem Decides.not (hp : Decides P) : Decides fun a => ¬ P a := by
  obtain ⟨p, hp, h⟩ := hp
  exact ⟨_, .boolOp (fun x _ => !x) hp hp, fun a => by simp [← h]⟩

private theorem Decides.lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Decides fun a => f a < g a :=
  ⟨_, (hf.pair hg).comp .natLt, fun _ => decide_eq_true_iff⟩

-- Two values are equal exactly when their encodings are.
private theorem Decides.eq {f g : α → β} (hf : PolyRaw f) (hg : PolyRaw g) :
    Decides fun a => f a = g a := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun a => decide (bitEncode (f a) = bitEncode (g a)), ⟨_, polyBit
    ((polyPair hF hG).comp MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq),
    fun a => ?_⟩, fun a => ?_⟩
  · simp [hf, hg, PolyRaw.encode_bool]
  · rw [decide_eq_true_iff]
    exact ⟨fun h => Option.some.inj (by rw [← bitDecode_bitEncode, h, bitDecode_bitEncode]),
      congrArg _⟩

private theorem Decides.ex {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (hr : Decides fun q : α × β => R q.1 q.2) : Decides fun a => ∃ b ∈ l a, R a b := by
  obtain ⟨L, hL, hl⟩ := hl
  obtain ⟨r, ⟨F, hF, hf⟩, hr⟩ := hr
  refine ⟨fun a => (l a).any fun b => r (a, b), ⟨_, polyBit (polyAnyF
    (P := fun c t => (F (delimit c ++ t)).headD false)
    (polyHead ((polyPack polyFirstFrame polyAfterFrame).comp hF)) polyId hL), fun a => ?_⟩,
    fun a => by simp [hr]⟩
  simp only [hl, PolyRaw.encode_list, anyF, undelimitBlocks_flatten_delimit, List.any_map,
    PolyRaw.encode_bool, Function.comp_def, ← PolyRaw.encode_pair, hf, List.headD_cons]

private theorem Decides.all {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (hr : Decides fun q : α × β => R q.1 q.2) : Decides fun a => ∀ b ∈ l a, R a b :=
  (Decides.ex (R := fun a b => ¬ R a b) hl hr.not).not.congr fun _ => by simp

private theorem Decides.get {l : α → List β} {n : α → ℕ} {d : α → β} (hl : PolyRaw l)
    (hn : PolyRaw n) (hd : PolyRaw d) : Decides fun a => (l a)[n a]? = some (d a) :=
  (Decides.eq ((hl.pair hn).comp .dropTakeOne) hd.singleton).congr fun a => by
    simp [List.take_one, List.head?_drop]

private theorem left {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).1 := h.comp .fst

private theorem right {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).2 := h.comp .snd

-- The bound variable `t` of the first two disjuncts of `Row` becomes the last component of the
-- input, and the bound variables `a` and `b` of the third one become its last two components.
private theorem decides_row :
    Decides fun q : (Instance × Cert) × Word × ℕ => Row q.1.1 q.1.2 q.2 := by
  have r := PolyRaw.id (α := (Instance × Cert) × Word × ℕ)
  have t := PolyRaw.id (α := ((Instance × Cert) × Word × ℕ) × ℕ × ℕ)
  have p := PolyRaw.id (α := (((Instance × Cert) × Word × ℕ) × Word × ℕ) × Word × ℕ)
  have i := left (left (left t))
  have x := right t
  have u := left (right (left t))
  have a := right (left p)
  have b := right p
  have n := right (right (left (left p)))
  have D := right (right (left (left (left p))))
  refine .or (.ex (left (right r)) ?_) (.or (.ex (left (right r)) ?_)
    (.ex (left (right (left r))) (.ex (left (right (left (left .id)))) ?_)))
  · exact .and (.eq u (.singleton (.pair (.const 0) (right x)))) (.lt (right x) (left i))
  · exact .and (.eq u (.singleton (.pair (.const 1) (right x))))
      (.and (.lt (right x) (left (right i)))
        (.get (right (right (left (left t)))) (right (right (left t)))
          (.pair (.const 1) (.pair (right x) (.const 0)))))
  · exact .and
      (.eq (left (right (left (left p)))) (.cons (.const (2, 0)) (.append (left a) (left b))))
      (.and (.and (.lt (right a) n) (.lt (right b) n))
        (.or (.get D n (.pair (.const 2) (.pair (right a) (right b))))
          (.get D n (.pair (.const 2) (.pair (right b) (right a))))))

private theorem decides_valid : Decides fun q : Instance × Cert => Valid q.1 q.2 := by
  have q := PolyRaw.id (α := Instance × Cert)
  have b := PolyRaw.id (α := ((Instance × Cert) × Word × ℕ) × Word × ℕ)
  have p := PolyRaw.id (α := (((Instance × Cert) × Word × Word) × Word × ℕ) × Word × ℕ)
  refine .and (.or (.eq (left (left q)) (.const 0)) (.lt (.const 0) (left (right (left q)))))
    (.and (.all (left (right q)) decides_row) (.and
      (.all (left (right q)) (.all (left (right (left .id))) ?_))
      (.all (right (right (left q))) (.ex (left (right (left .id)))
        (.ex (left (right (left (left .id)))) ?_)))))
  · exact ((Decides.eq (left (right (left b))) (left (right b))).not.or
      (.eq (right (right (left b))) (right (right b)))).congr fun _ => imp_iff_not_or.symm
  · exact .and (.eq (left (right (left p))) (left (right (left (left p)))))
      (.and (.eq (left (right p)) (right (right (left (left p)))))
        (.eq (right (right (left p))) (right (right p))))

private theorem mem_NP : unificationWithCommutativeOperatorsDec ∈ NP := by
  classical
  have hc : PolyCanonical Instance ∧ PolyCanonical Cert := by
    have n := polyCanonical_nat
    have w := polyCanonical_list (polyCanonical_prod n n)
    exact ⟨polyCanonical_prod n
        (polyCanonical_prod n (polyCanonical_list (polyCanonical_prod w w))),
      polyCanonical_prod (polyCanonical_list (polyCanonical_prod w n))
        (polyCanonical_list (polyCanonical_prod n (polyCanonical_prod n n)))⟩
  have hd : PolyDecodable (Instance × Cert) := by
    have n := polyDecodable_nat
    have w := polyDecodable_list (polyDecodable_prod n n)
    exact polyDecodable_prod
      (polyDecodable_prod n (polyDecodable_prod n (polyDecodable_list (polyDecodable_prod w w))))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod w n))
        (polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))))
  obtain ⟨v, hv, hV⟩ := decides_valid
  let R (q : List Bool × List Bool) : Bool :=
    (bitDecode (α := Instance × Cert) (delimit q.1 ++ q.2)).elim false v
  have hR : IsPolyTime R := (((PolyRaw.fst.comp (.of_bits polyDelimit)).append PolyRaw.snd).comp
    (.of_bits (PolyRaw.decodeElim (polyCanonical_prod hc.1 hc.2) hd hv false))).isPolyTime
  have pair (x w : List Bool) : bitDecode (α := Instance × Cert) (delimit x ++ w) =
      (bitDecode (α := Instance) x).bind fun i => (bitDecode (α := Cert) w).map (i, ·) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq (α := Instance) (β := Cert),
      undelimit_delimit, Option.bind_some]
  -- The canonical encoding of the instance is polynomially bounded in the length of the input.
  obtain ⟨F, hF, he⟩ := hc.1
  obtain ⟨p, hp⟩ := hF.length_bound
  refine ⟨(3 * .X * (6 * .X + 13) + 1 : Polynomial ℕ).comp p, R, hR, fun x => ?_⟩
  simp only [R, unificationWithCommutativeOperatorsDec, pair]
  cases hx : bitDecode (α := Instance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.bind_some]
    constructor
    · rintro ⟨hw, hi⟩
      obtain ⟨w, h, hl⟩ := complete hw hi
      refine ⟨bitEncode w, hl.trans ?_, by simpa using (hV (i, w)).mpr h⟩
      have := hp x
      rw [he x i hx] at this
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      gcongr
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [hw] at h
      | some c => exact sound ((hV (i, c)).mp (by simpa [hw] using h))

end

/-! ### 3-coloring reduces to unification with commutative operators -/

open Cslib.Complexity.Karp
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness GraphColoring.Transducer

-- The constants are the colors. Three of the four summands at depth two of
-- `((0 + 1) + (0 + 2)) + ((1 + 2) + 0)` are the sums of two different colors.
private def palette : Term (Fin 3) :=
  .node (.node (.node (.const 0) (.const 1)) (.node (.const 0) (.const 2)))
    (.node (.node (.const 1) (.const 2)) (.const 0))

private def edge (s t y z : Term (Fin 3)) : Term (Fin 3) := .node (.node (.node s t) y) z

-- Values of `y` and `z` with `palette ≡ edge s t y z`, when `s` and `t` are two different colors
-- with the given sum modulo 3.
private def rest : Fin 3 → Term (Fin 3) × Term (Fin 3)
  | 0 => (.const 0, .node (.node (.const 0) (.const 1)) (.node (.const 0) (.const 2)))
  | 1 => (.node (.const 0) (.const 2), .node (.node (.const 1) (.const 2)) (.const 0))
  | 2 => (.node (.const 0) (.const 1), .node (.node (.const 1) (.const 2)) (.const 0))

private theorem palette_edge {c d : Fin 3} (h : c ≠ d) :
    CommEquiv palette (edge (.const c) (.const d) (rest (c + d)).1 (rest (c + d)).2) := by
  fin_cases c <;> fin_cases d <;>
    simp_all [palette, edge, rest, commEquiv_node, commEquiv_const, CommEquiv.refl]

private theorem edge_palette {s t y z : Term (Fin 3)} (h : CommEquiv palette (edge s t y z)) :
    ∃ c d : Fin 3, c ≠ d ∧ s = .const c ∧ t = .const d := by
  simp only [palette, edge, commEquiv_node, commEquiv_const] at h
  rcases h with ⟨⟨h, -⟩ | ⟨-, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
  on_goal 4 => cases h
  all_goals
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, _, by decide, rfl, rfl⟩

-- The variable `3 v` is the color of the vertex `v`, and the edge number `j` has the variables
-- `3 j + 1` and `3 j + 2`.
private def edgeTerm (e : (ℕ × ℕ) × ℕ) : Term (Fin 3) :=
  edge (.var (3 * e.1.1)) (.var (3 * e.1.2)) (.var (3 * e.2 + 1)) (.var (3 * e.2 + 2))

private def fromGraph (g : GraphColoringInstance) : Instance :=
  (3 * (g.1 + g.2.1.length), 3, g.2.1.zipIdx.map fun e => (tokens palette, tokens (edgeTerm e)))

private theorem polyFromGraph : PolyRaw fromGraph := by
  have e := PolyRaw.snd (α := GraphColoringInstance) (β := (ℕ × ℕ) × ℕ)
  have var {f : GraphColoringInstance × (ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) (r : ℕ) :
      PolyRaw fun q => (0, 3 * f q + r) :=
    .pair (.const 0) (.natAdd (.natMul (.const 3) hf) (.const r))
  have plus := PolyRaw.const (α := GraphColoringInstance × (ℕ × ℕ) × ℕ) (2, 0)
  have h : PolyRaw fun q : GraphColoringInstance × (ℕ × ℕ) × ℕ => tokens (edgeTerm q.2) :=
    .cons plus (.cons plus (.cons plus (.cons (var (left (left e)) 0)
      (.cons (var (right (left e)) 0) (.cons (var (right e) 1) (.singleton (var (right e) 2)))))))
  exact .pair (.natMul (.const 3) (.natAdd .fst (PolyRaw.snd_fst.comp .length)))
    (.pair (.const 3) (.listMapIdx .snd_fst (.pair (.const _) h)))

-- The color that a value names; only constants name one.
private def color : Term (Fin 3) → Fin 3
  | .const c => c
  | _ => 0

private theorem fromGraph_correct {g : GraphColoringInstance}
    (hb : ∀ e ∈ g.2.1, e.1 < g.1 ∧ e.2 < g.1) :
    unificationWithCommutativeOperatorsDec (bitEncode (fromGraph g)) = true ↔
      ∃ c, ColProper c g.2.1 := by
  have hp : Pairs (fromGraph g) (g.2.1.zipIdx.map fun e => (palette, edgeTerm e)) := by
    simp [Pairs, fromGraph]
  simp only [unificationWithCommutativeOperatorsDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, es, h, I, -, hI⟩
    have inj : Function.Injective fun p : Term (Fin 3) × Term (Fin 3) =>
        (tokens p.1, tokens p.2) := fun p q h =>
      Prod.ext (tokens_injective (congrArg Prod.fst h)) (tokens_injective (congrArg Prod.snd h))
    obtain rfl := List.map_injective_iff.mpr inj (Eq.trans h (Eq.symm hp))
    refine ⟨fun v => color (I (3 * v)), fun e he => ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem he
    obtain ⟨c, d, hne, hc, hd⟩ := edge_palette (s := I (3 * e.1)) (t := I (3 * e.2))
      (hI _ (List.mem_map_of_mem ((List.mem_zipIdx_iff_getElem? (x := (e, j))).mpr hj)))
    simpa only [hc, hd, color] using hne
  · rintro ⟨c, hc⟩
    let I : Subst (Fin 3) := fun k =>
      let e := g.2.1.getD (k / 3) (0, 0)
      if k % 3 = 0 then .const (c (k / 3)) else
        if k % 3 = 1 then (rest (c e.1 + c e.2)).1 else (rest (c e.1 + c e.2)).2
    refine ⟨⟨⟨_, hp⟩, ?_⟩, _, hp, I, fun v _ => ?_, ?_⟩
    · refine List.forall_mem_map.mpr fun ⟨e, j⟩ he x hx h => ?_
      have hj := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)).1
      have := hb e (List.fst_mem_of_mem_zipIdx he)
      simp only [tokens, palette, edgeTerm, edge, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hx
      simp only [fromGraph] at hj ⊢
      omega
    · have hr (d : Fin 3) : (rest d).1.vars = ∅ ∧ (rest d).2.vars = ∅ := by
        fin_cases d <;> exact ⟨rfl, rfl⟩
      simp only [I]
      split_ifs
      exacts [rfl, (hr _).1, (hr _).2]
    · refine List.forall_mem_map.mpr fun ⟨e, j⟩ he => ?_
      have hj := List.mem_zipIdx_iff_getElem?.mp he
      have h₀ (v : ℕ) : I (3 * v) = .const (c v) := by simp [I]
      have h₁ : I (3 * j + 1) = (rest (c e.1 + c e.2)).1 := by
        simp [I, show (3 * j + 1) % 3 = 1 by omega, show (3 * j + 1) / 3 = j by omega, hj]
      have h₂ : I (3 * j + 2) = (rest (c e.1 + c e.2)).2 := by
        simp [I, show (3 * j + 2) % 3 = 2 by omega, show (3 * j + 2) / 3 = j by omega, hj]
      change CommEquiv palette (edge (I _) (I _) (I _) (I _))
      rw [h₀, h₀, h₁, h₂]
      exact palette_edge (hc e (List.fst_mem_of_mem_zipIdx he))

-- `convF ∘ reduceCol` turns every bit string into the encoding of a loop-free graph, which is
-- 3-colorable exactly when SAT accepts the bit string.
private theorem npHard : Cslib.Complexity.NPHard unificationWithCommutativeOperatorsDec := by
  refine Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard ?_
  obtain ⟨F, hF, henc⟩ := polyFromGraph
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hr).2
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb,
    fromGraph_correct fun e he => ⟨(hw e he).1, (hw e he).2.1⟩]
  exact colorable_iff_exists_colProper fun e he => ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩

/-- **UNIFICATION WITH COMMUTATIVE OPERATORS is NP-complete.** Source: Garey and Johnson (1979),
[AN16] (Sethi, private communication); Baader and Snyder (2001), Section 3.4. -/
public theorem unificationWithCommutativeOperators_npComplete :
    unificationWithCommutativeOperatorsDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L unificationWithCommutativeOperatorsDec :=
  ⟨mem_NP, npHard⟩

end MetaMathlibExt.Complexity.NPComplete.UnificationWithCommutativeOperators
