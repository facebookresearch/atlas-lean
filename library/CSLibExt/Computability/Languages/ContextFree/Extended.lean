/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Closure
public import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Union

/-!
# Context-free grammars with regular-expression right-hand sides

`ExtendedContextFreeGrammar.exists_cfg` preserves and reflects derivability between sentential
forms, including forms that still contain nonterminals.
-/

@[expose] public section

namespace Cslib.Language

/-- **Grammar with regular-expression rules.** A start nonterminal and one regular expression
per nonterminal, over the alphabet of both terminals and nonterminals.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5 (Spring 2018),
Exercise 4, pp. 19–20 (PDF pp. 100–101), uses finite terminal and nonterminal alphabets.
The definitions here allow arbitrary terminal and nonterminal types. See
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
structure ExtendedContextFreeGrammar (T : Type*) (N : Type) where
  /-- The nonterminal from which generation starts. -/
  initial : N
  /-- The expression specifying the possible replacements of each nonterminal. -/
  rhs : N → RegularExpression (Symbol T N)

namespace ExtendedContextFreeGrammar

variable {T : Type*} {N : Type} (G : ExtendedContextFreeGrammar T N)

/-- **One rewriting step.** One step replaces an occurrence of `A` in any context by a word
matching its expression.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5 (Spring 2018),
Exercise 4, pp. 19–20 (PDF pp. 100–101), uses finite terminal and nonterminal alphabets.
The definitions here allow arbitrary terminal and nonterminal types. See
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def Produces (u v : List (Symbol T N)) : Prop :=
  ∃ (A : N) (w : List (Symbol T N)), w ∈ (G.rhs A).matches' ∧ (ContextFreeRule.mk A w).Rewrites u v

/-- **Derivability.** The second form follows from the first by finitely many steps, possibly none.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5 (Spring 2018),
Exercise 4, pp. 19–20 (PDF pp. 100–101), uses finite terminal and nonterminal alphabets.
The definitions here allow arbitrary terminal and nonterminal types. See
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
abbrev Derives := Relation.ReflTransGen G.Produces

/-- **Generated language.** The terminal words derivable from the start nonterminal.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5 (Spring 2018),
Exercise 4, pp. 19–20 (PDF pp. 100–101), uses finite terminal and nonterminal alphabets.
The definitions here allow arbitrary terminal and nonterminal types. See
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def language : Language T :=
  {w | G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)}

private theorem rhs_isContextFree {α : Type*} (e : RegularExpression α) :
    e.matches'.IsContextFree := by
  induction e with
  | zero => exact IsContextFree.zero
  | epsilon => exact IsContextFree.one
  | char a => exact IsContextFree.singleton_word [a]
  | plus _ _ ih jh => exact IsContextFree.add ih jh
  | comp _ _ ih jh => exact IsContextFree.mul ih jh
  | star _ ih => exact IsContextFree.kstar ih

variable (K : N → ContextFreeGrammar (Symbol T N))

private abbrev Aux := (A : N) × (K A).NT
private abbrev CompiledNT := N ⊕ Aux K

private def inlineSymbol (A : N) : Symbol (Symbol T N) (K A).NT → Symbol T (CompiledNT K)
  | .terminal s => mapSymbol Sum.inl s
  | .nonterminal q => .nonterminal (.inr ⟨A, q⟩)

private def enter (A : N) : ContextFreeRule T (CompiledNT K) :=
  ⟨.inl A, [.nonterminal (.inr ⟨A, (K A).initial⟩)]⟩

private def inner (A : N) (r : ContextFreeRule (Symbol T N) (K A).NT) :
    ContextFreeRule T (CompiledNT K) :=
  ⟨.inr ⟨A, r.input⟩, r.output.map (inlineSymbol K A)⟩

variable [Finite N]

private noncomputable abbrev compiled : ContextFreeGrammar T where
  NT := CompiledNT K
  initial := .inl G.initial
  rules := by
    classical
    letI := Fintype.ofFinite N
    exact Finset.univ.biUnion fun A => insert (enter K A) ((K A).rules.image (inner K A))

private theorem mem_compiled {r : ContextFreeRule T (CompiledNT K)} :
    r ∈ (compiled G K).rules ↔ ∃ A, r = enter K A ∨ ∃ s ∈ (K A).rules, inner K A s = r := by
  classical
  simp [compiled]

private theorem simulate_inner (A : N) {u v : List (Symbol (Symbol T N) (K A).NT)}
    (h : (K A).Derives u v) :
    (compiled G K).Derives (u.map (inlineSymbol K A)) (v.map (inlineSymbol K A)) := by
  apply h.lift
  rintro _ _ ⟨r, hr, hrew⟩
  obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
  refine ⟨inner K A r, (mem_compiled G K).2 ⟨A, .inr ⟨r, hr, rfl⟩⟩, ?_⟩
  exact ContextFreeRule.rewrites_iff.2 ⟨p.map (inlineSymbol K A), q.map (inlineSymbol K A),
    by simp [inner, inlineSymbol], by simp [inner]⟩

variable (hK : ∀ A, (K A).language = (G.rhs A).matches')

include hK in
private theorem simulate {u v : List (Symbol T N)} (h : G.Derives u v) :
    (compiled G K).Derives (u.map (mapSymbol Sum.inl)) (v.map (mapSymbol Sum.inl)) := by
  apply h.lift'
  rintro _ _ ⟨A, w, hw, hrew⟩
  obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
  have he : (compiled G K).Produces [.nonterminal (.inl A)] (enter K A).output :=
    ⟨enter K A, (mem_compiled G K).2 ⟨A, .inl rfl⟩, ContextFreeRule.Rewrites.input_output⟩
  rw [← hK A, ContextFreeGrammar.mem_language_iff] at hw
  have hd := he.trans_derives (simulate_inner G K A hw)
  simpa [Function.onFun, List.map_map, inlineSymbol, Function.comp_def] using
    (hd.append_left (p.map (mapSymbol Sum.inl))).append_right (q.map (mapSymbol Sum.inl))

section

omit [Finite N]

-- Read an intermediate compiled form as a language of original sentential forms.
private def readSymbol : Symbol T (CompiledNT K) → Symbol (Symbol T N) (Aux K)
  | .terminal t => .terminal (.terminal t)
  | .nonterminal (.inl A) => .terminal (.nonterminal A)
  | .nonterminal (.inr b) => .nonterminal b

private def expand (u : List (Symbol T (CompiledNT K))) : Language (Symbol T N) :=
  evalForm (fun b : Aux K => languageFrom (K b.1) b.2) (u.map (readSymbol K))

private theorem expand_append (u v : List (Symbol T (CompiledNT K))) :
    expand K (u ++ v) = expand K u * expand K v := by simp [expand, evalForm_append]

private theorem expand_original (u : List (Symbol T N)) :
    expand K (u.map (mapSymbol Sum.inl)) = {u} := by
  have he : readSymbol K ∘ mapSymbol Sum.inl = Symbol.terminal := by funext s; cases s <;> rfl
  simp [expand, List.map_map, he, evalForm_map_terminal]

private theorem expand_inner (A : N) (u : List (Symbol (Symbol T N) (K A).NT)) :
    expand K (u.map (inlineSymbol K A)) = evalForm (languageFrom (K A)) u := by
  have he : readSymbol K ∘ inlineSymbol K A = mapSymbol (fun q => (⟨A, q⟩ : Aux K)) := by
    funext s
    cases s with
    | terminal a => cases a <;> rfl
    | nonterminal q => rfl
  simp only [expand, List.map_map, he, evalForm_map]
  rfl

end

section

include hK

private theorem reflect_rule {r : ContextFreeRule T (CompiledNT K)} (hr : r ∈ (compiled G K).rules)
    {y : List (Symbol T N)} (hy : y ∈ expand K r.output) :
    ∃ x ∈ expand K [.nonterminal r.input], x = y ∨ G.Produces x y := by
  obtain ⟨A, rfl | ⟨s, hs, rfl⟩⟩ := (mem_compiled G K).1 hr
  · have hw : y ∈ (K A).language := by
      simpa [expand, enter, readSymbol, languageFrom_initial] using hy
    exact ⟨[.nonterminal A], by simp [expand, enter, readSymbol]; rfl,
      .inr ⟨A, y, hK A ▸ hw, ContextFreeRule.Rewrites.input_output⟩⟩
  · rw [inner, expand_inner] at hy
    have hw : y ∈ languageFrom (K A) s.input := isValuation_languageFrom s hs hy
    exact ⟨y, by simpa only [expand, inner, List.map_cons, List.map_nil, readSymbol, evalForm_cons,
      evalForm_nil, evalSymbol_nonterminal, mul_one] using hw, .inl rfl⟩

private theorem reflect_step {u v : List (Symbol T (CompiledNT K))}
    (h : (compiled G K).Produces u v)
    {y : List (Symbol T N)} (hy : y ∈ expand K v) : ∃ x ∈ expand K u, G.Derives x y := by
  obtain ⟨r, hr, hrew⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
  rw [expand_append, expand_append] at hy ⊢
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Language.mem_mul.1 hy
  obtain ⟨x, hx, mid, hmid, rfl⟩ := Language.mem_mul.1 hxy
  obtain ⟨v, hv, hvy⟩ := reflect_rule G K hK hr hmid
  refine ⟨x ++ v ++ z, Language.mem_mul.2 ⟨_, Language.mem_mul.2 ⟨_, hx, _, hv, rfl⟩,
    _, hz, rfl⟩, ?_⟩
  rcases hvy with rfl | ⟨A, w, hw, h⟩
  · rfl
  · exact .single ⟨A, w, hw, (h.append_left x).append_right z⟩

private theorem reflect_derivation {u v : List (Symbol T (CompiledNT K))}
    (h : (compiled G K).Derives u v) {y : List (Symbol T N)} (hy : y ∈ expand K v) :
    ∃ x ∈ expand K u, G.Derives x y := by
  induction h generalizing y with
  | refl => exact ⟨y, hy, .refl⟩
  | tail _ hs ih =>
    obtain ⟨z, hz, hzy⟩ := reflect_step G K hK hs hy
    obtain ⟨x, hx, hxz⟩ := ih hz
    exact ⟨x, hx, hxz.trans hzy⟩

end

/-- **Conversion to an ordinary context-free grammar.** For finitely many nonterminals, an
ordinary context-free grammar and an embedding of the original nonterminals preserve the start
symbol and preserve and reflect all derivations between original sentential forms.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5 (Spring 2018),
Exercise 4, pp. 19–20 (PDF pp. 100–101), uses finite terminal and nonterminal alphabets;
the result here allows an arbitrary terminal type. See
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a proof that regular expressions on right-hand sides can be eliminated
without changing the terminal language.
The embedding and equivalence of derivations between original
sentential forms for finitely many nonterminals are proved here. -/
theorem exists_cfg : ∃ (g : ContextFreeGrammar T) (f : N ↪ g.NT), g.initial = f G.initial ∧
    ∀ u v, G.Derives u v ↔ g.Derives (u.map (mapSymbol f)) (v.map (mapSymbol f)) := by
  choose K hK using fun A => rhs_isContextFree (G.rhs A)
  refine ⟨compiled G K, ⟨Sum.inl, Sum.inl_injective⟩, rfl, fun u v => ⟨simulate G K hK, ?_⟩⟩
  intro h
  have hv : v ∈ expand K (v.map (mapSymbol Sum.inl)) := by rw [expand_original]; rfl
  obtain ⟨x, hx, hxy⟩ := reflect_derivation G K hK h hv
  change x ∈ expand K (u.map (mapSymbol Sum.inl)) at hx
  rw [expand_original] at hx
  exact (show x = u from hx) ▸ hxy

/-- **Regular right-hand sides stay context-free.** With finitely many nonterminals, a grammar
with one regular-expression right-hand side per nonterminal generates a context-free language.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 5 (Spring 2018),
Exercise 4, pp. 19–20 (PDF pp. 100–101), uses finite terminal and nonterminal alphabets;
the result here allows an arbitrary terminal type. See
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a proof that regular-expression productions do not enlarge the class of
terminal languages. The finite-nonterminal conversion and this context-freeness result are
proved here. -/
theorem isContextFree : G.language.IsContextFree := by
  obtain ⟨g, f, hstart, h⟩ := G.exists_cfg
  refine ⟨g, ?_⟩
  ext w
  change g.Derives [.nonterminal g.initial] (w.map Symbol.terminal) ↔
    G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
  simpa [hstart, List.map_map, Function.comp_def] using
    (h [.nonterminal G.initial] (w.map Symbol.terminal)).symm

end ExtendedContextFreeGrammar

end Cslib.Language
