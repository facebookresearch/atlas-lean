/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Pomset.Automaton
public import CSLibExt.Computability.Automata.Pomset.Grammar
import Mathlib.Data.Set.Finite.Basic

/-!
# Every spr-expression is recognized by a well-nested pomset automaton

Kappé, Brunet, Luttik, Silva and Zanasi, *On series-parallel pomset languages: rationality,
context-freeness and automata*, J. Log. Algebr. Methods Program. 103 (2019), 130–153,
Theorem 5.23, <https://arxiv.org/abs/1812.03058v2>: every spr-expression is recognized at a
state of a well-nested, finitely supported pomset automaton.

The proof uses a syntactic automaton whose states are the expressions themselves, with `zero` as
the rejecting sink and `one` as the accepting terminal. A fork whose right branch is `one` reads
exactly the language of its left branch, because `u ∥ 1 = u`.
A live branch is an immediate subexpression, the auxiliary terminal `one`, or the parallel star
itself on its right branch.
-/

@[expose] public section

namespace Cslib.Pomset

universe u

/-- Sequential composition of pomsets is associative. -/
private theorem seq_assoc {α : Type*} (u v w : Pom α) : seq (seq u v) w = seq u (seq v w) := by
  induction u using Quotient.inductionOn with | _ u =>
  induction v using Quotient.inductionOn with | _ v =>
  induction w using Quotient.inductionOn with | _ w =>
  refine Quotient.sound ⟨OrderIso.sumLexAssoc u.Event v.Event w.Event, ?_⟩
  intro i
  change Lex (u.Event ⊕ v.Event) ⊕ w.Event at i
  cases i with
  | inl i =>
    change u.Event ⊕ v.Event at i
    cases i with
    | inl => rfl
    | inr => rfl
  | inr => rfl

namespace SynPA

variable {α : Type u}

/-- The accepting states: `one` and both iterations. -/
private def IsFinal : Expr α → Prop
  | .zero => False
  | .one => True
  | .letter _ => False
  | .union _ _ => False
  | .seq _ _ => False
  | .par _ _ => False
  | .star _ => True
  | .parallelStar _ => True

open Classical in
/-- Only a letter state has a live letter transition, to `one`. -/
private noncomputable def delta : Expr α → α → Expr α
  | .zero, _ => .zero
  | .one, _ => .zero
  | .letter b, a => if a = b then .one else .zero
  | .union _ _, _ => .zero
  | .seq _ _, _ => .zero
  | .par _ _, _ => .zero
  | .star _, _ => .zero
  | .parallelStar _, _ => .zero

open Classical in
/-- A live branch is an immediate subexpression, the auxiliary terminal `one`, or the parallel
star itself on its right branch. -/
private noncomputable def gamma : Expr α → Expr α → Expr α → Expr α
  | .zero, _, _ => .zero
  | .one, _, _ => .zero
  | .letter _, _, _ => .zero
  | .union e f, r, s => if (r = e ∨ r = f) ∧ s = .one then .one else .zero
  | .seq e f, r, s => if r = e ∧ s = .one then f else .zero
  | .par e f, r, s => if r = e ∧ s = f then .one else .zero
  | .star e, r, s => if r = e ∧ s = .one then .star e else .zero
  | .parallelStar e, r, s => if r = e ∧ s = .parallelStar e then .one else .zero

/-- The syntactic pomset automaton on expressions. -/
private noncomputable def pa (α : Type u) : PA (Expr α) α where
  final := {e | IsFinal e}
  delta := delta
  gamma := gamma

/-- `zero` is the rejecting sink and `one` the accepting terminal. -/
private noncomputable def terminals : (pa α).Terminals where
  sink := .zero
  finish := .one
  sink_rejects := id
  finish_accepts := trivial
  sink_letter _ := rfl
  finish_letter _ := rfl
  sink_fork _ _ := rfl
  finish_fork _ _ := rfl

private theorem empty_mem_of_final {x : Expr α} (hx : x ∈ (pa α).final) : empty ∈ x.denote := by
  cases x with
  | one => exact Set.mem_singleton _
  | star e => exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩
  | parallelStar e => exact Set.mem_iUnion.mpr ⟨0, Set.mem_singleton _⟩
  | _ => exact hx.elim

/-- A trace from `p` to `x` followed by any pomset denoted by `x` is denoted by `p`. -/
private theorem trace_denote {p x : Expr α} {w : Pom α} (h : (pa α).Trace p w x) :
    ∀ z ∈ x.denote, seq w z ∈ p.denote := by
  induction h with
  | empty q => intro z hz; simpa using hz
  | letter q a =>
    intro z hz
    cases q with
    | letter b =>
      by_cases hab : a = b
      · subst hab
        simp [pa, delta, Expr.denote] at hz
        simp [hz, Expr.denote]
      · simp [pa, delta, hab, Expr.denote] at hz
    | _ => simp [pa, delta, Expr.denote] at hz
  | seq _ _ ih jh => intro z hz; rw [seq_assoc]; exact ih _ (jh _ hz)
  | @fork r s r' s' u v q _ hr' _ hs' ih jh =>
    have hu : u ∈ r.denote := by simpa using ih _ (empty_mem_of_final hr')
    have hv : v ∈ s.denote := by simpa using jh _ (empty_mem_of_final hs')
    intro z hz
    cases q with
    | union e f =>
      simp only [pa, gamma] at hz
      split_ifs at hz with hc
      · obtain ⟨hr, rfl⟩ := hc
        simp only [Expr.denote, Set.mem_singleton_iff] at hz hv
        rw [hz, hv, seq_empty, par_empty]
        rcases hr with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr hu
      · simp [Expr.denote] at hz
    | seq e f =>
      simp only [pa, gamma] at hz
      split_ifs at hz with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Expr.denote, Set.mem_singleton_iff] at hv
        rw [hv, par_empty]
        exact ⟨u, hu, z, hz, rfl⟩
      · simp [Expr.denote] at hz
    | par e f =>
      simp only [pa, gamma] at hz
      split_ifs at hz with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Expr.denote, Set.mem_singleton_iff] at hz
        rw [hz, seq_empty]
        exact ⟨u, hu, v, hv, rfl⟩
      · simp [Expr.denote] at hz
    | star e =>
      simp only [pa, gamma] at hz
      split_ifs at hz with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Expr.denote, Set.mem_singleton_iff] at hv
        rw [hv, par_empty]
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨n + 1, u, hu, z, hn, rfl⟩
      · simp [Expr.denote] at hz
    | parallelStar e =>
      simp only [pa, gamma] at hz
      split_ifs at hz with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [Expr.denote, Set.mem_singleton_iff] at hz
        rw [hz, seq_empty]
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion.mpr ⟨n + 1, u, hu, v, hn, rfl⟩
      · simp [Expr.denote] at hz
    | _ => simp [pa, gamma, Expr.denote] at hz

/-- A fork whose right branch is the terminal state reads exactly the left branch. -/
private theorem trace_call {q r x : Expr α} {u : Pom α} (hu : u ∈ (pa α).language r)
    (hx : gamma q r .one = x) : (pa α).Trace q u x := by
  obtain ⟨r', hr', h⟩ := hu
  have := PA.Trace.fork q h hr' (PA.Trace.empty .one) (show IsFinal (α := α) .one from trivial)
  rw [par_empty] at this
  rw [← hx]
  exact this

private theorem iterate_seq_subset (e : Expr α) (he : e.denote ⊆ (pa α).language e) (n : ℕ) :
    iterate seq e.denote n ⊆ (pa α).language (.star e) := by
  induction n with
  | zero =>
    rintro _ rfl
    exact ⟨.star e, trivial, .empty _⟩
  | succ n ih =>
    rintro _ ⟨u, hu, w, hw, rfl⟩
    obtain ⟨x, hx, h⟩ := ih hw
    exact ⟨x, hx, .seq (trace_call (he hu) (by simp [gamma])) h⟩

private theorem iterate_par_subset (e : Expr α) (he : e.denote ⊆ (pa α).language e) (n : ℕ) :
    iterate par e.denote n ⊆ (pa α).language (.parallelStar e) := by
  induction n with
  | zero =>
    rintro _ rfl
    exact ⟨.parallelStar e, trivial, .empty _⟩
  | succ n ih =>
    rintro _ ⟨u, hu, w, hw, rfl⟩
    obtain ⟨r', hr', h⟩ := he hu
    obtain ⟨s', hs', k⟩ := ih hw
    have := PA.Trace.fork (.parallelStar e) h hr' k hs'
    exact ⟨_, by simp [pa, gamma, IsFinal], this⟩

/-- Every pomset denoted by an expression is accepted at that expression. -/
private theorem denote_subset (e : Expr α) : e.denote ⊆ (pa α).language e := by
  induction e with
  | zero => exact fun _ h => h.elim
  | one => rintro _ rfl; exact ⟨.one, trivial, .empty _⟩
  | letter a =>
    rintro _ rfl
    have := PA.Trace.letter (A := pa α) (.letter a) a
    exact ⟨_, by simp [pa, delta, IsFinal], this⟩
  | union e f ih jh =>
    rintro u (hu | hu)
    · exact ⟨.one, trivial, trace_call (ih hu) (by simp [gamma])⟩
    · exact ⟨.one, trivial, trace_call (jh hu) (by simp [gamma])⟩
  | seq e f ih jh =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨x, hx, h⟩ := jh hv
    exact ⟨x, hx, .seq (trace_call (ih hu) (by simp [gamma])) h⟩
  | par e f ih jh =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨r', hr', h⟩ := ih hu
    obtain ⟨s', hs', k⟩ := jh hv
    have := PA.Trace.fork (.par e f) h hr' k hs'
    exact ⟨_, by simp [pa, gamma, IsFinal], this⟩
  | star e ih =>
    intro u hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact iterate_seq_subset e ih n hn
  | parallelStar e ih =>
    intro u hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact iterate_par_subset e ih n hn

private theorem language_eq (e : Expr α) : (pa α).language e = e.denote := by
  refine Set.Subset.antisymm ?_ (denote_subset e)
  rintro u ⟨x, hx, h⟩
  simpa using trace_denote h _ (empty_mem_of_final hx)

/-- The subexpressions of an expression, including itself. -/
private def subs : Expr α → Set (Expr α)
  | .zero => {.zero}
  | .one => {.one}
  | .letter a => {.letter a}
  | .union e f => insert (.union e f) (subs e ∪ subs f)
  | .seq e f => insert (.seq e f) (subs e ∪ subs f)
  | .par e f => insert (.par e f) (subs e ∪ subs f)
  | .star e => insert (.star e) (subs e)
  | .parallelStar e => insert (.parallelStar e) (subs e)

/-- The number of constructors of an expression. -/
private def size : Expr α → ℕ
  | .zero => 1
  | .one => 1
  | .letter _ => 1
  | .union e f => size e + size f + 1
  | .seq e f => size e + size f + 1
  | .par e f => size e + size f + 1
  | .star e => size e + 1
  | .parallelStar e => size e + 1

private theorem one_le_size (e : Expr α) : 1 ≤ size e := by
  cases e <;> simp [size]

private theorem mem_subs_self (e : Expr α) : e ∈ subs e := by
  cases e <;> simp [subs]

private theorem subs_finite (e : Expr α) : (subs e).Finite := by
  induction e with
  | zero => exact Set.finite_singleton _
  | one => exact Set.finite_singleton _
  | letter a => exact Set.finite_singleton _
  | union e f ih jh => exact (ih.union jh).insert _
  | seq e f ih jh => exact (ih.union jh).insert _
  | par e f ih jh => exact (ih.union jh).insert _
  | star e ih => exact ih.insert _
  | parallelStar e ih => exact ih.insert _

private theorem subs_trans {x e : Expr α} (hx : x ∈ subs e) : subs x ⊆ subs e := by
  induction e with
  | zero => rw [Set.mem_singleton_iff.mp hx]
  | one => rw [Set.mem_singleton_iff.mp hx]
  | letter a => rw [Set.mem_singleton_iff.mp hx]
  | union e f ih jh =>
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · exact (ih hx).trans (fun y hy => Or.inr (Or.inl hy))
    · exact (jh hx).trans (fun y hy => Or.inr (Or.inr hy))
  | seq e f ih jh =>
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · exact (ih hx).trans (fun y hy => Or.inr (Or.inl hy))
    · exact (jh hx).trans (fun y hy => Or.inr (Or.inr hy))
  | par e f ih jh =>
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · exact (ih hx).trans (fun y hy => Or.inr (Or.inl hy))
    · exact (jh hx).trans (fun y hy => Or.inr (Or.inr hy))
  | star e ih =>
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (ih hx).trans (fun y hy => Or.inr hy)
  | parallelStar e ih =>
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (ih hx).trans (fun y hy => Or.inr hy)

private theorem size_le_of_mem_subs {x e : Expr α} (hx : x ∈ subs e) : size x ≤ size e := by
  induction e with
  | zero => rw [Set.mem_singleton_iff.mp hx]
  | one => rw [Set.mem_singleton_iff.mp hx]
  | letter a => rw [Set.mem_singleton_iff.mp hx]
  | union e f ih jh =>
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · have := ih hx; simp only [size]; omega
    · have := jh hx; simp only [size]; omega
  | seq e f ih jh =>
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · have := ih hx; simp only [size]; omega
    · have := jh hx; simp only [size]; omega
  | par e f ih jh =>
    rcases hx with rfl | hx | hx
    · exact le_rfl
    · have := ih hx; simp only [size]; omega
    · have := jh hx; simp only [size]; omega
  | star e ih =>
    rcases hx with rfl | hx
    · exact le_rfl
    · have := ih hx; simp only [size]; omega
  | parallelStar e ih =>
    rcases hx with rfl | hx
    · exact le_rfl
    · have := ih hx; simp only [size]; omega

/-- A finite superset of the states reachable from `e`: its subexpressions together with both
terminals. -/
private def closure (e : Expr α) : Set (Expr α) := insert .zero (insert .one (subs e))

private theorem closure_trans {x e : Expr α} (hx : x ∈ closure e) : closure x ⊆ closure e := by
  rcases hx with rfl | rfl | hx
  · rintro y (rfl | rfl | hy)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Set.mem_singleton_iff.mp hy)
  · rintro y (rfl | rfl | hy)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hy))
  · rintro y (rfl | rfl | hy)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (subs_trans hx hy))

private theorem zero_mem_closure (e : Expr α) : Expr.zero ∈ closure e := Or.inl rfl

private theorem one_mem_closure (e : Expr α) : Expr.one ∈ closure e := Or.inr (Or.inl rfl)

private theorem mem_closure_of_mem_subs {x e : Expr α} (h : x ∈ subs e) : x ∈ closure e :=
  Or.inr (Or.inr h)

private theorem gamma_mem_closure (q r s : Expr α) : gamma q r s ∈ closure q := by
  cases q with
  | seq e f =>
    simp only [gamma]
    split_ifs
    · exact mem_closure_of_mem_subs (Or.inr (Or.inr (mem_subs_self f)))
    · exact zero_mem_closure _
  | star e =>
    simp only [gamma]
    split_ifs
    · exact mem_closure_of_mem_subs (Or.inl rfl)
    · exact zero_mem_closure _
  | _ =>
    simp only [gamma]
    (try split_ifs) <;> first | exact zero_mem_closure _ | exact one_mem_closure _

private theorem mem_closure_of_live {q r s : Expr α} (h : gamma q r s ≠ .zero) :
    r ∈ closure q ∧ s ∈ closure q := by
  cases q with
  | union e f =>
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨hr | hr, rfl⟩ := hc <;> subst hr
      · exact ⟨mem_closure_of_mem_subs (Or.inr (Or.inl (mem_subs_self _))), one_mem_closure _⟩
      · exact ⟨mem_closure_of_mem_subs (Or.inr (Or.inr (mem_subs_self _))), one_mem_closure _⟩
    · exact (h rfl).elim
  | seq e f =>
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact ⟨mem_closure_of_mem_subs (Or.inr (Or.inl (mem_subs_self _))), one_mem_closure _⟩
    · exact (h rfl).elim
  | par e f =>
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact ⟨mem_closure_of_mem_subs (Or.inr (Or.inl (mem_subs_self _))),
        mem_closure_of_mem_subs (Or.inr (Or.inr (mem_subs_self _)))⟩
    · exact (h rfl).elim
  | star e =>
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact ⟨mem_closure_of_mem_subs (Or.inr (mem_subs_self _)), one_mem_closure _⟩
    · exact (h rfl).elim
  | parallelStar e =>
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact ⟨mem_closure_of_mem_subs (Or.inr (mem_subs_self _)),
        mem_closure_of_mem_subs (Or.inl rfl)⟩
    · exact (h rfl).elim
  | _ => exact (h rfl).elim

private theorem mem_closure_of_directDependency {x q : Expr α}
    (h : (pa α).DirectDependency .zero x q) : x ∈ closure q := by
  cases h with
  | letter q a =>
    cases q <;> simp only [pa, delta] <;> (try split_ifs) <;> simp [closure]
  | join q r s => exact gamma_mem_closure q r s
  | left q r s h => exact (mem_closure_of_live h).1
  | right q r s h => exact (mem_closure_of_live h).2

private theorem mem_closure_of_depends {x q : Expr α} (h : (pa α).Depends .zero x q) :
    x ∈ closure q := by
  induction h with
  | refl => exact Or.inr (Or.inr (mem_subs_self _))
  | tail _ hbc ih => exact closure_trans (mem_closure_of_directDependency hbc) ih

/-- If `size r < size q`, then `q` is not in the downward support of `r`. -/
private theorem not_depends_of_size_lt {q r : Expr α} (h : size r < size q) :
    ¬ (pa α).Depends .zero q r := by
  intro hd
  have := one_le_size r
  rcases mem_closure_of_depends hd with rfl | rfl | hq
  · simp [size] at h; omega
  · simp [size] at h; omega
  · have := size_le_of_mem_subs hq; omega

/-- Live fork branches of a state other than a parallel star are strictly smaller. -/
private theorem size_lt_of_live {q r s : Expr α} (hq : ∀ e, q ≠ .parallelStar e)
    (h : gamma q r s ≠ .zero) : size r < size q ∧ size s < size q := by
  cases q with
  | zero => exact (h rfl).elim
  | one => exact (h rfl).elim
  | letter _ => exact (h rfl).elim
  | union e f =>
    have := one_le_size e
    have := one_le_size f
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨hr | hr, rfl⟩ := hc <;> subst hr <;> simp only [size] <;> omega
    · exact (h rfl).elim
  | seq e f =>
    have := one_le_size e
    have := one_le_size f
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [size]
      omega
    · exact (h rfl).elim
  | par e f =>
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [size]
      omega
    · exact (h rfl).elim
  | star e =>
    have := one_le_size e
    simp only [gamma] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [size]
      omega
    · exact (h rfl).elim
  | parallelStar e => exact (hq e rfl).elim

private theorem wellNested : (pa α).WellNested terminals := by
  intro q
  by_cases hq : ∀ e, q ≠ .parallelStar e
  · left
    intro r s h
    obtain ⟨hr, hs⟩ := size_lt_of_live hq h
    exact ⟨⟨.single (.left q r s h), not_depends_of_size_lt hr⟩,
      ⟨.single (.right q r s h), not_depends_of_size_lt hs⟩⟩
  · simp only [not_forall, not_not] at hq
    obtain ⟨e, rfl⟩ := hq
    have hlive : gamma (.parallelStar e) e (.parallelStar e) ≠ .zero := by simp [gamma]
    have hlt : size e < size (Expr.parallelStar e) := by simp [size]
    right
    refine ⟨trivial, fun hseq => ?_, fun _ => rfl, fun r s h => ?_⟩
    · exact (hseq e (.parallelStar e) hlive).2.2 .refl
    · have hc : r = e ∧ s = .parallelStar e := by
        by_contra hc
        have hz : gamma (.parallelStar e) r s = .zero := by
          simp only [gamma]
          split_ifs
          rfl
        exact h hz
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, ⟨.single (.left _ _ _ h), not_depends_of_size_lt hlt⟩, by simp [pa, gamma]; rfl⟩

private theorem finitelySupported : (pa α).FinitelySupported terminals.sink := fun q => by
  have hf : (closure q).Finite := ((subs_finite q).insert _).insert _
  exact hf.subset fun _ h => mem_closure_of_depends h

end SynPA

/-- Theorem 5.23: every spr-expression is recognized at a state of a well-nested, finitely
supported PA. -/
public theorem exists_wellNested_of_expression {α : Type u} [Finite α] (e : Expr α) :
    ∃ (Q : Type u) (A : PA Q α) (t : A.Terminals) (q : Q),
      A.WellNested t ∧ A.FinitelySupported t.sink ∧ A.language q = e.denote :=
  ⟨Expr α, SynPA.pa α, SynPA.terminals, e, SynPA.wellNested, SynPA.finitelySupported,
    SynPA.language_eq e⟩

end Cslib.Pomset
