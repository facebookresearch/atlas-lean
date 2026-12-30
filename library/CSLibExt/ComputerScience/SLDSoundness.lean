/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Logic.SLDResolution
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

/-!
# Soundness of SLD resolution

`sld_soundness` proves that the program entails every atom of the computed instance of an
SLD refutation. Every refutable ground goal consisting of one atom belongs to the least
Herbrand model when the language has a constant.
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

universe u v w

def atomFormula {L : FirstOrder.Language.{u, v}} (a : Atom L) : L.Formula ℕ :=
  a.predicate.formula a.args

def clauseFormula {L : FirstOrder.Language.{u, v}} (c : Clause L) : L.Formula ℕ :=
  (c.2.map atomFormula).foldr FirstOrder.Language.BoundedFormula.imp (atomFormula c.1)

def groundInstances {L : FirstOrder.Language.{u, v}} (P : Set (Clause L)) :
    Set (DefiniteClause (Atom L)) :=
  {c | ∃ cl ∈ P, ∃ σ : Substitution L, (∀ x, (σ x).varFinset = ∅) ∧
    c.head = cl.1.subst σ ∧ c.body = cl.2.map fun a ↦ a.subst σ}

section Helpers

open FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}} {P : Set (Clause L)}

-- Recover the head symbol and argument list from a curried application.
private def spine {C : Type*} : Unification.Term C → Option C × List (Unification.Term C)
  | .var _ => (none, [])
  | .const c => (some c, [])
  | .node l r => ((spine l).1, (spine l).2 ++ [r])

private lemma spine_fold {C : Type*} (xs : List (Unification.Term C))
    (t : Unification.Term C) :
    spine (xs.foldl Unification.Term.node t) = ((spine t).1, (spine t).2 ++ xs) := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih => simp [ih, spine]

private lemma encodeTerm_injective : Function.Injective (encodeTerm (L := L)) := by
  intro a
  induction a with
  | var x =>
    intro b h
    cases b with
    | var y => simpa [encodeTerm] using h
    | func g ys => simpa [encodeTerm, spine_fold, spine] using congrArg spine h
  | func f xs ih =>
    intro b h
    have e := congrArg spine h
    cases b with
    | var y => simp [encodeTerm, spine_fold, spine] at e
    | func g ys =>
      simp only [encodeTerm, spine_fold, spine, List.nil_append, Prod.mk.injEq,
        Option.some.injEq, Sum.inl.injEq] at e
      obtain ⟨he, ha⟩ := e
      cases he
      exact congrArg (Term.func f) (funext fun i ↦ ih i (congrFun (List.ofFn_injective ha) i))

private lemma encodeAtom_injective : Function.Injective (encodeAtom (L := L)) := by
  rintro ⟨n, p, xs⟩ ⟨m, q, ys⟩ h
  have e := congrArg spine h
  simp only [encodeAtom, spine_fold, spine, List.nil_append, Prod.mk.injEq,
    Option.some.injEq, Sum.inr.injEq] at e
  obtain ⟨he, ha⟩ := e
  cases he
  exact congrArg (Atom.mk n p) (funext fun i ↦
    encodeTerm_injective (congrFun (List.ofFn_injective ha) i))

private lemma subst_fold {C : Type*} (σ : Unification.Subst C)
    (xs : List (Unification.Term C)) (t : Unification.Term C) :
    (xs.foldl Unification.Term.node t).subst σ =
      (xs.map (Unification.Term.subst σ)).foldl Unification.Term.node (t.subst σ) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih _

private lemma encodeTerm_subst (σ : Substitution L) (t : L.Term ℕ) :
    encodeTerm (t.subst σ) = (encodeTerm t).subst (fun x ↦ encodeTerm (σ x)) := by
  induction t with
  | var => rfl
  | func f xs ih =>
    simp [Term.subst, encodeTerm, subst_fold, List.map_ofFn, Function.comp_def, ih]

private lemma encodeAtom_subst (σ : Substitution L) (a : Atom L) :
    encodeAtom (a.subst σ) = (encodeAtom a).subst (fun x ↦ encodeTerm (σ x)) := by
  simp [Atom.subst, encodeAtom, subst_fold, List.map_ofFn, Function.comp_def, encodeTerm_subst]

private lemma subst_twice (a : Atom L) (σ τ : Substitution L) :
    (a.subst σ).subst τ = a.subst (fun x ↦ (σ x).subst τ) := by
  have aux (t : L.Term ℕ) : (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
    induction t with
    | var => rfl
    | func f xs ih => simp [Term.subst, ih]
  simp [Atom.subst, aux]

private lemma subst_relabel (a : Atom L) (ρ : Equiv.Perm ℕ) (σ : Substitution L) :
    (a.relabel ρ).subst σ = a.subst (σ ∘ ρ) := by
  have aux (t : L.Term ℕ) : (t.relabel ρ).subst σ = t.subst (σ ∘ ρ) := by
    induction t with
    | var => rfl
    | func f xs ih => simp [Term.relabel, Term.subst, ih]
  simp [Atom.relabel, Atom.subst, aux]

private lemma subst_id (a : Atom L) : a.subst Term.var = a := by
  have aux (t : L.Term ℕ) : t.subst Term.var = t := by
    induction t with
    | var => rfl
    | func f xs ih => simp [Term.subst, ih]
  simp [Atom.subst, aux]

-- A predicate closed under all clause instances propagates backwards through a step.
private lemma step_back (R : Atom L → Prop)
    (closed : ∀ c ∈ P, ∀ σ : Substitution L,
      (∀ b ∈ c.2, R (b.subst σ)) → R (c.1.subst σ))
    (s : Step L) (hs : s.Valid P) (τ : Substitution L)
    (after : ∀ a ∈ s.after, R (a.subst τ)) :
    ∀ a ∈ s.before, R ((a.subst s.substitution).subst τ) := by
  obtain ⟨⟨c, hc, ρ, hv⟩, _, _, hu, hr⟩ := hs
  have eq : s.before[s.selected].subst s.substitution = s.input.1.subst s.substitution := by
    apply encodeAtom_injective
    rw [encodeAtom_subst, encodeAtom_subst]
    exact hu.1 _ (List.mem_singleton_self _)
  rw [hr, Step.resolvent] at after
  simp only [List.forall_mem_map, List.forall_mem_append] at after
  intro a ha
  rw [← List.take_append_drop s.selected.val s.before,
    List.drop_eq_getElem_cons s.selected.isLt, List.mem_append, List.mem_cons] at ha
  rcases ha with h | rfl | h
  · exact after.1.1 _ h
  · rw [show s.before[s.selected.val] = s.before[s.selected] from rfl, eq, subst_twice, hv]
    dsimp only
    rw [subst_relabel]
    apply closed c hc
    intro b hb
    have body := after.1.2
    rw [hv] at body
    simpa only [subst_twice, subst_relabel, Function.comp_def] using
      body _ (List.mem_map_of_mem (f := fun a ↦ a.relabel ρ) hb)
  · exact after.2 _ h

private lemma propagate (R : Atom L → Prop)
    (closed : ∀ c ∈ P, ∀ σ : Substitution L,
      (∀ b ∈ c.2, R (b.subst σ)) → R (c.1.subst σ))
    {q : Query L} {d : List (Step L)} (hd : Derivation P q d) (τ : Substitution L)
    (last : ∀ a ∈ terminal q d, R (a.subst τ)) :
    ∀ a ∈ q, R ((a.subst (composedSubstitution d)).subst τ) := by
  induction hd generalizing τ with
  | nil =>
    intro a ha
    rw [show composedSubstitution ([] : List (Step L)) = Term.var from rfl, subst_id]
    exact last a ha
  | @append d s _ link valid _ _ ih =>
    have lastStep : ∀ a ∈ s.after, R (a.subst τ) := by simpa [terminal] using last
    have prev := step_back R closed s valid τ lastStep
    rw [link] at prev
    simp only [subst_twice] at prev
    intro a ha
    simpa only [composedSubstitution, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← subst_twice] using ih _ prev a ha

private lemma success (R : Atom L → Prop)
    (closed : ∀ c ∈ P, ∀ σ : Substitution L,
      (∀ b ∈ c.2, R (b.subst σ)) → R (c.1.subst σ))
    {q : Query L} {d : List (Step L)} (hd : Successful P q d) :
    ∀ a ∈ computedInstance q d, R a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  simpa only [subst_id] using propagate R closed hd.1 Term.var (by simp [hd.2]) b hb

private lemma apply_clause {M : Type w} [L.Structure M] (v : ℕ → M)
    (a : Atom L) (bs : Query L)
    (h : (clauseFormula (a, bs)).Realize v)
    (hb : ∀ b ∈ bs, (atomFormula b).Realize v) : (atomFormula a).Realize v := by
  induction bs with
  | nil => exact h
  | cons b bs ih =>
    exact ih (Formula.realize_imp.mp h (hb b (by simp)))
      (fun c hc ↦ hb c (List.mem_cons_of_mem _ hc))

private lemma args_ground {n : ℕ} (xs : Fin n → L.Term ℕ)
    (h : (Finset.univ.biUnion fun i ↦ (xs i).varFinset) = ∅) (i : Fin n) :
    (xs i).varFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have mem : x ∈ Finset.univ.biUnion fun j ↦ (xs j).varFinset :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  rw [h] at mem
  exact Finset.notMem_empty x mem

private lemma ground_fixed (a : Atom L) (ha : a.vars = ∅) (σ : Substitution L) :
    a.subst σ = a := by
  have aux (t : L.Term ℕ) (ht : t.varFinset = ∅) : t.subst σ = t := by
    induction t with
    | var => simp [Term.varFinset] at ht
    | func f xs ih =>
      exact congrArg (Term.func f) (funext fun i ↦ ih i (args_ground xs ht i))
  simp [Atom.subst, fun i ↦ aux _ (args_ground a.args ha i)]

private lemma ground_subst (σ : Substitution L) (hσ : ∀ x, (σ x).varFinset = ∅)
    (t : L.Term ℕ) : (t.subst σ).varFinset = ∅ := by
  induction t with
  | var x => exact hσ x
  | func f xs ih => simp [Term.subst, Term.varFinset, ih, Finset.eq_empty_iff_forall_notMem]

end Helpers

/-- **Soundness of SLD resolution.** If a definite program `P` has an SLD refutation of the goal
`← Q₀` with computed instance `Q₀θ`, then every atom of `Q₀θ` is a logical consequence of `P`:
each atom holds, under every assignment of its variables, in every model of `P` with nonempty
domain. In particular, over a signature with at least one constant symbol, every ground atom with
an SLD refutation lies in the least Herbrand model `M_P`.

Sources: H. Strass (based on slides by M. Thielscher), *Correctness of SLD Resolution*, Lecture 4
of Foundations of Logic Programming, TU Dresden, 2026, Theorem 4.4,
`https://iccl.inf.tu-dresden.de/w/images/3/33/FLP2026-04.pdf`;
H. Strass (based on slides by M. Thielscher), *Least Herbrand Models*, Lecture 5 of Foundations
of Logic Programming, TU Dresden, 2026, Theorems 4.29 and 4.37,
`https://iccl.inf.tu-dresden.de/w/images/8/8b/FLP2026-05.pdf`;
J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987;
K. R. Apt, *From Logic Programming to Prolog*, Prentice Hall, 1997. -/
public theorem sld_soundness (L : FirstOrder.Language.{u, v}) (P : Set (Clause L)) :
    (∀ (Q₀ : Query L) (d : List (Step L)), Successful P Q₀ d →
      ∀ (M : Type w) [L.Structure M] [Nonempty M],
        (∀ c ∈ P, ∀ v : ℕ → M, (clauseFormula c).Realize v) →
        ∀ A ∈ computedInstance Q₀ d, ∀ v : ℕ → M, (atomFormula A).Realize v)
    ∧ ∀ [Nonempty L.Constants] (A : Atom L), A.vars = ∅ →
      (∃ d : List (Step L), Successful P [A] d) → A ∈ leastModel (groundInstances P)
    := by
  constructor
  · intro q d hd M _ _ model a ha v
    refine success (fun b ↦ (atomFormula b).Realize v) ?_ hd a ha
    intro c hc σ hb
    simp only [atomFormula, Atom.subst, FirstOrder.Language.Formula.realize_rel,
      FirstOrder.Language.Term.realize_subst] at hb ⊢
    apply (FirstOrder.Language.Formula.realize_rel.mp
      (apply_clause (fun x ↦ (σ x).realize v) c.1 c.2 (model c hc _) ?_))
    intro b h
    exact FirstOrder.Language.Formula.realize_rel.mpr (hb b h)
  · rintro ⟨k⟩ a ha ⟨d, hd⟩
    let γ : Substitution L := fun _ ↦ .func k Fin.elim0
    have hg : ∀ x, (γ x).varFinset = ∅ := by
      simp [γ, FirstOrder.Language.Term.varFinset]
    apply Set.mem_sInter.mpr
    intro I hI
    change IsModel (groundInstances P) I at hI
    have result : ∀ b ∈ computedInstance [a] d, b.subst γ ∈ I := by
      refine success (fun b ↦ b.subst γ ∈ I) ?_ hd
      intro c hc σ hb
      simp only [subst_twice] at hb ⊢
      let τ : Substitution L := fun x ↦ (σ x).subst γ
      refine hI ⟨c.1.subst τ, c.2.map fun b ↦ b.subst τ⟩
        ⟨c, hc, τ, fun x ↦ ground_subst γ hg (σ x), rfl, rfl⟩ ?_
      simpa only [List.forall_mem_map] using hb
    simpa only [ground_fixed a ha] using
      result _ (List.mem_map_of_mem (f := fun b ↦ b.subst (composedSubstitution d))
        (List.mem_singleton_self a))

end Cslib.LogicProgramming.SLD
