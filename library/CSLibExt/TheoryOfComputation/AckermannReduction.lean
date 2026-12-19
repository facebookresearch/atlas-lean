/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.AckermannReduction

/-!
# Ackermann's reduction from uninterpreted functions to equality logic

`Cslib.Logic.AckermannWanted.ackermann_reduction` proves the validity and satisfiability
correspondences for quantifier-free formulas with uninterpreted functions in nonempty domains,
assuming decidable equality of function symbols at each arity. A structure gives a consistent
flattened assignment. Conversely, a consistent assignment determines function values on the
observed applications; nonemptiness supplies a value for all other argument tuples.

## Main results

* `Cslib.Logic.AckermannWanted.ackermann_reduction`: validity is equivalent to validity of the
  implication from the Ackermann constraints, and satisfiability is equivalent to satisfiability
  of the flattened formula conjoined with those constraints.

## References

* D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed.,
  Springer, 2016, Chapter 4 (Equality Logic and Uninterpreted Functions).
* R. E. Bryant, S. German and M. N. Velev, "Processor verification using efficient reductions
  of the logic of uninterpreted functions to propositional logic", ACM Transactions on
  Computational Logic 2(1):93-134, 2001, Section 4.3.1, `https://arxiv.org/abs/cs/9910014`.
-/

@[expose] public section

namespace Cslib.Logic.AckermannWanted

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cslib.Logic.Ackermann

private def liftAssignment {L : Language} {α D : Type} [L.Structure D] (v : α → D) :
    α ⊕ L.Term α → D := Sum.elim v (Term.realize v)

private theorem lift_flat {L : Language} {α D : Type} [L.Structure D] (v : α → D)
    (t : L.Term α) : liftAssignment v (Term.flat t) = t.realize v := by
  cases t <;> rfl

private theorem lift_formula {L : Language} {α D : Type} [L.Structure D] (v : α → D)
    (φ : UFFormula L α) : φ.flat.Realize (liftAssignment v) ↔ φ.Realize v := by
  induction φ with
  | falsum => rfl
  | equal s t => simp only [UFFormula.flat, EqFormula.Realize, UFFormula.Realize, lift_flat]
  | imp φ ψ ihφ ihψ => simp only [UFFormula.flat, EqFormula.Realize, UFFormula.Realize, ihφ, ihψ]

private theorem lift_constraint {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α D : Type} [L.Structure D] (v : α → D) (s t : L.Term α)
    (c : EqFormula (α ⊕ L.Term α)) (hc : ackermannConstraint s t = some c) :
    c.Realize (liftAssignment v) := by
  cases s with
  | var a => simp [ackermannConstraint] at hc
  | @func n f ss =>
    cases t with
    | var a => simp [ackermannConstraint] at hc
    | @func m g ts =>
      simp only [ackermannConstraint] at hc
      split at hc
      · rename_i h
        rcases Sigma.mk.inj_iff.mp h with ⟨hn, hf⟩
        cases hn
        cases hf
        simp only [Fin.cast_refl, Option.some.injEq] at hc
        subst c
        intro ha
        change funMap f (fun i => (ss i).realize v) = funMap f (fun i => (ts i).realize v)
        apply congrArg (funMap f)
        funext i
        simpa only [EqFormula.Realize, lift_flat, id_eq] using
          (EqFormula.realize_conj _ _).mp ha _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      · simp at hc

private theorem lift_constraints {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α D : Type} [L.Structure D] (v : α → D) (φ : UFFormula L α) :
    (EqFormula.conj φ.ackermannConstraints).Realize (liftAssignment v) := by
  apply (EqFormula.realize_conj _ _).mpr
  intro c hc
  rcases List.mem_filterMap.mp hc with ⟨o, ho, he⟩
  rcases List.mem_flatMap.mp ho with ⟨s, _, ho⟩
  rcases List.mem_map.mp ho with ⟨t, _, ht⟩
  exact lift_constraint v s t c (ht.trans he)

private theorem constraint_mem {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α : Type} (φ : UFFormula L α) (s t : L.Term α)
    (hs : s ∈ φ.apps) (ht : t ∈ φ.apps) (c : EqFormula (α ⊕ L.Term α))
    (hc : ackermannConstraint s t = some c) : c ∈ φ.ackermannConstraints := by
  apply List.mem_filterMap.mpr
  refine ⟨some c, ?_, rfl⟩
  apply List.mem_flatMap.mpr
  exact ⟨s, hs, List.mem_map.mpr ⟨t, ht, hc⟩⟩

@[instance_reducible]
private noncomputable def rebuild {L : Language} {α D : Type} [Nonempty D]
    (S : List (L.Term α)) (w : α ⊕ L.Term α → D) : L.Structure D := by
  classical
  exact {
    funMap := fun {n} f xs =>
      if h : ∃ ts : Fin n → L.Term α,
          Term.func f ts ∈ S ∧ ∀ i, w (Term.flat (ts i)) = xs i then
        w (.inr (Term.func f h.choose))
      else Classical.choice inferInstance
    RelMap := fun _ _ => False }

private theorem rebuild_application {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α D : Type} [Nonempty D] (φ : UFFormula L α) (w : α ⊕ L.Term α → D)
    (hw : (EqFormula.conj φ.ackermannConstraints).Realize w)
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (ht : Term.func f ts ∈ φ.apps) :
    @funMap L D (rebuild φ.apps w) n f (fun i => w (Term.flat (ts i))) =
      w (.inr (Term.func f ts)) := by
  classical
  have h : ∃ ss : Fin n → L.Term α,
      Term.func f ss ∈ φ.apps ∧ ∀ i, w (Term.flat (ss i)) = w (Term.flat (ts i)) :=
    ⟨ts, ht, fun _ => rfl⟩
  change (if h : ∃ ss : Fin n → L.Term α,
      Term.func f ss ∈ φ.apps ∧ ∀ i, w (Term.flat (ss i)) = w (Term.flat (ts i)) then
    w (.inr (Term.func f h.choose)) else Classical.choice inferInstance) = _
  rw [dite_eq_left h]
  have hc : (EqFormula.imp
      (EqFormula.conj (List.ofFn fun i : Fin n =>
        EqFormula.equal (Term.flat (h.choose i)) (Term.flat (ts i))))
      (EqFormula.equal (.inr (Term.func f h.choose)) (.inr (Term.func f ts)))).Realize w :=
    (EqFormula.realize_conj _ _).mp hw _
    (constraint_mem φ (Term.func f h.choose) (Term.func f ts) h.choose_spec.1 ht _
      (by simp [ackermannConstraint]))
  apply hc
  apply (EqFormula.realize_conj _ _).mpr
  intro c hc
  rcases List.mem_ofFn.mp hc with ⟨i, rfl⟩
  exact h.choose_spec.2 i

private theorem rebuild_term {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α D : Type} [Nonempty D] (φ : UFFormula L α) (w : α ⊕ L.Term α → D)
    (hw : (EqFormula.conj φ.ackermannConstraints).Realize w) (t : L.Term α)
    (ht : ∀ s ∈ Term.apps t, s ∈ φ.apps) :
    @Term.realize L D (rebuild φ.apps w) α (fun a => w (.inl a)) t = w (Term.flat t) := by
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    have hts (i : Fin n) : ∀ s ∈ Term.apps (ts i), s ∈ φ.apps := by
      intro s hs
      apply ht s
      apply List.mem_cons_of_mem
      apply List.mem_flatten.mpr
      exact ⟨Term.apps (ts i), List.mem_ofFn.mpr ⟨i, rfl⟩, hs⟩
    change @funMap L D (rebuild φ.apps w) n f
      (fun i => @Term.realize L D (rebuild φ.apps w) α (fun a => w (.inl a)) (ts i)) = _
    simp_rw [ih _ (hts _)]
    exact rebuild_application φ w hw f ts (ht _ (by simp [Term.apps]))

private theorem rebuild_formula {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α D : Type} [Nonempty D] (φ : UFFormula L α) (w : α ⊕ L.Term α → D)
    (hw : (EqFormula.conj φ.ackermannConstraints).Realize w) (ψ : UFFormula L α)
    (hψ : ∀ s ∈ ψ.apps, s ∈ φ.apps) :
    @UFFormula.Realize L α D (rebuild φ.apps w) (fun a => w (.inl a)) ψ ↔
      ψ.flat.Realize w := by
  induction ψ with
  | falsum => rfl
  | equal s t =>
    have hs : ∀ a ∈ Term.apps s, a ∈ φ.apps :=
      fun a ha => hψ a (List.mem_append_left _ ha)
    have ht : ∀ a ∈ Term.apps t, a ∈ φ.apps :=
      fun a ha => hψ a (List.mem_append_right _ ha)
    simp only [UFFormula.Realize, UFFormula.flat, EqFormula.Realize,
      rebuild_term φ w hw s hs, rebuild_term φ w hw t ht]
  | imp ψ χ ihψ ihχ =>
    have h₁ : ∀ a ∈ ψ.apps, a ∈ φ.apps :=
      fun a ha => hψ a (List.mem_append_left _ ha)
    have h₂ : ∀ a ∈ χ.apps, a ∈ φ.apps :=
      fun a ha => hψ a (List.mem_append_right _ ha)
    simp only [UFFormula.Realize, UFFormula.flat, EqFormula.Realize, ihψ h₁, ihχ h₂]

/-- **Ackermann's reduction from uninterpreted functions to equality logic**: let `φ` be a
quantifier-free formula of equality logic with uninterpreted functions (`UFFormula`), whose
terms are the terms `L.Term α` of a first-order language `L`. Let `φ^flat` (`UFFormula.flat`)
be the formula of pure equality logic obtained by replacing every application by a fresh
variable, and let the constraints (`UFFormula.ackermannConstraints`) be the
functional-consistency implications `(⋀ᵢ s'ᵢ = t'ᵢ) → c = c'` for every ordered pair of
applications of the same function symbol, where `s'ᵢ` and `t'ᵢ` are the flattened arguments
and `c`, `c'` the fresh variables of the two applications. Then `φ` is valid exactly when the
implication from the conjunction of all the constraints to `φ^flat` is valid, and `φ^flat`
together with the constraints is satisfiable exactly when `φ` is. Domains are nonempty, as is
standard.
Sources: D. Kroening and O. Strichman, Decision Procedures: An Algorithmic Point of
View, 2nd ed., Springer, 2016, Chapter 4 (Equality Logic and Uninterpreted Functions);
R. E. Bryant, S. German and M. N. Velev, "Processor verification using efficient reductions
of the logic of uninterpreted functions to propositional logic", ACM Transactions on
Computational Logic 2(1):93-134, 2001, Section 4.3.1, `https://arxiv.org/abs/cs/9910014`. -/
public theorem ackermann_reduction {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α : Type} (φ : UFFormula L α) :
    (UFValid φ ↔
      EqValid (EqFormula.imp (EqFormula.conj φ.ackermannConstraints) φ.flat)) ∧
    (UFSat φ ↔
      EqSat (EqFormula.and φ.flat (EqFormula.conj φ.ackermannConstraints)))
    := by
  constructor
  · constructor
    · intro hv D _ w hw
      let : L.Structure D := rebuild φ.apps w
      exact (rebuild_formula φ w hw φ (fun _ h => h)).mp (hv D (fun a => w (.inl a)))
    · intro hv D _ _ v
      exact (lift_formula v φ).mp (hv D (liftAssignment v) (lift_constraints v φ))
  · constructor
    · rintro ⟨D, hD, str, v, hv⟩
      let := hD
      let := str
      refine ⟨D, hD, liftAssignment v, (EqFormula.realize_and _ _ _).mpr ?_⟩
      exact ⟨(lift_formula v φ).mpr hv, lift_constraints v φ⟩
    · rintro ⟨D, hD, w, hw⟩
      let := hD
      obtain ⟨hf, hc⟩ := (EqFormula.realize_and _ _ _).mp hw
      exact ⟨D, hD, rebuild φ.apps w, fun a => w (.inl a),
        (rebuild_formula φ w hc φ (fun _ h => h)).mpr hf⟩

end Cslib.Logic.AckermannWanted
