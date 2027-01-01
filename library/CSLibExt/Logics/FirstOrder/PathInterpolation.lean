/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Symbols
public import Mathlib.ModelTheory.Equivalence
import CSLibExt.Logics.FirstOrder.CraigInterpolation

/-!
# Inductive sequence interpolants for infeasible paths

A first-order path has `n + 1` transitions. At each cut we name the free variables by fresh
constants before comparing vocabularies, so that the time of an occurrence matters even when
the underlying program variable is the same.

An inductive sequence interpolant rules out a run from the initial condition to the error
condition in any nonempty model of the given theory. Conversely, if the path formula is
unsatisfiable in those models and the theory has Craig interpolation on the time-stamped
variables, we construct the sequence from left to right. After the initial cut, each new
interpolation uses the preceding interpolant and the next transition, not the entire prefix.
-/

@[expose] public section

namespace Cslib.Logic.FOL

open FirstOrder FirstOrder.Language

variable {L : Language} {X V : Type*} {n : ℕ}

/-- The function and relation symbols of a first-order formula, including one fresh constant
for each free variable that occurs. Bound variables and logical equality do not contribute. -/
def symbolsWithFreeVars (φ : L.Formula V) : Set L[[V]].Symbols :=
  formulaSymbols (Formula.equivSentence φ)

/-- Negating a first-order formula does not change its symbols or free variables. -/
@[simp] theorem symbolsWithFreeVars_not (φ : L.Formula V) :
    symbolsWithFreeVars φ.not = symbolsWithFreeVars φ :=
  Set.union_empty _

/-- A symbol or free variable occurs in a conjunction iff it occurs in at least one conjunct. -/
@[simp] theorem symbolsWithFreeVars_inf (φ ψ : L.Formula V) :
    symbolsWithFreeVars (φ ⊓ ψ) = symbolsWithFreeVars φ ∪ symbolsWithFreeVars ψ := by
  change (symbolsWithFreeVars φ ∪ (symbolsWithFreeVars ψ ∪ ∅)) ∪ ∅ = _
  simp

/-- Craig interpolation modulo `T` for formulas with free variables in `V`: whenever `A`
entails `B` in all nonempty models of `T`, there exists a formula `J` entailed by `A` and
entailing `B` modulo `T`, whose nonlogical symbols and free variables occur in both formulas. -/
def HasCraigInterpolation (T : L.Theory) (V : Type*) : Prop :=
  ∀ A B : L.Formula V, (A ⟹[T] B) → ∃ J : L.Formula V,
    (A ⟹[T] J) ∧ (J ⟹[T] B) ∧
      symbolsWithFreeVars J ⊆ symbolsWithFreeVars A ∩ symbolsWithFreeVars B

/-- For a first-order language with function and relation symbols in `Type` and variables
`V : Type`, the empty theory has Craig interpolation for open formulas. Derived here from
`Cslib.Logic.FOLCraigWanted.fol_craig_interpolation` by naming the free variables. -/
theorem hasCraigInterpolation_empty (S : Language.{0, 0}) (V : Type) :
    HasCraigInterpolation (∅ : S.Theory) V := by
  intro A B h
  let e : S.Formula V ≃ S[[V]].Sentence := Formula.equivSentence
  have liftImp (φ ψ : S.Formula V) :
      (φ ⟹[(∅ : S.Theory)] ψ) ↔ (e φ ⟹[(∅ : S[[V]].Theory)] e ψ) := by
    unfold Theory.Imp
    rw [Theory.models_formula_iff_onTheory_models_equivSentence]
    simp only [LHom.onTheory, Set.image_empty]
    rfl
  -- The sentence theorem also considers empty carriers. Exclude them on the left without
  -- introducing a symbol, even if there are no variables to name.
  let D : S[[V]].Sentence := (∀' (⊥ : S[[V]].BoundedFormula Empty 1)).not
  have hD (M : Type) [str : S[[V]].Structure M] : M ⊨ D ↔ Nonempty M := by
    change (¬ ∀ _ : M, False) ↔ Nonempty M
    simp
  have valid (M : Type) [str : S[[V]].Structure M] (hM : M ⊨ D ⊓ e A) : M ⊨ e B := by
    obtain ⟨hd, ha⟩ := (Sentence.realize_inf M).mp hM
    have : Nonempty M := (hD M).mp hd
    exact ((liftImp A B).mp h).realize_sentence M ha
  obtain ⟨θ, h₁, h₂, hs⟩ := Cslib.Logic.FOLCraigWanted.fol_craig_interpolation valid
  refine ⟨e.symm θ, (liftImp _ _).mpr ?_, (liftImp _ _).mpr ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact Theory.models_sentence_iff.mpr fun M => (Sentence.realize_imp M).mpr fun ha =>
      h₁ M ((Sentence.realize_inf M).mpr ⟨(hD M).mpr inferInstance, ha⟩)
  · rw [Equiv.apply_symm_apply]
    exact Theory.models_sentence_iff.mpr fun M => (Sentence.realize_imp M).mpr (h₂ M)
  · change formulaSymbols (e (e.symm θ)) ⊆ formulaSymbols (e A) ∩ formulaSymbols (e B)
    rw [Equiv.apply_symm_apply]
    have hsym : formulaSymbols (D ⊓ e A) = formulaSymbols (e A) := by
      change symbolsWithFreeVars ((∀' (⊥ : S.BoundedFormula V 1)).not ⊓ A) = symbolsWithFreeVars A
      rw [symbolsWithFreeVars_inf, symbolsWithFreeVars_not]
      exact Set.empty_union _
    rwa [hsym] at hs

/-- A first-order program path of positive length `n + 1`. The initial and error conditions
use variables in `X`; each transition has a pre-state and a post-state copy of `X`.

Source: ATLAS roadmap, *Inductive sequence interpolants for infeasible paths*, path formula. -/
structure ProgramPath (L : Language) (X : Type*) (n : ℕ) where
  initial : L.Formula X
  transition : Fin (n + 1) → L.Formula (X ⊕ X)
  error : L.Formula X

namespace ProgramPath

variable (p : ProgramPath L X n)

/-- Transition `j` of a path with `n + 1` transitions, with its two variable copies renamed to
positions `j` and `j + 1` respectively. -/
def transitionAt (j : Fin (n + 1)) : L.Formula (Fin (n + 2) × X) :=
  (p.transition j).relabel (Sum.elim (Prod.mk j.castSucc) (Prod.mk j.succ))

/-- At cut `i` of a path of length `n + 1`, conjoin the initial condition at position zero
with the first `i` time-stamped transitions. -/
def prefixAt : Fin (n + 2) → L.Formula (Fin (n + 2) × X) :=
  Fin.induction (motive := fun _ => L.Formula (Fin (n + 2) × X))
    (p.initial.relabel (Prod.mk 0)) (fun j φ => φ ⊓ p.transitionAt j)

/-- At cut `i` of a path of length `n + 1`, conjoin the remaining transitions, starting at
position `i`, with the error condition at the last position. -/
def suffixAt : Fin (n + 2) → L.Formula (Fin (n + 2) × X) :=
  Fin.reverseInduction (motive := fun _ => L.Formula (Fin (n + 2) × X))
    (p.error.relabel (Prod.mk (Fin.last (n + 1)))) (fun j φ => p.transitionAt j ⊓ φ)

end ProgramPath

/-- **Inductive sequence interpolant for a program path.** For a first-order theory `T` and
`n + 1` transitions of `p`, the tuple `I` gives one formula for each of the `n + 2` cuts.
In all nonempty models of `T` under all valuations, the initial condition implies `I 0`, each
`I j` together with the transition out of `j` implies the next formula, and the final formula
contradicts the error condition. At every cut, each function symbol, relation symbol and
time-stamped free variable in the formula must occur in both the prefix and the suffix. Thus
only the current copy of a state variable can occur free.

The four conditions make sense for any path and theory. `IsInductiveSequenceInterpolant.infeasible`
derives infeasibility from them; `exists_inductiveSequenceInterpolant` constructs a tuple
for an infeasible path when `T` has Craig interpolation on the time-stamped variables.

Source: the ATLAS roadmap page *Inductive sequence interpolants for infeasible paths*,
clauses 1–4. It cites T. A. Henzinger, R. Jhala, R. Majumdar, and K. L. McMillan,
*Abstractions from proofs*, POPL 2004, Sections 2–3 (not read; unverified);
R. Jhala and K. L. McMillan, *A practical and complete approach to predicate refinement*,
TACAS 2006, Section 2 (not read; unverified); K. L. McMillan, *Lazy abstraction with
interpolants*, CAV 2006, Section 2 (not read; unverified). -/
def IsInductiveSequenceInterpolant (T : L.Theory) (p : ProgramPath L X n)
    (I : Fin (n + 2) → L.Formula (Fin (n + 2) × X)) : Prop :=
  (p.prefixAt 0 ⟹[T] I 0) ∧
  (∀ j, I j.castSucc ⊓ p.transitionAt j ⟹[T] I j.succ) ∧
  (I (Fin.last (n + 1)) ⊓ p.suffixAt (Fin.last (n + 1)) ⟹[T] ⊥) ∧
  ∀ i, symbolsWithFreeVars (I i) ⊆
    symbolsWithFreeVars (p.prefixAt i) ∩ symbolsWithFreeVars (p.suffixAt i)

variable {T : L.Theory} {p : ProgramPath L X n}

/-- If `I` is an inductive sequence interpolant modulo `T` for a path `p` with `n + 1`
transitions, the initial condition, transitions and error condition cannot hold together
in any nonempty model of `T`. Derived here by backward induction on cuts. -/
theorem IsInductiveSequenceInterpolant.infeasible
    {I : Fin (n + 2) → L.Formula (Fin (n + 2) × X)} (h : IsInductiveSequenceInterpolant T p I) :
    p.prefixAt 0 ⊓ p.suffixAt 0 ⟹[T] ⊥ := by
  obtain ⟨hinit, hstep, herr, _⟩ := h
  have refute (i : Fin (n + 2)) : I i ⊓ p.suffixAt i ⟹[T] ⊥ := by
    induction i using Fin.reverseInduction with
    | last => exact herr
    | cast j ih =>
      intro M v xs h
      obtain ⟨hi, hs⟩ := BoundedFormula.realize_inf.mp h
      rw [ProgramPath.suffixAt, Fin.reverseInduction_castSucc] at hs
      obtain ⟨hρ, ht⟩ := BoundedFormula.realize_inf.mp hs
      exact ih M v xs (BoundedFormula.realize_inf.mpr
        ⟨hstep j M v xs (BoundedFormula.realize_inf.mpr ⟨hi, hρ⟩), ht⟩)
  exact (Theory.imp_inf ((Theory.inf_imp_left _ _).trans hinit)
    (Theory.inf_imp_right _ _)).trans (refute 0)

/-- If `T` has Craig interpolation on the time-stamped variables of a path `p` of length
`n + 1` and its initial condition, transitions and error condition are jointly unsatisfiable
in nonempty models of `T`, there is an inductive sequence interpolant for `p` modulo `T`.
Derived here by successive binary interpolations. -/
theorem exists_inductiveSequenceInterpolant (hc : HasCraigInterpolation T (Fin (n + 2) × X))
    (h : p.prefixAt 0 ⊓ p.suffixAt 0 ⟹[T] ⊥) : ∃ I, IsInductiveSequenceInterpolant T p I := by
  let Cut (i : Fin (n + 2)) := {J : L.Formula (Fin (n + 2) × X) //
    (J ⟹[T] (p.suffixAt i).not) ∧ symbolsWithFreeVars J ⊆
      symbolsWithFreeVars (p.prefixAt i) ∩ symbolsWithFreeVars (p.suffixAt i)}
  have separate (i : Fin (n + 2)) (A : L.Formula (Fin (n + 2) × X))
      (ha : A ⟹[T] (p.suffixAt i).not)
      (hs : symbolsWithFreeVars A ⊆ symbolsWithFreeVars (p.prefixAt i)) :
      ∃ J : Cut i, A ⟹[T] J.val := by
    obtain ⟨J, h₁, h₂, hj⟩ := hc _ _ ha
    rw [symbolsWithFreeVars_not] at hj
    exact ⟨⟨J, h₂, hj.trans (Set.inter_subset_inter_left _ hs)⟩, h₁⟩
  obtain ⟨start, hstart⟩ := separate 0 (p.prefixAt 0)
    (fun M v xs ha hb => h M v xs (BoundedFormula.realize_inf.mpr ⟨ha, hb⟩)) Set.Subset.rfl
  have step (j : Fin (n + 1)) (J : Cut j.castSucc) :
      ∃ K : Cut j.succ, J.val ⊓ p.transitionAt j ⟹[T] K.val := by
    apply separate
    · intro M v xs hpair ht
      obtain ⟨hj, hρ⟩ := BoundedFormula.realize_inf.mp hpair
      apply J.property.1 M v xs hj
      rw [ProgramPath.suffixAt, Fin.reverseInduction_castSucc]
      exact BoundedFormula.realize_inf.mpr ⟨hρ, ht⟩
    · have hpre : p.prefixAt j.succ = p.prefixAt j.castSucc ⊓ p.transitionAt j := by
        simp only [ProgramPath.prefixAt, Fin.induction_succ]
      rw [hpre, symbolsWithFreeVars_inf, symbolsWithFreeVars_inf]
      exact Set.union_subset_union_left _ (J.property.2.trans Set.inter_subset_left)
  choose next hnext using step
  let I := Fin.induction (motive := Cut) start next
  refine ⟨fun i => (I i).val, hstart, ?_, ?_, fun i => (I i).property.2⟩
  · intro j
    simp only [I, Fin.induction_succ]
    exact hnext j (I j.castSucc)
  · intro M v xs hpair
    obtain ⟨hj, he⟩ := BoundedFormula.realize_inf.mp hpair
    exact (I (Fin.last (n + 1))).property.1 M v xs hj he

end Cslib.Logic.FOL
