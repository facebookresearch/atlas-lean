/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Finset.Card

/-!
# Counterexample-guided synthesis

One-sorted syntax-guided synthesis following Alur et al., _Syntax-Guided
Synthesis_, FMCAD 2013, Sections II and III.B, with the CEGIS loop of
Solar-Lezama's thesis, Section 4.2.

The grammar is a set of candidate terms, and the background theory is taken
as axioms with no satisfiability requirement. Substitution `φ[f/e]` is read
semantically, via the expanded structure. The abstract loop's soundness holds
for an arbitrary candidate set `S : Set C`; finiteness (`S : Finset C`) is
used only for termination and completeness.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w

namespace Cslib.Synthesis

/-- The language with a single `k`-ary function symbol and no relations. -/
def fnSymbolLanguage (k : ℕ) : Language :=
  ⟨fun n => PLift (n = k), fun _ => Empty⟩

/-- Interpret the unknown function symbol by the term `e`. -/
@[instance_reducible]
def interpretFn {L : Language.{u, v}} {M : Type w} {k : ℕ} [L.Structure M]
    (e : L.Term (Fin k)) : (fnSymbolLanguage k).Structure M where
  funMap {_n} f xs := e.realize (f.down ▸ xs)
  RelMap {_n} r _ := Empty.elim r

/-- A one-sorted syntax-guided synthesis instance over `L`: a theory `T` (a
set of axioms, no consistency requirement), a set `G` of candidate terms in
the `k` parameters, and a specification `φ` with `m` free variables over `L`
extended by one `k`-ary function symbol. -/
structure SyGuSInstance (L : Language.{u, v}) (k m : ℕ) where
  /-- Background theory. -/
  T : L.Theory
  /-- Grammar language: the set of candidate terms. -/
  G : Set (L.Term (Fin k))
  /-- Specification with `m` free variables, read as universally quantified. -/
  φ : (L.sum (fnSymbolLanguage k)).Formula (Fin m)

/-- `e` satisfies `I` in the single structure `M`: `φ` holds for every
valuation. Here `φ[f/e]` is read semantically: `M` is expanded to the sum
language by `sumStructure`, interpreting the unknown symbol as
`fun xs => e.realize xs`, and `φ` is evaluated there. -/
def SyGuSInstance.SatisfiedIn {L : Language.{u, v}} {k m : ℕ}
    (I : SyGuSInstance L k m) (M : Type w) [L.Structure M]
    (e : L.Term (Fin k)) : Prop :=
  letI : (fnSymbolLanguage k).Structure M := interpretFn e
  ∀ x : Fin m → M, I.φ.Realize x

/-- `e` solves `I`: it lies in the grammar and `φ[f/e]` (read as in
`SatisfiedIn`) holds in every nonempty `Type (max u v)` model of `T`. -/
def SyGuSInstance.IsSolution {L : Language.{u, v}} {k m : ℕ}
    (I : SyGuSInstance L k m) (e : L.Term (Fin k)) : Prop :=
  e ∈ I.G ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ I.T → I.SatisfiedIn M e

/-- Result of the abstract CEGIS loop. -/
inductive CegisResult (C : Type*) where
  | solution (c : C)
  | noSolution
  | outOfFuel
  deriving DecidableEq

/-- Synthesizer specification: return a candidate in `S` consistent with `E`,
or report that none exists. -/
def SynthSpec {C X : Type*} (S : Set C) (ok : C → X → Prop)
    (synth : List X → Option C) : Prop :=
  (∀ (E : List X) (c : C), synth E = some c → c ∈ S ∧ ∀ x ∈ E, ok c x) ∧
    ∀ (E : List X), synth E = none → ∀ c ∈ S, ∃ x ∈ E, ¬ ok c x

/-- Verifier specification: certify `c` or return a counterexample. -/
def VerifySpec {C X : Type*} (ok : C → X → Prop) (verify : C → Option X) : Prop :=
  (∀ (c : C), verify c = none → ∀ x, ok c x) ∧
    ∀ (c : C) (x : X), verify c = some x → ¬ ok c x

/-- The abstract CEGIS loop with fuel. -/
def cegis {C X : Type*} (synth : List X → Option C) (verify : C → Option X) :
    ℕ → List X → CegisResult C
  | 0, _ => .outOfFuel
  | n + 1, E =>
    match synth E with
    | none => .noSolution
    | some c =>
      match verify c with
      | none => .solution c
      | some x => cegis synth verify n (x :: E)

theorem cegis_zero {C X : Type*} (synth : List X → Option C)
    (verify : C → Option X) (E : List X) :
    cegis synth verify 0 E = .outOfFuel := rfl

theorem cegis_succ {C X : Type*} (synth : List X → Option C)
    (verify : C → Option X) (n : ℕ) (E : List X) :
    cegis synth verify (n + 1) E =
      match synth E with
      | none => CegisResult.noSolution
      | some c =>
        match verify c with
        | none => CegisResult.solution c
        | some x => cegis synth verify n (x :: E) := rfl

theorem cegis_sound_solution {C X : Type*} {S : Set C} {ok : C → X → Prop}
    {synth : List X → Option C} {verify : C → Option X}
    (hsynth : SynthSpec S ok synth) (hverify : VerifySpec ok verify)
    {n : ℕ} {E : List X} {c : C}
    (h : cegis synth verify n E = .solution c) : c ∈ S ∧ ∀ x, ok c x := by
  induction n generalizing E with
  | zero => rw [cegis_zero] at h; nomatch h
  | succ n ih =>
    rw [cegis_succ] at h
    cases hs : synth E with
    | none => simp [hs] at h
    | some c' =>
      simp only [hs] at h
      cases hv : verify c' with
      | none =>
        simp only [hv, CegisResult.solution.injEq] at h
        have hcS := (hsynth.1 E c' hs).1
        have hall := hverify.1 c' hv
        cases h
        exact ⟨hcS, hall⟩
      | some x =>
        simp only [hv] at h
        exact ih h

theorem cegis_sound_noSolution {C X : Type*} {S : Set C} {ok : C → X → Prop}
    {synth : List X → Option C} {verify : C → Option X}
    (hsynth : SynthSpec S ok synth)
    {n : ℕ} {E : List X}
    (h : cegis synth verify n E = .noSolution) :
    ¬ ∃ c ∈ S, ∀ x, ok c x := by
  induction n generalizing E with
  | zero => rw [cegis_zero] at h; nomatch h
  | succ n ih =>
    rw [cegis_succ] at h
    cases hs : synth E with
    | none =>
      simp [hs] at h
      rintro ⟨c, hcS, hall⟩
      obtain ⟨x, hxE, hx⟩ := hsynth.2 E hs c hcS
      exact hx (hall x)
    | some c' =>
      simp only [hs] at h
      cases hv : verify c' with
      | none => simp [hv] at h
      | some x =>
        simp only [hv] at h
        exact ih h

/-- Soundness of CEGIS under `SynthSpec S ok synth` and `VerifySpec ok verify`:
reported solutions are globally correct, and `noSolution` excludes a globally
correct member of `S`. -/
theorem cegis_sound {C X : Type*} {S : Set C} {ok : C → X → Prop}
    {synth : List X → Option C} {verify : C → Option X}
    (hsynth : SynthSpec S ok synth) (hverify : VerifySpec ok verify)
    {n : ℕ} {E : List X} :
    (∀ {c}, cegis synth verify n E = .solution c → c ∈ S ∧ ∀ x, ok c x) ∧
      (cegis synth verify n E = .noSolution → ¬ ∃ c ∈ S, ∀ x, ok c x) :=
  ⟨cegis_sound_solution hsynth hverify, cegis_sound_noSolution hsynth⟩

/-- Candidates in `S` consistent with all of `E`. -/
noncomputable def consistentFinset {C X : Type*} (S : Finset C)
    (ok : C → X → Prop) (E : List X) : Finset C :=
  haveI : DecidablePred (fun c : C => ∀ x ∈ E, ok c x) :=
    fun _ => Classical.propDecidable _
  S.filter (fun c => ∀ x ∈ E, ok c x)

theorem mem_consistentFinset {C X : Type*} {S : Finset C} {ok : C → X → Prop}
    {E : List X} {c : C} :
    c ∈ consistentFinset S ok E ↔ c ∈ S ∧ ∀ x ∈ E, ok c x := by
  simp [consistentFinset]

/-- Adding a counterexample to a consistent candidate strictly shrinks the
consistent set. -/
theorem consistentFinset_ssubset_of_counterexample {C X : Type*} {S : Finset C}
    {ok : C → X → Prop} {E : List X} {c : C} {x : X}
    (hcS : c ∈ S) (hcon : ∀ x ∈ E, ok c x) (hx : ¬ ok c x) :
    consistentFinset S ok (x :: E) ⊂ consistentFinset S ok E := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro c' hc'
    rw [mem_consistentFinset] at hc' ⊢
    exact ⟨hc'.1, fun y hy => hc'.2 y (List.mem_cons_of_mem x hy)⟩
  · intro hcon_eq
    have hcR : c ∈ consistentFinset S ok E :=
      mem_consistentFinset.mpr ⟨hcS, hcon⟩
    have hcL : c ∉ consistentFinset S ok (x :: E) := by
      rw [mem_consistentFinset]
      rintro ⟨-, hall⟩
      exact hx (hall x List.mem_cons_self)
    rw [← hcon_eq] at hcR
    exact hcL hcR

theorem card_consistentFinset_lt_of_counterexample {C X : Type*}
    {S : Finset C} {ok : C → X → Prop} {E : List X} {c : C} {x : X}
    (hcS : c ∈ S) (hcon : ∀ x ∈ E, ok c x) (hx : ¬ ok c x) :
    (consistentFinset S ok (x :: E)).card < (consistentFinset S ok E).card :=
  Finset.card_lt_card
    (consistentFinset_ssubset_of_counterexample hcS hcon hx)

theorem cegis_terminates_finite_aux {C X : Type*} {S : Finset C}
    {ok : C → X → Prop} {synth : List X → Option C} {verify : C → Option X}
    (hsynth : SynthSpec ↑S ok synth) (hverify : VerifySpec ok verify)
    (n : ℕ) (E : List X)
    (h : (consistentFinset S ok E).card < n) :
    cegis synth verify n E ≠ .outOfFuel := by
  induction n generalizing E with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rw [cegis_succ]
    cases hs : synth E with
    | none => simp
    | some c =>
      have hc := hsynth.1 E c hs
      cases hv : verify c with
      | none => simp [hv]
      | some x =>
        have hx : ¬ ok c x := hverify.2 c x hv
        have hlt := card_consistentFinset_lt_of_counterexample hc.1 hc.2 hx
        have hcard : (consistentFinset S ok (x :: E)).card < n := by omega
        have ih' := ih (x :: E) hcard
        simp only [hv, ne_eq]
        exact ih'

/-- Termination under `SynthSpec S ok synth` and `VerifySpec ok verify`: fuel
`S.card + 1` (any `n` above it) suffices from any example list. -/
theorem cegis_terminates_finite {C X : Type*} {S : Finset C}
    {ok : C → X → Prop} {synth : List X → Option C} {verify : C → Option X}
    (hsynth : SynthSpec ↑S ok synth) (hverify : VerifySpec ok verify)
    (n : ℕ) (E : List X) (hn : S.card + 1 ≤ n) :
    cegis synth verify n E ≠ .outOfFuel := by
  apply cegis_terminates_finite_aux hsynth hverify
  have hsub : consistentFinset S ok E ⊆ S :=
    fun c hc => (mem_consistentFinset.mp hc).1
  have hle : (consistentFinset S ok E).card ≤ S.card :=
    Finset.card_le_card hsub
  omega

/-- Completeness under `SynthSpec S ok synth` and `VerifySpec ok verify`: from
the empty example list with `S.card + 1` fuel, the loop succeeds iff some
member of `S` is globally correct. -/
theorem cegis_complete {C X : Type*} {S : Finset C} {ok : C → X → Prop}
    {synth : List X → Option C} {verify : C → Option X}
    (hsynth : SynthSpec ↑S ok synth) (hverify : VerifySpec ok verify) :
    (∃ c, cegis synth verify (S.card + 1) [] = .solution c) ↔
      ∃ c ∈ S, ∀ x, ok c x := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hcS, hall⟩ := cegis_sound_solution hsynth hverify hc
    exact ⟨c, hcS, hall⟩
  · rintro ⟨c, hcS, hall⟩
    have hne :=
      cegis_terminates_finite hsynth hverify (S.card + 1) [] (le_refl _)
    cases hr : cegis synth verify (S.card + 1) [] with
    | solution c' => exact ⟨c', rfl⟩
    | noSolution =>
      have hnone := cegis_sound_noSolution hsynth hr
      exact False.elim (hnone ⟨c, hcS, hall⟩)
    | outOfFuel => exact False.elim (hne hr)

end Cslib.Synthesis
