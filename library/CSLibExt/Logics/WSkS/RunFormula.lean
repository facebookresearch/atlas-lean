/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.WSkS.TreeLanguage
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Satisfying run formulas on finite ranked trees

The existentially quantified track for a state records positions at which a run can use that
state. It suffices to require that **each** marked state has a locally supported transition:
starting from a final mark at the root one can select one supported state per occurrence.
Conversely a single run gives finite witness tracks. Thus the construction need not enforce
disjointness of tracks. The equivalence concerns actual ground terms, not malformed input codes.

## Reference

* H. Comon et al., [*Tree Automata Techniques and Applications*](https://inria.hal.science/hal-03367725),
  November 18, 2008, §3.3.6, Lemma 3.3.6, pp. 94–95 (run witnesses on term codes).
-/

public section

namespace Cslib.Logic.WSkS

universe u v z

open FirstOrder Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

/-- Disjoin a list by negating the conjunction of its pointwise negations.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private def someOf {k n m : ℕ} (ps : List (Formula k n m)) : Formula k n m :=
  .neg (.conjoin (ps.map Formula.neg))

private theorem realize_someOf {k n m : ℕ} (ps : List (Formula k n m)) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (someOf ps).Realize x A ↔ ∃ p ∈ ps, p.Realize x A := by
  classical
  simp [someOf, Formula.Realize, Formula.realize_conjoin]

/-- Disjoin a family indexed by a finite type.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private noncomputable def anyOf {k n m : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Formula k n m) : Formula k n m := someOf (Finset.univ.toList.map p)

/-- Conjoin a family indexed by a finite type.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private noncomputable def allOf {k n m : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Formula k n m) : Formula k n m := .conjoin (Finset.univ.toList.map p)

private theorem realize_anyOf {k n m : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Formula k n m) (x : Fin n → Node k) (A : Fin m → Finset (Node k)) :
    (anyOf p).Realize x A ↔ ∃ i, (p i).Realize x A := by
  classical
  simp [anyOf, realize_someOf]

private theorem realize_allOf {k n m : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Formula k n m) (x : Fin n → Node k) (A : Fin m → Finset (Node k)) :
    (allOf p).Realize x A ↔ ∀ i, (p i).Realize x A := by
  classical
  simp [allOf, Formula.realize_conjoin]

/-- Bind `d` extra set slots by nested existential finite-set quantifiers.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private def bindTracks {k n : ℕ} : (d : ℕ) → {m : ℕ} → Formula k n (m + d) → Formula k n m
  | 0, _, p => p
  | d + 1, _, p => bindTracks d (.exSet p)

/-- Embed a state-track index before the `m` input tracks.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private def stateSlot (m : ℕ) {d : ℕ} (i : Fin d) : Fin (m + d) := ⟨i, by omega⟩

/-- Shift an input slot past the `d` state tracks.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private def inputSlot {m : ℕ} (d : ℕ) (i : Fin m) : Fin (m + d) := ⟨d + i, by omega⟩

/-- Prepend the chosen finite tuple of witnesses to the input environment.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private def tracks {α : Type*} {m : ℕ} (A : Fin m → α) :
    (d : ℕ) → (Fin d → α) → Fin (m + d) → α
  | 0, _ => A
  | d + 1, S => Fin.cons (S 0) (tracks A d (Fin.tail S))

private theorem tracks_state {α : Type*} {m : ℕ} (A : Fin m → α) (d : ℕ) (S : Fin d → α)
    (i : Fin d) : tracks A d S (stateSlot m i) = S i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change tracks A d (Fin.tail S) (stateSlot m j) = _
      exact ih _ j

private theorem tracks_input {α : Type*} {m : ℕ} (A : Fin m → α) (d : ℕ) (S : Fin d → α)
    (i : Fin m) : tracks A d S (inputSlot d i) = A i := by
  induction d with
  | zero => simp [tracks, inputSlot]
  | succ d ih =>
    have hi : inputSlot (d + 1) i = (inputSlot d i).succ :=
      Fin.ext (by simp [inputSlot, Nat.succ_add])
    rw [hi, tracks, Fin.cons_succ]; exact ih _

private theorem realize_bindTracks {k n m : ℕ} (d : ℕ) (p : Formula k n (m + d))
    (x : Fin n → Node k) (A : Fin m → Finset (Node k)) :
    (bindTracks d p).Realize x A ↔ ∃ S : Fin d → Finset (Node k), p.Realize x (tracks A d S) := by
  induction d with
  | zero => exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ d ih =>
    rw [bindTracks, ih]
    constructor
    · rintro ⟨S, U, hp⟩
      exact ⟨Fin.cons U S, by simpa [tracks] using hp⟩
    · rintro ⟨S, hp⟩; exact ⟨Fin.tail S, S 0, hp⟩

private theorem root_selected {L : Language.{u, v}} {k r : ℕ} (bd : ∀ {n}, L.Functions n → n ≤ k)
    (P : Symbol L → Prop) (f : L.Functions r) (ts : Fin r → L.Term Empty) :
    [] ∈ positionsWhere bd P (.func f ts) ↔ P ⟨r, f⟩ := by
  classical
  rw [positionsWhere]; by_cases h : P ⟨r, f⟩ <;> simp [h, Finset.mem_biUnion]

private theorem child_selected {L : Language.{u, v}} {k r : ℕ} (bd : ∀ {n}, L.Functions n → n ≤ k)
    (P : Symbol L → Prop) (f : L.Functions r) (ts : Fin r → L.Term Empty)
    (i : Fin r) (w : Node k) :
    i.castLE (bd f) :: w ∈ positionsWhere bd P (.func f ts) ↔ w ∈ positionsWhere bd P (ts i) := by
  classical
  rw [positionsWhere]
  have hinj (a b : Fin r) : a.castLE (bd f) = b.castLE (bd f) ↔ a = b :=
    ⟨fun e => Fin.ext (congrArg (fun z : Fin k => z.val) e), congrArg _⟩
  by_cases h : P ⟨r, f⟩ <;> simp [h, Finset.mem_biUnion, Finset.mem_image, hinj]

/-- The finite track of positions carrying state `q` in the labeling `ρ` of the given ground
term. It contains the root if labeled `q` and the corresponding child tracks prefixed by their
child directions.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.6, proof of
Lemma 3.3.6, pp. 94–95. -/
@[expose] noncomputable def statePositions {L : Language.{0, v}} {k : ℕ} {Q : Type z}
    (bd : ∀ {r}, L.Functions r → r ≤ k) (q : Q) :
    (t : L.Term Empty) → (GroundTreePosition t → Q) → Finset (Node k)
  | .var e, _ => nomatch e
  | .func f ts, ρ => by
    classical
    exact (if ρ .root = q then {[]} else ∅) ∪ Finset.univ.biUnion fun i =>
      (statePositions bd q (ts i) (fun p => ρ (.child i p))).image (List.cons (i.castLE (bd f)))

private theorem root_state {L : Language.{0, v}} {k : ℕ} {Q : Type z}
    (bd : ∀ {n}, L.Functions n → n ≤ k) (q : Q) (t : L.Term Empty)
    (ρ : GroundTreePosition t → Q) : [] ∈ statePositions bd q t ρ ↔ ρ .root = q := by
  classical
  cases t with
  | var e => exact e.elim
  | func f ts =>
    rw [statePositions]; by_cases h : ρ .root = q <;> simp [h, Finset.mem_biUnion]

private theorem child_state {L : Language.{0, v}} {k r : ℕ} {Q : Type z}
    (bd : ∀ {n}, L.Functions n → n ≤ k) (q : Q) (f : L.Functions r) (ts : Fin r → L.Term Empty)
    (ρ : GroundTreePosition (.func f ts) → Q) (i : Fin r) (w : Node k) :
    i.castLE (bd f) :: w ∈ statePositions bd q _ ρ ↔
      w ∈ statePositions bd q (ts i) (fun p => ρ (.child i p)) := by
  classical
  rw [statePositions]
  have hinj (a b : Fin r) : a.castLE (bd f) = b.castLE (bd f) ↔ a = b :=
    ⟨fun e => Fin.ext (congrArg (fun z : Fin k => z.val) e), congrArg _⟩
  by_cases h : ρ .root = q <;> simp [h, Finset.mem_biUnion, Finset.mem_image, hinj]

/-- At each symbol occurrence, each marked state has a transition to it from marked children.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private def Supported {L : Language.{0, v}} {Q : Type z} [Finite (Symbol L)] [Finite Q] {k : ℕ}
    (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (t : L.Term Empty) (S : Q → Node k → Prop) : Prop :=
  ∀ (w : Node k) (f : Symbol L), w ∈ positionsWhere bd (· = f) t → ∀ q, S q w →
    ∃ qs : Fin f.1 → Q, B.step f.2 qs q ∧ ∀ i, S (qs i) (w ++ [i.castLE (bd f.2)])

private theorem run_of_supported {L : Language.{0, v}} {Q : Type z} [Finite (Symbol L)] [Finite Q]
    {k : ℕ} (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (t : L.Term Empty) (S : Q → Node k → Prop) (hs : Supported B bd t S) (q : Q) (hq : S q []) :
    ∃ ρ, B.IsRun t ρ ∧ ρ .root = q := by
  induction t generalizing S q with
  | var e => exact e.elim
  | @func r f ts ih =>
    apply (BottomUpTreeAutomaton.exists_run_func_iff ..).mpr
    obtain ⟨qs, step, hc⟩ := hs [] ⟨r, f⟩ ((root_selected ..).mpr rfl) q hq
    refine ⟨qs, step, fun i => ih i (fun s w => S s (i.castLE (bd f) :: w)) ?_ _ (hc i)⟩
    intro w g hw s hsw
    exact hs (i.castLE (bd f) :: w) g ((child_selected ..).mpr hw) s hsw

private theorem supported_of_run {L : Language.{0, v}} {Q : Type z} [Finite (Symbol L)] [Finite Q]
    {k : ℕ} (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (t : L.Term Empty) (ρ : GroundTreePosition t → Q) (hr : B.IsRun t ρ) :
    Supported B bd t (fun q w => w ∈ statePositions bd q t ρ) := by
  classical
  induction t with
  | var e => exact e.elim
  | @func r f ts ih =>
    intro w g hw q hq
    cases w with
    | nil =>
      have hg := (root_selected ..).mp hw
      subst g
      have he := (root_state ..).mp hq
      subst q
      refine ⟨fun i => ρ (.child i .root), hr.1, fun i => (child_state ..).mpr ?_⟩
      exact (root_state ..).mpr rfl
    | cons a w =>
      rw [positionsWhere] at hw
      have hc : ∃ i : Fin r, ∃ v ∈ positionsWhere bd (· = g) (ts i),
          i.castLE (bd f) :: v = a :: w := by
        by_cases h : (⟨r, f⟩ : Symbol L) = g <;>
          simpa [h, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq] using hw
      obtain ⟨i, v, hv, e⟩ := hc
      cases e
      obtain ⟨qs, step, hchild⟩ := ih i (fun p => ρ (.child i p)) (hr.2 i) w g hv q
        ((child_state ..).mp hq)
      exact ⟨qs, step, fun i' => (child_state ..).mpr (hchild i')⟩

/-- Keep the formula if the given proposition is true; otherwise return falsity.

Sources: Construction for Comon et al., *Tree Automata Techniques and Applications* (2008),
§3.3.6, proof of Lemma 3.3.6. -/
private noncomputable def guardProp {k n m : ℕ} (P : Prop) (φ : Formula k n m) : Formula k n m :=
  @ite _ P (Classical.propDecidable P) φ .bot

private theorem realize_guardProp {k n m : ℕ} (P : Prop) (φ : Formula k n m) (x : Fin n → Node k)
    (A : Fin m → Finset (Node k)) : (guardProp P φ).Realize x A ↔ P ∧ φ.Realize x A := by
  classical
  by_cases h : P <;> simp [guardProp, h, Formula.Realize]

/-- The WSkS formula for a finite bottom-up automaton with enumerated symbols and states. It
binds one finite set per state, asks for a final mark at the root, and requires that each mark
at each labeled position be supported by a transition with suitably marked children.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.6, Lemma 3.3.6.
Here local support replaces disjointness; the formula is used on valid ground-term codes. -/
noncomputable def runFormula {L : Language.{0, v}} {Q : Type z} [Finite (Symbol L)] [Finite Q]
    {k m d : ℕ} (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L) (states : Fin d ≃ Q) : Formula k 0 (m + 1) :=
  bindTracks d (.conj
    (anyOf fun q : Fin d => guardProp (states q ∈ B.final) (.mem .eps (stateSlot (m + 1) q)))
    (.allNode (allOf fun f : Fin m => allOf fun q : Fin d =>
      (Formula.conj (.mem (.var 0) (inputSlot d f.succ)) (.mem (.var 0) (stateSlot (m + 1) q))).impl
        (anyOf fun qs : Fin (symbols f).1 → Fin d =>
          guardProp (B.step (symbols f).2 (states ∘ qs) (states q))
            (allOf fun i : Fin (symbols f).1 =>
              .mem (.succ (i.castLE (bd (symbols f).2)) (.var 0)) (stateSlot (m + 1) (qs i)))))))

private theorem realize_runFormula {L : Language.{0, v}} {Q : Type z} [Finite (Symbol L)] [Finite Q]
    {k m d : ℕ} (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L) (states : Fin d ≃ Q) (t : L.Term Empty) :
    (runFormula B bd symbols states).Realize Fin.elim0 (treeCode bd symbols t) ↔
      ∃ S : Fin d → Finset (Node k), (∃ q, states q ∈ B.final ∧ [] ∈ S q) ∧
        ∀ (w : Node k) (f : Fin m) (q : Fin d),
          w ∈ positionsWhere bd (· = symbols f) t ∧ w ∈ S q →
          ∃ qs : Fin (symbols f).1 → Fin d, B.step (symbols f).2 (states ∘ qs) (states q) ∧
            ∀ i, w ++ [i.castLE (bd (symbols f).2)] ∈ S (qs i) := by
  simp only [runFormula, realize_bindTracks, Formula.Realize, realize_anyOf, realize_guardProp,
    realize_allOf, Formula.realize_impl, Term.eval, tracks_state, tracks_input, Fin.cons_zero,
    treeCode, Fin.cons_succ]

/-- On the code of every ground term, the run formula is satisfied if and only if the given
bottom-up automaton accepts the term. This applies to partial and nondeterministic automata,
including the empty state type. No assertion is made about malformed codes.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.6, Lemma 3.3.6,
specialized to one ground term; the local-support construction is verified here. -/
theorem runFormula_rankedTreeLanguage {L : Language.{0, v}} {Q : Type z}
    [Finite (Symbol L)] [Finite Q]
    {k m d : ℕ} (B : BottomUpTreeAutomaton L Q) (bd : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L) (states : Fin d ≃ Q) :
    (runFormula B bd symbols states).rankedTreeLanguage bd symbols = B.language := by
  ext t
  change (runFormula B bd symbols states).Realize Fin.elim0 _ ↔ _
  rw [realize_runFormula]
  constructor
  · rintro ⟨S, ⟨q, hf, hq⟩, h⟩
    apply (BottomUpTreeAutomaton.mem_language_iff ..).mpr
    refine ⟨states q, hf, run_of_supported B bd t (fun q w => w ∈ S (states.symm q)) ?_ _ ?_⟩
    · intro w f hlabel p hp
      obtain ⟨j, rfl⟩ := symbols.surjective f
      obtain ⟨s, rfl⟩ := states.surjective p
      obtain ⟨qs, step, hc⟩ := h w j s ⟨hlabel, by simpa using hp⟩
      exact ⟨states ∘ qs, step, fun i => by simpa using hc i⟩
    · simpa using hq
  · rintro ⟨ρ, hr, hf⟩
    refine ⟨fun q => statePositions bd (states q) t ρ, ⟨states.symm (ρ .root), by simpa using hf,
      (root_state ..).mpr (by simp)⟩, ?_⟩
    intro w f q h
    obtain ⟨qs, step, hc⟩ := supported_of_run B bd t ρ hr w (symbols f) h.1 (states q) h.2
    refine ⟨states.symm ∘ qs, ?_, fun i => ?_⟩
    · simpa [Function.comp_def] using step
    · simpa using hc i

end Cslib.Logic.WSkS
