/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.RationalRelation
public import Cslib.Computability.Automata.DA.ToNA
public import Cslib.Computability.Automata.NA.ToDA
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

/-!
# Finite automata on several tapes

Over a finite alphabet, each step of an `n`-tape automaton contributes zero or one letter to
each tape. For two tapes the resulting relation is realized by a `WordTransducer`. In the
length-preserving case we construct a transducer for the complement **among equal-length
pairs**. In particular, complementing the diagonal this way does not by itself give disequality.

Source: ATLAS, *Chain-free string constraints*, paragraph on tape automata and paragraph on
normalization. The page cites P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků,
*Chain-free string constraints*, ATVA 2019, extended report arXiv:2307.03970v1,
§2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open Acceptor

/-- Complement a finite-word acceptor by determinizing before exchanging the final and
nonfinal subsets. A finite state type gives a finite powerset. -/
def NA.FinAcc.complement {Q β : Type*} (A : NA.FinAcc Q β) : NA.FinAcc (Set Q) β :=
  DA.FinAcc.toNAFinAcc { A.toDAFinAcc with accept := A.toDAFinAcc.acceptᶜ }

/-- A word is accepted by the subset complement exactly when the original finite-word
acceptor rejects it. No determinism assumption on the original acceptor is needed. -/
theorem NA.FinAcc.accepts_complement_iff {Q β : Type*} (A : NA.FinAcc Q β) (w : List β) :
    Accepts A.complement w ↔ ¬ Accepts A w := by
  rw [← mem_language, ← mem_language A, complement, DA.FinAcc.toNAFinAcc_language_eq,
    ← NA.FinAcc.toDAFinAcc_language_eq (na := A)]
  rfl

/-- A finite-state acceptor over a finite alphabet `α` with `n` tapes. A label assigns
one letter or `none` (an empty contribution) to each tape. Initial states need not be unique.

Source: ATLAS, *Chain-free string constraints*, definition of an `n`-tape automaton. -/
structure TapeAutomaton (α : Type*) [finiteAlphabet : Finite α] (n : ℕ) where
  /-- The state type. -/
  State : Type
  /-- There are only finitely many states. -/
  [finiteState : Finite State]
  /-- The automaton reading sequences of columns. -/
  machine : NA.FinAcc State (Fin n → Option α)

attribute [instance] TapeAutomaton.finiteState

namespace TapeAutomaton

variable {α : Type*} [finiteAlphabet : Finite α] {n : ℕ}

/-- A finite `n`-tape automaton over a finite alphabet reads a tuple if an accepted list
of columns gives each word on deleting the empty contributions to that tape.

Source: ATLAS, *Chain-free string constraints*, semantics of tape automata. -/
def Reads (T : TapeAutomaton α n) (w : Fin n → List α) : Prop :=
  ∃ cs, Accepts T.machine cs ∧ ∀ i, cs.filterMap (· i) = w i

/-- Every transition of this finite `n`-tape automaton over a finite alphabet reads a
letter on every tape. This includes transitions outside all accepting paths.

Source: ATLAS, *Chain-free string constraints*, length-preserving automata. -/
def LengthPreserving (T : TapeAutomaton α n) : Prop :=
  ∀ p c q, T.machine.Tr p c q → ∀ i, ∃ a, c i = some a

/-- The two words (empty or singleton) contributed by a two-tape column. -/
def label (c : Fin 2 → Option α) : FreeMonoid α × FreeMonoid α :=
  (FreeMonoid.ofList (c 0).toList, FreeMonoid.ofList (c 1).toList)

/-- For a finite two-tape automaton over a finite alphabet, take the subset construction for
one initial state and write its columns as pairs of words. This preserves the relation, not
necessarily the transition restrictions: a missing step can lead to the empty subset. Test
`LengthPreserving` on the original automaton. This presentation is derived here. -/
def wordTransducer (T : TapeAutomaton α 2) : WordTransducer (Set T.State) α α where
  automaton := {
    start := {T.machine.start}
    accept := T.machine.toDAFinAcc.accept
    Tr p l q := ∃ c, label c = l ∧ T.machine.toDAFinAcc.toNAFinAcc.Tr p c q }
  unique_start := ⟨T.machine.start, rfl, fun _ h => h⟩
  finite_edges := by
    refine (Set.finite_range (fun e : Set T.State × (Fin 2 → Option α) × Set T.State =>
      (e.1, label e.2.1, e.2.2))).subset ?_
    rintro ⟨p, l, q⟩ ⟨c, rfl, _⟩
    exact ⟨(p, c, q), rfl⟩

/-- A path of the word transducer of a finite two-tape automaton over a finite alphabet
comes from a path of the subset construction with the same endpoints, and conversely. -/
private theorem path_iff (T : TapeAutomaton α 2) (p q : Set T.State)
    (ls : List (FreeMonoid α × FreeMonoid α)) :
    T.wordTransducer.automaton.MTr p ls q ↔
      ∃ cs, T.machine.toDAFinAcc.toNAFinAcc.MTr p cs q ∧ cs.map label = ls := by
  induction ls generalizing p with
  | nil => simp
  | cons l ls ih =>
    rw [LTS.MTr.cons_iff]
    constructor
    · rintro ⟨r, ⟨c, rfl, hc⟩, hr⟩
      obtain ⟨cs, hp, rfl⟩ := (ih r).mp hr
      exact ⟨c :: cs, .stepL hc hp, rfl⟩
    · rintro ⟨_ | ⟨c, cs⟩, h, he⟩
      · cases he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨r, hc, hr⟩ := LTS.MTr.cons_iff.mp h
      exact ⟨r, ⟨c, rfl, hc⟩, (ih r).mpr ⟨cs, hr, rfl⟩⟩

omit finiteAlphabet in
/-- Along any two-tape column list, the product concatenates the visible letters on each tape. -/
private theorem label_prod (cs : List (Fin 2 → Option α)) :
    (cs.map label).prod = (FreeMonoid.ofList (cs.filterMap (· 0)),
      FreeMonoid.ofList (cs.filterMap (· 1))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [label, Prod.mk_mul_mk, List.filterMap_cons]
    cases c 0 <;> cases c 1 <;> rfl

/-- For a finite two-tape automaton over a finite alphabet, the word transducer translates
`x` to `y` exactly when the two tapes read `x` and `y`, respectively. Derived here. -/
theorem translates_iff (T : TapeAutomaton α 2) (x y : List α) :
    Transducer.Translates T.wordTransducer x y ↔ T.Reads ![x, y] := by
  have he (cs) : Accepts T.machine.toDAFinAcc.toNAFinAcc cs ↔ Accepts T.machine cs := by
    rw [← mem_language, ← mem_language T.machine, DA.FinAcc.toNAFinAcc_language_eq,
      NA.FinAcc.toDAFinAcc_language_eq]
  change FreeMonoid.ofList y ∈ T.wordTransducer.realized (FreeMonoid.ofList x) ↔ _
  rw [WordTransducer.mem_realized_iff]
  simp only [Reads, Fin.forall_fin_two]
  constructor
  · rintro ⟨p, hp, q, hq, ls, h, e⟩
    obtain ⟨cs, hc, rfl⟩ := (path_iff T p q ls).mp h
    rw [label_prod] at e
    exact ⟨cs, (he cs).mp ⟨p, hp, q, hq, hc⟩, congrArg FreeMonoid.toList (Prod.mk.inj e).1,
      congrArg FreeMonoid.toList (Prod.mk.inj e).2⟩
  · rintro ⟨cs, hc, hx, hy⟩
    obtain ⟨p, hp, q, hq, h⟩ := (he cs).mpr hc
    exact ⟨p, hp, q, hq, _, (path_iff T p q _).mpr ⟨cs, h, rfl⟩,
      (label_prod cs).trans (congrArg₂ Prod.mk (congrArg FreeMonoid.ofList hx)
        (congrArg FreeMonoid.ofList hy))⟩

/-- On a finite alphabet, the single-state two-tape automaton with loops reading two
copies of the same letter. Both the initial and the final set contain the sole state. -/
def diagonal (α : Type*) [finiteAlphabet : Finite α] : TapeAutomaton α 2 where
  State := Unit
  machine := { start := Set.univ, accept := Set.univ, Tr _ c _ := ∃ a, c = fun _ => some a }

/-- The diagonal automaton over a finite alphabet consumes a letter on both tapes at each step. -/
theorem diagonal_lengthPreserving : (diagonal α).LengthPreserving := by
  rintro _ _ _ ⟨a, rfl⟩ _
  exact ⟨a, rfl⟩

/-- The diagonal automaton over a finite alphabet realizes equality, including on empty words. -/
theorem translates_diagonal_iff (x y : List α) :
    Transducer.Translates (diagonal α).wordTransducer x y ↔ x = y := by
  rw [translates_iff]
  simp only [Reads, Fin.forall_fin_two]
  constructor
  · rintro ⟨cs, ⟨p, hp, q, hq, h⟩, hx, hy⟩
    refine hx.symm.trans (Eq.trans ?_ hy)
    clear hx hy hp hq
    induction h with
    | refl => rfl
    | stepL h _ ih =>
      obtain ⟨a, rfl⟩ := h
      exact congrArg (a :: ·) ih
  · rintro rfl
    refine ⟨x.map (fun a _ => some a), ⟨(), trivial, (), trivial, ?_⟩, ?_, ?_⟩
    · induction x with
      | nil => exact .refl
      | cons a x ih => exact .stepL ⟨a, rfl⟩ ih
    · simp
    · simp

/-- For a finite two-tape automaton over a finite alphabet, complement its column language
and keep only transitions reading both tapes. This complements the relation on equal-length
pairs when the original automaton is length-preserving (`translates_syncCompl_iff`).

Source: ATLAS, *Chain-free string constraints*, normalization of negated relations. -/
def syncCompl (T : TapeAutomaton α 2) : TapeAutomaton α 2 where
  State := Set T.State
  machine := {
    start := T.machine.complement.start
    accept := T.machine.complement.accept
    Tr p c q := T.machine.complement.Tr p c q ∧ ∀ i, ∃ a, c i = some a }

/-- The restricted complement of any finite two-tape automaton over a finite alphabet
has only transitions that read both tapes. -/
theorem syncCompl_lengthPreserving (T : TapeAutomaton α 2) : T.syncCompl.LengthPreserving :=
  fun _ _ _ h => h.2

omit finiteAlphabet in
/-- A list of full two-tape columns spells `x` and `y` exactly if the words have equal
length and zipping them reconstructs the list. -/
private theorem full_iff (cs : List (Fin 2 → Option α)) (x y : List α) :
    ((∀ c ∈ cs, ∀ i, ∃ a, c i = some a) ∧ cs.filterMap (· 0) = x ∧ cs.filterMap (· 1) = y) ↔
      x.length = y.length ∧ cs = List.zipWith (fun a b => ![some a, some b]) x y := by
  induction cs generalizing x y with
  | nil => cases x <;> cases y <;> simp
  | cons c cs ih =>
    constructor
    · rintro ⟨h, rfl, rfl⟩
      obtain ⟨a, ha⟩ := h c (by simp) 0
      obtain ⟨b, hb⟩ := h c (by simp) 1
      have hc : c = ![some a, some b] := funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
      obtain ⟨he, hz⟩ := (ih _ _).mp ⟨fun d hd => h d (List.mem_cons_of_mem _ hd), rfl, rfl⟩
      simp only [List.filterMap_cons, ha, hb, List.length_cons, List.zipWith_cons_cons]
      exact ⟨congrArg Nat.succ he, congrArg₂ List.cons hc hz⟩
    · rintro ⟨he, hz⟩
      obtain ⟨a, u, b, v, rfl, rfl, rfl, rfl⟩ := List.zipWith_eq_cons_iff.mp hz.symm
      obtain ⟨hf, hx, hy⟩ := (ih u v).mpr ⟨Nat.succ.inj he, rfl⟩
      exact ⟨List.forall_mem_cons.mpr ⟨Fin.forall_fin_two.mpr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, hf⟩,
        congrArg (a :: ·) hx, congrArg (b :: ·) hy⟩

/-- For a length-preserving finite two-tape automaton over a finite alphabet, translation
is acceptance of the zipped columns together with equality of the two word lengths. -/
theorem LengthPreserving.translates_iff {T : TapeAutomaton α 2} (h : T.LengthPreserving)
    (x y : List α) : Transducer.Translates T.wordTransducer x y ↔
      x.length = y.length ∧
        Accepts T.machine (List.zipWith (fun a b => ![some a, some b]) x y) := by
  rw [TapeAutomaton.translates_iff]
  simp only [Reads, Fin.forall_fin_two]
  constructor
  · rintro ⟨cs, ha, hx, hy⟩
    have hf : ∀ c ∈ cs, ∀ i, ∃ a, c i = some a := by
      obtain ⟨p, hp, q, hq, hr⟩ := ha
      clear hp hq hx hy
      induction hr with
      | refl => simp
      | stepL hs _ ih => exact List.forall_mem_cons.mpr ⟨h _ _ _ hs, ih⟩
    obtain ⟨he, rfl⟩ := (full_iff cs x y).mp ⟨hf, hx, hy⟩
    exact ⟨he, ha⟩
  · rintro ⟨he, ha⟩
    exact ⟨_, ha, ((full_iff _ x y).mpr ⟨he, rfl⟩).2⟩

/-- For a length-preserving finite two-tape automaton over a finite alphabet, the restricted
complement realizes precisely the equal-length word pairs outside the original relation. -/
theorem translates_syncCompl_iff {T : TapeAutomaton α 2} (h : T.LengthPreserving)
    (x y : List α) : Transducer.Translates T.syncCompl.wordTransducer x y ↔
      x.length = y.length ∧ ¬ Transducer.Translates T.wordTransducer x y := by
  rw [T.syncCompl_lengthPreserving.translates_iff, h.translates_iff]
  refine and_congr_right fun he => ?_
  rw [and_iff_right he, ← NA.FinAcc.accepts_complement_iff]
  have hf := ((full_iff _ x y).mpr ⟨he, rfl⟩).1
  suffices ∀ (cs : List (Fin 2 → Option α)), (∀ c ∈ cs, ∀ i, ∃ a, c i = some a) →
      ∀ p q, T.syncCompl.machine.MTr p cs q ↔ T.machine.complement.MTr p cs q by
    exact exists_congr fun p => and_congr_right fun _ => exists_congr fun q =>
      and_congr_right fun _ => this _ hf p q
  dsimp only [syncCompl]
  intro cs
  induction cs with
  | nil => intros; simp
  | cons c cs ih =>
    intro hc p q
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hc
    rw [LTS.MTr.cons_iff, LTS.MTr.cons_iff]
    exact exists_congr fun r => and_congr (and_iff_left head) (ih tail r q)

end TapeAutomaton

end Cslib.Automata
