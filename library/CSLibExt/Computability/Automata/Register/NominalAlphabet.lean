/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.Splits
public import CSLibExt.Computability.Languages.Congruences.Nerode
public import Mathlib.Computability.NFA

import Mathlib.Data.Set.Finite.Lattice

/-!
# Deterministic collapse over arbitrary nominal input alphabets

Section 9 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) remarks that the form `S × Atoms` of the
input alphabet is not important and that the results apply to arbitrary orbit-finite input
alphabets. This module proves a semantic form of Theorem 1 in that generality, over equality atoms.

The input alphabet `α` is any type with an action of `Equiv.Perm Atom` in which every letter has a
finite support (`PermNominalSet`); a letter may carry several atoms, or none. Automata are Mathlib
`NFA`s whose state space carries such an action, with equivariant initial states, acceptance and
transitions, finitely many orbits of states, finitely many initial states, and finitely many
successors of each state on each letter (`NominalNFA`). The last two conditions replace the
absence of guessing; the automata are semantic, not register automata with guards.

## Main results

* `NominalNFA.exists_finset_leftQuotient`: a left quotient of the accepted language is a finite
  union of languages accepted from single states.
* `NominalNFA.stateFS`: the language of a state, as a finitely supported set of words supported by
  the support of the state.
* `exists_orbitFinite_dfa_of_nominalNFA_compl`: if a language and its complement are accepted by
  such automata, then the language is accepted by a Mathlib `DFA` whose state space carries an
  action with finitely many orbits, and whose initial state, transitions and acceptance are
  equivariant. The automaton is the Myhill–Nerode automaton; orbit-finiteness comes from the
  orbit-finiteness of splits (Lemma 1).

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 6 and 9.
-/

@[expose] public section

namespace Cslib.Automata.Register.Nominal

open Cslib.Nominal Cslib.Language
open scoped Pointwise

universe u v w

/-! ### Words over a nominal alphabet -/

section Words

variable {G : Type*} [Group G] {α : Type u} [MulAction G α]

/-- Words over the alphabet `α`, wrapped so that they carry the letterwise action. -/
@[ext]
structure NomWord (α : Type u) where
  /-- The underlying list of letters. -/
  toList : List α

instance : MulAction G (NomWord α) where
  smul g w := ⟨w.toList.map (g • ·)⟩
  one_smul w := NomWord.ext (by
    change List.map _ _ = _
    simp)
  mul_smul g h w := NomWord.ext (by
    change List.map _ _ = List.map _ (List.map _ _)
    simp [List.map_map, Function.comp_def, mul_smul])

@[simp]
theorem NomWord.smul_toList (g : G) (w : NomWord α) : (g • w).toList = w.toList.map (g • ·) :=
  rfl

/-- A language over `α` is equivariant when it is invariant under the letterwise action. -/
def IsEquivariantLanguage (G : Type*) [Group G] [MulAction G α] (L : Language α) : Prop :=
  ∀ (g : G) (w : List α), w.map (g • ·) ∈ L ↔ w ∈ L

theorem IsEquivariantLanguage.compl {L : Language α} (hL : IsEquivariantLanguage G L) :
    IsEquivariantLanguage G Lᶜ := fun g w => not_congr (hL g w)

/-- The words whose underlying list lies in `L`. -/
def wordSet (L : Language α) : Set (NomWord α) :=
  {w | w.toList ∈ L}

theorem wordSet_injective : Function.Injective (wordSet (α := α)) := by
  intro L₁ L₂ h
  ext w
  exact congrArg (fun K => (⟨w⟩ : NomWord α) ∈ K) h |>.to_iff

/-- For an equivariant language `L`, permuting the words of the left quotient at `v` gives the
words of the left quotient at the permuted prefix `v.map (g • ·)`. -/
theorem smul_wordSet_leftQuotient {L : Language α} (hL : IsEquivariantLanguage G L) (g : G)
    (v : List α) : g • wordSet (L.leftQuotient v) = wordSet (L.leftQuotient (v.map (g • ·))) := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change v ++ w.toList.map (g⁻¹ • ·) ∈ L ↔ v.map (g • ·) ++ w.toList ∈ L
  rw [← hL g]
  simp [List.map_map, Function.comp_def, smul_inv_smul]

end Words

section NominalWords

variable {Atom : Type*} [DecidableEq Atom] {α : Type u} [MulAction (Equiv.Perm Atom) α]

/-- Words over a nominal alphabet are finitely supported: a word is supported by the union of
supports of its letters. -/
instance [PermNominalSet Atom α] : PermNominalSet Atom (NomWord α) where
  finiteSupport w := by
    classical
    have hlist : ∀ l : List α, ∃ S : Finset Atom,
        ∀ a ∈ l, MulAction.Supports (Equiv.Perm Atom) (S : Set Atom) a := by
      intro l
      induction l with
      | nil => exact ⟨∅, by simp⟩
      | cons a l ih =>
        obtain ⟨Sa, hSa⟩ := PermNominalSet.finiteSupport (Atom := Atom) a
        obtain ⟨Sl, hSl⟩ := ih
        refine ⟨Sa ∪ Sl, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hSa.mono (by simp)
        · exact (hSl b hb).mono (by simp)
    obtain ⟨S, hS⟩ := hlist w.toList
    refine ⟨S, fun π hπ => NomWord.ext ?_⟩
    change w.toList.map (π • ·) = w.toList
    conv_rhs => rw [← List.map_id w.toList]
    exact List.map_congr_left fun a ha => hS a ha π hπ

end NominalWords

/-! ### Equivariant finitely branching automata -/

/-- An equivariant, orbit-finite nondeterministic automaton with finite initial and successor sets:
a Mathlib `NFA` over types `α` and `Q` equipped with `Equiv.Perm Atom`-actions (without yet
assuming finite supports) whose initial states, accepting states and transitions are invariant,
whose state space has finitely many orbits, and which has finitely many initial states and finitely
many successors of each state on each letter. -/
structure NominalNFA (Atom : Type*) (α : Type u) (Q : Type v) [MulAction (Equiv.Perm Atom) α]
    [MulAction (Equiv.Perm Atom) Q] extends NFA α Q where
  /-- The initial states are invariant. -/
  start_equivariant : ∀ (π : Equiv.Perm Atom) (q : Q), π • q ∈ start ↔ q ∈ start
  /-- The accepting states are invariant. -/
  accept_equivariant : ∀ (π : Equiv.Perm Atom) (q : Q), π • q ∈ accept ↔ q ∈ accept
  /-- The transitions are invariant. -/
  step_equivariant : ∀ (π : Equiv.Perm Atom) (q : Q) (a : α) (q' : Q),
    π • q' ∈ step (π • q) (π • a) ↔ q' ∈ step q a
  /-- Finitely many initial states. -/
  start_finite : start.Finite
  /-- Finitely many successors of each state on each letter. -/
  step_finite : ∀ (q : Q) (a : α), (step q a).Finite
  /-- The state space has finitely many orbits. -/
  orbitFinite : OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set Q)

namespace NominalNFA

section Generic

variable {α : Type u} {Q : Type v}

/-- In a finitely branching automaton, finitely many states are reached from a finite set. -/
theorem evalFrom_finite (A : NFA α Q) (hstep : ∀ q a, (A.step q a).Finite) {T : Set Q}
    (hT : T.Finite) (w : List α) : (A.evalFrom T w).Finite := by
  induction w generalizing T with
  | nil => simpa [NFA.evalFrom_nil] using hT
  | cons a w ih =>
    rw [NFA.evalFrom_cons]
    exact ih (Set.Finite.biUnion hT fun q _ => hstep q a)

/-- A left quotient of the accepted language is the union of `A.acceptsFrom {q}` over the states
`q` reached along `u`. -/
theorem mem_leftQuotient_accepts (A : NFA α Q) (u w : List α) :
    w ∈ A.accepts.leftQuotient u ↔ ∃ q ∈ A.evalFrom A.start u, w ∈ A.acceptsFrom {q} := by
  rw [Language.mem_leftQuotient, NFA.mem_accepts, NFA.evalFrom_append]
  constructor
  · rintro ⟨q', hacc, hq'⟩
    obtain ⟨q, hq, hq'q⟩ := NFA.mem_evalFrom_iff_exists.mp hq'
    exact ⟨q, hq, q', hacc, hq'q⟩
  · rintro ⟨q, hq, q', hacc, hq'q⟩
    exact ⟨q', hacc, NFA.mem_evalFrom_iff_exists.mpr ⟨q, hq, hq'q⟩⟩

end Generic

variable {Atom : Type*} {α : Type u} {Q : Type v} [MulAction (Equiv.Perm Atom) α]
  [MulAction (Equiv.Perm Atom) Q] (A : NominalNFA Atom α Q)

theorem stepSet_smul (π : Equiv.Perm Atom) (S : Set Q) (a : α) :
    A.stepSet ((π • ·) '' S) (π • a) = (π • ·) '' A.stepSet S a := by
  ext x
  rw [NFA.mem_stepSet]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
    refine ⟨π⁻¹ • x, NFA.mem_stepSet.mpr ⟨s, hs, ?_⟩, smul_inv_smul π x⟩
    rw [← A.step_equivariant π, smul_inv_smul]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs, hys⟩ := NFA.mem_stepSet.mp hy
    exact ⟨π • s, ⟨s, hs, rfl⟩, (A.step_equivariant π s a y).mpr hys⟩

theorem evalFrom_smul (π : Equiv.Perm Atom) (S : Set Q) (w : List α) :
    A.evalFrom ((π • ·) '' S) (w.map (π • ·)) = (π • ·) '' A.evalFrom S w := by
  induction w generalizing S with
  | nil => simp [NFA.evalFrom_nil]
  | cons a w ih => rw [List.map_cons, NFA.evalFrom_cons, NFA.evalFrom_cons, stepSet_smul, ih]

theorem image_start (π : Equiv.Perm Atom) : (π • ·) '' A.start = A.start := by
  ext q
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact (A.start_equivariant π q').mpr hq'
  · intro hq
    exact ⟨π⁻¹ • q, (A.start_equivariant π (π⁻¹ • q)).mp (by rwa [smul_inv_smul]),
      smul_inv_smul π q⟩

/-- For a `NominalNFA` `A` whose alphabet `α` and state type `Q` carry actions of
`Equiv.Perm Atom`, let `π : Equiv.Perm Atom`, `S : Set Q`, and `w : List α`. Then `A` accepts
`w.map (π • ·)` from `(π • ·) '' S` if and only if it accepts `w` from `S`. -/
private theorem map_smul_mem_acceptsFrom_image (π : Equiv.Perm Atom) (S : Set Q) (w : List α) :
    w.map (π • ·) ∈ A.toNFA.acceptsFrom ((π • ·) '' S) ↔ w ∈ A.toNFA.acceptsFrom S := by
  rw [NFA.mem_acceptsFrom, NFA.mem_acceptsFrom, evalFrom_smul]
  constructor
  · rintro ⟨_, hacc, q, hq, rfl⟩
    exact ⟨q, (A.accept_equivariant π q).mp hacc, hq⟩
  · rintro ⟨q, hacc, hq⟩
    exact ⟨π • q, (A.accept_equivariant π q).mpr hacc, q, hq, rfl⟩

/-- The accepted language is equivariant. -/
theorem isEquivariantLanguage_accepts : IsEquivariantLanguage (Equiv.Perm Atom) A.accepts := by
  intro π w
  have h := A.map_smul_mem_acceptsFrom_image π A.start w
  rwa [A.image_start π] at h

theorem mem_stateLang_smul (π : Equiv.Perm Atom) (q : Q) (w : List α) :
    w ∈ A.toNFA.acceptsFrom {π • q} ↔ w.map (π⁻¹ • ·) ∈ A.toNFA.acceptsFrom {q} := by
  have hw : w = (w.map (π⁻¹ • ·)).map (π • ·) := by
    simp [List.map_map, Function.comp_def]
  rw [← A.map_smul_mem_acceptsFrom_image π {q} (w.map (π⁻¹ • ·)), Set.image_singleton, ← hw]

theorem smul_wordSet_stateLang (π : Equiv.Perm Atom) (q : Q) :
    π • wordSet (A.toNFA.acceptsFrom {q}) = wordSet (A.toNFA.acceptsFrom {π • q}) := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (w.toList.map (π⁻¹ • ·)) ∈ A.toNFA.acceptsFrom {q} ↔ w.toList ∈ A.toNFA.acceptsFrom {π • q}
  rw [mem_stateLang_smul]

variable [DecidableEq Atom] [Infinite Atom] [PermNominalSet Atom Q]

/-- The language of a state, as a finitely supported set of words: it is supported by the support
of the state. -/
noncomputable def stateFS (q : Q) : FSSet Atom (NomWord α) where
  carrier := wordSet (A.toNFA.acceptsFrom {q})
  finiteSupport := ⟨permSupp (Atom := Atom) q, fun π hπ => by
    have hq : π • q = q := permSupp_supports (Atom := Atom) q π hπ
    rw [smul_wordSet_stateLang, hq]⟩

theorem stateFS_smul (π : Equiv.Perm Atom) (q : Q) : A.stateFS (π • q) = π • A.stateFS q :=
  FSSet.ext (A.smul_wordSet_stateLang π q).symm

theorem card_permSupp_stateFS_le (q : Q) :
    (permSupp (Atom := Atom) (A.stateFS q)).card ≤ (permSupp (Atom := Atom) q).card := by
  apply Finset.card_le_card
  apply permSupp_subset
  rw [FSSet.supports_iff_carrier]
  intro π hπ
  change π • wordSet (A.toNFA.acceptsFrom {q}) = wordSet (A.toNFA.acceptsFrom {q})
  rw [smul_wordSet_stateLang, permSupp_supports (Atom := Atom) q π hπ]

/-- Orbit-finiteness of the states bounds the size of their least supports. -/
theorem exists_card_permSupp_le (A : NominalNFA Atom α Q) :
    ∃ l d, HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set Q) l ∧
      ∀ q : Q, (permSupp (Atom := Atom) q).card ≤ d := by
  classical
  obtain ⟨l, reps, hcard, -, hcov⟩ :=
    (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mp A.orbitFinite
  refine ⟨l, reps.sup fun r => (permSupp (Atom := Atom) r).card, ⟨reps, hcard, by simp, hcov⟩,
    fun q => ?_⟩
  obtain ⟨r, hr, π, rfl⟩ := hcov q (Set.mem_univ q)
  change (permSupp (Atom := Atom) (π • r)).card ≤ _
  rw [permSupp_smul, Finset.card_image_of_injective _ π.injective]
  exact Finset.le_sup (f := fun r => (permSupp (Atom := Atom) r).card) hr

end NominalNFA

/-! ### Myhill–Nerode automaton over a nominal alphabet -/

section Nerode

variable {G : Type*} [Group G] {α : Type u} [MulAction G α]

theorem nerodeRel_map {L : Language α} (hL : IsEquivariantLanguage G L) (g : G)
    {u v : List α} (h : nerodeRel L u v) : nerodeRel L (u.map (g • ·)) (v.map (g • ·)) := by
  rw [nerodeRel_iff] at h ⊢
  intro z
  have hz : z = (z.map (g⁻¹ • ·)).map (g • ·) := by simp [List.map_map, Function.comp_def]
  rw [hz, ← List.map_append, ← List.map_append, hL, hL]
  exact h _

/-- Nerode classes of an equivariant language, with the induced action. -/
@[ext]
structure NomNerodeClass (G : Type*) [Group G] [MulAction G α] (L : Language α)
    (hL : IsEquivariantLanguage G L) where
  /-- The underlying Nerode class. -/
  toNerode : NerodeClass L

namespace NomNerodeClass

variable {L : Language α} {hL : IsEquivariantLanguage G L}

/-- The class of a word. -/
def ofWord (u : List α) : NomNerodeClass G L hL :=
  ⟨nerodeClass L u⟩

theorem ofWord_eq_iff {u v : List α} :
    (ofWord u : NomNerodeClass G L hL) = ofWord v ↔ nerodeRel L u v :=
  ⟨fun h => (nerodeClass_eq_iff (L := L)).mp (congrArg toNerode h),
    fun h => NomNerodeClass.ext ((nerodeClass_eq_iff (L := L)).mpr h)⟩

instance : MulAction G (NomNerodeClass G L hL) where
  smul g q :=
    ⟨Quotient.map (sa := nerodeSetoid L) (sb := nerodeSetoid L) (List.map (g • ·))
      (fun _ _ h => nerodeRel_map hL g h) q.toNerode⟩
  one_smul q := by
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      apply NomNerodeClass.ext
      change nerodeClass L (u.map ((1 : G) • ·)) = nerodeClass L u
      simp
  mul_smul g₁ g₂ q := by
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      apply NomNerodeClass.ext
      change nerodeClass L (u.map ((g₁ * g₂) • ·)) =
        nerodeClass L ((u.map (g₂ • ·)).map (g₁ • ·))
      simp [List.map_map, Function.comp_def, mul_smul]

@[simp]
theorem smul_ofWord (g : G) (u : List α) :
    g • (ofWord u : NomNerodeClass G L hL) = ofWord (u.map (g • ·)) :=
  rfl

end NomNerodeClass

/-- The Myhill–Nerode automaton of an equivariant language over a nominal alphabet. -/
def nomNerodeDFA (L : Language α) (hL : IsEquivariantLanguage G L) :
    DFA α (NomNerodeClass G L hL) where
  step q a := ⟨q.toNerode.step a⟩
  start := NomNerodeClass.ofWord []
  accept := {q | q.toNerode ∈ NerodeClass.Accepting L}

theorem nomNerodeDFA_evalFrom {L : Language α} {hL : IsEquivariantLanguage G L} (x y : List α) :
    (nomNerodeDFA L hL).evalFrom (NomNerodeClass.ofWord x) y = NomNerodeClass.ofWord (x ++ y) := by
  induction y generalizing x with
  | nil => simp [DFA.evalFrom_nil]
  | cons a y ih =>
    change (nomNerodeDFA L hL).evalFrom ⟨(nerodeClass L x).step a⟩ y = _
    rw [NerodeClass.step_nerodeClass]
    exact (ih (x ++ [a])).trans (by simp)

theorem nomNerodeDFA_accepts {L : Language α} {hL : IsEquivariantLanguage G L} :
    (nomNerodeDFA L hL).accepts = L := by
  ext x
  rw [DFA.mem_accepts]
  change (nomNerodeDFA L hL).evalFrom (NomNerodeClass.ofWord []) x ∈ _ ↔ _
  rw [nomNerodeDFA_evalFrom, List.nil_append]
  exact nerodeClass_mem_accepting x

theorem nomNerodeDFA_step_smul {L : Language α} {hL : IsEquivariantLanguage G L} (g : G)
    (q : NomNerodeClass G L hL) (a : α) :
    (nomNerodeDFA L hL).step (g • q) (g • a) = g • (nomNerodeDFA L hL).step q a := by
  rcases q with ⟨q⟩
  induction q using Quotient.inductionOn with
  | _ u =>
    apply NomNerodeClass.ext
    change (nerodeClass L (u.map (g • ·))).step (g • a) = nerodeClass L ((u ++ [a]).map (g • ·))
    rw [NerodeClass.step_nerodeClass, List.map_append]
    rfl

theorem nomNerodeDFA_start_smul {L : Language α} {hL : IsEquivariantLanguage G L} (g : G) :
    g • (nomNerodeDFA L hL).start = (nomNerodeDFA L hL).start :=
  rfl

theorem nomNerodeDFA_accept_smul {L : Language α} {hL : IsEquivariantLanguage G L} (g : G)
    (q : NomNerodeClass G L hL) :
    g • q ∈ (nomNerodeDFA L hL).accept ↔ q ∈ (nomNerodeDFA L hL).accept := by
  rcases q with ⟨q⟩
  induction q using Quotient.inductionOn with
  | _ u =>
    change nerodeClass L (u.map (g • ·)) ∈ NerodeClass.Accepting L ↔
      nerodeClass L u ∈ NerodeClass.Accepting L
    rw [nerodeClass_mem_accepting, nerodeClass_mem_accepting]
    exact hL g u

end Nerode

/-! ### Theorem 1 over nominal alphabets -/

section Collapse

variable {Atom : Type*} [DecidableEq Atom] [Infinite Atom] {α : Type u}
  [MulAction (Equiv.Perm Atom) α] [PermNominalSet Atom α]
  {Q₁ : Type v} {Q₂ : Type w} [MulAction (Equiv.Perm Atom) Q₁] [PermNominalSet Atom Q₁]
  [MulAction (Equiv.Perm Atom) Q₂] [PermNominalSet Atom Q₂]

omit [DecidableEq Atom] [Infinite Atom] [PermNominalSet Atom α] in
/-- For a `NominalNFA` (which has finitely many initial states and finitely many successors per
state and letter), every left quotient of its accepted language is a finite union of single-state
accepted languages `C.toNFA.acceptsFrom {q}`. -/
theorem NominalNFA.exists_finset_leftQuotient {Q : Type v} [MulAction (Equiv.Perm Atom) Q]
    (C : NominalNFA Atom α Q) (v : List α) :
    ∃ 𝒰 : Finset (Set (NomWord α)),
      (∀ K ∈ 𝒰, ∃ q, K = wordSet (C.toNFA.acceptsFrom {q})) ∧
        ⋃ K ∈ 𝒰, K = wordSet (C.accepts.leftQuotient v) := by
  classical
  have hfin := NominalNFA.evalFrom_finite C.toNFA C.step_finite C.start_finite v
  refine ⟨hfin.toFinset.image fun q => wordSet (C.toNFA.acceptsFrom {q}), ?_, ?_⟩
  · intro K hK
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨q, rfl⟩
  · ext w
    simp only [Set.mem_iUnion, Finset.mem_image, Set.Finite.mem_toFinset, exists_prop]
    change _ ↔ w.toList ∈ C.accepts.leftQuotient v
    rw [NominalNFA.mem_leftQuotient_accepts]
    constructor
    · rintro ⟨K, ⟨q, hq, rfl⟩, hw⟩
      exact ⟨q, hq, hw⟩
    · rintro ⟨q, hq, hw⟩
      exact ⟨_, ⟨q, hq, rfl⟩, hw⟩

/-- **Orbit-finiteness of Nerode classes over nominal alphabets.** Over infinite equality atoms and
a finitely supported input alphabet `α`, if `A` and `B` are equivariant NFAs with finitely
supported, orbit-finite state spaces, finitely many initial states, and finitely many successors
per state and letter, and `B` accepts the complement of `A.accepts`, then the Nerode classes of
`A.accepts` have finitely many orbits. The extension to arbitrary nominal alphabets is derived
here.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), §9, p. 18 (orbit-finite input alphabets). -/
theorem hasAtMostOrbits_nomNerodeClass (A : NominalNFA Atom α Q₁) (B : NominalNFA Atom α Q₂)
    (hB : B.accepts = A.acceptsᶜ) :
    ∃ N, HasAtMostOrbits (Equiv.Perm Atom)
      (Set.univ : Set (NomNerodeClass (Equiv.Perm Atom) A.accepts
        A.isEquivariantLanguage_accepts)) N := by
  classical
  set L := A.accepts with hLdef
  have hL := A.isEquivariantLanguage_accepts
  obtain ⟨l₁, d₁, horb₁, hdim₁⟩ := A.exists_card_permSupp_le
  obtain ⟨l₂, d₂, horb₂, hdim₂⟩ := B.exists_card_permSupp_le
  let ℱ : Set (FSSet Atom (NomWord α)) := Set.range A.stateFS ∪ Set.range B.stateFS
  have hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact Or.inl ⟨π • q, A.stateFS_smul π q⟩
    · exact Or.inr ⟨π • q, B.stateFS_smul π q⟩
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ (l₁ + l₂) := by
    have h₁ := horb₁.image (f := A.stateFS) A.stateFS_smul
    have h₂ := horb₂.image (f := B.stateFS) B.stateFS_smul
    rw [Set.image_univ] at h₁ h₂
    exact h₁.union h₂
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ max d₁ d₂ := by
    rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact (A.card_permSupp_stateFS_le q).trans ((hdim₁ q).trans (le_max_left _ _))
    · exact (B.card_permSupp_stateFS_le q).trans ((hdim₂ q).trans (le_max_right _ _))
  have hSplitsOrb := hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  have hwordSplit : ∀ v : List α,
      IsSplit (FSSet.carrier '' ℱ) (wordSet (L.leftQuotient v)) (wordSet (Lᶜ.leftQuotient v)) := by
    intro v
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      exact em _
    · rw [Set.disjoint_left]
      intro w hw₁ hw₂
      exact hw₂ hw₁
    · obtain ⟨𝒰, h𝒰, hU⟩ := A.exists_finset_leftQuotient v
      refine ⟨𝒰, fun K hK => ?_, hU⟩
      obtain ⟨q, rfl⟩ := h𝒰 K hK
      exact ⟨A.stateFS q, Or.inl ⟨q, rfl⟩, rfl⟩
    · obtain ⟨𝒰, h𝒰, hU⟩ := B.exists_finset_leftQuotient v
      refine ⟨𝒰, fun K hK => ?_, ?_⟩
      · obtain ⟨q, rfl⟩ := h𝒰 K hK
        exact ⟨B.stateFS q, Or.inr ⟨q, rfl⟩, rfl⟩
      · rw [hU, hB]
  let toSplit : NomNerodeClass (Equiv.Perm Atom) L hL → Set (NomWord α) × Set (NomWord α) :=
    fun q => Quotient.lift (s := nerodeSetoid L)
      (fun v => (wordSet (L.leftQuotient v), wordSet (Lᶜ.leftQuotient v)))
      (by
        intro u v huv
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z
          exact not_congr ((nerodeRel_iff.mp huv) z)
        rw [h1, h2]) q.toNerode
  have htoSplit_eqv : ∀ (π : Equiv.Perm Atom) (q : NomNerodeClass (Equiv.Perm Atom) L hL),
      toSplit (π • q) = π • toSplit q := by
    intro π q
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      exact Prod.ext (smul_wordSet_leftQuotient hL π v).symm
        (smul_wordSet_leftQuotient hL.compl π v).symm
  have htoSplit_maps : Set.MapsTo toSplit Set.univ
      {p : Set (NomWord α) × Set (NomWord α) | IsSplit (FSSet.carrier '' ℱ) p.1 p.2} := by
    intro q _
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v => exact hwordSplit v
  have htoSplit_inj : Set.InjOn toSplit Set.univ := by
    intro q₁ _ q₂ _ hEq
    rcases q₁ with ⟨q₁⟩
    rcases q₂ with ⟨q₂⟩
    induction q₁ using Quotient.inductionOn with
    | _ u =>
      induction q₂ using Quotient.inductionOn with
      | _ v =>
        exact NomNerodeClass.ext (Quotient.sound (wordSet_injective (congrArg Prod.fst hEq)))
  exact ⟨_, hSplitsOrb.of_injOn htoSplit_eqv htoSplit_maps htoSplit_inj
    (fun _ _ _ => Set.mem_univ _)⟩

/-- **Semantic deterministic collapse over nominal alphabets.** Over infinite equality atoms and a
finitely supported input alphabet `α`, if a language and its complement are accepted by equivariant
NFAs `A` and `B` with finitely supported, orbit-finite state spaces, finitely many initial states,
and finitely many successors per state and letter, then the language is accepted by a `DFA` whose
state space is orbit-finite and whose initial state, transitions and acceptance are equivariant.
The extension to arbitrary nominal alphabets is derived here.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), §9, p. 18 (orbit-finite input alphabets). -/
theorem exists_orbitFinite_dfa_of_nominalNFA_compl (A : NominalNFA Atom α Q₁)
    (B : NominalNFA Atom α Q₂) (hB : B.accepts = A.acceptsᶜ) :
    ∃ (Q : Type u) (_ : MulAction (Equiv.Perm Atom) Q) (D : DFA α Q),
      D.accepts = A.accepts ∧
      (∀ π : Equiv.Perm Atom, π • D.start = D.start) ∧
      (∀ (π : Equiv.Perm Atom) (q : Q) (a : α), D.step (π • q) (π • a) = π • D.step q a) ∧
      (∀ (π : Equiv.Perm Atom) (q : Q), π • q ∈ D.accept ↔ q ∈ D.accept) ∧
      OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set Q) := by
  obtain ⟨N, hN⟩ := hasAtMostOrbits_nomNerodeClass A B hB
  exact ⟨_, inferInstance, nomNerodeDFA A.accepts A.isEquivariantLanguage_accepts,
    nomNerodeDFA_accepts, nomNerodeDFA_start_smul, nomNerodeDFA_step_smul,
    nomNerodeDFA_accept_smul,
    (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr ⟨N, hN⟩⟩

end Collapse

end Cslib.Automata.Register.Nominal
