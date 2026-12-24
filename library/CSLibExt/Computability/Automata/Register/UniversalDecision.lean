/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Determinization
public import CSLibExt.Computability.Automata.Register.UniversalDecisionEffective
public import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# An effective decision procedure for universality of unambiguous register automata

This module formalizes the decision procedure for universality of unambiguous register automata
(URA) over the equality atoms `ℕ` from Section 7 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021),
the universality part of Theorem 4.

The paper first trims the automaton so that all configurations are nonempty. Here no trimming
hypothesis is assumed: dead configurations are filtered out effectively by the computable
nonemptiness test `FinRA.nonemptyB`. The bound of Corollary 1 is reproved for the nonempty
reachable configurations of an arbitrary universal URA (`card_le_of_nonemptyReachable`). The
truncated powerset automaton tracks the finite set of nonempty reachable configurations, moving
to the overflow state `none` once it has more than `M` elements. Its reachable states are explored
up to renaming of atoms in a finite pool of atoms (`NominalSystem.rsucc`), which covers words over
the unrestricted atoms `ℕ`.

## Main definitions

* `FinRA.truncStep`, `FinRA.truncEval`: the truncated powerset automaton over nonempty
  configurations.
* `FinRA.decideUniversalWith A M`: the computable decision procedure with truncation bound `M`.
* `universalBound Q r`: the computable bound `partitionSizeBound (|Q| * (r + 1) ^ r) r`.
* `FinRA.decideUniversal A`: the decision procedure with the bound of Corollary 1.
* `FinRA.decidableUniversal`: universality of a URA as a `Decidable` instance built from it.

## Main results

* `card_le_of_nonemptyReachable` (**Corollary 1**, without trimming): a universal URA over
  equality atoms has at most `partitionSizeBound (Nat.card Q * (r + 1) ^ r) r` nonempty
  configurations reachable along any word.
* `FinRA.language_eq_univ_of_decideUniversalWith`: for every bound `M`, a positive answer implies
  universality, for every register automaton (unambiguous or not).
* `FinRA.decideUniversalWith_of_language_eq_univ`: for a universal URA, the procedure answers
  positively for every `M ≥ universalBound Q r`.
* `FinRA.decideUniversal_iff` (**Theorem 4**, universality): for a URA `A`,
  `A.decideUniversal = true ↔ A.toRA.language = Set.univ`.

The bound `universalBound Q r` is an explicit natural number, so the procedure is computable for
every input; it is, however, astronomically large, and only with one register is it small enough
to evaluate in practice.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Lemma 4, Corollary 1, Theorem 4, and
  Section 7.
-/

@[expose] public section

namespace Cslib.Automata.Register.UniversalDecision

open Cslib.Nominal Cslib.Automata.Register
open scoped Pointwise

/-! ### Corollary 1 for nonempty reachable configurations -/

section Corollary

/-- The configuration language of `c` as a finitely supported set of data words. -/
private def langFSSet {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    FSSet Atom (DataWord S Atom) where
  carrier := DataWord.ofLang (A.configLang c)
  finiteSupport := ⟨c.atoms, A.configLang_supported c⟩

private theorem langFSSet_smul {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (π : Equiv.Perm Atom) (c : Config Q Atom r) :
    langFSSet A (π • c) = π • langFSSet A c := by
  ext w
  let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π
  have h1 : A.configLang (π' • c) = actLang π' (A.configLang c) := A.configLang_smul π' c
  change w ∈ DataWord.ofLang (A.configLang (π' • c)) ↔ w ∈ π • DataWord.ofLang (A.configLang c)
  rw [h1, DataWord.smul_ofLang]
  rfl

private theorem card_permSupp_langFSSet_le {Atom S Q : Type*} [Infinite Atom] [DecidableEq Atom]
    {r : ℕ} (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    (permSupp (Atom := Atom) (langFSSet A c)).card ≤ r := by
  have hsup : MulAction.Supports (Equiv.Perm Atom) (c.atoms : Set Atom) (langFSSet A c) :=
    FSSet.supports_iff_carrier.mpr (A.configLang_supported c)
  exact (Finset.card_le_card (permSupp_subset hsup)).trans c.card_atoms_le

/-- **Corollary 1** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021), without the trimming assumption:
if `A` is a universal unambiguous register automaton over equality atoms, then for every word `w`,
any finite set `Y` consisting exactly of the configurations reachable along `w` whose configuration
language is nonempty has at most `partitionSizeBound (Nat.card Q * (r + 1) ^ r) r` elements. -/
theorem card_le_of_nonemptyReachable {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (hURA : A.IsUnambiguous) (hUniv : A.language = Set.univ) (w : List (S × Atom))
    (Y : Finset (Config Q Atom r))
    (hY : ∀ c, c ∈ Y ↔ c ∈ A.reachable w ∧ (A.configLang c : Set (List (S × Atom))).Nonempty) :
    Y.card ≤ partitionSizeBound (Nat.card Q * (r + 1) ^ r) r := by
  classical
  let l : ℕ := Nat.card Q * (r + 1) ^ r
  let ℱ : Set (FSSet Atom (DataWord S Atom)) := Set.range (langFSSet A)
  have hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ ⟨c, rfl⟩
    exact ⟨π • c, langFSSet_smul A π c⟩
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l := by
    simpa [ℱ, Set.image_univ] using
      (Config.hasAtMostOrbits_config Q Atom r).image (langFSSet_smul A)
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ r := by
    rintro _ ⟨c, rfl⟩
    exact card_permSupp_langFSSet_le A c
  let P : Finset (FSSet Atom (DataWord S Atom)) := Y.image (langFSSet A)
  have hinjOn : Set.InjOn (langFSSet A) (Y : Set (Config Q Atom r)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    by_contra hne
    obtain ⟨hr₁, u, hu⟩ := (hY c₁).mp hc₁
    have hr₂ := ((hY c₂).mp hc₂).1
    have hdisj := configLang_disjoint_of_isUnambiguous hURA hr₁ hr₂ hne
    have hu₂ : u ∈ (A.configLang c₂ : Set (List (S × Atom))) := by
      have hcarrier : (langFSSet A c₁).carrier = (langFSSet A c₂).carrier :=
        congrArg FSSet.carrier hEq
      exact (congrArg (fun K => (⟨u⟩ : DataWord S Atom) ∈ K) hcarrier).mp hu
    exact Set.disjoint_left.mp hdisj hu hu₂
  have hPcard : P.card = Y.card := Finset.card_image_of_injOn hinjOn
  have hPsub : (↑P : Set (FSSet Atom (DataWord S Atom))) ⊆ ℱ := by
    intro F hF
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact ⟨c, rfl⟩
  have hPne : ∀ F ∈ P, F.carrier.Nonempty := by
    intro F hF
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨u, hu⟩ := ((hY c).mp hc).2
    exact ⟨⟨u⟩, hu⟩
  have hPdisj : (P : Set (FSSet Atom (DataWord S Atom))).PairwiseDisjoint FSSet.carrier := by
    intro F₁ hF₁ F₂ hF₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hF₂
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg (langFSSet A) h)
    have hdisj := configLang_disjoint_of_isUnambiguous hURA ((hY c₁).mp hc₁).1
      ((hY c₂).mp hc₂).1 hcne
    change Disjoint (langFSSet A c₁).carrier (langFSSet A c₂).carrier
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hPcov : (⋃ F ∈ P, F.carrier) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hmem : x.toList ∈ A.language.leftQuotient w := by
      rw [Language.mem_leftQuotient, hUniv]
      exact Set.mem_univ _
    have hq := congrArg (x.toList ∈ ·) (A.leftQuotient_language w)
    change (x.toList ∈ A.language.leftQuotient w) =
      (x.toList ∈ ⋃ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom)))) at hq
    rw [hq] at hmem
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨langFSSet A c,
      Finset.mem_image_of_mem _ ((hY c).mpr ⟨hc, ⟨_, hxc⟩⟩), hxc⟩
  have hbound : P.card ≤ partitionSizeBound l r :=
    card_le_of_isFinitePartition hℱinv hℱorb hℱdim hPsub hPne hPdisj hPcov
  rw [← hPcard]
  exact hbound

end Corollary

/-! ### Semantic lemmas on reachable and nonempty configurations -/

section Semantics

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

theorem mem_reachable_nil_iff {A : RegisterAutomaton M S Q r} {c : Config Q Atom r} :
    c ∈ A.reachable [] ↔ ∃ q ∈ A.init, Config.init q = c := by
  constructor
  · rintro ⟨q, hq, hr⟩
    cases hr
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, .nil _⟩

theorem mem_reachable_append_singleton_iff {A : RegisterAutomaton M S Q r}
    {w : List (S × Atom)} {p : S × Atom} {c' : Config Q Atom r} :
    c' ∈ A.reachable (w ++ [p]) ↔ ∃ c ∈ A.reachable w, A.Step c p c' := by
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨c, h₁, h₂⟩ := RegisterAutomaton.run_append_iff.mp hr
    cases h₂ with
    | cons hs hnil =>
      cases hnil
      exact ⟨c, ⟨q, hq, h₁⟩, hs⟩
  · rintro ⟨c, ⟨q, hq, h₁⟩, hs⟩
    exact ⟨q, hq, h₁.append (.cons hs (.nil _))⟩

theorem configLang_nonempty_of_step {A : RegisterAutomaton M S Q r} {c c' : Config Q Atom r}
    {p : S × Atom} (hs : A.Step c p c')
    (h : (A.configLang c' : Set (List (S × Atom))).Nonempty) :
    (A.configLang c : Set (List (S × Atom))).Nonempty := by
  obtain ⟨u, c'', hr, hacc⟩ := h
  exact ⟨p :: u, c'', .cons hs hr, hacc⟩

theorem configLang_nonempty_of_accept {A : RegisterAutomaton M S Q r} {c : Config Q Atom r}
    (h : c.state ∈ A.accept) : (A.configLang c : Set (List (S × Atom))).Nonempty :=
  ⟨[], c, .nil _, h⟩

end Semantics

/-! ### The truncated powerset automaton over nonempty configurations -/

/-- Explicit Corollary 1 bound `partitionSizeBound (Fintype.card Q * (r + 1) ^ r) r` for `Q`
control states and `r` registers, computed from the bound of Lemma 4. -/
def universalBound (Q : Type*) [Fintype Q] (r : ℕ) : ℕ :=
  partitionSizeBound (Fintype.card Q * (r + 1) ^ r) r

/-- States of the truncated powerset automaton: a finite set of configurations, or the overflow
state `none`. -/
abbrev TruncCfg (Q : Type*) (r : ℕ) : Type _ :=
  Option (Finset (Config Q ℕ r))

/-- The atoms of a state of the truncated powerset automaton. -/
def truncAtoms {Q : Type*} {r : ℕ} : TruncCfg Q r → Finset ℕ
  | none => ∅
  | some X => X.biUnion Config.atoms

namespace FinRA

variable {S Q : Type*} {r : ℕ} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]

/-- Successors of a finite set of configurations along `p`, keeping only configurations with a
nonempty configuration language. -/
def nextN (A : FinRA S Q r) (X : Finset (Config Q ℕ r)) (p : S × ℕ) : Finset (Config Q ℕ r) :=
  (X.biUnion fun c => A.next c p).filter fun c => A.nonemptyB c = true

/-- Initial configurations with a nonempty configuration language. -/
def startSet (A : FinRA S Q r) : Finset (Config Q ℕ r) :=
  (A.init.image Config.init).filter fun c => A.nonemptyB c = true

/-- Initial state of the truncated powerset automaton with bound `M`. -/
def truncStart (A : FinRA S Q r) (M : ℕ) : TruncCfg Q r :=
  if A.startSet.card ≤ M then some A.startSet else none

/-- Transition function of the truncated powerset automaton with bound `M`. -/
def truncStep (A : FinRA S Q r) (M : ℕ) : TruncCfg Q r → S × ℕ → TruncCfg Q r
  | none, _ => none
  | some X, p => if (A.nextN X p).card ≤ M then some (A.nextN X p) else none

/-- Run of the truncated powerset automaton on a word. -/
def truncEval (A : FinRA S Q r) (M : ℕ) (w : List (S × ℕ)) : TruncCfg Q r :=
  w.foldl (A.truncStep M) (A.truncStart M)

/-- Accepting states of the truncated powerset automaton: no overflow and some configuration
has an accepting control state. -/
def Good (A : FinRA S Q r) : TruncCfg Q r → Prop
  | none => False
  | some X => ∃ c ∈ X, c.state ∈ A.accept

instance (A : FinRA S Q r) : DecidablePred A.Good
  | none => isFalse id
  | some X => inferInstanceAs (Decidable (∃ c ∈ X, c.state ∈ A.accept))

theorem mem_nextN {A : FinRA S Q r} {X : Finset (Config Q ℕ r)} {p : S × ℕ}
    {c' : Config Q ℕ r} :
    c' ∈ A.nextN X p ↔ (∃ c ∈ X, c' ∈ A.next c p) ∧ A.nonemptyB c' = true := by
  simp [nextN]

theorem nextN_smul (A : FinRA S Q r) (π : Equiv.Perm ℕ) (X : Finset (Config Q ℕ r))
    (p : S × ℕ) : A.nextN (π • X) (p.1, π p.2) = π • A.nextN X p := by
  ext c'
  rw [← Finset.inv_smul_mem_iff, mem_nextN, mem_nextN, A.nonemptyB_iff, A.nonemptyB_iff,
    A.configLang_smul_nonempty_iff]
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨c, hc, hc'⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_smul_finset.mp hc
    refine ⟨d, hd, (A.mem_next_smul_iff π d (π⁻¹ • c') p).mp ?_⟩
    rwa [smul_inv_smul]
  · rintro ⟨d, hd, hd'⟩
    refine ⟨π • d, Finset.smul_mem_smul_finset hd, ?_⟩
    have h := (A.mem_next_smul_iff π d (π⁻¹ • c') p).mpr hd'
    rwa [smul_inv_smul] at h

theorem truncStep_smul (A : FinRA S Q r) (M : ℕ) (π : Equiv.Perm ℕ) (x : TruncCfg Q r)
    (p : S × ℕ) : A.truncStep M (π • x) (p.1, π p.2) = π • A.truncStep M x p := by
  cases x with
  | none => rfl
  | some X =>
    change (if (A.nextN (π • X) (p.1, π p.2)).card ≤ M then some (A.nextN (π • X) (p.1, π p.2))
      else none) = π • (if (A.nextN X p).card ≤ M then some (A.nextN X p) else none)
    rw [nextN_smul, Finset.card_smul_finset]
    split_ifs <;> rfl

omit [Fintype Q] in
theorem truncAtoms_smul (π : Equiv.Perm ℕ) (x : TruncCfg Q r) :
    truncAtoms (π • x) = (truncAtoms x).image π := by
  cases x with
  | none => rfl
  | some X =>
    change (π • X).biUnion Config.atoms = (X.biUnion Config.atoms).image π
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_smul_finset]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, ha⟩
      rw [atoms_smul, Finset.mem_image] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact ⟨b, ⟨c, hc, hb⟩, rfl⟩
    · rintro ⟨b, ⟨c, hc, hb⟩, rfl⟩
      exact ⟨π • c, ⟨c, hc, rfl⟩, by rw [atoms_smul]; exact Finset.mem_image_of_mem π hb⟩

omit [Fintype Q] in
theorem truncSmul_congr (π σ : Equiv.Perm ℕ) (x : TruncCfg Q r)
    (h : ∀ a ∈ truncAtoms x, π a = σ a) : π • x = σ • x := by
  cases x with
  | none => rfl
  | some X =>
    change some (π • X) = some (σ • X)
    rw [Finset.smul_finset_def, Finset.smul_finset_def]
    refine congrArg some (Finset.image_congr fun c hc => smul_congr π σ c fun a ha => h a ?_)
    exact Finset.mem_biUnion.mpr ⟨c, hc, ha⟩

theorem truncAtoms_truncStep_subset (A : FinRA S Q r) (M : ℕ) (x : TruncCfg Q r) (p : S × ℕ) :
    truncAtoms (A.truncStep M x p) ⊆ insert p.2 (truncAtoms x) := by
  cases x with
  | none => exact Finset.empty_subset _
  | some X =>
    change truncAtoms (if (A.nextN X p).card ≤ M then some (A.nextN X p) else none) ⊆ _
    split_ifs
    · intro a ha
      obtain ⟨c', hc', ha⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨⟨c, hc, hstep⟩, -⟩ := mem_nextN.mp hc'
      rcases Finset.mem_insert.mp (A.atoms_subset_of_mem_next c p c' hstep ha) with rfl | ha
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, ha⟩)
    · exact Finset.empty_subset _

/-- The truncated powerset automaton as a nominal transition system over `ℕ`-atoms. -/
def truncSystem (A : FinRA S Q r) (M : ℕ) : NominalSystem S (TruncCfg Q r) where
  atoms := truncAtoms
  next x p := {A.truncStep M x p}
  atoms_smul := truncAtoms_smul
  smul_congr := truncSmul_congr
  smul_mem_next π x p y hy := by
    rw [Finset.mem_singleton] at hy ⊢
    rw [hy, truncStep_smul]
  atoms_next_subset x p y hy := by
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact A.truncAtoms_truncStep_subset M x p

omit [Fintype Q] [DecidableEq Q] in
theorem card_biUnion_atoms_le (Y : Finset (Config Q ℕ r)) :
    (Y.biUnion Config.atoms).card ≤ Y.card * r :=
  Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => c.card_atoms_le)

omit [Fintype Q] [DecidableEq Q] in
theorem card_truncAtoms_le {M : ℕ} {x : TruncCfg Q r}
    (hx : ∀ Y, x = some Y → Y.card ≤ M) : (truncAtoms x).card ≤ M * r := by
  cases x with
  | none => exact Nat.zero_le _
  | some Y => exact (card_biUnion_atoms_le Y).trans (Nat.mul_le_mul_right r (hx Y rfl))

theorem card_truncAtoms_truncStep_le (A : FinRA S Q r) (M : ℕ) (x : TruncCfg Q r) (p : S × ℕ) :
    (truncAtoms (A.truncStep M x p)).card ≤ M * r := by
  apply card_truncAtoms_le
  intro Y hY
  cases x with
  | none => cases hY
  | some X =>
    change (if (A.nextN X p).card ≤ M then some (A.nextN X p) else none) = some Y at hY
    split_ifs at hY with h
    exact (Option.some.inj hY) ▸ h

theorem card_truncAtoms_truncStart_le (A : FinRA S Q r) (M : ℕ) :
    (truncAtoms (A.truncStart M)).card ≤ M * r := by
  apply card_truncAtoms_le
  intro Y hY
  change (if A.startSet.card ≤ M then some A.startSet else none) = some Y at hY
  split_ifs at hY with h
  exact (Option.some.inj hY) ▸ h

omit [Fintype Q] [DecidableEq Q] in
theorem finite_setOf_truncAtoms_subset [Finite Q] (P : Finset ℕ) :
    {x : TruncCfg Q r | truncAtoms x ⊆ P}.Finite := by
  classical
  have hC := finite_setOf_atoms_subset (Q := Q) (r := r) P
  refine ((((hC.toFinset.powerset : Finset (Finset (Config Q ℕ r))) : Set _).toFinite.image
    some).insert none).subset ?_
  intro x hx
  cases x with
  | none => exact Set.mem_insert _ _
  | some X =>
    refine Set.mem_insert_of_mem _ ⟨X, Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_), rfl⟩
    intro c hc
    rw [Set.Finite.mem_toFinset]
    exact fun a ha => hx (Finset.mem_biUnion.mpr ⟨c, hc, ha⟩)

theorem truncSystem_rreach_finite (A : FinRA S Q r) (M : ℕ) :
    (Reach (A.truncSystem M).rsucc (A.truncStart M)).Finite :=
  (A.truncSystem M).rreach_finite (K := M * r) (A.card_truncAtoms_truncStart_le M)
    (fun x p y hy => by
      rw [show y = A.truncStep M x p from Finset.mem_singleton.mp hy]
      exact A.card_truncAtoms_truncStep_le M x p)
    finite_setOf_truncAtoms_subset

/-- **Decision procedure** with truncation bound `M`: explore the finitely many states of the
truncated powerset automaton reachable through restricted successors and check that each of them
is accepting. -/
def decideUniversalWith (A : FinRA S Q r) (M : ℕ) : Bool :=
  decide (∀ y ∈ finClosure (A.truncSystem M).rsucc (A.truncStart M)
    (A.truncSystem_rreach_finite M), A.Good y)

/-- **Decision procedure** for universality of unambiguous register automata, with the bound of
Corollary 1. -/
def decideUniversal (A : FinRA S Q r) : Bool :=
  A.decideUniversalWith (universalBound Q r)

/-! ### Correctness -/

omit [Fintype S] [DecidableEq S] [Fintype Q] in
theorem good_smul_iff (A : FinRA S Q r) (π : Equiv.Perm ℕ) (x : TruncCfg Q r) :
    A.Good (π • x) ↔ A.Good x := by
  cases x with
  | none => exact Iff.rfl
  | some X =>
    change (∃ c ∈ π • X, c.state ∈ A.accept) ↔ ∃ c ∈ X, c.state ∈ A.accept
    constructor
    · rintro ⟨d, hd, hacc⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_smul_finset.mp hd
      exact ⟨c, hc, hacc⟩
    · rintro ⟨c, hc, hacc⟩
      exact ⟨π • c, Finset.smul_mem_smul_finset hc, hacc⟩

theorem truncEval_append_singleton (A : FinRA S Q r) (M : ℕ) (w : List (S × ℕ)) (p : S × ℕ) :
    A.truncEval M (w ++ [p]) = A.truncStep M (A.truncEval M w) p := by
  simp [truncEval, List.foldl_append]

theorem truncSystem_reaches_iff (A : FinRA S Q r) (M : ℕ) (y : TruncCfg Q r) :
    (A.truncSystem M).Reaches (A.truncStart M) y ↔ ∃ w, A.truncEval M w = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨w, rfl⟩ := ih
      obtain ⟨p, hp⟩ := hstep
      refine ⟨w ++ [p], ?_⟩
      rw [truncEval_append_singleton]
      exact (Finset.mem_singleton.mp hp).symm
  · rintro ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.refl
    | append_singleton w p ih =>
      rw [truncEval_append_singleton]
      exact Relation.ReflTransGen.tail ih ⟨p, Finset.mem_singleton_self _⟩

theorem decideUniversalWith_eq_true_iff (A : FinRA S Q r) (M : ℕ) :
    A.decideUniversalWith M = true ↔ ∀ w, A.Good (A.truncEval M w) := by
  rw [decideUniversalWith, decide_eq_true_eq,
    (A.truncSystem M).forall_mem_finClosure_iff _ A.Good (A.good_smul_iff)]
  constructor
  · intro h w
    exact h _ ((A.truncSystem_reaches_iff M _).mpr ⟨w, rfl⟩)
  · intro h y hy
    obtain ⟨w, rfl⟩ := (A.truncSystem_reaches_iff M y).mp hy
    exact h w

/-- The nonempty configurations of `A.toRA` reachable along `w`. -/
def NonemptyReachable (A : FinRA S Q r) (w : List (S × ℕ)) (c : Config Q ℕ r) : Prop :=
  c ∈ A.toRA.reachable w ∧ (A.toRA.configLang c : Set (List (S × ℕ))).Nonempty

theorem mem_startSet_iff (A : FinRA S Q r) (c : Config Q ℕ r) :
    c ∈ A.startSet ↔ A.NonemptyReachable [] c := by
  rw [startSet, Finset.mem_filter, Finset.mem_image, nonemptyB_iff, NonemptyReachable,
    mem_reachable_nil_iff]
  rfl

theorem mem_nextN_iff_of (A : FinRA S Q r) {X : Finset (Config Q ℕ r)} {w : List (S × ℕ)}
    (hX : ∀ c, c ∈ X ↔ A.NonemptyReachable w c) (p : S × ℕ) (c' : Config Q ℕ r) :
    c' ∈ A.nextN X p ↔ A.NonemptyReachable (w ++ [p]) c' := by
  rw [mem_nextN, nonemptyB_iff, NonemptyReachable, mem_reachable_append_singleton_iff]
  constructor
  · rintro ⟨⟨c, hc, hstep⟩, hne⟩
    exact ⟨⟨c, ((hX c).mp hc).1, mem_next.mp hstep⟩, hne⟩
  · rintro ⟨⟨c, hc, hstep⟩, hne⟩
    exact ⟨⟨c, (hX c).mpr ⟨hc, configLang_nonempty_of_step hstep hne⟩, mem_next.mpr hstep⟩, hne⟩

/-- Whenever the truncated powerset automaton has not overflowed, its state is exactly the set of
nonempty configurations reachable along the word read so far. -/
theorem mem_of_truncEval_eq_some (A : FinRA S Q r) (M : ℕ) {w : List (S × ℕ)}
    {X : Finset (Config Q ℕ r)} (h : A.truncEval M w = some X) (c : Config Q ℕ r) :
    c ∈ X ↔ A.NonemptyReachable w c := by
  induction w using List.reverseRecOn generalizing X c with
  | nil =>
    change (if A.startSet.card ≤ M then some A.startSet else none) = some X at h
    split_ifs at h
    rw [← Option.some.inj h, mem_startSet_iff]
  | append_singleton w p ih =>
    rw [truncEval_append_singleton] at h
    cases hw : A.truncEval M w with
    | none => rw [hw] at h; cases h
    | some Z =>
      rw [hw] at h
      change (if (A.nextN Z p).card ≤ M then some (A.nextN Z p) else none) = some X at h
      split_ifs at h
      rw [← Option.some.inj h]
      exact A.mem_nextN_iff_of (ih hw) p c

/-- **Soundness**: for every bound `M` and every register automaton (unambiguous or not), a
positive answer of the procedure implies universality. -/
theorem language_eq_univ_of_decideUniversalWith (A : FinRA S Q r) (M : ℕ)
    (h : A.decideUniversalWith M = true) : A.toRA.language = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have hgood := (A.decideUniversalWith_eq_true_iff M).mp h w
  cases hw : A.truncEval M w with
  | none => rw [hw] at hgood; exact hgood.elim
  | some X =>
    rw [hw] at hgood
    obtain ⟨c, hc, hacc⟩ := hgood
    exact ⟨c, ((A.mem_of_truncEval_eq_some M hw c).mp hc).1, hacc⟩

/-- For a universal URA and a bound `M` at least the bound of Corollary 1, the truncated powerset
automaton never overflows. -/
theorem exists_truncEval_eq_some (A : FinRA S Q r) (hURA : A.toRA.IsUnambiguous)
    (hUniv : A.toRA.language = Set.univ) {M : ℕ} (hM : universalBound Q r ≤ M)
    (w : List (S × ℕ)) : ∃ X, A.truncEval M w = some X := by
  have hcard : ∀ (v : List (S × ℕ)) (Y : Finset (Config Q ℕ r)),
      (∀ c, c ∈ Y ↔ A.NonemptyReachable v c) → Y.card ≤ M := by
    intro v Y hY
    have := card_le_of_nonemptyReachable A.toRA hURA hUniv v Y hY
    rw [Nat.card_eq_fintype_card] at this
    exact this.trans hM
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨A.startSet, ?_⟩
    change (if A.startSet.card ≤ M then some A.startSet else none) = some A.startSet
    exact ite_eq_left_iff.mpr fun h => absurd (hcard [] _ A.mem_startSet_iff) h
  | append_singleton w p ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨A.nextN X p, ?_⟩
    rw [truncEval_append_singleton, hX]
    change (if (A.nextN X p).card ≤ M then some (A.nextN X p) else none) = some (A.nextN X p)
    exact ite_eq_left_iff.mpr fun h =>
      absurd (hcard (w ++ [p]) _ (A.mem_nextN_iff_of (A.mem_of_truncEval_eq_some M hX) p)) h

/-- **Completeness**: for a universal URA, the procedure answers positively for every bound
`M ≥ universalBound Q r`. -/
theorem decideUniversalWith_of_language_eq_univ (A : FinRA S Q r)
    (hURA : A.toRA.IsUnambiguous) {M : ℕ} (hM : universalBound Q r ≤ M)
    (hUniv : A.toRA.language = Set.univ) : A.decideUniversalWith M = true := by
  refine (A.decideUniversalWith_eq_true_iff M).mpr fun w => ?_
  obtain ⟨X, hX⟩ := A.exists_truncEval_eq_some hURA hUniv hM w
  rw [hX]
  have hw : w ∈ A.toRA.language := hUniv ▸ Set.mem_univ w
  obtain ⟨c, hc, hacc⟩ := hw
  exact ⟨c, (A.mem_of_truncEval_eq_some M hX c).mpr ⟨hc, configLang_nonempty_of_accept hacc⟩,
    hacc⟩

/-- **Theorem 4** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021, citing Mottet and Quaas, STACS 2019,
Thm. 14), universality part, by the paper's proof through Lemma 4: for an unambiguous register
automaton over the equality atoms `ℕ` given by finite data, the computable procedure
`decideUniversal` answers `true` exactly when the automaton accepts every data word. The
containment and equality problems of Theorem 4, which the paper reduces to universality, are not
covered by this statement. -/
theorem decideUniversal_iff (A : FinRA S Q r) (hURA : A.toRA.IsUnambiguous) :
    A.decideUniversal = true ↔ A.toRA.language = Set.univ :=
  ⟨A.language_eq_univ_of_decideUniversalWith _,
    A.decideUniversalWith_of_language_eq_univ hURA le_rfl⟩

/-- Universality of an unambiguous register automaton over `ℕ`-atoms given by finite data is
decidable, by the computable procedure `decideUniversal`. -/
def decidableUniversal (A : FinRA S Q r) (hURA : A.toRA.IsUnambiguous) :
    Decidable (A.toRA.language = Set.univ) :=
  decidable_of_iff _ (A.decideUniversal_iff hURA)

end FinRA

end Cslib.Automata.Register.UniversalDecision
