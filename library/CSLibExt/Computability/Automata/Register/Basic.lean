/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.RelStructure
public import Mathlib.Computability.Language
public import Mathlib.Computability.MyhillNerode
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Data languages and register automata

This module formalizes Section 2 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021): equivariant data
languages (`Language (S × Atom)`), nondeterministic, deterministic, and unambiguous register
automata without guessing (`RegisterAutomaton`), and their foundational properties.

## Main definitions

* `Cslib.Automata.Register.DataWord`: nominal wrapper around `List (S × Atom)` bridging data
  languages with `Cslib.Nominal`.
* `Cslib.Automata.Register.RegisterAutomaton`: nondeterministic register automata without
  guessing, together with `IsDeterministic` (DRA), `IsUnambiguous` (URA), `IsNRARecognizable`,
  `IsDRARecognizable`, and `IsOneNRARecognizable`.

## Main results

* `RegisterAutomaton.language_equivariant`: every register automaton recognizes an equivariant
  data language.
* `RegisterAutomaton.reachable_finite`: without guessing, the set of configurations reachable
  along any data word is finite.
* `RegisterAutomaton.leftQuotient_language`: the left quotient `v⁻¹ L(A)` is the union of the
  configuration languages `L_c` for `c ∈ A.reachable v`.
* `RegisterAutomaton.configLang_supported`: `L_c` is supported by the finite set of atoms stored
  in the registers of `c`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2 and 5.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal
open scoped Pointwise

/-! ### Group actions on data words and data languages -/

section DataWords

variable {G S Atom : Type*}

/-- Componentwise action on a labeled data letter `(s, a) ∈ S × Atom` (trivial on `S`). -/
def actLetter [SMul G Atom] (g : G) (p : S × Atom) : S × Atom :=
  (p.1, g • p.2)

/-- Componentwise action on a data word `w ∈ (S × Atom)*`. -/
def actWord [SMul G Atom] (g : G) (w : List (S × Atom)) : List (S × Atom) :=
  w.map (actLetter g)

/-- Image action on a data language `L ⊆ (S × Atom)*`. -/
def actLang [SMul G Atom] (g : G) (L : Language (S × Atom)) : Language (S × Atom) :=
  actWord g '' L

@[simp]
theorem actWord_nil [SMul G Atom] (g : G) : actWord (S := S) (Atom := Atom) g [] = [] := rfl

@[simp]
theorem actWord_cons [SMul G Atom] (g : G) (p : S × Atom) (w : List (S × Atom)) :
    actWord g (p :: w) = actLetter g p :: actWord g w := rfl

@[simp]
theorem actWord_append [SMul G Atom] (g : G) (u v : List (S × Atom)) :
    actWord g (u ++ v) = actWord g u ++ actWord g v := List.map_append

@[simp]
theorem actWord_one [Monoid G] [MulAction G Atom] (w : List (S × Atom)) :
    actWord (1 : G) w = w := by
  induction w with
  | nil => rfl
  | cons p w ih => simp only [actWord_cons, actLetter, one_smul, ih]

@[simp]
theorem actWord_mul [Monoid G] [MulAction G Atom] (g₁ g₂ : G) (w : List (S × Atom)) :
    actWord (g₁ * g₂) w = actWord g₁ (actWord g₂ w) := by
  induction w with
  | nil => rfl
  | cons p w ih => simp only [actWord_cons, actLetter, mul_smul, ih]

theorem actWord_inv_cancel [Group G] [MulAction G Atom] (g : G) (w : List (S × Atom)) :
    actWord g⁻¹ (actWord g w) = w := by
  rw [← actWord_mul, inv_mul_cancel, actWord_one]

theorem actWord_cancel_inv [Group G] [MulAction G Atom] (g : G) (w : List (S × Atom)) :
    actWord g (actWord g⁻¹ w) = w := by
  rw [← actWord_mul, mul_inv_cancel, actWord_one]

theorem mem_actLang_iff [Group G] [MulAction G Atom] (g : G) (L : Language (S × Atom))
    (w : List (S × Atom)) :
    w ∈ actLang g L ↔ actWord g⁻¹ w ∈ L := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [actWord_inv_cancel]
  · intro h
    exact ⟨actWord g⁻¹ w, h, actWord_cancel_inv g w⟩

/-- A data language `L ⊆ (S × Atom)*` is `G`-equivariant when `actLang g L = L` for all `g : G`.
-/
def IsEquivariantLang (G : Type*) [SMul G Atom] (L : Language (S × Atom)) : Prop :=
  ∀ g : G, actLang g L = L

theorem isEquivariantLang_iff [Group G] [MulAction G Atom] {L : Language (S × Atom)} :
    IsEquivariantLang G L ↔ ∀ (g : G) (w : List (S × Atom)), actWord g w ∈ L ↔ w ∈ L := by
  constructor
  · intro h g w
    have hg := h g
    have hmem : actWord g w ∈ actLang g L ↔ actWord g w ∈ L := by rw [hg]
    rw [mem_actLang_iff, actWord_inv_cancel] at hmem
    exact hmem.symm
  · intro h g
    ext w
    rw [mem_actLang_iff]
    simpa [actWord_cancel_inv] using (h g (actWord g⁻¹ w)).symm

theorem IsEquivariantLang.compl [Group G] [MulAction G Atom] {L : Language (S × Atom)}
    (hL : IsEquivariantLang G L) : IsEquivariantLang G Lᶜ := by
  rw [isEquivariantLang_iff] at hL ⊢
  intro g w
  exact not_congr (hL g w)

/-- Finite set of atoms occurring in a data word `w`. -/
def wordAtoms [DecidableEq Atom] (w : List (S × Atom)) : Finset Atom :=
  (w.map Prod.snd).toFinset

theorem actWord_eq_self_of_fix_wordAtoms [DecidableEq Atom] [Monoid G] [MulAction G Atom]
    {g : G} {w : List (S × Atom)} (h : ∀ a ∈ wordAtoms w, g • a = a) :
    actWord g w = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have hp : g • p.2 = p.2 := h p.2 (by simp [wordAtoms])
    have hw : actWord g w = w := ih fun a ha => by
      apply h a
      simp only [wordAtoms, List.map_cons, List.toFinset_cons, Finset.mem_insert]
      exact Or.inr ha
    simp only [actWord_cons, actLetter, hp, hw]

/-- A thin nominal wrapper around `List (S × Atom)` equipped with the canonical `G`-action
`g • ⟨w⟩ = ⟨actWord g w⟩`, avoiding global `MulAction` instances on `List` or `Prod`. -/
@[ext]
structure DataWord (S Atom : Type*) where
  /-- The underlying list of labeled atoms. -/
  toList : List (S × Atom)

namespace DataWord

instance [Monoid G] [MulAction G Atom] : MulAction G (DataWord S Atom) where
  smul g w := ⟨actWord g w.toList⟩
  one_smul w := DataWord.ext (actWord_one w.toList)
  mul_smul g₁ g₂ w := DataWord.ext (actWord_mul g₁ g₂ w.toList)

@[simp]
theorem smul_toList [Monoid G] [MulAction G Atom] (g : G) (w : DataWord S Atom) :
    (g • w).toList = actWord g w.toList := rfl

instance [DecidableEq Atom] : PermNominalSet Atom (DataWord S Atom) where
  finiteSupport w :=
    ⟨wordAtoms w.toList, fun _ hπ =>
      DataWord.ext (actWord_eq_self_of_fix_wordAtoms fun _ ha => hπ ha)⟩

/-- Convert a `Language (S × Atom)` into a set of `DataWord S Atom`. -/
def ofLang (L : Language (S × Atom)) : Set (DataWord S Atom) :=
  {w | w.toList ∈ L}

@[simp]
theorem mem_ofLang (L : Language (S × Atom)) (w : DataWord S Atom) :
    w ∈ ofLang L ↔ w.toList ∈ L := Iff.rfl

theorem smul_ofLang [Group G] [MulAction G Atom] (g : G) (L : Language (S × Atom)) :
    g • ofLang L = ofLang (actLang g L) := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_ofLang, mem_ofLang, mem_actLang_iff]
  rfl

theorem ofLang_injective : Function.Injective (ofLang (S := S) (Atom := Atom)) := by
  intro L₁ L₂ h
  ext w
  exact congrArg (fun K => (⟨w⟩ : DataWord S Atom) ∈ K) h |>.to_iff

end DataWord

end DataWords

/-! ### Register automata: syntax, configurations, runs, and semantics -/

/-- A transition rule `(p, s, φ, st, q)` of a register automaton with `r` registers over signature
`Sig`. -/
structure TransitionRule (Q S : Type*) (Sig : ℕ → Type*) (r : ℕ) where
  /-- Source control state. -/
  src : Q
  /-- Input label. -/
  label : S
  /-- Quantifier-free guard formula over the registers and current input atom. -/
  guard : QFFormula Sig r
  /-- Optional register in which to store the current input atom (`none` keeps registers unchanged).
  -/
  store : Option (Fin r)
  /-- Target control state. -/
  dst : Q

/-- A nondeterministic register automaton (NRA) without guessing over relational structure `M`,
label alphabet `S` (not required to be finite; only the set of rules is), control states `Q`, and
`r` registers. -/
structure RegisterAutomaton {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom)
    (S Q : Type*) (r : ℕ) where
  /-- Initial control states. -/
  init : Set Q
  /-- Accepting control states. -/
  accept : Set Q
  /-- Set of transition rules. -/
  rules : Set (TransitionRule Q S Sig r)
  /-- Finiteness of the transition rule set. -/
  rules_finite : rules.Finite

/-- A configuration `q(a)` of a register automaton with `r` registers: a control state `q : Q` and
partial register contents `a : Fin r → Option Atom`. -/
@[ext]
structure Config (Q Atom : Type*) (r : ℕ) where
  /-- Control state. -/
  state : Q
  /-- Register valuation (`none` denotes an empty/undefined register `⊥`). -/
  regs : Fin r → Option Atom

namespace Config

variable {G Q Atom : Type*} {r : ℕ}

instance [Monoid G] [MulAction G Atom] : MulAction G (Config Q Atom r) where
  smul g c := ⟨c.state, g • c.regs⟩
  one_smul _ := Config.ext rfl (one_smul _ _)
  mul_smul _ _ _ := Config.ext rfl (mul_smul _ _ _)

@[simp]
theorem smul_state [Monoid G] [MulAction G Atom] (g : G) (c : Config Q Atom r) :
    (g • c).state = c.state := rfl

@[simp]
theorem smul_regs [Monoid G] [MulAction G Atom] (g : G) (c : Config Q Atom r) :
    (g • c).regs = g • c.regs := rfl

/-- Finite set of atoms currently stored in the registers of a configuration. -/
def atoms [DecidableEq Atom] (c : Config Q Atom r) : Finset Atom :=
  Finset.univ.biUnion fun i => (c.regs i).toFinset

theorem card_atoms_le [DecidableEq Atom] (c : Config Q Atom r) : c.atoms.card ≤ r := by
  calc c.atoms.card ≤ ∑ i : Fin r, ((c.regs i).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ => by cases c.regs i <;> simp
    _ = r := by simp

instance [DecidableEq Atom] : PermNominalSet Atom (Config Q Atom r) where
  finiteSupport c := by
    refine ⟨c.atoms, fun π hπ => Config.ext rfl (funext fun i => ?_)⟩
    change Option.map π (c.regs i) = c.regs i
    cases hci : c.regs i with
    | none => rfl
    | some a =>
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hci]⟩
      exact congrArg some (hπ ha)

/-- Update register valuation `a` by storing `x` into register `st`, or leaving `a` unchanged if
`st = none`. -/
def update (a : Fin r → Option Atom) (st : Option (Fin r)) (x : Atom) : Fin r → Option Atom :=
  match st with
  | none => a
  | some i => Function.update a i (some x)

theorem update_smul [Monoid G] [MulAction G Atom] (g : G) (a : Fin r → Option Atom)
    (st : Option (Fin r)) (x : Atom) :
    update (g • a) st (g • x) = g • update a st x := by
  cases st with
  | none => rfl
  | some i =>
    funext j
    by_cases hji : j = i
    · subst hji
      simp [update]
    · simp [update, hji]

/-- Initial configuration at control state `q` with all registers empty (`none`). -/
def init (q : Q) : Config Q Atom r :=
  ⟨q, fun _ => none⟩

@[simp]
theorem smul_init [Monoid G] [MulAction G Atom] (g : G) (q : Q) :
    g • (init q : Config Q Atom r) = init q := by
  ext i
  · rfl
  · rfl

/-- Orbit bound on configurations of a register automaton with finite control states over equality
atoms. -/
theorem hasAtMostOrbits_config (Q Atom : Type*) [Finite Q] [Infinite Atom] (r : ℕ) :
    HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (Config Q Atom r))
      (Nat.card Q * (r + 1) ^ r) := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨reps, hcard, -, hcov⟩ := hasAtMostOrbits_fin_option Atom r
  let creps : Finset (Config Q Atom r) :=
    (Finset.univ : Finset Q).biUnion fun q => reps.image fun a => ⟨q, a⟩
  refine ⟨creps, ?_, Set.subset_univ _, ?_⟩
  · calc creps.card ≤ ∑ q : Q, (reps.image fun a => (⟨q, a⟩ : Config Q Atom r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _q : Q, reps.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = Fintype.card Q * reps.card := by simp
      _ = Nat.card Q * reps.card := by rw [Nat.card_eq_fintype_card]
      _ ≤ Nat.card Q * (r + 1) ^ r := Nat.mul_le_mul_left _ hcard
  · intro c _
    obtain ⟨a, ha, π, hπ⟩ := hcov c.regs (Set.mem_univ c.regs)
    refine ⟨⟨c.state, a⟩, Finset.mem_biUnion.mpr
      ⟨c.state, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩, π, ?_⟩
    exact Config.ext rfl hπ

end Config

namespace RegisterAutomaton

variable {Sig : ℕ → Type*} {Atom S Q Q' : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- One-step transition `c --(s, a)--> c'` induced by a rule of `A`. -/
def Step (A : RegisterAutomaton M S Q r) (c : Config Q Atom r) (p : S × Atom)
    (c' : Config Q Atom r) : Prop :=
  ∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.dst = c'.state ∧
    QFFormula.evalPartial M c.regs p.2 t.guard ∧ c'.regs = Config.update c.regs t.store p.2

/-- Multi-step run from configuration `c` to configuration `c'` along data word `w`. -/
inductive Run (A : RegisterAutomaton M S Q r) :
    Config Q Atom r → List (S × Atom) → Config Q Atom r → Prop
  | nil (c : Config Q Atom r) : Run A c [] c
  | cons {c c₁ c₂ : Config Q Atom r} {p : S × Atom} {w : List (S × Atom)} :
      Step A c p c₁ → Run A c₁ w c₂ → Run A c (p :: w) c₂

theorem Run.append {A : RegisterAutomaton M S Q r} {c₁ c₂ c₃ : Config Q Atom r}
    {u v : List (S × Atom)} (h₁ : A.Run c₁ u c₂) (h₂ : A.Run c₂ v c₃) :
    A.Run c₁ (u ++ v) c₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem run_append_iff {A : RegisterAutomaton M S Q r} {c₁ c₃ : Config Q Atom r}
    {u v : List (S × Atom)} :
    A.Run c₁ (u ++ v) c₃ ↔ ∃ c₂, A.Run c₁ u c₂ ∧ A.Run c₂ v c₃ := by
  constructor
  · intro h
    induction u generalizing c₁ with
    | nil => exact ⟨c₁, .nil _, h⟩
    | cons p u ih =>
      cases h with
      | cons hs hr =>
        obtain ⟨c₂, h₁, h₂⟩ := ih hr
        exact ⟨c₂, .cons hs h₁, h₂⟩
  · rintro ⟨c₂, h₁, h₂⟩
    exact h₁.append h₂

/-- Configurations of `A` reachable from an initial configuration along word `w`. -/
def reachable (A : RegisterAutomaton M S Q r) (w : List (S × Atom)) : Set (Config Q Atom r) :=
  {c | ∃ q₀ ∈ A.init, A.Run (Config.init q₀) w c}

/-- Language accepted by `A` starting from configuration `c`. -/
def configLang (A : RegisterAutomaton M S Q r) (c : Config Q Atom r) : Language (S × Atom) :=
  {w | ∃ c', A.Run c w c' ∧ c'.state ∈ A.accept}

/-- Language recognized by register automaton `A`. -/
def language (A : RegisterAutomaton M S Q r) : Language (S × Atom) :=
  {w | ∃ c ∈ A.reachable w, c.state ∈ A.accept}

theorem mem_language_iff (A : RegisterAutomaton M S Q r) (w : List (S × Atom)) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.init, ∃ c, A.Run (Config.init q₀) w c ∧ c.state ∈ A.accept := by
  simp only [language, reachable, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, ⟨q₀, hq₀, hr⟩, ha⟩ => ⟨q₀, hq₀, c, hr, ha⟩,
    fun ⟨q₀, hq₀, c, hr, ha⟩ => ⟨c, ⟨q₀, hq₀, hr⟩, ha⟩⟩

/-- Left quotient `v⁻¹ L(A)` equals the union of configuration languages `L_c` for
`c ∈ A.reachable v`. -/
theorem leftQuotient_language (A : RegisterAutomaton M S Q r) (v : List (S × Atom)) :
    (A.language.leftQuotient v : Set (List (S × Atom))) =
      ⋃ c ∈ A.reachable v, (A.configLang c : Set (List (S × Atom))) := by
  ext w
  change w ∈ A.language.leftQuotient v ↔
    w ∈ ⋃ c ∈ A.reachable v, (A.configLang c : Set (List (S × Atom)))
  rw [Language.mem_leftQuotient, mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, c', hr, hacc⟩
    obtain ⟨c, h₁, h₂⟩ := run_append_iff.mp hr
    exact Set.mem_iUnion₂.mpr ⟨c, ⟨q₀, hq₀, h₁⟩, c', h₂, hacc⟩
  · intro hw
    obtain ⟨c, ⟨q₀, hq₀, h₁⟩, c', h₂, hacc⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨q₀, hq₀, c', h₁.append h₂, hacc⟩

/-- Step equivariance under `RelAut M`. -/
theorem step_aut (A : RegisterAutomaton M S Q r) (π : RelAut M) {c c' : Config Q Atom r}
    {p : S × Atom} :
    A.Step (π • c) (actLetter π p) (π • c') ↔ A.Step c p c' := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    refine ⟨t, ht, hsrc, hlab, hdst, (QFFormula.evalPartial_aut M π c.regs p.2 t.guard).mp hguard,
      ?_⟩
    have h1 : π • c'.regs = π • Config.update c.regs t.store p.2 := by
      change π • c'.regs = Config.update (π • c.regs) t.store (π • p.2) at hregs
      rwa [Config.update_smul] at hregs
    exact MulAction.injective π h1
  · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
    refine ⟨t, ht, hsrc, hlab, hdst, (QFFormula.evalPartial_aut M π c.regs p.2 t.guard).mpr hguard,
      ?_⟩
    change π • c'.regs = Config.update (π • c.regs) t.store (π • p.2)
    rw [hregs, Config.update_smul]

/-- Run equivariance under `RelAut M`. -/
theorem run_aut (A : RegisterAutomaton M S Q r) (π : RelAut M) {c c' : Config Q Atom r}
    {w : List (S × Atom)} :
    A.Run (π • c) (actWord π w) (π • c') ↔ A.Run c w c' := by
  have hfwd : ∀ (σ : RelAut M) {c₁ c₂ : Config Q Atom r} {u : List (S × Atom)},
      A.Run c₁ u c₂ → A.Run (σ • c₁) (actWord σ u) (σ • c₂) := by
    intro σ c₁ c₂ u h
    induction h with
    | nil _ => exact .nil _
    | cons hs _ ih => exact .cons ((step_aut A σ).mpr hs) ih
  constructor
  · intro h
    have h' := hfwd π⁻¹ h
    rwa [inv_smul_smul, inv_smul_smul, actWord_inv_cancel] at h'
  · exact hfwd π

/-- Reachable configuration sets are equivariant under `RelAut M`. -/
theorem reachable_actWord (A : RegisterAutomaton M S Q r) (π : RelAut M) (w : List (S × Atom)) :
    A.reachable (actWord π w) = π • A.reachable w := by
  ext c
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [reachable, Set.mem_ofPred_eq]
  refine exists_congr fun q₀ => and_congr_right fun _ => ?_
  have h := run_aut A π (c := Config.init q₀) (c' := π⁻¹ • c) (w := w)
  rwa [Config.smul_init, smul_inv_smul] at h

/-- Configuration languages are equivariant in the configuration: `L_{π • c} = π • L_c`. -/
theorem configLang_smul (A : RegisterAutomaton M S Q r) (π : RelAut M) (c : Config Q Atom r) :
    A.configLang (π • c) = actLang π (A.configLang c) := by
  ext w
  rw [mem_actLang_iff]
  simp only [configLang]
  constructor
  · rintro ⟨c', hr, hacc⟩
    refine ⟨π⁻¹ • c', ?_, hacc⟩
    have h := (run_aut A π (c := c) (c' := π⁻¹ • c') (w := actWord π⁻¹ w)).mp
      (by simpa [smul_inv_smul, actWord_cancel_inv] using hr)
    exact h
  · rintro ⟨c', hr, hacc⟩
    refine ⟨π • c', ?_, hacc⟩
    have h := (run_aut A π (c := c) (c' := c') (w := actWord π⁻¹ w)).mpr hr
    rwa [actWord_cancel_inv] at h

/-- Every register automaton recognizes an equivariant data language. -/
theorem language_equivariant (A : RegisterAutomaton M S Q r) :
    IsEquivariantLang (RelAut M) A.language := by
  rw [isEquivariantLang_iff]
  intro π w
  simp only [mem_language_iff]
  refine exists_congr fun q₀ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hr, hacc⟩
    refine ⟨π⁻¹ • c, ?_, hacc⟩
    have h := (run_aut A π (c := Config.init q₀) (c' := π⁻¹ • c) (w := w)).mp
      (by simpa [Config.smul_init, smul_inv_smul] using hr)
    exact h
  · rintro ⟨c, hr, hacc⟩
    refine ⟨π • c, ?_, hacc⟩
    have h := (run_aut A π (c := Config.init q₀) (c' := c) (w := w)).mpr hr
    rwa [Config.smul_init] at h

/-- Without guessing, the set of configurations reachable along any data word is finite. -/
theorem reachable_finite [Finite Q] (A : RegisterAutomaton M S Q r) (w : List (S × Atom)) :
    (A.reachable w).Finite := by
  induction w using List.reverseRecOn with
  | nil =>
    have hsub : A.reachable [] ⊆ Set.range (Config.init (Atom := Atom) (r := r)) := by
      rintro c ⟨q₀, -, hr⟩
      cases hr
      exact ⟨q₀, rfl⟩
    exact (Set.finite_range _).subset hsub
  | append_singleton w p ih =>
    let stepOut : Config Q Atom r × TransitionRule Q S Sig r → Config Q Atom r :=
      fun ⟨c, t⟩ => ⟨t.dst, Config.update c.regs t.store p.2⟩
    have hsub : A.reachable (w ++ [p]) ⊆ stepOut '' (A.reachable w ×ˢ A.rules) := by
      rintro c' ⟨q₀, hq₀, hr⟩
      obtain ⟨c, h1, h2⟩ := (run_append_iff).mp hr
      cases h2 with
      | cons hs hnil =>
        cases hnil
        obtain ⟨t, ht, -, -, hdst, -, hregs⟩ := hs
        refine ⟨(c, t), ⟨⟨q₀, hq₀, h1⟩, ht⟩, ?_⟩
        exact Config.ext hdst hregs.symm
    exact ((ih.prod A.rules_finite).image stepOut).subset hsub

/-- Over equality atoms, the configuration language `L_c` (as a set of `DataWord`s) is supported
by the finite set of atoms stored in `c`'s registers. -/
theorem configLang_supported [DecidableEq Atom]
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    MulAction.Supports (Equiv.Perm Atom) (c.atoms : Set Atom)
      (DataWord.ofLang (A.configLang c)) := by
  intro π hπ
  let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π
  have hfix : π' • c = c := by
    refine Config.ext rfl (funext fun i => ?_)
    change Option.map π (c.regs i) = c.regs i
    cases hci : c.regs i with
    | none => rfl
    | some a =>
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hci]⟩
      exact congrArg some (hπ ha)
  have h1 : A.configLang (π' • c) = actLang π' (A.configLang c) := configLang_smul A π' c
  rw [hfix] at h1
  have hact : actLang π' (A.configLang c) = actLang π (A.configLang c) := rfl
  rw [DataWord.smul_ofLang, ← hact]
  exact congrArg DataWord.ofLang h1.symm

/-- Explicit run trace `c₀, c₁, …, cₙ` along a word `w` of length `n`. -/
def IsRunTrace (A : RegisterAutomaton M S Q r) (w : List (S × Atom))
    (cs : List (Config Q Atom r)) : Prop :=
  ∃ hlen : cs.length = w.length + 1,
    (∃ q₀ ∈ A.init, cs[0]'(by omega) = Config.init q₀) ∧
    ∀ (i : ℕ) (hi : i < w.length),
      A.Step (cs[i]'(by omega)) (w[i]'hi) (cs[i + 1]'(by omega))

/-- Accepting run trace along `w`. -/
def IsAcceptingRunTrace (A : RegisterAutomaton M S Q r) (w : List (S × Atom))
    (cs : List (Config Q Atom r)) : Prop :=
  A.IsRunTrace w cs ∧ ∃ h : 0 < cs.length, (cs[cs.length - 1]'(by omega)).state ∈ A.accept

/-- A register automaton is *deterministic* (DRA) if it has a unique initial state and any two
rules from the same `(p, s)` with jointly satisfiable guards share their store register and target
state (Section 2). -/
def IsDeterministic (A : RegisterAutomaton M S Q r) : Prop :=
  (∃! q, q ∈ A.init) ∧
    ∀ t₁ ∈ A.rules, ∀ t₂ ∈ A.rules,
      t₁.src = t₂.src → t₁.label = t₂.label →
      QFFormula.Satisfiable M (.and t₁.guard t₂.guard) →
      t₁.store = t₂.store ∧ t₁.dst = t₂.dst

/-- A register automaton is *unambiguous* (URA) if every data word has at most one accepting run
trace. -/
def IsUnambiguous (A : RegisterAutomaton M S Q r) : Prop :=
  ∀ w cs₁ cs₂, A.IsAcceptingRunTrace w cs₁ → A.IsAcceptingRunTrace w cs₂ → cs₁ = cs₂

/-- In a deterministic register automaton, every configuration has at most one successor per input
letter. -/
theorem step_unique_of_isDeterministic {A : RegisterAutomaton M S Q r}
    (hdet : A.IsDeterministic) {c c₁ c₂ : Config Q Atom r} {p : S × Atom}
    (h₁ : A.Step c p c₁) (h₂ : A.Step c p c₂) : c₁ = c₂ := by
  obtain ⟨t₁, ht₁, hsrc₁, hlab₁, hdst₁, hguard₁, hregs₁⟩ := h₁
  obtain ⟨t₂, ht₂, hsrc₂, hlab₂, hdst₂, hguard₂, hregs₂⟩ := h₂
  have hsat := QFFormula.satisfiable_and_of_evalPartial hguard₁ hguard₂
  obtain ⟨hst, hdst⟩ := hdet.2 t₁ ht₁ t₂ ht₂ (hsrc₁.trans hsrc₂.symm) (hlab₁.trans hlab₂.symm) hsat
  exact Config.ext (hdst₁.symm.trans (hdst.trans hdst₂)) (hregs₁.trans (hst ▸ hregs₂.symm))

/-- In a deterministic register automaton, every word reaches at most one configuration. -/
theorem reachable_subsingleton_of_isDeterministic {A : RegisterAutomaton M S Q r}
    (hdet : A.IsDeterministic) (w : List (S × Atom)) :
    (A.reachable w).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  induction w using List.reverseRecOn generalizing c₁ c₂ with
  | nil =>
    obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
    obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
    cases hr₁
    cases hr₂
    obtain ⟨q₀, -, huniq⟩ := hdet.1
    rw [huniq q₁ hq₁, huniq q₂ hq₂]
  | append_singleton w p ih =>
    obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
    obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
    obtain ⟨m₁, hm₁, hlast₁⟩ := run_append_iff.mp hr₁
    obtain ⟨m₂, hm₂, hlast₂⟩ := run_append_iff.mp hr₂
    cases hlast₁ with
    | cons hs₁ hnil₁ =>
      cases hnil₁
      cases hlast₂ with
      | cons hs₂ hnil₂ =>
        cases hnil₂
        have hm : m₁ = m₂ := ih ⟨q₁, hq₁, hm₁⟩ ⟨q₂, hq₂, hm₂⟩
        subst hm
        exact step_unique_of_isDeterministic hdet hs₁ hs₂

/-- Reindexing control states along an equivalence `e : Q ≃ Q'`. -/
def reindex (e : Q ≃ Q') (A : RegisterAutomaton M S Q r) : RegisterAutomaton M S Q' r where
  init := e '' A.init
  accept := e '' A.accept
  rules := (fun t => ⟨e t.src, t.label, t.guard, t.store, e t.dst⟩) '' A.rules
  rules_finite := A.rules_finite.image _

theorem language_reindex (e : Q ≃ Q') (A : RegisterAutomaton M S Q r) :
    (A.reindex e).language = A.language := by
  have hstep : ∀ {c₁ c₂ : Config Q Atom r} {p : S × Atom},
      (A.reindex e).Step ⟨e c₁.state, c₁.regs⟩ p ⟨e c₂.state, c₂.regs⟩ ↔ A.Step c₁ p c₂ := by
    intro c₁ c₂ p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hguard, hregs⟩
      exact ⟨t, ht, e.injective hsrc, hlab, e.injective hdst, hguard, hregs⟩
    · rintro ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩
      exact ⟨⟨e t.src, t.label, t.guard, t.store, e t.dst⟩, ⟨t, ht, rfl⟩,
        congrArg e hsrc, hlab, congrArg e hdst, hguard, hregs⟩
  have hrun : ∀ {c₁ c₂ : Config Q Atom r} {w : List (S × Atom)},
      (A.reindex e).Run ⟨e c₁.state, c₁.regs⟩ w ⟨e c₂.state, c₂.regs⟩ ↔ A.Run c₁ w c₂ := by
    intro c₁ c₂ w
    constructor
    · intro h
      induction w generalizing c₁ with
      | nil =>
        generalize hc₁' : (⟨e c₁.state, c₁.regs⟩ : Config Q' Atom r) = a₁ at h
        generalize hc₂' : (⟨e c₂.state, c₂.regs⟩ : Config Q' Atom r) = a₂ at h
        cases h with
        | nil _ =>
          have hEq : (⟨e c₁.state, c₁.regs⟩ : Config Q' Atom r) = ⟨e c₂.state, c₂.regs⟩ :=
            hc₁'.trans hc₂'.symm
          have hst : c₁.state = c₂.state := e.injective (congrArg Config.state hEq)
          have hrg : c₁.regs = c₂.regs := congrArg (Config.regs (Q := Q')) hEq
          have hc : c₁ = c₂ := Config.ext hst hrg
          subst hc
          exact .nil _
      | cons p w ih =>
        cases h with
        | @cons _ cm _ _ _ hs hr =>
          let cm' : Config Q Atom r := ⟨e.symm cm.state, cm.regs⟩
          have hcm : cm = ⟨e cm'.state, cm'.regs⟩ := by
            cases cm
            simp [cm']
          rw [hcm] at hs hr
          exact .cons (hstep.mp hs) (ih hr)
    · intro h
      induction h with
      | nil _ => exact .nil _
      | cons hs _ ih => exact .cons (hstep.mpr hs) ih
  ext w
  simp only [mem_language_iff, reindex]
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, c, hr, ⟨qf, hqf, hEq⟩⟩
    let c' : Config Q Atom r := ⟨qf, c.regs⟩
    have hc : c = ⟨e c'.state, c'.regs⟩ := Config.ext hEq.symm rfl
    rw [hc] at hr
    exact ⟨q₀, hq₀, c', hrun.mp hr, hqf⟩
  · rintro ⟨q₀, hq₀, c, hr, hacc⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, ⟨e c.state, c.regs⟩, hrun.mpr hr, ⟨c.state, hacc, rfl⟩⟩

theorem isDeterministic_reindex (e : Q ≃ Q') {A : RegisterAutomaton M S Q r}
    (hdet : A.IsDeterministic) : (A.reindex e).IsDeterministic := by
  constructor
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    refine ⟨e q₀, ⟨q₀, hq₀, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact congrArg e (huniq q hq)
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hsrc hlab hsat
    obtain ⟨hst, hdst⟩ := hdet.2 t₁ ht₁ t₂ ht₂ (e.injective hsrc) hlab hsat
    exact ⟨hst, congrArg e hdst⟩

end RegisterAutomaton

/-! ### Recognizability classes and DRA closure under complement -/

/-- A data language is NRA-recognizable over `M` if it is recognized by some register automaton
with a positive number of registers and finitely many control states. -/
def IsNRARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : RegisterAutomaton M S Q r),
    A.language = L

/-- A data language is DRA-recognizable over `M` if it is recognized by some deterministic register
automaton with a positive number of registers and finitely many control states. -/
def IsDRARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : RegisterAutomaton M S Q r),
    A.IsDeterministic ∧ A.language = L

/-- A data language is `1`-NRA-recognizable over `M` if it is recognized by a register automaton
with one register. -/
def IsOneNRARecognizable {Sig : ℕ → Type*} {Atom S : Type*} (M : RelStructure Sig Atom)
    (L : Language (S × Atom)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : RegisterAutomaton M S Q 1), A.language = L

/-- Every DRA-recognizable language is NRA-recognizable. -/
theorem IsDRARecognizable.toNRA {Sig : ℕ → Type*} {Atom S : Type*} {M : RelStructure Sig Atom}
    {L : Language (S × Atom)} (h : IsDRARecognizable M L) : IsNRARecognizable M L := by
  obtain ⟨r, hr, Q, hQ, A, -, hL⟩ := h
  exact ⟨r, hr, Q, hQ, A, hL⟩

/-- Helper to package an automaton with control states in any universe into `IsDRARecognizable`. -/
theorem isDRARecognizable_of_finite {Sig : ℕ → Type*} {Atom S Q : Type*} [Finite Q]
    {M : RelStructure Sig Atom} {r : ℕ} (hr : 0 < r) (A : RegisterAutomaton M S Q r)
    (hdet : A.IsDeterministic) : IsDRARecognizable M A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨r, hr, Fin n, inferInstance, A.reindex e, A.isDeterministic_reindex e hdet,
    A.language_reindex e⟩

/-- Helper to package an automaton with control states in any universe into `IsNRARecognizable`. -/
theorem isNRARecognizable_of_finite {Sig : ℕ → Type*} {Atom S Q : Type*} [Finite Q]
    {M : RelStructure Sig Atom} {r : ℕ} (hr : 0 < r) (A : RegisterAutomaton M S Q r) :
    IsNRARecognizable M A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨r, hr, Fin n, inferInstance, A.reindex e, A.language_reindex e⟩

end Cslib.Automata.Register
