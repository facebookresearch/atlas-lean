/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

/-!
# Most permissive Boolean networks and completeness for refinements

A Boolean network on `n` components is a map `f : (Fin n → Bool) → Fin n → Bool`. Under the
most permissive semantics each component is in one of four states (`MPState`): the Boolean
values `zero` and `one`, and the dynamic states `up` (increasing) and `down` (decreasing), which
may be read as either Boolean value. `MPStep f` is the transition relation: exactly one component
changes state, from `zero` or `down` to `up` (resp. from `one` or `up` to `down`) when some
admissible Boolean reading of the configuration makes its local function true (resp. false), or
from `up` to `one` or from `down` to `zero` at any time.

A multivalued network with values `{0, …, m}` is a map
`F : (Fin n → Fin (m + 1)) → Fin n → SignType`, giving each component a direction of change; its
asynchronous transitions (`AsyncStep F`) go from `y` to a different configuration in which every
component that changes has changed by `F y i`.
`F` refines `f` (`Refines F f`) when each nonzero `F y i` is matched by the value of `f · i` at
some binarization of `y` (`binarizations y`: `0` read as `false`, `m` as `true`, other values
free). An ODE vector field on the nonnegative orthant refines `f` in the same way
(`RefinesODE`), with binarizations that only read `0` as `false`.

## Main results

* `exists_reflTransGen_mpStep_of_refines`: completeness. Every asynchronous trajectory of a
  multivalued refinement of `f` is followed by a most permissive trajectory of `f`, from every
  compatible configuration to the compatible configuration whose dynamic states record the net
  direction of change of each component.
* `reflTransGen_mpStep_of_refinesODE`: for an ODE refinement, from every most permissive reading of
  a state the network reaches the configuration whose dynamic states follow the signs of the
  vector field at that state.
* `reflTransGen_mpStep_of_refines_boolean`: between Boolean configurations, reachability in a
  multivalued refinement with values `{0, …, m}`, `m ≥ 1`, implies most permissive reachability.
* `exists_refines_reflTransGen_of_mpStep`: tightness. A most permissive trajectory between Boolean
  configurations is matched by an asynchronous trajectory of some refinement with values
  `{0, 1, 2}`.
* `reflTransGen_mpStep_iff_exists_refines`: most permissive reachability between Boolean
  configurations holds exactly when, for some `m ≥ 1`, some multivalued refinement with values
  `{0, …, m}` reaches the matching configuration.
* `asynchronous_incomplete`: for a three-component network, a refinement with values `{0, 1, 2}`
  reaches the all-`2` configuration from the all-`0` one and the most permissive semantics reaches
  the all-`one` configuration from the all-`zero` one, while neither the asynchronous nor the
  synchronous Boolean semantics reaches the all-`true` vector from the all-`false` one.

## References

* [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and scalable
  modeling of biological networks*][pauleve2020reconciling]
-/

public section

namespace Domains.Biology.SystemsBiology.MostPermissiveBooleanNetworks

open Relation

/-- The four states of a component under the most permissive semantics: the Boolean values
`zero` and `one`, and the dynamic states `up` (increasing, `↗`) and `down` (decreasing, `↘`),
each of which may be read as either Boolean value.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *The Most Permissive execution paradigm for
BNs*, second paragraph; Supplementary Note 2, Section A.1)][pauleve2020reconciling]. -/
inductive MPState where
  | zero
  | up
  | down
  | one
  deriving DecidableEq

variable {n m : ℕ}

/-- The admissible Boolean interpretations `γ(x)` of a most permissive configuration
`x : Fin n → MPState`: the Boolean vectors that agree with `x` at every component in a Boolean
state; components in a dynamic state are unconstrained.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks*
(Fig. 3; Supplementary Note 2, Eq. (2))][pauleve2020reconciling]. -/
def interpretations (x : Fin n → MPState) : Set (Fin n → Bool) :=
  {z | ∀ i, (x i = .zero → z i = false) ∧ (x i = .one → z i = true)}

/-- The most permissive transition relation of a Boolean network `f`: `y` is `x` with the state of
exactly one component `i` changed, either from `zero` or `down` to `up` when `f z i = true` for some
`z ∈ γ(x)`, or from `one` or `up` to `down` when `f z i = false` for some `z ∈ γ(x)`, or from `up`
to `one`, or from `down` to `zero`. Here `γ(x)` is `interpretations x`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks*
(Fig. 3; Supplementary Note 2, Definition 2.1)][pauleve2020reconciling]. -/
def MPStep (f : (Fin n → Bool) → Fin n → Bool) (x y : Fin n → MPState) : Prop :=
  ∃ i s, y = Function.update x i s ∧
    ((s = .up ∧ (x i = .zero ∨ x i = .down) ∧ ∃ z ∈ interpretations x, f z i = true) ∨
      (s = .down ∧ (x i = .one ∨ x i = .up) ∧ ∃ z ∈ interpretations x, f z i = false) ∨
      (s = .one ∧ x i = .up) ∨ (s = .zero ∧ x i = .down))

/-- The binarizations `β(y)` of a configuration `y : Fin n → Fin (m + 1)` of a multivalued network
with values `{0, …, m}`: the Boolean vectors that are `false` wherever `y` is `0` and `true`
wherever `y` is `m`; at the other components they are unconstrained. For `m = 0` and `n ≥ 1` the set
is empty.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
Eq. (5); Supplementary Note 2, Eq. (4))][pauleve2020reconciling]. -/
def binarizations (y : Fin n → Fin (m + 1)) : Set (Fin n → Bool) :=
  {z | ∀ i, (y i = 0 → z i = false) ∧ (y i = Fin.last m → z i = true)}

/-- The asynchronous transitions of a multivalued network `F : {0, …, m}ⁿ → {-1, 0, 1}ⁿ`, with
`{-1, 0, 1}` taken as `SignType`: `y` moves to a configuration `y' ≠ y` in which every component
that changes has changed by `F y i`. Values stay in `{0, …, m}` by the type of `y'`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Incompleteness of (a)synchronous BNs*, Eq. (4)
and the sentence after it; Supplementary Note 2, Definitions 2.4 and 2.5)][pauleve2020reconciling].
-/
def AsyncStep (F : (Fin n → Fin (m + 1)) → Fin n → SignType) (y y' : Fin n → Fin (m + 1)) :
    Prop :=
  y ≠ y' ∧ ∀ i, y' i ≠ y i → ((y' i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) + ((F y i : SignType) : ℤ)

/-- A multivalued network `F` with values `{0, …, m}` refines a Boolean network `f` when, at every
configuration `y` and component `i`, `F y i = 1` only if `f z i = true` for some binarization
`z ∈ β(y)`, and `F y i = -1` only if `f z i = false` for some `z ∈ β(y)`. Here `β(y)` is
`binarizations y`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
paragraph after Eq. (5); Supplementary Note 2, Definition 2.6)][pauleve2020reconciling]. -/
def Refines (F : (Fin n → Fin (m + 1)) → Fin n → SignType) (f : (Fin n → Bool) → Fin n → Bool) :
    Prop :=
  ∀ y i, (F y i = 1 → ∃ z ∈ binarizations y, f z i = true) ∧
    (F y i = -1 → ∃ z ∈ binarizations y, f z i = false)

/-- A most permissive configuration `x` is compatible with a configuration `y` of a multivalued
network with values `{0, …, m}` when `x i = zero` exactly where `y i = 0` and `x i = one` exactly
where `y i = m`; at the other components `x i` is `up` or `down`. For `m = 0` and `n ≥ 1` no
configuration is compatible.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
sixth paragraph; Supplementary Note 2, Eq. (6))][pauleve2020reconciling]. -/
def IsCompatible (y : Fin n → Fin (m + 1)) (x : Fin n → MPState) : Prop :=
  ∀ i, (y i = 0 ↔ x i = .zero) ∧ (y i = Fin.last m ↔ x i = .one)

-- Unfolds `interpretations`.
theorem mem_interpretations_iff {x : Fin n → MPState} {z : Fin n → Bool} :
    z ∈ interpretations x ↔ ∀ i, (x i = .zero → z i = false) ∧ (x i = .one → z i = true) :=
  Iff.rfl

-- Unfolds `MPStep`.
theorem mpStep_iff {f : (Fin n → Bool) → Fin n → Bool} {x y : Fin n → MPState} :
    MPStep f x y ↔ ∃ i s, y = Function.update x i s ∧
      ((s = .up ∧ (x i = .zero ∨ x i = .down) ∧ ∃ z ∈ interpretations x, f z i = true) ∨
        (s = .down ∧ (x i = .one ∨ x i = .up) ∧ ∃ z ∈ interpretations x, f z i = false) ∨
        (s = .one ∧ x i = .up) ∨ (s = .zero ∧ x i = .down)) :=
  Iff.rfl

-- Unfolds `binarizations`.
theorem mem_binarizations_iff {y : Fin n → Fin (m + 1)} {z : Fin n → Bool} :
    z ∈ binarizations y ↔ ∀ i, (y i = 0 → z i = false) ∧ (y i = Fin.last m → z i = true) :=
  Iff.rfl

-- Unfolds `AsyncStep`.
theorem asyncStep_iff {F : (Fin n → Fin (m + 1)) → Fin n → SignType}
    {y y' : Fin n → Fin (m + 1)} :
    AsyncStep F y y' ↔ y ≠ y' ∧
      ∀ i, y' i ≠ y i → ((y' i : ℕ) : ℤ) = ((y i : ℕ) : ℤ) + ((F y i : SignType) : ℤ) :=
  Iff.rfl

-- Unfolds `Refines`.
theorem refines_iff {F : (Fin n → Fin (m + 1)) → Fin n → SignType}
    {f : (Fin n → Bool) → Fin n → Bool} :
    Refines F f ↔ ∀ y i, (F y i = 1 → ∃ z ∈ binarizations y, f z i = true) ∧
      (F y i = -1 → ∃ z ∈ binarizations y, f z i = false) :=
  Iff.rfl

-- Unfolds `IsCompatible`.
theorem isCompatible_iff {y : Fin n → Fin (m + 1)} {x : Fin n → MPState} :
    IsCompatible y x ↔ ∀ i, (y i = 0 ↔ x i = .zero) ∧ (y i = Fin.last m ↔ x i = .one) :=
  Iff.rfl

/-! ### Moves of the most permissive semantics -/

section Moves

variable {f : (Fin n → Bool) → Fin n → Bool}

-- Turning components into dynamic states only enlarges the set of interpretations.
private theorem interpretations_subset {x x' : Fin n → MPState}
    (h : ∀ i, x' i = x i ∨ x' i = .up ∨ x' i = .down) :
    interpretations x ⊆ interpretations x' := by
  intro z hz i
  rcases h i with h | h | h
  · rw [h]
    exact hz i
  · rw [h]
    exact ⟨nofun, nofun⟩
  · rw [h]
    exact ⟨nofun, nofun⟩

-- Components of a finite set can be moved, one at a time, into the dynamic states their witnesses
-- in `γ(x)` allow.
private theorem reflTransGen_switch {x : Fin n → MPState} :
    ∀ (S : Finset (Fin n)) (t : Fin n → MPState), (∀ i ∉ S, t i = x i) →
      (∀ i ∈ S, (t i = .up ∧ (x i = .zero ∨ x i = .down) ∧
          ∃ z ∈ interpretations x, f z i = true) ∨
        (t i = .down ∧ (x i = .one ∨ x i = .up) ∧ ∃ z ∈ interpretations x, f z i = false)) →
      ReflTransGen (MPStep f) x t := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro t hout _
    have ht : t = x := funext fun i => hout i (Finset.notMem_empty i)
    rw [ht]
  | @insert a S ha ih =>
    intro t hout hin
    set t' := Function.update t a (x a) with ht'
    have hout' : ∀ i ∉ S, t' i = x i := by
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp [ht']
      · rw [ht', Function.update_of_ne hia]
        exact hout i (by simp [hia, hi])
    have hin' : ∀ i ∈ S, (t' i = .up ∧ (x i = .zero ∨ x i = .down) ∧
          ∃ z ∈ interpretations x, f z i = true) ∨
        (t' i = .down ∧ (x i = .one ∨ x i = .up) ∧ ∃ z ∈ interpretations x, f z i = false) := by
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [ht', Function.update_of_ne hia]
      exact hin i (Finset.mem_insert_of_mem hi)
    have hsub : interpretations x ⊆ interpretations t' := by
      refine interpretations_subset fun i => ?_
      by_cases hi : i ∈ S
      · rcases hin' i hi with h | h
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inr h.1)
      · exact Or.inl (hout' i hi)
    have hta : t' a = x a := by simp [ht']
    refine (ih t' hout' hin').tail ⟨a, t a, ?_, ?_⟩
    · rw [ht', Function.update_idem, Function.update_eq_self]
    · rcases hin a (Finset.mem_insert_self a S) with ⟨h1, h2, z, hz, hfz⟩ | ⟨h1, h2, z, hz, hfz⟩
      · exact Or.inl ⟨h1, hta ▸ h2, z, hsub hz, hfz⟩
      · exact Or.inr (Or.inl ⟨h1, hta ▸ h2, z, hsub hz, hfz⟩)

-- Components of a finite set in dynamic states can be settled, one at a time, to the Boolean value
-- of their direction.
private theorem reflTransGen_settle {x : Fin n → MPState} :
    ∀ (S : Finset (Fin n)) (t : Fin n → MPState), (∀ i ∉ S, t i = x i) →
      (∀ i ∈ S, (x i = .up ∧ t i = .one) ∨ (x i = .down ∧ t i = .zero)) →
      ReflTransGen (MPStep f) x t := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro t hout _
    have ht : t = x := funext fun i => hout i (Finset.notMem_empty i)
    rw [ht]
  | @insert a S ha ih =>
    intro t hout hin
    set t' := Function.update t a (x a) with ht'
    have hout' : ∀ i ∉ S, t' i = x i := by
      intro i hi
      by_cases hia : i = a
      · subst hia
        simp [ht']
      · rw [ht', Function.update_of_ne hia]
        exact hout i (by simp [hia, hi])
    have hin' : ∀ i ∈ S, (x i = .up ∧ t' i = .one) ∨ (x i = .down ∧ t' i = .zero) := by
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [ht', Function.update_of_ne hia]
      exact hin i (Finset.mem_insert_of_mem hi)
    have hta : t' a = x a := by simp [ht']
    refine (ih t' hout' hin').tail ⟨a, t a, ?_, ?_⟩
    · rw [ht', Function.update_idem, Function.update_eq_self]
    · rcases hin a (Finset.mem_insert_self a S) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hta ▸ h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h2, hta ▸ h1⟩))

end Moves

/-! ### Completeness for multivalued refinements -/

section Completeness

variable {F : (Fin n → Fin (m + 1)) → Fin n → SignType} {f : (Fin n → Bool) → Fin n → Bool}

-- An asynchronous step that moves a component up (down) gives a binarization of its source at which
-- the local function is true (false).
private theorem witness_of_asyncStep (hF : Refines F f) {a b : Fin n → Fin (m + 1)}
    (h : AsyncStep F a b) (i : Fin n) :
    (a i < b i → ∃ z ∈ binarizations a, f z i = true) ∧
      (b i < a i → ∃ z ∈ binarizations a, f z i = false) := by
  have key := h.2 i
  constructor
  · intro hlt
    have hv := key (ne_of_gt hlt)
    have hlt' : (a i : ℕ) < (b i : ℕ) := hlt
    refine (hF a i).1 ?_
    rcases hs : F a i with _ | _ | _
    · rw [hs] at hv
      simp only [SignType.zero_eq_zero, SignType.coe_zero, add_zero] at hv
      omega
    · rw [hs] at hv
      simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one] at hv
      omega
    · rfl
  · intro hlt
    have hv := key (ne_of_lt hlt)
    have hlt' : (b i : ℕ) < (a i : ℕ) := hlt
    refine (hF a i).2 ?_
    rcases hs : F a i with _ | _ | _
    · rw [hs] at hv
      simp only [SignType.zero_eq_zero, SignType.coe_zero, add_zero] at hv
      omega
    · rfl
    · rw [hs] at hv
      simp only [SignType.pos_eq_one, SignType.coe_one] at hv
      omega

-- Binarizations of a multivalued configuration are interpretations of every most permissive
-- configuration that is Boolean only where the multivalued one is extreme.
private theorem binarizations_subset_interpretations {y : Fin n → Fin (m + 1)}
    {x : Fin n → MPState}
    (h : ∀ i, (x i = .zero → y i = 0) ∧ (x i = .one → y i = Fin.last m)) :
    binarizations y ⊆ interpretations x := fun _ hz i =>
  ⟨fun hx => (hz i).1 ((h i).1 hx), fun hx => (hz i).2 ((h i).2 hx)⟩

-- First phase of the completeness proof: following the asynchronous trajectory, each component that
-- leaves a Boolean state is put in a dynamic state, and the witnesses for the later choice of
-- directions are recorded.
private theorem dynamic_phase (hF : Refines F f) {y : Fin n → Fin (m + 1)}
    {x : Fin n → MPState} (hx : IsCompatible y x) {w : Fin n → Fin (m + 1)}
    (hyw : ReflTransGen (AsyncStep F) y w) :
    ∃ X, ReflTransGen (MPStep f) x X ∧
      (∀ i, X i = x i ∨ ((x i = .zero ∨ x i = .one) ∧ (X i = .up ∨ X i = .down))) ∧
      (∀ i, (X i = .zero → w i = 0) ∧ (X i = .one → w i = Fin.last m)) ∧
      (∀ i, y i < w i → ∃ z ∈ interpretations X, f z i = true) ∧
      (∀ i, w i < y i → ∃ z ∈ interpretations X, f z i = false) ∧
      (∀ i, X i ≠ x i → w i = 0 → ∃ z ∈ interpretations X, f z i = false) ∧
      (∀ i, X i ≠ x i → w i = Fin.last m → ∃ z ∈ interpretations X, f z i = true) := by
  classical
  induction hyw with
  | refl =>
    exact ⟨x, ReflTransGen.refl, fun i => Or.inl rfl, fun i => ⟨(hx i).1.mpr, (hx i).2.mpr⟩,
      fun i h => absurd h (lt_irrefl _), fun i h => absurd h (lt_irrefl _),
      fun i h => absurd rfl h, fun i h => absurd rfl h⟩
  | @tail b c _ hbc ih =>
    obtain ⟨X, hX, h1, h2, h3, h4, h5, h6⟩ := ih
    set X' : Fin n → MPState := fun i =>
      if b i < c i ∧ X i = .zero then .up else if c i < b i ∧ X i = .one then .down else X i
      with hX'def
    have hW := witness_of_asyncStep hF hbc
    have hbX : binarizations b ⊆ interpretations X := binarizations_subset_interpretations h2
    have hX'X : ∀ i, X' i = X i ∨ X' i = .up ∨ X' i = .down := by
      intro i
      simp only [hX'def]
      split_ifs <;> simp
    have hsub : interpretations X ⊆ interpretations X' := interpretations_subset hX'X
    have hmove : ∀ i, c i ≠ b i → b i < c i ∨ c i < b i := fun i h => lt_or_gt_of_ne h.symm
    have hreach : ReflTransGen (MPStep f) X X' := by
      refine reflTransGen_switch (Finset.univ.filter fun i => X' i ≠ X i) X'
        (fun i hi => by simpa using hi) (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [hX'def] at hi ⊢
      split_ifs at hi ⊢ with hu hd
      · obtain ⟨z, hz, hfz⟩ := (hW i).1 hu.1
        exact Or.inl ⟨rfl, Or.inl hu.2, z, hbX hz, hfz⟩
      · obtain ⟨z, hz, hfz⟩ := (hW i).2 hd.1
        exact Or.inr ⟨rfl, Or.inl hd.2, z, hbX hz, hfz⟩
      · exact absurd rfl hi
    -- a component in a Boolean state of `X'` did not move in this step
    have hstay : ∀ i, (X' i = .zero ∨ X' i = .one) → c i = b i ∧ X' i = X i := by
      intro i hi
      by_contra hne
      have hcb : c i ≠ b i := by
        intro hcb
        apply hne
        refine ⟨hcb, ?_⟩
        simp only [hX'def, hcb, lt_irrefl, false_and, ite_false]
      rcases hmove i hcb with hlt | hlt
      · have hb : X i ≠ .one := fun h => by
          have := (h2 i).2 h
          have : (b i : ℕ) < (c i : ℕ) := hlt
          have hc := (c i).isLt
          rw [‹b i = Fin.last m›] at this
          simp at this
          omega
        rcases hi with hi | hi
        · simp only [hX'def] at hi
          split_ifs at hi with hu hd
          · exact absurd ⟨hlt, hi⟩ hu
        · simp only [hX'def] at hi
          split_ifs at hi with hu hd
          · exact hb hi
      · have hb : X i ≠ .zero := fun h => by
          have := (h2 i).1 h
          have : (c i : ℕ) < (b i : ℕ) := hlt
          rw [‹b i = 0›] at this
          simp at this
        rcases hi with hi | hi
        · simp only [hX'def] at hi
          split_ifs at hi with hu hd
          · exact hb hi
        · simp only [hX'def] at hi
          split_ifs at hi with hu hd
          · exact absurd ⟨hlt, hi⟩ hd
    refine ⟨X', hX.trans hreach, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rcases h1 i with h | ⟨hB, hD⟩
      · simp only [hX'def]
        split_ifs with hu hd
        · exact Or.inr ⟨Or.inl (h ▸ hu.2), Or.inl rfl⟩
        · exact Or.inr ⟨Or.inr (h ▸ hd.2), Or.inr rfl⟩
        · exact Or.inl h
      · simp only [hX'def]
        split_ifs with hu hd
        · rcases hD with hD | hD <;> rw [hD] at hu <;> cases hu.2
        · rcases hD with hD | hD <;> rw [hD] at hd <;> cases hd.2
        · exact Or.inr ⟨hB, hD⟩
    · intro i
      constructor
      · intro hz
        obtain ⟨hcb, hXX⟩ := hstay i (Or.inl hz)
        rw [hcb]
        exact (h2 i).1 (hXX ▸ hz)
      · intro ho
        obtain ⟨hcb, hXX⟩ := hstay i (Or.inr ho)
        rw [hcb]
        exact (h2 i).2 (hXX ▸ ho)
    · intro i hyc
      by_cases hyb : y i < b i
      · obtain ⟨z, hz, hfz⟩ := h3 i hyb
        exact ⟨z, hsub hz, hfz⟩
      · have hbc' : b i < c i := lt_of_le_of_lt (not_lt.mp hyb) hyc
        obtain ⟨z, hz, hfz⟩ := (hW i).1 hbc'
        exact ⟨z, hsub (hbX hz), hfz⟩
    · intro i hcy
      by_cases hby : b i < y i
      · obtain ⟨z, hz, hfz⟩ := h4 i hby
        exact ⟨z, hsub hz, hfz⟩
      · have hcb' : c i < b i := lt_of_lt_of_le hcy (not_lt.mp hby)
        obtain ⟨z, hz, hfz⟩ := (hW i).2 hcb'
        exact ⟨z, hsub (hbX hz), hfz⟩
    · intro i hne hc0
      by_cases hcb : c i < b i
      · obtain ⟨z, hz, hfz⟩ := (hW i).2 hcb
        exact ⟨z, hsub (hbX hz), hfz⟩
      · have hbc0 : b i = 0 := by
          have : (b i : ℕ) ≤ (c i : ℕ) := not_lt.mp hcb
          rw [hc0] at this
          exact Fin.ext (by simpa using this)
        have hcbe : c i = b i := by rw [hc0, hbc0]
        have hXX : X' i = X i := by
          simp only [hX'def, hcbe, lt_irrefl, false_and, ite_false]
        obtain ⟨z, hz, hfz⟩ := h5 i (hXX ▸ hne) hbc0
        exact ⟨z, hsub hz, hfz⟩
    · intro i hne hcm
      by_cases hbc : b i < c i
      · obtain ⟨z, hz, hfz⟩ := (hW i).1 hbc
        exact ⟨z, hsub (hbX hz), hfz⟩
      · have hbcm : b i = Fin.last m := by
          have h' : (c i : ℕ) ≤ (b i : ℕ) := not_lt.mp hbc
          have hb := (b i).isLt
          rw [hcm] at h'
          exact Fin.ext (by simp at h' ⊢; omega)
        have hcbe : c i = b i := by rw [hcm, hbcm]
        have hXX : X' i = X i := by
          simp only [hX'def, hcbe, lt_irrefl, false_and, ite_false]
        obtain ⟨z, hz, hfz⟩ := h6 i (hXX ▸ hne) hbcm
        exact ⟨z, hsub hz, hfz⟩

/-- **Completeness of the most permissive semantics for multivalued refinements.** Let the
multivalued network `F` with values `{0, …, m}` refine the Boolean network `f`, and let `F` have an
asynchronous trajectory from `y` to `y''` (zero or more steps). Then for every most permissive
configuration `x` compatible with `y`, `f` has a most permissive trajectory from `x` to some
configuration `x''` compatible with `y''` such that, for every component `i`, `x'' i = up` if
`y i < y'' i < m`, `x'' i = down` if `0 < y'' i < y i`, and `x'' i = x i` if `y'' i = y i`.
Here a most permissive configuration is compatible with a multivalued one when it is `zero` exactly
where the latter is `0`, `one` exactly where it is `m`, and `up` or `down` at the other components.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
sixth paragraph, which states it for trajectories; Supplementary Note 2, Theorem 1, which proves
it for one asynchronous transition)][pauleve2020reconciling]; the trajectory form is derived
here. -/
theorem exists_reflTransGen_mpStep_of_refines (hF : Refines F f) {y y'' : Fin n → Fin (m + 1)}
    (hyy : ReflTransGen (AsyncStep F) y y'') {x : Fin n → MPState} (hx : IsCompatible y x) :
    ∃ x'', ReflTransGen (MPStep f) x x'' ∧ IsCompatible y'' x'' ∧
      ∀ i, (y i < y'' i → y'' i < Fin.last m → x'' i = .up) ∧
        (y'' i < y i → 0 < y'' i → x'' i = .down) ∧ (y'' i = y i → x'' i = x i) := by
  classical
  obtain ⟨X, hX, h1, h2, h3, h4, h5, h6⟩ := dynamic_phase hF hx hyy
  have h0m : ∀ i : Fin n, (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro i h
    have hm : m = 0 := by simpa [Fin.ext_iff] using h.symm
    have hy : y i = 0 := Fin.ext (by have := (y i).isLt; simp; omega)
    have hz := (hx i).1.mp hy
    have ho := (hx i).2.mp (h ▸ hy)
    rw [hz] at ho
    cases ho
  have hm0 : ∀ i : Fin n, m ≠ 0 := fun i h => h0m i (by subst h; rfl)
  have hxdyn : ∀ i, y i ≠ 0 → y i ≠ Fin.last m → x i = .up ∨ x i = .down := by
    intro i h0 hm
    cases hxi : x i
    · exact absurd ((hx i).1.mpr hxi) h0
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ((hx i).2.mpr hxi) hm
  have hpos : ∀ a : Fin (m + 1), a ≠ 0 → 0 < a := fun a ha =>
    Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h => ha (Fin.ext h))
  have hltm : ∀ a : Fin (m + 1), a ≠ Fin.last m → a < Fin.last m := fun a ha =>
    lt_of_le_of_ne (Fin.le_last a) ha
  set T : Fin n → MPState := fun i =>
    if y'' i = 0 then .zero else if y'' i = Fin.last m then .one
    else if y i < y'' i then .up else if y'' i < y i then .down else x i with hT
  set X2 : Fin n → MPState := fun i =>
    if y'' i = 0 then (if X i = .zero then .zero else .down)
    else if y'' i = Fin.last m then (if X i = .one then .one else .up) else T i with hX2
  -- the dynamic-to-dynamic switches
  have hkey : ∀ i, X2 i ≠ X i →
      (X2 i = .up ∧ (X i = .zero ∨ X i = .down) ∧ ∃ z ∈ interpretations X, f z i = true) ∨
      (X2 i = .down ∧ (X i = .one ∨ X i = .up) ∧ ∃ z ∈ interpretations X, f z i = false) := by
    intro i hne
    by_cases hy0 : y'' i = 0
    · have hX2i : X2 i = if X i = .zero then .zero else .down := by simp [hX2, hy0]
      by_cases hXz : X i = .zero
      · rw [hX2i, ite_eq_left hXz] at hne
        exact absurd hXz.symm hne
      · rw [hX2i, ite_eq_right hXz] at hne ⊢
        refine Or.inr ⟨rfl, ?_, ?_⟩
        · cases hXi : X i
          · exact absurd hXi hXz
          · exact Or.inr rfl
          · exact absurd hXi.symm hne
          · exact Or.inl rfl
        · cases hXi : X i
          · exact absurd hXi hXz
          · by_cases hXx : X i = x i
            · have hxu : x i = .up := hXx ▸ hXi
              have hy0' : y i ≠ 0 := fun h => by
                have := (hx i).1.mp h
                rw [hxu] at this
                cases this
              exact h4 i (hy0 ▸ hpos _ hy0')
            · exact h5 i hXx hy0
          · exact absurd hXi.symm hne
          · exact absurd (hy0.symm.trans ((h2 i).2 hXi)) (h0m i)
    · by_cases hym : y'' i = Fin.last m
      · have hX2i : X2 i = if X i = .one then .one else .up := by simp [hX2, hym, hm0 i]
        by_cases hXo : X i = .one
        · rw [hX2i, ite_eq_left hXo] at hne
          exact absurd hXo.symm hne
        · rw [hX2i, ite_eq_right hXo] at hne ⊢
          refine Or.inl ⟨rfl, ?_, ?_⟩
          · cases hXi : X i
            · exact Or.inl rfl
            · exact absurd hXi.symm hne
            · exact Or.inr rfl
            · exact absurd hXi hXo
          · cases hXi : X i
            · exact absurd (hym.symm.trans ((h2 i).1 hXi)) (h0m i).symm
            · exact absurd hXi.symm hne
            · by_cases hXx : X i = x i
              · have hxd : x i = .down := hXx ▸ hXi
                have hym' : y i ≠ Fin.last m := fun h => by
                  have := (hx i).2.mp h
                  rw [hxd] at this
                  cases this
                exact h3 i (hym ▸ hltm _ hym')
              · exact h6 i hXx hym
            · exact absurd hXi hXo
      · have hX2i : X2 i = T i := by simp [hX2, hy0, hym]
        by_cases hlt : y i < y'' i
        · have hTi : T i = .up := by simp [hT, hy0, hym, hlt]
          rw [hX2i, hTi] at hne ⊢
          refine Or.inl ⟨rfl, ?_, h3 i hlt⟩
          cases hXi : X i
          · exact Or.inl rfl
          · exact absurd hXi.symm hne
          · exact Or.inr rfl
          · exact absurd ((h2 i).2 hXi) hym
        · by_cases hgt : y'' i < y i
          · have hTi : T i = .down := by simp [hT, hy0, hym, hlt, hgt]
            rw [hX2i, hTi] at hne ⊢
            refine Or.inr ⟨rfl, ?_, h4 i hgt⟩
            cases hXi : X i
            · exact absurd ((h2 i).1 hXi) hy0
            · exact Or.inr rfl
            · exact absurd hXi.symm hne
            · exact Or.inl rfl
          · have heq : y'' i = y i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
            have hTi : T i = x i := by simp [hT, hy0, hym, hlt, hgt]
            rw [hX2i, hTi] at hne
            rcases h1 i with h | ⟨hB, _⟩
            · exact absurd h.symm hne
            · rcases hB with hB | hB
              · exact absurd (heq.trans ((hx i).1.mpr hB)) hy0
              · exact absurd (heq.trans ((hx i).2.mpr hB)) hym
  have step1 : ReflTransGen (MPStep f) X X2 :=
    reflTransGen_switch (Finset.univ.filter fun i => X2 i ≠ X i) X2
      (fun i hi => by simpa using hi)
      (fun i hi => hkey i (by simpa using hi))
  have step2 : ReflTransGen (MPStep f) X2 T := by
    refine reflTransGen_settle (Finset.univ.filter fun i => T i ≠ X2 i) T
      (fun i hi => by simpa using hi) (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hy0 : y'' i = 0
    · have hTi : T i = .zero := by simp [hT, hy0]
      have hX2i : X2 i = if X i = .zero then .zero else .down := by simp [hX2, hy0]
      by_cases hXz : X i = .zero
      · rw [hTi, hX2i, ite_eq_left hXz] at hi
        exact absurd rfl hi
      · rw [hX2i, ite_eq_right hXz]
        exact Or.inr ⟨rfl, hTi⟩
    · by_cases hym : y'' i = Fin.last m
      · have hTi : T i = .one := by simp [hT, hym, hm0 i]
        have hX2i : X2 i = if X i = .one then .one else .up := by simp [hX2, hym, hm0 i]
        by_cases hXo : X i = .one
        · rw [hTi, hX2i, ite_eq_left hXo] at hi
          exact absurd rfl hi
        · rw [hX2i, ite_eq_right hXo]
          exact Or.inl ⟨rfl, hTi⟩
      · have hX2i : X2 i = T i := by simp [hX2, hy0, hym]
        exact absurd hX2i.symm hi
  refine ⟨T, hX.trans (step1.trans step2), fun i => ⟨⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩, fun i => ⟨fun hlt hm => ?_, fun hgt hp => ?_, fun heq => ?_⟩⟩
  · simp [hT, h]
  · by_contra hy0
    simp only [hT, hy0, ite_false] at h
    split_ifs at h with hym hlt hgt
    · have heq : y'' i = y i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
      exact hy0 (heq.trans ((hx i).1.mpr h))
  · simp [hT, h, hm0 i]
  · by_contra hym
    by_cases hy0 : y'' i = 0
    · simp [hT, hy0] at h
    · simp only [hT, hy0, hym, ite_false] at h
      split_ifs at h with hlt hgt
      · have heq : y'' i = y i := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
        exact hym (heq.trans ((hx i).2.mpr h))
  · have hy0 : y'' i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt)
    simp [hT, hy0, ne_of_lt hm, hlt]
  · have hy0 : y'' i ≠ 0 := ne_of_gt hp
    have hym : y'' i ≠ Fin.last m := ne_of_lt (lt_of_lt_of_le hgt (Fin.le_last _))
    simp [hT, hy0, hym, not_lt.mpr hgt.le, hgt]
  · by_cases hy0 : y'' i = 0
    · have : x i = .zero := (hx i).1.mp (heq ▸ hy0)
      simp [hT, hy0, this]
    · by_cases hym : y'' i = Fin.last m
      · have : x i = .one := (hx i).2.mp (heq ▸ hym)
        simp [hT, hym, this, hm0 i]
      · have hy0' : y i ≠ 0 := heq ▸ hy0
        have hym' : y i ≠ Fin.last m := heq ▸ hym
        simp [hT, heq, hy0', hym']

end Completeness

/-! ### Boolean endpoints and tightness -/

section Tightness

variable {f : (Fin n → Bool) → Fin n → Bool}

/-- **Reachability in a refinement implies most permissive reachability (Boolean endpoints).** Let
the multivalued network `F` with values `{0, …, m}`, `m ≥ 1`, refine the Boolean network `f`, and
read a Boolean vector `x` as the configuration with value `m` where `x` is `true` and `0` where it
is `false` (for `m = 0` all Boolean vectors would have the same reading, hence `m ≥ 1`). If `F` has
an asynchronous trajectory from the reading of `x` to the reading of `y`, then `f` has a most
permissive trajectory from `x` to `y`, read with the states `one` and `zero`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
second paragraph; Supplementary Note 2, Theorem 1)][pauleve2020reconciling]; derived here. -/
theorem reflTransGen_mpStep_of_refines_boolean {F : (Fin n → Fin (m + 1)) → Fin n → SignType}
    (hm : 0 < m) (hF : Refines F f) {x y : Fin n → Bool}
    (h : ReflTransGen (AsyncStep F) (fun i => if x i then Fin.last m else 0)
      (fun i => if y i then Fin.last m else 0)) :
    ReflTransGen (MPStep f) (fun i => if x i then .one else .zero)
      (fun i => if y i then .one else .zero) := by
  have h0m : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h0
    have := congrArg Fin.val h0
    simp at this
    omega
  have hcompat : ∀ b : Fin n → Bool, IsCompatible (fun i => if b i then Fin.last m else 0)
      (fun i => if b i then MPState.one else .zero) := by
    intro b i
    cases hb : b i <;> simp [h0m, h0m.symm]
  obtain ⟨x'', hx'', hc, -⟩ := exists_reflTransGen_mpStep_of_refines hF h (hcompat x)
  have hx''y : x'' = fun i => if y i then MPState.one else .zero := by
    funext i
    have hci := hc i
    cases hy : y i
    · simp only [hy] at hci
      simpa using hci.1.mp rfl
    · simp only [hy] at hci
      simpa using hci.2.mp rfl
  rw [← hx''y]
  exact hx''

-- The configuration with values `{0, 1, 2}` that is `1` on `K` and reads `x` as `2` (`true`) or `0`
-- (`false`) elsewhere.
private def levels (x : Fin n → Bool) (K : Finset (Fin n)) : Fin n → Fin 3 :=
  fun i => if i ∈ K then 1 else if x i then 2 else 0

private theorem levels_eq_one_iff {x : Fin n → Bool} {K : Finset (Fin n)} {i : Fin n} :
    levels x K i = 1 ↔ i ∈ K := by
  unfold levels
  by_cases hi : i ∈ K
  · simp [hi]
  · cases x i <;> simp [hi]

private theorem card_levels_eq_one (x : Fin n → Bool) (K : Finset (Fin n)) :
    (Finset.univ.filter fun i => levels x K i = 1).card = K.card := by
  congr 1
  ext i
  simp [levels_eq_one_iff]

private theorem levels_of_notMem {x : Fin n → Bool} {K : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ K) : levels x K i = if x i then 2 else 0 := by
  simp [levels, hi]

-- Interpretations of a most permissive configuration that is still at `x` off `K` are binarizations
-- of `levels x K`.
private theorem interpretations_subset_binarizations {x : Fin n → Bool} {K : Finset (Fin n)}
    {X : Fin n → MPState} (hX : ∀ i ∉ K, X i = if x i then .one else .zero) :
    interpretations X ⊆ binarizations (levels x K) := by
  intro z hz i
  by_cases hi : i ∈ K
  · simp only [levels, hi, ite_true]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [levels_of_notMem hi]
    have hXi := hX i hi
    cases hxi : x i
    · simp only [hxi] at hXi ⊢
      exact ⟨fun _ => (hz i).1 (by simp [hXi]), fun h => absurd h (by decide)⟩
    · simp only [hxi] at hXi ⊢
      exact ⟨fun h => absurd h (by decide), fun _ => (hz i).2 (by simp [hXi])⟩

private theorem binarizations_levels_mono {x : Fin n → Bool} {K K' : Finset (Fin n)}
    (hKK : K ⊆ K') : binarizations (levels x K) ⊆ binarizations (levels x K') := by
  intro z hz i
  by_cases hi : i ∈ K'
  · simp only [levels, hi, ite_true]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · have hiK : i ∉ K := fun h => hi (hKK h)
    have : levels x K' i = levels x K i := by rw [levels_of_notMem hi, levels_of_notMem hiK]
    rw [this]
    exact hz i

-- No asynchronous step leaves a configuration where `F` vanishes.
private theorem ne_of_asyncStep {F : (Fin n → Fin 3) → Fin n → SignType}
    {w u v : Fin n → Fin 3} (hw : F w = 0) (h : AsyncStep F u v) : u ≠ w := by
  rintro rfl
  obtain ⟨hne, hstep⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have := hstep i (Ne.symm hi)
  rw [hw] at this
  simp only [Pi.zero_apply, SignType.coe_zero, add_zero, Nat.cast_inj] at this
  exact hi (Fin.ext this).symm

-- Changing `F` at one configuration where it vanishes keeps every asynchronous trajectory.
private theorem reflTransGen_asyncStep_update {F : (Fin n → Fin 3) → Fin n → SignType}
    {w : Fin n → Fin 3} (hw : F w = 0) (v : Fin n → SignType) {a b : Fin n → Fin 3}
    (h : ReflTransGen (AsyncStep F) a b) :
    ReflTransGen (AsyncStep (Function.update F w v)) a b := by
  refine ReflTransGen.mono (fun u u' hu => ?_) _ _ h
  have huw := ne_of_asyncStep hw hu
  refine ⟨hu.1, fun i hi => ?_⟩
  rw [Function.update_of_ne huw]
  exact hu.2 i hi

-- The invariant of the tightness construction along a most permissive trajectory from a Boolean
-- configuration.
private theorem tightness_aux {x : Fin n → Bool} {X : Fin n → MPState}
    (h : ReflTransGen (MPStep f) (fun i => if x i then .one else .zero) X) :
    ∃ (K : Finset (Fin n)) (F : (Fin n → Fin 3) → Fin n → SignType),
      Refines F f ∧ ReflTransGen (AsyncStep F) (levels x ∅) (levels x K) ∧
      (∀ w : Fin n → Fin 3, K.card ≤ (Finset.univ.filter fun i => w i = 1).card → F w = 0) ∧
      (∀ i ∉ K, X i = if x i then .one else .zero) ∧
      (∀ i ∈ K, ((X i = .up ∨ X i = .one) → ∃ z ∈ binarizations (levels x K), f z i = true) ∧
        ((X i = .down ∨ X i = .zero) → ∃ z ∈ binarizations (levels x K), f z i = false)) := by
  classical
  induction h with
  | refl =>
    refine ⟨∅, 0, fun y i => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
      ReflTransGen.refl, fun w _ => rfl, fun i _ => rfl, fun i hi => absurd hi (by simp)⟩
  | @tail X X' _ hstep ih =>
    obtain ⟨K, F, hF, hpath, hsupp, hout, hwit⟩ := ih
    obtain ⟨a, s, rfl, hmove⟩ := hstep
    have hsub : interpretations X ⊆ binarizations (levels x K) :=
      interpretations_subset_binarizations hout
    have hFK : F (levels x K) = 0 := hsupp _ (card_levels_eq_one x K).ge
    by_cases ha : a ∈ K
    · -- a component already in `K` changes state
      refine ⟨K, F, hF, hpath, hsupp, fun i hi => ?_, fun i hi => ?_⟩
      · have hia : i ≠ a := fun h => hi (h ▸ ha)
        rw [Function.update_of_ne hia]
        exact hout i hi
      · by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
          rcases hmove with ⟨rfl, -, z, hz, hfz⟩ | ⟨rfl, -, z, hz, hfz⟩ | ⟨rfl, hup⟩ | ⟨rfl, hdown⟩
          · exact ⟨fun _ => ⟨z, hsub hz, hfz⟩, fun h => (by rcases h with h | h <;> cases h)⟩
          · exact ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => ⟨z, hsub hz, hfz⟩⟩
          · exact ⟨fun _ => (hwit i hi).1 (Or.inl hup),
              fun h => (by rcases h with h | h <;> cases h)⟩
          · exact ⟨fun h => (by rcases h with h | h <;> cases h),
              fun _ => (hwit i hi).2 (Or.inl hdown)⟩
        · rw [Function.update_of_ne hia]
          exact hwit i hi
    · -- the first move of component `a`
      have hXa := hout a ha
      have hw : (x a = false ∧ s = .up ∧ ∃ z ∈ interpretations X, f z a = true) ∨
          (x a = true ∧ s = .down ∧ ∃ z ∈ interpretations X, f z a = false) := by
        rcases hmove with ⟨hs, hXs, hw⟩ | ⟨hs, hXs, hw⟩ | ⟨-, hXs⟩ | ⟨-, hXs⟩
        · refine Or.inl ⟨?_, hs, hw⟩
          cases hx : x a
          · rfl
          · rw [hXa, hx] at hXs
            simp at hXs
        · refine Or.inr ⟨?_, hs, hw⟩
          cases hx : x a
          · rw [hXa, hx] at hXs
            simp at hXs
          · rfl
        · rw [hXa] at hXs
          cases hx : x a <;> simp [hx] at hXs
        · rw [hXa] at hXs
          cases hx : x a <;> simp [hx] at hXs
      set σ : SignType := if x a then -1 else 1 with hσ
      have hKK : K ⊆ insert a K := Finset.subset_insert a K
      have hcard : (insert a K).card = K.card + 1 := Finset.card_insert_of_notMem ha
      refine ⟨insert a K, Function.update F (levels x K) (Pi.single a σ), ?_, ?_, ?_, ?_, ?_⟩
      · intro w i
        by_cases hwK : w = levels x K
        · subst hwK
          rw [Function.update_self]
          by_cases hia : i = a
          · subst hia
            rw [Pi.single_eq_same]
            rcases hw with ⟨hx, -, z, hz, hfz⟩ | ⟨hx, -, z, hz, hfz⟩
            · rw [hσ, hx]
              exact ⟨fun _ => ⟨z, hsub hz, hfz⟩, fun h => absurd h (by decide)⟩
            · rw [hσ, hx]
              exact ⟨fun h => absurd h (by decide), fun _ => ⟨z, hsub hz, hfz⟩⟩
          · rw [Pi.single_eq_of_ne hia]
            exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · rw [Function.update_of_ne hwK]
          exact hF w i
      · refine (reflTransGen_asyncStep_update hFK _ hpath).tail ⟨fun heq => ?_, fun i hi => ?_⟩
        · have h1 : levels x K a = if x a then 2 else 0 := levels_of_notMem ha
          have h2 : levels x (insert a K) a = 1 :=
            levels_eq_one_iff.mpr (Finset.mem_insert_self a K)
          have := congrFun heq a
          rw [h1, h2] at this
          cases hx : x a <;> simp [hx] at this
        · by_cases hia : i = a
          · subst hia
            rw [Function.update_self, Pi.single_eq_same, hσ]
            simp only [levels, ha, Finset.mem_insert_self, ite_true, ite_false]
            cases x i <;> decide
          · exfalso
            apply hi
            simp [levels, hia]
      · intro w hw'
        by_cases hwK : w = levels x K
        · rw [hwK, card_levels_eq_one] at hw'
          omega
        · rw [Function.update_of_ne hwK]
          exact hsupp w (le_trans (by omega) hw')
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a K)
        have hiK : i ∉ K := fun h => hi (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hia]
        exact hout i hiK
      · intro i hi
        by_cases hia : i = a
        · subst hia
          rw [Function.update_self]
          rcases hw with ⟨-, rfl, z, hz, hfz⟩ | ⟨-, rfl, z, hz, hfz⟩
          · exact ⟨fun _ => ⟨z, binarizations_levels_mono hKK (hsub hz), hfz⟩,
              fun h => (by rcases h with h | h <;> cases h)⟩
          · exact ⟨fun h => (by rcases h with h | h <;> cases h),
              fun _ => ⟨z, binarizations_levels_mono hKK (hsub hz), hfz⟩⟩
        · have hiK : i ∈ K := (Finset.mem_insert.mp hi).resolve_left hia
          rw [Function.update_of_ne hia]
          obtain ⟨hu, hd⟩ := hwit i hiK
          exact ⟨fun h => (hu h).imp fun z hz => ⟨binarizations_levels_mono hKK hz.1, hz.2⟩,
            fun h => (hd h).imp fun z hz => ⟨binarizations_levels_mono hKK hz.1, hz.2⟩⟩

/-- **Tightness of the most permissive semantics.** If the Boolean network `f` has a most
permissive trajectory from the Boolean vector `x` to the Boolean vector `y` (read with the states
`one` and `zero`), then some multivalued network `F` with values `{0, 1, 2}` refines `f` and has an
asynchronous trajectory from the configuration that is `2` where `x` is `true` and `0` where it is
`false` to the corresponding configuration of `y`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
seventh paragraph; Supplementary Note 2, Proposition 7)][pauleve2020reconciling]. -/
theorem exists_refines_reflTransGen_of_mpStep {x y : Fin n → Bool}
    (h : ReflTransGen (MPStep f) (fun i => if x i then .one else .zero)
      (fun i => if y i then .one else .zero)) :
    ∃ F : (Fin n → Fin 3) → Fin n → SignType, Refines F f ∧
      ReflTransGen (AsyncStep F) (fun i => if x i then 2 else 0)
        (fun i => if y i then 2 else 0) := by
  classical
  obtain ⟨K, F, hF, hpath, hsupp, hout, hwit⟩ := tightness_aux h
  have hxy : ∀ i ∉ K, y i = x i := by
    intro i hi
    have := hout i hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hFK : F (levels x K) = 0 := hsupp _ (card_levels_eq_one x K).ge
  set v : Fin n → SignType := fun i => if i ∈ K then (if y i then 1 else -1) else 0 with hv
  refine ⟨Function.update F (levels x K) v, ?_, ?_⟩
  · intro w i
    by_cases hwK : w = levels x K
    · subst hwK
      rw [Function.update_self]
      by_cases hi : i ∈ K
      · obtain ⟨hu, hd⟩ := hwit i hi
        cases hy : y i
        · simp only [hv, hi, hy, ite_true]
          refine ⟨fun h => absurd h (by decide), fun _ => hd (Or.inr ?_)⟩
          simp [hy]
        · simp only [hv, hi, hy, ite_true]
          refine ⟨fun _ => hu (Or.inr ?_), fun h => absurd h (by decide)⟩
          simp [hy]
      · simp only [hv, hi, ite_false]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [Function.update_of_ne hwK]
      exact hF w i
  · have hstart : levels x ∅ = fun i => if x i then 2 else 0 := by
      funext i
      simp [levels]
    rw [← hstart]
    refine (reflTransGen_asyncStep_update hFK v hpath).trans ?_
    by_cases heq : levels x K = fun i => if y i then 2 else 0
    · rw [heq]
    · refine ReflTransGen.single ⟨heq, fun i hi => ?_⟩
      rw [Function.update_self]
      by_cases hiK : i ∈ K
      · simp only [hv, levels, hiK, ite_true]
        cases y i <;> decide
      · exfalso
        apply hi
        rw [levels_of_notMem hiK]
        simp only [hxy i hiK]

/-- **Most permissive reachability is the tightest Boolean over-approximation of the reachability
of refinements.** For Boolean vectors `x` and `y`, the Boolean network `f` has a most permissive
trajectory from `x` to `y` (read with the states `one` and `zero`) if and only if, for some
`m ≥ 1`, some multivalued network `F` with values `{0, …, m}` refines `f` and has an asynchronous
trajectory from the configuration that is `m` where `x` is `true` and `0` where it is `false` to
the corresponding configuration of `y`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
seventh paragraph; Supplementary Note 2, Theorem 1 and Proposition 7)][pauleve2020reconciling]. -/
theorem reflTransGen_mpStep_iff_exists_refines {x y : Fin n → Bool} :
    ReflTransGen (MPStep f) (fun i => if x i then .one else .zero)
        (fun i => if y i then .one else .zero) ↔
      ∃ (m : ℕ) (F : (Fin n → Fin (m + 1)) → Fin n → SignType), 0 < m ∧ Refines F f ∧
        ReflTransGen (AsyncStep F) (fun i => if x i then Fin.last m else 0)
          (fun i => if y i then Fin.last m else 0) := by
  constructor
  · intro h
    obtain ⟨F, hF, hpath⟩ := exists_refines_reflTransGen_of_mpStep h
    exact ⟨2, F, by norm_num, hF, hpath⟩
  · rintro ⟨m, F, hm, hF, hpath⟩
    exact reflTransGen_mpStep_of_refines_boolean hm hF hpath

end Tightness

/-! ### ODE refinements -/

section ODE

variable {f : (Fin n → Bool) → Fin n → Bool}

open scoped NNReal

/-- The binarizations of a state `x` of an ODE system on the nonnegative orthant: the Boolean
vectors that are `false` wherever `x` is `0`; at the other components they are unconstrained.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
sentence after Eq. (6); Supplementary Note 2, paragraph after Eq. (5))][pauleve2020reconciling]. -/
def odeBinarizations (x : Fin n → ℝ≥0) : Set (Fin n → Bool) :=
  {z | ∀ i, x i = 0 → z i = false}

/-- A vector field `F` on the nonnegative orthant (the right-hand side of an ODE system) refines the
Boolean network `f` when, at every state `x` and component `i`, `0 < F x i` only if `f z i = true`
for some `z ∈ odeBinarizations x`, and `F x i < 0` only if `f z i = false` for some such `z`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Formal guarantees for model refinements*,
Eq. (6) and the sentence after it; Supplementary Note 2, Eq. (5) and the paragraph after
it)][pauleve2020reconciling]. -/
def RefinesODE (F : (Fin n → ℝ≥0) → Fin n → ℝ) (f : (Fin n → Bool) → Fin n → Bool) : Prop :=
  ∀ x i, (0 < F x i → ∃ z ∈ odeBinarizations x, f z i = true) ∧
    (F x i < 0 → ∃ z ∈ odeBinarizations x, f z i = false)

/-- A most permissive configuration `c` is compatible with a state `x` of an ODE system on the
nonnegative orthant when, for every `i`, `c i = zero` if `x i = 0` and `c i` is `up` or `down` if
`0 < x i`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Supplementary Note 2, Eq. (7))][pauleve2020reconciling].
-/
def IsCompatibleODE (x : Fin n → ℝ≥0) (c : Fin n → MPState) : Prop :=
  ∀ i, (x i = 0 ↔ c i = .zero) ∧ c i ≠ .one

-- Unfolds `odeBinarizations`.
theorem mem_odeBinarizations_iff {x : Fin n → ℝ≥0} {z : Fin n → Bool} :
    z ∈ odeBinarizations x ↔ ∀ i, x i = 0 → z i = false :=
  Iff.rfl

-- Unfolds `RefinesODE`.
theorem refinesODE_iff {F : (Fin n → ℝ≥0) → Fin n → ℝ} :
    RefinesODE F f ↔ ∀ x i, (0 < F x i → ∃ z ∈ odeBinarizations x, f z i = true) ∧
      (F x i < 0 → ∃ z ∈ odeBinarizations x, f z i = false) :=
  Iff.rfl

-- Unfolds `IsCompatibleODE`.
theorem isCompatibleODE_iff {x : Fin n → ℝ≥0} {c : Fin n → MPState} :
    IsCompatibleODE x c ↔ ∀ i, (x i = 0 ↔ c i = .zero) ∧ c i ≠ .one :=
  Iff.rfl

/-- **Most permissive moves follow the signs of an ODE refinement.** Let the vector field `F` on the
nonnegative orthant refine the Boolean network `f`, and let the most permissive configuration `c`
be compatible with the state `x`. Then `f` has a most permissive trajectory from `c` to the
configuration that is `up` at every `i` with `0 < F x i`, `down` at every `i` with `F x i < 0` and
`0 < x i`, and `c i` at every other `i`. The statement concerns the single state `x`, not
solutions of the ODE system.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Supplementary Note 2, Corollary
1)][pauleve2020reconciling]. -/
theorem reflTransGen_mpStep_of_refinesODE {F : (Fin n → ℝ≥0) → Fin n → ℝ}
    (hF : RefinesODE F f) {x : Fin n → ℝ≥0} {c : Fin n → MPState} (hx : IsCompatibleODE x c) :
    ReflTransGen (MPStep f) c
      (fun i => if 0 < F x i then .up else if F x i < 0 ∧ 0 < x i then .down else c i) := by
  classical
  have hsub : odeBinarizations x ⊆ interpretations c := fun z hz i =>
    ⟨fun h => hz i ((hx i).1.mpr h), fun h => absurd h (hx i).2⟩
  refine reflTransGen_switch (Finset.univ.filter fun i =>
      (if 0 < F x i then MPState.up else if F x i < 0 ∧ 0 < x i then .down else c i) ≠ c i) _
    (fun i hi => by simpa using hi) (fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  split_ifs at hi ⊢ with hp hn
  · refine Or.inl ⟨rfl, ?_, ?_⟩
    · cases hxi : c i
      · exact Or.inl rfl
      · exact absurd hxi.symm hi
      · exact Or.inr rfl
      · exact absurd hxi (hx i).2
    · obtain ⟨z, hz, hfz⟩ := (hF x i).1 hp
      exact ⟨z, hsub hz, hfz⟩
  · refine Or.inr ⟨rfl, ?_, ?_⟩
    · cases hxi : c i
      · exact absurd ((hx i).1.mpr hxi) (ne_of_gt hn.2)
      · exact Or.inr rfl
      · exact absurd hxi.symm hi
      · exact absurd hxi (hx i).2
    · obtain ⟨z, hz, hfz⟩ := (hF x i).2 hn.1
      exact ⟨z, hsub hz, hfz⟩
  · exact absurd rfl hi

end ODE

/-! ### Incompleteness of the (a)synchronous semantics -/

/-- **The asynchronous and synchronous semantics miss a behaviour of a refinement.** Take the
Boolean network on three components (indexed `0, 1, 2`) with `f(z) = (¬z₁, ¬z₀, ¬z₀ ∧ z₁)` and the
multivalued network with values `{0, 1, 2}` with `F(y)₀ = 1` if `y₁ < 2` and `-1` otherwise,
`F(y)₁ = 1` if `y₀ < 2` and `-1` otherwise, `F(y)₂ = 1` if `y₀ < 2` and `1 ≤ y₁` and `-1` otherwise.
Then `F` refines `f`; `F` has an asynchronous trajectory from the all-`0` to the all-`2`
configuration; the most permissive semantics of `f` leads from the all-`zero` to the all-`one`
configuration; but no sequence of Boolean asynchronous steps, each setting the components of some
set (possibly all of them) to their values under `f`, leads from the all-`false` to the all-`true`
vector, and neither do the synchronous iterates of `f`.

Source: [L. Paulevé, J. Kolčák, T. Chatain, S. Haar, *Reconciling qualitative, abstract, and
scalable modeling of biological networks* (Results, *Preliminaries*, Fig. 2(b) and the asynchronous
reachable set from `000`; *Incompleteness of (a)synchronous BNs*, Fig. 2(d) and 2(e); *The Most
Permissive execution paradigm for BNs*, Fig. 4; Supplementary Note 2,
Example 2)][pauleve2020reconciling]. -/
theorem asynchronous_incomplete :
    Refines (m := 2) (fun y => ![if y 1 < 2 then 1 else -1, if y 0 < 2 then 1 else -1,
        if y 0 < 2 ∧ 1 ≤ y 1 then 1 else -1]) (fun z => ![!z 1, !z 0, !z 0 && z 1]) ∧
      ReflTransGen (AsyncStep (m := 2) fun y => ![if y 1 < 2 then 1 else -1,
        if y 0 < 2 then 1 else -1, if y 0 < 2 ∧ 1 ≤ y 1 then 1 else -1])
        (fun _ => 0) (fun _ => 2) ∧
      ReflTransGen (MPStep fun z => ![!z 1, !z 0, !z 0 && z 1]) (fun _ => .zero)
        (fun _ => .one) ∧
      ¬ ReflTransGen (fun a b : Fin 3 → Bool => ∀ i, b i ≠ a i → b i = ![!a 1, !a 0, !a 0 && a 1] i)
        (fun _ => false) (fun _ => true) ∧
      ∀ k, (fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])^[k] (fun _ => false) ≠
        fun _ => true := by
  -- the five Boolean vectors that the asynchronous updates reach from `000`
  have key : ∀ a b : Fin 3 → Bool,
      (a = ![false, false, false] ∨ a = ![true, false, false] ∨ a = ![false, true, false] ∨
        a = ![true, true, false] ∨ a = ![false, true, true]) →
      (∀ i, b i ≠ a i → b i = ![!a 1, !a 0, !a 0 && a 1] i) →
      (b = ![false, false, false] ∨ b = ![true, false, false] ∨ b = ![false, true, false] ∨
        b = ![true, true, false] ∨ b = ![false, true, true]) := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [refines_iff]
    simp only [mem_binarizations_iff]
    have hpos : ∀ (y : Fin 3 → Fin 3) (i : Fin 3),
        ![if y 1 < 2 then (1 : SignType) else -1, if y 0 < 2 then 1 else -1,
          if y 0 < 2 ∧ 1 ≤ y 1 then 1 else -1] i = 1 →
          ∃ z : Fin 3 → Bool, (∀ j, (y j = 0 → z j = false) ∧ (y j = Fin.last 2 → z j = true)) ∧
            ![!z 1, !z 0, !z 0 && z 1] i = true := by
      decide
    have hneg : ∀ (y : Fin 3 → Fin 3) (i : Fin 3),
        ![if y 1 < 2 then (1 : SignType) else -1, if y 0 < 2 then 1 else -1,
          if y 0 < 2 ∧ 1 ≤ y 1 then 1 else -1] i = -1 →
          ∃ z : Fin 3 → Bool, (∀ j, (y j = 0 → z j = false) ∧ (y j = Fin.last 2 → z j = true)) ∧
            ![!z 1, !z 0, !z 0 && z 1] i = false := by
      decide
    exact fun y i => ⟨hpos y i, hneg y i⟩
  · refine ReflTransGen.head (b := ![1, 1, 0]) ?_
      (ReflTransGen.head (b := ![1, 1, 1]) ?_ (ReflTransGen.single ?_))
    all_goals
      rw [asyncStep_iff]
      decide
  · have h1 : MPStep (fun z => ![!z 1, !z 0, !z 0 && z 1]) (fun _ => .zero)
        ![.up, .zero, .zero] :=
      ⟨0, .up, by decide, Or.inl ⟨rfl, Or.inl rfl, ![false, false, false],
        by rw [mem_interpretations_iff]; decide, rfl⟩⟩
    have h2 : MPStep (fun z => ![!z 1, !z 0, !z 0 && z 1]) ![.up, .zero, .zero]
        ![.up, .up, .zero] :=
      ⟨1, .up, by decide, Or.inl ⟨rfl, Or.inl rfl, ![false, false, false],
        by rw [mem_interpretations_iff]; decide, rfl⟩⟩
    have h3 : MPStep (fun z => ![!z 1, !z 0, !z 0 && z 1]) ![.up, .up, .zero]
        ![.up, .one, .zero] :=
      ⟨1, .one, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have h4 : MPStep (fun z => ![!z 1, !z 0, !z 0 && z 1]) ![.up, .one, .zero]
        ![.up, .one, .up] :=
      ⟨2, .up, by decide, Or.inl ⟨rfl, Or.inl rfl, ![false, true, false],
        by rw [mem_interpretations_iff]; decide, rfl⟩⟩
    have h5 : MPStep (fun z => ![!z 1, !z 0, !z 0 && z 1]) ![.up, .one, .up]
        ![.one, .one, .up] :=
      ⟨0, .one, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have h6 : MPStep (fun z => ![!z 1, !z 0, !z 0 && z 1]) ![.one, .one, .up]
        (fun _ => .one) :=
      ⟨2, .one, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    exact ReflTransGen.head h1 (ReflTransGen.head h2 (ReflTransGen.head h3
      (ReflTransGen.head h4 (ReflTransGen.head h5 (ReflTransGen.single h6)))))
  · intro h
    have hP : ∀ b, ReflTransGen (fun a b : Fin 3 → Bool =>
        ∀ i, b i ≠ a i → b i = ![!a 1, !a 0, !a 0 && a 1] i) (fun _ => false) b →
        (b = ![false, false, false] ∨ b = ![true, false, false] ∨ b = ![false, true, false] ∨
          b = ![true, true, false] ∨ b = ![false, true, true]) := by
      intro b hb
      induction hb with
      | refl => exact Or.inl (by decide)
      | tail _ hstep ih => exact key _ _ ih hstep
    have := hP _ h
    revert this
    decide
  · intro k hk
    have hP : ∀ k, ((fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])^[k] (fun _ => false) =
          ![false, false, false] ∨
        (fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])^[k] (fun _ => false) =
          ![true, false, false] ∨
        (fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])^[k] (fun _ => false) =
          ![false, true, false] ∨
        (fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])^[k] (fun _ => false) =
          ![true, true, false] ∨
        (fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])^[k] (fun _ => false) =
          ![false, true, true]) := by
      intro k
      induction k with
      | zero => exact Or.inl (by decide)
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact key _ _ ih fun i _ => rfl
    have := hP k
    rw [hk] at this
    revert this
    decide

end Domains.Biology.SystemsBiology.MostPermissiveBooleanNetworks
