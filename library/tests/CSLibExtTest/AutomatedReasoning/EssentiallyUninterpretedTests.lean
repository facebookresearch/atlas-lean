/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.EssentiallyUninterpreted

/-! Boundary cases for the occurrence, grounding and seeding conventions of Ge and de Moura. -/

open TypedFirstOrder Cslib.Logic.EssentiallyUninterpreted

namespace EssentiallyUninterpretedTests

private def sig : Signature Unit where
  Functions _ _ := Bool
  Relations _ := Unit

private abbrev Names (_ : Unit) := Bool
private abbrev Tm := Term sig Names [] ()

private def free : FreeSymbols sig where
  function f := f = true
  relation _ := True

private def predicate (x : Tm) : Atom sig Names :=
  .rel (d := [()]) () (fun _ => x)

private abbrev system : List (Clause sig Names) := [[(true, predicate (.free false))]]

private def pos : Position sig () := .rel (d := [()]) () 0

private theorem variableSite : ⟨(), some pos, .free false⟩ ∈ system[0].sites := by
  refine ⟨_, List.mem_cons_self, 0, Or.inl rfl⟩

-- P(x) witnesses the equality constraint and the initially empty least solution.
private theorem noApplications (k : Fin system.length) {s d} (p : Position sig s)
    (f : sig.Functions d s) (ts) :
    (⟨s, some p, .app f ts⟩ : Site sig Names) ∉ system[k].sites := by
  change Fin 1 at k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  rintro ⟨l, hl, hs⟩
  change l ∈ [(true, predicate (.free false))] at hl
  rw [List.mem_singleton] at hl
  subst l
  obtain ⟨i, hi⟩ := hs
  rcases hi with h | h
  · cases h
  · exact h

private theorem initiallyEmpty {s} (j : Slot system s) : initialDomains free j = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro g hg
  apply hg (fun _ => ∅)
  refine ⟨fun _ => Set.Subset.rfl, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro k s d p f ts _ hs
  exact (noApplications k p f ts hs).elim

private def seeds : Seeds system := fun _ => .original false

-- After augmentation the same constant is available to the clause variable and P's argument.
example : seedTerm (s := ()) (.original false) ∈ relevantDomains free seeds (.var 0 false) := by
  apply (leastDomains_solution free (addedSeeds free seeds)).seeded
  exact ⟨⟨some pos, variableSite⟩, by rw [initiallyEmpty]; exact Set.not_nonempty_empty, rfl⟩

example : relevantDomains free seeds (.var 0 false) = relevantDomains free seeds (.arg pos) :=
  (leastDomains_solution free (addedSeeds free seeds)).variable_eq 0 pos false trivial variableSite

-- A variable directly under interpreted equality is not essentially uninterpreted.
example : ¬ IsEssentiallyUninterpreted free
    [[(false, Atom.equal (L := sig) (.free (s := ()) false : Tm) (.free true))]] := by
  intro h
  have he := h _ List.mem_cons_self false none
    ⟨_, List.mem_cons_self, Or.inl (Or.inl rfl)⟩
  obtain ⟨_, hnone, _⟩ := he
  cases hnone

-- Any one substitution fixes a repeated variable's image, even across different literals.
example (ρ : Grounding sig Names) (x : Bool) (u v : Ground sig ())
    (hu : Grounds ρ (.free x) u) (hv : Grounds ρ (.free x) v) : u = v := by
  cases hu with | var hu =>
    cases hv with | var hv => exact Option.some.inj (hu.symm.trans hv)

-- The only input clause is empty: it survives as one ground instance, not as no instances.
example (a : Seeds ([[]] : List (Clause sig Names))) :
    [] ∈ groundInstances ([[]] : List (Clause sig Names)) free a := by
  refine ⟨0, fun _ _ => none, ?_, List.Forall₂.nil⟩
  intro _ _ _ h
  cases h

-- The constant seed actually produces P(a) as a positive ground instance.
example : [(true, Atom.rel (L := seededSignature sig) (d := [()]) ()
    (fun _ => seedTerm (s := ()) (.original false)))] ∈ groundInstances system free seeds := by
  let a : Ground sig () := seedTerm (.original false)
  let ρ : Grounding sig Names := fun _ x => if x = false then some a else none
  refine ⟨0, ρ, ?_, .cons ⟨rfl, GroundsAtom.rel (fun _ => Grounds.var rfl)⟩ .nil⟩
  intro s x g hx
  cases s
  cases x
  · have he : a = g := Option.some.inj hx
    subst g
    exact (leastDomains_solution free (addedSeeds free seeds)).seeded _
      ⟨⟨some pos, variableSite⟩, by rw [initiallyEmpty]; exact Set.not_nonempty_empty, rfl⟩
  · cases hx

-- P(x) belongs to FEU: its least seeded sets are bounded by the singleton solution.
example : IsFiniteEssentiallyUninterpreted system free seeds := by
  constructor
  · intro C hC s x p hx
    change C ∈ [[(true, predicate (.free false))]] at hC
    rw [List.mem_singleton] at hC
    subst C
    obtain ⟨l, hl, h⟩ := hx
    rw [List.mem_singleton] at hl
    subst l
    obtain ⟨i, hi⟩ := h
    rcases hi with h | h
    · cases h
      exact ⟨_, rfl, trivial⟩
    · exact h.elim
  · let D : Domains system := fun {s} _ => {seedTerm (s := s) (.original false)}
    have hs : Solution free (addedSeeds free seeds) D := by
      refine ⟨fun _ _ h => h.2.2, fun _ _ _ _ _ _ => rfl, ?_⟩
      intro k s d p f ts _ h
      exact (noApplications k p f ts h).elim
    intro k s x _
    exact (Set.finite_singleton _).subset (leastDomains_le hs (.var k x))

-- In P(x) ∨ P(f(x)), equality forces level(P,1) = level(x), while the composite
-- argument forces level(P,1) < level(x). Inclusion must not be treated as non-strict.
private abbrev cycle : List (Clause sig Names) :=
  [[(true, predicate (.free false)),
    (true, predicate (.app (dom := [()]) true (fun _ => .free false)))]]

example : ¬ IsStratified cycle free := by
  rintro ⟨level, h⟩
  obtain ⟨hv, ha⟩ := h 0 pos trivial
  have eq := hv false ⟨_, List.mem_cons_self, 0, Or.inl rfl⟩
  have lt := ha (d := [()]) true (fun _ => .free false)
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, 0, Or.inl rfl⟩
    (t := ()) false (some (.func (d := [()]) true 0)) (Or.inr ⟨0, Or.inl rfl⟩)
  exact (Nat.lt_irrefl _) (eq ▸ lt)

-- The constant in P(c) enters the initial solution even with an empty substitution.
-- In P(x) ∨ P(f(x)) ∨ P(c) it propagates through x to put f(c) in P's domain as well.
private abbrev originalConst : Tm := .app (dom := []) false (fun i => Fin.elim0 i)
private abbrev groundConst : Ground sig () := seedTerm (.original false)
private abbrev nested : List (Clause sig Names) :=
  [[(true, predicate (.free false)),
    (true, predicate (.app (dom := [()]) true (fun _ => .free false))),
    (true, predicate originalConst)]]

example : (Term.app (L := seededSignature sig) (dom := [()]) (s := ())
    (SeedFunction.original true) (fun _ => groundConst) : Ground sig ()) ∈
    initialDomains (F := nested) free (.arg pos) := by
  have h := leastDomains_solution (F := nested) free (fun _ => ∅)
  have hc : groundConst ∈ initialDomains (F := nested) free (.arg pos) :=
    h.application 0 pos (d := []) false (fun i => Fin.elim0 i) trivial
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), 0, Or.inl rfl⟩
      (fun _ _ => none) groundConst (fun _ _ _ he => by cases he)
      (.app (fun i => Fin.elim0 i))
  have eq := h.variable_eq 0 pos false trivial ⟨_, List.mem_cons_self, 0, Or.inl rfl⟩
  let ρ : Grounding sig Names := fun _ x => if x = false then some groundConst else none
  apply h.application 0 pos (d := [()]) true (fun _ => .free false) trivial
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, 0, Or.inl rfl⟩ ρ
  · intro s x g hx
    cases s
    cases x
    · obtain rfl := Option.some.inj hx
      exact (Set.ext_iff.mp eq groundConst).mpr hc
    · cases hx
  · exact .app (fun _ => .var rfl)

-- A constant-free sort still has a seed; conversely a fresh symbol cannot be
-- chosen for the original signature, which already has a constant.
private def noConsts : Signature Unit where
  Functions _ _ := Empty
  Relations _ := Unit

example : SeedFunction noConsts [] () := .fresh rfl ⟨fun a => nomatch a⟩

example (h : IsEmpty (sig.Functions [] ())) : False := h.false false

-- The immediate parent matters even for a predicate atom (not only for built-in equality).
private def interpretedPredicate : FreeSymbols sig where
  function f := f = true
  relation _ := False

example : ¬ IsEssentiallyUninterpreted interpretedPredicate system := by
  intro h
  obtain ⟨p, hp, hfree⟩ := h _ List.mem_cons_self false (some pos) variableSite
  cases hp
  exact hfree

example : IsEssentiallyUninterpreted interpretedPredicate
    [[(true, predicate (.app (dom := [()]) true (fun _ => .free false)))]] := by
  intro C hC s x p hx
  rw [List.mem_singleton] at hC
  subst C
  obtain ⟨l, hl, hs⟩ := hx
  rw [List.mem_singleton] at hl
  subst l
  obtain ⟨_, h | ⟨_, h | h⟩⟩ := hs
  · cases h
  · cases h
    exact ⟨_, rfl, rfl⟩
  · exact h.elim

namespace TwoClauses

-- The same variable name in P(x) and ¬Q(x) denotes two independent clause variables.
-- Both predicates, and both seed constants, are distinct symbols of the same sort.
private abbrev lang : Signature Unit where
  Functions _ _ := Bool
  Relations _ := Bool

private abbrev vars (_ : Unit) := Unit
private abbrev closed := Clause (seededSignature lang) (fun _ => Empty)
private abbrev owners : FreeSymbols lang := ⟨fun _ => True, fun _ => True⟩
private abbrev lit (q : Bool) : Clause lang vars :=
  [(!q, .rel (d := [()]) q (fun _ => .free ()))]
private abbrev input := [lit false, lit true]
private abbrev side (k : Fin input.length) : Bool := decide (k.val = 1)
private abbrev position (q : Bool) : Position lang () := .rel (d := [()]) q 0
private abbrev output (q : Bool) : closed :=
  [(!q, .rel (d := [()]) q (fun _ => seedTerm (.original q)))]

private theorem input_at (k : Fin input.length) : input[k] = lit (side k) := by
  rcases k with ⟨k, hk⟩
  change k < 2 at hk
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => omega

private theorem only_site (k : Fin input.length) {z : Site lang vars} (hz : z ∈ input[k].sites) :
    z = ⟨(), some (position (side k)), .free ()⟩ := by
  rw [input_at] at hz
  obtain ⟨l, hl, hs⟩ := hz
  rw [List.mem_singleton] at hl
  subst l
  obtain ⟨i, h | h⟩ := hs
  · change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h
  · exact h.elim

private def color {s} : Slot input s → Bool
  | .var k _ => side k
  | .arg (.rel r _) => r
  | .arg (.func _ _) => false

private def choices : Seeds input := fun j => .original (color j)
private def singletons : Domains input := fun j => {seedTerm (choices j)}

private theorem singleton_solution : Solution owners (addedSeeds owners choices) singletons where
  seeded _ _ h := h.2.2
  variable_eq k s p x _ hs := by
    have e := only_site k hs
    cases e
    rfl
  application k s d p f ts _ hs := by
    have e := only_site k hs
    cases e

private theorem variable_domain (k : Fin input.length) :
    relevantDomains owners choices (.var k (s := ()) ()) = {seedTerm (.original (side k))} := by
  apply Set.Subset.antisymm (leastDomains_le singleton_solution _)
  obtain ⟨g, hg⟩ := relevantDomains_nonempty owners choices (.var k (s := ()) ()) (by
    refine ⟨some (position (side k)), ?_⟩
    rw [input_at]
    exact ⟨_, List.mem_cons_self, 0, Or.inl rfl⟩)
  have he : g = seedTerm (.original (side k)) := leastDomains_le singleton_solution _ hg
  exact Set.singleton_subset_iff.mpr (he ▸ hg)

private theorem produces (k : Fin input.length) : output (side k) ∈
    groundInstances input owners choices := by
  let ρ : Grounding lang vars := fun _ _ => some (seedTerm (.original (side k)))
  refine ⟨k, ρ, ?_, ?_⟩
  · intro s x g hx
    cases s
    cases x
    exact (Set.ext_iff.mp (variable_domain k) g).mpr (Option.some.inj hx).symm
  · rw [input_at]
    exact .cons ⟨rfl, GroundsAtom.rel (fun _ => Grounds.var rfl)⟩ .nil

private theorem only_output {C : closed} (hC : C ∈ groundInstances input owners choices) :
    ∃ k : Fin input.length, C = output (side k) := by
  obtain ⟨k, ρ, hρ, h⟩ := hC
  refine ⟨k, ?_⟩
  rw [input_at] at h
  cases h with
  | cons hp ht =>
    cases ht with
    | nil =>
      obtain ⟨hsign, ha⟩ := hp
      rename_i literal
      rcases literal with ⟨sign, atom⟩
      change (!side k) = sign at hsign
      subst sign
      cases ha with
      | rel hargs =>
        rename_i gs
        have hsame : gs = fun _ => seedTerm (.original (side k)) := by
          funext i
          cases hargs i with
          | var hx =>
            exact (Set.ext_iff.mp (variable_domain k) _).mp (hρ () () _ hx)
        subst gs
        rfl

-- This equality asserts both inclusions: no sign flip, wrong-clause constant, extra
-- literal, or accidental identification of the two occurrences of x is admitted.
example : groundInstances input owners choices = {output false, output true} := by
  ext C
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := only_output h
    cases side k <;> simp
  · rintro (h | h)
    · subst C
      exact produces 0
    · change C = output true at h
      subst C
      exact produces 1

end TwoClauses

end EssentiallyUninterpretedTests
