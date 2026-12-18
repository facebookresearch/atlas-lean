/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.TemporalTeam

open Cslib
open Cslib.TemporalTeam

/-! ### Helper traces and teams -/

-- The trace `{p}{p}∅^ω` used in Propositions 3.6 and 3.8 of Gutsfeld, Meier, Ohrem and Virtema.
private def tracePP : Trace Unit :=
  ⟨fun n => if n < 2 then {()} else ∅⟩

-- The constant trace `{p}^ω`.
private def traceAlwaysP : Trace Unit :=
  ⟨fun _ => {()}⟩

-- The constant trace `∅^ω`.
private def traceNeverP : Trace Unit :=
  ⟨fun _ => ∅⟩

-- The trace `∅{p}^ω`.
private def traceLaterP : Trace Unit :=
  ⟨fun n => if n = 0 then ∅ else {()}⟩

-- A two-element team containing two identical copies of `tracePP`.
private def dupTeam : Team Unit (Fin 2) :=
  fun _ => tracePP

-- A singleton team containing one copy of `tracePP`.
private def singleTeam : Team Unit Unit :=
  fun _ => tracePP

-- A two-element team containing `{p}^ω` and `∅^ω`.
private def mixedTeam : Team Unit Bool :=
  fun b => if b then traceAlwaysP else traceNeverP

-- Alternating initial tef on `Fin 2`: occurrence 0 advances at even steps, occurrence 1 at odd steps.
private def altClock : Clock (Fin 2) :=
  fun i o => if o = 0 then (i + 1) / 2 else i / 2

private theorem altClock_isTef : altClock.IsTef := by
  refine ⟨⟨fun i o => ?_, fun i => ?_⟩, fun i o => ?_⟩
  · fin_cases o <;> simp [altClock] <;> omega
  · by_cases h : i % 2 = 0
    · exact ⟨0, by simp [altClock]; omega⟩
    · exact ⟨1, by simp [altClock]; omega⟩
  · fin_cases o <;> simp [altClock] <;> omega

private theorem altClock_isInitial : altClock.IsInitial := by
  intro o
  fin_cases o <;> decide

/-! ### Stuttering clocks arise from restricting a tef -/

example : (altClock.restrict ({0} : Set (Fin 2))).IsStutteringTef :=
  altClock_isTef.isStutteringTef.restrict {0}

example : ¬(altClock.restrict ({0} : Set (Fin 2))).IsTef := by
  intro h
  obtain ⟨⟨o, ho⟩, hlt⟩ := h.1.2 1
  have ho0 : o = 0 := ho
  subst ho0
  simp only [Clock.restrict, altClock, ↓reduceIte] at hlt
  omega

/-! ### Split disjunction vs Boolean disjunction -/

-- On `{traceAlwaysP, traceNeverP}`, split disjunction `p ∨ ¬p` holds at time 0.
example : SatisfiesSync mixedTeam (.split (.atom ()) (.negAtom ())) := by
  refine ⟨{true}, {false}, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro b h1 h2
    simp only [Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · ext b
    cases b <;> simp
  · rintro ⟨b, hb⟩
    have hb' : b = true := hb
    subst hb'
    trivial
  · rintro ⟨b, hb⟩
    have hb' : b = false := hb
    subst hb'
    exact Set.notMem_empty ()

-- On the same team, Boolean disjunction `p ∨_B ¬p` fails at time 0.
example : ¬SatisfiesSync mixedTeam (.boolOr (.atom ()) (.negAtom ())) := by
  rintro (h1 | h2)
  · exact Set.notMem_empty () (h1 false)
  · exact h2 true rfl

/-! ### Multiset semantics and non-downward-closure of `⊨_∃` (Proposition 3.8) -/

-- With two copies of `{p}{p}∅^ω`, `X X p` holds under `⊨_∃` via `altClock` (both copies sit at
-- local position 1 at global time 2).
example : SatisfiesExists dupTeam (.next (.next (.atom ()))) := by
  refine ⟨altClock, altClock_isTef, altClock_isInitial, ?_⟩
  intro o
  fin_cases o <;> simp [dupTeam, tracePP, altClock]

-- With a single copy of `{p}{p}∅^ω`, `X X p` fails under `⊨_∃` (the unique initial tef puts the
-- trace at local position 2 at global time 2).
example : ¬SatisfiesExists singleTeam (.next (.next (.atom ()))) := by
  rintro ⟨τ, htef, hinit, hsat⟩
  rw [Clock.eq_synchronous_of_unique htef hinit] at hsat
  have h := hsat ()
  simp [singleTeam, tracePP, Clock.synchronous] at h

/-! ### Non-union-closure of `⊨_∀` (Proposition 3.6) -/

-- On a singleton copy of `{p}{p}∅^ω`, `X X ¬p` holds under `⊨_∀`.
example : SatisfiesForall singleTeam (.next (.next (.negAtom ()))) := by
  intro τ htef hinit
  rw [Clock.eq_synchronous_of_unique htef hinit]
  intro o
  simp [singleTeam, tracePP, Clock.synchronous]

-- On the disjoint union of two singleton copies of `{p}{p}∅^ω`, `X X ¬p` fails under `⊨_∀`.
example : ¬SatisfiesForall (Team.disjUnion singleTeam singleTeam) (.next (.next (.negAtom ()))) := by
  let e : Fin 2 ≃ Unit ⊕ Unit :=
    { toFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
      invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  intro h
  have hdup : SatisfiesForall dupTeam (.next (.next (.negAtom ()))) := by
    have hEq : (fun o => Team.disjUnion singleTeam singleTeam (e o)) = dupTeam := by
      funext i
      fin_cases i <;> rfl
    rw [← hEq]
    exact (SatisfiesForall.iff_of_equiv e _ _).mpr h
  have hsat := hdup altClock altClock_isTef altClock_isInitial 0
  exact hsat (by simp [dupTeam, tracePP, altClock])

/-! ### Strong until vs weak until -/

-- `¬p W p` holds on `{∅^ω}`, whereas `¬p U p` fails.
example : SatisfiesSync (fun _ : Unit => traceNeverP) (.weakUntil (.negAtom ()) (.atom ())) := by
  intro k _
  left
  intro _
  exact Set.notMem_empty ()

example : ¬SatisfiesSync (fun _ : Unit => traceNeverP) (.until (.negAtom ()) (.atom ())) := by
  rintro ⟨k, _, hψ, _⟩
  exact Set.notMem_empty () (hψ ())

-- `¬p U p` holds on `{∅{p}^ω}` with witness `k = 1`.
example : SatisfiesSync (fun _ : Unit => traceLaterP) (.until (.negAtom ()) (.atom ())) := by
  refine ⟨1, Nat.zero_le 1, ?_, ?_⟩
  · intro _
    simp [traceLaterP, Clock.synchronous]
  · intro m _ hm
    have hm0 : m = 0 := by omega
    subst hm0
    intro _
    simp [traceLaterP, Clock.synchronous]

/-! ### TeamCTL quantifiers and empty-team behavior -/

-- Empty team satisfies every TeamLTL formula under any clock, fails `⊨_∃`, and satisfies `⊨_∀`.
example : Satisfies (.atom ()) (fun o : Empty => o.elim) (Clock.synchronous Empty) 0 :=
  Satisfies.of_isEmpty (allowBoolOr := false) (φ := .atom ()) trivial _ _ 0

example : ¬SatisfiesExists (fun o : Empty => o.elim) (.atom ()) := by
  rintro ⟨τ, htef, _, _⟩
  exact Clock.not_isTef_of_isEmpty τ htef

example : SatisfiesForall (fun o : Empty => o.elim) (.atom ()) := by
  intro τ htef _
  exact (Clock.not_isTef_of_isEmpty τ htef).elim

-- Existential quantifier `∃ X X p` holds on `(dupTeam, synchronous, 0)` by switching to `altClock`
-- at time 0.
example : Satisfies (.exists (.next (.next (.atom ())))) dupTeam (Clock.synchronous (Fin 2)) 0 := by
  refine ⟨altClock, altClock_isTef, ?_, ?_⟩
  · intro j hj o
    have hj0 : j = 0 := by omega
    subst hj0
    exact (altClock_isInitial o).symm
  · intro o
    fin_cases o <;> simp [dupTeam, tracePP, altClock]

-- Universal quantifier `∀ X X ¬p` fails on `(dupTeam, synchronous, 0)` because `altClock` agrees
-- at time 0 and falsifies `X X ¬p`.
example :
    ¬Satisfies (.forall (.next (.next (.negAtom ())))) dupTeam (Clock.synchronous (Fin 2)) 0 := by
  intro h
  have hagree : (Clock.synchronous (Fin 2)).AgreesUpTo altClock 0 := by
    intro j hj o
    have hj0 : j = 0 := by omega
    subst hj0
    exact (altClock_isInitial o).symm
  exact h altClock altClock_isTef hagree 0 (by simp [dupTeam, tracePP, altClock])

/-! ### Singleton conservative extension of LTL -/

example :
    TeamSatisfies .existential singleTeam (.next (.atom ())) ↔
      LTL.Word.Satisfies (fun s a => a ∈ s) tracePP (.next (.atom ())) :=
  TeamSatisfies.singleton_iff_ltl (allowBoolOr := false) (φ := .next (.atom ())) trivial
    .existential singleTeam

/-! ### Syntactic fragments -/

example : (Formula.exists (.next (.atom ()))).InFragment Fragment.teamCTL := trivial
example : (Formula.exists (.next (.atom ()))).InFragment Fragment.existsTeamCTL := ⟨trivial, trivial⟩
example : ¬(Formula.forall (.next (.atom ()))).InFragment Fragment.existsTeamCTL := fun h => h.2
example : ¬(Formula.next (.atom ())).InFragment Fragment.teamCTL := fun h => h
example : ¬(Formula.exists (.atom ())).InFragment Fragment.teamCTL := fun h => h
example : (Formula.exists (.atom ())).InFragment Fragment.teamCTLStar := trivial
example : ¬(Formula.boolOr (.atom ()) (.negAtom ())).InFragment Fragment.teamCTL := fun h =>
  Bool.noConfusion h.1
example : (Formula.boolOr (.atom ()) (.negAtom ())).InFragment Fragment.teamCTLBoolOr :=
  ⟨rfl, trivial, trivial⟩
example : (Formula.boolOr (.exists (.next (.atom ()))) (.negAtom ())).InFragment
    Fragment.existsTeamCTLBoolOr :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨trivial, trivial⟩⟩

/-! ### Finite rooted serial Kripke structure model checking -/

-- A 3-state rooted serial Kripke structure with root `0` stepping to `1` or `2`, both of which
-- self-loop, where states `0`, `1`, and `2` are labelled by `{()}`, `{()}`, and `{()}` at step 1
-- and then `1` and `2` transition to state `3` (`∅`, self-looping). Using 4 states in `Fin 4`:
-- 0 (p) -> 1 (p) | 2 (p); 1 (p) -> 3 (∅); 2 (p) -> 3 (∅); 3 (∅) -> 3 (∅).
-- This produces two distinct initialized paths carrying the SAME trace `{p}{p}∅^ω`, testing that
-- `traceTeam` keeps one occurrence per path rather than deduplicating identical traces.
private def branchingKripke : RootedKripkeStructure (Fin 4) Unit where
  lts := ⟨fun s _ t =>
    (s = 0 ∧ (t = 1 ∨ t = 2)) ∨
    (s = 1 ∧ t = 3) ∨
    (s = 2 ∧ t = 3) ∨
    (s = 3 ∧ t = 3)⟩
  initial := {0}
  label s _ := s ≠ 3
  root := 0
  finite := inferInstance
  initial_eq := rfl
  serial := by
    intro s
    fin_cases s
    · exact ⟨(), 1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨(), 3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(), 3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨(), 3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private def pathVia (mid : Fin 4) (hmid : mid = 1 ∨ mid = 2) :
    InitializedPath branchingKripke.toKripkeStructure :=
  ⟨fun i => match i with | 0 => 0 | 1 => mid | _ + 2 => 3, by
    refine ⟨rfl, fun i => ?_⟩
    cases i with
    | zero => exact ⟨(), Or.inl ⟨rfl, hmid⟩⟩
    | succ i =>
      cases i with
      | zero =>
        rcases hmid with rfl | rfl
        · exact ⟨(), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨(), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      | succ _ =>
        exact ⟨(), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩

private theorem branching_path_eq (σ : InitializedPath branchingKripke.toKripkeStructure) :
    σ = pathVia 1 (Or.inl rfl) ∨ σ = pathVia 2 (Or.inr rfl) := by
  have h0 : σ.1 0 = 0 := σ.2.1
  have hstep0 : branchingKripke.lts.Tr 0 () (σ.1 1) := by
    obtain ⟨⟨⟩, h⟩ := σ.2.2 0
    rwa [h0] at h
  have h1 : σ.1 1 = 1 ∨ σ.1 1 = 2 := by
    rcases hstep0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hge2 : ∀ n, σ.1 (n + 2) = 3 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨⟨⟩, h⟩ := σ.2.2 1
      rcases h1 with h1' | h1'
      · rw [h1'] at h
        rcases h with ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
      · rw [h1'] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · exact h'
        · exact absurd h' (by decide)
    | succ n ih =>
      obtain ⟨⟨⟩, h⟩ := σ.2.2 (n + 2)
      rw [ih] at h
      rcases h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, h'⟩
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact absurd h' (by decide)
      · exact h'
  rcases h1 with h1' | h1'
  · left
    apply Subtype.ext
    funext i
    cases i with
    | zero => exact h0
    | succ i =>
      cases i with
      | zero => exact h1'
      | succ n => exact hge2 n
  · right
    apply Subtype.ext
    funext i
    cases i with
    | zero => exact h0
    | succ i =>
      cases i with
      | zero => exact h1'
      | succ n => exact hge2 n

-- The two initialized paths are distinct even though they induce the same trace `{p}{p}∅^ω`.
example : pathVia 1 (Or.inl rfl) ≠ pathVia 2 (Or.inr rfl) := by
  intro h
  have h1 : (pathVia 1 (Or.inl rfl)).1 1 = (pathVia 2 (Or.inr rfl)).1 1 :=
    congrArg (fun p => p.1 1) h
  exact absurd h1 (by decide)

-- Despite every path in `branchingKripke` yielding the same trace `{p}{p}∅^ω`, the two distinct
-- paths let an asynchronous initial tef keep both at `p` after two global steps, so
-- `ModelCheck Fragment.teamLTL .existential branchingKripke (X X p)` holds.
example : ModelCheck Fragment.teamLTL .existential branchingKripke (.next (.next (.atom ()))) := by
  refine ⟨trivial, ?_⟩
  change SatisfiesExists _ _
  let e : Fin 2 ≃ InitializedPath branchingKripke.toKripkeStructure :=
    { toFun := fun i => if i = 0 then pathVia 1 (Or.inl rfl) else pathVia 2 (Or.inr rfl)
      invFun := fun σ => if σ.1 1 = 1 then 0 else 1
      left_inv := fun i => by
        fin_cases i
        · simp [pathVia]
        · simp [pathVia]
      right_inv := fun σ => by
        rcases branching_path_eq σ with rfl | rfl
        · simp [pathVia]
        · simp [pathVia] }
  rw [← SatisfiesExists.iff_of_equiv e]
  refine ⟨altClock, altClock_isTef, altClock_isInitial, ?_⟩
  intro o
  fin_cases o
  · change (1 : Fin 4) ≠ 3
    decide
  · change (2 : Fin 4) ≠ 3
    decide

-- Ill-formed formula rejected by `ModelCheck`.
example : ¬ModelCheck Fragment.teamCTL .existential branchingKripke (.next (.atom ())) :=
  fun h => h.1
