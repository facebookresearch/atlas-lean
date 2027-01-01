/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NA.MichelUnaryCoding

/-!
# A ternary Büchi automaton for unary-coded Michel words

The first summand records the simulated state at a code boundary. A numbered
state can either wait until the terminator or check the letter by counting
down. From the hub a counter reconstructs the next numbered letter.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi.Michel

open Filter ωSequence ωAcceptor

/-- Boundary states, waiting states, downward counters and upward counters. -/
abbrev CodeState (n : ℕ) := State n ⊕ Fin n ⊕ Fin n ⊕ Fin n

/-- The ternary witness has exactly `4 * n + 2` states, using `card_state`. -/
theorem card_codeState (n : ℕ) : Fintype.card (CodeState n) = 4 * n + 2 := by
  simp only [CodeState, Fintype.card_sum, card_state, Fintype.card_fin]
  omega

/-- Over the delimiter, zero and one, simulate the Michel transitions at the ends
of unary codes. Only the boundary hub accepts, and every nonsink boundary state
is initial. A zero initiates or continues a wait or count, and a one terminates it.
The sink loops on all three symbols. -/
def ternary (n : ℕ) : Buchi (CodeState n) (Option Bool) where
  Tr s x t := match x, s with
    | none, .inl y => ∃ z, t = .inl z ∧ (automaton n).Tr y none z
    | some false, .inl .hub => ∃ j, j.val = 0 ∧ t = .inr (.inr (.inr j))
    | some false, .inl .sink | some true, .inl .sink => t = .inl .sink
    | some false, .inl (.hold a) => t = .inr (.inl a) ∨ t = .inr (.inr (.inl a))
    | some false, .inr (.inl a) => t = .inr (.inl a)
    | some true, .inr (.inl a) => t = .inl (.hold a)
    | some false, .inr (.inr (.inl a)) => ∃ j, j.val + 1 = a.val ∧ t = .inr (.inr (.inl j))
    | some true, .inr (.inr (.inl a)) => a.val = 0 ∧ t = .inl .hub
    | some false, .inr (.inr (.inr a)) => ∃ j, a.val + 1 = j.val ∧ t = .inr (.inr (.inr j))
    | some true, .inr (.inr (.inr a)) => t = .inl (.hold a)
    | _, _ => False
  start := {s | ∃ y, s = .inl y ∧ y ≠ .sink}
  accept := {.inl .hub}

variable {n : ℕ}

private abbrev down (a : Fin n) : CodeState n := .inr (.inr (.inl a))
private abbrev up (a : Fin n) : CodeState n := .inr (.inr (.inr a))
private abbrev waiting (a : Fin n) : CodeState n := .inr (.inl a)
private abbrev suffix (m : ℕ) := List.replicate m (some false) ++ [some true]

private theorem down_read (a : Fin n) (m : ℕ) (t : CodeState n) :
    (ternary n).MTr (down a) (suffix m) t ↔ a.val = m ∧ t = .inl .hub := by
  induction m generalizing a with
  | zero =>
    rw [show suffix 0 = [some true] by rfl, LTS.MTr.singleton_iff]
    rfl
  | succ m ih =>
    rw [show suffix (m + 1) = some false :: suffix m by simp [suffix, List.replicate_succ],
      LTS.MTr.cons_iff]
    simp only [show ∀ u, (ternary n).Tr (down a) (some false) u ↔
      ∃ j : Fin n, j.val + 1 = a.val ∧ u = down j from fun _ => Iff.rfl]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
      obtain ⟨he, ht⟩ := (ih j).mp h
      exact ⟨by omega, ht⟩
    · rintro ⟨he, ht⟩
      let j : Fin n := ⟨m, by omega⟩
      exact ⟨down j, ⟨j, he.symm, rfl⟩, (ih j).mpr ⟨rfl, ht⟩⟩

private theorem up_read (a : Fin n) (m : ℕ) (t : CodeState n) :
    (ternary n).MTr (up a) (suffix m) t ↔
      ∃ j : Fin n, j.val = a.val + m ∧ t = .inl (.hold j) := by
  induction m generalizing a with
  | zero =>
    rw [show suffix 0 = [some true] by rfl, LTS.MTr.singleton_iff]
    change t = .inl (.hold a) ↔ _
    constructor
    · exact fun h => ⟨a, rfl, h⟩
    · rintro ⟨j, h, hj⟩
      rwa [Fin.ext h] at hj
  | succ m ih =>
    rw [show suffix (m + 1) = some false :: suffix m by simp [suffix, List.replicate_succ],
      LTS.MTr.cons_iff]
    simp only [show ∀ u, (ternary n).Tr (up a) (some false) u ↔
      ∃ j : Fin n, a.val + 1 = j.val ∧ u = up j from fun _ => Iff.rfl]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
      obtain ⟨k, hk, ht⟩ := (ih j).mp h
      exact ⟨k, by omega, ht⟩
    · rintro ⟨k, hk, ht⟩
      let j : Fin n := ⟨a.val + 1, by omega⟩
      exact ⟨up j, ⟨j, rfl, rfl⟩, (ih j).mpr ⟨k, by dsimp [j]; omega, ht⟩⟩

private theorem waiting_read (a : Fin n) (m : ℕ) (t : CodeState n) :
    (ternary n).MTr (waiting a) (suffix m) t ↔ t = .inl (.hold a) := by
  induction m with
  | zero =>
    rw [show suffix 0 = [some true] by rfl, LTS.MTr.singleton_iff]
    rfl
  | succ m ih =>
    rw [show suffix (m + 1) = some false :: suffix m by simp [suffix, List.replicate_succ],
      LTS.MTr.cons_iff]
    change (∃ u, u = waiting a ∧ _) ↔ _
    simp only [exists_eq_left, ih]

private theorem sink_read (m : ℕ) (t : CodeState n) :
    (ternary n).MTr (.inl .sink) (suffix m) t ↔ t = .inl .sink := by
  induction m with
  | zero =>
    rw [show suffix 0 = [some true] by rfl, LTS.MTr.singleton_iff]
    rfl
  | succ m ih =>
    rw [show suffix (m + 1) = some false :: suffix m by simp [suffix, List.replicate_succ],
      LTS.MTr.cons_iff]
    change (∃ u : CodeState n, u = .inl .sink ∧ _) ↔ _
    simp only [exists_eq_left, ih]

/-- From any boundary state, the possible endpoints after a whole code
are exactly the boundary copies of the original letter's successors. -/
theorem ternary_code (s : State n) (x : Option (Fin n)) (t : CodeState n) :
    (ternary n).MTr (.inl s) (code x) t ↔
      ∃ y, t = .inl y ∧ (automaton n).Tr s x y := by
  cases x with
  | none =>
    rw [code, LTS.MTr.singleton_iff]
    rfl
  | some i =>
    cases s with
    | sink =>
      rw [code, sink_read (i.val + 1)]
      constructor
      · exact fun h => ⟨.sink, h, trivial⟩
      · rintro ⟨y, rfl, h⟩
        cases y <;> simp_all [automaton]
    | hub =>
      rw [show code (some i) = some false :: suffix i.val by simp [code, List.replicate_succ],
        LTS.MTr.cons_iff]
      change (∃ u, (∃ j : Fin n, j.val = 0 ∧ u = up j) ∧ _) ↔ _
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
        obtain ⟨k, hk, rfl⟩ := (up_read j _ _).mp h
        exact ⟨.hold k, rfl, congrArg some (Fin.ext (by omega : i.val = k.val))⟩
      · rintro ⟨y, rfl, h⟩
        have hy : y = .hold i := by cases y <;> simp_all [automaton, eq_comm]
        subst y
        let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
        exact ⟨up j, ⟨j, rfl, rfl⟩, (up_read j _ _).mpr ⟨i, (Nat.zero_add _).symm, rfl⟩⟩
    | hold a =>
      rw [show code (some i) = some false :: suffix i.val by simp [code, List.replicate_succ],
        LTS.MTr.cons_iff]
      change (∃ u, (u = waiting a ∨ u = down a) ∧ _) ↔ _
      constructor
      · rintro ⟨_, rfl | rfl, h⟩
        · exact ⟨.hold a, (waiting_read a _ _).mp h, rfl⟩
        · obtain ⟨he, ht⟩ := (down_read a _ _).mp h
          exact ⟨.hub, ht, congrArg some (Fin.ext he.symm)⟩
      · rintro ⟨y, rfl, h⟩
        cases y with
        | sink => cases h
        | hold b =>
          change a = b at h
          subst b
          exact ⟨waiting a, Or.inl rfl, (waiting_read a _ _).mpr rfl⟩
        | hub =>
          change some i = some a at h
          exact ⟨down a, Or.inr rfl, (down_read a _ _).mpr
            ⟨congrArg Fin.val (Option.some.inj h).symm, rfl⟩⟩

private theorem zero_no_hub (s : CodeState n) :
    ¬ (ternary n).Tr s (some false) (.inl .hub) := by
  rcases s with (_ | _ | a) | a | a | a <;> simp [ternary]

private theorem visit_at_boundary {w : ωSequence (Option (Fin n))}
    {r : ωSequence (CodeState n)} (hr : (ternary n).Run (encodeWord w) r)
    {i : ℕ} (hi : r i = .inl .hub) : ∃ k, i = (w.map code).cumLen k := by
  let f := (w.map code).cumLen
  have hp : ∀ k, 0 < (w.map code k).length := fun _ => code_pos _
  have hm : StrictMono f := cumLen_strictMono hp
  let k := Nat.segment f i
  have hl : f k ≤ i := Nat.segment_lower_bound hm rfl i
  have hu : i < f k + (code (w k)).length := Nat.segment_upper_bound hm rfl i
  refine ⟨k, ?_⟩
  change i = f k
  by_contra hne
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show f k + 1 ≤ i by omega)
  have hprev : f k + j + 1 = i := by omega
  have hlen : j < (code (w k)).length := by omega
  have inside (x : Option (Fin n)) (h : j + 1 < (code x).length) :
      (code x)[j]'(by omega) = some false := by
    cases x with
    | none => simp [code] at h
    | some a =>
      simp [code] at h
      simp only [code, List.getElem_append_left (by simp; omega :
        j < (List.replicate (a.val + 1) (some false)).length), List.getElem_replicate]
  have hz : encodeWord w (f k + j) = some false :=
    (flatten_get_add (w.map code) (n := k) (k := j) hlen hp).trans (inside (w k) (by omega))
  have h := hr.trans (f k + j)
  rw [hz, hprev, hi] at h
  exact zero_no_hub _ h

/-- On every infinite coded input, the ternary automaton accepts exactly when
Michel's original automaton accepts the source word. Read off the run at the
cuts from `ωSequence.extract_flatten`. Conversely, `LTS.OmegaExecution.flatten_mTr`
lifts each run while retaining the boundary states. -/
theorem encodeWord_mem_iff (w : ωSequence (Option (Fin n))) :
    encodeWord w ∈ language (ternary n) ↔ w ∈ language (automaton n) := by
  let f := (w.map code).cumLen
  have hp : ∀ k, 0 < (w.map code k).length := fun _ => code_pos _
  have hm : StrictMono f := cumLen_strictMono hp
  rw [mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨r, hr, ha⟩
    have step (k : ℕ) (s : State n) (hs : r (f k) = .inl s) :
        ∃ y, r (f (k + 1)) = .inl y ∧ (automaton n).Tr s (w k) y := by
      apply (ternary_code s (w k) _).mp
      have h := hr.trans.extract_mTr (hm (Nat.lt_succ_self k)).le
      rw [hs] at h
      simpa only [encodeWord, f, extract_flatten hp, get_map] using h
    have boundary (k : ℕ) : ∃ s, r (f k) = .inl s := by
      induction k with
      | zero =>
        obtain ⟨s, hs, _⟩ := hr.start
        exact ⟨s, hs⟩
      | succ k ih =>
        obtain ⟨s, hs⟩ := ih
        obtain ⟨y, hy, _⟩ := step k s hs
        exact ⟨y, hy⟩
    choose s hs using boundary
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨y, hy, hne⟩ := hr.start
      have h : s 0 = y := Sum.inl.inj ((hs 0).symm.trans hy)
      change s 0 ≠ .sink
      rwa [h]
    · intro k
      obtain ⟨y, hy, ht⟩ := step k _ (hs k)
      change (automaton n).Tr (s k) (w k) (s (k + 1))
      rwa [Sum.inl.inj ((hs (k + 1)).symm.trans hy)]
    · apply frequently_atTop.mpr
      intro k
      obtain ⟨i, hi, hv⟩ := frequently_atTop.mp ha (f k)
      obtain ⟨j, rfl⟩ := visit_at_boundary hr hv
      exact ⟨j, hm.le_iff_le.mp hi, Sum.inl.inj ((hs j).symm.trans hv)⟩
  · rintro ⟨s, hs, ha⟩
    have step (k : ℕ) :
        (ternary n).MTr (.inl (s k)) (w.map code k) (.inl (s (k + 1))) :=
      (ternary_code _ (w k) _).mpr ⟨_, rfl, hs.trans k⟩
    obtain ⟨r, hr, he⟩ := LTS.OmegaExecution.flatten_mTr
      (lts := (ternary n).toLTS) (ts := ⟨fun k => .inl (s k)⟩) step hp
    refine ⟨r, ⟨⟨s 0, he 0, hs.start⟩, hr⟩, frequently_atTop.mpr ?_⟩
    intro k
    obtain ⟨j, hj, hv⟩ := frequently_atTop.mp ha k
    exact ⟨f j, hj.trans hm.le_apply, (he j).trans (congrArg Sum.inl hv)⟩

end Cslib.Automata.NA.Buchi.Michel
