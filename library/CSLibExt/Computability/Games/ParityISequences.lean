/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.ParityRecords
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Periodic
import Mathlib.Order.SuccPred.Nat

/-!
# Long i-sequences detect the winner of a positional play

An i-sequence for a player selects `2 ^ i` visits of a play of a parity game such that the largest
priority between any two successive ones has the player's parity (`ParityGame.IsISequence`).
`ParityGame.iSequences_detect_winner` relates these sequences to the winner of the play. If a player
wins, prefixes of the play contain i-sequences for this player for every `i`. If the play follows
positional strategies of both players and the player loses, no prefix contains one with
`2 ^ i > 2 n`, where `n` is the number of positions: such a sequence visits some position twice, so
the play would repeat the loop between these two visits forever, and the player would win.

## References

* C. S. Calude, S. Jain, B. Khoussainov, W. Li and F. Stephan, *Deciding parity games in
  quasipolynomial time*, STOC 2017, Section 2 (numbering of the authors' preprint).
* [J. Fearnley and N. Fijalkow, *Parity Games* (Section 2.4)][fearnleyFijalkowParityGamesV2], for
  a variant of i-sequences.
-/

public section

universe u

namespace Cslib.Games.ParityGame

open Filter ωSequence

variable {V : Type*} {G : ParityGame V} {p : Player} {π : ωSequence V}

/-! ### Largest priorities on intervals of visits -/

private theorem sup_Icc_union (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Finset.Icc a c).sup f = max ((Finset.Icc a b).sup f) ((Finset.Icc b c).sup f) := by
  have h : Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc b c := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [h, Finset.sup_union]

private theorem sup_Icc_mod_two (f : ℕ → ℕ) {n r : ℕ} {times : Fin n → ℕ} (hmono : Monotone times)
    (h : ∀ j k : Fin n, j.val + 1 = k.val → (Finset.Icc (times j) (times k)).sup f % 2 = r)
    {j k : Fin n} (hjk : j < k) : (Finset.Icc (times j) (times k)).sup f % 2 = r := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero _)
  | succ k ih =>
    let l : Fin n := ⟨k, by omega⟩
    have hstep := h l ⟨k + 1, hk⟩ rfl
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hjk : j.val < k ∨ j.val = k) with hlt | heq
    · rw [sup_Icc_union f (hmono (show j ≤ l from hlt.le))
        (hmono (show l ≤ ⟨k + 1, hk⟩ from Nat.le_succ k))]
      rcases max_choice ((Finset.Icc (times j) (times l)).sup f)
        ((Finset.Icc (times l) (times ⟨k + 1, hk⟩)).sup f) with e | e
      · rw [e]
        exact ih (by omega) hlt
      · rwa [e]
    · rwa [show j = l from Fin.ext heq]

private theorem isISequence_prefix_iff {i m : ℕ} (times : Fin (2 ^ i) ↪o Fin m) :
    G.IsISequence p i (fun t : Fin m => π t) times ↔
      (∀ v, 0 < G.priority v) ∧ (∀ t u : Fin m, t ⋖ u → G.Move (π t) (π u)) ∧
        ∀ j k : Fin (2 ^ i), j.val + 1 = k.val →
          (Finset.Icc (times j : ℕ) (times k)).sup (fun t => G.priority (π t)) % 2 =
            if p = .even then 0 else 1 := by
  rw [isISequence_iff_interval_sup]
  refine and_congr_right' (and_congr_right' (forall₃_congr fun j k _ => ?_))
  rw [← Fin.map_valEmbedding_Icc, Finset.sup_map]
  rfl

private theorem move_of_covBy (hπ : G.IsPlay π) {m : ℕ} {t u : Fin m} (htu : t ⋖ u) :
    G.Move (π t) (π u) :=
  Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 htu) ▸ hπ t

/-! ### i-sequences for the winner -/

private theorem wonBy_iff : G.WonBy p π ↔
    ∃ c, c % 2 = (if p = .even then 0 else 1) ∧ IsMaxInfOcc (π.map G.priority) c := by
  cases p with
  | even => simp [WonBy, Player.Wins, ParityEven, Nat.even_iff]
  | odd => simp [WonBy, Player.Wins, ParityOdd, Nat.odd_iff]

private theorem isISequence_of_visits (hpos : ∀ v, 0 < G.priority v) (hπ : G.IsPlay π) {c N : ℕ}
    (hc : c % 2 = if p = .even then 0 else 1) (hN : ∀ t, N ≤ t → G.priority (π t) ≤ c) {i m : ℕ}
    (times : Fin (2 ^ i) ↪o Fin m)
    (htimes : ∀ j, N ≤ (times j : ℕ) ∧ G.priority (π (times j)) = c) :
    G.IsISequence p i (fun t : Fin m => π t) times := by
  refine (isISequence_prefix_iff times).2 ⟨hpos, fun _ _ => move_of_covBy hπ, fun j k hjk => ?_⟩
  have hle : (times j : ℕ) ≤ times k := times.monotone (show j ≤ k by omega)
  have hsup : (Finset.Icc (times j : ℕ) (times k)).sup (fun t => G.priority (π t)) = c :=
    le_antisymm (Finset.sup_le fun t ht => hN t ((htimes j).1.trans (Finset.mem_Icc.1 ht).1))
      ((htimes j).2.symm.le.trans
        (Finset.le_sup (f := fun t => G.priority (π t)) (Finset.left_mem_Icc.2 hle)))
  rwa [hsup]

private theorem exists_isISequence [Finite V] (hpos : ∀ v, 0 < G.priority v) (hπ : G.IsPlay π)
    (hwin : G.WonBy p π) (i : ℕ) : ∃ m, ∃ times : Fin (2 ^ i) ↪o Fin m,
      G.IsISequence p i (fun t : Fin m => π t) times := by
  obtain ⟨c, hc, hmax⟩ := wonBy_iff.1 hwin
  obtain ⟨d, hd⟩ := (Set.finite_range G.priority).bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmax.eventually_le fun k => hd (Set.mem_range_self (π k)))
  obtain ⟨φ, hφ, hvisit⟩ :=
    extraction_of_frequently_atTop (hmax.1.and_eventually (eventually_ge_atTop N))
  refine ⟨φ (2 ^ i), OrderEmbedding.ofStrictMono (fun j => ⟨φ j, hφ j.isLt⟩) fun _ _ h => hφ h, ?_⟩
  exact isISequence_of_visits hpos hπ hc hN _ fun j => ⟨(hvisit j).2, (hvisit j).1⟩

/-! ### Loops -/

private theorem exists_loop [Fintype V] {i m : ℕ} (times : Fin (2 ^ i) ↪o Fin m)
    (hcard : Fintype.card V < 2 ^ i) (h : G.IsISequence p i (fun t : Fin m => π t) times) :
    ∃ s t, s < t ∧ t < m ∧ π s = π t ∧
      (Finset.Icc s t).sup (fun u => G.priority (π u)) % 2 = if p = .even then 0 else 1 := by
  obtain ⟨j, k, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (2 ^ i) => π (times j)) (by simpa using hcard)
  wlog hjk : j < k generalizing j k
  · exact this k j hne.symm heq.symm (lt_of_le_of_ne (not_lt.1 hjk) hne.symm)
  exact ⟨times j, times k, times.strictMono hjk, (times k).isLt, heq,
    sup_Icc_mod_two _ (times := fun j => (times j : ℕ)) (fun _ _ hab => times.monotone hab)
      ((isISequence_prefix_iff times).1 h).2.2 hjk⟩

-- A play that follows two positional strategies repeats the loop between two visits to the same
-- position forever.
private theorem wonBy_of_loop {σ : G.PositionalStrategy p} {τ : G.PositionalStrategy p.opponent}
    (hσ : Conforms σ π) (hτ : Conforms τ π) {s t : ℕ} (hst : s < t) (hloop : π s = π t)
    (hmax : (Finset.Icc s t).sup (fun u => G.priority (π u)) % 2 = if p = .even then 0 else 1) :
    G.WonBy p π := by
  have hstep {a b : ℕ} (h : π a = π b) : π (a + 1) = π (b + 1) := by
    rcases Player.eq_or_eq_opponent p (G.owner (π a)) with ho | ho
    · rw [hσ a ho, hσ b (h ▸ ho), h]
    · rw [hτ a ho, hτ b (h ▸ ho), h]
  have hper : Function.Periodic (fun k => π (s + k)) (t - s) := by
    intro k
    induction k with
    | zero => simpa [show s + (t - s) = t by omega] using hloop.symm
    | succ k ih => exact (congrArg π (by omega)).trans ((hstep ih).trans (congrArg π (by omega)))
  have hpos : 0 < t - s := Nat.sub_pos_of_lt hst
  refine wonBy_iff.2 ⟨_, hmax, frequently_atTop.2 fun N => ?_, fun m hm => ?_⟩
  · obtain ⟨u, hu, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Icc s t)
      (Finset.nonempty_Icc.2 hst.le) (fun u => G.priority (π u))
    rw [Finset.mem_Icc] at hu
    refine ⟨s + (u - s + N * (t - s)), by have := Nat.le_mul_of_pos_right N hpos; omega, ?_⟩
    have hu' := hper.nat_mul N (u - s)
    simp only [Nat.cast_id, Nat.add_sub_cancel' hu.1] at hu'
    rw [hsup, get_map, hu']
  · obtain ⟨k, hk, rfl⟩ := frequently_atTop.1 hm s
    have hk' := hper.map_mod_nat (k - s)
    simp only [Nat.add_sub_cancel' hk] at hk'
    rw [get_map, ← hk']
    have := Nat.mod_lt (k - s) hpos
    exact Finset.le_sup (f := fun u => G.priority (π u)) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

/-! ### Two positions -/

private def twoPositions : ParityGame (Fin 2) where
  owner _ := .even
  Move _ w := w = 1
  priority v := if v = 0 then 2 else 1
  serial _ := ⟨1, rfl⟩

private theorem exists_short_isISequence : ∃ (G : ParityGame (Fin 2)) (π : ωSequence (Fin 2))
    (σ : G.PositionalStrategy .even) (τ : G.PositionalStrategy .odd)
    (times : Fin (2 ^ 1) ↪o Fin 2), (∀ t, G.priority (π t) = if t = 0 then 2 else 1) ∧
      G.IsPlay π ∧ Conforms σ π ∧ Conforms τ π ∧ G.WonBy .odd π ∧
        G.IsISequence .even 1 (fun t : Fin 2 => π t) times := by
  have hπ : twoPositions.IsPlay (0 ::ω const 1) := fun _ => rfl
  refine ⟨twoPositions, 0 ::ω const 1, ⟨fun _ => 1, fun _ _ => rfl⟩, ⟨fun _ => 1, fun _ _ => rfl⟩,
    OrderEmbedding.ofStrictMono (Fin.cast rfl) fun _ _ h => h, fun t => ?_, hπ, fun _ _ => rfl,
    fun _ _ => rfl, ?_, (isISequence_prefix_iff _).2 ⟨by decide, fun _ _ => move_of_covBy hπ, ?_⟩⟩
  · cases t <;> rfl
  · rw [← wonBy_drop_iff _ _ 1]
    exact ⟨1, odd_one, Frequently.of_forall fun _ => rfl, fun m hm => hm.exists.choose_spec.ge⟩
  · decide

/-! ### The theorem -/

/-- **Long i-sequences detect the winner of a positional play.** Let `G` be a parity game with
`n = Fintype.card V` positions, `p` a player and `π` a play of `G`, whose visits are
`π 0, π 1, …`. The parity of `p` is even for Eve (`.even`) and odd for Adam (`.odd`). An i-sequence
for `p` in the prefix of length `m` consists of `2 ^ i` of the times below `m`, in increasing order
(`times`), with `G.IsISequence p i (fun t : Fin m => π t) times`; this requires all priorities to be
positive.

1. Let all priorities be positive. If `p` wins `π`, that is, if the largest priority seen infinitely
   often has the parity of `p`, then for every `i` some prefix of `π` contains an i-sequence for
   `p`. The visits to that priority form such sequences once larger priorities are no longer
   visited: if `c` has the parity of `p` and no priority larger than `c` is visited from time `N`
   on, any `2 ^ i` visits to priority `c` from time `N` on, in increasing order, form an i-sequence
   for `p`.
2. If a prefix of `π` contains an i-sequence for `p` with `2 ^ i > 2 n`, it contains a loop whose
   largest priority has the parity of `p`: there are times `s < t` in the prefix such that
   `π s = π t` and the largest priority visited from `s` to `t`, both included, has this parity.
3. If `π` conforms to a positional strategy of each player and the opponent of `p` wins, no prefix
   of `π` contains an i-sequence for `p` with `2 ^ i > 2 n`.

In 3 the threshold `2 ^ i ≥ n` is not enough: some play in a parity game with two positions, with
priorities `2, 1, 1, 1, …`, conforms to a positional strategy of each player and is won by Adam,
although its prefix of length two contains a 1-sequence for Eve.

Source: C. S. Calude, S. Jain, B. Khoussainov, W. Li and F. Stephan, *Deciding parity games in
quasipolynomial time*, STOC 2017, Section 2, Claim 2 with its proof, in the numbering of the
authors' preprint; and, for a variant of i-sequences with another threshold, [J. Fearnley and
N. Fijalkow, *Parity Games* (Section 2.4, Lemma 2.9)][fearnleyFijalkowParityGamesV2]. The example
with two positions is derived here. -/
theorem iSequences_detect_winner :
    (∀ {V : Type u} [Fintype V] (G : ParityGame V) (p : Player) (π : ωSequence V), G.IsPlay π →
      ((∀ v, 0 < G.priority v) →
        (G.WonBy p π → ∀ i, ∃ m, ∃ times : Fin (2 ^ i) ↪o Fin m,
          G.IsISequence p i (fun t : Fin m => π t) times) ∧
        ∀ c N, c % 2 = (if p = .even then 0 else 1) → (∀ t, N ≤ t → G.priority (π t) ≤ c) →
          ∀ i m (times : Fin (2 ^ i) ↪o Fin m),
            (∀ j, N ≤ (times j : ℕ) ∧ G.priority (π (times j)) = c) →
              G.IsISequence p i (fun t : Fin m => π t) times) ∧
      (∀ i m (times : Fin (2 ^ i) ↪o Fin m), 2 * Fintype.card V < 2 ^ i →
        G.IsISequence p i (fun t : Fin m => π t) times → ∃ s t, s < t ∧ t < m ∧ π s = π t ∧
          (Finset.Icc s t).sup (fun u => G.priority (π u)) % 2 = if p = .even then 0 else 1) ∧
      ∀ (σ : G.PositionalStrategy p) (τ : G.PositionalStrategy p.opponent), Conforms σ π →
        Conforms τ π → G.WonBy p.opponent π → ∀ i m (times : Fin (2 ^ i) ↪o Fin m),
          2 * Fintype.card V < 2 ^ i → ¬ G.IsISequence p i (fun t : Fin m => π t) times) ∧
    ∃ (G : ParityGame (Fin 2)) (π : ωSequence (Fin 2)) (σ : G.PositionalStrategy .even)
      (τ : G.PositionalStrategy .odd) (times : Fin (2 ^ 1) ↪o Fin 2),
        (∀ t, G.priority (π t) = if t = 0 then 2 else 1) ∧ G.IsPlay π ∧ Conforms σ π ∧
          Conforms τ π ∧ G.WonBy .odd π ∧ G.IsISequence .even 1 (fun t : Fin 2 => π t) times := by
  refine ⟨fun {V} _ G p π hπ => ⟨fun hpos => ⟨exists_isISequence hpos hπ,
    fun c N hc hN i m times => isISequence_of_visits hpos hπ hc hN times⟩,
    fun i m times hcard => exists_loop times (by omega),
    fun σ τ hσ hτ hwin i m times hcard h => ?_⟩, exists_short_isISequence⟩
  obtain ⟨s, t, hst, -, hloop, hmax⟩ := exists_loop times (by omega) h
  exact not_wonBy_and_wonBy_opponent p π ⟨wonBy_of_loop hσ hτ hst hloop hmax, hwin⟩

end Cslib.Games.ParityGame
