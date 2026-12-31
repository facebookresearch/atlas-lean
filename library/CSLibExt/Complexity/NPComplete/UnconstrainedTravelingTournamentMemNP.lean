/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnconstrainedTravelingTournamentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Unconstrained traveling tournament belongs to NP

A certificate is a table of pairs. Entry `r` of row `t` gives the opponent of team `t` in round `r`
and whether `t` plays at home; an entry missing from the table is read as opponent `0`, away.
The verifier accepts when the instance is well formed, the table read in this way is a double round
robin schedule of its teams, and the total travel of that schedule is at most the bound of the
instance. The loops of the verifier range over the rows of the distance matrix and over the
rounds, so their lengths do not depend on the size of the binary numbers. The certificate that
`table` builds from a schedule has one row per team and one entry per round, and `length_table`
bounds the length of its encoding when every opponent in the schedule is one of the teams.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The verifier -/

-- For each team, its opponent and whether it plays at home, round by round.
private abbrev Table := List (List (ℕ × Bool))

private def opp (c : Table) (t r : ℕ) : ℕ := ((c.getD t []).getD r (0, false)).1

private def home (c : Table) (t r : ℕ) : Bool := ((c.getD t []).getD r (0, false)).2

private def Accepts (i : TravelingTournamentInstance) (c : Table) : Prop :=
  WellFormed i ∧ IsDoubleRoundRobin (numTeams i) (opp c) (home c) ∧
    totalTravel (distance i) (numTeams i) (opp c) (home c) ≤ i.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

section
variable {α : Type} [BitstringEncoding α] {i : α → TravelingTournamentInstance} {c : α → Table}
  {t r : α → ℕ}

private theorem rawDistance (hi : PolyRaw i) (ht : PolyRaw t) (hr : PolyRaw r) :
    PolyRaw fun a => distance (i a) (t a) (r a) := by
  unfold distance
  fun_prop

private theorem rawOpp (hc : PolyRaw c) (ht : PolyRaw t) (hr : PolyRaw r) :
    PolyRaw fun a => opp (c a) (t a) (r a) := by
  unfold opp
  fun_prop

private theorem rawHome (hc : PolyRaw c) (ht : PolyRaw t) (hr : PolyRaw r) :
    PolyRaw fun a => home (c a) (t a) (r a) := by
  unfold home
  fun_prop

private theorem rawVenue (hc : PolyRaw c) (ht : PolyRaw t) (hr : PolyRaw r) :
    PolyRaw fun a => venue (opp (c a)) (home (c a)) (t a) (r a) :=
  PolyRaw.ite (rawHome hc ht hr) ht (rawOpp hc ht hr)

end

attribute [local fun_prop] rawDistance rawOpp rawHome rawVenue

-- The rounds are the positions of a list twice as long as the matrix without its first row.
private theorem rounds_eq (i : TravelingTournamentInstance) :
    numRounds (numTeams i) = (i.1.drop 1 ++ i.1.drop 1).length := by
  rw [numRounds, List.length_append, List.length_drop, two_mul]

open Classical in
private theorem rawAccepts : PolyRaw fun z : TravelingTournamentInstance × Table =>
    decide (Accepts z.1 z.2) := by
  have hw : PolyRaw fun z : TravelingTournamentInstance × Table => decide (WellFormed z.1) := by
    refine PolyRaw.congr (f := fun z => decide (2 ≤ z.1.1.length) &&
      (decide (z.1.1.length / 2 + z.1.1.length / 2 = z.1.1.length) &&
      (z.1.1.all (fun row => decide (row.length = z.1.1.length)) &&
      ((List.range z.1.1.length).all (fun a => decide (distance z.1 a a = 0)) &&
      ((List.range z.1.1.length).all (fun a => (List.range z.1.1.length).all fun b =>
        decide (distance z.1 a b = distance z.1 b a)) &&
      (List.range z.1.1.length).all fun a => (List.range z.1.1.length).all fun b =>
        (List.range z.1.1.length).all fun c =>
          decide (distance z.1 a c ≤ distance z.1 a b + distance z.1 b c)))))) (by fun_prop) ?_
    intro z
    have he : z.1.1.length / 2 + z.1.1.length / 2 = z.1.1.length ↔ Even z.1.1.length :=
      ⟨fun h => ⟨_, h.symm⟩, fun ⟨k, hk⟩ => by omega⟩
    rw [Bool.eq_iff_iff, decide_eq_true_iff, WellFormed]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, he]
  have hs : PolyRaw fun z : TravelingTournamentInstance × Table =>
      decide (IsDoubleRoundRobin (numTeams z.1) (opp z.2) (home z.2)) := by
    refine PolyRaw.congr (f := fun z =>
      ((List.range z.1.1.length).all fun t =>
        (List.range (z.1.1.drop 1 ++ z.1.1.drop 1).length).all fun r =>
          decide (opp z.2 t r < z.1.1.length) && (!decide (opp z.2 t r = t) &&
          (decide (opp z.2 (opp z.2 t r) r = t) &&
          decide (home z.2 (opp z.2 t r) r = !home z.2 t r)))) &&
      (List.range z.1.1.length).all fun a => (List.range z.1.1.length).all fun b =>
        decide (a = b) || decide (((List.range (z.1.1.drop 1 ++ z.1.1.drop 1).length).filter
          fun r => decide (opp z.2 a r = b) && home z.2 a r).length = 1))
      (by fun_prop) ?_
    intro z
    rw [Bool.eq_iff_iff, decide_eq_true_iff, IsDoubleRoundRobin, rounds_eq]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, List.mem_range, decide_eq_true_eq, or_iff_not_imp_left,
      Finset.card, Finset.filter, Finset.range, Multiset.range, Multiset.filter_coe,
      Multiset.coe_card, Bool.decide_and, Bool.decide_eq_true, ne_eq]
  have ht : PolyRaw fun z : TravelingTournamentInstance × Table =>
      totalTravel (distance z.1) (numTeams z.1) (opp z.2) (home z.2) := by
    simp only [totalTravel, rounds_eq, ← List.length_tail, ← List.drop_one, Finset.sum,
      Finset.range, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    fun_prop
  exact (hw.and_comp (hs.and_comp (ht.le (PolyRaw.snd_comp PolyRaw.fst)))).congr fun z => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Accepts]
    simp only [Bool.and_eq_true, decide_eq_true_eq]

/-! ### The certificate of a schedule -/

private def table (n : ℕ) (O : ℕ → ℕ → ℕ) (H : ℕ → ℕ → Bool) : Table :=
  (List.range n).map fun t => (List.range (numRounds n)).map fun r => (O t r, H t r)

private theorem table_entry {n t r : ℕ} (ht : t < n) (hr : r < numRounds n) (O : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → Bool) : opp (table n O H) t r = O t r ∧ home (table n O H) t r = H t r := by
  simp [opp, home, table, List.getD_eq_getElem?_getD, ht, hr]

private theorem accepts_table {i : TravelingTournamentInstance} (hw : WellFormed i)
    {O : ℕ → ℕ → ℕ} {H : ℕ → ℕ → Bool} (hg : IsDoubleRoundRobin (numTeams i) O H)
    (hu : totalTravel (distance i) (numTeams i) O H ≤ i.2) :
    Accepts i (table (numTeams i) O H) := by
  have hc := fun t ht r hr => table_entry (n := numTeams i) (t := t) (r := r) ht hr O H
  have hn : 0 < numRounds (numTeams i) := by have := hw.1; unfold numRounds; omega
  refine ⟨hw, ⟨fun t ht r hr => ?_, fun a ha b hb hne => ?_⟩, le_of_eq_of_le ?_ hu⟩
  · have hm := hg.1 t ht r hr
    simpa only [hc t ht r hr, hc _ hm.1 r hr] using hm
  · rw [← hg.2 a ha b hb hne]
    congr 1
    refine Finset.filter_congr fun r hr => ?_
    rw [(hc a ha r (Finset.mem_range.mp hr)).1, (hc a ha r (Finset.mem_range.mp hr)).2]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hv : ∀ r < numRounds (numTeams i), venue (opp (table (numTeams i) O H))
        (home (table (numTeams i) O H)) t r = venue O H t r := fun r hr => by
      simp only [venue, hc t (Finset.mem_range.mp ht) r hr]
    rw [hv 0 hn, hv _ (Nat.sub_lt hn one_pos)]
    congr 2
    refine Finset.sum_congr rfl fun r hr => ?_
    have := Finset.mem_range.mp hr
    rw [hv r (by omega), hv (r + 1) (by omega)]

-- The table has `n ≤ m` rows of at most `2 m` entries. An entry whose opponent is less than `n` has
-- an encoding of length at most `2 m + 2`.
private theorem length_table {n m : ℕ} (hn : n ≤ m) {O : ℕ → ℕ → ℕ} (H : ℕ → ℕ → Bool)
    (hO : ∀ t < n, ∀ r < numRounds n, O t r < n) :
    (bitEncode (table n O H)).length ≤ m * (2 * (2 * m * (2 * (2 * m + 2) + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le _ (2 * m * (2 * (2 * m + 2) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [table] using hn))
  intro row hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hrow
  refine (PolyRaw.length_encode_list_le _ (2 * m + 2) ?_).trans
    (Nat.mul_le_mul_right _ (by simp only [List.length_map, List.length_range, numRounds]; omega))
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  have h := hO t (List.mem_range.mp ht) r (List.mem_range.mp hr)
  have hs : (O t r).size ≤ O t r := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool]
  simp only [List.length_singleton]
  omega

/-- **UNCONSTRAINED TRAVELING TOURNAMENT PROBLEM belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unconstrainedTravelingTournament_mem_NP :
    unconstrainedTravelingTournamentDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      polyDecodable_nat)
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_bool)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_bool)))
    (P := fun i => WellFormed i ∧ UnconstrainedTravelingTournamentFeasible i) (fun x => ?_)
    rawAccepts (fun _ _ h => ?_)
    (.X * (2 * (2 * .X * (2 * (2 * .X + 2) + 1)) + 1)) fun i ⟨hw, O, H, hg, hu⟩ =>
      ⟨table (numTeams i) O H, decide_eq_true (accepts_table hw hg hu), ?_⟩
  · cases h : bitDecode (α := TravelingTournamentInstance) x <;>
      simp [unconstrainedTravelingTournamentDec, h]
  · obtain ⟨hw, hg, hu⟩ := of_decide_eq_true h
    exact ⟨hw, _, _, hg, hu⟩
  · simpa using length_table
      ((PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)) H
      fun t ht r hr => (hg.1 t ht r hr).1

end MetaMathlibExt.Complexity.NPComplete.UnconstrainedTravelingTournament
