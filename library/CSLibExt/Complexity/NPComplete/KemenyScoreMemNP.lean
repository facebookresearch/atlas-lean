/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KemenyScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# KEMENY SCORE belongs to NP

An instance `(m, votes, k)` has the candidates `0, …, m - 1`, the ballots `votes` and the bound
`k`. A certificate is a list `π` of numbers. An instance without ballots is a yes-instance, which
the check accepts with any certificate. Otherwise the check `check i π` asks that `π` and every
ballot be rankings of the candidates, and that the numbers of inversions between `π` and the ballots
add up to at most `k`.

* `check_sound`: an instance with a passing certificate is well formed and feasible.
* `polyRaw_check`: the check is polynomial-time on decoded instances and certificates. A list is
  compared with the ranking `0, …, m - 1` through its length, its entries and its repetitions
  (`perm_range_iff`), so that the candidates are never enumerated from `m`.
* `kemenyScore_mem_NP`: KEMENY SCORE belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`. A yes-instance has an accepted
  certificate whose encoding is no longer than that of the instance: the empty list if there are no
  ballots, and otherwise a ranking, which rearranges the entries of a ballot.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KemenyScore

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Algorithms.Lean.Online.ListUpdate (inv invSet)

/-- The check of a list `π` against an instance: there is no ballot, or `π` and every ballot are
rankings of the candidates and the numbers of inversions between `π` and the ballots add up to at
most the bound. -/
private def check (i : KemenyScoreInstance) (π : List ℕ) : Bool :=
  decide (i.2.1 = [] ∨ (∀ v ∈ π :: i.2.1, v.Perm (List.range i.1)) ∧
    (i.2.1.map fun v => inv v π).sum ≤ i.2.2)

/-- **Soundness.** An instance with a passing certificate is well formed and feasible. -/
private theorem check_sound {i : KemenyScoreInstance} {π : List ℕ} (h : check i π = true) :
    WellFormed i ∧ KemenyScoreFeasible i := by
  rcases of_decide_eq_true h with h | ⟨h, hk⟩
  · exact ⟨by simp [WellFormed, h], List.range i.1, .refl _, by simp [h]⟩
  · exact ⟨fun v hv => h v (.tail _ hv), π, h π (.head _), hk⟩

/-- A list is a rearrangement of `0, …, m - 1` exactly when it has `m` entries, all distinct and
below `m`. -/
private theorem perm_range_iff {l : List ℕ} {m : ℕ} :
    l.Perm (List.range m) ↔ l.length = m ∧ l.Nodup ∧ ∀ c ∈ l, c < m := by
  refine ⟨fun h => ⟨by simpa using h.length_eq, h.nodup_iff.mpr List.nodup_range, fun c hc =>
    List.mem_range.mp (h.subset hc)⟩, fun ⟨hl, hn, hm⟩ => ?_⟩
  exact (List.subperm_of_subset hn fun c hc => List.mem_range.mpr (hm c hc)).perm_of_length_le
    (by simp [hl])

/-- The number of inversions between `v` and `π` is the number of distinct pairs of entries of `v`
that `v` and `π` order differently. -/
private theorem inv_eq_length (v π : List ℕ) :
    inv v π = ((v.flatMap fun a => v.map fun b => (a, b)).filter fun p =>
      decide (v.idxOf p.1 < v.idxOf p.2 ∧ π.idxOf p.2 < π.idxOf p.1)).dedup.length := by
  rw [inv, ← List.card_toFinset]
  congr 1
  ext ⟨a, b⟩
  simp [invSet]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
/-- The check is polynomial-time on pairs of a decoded instance and a decoded certificate. -/
private theorem polyRaw_check :
    PolyRaw fun z : KemenyScoreInstance × List ℕ => check z.1 z.2 := by
  have h : PolyRaw fun z : KemenyScoreInstance × List ℕ => decide (z.1.2.1 = []) ||
      ((z.2 :: z.1.2.1).all (fun v => decide (v.length = z.1.1) && decide (v.dedup = v) &&
        v.all fun c => decide (c < z.1.1)) &&
      decide ((z.1.2.1.map fun v => ((v.flatMap fun a => v.map fun b => (a, b)).filter fun p =>
        decide (v.idxOf p.1 < v.idxOf p.2 ∧ z.2.idxOf p.2 < z.2.idxOf p.1)).dedup.length).sum ≤
          z.1.2.2)) := by
    fun_prop
  refine h.congr fun z => ?_
  rw [Bool.eq_iff_iff]
  simp [check, perm_range_iff, inv_eq_length, List.dedup_eq_self, and_assoc]

/-- **KEMENY SCORE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kemenyScore_mem_NP :
    kemenyScoreDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ KemenyScoreFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) Polynomial.X ?_
  · unfold kemenyScoreDec
    cases bitDecode (α := KemenyScoreInstance) x <;> simp
  · rintro i ⟨hw, π, hπ, hk⟩
    rw [Polynomial.eval_X]
    rcases hv : i.2.1 with _ | ⟨v, votes⟩
    · exact ⟨[], by simp [check, hv], Nat.zero_le _⟩
    · have hvi : v ∈ i.2.1 := by simp [hv]
      refine ⟨π, decide_eq_true (.inr ⟨List.forall_mem_cons.mpr ⟨hπ, hw⟩, hk⟩), ?_⟩
      have hp : (bitEncode π).length = (bitEncode v).length :=
        (((hπ.trans (hw v hvi).symm).map bitEncode).map delimit).flatten.length_eq
      exact hp.trans_le ((PolyRaw.length_encode_mem_le hvi).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))

end MetaMathlibExt.Complexity.NPComplete.KemenyScore
