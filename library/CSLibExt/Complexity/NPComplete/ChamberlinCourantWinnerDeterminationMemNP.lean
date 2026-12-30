/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP

A certificate is a list `rs` that gives each voter, in order, a candidate representing it. The
check `check i rs` asks that

* the instance is well formed: each vote lists `m` candidates, all below `m` and pairwise
  distinct, and `0 < k ≤ m`;
* `rs` has one entry for each voter, and every entry is below `m`;
* `rs` has at most `k` distinct entries;
* the positions of the representatives in the votes add up to at most `B`.

The representatives form a set of at most `k` candidates, which extends to a committee of exactly
`k` candidates because `k ≤ m`. The certificate has one candidate for each vote, so its encoding
has at most `N (2 N + 1)` bits for an instance whose encoding has `N` bits.

* `check_ofFn`: what the check says of the certificate of an assignment of numbers to the voters.
* `polyCheck`: the check is raw polynomial-time
  (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
* `chamberlinCourantWinnerDetermination_mem_NP`: CHAMBERLIN-COURANT WINNER DETERMINATION belongs
  to NP, by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- A vote over `m` candidates lists `m` candidates, all below `m` and pairwise distinct. -/
private def voteOk (m : ℕ) (v : List ℕ) : Bool :=
  decide (v.length = m) && v.all (fun c => decide (c < m)) && decide v.Nodup

/-- The check of a list `rs` of representatives against a decoded instance `(m, votes, k, B)`. -/
private def check (i : ChamberlinCourantWinnerDeterminationInstance) (rs : List ℕ) : Bool :=
  i.2.1.all (voteOk i.1) && decide (0 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) &&
    decide (rs.length = i.2.1.length) && rs.all (fun c => decide (c < i.1)) &&
    decide (rs.dedup.length ≤ i.2.2.1) &&
    decide (((i.2.1.zip rs).map fun q => q.1.idxOf q.2).sum ≤ i.2.2.2)

-- A vote of `m` distinct candidates, all below `m`, is a ranking of the `m` candidates.
private theorem voteOk_iff {m : ℕ} {v : List ℕ} : voteOk m v = true ↔ v.Perm (List.range m) := by
  simp only [voteOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hl, hlt⟩, hd⟩
    exact (hd.subperm fun c hc => List.mem_range.mpr (hlt c hc)).perm_of_length_le (by simp [hl])
  · intro hp
    exact ⟨⟨by simpa using hp.length_eq, fun c hc => List.mem_range.mp (hp.subset hc)⟩,
      hp.nodup_iff.mpr List.nodup_range⟩

/-- The certificate that lists the values of an assignment `r` of numbers to the voters passes the
check exactly when the instance is well formed, `r` takes at most `k` values, all below `m`, and
the positions of its values in the votes add up to at most `B`. -/
private theorem check_ofFn {m k B : ℕ} {votes : List (List ℕ)} (r : Fin votes.length → ℕ) :
    check (m, votes, k, B) (List.ofFn r) = true ↔ WellFormed (m, votes, k, B) ∧
      (∀ j, r j < m) ∧ (Finset.univ.image r).card ≤ k ∧
        ∑ j : Fin votes.length, votes[j].idxOf (r j) ≤ B := by
  have hs : ((votes.zip (List.ofFn r)).map fun q => q.1.idxOf q.2) =
      List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j) :=
    List.ext_getElem (by simp) (by simp)
  have hd : (List.ofFn r).dedup.length = (Finset.univ.image r).card := by
    rw [← List.card_toFinset]
    congr 1
    ext c
    simp
  simp only [check, hs, hd, List.sum_ofFn, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, voteOk_iff, List.forall_mem_ofFn_iff, WellFormed, and_assoc, true_and]

/-- **Soundness.** A passing certificate gives a well-formed instance with a committee of `k`
candidates and an assignment of total misrepresentation at most `B`. -/
private theorem check_sound {i : ChamberlinCourantWinnerDeterminationInstance} {rs : List ℕ}
    (h : check i rs = true) : WellFormed i ∧ ChamberlinCourantWinnerDeterminationFeasible i := by
  obtain ⟨m, votes, k, B⟩ := i
  have hlen : rs.length = votes.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  obtain ⟨r, rfl⟩ : ∃ r : Fin votes.length → ℕ, rs = List.ofFn r :=
    ⟨fun j => rs[j], List.ext_getElem (by simp [hlen]) (by simp)⟩
  obtain ⟨hw, hr, hk, hB⟩ := (check_ofFn r).mp h
  let r' : Fin votes.length → Fin m := fun j => ⟨r j, hr j⟩
  have hk' : (Finset.univ.image r').card ≤ k := by
    rwa [← Finset.card_map Fin.valEmbedding, Finset.map_eq_image, Finset.image_image]
  obtain ⟨W, hsW, hW⟩ := Finset.exists_superset_card_eq hk' (by simpa using hw.2.2)
  exact ⟨hw, W, hW, r', fun j => hsW (Finset.mem_image_of_mem r' (Finset.mem_univ j)), hB⟩

/-- **Completeness.** A well-formed instance with a committee of `k` candidates and an assignment
of total misrepresentation at most `B` has a passing certificate, which has at most `N (2 N + 1)`
bits when the instance has `N`. -/
private theorem check_complete {i : ChamberlinCourantWinnerDeterminationInstance}
    (hw : WellFormed i) (hf : ChamberlinCourantWinnerDeterminationFeasible i) :
    ∃ rs, check i rs = true ∧
      (bitEncode rs).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨m, votes, k, B⟩ := i
  obtain ⟨W, hW, r, hr, hB⟩ := hf
  refine ⟨List.ofFn fun j => (r j : ℕ), (check_ofFn _).mpr ⟨hw, fun j => (r j).2, ?_, hB⟩, ?_⟩
  · refine le_of_le_of_eq (Finset.card_le_card (t := W.map Fin.valEmbedding) fun c hc => ?_)
      ((Finset.card_map _).trans hW)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_map_of_mem _ (hr j)
  · refine (PolyRaw.length_encode_list_le _ (bitEncode (m, votes, k, B)).length
      fun c hc => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      exact (PolyRaw.length_encode_nat_mono (r j).2.le).trans
        (PolyRaw.length_encode_fst_le (m, votes, k, B))
    · rw [List.length_ofFn]
      exact (PolyRaw.length_le_encode_list votes).trans
        ((PolyRaw.length_encode_fst_le (votes, k, B)).trans
          (PolyRaw.length_encode_snd_le (m, votes, k, B)))

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw
    fun z : ChamberlinCourantWinnerDeterminationInstance × List ℕ => check z.1 z.2 := by
  have hz : PolyRaw fun z : ChamberlinCourantWinnerDeterminationInstance × List ℕ =>
      z.1.2.1.zip z.2 :=
    PolyRaw.comp (f := fun z : ChamberlinCourantWinnerDeterminationInstance × List ℕ =>
      (z.1.2.1, z.2)) (by fun_prop) PolyRaw.zip
  delta check voteOk
  simp only [← List.dedup_eq_self]
  fun_prop

/-- **CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP (Borda misrepresentation).** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chamberlinCourantWinnerDetermination_mem_NP :
    chamberlinCourantWinnerDeterminationDec ∈ Cslib.Complexity.NP := by
  have hl := polyCanonical_list polyCanonical_nat
  have hl' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ ChamberlinCourantWinnerDeterminationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hl)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hl')
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    hl hl' (fun x => ?_) polyCheck (fun _ _ => check_sound)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases hx : bitDecode (α := ChamberlinCourantWinnerDeterminationInstance) x <;>
      simp [chamberlinCourantWinnerDeterminationDec, hx]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination
