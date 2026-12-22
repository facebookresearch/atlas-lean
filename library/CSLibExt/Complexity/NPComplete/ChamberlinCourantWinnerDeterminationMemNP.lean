/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChamberlinCourantWinnerDeterminationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP

A certificate is a triple `(R, ps, s)`: a list `R` of candidates, a position `ps[j]` in the vote
of each voter `j`, and a slack `s`. The check `check i (R, ps, s)` asks that

* the instance is well formed: each vote lists `m` candidates, all below `m` and pairwise
  distinct, and `0 < k ≤ m`;
* `R` has at most `k` entries;
* for each voter `j`, `ps[j]` is a position of the vote of `j` and holds a candidate of `R`;
* the positions and the slack add up to the bound: `ps[0] + ⋯ + ps[n - 1] + s = B`.

The candidate at position `ps[j]` represents voter `j`. A vote lists distinct candidates, so the
position of that candidate in the vote is `ps[j]`, and the total misrepresentation is the sum of
the positions. The representatives form a set of at most `k` candidates, which extends to a
committee of exactly `k` candidates because `k ≤ m`. The certificate constructed for
completeness (`certificateOf`) lists only the distinct representatives used by the assignment.
There are at most as many as voters, and unused committee seats need not be encoded.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  committee of `k` candidates and an assignment of total misrepresentation at most `B`, and a
  well-formed instance with such a committee and assignment passes the certificate of the
  assignment, which has at most `3 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame-multiplicity check
  `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` for the distinct candidates of a
  vote and the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` for the sum
  (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `chamberlinCourantWinnerDetermination_mem_NP`: CHAMBERLIN-COURANT WINNER DETERMINATION belongs
  to NP.

## Implementation notes

The layout follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: a check on
decoded instances with its soundness and completeness, a raw check built from the loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, lemmas that read the raw check on decoded values
(`checkRaw_eq`, in the manner of its private `checkRaw_eq`), its polynomial time (`polyCheckRaw`,
after its private `polyCheckRaw`), and a certificate length bound (`length_certificateOf_le`, after
its private `length_certificateOf_le_of_decode`).
`verify`, `verify_of_decode`, `verify_of_decode_none_left`, `verify_of_decode_none_right`,
`polyVerify` and `size_decodeNat_le` are adapted from its private declarations of the same names,
and the proof of `chamberlinCourantWinnerDetermination_mem_NP` follows that of
`conjunctiveBooleanQuery_mem_NP` there.

The scan `normStep`, `normFinish` and the lemmas `scan_norm_aux` and `scan_norm` copy the private
`natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` of
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and `canon` runs that scan on every frame as its
private `canonRows` does on every entry of a table. `countCheck_encode` adapts the second half of
its private `canon_iff`; `sumOkRaw` and `sumOkRaw_eq` adapt its private `guard` and `guard_iff`;
`polyMask` is the mask scan of its private `polyGuard`, and the `countCheck` and sum steps of
`polyCheckRaw` follow its private `polyCount` and `polyGuard`. `frames_of_decode` takes the first
steps of the proof of `Cslib.Complexity.PolynomialEncoding.ListNatMachine.run_some`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Canonical payloads -/

-- A finite-state scan that copies a payload and appends `true` when its last bit is `false`. It
-- computes `Cslib.Complexity.FramedCNF.normalizeNat` (`scan_norm`), in a form that
-- `Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap` can run on every frame of a list.
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def normFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_norm_aux (p : List Bool) (q : Option Bool) :
    scan normStep normFinish q p = p ++ normFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_norm (p : List Bool) :
    scan normStep normFinish none p = FramedCNF.normalizeNat p := by
  rw [scan_norm_aux, FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [normFinish]
  | some b => cases b <;> simp [normFinish]

/-- The payload of every frame, normalized. -/
private def canon : List Bool → List Bool := frameMap normStep normFinish none

private theorem polyCanon : IsPolyTime canon := polyFrameMap _ _ _

-- On the frames `δ(p₁) ⋯ δ(pₙ)`, `canon` gives the canonical encoding of the list of the values
-- of `p₁, …, pₙ`.
private theorem canon_frames (bs : List (List Bool)) :
    canon (bs.map delimit).flatten = bitEncode (bs.map decodeNat) := by
  rw [canon, frameMap_frames, encode_decoded_nat_blocks]
  simp only [scan_norm]

-- A raw list of naturals is the sequence of the frames of its raw entries.
private theorem frames_of_decode {v : List Bool} {vl : List ℕ}
    (h : bitDecode (α := List ℕ) v = some vl) :
    ∃ bs : List (List Bool), v = (bs.map delimit).flatten ∧ vl = bs.map decodeNat := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, rfl⟩

private theorem canon_of_decode {v : List Bool} {vl : List ℕ}
    (h : bitDecode (α := List ℕ) v = some vl) : canon v = bitEncode vl := by
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode h
  exact canon_frames bs

-- On the canonical encoding of a list of naturals, the frame-multiplicity check with the counter
-- `[true, true]` says that no entry occurs twice.
private theorem countCheck_encode (vl : List ℕ) :
    FrameCount.countCheck false (bitEncode vl) [true, true] = decide vl.Nodup := by
  have he : bitEncode vl = ((vl.map encodeNat).map delimit).flatten := rfl
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [he, FrameCount.countCheck, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff,
    decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ vl.map encodeNat
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-! ### The check on decoded instances -/

/-- The certificate: a list of candidates, a position in each vote, and a slack. -/
private abbrev Certificate := List ℕ × List ℕ × ℕ

/-- A vote over `m` candidates lists `m` candidates, all below `m` and pairwise distinct. -/
private def voteOk (m : ℕ) (v : List ℕ) : Bool :=
  decide (v.length = m) && v.all (fun c => decide (c < m)) && decide v.Nodup

/-- Position `p` of the vote `v` exists and holds a candidate of `R`. -/
private def repOk (R v : List ℕ) (p : ℕ) : Bool :=
  decide (p < v.length) && R.any fun c => decide (c = v.getD p 0)

/-- The check of a certificate `(R, ps, s)` against a decoded instance `(m, votes, k, B)`. -/
private def check (i : ChamberlinCourantWinnerDeterminationInstance) (T : Certificate) : Bool :=
  i.2.1.all (voteOk i.1) && decide (0 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) &&
    decide (T.1.length ≤ i.2.2.1) &&
    (decide (i.2.1.length = T.2.1.length) && (i.2.1.zip T.2.1).all fun q => repOk T.1 q.1 q.2) &&
    decide (T.2.1.sum + T.2.2 = i.2.2.2)

-- A vote of `m` distinct candidates, all below `m`, is a ranking of the `m` candidates.
private theorem voteOk_iff {m : ℕ} {v : List ℕ} : voteOk m v = true ↔ v.Perm (List.range m) := by
  simp only [voteOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hl, hlt⟩, hd⟩
    exact (hd.subperm fun c hc => List.mem_range.mpr (hlt c hc)).perm_of_length_le (by simp [hl])
  · intro hp
    exact ⟨⟨by simpa using hp.length_eq, fun c hc => List.mem_range.mp (hp.subset hc)⟩,
      hp.nodup_iff.mpr List.nodup_range⟩

-- The sum of the entries of a list of naturals, indexed by `Fin n` for its length `n`.
private theorem sum_getD_eq {n : ℕ} {l : List ℕ} (hl : l.length = n) :
    ∑ j : Fin n, l.getD j 0 = l.sum := by
  subst hl
  rw [← Fin.sum_univ_getElem]
  exact Finset.sum_congr rfl fun j _ => List.getD_eq_getElem _ _ j.2

/-- **Soundness.** A passing certificate gives a well-formed instance with a committee of `k`
candidates and an assignment of total misrepresentation at most `B`. -/
private theorem check_sound {i : ChamberlinCourantWinnerDeterminationInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ ChamberlinCourantWinnerDeterminationFeasible i := by
  classical
  obtain ⟨m, votes, k, B⟩ := i
  obtain ⟨R, ps, s⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hv, hk0⟩, hkm⟩, hR⟩, hlen, hrep⟩, hsum⟩ := h
  have hperm : ∀ v ∈ votes, v.Perm (List.range m) := fun v hv' => voteOk_iff.mp (hv v hv')
  refine ⟨⟨hperm, hk0, hkm⟩, ?_⟩
  -- the position `ps[j]` of voter `j` and the candidate there
  have hrep' : ∀ j : Fin votes.length, ps.getD j 0 < votes[j].length ∧
      ∃ c ∈ R, c = votes[j].getD (ps.getD j 0) 0 := by
    intro j
    have hj : j.1 < ps.length := hlen ▸ j.2
    have hmem : (votes[j], ps.getD j 0) ∈ votes.zip ps := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.mem_iff_getElem.mpr ⟨j, by simp [← hlen], by simp⟩
    simpa [repOk] using hrep _ hmem
  have hc : ∀ j : Fin votes.length, votes[j].getD (ps.getD j 0) 0 < m := by
    intro j
    have hm : votes[j].getD (ps.getD j 0) 0 ∈ votes[j] := by
      rw [List.getD_eq_getElem _ _ (hrep' j).1]
      exact List.getElem_mem _
    exact List.mem_range.mp ((hperm _ (List.getElem_mem _)).subset hm)
  let r : Fin votes.length → Fin m := fun j => ⟨_, hc j⟩
  have hidx : ∀ j : Fin votes.length, votes[j].idxOf (r j : ℕ) = ps.getD j 0 := by
    intro j
    have hnd : votes[j].Nodup := (hperm _ (List.getElem_mem _)).nodup_iff.mpr List.nodup_range
    change votes[j].idxOf (votes[j].getD (ps.getD j 0) 0) = _
    rw [List.getD_eq_getElem _ _ (hrep' j).1]
    exact hnd.idxOf_getElem _ _
  -- the representatives form a set of at most `k` candidates
  have hcard : (Finset.univ.image r).card ≤ k := by
    have hsub : (Finset.univ.image r).map Fin.valEmbedding ⊆ R.toFinset := by
      intro c hc'
      simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply] at hc'
      obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hc'
      obtain ⟨c, hcR, hce⟩ := (hrep' j).2
      rw [List.mem_toFinset]
      change votes[j].getD (ps.getD j 0) 0 ∈ R
      rwa [← hce]
    calc (Finset.univ.image r).card = ((Finset.univ.image r).map Fin.valEmbedding).card :=
          (Finset.card_map _).symm
      _ ≤ R.toFinset.card := Finset.card_le_card hsub
      _ ≤ R.length := List.toFinset_card_le R
      _ ≤ k := hR
  obtain ⟨W, hsW, hW⟩ := Finset.exists_superset_card_eq hcard (by simpa using hkm)
  refine ⟨W, hW, r, fun j => hsW (Finset.mem_image_of_mem r (Finset.mem_univ j)), ?_⟩
  change ∑ j : Fin votes.length, votes[j].idxOf (r j : ℕ) ≤ B
  calc ∑ j : Fin votes.length, votes[j].idxOf (r j : ℕ) = ∑ j : Fin votes.length, ps.getD j 0 :=
        Finset.sum_congr rfl fun j _ => hidx j
    _ = ps.sum := sum_getD_eq hlen.symm
    _ ≤ B := by omega

/-- The certificate of an assignment `r` of candidates to the voters: the candidates it uses, the
position of each voter's candidate in its vote, and the slack. -/
private def certificateOf (votes : List (List ℕ)) (B : ℕ) (r : Fin votes.length → ℕ) :
    Certificate :=
  ((List.ofFn r).dedup, List.ofFn (fun j => votes[j].idxOf (r j)),
    B - (List.ofFn fun j => votes[j].idxOf (r j)).sum)

/-- **Completeness.** A well-formed instance with a committee of `k` candidates and an assignment
of total misrepresentation at most `B` passes the certificate of the assignment. -/
private theorem check_complete {m k B : ℕ} {votes : List (List ℕ)}
    (hw : WellFormed (m, votes, k, B)) {W : Finset (Fin m)} (hW : W.card = k)
    {r : Fin votes.length → Fin m} (hr : ∀ j, r j ∈ W)
    (hB : ∑ j : Fin votes.length, votes[j].idxOf (r j : ℕ) ≤ B) :
    check (m, votes, k, B) (certificateOf votes B fun j => r j) = true := by
  classical
  obtain ⟨hperm, hk0, hkm⟩ := hw
  have hmem : ∀ j : Fin votes.length, (r j : ℕ) ∈ votes[j] := fun j =>
    (hperm _ (List.getElem_mem _)).mem_iff.mpr (List.mem_range.mpr (r j).2)
  have hsum : (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)).sum ≤ B := by
    rwa [List.sum_ofFn]
  -- the candidates used are at most the `k` members of the committee
  have hR : (List.ofFn fun j => (r j : ℕ)).dedup.length ≤ k := by
    have hsub : (List.ofFn fun j => (r j : ℕ)).dedup.toFinset ⊆ W.map Fin.valEmbedding := by
      intro c hc
      rw [List.mem_toFinset, List.mem_dedup, List.mem_ofFn] at hc
      obtain ⟨j, rfl⟩ := hc
      exact Finset.mem_map_of_mem _ (hr j)
    calc (List.ofFn fun j => (r j : ℕ)).dedup.length
        = (List.ofFn fun j => (r j : ℕ)).dedup.toFinset.card :=
          (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
      _ ≤ (W.map Fin.valEmbedding).card := Finset.card_le_card hsub
      _ = k := by rw [Finset.card_map, hW]
  -- each voter's position holds its representative, which is one of the candidates used
  have hrep : ∀ q ∈ votes.zip (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)),
      repOk (List.ofFn fun j => (r j : ℕ)).dedup q.1 q.2 = true := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hq
    have hn' : n < votes.length := by simpa using hn
    have hq' : (votes.zip (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)))[n] =
        (votes[(⟨n, hn'⟩ : Fin votes.length)], votes[(⟨n, hn'⟩ : Fin votes.length)].idxOf
          (r ⟨n, hn'⟩ : ℕ)) := by
      simp
    rw [hq']
    simp only [repOk, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    have hlt := List.idxOf_lt_length_iff.mpr (hmem ⟨n, hn'⟩)
    refine ⟨hlt, r ⟨n, hn'⟩, List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨⟨n, hn'⟩, rfl⟩), ?_⟩
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
  have e₁ : votes.all (voteOk m) = true :=
    List.all_eq_true.mpr fun v hv => voteOk_iff.mpr (hperm v hv)
  have e₂ : (votes.zip (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ))).all
      (fun q => repOk (List.ofFn fun j => (r j : ℕ)).dedup q.1 q.2) = true :=
    List.all_eq_true.mpr hrep
  have e₃ : (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)).sum +
      (B - (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)).sum) = B := by
    omega
  have e₄ : 0 < k := hk0
  have e₅ : k ≤ m := hkm
  simp only [check, certificateOf, e₁, e₂, e₃, e₄, e₅, hR, List.length_ofFn, decide_true,
    Bool.and_self]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← FramedCNF.normalizeNat_eq_encode_decode]
  exact FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, the certificate
of an assignment has at most `3 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {m k B : ℕ} {votes : List (List ℕ)}
    (hx : bitDecode x = some (m, votes, k, B)) (hw : WellFormed (m, votes, k, B))
    (r : Fin votes.length → Fin m) :
    (bitEncode (certificateOf votes B fun j => r j)).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨Mp, x₁, rfl, hMp, hx₁⟩ := decoded_pair_parts hx
  obtain ⟨Vp, x₂, rfl, hVp, hx₂⟩ := decoded_pair_parts hx₁
  obtain ⟨Kp, Bp, rfl, -, hBp⟩ := decoded_pair_parts hx₂
  have em : decodeNat Mp = m := Option.some.inj hMp
  have eB : decodeNat Bp = B := Option.some.inj hBp
  have hn : votes.length ≤ Vp.length := decoded_list_length_le hVp
  have hsm : m.size ≤ Mp.length + 1 := em ▸ size_decodeNat_le Mp
  have hsB : B.size ≤ Bp.length + 1 := eB ▸ size_decodeNat_le Bp
  have hRl : (List.ofFn fun j => (r j : ℕ)).dedup.length ≤ votes.length :=
    (List.dedup_sublist _).length_le.trans (by simp)
  have hR := list_nat_encode_length_le (List.ofFn fun j => (r j : ℕ)).dedup m.size
    fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_dedup.mp hc)
      exact Nat.size_le_size (r j).2.le
  have hP := list_nat_encode_length_le
    (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)) m.size fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      have hlen : votes[j].length = m := by
        simpa using (hw.1 _ (List.getElem_mem _)).length_eq
      exact Nat.size_le_size (List.idxOf_le_length.trans hlen.le)
  have hS : (B - (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ)).sum).size ≤
      B.size := Nat.size_le_size (Nat.sub_le _ _)
  change (delimit (bitEncode (List.ofFn fun j => (r j : ℕ)).dedup) ++
    (delimit (bitEncode (List.ofFn fun j : Fin votes.length => votes[j].idxOf (r j : ℕ))) ++
      encodeNat (B - (List.ofFn fun j : Fin votes.length =>
        votes[j].idxOf (r j : ℕ)).sum))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    List.length_ofFn] at hR hP ⊢
  have h₁ : (List.ofFn fun j => (r j : ℕ)).dedup.length * (2 * m.size + 1) ≤
      Vp.length * (2 * Mp.length + 3) := Nat.mul_le_mul (hRl.trans hn) (by omega)
  have h₂ : votes.length * (2 * m.size + 1) ≤ Vp.length * (2 * Mp.length + 3) :=
    Nat.mul_le_mul hn (by omega)
  have h₃ : 2 * (Vp.length * (2 * Mp.length + 3)) ≤
      (2 * Mp.length + 1 + (2 * Vp.length + 1 + (2 * Kp.length + 1 + Bp.length))) *
        (2 * Mp.length + 1 + (2 * Vp.length + 1 + (2 * Kp.length + 1 + Bp.length))) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hBX : Bp.length ≤
      2 * Mp.length + 1 + (2 * Vp.length + 1 + (2 * Kp.length + 1 + Bp.length)) := by
    omega
  generalize 2 * Mp.length + 1 + (2 * Vp.length + 1 + (2 * Kp.length + 1 + Bp.length)) = X
    at h₃ hBX ⊢
  have hsq : (X + 1) ^ 2 = X * X + 2 * X + 1 := by ring
  omega

/-! ### The check on raw bit strings -/

/-- A vote `v` over `m` candidates, read on `delimit M ++ v`, where `M` writes `m`. -/
private def voteOkRaw (M v : List Bool) : Bool :=
  frameCountEq M v && allF (fun N e => decide (decodeNat e < decodeNat N)) M v &&
    FrameCount.countCheck false (canon v) [true, true]

/-- Position `p` of the vote `v` holds a candidate of `R`, read on `delimit R ++ delimit v ++ p`. -/
private def repOkRaw (R v p : List Bool) : Bool :=
  frameLt p v && anyF (fun t e => decide (decodeNat e = decodeNat t)) (frameAt p v) R

/-- The positions `P` and the slack `S` add up to the bound `Bp`: the SUBSET-SUM verifier on the
canonical instance whose numbers are the positions and the slack and whose target is the bound,
with every number chosen. -/
private def sumOkRaw (Bp P S : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (canon (delimit Bp ++ (P ++ delimit S))) (P.map (fun _ => true) ++ [true])

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF voteOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(firstFrame (afterFrame (afterFrame x))).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
    !frameLt (firstFrame (afterFrame (afterFrame x))) (firstFrame w) &&
    all2 repOkRaw (firstFrame w) (firstFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    sumOkRaw (afterFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w))
      (afterFrame (afterFrame w))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ChamberlinCourantWinnerDeterminationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem voteOkRaw_eq (M v : List Bool) {vl : List ℕ}
    (hv : bitDecode (α := List ℕ) v = some vl) : voteOkRaw M v = voteOk (decodeNat M) vl := by
  rw [voteOkRaw, voteOk, frameCountEq_decode hv, canon_of_decode hv, countCheck_encode,
    allF_decode hv (Q := fun c => decide (c < decodeNat M))
      fun e c he => by rw [show decodeNat e = c from Option.some.inj he]]

private theorem repOkRaw_eq (R v p : List Bool) {Rl vl : List ℕ} {pl : ℕ}
    (hR : bitDecode (α := List ℕ) R = some Rl) (hv : bitDecode (α := List ℕ) v = some vl)
    (hp : bitDecode (α := ℕ) p = some pl) : repOkRaw R v p = repOk Rl vl pl := by
  have ep : decodeNat p = pl := Option.some.inj hp
  rw [repOkRaw, repOk, frameLt_decode hv, ep]
  by_cases hlt : pl < vl.length
  · have hc : decodeNat (frameAt p v) = vl.getD pl 0 := by
      have hlt' : decodeNat p < vl.length := ep ▸ hlt
      rw [← ep, List.getD_eq_getElem _ _ hlt']
      exact Option.some.inj (frameAt_decode hv hlt')
    rw [anyF_decode hR (Q := fun c => decide (c = vl.getD pl 0))
      fun e c he => by rw [show decodeNat e = c from Option.some.inj he, hc]]
  · simp [hlt]

private theorem sumOkRaw_eq (Bp P S : List Bool) {ps : List ℕ}
    (hP : bitDecode (α := List ℕ) P = some ps) :
    sumOkRaw Bp P S = decide (ps.sum + decodeNat S = decodeNat Bp) := by
  have hlen := decoded_list_length_le hP
  obtain ⟨bs, rfl, rfl⟩ := frames_of_decode hP
  have he : canon (delimit Bp ++ ((bs.map delimit).flatten ++ delimit S)) =
      Karp.encodeSS (bs.map decodeNat ++ [decodeNat S]) (decodeNat Bp) := by
    have hf : delimit Bp ++ ((bs.map delimit).flatten ++ delimit S) =
        ((Bp :: (bs ++ [S])).map delimit).flatten := by
      simp
    have hb (l : List ℕ) : bitEncode l = l.flatMap fun a => delimit (encodeNat a) := by
      change ((l.map bitEncode).map delimit).flatten = _
      rw [List.map_map]
      rfl
    rw [hf, canon_frames, List.map_cons, List.map_append, List.map_singleton, hb,
      List.flatMap_cons]
    rfl
  have hm : (bs.map delimit).flatten.map (fun _ => true) ++ [true] =
      List.replicate ((bs.map delimit).flatten.length + 1) true := by
    rw [List.map_const', List.replicate_succ']
  rw [sumOkRaw, he, hm, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode,
    SSVerifierSum.pick_all _ _ (by rw [List.length_append, List.length_singleton]; omega),
    decide_eq_true_iff, List.sum_append, List.sum_singleton]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ChamberlinCourantWinnerDeterminationInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨m, votes, k, B⟩ := i
  obtain ⟨R, ps, s⟩ := T
  obtain ⟨hM, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hV, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hB⟩ := decode_pair_fields hx₂
  obtain ⟨hR, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hP, hS⟩ := decode_pair_fields hw₁
  have em : decodeNat (firstFrame x) = m := Option.some.inj hM
  have ek : decodeNat (firstFrame (afterFrame (afterFrame x))) = k := Option.some.inj hK
  have eB : decodeNat (afterFrame (afterFrame (afterFrame x))) = B := Option.some.inj hB
  have es : decodeNat (afterFrame (afterFrame w)) = s := Option.some.inj hS
  have hk0 : (!(firstFrame (afterFrame (afterFrame x))).isEmpty) = decide (0 < k) := by
    have h : 0 < k ↔ firstFrame (afterFrame (afterFrame x)) ≠ [] := by
      rw [← ek, Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h]
    cases firstFrame (afterFrame (afterFrame x)) <;> simp
  simp only [checkRaw, check]
  rw [allF_decode hV fun v vl hv => voteOkRaw_eq _ v hv, em, hk0, frameLt_decode hR, ek,
    all2_decode hV hP fun v p vl pl hv hp => repOkRaw_eq _ v p hR hv hp,
    sumOkRaw_eq _ _ _ hP, eB, es]
  simp only [← decide_not, Nat.not_lt]

private theorem verify_of_decode {x w : List Bool}
    {i : ChamberlinCourantWinnerDeterminationInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := ChamberlinCourantWinnerDeterminationInstance) x = none)
    (w : List Bool) : verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyMask : IsPolyTime fun s : List Bool => s.map (fun _ => true) ++ [true] := by
  have he : scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => [true]) () =
      fun s : List Bool => s.map (fun _ => true) ++ [true] := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih => simp [scan, ih]
  rw [← he]
  exact polyScan _ _ _

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hCount : IsPolyTime fun s =>
      FrameCount.countCheck false (canon (afterFrame s)) [true, true] :=
    (polyPair (hA.comp polyCanon) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  have hVote : IsPolyTime fun s => voteOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameCountEq hF hA)
      (polyAllF (P := fun N e => decide (decodeNat e < decodeNat N)) (polyNatLt hA hF) hF hA))
      hCount
  have hRep : IsPolyTime fun s => repOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt (hA.comp hA) (hA.comp hF))
      (polyAnyF (P := fun t e => decide (decodeNat e = decodeNat t)) (polyNatEq hA hF)
        (polyFrameAt (hA.comp hA) (hA.comp hF)) hF)
  have hM := hX.comp hF
  have hV := (hX.comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hF
  have hBp := ((hX.comp hA).comp hA).comp hA
  have hR := hW.comp hF
  have hP := (hW.comp hA).comp hF
  have hS := (hW.comp hA).comp hA
  have hSum : IsPolyTime fun s => sumOkRaw (afterFrame (afterFrame (afterFrame (X s))))
      (firstFrame (afterFrame (W s))) (afterFrame (afterFrame (W s))) :=
    (polyPair ((polyPack hBp (polyAppend hP (hS.comp polyDelimit))).comp polyCanon)
      (hP.comp polyMask)).comp Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hVote hM hV) (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (polyNatLt hM hK))) (polyNotB (polyFrameLt hK hR)))
    (polyAll2 hRep hR hV hP)) hSum

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable ChamberlinCourantWinnerDeterminationInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **CHAMBERLIN-COURANT WINNER DETERMINATION belongs to NP (Borda misrepresentation).** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chamberlinCourantWinnerDetermination_mem_NP :
    chamberlinCourantWinnerDeterminationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ChamberlinCourantWinnerDeterminationInstance) x with
  | none =>
    simp [chamberlinCourantWinnerDeterminationDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨m, votes, k, B⟩ := i
    simp only [chamberlinCourantWinnerDeterminationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, W, hW, r, hr, hB⟩
      refine ⟨bitEncode (certificateOf votes B fun j => r j), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw r
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hW hr hB
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ChamberlinCourantWinnerDetermination
