/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Two parallel machines with a single server, equal setups, makespan, belongs to NP

This module proves `singleServerTwoMachinesEqualSetupMakespan_mem_NP`. Two intervals `[a, b)` and
`[c, d)` of natural numbers are disjoint exactly when one ends before the other starts or one of
them is empty, that is, when `min b d ≤ max a c` (`sepOk_iff`). So a schedule is checked with
comparisons alone once the ends of the intervals are known.

A certificate for an instance `(s, P, K)` lists, for each job `j`, a row and a tag:

* the row is the machine of `j` (`true` for the machine `1`), the start `t` of its setup, the end
  `e` of its setup and its completion time `C`;
* the tags are lists of Booleans, pairwise different, so that two rows belong to the same job
  exactly when their tags are equal.

The check `check` asks that `e = t + s`, `C = e + p_j` and `C ≤ K` for every job, that the setups
of any two jobs with different tags are disjoint, and that so are the intervals `[t, C)` of any
two such jobs on the same machine (`check_sound`). The rows and tags of a schedule pass
(`check_complete`); the tag of the job `j` is `j` copies of `true`.

`checkRaw` reads the check on the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`: a lockstep loop over the rows and the processing
times, and a loop over the pairs of rows and tags inside a loop over them. A sum is checked by
comparing the canonical encoding of the sum of two raw numbers (`polyEncodeAdd`, of the module
`CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic`) with the claimed
value (FrameLoop's `polyNatEq`), and comparisons use FrameLoop's `polyNatLt`. A raw list of lists
of Booleans that decodes is the canonical encoding of its value, so the frame-multiplicity test
`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` decides that two tags are equal and
that the tags are pairwise different.

The helpers copied or adapted from other modules say so where they are declared. `verify` and
`polyVerify` are adapted from the verifier layer of `ConjunctiveBooleanQueryMemNP`, which
`BanksWinnerMemNP` shares: `verify` stands with `length_encode_list_le`, a copy of the lemma of the
same name of `EdgeMatchingPuzzle`, in the section of adapted helpers, and `polyVerify` follows the
proof that the raw check is polynomial-time. The proof of `eq_bitEncode_of_bitDecode_list` follows
the private `canonical_list` of `HornCoreMemNP`, and `countCheck_tags` applies it as that module's
`canonical_rows` does; the counting argument of `countCheck_tags` is adapted from the private
`countCheck_canon` of `BanksWinnerMemNP`. The other helpers are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (polyPair polyDelimit unframeBits polyBlocks unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Disjoint intervals -/

-- `[a, b)` and `[c, d)` are disjoint: one of them is empty or one ends before the other starts.
private def sepOk (a b c d : ℕ) : Bool :=
  decide (b ≤ a) || decide (b ≤ c) || decide (d ≤ a) || decide (d ≤ c)

private theorem sepOk_iff (a b c d : ℕ) :
    sepOk a b c d = true ↔ Disjoint (Finset.Ico a b) (Finset.Ico c d) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico, min_le_iff,
    le_max_iff, le_max_iff]
  simp only [sepOk, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-! ### The certificate -/

-- The row of a job: its machine (`true` for the machine `1`), the start `t` of its setup, the end
-- `e` of its setup and its completion time `C`.
private abbrev Row := Bool × ℕ × ℕ × ℕ

/-! ### The check on decoded instances -/

-- The row `r` of a job with processing time `p`: its setup ends `s` after it starts, the job
-- completes `p` after its setup ends, and by `K`.
private def jobOk (s K : ℕ) (r : Row) (p : ℕ) : Bool :=
  decide (r.2.1 + s = r.2.2.1) && decide (r.2.2.1 + p = r.2.2.2) && decide (r.2.2.2 ≤ K)

-- The rows of two different jobs: their setups are disjoint, and on the same machine so are the
-- intervals from the start of the setup to the completion.
private def pairOk (r r' : Row) : Bool :=
  sepOk r.2.1 r.2.2.1 r'.2.1 r'.2.2.1 && (r.1 != r'.1 || sepOk r.2.1 r.2.2.2 r'.2.1 r'.2.2.2)

-- The check of a certificate `(R, U)`, a row and a tag for each job, against a decoded instance
-- `(s, P, K)`.
private def check (i : SingleServerTwoMachinesEqualSetupMakespanInstance)
    (T : List Row × List (List Bool)) : Bool :=
  (decide (T.1.length = i.2.1.length) && (T.1.zip i.2.1).all fun q => jobOk i.1 i.2.2 q.1 q.2) &&
    (decide (T.1.length = T.2.length) && (T.1.zip T.2).all fun q =>
      decide (T.1.length = T.2.length) && (T.1.zip T.2).all fun q' =>
        q.2 == q'.2 || pairOk q.1 q'.1) &&
    decide T.2.Nodup

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a single-server schedule on two machines that
completes every job by `K`. -/
private theorem check_sound {i : SingleServerTwoMachinesEqualSetupMakespanInstance}
    {T : List Row × List (List Bool)} (h : check i T = true) :
    SingleServerTwoMachinesEqualSetupMakespanFeasible i := by
  obtain ⟨s, P, K⟩ := i
  obtain ⟨R, U⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hRP, hjobs⟩, hRU, hpairs⟩, hU⟩ := h
  have hmem : ∀ {α β : Type} {l : List α} {l' : List β} (j : ℕ) (hj : j < l.length)
      (hj' : j < l'.length), (l[j], l'[j]) ∈ l.zip l' :=
    fun j hj hj' => List.mem_iff_getElem.2 ⟨j, by simp [hj, hj'], by simp⟩
  have hR : ∀ j : Fin P.length, (j : ℕ) < R.length := fun j => by rw [hRP]; exact j.2
  have hUl : ∀ j : Fin P.length, (j : ℕ) < U.length := fun j => by rw [← hRU]; exact hR j
  have hjob : ∀ j : Fin P.length, jobOk s K (R[(j : ℕ)]'(hR j)) P[(j : ℕ)] = true := fun j =>
    hjobs _ (hmem j (hR j) j.2)
  have hpair : ∀ j k : Fin P.length, j ≠ k →
      pairOk (R[(j : ℕ)]'(hR j)) (R[(k : ℕ)]'(hR k)) = true := by
    intro j k hjk
    have h₁ := (hpairs _ (hmem j (hR j) (hUl j))).2 _ (hmem k (hR k) (hUl k))
    have hne : (U[(j : ℕ)]'(hUl j) == U[(k : ℕ)]'(hUl k)) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun he => hjk (Fin.ext ((List.Nodup.getElem_inj_iff hU).1 he))
    simpa [hne] using h₁
  have hjob' : ∀ j : Fin P.length, (R[(j : ℕ)]'(hR j)).2.2.1 = (R[(j : ℕ)]'(hR j)).2.1 + s ∧
      (R[(j : ℕ)]'(hR j)).2.2.2 = (R[(j : ℕ)]'(hR j)).2.1 + s + P.get j ∧
      (R[(j : ℕ)]'(hR j)).2.2.2 ≤ K := by
    intro j
    have := hjob j
    simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1.1.symm, ?_, this.2⟩
    rw [← this.1.2, ← this.1.1, List.get_eq_getElem]
  refine ⟨fun j => if (R[(j : ℕ)]'(hR j)).1 then 1 else 0, fun j => (R[(j : ℕ)]'(hR j)).2.1,
    ⟨fun j k hjk => ?_, fun j k hjk hμ => ?_⟩, fun j => ?_⟩
  · have hp := hpair j k hjk
    simp only [pairOk, Bool.and_eq_true] at hp
    rw [← (hjob' j).1, ← (hjob' k).1]
    exact (sepOk_iff _ _ _ _).1 hp.1
  · have hp := hpair j k hjk
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hp
    have hb : (R[(j : ℕ)]'(hR j)).1 = (R[(k : ℕ)]'(hR k)).1 := by
      dsimp only at hμ
      cases hj : (R[(j : ℕ)]'(hR j)).1 <;> cases hk : (R[(k : ℕ)]'(hR k)).1 <;>
        simp_all
    rw [← (hjob' j).2.1, ← (hjob' k).2.1]
    exact (sepOk_iff _ _ _ _).1 (hp.2.resolve_left (not_not.2 hb))
  · rw [← (hjob' j).2.1]
    exact (hjob' j).2.2

/-! ### Completeness -/

-- The certificate of a schedule `(μ, t)` with setup time `s` and processing times `p`: the tag of
-- the job `j` is `j` copies of `true`.
private def certOf {n : ℕ} (s : ℕ) (p : Fin n → ℕ) (μ : Fin n → Fin 2) (t : Fin n → ℕ) :
    List Row × List (List Bool) :=
  (List.ofFn fun j => (decide (μ j = 1), t j, t j + s, t j + s + p j),
    List.ofFn fun j : Fin n => List.replicate j true)

/-- **Completeness.** The certificate of a single-server schedule on two machines that completes
every job by `K` passes. -/
private theorem check_complete {s K : ℕ} {P : List ℕ} {μ : Fin P.length → Fin 2}
    {t : Fin P.length → ℕ} (hs : IsSingleServerSchedule (fun _ => s) P.get μ t)
    (hK : ∀ j, t j + s + P.get j ≤ K) : check (s, P, K) (certOf s P.get μ t) = true := by
  obtain ⟨hserver, hmachine⟩ := hs
  have hjobs : ((certOf s P.get μ t).1.zip P).all (fun q => jobOk s K q.1 q.2) = true := by
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [certOf, List.length_zip, List.length_ofFn, min_self] at hm
    have := hK ⟨m, hm⟩
    simp only [certOf, List.getElem_zip, List.getElem_ofFn, List.get_eq_getElem] at this ⊢
    simp [jobOk, this]
  have hpairs : ((certOf s P.get μ t).1.zip (certOf s P.get μ t).2).all (fun q =>
      ((certOf s P.get μ t).1.zip (certOf s P.get μ t).2).all fun q' =>
        q.2 == q'.2 || pairOk q.1 q'.1) = true := by
    rw [List.all_eq_true]
    intro q hq
    rw [List.all_eq_true]
    intro q' hq'
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.1 hq'
    simp only [certOf, List.length_zip, List.length_ofFn, min_self] at hm hm'
    simp only [certOf, List.getElem_zip, List.getElem_ofFn]
    by_cases hmm : m = m'
    · subst hmm
      simp
    · have hne : (⟨m, hm⟩ : Fin P.length) ≠ ⟨m', hm'⟩ := fun h => hmm (Fin.mk.inj h)
      have h₁ := (sepOk_iff _ _ _ _).2 (hserver _ _ hne)
      have h₂ : (decide (μ ⟨m, hm⟩ = 1) != decide (μ ⟨m', hm'⟩ = 1) ||
          sepOk (t ⟨m, hm⟩) (t ⟨m, hm⟩ + s + P.get ⟨m, hm⟩) (t ⟨m', hm'⟩)
            (t ⟨m', hm'⟩ + s + P.get ⟨m', hm'⟩)) = true := by
        by_cases hμ : μ ⟨m, hm⟩ = μ ⟨m', hm'⟩
        · rw [(sepOk_iff _ _ _ _).2 (hmachine _ _ hne hμ), Bool.or_true]
        · have hb : decide (μ ⟨m, hm⟩ = 1) ≠ decide (μ ⟨m', hm'⟩ = 1) := by
            intro hb
            apply hμ
            have h0 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
            rcases h0 (μ ⟨m, hm⟩) with ha | ha <;> rcases h0 (μ ⟨m', hm'⟩) with hc | hc <;>
              simp_all
          simp [hb]
      simp only [pairOk, h₁, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
      right
      simpa [List.get_eq_getElem] using h₂
  have hnodup : (certOf s P.get μ t).2.Nodup := by
    simp only [certOf]
    refine List.nodup_ofFn.2 fun a b hab => Fin.ext ?_
    simpa using congrArg List.length hab
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by simp [certOf], hjobs⟩, by simp [certOf], ?_⟩, hnodup⟩
  rw [List.all_eq_true] at hpairs ⊢
  intro q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by simp [certOf], hpairs q hq⟩

/-! ### The check on raw bit strings

A raw row `r = δ([μ]) δ(t) δ(e) C` has its machine bit in `(firstFrame r).headD false`, the start
`t` of its setup in `firstFrame (afterFrame r)`, the end `e` in
`firstFrame (afterFrame (afterFrame r))` and the completion `C` in
`afterFrame (afterFrame (afterFrame r))`. -/

-- The row `r` of a job with the raw processing time `p`, read on `δ(c) δ(r) p` with the context
-- `c = δ(s) K`.
private def jobRaw (c r p : List Bool) : Bool :=
  let t := decodeNat (firstFrame (afterFrame r))
  let e := decodeNat (firstFrame (afterFrame (afterFrame r)))
  let C := decodeNat (afterFrame (afterFrame (afterFrame r)))
  decide (t + decodeNat (firstFrame c) = e ∧ e + decodeNat p = C ∧ C ≤ decodeNat (afterFrame c))

-- `[a, b)` and `[c, d)` are disjoint, on raw numbers.
private def sepRaw (a b c d : List Bool) : Bool :=
  !decide (decodeNat a < decodeNat b) || !decide (decodeNat c < decodeNat b) ||
    !decide (decodeNat a < decodeNat d) || !decide (decodeNat c < decodeNat d)

-- The raw rows `r` and `r'` of two different jobs.
private def pairRaw (r r' : List Bool) : Bool :=
  sepRaw (firstFrame (afterFrame r)) (firstFrame (afterFrame (afterFrame r)))
      (firstFrame (afterFrame r')) (firstFrame (afterFrame (afterFrame r'))) &&
    ((firstFrame r).headD false != (firstFrame r').headD false ||
      sepRaw (firstFrame (afterFrame r)) (afterFrame (afterFrame (afterFrame r)))
        (firstFrame (afterFrame r')) (afterFrame (afterFrame (afterFrame r'))))

-- The raw row `r'` with the raw tag `u'`, against the row and tag of the context `c = δ(r) u`,
-- read on `δ(c) δ(r') u'`: the tags are equal, or the rows pass `pairRaw`.
private def innerRaw (c r' u' : List Bool) : Bool :=
  countCheck true (delimit (afterFrame c) ++ delimit u') [true, true] || pairRaw (firstFrame c) r'

-- The check on a raw instance `x = δ(s) δ(P) K` and a raw certificate `w = δ(R) U`: every row
-- passes `jobRaw` with its processing time; every row `r` with its tag `u`, read on `δ(c) δ(r) u`
-- with the context `c = δ(R) U`, passes `innerRaw` against all rows and tags; and no tag repeats.
private def checkRaw (x w : List Bool) : Bool :=
  all2 jobRaw (delimit (firstFrame x) ++ afterFrame (afterFrame x)) (firstFrame w)
      (firstFrame (afterFrame x)) &&
    all2 (fun c r u => all2 innerRaw (delimit r ++ u) (firstFrame c) (afterFrame c))
      (delimit (firstFrame w) ++ afterFrame w) (firstFrame w) (afterFrame w) &&
    countCheck false (afterFrame w) [true, true]

/-! ### The raw check reads the decoded instance -/

-- A raw list that decodes is the canonical encoding of its value when every raw entry that
-- decodes is. (The proof follows the private `canonical_list` of
-- `CSLibExt.Complexity.NPComplete.HornCoreMemNP`.)
private theorem eq_bitEncode_of_bitDecode_list {α : Type} [BitstringEncoding α]
    (hα : ∀ (p : List Bool) (a : α), bitDecode p = some a → p = bitEncode a) {r : List Bool}
    {as : List α} (h : bitDecode r = some as) : r = bitEncode as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  have hmap : ps = as.map bitEncode := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hm).imp fun p a hp => hα p a hp
  rw [blocks_decode_sound hps, hmap]
  rfl

-- The frame-multiplicity test on two raw tags says whether they are equal.
private theorem countCheck_tag_pair {u u' : List Bool} {l l' : List Bool}
    (hu : bitDecode (α := List Bool) u = some l) (hu' : bitDecode (α := List Bool) u' = some l') :
    countCheck true (delimit u ++ delimit u') [true, true] = (l == l') := by
  have he : delimit u ++ delimit u' = ([u, u'].map delimit).flatten := by simp
  rw [he]
  unfold countCheck
  rw [undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective (bitEncode : List Bool → List Bool) :=
    (BitstringEncoding.toEncoding (α := List Bool)).encode_injective
  have hcanon : ∀ {v : List Bool} {m : List Bool}, bitDecode (α := List Bool) v = some m →
      v = bitEncode m := fun hv =>
    eq_bitEncode_of_bitDecode_list (fun _ _ hb => bool_eq_of_decode hb) hv
  rw [hcanon hu, hcanon hu']
  by_cases hll : l = l'
  · subst hll
    simp
  · have hne : bitEncode l ≠ bitEncode l' := fun h => hll (hinj h)
    have hne' : bitEncode l' ≠ bitEncode l := fun h => hne h.symm
    simp [hll, hne, hne', List.count_cons]

-- The frame-multiplicity test on a raw list of tags says that no tag repeats. (Its first step
-- applies `eq_bitEncode_of_bitDecode_list` twice, as the private `canonical_rows` of
-- `CSLibExt.Complexity.NPComplete.HornCoreMemNP` applies that module's `canonical_list`; the
-- counting argument is adapted from the private `countCheck_canon` of
-- `CSLibExt.Complexity.NPComplete.BanksWinnerMemNP`.)
private theorem countCheck_tags {U : List Bool} {us : List (List Bool)}
    (h : bitDecode (α := List (List Bool)) U = some us) :
    countCheck false U [true, true] = decide us.Nodup := by
  rw [eq_bitEncode_of_bitDecode_list
    (fun _ _ hp => eq_bitEncode_of_bitDecode_list (fun _ _ hb => bool_eq_of_decode hb) hp) h]
  change countCheck false (((us.map bitEncode).map delimit).flatten) [true, true] = _
  unfold countCheck
  rw [undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective (bitEncode : List Bool → List Bool) :=
    (BitstringEncoding.toEncoding (α := List Bool)).encode_injective
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ us.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

-- The fields of a raw row.
private theorem row_fields {r : List Bool} {row : Row} (h : bitDecode r = some row) :
    (firstFrame r).headD false = row.1 ∧ decodeNat (firstFrame (afterFrame r)) = row.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame r))) = row.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame r))) = row.2.2.2 := by
  obtain ⟨b, t, e, C⟩ := row
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  refine ⟨?_, Option.some.inj h₃, Option.some.inj h₅, Option.some.inj h₆⟩
  rw [bool_eq_of_decode h₁]
  rfl

private theorem sepRaw_eq {a b c d : List Bool} {a' b' c' d' : ℕ} (ha : decodeNat a = a')
    (hb : decodeNat b = b') (hc : decodeNat c = c') (hd : decodeNat d = d') :
    sepRaw a b c d = sepOk a' b' c' d' := by
  simp only [sepRaw, sepOk, ha, hb, hc, hd, ← decide_not, Nat.not_lt]

private theorem pairRaw_eq {r r' : List Bool} {row row' : Row} (hr : bitDecode r = some row)
    (hr' : bitDecode r' = some row') : pairRaw r r' = pairOk row row' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := row_fields hr
  obtain ⟨h₁', h₂', h₃', h₄'⟩ := row_fields hr'
  rw [pairRaw, pairOk, sepRaw_eq h₂ h₃ h₂' h₃', sepRaw_eq h₂ h₄ h₂' h₄', h₁, h₁']

private theorem jobRaw_eq {S Kr r p : List Bool} {s K pv : ℕ} {row : Row}
    (hs : decodeNat S = s) (hK : decodeNat Kr = K) (hr : bitDecode r = some row)
    (hp : decodeNat p = pv) : jobRaw (delimit S ++ Kr) r p = jobOk s K row pv := by
  obtain ⟨-, h₂, h₃, h₄⟩ := row_fields hr
  simp only [jobRaw, jobOk, firstFrame_delimit, afterFrame_delimit, hs, hK, h₂, h₃, h₄, hp,
    Bool.decide_and, Bool.and_assoc]

-- The loop over the rows and tags against one row and tag.
private theorem all2_innerRaw_eq {Rr Ur r u : List Bool} {R : List Row} {U : List (List Bool)}
    {row : Row} {tag : List Bool} (hR : bitDecode Rr = some R) (hU : bitDecode Ur = some U)
    (hr : bitDecode r = some row) (hu : bitDecode (α := List Bool) u = some tag) :
    all2 innerRaw (delimit r ++ u) Rr Ur =
      (decide (R.length = U.length) && (R.zip U).all fun q' => tag == q'.2 || pairOk row q'.1) :=
  all2_decode (P := innerRaw) (Q := fun row' tag' => tag == tag' || pairOk row row') hR hU
    fun r' u' row' tag' hr' hu' => by
      rw [innerRaw, firstFrame_delimit, afterFrame_delimit, countCheck_tag_pair hu hu',
        pairRaw_eq hr hr']

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool}
    {i : SingleServerTwoMachinesEqualSetupMakespanInstance} {T : List Row × List (List Bool)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨s, P, K⟩ := i
  obtain ⟨R, U⟩ := T
  obtain ⟨hS, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hP, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hR, hU⟩ := decode_pair_fields hw
  have h₁ : all2 jobRaw (delimit (firstFrame x) ++ afterFrame (afterFrame x)) (firstFrame w)
      (firstFrame (afterFrame x)) =
        (decide (R.length = P.length) && (R.zip P).all fun q => jobOk s K q.1 q.2) :=
    all2_decode (P := jobRaw) (Q := jobOk s K) hR hP fun r p row pv hr hp =>
      jobRaw_eq (Option.some.inj hS) (Option.some.inj hK) hr (Option.some.inj hp)
  have h₂ : all2 (fun c r u => all2 innerRaw (delimit r ++ u) (firstFrame c) (afterFrame c))
      (delimit (firstFrame w) ++ afterFrame w) (firstFrame w) (afterFrame w) =
      (decide (R.length = U.length) && (R.zip U).all fun q =>
        decide (R.length = U.length) && (R.zip U).all fun q' => q.2 == q'.2 || pairOk q.1 q'.1) :=
    all2_decode (P := fun c r u => all2 innerRaw (delimit r ++ u) (firstFrame c) (afterFrame c))
      (Q := fun row tag => decide (R.length = U.length) && (R.zip U).all fun q' =>
        tag == q'.2 || pairOk row q'.1) hR hU fun r u row tag hr hu => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      exact all2_innerRaw_eq hR hU hr hu
  simp only [checkRaw, check, h₁, h₂, countCheck_tags hU]

/-! ### Helpers adapted from other modules

Each helper of this section is copied or adapted from another module, as its comment says. -/

-- The verifier: the instance and the certificate decode, and the raw check passes. (Adapted
-- from the private `verify` of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, a
-- layer that `BanksWinnerMemNP` shares.)
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) q.1).isSome &&
    (bitDecode (α := List Row × List (List Bool)) q.2).isSome && checkRaw q.1 q.2

-- (Copy of the private `length_encode_list_le` of
-- `CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle`.)
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ M) :
    (bitEncode l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `δ(c) δ(r) p`, with the context `c = δ(s) K`: a job.
  have hJob : IsPolyTime fun s => jobRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hr := hA.comp hF
    have ht := (hr.comp hA).comp hF
    have he := ((hr.comp hA).comp hA).comp hF
    have hC := ((hr.comp hA).comp hA).comp hA
    -- `a + b = c` on raw numbers: the canonical encoding of `a + b` against `c`.
    have hAdd : ∀ {a b c : List Bool → List Bool}, IsPolyTime a → IsPolyTime b → IsPolyTime c →
        IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) :=
      fun ha hb hc => by simpa only [decode_encodeNat] using polyNatEq (polyEncodeAdd ha hb) hc
    convert combine Bool.and (hAdd ht (hF.comp hF) he)
      (combine Bool.and (hAdd he (hA.comp hA) hC)
        (polyNotB (polyNatLt (hF.comp hA) hC))) using 1
    funext s
    simp only [jobRaw, Bool.decide_and, Function.comp_apply, ← decide_not, Nat.not_lt]
  -- `[a, b)` and `[c, d)` are disjoint.
  have hSep : ∀ {a b c d : List Bool → List Bool}, IsPolyTime a → IsPolyTime b →
      IsPolyTime c → IsPolyTime d → IsPolyTime fun s => sepRaw (a s) (b s) (c s) (d s) :=
    fun ha hb hc hd => combine Bool.or (combine Bool.or (combine Bool.or
      (polyNotB (polyNatLt ha hb)) (polyNotB (polyNatLt hc hb))) (polyNotB (polyNatLt ha hd)))
      (polyNotB (polyNatLt hc hd))
  -- Two rows.
  have hPair : ∀ {r r' : List Bool → List Bool}, IsPolyTime r → IsPolyTime r' →
      IsPolyTime fun s => pairRaw (r s) (r' s) := by
    intro r r' hr hr'
    exact combine Bool.and
      (hSep ((hr.comp hA).comp hF) (((hr.comp hA).comp hA).comp hF) ((hr'.comp hA).comp hF)
        (((hr'.comp hA).comp hA).comp hF))
      (combine Bool.or (combine (· != ·) (polyHead (hr.comp hF)) (polyHead (hr'.comp hF)))
        (hSep ((hr.comp hA).comp hF) (((hr.comp hA).comp hA).comp hA) ((hr'.comp hA).comp hF)
          (((hr'.comp hA).comp hA).comp hA)))
  -- On `δ(c) δ(r') u'`, with the context `c = δ(r) u`: a row and a tag against a row and a tag.
  have hInner : IsPolyTime fun s => innerRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((polyPair (polyPack (hF.comp hA) ((hA.comp hA).comp polyDelimit))
        (polyConst [true, true])).comp (isPolyTime_countCheck true))
      (hPair (hF.comp hF) (hA.comp hF))
  -- On `δ(c) δ(r) u`, with the context `c = δ(R) U`: a row and a tag against all of them.
  have hOuter : IsPolyTime fun s =>
      all2 innerRaw (delimit (firstFrame (afterFrame s)) ++ afterFrame (afterFrame s))
        (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) :=
    polyAll2 hInner (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) (hF.comp hA)
  exact combine Bool.and (combine Bool.and
    (polyAll2 hJob (polyPack (hX.comp hF) ((hX.comp hA).comp hA)) (hW.comp hF)
      ((hX.comp hA).comp hF))
    (polyAll2 (P := fun c r u => all2 innerRaw (delimit r ++ u) (firstFrame c) (afterFrame c))
      hOuter (polyPack (hW.comp hF) (hW.comp hA)) (hW.comp hF) (hW.comp hA)))
    ((polyPair (hW.comp hA) (polyConst [true, true])).comp (isPolyTime_countCheck false))

-- (Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP`, a layer that
-- `BanksWinnerMemNP` shares.)
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable SingleServerTwoMachinesEqualSetupMakespanInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have hcert : PolyDecodable (List Row × List (List Bool)) :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
      (polyDecodable_list (polyDecodable_list polyDecodable_bool))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of a schedule that completes every job by `K`
is at most `50 (|x| + 1)²` bits long on an encoding `x` of the instance. -/
private theorem length_certOf_le {x : List Bool} {s K : ℕ} {P : List ℕ}
    (hx : bitDecode x = some (s, P, K)) (μ : Fin P.length → Fin 2) (t : Fin P.length → ℕ)
    (hK : ∀ j, t j + s + P.get j ≤ K) :
    (bitEncode (certOf s P.get μ t)).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hKr⟩ := decode_pair_fields hx₁
  have hn : P.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have hm : K.size ≤ x.length + 1 := by
    have hK' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hKr
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
    rw [normalizeNat_eq_encode_decode, hK', BinaryNatEncoding.length_encodeNat] at this
    omega
  have hrow : ∀ r ∈ (certOf s P.get μ t).1, (bitEncode r).length ≤ 5 * (x.length + 1) + 5 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hr
    have hj := hK j
    have h1 : (t j).size ≤ x.length + 1 := (Nat.size_le_size (by omega)).trans hm
    have h2 : (t j + s).size ≤ x.length + 1 := (Nat.size_le_size (by omega)).trans hm
    have h3 : (t j + s + P.get j).size ≤ x.length + 1 := (Nat.size_le_size hj).trans hm
    change (delimit (bitEncode (decide (μ j = 1))) ++ (delimit (bitEncode (t j)) ++
      (delimit (bitEncode (t j + s)) ++ bitEncode (t j + s + P.get j)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    change 2 * 1 + 1 + (2 * (t j).size + 1 + (2 * (t j + s).size + 1 + (t j + s + P.get j).size))
      ≤ _
    omega
  have htag : ∀ u ∈ (certOf s P.get μ t).2, (bitEncode u).length ≤ 3 * (x.length + 1) := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    rw [length_bitEncode_bits, List.length_replicate]
    have := j.2
    omega
  have hR := length_encode_list_le _ _ hrow
  have hU := length_encode_list_le _ _ htag
  have hl₁ : (certOf s P.get μ t).1.length = P.length := List.length_ofFn
  have hl₂ : (certOf s P.get μ t).2.length = P.length := List.length_ofFn
  rw [hl₁] at hR
  rw [hl₂] at hU
  change (delimit (bitEncode (certOf s P.get μ t).1) ++
    bitEncode (certOf s P.get μ t).2).length ≤ _
  simp only [List.length_append, length_delimit]
  have e₁ : P.length * (2 * (5 * (x.length + 1) + 5) + 1) ≤
      (x.length + 1) * (10 * (x.length + 1) + 11) := Nat.mul_le_mul (by omega) (by omega)
  have e₂ : P.length * (2 * (3 * (x.length + 1)) + 1) ≤
      (x.length + 1) * (6 * (x.length + 1) + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, makespan (`P2;S1|s_i=s|Cmax`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem singleServerTwoMachinesEqualSetupMakespan_mem_NP :
    singleServerTwoMachinesEqualSetupMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) x with
  | none => simp [singleServerTwoMachinesEqualSetupMakespanDec, hx, verify]
  | some i =>
    obtain ⟨s, P, K⟩ := i
    simp only [singleServerTwoMachinesEqualSetupMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨-, μ, t, hs, hK⟩
      refine ⟨bitEncode (certOf s P.get μ t), ?_, ?_⟩
      · simpa using length_certOf_le hx μ t hK
      · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _), check_complete hs hK]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hT] at hc
      exact ⟨trivial, check_sound hc⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
