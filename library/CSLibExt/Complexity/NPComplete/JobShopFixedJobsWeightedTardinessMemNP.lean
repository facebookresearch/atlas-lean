/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# JOB SHOP WITH `k` JOBS, TOTAL WEIGHTED TARDINESS belongs to NP

The decision problem `jobShopFixedJobsWeightedTardinessDec k` belongs to NP for every fixed
`k ≥ 3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness

open JobShopScheduling (Task taskLength taskProcessor)
open MultipurposeFlowShopPrecedenceMakespan (Prec PrecedenceWellFormed)
open JobShopFixedJobsWeightedLateJobs
  (JobShopFixedJobsWeightedLateJobsFeasible jobShopFixedJobsWeightedLateJobsDec
    jobShopFixedJobsWeightedLateJobs_mem_NP)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Raw parts of an encoded instance and of a list of triples -/

-- An instance `((m, jobs, K), (triples, pairs))` is encoded as nested frames.
private def machinesOf (x : List Bool) : List Bool := firstFrame (firstFrame x)
private def jobsOf (x : List Bool) : List Bool := firstFrame (afterFrame (firstFrame x))
private def budgetOf (x : List Bool) : List Bool := afterFrame (afterFrame (firstFrame x))
private def triplesOf (x : List Bool) : List Bool := firstFrame (afterFrame x)
private def pairsOf (x : List Bool) : List Bool := afterFrame (afterFrame x)

-- The release date, due date and weight in the `j`-th frame of a list of triples.
private def relAt (t : List Bool) (j : ℕ) : List Bool := firstFrame (frameAt (encodeNat j) t)
private def dueAt (t : List Bool) (j : ℕ) : List Bool :=
  firstFrame (afterFrame (frameAt (encodeNat j) t))
private def wtAt (t : List Bool) (j : ℕ) : List Bool :=
  afterFrame (afterFrame (frameAt (encodeNat j) t))

/-- The instance `x` with the triples `t` in place of its own and the budget `0` (encoded by the
empty bit string). -/
private def lateInstance (x t : List Bool) : List Bool :=
  delimit (delimit (machinesOf x) ++ (delimit (jobsOf x) ++ [])) ++ (delimit t ++ pairsOf x)

/-! ### Fixed-size loops over the jobs -/

-- `allBelow P n` holds when `P j` holds for every `j < n`; `sumBelow f n` is `∑_{j < n} f j`.
private def allBelow (P : ℕ → Bool) (n : ℕ) : Bool := (List.range n).all P

private def sumBelow (f : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map f).sum

-- The new triples keep the release dates and weights, and do not lower the due dates.
private def tripleOk (x t : List Bool) (j : ℕ) : Bool :=
  decide (decodeNat (relAt t j) = decodeNat (relAt (triplesOf x) j)) &&
    decide (decodeNat (wtAt t j) = decodeNat (wtAt (triplesOf x) j)) &&
    decide (decodeNat (dueAt (triplesOf x) j) ≤ decodeNat (dueAt t j))

-- `∑_j w_j D_j ≤ K + ∑_j w_j d_j`.
private def costOk (k : ℕ) (x t : List Bool) : Bool :=
  decide (sumBelow (fun j => decodeNat (wtAt t j) * decodeNat (dueAt t j)) k ≤
    decodeNat (budgetOf x) +
      sumBelow (fun j => decodeNat (wtAt (triplesOf x) j) * decodeNat (dueAt (triplesOf x) j)) k)

/-- The check of an instance `x` against the proposed triples `t`. -/
private def triplesCheck (k : ℕ) (x t : List Bool) : Bool :=
  (bitDecode (α := JobShopFixedJobsWeightedTardinessInstance) x).isSome &&
    (bitDecode (α := List (ℕ × ℕ × ℕ)) t).isSome &&
    frameCountEq (encodeNat k) (triplesOf x) && frameCountEq (encodeNat k) t &&
    allBelow (tripleOk x t) k && costOk k x t

-- A certificate lists one triple `(r_j, D_j, w_j)` per job, with the release dates and weights of
-- the instance and new due dates `D_j ≥ d_j` such that `∑_j w_j D_j ≤ K + ∑_j w_j d_j`, followed by
-- a certificate that the instance with these due dates and late-weight budget `0` belongs to the
-- weighted-late-jobs problem `jobShopFixedJobsWeightedLateJobsDec k`, which is in NP.
/-- The verifier: `w` is a frame of triples followed by a certificate, of length at most `p` of
the length of the late instance, accepted by `R` for the late instance. -/
private def verify (k : ℕ) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (z : List Bool × List Bool) : Bool :=
  triplesCheck k z.1 (firstFrame z.2) &&
    decide ((afterFrame z.2).length ≤ p.eval (lateInstance z.1 (firstFrame z.2)).length) &&
    R (lateInstance z.1 (firstFrame z.2), afterFrame z.2)

/-! ### Polynomial time -/

private theorem polyAllBelow {P : ℕ → List Bool → Bool} (h : ∀ j, IsPolyTime (P j)) :
    ∀ n, IsPolyTime fun s => allBelow (fun j => P j s) n
  | 0 => by simpa [allBelow, Function.comp_def] using (polyConst []).comp polyIsEmpty
  | n + 1 => by
    simpa [allBelow, List.range_succ] using combine Bool.and (polyAllBelow h n) (h n)

private theorem polySumBelow {f : ℕ → List Bool → List Bool} (h : ∀ j, IsPolyTime (f j)) :
    ∀ n, IsPolyTime fun s => encodeNat (sumBelow (fun j => decodeNat (f j s)) n)
  | 0 => by simpa [sumBelow] using polyConst (encodeNat 0)
  | n + 1 => by
    have := polyEncodeAdd (polySumBelow h n) (h n)
    simpa [sumBelow, List.range_succ, decode_encodeNat] using this

private theorem polyLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
  convert polyNotB (polyNatLt hb ha) using 2 with s
  by_cases h : decodeNat (a s) ≤ decodeNat (b s)
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

private theorem polyAt {t : List Bool → List Bool} (ht : IsPolyTime t) (j : ℕ) :
    IsPolyTime (fun s => relAt (t s) j) ∧ IsPolyTime (fun s => dueAt (t s) j) ∧
      IsPolyTime (fun s => wtAt (t s) j) := by
  have hf := polyFrameAt (polyConst (encodeNat j)) ht
  exact ⟨hf.comp polyFirstFrame, (hf.comp polyAfterFrame).comp polyFirstFrame,
    (hf.comp polyAfterFrame).comp polyAfterFrame⟩

private theorem polyTriplesCheck (k : ℕ) {x t : List Bool → List Bool} (hx : IsPolyTime x)
    (ht : IsPolyTime t) : IsPolyTime fun s => triplesCheck k (x s) (t s) := by
  have hT := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hB := ((hx.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame
  have hk := polyConst (encodeNat k)
  have hok : ∀ j, IsPolyTime fun s => tripleOk (x s) (t s) j := fun j => by
    obtain ⟨r, d, w⟩ := polyAt ht j
    obtain ⟨r', d', w'⟩ := polyAt hT j
    exact combine Bool.and (combine Bool.and (polyNatEq r r') (polyNatEq w w')) (polyLe d' d)
  have hcost : IsPolyTime fun s => costOk k (x s) (t s) := by
    have hl := polySumBelow (f := fun j s => encodeNat (decodeNat (wtAt (t s) j) *
      decodeNat (dueAt (t s) j))) (fun j => polyEncodeMul (polyAt ht j).2.2 (polyAt ht j).2.1) k
    have hr := polySumBelow (f := fun j s => encodeNat (decodeNat (wtAt (triplesOf (x s)) j) *
      decodeNat (dueAt (triplesOf (x s)) j)))
      (fun j => polyEncodeMul (polyAt hT j).2.2 (polyAt hT j).2.1) k
    convert polyLe hl (polyEncodeAdd hB hr) using 2 with s
    simp only [costOk, budgetOf, decode_encodeNat]
    exact decide_eq_decide.mpr Iff.rfl
  have nat3 := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable JobShopFixedJobsWeightedTardinessInstance :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list pairs) polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list nat3) pairs)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (polyDecodable_list nat3 _ ht)) (polyFrameCountEq hk hT))
    (polyFrameCountEq hk ht)) (polyAllBelow hok k)) hcost

private theorem polyLateInstance {x t : List Bool → List Bool} (hx : IsPolyTime x)
    (ht : IsPolyTime t) :
    IsPolyTime fun s => lateInstance (x s) (t s) :=
  polyPack (polyPack ((hx.comp polyFirstFrame).comp polyFirstFrame)
    (polyPack (((hx.comp polyFirstFrame).comp polyAfterFrame).comp polyFirstFrame)
      (polyConst []))) (polyPack ht ((hx.comp polyAfterFrame).comp polyAfterFrame))

private theorem polyVerify (k : ℕ) (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
    (hR : IsPolyTime R) : IsPolyTime (verify k p R) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht := hw.comp polyFirstFrame
  have hc := hw.comp polyAfterFrame
  have hy := polyLateInstance hx ht
  have hlen := (StreamScan.polyPair (hy.comp (polySize p)) hc).comp polyLengthLe
  refine polyFromRaw (combine Bool.and (combine Bool.and (polyTriplesCheck k hx ht) hlen)
    ((StreamScan.polyPair hy hc).comp hR)) ?_
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, List.length_replicate]

/-! ### Decoding the parts -/

private theorem parts {x : List Bool} {i : JobShopFixedJobsWeightedTardinessInstance}
    (hx : bitDecode x = some i) :
    bitDecode (machinesOf x) = some i.1.1 ∧ bitDecode (jobsOf x) = some i.1.2.1 ∧
      bitDecode (budgetOf x) = some i.1.2.2 ∧ bitDecode (triplesOf x) = some i.2.1 ∧
      bitDecode (pairsOf x) = some i.2.2 := by
  obtain ⟨⟨m, jobs, K⟩, ts, prs⟩ := i
  obtain ⟨hs, hr⟩ := decode_pair_fields hx
  obtain ⟨hm, hjk⟩ := decode_pair_fields hs
  obtain ⟨hj, hk⟩ := decode_pair_fields hjk
  obtain ⟨ht, hp⟩ := decode_pair_fields hr
  exact ⟨hm, hj, hk, ht, hp⟩

private theorem atIndex {t : List Bool} {ts : List (ℕ × ℕ × ℕ)} (ht : bitDecode t = some ts) {j : ℕ}
    (hj : j < ts.length) :
    decodeNat (relAt t j) = ts[j].1 ∧ decodeNat (dueAt t j) = ts[j].2.1 ∧
      decodeNat (wtAt t j) = ts[j].2.2 := by
  have hf := frameAt_decode ht (j := encodeNat j) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at hf
  obtain ⟨h1, h2⟩ := decode_pair_fields hf
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  exact ⟨Option.some.inj h1, Option.some.inj h3, Option.some.inj h4⟩

/-- The instance `i` with the triples `ts` and the budget `0`. -/
private def late (i : JobShopFixedJobsWeightedTardinessInstance) (ts : List (ℕ × ℕ × ℕ)) :
    JobShopFixedJobsWeightedTardinessInstance :=
  ((i.1.1, i.1.2.1, 0), (ts, i.2.2))

private theorem decode_late {x t : List Bool} {i : JobShopFixedJobsWeightedTardinessInstance}
    {ts : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some i) (ht : bitDecode t = some ts) :
    bitDecode (lateInstance x t) = some (late i ts) := by
  obtain ⟨hm, hj, -, -, hp⟩ := parts hx
  simp only [lateInstance, KAnonymity.bitDecode_pair, hm, hj, hp, ht, Option.bind_some,
    Option.map_some]
  rfl

private theorem late_wellFormed {k : ℕ} {i : JobShopFixedJobsWeightedTardinessInstance}
    {ts : List (ℕ × ℕ × ℕ)}
    (h : ts.length = i.2.1.length) : WellFormed k (late i ts) ↔ WellFormed k i := by
  simp only [WellFormed, late, h]

private theorem late_isSchedule {i : JobShopFixedJobsWeightedTardinessInstance}
    {ts : List (ℕ × ℕ × ℕ)}
    (h : ∀ j : Job i, releaseDate (late i ts) j = releaseDate i j) (σ : Task i.1 → ℕ)
    (C : Job i → ℕ) : IsSchedule (late i ts) σ C ↔ IsSchedule i σ C := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, fun j l hl => h j ▸ h4 j l hl, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, fun j l hl => (h j).symm ▸ h4 j l hl, h5, h6⟩

/-! ### Loops, sums and lengths -/

private theorem allBelow_iff (P : ℕ → Bool) (n : ℕ) :
    allBelow P n = true ↔ ∀ j < n, P j = true := by
  simp [allBelow]

private theorem sumBelow_eq (f : ℕ → ℕ) (n : ℕ) :
    sumBelow f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sumBelow, List.range_succ]

private theorem lateInstance_length (x t : List Bool) :
    (lateInstance x t).length ≤ x.length + 2 * t.length + 6 := by
  have h1 := length_frames x
  have h2 := length_frames (firstFrame x)
  have h3 := length_frames (afterFrame (firstFrame x))
  have h4 := length_frames (afterFrame x)
  simp only [lateInstance, machinesOf, jobsOf, pairsOf, List.length_append, length_delimit,
    List.length_nil]
  omega

/-! ### Soundness -/

-- A schedule of the late-jobs instance completes every job of positive weight by its new due date,
-- so its total weighted tardiness is at most `∑_j w_j (D_j - d_j) ≤ K`.
private theorem sound {k : ℕ} {x t : List Bool} (hc : triplesCheck k x t = true)
    (hl : jobShopFixedJobsWeightedLateJobsDec k (lateInstance x t) = true) :
    jobShopFixedJobsWeightedTardinessDec k x = true := by
  classical
  simp only [triplesCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hdx, hdt⟩, hcx⟩, hct⟩, hok⟩, hcost⟩ := hc
  obtain ⟨i, hx⟩ := Option.isSome_iff_exists.mp hdx
  obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.mp hdt
  obtain ⟨-, -, hK, hT, -⟩ := parts hx
  rw [frameCountEq_decode hT, decide_eq_true_eq, decode_encodeNat] at hcx
  rw [frameCountEq_decode ht, decide_eq_true_eq, decode_encodeNat] at hct
  rw [allBelow_iff] at hok
  simp only [jobShopFixedJobsWeightedLateJobsDec, decode_late hx ht, decide_eq_true_eq] at hl
  obtain ⟨hw', σ, C, hs, hlate⟩ := hl
  have hw : WellFormed k i := (late_wellFormed (by omega)).mp hw'
  have hn : i.1.2.1.length = k := hw.1
  -- The triples, read as functions on all indices.
  let w : ℕ → ℕ := fun j => (i.2.1.getD j (0, 0, 0)).2.2
  let d : ℕ → ℕ := fun j => (i.2.1.getD j (0, 0, 0)).2.1
  let D : ℕ → ℕ := fun j => (ts.getD j (0, 0, 0)).2.1
  let c : ℕ → ℕ := fun j => if hj : j < i.1.2.1.length then C ⟨j, hj⟩ else 0
  have hval : ∀ j < k, (ts.getD j (0, 0, 0)).1 = (i.2.1.getD j (0, 0, 0)).1 ∧
      (ts.getD j (0, 0, 0)).2.2 = w j ∧ d j ≤ D j := by
    intro j hj
    have h := hok j hj
    simp only [tripleOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨r1, d1, w1⟩ := atIndex ht (j := j) (by omega)
    obtain ⟨r2, d2, w2⟩ := atIndex hT (j := j) (by omega)
    simp only [w, d, D, List.getD_eq_getElem _ _ (by omega : j < ts.length),
      List.getD_eq_getElem _ _ (by omega : j < i.2.1.length)]
    omega
  have hrel : ∀ j : Job i, releaseDate (late i ts) j = releaseDate i j := fun j =>
    (hval j (by omega)).1
  simp only [jobShopFixedJobsWeightedTardinessDec, hx, decide_eq_true_eq]
  refine ⟨hw, σ, C, (late_isSchedule hrel σ C).mp hs, ?_⟩
  -- Late jobs of the instance with the new due dates have weight `0`.
  have hzero : ∀ j : Job i, D j < C j → w j = 0 := by
    intro j hj
    have hlate' : ∑ j ∈ Finset.univ.filter (fun j => dueDate (late i ts) j < C j),
        weight (late i ts) j ≤ 0 := hlate
    have hle : weight (late i ts) j = 0 :=
      (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hlate')) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    rw [← (hval j (by omega)).2.1]
    exact hle
  -- The cost check, in terms of the triples.
  have hcheck : ∑ j ∈ Finset.range k, w j * D j ≤ i.1.2.2 + ∑ j ∈ Finset.range k, w j * d j := by
    simp only [costOk, decide_eq_true_eq, sumBelow_eq] at hcost
    have e1 : ∑ j ∈ Finset.range k, decodeNat (wtAt t j) * decodeNat (dueAt t j) =
        ∑ j ∈ Finset.range k, w j * D j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      have hjts : j < ts.length := by omega
      obtain ⟨-, d1, w1⟩ := atIndex ht hjts
      have hw1 := (hval j hj).2.1
      rw [List.getD_eq_getElem _ _ hjts] at hw1
      rw [d1, w1, hw1]
      simp only [D, List.getD_eq_getElem _ _ hjts]
    have e2 : ∑ j ∈ Finset.range k, decodeNat (wtAt (triplesOf x) j) *
        decodeNat (dueAt (triplesOf x) j) = ∑ j ∈ Finset.range k, w j * d j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjx : j < i.2.1.length := by have := Finset.mem_range.mp hj; omega
      obtain ⟨-, d2, w2⟩ := atIndex hT hjx
      rw [d2, w2]
      simp only [w, d, List.getD_eq_getElem _ _ hjx]
    rw [e1, e2, (Option.some.inj hK : decodeNat (budgetOf x) = i.1.2.2)] at hcost
    exact hcost
  have hterm : ∀ j ∈ Finset.range k, w j * (c j - d j) + w j * d j ≤ w j * D j := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    by_cases hw0 : w j = 0
    · simp [hw0]
    · have hjn : j < i.1.2.1.length := by omega
      have hcj : c j = C ⟨j, hjn⟩ := dite_eq_left hjn
      have hC : c j ≤ D j := by
        rw [hcj]
        by_contra hlt
        exact hw0 (hzero ⟨j, hjn⟩ (Nat.lt_of_not_le hlt))
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by have := (hval j hj).2.2; omega)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have htotal : ∑ j : Job i, weight i j * (C j - dueDate i j) =
      ∑ j ∈ Finset.range k, w j * (c j - d j) := by
    rw [← hn, ← Fin.sum_univ_eq_sum_range (fun j => w j * (c j - d j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcj : c j = C j := by
      change (if hj : (j : ℕ) < i.1.2.1.length then C ⟨j, hj⟩ else 0) = C j
      rw [dite_eq_left j.isLt]
      rfl
    rw [hcj]
    rfl
  rw [htotal]
  omega

/-! ### Completeness -/

private theorem triple_size {q : List Bool} {e : ℕ × ℕ × ℕ} (h : bitDecode q = some e) :
    e.1.size ≤ q.length ∧ e.2.1.size ≤ q.length ∧ e.2.2.size ≤ q.length := by
  obtain ⟨p, q', rfl, hp, hq'⟩ := decoded_pair_parts (a := e.1) (b := e.2) h
  obtain ⟨p', q'', rfl, hp', hq''⟩ := decoded_pair_parts (a := e.2.1) (b := e.2.2) hq'
  have s1 := MinimumEquivalentDigraph.size_decodeNat_le p
  have s2 := MinimumEquivalentDigraph.size_decodeNat_le p'
  have s3 := MinimumEquivalentDigraph.size_decodeNat_le q''
  rw [(Option.some.inj hp : decodeNat p = e.1)] at s1
  rw [(Option.some.inj hp' : decodeNat p' = e.2.1)] at s2
  rw [(Option.some.inj hq'' : decodeNat q'' = e.2.2)] at s3
  simp only [List.length_append, length_delimit]
  omega

private theorem triples_size {x : List Bool} {i : JobShopFixedJobsWeightedTardinessInstance}
    (hx : bitDecode x = some i) :
    ∀ e ∈ i.2.1, e.1.size ≤ x.length ∧ e.2.1.size ≤ x.length ∧ e.2.2.size ≤ x.length := by
  obtain ⟨-, -, -, hT, -⟩ := parts hx
  have hlen : (triplesOf x).length ≤ x.length := by
    have h1 := length_frames x
    have h2 := length_frames (afterFrame x)
    simp only [triplesOf]
    omega
  have h1 := FrameLoop.sum_le_of_decode (fun e : ℕ × ℕ × ℕ => e.1.size)
    (fun _ _ h => (triple_size h).1) hT
  have h2 := FrameLoop.sum_le_of_decode (fun e : ℕ × ℕ × ℕ => e.2.1.size)
    (fun _ _ h => (triple_size h).2.1) hT
  have h3 := FrameLoop.sum_le_of_decode (fun e : ℕ × ℕ × ℕ => e.2.2.size)
    (fun _ _ h => (triple_size h).2.2) hT
  intro e he
  exact ⟨(List.le_sum_of_mem (List.mem_map_of_mem he)).trans (h1.trans hlen),
    (List.le_sum_of_mem (List.mem_map_of_mem he)).trans (h2.trans hlen),
    (List.le_sum_of_mem (List.mem_map_of_mem he)).trans (h3.trans hlen)⟩

private theorem length_triples (l : List (ℕ × ℕ × ℕ)) :
    (bitEncode l).length =
      (l.map fun e => 4 * e.1.size + 4 * e.2.1.size + 2 * e.2.2.size + 5).sum := by
  change (((l.map bitEncode).map delimit).flatten).length = _
  simp only [List.length_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  change (delimit (delimit (encodeNat e.1) ++
    (delimit (encodeNat e.2.1) ++ encodeNat e.2.2))).length = _
  simp only [length_delimit, List.length_append, BinaryNatEncoding.length_encodeNat]
  omega

-- A schedule of total weighted tardiness at most `K` completes every job of positive weight `w_j`
-- at most `K` after its due date; taking `D_j` the larger of `C_j` and `d_j` for these jobs and
-- `D_j = d_j` for the others gives a certificate of polynomial size.
private theorem complete {k : ℕ} {x : List Bool}
    (h : jobShopFixedJobsWeightedTardinessDec k x = true) :
    ∃ t, triplesCheck k x t = true ∧
      jobShopFixedJobsWeightedLateJobsDec k (lateInstance x t) = true ∧
      t.length ≤ x.length * (10 * x.length + 13) := by
  cases hx : bitDecode (α := JobShopFixedJobsWeightedTardinessInstance) x with
  | none => simp [jobShopFixedJobsWeightedTardinessDec, hx] at h
  | some i =>
  simp only [jobShopFixedJobsWeightedTardinessDec, hx, decide_eq_true_eq] at h
  obtain ⟨hw, σ, C, hs, hcost⟩ := h
  obtain ⟨-, -, hK, hT, -⟩ := parts hx
  have hn : i.1.2.1.length = k := hw.1
  have hm : i.2.1.length = i.1.2.1.length := hw.2.2.2.2.2.1
  let w : ℕ → ℕ := fun j => (i.2.1.getD j (0, 0, 0)).2.2
  let d : ℕ → ℕ := fun j => (i.2.1.getD j (0, 0, 0)).2.1
  let r : ℕ → ℕ := fun j => (i.2.1.getD j (0, 0, 0)).1
  let c : ℕ → ℕ := fun j => if hj : j < i.1.2.1.length then C ⟨j, hj⟩ else 0
  let D : ℕ → ℕ := fun j => if w j = 0 then d j else max (c j) (d j)
  let ts : List (ℕ × ℕ × ℕ) := (List.range k).map fun j => (r j, D j, w j)
  have hts : ts.length = k := by simp [ts]
  have hget : ∀ j (hj : j < ts.length), ts[j] = (r j, D j, w j) := by
    intro j hj
    simp [ts]
  have ht : bitDecode (bitEncode ts) = some ts := bitDecode_bitEncode ts
  have htotal : ∑ j : Job i, weight i j * (C j - dueDate i j) =
      ∑ j ∈ Finset.range k, w j * (c j - d j) := by
    rw [← hn, ← Fin.sum_univ_eq_sum_range (fun j => w j * (c j - d j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcj : c j = C j := by
      change (if hj : (j : ℕ) < i.1.2.1.length then C ⟨j, hj⟩ else 0) = C j
      rw [dite_eq_left j.isLt]
    rw [hcj]
    rfl
  have hobj : ∑ j ∈ Finset.range k, w j * (c j - d j) ≤ i.1.2.2 := htotal ▸ hcost
  have hWD : ∀ j, w j * D j = w j * d j + w j * (c j - d j) := by
    intro j
    by_cases hw0 : w j = 0
    · simp [hw0]
    · simp only [D, hw0, ↓reduceIte]
      rw [← Nat.mul_add]
      congr 1
      omega
  -- The check of the triples.
  have hc5 : allBelow (tripleOk x (bitEncode ts)) k = true := by
    refine (allBelow_iff _ _).mpr fun j hj => ?_
    have hjt : j < ts.length := by omega
    have hjx : j < i.2.1.length := by omega
    obtain ⟨r1, d1, w1⟩ := atIndex ht hjt
    obtain ⟨r2, d2, w2⟩ := atIndex hT hjx
    simp only [tripleOk, Bool.and_eq_true, decide_eq_true_eq]
    rw [r1, d1, w1, r2, d2, w2, hget j hjt]
    simp only [r, w, D, d, List.getD_eq_getElem _ _ hjx, true_and]
    split_ifs <;> omega
  have hc6 : costOk k x (bitEncode ts) = true := by
    simp only [costOk, decide_eq_true_eq, sumBelow_eq]
    have e1 : ∑ j ∈ Finset.range k, decodeNat (wtAt (bitEncode ts) j) *
        decodeNat (dueAt (bitEncode ts) j) = ∑ j ∈ Finset.range k, w j * D j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j < ts.length := by have := Finset.mem_range.mp hj; omega
      obtain ⟨-, d1, w1⟩ := atIndex ht hjt
      rw [d1, w1, hget j hjt]
    have e2 : ∑ j ∈ Finset.range k, decodeNat (wtAt (triplesOf x) j) *
        decodeNat (dueAt (triplesOf x) j) = ∑ j ∈ Finset.range k, w j * d j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjx : j < i.2.1.length := by have := Finset.mem_range.mp hj; omega
      obtain ⟨-, d2, w2⟩ := atIndex hT hjx
      rw [d2, w2]
      simp only [w, d, List.getD_eq_getElem _ _ hjx]
    rw [e1, e2, (Option.some.inj hK : decodeNat (budgetOf x) = i.1.2.2),
      Finset.sum_congr rfl fun j _ => hWD j, Finset.sum_add_distrib]
    omega
  have hcheck : triplesCheck k x (bitEncode ts) = true := by
    have hc3 : frameCountEq (encodeNat k) (triplesOf x) = true := by
      rw [frameCountEq_decode hT, decode_encodeNat]
      simp only [decide_eq_true_eq]
      omega
    have hc4 : frameCountEq (encodeNat k) (bitEncode ts) = true := by
      rw [frameCountEq_decode ht, decode_encodeNat]
      simpa using hts
    simp only [triplesCheck, hx, ht, Option.isSome_some, hc3, hc4, hc5, hc6, Bool.and_self]
  refine ⟨bitEncode ts, hcheck, ?_, ?_⟩
  · -- The instance with the new due dates is a yes-instance of the late-jobs problem.
    have hrel : ∀ j : Job i, releaseDate (late i ts) j = releaseDate i j := by
      intro j
      change (ts.getD j (0, 0, 0)).1 = (i.2.1.getD j (0, 0, 0)).1
      rw [List.getD_eq_getElem _ _ (by omega), hget]
    simp only [jobShopFixedJobsWeightedLateJobsDec, decode_late hx ht, decide_eq_true_eq]
    refine ⟨(late_wellFormed (by omega)).mpr hw, σ, C, (late_isSchedule hrel σ C).mpr hs, ?_⟩
    change _ ≤ 0
    refine (Finset.sum_eq_zero fun j hj => ?_).le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjt : (j : ℕ) < ts.length := by
      have := j.isLt
      simp only [late] at this
      omega
    change (ts.getD j (0, 0, 0)).2.1 < C j at hj
    change (ts.getD j (0, 0, 0)).2.2 = 0
    rw [List.getD_eq_getElem _ _ hjt, hget] at hj ⊢
    by_contra hw0
    have hcj : c j = C j := by
      change (if hj : (j : ℕ) < i.1.2.1.length then C ⟨j, hj⟩ else 0) = C j
      rw [dite_eq_left (show (j : ℕ) < i.1.2.1.length from j.isLt)]
      rfl
    simp only [D, hw0, ↓reduceIte] at hj
    omega
  · -- Size of the triples.
    rw [length_triples]
    have hk : k ≤ x.length := by
      have h1 := decoded_list_length_le hT
      have h2 := length_frames x
      have h3 := length_frames (afterFrame x)
      simp only [triplesOf] at h1
      omega
    have hKs : i.1.2.2.size ≤ x.length + 1 := by
      have h1 := MinimumEquivalentDigraph.size_decodeNat_le (budgetOf x)
      rw [(Option.some.inj hK : decodeNat (budgetOf x) = i.1.2.2)] at h1
      have h2 := length_frames x
      have h3 := length_afterFrame_le (firstFrame x)
      have h4 := length_afterFrame_le (afterFrame (firstFrame x))
      simp only [budgetOf] at h1
      omega
    have hsizes := triples_size hx
    have helem : ∀ e ∈ ts, 4 * e.1.size + 4 * e.2.1.size + 2 * e.2.2.size + 5 ≤
        10 * x.length + 13 := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hj := List.mem_range.mp hj
      have hjx : j < i.2.1.length := by omega
      obtain ⟨s1, s2, s3⟩ := hsizes _ (List.getElem_mem hjx)
      have hDle : D j ≤ d j + i.1.2.2 := by
        by_cases hw0 : w j = 0
        · simp only [D, hw0, ↓reduceIte]
          omega
        · simp only [D, hw0, ↓reduceIte]
          have hone := Finset.single_le_sum (f := fun j => w j * (c j - d j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
          have hpos : c j - d j ≤ w j * (c j - d j) := Nat.le_mul_of_pos_left _ (by omega)
          omega
      have hdK : (d j + i.1.2.2).size ≤ x.length + 2 := by
        rw [Nat.size_le]
        have hd : d j < 2 ^ x.length := by
          rw [← Nat.size_le]
          have hdj : d j = i.2.1[j].2.1 := by simp only [d, List.getD_eq_getElem _ _ hjx]
          rw [hdj]
          exact s2
        have hK' : i.1.2.2 < 2 ^ (x.length + 1) := Nat.size_le.mp hKs
        have e1 : 2 ^ (x.length + 1) = 2 * 2 ^ x.length := by rw [pow_succ]; ring
        have e2 : 2 ^ (x.length + 2) = 4 * 2 ^ x.length := by rw [pow_add]; ring
        omega
      have hDs : (D j).size ≤ x.length + 2 := (Nat.size_le_size hDle).trans hdK
      simp only [r, w, List.getD_eq_getElem _ _ hjx] at hDs ⊢
      omega
    calc (ts.map fun e => 4 * e.1.size + 4 * e.2.1.size + 2 * e.2.2.size + 5).sum
        ≤ ts.length * (10 * x.length + 13) := by
          have := List.sum_le_length_nsmul _ _ (fun a ha => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
            exact helem e he)
          simpa using this
      _ ≤ x.length * (10 * x.length + 13) := Nat.mul_le_mul_right _ (hts ▸ hk)

/-! ### Membership -/

open Polynomial in
/-- **JOB SHOP WITH `k` JOBS, TOTAL WEIGHTED TARDINESS `J|prec;r_i;n=k|Σw_iT_i` belongs to NP for
every fixed `k ≥ 3`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem jobShopFixedJobsWeightedTardiness_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    jobShopFixedJobsWeightedTardinessDec k ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hL⟩ := jobShopFixedJobsWeightedLateJobs_mem_NP k _hk
  refine ⟨C 2 * (X * (C 10 * X + C 13)) + 1 + p.comp (X + C 2 * (X * (C 10 * X + C 13)) + C 6),
    verify k p R, polyVerify k p hR, fun x => ⟨fun h => ?_, fun ⟨w, _, hv⟩ => ?_⟩⟩
  · obtain ⟨t, hc, hl, hlen⟩ := complete h
    obtain ⟨w, hw, hRw⟩ := (hL (lateInstance x t)).mp hl
    refine ⟨delimit t ++ w, ?_, ?_⟩
    · have hb : (delimit t ++ w).length ≤ 2 * (x.length * (10 * x.length + 13)) + 1 +
          p.eval (x.length + 2 * (x.length * (10 * x.length + 13)) + 6) := by
        have hy := lateInstance_length x t
        have := hw.trans (MetaMathlibExt.TM2Composition.eval_mono p
          (show (lateInstance x t).length ≤ x.length + 2 * (x.length * (10 * x.length + 13)) + 6 by
            omega))
        simp only [List.length_append, length_delimit]
        omega
      refine hb.trans_eq ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp]
    · simp only [verify, firstFrame_delimit, afterFrame_delimit, hc, hRw, decide_eq_true hw,
        Bool.and_self]
  · simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hc, hlen⟩, hr⟩ := hv
    exact sound hc ((hL _).mpr ⟨_, hlen, hr⟩)

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
