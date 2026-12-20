/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# INTEGRAL FLOW WITH BUNDLES belongs to NP

A certificate lists, in the order of the arc list `A` of the instance, a copy of `A` and the flow
`F_k` on each arc `A_k`; for each bundle `(I, c)`, a mask marking the arcs of `A` on `I` and a
slack `e`; and vertex records `(v, I, O, σ, δ)`, where `I` and `O` mark the arcs entering and
leaving `v`, `σ` is the flow into `v` and `δ` the excess of the flow into `v` over the flow out of
`v`. The check `check i c` asks that the copy and the flows run along `A`, that each arc joins two
vertices, is no loop and lies in a bundle, that each endpoint of an arc is the source or has a
vertex record, that the flows on the arcs a mask marks add up with the slack to the capacity of
its bundle, and that each record has `δ = 0`, except at the sink `t`, where `δ ≥ R`, and that `t`
has a record. Masks are checked position by position. The copy of `A` and the flows must be
written in canonical form, since the input may write one number in several ways: then sums are read
by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the flows, and the
frame-multiplicity test `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the copy
says that `A` has no repeated arc.

* `check_sound`: a passing certificate whose copy of `A` has no repeated arc gives a well-formed
  instance with a feasible flow: the flow on `(u, v)` is the sum of the listed flows of the
  positions `k` with `A_k = (u, v)` (`flowOf`).
* `check_complete`: a feasible flow `f` of a well-formed instance gives a passing certificate
  (`certificateOf`), which has at most `200 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`): every flow on an arc is at most the capacity of a bundle holding it.
* `checkRaw`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`); `checkRaw_eq`
  relates it to `check`.
* `integralFlowBundles_mem_NP`: INTEGRAL FLOW WITH BUNDLES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan blocks polyBlocks blocks_frame
  unframeBits unframeBits_encode polyPair polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick lastF)
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Helpers adapted from other modules -/

-- Two declarations further down also follow private declarations of other modules: `checkRaw`
-- reads the raw fields as the private `checkRaw` of `DirectedTwoDisjointConnectingPathsMemNP.lean`
-- does, and `length_bitEncode_list_le` has the same statement and proof as the private
-- `length_bitEncode_le` of `JuosanMemNP.lean`.

-- The raw pair of numbers `p` equals the raw pair of numbers `k`, read on `delimit k ++ p`.
-- Copy of the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean`, which other
-- NP-membership modules copy too.
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

-- The binary value of a bit string `p` has at most `|p| + 1` binary digits. Copy of the private
-- `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`, which other NP-membership modules
-- copy too.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### The check on decoded instances -/

-- The certificate: a copy of the arc list, the flow on each arc in the order of the arc list,
-- a mask and a slack for each bundle, and vertex records `(v, I, O, σ, δ)`.
private abbrev Certificate :=
  List (ℕ × ℕ) × List ℕ × List (List Bool × ℕ) × List (ℕ × List Bool × List Bool × ℕ × ℕ)

-- The mask `M` marks the arcs `a` of `A` with `q a`, position by position.
private def maskOk (A : List (ℕ × ℕ)) (q : ℕ × ℕ → Bool) (M : List Bool) : Bool :=
  decide (A.length = M.length) && (A.zip M).all fun p => q p.1 == p.2

-- An arc `a`: its endpoints are vertices, it is no loop, it lies in a bundle, and each endpoint is
-- the source `s` or has a vertex record.
private def arcOk (n s : ℕ) (B : List (List (ℕ × ℕ) × ℕ))
    (V : List (ℕ × List Bool × List Bool × ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < n) && decide (a.2 < n) && !decide (a.1 = a.2) &&
    B.any (fun b => b.1.any fun e => decide (e = a)) &&
    (decide (a.1 = s) || V.any fun r => decide (r.1 = a.1)) &&
    (decide (a.2 = s) || V.any fun r => decide (r.1 = a.2))

-- A bundle `b = (I, c)` with its record `(M, e)`: `c` is positive, `I` lists arcs of `A`, `M` marks
-- the arcs of `A` on `I`, and the flows `F` on the marked arcs add up with `e` to `c`.
private def bundleOk (A : List (ℕ × ℕ)) (F : List ℕ) (b : List (ℕ × ℕ) × ℕ)
    (r : List Bool × ℕ) : Bool :=
  decide (0 < b.2) && b.1.all (fun a => A.any fun e => decide (e = a)) &&
    maskOk A (fun a => b.1.any fun e => decide (e = a)) r.1 &&
    decide ((pick (F ++ [r.2]) (r.1 ++ [true])).sum = b.2)

-- A vertex record `(v, I, O, σ, δ)`: `I` and `O` mark the arcs of `A` entering and leaving `v`,
-- the flows `F` on the arcs entering `v` add up to `σ`, those on the arcs leaving `v` add up with
-- `δ` to `σ`, and `δ` is at least `R` if `v = t` and `0` otherwise.
private def recordOk (A : List (ℕ × ℕ)) (F : List ℕ) (t R : ℕ)
    (r : ℕ × List Bool × List Bool × ℕ × ℕ) : Bool :=
  maskOk A (fun a => decide (a.2 = r.1)) r.2.1 && maskOk A (fun a => decide (a.1 = r.1)) r.2.2.1 &&
    decide ((pick F r.2.1).sum = r.2.2.2.1) &&
    decide ((pick (F ++ [r.2.2.2.2]) (r.2.2.1 ++ [true])).sum = r.2.2.2.1) &&
    if r.1 = t then !decide (r.2.2.2.2 < R) else decide (r.2.2.2.2 = 0)

-- The check of a certificate against a decoded instance, except that the arc list has no repeated
-- arc.
private def check : IntegralFlowBundlesInstance → Certificate → Bool
  | (n, A, s, t, B, R), (C, F, BR, V) =>
    (decide (C.length = A.length) && (C.zip A).all fun p => decide (p.1 = p.2)) &&
      decide (A.length = F.length) && A.all (arcOk n s B V) &&
      decide (s < n) && decide (t < n) && decide (0 < R) &&
      (decide (B.length = BR.length) && (B.zip BR).all fun p => bundleOk A F p.1 p.2) &&
      V.all (recordOk A F t R) && V.any fun r => decide (r.1 = t)

/-! ### Flows listed along the arcs -/

-- The flow on `(u, v)` given by the flows `F` listed along the arcs `A`: the sum of the `F_k` with
-- `A_k = (u, v)`.
private def flowOf (n : ℕ) (A : List (ℕ × ℕ)) (F : List ℕ) (u v : Fin n) : ℕ :=
  ((A.zip F).map fun p => if p.1 = ((u : ℕ), (v : ℕ)) then p.2 else 0).sum

-- The flow `flowOf` vanishes off the arcs.
private theorem flowOf_eq_zero {n : ℕ} {A : List (ℕ × ℕ)} (F : List ℕ) {u v : Fin n}
    (h : ((u : ℕ), (v : ℕ)) ∉ A) : flowOf n A F u v = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  refine ite_eq_right fun he => h ?_
  rw [← he]
  exact (List.of_mem_zip hp).1

-- Summed over the pairs of vertices satisfying `Q`, `flowOf` gives the listed flows of the arcs
-- satisfying `Q`.
private theorem sum_flowOf {n : ℕ} {A : List (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n)
    (F : List ℕ) (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
    ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => Q ((e.1 : ℕ), (e.2 : ℕ))),
        flowOf n A F e.1 e.2 =
      ((A.zip F).map fun p => if Q p.1 then p.2 else 0).sum := by
  unfold flowOf
  have hZ : ∀ p ∈ A.zip F, p.1.1 < n ∧ p.1.2 < n := fun p hp => hA p.1 (List.of_mem_zip hp).1
  generalize A.zip F = Z at hZ ⊢
  induction Z with
  | nil => simp
  | cons p Z ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih fun q hq => hZ q (List.mem_cons_of_mem p hq)]
    congr 1
    obtain ⟨h₁, h₂⟩ := hZ p List.mem_cons_self
    have hiff (e : Fin n × Fin n) :
        p.1 = ((e.1 : ℕ), (e.2 : ℕ)) ↔ ((⟨p.1.1, h₁⟩, ⟨p.1.2, h₂⟩) : Fin n × Fin n) = e := by
      obtain ⟨⟨a, b⟩, x⟩ := p
      obtain ⟨u, v⟩ := e
      simp only [Prod.mk.injEq, Fin.ext_iff]
    simp only [hiff, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

-- Sums of a flow over the arcs entering and leaving a vertex, as sums over filtered pairs.
private theorem sum_in_eq_filter {n : ℕ} (g : Fin n → Fin n → ℕ) (v : Fin n) :
    ∑ u, g u v = ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => (e.2 : ℕ) = v), g e.1 e.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.val_inj]

private theorem sum_out_eq_filter {n : ℕ} (g : Fin n → Fin n → ℕ) (v : Fin n) :
    ∑ w, g v w = ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => (e.1 : ℕ) = v), g e.1 e.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [Fin.val_inj]

-- A mask along `A` picks from `F` the flows of the marked arcs.
private theorem sum_pick_map (q : ℕ × ℕ → Bool) :
    ∀ (A : List (ℕ × ℕ)) (F : List ℕ),
      (pick F (A.map q)).sum = ((A.zip F).map fun p => if q p.1 then p.2 else 0).sum
  | [], F => by
    induction F with
    | nil => rfl
    | cons x F ih => simpa [pick] using ih
  | _ :: _, [] => rfl
  | a :: A, x :: F => by
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons]
    simp [sum_pick_map q A F]

private theorem sum_pick_map_decide (Q : ℕ × ℕ → Prop) [DecidablePred Q] (A : List (ℕ × ℕ))
    (F : List ℕ) :
    (pick F (A.map fun a => decide (Q a))).sum =
      ((A.zip F).map fun p => if Q p.1 then p.2 else 0).sum := by
  rw [sum_pick_map]
  simp only [decide_eq_true_eq]

-- `pick` on concatenated numbers and masks, when the first mask covers the first numbers.
private theorem pick_append {bs : List ℕ} {w' : List Bool} :
    ∀ {as : List ℕ} {w : List Bool}, as.length = w.length →
      pick (as ++ bs) (w ++ w') = pick as w ++ pick bs w'
  | [], [], _ => rfl
  | a :: as, x :: w, h => by
    have h' : as.length = w.length := by simpa using h
    cases x <;> simp [pick, pick_append h']

private theorem sum_pick_append_one {F : List ℕ} {M : List Bool} (h : F.length = M.length)
    (e : ℕ) : (pick (F ++ [e]) (M ++ [true])).sum = (pick F M).sum + e := by
  rw [pick_append h]
  simp [pick]

-- A mask that passes `maskOk` is the map of its test along the arcs, and conversely.
private theorem eq_map_of_maskOk {q : ℕ × ℕ → Bool} :
    ∀ {A : List (ℕ × ℕ)} {M : List Bool}, maskOk A q M = true → M = A.map q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [maskOk] at h
  | _ :: _, [], h => by simp [maskOk] at h
  | a :: A, m :: M, h => by
    simp only [maskOk, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hl, ha, hz⟩ := h
    have hM : maskOk A q M = true := by simp [maskOk, hl, hz]
    rw [List.map_cons, ha, eq_map_of_maskOk hM]

private theorem maskOk_map (q : ℕ × ℕ → Bool) (A : List (ℕ × ℕ)) : maskOk A q (A.map q) = true := by
  simp only [maskOk, List.length_map, decide_true, Bool.true_and, List.all_eq_true]
  intro p hp
  rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at hp
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
  simp

/-! ### Soundness -/

-- An entry of the first of two lists of equal length has a partner in their zip.
private theorem exists_mem_zip {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length)
    {a : α} (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip l' := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  refine ⟨l'[k]'(h ▸ hk), ?_⟩
  have hz : k < (l.zip l').length := by rw [List.length_zip, ← h, Nat.min_self]; exact hk
  simpa using List.getElem_mem hz

-- Soundness: a passing certificate whose copy of the arc list has no repeated arc gives a
-- well-formed instance with a feasible flow.
private theorem check_sound {i : IntegralFlowBundlesInstance} {c : Certificate}
    (h : check i c = true) (hC : c.1.Nodup) : WellFormed i ∧ IntegralFlowBundlesFeasible i := by
  obtain ⟨n, A, s, t, B, R⟩ := i
  obtain ⟨C, F, BR, V⟩ := c
  dsimp only [WellFormed, IntegralFlowBundlesFeasible]
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hCl, hCz⟩, hFl⟩, harcs⟩, hs⟩, ht⟩, hR⟩, ⟨hBl, hBz⟩⟩, hV⟩, hVt⟩ := h
  simp only [decide_eq_true_eq, List.all_eq_true] at hCl hCz hFl harcs hs ht hR hBl hBz hV
  have hCA : C = A := by
    have : List.Forall₂ (· = ·) C A :=
      List.forall₂_iff_zip.2 ⟨hCl, fun hp => hCz _ hp⟩
    exact List.forall₂_eq_eq_eq ▸ this
  subst hCA
  dsimp only at hC
  simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.or_eq_true] at harcs
  have hA : ∀ a ∈ C, a.1 < n ∧ a.2 < n := fun a ha =>
    ⟨(harcs a ha).1.1.1.1.1, (harcs a ha).1.1.1.1.2⟩
  -- The bundles.
  have hbund : ∀ b ∈ B, ∃ r ∈ BR, bundleOk C F b r = true := fun b hb => by
    obtain ⟨r, hr⟩ := exists_mem_zip hBl hb
    exact ⟨r, (List.of_mem_zip hr).2, hBz _ hr⟩
  -- The vertex records.
  have hrec : ∀ r ∈ V, ((C.zip F).map fun p => if p.1.2 = r.1 then p.2 else 0).sum = r.2.2.2.1 ∧
      ((C.zip F).map fun p => if p.1.1 = r.1 then p.2 else 0).sum + r.2.2.2.2 = r.2.2.2.1 ∧
      (r.1 = t → R ≤ r.2.2.2.2) ∧ (r.1 ≠ t → r.2.2.2.2 = 0) := fun r hr => by
    have h := hV r hr
    simp only [recordOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hI, hO⟩, hσ⟩, hδ⟩, hif⟩ := h
    rw [eq_map_of_maskOk hI, sum_pick_map_decide (fun a => a.2 = r.1)] at hσ
    rw [eq_map_of_maskOk hO, sum_pick_append_one (by simp [hFl]),
      sum_pick_map_decide (fun a => a.1 = r.1)] at hδ
    refine ⟨hσ, hδ, fun he => ?_, fun he => ?_⟩
    · simpa [he] using hif
    · simpa [he] using hif
  -- Flows into and out of a vertex, as listed flows.
  have hin (v : Fin n) : ∑ u, flowOf n C F u v =
      ((C.zip F).map fun p => if p.1.2 = (v : ℕ) then p.2 else 0).sum := by
    rw [sum_in_eq_filter]
    exact sum_flowOf hA F (fun a => a.2 = (v : ℕ))
  have hout (v : Fin n) : ∑ w, flowOf n C F v w =
      ((C.zip F).map fun p => if p.1.1 = (v : ℕ) then p.2 else 0).sum := by
    rw [sum_out_eq_filter]
    exact sum_flowOf hA F (fun a => a.1 = (v : ℕ))
  refine ⟨⟨⟨hC, fun a ha => ⟨(hA a ha).1, (hA a ha).2, (harcs a ha).1.1.1.2⟩⟩, hs, ht,
    fun b hb => ?_, fun a ha => ?_, hR⟩, hs, ht, flowOf n C F, fun u v huv => flowOf_eq_zero F huv,
    fun b hb => ?_, fun v hvs hvt => ?_, ?_⟩
  · obtain ⟨r, -, hr⟩ := hbund b hb
    simp only [bundleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at hr
    refine ⟨fun a ha => ?_, hr.1.1.1⟩
    obtain ⟨e, he, rfl⟩ := hr.1.1.2 a ha
    exact he
  · obtain ⟨b, hb, e, he, rfl⟩ := (harcs a ha).1.1.2
    exact ⟨b, hb, he⟩
  · obtain ⟨r, -, hr⟩ := hbund b hb
    simp only [bundleOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨-, hM⟩, hsum⟩ := hr
    rw [eq_map_of_maskOk hM, sum_pick_append_one (by simp [hFl]), sum_pick_map] at hsum
    have hb' : bundleFlow b.1 (flowOf n C F) =
        ((C.zip F).map fun p => if p.1 ∈ b.1 then p.2 else 0).sum :=
      sum_flowOf hA F (· ∈ b.1)
    have he : ((C.zip F).map fun p => if (b.1.any fun e => decide (e = p.1)) = true then p.2
        else 0) = ((C.zip F).map fun p => if p.1 ∈ b.1 then p.2 else 0) := by
      simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]
    rw [hb', ← he]
    omega
  · rw [hin, hout]
    have hvs' : (v : ℕ) ≠ s := fun h => hvs (Fin.ext h)
    have hvt' : (v : ℕ) ≠ t := fun h => hvt (Fin.ext h)
    by_cases hr : ∃ r ∈ V, r.1 = (v : ℕ)
    · obtain ⟨r, hr, hrv⟩ := hr
      obtain ⟨hσ, hδ, -, h0⟩ := hrec r hr
      rw [h0 (hrv ▸ hvt'), Nat.add_zero] at hδ
      rw [hrv] at hσ hδ
      rw [hσ, hδ]
    · have hno : ∀ a ∈ C, a.1 ≠ (v : ℕ) ∧ a.2 ≠ (v : ℕ) := fun a ha => by
        obtain ⟨⟨-, h₁⟩, h₂⟩ := harcs a ha
        refine ⟨fun he => ?_, fun he => ?_⟩
        · rcases h₁ with h₁ | ⟨r, hr', hra⟩
          · exact hvs' (he ▸ h₁)
          · exact hr ⟨r, hr', hra.trans he⟩
        · rcases h₂ with h₂ | ⟨r, hr', hra⟩
          · exact hvs' (he ▸ h₂)
          · exact hr ⟨r, hr', hra.trans he⟩
      have hz (j : ℕ × ℕ → ℕ) (hj : ∀ a ∈ C, j a ≠ (v : ℕ)) :
          ((C.zip F).map fun p => if j p.1 = (v : ℕ) then p.2 else 0).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          rw [ite_eq_right (hj p.1 (List.of_mem_zip hp).1)]
      rw [hz Prod.snd fun a ha => (hno a ha).2, hz Prod.fst fun a ha => (hno a ha).1]
  · simp only [List.any_eq_true, decide_eq_true_eq] at hVt
    obtain ⟨r, hr, hrt⟩ := hVt
    obtain ⟨hσ, hδ, hR', -⟩ := hrec r hr
    have hRδ := hR' hrt
    rw [hrt] at hσ hδ
    have h1 := hin ⟨t, ht⟩
    have h2 := hout ⟨t, ht⟩
    simp only at h1 h2
    rw [← Nat.cast_sum, ← Nat.cast_sum, h1, h2]
    omega

/-! ### Completeness -/

-- The flow of `f` on a pair of numbers, `0` off the vertices.
private def flowAt {n : ℕ} (f : Fin n → Fin n → ℕ) (a : ℕ × ℕ) : ℕ :=
  if h : a.1 < n ∧ a.2 < n then f ⟨a.1, h.1⟩ ⟨a.2, h.2⟩ else 0

-- Listed along the arcs, the flows of a flow `f` that vanishes off the arcs give back `f`.
private theorem flowOf_map_flowAt {n : ℕ} {A : List (ℕ × ℕ)} (hnd : A.Nodup)
    (f : Fin n → Fin n → ℕ) (hf : ∀ u v : Fin n, ((u : ℕ), (v : ℕ)) ∉ A → f u v = 0) :
    flowOf n A (A.map (flowAt f)) = f := by
  funext u v
  unfold flowOf
  rw [← List.map_prod_left_eq_zip, List.map_map, ← List.sum_toFinset _ hnd]
  simp only [Function.comp_def]
  rw [Finset.sum_ite_eq']
  by_cases hm : ((u : ℕ), (v : ℕ)) ∈ A
  · rw [ite_eq_left (List.mem_toFinset.2 hm), flowAt, dite_eq_left ⟨u.isLt, v.isLt⟩]
  · rw [ite_eq_right (mt List.mem_toFinset.1 hm), hf u v hm]

-- The vertex record of `v` with excess `δ`, for the flows `F` listed along the arcs `A`.
private def recordOf (A : List (ℕ × ℕ)) (F : List ℕ) (v δ : ℕ) :
    ℕ × List Bool × List Bool × ℕ × ℕ :=
  (v, A.map (fun a => decide (a.2 = v)), A.map (fun a => decide (a.1 = v)),
    (pick F (A.map fun a => decide (a.2 = v))).sum, δ)

-- The record of a bundle `b`, for the flows `F` listed along the arcs `A`.
private def bundleRecordOf (A : List (ℕ × ℕ)) (F : List ℕ) (b : List (ℕ × ℕ) × ℕ) :
    List Bool × ℕ :=
  (A.map (fun a => b.1.any fun e => decide (e = a)),
    b.2 - (pick F (A.map fun a => b.1.any fun e => decide (e = a))).sum)

-- The certificate of the flows `F` listed along the arcs of an instance.
private def certificateOf (i : IntegralFlowBundlesInstance) (F : List ℕ) : Certificate :=
  (i.2.1, F, i.2.2.2.2.1.map (bundleRecordOf i.2.1 F),
    ((i.2.1.flatMap fun a => [a.1, a.2]).filter fun v =>
        !decide (v = i.2.2.1) && !decide (v = i.2.2.2.1)).map (fun v => recordOf i.2.1 F v 0) ++
      [recordOf i.2.1 F i.2.2.2.1 ((pick F (i.2.1.map fun a => decide (a.2 = i.2.2.2.1))).sum -
        (pick F (i.2.1.map fun a => decide (a.1 = i.2.2.2.1))).sum)])

-- Completeness: a feasible flow of a well-formed instance gives a passing certificate.
private theorem check_complete {n : ℕ} {A : List (ℕ × ℕ)} {s t : ℕ}
    {B : List (List (ℕ × ℕ) × ℕ)} {R : ℕ} (hw : WellFormed (n, A, s, t, B, R)) (hs : s < n)
    (ht : t < n) {f : Fin n → Fin n → ℕ}
    (hzero : ∀ u v : Fin n, ((u : ℕ), (v : ℕ)) ∉ A → f u v = 0)
    (hcap : ∀ b ∈ B, bundleFlow b.1 f ≤ b.2)
    (hcons : ∀ v : Fin n, v ≠ ⟨s, hs⟩ → v ≠ ⟨t, ht⟩ → ∑ u, f u v = ∑ w, f v w)
    (hreq : (R : ℤ) ≤ (∑ u, (f u ⟨t, ht⟩ : ℤ)) - ∑ w, (f ⟨t, ht⟩ w : ℤ)) :
    check (n, A, s, t, B, R) (certificateOf (n, A, s, t, B, R) (A.map (flowAt f))) = true := by
  obtain ⟨⟨hnd, hA⟩, -, -, hB, hcov, hR⟩ := hw
  dsimp only at hnd hA hB hcov hR
  set F := A.map (flowAt f) with hF
  have hA' : ∀ a ∈ A, a.1 < n ∧ a.2 < n := fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩
  have hflow := flowOf_map_flowAt hnd f hzero
  have hFl : A.length = F.length := by simp [hF]
  -- Listed flows into and out of a vertex.
  have hin (v : Fin n) : (pick F (A.map fun a => decide (a.2 = (v : ℕ)))).sum = ∑ u, f u v := by
    rw [← hflow, sum_in_eq_filter, sum_flowOf hA' F (fun a => a.2 = (v : ℕ)), sum_pick_map]
    simp only [decide_eq_true_eq]
  have hout (v : Fin n) : (pick F (A.map fun a => decide (a.1 = (v : ℕ)))).sum = ∑ w, f v w := by
    rw [← hflow, sum_out_eq_filter, sum_flowOf hA' F (fun a => a.1 = (v : ℕ)), sum_pick_map]
    simp only [decide_eq_true_eq]
  -- The record of the sink.
  have hint := hin ⟨t, ht⟩
  have hott := hout ⟨t, ht⟩
  dsimp only at hint hott
  have htle : (pick F (A.map fun a => decide (a.1 = t))).sum + R ≤
      (pick F (A.map fun a => decide (a.2 = t))).sum := by
    rw [hint, hott]
    have h := hreq
    rw [← Nat.cast_sum, ← Nat.cast_sum] at h
    omega
  simp only [check, certificateOf, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by simp, ?_⟩, by simp [hF]⟩, ?_⟩, decide_eq_true hs⟩, decide_eq_true ht⟩,
    decide_eq_true hR⟩, ⟨by simp, ?_⟩⟩, ?_⟩, ?_⟩
  · rw [List.zip_eq_zipWith, List.zipWith_self, List.all_eq_true]
    intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    simp
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨hn₁, hn₂, hne⟩ := hA a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    have hrec (u : ℕ) (hu : u ∈ [a.1, a.2]) : u = s ∨
        ∃ r ∈ ((A.flatMap fun a => [a.1, a.2]).filter fun v =>
          !decide (v = s) && !decide (v = t)).map (fun v => recordOf A F v 0) ++
            [recordOf A F t ((pick F (A.map fun a => decide (a.2 = t))).sum -
              (pick F (A.map fun a => decide (a.1 = t))).sum)],
          r.1 = u := by
      by_cases hus : u = s
      · exact Or.inl hus
      by_cases hut : u = t
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl),
          by simp [recordOf, hut]⟩
      · refine Or.inr ⟨recordOf A F u 0, List.mem_append_left _ (List.mem_map.2 ⟨u, ?_, rfl⟩),
          by simp [recordOf]⟩
        simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨⟨a, ha, hu⟩, hus, hut⟩
    simp only [arcOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨hn₁, hn₂⟩, hne⟩, ⟨b, hb, a, hab, rfl⟩⟩, hrec a.1 (by simp)⟩, hrec a.2 (by simp)⟩
  · rw [← List.map_prod_left_eq_zip, List.all_eq_true]
    intro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hbA, hc⟩ := hB b hb
    have hmask : (pick F (A.map fun a => b.1.any fun e => decide (e = a))).sum =
        bundleFlow b.1 f := by
      rw [← hflow, bundleFlow, sum_flowOf hA' F (· ∈ b.1), sum_pick_map]
      simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right]
    have hle := hcap b hb
    rw [bundleRecordOf]
    simp only [bundleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨hc, fun a ha => ⟨a, hbA a ha, rfl⟩⟩, maskOk_map _ A⟩, ?_⟩
    rw [sum_pick_append_one (by simp [hFl]), hmask]
    omega
  · rw [List.all_eq_true]
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hv
      obtain ⟨⟨a, ha, hva⟩, hvs, hvt⟩ := hv
      have hvn : v < n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hva
        rcases hva with rfl | rfl
        · exact (hA a ha).1
        · exact (hA a ha).2.1
      have hc := hcons ⟨v, hvn⟩ (fun h => hvs (Fin.mk.inj h)) (fun h => hvt (Fin.mk.inj h))
      have h1 := hin ⟨v, hvn⟩
      have h2 := hout ⟨v, hvn⟩
      dsimp only at h1 h2
      rw [recordOf]
      simp only [recordOk, Bool.and_eq_true, decide_eq_true_eq, maskOk_map, ite_eq_right hvt,
        and_true, true_and]
      rw [sum_pick_append_one (by simp [hFl]), Nat.add_zero, h1, h2, hc]
    · rw [List.mem_singleton] at hr
      subst hr
      rw [recordOf]
      simp only [recordOk, Bool.and_eq_true, decide_eq_true_eq, maskOk_map, ite_true,
        Bool.not_eq_true', decide_eq_false_iff_not, not_lt, true_and]
      rw [sum_pick_append_one (by simp [hFl])]
      omega
  · rw [List.any_eq_true]
    exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), by simp [recordOf]⟩

/-! ### The check on raw bit strings -/

-- The vertex record `r` is a record of the vertex `u`: read on `delimit u ++ r`.
private def recordForRaw (u r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat u)

-- An arc `a`, read on `delimit (delimit N ++ (delimit S ++ (delimit B ++ V))) ++ a`.
private def arcOkRaw (c a : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame a) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame a) = decodeNat (afterFrame a)) &&
    anyF (fun e b => anyF pairEqRaw e (firstFrame b)) a (firstFrame (afterFrame (afterFrame c))) &&
    (decide (decodeNat (firstFrame a) = decodeNat (firstFrame (afterFrame c))) ||
      anyF recordForRaw (firstFrame a) (afterFrame (afterFrame (afterFrame c)))) &&
    (decide (decodeNat (afterFrame a) = decodeNat (firstFrame (afterFrame c))) ||
      anyF recordForRaw (afterFrame a) (afterFrame (afterFrame (afterFrame c))))

-- The mask bit `m` of the arc `a` says whether `a` lies on the arc list `I`: read on
-- `delimit I ++ (delimit a ++ m)`.
private def bundleBitRaw (I a m : List Bool) : Bool := anyF pairEqRaw a I == m.headD false

-- The mask bit `m` of the arc `a` says whether `a` enters the vertex `v`: read on
-- `delimit v ++ (delimit a ++ m)`.
private def headBitRaw (v a m : List Bool) : Bool :=
  decide (decodeNat (afterFrame a) = decodeNat v) == m.headD false

-- The mask bit `m` of the arc `a` says whether `a` leaves the vertex `v`: read on
-- `delimit v ++ (delimit a ++ m)`.
private def tailBitRaw (v a m : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat v) == m.headD false

-- A bundle `b` with its record `r`, read on `delimit (delimit A ++ G) ++ (delimit b ++ r)`, where
-- `G` lists the flows.
private def bundleOkRaw (c b r : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat (afterFrame b)) &&
    allF (fun A a => anyF pairEqRaw a A) (firstFrame c) (firstFrame b) &&
    all2 bundleBitRaw (firstFrame b) (firstFrame c) (firstFrame r) &&
    ssCheck (delimit (normalizeNat (afterFrame b)) ++
      (afterFrame c ++ delimit (normalizeNat (afterFrame r))))
      (unframeBits (firstFrame r) ++ [true])

-- A vertex record with the fields `v`, `I`, `O`, `σ` and `δ`, against the arcs `A`, the flows `G`,
-- the sink `T` and the requirement `R`.
private def recordFieldsRaw (A G T R v I O σ δ : List Bool) : Bool :=
  all2 headBitRaw v A I && all2 tailBitRaw v A O &&
    ssCheck (delimit (normalizeNat σ) ++ G) (unframeBits I) &&
    ssCheck (delimit (normalizeNat σ) ++ (G ++ delimit (normalizeNat δ)))
      (unframeBits O ++ [true]) &&
    if decide (decodeNat v = decodeNat T) then !decide (decodeNat δ < decodeNat R)
    else decide (decodeNat δ = decodeNat [])

-- A vertex record `r`, read on `delimit (delimit A ++ (delimit G ++ (delimit T ++ R))) ++ r`.
private def recordOkRaw (c r : List Bool) : Bool :=
  recordFieldsRaw (firstFrame c) (firstFrame (afterFrame c))
    (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c)))
    (firstFrame r) (firstFrame (afterFrame r)) (firstFrame (afterFrame (afterFrame r)))
    (firstFrame (afterFrame (afterFrame (afterFrame r))))
    (afterFrame (afterFrame (afterFrame (afterFrame r))))

-- A raw pair of numbers `c`, both written in canonical form: read on `delimit [] ++ c`.
private def canonPairRaw (_ c : List Bool) : Bool :=
  !lastF false (firstFrame c) && !lastF false (afterFrame c)

-- The check on the raw fields of an instance and a certificate, except for decoding and for the
-- tests of `canonRaw`.
private def fieldsRaw (N A S T B R C F BR V : List Bool) : Bool :=
  all2 (fun _ c a => pairEqRaw a c) [] C A && all2 (fun _ _ _ => true) [] A F &&
    allF arcOkRaw (delimit N ++ (delimit S ++ (delimit B ++ V))) A &&
    decide (decodeNat S < decodeNat N) && decide (decodeNat T < decodeNat N) &&
    decide (decodeNat [] < decodeNat R) &&
    all2 bundleOkRaw (delimit A ++ F) B BR &&
    allF recordOkRaw (delimit A ++ (delimit F ++ (delimit T ++ R))) V &&
    anyF recordForRaw T V

-- The tests on the copy `C` of the arc list and on the flows `F`: both are written in canonical
-- form, and `C` has no repeated frame.
private def canonRaw (C F : List Bool) : Bool :=
  allF canonPairRaw [] C && countCheck false C [true, true] && allF (fun _ p => !lastF false p) [] F

-- The check on a raw instance `x` and a raw certificate `w`: both decode, the copy of the arc list
-- and the flows are written in canonical form, the copy has no repeated frame, and the check
-- passes. It reads the raw fields as the private `checkRaw` of
-- `DirectedTwoDisjointConnectingPathsMemNP.lean` does.
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := IntegralFlowBundlesInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    canonRaw (firstFrame w) (firstFrame (afterFrame w)) &&
    fieldsRaw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame (afterFrame (afterFrame x))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

/-! ### The raw check reads the decoded instance -/

private theorem pairEqRaw_eq {k p : List Bool} {a b : ℕ × ℕ} (hk : bitDecode k = some a)
    (hp : bitDecode p = some b) : pairEqRaw k p = decide (b = a) := by
  -- The values of the two frames of a raw pair that decodes to `c`.
  have hv (q : List Bool) (c : ℕ × ℕ) (hq : bitDecode q = some c) :
      (decodeNat (firstFrame q), decodeNat (afterFrame q)) = c :=
    Prod.ext (Option.some.inj (decode_pair_fields (a := c.1) (b := c.2) hq).1)
      (Option.some.inj (decode_pair_fields (a := c.1) (b := c.2) hq).2)
  rw [← hv k a hk, ← hv p b hp, pairEqRaw]
  simp only [Prod.mk.injEq, Bool.decide_and]

private theorem anyF_pairEqRaw_eq {L a : List Bool} {l : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hL : bitDecode L = some l) (ha : bitDecode a = some e) :
    anyF pairEqRaw a L = l.any fun e' => decide (e' = e) :=
  anyF_decode hL fun _ _ hb => pairEqRaw_eq ha hb

private theorem recordForRaw_eq {u r : List Bool} {v : ℕ}
    {ρ : ℕ × List Bool × List Bool × ℕ × ℕ} (hu : bitDecode u = some v)
    (hr : bitDecode r = some ρ) : recordForRaw u r = decide (ρ.1 = v) := by
  obtain ⟨hr₁, -⟩ := decode_pair_fields (b := ρ.2) hr
  rw [recordForRaw, Option.some.inj hr₁, Option.some.inj hu]

-- A mask checked bit by bit against the arcs.
private theorem all2_maskOk {P : List Bool → List Bool → List Bool → Bool}
    {c Aw Mw : List Bool} {A : List (ℕ × ℕ)} {M : List Bool} (q : ℕ × ℕ → Bool)
    (hA : bitDecode Aw = some A) (hM : bitDecode Mw = some M)
    (hP : ∀ a m e b, bitDecode a = some e → bitDecode (α := Bool) m = some b →
      P c a m = (q e == b)) :
    all2 P c Aw Mw = maskOk A q M :=
  all2_decode hA hM hP

-- Decoding a list of Booleans reads one Boolean per frame, so a raw list of Booleans that decodes
-- to `M` is the canonical encoding of `M` and unframes to `M`.
private theorem unframeBits_of_decode {m M : List Bool} (h : bitDecode m = some M) :
    unframeBits m = M := by
  change (undelimitBlocks m).bind (List.mapM bitDecode) = some M at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hbs : List.Forall₂ (fun b x => b = bitEncode x) bs M :=
    (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ => bool_eq_of_decode
  have hbs' : List.Forall₂ (· = ·) bs (M.map bitEncode) := List.forall₂_map_right_iff.2 hbs
  rw [List.forall₂_eq_eq_eq] at hbs'
  have hm' : m = bitEncode M := by
    rw [blocks_decode_sound hb, hbs']
    rfl
  rw [hm', unframeBits_encode]

-- A raw list of numbers, each written in canonical form, that decodes to `F` is the canonical
-- encoding of `F`.
private theorem eq_bitEncode_of_canon {Fw : List Bool} {F : List ℕ} (h : bitDecode Fw = some F)
    (hc : allF (fun _ p => !lastF false p) [] Fw = true) : Fw = bitEncode F := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [allF, hbs, List.all_eq_true, Bool.not_eq_true'] at hc
  rw [blocks_decode_sound hbs, encode_decoded_nat_blocks]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff p).2 (hc p hp)]

-- The SUBSET-SUM verifier on the target `c` and the flows `F`, with or without one more number.
private theorem ssCheck_flows (F : List ℕ) (c w : List Bool) :
    ssCheck (delimit (normalizeNat c) ++ bitEncode F) w =
      decide ((pick F w).sum = decodeNat c) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  simp only [BinaryNatEncoding.bitEncode_nat]
  rw [← Cslib.Complexity.Karp.encodeSS, Bool.eq_iff_iff, decide_eq_true_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode]

private theorem ssCheck_flows_one (F : List ℕ) (c d w : List Bool) :
    ssCheck (delimit (normalizeNat c) ++ (bitEncode F ++ delimit (normalizeNat d))) w =
      decide ((pick (F ++ [decodeNat d]) w).sum = decodeNat c) := by
  have he : bitEncode F ++ delimit (normalizeNat d) =
      (F ++ [decodeNat d]).flatMap fun a => delimit (encodeNat a) := by
    rw [List.flatMap_append, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    simp
  rw [he, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    ← Cslib.Complexity.Karp.encodeSS, Bool.eq_iff_iff, decide_eq_true_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode]

private theorem arcOkRaw_eq {N S Bw Vw a : List Bool} {n s : ℕ} {B : List (List (ℕ × ℕ) × ℕ)}
    {V : List (ℕ × List Bool × List Bool × ℕ × ℕ)} {e : ℕ × ℕ} (hN : decodeNat N = n)
    (hS : decodeNat S = s) (hB : bitDecode Bw = some B) (hV : bitDecode Vw = some V)
    (ha : bitDecode a = some e) :
    arcOkRaw (delimit N ++ (delimit S ++ (delimit Bw ++ Vw))) a = arcOk n s B V e := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  have hb : anyF (fun e b => anyF pairEqRaw e (firstFrame b)) a Bw =
      B.any fun b => b.1.any fun e' => decide (e' = (e₁, e₂)) :=
    anyF_decode hB fun b ⟨I, c⟩ hb => anyF_pairEqRaw_eq (decode_pair_fields hb).1 ha
  simp only [arcOkRaw, firstFrame_delimit, afterFrame_delimit, hb,
    anyF_decode hV fun r ρ hr => recordForRaw_eq ha₁ hr,
    anyF_decode hV fun r ρ hr => recordForRaw_eq ha₂ hr, Option.some.inj ha₁,
    Option.some.inj ha₂, hN, hS, arcOk]

private theorem bundleOkRaw_eq {Aw b r : List Bool} {A : List (ℕ × ℕ)} {F : List ℕ}
    {β : List (ℕ × ℕ) × ℕ} {ρ : List Bool × ℕ} (hA : bitDecode Aw = some A)
    (hb : bitDecode b = some β) (hr : bitDecode r = some ρ) :
    bundleOkRaw (delimit Aw ++ bitEncode F) b r = bundleOk A F β ρ := by
  obtain ⟨I, c⟩ := β
  obtain ⟨M, e⟩ := ρ
  obtain ⟨hI, hc⟩ := decode_pair_fields hb
  obtain ⟨hM, he⟩ := decode_pair_fields hr
  have hmask : all2 bundleBitRaw (firstFrame b) Aw (firstFrame r) =
      maskOk A (fun a => I.any fun e' => decide (e' = a)) M :=
    all2_maskOk _ hA hM fun a m e' x ha hm => by
      rw [bundleBitRaw, anyF_pairEqRaw_eq hI ha, bool_eq_of_decode hm, List.headD_cons]
  simp only [bundleOkRaw, firstFrame_delimit, afterFrame_delimit, hmask,
    allF_decode (P := fun A a => anyF pairEqRaw a A) (c := Aw) hI fun a e' ha =>
      anyF_pairEqRaw_eq hA ha, ssCheck_flows_one,
    unframeBits_of_decode hM, Option.some.inj hc, Option.some.inj he,
    (decodeNat_eq_zero_iff []).2 rfl, bundleOk]

private theorem recordOkRaw_eq {Aw T R r : List Bool} {A : List (ℕ × ℕ)} {F : List ℕ}
    {t R' : ℕ} {ρ : ℕ × List Bool × List Bool × ℕ × ℕ} (hA : bitDecode Aw = some A)
    (hT : decodeNat T = t) (hR : decodeNat R = R') (hr : bitDecode r = some ρ) :
    recordOkRaw (delimit Aw ++ (delimit (bitEncode F) ++ (delimit T ++ R))) r =
      recordOk A F t R' ρ := by
  obtain ⟨v, I, O, σ, δ⟩ := ρ
  obtain ⟨hv, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hI, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hO, hr₃⟩ := decode_pair_fields hr₂
  obtain ⟨hσ, hδ⟩ := decode_pair_fields hr₃
  have hin : all2 headBitRaw (firstFrame r) Aw (firstFrame (afterFrame r)) =
      maskOk A (fun a => decide (a.2 = v)) I :=
    all2_maskOk _ hA hI fun a m e' x ha hm => by
      rw [headBitRaw, Option.some.inj (decode_pair_fields (a := e'.1) ha).2, Option.some.inj hv,
        bool_eq_of_decode hm, List.headD_cons]
  have hout : all2 tailBitRaw (firstFrame r) Aw (firstFrame (afterFrame (afterFrame r))) =
      maskOk A (fun a => decide (a.1 = v)) O :=
    all2_maskOk _ hA hO fun a m e' x ha hm => by
      rw [tailBitRaw, Option.some.inj (decode_pair_fields (b := e'.2) ha).1, Option.some.inj hv,
        bool_eq_of_decode hm, List.headD_cons]
  simp only [recordOkRaw, recordFieldsRaw, firstFrame_delimit, afterFrame_delimit, hin, hout,
    ssCheck_flows, ssCheck_flows_one, unframeBits_of_decode hI,
    unframeBits_of_decode hO, Option.some.inj hv, Option.some.inj hσ, Option.some.inj hδ, hT, hR,
    (decodeNat_eq_zero_iff []).2 rfl, recordOk, decide_eq_true_eq]

-- On a decoded instance and certificate, the raw check is the test on the copy of the arc list
-- and on the flows, and the check.
private theorem checkRaw_eq {x w : List Bool} {i : IntegralFlowBundlesInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = (canonRaw (firstFrame w) (firstFrame (afterFrame w)) && check i c) := by
  obtain ⟨n, A, s, t, B, R⟩ := i
  obtain ⟨C, F, BR, V⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hS, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hT, hx₄⟩ := decode_pair_fields hx₃
  obtain ⟨hB, hR⟩ := decode_pair_fields hx₄
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hF, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hBR, hV⟩ := decode_pair_fields hw₂
  by_cases hcF : allF (fun _ p => !lastF false p) [] (firstFrame (afterFrame w)) = true
  swap
  · simp [checkRaw, canonRaw, hcF]
  have hFw := eq_bitEncode_of_canon hF hcF
  have hCA := all2_decode (P := fun _ c a => pairEqRaw a c) (c := []) hC hA
    fun c a γ α hc ha => pairEqRaw_eq ha hc
  have hAF : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) (bitEncode F) =
      decide (A.length = F.length) := by
    rw [all2_decode (Q := fun _ _ => true) hA (bitDecode_bitEncode F) fun _ _ _ _ _ _ => rfl]
    simp
  simp only [checkRaw, hx, hw, Option.isSome_some, Bool.true_and, fieldsRaw, hFw, hCA, hAF,
    allF_decode hA fun a e ha => arcOkRaw_eq (Option.some.inj hN) (Option.some.inj hS) hB hV ha,
    all2_decode hB hBR fun b r β ρ hb hr => bundleOkRaw_eq hA hb hr,
    allF_decode hV fun r ρ hr => recordOkRaw_eq hA (Option.some.inj hT) (Option.some.inj hR) hr,
    anyF_decode hV fun r ρ hr => recordForRaw_eq hT hr, Option.some.inj hN, Option.some.inj hS,
    Option.some.inj hT, Option.some.inj hR, (decodeNat_eq_zero_iff []).2 rfl, check]

/-! ### The copy of the arc list -/

-- A raw list of pairs of numbers written in canonical form, with no repeated frame, decodes to a
-- list with no repeated pair.
private theorem nodup_of_raw {C : List Bool} {l : List (ℕ × ℕ)} (h : bitDecode C = some l)
    (hcanon : allF canonPairRaw [] C = true) (hcount : countCheck false C [true, true] = true) :
    l.Nodup := by
  change (undelimitBlocks C).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [allF, hb, List.all_eq_true] at hcanon
  simp only [countCheck, hb, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    List.length_cons, List.length_nil, not_le] at hcount
  have hbs : bs = l.map bitEncode := by
    clear h hb hm hcount
    induction hf with
    | nil => rfl
    | @cons b e bs l hbe _ ih =>
      rw [List.map_cons, ih fun c hc => hcanon c (List.mem_cons_of_mem b hc)]
      congr 1
      obtain ⟨e₁, e₂⟩ := e
      obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hbe
      have hc := hcanon _ List.mem_cons_self
      simp only [canonPairRaw, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
        Bool.not_eq_true'] at hc
      rw [← (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff p).2 hc.1,
        ← (Cslib.Complexity.Karp.SSVerify.encodeNat_decodeNat_iff r).2 hc.2, Option.some.inj hp,
        Option.some.inj hr]
      rfl
  subst hbs
  refine List.Nodup.of_map bitEncode (List.nodup_iff_count_eq_one.2 fun a ha => ?_)
  have h₁ := hcount a ha
  have h₂ := List.count_pos_iff.2 ha
  omega

-- The encodings of a list of pairs with no repeated pair and of a list of numbers pass the tests.
private theorem canonRaw_bitEncode {l : List (ℕ × ℕ)} (hl : l.Nodup) (F : List ℕ) :
    canonRaw (bitEncode l) (bitEncode F) = true := by
  have he : bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl
  have hF : bitEncode F = ((F.map bitEncode).map delimit).flatten := rfl
  have hinj : Function.Injective (bitEncode : ℕ × ℕ → List Bool) :=
    (BitstringEncoding.toEncoding (α := ℕ × ℕ)).encode_injective
  have hnd := List.nodup_iff_count_le_one.1 (hl.map hinj)
  rw [canonRaw, he, hF]
  simp only [allF, countCheck, undelimitBlocks_flatten_delimit, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le]
  refine ⟨⟨?_, fun c _ => by have := hnd c; omega⟩, ?_⟩
  · rintro _ ⟨⟨e₁, e₂⟩, -, rfl⟩
    change canonPairRaw [] (delimit (encodeNat e₁) ++ encodeNat e₂) = true
    simp [canonPairRaw, Cslib.Complexity.Karp.SSVerify.lastF_encodeNat]
  · rintro _ ⟨a, -, rfl⟩
    simp [Cslib.Complexity.Karp.SSVerify.lastF_encodeNat]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil : IsPolyTime fun _ : List Bool => ([] : List Bool) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hone : IsPolyTime fun _ : List Bool => [true] :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]
  have htrue : IsPolyTime fun _ : List Bool => true := by simpa using polyHead hone
  have hNorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  have hSS {P Q : List Bool → List Bool} (hP : IsPolyTime P) (hQ : IsPolyTime Q) :
      IsPolyTime fun s => ssCheck (P s) (Q s) :=
    (polyPair hP hQ).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  -- The test `lastF` is the finite-state scan that remembers whether the last bit read is `false`.
  have hLast {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => lastF false (g s) := by
    have hscan (z : Bool) (p : List Bool) :
        scan (fun (_ b : Bool) => (!b, ([] : List Bool))) (fun z => [z]) z p = [lastF z p] := by
      induction p generalizing z <;> simp [scan, lastF, *]
    have h := polyHead (hg.comp (polyScan (fun (_ b : Bool) => (!b, ([] : List Bool)))
      (fun z => [z]) false))
    simpa [Function.comp_def, hscan] using h
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hMem : IsPolyTime fun s => anyF pairEqRaw (afterFrame s) (firstFrame s) :=
    polyAnyF hPair hA hF
  have hInB : IsPolyTime fun s => anyF pairEqRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    polyAnyF hPair hF (hA.comp hF)
  have hFor : IsPolyTime fun s => recordForRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (hA.comp hF) hF
  -- The arcs.
  have hArc : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) := by
    have hN := hF.comp hF
    have hS := (hF.comp hA).comp hF
    have hB := ((hF.comp hA).comp hA).comp hF
    have hV := ((hF.comp hA).comp hA).comp hA
    have h₁ := hA.comp hF
    have h₂ := hA.comp hA
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt h₁ hN) (polyNatLt h₂ hN)) (polyNotB (polyNatEq h₁ h₂)))
      (polyAnyF (P := fun e b => anyF pairEqRaw e (firstFrame b)) hInB hA hB))
      (combine Bool.or (polyNatEq h₁ hS) (polyAnyF hFor h₁ hV)))
      (combine Bool.or (polyNatEq h₂ hS) (polyAnyF hFor h₂ hV))
  -- The bundles.
  have hBit : IsPolyTime fun s => bundleBitRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyAnyF hPair (hA.comp hF) hF) (polyHead (hA.comp hA))
  have hBundle : IsPolyTime fun s => bundleOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hb := hA.comp hF
    have hr := hA.comp hA
    exact combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt hnil (hb.comp hA))
      (polyAllF (P := fun A a => anyF pairEqRaw a A) hMem (hF.comp hF) (hb.comp hF)))
      (polyAll2 hBit (hb.comp hF) (hF.comp hF) (hr.comp hF)))
      (hSS (polyPack ((hb.comp hA).comp hNorm)
        (polyAppend (hF.comp hA) (((hr.comp hA).comp hNorm).comp polyDelimit)))
        (polyAppend ((hr.comp hF).comp hU) hone))
  -- The vertex records.
  have hHead : IsPolyTime fun s => headBitRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyNatEq ((hA.comp hF).comp hA) hF) (polyHead (hA.comp hA))
  have hTail : IsPolyTime fun s => tailBitRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyNatEq ((hA.comp hF).comp hF) hF) (polyHead (hA.comp hA))
  have hRec : IsPolyTime fun s => recordOkRaw (firstFrame s) (afterFrame s) := by
    have hAw := hF.comp hF
    have hG := (hF.comp hA).comp hF
    have hT := ((hF.comp hA).comp hA).comp hF
    have hR := ((hF.comp hA).comp hA).comp hA
    have hv := hA.comp hF
    have hI := (hA.comp hA).comp hF
    have hO := ((hA.comp hA).comp hA).comp hF
    have hσ := (((hA.comp hA).comp hA).comp hA).comp hF
    have hδ := (((hA.comp hA).comp hA).comp hA).comp hA
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAll2 hHead hv hAw hI) (polyAll2 hTail hv hAw hO))
      (hSS (polyPack (hσ.comp hNorm) hG) (hI.comp hU)))
      (hSS (polyPack (hσ.comp hNorm) (polyAppend hG ((hδ.comp hNorm).comp polyDelimit)))
        (polyAppend (hO.comp hU) hone)))
      (polyIteB (polyNatEq hv hT) (polyNotB (polyNatLt hδ hR)) (polyNatEq hδ hnil))
  -- The whole check.
  have hCanon : IsPolyTime fun s => canonPairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (hLast (hA.comp hF))) (polyNotB (hLast (hA.comp hA)))
  have hCanonNum : IsPolyTime fun s => !lastF false (afterFrame s) := polyNotB (hLast hA)
  have hPairT : IsPolyTime fun s => pairEqRaw (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)) :=
    combine Bool.and (polyNatEq ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
      (polyNatEq ((hA.comp hF).comp hA) ((hA.comp hA).comp hA))
  have hinst : PolyDecodable IntegralFlowBundlesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          polyDecodable_nat)) polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
          (polyDecodable_list polyDecodable_bool) polyDecodable_nat))
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
            (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
              (polyDecodable_list polyDecodable_bool)
              (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))))
  have hN := hX.comp hF
  have hAs := (hX.comp hA).comp hF
  have hS := ((hX.comp hA).comp hA).comp hF
  have hT := (((hX.comp hA).comp hA).comp hA).comp hF
  have hB := ((((hX.comp hA).comp hA).comp hA).comp hA).comp hF
  have hR := ((((hX.comp hA).comp hA).comp hA).comp hA).comp hA
  have hC := hW.comp hF
  have hFw := (hW.comp hA).comp hF
  have hBR := ((hW.comp hA).comp hA).comp hF
  have hV := ((hW.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (combine Bool.and (combine Bool.and (polyAllF hCanon hnil hC)
      ((polyPair hC (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
        (isPolyTime_countCheck false)))
        (polyAllF (P := fun _ p => !lastF false p) hCanonNum hnil hFw)))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and
        (polyAll2 (P := fun _ c a => pairEqRaw a c) hPairT hnil hC hAs)
        (polyAll2 (P := fun _ _ _ => true) htrue hnil hAs hFw))
        (polyAllF hArc (polyPack hN (polyPack hS (polyPack hB hV))) hAs))
        (polyNatLt hS hN)) (polyNatLt hT hN)) (polyNatLt hnil hR))
      (polyAll2 hBundle (polyPack hAs hFw) hB hBR))
      (polyAllF hRec (polyPack hAs (polyPack hFw (polyPack hT hR))) hV))
      (polyAnyF hFor hT hV))

/-! ### The certificate is short -/

-- An encoded list whose entries have encodings of at most `m` bits has at most `|l| (2 m + 1)`
-- bits: each entry is written as a self-delimiting frame. Same statement and proof as the private
-- `length_bitEncode_le` of `JuosanMemNP.lean`.
private theorem length_bitEncode_list_le {α : Type} [BitstringEncoding α] (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * m + 1) fun k hk => ?_).trans (by simp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk
  have := h a ha
  rw [length_delimit]
  omega

-- The certificate of a flow that respects the bundle capacities of a well-formed instance with
-- encoding `x` has at most `200 (|x| + 1)²` bits.
private theorem length_certificateOf_le {x : List Bool} {n : ℕ} {A : List (ℕ × ℕ)} {s t : ℕ}
    {B : List (List (ℕ × ℕ) × ℕ)} {R : ℕ} (hx : bitDecode x = some (n, A, s, t, B, R))
    (hw : WellFormed (n, A, s, t, B, R)) {f : Fin n → Fin n → ℕ}
    (hcap : ∀ b ∈ B, bundleFlow b.1 f ≤ b.2) :
    (bitEncode (certificateOf (n, A, s, t, B, R) (A.map (flowAt f)))).length ≤
      200 * (x.length + 1) ^ 2 := by
  obtain ⟨⟨-, hA⟩, -, ht, -, hcov, -⟩ := hw
  dsimp only at hA ht hcov
  obtain ⟨Np, r₁, ex₁, hNp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Ap, r₂, ex₂, hAp, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Sp, r₃, ex₃, -, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨Tp, r₄, ex₄, -, hr₄⟩ := decoded_pair_parts hr₃
  obtain ⟨Bp, Rp, ex₅, hBp, -⟩ := decoded_pair_parts hr₄
  have hlen : Np.length + Ap.length + Bp.length + 1 ≤ x.length := by
    subst ex₁ ex₂ ex₃ ex₄ ex₅
    simp only [List.length_append, length_delimit]
    omega
  set K := x.length with hK
  -- The numbers of the instance have at most `K` binary digits.
  have hm : A.length ≤ K := (decoded_list_length_le hAp).trans (by omega)
  have hkb : B.length ≤ K := (decoded_list_length_le hBp).trans (by omega)
  have hvK : ∀ v, v < n → v.size ≤ K := fun v hv => by
    have := size_decodeNat_le Np
    rw [Option.some.inj hNp] at this
    exact (Nat.size_le_size hv.le).trans (by omega)
  have hcK : ∀ b ∈ B, b.2.size ≤ K := by
    have hsum := sum_le_of_decode (fun b : List (ℕ × ℕ) × ℕ => b.2.size) (fun q b hq => by
      obtain ⟨I, c⟩ := b
      obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hq
      have := size_decodeNat_le r
      rw [Option.some.inj hr] at this
      simp only [List.length_append, length_delimit]
      omega) hBp
    intro b hb
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b : List (ℕ × ℕ) × ℕ => b.2.size) hb)
    omega
  -- The flows on the arcs are below `2 ^ K`, and their sums below `2 ^ (2 K)`.
  set F := A.map (flowAt f) with hF
  have hfK : ∀ z ∈ F, z < 2 ^ K := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, hb, hab⟩ := hcov a ha
    have h₁ : flowAt f a ≤ bundleFlow b.1 f := by
      rw [flowAt, dite_eq_left ⟨(hA a ha).1, (hA a ha).2.1⟩]
      exact Finset.single_le_sum (f := fun e : Fin n × Fin n => f e.1 e.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ
          ((⟨a.1, (hA a ha).1⟩, ⟨a.2, (hA a ha).2.1⟩) : Fin n × Fin n), hab⟩)
    exact lt_of_le_of_lt (h₁.trans (hcap b hb)) (Nat.size_le.1 (hcK b hb))
  have hsumF : F.sum < 2 ^ (2 * K) := by
    have h₁ : F.sum ≤ F.length * 2 ^ K := by
      simpa using List.sum_le_length_nsmul F (2 ^ K) fun z hz => (hfK z hz).le
    have h₂ : F.length < 2 ^ K := by
      rw [hF, List.length_map]
      exact lt_of_le_of_lt hm Nat.lt_two_pow_self
    calc F.sum ≤ F.length * 2 ^ K := h₁
      _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul_of_pos_right h₂ (Nat.two_pow_pos K)
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  have hpick (M : List Bool) : (pick F M).sum ≤ F.sum :=
    (Cslib.Complexity.Karp.SSVerify.pick_sublist F M).sum_le_sum fun _ _ => Nat.zero_le _
  -- The components of the certificate.
  have hencA : (bitEncode A).length ≤ K * (2 * (3 * K + 1) + 1) := by
    refine (length_bitEncode_list_le A (3 * K + 1) fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ hm)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := hvK a.1 (hA a ha).1
    have := hvK a.2 (hA a ha).2.1
    omega
  have hencF : (bitEncode F).length ≤ K * (2 * K + 1) := by
    refine (length_bitEncode_list_le F K fun z hz => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [hF, List.length_map]; exact hm))
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.2 (hfK z hz)
  have hencB : (bitEncode (B.map (bundleRecordOf A F))).length ≤ K * (2 * (7 * K + 1) + 1) := by
    refine (length_bitEncode_list_le _ (7 * K + 1) fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact hkb))
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    have h₁ : (b.2 - (pick F (A.map fun a => b.1.any fun e => decide (e = a))).sum).size ≤ K :=
      (Nat.size_le_size (Nat.sub_le _ _)).trans (hcK b hb)
    rw [bundleRecordOf]
    change (delimit (bitEncode (A.map fun a => b.1.any fun e => decide (e = a))) ++
      bitEncode (b.2 - (pick F (A.map fun a => b.1.any fun e => decide (e = a))).sum)).length ≤ _
    rw [List.length_append, length_delimit, length_bitEncode_bits, List.length_map,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hrec : ∀ v δ, v < n → δ ≤ (pick F (A.map fun a => decide (a.2 = v))).sum →
      (bitEncode (recordOf A F v δ)).length ≤ 20 * K + 4 := by
    intro v δ hv hδ
    have h₁ := hvK v hv
    have h₂ : (pick F (A.map fun a => decide (a.2 = v))).sum.size ≤ 2 * K :=
      Nat.size_le.2 (lt_of_le_of_lt (hpick _) hsumF)
    have h₃ : δ.size ≤ 2 * K := (Nat.size_le_size hδ).trans h₂
    rw [recordOf]
    change (delimit (bitEncode v) ++ (delimit (bitEncode (A.map fun a => decide (a.2 = v))) ++
      (delimit (bitEncode (A.map fun a => decide (a.1 = v))) ++
        (delimit (bitEncode (pick F (A.map fun a => decide (a.2 = v))).sum) ++
          bitEncode δ)))).length ≤ _
    simp only [List.length_append, length_delimit, length_bitEncode_bits, List.length_map,
      BinaryNatEncoding.length_bitEncode]
    omega
  set V := ((A.flatMap fun a => [a.1, a.2]).filter fun v =>
      !decide (v = s) && !decide (v = t)).map (fun v => recordOf A F v 0) ++
    [recordOf A F t ((pick F (A.map fun a => decide (a.2 = t))).sum -
      (pick F (A.map fun a => decide (a.1 = t))).sum)] with hV
  have hVlen : V.length ≤ 2 * K + 1 := by
    have h₁ := List.length_filter_le (fun v => !decide (v = s) && !decide (v = t))
      (A.flatMap fun a => [a.1, a.2])
    have h₂ : (A.flatMap fun a => [a.1, a.2]).length = 2 * A.length := by
      rw [List.length_flatMap]
      simp [Nat.mul_comm]
    rw [hV, List.length_append, List.length_map, List.length_singleton]
    omega
  have hencV : (bitEncode V).length ≤ (2 * K + 1) * (2 * (20 * K + 4) + 1) := by
    refine (length_bitEncode_list_le V (20 * K + 4) fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ hVlen)
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
      simp only [List.mem_filter, List.mem_flatMap] at hv
      obtain ⟨⟨a, ha, hva⟩, -⟩ := hv
      refine hrec v 0 ?_ (Nat.zero_le _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hva
      rcases hva with rfl | rfl
      · exact (hA a ha).1
      · exact (hA a ha).2.1
    · rw [List.mem_singleton] at hr
      subst hr
      exact hrec t _ ht (Nat.sub_le _ _)
  have he : (bitEncode (certificateOf (n, A, s, t, B, R) F)).length =
      2 * (bitEncode A).length + 1 + (2 * (bitEncode F).length + 1 +
        (2 * (bitEncode (B.map (bundleRecordOf A F))).length + 1 + (bitEncode V).length)) := by
    change (delimit (bitEncode A) ++ (delimit (bitEncode F) ++
      (delimit (bitEncode (B.map (bundleRecordOf A F))) ++ bitEncode V))).length = _
    simp only [List.length_append, length_delimit]
  rw [he]
  nlinarith

/-! ### Membership in NP -/

/-- **INTEGRAL FLOW WITH BUNDLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem integralFlowBundles_mem_NP :
    integralFlowBundlesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, ?_, fun x => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  · cases hx : bitDecode (α := IntegralFlowBundlesInstance) x with
    | none => simp [integralFlowBundlesDec, hx, checkRaw]
    | some i =>
      simp only [integralFlowBundlesDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, hs, ht, f, hzero, hcap, hcons, hreq⟩
        obtain ⟨n, A, s, t, B, R⟩ := i
        refine ⟨bitEncode (certificateOf (n, A, s, t, B, R) (A.map (flowAt f))), ?_, ?_⟩
        · simpa using length_certificateOf_le hx hw hcap
        · have hfe : firstFrame (bitEncode (certificateOf (n, A, s, t, B, R) (A.map (flowAt f)))) =
              bitEncode A := firstFrame_delimit _ _
          have hfe' : firstFrame (afterFrame (bitEncode (certificateOf (n, A, s, t, B, R)
              (A.map (flowAt f))))) = bitEncode (A.map (flowAt f)) := by
            change firstFrame (afterFrame (delimit _ ++ (delimit _ ++ _))) = _
            rw [afterFrame_delimit, firstFrame_delimit]
            rfl
          rw [checkRaw_eq hx (bitDecode_bitEncode _),
            check_complete hw hs ht hzero hcap hcons hreq, Bool.and_true, hfe, hfe']
          exact canonRaw_bitEncode hw.1.1 _
      · rintro ⟨w, -, hv⟩
        change checkRaw x w = true at hv
        cases hw : bitDecode (α := Certificate) w with
        | none => simp [checkRaw, hw] at hv
        | some c =>
          rw [checkRaw_eq hx hw, canonRaw, Bool.and_eq_true, Bool.and_eq_true,
            Bool.and_eq_true] at hv
          obtain ⟨⟨⟨hcanon, hcount⟩, -⟩, hc⟩ := hv
          obtain ⟨C, c'⟩ := c
          exact check_sound hc (nodup_of_raw (decode_pair_fields hw).1 hcanon hcount)

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles
