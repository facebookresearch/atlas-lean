/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KFacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# K-FACILITY LOCATION belongs to NP

A certificate is a pair `(L, B)` of lists of natural numbers: `L` lists facilities, repetitions
allowed, and `B` gives each vertex `v` a lower bound `b_v` on the profit that `v` collects. The
check `check i (L, B)` asks that the instance is well formed, that `L` has exactly `k` entries,
each below `|V|`, that `k ≤ |V|`, and that `B` has one entry per vertex, with `b_v ≤ p(v, f)` for
some `f` in `L`; the verifier also asks that the entries of `B` sum to `K`. Repetitions in `L` do
no harm: the facilities it lists form a set of at most `k ≤ |V|` vertices, and any set of `k`
vertices containing it collects at least as much. Since the bounds may stay below the maxima, a
yes-instance has bounds that sum to exactly `K`, so no comparison of two sums is needed.

* `check_sound`, `check_complete`: a passing certificate whose bounds sum to `K` gives a
  well-formed instance with a set of `k` facilities of total profit at least `K`, and such a set
  gives a passing certificate whose bounds sum to `K`, of at most `9 (|x| + 1)²` bits on an
  encoding `x` (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`checkRaw_eq` relates it to
  `check`), and the sum of the bounds, decided by the SUBSET SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` on the instance with the numbers `B`, the target `K`
  and every number chosen (`sumRaw_sound`, `sumRaw_encode`). It is polynomial-time
  (`polyVerify`).
* `kFacilityLocation_mem_NP`: K-FACILITY LOCATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityLocation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the facilities `L` and the lower bounds `B` on the profits of the
vertices. -/
private abbrev Certificate := List ℕ × List ℕ

/-- A vertex whose profits form the row `row` collects at least `b` at some facility of `L`. -/
private def boundOk (L row : List ℕ) (b : ℕ) : Bool :=
  L.any fun f => decide (f < row.length) && !decide (row.getD f 0 < b)

/-- The check of a certificate against a decoded instance, except for the sum of the bounds. -/
private def check (i : KFacilityLocationInstance) (c : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = i.1.length)) && decide (0 < i.2.2) &&
    decide (c.1.length = i.2.1) && c.1.all (fun f => decide (f < i.1.length)) &&
    (decide (i.2.1 < i.1.length) || decide (i.1.length = i.2.1)) &&
    (decide (i.1.length = c.2.length) && (i.1.zip c.2).all fun p => boundOk c.1 p.1 p.2)

/-- **Soundness.** A certificate that passes the check, with bounds summing to `K`, gives a
well-formed instance with a set of `k` facilities whose total profit is at least `K`. -/
private theorem check_sound {i : KFacilityLocationInstance} {c : Certificate}
    (h : check i c = true) (hs : c.2.sum = i.2.2) :
    WellFormed i ∧ KFacilityLocationFeasible i := by
  classical
  obtain ⟨rows, k, K⟩ := i
  obtain ⟨L, B⟩ := c
  dsimp only at hs
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hsq, hK⟩, hLk⟩, hLn⟩, hkn⟩, hBn, hb⟩ := h
  refine ⟨⟨hsq, hK⟩, ?_⟩
  -- The facilities that `L` lists, grown to a set of exactly `k` facilities.
  set S : Finset (Fin rows.length) := Finset.univ.filter fun f => (f : ℕ) ∈ L with hS
  have hcard : S.card ≤ k := by
    calc S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ L.toFinset.card := Finset.card_le_card fun f hf => by
          simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          obtain ⟨g, hg, rfl⟩ := hf
          exact List.mem_toFinset.2 hg
      _ ≤ L.length := List.toFinset_card_le L
      _ = k := hLk
  obtain ⟨F, hSF, hF⟩ :=
    Finset.exists_superset_card_eq hcard (by simp only [Fintype.card_fin]; omega)
  refine ⟨F, hF, ?_⟩
  have hfor : List.Forall₂ (fun b row => b ≤ F.sup fun f => row.getD f 0) B rows := by
    refine List.Forall₂.flip (List.forall₂_iff_zip.2 ⟨hBn, fun {row b} hp => ?_⟩)
    have hbp := hb (row, b) hp
    simp only [boundOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at hbp
    obtain ⟨f, hfL, -, hle⟩ := hbp
    have hfS : (⟨f, hLn f hfL⟩ : Fin rows.length) ∈ S := by simp [hS, hfL]
    exact hle.trans (Finset.le_sup (f := fun f : Fin rows.length => row.getD f 0) (hSF hfS))
  have hsum := (List.forall₂_map_right_iff (R := (· ≤ ·))
    (f := fun row : List ℕ => F.sup fun f => row.getD f 0)).2 hfor |>.sum_le_sum
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, hs] at hsum
  refine hsum.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
  simp only [profit, List.getD_eq_getElem _ _ v.isLt]

-- Lowering the entries of a list of naturals reaches every sum up to its own.
private theorem exists_forall₂_le_sum_eq :
    ∀ (s : List ℕ) (t : ℕ), t ≤ s.sum →
      ∃ B : List ℕ, List.Forall₂ (· ≤ ·) B s ∧ B.sum = t ∧ ∀ b ∈ B, ∃ a ∈ s, b ≤ a
  | [], t, h => ⟨[], List.Forall₂.nil, by simp at h ⊢; omega, by simp⟩
  | a :: s, t, h => by
    obtain ⟨B, hB, hs, hm⟩ := exists_forall₂_le_sum_eq s (t - min a t) (by simp at h; omega)
    refine ⟨min a t :: B, List.Forall₂.cons (min_le_left _ _) hB,
      by simp only [List.sum_cons, hs]; omega, ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨a, by simp, min_le_left _ _⟩, fun b hb => ?_⟩
    obtain ⟨c, hc, hbc⟩ := hm b hb
    exact ⟨c, by simp [hc], hbc⟩

/-- **Completeness.** A well-formed instance with a set of `k` facilities whose total profit is
at least `K` has a certificate that passes the check, whose bounds sum to `K`, with at most
`|V|` facilities, each below `|V|`, and `|V|` bounds, each at most some profit. -/
private theorem check_complete {i : KFacilityLocationInstance} (hw : WellFormed i)
    (hf : KFacilityLocationFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.2.sum = i.2.2 ∧ c.1.length ≤ i.1.length ∧
      (∀ f ∈ c.1, f < i.1.length) ∧ c.2.length = i.1.length ∧
      ∀ b ∈ c.2, ∃ row ∈ i.1, ∃ e ∈ row, b ≤ e := by
  classical
  obtain ⟨rows, k, K⟩ := i
  obtain ⟨hsq, hK⟩ := hw
  obtain ⟨F, hF, hsum⟩ := hf
  dsimp only at hsq hK hF hsum ⊢
  have hne : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
    omega
  -- The profit that a vertex with profit row `row` collects from `F`.
  set g : List ℕ → ℕ := fun row => F.sup fun f => row.getD f 0 with hg
  have hmax : ∀ row ∈ rows, ∃ f ∈ F, g row = row.getD f 0 ∧ (f : ℕ) < row.length := by
    intro row hrow
    obtain ⟨f, hfF, hfe⟩ := Finset.exists_mem_eq_sup F hne fun f => row.getD f 0
    exact ⟨f, hfF, hfe, (hsq row hrow).symm ▸ f.isLt⟩
  have hs : K ≤ (rows.map g).sum := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    refine hsum.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    simp only [hg, profit, List.getD_eq_getElem _ _ v.isLt]
  obtain ⟨B, hB, hBs, hBm⟩ := exists_forall₂_le_sum_eq (rows.map g) K hs
  have hBr : List.Forall₂ (fun row b => b ≤ g row) rows B :=
    List.Forall₂.flip (R := fun row b => b ≤ g row)
      ((List.forall₂_map_right_iff (R := (· ≤ ·)) (f := g)).1 hB)
  have hlen : B.length = rows.length := by simpa using hB.length_eq
  have hFn : F.card ≤ rows.length := by simpa using Finset.card_le_univ F
  refine ⟨(F.toList.map Fin.val, B), ?_, hBs, by simpa using hFn, ?_, hlen, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hsq, hK⟩, by simpa using hF⟩, fun f hf => ?_⟩, by omega⟩, hlen.symm,
      fun p hp => ?_⟩
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
      exact f.isLt
    · obtain ⟨row, b⟩ := p
      have hle := (List.forall₂_iff_zip.1 hBr).2 hp
      obtain ⟨f, hfF, hfe, hflt⟩ := hmax row (List.of_mem_zip hp).1
      simp only [boundOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact ⟨f, List.mem_map.2 ⟨f, Finset.mem_toList.2 hfF, rfl⟩, hflt, hfe ▸ hle⟩
  · intro f hf
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    exact f.isLt
  · intro b hb
    obtain ⟨a, ha, hba⟩ := hBm b hb
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 ha
    obtain ⟨f, -, hfe, hflt⟩ := hmax row hrow
    refine ⟨row, hrow, row.getD f 0, ?_, hfe ▸ hba⟩
    rw [List.getD_eq_getElem _ _ hflt]
    exact List.getElem_mem hflt

/-! ### The check on raw bit strings -/

/-- A row `r` with as many entries as the matrix `R` has rows, read on `delimit R ++ r`. -/
private def rowOkRaw (R r : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] r R

/-- A facility `f` below the number of rows of the matrix `R`, read on `delimit R ++ f`. -/
private def facilityOkRaw (R f : List Bool) : Bool :=
  frameLt f R

/-- A facility `f` of a row `r` whose entry is at least the bound `b`, read on
`delimit (delimit r ++ b) ++ f`. -/
private def boundAtRaw (c f : List Bool) : Bool :=
  frameLt f (firstFrame c) &&
    !decide (decodeNat (frameAt f (firstFrame c)) < decodeNat (afterFrame c))

/-- `boundOk` on raw bit strings, read on `delimit L ++ delimit r ++ b`. -/
private def boundOkRaw (L r b : List Bool) : Bool :=
  anyF boundAtRaw (delimit r ++ b) L

/-- The check on a raw instance `x` and a raw certificate `w`, except for the sum of the
bounds. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowOkRaw (firstFrame x) (firstFrame x) && !(afterFrame (afterFrame x)).isEmpty &&
    frameCountEq (firstFrame (afterFrame x)) (firstFrame w) &&
    allF facilityOkRaw (firstFrame x) (firstFrame w) &&
    (frameLt (firstFrame (afterFrame x)) (firstFrame x) ||
      frameCountEq (firstFrame (afterFrame x)) (firstFrame x)) &&
    all2 boundOkRaw (firstFrame w) (firstFrame x) (afterFrame w)

/-- The SUBSET SUM verifier on the instance with the raw bounds `Bw` as numbers and the raw
number `Kw`, made canonical, as target, with every number chosen: one mask bit per frame of
`Bw`. -/
private def sumRaw (Kw Bw : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat Kw) ++ Bw)
    (Cslib.Complexity.PolynomialEncoding.StreamScan.marks [true] Bw)

/-- **The verifier.** The instance and the certificate decode, the check passes, and the bounds
sum to `K`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KFacilityLocationInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2 &&
      sumRaw (afterFrame (afterFrame q.1)) (afterFrame q.2)

/-! ### The raw check reads the decoded instance -/

private theorem rowOkRaw_eq {R r : List Bool} {rows : List (List ℕ)} {row : List ℕ}
    (hR : bitDecode R = some rows) (hr : bitDecode r = some row) :
    rowOkRaw R r = decide (row.length = rows.length) := by
  rw [rowOkRaw, all2_decode hr hR (Q := fun _ _ => true) fun _ _ _ _ _ _ => rfl]
  simp

private theorem boundAtRaw_eq {r bw fw : List Bool} {row : List ℕ} {b f : ℕ}
    (hr : bitDecode r = some row) (hb : bitDecode (α := ℕ) bw = some b)
    (hf : bitDecode (α := ℕ) fw = some f) :
    boundAtRaw (delimit r ++ bw) fw = (decide (f < row.length) && !decide (row.getD f 0 < b)) := by
  have ef : decodeNat fw = f := Option.some.inj hf
  have eb : decodeNat bw = b := Option.some.inj hb
  subst ef eb
  simp only [boundAtRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hr]
  by_cases hlt : decodeNat fw < row.length
  · rw [Option.some.inj (frameAt_decode hr hlt), List.getD_eq_getElem _ _ hlt]
  · simp [hlt]

private theorem boundOkRaw_eq {Lw r bw : List Bool} {L row : List ℕ} {b : ℕ}
    (hL : bitDecode Lw = some L) (hr : bitDecode r = some row)
    (hb : bitDecode (α := ℕ) bw = some b) : boundOkRaw Lw r bw = boundOk L row b := by
  rw [boundOkRaw, boundOk, anyF_decode hL fun fw f hf => boundAtRaw_eq hr hb hf]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : KFacilityLocationInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨rows, k, K⟩ := i
  obtain ⟨L, B⟩ := c
  obtain ⟨hR, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hk, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hL, hB⟩ := decode_pair_fields hw
  have ek : decodeNat (firstFrame (afterFrame x)) = k := Option.some.inj hk
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hpos (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
    cases p with
    | nil => simp [show decodeNat [] = 0 from rfl]
    | cons b l =>
      have hne : decodeNat (b :: l) ≠ 0 := fun h => by
        simpa using (decodeNat_eq_zero_iff _).1 h
      simp [Nat.pos_of_ne_zero hne]
  have hfac : ∀ fw f, bitDecode (α := ℕ) fw = some f →
      facilityOkRaw (firstFrame x) fw = decide (f < rows.length) := fun fw f hf => by
    rw [facilityOkRaw, frameLt_decode hR, Option.some.inj hf]
  simp only [checkRaw, check]
  rw [allF_decode hR fun r row hr => rowOkRaw_eq hR hr, hpos, frameCountEq_decode hL,
    allF_decode hL hfac, frameLt_decode hR, frameCountEq_decode hR,
    all2_decode hR hB fun r bw row b hr hb => boundOkRaw_eq hL hr hb, ek, eK]

/-! ### The sum of the bounds -/

-- The canonical encoding of a list of naturals lists the self-delimited binary codes of its
-- entries. Other membership proofs carry the same private glue (and `main` has it only as
-- private or module-private copies); it could become one shared public lemma.
private theorem bitEncode_list_nat (bs : List ℕ) :
    bitEncode bs = bs.flatMap fun a => delimit (encodeNat a) := by
  change ((bs.map encodeNat).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

-- One mask bit per entry of a list of naturals, read on the self-delimited codes of its entries.
private theorem marks_codes (bs : List ℕ) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.marks [true]
      (bs.flatMap fun a => delimit (encodeNat a)) = List.replicate bs.length true := by
  have hm : (bs.map fun a => delimit (encodeNat a)) = (bs.map encodeNat).map delimit := by
    rw [List.map_map]
    rfl
  rw [List.flatMap_def, hm, Cslib.Complexity.PolynomialEncoding.StreamScan.marks_frames,
    List.length_map, List.flatten_replicate_singleton]

/-- A passing SUBSET SUM check of decoded bounds says that they sum to the decoded `K`. -/
private theorem sumRaw_sound {Kw Bw : List Bool} {bs : List ℕ} (hB : bitDecode Bw = some bs)
    (h : sumRaw Kw Bw = true) : bs.sum = decodeNat Kw := by
  unfold sumRaw Cslib.Complexity.Karp.SSVerify.ssCheck at h
  split at h
  · rename_i as t hd
    rw [Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some, Cslib.Complexity.Karp.encodeSS] at hd
    have hu := congrArg undelimit hd
    rw [undelimit_delimit, undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨ht, hBw⟩ := hu
    rw [← hBw, ← bitEncode_list_nat, bitDecode_bitEncode, Option.some.injEq] at hB
    subst hB
    rw [← hBw, marks_codes, Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, beq_iff_eq] at h
    rw [h, ← decode_encodeNat t, ht, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      decode_encodeNat]
  · simp at h

/-- Canonically encoded bounds that sum to the decoded `K` pass the SUBSET SUM check. -/
private theorem sumRaw_encode (Kw : List Bool) {bs : List ℕ} (h : bs.sum = decodeNat Kw) :
    sumRaw Kw (bitEncode bs) = true := by
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat Kw) ++ bitEncode bs =
      Cslib.Complexity.Karp.encodeSS bs (decodeNat Kw) := by
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitEncode_list_nat,
      Cslib.Complexity.Karp.encodeSS]
  rw [sumRaw, he, bitEncode_list_nat, marks_codes, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, h]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) (Cslib.Complexity.isPolyTime_const true)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hA hF
  have hFac : IsPolyTime fun s => facilityOkRaw (firstFrame s) (afterFrame s) :=
    polyFrameLt hA hF
  have hAt : IsPolyTime fun s => boundAtRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hA (hF.comp hF))
      (polyNotB (polyNatLt (polyFrameAt hA (hF.comp hF)) (hF.comp hA)))
  have hBound : IsPolyTime fun s => boundOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hAt (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hR := hX.comp hF
  have hk := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hL := hW.comp hF
  have hB := hW.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hRow hR hR) (polyNotB (hK.comp polyIsEmpty)))
    (polyFrameCountEq hk hL)) (polyAllF hFac hR hL))
    (combine Bool.or (polyFrameLt hk hR) (polyFrameCountEq hk hR))) (polyAll2 hBound hL hR hB)

private theorem polySumRaw {Kf Bf : List Bool → List Bool} (hK : IsPolyTime Kf)
    (hB : IsPolyTime Bf) : IsPolyTime fun s => sumRaw (Kf s) (Bf s) :=
  (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      ((hK.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
        Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit) hB)
    (hB.comp (Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable KFacilityLocationInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyCheckRaw hX hW))
    (polySumRaw ((hX.comp polyAfterFrame).comp polyAfterFrame) (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The binary size of a decoded natural exceeds its payload by at most one bit. The membership
-- proof of CONJUNCTIVE BOOLEAN QUERY carries the same private glue.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- Every entry of a decoded matrix has binary size at most one more than the matrix's raw
payload. -/
private theorem size_entry_le {Rw : List Bool} {rows : List (List ℕ)}
    (hR : bitDecode Rw = some rows) {row : List ℕ} (hrow : row ∈ rows) {e : ℕ} (he : e ∈ row) :
    e.size ≤ Rw.length + 1 := by
  have hinner : ∀ (q : List Bool) (r : List ℕ), bitDecode q = some r →
      (r.map fun e => e.size - 1).sum ≤ q.length := fun q r hq =>
    sum_le_of_decode (fun e => e.size - 1) (fun p e hp => by
      have hs := size_decodeNat_le p
      rw [show decodeNat p = e from Option.some.inj hp] at hs
      omega) hq
  have houter := sum_le_of_decode (fun r : List ℕ => (r.map fun e => e.size - 1).sum) hinner hR
  have h₁ : e.size - 1 ≤ (row.map fun e => e.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem he)
  have h₂ : (row.map fun e => e.size - 1).sum ≤
      (rows.map fun r : List ℕ => (r.map fun e => e.size - 1).sum).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hrow)
  omega

/-- **The certificate is short.** A certificate with at most `|V|` facilities, each below `|V|`,
and `|V|` bounds, each at most some profit of the instance, has at most `9 (|x| + 1)²` bits on an
encoding `x` of the instance. -/
private theorem length_certificate_le {x : List Bool} {i : KFacilityLocationInstance}
    (hx : bitDecode x = some i) {c : Certificate} (hL : c.1.length ≤ i.1.length)
    (hLn : ∀ f ∈ c.1, f < i.1.length) (hB : c.2.length = i.1.length)
    (hBe : ∀ b ∈ c.2, ∃ row ∈ i.1, ∃ e ∈ row, b ≤ e) :
    (bitEncode c).length ≤ 9 * (x.length + 1) ^ 2 := by
  obtain ⟨rows, k, K⟩ := i
  obtain ⟨L, B⟩ := c
  obtain ⟨Rw, r, rfl, hR, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  dsimp only at hL hLn hB hBe ⊢
  have hn : rows.length ≤ Rw.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hR
  have h₁ := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le L rows.length
    hL hLn
  have h₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le B (Rw.length + 1)
    fun b hb => by
      obtain ⟨row, hrow, e, he, hbe⟩ := hBe b hb
      exact (Nat.size_le_size hbe).trans (size_entry_le hR hrow he)
  rw [hB] at h₂
  have he : bitEncode (L, B) = delimit (bitEncode L) ++ bitEncode B := rfl
  rw [he]
  simp only [List.length_append, length_delimit]
  have h₃ : rows.length * (2 * rows.length + 1) ≤ Rw.length * (2 * Rw.length + 1) :=
    Nat.mul_le_mul hn (by omega)
  have h₄ : rows.length * (2 * (Rw.length + 1) + 1) ≤ Rw.length * (2 * (Rw.length + 1) + 1) :=
    Nat.mul_le_mul_right _ hn
  have h₅ : (Rw.length + 1) ^ 2 ≤ (2 * Rw.length + 1 + r.length + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc 2 * (bitEncode L).length + 1 + (bitEncode B).length
      ≤ 2 * (Rw.length * (2 * Rw.length + 1)) + 1 + Rw.length * (2 * (Rw.length + 1) + 1) := by
        omega
    _ ≤ 9 * (Rw.length + 1) ^ 2 := by ring_nf; omega
    _ ≤ 9 * (2 * Rw.length + 1 + r.length + 1) ^ 2 := Nat.mul_le_mul_left 9 h₅

/-! ### Membership -/

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := KFacilityLocationInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

/-- **K-FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kFacilityLocation_mem_NP :
    kFacilityLocationDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KFacilityLocationInstance) x with
  | none =>
    simp [kFacilityLocationDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨rows, k, K⟩ := i
    have eK : decodeNat (afterFrame (afterFrame x)) = K :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    simp only [kFacilityLocationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨⟨L, B⟩, hc, hs, hL, hLn, hB, hBe⟩ := check_complete hw hf
      refine ⟨bitEncode (L, B), by simpa using length_certificate_le hx hL hLn hB hBe, ?_⟩
      have hd := bitDecode_bitEncode (L, B)
      have ha : afterFrame (bitEncode (L, B)) = bitEncode B := afterFrame_delimit _ _
      simp only [verify, hx, hd, Option.isSome_some, Bool.true_and, checkRaw_eq hx hd, hc, ha,
        sumRaw_encode _ (hs.trans eK.symm)]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
          checkRaw_eq hx hw] at hv
        exact check_sound hv.1 ((sumRaw_sound (decode_pair_fields hw).2 hv.2).trans eK)

end MetaMathlibExt.Complexity.NPComplete.KFacilityLocation
