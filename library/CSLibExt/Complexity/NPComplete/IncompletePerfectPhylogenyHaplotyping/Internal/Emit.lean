/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal.Reduction
public import CSLibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal.QuadPad
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
Internal polynomial-time emitter for the reduction from MONOTONE 3-SAT to
INCOMPLETE PERFECT PHYLOGENY HAPLOTYPING.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

-- Packing length lemma for arbitrary raw bitstrings.
private theorem firstFrame_afterFrame_length_le (s : List Bool) :
    (delimit (firstFrame s) ++ afterFrame s).length ≤ s.length + 1 := by
  have h := length_frames s
  simp only [List.length_append, length_delimit]
  omega

-- Binary increment and doubling on canonical `encodeNat` bitstrings.
private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private def incBits : List Bool → List Bool := scan incStep incFinish true

private theorem polyIncBits : IsPolyTime incBits := polyScan _ _ _

private theorem scan_incStep_false (l : List Bool) : scan incStep incFinish false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem incBits_length_le (l : List Bool) : (incBits l).length ≤ l.length + 1 := by
  unfold incBits
  induction l with
  | nil => simp [scan, incFinish]
  | cons b l ih =>
    cases b
    · simp [scan, incStep, scan_incStep_false]
    · simp only [scan, incStep, List.cons_append, List.nil_append, List.length_cons]; omega

private theorem incBits_encodeNat (n : ℕ) : incBits (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; rfl
    · rw [TM2Recursive.encodeNat_eq_cons hn,
        TM2Recursive.encodeNat_eq_cons (by omega : n + 1 ≠ 0)]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hd : (n + 1) / 2 = n / 2 := by omega
        have hm : (n + 1) % 2 = 1 := by omega
        simp [h, hd, hm, incBits, scan, incStep, scan_incStep_false]
      · have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        have hm : (n + 1) % 2 = 0 := by omega
        have hrec := ih (n / 2) (by omega)
        simp only [h, hd, hm, incBits, scan, incStep] at hrec ⊢
        exact congrArg (false :: ·) hrec

private def incK (k : ℕ) (l : List Bool) : List Bool := incBits^[k] l

private theorem polyIncK (k : ℕ) : IsPolyTime (incK k) := by
  induction k with
  | zero => exact ⟨Turing.idComputableInPolyTime _⟩
  | succ k ih =>
    have h : incK (k + 1) = incBits ∘ incK k := by
      funext l; simp [incK, Function.iterate_succ_apply']
    rw [h]
    exact ih.comp polyIncBits

private theorem incK_length_le (k : ℕ) (l : List Bool) : (incK k l).length ≤ l.length + k := by
  induction k with
  | zero => simp [incK]
  | succ k ih =>
    rw [incK, Function.iterate_succ_apply']
    have := incBits_length_le (incK k l)
    change (incBits (incK k l)).length ≤ _
    omega

private theorem incK_encodeNat (k n : ℕ) : incK k (encodeNat n) = encodeNat (n + k) := by
  induction k with
  | zero => simp [incK]
  | succ k ih =>
    rw [incK, Function.iterate_succ_apply']
    change incBits (incK k (encodeNat n)) = _
    rw [ih, incBits_encodeNat, Nat.add_assoc]

private def dblStep : Bool → Bool → Bool × List Bool
  | false, b => (true, [false, b])
  | true, b => (true, [b])

private def doubleBits : List Bool → List Bool := scan dblStep (fun _ => []) false

private theorem polyDoubleBits : IsPolyTime doubleBits := polyScan _ _ _

private theorem scan_dblStep_true (l : List Bool) : scan dblStep (fun _ => []) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, dblStep, ih]

private theorem doubleBits_encodeNat (n : ℕ) : doubleBits (encodeNat n) = encodeNat (2 * n) := by
  by_cases hn : n = 0
  · subst n; rfl
  · have hne : encodeNat n ≠ [] := by
      intro h; have h' := decode_encodeNat n; rw [h] at h'; exact hn h'.symm
    obtain ⟨b, rest, heq⟩ := List.exists_cons_of_ne_nil hne
    have h2 : encodeNat (2 * n) = false :: encodeNat n := by
      rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * n ≠ 0)]; simp
    rw [h2, heq]
    simp [doubleBits, scan, dblStep, scan_dblStep_true]

-- Scaling scan for quadratic padding: maps `x` to `45 * (|x| + 1)` copies of `false`.
private def scale45 : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), List.replicate 45 false)) (fun _ => List.replicate 45 false) ()

private theorem polyScale45 : IsPolyTime scale45 := polyScan _ _ _

private theorem scale45_length (x : List Bool) : (scale45 x).length = 45 * (x.length + 1) := by
  unfold scale45
  induction x with
  | nil => simp [scan]
  | cons _ x ih =>
    simp only [scan, List.length_append, List.length_replicate, List.length_cons, ih]
    omega

private def bigPad (x : List Bool) : List Bool := quadPad (scale45 x)

private theorem polyBigPad : IsPolyTime bigPad := polyScale45.comp isPolyTime_quadPad

private theorem bigPad_length (x : List Bool) :
    (bigPad x).length = 2025 * (x.length + 1) ^ 2 := by
  simp only [bigPad, quadPad, List.length_replicate, scale45_length]
  ring

-- Flattening a framed list of framed lists with `unframeBits`.
private theorem unframeBits_flatten_delimit (cs : List (List Bool)) :
    unframeBits (cs.map delimit).flatten = cs.flatten := by
  induction cs with
  | nil => simp [unframeBits]
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

private theorem decode_unframeBits_flatten {α : Type} [BitstringEncoding α]
    {x : List Bool} {xss : List (List α)}
    (h : bitDecode (α := List (List α)) x = some xss) :
    bitDecode (α := List α) (unframeBits x) = some xss.flatten := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xss at h
  obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hcs, unframeBits_flatten_delimit]
  clear h hcs hm
  induction hf with
  | nil => rfl
  | cons hc _ ih =>
    rename_i c xs cs' xss' _
    simp only [List.flatten_cons]
    change (undelimitBlocks c).bind (List.mapM bitDecode) = some xs at hc
    obtain ⟨bs, hbs, hmb⟩ := Option.bind_eq_some_iff.mp hc
    change (undelimitBlocks cs'.flatten).bind (List.mapM bitDecode) = some xss'.flatten at ih
    obtain ⟨bs', hbs', hmb'⟩ := Option.bind_eq_some_iff.mp ih
    rw [blocks_decode_sound hbs, blocks_decode_sound hbs']
    change (undelimitBlocks ((bs.map delimit).flatten ++ (bs'.map delimit).flatten)).bind
      (List.mapM bitDecode) = some (xs ++ xss'.flatten)
    rw [← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit,
      Option.bind_some, List.mapM_append, hmb, hmb']
    rfl

-- Validity check for a raw `MonotoneThreeSatInstance`.
private def litLtRaw (nBits lit : List Bool) : Bool :=
  decide (decodeNat (firstFrame lit) < decodeNat nBits)

private def litPosRaw (_ lit : List Bool) : Bool := (afterFrame lit).headD false
private def litNegRaw (_ lit : List Bool) : Bool := !(afterFrame lit).headD false

private def clauseWfRaw (nBits C : List Bool) : Bool :=
  frameCountEq [true, true] C && allF litLtRaw nBits C &&
    (allF litPosRaw [] C || allF litNegRaw [] C)

private def validRaw (x : List Bool) : Bool :=
  (bitDecode (α := MonotoneThreeSatInstance) x).isSome &&
    allF clauseWfRaw (firstFrame x) (afterFrame x)

private theorem validRaw_iff (x : List Bool) :
    validRaw x = true ↔ ∃ i : MonotoneThreeSatInstance,
      bitDecode x = some i ∧ MonotoneThreeSat.WellFormed i := by
  unfold validRaw
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp
  | some i =>
    obtain ⟨n, φ⟩ := i
    obtain ⟨hn, hφ⟩ := decode_pair_fields hx
    have en : decodeNat (firstFrame x) = n := Option.some.inj hn
    simp only [Option.isSome_some, Bool.true_and, Option.some.injEq, exists_eq_left']
    rw [allF_decode hφ (Q := fun C =>
        decide (C.length = 3) && C.all (fun l => decide (l.1 < n)) &&
          (C.all (fun l => l.2) || C.all (fun l => !l.2)))]
    · simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', MonotoneThreeSat.WellFormed, and_assoc]
    · intro cb C hcb
      have h3 : frameCountEq [true, true] cb = decide (C.length = 3) := by
        rw [frameCountEq_decode hcb]; rfl
      have hlt : allF litLtRaw (firstFrame x) cb = C.all (fun l => decide (l.1 < n)) := by
        rw [allF_decode hcb]
        intro lb l hlb
        obtain ⟨hl1, _⟩ := decode_pair_fields hlb
        rw [litLtRaw, Option.some.inj hl1, en]
      have hpos : allF litPosRaw [] cb = C.all (fun l => l.2) := by
        rw [allF_decode hcb]
        intro lb l hlb
        obtain ⟨_, hl2⟩ := decode_pair_fields hlb
        rw [litPosRaw, bool_eq_of_decode hl2]; rfl
      have hneg : allF litNegRaw [] cb = C.all (fun l => !l.2) := by
        rw [allF_decode hcb]
        intro lb l hlb
        obtain ⟨_, hl2⟩ := decode_pair_fields hlb
        rw [litNegRaw, bool_eq_of_decode hl2]; rfl
      rw [clauseWfRaw, h3, hlt, hpos, hneg]

private theorem polyValidRaw : IsPolyTime validRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hdec : PolyDecodable MonotoneThreeSatInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_bool)))
  have hLitLt : IsPolyTime fun s => litLtRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (hA.comp hF) hF
  have hLitPos : IsPolyTime fun s => litPosRaw (firstFrame s) (afterFrame s) :=
    polyHead (hA.comp hA)
  have hLitNeg : IsPolyTime fun s => litNegRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyHead (hA.comp hA))
  have hCl : IsPolyTime fun s => clauseWfRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.and (polyFrameCountEq (polyConst [true, true]) hA)
        (polyAllF hLitLt hF hA))
      (combine Bool.or (polyAllF hLitPos (polyConst []) hA) (polyAllF hLitNeg (polyConst []) hA))
  exact combine Bool.and (hdec id ⟨Turing.idComputableInPolyTime _⟩) (polyAllF hCl hF hA)

-- Counting clauses: computes `(s, 6*s, 12*s, 30*s)` from `φBits`.
private def cntPack (rem c1 c6 c12 c30 : List Bool) : List Bool :=
  delimit rem ++ (delimit c1 ++ (delimit c6 ++ (delimit c12 ++ c30)))

private def cntStep (st : List Bool) : List Bool :=
  let rem := firstFrame st
  let r1 := afterFrame st
  let c1 := firstFrame r1
  let r2 := afterFrame r1
  let c6 := firstFrame r2
  let r3 := afterFrame r2
  let c12 := firstFrame r3
  let c30 := afterFrame r3
  if rem.isEmpty then st
  else cntPack (afterFrame rem) (incBits c1) (incK 6 c6) (incK 12 c12) (incK 30 c30)

private theorem polyCntStep : IsPolyTime cntStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hrem := hF
  have hr1 := hA
  have hc1 := hr1.comp hF
  have hr2 := hr1.comp hA
  have hc6 := hr2.comp hF
  have hr3 := hr2.comp hA
  have hc12 := hr3.comp hF
  have hc30 := hr3.comp hA
  have hp12_30 := polyPack (hc12.comp (polyIncK 12)) (hc30.comp (polyIncK 30))
  have hp6 := polyPack (hc6.comp (polyIncK 6)) hp12_30
  have hp1 := polyPack (hc1.comp polyIncBits) hp6
  have hpAll := polyPack (hrem.comp hA) hp1
  have h := polyIte (hrem.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩ hpAll
  convert h using 2 with st
  simp only [cntStep, cntPack, Function.comp_apply, id_eq]

private theorem cntStep_length_le (st : List Bool) : (cntStep st).length ≤ st.length + 72 := by
  unfold cntStep
  dsimp only
  split_ifs
  · omega
  · simp only [cntPack, List.length_append, length_delimit]
    have h0 := firstFrame_afterFrame_length_le st
    have h1 := firstFrame_afterFrame_length_le (afterFrame st)
    have h2 := firstFrame_afterFrame_length_le (afterFrame (afterFrame st))
    have h3 := firstFrame_afterFrame_length_le (afterFrame (afterFrame (afterFrame st)))
    have hrem := length_afterFrame_le (firstFrame st)
    have hi1 := incBits_length_le (firstFrame (afterFrame st))
    have hi6 := incK_length_le 6 (firstFrame (afterFrame (afterFrame st)))
    have hi12 := incK_length_le 12 (firstFrame (afterFrame (afterFrame (afterFrame st))))
    have hi30 := incK_length_le 30 (afterFrame (afterFrame (afterFrame (afterFrame st))))
    simp only [List.length_append, length_delimit] at h0 h1 h2 h3
    omega

private theorem cntStep_iterate :
    ∀ (k : ℕ) (bs : List (List Bool)) (a : ℕ), bs.length ≤ k →
      cntStep^[k] (cntPack (bs.map delimit).flatten (encodeNat a) (encodeNat (6 * a))
        (encodeNat (12 * a)) (encodeNat (30 * a))) =
        cntPack [] (encodeNat (a + bs.length)) (encodeNat (6 * (a + bs.length)))
          (encodeNat (12 * (a + bs.length))) (encodeNat (30 * (a + bs.length)))
  | 0, [], a, _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | k + 1, [], a, _ => by
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_succ_apply]
    have hst : cntStep (cntPack [] (encodeNat a) (encodeNat (6 * a))
        (encodeNat (12 * a)) (encodeNat (30 * a))) =
        cntPack [] (encodeNat a) (encodeNat (6 * a))
          (encodeNat (12 * a)) (encodeNat (30 * a)) := by
      simp [cntStep, cntPack]
    rw [hst]
    simpa using cntStep_iterate k [] a (by simp)
  | k + 1, p :: bs, a, h => by
    rw [Function.iterate_succ_apply]
    have hne : (delimit p ++ (bs.map delimit).flatten).isEmpty = false := by
      cases p <;> simp [delimit]
    have hst : cntStep (cntPack ((p :: bs).map delimit).flatten (encodeNat a) (encodeNat (6 * a))
        (encodeNat (12 * a)) (encodeNat (30 * a))) =
        cntPack (bs.map delimit).flatten (encodeNat (a + 1)) (encodeNat (6 * (a + 1)))
          (encodeNat (12 * (a + 1))) (encodeNat (30 * (a + 1))) := by
      simp only [List.map_cons, List.flatten_cons, cntStep, cntPack, firstFrame_delimit,
        afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte, incBits_encodeNat, incK_encodeNat]
      have e6 : 6 * a + 6 = 6 * (a + 1) := by ring
      have e12 : 12 * a + 12 = 12 * (a + 1) := by ring
      have e30 : 30 * a + 30 = 30 * (a + 1) := by ring
      rw [e6, e12, e30]
    rw [hst]
    have hr := cntStep_iterate k bs (a + 1) (by simp at h; omega)
    have hlen : a + 1 + bs.length = a + (p :: bs).length := by simp; omega
    simpa [hlen] using hr

private def countClausesRaw (φBits : List Bool) : List Bool :=
  let init := cntPack φBits [] [] [] []
  cntStep^[(bitEncode init).length + 1] init

private theorem polyCountClausesRaw : IsPolyTime countClausesRaw := by
  have hinit : IsPolyTime fun φBits => cntPack φBits [] [] [] [] :=
    polyPack ⟨Turing.idComputableInPolyTime _⟩ (polyPack (polyConst []) (polyPack (polyConst [])
      (polyPack (polyConst []) (polyConst []))))
  have hiter := IsPolyTime.iterate polyCntStep (3 * 72) fun t => by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have := cntStep_length_le t
    omega
  exact hinit.comp hiter

private theorem countClausesRaw_decode {φBits : List Bool} {φ : Cslib.Logic.LegacyPL.CNF}
    (hφ : bitDecode (α := Cslib.Logic.LegacyPL.CNF) φBits = some φ) :
    countClausesRaw φBits =
      cntPack [] (encodeNat φ.length) (encodeNat (6 * φ.length))
        (encodeNat (12 * φ.length)) (encodeNat (30 * φ.length)) := by
  change (undelimitBlocks φBits).bind (List.mapM bitDecode) = some φ at hφ
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hφ
  have hlen : φ.length = bs.length := length_eq_of_mapM_eq_some bitDecode hm
  have hbl := blocks_length_le hbs
  have hle : bs.length ≤ (bitEncode (cntPack φBits [] [] [] [])).length + 1 := by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    simp only [cntPack, List.length_append, length_delimit, List.length_nil]
    omega
  have hzero : ([] : List Bool) = encodeNat 0 := rfl
  unfold countClausesRaw
  conv_lhs => rw [blocks_decode_sound hbs]
  have hr := cntStep_iterate ((bitEncode (cntPack (bs.map delimit).flatten [] [] [] [])).length + 1)
    bs 0 (by rw [← blocks_decode_sound hbs]; exact hle)
  simpa [hzero, hlen] using hr

-- Computing `encodeNat (firstIdx lits v)` on raw bitstrings.
private def fidxPack (found idx v rem : List Bool) : List Bool :=
  delimit found ++ (delimit idx ++ (delimit v ++ rem))

private def fidxStep (st : List Bool) : List Bool :=
  let found := firstFrame st
  let r1 := afterFrame st
  let idx := firstFrame r1
  let r2 := afterFrame r1
  let v := firstFrame r2
  let rem := afterFrame r2
  if !found.isEmpty || rem.isEmpty then st
  else if decide (decodeNat (firstFrame (firstFrame rem)) = decodeNat v) then
    fidxPack [true] idx v rem
  else
    fidxPack [] (incBits idx) v (afterFrame rem)

private theorem polyFidxStep : IsPolyTime fidxStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hfound := hF
  have hr1 := hA
  have hidx := hr1.comp hF
  have hr2 := hr1.comp hA
  have hv := hr2.comp hF
  have hrem := hr2.comp hA
  have hdone := combine Bool.or (polyNotB (hfound.comp polyIsEmpty)) (hrem.comp polyIsEmpty)
  have heq := polyNatEq ((hrem.comp hF).comp hF) hv
  exact polyIte hdone ⟨Turing.idComputableInPolyTime _⟩
    (polyIte heq
      (polyPack (polyConst [true]) (polyPack hidx (polyPack hv hrem)))
      (polyPack (polyConst []) (polyPack (hidx.comp polyIncBits) (polyPack hv (hrem.comp hA)))))

private theorem fidxStep_length_le (st : List Bool) : (fidxStep st).length ≤ st.length + 6 := by
  unfold fidxStep
  dsimp only
  split_ifs
  · omega
  · simp only [fidxPack, List.length_append, length_delimit, List.length_cons, List.length_nil]
    have h0 := firstFrame_afterFrame_length_le st
    have h1 := firstFrame_afterFrame_length_le (afterFrame st)
    have h2 := firstFrame_afterFrame_length_le (afterFrame (afterFrame st))
    simp only [List.length_append, length_delimit] at h0 h1 h2
    omega
  · simp only [fidxPack, List.length_append, length_delimit, List.length_nil]
    have h0 := firstFrame_afterFrame_length_le st
    have h1 := firstFrame_afterFrame_length_le (afterFrame st)
    have h2 := firstFrame_afterFrame_length_le (afterFrame (afterFrame st))
    have hinc := incBits_length_le (firstFrame (afterFrame st))
    have hrem := length_afterFrame_le (afterFrame (afterFrame (afterFrame st)))
    simp only [List.length_append, length_delimit] at h0 h1 h2
    omega

private theorem fidxStep_done_fixed (idx v rem : List Bool) :
    ∀ k, fidxStep^[k] (fidxPack [true] idx v rem) = fidxPack [true] idx v rem
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have h1 : fidxStep (fidxPack [true] idx v rem) = fidxPack [true] idx v rem := by
      simp [fidxStep, fidxPack]
    rw [h1]
    exact fidxStep_done_fixed idx v rem k

private theorem fidxStep_iterate :
    ∀ (k : ℕ) (bs : List (List Bool)) (lits : List (ℕ × Bool)),
      List.Forall₂ (fun b l => bitDecode (α := ℕ × Bool) b = some l) bs lits →
      ∀ (a : ℕ) (vBits : List Bool), bs.length + 1 ≤ k →
      firstFrame (afterFrame (fidxStep^[k]
        (fidxPack [] (encodeNat a) vBits (bs.map delimit).flatten))) =
        encodeNat (a + firstIdx lits (decodeNat vBits))
  | 0, _, _, _, _, _, hk => by omega
  | k + 1, [], [], _, a, vBits, _ => by
    simp only [List.map_nil, List.flatten_nil]
    have h1 : fidxStep (fidxPack [] (encodeNat a) vBits []) =
        fidxPack [] (encodeNat a) vBits [] := by
      simp only [fidxStep, fidxPack, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil,
        Bool.or_true, ↓reduceIte]
    have hfix : ∀ m, fidxStep^[m] (fidxPack [] (encodeNat a) vBits []) =
        fidxPack [] (encodeNat a) vBits [] := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply, h1, ih]
    rw [hfix]
    simp only [fidxPack, firstFrame_delimit, afterFrame_delimit, firstIdx, List.findIdx_nil,
      Nat.add_zero]
  | _ + 1, [], _ :: _, hf, _, _, _ => by cases hf
  | _ + 1, _ :: _, [], hf, _, _, _ => by cases hf
  | k + 1, b :: bs, (u, pol) :: lits, hf, a, vBits, hk => by
    obtain ⟨hb, hf'⟩ := List.forall₂_cons.mp hf
    obtain ⟨hu, _⟩ := decode_pair_fields hb
    have eu : decodeNat (firstFrame b) = u := Option.some.inj hu
    have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
      cases b <;> simp [delimit]
    rw [Function.iterate_succ_apply]
    by_cases huv : u = decodeNat vBits
    · have h1 : fidxStep (fidxPack [] (encodeNat a) vBits ((b :: bs).map delimit).flatten) =
          fidxPack [true] (encodeNat a) vBits ((b :: bs).map delimit).flatten := by
        simp [fidxStep, fidxPack, hne, eu, huv]
      rw [h1, fidxStep_done_fixed]
      simp [fidxPack, firstIdx, List.findIdx_cons, huv]
    · have h1 : fidxStep (fidxPack [] (encodeNat a) vBits ((b :: bs).map delimit).flatten) =
          fidxPack [] (encodeNat (a + 1)) vBits (bs.map delimit).flatten := by
        simp [fidxStep, fidxPack, hne, eu, huv, incBits_encodeNat]
      rw [h1]
      have hr := fidxStep_iterate k bs lits hf' (a + 1) vBits (by simp at hk; omega)
      rw [hr]
      congr 1
      simp only [firstIdx, List.findIdx_cons, huv, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private def firstIdxRaw (litsBits vBits : List Bool) : List Bool :=
  let init := fidxPack [] [] vBits litsBits
  firstFrame (afterFrame (fidxStep^[(bitEncode init).length + 1] init))

private theorem polyFirstIdxRaw {lits v : List Bool → List Bool} (hl : IsPolyTime lits)
    (hv : IsPolyTime v) : IsPolyTime fun s => firstIdxRaw (lits s) (v s) := by
  have hinit : IsPolyTime fun s => fidxPack [] [] (v s) (lits s) :=
    polyPack (polyConst []) (polyPack (polyConst []) (polyPack hv hl))
  have hiter := IsPolyTime.iterate polyFidxStep (3 * 6) fun t => by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have := fidxStep_length_le t
    omega
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyFirstFrame)

private theorem firstIdxRaw_decode {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits) (vBits : List Bool) :
    firstIdxRaw litsBits vBits = encodeNat (firstIdx lits (decodeNat vBits)) := by
  change (undelimitBlocks litsBits).bind (List.mapM bitDecode) = some lits at hl
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hl
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hbl := blocks_length_le hbs
  have hle : bs.length + 1 ≤ (bitEncode (fidxPack [] [] vBits litsBits)).length + 1 := by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    simp only [fidxPack, List.length_append, length_delimit, List.length_nil]
    omega
  unfold firstIdxRaw
  have hzero : ([] : List Bool) = encodeNat 0 := rfl
  have hr := fidxStep_iterate ((bitEncode (fidxPack [] [] vBits litsBits)).length + 1)
    bs lits hf 0 vBits hle
  rw [← blocks_decode_sound hbs] at hr
  simpa [hzero] using hr

-- Cell encoding for streaming `delimit (bitEncode row)`.
private def cellBits (v : ℕ) : List Bool :=
  (delimit (encodeNat v)).flatMap fun b => [true, b]

private theorem cellBits_length_le (v : ℕ) (hv : v ≤ 3) : (cellBits v).length ≤ 10 := by
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem delimit_bitEncode_row (row : List ℕ) :
    delimit (bitEncode row) = (row.map cellBits).flatten ++ [false] := by
  induction row with
  | nil => rfl
  | cons v vs ih =>
    change delimit (delimit (encodeNat v) ++ bitEncode vs) = _
    rw [delimit_append, ih]
    simp [cellBits, List.append_assoc]

-- Raw cell computation matching `clauseBaseCell` and `connCell`.
private def pairCellRaw (a : List Bool) (va : List Bool) (b : List Bool) (vb : List Bool)
    (col : List Bool) : List Bool :=
  if decide (decodeNat col = decodeNat a) then va
  else if decide (decodeNat col = decodeNat b) then vb
  else cellBits 3

private def quadCellRaw (u0 u1 u2 u3 col : List Bool) : List Bool :=
  if decide (decodeNat col = decodeNat u0) || decide (decodeNat col = decodeNat u1) ||
      decide (decodeNat col = decodeNat u2) || decide (decodeNat col = decodeNat u3) then
    cellBits 2
  else cellBits 3

private theorem pairCellRaw_eq (a va b vb col : ℕ) :
    pairCellRaw (encodeNat a) (cellBits va) (encodeNat b) (cellBits vb) (encodeNat col) =
      cellBits (pairCell a va b vb col) := by
  simp only [pairCellRaw, pairCell, decode_encodeNat, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem quadCellRaw_eq (u0 u1 u2 u3 col : ℕ) :
    quadCellRaw (encodeNat u0) (encodeNat u1) (encodeNat u2) (encodeNat u3) (encodeNat col) =
      cellBits (quadCell u0 u1 u2 u3 col) := by
  simp only [quadCellRaw, quadCell, decode_encodeNat]
  split_ifs <;> rfl

private theorem pairCellRaw_length_le (a va b vb col : List Bool)
    (hva : va.length ≤ 10) (hvb : vb.length ≤ 10) :
    (pairCellRaw a va b vb col).length ≤ 10 := by
  unfold pairCellRaw; split_ifs
  · exact hva
  · exact hvb
  · exact cellBits_length_le 3 (by omega)

private theorem quadCellRaw_length_le (u0 u1 u2 u3 col : List Bool) :
    (quadCellRaw u0 u1 u2 u3 col).length ≤ 10 := by
  unfold quadCellRaw; split_ifs
  · exact cellBits_length_le 2 (by omega)
  · exact cellBits_length_le 3 (by omega)

private theorem polyPairCellRaw {a b col : List Bool → List Bool} (va vb : List Bool)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hcol : IsPolyTime col) :
    IsPolyTime fun s => pairCellRaw (a s) va (b s) vb (col s) :=
  polyIte (polyNatEq hcol ha) (polyConst va)
    (polyIte (polyNatEq hcol hb) (polyConst vb) (polyConst (cellBits 3)))

private theorem polyQuadCellRaw {u0 u1 u2 u3 col : List Bool → List Bool}
    (h0 : IsPolyTime u0) (h1 : IsPolyTime u1) (h2 : IsPolyTime u2) (h3 : IsPolyTime u3)
    (hcol : IsPolyTime col) :
    IsPolyTime fun s => quadCellRaw (u0 s) (u1 s) (u2 s) (u3 s) (col s) :=
  polyIte
    (combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq hcol h0) (polyNatEq hcol h1))
      (polyNatEq hcol h2)) (polyNatEq hcol h3))
    (polyConst (cellBits 2)) (polyConst (cellBits 3))

-- Clause base rows `0..8`.
private def clauseBaseCellRaw (cBase sub col : List Bool) : List Bool :=
  let n := decodeNat sub
  let c0 := cBase; let c1 := incK 1 cBase; let c2 := incK 2 cBase
  let c3 := incK 3 cBase; let c4 := incK 4 cBase; let c5 := incK 5 cBase
  if n = 0 then pairCellRaw c5 (cellBits 1) c4 (cellBits 0) col
  else if n = 1 then pairCellRaw c5 (cellBits 1) c4 (cellBits 1) col
  else if n = 2 then pairCellRaw c4 (cellBits 1) c3 (cellBits 0) col
  else if n = 3 then pairCellRaw c3 (cellBits 1) c2 (cellBits 0) col
  else if n = 4 then pairCellRaw c2 (cellBits 1) c1 (cellBits 0) col
  else if n = 5 then pairCellRaw c1 (cellBits 1) c0 (cellBits 0) col
  else if n = 6 then pairCellRaw c1 (cellBits 1) c0 (cellBits 1) col
  else if n = 7 then pairCellRaw c5 (cellBits 1) c0 (cellBits 0) col
  else if n = 8 then pairCellRaw c5 (cellBits 0) c0 (cellBits 1) col
  else cellBits 3

private theorem clauseBaseCellRaw_eq (cBase t col : ℕ) :
    clauseBaseCellRaw (encodeNat cBase) (encodeNat t) (encodeNat col) =
      cellBits (clauseBaseCell cBase t col) := by
  simp only [clauseBaseCellRaw, decode_encodeNat, incK_encodeNat]
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp [clauseBaseCell, pairCellRaw_eq]
  | t + 9 =>
    simp [clauseBaseCell]

private theorem clauseBaseCellRaw_length_le (cBase sub col : List Bool) :
    (clauseBaseCellRaw cBase sub col).length ≤ 10 := by
  unfold clauseBaseCellRaw
  dsimp only
  split_ifs <;> first
    | exact pairCellRaw_length_le _ _ _ _ _ (cellBits_length_le _ (by omega))
        (cellBits_length_le _ (by omega))
    | exact cellBits_length_le 3 (by omega)

private theorem polyNatEqConst (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => decide (decodeNat (f s) = k) := by
  have h := polyNatEq hf (polyConst (encodeNat k))
  simpa only [decode_encodeNat] using h

private theorem polyClauseBaseCellRaw {cBase sub col : List Bool → List Bool}
    (hc : IsPolyTime cBase) (hs : IsPolyTime sub) (hcol : IsPolyTime col) :
    IsPolyTime fun s => clauseBaseCellRaw (cBase s) (sub s) (col s) := by
  have hc0 := hc; have hc1 := hc.comp (polyIncK 1); have hc2 := hc.comp (polyIncK 2)
  have hc3 := hc.comp (polyIncK 3); have hc4 := hc.comp (polyIncK 4)
  have hc5 := hc.comp (polyIncK 5)
  have h :=
    polyIte (polyNatEqConst 0 hs) (polyPairCellRaw (cellBits 1) (cellBits 0) hc5 hc4 hcol) <|
    polyIte (polyNatEqConst 1 hs) (polyPairCellRaw (cellBits 1) (cellBits 1) hc5 hc4 hcol) <|
    polyIte (polyNatEqConst 2 hs) (polyPairCellRaw (cellBits 1) (cellBits 0) hc4 hc3 hcol) <|
    polyIte (polyNatEqConst 3 hs) (polyPairCellRaw (cellBits 1) (cellBits 0) hc3 hc2 hcol) <|
    polyIte (polyNatEqConst 4 hs) (polyPairCellRaw (cellBits 1) (cellBits 0) hc2 hc1 hcol) <|
    polyIte (polyNatEqConst 5 hs) (polyPairCellRaw (cellBits 1) (cellBits 0) hc1 hc0 hcol) <|
    polyIte (polyNatEqConst 6 hs) (polyPairCellRaw (cellBits 1) (cellBits 1) hc1 hc0 hcol) <|
    polyIte (polyNatEqConst 7 hs) (polyPairCellRaw (cellBits 1) (cellBits 0) hc5 hc0 hcol) <|
    polyIte (polyNatEqConst 8 hs) (polyPairCellRaw (cellBits 0) (cellBits 1) hc5 hc0 hcol)
      (polyConst (cellBits 3))
  convert h using 2 with s
  simp only [clauseBaseCellRaw, decide_eq_true_eq, Function.comp_apply]

-- Connector rows `0..15`.
private def connCellRaw (x0 x1 ck ck1 vBase : List Bool) (pol : Bool)
    (sub col : List Bool) : List Bool :=
  let v0 := vBase; let v1 := incK 1 vBase; let v2 := incK 2 vBase
  let v3 := incK 3 vBase; let v4 := incK 4 vBase; let v5 := incK 5 vBase
  match decodeNat sub with
  | 0 => pairCellRaw x0 (cellBits 1) v0 (cellBits 1) col
  | 1 => pairCellRaw x1 (cellBits 1) v1 (cellBits 0) col
  | 2 => pairCellRaw x1 (cellBits 0) v1 (cellBits 1) col
  | 3 => quadCellRaw x0 x1 v0 v1 col
  | 4 => pairCellRaw v0 (cellBits 1) v2 (cellBits 0) col
  | 5 => pairCellRaw v0 (cellBits 0) v2 (cellBits 1) col
  | 6 => pairCellRaw v1 (cellBits 1) v3 (cellBits 1) col
  | 7 => quadCellRaw v0 v1 v2 v3 col
  | 8 =>
    if pol then pairCellRaw v2 (cellBits 1) v4 (cellBits 1) col
    else pairCellRaw v2 (cellBits 1) ck (cellBits 1) col
  | 9 =>
    if pol then pairCellRaw v3 (cellBits 1) v5 (cellBits 0) col
    else pairCellRaw v3 (cellBits 1) ck1 (cellBits 0) col
  | 10 =>
    if pol then pairCellRaw v3 (cellBits 0) v5 (cellBits 1) col
    else pairCellRaw v3 (cellBits 0) ck1 (cellBits 1) col
  | 11 => if pol then quadCellRaw v2 v3 v4 v5 col else quadCellRaw v2 v3 ck ck1 col
  | 12 => if pol then pairCellRaw v4 (cellBits 1) ck (cellBits 0) col else cellBits 3
  | 13 => if pol then pairCellRaw v4 (cellBits 0) ck (cellBits 1) col else cellBits 3
  | 14 => if pol then pairCellRaw v5 (cellBits 1) ck1 (cellBits 1) col else cellBits 3
  | 15 => if pol then quadCellRaw v4 v5 ck ck1 col else cellBits 3
  | _ => cellBits 3

private theorem connCellRaw_eq (x0 x1 ck ck1 vBase : ℕ) (pol : Bool) (r col : ℕ) :
    connCellRaw (encodeNat x0) (encodeNat x1) (encodeNat ck) (encodeNat ck1)
      (encodeNat vBase) pol (encodeNat r) (encodeNat col) =
      cellBits (connCell x0 x1 ck ck1 vBase pol r col) := by
  unfold connCellRaw connCell
  simp only [decode_encodeNat, incK_encodeNat]
  match r with
  | 0 | 1 | 2 | 4 | 5 | 6 => exact pairCellRaw_eq ..
  | 3 | 7 => exact quadCellRaw_eq ..
  | 8 | 9 | 10 => cases pol <;> exact pairCellRaw_eq ..
  | 11 => cases pol <;> exact quadCellRaw_eq ..
  | 12 | 13 | 14 => cases pol <;> first | rfl | exact pairCellRaw_eq ..
  | 15 => cases pol <;> first | rfl | exact quadCellRaw_eq ..
  | _ + 16 => rfl

private theorem connCellRaw_length_le (x0 x1 ck ck1 vBase : List Bool) (pol : Bool)
    (sub col : List Bool) : (connCellRaw x0 x1 ck ck1 vBase pol sub col).length ≤ 10 := by
  unfold connCellRaw
  dsimp only
  match decodeNat sub with
  | 0 | 1 | 2 | 4 | 5 | 6 =>
    exact pairCellRaw_length_le _ _ _ _ _ (cellBits_length_le _ (by omega))
      (cellBits_length_le _ (by omega))
  | 3 | 7 => exact quadCellRaw_length_le _ _ _ _ _
  | 8 | 9 | 10 =>
    cases pol <;> exact pairCellRaw_length_le _ _ _ _ _ (cellBits_length_le _ (by omega))
      (cellBits_length_le _ (by omega))
  | 11 => cases pol <;> exact quadCellRaw_length_le _ _ _ _ _
  | 12 | 13 | 14 =>
    cases pol
    · exact cellBits_length_le 3 (by omega)
    · exact pairCellRaw_length_le _ _ _ _ _ (cellBits_length_le _ (by omega))
        (cellBits_length_le _ (by omega))
  | 15 =>
    cases pol
    · exact cellBits_length_le 3 (by omega)
    · exact quadCellRaw_length_le _ _ _ _ _
  | _ + 16 => exact cellBits_length_le 3 (by omega)

private theorem polyConnCellRaw {x0 x1 ck ck1 vBase sub col : List Bool → List Bool}
    {pol : List Bool → Bool} (hx0 : IsPolyTime x0) (hx1 : IsPolyTime x1)
    (hck : IsPolyTime ck) (hck1 : IsPolyTime ck1) (hv : IsPolyTime vBase)
    (hpol : IsPolyTime pol) (hsub : IsPolyTime sub) (hcol : IsPolyTime col) :
    IsPolyTime fun s => connCellRaw (x0 s) (x1 s) (ck s) (ck1 s) (vBase s) (pol s)
      (sub s) (col s) := by
  have hv0 := hv; have hv1 := hv.comp (polyIncK 1); have hv2 := hv.comp (polyIncK 2)
  have hv3 := hv.comp (polyIncK 3); have hv4 := hv.comp (polyIncK 4)
  have hv5 := hv.comp (polyIncK 5)
  have b0 := polyPairCellRaw (cellBits 1) (cellBits 1) hx0 hv0 hcol
  have b1 := polyPairCellRaw (cellBits 1) (cellBits 0) hx1 hv1 hcol
  have b2 := polyPairCellRaw (cellBits 0) (cellBits 1) hx1 hv1 hcol
  have b3 := polyQuadCellRaw hx0 hx1 hv0 hv1 hcol
  have b4 := polyPairCellRaw (cellBits 1) (cellBits 0) hv0 hv2 hcol
  have b5 := polyPairCellRaw (cellBits 0) (cellBits 1) hv0 hv2 hcol
  have b6 := polyPairCellRaw (cellBits 1) (cellBits 1) hv1 hv3 hcol
  have b7 := polyQuadCellRaw hv0 hv1 hv2 hv3 hcol
  have b8 := polyIte hpol (polyPairCellRaw (cellBits 1) (cellBits 1) hv2 hv4 hcol)
    (polyPairCellRaw (cellBits 1) (cellBits 1) hv2 hck hcol)
  have b9 := polyIte hpol (polyPairCellRaw (cellBits 1) (cellBits 0) hv3 hv5 hcol)
    (polyPairCellRaw (cellBits 1) (cellBits 0) hv3 hck1 hcol)
  have b10 := polyIte hpol (polyPairCellRaw (cellBits 0) (cellBits 1) hv3 hv5 hcol)
    (polyPairCellRaw (cellBits 0) (cellBits 1) hv3 hck1 hcol)
  have b11 := polyIte hpol (polyQuadCellRaw hv2 hv3 hv4 hv5 hcol)
    (polyQuadCellRaw hv2 hv3 hck hck1 hcol)
  have b12 := polyIte hpol (polyPairCellRaw (cellBits 1) (cellBits 0) hv4 hck hcol)
    (polyConst (cellBits 3))
  have b13 := polyIte hpol (polyPairCellRaw (cellBits 0) (cellBits 1) hv4 hck hcol)
    (polyConst (cellBits 3))
  have b14 := polyIte hpol (polyPairCellRaw (cellBits 1) (cellBits 1) hv5 hck1 hcol)
    (polyConst (cellBits 3))
  have b15 := polyIte hpol (polyQuadCellRaw hv4 hv5 hck hck1 hcol) (polyConst (cellBits 3))
  have h := polyIte (polyNatEqConst 0 hsub) b0 <| polyIte (polyNatEqConst 1 hsub) b1 <|
    polyIte (polyNatEqConst 2 hsub) b2 <| polyIte (polyNatEqConst 3 hsub) b3 <|
    polyIte (polyNatEqConst 4 hsub) b4 <| polyIte (polyNatEqConst 5 hsub) b5 <|
    polyIte (polyNatEqConst 6 hsub) b6 <| polyIte (polyNatEqConst 7 hsub) b7 <|
    polyIte (polyNatEqConst 8 hsub) b8 <| polyIte (polyNatEqConst 9 hsub) b9 <|
    polyIte (polyNatEqConst 10 hsub) b10 <| polyIte (polyNatEqConst 11 hsub) b11 <|
    polyIte (polyNatEqConst 12 hsub) b12 <| polyIte (polyNatEqConst 13 hsub) b13 <|
    polyIte (polyNatEqConst 14 hsub) b14 <| polyIte (polyNatEqConst 15 hsub) b15
    (polyConst (cellBits 3))
  convert h using 2 with s
  unfold connCellRaw
  dsimp only [Function.comp_apply]
  match hdn : decodeNat (sub s) with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp only [decide_eq_true_eq, Nat.reduceEqDiff, ↓reduceIte]
  | n + 16 =>
    simp only [decide_eq_true_eq, show n + 16 ≠ 0 by omega, show n + 16 ≠ 1 by omega,
      show n + 16 ≠ 2 by omega, show n + 16 ≠ 3 by omega, show n + 16 ≠ 4 by omega,
      show n + 16 ≠ 5 by omega, show n + 16 ≠ 6 by omega, show n + 16 ≠ 7 by omega,
      show n + 16 ≠ 8 by omega, show n + 16 ≠ 9 by omega, show n + 16 ≠ 10 by omega,
      show n + 16 ≠ 11 by omega, show n + 16 ≠ 12 by omega, show n + 16 ≠ 13 by omega,
      show n + 16 ≠ 14 by omega, show n + 16 ≠ 15 by omega, ↓reduceIte]

-- Dispatching `(blk, sub)` for a clause row.
private def clauseCellRaw (litsBits cj6 cr18 r3 blk sub col : List Bool) : List Bool :=
  let b := decodeNat blk
  if b = 0 then clauseBaseCellRaw cj6 sub col
  else if b = 1 then
    let lit := frameAt r3 litsBits
    let p := firstIdxRaw litsBits (firstFrame lit)
    let x0 := doubleBits p
    connCellRaw x0 (incBits x0) (incK 1 cj6) (incK 2 cj6) cr18
      ((afterFrame lit).headD false) sub col
  else if b = 2 then
    let lit := frameAt (incK 1 r3) litsBits
    let p := firstIdxRaw litsBits (firstFrame lit)
    let x0 := doubleBits p
    connCellRaw x0 (incBits x0) (incK 2 cj6) (incK 3 cj6) (incK 6 cr18)
      ((afterFrame lit).headD false) sub col
  else
    let lit := frameAt (incK 2 r3) litsBits
    let p := firstIdxRaw litsBits (firstFrame lit)
    let x0 := doubleBits p
    connCellRaw x0 (incBits x0) (incK 3 cj6) (incK 4 cj6) (incK 12 cr18)
      ((afterFrame lit).headD false) sub col

private theorem clauseCellRaw_length_le (litsBits cj6 cr18 r3 blk sub col : List Bool) :
    (clauseCellRaw litsBits cj6 cr18 r3 blk sub col).length ≤ 10 := by
  unfold clauseCellRaw
  dsimp only
  split_ifs
  · exact clauseBaseCellRaw_length_le _ _ _
  · exact connCellRaw_length_le _ _ _ _ _ _ _ _
  · exact connCellRaw_length_le _ _ _ _ _ _ _ _
  · exact connCellRaw_length_le _ _ _ _ _ _ _ _

private theorem polyClauseCellRaw {litsBits cj6 cr18 r3 blk sub col : List Bool → List Bool}
    (hl : IsPolyTime litsBits) (hc6 : IsPolyTime cj6) (hc18 : IsPolyTime cr18)
    (hr3 : IsPolyTime r3) (hblk : IsPolyTime blk) (hsub : IsPolyTime sub)
    (hcol : IsPolyTime col) :
    IsPolyTime fun s => clauseCellRaw (litsBits s) (cj6 s) (cr18 s) (r3 s)
      (blk s) (sub s) (col s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have mkSlot : ∀ (k : ℕ),
      IsPolyTime fun s =>
        let lit := frameAt (incK k (r3 s)) (litsBits s)
        let p := firstIdxRaw (litsBits s) (firstFrame lit)
        let x0 := doubleBits p
        connCellRaw x0 (incBits x0) (incK (k + 1) (cj6 s)) (incK (k + 2) (cj6 s))
          (incK (6 * k) (cr18 s)) ((afterFrame lit).headD false) (sub s) (col s) := by
    intro k
    have hlit := polyFrameAt (hr3.comp (polyIncK k)) hl
    have hp := polyFirstIdxRaw hl (hlit.comp hF)
    have hx0 := hp.comp polyDoubleBits
    exact polyConnCellRaw hx0 (hx0.comp polyIncBits) (hc6.comp (polyIncK (k + 1)))
      (hc6.comp (polyIncK (k + 2))) (hc18.comp (polyIncK (6 * k)))
      (polyHead (hlit.comp hA)) hsub hcol
  have h := polyIte (polyNatEqConst 0 hblk) (polyClauseBaseCellRaw hc6 hsub hcol) <|
    polyIte (polyNatEqConst 1 hblk) (mkSlot 0) <|
    polyIte (polyNatEqConst 2 hblk) (mkSlot 1) (mkSlot 2)
  convert h using 2 with s
  simp only [clauseCellRaw, decide_eq_true_eq, incK, Function.iterate_zero_apply,
    Nat.mul_zero, Nat.mul_one, Nat.zero_add]

private theorem clauseCellRaw_eq {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits)
    {s j : ℕ} (hlitsLen : lits.length = 3 * s) (hj : j < s) (blk sub col : ℕ)
    (hsub : if blk = 0 then sub < 9 else sub < 16) (hblk : blk < 4) :
    clauseCellRaw litsBits (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
      (encodeNat (3 * j)) (encodeNat blk) (encodeNat sub) (encodeNat col) =
      cellBits (clauseCell lits s j
        (if blk = 0 then sub else if blk = 1 then 9 + sub
          else if blk = 2 then 25 + sub else 41 + sub) col) := by
  have hget : ∀ k < 3,
      let idx := encodeNat (3 * j + k)
      let lit := frameAt idx litsBits
      firstIdxRaw litsBits (firstFrame lit) =
        encodeNat (firstIdx lits (lits.getD (3 * j + k) (0, false)).1) ∧
        (afterFrame lit).headD false = (lits.getD (3 * j + k) (0, false)).2 := by
    intro k hk
    have hlt : 3 * j + k < lits.length := by omega
    have hfa := frameAt_decode hl (j := encodeNat (3 * j + k)) (by simpa using hlt)
    simp only [decode_encodeNat] at hfa
    obtain ⟨h1, h2⟩ := decode_pair_fields hfa
    have hd : lits.getD (3 * j + k) (0, false) = lits[3 * j + k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    refine ⟨?_, ?_⟩
    · rw [firstIdxRaw_decode hl, Option.some.inj h1, hd]; rfl
    · rw [bool_eq_of_decode h2, hd]; rfl
  unfold clauseCellRaw
  simp only [decode_encodeNat]
  have hb : blk = 0 ∨ blk = 1 ∨ blk = 2 ∨ blk = 3 := by omega
  rcases hb with rfl | rfl | rfl | rfl
  · simp only [↓reduceIte] at hsub ⊢
    rw [clauseBaseCellRaw_eq]
    simp [clauseCell, hsub, clV]
  · simp only [one_ne_zero, ↓reduceIte] at hsub ⊢
    obtain ⟨h1, h2⟩ := hget 0 (by omega)
    simp only [Nat.add_zero] at h1 h2
    simp only [incK_encodeNat, h1, h2, doubleBits_encodeNat, incBits_encodeNat, connCellRaw_eq]
    simp only [clauseCell, show ¬ (9 + sub < 9) by omega, show 9 + sub < 25 by omega,
      ↓reduceIte, Nat.add_sub_cancel_left, varX0, varX1, clV, conV, Nat.add_zero, Nat.mul_zero]
  · simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte] at hsub ⊢
    obtain ⟨h1, h2⟩ := hget 1 (by omega)
    simp only [incK_encodeNat, h1, h2, doubleBits_encodeNat, incBits_encodeNat, connCellRaw_eq]
    simp only [clauseCell, show ¬ (25 + sub < 9) by omega, show ¬ (25 + sub < 25) by omega,
      show 25 + sub < 41 by omega, ↓reduceIte, Nat.add_sub_cancel_left, varX0, varX1, clV, conV,
      Nat.add_zero, Nat.mul_one]
  · simp only [show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega,
      ↓reduceIte] at hsub ⊢
    obtain ⟨h1, h2⟩ := hget 2 (by omega)
    simp only [incK_encodeNat, h1, h2, doubleBits_encodeNat, incBits_encodeNat, connCellRaw_eq]
    simp only [clauseCell, show ¬ (41 + sub < 9) by omega, show ¬ (41 + sub < 25) by omega,
      show ¬ (41 + sub < 41) by omega, ↓reduceIte, Nat.add_sub_cancel_left, varX0, varX1, clV, conV]

-- The single matrix-emitter loop state (13 fields, `accRows` last and undelimited).
private def emitPack (litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
    blkBits subBits colBits accRows : List Bool) : List Bool :=
  delimit litsBits ++ (delimit sBits ++ (delimit mBits ++ (delimit padBits ++
    (delimit modeBits ++ (delimit jBits ++ (delimit cj6Bits ++ (delimit cr18Bits ++
      (delimit r3Bits ++ (delimit blkBits ++ (delimit subBits ++
        (delimit colBits ++ accRows)))))))))))

private def emitStep (st : List Bool) : List Bool :=
  let litsBits := firstFrame st; let r1 := afterFrame st
  let sBits := firstFrame r1; let r2 := afterFrame r1
  let mBits := firstFrame r2; let r3 := afterFrame r2
  let padBits := firstFrame r3; let r4 := afterFrame r3
  let modeBits := firstFrame r4; let r5 := afterFrame r4
  let jBits := firstFrame r5; let r6 := afterFrame r5
  let cj6Bits := firstFrame r6; let r7 := afterFrame r6
  let cr18Bits := firstFrame r7; let r8 := afterFrame r7
  let r3Bits := firstFrame r8; let r9 := afterFrame r8
  let blkBits := firstFrame r9; let r10 := afterFrame r9
  let subBits := firstFrame r10; let r11 := afterFrame r10
  let colBits := firstFrame r11; let accRows := afterFrame r11
  let mode := decodeNat modeBits
  if mode = 0 then
    if decide (decodeNat colBits < decodeNat mBits) then
      emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
        blkBits subBits (incBits colBits) (accRows ++ cellBits 0)
    else
      emitPack litsBits sBits mBits padBits [true] jBits cj6Bits cr18Bits r3Bits
        [] [] [] (accRows ++ [false])
  else if mode = 1 then
    if decide (decodeNat colBits < decodeNat mBits) then
      let cell := clauseCellRaw litsBits cj6Bits cr18Bits r3Bits blkBits subBits colBits
      emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
        blkBits subBits (incBits colBits) (accRows ++ cell)
    else
      let acc' := accRows ++ [false]
      let blk := decodeNat blkBits
      let sub := decodeNat subBits
      if blk = 0 then
        if decide (sub < 8) then
          emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
            blkBits (incBits subBits) [] acc'
        else
          emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
            [true] [] [] acc'
      else if decide (sub < 15) then
        emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
          blkBits (incBits subBits) [] acc'
      else if blk = 1 then
        emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
          [false, true] [] [] acc'
      else if blk = 2 then
        emitPack litsBits sBits mBits padBits modeBits jBits cj6Bits cr18Bits r3Bits
          [true, true] [] [] acc'
      else
        let j' := incBits jBits
        let mode' := if decide (decodeNat j' < decodeNat sBits) then [true] else [false, true]
        emitPack litsBits sBits mBits padBits mode' j' (incK 6 cj6Bits) (incK 18 cr18Bits)
          (incK 3 r3Bits) [] [] [] acc'
  else st

private theorem polyEmitStep : IsPolyTime emitStep := by
  have hF := polyFirstFrame; have hA := polyAfterFrame
  have hlits : IsPolyTime fun st => firstFrame st := hF
  have hr1 := hA
  have hs : IsPolyTime fun st => firstFrame (afterFrame st) := hr1.comp hF
  have hr2 := hr1.comp hA
  have hm := hr2.comp hF; have hr3 := hr2.comp hA
  have hpad := hr3.comp hF; have hr4 := hr3.comp hA
  have hmode := hr4.comp hF; have hr5 := hr4.comp hA
  have hj := hr5.comp hF; have hr6 := hr5.comp hA
  have hcj6 := hr6.comp hF; have hr7 := hr6.comp hA
  have hcr18 := hr7.comp hF; have hr8 := hr7.comp hA
  have hr3b := hr8.comp hF; have hr9 := hr8.comp hA
  have hblk := hr9.comp hF; have hr10 := hr9.comp hA
  have hsub := hr10.comp hF; have hr11 := hr10.comp hA
  have hcol := hr11.comp hF; have hacc := hr11.comp hA
  have mk : ∀ {f5 f6 f7 f8 f9 f10 f11 f12 f13 : List Bool → List Bool},
      IsPolyTime f5 → IsPolyTime f6 → IsPolyTime f7 → IsPolyTime f8 → IsPolyTime f9 →
      IsPolyTime f10 → IsPolyTime f11 → IsPolyTime f12 → IsPolyTime f13 →
      IsPolyTime fun st =>
        emitPack (firstFrame st) (firstFrame (afterFrame st))
          (firstFrame (afterFrame (afterFrame st)))
          (firstFrame (afterFrame (afterFrame (afterFrame st))))
          (f5 st) (f6 st) (f7 st) (f8 st) (f9 st) (f10 st) (f11 st) (f12 st) (f13 st) := by
    intro f5 f6 f7 f8 f9 f10 f11 f12 f13 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact polyPack hlits (polyPack hs (polyPack hm (polyPack hpad (polyPack h5
      (polyPack h6 (polyPack h7 (polyPack h8 (polyPack h9 (polyPack h10
        (polyPack h11 (polyPack h12 h13)))))))))))
  have hacc0 := polyAppend hacc (polyConst (cellBits 0))
  have haccF := polyAppend hacc (polyConst [false])
  have hcell := polyClauseCellRaw hlits hcj6 hcr18 hr3b hblk hsub hcol
  have haccC := polyAppend hacc hcell
  have hcolInc := hcol.comp polyIncBits
  have hsubInc := hsub.comp polyIncBits
  have hjInc := hj.comp polyIncBits
  have hmodeNext := polyIte (polyNatLt hjInc hs) (polyConst [true]) (polyConst [false, true])
  have hmode0 := polyIte (polyNatLt hcol hm)
    (mk hmode hj hcj6 hcr18 hr3b hblk hsub hcolInc hacc0)
    (mk (polyConst [true]) hj hcj6 hcr18 hr3b (polyConst []) (polyConst []) (polyConst []) haccF)
  have hmode1_end :=
    polyIte (polyNatEqConst 0 hblk)
      (polyIte (polyNatLt hsub (polyConst (encodeNat 8)))
        (mk hmode hj hcj6 hcr18 hr3b hblk hsubInc (polyConst []) haccF)
        (mk hmode hj hcj6 hcr18 hr3b (polyConst [true]) (polyConst []) (polyConst []) haccF)) <|
    polyIte (polyNatLt hsub (polyConst (encodeNat 15)))
      (mk hmode hj hcj6 hcr18 hr3b hblk hsubInc (polyConst []) haccF) <|
    polyIte (polyNatEqConst 1 hblk)
      (mk hmode hj hcj6 hcr18 hr3b (polyConst [false, true]) (polyConst []) (polyConst []) haccF) <|
    polyIte (polyNatEqConst 2 hblk)
      (mk hmode hj hcj6 hcr18 hr3b (polyConst [true, true]) (polyConst []) (polyConst []) haccF)
      (mk hmodeNext hjInc (hcj6.comp (polyIncK 6)) (hcr18.comp (polyIncK 18))
        (hr3b.comp (polyIncK 3)) (polyConst []) (polyConst []) (polyConst []) haccF)
  have hmode1 := polyIte (polyNatLt hcol hm)
    (mk hmode hj hcj6 hcr18 hr3b hblk hsub hcolInc haccC)
    hmode1_end
  have h := polyIte (polyNatEqConst 0 hmode) hmode0
    (polyIte (polyNatEqConst 1 hmode) hmode1 ⟨Turing.idComputableInPolyTime _⟩)
  convert h using 2 with st
  simp only [emitStep, emitPack, decode_encodeNat, decide_eq_true_eq, Function.comp_apply, id_eq]

private theorem emitPack_length (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : List Bool) :
    (emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12).length =
      2 * (f0.length + f1.length + f2.length + f3.length + f4.length + f5.length +
           f6.length + f7.length + f8.length + f9.length + f10.length + f11.length) +
      12 + f12.length := by
  simp only [emitPack, List.length_append, length_delimit]; omega

private theorem emitStep_length_le (st : List Bool) : (emitStep st).length ≤ st.length + 100 := by
  have hbody : ∀ (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : List Bool) (N : ℕ),
      2 * (f0.length + f1.length + f2.length + f3.length + f4.length + f5.length +
           f6.length + f7.length + f8.length + f9.length + f10.length + f11.length) +
      12 + f12.length ≤ N + 12 →
      (let mode := decodeNat f4
       if mode = 0 then
         if decide (decodeNat f11 < decodeNat f2) then
           emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 (incBits f11) (f12 ++ cellBits 0)
         else
           emitPack f0 f1 f2 f3 [true] f5 f6 f7 f8 [] [] [] (f12 ++ [false])
       else if mode = 1 then
         if decide (decodeNat f11 < decodeNat f2) then
           let cell := clauseCellRaw f0 f6 f7 f8 f9 f10 f11
           emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 (incBits f11) (f12 ++ cell)
         else
           let acc' := f12 ++ [false]
           let blk := decodeNat f9
           let sub := decodeNat f10
           if blk = 0 then
             if decide (sub < 8) then
               emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 (incBits f10) [] acc'
             else
               emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 [true] [] [] acc'
           else if decide (sub < 15) then
             emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 (incBits f10) [] acc'
           else if blk = 1 then
             emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 [false, true] [] [] acc'
           else if blk = 2 then
             emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 [true, true] [] [] acc'
           else
             let j' := incBits f5
             let mode' := if decide (decodeNat j' < decodeNat f1) then [true] else [false, true]
             emitPack f0 f1 f2 f3 mode' j' (incK 6 f6) (incK 18 f7)
               (incK 3 f8) [] [] [] acc'
       else st).length ≤ max st.length (N + 100) := by
    intro f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 N hbase
    have hc0 : (cellBits 0).length ≤ 10 := cellBits_length_le 0 (by omega)
    have hcc : (clauseCellRaw f0 f6 f7 f8 f9 f10 f11).length ≤ 10 :=
      clauseCellRaw_length_le f0 f6 f7 f8 f9 f10 f11
    have hiCol := incBits_length_le f11
    have hiSub := incBits_length_le f10
    have hiJ := incBits_length_le f5
    have hiC6 := incK_length_le 6 f6
    have hiC18 := incK_length_le 18 f7
    have hiR3 := incK_length_le 3 f8
    dsimp only
    by_cases hm0 : decodeNat f4 = 0
    · simp only [hm0, ↓reduceIte]
      by_cases hlt : decide (decodeNat f11 < decodeNat f2) = true
      · simp only [hlt, ↓reduceIte, emitPack_length, List.length_append]; omega
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, emitPack_length, List.length_append,
          List.length_cons, List.length_nil]; omega
    · simp only [hm0, ↓reduceIte]
      by_cases hm1 : decodeNat f4 = 1
      · simp only [hm1, ↓reduceIte]
        by_cases hlt : decide (decodeNat f11 < decodeNat f2) = true
        · simp only [hlt, ↓reduceIte, emitPack_length, List.length_append]; omega
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          by_cases hb0 : decodeNat f9 = 0
          · simp only [hb0, ↓reduceIte]
            by_cases hs8 : decide (decodeNat f10 < 8) = true
            · simp only [hs8, ↓reduceIte, emitPack_length, List.length_append, List.length_cons,
                List.length_nil]; omega
            · simp only [hs8, Bool.false_eq_true, ↓reduceIte, emitPack_length, List.length_append,
                List.length_cons, List.length_nil]; omega
          · simp only [hb0, ↓reduceIte]
            by_cases hs15 : decide (decodeNat f10 < 15) = true
            · simp only [hs15, ↓reduceIte, emitPack_length, List.length_append, List.length_cons,
                List.length_nil]; omega
            · simp only [hs15, Bool.false_eq_true, ↓reduceIte]
              by_cases hb1 : decodeNat f9 = 1
              · simp only [hb1, ↓reduceIte, emitPack_length, List.length_append, List.length_cons,
                  List.length_nil]; omega
              · simp only [hb1, ↓reduceIte]
                by_cases hb2 : decodeNat f9 = 2
                · simp only [hb2, ↓reduceIte, emitPack_length, List.length_append, List.length_cons,
                    List.length_nil]; omega
                · simp only [hb2, ↓reduceIte, emitPack_length, List.length_append, List.length_nil]
                  have hml : (if decide (decodeNat (incBits f5) < decodeNat f1) = true
                      then [true] else [false, true]).length ≤ 2 := by
                    split_ifs <;> decide
                  have hfl : ([false] : List Bool).length = 1 := rfl
                  omega
      · simp only [hm1, ↓reduceIte]; omega
  have hsum : ∀ (s : List Bool),
      let f0 := firstFrame s; let r1 := afterFrame s
      let f1 := firstFrame r1; let r2 := afterFrame r1
      let f2 := firstFrame r2; let r3 := afterFrame r2
      let f3 := firstFrame r3; let r4 := afterFrame r3
      let f4 := firstFrame r4; let r5 := afterFrame r4
      let f5 := firstFrame r5; let r6 := afterFrame r5
      let f6 := firstFrame r6; let r7 := afterFrame r6
      let f7 := firstFrame r7; let r8 := afterFrame r7
      let f8 := firstFrame r8; let r9 := afterFrame r8
      let f9 := firstFrame r9; let r10 := afterFrame r9
      let f10 := firstFrame r10; let r11 := afterFrame r10
      let f11 := firstFrame r11; let f12 := afterFrame r11
      2 * (f0.length + f1.length + f2.length + f3.length + f4.length + f5.length +
           f6.length + f7.length + f8.length + f9.length + f10.length + f11.length) +
      12 + f12.length ≤ s.length + 12 := by
    intro s
    have step : ∀ t : List Bool, 2 * (firstFrame t).length + (afterFrame t).length ≤ t.length := by
      intro t
      have h := firstFrame_afterFrame_length_le t
      simp only [List.length_append, length_delimit] at h
      omega
    have h0 := step s
    have h1 := step (afterFrame s)
    have h2 := step (afterFrame (afterFrame s))
    have h3 := step (afterFrame (afterFrame (afterFrame s)))
    have h4 := step (afterFrame (afterFrame (afterFrame (afterFrame s))))
    have h5 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
    have h6 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))))
    have h7 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame s)))))))
    have h8 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame s))))))))
    have h9 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame (afterFrame s)))))))))
    have h10 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s))))))))))
    have h11 := step (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))))))))
    omega
  have h := hbody _ _ _ _ _ _ _ _ _ _ _ _ _ st.length (hsum st)
  have hmax : max st.length (st.length + 100) = st.length + 100 := by omega
  rw [hmax] at h
  exact h

-- Simp helper for unpacking `emitPack`.
private def drop4 (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame s)))

private def drop12 (s : List Bool) : List Bool := drop4 (drop4 (drop4 s))

private theorem drop12_emitPack (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : List Bool) :
    drop12 (emitPack f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12) = f12 := by
  simp only [drop12, drop4, emitPack, afterFrame_delimit]

-- Fixed point at `mode = 2`.
private theorem emitStep_done_fixed (litsBits sBits mBits padBits jBits cj6Bits cr18Bits r3Bits
    blkBits subBits colBits accRows : List Bool) :
    ∀ k, emitStep^[k] (emitPack litsBits sBits mBits padBits [false, true] jBits cj6Bits cr18Bits
      r3Bits blkBits subBits colBits accRows) =
      emitPack litsBits sBits mBits padBits [false, true] jBits cj6Bits cr18Bits
        r3Bits blkBits subBits colBits accRows
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have h1 : emitStep (emitPack litsBits sBits mBits padBits [false, true] jBits cj6Bits cr18Bits
        r3Bits blkBits subBits colBits accRows) =
        emitPack litsBits sBits mBits padBits [false, true] jBits cj6Bits cr18Bits
          r3Bits blkBits subBits colBits accRows := by
      have d2 : decodeNat [false, true] = 2 := rfl
      simp [emitStep, emitPack, d2]
    rw [h1]
    exact emitStep_done_fixed litsBits sBits mBits padBits jBits cj6Bits cr18Bits r3Bits
      blkBits subBits colBits accRows k

-- Mode 0: emitting the root row of `m` zeros.
private theorem emitStep_root_cols (litsBits sBits padBits jBits cj6Bits cr18Bits r3Bits
    blkBits subBits : List Bool) (m : ℕ) :
    ∀ (d c : ℕ) (acc : List Bool), c + d = m →
      emitStep^[d] (emitPack litsBits sBits (encodeNat m) padBits [] jBits cj6Bits cr18Bits
        r3Bits blkBits subBits (encodeNat c) acc) =
        emitPack litsBits sBits (encodeNat m) padBits [] jBits cj6Bits cr18Bits
          r3Bits blkBits subBits (encodeNat m) (acc ++ (List.replicate d (cellBits 0)).flatten)
  | 0, c, acc, h => by subst h; simp
  | d + 1, c, acc, h => by
    rw [Function.iterate_succ_apply]
    have h0 : decodeNat [] = 0 := rfl
    have hlt : c < m := by omega
    have h1 : emitStep (emitPack litsBits sBits (encodeNat m) padBits [] jBits cj6Bits cr18Bits
        r3Bits blkBits subBits (encodeNat c) acc) =
        emitPack litsBits sBits (encodeNat m) padBits [] jBits cj6Bits cr18Bits
          r3Bits blkBits subBits (encodeNat (c + 1)) (acc ++ cellBits 0) := by
      simp [emitStep, emitPack, h0, decode_encodeNat, hlt, incBits_encodeNat]
    rw [h1, emitStep_root_cols litsBits sBits padBits jBits cj6Bits cr18Bits r3Bits
      blkBits subBits m d (c + 1) (acc ++ cellBits 0) (by omega)]
    simp [List.replicate_succ, List.append_assoc]

private theorem emitStep_root (litsBits sBits padBits jBits cj6Bits cr18Bits r3Bits : List Bool)
    (m : ℕ) :
    emitStep^[m + 1] (emitPack litsBits sBits (encodeNat m) padBits [] jBits cj6Bits cr18Bits
      r3Bits [] [] [] []) =
      emitPack litsBits sBits (encodeNat m) padBits [true] jBits cj6Bits cr18Bits
        r3Bits [] [] [] (delimit (bitEncode (List.replicate m 0))) := by
  rw [Function.iterate_succ_apply']
  have hzero : ([] : List Bool) = encodeNat 0 := rfl
  have hcols := emitStep_root_cols litsBits sBits padBits jBits cj6Bits cr18Bits r3Bits [] []
    m m 0 [] (by omega)
  rw [← hzero, List.nil_append] at hcols
  rw [hcols]
  have h0 : decodeNat [] = 0 := rfl
  simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h0, decode_encodeNat,
    Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [delimit_bitEncode_row, List.map_replicate]

-- Mode 1: emitting all `m` columns of a single clause row `(j, blk, sub)`.
private theorem emitStep_row_cols {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits)
    {s j : ℕ} (hlitsLen : lits.length = 3 * s) (hj : j < s) (padBits : List Bool)
    (blk sub : ℕ) (hblk : blk < 4) (hsub : if blk = 0 then sub < 9 else sub < 16) :
    let m := numCols s
    let t := if blk = 0 then sub else if blk = 1 then 9 + sub
      else if blk = 2 then 25 + sub else 41 + sub
    ∀ (d c : ℕ) (acc : List Bool), c + d = m →
      emitStep^[d] (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
        (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
        (encodeNat blk) (encodeNat sub) (encodeNat c) acc) =
        emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat blk) (encodeNat sub) (encodeNat m)
          (acc ++ ((List.range' c d).map fun col => cellBits (clauseCell lits s j t col)).flatten)
  | 0, c, acc, h => by subst h; simp
  | d + 1, c, acc, h => by
    rw [Function.iterate_succ_apply]
    have h1d : decodeNat [true] = 1 := rfl
    have hlt : c < numCols s := by omega
    have hcell := clauseCellRaw_eq hl hlitsLen hj blk sub c hsub hblk
    have hstep : emitStep (emitPack litsBits (encodeNat s) (encodeNat (numCols s)) padBits [true]
        (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
        (encodeNat (3 * j)) (encodeNat blk) (encodeNat sub) (encodeNat c) acc) =
        emitPack litsBits (encodeNat s) (encodeNat (numCols s)) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat blk) (encodeNat sub) (encodeNat (c + 1))
          (acc ++ cellBits (clauseCell lits s j
            (if blk = 0 then sub else if blk = 1 then 9 + sub
              else if blk = 2 then 25 + sub else 41 + sub) c)) := by
      simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d,
        one_ne_zero, ↓reduceIte, decode_encodeNat, hlt, decide_true, incBits_encodeNat, hcell]
    rw [hstep, emitStep_row_cols hl hlitsLen hj padBits blk sub hblk hsub d (c + 1) _ (by omega)]
    simp [List.range'_succ, List.append_assoc]

-- Helper for one complete row (its `m` columns plus closing `[false]` and counter transition).
private theorem emitStep_row_end {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits)
    {s j : ℕ} (hlitsLen : lits.length = 3 * s) (hj : j < s) (padBits : List Bool)
    (blk sub : ℕ) (hblk : blk < 4) (hsub : if blk = 0 then sub < 9 else sub < 16)
    (acc : List Bool) :
    let m := numCols s
    let t := if blk = 0 then sub else if blk = 1 then 9 + sub
      else if blk = 2 then 25 + sub else 41 + sub
    emitStep^[m + 1] (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
      (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
      (encodeNat blk) (encodeNat sub) [] acc) =
      emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
        (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
        (encodeNat blk) (encodeNat sub) (encodeNat m)
        (acc ++ ((List.range m).map fun col => cellBits (clauseCell lits s j t col)).flatten)) := by
  dsimp only
  rw [Function.iterate_succ_apply']
  have hzero : ([] : List Bool) = encodeNat 0 := rfl
  have hcols := emitStep_row_cols hl hlitsLen hj padBits blk sub hblk hsub (numCols s) 0 acc
    (by omega)
  rw [← hzero, ← List.range_eq_range'] at hcols
  rw [hcols]

private theorem row_enc_eq (lits : List (ℕ × Bool)) (s j t : ℕ) :
    ((List.range (numCols s)).map fun col => cellBits (clauseCell lits s j t col)).flatten ++
      [false] =
      delimit (bitEncode ((List.range (numCols s)).map fun col => clauseCell lits s j t col)) := by
  rw [delimit_bitEncode_row, List.map_map]; rfl

-- Emit a contiguous range of sub-rows `sub = a .. a + len - 1` within a single block `blk`.
private theorem emitStep_subrange {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits)
    {s j : ℕ} (hlitsLen : lits.length = 3 * s) (hj : j < s) (padBits : List Bool)
    (blk : ℕ) (hblk : blk < 4) :
    let m := numCols s
    let lim := if blk = 0 then 9 else 16
    let tOff := if blk = 0 then 0 else if blk = 1 then 9 else if blk = 2 then 25 else 41
    ∀ (d a : ℕ) (acc : List Bool), a + d < lim →
      emitStep^[d * (m + 1)] (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
        (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
        (encodeNat (3 * j)) (encodeNat blk) (encodeNat a) [] acc) =
        emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat blk) (encodeNat (a + d)) []
          (acc ++ ((List.range' a d).map fun sub =>
            delimit (bitEncode ((List.range m).map fun col =>
              clauseCell lits s j (tOff + sub) col))).flatten)
  | 0, a, acc, _ => by simp
  | d + 1, a, acc, h => by
    have hstepN : (d + 1) * (numCols s + 1) = d * (numCols s + 1) + (numCols s + 1) := by ring
    rw [hstepN, Function.iterate_add_apply]
    have hsub : if blk = 0 then a < 9 else a < 16 := by split_ifs at h ⊢ <;> omega
    rw [emitStep_row_end hl hlitsLen hj padBits blk a hblk hsub acc]
    have h1d : decodeNat [true] = 1 := rfl
    have hlt_sub : if blk = 0 then a < 8 else a < 15 := by split_ifs at h ⊢ <;> omega
    have heval : emitStep (emitPack litsBits (encodeNat s) (encodeNat (numCols s)) padBits [true]
        (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
        (encodeNat (3 * j)) (encodeNat blk) (encodeNat a) (encodeNat (numCols s))
        (acc ++ ((List.range (numCols s)).map fun col => cellBits (clauseCell lits s j
          (if blk = 0 then a else if blk = 1 then 9 + a
            else if blk = 2 then 25 + a else 41 + a) col)).flatten)) =
        emitPack litsBits (encodeNat s) (encodeNat (numCols s)) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat blk) (encodeNat (a + 1)) []
          (acc ++ delimit (bitEncode ((List.range (numCols s)).map fun col =>
            clauseCell lits s j ((if blk = 0 then 0 else if blk = 1 then 9
              else if blk = 2 then 25 else 41) + a) col))) := by
      have htEq : (if blk = 0 then a else if blk = 1 then 9 + a
          else if blk = 2 then 25 + a else 41 + a) =
          (if blk = 0 then 0 else if blk = 1 then 9 else if blk = 2 then 25 else 41) + a := by
        split_ifs <;> omega
      rw [htEq]
      by_cases hb0 : blk = 0
      · subst hb0
        have ha8 : a < 8 := by simpa using hlt_sub
        simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d, one_ne_zero,
          ↓reduceIte, decode_encodeNat, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ha8,
          decide_true, incBits_encodeNat, List.append_assoc, row_enc_eq]
      · have ha15 : a < 15 := by simp only [hb0, ↓reduceIte] at hlt_sub; exact hlt_sub
        simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d, one_ne_zero,
          ↓reduceIte, decode_encodeNat, Nat.lt_irrefl, decide_false, Bool.false_eq_true, hb0, ha15,
          decide_true, incBits_encodeNat, List.append_assoc, row_enc_eq]
    rw [heval, emitStep_subrange hl hlitsLen hj padBits blk hblk d (a + 1) _ (by omega)]
    have heq : a + 1 + d = a + (d + 1) := by omega
    rw [heq]
    simp [List.range'_succ, List.append_assoc]

-- Emit one full clause `j < s` (all 57 rows in `57 * (m + 1)` steps).
private theorem emitStep_clause {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits)
    {s j : ℕ} (hlitsLen : lits.length = 3 * s) (hj : j < s) (padBits acc : List Bool) :
    let m := numCols s
    let rowsJ := (List.range 57).map fun t =>
      (List.range m).map fun col => clauseCell lits s j t col
    emitStep^[57 * (m + 1)] (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
      (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
      (encodeNat (3 * j)) [] [] [] acc) =
      emitPack litsBits (encodeNat s) (encodeNat m) padBits
        (if j + 1 < s then [true] else [false, true]) (encodeNat (j + 1))
        (encodeNat (6 * s + 6 * (j + 1))) (encodeNat (12 * s + 18 * (j + 1)))
        (encodeNat (3 * (j + 1))) [] [] [] (acc ++ bitEncode rowsJ) := by
  dsimp only
  set m := numCols s
  have h1d : decodeNat [true] = 1 := rfl
  have h0e : ([] : List Bool) = encodeNat 0 := rfl
  -- Split `57 * (m + 1)` into `(8 + 1) + (15 + 1) + (15 + 1) + (15 + 1)` multiples of `(m + 1)`.
  have hsplit : 57 * (m + 1) = (m + 1) + (15 * (m + 1) + ((m + 1) + (15 * (m + 1) +
      ((m + 1) + (15 * (m + 1) + ((m + 1) + 8 * (m + 1))))))) := by ring
  have hadd : ∀ a b st, emitStep^[a + b] st = emitStep^[a] (emitStep^[b] st) :=
    fun a b st => Function.iterate_add_apply emitStep a b st
  rw [hsplit, hadd (m + 1), hadd (15 * (m + 1)), hadd (m + 1), hadd (15 * (m + 1)),
    hadd (m + 1), hadd (15 * (m + 1)), hadd (m + 1)]
  -- Block 0: sub 0..7 then sub 8.
  have hsub0 := emitStep_subrange hl hlitsLen hj padBits 0 (by omega) 8 0 acc (by decide)
  simp only [Nat.zero_add, ↓reduceIte, ← h0e] at hsub0
  rw [hsub0]
  rw [show emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
      (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j)) []
      (encodeNat 8) [] (acc ++ ((List.range' 0 8).map fun sub => delimit (bitEncode
        ((List.range m).map fun col => clauseCell lits s j sub col))).flatten) =
      emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
      (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j)) (encodeNat 0)
      (encodeNat 8) [] (acc ++ ((List.range' 0 8).map fun sub => delimit (bitEncode
        ((List.range m).map fun col => clauseCell lits s j sub col))).flatten) from rfl]
  rw [emitStep_row_end hl hlitsLen hj padBits 0 8 (by omega) (by decide)]
  have hb0_end : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
      (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
      (encodeNat (3 * j)) (encodeNat 0) (encodeNat 8) (encodeNat m)
      ((acc ++ ((List.range' 0 8).map fun sub => delimit (bitEncode ((List.range m).map
        fun col => clauseCell lits s j sub col))).flatten) ++
        ((List.range m).map fun col => cellBits (clauseCell lits s j 8 col)).flatten)) =
      emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
        (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
        (encodeNat 1) (encodeNat 0) []
        (acc ++ ((List.range' 0 9).map fun t => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j t col))).flatten) := by
    have hev : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
        (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
        (encodeNat (3 * j)) (encodeNat 0) (encodeNat 8) (encodeNat m)
        ((acc ++ ((List.range' 0 8).map fun sub => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j sub col))).flatten) ++
          ((List.range m).map fun col => cellBits (clauseCell lits s j 8 col)).flatten)) =
        emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat 1) (encodeNat 0) []
          (((acc ++ ((List.range' 0 8).map fun sub => delimit (bitEncode ((List.range m).map
            fun col => clauseCell lits s j sub col))).flatten) ++
            ((List.range m).map fun col => cellBits (clauseCell lits s j 8 col)).flatten) ++
            [false]) := by
      simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d, one_ne_zero,
        ↓reduceIte, decode_encodeNat, Nat.lt_irrefl, decide_false, Bool.false_eq_true]
      rfl
    rw [hev]
    congr 1
    rw [List.append_assoc _ _ [false], row_enc_eq]
    rw [show List.range' 0 9 = List.range' 0 8 ++ [8] from rfl]
    simp [List.append_assoc]; rfl
  rw [show (if (0 : ℕ) = 0 then (8 : ℕ) else if (0 : ℕ) = 1 then 9 + 8
    else if (0 : ℕ) = 2 then 25 + 8 else 41 + 8) = 8 from rfl]
  rw [hb0_end]
  -- Block 1: sub 0..14 then sub 15.
  rw [emitStep_subrange hl hlitsLen hj padBits 1 (by omega) 15 0 _ (by decide)]
  simp only [Nat.zero_add, one_ne_zero, ↓reduceIte]
  rw [emitStep_row_end hl hlitsLen hj padBits 1 15 (by omega) (by decide)]
  have hb1_end : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
      (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
      (encodeNat (3 * j)) (encodeNat 1) (encodeNat 15) (encodeNat m)
      ((acc ++ ((List.range' 0 9).map fun t => delimit (bitEncode ((List.range m).map
        fun col => clauseCell lits s j t col))).flatten ++
        ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j (9 + sub) col))).flatten) ++
        ((List.range m).map fun col => cellBits (clauseCell lits s j 24 col)).flatten)) =
      emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
        (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
        (encodeNat 2) (encodeNat 0) []
        (acc ++ ((List.range' 0 25).map fun t => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j t col))).flatten) := by
    have hev : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
        (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
        (encodeNat (3 * j)) (encodeNat 1) (encodeNat 15) (encodeNat m)
        ((acc ++ ((List.range' 0 9).map fun t => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j t col))).flatten ++
          ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
            fun col => clauseCell lits s j (9 + sub) col))).flatten) ++
          ((List.range m).map fun col => cellBits (clauseCell lits s j 24 col)).flatten)) =
        emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat 2) (encodeNat 0) []
          (((acc ++ ((List.range' 0 9).map fun t => delimit (bitEncode ((List.range m).map
            fun col => clauseCell lits s j t col))).flatten ++
            ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
              fun col => clauseCell lits s j (9 + sub) col))).flatten) ++
            ((List.range m).map fun col => cellBits (clauseCell lits s j 24 col)).flatten) ++
            [false]) := by
      simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d, one_ne_zero,
        ↓reduceIte, decode_encodeNat, Nat.lt_irrefl, decide_false, Bool.false_eq_true]
      rfl
    rw [hev]
    congr 1
    rw [List.append_assoc _ _ [false], row_enc_eq]
    have hr25 : List.range' 0 25 = List.range' 0 9 ++ (List.range' 0 15).map (9 + ·) ++ [24] := by
      decide
    rw [hr25]; simp [List.map_map, Function.comp_def, List.append_assoc]; rfl
  rw [show (if (1 : ℕ) = 0 then (15 : ℕ) else if (1 : ℕ) = 1 then 9 + 15
    else if (1 : ℕ) = 2 then 25 + 15 else 41 + 15) = 24 from rfl]
  rw [hb1_end]
  -- Block 2: sub 0..14 then sub 15.
  rw [emitStep_subrange hl hlitsLen hj padBits 2 (by omega) 15 0 _ (by decide)]
  simp only [Nat.zero_add, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
  rw [emitStep_row_end hl hlitsLen hj padBits 2 15 (by omega) (by decide)]
  have hb2_end : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
      (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
      (encodeNat (3 * j)) (encodeNat 2) (encodeNat 15) (encodeNat m)
      ((acc ++ ((List.range' 0 25).map fun t => delimit (bitEncode ((List.range m).map
        fun col => clauseCell lits s j t col))).flatten ++
        ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j (25 + sub) col))).flatten) ++
        ((List.range m).map fun col => cellBits (clauseCell lits s j 40 col)).flatten)) =
      emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
        (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
        (encodeNat 3) (encodeNat 0) []
        (acc ++ ((List.range' 0 41).map fun t => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j t col))).flatten) := by
    have hev : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
        (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
        (encodeNat (3 * j)) (encodeNat 2) (encodeNat 15) (encodeNat m)
        ((acc ++ ((List.range' 0 25).map fun t => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j t col))).flatten ++
          ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
            fun col => clauseCell lits s j (25 + sub) col))).flatten) ++
          ((List.range m).map fun col => cellBits (clauseCell lits s j 40 col)).flatten)) =
        emitPack litsBits (encodeNat s) (encodeNat m) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          (encodeNat 3) (encodeNat 0) []
          (((acc ++ ((List.range' 0 25).map fun t => delimit (bitEncode ((List.range m).map
            fun col => clauseCell lits s j t col))).flatten ++
            ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
              fun col => clauseCell lits s j (25 + sub) col))).flatten) ++
            ((List.range m).map fun col => cellBits (clauseCell lits s j 40 col)).flatten) ++
            [false]) := by
      simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d, one_ne_zero,
        show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte, decode_encodeNat,
        Nat.lt_irrefl, decide_false, Bool.false_eq_true]
      rfl
    rw [hev]
    congr 1
    rw [List.append_assoc _ _ [false], row_enc_eq]
    have hr41 : List.range' 0 41 = List.range' 0 25 ++ (List.range' 0 15).map (25 + ·) ++ [40] := by
      decide
    rw [hr41]; simp [List.map_map, Function.comp_def, List.append_assoc]; rfl
  rw [show (if (2 : ℕ) = 0 then (15 : ℕ) else if (2 : ℕ) = 1 then 9 + 15
    else if (2 : ℕ) = 2 then 25 + 15 else 41 + 15) = 40 from rfl]
  rw [hb2_end]
  -- Block 3: sub 0..14 then sub 15.
  rw [emitStep_subrange hl hlitsLen hj padBits 3 (by omega) 15 0 _ (by decide)]
  simp only [Nat.zero_add, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
    show ¬ (3 = 2) by omega, ↓reduceIte]
  rw [emitStep_row_end hl hlitsLen hj padBits 3 15 (by omega) (by decide)]
  rw [show (if (3 : ℕ) = 0 then (15 : ℕ) else if (3 : ℕ) = 1 then 9 + 15
    else if (3 : ℕ) = 2 then 25 + 15 else 41 + 15) = 56 from rfl]
  have hev3 : emitStep (emitPack litsBits (encodeNat s) (encodeNat m) padBits [true]
      (encodeNat j) (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j))
      (encodeNat (3 * j)) (encodeNat 3) (encodeNat 15) (encodeNat m)
      ((acc ++ ((List.range' 0 41).map fun t => delimit (bitEncode ((List.range m).map
        fun col => clauseCell lits s j t col))).flatten ++
        ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j (41 + sub) col))).flatten) ++
        ((List.range m).map fun col => cellBits (clauseCell lits s j 56 col)).flatten)) =
      emitPack litsBits (encodeNat s) (encodeNat m) padBits
        (if j + 1 < s then [true] else [false, true]) (encodeNat (j + 1))
        (encodeNat (6 * s + 6 * (j + 1))) (encodeNat (12 * s + 18 * (j + 1)))
        (encodeNat (3 * (j + 1))) [] [] []
        (((acc ++ ((List.range' 0 41).map fun t => delimit (bitEncode ((List.range m).map
          fun col => clauseCell lits s j t col))).flatten ++
          ((List.range' 0 15).map fun sub => delimit (bitEncode ((List.range m).map
            fun col => clauseCell lits s j (41 + sub) col))).flatten) ++
          ((List.range m).map fun col => cellBits (clauseCell lits s j 56 col)).flatten) ++
          [false]) := by
    have e6 : 6 * s + 6 * j + 6 = 6 * s + 6 * (j + 1) := by ring
    have e18 : 12 * s + 18 * j + 18 = 12 * s + 18 * (j + 1) := by ring
    have e3 : 3 * j + 3 = 3 * (j + 1) := by ring
    simp only [emitStep, emitPack, firstFrame_delimit, afterFrame_delimit, h1d, one_ne_zero,
      show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, ↓reduceIte,
      decode_encodeNat, Nat.lt_irrefl, decide_false, Bool.false_eq_true, incBits_encodeNat,
      incK_encodeNat, decide_eq_true_eq, e6, e18, e3]
  rw [hev3]
  congr 1
  rw [List.append_assoc _ _ [false], row_enc_eq]
  have hr57 : List.range 57 = List.range' 0 41 ++ (List.range' 0 15).map (41 + ·) ++ [56] := by
    decide
  have hbe : bitEncode ((List.range 57).map fun t =>
      (List.range m).map fun col => clauseCell lits s j t col) =
      ((List.range 57).map fun t =>
        delimit (bitEncode ((List.range m).map fun col => clauseCell lits s j t col))).flatten := by
    change ((((List.range 57).map fun t =>
      (List.range m).map fun col => clauseCell lits s j t col).map bitEncode).map
        delimit).flatten = _
    simp [List.map_map, Function.comp_def]
  rw [hbe, hr57]
  simp [List.map_map, Function.comp_def, List.append_assoc]; rfl

-- Emit clauses `j .. s - 1` (`d = s - j ≥ 1`).
private theorem emitStep_clauses {litsBits : List Bool} {lits : List (ℕ × Bool)}
    (hl : bitDecode (α := List (ℕ × Bool)) litsBits = some lits)
    {s : ℕ} (hlitsLen : lits.length = 3 * s) (padBits : List Bool) :
    ∀ (d j : ℕ) (acc : List Bool), 0 < d → j + d = s →
      emitStep^[d * 57 * (numCols s + 1)]
        (emitPack litsBits (encodeNat s) (encodeNat (numCols s)) padBits [true] (encodeNat j)
          (encodeNat (6 * s + 6 * j)) (encodeNat (12 * s + 18 * j)) (encodeNat (3 * j))
          [] [] [] acc) =
        emitPack litsBits (encodeNat s) (encodeNat (numCols s)) padBits [false, true]
          (encodeNat s) (encodeNat (6 * s + 6 * s)) (encodeNat (12 * s + 18 * s))
          (encodeNat (3 * s)) [] [] []
          (acc ++ bitEncode ((List.range' j d).flatMap fun r =>
            (List.range 57).map fun t =>
              (List.range (numCols s)).map fun col => clauseCell lits s r t col))
  | 0, _, _, hd, _ => by omega
  | 1, j, acc, _, h => by
    have hj : j < s := by omega
    have hjs : j + 1 = s := by omega
    have hstep : 1 * 57 * (numCols s + 1) = 57 * (numCols s + 1) := by ring
    rw [hstep, emitStep_clause hl hlitsLen hj padBits acc]
    have hr1 : List.range' j 1 = [j] := rfl
    simp [hjs, hr1]
  | d + 2, j, acc, _, h => by
    have hj : j < s := by omega
    have hj1 : j + 1 < s := by omega
    have hstep : (d + 2) * 57 * (numCols s + 1) =
        (d + 1) * 57 * (numCols s + 1) + 57 * (numCols s + 1) := by ring
    rw [hstep, Function.iterate_add_apply, emitStep_clause hl hlitsLen hj padBits acc]
    simp only [hj1, ↓reduceIte]
    rw [emitStep_clauses hl hlitsLen padBits (d + 1) (j + 1) _ (by omega) (by omega)]
    congr 1
    have happ : ∀ (A B : List (List ℕ)), bitEncode A ++ bitEncode B = bitEncode (A ++ B) := by
      intro A B
      change ((A.map bitEncode).map delimit).flatten ++ ((B.map bitEncode).map delimit).flatten =
        (((A ++ B).map bitEncode).map delimit).flatten
      simp
    rw [List.append_assoc, happ]
    congr 2

-- Putting the matrix emitter together.
private def emitInit (φBits : List Bool) : List Bool :=
  let litsBits := unframeBits φBits
  let cnt := countClausesRaw φBits
  let c1 := afterFrame cnt
  let sBits := firstFrame c1
  let c2 := afterFrame c1
  let s6Bits := firstFrame c2
  let c3 := afterFrame c2
  let s12Bits := firstFrame c3
  let mBits := afterFrame c3
  emitPack litsBits sBits mBits (bigPad φBits) [] [] s6Bits s12Bits [] [] [] [] []

private def emitIter (b : List Bool) : List Bool :=
  emitStep^[(bitEncode b).length + 1] b

private def emitMatrixRaw : List Bool → List Bool :=
  drop12 ∘ emitIter ∘ emitInit

private theorem polyEmitInit : IsPolyTime emitInit := by
  have hF := polyFirstFrame; have hA := polyAfterFrame
  have hlits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hcnt := polyCountClausesRaw
  have hc1 := hcnt.comp hA
  have hs := hc1.comp hF
  have hc2 := hc1.comp hA
  have hs6 := hc2.comp hF
  have hc3 := hc2.comp hA
  have hs12 := hc3.comp hF
  have hm := hc3.comp hA
  have hp8 := polyPack (polyConst []) (polyPack (polyConst []) (polyPack (polyConst [])
    (polyPack (polyConst []) (polyConst []))))
  have hp6 := polyPack hs6 (polyPack hs12 hp8)
  have hp4 := polyPack (polyConst []) (polyPack (polyConst []) hp6)
  have hp2 := polyPack hm (polyPack polyBigPad hp4)
  have h := polyPack hlits (polyPack hs hp2)
  convert h using 2 with φBits
  simp only [emitInit, emitPack, Function.comp_apply]

private theorem polyDrop12 : IsPolyTime drop12 := by
  have hA := polyAfterFrame
  have hd4 : IsPolyTime drop4 := ((hA.comp hA).comp hA).comp hA
  exact (hd4.comp hd4).comp hd4

private theorem polyEmitIter : IsPolyTime emitIter :=
  IsPolyTime.iterate polyEmitStep (3 * 100) fun t => by
    rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]
    have := emitStep_length_le t
    omega

private theorem polyEmitMatrixRaw : IsPolyTime emitMatrixRaw :=
  (polyEmitInit.comp polyEmitIter).comp polyDrop12

private theorem emitMatrixRaw_decode {n : ℕ} {φBits : List Bool} {φ : Cslib.Logic.LegacyPL.CNF}
    (hφ : bitDecode (α := Cslib.Logic.LegacyPL.CNF) φBits = some φ)
    (hw : MonotoneThreeSat.WellFormed (n, φ)) (hne : φ ≠ []) :
    emitMatrixRaw φBits = bitEncode (matrixRows φ) := by
  have hs : 0 < φ.length := List.length_pos_iff.mpr hne
  have hlits := decode_unframeBits_flatten hφ
  have hlitsLen := flatten_length_of_wf hw
  have hcnt := countClausesRaw_decode hφ
  have hsLe : φ.length ≤ φBits.length := decoded_list_length_le hφ
  set s := φ.length
  set m := numCols s
  set litsBits := unframeBits φBits
  set padBits := bigPad φBits
  set init := emitPack litsBits (encodeNat s) (encodeNat m) padBits [] []
    (encodeNat (6 * s)) (encodeNat (12 * s)) [] [] [] [] []
  have hinit_eq : emitMatrixRaw φBits =
      drop12 (emitStep^[(bitEncode init).length + 1] init) := by
    simp only [emitMatrixRaw, emitIter, emitInit, Function.comp_apply, hcnt, cntPack,
      firstFrame_delimit, afterFrame_delimit, init, litsBits, padBits, s, m, numCols]
  rw [hinit_eq]
  have hsteps : (1 + 57 * s) * (m + 1) ≤ (bitEncode init).length + 1 := by
    have hpadLen : (bigPad φBits).length = 2025 * (φBits.length + 1) ^ 2 := bigPad_length φBits
    have hinitLen : padBits.length ≤ init.length := by
      simp only [init, emitPack, List.length_append, length_delimit]
      omega
    have hbeLen : init.length ≤ (bitEncode init).length := by
      rw [Cslib.Complexity.DenseSAT.Converter.length_bitEncode_list]; omega
    have hsq : (s + 1) ^ 2 ≤ (φBits.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hnum : (1 + 57 * s) * (30 * s + 1) ≤ 2025 * (s + 1) ^ 2 := by nlinarith
    have hm_eq : m = 30 * s := rfl
    rw [hm_eq]
    dsimp only [padBits] at hinitLen
    omega
  set N := (bitEncode init).length + 1
  set rem := N - (1 + 57 * s) * (m + 1)
  have hN : N = rem + (s * 57 * (m + 1) + (m + 1)) := by
    have : (1 + 57 * s) * (m + 1) = s * 57 * (m + 1) + (m + 1) := by ring
    omega
  rw [hN, Function.iterate_add_apply, Function.iterate_add_apply]
  have hroot := emitStep_root litsBits (encodeNat s) padBits [] (encodeNat (6 * s))
    (encodeNat (12 * s)) [] m
  rw [show init = emitPack litsBits (encodeNat s) (encodeNat m) padBits [] []
    (encodeNat (6 * s)) (encodeNat (12 * s)) [] [] [] [] [] from rfl]
  rw [hroot]
  have hzero : ([] : List Bool) = encodeNat 0 := rfl
  have h6 : 6 * s = 6 * s + 6 * 0 := by omega
  have h12 : 12 * s = 12 * s + 18 * 0 := by omega
  have h3 : 0 = 3 * 0 := rfl
  have hcl := emitStep_clauses hlits hlitsLen padBits s 0 (delimit (bitEncode (List.replicate m 0)))
    hs (by omega)
  rw [← h6, ← h12, ← h3, ← hzero] at hcl
  rw [hcl, emitStep_done_fixed, drop12_emitPack, ← List.range_eq_range']
  rfl

-- The complete polynomial-time reduction from MONOTONE 3-SAT to IPPH.
private def reduce (x : List Bool) : List Bool :=
  if !validRaw x then bitEncode noInst
  else if (afterFrame x).isEmpty then bitEncode yesInst
  else
    let φBits := afterFrame x
    let mBits := afterFrame (afterFrame (afterFrame (afterFrame (countClausesRaw φBits))))
    delimit mBits ++ emitMatrixRaw φBits

private theorem isPolyTime_reduce : IsPolyTime reduce := by
  have hA := polyAfterFrame
  have hcnt := hA.comp polyCountClausesRaw
  have hm := (((hcnt.comp hA).comp hA).comp hA).comp hA
  have hmat := hA.comp polyEmitMatrixRaw
  have h := polyIte (polyNotB polyValidRaw) (polyConst (bitEncode noInst))
    (polyIte (hA.comp polyIsEmpty) (polyConst (bitEncode yesInst))
      (polyPack hm hmat))
  have heq : (fun x => if !validRaw x then bitEncode noInst
      else if (afterFrame x).isEmpty then bitEncode yesInst
      else delimit (afterFrame (afterFrame (afterFrame (afterFrame
        (countClausesRaw (afterFrame x)))))) ++ emitMatrixRaw (afterFrame x)) = reduce :=
    funext fun _ => rfl
  rw [← heq]
  simpa only [Function.comp_apply] using h

private theorem monotoneThreeSatDec_eq_ipphDec_reduce (x : List Bool) :
    monotoneThreeSatDec x = incompletePerfectPhylogenyHaplotypingDec (reduce x) := by
  classical
  by_cases hv : validRaw x = true
  · obtain ⟨⟨n, φ⟩, hx, hw⟩ := (validRaw_iff x).mp hv
    obtain ⟨_, hφ⟩ := decode_pair_fields hx
    have hmt : monotoneThreeSatDec x = decide (MonotoneThreeSatFeasible (n, φ)) := by
      simp [monotoneThreeSatDec, hx, hw]
    rw [hmt]
    cases φ with
    | nil =>
      have hemp : (afterFrame x).isEmpty = true := by
        change (undelimitBlocks (afterFrame x)).bind (List.mapM bitDecode) = some [] at hφ
        obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hφ
        have hlen := length_eq_of_mapM_eq_some bitDecode hm
        have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        rw [blocks_decode_sound hbs, hbs0]; rfl
      have hred : reduce x = bitEncode yesInst := by simp [reduce, hv, hemp]
      rw [hred]
      simp only [incompletePerfectPhylogenyHaplotypingDec, bitDecode_bitEncode,
        decide_eq_true yesInst_wf_feasible]
      have hfeas : MonotoneThreeSatFeasible (n, []) :=
        ⟨List.replicate n false, by simp, by simp [Cslib.Logic.LegacyPL.CNF.Satisfies]⟩
      simp [hfeas]
    | cons C Cs =>
      have hne : C :: Cs ≠ [] := List.cons_ne_nil C Cs
      have hemp : (afterFrame x).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff]
        intro hnil
        rw [hnil] at hφ
        have h0 : bitDecode (α := Cslib.Logic.LegacyPL.CNF) [] = some [] := rfl
        rw [h0] at hφ; cases hφ
      have hcnt := countClausesRaw_decode hφ
      have hmat := emitMatrixRaw_decode hφ hw hne
      have hred : reduce x = bitEncode (toIpph (n, C :: Cs)) := by
        simp only [reduce, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hemp, hcnt, cntPack,
          afterFrame_delimit, hmat]
        simp only [toIpph, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, numCols]
        rfl
      rw [hred]
      rw [Bool.eq_iff_iff]
      simp only [incompletePerfectPhylogenyHaplotypingDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact toIpph_iff hw
  · have hvf : validRaw x = false := Bool.eq_false_iff.mpr hv
    have hred : reduce x = bitEncode noInst := by simp [reduce, hvf]
    rw [hred]
    have hno : incompletePerfectPhylogenyHaplotypingDec (bitEncode noInst) = false := by
      simp [incompletePerfectPhylogenyHaplotypingDec, bitDecode_bitEncode, not_noInst_wf_feasible]
    rw [hno]
    cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
    | none => simp [monotoneThreeSatDec, hx]
    | some i =>
      simp only [monotoneThreeSatDec, hx, decide_eq_false_iff_not]
      rintro ⟨hw, _⟩
      exact hv ((validRaw_iff x).mpr ⟨i, hx, hw⟩)

public theorem monotoneThreeSatDec_polyManyOneRed_ipphDec :
    Cslib.Complexity.PolyManyOneRed monotoneThreeSatDec incompletePerfectPhylogenyHaplotypingDec :=
  ⟨reduce, isPolyTime_reduce, monotoneThreeSatDec_eq_ipphDec_reduce⟩

end MetaMathlibExt.Complexity.NPComplete.IncompletePerfectPhylogenyHaplotyping.Internal
