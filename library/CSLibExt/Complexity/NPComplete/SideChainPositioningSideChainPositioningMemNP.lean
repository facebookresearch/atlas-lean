/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Side-chain positioning belongs to NP

* `sideChainPositioning_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SideChainPositioning

/-- An instance: the number `p` of positions, the position of each rotamer, the self energies,
the pairwise energy matrix (rows and columns indexed by rotamers), and the bound `K`. -/
abbrev SideChainPositioningInstance :=
  ℕ × List ℕ × List (ℕ × ℕ) × List (List (ℕ × ℕ)) × (ℕ × ℕ)

/-- The integer `a - b` encoded by the pair `(a, b)`. -/
def intOf (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - (z.2 : ℤ)

/-- Well-formedness of an instance: every rotamer is at one of the positions `0, …, p - 1`,
every position has at least one rotamer, there is one self energy per rotamer, and the pairwise
energies form an `R × R` matrix. -/
def WellFormed (i : SideChainPositioningInstance) : Prop :=
  (∀ j ∈ i.2.1, j < i.1) ∧ (∀ j < i.1, j ∈ i.2.1) ∧
    i.2.2.1.length = i.2.1.length ∧ i.2.2.2.1.length = i.2.1.length ∧
    ∀ row ∈ i.2.2.2.1, row.length = i.2.1.length

/-- The self energy `E(r)` of rotamer `r`. -/
def selfEnergy (i : SideChainPositioningInstance) (r : ℕ) : ℤ :=
  intOf (i.2.2.1.getD r (0, 0))

/-- The pairwise energy `E(r, s)` of rotamers `r` and `s`. -/
def pairEnergy (i : SideChainPositioningInstance) (r s : ℕ) : ℤ :=
  intOf ((i.2.2.2.1.getD r []).getD s (0, 0))

/-- The total energy `∑ᵢ E(rᵢ) + ∑ᵢ ∑_{j < i} E(rᵢ, rⱼ)` of the choice `c` of rotamers. -/
def totalEnergy (i : SideChainPositioningInstance) (c : Fin i.1 → ℕ) : ℤ :=
  ∑ a, selfEnergy i (c a) + ∑ a, ∑ b ∈ Finset.Iio a, pairEnergy i (c a) (c b)

/-- There is a choice of one rotamer at each position with total energy at most `K`. -/
def SideChainPositioningFeasible (i : SideChainPositioningInstance) : Prop :=
  ∃ c : Fin i.1 → ℕ, (∀ a, c a < i.2.1.length ∧ i.2.1.getD (c a) 0 = a) ∧
    totalEnergy i c ≤ intOf i.2.2.2.2

open Classical in
/-- SIDE-CHAIN POSITIONING as a decision problem over bitstrings. -/
noncomputable def sideChainPositioningDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SideChainPositioningInstance) x with
  | some i => decide (WellFormed i ∧ SideChainPositioningFeasible i)
  | none => false

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.Partition (reduceToSubsetSum)
open MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine
  (isPolyTime_reduceToSubsetSum)

private abbrev Bits := List Bool

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Raw polynomial maps preserve decoding, including noncanonical binary payloads.
private structure EncodedMap (f : α → β) where
  raw : Bits → Bits
  poly : IsPolyTime raw
  correct : ∀ {s a}, bitDecode s = some a → bitDecode (raw s) = some (f a)

private structure EncodedTest (P : α → Prop) where
  raw : Bits → Bool
  poly : IsPolyTime raw
  correct : ∀ {s a}, bitDecode s = some a → (raw s = true ↔ P a)

private theorem decodePack {s t : Bits} {a : α} {b : β}
    (hs : bitDecode s = some a) (ht : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [hs, ht]

private def EncodedMap.thenMap {f : α → β} {g : β → γ}
    (F : EncodedMap f) (G : EncodedMap g) : EncodedMap (fun a => g (f a)) :=
  ⟨fun s => G.raw (F.raw s), F.poly.comp G.poly, fun h => G.correct (F.correct h)⟩

private def EncodedMap.pair {f : α → β} {g : α → γ}
    (F : EncodedMap f) (G : EncodedMap g) : EncodedMap (fun a => (f a, g a)) :=
  ⟨fun s => delimit (F.raw s) ++ G.raw s, polyPack F.poly G.poly,
    fun h => decodePack (F.correct h) (G.correct h)⟩

private def EncodedMap.test {f : α → β} {P : β → Prop}
    (F : EncodedMap f) (T : EncodedTest P) : EncodedTest (fun a => P (f a)) :=
  ⟨fun s => T.raw (F.raw s), F.poly.comp T.poly, fun h => T.correct (F.correct h)⟩

private def fstMap : EncodedMap (Prod.fst : α × β → α) :=
  ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def sndMap : EncodedMap (Prod.snd : α × β → β) :=
  ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def EncodedMap.fst {f : α → β × γ} (F : EncodedMap f) :
    EncodedMap (fun a => (f a).1) := F.thenMap fstMap

private def EncodedMap.snd {f : α → β × γ} (F : EncodedMap f) :
    EncodedMap (fun a => (f a).2) := F.thenMap sndMap

private def idMap : EncodedMap (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

private def constMap (b : β) : EncodedMap (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private def EncodedTest.and {P Q : α → Prop}
    (S : EncodedTest P) (T : EncodedTest Q) : EncodedTest (fun a => P a ∧ Q a) :=
  ⟨fun s => S.raw s && T.raw s, combine Bool.and S.poly T.poly,
    fun h => by rw [Bool.and_eq_true, S.correct h, T.correct h]⟩

private def EncodedTest.or {P Q : α → Prop}
    (S : EncodedTest P) (T : EncodedTest Q) : EncodedTest (fun a => P a ∨ Q a) :=
  ⟨fun s => S.raw s || T.raw s, combine Bool.or S.poly T.poly,
    fun h => by rw [Bool.or_eq_true, S.correct h, T.correct h]⟩

private def EncodedTest.not {P : α → Prop} (T : EncodedTest P) :
    EncodedTest (fun a => ¬ P a) :=
  ⟨fun s => !T.raw s, polyNotB T.poly, fun h => by simp [← T.correct h]⟩

private def EncodedMap.choose {P : α → Prop} [DecidablePred P] {f g : α → β}
    (T : EncodedTest P) (F : EncodedMap f) (G : EncodedMap g) :
    EncodedMap (fun a => if P a then f a else g a) :=
  ⟨fun s => if T.raw s then F.raw s else G.raw s, polyIte T.poly F.poly G.poly, fun {s a} h => by
    by_cases ha : P a
    · rw [ite_eq_left ha, ite_eq_left ((T.correct h).mpr ha)]
      exact F.correct h
    · rw [ite_eq_right ha, ite_eq_right (fun hs => ha ((T.correct h).mp hs))]
      exact G.correct h⟩

private theorem decodeNat_eq {s : Bits} {a : ℕ} (h : bitDecode s = some a) :
    decodeNat s = a := Option.some.inj h

private def EncodedMap.lt {f g : α → ℕ} (F : EncodedMap f) (G : EncodedMap g) :
    EncodedTest (fun a => f a < g a) :=
  ⟨fun s => decide (decodeNat (F.raw s) < decodeNat (G.raw s)), polyNatLt F.poly G.poly,
    fun h => by simp [decodeNat_eq (F.correct h), decodeNat_eq (G.correct h)]⟩

private def EncodedMap.eq {f g : α → ℕ} (F : EncodedMap f) (G : EncodedMap g) :
    EncodedTest (fun a => f a = g a) :=
  ⟨fun s => decide (decodeNat (F.raw s) = decodeNat (G.raw s)), polyNatEq F.poly G.poly,
    fun h => by simp [decodeNat_eq (F.correct h), decodeNat_eq (G.correct h)]⟩

private def EncodedMap.atD {j : α → ℕ} {xs : α → List β} (J : EncodedMap j)
    (X : EncodedMap xs) (defaultValue : β) : EncodedMap (fun a => (xs a).getD (j a) defaultValue) :=
  ⟨fun s => if frameLt (J.raw s) (X.raw s) then frameAt (J.raw s) (X.raw s)
      else bitEncode defaultValue,
    polyIte (polyFrameLt J.poly X.poly) (polyFrameAt J.poly X.poly) (polyConst _), fun {s a} h => by
    have hJ := decodeNat_eq (J.correct h)
    have hX := X.correct h
    rw [frameLt_decode hX, hJ]
    by_cases hj : j a < (xs a).length
    · have hd := frameAt_decode hX (j := J.raw s) (by simpa [hJ] using hj)
      simpa [hj, hJ, List.getD_eq_getElem] using hd
    · simp [hj]⟩

private def EncodedMap.all {c : α → β} {xs : α → List γ} {P : β × γ → Prop}
    (C : EncodedMap c) (X : EncodedMap xs) (T : EncodedTest P) :
    EncodedTest (fun a => ∀ x ∈ xs a, P (c a, x)) :=
  ⟨fun s => allF (fun t u => T.raw (delimit t ++ u)) (C.raw s) (X.raw s),
    polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp T.poly) C.poly X.poly,
    fun {s a} h => by
      have he : allF (fun t u => T.raw (delimit t ++ u)) (C.raw s) (X.raw s) =
          (xs a).all (fun x => @decide (P (c a, x)) (Classical.propDecidable _)) := by
        apply allF_decode (X.correct h)
        intro b v hv
        exact Bool.eq_iff_iff.mpr (by
          classical
          rw [T.correct (decodePack (C.correct h) hv), decide_eq_true_eq])
      rw [he]
      simp only [List.all_eq_true, decide_eq_true_eq]⟩

private def EncodedMap.any {c : α → β} {xs : α → List γ} {P : β × γ → Prop}
    (C : EncodedMap c) (X : EncodedMap xs) (T : EncodedTest P) :
    EncodedTest (fun a => ∃ x ∈ xs a, P (c a, x)) :=
  ⟨fun s => anyF (fun t u => T.raw (delimit t ++ u)) (C.raw s) (X.raw s),
    polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp T.poly) C.poly X.poly,
    fun {s a} h => by
      have he : anyF (fun t u => T.raw (delimit t ++ u)) (C.raw s) (X.raw s) =
          (xs a).any (fun x => @decide (P (c a, x)) (Classical.propDecidable _)) := by
        apply anyF_decode (X.correct h)
        intro b v hv
        exact Bool.eq_iff_iff.mpr (by
          classical
          rw [T.correct (decodePack (C.correct h) hv), decide_eq_true_eq])
      rw [he]
      simp only [List.any_eq_true, decide_eq_true_eq]⟩

private def EncodedMap.countEq {xs : α → List β} {n : α → ℕ}
    (X : EncodedMap xs) (N : EncodedMap n) : EncodedTest (fun a => (xs a).length = n a) :=
  ⟨fun s => frameCountEq (N.raw s) (X.raw s), polyFrameCountEq N.poly X.poly,
    fun h => by rw [frameCountEq_decode (X.correct h), decodeNat_eq (N.correct h),
      decide_eq_true_eq]⟩

private def sumMap : EncodedMap (List.sum : List ℕ → ℕ) :=
  ⟨fun s => firstFrame (reduceToSubsetSum s), isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
    fun {s as} h => by
      rw [reduceToSubsetSum, h]
      change bitDecode (firstFrame (delimit (bitEncode as.sum) ++ _)) = _
      rw [firstFrame_delimit, bitDecode_bitEncode]⟩

private def EncodedMap.add {f g : α → ℕ} (F : EncodedMap f) (G : EncodedMap g) :
    EncodedMap (fun a => f a + g a) := by
  let items : EncodedMap (fun a => [f a, g a]) :=
    ⟨fun s => delimit (F.raw s) ++ delimit (G.raw s),
      polyPack F.poly (G.poly.comp polyDelimit), fun {s a} h => by
        change (undelimitBlocks (delimit (F.raw s) ++ delimit (G.raw s))).bind
          (List.mapM bitDecode) = _
        have he : delimit (F.raw s) ++ delimit (G.raw s) =
            (([F.raw s, G.raw s].map delimit).flatten) := by simp
        rw [he, undelimitBlocks_flatten_delimit]
        simp [F.correct h, G.correct h]⟩
  simpa using items.thenMap sumMap

-- A certificate lists the positions and chosen rotamers, then the two natural-number
-- tables of energy components and their row sums.
private abbrev Certificate :=
  List ℕ × List ℕ × List (List ℕ) × List (List ℕ) × List ℕ × List ℕ

private abbrev Input := SideChainPositioningInstance × Certificate

private def positions (q : Input) : List ℕ := q.2.1
private def choices (q : Input) : List ℕ := q.2.2.1
private def table (positive : Bool) (q : Input) : List (List ℕ) :=
  if positive then q.2.2.2.1 else q.2.2.2.2.1
private def totals (positive : Bool) (q : Input) : List ℕ :=
  if positive then q.2.2.2.2.2.1 else q.2.2.2.2.2.2

private def component (positive : Bool) (z : ℕ × ℕ) : ℕ :=
  if positive then z.1 else z.2

private def componentMap (positive : Bool) : EncodedMap (component positive) := by
  cases positive
  · exact sndMap
  · exact fstMap

private def tableMap (positive : Bool) : EncodedMap (table positive) := by
  cases positive
  · exact sndMap.snd.snd.snd.fst
  · exact sndMap.snd.snd.fst

private def totalsMap (positive : Bool) : EncodedMap (totals positive) := by
  cases positive
  · exact sndMap.snd.snd.snd.snd.snd
  · exact sndMap.snd.snd.snd.snd.fst

private theorem decodeListParts {s : Bits} {as : List α} (h : bitDecode s = some as) :
    ∃ bs, undelimitBlocks s = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private def lengthMap : EncodedMap (List.length : List α → ℕ) :=
  ⟨fun s => sumMap.raw (marks (delimit (bitEncode (1 : ℕ))) s),
    (polyBlocks _ _ _).comp sumMap.poly, fun {s as} h => by
      obtain ⟨bs, hb, he⟩ := decodeListParts h
      have hm (k : ℕ) : (List.replicate k (delimit (bitEncode (1 : ℕ)))).flatten =
          bitEncode (List.replicate k (1 : ℕ)) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ]; rfl
      rw [blocks_decode_sound hb, marks_frames, hm]
      simpa [he.length_eq] using sumMap.correct (bitDecode_bitEncode (List.replicate bs.length 1))⟩

private def nMap : EncodedMap (fun q : Input => q.1.1) := fstMap.fst
private def posMap : EncodedMap (fun q : Input => q.1.2.1) := fstMap.snd.fst
private def jsMap : EncodedMap positions := sndMap.fst
private def csMap : EncodedMap choices := sndMap.snd.fst
private def selfMap : EncodedMap (fun q : Input => q.1.2.2.1) := fstMap.snd.snd.fst
private def matrixMap : EncodedMap (fun q : Input => q.1.2.2.2.1) := fstMap.snd.snd.snd.fst
private def boundMap : EncodedMap (fun q : Input => q.1.2.2.2.2) := fstMap.snd.snd.snd.snd

-- The certificate supplies a list containing every position. Closure under successor
-- and the check at zero establish coverage without iterating up to a binary input value.
private def rangeTest : EncodedTest (fun q : Input =>
    (q.1.1 = 0 ∨ 0 ∈ positions q) ∧ (∀ j ∈ positions q, j < q.1.1) ∧
    ∀ j ∈ positions q, j + 1 = q.1.1 ∨ j + 1 ∈ positions q) := by
  let up := (sndMap : EncodedMap (Prod.snd : Input × ℕ → ℕ)).add (constMap 1)
  let n := (fstMap : EncodedMap (Prod.fst : Input × ℕ → Input)).thenMap nMap
  let js := (fstMap : EncodedMap (Prod.fst : Input × ℕ → Input)).thenMap jsMap
  let eq : EncodedTest (fun p : ℕ × ℕ => p.2 = p.1) := (sndMap (α := ℕ) (β := ℕ)).eq fstMap
  have hzero : EncodedTest (fun q : Input => q.1.1 = 0 ∨ 0 ∈ positions q) := by
    simpa [eq_comm] using
      (nMap.eq (constMap 0)).or ((constMap (0 : ℕ)).any jsMap eq)
  have hstep : EncodedTest (fun r : Input × ℕ =>
      r.2 + 1 = r.1.1.1 ∨ r.2 + 1 ∈ positions r.1) := by
    simpa [eq_comm] using (up.eq n).or (up.any js eq)
  exact hzero.and ((nMap.all jsMap (sndMap.lt fstMap)).and (idMap.all jsMap hstep))

private def shapeTest : EncodedTest (fun q : Input =>
    (∀ j ∈ q.1.2.1, j < q.1.1) ∧
    q.1.2.2.1.length = q.1.2.1.length ∧ q.1.2.2.2.1.length = q.1.2.1.length ∧
    ∀ row ∈ q.1.2.2.2.1, row.length = q.1.2.1.length) :=
  let r := posMap.thenMap lengthMap
  (nMap.all posMap (sndMap.lt fstMap)).and
    ((selfMap.countEq r).and ((matrixMap.countEq r).and
      (r.all matrixMap (sndMap.countEq fstMap))))

private def choiceTest : EncodedTest (fun q : Input =>
    (choices q).length = q.1.1 ∧ ∀ j ∈ positions q,
      (choices q).getD j 0 < q.1.2.1.length ∧
      q.1.2.1.getD ((choices q).getD j 0) 0 = j) :=
  let pos := (fstMap : EncodedMap (Prod.fst : Input × ℕ → Input)).thenMap posMap
  let cs := (fstMap : EncodedMap (Prod.fst : Input × ℕ → Input)).thenMap csMap
  let r := sndMap.atD cs 0
  (csMap.countEq nMap).and
    (idMap.all jsMap ((r.lt (pos.thenMap lengthMap)).and ((r.atD pos 0).eq sndMap)))

private def term (i : SideChainPositioningInstance) (c : ℕ → ℕ)
    (j k : ℕ) : ℕ × ℕ :=
  if k < j then (i.2.2.2.1.getD (c j) []).getD (c k) (0, 0)
  else if k = j then i.2.2.1.getD (c j) (0, 0) else (0, 0)

private def termMap : EncodedMap (fun r : (Input × ℕ) × ℕ =>
    term r.1.1.1 (fun j => (choices r.1.1).getD j 0) r.1.2 r.2) :=
  let q : EncodedMap (fun r : (Input × ℕ) × ℕ => r.1.1) := fstMap.fst
  let j : EncodedMap (fun r : (Input × ℕ) × ℕ => r.1.2) := fstMap.snd
  let k : EncodedMap (fun r : (Input × ℕ) × ℕ => r.2) := sndMap
  let c := q.thenMap csMap
  let a := j.atD c 0
  let b := k.atD c 0
  EncodedMap.choose (k.lt j) (b.atD (a.atD (q.thenMap matrixMap) []) (0, 0))
    (EncodedMap.choose (k.eq j) (a.atD (q.thenMap selfMap) (0, 0)) (constMap (0, 0)))

private def energyRowsTest (positive : Bool) : EncodedTest (fun q : Input =>
    (table positive q).length = q.1.1 ∧ (totals positive q).length = q.1.1 ∧
    ∀ j ∈ positions q,
      ((table positive q).getD j []).length = q.1.1 ∧
      ((table positive q).getD j []).sum = (totals positive q).getD j 0 ∧
      ∀ k ∈ positions q, ((table positive q).getD j []).getD k 0 =
        component positive (term q.1 (fun a => (choices q).getD a 0) j k)) :=
  let tbl := tableMap positive
  let ts := totalsMap positive
  let q : EncodedMap (Prod.fst : Input × ℕ → Input) := fstMap
  let row := sndMap.atD (q.thenMap tbl) []
  let js := q.thenMap jsMap
  let rowCell := sndMap.atD (fstMap.thenMap row) 0
  (tbl.countEq nMap).and ((ts.countEq nMap).and
    (idMap.all jsMap ((row.countEq (q.thenMap nMap)).and
      (((row.thenMap sumMap).eq (sndMap.atD (q.thenMap ts) 0)).and
        (idMap.all js (rowCell.eq (termMap.thenMap (componentMap positive))))))))

private def limitTest : EncodedTest (fun q : Input =>
    (totals true q).sum + q.1.2.2.2.2.2 ≤ (totals false q).sum + q.1.2.2.2.2.1) := by
  let pos := ((totalsMap true).thenMap sumMap).add boundMap.snd
  let neg := ((totalsMap false).thenMap sumMap).add boundMap.fst
  simpa only [not_lt] using (neg.lt pos).not

private def verifierTest :=
  rangeTest.and (shapeTest.and (choiceTest.and
    ((energyRowsTest true).and ((energyRowsTest false).and limitTest))))

private def verifier (xw : Bits × Bits) : Bool :=
  let raw := delimit xw.1 ++ xw.2
  (bitDecode (α := Input) raw).isSome && verifierTest.raw raw

private theorem polyVerifier : IsPolyTime verifier := by
  have hNat := polyDecodable_nat
  have hPair := polyDecodable_prod hNat hNat
  have hInst : PolyDecodable SideChainPositioningInstance :=
    polyDecodable_prod hNat (polyDecodable_prod (polyDecodable_list hNat)
      (polyDecodable_prod (polyDecodable_list hPair)
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list hPair)) hPair)))
  have hl := polyDecodable_list hNat
  have hll := polyDecodable_list hl
  have hCert : PolyDecodable Certificate :=
    polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hll
      (polyDecodable_prod hll (polyDecodable_prod hl hl))))
  have hc : IsPolyTime (fun q : Bits × Bits => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field true true (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    rw [field_delimit]
    change bitEncode x ++ bitEncode y =
      ((((x ++ y).map bitEncode).map delimit).flatten)
    simp [show bitEncode x = ((x.map bitEncode).map delimit).flatten from rfl,
      show bitEncode y = ((y.map bitEncode).map delimit).flatten from rfl]
  have hRaw : IsPolyTime (fun q : Bits × Bits => delimit q.1 ++ q.2) :=
    polyDelimit.map_fst.comp hc
  have hCheck := (polyDecodable_prod hInst hCert) _ (idMap (α := Bits)).poly
  exact hRaw.comp (combine Bool.and hCheck verifierTest.poly)

private theorem position_mem {q : Input}
    (hz : q.1.1 = 0 ∨ 0 ∈ positions q)
    (hs : ∀ j ∈ positions q, j + 1 = q.1.1 ∨ j + 1 ∈ positions q) :
    ∀ j < q.1.1, j ∈ positions q := by
  intro j
  induction j with
  | zero => exact fun h => hz.resolve_left (by omega)
  | succ j ih =>
    intro hj
    exact (hs j (ih (by omega))).resolve_left (by omega)

private theorem list_eq_ofFn {δ : Type*} {xs : List δ} {n : ℕ}
    (hlen : xs.length = n) (d : δ) (f : Fin n → δ)
    (h : ∀ j : Fin n, xs.getD j d = f j) : xs = List.ofFn f := by
  apply List.ext_getElem
  · simpa using hlen
  · intro j hj _
    rw [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ _ hj).symm.trans (h ⟨j, hlen ▸ hj⟩)

private def energyPart (positive : Bool) (i : SideChainPositioningInstance) (c : ℕ → ℕ) : ℕ :=
  ∑ j : Fin i.1, ∑ k : Fin i.1, component positive (term i c j k)

private theorem totalEnergy_eq_parts (i : SideChainPositioningInstance) (c : ℕ → ℕ) :
    totalEnergy i (fun j => c j) =
      (energyPart true i c : ℤ) - (energyPart false i c : ℤ) := by
  have splitRow (j : Fin i.1) :
      ∑ k : Fin i.1, intOf (term i c j k) =
        selfEnergy i (c j) + ∑ k ∈ Finset.Iio j, pairEnergy i (c j) (c k) := by
    have ht (k : Fin i.1) : intOf (term i c j k) =
        (if k = j then selfEnergy i (c j) else 0) +
          (if k < j then pairEnergy i (c j) (c k) else 0) := by
      by_cases hk : k < j
      · have hne : k ≠ j := ne_of_lt hk
        simp [term, hk, hne, pairEnergy]
      · by_cases he : k = j
        · subst k
          simp [term, selfEnergy]
        · have hv : k.val ≠ j.val := fun h => he (Fin.ext h)
          simp [term, hk, he, hv, intOf]
    simp_rw [ht]
    have hdiag : (∑ k : Fin i.1, if k = j then selfEnergy i (c j) else 0) =
        selfEnergy i (c j) := by simp
    rw [Finset.sum_add_distrib, hdiag, ← Finset.sum_filter]
    have hf : Finset.univ.filter (· < j) = Finset.Iio j := by ext k; simp
    rw [hf]
  rw [totalEnergy, ← Finset.sum_add_distrib]
  simp_rw [energyPart, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← splitRow]
  rfl

private theorem rows_sum {q : Input} (positive : Bool)
    (hmem : ∀ j < q.1.1, j ∈ positions q)
    (hlen : (totals positive q).length = q.1.1)
    (hrows : ∀ j ∈ positions q,
      ((table positive q).getD j []).length = q.1.1 ∧
      ((table positive q).getD j []).sum = (totals positive q).getD j 0 ∧
      ∀ k ∈ positions q, ((table positive q).getD j []).getD k 0 =
        component positive (term q.1 (fun a => (choices q).getD a 0) j k)) :
    (totals positive q).sum = energyPart positive q.1 (fun j => (choices q).getD j 0) := by
  have ht : totals positive q =
      List.ofFn (fun j : Fin q.1.1 =>
        ∑ k : Fin q.1.1, component positive (term q.1 (fun a => (choices q).getD a 0) j k)) := by
    apply list_eq_ofFn hlen 0
    intro j
    obtain ⟨hl, hs, he⟩ := hrows j (hmem j j.isLt)
    rw [← hs, list_eq_ofFn hl 0 _ (fun k => he k (hmem k k.isLt)), List.sum_ofFn]
  rw [ht, List.sum_ofFn, energyPart]

private theorem verifier_sound {x w : Bits} (h : verifier (x, w) = true) :
    sideChainPositioningDec x = true := by
  simp only [verifier, Bool.and_eq_true] at h
  obtain ⟨⟨i, cert⟩, hi⟩ := Option.isSome_iff_exists.mp h.1
  have hx : bitDecode x = some i := by
    simpa using (decode_pair_fields hi).1
  have ht := (verifierTest.correct hi).mp h.2
  obtain ⟨⟨hz, _, hs⟩, ⟨hpos, hshape⟩, ⟨_, hc⟩, ⟨_, hp, hpr⟩, ⟨_, hn, hnr⟩, hlim⟩ := ht
  have hm := position_mem hz hs
  classical
  rw [sideChainPositioningDec, hx, decide_eq_true_eq]
  refine ⟨⟨hpos, ?_, hshape⟩, fun j => (choices (i, cert)).getD j 0, ?_, ?_⟩
  · intro j hj
    obtain ⟨hr, he⟩ := hc j (hm j hj)
    rw [List.getD_eq_getElem _ _ hr] at he
    rw [← he]
    exact List.getElem_mem hr
  · exact fun j => hc j (hm j j.isLt)
  · rw [totalEnergy_eq_parts i (fun j => (choices (i, cert)).getD j 0)]
    rw [← rows_sum true hm hp hpr, ← rows_sum false hm hn hnr]
    change (totals true (i, cert)).sum + i.2.2.2.2.2 ≤
      (totals false (i, cert)).sum + i.2.2.2.2.1 at hlim
    unfold intOf
    omega

private def makeRows (positive : Bool) (i : SideChainPositioningInstance) (c : ℕ → ℕ) :
    List (List ℕ) :=
  List.ofFn fun j : Fin i.1 => List.ofFn fun k : Fin i.1 => component positive (term i c j k)

private def makeCert (i : SideChainPositioningInstance) (c : Fin i.1 → ℕ) : Certificate :=
  let cs := List.ofFn c
  let plus := makeRows true i (cs.getD · 0)
  let minus := makeRows false i (cs.getD · 0)
  (List.range i.1, cs, plus, minus, plus.map List.sum, minus.map List.sum)

private theorem choices_makeCert (i : SideChainPositioningInstance) (c : Fin i.1 → ℕ)
    (j : Fin i.1) : (choices (i, makeCert i c)).getD j 0 = c j := by
  change (List.ofFn c).getD j 0 = _
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem table_makeCert (positive : Bool) (i : SideChainPositioningInstance)
    (c : Fin i.1 → ℕ) :
    table positive (i, makeCert i c) =
      makeRows positive i (fun j => (List.ofFn c).getD j 0) := by
  cases positive <;> rfl

private theorem totals_makeCert (positive : Bool) (i : SideChainPositioningInstance)
    (c : Fin i.1 → ℕ) :
    totals positive (i, makeCert i c) = (table positive (i, makeCert i c)).map List.sum := by
  cases positive <;> rfl

private theorem rows_makeCert (positive : Bool) (i : SideChainPositioningInstance)
    (c : Fin i.1 → ℕ) (j : Fin i.1) :
    (table positive (i, makeCert i c)).getD j [] =
      List.ofFn fun k : Fin i.1 =>
        component positive (term i (fun a => (choices (i, makeCert i c)).getD a 0) j k) := by
  rw [table_makeCert]
  unfold makeRows
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

private theorem verify_makeCert {x : Bits} {i : SideChainPositioningInstance}
    (hx : bitDecode x = some i) (hf : WellFormed i) {c : Fin i.1 → ℕ}
    (hc : ∀ j, c j < i.2.1.length ∧ i.2.1.getD (c j) 0 = j)
    (he : totalEnergy i c ≤ intOf i.2.2.2.2) :
    verifier (x, bitEncode (makeCert i c)) = true := by
  let q : Input := (i, makeCert i c)
  have hd : bitDecode (delimit x ++ bitEncode (makeCert i c)) = some q :=
    decodePack hx (bitDecode_bitEncode _)
  have hm : ∀ j < i.1, j ∈ positions q := fun j hj => List.mem_range.mpr hj
  have htab (positive : Bool) : (table positive q).length = i.1 := by
    rw [table_makeCert, makeRows, List.length_ofFn]
  have htot (positive : Bool) : (totals positive q).length = i.1 := by
    rw [totals_makeCert, List.length_map, htab]
  have hrow (positive : Bool) (j : ℕ) (hj : j ∈ positions q) :
      ((table positive q).getD j []).length = i.1 ∧
      ((table positive q).getD j []).sum = (totals positive q).getD j 0 ∧
      ∀ k ∈ positions q, ((table positive q).getD j []).getD k 0 =
        component positive (term i (fun a => (choices q).getD a 0) j k) := by
    have hj' : j < i.1 := List.mem_range.mp hj
    have hr := rows_makeCert positive i c ⟨j, hj'⟩
    refine ⟨by rw [hr, List.length_ofFn], ?_, ?_⟩
    · have hjTable : j < (table positive q).length := (htab positive).symm ▸ hj'
      have hjTotals : j < ((table positive q).map List.sum).length := by
        simpa only [List.length_map] using hjTable
      rw [totals_makeCert, List.getD_eq_getElem _ [] hjTable,
        List.getD_eq_getElem _ 0 hjTotals, List.getElem_map]
    · intro k hk
      have hk' : k < i.1 := List.mem_range.mp hk
      rw [hr, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_ofFn]
  have hle :
      (totals true q).sum + i.2.2.2.2.2 ≤ (totals false q).sum + i.2.2.2.2.1 := by
    rw [rows_sum true hm (htot true) (hrow true), rows_sum false hm (htot false) (hrow false)]
    have hfun : (fun j : Fin i.1 => (choices q).getD j 0) = c :=
      funext (choices_makeCert i c)
    rw [← hfun, totalEnergy_eq_parts i (fun j => (choices q).getD j 0)] at he
    change energyPart true i (fun j => (choices q).getD j 0) + i.2.2.2.2.2 ≤
      energyPart false i (fun j => (choices q).getD j 0) + i.2.2.2.2.1
    unfold intOf at he
    omega
  have hgood : verifierTest.raw (delimit x ++ bitEncode (makeCert i c)) = true := by
    apply (verifierTest.correct hd).mpr
    refine ⟨⟨?_, fun j hj => List.mem_range.mp hj, ?_⟩, ⟨hf.1, hf.2.2⟩, ⟨?_, ?_⟩,
      ⟨htab true, htot true, hrow true⟩, ⟨htab false, htot false, hrow false⟩, hle⟩
    · by_cases h : i.1 = 0
      · exact Or.inl h
      · exact Or.inr (hm 0 (Nat.pos_of_ne_zero h))
    · intro j hj
      have hj' : j < i.1 := List.mem_range.mp hj
      by_cases h : j + 1 = i.1
      · exact Or.inl h
      · exact Or.inr (hm _ (by omega))
    · exact List.length_ofFn
    · intro j hj
      have hj' : j < i.1 := List.mem_range.mp hj
      rw [choices_makeCert i c ⟨j, hj'⟩]
      exact hc ⟨j, hj'⟩
  simp [verifier, hd, hgood]

private theorem decodes_member {s : Bits} {as : List α} (h : bitDecode s = some as)
    {a : α} (ha : a ∈ as) : ∃ b, bitDecode b = some a ∧ b.length ≤ s.length := by
  obtain ⟨bs, hb, hs⟩ := decodeListParts h
  rw [blocks_decode_sound hb]
  clear h hb s
  induction hs with
  | nil => simp at ha
  | @cons b a' bs as hba _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, hba, by simp only [List.map_cons, List.flatten_cons, List.length_append,
        length_delimit]; omega⟩
    · obtain ⟨t, ht, hl⟩ := ih ha
      exact ⟨t, ht, by simp only [List.map_cons, List.flatten_cons, List.length_append]; omega⟩

private theorem pair_component_size {s : Bits} {z : ℕ × ℕ}
    (h : bitDecode s = some z) (positive : Bool) :
    (component positive z).size ≤ s.length + 1 := by
  obtain ⟨a, b⟩ := z
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  have bound {t : Bits} {n : ℕ} (ht : bitDecode t = some n) : n.size ≤ t.length + 1 := by
    have hl := Cslib.Complexity.FramedCNF.length_normalizeNat_le t
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, decodeNat_eq ht] at hl
    exact hl
  have hp' := bound hp
  have hr' := bound hr
  cases positive <;> simp only [component, Bool.false_eq_true, ite_false, ite_true,
    List.length_append, length_delimit] <;> omega

private theorem getD_size {δ : Type*} {xs : List δ} (d : δ) (j : ℕ) (f : δ → ℕ) (n : ℕ)
    (hd : f d ≤ n) (h : ∀ a ∈ xs, f a ≤ n) : f (xs.getD j d) ≤ n := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hd

private theorem term_size {x : Bits} {i : SideChainPositioningInstance}
    (hx : bitDecode x = some i) (c : ℕ → ℕ) (positive : Bool) (j k : ℕ) :
    (component positive (term i c j k)).size ≤ x.length + 1 := by
  rcases i with ⟨p, ps, es, mat, bound⟩
  obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts hx
  obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts h
  obtain ⟨e, _, rfl, he, h⟩ := decoded_pair_parts h
  obtain ⟨m, _, rfl, hm, _⟩ := decoded_pair_parts h
  have h0 : (component positive (0, 0)).size ≤ 0 := by cases positive <;> decide
  have habs {s : Bits} {xs : List (ℕ × ℕ)} (hxs : bitDecode s = some xs) (a : ℕ) :
      (component positive (xs.getD a (0, 0))).size ≤ s.length + 1 := by
    apply getD_size (0, 0) a (fun z => (component positive z).size) (s.length + 1)
      (h0.trans (Nat.zero_le _))
    intro z hz
    obtain ⟨b, hb, hl⟩ := decodes_member hxs hz
    exact (pair_component_size hb positive).trans (by omega)
  unfold term
  split
  · change (component positive ((mat.getD (c j) []).getD (c k) (0, 0))).size ≤ _
    have hrow : (component positive ((mat.getD (c j) []).getD (c k) (0, 0))).size ≤
        m.length + 1 := by
      apply getD_size [] (c j) (fun xs => (component positive (xs.getD (c k) (0, 0))).size)
      · exact h0.trans (Nat.zero_le _)
      · intro row hr
        obtain ⟨b, hb, hl⟩ := decodes_member hm hr
        exact (habs hb (c k)).trans (by omega)
    simp only [List.length_append, length_delimit]
    omega
  · split
    · have hself := habs he (c j)
      simp only [List.length_append, length_delimit]
      exact hself.trans (by omega)
    · exact h0.trans (Nat.zero_le _)

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h₁ : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem sum_size_bound : ∀ as : List ℕ, as.sum.size ≤ (bitEncode as).length
  | [] => by simp
  | a :: as => by
    have h := size_add_le a as.sum
    have ht := sum_size_bound as
    change (a + as.sum).size ≤ (delimit (bitEncode a) ++ bitEncode as).length
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega

private theorem list_encode_bound {δ : Type} [BitstringEncoding δ] (as : List δ) (m : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ m) :
    (bitEncode as).length ≤ as.length * (2 * m + 1) := by
  induction as with
  | nil =>
    change 0 ≤ 0 * (2 * m + 1)
    exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem pair_encode_length (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp

private noncomputable def witnessPoly : Polynomial ℕ :=
  let n := Polynomial.X + 1
  let l := n * (2 * n + 1)
  let t := n * (2 * l + 1)
  11 * t + 5

private theorem certificate_bound {x : Bits} {i : SideChainPositioningInstance}
    (hx : bitDecode x = some i) (hf : WellFormed i) {c : Fin i.1 → ℕ}
    (hc : ∀ j, c j < i.2.1.length ∧ i.2.1.getD (c j) 0 = j) :
    (bitEncode (makeCert i c)).length ≤ witnessPoly.eval x.length := by
  let n := x.length + 1
  let l := n * (2 * n + 1)
  let t := n * (2 * l + 1)
  have hR : i.2.1.length ≤ x.length := by
    simpa using decoded_middle_list_length_le hx
  have hp : i.1 ≤ x.length := by
    have hcard : (Finset.range i.1).card ≤ i.2.1.toFinset.card :=
      Finset.card_le_card (by
        intro j hj
        exact List.mem_toFinset.mpr (hf.2.1 j (Finset.mem_range.mp hj)))
    have := List.toFinset_card_le i.2.1
    simp only [Finset.card_range] at hcard
    omega
  have hn (a : ℕ) (ha : a < n) : a.size ≤ n := by
    have hpow (m : ℕ) : m < 2 ^ m := by
      induction m with
      | zero => decide
      | succ m ih => rw [pow_succ]; omega
    exact Nat.size_le.mpr (ha.trans (hpow n))
  have hJ : (bitEncode (List.range i.1)).length ≤ l := by
    refine (list_nat_encode_length_le _ n (fun j hj => hn j ?_)).trans ?_
    · have := List.mem_range.mp hj
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
  have hC : (bitEncode (List.ofFn c)).length ≤ l := by
    refine (list_nat_encode_length_le _ n (fun a ha => ?_)).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hn _ ((hc j).1.trans_le (by omega))
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ (by omega)
  have hrow (positive : Bool) (r : List ℕ)
      (hr : r ∈ makeRows positive i (fun a => (List.ofFn c).getD a 0)) :
      (bitEncode r).length ≤ l := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine (list_nat_encode_length_le _ n (fun a ha => ?_)).trans ?_
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      exact term_size hx _ _ _ _
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ (by omega)
  have hT (positive : Bool) :
      (bitEncode (makeRows positive i (fun a => (List.ofFn c).getD a 0))).length ≤ t := by
    refine (list_encode_bound _ l (hrow positive)).trans ?_
    rw [makeRows, List.length_ofFn]
    exact Nat.mul_le_mul_right _ (by omega)
  have hS (positive : Bool) :
      (bitEncode ((makeRows positive i (fun a => (List.ofFn c).getD a 0)).map List.sum)).length ≤
        t := by
    refine (list_nat_encode_length_le _ l (fun z hz => ?_)).trans ?_
    · obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hz
      exact (sum_size_bound row).trans (hrow positive row hr)
    · rw [List.length_map, makeRows, List.length_ofFn]
      exact Nat.mul_le_mul_right _ (by omega)
  have hlt : l ≤ t := by
    have hl : n ≤ l := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  change (bitEncode (List.range i.1, List.ofFn c,
    makeRows true i (fun a => (List.ofFn c).getD a 0),
    makeRows false i (fun a => (List.ofFn c).getD a 0),
    (makeRows true i (fun a => (List.ofFn c).getD a 0)).map List.sum,
    (makeRows false i (fun a => (List.ofFn c).getD a 0)).map List.sum)).length ≤ _
  have hEval : witnessPoly.eval x.length = 11 * t + 5 := by
    simp [witnessPoly, t, l, n]
  simp only [pair_encode_length, hEval]
  have hT₁ := hT true
  have hT₂ := hT false
  have hS₁ := hS true
  have hS₂ := hS false
  omega

private theorem verifier_complete {x : Bits} (h : sideChainPositioningDec x = true) :
    ∃ w : Bits, w.length ≤ witnessPoly.eval x.length ∧ verifier (x, w) = true := by
  classical
  cases hx : bitDecode (α := SideChainPositioningInstance) x with
  | none => simp [sideChainPositioningDec, hx] at h
  | some i =>
    rw [sideChainPositioningDec, hx, decide_eq_true_eq] at h
    obtain ⟨hf, c, hc, he⟩ := h
    exact ⟨bitEncode (makeCert i c), certificate_bound hx hf hc, verify_makeCert hx hf hc he⟩

end Helpers

/-- **SIDE-CHAIN POSITIONING (PROTEIN DESIGN) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem sideChainPositioning_mem_NP :
    sideChainPositioningDec ∈ Cslib.Complexity.NP := by
  exact ⟨witnessPoly, verifier, polyVerifier, fun _ =>
    ⟨verifier_complete, fun ⟨_, _, hw⟩ => verifier_sound hw⟩⟩

end MetaMathlibExt.Complexity.NPComplete.SideChainPositioning
