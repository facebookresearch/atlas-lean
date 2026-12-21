/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletionDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Unit-time serial batching with chain precedence belongs to NP

The certificate gives each job a batch number, a mask of the jobs completed by the end of
that batch, and its weighted cost. A separate list supplies the costs for binary summation.
The verifier checks the input order and the certificate using bounded scans of framed lists.
Ranking the occupied batches yields a certificate of quadratic encoded length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ChainsSerialBatchingCompletionTime (Job Prec ImmediatePredecessor processingTime
  completionTime)

private abbrev Bits := List Bool
private abbrev Inst := ChainsUnitSerialBatchingWeightedCompletionInstance
private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × List ℕ × ℕ
private abbrev Certificate := List Row × List ℕ

/-! ### Polynomial checks on encoded fields -/

private theorem decodePack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) =>
      match bitDecode (α := α) u, bitDecode (α := β) v with
      | some c, some d => some (c, d)
      | _, _ => none) = _
  simp [hx, hy]

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private structure Read {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  decode : ∀ {s a}, bitDecode s = some a → bitDecode (run s) = some (f a)

private structure Check {α : Type} [BitstringEncoding α] (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  correct : ∀ {s a}, bitDecode s = some a → (run s = true ↔ P a)

section
variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Read.fst : Read (Prod.fst : α × β → α) :=
  ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def Read.snd : Read (Prod.snd : α × β → β) :=
  ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def Read.thenRead {f : α → β} {g : β → γ} (a : Read f) (b : Read g) :
    Read (fun x => g (f x)) :=
  ⟨fun s => b.run (a.run s), a.poly.comp b.poly, fun h => b.decode (a.decode h)⟩

private def Read.const (b : β) : Read (fun _ : α => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def Read.add {f g : α → ℕ} (a : Read f) (b : Read g) :
    Read (fun x => f x + g x) where
  run s := encodeNat (decodeNat (a.run s) + decodeNat (b.run s))
  poly := polyEncodeAdd a.poly b.poly
  decode h := by
    rw [Option.some.inj (a.decode h), Option.some.inj (b.decode h)]
    exact bitDecode_bitEncode _

private def Read.mul {f g : α → ℕ} (a : Read f) (b : Read g) :
    Read (fun x => f x * g x) where
  run s := encodeNat (decodeNat (a.run s) * decodeNat (b.run s))
  poly := polyEncodeMul a.poly b.poly
  decode h := by
    rw [Option.some.inj (a.decode h), Option.some.inj (b.decode h)]
    exact bitDecode_bitEncode _

private def Read.sum {f : α → List ℕ} (a : Read f) : Read (fun x => (f x).sum) where
  run s := firstFrame (Partition.reduceToSubsetSum (a.run s))
  poly := (a.poly.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  decode h := by
    change some (decodeNat _) = _
    simp [Partition.reduceToSubsetSum, a.decode h, Cslib.Complexity.Karp.encodeSS,
      decode_encodeNat]

private def Read.getD {f : α → List β} {g : α → ℕ}
    (a : Read f) (j : Read g) (d : β) : Read (fun x => (f x).getD (g x) d) where
  run s := if frameLt (j.run s) (a.run s) then frameAt (j.run s) (a.run s) else bitEncode d
  poly := polyIte (polyFrameLt j.poly a.poly) (polyFrameAt j.poly a.poly) (polyConst _)
  decode {s x} h := by
    have hj : decodeNat (j.run s) = g x := Option.some.inj (j.decode h)
    rw [frameLt_decode (a.decode h), hj]
    by_cases hi : g x < (f x).length
    · have hlt : decodeNat (j.run s) < (f x).length := hj ▸ hi
      have hd := frameAt_decode (a.decode h) hlt
      simpa [hi, hj, List.getD_eq_getElem _ _ hi] using hd
    · simp [hi, List.getD_eq_getElem?_getD]

private def Check.eq {f g : α → ℕ} (a : Read f) (b : Read g) :
    Check (fun x => f x = g x) where
  run s := decide (decodeNat (a.run s) = decodeNat (b.run s))
  poly := polyNatEq a.poly b.poly
  correct h := by simp [Option.some.inj (a.decode h), Option.some.inj (b.decode h)]

private def Check.lt {f g : α → ℕ} (a : Read f) (b : Read g) :
    Check (fun x => f x < g x) where
  run s := decide (decodeNat (a.run s) < decodeNat (b.run s))
  poly := polyNatLt a.poly b.poly
  correct h := by simp [Option.some.inj (a.decode h), Option.some.inj (b.decode h)]

private def Check.index {f : α → List β} {g : α → ℕ} (a : Read f) (j : Read g) :
    Check (fun x => g x < (f x).length) where
  run s := frameLt (j.run s) (a.run s)
  poly := polyFrameLt j.poly a.poly
  correct h := by simp [frameLt_decode (a.decode h), Option.some.inj (j.decode h)]

private def Check.and {P Q : α → Prop} (a : Check P) (b : Check Q) :
    Check (fun x => P x ∧ Q x) :=
  ⟨fun s => a.run s && b.run s, combine Bool.and a.poly b.poly,
    fun h => by simp [a.correct h, b.correct h]⟩

private def Check.not {P : α → Prop} (a : Check P) : Check (fun x => ¬ P x) :=
  ⟨fun s => !a.run s, polyNotB a.poly, fun h => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, a.correct h]⟩

private def Check.imp {P Q : α → Prop} (a : Check P) (b : Check Q) :
    Check (fun x => P x → Q x) where
  run s := !a.run s || b.run s
  poly := combine Bool.or (polyNotB a.poly) b.poly
  correct h := by
    classical
    simp [Bool.or_eq_true, ← Bool.not_eq_true, a.correct h, b.correct h, imp_iff_not_or]

private def Check.le {f g : α → ℕ} (a : Read f) (b : Read g) :
    Check (fun x => f x ≤ g x) :=
  ⟨fun s => !(Check.lt b a).run s, polyNotB (Check.lt b a).poly, fun h => by
    simpa only [Check.not, not_lt] using (Check.lt b a).not.correct h⟩

private def Check.on {f : α → β} {P : β → Prop} (a : Check P) (b : Read f) :
    Check (fun x => P (f x)) :=
  ⟨fun s => a.run (b.run s), b.poly.comp a.poly, fun h => a.correct (b.decode h)⟩

private noncomputable def Check.all {f : α → List β} {P : α × β → Prop}
    (l : Read f) (a : Check P) : Check (fun x => ∀ b ∈ f x, P (x, b)) where
  run s := allF (fun t b => a.run (delimit t ++ b)) s (l.run s)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp a.poly)
    polyIdentity l.poly
  correct {s x} h := by
    classical
    rw [allF_decode (Q := fun b => decide (P (x, b))) (l.decode h) (fun b y hy => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, a.correct (decodePack h hy)])]
    simp

private noncomputable def Check.any {f : α → List β} {P : α × β → Prop}
    (l : Read f) (a : Check P) : Check (fun x => ∃ b ∈ f x, P (x, b)) where
  run s := anyF (fun t b => a.run (delimit t ++ b)) s (l.run s)
  poly := polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp a.poly)
    polyIdentity l.poly
  correct {s x} h := by
    classical
    rw [anyF_decode (Q := fun b => decide (P (x, b))) (l.decode h) (fun b y hy => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, a.correct (decodePack h hy)])]
    simp

private noncomputable def Check.all₂ {f : α → List β} {g : α → List γ} {P : α × β × γ → Prop}
    (l : Read f) (r : Read g) (a : Check P) :
    Check (fun x => List.Forall₂ (fun b c => P (x, b, c)) (f x) (g x)) where
  run s := all2 (fun t b c => a.run (delimit t ++ (delimit b ++ c))) s (l.run s) (r.run s)
  poly := polyAll2 ((polyPack polyFirstFrame (polyPack
    (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))).comp a.poly)
    polyIdentity l.poly r.poly
  correct {s x} h := by
    classical
    rw [all2_decode (Q := fun b c => decide (P (x, b, c))) (l.decode h) (r.decode h)
      (fun _ _ _ _ hb hc => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, a.correct (decodePack h (decodePack hb hc))])]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
      List.forall₂_iff_zip]

end

/-! ### Checking the precedence relation -/

private def pathOfLengthTwo (es : List Edge) (u v : ℕ) : Prop :=
  ∃ e ∈ es, e.1 = u ∧ (e.2, v) ∈ es

private noncomputable def containsEdge {α : Type} [BitstringEncoding α]
    {f : α → List Edge} {u v : α → ℕ} (es : Read f) (a : Read u) (b : Read v) :
    Check (fun x => (u x, v x) ∈ f x) := by
  have h : (fun x => ∃ e ∈ f x, e.1 = u x ∧ e.2 = v x) =
      (fun x => (u x, v x) ∈ f x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨i, j⟩, he, hi, hj⟩
      exact hi ▸ hj ▸ he
    · intro he
      exact ⟨(u x, v x), he, rfl, rfl⟩
  rw [← h]
  exact Check.any es
    ((Check.eq (Read.snd.thenRead Read.fst) (Read.fst.thenRead a)).and
      (Check.eq (Read.snd.thenRead Read.snd) (Read.fst.thenRead b)))

private noncomputable def twoEdges {α : Type} [BitstringEncoding α]
    {f : α → List Edge} {u v : α → ℕ} (es : Read f) (a : Read u) (b : Read v) :
    Check (fun x => pathOfLengthTwo (f x) (u x) (v x)) :=
  Check.any es ((Check.eq (Read.snd.thenRead Read.fst) (Read.fst.thenRead a)).and
    (containsEdge (Read.fst.thenRead es) (Read.snd.thenRead Read.snd) (Read.fst.thenRead b)))

private def edges : Read (fun i : Inst => i.1.2.1) :=
  Read.fst.thenRead (Read.snd.thenRead Read.fst)

private def durations : Read (fun i : Inst => i.1.1) := Read.fst.thenRead Read.fst

private def EdgePairValid (es : List Edge) (e f : Edge) : Prop :=
  (e.2 = f.1 → (e.1, f.2) ∈ es) ∧
  (¬ pathOfLengthTwo es e.1 e.2 ∧ ¬ pathOfLengthTwo es f.1 f.2 →
    (e.2 = f.2 → e.1 = f.1) ∧ (e.1 = f.1 → e.2 = f.2))

private noncomputable def edgePairCheck :
    Check (fun p : (Inst × Edge) × Edge => EdgePairValid p.1.1.1.2.1 p.1.2 p.2) :=
  let es := Read.fst.thenRead (Read.fst.thenRead edges)
  let a := Read.fst.thenRead (Read.snd.thenRead Read.fst)
  let b := Read.fst.thenRead (Read.snd.thenRead Read.snd)
  let c := Read.snd.thenRead Read.fst
  let d := Read.snd.thenRead Read.snd
  ((Check.eq b c).imp (containsEdge es a d)).and
    (((twoEdges es a b).not.and (twoEdges es c d).not).imp
      (((Check.eq b d).imp (Check.eq a c)).and ((Check.eq a c).imp (Check.eq b d))))

private def EdgesValid (i : Inst) : Prop :=
  ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length ∧ e.1 ≠ e.2 ∧
    ∀ f ∈ i.1.2.1, EdgePairValid i.1.2.1 e f

private noncomputable def edgesCheck : Check EdgesValid :=
  let ps := Read.fst.thenRead durations
  let a := Read.snd.thenRead Read.fst
  let b := Read.snd.thenRead Read.snd
  Check.all edges ((Check.index ps a).and ((Check.index ps b).and
    ((Check.eq a b).not.and (Check.all (Read.fst.thenRead edges) edgePairCheck))))

private theorem pathOfLengthTwo_iff {i : Inst}
    (h : ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length) (a b : Job i.1) :
    pathOfLengthTwo i.1.2.1 a.val b.val ↔ ∃ j, Prec i.1 a j ∧ Prec i.1 j b := by
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl, hvb⟩
    exact ⟨⟨v, (h _ huv).2⟩, huv, hvb⟩
  · rintro ⟨j, haj, hjb⟩
    exact ⟨(a.val, j.val), haj, rfl, hjb⟩

private theorem edgesValid_iff (i : Inst) :
    EdgesValid i ↔ ChainsSerialBatchingCompletionTime.WellFormed i.1 := by
  constructor
  · intro h
    have hb (e) (he : e ∈ i.1.2.1) : e.1 < i.1.1.length ∧ e.2 < i.1.1.length :=
      ⟨(h e he).1, (h e he).2.1⟩
    have noPath {a b : Job i.1} (he : ImmediatePredecessor i.1 a b) :
        ¬ pathOfLengthTwo i.1.2.1 a.val b.val := by
      rw [pathOfLengthTwo_iff hb]
      exact fun ⟨j, hj⟩ => he.2 j hj
    refine ⟨hb, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩
    · intro a ha
      exact (h (a.val, a.val) ha).2.2.1 rfl
    · intro a b c hab hbc
      exact ((h (a.val, b.val) hab).2.2.2 (b.val, c.val) hbc).1 rfl
    · intro j a b ha hb'
      apply Fin.ext
      exact (((h (a.val, j.val) ha.1).2.2.2 (b.val, j.val) hb'.1).2
        ⟨noPath ha, noPath hb'⟩).1 rfl
    · intro j a b ha hb'
      apply Fin.ext
      exact (((h (j.val, a.val) ha.1).2.2.2 (j.val, b.val) hb'.1).2
        ⟨noPath ha, noPath hb'⟩).2 rfl
  · rintro ⟨hb, ho, hpred, hsucc⟩ ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := hb (u, v) huv
    let a : Job i.1 := ⟨u, hu⟩
    let b : Job i.1 := ⟨v, hv⟩
    have immediate {x y : Job i.1} (hxy : Prec i.1 x y)
        (hn : ¬ pathOfLengthTwo i.1.2.1 x.val y.val) : ImmediatePredecessor i.1 x y :=
      ⟨hxy, fun j hj => hn ((pathOfLengthTwo_iff hb x y).mpr ⟨j, hj⟩)⟩
    refine ⟨hu, hv, ?_, ?_⟩
    · intro he
      have hab : a = b := Fin.ext he
      have hedge : Prec i.1 a b := huv
      rw [← hab] at hedge
      exact ho.irrefl a hedge
    · rintro ⟨w, z⟩ hwz
      obtain ⟨hw, hz⟩ := hb (w, z) hwz
      let c : Job i.1 := ⟨w, hw⟩
      let d : Job i.1 := ⟨z, hz⟩
      have hab : Prec i.1 a b := huv
      have hcd : Prec i.1 c d := hwz
      refine ⟨?_, ?_⟩
      · intro he
        have hbc : b = c := Fin.ext he
        exact ho.trans a b d hab (hbc.symm ▸ hcd)
      · rintro ⟨hn₁, hn₂⟩
        have h₁ := immediate hab hn₁
        have h₂ := immediate hcd hn₂
        refine ⟨fun he => ?_, fun he => ?_⟩
        · have hbd : b = d := Fin.ext he
          exact congrArg Fin.val (hpred b a c h₁ (hbd.symm ▸ h₂))
        · have hac : a = c := Fin.ext he
          exact congrArg Fin.val (hsucc a b d h₁ (hac.symm ▸ h₂))

/-! ### Checking a batching certificate -/

private def jobMask (b c : ℕ) : ℕ := if c ≤ b then 1 else 0

private def batchAt (rs : List Row) (j : ℕ) : ℕ := (rs.getD j (0, [], 0)).1

private def RowValid (setup : ℕ) (rs : List Row) (w : ℕ) (r : Row) : Prop :=
  List.Forall₂ (fun q m => m = jobMask r.1 q.1) rs r.2.1 ∧
    r.2.2 = w * (setup * (r.1 + 1) + r.2.1.sum)

private def CertificateValid (i : Inst) (v : Certificate) : Prop :=
  EdgesValid i ∧ List.Forall₂ (fun p (_ : ℕ) => p = 1) i.1.1 i.2 ∧
  (∀ e ∈ i.1.2.1, batchAt v.1 e.1 ≤ batchAt v.1 e.2) ∧
  List.Forall₂ (RowValid i.1.2.2.1 v.1) i.2 v.1 ∧
  List.Forall₂ (fun r t => r.2.2 = t) v.1 v.2 ∧ v.2.sum ≤ i.1.2.2.2

private abbrev Input := Inst × Certificate

private def rows : Read (fun x : Input => x.2.1) := Read.snd.thenRead Read.fst

private def costs : Read (fun x : Input => x.2.2) := Read.snd.thenRead Read.snd

private def maskCheck {α : Type} [BitstringEncoding α] {b c m : α → ℕ}
    (a : Read b) (d : Read c) (e : Read m) : Check (fun x => m x = jobMask (b x) (c x)) where
  run s := if (Check.le d a).run s then (Check.eq e (Read.const 1)).run s
    else (Check.eq e (Read.const 0)).run s
  poly := polyIteB (Check.le d a).poly (Check.eq e (Read.const 1)).poly
    (Check.eq e (Read.const 0)).poly
  correct {s x} h := by
    by_cases hl : c x ≤ b x
    · simp [jobMask, hl, ((Check.le d a).correct h).mpr hl,
        (Check.eq e (Read.const 1)).correct h]
    · have hf : (Check.le d a).run s = false := by
        exact Bool.eq_false_iff.mpr fun htrue => hl (((Check.le d a).correct h).mp htrue)
      simp [jobMask, hl, hf, (Check.eq e (Read.const 0)).correct h]

private noncomputable def rowCheck :
    Check (fun p : Input × ℕ × Row => RowValid p.1.1.1.2.2.1 p.1.2.1 p.2.1 p.2.2) :=
  let setup := Read.fst.thenRead (Read.fst.thenRead
    (Read.fst.thenRead (Read.snd.thenRead (Read.snd.thenRead Read.fst))))
  let r := Read.snd.thenRead Read.snd
  let batch := r.thenRead Read.fst
  let mask := r.thenRead (Read.snd.thenRead Read.fst)
  let cost := r.thenRead (Read.snd.thenRead Read.snd)
  let time := (setup.mul (batch.add (Read.const 1))).add mask.sum
  (Check.all₂ (Read.fst.thenRead rows) mask
    (maskCheck (Read.fst.thenRead batch) (Read.snd.thenRead (Read.fst.thenRead Read.fst))
      (Read.snd.thenRead Read.snd))).and
    (Check.eq cost ((Read.snd.thenRead Read.fst).mul time))

private def batchAtRead {α : Type} [BitstringEncoding α] {r : α → List Row} {j : α → ℕ}
    (rs : Read r) (idx : Read j) : Read (fun x => batchAt (r x) (j x)) :=
  (rs.getD idx (0, [], 0)).thenRead Read.fst

private noncomputable def certificateCheck : Check (fun p : Input => CertificateValid p.1 p.2) :=
  let weights := Read.fst.thenRead Read.snd
  (edgesCheck.on Read.fst).and
    ((Check.all₂ (Read.fst.thenRead durations) weights
      (Check.eq (Read.snd.thenRead Read.fst) (Read.const 1))).and
    ((Check.all (Read.fst.thenRead edges)
      (Check.le (batchAtRead (Read.fst.thenRead rows) (Read.snd.thenRead Read.fst))
        (batchAtRead (Read.fst.thenRead rows) (Read.snd.thenRead Read.snd)))).and
    ((Check.all₂ weights rows rowCheck).and
    ((Check.all₂ rows costs (Check.eq
      (Read.snd.thenRead (Read.fst.thenRead (Read.snd.thenRead Read.snd)))
      (Read.snd.thenRead Read.snd))).and
    (Check.le costs.sum (Read.fst.thenRead (Read.fst.thenRead
      (Read.snd.thenRead (Read.snd.thenRead Read.snd)))))))))

/-! ### Soundness and completeness -/

private theorem processingCount {i : Inst} (hu : ∀ p ∈ i.1.1, p = 1)
    (b : Job i.1 → ℕ) (j : Job i.1) :
    (List.ofFn fun k => jobMask (b j) (b k)).sum =
      ∑ k ∈ Finset.univ.filter (fun k => b k ≤ b j), processingTime i.1 k := by
  rw [List.sum_ofFn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  have h : processingTime i.1 k = 1 := hu _ (List.get_mem _ k)
  simp [jobMask, h]

private theorem sound {i : Inst} {v : Certificate} (h : CertificateValid i v) :
    WellFormed i ∧ ChainsUnitSerialBatchingWeightedCompletionFeasible i := by
  obtain ⟨rs, ts⟩ := v
  obtain ⟨he, hu, hp, hr, ht, hK⟩ := h
  have hlen : rs.length = i.1.1.length := (hu.length_eq.trans hr.length_eq).symm
  let r (j : Job i.1) := rs.get (Fin.cast hlen.symm j)
  have hrs : rs = List.ofFn r := by
    apply List.ext_getElem (by simpa using hlen)
    intro j hj hj'
    rw [List.getElem_ofFn]
    rfl
  have unitTimes (p) (hp : p ∈ i.1.1) : p = 1 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact hu.get j.isLt (j.cast hu.length_eq).isLt
  let b (j : Job i.1) := (r j).1
  have hbatch (j : Job i.1) : batchAt rs j.val = b j := by
    have hj : j.val < rs.length := (j.cast hlen.symm).isLt
    exact congrArg Prod.fst (List.getD_eq_getElem rs (0, [], 0) hj)
  refine ⟨⟨(edgesValid_iff i).mp he, unitTimes, hu.length_eq.symm⟩, b, ?_, ?_⟩
  · intro j k hjk
    simpa only [hbatch] using hp (j.val, k.val) hjk
  have ht' : rs.map (fun r => r.2.2) = ts := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact ht
  have rowValid (j : Job i.1) : RowValid i.1.2.2.1 rs (weight i j) (r j) := by
    have hw : j.val < i.2.length := hu.length_eq ▸ j.isLt
    rw [weight, List.getD_eq_getElem _ _ hw]
    exact hr.get hw (j.cast hlen.symm).isLt
  have costBound (j : Job i.1) : weight i j * completionTime i.1 b j ≤ (r j).2.2 := by
    obtain ⟨hm, hc⟩ := rowValid j
    have hmask : rs.map (fun q => jobMask (b j) q.1) = (r j).2.1 := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
      exact hm.imp fun _ _ h => h.symm
    rw [hrs, List.map_ofFn] at hmask
    change (List.ofFn fun k => jobMask (b j) (b k)) = (r j).2.1 at hmask
    rw [hc, ← hmask, processingCount (i := i) unitTimes b j, completionTime]
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (Finset.range (b j + 1)).card :=
        Finset.card_le_card fun k hk => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      _ = b j + 1 := Finset.card_range _
  refine (Finset.sum_le_sum fun j _ => costBound j).trans ?_
  change ts.sum ≤ _ at hK
  rw [← ht', hrs, List.map_ofFn, List.sum_ofFn] at hK
  exact hK

private theorem rankBatches {i : Inst} (b : Job i.1 → ℕ) :
    ∃ r : Job i.1 → ℕ, (∀ j k, r j ≤ r k ↔ b j ≤ b k) ∧
      ∀ j, r j < i.1.1.length ∧
        r j + 1 = ((Finset.univ.image b).filter fun t => t ≤ b j).card := by
  let bs := Finset.univ.image b
  let through (t : ℕ) := bs.filter (· ≤ t)
  let r (j : Job i.1) := (through (b j)).card - 1
  have memBatch (j) : b j ∈ bs := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have next (j) : r j + 1 = (through (b j)).card := by
    have hp : 0 < (through (b j)).card :=
      Finset.card_pos.mpr ⟨b j, Finset.mem_filter.mpr ⟨memBatch j, le_rfl⟩⟩
    dsimp only [r]
    omega
  have mono {a c : ℕ} (h : a ≤ c) : through a ⊆ through c :=
    fun _ ht => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans h⟩
  refine ⟨r, fun j k => ?_, fun j => ⟨?_, next j⟩⟩
  · have hj := next j
    have hk := next k
    constructor
    · intro h
      by_contra! hkj
      have hs : through (b k) ⊂ through (b j) := by
        refine ⟨mono hkj.le, fun hs => ?_⟩
        exact hkj.not_ge (Finset.mem_filter.mp
          (hs (Finset.mem_filter.mpr ⟨memBatch j, le_rfl⟩))).2
      have hlt := Finset.card_lt_card hs
      omega
    · intro h
      have hle := Finset.card_le_card (mono h)
      omega
  · have hc : bs.card ≤ i.1.1.length := by
      simpa [bs] using (Finset.card_image_le (s := Finset.univ) (f := b))
    have hp := Finset.card_le_card (Finset.filter_subset (fun t => t ≤ b j) bs)
    have hj := next j
    change (through (b j)).card ≤ bs.card at hp
    omega

private def makeRow (i : Inst) (r b : Job i.1 → ℕ) (j : Job i.1) : Row :=
  (r j, List.ofFn fun k => jobMask (r j) (r k), weight i j * completionTime i.1 b j)

private def makeCertificate (i : Inst) (r b : Job i.1 → ℕ) : Certificate :=
  (List.ofFn (makeRow i r b), List.ofFn fun j => (makeRow i r b j).2.2)

private theorem complete {i : Inst} {r b : Job i.1 → ℕ}
    (hw : WellFormed i) (hp : ∀ j k, Prec i.1 j k → b j ≤ b k)
    (hK : ∑ j, weight i j * completionTime i.1 b j ≤ i.1.2.2.2)
    (hr : ∀ j k, r j ≤ r k ↔ b j ≤ b k)
    (hc : ∀ j, r j + 1 = ((Finset.univ.image b).filter fun t => t ≤ b j).card) :
    CertificateValid i (makeCertificate i r b) := by
  refine ⟨(edgesValid_iff i).mpr hw.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.forall₂_of_length_eq_of_get hw.2.2.symm
      (fun _ _ _ => hw.2.1 _ (List.get_mem ..))
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := hw.1.1 (u, v) he
    have huv := (hr ⟨u, hu⟩ ⟨v, hv⟩).mpr (hp ⟨u, hu⟩ ⟨v, hv⟩ he)
    change u < i.1.1.length at hu
    change v < i.1.1.length at hv
    simpa [makeCertificate, batchAt, makeRow, List.getD_eq_getElem?_getD, hu, hv] using huv
  · apply List.forall₂_of_length_eq_of_get (by simpa [makeCertificate] using hw.2.2)
    intro j hj hj'
    let k : Job i.1 := ⟨j, by simpa [makeCertificate] using hj'⟩
    have hweight : i.2.get ⟨j, hj⟩ = weight i k := by
      simp only [weight, k, List.getD_eq_getElem _ _ hj, List.get_eq_getElem]
    rw [hweight]
    simp only [makeCertificate, List.get_eq_getElem, List.getElem_ofFn]
    change RowValid i.1.2.2.1 (List.ofFn (makeRow i r b)) (weight i k) (makeRow i r b k)
    constructor
    · apply List.forall₂_of_length_eq_of_get (by simp [makeRow])
      intro l hl hm
      simp [makeRow, List.get_eq_getElem]
    · change weight i k * completionTime i.1 b k =
        weight i k * (i.1.2.2.1 * (r k + 1) + (List.ofFn fun l => jobMask (r k) (r l)).sum)
      have hmask : (List.ofFn fun l => jobMask (r k) (r l)) =
          List.ofFn fun l => jobMask (b k) (b l) := by
        congr 1
        funext l
        simp [jobMask, hr l k]
      rw [hmask, processingCount (i := i) hw.2.1 b k, hc, completionTime]
  · apply List.forall₂_of_length_eq_of_get (by simp [makeCertificate])
    intro j hj hj'
    simp [makeCertificate, List.get_eq_getElem]
  · simpa [makeCertificate, makeRow, List.sum_ofFn] using hK

/-! ### Encoded length and the NP verifier -/

private theorem framedRowsLength {α : Type} [BitstringEncoding α] (as : List α) (m : ℕ)
    (hm : ∀ a ∈ as, (bitEncode a).length ≤ m) :
    (bitEncode as).length ≤ as.length * (2 * m + 1) := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ha := hm a (List.mem_cons_self ..)
    have hs := ih (fun b hb => hm b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ (a :: as).length * _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem shortCertificate {x : Bits} {i : Inst} {r b : Job i.1 → ℕ}
    (hx : bitDecode x = some i) (hr : ∀ j, r j < i.1.1.length)
    (hK : ∑ j, weight i j * completionTime i.1 b j ≤ i.1.2.2.2) :
    (bitEncode (makeCertificate i r b)).length ≤ 60 * (x.length + 1) ^ 2 := by
  let m := x.length + 1
  have hi := (decode_pair_fields hx).1
  have hk := (decode_pair_fields (decode_pair_fields (decode_pair_fields hi).2).2).2
  have hframes₁ := length_frames x
  have hframes₂ := length_frames (firstFrame x)
  have hframes₃ := length_frames (afterFrame (firstFrame x))
  have hframes₄ := length_frames (afterFrame (afterFrame (firstFrame x)))
  have hkSize : i.1.2.2.2.size ≤ m := by
    have hd := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame (firstFrame x))))
    have hdK : decodeNat (afterFrame (afterFrame (afterFrame (firstFrame x)))) = i.1.2.2.2 :=
      Option.some.inj hk
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, hdK] at hd
    omega
  have hn : i.1.1.length ≤ m := by
    exact (decoded_fst_list_length_le hi).trans (by dsimp [m]; omega)
  have hc (j : Job i.1) : ((makeRow i r b j).2.2).size ≤ m := by
    apply (Nat.size_le_size ?_).trans hkSize
    exact (Finset.single_le_sum (f := fun k => weight i k * completionTime i.1 b k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have hm : 1 ≤ m := Nat.succ_pos _
  have rowSize (j : Job i.1) : (bitEncode (makeRow i r b j)).length ≤ 12 * m := by
    have hb : (r j).size ≤ m :=
      (Nat.size_le.mpr (Nat.lt_two_pow_self (n := r j))).trans ((hr j).le.trans hn)
    have hmask :
        (bitEncode (List.ofFn fun k : Job i.1 => jobMask (r j) (r k))).length ≤ 3 * m := by
      refine (list_nat_encode_length_le _ 1 ?_).trans ?_
      · simp only [List.mem_ofFn]
        rintro _ ⟨k, rfl⟩
        unfold jobMask
        split <;> decide
      · simp only [List.length_ofFn]
        omega
    change (delimit (bitEncode (r j)) ++
      (delimit (bitEncode (List.ofFn fun k : Job i.1 => jobMask (r j) (r k))) ++
        bitEncode (makeRow i r b j).2.2)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hc j
    omega
  have hrows := framedRowsLength (List.ofFn (makeRow i r b)) (12 * m) (by
    rintro _ ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact rowSize j)
  have hcosts := list_nat_encode_length_le (List.ofFn fun j => (makeRow i r b j).2.2) m (by
    rintro _ ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hc j)
  simp only [List.length_ofFn] at hrows hcosts
  change (delimit (bitEncode (List.ofFn (makeRow i r b))) ++
    bitEncode (List.ofFn fun j => (makeRow i r b j).2.2)).length ≤ _
  rw [List.length_append, length_delimit]
  have h₁ := hrows.trans (Nat.mul_le_mul_right (2 * (12 * m) + 1) hn)
  have h₂ := hcosts.trans (Nat.mul_le_mul_right (2 * m + 1) hn)
  change _ ≤ 60 * m ^ 2
  nlinarith [Nat.mul_le_mul_left m hm]

private noncomputable def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Certificate) p.2).isSome &&
    certificateCheck.run (delimit p.1 ++ p.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_prod hl (polyDecodable_prod he (polyDecodable_prod hn hn))) hl
  have hv : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hl hn))) hl
  apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hv _ hw))
    ((polyPack hx hw).comp certificateCheck.poly))
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp [verify, unframeBits_encode, h]

/-- **SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL WEIGHTED COMPLETION
TIME belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem chainsUnitSerialBatchingWeightedCompletion_mem_NP :
    chainsUnitSerialBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [chainsUnitSerialBatchingWeightedCompletionDec, hx, verify]
  | some i =>
    simp only [chainsUnitSerialBatchingWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, b, hp, hK⟩
      obtain ⟨r, horder, hr⟩ := rankBatches (i := i) b
      let v := makeCertificate i r b
      refine ⟨bitEncode v, ?_, ?_⟩
      · simpa [v] using shortCertificate hx (fun j => (hr j).1) hK
      · have hd := bitDecode_bitEncode v
        have hc := (certificateCheck.correct (decodePack hx hd)).mpr
          (complete hw hp hK horder fun j => (hr j).2)
        simp [verify, hx, hd, hc]
    · rintro ⟨w, -, hv⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, hd] at hv
      | some v =>
        apply sound (v := v)
        apply (certificateCheck.correct (decodePack hx hd)).mp
        simpa [verify, hx, hd] using hv

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitSerialBatchingWeightedCompletion
