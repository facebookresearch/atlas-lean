/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-machine multipurpose open-shop schedules belong to NP

`mpmOpenShopTwoMachinesUnitChainsWeightedCompletion_mem_NP` uses a schedule with compressed
start times and binary arithmetic traces for the weighted completion budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.FramedCNF.NormalizeMachine (isPolyTime_normalizeNat)
open Cslib.Complexity (isPolyTime_id)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime Prec)
open MultipurposeOpenShopPrecedenceMakespan
  (IsMPMOpenShopSchedule IsMPMOpenShopPrecedenceSchedule)
open F3UnitChainsLateJobs (ChainsWellFormed)

private abbrev Bits := List Bool

/-- A field of a decoded value, with a polynomial-time reader on its raw encoding. -/
private structure Reader (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  read : Bits → Bits
  poly : IsPolyTime read
  get : α → β
  decode {x a} : bitDecode x = some a → bitDecode (read x) = some (get a)

/-- A polynomial-time test with its specification on decoded inputs. -/
private structure Check (α : Type) [BitstringEncoding α] where
  run : Bits → Bool
  poly : IsPolyTime run
  holds : α → Prop
  correct {x a} : bitDecode x = some a → (run x = true ↔ holds a)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def Reader.id : Reader α α :=
  ⟨_root_.id, isPolyTime_id, _root_.id, fun h => h⟩

private def Reader.const (b : β) : Reader α β :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => b, fun _ => bitDecode_bitEncode _⟩

private def Reader.fst (f : Reader α (β × γ)) : Reader α β :=
  ⟨fun x => firstFrame (f.read x), f.poly.comp polyFirstFrame, fun a => (f.get a).1,
    fun h => (decode_pair_fields (f.decode h)).1⟩

private def Reader.snd (f : Reader α (β × γ)) : Reader α γ :=
  ⟨fun x => afterFrame (f.read x), f.poly.comp polyAfterFrame, fun a => (f.get a).2,
    fun h => (decode_pair_fields (f.decode h)).2⟩

private def Reader.fstContext (f : Reader α β) : Reader (α × γ) β :=
  ⟨fun x => f.read (firstFrame x), polyFirstFrame.comp f.poly, fun a => f.get a.1,
    fun h => f.decode (decode_pair_fields h).1⟩

private theorem decodeNat_of_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n :=
  Option.some.inj h

private def Reader.atD [Inhabited β] (l : Reader α (List β)) (i : Reader α ℕ) : Reader α β where
  read x := if frameLt (i.read x) (l.read x) then frameAt (i.read x) (l.read x)
    else bitEncode (default : β)
  poly := polyIte (polyFrameLt i.poly l.poly) (polyFrameAt i.poly l.poly) (polyConst _)
  get a := (l.get a).getD (i.get a) default
  decode {x a} h := by
    have hi := decodeNat_of_decode (i.decode h)
    rw [frameLt_decode (l.decode h), hi]
    by_cases hb : i.get a < (l.get a).length
    · have hr := frameAt_decode (l.decode h) (show decodeNat (i.read x) < _ by simpa [hi])
      simpa [hb, hi, List.getD_eq_getElem] using hr
    · simp [hb, bitDecode_bitEncode]

private def Check.and (p q : Check α) : Check α :=
  ⟨fun x => p.run x && q.run x, combine Bool.and p.poly q.poly,
    fun a => p.holds a ∧ q.holds a,
    fun h => by rw [Bool.and_eq_true, p.correct h, q.correct h]⟩

private def Check.not (p : Check α) : Check α :=
  ⟨fun x => !p.run x, polyNotB p.poly, fun a => ¬p.holds a,
    fun h => by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr (p.correct h)⟩

private def Check.imp (p q : Check α) : Check α where
  run x := !p.run x || q.run x
  poly := combine Bool.or (polyNotB p.poly) q.poly
  holds a := p.holds a → q.holds a
  correct {x a} h := by
    rw [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, q.correct h]
    change ((¬p.run x = true) ∨ q.holds a) ↔ _
    rw [p.correct h]
    classical
    tauto

private theorem decodePacked {x y : Bits} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (α := α × β) (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some a', some b' => some (a', b')
      | _, _ => none) = some (a, b)
  simp only [undelimit_delimit, hx, hy]

private def Check.all (l : Reader α (List β)) (p : Check (α × β)) : Check α where
  run x := allF (fun c b => p.run (delimit c ++ b)) x (l.read x)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp p.poly)
    isPolyTime_id l.poly
  holds a := ∀ b ∈ l.get a, p.holds (a, b)
  correct {x a} h := by
    classical
    rw [allF_decode (Q := fun b => decide (p.holds (a, b))) (l.decode h)]
    · simp
    · intro r b hr
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, p.correct]
      exact decodePacked h hr

private def Check.any (l : Reader α (List β)) (p : Check (α × β)) : Check α where
  run x := anyF (fun c b => p.run (delimit c ++ b)) x (l.read x)
  poly := polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp p.poly)
    isPolyTime_id l.poly
  holds a := ∃ b ∈ l.get a, p.holds (a, b)
  correct {x a} h := by
    classical
    rw [anyF_decode (Q := fun b => decide (p.holds (a, b))) (l.decode h)]
    · simp
    · intro r b hr
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, p.correct]
      exact decodePacked h hr

private def Check.eq (f g : Reader α ℕ) : Check α :=
  ⟨fun x => decide (decodeNat (f.read x) = decodeNat (g.read x)),
    polyNatEq f.poly g.poly, fun a => f.get a = g.get a,
    fun h => by rw [decide_eq_true_eq, decodeNat_of_decode (f.decode h),
      decodeNat_of_decode (g.decode h)]⟩

private def Check.lt (f g : Reader α ℕ) : Check α :=
  ⟨fun x => decide (decodeNat (f.read x) < decodeNat (g.read x)),
    polyNatLt f.poly g.poly, fun a => f.get a < g.get a,
    fun h => by rw [decide_eq_true_eq, decodeNat_of_decode (f.decode h),
      decodeNat_of_decode (g.decode h)]⟩

private def Check.le (f g : Reader α ℕ) : Check α where
  run := (Check.lt g f).not.run
  poly := (Check.lt g f).not.poly
  holds a := f.get a ≤ g.get a
  correct h := ((Check.lt g f).not.correct h).trans Nat.not_lt

private def Check.inBounds (i : Reader α ℕ) (l : Reader α (List β)) : Check α :=
  ⟨fun x => frameLt (i.read x) (l.read x), polyFrameLt i.poly l.poly,
    fun a => i.get a < (l.get a).length,
    fun h => by rw [frameLt_decode (l.decode h), decide_eq_true_eq,
      decodeNat_of_decode (i.decode h)]⟩

private def Check.count (l : Reader α (List β)) (i : Reader α ℕ) : Check α :=
  ⟨fun x => frameCountEq (i.read x) (l.read x), polyFrameCountEq i.poly l.poly,
    fun a => (l.get a).length = i.get a,
    fun h => by rw [frameCountEq_decode (l.decode h), decide_eq_true_eq,
      decodeNat_of_decode (i.decode h)]⟩

private def right : Reader (α × β) β := Reader.id.snd

private def Check.mem (i : Reader α ℕ) (l : Reader α (List ℕ)) : Check α :=
  let p := Check.any l (Check.eq right i.fstContext)
  ⟨p.run, p.poly, fun a => i.get a ∈ l.get a,
    fun h => (p.correct h).trans (by
      change (∃ b ∈ l.get _, b = i.get _) ↔ _
      simp)⟩

private def sumTest (a b c : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b)))
    [true, true]

private theorem sumTest_correct (a b c : Bits) :
    sumTest a b c = true ↔ decodeNat a + decodeNat b = decodeNat c := by
  rw [sumTest]
  simp only [normalizeNat_eq_encode_decode]
  have he : Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) =
      delimit (encodeNat (decodeNat c)) ++
        (delimit (encodeNat (decodeNat a)) ++ delimit (encodeNat (decodeNat b))) := by
    simp [Cslib.Complexity.Karp.encodeSS]
  rw [← he, show [true, true] = List.replicate 2 true from rfl,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]
  simp

private def Check.add (a b c : Reader α ℕ) : Check α where
  run x := sumTest (a.read x) (b.read x) (c.read x)
  poly := by
    have h := isPolyTime_normalizeNat.comp polyDelimit
    have hf := polyAppend (c.poly.comp h) (polyAppend (a.poly.comp h) (b.poly.comp h))
    exact (polyPair hf (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
  holds x := a.get x + b.get x = c.get x
  correct h := by
    rw [sumTest_correct, decodeNat_of_decode (a.decode h), decodeNat_of_decode (b.decode h),
      decodeNat_of_decode (c.decode h)]

private def Check.or (p q : Check α) : Check α where
  run x := p.run x || q.run x
  poly := combine Bool.or p.poly q.poly
  holds a := p.holds a ∨ q.holds a
  correct h := by rw [Bool.or_eq_true, p.correct h, q.correct h]

private def Check.subset (l r : Reader α (List ℕ)) : Check α :=
  Check.all l (Check.mem ((Reader.id : Reader (α × ℕ) (α × ℕ)).snd) r.fstContext)

private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance
-- Each index is paired with its successor for the arithmetic recurrence checks.
private abbrev Index := ℕ × ℕ
-- Job, stage, start time and machine.
private abbrev Operation := ℕ × ℕ × ℕ × ℕ
-- An upper bound on completion and the successive multiples of the job weight.
private abbrev JobTrace := ℕ × List ℕ
private abbrev Certificate := List Index × List Operation × List JobTrace × List ℕ
private abbrev Data := Instance × Certificate

private def stages (d : Reader α Data) : Reader α (List (List ℕ)) := d.fst.fst
private def weights (d : Reader α Data) : Reader α (List ℕ) := d.fst.snd.fst
private def arcs (d : Reader α Data) : Reader α (List (ℕ × ℕ)) := d.fst.snd.snd.fst
private def budget (d : Reader α Data) : Reader α ℕ := d.fst.snd.snd.snd
private def indices (d : Reader α Data) : Reader α (List Index) := d.snd.fst
private def operations (d : Reader α Data) : Reader α (List Operation) := d.snd.snd.fst
private def jobTraces (d : Reader α Data) : Reader α (List JobTrace) := d.snd.snd.snd.fst
private def totals (d : Reader α Data) : Reader α (List ℕ) := d.snd.snd.snd.snd

private def checkDomain : Check Data :=
  let d : Reader (Data × Index) Data := Reader.id.fst
  let k : Reader (Data × Index) Index := right
  Check.all (indices Reader.id) <|
    (Check.add k.fst (Reader.const 1) k.snd).and <|
      (Check.eq k.fst (Reader.const 0)).or <|
        Check.any (indices d) (Check.eq k.fst.fstContext (right : Reader
          ((Data × Index) × Index) Index).snd)

private def checkCoverage (l : Reader Data (List β)) : Check Data :=
  Check.any (indices Reader.id) (Check.count l.fstContext (right : Reader (Data × Index) Index).fst)

private def checkStageSets : Check Data :=
  let m : Reader (Data × List ℕ) (List ℕ) := right
  let k : Reader ((Data × List ℕ) × ℕ) ℕ := right
  let pair : Reader ((Data × Index) × Index) ((Data × Index) × Index) := Reader.id
  let ss := stages pair.fst.fst
  let s := ss.atD pair.fst.snd.fst
  let t := ss.atD pair.snd.fst
  (Check.inBounds (Reader.const 0) (stages Reader.id)).and <|
    (Check.all (stages Reader.id) <|
      (Check.inBounds (Reader.const 0) m).and (Check.all m (Check.lt k (Reader.const 2)))).and <|
    Check.all (indices Reader.id) (Check.all (indices (Reader.id : Reader (Data × Index) _).fst)
      (((Check.inBounds pair.fst.snd.fst ss).and
        ((Check.inBounds pair.snd.fst ss).and (Check.lt pair.fst.snd.fst pair.snd.fst))).imp
        ((Check.subset s t).and (Check.subset t s)).not))

private def checkArcList : Check Data :=
  let ar : Reader (Data × (ℕ × ℕ)) (ℕ × ℕ) := right
  let ws := weights (Reader.id : Reader (Data × (ℕ × ℕ)) _).fst
  let pair : Reader ((Data × Index) × Index) ((Data × Index) × Index) := Reader.id
  let es := arcs pair.fst.fst
  let a := es.atD pair.fst.snd.fst
  let b := es.atD pair.snd.fst
  (Check.all (arcs Reader.id) ((Check.inBounds ar.fst ws).and (Check.inBounds ar.snd ws))).and <|
    Check.all (indices Reader.id) (Check.all (indices (Reader.id : Reader (Data × Index) _).fst)
      (((Check.inBounds pair.fst.snd.fst es).and
        ((Check.inBounds pair.snd.fst es).and (Check.lt pair.fst.snd.fst pair.snd.fst))).imp
        ((Check.eq a.fst b.fst).not.and (Check.eq a.snd b.snd).not)))

private def checkOperations : Check Data :=
  let r : Reader (Data × Operation) (Data × Operation) := Reader.id
  let o := r.snd
  let j := o.fst
  let s := o.snd.fst
  let t := o.snd.snd.fst
  let m := o.snd.snd.snd
  let ms := stages r.fst
  let p : Reader ((Data × Operation) × Operation) _ := Reader.id
  let a := p.fst.snd
  let b := p.snd
  (Check.all (operations Reader.id) <|
    (Check.inBounds j (weights r.fst)).and <|
    (Check.inBounds s ms).and <|
    (Check.lt m (Reader.const 2)).and <|
    (Check.mem m (ms.atD s)).and <|
    Check.lt t ((jobTraces r.fst).atD j).fst).and <|
    Check.all (operations Reader.id) (Check.all (operations r.fst) <|
      ((Check.eq a.snd.snd.fst b.snd.snd.fst).and
        ((Check.eq a.fst b.fst).or (Check.eq a.snd.snd.snd b.snd.snd.snd))).imp
        ((Check.eq a.fst b.fst).and (Check.eq a.snd.fst b.snd.fst)))

private def checkGrid : Check Data :=
  let p : Reader ((Data × Index) × Index) _ := Reader.id
  let j := p.fst.snd.fst
  let s := p.snd.fst
  let o : Reader (((Data × Index) × Index) × Operation) Operation := right
  Check.all (indices Reader.id) (Check.all (indices (Reader.id : Reader (Data × Index) _).fst) <|
    ((Check.inBounds j (weights p.fst.fst)).and (Check.inBounds s (stages p.fst.fst))).imp <|
    Check.any (operations p.fst.fst) <|
      (Check.eq o.fst j.fstContext).and (Check.eq o.snd.fst s.fstContext))

private def checkPrecedence : Check Data :=
  let p : Reader ((Data × (ℕ × ℕ)) × Operation) _ := Reader.id
  let edge := p.fst.snd
  let o := p.snd
  Check.all (arcs Reader.id)
    (Check.all (operations (Reader.id : Reader (Data × (ℕ × ℕ)) _).fst) <|
      (Check.eq o.fst edge.snd).imp <|
        Check.le ((jobTraces p.fst.fst).atD edge.fst).fst o.snd.snd.fst)

private def checkObjective : Check Data :=
  let d : Reader (Data × Index) Data := Reader.id.fst
  let j : Reader (Data × Index) Index := right
  let row := (jobTraces d).atD j.fst
  let w := (weights d).atD j.fst
  let k : Reader ((Data × Index) × Index) Index := right
  let z := Reader.const 0
  (Check.eq ((totals Reader.id).atD z) z).and <|
    (Check.any (indices Reader.id) <|
      (Check.count (weights d) j.fst).and
        (Check.le ((totals d).atD j.fst) (budget d))).and <|
    Check.all (indices Reader.id) <|
      (Check.inBounds j.fst (weights d)).imp <|
      (Check.any (indices d) <| Check.eq row.fst.fstContext k.fst).and <|
      (Check.eq (row.snd.atD (Reader.const 0)) (Reader.const 0)).and <|
      (Check.all (indices d) <| (Check.lt k.fst row.fst.fstContext).imp <|
        Check.add (row.snd.fstContext.atD k.fst) w.fstContext (row.snd.fstContext.atD k.snd)).and <|
      Check.add ((totals d).atD j.fst) (row.snd.atD row.fst) ((totals d).atD j.snd)

private def scheduleCheck : Check Data :=
  checkDomain.and <| (checkCoverage (stages Reader.id)).and <|
    (checkCoverage (arcs Reader.id)).and <| checkStageSets.and <| checkArcList.and <|
    checkOperations.and <| checkGrid.and <| checkPrecedence.and <| checkObjective

private def verify (q : Bits × Bits) : Bool :=
  let z := delimit q.1 ++ q.2
  (bitDecode (α := Data) z).isSome && scheduleCheck.run z

private theorem polyVerify : IsPolyTime verify := by
  have hD : PolyDecodable Data :=
    by
      dsimp [Data, Certificate, Instance, Operation, Index, JobTrace,
        MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance]
      repeat first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hz := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  apply polyFromRaw (combine Bool.and (hD _ hz) (hz.comp scheduleCheck.poly))
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  rw [Finset.disjoint_left]
  constructor
  · intro h e
    subst y
    exact h (a := x) (by simp) (by simp)
  · intro h z hx hy
    simp only [Finset.mem_Ico] at hx hy
    exact h (by omega)

/-- Rank occupied start times in increasing order. This preserves strict comparisons between
occupied slots, eliminates idle slots, and can only lower each completion time. -/
private theorem compress {i : Instance}
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (hs : IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a) :
    ∃ τ : Fin i.2.1.length → Fin i.1.length → ℕ,
      IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 τ a ∧
      (∀ j s, τ j s < i.2.1.length * i.1.length) ∧
      ∀ j, completionTime (fun _ _ => 1) τ j ≤ completionTime (fun _ _ => 1) σ j := by
  let T := Finset.univ.image fun p : Fin i.2.1.length × Fin i.1.length => σ p.1 p.2
  let rank (t : ℕ) := (T.filter (· < t)).card
  have hmem (j) (s) : σ j s ∈ T := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have hstrict {t u : ℕ} (ht : t ∈ T) (h : t < u) : rank t < rank u := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨hzT, hzt⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzT, hzt.trans h⟩
    · intro e
      have ht' : t ∈ T.filter (· < u) := Finset.mem_filter.mpr ⟨ht, h⟩
      rw [← e] at ht'
      exact (Nat.lt_irrefl t) (Finset.mem_filter.mp ht').2
  have hlt (j) (s) : rank (σ j s) < i.2.1.length * i.1.length := by
    have hT : T.card ≤ i.2.1.length * i.1.length :=
      Finset.card_image_le.trans_eq (by simp)
    apply lt_of_lt_of_le (Finset.card_lt_card ?_) hT
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro e
    have hz := hmem j s
    rw [← e] at hz
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hz).2
  have hle (t : ℕ) : rank t ≤ t := by
    calc
      rank t ≤ (Finset.range t).card :=
        Finset.card_le_card fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
      _ = t := Finset.card_range _
  have hne {j k : Fin i.2.1.length} {s u : Fin i.1.length} (h : σ j s ≠ σ k u) :
      rank (σ j s) ≠ rank (σ k u) := by
    rcases lt_or_gt_of_ne h with h' | h'
    · exact (hstrict (hmem j s) h').ne
    · exact (hstrict (hmem k u) h').ne'
  refine ⟨fun j s => rank (σ j s), ⟨⟨hs.1.1, ?_, ?_⟩, ?_⟩, hlt, ?_⟩
  · intro j s u h
    exact (unit_disjoint _ _).mpr (hne ((unit_disjoint _ _).mp (hs.1.2.1 j s u h)))
  · intro j s k u h ha
    exact (unit_disjoint _ _).mpr (hne ((unit_disjoint _ _).mp (hs.1.2.2 j s k u h ha)))
  · intro j k hjk u
    apply Finset.sup_le
    intro s _
    have hσ : σ j s + 1 ≤ σ k u :=
      (Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)).trans (hs.2 j k hjk u)
    exact hstrict (hmem j s) (by omega)
  · intro j
    apply Finset.sup_le
    intro s _
    exact (Nat.add_le_add_right (hle (σ j s)) 1).trans
      (Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s))

private def entry {α : Type} (xs : List α) [Inhabited α] (j : ℕ) : α := xs.getD j default

private theorem entry_get {α : Type} (xs : List α) [Inhabited α] (j : Fin xs.length) :
    entry xs j = xs.get j := by
  rw [entry, List.getD_eq_getElem _ _ j.isLt]
  rfl

private theorem entry_ofFn {α : Type} {n : ℕ} [Inhabited α] (f : Fin n → α) (j : ℕ) (h : j < n) :
    entry (List.ofFn f) j = f ⟨j, h⟩ := by
  simp [entry, h]

private def completeAt (c : Certificate) (j : ℕ) : ℕ := (entry c.2.2.1 j).1

private def productAt (c : Certificate) (j k : ℕ) : ℕ := entry (entry c.2.2.1 j).2 k

private def totalAt (c : Certificate) (j : ℕ) : ℕ := entry c.2.2.2 j

private def domain (is : List Index) : Prop :=
  ∀ k ∈ is, k.1 + 1 = k.2 ∧ (k.1 = 0 ∨ ∃ l ∈ is, k.1 = l.2)

private def covers (is : List Index) (n : ℕ) : Prop := ∃ k ∈ is, n = k.1

private def stageCheck (i : Instance) (is : List Index) : Prop :=
  0 < i.1.length ∧ (∀ m ∈ i.1, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  ∀ s ∈ is, ∀ t ∈ is,
    s.1 < i.1.length ∧ (t.1 < i.1.length ∧ s.1 < t.1) →
    ¬ (entry i.1 s.1 ⊆ entry i.1 t.1 ∧ entry i.1 t.1 ⊆ entry i.1 s.1)

private def arcCheck (i : Instance) (is : List Index) : Prop :=
  (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
  ∀ s ∈ is, ∀ t ∈ is,
    s.1 < i.2.2.1.length ∧ (t.1 < i.2.2.1.length ∧ s.1 < t.1) →
    (entry i.2.2.1 s.1).1 ≠ (entry i.2.2.1 t.1).1 ∧
      (entry i.2.2.1 s.1).2 ≠ (entry i.2.2.1 t.1).2

private def operationCheck (i : Instance) (c : Certificate) : Prop :=
  (∀ o ∈ c.2.1, o.1 < i.2.1.length ∧ o.2.1 < i.1.length ∧ o.2.2.2 < 2 ∧
    o.2.2.2 ∈ entry i.1 o.2.1 ∧ o.2.2.1 < completeAt c o.1) ∧
  ∀ a ∈ c.2.1, ∀ b ∈ c.2.1,
    a.2.2.1 = b.2.2.1 ∧ (a.1 = b.1 ∨ a.2.2.2 = b.2.2.2) →
    a.1 = b.1 ∧ a.2.1 = b.2.1

private def gridCheck (i : Instance) (c : Certificate) : Prop :=
  ∀ j ∈ c.1, ∀ s ∈ c.1, j.1 < i.2.1.length ∧ s.1 < i.1.length →
    ∃ o ∈ c.2.1, o.1 = j.1 ∧ o.2.1 = s.1

private def precedenceCheck (i : Instance) (c : Certificate) : Prop :=
  ∀ a ∈ i.2.2.1, ∀ o ∈ c.2.1, o.1 = a.2 → completeAt c a.1 ≤ o.2.2.1

private def objectiveCheck (i : Instance) (c : Certificate) : Prop :=
  totalAt c 0 = 0 ∧
  (∃ j ∈ c.1, i.2.1.length = j.1 ∧ totalAt c j.1 ≤ i.2.2.2) ∧
  ∀ j ∈ c.1, j.1 < i.2.1.length →
    covers c.1 (completeAt c j.1) ∧ productAt c j.1 0 = 0 ∧
    (∀ k ∈ c.1, k.1 < completeAt c j.1 →
      productAt c j.1 k.1 + entry i.2.1 j.1 = productAt c j.1 k.2) ∧
    totalAt c j.1 + productAt c j.1 (completeAt c j.1) = totalAt c j.2

private def valid (i : Instance) (c : Certificate) : Prop :=
  domain c.1 ∧ covers c.1 i.1.length ∧ covers c.1 i.2.2.1.length ∧ stageCheck i c.1 ∧
    arcCheck i c.1 ∧ operationCheck i c ∧ gridCheck i c ∧ precedenceCheck i c ∧ objectiveCheck i c

private theorem verify_iff {x w : Bits} :
    verify (x, w) = true ↔ ∃ i : Instance, ∃ c : Certificate,
      bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  constructor
  · intro h
    simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨i, c⟩, hd⟩, hr⟩ := h
    obtain ⟨hx, hw⟩ := decode_pair_fields hd
    rw [firstFrame_delimit] at hx
    rw [afterFrame_delimit] at hw
    exact ⟨i, c, hx, hw, (scheduleCheck.correct hd).mp hr⟩
  · rintro ⟨i, c, hx, hw, hc⟩
    have hd := decodePacked hx hw
    simp only [verify, Bool.and_eq_true, hd, Option.isSome_some, true_and]
    exact (scheduleCheck.correct hd).mpr hc

-- The local predecessor check makes every smaller index available to the verifier.
private theorem covers_down {is : List Index} (hd : domain is) {n k : ℕ}
    (hn : covers is n) (hk : k ≤ n) : covers is k := by
  induction n with
  | zero => simpa [show k = 0 by omega] using hn
  | succ n ih =>
    by_cases h : k = n + 1
    · simpa [h] using hn
    · obtain ⟨a, ha, he⟩ := hn
      have hpos : a.1 ≠ 0 := by omega
      obtain ⟨b, hb, hb'⟩ := (hd a ha).2.resolve_left hpos
      exact ih ⟨b, hb, by have := (hd b hb).1; omega⟩ (by omega)

private theorem index_mem {is : List Index} (hd : domain is) {n k : ℕ}
    (hn : covers is n) (hk : k ≤ n) : (k, k + 1) ∈ is := by
  obtain ⟨⟨a, b⟩, hm, he⟩ := covers_down hd hn hk
  have hs := (hd (a, b) hm).1
  change a + 1 = b at hs
  change k = a at he
  subst a
  subst b
  exact hm

private theorem trace_value {i : Instance} {c : Certificate}
    (hd : domain c.1) (ho : objectiveCheck i c) {j : ℕ}
    (hj : j < i.2.1.length) (hjmem : (j, j + 1) ∈ c.1) :
    productAt c j (completeAt c j) = entry i.2.1 j * completeAt c j := by
  obtain ⟨hc, hz, hs, _⟩ := ho.2.2 (j, j + 1) hjmem hj
  change covers c.1 (completeAt c j) at hc
  change (∀ k ∈ c.1, k.1 < completeAt c j →
    productAt c j k.1 + entry i.2.1 j = productAt c j k.2) at hs
  suffices ∀ k ≤ completeAt c j, productAt c j k = entry i.2.1 j * k from this _ le_rfl
  intro k hk
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have ht := hs (k, k + 1) (index_mem hd hc (by omega)) (by omega)
    change productAt c j k + entry i.2.1 j = productAt c j (k + 1) at ht
    rw [← ht, ih (by omega), Nat.mul_succ]

private def weightedPrefix (i : Instance) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, entry i.2.1 k * f k

private theorem weightedPrefix_succ (i : Instance) (f : ℕ → ℕ) (j : ℕ) :
    weightedPrefix i f (j + 1) = weightedPrefix i f j + entry i.2.1 j * f j :=
  Finset.sum_range_succ _ _

private theorem total_value {i : Instance} {c : Certificate} (hd : domain c.1)
    (ho : objectiveCheck i c) {n : ℕ} (hn : covers c.1 n) (hn' : n ≤ i.2.1.length) :
    totalAt c n = weightedPrefix i (completeAt c) n := by
  induction n with
  | zero => simpa [weightedPrefix] using ho.1
  | succ n ih =>
    have hm := index_mem hd hn (show n ≤ n + 1 by omega)
    have hlt : n < i.2.1.length := by omega
    have hstep := (ho.2.2 (n, n + 1) hm hlt).2.2.2
    change totalAt c n + productAt c n (completeAt c n) = totalAt c (n + 1) at hstep
    rw [← hstep, trace_value hd ho hlt hm, weightedPrefix_succ,
      ih (covers_down hd hn (by omega)) (by omega)]

private theorem indexed_pairwise {α : Type} {l : List α} [Inhabited α] {is : List Index}
    (hd : domain is) (hc : covers is l.length) (R : α → α → Prop) :
    (∀ s ∈ is, ∀ t ∈ is, s.1 < l.length ∧ (t.1 < l.length ∧ s.1 < t.1) →
      R (entry l s.1) (entry l t.1)) ↔ l.Pairwise R := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h s t hs ht hst
    have hr := h (s, s + 1) (index_mem hd hc hs.le) (t, t + 1) (index_mem hd hc ht.le)
      ⟨hs, ht, hst⟩
    simpa only [entry, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] using hr
  · intro h s _ t _ ⟨hs, ht, hst⟩
    simpa only [entry, List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ ht] using
      h s.1 t.1 hs ht hst

private theorem stages_iff {i : Instance} {is : List Index} (hd : domain is)
    (hc : covers is i.1.length) :
    stageCheck i is ↔ StagesWellFormed 2 i.1 ∧ ∀ m ∈ i.1, m ≠ [] := by
  have hpair := indexed_pairwise hd hc
    (fun s t : List ℕ => ¬ (s ⊆ t ∧ t ⊆ s))
  have hsets (s t : List ℕ) : (s.toFinset ≠ t.toFinset) ↔ ¬ (s ⊆ t ∧ t ⊆ s) := by
    simp only [ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset]
    rfl
  have hnd : (i.1.map List.toFinset).Nodup ↔ i.1.Pairwise (fun s t => ¬ (s ⊆ t ∧ t ⊆ s)) := by
    change List.Pairwise (· ≠ ·) _ ↔ _
    rw [List.pairwise_map]
    simp only [hsets]
  constructor
  · rintro ⟨hn, hm, hp⟩
    exact ⟨⟨List.length_pos_iff.mp hn, fun m h => (hm m h).2,
      hnd.mpr (hpair.mp hp)⟩, fun m h => List.length_pos_iff.mp (hm m h).1⟩
  · rintro ⟨⟨hn, hm, hp⟩, hne⟩
    exact ⟨List.length_pos_iff.mpr hn, fun m h => ⟨List.length_pos_iff.mpr (hne m h), hm m h⟩,
      hpair.mpr (hnd.mp hp)⟩

private theorem arcs_iff {i : Instance} {is : List Index} (hd : domain is)
    (hc : covers is i.2.2.1.length) :
    arcCheck i is ↔ i.2.2.1.Nodup ∧
      (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
      (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
      (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b) := by
  have hp := indexed_pairwise hd hc
    (fun a b : ℕ × ℕ => a.1 ≠ b.1 ∧ a.2 ≠ b.2)
  constructor
  · rintro ⟨hb, h⟩
    have hpair := hp.mp h
    have hnd : i.2.2.1.Nodup := hpair.imp fun h e => h.1 (congrArg Prod.fst e)
    have hf (f : ℕ × ℕ → ℕ)
        (hf' : ∀ a b : ℕ × ℕ, a.1 ≠ b.1 ∧ a.2 ≠ b.2 → f a ≠ f b) :
        ∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, f a = f b → a = b := by
      intro a ha b hb' he
      obtain ⟨s, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hb'
      rw [List.pairwise_iff_getElem] at hpair
      rcases lt_trichotomy s.val t.val with hst | hst | hst
      · exact False.elim (hf' _ _ (hpair _ _ s.isLt t.isLt hst) he)
      · rw [Fin.ext hst]
      · exact False.elim (hf' _ _ (hpair _ _ t.isLt s.isLt hst) he.symm)
    exact ⟨hnd, hb, hf Prod.fst fun _ _ h => h.1, hf Prod.snd fun _ _ h => h.2⟩
  · rintro ⟨hn, hb, hs, ht⟩
    refine ⟨hb, hp.mpr ?_⟩
    change List.Pairwise (· ≠ ·) _ at hn
    rw [List.pairwise_iff_getElem] at hn ⊢
    intro s t hsl htl hst
    exact ⟨fun h => hn _ _ hsl htl hst (hs _ (List.getElem_mem _) _ (List.getElem_mem _) h),
      fun h => hn _ _ hsl htl hst (ht _ (List.getElem_mem _) _ (List.getElem_mem _) h)⟩

private theorem weightedPrefix_full (i : Instance) (f : ℕ → ℕ) :
    weightedPrefix i f i.2.1.length = ∑ j : Fin i.2.1.length, i.2.1.get j * f j := by
  rw [weightedPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [entry_get]

private theorem valid_sound {i : Instance} {c : Certificate} (h : valid i c) :
    WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  classical
  obtain ⟨hd, hs, he, hst, har, hop, hg, hp, ho⟩ := h
  obtain ⟨hswf, hnonempty⟩ := (stages_iff hd hs).mp hst
  obtain ⟨hnd, hbounds, hsrc, hdst⟩ := (arcs_iff hd he).mp har
  have hn : covers c.1 i.2.1.length := by
    obtain ⟨k, hk, hl, _⟩ := ho.2.1
    exact ⟨k, hk, hl⟩
  have hex (j : Fin i.2.1.length) (s : Fin i.1.length) :
      ∃ o ∈ c.2.1, o.1 = j.val ∧ o.2.1 = s.val :=
    hg (j, j.val + 1) (index_mem hd hn j.isLt.le) (s, s.val + 1)
      (index_mem hd hs s.isLt.le) ⟨j.isLt, s.isLt⟩
  choose op hopm hopj hops using hex
  let σ (j : Fin i.2.1.length) (s : Fin i.1.length) := (op j s).2.2.1
  let a (j : Fin i.2.1.length) (s : Fin i.1.length) : Fin 2 :=
    ⟨(op j s).2.2.2, (hop.1 _ (hopm j s)).2.2.1⟩
  have hσ (j : Fin i.2.1.length) (s : Fin i.1.length) : σ j s < completeAt c j := by
    simpa only [σ, hopj j s] using (hop.1 _ (hopm j s)).2.2.2.2
  have hc (j : Fin i.2.1.length) :
      completionTime (fun _ _ => 1) σ j ≤ completeAt c j := by
    apply Finset.sup_le
    intro s _
    exact hσ j s
  have hsep (j k : Fin i.2.1.length) (s t : Fin i.1.length)
      (ht : σ j s = σ k t) (hm : j = k ∨ a j s = a k t) : (j, s) = (k, t) := by
    have hm' : (op j s).1 = (op k t).1 ∨ (op j s).2.2.2 = (op k t).2.2.2 := by
      rcases hm with rfl | hm
      · exact Or.inl ((hopj _ _).trans (hopj _ _).symm)
      · exact Or.inr (congrArg Fin.val hm)
    obtain ⟨hj, hs'⟩ := hop.2 _ (hopm j s) _ (hopm k t) ⟨ht, hm'⟩
    exact Prod.ext (Fin.ext ((hopj _ _).symm.trans (hj.trans (hopj _ _))))
      (Fin.ext ((hops _ _).symm.trans (hs'.trans (hops _ _))))
  have hprec (j k : Fin i.2.1.length) (hjk : Prec i.2.2.1 j k) (s : Fin i.1.length) :
      completeAt c j ≤ σ k s :=
    hp _ hjk _ (hopm k s) (hopj k s)
  have hacyclic (j : ℕ) : ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j := by
    intro hj
    have hincr (j k : ℕ) (hjk : (j, k) ∈ i.2.2.1) :
        completeAt c j < completeAt c k := by
      obtain ⟨hj', hk'⟩ := hbounds _ hjk
      let s : Fin i.1.length := ⟨0, hst.1⟩
      exact (hprec ⟨j, hj'⟩ ⟨k, hk'⟩ hjk s).trans_lt (hσ ⟨k, hk'⟩ s)
    have htrans {j k : ℕ} (ht : Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j k) :
        completeAt c j < completeAt c k := by
      induction ht with
      | single h => exact hincr _ _ h
      | tail _ h ih => exact ih.trans (hincr _ _ h)
    exact (Nat.lt_irrefl _) (htrans hj)
  refine ⟨⟨hswf, hnonempty, hnd, hbounds, hsrc, hdst, hacyclic⟩, σ, a, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s
    simpa only [a, hops j s, entry_get] using (hop.1 _ (hopm j s)).2.2.2.1
  · intro j s t hne
    exact (unit_disjoint _ _).mpr fun ht => hne (congrArg Prod.snd (hsep j j s t ht (Or.inl rfl)))
  · intro j s k t hne hm
    exact (unit_disjoint _ _).mpr fun ht => hne (hsep j k s t ht (Or.inr hm))
  · intro j k hjk s
    exact (hc j).trans (hprec j k hjk s)
  · obtain ⟨k, _, hk, hbudget⟩ := ho.2.1
    rw [← hk, total_value hd ho hn le_rfl, weightedPrefix_full] at hbudget
    exact (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j)).trans hbudget

private def cap (i : Instance) : ℕ :=
  i.2.1.length * i.1.length + i.2.1.length + i.1.length + i.2.2.1.length

private def extendedCompletion (i : Instance)
    (σ : Fin i.2.1.length → Fin i.1.length → ℕ) (j : ℕ) : ℕ :=
  if h : j < i.2.1.length then completionTime (fun _ _ => 1) σ ⟨j, h⟩ else 0

private def encodeOperation (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2)
    (p : Fin i.2.1.length × Fin i.1.length) : Operation :=
  (p.1.val, p.2.val, σ p.1 p.2, (a p.1 p.2).val)

private def traceRow (i : Instance) (f : ℕ → ℕ) (j : Fin i.2.1.length) : JobTrace :=
  (f j, List.ofFn fun k : Fin (f j + 1) => i.2.1.get j * k.val)

private noncomputable def certificateOf (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) : Certificate :=
  let f := extendedCompletion i σ
  (List.ofFn fun k : Fin (cap i + 1) => (k.val, k.val + 1),
    Finset.univ.toList.map (encodeOperation i σ a),
    List.ofFn (traceRow i f),
    List.ofFn fun j : Fin (i.2.1.length + 1) => weightedPrefix i f j)

private theorem completeAt_of (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) (j : Fin i.2.1.length) :
    completeAt (certificateOf i σ a) j = completionTime (fun _ _ => 1) σ j := by
  simp [completeAt, certificateOf, entry_ofFn _ _ j.isLt, traceRow, extendedCompletion, j.isLt]

private theorem productAt_of (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) (j : Fin i.2.1.length) (k : ℕ)
    (hk : k ≤ completionTime (fun _ _ => 1) σ j) :
    productAt (certificateOf i σ a) j k = i.2.1.get j * k := by
  change entry (entry (List.ofFn (traceRow i (extendedCompletion i σ))) j).2 k = _
  rw [entry_ofFn _ _ j.isLt]
  change entry (List.ofFn fun l : Fin (extendedCompletion i σ j + 1) =>
    i.2.1.get j * l.val) k = _
  have hlt : k < extendedCompletion i σ j + 1 := by
    rw [extendedCompletion, dite_eq_left j.isLt]
    exact Nat.lt_succ_of_le hk
  exact entry_ofFn _ _ hlt

private theorem totalAt_of (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) (j : ℕ) (hj : j ≤ i.2.1.length) :
    totalAt (certificateOf i σ a) j = weightedPrefix i (extendedCompletion i σ) j := by
  have hlt : j < i.2.1.length + 1 := by omega
  change entry (List.ofFn fun j : Fin (i.2.1.length + 1) =>
    weightedPrefix i (extendedCompletion i σ) j) j = _
  exact entry_ofFn _ _ hlt

private theorem cover_certificate (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2) (k : ℕ) (hk : k ≤ cap i) :
    covers (certificateOf i σ a).1 k := by
  refine ⟨(k, k + 1), ?_, rfl⟩
  change (k, k + 1) ∈ List.ofFn _
  exact List.mem_ofFn.mpr ⟨⟨k, by omega⟩, rfl⟩

private theorem weightedPrefix_completion (i : Instance)
    (σ : Fin i.2.1.length → Fin i.1.length → ℕ) :
    weightedPrefix i (extendedCompletion i σ) i.2.1.length =
      ∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j := by
  rw [weightedPrefix_full]
  exact Finset.sum_congr rfl fun j _ => by simp [extendedCompletion, j.isLt]

private theorem completion_le_cap (i : Instance)
    (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (ht : ∀ j s, σ j s < i.2.1.length * i.1.length) (j : Fin i.2.1.length) :
    completionTime (fun _ _ => 1) σ j ≤ cap i := by
  apply Finset.sup_le
  intro s _
  have := ht j s
  dsimp [cap]
  omega

private theorem certificate_valid {i : Instance}
    {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    {a : Fin i.2.1.length → Fin i.1.length → Fin 2}
    (hwf : WellFormed i) (hs : IsMPMOpenShopPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (ht : ∀ j s, σ j s < i.2.1.length * i.1.length)
    (hb : ∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j ≤ i.2.2.2) :
    valid i (certificateOf i σ a) := by
  let c := certificateOf i σ a
  have hcov (k : ℕ) (hk : k ≤ cap i) : covers c.1 k := cover_certificate i σ a k hk
  have hdom : domain c.1 := by
    intro k hk
    change k ∈ List.ofFn _ at hk
    obtain ⟨j : Fin (cap i + 1), rfl⟩ := List.mem_ofFn.mp hk
    refine ⟨rfl, ?_⟩
    by_cases hj : j.val = 0
    · exact Or.inl hj
    · exact Or.inr ⟨(j.val - 1, j.val - 1 + 1), by
        exact List.mem_ofFn.mpr ⟨⟨j.val - 1, by have := j.isLt; omega⟩, rfl⟩, by
        change j.val = j.val - 1 + 1
        omega⟩
  have hcS := hcov i.1.length (by dsimp [cap]; omega)
  have hcA := hcov i.2.2.1.length (by dsimp [cap]; omega)
  have memOp (o : Operation) : o ∈ c.2.1 ↔ ∃ p, encodeOperation i σ a p = o := by
    change o ∈ Finset.univ.toList.map _ ↔ _
    simp
  refine ⟨hdom, hcS, hcA, (stages_iff hdom hcS).mpr ⟨hwf.1, hwf.2.1⟩,
    (arcs_iff hdom hcA).mpr ⟨hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro o ho
    obtain ⟨⟨j, s⟩, rfl⟩ := (memOp o).mp ho
    refine ⟨j.isLt, s.isLt, (a j s).isLt, ?_, ?_⟩
    · simpa [encodeOperation, entry_get] using hs.1.1 j s
    · change σ j s < completeAt c j
      rw [completeAt_of]
      exact Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
  · intro o ho p hp ⟨he, hm⟩
    obtain ⟨⟨j, s⟩, rfl⟩ := (memOp o).mp ho
    obtain ⟨⟨k, t⟩, rfl⟩ := (memOp p).mp hp
    change σ j s = σ k t at he
    change j.val = k.val ∨ (a j s).val = (a k t).val at hm
    have hEq : (j, s) = (k, t) := by
      rcases hm with hj | ha
      · have h := Fin.ext hj
        subst k
        by_contra hn
        have hne : s ≠ t := fun h => hn (Prod.ext rfl h)
        exact (unit_disjoint _ _).mp (hs.1.2.1 j s t hne) he
      · by_contra hn
        exact (unit_disjoint _ _).mp (hs.1.2.2 j s k t hn (Fin.ext ha)) he
    exact ⟨congrArg (fun p => p.1.val) hEq, congrArg (fun p => p.2.val) hEq⟩
  · intro j _ s _ ⟨hj, hs'⟩
    let o := encodeOperation i σ a (⟨j.1, hj⟩, ⟨s.1, hs'⟩)
    exact ⟨o, (memOp o).mpr ⟨_, rfl⟩, rfl, rfl⟩
  · intro e he o ho heo
    obtain ⟨⟨j, s⟩, rfl⟩ := (memOp o).mp ho
    obtain ⟨he₁, _⟩ := hwf.2.2.2.1 e he
    change j.val = e.2 at heo
    let k : Fin i.2.1.length := ⟨e.1, he₁⟩
    change completeAt c k ≤ σ j s
    rw [completeAt_of]
    apply hs.2 k j _ s
    change (e.1, j.val) ∈ i.2.2.1
    simpa [heo] using he
  · refine ⟨?_, ?_, ?_⟩
    · rw [totalAt_of _ _ _ _ (Nat.zero_le _)]
      simp [weightedPrefix]
    · obtain ⟨k, hk, h⟩ := hcov i.2.1.length (by dsimp [cap]; omega)
      refine ⟨k, hk, h, ?_⟩
      rw [← h, totalAt_of _ _ _ _ le_rfl, weightedPrefix_completion]
      exact hb
    · intro j hj hj'
      let k : Fin i.2.1.length := ⟨j.1, hj'⟩
      have hk : completeAt c k = completionTime (fun _ _ => 1) σ k := completeAt_of i σ a k
      have hsucc := (hdom j hj).1
      change j.1 + 1 = j.2 at hsucc
      refine ⟨hcov _ (hk ▸ completion_le_cap i σ ht k), ?_, ?_, ?_⟩
      · rw [show j.1 = k.val from rfl, productAt_of _ _ _ k 0 (Nat.zero_le _), Nat.mul_zero]
      · intro t ht' hlt
        have hstep := (hdom t ht').1
        have hlt' : t.1 < completionTime (fun _ _ => 1) σ k := hk ▸ hlt
        change productAt c k t.1 + entry i.2.1 k = productAt c k t.2
        rw [← hstep, productAt_of _ _ _ k _ hlt'.le,
          productAt_of _ _ _ k _ (by omega), entry_get, Nat.mul_succ]
      · change totalAt c k + productAt c k (completeAt c k) = totalAt c j.2
        rw [← hsucc, hk, productAt_of _ _ _ k _ le_rfl,
          totalAt_of _ _ _ _ hj'.le, totalAt_of _ _ _ _ (by omega), weightedPrefix_succ]
        rw [show entry i.2.1 j.1 = i.2.1.get k from entry_get _ k]
        simp [extendedCompletion, k, hj']

private theorem encodedPair_length {β : Type} [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

private theorem encodedList_bound (l : List α) (m : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ l.length * (2 * m + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ (l.length + 1) * _
    rw [List.length_append, length_delimit, Nat.add_mul]
    omega

private theorem decoded_sizes {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧
      i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨s, rest, hs, hds, hdr⟩ := decoded_pair_parts hx
  obtain ⟨w, rest', hw, hdw, hdr'⟩ := decoded_pair_parts hdr
  obtain ⟨e, k, he, hde, hdk⟩ := decoded_pair_parts hdr'
  have hls : i.1.length ≤ s.length := decoded_list_length_le hds
  have hlw : i.2.1.length ≤ w.length := decoded_list_length_le hdw
  have hle : i.2.2.1.length ≤ e.length := decoded_list_length_le hde
  have hk : i.2.2.2.size ≤ k.length + 1 := by
    rw [← decodeNat_of_decode hdk, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le _
  simp only [hs, hw, he, List.length_append, length_delimit]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem size_le_value (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem certificate_length {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (a : Fin i.2.1.length → Fin i.1.length → Fin 2)
    (ht : ∀ j s, σ j s < i.2.1.length * i.1.length)
    (hb : ∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j ≤ i.2.2.2) :
    (bitEncode (certificateOf i σ a)).length ≤ 51200 * (x.length + 1) ^ 6 := by
  let c := certificateOf i σ a
  let M := 8 * (x.length + 1) ^ 2
  obtain ⟨hr, hn, he, hbsize⟩ := decoded_sizes hx
  have hM : 1 ≤ M := Nat.succ_le_of_lt (by dsimp [M]; positivity)
  have hcap : cap i + 2 ≤ M := by
    have hm := Nat.mul_le_mul hn hr
    dsimp [cap, M]
    nlinarith
  have hnM : i.2.1.length + 1 ≤ M := by dsimp [cap] at hcap; omega
  have hsM : i.1.length ≤ M := by dsimp [cap] at hcap; omega
  have hbM : i.2.2.2.size ≤ M := by
    dsimp [M]
    nlinarith
  have hM₂ : M ≤ M ^ 2 := by nlinarith
  have hM₃ : M ^ 2 ≤ M ^ 3 := by nlinarith [Nat.mul_le_mul_right (M ^ 2) hM]
  have hB (z : ℕ) (hz : z ≤ i.2.2.2) : z.size ≤ M := (Nat.size_le_size hz).trans hbM
  have htM (j : Fin i.2.1.length) (s : Fin i.1.length) : σ j s ≤ M := by
    have h := ht j s
    dsimp [cap] at hcap
    omega
  have hidx : (bitEncode c.1).length ≤ 9 * M ^ 2 := by
    have hLen : c.1.length ≤ M := by simpa [c, certificateOf] using (show cap i + 1 ≤ M by omega)
    have h := encodedList_bound c.1 (4 * M) (fun k hk => by
      change k ∈ List.ofFn _ at hk
      obtain ⟨j : Fin (cap i + 1), rfl⟩ := List.mem_ofFn.mp hk
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ := size_le_value j.val
      have h₂ := size_le_value (j.val + 1)
      have h₃ := j.isLt
      dsimp
      omega)
    exact h.trans <| (Nat.mul_le_mul hLen (show 2 * (4 * M) + 1 ≤ 9 * M by omega)).trans_eq
      (by ring)
  have hops : (bitEncode c.2.1).length ≤ 21 * M ^ 2 := by
    have hLen : c.2.1.length ≤ M := by
      have hl : c.2.1.length = i.2.1.length * i.1.length := by simp [c, certificateOf]
      dsimp [cap] at hcap
      omega
    have h := encodedList_bound c.2.1 (10 * M) (fun o ho => by
      change o ∈ Finset.univ.toList.map _ at ho
      obtain ⟨⟨j, s⟩, _, rfl⟩ := List.mem_map.mp ho
      simp only [encodeOperation, encodedPair_length, BinaryNatEncoding.length_bitEncode]
      have h₁ := (size_le_value j.val).trans (j.isLt.le.trans (show i.2.1.length ≤ M by omega))
      have h₂ := (size_le_value s.val).trans (s.isLt.le.trans hsM)
      have h₃ := (size_le_value (σ j s)).trans (htM j s)
      have h₄ := (size_le_value (a j s).val).trans (show (a j s).val ≤ M by
        have := (a j s).isLt
        omega)
      omega)
    exact h.trans <| (Nat.mul_le_mul hLen (show 2 * (10 * M) + 1 ≤ 21 * M by omega)).trans_eq
      (by ring)
  let f := extendedCompletion i σ
  have hjob (j : Fin i.2.1.length) : f j = completionTime (fun _ _ => 1) σ j := by
    simp [f, extendedCompletion, j.isLt]
  have htr : (bitEncode c.2.2.1).length ≤ 13 * M ^ 3 := by
    have hLen : c.2.2.1.length ≤ M := by
      simpa only [c, certificateOf, List.length_ofFn] using (Nat.le_of_succ_le hnM)
    have h := encodedList_bound c.2.2.1 (6 * M ^ 2) (fun row hrow => by
      change row ∈ List.ofFn (traceRow i f) at hrow
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
      have hc : f j ≤ cap i := (hjob j).trans_le (completion_le_cap i σ ht j)
      let l := (traceRow i f j).2
      have hlen : l.length ≤ M := by have : l.length = f j + 1 := List.length_ofFn; omega
      have hl := encodedList_bound l M (fun z hz => by
        change z ∈ List.ofFn _ at hz
        obtain ⟨k : Fin (f j + 1), rfl⟩ := List.mem_ofFn.mp hz
        rw [BinaryNatEncoding.length_bitEncode]
        apply hB
        have hsingle : i.2.1.get j * f j ≤
            ∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j := by
          rw [hjob]
          exact Finset.single_le_sum (f := fun k =>
            i.2.1.get k * completionTime (fun _ _ => 1) σ k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        exact (Nat.mul_le_mul_left _ (show k.val ≤ f j by have := k.isLt; omega)).trans
          (hsingle.trans hb))
      have hl' := hl.trans <| (Nat.mul_le_mul hlen (show 2 * M + 1 ≤ 3 * M by omega)).trans_eq
        (show M * (3 * M) = 3 * M ^ 2 by ring)
      have hf : (f j).size ≤ M := (size_le_value _).trans (by omega)
      change (bitEncode (f j, l)).length ≤ _
      rw [encodedPair_length, BinaryNatEncoding.length_bitEncode]
      omega)
    exact h.trans <| (Nat.mul_le_mul hLen (show 2 * (6 * M ^ 2) + 1 ≤ 13 * M ^ 2 by omega)).trans_eq
      (by ring)
  have htot : (bitEncode c.2.2.2).length ≤ 3 * M ^ 2 := by
    have hLen : c.2.2.2.length ≤ M := by simpa [c, certificateOf] using hnM
    have h := encodedList_bound c.2.2.2 M (fun z hz => by
      change z ∈ List.ofFn (fun j : Fin (i.2.1.length + 1) => weightedPrefix i f j) at hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      rw [BinaryNatEncoding.length_bitEncode]
      apply hB
      rw [← weightedPrefix_completion i σ] at hb
      apply le_trans _ hb
      unfold weightedPrefix
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht'
        simp only [Finset.mem_range] at ht' ⊢
        have := j.isLt
        omega
      · intros
        exact Nat.zero_le _)
    exact h.trans <| (Nat.mul_le_mul hLen (show 2 * M + 1 ≤ 3 * M by omega)).trans_eq (by ring)
  change (bitEncode (c.1, c.2.1, c.2.2.1, c.2.2.2)).length ≤ _
  simp only [encodedPair_length]
  calc
    _ ≤ 100 * M ^ 3 := by omega
    _ = 51200 * (x.length + 1) ^ 6 := by dsimp [M]; ring

private theorem bounded_certificate {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (h : WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 51200 * (x.length + 1) ^ 6 ∧ valid i c := by
  obtain ⟨hw, σ, a, hs, hb⟩ := h
  obtain ⟨τ, hτ, hlt, hc⟩ := compress hs
  have hbτ := (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (i.2.1.get j) (hc j)).trans hb
  exact ⟨certificateOf i τ a, certificate_length hx τ a hlt hbτ, certificate_valid hw hτ hlt hbτ⟩

end Helpers

/-- **MPM OPEN SHOP OMPM2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmOpenShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 51200 * (Polynomial.X + 1) ^ 6, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro hx
    cases h : MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
    | none => simp [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, h] at hx
    | some i =>
      have hi : WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
        simpa [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, h] using hx
      obtain ⟨c, hlen, hc⟩ := bounded_certificate h hi
      exact ⟨MetaMathlibExt.BitstringEncoding.bitEncode c, by simpa using hlen,
        verify_iff.mpr ⟨i, c, h, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode c, hc⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨i, c, hi, _, hc⟩ := verify_iff.mp hw
    simpa [mpmOpenShopTwoMachinesUnitChainsWeightedCompletionDec, hi] using valid_sound hc

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
