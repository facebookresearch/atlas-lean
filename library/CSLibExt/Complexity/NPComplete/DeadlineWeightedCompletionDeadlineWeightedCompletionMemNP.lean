/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembershipCore
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatMachine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Tauto

/-!
# NP membership for weighted completion time with deadlines

This module proves `deadlineWeightedCompletion_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

section Helpers

open BitstringEncoding ComplexityTheory Computability SequencingToMinimizeWeightedTardiness
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan Partition
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Job := ℕ × ℕ × ℕ
private abbrev Trace := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × Trace
private abbrev Certificate := List Row × List ℕ

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) :=
  IsPolyTime.combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x || g x) :=
  IsPolyTime.combine Bool.or hf hg

private theorem natDecode {b : Bits} {n : ℕ} (h : bitDecode b = some n) :
    decodeNat b = n :=
  Option.some.inj h

-- Adapted from `CSLibExt.Computability.Complexity.Karp.PartitionMembership`, under the
-- repository license. Only the machine composition is needed for taking binary sums.
namespace Summation

open Turing Function TM2Program TM2Embedding BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private inductive K | norm (k : ListNatMachine.K) | core (k : MembershipCore.K) | buffer
  deriving DecidableEq

@[reducible] private def Γ : K → Type
  | .core k => MembershipCore.Γ k
  | _ => Bool

private inductive Lab
  | norm (l : ListNatMachine.Lab) | move1 | move2 | start
  | core (l : MembershipCore.Lab) | bad | done
  deriving DecidableEq

private def normEmb : SEmb (fun _ : ListNatMachine.K => Bool) Γ where
  e := K.norm
  inj _ _ h := K.norm.inj h
  ι _ := Equiv.refl _

private def coreEmb : SEmb MembershipCore.Γ Γ where
  e := K.core
  inj _ _ h := K.core.inj h
  ι _ := Equiv.refl _

private def normLabel : ListNatMachine.Lab → Lab
  | .good => .move1
  | .bad => .bad
  | l => .norm l

private def coreLabel : MembershipCore.Lab → Lab
  | .done => .done
  | l => .core l

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .norm l => mapS normEmb normLabel (ListNatMachine.prog l)
  | .move1 => moveB (.norm .output) .buffer some id .move1 .move2
  | .move2 => moveB .buffer (.core .X) some id .move2 .start
  | .start => .load (fun _ => false) <| .goto fun _ => .core .copy
  | .core l => mapS coreEmb coreLabel (MembershipCore.prog l)
  | .bad => emitR (.core (.double .O)) noSS .done
  | .done => .halt

private theorem embeds_norm :
    Embeds normEmb normLabel ListNatMachine.prog prog := by
  intro l
  cases l <;> simp [normLabel, prog, ListNatMachine.prog]

private theorem embeds_core :
    Embeds coreEmb coreLabel MembershipCore.prog prog := by
  intro l
  cases l <;> simp [coreLabel, prog, MembershipCore.prog]

private theorem core_run (as : List ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hout : S (.norm .output) = bitEncode as) (hb : S .buffer = [])
    (hc : ∀ k, S (.core k) = []) :
    ∃ v' S', RunLe prog
      ((bitEncode as).length * (2 * (bitEncode as).length + 16) + 12)
      ⟨some .move1, v, S⟩ ⟨some .done, v', S'⟩ ∧
      S' (.core (.double .O)) = encodeSS (as.map (· * 2)) as.sum := by
  obtain ⟨v₁, S₁, h₁, _, _, hx, hk⟩ := Cslib.Complexity.Host.move2_run
    (M := prog) (a := K.norm .output) (t := K.buffer) (b := K.core .X)
    (d := some) (gt := id) (dt := some) (g := id)
    (l₁ := .move1) (l₂ := .move2) (l₃ := .start) rfl rfl
    (by decide) (by decide) (by decide) (fun _ => rfl)
    (bitEncode as) (bitEncode as) [] v S (by simpa using hout)
    (by simp [IsBitBlock]) (by simp [EndsBitBlock]) hb
  have hstart : Run prog 1 ⟨some .start, v₁, S₁⟩
      ⟨some (.core .copy), false, S₁⟩ := Run.single rfl
  have he : bitEncode as = as.flatMap
      (fun a => delimit (Computability.encodeNat a)) := by
    change ((as.map Computability.encodeNat).map delimit).flatten = _
    simp only [List.map_map, List.flatMap_def, Function.comp_def]
  obtain ⟨v₂, C₂, h₂, ho₂⟩ := MembershipCore.run as
  rw [← he] at h₂
  obtain ⟨S₂, hrun, ha, _⟩ := runLe_embed coreLabel embeds_core h₂ (by
    intro k
    change S₁ (.core k) = (update
      (fun j : MembershipCore.K => ([] : List (MembershipCore.Γ j)))
      .X (bitEncode as) k).map id
    rw [List.map_id]
    by_cases h : k = .X
    · subst k
      simpa [hc] using hx
    · rw [hk (.core k) (by simp) (by simp) (by simpa), hc]
      simp [h])
  refine ⟨v₂, S₂, ((h₁.trans hstart).le le_rfl |>.trans hrun).mono ?_, ?_⟩
  · nlinarith
  · have h := ha (MembershipCore.K.double .O)
    change S₂ (.core (.double .O)) = (C₂ (.double .O)).map id at h
    simpa only [List.map_id, ho₂] using h

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (100 * (x.length + 1) ^ 2)
      ⟨some (.norm .loop), false,
        update (fun _ => []) (.norm .input) x⟩
      ⟨some .done, v, S⟩ ∧
      S (.core (.double .O)) = reduceToSubsetSum x := by
  obtain ⟨v₁, S₁, hn, hf, ha⟩ := ListNatMachine.run_embedded
    normEmb normLabel embeds_norm x false
    (update (fun _ => []) (.norm .input) x) (by
      intro k
      change update (fun j : K => ([] : List (Γ j)))
        (.norm .input) x (.norm k) =
        (ListNatMachine.st x [] []
          (Cslib.Complexity.FramedCNF.NormalizeMachine.st [] [] []) k).map id
      rw [List.map_id]
      cases k with
      | input | acc | output => simp [ListNatMachine.st]
      | nat k => cases k <;>
        simp [ListNatMachine.st,
          Cslib.Complexity.FramedCNF.NormalizeMachine.st])
  have hc : ∀ k, S₁ (.core k) = [] := by
    intro k
    simpa using hf (.core k) (fun j => by simp [normEmb])
  have hb : S₁ .buffer = [] := by
    simpa using hf .buffer (fun j => by simp [normEmb])
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [hd, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, normLabel] at hn
    have hr := emitR_run (M := prog) (self := Lab.bad) (next := .done)
      (k := K.core (.double .O)) (ys := noSS) rfl v₁ S₁
    refine ⟨v₁, update S₁ (.core (.double .O))
      (noSS ++ S₁ (.core (.double .O))),
      (hn.trans (hr.le le_rfl)).mono (by nlinarith), ?_⟩
    simp [reduceToSubsetSum, hd, hc]
  | some as =>
    simp only [hd, Option.isSome_some, ↓reduceIte, normLabel] at hn
    have hout := ha as hd ListNatMachine.K.output
    change S₁ (.norm .output) = (bitEncode as).map id at hout
    rw [List.map_id] at hout
    obtain ⟨v₂, S₂, hr, ho⟩ := core_run as v₁ S₁ hout hb hc
    refine ⟨v₂, S₂, (hn.trans hr).mono ?_, ?_⟩
    · have hl := decoded_list_nat_encode_length_le hd
      have hs := Nat.mul_self_le_mul_self hl
      nlinarith
    · simpa only [reduceToSubsetSum, hd] using ho

private noncomputable instance : Fintype K := Fintype.ofList
  ([.buffer] ++ Finset.univ.toList.map K.norm ++
    Finset.univ.toList.map K.core) (by intro k; cases k <;> simp)

private noncomputable instance : Fintype Lab := Fintype.ofList
  ([.move1, .move2, .start, .bad, .done] ++
    Finset.univ.toList.map Lab.norm ++ Finset.univ.toList.map Lab.core)
  (by intro l; cases l <;> simp)

private noncomputable abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  finΓ k := by
    cases k with
    | norm _ | buffer => infer_instance
    | core k => exact MembershipCore.comp.finΓ k
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem polyReduce : ComplexityTheory.IsPolyTime
    reduceToSubsetSum :=
  Cslib.Complexity.Host.isPolyTime_reduction
    (c := comp) (cX := .norm .input) (cO := .core (.double .O))
    (gX := id) (start := .norm .loop) (done := .done) (Equiv.refl Bool)
    reduceToSubsetSum (Polynomial.C 100 * (Polynomial.X + 1) ^ 2)
    rfl fun x => by simpa using run x

end Summation

private def sumBits (s : Bits) : Bits := firstFrame (reduceToSubsetSum s)

private theorem polySumBits : IsPolyTime sumBits :=
  Summation.polyReduce.comp polyFirstFrame

private theorem sumBits_decode {s : Bits} {ns : List ℕ} (h : bitDecode s = some ns) :
    decodeNat (sumBits s) = ns.sum := by
  simp [sumBits, reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private def addBits (a b : Bits) : Bits := sumBits (delimit a ++ delimit b)

private theorem polyAddBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => addBits (a s) (b s)) :=
  (polyPack ha (hb.comp polyDelimit)).comp polySumBits

private theorem decode_addBits (a b : Bits) :
    decodeNat (addBits a b) = decodeNat a + decodeNat b := by
  suffices h : bitDecode (delimit a ++ delimit b) = some [decodeNat a, decodeNat b] by
    simpa [addBits] using sumBits_decode h
  rw [decode_list_nat, show delimit a ++ delimit b = ([a, b].map delimit).flatten by simp,
    undelimitBlocks_flatten_delimit]
  rfl

private def eqBits (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def leBits (a b : Bits) : Bool := !decide (decodeNat b < decodeNat a)

private theorem polyLeBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => leBits (a s) (b s)) :=
  polyNotB (polyNatLt hb ha)

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : Bits}
    {as : List α} (h : bitDecode x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_append_single {α : Type} [BitstringEncoding α]
    {xs : Bits} {as : List α} (h : bitDecode xs = some as) (a : α) :
    bitDecode (xs ++ delimit (bitEncode a)) = some (as ++ [a]) := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  rw [blocks_decode_sound hb]
  change (undelimitBlocks ((bs.map delimit).flatten ++ delimit (bitEncode a))).bind
    (List.mapM bitDecode) = _
  rw [show (bs.map delimit).flatten ++ delimit (bitEncode a) =
    ((bs ++ [bitEncode a]).map delimit).flatten by simp, undelimitBlocks_flatten_delimit]
  change (bs ++ [bitEncode a]).mapM bitDecode = _
  rw [List.mapM_append, List.mapM_eq_some_iff_forall₂.mpr hf]
  simp

private theorem decode_head_tail {α : Type} [BitstringEncoding α] {xs : Bits}
    {a : α} {as : List α} (h : bitDecode xs = some (a :: as)) :
    bitDecode (firstFrame xs) = some a ∧ bitDecode (afterFrame xs) = some as := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  cases hf with
  | @cons b _ bs _ hba hf =>
    rw [blocks_decode_sound hb]
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit]
    refine ⟨hba, ?_⟩
    change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

private def chainTo {α : Type} (P : α → α → Prop) (z : α) : List α → Prop
  | [] => True
  | a :: as => P a (as.headD z) ∧ chainTo P z as

private theorem zip_chainTo {α : Type} (Q : α → α → Bool) (z : α) (as : List α) :
    ((as.zip (as.tail ++ [z])).all fun p => Q p.1 p.2) = true ↔
      chainTo (fun a b => Q a b = true) z as := by
  induction as with
  | nil => simp [chainTo]
  | cons a as ih => cases as <;> simp_all [chainTo]

private def neighbors {α : Type} [BitstringEncoding α]
    (P : Bits → Bits → Bits → Bool) (z : α) (c xs : Bits) : Bool :=
  xs.isEmpty || all2 P c xs (afterFrame xs ++ delimit (bitEncode z))

private theorem polyNeighbors {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bits → Bool} (z : α)
    (hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) {c xs : Bits → Bits} (hc : IsPolyTime c)
    (hx : IsPolyTime xs) :
    IsPolyTime fun s => neighbors P z (c s) (xs s) :=
  polyOr (hx.comp polyIsEmpty)
    (polyAll2 hP hc hx (polyAppend (hx.comp polyAfterFrame) (polyConst _)))

private theorem neighbors_iff {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bits → Bool} {Q : α → α → Bool} {c xs : Bits} {as : List α}
    (z : α) (hx : bitDecode xs = some as)
    (hP : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → P c x y = Q a b) :
    neighbors P z c xs = true ↔ chainTo (fun a b => Q a b = true) z as := by
  cases as with
  | nil =>
    obtain ⟨bs, hb, hf⟩ := blocks_of_decode hx
    cases hf
    rw [blocks_decode_sound hb]
    simp [neighbors, chainTo]
  | cons a as =>
    have hn : xs ≠ [] := by rintro rfl; cases hx
    have ht := decode_append_single (decode_head_tail hx).2 z
    simp only [neighbors, List.isEmpty_eq_false_iff.mpr hn, Bool.false_or]
    rw [all2_decode hx ht hP]
    simpa only [List.length_cons, List.length_append, List.length_nil, decide_true,
      Bool.true_and, List.tail_cons] using zip_chainTo Q z (a :: as)

-- Each link gives one binary digit of the multiplier and the corresponding product update.
private def mulStep (a x y : Bits) : Bool :=
  let m := firstFrame x
  let p := afterFrame x
  let twiceM := addBits (firstFrame y) (firstFrame y)
  let twiceP := addBits (afterFrame y) (afterFrame y)
  (eqBits m twiceM && eqBits p twiceP) ||
    (eqBits m (addBits twiceM [true]) && eqBits p (addBits twiceP a))

private theorem polyMulStep :
    IsPolyTime fun s => mulStep (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hy := polyAfterFrame.comp polyAfterFrame
  have hm := hx.comp polyFirstFrame
  have hp := hx.comp polyAfterFrame
  have hn := hy.comp polyFirstFrame
  have hq := hy.comp polyAfterFrame
  have h₂n := polyAddBits hn hn
  have h₂q := polyAddBits hq hq
  exact polyOr (polyAnd (polyNatEq hm h₂n) (polyNatEq hp h₂q))
    (polyAnd (polyNatEq hm (polyAddBits h₂n (polyConst [true])))
      (polyNatEq hp (polyAddBits h₂q polyFirstFrame)))

private def MulStep (a : ℕ) (x y : ℕ × ℕ) : Prop :=
  (x.1 = y.1 + y.1 ∧ x.2 = y.2 + y.2) ∨
    (x.1 = y.1 + y.1 + 1 ∧ x.2 = y.2 + y.2 + a)

open Classical in
private theorem mulStep_decode {a x y : Bits} {k : ℕ} {p q : ℕ × ℕ}
    (ha : decodeNat a = k) (hx : bitDecode x = some p) (hy : bitDecode y = some q) :
    mulStep a x y = decide (MulStep k p q) := by
  have hx' := decode_pair_fields (show bitDecode x = some (p.1, p.2) from hx)
  have hy' := decode_pair_fields (show bitDecode y = some (q.1, q.2) from hy)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [mulStep, eqBits, decode_addBits, ha, natDecode hx'.1, natDecode hx'.2,
    natDecode hy'.1, natDecode hy'.2, show decodeNat [true] = 1 from rfl, MulStep]

private theorem trace_product (a : ℕ) (ts : Trace)
    (ht : chainTo (MulStep a) (0, 0) ts) :
    (ts.headD (0, 0)).2 = a * (ts.headD (0, 0)).1 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h := ih ht.2
    change t.2 = a * t.1
    rcases ht.1 with ⟨hm, hp⟩ | ⟨hm, hp⟩
    · rw [hm, hp, h, Nat.mul_add]
    · simp only [hm, hp, h, Nat.mul_add, Nat.mul_one]

private def makeTrace (a : ℕ) : ℕ → ℕ → Trace
  | 0, m => [(m, a * m)]
  | fuel + 1, m => (m, a * m) :: makeTrace a fuel (m / 2)

private theorem makeTrace_head (a m fuel : ℕ) :
    (makeTrace a fuel m).headD (0, 0) = (m, a * m) := by
  cases fuel <;> rfl

private theorem makeTrace_chain (a fuel m : ℕ) (hm : m < 2 ^ (fuel + 1)) :
    chainTo (MulStep a) (0, 0) (makeTrace a fuel m) := by
  induction fuel generalizing m with
  | zero =>
    change MulStep a (m, a * m) (0, 0) ∧ True
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp [MulStep]
  | succ fuel ih =>
    have hm' : m / 2 < 2 ^ (fuel + 1) := by rw [Nat.pow_succ] at hm; omega
    refine ⟨?_, ih (m / 2) hm'⟩
    rw [makeTrace_head]
    have h : m = m / 2 + m / 2 ∨ m = m / 2 + m / 2 + 1 := by omega
    rcases h with h | h
    · exact Or.inl ⟨h, (congrArg (a * ·) h).trans (Nat.mul_add _ _ _)⟩
    · exact Or.inr ⟨h, (congrArg (a * ·) h).trans (by simp [Nat.mul_add])⟩

private def idx (r : Bits) : Bits := firstFrame r
private def beginAt (r : Bits) : Bits := firstFrame (afterFrame r)
private def finishAt (r : Bits) : Bits := firstFrame (afterFrame (afterFrame r))
private def traceOf (r : Bits) : Bits := afterFrame (afterFrame (afterFrame r))

private theorem row_fields {r : Bits} {v : Row} (h : bitDecode r = some v) :
    decodeNat (idx r) = v.1 ∧ decodeNat (beginAt r) = v.2.1 ∧
      decodeNat (finishAt r) = v.2.2.1 ∧ bitDecode (traceOf r) = some v.2.2.2 := by
  obtain ⟨hi, hr⟩ := decode_pair_fields
    (show bitDecode r = some (v.1, v.2) from h)
  obtain ⟨hs, hr⟩ := decode_pair_fields
    (show bitDecode (afterFrame r) = some (v.2.1, v.2.2) from hr)
  obtain ⟨hf, ht⟩ := decode_pair_fields
    (show bitDecode (afterFrame (afterFrame r)) = some (v.2.2.1, v.2.2.2) from hr)
  exact ⟨natDecode hi, natDecode hs, natDecode hf, ht⟩

private def nextRow (_ x y : Bits) : Bool :=
  (traceOf y).isEmpty || eqBits (idx y) (addBits (idx x) [true])

private def separate (x y : Bits) : Bool :=
  eqBits (idx x) (idx y) || leBits (finishAt x) (beginAt y) ||
    leBits (finishAt y) (beginAt x)

private def localCheck (_ j r : Bits) : Bool :=
  let l := firstFrame j
  let w := firstFrame (afterFrame j)
  let d := afterFrame (afterFrame j)
  let ts := traceOf r
  let head := firstFrame ts
  decide (0 < decodeNat l) && decide (0 < decodeNat w) &&
    eqBits (finishAt r) (addBits (beginAt r) l) &&
    leBits (finishAt r) d && !(ts.isEmpty) &&
    eqBits (firstFrame head) w && neighbors mulStep (0, 0) (finishAt r) ts

private def costCheck (_ r c : Bits) : Bool :=
  eqBits (afterFrame (firstFrame (traceOf r))) c

-- Rows follow the order of the input jobs. Their indices distinguish different occurrences
-- of an identical job, and the separate cost list lets the verifier sum the checked products.
private def check (x w : Bits) : Bool :=
  let js := firstFrame x
  let k := afterFrame x
  let rs := firstFrame w
  let cs := afterFrame w
  (bitDecode (α := SequencingToMinimizeWeightedTardinessInstance) x).isSome &&
    (bitDecode (α := Certificate) w).isSome &&
    decide (0 < decodeNat k) &&
    eqBits (idx (firstFrame rs)) [] &&
    neighbors nextRow (0, 0, 0, ([] : Trace)) [] rs &&
    all2 localCheck [] js rs &&
    allF (fun rs r => allF separate r rs) rs rs &&
    all2 costCheck [] rs cs &&
    leBits (sumBits cs) k

private theorem polyCheckRaw : IsPolyTime fun s => check (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hj := hF.comp hF
  have hk := hF.comp hA
  have hr := hA.comp hF
  have hc := hA.comp hA
  have hp := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    polyDecodable_nat polyDecodable_nat)
  have ht := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hrow := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat ht))
  have hnext : IsPolyTime fun s => nextRow (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyOr ((hc.comp hA |>.comp hA |>.comp hA).comp polyIsEmpty)
      (polyNatEq (hc.comp hF) (polyAddBits (hr.comp hF) (polyConst [true])))
  have hsep : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) :=
    polyOr (polyOr (polyNatEq hj hr) (polyLeBits ((hk.comp hA).comp hF) (hc.comp hF)))
      (polyLeBits ((hc.comp hA).comp hF) (hk.comp hF))
  have hlocal : IsPolyTime fun s => localCheck (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hl := hr.comp hF
    have hw := (hr.comp hA).comp hF
    have hd := (hr.comp hA).comp hA
    have hb := (hc.comp hA).comp hF
    have hf := (hc.comp hA |>.comp hA).comp hF
    have ht' := hc.comp hA |>.comp hA |>.comp hA
    exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
      (polyNatLt (polyConst []) hl) (polyNatLt (polyConst []) hw))
      (polyNatEq hf (polyAddBits hb hl))) (polyLeBits hf hd))
      (polyNotB (ht'.comp polyIsEmpty))) (polyNatEq ((ht'.comp hF).comp hF) hw))
      (polyNeighbors (0, 0) polyMulStep hf ht')
  have hcost : IsPolyTime fun s => costCheck (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (hr.comp hA |>.comp hA |>.comp hA |>.comp hF |>.comp hA) hc
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat _ hF)
    (polyDecodable_prod (polyDecodable_list hrow) (polyDecodable_list polyDecodable_nat) _ hA))
    (polyNatLt (polyConst []) hk))
    (polyNatEq ((hr.comp hF).comp hF) (polyConst [])))
    (polyNeighbors (0, 0, 0, ([] : Trace)) hnext (polyConst []) hr))
    (polyAll2 hlocal (polyConst []) hj hr))
    (polyAllF (P := fun rows r => allF separate r rows)
      (polyAllF (P := separate) hsep hA hF) hr hr))
    (polyAll2 hcost (polyConst []) hr hc))
    (polyLeBits (hc.comp polySumBits) hk)

private def verifier (p : Bits × Bits) : Bool := check p.1 p.2

private theorem polyVerifier : IsPolyTime verifier := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h : IsPolyTime fun s => check (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) := by
    convert (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
      polyCheckRaw using 1
    funext s
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  refine polyEncoded (h.comp isPolyTime_singleton) ?_
  rintro ⟨x, w⟩
  change [check (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))] = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private def Local (j : Job) (r : Row) : Prop :=
  0 < j.1 ∧ 0 < j.2.1 ∧ r.2.2.1 = r.2.1 + j.1 ∧ r.2.2.1 ≤ j.2.2 ∧
    r.2.2.2 ≠ [] ∧ (r.2.2.2.headD (0, 0)).1 = j.2.1 ∧
    chainTo (MulStep r.2.2.1) (0, 0) r.2.2.2

private def Separated (a b : Row) : Prop :=
  a.1 = b.1 ∨ a.2.2.1 ≤ b.2.1 ∨ b.2.2.1 ≤ a.2.1

private def NextRow (a b : Row) : Prop := b.2.2.2 = [] ∨ b.1 = a.1 + 1

private def cost (r : Row) : ℕ := (r.2.2.2.headD (0, 0)).2

private theorem job_fields {q : Bits} {j : Job} (h : bitDecode q = some j) :
    decodeNat (firstFrame q) = j.1 ∧ decodeNat (firstFrame (afterFrame q)) = j.2.1 ∧
      decodeNat (afterFrame (afterFrame q)) = j.2.2 := by
  obtain ⟨hl, hr⟩ := decode_pair_fields (show bitDecode q = some (j.1, j.2) from h)
  obtain ⟨hw, hd⟩ := decode_pair_fields
    (show bitDecode (afterFrame q) = some (j.2.1, j.2.2) from hr)
  exact ⟨natDecode hl, natDecode hw, natDecode hd⟩

private theorem decode_nil_iff {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (h : bitDecode x = some as) : x = [] ↔ as = [] := by
  constructor
  · rintro rfl
    exact (Option.some.inj h).symm
  · rintro rfl
    obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
    cases hf
    exact blocks_decode_sound hb

private theorem trace_head_decode {x : Bits} {ts : Trace} (h : bitDecode x = some ts) :
    decodeNat (firstFrame (firstFrame x)) = (ts.headD (0, 0)).1 ∧
      decodeNat (afterFrame (firstFrame x)) = (ts.headD (0, 0)).2 := by
  cases ts with
  | nil =>
    rw [(decode_nil_iff h).2 rfl]
    exact ⟨rfl, rfl⟩
  | cons a as =>
    have hp := decode_pair_fields
      (show bitDecode (firstFrame x) = some (a.1, a.2) from (decode_head_tail h).1)
    exact ⟨natDecode hp.1, natDecode hp.2⟩

private theorem chainTo_congr {α : Type} {P Q : α → α → Prop} (h : ∀ a b, P a b ↔ Q a b)
    (z : α) (as : List α) : chainTo P z as ↔ chainTo Q z as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [chainTo, h, ih]

open Classical in
private theorem local_decode {c j r : Bits} {a : Job} {b : Row}
    (hj : bitDecode j = some a) (hr : bitDecode r = some b) :
    localCheck c j r = decide (Local a b) := by
  obtain ⟨hl, hw, hd⟩ := job_fields hj
  obtain ⟨_, hs, hf, ht⟩ := row_fields hr
  have hhead := (trace_head_decode ht).1
  have hchain := neighbors_iff (Q := fun p q => decide (MulStep b.2.2.1 p q))
    (0, 0) ht (fun _ _ _ _ => mulStep_decode hf)
  rw [chainTo_congr (fun _ _ => Iff.of_eq decide_eq_true_eq)] at hchain
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [localCheck, eqBits, leBits, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.isEmpty_eq_false_iff,
    decode_addBits, hl, hw, hd, hs, hf, hhead, hchain, Local]
  have he : traceOf r ≠ [] ↔ b.2.2.2 ≠ [] := not_congr (decode_nil_iff ht)
  tauto

open Classical in
private theorem next_decode {c x y : Bits} {a b : Row}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    nextRow c x y = decide (NextRow a b) := by
  have ha := row_fields hx
  have hb := row_fields hy
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [nextRow, eqBits, NextRow, ha.1, hb.1, decode_addBits, decode_nil_iff hb.2.2.2,
    show decodeNat [true] = 1 from rfl]

open Classical in
private theorem separate_decode {x y : Bits} {a b : Row}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    separate x y = decide (Separated a b) := by
  obtain ⟨hi, hs, hf, _⟩ := row_fields hx
  obtain ⟨hi', hs', hf', _⟩ := row_fields hy
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [separate, Separated, leBits, eqBits, hi, hs, hf, hi', hs', hf', or_assoc]

private theorem cost_decode {c r p : Bits} {a : Row} {n : ℕ}
    (hr : bitDecode r = some a) (hp : bitDecode p = some n) :
    costCheck c r p = decide (cost a = n) := by
  simp [costCheck, eqBits, cost, (trace_head_decode (row_fields hr).2.2.2).2, natDecode hp]

private theorem zip_forall₂ {α β : Type} {P : α → β → Prop} [DecidableRel P]
    (as : List α) (bs : List β) :
    (decide (as.length = bs.length) && (as.zip bs).all fun p => decide (P p.1 p.2)) = true ↔
      List.Forall₂ P as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs => simp [← ih, and_left_comm]

private theorem forall₂_get {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ P as bs) (k : ℕ) (ha : k < as.length) (hb : k < bs.length) :
    P as[k] bs[k] := by
  induction h generalizing k with
  | nil => simp at ha
  | cons hab _ ih =>
    cases k with
    | zero => exact hab
    | succ k => exact ih k (by simpa using ha) (by simpa using hb)

private theorem forall₂_of_get {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : as.length = bs.length)
    (hg : ∀ k (ha : k < as.length) (hb : k < bs.length), P as[k] bs[k]) :
    List.Forall₂ P as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      exact .cons (hg 0 (by simp) (by simp))
        (ih (by simpa using h) (fun k ha hb =>
          hg (k + 1) (by simpa using ha) (by simpa using hb)))

private def Valid (i : SequencingToMinimizeWeightedTardinessInstance)
    (rs : List Row) (cs : List ℕ) : Prop :=
  0 < i.2 ∧ (rs.headD (0, 0, 0, [])).1 = 0 ∧
    chainTo NextRow (0, 0, 0, []) rs ∧ List.Forall₂ Local i.1 rs ∧
    (∀ a ∈ rs, ∀ b ∈ rs, Separated a b) ∧
    List.Forall₂ (fun r c => cost r = c) rs cs ∧ cs.sum ≤ i.2

private theorem check_iff {x w : Bits} {i : SequencingToMinimizeWeightedTardinessInstance}
    {rs : List Row} {cs : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (rs, cs)) :
    check x w = true ↔ Valid i rs cs := by
  classical
  obtain ⟨hj, hk⟩ := decode_pair_fields (show bitDecode x = some (i.1, i.2) from hx)
  obtain ⟨hr, hc⟩ := decode_pair_fields hw
  have hi : decodeNat (idx (firstFrame (firstFrame w))) = (rs.headD (0, 0, 0, [])).1 := by
    cases rs with
    | nil =>
      rw [(decode_nil_iff hr).2 rfl]
      rfl
    | cons a as => exact (row_fields (decode_head_tail hr).1).1
  have hn := neighbors_iff (c := []) (Q := fun a b => decide (NextRow a b)) (0, 0, 0, []) hr
    (fun _ _ _ _ => next_decode)
  rw [chainTo_congr (fun _ _ => Iff.of_eq decide_eq_true_eq)] at hn
  have hl := all2_decode (c := []) (Q := fun j r => decide (Local j r)) hj hr
    (fun _ _ _ _ => local_decode)
  have hs := allF_decode (P := fun rows r => allF separate r rows)
    (c := firstFrame w) (Q := fun a => decide (∀ b ∈ rs, Separated a b)) hr
    (fun b a hb => by
      rw [allF_decode (Q := fun a' => decide (Separated a a')) hr
        (fun _ _ => separate_decode hb)]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp [List.all_eq_true, decide_eq_true_eq])
  have ht := all2_decode (c := []) (Q := fun r c => decide (cost r = c)) hr hc
    (fun _ _ _ _ => cost_decode)
  have hlocal : all2 localCheck [] (firstFrame x) (firstFrame w) = true ↔
      List.Forall₂ Local i.1 rs := by rw [hl, zip_forall₂]
  have hcost : all2 costCheck [] (firstFrame w) (afterFrame w) = true ↔
      List.Forall₂ (fun r c => cost r = c) rs cs := by
    rw [ht]
    exact zip_forall₂ (P := fun r c => cost r = c) rs cs
  simp only [check, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, eqBits, hi, hn, hlocal, hs, hcost, List.all_eq_true, leBits,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, sumBits_decode hc, natDecode hk, Valid]
  tauto

private theorem forall₂_right {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ P as bs) {b : β} (hb : b ∈ bs) :
    ∃ a ∈ as, P a b := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
  have ha : k < as.length := by simpa only [h.length_eq] using hk
  exact ⟨as[k], List.getElem_mem ha, forall₂_get h k ha hk⟩

private theorem indices_iff (rs : List Row) (n : ℕ) (hn : rs ≠ [])
    (ht : ∀ r ∈ rs, r.2.2.2 ≠ []) :
    (rs.headD (0, 0, 0, [])).1 = n ∧ chainTo NextRow (0, 0, 0, []) rs ↔
      ∀ k (hk : k < rs.length), rs[k].1 = n + k := by
  induction rs generalizing n with
  | nil => exact False.elim (hn rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.headD_cons, chainTo, List.headD_nil, NextRow, true_or, and_true,
        List.length_cons, List.length_nil]
      constructor
      · intro h k hk
        have : k = 0 := by omega
        subst k
        simpa using h
      · intro h
        exact h 0 (by decide)
    | cons b bs =>
      have ht' : ∀ r ∈ b :: bs, r.2.2.2 ≠ [] :=
        fun r hr => ht r (List.mem_cons_of_mem _ hr)
      have htail := ih (n + 1) (List.cons_ne_nil _ _) ht'
      change (a.1 = n ∧ NextRow a b ∧ chainTo NextRow (0, 0, 0, []) (b :: bs)) ↔ _
      simp only [NextRow, ht' b (by simp), false_or]
      constructor
      · rintro ⟨ha, hb, hc⟩ k hk
        cases k with
        | zero => simpa using ha
        | succ k =>
          have hb' : b.1 = n + 1 := hb.trans (congrArg (· + 1) ha)
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using
            (htail.mp ⟨hb', hc⟩ k (by simpa using hk))
      · intro h
        have ha : a.1 = n := h 0 (by simp)
        have hb : b.1 = n + 1 := h 1 (by simp)
        refine ⟨ha, by rw [ha, hb], (htail.mpr ?_).2⟩
        intro k hk
        have h' : (b :: bs)[k].1 = n + (k + 1) := h (k + 1) (by simpa using hk)
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h'

private theorem valid_sound {i : SequencingToMinimizeWeightedTardinessInstance}
    {rs : List Row} {cs : List ℕ} (h : Valid i rs cs) :
    WellFormed i ∧ DeadlineWeightedCompletionFeasible i := by
  obtain ⟨hk, hhead, hchain, hlocal, hsep, hcost, hsum⟩ := h
  let row (t : Task i) : Row := rs[t.val]'(hlocal.length_eq ▸ t.isLt)
  have hl (t : Task i) : Local (i.1.get t) (row t) :=
    forall₂_get hlocal t t.isLt (hlocal.length_eq ▸ t.isLt)
  have hi (t : Task i) : (row t).1 = t.val := by
    have ht : ∀ r ∈ rs, r.2.2.2 ≠ [] := fun r hr => by
      obtain ⟨j, _, hj⟩ := forall₂_right hlocal hr
      exact hj.2.2.2.2.1
    have hh : t.val < rs.length := hlocal.length_eq ▸ t.isLt
    have hn : rs ≠ [] := by
      intro he
      rw [he] at hh
      exact Nat.not_lt_zero _ hh
    simpa [row] using (indices_iff rs 0 hn ht).mp ⟨hhead, hchain⟩ t hh
  have hf (t : Task i) : (row t).2.2.1 = (row t).2.1 + taskLength i t := (hl t).2.2.1
  have hp (t : Task i) : 0 < taskLength i t := (hl t).1
  have hd (t : Task i) : (row t).2.2.1 ≤ deadline i t := (hl t).2.2.2.1
  have hpair (a b : Task i) (hab : a ≠ b) :
      (row a).2.2.1 ≤ (row b).2.1 ∨ (row b).2.2.1 ≤ (row a).2.1 := by
    rcases hsep (row a) (List.getElem_mem _) (row b) (List.getElem_mem _) with he | he | he
    · exact False.elim (hab (Fin.ext (by simpa only [hi] using he)))
    · exact Or.inl he
    · exact Or.inr he
  refine ⟨⟨?_, hk⟩, fun t => (row t).2.1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, hki, rfl⟩ := List.mem_iff_getElem.mp hj
    have h := hl ⟨k, hki⟩
    have hpos := hp ⟨k, hki⟩
    have hfinish := hf ⟨k, hki⟩
    exact ⟨h.1, h.2.1, Nat.lt_of_lt_of_le (by omega : 0 < (row ⟨k, hki⟩).2.2.1) h.2.2.2.1⟩
  · intro a b he
    by_contra hab
    change (row a).2.1 = (row b).2.1 at he
    rcases hpair a b hab with h | h
    · have := hp a
      rw [hf a] at h
      omega
    · have := hp b
      rw [hf b] at h
      omega
  · intro a b he
    change (row b).2.1 < (row a).2.1 at he
    have hab : b ≠ a := by
      rintro rfl
      exact Nat.lt_irrefl _ he
    rcases hpair b a hab with h | h
    · simpa only [hf b] using h
    · have := hf a
      omega
  · intro t
    simpa only [hf t] using hd t
  · have hlen : i.1.length = cs.length := hlocal.length_eq.trans hcost.length_eq
    have hc : cs = List.ofFn (fun t : Task i =>
        ((row t).2.1 + taskLength i t) * weight i t) := by
      apply List.ext_getElem
      · simpa using hlen.symm
      · intro k hk hk'
        have ht : k < i.1.length := by rwa [hlen]
        let t : Task i := ⟨k, ht⟩
        have he := forall₂_get hcost k (hlocal.length_eq ▸ ht) hk
        have hm := trace_product (row t).2.2.1 (row t).2.2.2 (hl t).2.2.2.2.2.2
        simp only [List.getElem_ofFn]
        rw [← he]
        change cost (row t) = ((row t).2.1 + taskLength i t) * weight i t
        simp only [cost, hm, (hl t).2.2.2.2.2.1, hf t]
        rfl
    rwa [hc, List.sum_ofFn] at hsum

private def makeRow {i : SequencingToMinimizeWeightedTardinessInstance} (σ : Task i → ℕ)
    (fuel : ℕ) (t : Task i) : Row :=
  (t, σ t, σ t + taskLength i t, makeTrace (σ t + taskLength i t) fuel (weight i t))

private theorem makeRows_valid {i : SequencingToMinimizeWeightedTardinessInstance}
    (hw : WellFormed i) {σ : Task i → ℕ} (hs : IsOneProcessorSchedule (taskLength i) σ)
    (hd : ∀ t, σ t + taskLength i t ≤ deadline i t)
    (hc : ∑ t, (σ t + taskLength i t) * weight i t ≤ i.2) (fuel : ℕ)
    (hb : ∀ t, weight i t < 2 ^ (fuel + 1)) :
    Valid i (List.ofFn (makeRow σ fuel))
      (List.ofFn (fun t => (σ t + taskLength i t) * weight i t)) := by
  let rs := List.ofFn (makeRow σ fuel)
  have ht : ∀ r ∈ rs, r.2.2.2 ≠ [] := by
    intro r hr
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    cases fuel <;> simp [makeRow, makeTrace]
  have hi : (rs.headD (0, 0, 0, [])).1 = 0 ∧ chainTo NextRow (0, 0, 0, []) rs := by
    by_cases h : rs = []
    · simp [h, chainTo]
    · apply (indices_iff rs 0 h ht).mpr
      intro k hk
      simp [rs, makeRow]
  refine ⟨hw.2, hi.1, hi.2, ?_, ?_, ?_, by simpa only [List.sum_ofFn] using hc⟩
  · apply forall₂_of_get (by simp)
    intro k hk _
    let t : Task i := ⟨k, hk⟩
    rw [List.getElem_ofFn]
    obtain ⟨hp, hwt, _⟩ := hw.1 _ (List.get_mem i.1 t)
    refine ⟨hp, hwt, rfl, hd t, ht _ (List.mem_ofFn.mpr ⟨t, rfl⟩), ?_, ?_⟩
    · change ((makeTrace (σ t + taskLength i t) fuel (weight i t)).headD (0, 0)).1 = weight i t
      rw [makeTrace_head]
    · exact makeTrace_chain _ _ _ (hb t)
  · intro a ha b hbr
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hbr
    rcases lt_trichotomy (σ s) (σ t) with h | h | h
    · exact Or.inr (Or.inl (hs.2 t s h))
    · exact Or.inl (congrArg Fin.val (hs.1 h))
    · exact Or.inr (Or.inr (hs.2 s t h))
  · apply forall₂_of_get (by simp)
    intro k _ _
    simp only [List.getElem_ofFn, cost, makeRow, makeTrace_head]

private theorem size_decode_le (x : Bits) : (decodeNat x).size ≤ x.length + 1 := by
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le x
  rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at h

private theorem job_size_le {x : Bits} {j : Job} (h : bitDecode x = some j) :
    j.2.1.size ≤ x.length + 1 ∧ j.2.2.size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts
    (show bitDecode x = some (j.1, j.2) from h)
  obtain ⟨q, d, rfl, hq, hd⟩ := decoded_pair_parts hr
  have h₁ := size_decode_le q
  have h₂ := size_decode_le d
  have hw' : j.2.1.size ≤ q.length + 1 := by simpa only [natDecode hq] using h₁
  have hd' : j.2.2.size ≤ d.length + 1 := by simpa only [natDecode hd] using h₂
  simp only [List.length_append, length_delimit]
  exact ⟨hw'.trans (by omega), hd'.trans (by omega)⟩

private theorem block_length_le {bs : List Bits} {b : Bits} (hb : b ∈ bs) :
    b.length ≤ (bs.map delimit).flatten.length := by
  induction bs with
  | nil => simp at hb
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hb with rfl | h
    · omega
    · have := ih h
      omega

private theorem instance_sizes {x : Bits} {i : SequencingToMinimizeWeightedTardinessInstance}
    (hx : bitDecode x = some i) (t : Task i) :
    (weight i t).size ≤ x.length + 1 ∧ (deadline i t).size ≤ x.length + 1 := by
  obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts
    (show bitDecode x = some (i.1, i.2) from hx)
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode hp
  have h : t.val < bs.length := by rw [hf.length_eq]; exact t.isLt
  have hd := forall₂_get hf t h t.isLt
  have hsize := job_size_le hd
  have hlen := block_length_le (List.getElem_mem h)
  rw [← blocks_decode_sound hb] at hlen
  simp only [List.length_append, length_delimit]
  exact ⟨by exact hsize.1.trans (by omega), by exact hsize.2.trans (by omega)⟩

private theorem list_size_le {α : Type} [BitstringEncoding α] (as : List α) (N : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ N) :
    (bitEncode as).length ≤ as.length * (2 * N + 1) := by
  induction as with
  | nil => simp [show bitEncode ([] : List α) = [] from rfl]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem makeTrace_sizes (a m fuel N : ℕ) (ha : a.size ≤ N) (hm : m.size ≤ N) :
    (makeTrace a fuel m).length = fuel + 1 ∧
      ∀ v ∈ makeTrace a fuel m, (bitEncode v).length ≤ 4 * N + 1 := by
  have hprod (k : ℕ) (hk : k.size ≤ N) : (a * k).size ≤ 2 * N := by
    apply Nat.size_le.mpr
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hk)
  have hhead (k : ℕ) (hk : k.size ≤ N) : (bitEncode (k, a * k)).length ≤ 4 * N + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    change 2 * k.size + (a * k).size + 1 ≤ _
    have := hprod k hk
    omega
  induction fuel generalizing m with
  | zero =>
    constructor
    · rfl
    · simpa [makeTrace] using hhead m hm
  | succ fuel ih =>
    have ⟨hl, htail⟩ := ih (m / 2) ((Nat.size_le_size (Nat.div_le_self _ _)).trans hm)
    constructor
    · simp only [makeTrace, List.length_cons, hl]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hhead m hm
      · exact htail v hv

private def rowBound (N : ℕ) : ℕ := 6 * N + 3 + (N + 1) * (8 * N + 3)

private theorem cert_size {x : Bits} {i : SequencingToMinimizeWeightedTardinessInstance}
    (hx : bitDecode x = some i) (σ : Task i → ℕ)
    (hd : ∀ t, σ t + taskLength i t ≤ deadline i t) :
    let N := x.length + 1
    let rs := List.ofFn (makeRow σ N)
    let cs := List.ofFn (fun t => (σ t + taskLength i t) * weight i t)
    (bitEncode ((rs, cs) : Certificate)).length ≤
      2 * x.length * (2 * rowBound N + 1) + 1 + x.length * (4 * N + 1) := by
  intro N rs cs
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le
    (show bitDecode x = some (i.1, i.2) from hx)
  have hsize (t : Task i) := instance_sizes hx t
  have hf (t : Task i) : (σ t + taskLength i t).size ≤ N :=
    (Nat.size_le_size (hd t)).trans (hsize t).2
  have hrows := list_size_le rs (rowBound N) (by
    intro r hr
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    have hi : t.val.size ≤ N := Nat.size_le.mpr
      (calc
        t.val ≤ x.length := t.isLt.le.trans hn
        _ < N := Nat.lt_succ_self _
        _ < 2 ^ N := Nat.lt_two_pow_self)
    have hs : (σ t).size ≤ N := (Nat.size_le_size (Nat.le_add_right _ _)).trans (hf t)
    obtain ⟨ht, htrace⟩ := makeTrace_sizes _ _ N N (hf t) (hsize t).1
    have htrace' := list_size_le (makeTrace (σ t + taskLength i t) N (weight i t))
      (4 * N + 1) htrace
    rw [ht, show 2 * (4 * N + 1) + 1 = 8 * N + 3 by omega] at htrace'
    change (delimit (bitEncode t.val) ++ (delimit (bitEncode (σ t)) ++
      (delimit (bitEncode (σ t + taskLength i t)) ++
      bitEncode (makeTrace (σ t + taskLength i t) N (weight i t))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, rowBound]
    have := hf t
    omega)
  have hcosts := list_nat_encode_length_le cs (2 * N) (by
    intro c hc
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hc
    apply Nat.size_le.mpr
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp (hf t)) (Nat.size_le.mp (hsize t).1))
  have hR : rs.length ≤ x.length := by simpa [rs] using hn
  have hC : cs.length ≤ x.length := by simpa [cs] using hn
  have hrl := hrows.trans (Nat.mul_le_mul_right _ hR)
  have hcl := hcosts.trans (Nat.mul_le_mul_right _ hC)
  change (delimit (bitEncode rs) ++ bitEncode cs).length ≤ _
  rw [List.length_append, length_delimit]
  have he : 2 * (2 * N) + 1 = 4 * N + 1 := by omega
  rw [he] at hcl
  have hel : 2 * x.length * (2 * rowBound N + 1) =
      2 * (x.length * (2 * rowBound N + 1)) := Nat.mul_assoc _ _ _
  rw [hel]
  omega

private noncomputable def certificatePolynomial : Polynomial ℕ :=
  let N := Polynomial.X + 1
  let row := 6 * N + 3 + (N + 1) * (8 * N + 3)
  2 * Polynomial.X * (2 * row + 1) + 1 + Polynomial.X * (4 * N + 1)

private theorem membership : deadlineWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  refine ⟨certificatePolynomial, verifier, polyVerifier, ?_⟩
  intro x
  cases hx : bitDecode (α := SequencingToMinimizeWeightedTardinessInstance) x with
  | none =>
    simp [deadlineWeightedCompletionDec, verifier, check, hx]
  | some i =>
    simp only [deadlineWeightedCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hd, hc⟩
      let N := x.length + 1
      let rs := List.ofFn (makeRow σ N)
      let cs := List.ofFn (fun t => (σ t + taskLength i t) * weight i t)
      refine ⟨bitEncode ((rs, cs) : Certificate), ?_, ?_⟩
      · simpa [certificatePolynomial, rowBound, N, rs, cs] using cert_size hx σ hd
      · apply (check_iff hx (bitDecode_bitEncode ((rs, cs) : Certificate))).mpr
        apply makeRows_valid hw hs hd hc N
        intro t
        exact Nat.size_le.mp ((instance_sizes hx t).1.trans (Nat.le_succ N))
    · rintro ⟨w, _, hw⟩
      change check x w = true at hw
      cases he : bitDecode (α := Certificate) w with
      | none => simp [check, he] at hw
      | some c =>
        obtain ⟨rs, cs⟩ := c
        exact valid_sound ((check_iff hx he).mp hw)

end Helpers

/-- **SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH DEADLINES belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem deadlineWeightedCompletion_mem_NP :
    deadlineWeightedCompletionDec ∈ Cslib.Complexity.NP
    := membership

end MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion
