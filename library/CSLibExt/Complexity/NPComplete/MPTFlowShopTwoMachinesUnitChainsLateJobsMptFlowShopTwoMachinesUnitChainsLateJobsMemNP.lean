/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# MPT flow-shop membership in NP

`mptFlowShopTwoMachinesUnitChainsLateJobs_mem_NP` verifies a certificate of start times
compressed to the ranks of the occupied times. The certificate also lists the indices used
by the verifier and a list covering the late jobs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs

open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)

section Helpers

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding (decoded_fst_list_length_le decoded_middle_list_length_le)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)

private abbrev Bits := List Bool
private abbrev Instance := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Domain := ℕ × List ℕ
private abbrev Certificate := Domain × Domain × Domain × Domain × List (List ℕ)
private abbrev Input := Instance × Certificate

-- A projection on raw encodings that also works on noncanonical encodings.
private structure Field (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  read : Bits → Bits
  value : α → β
  poly : IsPolyTime read
  correct : ∀ {x a}, bitDecode x = some a → bitDecode (read x) = some (value a)

-- Each check pairs the bit-level computation with its specification on decoded data.
private structure Check (α : Type) [BitstringEncoding α] where
  run : Bits → Bool
  spec : α → Prop
  poly : IsPolyTime run
  correct : ∀ {x a}, bitDecode x = some a → (run x = true ↔ spec a)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def Field.comp (f : Field α β) (g : Field β γ) : Field α γ :=
  ⟨g.read ∘ f.read, g.value ∘ f.value, f.poly.comp g.poly, fun h => g.correct (f.correct h)⟩

private def Field.left : Field (α × β) α :=
  ⟨firstFrame, Prod.fst, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def Field.right : Field (α × β) β :=
  ⟨afterFrame, Prod.snd, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def Field.const (b : β) : Field α β :=
  ⟨fun _ => bitEncode b, fun _ => b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private theorem val_of_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private def Field.lookup [Inhabited β] (l : Field α (List β)) (j : Field α ℕ) : Field α β where
  read x := if frameLt (j.read x) (l.read x) then frameAt (j.read x) (l.read x)
    else bitEncode (default : β)
  value a := (l.value a)[j.value a]?.getD default
  poly := polyIte (polyFrameLt j.poly l.poly) (polyFrameAt j.poly l.poly) (polyConst _)
  correct {x a} h := by
    have hl := l.correct h
    have hj := val_of_decode (j.correct h)
    rw [frameLt_decode hl, hj]
    split
    · rename_i hlt
      have hlt := of_decide_eq_true hlt
      simpa only [List.getElem?_eq_getElem hlt, Option.getD_some, hj] using
        (frameAt_decode hl (j := j.read x) (hj ▸ hlt))
    · rename_i hlt
      have hle : (l.value a).length ≤ j.value a := by simpa using hlt
      rw [List.getElem?_eq_none hle]
      exact bitDecode_bitEncode _

private def decStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_dec (l : Bits) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan decStep (fun _ => []) 0 l = decBits l := by
  have h₂ (l : Bits) : scan decStep (fun _ => []) 2 l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => change b :: scan decStep (fun _ => []) 2 l = b :: l; rw [ih]
  have h₁ (l : Bits) : scan decStep (fun _ => []) 1 l = if l = [] then [] else false :: l := by
    cases l with
    | nil => rfl
    | cons b l =>
      change false :: b :: scan decStep (fun _ => []) 2 l = false :: b :: l
      rw [h₂]
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · change true :: scan decStep (fun _ => []) 0 l = true :: decBits l
      rw [ih]
    · exact h₁ l

private def Field.pred (f : Field α ℕ) : Field α ℕ where
  read x := decBits (Cslib.Complexity.FramedCNF.normalizeNat (f.read x))
  value a := f.value a - 1
  poly := f.poly.comp (Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp
    (show IsPolyTime decBits by
      rw [← funext scan_dec]
      exact polyScan decStep (fun _ => []) 0))
  correct {x a} h := by
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, val_of_decode (f.correct h)]
    cases f.value a with
    | zero => rfl
    | succ n => rw [decBits_encodeNat]; exact bitDecode_bitEncode n

private def Check.eq (f g : Field α ℕ) : Check α :=
  ⟨fun x => decide (decodeNat (f.read x) = decodeNat (g.read x)),
    fun a => f.value a = g.value a, polyNatEq f.poly g.poly, fun h => by
      simp [val_of_decode (f.correct h), val_of_decode (g.correct h)]⟩

private def Check.lt (f g : Field α ℕ) : Check α :=
  ⟨fun x => decide (decodeNat (f.read x) < decodeNat (g.read x)),
    fun a => f.value a < g.value a, polyNatLt f.poly g.poly, fun h => by
      simp [val_of_decode (f.correct h), val_of_decode (g.correct h)]⟩

private def Check.lengthEq (l : Field α (List β)) (n : Field α ℕ) : Check α :=
  ⟨fun x => frameCountEq (n.read x) (l.read x), fun a => (l.value a).length = n.value a,
    polyFrameCountEq n.poly l.poly, fun h => by
      simp [frameCountEq_decode (l.correct h), val_of_decode (n.correct h)]⟩

private def Check.both (p q : Check α) : Check α :=
  ⟨fun x => p.run x && q.run x, fun a => p.spec a ∧ q.spec a,
    IsPolyTime.combine Bool.and p.poly q.poly, fun h => by simp [p.correct h, q.correct h]⟩

private def Check.neg (p : Check α) : Check α :=
  ⟨fun x => !p.run x, fun a => ¬p.spec a, polyNotB p.poly, fun {x _} h => by
    rw [← p.correct h]; cases p.run x <;> decide⟩

private def Check.implies (p q : Check α) : Check α :=
  ⟨fun x => !p.run x || q.run x, fun a => p.spec a → q.spec a,
    IsPolyTime.combine Bool.or (polyNotB p.poly) q.poly, fun {x _} h => by
      rw [← p.correct h, ← q.correct h]
      cases p.run x <;> cases q.run x <;> decide⟩

private theorem pairDecode (x y : Bits) :
    bitDecode (α := α × β) (delimit x ++ y) =
      (bitDecode (α := α) x).bind fun a => (bitDecode (α := β) y).map (a, ·) := by
  have h := decode_pair_isSome (α := α) (β := β) (delimit x ++ y)
  rw [undelimit_delimit, firstFrame_delimit, afterFrame_delimit] at h
  cases hd : bitDecode (α := α × β) (delimit x ++ y) with
  | none =>
    cases hx : bitDecode (α := α) x <;> cases hy : bitDecode (α := β) y <;>
      simp_all
  | some p =>
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, hb⟩ := decode_pair_fields hd
    rw [firstFrame_delimit] at ha
    rw [afterFrame_delimit] at hb
    simp [ha, hb]

private def Check.all (l : Field α (List β)) (p : Check (β × α)) : Check α where
  run x := allF (fun c b => p.run (delimit b ++ c)) x (l.read x)
  spec a := ∀ b ∈ l.value a, p.spec (b, a)
  poly := polyAllF ((polyPack polyAfterFrame polyFirstFrame).comp p.poly) polyId l.poly
  correct {x a} h := by
    classical
    rw [allF_decode (Q := fun b => decide (p.spec (b, a))) (l.correct h)]
    · simp [List.all_eq_true]
    · intro b c hb
      have hp : bitDecode (delimit b ++ x) = some (c, a) := by
        simp only [pairDecode, hb, h, Option.bind_some, Option.map_some]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using p.correct hp)

private def Check.mem (n : Field α ℕ) (l : Field α (List ℕ)) : Check α :=
  (Check.all l (Check.eq Field.left (Field.right.comp n)).neg).neg

private theorem mem_spec (n : Field α ℕ) (l : Field α (List ℕ)) (a : α) :
    (Check.mem n l).spec a ↔ n.value a ∈ l.value a := by
  classical
  change (¬∀ b ∈ l.value a, ¬ b = n.value a) ↔ _
  simp [not_forall]

private def validDomain (d : Field α Domain) (l : Field α (List β)) : Check α :=
  let n := d.comp Field.left
  let indices := d.comp Field.right
  let nz := Check.lt (Field.const 0) n
  (Check.lengthEq l n).both ((nz.implies (Check.mem n.pred indices)).both
    (Check.all indices
      ((Check.lt Field.left (Field.right.comp n)).both
        ((Check.lt (Field.const 0) Field.left).implies
          (Check.mem (Field.left : Field (ℕ × α) ℕ).pred (Field.right.comp indices))))))

private theorem domain_spec (d : Field α Domain) (l : Field α (List β)) (a : α) :
    (validDomain d l).spec a ↔
      (l.value a).length = (d.value a).1 ∧
        ∀ k : ℕ, k ∈ (d.value a).2 ↔ k < (d.value a).1 := by
  change ((l.value a).length = (d.value a).1 ∧
    (0 < (d.value a).1 → (Check.mem _ _).spec a) ∧
    ∀ k ∈ (d.value a).2, k < (d.value a).1 ∧
      (0 < k → (Check.mem _ _).spec (k, a))) ↔ _
  simp only [mem_spec]
  change (_ ∧ (0 < (d.value a).1 → (d.value a).1 - 1 ∈ (d.value a).2) ∧
    ∀ k ∈ (d.value a).2, k < (d.value a).1 ∧
      (0 < k → k - 1 ∈ (d.value a).2)) ↔ _
  constructor
  · rintro ⟨hl, hlast, hprev⟩
    refine ⟨hl, fun k => ⟨fun hk => (hprev k hk).1, fun hk => ?_⟩⟩
    have hc (m : ℕ) (hm : m < (d.value a).1) : (d.value a).1 - (m + 1) ∈ (d.value a).2 := by
      induction m with
      | zero => exact hlast (by omega)
      | succ m ih =>
        have hh := (hprev _ (ih (by omega))).2 (by omega)
        convert hh using 1
    convert hc ((d.value a).1 - (k + 1)) (by omega) using 1
    omega
  · rintro ⟨hl, hr⟩
    exact ⟨hl, fun h => (hr _).mpr (by omega), fun k hk =>
      ⟨(hr _).mp hk, fun h => (hr _).mpr (by have := (hr _).mp hk; omega)⟩⟩

private def machines : Field Input (List (List ℕ)) := Field.left.comp Field.left
private def deadlines : Field Input (List ℕ) := Field.left.comp (Field.right.comp Field.left)
private def arcs : Field Input (List (ℕ × ℕ)) :=
  Field.left.comp (Field.right.comp (Field.right.comp Field.left))
private def limit : Field Input ℕ :=
  Field.left.comp (Field.right.comp (Field.right.comp Field.right))
private def jobs : Field Input Domain := Field.right.comp Field.left
private def stages : Field Input Domain := Field.right.comp (Field.right.comp Field.left)
private def edges : Field Input Domain :=
  Field.right.comp (Field.right.comp (Field.right.comp Field.left))
private def late : Field Input Domain :=
  Field.right.comp (Field.right.comp (Field.right.comp (Field.right.comp Field.left)))
private def times : Field Input (List (List ℕ)) :=
  Field.right.comp (Field.right.comp (Field.right.comp (Field.right.comp Field.right)))

private def indices (d : Field α Domain) : Field α (List ℕ) := d.comp Field.right
private def size (d : Field α Domain) : Field α ℕ := d.comp Field.left

private def atStage (s : Field α ℕ) (x : Field α Input) : Field α (List ℕ) :=
  (x.comp machines).lookup s

private def start (j s : Field α ℕ) (x : Field α Input) : Field α ℕ :=
  ((x.comp times).lookup j).lookup s

private def subsetCheck (l r : Field α (List ℕ)) : Check α :=
  Check.all l (Check.mem Field.left (Field.right.comp r))

private theorem subset_spec (l r : Field α (List ℕ)) (a : α) :
    (subsetCheck l r).spec a ↔ l.value a ⊆ r.value a := by
  change (∀ b ∈ l.value a, (Check.mem _ _).spec (b, a)) ↔ _
  simp only [mem_spec]
  rfl

private def conflict (l r : Field α (List ℕ)) : Check α :=
  (Check.all l (Check.mem Field.left (Field.right.comp r)).neg).neg

private theorem conflict_spec (l r : Field α (List ℕ)) (a : α) :
    (conflict l r).spec a ↔ ∃ m, m ∈ l.value a ∧ m ∈ r.value a := by
  classical
  change (¬∀ b ∈ l.value a, ¬ (Check.mem _ _).spec (b, a)) ↔ _
  simp only [mem_spec, not_forall, not_not]
  change (∃ m, ∃ (_ : m ∈ l.value a), m ∈ r.value a) ↔ _
  exact ⟨fun ⟨m, hl, hr⟩ => ⟨m, hl, hr⟩, fun ⟨m, hl, hr⟩ => ⟨m, hl, hr⟩⟩

private def validStages : Check Input :=
  (Check.lt (Field.const 0) (size stages)).both
    ((Check.all machines (Check.all Field.left (Check.lt Field.left (Field.const 2)))).both
      (Check.all (indices stages) (Check.all (Field.right.comp (indices stages))
        (let t := Field.left
         let s := Field.right.comp Field.left
         let x := Field.right.comp Field.right
         let l := atStage s x
         let r := atStage t x
         ((subsetCheck l r).both (subsetCheck r l)).implies (Check.eq s t)))))

private def validArcs : Check Input :=
  (Check.all arcs
    ((Check.lt (Field.left.comp Field.left) (Field.right.comp (size jobs))).both
      (Check.lt (Field.left.comp Field.right) (Field.right.comp (size jobs))))).both
    (Check.all (indices edges) (Check.all (Field.right.comp (indices edges))
      (let b := Field.left
       let a := Field.right.comp Field.left
       let x := Field.right.comp Field.right
       let p := (x.comp arcs).lookup a
       let q := (x.comp arcs).lookup b
       (Check.eq a b).neg.implies
         ((Check.eq (p.comp Field.left) (q.comp Field.left)).neg.both
           (Check.eq (p.comp Field.right) (q.comp Field.right)).neg))))

private def validTimes : Check Input :=
  (Check.lengthEq times (size jobs)).both
    (Check.all times (Check.lengthEq Field.left (Field.right.comp (size stages))))

private def stageOrder : Check Input :=
  Check.all (indices jobs) (Check.all (Field.right.comp (indices stages))
    (let s := Field.left
     let j := Field.right.comp Field.left
     let x := Field.right.comp Field.right
     (Check.lt (Field.const 0) s).implies (Check.lt (start j s.pred x) (start j s x))))

private def machineOrder : Check Input :=
  Check.all (indices jobs) (Check.all (Field.right.comp (indices stages))
    (Check.all (Field.right.comp (Field.right.comp (indices jobs)))
      (Check.all (Field.right.comp (Field.right.comp (Field.right.comp (indices stages))))
        (let t := Field.left
         let k := Field.right.comp Field.left
         let s := Field.right.comp (Field.right.comp Field.left)
         let j := Field.right.comp (Field.right.comp (Field.right.comp Field.left))
         let x := Field.right.comp (Field.right.comp (Field.right.comp Field.right))
         (((Check.eq j k).both (Check.eq s t)).neg.both
           (conflict (atStage s x) (atStage t x))).implies
             (Check.eq (start j s x) (start k t x)).neg))))

private def arcOrder : Check Input :=
  Check.all arcs (Check.all (Field.right.comp (indices stages))
    (Check.all (Field.right.comp (Field.right.comp (indices stages)))
      (let t := Field.left
       let s := Field.right.comp Field.left
       let a := Field.right.comp (Field.right.comp Field.left)
       let x := Field.right.comp (Field.right.comp Field.right)
       Check.lt (start (a.comp Field.left) s x) (start (a.comp Field.right) t x))))

private def lateCheck : Check Input :=
  (Check.lengthEq (indices late) (size late)).both
    ((Check.lt limit (size late)).neg.both
      (Check.all (indices jobs) (Check.all (Field.right.comp (indices stages))
        (let s := Field.left
         let j := Field.right.comp Field.left
         let x := Field.right.comp Field.right
         (Check.lt (start j s x) ((x.comp deadlines).lookup j)).neg.implies
           (Check.mem j (x.comp (indices late)))))))

private def checks : Check Input :=
  (validDomain jobs deadlines).both ((validDomain stages machines).both
    ((validDomain edges arcs).both (validStages.both (validArcs.both
      (validTimes.both (stageOrder.both (machineOrder.both (arcOrder.both lateCheck))))))))

private def verifyRaw (x : Bits) : Bool :=
  (bitDecode (α := Input) x).isSome && checks.run x

private def verify (q : Bits × Bits) : Bool := verifyRaw (delimit q.1 ++ q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hd : PolyDecodable Domain := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list polyDecodable_nat)
  have hl := polyDecodable_list polyDecodable_nat
  have hll := polyDecodable_list hl
  have ha := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hll (polyDecodable_prod hl (polyDecodable_prod ha polyDecodable_nat))
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod hd
      (polyDecodable_prod hd (polyDecodable_prod hd (polyDecodable_prod hd hll)))
  have hp : IsPolyTime verifyRaw := IsPolyTime.combine Bool.and
    (polyDecodable_prod hi hc id polyId) checks.poly
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  apply polyEncoded ((polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)).comp
    (hp.comp (show IsPolyTime (fun b => [b]) from isPolyTime_singleton)))
  rintro ⟨x, w⟩
  change [verifyRaw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))] = [verify (x, w)]
  simp [verify, unframeBits_encode]

private theorem onIndices {l : List ℕ} {n : ℕ} (hl : ∀ k, k ∈ l ↔ k < n)
    {P : ℕ → Prop} : (∀ k ∈ l, P k) ↔ ∀ j : Fin n, P j :=
  ⟨fun h j => h j ((hl j).mpr j.isLt), fun h k hk => h ⟨k, (hl k).mp hk⟩⟩

private def listAt {β : Type} [Inhabited β] (l : List β) (j : ℕ) : β := l[j]?.getD default

private theorem listAt_eq {β : Type} [Inhabited β] (l : List β) (j : Fin l.length) :
    listAt l j = l.get j := by simp [listAt]

private theorem validStages_iff (i : Instance) (w : Certificate)
    (hn : i.1.length = w.2.1.1) (hs : ∀ k, k ∈ w.2.1.2 ↔ k < i.1.length) :
    validStages.spec (i, w) ↔ StagesWellFormed 2 i.1 := by
  classical
  simp only [validStages, Check.both, Check.all, Check.lt, Check.implies, Check.eq, subset_spec]
  change (0 < w.2.1.1 ∧ (∀ l ∈ i.1, ∀ m ∈ l, m < 2) ∧
    ∀ s ∈ w.2.1.2, ∀ t ∈ w.2.1.2,
      (listAt i.1 s ⊆ listAt i.1 t ∧ listAt i.1 t ⊆ listAt i.1 s) → s = t) ↔ _
  simp only [← hn, onIndices hs, listAt_eq, StagesWellFormed, List.length_pos_iff]
  have eqSets (s t : Fin i.1.length) :
      (i.1.get s ⊆ i.1.get t ∧ i.1.get t ⊆ i.1.get s) ↔
        (i.1.get s).toFinset = (i.1.get t).toFinset := by
    constructor
    · intro h
      ext m
      simp only [List.mem_toFinset]
      exact ⟨fun hm => h.1 hm, fun hm => h.2 hm⟩
    · intro h
      constructor <;> intro m hm
      · rw [← List.mem_toFinset, ← h]
        simpa using hm
      · rw [← List.mem_toFinset, h]
        simpa using hm
  constructor
  · rintro ⟨hne, hb, hd⟩
    refine ⟨hne, hb, List.nodup_iff_injective_get.mpr ?_⟩
    intro s t h
    let s' : Fin i.1.length := ⟨s.val, by simpa using s.isLt⟩
    let t' : Fin i.1.length := ⟨t.val, by simpa using t.isLt⟩
    apply Fin.ext
    apply hd s' t'
    apply (eqSets s' t').mpr
    simpa [List.get_eq_getElem, s', t'] using h
  · rintro ⟨hne, hb, hd⟩
    refine ⟨hne, hb, fun s t h => ?_⟩
    let s' : Fin (i.1.map List.toFinset).length := ⟨s.val, by simp⟩
    let t' : Fin (i.1.map List.toFinset).length := ⟨t.val, by simp⟩
    have he : (i.1.map List.toFinset).get s' = (i.1.map List.toFinset).get t' := by
      simpa [List.get_eq_getElem, s', t'] using (eqSets s t).mp h
    exact congrArg (fun x : Fin (i.1.map List.toFinset).length => x.val)
      ((List.nodup_iff_injective_get.mp hd) he)

private theorem validArcs_iff (i : Instance) (w : Certificate)
    (hn : i.2.1.length = w.1.1) (ha : ∀ k, k ∈ w.2.2.1.2 ↔ k < i.2.2.1.length) :
    validArcs.spec (i, w) ↔
      i.2.2.1.Nodup ∧ (∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) ∧
        (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.1 = b.1 → a = b) ∧
        (∀ a ∈ i.2.2.1, ∀ b ∈ i.2.2.1, a.2 = b.2 → a = b) := by
  classical
  simp only [validArcs, Check.both, Check.all, Check.lt, Check.implies, Check.eq, Check.neg]
  change ((∀ a ∈ i.2.2.1, a.1 < w.1.1 ∧ a.2 < w.1.1) ∧
    ∀ a ∈ w.2.2.1.2, ∀ b ∈ w.2.2.1.2, a ≠ b →
      (listAt i.2.2.1 a).1 ≠ (listAt i.2.2.1 b).1 ∧
      (listAt i.2.2.1 a).2 ≠ (listAt i.2.2.1 b).2) ↔ _
  simp only [← hn, onIndices ha, listAt_eq, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨hb, hi⟩
    have h₁ (a b : Fin i.2.2.1.length) (h : (i.2.2.1.get a).1 = (i.2.2.1.get b).1) :
        a = b := Fin.ext (by by_contra hne; exact (hi a b hne).1 h)
    have h₂ (a b : Fin i.2.2.1.length) (h : (i.2.2.1.get a).2 = (i.2.2.1.get b).2) :
        a = b := Fin.ext (by by_contra hne; exact (hi a b hne).2 h)
    refine ⟨fun a b h => h₁ a b (congrArg Prod.fst h), hb, ?_, ?_⟩
    · rintro a ha b hb h
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      rw [h₁ j k h]
    · rintro a ha b hb h
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      rw [h₂ j k h]
  · rintro ⟨hnd, hb, h₁, h₂⟩
    refine ⟨hb, fun a b h => ⟨?_, ?_⟩⟩ <;> intro he
    · exact h (congrArg Fin.val (hnd (h₁ _ (List.get_mem _ a) _ (List.get_mem _ b) he)))
    · exact h (congrArg Fin.val (hnd (h₂ _ (List.get_mem _ a) _ (List.get_mem _ b) he)))

private def startAt (w : Certificate) (j s : ℕ) : ℕ :=
  listAt (listAt w.2.2.2.2 j) s

private theorem validTimes_iff (i : Instance) (w : Certificate)
    (hn : i.2.1.length = w.1.1) (hr : i.1.length = w.2.1.1) :
    validTimes.spec (i, w) ↔ w.2.2.2.2.length = i.2.1.length ∧
      ∀ row ∈ w.2.2.2.2, row.length = i.1.length := by
  change (w.2.2.2.2.length = w.1.1 ∧ ∀ row ∈ w.2.2.2.2, row.length = w.2.1.1) ↔ _
  rw [← hn, ← hr]

private theorem stageOrder_iff (i : Instance) (w : Certificate)
    (hj : ∀ k, k ∈ w.1.2 ↔ k < i.2.1.length) (hs : ∀ k, k ∈ w.2.1.2 ↔ k < i.1.length) :
    stageOrder.spec (i, w) ↔
      ∀ (j : Fin i.2.1.length) (s : Fin i.1.length) (_h : s.val + 1 < i.1.length),
        startAt w j s + 1 ≤ startAt w j (s.val + 1) := by
  change (∀ j ∈ w.1.2, ∀ s ∈ w.2.1.2, 0 < s → startAt w j (s - 1) < startAt w j s) ↔ _
  simp only [onIndices hj, onIndices hs]
  constructor
  · intro h j s hs
    have h' := h j ⟨s.val + 1, hs⟩ (Nat.succ_pos s.val)
    change startAt w j (s.val + 1 - 1) < startAt w j (s.val + 1) at h'
    simpa only [Nat.add_sub_cancel] using Nat.succ_le_of_lt h'
  · intro h j s hs
    change 0 < s.val at hs
    have hlt : s.val - 1 < i.1.length := by have := s.isLt; omega
    have he : s.val - 1 + 1 = s.val := by omega
    have hnext : s.val - 1 + 1 < i.1.length := he.symm ▸ s.isLt
    have h' := h j ⟨s.val - 1, hlt⟩ hnext
    change startAt w j (s.val - 1) + 1 ≤ startAt w j (s.val - 1 + 1) at h'
    rwa [he] at h'

private theorem machineOrder_iff (i : Instance) (w : Certificate)
    (hj : ∀ k, k ∈ w.1.2 ↔ k < i.2.1.length) (hs : ∀ k, k ∈ w.2.1.2 ↔ k < i.1.length) :
    machineOrder.spec (i, w) ↔
      ∀ (j : Fin i.2.1.length) (s : Fin i.1.length) (k : Fin i.2.1.length) (t : Fin i.1.length),
        (j, s) ≠ (k, t) → (∃ m, m ∈ i.1.get s ∧ m ∈ i.1.get t) →
          Disjoint (Finset.Ico (startAt w j s) (startAt w j s + 1))
            (Finset.Ico (startAt w k t) (startAt w k t + 1)) := by
  simp only [machineOrder, Check.all, Check.implies, Check.neg, Check.both, Check.eq, conflict_spec]
  change (∀ j ∈ w.1.2, ∀ s ∈ w.2.1.2, ∀ k ∈ w.1.2, ∀ t ∈ w.2.1.2,
    (¬(j = k ∧ s = t)) ∧ (∃ m, m ∈ listAt i.1 s ∧ m ∈ listAt i.1 t) →
      startAt w j s ≠ startAt w k t) ↔ _
  simp only [onIndices hj, onIndices hs, listAt_eq, Ne, Prod.mk.injEq, Fin.ext_iff,
    Nat.Ico_succ_singleton, Finset.disjoint_singleton, and_imp]

private theorem arcOrder_iff (i : Instance) (w : Certificate)
    (hs : ∀ k, k ∈ w.2.1.2 ↔ k < i.1.length)
    (hb : ∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length) :
    arcOrder.spec (i, w) ↔
      ∀ (j k : Fin i.2.1.length), UnitFlowShopPrecedenceMakespan.Prec i.2.2.1 j k →
        ∀ t : Fin i.1.length,
          completionTime (fun _ _ => 1) (fun j (s : Fin i.1.length) => startAt w j s) j ≤
            startAt w k t := by
  change (∀ a ∈ i.2.2.1, ∀ s ∈ w.2.1.2, ∀ t ∈ w.2.1.2, startAt w a.1 s < startAt w a.2 t) ↔ _
  simp only [onIndices hs, completionTime, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h j k ha t s
    exact h (j, k) ha s t
  · intro h a ha s t
    exact h ⟨a.1, (hb a ha).1⟩ ⟨a.2, (hb a ha).2⟩ ha t s

private theorem noCycle (i : Instance) {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    (hs : 0 < i.1.length)
    (hb : ∀ a ∈ i.2.2.1, a.1 < i.2.1.length ∧ a.2 < i.2.1.length)
    (hσ : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ) :
    ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j := by
  let time (j : ℕ) := if h : j < i.2.1.length then σ ⟨j, h⟩ ⟨0, hs⟩ else 0
  have step (j k : ℕ) (h : (j, k) ∈ i.2.2.1) : time j < time k := by
    obtain ⟨hj, hk⟩ := hb (j, k) h
    have h₁ := hσ.2 ⟨j, hj⟩ ⟨k, hk⟩ h ⟨0, hs⟩
    have h₂ : σ ⟨j, hj⟩ ⟨0, hs⟩ + 1 ≤ completionTime (fun _ _ => 1) σ ⟨j, hj⟩ :=
      Finset.le_sup (f := fun s => σ ⟨j, hj⟩ s + 1) (Finset.mem_univ (⟨0, hs⟩ : Fin i.1.length))
    simpa [time, hj, hk] using h₂.trans h₁
  have path {j k : ℕ} (h : Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j k) :
      time j < time k := by
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact ih.trans (step _ _ h)
  exact fun j h => (lt_irrefl (time j)) (path h)

private def lateJobs (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ) :
    Finset (Fin i.2.1.length) :=
  Finset.univ.filter fun j => i.2.1.get j < completionTime (fun _ _ => 1) σ j

private theorem lateCheck_iff (i : Instance) (w : Certificate)
    (hj : ∀ k, k ∈ w.1.2 ↔ k < i.2.1.length) (hs : ∀ k, k ∈ w.2.1.2 ↔ k < i.1.length) :
    lateCheck.spec (i, w) ↔
      w.2.2.2.1.2.length = w.2.2.2.1.1 ∧ w.2.2.2.1.1 ≤ i.2.2.2 ∧
        ∀ j ∈ lateJobs i (fun j s => startAt w j s), j.val ∈ w.2.2.2.1.2 := by
  classical
  simp only [lateCheck, Check.both, Check.lengthEq, Check.neg, Check.lt, Check.all,
    Check.implies, mem_spec]
  change (w.2.2.2.1.2.length = w.2.2.2.1.1 ∧ ¬i.2.2.2 < w.2.2.2.1.1 ∧
    ∀ j ∈ w.1.2, ∀ s ∈ w.2.1.2, ¬startAt w j s < listAt i.2.1 j → j ∈ w.2.2.2.1.2) ↔ _
  simp only [onIndices hj, onIndices hs, listAt_eq, not_lt, lateJobs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hlate (j : Fin i.2.1.length) :
      i.2.1.get j < completionTime (fun _ _ => 1) (fun j (s : Fin i.1.length) => startAt w j s) j ↔
        ∃ s : Fin i.1.length, i.2.1.get j ≤ startAt w j s := by
    rw [← not_le, completionTime, Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_implies, not_forall, not_le]
    constructor <;> rintro ⟨s, h⟩ <;> exact ⟨s, by omega⟩
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, ?_⟩
    intro j hj
    obtain ⟨s, hs⟩ := (hlate j).mp hj
    exact h₃ j s hs
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, fun j s hs => h₃ j ((hlate j).mpr ⟨s, hs⟩)⟩

private theorem late_card_le (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (l : List ℕ) (h : ∀ j ∈ lateJobs i σ, j.val ∈ l) : (lateJobs i σ).card ≤ l.length := by
  classical
  have he : (lateJobs i σ).card = ((lateJobs i σ).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [he]
  exact (Finset.card_le_card (show (lateJobs i σ).image Fin.val ⊆ l.toFinset from by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    simpa using h j hj)).trans (List.toFinset_card_le l)

private theorem verify_iff {a b : Bits} {i : Instance} {w : Certificate}
    (ha : bitDecode a = some i) (hb : bitDecode b = some w) :
    verify (a, b) = true ↔ checks.spec (i, w) := by
  have hd : bitDecode (α := Input) (delimit a ++ b) = some (i, w) := by
    simp [pairDecode, ha, hb]
  simpa [verify, verifyRaw, hd] using checks.correct hd

private theorem sound {i : Instance} {w : Certificate} (h : checks.spec (i, w)) :
    WellFormed i ∧ MPTFlowShopTwoMachinesUnitChainsLateJobsFeasible i := by
  rcases h with ⟨hj, hs, he, hv, ha, _, ho, hm, hp, hk⟩
  obtain ⟨hn, hj⟩ := (domain_spec jobs deadlines (i, w)).mp hj
  obtain ⟨hr, hs⟩ := (domain_spec stages machines (i, w)).mp hs
  obtain ⟨he, hec⟩ := (domain_spec edges arcs (i, w)).mp he
  change i.2.2.1.length = w.2.2.1.1 at he
  change (∀ k, k ∈ w.2.2.1.2 ↔ k < w.2.2.1.1) at hec
  rw [← he] at hec
  change i.2.1.length = w.1.1 at hn
  change i.1.length = w.2.1.1 at hr
  change (∀ k, k ∈ w.1.2 ↔ k < w.1.1) at hj
  change (∀ k, k ∈ w.2.1.2 ↔ k < w.2.1.1) at hs
  rw [← hn] at hj
  rw [← hr] at hs
  obtain ⟨hnd, hb, hsrc, hdst⟩ := (validArcs_iff i w hn hec).mp ha
  have hw := (validStages_iff i w hr hs).mp hv
  let σ : Fin i.2.1.length → Fin i.1.length → ℕ := fun j s => startAt w j s
  have hσ : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ :=
    ⟨⟨(stageOrder_iff i w hj hs).mp ho, (machineOrder_iff i w hj hs).mp hm⟩,
      (arcOrder_iff i w hs hb).mp hp⟩
  obtain ⟨hk₁, hk₂, hlate⟩ := (lateCheck_iff i w hj hs).mp hk
  have hl := late_card_le i σ _ hlate
  exact ⟨⟨hw, hnd, hb, hsrc, hdst, noCycle i (List.length_pos_iff.mpr hw.1) hb hσ⟩,
    σ, hσ, hl.trans (hk₁.trans_le hk₂)⟩

-- Ranking the occupied times preserves strict order and never delays an operation.
private theorem compress (i : Instance) {σ : Fin i.2.1.length → Fin i.1.length → ℕ}
    (hσ : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ) :
    ∃ τ : Fin i.2.1.length → Fin i.1.length → ℕ,
      IsMPTPrecedenceSchedule i.1 i.2.2.1 τ ∧
      (∀ j s, τ j s < i.2.1.length * i.1.length) ∧
      lateJobs i τ ⊆ lateJobs i σ := by
  classical
  let timesUsed := (Finset.univ : Finset (Fin i.2.1.length × Fin i.1.length)).image
    (fun p => σ p.1 p.2)
  let before (t : ℕ) := timesUsed.filter (· < t)
  let rank (t : ℕ) := (before t).card
  have occupied (j : Fin i.2.1.length) (s : Fin i.1.length) : σ j s ∈ timesUsed :=
    Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
  have earlier {a b : ℕ} (ha : a ∈ timesUsed) (h : a < b) : rank a < rank b := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      have hx := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx.1, hx.2.trans h⟩
    · intro he
      have : a ∈ before b := Finset.mem_filter.mpr ⟨ha, h⟩
      rw [← he] at this
      exact (lt_irrefl a) (Finset.mem_filter.mp this).2
  have rankNe {a b : ℕ} (ha : a ∈ timesUsed) (hb : b ∈ timesUsed) (h : a ≠ b) :
      rank a ≠ rank b := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (earlier ha h).ne
    · exact (earlier hb h).ne'
  let τ (j : Fin i.2.1.length) (s : Fin i.1.length) := rank (σ j s)
  have hbound (j : Fin i.2.1.length) (s : Fin i.1.length) :
      τ j s < i.2.1.length * i.1.length := by
    have hcard : timesUsed.card ≤ i.2.1.length * i.1.length := by
      simpa using (Finset.card_image_le (s := (Finset.univ :
        Finset (Fin i.2.1.length × Fin i.1.length))) (f := fun p => σ p.1 p.2))
    apply LT.lt.trans_le _ hcard
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have h : σ j s ∈ before (σ j s) := he ▸ occupied j s
    exact (lt_irrefl _) (Finset.mem_filter.mp h).2
  have htime (j : Fin i.2.1.length) (s : Fin i.1.length) : τ j s ≤ σ j s := by
    change (before (σ j s)).card ≤ σ j s
    calc
      (before (σ j s)).card ≤ (Finset.range (σ j s)).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      _ = σ j s := Finset.card_range _
  refine ⟨τ, ⟨⟨?_, ?_⟩, ?_⟩, hbound, ?_⟩
  · intro j s hs
    exact earlier (occupied j s) (hσ.1.1 j s hs)
  · intro j s k t hne hconf
    have h := hσ.1.2 j s k t hne hconf
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h ⊢
    exact rankNe (occupied j s) (occupied k t) h
  · intro j k ha t
    apply Finset.sup_le_iff.mpr
    intro s _
    have h : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ s)
    exact earlier (occupied j s) (h.trans (hσ.2 j k ha t))
  · intro j hj
    simp only [lateJobs, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (Finset.sup_mono_fun fun s _ => Nat.add_le_add_right (htime j s) 1)

private def rangeDomain (n : ℕ) : Domain := (n, List.range n)

private noncomputable def certificate (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ) :
    Certificate :=
  (rangeDomain i.2.1.length, rangeDomain i.1.length, rangeDomain i.2.2.1.length,
    ((lateJobs i σ).card, (lateJobs i σ).toList.map Fin.val),
    List.ofFn fun j => List.ofFn (σ j))

private theorem certificate_time (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (j : Fin i.2.1.length) (s : Fin i.1.length) :
    startAt (certificate i σ) j s = σ j s := by
  simp [startAt, certificate, listAt, j.isLt, s.isLt]

private theorem certificate_checks (i : Instance) (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (hi : WellFormed i) (hσ : IsMPTPrecedenceSchedule i.1 i.2.2.1 σ)
    (hk : (lateJobs i σ).card ≤ i.2.2.2) : checks.spec (i, certificate i σ) := by
  let w := certificate i σ
  have hj : ∀ k, k ∈ w.1.2 ↔ k < i.2.1.length := fun _ => List.mem_range
  have hs : ∀ k, k ∈ w.2.1.2 ↔ k < i.1.length := fun _ => List.mem_range
  have he : ∀ k, k ∈ w.2.2.1.2 ↔ k < i.2.2.1.length := fun _ => List.mem_range
  have ht : (fun (j : Fin i.2.1.length) (s : Fin i.1.length) => startAt w j s) = σ :=
    funext fun j => funext fun s => certificate_time i σ j s
  refine ⟨(domain_spec jobs deadlines _).mpr ⟨rfl, hj⟩,
    (domain_spec stages machines _).mpr ⟨rfl, hs⟩,
    (domain_spec edges arcs _).mpr ⟨rfl, he⟩, (validStages_iff i w rfl hs).mpr hi.1,
    (validArcs_iff i w rfl he).mpr ⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1⟩,
    (validTimes_iff i w rfl rfl).mpr ?_, (stageOrder_iff i w hj hs).mpr ?_,
    (machineOrder_iff i w hj hs).mpr ?_, (arcOrder_iff i w hs hi.2.2.1).mpr ?_,
    (lateCheck_iff i w hj hs).mpr ?_⟩
  · refine ⟨by simp [w, certificate], ?_⟩
    intro row hrow
    change row ∈ List.ofFn (fun j => List.ofFn (σ j)) at hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp
  · intro j s h
    exact (certificate_time i σ j s).symm ▸
      (certificate_time i σ j ⟨s.val + 1, h⟩).symm ▸ hσ.1.1 j s h
  · intro j s k t hne hc
    simpa only [w, certificate_time] using hσ.1.2 j s k t hne hc
  · simpa only [ht, w, certificate_time] using hσ.2
  · refine ⟨by simp [w, certificate], hk, ?_⟩
    rw [ht]
    intro j hj
    exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩

private theorem lenPair (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp [length_delimit]

private theorem lenList (k : ℕ) (l : List α) (h : ∀ a ∈ l, (bitEncode a).length ≤ k) :
    (bitEncode l).length ≤ l.length * (2 * k + 1) := by
  induction l with
  | nil => change 0 ≤ 0 * _; simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    have he := Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1
    exact ((Nat.add_le_add he hl).trans_eq (Nat.add_comm _ _)).trans_eq (Nat.succ_mul _ _).symm

private theorem lenNat {n m : ℕ} (h : n ≤ m) : (bitEncode n).length ≤ m + 1 := by
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact h.trans_lt ((Nat.lt_succ_self m).trans (Nat.lt_two_pow_self))

private theorem certificate_bound {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (σ : Fin i.2.1.length → Fin i.1.length → ℕ)
    (hσ : ∀ j s, σ j s < i.2.1.length * i.1.length) :
    (bitEncode (certificate i σ)).length ≤ 100 * (x.length + 1) ^ 4 := by
  let B := x.length + 1
  have hB : 1 ≤ B := by omega
  have hs : i.1.length ≤ B := (decoded_fst_list_length_le hx).trans (by omega)
  have hj : i.2.1.length ≤ B := (decoded_middle_list_length_le hx).trans (by omega)
  have he : i.2.2.1.length ≤ B := by
    obtain ⟨p, r, hrx, _, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have h : i.2.2.1.length ≤ r.length := decoded_middle_list_length_le hr
    simp only [hrx, List.length_append, length_delimit, B]
    omega
  have hL : (lateJobs i σ).card ≤ i.2.1.length := by
    simpa using (Finset.card_le_univ (lateJobs i σ))
  have hN {n : ℕ} (hn : n ≤ B) : (bitEncode n).length ≤ 2 * B := by
    have := lenNat hn
    omega
  have hD (l : List ℕ) (n : ℕ) (hl : l.length ≤ B) (hn : n ≤ B) (ha : ∀ a ∈ l, a ≤ B) :
      (bitEncode (n, l)).length ≤ 10 * B ^ 2 := by
    have h := (lenList (2 * B) l (fun a ha' => hN (ha a ha'))).trans (Nat.mul_le_mul_right _ hl)
    rw [lenPair]
    nlinarith [hN hn, Nat.le_self_pow (by decide : 2 ≠ 0) B]
  have hR (n : ℕ) (h : n ≤ B) : (bitEncode (rangeDomain n)).length ≤ 10 * B ^ 2 := by
    apply hD _ _ (by simpa) h
    exact fun a ha => (List.mem_range.mp ha).le.trans h
  have hT (j : Fin i.2.1.length) : (bitEncode (List.ofFn (σ j))).length ≤ 5 * B ^ 3 := by
    have h := lenList (B ^ 2 + 1) (List.ofFn (σ j)) (by
      intro a ha
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
      apply lenNat
      exact (hσ j s).le.trans (by simpa [pow_two] using Nat.mul_le_mul hj hs))
    simp only [List.length_ofFn] at h
    have hh := h.trans (Nat.mul_le_mul_right _ hs)
    nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) B]
  have hTT := lenList (5 * B ^ 3) (List.ofFn fun j => List.ofFn (σ j)) (by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact hT j)
  simp only [List.length_ofFn] at hTT
  have hTT := hTT.trans (Nat.mul_le_mul_right _ hj)
  have hLate : (bitEncode ((lateJobs i σ).card, (lateJobs i σ).toList.map Fin.val)).length ≤
      10 * B ^ 2 := by
    apply hD _ _ (by simpa using hL.trans hj) (hL.trans hj)
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact j.isLt.le.trans hj
  have hp : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by decide)
  change (bitEncode (certificate i σ)).length ≤ 100 * B ^ 4
  simp only [certificate, lenPair]
  rw [lenPair] at hLate
  nlinarith [hR _ hj, hR _ hs, hR _ he, Nat.le_self_pow (by decide : 4 ≠ 0) B]

private theorem membership : mptFlowShopTwoMachinesUnitChainsLateJobsDec ∈ ComplexityTheory.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 4, verify, polyVerify, ?_⟩
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  cases hx : bitDecode (α := Instance) x with
  | none =>
    simp [mptFlowShopTwoMachinesUnitChainsLateJobsDec, hx, verify, verifyRaw, pairDecode]
  | some i =>
    simp only [mptFlowShopTwoMachinesUnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, σ, hσ, hk⟩
      obtain ⟨τ, ht, hb, hl⟩ := compress i hσ
      refine ⟨bitEncode (certificate i τ), certificate_bound hx τ hb, ?_⟩
      exact (verify_iff hx (bitDecode_bitEncode _)).mpr
        (certificate_checks i τ hi ht ((Finset.card_le_card hl).trans hk))
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := Certificate) w with
      | none => simp [verify, verifyRaw, pairDecode, hx, hd] at hw
      | some c => exact sound ((verify_iff hx hd).mp hw)

end Helpers

/-- **MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mptFlowShopTwoMachinesUnitChainsLateJobs_mem_NP :
    mptFlowShopTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP
    := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs
