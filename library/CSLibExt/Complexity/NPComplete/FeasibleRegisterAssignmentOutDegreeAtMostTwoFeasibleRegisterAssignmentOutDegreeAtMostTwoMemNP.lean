/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Feasible register assignment with out-degree at most two belongs to NP

* `feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP` proves membership in NP using the
  vertex order and the successive live sets as a certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

section Helpers

open BitstringEncoding ComplexityTheory Computability
open FeasibleRegisterAssignment (FeasibleRegisterAssignmentInstance
  FeasibleRegisterAssignmentFeasible toRegisterSufficiency)
open RegisterSufficiency (Graph)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool

private theorem poly_id : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩

/-- A projection or lookup on encoded data with its decoded interpretation. -/
private structure Read (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  raw : Bits → Bits
  poly : IsPolyTime raw
  value : α → β
  correct : ∀ {x a}, bitDecode x = some a → bitDecode (raw x) = some (value a)

/-- A polynomial-time test with its specification on successfully decoded inputs. -/
private structure Test (α : Type) [BitstringEncoding α] where
  raw : Bits → Bool
  poly : IsPolyTime raw
  holds : α → Prop
  correct : ∀ {x a}, bitDecode x = some a → (raw x = true ↔ holds a)

namespace Read

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private def self : Read α α := ⟨id, poly_id, id, fun h => h⟩

private def fixed (b : β) : Read α β :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => b, fun _ => bitDecode_bitEncode b⟩

private def on (f : Read β γ) (r : Read α β) : Read α γ :=
  ⟨f.raw ∘ r.raw, r.poly.comp f.poly, f.value ∘ r.value, fun h => f.correct (r.correct h)⟩

private def fst (r : Read α (β × γ)) : Read α β :=
  ⟨firstFrame ∘ r.raw, r.poly.comp polyFirstFrame, Prod.fst ∘ r.value,
    fun h => (decode_pair_fields (r.correct h)).1⟩

private def snd (r : Read α (β × γ)) : Read α γ :=
  ⟨afterFrame ∘ r.raw, r.poly.comp polyAfterFrame, Prod.snd ∘ r.value,
    fun h => (decode_pair_fields (r.correct h)).2⟩

private def lift (r : Read α β) : Read (α × γ) β := r.on (self.fst)

private def item : Read (α × β) β := self.snd

private def get (xs : Read α (List β)) (j : Read α ℕ) (d : β) : Read α β where
  raw s := if frameLt (j.raw s) (xs.raw s) then frameAt (j.raw s) (xs.raw s) else bitEncode d
  poly := polyIte (polyFrameLt j.poly xs.poly) (polyFrameAt j.poly xs.poly) (polyConst _)
  value s := (xs.value s).getD (j.value s) d
  correct := by
    intro s a h
    have hj : decodeNat (j.raw s) = j.value a := Option.some.inj (j.correct h)
    simp only [frameLt_decode (xs.correct h), hj, decide_eq_true_eq]
    split
    · rename_i hi
      rw [List.getD_eq_getElem _ _ hi]
      have hi' : decodeNat (j.raw s) < (xs.value a).length := by simpa only [hj] using hi
      simpa only [hj] using frameAt_decode (xs.correct h) hi'
    · rename_i hi
      rw [List.getD_eq_default _ _ (by omega)]
      exact bitDecode_bitEncode d

private def incStep (carry bit : Bool) : Bool × Bits :=
  (carry && bit, [bit ^^ carry])

private def incFinish (carry : Bool) : Bits := if carry then [true] else []

private theorem scan_inc_false (x : Bits) : scan incStep incFinish false x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [scan, incStep, ih]

private theorem scan_inc_encode (n : ℕ) :
    scan incStep incFinish true (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · rw [TM2Recursive.encodeNat_eq_cons hn,
        TM2Recursive.encodeNat_eq_cons (show n + 1 ≠ 0 by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hd : (n + 1) / 2 = n / 2 := by omega
        have hm : (n + 1) % 2 = 1 := by omega
        simp [h, hd, hm, scan, incStep, scan_inc_false]
      · have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        have hm : (n + 1) % 2 = 0 := by omega
        simp [h, hd, hm, scan, incStep, ih (n / 2) (by omega)]

private def succ (r : Read α ℕ) : Read α ℕ where
  raw := scan incStep incFinish true ∘ Cslib.Complexity.FramedCNF.normalizeNat ∘ r.raw
  poly := (r.poly.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyScan _ _ _)
  value a := r.value a + 1
  correct := by
    intro s a h
    have he : decodeNat (r.raw s) = r.value a := Option.some.inj (r.correct h)
    simp only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      scan_inc_encode, he]
    exact bitDecode_bitEncode _

end Read

namespace Test

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def conj (p q : Test α) : Test α :=
  ⟨fun x => p.raw x && q.raw x, combine Bool.and p.poly q.poly,
    fun a => p.holds a ∧ q.holds a,
    fun h => by rw [Bool.and_eq_true, p.correct h, q.correct h]⟩

private def disj (p q : Test α) : Test α :=
  ⟨fun x => p.raw x || q.raw x, combine Bool.or p.poly q.poly,
    fun a => p.holds a ∨ q.holds a,
    fun h => by rw [Bool.or_eq_true, p.correct h, q.correct h]⟩

private def neg (p : Test α) : Test α :=
  ⟨fun x => !p.raw x, polyNotB p.poly, fun a => ¬ p.holds a,
    fun h => by rw [Bool.not_eq_true', ← Bool.not_eq_true, p.correct h]⟩

private def implies (p q : Test α) : Test α :=
  ⟨(p.neg.disj q).raw, (p.neg.disj q).poly, fun a => p.holds a → q.holds a,
    fun h => (p.neg.disj q).correct h |>.trans (by
      classical
      change (¬ _ ∨ _) ↔ _
      tauto)⟩

private def eqNat (r s : Read α ℕ) : Test α :=
  ⟨fun x => decide (decodeNat (r.raw x) = decodeNat (s.raw x)), polyNatEq r.poly s.poly,
    fun a => r.value a = s.value a,
    fun h => by rw [decide_eq_true_eq, Option.some.inj (r.correct h),
      Option.some.inj (s.correct h)]⟩

private def lt (r s : Read α ℕ) : Test α :=
  ⟨fun x => decide (decodeNat (r.raw x) < decodeNat (s.raw x)), polyNatLt r.poly s.poly,
    fun a => r.value a < s.value a,
    fun h => by rw [decide_eq_true_eq, Option.some.inj (r.correct h),
      Option.some.inj (s.correct h)]⟩

private def count (xs : Read α (List β)) (n : Read α ℕ) : Test α :=
  ⟨fun x => frameCountEq (n.raw x) (xs.raw x), polyFrameCountEq n.poly xs.poly,
    fun a => (xs.value a).length = n.value a,
    fun h => by rw [frameCountEq_decode (xs.correct h), decide_eq_true_eq,
      Option.some.inj (n.correct h)]⟩

private def inRange (n : Read α ℕ) (xs : Read α (List β)) : Test α :=
  ⟨fun x => frameLt (n.raw x) (xs.raw x), polyFrameLt n.poly xs.poly,
    fun a => n.value a < (xs.value a).length,
    fun h => by rw [frameLt_decode (xs.correct h), decide_eq_true_eq,
      Option.some.inj (n.correct h)]⟩

private theorem decode_pack {x y : Bits} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (l, r) =>
      match bitDecode (α := α) l, bitDecode (α := β) r with
      | some a', some b' => some (a', b')
      | _, _ => none) = some (a, b)
  simp [undelimit_delimit, hx, hy]

private def all (xs : Read α (List β)) (p : Test (α × β)) : Test α where
  raw x := allF (fun c b => p.raw (delimit c ++ b)) x (xs.raw x)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp p.poly) poly_id xs.poly
  holds a := ∀ b ∈ xs.value a, p.holds (a, b)
  correct := by
    classical
    intro x a h
    rw [allF_decode (xs.correct h) (Q := fun b => decide (p.holds (a, b))), List.all_eq_true]
    · simp
    · intro c b hb
      exact Bool.eq_iff_iff.mpr ((p.correct (decode_pack h hb)).trans decide_eq_true_iff.symm)

private def any (xs : Read α (List β)) (p : Test (α × β)) : Test α where
  raw x := anyF (fun c b => p.raw (delimit c ++ b)) x (xs.raw x)
  poly := polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp p.poly) poly_id xs.poly
  holds a := ∃ b ∈ xs.value a, p.holds (a, b)
  correct := by
    classical
    intro x a h
    rw [anyF_decode (xs.correct h) (Q := fun b => decide (p.holds (a, b))), List.any_eq_true]
    · simp
    · intro c b hb
      exact Bool.eq_iff_iff.mpr ((p.correct (decode_pack h hb)).trans decide_eq_true_iff.symm)

private def mem (r : Read α ℕ) (xs : Read α (List ℕ)) : Test α :=
  any xs (eqNat Read.item r.lift)

end Test

private abbrev Instance := FeasibleRegisterAssignmentInstance

-- The certificate supplies indices for bounded loops, the vertex order, and the live sets.
private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

private abbrev Context := Instance × Certificate

local infixr:35 " ⋏ " => Test.conj
local infixr:30 " ⋎ " => Test.disj
local infixr:25 " ⟹ " => Test.implies

section Checks

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- Every index of either list belongs to the index list, by induction from zero. -/
private def covers (js : Read α (List ℕ)) (xs : Read α (List β)) : Test α :=
  (Test.inRange (Read.fixed 0) xs ⟹ Test.mem (Read.fixed 0) js) ⋏
    Test.all js (Test.inRange (Read.item.succ) xs.lift ⟹ Test.mem (Read.item.succ) js.lift)

/-- Quantify over positions in `xs`, using the index list as the loop bound. -/
private def positions (js : Read α (List ℕ)) (xs : Read α (List β))
    (p : Test (α × ℕ)) : Test α :=
  Test.all js (Test.inRange Read.item xs.lift ⟹ p)

private def distinct (js : Read α (List ℕ)) (xs : Read α (List β)) (d : β)
    (eq : Read ((α × ℕ) × ℕ) β → Read ((α × ℕ) × ℕ) β → Test ((α × ℕ) × ℕ)) : Test α :=
  positions js xs (positions js.lift xs.lift
    (eq (xs.lift.lift.get Read.item.lift d) (xs.lift.lift.get Read.item d) ⟹
      Test.eqNat Read.item.lift Read.item))

private def pairEq (r s : Read α (ℕ × ℕ)) : Test α :=
  Test.eqNat r.fst s.fst ⋏ Test.eqNat r.snd s.snd

private def degree (es : Read α (List (ℕ × ℕ))) : Test α :=
  Test.all es (Test.all es.lift (Test.all es.lift.lift (
    let a : Read (((α × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (ℕ × ℕ) := Read.item.lift.lift
    let b : Read (((α × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (ℕ × ℕ) := Read.item.lift
    let c : Read (((α × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (ℕ × ℕ) := Read.item
    (Test.eqNat a.fst b.fst ⋏ Test.eqNat a.fst c.fst) ⟹
      Test.eqNat a.snd b.snd ⋎ Test.eqNat a.snd c.snd ⋎ Test.eqNat b.snd c.snd)))

private def rowCheck (row regs : Read α (List ℕ)) (n : Read α ℕ) : Test α :=
  Test.all row (Test.lt Read.item n.lift ⋏
    Test.all row.lift (Test.eqNat Read.item.lift Read.item ⋎
      (Test.eqNat (regs.lift.lift.get Read.item.lift 0) (regs.lift.lift.get Read.item 0)).neg))

private def stepCheck (es : Read α (List (ℕ × ℕ))) (old next : Read α (List ℕ))
    (v : Read α ℕ) : Test α :=
  Test.mem v next ⋏ Test.all next (Test.eqNat Read.item v.lift ⋎ Test.mem Read.item old.lift) ⋏
    Test.all es (Test.eqNat Read.item.fst v.lift ⟹ Test.mem Read.item.snd old.lift)

end Checks

private def check : Test Context :=
  let i : Read Context Instance := Read.self.fst
  let w : Read Context Certificate := Read.self.snd
  let n := i.fst
  let es := i.snd.fst
  let k := i.snd.snd.fst
  let regs := i.snd.snd.snd
  let js := w.fst
  let order := w.snd.fst
  let rows := w.snd.snd
  Test.count regs n ⋏ Test.lt (Read.fixed 0) k ⋏ Test.all regs (Test.lt Read.item k.lift) ⋏
    Test.all es (Test.lt Read.item.fst n.lift ⋏ Test.lt Read.item.snd n.lift) ⋏
    covers js es ⋏ covers js order ⋏ distinct js es (0, 0) pairEq ⋏ degree es ⋏
    Test.count order n ⋏ Test.all order (Test.lt Read.item n.lift) ⋏
    distinct js order 0 Test.eqNat ⋏ Test.count rows n.succ ⋏
    Test.count (rows.get (Read.fixed 0) []) (Read.fixed 0) ⋏
    Test.all rows (rowCheck Read.item regs.lift n.lift) ⋏
    positions js order (Test.any es.lift (Test.eqNat Read.item.snd Read.item.lift) ⋎
      Test.mem Read.item (rows.lift.get n.lift [])) ⋏
    positions js order (stepCheck es.lift (rows.lift.get Read.item [])
      (rows.lift.get Read.item.succ []) (order.lift.get Read.item 0))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    check.raw (delimit q.1 ++ q.2)

private theorem poly_verify : IsPolyTime verify := by
  let X := unframeBits ∘ firstFrame
  let W := unframeBits ∘ afterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX : IsPolyTime X := polyFirstFrame.comp hu
  have hW : IsPolyTime W := polyAfterFrame.comp hu
  have hN := polyDecodable_nat
  have hL := polyDecodable_list hN
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hN (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hN hN))
      (polyDecodable_prod hN hL))
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod hL (polyDecodable_prod hL (polyDecodable_list hL))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi X hX) (hw W hW))
    ((polyPack hX hW).comp check.poly)) ?_
  intro q
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, X, W, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_iff {x w : Bits} {i : Instance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ check.holds (i, c) := by
  simpa [verify, hx, hw] using check.correct (Test.decode_pack hx hw)

private theorem mem_iff {α : Type} [BitstringEncoding α]
    (r : Read α ℕ) (xs : Read α (List ℕ)) (a : α) :
    (Test.mem r xs).holds a ↔ r.value a ∈ xs.value a := by
  change (∃ b ∈ xs.value a, b = r.value a) ↔ _
  simp

private theorem covers_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (js : Read α (List ℕ)) (xs : Read α (List β)) (a : α) :
    (covers js xs).holds a ↔ ∀ k < (xs.value a).length, k ∈ js.value a := by
  have h : (covers js xs).holds a ↔
      (0 < (xs.value a).length → 0 ∈ js.value a) ∧
        (∀ k ∈ js.value a, k + 1 < (xs.value a).length → k + 1 ∈ js.value a) := by
    simp only [covers, Test.conj, Test.implies, Test.inRange, Test.all, mem_iff]; rfl
  rw [h]
  constructor
  · rintro ⟨hz, hs⟩ k hk
    induction k with
    | zero => exact hz hk
    | succ k ih => exact hs k (ih (by omega)) hk
  · exact fun h => ⟨h 0, fun k _ => h (k + 1)⟩

private theorem positions_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {js : Read α (List ℕ)} {xs : Read α (List β)} {a : α}
    (h : ∀ k < (xs.value a).length, k ∈ js.value a) (p : Test (α × ℕ)) :
    (positions js xs p).holds a ↔ ∀ k < (xs.value a).length, p.holds (a, k) := by
  change (∀ k ∈ js.value a, k < (xs.value a).length → p.holds (a, k)) ↔ _
  exact ⟨fun hp k hk => hp k (h k hk) hk, fun hp k _ hk => hp k hk⟩

private theorem distinct_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {js : Read α (List ℕ)} {xs : Read α (List β)} {a : α}
    (h : ∀ j < (xs.value a).length, j ∈ js.value a) (d : β)
    (eq : Read ((α × ℕ) × ℕ) β → Read ((α × ℕ) × ℕ) β → Test ((α × ℕ) × ℕ))
    (he : ∀ r s z, (eq r s).holds z ↔ r.value z = s.value z) :
    (distinct js xs d eq).holds a ↔ (xs.value a).Nodup := by
  unfold distinct
  rw [positions_iff h, List.nodup_iff_eq_of_getElem_eq]
  constructor
  · intro hd j k hj hk heq
    have hd' := (positions_iff (a := (a, j)) (fun t ht => h t ht) _).mp (hd j hj) k hk
    apply hd'
    rw [he]
    change (xs.value a).getD j d = (xs.value a).getD k d
    simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] using heq
  · intro hd j hj
    apply (positions_iff (a := (a, j)) (fun t ht => h t ht) _).mpr
    intro k hk heq
    change k < (xs.value a).length at hk
    rw [he] at heq
    change (xs.value a).getD j d = (xs.value a).getD k d at heq
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at heq
    exact hd j k hj hk heq

private def OutDegreeTest (es : List (ℕ × ℕ)) : Prop :=
  ∀ a ∈ es, ∀ b ∈ es, ∀ c ∈ es, a.1 = b.1 ∧ a.1 = c.1 →
    a.2 = b.2 ∨ a.2 = c.2 ∨ b.2 = c.2

private theorem degree_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ a ∈ es, a.1 < n ∧ a.2 < n) :
    OutDegreeTest es ↔
      ∀ v : Fin n, {u : Fin n | ((v : ℕ), (u : ℕ)) ∈ es}.ncard ≤ 2 := by
  classical
  constructor
  · intro h v
    by_contra! hv
    obtain ⟨a, ha, b, hb', c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard (Set.toFinite _)).mp hv
    rcases h _ ha _ hb' _ hc ⟨rfl, rfl⟩ with e | e | e
    · exact hab (Fin.ext e)
    · exact hac (Fin.ext e)
    · exact hbc (Fin.ext e)
  · intro h a ha b hb' c hc ⟨hab, hac⟩
    by_contra! hn
    let v : Fin n := ⟨a.1, (hb a ha).1⟩
    let u₁ : Fin n := ⟨a.2, (hb a ha).2⟩
    let u₂ : Fin n := ⟨b.2, (hb b hb').2⟩
    let u₃ : Fin n := ⟨c.2, (hb c hc).2⟩
    apply (not_lt_of_ge (h v))
    apply (Set.two_lt_ncard (Set.toFinite _)).mpr
    exact ⟨u₁, ha, u₂, by simpa [v, u₂, hab] using hb',
      u₃, by simpa [v, u₃, hac] using hc,
      fun e => hn.1 (congrArg Fin.val e), fun e => hn.2.1 (congrArg Fin.val e),
      fun e => hn.2.2 (congrArg Fin.val e)⟩

private def RowTest (regs : List ℕ) (n : ℕ) (row : List ℕ) : Prop :=
  ∀ u ∈ row, u < n ∧ ∀ v ∈ row, u = v ∨ regs.getD u 0 ≠ regs.getD v 0

private def StepTest (es : List (ℕ × ℕ)) (old next : List ℕ) (v : ℕ) : Prop :=
  v ∈ next ∧ (∀ u ∈ next, u = v ∨ u ∈ old) ∧
    ∀ a ∈ es, a.1 = v → a.2 ∈ old

private structure CheckSpec (i : Instance) (c : Certificate) : Prop where
  regsLength : i.2.2.2.length = i.1
  positive : 0 < i.2.2.1
  regsBound : ∀ r ∈ i.2.2.2, r < i.2.2.1
  endpoints : ∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2 < i.1
  arcCoverage : ∀ j < i.2.1.length, j ∈ c.1
  orderCoverage : ∀ j < c.2.1.length, j ∈ c.1
  arcsNodup : i.2.1.Nodup
  outDegree : OutDegreeTest i.2.1
  orderLength : c.2.1.length = i.1
  orderBound : ∀ u ∈ c.2.1, u < i.1
  orderNodup : c.2.1.Nodup
  rowsLength : c.2.2.length = i.1 + 1
  initial : c.2.2.getD 0 [] = []
  rowsOk : ∀ row ∈ c.2.2, RowTest i.2.2.2 i.1 row
  final : ∀ u < c.2.1.length,
    (∃ a ∈ i.2.1, a.2 = u) ∨ u ∈ c.2.2.getD i.1 []
  steps : ∀ j < c.2.1.length,
    StepTest i.2.1 (c.2.2.getD j []) (c.2.2.getD (j + 1) []) (c.2.1.getD j 0)

private theorem check_iff (i : Instance) (c : Certificate) :
    check.holds (i, c) ↔ CheckSpec i c := by
  have hpair : ∀ (r s : Read ((Context × ℕ) × ℕ) (ℕ × ℕ)) z,
      (pairEq r s).holds z ↔ r.value z = s.value z := by
    intros
    exact Prod.ext_iff.symm
  have hstep {α : Type} [BitstringEncoding α] (es : Read α (List (ℕ × ℕ)))
      (old next : Read α (List ℕ)) (v : Read α ℕ) (a : α) :
      (stepCheck es old next v).holds a ↔
        StepTest (es.value a) (old.value a) (next.value a) (v.value a) := by
    simp only [stepCheck, Test.conj, Test.all, Test.disj, Test.implies, mem_iff]; rfl
  have hrow {α : Type} [BitstringEncoding α] (row regs : Read α (List ℕ)) (n : Read α ℕ) (a : α) :
      (rowCheck row regs n).holds a ↔ RowTest (regs.value a) (n.value a) (row.value a) := Iff.rfl
  simp only [check, Test.conj, covers_iff]
  constructor
  · rintro ⟨hl, hk, hr, he, hce, hco, hne, hd, ho, hob, hno, ht, hz, hrows, hf, hs⟩
    refine ⟨hl, hk, hr, he, hce, hco, (distinct_iff hce _ _ hpair).mp hne, hd,
      ho, hob, (distinct_iff hco _ _ (fun _ _ _ => Iff.rfl)).mp hno, ht,
      List.length_eq_zero_iff.mp hz, fun r h => (hrow _ _ _ _).mp (hrows r h), ?_, ?_⟩
    · simpa only [Test.disj, Test.any, Test.eqNat, mem_iff, Read.on, Read.fst, Read.snd,
        Read.self, Read.lift, Read.item, Read.get, Function.comp_apply, id_eq]
        using (positions_iff hco _).mp hf
    · exact fun j hj => (hstep _ _ _ _ _).mp ((positions_iff hco _).mp hs j hj)
  · intro h
    refine ⟨h.regsLength, h.positive, h.regsBound, h.endpoints, h.arcCoverage, h.orderCoverage,
      (distinct_iff h.arcCoverage _ _ hpair).mpr h.arcsNodup, h.outDegree,
      h.orderLength, h.orderBound,
      (distinct_iff h.orderCoverage _ _ (fun _ _ _ => Iff.rfl)).mpr h.orderNodup,
      h.rowsLength, List.length_eq_zero_iff.mpr h.initial,
      fun r hr => (hrow _ _ _ _).mpr (h.rowsOk r hr), (positions_iff h.orderCoverage _).mpr ?_,
      (positions_iff h.orderCoverage _).mpr ?_⟩
    · simpa only [Test.disj, Test.any, Test.eqNat, mem_iff, Read.on, Read.fst, Read.snd,
        Read.self, Read.lift, Read.item, Read.get, Function.comp_apply, id_eq] using h.final
    · exact fun j hj => (hstep _ _ _ _ _).mpr (h.steps j hj)

private theorem computedBefore {n : ℕ} (v : Equiv.Perm (Fin n))
    (S : Fin (n + 1) → Finset (Fin n)) (hzero : S 0 = ∅)
    (hcarry : ∀ j : Fin n, S j.succ \ {v j} ⊆ S j.castSucc)
    (t : ℕ) (ht : t ≤ n) {u : Fin n} (hu : u ∈ S ⟨t, by omega⟩) :
    (v.symm u : ℕ) < t := by
  induction t with
  | zero =>
    change u ∈ S 0 at hu
    simp [hzero] at hu
  | succ t ih =>
    let j : Fin n := ⟨t, by omega⟩
    change u ∈ S j.succ at hu
    by_cases he : u = v j
    · simp [he, j]
    · have h := hcarry j (Finset.mem_sdiff.mpr ⟨hu, by simpa using he⟩)
      exact (ih (by omega) h).trans (Nat.lt_succ_self _)

private theorem acyclic_of_steps {n : ℕ} {A : Fin n → Fin n → Prop}
    (v : Equiv.Perm (Fin n)) (S : Fin (n + 1) → Finset (Fin n)) (hzero : S 0 = ∅)
    (hcarry : ∀ j : Fin n, S j.succ \ {v j} ⊆ S j.castSucc)
    (hargs : ∀ j : Fin n, ∀ u, A (v j) u → u ∈ S j.castSucc) (u : Fin n) :
    ¬ Relation.TransGen A u u := by
  have rank {a b : Fin n} (h : A a b) : (v.symm b : ℕ) < v.symm a :=
    computedBefore v S hzero hcarry _ (v.symm a).isLt.le
      (hargs (v.symm a) b (by simpa using h))
  have path {a b : Fin n} (h : Relation.TransGen A a b) : (v.symm b : ℕ) < v.symm a := by
    induction h with
    | single h => exact rank h
    | tail _ h ih => exact (rank h).trans ih
  exact fun h => (Nat.lt_irrefl _) (path h)

private theorem getD_mem {α : Type} (xs : List α) (d : α) {j : ℕ} (hj : j < xs.length) :
    xs.getD j d ∈ xs := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem check_sound {i : Instance} {c : Certificate} (h : CheckSpec i c) :
    WellFormed i ∧ FeasibleRegisterAssignmentFeasible i := by
  classical
  have order_lt (j : Fin i.1) : (j : ℕ) < c.2.1.length := by
    rw [h.orderLength]
    exact j.isLt
  let f (j : Fin i.1) : Fin i.1 :=
    ⟨c.2.1.getD j 0, h.orderBound _ (getD_mem _ _ (order_lt j))⟩
  have hf : Function.Injective f := by
    intro j k he
    have hj : (j : ℕ) < c.2.1.length := order_lt j
    have hk : (k : ℕ) < c.2.1.length := order_lt k
    have hval := congrArg Fin.val he
    change c.2.1.getD j 0 = c.2.1.getD k 0 at hval
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hval
    exact Fin.ext (h.orderNodup.eq_of_getElem_eq hj hk hval)
  let v := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  let S (t : Fin (i.1 + 1)) : Finset (Fin i.1) :=
    Finset.univ.filter fun u => (u : ℕ) ∈ c.2.2.getD t []
  have memS (t : Fin (i.1 + 1)) (u : Fin i.1) :
      u ∈ S t ↔ (u : ℕ) ∈ c.2.2.getD t [] := by simp [S]
  have hzero : S 0 = ∅ := by
    ext u
    rw [memS]
    change ((u : ℕ) ∈ c.2.2.getD 0 []) ↔ u ∈ (∅ : Finset (Fin i.1))
    rw [h.initial]
    simp
  have steps (j : Fin i.1) :
      v j ∈ S j.succ ∧ S j.succ \ {v j} ⊆ S j.castSucc ∧
        ∀ u, (Graph (toRegisterSufficiency i)).Adj (v j) u → u ∈ S j.castSucc := by
    obtain ⟨heval, hcarry, hargs⟩ := h.steps j (order_lt j)
    refine ⟨(memS _ _).mpr heval, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_sdiff, Finset.mem_singleton, memS] at hu
      rcases hcarry u hu.1 with e | hu'
      · exact (hu.2 (Fin.ext e)).elim
      · exact (memS _ _).mpr hu'
    · intro u hu
      exact (memS _ _).mpr (hargs ((v j : ℕ), (u : ℕ)) hu rfl)
  have hreg (t : Fin (i.1 + 1)) : Set.InjOn (fun u : Fin i.1 => i.2.2.2.getD u 0) (S t) := by
    intro u hu w hw he
    have ht : (t : ℕ) < c.2.2.length := by rw [h.rowsLength]; exact t.isLt
    have hr := h.rowsOk _ (getD_mem _ _ ht) u ((memS _ _).mp hu)
    rcases hr.2 w ((memS _ _).mp hw) with hEq | hNe
    · exact Fin.ext hEq
    · exact (hNe he).elim
  have hcard (t : Fin (i.1 + 1)) : (S t).card ≤ i.2.2.1 := by
    let reg (u : Fin i.1) : Fin i.2.2.1 :=
      ⟨i.2.2.2.getD u 0, h.regsBound _ (getD_mem _ _ (by rw [h.regsLength]; exact u.isLt))⟩
    have hc := Finset.card_le_card_of_injOn reg (s := S t) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun _ hu _ hw e => hreg t hu hw (congrArg Fin.val e))
    simpa using hc
  refine ⟨⟨⟨⟨h.arcsNodup, h.endpoints, acyclic_of_steps v S hzero
    (fun j => (steps j).2.1) (fun j => (steps j).2.2), h.positive⟩,
    h.regsLength, h.regsBound⟩, (degree_iff h.endpoints).mp h.outDegree⟩,
    v, S, hcard, hzero, ?_, steps, fun t _ u hu w hw he => hreg t hu hw he⟩
  intro u hu
  rcases h.final u (order_lt u) with ⟨a, ha, hea⟩ | hlast
  · let w : Fin i.1 := ⟨a.1, (h.endpoints a ha).1⟩
    exact (hu w (by change (a.1, (u : ℕ)) ∈ i.2.1; rwa [← hea, Prod.eta])).elim
  · exact (memS _ _).mpr hlast

private noncomputable def rowOf {n : ℕ} (s : Finset (Fin n)) : List ℕ := s.toList.map Fin.val

private theorem mem_rowOf {n : ℕ} (s : Finset (Fin n)) (u : Fin n) :
    (u : ℕ) ∈ rowOf s ↔ u ∈ s := by
  simp only [rowOf, List.mem_map, Finset.mem_toList]
  exact ⟨fun ⟨v, hv, he⟩ => Fin.ext he ▸ hv, fun h => ⟨u, h, rfl⟩⟩

private noncomputable def certificateOf {i : Instance} (v : Equiv.Perm (Fin i.1))
    (S : Fin (i.1 + 1) → Finset (Fin i.1)) : Certificate :=
  (List.range (max i.1 i.2.1.length), List.ofFn (fun j => (v j : ℕ)), List.ofFn (rowOf ∘ S))

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem check_complete {i : Instance} (hw : WellFormed i)
    (v : Equiv.Perm (Fin i.1)) (S : Fin (i.1 + 1) → Finset (Fin i.1))
    (hzero : S 0 = ∅)
    (hfinal : ∀ u, (∀ w, ¬ (Graph (toRegisterSufficiency i)).Adj w u) → u ∈ S (Fin.last i.1))
    (hstep : ∀ j : Fin i.1, v j ∈ S j.succ ∧ S j.succ \ {v j} ⊆ S j.castSucc ∧
      ∀ u, (Graph (toRegisterSufficiency i)).Adj (v j) u → u ∈ S j.castSucc)
    (hreg : ∀ t : Fin (i.1 + 1), 0 < (t : ℕ) → ∀ u ∈ S t, ∀ w ∈ S t,
      i.2.2.2.getD u 0 = i.2.2.2.getD w 0 → u = w) :
    CheckSpec i (certificateOf v S) := by
  classical
  refine ⟨hw.1.2.1, hw.1.1.2.2.2, hw.1.2.2, hw.1.1.2.1, ?_, ?_, hw.1.1.1,
    (degree_iff hw.1.1.2.1).mpr hw.2, by simp [certificateOf], ?_, ?_, by simp [certificateOf],
    ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact List.mem_range.mpr (hj.trans_le (le_max_right _ _))
  · simp only [certificateOf, List.length_ofFn, List.mem_range]
    exact fun _ hj => hj.trans_le (le_max_left _ _)
  · intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact (v j).isLt
  · apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro j k hj hk he
    simp only [certificateOf, List.getElem_ofFn] at he
    exact congrArg Fin.val (v.injective (Fin.ext he))
  · change (List.ofFn (rowOf ∘ S)).getD (0 : Fin (i.1 + 1)) [] = []
    rw [getD_ofFn]
    simp [Function.comp_apply, hzero, rowOf]
  · intro row hr
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    refine ⟨a.isLt, ?_⟩
    intro w hw'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw'
    by_cases h : (a : ℕ) = b
    · exact Or.inl h
    · right
      intro he
      have ht : 0 < (t : ℕ) := by
        by_contra hnt
        have ht0 : t = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hnt))
        simp [ht0, hzero] at ha
      exact h (congrArg Fin.val (hreg t ht a (Finset.mem_toList.mp ha)
        b (Finset.mem_toList.mp hb) he))
  · intro u hu
    have hu' : u < i.1 := by simpa [certificateOf] using hu
    let a : Fin i.1 := ⟨u, hu'⟩
    by_cases h : ∃ b ∈ i.2.1, (b : ℕ × ℕ).2 = u
    · exact Or.inl h
    · right
      change (a : ℕ) ∈ (List.ofFn (rowOf ∘ S)).getD (Fin.last i.1 : ℕ) []
      rw [getD_ofFn]
      apply (mem_rowOf _ _).mpr
      exact hfinal a fun w hw' => h ⟨((w : ℕ), u), hw', rfl⟩
  · intro j hj
    have hj' : j < i.1 := by simpa [certificateOf] using hj
    let k : Fin i.1 := ⟨j, hj'⟩
    change StepTest i.2.1
      ((List.ofFn (rowOf ∘ S)).getD k.castSucc [])
      ((List.ofFn (rowOf ∘ S)).getD k.succ [])
      ((List.ofFn (fun t => (v t : ℕ))).getD k 0)
    rw [getD_ofFn, getD_ofFn, getD_ofFn]
    refine ⟨(mem_rowOf _ _).mpr (hstep k).1, ?_, ?_⟩
    · intro u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      by_cases he : a = v k
      · exact Or.inl (congrArg Fin.val he)
      · exact Or.inr ((mem_rowOf _ _).mpr ((hstep k).2.1
          (Finset.mem_sdiff.mpr ⟨Finset.mem_toList.mp ha, by simpa using he⟩)))
    · intro a ha he
      let b : Fin i.1 := ⟨a.2, (hw.1.1.2.1 a ha).2⟩
      apply (mem_rowOf _ b).mpr ((hstep k).2.2 b ?_)
      change ((v k : ℕ), a.2) ∈ i.2.1
      rwa [← he, Prod.eta]

private theorem list_encode_length_le {α : Type} [BitstringEncoding α]
    (xs : List α) (m : ℕ) (hm : ∀ u ∈ xs, (bitEncode u).length ≤ m) :
    (bitEncode xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons u xs ih =>
    have hu := hm u (by simp)
    have hx := ih fun v hv => hm v (List.mem_cons_of_mem _ hv)
    change (delimit (bitEncode u) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem decoded_register_count_le {x : Bits} {i : Instance}
    (hx : bitDecode x = some i) : i.2.2.2.length ≤ x.length := by
  obtain ⟨n, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨es, krs, rfl, -, hkrs⟩ := decoded_pair_parts hr
  have h : i.2.2.2.length ≤ krs.length := decoded_snd_list_length_le hkrs
  simp only [List.length_append]
  exact Nat.le_add_left_of_le (Nat.le_add_left_of_le h)

private theorem certificate_length {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (v : Equiv.Perm (Fin i.1))
    (S : Fin (i.1 + 1) → Finset (Fin i.1)) :
    (bitEncode (certificateOf v S)).length ≤ 30 * (x.length + 1) ^ 3 := by
  let B := x.length + 1
  have hB : 1 ≤ B := by omega
  have hn : i.1 ≤ x.length := hw.1.2.1 ▸ decoded_register_count_le hx
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hmax : max i.1 i.2.1.length ≤ B := by omega
  have hsz {u : ℕ} (hu : u < B) : (bitEncode u).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hu.trans (Nat.lt_two_pow_self (n := B)))
  have hlist (xs : List ℕ) (hl : xs.length ≤ B) (hm : ∀ u ∈ xs, u < B) :
      (bitEncode xs).length ≤ 3 * B ^ 2 := by
    have h := list_encode_length_le xs B fun u hu => hsz (hm u hu)
    have h' := h.trans (Nat.mul_le_mul_right (2 * B + 1) hl)
    nlinarith
  have hjs : (bitEncode (List.range (max i.1 i.2.1.length))).length ≤ 3 * B ^ 2 :=
    hlist _ (by simpa using hmax) fun u hu => (List.mem_range.mp hu).trans_le hmax
  have ho : (bitEncode (List.ofFn fun j => (v j : ℕ))).length ≤ 3 * B ^ 2 := by
    apply hlist _ (by simp; omega)
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact (v j).isLt.trans_le (by omega)
  have hs : (bitEncode (List.ofFn (rowOf ∘ S))).length ≤ B * (2 * (3 * B ^ 2) + 1) := by
    refine (list_encode_length_le _ _ (fun row hr => ?_)).trans (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
      apply hlist
      · have hc : (S t).card ≤ B := (card_finset_fin_le (S t)).trans (by omega)
        simpa [rowOf] using hc
      · intro u hu
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
        exact a.isLt.trans_le (by omega)
    · simp only [List.length_ofFn]
      omega
  change (delimit (bitEncode (List.range (max i.1 i.2.1.length))) ++
    (delimit (bitEncode (List.ofFn fun j => (v j : ℕ))) ++
      bitEncode (List.ofFn (rowOf ∘ S)))).length ≤ 30 * B ^ 3
  simp only [List.length_append, length_delimit]
  have hsq : B ≤ B ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left B hB
  have hcu : B ^ 2 ≤ B ^ 3 := by
    have h := Nat.mul_le_mul_left (B ^ 2) hB
    rwa [Nat.mul_one, ← pow_succ] at h
  nlinarith

end Helpers

/-- **FEASIBLE REGISTER ASSIGNMENT belongs to NP for out-degree at most 2.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP :
    feasibleRegisterAssignmentOutDegreeAtMostTwoDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 30 * (Polynomial.X + 1) ^ 3, verify, poly_verify, ?_⟩
  intro x
  cases hx : BitstringEncoding.bitDecode (α := Instance) x with
  | none => simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, verify, hx]
  | some i =>
    simp only [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, v, S, -, hz, hf, hs, hr⟩
      let c := certificateOf v S
      refine ⟨BitstringEncoding.bitEncode c, ?_, ?_⟩
      · simpa using certificate_length hx hw v S
      · exact (verify_iff hx (BitstringEncoding.bitDecode_bitEncode c)).mpr
          ((check_iff i c).mpr (check_complete hw v S hz hf hs hr))
    · rintro ⟨w, -, hv⟩
      cases hc : BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify, hc] at hv
      | some c =>
        exact check_sound ((check_iff i c).mp ((verify_iff hx hc).mp hv))

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
