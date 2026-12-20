/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Parallel batching with unit jobs and precedence constraints

`unitPrecedenceParallelBatchingMakespan_mem_NP` proves membership in NP using a table
of job numbers, start times and slots within batches.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat polyDecBits)
open PrecedenceConstrainedScheduling (Task running taskLength Prec
  PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)

section Helpers

private abbrev Word := List Bool
private abbrev Row := ℕ × ℕ × ℕ

-- Work with arbitrary successful decodings throughout, including noncanonical numbers.
private def Reads {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (f : A → B) :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Checks {A : Type} [BitstringEncoding A] (P : A → Prop) :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (hs x a ha)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (hs x a ha)).2⟩

private theorem val {x : Word} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem Reads.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun x a h => by simp [val (su x a h), val (sv x a h)]⟩

private theorem Reads.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun x a h => by simp [val (su x a h), val (sv x a h)]⟩

private theorem Reads.count {f : A → List B} {g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).length = g a) := by
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hg
  exact ⟨_, polyFrameCountEq hv hu, fun x a h => by
    simp [frameCountEq_decode (su x a h), val (sv x a h)]⟩

private theorem Checks.both {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, su⟩ := hp
  obtain ⟨v, hv, sv⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hu hv, fun x a h => by
    simp [su x a h, sv x a h]⟩

private theorem Checks.imp {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a → Q a) := by
  obtain ⟨u, hu, su⟩ := hp
  obtain ⟨v, hv, sv⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.or (polyNotB hu) hv, fun x a h => ?_⟩
  dsimp only
  rw [← su x a h, ← sv x a h]
  cases u x <;> simp

private theorem pack {x y : Word} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := A) p, bitDecode (α := B) r with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [undelimit_delimit, hx, hy]

private theorem Reads.every {f : A → List B} (hf : Reads f) {P : A × B → Prop}
    (hp : Checks P) : Checks (fun a => ∀ b ∈ f a, P (a, b)) := by
  classical
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hp
  have hi : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  refine ⟨_, polyAllF (P := fun c b => v (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hu, fun x a h => ?_⟩
  rw [allF_decode (Q := fun b => decide (P (a, b))) (su x a h)]
  · simp
  · intro y b hb
    exact Bool.eq_iff_iff.mpr (by simpa using sv _ _ (pack h hb))

private theorem Reads.someRow {f : A → List B} (hf : Reads f) {P : A × B → Prop}
    (hp : Checks P) : Checks (fun a => ∃ b ∈ f a, P (a, b)) := by
  classical
  obtain ⟨u, hu, su⟩ := hf
  obtain ⟨v, hv, sv⟩ := hp
  have hi : IsPolyTime (fun x : Word => x) := polyDecode polyEncode
  refine ⟨_, polyAnyF (P := fun c b => v (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hv) hi hu, fun x a h => ?_⟩
  rw [anyF_decode (Q := fun b => decide (P (a, b))) (su x a h)]
  · simp
  · intro y b hb
    exact Bool.eq_iff_iff.mpr (by simpa using sv _ _ (pack h hb))

private theorem Reads.pred {f : A → ℕ} (hf : Reads f) : Reads (fun a => f a - 1) := by
  obtain ⟨u, hu, su⟩ := hf
  refine ⟨_, (hu.comp NormalizeMachine.isPolyTime_normalizeNat).comp polyDecBits,
    fun x a h => ?_⟩
  change some (decodeNat (decBits (normalizeNat (u x)))) = some (f a - 1)
  rw [normalizeNat_eq_encode_decode, val (su x a h)]
  cases f a with
  | zero => rfl
  | succ n => rw [decBits_encodeNat, decode_encodeNat]; rfl

-- The last job and closure under predecessor force every job to occur.
private def valid (i : PrecedenceConstrainedSchedulingInstance) (w : ℕ × List Row) : Prop :=
  i.1.length = w.1 ∧
  (∀ l ∈ i.1, l = 1) ∧
  0 < i.2.1 ∧ i.2.1 < w.1 ∧ 0 < i.2.2.2 ∧
  (∃ r ∈ w.2, r.1 = w.1 - 1) ∧
  (∀ r ∈ w.2, r.2.1 < i.2.2.2 ∧ r.2.2 < i.2.1 ∧
    (∃ s ∈ w.2, s.1 = r.1 - 1) ∧
    ∀ s ∈ w.2, r.2.1 = s.2.1 → r.2.2 = s.2.2 → r.1 = s.1) ∧
  ∀ p ∈ i.2.2.1, p.1 < w.1 ∧ p.2 < w.1 ∧
    (∀ q ∈ i.2.2.1, p.2 = q.1 → ∃ e ∈ i.2.2.1, e.1 = p.1 ∧ e.2 = q.2) ∧
    ∀ r ∈ w.2, ∀ s ∈ w.2, r.1 = p.1 → s.1 = p.2 → r.2.1 < s.2.1

private abbrev Data := PrecedenceConstrainedSchedulingInstance × (ℕ × List Row)
private abbrev Edge := ℕ × ℕ

private theorem checkRows :
    Checks (fun z : Data × Row => z.2.2.1 < z.1.1.2.2.2 ∧ z.2.2.2 < z.1.1.2.1 ∧
      (∃ s ∈ z.1.2.2, s.1 = z.2.1 - 1) ∧
      ∀ s ∈ z.1.2.2, z.2.2.1 = s.2.1 → z.2.2.2 = s.2.2 → z.2.1 = s.1) := by
  have z : Reads (fun a : (Data × Row) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have t : Reads (fun a : ((Data × Row) × Row) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have r := t.left.right
  have s := t.right
  exact (z.right.right.left.lt z.left.left.right.right.right).both
    ((z.right.right.right.lt z.left.left.right.left).both
      ((z.left.right.right.someRow (s.left.eq r.left.pred)).both
        (z.left.right.right.every ((r.right.left.eq s.right.left).imp
          ((r.right.right.eq s.right.right).imp (r.left.eq s.left))))))

private theorem checkEdges :
    Checks (fun z : Data × Edge => z.2.1 < z.1.2.1 ∧ z.2.2 < z.1.2.1 ∧
      (∀ q ∈ z.1.1.2.2.1, z.2.2 = q.1 → ∃ e ∈ z.1.1.2.2.1, e.1 = z.2.1 ∧ e.2 = q.2) ∧
      ∀ r ∈ z.1.2.2, ∀ s ∈ z.1.2.2, r.1 = z.2.1 → s.1 = z.2.2 → r.2.1 < s.2.1) := by
  have z : Reads (fun a : (Data × Edge) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have t : Reads (fun a : ((Data × Edge) × Edge) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have u : Reads (fun a : (((Data × Edge) × Edge) × Edge) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have v : Reads (fun a : ((Data × Edge) × Row) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have a : Reads (fun a : (((Data × Edge) × Row) × Row) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have p := a.left.left.right
  have r := a.left.right
  have s := a.right
  exact (z.right.left.lt z.left.right.left).both ((z.right.right.lt z.left.right.left).both
    ((z.left.left.right.right.left.every ((t.left.right.right.eq t.right.left).imp
      (t.left.left.left.right.right.left.someRow
        ((u.right.left.eq u.left.left.right.left).both
          (u.right.right.eq u.left.right.right))))).both
      (z.left.right.right.every (v.left.left.right.right.every
        ((r.left.eq p.left).imp ((s.left.eq p.right).imp (r.right.left.lt s.right.left)))))))

private theorem checkValid : Checks (fun z : Data => valid z.1 z.2) := by
  have z : Reads (fun a : Data => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have i := z.left
  have w := z.right
  have r : Reads (fun a : (Data × Row) => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have d : Reads (fun a : Data × ℕ => a) :=
    ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩
  have one : Reads (fun _ : Data × ℕ => (1 : ℕ)) :=
    ⟨_, polyConst (bitEncode 1), fun _ _ _ => bitDecode_bitEncode 1⟩
  have zero : Reads (fun _ : Data => (0 : ℕ)) :=
    ⟨_, polyConst (bitEncode 0), fun _ _ _ => bitDecode_bitEncode 0⟩
  exact (i.left.count w.left).both ((i.left.every (d.right.eq one)).both
    ((zero.lt i.right.left).both ((i.right.left.lt w.left).both
      ((zero.lt i.right.right.right).both
        ((w.right.someRow (r.right.left.eq r.left.right.left.pred)).both
          ((w.right.every checkRows).both (i.right.right.left.every checkEdges)))))))

private theorem verifier :
    ∃ v : Word × Word → Bool, IsPolyTime v ∧ ∀ x w, v (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ valid i c := by
  obtain ⟨g, hg, sg⟩ := checkValid
  let v := fun q : Word × Word =>
      (bitDecode (α := PrecedenceConstrainedSchedulingInstance) q.1).isSome &&
    (bitDecode (α := ℕ × List Row) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hn := polyDecodable_nat
    have hp := polyDecodable_prod hn hn
    have hi : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
      polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hp) hn))
    have hc : PolyDecodable (ℕ × List Row) := polyDecodable_prod hn
      (polyDecodable_list (polyDecodable_prod hn hp))
    have hv := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hg)
    refine polyFromRaw hv fun ⟨x, w⟩ => ?_
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := ℕ × List Row) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, sg _ _ (pack hx hw)]

private theorem unitLength {i : PrecedenceConstrainedSchedulingInstance}
    (h : ∀ l ∈ i.1, l = 1) (t : Task i) :
    taskLength i t = 1 := h _ (List.get_mem _ _)

private theorem active {i : PrecedenceConstrainedSchedulingInstance}
    (h : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ)
    (t : Task i) (u : ℕ) : t ∈ running i σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unitLength h]
  omega

private theorem sound {i : PrecedenceConstrainedSchedulingInstance}
    {w : ℕ × List Row} (h : valid i w) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  classical
  obtain ⟨hn, hl, hb, hbn, hd, last, rows, edges⟩ := h
  have cover (t : Task i) : ∃ r ∈ w.2, r.1 = t.val := by
    have down (k : ℕ) : ∃ r ∈ w.2, r.1 = w.1 - 1 - k := by
      induction k with
      | zero => exact last
      | succ k ih =>
        obtain ⟨r, hr, he⟩ := ih
        obtain ⟨s, hs, hs'⟩ := (rows r hr).2.2.1
        exact ⟨s, hs, by omega⟩
    have ht := t.isLt
    obtain ⟨r, hr, he⟩ := down (w.1 - 1 - t.val)
    exact ⟨r, hr, by omega⟩
  choose R hm hj using cover
  let σ := fun t => (R t).2.1
  have order (t s : Task i) (hp : Prec i t s) : σ t < σ s :=
    (edges _ hp).2.2.2 _ (hm t) _ (hm s) (hj t) (hj s)
  refine ⟨⟨⟨hl, hb, fun p hp => ?_, ?_, hd⟩, hn.symm ▸ hbn⟩, σ, ?_, ?_, ?_⟩
  · rw [hn]
    exact ⟨(edges p hp).1, (edges p hp).2.1⟩
  · refine { irrefl := fun t ht => lt_irrefl _ (order t t ht), trans := ?_ }
    intro a b c hab hbc
    obtain ⟨⟨x, y⟩, he, hx, hy⟩ := (edges _ hab).2.2.1 _ hbc rfl
    dsimp only at hx hy
    subst x y
    exact he
  · intro u
    let slot : ↥(running i σ u) → Fin i.2.1 :=
      fun t => ⟨(R t.val).2.2, (rows _ (hm t.val)).2.1⟩
    have hinj : Function.Injective slot := by
      intro t s he
      have ht := (active hl σ _ u).mp t.property
      have hs := (active hl σ _ u).mp s.property
      apply Subtype.ext
      apply Fin.ext
      rw [← hj, ← hj s.val]
      exact (rows _ (hm t.val)).2.2.2 _ (hm s.val) (ht.trans hs.symm) (congrArg Fin.val he)
    simpa using Fintype.card_le_of_injective slot hinj
  · intro t
    rw [unitLength hl]
    exact (rows _ (hm t)).1
  · intro t s hp
    rw [unitLength hl]
    exact order t s hp

-- Number the jobs running at each time by distinct slots in the batch.
private theorem slots {i : PrecedenceConstrainedSchedulingInstance}
    (hl : ∀ l ∈ i.1, l = 1) (σ : Task i → ℕ)
    (hc : ∀ u, (running i σ u).card ≤ i.2.1) :
    ∃ f : Task i → Fin i.2.1, ∀ t s, σ t = σ s → f t = f s → t = s := by
  classical
  have emb (u : ℕ) : Nonempty (↥(running i σ u) ↪ Fin i.2.1) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hc u
  let e := fun u => Classical.choice (emb u)
  let f := fun t => e (σ t) ⟨t, (active hl σ t _).mpr rfl⟩
  have same (t : Task i) (u : ℕ) (h : σ t = u) :
      f t = e u ⟨t, (active hl σ t u).mpr h⟩ := by
    subst u
    rfl
  refine ⟨f, fun t s h he => ?_⟩
  rw [same t _ h, same s _ rfl] at he
  exact congrArg Subtype.val ((e _).injective he)

private theorem complete {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) :
    ∃ w : ℕ × List Row, valid i w ∧ w.2.length = i.1.length ∧ ∀ r ∈ w.2, r.1 < i.1.length := by
  classical
  obtain ⟨⟨hl, hb, hp, ho, hd⟩, hbn⟩ := hw
  obtain ⟨σ, hc, ht, hs⟩ := hf
  obtain ⟨f, hinj⟩ := slots hl σ hc
  let row := fun t : Task i => (t.val, σ t, (f t).val)
  let rs := List.ofFn row
  have mem (t : Task i) : row t ∈ rs := List.mem_ofFn.mpr ⟨t, rfl⟩
  have get (r : Row) (hr : r ∈ rs) : ∃ t, row t = r := List.mem_ofFn.mp hr
  refine ⟨(i.1.length, rs), ?_, List.length_ofFn, ?_⟩
  · refine ⟨rfl, hl, hb, hbn, hd, ?_, ?_, ?_⟩
    · exact ⟨_, mem ⟨i.1.length - 1, by omega⟩, rfl⟩
    · intro r hr
      obtain ⟨t, rfl⟩ := get r hr
      refine ⟨?_, (f t).isLt, ⟨_, mem ⟨t.val - 1, by omega⟩, rfl⟩, ?_⟩
      · have h := ht t
        rw [unitLength hl] at h
        exact h
      · intro s hmem he hslot
        obtain ⟨u, rfl⟩ := get s hmem
        exact congrArg Fin.val (hinj t u he (Fin.ext hslot))
    · intro p hmem
      refine ⟨(hp p hmem).1, (hp p hmem).2, ?_, ?_⟩
      · intro q hq he
        let a : Task i := ⟨p.1, (hp p hmem).1⟩
        let b : Task i := ⟨p.2, (hp p hmem).2⟩
        let c : Task i := ⟨q.2, (hp q hq).2⟩
        have hbc : Prec i b c := by
          change (p.2, q.2) ∈ i.2.2.1
          rw [he]
          exact hq
        exact ⟨(p.1, q.2), ho.trans a b c hmem hbc, rfl, rfl⟩
      · intro r hr s hmem' he he'
        obtain ⟨t, rfl⟩ := get r hr
        obtain ⟨u, rfl⟩ := get s hmem'
        have htu : Prec i t u := by
          change t.val = p.1 at he
          change u.val = p.2 at he'
          unfold Prec
          rw [he, he']
          exact hmem
        have h := hs t u htu
        rw [unitLength hl] at h
        exact h
  · intro r hr
    obtain ⟨t, rfl⟩ := get r hr
    exact t.isLt

private theorem tableBound (rs : List Row) (n : ℕ)
    (h : ∀ r ∈ rs, r.1.size ≤ n ∧ r.2.1.size ≤ n ∧ r.2.2.size ≤ n) :
    (bitEncode rs).length ≤ rs.length * (10 * n + 5) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih fun s hs => h s (by simp [hs])
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Word} {i : PrecedenceConstrainedSchedulingInstance}
    (hx : bitDecode x = some i) {w : ℕ × List Row}
    (h : valid i w) (hlen : w.2.length = i.1.length) (hj : ∀ r ∈ w.2, r.1 < i.1.length) :
    (bitEncode w).length ≤ 2 * x.length + 1 + x.length * (10 * (x.length + 1) + 5) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have small (a : ℕ) (ha : a ≤ x.length) : a.size ≤ x.length :=
    Nat.size_le.mpr (ha.trans_lt (Nat.lt_two_pow_self))
  have hd : i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
    obtain ⟨c, d, rfl, -, hd⟩ := decoded_pair_parts hb
    obtain ⟨e, p, rfl, -, hp⟩ := decoded_pair_parts hd
    rw [← val hp, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    have := length_normalizeNat_le p
    simp only [List.length_append]
    omega
  have hw := small w.1 (h.1 ▸ hn)
  have ht := tableBound w.2 (x.length + 1) fun r hr => by
    have hr' := h.2.2.2.2.2.2.1 r hr
    exact ⟨(small _ ((hj r hr).le.trans hn)).trans (Nat.le_succ _),
      (Nat.size_le_size hr'.1.le).trans hd,
      (small _ (hr'.2.1.le.trans (h.2.2.2.1.le.trans (h.1 ▸ hn)))).trans (Nat.le_succ _)⟩
  change (delimit (bitEncode w.1) ++ bitEncode w.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  exact Nat.add_le_add (by omega) (ht.trans (Nat.mul_le_mul_right _ (hlen.trans_le hn)))

end Helpers

/-- **PARALLEL BATCHING `1|prec;p_i=1;p-batch;b<n|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitPrecedenceParallelBatchingMakespan_mem_NP :
    unitPrecedenceParallelBatchingMakespanDec ∈ Cslib.Complexity.NP
    := by
  classical
  obtain ⟨v, hv, hs⟩ := verifier
  refine ⟨2 * Polynomial.X + 1 + Polynomial.X * (10 * (Polynomial.X + 1) + 5),
    v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x with
  | none => simp [unitPrecedenceParallelBatchingMakespanDec, hx, hs]
  | some i =>
    simp only [unitPrecedenceParallelBatchingMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, h, hl, hj⟩ := complete hw hf
      refine ⟨bitEncode w, ?_, (hs _ _).mpr ⟨i, w, hx, bitDecode_bitEncode w, h⟩⟩
      simpa using short hx h hl hj
    · rintro ⟨w, -, ha⟩
      obtain ⟨j, c, he, -, h⟩ := (hs x w).mp ha
      rw [hx] at he
      cases he
      exact sound h

end MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan
