/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Computability.TuringMachine.Composition

/-!
# NP membership for two-processor unit-time no-wait job shops with chains

`twoProcessorUnitNoWaitJobShopChains_mem_NP` uses a table of job indices, task positions
and binary start times. Local successor checks force coverage of all tasks. Strictly
increasing times along the precedence arcs rule out cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Bits := List Bool

private def carry (c b : Bool) : Bool × Bits := (c && b, [xor c b])

private def finish (c : Bool) : Bits := if c then [true] else []

private theorem copyBits (x : Bits) : scan carry finish false x = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, carry, ih]

private theorem addOne (n : ℕ) :
    scan carry finish true (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    rw [TM2Recursive.encodeNat_eq_cons hn, TM2Recursive.encodeNat_eq_cons (Nat.succ_ne_zero n)]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [scan, carry, h, show (n + 1) % 2 = 1 by omega, copyBits,
        show (n + 1) / 2 = n / 2 by omega]
    · simp [scan, carry, h, show (n + 1) % 2 = 0 by omega,
        ih (n / 2) (by omega), show (n + 1) / 2 = n / 2 + 1 by omega]

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  simpa only [show scan carry finish false = (fun x => x) from funext copyBits] using
    polyScan carry finish false

section Operations

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

/-- A raw polynomial-time operation correct on every successful decoding. -/
private def Computes (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Checks (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem input : Computes (fun a : A => a) :=
  ⟨_, polySelf, fun _ _ h => h⟩

private theorem fixed (b : B) : Computes (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem left {f : A → B × C} (h : Computes f) : Computes (fun a => (f a).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (e x a ha)).1⟩

private theorem right {f : A → B × C} (h : Computes f) : Computes (fun a => (f a).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (e x a ha)).2⟩

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem nextNat {f : A → ℕ} (h : Computes f) : Computes (fun a => f a + 1) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (hg.comp NormalizeMachine.isPolyTime_normalizeNat).comp
    (polyScan carry finish true), fun x a ha => ?_⟩
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode, natRead (e x a ha), addOne]
  exact bitDecode_bitEncode (f a + 1)

private theorem lookup {l : A → List B} {i : A → ℕ} {b : B}
    (hl : Computes l) (hi : Computes i) : Computes (fun a => (l a).getD (i a) b) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨j, hj, d⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hj hg) (polyFrameAt hj hg) (polyConst (bitEncode b)),
    fun x a ha => ?_⟩
  dsimp only
  rw [frameLt_decode (e x a ha), ← natRead (d x a ha)]
  split
  · rename_i h
    have lt := of_decide_eq_true h
    rw [List.getD_eq_getElem _ _ lt]
    exact frameAt_decode (e x a ha) lt
  · rename_i h
    simp only [decide_eq_true_eq] at h
    simp only [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    exact bitDecode_bitEncode b

private theorem below {i : A → ℕ} {l : A → List B} (hi : Computes i) (hl : Computes l) :
    Checks (fun a => i a < (l a).length) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨j, hj, d⟩ := hi
  exact ⟨_, polyFrameLt hj hg, fun x a ha => by
    rw [frameLt_decode (e x a ha), natRead (d x a ha), decide_eq_true_eq]⟩

private theorem equal {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun x a ha => by
    rw [natRead (eu x a ha), natRead (ev x a ha), decide_eq_true_eq]⟩

private theorem less {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun x a ha => by
    rw [natRead (eu x a ha), natRead (ev x a ha), decide_eq_true_eq]⟩

private theorem both {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, eu⟩ := hp
  obtain ⟨v, hv, ev⟩ := hq
  exact ⟨_, combine Bool.and hu hv, fun x a ha => by
    rw [Bool.and_eq_true, eu x a ha, ev x a ha]⟩

private theorem neg {P : A → Prop} (hp : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨u, hu, eu⟩ := hp
  exact ⟨_, polyNotB hu, fun x a ha => by simp [← eu x a ha]⟩

private theorem implies {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using neg (both hp (neg hq))

private theorem joinRead {x y : Bits} {a : A} {b : B}
    (ha : bitDecode x = some a) (hb : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (s, t) => match bitDecode (α := A) s, bitDecode (α := B) t with
      | some r, some v => some (r, v)
      | _, _ => none) = _
  simp [undelimit_delimit, ha, hb]

private theorem every {l : A → List B} {P : A → B → Prop} (hl : Computes l)
    (hp : Checks (fun z : A × B => P z.1 z.2)) :
    Checks (fun a => ∀ b ∈ l a, P a b) := by
  classical
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨u, hu, d⟩ := hp
  refine ⟨_, polyAllF (P := fun x y => u (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) polySelf hg, fun x a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (e x a ha), List.all_eq_true]
  · simp
  intro y b hb
  have h := joinRead ha hb
  exact Bool.eq_iff_iff.mpr (by simpa using d _ _ h)

private theorem existsIn {l : A → List B} {P : A → B → Prop} (hl : Computes l)
    (hp : Checks (fun z : A × B => P z.1 z.2)) :
    Checks (fun a => ∃ b ∈ l a, P a b) := by
  classical
  simpa using neg (every (P := fun a b => ¬ P a b) hl (neg hp))

end Operations

private abbrev Instance := TwoProcessorUnitNoWaitJobShopChainsInstance
private abbrev Row := ℕ × ℕ × ℕ

private def job (i : Instance) (j : ℕ) := i.1.2.1.getD j []

private def entry (i : Instance) (r : Row) := (job i r.1).getD r.2.1 (0, 0)

private def valid (i : Instance) (w : List Row) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧
  (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length ∧
    ∀ b ∈ i.2, (a.1 = b.1 → a.2 = b.2) ∧ (a.2 = b.2 → a.1 = b.1)) ∧
  (0 < i.1.2.1.length → ∃ r ∈ w, r.1 = 0 ∧ r.2.1 = 0) ∧
  ∀ r ∈ w,
    r.1 < i.1.2.1.length ∧ r.2.1 < (job i r.1).length ∧
    (entry i r).1 = 1 ∧ 0 < (entry i r).2 ∧ (entry i r).2 < 3 ∧ r.2.2 < i.1.2.2 ∧
    (r.1 + 1 < i.1.2.1.length → ∃ s ∈ w, s.1 = r.1 + 1 ∧ s.2.1 = 0) ∧
    (r.2.1 + 1 < (job i r.1).length → ∃ s ∈ w, s.1 = r.1 ∧ s.2.1 = r.2.1 + 1) ∧
    ∀ s ∈ w,
      ((entry i r).2 = (entry i s).2 → r.2.2 = s.2.2 → r.1 = s.1 ∧ r.2.1 = s.2.1) ∧
      (r.1 = s.1 → s.2.1 = r.2.1 + 1 →
        ¬ (entry i r).2 = (entry i s).2 ∧ s.2.2 = r.2.2 + 1) ∧
      ∀ a ∈ i.2, a.1 = r.1 → a.2 = s.1 → r.2.2 < s.2.2

set_option maxHeartbeats 2000000 in
-- The conjunction expands into a separate polynomial-time proof for each projection.
private theorem checkValid : Checks (fun z : Instance × List Row => valid z.1 z.2) := by
  unfold valid entry job
  repeat' first
    | apply both
    | apply every
    | apply existsIn
    | apply neg
    | apply implies
    | apply equal
    | apply below
    | apply less
    | exact input
    | apply lookup
    | apply nextNat
    | apply left
    | apply right
    | apply fixed

private theorem verifier :
    ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w,
      R (x, w) = true ↔ ∃ i t, bitDecode x = some i ∧ bitDecode w = some t ∧ valid i t := by
  obtain ⟨g, hg, he⟩ := checkValid
  let R := fun q : Bits × Bits => (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := List Row) q.2).isSome && g (delimit q.1 ++ q.2)
  refine ⟨R, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hn := polyDecodable_nat
    have hp := polyDecodable_prod hn hn
    have hi : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hp)) hn))
      (polyDecodable_list hp)
    have ht : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hn hp)
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw))
      ((polyPack hx hw).comp hg))
    rintro ⟨x, w⟩
    simp only [R, Function.comp_apply, show bitEncode (x, w) =
      delimit (bitEncode x) ++ bitEncode w from rfl, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · cases hx : bitDecode (α := Instance) x with
    | none => simp [R, hx]
    | some i =>
      cases hw : bitDecode (α := List Row) w with
      | none => simp [R, hw]
      | some t =>
        have h := joinRead hx hw
        simpa [R, hx, hw] using he _ _ h

private theorem job_get (i : Instance) (j : Fin i.1.2.1.length) :
    job i j = i.1.2.1.get j := List.getD_eq_getElem _ _ j.isLt

private def row (i : Instance) (σ : Task i.1 → ℕ) (t : Task i.1) : Row :=
  (t.1, t.2, σ t)

private theorem entry_row (i : Instance) (σ : Task i.1 → ℕ) (t : Task i.1) :
    entry i (row i σ t) = (taskLength i.1 t, taskProcessor i.1 t) := by
  simp only [entry, row, job_get, List.getD_eq_getElem _ _ t.2.isLt]
  rfl

private theorem sound {i : Instance} {w : List Row} (h : valid i w) :
    WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsFeasible i := by
  obtain ⟨hm, hd, ha, hzero, hr⟩ := h
  have first (j : ℕ) (hj : j < i.1.2.1.length) : ∃ t, (j, 0, t) ∈ w := by
    induction j with
    | zero =>
      obtain ⟨⟨j, k, t⟩, hw, hu, hv⟩ := hzero hj
      dsimp only at hu hv
      subst j k
      exact ⟨t, hw⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih (by omega)
      obtain ⟨⟨u, v, s⟩, hw, hu, hv⟩ := (hr _ ht).2.2.2.2.2.2.1 hj
      dsimp only at hu hv
      subst u v
      exact ⟨s, hw⟩
  have pos (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length := by
    obtain ⟨t, ht⟩ := first j j.isLt
    rw [← job_get]
    exact (hr _ ht).2.1
  have cover (t : Task i.1) : ∃ s, (t.1.val, t.2.val, s) ∈ w := by
    obtain ⟨j, k, hk⟩ := t
    dsimp only
    induction k with
    | zero => exact first j j.isLt
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih (by omega)
      have hk' : k + 1 < (job i j).length := by rwa [job_get]
      obtain ⟨⟨u, v, s⟩, hw, hu, hv⟩ := (hr _ ht).2.2.2.2.2.2.2.1 hk'
      dsimp only at hu hv
      subst u v
      exact ⟨s, hw⟩
  choose σ hs using cover
  have facts (t : Task i.1) := hr (row i σ t) (hs t)
  have unit (t : Task i.1) : taskLength i.1 t = 1 := by
    have e := (facts t).2.2.1
    rwa [entry_row] at e
  have proc (t : Task i.1) : 1 ≤ taskProcessor i.1 t ∧ taskProcessor i.1 t ≤ i.1.1 := by
    have e := (facts t).2.2.2.1
    have f := (facts t).2.2.2.2.1
    rw [entry_row] at e f
    rw [hm]
    exact ⟨e, Nat.le_of_lt_succ f⟩
  have pair (t u : Task i.1) := (facts t).2.2.2.2.2.2.2.2 (row i σ u) (hs u)
  simp only [entry_row] at pair
  simp only [row] at pair
  have adj (j : Fin i.1.2.1.length) (k l : Fin (i.1.2.1.get j).length)
      (e : l.val = k.val + 1) := (pair ⟨j, k⟩ ⟨j, l⟩).2.1 rfl e
  have arc (j l : Fin i.1.2.1.length) (e : Arc i j l)
      (k : Fin (i.1.2.1.get j).length) (m : Fin (i.1.2.1.get l).length) :
      σ ⟨j, k⟩ < σ ⟨l, m⟩ := (pair ⟨j, k⟩ ⟨l, m⟩).2.2 _ e rfl rfl
  have acyclic (j l) (e : Relation.TransGen (Arc i) j l) :
      σ ⟨j, ⟨0, pos j⟩⟩ < σ ⟨l, ⟨0, pos l⟩⟩ := by
    induction e with
    | single e => exact arc _ _ e _ _
    | tail _ e ih => exact ih.trans (arc _ _ e _ _)
  refine ⟨⟨⟨by omega, ?_, ?_, ?_, hd⟩, hm, ?_, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
    fun a h b g e => Prod.ext e (((ha a h).2.2 b g).1 e),
    fun a h b g e => Prod.ext (((ha a h).2.2 b g).2 e) e,
    fun j e => lt_irrefl _ (acyclic j j e)⟩, σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
    exact List.length_pos_iff.mp (pos j)
  · intro l hl t ht
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    exact proc ⟨j, k⟩
  · intro l hl
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
    rw [List.isChain_iff_getElem]
    exact fun k hk => (adj j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).1
  · intro l hl t ht
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hl
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    exact unit ⟨j, k⟩
  · rintro ⟨j, k⟩ ⟨l, m⟩ hp he
    obtain ⟨ej, ek⟩ := (pair ⟨j, k⟩ ⟨l, m⟩).1 hp he
    have : j = l := Fin.ext ej
    subst l
    rw [show k = m from Fin.ext ek]
  · intro t u _ e
    rw [unit]
    exact e
  · intro j k l e
    rw [unit]
    exact (adj j k l e).2
  · intro j k _
    rw [unit]
    exact (facts ⟨j, k⟩).2.2.2.2.2.1
  · intro j l e k m _ _
    rw [unit]
    exact arc j l e k m

private def table (i : Instance) (σ : Task i.1 → ℕ) : List Row :=
  (List.ofFn fun j : Fin i.1.2.1.length =>
    List.ofFn fun k : Fin (i.1.2.1.get j).length => row i σ ⟨j, k⟩).flatten

private theorem mem_table {i : Instance} {σ : Task i.1 → ℕ} {r : Row} :
    r ∈ table i σ ↔ ∃ t, row i σ t = r := by
  simp only [table, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨l, ⟨j, rfl⟩, h⟩
    obtain ⟨k, e⟩ := List.mem_ofFn.mp h
    exact ⟨⟨j, k⟩, e⟩
  · rintro ⟨⟨j, k⟩, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩

private theorem table_length (i : Instance) (σ : Task i.1 → ℕ) :
    (table i σ).length = (i.1.2.1.map List.length).sum := by
  simp only [table, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn]
  rw [← Function.comp_def (f := List.length) (g := i.1.2.1.get), ← List.map_ofFn,
    List.ofFn_get]

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : TwoProcessorUnitNoWaitJobShopChainsFeasible i) :
    ∃ σ, valid i (table i σ) := by
  obtain ⟨⟨-, hn, hp, hc, hd⟩, hm, hu, hb, ht, hh, -⟩ := hw
  obtain ⟨σ, hi, -, hw, he, ha⟩ := hf
  have pos (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_iff.mpr (hn _ (List.get_mem _ j))
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hu _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  let start (j : Fin i.1.2.1.length) := σ ⟨j, ⟨0, pos j⟩⟩
  have time (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
      σ ⟨j, k⟩ = start j + k.val := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < (i.1.2.1.get j).length := by omega
      rw [hw j ⟨k, hk'⟩ _ rfl, unit, ih hk']
      rfl
  let last (j : Fin i.1.2.1.length) : Fin (i.1.2.1.get j).length :=
    ⟨(i.1.2.1.get j).length - 1, by have := pos j; omega⟩
  have lastEq (j) : (last j).val + 1 = (i.1.2.1.get j).length := by
    have := pos j
    simp only [last]
    omega
  have leLast (j) (k : Fin (i.1.2.1.get j).length) : σ ⟨j, k⟩ ≤ σ ⟨j, last j⟩ := by
    rw [time, time]
    have := lastEq j
    omega
  have first (n : ℕ) (h : n < i.1.2.1.length) :
      ∃ r ∈ table i σ, r.1 = n ∧ r.2.1 = 0 := by
    let j : Fin i.1.2.1.length := ⟨n, h⟩
    exact ⟨_, mem_table.mpr ⟨⟨j, ⟨0, pos j⟩⟩, rfl⟩, rfl, rfl⟩
  refine ⟨σ, hm, hd, fun a h => ⟨(hb a h).1, (hb a h).2, fun b g =>
    ⟨fun e => congrArg Prod.snd (ht a h b g e), fun e => congrArg Prod.fst (hh a h b g e)⟩⟩,
    first 0, fun r hr => ?_⟩
  obtain ⟨⟨j, k⟩, rfl⟩ := mem_table.mp hr
  have proc : 1 ≤ taskProcessor i.1 ⟨j, k⟩ ∧ taskProcessor i.1 ⟨j, k⟩ ≤ i.1.1 :=
    hp _ (List.get_mem _ j) _ (List.get_mem _ k)
  rw [hm] at proc
  have endTime := he j _ (lastEq j)
  rw [unit] at endTime
  simp only [entry_row]
  refine ⟨j.isLt, ?_, unit _, proc.1, Nat.lt_succ_of_le proc.2,
    lt_of_le_of_lt (leLast j k) endTime, first _, ?_, fun s hs => ?_⟩
  · simp only [row, job_get]
    exact k.isLt
  · simp only [row, job_get]
    intro hk
    exact ⟨_, mem_table.mpr ⟨⟨j, ⟨k.val + 1, hk⟩⟩, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨l, m⟩, rfl⟩ := mem_table.mp hs
  simp only [entry_row]
  simp only [row]
  refine ⟨fun p e => ?_, fun e => ?_, fun a h e f => ?_⟩
  · have eq := hi ⟨j, k⟩ ⟨l, m⟩ p e
    exact ⟨congrArg (fun t : Task i.1 => t.1.val) eq,
      congrArg (fun t : Task i.1 => t.2.val) eq⟩
  · have ej : j = l := Fin.ext e
    subst l
    intro ek
    have em : m = ⟨k.val + 1, by omega⟩ := Fin.ext ek
    have ne := List.isChain_iff_getElem.mp (hc _ (List.get_mem _ j)) k.val (by omega)
    have eq := hw j k m ek
    rw [unit] at eq
    refine ⟨?_, eq⟩
    rw [em]
    exact ne
  · have arc : Arc i j l := by
      unfold Arc
      rwa [← e, ← f, Prod.mk.eta]
    have hlt := ha j l arc _ ⟨0, pos l⟩ (lastEq j) rfl
    rw [unit] at hlt
    apply lt_of_le_of_lt (leLast j k)
    apply lt_of_lt_of_le (show σ ⟨j, last j⟩ < start l from hlt)
    rw [time]
    exact Nat.le_add_right _ _

private theorem input_bounds {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (i.1.2.1.map List.length).sum ≤ x.length ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
  obtain ⟨m, y, rfl, -, hy⟩ := decoded_pair_parts hp
  obtain ⟨l, d, rfl, hl, hd⟩ := decoded_pair_parts hy
  have hj := decoded_list_length_le hl
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hl
  have hn : i.1.2.2.size ≤ d.length + 1 := by
    rw [← natRead hd, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le d
  simp only [List.length_append, length_delimit]
  exact ⟨hj.trans (by omega), hs.trans (by omega), hn.trans (by omega)⟩

private theorem row_bound (w : List Row) (n : ℕ)
    (h : ∀ r ∈ w, r.1.size ≤ n ∧ r.2.1.size ≤ n ∧ r.2.2.size ≤ n + 1) :
    (bitEncode w).length ≤ w.length * (10 * n + 7) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons r w ih =>
    have hr := h r List.mem_cons_self
    have hw := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode w).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode, List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    {σ : Task i.1 → ℕ} (h : valid i (table i σ)) :
    (bitEncode (table i σ)).length ≤ x.length * (10 * x.length + 7) := by
  obtain ⟨hj, hs, hd⟩ := input_bounds hx
  have hn : x.length < 2 ^ x.length := Nat.lt_two_pow_self
  refine le_trans (row_bound _ x.length ?_) (Nat.mul_le_mul_right _ ?_)
  · intro r hr
    have ht := (h.2.2.2.2 r hr).2.2.2.2.2.1
    obtain ⟨⟨j, k⟩, rfl⟩ := mem_table.mp hr
    have hk : (i.1.2.1.get j).length ≤ (i.1.2.1.map List.length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))
    exact ⟨Nat.size_le.mpr ((j.isLt.trans_le hj).trans hn),
      Nat.size_le.mpr ((k.isLt.trans_le (hk.trans hs)).trans hn),
      (Nat.size_le_size ht.le).trans hd⟩
  · rwa [table_length]

end Helpers

open MetaMathlibExt.BitstringEncoding

/-- **TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitNoWaitJobShopChains_mem_NP :
    twoProcessorUnitNoWaitJobShopChainsDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hR, hv⟩ := verifier
  refine ⟨Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 7), R, hR, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  cases hx : bitDecode (α := TwoProcessorUnitNoWaitJobShopChainsInstance) x with
  | none => simp [twoProcessorUnitNoWaitJobShopChainsDec, hx, hv]
  | some i =>
    simp only [twoProcessorUnitNoWaitJobShopChainsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, h⟩ := complete hw hf
      exact ⟨_, short hx h, (hv _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, h⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, t, hj, -, ht⟩ := (hv x w).mp h
      rw [hx] at hj
      cases hj
      exact sound ht

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains
