/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to the multipurpose-machine job shop with two machines and three jobs

We prove `satDec_polyManyOneRed_multiPurposeJobShopThreeJobs` by reducing binary PARTITION.
The first job contains the items, each eligible on both machines. Each of the other jobs
uses a single machine and contains a long operation for each position of the first job.
An item can run just before its corresponding long operation on the chosen machine.
The long operations separate successive items even when the machine loads differ.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs

section Helpers

open Finset BitstringEncoding ComplexityTheory

/-- The item chain and the two chains of long operations. -/
private abbrev shop (ws : List ℕ) (b : ℕ) : MPMJobShopInstance :=
  (2, [ws.map (fun w => (w, [1, 2])), List.replicate ws.length (2 * b + 1, [1]),
    List.replicate ws.length (2 * b + 1, [2])], ws.length * (2 * b + 1) + b)

private theorem wellFormed_shop {ws : List ℕ} (hne : ws ≠ []) (b : ℕ) :
    WellFormed (shop ws b) := by
  have hn : ws.length ≠ 0 := by simpa using hne
  simp [WellFormed, MPMWellFormed, List.mem_replicate, hne, hn]

/-- A row and a column index into the rectangular shop. -/
private abbrev Grid (ws : List ℕ) := Fin 3 × Fin ws.length

private theorem rowLength (ws : List ℕ) (b : ℕ) (j : Fin 3) :
    ((shop ws b).2.1.get j).length = ws.length := by
  fin_cases j
  · exact List.length_map _
  · exact List.length_replicate
  · exact List.length_replicate

/-- The rectangular coordinates of operations of the constructed instance. -/
private def gridEquiv (ws : List ℕ) (b : ℕ) : Grid ws ≃ Operation (shop ws b) where
  toFun t := ⟨t.1, Fin.cast (rowLength ws b t.1).symm t.2⟩
  invFun t := (t.1, Fin.cast (rowLength ws b t.1) t.2)
  left_inv := by rintro ⟨j, k⟩; simp
  right_inv := by rintro ⟨j, k⟩; simp

/-- The duration in rectangular coordinates. -/
private def duration (ws : List ℕ) (b : ℕ) (t : Grid ws) : ℕ :=
  if t.1 = 0 then ws.get t.2 else 2 * b + 1

/-- The allowed machines in rectangular coordinates. -/
private def machines (j : Fin 3) : List ℕ := if j = 0 then [1, 2] else [j.val]

private theorem length_grid (ws : List ℕ) (b : ℕ) (t : Grid ws) :
    opLength (shop ws b) (gridEquiv ws b t) = duration ws b t := by
  obtain ⟨j, k⟩ := t
  fin_cases j
  · change ((ws.map (fun w => (w, ([1, 2] : List ℕ)))).get
        ⟨k.val, by simp⟩).1 = ws.get k
    simp
  · change ((List.replicate ws.length (2 * b + 1, ([1] : List ℕ))).get
        ⟨k.val, by simp⟩).1 = 2 * b + 1
    simp
  · change ((List.replicate ws.length (2 * b + 1, ([2] : List ℕ))).get
        ⟨k.val, by simp⟩).1 = 2 * b + 1
    simp

private theorem eligible_grid (ws : List ℕ) (b : ℕ) (t : Grid ws) :
    eligible (shop ws b) (gridEquiv ws b t) = machines t.1 := by
  obtain ⟨j, k⟩ := t
  fin_cases j
  · change ((ws.map (fun w => (w, ([1, 2] : List ℕ)))).get
        ⟨k.val, by simp⟩).2 = [1, 2]
    simp
  · change ((List.replicate ws.length (2 * b + 1, ([1] : List ℕ))).get
        ⟨k.val, by simp⟩).2 = [1]
    simp
  · change ((List.replicate ws.length (2 * b + 1, ([2] : List ℕ))).get
        ⟨k.val, by simp⟩).2 = [2]
    simp

private theorem chain_order {n : ℕ} (s p : Fin n → ℕ)
    (h : ∀ i j, j.val = i.val + 1 → s i + p i ≤ s j) (i j : Fin n)
    (hij : i.val < j.val) : s i + p i ≤ s j := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact (Nat.not_lt_zero _ hij).elim
  | succ j ih =>
    change i.val < j + 1 at hij
    by_cases e : i.val = j
    · exact h _ _ (congrArg (· + 1) e.symm)
    · have hj' : j < n := by omega
      have h₁ := ih hj' (show i.val < (⟨j, hj'⟩ : Fin n).val by change i.val < j; omega)
      have h₂ := h ⟨j, hj'⟩ ⟨j + 1, hj⟩ rfl
      exact h₁.trans ((Nat.le_add_right _ _).trans h₂)

private theorem interval_capacity {α : Type} (S : Finset α)
    (start len : α → ℕ) (d : ℕ) (hd : ∀ i ∈ S, start i + len i ≤ d)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < len i → 0 < len j →
      start i + len i ≤ start j ∨ start j + len j ≤ start i) :
    ∑ i ∈ S, len i ≤ d := by
  classical
  let slots (i : α) := Ico (start i) (start i + len i)
  have hdis : (S : Set α).PairwiseDisjoint slots := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp ht
    obtain ⟨h₃, h₄⟩ := mem_Ico.mp hu
    have h := hs i hi j hj hij (by omega) (by omega)
    omega
  have hsub : S.biUnion slots ⊆ range d := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le (hd i hi))
  simpa only [card_biUnion hdis, slots, Nat.card_Ico, Nat.add_sub_cancel_left, card_range]
    using card_le_card hsub

private theorem split_of_schedule {ws : List ℕ} {b : ℕ} (ht : ws.sum = b * 2)
    (h : MultiPurposeJobShopThreeJobsFeasible (shop ws b)) :
    ∃ S : Finset (Fin ws.length), ∑ i ∈ S, ws.get i = b := by
  obtain ⟨a, σ, ⟨hel, hmach, hchain⟩, hend⟩ := h
  let e := gridEquiv ws b
  let side (m : ℕ) : Finset (Fin ws.length) := univ.filter fun i => a (e (0, i)) = m
  have hm (t : Grid ws) : a (e t) ∈ machines t.1 := by
    simpa only [e, eligible_grid] using hel (e t)
  have hd (t : Grid ws) : σ (e t) + duration ws b t ≤ (shop ws b).2.2 := by
    obtain ⟨j, i⟩ := t
    let last : Fin ws.length := ⟨ws.length - 1, by have := i.isLt; omega⟩
    have hlast := hend j (e (j, last)).2 (by
      change ws.length - 1 + 1 = ((shop ws b).2.1.get j).length
      rw [rowLength]
      have := i.isLt
      omega)
    change σ (e (j, last)) + opLength _ (e (j, last)) ≤ _ at hlast
    rw [show opLength (shop ws b) (e (j, last)) = duration ws b (j, last) from
      length_grid ws b (j, last)] at hlast
    by_cases hi : i = last
    · exact (congrArg (fun x => σ (e (j, x)) + duration ws b (j, x)) hi).le.trans hlast
    · have hil : i.val < last.val := by
        have := i.isLt
        have hn : i.val ≠ last.val := fun he => hi (Fin.ext he)
        change i.val ≠ ws.length - 1 at hn
        change i.val < ws.length - 1
        omega
      have hb := chain_order (fun i => σ (e (j, i))) (fun i => duration ws b (j, i))
        (fun k k' hk => by
          have hh := hchain j (e (j, k)).2 (e (j, k')).2 hk
          change σ (e (j, k)) + opLength _ (e (j, k)) ≤ σ (e (j, k')) at hh
          rw [show opLength (shop ws b) (e (j, k)) = duration ws b (j, k) from
            length_grid ws b (j, k)] at hh
          exact hh) i last hil
      omega
  have bound (m : Fin 3) (hm₀ : m ≠ 0) : ∑ i ∈ side m.val, ws.get i ≤ b := by
    let items : Finset (Grid ws) := (side m.val).image fun i => (0, i)
    let fillers := (univ : Finset (Fin ws.length)).image fun i => (m, i)
    have hdis : Disjoint items fillers := by
      simp only [items, fillers, disjoint_left, mem_image, mem_univ, true_and]
      rintro _ ⟨i, _, rfl⟩ ⟨k, hk⟩
      exact hm₀ (congrArg Prod.fst hk)
    have hside (t : Grid ws) (ht : t ∈ items ∪ fillers) : a (e t) = m.val := by
      rcases mem_union.mp ht with ht | ht
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp hi).2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
        simpa [machines, hm₀] using hm (m, i)
    have hcap := interval_capacity (items ∪ fillers) (fun t => σ (e t)) (duration ws b)
      (shop ws b).2.2 (fun t _ => hd t) (by
        intro t ht u hu hne hp hq
        simpa only [e, length_grid] using
          hmach (e t) (e u) (e.injective.ne hne) ((hside t ht).trans (hside u hu).symm)
            (by simpa only [e, length_grid]) (by simpa only [e, length_grid]))
    rw [sum_union hdis] at hcap
    unfold items fillers at hcap
    rw [sum_image (fun i _ j _ h => (Prod.mk.inj h).2),
      sum_image (fun i _ j _ h => (Prod.mk.inj h).2)] at hcap
    simp [duration, hm₀] at hcap
    change ∑ i ∈ side m.val, ws[i.val] ≤ b
    omega
  have hcomp : side 1 = (side 2)ᶜ := by
    ext i
    have he : a (e (0, i)) = 1 ∨ a (e (0, i)) = 2 := by
      simpa [machines] using hm (0, i)
    simp [side]
    omega
  have h₁ : ∑ i ∈ side 1, ws.get i ≤ b := bound 1 (by decide)
  have h₂ : ∑ i ∈ side 2, ws.get i ≤ b := bound 2 (by decide)
  rw [hcomp] at h₁
  have hs := sum_add_sum_compl (side 2) ws.get
  rw [show ∑ i, ws.get i = ws.sum from Fin.sum_univ_getElem ws] at hs
  exact ⟨side 2, by omega⟩

private theorem schedule_of_split {ws : List ℕ} {b : ℕ} (ht : ws.sum = b * 2)
    (S : Finset (Fin ws.length)) (hS : ∑ i ∈ S, ws.get i = b) :
    MultiPurposeJobShopThreeJobsFeasible (shop ws b) := by
  let B := 2 * b + 1
  let e := gridEquiv ws b
  let side (m : ℕ) := if m = 1 then S else Sᶜ
  let cpu (t : Grid ws) := if t.1 = 0 then (if t.2 ∈ S then 1 else 2) else t.1.val
  let before (m : ℕ) (i : Fin ws.length) := (side m).filter (· < i)
  let through (m : ℕ) (i : Fin ws.length) := (side m).filter (· ≤ i)
  let load (s : Finset (Fin ws.length)) := ∑ j ∈ s, ws.get j
  let start (t : Grid ws) :=
    t.2.val * B + if t.1 = 0 then load (before (cpu t) t.2) else load (through (cpu t) t.2)
  have hside (m : ℕ) : load (side m) = b := by
    have hh := sum_add_sum_compl S ws.get
    rw [show ∑ i, ws.get i = ws.sum from Fin.sum_univ_getElem ws] at hh
    by_cases hm : m = 1
    · simpa [side, hm, load] using hS
    · simp only [side, hm, ite_false, load]
      omega
  have own (i : Fin ws.length) : i ∈ side (cpu (0, i)) := by
    by_cases hi : i ∈ S <;> simp [cpu, side, hi]
  have hitem (i : Fin ws.length) :
      start (0, i) + duration ws b (0, i) =
        i.val * B + load (through (cpu (0, i)) i) := by
    have he : through (cpu (0, i)) i = insert i (before (cpu (0, i)) i) := by
      ext j
      simp only [through, before, mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hji⟩
        exact hji.eq_or_lt.imp_right (fun h => ⟨hj, h⟩)
      · rintro (h | ⟨hj, hji⟩)
        · subst j
          exact ⟨own i, le_rfl⟩
        · exact ⟨hj, hji.le⟩
    simp [start, duration, he, load, sum_insert, before, Nat.add_left_comm, Nat.add_comm]
  have hfinish (t : Grid ws) :
      start t + duration ws b t ≤ (t.2.val + 1) * B + load (through (cpu t) t.2) := by
    obtain ⟨j, i⟩ := t
    by_cases hj : j = 0
    · subst j
      rw [hitem]
      change i.val * B + load (through (cpu (0, i)) i) ≤
        (i.val + 1) * B + load (through (cpu (0, i)) i)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right B (Nat.le_succ _)) _
    · simp [start, duration, hj, Nat.add_mul, B]
      omega
  have hsched (t u : Grid ws) (hi : t.2 < u.2) (hm : cpu t = cpu u) :
      start t + duration ws b t ≤ start u := by
    change _ ≤ u.2.val * B + (if u.1 = 0 then load (before (cpu u) u.2)
      else load (through (cpu u) u.2))
    refine (hfinish t).trans (Nat.add_le_add (Nat.mul_le_mul_right B hi) ?_)
    split
    · rw [hm]
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨hj, hji⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, hji.trans_lt hi⟩
    · rw [hm]
      apply sum_le_sum_of_subset
      intro j hj
      obtain ⟨hj, hji⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, hji.trans hi.le⟩
  have hpair (t u : Grid ws) (hne : t ≠ u) (hm : cpu t = cpu u) :
      start t + duration ws b t ≤ start u ∨ start u + duration ws b u ≤ start t := by
    rcases lt_trichotomy t.2 u.2 with hi | hi | hi
    · exact Or.inl (hsched t u hi hm)
    · obtain ⟨j, i⟩ := t
      obtain ⟨k, l⟩ := u
      change i = l at hi
      subst l
      by_cases hj : j = 0
      · subst j
        have hk : k ≠ 0 := fun hk => hne (by simp [hk])
        left
        rw [hitem, hm]
        simp [start, hk]
      · by_cases hk : k = 0
        · subst k
          right
          rw [hitem, ← hm]
          simp [start, hj]
        · have h : j = k := Fin.ext (by simpa [cpu, hj, hk] using hm)
          exact (hne (by simp [h])).elim
    · exact Or.inr (hsched u t hi hm.symm)
  refine ⟨cpu ∘ e.symm, start ∘ e.symm, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective t
    simp only [Function.comp_apply, Equiv.symm_apply_apply, e, eligible_grid]
    by_cases hj : j = 0
    · subst j
      by_cases hi : i ∈ S <;> simp [cpu, machines, hi]
    · simp [cpu, machines, hj]
  · intro t u hne hm _ _
    obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨u, rfl⟩ := e.surjective u
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hm ⊢
    simpa only [e, length_grid] using hpair t u (fun h => hne (congrArg e h)) hm
  · intro j k l hkl
    let i := Fin.cast (rowLength ws b j) k
    let i' := Fin.cast (rowLength ws b j) l
    have hlt : i < i' := by change k.val < l.val; omega
    change start (j, i) + opLength _ (e (j, i)) ≤ start (j, i')
    rw [length_grid]
    have hjob (r : Fin 3) (x y : Fin ws.length) (hxy : x < y) :
        start (r, x) + duration ws b (r, x) ≤ start (r, y) := by
      by_cases hr : r = 0
      · subst r
        rw [hitem]
        have hh : load (through (cpu (0, x)) x) ≤ b :=
          (sum_le_sum_of_subset (filter_subset _ _)).trans_eq (hside _)
        have hd : (x.val + 1) * B ≤ y.val * B := Nat.mul_le_mul_right B hxy
        rw [Nat.add_mul, Nat.one_mul] at hd
        change x.val * B + load (through (cpu (0, x)) x) ≤
          y.val * B + load (before (cpu (0, y)) y)
        omega
      · exact hsched _ _ hxy (by simp [cpu, hr])
    exact hjob j i i' hlt
  · intro j k _
    let i := Fin.cast (rowLength ws b j) k
    change start (j, i) + opLength _ (e (j, i)) ≤ _
    rw [length_grid]
    have hh : load (through (cpu (j, i)) i) ≤ b :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_eq (hside _)
    exact (hfinish _).trans (Nat.add_le_add (Nat.mul_le_mul_right B i.isLt) hh)

private theorem feasible_shop_iff (ws : List ℕ) (b : ℕ) (ht : ws.sum = b * 2) :
    MultiPurposeJobShopThreeJobsFeasible (shop ws b) ↔
      ∃ xs : List ℕ, xs.Sublist ws ∧ xs.sum = b := by
  have h := List.exists_sublist_map_sum_eq_iff (List.finRange ws.length)
    (List.nodup_finRange _) ws.get b
  rw [← List.ofFn_eq_map, List.ofFn_get] at h
  rw [h]
  constructor
  · intro hf
    obtain ⟨S, hS⟩ := split_of_schedule ht hf
    exact ⟨S, fun _ _ => List.mem_finRange _, hS⟩
  · rintro ⟨S, _, hS⟩
    exact schedule_of_split ht S hS

open Computability
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-- Encode an operation in its enclosing job frame. -/
private def opFrame (ms : List ℕ) (p : List Bool) : List Bool :=
  delimit (delimit p ++ bitEncode ms)

private theorem polyOpFrame (ms : List ℕ) {p : List Bool → List Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun x => opFrame ms (p x)) :=
  (polyPack hp (polyConst (bitEncode ms))).comp polyDelimit

/-- Rewrite each length frame as an operation eligible on both machines. -/
private def itemFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => opFrame [1, 2] [])

private theorem opFrame_payload (p : List Bool) :
    p.flatMap (fun b => [true, true, true, b]) ++ opFrame [1, 2] [] = opFrame [1, 2] p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [List.flatMap_cons, List.append_assoc, ih]
    rfl

private theorem itemFrames_encode (ws : List ℕ) :
    itemFrames (bitEncode ws) = bitEncode (ws.map fun w => (w, ([1, 2] : List ℕ))) := by
  induction ws with
  | nil => exact blocks_nil _ _ _
  | cons w ws ih =>
    rw [bitEncode_cons, itemFrames, blocks_frame, List.nil_append, ← itemFrames, ih,
      opFrame_payload, List.map_cons, bitEncode_cons]
    rfl

/-- Include an initial zero item so the three jobs always have an operation. -/
private def weightFrames (x : List Bool) := false :: afterFrame x

/-- A unary counter of the items, including the zero at the head. -/
private def marks (x : List Bool) := frameMarks (weightFrames x)

private theorem polyWeightFrames : IsPolyTime weightFrames :=
  polyAppend (polyConst [false]) polyAfterFrame

private theorem polyMarks : IsPolyTime marks :=
  polyWeightFrames.comp (polyScan marksStep (fun _ => []) false)

/-- The binary length of a fixed-machine operation. -/
private def longBits (x : List Bool) :=
  encodeNat (2 * decodeNat (firstFrame x) + 1)

private theorem polyLongBits : IsPolyTime longBits := by
  have hm := polyEncodeMul (polyConst (encodeNat 2)) polyFirstFrame
  change IsPolyTime (fun x => encodeNat (2 * decodeNat (firstFrame x) + 1))
  simpa only [decode_encodeNat] using polyEncodeAdd hm (polyConst (encodeNat 1))

/-- Encode one fixed-machine job with as many operations as there are items. -/
private def fixedFrames (m : ℕ) (x : List Bool) :=
  (List.range (marks x).length).flatMap (fun _ => opFrame [m] (longBits x))

private theorem polyFixedFrames (m : ℕ) : IsPolyTime (fixedFrames m) :=
  polyTabulate (f := fun _ x => opFrame [m] (longBits x)) polyMarks
    ⟨Turing.idComputableInPolyTime _⟩ (polyOpFrame [m] (polyAfterFrame.comp polyLongBits))

/-- Sum the fixed-machine load and the target share of item work. -/
private def deadlineBits (x : List Bool) :=
  encodeNat ((marks x).length * decodeNat (longBits x) + decodeNat (firstFrame x))

private theorem polyDeadlineBits : IsPolyTime deadlineBits := by
  have hn := (polyMarks.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have hp : IsPolyTime (fun x => encodeNat (marks x).length) := by
    have hf (p : List Bool) : firstFrame (delimit p) = p := by
      simpa only [List.append_nil] using firstFrame_delimit p []
    change IsPolyTime (fun x => firstFrame (delimit (encodeNat (marks x).length))) at hn
    simpa only [hf] using hn
  change IsPolyTime (fun x => encodeNat ((marks x).length * decodeNat (longBits x) +
    decodeNat (firstFrame x)))
  simpa only [decode_encodeNat] using
    polyEncodeAdd (polyEncodeMul hp polyLongBits) polyFirstFrame

/-- Pack the three jobs and their deadline into the canonical instance encoding. -/
private def assemble (x : List Bool) :=
  delimit (encodeNat 2) ++
    (delimit (delimit (itemFrames (weightFrames x)) ++
      (delimit (fixedFrames 1 x) ++ delimit (fixedFrames 2 x))) ++ deadlineBits x)

private theorem polyAssemble : IsPolyTime assemble :=
  polyPack (polyConst (encodeNat 2))
    (polyPack (polyPack (polyWeightFrames.comp (polyBlocks _ _ _))
      (polyPack (polyFixedFrames 1) ((polyFixedFrames 2).comp polyDelimit))) polyDeadlineBits)

private theorem weightFrames_encodeSS (ws : List ℕ) (b : ℕ) :
    weightFrames (encodeSS ws b) = bitEncode (0 :: ws) := by
  rw [weightFrames, encodeSS, afterFrame_delimit, bitEncode_cons]
  change false :: ws.flatMap _ = false :: ((ws.map encodeNat).map delimit).flatten
  simp [List.flatMap_def, List.map_map, Function.comp_def]

private theorem assemble_encodeSS (ws : List ℕ) (b : ℕ) :
    assemble (encodeSS ws b) = bitEncode (shop (0 :: ws) b) := by
  have hm : (marks (encodeSS ws b)).length = (0 :: ws).length := by
    rw [marks, weightFrames_encodeSS]
    change (frameMarks (((0 :: ws).map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have ht : firstFrame (encodeSS ws b) = encodeNat b := firstFrame_delimit _ _
  have hl : longBits (encodeSS ws b) = encodeNat (2 * b + 1) := by
    rw [longBits, ht, decode_encodeNat]
  have hap (xs ys : List (ℕ × List ℕ)) :
      bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    change (((xs ++ ys).map bitEncode).map delimit).flatten =
      ((xs.map bitEncode).map delimit).flatten ++ ((ys.map bitEncode).map delimit).flatten
    simp only [List.map_append, List.flatten_append]
  have hr (n : ℕ) (m : ℕ) :
      (List.range n).flatMap (fun _ => opFrame [m] (encodeNat (2 * b + 1))) =
        bitEncode (List.replicate n (2 * b + 1, [m])) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', hap]
      rfl
  rw [assemble, weightFrames_encodeSS, itemFrames_encode, fixedFrames, fixedFrames, hm, hl,
    hr, hr, deadlineBits, hm, hl, ht, decode_encodeNat, decode_encodeNat]
  change _ = delimit (bitEncode (2 : ℕ)) ++
    (delimit (bitEncode ([_, _, _] : List (List (ℕ × List ℕ)))) ++ bitEncode (_ : ℕ))
  have hn : bitEncode ([] : List (List (ℕ × List ℕ))) = [] := rfl
  simp only [BinaryNatEncoding.bitEncode_nat, bitEncode_cons, hn, List.append_nil]

/-- Malformed PARTITION inputs are mapped to the undecodable empty string. -/
private def reducePartition (x : List Bool) :=
  if (bitDecode (α := List ℕ) x).isSome then assemble (Partition.reduceToSubsetSum x) else []

private theorem polyReducePartition : IsPolyTime reducePartition :=
  polyIte (polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyAssemble) (polyConst [])

private theorem reducePartition_correct (x : List Bool) :
    Partition.partitionDec x = multiPurposeJobShopThreeJobsDec (reducePartition x) := by
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    rw [Partition.partitionDec, reducePartition, hx]
    rfl
  | some as =>
    let ws := as.map (· * 2)
    have hsum : (0 :: ws).sum = as.sum * 2 := by
      simpa [ws] using List.sum_map_mul_right as id 2
    have hsplit : (∃ s : List ℕ, s.Sublist (0 :: ws) ∧ s.sum = as.sum) ↔
        ∃ s : List ℕ, s.Sublist ws ∧ s.sum = as.sum := by
      constructor
      · rintro ⟨s, hs, ht⟩
        rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
        · exact ⟨s, hs, ht⟩
        · exact ⟨r, hr, by simpa using ht⟩
      · rintro ⟨s, hs, ht⟩
        exact ⟨s, hs.cons 0, ht⟩
    rw [Bool.eq_iff_iff]
    simp only [Partition.partitionDec, reducePartition, Partition.reduceToSubsetSum, hx,
      Option.isSome_some, ↓reduceIte, assemble_encodeSS, multiPurposeJobShopThreeJobsDec,
      bitDecode_bitEncode, decide_eq_true_eq, wellFormed_shop (List.cons_ne_nil _ _), true_and]
    rw [feasible_shop_iff _ _ hsum, hsplit, Partition.feasible_iff_doubled_sublist]

end Helpers

/-- **SAT reduces to MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|n=3|C_max`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker (2004), Chapter 10 (Meyer (1992)); Brucker and
Knust, scheduling classification, class `mpm_shop`. -/
public theorem satDec_polyManyOneRed_multiPurposeJobShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiPurposeJobShopThreeJobsDec := by
  exact
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reducePartition, polyReducePartition, reducePartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
