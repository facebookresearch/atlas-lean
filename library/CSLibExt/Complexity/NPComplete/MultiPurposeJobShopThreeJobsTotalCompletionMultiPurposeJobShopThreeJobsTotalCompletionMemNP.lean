/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Forall2

/-!
# NP membership for the three-job multipurpose-machine job shop

This module proves `multiPurposeJobShopThreeJobsTotalCompletion_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open BitstringEncoding DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)

private abbrev Bits := List Bool
private abbrev Job := List (ℕ × List ℕ)
-- Machine, start time, and end time.
private abbrev Row := ℕ × ℕ × ℕ
-- Each job supplies an upper bound on its completion time and its operation rows.
private abbrev JobWitness := ℕ × List Row
-- The last field is the slack in the total completion bound.
private abbrev Witness := List JobWitness × ℕ

private def GoodOp (o : ℕ × List ℕ) (r : Row) : Prop :=
  r.1 ∈ o.2 ∧ (∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 3) ∧ r.2.1 + o.1 = r.2.2

private def Precedes (a b : Row) : Prop := a.2.2 ≤ b.2.1

private def GoodJob (job : Job) (cert : JobWitness) : Prop :=
  job ≠ [] ∧ List.Forall₂ GoodOp job cert.2 ∧
    List.Forall₂ Precedes ((0, 0, 0) :: cert.2) (cert.2 ++ [(0, cert.1, 0)])

private def Compatible (a b : Row) : Prop :=
  a.1 ≠ b.1 ∨ a.2.1 = a.2.2 ∨ b.2.1 = b.2.2 ∨ Precedes a b ∨ Precedes b a

private def CompatibleJobs (a b : JobWitness) : Prop :=
  ∀ r ∈ a.2, ∀ t ∈ b.2, Compatible r t

private def GoodWitness (i : MPMJobShopInstance) (w : Witness) : Prop :=
  i.1 = 3 ∧ i.2.1.length = 3 ∧ List.Forall₂ GoodJob i.2.1 w.1 ∧
    (∀ j k : Fin w.1.length, j < k → CompatibleJobs (w.1.get j) (w.1.get k)) ∧
    (w.1.map Prod.fst).sum + w.2 = i.2.2

-- Canonicalize only the field on which a raw list operation runs.
private theorem readMap {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [Decodable β] {f : α → β} {g : β → γ} (hf : Reads f)
    (hg : PolyRaw g) : Reads (fun x => g (f x)) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨C, hC, hc⟩ := Decodable.canon (α := β)
  obtain ⟨G, hG, k⟩ := hg
  refine ⟨_, (hF.comp hC).comp hG, fun e => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, hc _ _ (h e), k, bitDecode_bitEncode]

-- Check equal lengths as well as every pair: zip alone would discard extra operations.
private theorem checkForall₂ {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [Decodable β] [Decodable γ] {l : α → List β} {r : α → List γ}
    {R : β → γ → Prop} (hl : Reads l) (hr : Reads r)
    (hp : Checks (fun z : α × β × γ => R z.2.1 z.2.2)) :
    Checks (fun x => List.Forall₂ R (l x) (r x)) := by
  have hz := Checks.all (p := fun _ p => R p.1 p.2) (readMap (hl.pair hr) PolyRaw.zip) hp
  simpa only [List.forall₂_iff_zip, Prod.forall] using
    (Checks.lengthEq hl (Decoded.Readable.len hr)).and hz

private theorem checkJob {α : Type} [BitstringEncoding α] {j : α → Job} {c : α → JobWitness}
    (hj : Reads j) (hc : Reads c) : Checks (fun x => GoodJob (j x) (c x)) := by
  unfold GoodJob
  apply Checks.and
  · simpa only [List.length_eq_zero_iff] using (Checks.lengthEq hj (Reads.const 0)).not
  apply Checks.and
  · apply checkForall₂ hj hc.snd
    have z : Reads (fun z : α × (ℕ × List ℕ) × Row => z.2) := Reads.self.snd
    unfold GoodOp
    apply Checks.and (Checks.mem z.snd.fst z.fst.snd)
    apply Checks.and
    · apply Checks.all z.fst.snd
      exact Checks.and (Decoded.Test.le (Reads.const 1) Reads.self.snd)
        (Decoded.Test.le Reads.self.snd (Reads.const 3))
    exact Checks.eq (Decoded.Readable.add z.snd.snd.fst z.fst.fst) z.snd.snd.snd
  · have left : PolyRaw (fun c : JobWitness => (0, 0, 0) :: c.2) :=
      PolyRaw.cons (PolyRaw.const _) PolyRaw.snd
    have right : PolyRaw (fun c : JobWitness => c.2 ++ [(0, c.1, 0)]) :=
      PolyRaw.append PolyRaw.snd (PolyRaw.singleton
        ((PolyRaw.const 0).pair (PolyRaw.fst.pair (PolyRaw.const 0))))
    apply checkForall₂ (readMap hc left) (readMap hc right)
    exact Decoded.Test.le Reads.self.snd.fst.snd.snd Reads.self.snd.snd.snd.fst

private theorem checkPoly :
    Checks (fun z : MPMJobShopInstance × Witness => GoodWitness z.1 z.2) := by
  have z : Reads (fun z : MPMJobShopInstance × Witness => z) := Reads.self
  have jobs := z.fst.snd.fst
  have certs := z.snd.fst
  unfold GoodWitness
  apply Checks.and (Checks.eq z.fst.fst (Reads.const 3))
  apply Checks.and (Checks.lengthEq jobs (Reads.const 3))
  apply Checks.and
  · apply checkForall₂ jobs certs
    exact checkJob Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and
  · have hi := readMap certs PolyRaw.zipIdx
    have cross : Checks (fun z : MPMJobShopInstance × Witness =>
        ∀ u ∈ z.2.1.zipIdx, ∀ v ∈ z.2.1.zipIdx, u.2 < v.2 → CompatibleJobs u.1 v.1) := by
      apply Checks.all hi
      apply Checks.all hi.lift
      apply Checks.imp (Checks.lt Reads.self.fst.snd.snd Reads.self.snd.snd)
      unfold CompatibleJobs
      apply Checks.all Reads.self.fst.snd.fst.snd
      apply Checks.all Reads.self.fst.snd.fst.snd
      unfold Compatible Precedes
      apply Checks.or (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).not
      apply Checks.or (Checks.eq Reads.self.fst.snd.snd.fst Reads.self.fst.snd.snd.snd)
      apply Checks.or (Checks.eq Reads.self.snd.snd.fst Reads.self.snd.snd.snd)
      exact Checks.or (Decoded.Test.le Reads.self.fst.snd.snd.snd Reads.self.snd.snd.fst)
        (Decoded.Test.le Reads.self.snd.snd.snd Reads.self.fst.snd.snd.fst)
    simpa only [List.forall_mem_zipIdx', Fin.forall_iff, Fin.lt_def, List.get_eq_getElem]
      using cross
  · have times : PolyRaw (fun l : List JobWitness => l.map Prod.fst) :=
      PolyRaw.listMap (f := fun _ => Prod.fst) PolyRaw.id (PolyRaw.snd.comp PolyRaw.fst)
    exact Checks.eq (Decoded.Readable.add (Decoded.Readable.sum (readMap certs times)) z.snd.snd)
      z.fst.snd.snd

private theorem get_forall₂ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (k : ℕ) (hx : k < xs.length) (hy : k < ys.length) :
    R (xs.get ⟨k, hx⟩) (ys.get ⟨k, hy⟩) :=
  (List.forall₂_iff_get.mp h).2 k hx hy

private theorem padded_order {n : ℕ} (r : Fin n → Row) (C : ℕ) :
    List.Forall₂ Precedes ((0, 0, 0) :: List.ofFn r)
      (List.ofFn r ++ [(0, C, 0)]) ↔
      (∀ k l : Fin n, l.val = k.val + 1 → Precedes (r k) (r l)) ∧
      (∀ k : Fin n, k.val + 1 = n → (r k).2.2 ≤ C) := by
  constructor
  · intro h
    constructor
    · intro k l hkl
      have hl : k.val + 1 < n := hkl ▸ l.isLt
      have he : l = ⟨k.val + 1, hl⟩ := Fin.ext hkl
      subst l
      have hh := get_forall₂ h (k.val + 1) (by simp) (by simp)
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_append_left (by simpa using hl)] at hh
      simpa only [List.getElem_ofFn] using hh
    · intro k hk
      have hh := get_forall₂ h (k.val + 1) (by simp) (by simp)
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_ofFn, List.getElem_append_right (by simp; omega)] at hh
      simpa [List.length_ofFn, hk, Precedes] using hh
  · rintro ⟨hstep, hend⟩
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro k hk hl
    simp only [List.get_eq_getElem]
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk' : k < n := by simpa using hk
      rw [List.getElem_cons_succ, List.getElem_ofFn]
      by_cases hlt : k + 1 < n
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        exact hstep ⟨k, hk'⟩ ⟨k + 1, hlt⟩ rfl
      · have he : k + 1 = n := by omega
        rw [List.getElem_append_right (by simp; omega)]
        simpa [List.length_ofFn, he, Precedes] using hend ⟨k, hk'⟩ he

private theorem ordered {n : ℕ} (r : Fin n → Row) (hle : ∀ k, (r k).2.1 ≤ (r k).2.2)
    (hstep : ∀ k l : Fin n, l.val = k.val + 1 → Precedes (r k) (r l))
    (k l : Fin n) (hkl : k < l) : Precedes (r k) (r l) := by
  have go (m : ℕ) : ∀ (hm : m < n), k.val < m → Precedes (r k) (r ⟨m, hm⟩) := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm hk
      have hmn : m < n := by omega
      have hv := hstep ⟨m, hmn⟩ ⟨m + 1, hm⟩ rfl
      by_cases he : k.val = m
      · have h : k = ⟨m, hmn⟩ := Fin.ext he
        exact h ▸ hv
      · exact (ih hmn (by omega)).trans ((hle ⟨m, hmn⟩).trans hv)
  exact go l.val l.isLt hkl

private def lastIndex {α : Type} (xs : List α) (h : xs ≠ []) : Fin xs.length :=
  ⟨xs.length - 1, by cases xs <;> simp_all⟩

private theorem lastIndex_eq {α : Type} {xs : List α} (h : xs ≠ []) (k : Fin xs.length)
    (hk : k.val + 1 = xs.length) : lastIndex xs h = k :=
  Fin.ext (by simp [lastIndex]; omega)

private theorem lastIndex_last {α : Type} {xs : List α} (h : xs ≠ []) :
    (lastIndex xs h).val + 1 = xs.length := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons a xs => simp [lastIndex]

private theorem compatible_symm {r t : Row} (h : Compatible r t) : Compatible t r := by
  rcases h with h | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem sound {i : MPMJobShopInstance} {v : Witness}
    (h : GoodWitness i v) :
    WellFormed i ∧ MultiPurposeJobShopThreeJobsTotalCompletionFeasible i := by
  obtain ⟨hm, h3, hjobs, hcross, hsum⟩ := h
  let jv (j : Fin i.2.1.length) : Fin v.1.length := ⟨j.val, hjobs.length_eq ▸ j.isLt⟩
  let cert (j : Fin i.2.1.length) := v.1.get (jv j)
  have hj (j : Fin i.2.1.length) : GoodJob (i.2.1.get j) (cert j) :=
    get_forall₂ hjobs j.val j.isLt (jv j).isLt
  have hlen (j : Fin i.2.1.length) : (i.2.1.get j).length = (cert j).2.length :=
    (hj j).2.1.length_eq
  let rows (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) : Row :=
    (cert j).2.get ⟨k.val, (hlen j) ▸ k.isLt⟩
  have hor (j : Fin i.2.1.length) : List.ofFn (rows j) = (cert j).2 := by
    apply List.ext_get
    · simpa using hlen j
    · intro k hk hk'
      simp [rows, List.get_eq_getElem]
  have hop (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      GoodOp ((i.2.1.get j).get k) (rows j k) :=
    get_forall₂ (hj j).2.1 k.val k.isLt ((hlen j) ▸ k.isLt)
  have hstep (j : Fin i.2.1.length) := (padded_order (rows j) (cert j).1).mp
    (by rw [hor]; exact (hj j).2.2)
  refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, h3⟩, ?_⟩
  · intro job hjob
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    exact (hj j).1
  · intro job hjob o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    intro hz
    have hmem := (hop j k).1
    change (rows j k).1 ∈ ((i.2.1.get j).get k).2 at hmem
    rw [hz] at hmem
    exact List.not_mem_nil hmem
  · intro job hjob o ho m hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hjob
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    simpa only [hm] using (hop j k).2.1 m hmem
  let a (t : Operation i) := (rows t.1 t.2).1
  let s (t : Operation i) := (rows t.1 t.2).2.1
  have he (t : Operation i) : s t + opLength i t = (rows t.1 t.2).2.2 :=
    (hop t.1 t.2).2.2
  let C (j : Fin i.2.1.length) := (rows j (lastIndex _ (hj j).1)).2.2
  refine ⟨a, s, ⟨fun t => (hop t.1 t.2).1, ?_, ?_⟩, C, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne hmachine hpos hpos'
    rw [he, he]
    change Precedes (rows j k) (rows j' k') ∨ Precedes (rows j' k') (rows j k)
    by_cases hjj : j = j'
    · subst j'
      have hkk : k ≠ k' := fun h => hne (by cases h; rfl)
      have hle (p : Fin (i.2.1.get j).length) :
          (rows j p).2.1 ≤ (rows j p).2.2 := by
        rw [← (hop j p).2.2]
        exact Nat.le_add_right _ _
      rcases lt_or_gt_of_ne hkk with h | h
      · exact Or.inl (ordered _ hle (hstep j).1 _ _ h)
      · exact Or.inr (ordered _ hle (hstep j).1 _ _ h)
    · have hmem (u : Fin i.2.1.length) (p : Fin (i.2.1.get u).length) :
          rows u p ∈ (cert u).2 := by rw [← hor]; exact List.mem_ofFn.mpr ⟨p, rfl⟩
      have hv : Compatible (rows j k) (rows j' k') := by
        rcases lt_or_gt_of_ne hjj with hh | hh
        · exact hcross (jv j) (jv j') hh _ (hmem j k) _ (hmem j' k')
        · exact compatible_symm (hcross (jv j') (jv j) hh _ (hmem j' k') _ (hmem j k))
      have h0 : (rows j k).2.1 ≠ (rows j k).2.2 := by
        change 0 < ((i.2.1.get j).get k).1 at hpos
        have h := (hop j k).2.2
        omega
      have h1 : (rows j' k').2.1 ≠ (rows j' k').2.2 := by
        change 0 < ((i.2.1.get j').get k').1 at hpos'
        have h := (hop j' k').2.2
        omega
      exact hv.resolve_left (fun h => h hmachine)
        |>.resolve_left h0 |>.resolve_left h1
  · intro j k l hkl
    rw [he]
    exact (hstep j).1 k l hkl
  · intro j k hk
    rw [he]
    change (rows j (lastIndex _ (hj j).1)).2.2 = _
    rw [lastIndex_eq (hj j).1 k hk]
  · have hcert : List.ofFn cert = v.1 := by
      apply List.ext_get
      · simpa using hjobs.length_eq
      · intro k hk hk'
        simp [cert, jv, List.get_eq_getElem]
    have hcs : (v.1.map Prod.fst).sum = ∑ j : Fin i.2.1.length, (cert j).1 := by
      rw [← hcert, List.map_ofFn, List.sum_ofFn]
      rfl
    have htotal : (∑ j, (cert j).1) ≤ i.2.2 := by
      rw [← hcs]
      omega
    exact (Finset.sum_le_sum (f := C) (g := fun j => (cert j).1)
      (fun j _ => (hstep j).2 _ (lastIndex_last (hj j).1))).trans htotal

private def certificateRows (i : MPMJobShopInstance) (a s : Operation i → ℕ)
    (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) : Row :=
  (a ⟨j, k⟩, s ⟨j, k⟩, s ⟨j, k⟩ + opLength i ⟨j, k⟩)

private def certificate (i : MPMJobShopInstance) (a s : Operation i → ℕ)
    (C : Fin i.2.1.length → ℕ) : Witness :=
  (List.ofFn fun j => (C j, List.ofFn (certificateRows i a s j)), i.2.2 - ∑ j, C j)

private theorem complete {i : MPMJobShopInstance} (hw : WellFormed i)
    {a s : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a s)
    {C : Fin i.2.1.length → ℕ}
    (hC : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      C j = s ⟨j, k⟩ + opLength i ⟨j, k⟩)
    (hK : ∑ j, C j ≤ i.2.2) : GoodWitness i (certificate i a s C) := by
  obtain ⟨⟨hm, hne, _, hel⟩, h3⟩ := hw
  refine ⟨hm, h3, ?_, ?_, ?_⟩
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [certificate], ?_⟩
    intro j hj hj'
    simp only [certificate, List.get_eq_getElem, List.getElem_ofFn]
    let q : Fin i.2.1.length := ⟨j, hj⟩
    refine ⟨hne _ (List.get_mem _ q), List.forall₂_iff_get.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro k hk hk'
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      let t : Operation i := ⟨q, ⟨k, hk⟩⟩
      have hbound := hel _ (List.get_mem _ q) _ (List.get_mem _ t.2)
      refine ⟨hs.1 t, ?_, rfl⟩
      change ∀ m ∈ ((i.2.1.get t.1).get t.2).2, 1 ≤ m ∧ m ≤ 3
      exact fun m h => ⟨(hbound m h).1, hm ▸ (hbound m h).2⟩
    · apply (padded_order (certificateRows i a s q) (C q)).mpr
      exact ⟨fun k l h => hs.2.2 q k l h, fun k h => (hC q k h).ge⟩
  · intro j k hlt
    let j' : Fin i.2.1.length := ⟨j.val, by simpa [certificate] using j.isLt⟩
    let k' : Fin i.2.1.length := ⟨k.val, by simpa [certificate] using k.isLt⟩
    have hget (l : Fin (certificate i a s C).1.length) :
        (certificate i a s C).1.get l =
          (C ⟨l.val, by simpa [certificate] using l.isLt⟩,
            List.ofFn (certificateRows i a s ⟨l.val, by simpa [certificate] using l.isLt⟩)) := by
      change (List.ofFn _)[l.val] = _
      rw [List.getElem_ofFn]
    rw [hget j, hget k]
    change ∀ r ∈ List.ofFn (certificateRows i a s j'),
      ∀ t ∈ List.ofFn (certificateRows i a s k'), Compatible r t
    intro r hr t ht
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
    let u : Operation i := ⟨j', p⟩
    let v : Operation i := ⟨k', q⟩
    change Compatible (a u, s u, s u + opLength i u) (a v, s v, s v + opLength i v)
    by_cases he : a u = a v
    · by_cases hu : 0 < opLength i u
      · by_cases hv : 0 < opLength i v
        · have huv : u ≠ v := by
            intro h
            have hval : j.val = k.val := congrArg (fun t : Operation i => t.1.val) h
            exact hlt.ne (Fin.ext hval)
          exact Or.inr (Or.inr (Or.inr (hs.2.1 u v huv he hu hv)))
        · exact Or.inr (Or.inr (Or.inl (by simp [Nat.eq_zero_of_not_pos hv])))
      · exact Or.inr (Or.inl (by simp [Nat.eq_zero_of_not_pos hu]))
    · exact Or.inl he
  · simp [certificate, List.map_ofFn, List.sum_ofFn, Function.comp_def, Nat.add_sub_of_le hK]

private noncomputable def certificatePolynomial : Polynomial ℕ :=
  Polynomial.C 1000 * (Polynomial.X + 1) ^ 2

private theorem certificate_bound {i : MPMJobShopInstance} {x : Bits}
    (hd : bitDecode x = some i) (hw : WellFormed i)
    {a s : Operation i → ℕ} (hs : IsMPMJobShopSchedule i a s)
    {C : Fin i.2.1.length → ℕ}
    (hC : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      C j = s ⟨j, k⟩ + opLength i ⟨j, k⟩)
    (hK : ∑ j, C j ≤ i.2.2) :
    (bitEncode (certificate i a s C)).length ≤ certificatePolynomial.eval x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hd
  obtain ⟨q, d, rfl, hq, hd⟩ := decoded_pair_parts hr
  let x := delimit p ++ (delimit q ++ d)
  change _ ≤ certificatePolynomial.eval x.length
  have hdlen : d.length + 1 ≤ x.length := by simp [x]; omega
  have hqlen : q.length ≤ x.length := by simp [x]; omega
  have hsize : i.2.2.size ≤ x.length := by
    have hl := length_normalizeNat_le d
    have hv : Computability.decodeNat d = i.2.2 := Option.some.inj hd
    rw [normalizeNat_eq_encode_decode, hv, BinaryNatEncoding.length_encodeNat] at hl
    exact hl.trans hdlen
  let B := x.length + 2
  have hB : i.2.2.size ≤ B := hsize.trans (Nat.le_add_right _ _)
  have hCbound (j : Fin i.2.1.length) : C j ≤ i.2.2 :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (C k)) (Finset.mem_univ j)).trans hK
  have hend (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      (certificateRows i a s j k).2.2 ≤ i.2.2 := by
    let r := certificateRows i a s j
    have hn := hw.1.2.1 _ (List.get_mem _ j)
    let l := lastIndex (i.2.1.get j) hn
    have hl : C j = (r l).2.2 := hC j l (lastIndex_last hn)
    have hle (k) : (r k).2.1 ≤ (r k).2.2 := Nat.le_add_right _ _
    have hkl : k ≤ l := by
      have := lastIndex_last hn
      change k.val ≤ l.val
      omega
    apply le_trans _ (hCbound j)
    rw [hl]
    rcases lt_or_eq_of_le hkl with hlt | rfl
    · exact (ordered r hle (fun k l h => hs.2.2 j k l h) k l hlt).trans (hle l)
    · rfl
  have hrow (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
      (bitEncode (certificateRows i a s j k)).length ≤ 5 * B + 2 := by
    let t : Operation i := ⟨j, k⟩
    have hm : a t ≤ 3 := by
      have hh := (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (hs.1 t)).2
      simpa only [hw.1.1] using hh
    have hma : (a t).size ≤ B :=
      (Nat.size_le_size hm).trans (show (3 : ℕ).size ≤ x.length + 2 from Nat.le_add_left 2 _)
    have he := hend j k
    change s t + opLength i t ≤ i.2.2 at he
    have hse : (s t).size ≤ B := (Nat.size_le_size (show s t ≤ i.2.2 by omega)).trans hB
    have hee := (Nat.size_le_size he).trans hB
    simp only [certificateRows, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    change 2 * (a t).size + 1 + (2 * (s t).size + 1 + (s t + opLength i t).size) ≤ _
    omega
  have hjob (j : Fin i.2.1.length) :
      (bitEncode ((C j, List.ofFn (certificateRows i a s j)) : JobWitness)).length ≤
        2 * B + 1 + x.length * (10 * B + 5) := by
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    apply Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      ((Nat.size_le_size (hCbound j)).trans hB)) 1)
    have hlen : (i.2.1.get j).length ≤ x.length := by
      have hsum := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hq
      exact (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ j))).trans (hsum.trans hqlen)
    have hL := Decoded.list_bound (a := 5 * B + 2) (l := List.ofFn (certificateRows i a s j))
      (by simpa using hlen : _ ≤ x.length) fun r hr => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
        exact hrow j k
    simpa only [Decoded.listSize, show 2 * (5 * B + 2) + 1 = 10 * B + 5 by omega] using hL
  have hAll := Decoded.list_bound
    (l := List.ofFn fun j => ((C j, List.ofFn (certificateRows i a s j)) : JobWitness))
    (by simp [hw.2] : _ ≤ 3) (a := 2 * B + 1 + x.length * (10 * B + 5)) fun r hr => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      exact hjob j
  unfold Decoded.listSize at hAll
  have hslack := (Nat.size_le_size (Nat.sub_le i.2.2 (∑ j, C j))).trans hB
  simp only [certificate, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
    certificatePolynomial, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  dsimp only [B] at hAll hslack
  nlinarith

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM3|n=3|ΣC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeJobShopThreeJobsTotalCompletion_mem_NP :
    multiPurposeJobShopThreeJobsTotalCompletionDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
      MultiPurposeJobShopThreeJobsTotalCompletionFeasible i) (check := GoodWitness)
    (fun _ h => h.comp (Decodable.isSome (α := MPMJobShopInstance)))
    (fun _ h => h.comp (Decodable.isSome (α := Witness))) certificatePolynomial
    (fun x => ?_) checkPoly (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := MPMJobShopInstance) x <;>
      simp [multiPurposeJobShopThreeJobsTotalCompletionDec, hx]
  · rintro x i hx ⟨hw, a, s, hs, C, hC, hK⟩
    exact ⟨_, complete hw hs hC hK, certificate_bound hx hw hs hC hK⟩

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
