/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

/-!
# Multipurpose parallel-machine scheduling with weighted completion times belongs to NP

* `multipurposeParallelMachinesWeightedCompletion_mem_NP`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion

open Cslib.Complexity.PolynomialEncoding FrameLoop
open DecodedInputTests
open MultipurposeParallelTwoMachinesWeightedCompletion
  (MultipurposeParallelTwoMachinesWeightedCompletionInstance
    MultipurposeParallelTwoMachinesWeightedCompletionFeasible weight)

section Helpers

open BitstringEncoding BinaryNatEncoding Computability
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open Cslib.Complexity.FramedCNF (normalizeNat_eq_encode_decode length_normalizeNat_le)
open Decoded (Readable)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)

private abbrev Inst := MultipurposeParallelTwoMachinesWeightedCompletionInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Input := Inst × List Row
private abbrev Bits := List Bool

private abbrev jobs (i : Inst) : List Job := i.1.2.1
private def entry (i : Inst) (j : ℕ) : ℕ × List ℕ := ((jobs i).getD j []).getD 0 (0, [])
private def row (c : List Row) (j : ℕ) : Row := c.getD j (0, 0, 0)
private def finish (i : Inst) (c : List Row) (j : ℕ) : ℕ := (row c j).2.1 + (entry i j).1
private def charge (i : Inst) (c : List Row) (j : ℕ) : ℕ := i.2.getD j 0 * finish i c j

private def Compatible (i : Inst) (c : List Row) (j k : ℕ) : Prop :=
  j ≠ k → (row c j).1 = (row c k).1 → 0 < (entry i j).1 → 0 < (entry i k).1 →
    finish i c j ≤ (row c k).2.1 ∨ finish i c k ≤ (row c j).2.1

private def Accepts (i : Inst) (c : List Row) : Prop :=
  WellFormed i ∧ c.length = (jobs i).length ∧ (row c 0).2.2 ≤ i.1.2.2 ∧
  ∀ j ∈ List.range (jobs i).length, (row c j).1 ∈ (entry i j).2 ∧
    (row c j).2.2 = charge i c j + (row c (j + 1)).2.2 ∧
    ∀ k ∈ List.range (jobs i).length, Compatible i c j k

variable {A : Type} [BitstringEncoding A]

private theorem fieldMul {a b : A → ℕ} (ha : Reads a) (hb : Reads b) :
    Reads fun x => a x * b x := by
  obtain ⟨f, hf, hF⟩ := ha
  obtain ⟨g, hg, hG⟩ := hb
  refine ⟨_, polyEncodeMul hf hg, fun h => ?_⟩
  rw [Option.some.inj (hF h), Option.some.inj (hG h)]
  exact bitDecode_bitEncode _

-- The job reader may return a noncanonical encoding, while `rangeLength` expects a canonical one.
private theorem jobIndices {l : A → List Job} (hl : Reads l) :
    Reads fun a => List.range (l a).length := by
  have hc : PolyCanonical (List Job) := polyCanonical_list (polyCanonical_list
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_nat)))
  obtain ⟨f, hf, hd⟩ := hl
  obtain ⟨c, hC, ec⟩ := hc
  obtain ⟨r, hr, er⟩ := PolyRaw.rangeLength (α := Job)
  refine ⟨_, (hf.comp hC).comp hr, fun h => ?_⟩
  simp only [Function.comp_apply, ec _ _ (hd h), er, bitDecode_bitEncode]

private theorem wellFormedTest {i : A → Inst} (hi : Reads i) :
    Checks fun x => WellFormed (i x) := by
  have m := hi.fst.fst
  have js := hi.fst.snd.fst
  have j := (Reads.self (α := A × Job)).snd
  have o := (Reads.self (α := (A × Job) × (ℕ × List ℕ))).snd
  have M := (Reads.self (α := ((A × Job) × (ℕ × List ℕ)) × ℕ)).snd
  simp only [WellFormed, MultipurposeParallelMachinesMakespan.WellFormed, MPMWellFormed, true_and]
  refine Checks.and (Checks.and ?_ ((Checks.lt (Reads.const 0) m).and
    (Checks.all js (Checks.lengthEq j (Reads.const 1))))) (Checks.lengthEq hi.snd (Readable.len js))
  refine Checks.and (Checks.all js ?_) (Checks.and (Checks.all js (Checks.all j ?_))
    (Checks.all js (Checks.all j (Checks.all o.snd ?_))))
  · simpa only [List.length_eq_zero_iff] using (Checks.lengthEq j (Reads.const 0)).not
  · simpa only [List.length_eq_zero_iff] using (Checks.lengthEq o.snd (Reads.const 0)).not
  · exact Checks.and (Decoded.Test.le (Reads.const 1) M) (Decoded.Test.le M m.lift.lift.lift)

private theorem rowField {c : A → List Row} {j : A → ℕ} (hc : Reads c) (hj : Reads j) :
    Reads fun a => row (c a) (j a) :=
  Readable.get hc hj (0, 0, 0)

private theorem entryField {i : A → Inst} {j : A → ℕ} (hi : Reads i) (hj : Reads j) :
    Reads fun a => entry (i a) (j a) :=
  (Readable.get hi.fst.snd.fst hj []).get (Reads.const 0) (0, [])

private theorem compatibleTest : Checks fun p : (Input × ℕ) × ℕ =>
    Compatible p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have t := Reads.self (α := (Input × ℕ) × ℕ)
  have i := t.fst.fst.fst
  have c := t.fst.fst.snd
  have j := t.fst.snd
  have k := t.snd
  have r := rowField c j
  have s := rowField c k
  have p := (entryField i j).fst
  have q := (entryField i k).fst
  exact (Checks.eq j k).not.imp <| (Checks.eq r.fst s.fst).imp <|
    (Checks.lt (Reads.const 0) p).imp <| (Checks.lt (Reads.const 0) q).imp <|
    Checks.or (Decoded.Test.le (Readable.add r.snd.fst p) s.snd.fst)
      (Decoded.Test.le (Readable.add s.snd.fst q) r.snd.fst)

private theorem acceptTest : Checks fun p : Input => Accepts p.1 p.2 := by
  have i := (Reads.self (α := Input)).fst
  have c := (Reads.self (α := Input)).snd
  have js := i.fst.snd.fst
  have j := (Reads.self (α := Input × ℕ)).snd
  have r := rowField c.lift j
  have e := entryField i.lift j
  have next := rowField c.lift (Readable.add j (Reads.const 1))
  have cost := fieldMul (Readable.get i.snd.lift j 0) (Readable.add r.snd.fst e.fst)
  have ids := jobIndices js
  unfold Accepts
  refine (wellFormedTest i).and <| (Checks.lengthEq c (Readable.len js)).and <|
    Checks.and (Decoded.Test.le (rowField c (Reads.const 0)).snd.snd i.fst.snd.snd) ?_
  apply Checks.all ids
  refine (Checks.mem r.fst e.snd).and <|
    (Checks.eq r.snd.snd (Readable.add cost next.snd.snd)).and ?_
  exact Checks.all ids.lift compatibleTest

private abbrev Idx (i : Inst) := Fin (jobs i).length

private def opEquiv (i : Inst) (h : WellFormed i) : Idx i ≃ Operation i.1 where
  toFun j := ⟨j, ⟨0, by
    have hl : (i.1.2.1.get j).length = 1 := h.1.2.2 _ (List.get_mem _ j)
    exact (congrArg (0 < ·) hl).mpr Nat.zero_lt_one⟩⟩
  invFun t := t.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    have h₁ := h.1.2.2 _ (List.get_mem (l := jobs i) j)
    have hk := k.isLt
    change k.val < ((jobs i).get j).length at hk
    have he : k.val = 0 := by omega
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Fin.ext
      exact he.symm

private theorem entry_eq (i : Inst) (h : WellFormed i) (j : Idx i) :
    entry i j = (opLength i.1 (opEquiv i h j), eligible i.1 (opEquiv i h j)) := by
  unfold entry opLength eligible
  rw [List.getD_eq_getElem _ _ j.isLt]
  rw [List.getD_eq_getElem _ _ (h.1.2.2 _ (List.get_mem ..) ▸ Nat.zero_lt_one)]
  rfl

private theorem schedule_iff (i : Inst) (hw : WellFormed i) (a s : Operation i.1 → ℕ) :
    IsMPMJobShopSchedule i.1 a s ↔
      (∀ j : Idx i, a (opEquiv i hw j) ∈ (entry i j).2) ∧
      ∀ j k : Idx i, j ≠ k → a (opEquiv i hw j) = a (opEquiv i hw k) →
        0 < (entry i j).1 → 0 < (entry i k).1 →
        s (opEquiv i hw j) + (entry i j).1 ≤ s (opEquiv i hw k) ∨
          s (opEquiv i hw k) + (entry i k).1 ≤ s (opEquiv i hw j) := by
  constructor
  · rintro ⟨he, hd, -⟩
    refine ⟨fun j => ?_, fun j k hne hm => ?_⟩
    · rw [entry_eq i hw j]
      exact he _
    · rw [entry_eq i hw j, entry_eq i hw k]
      exact hd _ _ (fun h => hne ((opEquiv i hw).injective h)) hm
  · rintro ⟨he, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro t
      obtain ⟨j, rfl⟩ := (opEquiv i hw).surjective t
      simpa only [entry_eq i hw j] using he j
    · intro t u
      obtain ⟨j, rfl⟩ := (opEquiv i hw).surjective t
      obtain ⟨k, rfl⟩ := (opEquiv i hw).surjective u
      intro hne hm
      simpa only [entry_eq i hw j, entry_eq i hw k] using
        hd j k (fun h => hne (congrArg (opEquiv i hw) h)) hm
    · intro j k k' h
      have hk := k'.isLt
      have hl : (i.1.2.1.get j).length = 1 := hw.1.2.2 _ (List.get_mem _ j)
      omega

private theorem sum_charge (i : Inst) (hw : WellFormed i) (c : List Row) :
    ∑ j ∈ Finset.range (jobs i).length, charge i c j =
      ∑ t : Operation i.1, weight i t.1 * ((row c t.1).2.1 + opLength i.1 t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (opEquiv i hw)
  intro j
  simp only [charge, finish, entry_eq i hw j]
  rfl

private theorem sum_eq_suffix (f g : ℕ → ℕ) {n : ℕ} (h : ∀ j < n, g j = f j + g (j + 1)) :
    (∑ j ∈ Finset.range n, f j) + g n = g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_assoc, ← h n (Nat.lt_succ_self n)]
    exact ih fun j hj => h j (Nat.lt_succ_of_lt hj)

private theorem sound {i : Inst} {c : List Row} (h : Accepts i c) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i := by
  obtain ⟨hw, hl, hK, hc⟩ := h
  let a (t : Operation i.1) := (row c t.1).1
  let s (t : Operation i.1) := (row c t.1).2.1
  refine ⟨hw, a, s, (schedule_iff i hw a s).mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun j => (hc j (List.mem_range.mpr j.isLt)).1
  · intro j k hne
    exact (hc j (List.mem_range.mpr j.isLt)).2.2 k (List.mem_range.mpr k.isLt)
      (fun h => hne (Fin.ext h))
  · change (∑ t : Operation i.1, weight i t.1 * ((row c t.1).2.1 + opLength i.1 t)) ≤ _
    rw [← sum_charge i hw c]
    have hs := sum_eq_suffix (charge i c) (fun j => (row c j).2.2)
      (fun j hj => (hc j (List.mem_range.mpr hj)).2.1)
    have hz : row c (jobs i).length = (0, 0, 0) := by
      simp [row, List.getD, List.getElem?_eq_none (by omega : c.length ≤ (jobs i).length)]
    rw [hz, Nat.add_zero] at hs
    exact hs.le.trans hK

-- Only positive-duration jobs occupy the machine. The new start of a job is the
-- sum of the durations of its earlier positive-duration jobs on that machine.
private theorem compact {J : Type} [Fintype J] (a s p : J → ℕ)
    (h : ∀ j k, j ≠ k → a j = a k → 0 < p j → 0 < p k →
      s j + p j ≤ s k ∨ s k + p k ≤ s j) :
    ∃ s' : J → ℕ, (∀ j, s' j ≤ s j ∧ s' j ≤ ∑ u, p u) ∧
      ∀ j k, j ≠ k → a j = a k → 0 < p j → 0 < p k →
        s' j + p j ≤ s' k ∨ s' k + p k ≤ s' j := by
  classical
  let before (j : J) := Finset.univ.filter fun u => a u = a j ∧ 0 < p u ∧ s u < s j
  let start (j : J) := ∑ u ∈ before j, p u
  have mem (j u : J) : u ∈ before j ↔ a u = a j ∧ 0 < p u ∧ s u < s j := by
    simp [before]
  have neTime {u v : J} (hne : u ≠ v) (hm : a u = a v)
      (hu : 0 < p u) (hv : 0 < p v) : s u ≠ s v := by
    have hd := h u v hne hm hu hv
    omega
  have addStart (j k : J) (hm : a j = a k) (hp : 0 < p j) (ht : s j < s k) :
      start j + p j ≤ start k := by
    have hn : j ∉ before j := by simp [mem]
    have hsub : insert j (before j) ⊆ before k := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (mem _ _).2 ⟨hm, hp, ht⟩
      · obtain ⟨ha, hd, hh⟩ := (mem _ _).1 hu
        exact (mem _ _).2 ⟨ha.trans hm, hd, hh.trans ht⟩
    simpa only [start, Finset.sum_insert hn, Nat.add_comm (p j)] using
      Finset.sum_le_sum_of_subset hsub (f := p)
  have decrease : ∀ n (j : J), s j = n → 0 < p j → start j ≤ s j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj hpj
      by_cases hne : (before j).Nonempty
      · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (before j) s hne
        obtain ⟨ha, hp, ht⟩ := (mem _ _).1 hv
        have hsub : before j ⊆ insert v (before v) := by
          intro u hu
          by_cases he : u = v
          · exact Finset.mem_insert.mpr (Or.inl he)
          · obtain ⟨hm, hd, -⟩ := (mem _ _).1 hu
            have hm' := hm.trans ha.symm
            have hlt := lt_of_le_of_ne (hmax u hu) (neTime he hm' hd hp)
            exact Finset.mem_insert.mpr (Or.inr ((mem _ _).2 ⟨hm', hd, hlt⟩))
        have hb := Finset.sum_le_sum_of_subset hsub (f := p)
        rw [Finset.sum_insert (by simp [mem] : v ∉ before v)] at hb
        have hvt := ih (s v) (hj ▸ ht) v rfl hp
        have hend : s v + p v ≤ s j := by
          have hd := h v j (fun e => by simp [e] at ht) ha hp hpj
          omega
        exact hb.trans (by dsimp [start] at hvt; omega)
      · simp [start, Finset.not_nonempty_iff_eq_empty.mp hne]
  let s' (j : J) := if p j = 0 then 0 else start j
  refine ⟨s', fun j => ⟨?_, ?_⟩, ?_⟩
  · by_cases hp : p j = 0
    · simp [s', hp]
    · simpa [s', hp] using decrease (s j) j rfl (Nat.pos_of_ne_zero hp)
  · have hsub : before j ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset hsub (f := p)
    by_cases hp : p j = 0
    · simp [s', hp]
    · simpa [s', hp, start] using hsum
  · intro j k hne hm hj hk
    simp only [s', Nat.ne_of_gt hj, Nat.ne_of_gt hk, ite_false]
    rcases lt_or_gt_of_ne (neTime hne hm hj hk) with hlt | hlt
    · exact Or.inl (addStart j k hm hj hlt)
    · exact Or.inr (addStart k j hm.symm hk hlt)

private theorem boundedSchedule {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ a s : Operation i.1 → ℕ, IsMPMJobShopSchedule i.1 a s ∧
      (∀ t, s t ≤ ∑ j : Idx i, (entry i j).1) ∧
      (∑ t : Operation i.1, weight i t.1 * (s t + opLength i.1 t)) ≤ i.1.2.2 := by
  obtain ⟨a, s, hs, hK⟩ := hf
  obtain ⟨he, hd⟩ := (schedule_iff i hw a s).mp hs
  obtain ⟨r, hr, hsep⟩ := compact (a ∘ opEquiv i hw) (s ∘ opEquiv i hw)
    (fun j => (entry i j).1) hd
  let s' := r ∘ (opEquiv i hw).symm
  refine ⟨a, s', (schedule_iff i hw a s').mpr ⟨he, ?_⟩, ?_, ?_⟩
  · simpa only [s', Function.comp_apply, Equiv.symm_apply_apply] using hsep
  · intro t
    exact (hr ((opEquiv i hw).symm t)).2
  · refine le_trans (Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _
      (Nat.add_le_add_right ?_ _)) hK
    simpa [s'] using (hr ((opEquiv i hw).symm t)).1

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesWeightedCompletionFeasible i) :
    ∃ c, Accepts i c ∧ ∀ r ∈ c,
      r.1 ≤ i.1.1 ∧ r.2.1 ≤ (∑ j : Idx i, (entry i j).1) ∧ r.2.2 ≤ i.1.2.2 := by
  classical
  obtain ⟨a, s, hs, hb, hK⟩ := boundedSchedule hw hf
  obtain ⟨he, hd⟩ := (schedule_iff i hw a s).mp hs
  let e := opEquiv i hw
  let f (j : Idx i) := weight i j * (s (e j) + opLength i.1 (e j))
  let suffix (n : ℕ) := ∑ j : Idx i with n ≤ j.val, f j
  have allCost : (∑ j : Idx i, f j) ≤ i.1.2.2 :=
    (Fintype.sum_equiv e _ _ (fun _ => rfl)).le.trans hK
  have bound (n : ℕ) : suffix n ≤ i.1.2.2 :=
    (Finset.sum_le_sum_of_subset (Finset.filter_subset ..) (f := f)).trans allCost
  have next (j : Idx i) : suffix j = f j + suffix (j.val + 1) := by
    have eq : (Finset.univ.filter fun k : Idx i => j.val ≤ k.val) =
        insert j (Finset.univ.filter fun k : Idx i => j.val + 1 ≤ k.val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases h' : k.val = j.val
        · exact Or.inl (Fin.ext h')
        · exact Or.inr (by omega)
      · rintro (rfl | h) <;> omega
    unfold suffix
    rw [eq, Finset.sum_insert (by simp)]
  let c := List.ofFn fun j : Idx i => (a (e j), s (e j), suffix j)
  have hl : c.length = (jobs i).length := List.length_ofFn
  have get (j : Idx i) : row c j = (a (e j), s (e j), suffix j) := by
    simp [row, c]
  have suf (j : ℕ) : (row c j).2.2 = suffix j := by
    by_cases hj : j < (jobs i).length
    · exact congrArg (fun r : Row => r.2.2) (get ⟨j, hj⟩)
    · have hempty : (Finset.univ.filter fun k : Idx i => j ≤ k.val) = ∅ := by
        ext k
        have hk := k.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      simp [row, List.getD, List.getElem?_eq_none (by omega : c.length ≤ j), suffix, hempty]
  refine ⟨c, ⟨hw, hl, by rw [suf]; exact bound 0, ?_⟩, ?_⟩
  · intro j hj
    let J : Idx i := ⟨j, List.mem_range.mp hj⟩
    refine ⟨?_, ?_, ?_⟩
    · change (row c J).1 ∈ (entry i J).2
      rw [get J]
      exact he J
    · rw [suf, suf, next J]
      congr 1
      simp only [charge, finish, show j = J.val from rfl, get J, entry_eq i hw J]
      rfl
    · intro k hk
      let K : Idx i := ⟨k, List.mem_range.mp hk⟩
      intro hne
      unfold finish
      change (row c J).1 = (row c K).1 → 0 < (entry i J).1 → 0 < (entry i K).1 →
        (row c J).2.1 + (entry i J).1 ≤ (row c K).2.1 ∨
        (row c K).2.1 + (entry i K).1 ≤ (row c J).2.1
      simpa only [get J, get K] using hd J K (fun h => hne (congrArg Fin.val h))
  · intro r h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    have hM := hw.1.1.2.2.2
    have h₁ := List.get_mem (l := jobs i) j
    have h₂ := List.get_mem (l := (jobs i).get j) (e j).2
    exact ⟨(hM _ h₁ _ h₂ _ (hs.1 (e j))).2, hb (e j), bound _⟩

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i) {c : List Row}
    (h : Accepts i c) (hr : ∀ r ∈ c,
      r.1 ≤ i.1.1 ∧ r.2.1 ≤ (∑ j : Idx i, (entry i j).1) ∧ r.2.2 ≤ i.1.2.2) :
    (bitEncode c).length ≤ x.length * (14 * x.length + 19) := by
  obtain ⟨p, w, hx', hi, -⟩ := decoded_pair_parts hx
  obtain ⟨m, t, hp', hm, ht⟩ := decoded_pair_parts hi
  obtain ⟨js, K, ht', hj, hK⟩ := decoded_pair_parts ht
  have hlen : x.length = 2 * (2 * m.length + 1 + (2 * js.length + 1 + K.length)) + 1 +
      w.length := by simp only [hx', hp', ht', List.length_append, length_delimit]
  have hn : (jobs i).length ≤ x.length := (decoded_list_length_le hj).trans (by omega)
  have sizeBound {b : Bits} {n : ℕ} (hb : bitDecode b = some n) : n.size ≤ b.length + 1 := by
    rw [← Option.some.inj hb, ← length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le b
  have hm' : i.1.1.size ≤ x.length + 1 := (sizeBound hm).trans (by omega)
  have hK' : i.1.2.2.size ≤ x.length + 1 := (sizeBound hK).trans (by omega)
  let L := x.length + 1
  have hp (j : Idx i) : (entry i j).1 < 2 ^ L := by
    -- The sum of the bit lengths of all processing times fits in the raw job list.
    let bits (o : ℕ × List ℕ) := o.1.size
    have hbits (b : Bits) (o : ℕ × List ℕ) (ho : bitDecode b = some o) : bits o ≤ b.length := by
      obtain ⟨s, r, rfl, hs, -⟩ := decoded_pair_parts ho
      exact (sizeBound hs).trans (by rw [List.length_append, length_delimit]; omega)
    have htotal := sum_le_of_decode (fun job : Job => (job.map bits).sum)
      (fun _ _ hjob => sum_le_of_decode bits hbits hjob) hj
    have hjob := List.get_mem (l := jobs i) j
    have hop := List.get_mem (l := (jobs i).get j) (opEquiv i h.1 j).2
    rw [entry_eq i h.1 j, ← Nat.size_le]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := bits) hop)).trans
      ((List.le_sum_of_mem (List.mem_map_of_mem hjob)).trans (htotal.trans (by dsimp [L]; omega)))
  have hs : (∑ j : Idx i, (entry i j).1) < 2 ^ (2 * L) := by
    have hsum : (∑ j : Idx i, (entry i j).1) ≤ (jobs i).length * 2 ^ L := by
      calc
        _ ≤ ∑ _ : Idx i, 2 ^ L := Finset.sum_le_sum fun j _ => (hp j).le
        _ = _ := by simp
    have hnum : (jobs i).length < 2 ^ L :=
      hn.trans_lt ((show x.length < L from Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n := L)))
    rw [two_mul, pow_add]
    exact hsum.trans_lt (Nat.mul_lt_mul_of_pos_right hnum (by positivity))
  have hrow (r : Row) (hrc : r ∈ c) : (bitEncode r).length ≤ 7 * x.length + 9 := by
    obtain ⟨ha, hs', hk⟩ := hr r hrc
    have ha' := (Nat.size_le_size ha).trans hm'
    have hss : r.2.1.size ≤ 2 * L := Nat.size_le.mpr (hs'.trans_lt hs)
    have hk' := (Nat.size_le_size hk).trans hK'
    simp only [length_bitEncode_prod, length_bitEncode]
    dsimp [L] at hss
    omega
  calc
    _ ≤ c.length * (2 * (7 * x.length + 9) + 1) := length_bitEncode_list_le hrow
    _ = c.length * (14 * x.length + 19) := by congr 1; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (h.2.1.le.trans hn)

end Helpers

/-- **`PMPM||Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelMachinesWeightedCompletion_mem_NP :
    multipurposeParallelMachinesWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have N := polyDecodable_nat
  have J := polyDecodable_list (polyDecodable_prod N (polyDecodable_list N))
  have I := polyDecodable_prod (polyDecodable_prod N (polyDecodable_prod (polyDecodable_list J) N))
    (polyDecodable_list N)
  have C := polyDecodable_list (polyDecodable_prod N (polyDecodable_prod N N))
  refine mem_NP_of_checks (check := Accepts)
    (good := fun i => WellFormed i ∧ MultipurposeParallelTwoMachinesWeightedCompletionFeasible i)
    I C (Polynomial.X * (Polynomial.C 14 * Polynomial.X + Polynomial.C 19)) (fun x => ?_)
    acceptTest (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : BitstringEncoding.bitDecode (α := Inst) x <;>
      simp [multipurposeParallelMachinesWeightedCompletionDec, hx]
  · obtain ⟨c, hc, hb⟩ := complete hg.1 hg.2
    exact ⟨c, hc, by simpa using short hx hc hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesWeightedCompletion
