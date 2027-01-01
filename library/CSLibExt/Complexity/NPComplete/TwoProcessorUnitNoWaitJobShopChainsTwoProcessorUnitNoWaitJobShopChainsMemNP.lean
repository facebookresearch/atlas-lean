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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests

/-!
# NP membership for two-processor unit-time no-wait job shops with chains

`twoProcessorUnitNoWaitJobShopChains_mem_NP` uses a table of job indices, task positions
and binary start times. Local successor checks force coverage of all tasks. Strictly
increasing times along the precedence arcs rule out cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open JobShopScheduling (Task taskLength taskProcessor)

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

private theorem checkValid : Tests (fun z : Instance × List Row => valid z.1 z.2) := by
  unfold valid entry job
  repeat' first
    | apply Tests.both
    | apply Reads.all
    | apply Reads.ex
    | apply Tests.neg
    | apply Tests.imp
    | apply Reads.eq
    | apply Reads.ltLen
    | apply Reads.lt
    | exact source
    | apply Reads.getD
    | apply Reads.add
    | apply Reads.left
    | apply Reads.right
    | apply fixed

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

private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {σ : Task i.1 → ℕ} (h : valid i (table i σ)) :
    (bitEncode (table i σ)).length ≤ x.length * (10 * x.length + 7) := by
  -- The outer list counts jobs, and the sum of the inner lengths counts rows.
  obtain ⟨p, q, he, hp, -⟩ := decoded_pair_parts hx
  obtain ⟨m, y, rfl, -, hy⟩ := decoded_pair_parts hp
  obtain ⟨l, d, rfl, hl, hd⟩ := decoded_pair_parts hy
  have hlen := congrArg List.length he
  simp only [List.length_append, length_delimit] at hlen
  have hj := decoded_list_length_le hl
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hl
  have ht := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, Option.some.inj hd] at ht
  refine (length_bitEncode_list_le (m := 5 * x.length + 3) ?_).trans ?_
  · intro r hr
    have time := (h.2.2.2.2 r hr).2.2.2.2.2.1
    obtain ⟨⟨j, k⟩, rfl⟩ := mem_table.mp hr
    have hk := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))
    have hj' := (size_le_self j.val).trans (j.isLt.le.trans hj)
    have hk' := (size_le_self k.val).trans (k.isLt.le.trans (hk.trans hs))
    have ht' := (Nat.size_le_size time.le).trans ht
    simp only [row] at ht'
    simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [table_length, show 2 * (5 * x.length + 3) + 1 = 10 * x.length + 7 by omega]
    exact Nat.mul_le_mul_right _ (hs.trans (by omega))

/-- **TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitNoWaitJobShopChains_mem_NP :
    twoProcessorUnitNoWaitJobShopChainsDec ∈ Cslib.Complexity.NP := by
  refine DecodedInputTests.mem_NP_of_checks (check := valid)
    (good := fun i => WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsFeasible i)
    (fun _ hg => hg.comp (Decodable.isSome (α := Instance)))
    (fun _ hg => hg.comp (Decodable.isSome (α := List Row)))
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 7))
    (fun x => ?_) checkValid (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [twoProcessorUnitNoWaitJobShopChainsDec, hx]
  · obtain ⟨σ, hv⟩ := complete h.1 h.2
    exact ⟨_, hv, by simpa using short hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains
