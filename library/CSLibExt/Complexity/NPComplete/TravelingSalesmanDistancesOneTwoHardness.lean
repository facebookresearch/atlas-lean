/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Rotate

/-! # SAT reduces to traveling salesman with distances 1 and 2 -/

namespace MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo

open Cslib.Complexity
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev PathInstance := HamiltonianPathUndirected.HamiltonianPathUndirectedInstance
private abbrev PathFeasible := HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible
private abbrev PathWellFormed := HamiltonianPathUndirected.WellFormed
private abbrev Edge := ℕ × ℕ

/-! ## Constructing the TSP instance -/

private def edgeOK (i : PathInstance) (e : Edge) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !(e.1 == e.2) &&
    (i.2.count e == 1) && !(i.2.contains e.swap)

private def ready (i : PathInstance) : Bool :=
  decide (0 < i.1) && decide (i.1 < (i.2 ++ i.2).length + 2) && i.2.all (edgeOK i)

private theorem ready_iff (i : PathInstance) :
    ready i = true ↔ PathWellFormed i ∧ i.1 ≤ i.2.length + i.2.length + 1 := by
  simp only [ready, edgeOK, Bool.and_eq_true, decide_eq_true_eq, List.length_append,
    List.all_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, List.contains_eq_mem,
    decide_eq_false_iff_not, HamiltonianPathUndirected.WellFormed, List.nodup_iff_count_eq_one]
  constructor
  · rintro ⟨⟨hn, hs⟩, he⟩
    exact ⟨⟨hn, fun e hm => (he e hm).1.2, fun e hm =>
      ⟨(he e hm).1.1.1.1, (he e hm).1.1.1.2, (he e hm).1.1.2, (he e hm).2⟩⟩, by omega⟩
  · rintro ⟨⟨hn, hd, he⟩, hs⟩
    exact ⟨⟨hn, by omega⟩, fun e hm =>
      ⟨⟨⟨⟨(he e hm).1, (he e hm).2.1⟩, (he e hm).2.2.1⟩, hd e hm⟩, (he e hm).2.2.2⟩⟩

private def linked (i : PathInstance) (a b : ℕ) : Bool :=
  (a == i.1) || (b == i.1) || i.2.contains (a, b) || i.2.contains (b, a)

private def weight (i : PathInstance) (a b : ℕ) : ℕ :=
  if a == b then 0 else if linked i a b then 1 else 2

private theorem weight_symm (i : PathInstance) (a b : ℕ) : weight i a b = weight i b a := by
  have h : linked i a b = linked i b a := by
    unfold linked
    ac_rfl
  simp [weight, h, eq_comm (a := a) (b := b)]

private theorem weight_cases {i : PathInstance} {a b : ℕ} (h : a ≠ b) :
    weight i a b = 1 ∨ weight i a b = 2 := by
  simp only [weight, beq_iff_eq, h, ite_false]
  split <;> simp_all

private theorem weight_pivot {i : PathInstance} {a : ℕ} (ha : a < i.1) :
    weight i i.1 a = 1 ∧ weight i a i.1 = 1 := by
  have h : weight i i.1 a = 1 := by
    simp [weight, linked, Nat.ne_of_gt ha]
  exact ⟨h, weight_symm i a i.1 ▸ h⟩

private theorem weight_old {i : PathInstance} (a b : Fin i.1) :
    weight i a b = 1 ↔ (HamiltonianPathUndirected.Graph i).Adj a b := by
  by_cases h : (a : ℕ) = (b : ℕ)
  · simp [weight, (Fin.ext h : a = b)]
  · simp [weight, linked, h, HamiltonianPathUndirected.Graph, Cslib.Complexity.Karp.edgeGraph,
      Fin.ne_iff_vne, Nat.ne_of_lt a.isLt, Nat.ne_of_lt b.isLt, Bool.or_eq_true]
    tauto

private theorem vertex_bound {i : PathInstance} (hi : PathFeasible i) (hn : 0 < i.1) :
    i.1 ≤ i.2.length + i.2.length + 1 := by
  obtain ⟨path, _, hlen, hcover, hadj⟩ := hi
  have hp : 0 < path.length := hlen.symm ▸ hn
  let last : ℕ := path[path.length - 1]'(by omega)
  let listed := last :: (i.2.map Prod.fst ++ i.2.map Prod.snd)
  have hsub : List.range i.1 ⊆ listed := by
    intro v hv
    have hlt := List.mem_range.mp hv
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hcover ⟨v, hlt⟩)
    by_cases hnext : j + 1 < path.length
    · have ha := hadj j hnext
      change _ ∧ (((path[j] : ℕ), (path[j + 1] : ℕ)) ∈ i.2 ∨
        ((path[j + 1] : ℕ), (path[j] : ℕ)) ∈ i.2) at ha
      rcases ha.2 with hm | hm
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨_, hm, congrArg Fin.val he⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨_, hm, congrArg Fin.val he⟩))
    · have hj' : j = path.length - 1 := by omega
      subst j
      exact List.mem_cons.mpr (Or.inl (congrArg Fin.val he).symm)
  simpa [listed, Nat.add_comm] using (List.nodup_range.subperm hsub).length_le

private def cityCount (i : PathInstance) : ℕ := if ready i then i.1 + 1 else 0

private def toTsp (i : PathInstance) : Tsp.TspInstance :=
  let m := cityCount i
  (m, (List.range m).map (fun a => (List.range m).map (weight i a)), m)

private theorem entry_toTsp {i : PathInstance} {a b : ℕ}
    (ha : a < cityCount i) (hb : b < cityCount i) :
    (((toTsp i).2.1.getD a []).getD b 0) = weight i a b := by
  unfold toTsp
  have ha' : a < ((List.range (cityCount i)).map
      (fun x => (List.range (cityCount i)).map (weight i x))).length := by simpa using ha
  rw [List.getD_eq_getElem _ _ ha', List.getElem_map, List.getElem_range]
  have hb' : b < ((List.range (cityCount i)).map (weight i a)).length := by simpa using hb
  rw [List.getD_eq_getElem _ _ hb', List.getElem_map, List.getElem_range]

private theorem wellFormed_toTsp (i : PathInstance) : WellFormed (toTsp i) ↔ ready i = true := by
  constructor
  · intro hw
    have hn : 0 < cityCount i := hw.1.1
    by_cases h : ready i = true
    · exact h
    · simp [cityCount, h] at hn
  · intro h
    have hm : 0 < cityCount i := by simp [cityCount, h]
    refine ⟨⟨hm, by simp [toTsp], ?_, ?_, ?_⟩, ?_, hm⟩
    · simp [toTsp]
    · intro a ha b hb
      rw [entry_toTsp ha hb, entry_toTsp hb ha, weight_symm]
    · intro a ha
      rw [entry_toTsp ha ha]
      simp [weight]
    · intro a ha b hb hab
      rw [entry_toTsp ha hb]
      exact weight_cases hab

private def UnitTour (i : PathInstance) (t : List ℕ) : Prop :=
  ∀ j (hj : j < t.length),
    weight i t[j] (t[(j + 1) % t.length]'(Nat.mod_lt _ (by omega))) = 1

private theorem cost_iff {i : PathInstance} {t : List ℕ} (ht : t.Nodup)
    (hm : t.length = cityCount i) (h₂ : 2 ≤ t.length) (hr : ∀ a ∈ t, a < cityCount i) :
    Tsp.TourLength (toTsp i).2.1 t ≤ cityCount i ↔ UnitTour i t := by
  let f (j : ℕ) := weight i (t.getD j 0) (t.getD ((j + 1) % t.length) 0)
  have hcost : Tsp.TourLength (toTsp i).2.1 t = ∑ j ∈ Finset.range t.length, f j := by
    unfold Tsp.TourLength
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hk : (j + 1) % t.length < t.length := Nat.mod_lt _ (by omega)
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk,
      entry_toTsp (hr _ (List.getElem_mem hj')) (hr _ (List.getElem_mem hk))]
    simp only [f, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk]
  have hle (j : ℕ) (hj : j ∈ Finset.range t.length) : 1 ≤ f j := by
    have hj' := Finset.mem_range.mp hj
    have hk : (j + 1) % t.length < t.length := Nat.mod_lt _ (by omega)
    have hne : j ≠ (j + 1) % t.length := by
      by_cases h : j + 1 < t.length
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [show j + 1 = t.length by omega, Nat.mod_self]; omega
    dsimp [f]
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk]
    rcases weight_cases (i := i) (ht.getElem_inj_iff.not.mpr hne) with h | h <;> omega
  rw [hcost, ← hm]
  have hsum : (∑ _j ∈ Finset.range t.length, (1 : ℕ)) = t.length := by simp
  have hge := (Finset.sum_le_sum hle).trans_eq' hsum
  have hiff : (∑ j ∈ Finset.range t.length, f j) ≤ t.length ↔
      ∀ j ∈ Finset.range t.length, (1 : ℕ) = f j := by
    rw [← Finset.sum_eq_sum_iff_of_le hle, hsum]
    exact ⟨fun h => Nat.le_antisymm hge h, fun h => h.ge⟩
  rw [hiff]
  simp only [UnitTour, Finset.mem_range]
  constructor <;> intro h j hj <;>
    simpa only [f, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (Nat.mod_lt (j + 1) (by omega : 0 < t.length))]
      using (h j hj).symm

private theorem unitTour_rotate {i : PathInstance} {t : List ℕ} (ht : UnitTour i t) (k : ℕ) :
    UnitTour i (t.rotate k) := by
  intro j hj
  have hj' : j < t.length := by simpa using hj
  have hm : (j + k) % t.length < t.length := Nat.mod_lt _ (by omega)
  rw [List.getElem_rotate, List.getElem_rotate]
  simp only [List.length_rotate]
  have he : ((j + 1) % t.length + k) % t.length =
      ((j + k) % t.length + 1) % t.length := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  simpa only [he] using ht ((j + k) % t.length) hm

private theorem feasible_toTsp {i : PathInstance} (hready : ready i = true) :
    Tsp.TspFeasible (toTsp i) ↔ PathFeasible i := by
  have hn := ((ready_iff i).mp hready).1.1
  have hm : cityCount i = i.1 + 1 := by simp [cityCount, hready]
  constructor
  · rintro ⟨t, hnd, hlen, hcover, hcost⟩
    change t.length = cityCount i at hlen
    change ∀ v < cityCount i, v ∈ t at hcover
    have hp : (List.range (cityCount i)).Perm t :=
      (List.nodup_range.subperm fun _ hv => hcover _ (List.mem_range.mp hv)).perm_of_length_le
        (by simp [hlen])
    have hb (v) (hv : v ∈ t) : v < cityCount i := List.mem_range.mp (hp.mem_iff.mpr hv)
    have hu := (cost_iff hnd hlen (by omega) hb).mp hcost
    have hmem := hcover i.1 (by omega)
    let k := t.idxOf i.1
    have hk : k < t.length := List.idxOf_lt_length_of_mem hmem
    have hrot := unitTour_rotate hu k
    have hform : ∃ vals, t.rotate k = i.1 :: vals := by
      cases he : t.rotate k with
      | nil => have hh := List.length_rotate t k; simp [he, hlen, hm] at hh
      | cons a vals =>
        have ha : (t.rotate k)[0]'(by simp [he]) = i.1 := by
          rw [List.getElem_rotate]
          simpa only [Nat.zero_add, Nat.mod_eq_of_lt hk] using List.getElem_idxOf hk
        exact ⟨vals, by simpa [he] using congrArg (fun a => a :: vals) ha⟩
    obtain ⟨vals, he⟩ := hform
    have hvlen : vals.length = i.1 := by
      have hh := List.length_rotate t k
      simp only [he, List.length_cons, hlen, hm] at hh
      omega
    have hvnd : (i.1 :: vals).Nodup := he ▸ (List.rotate_perm t k).nodup_iff.mpr hnd
    have hvlt (v : ℕ) (hv : v ∈ vals) : v < i.1 := by
      have htmem : v ∈ t := (List.rotate_perm t k).mem_iff.mp (by
        rw [he]
        exact List.mem_cons_of_mem _ hv)
      have hb' := hb v htmem
      have hne : v ≠ i.1 := by
        rintro rfl
        exact (List.nodup_cons.mp hvnd).1 hv
      omega
    let path := vals.map (fun v => (⟨v % i.1, Nat.mod_lt _ hn⟩ : Fin i.1))
    have hvals : path.map Fin.val = vals := by
      calc
        path.map Fin.val = vals.map id := by
          rw [List.map_map]
          exact List.map_congr_left fun v hv => Nat.mod_eq_of_lt (hvlt v hv)
        _ = vals := List.map_id _
    have hpathlen : path.length = i.1 := by simpa [path] using hvlen
    refine ⟨path, List.Nodup.of_map (f := Fin.val) (hvals ▸ (List.nodup_cons.mp hvnd).2),
      hpathlen, ?_, ?_⟩
    · intro v
      have hv : v.val ∈ t.rotate k := (List.rotate_perm t k).mem_iff.mpr (hcover _ (by omega))
      have hv' : v.val ∈ vals := by simpa [he, Nat.ne_of_lt v.isLt] using hv
      have hv'' : v.val ∈ path.map Fin.val := hvals ▸ hv'
      obtain ⟨w, hw, hwv⟩ := List.mem_map.mp hv''
      exact Fin.ext hwv ▸ hw
    · intro j hj
      rw [he] at hrot
      have hs : j + 1 < vals.length := by simpa [path] using hj
      have hh := hrot (j + 1) (by simp only [List.length_cons]; omega)
      have hj' : j + 1 + 1 < (i.1 :: vals).length := by simp only [List.length_cons]; omega
      simp only [Nat.mod_eq_of_lt hj', List.getElem_cons_succ] at hh
      apply (weight_old _ _).mp
      simpa [path, Nat.mod_eq_of_lt (hvlt _ (List.getElem_mem (show j < vals.length by omega))),
        Nat.mod_eq_of_lt (hvlt _ (List.getElem_mem hs))] using hh
  · rintro ⟨path, hnd, hlen, hcover, hadj⟩
    let t := i.1 :: path.map Fin.val
    have htlen : t.length = cityCount i := by simp [t, hlen, hm]
    have hb (a : ℕ) (ha : a ∈ t) : a < cityCount i := by
      rw [hm]
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
        exact v.isLt.trans (Nat.lt_succ_self _)
    have htnd : t.Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hnd.map Fin.val_injective⟩
      intro h
      obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      exact (Nat.ne_of_lt v.isLt) hv
    refine ⟨t, htnd, htlen, ?_, (cost_iff htnd htlen (by omega) hb).mpr ?_⟩
    · intro v hv
      change v < cityCount i at hv
      by_cases he : v = i.1
      · simp [t, he]
      · have hv' : v < i.1 := by omega
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, hv'⟩, hcover _, rfl⟩)
    · intro j hj
      have htlen' : t.length = path.length + 1 := by simp [t]
      cases j with
      | zero =>
        have h₁ : 1 < t.length := by omega
        have he : (0 + 1) % t.length = 1 := Nat.mod_eq_of_lt h₁
        simp only [he]
        simpa only [t, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] using
          (weight_pivot (i := i) (path[0]'(by omega)).isLt).1
      | succ j =>
        by_cases hstep : j + 1 < path.length
        · have h₁ : j + 1 + 1 < t.length := by omega
          simp only [Nat.mod_eq_of_lt h₁]
          simpa only [t, List.getElem_cons_succ, List.getElem_map] using
            (weight_old _ _).mpr (hadj j hstep)
        · have h₁ : j.succ + 1 = t.length := by omega
          simp only [h₁, Nat.mod_self]
          simpa only [t, List.getElem_cons_succ, List.getElem_map, List.getElem_cons_zero] using
            (weight_pivot (i := i) (path[j]'(by omega)).isLt).2

/-! ## Running time -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem rawReady : PolyRaw ready := by
  unfold ready edgeOK
  simp only [Prod.swap, List.contains_eq_mem, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

private theorem rawWeight : PolyRaw (fun p : (PathInstance × ℕ) × ℕ => weight p.1.1 p.1.2 p.2) := by
  simp only [weight, linked, List.contains_eq_mem, beq_eq_decide, decide_eq_true_eq]
  fun_prop

private theorem rawToTsp : PolyRaw toTsp := by
  have hm : PolyRaw cityCount :=
    PolyRaw.ite rawReady (PolyRaw.fst.comp PolyRaw.succ) (PolyRaw.const 0)
  have hr : PolyRaw (fun i : PathInstance => List.range (cityCount i)) := by
    apply PolyRaw.range hm (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)
    intro i
    have hs : i.2.length ≤ (bitEncode i).length := by
      have h := PolyRaw.length_le_encode_list i.2
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    by_cases h : ready i = true
    · have h' := ((ready_iff i).mp h).2
      simp only [cityCount, h, ite_true]
      omega
    · simp [cityCount, h]
  exact hm.pair ((PolyRaw.listMap hr (PolyRaw.listMap (PolyRaw.fst.comp hr) rawWeight)).pair hm)

private theorem path_reduces_to_tsp : PolyManyOneRed
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec travelingSalesmanDistancesOneTwoDec := by
  let no : Tsp.TspInstance := (0, [], 0)
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hp : IsPolyTime (fun x : List Bool => (bitDecode x : Option PathInstance).elim no toTsp) :=
    PolyRaw.decodeElim hc hd rawToTsp no
  refine ⟨fun x => bitEncode ((bitDecode x : Option PathInstance).elim no toTsp),
    hp.comp polyEncode, fun x => ?_⟩
  unfold HamiltonianPathUndirected.hamiltonianPathUndirectedDec travelingSalesmanDistancesOneTwoDec
  rw [bitDecode_bitEncode]
  cases h : (bitDecode x : Option PathInstance) with
  | none => simp [no, WellFormed, Tsp.WellFormed]
  | some i =>
    classical
    change decide (PathWellFormed i ∧ PathFeasible i) =
      decide (WellFormed (toTsp i) ∧ Tsp.TspFeasible (toTsp i))
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hr := (ready_iff i).mpr ⟨hw, vertex_bound hf hw.1⟩
      exact ⟨(wellFormed_toTsp i).mpr hr, (feasible_toTsp hr).mpr hf⟩
    · rintro ⟨hw, hf⟩
      have hr := (wellFormed_toTsp i).mp hw
      exact ⟨((ready_iff i).mp hr).1, (feasible_toTsp hr).mp hf⟩

/-- **SAT reduces to TRAVELING SALESMAN with distances 1 and 2.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the decision hardness, see Bhattacharyya, *A note on complexity of traveling tournament problem*
(2009), §2, the Hamiltonian-cycle reduction immediately after the (1,2)-TSP definition. Garey and
Johnson (1979), [ND22], comment, is a historical reference. -/
public theorem satDec_polyManyOneRed_travelingSalesmanDistancesOneTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec travelingSalesmanDistancesOneTwoDec :=
  PolyManyOneRed.trans HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    path_reduces_to_tsp

end MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo
