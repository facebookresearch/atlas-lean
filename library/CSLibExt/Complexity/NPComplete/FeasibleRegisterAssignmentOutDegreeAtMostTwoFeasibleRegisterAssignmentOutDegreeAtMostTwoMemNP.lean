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

import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Feasible register assignment with out-degree at most two belongs to NP

* `feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP` proves membership in NP using the
  vertex order and the successive live sets as a certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

open BitstringEncoding
open FeasibleRegisterAssignment (FeasibleRegisterAssignmentInstance
  FeasibleRegisterAssignmentFeasible toRegisterSufficiency)
open RegisterSufficiency (Graph)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open Decoded (listSize pairSize list_bound pair_bound)

private abbrev Instance := FeasibleRegisterAssignmentInstance

-- The certificate lists the arc and order indices, the vertex order, and the live sets.
private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

private abbrev Context := Instance × Certificate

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

-- The only ranges we traverse are bounded by explicit lists, not the binary vertex count.
private def check (p : Context) : Bool :=
  let n := p.1.1
  let es := p.1.2.1
  let k := p.1.2.2.1
  let regs := p.1.2.2.2
  let js := p.2.1
  let order := p.2.2.1
  let rows := p.2.2.2
  let positions := List.range order.length
  decide (regs.length = n) && decide (0 < k) && regs.all (fun r => decide (r < k)) &&
    es.all (fun a => decide (a.1 < n) && decide (a.2 < n)) &&
    (List.range es.length).all (fun j => decide (j ∈ js)) &&
    positions.all (fun j => decide (j ∈ js)) && decide (es.dedup = es) &&
    (es.all fun a => es.all fun b => es.all fun c =>
      !(decide (a.1 = b.1) && decide (a.1 = c.1)) ||
        (decide (a.2 = b.2) || (decide (a.2 = c.2) || decide (b.2 = c.2)))) &&
    decide (order.length = n) && order.all (fun u => decide (u < n)) &&
    decide (order.dedup = order) && decide (rows.length = n + 1) &&
    decide (rows.getD 0 [] = []) &&
    (rows.all fun row => row.all fun u => decide (u < n) &&
      row.all fun v => decide (u = v) || !decide (regs.getD u 0 = regs.getD v 0)) &&
    (positions.all fun u => es.any (fun a => decide (a.2 = u)) || decide (u ∈ rows.getD n [])) &&
    (positions.all fun j =>
      let old := rows.getD j []
      let next := rows.getD (j + 1) []
      let v := order.getD j 0
      decide (v ∈ next) && (next.all fun u => decide (u = v) || decide (u ∈ old)) &&
        es.all fun a => !decide (a.1 = v) || decide (a.2 ∈ old))

private theorem polyCheck : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff (i : Instance) (c : Certificate) :
    check (i, c) = true ↔ CheckSpec i c := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range, List.dedup_eq_self,
    ← imp_iff_not_or, and_assoc]
  constructor
  · rintro ⟨hl, hk, hr, he, hce, hco, hne, hd, ho, hob, hno, ht, hz, hrows, hf, hs⟩
    exact ⟨hl, hk, hr, he, hce, hco, hne, hd, ho, hob, hno, ht, hz, hrows, hf, hs⟩
  · intro h
    exact ⟨h.regsLength, h.positive, h.regsBound, h.endpoints, h.arcCoverage, h.orderCoverage,
      h.arcsNodup, h.outDegree, h.orderLength, h.orderBound, h.orderNodup, h.rowsLength,
      h.initial, h.rowsOk, h.final, h.steps⟩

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

private theorem decoded_register_count_le {x : List Bool} {i : Instance}
    (hx : bitDecode x = some i) : i.2.2.2.length ≤ x.length := by
  obtain ⟨n, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨es, krs, rfl, -, hkrs⟩ := decoded_pair_parts hr
  have h : i.2.2.2.length ≤ krs.length := decoded_snd_list_length_le hkrs
  simp only [List.length_append]
  exact Nat.le_add_left_of_le (Nat.le_add_left_of_le h)

private def certSize {R : Type} [Semiring R] (m : R) :=
  let row := listSize m m
  pairSize row (pairSize row (listSize m row))

private theorem certificate_length {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (v : Equiv.Perm (Fin i.1))
    (S : Fin (i.1 + 1) → Finset (Fin i.1)) :
    (bitEncode (certificateOf v S)).length ≤ certSize (x.length + 1) := by
  let B := x.length + 1
  have hn : i.1 ≤ x.length := hw.1.2.1 ▸ decoded_register_count_le hx
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hmax : max i.1 i.2.1.length ≤ B := by omega
  unfold certificateOf certSize
  refine pair_bound ?_ (pair_bound ?_ (list_bound (by simp; omega) ?_))
  · exact bounded_nat_list_encode_length_le _ B (by simpa using hmax)
      fun _ hu => (List.mem_range.mp hu).trans_le hmax
  · refine bounded_nat_list_encode_length_le _ B (by simp; omega) ?_
    exact List.forall_mem_ofFn_iff.mpr fun j => (v j).isLt.trans_le (by omega)
  · refine List.forall_mem_ofFn_iff.mpr fun t => ?_
    refine bounded_nat_list_encode_length_le _ B ?_ ?_
    · have hc : (S t).card ≤ B := (card_finset_fin_le (S t)).trans (by omega)
      simpa [rowOf] using hc
    · intro u hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact a.isLt.trans_le (by omega)

/-- **FEASIBLE REGISTER ASSIGNMENT belongs to NP for out-degree at most 2.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP :
    feasibleRegisterAssignmentOutDegreeAtMostTwoDec ∈ Cslib.Complexity.NP
    := by
  refine mem_NP_of_checks (check := CheckSpec)
    (good := fun i => WellFormed i ∧ FeasibleRegisterAssignmentFeasible i)
    (fun _ h => h.comp (Decodable.isSome (α := Instance)))
    (fun _ h => h.comp (Decodable.isSome (α := Certificate)))
    (certSize (Polynomial.X + 1)) (fun x => ?_) ?_
    (fun _ _ h => check_sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, hx]
  · refine ⟨_, polyDecodeThen polyCheck.isPolyTime false, ?_⟩
    rintro s ⟨i, c⟩ h
    simpa only [h, Option.elim_some] using check_iff i c
  · obtain ⟨hw, v, S, -, hz, hf, hs, hr⟩ := hg
    exact ⟨certificateOf v S, check_complete hw v S hz hf hs hr,
      by simpa [certSize, pairSize, listSize] using certificate_length hx hw v S⟩

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
