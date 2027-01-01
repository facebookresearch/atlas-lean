/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Sparse certificates for minimum edge-cost flow

A certificate is another arc table, with flows in place of capacities. It can omit unused
arcs. Each row must match an input arc, including its price, and both tables must have
unique endpoint pairs. The verifier adds the price once per used arc, not per unit of flow.
It checks conservation only at endpoints of certificate rows: a binary vertex count need not
be polynomial in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Table := List Row
private abbrev Inst := MinimumEdgeCostFlowInstance

private def ends (a : Row) := (a.1, a.2.1)
private def units (a : Row) := a.2.2.1
private def charge (a : Row) := if units a = 0 then 0 else a.2.2.2
private def into (t : Table) (v : ℕ) := (t.map fun a => if a.2.1 = v then units a else 0).sum
private def outOf (t : Table) (v : ℕ) := (t.map fun a => if a.1 = v then units a else 0).sum

private def allowed (r a : Row) : Prop :=
  ends r = ends a ∧ units r ≤ units a ∧ r.2.2.2 = a.2.2.2

private def balancedAt (z : Row) (t : Table) (v : ℕ) : Prop :=
  v = z.1 ∨ v = z.2.1 ∨ into t v = outOf t v

private def valid (i : Inst) (t : Table) : Prop :=
  WellFormed i ∧ (t.map ends).Nodup ∧ (∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a) ∧
    (∀ r ∈ t, balancedAt i.2.2 t r.1 ∧ balancedAt i.2.2 t r.2.1) ∧
    i.2.2.2.2.1 + outOf t i.2.2.2.1 ≤ into t i.2.2.2.1 ∧ (t.map charge).sum ≤ i.2.2.2.2.2

private instance decidableValid (i : Inst) (t : Table) : Decidable (valid i t) := by
  unfold valid WellFormed allowed balancedAt
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyValid : PolyRaw (fun p : Inst × Table => decide (valid p.1 p.2)) := by
  unfold valid WellFormed arcs allowed balancedAt into outOf ends charge units
  simp only [← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ## Interpreting sparse tables as matrices -/

private def cell (t : Table) (g : Row → ℕ) (u v : ℕ) :=
  (t.map fun a => if a.1 = u then (if a.2.1 = v then g a else 0) else 0).sum

private theorem onRow {t : Table} (hd : (t.map ends).Nodup) {a : Row} (ha : a ∈ t)
    (g : Row → ℕ) : cell t g a.1 a.2.1 = g a := by
  unfold cell
  rw [List.sum_map_eq_nsmul_single a, List.nodup_iff_count_eq_one.mp (hd.of_map ends) a ha]
  · simp
  · intro b hne hb
    split_ifs with hu hv
    · exact (hne (List.inj_on_of_nodup_map hd hb ha (Prod.ext hu hv))).elim
    all_goals rfl

private theorem offTable {t : Table} {u v : ℕ} (ha : (u, v) ∉ t.map ends) (g : Row → ℕ) :
    cell t g u v = 0 := by
  rw [cell, List.sum_eq_zero_iff, List.forall_mem_map]
  intro a h
  split_ifs with hu hv
  · exact (ha (List.mem_map.mpr ⟨a, h, Prod.ext hu hv⟩)).elim
  all_goals rfl

private theorem inputRow {i : Inst} (hi : WellFormed i) {a : Row} (ha : a ∈ i.2.1) :
    capacity i a.1 a.2.1 = units a ∧ price i a.1 a.2.1 = a.2.2.2 := by
  have hd : (i.2.1.map ends).Nodup := hi.1.1
  unfold capacity price
  cases h : i.2.1.find? (fun r => decide (r.1 = a.1 ∧ r.2.1 = a.2.1)) with
  | none => exact (List.find?_eq_none.mp h a ha (by simp)).elim
  | some b =>
    have he := List.find?_some h
    simp only [decide_eq_true_eq] at he
    obtain ⟨hu, hv⟩ := he
    have := List.inj_on_of_nodup_map hd (List.mem_of_find?_eq_some h) ha (Prod.ext hu hv)
    subst b
    exact ⟨rfl, rfl⟩

private theorem capZero {i : Inst} {u v : ℕ} (h : (u, v) ∉ arcs i) : capacity i u v = 0 := by
  unfold capacity
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro a ha hp
    obtain ⟨hu, hv⟩ := of_decide_eq_true hp
    exact h (List.mem_map.mpr ⟨a, ha, Prod.ext hu hv⟩)

private def inside (n : ℕ) (t : Table) := ∀ a ∈ t, a.1 < n ∧ a.2.1 < n

private theorem tableFacts {i : Inst} {t : Table} (hi : WellFormed i) (hd : (t.map ends).Nodup)
    (hp : ∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a) :
    inside i.1 t ∧ ∀ u v, cell t units u v ≤ capacity i u v ∧
      cell t charge u v = if cell t units u v = 0 then 0 else price i u v := by
  constructor
  · intro r hr
    obtain ⟨a, ha, he, _⟩ := hp r hr
    have hm : ends r ∈ arcs i := he.symm ▸ (show ends a ∈ arcs i from List.mem_map_of_mem ha)
    exact ⟨(hi.1.2 _ hm).1, (hi.1.2 _ hm).2.1⟩
  · intro u v
    by_cases h : (u, v) ∈ t.map ends
    · obtain ⟨r, hr, hkey⟩ := List.mem_map.mp h
      obtain ⟨a, ha, he, hle, hprice⟩ := hp r hr
      obtain ⟨hu, hv⟩ := Prod.mk.inj hkey
      subst u v
      obtain ⟨hu', hv'⟩ := Prod.mk.inj he
      rw [onRow hd hr, onRow hd hr, hu', hv', (inputRow hi ha).1, (inputRow hi ha).2]
      exact ⟨hle, by rw [charge, hprice]⟩
    · simp [offTable h]

private theorem sumPoint {n a : ℕ} (h : a < n) (b : ℕ) :
    (∑ u : Fin n, if a = u.val then b else 0) = b := by
  simpa only [Fin.ext_iff] using Fintype.sum_ite_eq (⟨a, h⟩ : Fin n) (fun _ => b)

private theorem rowSums {n : ℕ} {t : Table} (h : inside n t) (v : ℕ) :
    (∑ u : Fin n, cell t units u v) = into t v ∧
    (∑ u : Fin n, cell t units v u) = outOf t v ∧
    (∑ u : Fin n, ∑ w : Fin n, cell t charge u w) = (t.map charge).sum := by
  induction t with
  | nil => simp [cell, into, outOf]
  | cons a t ih =>
    obtain ⟨hu, hv⟩ := h a (by simp)
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [cell] at h₁ h₂ h₃
    simp only [cell, into, outOf, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      h₁, h₂, h₃, sumPoint hu, Finset.sum_ite_irrel, sumPoint hv, Finset.sum_const_zero,
      and_self]

private theorem isolated {t : Table} {v : ℕ} (h : ∀ a ∈ t, a.1 ≠ v ∧ a.2.1 ≠ v) :
    into t v = outOf t v := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [ite_eq_right (h a ha).1, ite_eq_right (h a ha).2]

private theorem conservation {n : ℕ} {t : Table} (ht : inside n t) (z : Row)
    (hs : z.1 < n) (hd : z.2.1 < n) :
    (∀ r ∈ t, balancedAt z t r.1 ∧ balancedAt z t r.2.1) ↔
      ∀ v : Fin n, v ≠ ⟨z.1, hs⟩ → v ≠ ⟨z.2.1, hd⟩ → into t v = outOf t v := by
  constructor
  · intro h v h₁ h₂
    by_contra ne
    apply ne
    apply isolated
    intro a ha
    have bad : ¬ balancedAt z t v := by
      simpa [balancedAt, Fin.ext_iff] using And.intro h₁ (And.intro h₂ ne)
    exact ⟨fun he => bad (he ▸ (h a ha).1), fun he => bad (he ▸ (h a ha).2)⟩
  · intro h a ha
    have ok (u : ℕ) (hu : u < n) : balancedAt z t u := by
      unfold balancedAt
      rw [or_iff_not_imp_left, or_iff_not_imp_left]
      exact fun h₁ h₂ => h ⟨u, hu⟩ (fun he => h₁ (congrArg Fin.val he))
        (fun he => h₂ (congrArg Fin.val he))
    exact ⟨ok _ (ht a ha).1, ok _ (ht a ha).2⟩

private theorem flowCriterion {i : Inst} {t : Table} (hi : WellFormed i) (hd : (t.map ends).Nodup)
    (hp : ∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a) (hs : i.2.2.1 < i.1) (ht : i.2.2.2.1 < i.1)
    (f : Fin i.1 → Fin i.1 → ℕ) (hf : ∀ u v, f u v = cell t units u v) :
    valid i t ↔
      MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
        (fun u v : Fin i.1 => (capacity i u v : ℝ)) ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩
        (fun u v => (f u v : ℝ)) ∧
      (i.2.2.2.2.1 : ℝ) ≤ (∑ u, (f u ⟨i.2.2.2.1, ht⟩ : ℝ)) -
        ∑ w, (f ⟨i.2.2.2.1, ht⟩ w : ℝ) ∧
      (∑ u, ∑ v, if f u v = 0 then 0 else price i u v) ≤ i.2.2.2.2.2 := by
  obtain ⟨hin, hcell⟩ := tableFacts hi hd hp
  have hcap (u v : Fin i.1) : f u v ≤ capacity i u v := (hf u v) ▸ (hcell u v).1
  have hcost (u v : Fin i.1) : (if f u v = 0 then 0 else price i u v) = cell t charge u v := by
    rw [hf, (hcell u v).2]
  have hincoming (v : Fin i.1) : (∑ u, (f u v : ℝ)) = (into t v : ℝ) := by
    simp only [hf, ← Nat.cast_sum, (rowSums hin v).1]
  have houtgoing (v : Fin i.1) : (∑ u, (f v u : ℝ)) = (outOf t v : ℝ) := by
    simp only [hf, ← Nat.cast_sum, (rowSums hin v).2.1]
  simp only [valid, hi, hd, and_iff_right hp, true_and, conservation hin i.2.2 hs ht,
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow, Nat.cast_nonneg,
    Nat.cast_le, hcap, implies_true, hincoming, houtgoing, Nat.cast_inj, le_sub_iff_add_le,
    ← Nat.cast_add, hcost, (rowSums hin 0).2.2]

private theorem sound {i : Inst} {t : Table} (h : valid i t) : MinimumEdgeCostFlowFeasible i := by
  have hs := h.1.2.2.1
  have ht := h.1.2.2.2.1
  exact ⟨hs, ht, fun u v => cell t units u v,
    (flowCriterion h.1 h.2.1 h.2.2.1 hs ht _ (fun _ _ => rfl)).mp h⟩

/-! ## Constructing a short certificate -/

-- Keeping the endpoints and price and replacing each capacity by a flow no larger than it
-- cannot increase the table's canonical encoding length.
private theorem shortTable (t : Table) (g : Row → Row) (hg : ∀ a ∈ t, allowed (g a) a) :
    (bitEncode (t.map g)).length ≤ (bitEncode t).length := by
  induction t with
  | nil => exact le_rfl
  | cons a t ih =>
    obtain ⟨he, hle, hprice⟩ := hg a (by simp)
    obtain ⟨hu, hv⟩ := Prod.mk.inj he
    have hlen := PolyRaw.length_encode_nat_mono hle
    have htail := ih fun b hb => hg b (List.mem_cons_of_mem _ hb)
    unfold units at hlen
    simp only [List.map_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      PolyRaw.length_encode_prod, hu, hv, hprice]
    omega

private theorem complete {i : Inst} (hi : WellFormed i) (h : MinimumEdgeCostFlowFeasible i) :
    ∃ t, valid i t ∧ (bitEncode t).length ≤ (bitEncode i).length := by
  obtain ⟨hs, ht, f, hf, hnet, hprice⟩ := h
  let g (a : Row) : Row := (a.1, a.2.1,
    if hu : a.1 < i.1 then (if hv : a.2.1 < i.1 then f ⟨a.1, hu⟩ ⟨a.2.1, hv⟩ else 0)
      else 0, a.2.2.2)
  have cap (u v : Fin i.1) : f u v ≤ capacity i u v := Nat.cast_le (α := ℝ) |>.mp (hf.2.1 u v)
  have hg (a : Row) (ha : a ∈ i.2.1) : allowed (g a) a := by
    have hv := hi.1.2 (ends a) (List.mem_map_of_mem ha)
    refine ⟨rfl, ?_, rfl⟩
    simpa only [units, g, dite_eq_left (show a.1 < i.1 from hv.1),
      dite_eq_left (show a.2.1 < i.1 from hv.2.1), (inputRow hi ha).1] using
      cap ⟨a.1, hv.1⟩ ⟨a.2.1, hv.2.1⟩
  let t := i.2.1.map g
  have keys : t.map ends = arcs i := by rw [show t = _ from rfl, List.map_map]; rfl
  have hd : (t.map ends).Nodup := keys.symm ▸ hi.1.1
  have hp : ∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a := by
    rw [List.forall_mem_map]
    exact fun a ha => ⟨a, ha, hg a ha⟩
  refine ⟨t, ?_, (shortTable _ g hg).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))⟩
  refine (flowCriterion hi hd hp hs ht f ?_).mpr ⟨hf, hnet, hprice⟩
  intro u v
  by_cases huv : (u.val, v.val) ∈ arcs i
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp huv
    obtain ⟨hu, hv⟩ := Prod.mk.inj he
    have hcell := onRow hd (show g a ∈ t from List.mem_map_of_mem ha) units
    simpa only [g, units, hu, hv, dite_eq_left u.isLt, dite_eq_left v.isLt, Fin.eta] using
      hcell.symm
  · rw [offTable (by rwa [keys])]
    exact Nat.eq_zero_of_le_zero ((cap u v).trans_eq (capZero huv))

/-- **MINIMUM EDGE-COST FLOW belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumEdgeCostFlow_mem_NP :
    minimumEdgeCostFlowDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have rowCanon : PolyCanonical Row :=
    polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have rowDec : PolyDecodable Row :=
    polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn))
  have tableCanon := polyCanonical_list rowCanon
  have tableDec := polyDecodable_list rowDec
  refine mem_NP_of_polyRaw (P := fun i : Inst => WellFormed i ∧ MinimumEdgeCostFlowFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod tableCanon rowCanon))
    (polyDecodable_prod dn (polyDecodable_prod tableDec rowDec))
    tableCanon tableDec ?_ polyValid ?_ Polynomial.X ?_
  · intro x
    cases h : bitDecode (α := Inst) x <;> simp [minimumEdgeCostFlowDec, h]
  · intro i t h
    have hv := of_decide_eq_true h
    exact ⟨hv.1, sound hv⟩
  · rintro i ⟨hi, hf⟩
    simpa only [decide_eq_true_eq, Polynomial.eval_X] using complete hi hf

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow
