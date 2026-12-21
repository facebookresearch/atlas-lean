/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntervalFilamentGraphRecognitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interval filament graph recognition belongs to NP

A certificate samples each incident vertex's filament at the endpoints and at one intersection
per edge. Ranks give a polynomial bound on the integer coordinates and heights. The verifier
checks the samples and the strict height order of each nonadjacent pair on its common domain.
Linear interpolation realizes the samples, and isolated vertices can be added on disjoint
intervals beyond the sampled filaments. The verifier checks edge-list well-formedness using
a coloring witness, since every simple graph on `n` vertices admits a coloring with `n` colors.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polyEncode polyDecode)
open scoped BigOperators

/-- A row pairs the vertex and its endpoint columns with a list of column-height pairs. -/
private abbrev Row := (ℕ × ℕ × ℕ) × List (ℕ × ℕ)

private def vertex (r : Row) := r.1.1
private def start (r : Row) := r.1.2.1
private def finish (r : Row) := r.1.2.2

private def RowOK (r : Row) : Prop :=
  start r < finish r ∧
  (start r, 0) ∈ r.2 ∧ (finish r, 0) ∈ r.2 ∧
  ∀ p ∈ r.2, (start r ≤ p.1 ∧ p.1 ≤ finish r) ∧
    (start r < p.1 → ∃ q ∈ r.2, q.1 + 1 = p.1) ∧
    ∀ q ∈ r.2, p.1 = q.1 → p.2 = q.2

private def Joined (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u, v) ∈ es ∨ (v, u) ∈ es

private def Meets (r s : Row) : Prop :=
  ∃ p ∈ r.2, ∃ q ∈ s.2, p.1 = q.1 ∧ p.2 = q.2

private def Below (r s : Row) : Prop :=
  ∀ p ∈ r.2, ∀ q ∈ s.2, p.1 = q.1 → p.2 < q.2

private def PairOK (es : List (ℕ × ℕ)) (r s : Row) : Prop :=
  vertex r ≠ vertex s →
    (Joined es (vertex r) (vertex s) → Meets r s) ∧
    (¬ Joined es (vertex r) (vertex s) → Below r s ∨ Below s r)

private def Covered (rs : List Row) (v : ℕ) : Prop :=
  ∃ r ∈ rs, vertex r = v

private def Certificate (es : List (ℕ × ℕ)) (rs : List Row) : Prop :=
  (∀ e ∈ es, Covered rs e.1 ∧ Covered rs e.2) ∧
  (∀ r ∈ rs, RowOK r) ∧
  ∀ r ∈ rs, ∀ s ∈ rs, PairOK es r s

private theorem sample_exists {r : Row} (hr : RowOK r) {k : ℕ}
    (h₁ : start r ≤ k) (h₂ : k ≤ finish r) : ∃ p ∈ r.2, p.1 = k := by
  refine Nat.decreasingInduction' (motive := fun j => ∃ p ∈ r.2, p.1 = j)
    ?_ h₂ ⟨_, hr.2.2.1, rfl⟩
  intro j _ hj ⟨p, hp, he⟩
  obtain ⟨q, hq, hqj⟩ := (hr.2.2.2 _ hp).2.1 (by omega)
  exact ⟨q, hq, by omega⟩

private noncomputable def height (r : Row) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ p ∈ r.2, p.1 = k then h.choose.2 else 0

private theorem height_eq {r : Row} (hr : RowOK r) {p : ℕ × ℕ} (hp : p ∈ r.2) :
    height r p.1 = p.2 := by
  classical
  have h : ∃ q ∈ r.2, q.1 = p.1 := ⟨p, hp, rfl⟩
  simp only [height, dite_eq_left h]
  exact (hr.2.2.2 _ h.choose_spec.1).2.2 _ hp h.choose_spec.2

private noncomputable def hat (k : ℕ) (x : ℝ) : ℝ := max 0 (1 - |x - k|)

private noncomputable def polygon (r : Row) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (finish r + 1), hat k x * (height r k : ℝ)

private theorem continuous_polygon (r : Row) : Continuous (polygon r) := by
  unfold polygon
  exact continuous_finsetSum _ fun k _ =>
    (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)).mul
      continuous_const

private theorem polygon_nonneg (r : Row) (x : ℝ) : 0 ≤ polygon r x := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

private theorem hat_zero {k : ℕ} {x : ℝ} (h : 1 ≤ |x - (k : ℝ)|) : hat k x = 0 :=
  max_eq_left (sub_nonpos.mpr h)

private theorem polygon_at {r : Row} {k : ℕ} (hk : k ≤ finish r) :
    polygon r k = height r k := by
  unfold polygon
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · simp [hat]
  · intro j _ hj
    have hz : hat j k = 0 := by
      apply hat_zero
      rcases lt_or_gt_of_ne hj with h | h
      · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
    simp [hz]

private theorem polygon_between {r : Row} {k : ℕ} {x : ℝ} (hk : k + 1 ≤ finish r)
    (h₁ : (k : ℝ) ≤ x) (h₂ : x ≤ (k : ℝ) + 1) :
    polygon r x = ((k : ℝ) + 1 - x) * height r k + (x - k) * height r (k + 1) := by
  unfold polygon
  rw [← Finset.sum_subset (s₁ := {k, k + 1}) (s₂ := Finset.range (finish r + 1))]
  · have he : k ≠ k + 1 := by omega
    rw [Finset.sum_insert (by intro h; exact he (Finset.mem_singleton.mp h)), Finset.sum_singleton]
    have ha : hat k x = (k : ℝ) + 1 - x := by
      rw [hat, abs_of_nonneg (sub_nonneg.mpr h₁), max_eq_right (by linarith)]
      ring
    have hb : hat (k + 1) x = x - k := by
      rw [hat, Nat.cast_add, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr h₂),
        max_eq_right (by linarith)]
      ring
    rw [ha, hb]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    obtain rfl | rfl := hj <;> exact Finset.mem_range.mpr (by omega)
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hz : hat j x = 0 := by
      apply hat_zero
      by_cases h : j < k
      · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have h' : (k : ℝ) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
    simp [hz]

private theorem polygon_lt {r s : Row} (hr : RowOK r) (hs : RowOK s) (h : Below r s)
    {x : ℝ} (hx : x ∈ Set.Icc (start r : ℝ) (finish r) ∩ Set.Icc (start s : ℝ) (finish s)) :
    polygon r x < polygon s x := by
  have atColumn (j : ℕ) (hrj : start r ≤ j ∧ j ≤ finish r)
      (hsj : start s ≤ j ∧ j ≤ finish s) : (height r j : ℝ) < height s j := by
    obtain ⟨p, hp, hpk⟩ := sample_exists hr hrj.1 hrj.2
    obtain ⟨q, hq, hqk⟩ := sample_exists hs hsj.1 hsj.2
    have hh := h _ hp _ hq (hpk.trans hqk.symm)
    rw [← hpk, height_eq hr hp, hpk, ← hqk, height_eq hs hq]
    exact_mod_cast hh
  let k := ⌊x⌋₊
  have hn : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1.1
  have hk : (k : ℝ) ≤ x := Nat.floor_le hn
  have hk' : x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrl : start r ≤ k := Nat.le_floor hx.1.1
  have hsl : start s ≤ k := Nat.le_floor hx.2.1
  have hrr : k ≤ finish r := by exact_mod_cast hk.trans hx.1.2
  have hsr : k ≤ finish s := by exact_mod_cast hk.trans hx.2.2
  have hlt := atColumn k ⟨hrl, hrr⟩ ⟨hsl, hsr⟩
  rcases hk.eq_or_lt with he | he
  · rw [← he, polygon_at hrr, polygon_at hsr]
    exact hlt
  · have hr' : k + 1 ≤ finish r := by
      have : (k : ℝ) < finish r := he.trans_le hx.1.2
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hs' : k + 1 ≤ finish s := by
      have : (k : ℝ) < finish s := he.trans_le hx.2.2
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    have hlt' := atColumn (k + 1) ⟨by omega, hr'⟩ ⟨by omega, hs'⟩
    rw [polygon_between hr' hk hk'.le, polygon_between hs' hk hk'.le]
    exact add_lt_add (mul_lt_mul_of_pos_left hlt (by linarith))
      (mul_lt_mul_of_pos_left hlt' (by linarith))

private theorem polygon_endpoints {r : Row} (h : RowOK r) :
    polygon r (start r) = 0 ∧ polygon r (finish r) = 0 := by
  rw [polygon_at h.1.le, polygon_at le_rfl, height_eq h h.2.1, height_eq h h.2.2.1]
  simp

private theorem polygon_meets {r s : Row} (hr : RowOK r) (hs : RowOK s) (hm : Meets r s) :
    ∃ x ∈ Set.Icc (start r : ℝ) (finish r) ∩ Set.Icc (start s : ℝ) (finish s),
      polygon r x = polygon s x := by
  obtain ⟨p, hp, q, hq, hx, hy⟩ := hm
  have hpr := (hr.2.2.2 _ hp).1
  have hqs := (hs.2.2.2 _ hq).1
  refine ⟨p.1, ⟨⟨by exact_mod_cast hpr.1, by exact_mod_cast hpr.2⟩, ?_⟩, ?_⟩
  · rw [hx]
    exact ⟨by exact_mod_cast hqs.1, by exact_mod_cast hqs.2⟩
  · rw [polygon_at hpr.2, height_eq hr hp, hx, polygon_at hqs.2, height_eq hs hq, hy]

private theorem cert_sound {i : IntervalFilamentGraphRecognitionInstance} {rs : List Row}
    (h : Certificate i.2 rs) : IntervalFilamentGraphRecognitionFeasible i := by
  classical
  let M := (rs.map finish).sum + 1
  have hM {r} (hr : r ∈ rs) : finish r < M := by
    have hm := List.le_sum_of_mem (List.mem_map_of_mem (f := finish) hr)
    dsimp [M] at *
    omega
  let a (v : Fin i.1) : ℝ :=
    if hv : Covered rs v.val then start hv.choose else (M + 2 * v.val : ℕ)
  let b (v : Fin i.1) : ℝ :=
    if hv : Covered rs v.val then finish hv.choose else (M + 2 * v.val + 1 : ℕ)
  let f (v : Fin i.1) : ℝ → ℝ :=
    if hv : Covered rs v.val then polygon hv.choose else fun _ => 0
  have hadj {u v : Fin i.1} (huv : u ≠ v) :
      (Graph i).Adj u v ↔ Joined i.2 u.val v.val :=
    and_iff_right huv
  have edge_covered {u v : Fin i.1} (ha : (Graph i).Adj u v) :
      Covered rs u.val ∧ Covered rs v.val := by
    rcases (hadj ha.ne).mp ha with hm | hm
    · exact h.1 _ hm
    · exact (h.1 _ hm).symm
  refine ⟨a, b, f, ?_, ?_⟩
  · intro v
    by_cases hv : Covered rs v.val
    · have hr := h.2.1 _ hv.choose_spec.1
      simp only [a, b, f, dite_eq_left hv]
      exact ⟨by exact_mod_cast hr.1, (continuous_polygon _).continuousOn,
        fun x _ => polygon_nonneg _ x, polygon_endpoints hr⟩
    · simp [a, b, f, hv, continuousOn_const]
  · intro u v huv
    by_cases hu : Covered rs u.val <;> by_cases hv : Covered rs v.val
    · have hr := h.2.1 _ hu.choose_spec.1
      have hs := h.2.1 _ hv.choose_spec.1
      have hne : vertex hu.choose ≠ vertex hv.choose := by
        rw [hu.choose_spec.2, hv.choose_spec.2]
        exact fun he => huv (Fin.ext he)
      have hp := h.2.2 _ hu.choose_spec.1 _ hv.choose_spec.1 hne
      have ha := hadj huv
      rw [← hu.choose_spec.2, ← hv.choose_spec.2] at ha
      simp only [a, b, f, dite_eq_left hu, dite_eq_left hv]
      constructor
      · exact fun he => polygon_meets hr hs (hp.1 (ha.mp he))
      · rintro ⟨x, hx, heq⟩
        by_contra hn
        rcases hp.2 (fun hj => hn (ha.mpr hj)) with hh | hh
        · exact (polygon_lt hr hs hh hx).ne heq
        · exact (polygon_lt hs hr hh ⟨hx.2, hx.1⟩).ne heq.symm
    · refine iff_of_false (fun ha => hv (edge_covered ha).2) ?_
      rintro ⟨x, hx, _⟩
      have hlt : (finish hu.choose : ℝ) < (M + 2 * v.val : ℕ) := by
        exact_mod_cast (show finish hu.choose < M + 2 * v.val by
          have := hM hu.choose_spec.1
          omega)
      simp only [a, b, dite_eq_left hu, dite_eq_right hv] at hx
      exact hlt.not_ge (hx.2.1.trans hx.1.2)
    · refine iff_of_false (fun ha => hu (edge_covered ha).1) ?_
      rintro ⟨x, hx, _⟩
      have hlt : (finish hv.choose : ℝ) < (M + 2 * u.val : ℕ) := by
        exact_mod_cast (show finish hv.choose < M + 2 * u.val by
          have := hM hv.choose_spec.1
          omega)
      simp only [a, b, dite_eq_right hu, dite_eq_left hv] at hx
      exact hlt.not_ge (hx.1.1.trans hx.2.2)
    · refine iff_of_false (fun ha => hu (edge_covered ha).1) ?_
      rintro ⟨x, hx, _⟩
      have hh : u.val ≠ v.val := fun he => huv (Fin.ext he)
      simp only [a, b, dite_eq_right hu, dite_eq_right hv] at hx
      rcases lt_or_gt_of_ne hh with hh | hh
      · have hlt : ((M + 2 * u.val + 1 : ℕ) : ℝ) < (M + 2 * v.val : ℕ) := by
          exact_mod_cast (show M + 2 * u.val + 1 < M + 2 * v.val by omega)
        exact hlt.not_ge (hx.2.1.trans hx.1.2)
      · have hlt : ((M + 2 * v.val + 1 : ℕ) : ℝ) < (M + 2 * u.val : ℕ) := by
          exact_mod_cast (show M + 2 * v.val + 1 < M + 2 * u.val by omega)
        exact hlt.not_ge (hx.1.1.trans hx.2.2)

private theorem uniform_order {a b c d : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc c d))
    (hne : ¬ ∃ x ∈ Set.Icc a b ∩ Set.Icc c d, f x = g x) :
    (∀ x ∈ Set.Icc a b ∩ Set.Icc c d, f x < g x) ∨
    (∀ x ∈ Set.Icc a b ∩ Set.Icc c d, g x < f x) := by
  classical
  by_cases h : ∀ x ∈ Set.Icc a b ∩ Set.Icc c d, f x < g x
  · exact Or.inl h
  · obtain ⟨y, hy, hge⟩ : ∃ y, ∃ _ : y ∈ Set.Icc a b ∩ Set.Icc c d, g y ≤ f y := by
      simpa only [not_forall, not_lt] using h
    right
    intro x hx
    apply lt_of_not_ge
    intro hle
    have hc : IsPreconnected (Set.Icc a b ∩ Set.Icc c d) := by
      rw [Set.Icc_inter_Icc]
      exact isPreconnected_Icc
    exact hne (hc.intermediate_value₂ hx hy
      (hf.mono Set.inter_subset_left) (hg.mono Set.inter_subset_right) hle hge)

private noncomputable def rank (S : Finset ℝ) (x : ℝ) : ℕ := by
  classical
  exact if h : x ∈ S then ((S.orderIsoOfFin rfl).symm ⟨x, h⟩).val else 0

private theorem rank_bound {S : Finset ℝ} {x : ℝ} (hx : x ∈ S) : rank S x < S.card := by
  classical
  simpa only [rank, dite_eq_left hx] using ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt

private theorem rank_lt {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    rank S x < rank S y ↔ x < y := by
  classical
  simpa only [rank, dite_eq_left hx, dite_eq_left hy, Fin.lt_def, Subtype.mk_lt_mk] using
    (S.orderIsoOfFin rfl).symm.lt_iff_lt (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)

private theorem rank_le {S : Finset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    rank S x ≤ rank S y ↔ x ≤ y := by
  simp only [← not_lt, rank_lt hy hx]

private theorem rank_surj {S : Finset ℝ} {k : ℕ} (hk : k < S.card) :
    ∃ x ∈ S, rank S x = k := by
  classical
  let x := S.orderIsoOfFin rfl ⟨k, hk⟩
  refine ⟨x, x.property, ?_⟩
  rw [rank, dite_eq_left x.property]
  change ((S.orderIsoOfFin rfl).symm x).val = k
  rw [show (S.orderIsoOfFin rfl).symm x = ⟨k, hk⟩ from (S.orderIsoOfFin rfl).symm_apply_apply _]

private theorem framed_length_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem cert_complete {i : IntervalFilamentGraphRecognitionInstance}
    (hw : WellFormed i) (hf : IntervalFilamentGraphRecognitionFeasible i) (B : ℕ)
    (hm : i.2.length ≤ B) (hn : i.1.size ≤ B) :
    ∃ rs, Certificate i.2 rs ∧ (bitEncode rs).length ≤ 1000 * (B + 1) ^ 4 := by
  classical
  obtain ⟨a, b, f, hf, hg⟩ := hf
  let L (e : {e // e ∈ i.2}) : Fin i.1 := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let R (e : {e // e ∈ i.2}) : Fin i.1 := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  have hLR (e : {e // e ∈ i.2}) : L e ≠ R e :=
    fun he => (hw.2 _ e.property).2.2.1 (congrArg Fin.val he)
  have hEdge (e : {e // e ∈ i.2}) : (Graph i).Adj (L e) (R e) :=
    ⟨hLR e, Or.inl e.property⟩
  choose meet hmeet heq using fun e => (hg _ _ (hLR e)).mp (hEdge e)
  let vs := i.2.attach.map L ++ i.2.attach.map R
  have hvs : vs.length = 2 * i.2.length := by simp [vs]; omega
  have hL (e : {e // e ∈ i.2}) : L e ∈ vs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := L) (List.mem_attach _ e))
  have hR (e : {e // e ∈ i.2}) : R e ∈ vs :=
    List.mem_append_right _ (List.mem_map_of_mem (f := R) (List.mem_attach _ e))
  let Xs := vs.map a ++ vs.map b ++ i.2.attach.map meet
  let X := Xs.toFinset
  have hX : X.card ≤ 5 * B := by
    have hc := List.toFinset_card_le Xs
    change X.card ≤ Xs.length at hc
    simp only [Xs, List.length_append, List.length_map, List.length_attach, hvs] at hc
    omega
  have ha {v} (hv : v ∈ vs) : a v ∈ X :=
    List.mem_toFinset.mpr (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (f := a) hv)))
  have hb {v} (hv : v ∈ vs) : b v ∈ X :=
    List.mem_toFinset.mpr (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (f := b) hv)))
  have hxmeet (e : {e // e ∈ i.2}) : meet e ∈ X :=
    List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_map_of_mem (f := meet) (List.mem_attach _ e)))
  let y (v : Fin i.1) (x : ℝ) := max 0 (f v x)
  let Y := insert 0 ((vs.toFinset ×ˢ X).image fun p => y p.1 p.2)
  have hY : Y.card ≤ 1 + 10 * B * B := by
    have hc := (Finset.card_insert_le (0 : ℝ) _).trans
      (Nat.succ_le_succ (Finset.card_image_le (s := vs.toFinset ×ˢ X)
        (f := fun p => y p.1 p.2)))
    have hvc := (List.toFinset_card_le vs).trans (show vs.length ≤ 2 * B by omega)
    rw [Finset.card_product] at hc
    have hmul := Nat.mul_le_mul hvc hX
    change Y.card ≤ _ at hc
    nlinarith only [hc, hmul]
  have hy {v x} (hv : v ∈ vs) (hx : x ∈ X) : y v x ∈ Y :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(v, x), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv, hx⟩, rfl⟩)
  have hy0 : (0 : ℝ) ∈ Y := Finset.mem_insert_self _ _
  have hz : rank Y 0 = 0 := by
    by_contra! hh
    obtain ⟨x, hx, he⟩ := rank_surj (S := Y) (k := 0) (by have := rank_bound hy0; omega)
    have hlt := (rank_lt hx hy0).mp (by omega)
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (lt_irrefl _ hlt)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact (not_lt_of_ge (le_max_left _ _)) hlt
  let sample (v : Fin i.1) (x : ℝ) : ℕ × ℕ := (rank X x, rank Y (y v x))
  let slice (v : Fin i.1) := (X.toList.filter fun x =>
    decide (x ∈ Set.Icc (a v) (b v))).map (sample v)
  let row (v : Fin i.1) : Row := ((v.val, rank X (a v), rank X (b v)), slice v)
  have slice_mem {v x} (hx : x ∈ X) (hv : x ∈ Set.Icc (a v) (b v)) :
      sample v x ∈ (row v).2 := by
    exact List.mem_map_of_mem (List.mem_filter.mpr
      ⟨Finset.mem_toList.mpr hx, decide_eq_true hv⟩)
  have slice_origin {p v} (hp : p ∈ (row v).2) :
      ∃ x ∈ X, x ∈ Set.Icc (a v) (b v) ∧ sample v x = p := by
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hp
    obtain ⟨hx, hI⟩ := List.mem_filter.mp hx
    exact ⟨x, Finset.mem_toList.mp hx, of_decide_eq_true hI, he⟩
  have hheight {v x} (hx : x ∈ Set.Icc (a v) (b v)) : y v x = f v x :=
    max_eq_right ((hf v).2.2.1 x hx)
  have hrow {v} (hv : v ∈ vs) : RowOK (row v) := by
    have hab := (hf v).1
    have hsa := slice_mem (ha hv) (Set.left_mem_Icc.mpr hab.le)
    have hsb := slice_mem (hb hv) (Set.right_mem_Icc.mpr hab.le)
    have hea : sample v (a v) = (start (row v), 0) := by
      simp [sample, start, row, hheight (Set.left_mem_Icc.mpr hab.le), (hf v).2.2.2.1, hz]
    have heb : sample v (b v) = (finish (row v), 0) := by
      simp [sample, finish, row, hheight (Set.right_mem_Icc.mpr hab.le), (hf v).2.2.2.2, hz]
    refine ⟨(rank_lt (ha hv) (hb hv)).mpr hab, hea ▸ hsa, heb ▸ hsb, ?_⟩
    intro p hp
    obtain ⟨x, hx, hIx, rfl⟩ := slice_origin hp
    have hlo := (rank_le (ha hv) hx).mpr hIx.1
    have hhi := (rank_le hx (hb hv)).mpr hIx.2
    refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩
    · intro hlt
      change rank X (a v) < rank X x at hlt
      obtain ⟨z, hzx, hzrank⟩ := rank_surj (S := X) (k := rank X x - 1)
        (by have := rank_bound hx; omega)
      have hzlo := (rank_le (ha hv) hzx).mp (by omega)
      have hzhi := (rank_le hzx (hb hv)).mp (by omega)
      exact ⟨_, slice_mem hzx ⟨hzlo, hzhi⟩, by dsimp [sample]; omega⟩
    · intro q hq he
      obtain ⟨z, hz', _, rfl⟩ := slice_origin hq
      change rank X x = rank X z at he
      have h := le_antisymm ((rank_le hx hz').mp he.le) ((rank_le hz' hx).mp he.ge)
      rw [h]
  have hadj {u v : Fin i.1} (hne : u ≠ v) :
      (Graph i).Adj u v ↔ Joined i.2 u.val v.val := and_iff_right hne
  have hbelow {u v} (hu : u ∈ vs) (hv : v ∈ vs)
      (h : ∀ x ∈ Set.Icc (a u) (b u) ∩ Set.Icc (a v) (b v), f u x < f v x) :
      Below (row u) (row v) := by
    intro p hp q hq he
    obtain ⟨x, hx, huI, rfl⟩ := slice_origin hp
    obtain ⟨z, hz', hvI, rfl⟩ := slice_origin hq
    change rank X x = rank X z at he
    have hzEq := le_antisymm ((rank_le hx hz').mp he.le) ((rank_le hz' hx).mp he.ge)
    subst z
    apply (rank_lt (hy hu hx) (hy hv hx)).mpr
    rw [hheight huI, hheight hvI]
    exact h x ⟨huI, hvI⟩
  let rs := vs.map row
  refine ⟨rs, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    exact ⟨⟨_, List.mem_map_of_mem (hL ⟨e, he⟩), rfl⟩,
      ⟨_, List.mem_map_of_mem (hR ⟨e, he⟩), rfl⟩⟩
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact hrow hv
  · intro r hr s hs hne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    have huv : u ≠ v := fun h => hne (congrArg (fun w => vertex (row w)) h)
    have meeting (e : {e // e ∈ i.2}) : Meets (row (L e)) (row (R e)) := by
      obtain ⟨hl, hr⟩ := hmeet e
      refine ⟨_, slice_mem (hxmeet e) hl, _, slice_mem (hxmeet e) hr, rfl, ?_⟩
      change rank Y (y (L e) (meet e)) = rank Y (y (R e) (meet e))
      rw [hheight hl, hheight hr, heq e]
    constructor
    · rintro (he | he)
      · exact meeting ⟨(u.val, v.val), he⟩
      · obtain ⟨p, hp, q, hq, h₁, h₂⟩ := meeting ⟨(v.val, u.val), he⟩
        exact ⟨q, hq, p, hp, h₁.symm, h₂.symm⟩
    · intro hno
      have hmiss := fun hh => hno ((hadj huv).mp ((hg u v huv).mpr hh))
      rcases uniform_order (hf u).2.1 (hf v).2.1 hmiss with hh | hh
      · exact Or.inl (hbelow hu hv hh)
      · exact Or.inr (hbelow hv hu fun x hx => hh x ⟨hx.2, hx.1⟩)
  · have hbits (v) (hv : v ∈ vs) (p : ℕ × ℕ) (hp : p ∈ (row v).2) :
        (bitEncode p).length ≤ 10 * B * B + 10 * B + 2 := by
      obtain ⟨x, hx, _, rfl⟩ := slice_origin hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have hx' := rank_bound hx
      have hy' := rank_bound (hy hv hx)
      have hs (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
      dsimp [sample]
      have := hs (rank X x)
      have := hs (rank Y (y v x))
      omega
    have hr (r : Row) (hr : r ∈ rs) :
        (bitEncode r).length ≤ 200 * (B + 1) ^ 3 := by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hss := framed_length_le _ _ (hbits v hv)
      have hsl : (slice v).length ≤ 5 * B := by
        have hl := List.length_filter_le (p := fun x => decide (x ∈ Set.Icc (a v) (b v))) X.toList
        simpa [slice] using hl.trans (by simpa using hX)
      have hsm := hss.trans (Nat.mul_le_mul_right _ hsl)
      have hida := (Nat.size_le_size v.isLt.le).trans hn
      have hxa := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := rank X (a v)))).trans
        ((rank_bound (ha hv)).le.trans hX)
      have hxb := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := rank X (b v)))).trans
        ((rank_bound (hb hv)).le.trans hX)
      change (delimit (delimit (bitEncode v.val) ++ (delimit (bitEncode (rank X (a v))) ++
        bitEncode (rank X (b v)))) ++ bitEncode (slice v)).length ≤ _
      change (bitEncode (slice v)).length ≤ _ at hsm
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith only [hsm, hida, hxa, hxb, Nat.zero_le B, Nat.zero_le (B ^ 2)]
    have hlen : rs.length ≤ 2 * B := by simp [rs, hvs]; omega
    have hs := (framed_length_le rs _ hr).trans (Nat.mul_le_mul_right _ hlen)
    exact hs.trans (by nlinarith only [Nat.zero_le B, Nat.zero_le (B ^ 2), Nat.zero_le (B ^ 3)])

/-! ### Checking the certificate on encoded lists -/

open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

/-- A field extraction on encoded values, with its decoding and time guarantees. -/
private structure Field (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  get : α → β
  raw : Bits → Bits
  poly : IsPolyTime raw
  correct : ∀ {s a}, bitDecode s = some a → bitDecode (raw s) = some (get a)

private def Field.input {α : Type} [BitstringEncoding α] : Field α α :=
  ⟨id, id, (polyDecode polyEncode), fun h => h⟩

private def Field.left {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (p : Field α (β × γ)) : Field α β :=
  ⟨fun a => (p.get a).1, fun s => firstFrame (p.raw s), p.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (p.correct h)).1⟩

private def Field.right {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (p : Field α (β × γ)) : Field α γ :=
  ⟨fun a => (p.get a).2, fun s => afterFrame (p.raw s), p.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (p.correct h)).2⟩

private def Field.constant {α : Type} [BitstringEncoding α] (n : ℕ) : Field α ℕ :=
  ⟨fun _ => n, fun _ => bitEncode n, polyConst _, fun _ => bitDecode_bitEncode n⟩

private theorem Field.nat_eq {α : Type} [BitstringEncoding α] (p : Field α ℕ)
    {s : Bits} {a : α} (h : bitDecode s = some a) : decodeNat (p.raw s) = p.get a :=
  Option.some.inj (p.correct h)

private def Field.succ {α : Type} [BitstringEncoding α] (p : Field α ℕ) : Field α ℕ where
  get a := p.get a + 1
  raw s := encodeNat (decodeNat (p.raw s) + 1)
  poly := by
    simpa only [decode_encodeNat] using polyEncodeAdd p.poly (polyConst (encodeNat 1))
  correct h := by
    rw [p.nat_eq h]
    exact bitDecode_bitEncode _

/-- A polynomial-time test of a predicate on the successfully decoded input. -/
private structure Test (α : Type) [BitstringEncoding α] where
  holds : α → Prop
  run : Bits → Bool
  poly : IsPolyTime run
  correct : ∀ {s a}, bitDecode s = some a → (run s = true ↔ holds a)

namespace Test

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private def equal (p q : Field α ℕ) : Test α where
  holds a := p.get a = q.get a
  run s := decide (decodeNat (p.raw s) = decodeNat (q.raw s))
  poly := polyNatEq p.poly q.poly
  correct h := by simp [p.nat_eq h, q.nat_eq h]

private def less (p q : Field α ℕ) : Test α where
  holds a := p.get a < q.get a
  run s := decide (decodeNat (p.raw s) < decodeNat (q.raw s))
  poly := polyNatLt p.poly q.poly
  correct h := by simp [p.nat_eq h, q.nat_eq h]

private def both (p q : Test α) : Test α where
  holds a := p.holds a ∧ q.holds a
  run s := p.run s && q.run s
  poly := combine Bool.and p.poly q.poly
  correct h := by simp [p.correct h, q.correct h]

private def either (p q : Test α) : Test α where
  holds a := p.holds a ∨ q.holds a
  run s := p.run s || q.run s
  poly := combine Bool.or p.poly q.poly
  correct h := by simp [p.correct h, q.correct h]

private def neg (p : Test α) : Test α where
  holds a := ¬ p.holds a
  run s := !p.run s
  poly := polyNotB p.poly
  correct h := by simp [← p.correct h]

private def implies (p q : Test α) : Test α where
  holds a := p.holds a → q.holds a
  run := (either p.neg q).run
  poly := (either p.neg q).poly
  correct h := by
    classical
    rw [(either p.neg q).correct h]
    change (¬ p.holds _ ∨ q.holds _) ↔ (p.holds _ → q.holds _)
    tauto

private def all (xs : Field α (List β)) (p : Test (α × β)) : Test α where
  holds a := ∀ b ∈ xs.get a, p.holds (a, b)
  run s := allF (fun c t => p.run (delimit c ++ t)) s (xs.raw s)
  poly := by
    have hp := (polyPack polyFirstFrame polyAfterFrame).comp p.poly
    exact polyAllF hp (polyDecode polyEncode) xs.poly
  correct := by
    classical
    intro s a hs
    rw [allF_decode (xs.correct hs) (Q := fun b => decide (p.holds (a, b))) (by
      intro t b ht
      have hh := p.correct (s := delimit s ++ t) (a := (a, b)) (by
        simp [bitDecode_prod_eq, undelimit_delimit, hs, ht])
      cases hr : p.run (delimit s ++ t) <;> simp_all)]
    simp [List.all_eq_true]

private def any (xs : Field α (List β)) (p : Test (α × β)) : Test α where
  holds a := ∃ b ∈ xs.get a, p.holds (a, b)
  run := (all xs p.neg).neg.run
  poly := (all xs p.neg).neg.poly
  correct h := by
    classical
    rw [(all xs p.neg).neg.correct h]
    simp [neg, all]

end Test

private def Field.thenField {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (p : Field α β) (q : Field β γ) : Field α γ :=
  ⟨q.get ∘ p.get, q.raw ∘ p.raw, p.poly.comp q.poly, fun h => q.correct (p.correct h)⟩

private def rowTest {α : Type} [BitstringEncoding α] (r : Field α Row) : Test α :=
  let zero := Field.constant 0
  let endTest (endpoint : Field (α × (ℕ × ℕ)) ℕ) :=
    Test.any r.right
      (Test.both (Test.equal Field.input.right.left endpoint)
        (Test.equal Field.input.right.right zero))
  let c : Field (α × (ℕ × ℕ)) α := Field.input.left
  let p : Field (α × (ℕ × ℕ)) (ℕ × ℕ) := Field.input.right
  let rr := c.thenField r
  let a := rr.left.right.left
  let b := rr.left.right.right
  let ss := rr.right
  let px : Field ((α × (ℕ × ℕ)) × (ℕ × ℕ)) ℕ := Field.input.left.right.left
  let py : Field ((α × (ℕ × ℕ)) × (ℕ × ℕ)) ℕ := Field.input.left.right.right
  let qx : Field ((α × (ℕ × ℕ)) × (ℕ × ℕ)) ℕ := Field.input.right.left
  let qy : Field ((α × (ℕ × ℕ)) × (ℕ × ℕ)) ℕ := Field.input.right.right
  let domain := Test.both (Test.less p.left a).neg (Test.less b p.left).neg
  let predecessor := Test.implies (Test.less a p.left) (Test.any ss (Test.equal qx.succ px))
  let consistent := Test.all ss (Test.implies (Test.equal px qx) (Test.equal py qy))
  let valid := Test.all r.right
    (Test.both domain (Test.both predecessor consistent))
  Test.both (Test.less r.left.right.left r.left.right.right)
    (Test.both (endTest a) (Test.both (endTest b) valid))

private theorem rowTest_correct {α : Type} [BitstringEncoding α] (r : Field α Row) (a : α) :
    (rowTest r).holds a ↔ RowOK (r.get a) := by
  simp only [rowTest, RowOK, Test.both, Test.less, Test.any, Test.equal, Test.all, Test.neg,
    Test.implies, Field.input, Field.left, Field.right, Field.succ, Field.constant,
    Field.thenField, Function.comp_apply, id_eq,
    start, finish, not_lt]
  have point (k : ℕ) : (∃ p ∈ (r.get a).2, p.1 = k ∧ p.2 = 0) ↔
      (k, 0) ∈ (r.get a).2 := by
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl, rfl⟩
      exact h
    · exact fun h => ⟨_, h, rfl, rfl⟩
  rw [point, point]

private def joinedTest {α : Type} [BitstringEncoding α]
    (es : Field α (List (ℕ × ℕ))) (u v : Field α ℕ) : Test α :=
  let c : Field (α × (ℕ × ℕ)) α := Field.input.left
  let p : Field (α × (ℕ × ℕ)) (ℕ × ℕ) := Field.input.right
  Test.any es (Test.either
    (Test.both (Test.equal p.left (c.thenField u)) (Test.equal p.right (c.thenField v)))
    (Test.both (Test.equal p.left (c.thenField v)) (Test.equal p.right (c.thenField u))))

private theorem joinedTest_correct {α : Type} [BitstringEncoding α]
    (es : Field α (List (ℕ × ℕ))) (u v : Field α ℕ) (a : α) :
    (joinedTest es u v).holds a ↔ Joined (es.get a) (u.get a) (v.get a) := by
  change (∃ p ∈ es.get a, p.1 = u.get a ∧ p.2 = v.get a ∨
    p.1 = v.get a ∧ p.2 = u.get a) ↔ _
  constructor
  · rintro ⟨⟨x, y⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private def pairTest {α : Type} [BitstringEncoding α]
    (es : Field α (List (ℕ × ℕ))) (r s : Field α Row) : Test α :=
  let c : Field (α × (ℕ × ℕ)) α := Field.input.left
  let p : Field ((α × (ℕ × ℕ)) × (ℕ × ℕ)) (ℕ × ℕ) := Field.input.left.right
  let q : Field ((α × (ℕ × ℕ)) × (ℕ × ℕ)) (ℕ × ℕ) := Field.input.right
  let meet := Test.any r.right (Test.any (c.thenField s.right)
    (Test.both (Test.equal p.left q.left) (Test.equal p.right q.right)))
  let order := fun (r s : Field α Row) => Test.all r.right
    (Test.all (c.thenField s.right)
      (Test.implies (Test.equal p.left q.left) (Test.less p.right q.right)))
  let joined := joinedTest es r.left.left s.left.left
  Test.implies (Test.equal r.left.left s.left.left).neg
    (Test.both (Test.implies joined meet)
      (Test.implies joined.neg (Test.either (order r s) (order s r))))

private theorem pairTest_correct {α : Type} [BitstringEncoding α]
    (es : Field α (List (ℕ × ℕ))) (r s : Field α Row) (a : α) :
    (pairTest es r s).holds a ↔ PairOK (es.get a) (r.get a) (s.get a) := by
  let j := joinedTest es r.left.left s.left.left
  change (vertex (r.get a) ≠ vertex (s.get a) →
    (j.holds a → Meets (r.get a) (s.get a)) ∧
    (¬ j.holds a → Below (r.get a) (s.get a) ∨ Below (s.get a) (r.get a))) ↔ _
  rw [joinedTest_correct, PairOK]
  rfl

private abbrev Input := IntervalFilamentGraphRecognitionInstance × List Row

private def certificateTest : Test Input :=
  let rs : Field Input (List Row) := Field.input.right
  let es : Field Input (List (ℕ × ℕ)) := Field.input.left.right
  let covered := fun (v : Field (Input × (ℕ × ℕ)) ℕ) =>
    Test.any Field.input.left.right (Test.equal Field.input.right.left.left
      (Field.input.left.thenField v))
  Test.both (Test.all es (Test.both (covered Field.input.right.left)
    (covered Field.input.right.right)))
    (Test.both (Test.all rs (rowTest Field.input.right))
      (Test.all rs (Test.all Field.input.left.right
        (pairTest Field.input.left.left.left.right Field.input.left.right Field.input.right))))

private theorem certificateTest_correct {s : Bits} {i : IntervalFilamentGraphRecognitionInstance}
    {rs : List Row} (h : bitDecode s = some (i, rs)) :
    certificateTest.run s = true ↔ Certificate i.2 rs := by
  rw [certificateTest.correct h]
  change ((∀ e ∈ i.2, Covered rs e.1 ∧ Covered rs e.2) ∧
    (∀ r ∈ rs, (rowTest (Field.input.right : Field (Input × Row) Row)).holds ((i, rs), r)) ∧
    ∀ r ∈ rs, ∀ t ∈ rs, (pairTest
      (Field.input.left.left.left.right : Field ((Input × Row) × Row) (List (ℕ × ℕ)))
      Field.input.left.right Field.input.right).holds (((i, rs), r), t)) ↔ _
  simp only [rowTest_correct, pairTest_correct, Field.input, Field.left, Field.right, id_eq]
  rfl

/-! ### The verifier and its certificate bound -/

open GraphColoring.Verification (gcCheck graphColoringDec_iff witnessBound)

private def coloringInput (x : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private theorem coloringInput_decode {x : Bits} {i : IntervalFilamentGraphRecognitionInstance}
    (hx : bitDecode x = some i) : bitDecode (coloringInput x) = some (i.1, i.2, i.1) := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  simp [coloringInput, bitDecode_prod_eq, undelimit_delimit, hn, he]

private def checkedSamples (s : Bits) : Bool :=
  (bitDecode (α := Input) s).isSome && certificateTest.run s

private theorem checkedSamples_iff (x w : Bits) :
    checkedSamples (delimit x ++ w) = true ↔
      ∃ (i : IntervalFilamentGraphRecognitionInstance) (rs : List Row),
        bitDecode x = some i ∧ bitDecode w = some rs ∧ Certificate i.2 rs := by
  have decode := bitDecode_prod_eq (α := IntervalFilamentGraphRecognitionInstance)
    (β := List Row) (delimit x ++ w)
  rw [undelimit_delimit] at decode
  cases hi : bitDecode (α := IntervalFilamentGraphRecognitionInstance) x with
  | none => simp [checkedSamples, decode, hi]
  | some i =>
    cases hr : bitDecode (α := List Row) w with
    | none => simp [checkedSamples, decode, hi, hr]
    | some rs =>
      have hd : bitDecode (delimit x ++ w) = some (i, rs) := by
        simpa [hi, hr] using decode
      simp [checkedSamples, hd, certificateTest_correct hd]

private theorem polyWitnessChecks : IsPolyTime (fun q : Bits × Bits =>
    checkedSamples (delimit q.1 ++ afterFrame q.2) &&
      gcCheck (coloringInput q.1) (firstFrame q.2)) := by
  have pairs := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have coords := polyDecodable_list pairs
  have row := polyDecodable_prod (polyDecodable_prod polyDecodable_nat pairs) coords
  have input : PolyDecodable Input :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat coords) (polyDecodable_list row)
  have geometry : IsPolyTime checkedSamples :=
    combine Bool.and (input id (polyDecode polyEncode)) certificateTest.poly
  have packed : IsPolyTime (fun q : Bits × Bits => delimit q.1 ++ afterFrame q.2) := by
    have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
    apply polyFromRaw (polyPack (polyFirstFrame.comp readBits)
      ((polyAfterFrame.comp readBits).comp polyAfterFrame))
    rintro ⟨x, w⟩
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  have recolor : IsPolyTime coloringInput :=
    polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)
  have colorArgs := ((recolor.map_fst.comp isPolyTime_swap).comp polyFirstFrame.map_fst).comp
    isPolyTime_swap
  exact polyCombinePair (packed.comp geometry)
    (colorArgs.comp GraphColoring.Verification.isPolyTime_gcCheck)

private theorem input_bounds {x : Bits} {i : IntervalFilamentGraphRecognitionInstance}
    (hx : bitDecode x = some i) : i.1.size ≤ x.length + 1 ∧
      (coloringInput x).length ≤ 2 * x.length := by
  obtain ⟨p, t, rfl, hn, -⟩ := decoded_pair_parts hx
  have hsize : i.1.size ≤ p.length + 1 := by
    rw [← (Option.some.inj hn : decodeNat p = i.1), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  simp only [coloringInput, firstFrame_delimit, afterFrame_delimit, List.length_append,
    length_delimit]
  omega

/-- **RECOGNITION OF INTERVAL FILAMENT GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem intervalFilamentGraphRecognition_mem_NP :
    intervalFilamentGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 2000 * (Polynomial.X + Polynomial.C 2) ^ 4, _, polyWitnessChecks,
    fun x => ?_⟩
  cases hx : bitDecode (α := IntervalFilamentGraphRecognitionInstance) x with
  | none => simp [intervalFilamentGraphRecognitionDec, checkedSamples_iff, hx]
  | some i =>
    have hi := coloringInput_decode hx
    simp only [intervalFilamentGraphRecognitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hcert, hrs⟩ := cert_complete hw hf (x.length + 1)
        ((decoded_snd_list_length_le hx).trans (Nat.le_succ _)) (input_bounds hx).1
      have hc : GraphColoring.graphColoringDec (coloringInput x) = true := by
        simp only [GraphColoring.graphColoringDec, hi, decide_eq_true_eq]
        exact ⟨hw, by simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (i.1, i.2, i.1)).colorable_of_fintype⟩
      obtain ⟨w, hwlen, hgc⟩ := (graphColoringDec_iff _).mp hc
      refine ⟨delimit w ++ bitEncode rs, ?_, ?_⟩
      · have hw' : w.length ≤ 15 * (2 * x.length + 1) ^ 2 := by
          rw [GraphColoring.Verification.eval_witnessBound] at hwlen
          exact hwlen.trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by have := (input_bounds hx).2; omega) _))
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        nlinarith only [hrs, hw', Nat.zero_le x.length, Nat.zero_le (x.length ^ 2),
          Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 4)]
      · simp only [afterFrame_delimit, firstFrame_delimit, Bool.and_eq_true, checkedSamples_iff]
        exact ⟨⟨i, rs, hx, bitDecode_bitEncode rs, hcert⟩, hgc⟩
    · rintro ⟨w, -, h⟩
      simp only [Bool.and_eq_true, checkedSamples_iff] at h
      obtain ⟨⟨j, rs, hj, _, hcert⟩, hgc⟩ := h
      have hij := Option.some.inj (hx.symm.trans hj)
      subst j
      cases hs : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [gcCheck, hi, hs] at hgc
      | some cs =>
        have hok : GraphColoring.Verification.ok i.1 i.1 i.2 cs = true := by
          simpa [gcCheck, hi, hs] using hgc
        exact ⟨(GraphColoring.Verification.sound hok).1, cert_sound hcert⟩

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
