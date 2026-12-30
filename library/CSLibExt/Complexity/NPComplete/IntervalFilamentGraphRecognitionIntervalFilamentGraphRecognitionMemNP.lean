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
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
open GraphColoring.Verification (ok complete sound witness_length_le)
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
      dsimp [sample]
      have := size_le_self (rank X x)
      have := size_le_self (rank Y (y v x))
      omega
    have hr (r : Row) (hr : r ∈ rs) :
        (bitEncode r).length ≤ 200 * (B + 1) ^ 3 := by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hss := length_bitEncode_list_le (hbits v hv)
      have hsl : (slice v).length ≤ 5 * B := by
        have hl := List.length_filter_le (p := fun x => decide (x ∈ Set.Icc (a v) (b v))) X.toList
        simpa [slice] using hl.trans (by simpa using hX)
      have hsm := hss.trans (Nat.mul_le_mul_right _ hsl)
      have hida := (Nat.size_le_size v.isLt.le).trans hn
      have hxa := (size_le_self _).trans ((rank_bound (ha hv)).le.trans hX)
      have hxb := (size_le_self _).trans ((rank_bound (hb hv)).le.trans hX)
      change (bitEncode (slice v)).length ≤ _ at hsm
      simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      nlinarith only [hsm, hida, hxa, hxb, Nat.zero_le B, Nat.zero_le (B ^ 2)]
    have hlen : rs.length ≤ 2 * B := by simp [rs, hvs]; omega
    have hs := (length_bitEncode_list_le hr).trans (Nat.mul_le_mul_right _ hlen)
    exact hs.trans (by nlinarith only [Nat.zero_le B, Nat.zero_le (B ^ 2), Nat.zero_le (B ^ 3)])

/-! ### Checking the certificate on encoded lists -/

section

variable {α : Type} [BitstringEncoding α]

private theorem rowTest {r : α → Row} (hr : Decoded.Readable r) :
    Checks (fun x => RowOK (r x)) := by
  have ha := hr.fst.snd.fst
  have hb := hr.fst.snd.snd
  unfold RowOK start finish
  apply Checks.and (Checks.lt ha hb)
  apply Checks.and (Checks.edge hr.snd ha (Reads.const 0))
  apply Checks.and (Checks.edge hr.snd hb (Reads.const 0))
  apply Decoded.Test.all hr.snd
  have p : Decoded.Readable (fun z : α × (ℕ × ℕ) => z.2) := Decoded.Readable.input.snd
  have q : Decoded.Readable (fun z : (α × (ℕ × ℕ)) × (ℕ × ℕ) => z.2) :=
    Decoded.Readable.input.snd
  apply Decoded.Test.and ((Decoded.Test.le ha.lift p.fst).and (Decoded.Test.le p.fst hb.lift))
  apply Decoded.Test.and
  · apply Decoded.Test.imp (Decoded.Test.lt ha.lift p.fst)
    apply Decoded.Test.ex hr.snd.lift
    exact Decoded.Test.eq (q.fst.add (.const 1)) p.fst.lift
  · apply Decoded.Test.all hr.snd.lift
    exact (Decoded.Test.eq p.fst.lift q.fst).imp (Decoded.Test.eq p.snd.lift q.snd)

private theorem pairTest {es : α → List (ℕ × ℕ)} {r s : α → Row}
    (he : Reads es) (hr : Reads r) (hs : Reads s) :
    Checks (fun x => PairOK (es x) (r x) (s x)) := by
  have joined := (Checks.edge he hr.fst.fst hs.fst.fst).or (Checks.edge he hs.fst.fst hr.fst.fst)
  have below {u v : α → Row} (hu : Reads u) (hv : Reads v) :
      Checks (fun x => Below (u x) (v x)) := by
    unfold Below
    apply Checks.all hu.snd
    apply Checks.all hv.snd.lift
    exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).imp
      (Checks.lt Reads.self.fst.snd.snd Reads.self.snd.snd)
  unfold PairOK
  apply Checks.imp (Checks.eq hr.fst.fst hs.fst.fst).not
  apply Checks.and
  · apply Checks.imp joined
    unfold Meets
    apply Checks.any hr.snd
    apply Checks.any hs.snd.lift
    exact (Checks.eq Reads.self.fst.snd.fst Reads.self.snd.fst).and
      (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd)
  · exact joined.not.imp ((below hr hs).or (below hs hr))

private theorem certificateTest {es : α → List (ℕ × ℕ)} {rs : α → List Row}
    (he : Reads es) (hr : Reads rs) : Checks (fun x => Certificate (es x) (rs x)) := by
  unfold Certificate Covered vertex
  apply Checks.and
  · apply Checks.all he
    exact (Checks.any hr.lift (Checks.eq Reads.self.snd.fst.fst Reads.self.fst.snd.fst)).and
      (Checks.any hr.lift (Checks.eq Reads.self.snd.fst.fst Reads.self.fst.snd.snd))
  apply Checks.and
  · apply Checks.all hr
    exact rowTest Decoded.Readable.input.snd
  · apply Checks.all hr
    apply Checks.all hr.lift
    exact pairTest he.lift.lift Reads.self.fst.snd Reads.self.snd

end

/-- **RECOGNITION OF INTERVAL FILAMENT GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem intervalFilamentGraphRecognition_mem_NP :
    intervalFilamentGraphRecognitionDec ∈ Cslib.Complexity.NP := by
  classical
  have pairs := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have coords := polyDecodable_list pairs
  have row : PolyDecodable Row :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat pairs) coords
  have hi := polyDecodable_prod polyDecodable_nat coords
  have hc := polyDecodable_prod coords (polyDecodable_list row)
  let bound (m : Polynomial ℕ) := Decoded.pairSize (m * (6 * (2 * m) + 3)) (1000 * (m + 1 + 1) ^ 4)
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ IntervalFilamentGraphRecognitionFeasible i)
    (check := fun i c => ok i.1 i.1 i.2 c.1 = true ∧ Certificate i.2 c.2)
    hi hc (bound Polynomial.X)
    (fun x => ?_) ?_ (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := IntervalFilamentGraphRecognitionInstance) x <;>
      simp [intervalFilamentGraphRecognitionDec, hx]
  · exact (Checks.colour Reads.self.fst.fst Reads.self.fst.snd Reads.self.snd.fst).and
      (certificateTest Reads.self.fst.snd Reads.self.snd.snd)
  · exact ⟨(sound h.1).1, cert_sound h.2⟩
  · have hm := decoded_snd_list_length_le hx
    have hn : i.1.size ≤ x.length + 1 := by
      rw [← (Option.some.inj (decode_pair_fields hx).1 : decodeNat (firstFrame x) = i.1),
        ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by
        have := length_frames x; omega)
    obtain ⟨rs, hcert, hrs⟩ := cert_complete hg.1 hg.2 (x.length + 1)
      (hm.trans (Nat.le_succ _)) hn
    have identityColoring : GraphColoring.GraphColoringFeasible (i.1, i.2, i.1) :=
      ⟨SimpleGraph.Coloring.mk id (fun h => h.1)⟩
    obtain ⟨cs, hcheck, hc, hb⟩ := complete (n := i.1) (es := i.2) hg.1 identityColoring
    refine ⟨(cs, rs), ⟨hcheck, hcert⟩, ?_⟩
    have hcs := witness_length_le cs (2 * i.2.length) hb
    rw [hc] at hcs
    apply (Decoded.pair_bound hcs hrs).trans
    simp only [bound, Decoded.pairSize, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.IntervalFilamentGraphRecognition
