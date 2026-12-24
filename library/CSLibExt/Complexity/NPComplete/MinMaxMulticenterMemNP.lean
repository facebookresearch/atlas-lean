/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenterDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD

/-!
# MIN-MAX MULTICENTER belongs to NP

The certificate lists centres with rational offsets from the two endpoints, and records
of walks to those endpoints. A record gives the starting vertex, destination and upper bounds
on total length and number of hops. Edge lengths and vertex weights may be zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumSpanningTreeDeletingKEdges (Reads Tests Edge Bits pack_ok)
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)

private abbrev Inst := MinMaxMulticenterInstance
private abbrev Point (i : Inst) := Fin i.1 × Fin i.1 × ℝ
-- Endpoints, common denominator, and the two numerators.
private abbrev Site := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Route := ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List Site × List Route

private def Joins (e : Edge) (a b : ℕ) : Prop :=
  (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a)

private def Valid (i : Inst) (c : Site) : Prop :=
  c.1 < i.1 ∧ c.2.1 < i.1 ∧ 0 < c.2.2.1 ∧
    ((c.1 = c.2.1 ∧ c.2.2.2.1 + c.2.2.2.2 = 0) ∨
      ∃ e ∈ i.2.1, Joins e c.1 c.2.1 ∧ c.2.2.2.1 + c.2.2.2.2 = e.2.2 * c.2.2.1)

private def Step (i : Inst) (R : List Route) (r : Route) : Prop :=
  r.1 = r.2.1 ∨ ∃ s ∈ R, s.2.1 = r.2.1 ∧ s.2.2.2 < r.2.2.2 ∧
    ∃ e ∈ i.2.1, Joins e r.1 s.1 ∧ e.2.2 + s.2.2.1 = r.2.2.1

private def Within (i : Inst) (x k d u : ℕ) : Prop :=
  i.2.2.1.getD x 0 * i.2.2.2.2.2 * (k * d + u) ≤ i.2.2.2.2.1 * d

private def Serves (i : Inst) (x : ℕ) (r : Route) (c : Site) : Prop :=
  r.1 = x ∧ ((r.2.1 = c.1 ∧ Within i x r.2.2.1 c.2.2.1 c.2.2.2.1) ∨
    (r.2.1 = c.2.1 ∧ Within i x r.2.2.1 c.2.2.1 c.2.2.2.2))

private def RowOK (i : Inst) (z : Cert) (r : Route) : Prop :=
  Step i z.2 r ∧ (r.1 + 1 = i.1 ∨ ∃ s ∈ z.2, r.1 + 1 = s.1) ∧
    ∃ s ∈ z.2, ∃ c ∈ z.1, Serves i r.1 s c

private def Check (i : Inst) (z : Cert) : Prop :=
  WellFormed i ∧ z.1.length ≤ i.2.2.2.1 ∧ (∀ c ∈ z.1, Valid i c) ∧
    (∃ r ∈ z.2, r.1 = 0) ∧ ∀ r ∈ z.2, RowOK i z r

/-! ### Reading the weighted graph -/

private theorem edge_spec {i : Inst} (hw : WellFormed i) (a b : Fin i.1) (k : ℕ) :
    (∃ e ∈ i.2.1, Joins e a b ∧ e.2.2 = k) ↔
      (Graph i).Adj a b ∧ edgeLength i s(a, b) = k := by
  let key (e : Edge) := (e.1, e.2.1)
  have adj : (Graph i).Adj a b ↔ ∃ e ∈ i.2.1, Joins e a b := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      List.mem_map, Prod.mk.injEq, Joins]
    constructor
    · rintro ⟨-, (⟨e, he, h⟩ | ⟨e, he, h⟩)⟩
      · exact ⟨e, he, Or.inl h⟩
      · exact ⟨e, he, Or.inr h⟩
    · rintro ⟨e, he, h⟩
      have hn := (hw.1.2 e he).2.2.1
      rw [Fin.ext_iff.ne]
      rcases h with h | h
      · exact ⟨by omega, Or.inl ⟨e, he, h⟩⟩
      · exact ⟨by omega, Or.inr ⟨e, he, h⟩⟩
  have cost (e : Edge) (he : e ∈ i.2.1) (hj : Joins e a b) : edgeLength i s(a, b) = e.2.2 := by
    let f (g : Edge) := decide (Sym2.map Fin.val s(a, b) = s(g.1, g.2.1))
    have hf (g : Edge) : f g = true ↔ Joins g a b := by
      change decide (s(a.val, b.val) = s(g.1, g.2.1)) = true ↔ _
      rw [decide_eq_true_eq, eq_comm, Sym2.eq_iff]
      rfl
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨e, he, (hf e).mpr hj⟩)
    have hm := List.mem_of_find?_eq_some hg
    have hg' : g = e := by
      have hfg := List.find?_some hg
      have hfe := (hf e).mpr hj
      simp only [f, decide_eq_true_eq] at hfg hfe
      have same : s(g.1, g.2.1) = s(e.1, e.2.1) := hfg.symm.trans hfe
      rcases Sym2.eq_iff.mp same with h | h
      · have hd : (i.2.1.map key).Nodup := hw.1.1
        exact List.inj_on_of_nodup_map hd hm he (Prod.ext h.1 h.2)
      · exact ((hw.1.2 e he).2.2.2 (List.mem_map.mpr ⟨g, hm, Prod.ext h.1 h.2⟩)).elim
    change ((i.2.1.find? f).map _).getD 0 = _
    rw [hg, hg']
    rfl
  rw [adj]
  constructor
  · rintro ⟨e, he, hj, rfl⟩
    exact ⟨⟨e, he, hj⟩, cost e he hj⟩
  · rintro ⟨⟨e, he, hj⟩, rfl⟩
    exact ⟨e, he, hj, (cost e he hj).symm⟩

private theorem self_length {i : Inst} (hw : WellFormed i) (a : Fin i.1) :
    edgeLength i s(a, a) = 0 := by
  unfold edgeLength
  rw [List.find?_eq_none.mpr]
  · rfl
  intro e he h
  have hn := (hw.1.2 e he).2.2.1
  change decide (s(a.val, a.val) = s(e.1, e.2.1)) = true at h
  rw [decide_eq_true_eq, Sym2.eq_iff] at h
  omega

private theorem within_iff {i : Inst} (hw : WellFormed i) (v : Fin i.1) (k d u : ℕ)
    (hd : 0 < d) : Within i v k d u ↔
      (weight i v : ℝ) * (k + (u : ℝ) / d) ≤ (i.2.2.2.2.1 : ℝ) / i.2.2.2.2.2 := by
  have hq : (0 : ℝ) < i.2.2.2.2.2 := by exact_mod_cast hw.2.2.2.2.2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Within weight
  rw [le_div_iff₀ hq, mul_right_comm (↑_ : ℝ), ← mul_le_mul_iff_left₀ hd',
    mul_assoc _ (_ + _) _, add_mul, div_mul_cancel₀ _ hd'.ne']
  norm_cast

/-! ### Soundness -/

private theorem route_sound {i : Inst} (hw : WellFormed i) {R : List Route}
    (h : ∀ r ∈ R, Step i R r) {r : Route} (hr : r ∈ R) {a b : Fin i.1}
    (ha : r.1 = a) (hb : r.2.1 = b) : ∃ W : (Graph i).Walk a b, walkLength i W ≤ r.2.2.1 := by
  induction r using WellFounded.induction (measure (fun t : Route => t.2.2.2)).wf
      generalizing a with
  | h r ih =>
    rcases h r hr with he | ⟨s, hs, hsb, hlt, e, he, hj, hk⟩
    · obtain rfl : a = b := Fin.ext (ha.symm.trans (he.trans hb))
      exact ⟨.nil, Nat.zero_le _⟩
    have hs' : s.1 < i.1 := by
      obtain ⟨h₁, h₂, -⟩ := hw.1.2 e he
      rcases hj with h' | h' <;> omega
    let u : Fin i.1 := ⟨s.1, hs'⟩
    obtain ⟨W, hW⟩ := ih s hlt hs (a := u) rfl (hsb.trans hb)
    obtain ⟨hadj, hlen⟩ := (edge_spec hw a u e.2.2).mp ⟨e, he, ha ▸ hj, rfl⟩
    refine ⟨W.cons hadj, ?_⟩
    change edgeLength i s(a, u) + walkLength i W ≤ _
    rw [hlen, ← hk]
    exact Nat.add_le_add_left hW _

private theorem site_sound {i : Inst} (hw : WellFormed i) (c : Site) (hc : Valid i c) :
    ∃ p : Point i, OnGraph i p ∧ p.1.val = c.1 ∧ p.2.1.val = c.2.1 ∧
      p.2.2 = (c.2.2.2.1 : ℝ) / c.2.2.1 ∧
      (edgeLength i s(p.1, p.2.1) : ℝ) - p.2.2 = (c.2.2.2.2 : ℝ) / c.2.2.1 := by
  obtain ⟨a, b, d, u, v⟩ := c
  obtain ⟨ha, hb, hd, h⟩ := hc
  let x : Fin i.1 := ⟨a, ha⟩
  let y : Fin i.1 := ⟨b, hb⟩
  dsimp only at ha hb hd h
  have hxy : (x = y ∧ u = 0) ∨ (Graph i).Adj x y := by
    rcases h with ⟨he, hz⟩ | ⟨e, he, hj, -⟩
    · exact Or.inl ⟨Fin.ext he, by omega⟩
    · exact Or.inr ((edge_spec hw x y e.2.2).mp ⟨e, he, hj, rfl⟩).1
  have hsum : u + v = edgeLength i s(x, y) * d := by
    rcases h with ⟨he, hz⟩ | ⟨e, he, hj, hk⟩
    · rw [show x = y from Fin.ext he, self_length hw, zero_mul, hz]
    · rw [((edge_spec hw x y e.2.2).mp ⟨e, he, hj, rfl⟩).2, hk]
  have eq : (u : ℝ) / d + (v : ℝ) / d = edgeLength i s(x, y) := by
    rw [← add_div, div_eq_iff (by positivity : (d : ℝ) ≠ 0)]
    exact_mod_cast hsum
  refine ⟨(x, y, (u : ℝ) / d), ?_, rfl, rfl, rfl, sub_eq_of_eq_add' eq.symm⟩
  rcases hxy with ⟨he, hu⟩ | hadj
  · exact Or.inl ⟨he, by simp [hu]⟩
  · exact Or.inr ⟨hadj, by positivity, (le_add_of_nonneg_right (by positivity)).trans_eq eq⟩

private theorem sound {i : Inst} {z : Cert} (h : Check i z) :
    WellFormed i ∧ MinMaxMulticenterFeasible i := by
  classical
  obtain ⟨hw, hk, hc, hzero, hr⟩ := h
  have hn : 0 < i.1 := hw.2.2.1.trans_le hw.2.2.2.1
  let : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  choose! point hp using fun c (hm : c ∈ z.1) => site_sound hw c (hc c hm)
  refine ⟨hw, z.1.toFinset.image point,
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans hk), ?_, ?_⟩
  · intro p hmem
    obtain ⟨c, hm, rfl⟩ := Finset.mem_image.mp hmem
    exact (hp c (List.mem_toFinset.mp hm)).1
  have seen (v : ℕ) (hv : v < i.1) : ∃ r ∈ z.2, r.1 = v := by
    induction v with
    | zero => exact hzero
    | succ v ih =>
      obtain ⟨r, hm, he⟩ := ih (by omega)
      obtain ⟨s, hs, hs'⟩ := (hr r hm).2.1.resolve_left (by omega)
      exact ⟨s, hs, by omega⟩
  intro v
  obtain ⟨r, hm, hrv⟩ := seen v v.isLt
  obtain ⟨s, hs, c, hc', hserve⟩ := (hr r hm).2.2
  rw [hrv] at hserve
  obtain ⟨hsv, hside⟩ := hserve
  obtain ⟨-, ha, hb, hu, ht⟩ := hp c hc'
  have reach {b : Fin i.1} (e : s.2.1 = b.val) :=
    route_sound hw (R := z.2) (fun t h => (hr t h).1) hs hsv e
  have hd := (hc c hc').2.2.1
  refine ⟨point c, Finset.mem_image_of_mem point (List.mem_toFinset.mpr hc'), ?_⟩
  rcases hside with ⟨he, hw'⟩ | ⟨he, hw'⟩
  · obtain ⟨W, hW⟩ := reach (he.trans ha.symm)
    refine ⟨_, Or.inl ⟨W, ?_⟩, (within_iff hw v _ _ _ hd).mp hw'⟩
    rw [hu]
    exact add_le_add_left (by exact_mod_cast hW) _
  · obtain ⟨W, hW⟩ := reach (he.trans hb.symm)
    refine ⟨_, Or.inr ⟨W, ?_⟩, (within_iff hw v _ _ _ hd).mp hw'⟩
    rw [ht]
    exact add_le_add_left (by exact_mod_cast hW) _

/-! ### Short rational offsets -/

-- Among the upward roundings to the available grids, take the smallest. It preserves
-- every upper bound whose slope belongs to the set, including an integral endpoint.
private theorem round_up (S : Finset ℕ) (h1 : 1 ∈ S) (t : ℝ) (ht : 0 ≤ t) :
    ∃ d ∈ S, 0 < d ∧ ∃ u : ℕ, t ≤ (u : ℝ) / d ∧
      ∀ a ∈ S, ∀ k p : ℕ, (a : ℝ) * (k + t) ≤ p → (a : ℝ) * (k + (u : ℝ) / d) ≤ p := by
  classical
  let f (d : ℕ) := (⌈t * d⌉₊ : ℝ) / d
  obtain ⟨d, hd, hmin⟩ := (S.filter (0 < ·)).exists_min_image f
    ⟨1, Finset.mem_filter.mpr ⟨h1, by decide⟩⟩
  obtain ⟨hdS, hpos⟩ := Finset.mem_filter.mp hd
  refine ⟨d, hdS, hpos, ⌈t * d⌉₊, (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _), ?_⟩
  intro a ha k p hb
  by_cases hz : a = 0
  · simp [hz]
  have hpos' : 0 < a := Nat.pos_of_ne_zero hz
  have hm := hmin a (Finset.mem_filter.mpr ⟨ha, hpos'⟩)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hm (k : ℝ)) (Nat.cast_nonneg a)).trans ?_
  have hc : ⌈t * a⌉₊ + a * k ≤ p := by
    rw [← Nat.ceil_add_natCast (by positivity : 0 ≤ t * (a : ℝ)), Nat.ceil_le, Nat.cast_mul]
    linarith
  unfold f
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (a : ℝ) ≠ 0), add_comm]
  exact_mod_cast hc

private structure Bounds (i : Inst) (m : ℕ) : Prop where
  pos : 0 < m
  count : i.1 ≤ m
  length : ∀ s, edgeLength i s < 2 ^ m
  slope : ∀ v, weight i v * i.2.2.2.2.2 < 2 ^ (m + m)

private theorem bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i) :
    Bounds i (x.length + 1) := by
  let m := x.length + 1
  have small {α : Type} [BitstringEncoding α] (f : α → ℕ)
      (hf : ∀ b a, bitDecode b = some a → (f a).size ≤ b.length + 1)
      {xs : List α} {y : Bits} (hy : bitDecode y = some xs) (hl : y.length ≤ x.length)
      (a : α) (ha : a ∈ xs) : f a < 2 ^ m := by
    have h := sum_le_of_decode (fun a => (f a).size - 1) (fun b t hb => by
      have := hf b t hb
      omega) hy
    have := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (f a).size - 1) ha)).trans h
    rw [← Nat.size_le]
    unfold m
    omega
  obtain ⟨_, y, hxy, -, hy⟩ := decoded_pair_parts hx
  obtain ⟨e, z, hyz, he, hz⟩ := decoded_pair_parts hy
  obtain ⟨w, t, hzt, hw', ht⟩ := decoded_pair_parts hz
  have hl : e.length ≤ x.length ∧ w.length ≤ x.length ∧ t.length ≤ x.length := by
    rw [hxy, hyz, hzt]
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨Nat.succ_pos _, hw.2.1 ▸ (decoded_list_length_le hw').trans (hl.2.1.trans
    (Nat.le_succ _)), ?_, ?_⟩
  · intro s
    unfold edgeLength
    cases h : i.2.1.find? (fun g => s.map Fin.val = s(g.1, g.2.1)) with
    | none => exact pow_pos (by decide) _
    | some a =>
      refine small (fun g : Edge => g.2.2) ?_ he hl.1 a (List.mem_of_find?_eq_some h)
      intro b g hb
      rw [← Option.some.inj (decode_pair_fields (decode_pair_fields hb).2).2]
      exact (size_decodeNat_le _).trans (Nat.succ_le_succ
        ((length_afterFrame_le _).trans (length_afterFrame_le b)))
  · intro v
    have hv : v.val < i.2.2.1.length := hw.2.1.symm ▸ v.isLt
    have hwv : weight i v < 2 ^ m := by
      rw [weight, List.getD_eq_getElem _ _ hv]
      exact small id (fun b a ha => by rw [← Option.some.inj ha]; exact size_decodeNat_le b)
        hw' hl.2.1 _ (List.getElem_mem _)
    have hq : i.2.2.2.2.2 < 2 ^ m := by
      rw [← Nat.size_le, ← Option.some.inj (decode_pair_fields (decode_pair_fields ht).2).2]
      exact (size_decodeNat_le _).trans (Nat.succ_le_succ
        ((length_afterFrame_le _).trans ((length_afterFrame_le t).trans hl.2.2)))
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt hwv.le hq (by positivity)

private def row {i : Inst} {a b : Fin i.1} (W : (Graph i).Walk a b) : Route :=
  (a.val, b.val, walkLength i W, W.length)

private theorem short_site {i : Inst} {m : ℕ} (hw : WellFormed i) (hb : Bounds i m)
    (p : Point i) (hp : OnGraph i p) :
    ∃ c : Site, Valid i c ∧ (bitEncode c).length ≤ 17 * m + 4 ∧
      ∀ v : Fin i.1, ∀ r : ℝ, DistLE i v p r →
        (weight i v : ℝ) * r ≤ (i.2.2.2.2.1 : ℝ) / i.2.2.2.2.2 →
        ∃ a : Fin i.1, ∃ W : (Graph i).Walk v a, W.length < i.1 ∧ Serves i v (row W) c := by
  classical
  obtain ⟨a, b, t⟩ := p
  let L := edgeLength i s(a, b)
  have ht : 0 ≤ t ∧ t ≤ L := by
    rcases hp with ⟨-, h⟩ | h
    · change t = 0 at h
      simp [h]
    · exact h.2
  let slope (x : Fin i.1) := weight i x * i.2.2.2.2.2
  let S := insert 1 (Finset.univ.image slope)
  obtain ⟨d, hds, hd, u, hu, hround⟩ := round_up S (Finset.mem_insert_self ..) t ht.1
  have hl : (u : ℝ) / d ≤ L := by
    simpa using hround 1 (Finset.mem_insert_self ..) 0 L (by simpa using ht.2)
  have hle : u ≤ L * d := by exact_mod_cast (div_le_iff₀ (by positivity)).mp hl
  let w := L * d - u
  have heq : u + w = L * d := Nat.add_sub_of_le hle
  have hw' : (w : ℝ) / d = (L : ℝ) - (u : ℝ) / d := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_div, div_eq_iff (by positivity : (d : ℝ) ≠ 0), add_comm]
    exact_mod_cast heq
  refine ⟨(a.val, b.val, d, u, w), ⟨a.isLt, b.isLt, hd, ?_⟩, ?_, ?_⟩
  · rcases hp with ⟨hab, -⟩ | ⟨hadj, -⟩
    · change a = b at hab
      left
      exact ⟨congrArg Fin.val hab, heq.trans (by simp [L, hab, self_length hw])⟩
    · obtain ⟨e, he, hj, hlen⟩ := (edge_spec hw a b L).mpr ⟨hadj, rfl⟩
      exact Or.inr ⟨e, he, hj, by rw [hlen]; exact heq⟩
  · have hd' : d < 2 ^ (m + m) := by
      rcases Finset.mem_insert.mp hds with h | h
      · rw [h]
        exact one_lt_pow₀ (by decide) (by have := hb.pos; omega)
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h
        exact hb.slope v
    have hs : (L * d).size ≤ m + (m + m) := by
      rw [Nat.size_le, pow_add]
      exact Nat.mul_lt_mul_of_le_of_lt (hb.length _).le hd' (by positivity)
    have ha := Nat.size_le.mpr ((a.isLt.trans_le hb.count).trans Nat.lt_two_pow_self)
    have hb' := Nat.size_le.mpr ((b.isLt.trans_le hb.count).trans Nat.lt_two_pow_self)
    have hd'' := Nat.size_le.mpr hd'
    have hu' := (Nat.size_le_size hle).trans hs
    have hw'' := (Nat.size_le_size (show w ≤ L * d by omega)).trans hs
    change (delimit (bitEncode a.val) ++ (delimit (bitEncode b.val) ++
      (delimit (bitEncode d) ++ (delimit (bitEncode u) ++ bitEncode w)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  · intro v r hdist hvr
    have short {y : Fin i.1} (W : (Graph i).Walk v y) : W.bypass.length < i.1 ∧
        (walkLength i W.bypass : ℝ) ≤ walkLength i W := by
      refine ⟨by simpa using W.bypass_isPath.length_lt, ?_⟩
      exact_mod_cast (W.edges_bypass_sublist_edges.map (edgeLength i)).sum_le_sum
        (fun _ _ => Nat.zero_le _)
    rcases hdist with ⟨W, hW⟩ | ⟨W, hW⟩
    · obtain ⟨hn, hshort⟩ := short W
      refine ⟨a, W.bypass, hn, rfl, Or.inl ⟨rfl, (within_iff hw v _ d u hd).mpr ?_⟩⟩
      have hq : (0 : ℝ) < i.2.2.2.2.2 := by exact_mod_cast hw.2.2.2.2.2
      have scale (y : ℝ) : (weight i v : ℝ) * y ≤ (i.2.2.2.2.1 : ℝ) / i.2.2.2.2.2 ↔
          (slope v : ℝ) * y ≤ i.2.2.2.2.1 := by
        rw [le_div_iff₀ hq, mul_right_comm, show slope v = _ from rfl, Nat.cast_mul]
      rw [scale]
      apply hround _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem slope (Finset.mem_univ v)))
      exact (scale _).mp ((mul_le_mul_of_nonneg_left
        ((add_le_add_left hshort t).trans hW) (Nat.cast_nonneg _)).trans hvr)
    · obtain ⟨hn, hshort⟩ := short W
      refine ⟨b, W.bypass, hn, rfl, Or.inr ⟨rfl, (within_iff hw v _ d w hd).mpr ?_⟩⟩
      rw [hw']
      exact (mul_le_mul_of_nonneg_left ((add_le_add hshort (sub_le_sub_left hu _)).trans hW)
        (Nat.cast_nonneg _)).trans hvr

/-! ### Walk records and the certificate size -/

private theorem row_bound {i : Inst} {m : ℕ} (hb : Bounds i m) {a b : Fin i.1}
    (W : (Graph i).Walk a b) (hn : W.length < i.1) :
    (bitEncode (row W)).length ≤ 9 * m + 3 := by
  have hk : (walkLength i W).size ≤ m + m := by
    have h := (W.edges.map (edgeLength i)).sum_le_length_nsmul (2 ^ m) (by
      intro x hx
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      exact (hb.length s).le)
    rw [List.length_map, SimpleGraph.Walk.length_edges, smul_eq_mul] at h
    rw [Nat.size_le, pow_add]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right
      ((hn.trans_le hb.count).trans Nat.lt_two_pow_self) (by positivity))
  have ha := Nat.size_le.mpr ((a.isLt.trans_le hb.count).trans Nat.lt_two_pow_self)
  have hb' := Nat.size_le.mpr ((b.isLt.trans_le hb.count).trans Nat.lt_two_pow_self)
  have hh := Nat.size_le.mpr ((hn.trans_le hb.count).trans Nat.lt_two_pow_self)
  change (delimit (bitEncode a.val) ++ (delimit (bitEncode b.val) ++
    (delimit (bitEncode (walkLength i W)) ++ bitEncode W.length))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

-- The suffix records stay valid in any table containing them.
private theorem suffixes {i : Inst} {m : ℕ} (hw : WellFormed i) (hb : Bounds i m)
    {a b : Fin i.1} (W : (Graph i).Walk a b) (hn : W.length < i.1) :
    ∃ T : List Route, row W ∈ T ∧ T.length = W.length + 1 ∧
      ∀ r ∈ T, r.1 < i.1 ∧ (bitEncode r).length ≤ 9 * m + 3 ∧
        ∀ R, T ⊆ R → Step i R r := by
  induction W with
  | nil =>
    refine ⟨[row .nil], List.mem_cons_self, rfl, ?_⟩
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨Fin.isLt _, row_bound hb .nil hn, fun _ _ => Or.inl rfl⟩
  | @cons x y z h W ih =>
    obtain ⟨T, hm, hl, hT⟩ := ih (by simp only [SimpleGraph.Walk.length_cons] at hn; omega)
    refine ⟨row (W.cons h) :: T, List.mem_cons_self, by simp [hl], ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨x.isLt, row_bound hb _ hn, fun R hR => Or.inr ⟨row W,
        hR (List.mem_cons_of_mem _ hm), rfl, Nat.lt_succ_self _, ?_⟩⟩
      obtain ⟨e, he, hj, hk⟩ := (edge_spec hw x y _).mpr ⟨h, rfl⟩
      exact ⟨e, he, hj, congrArg (· + walkLength i W) hk⟩
    · obtain ⟨hu, hs, hstep⟩ := hT r hr
      exact ⟨hu, hs, fun R hR => hstep R fun _ hm' => hR (List.mem_cons_of_mem _ hm')⟩

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MinMaxMulticenterFeasible i) :
    ∃ z, Check i z ∧ (bitEncode z).length ≤ 120 * (x.length + 1) ^ 3 := by
  classical
  let m := x.length + 1
  have hb : Bounds i m := bounds hx hw
  obtain ⟨P, hk, hp, cover⟩ := hf
  choose! site hvalid hsize hserves using fun p (h : p ∈ P) => short_site hw hb p (hp p h)
  let C := P.toList.map site
  have hC : C.length ≤ i.2.2.2.1 := by simpa [C] using hk
  have routes (v : Fin i.1) : ∃ T : List Route, T.length ≤ i.1 ∧
      (∃ s ∈ T, ∃ c ∈ C, Serves i v s c) ∧ ∀ r ∈ T, r.1 < i.1 ∧
        (bitEncode r).length ≤ 9 * m + 3 ∧ ∀ R, T ⊆ R → Step i R r := by
    obtain ⟨p, h, r, hdist, hr⟩ := cover v
    obtain ⟨y, W, hn, hs⟩ := hserves p h v r hdist hr
    obtain ⟨T, hm, hl, hT⟩ := suffixes hw hb W hn
    exact ⟨T, by omega, ⟨row W, hm, site p, List.mem_map_of_mem (Finset.mem_toList.mpr h), hs⟩, hT⟩
  choose T ht hs hstep using routes
  let R := (List.finRange i.1).flatMap T
  have sub (v : Fin i.1) : T v ⊆ R := fun _ h =>
    List.mem_flatMap.mpr ⟨v, List.mem_finRange _, h⟩
  have seen (v : Fin i.1) : ∃ r ∈ R, r.1 = v.val := by
    obtain ⟨r, h, _, _, hr⟩ := hs v
    exact ⟨r, sub v h, hr.1⟩
  refine ⟨(C, R), ⟨hw, hC, ?_, seen ⟨0, hw.2.2.1.trans_le hw.2.2.2.1⟩, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hc
    exact hvalid p (Finset.mem_toList.mp h)
  · intro r hr
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hr
    obtain ⟨hlt, -, h⟩ := hstep v r hv
    refine ⟨h R (sub v), ?_, ?_⟩
    · by_cases hlast : r.1 + 1 = i.1
      · exact Or.inl hlast
      obtain ⟨s, hmem, he⟩ := seen ⟨r.1 + 1, by omega⟩
      exact Or.inr ⟨s, hmem, he.symm⟩
    · obtain ⟨s, hmem, h⟩ := hs ⟨r.1, hlt⟩
      exact ⟨s, sub _ hmem, h⟩
  · have hlen : R.length ≤ m * m := by
      have h := ((List.finRange i.1).map fun v => (T v).length).sum_le_length_nsmul m (by
        intro k h
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
        exact (ht v).trans hb.count)
      rw [List.length_map, List.length_finRange, smul_eq_mul] at h
      rw [show R = _ from rfl, List.length_flatMap]
      exact h.trans (Nat.mul_le_mul_right _ hb.count)
    have sites := length_encode_list_le (17 * m + 4) C fun c hc => by
      obtain ⟨p, h, rfl⟩ := List.mem_map.mp hc
      exact hsize p (Finset.mem_toList.mp h)
    have rows := length_encode_list_le (9 * m + 3) R fun r hr => by
      obtain ⟨v, -, h⟩ := List.mem_flatMap.mp hr
      exact (hstep v r h).2.1
    have hm := hb.pos
    have hc' := sites.trans (Nat.mul_le_mul ((hC.trans hw.2.2.2.1).trans hb.count)
      (show 2 * (17 * m + 4) + 1 ≤ 43 * m by omega))
    have hr' := rows.trans (Nat.mul_le_mul hlen (show 2 * (9 * m + 3) + 1 ≤ 25 * m by omega))
    change (delimit (bitEncode C) ++ bitEncode R).length ≤ 120 * m ^ 3
    rw [List.length_append, length_delimit]
    linarith only [hc', hr', Nat.pow_le_pow_right hm (by decide : 2 ≤ 3), Nat.one_le_pow 3 m hm]

/-! ### Polynomial time on the supplied frames -/

section

variable {A : Type} [BitstringEncoding A]

private theorem eitherTest {P Q : A → Prop} (h : Tests P) (k : Tests Q) :
    Tests fun x => P x ∨ Q x :=
  (h.neg.and k.neg).neg.congr fun _ => by tauto

private theorem arithmetic (op : ℕ → ℕ → ℕ)
    (poly : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun x => encodeNat (op (decodeNat (a x)) (decodeNat (b x))))
    {f g : A → ℕ} (hf : Reads f) (hg : Reads g) : Reads fun x => op (f x) (g x) := by
  obtain ⟨a, ha, h⟩ := hf
  obtain ⟨b, hb, k⟩ := hg
  refine ⟨_, poly ha hb, fun hx => ?_⟩
  dsimp only
  rw [← Option.some.inj (h hx), ← Option.some.inj (k hx)]
  exact bitDecode_bitEncode _

private theorem readSum {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun x => f x + g x := arithmetic (· + ·) polyEncodeAdd hf hg

private theorem readProduct {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun x => f x * g x := arithmetic (· * ·) polyEncodeMul hf hg

private theorem testJoins {e : A → Edge} {a b : A → ℕ} (he : Reads e) (ha : Reads a)
    (hb : Reads b) : Tests fun x => Joins (e x) (a x) (b x) :=
  eitherTest ((he.fst.eq ha).and (he.snd.fst.eq hb)) ((he.fst.eq hb).and (he.snd.fst.eq ha))

private theorem testValid {i : A → Inst} {c : A → Site} (hi : Reads i) (hc : Reads c) :
    Tests fun x => Valid (i x) (c x) := by
  have a := hc.fst
  have b := hc.snd.fst
  have d := hc.snd.snd.fst
  have total := readSum hc.snd.snd.snd.fst hc.snd.snd.snd.snd
  refine (a.lt hi.fst).and ((b.lt hi.fst).and (((Reads.const 0).lt d).and
    (eitherTest ((a.eq b).and (total.eq (.const 0))) ?_)))
  apply hi.snd.fst.existsMem (r := fun x e => Joins e (c x).1 (c x).2.1 ∧
    (c x).2.2.2.1 + (c x).2.2.2.2 = e.2.2 * (c x).2.2.1)
  have e := (Reads.input (α := A × Edge)).snd
  exact (testJoins e a.pre b.pre).and (total.pre.eq (readProduct e.snd.snd d.pre))

private theorem testStep {i : A → Inst} {R : A → List Route} {r : A → Route}
    (hi : Reads i) (hR : Reads R) (hr : Reads r) : Tests fun x => Step (i x) (R x) (r x) := by
  refine eitherTest (hr.fst.eq hr.snd.fst) ?_
  apply hR.existsMem (r := fun x s => s.2.1 = (r x).2.1 ∧ s.2.2.2 < (r x).2.2.2 ∧
    ∃ e ∈ (i x).2.1, Joins e (r x).1 s.1 ∧ e.2.2 + s.2.2.1 = (r x).2.2.1)
  have s := (Reads.input (α := A × Route)).snd
  refine (s.snd.fst.eq hr.snd.fst.pre).and ((s.snd.snd.snd.lt hr.snd.snd.snd.pre).and ?_)
  apply hi.snd.fst.pre.existsMem (r := fun (x : A × Route) e => Joins e (r x.1).1 x.2.1 ∧
    e.2.2 + x.2.2.2.1 = (r x.1).2.2.1)
  have e := (Reads.input (α := (A × Route) × Edge)).snd
  exact (testJoins e hr.fst.pre.pre s.fst.pre).and
    ((readSum e.snd.snd s.snd.snd.fst.pre).eq hr.snd.snd.fst.pre.pre)

private theorem readSlope {i : A → Inst} {v : A → ℕ} (hi : Reads i) (hv : Reads v) :
    Reads fun x => (i x).2.2.1.getD (v x) 0 * (i x).2.2.2.2.2 := by
  obtain ⟨w, hw, h⟩ := hi.snd.snd.fst
  obtain ⟨j, hj, k⟩ := hv
  apply readProduct _ hi.snd.snd.snd.snd.snd
  refine ⟨_, polyFrameAt hj hw, ?_⟩
  intro x a hx
  have hd := h hx
  rw [decode_list_nat] at hd
  obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp hd
  dsimp only at he ⊢
  rw [← he, ← Option.some.inj (k hx), frameAt, hb]
  exact congrArg some (List.getD_map bs [] decodeNat).symm

private theorem testServes {i : A → Inst} {v : A → ℕ} {r : A → Route} {c : A → Site}
    (hi : Reads i) (hv : Reads v) (hr : Reads r) (hc : Reads c) :
    Tests fun x => Serves (i x) (v x) (r x) (c x) := by
  have d := hc.snd.snd.fst
  have k := readProduct hr.snd.snd.fst d
  have p := readProduct hi.snd.snd.snd.snd.fst d
  have side {u : A → ℕ} (hu : Reads u) := (readProduct (readSlope hi hv) (readSum k hu)).le p
  exact (hr.fst.eq hv).and (eitherTest
    ((hr.snd.fst.eq hc.fst).and (side hc.snd.snd.snd.fst))
    ((hr.snd.fst.eq hc.snd.fst).and (side hc.snd.snd.snd.snd)))

end

private abbrev Input := Inst × Cert

private theorem testRows : Tests fun x : Input × Route => RowOK x.1.1 x.1.2 x.2 := by
  have x := Reads.input (α := Input × Route)
  have R := x.fst.snd.snd
  have n := readSum x.snd.fst (.const 1)
  have s := (Reads.input (α := (Input × Route) × Route)).snd
  refine (testStep x.fst.fst R x.snd).and ((eitherTest (n.eq x.fst.fst.fst) ?_).and ?_)
  · exact R.existsMem (r := fun x s => x.2.1 + 1 = s.1) (n.pre.eq s.fst)
  · apply R.existsMem (r := fun x s => ∃ c ∈ x.1.2.1, Serves x.1.1 x.2.1 s c)
    exact x.fst.snd.fst.pre.existsMem (r := fun x c => Serves x.1.1.1 x.1.2.1 x.2 c)
      (testServes x.fst.fst.pre.pre x.snd.fst.pre.pre s.pre Reads.input.snd)

private theorem testCheck : Tests fun x : Input => Check x.1 x.2 := by
  have x := Reads.input (α := Input)
  have i := x.fst
  have k := i.snd.snd.snd.fst
  have w := i.snd.snd.fst
  have z := Reads.const (α := Input) 0
  have wf : Tests fun x : Input => WellFormed x.1 :=
    (i.snd.fst.simple i.fst).and ((w.count i.fst).and ((z.lt k).and ((k.le i.fst).and
      ((z.lt i.snd.snd.snd.snd.fst).and (z.lt i.snd.snd.snd.snd.snd)))))
  have count : Tests fun x : Input => x.2.1.length ≤ x.1.2.2.2.1 := by
    obtain ⟨_, hp, h⟩ := x.snd.fst
    obtain ⟨_, hq, h'⟩ := k
    refine ⟨_, polyNotB (polyFrameLt hq hp), fun hx => ?_⟩
    simp [frameLt_decode (h hx), Option.some.inj (h' hx)]
  refine wf.and (count.and ((x.snd.fst.all (r := fun x c => Valid x.1 c)
    (testValid i.pre Reads.input.snd)).and (Tests.and ?_ ?_)))
  · exact x.snd.snd.existsMem (r := fun _ r => r.1 = 0) (Reads.input.snd.fst.eq (.const 0))
  · exact x.snd.snd.all (r := fun x r => RowOK x.1 x.2 r) testRows

/-- **MIN-MAX MULTICENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minMaxMulticenter_mem_NP :
    minMaxMulticenterDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨F, hF, spec⟩ := testCheck
  let verify (q : Bits × Bits) := (bitDecode (α := Inst) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && F (delimit q.1 ++ q.2)
  have poly : IsPolyTime verify := by
    have nat := polyDecodable_nat
    have pair := polyDecodable_prod nat nat
    have tri := polyDecodable_prod nat pair
    have route := polyDecodable_prod nat tri
    have inst : PolyDecodable Inst := polyDecodable_prod nat (polyDecodable_prod
      (polyDecodable_list tri) (polyDecodable_prod (polyDecodable_list nat) tri))
    have cert : PolyDecodable Cert := polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod nat route)) (polyDecodable_list route)
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (inst _ hx) (cert _ hw))
        ((polyPack hx hw).comp hF)) ?_
    rintro ⟨x, w⟩
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
      verify]
  refine ⟨Polynomial.C 120 * (Polynomial.X + 1) ^ 3, verify, poly, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [minMaxMulticenterDec, hx, verify]
  | some i =>
    simp only [minMaxMulticenterDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hz, hlen⟩ := complete hx hw hf
      refine ⟨bitEncode z, by simpa using hlen, ?_⟩
      simpa [verify, hx] using (spec (pack_ok hx (bitDecode_bitEncode z))).mpr hz
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some z => exact sound ((spec (pack_ok hx hw)).mp (by simpa [verify, hx, hw] using hv))

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
