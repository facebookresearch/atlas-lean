/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenterDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# MIN-MAX MULTICENTER belongs to NP

The certificate lists centres with rational offsets from the two endpoints, and records
of walks to those endpoints. A record gives the starting vertex, destination and upper bounds
on total length and number of hops. Edge lengths and vertex weights may be zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := MinMaxMulticenterInstance
private abbrev Edge := ℕ × ℕ × ℕ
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

private theorem bounds {i : Inst} (hw : WellFormed i) : Bounds i ((bitEncode i).length + 1) := by
  refine ⟨Nat.succ_pos _, ?_, ?_, ?_⟩
  · have hn := hw.2.1.symm.trans_le (PolyRaw.length_le_encode_list i.2.2.1)
    simp only [PolyRaw.length_encode_prod]
    omega
  · intro s
    unfold edgeLength
    cases h : i.2.1.find? (fun g => s.map Fin.val = s(g.1, g.2.1)) with
    | none => exact pow_pos (by decide) _
    | some a =>
      have ha := PolyRaw.length_encode_mem_le (List.mem_of_find?_eq_some h)
      change a.2.2 < 2 ^ _
      rw [← Nat.size_le]
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at ha ⊢
      omega
  · intro v
    have hv := PolyRaw.length_encode_getD_le i.2.2.1 v.val 0
    rw [← Nat.size_le, weight]
    refine (size_mul_le _ _).trans ?_
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      Nat.size_zero] at hv ⊢
    omega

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
    have hd'' := Nat.size_le.mpr hd'
    have hs := (size_mul_le L d).trans (Nat.add_le_add (Nat.size_le.mpr (hb.length _)) hd'')
    have ha := Nat.size_le.mpr ((a.isLt.trans_le hb.count).trans Nat.lt_two_pow_self)
    have hb' := Nat.size_le.mpr ((b.isLt.trans_le hb.count).trans Nat.lt_two_pow_self)
    have hu' := (Nat.size_le_size hle).trans hs
    have hw'' := (Nat.size_le_size (show w ≤ L * d by omega)).trans hs
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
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
  simp only [row, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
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

private theorem complete {i : Inst} (hw : WellFormed i) (hf : MinMaxMulticenterFeasible i) :
    ∃ z, Check i z ∧ (bitEncode z).length ≤ 120 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  let m := (bitEncode i).length + 1
  have hb : Bounds i m := bounds hw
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
    have sites := PolyRaw.length_encode_list_le C (17 * m + 4) fun c hc => by
      obtain ⟨p, h, rfl⟩ := List.mem_map.mp hc
      exact hsize p (Finset.mem_toList.mp h)
    have rows := PolyRaw.length_encode_list_le R (9 * m + 3) fun r hr => by
      obtain ⟨v, -, h⟩ := List.mem_flatMap.mp hr
      exact (hstep v r h).2.1
    have hm := hb.pos
    have hc' := sites.trans (Nat.mul_le_mul ((hC.trans hw.2.2.2.1).trans hb.count)
      (show 2 * (17 * m + 4) + 1 ≤ 43 * m by omega))
    have hr' := rows.trans (Nat.mul_le_mul hlen (show 2 * (9 * m + 3) + 1 ≤ 25 * m by omega))
    change _ ≤ 120 * m ^ 3
    simp only [PolyRaw.length_encode_prod]
    linarith only [hc', hr', Nat.pow_le_pow_right hm (by decide : 2 ≤ 3), Nat.one_le_pow 3 m hm]

/-! ### Polynomial time on decoded instances and certificates -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyCheck : PolyRaw (fun x : Inst × Cert => decide (Check x.1 x.2)) := by
  simp only [Check, WellFormed, Valid, RowOK, Step, Serves, Within, Joins, ← List.dedup_eq_self,
    ne_eq, Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-- **MIN-MAX MULTICENTER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minMaxMulticenter_mem_NP :
    minMaxMulticenterDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i : Inst => WellFormed i ∧ MinMaxMulticenterFeasible i)
    ?canInst ?decInst ?canCert ?decCert ?_ polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 120 * (Polynomial.X + 1) ^ 3) ?_
  case canInst | canCert =>
    repeat' first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
  case decInst | decCert =>
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · intro x
    cases h : bitDecode (α := Inst) x <;> simp [minMaxMulticenterDec, h]
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
