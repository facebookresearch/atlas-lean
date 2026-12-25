/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.TileDrawing
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.PortGraph

import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Replacing points of a straight-line drawing by triangles
-/

@[expose] public section

open Set Filter Metric Topology
open NormedSpace (norm_normalize normalize_smul_of_pos)
local notation "unitDir" => NormedSpace.normalize
namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)
variable {V : Type} {G : SimpleGraph V} {c b : ℕ}

/-- Straight-line drawing conditions in the Euclidean plane identified with `ℂ`.
In addition to injectivity and meeting only at common endpoints, no vertex lies on
an edge to which it does not belong. -/
structure Clean (G : SimpleGraph V) (f : V → ℂ) : Prop where
  inj : Function.Injective f
  avoid : ∀ ⦃v w z⦄, G.Adj v w → f z ∈ segment ℝ (f v) (f w) → z = v ∨ z = w
  meet : ∀ ⦃v w x y⦄, G.Adj v w → G.Adj x y → ({v, w} : Set V) ≠ {x, y} →
    ∀ ⦃z⦄, z ∈ segment ℝ (f v) (f w) → z ∈ segment ℝ (f x) (f y) → z = f v ∨ z = f w

/-- The extra vertex-avoidance condition in `Drawn` is unchanged by identifying the
plane with `ℂ` by its real and imaginary coordinates. -/
theorem drawn_iff_clean : Drawn G ↔ ∃ f, Clean G f := by
  let e := Complex.equivRealProdLm
  have hs (u v z : ℂ) : e z ∈ SimpleGraph.Segment (e u) (e v) ↔ z ∈ segment ℝ u v := by
    rw [segment_eq_segment]
    change e z ∈ segment ℝ (e.toLinearMap.toAffineMap u) (e.toLinearMap.toAffineMap v) ↔ _
    rw [← image_segment]
    exact e.injective.mem_set_image
  constructor
  · rintro ⟨g, hinj, hav, he⟩
    let f := e.symm ∘ g
    have hp (v) : e (f v) = g v := e.apply_symm_apply _
    refine ⟨f, e.symm.injective.comp hinj, ?_, ?_⟩
    · intro v w z hv hz
      apply hav hv
      simpa only [hp] using (hs _ _ _).mpr hz
    · intro v w x y hv hx hn z h1 h2
      have h := (he hv hx hn (a := e z) ⟨by simpa only [hp] using (hs _ _ _).mpr h1,
        by simpa only [hp] using (hs _ _ _).mpr h2⟩).1
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, ← hp, e.injective.eq_iff] using h
  · rintro ⟨f, h⟩
    refine ⟨e ∘ f, e.injective.comp h.inj, ?_, ?_⟩
    · exact fun _ _ _ hv hz => h.avoid hv ((hs _ _ _).mp hz)
    · intro v w x y hv hx hn p hp
      obtain ⟨z, rfl⟩ := e.surjective p
      have h1 := (hs _ _ _).mp hp.1
      have h2 := (hs _ _ _).mp hp.2
      refine ⟨?_, ?_⟩
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Function.comp_apply,
          e.injective.eq_iff] using h.meet hv hx hn h1 h2
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Function.comp_apply,
          e.injective.eq_iff] using h.meet hx hv (Ne.symm hn) h2 h1

/-- A finite clean drawing admits a common positive radius `r` such that distinct
vertices are more than `4r` apart and each vertex is more than `2r` from each point
of every nonincident segment. -/
theorem Clean.clearance [Finite V] {f : V → ℂ} (h : Clean G f) :
    ∃ r : ℝ, 0 < r ∧ (∀ v w, v ≠ w → 4 * r < dist (f v) (f w)) ∧
      ∀ v w u, G.Adj v w → u ≠ v → u ≠ w →
        ∀ z ∈ segment ℝ (f v) (f w), 2 * r < dist z (f u) := by
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v w, v ≠ w → 4 * r < dist (f v) (f w) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    by_cases hn : v = w
    · exact Eventually.of_forall fun _ => fun he => (he hn).elim
    have hp := dist_pos.mpr (h.inj.ne hn)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < dist (f v) (f w) / 4 by positivity)] with r hr
    exact fun _ => by linarith [hr.2]
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v w u, G.Adj v w → u ≠ v → u ≠ w →
      ∀ z ∈ segment ℝ (f v) (f w), 2 * r < dist z (f u) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun w => eventually_all.mpr fun u => ?_
    by_cases hn : G.Adj v w ∧ u ≠ v ∧ u ≠ w
    · have hc : IsCompact (segment ℝ (f v) (f w)) := by
        rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      have hu : f u ∈ (segment ℝ (f v) (f w))ᶜ :=
        fun hz => (h.avoid hn.1 hz).elim hn.2.1 hn.2.2
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl _ hu
      filter_upwards [Ioo_mem_nhdsGT (show 0 < d / 2 by positivity)] with r hr
      intro _ _ _ z hz
      have hge : d ≤ dist z (f u) := not_lt.mp (fun hl => hball (Metric.mem_ball.mpr hl) hz)
      linarith [hr.2]
    · exact Eventually.of_forall fun _ ha hb hc => (hn ⟨ha, hb, hc⟩).elim
  obtain ⟨r, hr, hs, he⟩ := (Eventually.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from
    self_mem_nhdsWithin) (hs.and he)).exists
  exact ⟨r, hr, hs, he⟩

/-- On a segment, the direction from the starting point is constant away from that
point by `NormedSpace.normalize_smul_of_pos`. -/
private theorem along_dir {x y z : ℂ} (h : z ∈ segment ℝ x y) (hne : z ≠ x) :
    unitDir (z - x) = unitDir (y - x) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ht, rfl⟩ := h
  have ht' : 0 < t := ht.1.lt_of_ne fun he => hne (by simp [← he])
  rw [add_sub_cancel_left, normalize_smul_of_pos ht']

-- Choose three fresh directions from a single open half-plane. Comparing slopes
-- avoids enumerating angles or choosing them in cyclic order.
private theorem directions [Finite V] (f : V → ℂ) : ∃ d : Fin 3 → ℂ,
    (∀ i, ‖d i‖ = 1) ∧ Function.Injective d ∧ ∀ i v w, d i ≠ unitDir (f v - f w) := by
  classical
  let slope (z : ℂ) := z.im / z.re
  let bad := Set.range (fun p : V × V => slope (unitDir (f p.1 - f p.2)))
  obtain ⟨k, hk⟩ := (Set.finite_range (fun p : V × V => slope (unitDir (f p.1 - f p.2)))).bddAbove
  let r (i : Fin 3) := k + 1 + i.val
  let v (i : Fin 3) : ℂ := ⟨1, r i⟩
  have hn (i) : v i ≠ 0 := fun h => one_ne_zero (congrArg Complex.re h)
  have hs (i) : slope (unitDir (v i)) = r i := by
    have hp := norm_pos_iff.mpr (hn i)
    simp only [slope, NormedSpace.normalize, Complex.smul_im, Complex.smul_re,
      smul_eq_mul]
    change (‖v i‖⁻¹ * r i) / (‖v i‖⁻¹ * 1) = r i
    field_simp
  refine ⟨fun i => unitDir (v i), fun i => norm_normalize (hn i), ?_, ?_⟩
  · intro i j h
    have hh := congrArg slope h
    rw [hs, hs] at hh
    simpa [r, Fin.ext_iff] using hh
  · intro i a b h
    have hb : slope (unitDir (f a - f b)) ≤ k := hk ⟨(a, b), rfl⟩
    rw [← h, hs] at hb
    unfold r at hb
    linarith [Nat.cast_nonneg (α := ℝ) i.val]

-- A center lies either at the midpoint of the old edge or at the end of a short
-- spare ray. The two conditions on each fiber exclude spurious coincidences.
private def Located (a : Wiring G c b) (f : V → ℂ) (d : Fin 3 → ℂ) (r : ℝ)
    (p : V × Fin 3) (z : ℂ) : Prop :=
  (∃ q, p.1 ≠ q.1 ∧ a.hub p = a.hub q ∧ z = midpoint ℝ (f p.1) (f q.1)) ∨
  z = f p.1 + (2 * r) • d p.2

private theorem locate [Finite V] (a : Wiring G c b) (f : V → ℂ) (d : Fin 3 → ℂ) (r : ℝ) :
    ∃ g : Fin c → ℂ, ∀ p, Located a f d r p (g (a.hub p)) := by
  have h (u : Fin c) : ∃ z, ∀ p, a.hub p = u → Located a f d r p z := by
    let s := {p | a.hub p = u}
    have hs : s.Nonempty := a.used u
    have hpos : 0 < s.ncard := by
      rw [← Nat.card_coe_set_eq]
      have : Nonempty s := hs.to_subtype
      exact Nat.card_pos
    have hp : 0 < Nat.card {j // a.owner j = u} := by
      obtain ⟨j, hj⟩ := a.capped u
      have : Nonempty {j // a.owner j = u} := ⟨⟨j, hj⟩⟩
      exact Nat.card_pos
    have hc : s.ncard + Nat.card {j // a.owner j = u} = 3 := by
      rw [← Nat.card_coe_set_eq]; exact a.arity u
    rcases (show s.ncard = 1 ∨ s.ncard = 2 by omega) with h1 | h2
    · obtain ⟨p, h⟩ := Set.ncard_eq_one.mp h1
      refine ⟨f p.1 + (2 * r) • d p.2, fun q hq => ?_⟩
      have he : q = p := Set.mem_singleton_iff.mp (h ▸ (show q ∈ s from hq))
      subst q; exact .inr rfl
    obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp h2
    have hu : a.hub p = u := show p ∈ s by rw [he]; simp
    have hv : a.hub q = u := show q ∈ s by rw [he]; simp
    have hne : p.1 ≠ q.1 := by
      obtain ⟨x, i⟩ := p
      obtain ⟨y, j⟩ := q
      intro h
      change x = y at h
      subst y
      exact hpq (Prod.ext rfl (a.distinct x (hu.trans hv.symm)))
    refine ⟨midpoint ℝ (f p.1) (f q.1), fun t ht => ?_⟩
    have hmem : t ∈ s := ht
    rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact .inl ⟨q, hne, hu.trans hv.symm, rfl⟩
    · exact .inl ⟨p, hne.symm, hv.trans hu.symm, midpoint_comm ..⟩
  choose g hg using h
  exact ⟨g, fun p => hg _ p rfl⟩

private structure Layout (a : Wiring G c b) where
  f : V → ℂ
  clean : Clean G f
  r : ℝ
  pos : 0 < r
  apart : ∀ v w, v ≠ w → 4 * r < dist (f v) (f w)
  away : ∀ v w u, G.Adj v w → u ≠ v → u ≠ w →
    ∀ z ∈ segment ℝ (f v) (f w), 2 * r < dist z (f u)
  d : Fin 3 → ℂ
  unit : ∀ i, ‖d i‖ = 1
  distinct : Function.Injective d
  fresh : ∀ i v w, d i ≠ unitDir (f v - f w)
  g : Fin c → ℂ
  placed : ∀ p, Located a f d r p (g (a.hub p))

namespace Layout

variable {a : Wiring G c b}


private theorem edge {p q : V × Fin 3} (hne : p.1 ≠ q.1) (he : a.hub p = a.hub q) :
    G.Adj p.1 q.1 := (a.edge _ _).mpr ⟨hne, p.2, q.2, he⟩

private theorem short_length (L : Layout a) (p : V × Fin 3) :
    dist (L.f p.1) (L.f p.1 + (2 * L.r) • L.d p.2) = 2 * L.r := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, L.unit, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) L.pos), mul_one]

/-- `dist_left_midpoint` gives the half-edge length in the Euclidean plane. -/
private theorem half_length (L : Layout a) (v w : V) :
    dist (L.f v) (midpoint ℝ (L.f v) (L.f w)) = dist (L.f v) (L.f w) / 2 := by
  rw [dist_left_midpoint, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem length (L : Layout a) (p : V × Fin 3) :
    2 * L.r ≤ dist (L.f p.1) (L.g (a.hub p)) := by
  rcases L.placed p with ⟨q, hn, _, he⟩ | he
  · rw [he, half_length]
    linarith [L.apart _ _ hn]
  · rw [he, short_length]

-- The port is on the circle of radius r, on the segment from its vertex to its center.
private noncomputable def port (L : Layout a) (p : V × Fin 3) : ℂ :=
  L.f p.1 + L.r • unitDir (L.g (a.hub p) - L.f p.1)

private theorem radial (L : Layout a) (p : V × Fin 3) : dist (L.f p.1) (L.port p) = L.r ∧
    L.port p ∈ segment ℝ (L.f p.1) (L.g (a.hub p)) := by
  have h : 0 < dist (L.f p.1) (L.g (a.hub p)) := by linarith [L.length p, L.pos]
  constructor
  · rw [port, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_normalize (sub_ne_zero.mpr (dist_pos.mp h).symm), Real.norm_eq_abs,
      abs_of_pos L.pos, mul_one]
  · rw [segment_eq_image']
    refine ⟨L.r / dist (L.f p.1) (L.g (a.hub p)),
      ⟨div_nonneg L.pos.le h.le, (div_le_one h).mpr (by linarith [L.length p, L.pos])⟩, ?_⟩
    rw [dist_comm, dist_eq_norm, div_eq_mul_inv]
    exact congrArg (L.f p.1 + ·) (mul_smul L.r _ _)

private def OnLink (L : Layout a) (p : V × Fin 3) (z : ℂ) :=
  z ∈ segment ℝ (L.port p) (L.g (a.hub p))

private theorem link_data (L : Layout a) {p : V × Fin 3} {z : ℂ} (h : L.OnLink p z) :
    z ∈ segment ℝ (L.f p.1) (L.g (a.hub p)) ∧ L.r + dist (L.port p) z = dist (L.f p.1) z ∧
    z ≠ L.f p.1 := by
  obtain ⟨hp, hp'⟩ := L.radial p
  have hw := mem_segment_iff_wbtw.mp hp'
  have hz := mem_segment_iff_wbtw.mp h
  have hd := (hw.trans_right_left hz).dist_add_dist
  rw [hp] at hd
  refine ⟨mem_segment_iff_wbtw.mpr (hw.trans_right hz), hd, ?_⟩
  exact (dist_pos.mp (show 0 < dist (L.f p.1) z by
    linarith [dist_nonneg (x := L.port p) (y := z), L.pos])).symm

/-- The port is the left endpoint of the link, by `left_mem_segment`. -/
private theorem on_port (L : Layout a) (p : V × Fin 3) : L.OnLink p (L.port p) :=
  left_mem_segment ..

/-- The center is the right endpoint of the link, by `right_mem_segment`. -/
private theorem on_center (L : Layout a) (p : V × Fin 3) : L.OnLink p (L.g (a.hub p)) :=
  right_mem_segment ..

private theorem half (L : Layout a) {p q : V × Fin 3} {z : ℂ} (hz : L.OnLink p z) (hn : p.1 ≠ q.1)
    (hm : L.g (a.hub p) = midpoint ℝ (L.f p.1) (L.f q.1)) :
    z ∈ segment ℝ (L.f p.1) (L.f q.1) ∧ z ≠ L.f q.1 ∧
      dist (L.f p.1) z + dist z (L.g (a.hub p)) = dist (L.f p.1) (L.f q.1) / 2 := by
  have h := (L.link_data hz).1
  have hd := dist_add_dist_of_mem_segment h
  rw [hm, half_length] at hd
  rw [hm] at h ⊢
  have between := mem_segment_iff_wbtw.mp
    (midpoint_mem_segment (𝕜 := ℝ) (L.f p.1) (L.f q.1))
  refine ⟨(between.trans_left (mem_segment_iff_wbtw.mp h)).mem_segment, ?_, hd⟩
  rintro rfl
  linarith [L.apart _ _ hn, L.pos, dist_nonneg (x := L.f q.1)
    (y := midpoint ℝ (L.f p.1) (L.f q.1))]

private theorem spare (L : Layout a) {p : V × Fin 3} {z : ℂ} (hz : L.OnLink p z)
    (hm : L.g (a.hub p) = L.f p.1 + (2 * L.r) • L.d p.2) :
    dist z (L.f p.1) ≤ 2 * L.r ∧ unitDir (z - L.f p.1) = L.d p.2 := by
  obtain ⟨h, _, hn⟩ := L.link_data hz
  have hd := dist_add_dist_of_mem_segment h
  rw [hm, short_length] at hd
  have hp : 0 ≤ dist z (L.f p.1 + (2 * L.r) • L.d p.2) := dist_nonneg
  refine ⟨by rw [dist_comm]; linarith, ?_⟩
  rw [along_dir h hn, hm, add_sub_cancel_left, normalize_smul_of_pos (mul_pos (by norm_num) L.pos),
    NormedSpace.normalize_eq_self_of_norm_eq_one (L.unit _)]

private theorem spare_half (L : Layout a) {p q u : V × Fin 3} {z : ℂ}
    (hp : L.OnLink p z) (hq : L.OnLink q z)
    (hs : L.g (a.hub p) = L.f p.1 + (2 * L.r) • L.d p.2)
    (hn : q.1 ≠ u.1) (he : a.hub q = a.hub u)
    (hm : L.g (a.hub q) = midpoint ℝ (L.f q.1) (L.f u.1)) : False := by
  obtain ⟨hd, hd'⟩ := L.spare hp hs
  obtain ⟨hz, _, _⟩ := L.half hq hn hm
  have hne := (L.link_data hp).2.2
  by_cases h1 : p.1 = q.1
  · rw [← h1] at hz
    exact L.fresh _ _ _ (hd'.symm.trans (along_dir hz hne))
  by_cases h2 : p.1 = u.1
  · rw [← h2, segment_symm] at hz
    exact L.fresh _ _ _ (hd'.symm.trans (along_dir hz hne))
  exact (not_lt.mpr hd) (L.away _ _ _ (edge hn he) h1 h2 _ hz)

private theorem links_meet (L : Layout a) {p q : V × Fin 3} {z : ℂ}
    (hp : L.OnLink p z) (hq : L.OnLink q z) :
    p = q ∨ (a.hub p = a.hub q ∧ z = L.g (a.hub p)) := by
  rcases L.placed p with ⟨u, hpu, he, hm⟩ | hs <;>
    rcases L.placed q with ⟨v, hqv, he', hm'⟩ | hs'
  · obtain ⟨hz, hn, hd⟩ := L.half hp hpu hm
    obtain ⟨hz', _, hd'⟩ := L.half hq hqv hm'
    have hpair : ({p.1, u.1} : Set V) = {q.1, v.1} := by
      by_contra hne
      exact (L.clean.meet (edge hpu he) (edge hqv he') hne hz hz').elim
        (L.link_data hp).2.2 hn
    rcases Set.pair_eq_pair_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht : a.hub (p.1, q.2) = a.hub (u.1, v.2) := by rw [h1, h2]; exact he'
      exact .inl (Prod.ext h1 (a.unique _ _ _ _ _ _ hpu he ht))
    · have ht : a.hub (p.1, v.2) = a.hub (u.1, q.2) := by rw [h1, h2]; exact he'.symm
      have h : p = v := Prod.ext h1 (a.unique _ _ _ _ _ _ hpu he ht)
      have heq := (congrArg a.hub h).trans he'.symm
      rw [← h2, ← h1, dist_comm (L.f u.1) (L.f p.1), ← heq] at hd'
      refine .inr ⟨heq, dist_eq_zero.mp ?_⟩
      have hsum := dist_add_dist_of_mem_segment hz
      rw [dist_comm z (L.f u.1)] at hsum
      linarith
  · exact (L.spare_half hq hp hs' hpu he hm).elim
  · exact (L.spare_half hp hq hs hqv he' hm').elim
  · obtain ⟨hd, hd'⟩ := L.spare hp hs
    obtain ⟨hdq, hdq'⟩ := L.spare hq hs'
    have h : p.1 = q.1 := by
      by_contra hne
      rw [dist_comm] at hd
      linarith [L.apart _ _ hne, dist_triangle (L.f p.1) z (L.f q.1)]
    rw [h] at hd'
    exact .inl (Prod.ext h (L.distinct (hd'.symm.trans hdq')))

-- A link can enter the closed disk of a vertex only at that vertex's port.
private theorem link_disk (L : Layout a) {p : V × Fin 3} {w : V} {z : ℂ} (h : L.OnLink p z)
    (hd : dist z (L.f w) ≤ L.r) : w = p.1 ∧ z = L.port p := by
  have hw : w = p.1 := by
    by_contra hw
    rcases L.placed p with ⟨q, hn, he, hm⟩ | hs
    · obtain ⟨hz, _, hdist⟩ := L.half h hn hm
      by_cases heq : w = q.1
      · rw [heq] at hd
        linarith [L.apart _ _ hn, dist_add_dist_of_mem_segment hz,
          dist_nonneg (x := z) (y := L.g (a.hub p)), L.pos]
      linarith [L.away _ _ _ (edge hn he) hw heq z hz, L.pos]
    · rw [dist_comm] at hd
      linarith [L.apart _ _ hw, dist_triangle (L.f w) z (L.f p.1), (L.spare h hs).1, L.pos]
  rw [hw, dist_comm] at hd
  exact ⟨hw, (dist_eq_zero.mp (show dist (L.port p) z = 0 by
    linarith [(L.link_data h).2.1, dist_nonneg (x := L.port p) (y := z)])).symm⟩

private theorem port_ne (L : Layout a) (p : V × Fin 3) : L.port p ≠ L.g (a.hub p) := by
  intro he
  have h := (L.radial p).1
  rw [he] at h
  linarith [L.length p, L.pos]

private noncomputable def point (L : Layout a) : Core V c → ℂ := Sum.elim L.port L.g

private theorem injective (L : Layout a) : Function.Injective L.point := by
  rintro (p | j) (q | k) he
  · change L.port p = L.port q at he
    have hp := L.on_port p
    rw [he] at hp
    rcases L.links_meet (L.on_port q) hp with h | h
    · rw [h]
    · exact (L.port_ne q h.2).elim
  · obtain ⟨q, rfl⟩ := a.used k
    change L.port p = L.g (a.hub q) at he
    have hq := L.on_center q
    rw [← he] at hq
    rcases L.links_meet (L.on_port p) hq with h | h
    · exact (L.port_ne p (by rwa [← h] at he)).elim
    · exact (L.port_ne p h.2).elim
  · obtain ⟨p, rfl⟩ := a.used j
    change L.g (a.hub p) = L.port q at he
    have hp := L.on_center p
    rw [he] at hp
    rcases L.links_meet (L.on_port q) hp with h | h
    · subst q; exact (L.port_ne p he.symm).elim
    · exact (L.port_ne q h.2).elim
  · obtain ⟨p, rfl⟩ := a.used j
    obtain ⟨q, rfl⟩ := a.used k
    change L.g (a.hub p) = L.g (a.hub q) at he
    have hp := L.on_center p
    rw [he] at hp
    rcases L.links_meet hp (L.on_center q) with h | h
    · rw [h]
    · rw [h.1]

private theorem port_dist (L : Layout a) (p : V × Fin 3) : dist (L.port p) (L.f p.1) = L.r :=
  (dist_comm ..).trans (L.radial p).1

private theorem port_inj (L : Layout a) {p q : V × Fin 3} (h : L.port p = L.port q) : p = q :=
  Sum.inl.inj (L.injective (a₁ := .inl p) (a₂ := .inl q) h)

private theorem on_chord (L : Layout a) {p q : V × Fin 3} {z : ℂ} (hne : p ≠ q) (h : p.1 = q.1)
    (hz : z ∈ segment ℝ (L.port p) (L.port q)) (hl : z ≠ L.port p) (hr : z ≠ L.port q) :
    dist z (L.f p.1) < L.r := by
  have hp : L.port p ∈ closedBall (L.f p.1) L.r := (Metric.mem_closedBall.mpr (L.port_dist p).le)
  have hq : L.port q ∈ closedBall (L.f p.1) L.r := by
    rw [h]; exact Metric.mem_closedBall.mpr (L.port_dist q).le
  exact openSegment_subset_ball_of_ne hp hq (fun he => hne (L.port_inj he))
    (mem_openSegment_of_ne_left_right hl.symm hr.symm hz)

private theorem chord_end (L : Layout a) {p q u : V × Fin 3} (hn : p ≠ q) (he : p.1 = q.1)
    (h : L.port u ∈ segment ℝ (L.port p) (L.port q)) : u = p ∨ u = q := by
  by_cases h1 : L.port u = L.port p
  · exact .inl (L.port_inj h1)
  by_cases h2 : L.port u = L.port q
  · exact .inr (L.port_inj h2)
  have hd := L.on_chord hn he h h1 h2
  rw [(L.link_disk (L.on_port u) hd.le).1, L.port_dist] at hd
  exact (lt_irrefl _ hd).elim

private theorem chord_shared (L : Layout a) {p q u : V × Fin 3} {z : ℂ}
    (h1 : p ≠ q) (h2 : p ≠ u) (h3 : p.1 = q.1) (h4 : p.1 = u.1)
    (h5 : z ∈ segment ℝ (L.port p) (L.port q)) (h6 : z ∈ segment ℝ (L.port p) (L.port u))
    (hne : z ≠ L.port p) : q = u := by
  have he := (along_dir h5 hne).symm.trans (along_dir h6 hne)
  have hr := NormedSpace.SameRay.of_normalize_eq he
  rcases wbtw_total_of_sameRay_vsub_left (x := L.port p) (y := L.port q) (z := L.port u) hr with
    hw | hw
  · exact (L.chord_end h2 h4 hw.mem_segment).resolve_left h1.symm
  · exact ((L.chord_end h1 h3 hw.mem_segment).resolve_left h2.symm).symm

private theorem chords_meet (L : Layout a) {p q x y : V × Fin 3} {z : ℂ}
    (hp : p ≠ q) (hx : x ≠ y) (he : p.1 = q.1) (hf : x.1 = y.1)
    (h : z ∈ segment ℝ (L.port p) (L.port q)) (h' : z ∈ segment ℝ (L.port x) (L.port y))
    (hl : z ≠ L.port p) (hr : z ≠ L.port q) : p = x ∧ q = y ∨ p = y ∧ q = x := by
  have hd := L.on_chord hp he h hl hr
  have hx' : dist z (L.f x.1) ≤ L.r := by
    by_cases hh : z = L.port x
    · rw [hh, L.port_dist]
    by_cases hk : z = L.port y
    · rw [hk, hf, L.port_dist]
    exact (L.on_chord hx hf h' hh hk).le
  have hs : p.1 = x.1 := by
    by_contra hn
    rw [dist_comm] at hd
    linarith [L.apart _ _ hn, dist_triangle (L.f p.1) z (L.f x.1), L.pos]
  have hi : p = x ∨ p = y ∨ q = x ∨ q = y := by
    have small : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by
      decide
    have h1 : p.2 ≠ q.2 := fun h => hp (Prod.ext he h)
    have h2 : x.2 ≠ y.2 := fun h => hx (Prod.ext hf h)
    rcases small p.2 q.2 x.2 y.2 h1 h2 with e | e | e | e
    · exact .inl (Prod.ext hs e)
    · exact .inr (.inl (Prod.ext (hs.trans hf) e))
    · exact .inr (.inr (.inl (Prod.ext (he.symm.trans hs) e)))
    · exact .inr (.inr (.inr (Prod.ext (he.symm.trans (hs.trans hf)) e)))
  rcases hi with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, L.chord_shared hp hx he hf h h' hl⟩
  · rw [segment_symm] at h'
    exact .inr ⟨rfl, L.chord_shared hp hx.symm he hf.symm h h' hl⟩
  · rw [segment_symm] at h
    exact .inr ⟨L.chord_shared hp.symm hx he.symm hf h h' hr, rfl⟩
  · rw [segment_symm] at h h'
    exact .inl ⟨L.chord_shared hp.symm hx.symm he.symm hf.symm h h' hr, rfl⟩

private def Interior (L : Layout a) (u v : Core V c) (z : ℂ) : Prop :=
  (∃ p q, p ≠ q ∧ p.1 = q.1 ∧ z ∈ segment ℝ (L.port p) (L.port q) ∧
      z ≠ L.port p ∧ z ≠ L.port q ∧ ({u, v} : Set (Core V c)) = {.inl p, .inl q}) ∨
  (∃ p, L.OnLink p z ∧ z ≠ L.port p ∧ z ≠ L.g (a.hub p) ∧
      ({u, v} : Set (Core V c)) = {.inl p, .inr (a.hub p)})

private theorem classify (L : Layout a) {u v : Core V c} {z : ℂ} (h : (core a).Adj u v)
    (hz : z ∈ segment ℝ (L.point u) (L.point v)) (hu : z ≠ L.point u) (hv : z ≠ L.point v) :
    L.Interior u v z := by
  rcases u with p | j <;> rcases v with q | k <;>
    simp only [core, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, not_false_eq_true, or_false, true_and, false_or, or_self, and_false] at h
  · exact .inl ⟨p, q, h.1, h.2.elim id Eq.symm, hz, hu, hv, rfl⟩
  · subst k; exact .inr ⟨p, hz, hu, hv, rfl⟩
  · subst j; rw [segment_symm] at hz
    exact .inr ⟨q, hz, hv, hu, Set.pair_comm _ _⟩

private theorem no_link (L : Layout a) {p q u : V × Fin 3} {z : ℂ} (hp : p ≠ q) (he : p.1 = q.1)
    (hz : z ∈ segment ℝ (L.port p) (L.port q)) (hl : z ≠ L.port p) (hr : z ≠ L.port q)
    (hu : L.OnLink u z) : False := by
  have hd := L.on_chord hp he hz hl hr
  obtain ⟨h1, h2⟩ := L.link_disk hu hd.le
  rw [h1, h2, L.port_dist] at hd
  exact (lt_irrefl _ hd)

private theorem no_vertex (L : Layout a) {u v w : Core V c}
    (h : L.Interior u v (L.point w)) : False := by
  obtain ⟨k, hk, hEnd⟩ : ∃ k, L.OnLink k (L.point w) ∧
      (L.point w = L.port k ∨ L.point w = L.g (a.hub k)) := by
    rcases w with k | j
    · exact ⟨k, L.on_port k, .inl rfl⟩
    obtain ⟨k, rfl⟩ := a.used j
    exact ⟨k, L.on_center k, .inr rfl⟩
  rcases h with ⟨p, q, hn, he, hz, hl, hr, _⟩ | ⟨p, hz, hl, hr, _⟩
  · exact L.no_link hn he hz hl hr hk
  rcases L.links_meet hz hk with rfl | h'
  · exact hEnd.elim hl hr
  exact hr h'.2

private theorem unique (L : Layout a) {u v x y : Core V c} {z : ℂ}
    (h : L.Interior u v z) (h' : L.Interior x y z) :
    ({u, v} : Set (Core V c)) = {x, y} := by
  rcases h with ⟨p, q, hn, he, hz, hl, hr, hs⟩ | ⟨p, hz, _, hr, hs⟩ <;>
    rcases h' with ⟨i, j, hn', he', hz', hl', hr', hs'⟩ | ⟨i, hz', _, _, hs'⟩
  · rw [hs, hs']
    rcases L.chords_meet hn hn' he he' hz hz' hl hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Set.pair_comm]
  · exact (L.no_link hn he hz hl hr hz').elim
  · exact (L.no_link hn' he' hz' hl' hr' hz).elim
  · rcases L.links_meet hz hz' with rfl | ha
    · exact hs.trans hs'.symm
    · exact (hr ha.2).elim

private theorem clean_core (L : Layout a) : Clean (core a) L.point := by
  refine ⟨L.injective, ?_, ?_⟩
  · intro u v w h hz
    by_contra! hn
    exact L.no_vertex (L.classify h hz (L.injective.ne hn.1) (L.injective.ne hn.2))
  · intro u v x y h h' hn z hz hz'
    by_contra! he
    have hi := L.classify h hz he.1 he.2
    have no (w) : z ≠ L.point w := by rintro rfl; exact L.no_vertex hi
    exact hn (L.unique hi (L.classify h' hz' (no x) (no y)))

end Layout

/-- Replacing each vertex of a finite drawn graph by its port triangle, adding one
center for each edge and one for each free port, preserves the drawing conditions. -/
theorem drawn_core {V : Type} [Finite V] {G : SimpleGraph V} {c b : ℕ}
    (a : Wiring G c b) (h : Drawn G) : Drawn (core a) := by
  obtain ⟨f, hf⟩ := drawn_iff_clean.mp h
  obtain ⟨r, hr, hsep, hfar⟩ := hf.clearance
  obtain ⟨d, hu, hi, hd⟩ := directions f
  obtain ⟨g, hg⟩ := locate a f d r
  let L : Layout a := ⟨f, hf, r, hr, hsep, hfar, d, hu, hi, hd, g, hg⟩
  exact drawn_iff_clean.mpr ⟨L.point, L.clean_core⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanar.Hardness
