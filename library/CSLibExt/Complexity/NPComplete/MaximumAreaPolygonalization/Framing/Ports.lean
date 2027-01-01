/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Framing.Bounds
import Mathlib.Tactic.Ring

/-!
# Distinct port tags and directions on a board
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing

open PartitionIntoFourCyclesPlanar (stretch)
open FlipDistancePointSetTriangulation.Hardness (parabola)

variable {ι : Type} {d : Drawing} {s : ι → Site} {adj : ι → ι → Prop} {r : ι}

/-- Either member of the pair at a pin, in real coordinates. -/
def Pin.vertex (a : Pin d s) (u : Bool) : ℝ × ℝ := Tiles.pt (twin d.bound a.mark u)

/-- The list of slots has no repetitions at any site or scale. -/
theorem slots (b : ℕ) (x : Site) : ((ports b x).map Port.slot).Nodup := by
  cases ho : x.other <;> simp [ports, ho]

/-- Every site at every scale lists at least one port. -/
theorem has_port (b : ℕ) (x : Site) : ∃ p, p ∈ ports b x := by
  cases ho : x.other <;> simp [ports, ho]

private theorem indexed (h : Board d s adj r) :
    Function.Injective (fun i => index d.bound (s i).pos) := by
  intro i j hij
  dsimp only [index] at hij
  have hi := abs_le.mp (h.bounded i).2
  have hj := abs_le.mp (h.bounded j).2
  have hn := h.large
  have he : (s i).pos.1 = (s j).pos.1 := by
    by_contra hne
    have hu := mul_le_mul_of_nonneg_left (Int.one_le_abs (sub_ne_zero.mpr hne))
      (show 0 ≤ 2 * (d.bound : ℤ) by positivity)
    rw [mul_one, ← abs_of_nonneg (show 0 ≤ 2 * (d.bound : ℤ) by positivity)] at hu
    rw [← abs_mul, mul_sub] at hu
    rw [abs_of_nonneg (show 0 ≤ 2 * (d.bound : ℤ) by positivity)] at hu
    exact hu.not_gt (abs_lt.mpr ⟨by omega, by omega⟩)
  rw [he] at hij
  exact h.different (Prod.ext he (add_left_cancel hij))

private theorem coarse_inj (h : Board d s adj r) :
    Function.Injective (fun i => coarse d.bound (s i).pos) := by
  intro i j hij
  have hi := abs_le.mp (GapEstimates.index_bound h.large (site_box h i))
  have hj := abs_le.mp (GapEstimates.index_bound h.large (site_box h j))
  have hh := congrArg Prod.fst hij
  simp only [coarse, Prod.fst_add, mul, stretch, moment, parabola] at hh
  have hx : (s i).pos.1 = (s j).pos.1 := by
    by_contra hne
    have hu := mul_le_mul_of_nonneg_left (Int.one_le_abs (sub_ne_zero.mpr hne))
      (show 0 ≤ (d.bound : ℤ) ^ 40 by positivity)
    rw [mul_one, ← abs_of_nonneg (show 0 ≤ (d.bound : ℤ) ^ 40 by positivity)] at hu
    rw [← abs_mul, mul_sub] at hu
    have hn := h.large
    have := GapEstimates.step (n := d.bound) (by omega) (show 3 < 40 by decide)
    have : 0 < (d.bound : ℤ) ^ 3 := by positivity
    rw [abs_of_nonneg (show 0 ≤ (d.bound : ℤ) ^ 40 by positivity)] at hu
    exact hu.not_gt (abs_lt.mpr ⟨by omega, by omega⟩)
  rw [hx] at hh
  exact indexed h (add_left_cancel hh)

/-- With the scale estimates on a board, the tag uniquely identifies a pin. -/
theorem tag_inj (h : Board d s adj r) (he : Estimates d.bound (scale d.bound)) :
    Function.Injective (fun a : Pin d s => tag d.bound a.mark) := by
  rintro ⟨i, p, hp⟩ ⟨j, q, hq⟩ ht
  obtain ⟨hp₀, hp₂, _⟩ := (Pin.small ⟨i, p, hp⟩ h he.coarseBound).2.2.2
  obtain ⟨hq₀, hq₂, _⟩ := (Pin.small ⟨j, q, hq⟩ h he.coarseBound).2.2.2
  dsimp only [tag, Pin.mark] at ht hp₀ hp₂ hq₀ hq₂
  have hij : i = j := indexed h (by dsimp only; omega)
  subst j
  have hnd := slots d.bound (s i)
  have : p = q := (List.nodup_map_iff_inj_on (hnd.of_map _)).mp hnd p hp q hq (by omega)
  subst q
  rfl

private theorem port_ray {b : ℕ} {x : Site} {p : Port} (hp : p ∈ ports b x) :
    ∃ y ∈ neighbors x, p.ray = coarse b y - coarse b x.pos := by
  cases ho : x.other <;>
    simp only [ports, ho, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;> simp [neighbors, ho]

/-- Each pin of a board points along a nonzero coarse displacement
to an adjacent site distinct from its own. -/
theorem facing (h : Board d s adj r) (a : Pin d s) :
    ∃ j, adj a.site j ∧ a.site ≠ j ∧ a.port.ray ≠ (0, 0) ∧
      a.port.ray = coarse d.bound (s j).pos - coarse d.bound (s a.site).pos := by
  obtain ⟨y, hy, e⟩ := port_ray a.valid
  obtain ⟨j, rfl⟩ := h.listed _ _ hy
  have hn : a.site ≠ j := fun eq => (List.nodup_cons.mp (h.distinct _)).1 (eq ▸ hy)
  refine ⟨j, (h.edges _ _).mpr hy, hn, ?_, e⟩
  rw [e]
  exact sub_ne_zero.mpr ((coarse_inj h).ne hn.symm)

/-- Three pairwise different sites on a board with the scale estimates
give two coarse directions with nonzero determinant at the first site. -/
theorem independent (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    det (coarse d.bound (s j).pos - coarse d.bound (s i).pos)
      (coarse d.bound (s k).pos - coarse d.bound (s i).pos) ≠ 0 :=
  (he.coarseTurn _ _ _ (site_box h i) (site_box h j) (site_box h k)
    ((indexed h).ne hij) ((indexed h).ne hjk) ((indexed h).ne hki)).1

private theorem corner_det {r u v : Z} (hru : det r u ≠ 0) (huv : det u v ≠ 0) :
    let w := mul (2 * |det r v| + 1) u
    let l := mul 2 w + v
    let t := w + mul 2 v
    det r (l - (0, 0)) ≠ 0 ∧ det r (t - (0, 0)) ≠ 0 ∧
      det u ((0, 0) - l) ≠ 0 ∧ det u (t - l) ≠ 0 ∧
      det v ((0, 0) - t) ≠ 0 ∧ det v (l - t) ≠ 0 := by
  let k := 2 * |det r v| + 1
  have hk : 0 < k := by unfold k; positivity
  have hb : 2 * |det r v| < |k * det r u| := by
    rw [abs_mul, abs_of_pos hk]
    exact lt_of_lt_of_le (show 2 * |det r v| < k by unfold k; omega)
      (le_mul_of_one_le_right hk.le (Int.one_le_abs hru))
  have h₁ : 2 * (k * det r u) + det r v ≠ 0 := by
    rcases lt_abs.mp hb with h | h <;> have := abs_le.mp (le_refl |det r v|) <;> omega
  have h₂ : k * det r u + 2 * det r v ≠ 0 := by
    rcases lt_abs.mp hb with h | h <;> have := abs_le.mp (le_refl |det r v|) <;> omega
  have h₃ := mul_ne_zero hk.ne' huv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert h₁ using 1
    simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, mul, stretch, k]
    ring
  · convert h₂ using 1
    simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, mul, stretch, k]
    ring
  · convert neg_ne_zero.mpr huv using 1
    simp [det, mul, stretch]
    ring
  · convert huv using 1
    simp [det, mul, stretch]
    ring
  · convert h₃ using 1
    simp [det, mul, stretch, k]
    ring
  · convert neg_ne_zero.mpr h₃ using 1
    simp [det, mul, stretch, k]
    ring

private theorem offsets {b : ℕ} {x : Site} {p q : Port}
    (hp : p ∈ ports b x) (hq : q ∈ ports b x) (hne : p ≠ q)
    (hd : (x.pos :: neighbors x).Nodup)
    (hind : ∀ y ∈ neighbors x, ∀ z ∈ neighbors x, y ≠ z →
      det (coarse b y - coarse b x.pos) (coarse b z - coarse b x.pos) ≠ 0) :
    det p.ray (q.offset - p.offset) ≠ 0 := by
  cases ho : x.other with
  | terminal =>
    simp only [ports, ho, List.mem_singleton] at hp hq
    exact (hne (hp.trans hq.symm)).elim
  | bend a =>
    simp only [neighbors, ho, List.nodup_cons, List.mem_singleton] at hd
    have hru := hind x.wire (by simp [neighbors]) a (by simp [neighbors, ho]) hd.2.1
    simp only [ports, ho, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact (hne rfl).elim
    · convert hru using 1
      simp [det]
      ring
    · convert neg_ne_zero.mpr hru using 1
      simp [det]
      ring
    · exact (hne rfl).elim
  | corner a c =>
    simp only [neighbors, ho, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hd
    have hru := hind x.wire (by simp [neighbors]) a (by simp [neighbors, ho]) hd.2.1.1
    have huv := hind a (by simp [neighbors, ho]) c (by simp [neighbors, ho]) hd.2.2.1
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := corner_det hru huv
    simp only [ports, ho, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact h₁
    · exact h₂
    · exact h₃
    · exact (hne rfl).elim
    · exact h₄
    · exact h₅
    · exact h₆
    · exact (hne rfl).elim

/-- On a board with the scale estimates, two distinct pins at the same
site give a nonzero determinant of the first ray and the offset difference. -/
theorem offset_ne (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    {a c : Pin d s} (hne : a ≠ c) (hs : a.site = c.site) :
    det a.port.ray (c.port.offset - a.port.offset) ≠ 0 := by
  obtain ⟨i, p, hp⟩ := a
  obtain ⟨j, q, hq⟩ := c
  change i = j at hs
  subst j
  refine offsets hp hq (fun e => hne (by change p = q at e; subst q; rfl))
    (h.distinct i) ?_
  intro y hy z hz hyz
  obtain ⟨j, rfl⟩ := h.listed _ _ hy
  obtain ⟨k, rfl⟩ := h.listed _ _ hz
  have hn := (List.nodup_cons.mp (h.distinct i)).1
  exact independent h he (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Framing
