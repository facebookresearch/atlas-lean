/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.GenericDrawing
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! # Enclosing a finite configuration by a triangle -/

namespace PlanarQueueNumber.Geometry

open SimpleGraph Filter
open scoped Topology

/-- **Strict enclosure.** A point lies strictly to the left of each of the three cyclic sides of
the triangle. -/
@[expose] public def Inside (c : Fin 3 → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ i, 0 < orient (c i) (c (i + 1)) p

private theorem orient_interp {u v a b p : ℝ × ℝ} {t : ℝ}
    (hx : p.1 = a.1 + t * (b.1 - a.1)) (hy : p.2 = a.2 + t * (b.2 - a.2)) :
    orient u v p = (1 - t) * orient u v a + t * orient u v b := by
  unfold orient
  rw [hx, hy]
  ring

/-- **Convexity of the triangle interior.** The closed segment between two strictly interior
points lies strictly inside the triangle. -/
public theorem inside_segment {c : Fin 3 → ℝ × ℝ} {a b p : ℝ × ℝ}
    (ha : Inside c a) (hb : Inside c b) (hp : p ∈ Segment a b) : Inside c p := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  intro i
  rw [orient_interp hx hy]
  obtain h | rfl := lt_or_eq_of_le ht
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') (ha i).le) (mul_pos h (hb i))
  · simpa using ha i

private theorem orient_zero_on_side {a b p : ℝ × ℝ} (hp : p ∈ Segment a b) : orient a b p = 0 := by
  obtain ⟨t, _, _, hx, hy⟩ := hp
  rw [orient_interp hx hy]
  unfold orient
  ring

-- A strictly interior point cannot lie on any side of the enclosing triangle.
public theorem Inside.not_on_side {c : Fin 3 → ℝ × ℝ} {p : ℝ × ℝ} (hp : Inside c p)
    {i j : Fin 3} (hij : i ≠ j) : p ∉ Segment (c i) (c j) := by
  have alt : ∀ a b : Fin 3, a ≠ b → a + 1 = b ∨ b + 1 = a := by decide
  rcases alt i j hij with h | h
  · rw [← h]
    exact fun he => (hp i).ne' (orient_zero_on_side he)
  · rw [segment_rev, ← h]
    exact fun he => (hp j).ne' (orient_zero_on_side he)

private noncomputable def corners (r : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(-r, -r), (3 * r, -r), (-r, 3 * r)]

private theorem box_inside {r x y : ℝ} (hr : 0 < r) (hx : |x| < r) (hy : |y| < r) :
    Inside (corners r) (x, y) := by
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  have h₀ : 0 < 4 * r * (y + r) := mul_pos (by linarith) (by linarith)
  have h₁ : 0 < 4 * r * (2 * r - x - y) := mul_pos (by linarith) (by linarith)
  have h₂ : 0 < 4 * r * (x + r) := mul_pos (by linarith) (by linarith)
  intro i
  fin_cases i <;> simp [corners, orient, Fin.isValue] <;> linarith

/-- **Enclosing a finite placement.** Every finite family of points lies strictly inside some
counterclockwise triangle. -/
public theorem exists_enclosing {V : Type*} [Finite V] (f : V → ℝ × ℝ) :
    ∃ c : Fin 3 → ℝ × ℝ, 0 < orient (c 0) (c 1) (c 2) ∧ ∀ v, Inside c (f v) := by
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun v => max |(f v).1| |(f v).2|
  let r := max 0 m + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left 0 m]
  have hmr : m < r := by dsimp [r]; linarith [le_max_right 0 m]
  refine ⟨corners r, ?_, fun v => ?_⟩
  · simp [corners, orient]
    linarith
  · have h := hm (Set.mem_range_self v)
    exact box_inside hr ((le_max_left ..).trans_lt (h.trans_lt hmr))
      ((le_max_right ..).trans_lt (h.trans_lt hmr))

/-- **Stability of enclosure.** Small simultaneous motions of the vertices and triangle preserve
strict enclosure. -/
public theorem enclosing_near {V : Type*} [Finite V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    (hpos : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (h : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v))) : ∀ᶠ g in 𝓝 f,
      0 < orient (g (.inr 0)) (g (.inr 1)) (g (.inr 2)) ∧ ∀ v, Inside (g ∘ Sum.inr) (g (.inl v)) :=
        by
  have pos (u v w : V ⊕ Fin 3) (hz : 0 < orient (f u) (f v) (f w)) :
      ∀ᶠ g in 𝓝 f, 0 < orient (g u) (g v) (g w) := by
    have hc : Continuous (fun g : V ⊕ Fin 3 → ℝ × ℝ => orient (g u) (g v) (g w)) := by
      unfold orient
      fun_prop
    exact hc.continuousAt (Ioi_mem_nhds hz)
  exact (pos _ _ _ hpos).and (eventually_all.mpr fun v =>
    eventually_all.mpr fun i => pos _ _ _ (h v i))

end PlanarQueueNumber.Geometry
