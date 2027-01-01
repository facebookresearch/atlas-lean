/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.SegmentMotion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! # General position in every neighborhood of a finite planar placement -/

namespace PlanarQueueNumber.Geometry

open Polynomial Filter
open scoped Topology

private theorem eventually_eval_ne {p : ℝ[X]} (h : p.eval 1 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), p.eval t ≠ 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  exact nhdsNE_le_cofinite 0 (finite_setOfPred_isRoot hp).compl_mem_cofinite

private theorem parabola_ne {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient (a, a ^ 2) (b, b ^ 2) (c, c ^ 2) ≠ 0 := by
  have he : orient (a, a ^ 2) (b, b ^ 2) (c, c ^ 2) = (b - a) * (c - a) * (c - b) := by
    unfold orient
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

private noncomputable def lin (a b : ℝ) : ℝ[X] := C a + X * C (b - a)

private theorem lin_at_end (a b : ℝ) : (lin a b).eval 1 = b := by simp [lin]

private theorem lin_at_start (a b : ℝ) : (lin a b).eval 0 = a := by simp [lin]

/-- **General position by a small perturbation.** Every neighborhood of a finite labeled placement
in the plane contains an injective placement with no three distinct labels collinear. -/
public theorem general_position_in_nhds {V : Type*} [Finite V] (f : V → ℝ × ℝ)
    {U : Set (V → ℝ × ℝ)} (hU : U ∈ 𝓝 f) : ∃ g ∈ U, Function.Injective g ∧
    ∀ u v w, u ≠ v → u ≠ w → v ≠ w → orient (g u) (g v) (g w) ≠ 0 := by
  let finiteV : Fintype V := Fintype.ofFinite V
  let i (v : V) : ℝ := ((Fintype.equivFin V v).val : ℕ)
  have hi : Function.Injective i := by
    intro a b h
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    exact_mod_cast (show ((Fintype.equivFin V a).val : ℝ) = (Fintype.equivFin V b).val from h)
  let x v := lin (f v).1 (i v)
  let y v := lin (f v).2 (i v ^ 2)
  let g (t : ℝ) (v : V) := ((x v).eval t, (y v).eval t)
  have hg : Continuous g := continuous_pi fun v => (x v).continuous.prodMk (y v).continuous
  have hg0 : g 0 = f := by ext v <;> simp [g, x, y, lin_at_start]
  have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ∈ U := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hg.continuousAt (hg0 ▸ hU)
  have hpairs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ u v, u ≠ v → (g t u).1 ≠ (g t v).1 := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
    by_cases huv : u = v
    · exact Eventually.of_forall fun _ h => (h huv).elim
    have h : ((x u - x v).eval 1) ≠ 0 := by
      simpa [x, lin_at_end] using sub_ne_zero.mpr (hi.ne huv)
    filter_upwards [eventually_eval_ne h] with t ht _
    exact sub_ne_zero.mp (by simpa [g] using ht)
  have htriples : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
      orient (g t u) (g t v) (g t w) ≠ 0 := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun v => eventually_all.mpr fun w => ?_
    by_cases huv : u = v
    · exact Eventually.of_forall fun _ h => (h huv).elim
    by_cases huw : u = w
    · exact Eventually.of_forall fun _ _ h => (h huw).elim
    by_cases hvw : v = w
    · exact Eventually.of_forall fun _ _ _ h => (h hvw).elim
    let p := (x v - x u) * (y w - y u) - (y v - y u) * (x w - x u)
    have h : p.eval 1 ≠ 0 := by
      simpa [orient, p, x, y, lin_at_end] using parabola_ne (hi.ne huv) (hi.ne huw) (hi.ne hvw)
    filter_upwards [eventually_eval_ne h] with t ht _ _ _
    simpa [p, g, orient] using ht
  obtain ⟨t, ht, hp, htr⟩ := (hnear.and (hpairs.and htriples)).exists
  exact ⟨g t, ht, fun a b he => by_contra fun h => hp a b h (congrArg Prod.fst he), htr⟩

end PlanarQueueNumber.Geometry
