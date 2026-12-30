/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.SliceWitness
public import MathlibExt.Geometry.MotionIncidences.MotionFamily
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting motion lines on surfaces of degree at most two

For a nonzero form of degree at most two containing a motion line,
choose a pair where its value on the slice is nonzero. Fixing the second
coordinate of this pair gives a polynomial with at most two roots in
the first coordinate. For every first coordinate outside those roots,
at most two choices of second coordinate can give a zero on the slice.
-/

namespace MathlibExt.Geometry.MotionIncidences

local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "Poly" => MvPolynomial (Fin 4) ℝ

variable {F : Poly} {d : ℕ}

private theorem roots (h : F.IsHomogeneous d) (T : Finset P) (f : P → ℂ)
    (hf : Function.Injective f) (g : ℂ → Fin 4 → ℂ)
    (hg : ∃ u v : Fin 4 → ℂ, ∀ t, g t = u + t • v)
    (t : ℂ) (ht : MvPolynomial.aeval (g t) F ≠ 0)
    (hz : ∀ p ∈ T, MvPolynomial.aeval (g (f p)) F = 0) : T.card ≤ d := by
  classical
  obtain ⟨u, v, hg⟩ := hg
  let H := MvPolynomial.map (algebraMap ℝ ℂ) F
  have he (z : ℂ) : MvPolynomial.eval (u + z • v) H = MvPolynomial.aeval (g z) F := by
    rw [hg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  have hn : ¬∀ z : ℂ, MvPolynomial.eval (u + z • v) H = 0 := by
    intro e
    exact ht ((he t).symm.trans (e t))
  obtain ⟨R, hr, hm⟩ := affine_roots (h.map (algebraMap ℝ ℂ)) u v hn
  exact (Finset.card_le_card_of_injOn f
    (fun p hp => hm _ ((he _).trans (hz p hp))) hf.injOn).trans hr

private theorem grid (A : Finset P) (h : F.IsHomogeneous d)
    {z w : ℂ} (hw : MvPolynomial.aeval (slice z w) F ≠ 0) :
    (pairs A (fun p q => Contains F (motion p q))).card ≤ 2 * d * A.card := by
  classical
  let R := fun p q => Contains F (motion p q)
  let B := traceOn A {p | MvPolynomial.aeval (slice (first p) w) F = 0}
  have hb : B.card ≤ d := by
    refine roots h B first coordinates_injective.1 (fun z => slice z w) ?_ z hw
      (fun _ h => (mem_traceOn.mp h).2)
    refine ⟨slice 0 w, ![1, Complex.I, 0, 0], fun t => ?_⟩
    funext i
    fin_cases i <;> simp [slice] <;> ring
  have hc (p) (hp : p ∈ A) : (neighbors A R p).card ≤ d + (if p ∈ B then A.card else 0) := by
    split
    · exact (Finset.card_le_card (show neighbors A R p ⊆ A from
        fun _ h => (mem_neighbors.mp h).1)).trans (Nat.le_add_left _ _)
    next hn =>
      rw [add_zero]
      refine roots h _ second coordinates_injective.2 (slice (first p)) ?_ w
        (fun e => hn (mem_traceOn.mpr ⟨hp, e⟩)) (fun _ h => slice_zero (mem_neighbors.mp h).2)
      refine ⟨slice (first p) 0, ![1, -Complex.I, 0, 0], fun t => ?_⟩
      funext i
      fin_cases i <;> simp [slice] ; ring
  rw [card_pairs]
  refine (Finset.sum_le_sum hc).trans ?_
  have hs : B ⊆ A := fun _ h => (mem_traceOn.mp h).1
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_id]
  nlinarith only [Nat.mul_le_mul_right A.card hb]

/-- A nonzero homogeneous real form of degree at most two contains
at most `4|A|` motion lines of a finite planar set `A`. -/
public theorem surface_bound (A : Finset P) (h : F.IsHomogeneous d)
    (hf : F ≠ 0) (hd : d ≤ 2) :
    (traceOn (motions A) {L | Contains F L}).card ≤ 4 * A.card := by
  refine (trace_motions _ _).trans ?_
  by_cases hn : ∃ p q, Contains F (motion p q)
  · obtain ⟨p, q, hl⟩ := hn
    obtain ⟨z, w, hw⟩ := slice_witness h hf hd hl
    exact (grid A h hw).trans (Nat.mul_le_mul_right _ (by omega))
  · rw [Finset.eq_empty_of_forall_notMem (fun p hp => hn ⟨p.1, p.2, (mem_pairs.mp hp).2.2⟩)]
    exact Nat.zero_le _

end MathlibExt.Geometry.MotionIncidences
