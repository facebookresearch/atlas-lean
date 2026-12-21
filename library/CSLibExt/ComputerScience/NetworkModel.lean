/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.RateAllocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry of feasible rate allocations

This module proves `NetworkModel.feasible_geometry`. The coordinate and capacity inequalities
form one finite family of halfspaces. Extreme points are determined by their active constraints,
so they form a finite set; boundedness and Krein–Milman then give a finite convex hull.
The theorem also supplies positive feasible rates and invariance of link loads when an unused
source's rate is replaced by any nonnegative value. Neither index set must be nonempty.

Source: J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*,
EPFL, version of 1 November 2021, §1.2.1, paragraph “Network model”, for the model; the
statements here are consequences of that model, not results stated in that paragraph.
-/

@[expose] public section

namespace NetworkModel

open Cslib.Algorithms.Networking
open scoped Matrix

private theorem finite_halfspaces {L S : ℕ} (N : RateNetwork L S) :
    ∃ (m : ℕ) (f : Fin m → (Fin S → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      N.feasible = ⋂ i, {x | f i x ≤ b i} := by
  refine ⟨S + L, Fin.addCases (fun s => -(LinearMap.proj (R := ℝ) s))
    (fun l => LinearMap.proj l ∘ₗ Matrix.mulVecLin N.routing),
    Fin.addCases (fun _ => 0) N.capacity, ?_⟩
  ext x
  simp [N.mem_feasible_iff, Fin.forall_fin_add, Matrix.mulVec, dotProduct]

private theorem finite_extremePoints {S m : ℕ}
    (f : Fin m → (Fin S → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ) :
    (⋂ i, {x | f i x ≤ b i}).extremePoints ℝ |>.Finite := by
  classical
  let P : Set (Fin S → ℝ) := ⋂ i, {x | f i x ≤ b i}
  have memP (x : Fin S → ℝ) : x ∈ P ↔ ∀ i, f i x ≤ b i := by
    simp [P]
  refine Set.Finite.of_injOn (f := fun x => {i | f i x = b i})
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  intro x hx y hy hxy
  have hfx := (memP x).1 hx.1
  let d (i : Fin m) : ℝ :=
    if f i x = b i then 1 else (b i - f i x) / (|f i x - f i y| + 1)
  have hd (i : Fin m) : 0 < d i := by
    dsimp [d]
    split_ifs with hi
    · exact zero_lt_one
    · exact div_pos (sub_pos.2 (lt_of_le_of_ne (hfx i) hi))
        (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ d i := by
    rcases isEmpty_or_nonempty (Fin m) with h | h
    · exact ⟨1, zero_lt_one, fun i => isEmptyElim i⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
      exact ⟨d i, hd i, fun j => hi j (Finset.mem_univ j)⟩
  let z := x + ε • (x - y)
  have hz : z ∈ P := by
    apply (memP z).2
    intro i
    have hzval : f i z = f i x + ε * (f i x - f i y) := by
      simp [z]
    rw [hzval]
    by_cases hi : f i x = b i
    · have hyi : f i y = b i := (Set.ext_iff.mp hxy i).1 hi
      simp [hi, hyi]
    · have he := hεd i
      dsimp [d] at he
      rw [ite_eq_right hi] at he
      have hden : 0 < |f i x - f i y| + 1 :=
        add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
      have hbound := (le_div_iff₀ hden).1 he
      have habs : f i x - f i y ≤ |f i x - f i y| + 1 :=
        (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
      have hmul := mul_le_mul_of_nonneg_left habs hε.le
      linarith
  have hden : 0 < 1 + ε := add_pos zero_lt_one hε
  have hseg : x ∈ openSegment ℝ y z := by
    refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hε hden,
      div_pos zero_lt_one hden, ?_, ?_⟩
    · field_simp; ring
    · ext s
      simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
  exact (hx.2 hy.1 hz hseg).symm

/-- **Geometry of the feasible rate allocations.** For a rate network `N` (finitely many
sources and links, strictly positive capacities, nonnegative real routing coefficients), the
feasible set `N.feasible` is convex and is an intersection of finitely many closed linear
half-spaces. If every source's route is nonempty, it is bounded and is the convex hull of
finitely many allocations. It contains an allocation with every source rate strictly
positive. A source with empty route can be assigned any nonnegative rate in any feasible
allocation without changing the link loads `N.routing *ᵥ x`. The finite index sets may be
empty.

Source: J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*,
EPFL, version of 1 November 2021, §1.2.1, paragraph “Network model”, for the model; the
statements here are consequences of that model, not results stated in that paragraph. -/
public theorem feasible_geometry {L S : ℕ} (N : RateNetwork L S) :
    Convex ℝ N.feasible ∧
    (∃ (m : ℕ) (f : Fin m → (Fin S → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
      N.feasible = ⋂ i, {x | f i x ≤ b i}) ∧
    ((∀ s, (N.route s).Nonempty) →
      Bornology.IsBounded N.feasible ∧
        ∃ V : Finset (Fin S → ℝ), N.feasible = convexHull ℝ (V : Set (Fin S → ℝ))) ∧
    (∃ x ∈ N.feasible, ∀ s, 0 < x s) ∧
    (∀ s, N.route s = ∅ → ∀ x ∈ N.feasible, ∀ r : ℝ, 0 ≤ r →
      Function.update x s r ∈ N.feasible ∧
        N.routing *ᵥ Function.update x s r = N.routing *ᵥ x)
    := by
  classical
  obtain ⟨m, f, b, hP⟩ := finite_halfspaces N
  refine ⟨N.convex_feasible, ⟨m, f, b, hP⟩, ?_, ?_, ?_⟩
  · intro hroutes
    have hb := N.isBounded_feasible_iff.2 hroutes
    have hclosed : IsClosed N.feasible := by
      rw [hP]
      exact isClosed_iInter fun i =>
        isClosed_le (f i).continuous_of_finiteDimensional continuous_const
    have hc := Metric.isCompact_of_isClosed_isBounded hclosed hb
    have hv : (N.feasible.extremePoints ℝ).Finite := by
      rw [hP]
      exact finite_extremePoints f b
    refine ⟨hb, hv.toFinset, ?_⟩
    rw [hv.coe_toFinset, ← (hv.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact (closure_convexHull_extremePoints hc N.convex_feasible).symm
  · obtain ⟨r, hr, hx⟩ := N.exists_pos_const_mem_feasible
    exact ⟨fun _ => r, hx, fun _ => hr⟩
  · intro s hs x hx r hr
    refine ⟨N.update_mem_feasible_of_route_empty hx hs hr, ?_⟩
    have hzero (l : Fin L) : N.routing l s = 0 := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (N.routing_nonneg l s)
      have hm : l ∈ N.route s := N.mem_route_iff.2 h
      exact (hs ▸ hm).elim
    ext l
    change (∑ j, N.routing l j * Function.update x s r j) = ∑ j, N.routing l j * x j
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = s
    · simp [hj, hzero l]
    · rw [Function.update_of_ne hj]

end NetworkModel
