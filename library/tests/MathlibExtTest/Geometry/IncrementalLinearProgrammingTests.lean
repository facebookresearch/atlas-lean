/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.IncrementalLinearProgramming
import MathlibExt.Geometry.LinearProgrammingHalfspace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Incremental linear programming tests

Maximize `x` subject to `x ≤ 2`, then insert `x ≤ 1`. Neither feasible ray is bounded
as a set, but both objectives have finite, unique maxima. Compute the optima and active
constraints directly, then apply the source-shaped theorem to the same data. Duplicating the old
constraint gives two tight indices at the old maximum; the local theorem still applies.
-/

namespace MathlibExt.Geometry.LinearProgramming

open Set

private def bound (j : Fin 2) : ℝ := if j = 0 then 2 else 1

private def point (r : ℝ) : Fin 1 → ℝ := fun _ => r

private def feasible (s : Set (Fin 2)) : Set (Fin 1 → ℝ) :=
  ⋂ j ∈ s, {x | x 0 ≤ bound j}

private lemma dot_one : dotProduct (fun _ : Fin 1 => (1 : ℝ)) = fun x => x 0 := by
  funext x
  simp [dotProduct]

private lemma eq_point {x : Fin 1 → ℝ} {r : ℝ} (h : x 0 = r) : x = point r := by
  funext j
  fin_cases j
  exact h

-- A strictly smallest right-hand side specifies the sole active constraint.
private lemma endpoint {s : Set (Fin 2)} {k : Fin 2} (hk : k ∈ s)
    (hstrict : ∀ j ∈ s, j ≠ k → bound k < bound j) :
    let p := point (bound k)
    p ∈ feasible s ∧ IsMaxOn (· 0) (feasible s) p ∧
      (∀ x ∈ feasible s, IsMaxOn (· 0) (feasible s) x → x = p) ∧
      p ∈ (feasible s).extremePoints ℝ ∧ {j ∈ s | p 0 = bound j}.ncard = 1 := by
  intro p
  have hp : p ∈ feasible s := mem_iInter₂.2 fun j hj => by
    by_cases e : j = k
    · subst j
      exact le_refl (bound k)
    · exact (hstrict j hj e).le
  have hle (x : Fin 1 → ℝ) (hx : x ∈ feasible s) : x 0 ≤ p 0 := mem_iInter₂.1 hx k hk
  have hmax : IsMaxOn (· 0) (feasible s) p := isMaxOn_iff.2 hle
  refine ⟨hp, hmax, fun x hx hm => eq_point (le_antisymm (hle x hx) (isMaxOn_iff.mp hm p hp)), ?_, ?_⟩
  · refine mem_extremePoints_iff_left.2 ⟨hp, fun x hx y hy hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hsum⟩ := hseg
    have hsum₀ : a * x 0 + b * y 0 = p 0 := congrFun hsum 0
    apply eq_point
    change x 0 = p 0
    by_contra hne
    have hlt : x 0 < p 0 := lt_of_le_of_ne (hle x hx) hne
    have hsum_lt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
      (mul_le_mul_of_nonneg_left (hle y hy) hb.le)
    rw [hsum₀, ← add_mul, hab, one_mul] at hsum_lt
    exact (lt_irrefl _ hsum_lt)
  · have he : {j ∈ s | p 0 = bound j} = {k} := by
      ext j
      refine ⟨fun ⟨hj, heq⟩ => ?_, ?_⟩
      · refine mem_singleton_iff.mpr ?_
        by_contra hne
        exact (hstrict j hj hne).ne heq
      · intro hj
        obtain rfl := mem_singleton_iff.mp hj
        exact ⟨hk, rfl⟩
    rw [he, ncard_singleton]

private lemma old_endpoint :
    point 2 ∈ feasible (Iio (1 : Fin 2)) ∧ IsMaxOn (· 0) (feasible (Iio (1 : Fin 2))) (point 2) ∧
      (∀ x ∈ feasible (Iio (1 : Fin 2)), IsMaxOn (· 0) (feasible (Iio (1 : Fin 2))) x →
        x = point 2) := by
  obtain ⟨hm, hmax, huniq, _, _⟩ := endpoint (s := Iio (1 : Fin 2)) (k := 0) (by decide) (by
    intro j hj hne
    fin_cases j
    · exact (hne rfl).elim
    · have h : (1 : Fin 2) < 1 := mem_Iio.mp hj
      exact (lt_irrefl _ h).elim)
  exact ⟨hm, hmax, huniq⟩

private lemma new_endpoint :
    point 1 ∈ feasible (Iic (1 : Fin 2)) ∧ IsMaxOn (· 0) (feasible (Iic (1 : Fin 2))) (point 1) ∧
      (∀ x ∈ feasible (Iic (1 : Fin 2)), IsMaxOn (· 0) (feasible (Iic (1 : Fin 2))) x →
        x = point 1) := by
  obtain ⟨hm, hmax, huniq, _, _⟩ := endpoint (s := Iic (1 : Fin 2)) (k := 1) (by decide)
    (by intro j _ hne; fin_cases j <;> first | exact (hne rfl).elim | norm_num [bound])
  exact ⟨hm, hmax, huniq⟩

-- Independently, the old optimum is cut off and every new optimum has coordinate exactly `1`.
example : point 2 ∉ feasible (Iic (1 : Fin 2)) ∧
    ∀ x ∈ feasible (Iic (1 : Fin 2)), IsMaxOn (· 0) (feasible (Iic (1 : Fin 2))) x → x 0 = 1 := by
  refine ⟨fun hx => ?_, fun x hx hm => congrFun (new_endpoint.2.2 x hx hm) 0⟩
  have h : (2 : ℝ) ≤ 1 := mem_iInter₂.1 hx 1 (mem_Iic.mpr le_rfl)
  norm_num at h

private lemma regular_fixture (s : Set (Fin 2)) (hfirst : {j | j.val < 1} ⊆ s) :
    BddAbove ((fun x : Fin 1 → ℝ => x 0) '' feasible s) ∧
      ((feasible s).Nonempty → ∃! x, x ∈ feasible s ∧ IsMaxOn (· 0) (feasible s) x) ∧
      ∀ x ∈ feasible s, IsMaxOn (· 0) (feasible s) x →
        x ∈ (feasible s).extremePoints ℝ ∧ {j ∈ s | x 0 = bound j}.ncard = 1 := by
  classical
  obtain ⟨k, hk, hstrict⟩ : ∃ k ∈ s, ∀ j ∈ s, j ≠ k → bound k < bound j := by
    by_cases h : (1 : Fin 2) ∈ s
    · refine ⟨1, h, fun j _ hne => ?_⟩
      fin_cases j <;> first | exact (hne rfl).elim | norm_num [bound]
    · refine ⟨0, hfirst (by decide), fun j hj hne => ?_⟩
      fin_cases j <;> first | exact (hne rfl).elim | exact (h hj).elim
  obtain ⟨hp, hmax, hunique, hvert, hcount⟩ := endpoint hk hstrict
  refine ⟨hmax.bddAbove, fun _ => ⟨_, ⟨hp, hmax⟩, fun x hx => hunique x hx.1 hx.2⟩, ?_⟩
  intro x hx hm
  rw [hunique x hx hm]
  exact ⟨hvert, hcount⟩

-- Client: the theorem recovers an attained optimum on the new boundary with all hypotheses.
example : ∃ x ∈ feasible (Iic (1 : Fin 2)), IsMaxOn (· 0) (feasible (Iic (1 : Fin 2))) x ∧
    x 0 = 1 := by
  have hnormal (j : Fin 2) : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num at this
  have result := dot_product_eq_of_violated_constraint (fun _ _ => 1) bound (fun _ => 1)
    (i := 1) (by decide) hnormal (point 2)
  simp only [dot_one] at result
  obtain ⟨x, hx, hmax, htight, _⟩ :=
    result regular_fixture old_endpoint.1 old_endpoint.2.1 (by norm_num [bound, point])
      ⟨point 1, new_endpoint.1⟩
  exact ⟨x, hx, hmax, htight⟩

private def repeatedBound (j : Fin 3) : ℝ := if j = 2 then 1 else 2

private def repeatedPrior : Set (Fin 1 → ℝ) :=
  ⋂ j ∈ Iio (2 : Fin 3), {x | x 0 ≤ repeatedBound j}

private lemma mem_repeatedPrior {x : Fin 1 → ℝ} : x ∈ repeatedPrior ↔ x 0 ≤ 2 := by
  refine ⟨fun hx => mem_iInter₂.1 hx 0 (by decide), fun hx => mem_iInter₂.2 fun j hj => ?_⟩
  have hjne : j ≠ 2 := (mem_Iio.mp hj).ne
  change x 0 ≤ repeatedBound j
  rw [repeatedBound, ite_eq_right hjne]
  exact hx

private lemma repeated_bound_last : repeatedBound 2 = 1 := rfl

private lemma repeated_old_max : IsMaxOn (· 0) repeatedPrior (point 2) :=
  isMaxOn_iff.2 fun _ hx => mem_repeatedPrior.1 hx

-- Independent check: the old maximizer has two tight indices, so the global hypothesis fails.
example : ¬ (∀ x ∈ repeatedPrior, IsMaxOn (· 0) repeatedPrior x →
    {j ∈ Iio (2 : Fin 3) | x 0 = repeatedBound j}.ncard = 1) := by
  have hset : {j ∈ Iio (2 : Fin 3) | point 2 0 = repeatedBound j} = ({0, 1} : Set (Fin 3)) := by
    ext j
    fin_cases j <;> norm_num [mem_Iio, Fin.lt_def, repeatedBound, point]
  have hcount : {j ∈ Iio (2 : Fin 3) | point 2 0 = repeatedBound j}.ncard = 2 := by
    rw [hset, ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  intro h
  have hbad := h (point 2) (mem_repeatedPrior.2 (le_refl 2)) repeated_old_max
  rw [hcount] at hbad
  omega

-- Client with two copies of `x ≤ 2`, followed by `x ≤ 1`.
example : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ point 1 = repeatedBound 2 := by
  have hconv : Convex ℝ repeatedPrior := by
    have he : repeatedPrior = {x | x 0 ≤ 2} := Set.ext fun _ => mem_repeatedPrior
    rw [he]
    exact (convex_Iic (𝕜 := ℝ) (2 : ℝ)).linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  have hold : point 2 ∈ repeatedPrior := mem_repeatedPrior.2 (le_refl 2)
  have hle (x : Fin 1 → ℝ) (hx : x ∈ repeatedPrior ∩ {x | x 0 ≤ repeatedBound 2}) :
      x 0 ≤ point 1 0 := by
    have h : x 0 ≤ repeatedBound 2 := hx.2
    rwa [repeated_bound_last] at h
  have hnewMax : IsMaxOn (· 0) (repeatedPrior ∩ {x | x 0 ≤ repeatedBound 2}) (point 1) :=
    isMaxOn_iff.2 hle
  have result := dot_product_eq_of_isMaxOn_inter_halfspace hconv (fun _ => 1) (fun _ => 1)
    (b := repeatedBound 2) (old := point 2) (new := point 1)
  simp only [dot_one] at result
  rw [dot_one]
  refine result hold repeated_old_max (fun x hx hm => ?_) (by norm_num [repeatedBound, point])
    ⟨mem_repeatedPrior.2 (by norm_num [point]), by norm_num [repeatedBound, point]⟩ hnewMax
  exact eq_point (le_antisymm (mem_repeatedPrior.1 hx) (isMaxOn_iff.mp hm _ hold))

#print axioms dot_product_eq_of_isMaxOn_inter_halfspace
#print axioms dot_product_eq_of_violated_constraint

end MathlibExt.Geometry.LinearProgramming
