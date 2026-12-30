/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.Potential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The functionals of the law of large numbers

With `X` free half-edges out of `N`, set `θ = √(X / N)`. The proof compares the number of
susceptible vertices with `k` half-edges with a multiple of `θ ^ k`, and `inertPot`, the total
weight of the free half-edges minus `γ`, with a multiple of `θ`. This file shows that the potentials
`devPot` for the excess of the two functionals over these multiples are superharmonic for the
epidemic with its matching revealed, under the conditions of `revealGen_devPot_suscDeg_le` and
`revealGen_devPot_inertPot_le`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset

/-! ### The scaling factor -/

/-- The scaling factor `(X / N) ^ (-k / 2)`, for `X > 0` free half-edges out of `N`. -/
noncomputable def scale (N : ℕ) (k X : ℕ) : ℝ := (√((X : ℝ) / N))⁻¹ ^ k

section Scale

variable {N k X : ℕ}

private theorem scale_pos (hN : 0 < N) (hX : 0 < X) : 0 < scale N k X := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < X := by exact_mod_cast hX
  exact pow_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) k

/-- For `N > 0` and `0 < Y ≤ X`, the scaling factor at `X` is at most the one at `Y`. -/
theorem scale_le_scale (hN : 0 < N) {Y : ℕ} (hY : 0 < Y) (hYX : Y ≤ X) :
    scale N k X ≤ scale N k Y := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < Y := by exact_mod_cast hY
  refine pow_le_pow_left₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_anti₀ ?_ ?_) k
  · exact Real.sqrt_pos.2 (by positivity)
  · exact Real.sqrt_le_sqrt (by gcongr)

private theorem scale_sub_two_mul_le (hN : 0 < N) (hX : 2 < X) :
    scale N k (X - 2) * (1 - (k : ℝ) / ((X : ℝ) - 1)) ≤ scale N k X := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (2 : ℝ) < X := by exact_mod_cast hX
  have h3 : (0 : ℝ) < (X : ℝ) - 1 := by linarith
  have hcast : ((X - 2 : ℕ) : ℝ) = (X : ℝ) - 2 := by
    rw [Nat.cast_sub hX.le]; norm_num
  have h4 : 0 < √(((X : ℝ) - 2) / N) := Real.sqrt_pos.2 (div_pos (by linarith) h1)
  have h5 : 0 < √((X : ℝ) / N) := Real.sqrt_pos.2 (by positivity)
  have h6 : (√(((X : ℝ) - 2) / N))⁻¹ * (1 - 1 / ((X : ℝ) - 1)) ≤ (√((X : ℝ) / N))⁻¹ := by
    rw [inv_mul_le_iff₀ h4, ← div_eq_mul_inv, le_div_iff₀ h5]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ h1.le
    have h8 : (1 - 1 / ((X : ℝ) - 1)) ^ 2 * X = ((X : ℝ) - 2) ^ 2 * X / ((X : ℝ) - 1) ^ 2 := by
      field_simp
      ring
    rw [h8, div_le_iff₀ (by positivity)]
    nlinarith
  have h7 : (1 : ℝ) - k / ((X : ℝ) - 1) ≤ (1 - 1 / ((X : ℝ) - 1)) ^ k := by
    have h8 := one_add_mul_le_pow (a := -(1 / ((X : ℝ) - 1))) (by
      have : 1 / ((X : ℝ) - 1) ≤ 1 := by rw [div_le_one h3]; linarith
      linarith) k
    calc (1 : ℝ) - k / ((X : ℝ) - 1) = 1 + k * -(1 / ((X : ℝ) - 1)) := by ring
      _ ≤ _ := h8
      _ = _ := by ring
  have h9 : 0 ≤ 1 - 1 / ((X : ℝ) - 1) := by
    have : 1 / ((X : ℝ) - 1) ≤ 1 := by rw [div_le_one h3]; linarith
    linarith
  unfold scale
  rw [hcast]
  calc (√(((X : ℝ) - 2) / N))⁻¹ ^ k * (1 - (k : ℝ) / ((X : ℝ) - 1))
      ≤ (√(((X : ℝ) - 2) / N))⁻¹ ^ k * (1 - 1 / ((X : ℝ) - 1)) ^ k := by gcongr
    _ = ((√(((X : ℝ) - 2) / N))⁻¹ * (1 - 1 / ((X : ℝ) - 1))) ^ k := (mul_pow _ _ _).symm
    _ ≤ (√((X : ℝ) / N))⁻¹ ^ k :=
        pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 h4.le) h9) h6 k

end Scale

namespace LargeOutbreak

/-! ### The number of susceptible vertices of a given degree -/

section Susceptible

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] (v : H → V)

/-- The number of susceptible vertices with `k` half-edges. -/
def suscDeg (k : ℕ) (x : V → Fin 3) : ℕ := #{i | x i = 0 ∧ freeDeg v univ i = k}

/-- Every half-edge of a susceptible vertex is free, that is, in `F`. -/
def SuscFree (x : V → Fin 3) (F : Finset H) : Prop := ∀ h, x (v h) = 0 → h ∈ F

variable {v} {β ρ : ℝ} {x : V → Fin 3} {F : Finset H} {k : ℕ}

omit [DecidableEq H] [Fintype V] in
/-- If every half-edge of a susceptible vertex is free, then a susceptible vertex has as many free
half-edges as half-edges. -/
theorem SuscFree.freeDeg_eq (hS : SuscFree v x F) {i : V} (hi : x i = 0) :
    freeDeg v F i = freeDeg v univ i := by
  unfold freeDeg
  congr 1
  ext h
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact hS h hi

omit [DecidableEq H] in
private theorem suscDeg_recover {i : V} (hi : x i = 1) :
    suscDeg v k (Function.update x i 2) = suscDeg v k x := by
  unfold suscDeg
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  by_cases hj : j = i
  · subst hj; simp [hi]
  · rw [Function.update_of_ne hj]

omit [DecidableEq H] in
private theorem suscDeg_hit (h' : H) :
    (suscDeg v k (hit v x h') : ℝ) =
      suscDeg v k x - if x (v h') = 0 ∧ freeDeg v univ (v h') = k then 1 else 0 := by
  unfold hit
  by_cases h0 : x (v h') = 0
  · rw [ite_eq_left h0]
    by_cases h1 : freeDeg v univ (v h') = k
    · rw [ite_eq_left ⟨h0, h1⟩]
      have h2 : (univ.filter fun i => x i = 0 ∧ freeDeg v univ i = k) =
          insert (v h') (univ.filter fun i =>
            Function.update x (v h') 1 i = 0 ∧ freeDeg v univ i = k) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hj : j = v h'
        · subst hj; simp [h0, h1]
        · simp [hj]
      unfold suscDeg
      rw [h2, card_insert_of_notMem (by simp)]
      push_cast
      ring
    · rw [ite_eq_right (fun h => h1 h.2), sub_zero]
      unfold suscDeg
      congr 2
      ext j
      simp only [mem_filter, mem_univ, true_and]
      by_cases hj : j = v h'
      · subst hj; simp [h1]
      · rw [Function.update_of_ne hj]
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1), sub_zero]

omit [DecidableEq H] in
/-- If every half-edge of a susceptible vertex is free, then `k * suscDeg v k x` free half-edges are
at the susceptible vertices with `k` half-edges. -/
theorem card_filter_suscDeg (hS : SuscFree v x F) :
    #(F.filter fun h' => x (v h') = 0 ∧ freeDeg v univ (v h') = k) = k * suscDeg v k x := by
  rw [card_eq_sum_card_fiberwise (f := v)
    (t := univ.filter fun i => x i = 0 ∧ freeDeg v univ i = k)
    (fun h hh => by simpa using (mem_filter.1 hh).2)]
  have h4 : ∀ i ∈ univ.filter fun i => x i = 0 ∧ freeDeg v univ i = k,
      #((F.filter fun h' => x (v h') = 0 ∧ freeDeg v univ (v h') = k).filter
        fun h => v h = i) = k := by
    intro i hi
    have hi' := (mem_filter.1 hi).2
    rw [filter_filter]
    calc _ = freeDeg v F i := by
          unfold freeDeg
          congr 1
          refine filter_congr fun h _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          rw [h]; exact hi'
      _ = k := by rw [hS.freeDeg_eq hi'.1, hi'.2]
  rw [sum_congr rfl h4, sum_const, smul_eq_mul, mul_comm, suscDeg]

-- The number of susceptible vertices with `k` half-edges decreases on average at relative rate
-- `k / (#F - 1)` per pairing of an infective half-edge.
private theorem revealGen_suscDeg (hF : 1 < #F) (hS : SuscFree v x F) :
    revealGen v β ρ (fun x _ => (suscDeg v k x : ℝ)) x F =
      -(k * β / ((#F : ℝ) - 1)) * #(F.filter fun a => x (v a) = 1) * suscDeg v k x := by
  rw [revealGen_eq hF, sum_eq_zero fun i hi => by
    rw [suscDeg_recover (mem_filter.1 hi).2, sub_self], mul_zero, zero_add]
  have h1 : ∀ a ∈ F.filter fun a => x (v a) = 1,
      (∑ h' ∈ F.erase a, ((suscDeg v k (hit v x h') : ℝ) - suscDeg v k x)) / ((#F : ℝ) - 1) =
        -(k * suscDeg v k x) / ((#F : ℝ) - 1) := by
    intro a ha
    congr 1
    have h2 : ∑ h' ∈ F.erase a, ((suscDeg v k (hit v x h') : ℝ) - suscDeg v k x) =
        -∑ h' ∈ F.erase a, (if x (v h') = 0 ∧ freeDeg v univ (v h') = k then (1 : ℝ) else 0) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun h' _ => by rw [suscDeg_hit]; ring
    rw [h2, sum_boole]
    congr 1
    have h3 : (F.erase a).filter (fun h' => x (v h') = 0 ∧ freeDeg v univ (v h') = k) =
        F.filter fun h' => x (v h') = 0 ∧ freeDeg v univ (v h') = k := by
      ext h
      simp only [mem_filter, mem_erase]
      refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h4 => ⟨⟨?_, h4.1⟩, h4.2⟩⟩
      rintro rfl
      rw [(mem_filter.1 ha).2] at h4
      exact absurd h4.2.1 (by decide)
    rw [h3, card_filter_suscDeg hS]
    push_cast
    ring
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  ring

end Susceptible

/-! ### The weight of the free half-edges -/

section Inert

variable {H V : Type*} [DecidableEq H] [Fintype V] [DecidableEq V] (v : H → V)

/-- The weight of a free half-edge at the vertex `i` in state `c`: `1` if `i ∈ L` has recovered, `γ`
if `i ∈ L` has not, and `0` if `i ∉ L`. The proof uses `γ = ρ / (ρ + β)`, for `β > 0` and `ρ ≥ 0`:
the probability that an infective vertex recovers, at rate `ρ`, before an independent transmission
attempt along a given half-edge, at rate `β`. -/
def inertWeight (L : Finset V) (γ : ℝ) (i : V) (c : Fin 3) : ℝ :=
  if i ∈ L then (if c = 2 then 1 else γ) else 0

/-- The total weight (`inertWeight`) of the free half-edges, minus `γ`. -/
def inertPot (L : Finset V) (γ : ℝ) (x : V → Fin 3) (F : Finset H) : ℝ :=
  ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) - γ

variable {v} {β ρ : ℝ} {x : V → Fin 3} {F : Finset H} {L : Finset V} {γ : ℝ}

omit [Fintype V] in
/-- For `γ ≥ 0`, `inertWeight` is nonnegative. -/
theorem inertWeight_nonneg (hγ : 0 ≤ γ) (i : V) (c : Fin 3) : 0 ≤ inertWeight L γ i c := by
  unfold inertWeight
  split_ifs
  · exact zero_le_one
  · exact hγ
  · exact le_rfl

omit [Fintype V] in
/-- For `γ ≤ 1`, `inertWeight` is at most `1`. -/
theorem inertWeight_le_one (hγ : γ ≤ 1) (i : V) (c : Fin 3) : inertWeight L γ i c ≤ 1 := by
  unfold inertWeight
  split_ifs
  · exact le_rfl
  · exact hγ
  · exact zero_le_one

omit [DecidableEq H] [Fintype V] in
private theorem inertPot_recover {i : V} (hi : x i = 1) :
    inertPot v L γ (Function.update x i 2) F - inertPot v L γ x F =
      if i ∈ L then (1 - γ) * freeDeg v F i else 0 := by
  unfold inertPot
  rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]
  have h1 : ∀ h ∈ F, inertWeight L γ (v h) (Function.update x i 2 (v h)) -
      inertWeight L γ (v h) (x (v h)) =
        if v h = i then (if i ∈ L then 1 - γ else 0) else 0 := by
    intro h _
    by_cases hh : v h = i
    · subst hh
      simp only [Function.update_self, inertWeight, hi]
      split_ifs <;> simp_all
    · simp [hh]
  rw [sum_congr rfl h1, ← sum_filter, sum_const, nsmul_eq_mul, freeDeg]
  split_ifs <;> ring

omit [Fintype V] in
private theorem inertPot_hit {a h' : H} (ha : a ∈ F) (hh' : h' ∈ F) (hne : h' ≠ a) :
    inertPot v L γ (hit v x h') (F \ {a, h'}) = inertPot v L γ x F -
      inertWeight L γ (v a) (x (v a)) - inertWeight L γ (v h') (x (v h')) := by
  have h1 : ∀ h, inertWeight L γ (v h) (hit v x h' (v h)) = inertWeight L γ (v h) (x (v h)) := by
    intro h
    unfold hit
    split_ifs with h0
    · by_cases hh : v h = v h'
      · rw [hh, Function.update_self, h0]; simp [inertWeight]
      · rw [Function.update_of_ne hh]
    · rfl
  unfold inertPot
  simp only [h1]
  have h2 : ({a, h'} : Finset H) ⊆ F := insert_subset ha (singleton_subset_iff.2 hh')
  have h3 := sum_sdiff (f := fun h => inertWeight L γ (v h) (x (v h))) h2
  rw [sum_pair hne.symm] at h3
  linarith

omit [DecidableEq H] in
private theorem sum_inertWeight_infective :
    ∑ a ∈ F with x (v a) = 1, inertWeight L γ (v a) (x (v a)) =
      γ * ∑ i with x i = 1, (if i ∈ L then (freeDeg v F i : ℝ) else 0) := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun i => x i = 1) (g := v)
    (fun a ha => by simpa using (mem_filter.1 ha).2), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (mem_filter.1 hi).2
  have h1 : (F.filter fun a => x (v a) = 1).filter (fun a => v a = i) =
      F.filter fun a => v a = i := by
    rw [filter_filter]
    refine filter_congr fun h _ => ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hi', h⟩⟩
  rw [h1, sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2, hi'], sum_const, nsmul_eq_mul,
    freeDeg, inertWeight]
  split_ifs <;> simp_all [mul_comm]

-- With `γ = ρ / (ρ + β)`, `inertPot` decreases on average at relative rate at least
-- `1 / (#F - 1)` per pairing of an infective half-edge.
private theorem revealGen_inertPot_le (hβ : 0 < β) (hρ : 0 ≤ ρ) (hF : 1 < #F) :
    revealGen v β ρ (inertPot v L (ρ / (ρ + β))) x F ≤
      -(1 * β / ((#F : ℝ) - 1)) * #(F.filter fun a => x (v a) = 1) *
        inertPot v L (ρ / (ρ + β)) x F := by
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (1 : ℝ) < #F := by exact_mod_cast hF
    linarith
  set γ := ρ / (ρ + β) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : ρ * (1 - γ) = β * γ := by rw [hγ]; field_simp; ring
  set Y : ℝ := ((#(F.filter fun a => x (v a) = 1) : ℕ) : ℝ) with hY
  set T := ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) with hT
  set Φ := ∑ i with x i = 1, (if i ∈ L then (freeDeg v F i : ℝ) else 0) with hΦ
  have hsum : ∑ a ∈ F with x (v a) = 1, inertWeight L γ (v a) (x (v a)) = γ * Φ :=
    sum_inertWeight_infective
  have hle : γ * Φ ≤ γ * Y := by
    rw [← hsum, hY, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    rw [(mem_filter.1 ha).2, inertWeight]
    split_ifs
    · simp_all
    · exact le_rfl
    · exact hγ0
  have h1 : ∑ i with x i = 1, (inertPot v L γ (Function.update x i 2) F - inertPot v L γ x F) =
      (1 - γ) * Φ := by
    rw [hΦ, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [inertPot_recover (mem_filter.1 hi).2]
    split_ifs <;> simp
  have h2 : ∑ a ∈ F with x (v a) = 1, (∑ h' ∈ F.erase a,
      (inertPot v L γ (hit v x h') (F \ {a, h'}) - inertPot v L γ x F)) / ((#F : ℝ) - 1) =
      -(γ * Φ) - (Y * T - γ * Φ) / ((#F : ℝ) - 1) := by
    have h3 : ∀ a ∈ F.filter fun a => x (v a) = 1, (∑ h' ∈ F.erase a,
        (inertPot v L γ (hit v x h') (F \ {a, h'}) - inertPot v L γ x F)) / ((#F : ℝ) - 1) =
        -inertWeight L γ (v a) (x (v a)) -
          (T - inertWeight L γ (v a) (x (v a))) / ((#F : ℝ) - 1) := by
      intro a ha
      have ha' := (mem_filter.1 ha).1
      have h4 : ∑ h' ∈ F.erase a,
          (inertPot v L γ (hit v x h') (F \ {a, h'}) - inertPot v L γ x F) =
          ∑ h' ∈ F.erase a, (-inertWeight L γ (v a) (x (v a)) -
            inertWeight L γ (v h') (x (v h'))) := by
        refine sum_congr rfl fun h' hh' => ?_
        rw [inertPot_hit ha' (mem_of_mem_erase hh') (ne_of_mem_erase hh')]
        ring
      have h5 : inertWeight L γ (v a) (x (v a)) +
          ∑ h ∈ F.erase a, inertWeight L γ (v h) (x (v h)) = T :=
        add_sum_erase F (fun h => inertWeight L γ (v h) (x (v h))) ha'
      rw [h4, sum_sub_distrib, sum_const, card_erase_of_mem ha', nsmul_eq_mul,
        Nat.cast_pred (by omega), eq_sub_of_add_eq' h5]
      field_simp
    rw [sum_congr rfl h3, sum_sub_distrib, sum_neg_distrib, hsum, ← sum_div, sum_sub_distrib,
      hsum, sum_const, nsmul_eq_mul]
  rw [revealGen_eq hF, h1, h2]
  have h6 : inertPot v L γ x F = T - γ := rfl
  rw [h6]
  have h7 : ρ * ((1 - γ) * Φ) + β * (-(γ * Φ) - (Y * T - γ * Φ) / ((#F : ℝ) - 1)) =
      -(β / ((#F : ℝ) - 1)) * (Y * T - γ * Φ) := by
    have : ρ * ((1 - γ) * Φ) = β * γ * Φ := by rw [← mul_assoc, hγ1]
    rw [this]; ring
  rw [h7]
  have h8 : 0 ≤ β / ((#F : ℝ) - 1) := (div_pos hβ hF1).le
  have h9 : β / ((#F : ℝ) - 1) * (γ * Φ) ≤ β / ((#F : ℝ) - 1) * (γ * Y) :=
    mul_le_mul_of_nonneg_left hle h8
  calc -(β / ((#F : ℝ) - 1)) * (Y * T - γ * Φ)
      = -(β / ((#F : ℝ) - 1)) * (Y * T) + β / ((#F : ℝ) - 1) * (γ * Φ) := by ring
    _ ≤ -(β / ((#F : ℝ) - 1)) * (Y * T) + β / ((#F : ℝ) - 1) * (γ * Y) := by linarith
    _ = _ := by ring

end Inert

/-! ### The deviation potentials of the two functionals -/

section DevPot

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V] {v : H → V}
  {β ρ : ℝ} {x : V → Fin 3} {F : Finset H} {N k : ℕ} {R g C : ℝ}

omit [Fintype H] [DecidableEq H] in
private theorem scale_sub_le (hN : 0 < N) (hF : 2 < #F) (hR : scale N k (#F - 2) ≤ R) {G : ℝ}
    (hG0 : 0 ≤ G) (hG : k * G ≤ 2 * ((#F : ℝ) - 1)) :
    G * (scale N k (#F - 2) - scale N k #F) ≤ 2 * R := by
  have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
    have : (2 : ℝ) < #F := by exact_mod_cast hF
    linarith
  have h1 := scale_sub_two_mul_le (N := N) (k := k) hN hF
  have h2 : 0 < scale N k (#F - 2) := scale_pos hN (by omega)
  have h3 : scale N k (#F - 2) - scale N k #F ≤
      scale N k (#F - 2) * ((k : ℝ) / ((#F : ℝ) - 1)) := by linarith
  calc G * (scale N k (#F - 2) - scale N k #F)
      ≤ G * (scale N k (#F - 2) * ((k : ℝ) / ((#F : ℝ) - 1))) := by gcongr
    _ = scale N k (#F - 2) * (k * G / ((#F : ℝ) - 1)) := by ring
    _ ≤ scale N k (#F - 2) * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ h2.le
        rwa [div_le_iff₀ hF1]
    _ ≤ 2 * R := by linarith

/-- The deviation potential of the number of susceptible vertices with `k` half-edges, scaled by
`scale N k`, is superharmonic for the epidemic with its matching revealed, at a state where more
than two half-edges are free, among them every half-edge of a susceptible vertex, if `β, ρ, g ≥ 0`,
`N > 0`, `scale N k (#F - 2) ≤ R` and `(4 R) ^ 2 ≤ C`. -/
theorem revealGen_devPot_suscDeg_le (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hS : SuscFree v x F)
    (hN : 0 < N) (hF : 2 < #F) (hR : scale N k (#F - 2) ≤ R) (hg : 0 ≤ g)
    (hC : (4 * R) ^ 2 ≤ C) :
    revealGen v β ρ (devPot (fun x _ => (suscDeg v k x : ℝ)) (scale N k) g C C) x F ≤ 0 := by
  have hF' : (2 : ℝ) < #F := by exact_mod_cast hF
  have h2 : 0 < scale N k (#F - 2) := scale_pos hN (by omega)
  have hR0 : 0 < R := h2.trans_le hR
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
  have hr' := scale_le_scale (k := k) hN (show 0 < #F - 2 by omega) (Nat.sub_le #F 2)
  have hkG : (k : ℝ) * suscDeg v k x ≤ 2 * ((#F : ℝ) - 1) := by
    have h3 := card_filter_suscDeg (k := k) hS
    have h4 : k * suscDeg v k x ≤ #F := h3 ▸ card_le_card (filter_subset _ _)
    have h5 : (k : ℝ) * suscDeg v k x ≤ #F := by exact_mod_cast h4
    linarith
  refine revealGen_devPot_le (D₁ := 4 * R) (D₂ := 0) (k := k) hβ hρ (by omega)
    (scale_pos hN (by omega)) hr' (scale_sub_two_mul_le hN hF) hg ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp [suscDeg_recover hi]
  · intro a _ _ h' _ _
    simp only [suscDeg_hit]
    have h3 := scale_sub_le hN hF hR (Nat.cast_nonneg _) hkG
    have h4 : (0 : ℝ) ≤ suscDeg v k x * (scale N k (#F - 2) - scale N k #F) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [abs_le]
    split_ifs
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · exact (revealGen_suscDeg (by omega) hS).le
  · linarith
  · simpa using hC0

omit [Fintype H] in
/-- The deviation potential of `inertPot` with `γ = ρ / (ρ + β)`, scaled by `scale N 1`, is
superharmonic for the epidemic with its matching revealed, at a state where more than two half-edges
are free and every infective vertex of `L` has at most `M` free half-edges, if `β > 0`, `ρ, g ≥ 0`,
`N > 0`, `scale N 1 (#F - 2) ≤ R` and `((4 + M) R) ^ 2 ≤ C`. -/
theorem revealGen_devPot_inertPot_le (hβ : 0 < β) (hρ : 0 ≤ ρ) {L : Finset V} {M : ℕ}
    (hL : ∀ i ∈ L, x i = 1 → freeDeg v F i ≤ M)
    (hN : 0 < N) (hF : 2 < #F) (hR : scale N 1 (#F - 2) ≤ R) (hg : 0 ≤ g)
    (hC : ((4 + M) * R) ^ 2 ≤ C) :
    revealGen v β ρ (devPot (inertPot v L (ρ / (ρ + β))) (scale N 1) g C C) x F ≤ 0 := by
  have hF' : (2 : ℝ) < #F := by exact_mod_cast hF
  have h2 : 0 < scale N 1 (#F - 2) := scale_pos hN (by omega)
  have hR0 : 0 < R := h2.trans_le hR
  have hr' := scale_le_scale (k := 1) hN (show 0 < #F - 2 by omega) (Nat.sub_le #F 2)
  have hr0 : 0 < scale N 1 #F := scale_pos hN (by omega)
  set γ := ρ / (ρ + β) with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by positivity)]; linarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := (sq_nonneg _).trans hC
  set B := inertPot v L γ x F with hB
  have hB1 : B ≤ #F := by
    have h3 : ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) ≤ ∑ _h ∈ F, (1 : ℝ) :=
      sum_le_sum fun h _ => inertWeight_le_one hγ1 _ _
    rw [sum_const, nsmul_eq_mul, mul_one] at h3
    rw [hB, inertPot]
    linarith
  have hB2 : -1 ≤ B := by
    have h3 : 0 ≤ ∑ h ∈ F, inertWeight L γ (v h) (x (v h)) :=
      sum_nonneg fun h _ => inertWeight_nonneg hγ0 _ _
    rw [hB, inertPot]
    linarith
  refine revealGen_devPot_le (D₁ := (4 + M) * R) (D₂ := (4 + M) * R) (k := 1) hβ.le hρ (by omega)
    hr0 hr' (by simpa using scale_sub_two_mul_le (k := 1) hN hF) hg ?_ ?_ ?_ (by linarith) hC
  · intro i hi
    rw [inertPot_recover hi]
    split_ifs with hiL
    · have h3 : (freeDeg v F i : ℝ) ≤ M := by exact_mod_cast hL i hiL hi
      have h4 : (0 : ℝ) ≤ freeDeg v F i := Nat.cast_nonneg _
      have h5 : (1 - γ) * freeDeg v F i ≤ M := by nlinarith
      refine ⟨mul_nonneg (by linarith) h4, ?_⟩
      calc (1 - γ) * freeDeg v F i * scale N 1 #F ≤ M * R :=
            mul_le_mul h5 (hr'.trans hR) hr0.le hM
        _ ≤ (4 + M) * R := by nlinarith
    · simp only [le_refl, zero_mul, true_and]
      positivity
  · intro a ha _ h' hh' hne
    rw [inertPot_hit ha hh' hne]
    set wa := inertWeight L γ (v a) (x (v a))
    set wh := inertWeight L γ (v h') (x (v h'))
    have hwa0 : 0 ≤ wa := inertWeight_nonneg hγ0 _ _
    have hwh0 : 0 ≤ wh := inertWeight_nonneg hγ0 _ _
    have hwa1 : wa ≤ 1 := inertWeight_le_one hγ1 _ _
    have hwh1 : wh ≤ 1 := inertWeight_le_one hγ1 _ _
    have h3 : |B| * (scale N 1 (#F - 2) - scale N 1 #F) ≤ 2 * R := by
      refine scale_sub_le hN hF hR (abs_nonneg _) ?_
      rw [Nat.cast_one, one_mul, abs_le]
      constructor <;> linarith
    have h4 : |B * (scale N 1 (#F - 2) - scale N 1 #F)| ≤ 2 * R := by
      rwa [abs_mul, abs_of_nonneg (sub_nonneg.2 hr')]
    have h5 : |(wa + wh) * scale N 1 (#F - 2)| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    calc |(B - wa - wh) * scale N 1 (#F - 2) - B * scale N 1 #F|
        = |B * (scale N 1 (#F - 2) - scale N 1 #F) - (wa + wh) * scale N 1 (#F - 2)| := by
          congr 1; ring
      _ ≤ 2 * R + 2 * R := (abs_sub _ _).trans (add_le_add h4 h5)
      _ ≤ (4 + M) * R := by nlinarith
  · exact revealGen_inertPot_le hβ hρ (by omega)

end DevPot

end LargeOutbreak

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
