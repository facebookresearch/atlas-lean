/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PerfectMatchingExchange
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The epidemic with its matching revealed as it runs

For nonnegative rates, `fixedGen` is the generator of the SIR epidemic on the multigraph of a fixed
matching of the half-edges, and `revealGen` that of the epidemic whose matching is revealed as it
runs: an infective half-edge that transmits is paired with a uniform other free half-edge. This
reading of `revealGen` can fail when a single half-edge is free, which never happens for a union of
pairs of a matching. Under the conditions of `sum_one_sub_le`, a function that is superharmonic for
`revealGen` bounds the probability that the epidemic on a fixed multigraph never reaches a target,
on average over the matchings that contain the revealed pairs.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [Fintype V] [DecidableEq V]

/-! ### The epidemic with the matching revealed as it runs -/

/-- The state after an infective half-edge has been paired with the half-edge `h'`, where `v` sends
each half-edge to its vertex: the vertex of `h'` becomes infective if it was susceptible, and
nothing else changes. -/
def hit (v : H → V) (x : V → Fin 3) (h' : H) : V → Fin 3 :=
  if x (v h') = 0 then Function.update x (v h') 1 else x

/-- The generator, applied to `u` at the state `x` with free half-edges `F`, of the epidemic whose
matching is revealed as it runs, for rates `β, ρ ≥ 0` and a set `F` that is not a single half-edge,
such as a union of pairs of a matching. Here `v` sends each half-edge to its vertex. Each infective
vertex recovers at rate `ρ`. Each free half-edge `h` of an infective vertex is paired, at rate `β`,
with a uniform other free half-edge `h'`; then the state is `hit v x h'`, and `h` and `h'` are no
longer free. For a single free half-edge this can fail: if `F = {h}` with `h` at an infective vertex
and `β > 0`, there is no other free half-edge, and the formula gives `-β` for `u = 1`, where a
generator gives `0`. -/
noncomputable def revealGen (v : H → V) (β ρ : ℝ) (u : (V → Fin 3) → Finset H → ℝ)
    (x : V → Fin 3) (F : Finset H) : ℝ :=
  ρ * ∑ i with x i = 1, (u (Function.update x i 2) F - u x F) +
    β * ∑ h ∈ F with x (v h) = 1,
      ((∑ h' ∈ F.erase h, u (hit v x h') (F \ {h, h'})) / ((#F : ℝ) - 1) - u x F)

/-- The generator, applied to `p` at the state `x`, of the epidemic on the multigraph of the
matching `σ`, for rates `β, ρ ≥ 0`, where `v` sends each half-edge to its vertex. Each infective
vertex recovers at rate `ρ`, and each half-edge of an infective vertex whose partner is at a
susceptible vertex infects that vertex at rate `β`. -/
noncomputable def fixedGen (v : H → V) (β ρ : ℝ) (σ : Pairing H) (p : (V → Fin 3) → ℝ)
    (x : V → Fin 3) : ℝ :=
  ρ * ∑ i with x i = 1, (p (Function.update x i 2) - p x) +
    β * ∑ h with x (v h) = 1 ∧ x (v (σ.1 h)) = 0, (p (Function.update x (v (σ.1 h)) 1) - p x)

omit [Fintype H] [DecidableEq H] [Fintype V] in
/-- After an infective half-edge has been paired with `h'`, the vertex of `h'` is not
susceptible. -/
theorem hit_ne_zero (v : H → V) (x : V → Fin 3) (h' : H) : hit v x h' (v h') ≠ 0 := by
  unfold hit
  split_ifs with h
  · simp
  · exact h

omit [Fintype H] [DecidableEq H] [Fintype V] in
/-- A vertex that is susceptible after `hit` was susceptible before. -/
theorem hit_eq_zero {v : H → V} {x : V → Fin 3} {h' : H} {i : V} (h : hit v x h' i = 0) :
    x i = 0 := by
  unfold hit at h
  split_ifs at h with h1
  · by_cases hi : i = v h'
    · rw [hi, h1]
    · rwa [Function.update_of_ne hi] at h
  · exact h

omit [Fintype H] [DecidableEq H] in
/-- `hit` does not change the number of vertices that have not recovered. -/
theorem card_hit (v : H → V) (x : V → Fin 3) (h' : H) :
    #{i | hit v x h' i ≠ 2} = #{i | x i ≠ 2} := by
  unfold hit
  split_ifs with h
  · congr 1
    ext i
    by_cases hi : i = v h'
    · subst hi; simp [h]
    · simp [Function.update_of_ne hi]
  · rfl

/-- The first-step equation of the epidemic on the multigraph of `σ`, over free half-edges. Let `F`
be a union of pairs of `σ₀`, let `σ` agree with `σ₀` outside `F`, and suppose that every half-edge
of a susceptible vertex is in `F`. If `fixedGen v β ρ σ p x = 0`, then `p x` times the total rate
(`ρ` for each infective vertex and `β` for each half-edge of `F` at an infective vertex) is the sum
of the values of `p` after each recovery, times `ρ`, and after each pairing of a half-edge of `F` at
an infective vertex with its partner in `σ`, times `β`. -/
theorem mul_eq_of_fixedGen_eq_zero (v : H → V) {β ρ : ℝ} {σ₀ σ : Pairing H} {F : Finset H}
    (hF : Pairing.Closed σ₀ F) (hσ : σ ∈ Pairing.agree σ₀ F) {p : (V → Fin 3) → ℝ}
    {x : V → Fin 3} (hS : ∀ h, x (v h) = 0 → h ∈ F) (h1 : fixedGen v β ρ σ p x = 0) :
    (ρ * #{i | x i = 1} + β * #(F.filter fun h => x (v h) = 1)) * p x =
      ρ * ∑ i with x i = 1, p (Function.update x i 2) +
        β * ∑ h ∈ F with x (v h) = 1, p (hit v x (σ.1 h)) := by
  have h2 : ∑ h with x (v h) = 1 ∧ x (v (σ.1 h)) = 0,
      (p (Function.update x (v (σ.1 h)) 1) - p x) =
      ∑ h ∈ F with x (v h) = 1, (p (hit v x (σ.1 h)) - p x) := by
    have h3 : (univ.filter fun h => x (v h) = 1 ∧ x (v (σ.1 h)) = 0) =
        (F.filter fun h => x (v h) = 1).filter (fun h => x (v (σ.1 h)) = 0) := by
      ext h
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h4 => ⟨⟨?_, h4.1⟩, h4.2⟩, fun h4 => ⟨h4.1.2, h4.2⟩⟩
      have h5 := hF.of_agree hσ _ (hS _ h4.2)
      rwa [(σ.2 h).2] at h5
    rw [h3, sum_filter]
    refine sum_congr rfl fun h _ => ?_
    unfold hit
    split_ifs <;> simp
  rw [fixedGen, h2] at h1
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at h1
  linear_combination -h1

/-- **Comparison** of the epidemics on fixed multigraphs with the epidemic whose matching is
revealed as it runs. Let `p σ x ≥ 0` be `1` for `x ∈ T` and satisfy `fixedGen v β ρ σ (p σ) x = 0`
for `x ∉ T`, as does the probability of reaching the target `T` from `x` on the multigraph of `σ`.
Let `Inv` be a property of a state and its set of free half-edges, and let `u ≥ 0` where `Inv`
holds. Suppose that, where `Inv` holds, every half-edge of a susceptible vertex is free, and that at
every state outside `T` where `Inv` holds and `u < 1`:

* recoveries, and pairings of a free half-edge of an infective vertex with another free half-edge,
  preserve `Inv`;
* the total rate is positive;
* `u` is superharmonic: `revealGen v β ρ u x F ≤ 0`.

Then, if `Inv x F` holds and `F` is a union of pairs of `σ₀`, the mean of `1 - p σ x` over the
matchings `σ` that agree with `σ₀` outside `F` is at most `u x F`. The rates satisfy `β, ρ ≥ 0`. -/
theorem sum_one_sub_le (v : H → V) {β ρ : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (T : Set (V → Fin 3)) (p : Pairing H → (V → Fin 3) → ℝ)
    (hp0 : ∀ σ x, 0 ≤ p σ x) (hpT : ∀ σ x, x ∈ T → p σ x = 1)
    (hp : ∀ σ x, x ∉ T → fixedGen v β ρ σ (p σ) x = 0)
    (Inv : (V → Fin 3) → Finset H → Prop) (u : (V → Fin 3) → Finset H → ℝ)
    (hu0 : ∀ x F, Inv x F → 0 ≤ u x F)
    (hS : ∀ x F, Inv x F → ∀ h, x (v h) = 0 → h ∈ F)
    (hrec : ∀ x F, Inv x F → x ∉ T → u x F < 1 → ∀ i, x i = 1 → Inv (Function.update x i 2) F)
    (hinf : ∀ x F, Inv x F → x ∉ T → u x F < 1 → ∀ h ∈ F, x (v h) = 1 → ∀ h' ∈ F, h' ≠ h →
      Inv (hit v x h') (F \ {h, h'}))
    (hrate : ∀ x F, Inv x F → x ∉ T → u x F < 1 →
      0 < ρ * #{i | x i = 1} + β * #(F.filter fun h => x (v h) = 1))
    (hu : ∀ x F, Inv x F → x ∉ T → u x F < 1 → revealGen v β ρ u x F ≤ 0)
    (x : V → Fin 3) (F : Finset H) (σ₀ : Pairing H) (hF : Pairing.Closed σ₀ F) (hx : Inv x F) :
    ∑ σ ∈ Pairing.agree σ₀ F, (1 - p σ x) ≤ #(Pairing.agree σ₀ F) * u x F := by
  induction hN : #F + #{i | x i ≠ 2} using Nat.strong_induction_on generalizing x F σ₀ with
  | _ N ih =>
  subst hN
  set A := Pairing.agree σ₀ F with hA
  by_cases hxT : x ∈ T
  · rw [sum_eq_zero fun σ _ => by rw [hpT σ x hxT, sub_self]]
    exact mul_nonneg (Nat.cast_nonneg _) (hu0 x F hx)
  rcases le_or_gt 1 (u x F) with hu1 | hu1
  · calc ∑ σ ∈ A, (1 - p σ x) ≤ ∑ σ ∈ A, (1 : ℝ) :=
          sum_le_sum fun σ _ => by linarith [hp0 σ x]
      _ = #A * 1 := by simp
      _ ≤ #A * u x F := mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg _)
  have hR := hrate x F hx hxT hu1
  have hgen := hu x F hx hxT hu1
  set R : ℝ := ρ * #{i | x i = 1} + β * #(F.filter fun h => x (v h) = 1) with hRdef
  have hstep : ∀ σ ∈ A, R * (1 - p σ x) =
      ρ * ∑ i with x i = 1, (1 - p σ (Function.update x i 2)) +
        β * ∑ h ∈ F with x (v h) = 1, (1 - p σ (hit v x (σ.1 h))) := by
    intro σ hσ
    have h1 := mul_eq_of_fixedGen_eq_zero v hF hσ (hS x F hx) (hp σ x hxT)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [hRdef]
    linear_combination -h1
  have hrecS : ∀ i, x i = 1 → ∑ σ ∈ A, (1 - p σ (Function.update x i 2)) ≤
      #A * u (Function.update x i 2) F := by
    intro i hi
    refine ih _ ?_ _ F σ₀ hF (hrec x F hx hxT hu1 i hi) rfl
    refine Nat.add_lt_add_left (card_lt_card ?_) _
    rw [ssubset_iff_of_subset]
    · exact ⟨i, by simp [hi], by simp⟩
    · intro j
      simp only [mem_filter, mem_univ, true_and]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
  have hinfS : ∀ h ∈ F, x (v h) = 1 → ∑ σ ∈ A, (1 - p σ (hit v x (σ.1 h))) ≤
      #A * ((∑ h' ∈ F.erase h, u (hit v x h') (F \ {h, h'})) / ((#F : ℝ) - 1)) := by
    intro h hh hxh
    rw [Pairing.sum_agree_fiber hF hh, mul_div_assoc', mul_sum, sum_div]
    refine sum_le_sum fun h' hh' => ?_
    rw [mem_erase] at hh'
    obtain ⟨σ₁, h1, h2⟩ := Pairing.exists_agree_partner hF hh hh'.2 hh'.1
    have hF1 : (0 : ℝ) < (#F : ℝ) - 1 := by
      have : 1 < #F := one_lt_card.2 ⟨h', hh'.2, h, hh, hh'.1⟩
      have : (1 : ℝ) < #F := by exact_mod_cast this
      linarith
    have h3 := ih (#(F \ {h, h'}) + #{i | hit v x h' i ≠ 2}) (by
        rw [card_hit]
        refine Nat.add_lt_add_right (card_lt_card ?_) _
        rw [ssubset_iff_of_subset sdiff_subset]
        exact ⟨h, hh, by simp⟩) (hit v x h') (F \ {h, h'}) σ₁ (hF.sdiff_pair h1 h2)
        (hinf x F hx hxT hu1 h hh hxh h' hh'.2 hh'.1) rfl
    rw [← Pairing.filter_agree_eq h1 h2] at h3
    calc ∑ σ ∈ A with σ.1 h = h', (1 - p σ (hit v x (σ.1 h)))
        = ∑ σ ∈ A with σ.1 h = h', (1 - p σ (hit v x h')) :=
          sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]
      _ ≤ _ := h3
      _ = _ := by
          rw [hA, Pairing.card_agree_eq hF hh hh'.2 hh'.1]
          field_simp
  have hsum : R * ∑ σ ∈ A, (1 - p σ x) ≤ R * (#A * u x F) := by
    calc R * ∑ σ ∈ A, (1 - p σ x)
        = ρ * ∑ i with x i = 1, ∑ σ ∈ A, (1 - p σ (Function.update x i 2)) +
          β * ∑ h ∈ F with x (v h) = 1, ∑ σ ∈ A, (1 - p σ (hit v x (σ.1 h))) := by
          rw [mul_sum, sum_congr rfl hstep, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm,
            sum_comm (s := A)]
      _ ≤ ρ * ∑ i with x i = 1, #A * u (Function.update x i 2) F +
          β * ∑ h ∈ F with x (v h) = 1,
            #A * ((∑ h' ∈ F.erase h, u (hit v x h') (F \ {h, h'})) / ((#F : ℝ) - 1)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hρ)
            (mul_le_mul_of_nonneg_left (sum_le_sum fun h hh => ?_) hβ)
          · exact hrecS i (mem_filter.1 hi).2
          · exact hinfS h (mem_filter.1 hh).1 (mem_filter.1 hh).2
      _ = #A * (revealGen v β ρ u x F + R * u x F) := by
          rw [revealGen, hRdef]
          simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          ring
      _ ≤ #A * (0 + R * u x F) := by gcongr
      _ = R * (#A * u x F) := by ring
  exact le_of_mul_le_mul_left hsum hR

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted.LargeOutbreak
