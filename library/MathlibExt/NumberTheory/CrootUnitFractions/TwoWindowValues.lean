/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.PrimeOverlap

/-!
# At most two integers with a large share of the prime support

Three different integers would together require more reciprocal prime mass than exists:
pairwise intersections of their supports have negligible mass in a short window.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Reciprocal sum of a finite set of natural denominators. -/
scoped notation "ρ[" s "]" => ∑ n ∈ (s : Finset ℕ), (n : ℝ)⁻¹

private theorem mass_mono {A B : Finset ℕ} (h : A ⊆ B) : ρ[A] ≤ ρ[B] :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ ↦ by positivity

private theorem three_mass_le {A B C U : Finset ℕ} (ha : A ⊆ U) (hb : B ⊆ U) (hc : C ⊆ U) :
    ρ[A] + ρ[B] + ρ[C] ≤ ρ[U] + ρ[A ∩ B] + ρ[A ∩ C] + ρ[B ∩ C] := by
  have eqn (X Y : Finset ℕ) : ρ[X ∪ Y] + ρ[X ∩ Y] = ρ[X] + ρ[Y] := sum_union_inter
  have h := eqn (A ∪ B) C
  rw [union_inter_distrib_right] at h
  have hpos : 0 ≤ ρ[(A ∩ C) ∩ (B ∩ C)] := sum_nonneg fun p _ ↦ by positivity
  linarith [eqn A B, eqn (A ∩ C) (B ∩ C), mass_mono (union_subset (union_subset ha hb) hc)]

/-- Uniformly for finite sets `Q` of primes up to `B^28` and integer windows of diameter at
most `B^105`, at most two different integers in the window can each be divisible by members
of `Q` of reciprocal mass at least `0.365 * log log B`, once `B` is sufficiently large. -/
public theorem eventually_at_most_two_heavy_integers : ∀ᶠ B : ℕ in atTop,
    ∀ (Q : Finset ℕ) (W : Finset ℤ), Q ⊆ (B ^ 28).primesLE →
      (∀ w ∈ W, ∀ x ∈ W, (w - x).natAbs ≤ B ^ 105) →
      (∀ w ∈ W, 0.365 * log (log B) ≤ ∑ p ∈ primeSupportAt Q w, (p : ℝ)⁻¹) → W.card ≤ 2 := by
  have hgrow : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_total_prime_mass_lt (r := 28) (by decide)
    (by norm_num : (0 : ℝ) < 0.001), eventually_window_overlap_lt (by norm_num : (0 : ℝ) < 0.0001),
    hgrow.eventually_gt_atTop 0]
    with B htotal hpair hpos
  intro Q W hQ hdiam hheavy
  by_contra! hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
  have hp (p : ℕ) (h : p ∈ Q) := Nat.prime_of_mem_primesLE (hQ h)
  have hsub (w : ℤ) : primeSupportAt Q w ⊆ Q := filter_subset _ _
  have hcost := three_mass_le (hsub a) (hsub b) (hsub c)
  have hmass := (mass_mono hQ).trans_lt htotal
  change 0 < log (log (B : ℝ)) at hpos
  have h1 := hpair Q a b hp hab (hdiam a ha b hb)
  have h2 := hpair Q a c hp hac (hdiam a ha c hc)
  have h3 := hpair Q b c hp hbc (hdiam b hb c hc)
  linarith [hheavy a ha, hheavy b hb, hheavy c hc]

end MathlibExt.NumberTheory.CrootUnitFractions
