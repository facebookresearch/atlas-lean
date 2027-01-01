/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Mutation
public import Mathlib.Algebra.Order.BigOperators.Expect
import MathlibExt.Probability.Statistics.Resampling.BootstrapMeanCLT
import Mathlib.Tactic.LinearCombination

/-!
# Action of the particle generator on empirical observables

Writing a squared jump as a difference of a test centered at the current position lets us
use the same single-site identity twice. The donor and recipient averages include the diagonal.
-/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {m n : ℕ+} (w σ ρ : ℝ) (f : ℝ → ℝ)

/-- The empirical average of `f` in a configuration of `m` groups of size `n`. -/
@[expose] public def obs (x : Configuration m n) : ℝ := pairing f (empirical m n x)

/-- The generator with time accelerated by `n` and selection coefficients `σ/n` and `ρ/m`. -/
@[expose] public def accelerated (F : Configuration m n → ℝ) (x : Configuration m n) : ℝ :=
  (n : ℝ) * particleGenerator m n w (σ / (n : ℝ)) (ρ / (m : ℝ)) F x

/-- Accelerated rate of the sum of squared jumps in the empirical average of `f`. -/
@[expose] public def jumpSquare (x : Configuration m n) : ℝ :=
  accelerated w σ ρ (fun y => (obs f y - obs f x) ^ 2) x

/-- By `ProbabilityTheory.integral_empiricalLaw`, integrating an arbitrary test against
the empirical measure gives its average over the groups. -/
public lemma obs_eq (x : Configuration m n) : obs f x = 𝔼 i, f (position n (x i)) := by
  let Y := fun j : ℕ => position n (x (Fin.ofNat m.val j))
  have h := ProbabilityTheory.integral_empiricalLaw Y m.val (fun y => f y)
  rw [ProbabilityTheory.empiricalLaw_eq, ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul]
  simp only [Y, Fin.ofNat_val_eq_self] at h
  exact h

/-- Replacing a single group changes the empirical average by the test increment divided by `m`. -/
public lemma obs_update (x : Configuration m n) (j : Fin m.val) (z : Fin (n.val + 1)) :
    obs f (Function.update x j z) - obs f x =
      (f (position n z) - f (position n (x j))) / (m : ℝ) := by
  let g := fun v => f (position n v)
  simp only [obs_eq, Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← sub_div]
  change ((∑ i, (g ∘ Function.update x j z) i) - ∑ i, (g ∘ x) i) / _ = _
  rw [Function.comp_update, Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  simp only [Function.comp_apply, g]
  ring

private lemma accelerated_eq (F : Configuration m n → ℝ) (x : Configuration m n)
    (g : Fin m.val → ℝ → ℝ)
    (hg : ∀ j z, F (Function.update x j z) - F x =
      (g j (position n z) - g j (position n (x j))) / (m : ℝ)) :
    accelerated w σ ρ F x = (𝔼 i, siteDrift n σ (g i) (x i)) +
      (n : ℝ) * w * 𝔼 i, 𝔼 j, (1 + ρ / (m : ℝ) * (position n (x i) : ℝ)) *
        (g j (position n (x i)) - g j (position n (x j))) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hm : 0 < (m : ℝ) := by exact_mod_cast m.pos
  unfold accelerated particleGenerator
  simp only [hg, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  rw [mul_add]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold siteDrift
    dsimp only
    field_simp
  · simp only [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma donor_drift {ι : Type} [Fintype ι] [Nonempty ι] (X Y : ι → ℝ) (r : ℝ) :
    (𝔼 i, 𝔼 j, (1 + r * X i) * (Y i - Y j)) =
      r * ((𝔼 i, Y i * X i) - (𝔼 i, Y i) * 𝔼 i, X i) := by
  simp only [add_mul, one_mul, mul_sub, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, mul_assoc r, ← Finset.mul_expect, ← Finset.expect_mul]
  simp_rw [mul_comm (X _) (Y _)]
  ring

/-- The exact accelerated drift of an empirical average consists of its mean site drift
and the selected copying term with group coefficient `w * (n/m) * ρ`. -/
public theorem drift_eq (x : Configuration m n) :
    accelerated w σ ρ (obs f) x = (𝔼 i, siteDrift n σ f (x i)) +
      w * ((n : ℝ) / (m : ℝ)) * ρ * covariance (empirical m n x) f groupFitness := by
  rw [accelerated_eq w σ ρ _ x (fun _ => f) (obs_update f x),
    donor_drift (fun i => (position n (x i) : ℝ)) (fun i => f (position n (x i)))]
  unfold covariance
  change _ = _ + _ * (obs (fun z => f z * groupFitness z) x - obs f x * obs groupFitness x)
  simp only [obs_eq, groupFitness]
  ring

private lemma donor_sq {ι : Type} [Fintype ι] [Nonempty ι] (Y : ι → ℝ) :
    (𝔼 i, 𝔼 j, (Y i - Y j) ^ 2) = 2 * ((𝔼 i, Y i * Y i) - (𝔼 i, Y i) * 𝔼 i, Y i) := by
  simp only [sq, mul_sub, sub_mul, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.expect_mul]
  ring

private lemma site_centered (i : Fin (n.val + 1)) :
    siteDrift n σ (fun z => (f z - f (position n i)) ^ 2 / (m : ℝ)) i =
      (siteDrift n σ (fun z => f z ^ 2) i -
        2 * f (position n i) * siteDrift n σ f i) / (m : ℝ) := by
  simp only [siteDrift]
  ring

/-- The exact squared jump rate is the sum of the within-group contribution, the neutral
copying covariance, and a correction for the donor's selection advantage. -/
public theorem jumpSquare_eq (x : Configuration m n) :
    jumpSquare w σ ρ f x =
      (𝔼 i, (siteDrift n σ (fun z => f z ^ 2) (x i) -
        2 * f (position n (x i)) * siteDrift n σ f (x i))) / (m : ℝ) +
      w * ((n : ℝ) / (m : ℝ)) * (2 * covariance (empirical m n x) f f +
        ρ / (m : ℝ) * 𝔼 i, 𝔼 j, (position n (x i) : ℝ) *
          (f (position n (x i)) - f (position n (x j))) ^ 2) := by
  let g := fun (j : Fin m.val) (z : ℝ) => (f z - f (position n (x j))) ^ 2 / (m : ℝ)
  unfold jumpSquare
  rw [accelerated_eq w σ ρ _ x g (by intro j z; simp only [g, obs_update]; ring)]
  simp only [g, site_centered, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, ← Finset.expect_div]
  congr 1
  simp only [← mul_div_assoc, add_mul, one_mul, mul_assoc (ρ / (m : ℝ)),
    ← Finset.expect_div, Finset.expect_add_distrib, ← Finset.mul_expect]
  rw [donor_sq (fun i => f (position n (x i)))]
  unfold covariance
  change _ = _ * (2 * (obs (fun z => f z * f z) x - obs f x * obs f x) + _)
  simp only [obs_eq]
  ring

end Domains.Biology.PopulationGenetics.TwoScaleSelection
