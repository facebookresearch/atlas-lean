/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhyslibExt.EarthScience.MalkmusDensity
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transmission-preserving bins for a Malkmus band

A finite set of cuts preserves band transmission when each mean uses the same absorber amount.

## i. Overview

Consider a homogeneous path without scattering. Each interval of positive absorption
coefficients has a mass `Δg` and a transmitted mass `Δh`. Positivity and integrability
of the Malkmus density make both quantities finite and strictly positive on every bin.
For a fixed absorber amount `u > 0`, the logarithmic mean gives the transmission
factor `Δh / Δg`. Summing over the bins then recovers the original integral.

The cuts here are in coefficient space. Each interior cut belongs to the bin on its
left. With `n` finite interior cuts there are `n + 1` bins, including the unbounded
tail. Taking `n = 0` puts the entire positive axis in one bin.

## ii. Key results

- `transmission_preserved` proves the per-bin bounds and equality of the total transmissions.
  Both sides refer to the same positive absorber amount.

## iii. Table of contents

- A. Bins and transmitted masses
- B. Partition of the positive axis
- C. Transmission at a fixed absorber amount

## iv. References

- [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method for
  Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
  Vertically Inhomogeneous Atmospheres* (§§2.1, 3.1, 3.4, pp. 9033, 9036–9038)][lacis1991correlated]
-/

namespace PhyslibExt.EarthScience.Malkmus

open Filter MeasureTheory Set

/-! ## A. Bins and transmitted masses -/

/-- Each entry of `b` is a lower cut. A finite bin is open on the left and closed on
the right, and the last bin contains every coefficient above the final cut. The
assignment of individual endpoints is a convention here.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres* (§3.4, pp. 9037–9038, (25))][lacis1991correlated]. -/
@[expose] public def bin {n : ℕ} (b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  Fin.lastCases (motive := fun _ => Set ℝ) (Ioi (b (Fin.last n)))
    (fun j => Ioc (b j.castSucc) (b j.succ)) i

/-- The density mass `Δg` in a measurable coefficient bin.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres* (§3.4, p. 9038, (25)–(26))][lacis1991correlated]. -/
@[expose] public noncomputable def deltaG (S B : ℝ) (I : Set ℝ) : ℝ :=
  ∫ k in I, density S B k

/-- The transmitted mass `Δh` in a coefficient bin at absorber amount `u`.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres* (§3.4, pp. 9037–9038, (23), (25))][lacis1991correlated]. -/
@[expose] public noncomputable def deltaH (S B u : ℝ) (I : Set ℝ) : ℝ :=
  ∫ k in I, density S B k * Real.exp (-k * u)

/-- The mean absorption coefficient at positive absorber amount `u` is the logarithm
of the bin mass ratio divided by `u`.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres* (§3.4, p. 9038, (26))][lacis1991correlated]. -/
@[expose] public noncomputable def meanCoefficient (S B u : ℝ) (I : Set ℝ) : ℝ :=
  (1 / u) * Real.log (deltaG S B I / deltaH S B u I)

/-! ## B. Partition of the positive axis -/

private lemma mem_bin_iff {n : ℕ} {b : Fin (n + 1) → ℝ} (hmono : StrictMono b)
    (i : Fin (n + 1)) (k : ℝ) :
    k ∈ bin b i ↔ b i < k ∧ ∀ j, i < j → k ≤ b j := by
  cases i using Fin.lastCases with
  | last =>
    rw [bin, Fin.lastCases_last, mem_Ioi]
    exact ⟨fun hk => ⟨hk, fun j hj => ((Fin.le_last j).not_gt hj).elim⟩, And.left⟩
  | cast i =>
    rw [bin, Fin.lastCases_castSucc, mem_Ioc]
    exact ⟨fun hk => ⟨hk.1, fun j hj =>
      hk.2.trans (hmono.monotone (Fin.castSucc_lt_iff_succ_le.mp hj))⟩,
      fun hk => ⟨hk.1, hk.2 _ Fin.castSucc_lt_succ⟩⟩

private lemma bin_partition {n : ℕ} {b : Fin (n + 1) → ℝ} (hb : b 0 = 0)
    (hmono : StrictMono b) :
    (⋃ i, bin b i) = Ioi 0 ∧ Pairwise (fun i j => Disjoint (bin b i) (bin b j)) := by
  constructor
  · ext k
    rw [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨i, hi⟩
      exact (hb.symm.trans_le (hmono.monotone (Fin.zero_le i))).trans_lt
        ((mem_bin_iff hmono i k).mp hi).1
    · intro hk
      -- Choose the last cut strictly below the coefficient, including at a cut itself.
      let cuts := Finset.univ.filter fun i => b i < k
      have hne : cuts.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb]; exact hk⟩⟩
      refine ⟨cuts.max' hne, (mem_bin_iff hmono _ _).mpr
        ⟨(Finset.mem_filter.mp (cuts.max'_mem hne)).2, ?_⟩⟩
      intro j hj
      exact le_of_not_gt fun h => hj.not_ge
        (cuts.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  · intro i j hij
    refine disjoint_left.mpr ?_
    intro k hi hj
    rw [mem_bin_iff hmono] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.1.not_ge (hi.2 j h)
    · exact hi.1.not_ge (hj.2 i h)

private lemma bin_measure {n : ℕ} {b : Fin (n + 1) → ℝ} (hmono : StrictMono b)
    (i : Fin (n + 1)) : MeasurableSet (bin b i) ∧ 0 < volume (bin b i) := by
  cases i using Fin.lastCases with
  | last =>
    rw [bin, Fin.lastCases_last, Real.volume_Ioi]
    exact ⟨measurableSet_Ioi, by simp⟩
  | cast i =>
    rw [bin, Fin.lastCases_castSucc, Real.volume_Ioc]
    exact ⟨measurableSet_Ioc, ENNReal.ofReal_pos.mpr (sub_pos.mpr (hmono Fin.castSucc_lt_succ))⟩

/-! ## C. Transmission at a fixed absorber amount -/

private lemma bin_transmission {S B u : ℝ} {I : Set ℝ} (hu : 0 < u)
    (hb : 0 < deltaH S B u I ∧ deltaH S B u I ≤ deltaG S B I) :
    deltaG S B I * Real.exp (-meanCoefficient S B u I * u) = deltaH S B u I := by
  have hg := hb.1.trans_le hb.2
  have hlog : meanCoefficient S B u I * u = Real.log (deltaG S B I / deltaH S B u I) := by
    rw [meanCoefficient, mul_right_comm, one_div, inv_mul_cancel₀ hu.ne', one_mul]
  rw [neg_mul, hlog, Real.exp_neg, Real.exp_log (div_pos hg hb.1), inv_div,
    mul_div_cancel₀ _ hg.ne']

/-- **Transmission-preserving bins for a Malkmus band.** For a homogeneous path without
scattering, positive band parameters and strictly increasing cuts starting at zero,
every bin satisfies `0 < Δh ≤ Δg`. At the absorber amount used to compute its mean
coefficient each bin contributes exactly its transmitted mass, so the finite sum
equals the band transmission integral.

Source: [A. A. Lacis and V. Oinas, *A Description of the Correlated k Distribution Method
for Modeling Nongray Gaseous Absorption, Thermal Emission, and Multiple Scattering in
Vertically Inhomogeneous Atmospheres*
(§§2.1, 3.4, pp. 9033, 9038, (7), (25)–(27))][lacis1991correlated]. -/
public theorem transmission_preserved {n : ℕ} {b : Fin (n + 1) → ℝ} {S B u : ℝ}
    (hS : 0 < S) (hB : 0 < B) (hu : 0 < u) (hb : b 0 = 0) (hmono : StrictMono b) :
    (∀ i, 0 < deltaH S B u (bin b i) ∧ deltaH S B u (bin b i) ≤ deltaG S B (bin b i)) ∧
    (∑ i : Fin (n + 1), deltaG S B (bin b i) *
      Real.exp (-meanCoefficient S B u (bin b i) * u)) =
      ∫ k in Ioi (0 : ℝ), density S B k * Real.exp (-k * u) := by
  obtain ⟨hcover, hdis⟩ := bin_partition hb hmono
  have hm (i) := (bin_measure hmono i).1
  have hsub (i) : bin b i ⊆ Ioi 0 :=
    (subset_iUnion (bin b) i).trans hcover.subset
  let F (k : ℝ) := density S B k * Real.exp (-k * u)
  have hp (k : ℝ) (hk : 0 < k) : 0 < F k :=
    mul_pos (density_pos hS hB hk) (Real.exp_pos _)
  have hle (k : ℝ) (hk : 0 < k) : F k ≤ density S B k :=
    mul_le_of_le_one_right (density_pos hS hB hk).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hu.le))
  have hd := integrableOn_density hS hB
  have hF : IntegrableOn F (Ioi 0) volume := by
    have he : Continuous (fun k : ℝ => Real.exp (-k * u)) :=
      Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    exact Integrable.mono_nonneg hd (hd.aestronglyMeasurable.mul he.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun k hk => (hp k hk).le)
      ((ae_restrict_mem measurableSet_Ioi).mono fun k hk => hle k hk)
  have hi (i) := hF.mono_set (hsub i)
  have hbounds (i) :
      0 < deltaH S B u (bin b i) ∧ deltaH S B u (bin b i) ≤ deltaG S B (bin b i) := by
    constructor
    · have hn : 0 ≤ᵐ[volume.restrict (bin b i)] F :=
        (ae_restrict_mem (hm i)).mono fun k hk => (hp k (hsub i hk)).le
      have hsupp : bin b i ⊆ Function.support F := fun k hk => (hp k (hsub i hk)).ne'
      change 0 < ∫ k in bin b i, F k
      rw [setIntegral_pos_iff_support_of_nonneg_ae hn (hi i), inter_eq_right.mpr hsupp]
      exact (bin_measure hmono i).2
    · exact setIntegral_mono_on (hi i) (hd.mono_set (hsub i)) (hm i)
        (fun k hk => hle k (hsub i hk))
  refine ⟨hbounds, ?_⟩
  have hadd := integral_iUnion_fintype hm hdis hi
  rw [hcover] at hadd
  calc
    _ = ∑ i, deltaH S B u (bin b i) :=
      Finset.sum_congr rfl fun i _ => bin_transmission hu (hbounds i)
    _ = _ := hadd.symm

end PhyslibExt.EarthScience.Malkmus
