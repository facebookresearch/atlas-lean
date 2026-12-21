/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

/-!
# Counting small variations in new-information zones

`MetaMathlibExt.zeckNIZ_count_small_values` counts cylinders by the parity of their
order and the remainder after the shift crosses the Fibonacci cutoff.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Nat (fib zeckendorf)

private theorem prefix_eq {v k : ℕ} (hv : v < fib (k + 2)) :
    zeckAdicPrefixValue k (zeckAdicOfNat v) = v := by
  have : Trans (fun a b : ℕ => b + 2 ≤ a) (fun a b : ℕ => b + 2 ≤ a)
      (fun a b : ℕ => b + 2 ≤ a) := ⟨fun h₁ h₂ => by omega⟩
  have hp := (List.isChain_iff_pairwise (R := fun a b : ℕ => b + 2 ≤ a)).mp
    (Nat.isZeckendorfRep_zeckendorf v)
  rw [List.pairwise_append] at hp
  have hnd : (zeckendorf v).Nodup := hp.1.imp fun h => by omega
  have hs : (zeckendorf v).toFinset ⊆ Finset.Icc 2 (k + 1) := by
    intro i hi
    rw [List.mem_toFinset] at hi
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := fib) hi)
    rw [Nat.sum_zeckendorf_fib] at hle
    refine Finset.mem_Icc.mpr ⟨hp.2.2 i hi 0 (List.mem_singleton_self 0), ?_⟩
    by_contra! h
    exact hv.not_ge ((Nat.fib_mono h).trans hle)
  unfold zeckAdicPrefixValue
  simp only [zeckAdicOfNat, decide_eq_true_eq, ← List.mem_toFinset]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs, List.sum_toFinset _ hnd,
    Nat.sum_zeckendorf_fib]

private theorem length_step {k w : ℕ} (hw : w < fib k) :
    (zeckendorf (fib (k + 1) + w)).length = (zeckendorf w).length + 1 := by
  have hf : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  have hg : Nat.greatestFib (fib (k + 1) + w) = k + 1 := by
    apply le_antisymm _ (Nat.le_greatestFib.mpr (Nat.le_add_right _ _))
    apply Nat.lt_add_one_iff.mp
    apply Nat.greatestFib_lt.mpr
    change fib (k + 1) + w < fib (k + 2)
    omega
  have hp : 0 < fib (k + 1) := Nat.fib_pos.mpr (by omega)
  rw [Nat.zeckendorf_of_pos (show 0 < fib (k + 1) + w by omega), hg,
    Nat.add_sub_cancel_left, List.length_cons]

private noncomputable def variation (r k w : ℕ) : ℤ :=
  zeckAdicVariation r (zeckAdicOfNat (fib k + w - r))

-- Keeping the remainder w fixed adds one input digit every two orders.
private theorem variation_step {r k w : ℕ} (hk : 1 ≤ k) (hr : r < fib (k - 1))
    (hw : w < r) : variation r (k + 2) w = variation r k w - 1 := by
  have hf : fib (k + 2) = fib k + fib (k + 1) := Nat.fib_add_two
  have h₁ := hr.trans_le (Nat.fib_mono (show k - 1 ≤ k by omega))
  have h₂ := h₁.trans_le (Nat.fib_mono (show k ≤ k + 1 by omega))
  have hlen := length_step (hw.trans hr)
  rw [Nat.sub_add_cancel hk] at hlen
  unfold variation
  rw [zeckAdicVariation_zeckAdicOfNat, zeckAdicVariation_zeckAdicOfNat,
    Nat.sub_add_cancel (show r ≤ fib (k + 2) + w by omega),
    Nat.sub_add_cancel (show r ≤ fib k + w by omega),
    show fib (k + 2) + w - r = fib (k + 1) + (fib k + w - r) by omega,
    length_step (hw.trans h₂), hlen,
    length_step (show fib k + w - r < fib k by omega)]
  omega

private theorem variation_iterate {r k w : ℕ} (hk : 1 ≤ k) (hr : r < fib (k - 1))
    (hw : w < r) (n : ℕ) :
    variation r (k + 2 * n) w = variation r k w - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, variation_step (by omega)
      (hr.trans_le (Nat.fib_mono (by omega))) hw, ih]
    omega

private theorem window {r ℓ k v : ℕ} (hℓ : 2 ≤ ℓ) (hr : fib ℓ ≤ r)
    (hr' : r < fib (ℓ + 1)) (hk : ℓ + 1 < k) :
    (v < fib (k + 2) ∧ zeckAdicOfNat v ∈ zeckNIZ r k) ↔ fib k ≤ v + r ∧ v < fib k := by
  have hz := (zeckNIZ_levels hℓ hr hr' (zeckAdicOfNat_mem_zeckAdic v)).2.2.2 k hk
  constructor
  · rintro ⟨hv, h⟩
    rwa [hz, prefix_eq hv] at h
  · intro h
    have hv := h.2.trans_le (Nat.fib_mono (show k ≤ k + 2 by omega))
    exact ⟨hv, hz.mpr (by rwa [prefix_eq hv])⟩

end Helpers

open Nat (fib zeckendorf) in
/-- **Exactly $2r$ new-information cylinders carry each small value.** Let $r \ge 1$, and let
$F_n$ denote the $n$-th Fibonacci number ($F_1 = F_2 = 1$). There is an integer $D$ such that for
every integer $d \le D$ there are exactly $2r$ pairs $(k, v)$ of natural numbers with
$v < F_{k+2}$ such that the Zeckendorf digit sequence $i(v)$ of $v$ lies in the new-information
zone $\mathrm{NIZ}_k$ (for the shift $r$) and the variation $\Delta^{(r)}$ satisfies
$\Delta^{(r)}(i(v)) = d$.

A pair $(k, v)$ stands for the cylinder of order $k$ whose name is the Zeckendorf expansion of
$v$, so the $2r$ cylinders may have equal orders.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 37 (`jis-2024-24.3.2-prop-37`). -/
public theorem zeckNIZ_count_small_values {r : ℕ} (hr : 1 ≤ r) :
    ∃ D : ℤ, ∀ d ≤ D,
      {p : ℕ × ℕ | p.2 < Nat.fib (p.1 + 2) ∧ zeckAdicOfNat p.2 ∈ zeckNIZ r p.1 ∧
        zeckAdicVariation r (zeckAdicOfNat p.2) = d}.encard = 2 * r
    := by
  let ℓ := Nat.greatestFib r
  have hℓ : 2 ≤ ℓ := Nat.le_greatestFib.mpr hr
  have hlo : fib ℓ ≤ r := Nat.fib_greatestFib_le r
  have hhi : r < fib (ℓ + 1) := Nat.lt_fib_greatestFib_add_one r
  let K := ℓ + 4
  let L := (Finset.range (fib (K + 3))).sup fun v => (zeckendorf v).length
  refine ⟨-(L : ℤ) - 1, fun d hd => ?_⟩
  have large (v : ℕ) (hv : v < fib (K + 3)) :
      d < zeckAdicVariation r (zeckAdicOfNat v) := by
    have h : (zeckendorf v).length ≤ L :=
      Finset.le_sup (f := fun u => (zeckendorf u).length) (Finset.mem_range.mpr hv)
    rw [zeckAdicVariation_zeckAdicOfNat]
    omega
  have cut (k : ℕ) (hk : K ≤ k) : r < fib (k - 1) :=
    hhi.trans_le (Nat.fib_mono (by omega))
  let labels := Finset.range 2 ×ˢ Finset.range r
  have size : (labels : Set (ℕ × ℕ)).encard = 2 * r := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    simp [labels]
  rw [← size]
  apply Set.encard_congr
  refine Set.BijOn.equiv (fun p : ℕ × ℕ => ((p.1 - K) % 2, p.2 + r - fib p.1)) ?_
  have describe (k v : ℕ) (h : v < fib (k + 2) ∧ zeckAdicOfNat v ∈ zeckNIZ r k ∧
      zeckAdicVariation r (zeckAdicOfNat v) = d) :
      K ≤ k ∧ fib k ≤ v + r ∧ v < fib k := by
    have hk : K ≤ k := by
      by_contra! hlt
      exact (large v (h.1.trans_le (Nat.fib_mono (by omega)))).ne h.2.2.symm
    exact ⟨hk, (window hℓ hlo hhi (by omega)).mp ⟨h.1, h.2.1⟩⟩
  have formula (k v : ℕ) (hk : K ≤ k) (hv : fib k ≤ v + r) (hv' : v < fib k)
      (he : zeckAdicVariation r (zeckAdicOfNat v) = d) :
      variation r (K + (k - K) % 2) (v + r - fib k) - ((k - K) / 2 : ℕ) = d := by
    rw [← variation_iterate (by omega) (cut _ (by omega)) (by omega),
      show K + (k - K) % 2 + 2 * ((k - K) / 2) = k by omega, variation,
      Nat.add_sub_cancel' hv, Nat.add_sub_cancel, he]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, v⟩ h
    obtain ⟨_, _, hv⟩ := describe k v h
    simp only [labels, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨k, v⟩ h ⟨j, u⟩ g e
    obtain ⟨hk, hv, hv'⟩ := describe k v h
    obtain ⟨hj, hu, hu'⟩ := describe j u g
    have e₁ := formula k v hk hv hv' h.2.2
    have e₂ := formula j u hj hu hu' g.2.2
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2] at e₁
    have : k = j := by omega
    subst j
    exact Prod.ext rfl (show v = u by omega)
  · rintro ⟨a, w⟩ h
    simp only [labels, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h
    have hrk := (cut (K + a) (by omega)).trans_le
      (Nat.fib_mono (show K + a - 1 ≤ K + a by omega))
    have hb : d < variation r (K + a) w :=
      large _ (lt_of_lt_of_le (show fib (K + a) + w - r < fib (K + a) by omega)
        (Nat.fib_mono (by omega)))
    let n := (variation r (K + a) w - d).toNat
    let k := K + a + 2 * n
    let v := fib k + w - r
    have hk : K ≤ k := by unfold k; omega
    have hr' := (cut k hk).trans_le (Nat.fib_mono (show k - 1 ≤ k by omega))
    have hv : v + r = fib k + w := Nat.sub_add_cancel (by omega)
    have hz := (window (v := v) (k := k) hℓ hlo hhi (by omega)).mpr ⟨by omega, by omega⟩
    refine ⟨(k, v), ⟨hz.1, hz.2, ?_⟩, ?_⟩
    · change variation r (K + a + 2 * n) w = d
      rw [variation_iterate (by omega) (cut _ (by omega)) h.2]
      unfold n
      omega
    · change ((k - K) % 2, v + r - fib k) = (a, w)
      exact Prod.ext (show (k - K) % 2 = a by unfold k; omega)
        (show v + r - fib k = w by omega)

end

end MetaMathlibExt
