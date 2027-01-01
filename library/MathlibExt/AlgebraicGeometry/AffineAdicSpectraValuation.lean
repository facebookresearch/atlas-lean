/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import MathlibExt.RingTheory.CompleteHuberPairBoundedness
import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.Spectrum

/-!
# The valuation of a point of an adic spectrum

A point `v` of the valuation spectrum of a ring `A` is a valuative relation; `Spectrum.valuation v`
is its canonical valuation. For a point of the adic spectrum of a complete uniform Tate Huber pair
we record bounds for the values of topologically nilpotent elements and of elements of the plus
ring. Ring homomorphisms from the plus ring to a valuation ring define points of the adic spectrum
under a continuity condition (`HuberPair.exists_point_of_valuationRing`).
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.AffineAdicSpectra

variable {A : Type*} [CommRing A]

/-- The canonical valuation of a point of the valuation spectrum, with values in the value group
with zero of its valuative relation. -/
noncomputable def Spectrum.valuation (v : Spectrum A) :
    letI := v.relation
    Valuation A (ValuativeRel.ValueGroupWithZero A) :=
  letI := v.relation
  ValuativeRel.valuation A

/-- A point `v` lies in the basic open subset given by `a` and `b` if and only if `v(a) ≤ v(b)` and
`v(b) ≠ 0`. -/
theorem mem_basicOpen_iff {v : Spectrum A} {a b : A} :
    v ∈ basicOpen a b ↔ v.valuation a ≤ v.valuation b ∧ v.valuation b ≠ 0 :=
  let := v.relation
  and_congr (Valuation.vle_iff_le (ValuativeRel.valuation A))
    (not_congr ValuativeRel.valuation_eq_zero_iff.symm)

end MathlibExt.AlgebraicGeometry.AffineAdicSpectra

namespace MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair

open Filter
open MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open scoped Topology

variable {P : HuberPair} (v : P.Space)

/-- The elements of the plus ring of a complete uniform Tate Huber pair have value at most one at
every point of the adic spectrum. -/
theorem valuation_le_one {a : P.ring} (ha : a ∈ P.plus) : v.1.valuation a ≤ 1 :=
  let := v.1.relation
  (Valuation.vle_one_iff (ValuativeRel.valuation P.ring)).mp (v.2.2 a ha)

/-- The elements of value smaller than a non-zero value form a neighbourhood of zero. -/
private theorem setOf_valuation_lt_mem_nhds {b : P.ring} (hb : v.1.valuation b ≠ 0) :
    {a | v.1.valuation a < v.1.valuation b} ∈ 𝓝 (0 : P.ring) := by
  refine IsOpen.mem_nhds ?_ ?_
  · let := v.1.relation
    have h := v.2.1 b
    simp only [Valuation.vlt_iff_lt (ValuativeRel.valuation P.ring)] at h
    exact h
  · rw [Set.mem_ofPred_eq, map_zero]
    exact zero_lt_iff.mpr hb

/-- The topologically nilpotent elements of a complete uniform Tate Huber pair have value less than
one at every point of the adic spectrum. This is `PerfectoidVDescent.vlt_one_of_space`, stated for
the canonical valuation of the point. -/
theorem valuation_lt_one {a : P.ring} (ha : IsTopologicallyNilpotent a) :
    v.1.valuation a < 1 :=
  let := v.1.relation
  (Valuation.vlt_one_iff (ValuativeRel.valuation P.ring)).mp
    (MathlibExt.AlgebraicGeometry.PerfectoidVDescent.vlt_one_of_space ha v)

/-- Let `v` be a point of the adic spectrum of a complete uniform Tate Huber pair, let `t` be a
topologically nilpotent element and let `b` be an element with `v(b) ≠ 0`. For all large `n`, the
elements `tⁿ a` with `a` powerbounded have value less than `v(b)`. -/
theorem eventually_forall_valuation_pow_mul_lt {t : P.ring} (ht : IsTopologicallyNilpotent t)
    {b : P.ring} (hb : v.1.valuation b ≠ 0) :
    ∀ᶠ n in atTop, ∀ a ∈ P.powerbounded, v.1.valuation (t ^ n * a) < v.1.valuation b :=
  eventually_forall_pow_mul_mem ht (setOf_valuation_lt_mem_nhds v hb)

/-- Let `ψ` be a ring homomorphism from the plus ring of a complete uniform Tate Huber pair to a
valuation ring. Suppose that `ψ` maps a pseudouniformizer `t` in the plus ring to a non-zero
non-unit, and that every non-zero value of `ψ` divides a power of `ψ t`. Then there is a point of
the adic spectrum at which, for `r` and `s` in the plus ring, the value of `r` is at most the value
of `s` if and only if `ψ s` divides `ψ r`. -/
theorem exists_point_of_valuationRing {t : P.plus} (ht : IsPseudouniformizer (t : P.ring))
    {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] (ψ : P.plus →+* O) (h0 : ψ t ≠ 0)
    (h1 : ¬IsUnit (ψ t)) (h : ∀ r, ψ r = 0 ∨ ∃ n : ℕ, ψ r ∣ ψ t ^ n) :
    ∃ v : P.Space, ∀ r s : P.plus, v.1.relation.vle (r : P.ring) s ↔ ψ s ∣ ψ r := by
  have := isLocalization_away_of_isOpen P.plus_open ht
  let K := FractionRing O
  have hu : IsUnit (((algebraMap O K).comp ψ) t) := by
    rw [RingHom.comp_apply, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr h0
  let F : P.ring →+* K := IsLocalization.Away.lift t hu
  have hF : ∀ r : P.plus, F r = algebraMap O K (ψ r) := fun r =>
    IsLocalization.Away.lift_eq t hu r
  let val : Valuation P.ring (ValuationRing.ValueGroup O K) := (ValuationRing.valuation O K).comap F
  have hval : ∀ r s : P.plus, val r ≤ val s ↔ ψ s ∣ ψ r := fun r s => by
    rw [Valuation.comap_apply, Valuation.comap_apply, hF, hF]
    exact (ValuationRing.integers O K).le_iff_dvd
  have hle : ∀ r : P.plus, val r ≤ 1 := fun r => by
    have := (hval r 1).mpr (by rw [map_one]; exact one_dvd _)
    rwa [Subring.coe_one, map_one] at this
  have hval0 : ∀ r : P.plus, val r ≠ 0 → ψ r ≠ 0 := fun r hr h2 => hr (by
    rw [Valuation.comap_apply, hF, h2, map_zero, map_zero])
  have ht0 : val t ≠ 0 := (ht.isUnit.map val).ne_zero
  have ht1 : val t < 1 := by
    refine lt_of_le_of_ne (hle t) fun h2 => h1 ?_
    have := (hval 1 t).mp (by rw [Subring.coe_one, map_one, h2])
    rw [map_one] at this
    exact isUnit_of_dvd_one this
  refine ⟨⟨⟨ValuativeRel.ofValuation val⟩, fun s => ?_, fun a ha => ?_⟩, hval⟩
  · rw [P.isOpen_iff ht]
    intro z hz
    have hz' : val z < val s := not_le.mp hz
    have hs0 : val s ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hz')
    obtain ⟨k, hk⟩ := (ht.isTopologicallyNilpotent.eventually_pow_mul_mem
      (P.plus_open.mem_nhds (zero_mem P.plus)) s).exists
    have hk' : val ((⟨_, hk⟩ : P.plus) : P.ring) = val t ^ k * val s := by
      rw [map_mul, map_pow]
    obtain ⟨n, hn⟩ := (h ⟨_, hk⟩).resolve_left (hval0 _ (by
      rw [hk']
      exact mul_ne_zero (pow_ne_zero _ ht0) hs0))
    have hns : val t ^ n ≤ val s := by
      have h2 := (hval (t ^ n) ⟨_, hk⟩).mpr (by rwa [map_pow])
      rw [hk', Subring.coe_pow, map_pow] at h2
      exact h2.trans (mul_le_of_le_one_left' (pow_le_one' ht1.le k))
    refine ⟨n + 2, fun y hy => not_le.mpr ((val.map_add _ _).trans_lt (max_lt hz' ?_))⟩
    have hty : (t : P.ring) * y ∈ P.plus :=
      P.mem_plus_of_isTopologicallyNilpotent
        (isTopologicallyNilpotent_mul ht.isTopologicallyNilpotent hy)
    rw [pow_succ, mul_assoc, map_mul, map_pow]
    calc _ ≤ val t ^ (n + 1) := mul_le_of_le_one_right' (hle ⟨_, hty⟩)
      _ < val t ^ n := pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr ht0) ht1 (Nat.lt_succ_self n)
      _ ≤ val s := hns
  · change val a ≤ val 1
    rw [map_one]
    exact hle ⟨a, ha⟩

end MathlibExt.RingTheory.CompleteHuberPairModels.HuberPair
