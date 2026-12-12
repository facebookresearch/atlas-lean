/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.RamificationInertia.DifferentRamificationForms

/-!
# The different of the layers of a totally ramified ℤ_p-extension

This file proves Fontaine–Ouyang, *Theory of p-adic Galois Representations*, Proposition 1.98,
(1.70), from (1.54) and the shape (1.68) of the upper ramification groups of the layers. Let
`K_∞ / K` be a totally ramified Galois extension with group `Γ ≅ ℤ_p`, `Γ_n = Γ^{p^n}`,
`K_n = K_∞^{Γ_n}`, and let `Γ^v = Γ_n` for `v_n < v ≤ v_{n+1}`, with `v_{n+1} = v_n + e` for large
`n`. By (1.68), `|Gal(K_n/K)^v| = p^{n-i}` for `v_i < v ≤ v_{i+1}`, `i < n`, and `1` for `v > v_n`;
by (1.54), `v_K(𝔇_{K_n/K}) = ∫_{-1}^{∞} (1 - |Gal(K_n/K)^v|⁻¹) dv`. The proof of
Proposition 1.98 evaluates this integral as `e n + c + p⁻ⁿ a_n` with `c` a constant and `(a_n)`
bounded.

## Main results

* `exists_integral_upperJumps_eq_linear_add_bounded`: the computation of the integral, for
  real-valued jump data: if `g n u = p ^ (n - i)` on `(v i, v (i + 1)]` for `i < n` and
  `g n u = 1` for `u > v n`, where `v` is monotone with `v 0 = -1` and `v (i + 1) = v i + e` for
  `i ≥ n₁`, then `∫_{-1}^{∞} (1 - (g n u)⁻¹) du = e n + c + p⁻ⁿ a n` with `a` bounded.
* `IsDiscreteValuationRing.exists_different_layers_eq_linear_add_bounded`: (1.70) for a family of
  finite Galois extensions `L n / K` whose upper ramification groups have the orders of (1.68),
  through (1.54) (`different_ramification_properties_of_separable_residueField`).

## Scope

The orders of the upper ramification groups, (1.68), and the eventual step `v_{i+1} = v_i + e` are
hypotheses, so the statement of Proposition 1.98 for a ℤ_p-extension follows only once they are
supplied. The lowest break is normalized
to `v 0 = -1`, so that `G^v` is the whole group on `(-1, v 1]`. The base `p > 1` and the step `e`
are arbitrary real numbers in the computation, and `p > 1` is a natural number in the
specialization. As in (1.54), `v_K(𝔇_{L/K})` is the exponent of `𝔪_B` in the different divided by
the ramification index `e_{L/K} = (𝔪_B).ramificationIdx A`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §1.4.2,
  p. 37, formula (1.68), and p. 38, Proposition 1.98, formula (1.70), and its proof; §1.3.5,
  Proposition 1.82, formula (1.54).
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, earlier version
  (https://www.imo.universite-paris-saclay.fr/~fontaine/galoisrep.pdf): Appendix A, §A.4.2,
  formula (A.34), and p. 202, Proposition A.91, and its proof.
-/

@[expose] public section

open IsLocalRing MeasureTheory

section Computation

-- The integral over `(-1, ∞)` of a function that is constant on each `(v i, v (i + 1)]`, `i < n`,
-- and vanishes beyond `v n`, as the sum over the jumps.
private theorem integral_Ioi_eq_sum_jumps {v : ℕ → ℝ} (hv : Monotone v) (hv0 : v 0 = -1)
    {n : ℕ} {f : ℝ → ℝ} {b : ℕ → ℝ}
    (hf : ∀ i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)), f u = b i)
    (hf_top : ∀ u, v n < u → f u = 0) :
    ∫ u in Set.Ioi (-1 : ℝ), f u = ∑ i ∈ Finset.range n, (v (i + 1) - v i) * b i := by
  have hle : ∀ i, v i ≤ v (i + 1) := fun i => hv (Nat.le_succ i)
  have hn : -1 ≤ v n := hv0 ▸ hv (Nat.zero_le n)
  have hpiece : ∀ i, i < n → ∫ u in v i..v (i + 1), f u = (v (i + 1) - v i) * b i := by
    intro i hi
    rw [intervalIntegral.integral_of_le (hle i),
      setIntegral_congr_fun measurableSet_Ioc (fun u hu => hf i hi u hu), setIntegral_const,
      Real.volume_real_Ioc_of_le (hle i), smul_eq_mul]
  have hint : ∀ i, i < n → IntervalIntegrable f volume (v i) (v (i + 1)) := by
    intro i hi
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)).mpr ?_
    exact (integrableOn_const measure_Ioc_lt_top.ne).congr_fun
      (fun u hu => (hf i hi u hu).symm) measurableSet_Ioc
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self (s := Set.Ioc (-1) (v n)) (fun u hu => hf_top u ?_),
    ← intervalIntegral.integral_of_le hn, ← hv0,
    ← intervalIntegral.sum_integral_adjacent_intervals hint]
  · exact Finset.sum_congr rfl fun i hi => hpiece i (Finset.mem_range.mp hi)
  · by_contra h
    exact hu.2 ⟨hu.1, not_lt.mp h⟩

-- After the eventual step, the jumps grow linearly and their weighted sums geometrically.
private theorem jumps_add {p e : ℝ} (hp : 1 < p) {v : ℕ → ℝ} {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e) (m : ℕ) :
    v (n₁ + m) = v n₁ + e * m ∧
      ∑ i ∈ Finset.range (n₁ + m), (v (i + 1) - v i) * p ^ i =
        ∑ i ∈ Finset.range n₁, (v (i + 1) - v i) * p ^ i +
          e * (p ^ (n₁ + m) - p ^ n₁) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := hstep (n₁ + m) (Nat.le_add_right n₁ m)
    rw [← add_assoc, Finset.sum_range_succ, ih.2, hs, ih.1]
    refine ⟨by push_cast; ring, ?_⟩
    field_simp
    ring

-- The sum over the jumps, for `n ≥ n₁`.
private theorem sum_jumps_eq {p e : ℝ} (hp : 1 < p) {v : ℕ → ℝ} (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e) {n : ℕ} (hn : n₁ ≤ n) :
    ∑ i ∈ Finset.range n, (v (i + 1) - v i) * (1 - (p ^ (n - i))⁻¹) =
      e * n + (v n₁ - e * n₁ + 1 - e / (p - 1)) +
        (p ^ n)⁻¹ * (e * p ^ n₁ / (p - 1) -
          ∑ i ∈ Finset.range n₁, (v (i + 1) - v i) * p ^ i) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hpn : p ^ n ≠ 0 := pow_ne_zero n hp0
  have hsplit : ∑ i ∈ Finset.range n, (v (i + 1) - v i) * (1 - (p ^ (n - i))⁻¹) =
      (v n - v 0) - (p ^ n)⁻¹ * ∑ i ∈ Finset.range n, (v (i + 1) - v i) * p ^ i := by
    rw [← Finset.sum_range_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_sub₀ p hp0 (Finset.mem_range.mp hi).le]
    field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨h1, h2⟩ := jumps_add hp hstep m
  rw [hsplit, h1, h2, hv0]
  field_simp
  push_cast
  ring

/-- **The integral of (1.70)** (Fontaine–Ouyang, proof of Proposition 1.98; Proposition A.91 in an
earlier version). For the layers `K_n / K` of a totally ramified ℤ_p-extension of a `p`-adic field
`K`, Fontaine–Ouyang obtain `v_K(𝔇_{K_n/K}) = e n + c + p⁻ⁿ a_n` with `(a_n)` bounded, using
`g n u = |Gal(K_n/K)^u|` in the integral below. This theorem is that computation for arbitrary real
jump data. Let `p > 1` and `e` be real numbers, and `v : ℕ → ℝ` a monotone sequence with
`v 0 = -1` and `v (i + 1) = v i + e` for `i ≥ n₁`. For each `n : ℕ` let `g n : ℝ → ℝ` take the
value `p ^ (n - i)` on `(v i, v (i + 1)]` for
`i < n`, and the value `1` on `(v n, ∞)`. Then there are a constant `c` and a bounded sequence
`(a n)` with

`∫_{-1}^{∞} (1 - (g n u)⁻¹) du = e n + c + p⁻ⁿ a n`

for all `n`, the integral being over `(-1, ∞)`. -/
theorem exists_integral_upperJumps_eq_linear_add_bounded {p e : ℝ} (hp : 1 < p) {v : ℕ → ℝ}
    (hv : Monotone v) (hv0 : v 0 = -1) {n₁ : ℕ} (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    {g : ℕ → ℝ → ℝ}
    (hg : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)), g n u = p ^ (n - i))
    (hg_top : ∀ n u, v n < u → g n u = 1) :
    ∃ c : ℝ, ∃ a : ℕ → ℝ, (∃ C, ∀ n, |a n| ≤ C) ∧
      ∀ n : ℕ, ∫ u in Set.Ioi (-1 : ℝ), (1 - (g n u)⁻¹) = e * n + c + (p ^ n)⁻¹ * a n := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set c : ℝ := v n₁ - e * n₁ + 1 - e / (p - 1)
  set K : ℝ := e * p ^ n₁ / (p - 1) - ∑ i ∈ Finset.range n₁, (v (i + 1) - v i) * p ^ i
  set D : ℕ → ℝ := fun n => ∫ u in Set.Ioi (-1 : ℝ), (1 - (g n u)⁻¹)
  have hD : ∀ n, n₁ ≤ n → D n = e * n + c + (p ^ n)⁻¹ * K := fun n hn => by
    rw [← sum_jumps_eq hp hv0 hstep hn]
    exact integral_Ioi_eq_sum_jumps hv hv0 (fun i hi u hu => by rw [hg n i hi u hu])
      (fun u hu => by rw [hg_top n u hu, inv_one, sub_self])
  set a : ℕ → ℝ := fun n => p ^ n * (D n - e * n - c)
  have ha : ∀ n, n₁ ≤ n → a n = K := fun n hn => by
    simp only [a, hD n hn]
    field_simp
    ring
  refine ⟨c, a, ⟨|K| + ∑ m ∈ Finset.range n₁, |a m|, fun n => ?_⟩, fun n => ?_⟩
  · rcases lt_or_ge n n₁ with hn | hn
    · exact (Finset.single_le_sum (fun m _ => abs_nonneg (a m))
        (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_left (abs_nonneg K))
    · rw [ha n hn]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => abs_nonneg (a m))
  · change D n = _
    simp only [a]
    field_simp
    ring

end Computation

namespace IsDiscreteValuationRing

/-- **Different of the layers of a totally ramified ℤ_p-extension, from the upper ramification
jumps** (Fontaine–Ouyang, Proposition 1.98, (1.70), from (1.54) and (1.68); Proposition A.91 in an
earlier version). For the layers `K_n / K` of a totally ramified ℤ_p-extension of a `p`-adic field
`K`, Fontaine–Ouyang obtain `v_K(𝔇_{K_n/K}) = e n + c + p⁻ⁿ a_n` with `(a_n)` bounded, using
`g n u = |Gal(K_n/K)^u|` in the integral of (1.54). This theorem gives the same conclusion for any
family of finite Galois extensions `L n / K`, which need not form a tower, whose upper ramification
groups have the orders that (1.68) gives for the layers. Let `A` be a discrete valuation ring with
fraction field `K`, and for each `n : ℕ` let `L n / K` be a finite Galois
extension in the setting of `different_ramification_properties_of_separable_residueField`: `B n`
the integral closure of `A` in `L n`, a discrete valuation ring and a finite flat `A`-module with
separable residue field extension and local structure map, and `G n` a finite Galois group of
`B n` over `A`. Let `p > 1` be a natural number, `e` a real number, and `v : ℕ → ℝ` a monotone
sequence with `v 0 = -1` and `v (i + 1) = v i + e` for `i ≥ n₁`. Suppose that the upper
ramification groups `(G n)^u` at `𝔪_{B n}` have order `p ^ (n - i)` for `v i < u ≤ v (i + 1)`,
`i < n`, and order `1` for `u > v n`, as (1.68) gives for the layers `K_n / K`. Then there are a
constant `c` and a bounded sequence `(a n)` with

`v_K(𝔇_{L n/K}) = e n + c + p⁻ⁿ a n`

for all `n`, where `v_K(𝔇_{L n/K})` is the exponent of `𝔪_{B n}` in the different divided by the
ramification index `(𝔪_{B n}).ramificationIdx A`. -/
theorem exists_different_layers_eq_linear_add_bounded
    {A : Type*} (K : Type*) (L : ℕ → Type*) {B G : ℕ → Type*}
    [CommRing A] [Field K] [Algebra A K] [IsDomain A]
    [IsDiscreteValuationRing A] [IsFractionRing A K]
    [∀ n, CommRing (B n)] [∀ n, Field (L n)] [∀ n, Algebra (B n) (L n)] [∀ n, Algebra A (B n)]
    [∀ n, Algebra K (L n)] [∀ n, Algebra A (L n)] [∀ n, IsScalarTower A K (L n)]
    [∀ n, IsScalarTower A (B n) (L n)] [∀ n, FiniteDimensional K (L n)]
    [∀ n, Algebra.IsSeparable K (L n)] [∀ n, IsIntegralClosure (B n) A (L n)]
    [∀ n, IsDomain (B n)] [∀ n, IsDiscreteValuationRing (B n)]
    [∀ n, Module.IsTorsionFree A (B n)]
    [∀ n, IsLocalHom (algebraMap A (B n))] [∀ n, Module.Finite A (B n)]
    [∀ n, Algebra.HasSeparableResidueFieldsAt A (B n) (maximalIdeal A)]
    [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, MulSemiringAction (G n) (B n)]
    [∀ n, IsGaloisGroup (G n) A (B n)]
    {p : ℕ} (hp : 1 < p) {e : ℝ} {v : ℕ → ℝ} (hv : Monotone v) (hv0 : v 0 = -1) {n₁ : ℕ}
    (hstep : ∀ i, n₁ ≤ i → v (i + 1) = v i + e)
    (hG : ∀ n i, i < n → ∀ u ∈ Set.Ioc (v i) (v (i + 1)),
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) = p ^ (n - i))
    (hG_top : ∀ n u, v n < u →
      Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) = 1) :
    ∃ c : ℝ, ∃ a : ℕ → ℝ, (∃ C, ∀ n, |a n| ≤ C) ∧ ∀ n : ℕ,
      ((emultiplicity (maximalIdeal (B n)) (differentIdeal A (B n))).toNat : ℝ) /
          (maximalIdeal (B n)).ramificationIdx A = e * n + c + ((p : ℝ) ^ n)⁻¹ * a n := by
  obtain ⟨c, a, hC, h⟩ := exists_integral_upperJumps_eq_linear_add_bounded
    (p := (p : ℝ)) (Nat.one_lt_cast.mpr hp) hv hv0 hstep
    (g := fun n u => (Nat.card (Ideal.upperRamificationGroup (G n) (maximalIdeal (B n)) u) : ℝ))
    (fun n i hi u hu => by simp only [hG n i hi u hu, Nat.cast_pow])
    (fun n u hu => by simp only [hG_top n u hu, Nat.cast_one])
  refine ⟨c, a, hC, fun n => ?_⟩
  classical
  have := Fintype.ofFinite (G n)
  obtain ⟨x, hx⟩ := (different_ramification_properties_of_separable_residueField K (L n)
    (A := A) (B := B n) (G := G n)).1
  rw [((different_ramification_properties_of_separable_residueField K (L n)
    (A := A) (B := B n) (G := G n)).2 x hx).2.2.2.2]
  exact h n

end IsDiscreteValuationRing
