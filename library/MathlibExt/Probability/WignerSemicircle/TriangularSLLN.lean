/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A strong law of large numbers for symmetric arrays

For an array `Z i j` (`i, j ∈ ℕ`) of random variables whose entries `Z i j`, `i ≤ j`, are
independent and identically distributed, with `Z 0 0` integrable, almost surely
`n⁻² ∑_{i, j < n} Z_{min(i,j), max(i,j)} → 𝔼 [Z_{0,0}]`. The proof enumerates the pairs `i ≤ j`
so that those with `j < n` come first and applies the strong law of large numbers (Etemadi) along
the triangular numbers; the diagonal contributes `O(n)` (Tao, *Topics in Random Matrix Theory*,
proof of Theorem 2.4.2).
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TriangularSLLN

/-- The triangular number `n (n + 1) / 2`, defined by recursion. -/
private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := rfl

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tri_succ, mul_add, ih]; ring

private lemma le_tri (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [tri_succ]; omega

private lemma tri_mono : Monotone tri := monotone_nat_of_le_succ fun n => by rw [tri_succ]; omega

/-- The position of the pair `(i, j)`, `i ≤ j`, when the pairs are listed column by column:
`(0, 0), (0, 1), (1, 1), (0, 2), …`. -/
private def index (p : {p : ℕ × ℕ // p.1 ≤ p.2}) : ℕ := tri p.1.2 + p.1.1

private lemma index_injective : Function.Injective index := by
  have key : ∀ {a b c d : ℕ}, a ≤ b → b < d → tri b + a < tri d + c := by
    intro a b c d hab hbd
    have := tri_mono (show b + 1 ≤ d by omega)
    rw [tri_succ] at this
    omega
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ h
  simp only [index] at h hij hij'
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · exact absurd h (key hij hlt).ne
  · obtain rfl : i = i' := by omega
    rfl
  · exact absurd h (key hij' hgt).ne'

private lemma index_surjective : Function.Surjective index := by
  intro k
  have hex : ∃ j, k < tri (j + 1) := ⟨k, by have := le_tri (k + 1); omega⟩
  obtain ⟨j, hj, hj'⟩ : ∃ j, k < tri (j + 1) ∧ tri j ≤ k := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | j
    · exact Nat.zero_le _
    · exact not_lt.1 (Nat.find_min hex (by omega))
  rw [tri_succ] at hj
  exact ⟨⟨(k - tri j, j), show k - tri j ≤ j by omega⟩, show tri j + (k - tri j) = k by omega⟩

/-- The enumeration of the pairs `i ≤ j` inverse to `index`. -/
private noncomputable def enum : ℕ ≃ {p : ℕ × ℕ // p.1 ≤ p.2} :=
  (Equiv.ofBijective index ⟨index_injective, index_surjective⟩).symm

private lemma enum_index (p : {p : ℕ × ℕ // p.1 ≤ p.2}) : enum (index p) = p :=
  Equiv.ofBijective_symm_apply_apply _ _ p

/-- The first `tri n` terms of the enumeration are the pairs `i ≤ j < n`. -/
private lemma sum_range_tri (G : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (tri n), G (enum k).1.1 (enum k).1.2 =
      ∑ j ∈ range n, ∑ i ∈ range (j + 1), G i j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ, sum_range_add, ih, sum_range_succ (fun j => ∑ i ∈ range (j + 1), G i j)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [show enum (tri n + i) = ⟨(i, n), hin⟩ from enum_index ⟨(i, n), hin⟩]

/-- A sum over the square `[0, n)²` of a function of `(min, max)`. -/
private lemma sum_sq_eq (G : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, G (min i j) (max i j) =
      2 * ∑ j ∈ range n, ∑ i ∈ range (j + 1), G i j - ∑ i ∈ range n, G i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∀ i, ∑ j ∈ range (n + 1), G (min i j) (max i j) =
        ∑ j ∈ range n, G (min i j) (max i j) + G (min i n) (max i n) := fun i =>
      sum_range_succ _ _
    have e2 : ∑ j ∈ range (n + 1), ∑ i ∈ range (j + 1), G i j =
        ∑ j ∈ range n, ∑ i ∈ range (j + 1), G i j + (∑ i ∈ range n, G i n + G n n) := by
      rw [sum_range_succ, sum_range_succ]
    have e3 : ∑ i ∈ range (n + 1), G i i = ∑ i ∈ range n, G i i + G n n := sum_range_succ _ _
    have h1 : ∑ j ∈ range n, G (min n j) (max n j) = ∑ j ∈ range n, G j n :=
      sum_congr rfl fun j hj => by
        have := mem_range.1 hj
        rw [min_eq_right this.le, max_eq_left this.le]
    have h2 : ∑ i ∈ range n, G (min i n) (max i n) = ∑ i ∈ range n, G i n :=
      sum_congr rfl fun i hi => by
        have := mem_range.1 hi
        rw [min_eq_left this.le, max_eq_right this.le]
    rw [e2, e3, sum_range_succ]
    simp only [e1, sum_add_distrib, ih, h1, h2, min_self, max_self]
    ring

private lemma sum_fin_fin (g : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, g i j = ∑ i ∈ range n, ∑ j ∈ range n, g i j :=
  calc ∑ i : Fin n, ∑ j : Fin n, g i j = ∑ i : Fin n, ∑ j ∈ range n, g i j :=
        sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => g i j) n
    _ = ∑ i ∈ range n, ∑ j ∈ range n, g i j :=
        Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, g i j) n

end TriangularSLLN

open TriangularSLLN in
/-- **Strong law of large numbers for a symmetric array.** Let `Z i j` (`i, j ∈ ℕ`) be random
variables with the entries `Z i j`, `i ≤ j`, independent and identically distributed, and with
`Z 0 0` integrable. Then almost surely
`n⁻² ∑_{i, j < n} Z_{min(i,j), max(i,j)} → 𝔼 [Z_{0,0}]` as `n → ∞`. -/
theorem ae_tendsto_inv_sq_mul_sum_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℕ → ℕ → Ω → ℝ)
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => Z ij.val.1 ij.val.2) μ)
    (hident : ∀ i j i' j', i ≤ j → i' ≤ j' → IdentDistrib (Z i j) (Z i' j') μ μ)
    (hint : Integrable (Z 0 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, Z (min (i : ℕ) j) (max (i : ℕ) j) ω) atTop
      (𝓝 (∫ ω, Z 0 0 ω ∂μ)) := by
  -- The strong law along the enumeration of the pairs `i ≤ j`.
  let Y : ℕ → Ω → ℝ := fun k => Z (enum k).val.1 (enum k).val.2
  have hYid : ∀ k, IdentDistrib (Y k) (Z 0 0) μ μ := fun k =>
    hident _ _ 0 0 (enum k).2 le_rfl
  have hY := strong_law_ae_real Y ((hYid 0).integrable_iff.2 hint)
    (fun k k' hkk' => hindep.indepFun (enum.injective.ne hkk'))
    (fun k => (hYid k).trans (hYid 0).symm)
  have hYE : μ[Y 0] = ∫ ω, Z 0 0 ω ∂μ := (hYid 0).integral_eq
  -- The strong law for the diagonal.
  have hD := strong_law_ae_real (fun k => Z k k) hint
    (fun k k' hkk' => hindep.indepFun (i := ⟨(k, k), le_rfl⟩) (j := ⟨(k', k'), le_rfl⟩)
      (fun h => hkk' (congrArg (fun p => p.val.1) h)))
    (fun k => hident k k 0 0 le_rfl le_rfl)
  filter_upwards [hY, hD] with ω hYω hDω
  rw [hYE] at hYω
  have hDω' : Tendsto (fun n : ℕ => (∑ i ∈ range n, Z i i ω) / n) atTop
      (𝓝 (∫ ω, Z 0 0 ω ∂μ)) := hDω
  have hU : Tendsto (fun n : ℕ => (∑ j ∈ range n, ∑ i ∈ range (j + 1), Z i j ω) / (tri n : ℝ))
      atTop (𝓝 (∫ ω, Z 0 0 ω ∂μ)) :=
    Tendsto.congr (fun n => congrArg (· / (tri n : ℝ)) (sum_range_tri (fun i j => Z i j ω) n))
      (hYω.comp (tendsto_atTop_mono le_tri tendsto_id))
  have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [add_zero] at this
  have hlim : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) *
      ((∑ j ∈ range n, ∑ i ∈ range (j + 1), Z i j ω) / (tri n : ℝ)) -
        (n : ℝ)⁻¹ * ((∑ i ∈ range n, Z i i ω) / n)) atTop (𝓝 (∫ ω, Z 0 0 ω ∂μ)) := by
    have := (h1.mul hU).sub ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul hDω')
    rwa [one_mul, zero_mul, sub_zero] at this
  refine Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have key : ∑ i : Fin n, ∑ j : Fin n, Z (min (i : ℕ) j) (max (i : ℕ) j) ω =
      2 * ∑ j ∈ range n, ∑ i ∈ range (j + 1), Z i j ω - ∑ i ∈ range n, Z i i ω :=
    (sum_fin_fin (fun i j => Z (min i j) (max i j) ω) n).trans (sum_sq_eq (fun i j => Z i j ω) n)
  have htri : (tri n : ℝ) = n * (n + 1) / 2 := by
    have := congrArg (Nat.cast : ℕ → ℝ) (two_mul_tri n)
    push_cast at this
    rw [eq_div_iff two_ne_zero]
    linarith
  rw [key, htri]
  generalize (∑ j ∈ range n, ∑ i ∈ range (j + 1), Z i j ω) = a
  generalize (∑ i ∈ range n, Z i i ω) = b
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end MathlibExt.Probability.WignerSemicircle
