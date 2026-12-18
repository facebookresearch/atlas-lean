/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five distinct factors with square product

A finite weighted family of five-element square-product configurations gives a
lower bound on the size of the complement of any five-product-free set along a
sequence of powers of 16. The five numbers are the products at the vertices of a
complete graph, so each edge factor occurs twice. Assigning small primes to edges
gives the squarefree part; disjoint bands of larger primes keep the five numbers
distinct. Counting the admissible band indices before and after fixing one vertex
gives the total mass and the pointwise bound needed for the density deficit.

The size-five refutation disproves the assertion that asymptotic fullness holds for
all odd sizes `2k + 1` with `k ≥ 2`, by specializing to `k = 2`. The quantitative result below
extends the five-factor deficit to all sufficiently large interval lengths and then to every
odd subset size at least five. The step in subset size uses the disjoint-products argument
of Csaba Sándor in Tao’s Remark 1.3.

## References

* Terence Tao, *On product representations of squares*, Acta Mathematica
  Hungarica 175 (2025), 142–157, Theorem 1.2, Remark 1.3, and Proposition 2.1.
  <https://doi.org/10.1007/s10474-025-01505-7>
* T. F. Bloom, *Erdős Problems*, Problem 121, second question.
  <https://www.erdosproblems.com/121>

Source: T. F. Bloom, Erdős Problems, Problem #121, https://www.erdosproblems.com/121 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006731 (`EP-121`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121Wanted

open Filter Asymptotics

@[expose] public section

/-- `F_k(N)`: the largest size of `A ⊆ {1, …, N}` such that no product of `k` distinct elements of
`A` is a square. -/
noncomputable def maxSquareProductFree (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = k → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}

/-- Erdős Problem 121, first question: `F_5(N) = (1 - o(1)) N`. -/
def fiveProductFreeAlmostFull : Prop :=
  (fun N : ℕ => (maxSquareProductFree 5 N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ)

/-- Erdős Problem 121, general question: `F_{2k+1}(N) = (1 - o(1)) N` for every odd size
`2k + 1 ≥ 5` (`F_3(N) = (1 - o(1)) N` is a theorem of Erdős, Sárközy and Sós). -/
def oddProductFreeAlmostFull : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (fun N : ℕ => (maxSquareProductFree (2 * k + 1) N : ℝ)) ~[atTop] fun N : ℕ => (N : ℝ)

/-- Tao's answer for every odd size `2k + 1 ≥ 5`: some `c > 0` has `F_{2k+1}(N) ≤ (1 - c) N` for
all large `N`. This is stronger than the negations of both questions above. -/
def oddProductFreeBoundedAwayFromFull : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, (maxSquareProductFree (2 * k + 1) N : ℝ) ≤ (1 - c) * N

end

-- Assign one label to each edge; its label occurs in the products at both endpoints.
private def vertexProducts (a b c d e f g h i j : ℕ) : Fin 5 → ℕ :=
  ![a * b * c * d, a * e * f * g, b * e * h * i, c * f * h * j, d * g * i * j]

private theorem isSquare_prod_vertexProducts (a b c d e f g h i j : ℕ) :
    IsSquare (∏ v : Fin 5, vertexProducts a b c d e f g h i j v) := by
  refine ⟨a * b * c * d * e * f * g * h * i * j, ?_⟩
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, vertexProducts, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one]
  ac_rfl

-- Charge every configuration to the missing value at any vertex witnessing its exclusion.
private theorem weighted_five_configuration_bound {Ω : Type*} [Fintype Ω]
    {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (havoid : ∀ S ⊆ A, S.card = 5 → ¬ IsSquare (∏ n ∈ S, n))
    (f : Ω → Fin 5 → ℕ) (hinj : ∀ ω, Function.Injective (f ω))
    (hmem : ∀ ω i, f ω i ∈ Finset.Icc 1 N)
    (hsq : ∀ ω, IsSquare (∏ i, f ω i))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (cap : ℝ)
    (hcap : ∀ i n, n ∈ Finset.Icc 1 N →
      ∑ ω ∈ Finset.univ.filter (fun ω => f ω i = n), w ω ≤ cap) :
    (∑ ω, w ω) ≤ (5 : ℝ) * (N - A.card : ℕ) * cap := by
  classical
  let missing := Finset.Icc 1 N \ A
  let vertices := (Finset.univ : Finset (Fin 5)).product missing
  have hmiss (ω : Ω) : ∃ i, f ω i ∉ A := by
    by_contra! hall
    let S := (Finset.univ : Finset (Fin 5)).image (f ω)
    have hsA : S ⊆ A := by
      intro n hn
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
      exact hall i
    have hc : S.card = 5 := by
      rw [Finset.card_image_of_injective _ (hinj ω)]
      simp
    apply havoid S hsA hc
    rw [Finset.prod_image (hinj ω).injOn]
    exact hsq ω
  have hcard : missing.card = N - A.card := by
    rw [Finset.card_sdiff_of_subset hA, Nat.card_Icc]
    omega
  calc
    (∑ ω, w ω) ≤ ∑ ω : Ω, ∑ q ∈ vertices, if f ω q.1 = q.2 then w ω else 0 := by
      apply Finset.sum_le_sum
      intro ω _
      obtain ⟨i, hi⟩ := hmiss ω
      have hm : (i, f ω i) ∈ vertices :=
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hmem ω i, hi⟩⟩
      have hz := Finset.single_le_sum
        (f := fun q : Fin 5 × ℕ => if f ω q.1 = q.2 then w ω else 0)
        (fun q _ => by split <;> simp_all [hw ω]) hm
      simpa using hz
    _ = ∑ q ∈ vertices, ∑ ω ∈ Finset.univ.filter (fun ω => f ω q.1 = q.2), w ω := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _ ∈ vertices, cap := by
      apply Finset.sum_le_sum
      intro q hq
      exact hcap q.1 q.2 (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).2).1
    _ = (5 : ℝ) * (N - A.card : ℕ) * cap := by
      simp [vertices, hcard, Finset.card_product, nsmul_eq_mul]

-- The unsigned incidence equations of the cycle 01, 12, 23, 34, 40 have determinant 2.
-- Rounding the first edge downward affects only the first vertex sum.
private theorem exists_cycleBins (K s₀ s₁ s₂ s₃ s₄ : ℤ)
    (h₀ : |s₀| ≤ K) (h₁ : |s₁| ≤ K) (h₂ : |s₂| ≤ K)
    (h₃ : |s₃| ≤ K) (h₄ : |s₄| ≤ K) :
    ∃ a e h j d : ℤ, |a| ≤ 6 * K ∧ |e| ≤ 6 * K ∧ |h| ≤ 6 * K ∧
      |j| ≤ 6 * K ∧ |d| ≤ 6 * K ∧
      s₀ - 1 ≤ a + d ∧ a + d ≤ s₀ ∧
      a + e = s₁ ∧ e + h = s₂ ∧ h + j = s₃ ∧ j + d = s₄ := by
  obtain ⟨h₀l, h₀u⟩ := abs_le.mp h₀
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
  obtain ⟨h₃l, h₃u⟩ := abs_le.mp h₃
  obtain ⟨h₄l, h₄u⟩ := abs_le.mp h₄
  let a := (s₀ + s₁ - s₂ + s₃ - s₄) / 2
  let e := s₁ - a
  let h := s₂ - e
  let j := s₃ - h
  let d := s₄ - j
  refine ⟨a, e, h, j, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_le.mpr (by dsimp [a]; omega)
  · exact abs_le.mpr (by dsimp [e, a]; omega)
  · exact abs_le.mpr (by dsimp [h, e, a]; omega)
  · exact abs_le.mpr (by dsimp [j, h, e, a]; omega)
  · exact abs_le.mpr (by dsimp [d, j, h, e, a]; omega)
  · dsimp [d, j, h, e, a]; omega
  · dsimp [d, j, h, e, a]; omega
  · dsimp [e]; omega
  · dsimp [h]; omega
  · dsimp [j]; omega
  · dsimp [d]; omega

-- Among the ten edges, four meet a fixed vertex. A prime p is assigned to each edge
-- with weight 1/(4p), or omitted with weight 1, before normalization.
private theorem smallPrimeOmission_le (p : ℝ) (hp : 2 ≤ p) :
    (2 * p + 3) / (2 * p + 5) ≤ (1 - p⁻¹) * (p ^ 2 / (p ^ 2 - 1)) ^ 3 := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hp₂ : 0 < 2 * p + 5 := by linarith
  have hp₃ : 0 < p + 1 := by linarith
  have he : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  have hs : 0 < p ^ 2 - 1 := by rw [he]; positivity
  have hq : 0 ≤ 1 - p⁻¹ := by
    rw [show 1 - p⁻¹ = (p - 1) / p by field_simp]
    positivity
  have hcoef : 5 / ((p - 1) * (2 * p + 5)) ≤ 3 / (p ^ 2 - 1) := by
    rw [he, div_le_div_iff₀ (mul_pos hp₁ hp₂) (mul_pos hp₁ hp₃)]
    calc
      5 * ((p - 1) * (p + 1)) = (p - 1) * (5 * (p + 1)) := by ring
      _ ≤ (p - 1) * (3 * (2 * p + 5)) := mul_le_mul_of_nonneg_left (by linarith) hp₁.le
      _ = 3 * ((p - 1) * (2 * p + 5)) := by ring
  have hpow : 1 + 3 / (p ^ 2 - 1) ≤ (p ^ 2 / (p ^ 2 - 1)) ^ 3 := by
    let x := (p ^ 2 - 1)⁻¹
    have hx : 0 ≤ x := inv_nonneg.mpr hs.le
    have hh : p ^ 2 / (p ^ 2 - 1) = 1 + x := by
      dsimp only [x]
      field_simp
      ring
    rw [hh, div_eq_mul_inv]
    change 1 + 3 * x ≤ (1 + x) ^ 3
    nlinarith [sq_nonneg x, pow_nonneg hx 3]
  calc
    (2 * p + 3) / (2 * p + 5) =
        (1 - p⁻¹) * (1 + 5 / ((p - 1) * (2 * p + 5))) := by
      field_simp
      ring
    _ ≤ (1 - p⁻¹) * (1 + 3 / (p ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    _ ≤ (1 - p⁻¹) * (p ^ 2 / (p ^ 2 - 1)) ^ 3 := mul_le_mul_of_nonneg_left hpow hq

private theorem prod_sq_div_sq_sub_one (N : ℕ) (hN : 1 ≤ N) :
    (∏ n ∈ Finset.Icc 2 N, (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) = 2 * N / (N + 1 : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2)]
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 0 < (n : ℝ) + 1 := by linarith
    have hb : 0 < (n : ℝ) + 2 := by linarith
    have hc : 0 < ((n : ℝ) + 1) ^ 2 - 1 := by nlinarith
    field_simp
    ring

-- Label 0 omits a small prime; labels 1 through 10 assign it to one edge.
private noncomputable def smallChoiceWeight (p : ℕ) (e : Fin 11) : ℝ :=
  (if e = 0 then 4 * (p : ℝ) else 1) / (4 * (p : ℝ) + 10)

private theorem smallChoiceWeight_nonneg (p : ℕ) (e : Fin 11) :
    0 ≤ smallChoiceWeight p e := by
  unfold smallChoiceWeight
  split <;> positivity

private theorem sum_smallChoiceWeight (p : ℕ) : ∑ e : Fin 11, smallChoiceWeight p e = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [smallChoiceWeight, ite_true, Fin.succ_ne_zero, ite_false, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hp : 0 < 4 * (p : ℝ) + 10 := by positivity
  field_simp

private theorem sum_smallChoiceWeight_incident (p : ℕ) {I : Finset (Fin 11)}
    (h₀ : 0 ∉ I) (hI : I.card = 4) :
    ∑ e ∈ I, smallChoiceWeight p e = 4 / (4 * (p : ℝ) + 10) := by
  calc
    (∑ e ∈ I, smallChoiceWeight p e) = ∑ _e ∈ I, 1 / (4 * (p : ℝ) + 10) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hne : e ≠ 0 := fun hz => h₀ (hz ▸ he)
      simp only [smallChoiceWeight, ite_eq_right hne]
    _ = _ := by simp [hI, nsmul_eq_mul, div_eq_mul_inv]

private theorem sum_smallChoiceWeight_omitted (p : ℕ) {I : Finset (Fin 11)}
    (h₀ : 0 ∉ I) (hI : I.card = 4) :
    ∑ e ∈ Finset.univ \ I, smallChoiceWeight p e = (2 * p + 3) / (2 * p + 5 : ℝ) := by
  have hv := Finset.sum_sdiff (show I ⊆ Finset.univ from Finset.subset_univ I)
    (f := smallChoiceWeight p)
  rw [sum_smallChoiceWeight, sum_smallChoiceWeight_incident p h₀ hI] at hv
  have hp : 0 < 4 * (p : ℝ) + 10 := by positivity
  have hp' : 0 < 2 * (p : ℝ) + 5 := by positivity
  calc
    (∑ e ∈ Finset.univ \ I, smallChoiceWeight p e) = 1 - 4 / (4 * (p : ℝ) + 10) := by linarith
    _ = _ := by
      field_simp
      ring

private noncomputable def smallAssignmentWeight (P : Finset ℕ) (s : P → Fin 11) : ℝ :=
  ∏ p : P, smallChoiceWeight p.1 (s p)

private theorem smallAssignmentWeight_nonneg (P : Finset ℕ) (s : P → Fin 11) :
    0 ≤ smallAssignmentWeight P s :=
  Finset.prod_nonneg fun p _ => smallChoiceWeight_nonneg p.1 (s p)

private theorem sum_smallAssignmentWeight (P : Finset ℕ) :
    ∑ s : P → Fin 11, smallAssignmentWeight P s = 1 := by
  simp only [smallAssignmentWeight, ← Fintype.prod_sum, sum_smallChoiceWeight,
    Finset.prod_const_one]

private theorem sum_smallAssignmentWeight_pi (P : Finset ℕ) (choices : P → Finset (Fin 11)) :
    ∑ s ∈ Fintype.piFinset choices, smallAssignmentWeight P s =
      ∏ p : P, ∑ e ∈ choices p, smallChoiceWeight p.1 e := by
  rw [Finset.prod_univ_sum]
  rfl

private theorem maxSquareProductFree_attained (r N : ℕ) (hr : 0 < r) :
    IsGreatest {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = r → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}
      (maxSquareProductFree r N) := by
  let sizes : Set ℕ := {m | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}
  change IsGreatest sizes (sSup sizes)
  have h₀ : 0 ∈ sizes := by
    refine ⟨∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro S hS hc
    have he : S = ∅ := Finset.subset_empty.mp hS
    simp [he] at hc
    omega
  have hfinite : sizes.Finite := (Set.finite_Iic N).subset <| by
    rintro _ ⟨A, hA, _, rfl⟩
    exact (Finset.card_le_card hA).trans (by simp [Nat.card_Icc])
  exact (show sizes.Nonempty from ⟨0, h₀⟩).isGreatest_csSup hfinite

/-- **Greatest attainable size for avoiding five-factor squares.** Among subsets of `{1, …, N}`
with no square product of five distinct elements, the greatest cardinality is
`maxSquareProductFree 5 N`. -/
public theorem maxSquareProductFree_five_attained (N : ℕ) :
    IsGreatest {m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ S ⊆ A, S.card = 5 → ¬ IsSquare (∏ n ∈ S, n)) ∧ A.card = m}
      (maxSquareProductFree 5 N) :=
  maxSquareProductFree_attained 5 N (by decide)

-- A bound on each weighted point mass and a lower bound on the mass of the whole
-- family give a deficit for the maximum, without rounding the deficit to an integer.
private theorem maxSquareProductFree_weighted_deficit {Ω : Type*} [Fintype Ω]
    {N : ℕ} (hN : 0 < N) (f : Ω → Fin 5 → ℕ)
    (hinj : ∀ ω, Function.Injective (f ω)) (hmem : ∀ ω i, f ω i ∈ Finset.Icc 1 N)
    (hsq : ∀ ω, IsSquare (∏ i, f ω i)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {m C : ℝ} (hm : 0 < m) (hC : 0 < C) (hmass : m ≤ ∑ ω, w ω)
    (hcap : ∀ i n, n ∈ Finset.Icc 1 N →
      ∑ ω ∈ Finset.univ.filter (fun ω => f ω i = n), w ω ≤ C * m / (N : ℝ)) :
    (maxSquareProductFree 5 N : ℝ) ≤ (1 - (5 * C)⁻¹) * (N : ℝ) := by
  obtain ⟨A, hA, hav, hc⟩ := (maxSquareProductFree_five_attained N).1
  let d : ℝ := (N - A.card : ℕ)
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hCp : 0 < (5 : ℝ) * C := mul_pos (by norm_num) hC
  have h₀ : m ≤ 5 * d * (C * m / (N : ℝ)) :=
    hmass.trans (weighted_five_configuration_bound hA hav f hinj hmem hsq w hw _ hcap)
  have h₁ : m * N ≤ (5 * d) * (C * m) :=
    (le_div_iff₀ hNp).mp (by simpa only [mul_div_assoc] using h₀)
  have h₂ : (N : ℝ) ≤ (5 * C) * d := by
    have hmul : (N : ℝ) * m ≤ (5 * C * d) * m := calc
      (N : ℝ) * m = m * N := mul_comm _ _
      _ ≤ (5 * d) * (C * m) := h₁
      _ = (5 * C * d) * m := by ac_rfl
    by_contra! h
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right h hm)
  have h₃ : (N : ℝ) / (5 * C) ≤ d :=
    (div_le_iff₀ hCp).mpr (by simpa only [mul_comm d (5 * C)] using h₂)
  have hcard : A.card ≤ N := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc])
  change (N : ℝ) / (5 * C) ≤ ((N - A.card : ℕ) : ℝ) at h₃
  rw [Nat.cast_sub hcard] at h₃
  rw [← hc, sub_mul, one_mul, ← div_eq_inv_mul]
  linarith

/-- A fixed positive density deficit rules out asymptotic equivalence with `N`. -/
private theorem not_fiveProductFreeAlmostFull_of_densityDeficit
    (hdeficit : ∃ c : ℝ, 0 < c ∧ ∃ᶠ N : ℕ in atTop,
      (maxSquareProductFree 5 N : ℝ) ≤ (1 - c) * (N : ℝ)) :
    ¬ fiveProductFreeAlmostFull := by
  rintro hfull
  obtain ⟨c, hc, hbound⟩ := hdeficit
  unfold fiveProductFreeAlmostFull at hfull
  obtain ⟨φ, hφ, hmul⟩ := hfull.exists_eq_mul
  have hcoeff : ∀ᶠ N : ℕ in atTop, 1 - c < φ N :=
    hφ.eventually (lt_mem_nhds (sub_lt_self 1 hc))
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  obtain ⟨N, hN, hEq, hlt, hNpos⟩ :=
    (hbound.and_eventually (hmul.and (hcoeff.and hpos))).exists
  change (maxSquareProductFree 5 N : ℝ) = φ N * (N : ℝ) at hEq
  rw [hEq] at hN
  exact (not_lt_of_ge hN) (mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr hNpos))

-- The edge order is 01, 02, 03, 04, 12, 13, 14, 23, 24, 34.
private def fiveIncidentEdges : Fin 5 → Finset (Fin 10) :=
  ![{0, 1, 2, 3}, {0, 4, 5, 6}, {1, 4, 7, 8}, {2, 5, 7, 9}, {3, 6, 8, 9}]

private def fiveBinSums (a : Fin 10 → ℤ) : Fin 5 → ℤ :=
  ![a 0 + a 1 + a 2 + a 3, a 0 + a 4 + a 5 + a 6, a 1 + a 4 + a 7 + a 8,
    a 2 + a 5 + a 7 + a 9, a 3 + a 6 + a 8 + a 9]

-- After deleting a vertex, the last two non-pendant edges from the last vertex
-- are free. The other four edges consist of a triangle with a pendant.
private def freePairAfter (i : Fin 5) : Fin 10 × Fin 10 :=
  ![(8, 9), (8, 9), (6, 9), (6, 8), (5, 7)] i

private theorem cases_fin5 (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i
  decide

private theorem cases_fin10 (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  revert i
  decide

private theorem fiveBinSums_determines_of_incident_eq {a b : Fin 10 → ℤ} (i : Fin 5)
    (hfixed : ∀ e ∈ fiveIncidentEdges i, a e = b e)
    (hx : a (freePairAfter i).1 = b (freePairAfter i).1)
    (hy : a (freePairAfter i).2 = b (freePairAfter i).2)
    (hrow : ∀ v, fiveBinSums a v = fiveBinSums b v) : a = b := by
  have h₀ := hrow 0
  have h₁ := hrow 1
  have h₂ := hrow 2
  have h₃ := hrow 3
  have h₄ := hrow 4
  change a 0 + a 1 + a 2 + a 3 = b 0 + b 1 + b 2 + b 3 at h₀
  change a 0 + a 4 + a 5 + a 6 = b 0 + b 4 + b 5 + b 6 at h₁
  change a 1 + a 4 + a 7 + a 8 = b 1 + b 4 + b 7 + b 8 at h₂
  change a 2 + a 5 + a 7 + a 9 = b 2 + b 5 + b 7 + b 9 at h₃
  change a 3 + a 6 + a 8 + a 9 = b 3 + b 6 + b 8 + b 9 at h₄
  funext e
  rcases cases_fin5 i with rfl | rfl | rfl | rfl | rfl <;>
    simp [freePairAfter] at hx hy
  all_goals
    try have h00 := hfixed 0 (by decide)
    try have h01 := hfixed 1 (by decide)
    try have h02 := hfixed 2 (by decide)
    try have h03 := hfixed 3 (by decide)
    try have h04 := hfixed 4 (by decide)
    try have h05 := hfixed 5 (by decide)
    try have h06 := hfixed 6 (by decide)
    try have h07 := hfixed 7 (by decide)
    try have h08 := hfixed 8 (by decide)
    try have h09 := hfixed 9 (by decide)
    rcases cases_fin10 e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

-- Centers lie in different wide bands, yet every vertex has the same sum.
private def fiveBinCoefficient : Fin 10 → ℤ := ![581, 513, 515, 439, 407, 521, 539, 535, 593, 477]

private def fiveBinCenter (t : ℕ) (e : Fin 10) : ℤ :=
  fiveBinCoefficient e * (128 * (t : ℤ))

private theorem fiveBinSums_center (t : ℕ) (i : Fin 5) :
    fiveBinSums (fiveBinCenter t) i = 262144 * (t : ℤ) := by
  fin_cases i <;> norm_num [fiveBinSums, fiveBinCenter, fiveBinCoefficient] <;> ring

private theorem fiveBinCoefficient_separated :
    ∀ i j : Fin 10, i ≠ j → 2 ≤ |fiveBinCoefficient i - fiveBinCoefficient j| := by decide

private theorem unique_near_binCenter {t : ℕ} (ht : 0 < t) {i j : Fin 10} {a b : ℤ}
    (ha : |a - fiveBinCenter t i| ≤ 66 * (t : ℤ))
    (hb : |b - fiveBinCenter t j| ≤ 66 * (t : ℤ)) (h : a = b) : i = j := by
  subst b
  by_contra hne
  have hdist := abs_sub_le (fiveBinCenter t i) a (fiveBinCenter t j)
  rw [abs_sub_comm (fiveBinCenter t i) a] at hdist
  have hup := hdist.trans (add_le_add ha hb)
  have hsep := fiveBinCoefficient_separated i j hne
  have ht' : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
  have hp : 0 ≤ 128 * (t : ℤ) := by positivity
  have hlo := mul_le_mul_of_nonneg_right hsep hp
  rw [fiveBinCenter, fiveBinCenter, ← sub_mul, abs_mul, abs_of_nonneg hp] at hup
  omega

private def fiveFreeEdges : Fin 5 → Fin 10 := ![1, 2, 5, 6, 8]

private theorem fiveBinSums_add (a b : Fin 10 → ℤ) (v : Fin 5) :
    fiveBinSums (fun e => a e + b e) v = fiveBinSums a v + fiveBinSums b v := by
  fin_cases v <;> simp [fiveBinSums] <;> ring

private theorem exists_fiveBins (T : ℕ) (hT : 0 < T) (d : Fin 5 → ℤ)
    (hd₀ : ∀ v, 0 ≤ d v) (hd₁ : ∀ v, d v ≤ 4 * (T : ℤ))
    (u : Fin 5 → Fin (T + 1)) :
    ∃ bins : Fin 10 → ℤ,
      (∀ e, |bins e - fiveBinCenter T e| ≤ 66 * (T : ℤ)) ∧
      (∀ v, 262144 * (T : ℤ) - 6 ≤ fiveBinSums bins v + d v ∧
        fiveBinSums bins v + d v ≤ 262144 * (T : ℤ) - 5) ∧
      (∀ i, bins (fiveFreeEdges i) = fiveBinCenter T (fiveFreeEdges i) + ((u i).1 : ℤ)) := by
  let val (i : Fin 5) : ℤ := (u i).1
  have hval₀ (i : Fin 5) : 0 ≤ val i := by dsimp [val]; positivity
  have hval₁ (i : Fin 5) : val i ≤ (T : ℤ) := by
    change ((u i).1 : ℤ) ≤ (T : ℤ)
    exact_mod_cast Nat.le_of_lt_succ (u i).isLt
  let target (v i j : Fin 5) : ℤ := -5 - d v - val i - val j
  have htarget (v i j : Fin 5) : |target v i j| ≤ 6 * (T : ℤ) + 5 := by
    have h₁ := hd₀ v
    have h₂ := hd₁ v
    have h₃ := hval₀ i
    have h₄ := hval₁ i
    have h₅ := hval₀ j
    have h₆ := hval₁ j
    exact abs_le.mpr (by dsimp [target]; omega)
  obtain ⟨a, e, h, j, k, ha, he, hh, hj, hk, h₀l, h₀u, h₁, h₂, h₃, h₄⟩ :=
    exists_cycleBins _ (target 0 0 1) (target 1 2 3) (target 2 0 4) (target 3 1 2)
      (target 4 3 4) (htarget 0 0 1) (htarget 1 2 3) (htarget 2 0 4) (htarget 3 1 2)
      (htarget 4 3 4)
  let offsets : Fin 10 → ℤ := ![a, val 0, val 1, k, e, val 2, val 3, h, val 4, j]
  refine ⟨fun i => fiveBinCenter T i + offsets i, ?_, ?_, ?_⟩
  · intro i
    have hT' : 0 < (T : ℤ) := by exact_mod_cast hT
    have h66 : 6 * (6 * (T : ℤ) + 5) ≤ 66 * (T : ℤ) := by omega
    have hv (i : Fin 5) : |val i| ≤ 66 * (T : ℤ) := by
      rw [abs_of_nonneg (hval₀ i)]
      exact (hval₁ i).trans (by omega)
    rw [add_sub_cancel_left]
    rcases cases_fin10 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha.trans h66
    · exact hv 0
    · exact hv 1
    · exact hk.trans h66
    · exact he.trans h66
    · exact hv 2
    · exact hv 3
    · exact hh.trans h66
    · exact hv 4
    · exact hj.trans h66
  · intro v
    rw [fiveBinSums_add, fiveBinSums_center]
    dsimp [target] at h₀l h₀u h₁ h₂ h₃ h₄
    rcases cases_fin5 v with rfl | rfl | rfl | rfl | rfl <;>
      simp [fiveBinSums, offsets] <;> omega
  · intro i
    rcases cases_fin5 i with rfl | rfl | rfl | rfl | rfl <;> rfl

-- Keep row intervals separate from the box of allowed edge bins. Both mass bounds
-- will use this same finite set, with incidence unchanged under conditioning.
private def feasibleBins (box : Fin 10 → Finset ℤ) (rows : Fin 5 → Finset ℤ) :
    Finset (Fin 10 → ℤ) :=
  (Fintype.piFinset box).filter fun z => ∀ i, fiveBinSums z i ∈ rows i

private theorem mem_feasibleBins {box : Fin 10 → Finset ℤ} {rows : Fin 5 → Finset ℤ}
    {z : Fin 10 → ℤ} : z ∈ feasibleBins box rows ↔
    (∀ e, z e ∈ box e) ∧ ∀ i, fiveBinSums z i ∈ rows i := by
  simp only [feasibleBins, Finset.mem_filter, Fintype.mem_piFinset]

private theorem card_conditionedBins_le (G : Finset (Fin 10 → ℤ))
    (box : Fin 10 → Finset ℤ) (rows : Fin 5 → Finset ℤ) (i : Fin 5) (old : Fin 10 → ℤ)
    (hG : G ⊆ feasibleBins box rows)
    (hfix : ∀ z ∈ G, ∀ e ∈ fiveIncidentEdges i, z e = old e) :
    G.card ≤ (box (freePairAfter i).1).card * (box (freePairAfter i).2).card *
      ∏ v, (rows v).card := by
  let encode (z : Fin 10 → ℤ) := ((z (freePairAfter i).1, z (freePairAfter i).2), fiveBinSums z)
  let ranges := ((box (freePairAfter i).1).product (box (freePairAfter i).2)).product
    (Fintype.piFinset rows)
  have hinj : Set.InjOn encode G := by
    intro a ha b hb hEq
    apply fiveBinSums_determines_of_incident_eq i
    · intro e he
      exact (hfix a ha e he).trans (hfix b hb e he).symm
    · exact congrArg (fun p => p.1.1) hEq
    · exact congrArg (fun p => p.1.2) hEq
    · intro v
      exact congrArg (fun p => p.2 v) hEq
  have hsub : G.image encode ⊆ ranges := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz₁, hz₂⟩ := mem_feasibleBins.mp (hG hz)
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hz₁ _, hz₁ _⟩,
      Fintype.mem_piFinset.mpr hz₂⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp [ranges, Finset.card_product])

private theorem pow_le_card_feasibleBins (T : ℕ) (hT : 0 < T) (d : Fin 5 → ℤ)
    (hd₀ : ∀ v, 0 ≤ d v) (hd₁ : ∀ v, d v ≤ 4 * (T : ℤ)) :
    (T + 1) ^ 5 ≤ (feasibleBins
      (fun e => Finset.Icc (fiveBinCenter T e - 66 * (T : ℤ))
        (fiveBinCenter T e + 66 * (T : ℤ)))
      (fun i => Finset.Icc (262144 * (T : ℤ) - 6 - d i)
        (262144 * (T : ℤ) - 5 - d i))).card := by
  classical
  choose bins hb hrow hfree using exists_fiveBins T hT d hd₀ hd₁
  have hinj : Function.Injective bins := by
    intro u v huv
    funext i
    have h := congrFun huv (fiveFreeEdges i)
    rw [hfree, hfree] at h
    apply Fin.ext
    exact_mod_cast add_left_cancel h
  have hsub : Finset.univ.image bins ⊆ feasibleBins
      (fun e => Finset.Icc (fiveBinCenter T e - 66 * (T : ℤ))
        (fiveBinCenter T e + 66 * (T : ℤ)))
      (fun i => Finset.Icc (262144 * (T : ℤ) - 6 - d i)
        (262144 * (T : ℤ) - 5 - d i)) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    apply mem_feasibleBins.mpr
    constructor
    · intro e
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hb u e)
      exact Finset.mem_Icc.mpr (by omega)
    · intro i
      obtain ⟨hlo, hhi⟩ := hrow u i
      exact Finset.mem_Icc.mpr (by omega)
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at h
  simpa [Fintype.card_fun] using h

private noncomputable def natInvMonoidHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, mul_comm]

-- Euler's product over the first primes dominates a truncated harmonic sum.
private theorem primeProduct_le_inv_log (N : ℕ) (hN : 1 < N) :
    (∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)) ≤ (Real.log (N : ℝ))⁻¹ := by
  have hnorm {p : ℕ} (hp : p.Prime) : ‖natInvMonoidHom p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp₀ : 0 < (p : ℝ) := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp₀.le), inv_eq_one_div]
    exact (div_lt_iff₀ hp₀).mpr (by simpa using hp')
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natInvMonoidHom) hnorm N
  let dom := Finset.Icc 1 (N - 1)
  let emb : dom ↪ N.smoothNumbers :=
    ⟨fun x => ⟨x.1, Nat.mem_smoothNumbers_of_lt (by have := (Finset.mem_Icc.mp x.2).1; omega)
      (by have := (Finset.mem_Icc.mp x.2).2; omega)⟩,
      fun x y h => by
        apply Subtype.ext
        exact congrArg (fun z : N.smoothNumbers => (z : ℕ)) h⟩
  have ht : (∑ i ∈ Finset.univ.map emb, natInvMonoidHom (i : ℕ)) ≤
      ∑' i : N.smoothNumbers, natInvMonoidHom (i : ℕ) :=
    hs.2.summable.sum_le_tsum _ fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hlog : Real.log (N : ℝ) ≤ (harmonic (N - 1) : ℝ) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using log_add_one_le_harmonic (N - 1)
  have hsum : (harmonic (N - 1) : ℝ) ≤
      ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    push_cast
    rw [hs.2.tsum_eq, Finset.sum_map] at ht
    change (∑ x : dom, (x.1 : ℝ)⁻¹) ≤ _ at ht
    change (∑ x ∈ dom, (x : ℝ)⁻¹) ≤ _
    rw [Finset.sum_subtype dom (fun _ => Iff.rfl)]
    exact ht
  let P := ∏ p ∈ N.primesBelow, (1 - (p : ℝ)⁻¹)
  have hP : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    have h := hnorm (Nat.mem_primesBelow.mp hp).2
    change ‖(p : ℝ)⁻¹‖ < 1 at h
    exact sub_pos.mpr ((le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using h))
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hx : Real.log (N : ℝ) ≤ P⁻¹ := by
    simpa only [P, Finset.prod_inv_distrib] using hlog.trans hsum
  change P ≤ (Real.log (N : ℝ))⁻¹
  rw [inv_eq_one_div] at hx ⊢
  apply (le_div_iff₀ hl).mpr
  rw [mul_comm]
  exact (le_div_iff₀ hP).mp hx

private theorem prod_smallPrimeOmission_le (N : ℕ) (hN : 1 < N) :
    (∏ p ∈ N.primesBelow, (2 * (p : ℝ) + 3) / (2 * (p : ℝ) + 5)) ≤
      8 / Real.log (N : ℝ) := by
  let P := N.primesBelow
  let t (p : ℕ) := (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)
  have ht {p : ℕ} (hp : 2 ≤ p) : 1 ≤ t p := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have hsmall : P ⊆ Finset.Icc 2 N := by
    intro p hp
    have h := Nat.mem_primesBelow.mp hp
    exact Finset.mem_Icc.mpr ⟨h.2.two_le, h.1.le⟩
  have htelescope : ∏ p ∈ P, t p ≤ 2 := calc
    (∏ p ∈ P, t p) ≤ ∏ p ∈ Finset.Icc 2 N, t p :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsmall
        (fun p hp => zero_le_one.trans (ht (Finset.mem_Icc.mp (hsmall hp)).1))
        (fun _ hp _ => ht (Finset.mem_Icc.mp hp).1)
    _ = 2 * N / (N + 1 : ℝ) := prod_sq_div_sq_sub_one N hN.le
    _ ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h₀ (p : ℕ) : 0 ≤ (2 * (p : ℝ) + 3) / (2 * (p : ℝ) + 5) := by positivity
  have h₁ : 0 ≤ ∏ p ∈ P, t p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (ht (Finset.mem_Icc.mp (hsmall hp)).1)
  calc
    (∏ p ∈ P, (2 * (p : ℝ) + 3) / (2 * (p : ℝ) + 5)) ≤
        ∏ p ∈ P, (1 - (p : ℝ)⁻¹) * (t p) ^ 3 :=
      Finset.prod_le_prod₀ (fun p _ => h₀ p) fun p hp =>
        smallPrimeOmission_le p (by exact_mod_cast (Finset.mem_Icc.mp (hsmall hp)).1)
    _ = (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ P, t p) ^ 3 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ (Real.log (N : ℝ))⁻¹ * (2 : ℝ) ^ 3 := by
      apply mul_le_mul (primeProduct_le_inv_log N hN) (pow_le_pow_left₀ h₁ htelescope 3)
      · positivity
      · exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hN.le))
    _ = _ := by ring

-- A vertex sees precisely the primes assigned to one of its four incident labels.
private def vertexSmallPrimes (P : Finset ℕ) (s : P → Fin 11) (I : Finset (Fin 11)) :
    Finset ℕ := (Finset.univ.filter fun p : P => s p ∈ I).image Subtype.val

private theorem vertexSmallPrimes_subset (P : Finset ℕ) (s : P → Fin 11)
    (I : Finset (Fin 11)) : vertexSmallPrimes P s I ⊆ P := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.2

private theorem mem_vertexSmallPrimes {P : Finset ℕ} (s : P → Fin 11) (I : Finset (Fin 11))
    (p : P) : p.1 ∈ vertexSmallPrimes P s I ↔ s p ∈ I := by
  constructor
  · intro hp
    obtain ⟨q, hq, h⟩ := Finset.mem_image.mp hp
    have hqp : q = p := Subtype.ext h
    subst q
    exact (Finset.mem_filter.mp hq).2
  · intro hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

private def vertexSmallProduct (P : Finset ℕ) (s : P → Fin 11) (I : Finset (Fin 11)) : ℕ :=
  (vertexSmallPrimes P s I).prod id

private theorem vertexSmallProduct_eq_iff {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (s s' : P → Fin 11) (I : Finset (Fin 11)) :
    vertexSmallProduct P s I = vertexSmallProduct P s' I ↔ ∀ p, s p ∈ I ↔ s' p ∈ I := by
  constructor
  · intro h p
    have hfac (t : P → Fin 11) : (vertexSmallProduct P t I).primeFactors =
        vertexSmallPrimes P t I :=
      Nat.primeFactors_prod fun x hx => hprime x (vertexSmallPrimes_subset P t I hx)
    have hz := congrArg Nat.primeFactors h
    rw [hfac, hfac] at hz
    rw [← mem_vertexSmallPrimes s, ← mem_vertexSmallPrimes s', hz]
  · intro h
    have hz : vertexSmallPrimes P s I = vertexSmallPrimes P s' I := by
      ext p
      by_cases hp : p ∈ P
      · exact (mem_vertexSmallPrimes s I ⟨p, hp⟩).trans
          ((h ⟨p, hp⟩).trans (mem_vertexSmallPrimes s' I ⟨p, hp⟩).symm)
      · have ha : p ∉ vertexSmallPrimes P s I :=
          fun hx => hp (vertexSmallPrimes_subset P s I hx)
        have hb : p ∉ vertexSmallPrimes P s' I :=
          fun hx => hp (vertexSmallPrimes_subset P s' I hx)
        simp [ha, hb]
    simp only [vertexSmallProduct, hz]

private theorem smallChoiceWeight_incident_le (p : ℕ) (hp : 0 < p) :
    4 / (4 * (p : ℝ) + 10) ≤ (p : ℝ)⁻¹ * ((2 * p + 3) / (2 * p + 5) : ℝ) := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have h₁ : 0 < 4 * (p : ℝ) + 10 := by positivity
  have h₂ : 0 < 2 * (p : ℝ) + 5 := by positivity
  calc
    4 / (4 * (p : ℝ) + 10) ≤ (4 + 6 / (p : ℝ)) / (4 * (p : ℝ) + 10) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h₁.le
    _ = _ := by
      field_simp
      ring

private theorem sum_smallVertexWeight_le (N : ℕ) (hN : 1 < N) (d : ℕ)
    {I : Finset (Fin 11)} (h₀ : 0 ∉ I) (hI : I.card = 4) :
    ∑ s ∈ Finset.univ.filter (fun s : N.primesBelow → Fin 11 =>
      vertexSmallProduct N.primesBelow s I = d), smallAssignmentWeight N.primesBelow s ≤
      8 / ((d : ℝ) * Real.log (N : ℝ)) := by
  classical
  let P := N.primesBelow
  let S := (Finset.univ : Finset (P → Fin 11)).filter (fun s => vertexSmallProduct P s I = d)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  change (∑ s ∈ S, smallAssignmentWeight P s) ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hs
    have hd : vertexSmallProduct P s₀ I = d := (Finset.mem_filter.mp hs₀).2
    let choices (p : P) := if s₀ p ∈ I then I else Finset.univ \ I
    have hf : S = Fintype.piFinset choices := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ← hd,
        vertexSmallProduct_eq_iff hprime, Fintype.mem_piFinset]
      constructor
      · intro h p
        specialize h p
        by_cases hh : s₀ p ∈ I
        · simpa only [choices, ite_eq_left hh] using h.mpr hh
        · simpa only [choices, ite_eq_right hh, Finset.mem_sdiff, Finset.mem_univ, true_and]
            using fun hz => hh (h.mp hz)
      · intro h p
        specialize h p
        by_cases hh : s₀ p ∈ I
        · have h' : s p ∈ I := by simpa only [choices, ite_eq_left hh] using h
          exact ⟨fun _ => hh, fun _ => h'⟩
        · have h' : s p ∉ I := by
            simpa only [choices, ite_eq_right hh, Finset.mem_sdiff, Finset.mem_univ,
              true_and] using h
          exact ⟨fun hz => (h' hz).elim, fun hz => (hh hz).elim⟩
    let invPart (p : P) : ℝ := if s₀ p ∈ I then (p.1 : ℝ)⁻¹ else 1
    let omission (p : ℕ) : ℝ := (2 * (p : ℝ) + 3) / (2 * (p : ℝ) + 5)
    have hp (p : P) :
        ∑ e ∈ choices p, smallChoiceWeight p.1 e ≤ invPart p * omission p.1 := by
      by_cases hi : s₀ p ∈ I
      · simp only [choices, invPart, ite_eq_left hi, sum_smallChoiceWeight_incident _ h₀ hI]
        exact smallChoiceWeight_incident_le p.1 (hprime p.1 p.2).pos
      · simpa only [choices, invPart, ite_eq_right hi, sum_smallChoiceWeight_omitted _ h₀ hI,
          one_mul] using (le_rfl : omission p.1 ≤ omission p.1)
    have hInv : (∏ p : P, invPart p) = (d : ℝ)⁻¹ := by
      rw [← hd, vertexSmallProduct, vertexSmallPrimes,
        Finset.prod_image Subtype.val_injective.injOn]
      push_cast
      rw [← Finset.prod_inv_distrib, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      by_cases h : s₀ p ∈ I <;> simp [invPart, h]
    have ho : (∏ p : P, omission p.1) ≤ 8 / Real.log (N : ℝ) := by
      rw [← Finset.prod_subtype P (fun _ => Iff.rfl)]
      exact prod_smallPrimeOmission_le N hN
    rw [hf, sum_smallAssignmentWeight_pi]
    calc
      (∏ p : P, ∑ e ∈ choices p, smallChoiceWeight p.1 e) ≤
          ∏ p : P, invPart p * omission p.1 :=
        Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun e _ =>
          smallChoiceWeight_nonneg p.1 e) fun p _ => hp p
      _ = (d : ℝ)⁻¹ * ∏ p : P, omission p.1 := by rw [Finset.prod_mul_distrib, hInv]
      _ ≤ (d : ℝ)⁻¹ * (8 / Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left ho (by positivity)
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

/-- The primes in the band `(16^j, 16^(j+1)]`. -/
private def primeBand16 (j : ℕ) : Finset ℕ :=
  Nat.primesLE (16 ^ (j + 1)) \ Nat.primesLE (16 ^ j)

private theorem mem_primeBand16 {j p : ℕ} :
    p ∈ primeBand16 j ↔ p.Prime ∧ 16 ^ j < p ∧ p ≤ 16 ^ (j + 1) := by
  simp only [primeBand16, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hu, hp⟩, hl⟩
    exact ⟨hp, lt_of_not_ge (fun h ↦ hl ⟨h, hp⟩), hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hu, hp⟩, fun h ↦ (not_le_of_gt hl) h.1⟩

private theorem log_four : Real.log 4 = 2 * Real.log 2 := calc
  Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := congrArg Real.log (by norm_num)
  Real.log ((2 : ℝ) ^ (2 : ℕ)) = 2 * Real.log 2 := by
    simpa only [Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 2

private theorem log_pow16 (k : ℕ) : Real.log ((16 : ℝ) ^ k) = 4 * (k : ℝ) * Real.log 2 := by
  have h : Real.log 16 = 4 * Real.log 2 := calc
    Real.log 16 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := congrArg Real.log (by norm_num)
    Real.log ((2 : ℝ) ^ (4 : ℕ)) = 4 * Real.log 2 := by
      simpa only [Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 4
  rw [Real.log_pow, h]
  ring

private theorem twenty_mul_le_pow_four {k : ℕ} (hk : 3 ≤ k) : 20 * k ≤ 4 ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.add_succ, pow_succ]
    omega

-- At powers of 16, the error in `theta_ge` is at most half its leading term once k ≥ 3.
private theorem theta_pow16_lower (k : ℕ) (hk : 3 ≤ k) :
    Real.log 2 * (16 : ℝ) ^ k / 2 ≤ Chebyshev.theta ((16 : ℝ) ^ k) := by
  let y : ℝ := 16 ^ k
  let z : ℝ := 4 ^ k
  have hy : 0 < y := by dsimp only [y]; positivity
  have hz : 0 < z := by dsimp only [z]; positivity
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow : 20 * (k : ℝ) ≤ z := by
    dsimp only [z]
    exact_mod_cast twenty_mul_le_pow_four hk
  have hyz : y = z ^ 2 := by
    dsimp only [y, z]
    rw [pow_two, ← mul_pow]
    norm_num
  have hsqrt : Real.sqrt y = z := by rw [hyz, Real.sqrt_sq hz.le]
  have hlog : Real.log y = 4 * (k : ℝ) * Real.log 2 := log_pow16 k
  have hlog_succ : Real.log (y + 1) ≤ (4 * (k : ℝ) + 1) * Real.log 2 := calc
    _ ≤ Real.log (2 * y) := Real.log_le_log (by positivity) (by linarith)
    _ = _ := by rw [Real.log_mul (by norm_num) hy.ne', hlog]; ring
  have hlin : 4 * (k : ℝ) + 1 ≤ 2 * (k : ℝ) * z := calc
    _ ≤ (k : ℝ) * 5 := by linarith
    _ ≤ (k : ℝ) * (2 * z) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring
  have herror : 4 * (k : ℝ) + 1 + 8 * (k : ℝ) * z ≤ y / 2 := calc
    _ ≤ (20 * (k : ℝ)) * z / 2 := by linarith only [hlin]
    _ ≤ z * z / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hz.le) (by norm_num)
    _ = _ := by rw [hyz, pow_two]
  have hscaled := mul_le_mul_of_nonneg_right herror (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have htheta := Chebyshev.theta_ge (16 ^ k)
  push_cast at htheta
  change y * Real.log 2 - Real.log (y + 1) - 2 * Real.sqrt y * Real.log y ≤
    Chebyshev.theta y at htheta
  rw [hsqrt, hlog] at htheta
  change Real.log 2 * y / 2 ≤ Chebyshev.theta y
  nlinarith only [htheta, hlog_succ, hscaled]

/-- For `j ≥ 2`, the reciprocal-prime mass of the ratio-16 band lies between
`(3/32)/(j+1)` and `16/(j+1)`. -/
private theorem primeBand16_reciprocal_bounds (j : ℕ) (hj : 2 ≤ j) :
    (3 / 32 : ℝ) / ((j : ℝ) + 1) ≤ (∑ p ∈ primeBand16 j, (p : ℝ)⁻¹) ∧
      (∑ p ∈ primeBand16 j, (p : ℝ)⁻¹) ≤ 16 / ((j : ℝ) + 1) := by
  let x : ℝ := 16 ^ j
  let y : ℝ := 16 ^ (j + 1)
  let L : ℝ := Real.log 2
  let J : ℝ := (j : ℝ) + 1
  let S : ℝ := ∑ p ∈ primeBand16 j, (p : ℝ)⁻¹
  let W : ℝ := ∑ p ∈ primeBand16 j, Real.log (p : ℝ)
  have hx : 0 < x := by dsimp only [x]; positivity
  have hy : 0 < y := by dsimp only [y]; positivity
  have hx1 : 1 ≤ x := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hyx : y = 16 * x := by simp only [x, y, pow_succ, mul_comm]
  have hlogx : Real.log x = 4 * (j : ℝ) * L := log_pow16 j
  have hlogy : Real.log y = 4 * J * L := by
    simpa only [Nat.cast_add, Nat.cast_one] using log_pow16 (j + 1)
  have hpow : (16 : ℕ) ^ j ≤ 16 ^ (j + 1) := by rw [pow_succ]; omega
  have hsplit := Finset.sum_sdiff (f := fun p : ℕ ↦ Real.log (p : ℝ)) (Nat.primesLE_mono hpow)
  rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log] at hsplit
  push_cast at hsplit
  change W + Chebyshev.theta x = Chebyshev.theta y at hsplit
  have hThetaLower : 8 * L * x ≤ Chebyshev.theta y := calc
    _ = L * y / 2 := by rw [hyx]; ring
    _ ≤ _ := theta_pow16_lower (j + 1) (by omega)
  have hThetaUpperX := Chebyshev.theta_le_log4_mul_x hx.le
  rw [log_four] at hThetaUpperX
  change Chebyshev.theta x ≤ 2 * L * x at hThetaUpperX
  have hThetaUpperY : Chebyshev.theta y ≤ 32 * L * x := calc
    _ ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy.le
    _ = _ := by rw [log_four, hyx]; ring
  have hWlow : 6 * L * x ≤ W := by linarith only [hsplit, hThetaLower, hThetaUpperX]
  have hWhigh : W ≤ 32 * L * x := by linarith only [hsplit, hThetaUpperY, Chebyshev.theta_nonneg x]
  -- Compare the log-weighted mass with the same sum of reciprocals at both endpoints.
  have hWy : W ≤ Real.log y * y * S := by
    dsimp only [W, S]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hprime, _, hpy⟩ := mem_primeBand16.mp hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hpy' : (p : ℝ) ≤ y := by dsimp only [y]; exact_mod_cast hpy
    rw [← div_eq_mul_inv, le_div_iff₀ hp0]
    exact mul_le_mul (Real.log_le_log hp0 hpy') hpy' hp0.le (Real.log_nonneg hy1)
  have hWx : Real.log x * x * S ≤ W := by
    dsimp only [S, W]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨hprime, hxp, _⟩ := mem_primeBand16.mp hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hxp' : x ≤ (p : ℝ) := by dsimp only [x]; exact_mod_cast hxp.le
    rw [← div_eq_mul_inv, div_le_iff₀ hp0]
    exact mul_le_mul (Real.log_le_log hx hxp') hxp' hx.le (Real.log_nonneg (hx1.trans hxp'))
  change (3 / 32 : ℝ) / J ≤ S ∧ S ≤ 16 / J
  constructor
  · apply (div_le_iff₀ hJ).2
    have h : (3 / 32 : ℝ) * (64 * L * x) ≤ (S * J) * (64 * L * x) := calc
      _ = 6 * L * x := by ring
      _ ≤ W := hWlow
      _ ≤ Real.log y * y * S := hWy
      _ = _ := by rw [hlogy, hyx]; ring
    exact le_of_mul_le_mul_right h (by positivity)
  · apply (le_div_iff₀ hJ).2
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hlx : 2 * L * J ≤ Real.log x := by
      rw [hlogx]
      dsimp only [J]
      nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hj1)]
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    have h : (S * J) * (2 * L * x) ≤ 16 * (2 * L * x) := calc
      _ = (2 * L * J) * x * S := by ring
      _ ≤ Real.log x * x * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlx hx.le) hS
      _ ≤ W := hWx
      _ ≤ 32 * L * x := hWhigh
      _ = _ := by ring
    exact le_of_mul_le_mul_right h (by positivity)

-- Chebyshev's upper bound shows each factor-of-16 band contributes O(1) to
-- the logarithm-weighted reciprocal sum, including the first two bands.
private theorem primeBand16_log_weight_le (j : ℕ) :
    (∑ p ∈ primeBand16 j, Real.log (p : ℝ) / p) ≤ 16 * Real.log 4 := by
  have hpos : 0 < (16 : ℝ) ^ j := by positivity
  have hlog (p : ℕ) (hp : p ∈ primeBand16 j) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (mem_primeBand16.mp hp).1.one_lt.le)
  have hsubset : primeBand16 j ⊆ Nat.primesLE (16 ^ (j + 1)) := Finset.sdiff_subset
  have hdom : (∑ p ∈ primeBand16 j, Real.log (p : ℝ)) ≤ Chebyshev.theta ((16 : ℝ) ^ (j + 1)) := by
    rw [show (16 : ℝ) ^ (j + 1) = ((16 ^ (j + 1) : ℕ) : ℝ) by push_cast; rfl,
      Chebyshev.theta_eq_sum_primesLE_log]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
  calc
    (∑ p ∈ primeBand16 j, Real.log (p : ℝ) / p) ≤
        ∑ p ∈ primeBand16 j, Real.log (p : ℝ) / (16 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (hlog p hp) hpos
        (by exact_mod_cast (mem_primeBand16.mp hp).2.1.le)
    _ = (∑ p ∈ primeBand16 j, Real.log (p : ℝ)) / (16 : ℝ) ^ j := by rw [Finset.sum_div]
    _ ≤ Chebyshev.theta ((16 : ℝ) ^ (j + 1)) / (16 : ℝ) ^ j :=
      div_le_div_of_nonneg_right hdom hpos.le
    _ ≤ (Real.log 4 * (16 : ℝ) ^ (j + 1)) / (16 : ℝ) ^ j :=
      div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (by positivity)) hpos.le
    _ = _ := by
      rw [pow_succ]
      field_simp

private theorem primesLE_pow16_log_weight_le (s : ℕ) :
    (∑ p ∈ Nat.primesLE (16 ^ s), Real.log (p : ℝ) / p) ≤ (16 * Real.log 4) * s := by
  induction s with
  | zero => simp [Nat.primesLE]
  | succ j ih =>
    have hmono : Nat.primesLE (16 ^ j) ⊆ Nat.primesLE (16 ^ (j + 1)) :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ) / p) hmono
    change (∑ p ∈ primeBand16 j, Real.log (p : ℝ) / p) +
      (∑ p ∈ Nat.primesLE (16 ^ j), Real.log (p : ℝ) / p) = _ at hsplit
    rw [← hsplit, Nat.cast_succ, mul_add, mul_one]
    exact (add_le_add (primeBand16_log_weight_le j) ih).trans (le_of_eq (add_comm _ _))

private theorem primesBelow_pow16_log_weight_le (s : ℕ) :
    (∑ p ∈ Nat.primesBelow (16 ^ s), Real.log (p : ℝ) / p) ≤ (16 * Real.log 4) * s := by
  have he : Nat.primesBelow (16 ^ s) ⊆ Nat.primesLE (16 ^ s) := by
    intro p hp
    obtain ⟨hlt, hp⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesLE.mpr ⟨hlt.le, hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg he (fun p hp _ => ?_)).trans
    (primesLE_pow16_log_weight_le s)
  have hp' := (Nat.mem_primesLE.mp hp).2
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)) (Nat.cast_nonneg _)

private def assignedLabels : Finset (Fin 11) := Finset.univ.erase 0

private theorem sum_smallAssignmentWeight_nonzero_at (P : Finset ℕ) (p : P) :
    ∑ s ∈ Finset.univ.filter (fun s : P → Fin 11 => s p ≠ 0), smallAssignmentWeight P s =
      10 / (4 * (p.1 : ℝ) + 10) := by
  classical
  let choices (q : P) : Finset (Fin 11) := if q = p then assignedLabels else Finset.univ
  have hf : (Finset.univ.filter (fun s : P → Fin 11 => s p ≠ 0)) =
      Fintype.piFinset choices := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hs q
      by_cases hqp : q = p
      · subst q
        simp only [choices, ite_true, assignedLabels, Finset.mem_erase, Finset.mem_univ, and_true]
        exact hs
      · simp [choices, hqp]
    · intro hs
      have h := hs p
      simpa only [choices, ite_true, assignedLabels, Finset.mem_erase, Finset.mem_univ, and_true]
        using h
  rw [hf, sum_smallAssignmentWeight_pi]
  rw [Finset.prod_eq_single_of_mem p (Finset.mem_univ _) (fun q _ hq => by
    simp only [choices, ite_eq_right hq, sum_smallChoiceWeight])]
  simp only [choices, ite_true]
  have hcard : assignedLabels.card = 10 := by
    simp [assignedLabels, Finset.card_erase_of_mem (Finset.mem_univ _)]
  calc
    (∑ e ∈ assignedLabels, smallChoiceWeight p.1 e) =
        ∑ _e ∈ assignedLabels, (1 : ℝ) / (4 * (p.1 : ℝ) + 10) := by
      apply Finset.sum_congr rfl
      intro e he
      have hne := (Finset.mem_erase.mp he).1
      simp only [smallChoiceWeight, ite_eq_right hne]
    _ = _ := by simp [hcard, nsmul_eq_mul, div_eq_mul_inv]

private theorem log_allSmallProduct (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (s : P → Fin 11) :
    Real.log (vertexSmallProduct P s assignedLabels : ℝ) =
      ∑ p : P, if s p ≠ 0 then Real.log (p.1 : ℝ) else 0 := by
  rw [vertexSmallProduct, vertexSmallPrimes, Finset.prod_image Subtype.val_injective.injOn]
  push_cast
  rw [Real.log_prod (fun p _ => by exact_mod_cast (hP p.1 p.2).ne_zero), Finset.sum_filter]
  simp only [assignedLabels, Finset.mem_erase, Finset.mem_univ, and_true, id_eq]

private theorem sum_smallAssignmentWeight_mul_log_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ s : P → Fin 11, smallAssignmentWeight P s *
      Real.log (vertexSmallProduct P s assignedLabels : ℝ)) ≤
      (5 / 2 : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  classical
  have hlog (p : P) : 0 ≤ Real.log (p.1 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hP p.1 p.2).one_lt.le)
  calc
    (∑ s : P → Fin 11, smallAssignmentWeight P s *
      Real.log (vertexSmallProduct P s assignedLabels : ℝ)) =
        ∑ s : P → Fin 11, ∑ p : P,
          if s p ≠ 0 then smallAssignmentWeight P s * Real.log (p.1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [log_allSmallProduct P hP, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      split <;> simp_all
    _ = ∑ p : P, (10 / (4 * (p.1 : ℝ) + 10)) * Real.log (p.1 : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← sum_smallAssignmentWeight_nonzero_at P p, Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ p : P, (5 / 2 : ℝ) * (Real.log (p.1 : ℝ) / p.1) := by
      apply Finset.sum_le_sum
      intro p _
      have hpos : 0 < (p.1 : ℝ) := Nat.cast_pos.mpr (hP p.1 p.2).pos
      have hd : 0 < 4 * (p.1 : ℝ) + 10 := by positivity
      have hcoef : 10 / (4 * (p.1 : ℝ) + 10) ≤ (5 / 2 : ℝ) / p.1 := by
        apply (div_le_div_iff₀ hd hpos).mpr
        linarith
      calc
        _ ≤ ((5 / 2 : ℝ) / p.1) * Real.log (p.1 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (hlog p)
        _ = _ := by
          simp only [div_eq_mul_inv]
          ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact (Finset.sum_subtype P (fun _ => Iff.rfl) (fun p : ℕ => Real.log (p : ℝ) / p)).symm

private theorem vertexSmallProduct_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (s : P → Fin 11) (I : Finset (Fin 11)) : 0 < vertexSmallProduct P s I := by
  apply Finset.prod_pos
  intro p hp
  exact (hP p (vertexSmallPrimes_subset P s I hp)).pos

private def goodSmallAssignments (S T : ℕ) : Finset ((Nat.primesBelow (16 ^ S)) → Fin 11) :=
  Finset.univ.filter fun s =>
    vertexSmallProduct (Nat.primesBelow (16 ^ S)) s assignedLabels ≤ 16 ^ T

-- The total product of all assigned small primes stays below the cutoff on a
-- subset of assignments of mass at least one half.
private theorem sum_weight_goodSmallAssignments_ge_half (S T : ℕ) (hT : 0 < T)
    (hST : 40 * S ≤ T) :
    (1 / 2 : ℝ) ≤ ∑ s ∈ goodSmallAssignments S T,
      smallAssignmentWeight (Nat.primesBelow (16 ^ S)) s := by
  classical
  let P := Nat.primesBelow (16 ^ S)
  let good := goodSmallAssignments S T
  let bad := (Finset.univ : Finset (P → Fin 11)) \ good
  let L := Real.log ((16 : ℝ) ^ T)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hL : 0 < L := by
    dsimp only [L]
    rw [Real.log_pow]
    exact mul_pos (Nat.cast_pos.mpr hT) (Real.log_pos (by norm_num))
  have hcast : 40 * (S : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
  have hexp : (∑ s : P → Fin 11, smallAssignmentWeight P s *
      Real.log (vertexSmallProduct P s assignedLabels : ℝ)) ≤ L / 2 := by
    calc
      _ ≤ (5 / 2 : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / p :=
        sum_smallAssignmentWeight_mul_log_le P hP
      _ ≤ (5 / 2 : ℝ) * ((16 * Real.log 4) * S) :=
        mul_le_mul_of_nonneg_left (primesBelow_pow16_log_weight_le S) (by positivity)
      _ ≤ L / 2 := by
        rw [log_four]
        dsimp only [L]
        rw [log_pow16]
        have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hscaled := mul_le_mul_of_nonneg_right hcast hlog₂
        nlinarith only [hscaled]
  have hbad : (∑ s ∈ bad, smallAssignmentWeight P s) * L ≤ L / 2 := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ s ∈ bad, smallAssignmentWeight P s *
            Real.log (vertexSmallProduct P s assignedLabels : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hn := (Finset.mem_sdiff.mp hs).2
        have hcut : (16 : ℕ) ^ T < vertexSmallProduct P s assignedLabels := by
          apply lt_of_not_ge
          intro hh
          exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        have hcut' : (16 : ℝ) ^ T ≤ (vertexSmallProduct P s assignedLabels : ℝ) := by
          exact_mod_cast hcut.le
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hcut')
          (smallAssignmentWeight_nonneg P s)
      _ ≤ ∑ s : P → Fin 11, smallAssignmentWeight P s *
            Real.log (vertexSmallProduct P s assignedLabels : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro s _ _
        have hp : (1 : ℝ) ≤ (vertexSmallProduct P s assignedLabels : ℝ) := by
          exact_mod_cast vertexSmallProduct_pos P hP s assignedLabels
        exact mul_nonneg (smallAssignmentWeight_nonneg P s) (Real.log_nonneg hp)
      _ ≤ _ := hexp
  have hbad' : ∑ s ∈ bad, smallAssignmentWeight P s ≤ 1 / 2 :=
    le_of_mul_le_mul_right (by linarith only [hbad]) hL
  have hpart := Finset.sum_sdiff (Finset.subset_univ good) (f := smallAssignmentWeight P)
  rw [sum_smallAssignmentWeight] at hpart
  change (∑ s ∈ bad, smallAssignmentWeight P s) +
    (∑ s ∈ good, smallAssignmentWeight P s) = 1 at hpart
  change (1 / 2 : ℝ) ≤ ∑ s ∈ good, smallAssignmentWeight P s
  linarith

private theorem primeBand16_bin {j p : ℕ} (h : p ∈ primeBand16 j) :
    Nat.log 16 (p - 1) = j := by
  obtain ⟨_, hlo, hhi⟩ := mem_primeBand16.mp h
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · omega

private def edgeLabel : Fin 10 ↪ Fin 11 :=
  ⟨Fin.succ, fun _ _ h => Fin.succ_inj.mp h⟩

private def edgeLabelsAt (v : Fin 5) : Finset (Fin 11) :=
  (fiveIncidentEdges v).map edgeLabel

private theorem zero_notMem_edgeLabelsAt (v : Fin 5) : 0 ∉ edgeLabelsAt v := by
  intro h
  obtain ⟨e, _, he⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero e he

private theorem card_fiveIncidentEdges (v : Fin 5) : (fiveIncidentEdges v).card = 4 := by
  revert v
  decide

private theorem card_edgeLabelsAt (v : Fin 5) : (edgeLabelsAt v).card = 4 := by
  simpa only [edgeLabelsAt, Finset.card_map] using card_fiveIncidentEdges v

private theorem edgeLabelsAt_card_vertices (e : Fin 11) (he : e ≠ 0) :
    (Finset.univ.filter fun v : Fin 5 => e ∈ edgeLabelsAt v).card = 2 := by
  revert e
  decide

private theorem fiveIncidentEdges_not_subset (i j : Fin 5) (h : i ≠ j) :
    ∃ e ∈ fiveIncidentEdges i, e ∉ fiveIncidentEdges j := by
  classical
  revert i j
  decide

private theorem vertexSmallProduct_as_prod (P : Finset ℕ) (s : P → Fin 11) (I : Finset (Fin 11)) :
    vertexSmallProduct P s I = ∏ p : P, if s p ∈ I then p.1 else 1 := by
  rw [vertexSmallProduct, vertexSmallPrimes, Finset.prod_image Subtype.val_injective.injOn,
    Finset.prod_filter]
  rfl

private theorem vertexSmallProduct_primeFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (s : P → Fin 11) (I : Finset (Fin 11)) :
    (vertexSmallProduct P s I).primeFactors = vertexSmallPrimes P s I :=
  Nat.primeFactors_prod fun p hp => hP p (vertexSmallPrimes_subset P s I hp)

private theorem vertexSmallProduct_le_all (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (s : P → Fin 11) (v : Fin 5) :
    vertexSmallProduct P s (edgeLabelsAt v) ≤ vertexSmallProduct P s assignedLabels := by
  have hsub : vertexSmallPrimes P s (edgeLabelsAt v) ⊆ vertexSmallPrimes P s assignedLabels := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    refine (mem_vertexSmallPrimes s assignedLabels q).mpr ?_
    have hqi : s q ∈ edgeLabelsAt v := (Finset.mem_filter.mp hq).2
    exact Finset.mem_erase.mpr
      ⟨fun he => zero_notMem_edgeLabelsAt v (he ▸ hqi), Finset.mem_univ _⟩
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => Nat.zero_le _)
    fun p hp _ => (hP p (vertexSmallPrimes_subset P s assignedLabels hp)).one_lt.le

private theorem isSquare_prod_vertexSmall (P : Finset ℕ) (s : P → Fin 11) :
    IsSquare (∏ v, vertexSmallProduct P s (edgeLabelsAt v)) := by
  classical
  refine ⟨vertexSmallProduct P s assignedLabels, ?_⟩
  simp only [vertexSmallProduct_as_prod, Finset.prod_mul_distrib.symm]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  by_cases he : s p = 0
  · simp [he, assignedLabels, zero_notMem_edgeLabelsAt]
  · rw [← Finset.prod_filter, Finset.prod_const, edgeLabelsAt_card_vertices _ he]
    simp [assignedLabels, he, pow_two]

private def largeVertexProduct (p : Fin 10 → ℕ) (v : Fin 5) : ℕ :=
  ∏ e ∈ fiveIncidentEdges v, p e

private theorem largeVertexProduct_pos {p : Fin 10 → ℕ} (hp : ∀ e, (p e).Prime) (v : Fin 5) :
    0 < largeVertexProduct p v :=
  Finset.prod_pos fun e _ => (hp e).pos

private theorem isSquare_prod_largeVertex (p : Fin 10 → ℕ) :
    IsSquare (∏ v, largeVertexProduct p v) := by
  have he (v : Fin 5) : largeVertexProduct p v =
      vertexProducts (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) v := by
    rcases cases_fin5 v with rfl | rfl | rfl | rfl | rfl <;>
      simp [largeVertexProduct, fiveIncidentEdges, vertexProducts, Finset.prod_insert,
        mul_assoc]
  simp only [he]
  exact isSquare_prod_vertexProducts ..

private theorem largeVertexProduct_primeFactors {p : Fin 10 → ℕ}
    (hp : ∀ e, (p e).Prime) (hinj : Function.Injective p) (v : Fin 5) :
    (largeVertexProduct p v).primeFactors = (fiveIncidentEdges v).image p := by
  have h := Nat.primeFactors_prod (s := (fiveIncidentEdges v).image p) (by
    intro n hn
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
    exact hp e)
  rw [Finset.prod_image hinj.injOn] at h
  exact h

private def splitVertexProduct (P : Finset ℕ) (s : P → Fin 11) (p : Fin 10 → ℕ)
    (v : Fin 5) : ℕ := vertexSmallProduct P s (edgeLabelsAt v) * largeVertexProduct p v

private theorem splitVertexProduct_primeFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (s : P → Fin 11) {p : Fin 10 → ℕ} (hp : ∀ e, (p e).Prime)
    (hinj : Function.Injective p) (v : Fin 5) :
    (splitVertexProduct P s p v).primeFactors =
      vertexSmallPrimes P s (edgeLabelsAt v) ∪ (fiveIncidentEdges v).image p := by
  rw [splitVertexProduct, Nat.primeFactors_mul
    (vertexSmallProduct_pos P hP s (edgeLabelsAt v)).ne' (largeVertexProduct_pos hp v).ne',
    vertexSmallProduct_primeFactors P hP, largeVertexProduct_primeFactors hp hinj]

private theorem isSquare_prod_splitVertexProduct (P : Finset ℕ) (s : P → Fin 11)
    (p : Fin 10 → ℕ) : IsSquare (∏ v, splitVertexProduct P s p v) := by
  simp only [splitVertexProduct, Finset.prod_mul_distrib]
  exact (isSquare_prod_vertexSmall P s).mul (isSquare_prod_largeVertex p)

-- A band index is uniquely determined by a prime, even at the right endpoint.
private def primesForBins (z : Fin 10 → ℤ) : Finset (Fin 10 → ℕ) :=
  Fintype.piFinset fun e => primeBand16 (z e).toNat

private theorem primesForBins_disjoint {a b : Fin 10 → ℤ} (ha : ∀ e, 0 ≤ a e)
    (hb : ∀ e, 0 ≤ b e) (hne : a ≠ b) : Disjoint (primesForBins a) (primesForBins b) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  apply hne
  funext e
  have hl := primeBand16_bin (Fintype.mem_piFinset.mp hp e)
  have hr := primeBand16_bin (Fintype.mem_piFinset.mp hq e)
  have h := congrArg (fun n : ℕ => (n : ℤ)) (hl.symm.trans hr)
  change ((a e).toNat : ℤ) = ((b e).toNat : ℤ) at h
  rwa [Int.toNat_of_nonneg (ha e), Int.toNat_of_nonneg (hb e)] at h

private def primesForFamily (G : Finset (Fin 10 → ℤ)) : Finset (Fin 10 → ℕ) :=
  G.biUnion primesForBins

private noncomputable def largeAssignmentWeight (p : Fin 10 → ℕ) : ℝ :=
  ∏ e : Fin 10, (p e : ℝ)⁻¹

private theorem largeAssignmentWeight_nonneg (p : Fin 10 → ℕ) :
    0 ≤ largeAssignmentWeight p :=
  Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

private noncomputable def bandMass (j : ℕ) : ℝ := ∑ p ∈ primeBand16 j, (p : ℝ)⁻¹

private theorem sum_largeWeight_forBins (z : Fin 10 → ℤ) :
    ∑ p ∈ primesForBins z, largeAssignmentWeight p = ∏ e : Fin 10, bandMass (z e).toNat := by
  unfold primesForBins largeAssignmentWeight bandMass
  rw [Finset.prod_univ_sum]

private theorem sum_largeWeight_ge (G : Finset (Fin 10 → ℤ))
    (hG : ∀ z ∈ G, ∀ e, 0 ≤ z e) {l : ℝ} (hl : 0 ≤ l)
    (hMass : ∀ z ∈ G, ∀ e : Fin 10, l ≤ bandMass (z e).toNat) :
    (G.card : ℝ) * l ^ 10 ≤ ∑ p ∈ primesForFamily G, largeAssignmentWeight p := by
  classical
  rw [primesForFamily, Finset.sum_biUnion (fun a ha b hb hab =>
    primesForBins_disjoint (hG a ha) (hG b hb) hab)]
  calc
    _ = ∑ _z ∈ G, l ^ 10 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      rw [sum_largeWeight_forBins]
      calc
        l ^ 10 = ∏ _e : Fin 10, l := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hl) fun e _ => hMass z hz e

private theorem sum_fixedLargeWeight_forBins_le (z : Fin 10 → ℤ) (I : Finset (Fin 10))
    (q : Fin 10 → ℕ) {U : ℝ}
    (hMass : ∀ e, bandMass (z e).toNat ≤ U) :
    ∑ p ∈ (primesForBins z).filter (fun p => ∀ e ∈ I, p e = q e), largeAssignmentWeight p ≤
      (∏ e ∈ I, (q e : ℝ)⁻¹) * U ^ (10 - I.card) := by
  classical
  let choices (e : Fin 10) := if e ∈ I then {q e} else primeBand16 (z e).toNat
  have hsub : (primesForBins z).filter (fun p => ∀ e ∈ I, p e = q e) ⊆
      Fintype.piFinset choices := by
    intro p hp
    obtain ⟨hb, hfixed⟩ := Finset.mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro e
    by_cases he : e ∈ I
    · simp only [choices, ite_eq_left he, Finset.mem_singleton]
      exact hfixed e he
    · simpa only [choices, ite_eq_right he] using Fintype.mem_piFinset.mp hb e
  calc
    _ ≤ ∑ p ∈ Fintype.piFinset choices, largeAssignmentWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => largeAssignmentWeight_nonneg p
    _ = ∏ e : Fin 10, ∑ p ∈ choices e, (p : ℝ)⁻¹ := by
      unfold largeAssignmentWeight
      rw [Finset.prod_univ_sum]
    _ ≤ ∏ e : Fin 10, if e ∈ I then (q e : ℝ)⁻¹ else U := by
      apply Finset.prod_le_prod₀
      · intro e _
        exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      · intro e _
        by_cases he : e ∈ I
        · simp [choices, he]
        · simpa only [choices, ite_eq_right he, bandMass] using hMass e
    _ = _ := by
      rw [Finset.prod_ite, Finset.prod_const]
      have h₁ : (Finset.univ.filter fun e : Fin 10 => e ∈ I) = I := by simp
      have h₂ : (Finset.univ.filter fun e : Fin 10 => e ∉ I) = Finset.univ \ I := by
        ext e
        simp
      rw [h₁, h₂, Finset.card_sdiff_of_subset (Finset.subset_univ I)]
      simp

private theorem sum_fixedLargeWeight_le (G : Finset (Fin 10 → ℤ))
    (hG : ∀ z ∈ G, ∀ e, 0 ≤ z e) (I : Finset (Fin 10)) (q : Fin 10 → ℕ) {U : ℝ}
    (hMass : ∀ z ∈ G, ∀ e : Fin 10, bandMass (z e).toNat ≤ U) :
    ∑ p ∈ (primesForFamily G).filter (fun p => ∀ e ∈ I, p e = q e), largeAssignmentWeight p ≤
      (((G.filter fun z => ∀ e ∈ I, z e = (Nat.log 16 (q e - 1) : ℤ)).card : ℕ) : ℝ) *
        ((∏ e ∈ I, (q e : ℝ)⁻¹) * U ^ (10 - I.card)) := by
  classical
  let G' := G.filter fun z => ∀ e ∈ I, z e = (Nat.log 16 (q e - 1) : ℤ)
  let B (z : Fin 10 → ℤ) := (primesForBins z).filter fun p => ∀ e ∈ I, p e = q e
  have hEq : (primesForFamily G).filter (fun p => ∀ e ∈ I, p e = q e) = G'.biUnion B := by
    ext p
    constructor
    · intro hp
      obtain ⟨hG₀, hf⟩ := Finset.mem_filter.mp hp
      obtain ⟨z, hz, hb⟩ := Finset.mem_biUnion.mp hG₀
      have h := Fintype.mem_piFinset.mp hb
      have hfit : ∀ e ∈ I, z e = (Nat.log 16 (q e - 1) : ℤ) := by
        intro e he
        have he' := primeBand16_bin (h e)
        rw [hf e he] at he'
        have hc := congrArg (fun n : ℕ => (n : ℤ)) he'.symm
        change ((z e).toNat : ℤ) = (Nat.log 16 (q e - 1) : ℤ) at hc
        rwa [Int.toNat_of_nonneg (hG z hz e)] at hc
      exact Finset.mem_biUnion.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz, hfit⟩, Finset.mem_filter.mpr ⟨hb, hf⟩⟩
    · intro hp
      obtain ⟨z, hz, hp⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hp).1⟩, (Finset.mem_filter.mp hp).2⟩
  rw [hEq, Finset.sum_biUnion]
  · calc
      _ ≤ ∑ _z ∈ G', (∏ e ∈ I, (q e : ℝ)⁻¹) * U ^ (10 - I.card) := by
        apply Finset.sum_le_sum
        intro z hz
        exact sum_fixedLargeWeight_forBins_le z I q (hMass z (Finset.mem_filter.mp hz).1)
      _ = _ := by simp [G', nsmul_eq_mul]
  · intro a ha b hb hab
    apply Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact primesForBins_disjoint (hG a (Finset.mem_filter.mp ha).1)
      (hG b (Finset.mem_filter.mp hb).1) hab

private def fiveBinBox (T : ℕ) (e : Fin 10) : Finset ℤ :=
  Finset.Icc (fiveBinCenter T e - 66 * (T : ℤ)) (fiveBinCenter T e + 66 * (T : ℤ))

private def fiveBinRows (T : ℕ) (d : Fin 5 → ℤ) (v : Fin 5) : Finset ℤ :=
  Finset.Icc (262144 * (T : ℤ) - 6 - d v) (262144 * (T : ℤ) - 5 - d v)

private def fiveBins (T : ℕ) (d : Fin 5 → ℤ) : Finset (Fin 10 → ℤ) :=
  feasibleBins (fiveBinBox T) (fiveBinRows T d)

private theorem card_fiveBinBox (T : ℕ) (e : Fin 10) : (fiveBinBox T e).card = 132 * T + 1 := by
  rw [fiveBinBox, Int.card_Icc]
  omega

private theorem card_fiveBinRows (T : ℕ) (d : Fin 5 → ℤ) (v : Fin 5) :
    (fiveBinRows T d v).card = 2 := by
  rw [fiveBinRows, Int.card_Icc]
  omega

private theorem fiveBinCoefficient_bounds : ∀ e, 407 ≤ fiveBinCoefficient e ∧
    fiveBinCoefficient e ≤ 593 := by decide

private theorem fiveBinBox_bounds {T : ℕ} (hT : 0 < T) {e : Fin 10} {a : ℤ}
    (ha : a ∈ fiveBinBox T e) : (T : ℤ) ≤ a ∧ a + 1 ≤ 262144 * (T : ℤ) := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hlo, hhi⟩ := fiveBinCoefficient_bounds e
  have hn : 0 ≤ 128 * (T : ℤ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hlo hn
  have h₂ := mul_le_mul_of_nonneg_right hhi hn
  change 407 * (128 * (T : ℤ)) ≤ fiveBinCenter T e at h₁
  change fiveBinCenter T e ≤ 593 * (128 * (T : ℤ)) at h₂
  omega

private theorem fiveBin_near {T : ℕ} {e : Fin 10} {a : ℤ} (ha : a ∈ fiveBinBox T e) :
    |a - fiveBinCenter T e| ≤ 66 * (T : ℤ) := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  exact abs_le.mpr (by omega)

-- The bin box does not depend on the small part of the configuration. Thus a
-- large prime identifies the same edge even between different small assignments.
private def RespectsBinBox (T : ℕ) (p : Fin 10 → ℕ) : Prop :=
  ∀ e, p e ∈ primeBand16 (Nat.log 16 (p e - 1)) ∧
    (Nat.log 16 (p e - 1) : ℤ) ∈ fiveBinBox T e

private theorem respectsBinBox_of_mem_primesForFamily {T : ℕ} (hT : 0 < T) {d : Fin 5 → ℤ}
    {p : Fin 10 → ℕ} (hp : p ∈ primesForFamily (fiveBins T d)) : RespectsBinBox T p := by
  obtain ⟨z, hz, hb⟩ := Finset.mem_biUnion.mp hp
  have hbox := (mem_feasibleBins.mp hz).1
  intro e
  have h := Fintype.mem_piFinset.mp hb e
  have hn : 0 ≤ z e := by
    have hlo := (fiveBinBox_bounds hT (hbox e)).1
    omega
  rw [primeBand16_bin h]
  refine ⟨h, ?_⟩
  rw [Int.toNat_of_nonneg hn]
  exact hbox e

private theorem RespectsBinBox.prime {T : ℕ} {p : Fin 10 → ℕ} (h : RespectsBinBox T p)
    (e : Fin 10) : (p e).Prime := (mem_primeBand16.mp (h e).1).1

private theorem RespectsBinBox.eq_edge {T : ℕ} (hT : 0 < T) {p q : Fin 10 → ℕ}
    (hp : RespectsBinBox T p) (hq : RespectsBinBox T q) {e f : Fin 10}
    (h : p e = q f) : e = f := by
  apply unique_near_binCenter hT (fiveBin_near (hp e).2) (fiveBin_near (hq f).2)
  rw [h]

private theorem RespectsBinBox.injective {T : ℕ} (hT : 0 < T) {p : Fin 10 → ℕ}
    (hp : RespectsBinBox T p) : Function.Injective p := fun _ _ h => hp.eq_edge hT hp h

private theorem RespectsBinBox.notMem_small {T S : ℕ} (hT : 0 < T) (hST : S ≤ T)
    {p : Fin 10 → ℕ} (hp : RespectsBinBox T p) (e : Fin 10) :
    p e ∉ Nat.primesBelow (16 ^ S) := by
  have h := (fiveBinBox_bounds hT (hp e).2).1
  have hlog : S ≤ Nat.log 16 (p e - 1) := hST.trans (by exact_mod_cast h)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (16 : ℕ)) hlog
  exact fun hm => (Nat.mem_primesBelow.mp hm).1.not_ge
    (hpow.trans (mem_primeBand16.mp (hp e).1).2.1.le)

private theorem primeFactors_sdiff_small {P : Finset ℕ} (hP : ∀ n ∈ P, n.Prime)
    (s : P → Fin 11) {p : Fin 10 → ℕ} (hp : ∀ e, (p e).Prime)
    (hinj : Function.Injective p) (hsep : ∀ e, p e ∉ P) (v : Fin 5) :
    (splitVertexProduct P s p v).primeFactors \ P = (fiveIncidentEdges v).image p := by
  rw [splitVertexProduct_primeFactors P hP s hp hinj v]
  ext n
  constructor
  · intro hn
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hn
    exact (Finset.mem_union.mp ha).resolve_left (fun hh => hb (vertexSmallPrimes_subset P s _ hh))
  · intro hn
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hn), ?_⟩
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
    exact hsep e

private theorem splitVertexProduct_injective {T S : ℕ} (hT : 0 < T) (hST : S ≤ T)
    (s : (Nat.primesBelow (16 ^ S)) → Fin 11) {p : Fin 10 → ℕ} (hp : RespectsBinBox T p) :
    Function.Injective (splitVertexProduct (Nat.primesBelow (16 ^ S)) s p) := by
  intro i j hij
  by_contra hne
  let P := Nat.primesBelow (16 ^ S)
  have hprime (n : ℕ) (hn : n ∈ P) : n.Prime := (Nat.mem_primesBelow.mp hn).2
  have hfac (v : Fin 5) := primeFactors_sdiff_small hprime s hp.prime (hp.injective hT)
    (hp.notMem_small hT hST) v
  have hImg : (fiveIncidentEdges i).image p = (fiveIncidentEdges j).image p := by
    rw [← hfac i, ← hfac j, hij]
  obtain ⟨e, hi, hj⟩ := fiveIncidentEdges_not_subset i j hne
  have he : p e ∈ (fiveIncidentEdges j).image p := hImg ▸ Finset.mem_image_of_mem p hi
  obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp he
  exact hj ((hp.injective hT hfe) ▸ hf)

private theorem recover_incidentPrimes {T S : ℕ} (hT : 0 < T) (hST : S ≤ T)
    (s s' : (Nat.primesBelow (16 ^ S)) → Fin 11) {p p' : Fin 10 → ℕ}
    (hp : RespectsBinBox T p) (hp' : RespectsBinBox T p') {i : Fin 5}
    (h : splitVertexProduct (Nat.primesBelow (16 ^ S)) s p i =
      splitVertexProduct (Nat.primesBelow (16 ^ S)) s' p' i) :
    ∀ e ∈ fiveIncidentEdges i, p e = p' e := by
  let P := Nat.primesBelow (16 ^ S)
  have hprime (n : ℕ) (hn : n ∈ P) : n.Prime := (Nat.mem_primesBelow.mp hn).2
  have hfac := primeFactors_sdiff_small hprime s hp.prime (hp.injective hT)
    (hp.notMem_small hT hST) i
  have hfac' := primeFactors_sdiff_small hprime s' hp'.prime (hp'.injective hT)
    (hp'.notMem_small hT hST) i
  have hImg : (fiveIncidentEdges i).image p = (fiveIncidentEdges i).image p' := by
    rw [← hfac, ← hfac', h]
  intro e he
  have hmem : p e ∈ (fiveIncidentEdges i).image p' := hImg ▸ Finset.mem_image_of_mem p he
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hmem
  have hfe := hp'.eq_edge hT hp hf
  subst f
  exact hf.symm

-- Use the same five sums for the exponent estimates and for the count of fibers.
private theorem fiveBinSums_eq_sum (z : Fin 10 → ℤ) (v : Fin 5) :
    fiveBinSums z v = ∑ e ∈ fiveIncidentEdges v, z e := by
  rcases cases_fin5 v with rfl | rfl | rfl | rfl | rfl <;>
    simp [fiveBinSums, fiveIncidentEdges, Finset.sum_insert, add_assoc]

private theorem fiveBin_nonneg {T : ℕ} (hT : 0 < T) {d : Fin 5 → ℤ}
    {z : Fin 10 → ℤ} (hz : z ∈ fiveBins T d) (e : Fin 10) : 0 ≤ z e := by
  have hlo := (fiveBinBox_bounds hT ((mem_feasibleBins.mp hz).1 e)).1
  omega

private theorem bandMass_fiveBin_bounds {T : ℕ} (hT : 2 ≤ T) {d : Fin 5 → ℤ}
    {z : Fin 10 → ℤ} (hz : z ∈ fiveBins T d) (e : Fin 10) :
    ((3 / 32 : ℝ) / 262144) / (T : ℝ) ≤ bandMass (z e).toNat ∧
      bandMass (z e).toNat ≤ 16 / (T : ℝ) := by
  obtain ⟨hlo, hhi⟩ := fiveBinBox_bounds (by omega : 0 < T) ((mem_feasibleBins.mp hz).1 e)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlon : T ≤ (z e).toNat := by omega
  have hhin : (z e).toNat + 1 ≤ 262144 * T := by omega
  obtain ⟨lo, hi⟩ := primeBand16_reciprocal_bounds (z e).toNat (hT.trans hlon)
  have jl : (T : ℝ) ≤ ((z e).toNat : ℝ) + 1 := by exact_mod_cast hlon.trans (Nat.le_succ _)
  have ju : ((z e).toNat : ℝ) + 1 ≤ 262144 * (T : ℝ) := by exact_mod_cast hhin
  constructor
  · apply le_trans _ lo
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ju
  · exact hi.trans (div_le_div_of_nonneg_left (by norm_num) hTpos jl)

-- One contribution for each of the five free edge indices leaves a mass of order T⁻⁵.
private theorem goodLarge_mass_ge (T : ℕ) (hT : 2 ≤ T) (d : Fin 5 → ℤ)
    (hd₀ : ∀ v, 0 ≤ d v) (hd₁ : ∀ v, d v ≤ 4 * (T : ℤ)) :
    (((3 / 32 : ℝ) / 262144) ^ 10) / (T : ℝ) ^ 5 ≤
      ∑ p ∈ primesForFamily (fiveBins T d), largeAssignmentWeight p := by
  let l : ℝ := (3 / 32) / 262144
  have hcount : (T + 1) ^ 5 ≤ (fiveBins T d).card :=
    pow_le_card_feasibleBins T (by omega) d hd₀ hd₁
  have hc : (T : ℝ) ^ 5 ≤ ((fiveBins T d).card : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ T) 5).trans hcount
  calc
    _ = (T : ℝ) ^ 5 * (l / (T : ℝ)) ^ 10 := by
      have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
      change l ^ 10 / (T : ℝ) ^ 5 = _
      field_simp
    _ ≤ ((fiveBins T d).card : ℝ) * (l / (T : ℝ)) ^ 10 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := sum_largeWeight_ge _ (fun _ hz => fiveBin_nonneg (by omega) hz)
      (by positivity) (fun z hz e => (bandMass_fiveBin_bounds hT hz e).1)

-- Four incident prime values fix four edge bins; the six remaining edge
-- weights have a two-index count after the four degree conditions.
private theorem goodLarge_fixed_mass_le (T : ℕ) (hT : 2 ≤ T) (d : Fin 5 → ℤ)
    (v : Fin 5) (q : Fin 10 → ℕ) :
    ∑ p ∈ (primesForFamily (fiveBins T d)).filter (fun p => ∀ e ∈ fiveIncidentEdges v, p e = q e),
      largeAssignmentWeight p ≤ (133 : ℝ)^2 * 32 * (16 : ℝ)^6 /
      ((largeVertexProduct q v : ℝ) * (T : ℝ)^4) := by
  classical
  let I := fiveIncidentEdges v
  let fixed (e : Fin 10) : ℤ := Nat.log 16 (q e - 1)
  let G := fiveBins T d
  let G' := G.filter fun z => ∀ e ∈ I, z e = fixed e
  have hcount : G'.card ≤ (133 * T)^2 * 32 := by
    have hh := card_conditionedBins_le G' (fiveBinBox T) (fiveBinRows T d) v fixed
      (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
    simp only [card_fiveBinBox, card_fiveBinRows, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hh
    refine hh.trans ?_
    have hb : 132 * T + 1 ≤ 133 * T := by omega
    calc
      (132 * T + 1) * (132 * T + 1) * 2 ^ 5 ≤ (133 * T) * (133 * T) * 2 ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hb)
      _ = _ := by ring
  have hcast : (G'.card : ℝ) ≤ (133 * (T : ℝ))^2 * 32 := by exact_mod_cast hcount
  have hI : I.card = 4 := card_fiveIncidentEdges v
  have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hinv : (∏ e ∈ I, (q e : ℝ)⁻¹) = (largeVertexProduct q v : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, largeVertexProduct, Nat.cast_prod]
  change (∑ p ∈ (primesForFamily G).filter (fun p => ∀ e ∈ I, p e = q e),
    largeAssignmentWeight p) ≤ _
  calc
    _ ≤ (G'.card : ℝ) * ((∏ e ∈ I, (q e : ℝ)⁻¹) * (16 / (T : ℝ)) ^ (10 - I.card)) :=
      sum_fixedLargeWeight_le G (fun _ hz => fiveBin_nonneg (by omega) hz) I q
        (fun _ hz e => (bandMass_fiveBin_bounds hT hz e).2)
    _ ≤ (133 * (T : ℝ))^2 * 32 *
          ((largeVertexProduct q v : ℝ)⁻¹ * (16 / (T : ℝ)) ^ 6) := by
      rw [hI, hinv]
      exact mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by
      by_cases hq : largeVertexProduct q v = 0
      · simp [hq]
      · have hq' : (largeVertexProduct q v : ℝ) ≠ 0 := by exact_mod_cast hq
        field_simp

private def smallExponents (P : Finset ℕ) (s : P → Fin 11) (v : Fin 5) : ℤ :=
  Nat.log 16 (vertexSmallProduct P s (edgeLabelsAt v))

private theorem smallExponents_nonneg (P : Finset ℕ) (s : P → Fin 11) (v : Fin 5) :
    0 ≤ smallExponents P s v := by
  unfold smallExponents
  positivity

private theorem smallExponents_le {T S : ℕ} {s : (Nat.primesBelow (16 ^ S)) → Fin 11}
    (hs : s ∈ goodSmallAssignments S T) (v : Fin 5) :
    smallExponents (Nat.primesBelow (16 ^ S)) s v ≤ (T : ℤ) := by
  let P := Nat.primesBelow (16 ^ S)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hcut : vertexSmallProduct P s assignedLabels ≤ 16 ^ T := (Finset.mem_filter.mp hs).2
  have hlog := Nat.log_mono_right (b := 16) ((vertexSmallProduct_le_all P hP s v).trans hcut)
  rw [Nat.log_pow (by decide : 1 < (16 : ℕ))] at hlog
  unfold smallExponents
  exact_mod_cast hlog

private def fiveScale (T : ℕ) : ℕ := 16 ^ (262144 * T)

private theorem splitVertexProduct_bounds {T S : ℕ} (hT : 0 < T)
    {s : (Nat.primesBelow (16 ^ S)) → Fin 11} {p : Fin 10 → ℕ}
    (hp : p ∈ primesForFamily (fiveBins T (smallExponents (Nat.primesBelow (16 ^ S)) s)))
    (v : Fin 5) :
    16 ^ (262144 * T - 6) ≤ splitVertexProduct (Nat.primesBelow (16 ^ S)) s p v ∧
      splitVertexProduct (Nat.primesBelow (16 ^ S)) s p v ≤ fiveScale T := by
  let P := Nat.primesBelow (16 ^ S)
  let d := vertexSmallProduct P s (edgeLabelsAt v)
  let I := fiveIncidentEdges v
  let Q := 262144 * T
  have hP (n : ℕ) (hn : n ∈ P) : n.Prime := (Nat.mem_primesBelow.mp hn).2
  have hd : 0 < d := vertexSmallProduct_pos P hP s (edgeLabelsAt v)
  obtain ⟨z, hz, hband⟩ := Finset.mem_biUnion.mp hp
  let b (e : Fin 10) : ℕ := (z e).toNat
  have hlo (e : Fin 10) : 16 ^ b e ≤ p e :=
    (mem_primeBand16.mp (Fintype.mem_piFinset.mp hband e)).2.1.le
  have hhi (e : Fin 10) : p e ≤ 16 ^ (b e + 1) :=
    (mem_primeBand16.mp (Fintype.mem_piFinset.mp hband e)).2.2
  have hrow := (mem_feasibleBins.mp hz).2 v
  change fiveBinSums z v ∈ fiveBinRows T (smallExponents P s) v at hrow
  obtain ⟨hrl, hru⟩ := Finset.mem_Icc.mp hrow
  have hzsum : ((∑ e ∈ I, b e : ℕ) : ℤ) = fiveBinSums z v := by
    rw [fiveBinSums_eq_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    exact Int.toNat_of_nonneg (fiveBin_nonneg hT hz e)
  have hrowl : Q - 6 ≤ Nat.log 16 d + ∑ e ∈ I, b e := by
    change 262144 * (T : ℤ) - 6 - (Nat.log 16 d : ℤ) ≤ fiveBinSums z v at hrl
    omega
  have hrowu : Nat.log 16 d + (∑ e ∈ I, b e) + 5 ≤ Q := by
    change fiveBinSums z v ≤ 262144 * (T : ℤ) - 5 - (Nat.log 16 d : ℤ) at hru
    omega
  have hsuc : (∑ e ∈ I, (b e + 1)) = (∑ e ∈ I, b e) + 4 := by
    rw [Finset.sum_add_distrib]
    simp [I, card_fiveIncidentEdges]
  change (16 : ℕ) ^ (Q - 6) ≤ d * (∏ e ∈ I, p e) ∧ d * (∏ e ∈ I, p e) ≤ 16 ^ Q
  constructor
  · calc
      (16 : ℕ) ^ (Q - 6) ≤ 16 ^ (Nat.log 16 d + ∑ e ∈ I, b e) :=
        Nat.pow_le_pow_right (by decide) hrowl
      _ = 16 ^ Nat.log 16 d * ∏ e ∈ I, 16 ^ b e := by
        rw [pow_add, Finset.prod_pow_eq_pow_sum]
      _ ≤ d * (∏ e ∈ I, p e) := Nat.mul_le_mul (Nat.pow_log_le_self _ hd.ne')
        (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun e _ => hlo e))
  · calc
      d * (∏ e ∈ I, p e) ≤ 16 ^ (Nat.log 16 d + 1) * ∏ e ∈ I, 16 ^ (b e + 1) :=
        Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) d).le
          (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun e _ => hhi e))
      _ = 16 ^ (Nat.log 16 d + (∑ e ∈ I, b e) + 5) := by
        rw [Finset.prod_pow_eq_pow_sum, hsuc, ← pow_add]
        congr 1
        omega
      _ ≤ 16 ^ Q := Nat.pow_le_pow_right (by decide) hrowu

private theorem splitVertexProduct_eq_small_of_eq_large {P : Finset ℕ}
    (s s' : P → Fin 11) {p p' : Fin 10 → ℕ} (hp : ∀ e, (p e).Prime) {v : Fin 5}
    (h : splitVertexProduct P s p v = splitVertexProduct P s' p' v)
    (he : ∀ e ∈ fiveIncidentEdges v, p e = p' e) :
    vertexSmallProduct P s (edgeLabelsAt v) = vertexSmallProduct P s' (edgeLabelsAt v) := by
  have hprod : largeVertexProduct p v = largeVertexProduct p' v := Finset.prod_congr rfl he
  simp only [splitVertexProduct, ← hprod] at h
  exact Nat.eq_of_mul_eq_mul_right (largeVertexProduct_pos hp v) h

private def smallCutoff (T : ℕ) : ℕ := T / 40

private abbrev SmallPrimes (T : ℕ) := Nat.primesBelow (16 ^ smallCutoff T)

private abbrev GoodSmall (T : ℕ) := ↥(goodSmallAssignments (smallCutoff T) T)

private def goodLarge (T : ℕ) (s : GoodSmall T) : Finset (Fin 10 → ℕ) :=
  primesForFamily (fiveBins T (smallExponents (SmallPrimes T) s.1))

private abbrev FiveSample (T : ℕ) := Σ s : GoodSmall T, ↥(goodLarge T s)

private def sampleVertex (T : ℕ) (a : FiveSample T) (v : Fin 5) : ℕ :=
  splitVertexProduct (SmallPrimes T) a.1.1 a.2.1 v

private noncomputable def sampleWeight (T : ℕ) (a : FiveSample T) : ℝ :=
  smallAssignmentWeight (SmallPrimes T) a.1.1 * largeAssignmentWeight a.2.1

private theorem sampleWeight_nonneg (T : ℕ) (a : FiveSample T) : 0 ≤ sampleWeight T a :=
  mul_nonneg (smallAssignmentWeight_nonneg _ _) (largeAssignmentWeight_nonneg _)

private theorem smallCutoff_le (T : ℕ) : smallCutoff T ≤ T := Nat.div_le_self _ _

private theorem respectsBinBox_of_sample {T : ℕ} (hT : 0 < T) (a : FiveSample T) :
    RespectsBinBox T a.2.1 := respectsBinBox_of_mem_primesForFamily hT a.2.2

private theorem sampleVertex_injective {T : ℕ} (hT : 0 < T) (a : FiveSample T) :
    Function.Injective (sampleVertex T a) :=
  splitVertexProduct_injective hT (smallCutoff_le T) a.1.1 (respectsBinBox_of_sample hT a)

private theorem sampleVertex_mem_Icc {T : ℕ} (hT : 0 < T) (a : FiveSample T) (v : Fin 5) :
    sampleVertex T a v ∈ Finset.Icc 1 (fiveScale T) := by
  obtain ⟨hl, hu⟩ := splitVertexProduct_bounds hT a.2.2 v
  exact Finset.mem_Icc.mpr ⟨(Nat.pow_pos (by decide : 0 < (16 : ℕ))).trans_le hl, hu⟩

private theorem isSquare_prod_sampleVertex (T : ℕ) (a : FiveSample T) :
    IsSquare (∏ v, sampleVertex T a v) :=
  isSquare_prod_splitVertexProduct _ a.1.1 a.2.1

private noncomputable def fiveMassLower (T : ℕ) : ℝ :=
  (((3 / 32 : ℝ) / 262144) ^ 10) / (T : ℝ) ^ 5

private theorem fiveMassLower_pos {T : ℕ} (hT : 0 < T) : 0 < fiveMassLower T := by
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  unfold fiveMassLower
  positivity

private theorem total_sampleWeight_ge {T : ℕ} (hT : 2 ≤ T) :
    fiveMassLower T / 2 ≤ ∑ a : FiveSample T, sampleWeight T a := by
  classical
  let l := fiveMassLower T
  have hl : 0 ≤ l := (fiveMassLower_pos (by omega)).le
  have hs := sum_weight_goodSmallAssignments_ge_half (smallCutoff T) T (by omega)
    (by unfold smallCutoff; omega)
  have hs' : (1 / 2 : ℝ) ≤ ∑ s : GoodSmall T, smallAssignmentWeight (SmallPrimes T) s.1 := by
    rw [← Finset.sum_subtype (goodSmallAssignments (smallCutoff T) T) (fun _ => Iff.rfl)]
    exact hs
  change l / 2 ≤ _
  rw [Fintype.sum_sigma]
  calc
    l / 2 = (1 / 2 : ℝ) * l := by ring
    _ ≤ (∑ s : GoodSmall T, smallAssignmentWeight (SmallPrimes T) s.1) * l :=
      mul_le_mul_of_nonneg_right hs' hl
    _ = ∑ s : GoodSmall T, smallAssignmentWeight (SmallPrimes T) s.1 * l := Finset.sum_mul ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      simp only [sampleWeight]
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (smallAssignmentWeight_nonneg _ _)
      rw [← Finset.sum_subtype (goodLarge T s) (fun _ => Iff.rfl) largeAssignmentWeight]
      exact goodLarge_mass_ge T hT _ (smallExponents_nonneg _ _) fun v =>
        (smallExponents_le s.2 v).trans (by omega)

private theorem sum_subtype_filter {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) :
    ∑ a ∈ (Finset.univ : Finset s).filter (fun a => p a.1), f a.1 =
      ∑ a ∈ s.filter p, f a := by
  simp only [Finset.sum_filter]
  exact (Finset.sum_subtype s (fun _ => Iff.rfl) (fun a => if p a then f a else 0)).symm

private noncomputable def edgeMassConstant : ℝ := (133 : ℝ)^2 * 32 * (16 : ℝ)^6

-- Conditioning on one vertex fixes both its small part and its four incident large primes.
-- Sum first over compatible large assignments and then over compatible small assignments.
private theorem sampleVertex_fiber_le {T : ℕ} (hT : 2 ≤ T) (hS : 0 < smallCutoff T)
    (v : Fin 5) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun a : FiveSample T => sampleVertex T a v = n), sampleWeight T a ≤
      8 * edgeMassConstant / ((n : ℝ) * Real.log ((16 : ℝ) ^ smallCutoff T) * (T : ℝ)^4) := by
  classical
  let P := SmallPrimes T
  let I := fiveIncidentEdges v
  let A := (Finset.univ : Finset (FiveSample T)).filter (fun a => sampleVertex T a v = n)
  change (∑ a ∈ A, sampleWeight T a) ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hA
    let q := a₀.2.1
    let d := vertexSmallProduct P a₀.1.1 (edgeLabelsAt v)
    let X : ℕ := 16 ^ smallCutoff T
    let L : ℝ := Real.log ((16 : ℝ) ^ smallCutoff T)
    let K : ℝ := edgeMassConstant / ((largeVertexProduct q v : ℝ) * (T : ℝ)^4)
    have h₀ : sampleVertex T a₀ v = n := (Finset.mem_filter.mp ha₀).2
    have hdn : d * largeVertexProduct q v = n := h₀
    have hnT : 0 < T := by omega
    have hq : RespectsBinBox T q := respectsBinBox_of_sample hnT a₀
    have hK : 0 ≤ K := by dsimp [K, edgeMassConstant]; positivity
    have hrecover (a : FiveSample T) (ha : sampleVertex T a v = n) :
        vertexSmallProduct P a.1.1 (edgeLabelsAt v) = d ∧ ∀ e ∈ I, a.2.1 e = q e := by
      have he := recover_incidentPrimes hnT (smallCutoff_le T) a.1.1 a₀.1.1
        (respectsBinBox_of_sample hnT a) hq (ha.trans h₀.symm)
      exact ⟨splitVertexProduct_eq_small_of_eq_large _ _ (respectsBinBox_of_sample hnT a).prime
        (ha.trans h₀.symm) he, he⟩
    have hl (s : GoodSmall T) :
        ∑ p ∈ (Finset.univ : Finset ↥(goodLarge T s)).filter (fun p => ∀ e ∈ I, p.1 e = q e),
          largeAssignmentWeight p.1 ≤ K := by
      calc
        _ = ∑ p ∈ (goodLarge T s).filter (fun p => ∀ e ∈ I, p e = q e),
            largeAssignmentWeight p := sum_subtype_filter (goodLarge T s)
              (fun p => ∀ e ∈ I, p e = q e) largeAssignmentWeight
        _ ≤ K := goodLarge_fixed_mass_le T hT (smallExponents P s.1) v q
    have hcond (s : GoodSmall T) :
        ∑ p : ↥(goodLarge T s), (if sampleVertex T ⟨s, p⟩ v = n then sampleWeight T ⟨s, p⟩ else 0)
          ≤ if vertexSmallProduct P s.1 (edgeLabelsAt v) = d then smallAssignmentWeight P s.1 * K
            else 0 := by
      by_cases hs : vertexSmallProduct P s.1 (edgeLabelsAt v) = d
      · rw [ite_eq_left hs]
        calc
          _ ≤ ∑ p : ↥(goodLarge T s), if ∀ e ∈ I, p.1 e = q e then sampleWeight T ⟨s, p⟩
              else 0 := by
            apply Finset.sum_le_sum
            intro p _
            by_cases hp : sampleVertex T ⟨s, p⟩ v = n
            · rw [ite_eq_left hp, ite_eq_left (hrecover ⟨s, p⟩ hp).2]
            · rw [ite_eq_right hp]
              split
              · exact sampleWeight_nonneg T _
              · exact le_rfl
          _ = smallAssignmentWeight P s.1 *
              ∑ p ∈ (Finset.univ : Finset ↥(goodLarge T s)).filter
                (fun p => ∀ e ∈ I, p.1 e = q e), largeAssignmentWeight p.1 := by
            rw [Finset.mul_sum, Finset.sum_filter]
            rfl
          _ ≤ _ := mul_le_mul_of_nonneg_left (hl s) (smallAssignmentWeight_nonneg _ _)
      · rw [ite_eq_right hs]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro p _
        rw [ite_eq_right (fun hp => hs (hrecover ⟨s, p⟩ hp).1)]
    have hmain :
        (∑ a ∈ A, sampleWeight T a) ≤
          (∑ s ∈ (goodSmallAssignments (smallCutoff T) T).filter
            (fun s => vertexSmallProduct P s (edgeLabelsAt v) = d),
              smallAssignmentWeight P s) * K := by
      unfold A
      rw [Finset.sum_filter, Fintype.sum_sigma]
      calc
        _ ≤ ∑ s : GoodSmall T,
            if vertexSmallProduct P s.1 (edgeLabelsAt v) = d then smallAssignmentWeight P s.1 * K
              else 0 := Finset.sum_le_sum fun s _ => hcond s
        _ = _ := by
          rw [Finset.sum_mul, Finset.sum_filter]
          exact (Finset.sum_subtype (goodSmallAssignments (smallCutoff T) T) (fun _ => Iff.rfl)
            (fun s => if vertexSmallProduct P s (edgeLabelsAt v) = d then
              smallAssignmentWeight P s * K else 0)).symm
    have hX : 1 < X := one_lt_pow₀ (by decide) hS.ne'
    have hPL : Real.log (X : ℝ) = L := by simp [X, L, Nat.cast_pow]
    have hsmall : (∑ s ∈ (goodSmallAssignments (smallCutoff T) T).filter
        (fun s => vertexSmallProduct P s (edgeLabelsAt v) = d), smallAssignmentWeight P s) ≤
        8 / ((d : ℝ) * L) := by
      rw [← hPL]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
        (Finset.subset_univ _)) (fun s _ _ => smallAssignmentWeight_nonneg P s)).trans ?_
      exact sum_smallVertexWeight_le X hX d (zero_notMem_edgeLabelsAt v) (card_edgeLabelsAt v)
    calc
      _ ≤ (8 / ((d : ℝ) * L)) * K := hmain.trans (mul_le_mul_of_nonneg_right hsmall hK)
      _ = _ := by
        have cl : ((d * largeVertexProduct q v : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdn
        rw [Nat.cast_mul] at cl
        change 8 / ((d : ℝ) * L) *
          (edgeMassConstant / ((largeVertexProduct q v : ℝ) * (T : ℝ)^4)) =
            8 * edgeMassConstant / ((n : ℝ) * L * (T : ℝ)^4)
        rw [← cl, div_mul_div_comm]
        congr 1
        ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    have hlog : 0 ≤ Real.log ((16 : ℝ) ^ smallCutoff T) :=
      Real.log_nonneg (one_le_pow₀ (by norm_num))
    unfold edgeMassConstant
    positivity

private noncomputable def fiveFiberConstant : ℝ :=
  8 * edgeMassConstant * (20 * (16 : ℝ)^6) / Real.log 2

private theorem uniform_sampleVertex_fiber_le {T : ℕ} (hT : 80 ≤ T) (v : Fin 5) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun a : FiveSample T => sampleVertex T a v = n), sampleWeight T a ≤
      fiveFiberConstant / ((fiveScale T : ℝ) * (T : ℝ)^5) := by
  classical
  let A := (Finset.univ : Finset (FiveSample T)).filter (fun a => sampleVertex T a v = n)
  change (∑ a ∈ A, sampleWeight T a) ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    have heq : sampleVertex T a v = n := (Finset.mem_filter.mp ha).2
    have hT₀ : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hS : 0 < smallCutoff T := by unfold smallCutoff; omega
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL : 0 < Real.log ((16 : ℝ) ^ smallCutoff T) := by
      rw [log_pow16]
      have hS' : (0 : ℝ) < smallCutoff T := by exact_mod_cast hS
      positivity
    have hn : 0 < n := heq ▸ (Finset.mem_Icc.mp (sampleVertex_mem_Icc (by omega) a v)).1
    have hbase := (splitVertexProduct_bounds (by omega : 0 < T) a.2.2 v).1
    have hpow : (16 : ℕ) ^ (262144 * T - 6) ≤ n := hbase.trans_eq heq
    have hN : fiveScale T ≤ 16 ^ 6 * n := by
      unfold fiveScale
      calc
        (16 : ℕ) ^ (262144 * T) = 16 ^ (6 + (262144 * T - 6)) := by congr 1; omega
        _ = 16 ^ 6 * 16 ^ (262144 * T - 6) := by rw [pow_add]
        _ ≤ 16 ^ 6 * n := Nat.mul_le_mul_left _ hpow
    have hNc : (fiveScale T : ℝ) ≤ (16 : ℝ)^6 * n := by exact_mod_cast hN
    have hN' : 0 < (fiveScale T : ℝ) := by
      exact_mod_cast (show 0 < fiveScale T from Nat.pow_pos (by decide))
    have hS2 : T ≤ 80 * smallCutoff T := by unfold smallCutoff; omega
    have hSc : (T : ℝ) ≤ 80 * (smallCutoff T : ℝ) := by exact_mod_cast hS2
    have hLog : (T : ℝ) / 20 * Real.log 2 ≤ Real.log ((16 : ℝ) ^ smallCutoff T) := by
      rw [log_pow16]
      apply mul_le_mul_of_nonneg_right _ h₂.le
      linarith only [hSc]
    let denom := (fiveScale T : ℝ) * (T : ℝ)^5 / (20 * (16 : ℝ)^6) * Real.log 2
    have hdenom : denom ≤ (n : ℝ) * Real.log ((16 : ℝ) ^ smallCutoff T) * (T : ℝ)^4 := by
      dsimp only [denom]
      calc
        _ = ((fiveScale T : ℝ) / (16 : ℝ)^6) * ((T : ℝ) / 20 * Real.log 2) * (T : ℝ)^4 := by
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul ((div_le_iff₀ (by positivity)).mpr (by linarith only [hNc]))
            hLog (by positivity) (by positivity)
    calc
      _ ≤ 8 * edgeMassConstant / ((n : ℝ) * Real.log ((16 : ℝ) ^ smallCutoff T) * (T : ℝ)^4) :=
        sampleVertex_fiber_le (by omega) hS v n
      _ ≤ 8 * edgeMassConstant / denom :=
        div_le_div_of_nonneg_left (by unfold edgeMassConstant; positivity) (by positivity) hdenom
      _ = _ := by
        unfold fiveFiberConstant
        dsimp only [denom]
        field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.sum_empty]
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold fiveFiberConstant edgeMassConstant
    positivity

private noncomputable def sampleDensityConstant : ℝ :=
  fiveFiberConstant / ((((3 / 32 : ℝ) / 262144) ^ 10) / 2)

private theorem sampleDensityConstant_pos : 0 < sampleDensityConstant := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold sampleDensityConstant fiveFiberConstant edgeMassConstant
  positivity

private theorem fiveScale_deficit {T : ℕ} (hT : 80 ≤ T) :
    (maxSquareProductFree 5 (fiveScale T) : ℝ) ≤
      (1 - (5 * sampleDensityConstant)⁻¹) * (fiveScale T : ℝ) := by
  have hm : 0 < fiveMassLower T / 2 := div_pos (fiveMassLower_pos (by omega)) (by norm_num)
  have hscale : 0 < fiveScale T := by
    unfold fiveScale
    positivity
  refine maxSquareProductFree_weighted_deficit hscale (sampleVertex T)
    (sampleVertex_injective (by omega)) (sampleVertex_mem_Icc (by omega))
    (isSquare_prod_sampleVertex T) (sampleWeight T) (sampleWeight_nonneg T)
    hm sampleDensityConstant_pos (total_sampleWeight_ge (by omega)) ?_
  intro v n _
  refine (uniform_sampleVertex_fiber_le hT v n).trans_eq ?_
  have hT' : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hN : 0 < (fiveScale T : ℝ) := by exact_mod_cast hscale
  unfold sampleDensityConstant fiveMassLower
  field_simp

private theorem frequently_fiveProductFree_densityDeficit :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ N : ℕ in atTop,
      (maxSquareProductFree 5 N : ℝ) ≤ (1 - c) * (N : ℝ) := by
  refine ⟨(5 * sampleDensityConstant)⁻¹, by have := sampleDensityConstant_pos; positivity, ?_⟩
  apply frequently_atTop.mpr
  intro n
  let T := max 80 n
  have hT : 80 ≤ T := le_max_left _ _
  refine ⟨fiveScale T, ?_, fiveScale_deficit hT⟩
  calc
    n ≤ T := le_max_right _ _
    _ ≤ 262144 * T := by omega
    _ ≤ fiveScale T := (Nat.lt_pow_self (by decide : 1 < (16 : ℕ))).le

/--
Resolved false: `F_5(N)` is not asymptotic to `N`. Tao proved (Theorem 1.2) that for every `k ≥ 4`
there is `c_k > 0` with `F_k(N) ≤ (1 - c_k + o(1)) N`; its case `k = 5` refutes the first question.
erdosproblems.com/121 lists the problem as disproved.
Source: T. F. Bloom, Erdős Problems, Problem #121, https://www.erdosproblems.com/121 (status
DISPROVED (LEAN)); resolution: T. Tao, On product representations of squares, arXiv:2405.11610
(2024); published in Acta Math. Hungar. 175 (2025), 142-157, doi 10.1007/s10474-025-01505-7,
Theorem 1.2: for every k ≥ 4 there is c_k > 0 with F_k(N) ≤ (1 - c_k + o(1)) N
(erdosproblems.com/121); formal proof plby/lean-proofs src/latest/ErdosProblems/Erdos121.lean,
https://arxiv.org/abs/2405.11610.
-/
public theorem fiveProductFreeAlmostFull_refuted : ¬ fiveProductFreeAlmostFull :=
  not_fiveProductFreeAlmostFull_of_densityDeficit frequently_fiveProductFree_densityDeficit

/-- **The size-five specialization.** If asymptotic fullness holds for every odd size
`2k + 1` with `k ≥ 2`, then it holds for size `5`, the case `k = 2`. -/
public theorem oddProductFreeAlmostFull.five (h : oddProductFreeAlmostFull) :
    fiveProductFreeAlmostFull :=
  h 2 le_rfl

/-- `F_{2k+1}(N) ∼ N` fails for some `k ≥ 2`, already for `k = 2`, the size `5`.
Tao's Theorem 1.2 gives `c_5 > 0` with `F_5(N) ≤ (1 - c_5 + o(1)) N`, so `F_5(N)` is not
asymptotic to `N`.

Source: T. F. Bloom, Erdős Problems, Problem #121, https://www.erdosproblems.com/121;
Terence Tao, *On product representations of squares*, Acta Mathematica Hungarica 175 (2025),
142–157, Theorem 1.2 (p. 145, at size 5), doi 10.1007/s10474-025-01505-7,
https://arxiv.org/abs/2405.11610. See also the formal proof in plby/lean-proofs,
`src/latest/ErdosProblems/Erdos121.lean`. -/
public theorem oddProductFreeAlmostFull_refuted : ¬ oddProductFreeAlmostFull :=
  fun h => fiveProductFreeAlmostFull_refuted h.five

-- The number of omitted elements cannot decrease when the ambient interval grows.
private theorem deficit_mono {r M N : ℕ} (hr : 0 < r) (hMN : M ≤ N) :
    M + maxSquareProductFree r N ≤ N + maxSquareProductFree r M := by
  obtain ⟨A, hA, hf, hsize⟩ := (maxSquareProductFree_attained r N hr).1
  let I := Finset.Icc 1 M
  have hi : (A ∩ I).card ≤ maxSquareProductFree r M :=
    (maxSquareProductFree_attained r M hr).2 ⟨A ∩ I, Finset.inter_subset_right,
      fun S hS => hf S (hS.trans Finset.inter_subset_left), rfl⟩
  have ho : A \ I ⊆ Finset.Ioc M N := by
    intro a ha
    obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA ha)
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge fun h => hnot (Finset.mem_Icc.mpr ⟨hlo, h⟩), hhi⟩
  have he := Finset.card_le_card ho
  rw [Nat.card_Ioc] at he
  have hsplit := Finset.card_sdiff_add_card_inter A I
  omega

-- Consecutive five-factor scales have a fixed ratio. Use the smaller scale's
-- omitted elements at every intermediate N, losing only that constant ratio.
private theorem eventual_five_deficit : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (maxSquareProductFree 5 N : ℝ) ≤ (1 - c) * N := by
  let b : ℕ := 16 ^ 262144
  have hb : 1 < b := one_lt_pow₀ (by decide : 1 < (16 : ℕ)) (by decide)
  let a := (5 * sampleDensityConstant)⁻¹
  have ha : 0 < a := by dsimp [a]; have := sampleDensityConstant_pos; positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_one.trans hb)
  refine ⟨a / b, div_pos ha hbR, ?_⟩
  filter_upwards [eventually_ge_atTop (b ^ 80)] with N hN
  let T := Nat.log b N
  have hT : 80 ≤ T := Nat.le_log_of_pow_le hb hN
  have hpos : 0 < N := (pow_pos (Nat.zero_lt_one.trans hb) 80).trans_le hN
  have hM : fiveScale T = b ^ T := by unfold fiveScale b; rw [pow_mul]
  have hlo : fiveScale T ≤ N := hM ▸ Nat.pow_log_le_self b hpos.ne'
  have hhi : N ≤ fiveScale T * b := by
    rw [hM, ← pow_succ]; exact (Nat.lt_pow_succ_log_self hb N).le
  have hbound := fiveScale_deficit hT
  change (maxSquareProductFree 5 (fiveScale T) : ℝ) ≤ (1 - a) * fiveScale T at hbound
  have hmon : (fiveScale T : ℝ) + maxSquareProductFree 5 N ≤
      N + (maxSquareProductFree 5 (fiveScale T) : ℝ) := by
    exact_mod_cast deficit_mono (r := 5) (by decide) hlo
  have hratio : (N : ℝ) / b ≤ fiveScale T := (div_le_iff₀ hbR).2 (by exact_mod_cast hhi)
  have hmul := mul_le_mul_of_nonneg_left hratio ha.le
  calc
    (maxSquareProductFree 5 N : ℝ) ≤ N - a * fiveScale T := by linarith [hmon, hbound]
    _ ≤ N - a * (N / (b : ℝ)) := by linarith
    _ = (1 - a / b) * N := by ring

-- If no pair x, 4x survives, each starting point up to N/4 charges one of
-- two copies of the complement. A surviving pair has square product (2x)².
private theorem pair_or_deficit {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    (∃ x : ℕ, 0 < x ∧ x ∈ A ∧ 4 * x ∈ A) ∨ N / 4 ≤ 2 * (N - A.card) := by
  classical
  by_cases hp : ∃ x : ℕ, 0 < x ∧ x ∈ A ∧ 4 * x ∈ A
  · exact Or.inl hp
  right
  let I := Finset.Icc 1 (N / 4)
  let C := Finset.Icc 1 N \ A
  have hC : C.card = N - A.card := by simp [C, Finset.card_sdiff_of_subset hA, Nat.card_Icc]
  have hmiss : I \ A ⊆ C := by
    intro x hx
    obtain ⟨hi, ha⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, ha⟩
  have hit : (I ∩ A).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => 4 * x)
    · intro x hx
      obtain ⟨hi, ha⟩ := Finset.mem_inter.mp hx
      obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hi
      change 4 * x ∈ C
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        fun ha4 => hp ⟨x, hx1, ha, ha4⟩⟩
    · intro x _ y _ h; change 4 * x = 4 * y at h; omega
  have hsum := Finset.card_sdiff_add_card_inter I A
  have hmissCard := Finset.card_le_card hmiss
  have hI : I.card = N / 4 := by simp [I, Nat.card_Icc]
  omega

-- Remove one square-product pair. An r-element obstruction among the remaining
-- elements would extend to an (r+2)-element obstruction in the original set.
private theorem card_le_of_pair {r N x : ℕ} (hr : 0 < r) (hx : 0 < x)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hxA : x ∈ A) (hyA : 4 * x ∈ A)
    (hf : ∀ S ⊆ A, S.card = r + 2 → ¬ IsSquare (∏ n ∈ S, n)) :
    A.card ≤ maxSquareProductFree r N + 2 := by
  let B := A \ {x, 4 * x}
  have hsub : B ⊆ A := Finset.sdiff_subset
  have hB : B.card ≤ maxSquareProductFree r N := by
    apply (maxSquareProductFree_attained r N hr).2
    refine ⟨B, hsub.trans hA, ?_, rfl⟩
    intro S hS hc hs
    have hxS : x ∉ S := fun h => (Finset.mem_sdiff.mp (hS h)).2 (by simp)
    have hyS : 4 * x ∉ S := fun h => (Finset.mem_sdiff.mp (hS h)).2 (by simp)
    have hxy : x ≠ 4 * x := by omega
    have hxI : x ∉ insert (4 * x) S := by simp [hxy, hxS]
    apply hf (insert x (insert (4 * x) S))
    · exact Finset.insert_subset hxA (Finset.insert_subset hyA (hS.trans hsub))
    · rw [Finset.card_insert_of_notMem hxI, Finset.card_insert_of_notMem hyS, hc]
    · obtain ⟨z, hz⟩ := hs
      refine ⟨2 * x * z, ?_⟩
      rw [Finset.prod_insert hxI, Finset.prod_insert hyS, hz]; ring
  have hpair : ({x, 4 * x} : Finset ℕ).card = 2 := by simp [show x ≠ 4 * x by omega]
  have hcount : A.card ≤ B.card + ({x, 4 * x} : Finset ℕ).card :=
    Finset.card_le_card_sdiff_add_card
  omega

private theorem eventual_deficit_add_two {r : ℕ} (hr : 0 < r)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (maxSquareProductFree r N : ℝ) ≤ (1 - c) * N) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (maxSquareProductFree (r + 2) N : ℝ) ≤ (1 - c) * N := by
  obtain ⟨c, hc, hN⟩ := h
  let e := min (c / 2) (1 / 16)
  have he : 0 < e := lt_min (half_pos hc) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (4 / c)
  refine ⟨e, he, ?_⟩
  filter_upwards [hN, eventually_ge_atTop M, eventually_ge_atTop 6] with N hN hMN h6
  obtain ⟨A, hA, hf, hsize⟩ := (maxSquareProductFree_attained (r + 2) N (by omega)).1
  rw [← hsize]
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases pair_or_deficit A hA with ⟨x, hx, hxA, hyA⟩ | hmiss
  · have hcap : (A.card : ℝ) ≤ maxSquareProductFree r N + (2 : ℝ) := by
      exact_mod_cast card_le_of_pair hr hx hA hxA hyA hf
    have h4 : 4 ≤ (N : ℝ) * c := (div_le_iff₀ hc).mp (hM.trans (by exact_mod_cast hMN))
    have hsmall := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (1 / 16 : ℝ)) hNR
    dsimp only [e]
    linarith [hcap, hsmall, h4, hN]
  · have hle : A.card ≤ N := (Finset.card_le_card hA).trans (by simp [Nat.card_Icc])
    have hnat : 16 * A.card ≤ 15 * N := by omega
    have hreal : 16 * (A.card : ℝ) ≤ 15 * (N : ℝ) := by exact_mod_cast hnat
    have hsmall := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (1 / 16 : ℝ)) hNR
    dsimp only [e]
    linarith

/--
Resolved true: for each odd size `r = 2k + 1 ≥ 5`, some `c > 0` satisfies
`F_r(N) ≤ (1 - c) N` for all sufficiently large `N` on `{1, …, N}`. Thus asymptotic fullness
fails for each such `r`; the case `r = 5` alone refutes both stated fullness claims.

Source: Terence Tao, *On product representations of squares*, Theorem 1.2,
<https://arxiv.org/abs/2405.11610> (Acta Math. Hungar. 175 (2025), 142–157,
doi:10.1007/s10474-025-01505-7). The paper proves the bound for every size `r ≥ 4`, even or
odd. For an odd size, take half the paper's positive constant to absorb the `o(1)` term.
See also T. F. Bloom, *Erdős Problems*, <https://www.erdosproblems.com/121>.

A separate Lean proof, `Erdos121.erdos_121` in `plby/lean-proofs`
(`src/latest/ErdosProblems/Erdos121.lean`), covers every fixed size `r ≥ 4`.
Here the odd-size result is derived from this module's five-factor construction.
-/
public theorem oddProductFreeBoundedAwayFromFull_holds : oddProductFreeBoundedAwayFromFull := by
  intro k hk
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 + s := ⟨k - 2, by omega⟩
  induction s with
  | zero => exact eventual_five_deficit
  | succ s ih =>
    rw [show 2 * (2 + (s + 1)) + 1 = (2 * (2 + s) + 1) + 2 by omega]
    exact eventual_deficit_add_two (by omega) (ih (by omega))

end MathlibExt.NumberTheory.SquareProductFreeDensityErdosProblem121Wanted
