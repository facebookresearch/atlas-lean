/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Random variables with all moments, and families that are small in all moments

* `AllMoments X P`: `X` has finite absolute moments of every order.
* `MomentO X δ P`: the family `X i` is `O(δ i)` in every even moment, uniformly in `i`, that is
  `E (X i)^(2j) ≤ C_j (δ i)^(2j)` with `C_j` independent of `i`. Such families are closed under
  domination, sums, products (for positive `δ`) and, on a probability space, finite sums, so error
  terms can be estimated factor by factor with constants that do not depend on the step size or on
  the solution.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Random variables with all moments -/

/-- `X` is almost everywhere strongly measurable and has finite absolute moments of every order. -/
structure AllMoments (X : Ω → ℝ) (P : Measure Ω) : Prop where
  meas : AEStronglyMeasurable X P
  int : ∀ k : ℕ, Integrable (fun ω ↦ |X ω| ^ k) P

namespace AllMoments

variable {X Y : Ω → ℝ}

theorem of_abs_le (hY : AllMoments Y P) (hX : AEStronglyMeasurable X P)
    (h : ∀ᵐ ω ∂P, |X ω| ≤ |Y ω|) : AllMoments X P := by
  refine ⟨hX, fun k ↦ (hY.int k).mono' (hX.norm.pow k) ?_⟩
  filter_upwards [h] with ω hω
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) hω k

theorem mul (hX : AllMoments X P) (hY : AllMoments Y P) :
    AllMoments (fun ω ↦ X ω * Y ω) P := by
  refine ⟨hX.meas.mul hY.meas, fun k ↦ ((hX.int (2 * k)).add (hY.int (2 * k))).mono'
    ((hX.meas.mul hY.meas).norm.pow k) (Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), abs_mul, mul_pow, Pi.add_apply]
  have e1 : |X ω| ^ (2 * k) = (|X ω| ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  have e2 : |Y ω| ^ (2 * k) = (|Y ω| ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [e1, e2]
  have h1 : 0 ≤ |X ω| ^ k := by positivity
  have h2 : 0 ≤ |Y ω| ^ k := by positivity
  nlinarith [sq_nonneg (|X ω| ^ k - |Y ω| ^ k)]

theorem add (hX : AllMoments X P) (hY : AllMoments Y P) :
    AllMoments (fun ω ↦ X ω + Y ω) P := by
  refine ⟨hX.meas.add hY.meas, fun k ↦ (((hX.int k).add (hY.int k)).const_mul (2 ^ (k - 1))).mono'
    ((hX.meas.add hY.meas).norm.pow k) (Eventually.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) k)

theorem const [IsFiniteMeasure P] (a : ℝ) : AllMoments (fun _ : Ω ↦ a) P :=
  ⟨aestronglyMeasurable_const, fun _ ↦ integrable_const _⟩

theorem const_mul (hX : AllMoments X P) (a : ℝ) : AllMoments (fun ω ↦ a * X ω) P := by
  refine ⟨hX.meas.const_mul a, fun k ↦ ((hX.int k).const_mul (|a| ^ k)).congr
    (Eventually.of_forall fun ω ↦ ?_)⟩
  simp only [abs_mul, mul_pow]

theorem pow (hX : AllMoments X P) (j : ℕ) : AllMoments (fun ω ↦ X ω ^ j) P := by
  refine ⟨hX.meas.pow j, fun k ↦ (hX.int (j * k)).congr (Eventually.of_forall fun ω ↦ ?_)⟩
  simp only [abs_pow, pow_mul]

theorem sum [IsFiniteMeasure P] {ι : Type*} {s : Finset ι} {Z : ι → Ω → ℝ}
    (hZ : ∀ i ∈ s, AllMoments (Z i) P) : AllMoments (fun ω ↦ ∑ i ∈ s, Z i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (P := P) (0 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hZ i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hZ j (Finset.mem_insert_of_mem hj))

theorem integrable_pow (hX : AllMoments X P) (k : ℕ) : Integrable (fun ω ↦ X ω ^ k) P := by
  refine (hX.int k).mono' (hX.meas.pow k) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

theorem integrable (hX : AllMoments X P) : Integrable X P := by
  simpa using hX.integrable_pow 1

end AllMoments

/-- If all exponential moments of `U` are finite, every `e^{l U}` has all moments. -/
theorem allMoments_exp {U : Ω → ℝ} (hU : ∀ l : ℝ, Integrable (fun ω ↦ Real.exp (l * U ω)) P)
    (l : ℝ) : AllMoments (fun ω ↦ Real.exp (l * U ω)) P := by
  refine ⟨(hU l).aestronglyMeasurable, fun k ↦ (hU (k * l)).congr
    (Eventually.of_forall fun ω ↦ ?_)⟩
  simp only [Real.abs_exp]
  rw [← Real.exp_nat_mul, mul_assoc]

/-! ### Families that are small in all moments -/

/-- `X i = O(δ i)` in every even moment, uniformly in `i`: every `X i` is almost everywhere strongly
measurable, and for every `j` there is `C ≥ 0` such that, for all `i`, `(X i)^(2j)` is integrable
with `E (X i)^(2j) ≤ C (δ i)^(2j)`. -/
structure MomentO {ι : Type*} (X : ι → Ω → ℝ) (δ : ι → ℝ) (P : Measure Ω) : Prop where
  meas : ∀ i, AEStronglyMeasurable (X i) P
  bound : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun ω ↦ X i ω ^ (2 * j)) P ∧
    ∫ ω, X i ω ^ (2 * j) ∂P ≤ C * δ i ^ (2 * j)

namespace MomentO

variable {ι κ : Type*} {X Y : ι → Ω → ℝ} {δ ε : ι → ℝ}

theorem of_abs_le (hY : MomentO Y δ P) (hX : ∀ i, AEStronglyMeasurable (X i) P)
    (h : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ |Y i ω|) : MomentO X δ P := by
  refine ⟨hX, fun j ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hY.bound j
  refine ⟨C, hC, fun i ↦ ?_⟩
  have hle : ∀ᵐ ω ∂P, X i ω ^ (2 * j) ≤ Y i ω ^ (2 * j) := by
    filter_upwards [h i] with ω hω
    rw [← (even_two_mul j).pow_abs, ← (even_two_mul j).pow_abs (Y i ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have hint : Integrable (fun ω ↦ X i ω ^ (2 * j)) P := by
    refine (hb i).1.mono' ((hX i).pow _) ?_
    filter_upwards [hle] with ω hω
    rwa [Real.norm_of_nonneg ((even_two_mul j).pow_nonneg _)]
  exact ⟨hint, (integral_mono_ae hint (hb i).1 hle).trans (hb i).2⟩

theorem reindex (hX : MomentO X δ P) (f : κ → ι) :
    MomentO (fun k ↦ X (f k)) (fun k ↦ δ (f k)) P :=
  ⟨fun k ↦ hX.meas (f k), fun j ↦ by
    obtain ⟨C, hC, hb⟩ := hX.bound j
    exact ⟨C, hC, fun k ↦ hb (f k)⟩⟩

theorem mono (hX : MomentO X δ P) (h0 : ∀ i, 0 ≤ δ i) {a : ℝ} (h : ∀ i, δ i ≤ a * ε i) :
    MomentO X ε P := by
  refine ⟨hX.meas, fun j ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hX.bound j
  refine ⟨C * a ^ (2 * j), mul_nonneg hC ((even_two_mul j).pow_nonneg a), fun i ↦
    ⟨(hb i).1, (hb i).2.trans ?_⟩⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (h i) _) hC

theorem of_deterministic [IsProbabilityMeasure P] (δ : ι → ℝ) :
    MomentO (fun i (_ : Ω) ↦ δ i) δ P :=
  ⟨fun _ ↦ aestronglyMeasurable_const, fun j ↦ ⟨1, zero_le_one, fun i ↦
    ⟨integrable_const _, by simp⟩⟩⟩

theorem const_mul (hX : MomentO X δ P) (a : ℝ) : MomentO (fun i ω ↦ a * X i ω) δ P := by
  refine ⟨fun i ↦ (hX.meas i).const_mul a, fun j ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hX.bound j
  refine ⟨a ^ (2 * j) * C, mul_nonneg ((even_two_mul j).pow_nonneg a) hC, fun i ↦ ?_⟩
  simp only [mul_pow]
  refine ⟨(hb i).1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i).2 ((even_two_mul j).pow_nonneg a)

theorem add (hX : MomentO X δ P) (hY : MomentO Y δ P) :
    MomentO (fun i ω ↦ X i ω + Y i ω) δ P := by
  refine ⟨fun i ↦ (hX.meas i).add (hY.meas i), fun j ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hX.bound j
  obtain ⟨C₂, hC₂, h₂⟩ := hY.bound j
  refine ⟨2 ^ (2 * j - 1) * (C₁ + C₂), by positivity, fun i ↦ ?_⟩
  have hle (ω : Ω) : (X i ω + Y i ω) ^ (2 * j) ≤
      2 ^ (2 * j - 1) * (X i ω ^ (2 * j) + Y i ω ^ (2 * j)) := by
    rw [← (even_two_mul j).pow_abs, ← (even_two_mul j).pow_abs (X i ω),
      ← (even_two_mul j).pow_abs (Y i ω)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) _).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) _)
  have hR : Integrable (fun ω ↦ 2 ^ (2 * j - 1) * (X i ω ^ (2 * j) + Y i ω ^ (2 * j))) P :=
    ((h₁ i).1.add (h₂ i).1).const_mul _
  have hint : Integrable (fun ω ↦ (X i ω + Y i ω) ^ (2 * j)) P := by
    refine hR.mono' (((hX.meas i).add (hY.meas i)).pow _) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ((even_two_mul j).pow_nonneg _)]
    exact hle ω
  refine ⟨hint, (integral_mono hint hR hle).trans ?_⟩
  rw [integral_const_mul, integral_add (h₁ i).1 (h₂ i).1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul]
  exact add_le_add (h₁ i).2 (h₂ i).2

theorem mul (hX : MomentO X δ P) (hY : MomentO Y ε P) (hδ : ∀ i, 0 < δ i)
    (hε : ∀ i, 0 < ε i) : MomentO (fun i ω ↦ X i ω * Y i ω) (fun i ↦ δ i * ε i) P := by
  refine ⟨fun i ↦ (hX.meas i).mul (hY.meas i), fun j ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hX.bound (2 * j)
  obtain ⟨C₂, hC₂, h₂⟩ := hY.bound (2 * j)
  refine ⟨(C₁ + C₂) / 2, by positivity, fun i ↦ ?_⟩
  have hD0 : 0 < δ i ^ (2 * j) := pow_pos (hδ i) _
  have hE0 : 0 < ε i ^ (2 * j) := pow_pos (hε i) _
  have hd : δ i ^ (2 * (2 * j)) = (δ i ^ (2 * j)) ^ 2 := pow_mul' _ _ _
  have he : ε i ^ (2 * (2 * j)) = (ε i ^ (2 * j)) ^ 2 := pow_mul' _ _ _
  have h₁i := h₁ i
  have h₂i := h₂ i
  rw [hd] at h₁i
  rw [he] at h₂i
  set D := δ i ^ (2 * j)
  set E := ε i ^ (2 * j)
  have hle (ω : Ω) : (X i ω * Y i ω) ^ (2 * j) ≤
      E / (2 * D) * X i ω ^ (2 * (2 * j)) + D / (2 * E) * Y i ω ^ (2 * (2 * j)) := by
    rw [mul_pow, pow_mul' (X i ω) 2 (2 * j), pow_mul' (Y i ω) 2 (2 * j)]
    set s := X i ω ^ (2 * j)
    set t := Y i ω ^ (2 * j)
    have h : E / (2 * D) * s ^ 2 + D / (2 * E) * t ^ 2 - s * t =
        (E * s - D * t) ^ 2 / (2 * D * E) := by
      field_simp
      ring
    have h' : 0 ≤ (E * s - D * t) ^ 2 / (2 * D * E) := by positivity
    linarith
  have hR : Integrable (fun ω ↦ E / (2 * D) * X i ω ^ (2 * (2 * j)) +
      D / (2 * E) * Y i ω ^ (2 * (2 * j))) P := (h₁i.1.const_mul _).add (h₂i.1.const_mul _)
  have hint : Integrable (fun ω ↦ (X i ω * Y i ω) ^ (2 * j)) P := by
    refine hR.mono' (((hX.meas i).mul (hY.meas i)).pow _) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ((even_two_mul j).pow_nonneg _)]
    exact hle ω
  refine ⟨hint, (integral_mono hint hR hle).trans ?_⟩
  rw [integral_add (h₁i.1.const_mul _) (h₂i.1.const_mul _), integral_const_mul,
    integral_const_mul, mul_pow]
  calc E / (2 * D) * ∫ ω, X i ω ^ (2 * (2 * j)) ∂P + D / (2 * E) * ∫ ω, Y i ω ^ (2 * (2 * j)) ∂P
      ≤ E / (2 * D) * (C₁ * D ^ 2) + D / (2 * E) * (C₂ * E ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁i.2 (by positivity))
          (mul_le_mul_of_nonneg_left h₂i.2 (by positivity))
    _ = (C₁ + C₂) / 2 * (D * E) := by
        field_simp

theorem sq (hX : MomentO X δ P) (hδ : ∀ i, 0 < δ i) :
    MomentO (fun i ω ↦ X i ω ^ 2) (fun i ↦ δ i ^ 2) P := by
  simpa only [_root_.sq] using hX.mul hX hδ hδ

/-- On a probability space, if `X (i, n) = O(δ i)` uniformly in `i` and `n`, then
`∑_{n < N i} X (i, n) = O(N i δ i)`. -/
theorem sum [IsProbabilityMeasure P] {X : ι × ℕ → Ω → ℝ} {δ : ι → ℝ}
    (hX : MomentO X (fun x ↦ δ x.1) P) (N : ι → ℕ) :
    MomentO (fun i ω ↦ ∑ n ∈ Finset.range (N i), X (i, n) ω) (fun i ↦ N i * δ i) P := by
  have hm (i : ι) : AEStronglyMeasurable (fun ω ↦ ∑ n ∈ Finset.range (N i), X (i, n) ω) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hX.meas (i, n)
  refine ⟨hm, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨1, zero_le_one, fun i ↦ by simp⟩
  obtain ⟨C, hC, hb⟩ := hX.bound j
  refine ⟨C, hC, fun i ↦ ?_⟩
  obtain ⟨m, hm'⟩ : ∃ m, 2 * j = m + 1 := ⟨2 * j - 1, by omega⟩
  have hle (ω : Ω) : (∑ n ∈ Finset.range (N i), X (i, n) ω) ^ (2 * j) ≤
      (N i : ℝ) ^ m * ∑ n ∈ Finset.range (N i), X (i, n) ω ^ (2 * j) := by
    have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.range (N i))
      (f := fun n ↦ |X (i, n) ω|) (fun _ _ ↦ abs_nonneg _) m
    rw [Finset.card_range, ← hm'] at h1
    simp only [(even_two_mul j).pow_abs] at h1
    refine le_trans ?_ h1
    rw [← (even_two_mul j).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
  have hR : Integrable (fun ω ↦ (N i : ℝ) ^ m * ∑ n ∈ Finset.range (N i),
      X (i, n) ω ^ (2 * j)) P :=
    (integrable_finsetSum _ fun n _ ↦ (hb (i, n)).1).const_mul _
  have hint : Integrable (fun ω ↦ (∑ n ∈ Finset.range (N i), X (i, n) ω) ^ (2 * j)) P := by
    refine hR.mono' ((hm i).pow _) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ((even_two_mul j).pow_nonneg _)]
    exact hle ω
  refine ⟨hint, (integral_mono hint hR hle).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ (hb (i, n)).1]
  calc (N i : ℝ) ^ m * ∑ n ∈ Finset.range (N i), ∫ ω, X (i, n) ω ^ (2 * j) ∂P
      ≤ (N i : ℝ) ^ m * ∑ _n ∈ Finset.range (N i), C * δ i ^ (2 * j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ (hb (i, n)).2) (by positivity)
    _ = C * (N i * δ i) ^ (2 * j) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, hm']
        ring

theorem allMoments [IsFiniteMeasure P] (hX : MomentO X δ P) (i : ι) : AllMoments (X i) P := by
  refine ⟨hX.meas i, fun k ↦ ?_⟩
  obtain ⟨C, -, hb⟩ := hX.bound k
  refine ((integrable_const (1 : ℝ)).add (hb i).1).mono' ((hX.meas i).norm.pow k)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have h : X i ω ^ (2 * k) = (|X i ω| ^ k) ^ 2 := by
    rw [← (even_two_mul k).pow_abs, pow_mul']
  rw [h]
  nlinarith [sq_nonneg (|X i ω| ^ k - 1), sq_nonneg (|X i ω| ^ k)]

/-- On a probability space, for an almost surely nonnegative family `X i = O(δ i)` with `δ i > 0`
and a real `q > 0` there is a constant `C` with `E (X i)^q ≤ C (δ i)^q` for all `i`. -/
theorem rpow [IsProbabilityMeasure P] (hX : MomentO X δ P) (hδ : ∀ i, 0 < δ i)
    (h0 : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, ∀ i, Integrable (fun ω ↦ X i ω ^ q) P ∧ ∫ ω, X i ω ^ q ∂P ≤ C * δ i ^ q := by
  obtain ⟨j, hj⟩ := exists_nat_ge q
  obtain ⟨C, hC, hb⟩ := hX.bound j
  refine ⟨1 + C, fun i ↦ ?_⟩
  have hd := hδ i
  have hle : ∀ᵐ ω ∂P, 0 ≤ X i ω ^ q ∧ X i ω ^ q ≤
      δ i ^ q * (1 + (δ i ^ (2 * j))⁻¹ * X i ω ^ (2 * j)) := by
    filter_upwards [h0 i] with ω hω
    refine ⟨Real.rpow_nonneg hω q, ?_⟩
    have hz : 0 ≤ X i ω / δ i := div_nonneg hω hd.le
    have h1 : X i ω ^ q = δ i ^ q * (X i ω / δ i) ^ q := by
      rw [← Real.mul_rpow hd.le hz, mul_div_cancel₀ _ hd.ne']
    have h2 : (δ i ^ (2 * j))⁻¹ * X i ω ^ (2 * j) = (X i ω / δ i) ^ (2 * j) := by
      rw [div_pow, div_eq_inv_mul]
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hd.le q)
    rcases le_total (X i ω / δ i) 1 with h | h
    · have h3 := Real.rpow_le_one hz h hq.le
      have h4 : 0 ≤ (X i ω / δ i) ^ (2 * j) := pow_nonneg hz _
      linarith
    · have h3 : (X i ω / δ i) ^ q ≤ (X i ω / δ i) ^ ((2 * j : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith [hq])
      rw [Real.rpow_natCast] at h3
      linarith
  have hR : Integrable (fun ω ↦ δ i ^ q * (1 + (δ i ^ (2 * j))⁻¹ * X i ω ^ (2 * j))) P :=
    ((integrable_const (1 : ℝ)).add ((hb i).1.const_mul _)).const_mul _
  have hint : Integrable (fun ω ↦ X i ω ^ q) P := by
    refine hR.mono' ((hX.meas i).aemeasurable.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hle] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2
  refine ⟨hint, (integral_mono_ae hint hR (hle.mono fun ω hω ↦ hω.2)).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) ((hb i).1.const_mul _),
    integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd.le q)
  have h5 : (δ i ^ (2 * j))⁻¹ * ∫ ω, X i ω ^ (2 * j) ∂P ≤ C := by
    rw [inv_mul_le_iff₀ (pow_pos hd _)]
    exact (hb i).2.trans_eq (mul_comm _ _)
  simpa using h5

end MomentO

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
