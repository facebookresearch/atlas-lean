/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-!
# Sharp lower Lipschitz bound for real magnitude measurements

For a finite real family, split the measurement labels into two complementary sets. The smallest
possible sum of the two lower frame eigenvalues determines the sharp stability constant, including
when the family fails to distinguish vectors up to sign.

## Main results

* `FiniteFrame.isLeast_magnitude_ratio`: the minimum of the Euclidean measurement distance divided
  by the distance up to sign.
-/

public section

open Module WithLp
open scoped InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace.FiniteFrame

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Smallest eigenvalue of a finite real family’s frame operator.** This uses the operator on
its entire ambient space, not only on the span of the family.

Source: R. Balan and Y. Wang, *Invertibility and robustness of phaseless reconstruction*, Appl.
Comput. Harmon. Anal. 38 (2015), 469–488, [DOI](https://doi.org/10.1016/j.acha.2014.07.003),
(4.3), p. 474; read in [arXiv:1308.4718v1](https://arxiv.org/pdf/1308.4718v1), (4.3), p. 7,
for a family indexed by a subset of a finite real frame. -/
@[expose] noncomputable def lowerFrameEigenvalue {κ : Type*} [Fintype κ] (g : κ → E) : ℝ := by
  letI := FiniteDimensional.completeSpace ℝ E
  exact (isSelfAdjoint_frameOperator (𝕜 := ℝ) g).isSymmetric.eigenvalues rfl
    ⟨finrank ℝ E - 1, Nat.sub_lt (finrank_pos (R := ℝ)) Nat.zero_lt_one⟩

private theorem lower_energy {κ : Type*} [Fintype κ] (g : κ → E) :
    (∀ x : E, lowerFrameEigenvalue g * ‖x‖ ^ 2 ≤ ∑ i, (inner ℝ (g i) x) ^ 2) ∧
    ∃ u : E, ‖u‖ = 1 ∧ (∑ i, (inner ℝ (g i) u) ^ 2) = lowerFrameEigenvalue g := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let T := (frameOperator (𝕜 := ℝ) g).toLinearMap
  have hT : T.IsSymmetric := (isSelfAdjoint_frameOperator (𝕜 := ℝ) g).isSymmetric
  let k : Fin (finrank ℝ E) := ⟨_, Nat.sub_lt (finrank_pos (R := ℝ)) Nat.zero_lt_one⟩
  let b := hT.eigenvectorBasis rfl
  have henergy (x : E) : inner ℝ (T x) x = ∑ i, (inner ℝ (g i) x) ^ 2 := by
    change inner ℝ (frameOperator (𝕜 := ℝ) g x) x = _
    simpa only [Real.norm_eq_abs, sq_abs, RCLike.re_to_real] using
      re_inner_frameOperator_apply_self (𝕜 := ℝ) g x
  change (∀ x, hT.eigenvalues rfl k * ‖x‖ ^ 2 ≤ _) ∧ _
  constructor
  · intro x
    rw [← henergy, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    have hexp := CourantFischer.rayleighForm_eq_expansion hT rfl x
    change inner ℝ (T x) x = _ at hexp
    rw [hexp]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone rfl ?_)
      (sq_nonneg _)
    change i.val ≤ finrank ℝ E - 1
    omega
  · refine ⟨b k, b.norm_eq_one _, ?_⟩
    rw [← henergy, show T (b k) = hT.eigenvalues rfl k • b k from hT.apply_eigenvectorBasis rfl k,
      real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
    rfl

private theorem abs_diff_sq (a b : ℝ) : (|a| - |b|)^2 = min ((a - b)^2) ((a + b)^2) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, min_eq_left]; nlinarith [mul_nonneg ha hb]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, min_eq_right] <;>
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, min_eq_right] <;>
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, min_eq_left] <;>
      nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb]

private theorem partition_min [Fintype ι] [DecidableEq ι] (a b : ι → ℝ) :
    IsLeast (Set.range fun J : Finset ι ↦ (∑ i ∈ J, a i) + ∑ i ∈ Jᶜ, b i)
      (∑ i, min (a i) (b i)) := by
  classical
  constructor
  · let J := Finset.univ.filter fun i ↦ a i ≤ b i
    refine ⟨J, ?_⟩
    rw [← J.sum_add_sum_compl (fun i ↦ min (a i) (b i))]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl; intro i hi
      have h : a i ≤ b i := (Finset.mem_filter.mp (show i ∈ J from hi)).2
      exact (min_eq_left h).symm
    · apply Finset.sum_congr rfl; intro i hi
      have h : ¬a i ≤ b i := by simpa [J] using hi
      exact (min_eq_right (le_of_not_ge h)).symm
  · rintro _ ⟨J, rfl⟩
    rw [← J.sum_add_sum_compl (fun i ↦ min (a i) (b i))]
    exact add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_left ..)
      (Finset.sum_le_sum fun _ _ ↦ min_le_right ..)

/-- **Sharp lower Lipschitz bound for real magnitude measurements.** Let $M(x)$ be the vector of
absolute inner products with a finite real family in positive dimension. The minimum of
$\|M(x)-M(y)\|/\min(\|x-y\|,\|x+y\|)$ over pairs with positive denominator is attained. Its value
is the square root of the least sum of the smallest eigenvalues of the frame operators of two
complementary label sets, allowing the empty set on either side. The minimum may be zero.

Source: R. Balan and Y. Wang, *Invertibility and robustness of phaseless reconstruction*, Appl.
Comput. Harmon. Anal. 38 (2015), 469–488, [DOI](https://doi.org/10.1016/j.acha.2014.07.003),
(4.3)–(4.4), p. 474, and Theorem 4.3(3)–(4), pp. 479–480; read in
[arXiv:1308.4718v1](https://arxiv.org/pdf/1308.4718v1), (4.3)–(4.4), p. 7, and Theorem 4.3,
pp. 12–13, for phase-retrievable real frames. The extension to arbitrary finite real families,
including the zero bound, is derived here. -/
theorem isLeast_magnitude_ratio [Fintype ι] [DecidableEq ι] (f : ι → E) :
    let M (x : E) : EuclideanSpace ℝ ι := toLp 2 fun i ↦ |inner ℝ (f i) x|
    let d (x y : E) := min ‖x - y‖ ‖x + y‖
    let μ (J : Finset ι) := lowerFrameEigenvalue fun i : J ↦ f i
    IsLeast {r : ℝ | ∃ x y : E, 0 < d x y ∧ r = ‖M x - M y‖ / d x y}
      (Real.sqrt (Finset.univ.inf' Finset.univ_nonempty fun J : Finset ι ↦ μ J + μ Jᶜ)) := by
  classical
  intro M d μ
  let e (J : Finset ι) (x : E) := ∑ i ∈ J, (inner ℝ (f i) x) ^ 2
  have hs (J : Finset ι) : (∀ x : E, μ J * ‖x‖ ^ 2 ≤ e J x) ∧
      ∃ u : E, ‖u‖ = 1 ∧ e J u = μ J := by
    have he (x : E) : (∑ i : J, (inner ℝ (f i) x) ^ 2) = e J x :=
      Finset.sum_coe_sort J (fun i ↦ (inner ℝ (f i) x) ^ 2)
    simpa only [he, μ] using lower_energy (fun i : J ↦ f i)
  have hpos (J : Finset ι) : 0 ≤ μ J := by
    obtain ⟨u, _, hu⟩ := (hs J).2
    exact hu ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let m := Finset.univ.inf' Finset.univ_nonempty (fun J : Finset ι ↦ μ J + μ Jᶜ)
  obtain ⟨J, -, hm⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun J : Finset ι ↦ μ J + μ Jᶜ)
  change m = _ at hm
  have hm0 : 0 ≤ m := hm ▸ add_nonneg (hpos J) (hpos Jᶜ)
  -- For fixed inputs each coordinate independently chooses the cheaper sign.
  have hsplit (x y : E) : IsLeast (Set.range fun P : Finset ι ↦ e P (x - y) + e Pᶜ (x + y))
      (‖M x - M y‖ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, M, abs_diff_sq, ← inner_sub_right, ← inner_add_right]
    exact partition_min _ _
  have bound (x y : E) : Real.sqrt m * d x y ≤ ‖M x - M y‖ := by
    obtain ⟨P, hP⟩ := (hsplit x y).1
    have hmP : m ≤ μ P + μ Pᶜ := Finset.inf'_le _ (Finset.mem_univ _)
    have hd : 0 ≤ d x y := le_min (norm_nonneg _) (norm_nonneg _)
    have hu := pow_le_pow_left₀ hd (min_le_left ‖x - y‖ ‖x + y‖) 2
    have hv := pow_le_pow_left₀ hd (min_le_right ‖x - y‖ ‖x + y‖) 2
    have hb : m * (d x y) ^ 2 ≤ ‖M x - M y‖ ^ 2 := by
      rw [← hP]
      calc
        _ ≤ (μ P + μ Pᶜ) * (d x y) ^ 2 := mul_le_mul_of_nonneg_right hmP (sq_nonneg _)
        _ ≤ e P (x - y) + e Pᶜ (x + y) := by
          rw [add_mul]
          exact add_le_add ((mul_le_mul_of_nonneg_left hu (hpos P)).trans ((hs P).1 _))
            ((mul_le_mul_of_nonneg_left hv (hpos Pᶜ)).trans ((hs Pᶜ).1 _))
    simpa only [Real.sqrt_mul hm0, Real.sqrt_sq hd, Real.sqrt_sq (norm_nonneg _)] using
      Real.sqrt_le_sqrt hb
  refine ⟨?_, ?_⟩
  · -- Choose the sum and difference of the inputs to be the two unit minimizing eigenvectors.
    obtain ⟨u, hu, heu⟩ := (hs J).2
    obtain ⟨v, hv, hev⟩ := (hs Jᶜ).2
    let x := (1 / 2 : ℝ) • (u + v)
    let y := (1 / 2 : ℝ) • (v - u)
    have hsub : x - y = u := by dsimp [x, y]; module
    have hadd : x + y = v := by dsimp [x, y]; module
    have hd : d x y = 1 := by simp only [d, hsub, hadd, hu, hv, min_self]
    refine ⟨x, y, hd ▸ zero_lt_one, ?_⟩
    rw [hd, div_one]
    apply le_antisymm
    · simpa only [hd, mul_one] using bound x y
    · have he := (hsplit x y).2 (Set.mem_range_self J)
      change ‖M x - M y‖ ^ 2 ≤ e J (x - y) + e Jᶜ (x + y) at he
      rw [hsub, hadd, heu, hev, ← hm] at he
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt he
  · rintro _ ⟨x, y, hd, rfl⟩; exact (le_div_iff₀ hd).mpr (bound x y)

end MathlibExt.Analysis.InnerProductSpace.FiniteFrame
