/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.ConvolutionSplit
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith

/-!
# The rank-additive part of Fourier convolution

After splitting the output frequency, each remaining inner sum is a scalar product of two
rows indexed by a shared summand. Cauchy–Schwarz bounds the sum of their squares by the
product of the squared row norms. The row energy counts each input with multiplicity at most
the number of its rank-additive splittings.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
local notation "rk " X:arg => finrank 𝔽₂ (LinearMap.range X)

private noncomputable local instance instSplitMapFintype (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

/-- **Rank-additive component of a binary linear map.** A map $A$ is a component of $Y$ when
$\operatorname{rank}Y=\operatorname{rank}A+\operatorname{rank}(Y-A)$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Definition 30)][ellis2022linear]. -/
def IsRankPart {p q : ℕ} (A Y : HomV p q) : Prop := rk Y = rk A + rk (Y - A)

open Classical in
private noncomputable def parts {p q : ℕ} (Y : HomV p q) := univ.filter (fun A ↦ IsRankPart A Y)

private lemma card_parts {p q : ℕ} (Y : HomV p q) : (parts Y).card ≤ 2 ^ (rk Y) ^ 2 := by
  classical
  let F (A : ↥(parts Y)) : {z : HomV p q × HomV p q // z.1 + z.2 = Y ∧
      rk z.1 + rk z.2 = rk Y} :=
    ⟨(A.val, Y - A.val), add_sub_cancel _ _, ((mem_filter.mp A.property).2).symm⟩
  have hi : Function.Injective F := fun A B h ↦ Subtype.ext (congrArg (fun z ↦ z.val.1) h)
  have hc := (Nat.card_le_card_of_injective F hi).trans (card_rank_splittings_le Y)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc

open Classical in
private noncomputable def row {p q : ℕ} (c : HomV p q → ℝ) (A C : HomV p q) : ℝ :=
  if A ∈ parts (A + C) then |c (A + C)| else 0

private lemma row_nonneg {p q : ℕ} (c : HomV p q → ℝ) (A C : HomV p q) : 0 ≤ row c A C := by
  unfold row; split <;> positivity

private lemma row_energy {p q : ℕ} (c : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ Y, D < rk Y → c Y = 0) :
    (∑ A, ∑ C, row c A C ^ 2) ≤ (2 : ℝ) ^ D ^ 2 * ∑ Y, c Y ^ 2 := by
  classical
  have reindex (A : HomV p q) : (∑ C, row c A C ^ 2) =
      ∑ Y, if A ∈ parts Y then (c Y) ^ 2 else 0 := by
    apply Fintype.sum_equiv (Equiv.addLeft A)
    intro C
    change row c A C ^ 2 = if A ∈ parts (A + C) then _ else _
    simp [row, ite_pow]
  simp_rw [reindex]
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro Y _
  rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  by_cases hY : rk Y ≤ D
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (card_parts Y).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hY 2))
  · simp [hd Y (lt_of_not_ge hY)]

private noncomputable def gramEntry {p q : ℕ} (c : HomV p q → ℝ) (A B : HomV p q) : ℝ :=
  ∑ C, row c A C * row c B (-C)

private lemma gram_energy {p q : ℕ} (c : HomV p q → ℝ) :
    (∑ A, ∑ B, gramEntry c A B ^ 2) ≤ (∑ A, ∑ C, row c A C ^ 2) ^ 2 := by
  have hc (A B : HomV p q) := sum_mul_sq_le_sq_mul_sq univ (row c A) (fun C ↦ row c B (-C))
  have hn (B : HomV p q) : (∑ C : HomV p q, row c B (-C) ^ 2) = ∑ C, row c B C ^ 2 :=
    Equiv.sum_comp (Equiv.neg _) (fun C ↦ row c B C ^ 2)
  rw [sq, Finset.sum_mul]
  apply sum_le_sum
  intro A _
  rw [Finset.mul_sum]
  exact sum_le_sum fun B _ ↦ (hn B) ▸ hc A B

/-- **Directly splittable convolution pair.** An output frequency $X$ and first summand $Y$
(with second summand $X-Y$) have a rank-additive split if some rank component $A$ of $X$
is also a component of $Y$, and $X-A$ is a component of $X-Y$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5, family preceding Lemma 47)][ellis2022linear]. -/
def DirectPair {p q : ℕ} (X Y : HomV p q) : Prop :=
  ∃ A, IsRankPart A X ∧ IsRankPart A Y ∧ IsRankPart (X - A) (X - Y)

open Classical in
/-- **Absolute direct-pair convolution.** For a real frequency array $c$ on binary linear maps,
sum $|c(Y)c(X-Y)|$ over the first summands $Y$ for which the pair is directly splittable at $X$.
Each first summand is counted once, regardless of its number of splits.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.1, Lemma 48)][ellis2022linear]. -/
noncomputable def directConvolution {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) : ℝ :=
  ∑ᶠ Y, if DirectPair X Y then |c Y * c (X - Y)| else 0

private lemma direct_majorant {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) :
    directConvolution c X ≤ ∑ A ∈ parts X, gramEntry c A (X - A) := by
  classical
  let term (Y A : HomV p q) := row c A (Y - A) * row c (X - A) (-(Y - A))
  have ht (Y A : HomV p q) : 0 ≤ term Y A := mul_nonneg (row_nonneg ..) (row_nonneg ..)
  rw [directConvolution, finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ Y, ∑ A ∈ parts X, term Y A := by
      apply sum_le_sum
      intro Y _
      split
      · rename_i hh
        obtain ⟨A, hX, hY, hZ⟩ := hh
        have hA : A ∈ parts X := mem_filter.mpr ⟨mem_univ _, hX⟩
        apply le_trans _ (single_le_sum (fun a _ ↦ ht Y a) hA)
        simp [term, row, parts, add_sub_cancel, hY, hZ, abs_mul]
      · exact sum_nonneg fun A _ ↦ ht Y A
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      exact Equiv.sum_comp (Equiv.subRight A) (fun C ↦ row c A C * row c (X - A) (-C))

private lemma direct_zero_of_high_rank {p q : ℕ} (c : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ Y, D < rk Y → c Y = 0) (X : HomV p q) (hx : 2 * D < rk X) :
    directConvolution c X = 0 := by
  classical
  rw [directConvolution, finsum_eq_sum_of_fintype]
  apply sum_eq_zero
  intro Y _
  have he : Y + (X - Y) = X := add_sub_cancel _ _
  have hr := (Submodule.finrank_mono (range_add_le Y (X - Y))).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [he] at hr
  by_cases hY : D < rk Y
  · simp [hd Y hY]
  · simp [hd (X - Y) (by omega)]

/-- **Bound for directly splittable Fourier pairs.** For any real array $c$ supported on binary
maps of rank at most $D$, the sum over $X$ of the squared absolute direct-pair convolution is at
most $2^{6D^2}(\sum_Y c(Y)^2)^2$, independently of the dimensions. The constant here uses
Cauchy–Schwarz directly on the common summand in each pair of rows.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5.1, Lemma 48; constant derived here)][ellis2022linear]. -/
theorem directConvolution_energy_le {p q : ℕ} (c : HomV p q → ℝ) (D : ℕ)
    (hd : ∀ Y, D < rk Y → c Y = 0) :
    (∑ᶠ X, directConvolution c X ^ 2) ≤ (2 : ℝ) ^ (6 * D ^ 2) * (∑ᶠ Y, c Y ^ 2) ^ 2 := by
  classical
  have hpoint (X : HomV p q) : directConvolution c X ^ 2 ≤
      (2 : ℝ) ^ (2 * D) ^ 2 * ∑ A, gramEntry c A (X - A) ^ 2 := by
    by_cases hX : rk X ≤ 2 * D
    · have hf : 0 ≤ directConvolution c X := by
        rw [directConvolution, finsum_eq_sum_of_fintype]
        exact sum_nonneg fun Y _ ↦ by split <;> positivity
      apply (pow_le_pow_left₀ hf (direct_majorant c X) 2).trans
      have hcs := sum_mul_sq_le_sq_mul_sq (parts X) (fun _ ↦ (1 : ℝ))
        (fun A ↦ gramEntry c A (X - A))
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
      apply hcs.trans
      apply mul_le_mul _ _ (sum_nonneg fun A _ ↦ sq_nonneg _) (by positivity)
      · exact_mod_cast (card_parts X).trans
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hX 2))
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun A _ _ ↦ sq_nonneg _)
    · rw [direct_zero_of_high_rank c D hd X (lt_of_not_ge hX), zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by positivity) (sum_nonneg fun A _ ↦ sq_nonneg _)
  simp only [finsum_eq_sum_of_fintype]
  apply (sum_le_sum fun X _ ↦ hpoint X).trans
  rw [← Finset.mul_sum, sum_comm (f := fun X A ↦ gramEntry c A (X - A) ^ 2)]
  have hshift (A : HomV p q) : (∑ X, gramEntry c A (X - A) ^ 2) = ∑ B, gramEntry c A B ^ 2 :=
    Equiv.sum_comp (Equiv.subRight A) (fun B ↦ gramEntry c A B ^ 2)
  simp_rw [hshift]
  have h0 : 0 ≤ ∑ A, ∑ C, row c A C ^ 2 := sum_nonneg fun A _ ↦ sum_nonneg fun C _ ↦ sq_nonneg _
  have he := (gram_energy c).trans (pow_le_pow_left₀ h0 (row_energy c D hd) 2)
  apply (mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 2 ^ (2 * D) ^ 2 by positivity)).trans_eq
  rw [mul_pow ((2 : ℝ) ^ D ^ 2), ← mul_assoc, ← pow_mul (2 : ℝ) (D ^ 2) 2, ← pow_add]
  rw [show (2 * D) ^ 2 + D ^ 2 * 2 = 6 * D ^ 2 by ring]

/-- **Coverage of nonsingular convolution pairs by rank splittings.** Let $Z=X-Y$. If
$\operatorname{im}X\cap\operatorname{im}Y\cap\operatorname{im}Z=0$ and the three kernels span
the domain, then the ordered pair $(Y,Z)$ is directly splittable at $X$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5, Lemma 47)][ellis2022linear]. -/
theorem directPair_of_range_ker {p q : ℕ} (X Y : HomV p q)
    (hi : LinearMap.range X ⊓ (LinearMap.range Y ⊓ LinearMap.range (X - Y)) = ⊥)
    (hk : ker (X - Y) ⊔ (ker Y ⊔ ker X) = ⊤) : DirectPair X Y := by
  rcases frequency_pair_trichotomy X Y (X - Y) (add_sub_cancel _ _) with h | h | h
  · exact (h hi).elim
  · exact (h hk).elim
  obtain ⟨A, B, C, hx, hy, hz, rx, ry, rz⟩ := h
  have ht : X - A = B := by rw [hx, add_sub_cancel_left]
  have hs : Y - A = C := by rw [hy, add_sub_cancel_left]
  have hu : X - Y - B = -C := by rw [hz]; abel
  refine ⟨A, ?_, ?_, ?_⟩
  · rwa [IsRankPart, ht]
  · rwa [IsRankPart, hs]
  · rwa [IsRankPart, ht, hu, range_neg]

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
