/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CSLibExt.MachineLearning.RademacherComplexity

/-!
# Many nearly orthogonal unit vectors

How many unit vectors of $\mathbb{R}^n$ can be pairwise almost orthogonal? Orthogonal ones are at
most $n$, but if the inner products may be as large as $\gamma$ in absolute value, exponentially
many fit: for $n \ge \frac{4}{\gamma^2} \log k$ there are $k$ unit vectors whose pairwise inner
products are less than $\gamma$ in absolute value, and they can be chosen with all coordinates
equal to $\pm 1/\sqrt n$ (`exists_unit_vectors_abs_inner_lt`). Lower-bound constructions for
planning with linear function approximation use such families of features.

## Implementation notes

The proof counts tables of signs: a table $\omega$ has $k$ rows of $n$ signs $\sigma_{a,i} = \pm 1$,
and row $a$ gives the vector $v_a = (\sigma_{a,i}/\sqrt n)_i$, so that
$\langle v_a, v_b \rangle = \frac1n \sum_i \sigma_{a,i}\sigma_{b,i}$. For two distinct rows $a, b$
and a real $\lambda$, with row $b$ fixed, the average over the signs of row $a$ of
$\exp(\lambda \sum_i \sigma_{a,i}\sigma_{b,i})$ is at most $e^{n\lambda^2/2}$
(`average_exp_signCorr_le`, with the coefficients $\lambda\sigma_{b,i}$). By Markov's inequality
with $\lambda = \pm\gamma$, the tables with $\pm\sum_i \sigma_{a,i}\sigma_{b,i} \ge \gamma n$ are a
fraction at most $e^{-n\gamma^2/2} \le 1/k^2$ of all tables. A union bound over the $k(k - 1)$
ordered pairs, the sign $+$ for $a < b$ and $-$ for $a > b$, leaves a fraction at most
$(k - 1)/k < 1$ of bad tables.

## References

* G. Weisz, P. Amortila and Cs. Szepesvári, *Exponential Lower Bounds for Planning in MDPs With
  Linearly-Realizable Optimal Action-Value Functions*, ALT 2021.
-/

public section

open Finset Real
open scoped InnerProductSpace

namespace Cslib.MachineLearning.Rademacher

open MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype (rademacherSign card_sign_vectors)

variable {k n : ℕ}

-- The correlation `∑_i σ_{a,i} σ_{b,i}` of the rows `a` and `b` of a table of signs.
private noncomputable def corr (ω : Fin k → Fin n → Bool) (a b : Fin k) : ℝ :=
  signCorr (ω a) (fun m ↦ rademacherSign ℝ (ω b) m)

-- The correlation is symmetric in the two rows.
private theorem corr_comm (ω : Fin k → Fin n → Bool) (a b : Fin k) : corr ω a b = corr ω b a := by
  simp only [corr, signCorr, mul_comm]

-- For two distinct rows and every real `λ`, the sum over the tables of
-- `exp (λ ∑_i σ_{a,i} σ_{b,i})` is at most the number of tables times `exp (n λ² / 2)`.
private theorem sum_exp_corr_le {a b : Fin k} (hab : a ≠ b) (l : ℝ) :
    ∑ ω : Fin k → Fin n → Bool, exp (l * corr ω a b) ≤
      Fintype.card (Fin k → Fin n → Bool) * exp (n * l ^ 2 / 2) := by
  classical
  set e := Equiv.funSplitAt a (Fin n → Bool)
  have hb : b ≠ a := hab.symm
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  -- With the other rows fixed, the sum over row `a` is the exponential moment of a Rademacher sum.
  have hinner : ∀ r : {j // j ≠ a} → Fin n → Bool,
      ∑ x, exp (l * corr (e.symm (x, r)) a b) ≤ 2 ^ n * exp (n * l ^ 2 / 2) := by
    intro r
    have he1 : ∀ x, e.symm (x, r) a = x := fun x ↦ by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    have he2 : ∀ x, e.symm (x, r) b = r ⟨b, hb⟩ := fun x ↦ by
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hb]
    have h := average_exp_signCorr_le (fun m ↦ l * rademacherSign ℝ (r ⟨b, hb⟩) m)
    have hsq : ∑ m : Fin n, (l * rademacherSign ℝ (r ⟨b, hb⟩) m) ^ 2 = n * l ^ 2 := by
      have h1 : ∀ m, rademacherSign ℝ (r ⟨b, hb⟩) m ^ 2 = 1 := fun m ↦ by
        unfold rademacherSign
        split_ifs <;> norm_num
      simp [mul_pow, h1]
    have hcorr : ∀ x, l * corr (e.symm (x, r)) a b =
        signCorr x (fun m ↦ l * rademacherSign ℝ (r ⟨b, hb⟩) m) := fun x ↦ by
      rw [corr, he1, he2, ← signCorr_smul]
      rfl
    simp only [hcorr]
    rw [hsq] at h
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    rw [inv_mul_le_iff₀ h2] at h
    exact h
  calc ∑ r, ∑ x, exp (l * corr (e.symm (x, r)) a b)
      ≤ ∑ _r : {j // j ≠ a} → Fin n → Bool, 2 ^ n * exp (n * l ^ 2 / 2) :=
        sum_le_sum fun r _ ↦ hinner r
    _ = Fintype.card (Fin k → Fin n → Bool) * exp (n * l ^ 2 / 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr e, Fintype.card_prod,
          card_sign_vectors]
        push_cast
        ring

-- For two distinct rows, a sign `s = ±1` and `γ > 0`, the tables with
-- `γ n ≤ s ∑_i σ_{a,i} σ_{b,i}` are at most the number of tables times `exp (-(n γ² / 2))`.
private theorem card_le_corr_le {a b : Fin k} (hab : a ≠ b) {s : ℝ} (hs : s ^ 2 = 1) {γ : ℝ}
    (hγ : 0 < γ) :
    ((univ.filter fun ω : Fin k → Fin n → Bool ↦ γ * n ≤ s * corr ω a b).card : ℝ) ≤
      Fintype.card (Fin k → Fin n → Bool) * exp (-(n * γ ^ 2 / 2)) := by
  rw [natCast_card_filter]
  calc ∑ ω : Fin k → Fin n → Bool, (if γ * n ≤ s * corr ω a b then (1 : ℝ) else 0)
      ≤ ∑ ω : Fin k → Fin n → Bool, exp ((s * γ) * corr ω a b) * exp (-(γ ^ 2 * n)) :=
        sum_le_sum fun ω _ ↦ by
          split_ifs with h
          · rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
          · positivity
    _ = (∑ ω : Fin k → Fin n → Bool, exp ((s * γ) * corr ω a b)) * exp (-(γ ^ 2 * n)) := by
        rw [sum_mul]
    _ ≤ Fintype.card (Fin k → Fin n → Bool) * exp (n * (s * γ) ^ 2 / 2) *
          exp (-(γ ^ 2 * n)) :=
        mul_le_mul_of_nonneg_right (sum_exp_corr_le hab _) (by positivity)
    _ = Fintype.card (Fin k → Fin n → Bool) * exp (-(n * γ ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add, mul_pow, hs]
        congr 2
        ring

/-- **For integers $k, n \ge 1$ and $\gamma > 0$ with $n \ge \frac{4}{\gamma^2} \log k$, there are
$k$ unit vectors of $\mathbb{R}^n$, with all coordinates equal to $\pm 1/\sqrt n$, whose pairwise
inner products are less than $\gamma$ in absolute value.** Let $k \ge 1$ and $n \ge 1$ be
integers and let $\gamma > 0$ satisfy $n \ge \frac{4}{\gamma^2} \log k$, with the natural
logarithm. Then there are vectors $v_1, \dots, v_k$ of the Euclidean space $\mathbb{R}^n$ with
$\lVert v_a \rVert = 1$ for every $a$, every coordinate of every $v_a$ equal to $1/\sqrt n$ or
$-1/\sqrt n$, and

$$
|\langle v_a, v_b \rangle| < \gamma \qquad \text{for all } a \ne b.
$$

So $\mathbb{R}^n$ holds about $e^{\gamma^2 n / 4}$ unit vectors whose pairwise inner products are
less than $\gamma$ in absolute value.

Source: derived here; in substance, G. Weisz, P. Amortila and Cs. Szepesvári, *Exponential Lower
Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions*, ALT 2021,
with a larger constant. -/
theorem exists_unit_vectors_abs_inner_lt (hk : 1 ≤ k) (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (h : 4 / γ ^ 2 * Real.log k ≤ n) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ a, ‖v a‖ = 1) ∧
      (∀ a b, a ≠ b → |⟪v a, v b⟫_ℝ| < γ) ∧
      ∀ a m, v a m = 1 / √n ∨ v a m = -(1 / √n) := by
  classical
  set N : ℝ := (Fintype.card (Fin k → Fin n → Bool) : ℝ) with hN_def
  have hN : 0 < N := by rw [hN_def]; exact_mod_cast Fintype.card_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- The bad tables: two distinct rows with a correlation at least `γ n` in absolute value.
  set B := univ.filter fun ω : Fin k → Fin n → Bool ↦ ∃ a b, a ≠ b ∧ γ * n ≤ |corr ω a b| with hB
  set sgn : Fin k × Fin k → ℝ := fun p ↦ if p.1 < p.2 then 1 else -1 with hsgn
  have hsub : B ⊆ (univ : Finset (Fin k)).offDiag.biUnion fun p ↦
      univ.filter fun ω : Fin k → Fin n → Bool ↦ γ * n ≤ sgn p * corr ω p.1 p.2 := by
    intro ω hω
    simp only [hB, mem_filter, mem_univ, true_and] at hω
    obtain ⟨a, b, hab, hle⟩ := hω
    simp only [mem_biUnion, mem_offDiag, mem_univ, true_and, mem_filter, Prod.exists]
    rcases le_abs'.1 hle with hneg | hpos
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨b, a, hab.symm, by simp [hsgn, not_lt.2 hlt.le, corr_comm]; linarith⟩
      · exact ⟨a, b, hab, by simp [hsgn, not_lt.2 hgt.le]; linarith⟩
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hab, by simp [hsgn, hlt]; linarith⟩
      · exact ⟨b, a, hab.symm, by simp [hsgn, hgt, corr_comm]; linarith⟩
  -- The exponential factor is at most `1 / k²`.
  have hexp : exp (-(n * γ ^ 2 / 2)) ≤ 1 / (k : ℝ) ^ 2 := by
    have hk2 : exp (2 * Real.log k) = (k : ℝ) ^ 2 := by
      rw [show 2 * Real.log k = Real.log ((k : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
    rw [← hk2, one_div, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    have h' : 4 * Real.log k ≤ n * γ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
      linarith
    linarith
  have hcard : (B.card : ℝ) < N := by
    calc (B.card : ℝ)
        ≤ ∑ p ∈ (univ : Finset (Fin k)).offDiag,
            ((univ.filter fun ω : Fin k → Fin n → Bool ↦
              γ * n ≤ sgn p * corr ω p.1 p.2).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ (univ : Finset (Fin k)).offDiag, N * exp (-(n * γ ^ 2 / 2)) := by
          refine sum_le_sum fun p hp ↦ card_le_corr_le (mem_offDiag.1 hp).2.2 ?_ hγ
          simp only [hsgn]
          split_ifs <;> norm_num
      _ = ((k : ℝ) * k - k) * (N * exp (-(n * γ ^ 2 / 2))) := by
          rw [sum_const, offDiag_card, card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (Nat.le_mul_self k)]
          push_cast
          ring
      _ ≤ ((k : ℝ) * k - k) * (N * (1 / (k : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hN.le) ?_
          nlinarith
      _ < N := by
          rw [show ((k : ℝ) * k - k) * (N * (1 / (k : ℝ) ^ 2)) = N * (1 - 1 / k) by
            field_simp]
          have : 0 < 1 / (k : ℝ) := by positivity
          nlinarith
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ B := by
    by_contra hall
    have hBu : B = univ := eq_univ_of_forall fun ω ↦ not_not.1 (not_exists.1 hall ω)
    rw [hBu, card_univ] at hcard
    exact lt_irrefl _ hcard
  simp only [hB, mem_filter, mem_univ, true_and, not_exists, not_and, not_le] at hω
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : ∀ (ε : Fin n → Bool) (m : Fin n), rademacherSign ℝ ε m ^ 2 = 1 := fun ε m ↦ by
    unfold rademacherSign
    split_ifs <;> norm_num
  refine ⟨fun a ↦ WithLp.toLp 2 fun m ↦ rademacherSign ℝ (ω a) m / √n, fun a ↦ ?_,
    fun a b hab ↦ ?_, fun a m ↦ ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, hsq,
      Real.sq_sqrt hn'.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have hinner : ⟪(WithLp.toLp 2 fun m ↦ rademacherSign ℝ (ω a) m / √n :
          EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 fun m ↦ rademacherSign ℝ (ω b) m / √n⟫_ℝ =
        corr ω a b / n := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, corr,
        signCorr, sum_div]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt hn'.le, mul_comm]
    rw [hinner, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact hω a b hab
  · simp only [rademacherSign]
    split_ifs
    · left; rfl
    · right; rw [neg_div]

end Cslib.MachineLearning.Rademacher
