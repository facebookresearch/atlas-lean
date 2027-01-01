/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.Scales

/-!
# Largest non-averaging sets

We encode a segment of a parabola for the lower bound. For the upper bound, apply determinant
growth to a one-dimensional configuration, whose absolute minors are the pairwise distances.

Source: T. F. Bloom, Erdős Problems, Problem #186, https://www.erdosproblems.com/186 (status
SOLVED). UnsolvedMath record UM-30006755 (`EP-186`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The formulation uses the two eventual power bounds rather than a logarithmic limit. Compared
with the formal-conjectures statement `ErdosProblems/186.lean` (no code imported).
-/

namespace MathlibExt.Combinatorics.NonAveragingSetSizeErdosProblem186Wanted

open Filter Finset NonAveraging

@[expose] public section

/-- **Non-averaging sets.** A finite set $A$ of natural numbers is non-averaging if no $a \in A$ is
the arithmetic mean of a nonempty set $S \subseteq A \setminus \{a\}$, that is,
$\sum_{s \in S} s \ne |S| \cdot a$ for every $a \in A$ and every nonempty
$S \subseteq A \setminus \{a\}$.

Equivalently, no element of $A$ is the arithmetic mean of at least two distinct elements of $A$. -/
def IsNonAveraging (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ S ⊆ A.erase a, S.Nonempty → ∑ s ∈ S, s ≠ S.card * a

/-- **Erdős Problem 186 on non-averaging sets.** For every $\varepsilon > 0$ and every sufficiently
large $N$, the largest non-averaging subset of $\{1, \dots, N\}$ has size between
$N^{1/4 - \varepsilon}$ and $N^{1/4 + \varepsilon}$: some non-averaging subset of
$\{1, \dots, N\}$ has at least $N^{1/4 - \varepsilon}$ elements, and every non-averaging subset
of $\{1, \dots, N\}$ has at most $N^{1/4 + \varepsilon}$ elements. In short, the largest
non-averaging subset of $\{1, \dots, N\}$ has size $N^{1/4 + o(1)}$. -/
def nonAveragingMaxSizeQuarterExponent : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsNonAveraging A ∧
      (N : ℝ) ^ ((1 : ℝ) / 4 - ε) ≤ A.card) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsNonAveraging A →
      (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + ε)

end

private def parabola (m j : ℕ) : ℕ := (m ^ 3 + 1) * j + j ^ 2

private lemma para_strict (m : ℕ) : StrictMono (parabola m) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega))
    (Nat.pow_le_pow_left (Nat.le_succ _) _)

private lemma no_average {m j : ℕ} {S : Finset ℕ} (hj : j ≤ m)
    (hs : S ⊆ (Icc 1 m).erase j) (hn : S.Nonempty) :
    ∑ b ∈ S, parabola m b ≠ S.card * parabola m j := by
  intro he
  have hc : S.card ≤ m := by
    simpa [Nat.card_Icc] using card_le_card (hs.trans (erase_subset _ _))
  have hsq : ∑ i ∈ S, i ^ 2 ≤ m ^ 3 := by
    calc
      _ ≤ ∑ _i ∈ S, m ^ 2 := sum_le_sum fun i hi ↦
        Nat.pow_le_pow_left (mem_Icc.mp (mem_of_mem_erase (hs hi))).2 _
      _ = S.card * m ^ 2 := by simp
      _ ≤ m * m ^ 2 := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have hsq' : S.card * j ^ 2 ≤ m ^ 3 := by
    simpa only [show m * m ^ 2 = m ^ 3 by ring] using Nat.mul_le_mul hc (Nat.pow_le_pow_left hj 2)
  have he' : (m ^ 3 + 1) * (∑ i ∈ S, i) + ∑ i ∈ S, i ^ 2 =
      (m ^ 3 + 1) * (S.card * j) + S.card * j ^ 2 := by
    unfold parabola at he
    rw [sum_add_distrib, ← mul_sum, mul_add S.card, mul_left_comm S.card] at he
    exact he
  have h₂ : ∑ i ∈ S, i ^ 2 = S.card * j ^ 2 := by
    have hmod := congrArg (· % (m ^ 3 + 1)) he'
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hsq),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hsq')] using hmod
  rw [h₂] at he'
  have h₁ := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_right_cancel he')
  have h₁' : ∑ i ∈ S, (i : ℤ) = S.card * (j : ℤ) := by
    rw [← Nat.cast_sum, h₁, Nat.cast_mul]
  have h₂' : ∑ i ∈ S, (i : ℤ) ^ 2 = S.card * (j : ℤ) ^ 2 := by exact_mod_cast h₂
  have hp : 0 < ∑ i ∈ S, ((i : ℤ) - j) ^ 2 := by
    apply sum_pos _ hn
    intro i hi
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp (hs hi)).1))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, h₁', h₂'] at hp
  linarith

private lemma para_free (m : ℕ) : IsNonAveraging ((Icc 1 m).image (parabola m)) := by
  intro a ha S hS hn
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  have hi := (para_strict m).injective
  rw [← image_erase hi] at hS
  obtain ⟨T, ht, rfl⟩ := subset_image_iff.mp hS
  rw [sum_image hi.injOn, card_image_of_injective _ hi]
  exact no_average (mem_Icc.mp hj).2 ht (image_nonempty.mp hn)

private lemma lower {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Icc 1 N, IsNonAveraging A ∧ (N : ℝ) ^ ((1 : ℝ) / 4 - ε) ≤ A.card := by
  let η := min (ε / 2) (1 / 8)
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ ε := (min_le_left _ _).trans (by linarith)
  have h₂ : η ≤ 1 / 8 := min_le_right _ _
  have ht := (tendsto_rpow_atTop (show 0 < 4 * η by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop 48)] with N hn hN
  change 48 ≤ (N : ℝ) ^ (4 * η) at hN
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : 0 < (N : ℝ) := by linarith
  let v := (N : ℝ) ^ ((1 : ℝ) / 4 - η)
  have hv : 1 ≤ v := Real.one_le_rpow hn' (by linarith)
  let m := ⌈v⌉₊
  have hm : (m : ℝ) ≤ 2 * v := by unfold m; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ v)]
  have hmax : 3 * m ^ 4 ≤ N := by
    have he : v ^ 4 * (N : ℝ) ^ (4 * η) = N := by
      unfold v
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      push_cast
      rw [show (1 / 4 - η) * 4 + 4 * η = 1 by ring, Real.rpow_one]
    have hpow := pow_le_pow_left₀ (by positivity) hm 4
    have hh : 3 * (m : ℝ) ^ 4 ≤ N := by
      linarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ v ^ 4 by positivity)]
    exact_mod_cast hh
  refine ⟨(Icc 1 m).image (parabola m), ?_, para_free m, ?_⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    refine mem_Icc.mpr ⟨?_, ((para_strict m).monotone hu).trans (le_trans ?_ hmax)⟩
    · unfold parabola
      exact Nat.succ_le_of_lt (by positivity)
    · unfold parabola
      have hm₁ : 1 ≤ m := hl.trans hu
      nlinarith [Nat.pow_le_pow_right hm₁ (show 2 ≤ 4 by decide),
        show m ≤ m ^ 4 by simpa using Nat.pow_le_pow_right hm₁ (show 1 ≤ 4 by decide)]
  · rw [card_image_of_injective _ (para_strict m).injective, Nat.card_Icc, Nat.add_sub_cancel]
    exact (Real.rpow_le_rpow_of_exponent_le hn' (sub_le_sub_left h₁ _)).trans (Nat.le_ceil v)

private lemma line {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hf : IsNonAveraging A)
    (hn : 1 < A.card) : Regular A (fun a (_ : Fin 1) ↦ (a : ℝ)) 1 N := by
  let x (a : ℕ) (_ : Fin 1) : ℝ := a
  have he (t : Fin 2 → ℕ) : (frame x t).det = (t 0 : ℝ) - t 1 := by
    rw [Matrix.det_fin_two]
    have h₀ (a : ℕ) : hom (x a) 0 = (a : ℝ) := Fin.snoc_castSucc (α := fun _ ↦ ℝ) 1 (x a) 0
    have h₁ (a : ℕ) : hom (x a) 1 = 1 := Fin.snoc_last (α := fun _ ↦ ℝ) 1 (x a)
    simp only [frame, Matrix.of_apply, h₀, h₁, mul_one]
  change Regular A x 1 N
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · intro a ha S hS hn he
    apply hf a ha S hS hn
    have ht := congrFun he 0
    simp only [Finset.sum_apply, Pi.sub_apply, x, Pi.zero_apply, sum_sub_distrib, sum_const,
      nsmul_eq_mul, sub_eq_zero] at ht
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum, Nat.cast_mul]
    exact ht
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hn
    refine ⟨![a, b], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [ha, hb]
    · rw [he]
      simpa using sub_ne_zero.mpr (show (a : ℝ) ≠ b by exact_mod_cast hab)
  · intro t _
    exact ⟨(t 0 : ℤ) - t 1, by rw [one_mul, he]; push_cast; rfl⟩
  · intro t ht
    have h (i) : (t i : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp (hA (ht i))).2
    rw [one_mul, he]
    exact abs_le.mpr ⟨by linarith [h 1, Nat.cast_nonneg (α := ℝ) (t 0)],
      by linarith [h 0, Nat.cast_nonneg (α := ℝ) (t 1)]⟩

private lemma upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ A ⊆ Icc 1 N, IsNonAveraging A → (A.card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + ε) := by
  let δ := min (ε / 16) (1 / 400)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε / 16 := min_le_left _ _
  have h₂ : δ ≤ 1 / 400 := min_le_right _ _
  obtain ⟨c, hc, h⟩ := determinant_growth hδ (by linarith)
  let p := exponent δ 1
  have hp : 0 < p := by unfold p exponent; push_cast; linarith
  have hg : 0 < (1 / 4 + ε) * p - 1 := by
    unfold p exponent
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h₂ hε.le]
  have ht := (tendsto_rpow_atTop hg).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop c⁻¹)] with N hn hN
  intro A hA hf
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  by_cases hcard : 1 < A.card
  · have hbound := h 1 le_rfl (by decide) A _ _ _ (line hA hf hcard)
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp).mp
    apply le_of_mul_le_mul_left _ hc
    refine hbound.trans ?_
    change c⁻¹ ≤ (N : ℝ) ^ ((1 / 4 + ε) * p - 1) at hN
    rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_mul (by positivity),
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ hc] at hN
    exact hN
  exact (show (A.card : ℝ) ≤ 1 by exact_mod_cast le_of_not_gt hcard).trans
    (Real.one_le_rpow hn' (by positivity))

/--
**Pham–Zakharov theorem on non-averaging sets.** For every $\varepsilon > 0$ and every
sufficiently large $N$, some non-averaging subset of $\{1, \dots, N\}$ has at least
$N^{1/4 - \varepsilon}$ elements, and every non-averaging subset of $\{1, \dots, N\}$ has at most
$N^{1/4 + \varepsilon}$ elements. Thus the largest non-averaging subset of $\{1, \dots, N\}$ has
size $N^{1/4 + o(1)}$.

Bosznay constructed non-averaging subsets of $\{1, \dots, N\}$ of size $\gg N^{1/4}$, and Pham and
Zakharov proved the matching upper bound $N^{1/4 + o(1)}$.

Source: T. F. Bloom, Erdős Problems, Problem #186, https://www.erdosproblems.com/186 (status
SOLVED); resolution: H. T. Pham and D. Zakharov, Sharp bound for the Erdős-Straus non-averaging set
problem, Geom. Funct. Anal. 35 (2025), 1712-1738, arXiv:2410.14624 (upper bound); Á. P. Bosznay, On
the lower estimation of non-averaging sets, Acta Math. Hungar. 53 (1989), 155-157 (lower bound),
Pham-Zakharov main theorem: the largest non-averaging subset of {1, …, n} has size n^{1/4 + o(1)};
erdosproblems.com/186: N^{1/4} ≪ F(N) ≪ N^{1/4 + o(1)}, https://arxiv.org/abs/2410.14624.
-/
public theorem nonAveragingMaxSizeQuarterExponent_holds : nonAveragingMaxSizeQuarterExponent :=
  fun _ hε ↦ (lower hε).and (upper hε)

end MathlibExt.Combinatorics.NonAveragingSetSizeErdosProblem186Wanted
