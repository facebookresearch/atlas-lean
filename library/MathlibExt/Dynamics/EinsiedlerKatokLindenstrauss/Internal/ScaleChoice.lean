/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Exceptions to Littlewood's conjecture: the scale of divergence

For nonnegative coefficients `α` not all zero, the four shear terms at base-two exponent differences
`p, q` and scale `k` are the coefficients multiplied by `2 ^ k`, `2 ^ (2 k - p)`, `2 ^ (k + q - p)`
and `2 ^ (k - q)`, respectively. The *scale* is the largest integer `k` for which all four terms are
at most one (`IsScale`). For `(p, q)` in a rectangle of side `N`, the number `k - p` takes each
value only `O(N)` times, so some pair avoids a small set of values (`exists_good_scale`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

/-- The four sheared coefficients at the diagonal exponents `p`, `q` and the scale `k`. -/
noncomputable def shearSize (α : Fin 4 → ℝ) (p q k : ℤ) : Fin 4 → ℝ :=
  ![(2 : ℝ) ^ k * α 0, (2 : ℝ) ^ (2 * k - p) * α 1, (2 : ℝ) ^ (k + q - p) * α 2,
    (2 : ℝ) ^ (k - q) * α 3]

/-- At the scale `k` the sheared coefficients are at most one, and at `k + 1` one of them exceeds
one. For nonnegative coefficients, `k` is then the largest scale at which they are at most one. -/
def IsScale (α : Fin 4 → ℝ) (p q k : ℤ) : Prop :=
  (∀ i, shearSize α p q k i ≤ 1) ∧ ∃ i, 1 < shearSize α p q (k + 1) i

private theorem zpow_mul_mono {a : ℝ} (ha : 0 ≤ a) {m n : ℤ} (h : m ≤ n) :
    (2 : ℝ) ^ m * a ≤ (2 : ℝ) ^ n * a :=
  mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two h) ha

/-- For nonnegative coefficients the four terms are nondecreasing in their respective exponents. -/
private theorem shearSize_mono {α : Fin 4 → ℝ} (hα : ∀ i, 0 ≤ α i) {p q k p' q' k' : ℤ}
    (h0 : k ≤ k')
    (h1 : 2 * k - p ≤ 2 * k' - p') (h2 : k + q - p ≤ k' + q' - p') (h3 : k - q ≤ k' - q')
    (i : Fin 4) : shearSize α p q k i ≤ shearSize α p' q' k' i := by
  fin_cases i
  · exact zpow_mul_mono (hα 0) h0
  · exact zpow_mul_mono (hα 1) h1
  · exact zpow_mul_mono (hα 2) h2
  · exact zpow_mul_mono (hα 3) h3

private theorem exists_zpow_mul_le_one (a : ℝ) :
    ∃ n : ℕ, ∀ m : ℤ, m ≤ -n → (2 : ℝ) ^ m * a ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  refine ⟨n, fun m hm ↦ ?_⟩
  rcases le_or_gt a 0 with ha | ha
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha).trans zero_le_one
  have h1 : (a : ℝ) < 2 ^ n := hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  calc (2 : ℝ) ^ m * a ≤ (2 : ℝ) ^ (-n : ℤ) * a := zpow_mul_mono ha.le hm
    _ ≤ (2 : ℝ) ^ (-n : ℤ) * 2 ^ n := mul_le_mul_of_nonneg_left h1.le (by positivity)
    _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

private theorem exists_one_lt_zpow_mul {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ∀ m : ℤ, (n : ℤ) ≤ m → 1 < (2 : ℝ) ^ m * a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
  refine ⟨n, fun m hm ↦ ?_⟩
  have h1 : 1 / a < 2 ^ n := hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  rw [div_lt_iff₀ ha] at h1
  calc (1 : ℝ) < 2 ^ n * a := h1
    _ = (2 : ℝ) ^ (n : ℤ) * a := by rw [zpow_natCast]
    _ ≤ _ := zpow_mul_mono ha.le hm

/-- For nonnegative coefficients that do not all vanish, there is a scale. -/
theorem exists_isScale {α : Fin 4 → ℝ} (hα : ∀ i, 0 ≤ α i) (hne : ∃ i, α i ≠ 0) (p q : ℤ) :
    ∃ k, IsScale α p q k := by
  obtain ⟨n₀, h₀⟩ := exists_zpow_mul_le_one (α 0)
  obtain ⟨n₁, h₁⟩ := exists_zpow_mul_le_one (α 1)
  obtain ⟨n₂, h₂⟩ := exists_zpow_mul_le_one (α 2)
  obtain ⟨n₃, h₃⟩ := exists_zpow_mul_le_one (α 3)
  -- bounded above
  have hbdd : ∃ b : ℤ, ∀ k : ℤ, (∀ i, shearSize α p q k i ≤ 1) → k ≤ b := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨n, hn⟩ := exists_one_lt_zpow_mul (lt_of_le_of_ne (hα i) (Ne.symm hi))
    refine ⟨n + |p| + |q|, fun k hk ↦ ?_⟩
    by_contra! hlt
    have hp := abs_le.1 (le_refl |p|)
    have hq := abs_le.1 (le_refl |q|)
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have h := hk i
    fin_cases i
    · exact absurd h (not_le.2 (hn k (by linarith [abs_nonneg p, abs_nonneg q])))
    · exact absurd h (not_le.2 (hn (2 * k - p) (by linarith [abs_nonneg q])))
    · exact absurd h (not_le.2 (hn (k + q - p) (by linarith)))
    · exact absurd h (not_le.2 (hn (k - q) (by linarith [abs_nonneg p])))
  have hex : ∃ k : ℤ, ∀ i, shearSize α p q k i ≤ 1 := by
    refine ⟨-(n₀ + n₁ + n₂ + n₃ + |p| + |q|), fun i ↦ ?_⟩
    have hp := abs_le.1 (le_refl |p|)
    have hq := abs_le.1 (le_refl |q|)
    have := abs_nonneg p
    have := abs_nonneg q
    have c0 : (0 : ℤ) ≤ n₀ := Int.natCast_nonneg _
    have c1 : (0 : ℤ) ≤ n₁ := Int.natCast_nonneg _
    have c2 : (0 : ℤ) ≤ n₂ := Int.natCast_nonneg _
    have c3 : (0 : ℤ) ≤ n₃ := Int.natCast_nonneg _
    fin_cases i
    · exact h₀ _ (by linarith)
    · exact h₁ _ (by linarith)
    · exact h₂ _ (by linarith)
    · exact h₃ _ (by linarith)
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd ⟨b, hb⟩ hex
  refine ⟨k, hk, ?_⟩
  by_contra! hno
  have := hmax (k + 1) hno
  linarith

/-- If `a ≥ 0`, `2 ^ m * a ≤ 1` and `1 < 2 ^ (n + 1) * a`, then `m ≤ n`. -/
private theorem crossing_unique {a : ℝ} (ha : 0 ≤ a) {m n : ℤ} (h1 : (2 : ℝ) ^ m * a ≤ 1)
    (h2 : 1 < (2 : ℝ) ^ (n + 1) * a) : m ≤ n := by
  by_contra! h
  exact absurd ((zpow_mul_mono ha (by linarith : n + 1 ≤ m)).trans h1) (not_le.2 h2)

/-- **Counting scales.** For `(p, q)` in a rectangle with sides `P`, `Q`, the difference between
the scale and `p` lies in a finite set `B` for at most `(4 |Q| + |P|) |B|` pairs. -/
private theorem card_filter_scale_le {α : Fin 4 → ℝ} (hα : ∀ i, 0 ≤ α i) (P Q B : Finset ℤ)
    {k : ℤ × ℤ → ℤ} (hk : ∀ c ∈ P ×ˢ Q, IsScale α c.1 c.2 (k c)) :
    ((P ×ˢ Q).filter fun c ↦ k c - c.1 ∈ B).card ≤ (4 * Q.card + P.card) * B.card := by
  classical
  set D := (P ×ˢ Q).filter fun c ↦ k c - c.1 ∈ B with hD
  have hDk : ∀ c ∈ D, IsScale α c.1 c.2 (k c) := fun c hc ↦ hk c (Finset.mem_filter.1 hc).1
  have hDP : ∀ c ∈ D, c.1 ∈ P := fun c hc ↦
    (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).1
  have hDQ : ∀ c ∈ D, c.2 ∈ Q := fun c hc ↦
    (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).2
  have hDB : ∀ c ∈ D, k c - c.1 ∈ B := fun c hc ↦ (Finset.mem_filter.1 hc).2
  set S : Fin 4 → Finset (ℤ × ℤ) := fun i ↦
    D.filter fun c ↦ 1 < shearSize α c.1 c.2 (k c + 1) i with hS
  have hcover : D ⊆ Finset.univ.biUnion S := by
    intro c hc
    obtain ⟨i, hi⟩ := (hDk c hc).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hc, hi⟩⟩
  have hSD : ∀ {i c}, c ∈ S i → c ∈ D ∧ 1 < shearSize α c.1 c.2 (k c + 1) i := fun h ↦
    Finset.mem_filter.1 h
  -- the scale is determined by the exponent of the critical coefficient
  have h0 : (S 0).card ≤ Q.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun c ↦ (c.2, k c - c.1)) (fun c hc ↦ ?_) ?_
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hDQ c (hSD hc).1, hDB c (hSD hc).1⟩)
    · intro c hc c' hc' h
      obtain ⟨h1, h2⟩ := hSD (Finset.mem_coe.1 hc)
      obtain ⟨h1', h2'⟩ := hSD (Finset.mem_coe.1 hc')
      have e1 : k c ≤ k c' := crossing_unique (hα 0) ((hDk c h1).1 0) h2'
      have e2 : k c' ≤ k c := crossing_unique (hα 0) ((hDk c' h1').1 0) h2
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by linarith [h.2]) h.1
  have h1 : (S 1).card ≤ Q.card * B.card * 2 := by
    have hcard : (Finset.Ico (0 : ℤ) 2).card = 2 := by simp
    rw [← hcard, ← Finset.card_product, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun c ↦ ((c.2, k c - c.1), (2 * k c - c.1) % 2))
      (fun c hc ↦ ?_) ?_
    · refine Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨hDQ c (hSD hc).1, hDB c (hSD hc).1⟩, Finset.mem_Ico.2 ?_⟩)
      exact ⟨Int.emod_nonneg _ two_ne_zero, Int.emod_lt_of_pos _ two_pos⟩
    · intro c hc c' hc' h
      obtain ⟨h1, h2⟩ := hSD (Finset.mem_coe.1 hc)
      obtain ⟨h1', h2'⟩ := hSD (Finset.mem_coe.1 hc')
      have r : ∀ c : ℤ × ℤ, 2 * (k c + 1) - c.1 = (2 * k c - c.1 + 1) + 1 := fun c ↦ by ring
      have h3 : (1 : ℝ) < (2 : ℝ) ^ ((2 * k c - c.1 + 1) + 1) * α 1 := by rw [← r c]; exact h2
      have h3' : (1 : ℝ) < (2 : ℝ) ^ ((2 * k c' - c'.1 + 1) + 1) * α 1 := by
        rw [← r c']; exact h2'
      have e1 := crossing_unique (hα 1) ((hDk c h1).1 1) h3'
      have e2 := crossing_unique (hα 1) ((hDk c' h1').1 1) h3
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨hq, hl⟩, hm⟩ := h
      exact Prod.ext (by omega) hq
  have h2 : (S 2).card ≤ P.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun c ↦ (c.1, k c - c.1)) (fun c hc ↦ ?_) ?_
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hDP c (hSD hc).1, hDB c (hSD hc).1⟩)
    · intro c hc c' hc' h
      obtain ⟨h1, h2⟩ := hSD (Finset.mem_coe.1 hc)
      obtain ⟨h1', h2'⟩ := hSD (Finset.mem_coe.1 hc')
      have r : ∀ c : ℤ × ℤ, k c + 1 + c.2 - c.1 = (k c + c.2 - c.1) + 1 := fun c ↦ by ring
      have h3 : (1 : ℝ) < (2 : ℝ) ^ ((k c + c.2 - c.1) + 1) * α 2 := by rw [← r c]; exact h2
      have h3' : (1 : ℝ) < (2 : ℝ) ^ ((k c' + c'.2 - c'.1) + 1) * α 2 := by
        rw [← r c']; exact h2'
      have e1 := crossing_unique (hα 2) ((hDk c h1).1 2) h3'
      have e2 := crossing_unique (hα 2) ((hDk c' h1').1 2) h3
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by linarith [h.1, h.2])
  have h3 : (S 3).card ≤ Q.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun c ↦ (c.2, k c - c.1)) (fun c hc ↦ ?_) ?_
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hDQ c (hSD hc).1, hDB c (hSD hc).1⟩)
    · intro c hc c' hc' h
      obtain ⟨h1, h2⟩ := hSD (Finset.mem_coe.1 hc)
      obtain ⟨h1', h2'⟩ := hSD (Finset.mem_coe.1 hc')
      have r : ∀ c : ℤ × ℤ, k c + 1 - c.2 = (k c - c.2) + 1 := fun c ↦ by ring
      have h3 : (1 : ℝ) < (2 : ℝ) ^ ((k c - c.2) + 1) * α 3 := by rw [← r c]; exact h2
      have h3' : (1 : ℝ) < (2 : ℝ) ^ ((k c' - c'.2) + 1) * α 3 := by rw [← r c']; exact h2'
      have e1 := crossing_unique (hα 3) ((hDk c h1).1 3) h3'
      have e2 := crossing_unique (hα 3) ((hDk c' h1').1 3) h3
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by linarith [h.1, h.2]) h.1
  calc D.card ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hcover
    _ ≤ ∑ i, (S i).card := Finset.card_biUnion_le
    _ = (S 0).card + (S 1).card + (S 2).card + (S 3).card := Fin.sum_univ_four _
    _ ≤ Q.card * B.card + Q.card * B.card * 2 + P.card * B.card + Q.card * B.card := by
        gcongr
    _ = (4 * Q.card + P.card) * B.card := by ring

/-- For nonnegative coefficients and `N ≥ 0`, if `-2 N ≤ p ≤ q ≤ 0`, then a scale `k` at `(p, q)`
and a scale `M` at `(0, 0)` satisfy `M - 2 N ≤ k ≤ M`. -/
private theorem isScale_bounds {α : Fin 4 → ℝ} (hα : ∀ i, 0 ≤ α i) {M k p q N : ℤ} (hN : 0 ≤ N)
    (hM : IsScale α 0 0 M) (hk : IsScale α p q k) (hp : -(2 * N) ≤ p) (hpq : p ≤ q)
    (hq : q ≤ 0) : M - 2 * N ≤ k ∧ k ≤ M := by
  constructor
  · by_contra! h
    obtain ⟨i, hi⟩ := hk.2
    refine absurd hi (not_lt.2 ((shearSize_mono hα (p' := 0) (q' := 0) (k' := M)
      ?_ ?_ ?_ ?_ i).trans (hM.1 i))) <;> linarith
  · by_contra! h
    obtain ⟨i, hi⟩ := hM.2
    refine absurd hi (not_lt.2 ((shearSize_mono hα (p' := p) (q' := q) (k' := k)
      ?_ ?_ ?_ ?_ i).trans (hk.1 i))) <;> linarith

/-- If the coefficients are nonnegative and at most `2 ^ (-2 m)`, the scale at `p = q = 0` is at
least `m`. -/
theorem le_of_isScale {α : Fin 4 → ℝ} (hα : ∀ i, 0 ≤ α i) {M : ℤ} (hM : IsScale α 0 0 M) {m : ℕ}
    (h : ∀ i, α i ≤ ((2 : ℝ) ^ (2 * m))⁻¹) : (m : ℤ) ≤ M := by
  by_contra! hlt
  obtain ⟨i, hi⟩ := hM.2
  refine absurd hi (not_lt.2 ((shearSize_mono hα (p' := 0) (q' := 0) (k' := m) (by linarith)
    (by linarith) (by linarith) (by linarith) i).trans ?_))
  have key : ∀ n : ℤ, n ≤ 2 * m → ∀ i, (2 : ℝ) ^ n * α i ≤ 1 := by
    intro n hn i
    calc (2 : ℝ) ^ n * α i ≤ (2 : ℝ) ^ ((2 * m : ℕ) : ℤ) * ((2 : ℝ) ^ (2 * m))⁻¹ :=
          mul_le_mul (zpow_le_zpow_right₀ one_le_two (by push_cast; exact hn)) (h i) (hα i)
            (by positivity)
      _ = 1 := by rw [zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  fin_cases i
  · exact key _ (by linarith) 0
  · exact key _ (by linarith) 1
  · exact key _ (by linarith) 2
  · exact key _ (by linarith) 3

/-- **Selecting a scale.** Let `M` be the scale at `p = q = 0` of nonnegative coefficients that do
not all vanish, and let `N ≥ 1` be a natural number with `8 N ≤ M ≤ 15 N`. Let `U` and `V` each
contain at most `N ^ 2 / 16` of the pairs `(m, l)` of natural numbers with `m < 2 N` and `l < N`,
and `W` at most one in 600 of the natural numbers below `2 M`. Then some pair `(m, l)` outside `U`
and `V`, with `N ≤ m < 2 N` and `l < N`, has at `p = -m`, `q = -l` a scale `k ≥ M - 2 N` with
`k + m ∉ W`. -/
theorem exists_good_scale {α : Fin 4 → ℝ} (hα : ∀ i, 0 ≤ α i) (hne : ∃ i, α i ≠ 0) {M : ℤ} {N : ℕ}
    (hN : 1 ≤ N) (hNM : 8 * (N : ℤ) ≤ M) (hMN : M ≤ 15 * N) (hM : IsScale α 0 0 M)
    {U V : Set (ℕ × ℕ)} {W : Set ℕ}
    (hU : ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (2 * N), U.indicator (fun _ ↦ (1 : ℝ)) (m, l) ≤
      (N : ℝ) ^ 2 / 16)
    (hV : ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (2 * N), V.indicator (fun _ ↦ (1 : ℝ)) (m, l) ≤
      (N : ℝ) ^ 2 / 16)
    (hW : ∑ n ∈ Finset.range (2 * M).toNat, W.indicator (fun _ ↦ (1 : ℝ)) n ≤ 2 * M / 600) :
    ∃ m l : ℕ, ∃ k : ℤ, l < N ∧ N ≤ m ∧ m < 2 * N ∧ IsScale α (-m) (-l) k ∧ M - 2 * N ≤ k ∧
      (m, l) ∉ U ∧ (m, l) ∉ V ∧ (k + m).toNat ∉ W := by
  classical
  by_contra! hno
  choose k hk using fun c : ℤ × ℤ ↦ exists_isScale hα hne c.1 c.2
  set D : Finset (ℕ × ℕ) := Finset.Ico N (2 * N) ×ˢ Finset.range N with hD
  set Bd : Finset ℤ := ((Finset.range (2 * M).toNat).filter (· ∈ W)).image (Nat.cast : ℕ → ℤ)
    with hBd
  set P : Finset ℤ := (Finset.Ico N (2 * N)).image fun m : ℕ ↦ -(m : ℤ) with hP
  set Q : Finset ℤ := (Finset.range N).image fun l : ℕ ↦ -(l : ℤ) with hQ
  have hPc : P.card ≤ N := Finset.card_image_le.trans (by rw [Nat.card_Ico]; omega)
  have hQc : Q.card ≤ N := Finset.card_image_le.trans (by rw [Finset.card_range])
  have hDc : D.card = N * N := by
    rw [hD, Finset.card_product, Nat.card_Ico, Finset.card_range]
    congr 1
    omega
  have hN' : (1 : ℤ) ≤ N := by exact_mod_cast hN
  -- each pair is excluded for one of three reasons
  have hcover : D ⊆ (D.filter (· ∈ U) ∪ D.filter (· ∈ V)) ∪
      D.filter fun c ↦ k (-(c.1 : ℤ), -(c.2 : ℤ)) + c.1 ∈ Bd := by
    rintro ⟨m, l⟩ hc
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    have h5 := Finset.mem_range.1 h2
    simp only at h3 h4 h5
    have h3' : (N : ℤ) ≤ m := by exact_mod_cast h3
    have h4' : (m : ℤ) < 2 * N := by exact_mod_cast h4
    have h5' : (l : ℤ) < N := by exact_mod_cast h5
    have hl0 : (0 : ℤ) ≤ l := Int.natCast_nonneg l
    have hs := hk (-(m : ℤ), -(l : ℤ))
    obtain ⟨hb1, hb2⟩ := isScale_bounds hα (N := N) (by linarith) hM hs (by linarith) (by linarith)
      (by linarith)
    by_cases hU' : (m, l) ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, hU'⟩))
    by_cases hV' : (m, l) ∈ V
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, hV'⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, ?_⟩)
    have hW' := hno m l _ h5 h3 h4 hs hb1 hU' hV'
    refine Finset.mem_image.2 ⟨(k (-(m : ℤ), -(l : ℤ)) + m).toNat, Finset.mem_filter.2
      ⟨Finset.mem_range.2 ?_, hW'⟩, ?_⟩
    · omega
    · exact Int.toNat_of_nonneg (by linarith)
  have hsum : ∀ {S : Set (ℕ × ℕ)}, ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range (2 * N),
      S.indicator (fun _ ↦ (1 : ℝ)) (m, l) ≤ (N : ℝ) ^ 2 / 16 →
      ((D.filter (· ∈ S)).card : ℝ) ≤ (N : ℝ) ^ 2 / 16 := by
    intro S hS
    refine le_trans ?_ hS
    have h1 : ((D.filter (· ∈ S)).card : ℝ) = ∑ c ∈ D, S.indicator (fun _ ↦ (1 : ℝ)) c := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : c ∈ S <;> simp [h]
    rw [h1, hD, Finset.sum_product_right]
    refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
      fun m _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hm).2
  have hBdc : (Bd.card : ℝ) ≤ 2 * M / 600 := by
    refine le_trans ?_ hW
    have h1 : ∑ n ∈ Finset.range (2 * M).toNat, W.indicator (fun _ ↦ (1 : ℝ)) n =
        (((Finset.range (2 * M).toNat).filter (· ∈ W)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases h : c ∈ W <;> simp [h]
    rw [h1]
    exact_mod_cast Finset.card_image_le
  have h3 : ((D.filter fun c ↦ k (-(c.1 : ℤ), -(c.2 : ℤ)) + c.1 ∈ Bd).card : ℝ) ≤
      5 * N * Bd.card := by
    have h4 := card_filter_scale_le hα P Q Bd (k := k) fun c _ ↦ hk c
    have h5 : (D.filter fun c ↦ k (-(c.1 : ℤ), -(c.2 : ℤ)) + c.1 ∈ Bd).card ≤
        ((P ×ˢ Q).filter fun c ↦ k c - c.1 ∈ Bd).card := by
      refine Finset.card_le_card_of_injOn (fun c ↦ (-(c.1 : ℤ), -(c.2 : ℤ))) (fun c hc ↦ ?_) ?_
      · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
        obtain ⟨h8, h9⟩ := Finset.mem_product.1 h6
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ h8, Finset.mem_image_of_mem _ h9⟩, ?_⟩)
        simpa only [sub_neg_eq_add] using h7
      · intro c _ c' _ h
        simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj] at h
        exact Prod.ext h.1 h.2
    have h6 : (4 * Q.card + P.card) * Bd.card ≤ 5 * N * Bd.card :=
      Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h5.trans (h4.trans h6)
  have hcard : (N : ℝ) * N ≤ (N : ℝ) ^ 2 / 16 + (N : ℝ) ^ 2 / 16 + 5 * N * Bd.card := by
    have h4 : (D.card : ℝ) ≤ (D.filter (· ∈ U)).card + (D.filter (· ∈ V)).card +
        (D.filter fun c ↦ k (-(c.1 : ℤ), -(c.2 : ℤ)) + c.1 ∈ Bd).card := by
      exact_mod_cast (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [hDc] at h4
    push_cast at h4
    linarith [hsum hU, hsum hV]
  have hMN' : (M : ℝ) ≤ 15 * N := by exact_mod_cast hMN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h5 : (Bd.card : ℝ) ≤ N / 20 := by linarith
  have h6 : 5 * (N : ℝ) * Bd.card ≤ 5 * N * (N / 20) := mul_le_mul_of_nonneg_left h5 (by positivity)
  nlinarith

/-- Let three points of `[-1, 1]` be at distance at least `ρ > 0` from each other. If
`c₀ + c₁ s - c₂ s ^ 2` is less than `ρ ^ 2 / 32` in absolute value at each of them, then
`|c₁| ≤ 1 / 2` and `|c₂| ≤ 1 / 4`. -/
theorem coeff_le_of_three {ρ c₀ c₁ c₂ : ℝ} (hρ : 0 < ρ) {s : Fin 3 → ℝ} (hs : ∀ a, |s a| ≤ 1)
    (hsep : ∀ a b, a ≠ b → ρ ≤ |s a - s b|)
    (h : ∀ a, |c₀ + c₁ * s a - c₂ * s a ^ 2| < ρ ^ 2 / 32) : 2 * |c₁| ≤ 1 ∧ 4 * |c₂| ≤ 1 := by
  -- divided differences
  have hdiff : ∀ a b, a ≠ b → |c₁ - c₂ * (s a + s b)| ≤ ρ / 16 := by
    intro a b hab
    have h1 : (s a - s b) * (c₁ - c₂ * (s a + s b)) =
        (c₀ + c₁ * s a - c₂ * s a ^ 2) - (c₀ + c₁ * s b - c₂ * s b ^ 2) := by ring
    have h2 : |s a - s b| * |c₁ - c₂ * (s a + s b)| ≤ ρ ^ 2 / 16 := by
      rw [← abs_mul, h1]
      refine (abs_sub _ _).trans ?_
      linarith [h a, h b]
    have h3 : ρ * |c₁ - c₂ * (s a + s b)| ≤ ρ * (ρ / 16) := by
      calc ρ * |c₁ - c₂ * (s a + s b)| ≤ |s a - s b| * |c₁ - c₂ * (s a + s b)| :=
            mul_le_mul_of_nonneg_right (hsep a b hab) (abs_nonneg _)
        _ ≤ ρ ^ 2 / 16 := h2
        _ = ρ * (ρ / 16) := by ring
    exact le_of_mul_le_mul_left h3 hρ
  have h01 := hdiff 0 1 (by decide)
  have h02 := hdiff 0 2 (by decide)
  have h12 := hsep 1 2 (by decide)
  have hρ2 : ρ ≤ 2 := by
    refine h12.trans ((abs_sub _ _).trans ?_)
    linarith [hs 1, hs 2]
  have hc2 : |c₂| ≤ 1 / 8 := by
    have h1 : (s 1 - s 2) * c₂ = (c₁ - c₂ * (s 0 + s 2)) - (c₁ - c₂ * (s 0 + s 1)) := by ring
    have h2 : |s 1 - s 2| * |c₂| ≤ ρ / 8 := by
      rw [← abs_mul, h1]
      refine (abs_sub _ _).trans ?_
      linarith
    have h3 : ρ * |c₂| ≤ ρ * (1 / 8) := by
      calc ρ * |c₂| ≤ |s 1 - s 2| * |c₂| := mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
        _ ≤ ρ * (1 / 8) := by linarith
    exact le_of_mul_le_mul_left h3 hρ
  constructor
  · have h1 : c₁ = (c₁ - c₂ * (s 0 + s 1)) + c₂ * (s 0 + s 1) := by ring
    have h2 : |c₁| ≤ ρ / 16 + 1 / 8 * 2 := by
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add h01 ?_)
      rw [abs_mul]
      refine mul_le_mul hc2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
      linarith [hs 0, hs 1]
    linarith
  · linarith

/-- Let two points of `[-1, 1]` be at distance at least `ρ > 0`. If `c₀ + c₁ s` is less than
`ρ ^ 2 / 32` in absolute value at both, then `|c₁| ≤ 1 / 2`. -/
theorem slope_le_of_two {ρ c₀ c₁ s s' : ℝ} (hρ : 0 < ρ) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (hsep : ρ ≤ |s - s'|) (h : |c₀ + c₁ * s| < ρ ^ 2 / 32) (h' : |c₀ + c₁ * s'| < ρ ^ 2 / 32) :
    2 * |c₁| ≤ 1 := by
  have hρ2 : ρ ≤ 2 := by
    refine hsep.trans ((abs_sub _ _).trans ?_)
    linarith
  have h1 : (s - s') * c₁ = (c₀ + c₁ * s) - (c₀ + c₁ * s') := by ring
  have h2 : |s - s'| * |c₁| ≤ ρ ^ 2 / 16 := by
    rw [← abs_mul, h1]
    refine (abs_sub _ _).trans ?_
    linarith
  have h3 : ρ * |c₁| ≤ ρ * (ρ / 16) := by
    calc ρ * |c₁| ≤ |s - s'| * |c₁| := mul_le_mul_of_nonneg_right hsep (abs_nonneg _)
      _ ≤ ρ * (ρ / 16) := by rw [show ρ * (ρ / 16) = ρ ^ 2 / 16 by ring]; exact h2
  have h4 := le_of_mul_le_mul_left h3 hρ
  linarith

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
