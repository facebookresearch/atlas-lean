/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import MathlibExt.Combinatorics.Additive.Szemeredi
import Mathlib.Tactic

/-!
# Varnavides's theorem and the weighted Szemerédi theorem

This file upgrades the existence statement of Szemerédi's theorem to a counting statement.

* `varnavides_nat`: for all `N ≥ N₀`, a set `A ⊆ {0, …, N - 1}` with `|A| ≥ δ N` contains at
  least `c N²` arithmetic progressions `a, a + d, …, a + (k - 1) d` with `0 ≤ a < N` and
  `1 ≤ d < N`, for constants `c > 0` and `N₀` depending only on `k` and `δ`.
* `weighted_szemeredi`: for all `N ≥ N₀` and `f : ℤ/Nℤ → [0, 1]` with mean at least `δ`, the
  average of `∏_{j < k} f (x + j d)` over `x, d ∈ ℤ/Nℤ` is at least `c`, for constants `c > 0`
  and `N₀` depending only on `k` and `δ`.

## Proof

Szemerédi's theorem applied with density `δ / 4` gives a length `M`. For each step `r` up to a
small multiple of `N`, at least `δ N / 2` of the progressions `a, a + r, …, a + (M - 1) r`
inside `{0, …, N - 1}` meet `A` in at least `δ M / 4` points, so each contains a nontrivial
`k`-term progression in `A`. A progression of `A` arises from at most `M²` such pairs `(a, r)`,
which gives the quadratic count. The weighted statement follows by applying the counting
statement to the set where `f ≥ δ / 2`.

## Sources

* P. Varnavides, *On certain sets of positive density*, J. London Math. Soc. 34 (1959) 358–360.
* D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014) 257–291; Theorem 4.1 in the numbering of arXiv:1403.2957v2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Additive.Varnavides

open scoped BigOperators Finset

/-- The number of `t < L` with `a + t * r ∈ A`. -/
private def blockCount (A : Finset ℕ) (L a r : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => a + t * r ∈ A).card

/-- The starting points `a` whose block `a, a + r, …, a + (L - 1) r` lies below `N` and meets
`A` in at least `δ L / 4` points. -/
private noncomputable def goodSet (A : Finset ℕ) (δ : ℝ) (L N r : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun a =>
    a + (L - 1) * r < N ∧ δ / 4 * (L : ℝ) ≤ (blockCount A L a r : ℝ)

private theorem card_le_shift_card_add (A : Finset ℕ) {N : ℕ} (hA : A ⊆ Finset.range N)
    (D s : ℕ) (hs : s ≤ D) :
    A.card ≤ ((Finset.range (N - D)).filter fun a => a + s ∈ A).card + 2 * D := by
  have hsub : A ⊆ (((Finset.range (N - D)).filter fun a => a + s ∈ A).image (· + s)) ∪
      (Finset.range s ∪ Finset.Ico (N - D) N) := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    by_cases h1 : x < s
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr h1))
    · by_cases h2 : N - D ≤ x
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨h2, hxN⟩))
      · refine Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x - s, ?_, (show x - s + s = x by omega)⟩)
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  calc A.card ≤ _ := Finset.card_le_card hsub
    _ ≤ (((Finset.range (N - D)).filter fun a => a + s ∈ A).image (· + s)).card +
          (Finset.range s ∪ Finset.Ico (N - D) N).card := Finset.card_union_le _ _
    _ ≤ ((Finset.range (N - D)).filter fun a => a + s ∈ A).card +
          ((Finset.range s).card + (Finset.Ico (N - D) N).card) :=
        Nat.add_le_add Finset.card_image_le (Finset.card_union_le _ _)
    _ ≤ _ := by simp only [Finset.card_range, Nat.card_Ico]; omega

private theorem card_mul_le_sum_blockCount (A : Finset ℕ) {N : ℕ} (hA : A ⊆ Finset.range N)
    (L r : ℕ) :
    L * A.card ≤ (∑ a ∈ Finset.range (N - (L - 1) * r), blockCount A L a r) +
      L * (2 * ((L - 1) * r)) := by
  have hcomm : ∑ a ∈ Finset.range (N - (L - 1) * r), blockCount A L a r =
      ∑ t ∈ Finset.range L,
        ((Finset.range (N - (L - 1) * r)).filter fun a => a + t * r ∈ A).card := by
    simp only [blockCount, Finset.card_filter]
    exact Finset.sum_comm
  rw [hcomm]
  calc L * A.card = ∑ _t ∈ Finset.range L, A.card := by simp
    _ ≤ ∑ t ∈ Finset.range L,
        (((Finset.range (N - (L - 1) * r)).filter fun a => a + t * r ∈ A).card +
          2 * ((L - 1) * r)) := by
      apply Finset.sum_le_sum
      intro t ht
      apply card_le_shift_card_add A hA
      have := Finset.mem_range.mp ht
      exact Nat.mul_le_mul_right r (by omega)
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem sum_le_card_filter {ι : Type*} (s : Finset ι) (c : ι → ℝ) (L θ : ℝ)
    (hθ : 0 ≤ θ) (hc : ∀ i ∈ s, c i ≤ L) :
    ∑ i ∈ s, c i ≤ L * ((s.filter fun i => θ ≤ c i).card : ℝ) + θ * (s.card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => θ ≤ c i)]
  have h1 := Finset.sum_le_card_nsmul (s.filter fun i => θ ≤ c i) c L
    (fun i hi => hc i (Finset.mem_filter.mp hi).1)
  have h2 := Finset.sum_le_card_nsmul (s.filter fun i => ¬θ ≤ c i) c θ
    (fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2))
  rw [nsmul_eq_mul] at h1 h2
  have h3 : ((s.filter fun i => ¬θ ≤ c i).card : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  nlinarith [mul_le_mul_of_nonneg_right h3 hθ]

private theorem good_card {N L r : ℕ} {δ : ℝ} (hδ : 0 < δ) (hL : 0 < L) (A : Finset ℕ)
    (hA : A ⊆ Finset.range N) (hden : δ * (N : ℝ) ≤ (A.card : ℝ))
    (hloss : 8 * (((L - 1) * r : ℕ) : ℝ) ≤ δ * (N : ℝ)) :
    δ / 2 * (N : ℝ) ≤ ((goodSet A δ L N r).card : ℝ) := by
  have hset : goodSet A δ L N r =
      (Finset.range (N - (L - 1) * r)).filter
        fun a => δ / 4 * (L : ℝ) ≤ (blockCount A L a r : ℝ) := by
    ext a
    simp only [goodSet, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega, h2⟩
  rw [hset]
  have hcount := card_mul_le_sum_blockCount A hA L r
  have hcountR : (L : ℝ) * (A.card : ℝ) ≤
      (∑ a ∈ Finset.range (N - (L - 1) * r), (blockCount A L a r : ℝ)) +
        (L : ℝ) * (2 * (((L - 1) * r : ℕ) : ℝ)) := by
    exact_mod_cast hcount
  have hle : ∀ a ∈ Finset.range (N - (L - 1) * r), (blockCount A L a r : ℝ) ≤ (L : ℝ) := by
    intro a _
    have : blockCount A L a r ≤ L := by
      unfold blockCount
      simpa using Finset.card_filter_le (Finset.range L) (fun t => a + t * r ∈ A)
    exact_mod_cast this
  have hsum : ∑ a ∈ Finset.range (N - (L - 1) * r), (blockCount A L a r : ℝ) ≤
      (L : ℝ) * (((Finset.range (N - (L - 1) * r)).filter
        fun a => δ / 4 * (L : ℝ) ≤ (blockCount A L a r : ℝ)).card : ℝ) +
      δ / 4 * (L : ℝ) * ((Finset.range (N - (L - 1) * r)).card : ℝ) :=
    sum_le_card_filter _ (fun a => (blockCount A L a r : ℝ)) (L : ℝ) (δ / 4 * (L : ℝ))
      (by positivity) hle
  have hcardR : ((Finset.range (N - (L - 1) * r)).card : ℝ) ≤ (N : ℝ) := by
    rw [Finset.card_range]
    exact_mod_cast Nat.sub_le N _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have key : (L : ℝ) * (δ / 2 * (N : ℝ)) ≤ (L : ℝ) *
      (((Finset.range (N - (L - 1) * r)).filter
        fun a => δ / 4 * (L : ℝ) ≤ (blockCount A L a r : ℝ)).card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hcardR (by positivity : (0 : ℝ) ≤ δ / 4 * L),
      mul_le_mul_of_nonneg_left hden hLpos.le, mul_le_mul_of_nonneg_left hloss hLpos.le]
  exact le_of_mul_le_mul_left key hLpos

private theorem exists_block_ap {k L Msz : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hL2 : 2 ≤ L)
    (hML : Msz ≤ L)
    (hsz : ∀ n : ℕ, Msz ≤ n → ∀ B : Finset ℕ, B ⊆ Finset.range n →
      δ / 4 * (n : ℝ) ≤ (B.card : ℝ) → ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B)
    (A : Finset ℕ) (a r : ℕ) (hgood : δ / 4 * (L : ℝ) ≤ (blockCount A L a r : ℝ)) :
    ∃ t₀ s : ℕ, t₀ < L ∧ 1 ≤ s ∧ s < L ∧ ∀ i : ℕ, i < k → a + (t₀ + i * s) * r ∈ A := by
  obtain ⟨t₀, d, hd, hap⟩ := hsz L hML ((Finset.range L).filter fun t => a + t * r ∈ A)
    (Finset.filter_subset _ _) hgood
  have hmem : ∀ i, i < k → t₀ + i * d < L ∧ a + (t₀ + i * d) * r ∈ A := by
    intro i hi
    have := hap i hi
    rw [Finset.mem_filter, Finset.mem_range] at this
    exact this
  have ht₀ : t₀ < L := by simpa using (hmem 0 (by omega)).1
  by_cases hk1 : k = 1
  · refine ⟨t₀, 1, ht₀, le_refl 1, by omega, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using (hmem 0 (by omega)).2
  · have hd' : t₀ + 1 * d < L := (hmem 1 (by omega)).1
    exact ⟨t₀, d, ht₀, hd, by omega, fun i hi => (hmem i hi).2⟩

/--
**Varnavides's theorem.** For every natural number $k \ge 1$ and every real number $\delta > 0$
there are a constant $c > 0$ and a natural number $N_0$ such that for every $N \ge N_0$, every set
$A \subseteq \{0, 1, \dots, N - 1\}$ with $\delta N \le |A|$ contains at least $c N^2$ arithmetic
progressions of length $k$: pairs $(a, d)$ with $0 \le a < N$, $1 \le d < N$ and $a + i d \in A$
for all $i < k$.

Source: P. Varnavides, J. London Math. Soc. 34 (1959) 358–360; see also the proof of Theorem 4.1
of Conlon, Fox and Zhao, arXiv:1403.2957v2.
-/
public theorem varnavides_nat (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      δ * (N : ℝ) ≤ (A.card : ℝ) →
      c * (N : ℝ) ^ 2 ≤ ((((Finset.range N) ×ˢ (Finset.Ico 1 N)).filter
        fun p => ∀ i < k, p.1 + i * p.2 ∈ A).card : ℝ) := by
  obtain ⟨Msz, hsz⟩ := MathlibExt.Combinatorics.Additive.SzemerediWanted.szemeredi k
    (by omega) (δ / 4) (by positivity)
  obtain ⟨L, hL2, hML⟩ : ∃ L : ℕ, 2 ≤ L ∧ Msz ≤ L :=
    ⟨max Msz 2, le_max_right _ _, le_max_left _ _⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (16 * (L : ℝ) / δ)
  refine ⟨δ ^ 2 / (32 * (L : ℝ) ^ 3), by positivity, N₀, ?_⟩
  intro N hN A hA hden
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = ((Finset.range N) ×ˢ (Finset.Ico 1 N)).filter
      fun p => ∀ i < k, p.1 + i * p.2 ∈ A := ⟨_, rfl⟩
  rw [← hT]
  have hNR : 16 * (L : ℝ) / δ ≤ N := hN₀.trans (by exact_mod_cast hN)
  have hx0 : 0 ≤ δ * (N : ℝ) / (8 * (L : ℝ)) := by positivity
  obtain ⟨R, hRle, hRlt⟩ : ∃ R : ℕ, (R : ℝ) ≤ δ * (N : ℝ) / (8 * (L : ℝ)) ∧
      δ * (N : ℝ) / (8 * (L : ℝ)) < (R : ℝ) + 1 :=
    ⟨⌊δ * (N : ℝ) / (8 * (L : ℝ))⌋₊, Nat.floor_le hx0, Nat.lt_floor_add_one _⟩
  have hRlow : δ * (N : ℝ) / (16 * (L : ℝ)) ≤ (R : ℝ) := by
    have h1 : 1 ≤ δ * (N : ℝ) / (16 * (L : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ] at hNR
      linarith
    have h2 : δ * (N : ℝ) / (8 * (L : ℝ)) = 2 * (δ * (N : ℝ) / (16 * (L : ℝ))) := by
      field_simp
      ring
    linarith
  have hG : ∀ r ∈ Finset.Icc 1 R, δ / 2 * (N : ℝ) ≤ ((goodSet A δ L N r).card : ℝ) := by
    intro r hr
    have hrR : r ≤ R := (Finset.mem_Icc.mp hr).2
    apply good_card hδ (by omega) A hA hden
    have h1 : (((L - 1) * r : ℕ) : ℝ) ≤ (L : ℝ) * (R : ℝ) := by
      have : (L - 1) * r ≤ L * R := Nat.mul_le_mul (Nat.sub_le L 1) hrR
      exact_mod_cast this
    have h2 : (L : ℝ) * (R : ℝ) * 8 ≤ δ * N := by
      rw [le_div_iff₀ (by positivity)] at hRle
      linarith
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset (Σ _ : ℕ, ℕ), S = (Finset.Icc 1 R).sigma
      (fun r => goodSet A δ L N r) := ⟨_, rfl⟩
  have hSlow : (R : ℝ) * (δ / 2 * (N : ℝ)) ≤ (S.card : ℝ) := by
    rw [hS, Finset.card_sigma]
    push_cast
    have := Finset.card_nsmul_le_sum (Finset.Icc 1 R) (fun r => ((goodSet A δ L N r).card : ℝ))
      (δ / 2 * (N : ℝ)) hG
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this
  let back : (ℕ × ℕ) × (ℕ × ℕ) → (Σ _ : ℕ, ℕ) := fun q =>
    ⟨q.1.2 / q.2.1, q.1.1 - q.2.2 * (q.1.2 / q.2.1)⟩
  have hsurj : Set.SurjOn back (T ×ˢ ((Finset.Ico 1 L) ×ˢ (Finset.range L)) : Finset _) S := by
    rintro ⟨r, a⟩ hx
    rw [Finset.mem_coe, hS, Finset.mem_sigma] at hx
    obtain ⟨hr, ha⟩ := hx
    simp only [goodSet, Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨_, haD, hgood⟩ := ha
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨t₀, s, ht₀, hs1, hsL, hap⟩ := exists_block_ap hk hL2 hML hsz A a r hgood
    refine (Set.mem_image _ _ _).mpr ⟨((a + t₀ * r, s * r), (s, t₀)), ?_, ?_⟩
    · have ht₀r : t₀ * r ≤ (L - 1) * r := Nat.mul_le_mul_right r (by omega)
      have hsr : s * r ≤ (L - 1) * r := Nat.mul_le_mul_right r (by omega)
      have hsr1 : 1 ≤ s * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      simp only [Finset.mem_coe, Finset.mem_product, hT, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ico]
      refine ⟨⟨⟨by omega, hsr1, by omega⟩, ?_⟩, ⟨hs1, hsL⟩, ht₀⟩
      intro i hi
      have heq : a + t₀ * r + i * (s * r) = a + (t₀ + i * s) * r := by ring
      rw [heq]
      exact hap i hi
    · have hdiv : s * r / s = r := Nat.mul_div_cancel_left r (by omega)
      change (⟨s * r / s, a + t₀ * r - t₀ * (s * r / s)⟩ : Σ _ : ℕ, ℕ) = ⟨r, a⟩
      rw [hdiv, Nat.add_sub_cancel]
  have hSle : S.card ≤ (T ×ˢ ((Finset.Ico 1 L) ×ˢ (Finset.range L))).card :=
    Finset.card_le_card_of_surjOn back hsurj
  rw [Finset.card_product, Finset.card_product, Nat.card_Ico, Finset.card_range] at hSle
  have hSleR : (S.card : ℝ) ≤ (T.card : ℝ) * (L : ℝ) ^ 2 := by
    have : S.card ≤ T.card * (L * L) :=
      hSle.trans (Nat.mul_le_mul_left T.card (Nat.mul_le_mul_right L (Nat.sub_le L 1)))
    calc (S.card : ℝ) ≤ ((T.card * (L * L) : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  have hchain : (δ * (N : ℝ) / (16 * (L : ℝ))) * (δ / 2 * (N : ℝ)) ≤
      (T.card : ℝ) * (L : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hRlow (by positivity)).trans (hSlow.trans hSleR)
  have hgoal : δ ^ 2 / (32 * (L : ℝ) ^ 3) * (N : ℝ) ^ 2 =
      (δ * (N : ℝ) / (16 * (L : ℝ))) * (δ / 2 * (N : ℝ)) / (L : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hgoal, div_le_iff₀ (by positivity)]
  exact hchain

private theorem sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (g : ZMod N → ℝ) :
    ∑ x : ZMod N, g x = ∑ n ∈ Finset.range N, g (n : ZMod N) := by
  refine Finset.sum_nbij' ZMod.val (fun n => (n : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro n _
    exact Finset.mem_univ _
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro n hn
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp hn)
  · intro x _
    exact congrArg g (ZMod.natCast_zmod_val x).symm

/--
**Weighted Szemerédi theorem.** For every natural number $k \ge 1$ and every real number
$\delta > 0$ there are a constant $c > 0$ and a natural number $N_0$ such that for every
$N \ge N_0$ and every $f : \mathbb{Z}/N\mathbb{Z} \to [0, 1]$ with $\mathbb{E}_x f(x) \ge \delta$,
$$\mathbb{E}_{x, d \in \mathbb{Z}/N\mathbb{Z}} \prod_{j < k} f(x + j d) \ge c.$$

Proof: apply `varnavides_nat` to the set where $f \ge \delta / 2$; each progression it counts
contributes at least $(\delta / 2)^k$ to the average.

Source: D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, Theorem 4.1 in the
numbering of arXiv:1403.2957v2.
-/
public theorem weighted_szemeredi (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ f : ZMod N → ℝ, (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ 1) → δ ≤ 𝔼 x, f x →
      c ≤ 𝔼 x : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin k, f (x + (j : ℕ) • d) := by
  obtain ⟨c', hc', N₀, hN₀⟩ := varnavides_nat k hk (δ / 2) (by positivity)
  refine ⟨c' * (δ / 2) ^ k, by positivity, N₀, ?_⟩
  intro N _ hN f hf0 hf1 hfδ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ,
      A = (Finset.range N).filter fun n : ℕ => δ / 2 ≤ f (n : ZMod N) := ⟨_, rfl⟩
  have hsumf : (N : ℝ) * δ ≤ ∑ n ∈ Finset.range N, f (n : ZMod N) := by
    rw [← sum_zmod_eq_sum_range N f]
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ hNpos] at hfδ
    linarith
  have hsplit : ∑ n ∈ Finset.range N, f (n : ZMod N) ≤ (A.card : ℝ) + (N : ℝ) * (δ / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun n : ℕ => δ / 2 ≤ f (n : ZMod N)), ← hA]
    have h1 := Finset.sum_le_card_nsmul A (fun n : ℕ => f (n : ZMod N)) 1 (fun n _ => hf1 _)
    have h2 := Finset.sum_le_card_nsmul
      ((Finset.range N).filter fun n : ℕ => ¬δ / 2 ≤ f (n : ZMod N))
      (fun n : ℕ => f (n : ZMod N)) (δ / 2)
      (fun n hn => le_of_lt (not_le.mp (Finset.mem_filter.mp hn).2))
    rw [nsmul_eq_mul, mul_one] at h1
    rw [nsmul_eq_mul] at h2
    have hc : (((Finset.range N).filter fun n : ℕ => ¬δ / 2 ≤ f (n : ZMod N)).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range N).le
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ δ / 2)]
  have hcard : δ / 2 * (N : ℝ) ≤ (A.card : ℝ) := by linarith
  have hAsub : A ⊆ Finset.range N := by
    rw [hA]
    exact Finset.filter_subset _ _
  have hTc := hN₀ N hN A hAsub hcard
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = ((Finset.range N) ×ˢ (Finset.Ico 1 N)).filter
      fun p => ∀ i < k, p.1 + i * p.2 ∈ A := ⟨_, rfl⟩
  rw [← hT] at hTc
  have hterm : ∀ p ∈ T,
      (δ / 2) ^ k ≤ ∏ j : Fin k, f ((p.1 : ZMod N) + (j : ℕ) • (p.2 : ZMod N)) := by
    intro p hp
    rw [hT, Finset.mem_filter] at hp
    have hle : ∏ _j : Fin k, (δ / 2) ≤
        ∏ j : Fin k, f ((p.1 : ZMod N) + (j : ℕ) • (p.2 : ZMod N)) := by
      apply Finset.prod_le_prod₀
      · intro j _
        positivity
      · intro j _
        have hmem := hp.2 (j : ℕ) j.isLt
        rw [hA, Finset.mem_filter] at hmem
        have hcast : (p.1 : ZMod N) + (j : ℕ) • (p.2 : ZMod N) =
            ((p.1 + (j : ℕ) * p.2 : ℕ) : ZMod N) := by
          rw [nsmul_eq_mul]
          push_cast
          ring
        rw [hcast]
        exact hmem.2
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ZMod N), (p.2 : ZMod N))) T := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Ico] at hp hq
    simp only [Prod.mk.injEq] at hpq
    have h1 := congrArg ZMod.val hpq.1
    have h2 := congrArg ZMod.val hpq.2
    rw [ZMod.val_cast_of_lt hp.1.1, ZMod.val_cast_of_lt hq.1.1] at h1
    rw [ZMod.val_cast_of_lt hp.1.2.2, ZMod.val_cast_of_lt hq.1.2.2] at h2
    exact Prod.ext h1 h2
  have hsum : (T.card : ℝ) * (δ / 2) ^ k ≤
      ∑ x : ZMod N, ∑ d : ZMod N, ∏ j : Fin k, f (x + (j : ℕ) • d) := by
    calc (T.card : ℝ) * (δ / 2) ^ k = ∑ _p ∈ T, (δ / 2) ^ k := by simp
      _ ≤ ∑ p ∈ T, ∏ j : Fin k, f ((p.1 : ZMod N) + (j : ℕ) • (p.2 : ZMod N)) :=
        Finset.sum_le_sum hterm
      _ = ∑ q ∈ T.image (fun p : ℕ × ℕ => ((p.1 : ZMod N), (p.2 : ZMod N))),
          ∏ j : Fin k, f (q.1 + (j : ℕ) • q.2) := (Finset.sum_image
          (f := fun q : ZMod N × ZMod N => ∏ j : Fin k, f (q.1 + (j : ℕ) • q.2)) hinj).symm
      _ ≤ ∑ q ∈ (Finset.univ : Finset (ZMod N)) ×ˢ (Finset.univ : Finset (ZMod N)),
          ∏ j : Fin k, f (q.1 + (j : ℕ) • q.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q _
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
        · intro q _ _
          exact Finset.prod_nonneg fun j _ => hf0 _
      _ = ∑ x : ZMod N, ∑ d : ZMod N, ∏ j : Fin k, f (x + (j : ℕ) • d) :=
        Finset.sum_product' _ _ (fun x d => ∏ j : Fin k, f (x + (j : ℕ) • d))
  have hexp : 𝔼 x : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin k, f (x + (j : ℕ) • d) =
      (∑ x : ZMod N, ∑ d : ZMod N, ∏ j : Fin k, f (x + (j : ℕ) • d)) / ((N : ℝ) ^ 2) := by
    simp only [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_div, div_div, sq]
  rw [hexp, le_div_iff₀ (by positivity)]
  calc c' * (δ / 2) ^ k * (N : ℝ) ^ 2 = (c' * (N : ℝ) ^ 2) * (δ / 2) ^ k := by ring
    _ ≤ (T.card : ℝ) * (δ / 2) ^ k := mul_le_mul_of_nonneg_right hTc (by positivity)
    _ ≤ _ := hsum

end MathlibExt.Combinatorics.Additive.Varnavides
