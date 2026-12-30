/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.RoughDecay
public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Refinement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Slice

/-!
# Random averaging: Theorem 4.2 and Corollary 4.3 of the paper

`card_averaged_large_le` (Theorem 4.2): for a log-Lipschitz probability mass `f`, the averaged
function `f_{A,p,n}` has `ℓ∞`-norm at most `L / (N √n)` outside a set of proportion
`exp (-M n)` of `A`, with `L` independent of `M`. Proof: Proposition 4.5 for the first
`ℓ = n - q ⌊ε₁ n⌋` steps, then Proposition 4.10 on `q` further blocks of exactly `⌊ε₁ n⌋` steps
each, where `ε₁ = κ / q` and `(1 - p + ε / 2) ^ (1 - κ) < 1 - p + ε`. Each block lowers the level
`max (16 R) (ρ ^ j L₁)` by the factor `ρ = p / √2 + 1 - p`, conditionally on the earlier
coordinates (`card_filter_le_of_block`), and `q` is chosen with `ρ ^ q L₁ ≤ 16 R`.

`card_levyConc_ge_le` (Corollary 4.3) applies Theorem 4.2 to the kernel
`expKernel n t = 2^(-|t|/√n) / m₀`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset


/-! ### Conditioning on a block of coordinates -/

/-- The embedding `i ↦ a + i` of `Fin m` into `Fin n`, for `a + m ≤ n`. -/
private def blockEmb {n : ℕ} (a m : ℕ) (h : a + m ≤ n) (i : Fin m) : Fin n :=
  ⟨a + i, by omega⟩

private theorem blockEmb_injective {n a m : ℕ} (h : a + m ≤ n) :
    Function.Injective (blockEmb a m h) := by
  intro i j hij
  simp only [blockEmb, Fin.mk.injEq] at hij
  exact Fin.ext (by omega)

/-- Replacing the block `a, …, a + m - 1` does not change the coordinates before `a`. -/
private theorem extZ_extend_of_lt {n a m : ℕ} (h : a + m ≤ n) (x : Fin n → ℤ) (y : Fin m → ℤ)
    {i : ℕ} (hi : i < a) : extZ (Function.extend (blockEmb a m h) y x) i = extZ x i := by
  have hin : i < n := by omega
  simp only [extZ, hin, ↓reduceDIte]
  apply Function.extend_apply'
  rintro ⟨k, hk⟩
  simp only [blockEmb, Fin.ext_iff] at hk
  omega

/-- The coordinates of the block `a, …, a + m - 1` are those of `y`. -/
private theorem extZ_extend_add {n a m : ℕ} (h : a + m ≤ n) (x : Fin n → ℤ) (y : Fin m → ℤ) {i : ℕ}
    (hi : i < m) : extZ (Function.extend (blockEmb a m h) y x) (a + i) = extZ y i := by
  have hin : a + i < n := by omega
  simp only [extZ, hin, hi, ↓reduceDIte]
  exact (blockEmb_injective h).extend_apply y x ⟨i, hi⟩

/-- The first `a` averaging steps do not see the block `a, …, a + m - 1`. -/
private theorem averaged_extend_eq (p : ℝ) (f : ℤ → ℝ) {n a m : ℕ} (h : a + m ≤ n) (x : Fin n → ℤ)
    (y : Fin m → ℤ) :
    averaged p f (extZ (Function.extend (blockEmb a m h) y x)) a = averaged p f (extZ x) a :=
  averaged_congr p f fun _ hi => extZ_extend_of_lt h x y hi

/-- Averaging along the block `a, …, a + m - 1` after the first `a` steps. -/
private theorem averaged_extend_add (p : ℝ) (f : ℤ → ℝ) {n a m : ℕ} (h : a + m ≤ n) (x : Fin n → ℤ)
    (y : Fin m → ℤ) :
    averaged p f (extZ (Function.extend (blockEmb a m h) y x)) (a + m) =
      averaged p (averaged p f (extZ x) a) (extZ y) m := by
  rw [averaged_add, averaged_extend_eq]
  exact averaged_congr p _ fun _ hi => extZ_extend_add h x y hi

/-- **Conditioning on a block of coordinates.** If, for every point `x` of a product set, at most
a `q`-fraction of the choices `y` of the coordinates in the image of `blk` make `E` hold at `x`
with those coordinates replaced by `y`, then at most a `q`-fraction of the product set
satisfies `E`. -/
private theorem card_filter_le_of_block {n m : ℕ} (A : Fin n → Finset ℤ) (blk : Fin m → Fin n)
    (hblk : Function.Injective blk) (E : (Fin n → ℤ) → Prop) [DecidablePred E] {q : ℝ}
    (h : ∀ x ∈ Fintype.piFinset A,
      (#{y ∈ Fintype.piFinset (fun i => A (blk i)) | E (Function.extend blk y x)} : ℝ) ≤
        q * #(Fintype.piFinset (fun i => A (blk i)))) :
    (#{x ∈ Fintype.piFinset A | E x} : ℝ) ≤ q * #(Fintype.piFinset A) := by
  set T := Fintype.piFinset A with hT
  set U := Fintype.piFinset (fun i => A (blk i)) with hU
  have hext_mem : ∀ x ∈ T, ∀ y ∈ U, Function.extend blk y x ∈ T := by
    intro x hx y hy
    rw [hT, Fintype.mem_piFinset] at hx ⊢
    rw [hU, Fintype.mem_piFinset] at hy
    intro k
    by_cases hk : ∃ i, blk i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [hblk.extend_apply]
      exact hy i
    · rw [Function.extend_apply' _ _ _ hk]
      exact hx k
  have hcomp_mem : ∀ x ∈ T, x ∘ blk ∈ U := by
    intro x hx
    rw [hT, Fintype.mem_piFinset] at hx
    rw [hU, Fintype.mem_piFinset]
    exact fun i => hx (blk i)
  have hinv₁ : ∀ (x : Fin n → ℤ) (y : Fin m → ℤ),
      Function.extend blk (x ∘ blk) (Function.extend blk y x) = x := by
    intro x y
    funext k
    by_cases hk : ∃ i, blk i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [hblk.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
  have hinv₂ : ∀ (x : Fin n → ℤ) (y : Fin m → ℤ), Function.extend blk y x ∘ blk = y := by
    intro x y
    funext i
    exact hblk.extend_apply y x i
  have key : #{z ∈ T ×ˢ U | E (Function.extend blk z.2 z.1)} = #({x ∈ T | E x} ×ˢ U) := by
    rw [← filter_product_left]
    refine card_nbij' (fun z => (Function.extend blk z.2 z.1, z.1 ∘ blk))
      (fun z => (Function.extend blk z.2 z.1, z.1 ∘ blk)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hz
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨⟨hext_mem x hz.1.1 y hz.1.2, hcomp_mem x hz.1.1⟩, hz.2⟩
    · rintro ⟨x, y⟩ hz
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
      refine ⟨⟨hext_mem x hz.1.1 y hz.1.2, hcomp_mem x hz.1.1⟩, ?_⟩
      rw [hinv₁]
      exact hz.2
    · rintro ⟨x, y⟩ _
      simp only [Prod.mk.injEq]
      exact ⟨hinv₁ x y, hinv₂ x y⟩
    · rintro ⟨x, y⟩ _
      simp only [Prod.mk.injEq]
      exact ⟨hinv₁ x y, hinv₂ x y⟩
  have hsum : #{z ∈ T ×ˢ U | E (Function.extend blk z.2 z.1)} =
      ∑ x ∈ T, #{y ∈ U | E (Function.extend blk y x)} := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  rw [card_product] at key
  have hmain : (#{x ∈ T | E x} : ℝ) * #U ≤ q * #T * #U := by
    have h1 : ((#{x ∈ T | E x} * #U : ℕ) : ℝ) =
        ∑ x ∈ T, (#{y ∈ U | E (Function.extend blk y x)} : ℝ) := by
      rw [← key, hsum]
      push_cast
      rfl
    push_cast at h1
    rw [h1]
    calc ∑ x ∈ T, (#{y ∈ U | E (Function.extend blk y x)} : ℝ)
        ≤ ∑ _x ∈ T, q * (#U : ℝ) := sum_le_sum fun x hx => h x hx
      _ = q * #T * #U := by rw [sum_const, nsmul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos #U with hU0 | hUpos
  · have hUe : U = ∅ := card_eq_zero.mp hU0
    obtain ⟨i, hi⟩ := Fintype.piFinset_eq_empty.mp hUe
    have hTe : T = ∅ := Fintype.piFinset_eq_empty.mpr ⟨blk i, hi⟩
    simp [hTe]
  · exact le_of_mul_le_mul_right hmain (by exact_mod_cast hUpos)

open Classical in
/-- One block step: if, on the event that the first `a` steps are bounded by `H`, the next `m`
averaging steps exceed `H'` somewhere for at most a `β`-fraction of the block values, then the
same holds for the whole product set. -/
private theorem card_block_step {p : ℝ} {n a m : ℕ} (h : a + m ≤ n) (A : Fin n → Finset ℤ)
    (f : ℤ → ℝ) {H H' β : ℝ} (hβ : 0 ≤ β)
    (hstep : ∀ x ∈ Fintype.piFinset A, (∀ t, averaged p f (extZ x) a t ≤ H) →
      (#{y ∈ Fintype.piFinset (fun i => A (blockEmb a m h i)) |
          ∃ t, H' < averaged p (averaged p f (extZ x) a) (extZ y) m t} : ℝ) ≤
        β * #(Fintype.piFinset (fun i => A (blockEmb a m h i)))) :
    (#{x ∈ Fintype.piFinset A | (∀ t, averaged p f (extZ x) a t ≤ H) ∧
        ∃ t, H' < averaged p f (extZ x) (a + m) t} : ℝ) ≤ β * #(Fintype.piFinset A) := by
  refine card_filter_le_of_block A (blockEmb a m h) (blockEmb_injective h)
    (fun x => (∀ t, averaged p f (extZ x) a t ≤ H) ∧ ∃ t, H' < averaged p f (extZ x) (a + m) t)
    fun x hx => ?_
  simp only [averaged_extend_eq, averaged_extend_add]
  by_cases hH : ∀ t, averaged p f (extZ x) a t ≤ H
  · refine le_trans ?_ (hstep x hx hH)
    refine Nat.cast_le.mpr (card_le_card fun y hy => ?_)
    simp only [mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.2⟩
  · simp only [hH, false_and, filter_false, card_empty, Nat.cast_zero]
    positivity

/-! ### Theorem 4.2 -/

open Classical in
/-- **Theorem 4.2 of the paper.** Let `δ ∈ (0, 1]`, `p ∈ (0, 1/2]`, `ε ∈ (0, p)` and `K : ℝ`.
There is `L > 0` such that for every `M ≥ 1` there are `n₀ ≥ 1` and `η ∈ (0, 1]` with the
following property: if `n ≥ n₀`, `1 ≤ N ≤ (1 - p + ε)⁻ⁿ`, `A` is `(N, n, K, δ)`-admissible and
`f` is a probability mass function on `ℤ` whose `log₂` is `η`-Lipschitz, then
`averaged p f (extZ x) n ≤ L / (N √n)` everywhere for all but a proportion `exp (-M n)` of the
points `x ∈ Fintype.piFinset A`.

The paper states `K ≥ 1`; the extension to arbitrary real `K` is derived here, since `K` enters
only through the admissibility of `A`. -/
theorem card_averaged_large_le {δ p ε K : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1 / 2) (hε₀ : 0 < ε) (hε₁ : ε < p) :
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ (n N : ℕ) (A : Fin n → Finset ℤ) (f : ℤ → ℝ), n₀ ≤ n → 1 ≤ N →
        (N : ℝ) * (1 - p + ε) ^ n ≤ 1 → IsAdmissible N n K δ A → IsProbMass f →
        IsLogLipschitz η f →
        (#{x ∈ Fintype.piFinset A | ∃ t, L / (N * Real.sqrt n) <
            averaged p f (extZ x) n t} : ℝ) ≤
          Real.exp (-(M * n)) * #(Fintype.piFinset A) := by
  -- The final level `16 R` depends only on the constant of Lemma 4.4, `δ` and `p`.
  obtain ⟨C, -, hsum⟩ := sum_Ico_averaged_le
  set δ₀ : ℝ := min δ (1 / 4)
  have hδ₀pos : 0 < δ₀ := lt_min hδ₀ (by norm_num)
  have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
  have hδ₀4 : δ₀ ≤ 1 / 4 := min_le_right _ _
  set R : ℝ := max 1 (C / Real.sqrt (δ₀ * p))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRC : C / Real.sqrt (δ₀ * p) ≤ R := le_max_right _ _
  refine ⟨16 * R, by positivity, fun M hM => ?_⟩
  -- Proposition 4.5 with `2 M` and `ε / 2`.
  obtain ⟨Lr, -, n₀r, hrough⟩ := card_rough_decay_le (M := 2 * M) (by linarith) hp₀ hp₁ hδ₀ hδ₁
    (half_pos hε₀) (by linarith)
  set L₁ : ℝ := max Lr (16 * R)
  have hL₁R : 16 * R ≤ L₁ := le_max_right _ _
  have hLrL₁ : Lr ≤ L₁ := le_max_left _ _
  have hL₁pos : 0 < L₁ := lt_of_lt_of_le (by positivity) hL₁R
  -- `q` refinement blocks bring the level from `L₁` down to `16 R`.
  set ρ : ℝ := p / Real.sqrt 2 + 1 - p with hρdef
  have hρ0 : 0 < ρ := by
    have : 0 < p / Real.sqrt 2 := by positivity
    linarith
  have hρ1 : ρ < 1 := by
    have : p / Real.sqrt 2 < p := div_lt_self hp₀ Real.one_lt_sqrt_two
    linarith
  obtain ⟨q₀, hq₀⟩ := exists_pow_lt_of_lt_one (show 0 < 16 * R / L₁ by positivity) hρ1
  set q : ℕ := q₀ + 1 with hqdef
  have hq1 : (1 : ℝ) ≤ q := by
    rw [hqdef]
    push_cast
    linarith [(Nat.cast_nonneg q₀ : (0 : ℝ) ≤ q₀)]
  have hq : ρ ^ q * L₁ ≤ 16 * R := by
    have h1 : ρ ^ q ≤ ρ ^ q₀ := pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ q₀)
    have h2 : ρ ^ q₀ * L₁ < 16 * R := by rwa [lt_div_iff₀ hL₁pos] at hq₀
    exact (mul_le_mul_of_nonneg_right h1 hL₁pos.le).trans h2.le
  -- The rough decay runs for `ℓ ≥ (1 - κ) n` steps, with `(1 - p + ε / 2) ^ (1 - κ) < 1 - p + ε`.
  set a : ℝ := 1 - p + ε / 2 with hadef
  set b : ℝ := 1 - p + ε with hbdef
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have hab : a < b := by linarith
  have hb0 : 0 < b := by linarith
  have hb2 : 1 / 2 ≤ b := by linarith
  obtain ⟨κ, hκ0, hκ1, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ a ^ (1 - κ) < b := by
    have hcont : ContinuousAt (fun κ : ℝ => a ^ (1 - κ)) 0 :=
      (Real.continuousAt_const_rpow ha0.ne').comp (continuousAt_const.sub continuousAt_id)
    have hlim : ∀ᶠ κ in nhds (0 : ℝ), a ^ (1 - κ) < b :=
      hcont.eventually (gt_mem_nhds (by simpa using hab))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlim
    refine ⟨min (r / 2) (1 / 2), by positivity, min_le_right _ _, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  set ε₁ : ℝ := κ / q with hε₁def
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 := by
    rw [hε₁def, div_lt_one (by positivity)]
    linarith
  -- Proposition 4.10 with `2 M`, blocks of `⌊ε₁ n⌋` steps, levels in `[16 R, L₁]`.
  obtain ⟨n₀f, η, hη0, hη1, hrefine⟩ := card_refinement_le (R := R) (L₀ := L₁) (M := 2 * M)
    hp₀ hp₁ hε₁0 hε₁1 hR1 hL₁R (by linarith)
  set c' : ℝ := a ^ (1 - κ) / b with hc'def
  have hc'0 : 0 ≤ c' := div_nonneg (Real.rpow_nonneg ha0.le _) hb0.le
  have hc'1 : c' < 1 := (div_lt_one hb0).mpr hκ
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → (n : ℝ) ^ 1 * c' ^ n ≤ 1 :=
    Filter.eventually_atTop.mp ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rwa [abs_of_nonneg hc'0])).eventually_le_const zero_lt_one)
  refine ⟨max (max n₀r n₀f) (max (max n₁ q) (max ⌈1 / δ₀⌉₊ 1)), by omega, η, hη0, hη1.le, ?_⟩
  intro n N A f hn hN hNb hA hf hlip
  have hn_r : n₀r ≤ n := by omega
  have hn_f : n₀f ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnq : q ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ₀n : 1 ≤ δ₀ * n := by
    have h1 : 1 / δ₀ ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / δ₀⌉₊ ≤ n by omega))
    rwa [div_le_iff₀ hδ₀pos, mul_comm] at h1
  have hN2 : (N : ℝ) ≤ 2 ^ n := by
    have hbn : (1 / 2 : ℝ) ^ n ≤ b ^ n := pow_le_pow_left₀ (by norm_num) hb2 n
    have h1 : (N : ℝ) * (1 / 2) ^ n ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hbn hNpos.le) hNb
    rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)] at h1
    exact h1
  -- Block lengths: `n = ℓ + q m` with `m = ⌊ε₁ n⌋`.
  set m : ℕ := ⌊ε₁ * n⌋₊
  have hm : (m : ℝ) ≤ ε₁ * n := Nat.floor_le (by positivity)
  have hqm : (q : ℝ) * m ≤ κ * n := by
    calc (q : ℝ) * m ≤ q * (ε₁ * n) := by gcongr
      _ = κ * n := by
        rw [hε₁def]
        field_simp
  have hqmn : q * m ≤ n := by
    have : ((q * m : ℕ) : ℝ) ≤ n := by
      push_cast
      have := mul_le_mul_of_nonneg_right hκ1 hnpos.le
      linarith
    exact_mod_cast this
  set ℓ : ℕ := n - q * m with hℓdef
  have hℓn : ℓ + q * m = n := Nat.sub_add_cancel hqmn
  have hℓR : (ℓ : ℝ) = n - q * m := by
    rw [hℓdef, Nat.cast_sub hqmn]
    push_cast
    ring
  have hℓ1 : (1 - κ) * n ≤ ℓ := by
    rw [hℓR]
    linarith
  have hℓ2 : (n : ℝ) / 2 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_right hκ1 hnpos.le
    linarith
  have hℓle : ℓ ≤ n := Nat.sub_le _ _
  -- After the rough decay, `(1 - p + ε / 2) ^ ℓ ≤ 1 / (N √n)`.
  have hpow : a ^ ℓ ≤ 1 / (N * Real.sqrt n) := by
    have h1 : a ^ ℓ ≤ (a ^ (1 - κ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hℓ1
    have h2 : (a ^ (1 - κ)) ^ n = c' ^ n * b ^ n := by
      rw [← mul_pow, hc'def, div_mul_cancel₀ _ hb0.ne']
    have h3 : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_iff]
      refine ⟨hnpos.le, ?_⟩
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [sq]
      exact le_mul_of_one_le_right hnpos.le this
    have h4 : (n : ℝ) * c' ^ n ≤ 1 := by
      have := hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) hn))
      rwa [pow_one] at this
    rw [le_div_iff₀ (by positivity)]
    calc a ^ ℓ * (N * Real.sqrt n) ≤ c' ^ n * b ^ n * (N * n) :=
          mul_le_mul (h1.trans h2.le) (mul_le_mul_of_nonneg_left h3 hNpos.le) (by positivity)
            (by positivity)
      _ = (n * c' ^ n) * (N * b ^ n) := by ring
      _ ≤ 1 * 1 := mul_le_mul h4 hNb (by positivity) (by norm_num)
      _ = 1 := by ring
  -- The levels `H j = max (16 R) (ρ ^ j L₁)`.
  set T := Fintype.piFinset A
  set β : ℝ := Real.exp (-(2 * M * n)) with hβdef
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  set H : ℕ → ℝ := fun j => max (16 * R) (ρ ^ j * L₁)
  have hH0 : H 0 = L₁ := by simp [H, hL₁R]
  have hHq : H q = 16 * R := max_eq_left hq
  -- Rough decay: the first `ℓ` steps.
  have hstep0 : (#{x ∈ T | ¬ ∀ t, averaged p f (extZ x) (ℓ + 0 * m) t ≤
      H 0 / (N * Real.sqrt n)} : ℝ) ≤ β * #T := by
    refine le_trans ?_ (hrough n ℓ N K 1 A f hn_r hℓ2 hℓle hN hN2 hA hf hf.le_one)
    refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
    simp only [mem_filter, not_forall, not_le, zero_mul, add_zero] at hx ⊢
    obtain ⟨hxT, t, ht⟩ := hx
    refine ⟨hxT, t, lt_of_le_of_lt ?_ ht⟩
    rw [hH0]
    apply max_le
    · exact div_le_div_of_nonneg_right hLrL₁ (by positivity)
    · rw [mul_one]
      exact hpow.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  -- Refinement: block `j` runs over the steps `ℓ + j m, …, ℓ + (j + 1) m - 1`.
  have hstep : ∀ j ∈ range q, (#{x ∈ T | (∀ t, averaged p f (extZ x) (ℓ + j * m) t ≤
      H j / (N * Real.sqrt n)) ∧ ¬ ∀ t, averaged p f (extZ x) (ℓ + (j + 1) * m) t ≤
        H (j + 1) / (N * Real.sqrt n)} : ℝ) ≤ β * #T := by
    intro j hj
    have hjq : j + 1 ≤ q := mem_range.mp hj
    have hblk : ℓ + j * m + m ≤ n := by
      have : (j + 1) * m ≤ q * m := Nat.mul_le_mul_right _ hjq
      rw [add_mul, one_mul] at this
      omega
    have hidx : ℓ + (j + 1) * m = ℓ + j * m + m := by ring
    have hHj1 : 16 * R ≤ H j := le_max_left _ _
    have hHj2 : H j ≤ L₁ := by
      have := pow_le_one₀ (n := j) hρ0.le hρ1.le
      exact max_le hL₁R (mul_le_of_le_one_left hL₁pos.le this)
    have hρH : ρ * H j ≤ H (j + 1) := by
      simp only [H]
      rw [mul_max_of_nonneg _ _ hρ0.le, pow_succ]
      exact max_le_max (mul_le_of_le_one_left (by positivity) hρ1.le) (le_of_eq (by ring))
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (card_block_step (p := p) (H := H j / (N * Real.sqrt n)) (H' := H (j + 1) / (N * Real.sqrt n))
        hblk A f hβ0 fun x hx hG => ?_)
    · intro x hx
      simp only [mem_filter, hidx, not_forall, not_le] at hx ⊢
      exact hx
    set g := averaged p f (extZ x) (ℓ + j * m)
    have hint : ∀ a' : ℤ, ∑ t ∈ Ico a' (a' + N), g t ≤ R / Real.sqrt n := by
      intro a'
      have hlt : δ₀ * n < ((ℓ + j * m : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ j * m := by positivity
        have := mul_le_mul_of_nonneg_right hδ₀4 hnpos.le
        linarith
      refine (hsum p δ₀ δ K n N (ℓ + j * m) A f x hp₀ hp₁ hδ₀pos hδ₀δ (by linarith) hδ₀n hlt hN
        hA hf hx a' N le_rfl).trans ?_
      rw [show δ₀ * n * p = (δ₀ * p) * n by ring, Real.sqrt_mul (by positivity), ← div_div]
      exact div_le_div_of_nonneg_right hRC hsqrt.le
    have href := hrefine (H j) n N g (fun i => A (blockEmb (ℓ + j * m) m hblk i)) hHj1 hHj2 hn_f
      hN hN2 (hf.averaged hp₀.le (by linarith) _ _)
      (hlip.averaged hp₀.le (by linarith) hf.nonneg _ _) hint hG
      (fun i => hA.isLongIntervalUnion _)
    refine le_trans (Nat.cast_le.mpr (card_le_card fun y hy => ?_)) href
    simp only [mem_filter] at hy ⊢
    obtain ⟨hyU, t, ht⟩ := hy
    exact ⟨hyU, t, lt_of_le_of_lt (div_le_div_of_nonneg_right hρH (by positivity)) ht⟩
  -- Every bad point fails at a first level.
  have hcover : ∀ (k : ℕ) (x : Fin n → ℤ),
      (¬ ∀ t, averaged p f (extZ x) (ℓ + k * m) t ≤ H k / (N * Real.sqrt n)) →
      (¬ ∀ t, averaged p f (extZ x) (ℓ + 0 * m) t ≤ H 0 / (N * Real.sqrt n)) ∨
        ∃ j < k, (∀ t, averaged p f (extZ x) (ℓ + j * m) t ≤ H j / (N * Real.sqrt n)) ∧
          ¬ ∀ t, averaged p f (extZ x) (ℓ + (j + 1) * m) t ≤ H (j + 1) / (N * Real.sqrt n) := by
    intro k x
    induction k with
    | zero => exact Or.inl
    | succ k ih =>
      intro h
      by_cases hk : ∀ t, averaged p f (extZ x) (ℓ + k * m) t ≤ H k / (N * Real.sqrt n)
      · exact Or.inr ⟨k, lt_add_one k, hk, h⟩
      · rcases ih hk with h0 | ⟨j, hj, hj'⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, by omega, hj'⟩
  have hsub : {x ∈ T | ∃ t, 16 * R / (N * Real.sqrt n) < averaged p f (extZ x) n t} ⊆
      {x ∈ T | ¬ ∀ t, averaged p f (extZ x) (ℓ + 0 * m) t ≤ H 0 / (N * Real.sqrt n)} ∪
        (range q).biUnion fun j => {x ∈ T | (∀ t, averaged p f (extZ x) (ℓ + j * m) t ≤
          H j / (N * Real.sqrt n)) ∧ ¬ ∀ t, averaged p f (extZ x) (ℓ + (j + 1) * m) t ≤
            H (j + 1) / (N * Real.sqrt n)} := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨hxT, t, ht⟩ := hx
    have hq' : ¬ ∀ t, averaged p f (extZ x) (ℓ + q * m) t ≤ H q / (N * Real.sqrt n) := by
      rw [hℓn, hHq]
      simp only [not_forall, not_le]
      exact ⟨t, ht⟩
    rcases hcover q x hq' with h0 | ⟨j, hj, hj'⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hxT, h0⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨hxT, hj'⟩⟩)
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  -- `(q + 1) exp (-2 M n) ≤ exp (-M n)` since `q + 1 ≤ n + 1 ≤ exp (M n)`.
  have hexp : ((q : ℝ) + 1) * β ≤ Real.exp (-(M * n)) := by
    have h1 : (q : ℝ) + 1 ≤ Real.exp (M * n) := by
      have := Real.add_one_le_exp (M * n)
      have : (q : ℝ) ≤ n := by exact_mod_cast hnq
      have := mul_le_mul_of_nonneg_right hM hnpos.le
      linarith
    have h2 : β = Real.exp (-(M * n)) * (Real.exp (M * n))⁻¹ := by
      rw [hβdef, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [h2, ← mul_assoc, mul_comm _ (Real.exp (-(M * n))), mul_assoc]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
    rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1
  calc (#{x ∈ T | ∃ t, 16 * R / (N * Real.sqrt n) < averaged p f (extZ x) n t} : ℝ)
      ≤ (#{x ∈ T | ¬ ∀ t, averaged p f (extZ x) (ℓ + 0 * m) t ≤ H 0 / (N * Real.sqrt n)} : ℝ) +
        ∑ j ∈ range q, (#{x ∈ T | (∀ t, averaged p f (extZ x) (ℓ + j * m) t ≤
          H j / (N * Real.sqrt n)) ∧ ¬ ∀ t, averaged p f (extZ x) (ℓ + (j + 1) * m) t ≤
            H (j + 1) / (N * Real.sqrt n)} : ℝ) := by exact_mod_cast hcard
    _ ≤ β * #T + ∑ _j ∈ range q, β * #T := add_le_add hstep0 (sum_le_sum hstep)
    _ = ((q : ℝ) + 1) * β * #T := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ Real.exp (-(M * n)) * #T := by gcongr

/-- The kernel `t ↦ 2^(-|t|/√n) / m₀` of the proof of Corollary 4.3 of the paper. -/
private noncomputable def expKernel (n : ℕ) (t : ℤ) : ℝ :=
  (2 : ℝ) ^ (-(|(t : ℝ)| / Real.sqrt n)) / ∑' s : ℤ, (2 : ℝ) ^ (-(|(s : ℝ)| / Real.sqrt n))

/-- The numerator of `expKernel` is a geometric sequence in `|t|` with ratio `2^(-1/√n)`. -/
private theorem two_rpow_abs_eq (n : ℕ) (t : ℤ) :
    (2 : ℝ) ^ (-(|(t : ℝ)| / Real.sqrt n)) = ((2 : ℝ) ^ (-(1 / Real.sqrt n))) ^ t.natAbs := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_natAbs, Int.cast_abs]
  congr 1
  ring

/-- The normalizing sum of `expKernel`: with `r = 2^(-1/√n)`, it equals `2 / (1 - r) - 1`. -/
private theorem hasSum_two_rpow_abs {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun t : ℤ => (2 : ℝ) ^ (-(|(t : ℝ)| / Real.sqrt n)))
      (2 * (1 - (2 : ℝ) ^ (-(1 / Real.sqrt n)))⁻¹ - 1) := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(1 / Real.sqrt n)) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-(1 / Real.sqrt n)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simpa using hsqrt)
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have h := HasSum.of_nat_of_neg (f := fun t : ℤ => (2 : ℝ) ^ (-(|(t : ℝ)| / Real.sqrt n)))
    (g := (1 - (2 : ℝ) ^ (-(1 / Real.sqrt n)))⁻¹) (g' := (1 - (2 : ℝ) ^ (-(1 / Real.sqrt n)))⁻¹)
    (by simpa only [two_rpow_abs_eq, Int.natAbs_natCast] using hg)
    (by simpa only [two_rpow_abs_eq, Int.natAbs_neg, Int.natAbs_natCast] using hg)
  convert h using 1
  simp only [Int.cast_zero, abs_zero, zero_div, neg_zero, Real.rpow_zero]
  ring

/-- `1 - 2^(-x) ≥ x / 4` for `x ∈ [0, 1]`. -/
private theorem div_four_le_one_sub_two_rpow {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 4 ≤ 1 - (2 : ℝ) ^ (-x) := by
  have hlog : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlog1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  set y := x * Real.log 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by nlinarith
  have hr : (2 : ℝ) ^ (-x) = (Real.exp y)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
    congr 1
    ring
  have he : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  rw [hr]
  have h1 : (Real.exp y)⁻¹ ≤ 1 / (1 + y) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : x / 4 ≤ 1 - 1 / (1 + y) := by
    rw [show 1 - 1 / (1 + y) = y / (1 + y) by field_simp; ring, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `expKernel n` is a probability mass function for `n ≥ 1`. -/
private theorem expKernel_isProbMass {n : ℕ} (hn : 1 ≤ n) : IsProbMass (expKernel n) := by
  have h := hasSum_two_rpow_abs hn
  have hS : 0 < ∑' s : ℤ, (2 : ℝ) ^ (-(|(s : ℝ)| / Real.sqrt n)) :=
    h.summable.tsum_pos (fun _ => Real.rpow_nonneg (by norm_num) _) 0 (by simp)
  refine ⟨fun t => div_nonneg (Real.rpow_nonneg (by norm_num) _) hS.le,
    h.summable.div_const _, ?_⟩
  unfold expKernel
  rw [tsum_div_const, div_self hS.ne']

/-- `log₂ (expKernel n)` is `1/√n`-Lipschitz. -/
private theorem expKernel_isLogLipschitz (n : ℕ) :
    IsLogLipschitz (1 / Real.sqrt n) (expKernel n) := by
  intro t
  have hS : 0 ≤ ∑' s : ℤ, (2 : ℝ) ^ (-(|(s : ℝ)| / Real.sqrt n)) :=
    tsum_nonneg fun _ => Real.rpow_nonneg (by norm_num) _
  have key : ∀ a b : ℝ, |b| ≤ |a| + 1 → (2 : ℝ) ^ (-(|a| / Real.sqrt n)) ≤
      (2 : ℝ) ^ (1 / Real.sqrt n) * 2 ^ (-(|b| / Real.sqrt n)) := by
    intro a b hab
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (|b| - |a|) / Real.sqrt n ≤ 1 / Real.sqrt n :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    rw [sub_div] at this
    linarith
  unfold expKernel
  push_cast
  constructor
  · rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right (key _ _ ?_) hS
    have := abs_sub_le (t : ℝ) ((t : ℝ) + 1) 0
    have h2 : |(t : ℝ) - (t + 1)| = 1 := by simp
    simp only [sub_zero, h2] at this
    linarith
  · rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right (key _ _ ?_) hS
    simpa using abs_add_le (t : ℝ) 1

/-- `expKernel n ≥ c / √n` on `[-√n - 1, √n + 1]`, for a universal `c > 0`. -/
private theorem expKernel_ge : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ t : ℤ,
    |(t : ℝ)| ≤ Real.sqrt n + 1 → c / Real.sqrt n ≤ expKernel n t := by
  refine ⟨1 / 32, by norm_num, fun n hn t ht => ?_⟩
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsqrt1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h := hasSum_two_rpow_abs hn
  have hS : 0 < ∑' s : ℤ, (2 : ℝ) ^ (-(|(s : ℝ)| / Real.sqrt n)) :=
    h.summable.tsum_pos (fun _ => Real.rpow_nonneg (by norm_num) _) 0 (by simp)
  -- the numerator is at least `1 / 4`
  have hnum : (1 : ℝ) / 4 ≤ (2 : ℝ) ^ (-(|(t : ℝ)| / Real.sqrt n)) := by
    have h4 : (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [h4]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [neg_le_neg_iff, div_le_iff₀ hsqrt]
    linarith
  -- the normalizing sum is at most `8 √n`
  have hden : ∑' s : ℤ, (2 : ℝ) ^ (-(|(s : ℝ)| / Real.sqrt n)) ≤ 8 * Real.sqrt n := by
    rw [h.tsum_eq]
    have hx1 : 1 / Real.sqrt n ≤ 1 := by
      rw [div_le_one hsqrt]
      exact hsqrt1
    have hlow := div_four_le_one_sub_two_rpow (by positivity) hx1
    have hpos : 0 < 1 - (2 : ℝ) ^ (-(1 / Real.sqrt n)) := lt_of_lt_of_le (by positivity) hlow
    have hinv : (1 - (2 : ℝ) ^ (-(1 / Real.sqrt n)))⁻¹ ≤ 4 * Real.sqrt n := by
      rw [inv_le_comm₀ hpos (by positivity)]
      calc (4 * Real.sqrt n)⁻¹ = 1 / Real.sqrt n / 4 := by field_simp
        _ ≤ _ := hlow
    linarith
  unfold expKernel
  rw [le_div_iff₀ hS]
  calc 1 / 32 / Real.sqrt n * ∑' s : ℤ, (2 : ℝ) ^ (-(|(s : ℝ)| / Real.sqrt n))
      ≤ 1 / 32 / Real.sqrt n * (8 * Real.sqrt n) := by gcongr
    _ = 1 / 4 := by field_simp; norm_num
    _ ≤ _ := hnum

/-- From the Lévy concentration of `∑ b i x i` to a large value of the averaged function. -/
private theorem exists_averaged_ge_of_levyConc {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {n : ℕ}
    {f : ℤ → ℝ} {c : ℝ} (hf₀ : ∀ t, 0 ≤ f t)
    (hf : ∀ t : ℤ, |(t : ℝ)| ≤ Real.sqrt n + 1 → c / Real.sqrt n ≤ f t) (x : Fin n → ℤ) :
    ∃ t : ℤ, c / Real.sqrt n * levyConc p (fun i => (x i : ℝ)) (Real.sqrt n) ≤
      averaged p f (extZ x) n t := by
  -- The sign of `c` plays no role: the Bernoulli weights are nonnegative.
  obtain ⟨c₀, hc₀⟩ := exists_smallBall_eq_levyConc p (fun i => (x i : ℝ)) (Real.sqrt n)
  refine ⟨-round c₀, ?_⟩
  rw [← hc₀, averaged_eq_sum, smallBall, bernProb, wProb, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hw := wWeight_nonneg (isCoinVec_const (ι := Fin n) hp₀ hp₁) v
  have hext : ∀ j : Fin n, extZ x j = x j := fun j => by simp [extZ, j.isLt]
  by_cases hv : v ∈ {v : Fin n → Bool | |bsum (fun i => (x i : ℝ)) v - c₀| ≤ Real.sqrt n}
  · rw [Set.indicator_of_mem hv, mul_comm]
    gcongr
    apply hf
    simp only [hext]
    push_cast
    simp only [Set.mem_ofPred_eq, bsum] at hv
    have h1 := abs_sub_round c₀
    calc |-(round c₀ : ℝ) + ∑ j, (if v j then (x j : ℝ) else 0)|
        = |(∑ j, (if v j then (x j : ℝ) else 0) - c₀) + (c₀ - round c₀)| := by
          congr 1
          ring
      _ ≤ |∑ j, (if v j then (x j : ℝ) else 0) - c₀| + |c₀ - round c₀| := abs_add_le _ _
      _ ≤ Real.sqrt n + 1 := by linarith
  · rw [Set.indicator_of_notMem hv, mul_zero]
    exact mul_nonneg hw (hf₀ _)

open Classical in
/-- **Corollary 4.3 of the paper.** Let `δ, ε > 0` with `δ ≤ 1`, `p ∈ (0, 1/2]` and `K : ℝ`.
There is `L > 0` such that for every `M ≥ 1` there is `n₀ ≥ 1` with the following property: if
`n ≥ n₀`, `1 ≤ N ≤ (1 - p + ε)⁻ⁿ` and `A` is `(N, n, K, δ)`-admissible, then the Lévy
concentration function of `∑ i, b i * x i` at radius `√n` is below `L / N` for all but a
proportion `exp (-M n)` of the points `x ∈ Fintype.piFinset A`. The paper states `K ≥ 1`; the
extension to arbitrary real `K` is derived here from `card_averaged_large_le`. -/
theorem card_levyConc_ge_le {δ ε p K : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hε₀ : 0 < ε)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ M : ℝ, 1 ≤ M → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (n N : ℕ) (A : Fin n → Finset ℤ), n₀ ≤ n → 1 ≤ N →
        (N : ℝ) * (1 - p + ε) ^ n ≤ 1 → IsAdmissible N n K δ A →
        (#{x ∈ Fintype.piFinset A | L / N ≤ levyConc p (fun i => (x i : ℝ)) (Real.sqrt n)} : ℝ) ≤
          Real.exp (-(M * n)) * #(Fintype.piFinset A) := by
  obtain ⟨c, hc, hker⟩ := expKernel_ge
  set ε' := min ε (p / 2) with hε'def
  have hε'₀ : 0 < ε' := lt_min hε₀ (by positivity)
  have hε'₁ : ε' < p := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨L, hL, hthm⟩ := card_averaged_large_le (K := K) hδ₀ hδ₁ hp₀ hp₁ hε'₀ hε'₁
  refine ⟨2 * L / c, by positivity, fun M hM => ?_⟩
  obtain ⟨n₀, hn₀, η, hη₀, hη₁, hmain⟩ := hthm M hM
  refine ⟨max n₀ ⌈1 / η ^ 2⌉₊, le_trans hn₀ (le_max_left _ _), ?_⟩
  intro n N A hn hN hNε hA
  have hn₀n : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans hn₀ hn₀n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- `1 / √n ≤ η` once `n ≥ 1 / η ^ 2`.
  have hηn : 1 / Real.sqrt n ≤ η := by
    have h1 : 1 / η ^ 2 ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have h2 : 1 ≤ η ^ 2 * n := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    rw [div_le_iff₀ hsqrt]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (η ^ 2 * n) := Real.sqrt_le_sqrt h2
      _ = η * Real.sqrt n := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη₀.le]
  have hlip : IsLogLipschitz η (expKernel n) :=
    (expKernel_isLogLipschitz n).mono (expKernel_isProbMass hn1).nonneg hηn
  -- `(1 - p + ε') ^ n ≤ (1 - p + ε) ^ n`.
  have hNε' : (N : ℝ) * (1 - p + ε') ^ n ≤ 1 := by
    refine le_trans ?_ hNε
    gcongr
    · have : ε' ≤ p / 2 := min_le_right _ _
      linarith
    · exact min_le_left _ _
  refine le_trans ?_ (hmain n N A (expKernel n) hn₀n hN hNε' hA (expKernel_isProbMass hn1) hlip)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  simp only [mem_filter] at hx ⊢
  obtain ⟨hxA, hlev⟩ := hx
  refine ⟨hxA, ?_⟩
  obtain ⟨t, ht⟩ := exists_averaged_ge_of_levyConc hp₀.le (by linarith)
    (expKernel_isProbMass hn1).nonneg (hker n hn1) x
  refine ⟨t, lt_of_lt_of_le ?_ ht⟩
  have h2 : c / Real.sqrt n * (2 * L / c / N) ≤
      c / Real.sqrt n * levyConc p (fun i => (x i : ℝ)) (Real.sqrt n) := by
    gcongr
  refine lt_of_lt_of_le ?_ h2
  rw [show c / Real.sqrt n * (2 * L / c / N) = 2 * (L / (N * Real.sqrt n)) by
    field_simp]
  have : 0 < L / (N * Real.sqrt n) := by positivity
  linarith

end MathlibExt.Probability.RandomBernoulliMatrices
