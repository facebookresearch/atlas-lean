/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.MixedPrimeProducts
public import MathlibExt.NumberTheory.CrootUnitFractions.SmallPrimeCore
public import MathlibExt.NumberTheory.CrootUnitFractions.SevenPrimeMass

/-!
# Squarefree denominator families of unbounded reciprocal mass

At scale `N = B^140`, the selected denominators have the prescribed exact prime-factor
count and belong to `[B^140,B^145]`, a subinterval of `[N,N^(1+1/25)]` for `B ≥ 1`.
All their prime factors are at most `B^28 = N^(1/5)`.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- A squarefree denominator at scale `B^140` in `[B^140,B^145]`, smooth up to `B^28`,
with exactly `⌊log log (B^140)⌋` prime factors and at least seven in `(B^20,B^21]`. -/
@[expose] public def AdmissibleDenominator (B n : ℕ) : Prop :=
  Squarefree n ∧ B ^ 140 ≤ n ∧ n ≤ B ^ 145 ∧ (∀ p ∈ n.primeFactors, p ≤ B ^ 28) ∧
    n.primeFactors.card = ⌊log (log ((B ^ 140 : ℕ) : ℝ))⌋₊ ∧
    7 ≤ (((B ^ 21).primesLE \ (B ^ 20).primesLE) ∩ n.primeFactors).card

private theorem powers_for_products {x y e r : ℕ} (hx : 0 < x) (hy : y = x ^ e)
    (hr : r ≤ 2 * e) {u v : Finset ℕ} (hcu : u.card = r) (hcv : v.card = 7)
    (hu : ∀ p ∈ u, 0 < p ∧ p ≤ x) (hv : ∀ p ∈ v, y ^ 40 ≤ p ∧ p ≤ y ^ 41) :
    (y ^ 2) ^ 140 ≤ (∏ p ∈ u, p) * ∏ p ∈ v, p ∧
      (∏ p ∈ u, p) * (∏ p ∈ v, p) ≤ (y ^ 2) ^ 145 := by
  have hy₀ : 0 < y := hy ▸ pow_pos hx e
  have h₁ : (y ^ 40) ^ 7 ≤ ∏ p ∈ v, p := by
    simpa only [prod_const, hcv] using (prod_le_prod (s := v) fun p hp ↦ (hv p hp).1)
  have h₂ : (∏ p ∈ v, p) ≤ (y ^ 41) ^ 7 := by
    simpa only [prod_const, hcv] using (prod_le_prod (s := v) fun p hp ↦ (hv p hp).2)
  have h₃ : (∏ p ∈ u, p) ≤ x ^ r := by
    simpa only [prod_const, hcu] using (prod_le_prod (s := u) fun p hp ↦ (hu p hp).2)
  have h₄ : x ^ r ≤ y ^ 2 := by
    rw [hy, ← pow_mul, Nat.mul_comm e 2]
    exact Nat.pow_le_pow_right hx hr
  constructor
  · calc
      _ = (y ^ 40) ^ 7 := by simp only [← pow_mul]
      _ ≤ _ := h₁.trans (Nat.le_mul_of_pos_left _ (prod_pos fun p hp ↦ (hu p hp).1))
  · calc
      _ ≤ y ^ 2 * (y ^ 41) ^ 7 := Nat.mul_le_mul (h₃.trans h₄) h₂
      _ ≤ y ^ 3 * (y ^ 41) ^ 7 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hy₀ (by decide : 2 ≤ 3))
      _ = _ := by simp only [← pow_mul, ← pow_add]

private theorem mixed_admissible {x y n r : ℕ} {u v : Finset ℕ} (hx : 1 < x)
    (hy : y = x ^ smallPrimeExponent x) (hr : r ≤ 2 * smallPrimeExponent x)
    (hc : r + 7 = ⌊log (log (((y ^ 2) ^ 140 : ℕ) : ℝ))⌋₊) (hsq : Squarefree n)
    (hu : u ∈ (x.primesLE \ Nat.primesLE 16).powersetCard r)
    (hv : v ∈ ((y ^ 41).primesLE \ (y ^ 40).primesLE).powersetCard 7)
    (hpr : n.primeFactors = u ∪ v) (hn : n = (∏ p ∈ u, p) * ∏ p ∈ v, p) :
    AdmissibleDenominator (y ^ 2) n := by
  obtain ⟨hu', hcu⟩ := mem_powersetCard.mp hu
  obtain ⟨hv', hcv⟩ := mem_powersetCard.mp hv
  have hxy : x ≤ y := hy ▸ Nat.le_self_pow (show smallPrimeExponent x ≠ 0 from Nat.succ_ne_zero _) x
  have hy₀ := (Nat.zero_lt_one.trans hx).trans_le hxy
  have hux (p) (hp : p ∈ u) := Nat.mem_primesLE.mp (mem_sdiff.mp (hu' hp)).1
  have hvy (p) (hp : p ∈ v) : y ^ 40 < p ∧ p ≤ y ^ 41 := by
    obtain ⟨hin, hout⟩ := mem_sdiff.mp (hv' hp)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hin
    exact ⟨lt_of_not_ge (fun h ↦ hout (Nat.mem_primesLE.mpr ⟨h, hprime⟩)), hle⟩
  have hx40 := hxy.trans (Nat.le_self_pow (by decide : 40 ≠ 0) y)
  have hdis : Disjoint u v := disjoint_left.mpr fun ⦃p⦄ hp hq ↦
    (hvy p hq).1.not_ge ((hux p hp).1.trans hx40)
  obtain ⟨hl, hh⟩ := powers_for_products (Nat.zero_lt_one.trans hx) hy hr hcu hcv
    (fun p hp ↦ ⟨(hux p hp).2.pos, (hux p hp).1⟩) (fun p hp ↦ ⟨(hvy p hp).1.le, (hvy p hp).2⟩)
  refine ⟨hsq, hn ▸ hl, hn ▸ hh, ?_, ?_, ?_⟩
  · intro p hp
    rw [hpr] at hp
    rcases mem_union.mp hp with h | h
    · exact ((hux p h).1.trans hxy).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) y).trans
        (Nat.le_self_pow (by decide : 28 ≠ 0) _))
    · rw [← pow_mul]
      exact (hvy p h).2.trans (Nat.pow_le_pow_right hy₀ (by decide))
  · rwa [hpr, card_union_of_disjoint hdis, hcu, hcv]
  · rw [← hcv, hpr]
    apply card_le_card
    intro p hp
    obtain ⟨hin, hout⟩ := mem_sdiff.mp (hv' hp)
    apply mem_inter.mpr
    refine ⟨mem_sdiff.mpr ⟨?_, ?_⟩, mem_union_right _ hp⟩
    · rw [← pow_mul]
      exact Nat.primesLE_mono (Nat.pow_le_pow_right hy₀ (by decide : 41 ≤ 2 * 21)) hin
    · rwa [← pow_mul]

/-- At arbitrarily large scales `B` there are finite families of admissible squarefree
integers whose reciprocal sum exceeds any prescribed real bound. In particular one may
prescribe `6*k` before choosing the denominator family for a `k`-coloring. -/
public theorem exists_admissible_family_of_mass_gt (M : ℝ) (B₀ : ℕ) :
    ∃ B ≥ B₀, ∃ F : Finset ℕ, (∀ n ∈ F, AdmissibleDenominator B n) ∧
      M < ∑ n ∈ F, (n : ℝ)⁻¹ := by
  obtain ⟨c, hc, hbig⟩ := eventually_seven_prime_mass
  have hgeom := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨K, hK⟩ := (hgeom.eventually_gt_atTop (M / c)).exists
  let Y (x : ℕ) := x ^ smallPrimeExponent x
  have hxy (x : ℕ) : x ≤ Y x :=
    Nat.le_self_pow (show smallPrimeExponent x ≠ 0 from Nat.succ_ne_zero _) x
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono hxy tendsto_id
  obtain ⟨x, hx, hx₀, hsmall, hb⟩ := ((eventually_gt_atTop 1).and <| (eventually_ge_atTop B₀).and
    ((eventually_small_prime_core (max K 1)).and (hY.eventually hbig))).exists
  let y := Y x
  let A := x.primesLE \ Nat.primesLE 16
  let Q := (y ^ 41).primesLE \ (y ^ 40).primesLE
  have hx40 := (hxy x).trans (Nat.le_self_pow (by decide : 40 ≠ 0) y)
  have hdis : Disjoint A Q := disjoint_left.mpr fun ⦃p⦄ ha hq ↦
    (mem_sdiff.mp hq).2 (Nat.primesLE_mono hx40 (mem_sdiff.mp ha).1)
  have hpr (p : ℕ) (hp : p ∈ A ∪ Q) : p.Prime := by
    rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  obtain ⟨F, hF, hmass⟩ := exists_mixed_squarefree_family (smallPrimeDegree x) 7 hdis hpr
  obtain ⟨hrK, hr, hS⟩ := hsmall
  have hcount : smallPrimeDegree x + 7 = ⌊log (log (((y ^ 2) ^ 140 : ℕ) : ℝ))⌋₊ := by
    rw [loglog_denominator_scale hx]
    unfold smallPrimeDegree at hrK ⊢
    omega
  refine ⟨y ^ 2, (hx₀.trans (hxy x)).trans (Nat.le_self_pow (by decide : 2 ≠ 0) y), F, ?_, ?_⟩
  · intro n hn
    obtain ⟨hsq, u, hu, v, hv, hfac, hval⟩ := hF n hn
    exact mixed_admissible hx rfl hr hcount hsq hu hv hfac hval
  · rw [hmass]
    have hpow : (3 / 2 : ℝ) ^ K ≤ (3 / 2 : ℝ) ^ smallPrimeDegree x :=
      pow_le_pow_right₀ (by norm_num) ((le_max_left K 1).trans hrK)
    exact ((div_lt_iff₀ hc).mp hK).trans_le (mul_le_mul (hpow.trans hS) hb hc.le
      ((by positivity : 0 ≤ (3 / 2 : ℝ) ^ smallPrimeDegree x).trans hS))

end MathlibExt.NumberTheory.CrootUnitFractions
