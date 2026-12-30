/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GolodShafarevich.Relations
public import MathlibExt.NumberTheory.QuadraticTower.Splitting

/-!
# Totally real unramified towers with marked primes
-/

@[expose] public section

namespace NumberField.QuadraticTower.Internal

open Module Finset groupCohomology GolodShafarevich.Internal

section Group

variable {G : Type} [Group G] [Finite G]

private theorem binary_gs (hp : IsPGroup 2 G) {d r : ℕ} (hd : d ≤ finrank Bit (H1 (binary G)))
    (hr : Nat.card (H2 (binary G)) ≤ 2 ^ r) (h : 4 * r < d ^ 2) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (H2 (binary G)) := finite_H2 (p := 2) (G := G)
  have : Module.Finite Bit (H2 (binary G)) := Module.Finite.of_finite
  have hh : Nat.card (H2 (binary G)) = 2 ^ finrank Bit (H2 (binary G)) := by
    rw [Module.natCard_eq_pow_finrank (K := Bit), Nat.card_zmod]
  rw [hh] at hr
  have hr' := (relRank_le_finrank_H2 hp).trans
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hr)
  have hd' := hd.trans (finrank_H1_le_genRank 2 G)
  have hd0 : 1 ≤ d := by by_contra! h0; interval_cases d; simp at h
  obtain ⟨x, y, hx, hgen, hy, hrel⟩ := relRank_mem 2 G hp
  have hg := golodShafarevich_inequality (augIdeal 2 G)
    (fun a _ hz => augIdeal_mul_left 2 _ a hz) (fun a _ hz => augIdeal_mul_right 2 _ a hz)
    (finrank_augIdeal_add_one 2 _) x hx hgen y hy hrel (hd0.trans hd')
  exact h.not_ge ((Nat.pow_le_pow_left hd' 2).trans (hg.le.trans (Nat.mul_le_mul_left _ hr')))

end Group

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [IsTotallyReal K] [IsGalois ℚ K]

omit [IsTotallyReal K] [IsGalois ℚ K] in
private theorem card_budget {U : Finset (PrimeAt K)} {t : ℕ} (hd : finrank ℚ K = 2)
    (hu : #U ≤ 2 * (t + 1)) (hc : classNumber K ≤ 2 ^ t) :
    classNumber K * (2 ^ finrank ℚ K * 2 ^ (3 * #U)) ≤ 2 ^ (7 * t + 8) := by
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem no_maximal {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (hne : S.Nonempty)
    {U : Finset (PrimeAt K)} {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    (ht : ∀ v ∈ U, ∀ p ∈ S, rad p ∈ locSq (below ℚ v))
    (hd : finrank ℚ K = 2) (hk : DyadicSplit K) (hdu : ∀ v : PrimeAt K, Dyadic v → v ∈ U)
    {t : ℕ} (hu : #U ≤ 2 * (t + 1)) (hc : classNumber K ≤ 2 ^ t)
    (hi : 4 * (7 * t + 8) < (#S - 1) ^ 2) (hL : Good L U) (hcl : ClosedAt L U) : False := by
  obtain ⟨hr, hg, hp, he, hsp⟩ := hL
  obtain ⟨σ, hσ⟩ := quad_of_deg hd
  have h1 := generator_bound hs hne hσ hz ht hcl
  have h2 := relation_card hp hk he (fun v hv => hsp v (hdu v hv)) U hcl
  exact binary_gs hp h1 (h2.trans (card_budget hd hu hc)) hi

theorem unramified_tower {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) (hne : S.Nonempty)
    {U : Finset (PrimeAt K)} {z : Kˣ} (hz : z ^ 2 = incl ℚ K (radProd S))
    (ht : ∀ v ∈ U, ∀ p ∈ S, rad p ∈ locSq (below ℚ v))
    (hd : finrank ℚ K = 2) (hk : DyadicSplit K) (hdu : ∀ v : PrimeAt K, Dyadic v → v ∈ U)
    {t : ℕ} (hu : #U ≤ 2 * (t + 1)) (hc : classNumber K ≤ 2 ^ t)
    (hi : 4 * (7 * t + 8) < (#S - 1) ^ 2) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Good L U ∧ n ≤ finrank K L := by
  by_contra! hn
  obtain ⟨L, _, _, _, hL, hcl⟩ := maximal_good hdu n (fun F _ _ _ hF => hn F _ _ _ hF)
  exact no_maximal hs hne hz ht hd hk hdu hu hc hi hL hcl

omit [IsTotallyReal K] [IsGalois ℚ K] in
theorem discr_tower [IsGalois K L] (he : ∀ w : PrimeAt L, ram K w = 1)
    {R : ℝ} (hd : |(discr K : ℝ)| ≤ R ^ finrank ℚ K) : |(discr L : ℝ)| ≤ R ^ finrank ℚ L := by
  have h := natAbs_discr_of_differentIdeal_eq_top (differentIdeal_eq_top_of_ram he)
  have h' : |(discr L : ℝ)| = |(discr K : ℝ)| ^ finrank K L := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  rw [h', ← finrank_mul_finrank ℚ K L, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hd _

end NumberField.QuadraticTower.Internal
