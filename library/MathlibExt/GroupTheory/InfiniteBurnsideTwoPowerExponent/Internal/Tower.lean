/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.QuotientChains
import Mathlib.Tactic

/-!
# The tower of stages of exponent `2 ^ k`

The stages have finite balls and compatible realisations of actions on finite subgroups.
Their six-term conjugation law is preserved by the power quotient. The tower starts with a free
group on two generators, and each projection contracts distances by a factor of at least two.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside
open MathlibExt.GroupTheory.BoundedBurnsideProblem (wd)

variable {Γ : Type} [Group Γ]

/-- Auxiliary conditions on the geometry and on finite subgroups at each stage. -/
private structure EStageInv (n : ℕ) (L Δ τ : ℝ) (d : Γ → Γ → ℝ) : Prop
    extends EStageFull n L Δ τ d where
  proper : FiniteBalls d
  realisations : Realisations n Γ
  separated : SeparatedPair d
  torsionBall : TorsionBall d n L Δ
  chain : ChainSix Γ

/-- The scale inequalities force at least seven factors of two in the exponent. -/
private theorem EScale.seven {n : ℕ} {L Δ τ ρ : ℝ} (hC : EScale n L Δ τ ρ) : 7 ≤ Nat.log 2 n := by
  by_contra! h
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hn : n ≤ 128 := hC.pow2.le.trans (Nat.pow_le_pow_right (by norm_num) h.le)
  have h₁ := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ 128 by exact_mod_cast hn) hC.τ_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 10 * ρ) hC.τ_pos.le
  linarith [hC.T_ge, hC.small]

/-- The exponent is divisible by `128`. -/
private theorem EScale.dvd_exp {n : ℕ} {L Δ τ ρ : ℝ} (hC : EScale n L Δ τ ρ) : 128 ∣ n :=
  hC.pow2.symm ▸ (show 128 ∣ 2 ^ Nat.log 2 n from pow_dvd_pow 2 hC.seven)

/-- The exponent of a stage is divisible by four. -/
private theorem EScale.four_dvd {n : ℕ} {L Δ τ ρ : ℝ} (hC : EScale n L Δ τ ρ) : 4 ∣ n :=
  dvd_trans (by norm_num : 4 ∣ 128) hC.dvd_exp

/-- Some exponent `2 ^ k` has scales. -/
private theorem exists_escale : ∃ (k : ℕ) (L Δ τ ρ : ℝ), EScale
    (2 ^ k) L Δ τ ρ ∧ 0 < τ ∧ τ ≤ 1 := by
  refine ⟨233, 10 ^ 6, 10 ^ 16, 1 / 10 ^ 20, 10 ^ 21,
    ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨256, by norm_num, by norm_num⟩⟩,
      ⟨2 ^ 232, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
      by rw [Nat.log_pow (by norm_num)]; norm_num, by rw [Nat.log_pow (by norm_num)]⟩,
    by norm_num, by norm_num⟩

/-- **Overlap along a cone-free segment.** Let `g` and `h` move both ends of a long cone-free
segment little in the quotient distance, with `h ^ n` not a relator. Then `g` normalises a power
of `h` up to sign, after multiplying both by relators. -/
private theorem EStageInv.overlap_coneFree_elemOf {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d) (hC : ESConst n L Δ τ ρ) {a b g h : Γ}
    (hf : EConeFree d n L ρ a b) {A : ℝ}
    (hga : edq d n L ρ a (g * a) + 1 ≤ A) (hgb : edq d n L ρ b (g * b) + 1 ≤ A)
    (hha : edq d n L ρ a (h * a) + 1 ≤ A) (hhb : edq d n L ρ b (h * b) + 1 ≤ A)
    (hD : 51000 * A + 1000 * ρ + Δ + 38000 ≤ d a b) (hhn : h ^ n ∉ rel d n L) :
    ∃ k ∈ rel d n L, ∃ l ∈ rel d n L, k * g ∈ elemOf (l * h) := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ0 : 0 ≤ ρ := by linarith [hC.ρ_ge]
  have hA : 0 ≤ A := by linarith [edq_nonneg (n := n) (L := L) H hρ0 a (g * a)]
  obtain ⟨k, hk, l, hl, -, -, v, w, hc, hcv, hcw, -, -, -, -, -, -, -, -, -, hlv, hlw, hfar⟩ :=
    hS.toEStageFull.overlap_coneFree_even hC hf hga hgb hha hhb (by linarith)
  have hN := rel_normal (n := n) (L := L) H
  have hpow : ∀ m : ℕ, ∃ k' ∈ rel d n L, (l * h) ^ m = k' * h ^ m := by
    intro m
    induction m with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨k', hk', e⟩ := ih
      refine ⟨k' * (h ^ m * l * (h ^ m)⁻¹), mul_mem hk' (hN.conj_mem l hl _), ?_⟩
      rw [pow_succ, e, pow_succ]
      group
  have hln : (l * h) ^ n ≠ 1 := by
    intro e
    obtain ⟨k', hk', e'⟩ := hpow n
    apply hhn
    have : k' * h ^ n = 1 := e'.symm.trans e
    rw [eq_inv_of_mul_eq_one_right this]
    exact inv_mem hk'
  have hcE := hS.toEStageFull.axl_of_chain hC.toEConst hS.torsionBall (by norm_num : 4 ≤ 480)
    (hS.chain.weak le_rfl) (l * h) _ v w (50 * A + 33) hln hc (by linarith) (by linarith)
    hlv hlw (by linarith)
  exact ⟨k, hk, l, hl, hS.toEStage.mem_elemOf_of_comm' hC.pos hC.τ_pos hcE⟩

/-- **Commutators fixing translates of a visible class.** Let `g` and `h` move both ends of a lift
with `edc ≤ edq + 1` little, let `E` be visible with a threshold leaving room for `ℓ` translates
by `h`, and `F` visible far from it. Then the conjugates of the image of the commutator of `g` and
`h` by the powers `h ^ j`, `|j| ≤ ℓ`, all lie in the image of `E`. -/
private theorem EStageInv.comm_mem_conjInter {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d) (hC : ESConst n L Δ τ ρ) [(rel d n L).Normal] {x y g h : Γ}
    (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    (hg : EMoves d n L ρ (200 * L * ρ) x y g) (hh : EMoves d n L ρ (200 * L * ρ) x y h)
    {ℓ : ℕ} {E F : EAxisId d n L}
    (hE : EVisibleM hS.lhyp ρ (1000 * L * ρ + ℓ * (200 * L * ρ)) x y E)
    (hF : EVisible hS.lhyp ρ x y F)
    (hd : 5000 * L * ρ + ℓ * (200 * L * ρ) ≤ |ecoord ρ x E - ecoord ρ x F|) :
    QuotientGroup.mk' (rel d n L) ((h * g)⁻¹ * (g * h)) ∈
      conjInter (E.1.map (QuotientGroup.mk' (rel d n L))) (QuotientGroup.mk' (rel d n L) h) ℓ := by
  have hρ := hC.rho_ge
  have hL := hC.L_ge
  have hM : 0 ≤ 200 * L * ρ := by positivity
  have key : ∀ j : ℤ, |j| ≤ ℓ → (QuotientGroup.mk' (rel d n L) h) ^ j *
      QuotientGroup.mk' (rel d n L) ((h * g)⁻¹ * (g * h)) *
      ((QuotientGroup.mk' (rel d n L) h) ^ j)⁻¹ ∈ E.1.map (QuotientGroup.mk' (rel d n L)) := by
    intro j hj
    have hmj := EStageFull.EMoves.zpow' hS.toEStageFull hC hM hh (-j)
    have hnat : (((-j).natAbs : ℕ) : ℝ) ≤ ℓ := by
      have : ((-j).natAbs : ℤ) ≤ ℓ := by rw [Int.natAbs_neg, Int.natCast_natAbs]; exact hj
      exact_mod_cast this
    have hprod : ((-j).natAbs : ℝ) * (200 * L * ρ) ≤ ℓ * (200 * L * ρ) :=
      mul_le_mul_of_nonneg_right hnat hM
    have hvis := hS.toEStageFull.visible_ecj_of_visibleM hC hE hmj (by linarith)
    have hcoord := hS.toEStageFull.coord_move hC x (h ^ (-j)) E
    have hd' : 5000 * L * ρ ≤
        |ecoord ρ x (ecj hS.lhyp (h ^ (-j)) E) - ecoord ρ x F| := by
      have t1 := abs_sub_le (ecoord ρ x E) (ecoord ρ x (ecj hS.lhyp (h ^ (-j)) E))
        (ecoord ρ x F)
      have t2 : |ecoord ρ x E - ecoord ρ x (ecj hS.lhyp (h ^ (-j)) E)| ≤
          ((-j).natAbs : ℝ) * (200 * L * ρ) := by
        rw [abs_sub_comm]; exact hcoord.trans hmj.1
      linarith
    have hfix := hS.toEStageFull.fixed_comm hC hmin hvis hF hd' hg hh
    obtain ⟨l, hl, hlc⟩ := hS.toEStageFull.mem_of_fixes hC hfix
    change l * ((h * g)⁻¹ * (g * h)) ∈ conjS (h ^ (-j)) E.1 at hlc
    rw [mem_conjS] at hlc
    refine ⟨_, hlc, ?_⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow,
      show QuotientGroup.mk' (rel d n L) l = 1 from (QuotientGroup.eq_one_iff l).2 hl, one_mul,
      zpow_neg, inv_inv]
  exact fun j hj => key j hj

/-- **The apex chain property** with parameter `ℓ` of the quotient of a stage: an element of the
quotient whose conjugates by the powers `h ^ j`, `|j| ≤ ℓ`, all lie in the image of one class
normalises a power of `h` up to sign. -/
private def ApexChain (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) [(rel d n L).Normal] (ℓ : ℕ) : Prop :=
  ∀ E : Subgroup Γ, IsEClass d n L E → ∀ c h : Γ ⧸ rel d n L,
    c ∈ conjInter (E.map (QuotientGroup.mk' (rel d n L))) h ℓ → c ∈ elemOf h

/-- Assume `EStageInv`, `EScale`, an `EStage` structure on the quotient and `ApexChain` of radius
`2 * Nat.log 2 n + 2`. On an `ENrm` segment with `edc ≤ edq + 1 ≤ 50 * Δ * ρ` and
`edq ≥ 9 * Δ * ρ`, let `g,h` move both ends by at most `200 * L * ρ` in the quotient distance. If
`h ^ n` is not a relator, the image of `g` normalises a positive power of the image of `h` up to
sign. -/
private theorem EStageInv.overlap_windowM {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]
    {δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ} (hδ : EStage n L Δ τ δ) {x y g h : Γ}
    (hn : EStageFull.ENrm d n L x y) (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    (hR : edq d n L ρ x y + 1 ≤ 50 * Δ * ρ) (hl : 9 * Δ * ρ ≤ edq d n L ρ x y)
    (hg : EMoves d n L ρ (200 * L * ρ) x y g) (hh : EMoves d n L ρ (200 * L * ρ) x y h)
    (hhn : h ^ n ∉ rel d n L) (happ : ApexChain d n L (2 * Nat.log 2 n + 2)) :
    QuotientGroup.mk' (rel d n L) g ∈ elemOf (QuotientGroup.mk' (rel d n L) h) := by
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hΔ := mul_le_mul_of_nonneg_right hC.large hρ0
  have hΔ0 : 0 ≤ Δ := by linarith [hC.Δ_ge, hC.L_ge]
  have hΔρ : 10000 * Δ ≤ Δ * ρ := by nlinarith
  have hroom := mul_le_mul_of_nonneg_right hC.apexRoom hρ0
  have hMΔ : 1000 * L * ρ + ((2 * Nat.log 2 n + 2 : ℕ) : ℝ) * (200 * L * ρ) ≤ Δ * ρ := by
    nlinarith
  have hL0 : 0 ≤ L * ρ := by nlinarith [hC.L_ge]
  have hℓ0 : (0 : ℝ) ≤ ((2 * Nat.log 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM1 : 1000 * L * ρ ≤ 1000 * L * ρ + ((2 * Nat.log 2 n + 2 : ℕ) : ℝ) * (200 * L * ρ) := by
    nlinarith
  have free : ∀ a b : Γ, d x a + d a y ≤ d x y + 1 → d x b + d b y ≤ d x y + 1 →
      Δ * ρ - 10 ≤ d a b → EConeFree d n L ρ a b →
      QuotientGroup.mk' (rel d n L) g ∈ elemOf (QuotientGroup.mk' (rel d n L) h) := by
    intro a b ha hb hd hf
    obtain ⟨k, hk, l, hl', he⟩ := hS.overlap_coneFree_elemOf hC.toESConst hf
      (hS.toEStageFull.window_key hC hmin ha hg) (hS.toEStageFull.window_key hC hmin hb hg)
      (hS.toEStageFull.window_key hC hmin ha hh) (hS.toEStageFull.window_key hC hmin hb hh)
      (by linarith) hhn
    have h1 := map_mem_elemOf (QuotientGroup.mk' (rel d n L)) he
    rwa [map_mul, map_mul, show QuotientGroup.mk' (rel d n L) k = 1 from
      (QuotientGroup.eq_one_iff _).2 hk, show QuotientGroup.mk' (rel d n L) l = 1 from
      (QuotientGroup.eq_one_iff _).2 hl', one_mul, one_mul] at h1
  rcases hS.toEStageFull.windowM hC hn hMΔ hmin hR hl (2 * Δ * ρ) le_rfl (by linarith) with
    ⟨a, b, ha, hb, hd, hf⟩ | ⟨E, hE, -, hE2⟩
  · exact free a b ha hb hd hf
  rcases hS.toEStageFull.windowM hC hn hMΔ hmin hR hl (6 * Δ * ρ) (by linarith) le_rfl with
    ⟨a, b, ha, hb, hd, hf⟩ | ⟨F, hF, hF1, -⟩
  · exact free a b ha hb hd hf
  have hF' : EVisible hS.lhyp ρ x y F := fun g' hg' => hF g' (hg'.mono hM1)
  have hd : 5000 * L * ρ + ((2 * Nat.log 2 n + 2 : ℕ) : ℝ) * (200 * L * ρ) ≤
      |ecoord ρ x E - ecoord ρ x F| := le_abs.mpr (.inr (by linarith))
  have hc := happ E.1 E.2 _ _ (hS.comm_mem_conjInter hC.toESConst hmin hg hh hE hF' hd)
  rw [map_mul, map_inv, map_mul, map_mul] at hc
  exact hδ.mem_elemOf_of_comm' hC.pos hC.τ_pos hc

/-- For `EStageInv` and `EScale`, the rescaled quotient satisfying `EStage` has the overlap
property if `ApexChain` holds at radius `2 * Nat.log 2 n + 2`. -/
private theorem EStageInv.next_overlapE {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]
    {δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ} (hδ : EStage n L Δ τ δ)
    (happ : ApexChain d n L (2 * Nat.log 2 n + 2))
    (he : ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ)) :
    ∀ g h x y : Γ ⧸ rel d n L, δ x (g * x) ≤ 10 * L → δ y (g * y) ≤ 10 * L →
      δ x (h * x) ≤ 10 * L → δ y (h * y) ≤ 10 * L → Δ ≤ δ x y → h ^ n ≠ 1 →
      g ∈ elemOf h := by
  intro g' h' x' y' hgx hgy hhx hhy hxy hhn
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g'
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective h'
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x'
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y'
  have H := hS.lhyp
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hp10 : 0 < 10 * ρ := by linarith
  have hΔ1 : 10000 ≤ Δ := by linarith [hC.Δ_ge, hC.L_ge]
  have hΔρ : 10000 * ρ ≤ Δ * ρ := by nlinarith
  rw [← QuotientGroup.mk_mul, he, div_le_iff₀ hp10] at hgx hgy hhx hhy
  rw [he, le_div_iff₀ hp10] at hxy
  obtain ⟨m, hm1, hm2⟩ := hS.toEStageFull.edq_geo hC.toESConst (x := x) (y := y)
    (t := 10 * Δ * ρ) (by nlinarith) (by linarith)
  rw [abs_le] at hm1
  have Q := hS.toEStageFull.edq_hyp hC.toESConst
  have cv : ∀ u : Γ, edq d n L ρ x (u * x) ≤ 10 * L * (10 * ρ) →
      edq d n L ρ y (u * y) ≤ 10 * L * (10 * ρ) →
      edq d n L ρ m (u * m) ≤ 10 * L * (10 * ρ) + 13 * ρ := fun u h1 h2 => by
    have := Q.convex h1 h2 (edq_mul H hρ0 u x m) (edq_mul H hρ0 u y m) hm2
    linarith
  obtain ⟨k, hk, hk1, hk2⟩ := hS.toEStageFull.exists_nrm hC.toESConst x m
  have hN := rel_normal (n := n) (L := L) H
  have disp : ∀ u : Γ, edq d n L ρ (k * m) (u * (k * m)) = edq d n L ρ m (u * m) := fun u => by
    have e1 : u * (k * m) = (u * k * u⁻¹) * (u * m) := by group
    rw [e1, edq_rel_right H hρ0 (hN.conj_mem k hk u), edq_rel_left H hρ0 hk]
  have hxz : edq d n L ρ x (k * m) = edq d n L ρ x m := edq_rel_right H hρ0 hk x m
  have hgM : EMoves d n L ρ (200 * L * ρ) x (k * m) g :=
    ⟨by linarith, by rw [disp]; linarith [cv g hgx hgy]⟩
  have hhM : EMoves d n L ρ (200 * L * ρ) x (k * m) h :=
    ⟨by linarith, by rw [disp]; linarith [cv h hhx hhy]⟩
  have hhn' : h ^ n ∉ rel d n L := fun hm => hhn (by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hm)
  exact hS.overlap_windowM hC hδ hk2 (by rw [hxz]; exact hk1) (by rw [hxz]; linarith)
    (by rw [hxz]; linarith) hgM hhM hhn' happ

/-- Propagation of the chain condition across a power quotient. -/
private theorem EStageInv.next_chain {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d)
    (hC : EScale n L Δ τ ρ) [(rel d n L).Normal] :
    ChainSix (Γ ⧸ rel d n L) := by
  obtain ⟨m, hm⟩ := hC.dvd_exp
  exact hS.toEStageFull.chainSix_quotient hC hm hS.proper hS.chain

/-- All conditions of a stage propagate given the chain condition in the quotient. -/
private theorem EStageInv.next_even_of_chain {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d) (hC : EScale n L Δ τ ρ) [(rel d n L).Normal]
    {δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ} (hδ : EStage n L Δ τ δ)
    (he : ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ))
    (hc : ChainSix (Γ ⧸ rel d n L)) : EStageInv n L Δ τ δ := by
  have H := hS.toEStageFull
  have hpr := H.finiteBalls_quotient hC.toESConst he hS.proper
  have hm := H.realisations_quotient hC.toESConst hC.four_dvd hC.small hS.realisations
  have hs := H.separatedPair_quotient hC.toESConst he hS.separated
  have ht := H.torsionBall_quotient hC hδ he hS.proper hS.torsionBall
  have hcan := fun E hE => hδ.canonical hC.toEConst hpr hm (E := E) hE
  have hap : ApexChain d n L (2 * Nat.log 2 n + 2) := by
    intro E hE c h hmem
    have hlen : 4 ≤ 2 * Nat.log 2 n + 2 := by have := hC.seven; omega
    exact hc.weak hlen _ (H.finite_class_image hC.toESConst he hS.proper hE) h c hmem
  exact ⟨⟨hδ, hS.next_overlapE hC hδ hap he, hcan, hs.nonelem hcan⟩, hpr, hm, hs, ht, hc⟩

/-- The quotient stage with the rescaled distance satisfies the even invariant. -/
private theorem EStageInv.next_even {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ} (hS : EStageInv n L Δ τ d)
    (hC : EScale n L Δ τ ρ) [(rel d n L).Normal] {δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ}
    (hδ : EStage n L Δ τ δ)
    (he : ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) = edq d n L ρ x y / (10 * ρ)) :
    EStageInv n L Δ τ δ :=
  hS.next_even_of_chain hC hδ he (hS.next_chain hC)

/-- **The step of exponent `2 ^ k`**: the quotient of a stage by its relators, with the quotient
distance rescaled by `1 / (10 ρ)`, is again a stage, and the quotient map contracts distances by
`1 / 2`. -/
private theorem EStageInv.next_stage {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}
    (hS : EStageInv n L Δ τ d)
    (hC : EScale n L Δ τ ρ) [(rel d n L).Normal] :
    ∃ δ : Γ ⧸ rel d n L → Γ ⧸ rel d n L → ℝ, EStageInv n L Δ τ δ ∧
      ∀ x y : Γ, δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ d x y / 2 := by
  obtain ⟨δ, hδ, he, hle⟩ := hS.toEStageFull.next_estage hC.toESConst hC.small
  exact ⟨δ, hS.next_even hC hδ he, hle⟩

/-- At exponent one the free group's growth dichotomy separates the identity from every other
word. The same growth bound thus works at any exponent; the free group's overlap estimate is
also independent of the exponent. -/
private theorem free_stageInv {n : ℕ} {L Δ τ : ℝ} (hC : EConst n L Δ τ) (hτ1 : τ ≤ 1) :
    EStageInv n L Δ τ wd := by
  have h₁ := MathlibExt.GroupTheory.BoundedBurnsideProblem.stage_zero
    (show Const 1 L Δ τ from ⟨odd_one, hC.L_ge, hC.Δ_ge, hC.τ_pos, hC.tube⟩) hτ1
  have hS : EStage n L Δ τ wd := by
    refine ⟨h₁.lhyp, h₁.geo, h₁.unbounded, h₁.nonab, fun g => ?_⟩
    rcases h₁.lox g with hg | hg
    · rw [pow_one] at hg
      exact Or.inl (by rw [hg, one_pow])
    · exact Or.inr hg
  have hc := fun E hE => hS.canonical hC free_finiteBalls (free_realisations n) (E := E) hE
  refine ⟨⟨hS, ?_, hc, free_separatedPair.nonelem hc⟩, free_finiteBalls, free_realisations n,
    free_separatedPair, free_torsionBall hC.pos, free_chainSix⟩
  intro g h x y hgx hgy hhx hhy hxy _
  have he := h₁.overlap g h x y hgx hgy hhx hhy hxy
  exact ⟨1, one_pos, Or.inl (by rw [pow_one, he.eq, mul_inv_cancel_right])⟩

/-- **The even tower** holds, with stages satisfying `EStageInv`. -/
theorem evenTower : EvenTower := by
  obtain ⟨k, L, Δ, τ, ρ, hC, hτ0, hτ1⟩ := exists_escale
  have h₀ := free_stageInv hC.toEConst hτ1
  refine ⟨k, L, Δ, τ, 1 / 2, ⟨hτ0, hτ1⟩, by norm_num, by norm_num, h₀.toEStage,
    fun D => EStageInv (2 ^ k) L Δ τ D.d, h₀, fun D hD => ?_⟩
  let : (rel D.d (2 ^ k) L).Normal := rel_normal hD.lhyp
  obtain ⟨δ, hδ, hle⟩ := hD.next_stage hC
  let q := QuotientGroup.mk' (rel D.d (2 ^ k) L)
  refine ⟨⟨D.Γ ⧸ rel D.d (2 ^ k) L, q.comp D.π, QuotientGroup.mk_surjective.comp D.surjective, δ,
    hδ.toEStage⟩, q, hδ, rfl, fun x y => ?_⟩
  change δ (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ 1 / 2 * D.d x y
  linarith [hle x y]

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
