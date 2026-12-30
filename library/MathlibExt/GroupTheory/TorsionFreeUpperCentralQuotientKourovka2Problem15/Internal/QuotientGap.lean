/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.QuotientHyperbolic

import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import MathlibExt.GroupTheory.SmallCancellation.Internal.Displacement
import MathlibExt.GroupTheory.SmallCancellation.Internal.Orbits
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.PrimitiveRoots

/-!
# The gap in the quotient of the cone-off

Let the relator set of a stage be admissible at threshold `T`, let the cone-off be hyperbolic with
constant `Δ`, and let `N'` be the next normal subgroup. This file proves `k ≤ c d(x₀, tᵏ x₀)` for
every `k` and every `t` with `tⁿ ∉ N'⟨z⟩`:

* in the cone-off, with `c = rhoc δ D C T Q`, if `r₀ ≥ 1`, `δ ≥ 1`, `T ≥ 2 D + 12 δ + 4` and the
  axes are `Q`-quasi-convex (`cone_gap_survivor`). This constant does not depend on the gap constant
  `ρ` of the stage;
* in the quotient of the cone-off by `N'`, with `c = 2 ^ K₀`, if this holds in the cone-off with
  `c = ρc`, and `Δ ≥ 1`, `r₀ ≥ 10 ^ 9 Δ`, `4 (r₀ + 1) 2 ^ r₀ ρ < n`, `ρc e + 1 < 2 ^ (K₀ + 1)` and
  `15 e + 15 ≤ r₀` for `e = (K₀ + 1) (2 K₀ + 1) (7 delQ Δ + 1)` (`gap_of_conegap`).
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

section GapRed
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- **The gap in the quotient**: let the relator set be admissible, and let the cone-off be
hyperbolic with constant `Δ ≥ 1`, `r₀ ≥ 10 ^ 9 Δ` and `4 (r₀ + 1) 2 ^ r₀ ρ < n`. Suppose that
`k ≤ ρc d(x₀, tᵏ x₀)` in the cone-off for every `k` and all `t` with `tⁿ ∉ N'⟨z⟩`, where `N'` is the
next normal subgroup, and that `ρc e + 1 < 2 ^ (K₀ + 1)` and `15 e + 15 ≤ r₀` for
`e = (K₀ + 1) (2 K₀ + 1) (7 delQ Δ + 1)`. Then every element `g` has `gⁿ ∈ N'⟨z⟩` or satisfies
`k ≤ 2 ^ K₀ d(x₀, gᵏ x₀)` for every `k` in the quotient. -/
theorem gap_of_conegap (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel)
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀)
    (hX : ConeHyp S x₀ Rel r₀ Δ) (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (ρc K₀ : ℕ)
    (hcone : ∀ t : Γ, t ^ n ∉ nextN z n N Rel ⊔ zpowers z → ∀ k : ℕ,
      k ≤ ρc * (S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩
        ⟨.base (S.act (t ^ k) x₀), trivial⟩)
    (hK₀ : ρc * ((K₀ + 1) * ((2 * K₀ + 1) * (7 * delQ Δ + 1))) + 1 < 2 ^ (K₀ + 1))
    (hr : 15 * ((K₀ + 1) * ((2 * K₀ + 1) * (7 * delQ Δ + 1))) + 15 ≤ r₀) (g : Γ) :
    g ^ n ∈ nextN z n N Rel ⊔ zpowers z ∨ ∀ k : ℕ, k ≤ 2 ^ K₀ *
      (stQ hs Rel hr₀).d (stPt hs Rel hr₀) ((stQ hs Rel hr₀).act (g ^ k) (stPt hs Rel hr₀)) := by
  classical
  have hP := nz_normal hz hs.normal
  have hNn := hs.normal
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  set N' := nextN z n N Rel with hN'def
  set F := coneRot hs hz hRel hr₀ hX hn with hFdef
  set Xq := stQ hs Rel hr₀ with hXq
  set y₀ := stPt hs Rel hr₀ with hy₀
  obtain ⟨δb, hδb⟩ : ∃ δb, δb = 2 * (8 * (600560 * Δ + 36) + 7) + 1 := ⟨_, rfl⟩
  rw [show delQ Δ = δb from hδb.symm] at hK₀ hr
  set B' := (K₀ + 1) * ((2 * K₀ + 1) * (7 * δb + 1)) with hB'
  by_cases hg : g ^ n ∈ N' ⊔ zpowers z
  · exact Or.inl hg
  right
  have h4 : ∀ x y u v : Xq.V, Xq.d x y + Xq.d u v ≤
      max (Xq.d x u + Xq.d y v) (Xq.d x v + Xq.d y u) + 2 * δb :=
    fun x y u v => hδb ▸ stQ_four hs hz hRel hr₀ hΔ (by omega) hX hn x y u v
  set Xg := Xq.toG δb h4 with hXg
  -- the displacement function along the orbit of `y₀`
  set f : ℕ → ℕ := fun k => Xq.d y₀ (Xq.act (g ^ k) y₀) with hf
  have hf0 : f 0 = 0 := by simp only [hf, pow_zero, Xq.act_one, Xq.d_self]
  have hfsub : ∀ a b, f (a + b) ≤ f a + f b := by
    intro a b
    simp only [hf]
    rw [pow_add, Xq.act_mul]
    have t := Xq.d_tri y₀ (Xq.act (g ^ a) y₀) (Xq.act (g ^ a) (Xq.act (g ^ b) y₀))
    rw [Xq.act_iso] at t
    exact t
  have hfmul : ∀ r, f r ≤ r * f 1 := by
    intro r
    induction r with
    | zero => rw [hf0]; omega
    | succ r ih => have := hfsub r 1; rw [Nat.succ_mul]; omega
  rcases Xg.doubling_alt g y₀ K₀ with ⟨i, hi, x, hgood⟩ | ⟨x, hx⟩
  · -- some power `g ^ 2 ^ i` has a good point: linear growth
    have hslope := Xg.slope_one_of_good (by omega) (g ^ 2 ^ i) x hgood
    have hev := Xg.gap_everywhere (x₀ := x) (R := g ^ 2 ^ i) (ρ := 1)
      (fun k => by rw [one_mul]; exact hslope k) y₀
    have hlow : ∀ k m, f k ≤ 2 ^ m → k ≤ 2 ^ i * (f k + 0 * m + (2 ^ i * f 1 + 1)) := by
      intro k m _
      obtain ⟨q, r, hr', rfl⟩ : ∃ q r, r < 2 ^ i ∧ k = 2 ^ i * q + r :=
        ⟨k / 2 ^ i, k % 2 ^ i, Nat.mod_lt _ (by positivity), (Nat.div_add_mod k (2 ^ i)).symm⟩
      have h1 := hev (q : ℤ)
      rw [Int.natAbs_natCast, one_mul, zpow_natCast, ← pow_mul] at h1
      have h2 : Xg.d y₀ (Xg.act (g ^ (2 ^ i * q)) y₀) ≤ f (2 ^ i * q + r) + f r := by
        change Xq.d y₀ (Xq.act (g ^ (2 ^ i * q)) y₀) ≤ _
        simp only [hf]
        have t := Xq.d_tri y₀ (Xq.act (g ^ (2 ^ i * q + r)) y₀) (Xq.act (g ^ (2 ^ i * q)) y₀)
        have e : Xq.d (Xq.act (g ^ (2 ^ i * q + r)) y₀) (Xq.act (g ^ (2 ^ i * q)) y₀) =
            Xq.d y₀ (Xq.act (g ^ r) y₀) := by
          rw [pow_add, Xq.act_mul, Xq.act_iso, Xq.d_comm]
        omega
      have h3 := hfmul r
      have h4' : r * f 1 ≤ 2 ^ i * f 1 := Nat.mul_le_mul_right _ hr'.le
      have e1 : 2 ^ i * (f (2 ^ i * q + r) + 0 * m + (2 ^ i * f 1 + 1)) =
          2 ^ i * (f (2 ^ i * q + r) + 2 ^ i * f 1) + 2 ^ i := by ring
      have e2 : 2 ^ i * q ≤ 2 ^ i * (f (2 ^ i * q + r) + 2 ^ i * f 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    intro k
    have := fekete f hf0 hfsub (2 ^ i) 0 (2 ^ i * f 1 + 1) hlow k
    exact le_trans this (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi))
  · -- one vertex is moved little by many consecutive powers
    exfalso
    have hcb := Xg.disp_binary g x ((2 * K₀ + 1) * (7 * δb + 1)) (K₀ + 1) (fun i hi => by
      refine le_trans (hx i (by omega)) (Nat.mul_le_mul_right _ (by omega)))
    induction x using Quotient.inductionOn with | h x => ?_
    have e : ∀ p q : (S.coneOff x₀ Rel r₀ hr₀).V, Xq.d ⟦p⟧ ⟦q⟧ = F.dK p q :=
      fun p q => stQ_d hs hz hRel hr₀ hX hn p q
    by_cases hA : ∃ v ∈ F.apex, 2 * F.dK x v + B' < 2 * (r₀ + 1)
    · -- near an apex image: `g` fixes it, hence is periodic
      obtain ⟨v, hv, hxv⟩ := hA
      have h1 : Xq.d ⟦x⟧ (Xq.act g ⟦x⟧) ≤ B' := by
        have := hcb 1 (by have : 1 < 2 ^ (K₀ + 1) := Nat.one_lt_two_pow (by omega); omega)
        rwa [pow_one] at this
      have h2 := Xq.disp_le g ⟦x⟧ ⟦v⟧
      rw [e x v] at h2
      obtain ⟨c, r, hr, j, i, hcj⟩ :=
        fix_apex_image hs hz hr₀ g v hv (lt_of_le_of_lt h2 (by omega))
      exact hg (periodic_of_conj hs hz g c r hr j i hcj)
    · -- far from the apex images: the powers lift, contradicting the cone-off gap
      push Not at hA
      obtain ⟨y, hy⟩ : ∃ y : (coneX hs Rel hr₀ hX).V, y = x := ⟨x, rfl⟩
      subst hy
      have hact : ∀ (h : Γ) (u : (coneX hs Rel hr₀ hX).V),
          (coneX hs Rel hr₀ hX).act (h : Γ ⧸ (N ⊔ zpowers z)) u = S.CVactV h u :=
        fun h u => GSpace.descend_act _ _ _ _ _
      have hd : ∀ r < 2 ^ (K₀ + 1),
          F.dK y ((coneX hs Rel hr₀ hX).act ((g : Γ ⧸ (N ⊔ zpowers z)) ^ r) y) ≤ B' := by
        intro r hr
        rw [← QuotientGroup.mk_pow, hact]
        exact le_of_eq_of_le (e y _).symm (hcb r hr)
      have hl : ∀ v ∈ F.apex, r₀ - B' < F.dK y v := fun v hv => by
        have := hA v hv
        omega
      obtain ⟨κ₁, hκ₁, key⟩ := F.lift_powers hΔ (by omega) hl (by omega)
        (g : Γ ⧸ (N ⊔ zpowers z)) (Nat.one_lt_two_pow (by omega)) hd
      set h := κ₁ * (g : Γ ⧸ (N ⊔ zpowers z)) with hhdef
      obtain ⟨-, hlast⟩ := key (2 ^ (K₀ + 1) - 1) (by omega)
      obtain ⟨k₁, hk₁, hk₁e⟩ := K_le_map hs hz hRel hr₀ hX hn hκ₁
      rw [QuotientGroup.mk'_apply] at hk₁e
      have ht : (k₁ * g) ^ n ∉ N' ⊔ zpowers z := by
        intro hmem
        apply hg
        have hM := nz_normal hz hN'
        rw [← QuotientGroup.eq_one_iff] at hmem ⊢
        have e1 : ((k₁ * g : Γ) : Γ ⧸ (N' ⊔ zpowers z)) = (g : Γ ⧸ (N' ⊔ zpowers z)) := by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k₁).2 (mem_sup_left hk₁), one_mul]
        rwa [QuotientGroup.mk_pow, e1, ← QuotientGroup.mk_pow] at hmem
      have hc := hcone (k₁ * g) ht
      have hth : ((k₁ * g : Γ) : Γ ⧸ (N ⊔ zpowers z)) = h := by
        rw [QuotientGroup.mk_mul, hk₁e]
      have hev := (coneX hs Rel hr₀ hX).gap_everywhere
        (x₀ := (⟨.base x₀, trivial⟩ : (coneX hs Rel hr₀ hX).V)) (R := h) (ρ := ρc) (fun k => by
          rw [← hth, ← QuotientGroup.mk_pow, show (coneX hs Rel hr₀ hX).act
            (((k₁ * g) ^ k : Γ) : Γ ⧸ (N ⊔ zpowers z)) ⟨.base x₀, trivial⟩ =
            S.CVactV ((k₁ * g) ^ k) ⟨.base x₀, trivial⟩ from hact _ _]
          exact hc k) y ((2 ^ (K₀ + 1) - 1 : ℕ) : ℤ)
      rw [Int.natAbs_natCast, zpow_natCast] at hev
      have : ρc * (coneX hs Rel hr₀ hX).d y ((coneX hs Rel hr₀ hX).act (h ^ (2 ^ (K₀ + 1) - 1)) y) ≤
          ρc * B' := Nat.mul_le_mul_left _ hlast
      omega

/-- The cone-off gap constant for surviving elements under the hypotheses of `cone_gap_survivor`. -/
abbrev rhoc (δ D C T Q : ℕ) : ℕ :=
  2 * (40 + 82 * C + (8 * (13 * ((7 * δ + 3) * ((14 * δ + 5) * (7 * δ + 1))) + 50 * δ + 6) +
    40 * δ + 4 + D + C * (16 * (13 * ((7 * δ + 3) * ((14 * δ + 5) * (7 * δ + 1))) + 50 * δ + 6) +
      80 * δ + 8 + 4 * Q + 2 * T)))

/-- **The gap in the cone-off**: let `δ ≥ 1` and `T ≥ 2 D + 12 δ + 4`, let the cone-off, of height
`r₀ ≥ 1`, be hyperbolic, and let the relator set be admissible at threshold `T`, with
`Q`-quasi-convex axes. Then every element `t` with `tⁿ ∉ N'⟨z⟩`, where `N'` is the next normal
subgroup, satisfies `k ≤ rhoc δ D C T Q · d(x₀, tᵏ x₀)` for every `k` in the cone-off. -/
theorem cone_gap_survivor (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    (hδ : 1 ≤ δ) {T : ℕ} (hT : 2 * D + 12 * δ + 4 ≤ T) {Rel : Set Γ}
    (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hX : ConeHyp S x₀ Rel r₀ Δ) (Q : ℕ)
    (hQ' : ∀ Y ∈ S.axes x₀ Rel, S.QConvex Y Q) {t : Γ}
    (ht : t ^ n ∉ nextN z n N Rel ⊔ zpowers z) (k : ℕ) :
    k ≤ rhoc δ D C T Q * (S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩
      ⟨.base (S.act (t ^ k) x₀), trivial⟩ := by
  classical
  set KJ := 13 * ((7 * δ + 3) * ((14 * δ + 5) * (7 * δ + 1))) + 50 * δ + 6 with hKJ
  have hfar : ∀ y, T < S.d y (S.act t y) + 2 * D :=
    survivor_far hs hz (by omega) hRel ht
  have hslope : ∀ y m, m ≤ S.d y (S.act (t ^ m) y) :=
    fun y => S.slope_one_of_far hδ t (fun y' => by have := hfar y'; omega) y
  obtain ⟨a, ha⟩ := S.exists_min_disp t x₀
  set s := S.d a (S.act t a) with hsdef
  have hs1 : 12 * δ + 5 ≤ s := by have := hfar a; omega
  have hgrow := S.min_disp_growth t a ha (by omega)
  rw [← hsdef] at hgrow
  -- the orbit of `a` is quasi-convex
  obtain ⟨J', hJ', hqc⟩ := S.orbit_qc_log t 1 (fun y m => by rw [one_mul]; exact hslope y m) a
  have hJ'b : J' ≤ 7 * δ + 1 := by
    have : J' < 2 ^ J' := Nat.lt_two_pow_self
    omega
  have hKJb : 13 * ((J' + 1) * ((2 * J' + 1) * (7 * δ + 1))) + 50 * δ + 6 ≤ KJ := by
    have h1 : (J' + 1) * ((2 * J' + 1) * (7 * δ + 1)) ≤
        (7 * δ + 3) * ((14 * δ + 5) * (7 * δ + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    omega
  set Qt := 5 * s + KJ with hQt
  set A : Set S.V := {b | ∃ i : ℕ, b = S.act (t ^ i) a} with hAdef
  have hAne : A.Nonempty := ⟨a, 0, by rw [pow_zero, S.act_one]⟩
  have hAdisp : ∀ b ∈ A, S.d b (S.act t b) = s := by
    rintro _ ⟨i, rfl⟩
    rw [← S.act_mul, ← pow_succ', pow_succ, S.act_mul, S.act_iso]
  have hA : S.QConvex A Qt := by
    have half : ∀ i j : ℕ, i ≤ j → ∀ q, S.d (S.act (t ^ i) a) q + S.d q (S.act (t ^ j) a) =
        S.d (S.act (t ^ i) a) (S.act (t ^ j) a) → ∃ b ∈ A, S.d q b ≤ Qt := by
      intro i j hij q hq
      obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      have e1 : ∀ u, S.d (S.act (t ^ i) a) u = S.d a (S.act (t ^ i)⁻¹ u) := by
        intro u
        have := S.act_iso (t ^ i) a (S.act (t ^ i)⁻¹ u)
        rw [S.act_cancel_inv] at this
        exact this
      have e2 : ∀ u, S.d u (S.act (t ^ (i + d)) a) = S.d (S.act (t ^ i)⁻¹ u) (S.act (t ^ d) a) := by
        intro u
        have := S.act_iso (t ^ i) (S.act (t ^ i)⁻¹ u) (S.act (t ^ d) a)
        rw [S.act_cancel_inv, ← S.act_mul, ← pow_add] at this
        exact this
      have e3 : S.act (t ^ i)⁻¹ (S.act (t ^ (i + d)) a) = S.act (t ^ d) a := by
        rw [← S.act_mul]
        congr 1
        rw [pow_add]; group
      rw [e1, e2, e1, e3] at hq
      obtain ⟨i', hi', hd⟩ := hqc d _ hq
      refine ⟨S.act (t ^ (i + i')) a, ⟨i + i', rfl⟩, ?_⟩
      have := S.act_iso (t ^ i) (S.act (t ^ i)⁻¹ q) (S.act (t ^ i') a)
      rw [S.act_cancel_inv, ← S.act_mul, ← pow_add] at this
      rw [this]
      omega
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q hq
    rcases le_total i j with hij | hij
    · exact half i j hij q hq
    · refine half j i hij q ?_
      have c1 := S.d_comm (S.act (t ^ i) a) q
      have c2 := S.d_comm q (S.act (t ^ j) a)
      have c3 := S.d_comm (S.act (t ^ i) a) (S.act (t ^ j) a)
      omega
  -- the projection of a piece moves little
  set Ω₁ := (40 + 82 * C) * s + (8 * KJ + 40 * δ + 4 + D +
    C * (16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T)) with hΩ₁
  have hΩ₁ge : 40 * s + (8 * KJ + 40 * δ + 4) ≤ Ω₁ := by
    have h1 : 40 * s ≤ (40 + 82 * C) * s := Nat.mul_le_mul_right _ (by omega)
    rw [hΩ₁]; omega
  have hstep : ∀ e e' : S.V, (S.d e e' ≤ 1 ∨ ∃ Y ∈ S.axes x₀ Rel, e ∈ Y ∧ e' ∈ Y) →
      S.d (S.pr A e) (S.pr A e') ≤ Ω₁ := by
    intro e e' he
    by_cases hfar' : S.d (S.pr A e) (S.pr A e') ≤ 4 * Qt + 18 * δ + 2
    · omega
    push Not at hfar'
    rcases he with hedge | ⟨Y, hY, h1, h2⟩
    · have := GSpace.pr_lip hAne hA e e'
      omega
    · have hf := GSpace.pr_formula hAne hA e e' (by omega)
      have c0 := S.d_comm (S.pr A e') e'
      obtain ⟨q₁, hq₁, hq₁', hq₁''⟩ := GSpace.pr_near hAne hA e e' (by omega) (by omega)
      have hf2 := GSpace.pr_formula hAne hA e' e (by rw [S.d_comm]; omega)
      have c1 := S.d_comm e e'
      have c2 := S.d_comm (S.pr A e) e
      obtain ⟨q₂, hq₂, hq₂', hq₂''⟩ := GSpace.pr_near hAne hA e' e (by rw [S.d_comm]; omega)
        (by omega)
      have hYq := hQ' _ hY
      obtain ⟨y₁, hy₁, hy₁d⟩ := hYq e h1 e' h2 q₁ hq₁
      obtain ⟨y₂, hy₂, hy₂d⟩ := hYq e' h2 e h1 q₂ hq₂
      obtain ⟨g, R, hR, rfl⟩ := hY
      obtain ⟨_, ⟨i₁, rfl⟩, rfl⟩ := hy₁
      obtain ⟨_, ⟨i₂, rfl⟩, rfl⟩ := hy₂
      beta_reduce at hy₁d hy₂d
      have hov := survivor_overlap hs hz hRel ht hR g q₁ q₂
      have hRT := (hRel.1 hR).2.2
      -- displacements by `t` near the orbit
      have dt : ∀ q p, p ∈ A → S.d q (S.act t q) ≤ 2 * S.d q p + s := by
        intro q p hp
        have t1 := S.d_tri q p (S.act t q)
        have t2 := S.d_tri p (S.act t p) (S.act t q)
        have e1 := S.act_iso t p q
        have e2 := hAdisp p hp
        have c := S.d_comm p q
        omega
      -- displacements by the relator near its axis
      have dR : ∀ q (i : ℤ), S.d q (S.act (g * R * g⁻¹) q) ≤
          2 * S.d q (S.act g (S.act (R ^ i) x₀)) + T := by
        intro q i
        have t1 := S.d_tri q (S.act g (S.act (R ^ i) x₀)) (S.act (g * R * g⁻¹) q)
        have t2 := S.d_tri (S.act g (S.act (R ^ i) x₀))
          (S.act (g * R * g⁻¹) (S.act g (S.act (R ^ i) x₀))) (S.act (g * R * g⁻¹) q)
        have e1 := S.act_iso (g * R * g⁻¹) (S.act g (S.act (R ^ i) x₀)) q
        have e2 : S.d (S.act g (S.act (R ^ i) x₀))
            (S.act (g * R * g⁻¹) (S.act g (S.act (R ^ i) x₀))) = S.d x₀ (S.act R x₀) := by
          have : S.act (g * R * g⁻¹) (S.act g (S.act (R ^ i) x₀)) =
              S.act g (S.act (R ^ i) (S.act R x₀)) := by
            rw [← S.act_mul, ← S.act_mul, ← S.act_mul, ← S.act_mul]
            congr 1
            rw [show g * R * g⁻¹ * g * R ^ i = g * (R * R ^ i) by group, (Commute.self_zpow R i).eq,
              ← mul_assoc]
          rw [this, S.act_iso, S.act_iso]
        have c := S.d_comm q (S.act g (S.act (R ^ i) x₀))
        omega
      have a1 := dt q₁ (S.pr A e) (GSpace.pr_mem hAne e)
      have a2 := dt q₂ (S.pr A e') (GSpace.pr_mem hAne e')
      have b1 := dR q₁ i₁
      have b2 := dR q₂ i₂
      have t1 := S.d_tri (S.pr A e) q₁ (S.pr A e')
      have t2 := S.d_tri q₁ q₂ (S.pr A e')
      have c3 := S.d_comm (S.pr A e) q₁
      have hlin : C * (2 * (4 * Qt + 20 * δ + 2) + s + (2 * (4 * Qt + 20 * δ + 2) + s) +
          (2 * Q + T) + (2 * Q + T)) ≤ C * (82 * s + 16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmono : C * (S.d q₁ (S.act t q₁) + S.d q₂ (S.act t q₂) +
          S.d q₁ (S.act (g * R * g⁻¹) q₁) + S.d q₂ (S.act (g * R * g⁻¹) q₂)) ≤
          C * (2 * (4 * Qt + 20 * δ + 2) + s + (2 * (4 * Qt + 20 * δ + 2) + s) +
            (2 * Q + T) + (2 * Q + T)) := Nat.mul_le_mul_left _ (by omega)
      have e5 : C * (82 * s + 16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T) + 40 * s =
          82 * C * s + 40 * s + C * (16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T) := by ring
      have e6 : (40 + 82 * C) * s = 40 * s + 82 * C * s := by ring
      omega
  -- the gap at the cone vertex above `a`
  have hcone_a : ∀ k : ℕ, k ≤ rhoc δ D C T Q * (S.coneGraph x₀ Rel r₀).dist ⟨.base a, trivial⟩
      ⟨.base (S.act (t ^ k) a), trivial⟩ := by
    intro k
    obtain ⟨p, hp⟩ := (S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀).exists_walk_length_eq_dist
      (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) ⟨.base (S.act (t ^ k) a), trivial⟩
    obtain ⟨m, e, hm, he0, hem, hpc⟩ := GSpace.walk_pieces hr₀ p.length a (S.act (t ^ k) a) p rfl
    have hsum : ∀ j ≤ m, S.d (S.pr A (e 0)) (S.pr A (e j)) ≤ j * Ω₁ := by
      intro j
      induction j with
      | zero => intro _; rw [S.d_self]; omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := hstep (e j) (e (j + 1)) (hpc j (by omega))
        have t := S.d_tri (S.pr A (e 0)) (S.pr A (e j)) (S.pr A (e (j + 1)))
        rw [Nat.succ_mul]; omega
    have h1 := hsum m le_rfl
    rw [he0, hem] at h1
    have d0 : S.d a (S.pr A a) = 0 := by
      have := GSpace.pr_min hAne a a ⟨0, by rw [pow_zero, S.act_one]⟩
      rw [S.d_self] at this; omega
    have d1 : S.d (S.act (t ^ k) a) (S.pr A (S.act (t ^ k) a)) = 0 := by
      have := GSpace.pr_min hAne (S.act (t ^ k) a) _ ⟨k, rfl⟩
      rw [S.d_self] at this; omega
    have t1 := S.d_tri a (S.pr A a) (S.act (t ^ k) a)
    have t2 := S.d_tri (S.pr A a) (S.pr A (S.act (t ^ k) a)) (S.act (t ^ k) a)
    have c1 := S.d_comm (S.pr A (S.act (t ^ k) a)) (S.act (t ^ k) a)
    have hg := hgrow k
    have hmΩ : m * Ω₁ ≤ p.length * Ω₁ := Nat.mul_le_mul_right _ hm
    rw [hp] at hmΩ
    -- arithmetic
    have hΩs : Ω₁ ≤ s * (40 + 82 * C + (8 * KJ + 40 * δ + 4 + D +
        C * (16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T))) := by
      set K₆ := 8 * KJ + 40 * δ + 4 + D + C * (16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T) with hK₆
      have h1 : K₆ ≤ s * K₆ := Nat.le_mul_of_pos_left _ (by omega)
      have e : s * (40 + 82 * C + K₆) = (40 + 82 * C) * s + s * K₆ := by ring
      rw [hΩ₁, e]; omega
    have hks : k * s ≤ 2 * (k * (s - 6 * δ - 2)) := by
      have : s ≤ 2 * (s - 6 * δ - 2) := by omega
      calc k * s ≤ k * (2 * (s - 6 * δ - 2)) := Nat.mul_le_mul_left _ this
        _ = 2 * (k * (s - 6 * δ - 2)) := by ring
    set L := (S.coneGraph x₀ Rel r₀).dist (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v})
      ⟨.base (S.act (t ^ k) a), trivial⟩ with hL
    have h3 : k * s ≤ s * (rhoc δ D C T Q * L) := by
      have h4 : 2 * (L * Ω₁) ≤ 2 * (L * (s * (40 + 82 * C + (8 * KJ + 40 * δ + 4 + D +
          C * (16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T))))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hΩs)
      have e7 : s * (rhoc δ D C T Q * L) = 2 * (L * (s * (40 + 82 * C + (8 * KJ + 40 * δ + 4 +
          D + C * (16 * KJ + 80 * δ + 8 + 4 * Q + 2 * T))))) := by
        simp only [rhoc, hKJ]; ring
      omega
    rw [Nat.mul_comm k s] at h3
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- transfer from `a` to `x₀`
  have hev := ((S.coneOff x₀ Rel r₀ hr₀).toG Δ hX).gap_everywhere
    (x₀ := (⟨.base a, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v})) (R := t) (ρ := rhoc δ D C T Q)
    hcone_a ⟨.base x₀, trivial⟩ (k : ℤ)
  rw [Int.natAbs_natCast, zpow_natCast] at hev
  exact hev

end GapRed

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
