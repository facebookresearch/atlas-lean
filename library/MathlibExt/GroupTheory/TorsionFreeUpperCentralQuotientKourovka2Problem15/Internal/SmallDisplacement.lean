/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.QuotientHyperbolic

import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.SmallCancellation.Internal.Displacement
import MathlibExt.GroupTheory.SmallCancellation.Internal.LoxodromicAction
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.PrimitiveRoots

/-!
# Small displacements in the quotient of the cone-off

Let the relator set of a stage be admissible, let the cone-off be hyperbolic with constant `Δ ≥ 1`
(`ConeHyp`), let `r₀ ≥ 10 ^ 9 Δ` and `4 (r₀ + 1) 2 ^ r₀ ρ < n`, and let `N'` be the next normal
subgroup. For `3 L + 2 delQ Δ ≤ L'`, `10 L' + 15 < r₀` and `E = 2 ^ (2 L') L'`, this file proves:

* `small_comm`: two elements that move two points of the quotient of the cone-off at distance at
  least `D + 4 C E + 2 L' + 1` by at most `L` commute modulo `N'`;
* `small_rot`: if `4 δ + 2 ≤ L` and the stage satisfies `AxNear` for `E` and `H`, two points of the
  quotient that are moved by at most `L` by an element `g ∉ N'⟨z⟩` with `gⁿ ∈ N'⟨z⟩` are at distance
  at most `2 (r₀ + H + L' + 3) + D + 2 C E + 2 L' + 1`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

section ConeSmall
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- **Commutation in the cone-off at small displacement**: if `r₀ ≥ 1` and `2 L ≤ r₀`, two elements
that move two vertices of the cone-off at distance at least `D + 4 C 2 ^ (2 L) L + 2 L + 1` by at
most `L` commute modulo `N`. -/
private theorem cone_small_comm (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {Rel : Set Γ}
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (L : ℕ) (hL : 2 * L ≤ r₀) (x y : {v // S.CVvalid x₀ Rel r₀ v})
    (g h : Γ) (hgx : (S.coneGraph x₀ Rel r₀).dist x (S.CVactV g x) ≤ L)
    (hgy : (S.coneGraph x₀ Rel r₀).dist y (S.CVactV g y) ≤ L)
    (hhx : (S.coneGraph x₀ Rel r₀).dist x (S.CVactV h x) ≤ L)
    (hhy : (S.coneGraph x₀ Rel r₀).dist y (S.CVactV h y) ≤ L)
    (hxy : D + C * (4 * (2 ^ (2 * L) * L)) + 2 * L + 1 ≤ (S.coneGraph x₀ Rel r₀).dist x y) :
    g * h * g⁻¹ * h⁻¹ ∈ N := by
  have high : ∀ w : {v // S.CVvalid x₀ Rel r₀ v}, L < S.lvl r₀ w.1 →
      (S.coneGraph x₀ Rel r₀).dist w (S.CVactV g w) ≤ L →
      (S.coneGraph x₀ Rel r₀).dist w (S.CVactV h w) ≤ L → g * h * g⁻¹ * h⁻¹ ∈ N := by
    intro w hw h1 h2
    obtain ⟨Y, hY, hc1, e1⟩ := high_stab hr₀ L g w hw h1
    obtain ⟨Y', hY', hc2, e2⟩ := high_stab hr₀ L h w hw h2
    obtain rfl : Y = Y' := by rw [hc1] at hc2; injection hc2
    obtain ⟨c, R, hR, rfl⟩ := hY
    obtain ⟨a, ha⟩ := cone_apex_stab hs hz (r₀ := r₀) c R ⟨c, R, hR, rfl⟩ g
      (Subtype.ext (congrArg GSpace.CVraw.apex e1))
    obtain ⟨b, hb⟩ := cone_apex_stab hs hz (r₀ := r₀) c R ⟨c, R, hR, rfl⟩ h
      (Subtype.ext (congrArg GSpace.CVraw.apex e2))
    refine comm_of_cosets hs.normal hz ?_ ha hb
    have : R ^ a * R ^ b = R ^ b * R ^ a := by rw [← zpow_add, ← zpow_add, add_comm]
    calc c * R ^ a * c⁻¹ * (c * R ^ b * c⁻¹) = c * (R ^ a * R ^ b) * c⁻¹ := by group
      _ = c * R ^ b * c⁻¹ * (c * R ^ a * c⁻¹) := by rw [this]; group
  by_cases hx : L < S.lvl r₀ x.1
  · exact high x hx hgx hhx
  by_cases hy : L < S.lvl r₀ y.1
  · exact high y hy hgy hhy
  push Not at hx hy
  apply hs.comm (S.foot x₀ x.1) (S.foot x₀ y.1) g h
  have a1 := foot_disp hr₀ L hL g x hx hgx
  have a2 := foot_disp hr₀ L hL g y hy hgy
  have a3 := foot_disp hr₀ L hL h x hx hhx
  have a4 := foot_disp hr₀ L hL h y hy hhy
  have hd := dist_le_foot hr₀ x y (by omega) (by omega)
  have hmono : C * (S.d (S.foot x₀ x.1) (S.act g (S.foot x₀ x.1)) +
      S.d (S.foot x₀ y.1) (S.act g (S.foot x₀ y.1)) +
      S.d (S.foot x₀ x.1) (S.act h (S.foot x₀ x.1)) +
      S.d (S.foot x₀ y.1) (S.act h (S.foot x₀ y.1))) ≤ C * (4 * (2 ^ (2 * L) * L)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- If `k g` and `k' h` commute modulo a normal subgroup containing `k` and `k'`, then so do `g` and
`h`. -/
private theorem comm_mod {N' : Subgroup Γ} (hN' : N'.Normal) {k k' g h : Γ} (hk : k ∈ N')
    (hk' : k' ∈ N')
    (H : (k * g) * (k' * h) * (k * g)⁻¹ * (k' * h)⁻¹ ∈ N') : g * h * g⁻¹ * h⁻¹ ∈ N' := by
  rw [← QuotientGroup.eq_one_iff] at H ⊢
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff k).2 hk,
    (QuotientGroup.eq_one_iff k').2 hk', one_mul] at H ⊢
  exact H

/-- **Displacement bounds propagate along paths of the cone-off away from the apices**: let the
relator set be admissible, and let the cone-off be hyperbolic with constant `Δ ≥ 1`, `r₀ ≥ 1500 Δ`,
`r₀ > 10 L + 15` and `4 (r₀ + 1) 2 ^ r₀ ρ < n`. If, modulo `nextN`, `g` moves every point of a path
by at most `L`, the path stays farther than `L + 2` from the apices, and a representative `g₁` of
`g` modulo `nextN` moves its first point by at most `L`, then `g₁` moves every point of the path by
at most `L`. -/
private theorem lift_path (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1500 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) {L : ℕ} (hL : 10 * L + 15 < r₀) (g g₁ : Γ)
    (hg₁ : g₁ * g⁻¹ ∈ nextN z n N Rel) (p : ℕ → {v // S.CVvalid x₀ Rel r₀ v}) (a b : ℕ)
    (hstep : ∀ i, a ≤ i → i < b → (S.coneGraph x₀ Rel r₀).dist (p i) (p (i + 1)) ≤ 1)
    (hmove : ∀ i, a ≤ i → i ≤ b →
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (p i) (S.CVactV g (p i)) ≤ L)
    (hfar : ∀ i, a ≤ i → i ≤ b → ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, v.1 = .apex Y) →
      L + 2 < (S.coneGraph x₀ Rel r₀).dist (p i) v)
    (h0 : (S.coneGraph x₀ Rel r₀).dist (p a) (S.CVactV g₁ (p a)) ≤ L) :
    ∀ i, a ≤ i → i ≤ b → (S.coneGraph x₀ Rel r₀).dist (p i) (S.CVactV g₁ (p i)) ≤ L := by
  classical
  have hP := nz_normal hz hs.normal
  set F := coneRot hs hz hRel hr₀ hX hn with hFdef
  have hact : ∀ (h : Γ) (y : (coneX hs Rel hr₀ hX).V),
      (coneX hs Rel hr₀ hX).act (h : Γ ⧸ (N ⊔ zpowers z)) y = S.CVactV h y :=
    fun h y => GSpace.descend_act _ _ _ _ _
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ → (coneX hs Rel hr₀ hX).V, p' = p := ⟨p, rfl⟩
  have key := F.lift_along hΔ (by omega) (L := L) (by omega) (g : Γ ⧸ (N ⊔ zpowers z)) p' a b
    (by rw [hp']; exact hstep)
    (fun i h1 h2 => by
      rw [hact, hp']
      have h4 := stQ_d hs hz hRel hr₀ hX hn (p i) (S.CVactV g (p i))
      exact le_of_eq_of_le h4.symm (hmove i h1 h2))
    (fun i h1 h2 v hv => by rw [hp']; exact hfar i h1 h2 v hv) (γ := (g₁ : Γ ⧸ (N ⊔ zpowers z)))
    (by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      exact nextN_le_K hs hz hRel hr₀ hX hn hg₁)
    (by rw [hact, hp']; exact h0)
  intro i h1 h2
  have := key i h1 h2
  rw [hact, hp'] at this
  exact this

/-- Let the relator set, the cone-off and `n` be as in `small_comm`. If the distance of `x` and `y`
in the cone-off is that of their images in the quotient, then an element that moves these images by
at most `L` moves the image of every point between `x` and `y` by at most `3 L + 2 delQ Δ`. -/
private theorem path_disp (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (L : ℕ) (x y : {v // S.CVvalid x₀ Rel r₀ v})
    (hxy : (S.coneGraph x₀ Rel r₀).dist x y =
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x y) (w : Γ)
    (h1 : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x (S.CVactV w x) ≤ L)
    (h2 : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) y (S.CVactV w y) ≤ L)
    (q : {v // S.CVvalid x₀ Rel r₀ v}) (hq : (S.coneGraph x₀ Rel r₀).dist x q +
      (S.coneGraph x₀ Rel r₀).dist q y = (S.coneGraph x₀ Rel r₀).dist x y) :
    (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q (S.CVactV w q) ≤ 3 * L + 2 * delQ Δ := by
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  have h4 := stQ_four hs hz hRel hr₀ hΔ (by omega) hX hn
  have d1 := (S.coneOff x₀ Rel r₀ hr₀).dmin_le_d (nextN z n N Rel) x q
  have d2 := (S.coneOff x₀ Rel r₀ hr₀).dmin_le_d (nextN z n N Rel) q y
  change _ ≤ (S.coneGraph x₀ Rel r₀).dist x q at d1
  change _ ≤ (S.coneGraph x₀ Rel r₀).dist q y at d2
  have d3 := (stQ hs Rel hr₀).d_tri (Quotient.mk _ x)
    (Quotient.mk _ q) (Quotient.mk _ y)
  change (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x y ≤
    (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x q +
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q y at d3
  exact ((stQ hs Rel hr₀).toG (delQ Δ) h4).between_disp
    (Quotient.mk _ x) (Quotient.mk _ y) (Quotient.mk _ q) w
    (show (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x q +
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q y =
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x y by omega) L h1 h2

/-- For `r₀ ≥ 1`, let a vertex `q` be within `a` of an apex `v`, and let `w` move the image of `q`
in the quotient by at most `b`. If `2 a + b < 2 (r₀ + 1)`, then `k w` fixes `v` for some
`k ∈ nextN`. -/
private theorem near_apex_fix (hs : Stage z δ D ρ n C N S x₀) {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (w : Γ) (q v : {v // S.CVvalid x₀ Rel r₀ v}) (hv : ∃ Y, v.1 = .apex Y) (a b : ℕ)
    (hqv : (S.coneGraph x₀ Rel r₀).dist q v ≤ a)
    (hw : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q (S.CVactV w q) ≤ b)
    (hab : 2 * a + b < 2 * (r₀ + 1)) : ∃ k ∈ nextN z n N Rel, S.CVactV (k * w) v = v := by
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  apply apex_lift hr₀ _ w v hv
  have a1 := (S.coneOff x₀ Rel r₀ hr₀).dmin_le_d (nextN z n N Rel) q v
  change _ ≤ (S.coneGraph x₀ Rel r₀).dist q v at a1
  have a2 := (stQ hs Rel hr₀).act_iso w (Quotient.mk _ q)
    (Quotient.mk _ v)
  have t1 := (stQ hs Rel hr₀).d_tri (Quotient.mk _ v)
    (Quotient.mk _ q) (Quotient.mk _ (S.CVactV w v))
  have t2 := (stQ hs Rel hr₀).d_tri (Quotient.mk _ q)
    (Quotient.mk _ (S.CVactV w q)) (Quotient.mk _ (S.CVactV w v))
  have c1 := (stQ hs Rel hr₀).d_comm (Quotient.mk _ v)
    (Quotient.mk _ q)
  change (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (S.CVactV w q) (S.CVactV w v) =
    (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q v at a2
  change (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) v (S.CVactV w v) ≤
    (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) v q +
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q (S.CVactV w v) at t1
  change (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q (S.CVactV w v) ≤
    (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q (S.CVactV w q) +
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (S.CVactV w q) (S.CVactV w v) at t2
  change (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) v q =
    (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) q v at c1
  omega

/-- The theorem `small_comm` for the images of two vertices whose distance in the cone-off is their
distance in the quotient. -/
private theorem small_comm_aux (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (L L' : ℕ) (hL' : 3 * L + 2 * delQ Δ ≤ L')
    (hL : 10 * L' + 15 < r₀) (x y : {v // S.CVvalid x₀ Rel r₀ v})
    (hxy' : (S.coneGraph x₀ Rel r₀).dist x y =
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x y) (g h : Γ)
    (hgx : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x (S.CVactV g x) ≤ L)
    (hgy : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) y (S.CVactV g y) ≤ L)
    (hhx : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) x (S.CVactV h x) ≤ L)
    (hhy : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) y (S.CVactV h y) ≤ L)
    (hxy : D + C * (4 * (2 ^ (2 * L') * L')) + 2 * L' + 1 ≤ (S.coneGraph x₀ Rel r₀).dist x y) :
    g * h * g⁻¹ * h⁻¹ ∈ nextN z n N Rel := by
  classical
  have hP := nz_normal hz hs.normal
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  obtain ⟨p, hp, p0, pl⟩ := S.exists_geoSeq hr₀ x y
  set ℓ := (S.coneGraph x₀ Rel r₀).dist x y with hℓ
  have hq : ∀ i ≤ ℓ, (S.coneGraph x₀ Rel r₀).dist x (p i) + (S.coneGraph x₀ Rel r₀).dist (p i) y =
      (S.coneGraph x₀ Rel r₀).dist x y := by
    intro i hi
    have h1 := hp 0 i (by omega) hi
    have h2 := hp i ℓ hi le_rfl
    rw [p0] at h1
    rw [pl] at h2
    omega
  have mg : ∀ i ≤ ℓ,
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (p i) (S.CVactV g (p i)) ≤ L' :=
    fun i hi => le_trans (path_disp hs hz hRel hr₀ hΔ hσ hX hn L x y hxy' g hgx hgy _ (hq i hi)) hL'
  have mh : ∀ i ≤ ℓ,
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (p i) (S.CVactV h (p i)) ≤ L' :=
    fun i hi => le_trans (path_disp hs hz hRel hr₀ hΔ hσ hX hn L x y hxy' h hhx hhy _ (hq i hi)) hL'
  by_cases hnear : ∃ i ≤ ℓ, ∃ v : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, v.1 = .apex Y) ∧
      (S.coneGraph x₀ Rel r₀).dist (p i) v ≤ L' + 2
  · obtain ⟨i, hi, v, hv, hd⟩ := hnear
    obtain ⟨k, hk, ek⟩ := near_apex_fix hs hr₀ g (p i) v hv _ _ hd (mg i hi) (by omega)
    obtain ⟨k', hk', ek'⟩ := near_apex_fix hs hr₀ h (p i) v hv _ _ hd (mh i hi) (by omega)
    obtain ⟨Y, hY⟩ := hv
    obtain ⟨vr, hvv⟩ := v
    change vr = _ at hY
    subst hY
    obtain ⟨c, R, hR, rfl⟩ := hvv
    obtain ⟨a, ha⟩ := cone_apex_stab hs hz (r₀ := r₀) c R ⟨c, R, hR, rfl⟩ (k * g) ek
    obtain ⟨b, hb⟩ := cone_apex_stab hs hz (r₀ := r₀) c R ⟨c, R, hR, rfl⟩ (k' * h) ek'
    refine comm_mod hN' hk hk' (le_sup_left (a := N) (comm_of_cosets hs.normal hz ?_ ha hb))
    have : R ^ a * R ^ b = R ^ b * R ^ a := by rw [← zpow_add, ← zpow_add, add_comm]
    calc c * R ^ a * c⁻¹ * (c * R ^ b * c⁻¹) = c * (R ^ a * R ^ b) * c⁻¹ := by group
      _ = c * R ^ b * c⁻¹ * (c * R ^ a * c⁻¹) := by rw [this]; group
  · push Not at hnear
    have lift : ∀ w : Γ, (∀ i ≤ ℓ,
        (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (p i) (S.CVactV w (p i)) ≤ L') →
        ∃ k ∈ nextN z n N Rel, ∀ i ≤ ℓ,
          (S.coneGraph x₀ Rel r₀).dist (p i) (S.CVactV (k * w) (p i)) ≤ L' := by
      intro w hw
      obtain ⟨k, hk, e⟩ := lift_start hr₀ (nextN z n N Rel) w (p 0)
      refine ⟨k, hk, fun i hi => ?_⟩
      exact lift_path hs hz hRel hr₀ hΔ (by omega) hX hn hL w (k * w)
        (by rw [mul_inv_cancel_right]; exact hk) p 0 ℓ
        (fun i _ h2 => by have := hp i (i + 1) (by omega) (by omega); omega)
        (fun i _ h2 => hw i h2) (fun i _ h2 v hv => hnear i h2 v hv)
        (by rw [e]; exact hw 0 (by omega)) i (by omega) hi
    obtain ⟨k, hk, lg⟩ := lift g mg
    obtain ⟨k', hk', lh⟩ := lift h mh
    refine comm_mod hN' hk hk' (le_sup_left (a := N) ?_)
    have g0 := lg 0 (by omega)
    have g1 := lg ℓ le_rfl
    have h0 := lh 0 (by omega)
    have h1 := lh ℓ le_rfl
    rw [p0] at g0 h0
    rw [pl] at g1 h1
    exact cone_small_comm hs hz hr₀ L' (by omega) x y _ _ g0 g1 h0 h1 hxy

/-- For `r₀ ≥ 1`, if `k g` fixes a vertex `v` for some `k ∈ N'`, the orbits of `v` and `g v` under
`N'` are at distance `0`. -/
private theorem dmin_apex_zero {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (N' : Subgroup Γ) (g k : Γ)
    (hk : k ∈ N') (v : {v // S.CVvalid x₀ Rel r₀ v}) (h : S.CVactV (k * g) v = v) :
    (S.coneOff x₀ Rel r₀ hr₀).dmin N' v (S.CVactV g v) = 0 := by
  have h1 := (S.coneOff x₀ Rel r₀ hr₀).dmin_le N' v (S.CVactV g v) hk
  have e : (S.coneOff x₀ Rel r₀ hr₀).act k (S.CVactV g v) = v := by
    refine Eq.trans ?_ h
    exact Subtype.ext (S.CVact_mul k g v.1).symm
  rw [e] at h1
  have h2 := (S.coneOff x₀ Rel r₀ hr₀).d_self v
  omega

/-- Every element outside `N⟨z⟩` that is congruent, modulo `N⟨z⟩`, to a power of a conjugate
`c R c⁻¹` of a relator moves only points within `H` of the axis `c ⟨R⟩ x₀` by at most `E`. -/
def AxNear (z : Γ) (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V) (Rel : Set Γ) (E H : ℕ) : Prop :=
  ∀ R ∈ Rel, ∀ (c g : Γ) (a : ℤ) (p : S.V), (c * R ^ a * c⁻¹)⁻¹ * g ∈ N ⊔ zpowers z →
    g ∉ N ⊔ zpowers z → S.d p (S.act g p) ≤ E → ∃ y ∈ S.act c '' S.axisOf x₀ R, S.d p y ≤ H

/-- Let the relator set, the cone-off, `n`, `L`, `L'` and `H` be as in `small_rot`, except that
`4 δ + 2 ≤ L` is not needed. Let `v` be an apex and `y` a vertex whose distance in the cone-off is
the distance of their images in the quotient. If an element `g` outside `N'⟨z⟩`, where `N'` is the
next normal subgroup, moves the images of `v` and of `y` by at most `L`, then
`d(v, y) ≤ r₀ + H + L' + 3`. -/
private theorem rot_apex_bound (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (L L' H : ℕ) (hL' : 3 * L + 2 * delQ Δ ≤ L')
    (hL : 10 * L' + 15 < r₀) (hH : AxNear z N S x₀ Rel (2 ^ (2 * L') * L') H)
    (g : Γ) (hg : g ∉ nextN z n N Rel ⊔ zpowers z) (v y : {v // S.CVvalid x₀ Rel r₀ v})
    (hv : ∃ Y, v.1 = .apex Y)
    (hvg : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) v (S.CVactV g v) ≤ L)
    (hvy : (S.coneGraph x₀ Rel r₀).dist v y =
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) v y)
    (hgy : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) y (S.CVactV g y) ≤ L) :
    (S.coneGraph x₀ Rel r₀).dist v y ≤ r₀ + H + L' + 3 := by
  classical
  have hP := nz_normal hz hs.normal
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, p0, pl⟩ := S.exists_geoSeq hr₀ v y
  set ℓ := (S.coneGraph x₀ Rel r₀).dist v y with hℓ
  have dv : ∀ i ≤ ℓ, (S.coneGraph x₀ Rel r₀).dist v (p i) = i := by
    intro i hi
    have := hp 0 i (by omega) hi
    rw [p0] at this
    omega
  have mg : ∀ i ≤ ℓ,
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (p i) (S.CVactV g (p i)) ≤ L' := by
    intro i hi
    refine le_trans (path_disp hs hz hRel hr₀ hΔ hσ hX hn L v y hvy g hvg hgy _ ?_) hL'
    have h1 := dv i hi
    have h2 := hp i ℓ hi le_rfl
    rw [pl] at h2
    omega
  obtain ⟨k, hk, ek⟩ := lift_start hr₀ (nextN z n N Rel) g (p (L' + 3))
  have e1 : (S.coneGraph x₀ Rel r₀).dist (p (L' + 3)) (S.CVactV (k * g) (p (L' + 3))) ≤ L' := by
    rw [ek]; exact mg _ (by omega)
  set g₁ := k * g with hg₁
  -- an element moving a point near an apex little fixes the apex
  have fixw : ∀ (w u : {v // S.CVvalid x₀ Rel r₀ v}), (∃ Y, w.1 = .apex Y) →
      (S.coneGraph x₀ Rel r₀).dist u w ≤ L' + 3 →
      (S.coneGraph x₀ Rel r₀).dist u (S.CVactV g₁ u) ≤ L' → S.CVactV g₁ w = w := by
    intro w u hw h1 h2
    apply apex_fixed hr₀ g₁ w hw
    have t1 := hc.dist_triangle (u := w) (v := u) (w := S.CVactV g₁ w)
    have t2 := hc.dist_triangle (u := u) (v := S.CVactV g₁ u) (w := S.CVactV g₁ w)
    have i1 := (S.coneOff x₀ Rel r₀ hr₀).act_iso g₁ u w
    change (S.coneGraph x₀ Rel r₀).dist (S.CVactV g₁ u) (S.CVactV g₁ w) = _ at i1
    change _ = (S.coneGraph x₀ Rel r₀).dist u w at i1
    have c1 := SimpleGraph.dist_comm (G := S.coneGraph x₀ Rel r₀) (u := w) (v := u)
    omega
  have hfixv : S.CVactV g₁ v = v := by
    refine fixw v (p (L' + 3)) hv ?_ e1
    rw [SimpleGraph.dist_comm, dv _ (by omega)]
  have hg₁P : g₁ ∉ N ⊔ zpowers z := by
    intro hmem
    apply hg
    have : g = k⁻¹ * g₁ := by rw [hg₁]; group
    rw [this]
    exact mul_mem (mem_sup_left (inv_mem hk))
      (sup_le_sup_right (le_sup_left : N ≤ nextN z n N Rel) _ hmem)
  -- the path never comes near another apex
  have hfar : ∀ i, L' + 3 ≤ i → i ≤ ℓ → ∀ w : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, w.1 = .apex Y) →
      L' + 2 < (S.coneGraph x₀ Rel r₀).dist (p i) w := by
    by_contra hbad
    push Not at hbad
    have hex : ∃ i, L' + 3 ≤ i ∧ i ≤ ℓ ∧ ∃ w : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, w.1 = .apex Y) ∧
        (S.coneGraph x₀ Rel r₀).dist (p i) w ≤ L' + 2 := by
      obtain ⟨i, h1, h2, w, h3, h4⟩ := hbad
      exact ⟨i, h1, h2, w, h3, h4⟩
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
    obtain ⟨m1, m2, w, hw, hd⟩ := Nat.find_spec hex
    rw [← hm] at m1 m2 hd
    have hmin : ∀ i, L' + 3 ≤ i → i < m → ∀ w : {v // S.CVvalid x₀ Rel r₀ v},
        (∃ Y, w.1 = .apex Y) → L' + 2 < (S.coneGraph x₀ Rel r₀).dist (p i) w := by
      intro i h1 h2 w' hw'
      by_contra h3
      exact Nat.find_min hex (hm ▸ h2) ⟨h1, by omega, w', hw', by omega⟩
    have hwv : v ≠ w := by
      rintro rfl
      rw [SimpleGraph.dist_comm, dv m m2] at hd
      omega
    have hsep := apex_dist hr₀ v w hv hw hwv
    have hmL : L' + 3 < m := by
      have t := hc.dist_triangle (u := v) (v := p m) (w := w)
      rw [dv m m2] at t
      omega
    have h5 := lift_path hs hz hRel hr₀ hΔ (by omega) hX hn hL g g₁
      (by rw [hg₁, mul_inv_cancel_right]; exact hk) p (L' + 3) (m - 1)
      (fun i _ h2 => by have := hp i (i + 1) (by omega) (by omega); omega)
      (fun i _ h2 => mg i (by omega)) (fun i h1 h2 => hmin i h1 (by omega)) e1 (m - 1)
      (by omega) le_rfl
    have h6 : S.CVactV g₁ w = w := by
      refine fixw w (p (m - 1)) hw ?_ h5
      have t := hc.dist_triangle (u := p (m - 1)) (v := p m) (w := w)
      have := hp (m - 1) m (by omega) m2
      omega
    exact hg₁P (two_apex hs hz hRel g₁ v w hv hw hwv hfixv h6)
  have hlast := lift_path hs hz hRel hr₀ hΔ (by omega) hX hn hL g g₁
    (by rw [hg₁, mul_inv_cancel_right]; exact hk) p (L' + 3) ℓ
    (fun i _ h2 => by have := hp i (i + 1) (by omega) (by omega); omega)
    (fun i _ h2 => mg i h2) hfar e1 ℓ (by omega) le_rfl
  rw [pl] at hlast
  by_cases hlvl : L' < S.lvl r₀ y.1
  · -- `y` lies in a cone stabilised by `g₁`
    obtain ⟨Y, hY, hco, hst⟩ := high_stab hr₀ L' g₁ y hlvl hlast
    set w : {v // S.CVvalid x₀ Rel r₀ v} := ⟨.apex Y, hY⟩ with hw
    have hyw : (S.coneGraph x₀ Rel r₀).dist w y ≤ r₀ + 1 := apex_near hr₀ hY y (Or.inl hco)
    by_cases hvw : v = w
    · rw [← hvw] at hyw; omega
    · exact hg₁P (two_apex hs hz hRel g₁ v w hv ⟨Y, rfl⟩ hvw hfixv
        (Subtype.ext (congrArg GSpace.CVraw.apex hst)))
  · push Not at hlvl
    have hf := foot_disp hr₀ L' (by omega) g₁ y hlvl hlast
    obtain ⟨Y, hY⟩ := hv
    obtain ⟨vr, hvv⟩ := v
    change vr = _ at hY
    subst hY
    obtain ⟨c, R, hR, rfl⟩ := hvv
    obtain ⟨a, ha⟩ := cone_apex_stab hs hz (r₀ := r₀) c R ⟨c, R, hR, rfl⟩ g₁ hfixv
    obtain ⟨u, hu, hd⟩ := hH R hR c g₁ a (S.foot x₀ y.1) ha hg₁P hf
    have h1 := apex_near hr₀ (⟨c, R, hR, rfl⟩ : S.CVvalid x₀ Rel r₀
      (.apex (S.act c '' S.axisOf x₀ R))) ⟨.base u, trivial⟩ (Or.inr ⟨u, hu, rfl⟩)
    have h2 := S.cd_base (x₀ := x₀) (Rel := Rel) hr₀ u (S.foot x₀ y.1)
    have h3 := foot_near hr₀ y (by omega)
    have c1 := S.d_comm u (S.foot x₀ y.1)
    have c2 := SimpleGraph.dist_comm (G := S.coneGraph x₀ Rel r₀) (u := y)
      (v := ⟨.base (S.foot x₀ y.1), trivial⟩)
    have t1 := hc.dist_triangle (u := (⟨.apex (S.act c '' S.axisOf x₀ R), ⟨c, R, hR, rfl⟩⟩ :
      {v // S.CVvalid x₀ Rel r₀ v})) (v := ⟨.base u, trivial⟩) (w := y)
    have t2 := hc.dist_triangle (u := (⟨.base u, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}))
      (v := ⟨.base (S.foot x₀ y.1), trivial⟩) (w := y)
    omega

/-- Let the relator set, the cone-off, `n`, `L` and `L'` be as in `small_comm`. Let `t` move a
vertex `u` by at most `L` in the cone-off, and suppose that no `k t` with `k ∈ nextN` fixes an apex.
If the image of a vertex `y` in the quotient is moved by at most `L` by `t`, and `d(u, y)` is the
distance of the images of `u` and `y`, then `t` moves `y` by at most `L'` in the cone-off, and `y`
has level at most `L'`. -/
private theorem old_per_lift (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (L L' : ℕ) (hL' : 3 * L + 2 * delQ Δ ≤ L')
    (hL : 10 * L' + 15 < r₀) (t : Γ)
    (hfix : ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, v.1 = .apex Y) →
      ∀ k ∈ nextN z n N Rel, S.CVactV (k * t) v ≠ v)
    (u y : {v // S.CVvalid x₀ Rel r₀ v})
    (hut : (S.coneGraph x₀ Rel r₀).dist u (S.CVactV t u) ≤ L)
    (huy : (S.coneGraph x₀ Rel r₀).dist u y =
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) u y)
    (hty : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) y (S.CVactV t y) ≤ L) :
    (S.coneGraph x₀ Rel r₀).dist y (S.CVactV t y) ≤ L' ∧ S.lvl r₀ y.1 ≤ L' := by
  classical
  obtain ⟨p, hp, p0, pl⟩ := S.exists_geoSeq hr₀ u y
  set ℓ := (S.coneGraph x₀ Rel r₀).dist u y with hℓ
  have hut' : (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) u (S.CVactV t u) ≤ L :=
    le_trans ((S.coneOff x₀ Rel r₀ hr₀).dmin_le_d _ _ _) hut
  have mg : ∀ i ≤ ℓ,
      (S.coneOff x₀ Rel r₀ hr₀).dmin (nextN z n N Rel) (p i) (S.CVactV t (p i)) ≤ L' := by
    intro i hi
    refine le_trans (path_disp hs hz hRel hr₀ hΔ hσ hX hn L u y huy t hut' hty _ ?_) hL'
    have h1 := hp 0 i (by omega) hi
    have h2 := hp i ℓ hi le_rfl
    rw [p0] at h1
    rw [pl] at h2
    omega
  have hfar : ∀ i, 0 ≤ i → i ≤ ℓ → ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, v.1 = .apex Y) →
      L' + 2 < (S.coneGraph x₀ Rel r₀).dist (p i) v := by
    intro i _ hi v hv
    by_contra hd
    push Not at hd
    obtain ⟨k, hk, ek⟩ := near_apex_fix hs hr₀ t (p i) v hv _ _ hd (mg i hi) (by omega)
    exact hfix v hv k hk ek
  have h1 := lift_path hs hz hRel hr₀ hΔ (by omega) hX hn hL t t
    (by rw [mul_inv_cancel]; exact one_mem _) p 0 ℓ
    (fun i _ h2 => by have := hp i (i + 1) (by omega) (by omega); omega)
    (fun i _ h2 => mg i h2) hfar (by rw [p0]; omega) ℓ (by omega) le_rfl
  rw [pl] at h1
  refine ⟨h1, ?_⟩
  by_contra hlvl
  push Not at hlvl
  obtain ⟨Y, hY, -, hst⟩ := high_stab hr₀ L' t y hlvl h1
  exact hfix ⟨.apex Y, hY⟩ ⟨Y, rfl⟩ 1 (one_mem _)
    (by rw [one_mul]; exact Subtype.ext (congrArg GSpace.CVraw.apex hst))

/-- **Periodic elements of the quotient at small displacement**: let the relator set be admissible,
let the cone-off be hyperbolic with constant `Δ ≥ 1`, `r₀ ≥ 10 ^ 9 Δ` and `4 (r₀ + 1) 2 ^ r₀ ρ < n`,
let `4 δ + 2 ≤ L`, `3 L + 2 delQ Δ ≤ L'` and `10 L' + 15 < r₀`, and let the stage satisfy `AxNear`
for `E = 2 ^ (2 L') L'` and `H`. If `g ∉ N'⟨z⟩` and `gⁿ ∈ N'⟨z⟩`, where `N'` is the next normal
subgroup, two points of the quotient that `g` moves by at most `L` are at distance at most
`2 (r₀ + H + L' + 3) + D + 2 C E + 2 L' + 1`. -/
theorem small_rot (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (L L' H : ℕ) (hL0 : 4 * δ + 2 ≤ L)
    (hL' : 3 * L + 2 * delQ Δ ≤ L')
    (hL : 10 * L' + 15 < r₀) (hH : AxNear z N S x₀ Rel (2 ^ (2 * L') * L') H)
    (x y : (stQ hs Rel hr₀).V) (g : Γ) (hgn : g ^ n ∈ nextN z n N Rel ⊔ zpowers z)
    (hg : g ∉ nextN z n N Rel ⊔ zpowers z)
    (hgx : (stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act g x) ≤ L)
    (hgy : (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act g y) ≤ L) :
    (stQ hs Rel hr₀).d x y ≤ 2 * (r₀ + H + L' + 3) +
      (D + C * (2 ^ (2 * L') * L' + 2 ^ (2 * L') * L') + 2 * L' + 1) := by
  classical
  have hP := nz_normal hz hs.normal
  have hNn := hs.normal
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  have hn0 : 0 < n := by omega
  by_cases hA : ∃ v : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, v.1 = .apex Y) ∧
      ∃ k ∈ nextN z n N Rel, S.CVactV (k * g) v = v
  · -- `g` fixes an apex image
    obtain ⟨v, hv, k, hk, ek⟩ := hA
    have h0 := dmin_apex_zero hr₀ (nextN z n N Rel) g k hk v ek
    have bd : ∀ w : (stQ hs Rel hr₀).V, (stQ hs Rel hr₀).d w ((stQ hs Rel hr₀).act g w) ≤ L →
        (stQ hs Rel hr₀).d (Quotient.mk _ v) w ≤ r₀ + H + L' + 3 := by
      intro w hw
      obtain ⟨w', rfl, hw'⟩ := PGSpace.quot_lift (S.coneOff x₀ Rel r₀ hr₀) _ hN' v w
      have := rot_apex_bound hs hz hRel hr₀ hΔ hσ hX hn L L' H hL' hL hH g hg v w' hv
        (by omega) hw' hw
      exact le_of_eq_of_le hw'.symm this
    have b1 := bd x hgx
    have b2 := bd y hgy
    have t := (stQ hs Rel hr₀).d_tri x (Quotient.mk _ v) y
    have c1 := (stQ hs Rel hr₀).d_comm x (Quotient.mk _ v)
    omega
  · -- `g` fixes no apex image: it is an old periodic element
    push Not at hA
    rcases torsion_class hs hz hRel hr₀ hΔ hσ hX hn g n hn0 hgn with
      ⟨c, r, hr, j, i, h⟩ | ⟨c, t, ht, h⟩
    · exfalso
      set w := c * (r ^ j * z ^ i) * c⁻¹ with hw
      refine hA ⟨.apex (S.act c '' S.axisOf x₀ r), ⟨c, r, hr, rfl⟩⟩ ⟨_, rfl⟩
        (w * (w⁻¹ * g)⁻¹ * w⁻¹) (hN'.conj_mem _ (inv_mem h) w) ?_
      have e : w * (w⁻¹ * g)⁻¹ * w⁻¹ * g = w := by group
      rw [e]
      apply Subtype.ext
      change GSpace.CVraw.apex (S.act w '' (S.act c '' S.axisOf x₀ r)) = _
      rw [← S.image_act_mul, show w * c = c * (r ^ j * z ^ i) by rw [hw]; group,
        S.image_act_mul, axis_invariant hs r j (z ^ i) (mem_sup_right (zpow_mem_zpowers z i))]
    · set t' := c * t * c⁻¹ with ht'
      have htn : t' ^ n ∈ N ⊔ zpowers z := by
        rw [ht', conj_pow]; exact hP.conj_mem _ ht c
      -- `t' = k g` with `k ∈ nextN`
      set k := t' * (t'⁻¹ * g)⁻¹ * t'⁻¹ with hk
      have hkN : k ∈ nextN z n N Rel := hN'.conj_mem _ (inv_mem h) t'
      have hkg : t' = k * g := by rw [hk]; group
      have htP : t' ∉ N ⊔ zpowers z := by
        intro hmem
        apply hg
        have : g = k⁻¹ * t' := by rw [hkg]; group
        rw [this]
        exact mul_mem (mem_sup_left (inv_mem hkN))
          (sup_le_sup_right (le_sup_left : N ≤ nextN z n N Rel) _ hmem)
      have hfix : ∀ v : {v // S.CVvalid x₀ Rel r₀ v}, (∃ Y, v.1 = .apex Y) →
          ∀ k' ∈ nextN z n N Rel, S.CVactV (k' * t') v ≠ v := by
        intro v hv k' hk'
        rw [hkg, ← mul_assoc]
        exact hA v hv (k' * k) (mul_mem hk' hkN)
      obtain ⟨p₀, hp₀⟩ := S.periodic_almost_fixed t' n hn0 (fun v => hs.triv _ htn v) x₀
      have hbase : (S.coneGraph x₀ Rel r₀).dist (⟨.base p₀, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v})
          (S.CVactV t' ⟨.base p₀, trivial⟩) ≤ L := by
        have := S.cd_base (x₀ := x₀) (Rel := Rel) hr₀ p₀ (S.act t' p₀)
        change (S.coneGraph x₀ Rel r₀).dist _ ⟨.base (S.act t' p₀), trivial⟩ ≤ L
        omega
      -- the action of `t'` and `g` on the quotient agree
      have hact : ∀ w : (stQ hs Rel hr₀).V,
          (stQ hs Rel hr₀).act t' w = (stQ hs Rel hr₀).act g w := by
        intro w
        rw [hkg, (stQ hs Rel hr₀).act_mul]
        exact stQ_triv hs hr₀ k (mem_sup_left hkN) _
      have lft : ∀ w : (stQ hs Rel hr₀).V, (stQ hs Rel hr₀).d w ((stQ hs Rel hr₀).act g w) ≤ L →
          ∃ w' : {v // S.CVvalid x₀ Rel r₀ v}, (Quotient.mk _ w' : (stQ hs Rel hr₀).V) = w ∧
            S.d (S.foot x₀ w'.1) (S.act t' (S.foot x₀ w'.1)) ≤ 2 ^ (2 * L') * L' ∧
            S.lvl r₀ w'.1 ≤ L' := by
        intro w hw
        rw [← hact] at hw
        obtain ⟨w', rfl, hw'⟩ := PGSpace.quot_lift (S.coneOff x₀ Rel r₀ hr₀) _ hN'
          (⟨.base p₀, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) w
        obtain ⟨h1, h2⟩ := old_per_lift hs hz hRel hr₀ hΔ hσ hX hn L L' hL' hL t' hfix
          ⟨.base p₀, trivial⟩ w' hbase hw' hw
        exact ⟨w', rfl, foot_disp hr₀ L' (by omega) t' w' h2 h1, h2⟩
      obtain ⟨x', rfl, x1, x2⟩ := lft x hgx
      obtain ⟨y', rfl, y1, y2⟩ := lft y hgy
      have hr := hs.rot (S.foot x₀ x'.1) (S.foot x₀ y'.1) t' htn htP
      have hd := dist_le_foot hr₀ x' y' (by omega) (by omega)
      have hle : (stQ hs Rel hr₀).d (Quotient.mk _ x') (Quotient.mk _ y') ≤
          (S.coneGraph x₀ Rel r₀).dist x' y' := (S.coneOff x₀ Rel r₀ hr₀).dmin_le_d _ _ _
      have hmono : C * (S.d (S.foot x₀ x'.1) (S.act t' (S.foot x₀ x'.1)) +
          S.d (S.foot x₀ y'.1) (S.act t' (S.foot x₀ y'.1))) ≤
          C * (2 ^ (2 * L') * L' + 2 ^ (2 * L') * L') := Nat.mul_le_mul_left _ (by omega)
      omega

/-- **Commutation in the quotient at small displacement**: let the relator set be admissible, let
the cone-off be hyperbolic with constant `Δ ≥ 1`, `r₀ ≥ 10 ^ 9 Δ` and `4 (r₀ + 1) 2 ^ r₀ ρ < n`, and
let `3 L + 2 delQ Δ ≤ L'` and `10 L' + 15 < r₀`. Two elements that move two points of the quotient
at distance at least `D + 4 C 2 ^ (2 L') L' + 2 L' + 1` by at most `L` commute modulo the next
normal subgroup. -/
theorem small_comm (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hσ : 1000000000 * Δ ≤ r₀) (hX : ConeHyp S x₀ Rel r₀ Δ)
    (hn : 4 * (r₀ + 1) * 2 ^ r₀ * ρ < n) (L L' : ℕ) (hL' : 3 * L + 2 * delQ Δ ≤ L')
    (hL : 10 * L' + 15 < r₀) (x y : (stQ hs Rel hr₀).V) (g h : Γ)
    (hgx : (stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act g x) ≤ L)
    (hgy : (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act g y) ≤ L)
    (hhx : (stQ hs Rel hr₀).d x ((stQ hs Rel hr₀).act h x) ≤ L)
    (hhy : (stQ hs Rel hr₀).d y ((stQ hs Rel hr₀).act h y) ≤ L)
    (hxy : D + C * (4 * (2 ^ (2 * L') * L')) + 2 * L' + 1 ≤ (stQ hs Rel hr₀).d x y) :
    g * h * g⁻¹ * h⁻¹ ∈ nextN z n N Rel := by
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  obtain ⟨x', rfl⟩ := Quotient.exists_rep x
  obtain ⟨y', rfl, hy'⟩ := PGSpace.quot_lift (S.coneOff x₀ Rel r₀ hr₀) _ hN' x' y
  exact small_comm_aux hs hz hRel hr₀ hΔ hσ hX hn L L' hL' hL x' y' hy' g h hgx hgy hhx hhy
    (le_of_le_of_eq hxy hy'.symm)

end ConeSmall

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
