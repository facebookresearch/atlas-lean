/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.FiniteSubgroups
import Mathlib.Tactic

/-!
# Conjugation of finite subgroups across a power quotient

For a full stage with `ESConst` and `4 ∣ n`, two homomorphisms from the same finite group that
agree modulo the relators are conjugate in the original group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

section StrongOrder

variable {Γ J : Type*} [Group Γ] [MulAction Γ J] {D : J → J → J → ℝ} {θ T : ℝ}
  {R : J → Subgroup Γ} {x : J} (H : Rot D θ T R x)
include H

private theorem order_of_crossings {A B y : J} (ha : A ≠ x) (hb : B ≠ x) (hab : A ≠ B)
    (ha' : A ≠ y) (hb' : B ≠ y) (hB : 6 * θ < D B x y)
    (hle : Rot.lev D θ x A ≤ Rot.lev D θ x B) : D A x B = D A x y := by
  have h₁ := H.le_of_lev_le hb ha hab.symm hle
  have h₂ := H.tri B x A y hb.symm hab hb'.symm
  have h₃ := H.strong B y A hb'.symm hab ha'.symm
    (by linarith [H.θ_nonneg, H.symm B A y hab hb'.symm]) x ha.symm
  rw [H.symm A x B ha.symm hab.symm, ← h₃, H.symm A y x ha'.symm ha.symm]

omit H in
private theorem least_nat {α : Type*} (f : α → ℕ) (P : α → Prop) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have ex : ∃ n, ∃ a, P a ∧ f a = n := by obtain ⟨a, ha⟩ := h; exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec ex
  exact ⟨a, ha, fun b hb => he.le.trans (Nat.find_min' ex ⟨b, hb, rfl⟩)⟩

private theorem no_orbit_crossing {g : Γ} {A : J} (hf : Rot.Free Γ x A)
    (hnear : ∀ a ∈ Subgroup.zpowers g, D A x (a • x) ≤ θ) {a : Γ} (ha : a ∈ Subgroup.zpowers g)
    (h : 4 * θ < D A x (a • A)) : a • A = A := by
  by_contra hne
  obtain ⟨b, hb, hmin⟩ := least_nat (fun b : Γ => Rot.lev D θ x (b • A))
    (· ∈ Subgroup.zpowers g) ⟨1, one_mem _⟩
  let c := b * a⁻¹
  have hc : c ∈ Subgroup.zpowers g := mul_mem hb (inv_mem ha)
  have e : c • (a • A) = b • A := by rw [← mul_smul]; simp [c]
  have hne' : c • A ≠ b • A := fun e' => hne (smul_left_cancel c (e.trans e'.symm))
  have h₁ := H.le_of_lev_le (hf c) (hf b) hne' (hmin c hc)
  have h₂ := H.equiv c A (c⁻¹ • x) (a • A)
  rw [smul_inv_smul, e] at h₂
  linarith [H.tri A x (c⁻¹ • x) (a • A) hf.ne' (hf.ne _) hne,
    hnear c⁻¹ (inv_mem hc), H.θ_nonneg]

private theorem fixed_crossing {g : Γ} {A y : J}
    (hf : Rot.Free Γ x A) (ha : A ≠ y) (ha' : A ≠ g • y)
    (hnear : ∀ a ∈ Subgroup.zpowers g, D A x (a • x) ≤ θ)
    (h₁ : 7 * θ < D A x y) (h₂ : 7 * θ < D A (g • x) (g • y)) : g • A = A := by
  by_contra hne
  have hAB : A ≠ g⁻¹ • A := fun e => hne (by rw [e, smul_inv_smul, ← e])
  have hB : g⁻¹ • A ≠ y := fun e => ha' (by rw [← e, smul_inv_smul])
  have h₃ := H.equiv g (g⁻¹ • A) x y
  rw [smul_inv_smul] at h₃
  have hA' : 6 * θ < D A x y := by linarith [H.θ_nonneg]
  have hB' : 6 * θ < D (g⁻¹ • A) x y := by linarith [H.θ_nonneg]
  have hg := Subgroup.mem_zpowers g
  rcases le_total (Rot.lev D θ x A) (Rot.lev D θ x (g⁻¹ • A)) with h | h
  · have h₄ := order_of_crossings H hf.ne'.symm (hf _) hAB ha hB hB' h
    exact hAB (no_orbit_crossing H hf hnear (inv_mem hg) (by linarith [H.θ_nonneg])).symm
  · have h₄ := order_of_crossings H (hf _) hf.ne'.symm hAB.symm hB ha hA' h
    have h₅ := H.equiv g (g⁻¹ • A) x A
    rw [smul_inv_smul] at h₅
    apply hne
    apply no_orbit_crossing H hf hnear hg
    linarith [H.θ_nonneg, hnear g hg, H.symm A x (g • x) hf.ne' (hf.ne _),
      H.tri A (g • x) x (g • A) (hf.ne _) hf.ne' hne]

end StrongOrder

namespace EStageFull

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}
  (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ) [(rel d n L).Normal]
include hS hC

private theorem half_turn {E : Subgroup Γ} (hE : IsEClass d n L E) (h4 : 4 ∣ n)
    {r : Γ} (hr : r ∈ rotE d n L E) :
    ∃ s ∈ axisSubgroup E, s ^ 2 = r ∧ ∀ v ∈ E,
      Commute (QuotientGroup.mk' (rel d n L) s) (QuotientGroup.mk' (rel d n L) v) := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hS.canon E hE
  obtain ⟨m, rfl⟩ := rotE_le_zpowers (d := d) (L := L) hP hψ hC.even ht hr
  let b := t ^ m
  let s := b ^ (n / 2)
  have hb : (b : Γ) = (t : Γ) ^ m := by simp [b]
  refine ⟨s, ⟨s.2, ?_⟩, ?_, ?_⟩
  · intro x hx hxinf
    let a : E := ⟨x, hx⟩
    obtain ⟨j, hj⟩ : ∃ j, θ a = DihedralGroup.r j := by
      rcases he : θ a with j | j
      · exact ⟨_, rfl⟩
      · exfalso
        have h : θ (a ^ 2) = θ 1 := by
          rw [map_pow, he, pow_two, DihedralGroup.sr_mul_self, map_one]
        have h1 := IsCanonical.pow_eq_of_theta hP hψ h
        rw [one_pow, ← pow_mul] at h1
        exact hxinf (2 * n) (by have := hC.pos; omega) (by simpa [a] using congrArg Subtype.val h1)
    have hθ : θ (s * a) = θ (a * s) := by
      simp only [s, b, map_mul, map_pow, map_zpow, ht, hj, DihedralGroup.r_zpow,
        DihedralGroup.r_pow, DihedralGroup.r_mul_r, add_comm]
    have hψ' : ψ (s * a) = ψ (a * s) := by
      rw [map_mul, map_mul, show s = b ^ (n / 2) from rfl, map_pow, hP.half_comm]
    have h := mul_inv_eq_one.mp (hψ (s * a * (a * s)⁻¹)
      (by rw [map_mul, map_inv, hθ, mul_inv_cancel])
      (by rw [map_mul, map_inv, hψ', mul_inv_cancel]))
    exact congrArg Subtype.val h
  · have hn : n / 2 * 2 = n := Nat.div_mul_cancel hC.even.two_dvd
    change ((s : E) : Γ) ^ 2 = _
    simp only [s, Subgroup.coe_pow, ← pow_mul, hn, hb]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  · intro v hv
    let π := QuotientGroup.mk' (rel d n L)
    let B : E.map π := ⟨π b, b, b.2, rfl⟩
    let V : E.map π := ⟨π v, v, hv, rfl⟩
    have h := congrArg Subtype.val ((hS.isTame_map_mk hC hE h4).half_comm B V)
    change Commute (π ((s : E) : Γ)) (π v)
    rw [show ((s : E) : Γ) = (b : Γ) ^ (n / 2) by simp [s], map_pow]
    exact h

private theorem shorten {E : Subgroup Γ} (hE : IsEClass d n L E)
    {x y r p q : Γ} (hr : r ∈ rotE d n L E) (hr1 : r ≠ 1) (h4 : 4 ∣ n)
    (hp : p ∈ cax n d E) (hq : q ∈ cax n d E)
    (ht : ∀ u ∈ cax n d E, d u (r * u) / 2 - 1400 * Δ ≤ tw d x y p q) :
    ∃ s : Γ, d x (s * y) + 1 < d x y ∧ ∀ v ∈ E,
      Commute (QuotientGroup.mk' (rel d n L) s) (QuotientGroup.mk' (rel d n L) v) := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨s, hs, hsr, hc⟩ := hS.half_turn hC hE h4 hr
  obtain ⟨a, ha, b, hb, -, h1, h2, h3⟩ := hS.entry_exit hC hE hp hq (x := x) (z := y)
    (by linarith [ht p hp, hS.le_rot hC hE hr hr1 p])
  obtain ⟨w, hw⟩ := (hS.canon E hE).exists_classAxis hC.pos
  obtain ⟨j, hj, -, -⟩ := hS.common_axis hC.toEConst hw.lox hw.comm (cax_subset_ax ha)
    (cax_subset_ax hb) 0
  have he := hj.double H (by norm_num) ((hs.2 _ hw.mem
    (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hw.lox)).pow_right j)
  rw [hsr] at he
  have he' : d a (r * a) ≤ 2 * d a (s * a) := by
    rw [← hsr, pow_two, mul_assoc]
    linarith [H.hyp.tri a (s * a) (s * (s * a)), H.inv s a (s * a)]
  have h4' := hS.le_rot hC hE hr hr1 a
  obtain ⟨e, heq, hrot⟩ := hS.axis_rot hC.toEConst hE ha hb hs
  refine ⟨e, ?_, ?_⟩
  · have h5 := H.hyp.tri x a (e * y)
    have h6 := H.hyp.tri a (e * b) (e * y)
    rw [H.inv] at h6
    have h7 := h1 a ha
    have h8 := h2 p hp q hq
    have h9 := ht a ha
    have e1 := H.hyp.symm y a
    have e2 := H.hyp.symm y b
    have e3 := H.hyp.symm b a
    rcases abs_cases (d a b - d a (s * a)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hrot <;>
      linarith
  · intro v hv
    rcases heq with rfl | rfl
    · exact hc v hv
    · rw [map_inv]; exact (hc v hv).inv_left

private def Pivot (d : Γ → Γ → ℝ) (n : ℕ) (L Δ : ℝ) (x y : Γ) (E : EAxisId d n L) : Prop :=
  ∃ r ∈ rotE d n L E.1, r ≠ 1 ∧ ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
    ∀ a ∈ cax n d E.1, d a (r * a) / 2 - 1400 * Δ ≤ tw d x y p q

omit [(rel d n L).Normal] in
private theorem pivot_of_turn {x y v k : Γ} (hv : d x (v * x) ≤ 10) (hn : ENrm d n L x y)
    {E : Subgroup Γ} (hE : IsEClass d n L E) {r : Γ} (hr : r ∈ rotE d n L E) (hr1 : r ≠ 1)
    {p q : Γ} (hp : p ∈ cax n d E) (hq : q ∈ cax n d E)
    (hot : ∀ a ∈ cax n d E, d a (r * a) - 1300 * Δ ≤ tw d y (k * y) p q)
    (h₂ : tw d (v * y) (k * y) p q ≤ 2 * Δ) : ∃ E : EAxisId d n L,
      Pivot d n L Δ x y E ∧ ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
        1000 * Δ < tw d (v * x) (v * y) p q := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have h₁ := (H.tw_le x (v * x) p q).trans hv
  have h₃ : ∀ a ∈ cax n d E, d a (r * a) - 1300 * Δ ≤
      tw d x y q p + tw d x (v * x) p q + tw d (v * x) (v * y) p q +
        tw d (v * y) (k * y) p q := by
    intro a ha
    have h := hot a ha
    rw [tw_add y x, tw_add x (v * x), tw_add (v * x) (v * y), tw_swap x y] at h
    linarith
  refine ⟨⟨E, hE⟩, ⟨r, hr, hr1, q, hq, p, hp, ?_⟩, p, hp, q, hq, ?_⟩
  · intro a ha
    have hr' := rotE_conj H hr v⁻¹
    have hne' : v⁻¹ * r * v⁻¹⁻¹ ≠ 1 := by
      intro h
      apply hr1
      simpa [mul_assoc] using congrArg (fun t => v * t * v⁻¹) h
    have h := hn _ (hE.conjS H v⁻¹) _ hr' hne' _ ((cax_conjS_iff H).2 hp)
      _ ((cax_conjS_iff H).2 hq) _ ((cax_conjS_iff H).2 ha)
    rw [← H.tw_mul v, mul_inv_cancel_left, mul_inv_cancel_left,
      show v⁻¹ * r * v⁻¹⁻¹ * (v⁻¹ * a) = v⁻¹ * (r * a) by group, H.inv] at h
    linarith [h₃ a ha]
  · linarith [h₃ p hp, hn _ hE _ hr hr1 _ hq _ hp _ hp, hS.le_rot hC hE hr hr1 p]

private theorem pick_pivot {x y u v : Γ} (hu : d y (u * y) ≤ 10) (hv : d x (v * x) ≤ 10)
    (he : QuotientGroup.mk' (rel d n L) u = QuotientGroup.mk' (rel d n L) v)
    (hn : ENrm d n L x y) (hne : u ≠ v) : ∃ E : EAxisId d n L,
      Pivot d n L Δ x y E ∧ ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
        1000 * Δ < tw d (v * x) (v * y) p q := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hk : v * u⁻¹ ∈ rel d n L := by
    apply (QuotientGroup.eq_one_iff _).1
    change QuotientGroup.mk' (rel d n L) (v * u⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have e : d (v * y) (v * u⁻¹ * y) ≤ 10 := by
    rw [mul_assoc, H.inv, ← H.inv u y (u⁻¹ * y), mul_inv_cancel_left, H.hyp.symm]; exact hu
  refine hS.relator_induction hC.toEConst hC.even (by linarith [hC.T_ge, hC.ρ_ge]) y
    (P := fun k => k ≠ 1 → d (v * y) (k * y) ≤ 10 → ∃ E : EAxisId d n L,
      Pivot d n L Δ x y E ∧ ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
        1000 * Δ < tw d (v * x) (v * y) p q) (fun h => (h rfl).elim)
    ?_ hk (fun h => hne (mul_inv_eq_one.mp h).symm) e
  rintro k E r hE hr h1 ⟨p, hp, q, hq, h⟩ _ _ he'
  exact hS.pivot_of_turn hC hv hn hE hr h1 hp hq h
    ((H.tw_le _ _ _ _).trans (he'.trans (by linarith)))

private theorem class_pivot {x y v : Γ} (hv : d x (v * x) ≤ 10) (hn : ENrm d n L x y)
    {F : Subgroup Γ} (hF : IsEClass d n L F) (hy : y ∈ cax n d F)
    (he : QuotientGroup.mk' (rel d n L) v ∈ F.map (QuotientGroup.mk' (rel d n L)))
    (hne : v ∉ F) : ∃ E : EAxisId d n L,
      Pivot d n L Δ x y E ∧ ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
        1000 * Δ < tw d (v * x) (v * y) p q := by
  have H := hS.lhyp
  obtain ⟨u, hu, e⟩ := he
  have hk : v * u⁻¹ ∈ rel d n L := by
    apply (QuotientGroup.eq_one_iff _).1
    change QuotientGroup.mk' (rel d n L) (v * u⁻¹) = 1
    rw [map_mul, map_inv, e, mul_inv_cancel]
  refine hS.relator_induction hC.toEConst hC.even
    (by linarith [hC.T_ge, hC.ρ_ge, hC.Δ_ge, hC.L_ge]) y
    (P := fun k => v⁻¹ * k ∈ F → ∃ E : EAxisId d n L,
      Pivot d n L Δ x y E ∧ ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
        1000 * Δ < tw d (v * x) (v * y) p q) ?_ ?_ hk (by
          rw [inv_mul_cancel_left]; exact inv_mem hu)
  · intro h
    rw [mul_one] at h
    exact (hne (inv_mem_iff.mp h)).elim
  rintro k E r hE hr h1 ⟨p, hp, q, hq, h⟩ ih hm
  by_cases hEF : E = conjS v F
  · have hr' := rotE_le_self E hr
    rw [hEF, mem_conjS] at hr'
    exact ih (by simpa [mul_assoc] using F.mul_mem hr' hm)
  · refine hS.pivot_of_turn hC hv hn hE hr h1 hp hq h ?_
    have hky := (cax_conjS_iff (n := n) H (g := v⁻¹ * k)).2 hy
    rw [conjS_eq_of_mem hm] at hky
    apply hS.ctw_le_of_ne hC.toEConst hE (hF.conjS H v) hEF hp hq ((cax_conjS_iff H).2 hy)
    simpa [mul_assoc] using (cax_conjS_iff (n := n) H (g := v)).2 hky

private theorem common_pivot {I : Type*} [Group I] (u v : I →* Γ)
    {x y : Γ} (hu : ∀ i, d y (u i * y) ≤ 10) (hv : ∀ i, d x (v i * x) ≤ 10)
    (he : ∀ i, QuotientGroup.mk' (rel d n L) (u i) = QuotientGroup.mk' (rel d n L) (v i))
    (hn : ENrm d n L x y) (hne : u ≠ v) :
    ∃ E, IsEClass d n L E ∧ (∀ i, v i ∈ E) ∧ ∃ r ∈ rotE d n L E, r ≠ 1 ∧
      ∃ p ∈ cax n d E, ∃ q ∈ cax n d E, ∀ a ∈ cax n d E,
        d a (r * a) / 2 - 1400 * Δ ≤ tw d x y p q := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨D, hD, lo, hi⟩ := hS.eexists_rot hC.toEConst hC.even (by linarith [hC.T_ge])
  let A : MulAction Γ (EIx d n L) := eixAction H
  have Z := hD x
  let θ := 66 * Δ
  let X : EIx d n L := .pt x
  let Y : EIx d n L := .pt y
  have free : ∀ E : EAxisId d n L, Rot.Free Γ X (EIx.cl E) := fun E g => by
    change EIx.cl (ecj H g E) ≠ EIx.pt x
    simp
  have npc : ∀ E : EAxisId d n L, ∀ z : Γ, (EIx.cl E : EIx d n L) ≠ .pt z := by simp
  have small : ∀ E : EAxisId d n L, ∀ a b : Γ, d a b ≤ 10 → D (.cl E) (.pt a) (.pt b) ≤ θ := by
    intro E a b hab
    by_contra! ht
    obtain ⟨p, -, q, -, h⟩ := hi E a b 10 (by norm_num) (by dsimp [θ] at ht; linarith)
    exact absurd h (not_lt.mpr ((H.tw_le _ _ _ _).trans hab))
  have near : ∀ i, ∀ E : EAxisId d n L, ∀ a ∈ Subgroup.zpowers (v i),
      D (.cl E) X (a • X) ≤ θ := by
    rintro i E a ⟨m, rfl⟩
    exact small E x (v i ^ m * x) (by rw [← map_zpow]; exact hv _)
  have large : ∀ E : EAxisId d n L, Pivot d n L Δ x y E → 10 * θ < D (.cl E) X Y := by
    rintro E ⟨r, hr, hr1, p, hp, q, hq, h⟩
    dsimp [θ, X, Y]
    linarith [h p hp, hS.le_rot hC E.2 hr hr1 p, lo E x y p q hp hq]
  obtain ⟨i, hi'⟩ : ∃ i, u i ≠ v i := by
    by_contra! h; exact hne (MonoidHom.ext h)
  obtain ⟨F, hF, -⟩ := hS.pick_pivot hC (hu i) (hv i) (he i) hn hi'
  obtain ⟨E, hE, hmin⟩ := least_nat (fun E : EAxisId d n L => Rot.lev D θ X (.cl E))
    (Pivot d n L Δ x y) ⟨F, hF⟩
  have hθ : 0 ≤ θ := Z.θ_nonneg
  have big := large E hE
  refine ⟨E.1, E.2, ?_, hE⟩
  intro j
  have fixed : v j • EIx.cl E = EIx.cl E := by
    by_cases hj : u j = v j
    · have t := Z.tri (.cl E) X (v j • X) Y (npc _ _).symm (npc _ _).symm (npc _ _).symm
      have t' := Z.tri (.cl E) (v j • X) (v j • Y) Y (npc _ _).symm (npc _ _).symm (npc _ _).symm
      have h₁ : D (.cl E) X (v j • X) ≤ θ := small E x _ (hv j)
      have h₂ : D (.cl E) (v j • Y) Y ≤ θ := small E _ y (by
        rw [H.hyp.symm, ← hj]; exact hu j)
      exact fixed_crossing Z (free E) (npc E y) (npc E _) (near j E) (by linarith) (by linarith)
    obtain ⟨B, hB, p, hp, q, hq, ht⟩ := hS.pick_pivot hC (hu j) (hv j) (he j) hn hj
    have bigB := large B hB
    have h₂ : 7 * θ < D (.cl B) (v j • X) (v j • Y) := by
      change 7 * (66 * Δ) < D (.cl B) (.pt (v j * x)) (.pt (v j * y))
      linarith [lo B (v j * x) (v j * y) p q hp hq]
    have fixB : v j • EIx.cl B = EIx.cl B := fixed_crossing Z (free B) (npc B y) (npc B _)
      (near j B) (by linarith) h₂
    by_cases hEB : EIx.cl E = EIx.cl B
    · rwa [hEB]
    have ord : D (.cl E) X (.cl B) = D (.cl E) X Y := order_of_crossings Z (npc _ _) (npc _ _)
      hEB (npc _ _) (npc _ _) (by linarith) (hmin B hB)
    have t := Z.tri (.cl E) X (v j • X) (.cl B) (npc _ _).symm (npc _ _).symm (Ne.symm hEB)
    have h₁ : D (.cl E) X (v j • X) ≤ θ := small E x _ (hv j)
    refine fixed_crossing Z (free E) hEB (by rw [fixB]; exact hEB) (near j E) (by linarith) ?_
    rw [fixB]; linarith
  have hfix : conjS (v j) E.1 = E.1 := congrArg Subtype.val (EIx.cl.inj fixed)
  obtain ⟨g, p, -, -, hg⟩ := E.2
  have hmem : v j * g * (v j)⁻¹ ∈ conjS (v j) E.1 := by
    rw [mem_conjS, hg]; simpa [mul_assoc] using mem_elemOf_self g
  rw [hfix, hg] at hmem
  rw [hg]
  exact hS.toEStage.mem_elemOf_of_conj hC.pos hC.τ_pos hmem

omit [(rel d n L).Normal] in
private theorem mem_pivot {x y v : Γ} (hv : ∀ a ∈ Subgroup.zpowers v, d x (a * x) ≤ 10)
    {E : EAxisId d n L} (hpiv : Pivot d n L Δ x y E)
    {p q : Γ} (hp : p ∈ cax n d E.1) (hq : q ∈ cax n d E.1)
    (ht : 1000 * Δ < tw d (v * x) (v * y) p q) : v ∈ E.1 := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨D, hD, lo, hi⟩ := hS.eexists_rot hC.toEConst hC.even (by linarith [hC.T_ge])
  let A : MulAction Γ (EIx d n L) := eixAction H
  have hf : Rot.Free Γ (EIx.pt x) (EIx.cl E) := fun g => by
    change EIx.cl (ecj H g E) ≠ EIx.pt x
    simp
  have near : ∀ a ∈ Subgroup.zpowers v, D (.cl E) (.pt x) (a • EIx.pt x) ≤ 66 * Δ := by
    intro a ha
    by_contra! h
    change 66 * Δ < D (.cl E) (.pt x) (.pt (a * x)) at h
    obtain ⟨p, -, q, -, hh⟩ := hi E x (a * x) 10 (by norm_num) (by linarith)
    exact absurd hh (not_lt.mpr ((H.tw_le _ _ _ _).trans (hv a ha)))
  have big : 7 * (66 * Δ) < D (.cl E) (.pt x) (.pt y) := by
    obtain ⟨r, hr, hr1, a, ha, b, hb, h⟩ := hpiv
    linarith [h a ha, hS.le_rot hC E.2 hr hr1 a, lo E x y a b ha hb]
  have big' : 7 * (66 * Δ) < D (.cl E) (.pt (v * x)) (.pt (v * y)) := by
    linarith [lo E (v * x) (v * y) p q hp hq]
  have fixed := fixed_crossing (hD x) (g := v) (y := .pt y) hf (by simp)
    (by change EIx.cl E ≠ EIx.pt (v * y); simp) near big big'
  have hfix : conjS v E.1 = E.1 := congrArg Subtype.val (EIx.cl.inj fixed)
  obtain ⟨g, a, -, -, hg⟩ := E.2
  have hmem : v * g * v⁻¹ ∈ conjS v E.1 := by
    rw [mem_conjS, hg]; simpa [mul_assoc] using mem_elemOf_self g
  rw [hfix, hg] at hmem
  rw [hg]
  exact hS.toEStage.mem_elemOf_of_conj hC.pos hC.τ_pos hmem

/-- When `4 ∣ n`, if the image of a finite-order element lies in the image of a class `F`,
some finite-order element of `F` has the same image. -/
theorem finite_lift_in_class (h4 : 4 ∣ n) {F : Subgroup Γ} (hF : IsEClass d n L F)
    {v : Γ} (hv : IsOfFinOrder v)
    (he : QuotientGroup.mk' (rel d n L) v ∈ F.map (QuotientGroup.mk' (rel d n L))) :
    ∃ w ∈ F, IsOfFinOrder w ∧
      QuotientGroup.mk' (rel d n L) w = QuotientGroup.mk' (rel d n L) v := by
  have H := hS.lhyp
  let π := QuotientGroup.mk' (rel d n L)
  have : Finite (Subgroup.zpowers v) := hv.finite_zpowers
  obtain ⟨R, hR⟩ := (Set.finite_range (fun a : Subgroup.zpowers v =>
    d 1 ((a : Γ) * 1))).bddAbove
  obtain ⟨x, hx⟩ := exists_coarse_center H hS.geo (Subgroup.zpowers v) 1 (R := R)
    (fun a ha => hR ⟨⟨a, ha⟩, rfl⟩)
  obtain ⟨y, hy⟩ := hS.cax_nonempty hC.toEConst hF
  let S : Set Γ := {g | Commute (π g) (π v)}
  have one : (1 : Γ) ∈ S := by change Commute (π 1) _; rw [map_one]; exact Commute.one_left _
  have : Nonempty S := ⟨⟨1, one⟩⟩
  let f := fun g : S => d x ((g : Γ) * y)
  obtain ⟨⟨g, hg⟩, hmin⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ g, f g))
  change Commute (π g) (π v) at hg
  have best : ∀ s : Γ, Commute (π s) (π v) → d x (g * y) ≤ d x (s * (g * y)) + 1 := by
    intro s hs
    have h : s * g ∈ S := by change Commute (π (s * g)) _; rw [map_mul]; exact hs.mul_left hg
    have t := ciInf_le (f := f) ⟨0, by rintro _ ⟨a, rfl⟩; exact H.hyp.nonneg _ _⟩ ⟨_, h⟩
    rw [← mul_assoc]
    exact hmin.le.trans (add_le_add_left t _)
  have hn : ENrm d n L x (g * y) := by
    apply hS.nrm_of_min hC
    intro s hs _
    exact best s (by rw [show π s = 1 from (QuotientGroup.eq_one_iff s).2 hs];
                     exact Commute.one_left _)
  have hv' : v ∈ conjS g F := by
    by_contra hne
    have hmem : π v ∈ (conjS g F).map π := by
      obtain ⟨u, hu, hu'⟩ := he
      refine ⟨g * u * g⁻¹, mem_conjS.mpr (by simpa [mul_assoc] using hu), ?_⟩
      rw [map_mul, map_inv, map_mul, show π u = π v from hu', hg.eq, mul_inv_cancel_right]
    obtain ⟨E, hpiv, p, hp, q, hq, ht⟩ := hS.class_pivot hC (hx v (Subgroup.mem_zpowers v))
      hn (hF.conjS H g) ((cax_conjS_iff H).2 hy) hmem hne
    have hvE := hS.mem_pivot hC hx hpiv hp hq ht
    obtain ⟨r, hr, hr1, a, ha, b, hb, ht⟩ := hpiv
    obtain ⟨s, hs, hs'⟩ := hS.shorten hC E.2 hr hr1 h4 ha hb ht
    exact absurd (best s (hs' _ hvE)) (not_le.mpr hs)
  refine ⟨g⁻¹ * v * g, mem_conjS.mp hv', ?_, ?_⟩
  · obtain ⟨j, hj, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j, hj, ?_⟩
    rw [show g⁻¹ * v * g = g⁻¹ * v * g⁻¹⁻¹ by rw [inv_inv], conj_pow, h, mul_one, mul_inv_cancel]
  · change π _ = π v
    rw [map_mul, map_mul, map_inv, hg.inv_left.eq, inv_mul_cancel_right]

/-- When `4 ∣ n`, two homomorphisms from a finite group that agree modulo the relators are
conjugate. -/
theorem conjugate_of_map_eq (h4 : 4 ∣ n) {I : Type*} [Group I] [Finite I] (u v : I →* Γ)
    (he : ∀ i, QuotientGroup.mk' (rel d n L) (u i) = QuotientGroup.mk' (rel d n L) (v i)) :
    ∃ g : Γ, ∀ i, g * u i * g⁻¹ = v i := by
  have H := hS.lhyp
  let π := QuotientGroup.mk' (rel d n L)
  have centre : ∀ f : I →* Γ, ∃ z, ∀ i, d z (f i * z) ≤ 10 := by
    intro f
    obtain ⟨R, hR⟩ := (Set.finite_range (fun i => d 1 (f i * 1))).bddAbove
    have h : ∀ a ∈ f.range, d 1 (a * 1) ≤ R := by
      rintro _ ⟨i, rfl⟩; exact hR ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := exists_coarse_center H hS.geo f.range 1 h
    exact ⟨z, fun i => hz (f i) ⟨i, rfl⟩⟩
  obtain ⟨x, hx⟩ := centre v
  obtain ⟨y, hy⟩ := centre u
  let S : Set Γ := {g | ∀ i, Commute (π g) (π (v i))}
  have one : (1 : Γ) ∈ S := by intro i; rw [map_one]; exact Commute.one_left _
  have : Nonempty S := ⟨⟨1, one⟩⟩
  let f := fun g : S => d x ((g : Γ) * y)
  obtain ⟨⟨g, hg⟩, hmin⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ g, f g))
  have best : ∀ s : Γ, (∀ i, Commute (π s) (π (v i))) → d x (g * y) ≤ d x (s * (g * y)) + 1 := by
    intro s hs
    have h : s * g ∈ S := by
      intro i; rw [map_mul]; exact (hs i).mul_left (hg i)
    have t := ciInf_le (f := f) ⟨0, by rintro _ ⟨a, rfl⟩; exact H.hyp.nonneg _ _⟩ ⟨_, h⟩
    rw [← mul_assoc]
    exact hmin.le.trans (add_le_add_left t _)
  have hn : ENrm d n L x (g * y) := by
    apply hS.nrm_of_min hC
    intro s hs _
    exact best s (fun i => by rw [show π s = 1 from (QuotientGroup.eq_one_iff s).2 hs];
                              exact Commute.one_left _)
  let w := (MulAut.conj g).toMonoidHom.comp u
  have hw : ∀ i, d (g * y) (w i * (g * y)) ≤ 10 := by
    intro i
    change d (g * y) (g * u i * g⁻¹ * (g * y)) ≤ 10
    rw [show g * u i * g⁻¹ * (g * y) = g * (u i * y) by group, H.inv]
    exact hy i
  have hπ : ∀ i, π (w i) = π (v i) := by
    intro i
    change π (g * u i * g⁻¹) = π (v i)
    rw [map_mul, map_inv, map_mul, show π (u i) = π (v i) from he i, (hg i).eq,
      mul_inv_cancel_right]
  by_cases eq : w = v
  · exact ⟨g, fun i => DFunLike.congr_fun eq i⟩
  obtain ⟨E, hE, hv, r, hr, hr1, p, hp, q, hq, ht⟩ := hS.common_pivot hC w v hw hx hπ hn eq
  obtain ⟨s, hs, hs'⟩ := hS.shorten hC hE hr hr1 h4 hp hq ht
  exact absurd (best s fun i => hs' _ (hv i)) (not_le.mpr hs)

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
