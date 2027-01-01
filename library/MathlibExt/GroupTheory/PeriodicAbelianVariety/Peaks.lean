/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.CommonCentre
import Mathlib.Tactic.Linarith

/-! # Prime torsion after a quotient along separated peaks -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric Subgroup

variable {G H X Y : Type*} [Group G] [Group H] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction H Y] {δ B : ℝ} {φ : G →* H} {π : X → Y} {ht : Y → ℝ}

/-- Geometry and stabilisers at the top vertices of a quotient. -/
public structure Peaks (H : Type*) [Group H] [MulAction H Y] (ht : Y → ℝ) (δ B : ℝ)
    (P : Set Y) : Prop where
  /-- The action maps peaks to peaks. -/
  perm (a : H) (z : Y) : z ∈ P → a • z ∈ P
  /-- Every peak has height greater than `B`. -/
  top (z : Y) : z ∈ P → B < ht z
  /-- Between distinct peaks there is a cut at height at most `10 * δ`. -/
  cut (y z : Y) : y ∈ P → z ∈ P → y ≠ z →
    ∃ x, dist y x + dist x z = dist y z ∧ ht x ≤ 10 * δ
  /-- Above height `10 * δ` some peak is fixed by all movers of size at most `10 * δ`. -/
  over (y : Y) : 10 * δ < ht y → ∃ z ∈ P, ∀ a : H, mv a y ≤ 10 * δ → a • z = z
  /-- A nonidentity element fixing a peak has prime order greater than `10 ^ 130`. -/
  size (a : H) (z : Y) : z ∈ P → a ≠ 1 → a • z = z →
    (orderOf a).Prime ∧ 10 ^ 130 < orderOf a
  /-- Each nonidentity element fixing a peak generates its stabiliser. -/
  cyclic (a b : H) (z : Y) : z ∈ P → a ≠ 1 → a • z = z → b • z = z → b ∈ zpowers a

/-- A nontrivial element of finite order upstairs moves every high point a long distance. -/
@[expose] public def FreeTop (G : Type*) [Group G] [MulAction G X] (π : X → Y) (ht : Y → ℝ)
    (B : ℝ) : Prop :=
  ∀ (a : G) (x : X), IsOfFinOrder a → a ≠ 1 → B < ht (π x) → B < mv a x

variable [IsIsometricSMul G X] [IsIsometricSMul H Y]

namespace Projection

variable {a : G} {b : H} {x : X} {y : Y} {P : Set Y}

omit [IsIsometricSMul H Y] in
private theorem lifted_power (p : Projection φ π ht B) (hd : 1 ≤ δ) (hB : 50 * δ ≤ B)
    (hx : ht (π x) ≤ 10 * δ) (ha : mv a x ≤ 10 * δ) (hc : Centred δ (φ a) (π x))
    (i : ℕ) (hi : (φ a) ^ i = 1) : a ^ i = 1 := by
  have hm := p.lift_powers (g := a) (x := x) (n := i) (by linarith)
    (show mv a x ≤ B by linarith) (fun j _ => (hc j).trans (by linarith)) i le_rfl
  exact p.unique (g := a ^ i) (h := 1) (x := x) (by linarith) (by rw [map_pow, hi, map_one])
    (by rw [one_smul, dist_self]; linarith)

omit [IsIsometricSMul H Y] in
private theorem lifted_order (p : Projection φ π ht B) (hd : 1 ≤ δ) (hB : 50 * δ ≤ B)
    (hx : ht (π x) ≤ 10 * δ) (ha : mv a x ≤ 10 * δ) (hc : Centred δ (φ a) (π x)) :
    orderOf (φ a) = orderOf a := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, pow_orderOf_eq_one, map_one]
  · exact orderOf_dvd_iff_pow_eq_one.mpr (p.lifted_power hd hB hx ha hc _ (pow_orderOf_eq_one _))

private theorem low_along (p : Projection φ π ht B) (ft : FreeTop G π ht B)
    (v : VertexMetric Y) (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ) (hB : 50 * δ ≤ B)
    (hx : ht (π x) ≤ 10 * δ) (ha : mv a x ≤ 10 * δ) (hf : IsOfFinOrder a) (hne : a ≠ 1)
    (hy : mv (φ a) y ≤ 12 * δ) : ht y ≤ B := by
  have hh : dist (π x) (φ a • π x) ≤ 10 * δ := by
    rw [← p.equivariant]; exact (p.short x _).trans ha
  obtain ⟨z, hz, _, he⟩ := p.follow (x := x) (y := y) (g := a) v (by linarith) (by linarith)
    (ha.trans (by linarith)) (fun w hw => (move_of_between h hw _ (12 * δ)
      (by linarith) hy).trans (by linarith))
  have hm : ht (π z) ≤ B := le_of_not_gt fun hgt => not_le.mpr (ft a z hf hne hgt) hz
  rcases he with he | rfl
  · exact False.elim (not_le.mpr he hm)
  · exact hm

private theorem fixed_peak_unique (p : Projection φ π ht B) (surj : Function.Surjective π)
    (pk : Peaks H ht δ B P) (ft : FreeTop G π ht B) (v : VertexMetric Y)
    (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ) (hB : 50 * δ ≤ B) {z w : Y}
    (hz : z ∈ P) (hw : w ∈ P) (hne : b ≠ 1) (hf : IsOfFinOrder b)
    (h₁ : b • z = z) (h₂ : b • w = w) : z = w := by
  by_contra hzw
  obtain ⟨u, hu, ht'⟩ := pk.cut z w hz hw hzw
  obtain ⟨x, rfl⟩ := surj u
  have hc : Centred δ b (π x) := by
    intro i
    have fixed (q : Y) (hq : b • q = q) : b ^ i • q = q := by
      induction i with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, hq, ih]
    exact (move_of_between h hu (b ^ i) 0 (by rw [fixed z h₁, dist_self])
      (by rw [fixed w h₂, dist_self])).trans (by linarith)
  obtain ⟨a, rfl, ha⟩ := p.representative x b
  have hm : mv a x ≤ 10 * δ := ha.le.trans hc.one
  have hs : IsOfFinOrder a := orderOf_ne_zero_iff.mp (by
    rw [← p.lifted_order hd hB ht' hm hc]; exact orderOf_ne_zero_iff.mpr hf)
  have hk := p.low_along ft v h hd hB (y := z) ht' hm hs
    (fun hh => hne (by rw [hh, map_one])) (by rw [mv, h₁, dist_self]; linarith)
  exact not_le.mpr (pk.top z hz) hk

private theorem fin_conj {u : H} (hf : IsOfFinOrder u) (g : H) : IsOfFinOrder (g * u * g⁻¹) := by
  obtain ⟨i, hi, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨i, hi, by rw [conj_pow, he, mul_one, mul_inv_cancel]⟩

private theorem low_normal (p : Projection φ π ht B) (old : PrimeKernel G)
    (ft : FreeTop G π ht B) (u : VertexMetric X) (v : VertexMetric Y)
    (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ) (hB : 50 * δ ≤ B) (g : H)
    (hne : b ≠ 1) (hf : IsOfFinOrder b) (hc : Commute b (g * b * g⁻¹))
    (hx : ht (π x) ≤ 10 * δ) (h₁ : Centred δ b (π x))
    (h₂ : Centred δ (g * b * g⁻¹) (π x)) : g ∈ zpowers b := by
  obtain ⟨a, rfl, ha⟩ := p.representative x b
  obtain ⟨r, hr, hd'⟩ := p.representative x (g * φ a * g⁻¹)
  obtain ⟨l, hl, hl'⟩ := p.representative x g
  have ha' : mv a x ≤ 10 * δ := ha.le.trans h₁.one
  have hr' : mv r x ≤ 10 * δ := hd'.le.trans h₂.one
  have hf₁ : IsOfFinOrder a := orderOf_ne_zero_iff.mp (by
    rw [← p.lifted_order hd hB hx ha' h₁]; exact orderOf_ne_zero_iff.mpr hf)
  have hc' : IsOfFinOrder (φ r) := by
    rw [hr]
    exact fin_conj hf g
  have h₂' : Centred δ (φ r) (π x) := by rwa [hr]
  have hf₂ : IsOfFinOrder r := orderOf_ne_zero_iff.mp (by
    rw [← p.lifted_order hd hB hx hr' h₂']; exact orderOf_ne_zero_iff.mpr hc')
  have hr₀ : r ≠ 1 := by
    intro he
    rw [he, map_one] at hr
    apply hne
    simpa [mul_assoc] using congrArg (fun z => g⁻¹ * (z * g)) hr.symm
  have he : dist x (l • x) = dist (π x) (π (l • x)) := by rw [hl', p.equivariant, hl]
  have ends : mv (φ r) (π (l • x)) ≤ 10 * δ := by
    rw [p.equivariant, hr, hl, mv_conj]; exact h₁.one
  have hpath (z : X) (hz : dist x z + dist z (l • x) = dist x (l • x)) :
      ht (π z) ≤ B ∧ mv (φ r) (π z) ≤ 12 * δ := by
    have hm : mv (φ r) (π z) ≤ 12 * δ :=
      (move_of_between h (p.image_cut he hz) _ _ h₂'.one ends).trans (by linarith)
    exact ⟨p.low_along ft v h hd hB hx hr' hf₂ hr₀ hm, hm⟩
  have hj := p.along (g := r) (x := x) (y := l • x) (R := 12 * δ) u (by linarith)
    (hr'.trans (by linarith)) hpath
  have hhigh := (hpath (l • x) (by simp)).1
  have eq : r = l * a * l⁻¹ := by
    apply p.unique (x := l • x) (by linarith) (by rw [hr, map_mul, map_mul, map_inv, hl])
    change mv r (l • x) + mv (l * a * l⁻¹) (l • x) ≤ _
    rw [mv_conj]; linarith
  have H : Commute a r := p.lift_commute (o := x) (a := a) (b := r) (by linarith) (by linarith)
    (by linarith) (by linarith) (by rwa [hr])
  rw [eq] at H
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (old.normal a l (fun hh => hne (by rw [hh, map_one])) hf₁ H)
  exact mem_zpowers_iff.mpr ⟨n, by rw [← map_zpow, hn, hl]⟩

/-- Transfer of the prime torsion condition through a surjective projection under the peak,
free-top, vertex and hyperbolicity bounds below. -/
public theorem prime_kernel [Nonempty Y] (p : Projection φ π ht B) (old : PrimeKernel G)
    (surj : Function.Surjective π) (pk : Peaks H ht δ B P) (ft : FreeTop G π ht B)
    (u : VertexMetric X) (v : VertexMetric Y) (h : IsDeltaHyperbolic Y δ) (hd : 1 ≤ δ)
    (hB : 50 * δ ≤ B) : PrimeKernel H := by
  let y : Y := Classical.arbitrary Y
  constructor
  · intro b hn hf
    obtain ⟨z, hz, _⟩ := common_centre v h hd y hf hf (Commute.refl b)
    by_cases hh : ht z ≤ 10 * δ
    · obtain ⟨x, rfl⟩ := surj z
      obtain ⟨a, rfl, ha⟩ := p.representative x b
      have he := p.lifted_order hd hB hh (ha.le.trans hz.one) hz
      rw [he]
      exact old.size a (fun h₁ => hn (by rw [h₁, map_one]))
        (orderOf_ne_zero_iff.mp (by rw [← he]; exact orderOf_ne_zero_iff.mpr hf))
    · obtain ⟨x, hx, hx'⟩ := pk.over z (lt_of_not_ge hh)
      exact pk.size b x hx hn (hx' _ hz.one)
  · intro b g hn hf hc
    have hg : IsOfFinOrder (g * b * g⁻¹) := fin_conj hf g
    obtain ⟨z, hz, hz'⟩ := common_centre v h hd y hf hg hc
    by_cases hh : ht z ≤ 10 * δ
    · obtain ⟨x, rfl⟩ := surj z
      exact p.low_normal old ft u v h hd hB g hn hf hc hh hz hz'
    · obtain ⟨x, hx, hx'⟩ := pk.over z (lt_of_not_ge hh)
      have hb := hx' _ hz.one
      have hhg := hx' _ hz'.one
      have hf' : g * b * g⁻¹ ≠ 1 := by
        intro e
        apply hn
        simpa [mul_assoc] using congrArg (fun t => g⁻¹ * (t * g)) e
      have hgx : (g * b * g⁻¹) • (g • x) = g • x := by
        rw [mul_smul, inv_smul_smul, mul_smul, hb]
      exact pk.cyclic b g x hx hn hb (p.fixed_peak_unique surj pk ft v h hd hB
        (pk.perm _ _ hx) hx hf' hg hgx hhg)

end Projection

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
