/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenMotions
import Mathlib.Tactic

/-!
# Long segments in the quotient distance, exponent `2 ^ k`

Windows use the axes of `elemOf h`; elements fixing them may have nontrivial finite order.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- Inserting a point with small excess costs at most `5 ρ` in the coned-off distance. -/
private theorem dc_insert {x y m : Γ} (hm : d x m + d m y ≤ d x y + 20) :
    edc d n L ρ x m + edc d n L ρ m y ≤ edc d n L ρ x y + 5 * ρ := by
  have h1 : 10 * Δ ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge, hC.ρ_ge]
  exact (hS.insertion hC.toEConst h1 (C := econes d n L)
    (fun A hA => by obtain ⟨E₀, -, hE₀⟩ := hA; exact ⟨E₀, hE₀⟩) hm).trans
    (by linarith [hC.rho_ge])

/-- For `5 ≤ t ≤ edc x y`, some point of the original segment has coned-off distance from `x` in
`[t,t+10]`. -/
private theorem dc_point {x y : Γ} {t : ℝ} (ht : 5 ≤ t) (hty : t ≤ edc d n L ρ x y) :
    ∃ m, d x m + d m y ≤ d x y + 1 ∧ t ≤ edc d n L ρ x m ∧ edc d n L ρ x m ≤ t + 10 := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  let B := {m | d x m + d m y ≤ d x y + 1 ∧ t ≤ edc d n L ρ x m}
  have : Nonempty B := ⟨⟨y, by linarith [H.hyp.self y], hty⟩⟩
  obtain ⟨⟨m, hm, h1⟩, h2⟩ := exists_lt_of_ciInf_lt (show
    (⨅ w : B, d x w) < (⨅ w : B, d x w) + 1 by linarith)
  refine ⟨m, hm, h1, ?_⟩
  have h3 := df_le (C := econes d n L) H hρ x m
  obtain ⟨w, hw, hw'⟩ := hS.geo x y (d x m - 3) (by linarith)
    (by linarith [H.hyp.nonneg m y])
  rw [abs_le] at hw
  have h4 : edc d n L ρ x w < t := by
    by_contra! h
    have h5 := ciInf_le (f := fun z : B => d x z) ⟨0,
      by rintro _ ⟨z, rfl⟩; exact H.hyp.nonneg _ _⟩ ⟨w, hw', h⟩
    simp only at h2 h5
    linarith
  have h5 := H.hyp.close hw' hm
  rw [abs_of_nonpos (by linarith)] at h5
  linarith [edc_tri (n := n) (L := L) H hρ x w m,
    df_le (C := econes d n L) H hρ w m]

/-- A long projection along a sub-segment gives a long projection along the whole segment. -/
private theorem long_tw {x y a b : Γ} (hab : d x a + d a b + d b y ≤ d x y + 5)
    {E : EAxisId d n L} {u v : Γ} (hu : u ∈ cax n d E.1) (hv : v ∈ cax n d E.1)
    (ht : 100 * ρ < tw d a b u v) : ∃ p ∈ cax n d E.1, ∃ q ∈ cax n d E.1,
      99 * ρ ≤ tw d x y p q ∧ ∃ m, d a m + d m b ≤ d a b + 1 ∧ d m p ≤ 357 := by
  have H := hS.lhyp.hyp
  have hρ := hC.rho_ge
  unfold tw at ht
  obtain ⟨m, p, h1, h2, hp, h3⟩ := hS.cexists_pass hC.toEConst hu hv
    (p := a) (q := b) (t := pos d a b u + 2) le_rfl (by linarith)
  obtain ⟨m', q, h4, h5, hq, h6⟩ := hS.cexists_pass hC.toEConst hu hv
    (p := a) (q := b) (t := pos d a b v - 2) (by linarith) le_rfl
  refine ⟨p, hp, q, hq, ?_, m, h1, h3⟩
  rw [abs_le] at h2 h5
  have c1 : d x p ≤ d x a + d a m + 357 := by linarith [H.tri x a m, H.tri x m p]
  have c2 : d y q ≤ d b y + d m' b + 357 := by
    linarith [H.tri y b m', H.tri y m' q, H.symm y b, H.symm b m']
  rw [tw_eq]
  linarith [H.tri x p y, H.tri x q y, H.symm p y, H.symm q y]

/-- Inverses move the ends of a segment as much as the element. -/
private theorem EMoves.inv' {x y h : Γ} {M : ℝ} (hh : EMoves d n L ρ M x y h) :
    EMoves d n L ρ M x y h⁻¹ := by
  have hρ0 : 0 ≤ ρ := by linarith [hC.rho_ge]
  have key : ∀ z, edq d n L ρ z (h⁻¹ * z) = edq d n L ρ z (h * z) := fun z => by
    have := edq_mul (n := n) (L := L) hS.lhyp hρ0 h z (h⁻¹ * z)
    rw [mul_inv_cancel_left] at this
    rw [← this, (hS.edq_hyp hC).symm]
  exact ⟨by rw [key]; exact hh.1, by rw [key]; exact hh.2⟩

/-- Powers move the ends of a segment at most linearly. -/
theorem EMoves.zpow' {x y h : Γ} {M : ℝ} (_hM : 0 ≤ M) (hh : EMoves d n L ρ M x y h) (j : ℤ) :
    EMoves d n L ρ (j.natAbs * M) x y (h ^ j) := by
  have hρ0 : 0 ≤ ρ := by linarith [hC.rho_ge]
  have pow : ∀ {u : Γ}, EMoves d n L ρ M x y u → ∀ m : ℕ, EMoves d n L ρ (m * M) x y (u ^ m) := by
    intro u hu m
    induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact ⟨by rw [one_mul, (hS.edq_hyp hC).self], by rw [one_mul, (hS.edq_hyp hC).self]⟩
    | succ m ih =>
      have := ih.mul hS hC hu
      rw [pow_succ]
      push_cast
      convert this using 1
      ring
  rcases Int.natAbs_eq j with hj | hj
  · have e : h ^ j = h ^ j.natAbs := by
      conv_lhs => rw [hj]
      rw [zpow_natCast]
    rw [e]
    exact pow hh j.natAbs
  · have e : h ^ j = h⁻¹ ^ j.natAbs := by
      conv_lhs => rw [hj]
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e]
    exact pow (EMoves.inv' hS hC hh) j.natAbs

/-- Assume `ENrm` and `edc ≤ edq + 1 ≤ 50 * Δ * ρ`. A class with signed projection at least
`99 * ρ` and both endpoint coordinates greater than `M + 2` is visible at threshold `M`. -/
private theorem visibleM_of_tw {x y : Γ} (hn : ENrm d n L x y)
    (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1) (hR : edq d n L ρ x y + 1 ≤ 50 * Δ * ρ)
    {E : EAxisId d n L} {p q : Γ} (hp : p ∈ cax n d E.1) (hq : q ∈ cax n d E.1)
    (ht : 99 * ρ ≤ tw d x y p q) {M : ℝ} (hx : M + 2 < ecoord ρ x E)
    (hy : M + 2 < ecoord ρ y E) : EVisibleM hS.lhyp ρ M x y E := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  obtain ⟨D, hD, hD1, hD2⟩ := hS.eexists_rot hC.toEConst hC.even (by linarith [hC.T_ge])
  have hr := hS.ra_of_nrm hC hD hD1 hD2 hn (E := E) hp hq ht (by linarith)
  intro g hg
  obtain ⟨k, hk, h⟩ := hS.crs_image hC hD hD1 hD2 hn hmin hR (by linarith) hr
    (fun _ hu => hx.trans_le (hS.coord_le hC (E := E) x hu))
    (fun _ hu => hy.trans_le (hS.coord_le hC (E := E) y hu)) hg.1 hg.2
  have h1 := h 1 (one_mem _)
  rw [one_mul] at h1
  obtain ⟨u, hu, v, hv, h2⟩ := hD2 (ecj hS.lhyp k (ecj hS.lhyp g E)) x y (30 * ρ)
    (by linarith) (by linarith)
  exact ⟨k, hk, u, hu, v, hv, h2.le⟩

/-- If a class is visible with threshold `M` and `h` moves `x` and `y` by at most `M'`, with
`1000 L ρ + M' ≤ M`, then its conjugate by `h` is visible. -/
theorem visible_ecj_of_visibleM {x y h : Γ} {E : EAxisId d n L} {M M' : ℝ}
    (hE : EVisibleM hS.lhyp ρ M x y E) (hh : EMoves d n L ρ M' x y h)
    (hM : 1000 * L * ρ + M' ≤ M) : EVisible hS.lhyp ρ x y (ecj hS.lhyp h E) := by
  intro g hg
  rw [ecj_ecj]
  exact hE (g * h) ((hg.mul hS hC hh).mono hM)

/-- For a lift with `edc ≤ edq + 1` and a subsegment `a,b` of excess at most `5`, if a point on it
(excess at most `1`) is within `357` of the class axis, the coordinate lies between
`edc x a - 15 * ρ` and `edc x b + 6 * ρ`. -/
private theorem coord_window {x y a b m : Γ} (hab : d x a + d a b + d b y ≤ d x y + 5)
    (hm : d a m + d m b ≤ d a b + 1) (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    {E : EAxisId d n L} {p : Γ} (hp : p ∈ cax n d E.1) (hmp : d m p ≤ 357) :
    edc d n L ρ x a - 15 * ρ ≤ ecoord ρ x E ∧ ecoord ρ x E ≤ edc d n L ρ x b + 6 * ρ := by
  have H := hS.lhyp
  have hρ : 0 ≤ ρ := by linarith [hC.rho_ge]
  have Hq := hS.edq_hyp hC
  have bnd := edq_le_edc (n := n) (L := L) H hρ
  have h1 : edq d n L ρ m p ≤ 357 := ((bnd m p).trans (df_le H hρ m p)).trans hmp
  have h2 := hS.dc_insert hC (x := x) (y := y) (m := a) (by linarith [H.hyp.tri a b y])
  have h3 := hS.dc_insert hC (x := x) (y := b) (m := m)
    (by linarith [H.hyp.tri x a m, H.hyp.tri x b y])
  have h4 := hS.dc_insert hC (x := a) (y := y) (m := m)
    (by linarith [H.hyp.tri x a y, H.hyp.tri m b y])
  have h5 := hS.coord_le hC (E := E) x hp
  have h6 := hS.coord_le hC (E := E) y hp
  have h7 := Hq.tri y m p
  rw [Hq.symm y m] at h7
  constructor
  · linarith only [h1, h2, h4, h6, h7, hmin, hS.coord_pair hC x y E, hC.rho_ge,
      bnd m y, (Hq.nonneg a m).trans (bnd a m)]
  · linarith only [h1, h3, h5, Hq.tri x m p, bnd x m, (Hq.nonneg m b).trans (bnd m b), hC.rho_ge]

end EStageFull

/-- The scales of a step of exponent `n`, for `n` a power of two. -/
structure EScale (n : ℕ) (L Δ τ ρ : ℝ) : Prop extends ESConst n L Δ τ ρ where
  large : 1000000000 * L ≤ Δ
  long : 1000000 * L * ρ ≤ τ * n
  small : τ * (10 * ρ) ≤ L / 4
  apexRoom : (1000 + 200 * ((2 * Nat.log 2 n + 2 : ℕ) : ℝ)) * L ≤ Δ
  pow2 : n = 2 ^ Nat.log 2 n

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : EScale n L Δ τ ρ)
include hS hC

/-- On a lift with `edc ≤ edq + 1`, an element moving both ends by at most `200 * L * ρ` in the
quotient distance moves each point of the segment (excess at most `1`) by at most
`300 * L * ρ - 1` in that distance. -/
theorem window_key {x y m g : Γ} (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1)
    (hm : d x m + d m y ≤ d x y + 1) (hg : EMoves d n L ρ (200 * L * ρ) x y g) :
    edq d n L ρ m (g * m) + 1 ≤ 300 * L * ρ := by
  have hρ := hC.rho_ge
  have hp := hC.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have bnd := edq_le_edc (n := n) (L := L) hS.lhyp hρ0
  have he := hS.dc_insert hC.toESConst (x := x) (y := y) (m := m) (by linarith)
  have h1 : edq d n L ρ x m + edq d n L ρ m y ≤ edq d n L ρ x y + 6 * ρ := by
    linarith [bnd x m, bnd m y]
  have h2 := (hS.edq_hyp hC.toESConst).convex hg.1 hg.2
    (edq_mul hS.lhyp hρ0 g x m) (edq_mul hS.lhyp hρ0 g y m) h1
  linarith

/-- Assume `ENrm`, `M ≤ Δ * ρ`, `edc ≤ edq + 1`, `9 * Δ * ρ ≤ edq` and `edq + 1 ≤ 50 * Δ * ρ`. For
each `2 * Δ * ρ ≤ t ≤ 6 * Δ * ρ`, either the segment contains a cone-free window of length at
least `Δ * ρ - 10`, or some class visible at threshold `M` has coordinate in
`[t - 15 * ρ, t + Δ * ρ + 7 * ρ]`. -/
theorem windowM {x y : Γ} (hn : ENrm d n L x y) {M : ℝ} (hM : M ≤ Δ * ρ)
    (hmin : edc d n L ρ x y ≤ edq d n L ρ x y + 1) (hR : edq d n L ρ x y + 1 ≤ 50 * Δ * ρ)
    (hl : 9 * Δ * ρ ≤ edq d n L ρ x y) (t : ℝ) (ht : 2 * Δ * ρ ≤ t) (ht' : t ≤ 6 * Δ * ρ) :
    (∃ a b : Γ, d x a + d a y ≤ d x y + 1 ∧ d x b + d b y ≤ d x y + 1 ∧ Δ * ρ - 10 ≤ d a b ∧
      EConeFree d n L ρ a b) ∨ ∃ E : EAxisId d n L, EVisibleM hS.lhyp ρ M x y E ∧
      t - 15 * ρ ≤ ecoord ρ x E ∧ ecoord ρ x E ≤ t + Δ * ρ + 7 * ρ := by
  have H := hS.lhyp
  have C := hC.toESConst
  have hρ := C.rho_ge
  have hp := C.prod
  have hρ0 : 0 ≤ ρ := by linarith
  have hΔ := mul_le_mul_of_nonneg_right hC.large hρ0
  have hxy := edq_le_edc (n := n) (L := L) H hρ0 x y
  obtain ⟨a, ha, ha1, ha2⟩ := hS.dc_point C (x := x) (y := y) (t := t) (by linarith) (by linarith)
  obtain ⟨b, hb, hb1, hb2⟩ := hS.dc_point C (x := x) (y := y) (t := t + Δ * ρ)
    (by linarith) (by linarith)
  have hd : Δ * ρ - 10 ≤ d a b := by
    linarith [edc_tri (n := n) (L := L) H hρ0 x a b, df_le (C := econes d n L) H hρ0 a b]
  by_cases hf : EConeFree d n L ρ a b
  · exact .inl ⟨a, b, ha, hb, hd, hf⟩
  right
  unfold EConeFree at hf
  push Not at hf
  obtain ⟨E, hE, u, hu, v, hv, h⟩ := hf
  have hc := H.hyp.close ha hb
  have horder : d x a ≤ d x b := by
    by_contra! hw
    rw [abs_of_pos (by linarith)] at hc
    have h1 := hS.dc_insert C (x := x) (y := a) (m := b) (by linarith [H.hyp.symm b a])
    have h2 := (hS.edq_hyp C).nonneg b a
    linarith only [h1, h2, edq_le_edc (n := n) (L := L) H hρ0 b a, ha2, hb1, hΔ, hp, hρ]
  rw [abs_of_nonpos (by linarith)] at hc
  have hab : d x a + d a b + d b y ≤ d x y + 5 := by linarith
  let A : EAxisId d n L := ⟨E, hE⟩
  obtain ⟨p, h1, q, h2, h3, m, h4, h5⟩ := hS.long_tw C hab (E := A) hu hv h
  obtain ⟨lo, hi⟩ := hS.coord_window C hab h4 hmin (E := A) h1 h5
  refine ⟨A, hS.visibleM_of_tw C hn hmin hR h1 h2 h3 ?_ ?_, by linarith, by linarith⟩
  · linarith only [ha1, lo, ht, hΔ, hp, hρ, hM]
  · linarith only [hS.coord_pair C x y A, hb2, hi, ht', hl, hΔ, hp, hρ, hM]

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
