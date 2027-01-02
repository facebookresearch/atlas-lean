/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Quotient
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Translation lengths in the quotient by the relators
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

namespace Stage

section Rotate

variable (hS : Stage n L Δ τ d) (hC : Const n L Δ τ)
include hS hC

-- Comparison of the two directions of translation.
theorem axis_rot {E : Subgroup Γ} (hE : IsClass d n L E) {p q r : Γ} (hp : p ∈ ax d E)
    (hq : q ∈ ax d E) (hr : r ∈ E) : ∃ e : Γ, (e = r ∨ e = r⁻¹) ∧
      d p (e * q) ≤ |d p q - d p (r * p)| + 2000 := by
  have H := hS.lhyp
  obtain ⟨h, hh, -, h1, -⟩ := hS.class_short hC hE
  obtain ⟨j, hp', hq', -⟩ := hS.common_axis hC hE hp hq hh h1 0
  set w := h ^ j
  have hw : ∀ s ∈ E, Commute s w := fun s hs => hS.class_commute hC hE hs (pow_mem hh j)
  have hn := H.hyp.nonneg p (r * p)
  obtain ⟨K, hK⟩ := OnAx.mid' H w (s := 164) (by norm_num) (max (d p p) (max (d q p)
    (d (r⁻¹ * q) p))) (d p (r * p) + 1000)
  obtain ⟨a1, a2, a3⟩ := hK p p hp' (le_max_left _ _) K le_rfl
  obtain ⟨b1, b2, b3⟩ := hK q p hq' ((le_max_left _ _).trans (le_max_right _ _)) K le_rfl
  obtain ⟨c1, c2, c3⟩ := hK (r⁻¹ * q) p (hq'.commute H (hw _ (inv_mem hr)))
    ((le_max_right _ _).trans (le_max_right _ _)) K le_rfl
  set X := w ^ (-(K : ℤ)) * p
  set Y := w ^ (K : ℤ) * p
  have hX : d X (r * X) ≤ d p (r * p) := (H.commute_dist (hw r hr) _ _).le
  have hY : d Y (r * Y) ≤ d p (r * p) := (H.commute_dist (hw r hr) _ _).le
  have sh := fun {v : Γ} (h1 : d p (r * p) + 1000 ≤ d X v) (h2 : d p (r * p) + 1000 ≤ d v Y)
      (h3 : d X v + d v Y ≤ d X Y + (164 + 8)) =>
    H.hyp.shift (v := v) (v' := r * v) hX hY (H.inv _ _ _) (H.inv _ _ _) (H.inv _ _ _) h3
      (by linarith) (by linarith)
  obtain ⟨p1, p2, p3⟩ := sh a1 a2 a3
  obtain ⟨q1, q2, q3⟩ := sh b1 b2 b3
  obtain ⟨r1, r2, r3⟩ := sh c1 c2 c3
  rw [mul_inv_cancel_left] at r1 r2 r3
  have k1 := H.hyp.close (x := X) (y := Y) (a := p) (b := r * q) (e := 176)
    (by linarith) (by linarith)
  have k2 := H.hyp.close (x := X) (y := Y) (a := p) (b := r⁻¹ * q) (e := 176)
    (by linarith) (by linarith)
  have k3 := H.hyp.close (x := X) (y := Y) (a := p) (b := q) (e := 176)
    (by linarith) (by linarith)
  have k4 := H.hyp.close (x := X) (y := Y) (a := p) (b := r * p) (e := 176)
    (by linarith) (by linarith)
  have t1 := H.hyp.tri X p q
  have t2 := H.hyp.tri X q p
  have t3 := H.hyp.tri X p (r * p)
  have t4 := H.hyp.tri X (r * p) p
  have e1 := H.hyp.symm q p
  have e2 := H.hyp.symm (r * p) p
  have key : d p (r * q) ≤ |d p q - d p (r * p)| + 2000 ∨
      d p (r⁻¹ * q) ≤ |d p q - d p (r * p)| + 2000 := by
    have f1 := le_abs_self (d p q - d p (r * p))
    have f2 := neg_abs_le (d p q - d p (r * p))
    rcases abs_cases (d X p - d X q) with ⟨g3, g3'⟩ | ⟨g3, g3'⟩ <;>
    rcases abs_cases (d X p - d X (r * p)) with ⟨g4, g4'⟩ | ⟨g4, g4'⟩ <;>
    rw [g3] at k3 <;> rw [g4] at k4
    · right
      rcases abs_cases (d X p - d X (r⁻¹ * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k2 <;> linarith
    · left
      rcases abs_cases (d X p - d X (r * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k1 <;> linarith
    · left
      rcases abs_cases (d X p - d X (r * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k1 <;> linarith
    · right
      rcases abs_cases (d X p - d X (r⁻¹ * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k2 <;> linarith
  rcases key with h | h
  · exact ⟨r, .inl rfl, h⟩
  · exact ⟨r⁻¹, .inr rfl, h⟩

omit hC in
-- Axis criterion near a minimum of displacement.
theorem onAx_of_min {h x : Γ} (hx : 100 ≤ d x (h * x))
    (hmin : ∀ y, d x (h * x) ≤ d y (h * y) + 1) : OnAx d 40 h x := by
  have H := hS.lhyp
  obtain ⟨m, h1, h2⟩ := hS.geo x (h * x) (d x (h * x) / 2) (by linarith) (by linarith)
  have h3 := hmin m
  rw [abs_le] at h1
  have e1 : d (h * x) (h * m) = d x m := H.inv _ _ _
  have e2 : d (h * x) (h ^ 2 * x) = d x (h * x) := by rw [pow_two, mul_assoc, H.inv]
  have e3 : d (h * m) (h ^ 2 * x) = d m (h * x) := by rw [pow_two, mul_assoc, H.inv]
  have e4 := H.hyp.symm (h * m) (h * x)
  have e5 := H.hyp.symm (h ^ 2 * x) (h * x)
  have e6 := H.hyp.symm (h ^ 2 * x) (h * m)
  have e7 := H.hyp.symm m x
  have e8 := H.hyp.symm (h * x) m
  have e9 := H.hyp.symm (h * x) x
  refine ⟨by linarith, ?_⟩
  rcases H.hyp.four m x (h * m) (h * x) with a | a
  · linarith
  · rcases H.hyp.four x (h ^ 2 * x) (h * m) (h * x) with b | b <;> linarith

end Rotate

section Min

variable (hS : Stage n L Δ τ d) (hC : SConst n L Δ τ ρ)
include hS hC

-- Overlap between an axis and a segment of a nearly minimizing orbit.
theorem overlap_min {h x : Γ} (hax : OnAx d 40 h x) (hx : L ≤ d x (h * x)) {E : Subgroup Γ}
    (hE : IsClass d n L E) (hhE : h ∉ E) (m : ℕ) {y y' : Γ} (hy : y ∈ ax d E) (hy' : y' ∈ ax d E) :
    tw d x (h ^ m * x) y y' ≤ d x (h * x) + 8 * Δ ∧
      ((∀ k ∈ rel d n L, ∀ y, d x (h * x) ≤ d y (k * h * y) + 1) →
        ∀ r ∈ rotE d n L E, r ≠ 1 → ∀ p ∈ ax d E,
          tw d x (h ^ m * x) y y' ≤ d p (r * p) / 2 + 10 * Δ) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  by_cases hb : tw d x (h ^ m * x) y y' ≤ 8 * Δ
  · refine ⟨by linarith, fun _ r hr hr1 p _ => ?_⟩
    have := hS.le_rot hC hE hr hr1 p
    linarith
  push Not at hb
  obtain ⟨m₁, p₁, a1, a2, a3, a4⟩ := hS.exists_pass hC.toConst hE hy hy' (p := x) (q := h ^ m * x)
    (t := pos d x (h ^ m * x) y + 2) le_rfl (by unfold tw at hb; linarith)
  obtain ⟨m₂, p₂, b1, b2, b3, b4⟩ := hS.exists_pass hC.toConst hE hy hy' (p := x) (q := h ^ m * x)
    (t := pos d x (h ^ m * x) y' - 2) (by unfold tw at hb; linarith) le_rfl
  -- the line of `h`
  obtain ⟨K, hK⟩ := OnAx.mid' H h (s := 40) (by norm_num) (max (d x x) (d (h ^ m * x) x))
    (2 * d x (h * x) + 2 * d x (h ^ m * x) + 1000)
  obtain ⟨c1, c2, c3⟩ := hK x x hax (le_max_left _ _) K le_rfl
  obtain ⟨-, -, c6⟩ := hK (h ^ m * x) x (hax.commute H ((Commute.refl h).pow_left m))
    (le_max_right _ _) K le_rfl
  have line : ∀ i : ℕ, d (h ^ (-(K : ℤ)) * x) (h ^ i * x) = d x (h ^ (K + i) * x) := fun i => by
    have := H.dist_zpow h K (h ^ (-(K : ℤ)) * x) (h ^ i * x)
    rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_natCast, ← mul_assoc,
      ← pow_add] at this
    exact this.symm
  have l0 := line 0
  have l1 := line 1
  have l2 := line m
  rw [pow_zero, one_mul, add_zero] at l0
  rw [pow_one] at l1
  have la := hax.line_add H K 1
  have lb := hax.line_add H K m
  rw [pow_one] at la
  set X := h ^ (-(K : ℤ)) * x with hX
  set Z := h ^ (K : ℤ) * x with hZ
  set z := h ^ m * x with hz
  have hℓ := H.hyp.nonneg x (h * x)
  have hzn := H.hyp.nonneg x z
  have hXh : d X (h * X) ≤ d x (h * x) := (H.commute_dist (Commute.refl h) _ _).le
  have hZh : d Z (h * Z) ≤ d x (h * x) := (H.commute_dist (Commute.refl h) _ _).le
  obtain ⟨-, x2, x3⟩ := H.hyp.shift (v := x) (v' := h * x) hXh hZh (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) c3 (by linarith) (by linarith)
  have x4 := H.hyp.tri X x (h * x)
  -- positions on the line of points of the segment `[x, z]`
  have onl : ∀ v, d x v + d v z ≤ d x z + 1 → d X v + d v Z ≤ d X Z + 100 ∧
      d X x + d x v - 45 ≤ d X v ∧ d X v ≤ d X x + d x v := fun v hv => by
    have t1 := H.hyp.tri X v z
    have t2 := H.hyp.tri X x v
    have t3 := H.hyp.tri v z Z
    have t4 := H.hyp.tri X x z
    exact ⟨by linarith, by linarith, t2⟩
  obtain ⟨m1, m1', m1''⟩ := onl m₁ a1
  obtain ⟨m2, m2', m2''⟩ := onl m₂ b1
  have n1 := H.hyp.nonneg m₁ z
  have n2 := H.hyp.nonneg m₂ z
  have t1 := H.hyp.tri x m₁ Z
  have t2 := H.hyp.tri x m₂ Z
  have n3 := H.hyp.nonneg x m₁
  have n4 := H.hyp.nonneg x m₂
  obtain ⟨u1, u2, u3⟩ := H.hyp.shift (v := m₁) (v' := h * m₁) hXh hZh (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) m1 (by linarith) (by linarith)
  obtain ⟨w1, w2, w3⟩ := H.hyp.shift (v := m₂) (v' := h * m₂) hXh hZh (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) m2 (by linarith) (by linarith)
  rw [abs_le] at a2 b2
  have hb' := hb
  unfold tw at hb hb' ⊢
  -- a point of the line between two others lies on the segment between them
  have btw : ∀ {a b c : Γ}, d X a + d a Z ≤ d X Z + 104 → d X b + d b Z ≤ d X Z + 104 →
      d X c + d c Z ≤ d X Z + 104 → d X a ≤ d X b + 200 → d X b ≤ d X c + 200 →
      d a b + d b c ≤ d a c + 1000 ∧ d X c - d X a ≤ d a c ∧ d a b ≤ |d X a - d X b| + 106 := by
    intro a b c ha hb hc h1 h2
    have k1 := H.hyp.close ha hb
    have k2 := H.hyp.close hb hc
    have t := H.hyp.tri X a c
    have n := H.hyp.nonneg a c
    refine ⟨?_, by linarith, by linarith⟩
    rcases abs_cases (d X a - d X b) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
    rcases abs_cases (d X b - d X c) with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
    rw [g] at k1 <;> rw [f] at k2 <;> linarith
  have hfirst : pos d x z y' - pos d x z y ≤ d x (h * x) + 8 * Δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, p, hp, hu, rfl⟩ := hE
    have hE : IsClass d n L (Subgroup.centralizer {u}) := ⟨u, p, hp, hu, rfl⟩
    have huE : u ∈ Subgroup.centralizer {u} :=
      Subgroup.mem_centralizer_singleton_iff.2 (Commute.refl u)
    have hdis : ∀ q ∈ ax d (Subgroup.centralizer {u}), d q (u * q) ≤ L + 50 := by
      rintro q ⟨g, hg, hq⟩
      have := hq.disp_le H (by norm_num) (hS.class_commute hC.toConst hE huE hg) p
      linarith
    have hnear : ∀ {v q : Γ}, q ∈ ax d (Subgroup.centralizer {u}) → d v q ≤ 357 →
        d v (u * v) ≤ L + 1000 := fun {v q} hq hvq => by
      have t1 := H.hyp.tri v q (u * v)
      have t2 := H.hyp.tri q (u * q) (u * v)
      have e1 := H.inv u q v
      have e2 := H.hyp.symm q v
      linarith [hdis q hq]
    have v1 := hnear a3 a4
    have v2 := hnear b3 b4
    have conj : ∀ v : Γ, d (h * v) (h * u * h⁻¹ * (h * v)) = d v (u * v) := fun v => by
      rw [show h * u * h⁻¹ * (h * v) = h * (u * v) by group, H.inv]
    obtain ⟨s1, s2, -⟩ := btw (a := m₁) (b := h * m₁) (c := m₂) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨s3, s4, -⟩ := btw (a := h * m₁) (b := m₂) (c := h * m₂) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have f1 := H.hyp.convex v1 v2 (H.inv _ _ _) (H.inv _ _ _) s1
    have f2 := H.hyp.convex (p := h * m₁) (q := h * m₂) (m := m₂)
      ((conj m₁).le.trans v1) ((conj m₂).le.trans v2) (H.inv _ _ _) (H.inv _ _ _) s3
    have t3 := H.hyp.tri X (h * m₁) m₂
    have hcomm := hS.overlap (h * u * h⁻¹) u (h * m₁) m₂ (by rw [conj]; linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    exact hhE (Subgroup.mem_centralizer_singleton_iff.2 (hS.commute_of_conj hC.toConst hu hp hcomm))
  refine ⟨hfirst, fun hmin r hr hr1 p hp => ?_⟩
  by_contra hcon
  push Not at hcon
  have hrE : r ∈ E := by
    obtain ⟨s, hs, rfl⟩ := hS.mem_rotE hC.toConst hE hr
    exact pow_mem hs n
  have hR := hS.le_rot hC hE hr hr1 p₁
  have hRp : d p₁ (r * p₁) ≤ d p (r * p) + 50 := by
    obtain ⟨g, hg, h1⟩ := a3
    have := h1.disp_le H (by norm_num) (hS.class_commute hC.toConst hE hrE hg) p
    linarith
  -- a point `q` of `[m₁, h * m₁]` near the axis and far from `m₁`
  obtain ⟨q, q', hq', hqq, hq1, hq2, hq3⟩ : ∃ q q', q' ∈ ax d E ∧ d q q' ≤ 3000 ∧
      d X q + d q Z ≤ d X Z + 104 ∧ d X q ≤ d X (h * m₁) + 200 ∧
      d X m₁ + (pos d x z y' - pos d x z y) - 8 * Δ - 1000 ≤ d X q := by
    rcases le_total (d X m₂) (d X (h * m₁)) with hc | hc
    · exact ⟨m₂, p₂, b3, by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨s1, -, -⟩ := btw (a := m₁) (b := h * m₁) (c := m₂) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have t1 := H.hyp.tri p₁ m₁ (h * m₁)
      have t2 := H.hyp.tri (h * m₁) m₂ p₂
      have t3 := H.hyp.tri m₁ p₁ m₂
      have t4 := H.hyp.tri p₁ p₂ m₂
      have e1 := H.hyp.symm p₁ m₁
      have e2 := H.hyp.symm p₂ m₂
      obtain ⟨q', h1, h2⟩ := hS.ax_quasiconvex hC.toConst hE a3 b3 (m := h * m₁) (e := 2500)
        (by norm_num) (by linarith)
      exact ⟨h * m₁, q', h1, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨e, he, hrot⟩ := hS.axis_rot hC.toConst hE a3 hq' hrE
  have heK : e ∈ rel d n L := by
    rcases he with rfl | rfl
    · exact rotE_le E hr
    · exact inv_mem (rotE_le E hr)
  have hm := hmin e heK m₁
  obtain ⟨-, -, s1⟩ := btw (a := q) (b := h * m₁) (c := h * m₁) hq1 (by linarith) (by linarith)
    hq2 (by linarith)
  have t1 := H.hyp.tri m₁ p₁ (e * h * m₁)
  have t2 := H.hyp.tri p₁ (e * q') (e * h * m₁)
  have t3 := H.hyp.tri (e * q') (e * q) (e * h * m₁)
  have e1 : d (e * q') (e * q) = d q q' := by rw [H.inv, H.hyp.symm]
  have e2 : d (e * q) (e * h * m₁) = d q (h * m₁) := by rw [mul_assoc, H.inv]
  have t4 := H.hyp.tri X m₁ q
  have t5 := H.hyp.tri m₁ p₁ q
  have t6 := H.hyp.tri p₁ q' q
  have e3 := H.hyp.symm q' q
  have s2 := H.hyp.close (x := X) (y := Z) (a := m₁) (b := q) (e := 104) (by linarith) hq1
  have t7 := H.hyp.tri p₁ m₁ q'
  have t8 := H.hyp.tri m₁ q q'
  have e4 := H.hyp.symm p₁ m₁
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at s2
  rcases abs_cases (d X q - d X (h * m₁)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
  rcases abs_cases (d p₁ q' - d p₁ (r * p₁)) with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
  rw [g] at s1 <;> rw [f] at hrot <;> linarith

-- Power dichotomy in the quotient.
theorem lox_quotient (h : Γ) : h ^ n ∈ rel d n L ∨
    ∀ (q : Γ) (m : ℕ), L / 4 * m ≤ dq d n L ρ q (h ^ m * q) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  have hN := rel_normal (n := n) (L := L) H
  -- powers of the lifts of `h` are lifts of the powers of `h`
  have hpow : ∀ k ∈ rel d n L, ∀ m : ℕ, ∃ k' ∈ rel d n L, (k * h) ^ m = k' * h ^ m := by
    intro k hk m
    induction m with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨k', hk', e⟩ := ih
      refine ⟨k' * (h ^ m * k * (h ^ m)⁻¹), mul_mem hk' (hN.conj_mem k hk _), ?_⟩
      rw [pow_succ, e, pow_succ]
      group
  by_cases hsh : ∃ k ∈ rel d n L, ∃ x, d x (k * h * x) ≤ L
  · left
    obtain ⟨k, hk, x, hx⟩ := hsh
    obtain ⟨k', hk', e⟩ := hpow k hk n
    have h1 : (k * h) ^ n ∈ rel d n L := Subgroup.subset_closure ⟨_, ⟨x, hx⟩, rfl⟩
    rw [e] at h1
    exact (Subgroup.mul_mem_cancel_left _ hk').1 h1
  push Not at hsh
  -- a lift of almost minimal displacement
  obtain ⟨⟨k, x⟩, hmin⟩ := exists_lt_of_ciInf_lt (show (⨅ p : rel d n L × Γ,
    d p.2 (p.1 * h * p.2)) < (⨅ p : rel d n L × Γ, d p.2 (p.1 * h * p.2)) + 1 by linarith)
  have hmin' : ∀ k' ∈ rel d n L, ∀ y, d x (k * h * x) ≤ d y (k' * (k * h) * y) + 1 := by
    intro k' hk' y
    have := ciInf_le (f := fun p : rel d n L × Γ => d p.2 (p.1 * h * p.2))
      ⟨0, by rintro _ ⟨p, rfl⟩; exact H.hyp.nonneg _ _⟩ (⟨k', hk'⟩ * k, y)
    simp only [Subgroup.coe_mul, ← mul_assoc] at this hmin ⊢
    linarith
  set g := (k : Γ) * h with hg
  have hgx := hsh k k.2 x
  by_cases hcl : ∃ E, IsClass d n L E ∧ g ∈ E
  · left
    obtain ⟨E, hE, hgE⟩ := hcl
    obtain ⟨k', hk', e⟩ := hpow k k.2 n
    have h1 := rotE_le E (hS.pow_mem_rotE hC.toConst hE hgE)
    rw [hg, e] at h1
    exact (Subgroup.mul_mem_cancel_left _ hk').1 h1
  right
  push Not at hcl
  have hax : OnAx d 40 g x := hS.onAx_of_min (by linarith) fun y => by
    simpa using hmin' 1 (one_mem _) y
  -- the segments of the line of `g` are shortest in the quotient
  have hred : ∀ m : ℕ, dc d n L ρ x (g ^ m * x) ≤ dq d n L ρ x (g ^ m * x) := fun m =>
    le_dq fun k' hk' => hS.reduced_le hC (fun E r hE hr hr1 => by
      obtain ⟨p, hp⟩ := hS.ax_nonempty hC.toConst hE
      refine ⟨p, hp, fun y hy y' hy' => ?_⟩
      have h1 := (hS.overlap_min hC hax hgx.le hE (hcl E hE) m hy hy').2 hmin' r hr hr1 p hp
      have h2 := hS.le_rot hC hE hr hr1 p
      linarith) hk'
  -- they have linearly growing coned-off length
  have hgrow : ∀ m : ℕ, (d x (g * x) - 42) * m ≤ d x (g ^ m * x) := fun m => by
    have h1 := H.hyp.grow_linear (H.homog g x) (κ := d x (g * x) - 42) (by linarith) (by
      simp only [zpow_zero, one_mul, zpow_one]
      have := hax.line
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      linarith) m
    simpa only [zpow_zero, one_mul, zpow_natCast] using h1
  have hlow : ∀ m : ℕ, L / 4 * m ≤ dc d n L ρ x (g ^ m * x) := by
    intro m
    set ℓ := d x (g * x) with hℓ
    set z := g ^ m * x with hz
    obtain ⟨s, hs⟩ : ∃ s, s = min 1 (2 * ρ / (ℓ + 8 * Δ)) := ⟨_, rfl⟩
    have hs1 : s ≤ 1 := by rw [hs]; exact min_le_left _ _
    have hs2 : s * (ℓ + 8 * Δ) ≤ 2 * ρ := by
      rw [← le_div_iff₀ (by linarith), hs]; exact min_le_right _ _
    have hs0 : 0 ≤ s := by
      rw [hs]; exact le_min zero_le_one (div_nonneg (by linarith) (by linarith))
    have h1 := le_df (C := {E | IsClass d n L E}) (ρ := ρ) (d := d) (F := fun u => s * pos d x z u)
      (fun u v => by
        have t1 := H.hyp.tri x u v
        have t2 := H.hyp.tri z v u
        have e := H.hyp.symm v u
        have h2 : pos d x z v - pos d x z u ≤ d u v := by unfold pos; linarith
        have h3 := H.hyp.nonneg u v
        nlinarith) (fun E hE u hu v hv => by
        have h2 := (hS.overlap_min hC hax hgx.le hE (hcl E hE) m hu hv).1
        unfold tw at h2
        nlinarith) x z
    have e1 : pos d x z z = d x z := by unfold pos; rw [H.hyp.self]; ring
    have e2 : pos d x z x = 0 := by
      unfold pos; rw [H.hyp.self, H.hyp.symm z x]; ring
    rw [e1, e2, mul_zero, sub_zero] at h1
    refine le_trans ?_ h1
    have h2 := hgrow m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : L / 4 ≤ s * (ℓ - 42) := by
      rw [hs]
      rcases min_cases 1 (2 * ρ / (ℓ + 8 * Δ)) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
      · linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith
    calc L / 4 * m ≤ s * (ℓ - 42) * m := mul_le_mul_of_nonneg_right h3 hm
      _ = s * ((ℓ - 42) * m) := by ring
      _ ≤ s * d x z := mul_le_mul_of_nonneg_left h2 hs0
  -- any other base point
  intro q m
  have hq : ∀ N : ℕ, L / 4 * (m * N) ≤ 2 * dq d n L ρ x q + N * dq d n L ρ q (g ^ m * q) := by
    intro N
    have h1 := (hlow (m * N)).trans (hred (m * N))
    have h2 : dq d n L ρ q ((g ^ m) ^ N * q) ≤ N * dq d n L ρ q (g ^ m * q) := by
      induction N with
      | zero => simp [dq_self H hρ0]
      | succ N ih =>
        have t := dq_tri (n := n) (L := L) H hρ0 q ((g ^ m) ^ N * q) ((g ^ m) ^ (N + 1) * q)
        have e : dq d n L ρ ((g ^ m) ^ N * q) ((g ^ m) ^ (N + 1) * q) =
            dq d n L ρ q (g ^ m * q) := by
          rw [pow_succ, mul_assoc, dq_mul H hρ0]
        have ih' := ih ((hlow (m * N)).trans (hred (m * N)))
        push_cast
        linarith
    have t1 := dq_tri (n := n) (L := L) H hρ0 x q ((g ^ m) ^ N * x)
    have t2 := dq_tri (n := n) (L := L) H hρ0 q ((g ^ m) ^ N * q) ((g ^ m) ^ N * x)
    rw [dq_mul H hρ0, dq_symm H hρ0 q x] at t2
    rw [pow_mul] at h1
    push_cast at h1
    linarith
  obtain ⟨k', hk', e⟩ := hpow k k.2 m
  have hfin : L / 4 * m ≤ dq d n L ρ q (g ^ m * q) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * dq d n L ρ x q / (L / 4 * m - dq d n L ρ q (g ^ m * q)))
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith [hq N]
  rw [hg, e, mul_assoc, dq_rel_right H hρ0 hk'] at hfin
  exact hfin

end Min

end Stage

end MathlibExt.GroupTheory.BoundedBurnside
