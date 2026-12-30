/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Hyperbolic
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Axes of the elements of a group with a hyperbolic left-invariant pseudometric
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ}

-- Left invariance and the four-point condition.
structure LHyp (d : Γ → Γ → ℝ) (δ : ℝ) : Prop where
  hyp : Hyp d δ
  inv : ∀ g x y, d (g * x) (g * y) = d x y

namespace LHyp

variable {δ : ℝ}

theorem homog (H : LHyp d δ) (g p : Γ) : Hyp.Homog d fun i : ℤ => g ^ i * p := fun i j k => by
  have h1 : g ^ (i + k) * p = g ^ k * (g ^ i * p) := by rw [← mul_assoc, ← zpow_add, add_comm]
  have h2 : g ^ (j + k) * p = g ^ k * (g ^ j * p) := by rw [← mul_assoc, ← zpow_add, add_comm]
  simp only [h1, h2, H.inv]

theorem commute_dist (H : LHyp d δ) {g u : Γ} (h : Commute u g) (k : ℤ) (p : Γ) :
    d (g ^ k * p) (u * (g ^ k * p)) = d p (u * p) := by
  rw [← mul_assoc, (h.zpow_right k).eq, mul_assoc, H.inv]

theorem dist_zpow (H : LHyp d δ) (g : Γ) (k : ℤ) (p q : Γ) :
    d (g ^ k * p) (g ^ k * q) = d p q := H.inv _ _ _

theorem torsion_le (H : LHyp d δ) {n : ℕ} (hn : 0 < n) {u : Γ} (hu : u ^ n = 1) (j : ℕ) (p : Γ) :
    d p (u ^ (2 * j) * p) ≤ d p (u ^ j * p) + δ := by
  have h := H.hyp.torsion (H.homog (u ^ j) p) hn (by
    simp only [zpow_zero, one_mul, zpow_natCast]
    rw [← pow_mul, mul_comm, pow_mul, hu, one_pow, one_mul, H.hyp.self])
  simp only [zpow_zero, one_mul, zpow_one] at h
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← pow_mul, mul_comm j 2] at h
  exact h

end LHyp

-- The axis criterion uses just the first two displacements at `p`.
structure OnAx (d : Γ → Γ → ℝ) (s : ℝ) (g p : Γ) : Prop where
  far : s + 5 ≤ d p (g * p)
  line : 2 * d p (g * p) - s ≤ d p (g ^ 2 * p)

namespace OnAx

variable {s : ℝ} {g p : Γ}

theorem commute (H : LHyp d 2) (h : OnAx d s g p) {u : Γ} (hu : Commute u g) :
    OnAx d s g (u * p) := by
  have e : ∀ k : ℕ, d (u * p) (g ^ k * (u * p)) = d p (g ^ k * p) := fun k => by
    rw [← mul_assoc, ← (hu.pow_right k).eq, mul_assoc, H.inv]
  have e1 := e 1
  rw [pow_one] at e1
  exact ⟨by rw [e1]; exact h.far, by rw [e1, e 2]; exact h.line⟩

theorem line_add (H : LHyp d 2) (h : OnAx d s g p) (a b : ℕ) :
    d p (g ^ a * p) + d p (g ^ b * p) ≤ d p (g ^ (a + b) * p) + s + 4 := by
  have h1 := H.hyp.line (H.homog g p) (s := s) (by
    simp only [zpow_zero, one_mul, zpow_one]; linarith [h.far]) (by
    simp only [zpow_zero, one_mul, zpow_one]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact h.line) a b
  simp only [zpow_zero, one_mul, zpow_natCast] at h1
  linarith

theorem grow (H : LHyp d 2) (h : OnAx d s g p) (m : ℕ) : (m : ℝ) ≤ d p (g ^ m * p) := by
  have h1 := H.hyp.grow_linear (H.homog g p) (κ := 1) one_pos (by
    simp only [zpow_zero, one_mul, zpow_one]
    have := h.line
    have := h.far
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    linarith) m
  simp only [zpow_zero, one_mul, zpow_natCast] at h1
  linarith

-- Distance to segments joining opposite orbit points.
theorem mid' (H : LHyp d 2) (g : Γ) (hs : 0 ≤ s) (B R : ℝ) :
    ∃ K₀ : ℕ, ∀ p q : Γ, OnAx d s g p → d p q ≤ B → ∀ K : ℕ, K₀ ≤ K →
      R ≤ d (g ^ (-(K : ℤ)) * q) p ∧ R ≤ d p (g ^ (K : ℤ) * q) ∧
      d (g ^ (-(K : ℤ)) * q) p + d p (g ^ (K : ℤ) * q) ≤
        d (g ^ (-(K : ℤ)) * q) (g ^ (K : ℤ) * q) + (s + 8) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (B + s + 8 + |R|)
  refine ⟨K₀, fun p q h hB K hK => ?_⟩
  have hR := le_abs_self R
  have hR0 := abs_nonneg R
  have hKr : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have h1 := h.grow H K
  have h2 := h.line_add H K K
  have e1 : d (g ^ (-(K : ℤ)) * p) p = d p (g ^ K * p) := by
    have := H.dist_zpow g K (g ^ (-(K : ℤ)) * p) p
    rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_natCast] at this
    exact this.symm
  have e2 : d (g ^ (-(K : ℤ)) * p) (g ^ (K : ℤ) * p) = d p (g ^ (K + K) * p) := by
    have := H.dist_zpow g K (g ^ (-(K : ℤ)) * p) (g ^ (K : ℤ) * p)
    rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      at this
    rw [← this]
    norm_cast
  have e3 : d p (g ^ (K : ℤ) * p) = d p (g ^ K * p) := by rw [zpow_natCast]
  have e4 := H.dist_zpow g (-(K : ℤ)) q p
  have e5 := H.dist_zpow g K q p
  have e6 := H.hyp.symm p q
  have t1 := H.hyp.tri (g ^ (-(K : ℤ)) * p) (g ^ (-(K : ℤ)) * q) p
  have t2 := H.hyp.tri p (g ^ (K : ℤ) * q) (g ^ (K : ℤ) * p)
  have e7 := H.dist_zpow g (-(K : ℤ)) p q
  have m := H.hyp.middle (x := g ^ (-(K : ℤ)) * q) (y := g ^ (K : ℤ) * q)
    (x' := g ^ (-(K : ℤ)) * p) (y' := g ^ (K : ℤ) * p) (v := p) (M := d p q) (e := s + 4)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem mid (H : LHyp d 2) (h : OnAx d s g p) (hs : 0 ≤ s) (q : Γ) (R : ℝ) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → R ≤ d (g ^ (-(K : ℤ)) * q) p ∧ R ≤ d p (g ^ (K : ℤ) * q) ∧
      d (g ^ (-(K : ℤ)) * q) p + d p (g ^ (K : ℤ) * q) ≤
        d (g ^ (-(K : ℤ)) * q) (g ^ (K : ℤ) * q) + (s + 8) := by
  obtain ⟨K₀, hK⟩ := mid' H g hs (d p q) R
  exact ⟨K₀, hK p q h le_rfl⟩

-- Displacement comparison along an axis.
theorem disp_le (H : LHyp d 2) (h : OnAx d s g p) (hs : 0 ≤ s) {u : Γ} (hu : Commute u g)
    (q : Γ) : d p (u * p) ≤ d q (u * q) + (s + 10) := by
  obtain ⟨K, hK⟩ := h.mid H hs q 0
  obtain ⟨-, -, hm⟩ := hK K le_rfl
  have := H.hyp.convex (p := g ^ (-(K : ℤ)) * q) (q := g ^ (K : ℤ) * q) (m := p)
    (p' := u * (g ^ (-(K : ℤ)) * q)) (q' := u * (g ^ (K : ℤ) * q)) (m' := u * p)
    (H.commute_dist hu _ _).le (H.commute_dist hu _ _).le (H.inv _ _ _) (H.inv _ _ _) hm
  linarith

-- For `p` on the axis and `u` commuting with `g`, twice the displacement of `u` at `p` is at most
-- the displacement of `u ^ 2` at `p` plus `3 * s + 44`.
theorem double (H : LHyp d 2) (h : OnAx d s g p) (hs : 0 ≤ s) {u : Γ} (hu : Commute u g) :
    2 * d p (u * p) ≤ d p (u ^ 2 * p) + (3 * s + 44) := by
  obtain ⟨K, hK⟩ := h.mid H hs p (2 * d p (u * p) + 2 * s + 100)
  obtain ⟨h1, h2, hm⟩ := hK K le_rfl
  set x := g ^ (-(K : ℤ)) * p with hx
  set y := g ^ (K : ℤ) * p with hy
  have hn := H.hyp.nonneg p (u * p)
  have cx : d x (u * x) ≤ d p (u * p) := (H.commute_dist hu _ _).le
  have cy : d y (u * y) ≤ d p (u * p) := (H.commute_dist hu _ _).le
  obtain ⟨a1, a2, a3⟩ := H.hyp.shift (v := p) (v' := u * p) cx cy (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) hm (by linarith) (by linarith)
  have t1 := H.hyp.tri x (u * p) p
  have t2 := H.hyp.tri p (u * p) y
  have e1 := H.hyp.symm (u * p) p
  obtain ⟨b1, b2, b3⟩ := H.hyp.shift (v := u * p) (v' := u * (u * p)) (e := s + 12) cx cy
    (H.inv _ _ _) (H.inv _ _ _) (H.inv _ _ _) (by linarith) (by linarith) (by linarith)
  have c := H.hyp.close (e := s + 12) (a := p) (b := u * p) (x := x) (y := y) (by linarith)
    (by linarith)
  rw [pow_two, mul_assoc]
  have t3 := H.hyp.tri x p (u * (u * p))
  have t4 := H.hyp.tri x (u * (u * p)) p
  have e2 := H.hyp.symm (u * (u * p)) p
  rcases abs_cases (d x p - d x (u * p)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at c <;> linarith

-- Axis criterion for large powers of a commuting element.
theorem pow_onAx (H : LHyp d 2) (h : OnAx d 40 g p) {u : Γ} (hu : Commute u g) {τ : ℝ}
    (hτ : 0 < τ) (hst : ∀ m : ℕ, τ * m ≤ d p (u ^ m * p)) (A : ℝ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → OnAx d 164 (u ^ j) p ∧ A ≤ d p (u ^ j * p) := by
  obtain ⟨J, hJ⟩ := exists_nat_gt ((169 + |A|) / τ)
  refine ⟨J, fun j hj => ?_⟩
  have h1 : (J : ℝ) ≤ j := by exact_mod_cast hj
  rw [div_lt_iff₀ hτ] at hJ
  have h2 := hst j
  have h3 : τ * J ≤ τ * j := by nlinarith
  have hA := le_abs_self A
  have hA0 := abs_nonneg A
  have h4 := h.double H (by norm_num) (hu.pow_left j)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end OnAx

-- Finding an axis point from a displacement bound.
theorem exists_onAx (H : LHyp d 2)
    (geo : ∀ (x y : Γ) (t : ℝ), 0 ≤ t → t ≤ d x y → ∃ m, |d x m - t| ≤ 1 ∧
      d x m + d m y ≤ d x y + 1) {h p : Γ} {τ M : ℝ}
    (hst : ∀ m : ℕ, τ * m ≤ d p (h ^ m * p)) (hM : d p (h * p) ≤ M) {I : ℕ}
    (hI : M + 104 * I < 2 ^ I * τ) :
    ∃ (i : ℕ) (p' : Γ), OnAx d 40 (h ^ (2 ^ i)) p' ∧ d p p' ≤ (M + 104 * I) / 2 := by
  have key : ∀ I : ℕ, (∃ i < I, d p (h ^ (2 ^ i) * p) ≤ M + 104 * i ∧
      d p (h ^ (2 ^ i) * p) + 104 < d p (h ^ (2 ^ (i + 1)) * p)) ∨
        d p (h ^ (2 ^ I) * p) ≤ M + 104 * I := by
    intro I
    induction I with
    | zero => right; simpa using hM
    | succ I ih =>
      rcases ih with ⟨i, hi, h1, h2⟩ | ih
      · exact .inl ⟨i, by omega, h1, h2⟩
      · by_cases hc : d p (h ^ (2 ^ I) * p) + 104 < d p (h ^ (2 ^ (I + 1)) * p)
        · exact .inl ⟨I, by omega, ih, hc⟩
        · right
          push_cast
          linarith
  obtain ⟨i, hi, h1, h2⟩ := (key I).resolve_right (by
    have := hst (2 ^ I)
    push_cast at this
    linarith)
  set g := h ^ (2 ^ i) with hg
  have hg2 : h ^ (2 ^ (i + 1)) = g ^ 2 := by rw [hg, ← pow_mul, pow_succ]
  rw [hg2] at h2
  have hiI : (i : ℝ) ≤ I := by exact_mod_cast hi.le
  have e1 : d (g * p) (g ^ 2 * p) = d p (g * p) := by rw [pow_two, mul_assoc, H.inv]
  have t1 := H.hyp.tri p (g * p) (g ^ 2 * p)
  obtain ⟨p', hp1, hp2⟩ := geo p (g * p) ((2 * d p (g * p) - d p (g ^ 2 * p)) / 2) (by linarith)
    (by linarith [H.hyp.nonneg p (g ^ 2 * p)])
  rw [abs_le] at hp1
  have e2 : d (g * p) (g * p') = d p p' := H.inv _ _ _
  have e3 : d (g * p') (g ^ 2 * p) = d p' (g * p) := by rw [pow_two, mul_assoc, H.inv]
  have e4 : d (g ^ 2 * p') (g ^ 2 * p) = d p' p := H.inv _ _ _
  have e5 := H.hyp.symm p' p
  have t2 := H.hyp.tri p p' (g ^ 2 * p)
  have t3 := H.hyp.tri p' (g * p') (g ^ 2 * p)
  have t4 := H.hyp.tri p' (g ^ 2 * p') (g ^ 2 * p)
  have e6 := H.hyp.symm (g * p') (g * p)
  refine ⟨i, p', ⟨by linarith, ?_⟩, by linarith⟩
  rcases H.hyp.four p (g * p) (g * p') (g ^ 2 * p) with a | a <;>
    rcases H.hyp.four p' p (g * p') (g * p) with b | b <;> linarith

-- Discrete intermediate value estimate.
theorem exists_near {f : ℕ → ℝ} {N : ℕ} {M t : ℝ} (hM : 0 ≤ M) (hf : ∀ i < N, |f (i + 1) - f i| ≤ M)
    (h0 : f 0 ≤ t) (hN : t ≤ f N) : ∃ i ≤ N, |f i - t| ≤ M / 2 := by
  induction N with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [le_antisymm h0 hN, sub_self, abs_zero]
    linarith
  | succ N ih =>
    by_cases h : t ≤ f N
    · obtain ⟨i, hi, h1⟩ := ih (fun i hi => hf i (by omega)) h
      exact ⟨i, by omega, h1⟩
    · push Not at h
      have h1 := hf N (by omega)
      rw [abs_le] at h1
      by_cases h2 : f (N + 1) - t ≤ M / 2
      · exact ⟨N + 1, le_rfl, abs_le.2 ⟨by linarith, h2⟩⟩
      · exact ⟨N, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩

namespace OnAx

variable {s : ℝ} {g p q : Γ}

-- Approximating points on the axis by a cyclic orbit.
theorem euclid (H : LHyp d 2) (hs : 0 ≤ s) (hp : OnAx d s g p) (hq : OnAx d s g q) {h : Γ}
    (hh : Commute h g) {τ : ℝ} (hτ : 0 < τ) (hst : ∀ m : ℕ, τ * m ≤ d p (h ^ m * p)) :
    ∃ i : ℤ, d (h ^ i * p) q ≤ d p (h * p) / 2 + (s + 10) := by
  have hn := H.hyp.nonneg p (h * p)
  obtain ⟨I, hI⟩ := exists_nat_gt ((d p q + 2 * s + 50) / τ)
  rw [div_lt_iff₀ hτ] at hI
  have hpq := H.hyp.nonneg p q
  -- all the points `h ^ i * p` with `|i| ≤ I` are at bounded distance from `p`
  have hstep : ∀ i : ℤ, d (h ^ i * p) (h ^ (i + 1) * p) = d p (h * p) := fun i => by
    rw [zpow_add, mul_assoc, H.dist_zpow, zpow_one]
  have hbd : ∀ i : ℕ, d p (h ^ i * p) ≤ i * d p (h * p) := by
    intro i
    induction i with
    | zero => simp [H.hyp.self]
    | succ i ih =>
      have t := H.hyp.tri p (h ^ i * p) (h ^ (i + 1) * p)
      have e := hstep i
      rw [zpow_natCast, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast] at e
      push_cast
      linarith
  have hbd' : ∀ i : ℕ, d (h ^ (-(i : ℤ)) * p) p = d p (h ^ i * p) := fun i => by
    have := H.dist_zpow h i (h ^ (-(i : ℤ)) * p) p
    rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_natCast] at this
    exact this.symm
  obtain ⟨K, hK⟩ := mid' H g hs (max (I * d p (h * p)) (d q p)) 0
  set x := g ^ (-(K : ℤ)) * p with hx
  set y := g ^ (K : ℤ) * p with hy
  have hline : ∀ i : ℤ, i.natAbs ≤ I → d x (h ^ i * p) + d (h ^ i * p) y ≤ d x y + (s + 8) := by
    intro i hi
    refine (hK _ p (hp.commute H (hh.zpow_left i)) ?_ K le_rfl).2.2
    refine le_trans ?_ (le_max_left _ _)
    have h1 : (i.natAbs : ℝ) * d p (h * p) ≤ I * d p (h * p) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hn
    rcases Int.natAbs_eq i with e | e
    · rw [e, zpow_natCast, H.hyp.symm]
      exact (hbd _).trans h1
    · rw [e, hbd']
      exact (hbd _).trans h1
  have hlq := (hK q p hq (le_max_right _ _) K le_rfl).2.2
  have hlp := hline 0 (by simp)
  rw [zpow_zero, one_mul] at hlp
  -- the position function of the points `h ^ i * p`
  have hinc : ∀ i : ℤ, |d x (h ^ (i + 1) * p) - d x (h ^ i * p)| ≤ d p (h * p) := fun i => by
    have t1 := H.hyp.tri x (h ^ i * p) (h ^ (i + 1) * p)
    have t2 := H.hyp.tri x (h ^ (i + 1) * p) (h ^ i * p)
    have e1 := hstep i
    have e2 := H.hyp.symm (h ^ (i + 1) * p) (h ^ i * p)
    rw [abs_le]
    constructor <;> linarith
  have hI1 := hst I
  have hI2 := hst (I + I)
  have hfar := hline I (by simp)
  have hfar' := hline (-(I : ℤ)) (by simp)
  have c1 := H.hyp.close hlp hfar
  have c2 := H.hyp.close hlp hfar'
  have c3 := H.hyp.close hfar' hfar
  have e1 : d p (h ^ (I : ℤ) * p) = d p (h ^ I * p) := by rw [zpow_natCast]
  have e2 : d p (h ^ (-(I : ℤ)) * p) = d p (h ^ I * p) := by rw [H.hyp.symm, hbd']
  have e3 : d (h ^ (-(I : ℤ)) * p) (h ^ (I : ℤ) * p) = d p (h ^ (I + I) * p) := by
    have := H.dist_zpow h I (h ^ (-(I : ℤ)) * p) (h ^ (I : ℤ) * p)
    rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      at this
    rw [← this]
    norm_cast
  rw [e1] at c1
  rw [e2] at c2
  rw [e3] at c3
  have t1 := H.hyp.tri x p (h ^ (I : ℤ) * p)
  have t2 := H.hyp.tri x p (h ^ (-(I : ℤ)) * p)
  have t3 := H.hyp.tri x (h ^ (I : ℤ) * p) p
  have t4 := H.hyp.tri x (h ^ (-(I : ℤ)) * p) p
  have t5 := H.hyp.tri x p q
  have t6 := H.hyp.tri x q p
  rw [H.hyp.symm (h ^ (I : ℤ) * p) p, e1] at t3
  rw [H.hyp.symm (h ^ (-(I : ℤ)) * p) p, e2] at t4
  rw [e1] at t1
  rw [e2] at t2
  have e4 := H.hyp.symm q p
  push_cast at hI2
  have hfin : ∀ i : ℤ, i.natAbs ≤ I → |d x (h ^ i * p) - d x q| ≤ d p (h * p) / 2 →
      d (h ^ i * p) q ≤ d p (h * p) / 2 + (s + 10) := fun i hi hd => by
    have := H.hyp.close (hline i hi) hlq
    linarith
  rcases le_total (d x p) (d x (h ^ (I : ℤ) * p)) with hc | hc
  · -- positions increase
    have hneg : d x (h ^ (-(I : ℤ)) * p) ≤ d x q := by
      by_contra hcon
      push Not at hcon
      rcases abs_cases (d x p - d x (h ^ (I : ℤ) * p)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases abs_cases (d x p - d x (h ^ (-(I : ℤ)) * p)) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rcases abs_cases (d x (h ^ (-(I : ℤ)) * p) - d x (h ^ (I : ℤ) * p)) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rw [a] at c1 <;> rw [b] at c2 <;> rw [c] at c3 <;> linarith
    have hpos : d x q ≤ d x (h ^ (I : ℤ) * p) := by
      rcases abs_cases (d x p - d x (h ^ (I : ℤ) * p)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rw [a] at c1 <;> linarith
    obtain ⟨i, hi, hi2⟩ := exists_near (f := fun i : ℕ => d x (h ^ ((i : ℤ) - I) * p)) (N := 2 * I)
      (t := d x q) hn (fun i _ => by
        have := hinc ((i : ℤ) - I)
        rw [show ((i : ℤ) - I + 1) = ((i + 1 : ℕ) : ℤ) - I by push_cast; ring] at this
        exact this) (by simpa using hneg) (by
        rw [show (((2 * I : ℕ) : ℤ) - I) = I by push_cast; ring]
        exact hpos)
    exact ⟨_, hfin _ (by omega) hi2⟩
  · -- positions decrease
    have hneg : d x q ≤ d x (h ^ (-(I : ℤ)) * p) := by
      by_contra hcon
      push Not at hcon
      rcases abs_cases (d x p - d x (h ^ (I : ℤ) * p)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases abs_cases (d x p - d x (h ^ (-(I : ℤ)) * p)) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rcases abs_cases (d x (h ^ (-(I : ℤ)) * p) - d x (h ^ (I : ℤ) * p)) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
      rw [a] at c1 <;> rw [b] at c2 <;> rw [c] at c3 <;> linarith
    have hpos : d x (h ^ (I : ℤ) * p) ≤ d x q := by
      rcases abs_cases (d x p - d x (h ^ (I : ℤ) * p)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rw [a] at c1 <;> linarith
    obtain ⟨i, hi, hi2⟩ := exists_near (f := fun i : ℕ => d x (h ^ ((I : ℤ) - i) * p)) (N := 2 * I)
      (t := d x q) hn (fun i _ => by
        have := hinc ((I : ℤ) - (i + 1 : ℕ))
        rw [show ((I : ℤ) - (i + 1 : ℕ) + 1) = (I : ℤ) - i by push_cast; ring, abs_sub_comm] at this
        exact this) (by simpa using hpos) (by
        rw [show ((I : ℤ) - (2 * I : ℕ)) = -I by push_cast; ring]
        exact hneg)
    exact ⟨_, hfin _ (by omega) hi2⟩

-- Quasiconvexity estimate for axis points.
theorem quasiconvex (H : LHyp d 2)
    (geo : ∀ (x y : Γ) (t : ℝ), 0 ≤ t → t ≤ d x y → ∃ m, |d x m - t| ≤ 1 ∧
      d x m + d m y ≤ d x y + 1) (hs : 0 ≤ s) (hp : OnAx d s g p) (hq : OnAx d s g q) {m : Γ}
    {e : ℝ} (he : 0 ≤ e) (hm : d p m + d m q ≤ d p q + e) :
    ∃ (j : ℕ) (m' : Γ), OnAx d 40 (g ^ j) m' ∧ d m m' ≤ 2 * s + 21 + e := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * s + 200)
  set u := g ^ N with hu
  have hug : Commute u g := (Commute.refl g).pow_left N
  have hM := hp.grow H N
  have hpq := H.hyp.nonneg p q
  obtain ⟨K, hK⟩ := mid' H g hs (d q p) (d p q + 4 * e + 2 * d p (u * p) + 4 * s + 200)
  obtain ⟨p1, p2, p3⟩ := hK p p hp (by rw [H.hyp.self]; exact H.hyp.nonneg _ _) K le_rfl
  obtain ⟨q1, q2, q3⟩ := hK q p hq le_rfl K le_rfl
  set x := g ^ (-(K : ℤ)) * p with hx
  set y := g ^ (K : ℤ) * p with hy
  have cx : d x (u * x) ≤ d p (u * p) := (H.commute_dist hug _ _).le
  have cy : d y (u * y) ≤ d p (u * p) := (H.commute_dist hug _ _).le
  have c := H.hyp.close p3 q3
  have t1 := H.hyp.tri x p m
  have t2 := H.hyp.tri m q y
  have t3 := H.hyp.tri x q m
  have t4 := H.hyp.tri m p y
  have e1 := H.hyp.symm m q
  have e2 := H.hyp.symm m p
  have hmx : d x m + d m y ≤ d x y + (2 * s + 18 + e) := by
    rcases abs_cases (d x p - d x q) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at c <;> linarith
  have t5 := H.hyp.tri x m p
  have t6 := H.hyp.tri p m y
  have n1 := H.hyp.nonneg m q
  have n2 := H.hyp.nonneg p (u * p)
  -- a point of a coarse geodesic
  have hgeo : ∃ m', |d x m' - d x m| ≤ 1 + (2 * s + 18 + e) ∧ d x m' + d m' y ≤ d x y + 1 ∧
      d m m' ≤ 2 * s + 21 + e := by
    rcases le_total (d x m) (d x y) with hc | hc
    · obtain ⟨m', h1, h2⟩ := geo x y (d x m) (H.hyp.nonneg _ _) hc
      have h3 := H.hyp.close hmx (h2.trans (by linarith) : _ ≤ d x y + (2 * s + 18 + e))
      rw [abs_sub_comm] at h3
      exact ⟨m', by linarith, h2, by linarith⟩
    · exfalso
      linarith [H.hyp.nonneg m y]
  obtain ⟨m', h1, h2, h3⟩ := hgeo
  have hx' := abs_le.1 h1
  have t7 := H.hyp.tri m m' y
  have t8 := H.hyp.tri x m' m
  have e3 := H.hyp.symm m m'
  obtain ⟨a1, a2, a3⟩ := H.hyp.shift (v := m') (v' := u * m') cx cy (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) h2 (by linarith) (by linarith)
  obtain ⟨b1, b2, b3⟩ := H.hyp.shift (v := p) (v' := u * p) cx cy (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) p3 (by linarith) (by linarith)
  have c1 := H.hyp.close (e := s + 12) (a := p) (b := u * p) (x := x) (y := y) (by linarith)
    (by linarith)
  have c2 := H.hyp.close (e := 5) (a := m') (b := u * m') (x := x) (y := y) (by linarith)
    (by linarith)
  have hσ : |d x (u * y) - d x y| ≤ d p (u * p) := by
    have r1 := H.hyp.tri x y (u * y)
    have r2 := H.hyp.tri x (u * y) y
    have r3 := H.hyp.symm (u * y) y
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at hσ
  have t9 := H.hyp.tri x (u * m') y
  obtain ⟨f1, f2, f3⟩ := H.hyp.shift (v := u * m') (v' := u * (u * m')) (e := 5) cx cy (H.inv _ _ _)
    (H.inv _ _ _) (H.inv _ _ _) (by linarith) (by linarith) (by linarith)
  have r1 := H.hyp.tri x m' (u * (u * m'))
  have r2 := H.hyp.tri x (u * (u * m')) m'
  have r3 := H.hyp.symm (u * (u * m')) m'
  have r4 := H.hyp.tri x m' (u * m')
  have r5 := H.hyp.tri x (u * m') m'
  have r6 := H.hyp.symm (u * m') m'
  refine ⟨N, m', ⟨?_, ?_⟩, h3⟩
  · rcases abs_cases (d x p - d x (u * p)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at c1 <;> linarith
  · rw [pow_two, mul_assoc]
    rcases abs_cases (d x m' - d x (u * m')) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at c2 <;> linarith

end OnAx

end MathlibExt.GroupTheory.BoundedBurnside
