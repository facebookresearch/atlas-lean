/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # The two orbits of corners of a periodic track -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ L : ℝ} {x y z : X} {f a b : G}

/-- The union of the two corner orbits. -/
@[expose] public def corners (f : G) (x y : X) : Set X :=
  {z | ∃ i : ℤ, z = f ^ i • x ∨ z = f ^ i • y}

omit [IsIsometricSMul G X] [PseudoMetricSpace X] in
private theorem corners_left : x ∈ corners f x y := ⟨0, Or.inl (by simp)⟩

omit [IsIsometricSMul G X] [PseudoMetricSpace X] in
private theorem corners_right : y ∈ corners f x y := ⟨0, Or.inr (by simp)⟩

omit [IsIsometricSMul G X] [PseudoMetricSpace X] in
private theorem rotate_mem {z : X} (i : ℤ) (hz : z ∈ corners f x y) :
    f ^ i • z ∈ corners f x y := by
  obtain ⟨j, rfl | rfl⟩ := hz
  · exact ⟨i+j, Or.inl (by rw [zpow_add, mul_smul])⟩
  · exact ⟨i+j, Or.inr (by rw [zpow_add, mul_smul])⟩

omit [IsIsometricSMul G X] [PseudoMetricSpace X] in
private theorem next_mem (hz : z ∈ corners f x y) : f • z ∈ corners f x y := by
  simpa only [zpow_one] using rotate_mem 1 hz

omit [IsIsometricSMul G X] [PseudoMetricSpace X] in
private theorem prev_mem (hz : z ∈ corners f x y) : f⁻¹ • z ∈ corners f x y := by
  simpa only [zpow_neg, zpow_one] using rotate_mem (-1) hz

private theorem rotate_stroke (p : Stroke G L x y) (g : G) : Stroke G L (g • x) (g • y) := by
  obtain ⟨r, hn, h₁, h₂⟩ := p
  refine ⟨g * r * g⁻¹, ?_, by rwa [mv_conj], by rwa [mv_conj]⟩
  intro hh
  apply hn
  simpa [mul_assoc] using congrArg (fun z => g⁻¹ * (z * g)) hh

private theorem rotate_move (f : G) (i : ℤ) (z : X) : mv f (f ^ i • z) = mv f z := by
  unfold mv
  rw [← mul_smul, ((Commute.refl f).zpow_right i).eq, mul_smul, dist_smul]

private theorem lower_all (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 8 * δ < shift X f) (x : X) (i : ℤ) (hi : i ≠ 0) : shift X f ≤ mv (f ^ i) x := by
  have H (n : ℕ) (hn : n ≠ 0) : shift X f ≤ mv (f ^ n) x := by
    cases n with
    | zero => contradiction
    | succ n =>
      have h₀ : 0 ≤ (n : ℝ) * (shift X f - 6 * δ) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith [orbit_lower v h hd f hf x n, shift_le f x]
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact H n (fun e => hi (by rw [e]; rfl))
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, mv_inv, ← Nat.cast_succ, zpow_natCast]
    exact H (n + 1) (by omega)

private theorem same_separation (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 8 * δ < shift X f) {i j : ℤ} (hne : f ^ i • x ≠ f ^ j • x) :
    shift X f ≤ dist (f ^ i • x) (f ^ j • x) := by
  have hij : j - i ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at hne
    contradiction
  have ht := lower_all v h hd hf x (j-i) hij
  unfold mv at ht
  rw [← dist_smul (f ^ i) x (f ^ (j-i) • x), ← mul_smul, ← zpow_add,
    show i+(j-i)=j by omega] at ht
  exact ht

private theorem cross_separation (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 8 * δ < shift X f) (hl : δ ≤ L) (hs : 2 * dist x y - 8 * L ≤ shift X f)
    (i j : ℤ) : dist x y - 20 * L ≤ dist (f ^ i • x) (f ^ j • y) := by
  by_cases he : i = j
  · subst j; rw [dist_smul]; linarith
  have hne : f ^ i • x ≠ f ^ j • x := by
    intro e
    have ht := lower_all v h hd hf x (j-i) (by omega)
    unfold mv at ht
    rw [← dist_smul (f ^ i) x (f ^ (j-i) • x), ← mul_smul, ← zpow_add,
      show i+(j-i)=j by omega, e, dist_self] at ht
    linarith
  have ht := dist_triangle (f ^ i • x) (f ^ j • y) (f ^ j • x)
  rw [dist_smul, dist_comm y x] at ht
  linarith [same_separation v h hd hf hne]

private theorem spaced (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    (hf : 8 * δ < shift X f) (hl : δ ≤ L) (hs : 2 * dist x y - 8 * L ≤ shift X f)
    (p q : X) (hp : p ∈ corners f x y) (hq : q ∈ corners f x y) (hne : p ≠ q) :
    dist x y - 20 * L ≤ dist p q := by
  obtain ⟨i, rfl | rfl⟩ := hp <;> obtain ⟨j, rfl | rfl⟩ := hq
  · linarith [same_separation v h hd hf hne]
  · exact cross_separation v h hd hf hl hs i j
  · rw [dist_comm (f ^ i • y)]; exact cross_separation v h hd hf hl hs j i
  · linarith [same_separation v h hd hf hne]

private def AtVertex (G : Type*) [Group G] [MulAction G X] (S : Set X) (s L : ℝ) (a : X) :=
  ∃ (p q : X) (r r' : G), p ∈ S ∧ q ∈ S ∧ s ≤ dist a p ∧ s ≤ dist a q ∧
    ¬ Commute r r' ∧ mv r a ≤ L ∧ mv r p ≤ L ∧ mv r' a ≤ L ∧ mv r' q ≤ L

private theorem rotate_vertex {s : ℝ} (i : ℤ) (hz : AtVertex G (corners f x y) s L z) :
    AtVertex G (corners f x y) s L (f ^ i • z) := by
  obtain ⟨u, w, r, t, hu, hw, du, dw, hn, h₁, h₂, h₃, h₄⟩ := hz
  let g := f ^ i
  refine ⟨g • u, g • w, g * r * g⁻¹, g * t * g⁻¹, rotate_mem i hu, rotate_mem i hw,
    by rwa [dist_smul], by rwa [dist_smul], ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    apply hn
    change r * t = t * r
    have H := congrArg (fun z => g⁻¹ * (z * g)) e.eq
    simpa [mul_assoc] using H
  all_goals rwa [mv_conj]

private def AtSplit (f : G) (S : Set X) (t L : ℝ) (a : X) :=
  ∃ b : X, b ∈ S ∧ dist a b ≤ t ∧ dist b (f • a) ≤ t ∧
    dist a b + dist b (f • a) ≤ dist a (f • a) + L ∧ Stroke G L a b ∧ Stroke G L b (f • a)

private theorem rotate_split {t : ℝ} (i : ℤ) (hz : AtSplit f (corners f x y) t L z) :
    AtSplit f (corners f x y) t L (f ^ i • z) := by
  obtain ⟨b, hb, h₁, h₂, h₃, hs, ht⟩ := hz
  have e : f • (f ^ i • z) = f ^ i • (f • z) := by
    rw [← mul_smul, ((Commute.refl f).zpow_right i).eq, mul_smul]
  unfold AtSplit
  rw [e]
  refine ⟨f ^ i • b, rotate_mem i hb, by rwa [dist_smul], by rwa [dist_smul], ?_,
    rotate_stroke hs _, rotate_stroke ht _⟩
  rwa [dist_smul, dist_smul, dist_smul]

/-- Construction of a track from both cyclic readings of two runs under the stated
hyperbolicity, length and scale hypotheses. -/
public theorem track_of_pair (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (hl : δ ≤ L) (h₁ : TwoRuns a b x L) (h₂ : TwoRuns b a x L)
    (hs : 10 ^ 9 * L < mv a x) (ht : mv a x ≤ mv b x) :
    Track (a * b) L (mv a x) (mv b x) (corners (a * b) x (a • x)) := by
  let f := a * b
  let y := a • x
  let S := corners f x y
  have hx : x ∈ S := corners_left
  have hy : y ∈ S := corners_right
  have hn : f • x ∈ S := next_mem hx
  have e : dist x y = mv a x := rfl
  have e' : dist y (f • x) = mv b x := by unfold f y; rw [mul_smul, dist_smul]; rfl
  have ej : dist (f • x) (f • y) = mv a x := by rw [dist_smul]; exact e
  have ek : dist y (f • y) = mv (b*a) x := by
    unfold f y
    rw [mul_smul a b, dist_smul, ← mul_smul]; rfl
  have he : dist x (f⁻¹ • y) = mv b x := by
    rw [← dist_smul f x, smul_inv_smul, dist_comm]; exact e'
  obtain ⟨r, s, hrs, hr, hr', hs₁, hs₂⟩ := h₁.labels
  have hr₀ : r ≠ 1 := by intro H; exact hrs (H.symm ▸ Commute.one_left s)
  have hs₀ : s ≠ 1 := by intro H; exact hrs (H.symm ▸ Commute.one_right r)
  have pa : Stroke G L x y := ⟨r, hr₀, hr, hr'⟩
  have pb : Stroke G L y (f • x) := ⟨s, hs₀, hs₁, hs₂⟩
  have av : AtVertex G S (mv a x) L y :=
    ⟨x, f • x, r, s, hx, hn, by rw [dist_comm, e], e'.symm ▸ ht, hrs, hr', hr, hs₁, hs₂⟩
  have bv : AtVertex G S (mv a x) L x := by
    obtain ⟨u, w, huw, hu, hu', hw, hw'⟩ := h₂.labels
    refine ⟨f⁻¹ • y, y, b⁻¹ * u * (b⁻¹)⁻¹, b⁻¹ * w * (b⁻¹)⁻¹, prev_mem hy, hy,
      by rwa [he], e.ge, ?_, ?_, ?_, ?_, ?_⟩
    · intro hh
      have H := congrArg (fun z => b * (z * b⁻¹)) hh.eq
      apply huw
      change u * w = w * u
      simpa [mul_assoc] using H
    · simpa using (mv_conj u b⁻¹ (b • x)).le.trans hu'
    · have H : f⁻¹ • y = b⁻¹ • x := by unfold f y; rw [mul_inv_rev, mul_smul, inv_smul_smul]
      rw [H, mv_conj]; exact hu
    · simpa using (mv_conj w b⁻¹ (b • x)).le.trans hw
    · have H := (mv_conj w b⁻¹ ((b*a) • x)).le.trans hw'
      rw [mul_smul b a, inv_smul_smul] at H
      exact H
  have p₁ : AtSplit f S (mv b x) L x := by
    refine ⟨y, hy, by rwa [e], e'.le, ?_, pa, pb⟩
    rw [e, e']; change _ ≤ mv (a * b) x + _
    have H := h₁.ab; unfold Seam at H; linarith
  have p₂ : AtSplit f S (mv b x) L y := by
    refine ⟨f • x, hn, e'.le, by rwa [ej], ?_, pb, rotate_stroke pa f⟩
    rw [e', ej, ek]
    have H := h₂.ab; unfold Seam at H; linarith
  obtain ⟨hℓ, ha⟩ := h₁.straight h hd hl
  have hb := (h₂.straight h hd hl).2
  rw [shift_comm X b] at hb
  refine ⟨hs, ht, hℓ, ?_, ?_, ⟨x, y, hx, hy, hn, e, e', pa, pb⟩,
    fun _ hu => next_mem hu, fun _ hu => prev_mem hu, ?_, ?_⟩
  · rintro _ ⟨i, rfl | rfl⟩ <;> rw [rotate_move]
    · exact ha
    · exact ek.le.trans hb
  · rintro _ ⟨i, rfl | rfl⟩
    · exact rotate_vertex i bv
    · exact rotate_vertex i av
  · rintro _ ⟨i, rfl | rfl⟩
    · exact rotate_split i p₁
    · exact rotate_split i p₂
  · apply spaced v h hd (by linarith) hl
    change 2 * mv a x - 8 * L ≤ _
    linarith

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
