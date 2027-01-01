/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Movement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # Small movers near the middle of a power -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ A : ℝ}

/-- Quantitative joint stabiliser condition on a group action. -/
@[expose] public def Movers (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X]
    (A : ℝ) : Prop :=
  ∀ (g h : G) (x y : X) (u : ℝ), A + 100 * u < dist x y →
    mv g x ≤ u → mv g y ≤ u → mv h x ≤ u → mv h y ≤ u → Commute g h

/-- Commutation with a conjugate implies commutation with the conjugator. -/
@[expose] public def ConjRigid (G : Type*) [Group G] : Prop :=
  ∀ g h : G, Commute g (h * g * h⁻¹) → Commute g h

/-- Power displacement estimate for positive exponents and shift greater than `8 * δ` on a
δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem lower_power (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    {n : ℕ} (hn : 1 ≤ n) (g : G) (hg : 8 * δ < shift X g) (x : X) :
    mv g x + n * shift X g - shift X g - 6 * n * δ ≤ mv (g ^ n) x := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ]
    linarith [orbit_lower v h hd g hg x n]

private theorem lower_cross (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    {n : ℕ} (hn : 1 ≤ n) (g : G) (hg : 8 * δ < shift X g) (x : X) :
    dist (g ^ n • x) (g • x) ≤ mv (g ^ n) x := by
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ', mul_smul, dist_smul, dist_comm, ← pow_succ']
    change mv (g ^ n) x ≤ _
    obtain ⟨z, _, hm⟩ := midpoint_move v h g x
    have hj : mv g x + (shift X g - 6 * δ) + 2 * δ ≤ mv (g ^ 2) x := by
      rcases max_choice (1 : ℝ) (mv (g ^ 2) x - mv g x) with e | e <;>
        rw [e] at hm <;> linarith [shift_le g z]
    have ha : 0 < shift X g - 6 * δ := by linarith
    linarith [orbit_growth h g x ha hj n]

private theorem band_move (v : VertexMetric X) (h : IsDeltaHyperbolic X δ) (hd : 1 ≤ δ)
    {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : 8 * δ < shift X g)
    {x y z : X} (hz : dist x z + dist z y = dist x y) {e : ℝ}
    (he : dist (g ^ n • x) y ≤ e)
    (h₁ : dist x z - dist z y ≤ n * shift X g)
    (h₂ : dist z y - dist x z ≤ n * shift X g) :
    mv g z ≤ shift X g + 12 * n * δ + 3 * e + 4 * δ := by
  have h₀ := dist_nonneg.trans he
  have hδn : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) h.nonneg
  have hxy : mv (g ^ n) x ≤ dist x y + e := by
    unfold mv
    linarith [dist_triangle x y (g ^ n • x), dist_comm y (g ^ n • x)]
  have H := lower_power v h hd hn g hg x
  refine mv_on_interval h hz ?_ ?_ ?_ ?_
  · linarith
  · have h₃ : mv g (g ^ n • x) = mv g x := by
      unfold mv
      rw [← mul_smul, ← pow_succ', pow_succ, mul_smul, dist_smul]
    linarith [mv_other g y (g ^ n • x), dist_comm y (g ^ n • x)]
  · have h₃ := dist_triangle x (g • (g ^ n • x)) (g • y)
    rw [dist_smul, ← mul_smul, ← pow_succ'] at h₃
    change dist x (g • y) ≤ mv (g ^ (n+1)) x + _ at h₃
    linarith [orbit_upper v h hd g x n]
  · linarith [lower_cross v h hd hn g hg x, dist_triangle y (g ^ n • x) (g • x),
      dist_comm y (g ^ n • x), shift_le g x]

/-- A cut in a vertex interval whose difference of lengths lies in `[t - 2, t]` for `t`
between zero and the interval length. -/
public theorem cut_diff (v : VertexMetric X) (x y : X) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ dist x y) :
    ∃ z : X, dist x z + dist z y = dist x y ∧
      t - 2 ≤ dist x z - dist z y ∧ dist x z - dist z y ≤ t := by
  let n := ⌊(dist x y + t) / 2⌋₊
  have hn : (n : ℝ) ≤ (dist x y + t) / 2 := Nat.floor_le (by linarith)
  have hn' : (dist x y + t) / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨z, hx, hz⟩ := v.cut x y n (by linarith)
  exact ⟨z, hz, by linarith, by linarith⟩

private theorem reflected (h : IsDeltaHyperbolic X δ) {x z : X} {f : G}
    (hh : shift X f + 2 * δ ≤ dist z (f • x) - dist x z) :
    dist x (f • z) ≤ dist z (f • x) + 2 * δ := by
  have H := cross_le h x (f • x) (f • z) (f • (f • x))
  rw [dist_smul, dist_smul, dist_smul, ← mul_smul, ← sq] at H
  have hj := jump_le_shift h f x
  unfold mv at hj
  rcases max_choice (dist x (f • x) + dist z (f • x))
      (dist x (f ^ 2 • x) + dist x z) with e | e <;> rw [e] at H <;> linarith

private def Band (g : G) (x y : X) (r u : ℝ) : Prop :=
  ∀ z : X, dist x z + dist z y = dist x y → dist z y - dist x z ≤ r →
    dist x z - dist z y ≤ r → mv g z ≤ u

omit [IsIsometricSMul G X] in
private theorem common_band (v : VertexMetric X) (ac : Movers G X A)
    {g f : G} {x y : X} {T : ℝ} (hT : 100000 ≤ T) (ha : 10000 * A ≤ T)
    (hl : T / 2 ≤ dist x y) (hg : Band g x y T (T / 10000))
    (hf : Band f x y (T / 10) (T / 10000)) : Commute g f := by
  obtain ⟨z, hz, hz₁, hz₂⟩ := cut_diff v x y (t := T / 10) (by linarith) (by linarith)
  obtain ⟨w, hw, hw₁, hw₂⟩ := cut_diff v x y (t := 0) le_rfl (by linarith)
  exact ac g f z w (T / 10000) (by linarith [dist_triangle x w z, dist_comm z w])
    (hg z hz (by linarith) (by linarith)) (hg w hw (by linarith) (by linarith))
    (hf z hz (by linarith) hz₂) (hf w hw (by linarith) (by linarith))

private theorem reflection_move (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    {g f : G} {x z : X} {T : ℝ} (ht : 1000000 * δ ≤ T)
    (hg : Band g x (f • x) T (T / 10000)) (hf : shift X f ≤ T / 10)
    (hz : dist x z + dist z (f • x) = dist x (f • x))
    (hz₁ : T / 6 ≤ dist z (f • x) - dist x z) (hz₂ : dist z (f • x) - dist x z ≤ T) :
    mv (f⁻¹ * g * (f⁻¹)⁻¹) z ≤ T / 5000 := by
  obtain ⟨n, hn⟩ := v.integer z (f • x)
  obtain ⟨w, hw, hw'⟩ := v.cut x (f • x) n (by linarith [dist_nonneg (x := x) (y := z)])
  have hm := hg _ hw' (by linarith [h.nonneg]) (by linarith)
  have hfz := reflected h (f := f) (x := x) (z := z) (by linarith [h.nonneg])
  have H := cross_le h x (f • z) (f • x) w
  rw [dist_smul, dist_comm (f • x) w] at H
  have hwz : dist (f • z) w ≤ 4 * δ := by
    exact le_of_add_le_add_left (a := dist x (f • x)) (H.trans (by
      have : max (dist x (f • z) + dist w (f • x)) (dist x w + dist z x) ≤
          dist x (f • x) + 2 * δ := by
        rw [dist_comm z x]
        exact max_le (by linarith) (by linarith [h.nonneg])
      linarith))
  have H₁ := mv_conj g f⁻¹ (f • z)
  rw [inv_smul_smul] at H₁
  rw [H₁]
  linarith [mv_other g (f • z) w]

private theorem reflected_band (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) {g f : G} {x : X} {T : ℝ}
    (hd : 1 ≤ δ) (ht : 1000000 * δ ≤ T) (ha : 10000 * A ≤ T) (hl : T / 2 ≤ dist x (f • x))
    (hg : Band g x (f • x) T (T / 10000)) (hf : shift X f ≤ T / 10) : Commute g f := by
  obtain ⟨z, hz, hz₁, hz₂⟩ := cut_diff v (f • x) x (t := T / 5) (by linarith)
    (by rw [dist_comm]; linarith)
  obtain ⟨w, hw, hw₁, hw₂⟩ := cut_diff v (f • x) x (t := T / 2) (by linarith)
    (by rw [dist_comm]; exact hl)
  rw [dist_comm (f • x) z, dist_comm z x, dist_comm (f • x) x, add_comm] at hz
  rw [dist_comm (f • x) w, dist_comm w x, dist_comm (f • x) x, add_comm] at hw
  rw [dist_comm (f • x) z, dist_comm z x] at hz₁ hz₂
  rw [dist_comm (f • x) w, dist_comm w x] at hw₁ hw₂
  have hzw : A + 100 * (T / 5000) < dist z w := by
    linarith [dist_triangle x w z, dist_triangle x z w, dist_comm z w]
  have H := ac g (f⁻¹ * g * (f⁻¹)⁻¹) z w (T / 5000) hzw
    ((hg z hz (by linarith) (by linarith)).trans (by linarith))
    ((hg w hw (by linarith) (by linarith)).trans (by linarith))
    (reflection_move v h ht hg hf hz (by linarith) (by linarith))
    (reflection_move v h ht hg hf hw (by linarith) (by linarith))
  simpa using (rig g f⁻¹ H).inv_right

private theorem band_of_power (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) {g : G} {x y : X} {n : ℕ} {T : ℝ} (hn : 100000 ≤ n)
    (ht : 1000000 * n * δ ≤ T) (hu : n * shift X g ≤ T) (hl : 8 * δ < shift X g)
    (he : dist (g ^ n • x) y ≤ T / 1000000) :
    Band g x y (n * shift X g) (T / 10000) := by
  have h₁ : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ shift X g by linarith)
  have h₃ := mul_le_mul_of_nonneg_right h₁ h.nonneg
  intro z hz hz₁ hz₂
  exact (band_move v h hd (by omega : 1 ≤ n) hl hz he hz₂ hz₁).trans (by linarith)

/-- Commutation alternatives for close endpoints of two large powers under the mover, rigidity
and scale bounds below. -/
public theorem commute_of_power_distance (v : VertexMetric X) (h : IsDeltaHyperbolic X δ)
    (ac : Movers G X A) (rig : ConjRigid G) (hd : 1 ≤ δ)
    {g f : G} (x : X) {n m : ℕ} (hn : 100000 ≤ n) (hm : 100000 ≤ m)
    (hta : 10000 * A ≤ n * shift X g)
    (htn : 1000000 * n * δ ≤ n * shift X g) (htm : 1000000 * m * δ ≤ n * shift X g)
    (hfg : m * shift X f ≤ n * shift X g)
    (he : dist (g ^ n • x) (f ^ m • x) ≤ n * shift X g / 1000000) :
    Commute g f ∨ Commute g (f ^ m) := by
  have hn' : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (100000 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' := mul_le_mul_of_nonneg_right hn' h.nonneg
  have h₁ : 8 * δ < shift X g := by
    by_contra! hf
    linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hg := band_of_power v h hd hn htn le_rfl h₁ he
  have h₂ : (n : ℝ) * shift X g / 2 ≤ dist x (f ^ m • x) := by
    have H := lower_power v h hd (by omega : 1 ≤ n) g h₁ x
    have H₁ := shift_le g x
    unfold mv at H H₁
    linarith [dist_triangle x (f ^ m • x) (g ^ n • x), dist_comm (f ^ m • x) (g ^ n • x)]
  by_cases hsmall : m * shift X f ≤ n * shift X g / 10
  · have : Nonempty X := ⟨x⟩
    obtain ⟨z, hz⟩ := min_vertex v f
    have H := mv_pow f z m
    rw [hz] at H
    exact Or.inr (reflected_band v h ac rig hd (by linarith) hta h₂ hg
      ((shift_le _ z).trans (H.trans hsmall)))
  · have h₃ : 8 * δ < shift X f := by
      by_contra! hf
      linarith [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hf := band_of_power v h hd hm htm hfg h₃ (x := x) (y := f ^ m • x)
      (by rw [dist_self]; linarith)
    exact Or.inl (common_band v ac (by linarith) hta h₂ hg (fun z hz hz₁ hz₂ =>
      hf z hz (by linarith) (by linarith)))

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
