/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenRelators
public import MathlibExt.GroupTheory.BoundedBurnside.ConeOff
import Mathlib.Tactic

/-!
# Coning off the axes of the classes of a stage of exponent `2 ^ k`

The chain metric of a stage of exponent `2 ^ k` in which the axes of the axis subgroups of its
classes are coned off.

The cones use the axis subgroups of `elemOf h`, not the centralisers used for odd exponents.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ} {C : Set (Subgroup Γ)}

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) (hρ : 10 * Δ ≤ ρ)
include hS hC hρ

/-- In a full stage with `EConst` and `10 * Δ ≤ ρ`, for cones that are axis subgroups of arbitrary
subgroups, inserting a point of excess at most `20` costs at most `4 * ρ + 1000` in the coned-off
distance. -/
theorem insertion (hCl : ∀ E ∈ C, ∃ E₀ : Subgroup Γ, E = axisSubgroup E₀) {p q m : Γ}
    (hm : d p m + d m q ≤ d p q + 20) :
    df d ρ C p m + df d ρ C m q ≤ df d ρ C p q + (4 * ρ + 1000) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith
  set B : Γ → ℝ := fun u => max 0 (df d ρ C m u - (2 * ρ + 500)) with hB
  have hB0 : ∀ u, 0 ≤ B u := fun u => le_max_left _ _
  have hBl : ∀ u v, B v - B u ≤ df d ρ C u v := by
    intro u v
    have t := df_tri H hρ0 (C := C) m u v
    have n := df_nonneg H hρ0 (C := C) u v
    simp only [hB]
    rcases max_cases 0 (df d ρ C m v - (2 * ρ + 500)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
      rcases max_cases 0 (df d ρ C m u - (2 * ρ + 500)) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      rw [a, b] <;> linarith
  have hsy := df_symm H hρ0 (C := C)
  -- the Lipschitz function
  have key := le_df (C := C) (ρ := ρ) (d := d)
    (F := fun u => clamp (pos d p q u - pos d p q m) (B u)) (fun y z => by
      have t1 := H.hyp.tri p y z
      have t2 := H.hyp.tri q z y
      have e := H.hyp.symm z y
      refine clamp_lip ?_ ((hBl y z).trans (df_le H hρ0 y z)) ?_
      · unfold pos; linarith
      · refine (hBl z y).trans ?_
        rw [hsy]
        exact df_le H hρ0 y z) (by
    intro E hE y hy z hz
    have hc := df_le_cone H hρ0 (C := C) hE hy hz
    have b1 := (hBl y z).trans hc
    have b2 := hBl z y
    rw [hsy z y] at b2
    replace b2 := b2.trans hc
    by_cases hσ : pos d p q z - pos d p q y ≤ 2 * ρ
    · exact clamp_lip (by linarith) b1 b2
    push Not at hσ
    obtain ⟨t, ht⟩ : ∃ t, t = max (pos d p q y + 2) (min (pos d p q m) (pos d p q z - 2)) :=
      ⟨_, rfl⟩
    have ht1 : pos d p q y + 2 ≤ t := by rw [ht]; exact le_max_left _ _
    have ht2 : t ≤ pos d p q z - 2 := by
      rw [ht]; exact max_le (by linarith) (min_le_right _ _)
    obtain ⟨E₀, hE₀⟩ := hCl E hE
    rw [hE₀, ← hS.cax_eq_ax hC.pos] at hy hz
    obtain ⟨w, w', w1, w2, w3, w4⟩ := hS.cexists_pass hC hy hz ht1 ht2
    rw [hS.cax_eq_ax hC.pos, ← hE₀] at w3 hy hz
    have c1 := H.hyp.close hm (w1.trans (by linarith) : _ ≤ d p q + 20)
    rw [abs_le] at w2
    have hpm : |d p m - pos d p q m| ≤ 10 := by
      have t1 := H.hyp.tri p m q
      have e := H.hyp.symm m q
      rw [abs_le]; unfold pos; constructor <;> linarith
    rw [abs_le] at hpm
    have hmw : d m w ≤ |pos d p q m - t| + 33 := by
      have : |d p m - d p w| ≤ |pos d p q m - t| + 11 := by
        rcases abs_cases (d p m - d p w) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
          rcases abs_cases (pos d p q m - t) with ⟨b, b'⟩ | ⟨b, b'⟩ <;> rw [a, b] <;> linarith
      linarith
    have hBb : ∀ u ∈ ax d E, B u ≤ max 0 (|pos d p q m - t| - 100) := by
      intro u hu
      have t1 := df_tri H hρ0 (C := C) m w u
      have t2 := df_tri H hρ0 (C := C) w w' u
      have t3 := df_le_cone H hρ0 (C := C) hE w3 hu
      have t4 := df_le H hρ0 (C := C) m w
      have t5 := df_le H hρ0 (C := C) w w'
      exact max_le_max le_rfl (by linarith)
    have B1 := hBb y hy
    have B2 := hBb z hz
    have B3 := hB0 y
    have B4 := hB0 z
    rcases le_total (pos d p q m) (pos d p q y + 2) with hcase | hcase
    · have : t = pos d p q y + 2 := by
        rw [ht]; exact max_eq_left ((min_le_left _ _).trans hcase)
      rw [this, abs_of_nonpos (by linarith)] at B1 B2
      simp only [clamp]
      rcases max_cases 0 (-(pos d p q m - (pos d p q y + 2)) - 100) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
        rw [a] at B1 B2 <;>
      rcases max_cases (-B z) (min (B z) (pos d p q z - pos d p q m)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
      rcases max_cases (-B y) (min (B y) (pos d p q y - pos d p q m)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases min_cases (B z) (pos d p q z - pos d p q m) with ⟨i, i'⟩ | ⟨i, i'⟩ <;>
      rcases min_cases (B y) (pos d p q y - pos d p q m) with ⟨j, j'⟩ | ⟨j, j'⟩ <;> linarith
    · rcases le_total (pos d p q m) (pos d p q z - 2) with hcase' | hcase'
      · have : t = pos d p q m := by
          rw [ht, min_eq_left hcase']; exact max_eq_right hcase
        rw [this, sub_self, abs_zero, max_eq_left (by norm_num)] at B1 B2
        have e1 : B y = 0 := le_antisymm B1 B3
        have e2 : B z = 0 := le_antisymm B2 B4
        rw [e1, e2]
        simp only [clamp, neg_zero, max_eq_left (min_le_left _ _), sub_self]
        linarith
      · have : t = pos d p q z - 2 := by
          rw [ht, min_eq_right hcase']; exact max_eq_right (by linarith)
        rw [this, abs_of_nonneg (by linarith)] at B1 B2
        simp only [clamp]
        rcases max_cases 0 (pos d p q m - (pos d p q z - 2) - 100) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
          rw [a] at B1 B2 <;>
        rcases max_cases (-B z) (min (B z) (pos d p q z - pos d p q m)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
        rcases max_cases (-B y) (min (B y) (pos d p q y - pos d p q m)) with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rcases min_cases (B z) (pos d p q z - pos d p q m) with ⟨i, i'⟩ | ⟨i, i'⟩ <;>
        rcases min_cases (B y) (pos d p q y - pos d p q m) with ⟨j, j'⟩ | ⟨j, j'⟩ <;> linarith) p q
  -- its values at the ends
  have t1 := H.hyp.tri p m q
  have e1 := H.hyp.symm m q
  have e2 := H.hyp.symm p m
  have e3 := H.hyp.symm p q
  have t2 := H.hyp.tri m p q
  have f₁ := df_le H hρ0 (C := C) m p
  have f₂ := df_le H hρ0 (C := C) m q
  have g1 : df d ρ C p m - (2 * ρ + 500) ≤ - clamp (pos d p q p - pos d p q m) (B p) := by
    rw [hsy p m]
    have hBp : B p ≤ pos d p q m := by
      refine max_le (hS.pos_nonneg p q m) ?_
      unfold pos; linarith
    have hp0 : pos d p q p = 0 := by unfold pos; rw [H.hyp.self]; linarith
    have : df d ρ C m p - (2 * ρ + 500) ≤ B p := le_max_right _ _
    rw [hp0, zero_sub, clamp, max_eq_left]
    · linarith
    · exact (min_le_right _ _).trans (by linarith)
  have g2 : df d ρ C m q - (2 * ρ + 500) ≤ clamp (pos d p q q - pos d p q m) (B q) := by
    have hBq : B q ≤ pos d p q q - pos d p q m := by
      have : pos d p q q = d p q := by unfold pos; rw [H.hyp.self]; ring
      rw [this]
      refine max_le (by linarith [hS.pos_le p q m]) ?_
      unfold pos; linarith
    have : df d ρ C m q - (2 * ρ + 500) ≤ B q := le_max_right _ _
    rw [clamp, min_eq_left hBq]
    exact this.trans (le_max_right _ _)
  linarith

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- The cones of a stage of exponent `2 ^ k`: the axis subgroups of its classes. -/
def econes (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) : Set (Subgroup Γ) :=
  {A | ∃ E₀ : Subgroup Γ, IsEClass d n L E₀ ∧ A = axisSubgroup E₀}

/-- The cones are permuted by conjugation. -/
theorem conjS_mem_econes {δ : ℝ} (H : LHyp d δ) (g : Γ) {A : Subgroup Γ}
    (hA : A ∈ econes d n L) : conjS g A ∈ econes d n L := by
  obtain ⟨E₀, hE₀, rfl⟩ := hA
  exact ⟨conjS g E₀, hE₀.conjS H g, conjS_axisSubgroup g E₀⟩

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) (hρ : 10 * Δ ≤ ρ)
include hS hC hρ

/-- Lower bound on the cost of a chain crossing the axis of a class strongly. -/
theorem cut {E₀ : Subgroup Γ} (hE : IsEClass d n L E₀) {x z y y' : Γ}
    (hy : y ∈ ax d (axisSubgroup E₀)) (hy' : y' ∈ ax d (axisSubgroup E₀))
    (h : 11 * ρ ≤ tw d x z y y') {c : ℝ} (hc : Chain d ρ (econes d n L) x z c) :
    ∃ u ∈ ax d (axisSubgroup E₀), ∃ u' ∈ ax d (axisSubgroup E₀),
      df d ρ (econes d n L) x u + 2 * ρ + df d ρ (econes d n L) u' z ≤ c := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith
  rcases hc.split (axisSubgroup E₀) with hc | ⟨u, u', c₁, c₂, h1, h2, -, h3, h4, rfl⟩
  · -- the chain avoids the cone: it is much longer
    have hsub : econes d n L \ {axisSubgroup E₀} ⊆ econes d n L := Set.sdiff_subset
    have hcl : ∀ F ∈ econes d n L \ {axisSubgroup E₀}, ∃ F₀ : Subgroup Γ, F = axisSubgroup F₀ :=
      fun F hF => by obtain ⟨F₀, -, hF₀⟩ := hF.1; exact ⟨F₀, hF₀⟩
    have hyc : y ∈ cax n d E₀ := by rw [hS.cax_eq_ax hC.pos]; exact hy
    have hyc' : y' ∈ cax n d E₀ := by rw [hS.cax_eq_ax hC.pos]; exact hy'
    obtain ⟨m, m', a1, a2, a3, a4⟩ := hS.cexists_pass hC hyc hyc' (p := x) (q := z)
      (t := pos d x z y + 2) le_rfl (by unfold tw at h; linarith)
    obtain ⟨w, w', b1, b2, b3, b4⟩ := hS.cexists_pass hC hyc hyc' (p := x) (q := z)
      (t := pos d x z y' - 2) (by unfold tw at h; linarith) le_rfl
    unfold tw at h
    rw [abs_le] at a2 b2
    have k1 := H.hyp.close a1 b1
    have t1 := H.hyp.tri x m z
    have k2 : d m w ≤ d x w - d x m + 3 := by
      rcases abs_cases (d x m - d x w) with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at k1 <;> linarith
    have i1 := hS.insertion hC hρ hcl (p := x) (q := z) (m := m) (by linarith)
    have i2 := hS.insertion hC hρ hcl (p := m) (q := z) (m := w) (by linarith)
    have low := le_df (C := econes d n L \ {axisSubgroup E₀}) (ρ := ρ) (d := d)
      (F := fun u => (d u m' - d u w') / 2) (fun u v => by
        have t1 := H.hyp.tri v u m'
        have t2 := H.hyp.tri u v w'
        have e := H.hyp.symm v u
        linarith) (fun F hF u hu v hv => by
        obtain ⟨⟨F₀, hF₀, rfl⟩, hFne⟩ := hF
        have hne : E₀ ≠ F₀ := fun e => hFne (by rw [← e]; exact Set.mem_singleton _)
        rw [← hS.cax_eq_ax hC.pos] at hu hv
        have := hS.ctw_le_of_ne hC hE hF₀ hne a3 b3 hu hv
        rw [tw_eq] at this
        linarith) m w
    have t2 := H.hyp.tri m w w'
    have t3 := H.hyp.tri m w' w
    have t4 := H.hyp.tri w m' m
    have t5 := H.hyp.tri x m w
    have e1 := H.hyp.symm w' w
    have e2 := H.hyp.symm m' m
    have e3 := H.hyp.symm w m
    have a3' : m' ∈ ax d (axisSubgroup E₀) := by rw [← hS.cax_eq_ax hC.pos]; exact a3
    have b3' : w' ∈ ax d (axisSubgroup E₀) := by rw [← hS.cax_eq_ax hC.pos]; exact b3
    refine ⟨m', a3', w', b3', ?_⟩
    have f₁ := df_le_of_chain H hρ0 hc
    have f₂ := df_mono H hρ0 hsub x m
    have f3 := df_mono H hρ0 hsub w z
    have f4 := df_tri H hρ0 (C := econes d n L) x m m'
    have f5 := df_tri H hρ0 (C := econes d n L) w' w z
    have f6 := df_le H hρ0 (C := econes d n L) m m'
    have f7 := df_le H hρ0 (C := econes d n L) w' w
    linarith
  · exact ⟨u, h1, u', h2, by linarith [df_le_of_chain H hρ0 h3, df_le_of_chain H hρ0 h4]⟩

/-- Comparison after rotating one endpoint by an element of the axis subgroup of a strongly crossed
class. -/
theorem rotate_le {E₀ : Subgroup Γ} (hE : IsEClass d n L E₀) {x z y y' r : Γ}
    (hy : y ∈ ax d (axisSubgroup E₀)) (hy' : y' ∈ ax d (axisSubgroup E₀))
    (h : 11 * ρ ≤ tw d x z y y') (hr : r ∈ axisSubgroup E₀) :
    df d ρ (econes d n L) x (r * z) ≤ df d ρ (econes d n L) x z := by
  have H := hS.lhyp
  have hρ0 : 0 ≤ ρ := by linarith [hC.L_ge, hC.Δ_ge]
  refine le_df_of_chain fun c hc => ?_
  obtain ⟨u, hu, u', hu', h1⟩ := hS.cut hC hρ hE hy hy' h hc
  have t1 := df_tri H hρ0 (C := econes d n L) x u (r * z)
  have t2 := df_tri H hρ0 (C := econes d n L) u (r * u') (r * z)
  have t3 := df_le_cone H hρ0 (C := econes d n L) ⟨E₀, hE, rfl⟩ hu (hS.ax_mul_of_mem hr hu')
  have e := df_mul H hρ0 (C := econes d n L) (fun g A hA => conjS_mem_econes H g hA) r u' z
  linarith

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ} {C : Set (Subgroup Γ)}

namespace EStageFull

variable (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ) (hρ : 10 * Δ ≤ ρ)
include hS hC hρ

omit hC hρ in
/-- If `d y z + d x w ≤ d x y + d z w`, some `m` is almost on a geodesic from `x` to `y` (error `1`)
and almost on one from `z` to `w` (error `12`). -/
private theorem exists_center (x y z w : Γ) (h : d y z + d x w ≤ d x y + d z w) :
    ∃ m, d x m + d m y ≤ d x y + 1 ∧ d z m + d m w ≤ d z w + 12 := by
  have H := hS.lhyp
  obtain ⟨m, h1, h2, h3⟩ := hS.exists_pos x y (pos d x y z) (hS.pos_nonneg x y z) (hS.pos_le x y z)
  refine ⟨m, h1, ?_⟩
  rw [abs_le] at h2 h3
  have t := H.hyp.tri x m y
  have e1 := H.hyp.symm m z
  have e2 := H.hyp.symm y m
  have e3 := H.hyp.symm y w
  have e4 := H.hyp.symm z y
  have e5 := H.hyp.symm w y
  have e6 := H.hyp.symm z m
  unfold pos at h2 h3
  rcases H.hyp.four x y z w with a | a <;> rcases H.hyp.four x m y w with b | b <;>
    rcases H.hyp.four x m y z with c | c <;> linarith

/-- In a full stage with `EConst` and `10 * Δ ≤ ρ`, coning off axis subgroups of arbitrary
subgroups gives the four-point estimate with constant `9 * ρ`. -/
theorem df_hyp (hCl : ∀ E ∈ C, ∃ E₀ : Subgroup Γ, E = axisSubgroup E₀) :
    Hyp (df d ρ C) (9 * ρ) := by
  have H := hS.lhyp
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have hs := df_symm H hρ0 (C := C)
  have ht := df_tri H hρ0 (C := C)
  refine ⟨df_self H hρ0, hs, ht, fun a b c e => ?_⟩
  rcases le_total (d b c + d a e) (d a b + d c e) with h | h
  · left
    obtain ⟨m, h1, h2⟩ := hS.exists_center a b c e h
    have i1 := hS.insertion hC hρ hCl (p := a) (q := b) (m := m) (by linarith)
    have i2 := hS.insertion hC hρ hCl (p := c) (q := e) (m := m) (by linarith)
    linarith [ht a m c, ht b m e, hs m c, hs b m]
  · right
    have e1 := H.hyp.symm c e
    have e2 := H.hyp.symm a b
    have e3 := H.hyp.symm a e
    obtain ⟨m, h1, h2⟩ := hS.exists_center b c e a (by linarith)
    have i1 := hS.insertion hC hρ hCl (p := b) (q := c) (m := m) (by linarith)
    have i2 := hS.insertion hC hρ hCl (p := e) (q := a) (m := m) (by linarith)
    linarith [ht a m c, ht b m e, hs m c, hs b m, hs a m, hs m e, hs a e, hs m a, hs e a]

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
