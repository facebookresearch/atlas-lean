/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-! # Marker data and their short lifts -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric
open scoped commutatorElement

/-- A noncommuting input pair, a final factor `1` or `y`, and a run ratio from two to eight. -/
public structure Entry (G : Type*) [Group G] where
  /-- First input of the marker. -/
  x : G
  /-- Second input of the marker. -/
  y : G
  /-- Final factor, either the identity or the second input. -/
  z : G
  /-- Multiplier for the second run. -/
  k : ℕ
  /-- The two inputs do not commute. -/
  nc : ¬ Commute x y
  /-- The multiplier is at least two. -/
  low : 2 ≤ k
  /-- The multiplier is at most eight. -/
  high : k ≤ 8
  /-- The final factor is the identity or the second input. -/
  tail : z = 1 ∨ z = y

variable {G H X Y : Type*} [Group G] [Group H]

/-- The marker specified by an entry. -/
@[expose] public def Entry.val (e : Entry G) : G := marker e.x e.y e.k e.z

/-- The commutator of the input pair of an entry. -/
@[expose] public def Entry.cell (e : Entry G) : G := ⁅e.x, e.y⁆

/-- A marker has the prescribed image whenever its three arguments do. -/
public theorem map_marker (φ : G →* H) (x y : G) (k : ℕ) (z : G) :
    φ (marker x y k z) = marker (φ x) (φ y) k (φ z) := by
  simp only [marker, spacer, block, turn, anchor, map_commutatorElement, map_mul, map_pow, map_inv]

/-- Separation and the prescribed power relations at one stage of a tower. -/
public structure Valid (G : Type*) [Group G] (μ : ℕ → ℕ) : Prop where
  /-- Each value fails to commute with the commutator of its inputs. -/
  noncommuting (e : Entry G) : ¬ Commute e.val e.cell
  /-- Commuting values of infinite order have equal labels. -/
  separate (e d : Entry G) : ¬ IsOfFinOrder e.val → ¬ IsOfFinOrder d.val →
    Commute e.val d.val → e.k = d.k
  /-- A value of finite order raised to its assigned exponent is trivial. -/
  power (e : Entry G) : IsOfFinOrder e.val → e.val ^ μ e.k = 1

variable [PseudoMetricSpace X] [PseudoMetricSpace Y] [MulAction G X] [MulAction H Y]
  {δ A R B : ℝ} {m : ℕ} {o : X} {t : Y}

/-- The geometric conditions needed for the tests at a given stage. -/
public structure Stage (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X]
    (δ A : ℝ) (m : ℕ) : Prop where
  /-- Distances are integral and intervals have integer cuts. -/
  vertex : VertexMetric X
  /-- The hyperbolicity parameter is `δ`. -/
  hyp : IsDeltaHyperbolic X δ
  /-- The hyperbolicity parameter is at least one. -/
  hd : 1 ≤ δ
  /-- The mover parameter is nonnegative. -/
  ha : 0 ≤ A
  /-- The affine two-point mover bound holds with parameter `A`. -/
  movers : Movers G X A
  /-- Commutation with a conjugate implies commutation with the conjugator. -/
  rig : ConjRigid G
  /-- Commutation is transitive through a nonidentity element. -/
  ct : RigidCentre G
  /-- Taking the power `100000` reflects commutation. -/
  small : Reflects G 100000
  /-- Taking the power `10 ^ 24` reflects commutation. -/
  big : Reflects G 1000000000000000000000000
  /-- Taking the power `10 ^ 65` reflects commutation. -/
  turn : Reflects G (10 ^ 65)
  /-- Taking the power `10 ^ 130` reflects commutation. -/
  spacer : Reflects G (10 ^ 130)
  /-- The `m`th power of every infinite-order element has shift greater than `20 * δ`. -/
  drift : Drift G X δ m

/-- The energy threshold common to all the tests. -/
@[expose] public noncomputable def cutoff (δ A : ℝ) : ℝ := 10 ^ 500 * (δ + A + 1)

/-- The two arguments move the point by at most `R`. -/
public structure Small (e : Entry G) (o : X) (R : ℝ) : Prop where
  /-- The first input moves the vertex by at most `R`. -/
  left : mv e.x o ≤ R
  /-- The second input moves the vertex by at most `R`. -/
  right : mv e.y o ≤ R

/-- The joint displacement minimum is attained on a nonempty integral vertex space. -/
public theorem joint_minimum [Nonempty X] (v : VertexMetric X) (e : Entry G) :
    ∃ (o : X) (E : ℝ), Balanced e.x e.y o E := by
  classical
  let P (n : ℕ) := ∃ o : X, max (mv e.x o) (mv e.y o) = n
  have hv (o : X) : ∃ n : ℕ, max (mv e.x o) (mv e.y o) = n := by
    obtain ⟨a, ha⟩ := v.integer o (e.x • o)
    obtain ⟨b, hb⟩ := v.integer o (e.y • o)
    exact ⟨max a b, by rw [Nat.cast_max, ← ha, ← hb]; rfl⟩
  have ex : ∃ n, P n := by
    let x := Classical.arbitrary X
    obtain ⟨n, hn⟩ := hv x
    exact ⟨n, x, hn⟩
  obtain ⟨o, ho⟩ := Nat.find_spec ex
  refine ⟨o, Nat.find ex, (le_max_left _ _).trans ho.le, (le_max_right _ _).trans ho.le,
    fun p => ?_⟩
  obtain ⟨n, hn⟩ := hv p
  rw [hn]
  exact_mod_cast Nat.find_min' ex (show P n from ⟨p, hn⟩)

variable [IsIsometricSMul G X] [IsIsometricSMul H Y] {e d : Entry G}

/-- At a stage, an entry at or above the energy cutoff has infinite-order value outside the
centraliser of its input commutator. -/
public theorem Stage.high (s : Stage G X δ A m) {E : ℝ} (p : Balanced e.x e.y o E)
    (he : cutoff δ A ≤ E) : ¬ IsOfFinOrder e.val ∧ ¬ Commute e.val e.cell := by
  have hE : 10 ^ 150 * (δ + A + 1) ≤ E := by
    unfold cutoff at he
    rw [show (500 : ℕ) = 250 + 250 by decide, pow_add (10 : ℝ)] at he
    linarith [s.hd, s.ha]
  exact (marker_long p s.vertex s.hyp s.movers s.rig s.ct s.hd s.ha hE s.small s.big s.turn
    s.spacer e.nc (le_trans (by decide : 1 ≤ 2) e.low) e.tail).2

/-- Under the stage and joint-minimum hypotheses below, an entry at or above the energy cutoff
has the same label as any commuting infinite-order marker value. -/
public theorem Stage.compare (s : Stage G X δ A m) {E E' : ℝ} {o' : X}
    (p : Balanced e.x e.y o E) (q : Balanced d.x d.y o' E')
    (he : cutoff δ A ≤ E) (hd : ¬ IsOfFinOrder d.val) (hc : Commute e.val d.val) : e.k = d.k := by
  have hne : d.val ≠ 1 := by
    intro hf
    exact hd (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by rw [pow_one, hf]⟩)
  exact marker_ratio p q s.vertex s.hyp s.movers s.rig s.ct s.hd s.ha he s.small s.big s.turn
    s.spacer e.nc d.nc e.low e.high d.low d.high e.tail d.tail hne hc

/-- For isometric actions, inputs moving by at most `R` give marker move at most `10 ^ 330 * R`. -/
public theorem Small.val (h : Small e o R) : mv e.val o ≤ 10 ^ 330 * R :=
  marker_upper h.left h.right e.high e.tail

/-- For isometric actions, inputs moving by at most `R` give commutator move at most `4 * R`. -/
public theorem Small.cell (h : Small e o R) : mv e.cell o ≤ 4 * R := by
  rw [Entry.cell, commutatorElement_def]
  have h₁ := mv_mul (e.x * e.y) e.x⁻¹ o
  have h₂ := mv_mul (e.x * e.y * e.x⁻¹) e.y⁻¹ o
  rw [mv_inv] at h₁ h₂
  linarith [h.left, h.right, mv_mul e.x e.y o]

omit [IsIsometricSMul G X] in
/-- Increase the bound on both input movements. -/
public theorem Small.mono (h : Small e o R) (hr : R ≤ B) : Small e o B :=
  ⟨h.left.trans hr, h.right.trans hr⟩

/-- Radius needed to lift two entries after positioning. -/
@[expose] public noncomputable def reach (δ A : ℝ) (m : ℕ) : ℝ :=
  cutoff δ A + 2 * |placeBound m δ (10 ^ 330 * cutoff δ A)|

/-- The placement radius covers single entries as well. -/
public theorem cutoff_le_reach (δ A : ℝ) (m : ℕ) : cutoff δ A ≤ reach δ A m := by
  unfold reach; exact le_add_of_nonneg_right (by positivity)

/-- At a stage, reposition the first of two small entries with commuting infinite-order values
at the second point, preserving its label and value with the enlarged radius. -/
public theorem Stage.position (s : Stage G X δ A m) {o' : X} (hx : Small e o (cutoff δ A))
    (hy : Small d o' (cutoff δ A)) (h₁ : ¬ IsOfFinOrder e.val) (h₂ : ¬ IsOfFinOrder d.val)
    (hc : Commute e.val d.val) :
    ∃ e' : Entry G, e'.k = e.k ∧ e'.val = e.val ∧ Small e' o' (reach δ A m) := by
  obtain ⟨a, haa, hdist⟩ := place s.vertex s.hyp s.hd s.drift h₁ h₂ hc hx.val hy.val
  have hfa : Commute e.val a := by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp haa
    exact (Commute.refl _).zpow_right i
  let φ := (MulAut.conj a).toMonoidHom
  have hn : ¬ Commute (φ e.x) (φ e.y) := by
    intro H
    apply e.nc
    change e.x * e.y = e.y * e.x
    apply (MulAut.conj a).injective
    change φ _ = φ _
    rw [map_mul, map_mul]; exact H.eq
  have hz : φ e.z = 1 ∨ φ e.z = φ e.y := by
    rcases e.tail with H | H
    · left; rw [H, map_one]
    · right; rw [H]
  let e' : Entry G := ⟨φ e.x, φ e.y, φ e.z, e.k, hn, e.low, e.high, hz⟩
  have hu (b : G) (hb : mv b o ≤ cutoff δ A) : mv (φ b) o' ≤ reach δ A m := by
    change mv (a * b * a⁻¹) o' ≤ _
    have H := mv_other (a * b * a⁻¹) o' (a • o)
    rw [mv_conj] at H
    unfold reach
    linarith [le_abs_self (placeBound m δ (10 ^ 330 * cutoff δ A))]
  refine ⟨e', rfl, ?_, hu _ hx.left, hu _ hx.right⟩
  change marker (φ e.x) (φ e.y) e.k (φ e.z) = _
  rw [← map_marker]
  change a * e.val * a⁻¹ = e.val
  rw [← hfa.eq, mul_inv_cancel_right]

namespace Projection

variable {φ : G →* H} {π : X → Y} {ht : Y → ℝ}

omit [IsIsometricSMul G X] [IsIsometricSMul H Y] in
/-- Lift a small entry through a projection, preserving its label, projected marker and
commutator, and movement bounds. -/
public theorem entry (p : Projection φ π ht B) {e : Entry H} (hs : Small e (π o) R) :
    ∃ d : Entry G, d.k = e.k ∧ φ d.val = e.val ∧ φ d.cell = e.cell ∧ Small d o R := by
  obtain ⟨a, ha, da⟩ := p.representative o e.x
  obtain ⟨b, hb, db⟩ := p.representative o e.y
  have hn : ¬ Commute a b := fun he => e.nc (by simpa only [ha, hb] using he.map φ)
  obtain ⟨c, hc, hz⟩ : ∃ c : G, (c = 1 ∨ c = b) ∧ φ c = e.z := by
    rcases e.tail with H | H
    · exact ⟨1, Or.inl rfl, by rw [H, map_one]⟩
    · exact ⟨b, Or.inr rfl, hb.trans H.symm⟩
  refine ⟨⟨a, b, c, e.k, hn, e.low, e.high, hc⟩, rfl, ?_, ?_, da.le.trans hs.left,
    db.le.trans hs.right⟩
  · simp only [Entry.val, map_marker, ha, hb, hz]
  · simp only [Entry.cell, map_commutatorElement, ha, hb]

omit [IsIsometricSMul H Y] in
/-- Commutation lifts through a projection at height at most `B` for moves bounded by `B / 2`
with `0 ≤ B`. -/
public theorem lift_commute (p : Projection φ π ht B) {a b : G} (hh : ht (π o) ≤ B)
    (hr : 0 ≤ B) (ha : mv a o ≤ B / 2) (hb : mv b o ≤ B / 2)
    (hc : Commute (φ a) (φ b)) : Commute a b := by
  apply p.unique (x := o) (by linarith) (by rw [map_mul, map_mul, hc.eq])
  change mv (a*b) o + mv (b*a) o ≤ _
  linarith [mv_mul a b o, mv_mul b a o]

end Projection

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
