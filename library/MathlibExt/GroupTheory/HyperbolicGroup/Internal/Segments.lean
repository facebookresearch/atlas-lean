/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.GroupTheory.HyperbolicGroup
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Segment estimates for hyperbolic word metrics

Auxiliary bounds for isometries moving both ends of a segment a short distance,
and unit-speed chains for the word metric.
-/

namespace Metric.Hyperbolic.Internal

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- Bound the distance of two points near a segment by their radial separation plus error. -/
public theorem dist_le_of_near (h : IsDeltaHyperbolic X δ) {p q x y : X} {η : ℝ}
    (hx : gromovProduct x p q ≤ η) (hy : gromovProduct y p q ≤ η) :
    dist x y ≤ |dist p x - dist p y| + 2 * η + 2 * δ := by
  have e := h.four_point p x q y
  simp only [gromovProduct_eq] at e hx hy
  rw [dist_comm x p, dist_comm q y] at *
  rw [dist_comm y p] at hy
  rcases min_cases ((dist p x + dist p q - dist x q) / 2) ((dist p q + dist p y - dist y q) / 2)
    with ⟨hm, hm'⟩ | ⟨hm, hm'⟩ <;> rw [hm] at e <;>
  rcases abs_cases (dist p x - dist p y) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rw [ha] <;> linarith

/-- **Moving one end.** In a `δ`-hyperbolic space, if `(a ∣ b)_x ≤ η`, `d(a, a') ≤ ε` and
`d(x, a) > ε + η + δ`, then `(a' ∣ b)_x ≤ η + δ`. -/
private theorem gromovProduct_le_of_move
    (h : IsDeltaHyperbolic X δ) {x a a' b : X}
    {η ε : ℝ} (hab : gromovProduct x a b ≤ η) (ha : dist a a' ≤ ε)
    (hxa : ε + η + δ < dist x a) : gromovProduct x a' b ≤ η + δ := by
  have e := h.four_point x b a' a
  rw [gromovProduct_comm x b a', gromovProduct_comm x b a] at e
  have h1 : η + δ < gromovProduct x a' a := by
    rw [gromovProduct_eq]
    have := dist_triangle x a' a
    have := dist_triangle x a a'
    rw [dist_comm a a'] at ha
    linarith
  by_contra hc
  push Not at hc
  have : η + δ < min (gromovProduct x a' b) (gromovProduct x a' a) := lt_min hc h1
  linarith

variable {H : Type*} [Group H] [MulAction H X] [IsIsometricSMul H X]

/-- A point deep along a segment stays near it if both ends move little. -/
public theorem near_smul (h : IsDeltaHyperbolic X δ) (f : H) {p q x : X} {η ε : ℝ}
    (hp : dist p (f • p) ≤ ε) (hq : dist q (f • q) ≤ ε) (hx : gromovProduct x p q ≤ η)
    (hxp : ε + η + 2 * δ < dist x p) (hxq : ε + η + 2 * δ < dist x q) :
    gromovProduct (f • x) p q ≤ η + 2 * δ := by
  have hδ := h.nonneg
  have h0 : gromovProduct (f • x) (f • p) (f • q) ≤ η := by
    simpa only [gromovProduct_eq, dist_smul] using hx
  have h1 : gromovProduct (f • x) p (f • q) ≤ η + δ :=
    gromovProduct_le_of_move h h0 ((dist_comm (f • p) p).trans_le hp)
      (by rw [dist_smul]; linarith)
  rw [gromovProduct_comm] at h1
  have h2 : gromovProduct (f • x) q p ≤ η + δ + δ :=
    gromovProduct_le_of_move h h1 ((dist_comm (f • q) q).trans_le hq)
      (by rw [dist_smul]; linarith)
  rw [gromovProduct_comm]
  linarith

/-- The change of distance from a point is bounded by its displacement. -/
public theorem abs_dist_smul_sub_le (f : H) {p : X} {ε : ℝ} (hp : dist p (f • p) ≤ ε) (x : X) :
    |dist p (f • x) - dist p x| ≤ ε := by
  have h1 := dist_triangle p (f • p) (f • x)
  have h2 := dist_triangle (f • p) p (f • x)
  rw [dist_smul] at h1 h2
  have hp' : dist (f • p) p ≤ ε := (dist_comm (f • p) p).trans_le hp
  rw [abs_le]
  constructor <;> linarith

/-- Compare radial shifts of two sufficiently separated points near a segment. -/
public theorem abs_slide_sub_slide_le (h : IsDeltaHyperbolic X δ) (f : H)
    {p q x y : X} {η η' ε : ℝ} (hp : dist p (f • p) ≤ ε) (hx : gromovProduct x p q ≤ η)
    (hy : gromovProduct y p q ≤ η) (hfx : gromovProduct (f • x) p q ≤ η')
    (hfy : gromovProduct (f • y) p q ≤ η') (hηη' : η ≤ η')
    (hgap : 2 * ε + 2 * η' + 2 * δ < dist p y - dist p x) :
    |(dist p (f • y) - dist p y) - (dist p (f • x) - dist p x)| ≤ 2 * η' + 2 * δ := by
  have hε : 0 ≤ ε := dist_nonneg.trans hp
  have hη' : 0 ≤ η' := (gromovProduct_nonneg _ _ _).trans hfx
  have hδ := h.nonneg
  have sx := abs_le.1 (abs_dist_smul_sub_le f hp x)
  have sy := abs_le.1 (abs_dist_smul_sub_le f hp y)
  have d1 := dist_le_of_near h hx hy
  have d2 := dist_le_of_near h hfx hfy
  have t1 := dist_triangle p x y
  have t2 := dist_triangle p (f • x) (f • y)
  rw [dist_smul] at d2 t2
  rw [abs_of_nonpos (by linarith : dist p x - dist p y ≤ 0)] at d1
  rw [abs_of_nonpos (by linarith : dist p (f • x) - dist p (f • y) ≤ 0)] at d2
  rw [abs_le]
  constructor <;> linarith

/-- The commutator of two small endpoint movers moves a deep interior point by at most `100 δ`. -/
public theorem dist_commutator_smul_le (h : IsDeltaHyperbolic X δ) (f g : H)
    {p q m z : X} {ε : ℝ} (hfp : dist p (f • p) ≤ ε) (hfq : dist q (f • q) ≤ ε)
    (hgp : dist p (g • p) ≤ ε) (hgq : dist q (g • q) ≤ ε)
    (hm : dist p m + dist m q = dist p q) (hz : dist p z + dist z q = dist p q)
    (hmp : 5 * ε + 20 * δ < dist p m) (hzq : 5 * ε + 20 * δ < dist z q)
    (hgap : 8 * ε + 20 * δ < dist p z - dist p m) :
    dist m ((f * g * f⁻¹ * g⁻¹) • m) ≤ 100 * δ := by
  have hδ := h.nonneg
  have hε : 0 ≤ ε := dist_nonneg.trans hfp
  -- the four elements and their displacements of the ends
  have inv_le : ∀ (k : H) (w : X), dist w (k • w) ≤ ε → dist w (k⁻¹ • w) ≤ ε := by
    intro k w hk
    rw [← dist_smul k, smul_inv_smul, dist_comm]
    exact hk
  have hf'p := inv_le f p hfp
  have hf'q := inv_le f q hfq
  have hg'p := inv_le g p hgp
  have hg'q := inv_le g q hgq
  -- positions and nearness of the starting points
  set D := dist p q with hD
  have nm : gromovProduct m p q ≤ 0 := by
    rw [gromovProduct_eq, dist_comm m p]; linarith
  have nz : gromovProduct z p q ≤ 0 := by
    rw [gromovProduct_eq, dist_comm z p]; linarith
  -- distance to `q` from the position
  have toq : ∀ w : X, D - dist p w ≤ dist w q := fun w => by
    have := dist_triangle p w q; linarith
  have top : ∀ w : X, dist w p = dist p w := fun w => dist_comm w p
  -- one step: nearness grows by `2 δ`, position moves by at most `ε`
  have step : ∀ (k : H) (w : X) (η : ℝ), dist p (k • p) ≤ ε → dist q (k • q) ≤ ε →
      gromovProduct w p q ≤ η → ε + η + 2 * δ < dist p w → ε + η + 2 * δ < D - dist p w →
      gromovProduct (k • w) p q ≤ η + 2 * δ ∧ |dist p (k • w) - dist p w| ≤ ε := by
    intro k w η hkp hkq hw h1 h2
    exact ⟨near_smul h k hkp hkq hw (by rw [top]; exact h1) (by linarith [toq w]),
      abs_dist_smul_sub_le k hkp w⟩
  -- the orbits of `m` and `z`
  set m₁ := g⁻¹ • m
  set m₂ := f⁻¹ • m₁
  set m₃ := g • m₂
  set m₄ := f • m₃
  set z₁ := g⁻¹ • z
  set z₂ := f⁻¹ • z₁
  set z₃ := g • z₂
  set z₄ := f • z₃
  have hzp : 13 * ε + 40 * δ < dist p z := by linarith
  have hzD : 5 * ε + 20 * δ < D - dist p z := by linarith
  have hmD : 5 * ε + 20 * δ < D - dist p m := by linarith
  obtain ⟨nm₁, sm₁⟩ := step g⁻¹ m 0 hg'p hg'q nm (by linarith) (by linarith)
  obtain ⟨nz₁, sz₁⟩ := step g⁻¹ z 0 hg'p hg'q nz (by linarith) (by linarith)
  have am₁ := abs_le.1 sm₁
  have az₁ := abs_le.1 sz₁
  obtain ⟨nm₂, sm₂⟩ := step f⁻¹ m₁ (0 + 2 * δ) hf'p hf'q nm₁ (by linarith) (by linarith)
  obtain ⟨nz₂, sz₂⟩ := step f⁻¹ z₁ (0 + 2 * δ) hf'p hf'q nz₁ (by linarith) (by linarith)
  have am₂ := abs_le.1 sm₂
  have az₂ := abs_le.1 sz₂
  obtain ⟨nm₃, sm₃⟩ := step g m₂ (0 + 2 * δ + 2 * δ) hgp hgq nm₂ (by linarith) (by linarith)
  obtain ⟨nz₃, sz₃⟩ := step g z₂ (0 + 2 * δ + 2 * δ) hgp hgq nz₂ (by linarith) (by linarith)
  have am₃ := abs_le.1 sm₃
  have az₃ := abs_le.1 sz₃
  obtain ⟨nm₄, sm₄⟩ := step f m₃ (0 + 2 * δ + 2 * δ + 2 * δ) hfp hfq nm₃ (by linarith)
    (by linarith)
  -- `g z₁ = z` and `f z₂ = z₁`
  have gz₁ : g • z₁ = z := smul_inv_smul g z
  have fz₂ : f • z₂ = z₁ := smul_inv_smul f z₁
  -- slides at far apart points almost agree
  have i1 := abs_slide_sub_slide_le h g⁻¹ hg'p nm nz nm₁ nz₁ (by linarith) (by linarith)
  have i2 := abs_slide_sub_slide_le h f⁻¹ hf'p nm₁ nz₁ nm₂ nz₂ (by linarith) (by linarith)
  -- comparing the slides of `g` at `z₁` and `z₂` through `m₂`
  have i5 := abs_slide_sub_slide_le h g hgp nm₂
    (nz₁.trans (by linarith : 0 + 2 * δ ≤ 0 + 2 * δ + 2 * δ)) nm₃
    (by rw [gz₁]; linarith) (by linarith) (by linarith)
  -- comparing the slides of `f` at `z₂` and `z₃` through `m₃`
  have i6 := abs_slide_sub_slide_le h f hfp nm₃
    (nz₂.trans (by linarith : 0 + 2 * δ + 2 * δ ≤ 0 + 2 * δ + 2 * δ + 2 * δ)) nm₄
    (by rw [fz₂]; linarith) (by linarith) (by linarith)
  rw [gz₁] at i5
  rw [fz₂] at i6
  have hc : (f * g * f⁻¹ * g⁻¹) • m = m₄ := by
    change (f * g * f⁻¹ * g⁻¹) • m = f • g • f⁻¹ • g⁻¹ • m
    simp only [mul_smul]
  rw [hc]
  rw [abs_le] at i1 i2 i5 i6
  have hpos : |dist p m - dist p m₄| ≤ 100 * δ - 2 * (0 + 2 * δ + 2 * δ + 2 * δ + 2 * δ) -
      2 * δ := by
    rw [abs_le]
    constructor <;> linarith
  have : gromovProduct m p q ≤ 0 + 2 * δ + 2 * δ + 2 * δ + 2 * δ := by linarith
  have fin' := dist_le_of_near h this nm₄
  linarith

end Metric.Hyperbolic.Internal

namespace Group.Generators.Internal

/-- Every pair of points is joined by an isometric copy of an integer interval. -/
@[expose] public def HasUnitChains (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ (n : ℕ) (c : ℕ → X), c 0 = x ∧ c n = y ∧
    ∀ i ≤ n, ∀ j ≤ n, dist (c i) (c j) = |(i : ℝ) - j|

variable {Γ ι : Type*} [Group Γ] (P : Group.Generators Γ ι)

/-- **Subwords of geodesic words are geodesic.** For a geodesic word `l` and `i ≤ j ≤ |l|`, the
element `(l.take i)⁻¹ (l.take j)` has word length `j - i`. -/
private theorem wordLength_take_inv_mul_take {l : List (ι × Bool)} (hl : P.IsGeodesic l) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ l.length) :
    P.wordLength ((P.wordProd (l.take i))⁻¹ * P.wordProd (l.take j)) = j - i := by
  have hsplit : l.take j = l.take i ++ (l.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (l.take j)]
    rw [List.take_take, min_eq_left hij]
  have hmid : (P.wordProd (l.take i))⁻¹ * P.wordProd (l.take j) =
      P.wordProd ((l.take j).drop i) := by
    have h := congrArg P.wordProd hsplit
    rw [Group.Generators.wordProd_append] at h
    rw [h, inv_mul_cancel_left]
  have hlen : ((l.take j).drop i).length = j - i := by
    simp [List.length_drop, List.length_take, min_eq_left hj]
  rw [hmid]
  refine le_antisymm (hlen ▸ P.wordLength_wordProd_le _) ?_
  have hl' : l = l.take i ++ (l.take j).drop i ++ l.drop j := by
    rw [← hsplit, List.take_append_drop]
  have h1 := hl.eq
  have h2 : P.wordLength (P.wordProd l) ≤ P.wordLength (P.wordProd (l.take i)) +
      P.wordLength (P.wordProd ((l.take j).drop i)) + P.wordLength (P.wordProd (l.drop j)) := by
    conv_lhs => rw [hl', Group.Generators.wordProd_append, Group.Generators.wordProd_append]
    exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add_right (P.wordLength_mul_le _ _) _)
  have h3 := P.wordLength_wordProd_le (l.take i)
  have h4 := P.wordLength_wordProd_le (l.drop j)
  simp only [List.length_take, List.length_drop] at h3 h4
  omega

/-- A word metric admits unit chains. -/
public theorem hasUnitChains : @HasUnitChains Γ P.normedGroup.toPseudoMetricSpace := by
  let _ := P.normedGroup
  intro x y
  obtain ⟨l, hl, hlw⟩ := P.exists_isGeodesic (x⁻¹ * y)
  refine ⟨l.length, fun i => x * P.wordProd (l.take i), by simp, by simp [hlw], ?_⟩
  have key : ∀ i ≤ l.length, ∀ j ≤ l.length, i ≤ j →
      dist (x * P.wordProd (l.take i)) (x * P.wordProd (l.take j)) = |(i : ℝ) - j| := by
    intro i hi j hj hij
    rw [dist_eq_norm_inv_mul]
    change (P.wordLength ((x * P.wordProd (l.take i))⁻¹ * (x * P.wordProd (l.take j))) : ℝ) = _
    rw [show (x * P.wordProd (l.take i))⁻¹ * (x * P.wordProd (l.take j)) =
      (P.wordProd (l.take i))⁻¹ * P.wordProd (l.take j) by group,
      wordLength_take_inv_mul_take P hl hij hj, Nat.cast_sub hij, abs_sub_comm,
      abs_of_nonneg (by simp [hij])]
  intro i hi j hj
  rcases le_total i j with hij | hji
  · exact key i hi j hj hij
  · rw [dist_comm, abs_sub_comm]; exact key j hj i hi hji

end Group.Generators.Internal
