/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Compact
import Mathlib.Tactic.Linarith

/-! # Reducing the construction to a uniform bound for unfilled cone graphs -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric Mesh Mesh.Node QuotientGroup

/-- Base 4-hyperbolicity, subset thickness with constant `15000` and projection diameter at
most `8000000` between distinct indexed subsets. -/
public structure Geometry {X I : Type} [MetricSpace X] (M : Mesh X I) : Prop where
  /-- The base is 4-hyperbolic. -/
  hyperbolic : IsDeltaHyperbolic X 4
  /-- Chords of each indexed subset lie within `15000` of it. -/
  thick (i : I) : Thick (M.Y i) 15000
  /-- Projections of one subset to a distinct index have diameter at most `8000000`. -/
  separate (i j : I) : i ≠ j → ∀ {x y p q}, x ∈ M.Y i → y ∈ M.Y i →
    Foot (M.Y j) x p → Foot (M.Y j) y q → dist p q ≤ 8000000

/-- A common hyperbolicity bound of at least one for all cone graphs satisfying `Geometry`,
independent of the truncation depth. -/
@[expose] public def UniformCones : Prop :=
  ∃ δ : ℝ, 1 ≤ δ ∧ ∀ {X I : Type} [MetricSpace X] (M : Mesh X I),
    Geometry M → IsDeltaHyperbolic M.Node δ

variable {s : Scene} {k : Scale} {n : ℕ} [NeZero n] {ν : s.G → ℕ} {N : ℕ}
  {R B : ℝ} {M : Mesh (Wide s.X n) (Line s.G (Wide s.X n))} [Preserves s.G M]

private theorem quotient_torsion (c : Capped M ν k.δ B) (u : Regular s k) (hn : k.δ ≤ n)
    (g : s.G) (z : Wide s.X n) {j : ℕ} (hj : 0 < j) (h : mv (g ^ j) z ≤ j) :
    IsOfFinOrder (mk' c.K g) := by
  by_cases hg : IsOfFinOrder g
  · obtain ⟨r, hr, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, by rw [← map_pow, he, map_one]⟩
  have ct := central_lines s.vertex u.hyp k.hd u.drift s.proper s.o s.prime
  obtain ⟨l, hl⟩ := mem_line s.vertex u.hyp k.hd u.drift ct hn z hg hj h
  exact c.finite_image l hl

private theorem build_filling (c : Capped M ν k.δ B) (L : Capped.Local M) (u : Regular s k)
    (hn : k.δ ≤ n) (hn' : 2 ≤ n) (hn'' : k.A ≤ n) (lab : Labelling ν N)
    (hm : R ≤ k.m) {d : ℕ} (hd : 204 * k.δ ≤ d) (hd' : d ≤ M.depth)
    (hr : 102 * k.δ * 2 ^ d ≤ R) : Nonempty (Filling s k ν B R) := by
  let x : Wide s.X n := ⟨s.o⟩
  have he (g : s.G) : mv g x ≤ mv g s.o / 2 + 1 / 2 := Wide.half s.vertex hn' x (g • x)
  refine ⟨{
    Z := Wide s.X n
    X := M.Node
    H := s.G ⧸ c.K
    Y := c.data.Y
    o := ground x
    base := shadow
    φ := mk' c.K
    π := c.data.π
    ht := c.data.ht
    P := c.tops
    vertex := M.cuts
    vertexY := c.data.vertex
    balls := L.balls c
    proper := c.proper L x
    hyp := c.hyp
    onto := c.data.onto
    proj := c.data.projection
    peaks := c.peaks
    freed := c.freed
    drop := Mesh.drop c.data.lift_ht hd hd' hr
    coarse_bound := Wide.movers u.stage.movers hn''
    kill := fun g z h => quotient_torsion c u hn g z k.hm (h.trans hm)
    torsion := fun a y hy h => c.torsion y a (h.trans_lt hy)
    high := fun y a b _ _ _ hy ha hb => c.commute y a b (ha.trans_lt hy) (hb.trans_lt hy)
    label := fun x a _ _ _ hy ha => c.labelled lab x a (ha.trans_lt hy)
    zero := by rw [c.data.lift_ht, ground_level]
    light := ?_
    move := ?_ }⟩
  · intro g h
    apply quotient_torsion c u hn g x (j := 1) one_pos
    rw [pow_one, Nat.cast_one]; linarith [he g]
  · intro g
    unfold mv
    rw [smul_ground]
    exact (M.ground_dist _ _).trans (he g)

private theorem fill_at (uniform : ∀ {X I : Type} [MetricSpace X] (M : Mesh X I),
    Geometry M → IsDeltaHyperbolic M.Node k.δ)
    (hn : k.δ ≤ n) (hn' : 2 ≤ n) (hn'' : k.A ≤ n) (u : Regular s k)
    (lab : Labelling ν N) (hN : 10 ^ 130 ≤ N) (hm : R ≤ k.m) {d D : ℕ}
    (hd : 204 * k.δ ≤ d) (hd' : d ≤ D) (hr : 102 * k.δ * 2 ^ d ≤ R)
    (hb : 0 ≤ B) (hD : 1000000 * k.δ + 10 * B ≤ D)
    (far : 2000 * k.δ * 2 ^ D * n * k.m ≤ N) : Nonempty (Filling s k ν B R) := by
  have : Nonempty (Wide s.X n) := ⟨⟨s.o⟩⟩
  let M : Mesh (Wide s.X n) (Line s.G (Wide s.X n)) := {
    Y := fun l => l.axis.tube
    depth := D
    vertex := Wide.vertex s.vertex
    inhabited := fun l => l.axis.inhabited (Wide.vertex s.vertex) }
  have : Preserves s.G M := ⟨fun g _ i h => (i.tube_smul g _).mpr h⟩
  have h := Wide.hyp u.hyp hn
  have ac := Wide.movers u.stage.movers hn''
  have geo : Geometry M := by
    refine ⟨h, fun i _ _ _ => i.axis.convex M.vertex h, ?_⟩
    intro i j ne x y p q hx hy hp hq
    exact i.axis.project j.axis M.vertex h ac u.stage.ct (fun e => ne (Line.ext
      (i.axis_eq.symm.trans (e.trans j.axis_eq)))) hx hy hp hq
  have ht : 2 ≤ D := by exact_mod_cast (show (2 : ℝ) ≤ D by linarith [k.hd])
  have L : Capped.Local M :=
    ⟨fun _ => rfl, Wide.balls s.balls, h, Wide.proper s.proper, u.stage.ct, ht⟩
  obtain ⟨c⟩ := Capped.exists_capped u.stage.rig lab hN (uniform M geo) k.hd hb hD
    (fun l _ hg he x => Line.far s.vertex u.hyp k.hd u.drift l lab far hg he x)
  exact build_filling c L u hn hn' hn'' lab hm hd hd' hr

/-- Uniform hyperbolicity for unfilled cones gives the required prime power fillings. -/
public theorem fills_of_uniform (h : UniformCones) : Fills := by
  obtain ⟨δ, hδ, hyp⟩ := h
  obtain ⟨d, hd⟩ := exists_nat_ge (204 * δ)
  let R : ℝ := 102 * δ * 2 ^ d
  have hR : 0 < R := by have hh : 0 < δ := by linarith
                        unfold R; positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (R + 1)
  have hm' : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  let A := 3 + 100 * R + 204 * δ
  let k : Scale := ⟨δ, A, m, hδ, by unfold A; linarith, hm'⟩
  refine ⟨k, R, le_rfl, fun B hB => ?_⟩
  change 102 * δ ≤ B at hB
  obtain ⟨n, hn⟩ := exists_nat_ge (A + δ + 2)
  have hA : 0 ≤ A := k.ha
  have hn' : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D, hD⟩ := exists_nat_ge (1000000 * δ + 10 * B + d)
  have hd' : d ≤ D := by exact_mod_cast (show (d : ℝ) ≤ D by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (2000 * δ * 2 ^ D * n * m)
  refine ⟨max N (10 ^ 130), fun s u ν lab => ?_⟩
  apply fill_at (k := k) (n := n) (d := d) (D := D) hyp (show δ ≤ n by linarith) hn'
    (show A ≤ n by linarith) u lab (le_max_right _ _) (show R ≤ m by linarith) hd hd' le_rfl
    (by linarith) (show 1000000 * δ + 10 * B ≤ D by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact hN.trans (by exact_mod_cast le_max_left N (10 ^ 130))

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
