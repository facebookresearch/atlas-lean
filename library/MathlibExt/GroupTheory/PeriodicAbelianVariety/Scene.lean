/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Lines
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Heredity
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Assembly
import Mathlib.Tactic.Linarith

/-! # Pointed actions supplying the marked groups -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Metric

/-- A discrete action suitable for introducing new power relations. -/
public structure Scene where
  /-- Acting group. -/
  G : Type
  /-- The acting type carries a group structure. -/
  [group : Group G]
  /-- Vertex space of the action. -/
  X : Type
  /-- The vertex space carries a metric. -/
  [metric : MetricSpace X]
  /-- The group acts on the vertices. -/
  [act : MulAction G X]
  /-- The action is isometric. -/
  [iso : IsIsometricSMul G X]
  /-- Base point for measuring displacement. -/
  o : X
  /-- First distinguished group element. -/
  a : G
  /-- Second distinguished group element, not commuting with the first. -/
  b : G
  /-- The two distinguished elements do not commute. -/
  nc : ¬ Commute a b
  /-- The metric has integral distances and integer cuts. -/
  vertex : VertexMetric X
  /-- All closed balls are finite. -/
  balls (x : X) (r : ℝ) : {y : X | dist x y ≤ r}.Finite
  /-- At any vertex, only finitely many elements move it by at most a given bound. -/
  proper : ProperOrbit G X
  /-- The acting group satisfies the rigid prime torsion condition. -/
  prime : PrimeKernel G

attribute [instance] Scene.group Scene.metric Scene.act Scene.iso

/-- Constants shared by all stages of a marked quotient system. -/
public structure Scale where
  /-- Hyperbolicity parameter. -/
  δ : ℝ
  /-- Separation parameter for the short-mover condition. -/
  A : ℝ
  /-- Exponent for the drift condition. -/
  m : ℕ
  /-- The hyperbolicity parameter is at least one. -/
  hd : 1 ≤ δ
  /-- The separation parameter is nonnegative. -/
  ha : 0 ≤ A
  /-- The drift exponent is at least one. -/
  hm : 1 ≤ m

/-- The metric data to re-establish after each step. -/
public structure Regular (s : Scene) (k : Scale) : Prop where
  /-- The scene is hyperbolic with the given parameter. -/
  hyp : IsDeltaHyperbolic s.X k.δ
  /-- The drift condition holds at the given scale. -/
  drift : Drift s.G s.X k.δ k.m
  /-- The short-mover condition holds with threshold `100 * k.δ`. -/
  short : ShortMovers s.G s.X k.A (100 * k.δ)

variable {k : Scale} {s t : Scene} {μ : ℕ → ℕ}

/-- The stage conditions for a regular scene. -/
public theorem Regular.stage (u : Regular s k) : Stage s.G s.X k.δ k.A k.m := by
  have c := central_lines s.vertex u.hyp k.hd u.drift s.proper s.o s.prime
  have rigid := c.rigid s.prime
  exact ⟨s.vertex, u.hyp, k.hd, k.ha, u.short.affine s.vertex u.hyp k.hd k.ha rigid, rigid,
    c.trans, c.reflects s.prime (by decide) (by decide), c.reflects s.prime (by decide) (by decide),
    c.reflects s.prime (by decide) (by decide), c.reflects s.prime (by decide) (by decide), u.drift⟩

/-- Use the ceiling of displacement at the base point as the cost of a marked group. -/
private noncomputable def Scene.marked (s : Scene) : Marked where
  G := s.G
  a := s.a
  b := s.b
  nc := s.nc
  cost g := ⌈mv g s.o⌉₊

/-- Preserve the markings and strictly reduce displacement at the base point for every element
whose image has infinite order. -/
public structure Descent (s t : Scene) (φ : s.G →* t.G) : Prop where
  /-- The map preserves the first distinguished element. -/
  first : φ s.a = t.a
  /-- The map preserves the second distinguished element. -/
  second : φ s.b = t.b
  /-- Displacement at the base point decreases whenever the image has infinite order. -/
  decrease (g : s.G) : ¬ IsOfFinOrder (φ g) → mv (φ g) t.o < mv g s.o

private theorem Descent.advance {φ : s.G →* t.G} (p : Descent s t φ) :
    Nonempty (Advance s.marked t.marked) := by
  refine ⟨⟨φ, p.first, p.second, ?_⟩⟩
  change ∀ g : s.G, IsOfFinOrder (φ g) ∨ t.marked.cost (φ g) < s.marked.cost g
  intro g
  apply or_iff_not_imp_left.mpr
  intro hn
  have h := p.decrease g hn
  obtain ⟨n, en⟩ := s.vertex.integer s.o (g • s.o)
  obtain ⟨m, em⟩ := t.vertex.integer t.o (φ g • t.o)
  change ⌈dist t.o (φ g • t.o)⌉₊ < ⌈dist s.o (g • s.o)⌉₊
  rw [em, en, Nat.ceil_natCast, Nat.ceil_natCast]
  unfold mv at h
  rw [em, en] at h
  exact_mod_cast h

/-- A regular scene in which every entry has large minimum energy. -/
public structure Start (k : Scale) (s : Scene) : Prop where
  /-- The starting scene is regular at the given scale. -/
  regular : Regular s k
  /-- The joint minimum for every entry is at least the cutoff. -/
  large (e : Entry s.G) (x : s.X) (E : ℝ) : Balanced e.x e.y x E → cutoff k.δ k.A ≤ E

/-- A regular stage with all required power tests and a bound on the two distinguished moves. -/
public structure Ready (k : Scale) (μ : ℕ → ℕ) (R : ℝ) (s : Scene) : Prop where
  /-- The current scene is regular at the given scale. -/
  regular : Regular s k
  /-- Its group satisfies the marker conditions for `μ`. -/
  valid : Valid s.G μ
  /-- The first distinguished element moves the base point by at most `R`. -/
  left : mv s.a s.o ≤ R
  /-- The second distinguished element moves the base point by at most `R`. -/
  right : mv s.b s.o ≤ R

/-- A starting scene with bounded marked moves and a descent step preserving readiness at
fixed parameters give a tower. -/
public theorem tower_of_scenes (start : Start k s) {R : ℝ} (ha : mv s.a s.o ≤ R)
    (hb : mv s.b s.o ≤ R)
    (next : ∀ s : Scene, Ready k μ R s →
      ∃ t : Scene, Ready k μ R t ∧ ∃ φ : s.G →* t.G, Descent s t φ) : Nonempty (Tower μ) := by
  have : Nonempty s.X := ⟨s.o⟩
  have h₀ : Ready k μ R s :=
    ⟨start.regular, Valid.initial start.regular.stage start.large, ha, hb⟩
  let V := {u : Scene // Ready k μ R u}
  apply tower_of_step (⟨s, h₀⟩ : V) (fun u => u.val.marked) (fun u => u.property.valid)
  intro u
  obtain ⟨t, ht, φ, hp⟩ := next u.val u.property
  exact ⟨⟨t, ht⟩, hp.advance⟩

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
