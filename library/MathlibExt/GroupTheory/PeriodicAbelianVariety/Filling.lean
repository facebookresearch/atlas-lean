/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Peaks
public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Start
import Mathlib.Tactic.Linarith

/-! # Labelling the short cyclic subgroups in a power quotient -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

/-- Prime labels strictly greater than `N`, invariant under conjugation and equal for
commuting elements of infinite order. -/
public structure Labelling {G : Type} [Group G] (ν : G → ℕ) (N : ℕ) : Prop where
  /-- Every assigned exponent is a prime greater than `N`. -/
  size (g : G) : (ν g).Prime ∧ N < ν g
  /-- Commuting elements of infinite order have equal labels. -/
  commute (g f : G) : ¬ IsOfFinOrder g → ¬ IsOfFinOrder f → Commute g f → ν g = ν f
  /-- Conjugation preserves labels. -/
  conj (g a : G) : ν (a * g * a⁻¹) = ν g

variable {G : Type} [Group G] {μ : ℕ → ℕ} {N : ℕ}

private def Hits (g : G) (i : ℕ) : Prop :=
  ¬ IsOfFinOrder g ∧ ∃ e : Entry G, e.k = i ∧ ¬ IsOfFinOrder e.val ∧ Commute g e.val

private theorem hits_conj {g : G} {i : ℕ} (a : G) (h : Hits g i) : Hits (a * g * a⁻¹) i := by
  obtain ⟨h₁, e, rfl, h₂, he⟩ := h
  let σ := (MulAut.conj a).toMonoidHom
  have hs {b : G} (hb : ¬ IsOfFinOrder b) : ¬ IsOfFinOrder (σ b) := by
    rw [← orderOf_eq_zero_iff, orderOf_injective σ (MulAut.conj a).injective]
    exact orderOf_eq_zero hb
  have hn : ¬ Commute (σ e.x) (σ e.y) := by
    intro hm
    apply e.nc
    change e.x * e.y = e.y * e.x
    apply (MulAut.conj a).injective
    change σ _ = σ _
    rw [map_mul, map_mul]; exact hm.eq
  have hz : σ e.z = 1 ∨ σ e.z = σ e.y := by
    rcases e.tail with H | H
    · left; rw [H, map_one]
    · right; rw [H]
  let e' : Entry G := ⟨σ e.x, σ e.y, σ e.z, e.k, hn, e.low, e.high, hz⟩
  have hv : e'.val = σ e.val := (map_marker σ _ _ _ _).symm
  exact ⟨hs h₁, e', rfl, hv.symm ▸ hs h₂, hv.symm ▸ he.map σ⟩

private theorem hits_move (c : RigidCentre G) {g f : G} {i : ℕ}
    (hf : ¬ IsOfFinOrder f) (hc : Commute f g) (hg : Hits g i) : Hits f i := by
  obtain ⟨hn, e, hk, ht, hm⟩ := hg
  have hne : g ≠ 1 := fun h => hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by rwa [pow_one]⟩)
  exact ⟨hf, e, hk, ht, c _ _ _ hne hc hm⟩

private theorem Valid.labelling (p : Valid G μ) (c : RigidCentre G)
    (hm : ∀ i, (μ i).Prime ∧ N < μ i) :
    ∃ ν : G → ℕ, Labelling ν N ∧ ∀ e : Entry G, ¬ IsOfFinOrder e.val → ν e.val = μ e.k := by
  classical
  let ix (g : G) := if h : ∃ i, Hits g i then Nat.find h else 0
  have eq (g f : G) (hh : ∀ i, Hits g i ↔ Hits f i) : ix g = ix f := by
    have he : Hits g = Hits f := funext fun i => propext (hh i)
    unfold ix
    rw [he]
  refine ⟨μ ∘ ix, ⟨fun g => hm (ix g), ?_, ?_⟩, ?_⟩
  · intro g f hg hf hc
    exact congrArg μ (eq g f fun _ => ⟨hits_move c hf hc.symm, hits_move c hg hc⟩)
  · intro g a
    apply congrArg μ
    apply eq
    intro i
    exact ⟨fun h => by simpa [mul_assoc] using hits_conj a⁻¹ h, hits_conj a⟩
  · intro e he
    apply congrArg μ
    have hx : ∃ i, Hits e.val i := ⟨e.k, he, e, rfl, he, Commute.refl _⟩
    have hh : Hits e.val (ix e.val) := by unfold ix; rw [dite_eq_left hx]; exact Nat.find_spec hx
    obtain ⟨_, d, hk, hd, hc⟩ := hh
    exact hk.symm.trans (p.separate d e hd he hc.symm)

/-- Metric and group data supplied by a power filling, independent of the test words. -/
public structure Filling (s : Scene) (k : Scale) (ν : s.G → ℕ) (B R : ℝ) where
  /-- Base space in which the mover bound is tested. -/
  Z : Type
  /-- The base space carries a metric. -/
  [coarse : MetricSpace Z]
  /-- The original group acts on the base space. -/
  [actZ : MulAction s.G Z]
  /-- Vertex space before taking the quotient. -/
  X : Type
  /-- The space before projection carries a metric. -/
  [cone : MetricSpace X]
  /-- The original group acts on the space before projection. -/
  [actX : MulAction s.G X]
  /-- The action before projection is isometric. -/
  [isoX : IsIsometricSMul s.G X]
  /-- Group acting on the quotient. -/
  H : Type
  /-- The acting type after projection carries a group structure. -/
  [group : Group H]
  /-- Vertex space after taking the quotient. -/
  Y : Type
  /-- The quotient vertex space carries a metric. -/
  [metric : MetricSpace Y]
  /-- The quotient group acts on the quotient vertex space. -/
  [actY : MulAction H Y]
  /-- The quotient action is isometric. -/
  [isoY : IsIsometricSMul H Y]
  /-- Vertex projecting to height zero. -/
  o : X
  /-- Map from the vertex space to the base. -/
  base : X → Z
  /-- Homomorphism between the acting groups. -/
  φ : s.G →* H
  /-- Projection to the quotient vertex space. -/
  π : X → Y
  /-- Height on the quotient. -/
  ht : Y → ℝ
  /-- Set of peaks in the quotient. -/
  P : Set Y
  /-- The original vertex space has integral distances and integer cuts. -/
  vertex : VertexMetric X
  /-- The quotient vertex space has integral distances and integer cuts. -/
  vertexY : VertexMetric Y
  /-- Closed balls in the quotient are finite. -/
  balls (y : Y) (r : ℝ) : {z : Y | dist y z ≤ r}.Finite
  /-- The quotient action has proper orbits. -/
  proper : ProperOrbit H Y
  /-- The quotient is hyperbolic with parameter `k.δ`. -/
  hyp : Metric.IsDeltaHyperbolic Y k.δ
  /-- The vertex map is surjective. -/
  onto : Function.Surjective π
  /-- The homomorphism and vertex map satisfy the projection conditions at budget `B`. -/
  proj : Projection φ π ht B
  /-- The peak set has the prescribed separation and stabiliser properties. -/
  peaks : Peaks H ht k.δ B P
  /-- Nonidentity torsion elements move vertices above projected height `B` by more than `B`. -/
  freed : FreeTop s.G π ht B
  /-- Low vertices satisfy the distance and movement bounds relative to the base. -/
  drop : Drop π ht base s.G k.δ R
  /-- The base action satisfies the affine mover bound with additive constant three. -/
  coarse_bound : Movers s.G Z 3
  /-- A base move of at most `R` by the `k.m`th power entails finite order of the image. -/
  kill (g : s.G) (z : Z) : mv (g ^ k.m) z ≤ R → IsOfFinOrder (φ g)
  /-- Above height `50 * k.δ`, movers of size at most `50 * k.δ` have finite order. -/
  torsion (a : H) (y : Y) : 50 * k.δ < ht y → mv a y ≤ 50 * k.δ → IsOfFinOrder a
  /-- For `0 ≤ r ≤ B`, moves of size at most `r` at a common point above height `r` commute. -/
  high (y : Y) (a b : H) (r : ℝ) : 0 ≤ r → r ≤ B → r < ht y →
    mv a y ≤ r → mv b y ≤ r → Commute a b
  /-- Under the stated height and move bounds, `a ≠ 1` has infinite order and `φ a ^ ν a = 1`. -/
  label (x : X) (a : s.G) (r : ℝ) : 0 ≤ r → r ≤ B → r < ht (π x) → mv a x ≤ r → a ≠ 1 →
    ¬ IsOfFinOrder a ∧ φ a ^ ν a = 1
  /-- The distinguished vertex projects to height zero. -/
  zero : ht (π o) = 0
  /-- A move of at most one at the old base point gives a finite-order image. -/
  light (g : s.G) : mv g s.o ≤ 1 → IsOfFinOrder (φ g)
  /-- The new move at `o` is at most half the old base-point move plus one half. -/
  move (g : s.G) : mv g o ≤ mv g s.o / 2 + 1 / 2

attribute [instance] Filling.coarse Filling.actZ Filling.cone Filling.actX Filling.isoX
  Filling.group Filling.metric Filling.actY Filling.isoY

namespace Filling

variable {s : Scene} {k : Scale} {ν : s.G → ℕ} {B R D : ℝ}
  (F : Filling s k ν B R)

private theorem caps (u : Valid s.G μ)
    (hl : ∀ e : Entry s.G, ¬ IsOfFinOrder e.val → ν e.val = μ e.k)
    {r : ℝ} (hr : 0 ≤ r) (hb : r ≤ B) : Caps F.φ F.π F.ht r μ := by
  refine ⟨F.onto, fun y a b => F.high y a b r hr hb, ?_⟩
  intro x e hx he
  have hn : e.val ≠ 1 := fun h => u.noncommuting e (by rw [h]; exact Commute.one_left _)
  obtain ⟨hi, hp⟩ := F.label x e.val r hr hb hx he hn
  rwa [hl e hi] at hp

include F in
/-- A filling yields a ready successor and marked descent under the stated readiness, label,
scale and budget hypotheses. -/
private theorem next (hB : 102 * k.δ ≤ B) (hA : 3 + 100 * R + 204 * k.δ ≤ k.A)
    (bd : Budget k.δ k.A k.m B) (hD : 1 ≤ D) (hb : 2 * D ≤ B)
    (u : Ready k μ D s) (hl : ∀ e : Entry s.G, ¬ IsOfFinOrder e.val → ν e.val = μ e.k) :
    ∃ t : Scene, Ready k μ D t ∧ ∃ φ : s.G →* t.G, Descent s t φ := by
  have : Nonempty F.Y := ⟨F.π F.o⟩
  have h₁ := F.move s.a
  have h₂ := F.move s.b
  have h₃ := k.hd
  have h₄ := u.left
  have h₅ := u.right
  have hn : ¬ Commute (F.φ s.a) (F.φ s.b) := by
    intro hc
    exact s.nc (F.proj.lift_commute (o := F.o) (by rw [F.zero]; linarith) bd.pos
      (by linarith) (by linarith) hc)
  have pk := F.proj.prime_kernel s.prime F.onto F.peaks F.freed F.vertex F.vertexY F.hyp k.hd
    (by linarith)
  let t : Scene := {
    G := F.H, X := F.Y, o := F.π F.o, a := F.φ s.a, b := F.φ s.b, nc := hn
    vertex := F.vertexY, balls := F.balls, proper := F.proper, prime := pk }
  have dr := F.proj.base_drift F.onto F.drop F.vertexY F.hyp k.hd hB k.hm F.torsion F.kill
  have sh := F.proj.short_movers (F.caps u.valid hl (by linarith) hB) F.drop F.vertex
    F.hyp k.hd hB F.coarse_bound hA
  have reg : Regular t k := ⟨F.hyp, dr, sh⟩
  have low (g : s.G) : mv (F.φ g) (F.π F.o) ≤ mv g s.o / 2 + 1/2 := by
    unfold mv; rw [← F.proj.equivariant]; exact (F.proj.short _ _).trans (F.move g)
  refine ⟨t, ⟨reg, ?_, ?_, ?_⟩, F.φ, rfl, rfl, ?_⟩
  · have : Nonempty t.X := ⟨t.o⟩
    exact u.valid.step reg.stage F.proj (F.caps u.valid hl bd.pos le_rfl) bd
  · exact (low s.a).trans (by linarith)
  · exact (low s.b).trans (by linarith)
  · intro g hg
    have hgt : 1 < mv g s.o := lt_of_not_ge fun h => hg (F.light g h)
    exact (low g).trans_lt (by linarith)

end Filling

/-- A uniform family of geometric power fillings. -/
@[expose] public def Fills : Prop :=
  ∃ (k : Scale) (R : ℝ), 3 + 100 * R + 204 * k.δ ≤ k.A ∧
    ∀ B : ℝ, 102 * k.δ ≤ B → ∃ N : ℕ, ∀ (s : Scene), Regular s k →
      ∀ ν : s.G → ℕ, Labelling ν N → Nonempty (Filling s k ν B R)

/-- Uniform geometric fillings supply quotient towers for all sufficiently large prime labels. -/
public theorem supply_of_fills (h : Fills) : Supply := by
  obtain ⟨k, R, hA, h⟩ := h
  obtain ⟨s, hs⟩ := exists_start k
  obtain ⟨b, hb⟩ := exists_budget k.δ k.A k.m
  let D := max 1 (max (mv s.a s.o) (mv s.b s.o))
  let B := max (max b (102 * k.δ)) (2 * D)
  have hb' : max b (102 * k.δ) ≤ B := le_max_left _ _
  have hB := (le_max_right _ _).trans hb'
  have h₀ := (le_max_left _ _).trans hb'
  have bd : Budget k.δ k.A k.m B :=
    ⟨hb.pos.trans h₀, hb.centre.trans h₀, hb.cell.trans (by linarith),
      hb.marker.trans (by linarith)⟩
  obtain ⟨N, hf⟩ := h B hB
  refine ⟨N, fun μ hm => tower_of_scenes hs (R := D) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) ?_⟩
  intro u hu
  obtain ⟨ν, hν, hμ⟩ := hu.valid.labelling hu.regular.stage.ct hm
  obtain ⟨F⟩ := hf u hu.regular ν hν
  exact F.next hB hA bd (le_max_left _ _) (le_max_right _ _) hu hμ

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
