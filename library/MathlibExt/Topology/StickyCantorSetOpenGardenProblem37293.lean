/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
import MathlibExt.Topology.DescriptiveSetTheory.CantorSpaceCharacterization

/-!
# Sticky Cantor sets exist in every dimension at least four

A Cantor set in `ℝ^d` is sticky if no sufficiently small ambient isotopy of `ℝ^d` carries it off
itself. This module defines sticky subsets of `ℝ^d` and proves that sticky Cantor sets exist in
`ℝ^d` for every `d ≥ 4`.

## Main definitions

* `MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted.IsSticky`: a subset of `ℝ^d` is
  sticky if, for some `ε > 0`, no ambient isotopy which starts at the identity and moves every point
  by less than `ε` at every time carries it off itself.
* `MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted.existsStickyCantorSet`: for every
  `d ≥ 4` some subset of `ℝ^d` homeomorphic to `ℕ → Bool` is sticky.

## Main results

* `MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted.existsStickyCantorSet_holds`:
  the statement `existsStickyCantorSet` of the same namespace holds.

## Outline of the proof

The Cantor set is an intersection of nested finite families of thin tubes `S × [-1, 1]²` around
embedded spheres `S` of codimension two. A tube is refined by two tubes inside it that hook each
other along the equator of `S`. Folding the sphere along suitable equators makes all the tubes
small. The sticky set is the union of this Cantor set and a congruent copy, placed so that the two
round tubes at the start cross transversally at a point. If a small motion moved the copy off the
original, then two finite families of `M` tubes each would be disjoint. Cocycles at a small scale
with coefficients modulo two serve as cohomology. The vanishing of `H¹` on the core sphere and
`H²` on the
tube complement gives a cocycle with values in the unitriangular matrices on the complement of
the tubes, whose
superdiagonal entries are dual to the tubes. The hooks make the meridian of each round tube an
iterated commutator, with one nonzero entry above the diagonal in its own window of matrix indices
and equal to the identity in the other window. The two meridians lie on a torus and commute, but
such matrices do not. The proof only uses
the final homeomorphism of the isotopy.

Source: Open Problem Garden, Sticky Cantor sets (node 37293; posted by porton),
http://www.openproblemgarden.org/op/sticky_cantor_sets. UnsolvedMath record UM-00003422
(`OPG-37293`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Resolution: V. Krushkal, Sticky Cantor sets in ℝ^d, J. Topol. Anal. 10 (2018), 477-482;
arXiv:1602.01035, Theorem 1.
-/

@[expose] public section

namespace MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted

/-- A subset `C` of `ℝ^d` is sticky (Krushkal): for some `ε > 0`, no ambient isotopy of `ℝ^d` that
starts at the identity and moves every point by less than `ε` at every time carries `C` off
itself. -/
def IsSticky {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ ε > (0 : ℝ), ∀ H : unitInterval → (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)),
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × unitInterval => H p.2 p.1) →
      H 0 = Homeomorph.refl _ → (∀ t x, dist (H t x) x < ε) → (H 1 '' C ∩ C).Nonempty

/-- Sticky Cantor sets exist in `ℝ^d` for every `d ≥ 4`: a subset homeomorphic to the Cantor space
`ℕ → Bool` that is sticky. -/
def existsStickyCantorSet : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ C : Set (EuclideanSpace ℝ (Fin d)), Nonempty (C ≃ₜ (ℕ → Bool)) ∧ IsSticky C

end MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted

end

noncomputable section

namespace MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted

namespace StickyCochain
open Set

variable {α β : Type*} [MetricSpace α] [MetricSpace β]

/-- one-cocycles at scale `δ` on `X` with values in a group -/
private def ZG {G : Type*} [Group G] (X : Set α) (δ : ℝ) (r : α → α → G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y < δ → dist y z < δ → dist x z < δ → r x z = r x y * r y z

/-- one-cocycles at scale `δ` on `X` with coefficients modulo two -/
private def Z1 (X : Set α) (δ : ℝ) (a : α → α → ZMod 2) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y < δ → dist y z < δ → dist x z < δ → a x z = a x y + a y z

/-- two-cocycles at scale `δ` on `X` with coefficients modulo two -/
private def Z2 (X : Set α) (δ : ℝ) (c : α → α → α → ZMod 2) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ∀ w ∈ X, dist x y < δ → dist x z < δ → dist x w < δ →
    dist y z < δ → dist y w < δ → dist z w < δ →
    c y z w + c x z w + c x y w + c x y z = 0

/-- the coboundary of a one-cochain -/
private def d1 (b : α → α → ZMod 2) (x y z : α) : ZMod 2 := b x y + b y z + b x z

/-- `c = c' + d b` on `X` at scale `δ` -/
private def Coh2 (X : Set α) (δ : ℝ) (c c' : α → α → α → ZMod 2) (b : α → α → ZMod 2) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y < δ → dist y z < δ → dist x z < δ →
    c x y z = c' x y z + d1 b x y z

/-- every one-cocycle on `X` is a coboundary at a smaller scale -/
private def H1z (X : Set α) : Prop := ∀ δ > 0, ∀ a, Z1 X δ a → ∃ δ' > 0, ∃ f : α → ZMod 2,
  ∀ x ∈ X, ∀ y ∈ X, dist x y < δ' → a x y = f x + f y

/-- every two-cocycle on `X` is a coboundary at a smaller scale -/
private def H2z (X : Set α) : Prop := ∀ δ > 0, ∀ c, Z2 X δ c → ∃ δ' > 0, ∃ b, Coh2 X δ' c 0 b

/-- every two-cocycle on `P` is, at a smaller scale, cohomologous to one which extends to `B` -/
private def S2 (P B : Set α) : Prop := ∀ δ > 0, ∀ c, Z2 P δ c → ∃ δ' > 0, ∃ c' b,
  Z2 B δ' c' ∧ Coh2 P δ' c c' b

private theorem ZG.mono {G : Type*} [Group G] {X Y : Set α} {δ δ' : ℝ} {r : α → α → G}
    (h : ZG X δ r)
    (hY : Y ⊆ X) (hd : δ' ≤ δ) : ZG Y δ' r := fun x hx y hy z hz h1 h2 h3 =>
  h x (hY hx) y (hY hy) z (hY hz) (h1.trans_le hd) (h2.trans_le hd) (h3.trans_le hd)

private theorem Z1.mono {X Y : Set α} {δ δ' : ℝ} {r : α → α → ZMod 2} (h : Z1 X δ r)
    (hY : Y ⊆ X) (hd : δ' ≤ δ) : Z1 Y δ' r := fun x hx y hy z hz h1 h2 h3 =>
  h x (hY hx) y (hY hy) z (hY hz) (h1.trans_le hd) (h2.trans_le hd) (h3.trans_le hd)

private theorem Z2.mono {X Y : Set α} {δ δ' : ℝ} {c : α → α → α → ZMod 2} (h : Z2 X δ c)
    (hY : Y ⊆ X) (hd : δ' ≤ δ) : Z2 Y δ' c := fun x hx y hy z hz w hw h1 h2 h3 h4 h5 h6 =>
  h x (hY hx) y (hY hy) z (hY hz) w (hY hw) (h1.trans_le hd) (h2.trans_le hd) (h3.trans_le hd)
    (h4.trans_le hd) (h5.trans_le hd) (h6.trans_le hd)

private theorem Coh2.mono {X Y : Set α} {δ δ' : ℝ} {c c' : α → α → α → ZMod 2} {b}
    (h : Coh2 X δ c c' b)
    (hY : Y ⊆ X) (hd : δ' ≤ δ) : Coh2 Y δ' c c' b := fun x hx y hy z hz h1 h2 h3 =>
  h x (hY hx) y (hY hy) z (hY hz) (h1.trans_le hd) (h2.trans_le hd) (h3.trans_le hd)

private theorem Z1.toZG {X : Set α} {δ : ℝ} {a : α → α → ZMod 2} (h : Z1 X δ a) :
    ZG X δ (fun x y => Multiplicative.ofAdd (a x y)) := fun x hx y hy z hz h1 h2 h3 => by
  simp only [← ofAdd_add, h x hx y hy z hz h1 h2 h3]

private theorem ucont {K : Set β} (hK : IsCompact K) {f : β → α} (hf : ContinuousOn f K) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ p ∈ K, ∀ q ∈ K, dist p q < η → dist (f p) (f q) < ε := by
  obtain ⟨η, h0, h⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hf) ε hε
  exact ⟨η, h0, fun p hp q hq hd => h p hp q hq hd⟩

/-- close maps induce cohomologous pull-backs -/
private theorem step2 {X : Set α} {Y : Set β} {δ η : ℝ} {c : α → α → α → ZMod 2} (hc : Z2 X δ c)
    {f g : β → α} (hf : ∀ x ∈ Y, f x ∈ X) (hg : ∀ x ∈ Y, g x ∈ X)
    (h1 : ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → dist (f x) (f y) < δ)
    (h2 : ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → dist (g x) (g y) < δ)
    (h3 : ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → dist (f x) (g y) < δ) (hη : 0 < η) :
    Coh2 Y η (fun x y z => c (g x) (g y) (g z)) (fun x y z => c (f x) (f y) (f z))
      (fun x y => c (f x) (f y) (g y) + c (f x) (g x) (g y)) := by
  intro x hx y hy z hz hxy hyz hxz
  have e (u) (hu : u ∈ Y) : dist (f u) (g u) < δ := h3 u hu u hu (by simpa using hη)
  have a1 := hc (f x) (hf x hx) (f y) (hf y hy) (f z) (hf z hz) (g z) (hg z hz)
    (h1 x hx y hy hxy) (h1 x hx z hz hxz) (h3 x hx z hz hxz) (h1 y hy z hz hyz)
    (h3 y hy z hz hyz) (e z hz)
  have a2 := hc (f x) (hf x hx) (f y) (hf y hy) (g y) (hg y hy) (g z) (hg z hz)
    (h1 x hx y hy hxy) (h3 x hx y hy hxy) (h3 x hx z hz hxz) (e y hy)
    (h3 y hy z hz hyz) (h2 y hy z hz hyz)
  have a3 := hc (f x) (hf x hx) (g x) (hg x hx) (g y) (hg y hy) (g z) (hg z hz)
    (e x hx) (h3 x hx y hy hxy) (h3 x hx z hz hxz) (h2 x hx y hy hxy)
    (h2 x hx z hz hxz) (h2 y hy z hz hyz)
  simp only [d1]
  grind

private theorem stepG {G : Type*} [Group G] {X : Set α} {Y : Set β} {δ η : ℝ} {r : α → α → G}
    (hc : ZG X δ r)
    {f g : β → α} (hf : ∀ x ∈ Y, f x ∈ X) (hg : ∀ x ∈ Y, g x ∈ X)
    (h1 : ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → dist (f x) (f y) < δ)
    (h2 : ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → dist (g x) (g y) < δ)
    (h3 : ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → dist (f x) (g y) < δ) (hη : 0 < η) :
    ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η →
      r (g x) (g y) = (r (f x) (g x))⁻¹ * r (f x) (f y) * r (f y) (g y) := by
  intro x hx y hy hxy
  have e (u) (hu : u ∈ Y) : dist (f u) (g u) < δ := h3 u hu u hu (by simpa using hη)
  have a1 := hc (f x) (hf x hx) (g x) (hg x hx) (g y) (hg y hy) (e x hx) (h2 x hx y hy hxy)
    (h3 x hx y hy hxy)
  have a2 := hc (f x) (hf x hx) (f y) (hf y hy) (g y) (hg y hy) (h1 x hx y hy hxy) (e y hy)
    (h3 x hx y hy hxy)
  rw [mul_assoc, ← a2, a1]; group

private theorem hty2 {X : Set α} {Y : Set β} (hY : IsCompact Y) {Φ : ℝ × β → α}
    (hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Y)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, Φ (t, y) ∈ X)
    {δ : ℝ} (hδ : 0 < δ) {c} (hc : Z2 X δ c) : ∃ η > 0, ∃ b,
      Coh2 Y η (fun x y z => c (Φ (1, x)) (Φ (1, y)) (Φ (1, z)))
        (fun x y z => c (Φ (0, x)) (Φ (0, y)) (Φ (0, z))) b := by
  obtain ⟨η, h0, h⟩ := ucont (isCompact_Icc.prod hY) hΦ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have key : ∀ k : ℕ, k ≤ n → ∃ b, Coh2 Y η
      (fun x y z => c (Φ (k / n, x)) (Φ (k / n, y)) (Φ (k / n, z)))
        (fun x y z => c (Φ (0, x)) (Φ (0, y)) (Φ (0, z))) b := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun x _ y _ z _ _ _ _ => by simp [d1]⟩
    | succ k ih =>
      intro hk
      obtain ⟨b, hb⟩ := ih (by omega)
      have hk' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
      have m1 : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hn0]; linarith⟩
      have m2 : ((k + 1 : ℕ) : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hn0]; push_cast; linarith⟩
      have hd : dist ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) < η := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn0]
        push_cast
        rw [show (k : ℝ) - (k + 1) = -1 by ring, abs_neg, abs_one]
        rwa [div_lt_comm₀ hn0 h0]
      have s := step2 (Y := Y) (η := η) hc (f := fun x => Φ (k / n, x))
        (g := fun x => Φ (((k + 1 : ℕ) : ℝ) / n, x))
        (fun x hx => hm _ m1 x hx) (fun x hx => hm _ m2 x hx)
        (fun x hx y hy hxy => h _ ⟨m1, hx⟩ _ ⟨m1, hy⟩ (by simp [Prod.dist_eq, hxy]))
        (fun x hx y hy hxy => h _ ⟨m2, hx⟩ _ ⟨m2, hy⟩ (by simp [Prod.dist_eq, hxy]))
        (fun x hx y hy hxy => h _ ⟨m1, hx⟩ _ ⟨m2, hy⟩ (by
          rw [Prod.dist_eq]; exact max_lt hd hxy)) h0
      refine ⟨fun x y => (c (Φ (k / n, x)) (Φ (k / n, y)) (Φ (((k + 1 : ℕ) : ℝ) / n, y)) +
        c (Φ (k / n, x)) (Φ (((k + 1 : ℕ) : ℝ) / n, x)) (Φ (((k + 1 : ℕ) : ℝ) / n, y))) + b x y,
        fun x hx y hy z hz h1 h2 h3 => ?_⟩
      have e1 := s x hx y hy z hz h1 h2 h3
      have e2 := hb x hx y hy z hz h1 h2 h3
      dsimp only at e1 e2 ⊢
      rw [e1, e2]; simp only [d1]; ring
  obtain ⟨b, hb⟩ := key n le_rfl
  exact ⟨η, h0, b, by simpa [div_self hn0.ne'] using hb⟩

private theorem htyG {G : Type*} [Group G] {X : Set α} {Y : Set β} (hY : IsCompact Y)
    {Φ : ℝ × β → α}
    (hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Y)) (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, Φ (t, y) ∈ X)
    {δ : ℝ} (hδ : 0 < δ) {r : α → α → G} (hc : ZG X δ r) : ∃ η > 0, ∃ b : β → G,
      ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η →
        r (Φ (1, x)) (Φ (1, y)) = (b x)⁻¹ * r (Φ (0, x)) (Φ (0, y)) * b y := by
  obtain ⟨η, h0, h⟩ := ucont (isCompact_Icc.prod hY) hΦ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have key : ∀ k : ℕ, k ≤ n → ∃ b : β → G, ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η →
        r (Φ (k / n, x)) (Φ (k / n, y)) = (b x)⁻¹ * r (Φ (0, x)) (Φ (0, y)) * b y := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨1, fun x _ y _ _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨b, hb⟩ := ih (by omega)
      have hk' : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
      have m1 : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hn0]; linarith⟩
      have m2 : ((k + 1 : ℕ) : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one hn0]; push_cast; linarith⟩
      have hd : dist ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) < η := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn0]
        push_cast
        rw [show (k : ℝ) - (k + 1) = -1 by ring, abs_neg, abs_one]
        rwa [div_lt_comm₀ hn0 h0]
      have s := stepG (Y := Y) (η := η) hc (f := fun x => Φ (k / n, x))
        (g := fun x => Φ (((k + 1 : ℕ) : ℝ) / n, x))
        (fun x hx => hm _ m1 x hx) (fun x hx => hm _ m2 x hx)
        (fun x hx y hy hxy => h _ ⟨m1, hx⟩ _ ⟨m1, hy⟩ (by simp [Prod.dist_eq, hxy]))
        (fun x hx y hy hxy => h _ ⟨m2, hx⟩ _ ⟨m2, hy⟩ (by simp [Prod.dist_eq, hxy]))
        (fun x hx y hy hxy => h _ ⟨m1, hx⟩ _ ⟨m2, hy⟩ (by
          rw [Prod.dist_eq]; exact max_lt hd hxy)) h0
      refine ⟨fun x => b x * r (Φ (k / n, x)) (Φ (((k + 1 : ℕ) : ℝ) / n, x)),
        fun x hx y hy h1 => ?_⟩
      rw [s x hx y hy h1, hb x hx y hy h1]; group
  obtain ⟨b, hb⟩ := key n le_rfl
  exact ⟨η, h0, b, by simpa [div_self hn0.ne'] using hb⟩

/-- contraction of `Y` in itself -/
private def Contr (Y : Set α) : Prop := ∃ (Φ : ℝ × α → α) (p : α), ContinuousOn Φ (Icc 0 1 ×ˢ Y) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Y, Φ (t, y) ∈ Y) ∧ (∀ y ∈ Y, Φ (1, y) = y) ∧ (∀ y ∈ Y, Φ (0, y) = p)

private theorem Contr.trivG {G : Type*} [Group G] {Y : Set α} (h : Contr Y) (hY : IsCompact Y)
    {δ : ℝ}
    (hδ : 0 < δ) {r : α → α → G} (hc : ZG Y δ r) : ∃ η > 0, ∃ F : α → G,
      ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → r x y = (F x)⁻¹ * F y := by
  obtain ⟨Φ, p, h1, h2, h3, h4⟩ := h
  obtain ⟨η, h0, b, hb⟩ := htyG hY h1 h2 hδ hc
  refine ⟨η, h0, b, fun x hx y hy hd => ?_⟩
  have := hb x hx y hy hd
  have hp : p ∈ Y := h4 x hx ▸ h2 0 (by simp) x hx
  have e := hc p hp p hp p hp (by simpa) (by simpa) (by simpa)
  have e' : r p p = 1 := by simpa using e
  rw [h3 x hx, h3 y hy, h4 x hx, h4 y hy, e'] at this
  simpa using this

private theorem Contr.h1z {Y : Set α} (h : Contr Y) (hY : IsCompact Y) : H1z Y := by
  intro δ hδ a ha
  obtain ⟨η, h0, F, hF⟩ := h.trivG hY hδ ha.toZG
  refine ⟨η, h0, fun x => (F x).toAdd, fun x hx y hy hd => ?_⟩
  have := congrArg Multiplicative.toAdd (hF x hx y hy hd)
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv] at this
  rw [this]; grind

private theorem Contr.h2z {Y : Set α} (h : Contr Y) (hY : IsCompact Y) : H2z Y := by
  obtain ⟨Φ, p, h1, h2, h3, h4⟩ := h
  intro δ hδ c hc
  obtain ⟨η, h0, b, hb⟩ := hty2 hY h1 h2 hδ hc
  refine ⟨η, h0, fun x y => b x y + c p p p, fun x hx y hy z hz e1 e2 e3 => ?_⟩
  have := hb x hx y hy z hz e1 e2 e3
  simp only [h3 x hx, h3 y hy, h3 z hz, h4 x hx, h4 y hy, h4 z hz] at this
  rw [this]; simp only [d1, Pi.zero_apply]; grind

private theorem glue {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : α → α, ∃ η > 0, (∀ x ∈ A, r x ∈ A) ∧ (∀ x ∈ B, r x ∈ B) ∧ (∀ x, dist (r x) x < δ) ∧
      ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, dist x y < η → r x ∉ B → r y ∈ A := by
  classical
  have key : ∃ η > 0, ∀ x ∈ A, ∀ y ∈ B, dist x y < η → ∃ p ∈ A ∩ B, dist p x < δ := by
    by_contra hcon
    push Not at hcon
    choose! u hu v hv huv hp using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨a, ha, φ, hφ, hlim⟩ := hA.tendsto_subseq hu
    have hv' : Filter.Tendsto (v ∘ φ) Filter.atTop (nhds a) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim (ε / 2) (by positivity)
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
      refine ⟨max N M, fun n hn => ?_⟩
      have e1 := hN n (le_of_max_le_left hn)
      have e2 := huv (φ n)
      have e3 : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
        have : (M : ℝ) ≤ φ n := by exact_mod_cast (le_of_max_le_right hn).trans (hφ.id_le n)
        gcongr
      have := dist_triangle_left (v (φ n)) a (u (φ n))
      simp only [Function.comp] at e1 ⊢
      linarith
    have haB : a ∈ B := hB.isClosed.mem_of_tendsto hv' (Filter.Eventually.of_forall fun n => hv _)
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 hlim) δ hδ).exists
    have := hp (φ n) a ⟨ha, haB⟩
    rw [dist_comm] at hn
    exact absurd hn (not_lt.2 this)
  obtain ⟨η, h0, hη⟩ := key
  refine ⟨fun x => if h : ∃ p ∈ A ∩ B, dist p x < δ then h.choose else x, η, h0, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    split_ifs with h
    · exact h.choose_spec.1.1
    · exact hx
  · intro x hx
    dsimp only
    split_ifs with h
    · exact h.choose_spec.1.2
    · exact hx
  · intro x
    dsimp only
    split_ifs with h
    · exact h.choose_spec.2
    · simpa using hδ
  · intro x hx y hy hxy hrx
    dsimp only at hrx ⊢
    split_ifs with h
    · exact h.choose_spec.1.1
    · by_cases hyA : y ∈ A
      · exact hyA
      · have hyB : y ∈ B := hy.resolve_left hyA
        split_ifs at hrx with h'
        · exact absurd h'.choose_spec.1.2 hrx
        · have hxA : x ∈ A := hx.resolve_right hrx
          exact absurd (hη x hxA y hyB hxy) h'

private theorem close_r {r : α → α} {δ : ℝ} (hr : ∀ x, dist (r x) x < δ / 3) {x y : α}
    (h : dist x y < δ / 3) :
    dist (r x) (r y) < δ ∧ dist x (r y) < δ ∧ dist x y < δ := by
  have h1 := hr x
  have h2 := hr y
  have h3 := dist_triangle4 (r x) x y (r y)
  have h4 := dist_triangle x y (r y)
  have h5 : 0 ≤ dist (r x) x := dist_nonneg
  rw [dist_comm y (r y)] at h3 h4
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem locconst {S : Set α} (hS : IsPreconnected S) {γ : Type*} {f : α → γ} {δ : ℝ}
    (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → f x = f y) : ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  intro x hx y hy
  have hU : IsOpen (⋃ z ∈ {z ∈ S | f z = f x}, Metric.ball z δ) :=
    isOpen_biUnion fun z _ => Metric.isOpen_ball
  have hV : IsOpen (⋃ z ∈ {z ∈ S | f z ≠ f x}, Metric.ball z δ) :=
    isOpen_biUnion fun z _ => Metric.isOpen_ball
  by_contra hne
  obtain ⟨w, hw, hw1, hw2⟩ := hS _ _ hU hV (fun z hz => by
    by_cases hz' : f z = f x
    · exact Or.inl (mem_biUnion (show z ∈ {z ∈ S | f z = f x} from ⟨hz, hz'⟩)
        (Metric.mem_ball_self hδ))
    · exact Or.inr (mem_biUnion (show z ∈ {z ∈ S | f z ≠ f x} from ⟨hz, hz'⟩)
        (Metric.mem_ball_self hδ)))
    ⟨x, hx, mem_biUnion (show x ∈ {z ∈ S | f z = f x} from ⟨hx, rfl⟩) (Metric.mem_ball_self hδ)⟩
    ⟨y, hy, mem_biUnion (show y ∈ {z ∈ S | f z ≠ f x} from ⟨hy, fun h => hne h.symm⟩)
      (Metric.mem_ball_self hδ)⟩
  simp only [mem_iUnion, mem_ofPred_eq, Metric.mem_ball] at hw1 hw2
  obtain ⟨u, ⟨hu, hu'⟩, hu2⟩ := hw1
  obtain ⟨v, ⟨hv, hv'⟩, hv2⟩ := hw2
  exact hv' ((h w hw v hv hv2).symm.trans ((h w hw u hu hu2).trans hu'))

/-- Mayer-Vietoris: degree one vanishing -/
private theorem mvH1a {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) (h1 : H1z A) (h2 : H1z B)
    (h0 : IsPreconnected (A ∩ B)) : H1z (A ∪ B) := by
  classical
  intro δ hδ a ha
  obtain ⟨δ₁, d1p, f, hf⟩ := h1 δ hδ a (ha.mono subset_union_left le_rfl)
  obtain ⟨δ₂, d2p, g, hg⟩ := h2 δ hδ a (ha.mono subset_union_right le_rfl)
  set ε := min δ (min δ₁ δ₂) with hε
  have ep : 0 < ε := by positivity
  have hc : ∃ k : ZMod 2, ∀ x ∈ A ∩ B, f x + g x = k := by
    by_cases hne : (A ∩ B).Nonempty
    · obtain ⟨p, hp⟩ := hne
      refine ⟨f p + g p, fun x hx => ?_⟩
      refine locconst (f := fun x => f x + g x) h0 ep (fun x hx y hy hd => ?_) x hx p hp
      have e1 := hf x hx.1 y hy.1 (hd.trans_le (by simp [hε]))
      have e2 := hg x hx.2 y hy.2 (hd.trans_le (by simp [hε]))
      grind
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨k, hk⟩ := hc
  obtain ⟨r, η, h0, rA, rB, rd, rg⟩ := glue hA hB (δ := ε / 3) (by positivity)
  refine ⟨min η (ε / 3), by positivity, fun x => (if r x ∈ B then g (r x) + k else f (r x)) +
    a x (r x), fun x hx y hy hd => ?_⟩
  have hdη := hd.trans_le (min_le_left _ _)
  have hdε := hd.trans_le (min_le_right _ _)
  have hr : ∀ x ∈ A ∪ B, r x ∈ A ∪ B := fun x hx => hx.imp (rA x) (rB x)
  obtain ⟨c1, c2, c3⟩ := close_r rd hdε
  have lδ : ε ≤ δ := by simp [hε]
  have l1 : ε ≤ δ₁ := by simp [hε]
  have l2 : ε ≤ δ₂ := by simp [hε]
  have c4 : dist x (r x) < ε := by rw [dist_comm]; linarith [rd x]
  have c5 : dist y (r y) < ε := by rw [dist_comm]; linarith [rd y]
  have e1 := ha x hx (r x) (hr x hx) (r y) (hr y hy) (c4.trans_le lδ) (c1.trans_le lδ)
    (c2.trans_le lδ)
  have e2 := ha x hx y hy (r y) (hr y hy) (c3.trans_le lδ) (c5.trans_le lδ) (c2.trans_le lδ)
  have e3 : a (r x) (r y) = (if r x ∈ B then g (r x) + k else f (r x)) +
      (if r y ∈ B then g (r y) + k else f (r y)) := by
    have hxB (h : r x ∉ B) : r x ∈ A := rA x (hx.resolve_right fun h' => h (rB x h'))
    have hyB (h : r y ∉ B) : r y ∈ A := rA y (hy.resolve_right fun h' => h (rB y h'))
    split_ifs with i1 i2 i2
    · rw [hg _ i1 _ i2 (c1.trans_le l2)]; grind
    · have hxA := rg y hy x hx (by rwa [dist_comm]) i2
      rw [hf _ hxA _ (hyB i2) (c1.trans_le l1)]
      have := hk _ ⟨hxA, i1⟩
      grind
    · have hyA := rg x hx y hy hdη i1
      rw [hf _ (hxB i1) _ hyA (c1.trans_le l1)]
      have := hk _ ⟨hyA, i2⟩
      grind
    · rw [hf _ (hxB i1) _ (hyB i2) (c1.trans_le l1)]
  grind

private theorem step2id {X : Set α} {δ η : ℝ} {c : α → α → α → ZMod 2} (hc : Z2 X δ c) {r : α → α}
    (hr : ∀ x ∈ X, r x ∈ X) (hd : ∀ x, dist (r x) x < δ / 3) (hδ : 0 < δ) (hη : η ≤ δ / 3) :
    Coh2 X η (fun x y z => c (r x) (r y) (r z)) c (fun x y => c x y (r y) + c x (r x) (r y)) := by
  have := step2 (Y := X) (η := δ / 3) hc (f := id) (g := r) (fun x hx => hx) hr
    (fun x _ y _ h => (close_r hd h).2.2) (fun x _ y _ h => (close_r hd h).1)
    (fun x _ y _ h => (close_r hd h).2.1) (by positivity)
  exact Coh2.mono this subset_rfl hη

/-- Mayer-Vietoris: gluing two primitives -/
private theorem mvH2a {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) (h1 : H1z (A ∩ B)) {δ : ℝ}
    (hδ : 0 < δ) {c b₁ b₂} (hc : Z2 (A ∪ B) δ c) (e1 : Coh2 A δ c 0 b₁) (e2 : Coh2 B δ c 0 b₂) :
    ∃ δ' > 0, ∃ b, Coh2 (A ∪ B) δ' c 0 b := by
  classical
  obtain ⟨δ₁, d1p, f, hf⟩ := h1 δ hδ (fun x y => b₁ x y + b₂ x y)
    (fun x hx y hy z hz i1 i2 i3 => by
      have u1 := e1 x hx.1 y hy.1 z hz.1 i1 i2 i3
      have u2 := e2 x hx.2 y hy.2 z hz.2 i1 i2 i3
      simp only [d1] at u1 u2
      grind)
  set ε := min δ δ₁ with hε
  have ep : 0 < ε := by positivity
  have lδ : ε ≤ δ := by simp [hε]
  have l1 : ε ≤ δ₁ := by simp [hε]
  obtain ⟨r, η, h0, rA, rB, rd, rg⟩ := glue hA hB (δ := ε / 3) (by positivity)
  have hr : ∀ x ∈ A ∪ B, r x ∈ A ∪ B := fun x hx => hx.imp (rA x) (rB x)
  have st := step2id (hc.mono subset_rfl lδ) hr rd ep (min_le_right η (ε / 3))
  refine ⟨min η (ε / 3), by positivity, fun x y =>
    (if r x ∈ B ∧ r y ∈ B then b₂ (r x) (r y) + f (r x) + f (r y) else b₁ (r x) (r y)) +
    (c x y (r y) + c x (r x) (r y)), fun x hx y hy z hz i1 i2 i3 => ?_⟩
  have s := st x hx y hy z hz i1 i2 i3
  obtain ⟨c1, -, -⟩ := close_r rd (i1.trans_le (min_le_right _ _))
  obtain ⟨c2, -, -⟩ := close_r rd (i2.trans_le (min_le_right _ _))
  obtain ⟨c3, -, -⟩ := close_r rd (i3.trans_le (min_le_right _ _))
  have key : c (r x) (r y) (r z) = d1 (fun x y =>
    (if r x ∈ B ∧ r y ∈ B then b₂ (r x) (r y) + f (r x) + f (r y) else b₁ (r x) (r y))) x y z := by
    by_cases hB' : r x ∈ B ∧ r y ∈ B ∧ r z ∈ B
    · obtain ⟨u1, u2, u3⟩ := hB'
      rw [e2 _ u1 _ u2 _ u3 (c1.trans_le lδ) (c2.trans_le lδ) (c3.trans_le lδ)]
      simp only [d1, u1, u2, u3, and_self, ite_true, Pi.zero_apply]
      grind
    · have hall : r x ∈ A ∧ r y ∈ A ∧ r z ∈ A := by
        have i1' := i1.trans_le (min_le_left _ _)
        have i2' := i2.trans_le (min_le_left _ _)
        have i3' := i3.trans_le (min_le_left _ _)
        by_cases u1 : r x ∈ B
        · by_cases u2 : r y ∈ B
          · have u3 : r z ∉ B := fun h => hB' ⟨u1, u2, h⟩
            exact ⟨rg z hz x hx (by rwa [dist_comm]) u3, rg z hz y hy (by rwa [dist_comm]) u3,
              rg z hz z hz (by simpa) u3⟩
          · exact ⟨rg y hy x hx (by rwa [dist_comm]) u2, rg y hy y hy (by simpa) u2,
              rg y hy z hz i2' u2⟩
        · exact ⟨rg x hx x hx (by simpa) u1, rg x hx y hy i1' u1, rg x hx z hz i3' u1⟩
      obtain ⟨u1, u2, u3⟩ := hall
      have hb (p q) (hp : p ∈ A) (hq : q ∈ A) (hd : dist p q < ε) :
          (if p ∈ B ∧ q ∈ B then b₂ p q + f p + f q else b₁ p q) = b₁ p q := by
        split_ifs with h
        · have := hf p ⟨hp, h.1⟩ q ⟨hq, h.2⟩ (hd.trans_le l1)
          grind
        · rfl
      simp only [d1]
      rw [hb _ _ u1 u2 c1, hb _ _ u2 u3 c2, hb _ _ u1 u3 c3,
        e1 _ u1 _ u2 _ u3 (c1.trans_le lδ) (c2.trans_le lδ) (c3.trans_le lδ)]
      simp [d1]
  dsimp only at s
  rw [key] at s
  simp only [d1, Pi.zero_apply] at s ⊢
  grind

/-- gluing cocycles which agree on the intersection -/
private theorem glueZ2 {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) {δ : ℝ} (hδ : 0 < δ)
    {c c'}
    (h1 : Z2 A δ c) (h2 : Z2 B δ c')
    (h3 : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, ∀ z ∈ A ∩ B, dist x y < δ → dist y z < δ → dist x z < δ →
      c x y z = c' x y z) :
    ∃ r : α → α, ∃ η > 0, η ≤ δ / 3 ∧ (∀ x ∈ A, r x ∈ A) ∧ (∀ x ∈ B, r x ∈ B) ∧
      (∀ x, dist (r x) x < δ / 3) ∧ ∃ e, Z2 (A ∪ B) η e ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, dist x y < η → dist y z < η → dist x z < η →
        e x y z = c (r x) (r y) (r z)) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, dist x y < η → dist y z < η → dist x z < η →
        e x y z = c' (r x) (r y) (r z)) := by
  classical
  obtain ⟨r, η, h0, rA, rB, rd, rg⟩ := glue hA hB (δ := δ / 3) (by positivity)
  have eA : ∀ x y z, r x ∈ A → r y ∈ A → r z ∈ A → dist x y < min η (δ / 3) →
      dist y z < min η (δ / 3) → dist x z < min η (δ / 3) →
      (if r x ∈ B ∧ r y ∈ B ∧ r z ∈ B then c' (r x) (r y) (r z) else c (r x) (r y) (r z)) =
        c (r x) (r y) (r z) := by
    intro x y z hx hy hz i1 i2 i3
    split_ifs with h
    · exact (h3 _ ⟨hx, h.1⟩ _ ⟨hy, h.2.1⟩ _ ⟨hz, h.2.2⟩
        (close_r rd (i1.trans_le (min_le_right _ _))).1
        (close_r rd (i2.trans_le (min_le_right _ _))).1
        (close_r rd (i3.trans_le (min_le_right _ _))).1).symm
    · rfl
  refine ⟨r, min η (δ / 3), by positivity, min_le_right _ _, rA, rB, rd, fun x y z =>
    if r x ∈ B ∧ r y ∈ B ∧ r z ∈ B then c' (r x) (r y) (r z) else c (r x) (r y) (r z), ?_, ?_, ?_⟩
  · intro x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
    have cl {u v : α} (h : dist u v < min η (δ / 3)) : dist (r u) (r v) < δ :=
      (close_r rd (h.trans_le (min_le_right _ _))).1
    by_cases hB' : r x ∈ B ∧ r y ∈ B ∧ r z ∈ B ∧ r w ∈ B
    · obtain ⟨u1, u2, u3, u4⟩ := hB'
      simpa [u1, u2, u3, u4] using h2 _ u1 _ u2 _ u3 _ u4 (cl i1) (cl i2) (cl i3) (cl i4) (cl i5)
        (cl i6)
    · have hall : r x ∈ A ∧ r y ∈ A ∧ r z ∈ A ∧ r w ∈ A := by
        have g {u v : α} (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (h : dist u v < min η (δ / 3))
            (hn : r u ∉ B) : r v ∈ A := rg u hu v hv (h.trans_le (min_le_left _ _)) hn
        have g' {u v : α} (hu : u ∈ A ∪ B) (hv : v ∈ A ∪ B) (h : dist v u < min η (δ / 3))
            (hn : r u ∉ B) : r v ∈ A := g hu hv (by rwa [dist_comm]) hn
        have s {u : α} (hu : u ∈ A ∪ B) (hn : r u ∉ B) : r u ∈ A :=
          rA u (hu.resolve_right fun h => hn (rB u h))
        by_cases u1 : r x ∈ B
        · by_cases u2 : r y ∈ B
          · by_cases u3 : r z ∈ B
            · have u4 : r w ∉ B := fun h => hB' ⟨u1, u2, u3, h⟩
              exact ⟨g' hw hx i3 u4, g' hw hy i5 u4, g' hw hz i6 u4, s hw u4⟩
            · exact ⟨g' hz hx i2 u3, g' hz hy i4 u3, s hz u3, g hz hw i6 u3⟩
          · exact ⟨g' hy hx i1 u2, s hy u2, g hy hz i4 u2, g hy hw i5 u2⟩
        · exact ⟨s hx u1, g hx hy i1 u1, g hx hz i2 u1, g hx hw i3 u1⟩
      obtain ⟨u1, u2, u3, u4⟩ := hall
      dsimp only
      rw [eA _ _ _ u2 u3 u4 i4 i6 i5, eA _ _ _ u1 u3 u4 i2 i6 i3, eA _ _ _ u1 u2 u4 i1 i5 i3,
        eA _ _ _ u1 u2 u3 i1 i4 i2]
      exact h1 _ u1 _ u2 _ u3 _ u4 (cl i1) (cl i2) (cl i3) (cl i4) (cl i5) (cl i6)
  · intro x hx y hy z hz i1 i2 i3
    exact eA x y z (rA x hx) (rA y hy) (rA z hz) i1 i2 i3
  · intro x hx y hy z hz i1 i2 i3
    simp [rB x hx, rB y hy, rB z hz]

/-- removing `B` -/
private theorem mvH2b {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) (h : H2z (A ∪ B))
    (hs : S2 (A ∩ B) B) : H2z A := by
  intro δ hδ c hc
  obtain ⟨δ₁, d1p, c', b, hc', hb⟩ := hs δ hδ c (hc.mono inter_subset_left le_rfl)
  set ε := min δ δ₁ with hε
  have ep : 0 < ε := by positivity
  have lδ : ε ≤ δ := by simp [hε]
  have l1 : ε ≤ δ₁ := by simp [hε]
  have hcb : Z2 A ε (fun x y z => c x y z + d1 b x y z) := by
    intro x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
    have := (hc.mono subset_rfl lδ) x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
    simp only [d1]
    grind
  obtain ⟨r, η, h0, hηε, rA, rB, rd, e, he, e1, e2⟩ := glueZ2 hA hB ep hcb (hc'.mono subset_rfl l1)
    (fun x hx y hy z hz i1 i2 i3 => by
      rw [hb x hx y hy z hz (i1.trans_le l1) (i2.trans_le l1) (i3.trans_le l1)]; grind)
  obtain ⟨δ₂, d2p, g, hg⟩ := h η h0 e he
  have st := step2id hcb rA rd ep hηε
  refine ⟨min η δ₂, by positivity, fun x y => g x y + b x y +
    ((c x y (r y) + d1 b x y (r y)) + (c x (r x) (r y) + d1 b x (r x) (r y))),
    fun x hx y hy z hz i1 i2 i3 => ?_⟩
  have m1 := min_le_left η δ₂
  have m2 := min_le_right η δ₂
  have a1 := st x hx y hy z hz (i1.trans_le m1) (i2.trans_le m1) (i3.trans_le m1)
  have a2 := e1 x hx y hy z hz (i1.trans_le m1) (i2.trans_le m1) (i3.trans_le m1)
  have a3 := hg x (.inl hx) y (.inl hy) z (.inl hz) (i1.trans_le m2) (i2.trans_le m2)
    (i3.trans_le m2)
  dsimp only at a1 a2
  rw [a1, a3] at a2
  simp only [d1, Pi.zero_apply] at a2 ⊢
  grind

/-- extending one-cocycles from the intersection -/
private theorem mvH1b {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) (h : H2z (A ∪ B)) {δ : ℝ}
    (hδ : 0 < δ) {θ : α → α → ZMod 2} (ht : Z1 (A ∩ B) δ θ) : ∃ δ' > 0, ∃ a e : α → α → ZMod 2,
      ∃ f : α → ZMod 2, Z1 A δ' a ∧ Z1 B δ' e ∧ ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, dist x y < δ' →
        a x y = θ x y + e x y + f x + f y := by
  obtain ⟨r, η, h0, hηε, rA, rB, rd, e, he, e1, e2⟩ := glueZ2 hA hB hδ (c := d1 θ) (c' := 0)
    (fun x _ y _ z _ w _ _ _ _ _ _ _ => by simp only [d1]; grind)
    (fun x _ y _ z _ w _ _ _ _ _ _ _ => by simp)
    (fun x hx y hy z hz i1 i2 i3 => by
      have := ht x hx y hy z hz i1 i2 i3
      simp only [d1, Pi.zero_apply]
      grind)
  obtain ⟨δ₂, d2p, g, hg⟩ := h η h0 e he
  have m1 := min_le_left η δ₂
  have m2 := min_le_right η δ₂
  refine ⟨min η δ₂, by positivity, fun x y => θ (r x) (r y) + g x y, g, fun x => θ x (r x),
    ?_, ?_, ?_⟩
  · intro x hx y hy z hz i1 i2 i3
    have a2 := e1 x hx y hy z hz (i1.trans_le m1) (i2.trans_le m1) (i3.trans_le m1)
    have a3 := hg x (.inl hx) y (.inl hy) z (.inl hz) (i1.trans_le m2) (i2.trans_le m2)
      (i3.trans_le m2)
    simp only [d1, Pi.zero_apply] at a2 a3 ⊢
    grind
  · intro x hx y hy z hz i1 i2 i3
    have a2 := e2 x hx y hy z hz (i1.trans_le m1) (i2.trans_le m1) (i3.trans_le m1)
    have a3 := hg x (.inr hx) y (.inr hy) z (.inr hz) (i1.trans_le m2) (i2.trans_le m2)
      (i3.trans_le m2)
    simp only [d1, Pi.zero_apply] at a2 a3 ⊢
    grind
  · intro x hx y hy hd
    have hr : ∀ x ∈ A ∩ B, r x ∈ A ∩ B := fun x hx => ⟨rA x hx.1, rB x hx.2⟩
    obtain ⟨c1, c2, c3⟩ := close_r rd ((hd.trans_le m1).trans_le hηε)
    have c4 : dist x (r x) < δ := by rw [dist_comm]; linarith [rd x]
    have c5 : dist y (r y) < δ := by rw [dist_comm]; linarith [rd y]
    have a1 := ht x hx (r x) (hr x hx) (r y) (hr y hy) c4 c1 c2
    have a2 := ht x hx y hy (r y) (hr y hy) c3 c5 c2
    dsimp only
    grind

end StickyCochain

namespace StickyShrink
open Set

/-- a normed space with a height function `y`, a unit vector `e` in its direction, and the
corresponding maximum norm -/
private structure FS (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  y : V →L[ℝ] ℝ
  e : V
  ye : y e = 1
  nrm : ∀ v, ‖v‖ = max ‖v - y v • e‖ |y v|

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- the fold which replaces the height `y` by `s * |y|` -/
private def FS.fd (F : FS V) (s : ℝ) (v : V) : V := v + (s * |F.y v| - F.y v) • F.e

private theorem FS.ne (F : FS V) : ‖F.e‖ = 1 := by rw [F.nrm]; simp [F.ye]

private theorem FS.y_fd (F : FS V) (s : ℝ) (v : V) : F.y (F.fd s v) = s * |F.y v| := by
  simp [FS.fd, F.ye]

private theorem FS.norm_fd (F : FS V) {s : ℝ} (hs : |s| = 1) (v : V) : ‖F.fd s v‖ = ‖v‖ := by
  rw [F.nrm (F.fd s v), F.nrm v, F.y_fd, abs_mul, hs, abs_abs, one_mul]
  congr 2
  simp only [FS.fd, sub_smul]; abel

private theorem FS.cont_fd (F : FS V) (s : ℝ) : Continuous (F.fd s) := by
  unfold FS.fd; fun_prop

private theorem FS.hom_fd (F : FS V) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (v : V) :
    F.fd s (r • v) = r • F.fd s v := by
  simp only [FS.fd, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr, smul_add, smul_smul]
  congr 2; ring

/-- the product fold space -/
private def FS.prod (F : FS V) : FS (ℝ × V) where
  y := F.y.comp (ContinuousLinearMap.snd ℝ ℝ V)
  e := (0, F.e)
  ye := by simp [F.ye]
  nrm := by
    rintro ⟨t, v⟩
    simp only [Prod.norm_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
      Function.comp_apply, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero]
    rw [F.nrm v, max_assoc]

private theorem FS.prod_fd (F : FS V) (s t : ℝ) (v : V) : F.prod.fd s (t, v) = (t, F.fd s v) := by
  simp [FS.fd, FS.prod]

/-- norm-preserving positively homogeneous continuous injections -/
private structure IsH (H : V → V) : Prop where
  cont : Continuous H
  inj : Function.Injective H
  nrm : ∀ v, ‖H v‖ = ‖v‖
  hom : ∀ r : ℝ, 0 ≤ r → ∀ v, H (r • v) = r • H v

private theorem IsH.comp {H K : V → V} (h : IsH H) (k : IsH K) : IsH (H ∘ K) :=
  ⟨h.cont.comp k.cont, h.inj.comp k.inj, fun v => by simp [h.nrm, k.nrm],
    fun r hr v => by simp [k.hom r hr, h.hom r hr]⟩

private theorem IsH.id : IsH (id : V → V) :=
  ⟨continuous_id, Function.injective_id, by simp, by simp⟩

/-- the shrinking game: `f` can be composed repeatedly with admissible maps and the two folds until
the images of the unit sphere have diameter at most `ε` -/
private inductive Win (F : FS V) (ε : ℝ) : (V → V) → Prop
  | leaf (f : V → V) (h : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → dist (f u) (f v) ≤ ε) : Win F ε f
  | node (f H : V → V) (hH : IsH H) (h1 : Win F ε (fun x => f (H (F.fd 1 x))))
      (h2 : Win F ε (fun x => f (H (F.fd (-1) x)))) : Win F ε f

/-- the number `t` clamped to `[-ρ, ρ]` -/
private def cl (t ρ : ℝ) : ℝ := max (-ρ) (min t ρ)

private theorem cl_lip (t a b : ℝ) : |cl t a - cl t b| ≤ |a - b| := by
  unfold cl
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  simp only [max_def, min_def]
  constructor <;> split_ifs <;> linarith

private theorem cl_side {t ρ : ℝ} (h : |t| ≤ ρ) : cl t ρ = t := by
  rw [abs_le] at h; unfold cl; rw [min_eq_left h.2, max_eq_right h.1]

private theorem cl_top {t ρ : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ t) : cl t ρ = ρ := by
  unfold cl; rw [min_eq_right h, max_eq_right (by linarith)]

private theorem cl_bot {t ρ : ℝ} (hρ : 0 ≤ ρ) (h : t ≤ -ρ) : cl t ρ = -ρ := by
  unfold cl; rw [min_eq_left (by linarith), max_eq_left h]

private theorem cl_hom {r : ℝ} (hr : 0 ≤ r) (t ρ : ℝ) : cl (r * t) (r * ρ) = r * cl t ρ := by
  unfold cl; rw [mul_max_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr, mul_neg]

private theorem cont_cl : Continuous fun p : ℝ × ℝ => cl p.1 p.2 := by unfold cl; fun_prop

/-- the shift of the second factor by half of the excess of the first coordinate -/
private def h0 (F : FS V) (p : ℝ × V) : ℝ × V := (p.1, p.2 - (1 / 2 * (p.1 - cl p.1 ‖p.2‖)) • F.e)

private theorem h0_shift (F : FS V) {t : ℝ} {v : V} (h : ‖v‖ ≤ |t|) :
    ‖v - (1 / 2 * (t - cl t ‖v‖)) • F.e‖ ≤ |t| := by
  have h2 : |t - cl t ‖v‖| = |t| - ‖v‖ := by
    have hv := norm_nonneg v
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h ⊢
      rw [cl_top hv h, abs_of_nonneg (by linarith)]
    · rw [abs_of_nonpos ht] at h ⊢
      rw [cl_bot hv (by linarith), abs_of_nonpos (by linarith)]; ring
  calc _ ≤ ‖v‖ + ‖(1 / 2 * (t - cl t ‖v‖)) • F.e‖ := norm_sub_le _ _
    _ = ‖v‖ + 1 / 2 * (|t| - ‖v‖) := by
      rw [norm_smul, F.ne, Real.norm_eq_abs, abs_mul, h2]; norm_num
    _ ≤ |t| := by linarith

private theorem isH_h0 (F : FS V) : IsH (h0 F) where
  cont := by
    unfold h0
    have : Continuous fun p : ℝ × V => cl p.1 ‖p.2‖ := cont_cl.comp (by fun_prop :
      Continuous fun p : ℝ × V => (p.1, ‖p.2‖))
    fun_prop
  inj := by
    rintro ⟨t, v⟩ ⟨t', w⟩ h
    simp only [h0, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have e1 : v - w = (1 / 2 * (cl t ‖w‖ - cl t ‖v‖)) • F.e := by
      have : v - w = (1 / 2 * (t - cl t ‖v‖)) • F.e - (1 / 2 * (t - cl t ‖w‖)) • F.e := by
        rw [sub_eq_sub_iff_add_eq_add] at h ⊢
        rw [h]; abel
      rw [this, ← sub_smul]; congr 1; ring
    have e2 := congrArg norm e1
    rw [norm_smul, F.ne, Real.norm_eq_abs, abs_mul, mul_one] at e2
    have e3 := cl_lip t ‖w‖ ‖v‖
    have e4 := abs_norm_sub_norm_le v w
    rw [abs_sub_comm] at e4
    have e5 : ‖v - w‖ ≤ 0 := by
      have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [this] at e2; linarith
    rw [Prod.mk.injEq]
    exact ⟨rfl, sub_eq_zero.1 (norm_le_zero_iff.1 e5)⟩
  nrm := by
    rintro ⟨t, v⟩
    simp only [h0, Prod.norm_def, Real.norm_eq_abs]
    rcases le_total |t| ‖v‖ with h | h
    · rw [cl_side h]; simp
    · rw [max_eq_left h, max_eq_left (h0_shift F h)]
  hom := by
    rintro r hr ⟨t, v⟩
    simp only [h0, Prod.smul_mk, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      cl_hom hr, smul_sub, smul_smul]
    congr 3; ring

/-- the effect of the shift and fold -/
private theorem h0_fd (F : FS V) {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℝ) (v : V) :
    ∃ w : V, h0 F (F.prod.fd s (t, v)) = (t, w) ∧ (|t| ≤ ‖v‖ → ‖w‖ = ‖v‖) ∧
      (‖v‖ ≤ t → ‖w‖ ≤ t ∧ (s = -1 → t ≤ 3 * ‖w‖)) ∧
      (t ≤ -‖v‖ → t ≤ -‖w‖ ∧ (s = 1 → -(3 * ‖w‖) ≤ t)) := by
  have hs' : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hv := norm_nonneg v
  have hn := F.norm_fd hs' v
  refine ⟨_, by rw [F.prod_fd]; rfl, ?_, ?_, ?_⟩
  · intro h
    dsimp only
    rw [hn, cl_side h]; simpa using hn
  · intro h
    have ht : 0 ≤ t := hv.trans h
    have h1 := h0_shift F (t := t) (v := F.fd s v) (by rwa [hn, abs_of_nonneg ht])
    rw [abs_of_nonneg ht] at h1
    refine ⟨h1, ?_⟩
    rintro rfl
    dsimp only
    rw [hn, cl_top hv h]
    have e1 := F.nrm (F.fd (-1) v - (1 / 2 * (t - ‖v‖)) • F.e)
    have e2 : F.y (F.fd (-1) v - (1 / 2 * (t - ‖v‖)) • F.e) = -|F.y v| - 1 / 2 * (t - ‖v‖) := by
      simp [F.y_fd, F.ye]
    have e3 : F.fd (-1) v - (1 / 2 * (t - ‖v‖)) • F.e -
      (-|F.y v| - 1 / 2 * (t - ‖v‖)) • F.e = v - F.y v • F.e := by
      simp only [FS.fd, sub_smul]; module
    rw [e2, e3] at e1
    have e4 := F.nrm v
    have e5 := abs_nonneg (F.y v)
    rw [abs_of_nonpos (by linarith : -|F.y v| - 1 / 2 * (t - ‖v‖) ≤ 0)] at e1
    have e6 : ‖v‖ ≤ ‖F.fd (-1) v - (1 / 2 * (t - ‖v‖)) • F.e‖ := by
      rw [e1, e4]
      exact max_le_max le_rfl (by linarith)
    have e7 := le_max_right ‖v - F.y v • F.e‖ (-(-|F.y v| - 1 / 2 * (t - ‖v‖)))
    linarith
  · intro h
    have ht : t ≤ 0 := h.trans (by linarith)
    have h1 := h0_shift F (t := t) (v := F.fd s v) (by rw [hn, abs_of_nonpos ht]; linarith)
    rw [abs_of_nonpos ht] at h1
    refine ⟨by dsimp only; linarith, ?_⟩
    rintro rfl
    dsimp only
    rw [hn, cl_bot hv h]
    have e1 := F.nrm (F.fd 1 v - (1 / 2 * (t - -‖v‖)) • F.e)
    have e2 : F.y (F.fd 1 v - (1 / 2 * (t - -‖v‖)) • F.e) = |F.y v| - 1 / 2 * (t + ‖v‖) := by
      simp [F.y_fd, F.ye]
    have e3 : F.fd 1 v - (1 / 2 * (t - -‖v‖)) • F.e -
      (|F.y v| - 1 / 2 * (t + ‖v‖)) • F.e = v - F.y v • F.e := by
      simp only [FS.fd, sub_smul]; module
    rw [e2, e3] at e1
    have e4 := F.nrm v
    have e5 := abs_nonneg (F.y v)
    rw [abs_of_nonneg (by linarith : 0 ≤ |F.y v| - 1 / 2 * (t + ‖v‖))] at e1
    have e6 : ‖v‖ ≤ ‖F.fd 1 v - (1 / 2 * (t - -‖v‖)) • F.e‖ := by
      rw [e1, e4]
      exact max_le_max le_rfl (by linarith)
    have e7 := le_max_right ‖v - F.y v • F.e‖ (|F.y v| - 1 / 2 * (t + ‖v‖))
    linarith

/-- slope change -/
private def qT (α β γ : ℝ) (t ρ : ℝ) : ℝ := α * cl t ρ + β * ρ + γ * (t - cl t ρ)

/-- the slope change of the first coordinate, rescaled to preserve the norm -/
private def qm (α β γ : ℝ) (p : ℝ × V) : ℝ × V :=
  (‖p‖ / ‖((qT α β γ p.1 ‖p.2‖, p.2) : ℝ × V)‖) • (qT α β γ p.1 ‖p.2‖, p.2)

private theorem qT_mono {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ρ : ℝ) :
    StrictMono fun t => qT α β γ t ρ := by
  intro t t' h
  have h1 : cl t ρ ≤ cl t' ρ := max_le_max le_rfl (min_le_min h.le le_rfl)
  have h2 : t - cl t ρ ≤ t' - cl t' ρ := by
    unfold cl; simp only [max_def, min_def]; split_ifs <;> linarith
  simp only [qT]
  rcases h1.eq_or_lt with h3 | h3
  · rw [h3]; nlinarith
  · nlinarith [mul_lt_mul_of_pos_left h3 hα, mul_le_mul_of_nonneg_left h2 hγ.le]

private theorem qT_hom (α β γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (t ρ : ℝ) :
    qT α β γ (r * t) (r * ρ) = r * qT α β γ t ρ := by
  simp only [qT, cl_hom hr]; ring

omit [NormedSpace ℝ V] in
private theorem q_ne {α β γ : ℝ} (hγ : 0 < γ) {p : ℝ × V} (hp : p ≠ 0) :
    ((qT α β γ p.1 ‖p.2‖, p.2) : ℝ × V) ≠ 0 := by
  intro h
  rw [Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  rw [h2, norm_zero] at h1
  have : cl p.1 0 = 0 := by
    unfold cl; simp only [max_def, min_def]; split_ifs <;> linarith
  simp only [qT, this, mul_zero, zero_add, sub_zero] at h1
  exact hp (Prod.ext ((mul_eq_zero.1 h1).resolve_left hγ.ne') h2)

private theorem isH_qm {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) : IsH (qm α β γ : ℝ × V → ℝ × V) := by
  have hn : ∀ p : ℝ × V, ‖qm α β γ p‖ = ‖p‖ := by
    intro p
    by_cases hp : p = 0
    · subst hp; simp [qm]
    · have := norm_ne_zero_iff.2 (q_ne (α := α) (β := β) hγ hp)
      rw [qm, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ this]
  have hq : Continuous fun p : ℝ × V => ((qT α β γ p.1 ‖p.2‖, p.2) : ℝ × V) := by
    have : Continuous fun p : ℝ × V => cl p.1 ‖p.2‖ := cont_cl.comp (by fun_prop :
      Continuous fun p : ℝ × V => (p.1, ‖p.2‖))
    unfold qT; fun_prop
  have hh : ∀ r : ℝ, 0 ≤ r → ∀ v : ℝ × V, qm α β γ (r • v) = r • qm α β γ v := by
    intro r hr p
    by_cases hr0 : r = 0
    · subst hr0; simp [qm]
    · have e : ((qT α β γ (r • p).1 ‖(r • p).2‖, (r • p).2) : ℝ × V) =
          r • (qT α β γ p.1 ‖p.2‖, p.2) := by
        simp [norm_smul, abs_of_nonneg hr, qT_hom α β γ hr]
      rw [qm, e, norm_smul, norm_smul, mul_div_mul_left _ _ (by simpa using hr0), qm, smul_comm]
  refine ⟨?_, ?_, hn, hh⟩
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p = 0
    · subst hp
      have h0' : qm α β γ (0 : ℝ × V) = 0 := by simp [qm]
      rw [ContinuousAt, h0', tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn]
      simpa using (continuous_norm (E := ℝ × V)).tendsto 0
    · exact (continuous_norm.continuousAt.div hq.norm.continuousAt
        (norm_ne_zero_iff.2 (q_ne hγ hp))).smul hq.continuousAt
  · intro p p' h
    have hnn : ‖p‖ = ‖p'‖ := by rw [← hn p, ← hn p', h]
    by_cases hp : p = 0
    · subst hp
      rw [norm_zero] at hnn
      exact (norm_eq_zero.1 hnn.symm).symm
    have hp' : p' ≠ 0 := by
      rintro rfl; rw [norm_zero, norm_eq_zero] at hnn; exact hp hnn
    have n1 := norm_pos_iff.2 (q_ne (α := α) (β := β) hγ hp)
    have n2 := norm_pos_iff.2 (q_ne (α := α) (β := β) hγ hp')
    have n3 := norm_pos_iff.2 hp
    have n4 := norm_pos_iff.2 hp'
    simp only [qm] at h
    set l := ‖p‖ / ‖((qT α β γ p.1 ‖p.2‖, p.2) : ℝ × V)‖
    set l' := ‖p'‖ / ‖((qT α β γ p'.1 ‖p'.2‖, p'.2) : ℝ × V)‖
    have hl : 0 < l := by positivity
    have hl' : 0 < l' := by positivity
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    rw [← qT_hom α β γ hl.le, ← qT_hom α β γ hl'.le] at h1
    have e2 : l * ‖p.2‖ = l' * ‖p'.2‖ := by
      have := congrArg norm h2
      simpa [norm_smul, abs_of_pos hl, abs_of_pos hl'] using this
    rw [e2] at h1
    have h3 := (qT_mono (β := β) hα hγ (l' * ‖p'.2‖)).injective h1
    have h4 : l • p = l' • p' := Prod.ext h3 h2
    have h5 := congrArg norm h4
    rw [norm_smul, norm_smul, hnn, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl,
      abs_of_pos hl'] at h5
    have h6 := mul_right_cancel₀ n4.ne' h5
    rw [h6] at h4
    exact smul_right_injective _ hl'.ne' h4

/-- norm-preserving positively homogeneous continuous maps -/
private structure IsN (f : V → V) : Prop where
  cont : Continuous f
  nrm : ∀ v, ‖f v‖ = ‖v‖
  hom : ∀ r : ℝ, 0 ≤ r → ∀ v, f (r • v) = r • f v

private theorem IsH.toN {f : V → V} (h : IsH f) : IsN f := ⟨h.cont, h.nrm, h.hom⟩

private theorem IsN.comp {H K : V → V} (h : IsN H) (k : IsN K) : IsN (fun x => H (K x)) :=
  ⟨h.cont.comp k.cont, fun v => by simp [h.nrm, k.nrm],
    fun r hr v => by simp [k.hom r hr, h.hom r hr]⟩

private theorem FS.isN (F : FS V) {s : ℝ} (hs : |s| = 1) : IsN (F.fd s) :=
  ⟨F.cont_fd s, F.norm_fd hs, fun _ hr => F.hom_fd s hr⟩

/-- a state of the height game: the slopes of `f` on the middle region go from `p` to `q`, and the
slopes on the two caps lie in `[q, b]` and `[a, p]` unless they are beyond the bound `B` -/
private def St (B : ℝ) (f : ℝ × V → ℝ × V) (a b p q : ℝ) : Prop := ∀ t v,
  (|t| ≤ ‖v‖ → (f (t, v)).1 * ‖v‖ = ((q - p) / 2 * t + (q + p) / 2 * ‖v‖) * ‖(f (t, v)).2‖) ∧
  (‖v‖ ≤ t → q * ‖(f (t, v)).2‖ ≤ (f (t, v)).1 ∧
    (b < B → (f (t, v)).1 ≤ b * ‖(f (t, v)).2‖)) ∧
  (t ≤ -‖v‖ → (f (t, v)).1 ≤ p * ‖(f (t, v)).2‖ ∧
    (-B < a → a * ‖(f (t, v)).2‖ ≤ (f (t, v)).1))

/-- the slopes of `f` do not leave `[p, q]` on the collars next to the middle region -/
private def Ex (f : ℝ × V → ℝ × V) (p q : ℝ) : Prop := ∀ t v,
  (‖v‖ ≤ t → t ≤ 3 * ‖v‖ → (f (t, v)).1 ≤ q * ‖(f (t, v)).2‖) ∧
  (t ≤ -‖v‖ → -(3 * ‖v‖) ≤ t → p * ‖(f (t, v)).2‖ ≤ (f (t, v)).1)

private theorem St.side {B : ℝ} {f : ℝ × V → ℝ × V} {a b p q : ℝ} (h : St B f a b p q) (hf : IsN f)
    {t : ℝ} {v : V} (ht : |t| ≤ ‖v‖) (r : ℝ) :
    (r * ‖v‖ ≤ (q - p) / 2 * t + (q + p) / 2 * ‖v‖ → r * ‖(f (t, v)).2‖ ≤ (f (t, v)).1) ∧
    ((q - p) / 2 * t + (q + p) / 2 * ‖v‖ ≤ r * ‖v‖ → (f (t, v)).1 ≤ r * ‖(f (t, v)).2‖) := by
  have e := (h t v).1 ht
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0] at ht
    have h1 : t = 0 := abs_nonpos_iff.1 ht
    have h2 : v = 0 := norm_eq_zero.1 h0.symm
    subst h1 h2
    have : f (0, 0) = 0 := by
      have := hf.nrm (0, 0)
      rw [show ((0 : ℝ), (0 : V)) = 0 from rfl, norm_zero] at this
      exact norm_eq_zero.1 this
    rw [this]; simp
  · have hw := norm_nonneg (f (t, v)).2
    constructor <;> intro h1
    · have := mul_le_mul_of_nonneg_right h1 hw
      rw [← e] at this
      exact le_of_mul_le_mul_right (by linarith) h0
    · have := mul_le_mul_of_nonneg_right h1 hw
      rw [← e] at this
      exact le_of_mul_le_mul_right (by linarith) h0

private theorem St.rep {B : ℝ} {f : ℝ × V → ℝ × V} {a b p q p' q' : ℝ} (h : St B f a b p q)
    (hf : IsN f)
    (hap : a ≤ p) (hqb : q ≤ b) (hp : p ≤ p') (hpq : p' < q') (hq : q' ≤ q) :
    ∃ Q, IsH Q ∧ St B (fun x => f (Q x)) a b p' q' ∧
      (p < p' → q' < q → Ex (fun x => f (Q x)) p q) := by
  set m := (q - p) / 2 with hm
  set c := (q + p) / 2 with hc
  have m0 : 0 < m := by rw [hm]; linarith
  set s1 := (p' - c) / m with hs1
  set s2 := (q' - c) / m with hs2
  have e1 : m * s1 = p' - c := by rw [hs1]; field_simp
  have e2 : m * s2 = q' - c := by rw [hs2]; field_simp
  have qmc : q = c + m := by rw [hm, hc]; ring
  have pmc : p = c - m := by rw [hm, hc]; ring
  have l1 : -1 ≤ s1 := by rw [hs1, le_div_iff₀ m0]; linarith
  have l2 : s2 ≤ 1 := by rw [hs2, div_le_one m0]; linarith
  have l3 : s1 < s2 := by rw [hs1, hs2]; gcongr
  obtain ⟨γ, g0, hg⟩ : ∃ γ > 0, (p < p' → q' < q → 2 * γ ≤ 1 - s2 ∧ 2 * γ ≤ 1 + s1) := by
    by_cases hh : p < p' ∧ q' < q
    · have k1 : 0 < 1 + s1 := by
        have : -1 < s1 := by rw [hs1, lt_div_iff₀ m0]; linarith [hh.1]
        linarith
      have k2 : 0 < 1 - s2 := by
        have : s2 < 1 := by rw [hs2, div_lt_one m0]; linarith [hh.2]
        linarith
      refine ⟨min (1 + s1) (1 - s2) / 2, by positivity, fun _ _ => ⟨?_, ?_⟩⟩
      · linarith [min_le_right (1 + s1) (1 - s2)]
      · linarith [min_le_left (1 + s1) (1 - s2)]
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hh⟩
  set α := (s2 - s1) / 2 with hα
  set β := (s2 + s1) / 2 with hβ
  have a0 : 0 < α := by rw [hα]; linarith
  have hQ : ∀ t v, ∃ l : ℝ, 0 ≤ l ∧
      f (qm α β γ (t, v)) = l • f (qT α β γ t ‖v‖, v) := fun t v =>
    ⟨‖((t, v) : ℝ × V)‖ / ‖((qT α β γ t ‖v‖, v) : ℝ × V)‖, by positivity,
      hf.hom _ (by positivity) _⟩
  have hd : ∀ {t : ℝ} {ρ : ℝ}, 0 ≤ ρ → |t| ≤ ρ → |qT α β γ t ρ| ≤ ρ ∧
      m * qT α β γ t ρ + c * ρ = (q' - p') / 2 * t + (q' + p') / 2 * ρ := by
    intro t ρ hρ ht
    have e3 : qT α β γ t ρ = α * t + β * ρ := by simp [qT, cl_side ht]
    rw [abs_le] at ht
    have k1 := mul_le_mul_of_nonneg_left ht.1 a0.le
    have k2 := mul_le_mul_of_nonneg_left ht.2 a0.le
    have k3 := mul_nonneg (by linarith : 0 ≤ s1 + 1) hρ
    have k4 := mul_nonneg (by linarith : 0 ≤ 1 - s2) hρ
    have k5 : α * ρ + β * ρ = s2 * ρ := by rw [hα, hβ]; ring
    have k6 : β * ρ - α * ρ = s1 * ρ := by rw [hα, hβ]; ring
    rw [e3, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have : m * (α * t + β * ρ) + c * ρ =
      (m * s2 - m * s1) / 2 * t + (m * s2 + m * s1) / 2 * ρ + c * ρ := by rw [hα, hβ]; ring
    rw [this, e1, e2]; ring
  have htop : ∀ {t : ℝ} {v : V}, ‖v‖ ≤ t → s2 * ‖v‖ ≤ qT α β γ t ‖v‖ ∧
      qT α β γ t ‖v‖ = s2 * ‖v‖ + γ * (t - ‖v‖) := by
    intro t v ht
    have e3 : qT α β γ t ‖v‖ = s2 * ‖v‖ + γ * (t - ‖v‖) := by
      simp only [qT, cl_top (norm_nonneg v) ht]; rw [hα, hβ]; ring
    have := mul_nonneg g0.le (sub_nonneg.2 ht)
    exact ⟨by linarith, e3⟩
  have hbot : ∀ {t : ℝ} {v : V}, t ≤ -‖v‖ → qT α β γ t ‖v‖ ≤ s1 * ‖v‖ ∧
      qT α β γ t ‖v‖ = s1 * ‖v‖ + γ * (t + ‖v‖) := by
    intro t v ht
    have e3 : qT α β γ t ‖v‖ = s1 * ‖v‖ + γ * (t + ‖v‖) := by
      simp only [qT, cl_bot (norm_nonneg v) ht]; rw [hα, hβ]; ring
    have := mul_nonneg g0.le (by linarith : 0 ≤ -(t + ‖v‖))
    exact ⟨by linarith, e3⟩
  have fin : ∀ {t : ℝ} {v : V} {l r : ℝ}, 0 ≤ l →
      (r * ‖(f (t, v)).2‖ ≤ (f (t, v)).1 → r * ‖(l • f (t, v)).2‖ ≤ (l • f (t, v)).1) ∧
      ((f (t, v)).1 ≤ r * ‖(f (t, v)).2‖ → (l • f (t, v)).1 ≤ r * ‖(l • f (t, v)).2‖) := by
    intro t v l r hl
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl,
      smul_eq_mul]
    constructor <;> intro h
    · linarith [mul_le_mul_of_nonneg_left h hl]
    · linarith [mul_le_mul_of_nonneg_left h hl]
  refine ⟨qm α β γ, isH_qm a0 g0, fun t v => ⟨?_, ?_, ?_⟩, fun h1 h2 t v => ⟨?_, ?_⟩⟩
  · intro ht
    obtain ⟨l, hl, e⟩ := hQ t v
    obtain ⟨d1, d2⟩ := hd (norm_nonneg v) ht
    dsimp only
    rw [e]
    have := (h (qT α β γ t ‖v‖) v).1 d1
    rw [← hm, ← hc, d2] at this
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl,
      smul_eq_mul]
    linear_combination l * this
  · intro ht
    obtain ⟨l, hl, e⟩ := hQ t v
    obtain ⟨d1, d2⟩ := htop ht
    have hv := norm_nonneg v
    dsimp only
    rw [e]
    rcases le_total (qT α β γ t ‖v‖) ‖v‖ with h3 | h3
    · have h4 := h.side hf (v := v) (t := qT α β γ t ‖v‖) (abs_le.2
        ⟨by linarith [mul_nonneg (by linarith : 0 ≤ s2 + 1) hv], h3⟩)
      have k4 : q * ‖v‖ = c * ‖v‖ + m * ‖v‖ := by rw [qmc]; ring
      have k5 : m * (s2 * ‖v‖) = q' * ‖v‖ - c * ‖v‖ := by rw [← mul_assoc, e2]; ring
      refine ⟨(fin hl).1 ((h4 q').1 ?_), fun _ => (fin hl).2 ((h4 b).2 ?_)⟩ <;> rw [← hm, ← hc]
      · linarith [mul_le_mul_of_nonneg_left d1 m0.le]
      · linarith [mul_le_mul_of_nonneg_left h3 m0.le, mul_le_mul_of_nonneg_right hqb hv]
    · have h4 := (h (qT α β γ t ‖v‖) v).2.1 h3
      exact ⟨(fin hl).1 (le_trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) h4.1),
        fun hb => (fin hl).2 (h4.2 hb)⟩
  · intro ht
    obtain ⟨l, hl, e⟩ := hQ t v
    obtain ⟨d1, d2⟩ := hbot ht
    have hv := norm_nonneg v
    dsimp only
    rw [e]
    rcases le_total (-‖v‖) (qT α β γ t ‖v‖) with h3 | h3
    · have h4 := h.side hf (v := v) (t := qT α β γ t ‖v‖) (abs_le.2
        ⟨h3, by linarith [mul_nonneg (by linarith : 0 ≤ 1 - s1) hv]⟩)
      have k4 : p * ‖v‖ = c * ‖v‖ - m * ‖v‖ := by rw [pmc]; ring
      have k5 : m * (s1 * ‖v‖) = p' * ‖v‖ - c * ‖v‖ := by rw [← mul_assoc, e1]; ring
      refine ⟨(fin hl).2 ((h4 p').2 ?_), fun _ => (fin hl).1 ((h4 a).1 ?_)⟩ <;> rw [← hm, ← hc]
      · linarith [mul_le_mul_of_nonneg_left d1 m0.le]
      · linarith [mul_le_mul_of_nonneg_left h3 m0.le, mul_le_mul_of_nonneg_right hap hv]
    · have h4 := (h (qT α β γ t ‖v‖) v).2.2 h3
      exact ⟨(fin hl).2 (le_trans h4.1 (mul_le_mul_of_nonneg_right hp (norm_nonneg _))),
        fun hb => (fin hl).1 (h4.2 hb)⟩
  · intro ht ht'
    obtain ⟨l, hl, e⟩ := hQ t v
    obtain ⟨d1, d2⟩ := htop ht
    have hv := norm_nonneg v
    have hg' := (hg h1 h2).1
    have h3 : qT α β γ t ‖v‖ ≤ ‖v‖ := by
      rw [d2]
      have k1 := mul_le_mul_of_nonneg_left (by linarith : t - ‖v‖ ≤ 2 * ‖v‖) g0.le
      have k2 := mul_le_mul_of_nonneg_right hg' hv
      linarith
    have h3' : -‖v‖ ≤ qT α β γ t ‖v‖ := by
      have := mul_nonneg (by linarith : 0 ≤ s2 + 1) hv
      linarith
    dsimp only
    rw [e]
    refine (fin hl).2 ((h.side hf (abs_le.2 ⟨h3', h3⟩) q).2 ?_)
    rw [← hm, ← hc]
    have k3 := mul_le_mul_of_nonneg_left h3 m0.le
    have k4 : q * ‖v‖ = c * ‖v‖ + m * ‖v‖ := by rw [qmc]; ring
    linarith
  · intro ht ht'
    obtain ⟨l, hl, e⟩ := hQ t v
    obtain ⟨d1, d2⟩ := hbot ht
    have hv := norm_nonneg v
    have hg' := (hg h1 h2).2
    have h3 : -‖v‖ ≤ qT α β γ t ‖v‖ := by
      rw [d2]
      have k1 := mul_le_mul_of_nonneg_left (by linarith : -(2 * ‖v‖) ≤ t + ‖v‖) g0.le
      have k2 := mul_le_mul_of_nonneg_right hg' hv
      linarith
    have h3' : qT α β γ t ‖v‖ ≤ ‖v‖ := by
      have := mul_nonneg (by linarith : 0 ≤ 1 - s1) hv
      linarith
    dsimp only
    rw [e]
    refine (fin hl).1 ((h.side hf (abs_le.2 ⟨h3, h3'⟩) p).1 ?_)
    rw [← hm, ← hc]
    have k3 := mul_le_mul_of_nonneg_left h3 m0.le
    have k4 : p * ‖v‖ = c * ‖v‖ - m * ‖v‖ := by rw [pmc]; ring
    linarith

private theorem St.kid (F : FS V) {B : ℝ} {f : ℝ × V → ℝ × V} {a b p q p' q' : ℝ}
    (h : St B f a b p' q') (hx : Ex f p q) :
    St B (fun x => f (h0 F (F.prod.fd 1 x))) p b p' q' ∧
    St B (fun x => f (h0 F (F.prod.fd (-1) x))) a q p' q' := by
  constructor <;> intro t v
  · obtain ⟨w, e, h1, h2, h3⟩ := h0_fd F (Or.inl rfl) t v
    dsimp only
    rw [e]
    refine ⟨fun ht => ?_, fun ht => (h t w).2.1 (h2 ht).1, fun ht => ?_⟩
    · have := (h t w).1 (by rwa [h1 ht])
      rwa [h1 ht] at this
    · exact ⟨((h t w).2.2 (h3 ht).1).1, fun _ => (hx t w).2 (h3 ht).1 ((h3 ht).2 rfl)⟩
  · obtain ⟨w, e, h1, h2, h3⟩ := h0_fd F (Or.inr rfl) t v
    dsimp only
    rw [e]
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => (h t w).2.2 (h3 ht).1⟩
    · have := (h t w).1 (by rwa [h1 ht])
      rwa [h1 ht] at this
    · exact ⟨((h t w).2.1 (h2 ht).1).1, fun _ => (hx t w).1 (h2 ht).1 ((h2 ht).2 rfl)⟩

private theorem St.bds {B : ℝ} {f : ℝ × V → ℝ × V} {a b p q : ℝ} (h : St B f a b p q) (hf : IsN f)
    (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) (x : ℝ × V) :
    (b < B → (f x).1 ≤ b * ‖(f x).2‖) ∧ (-B < a → a * ‖(f x).2‖ ≤ (f x).1) := by
  obtain ⟨t, v⟩ := x
  have hv := norm_nonneg v
  have hw := norm_nonneg (f (t, v)).2
  rcases le_total |t| ‖v‖ with h1 | h1
  · have h2 := h.side hf h1
    rw [abs_le] at h1
    exact ⟨fun _ => (h2 b).2 (by nlinarith), fun _ => (h2 a).1 (by nlinarith)⟩
  · rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht] at h1
      have h2 := (h t v).2.1 h1
      exact ⟨h2.2, fun _ => le_trans (by gcongr; linarith) h2.1⟩
    · rw [abs_of_nonpos ht] at h1
      have h2 := (h t v).2.2 (by linarith)
      exact ⟨fun _ => h2.1.trans (by gcongr; linarith), h2.2⟩

private theorem rng1 {a b η t1 t2 r1 r2 : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hab : b ≤ a + η)
    (h1 : max |t1| r1 = 1) (h2 : max |t2| r2 = 1) (p1 : 0 ≤ r1) (p2 : 0 ≤ r2)
    (a1 : a * r1 ≤ t1) (a2 : a * r2 ≤ t2) (b1 : t1 ≤ b * r1) (b2 : t2 ≤ b * r2) :
    t1 - t2 ≤ η ∧ r1 - r2 ≤ η := by
  have u1 : |t1| ≤ 1 := h1 ▸ le_max_left _ _
  have u2 : |t2| ≤ 1 := h2 ▸ le_max_left _ _
  have v1 : r1 ≤ 1 := h1 ▸ le_max_right _ _
  have v2 : r2 ≤ 1 := h2 ▸ le_max_right _ _
  rw [abs_le] at u1 u2
  have c1 : t1 = 1 ∨ t1 = -1 ∨ r1 = 1 := by
    rcases max_choice |t1| r1 with h | h
    · rw [h] at h1; rcases (abs_eq zero_le_one).1 h1 with h | h <;> simp [h]
    · rw [h] at h1; simp [h1]
  have c2 : t2 = 1 ∨ t2 = -1 ∨ r2 = 1 := by
    rcases max_choice |t2| r2 with h | h
    · rw [h] at h2; rcases (abs_eq zero_le_one).1 h2 with h | h <;> simp [h]
    · rw [h] at h2; simp [h2]
  constructor
  · rcases c2 with rfl | rfl | rfl
    · linarith
    · rcases c1 with rfl | rfl | rfl
      · exfalso
        have : a < 0 := by by_contra h; push Not at h; nlinarith
        nlinarith
      · linarith
      · nlinarith
    · rcases c1 with rfl | rfl | rfl
      · have : 0 < b := by by_contra h; push Not at h; nlinarith
        nlinarith
      · linarith
      · linarith
  · rcases c2 with rfl | rfl | rfl
    · rcases le_total 1 a with h | h
      · by_contra hh; push Not at hh; nlinarith
      · nlinarith
    · rcases le_total b (-1) with h | h
      · by_contra hh; push Not at hh; nlinarith
      · nlinarith
    · linarith

private theorem rng2 {a B η t r : ℝ} (hη : 0 < η) (hB : 1 / η + 1 + η ≤ B) (ha : B - η ≤ a)
    (h1 : max |t| r = 1) (p1 : 0 ≤ r) (a1 : a * r ≤ t) : t = 1 ∧ r ≤ η := by
  have hd : 0 < 1 / η := by positivity
  have hd' : 1 / η * η = 1 := by field_simp
  have u1 : |t| ≤ 1 := h1 ▸ le_max_left _ _
  rw [abs_le] at u1
  have h3 : r ≤ η := by
    have : 1 / η * r ≤ 1 := by nlinarith
    nlinarith
  refine ⟨?_, h3⟩
  rcases max_choice |t| r with h | h
  · rw [h] at h1
    rcases (abs_eq zero_le_one).1 h1 with h | h
    · exact h
    · nlinarith
  · rw [h] at h1; subst h1; nlinarith

/-- leaf of the height game -/
private theorem hleaf {ε η B : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hB : 1 / η + 1 + η ≤ B)
    {φ : V → V} (hφ : IsN φ) (hsm : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → dist (φ u) (φ v) ≤ η)
    (hε : 3 * η ≤ ε) {f : ℝ × V → ℝ × V} (hf : IsN f) {a b p q : ℝ} (h : St B f a b p q)
    (hap : a ≤ p) (hpq : p < q) (hqb : q ≤ b) (hab : b ≤ a + η) (x x' : ℝ × V) (hx : ‖x‖ = 1)
    (hx' : ‖x'‖ = 1) :
    dist (((f x).1, φ (f x).2) : ℝ × V) ((f x').1, φ (f x').2) ≤ ε := by
  have n1 := hf.nrm x
  have n2 := hf.nrm x'
  rw [hx, Prod.norm_def, Real.norm_eq_abs] at n1
  rw [hx', Prod.norm_def, Real.norm_eq_abs] at n2
  have b1 := h.bds hf hap hpq hqb x
  have b2 := h.bds hf hap hpq hqb x'
  generalize f x = y at *
  generalize f x' = y' at *
  have p1 := norm_nonneg y.2
  have p2 := norm_nonneg y'.2
  have hd : 0 < 1 / η := by positivity
  have key : |y.1 - y'.1| ≤ η ∧ |‖y.2‖ - ‖y'.2‖| ≤ η := by
    by_cases h1 : b < B
    · by_cases h2 : -B < a
      · obtain ⟨c1, c2⟩ := rng1 hη hη1 hab n1 n2 p1 p2 (b1.2 h2) (b2.2 h2) (b1.1 h1) (b2.1 h1)
        obtain ⟨c3, c4⟩ := rng1 hη hη1 hab n2 n1 p2 p1 (b2.2 h2) (b1.2 h2) (b2.1 h1) (b1.1 h1)
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · obtain ⟨c1, c2⟩ := rng2 (a := -b) (t := -y.1) hη hB (by linarith) (by rwa [abs_neg]) p1
          (by linarith [b1.1 h1])
        obtain ⟨c3, c4⟩ := rng2 (a := -b) (t := -y'.1) hη hB (by linarith) (by rwa [abs_neg]) p2
          (by linarith [b2.1 h1])
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · have h2 : -B < a := by linarith
      obtain ⟨c1, c2⟩ := rng2 (a := a) hη hB (by linarith) n1 p1 (b1.2 h2)
      obtain ⟨c3, c4⟩ := rng2 (a := a) hη hB (by linarith) n2 p2 (b2.2 h2)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hφ1 (w w' : V) (hw : ‖w'‖ ≤ 1) : dist (φ w) (φ w') ≤ |‖w‖ - ‖w'‖| + η := by
    by_cases hw0 : w = 0
    · subst hw0
      have : φ 0 = 0 := norm_eq_zero.1 (by rw [hφ.nrm, norm_zero])
      rw [this, dist_zero_left, hφ.nrm, norm_zero, zero_sub, abs_neg, abs_norm]; linarith
    by_cases hw1 : w' = 0
    · subst hw1
      have : φ 0 = 0 := norm_eq_zero.1 (by rw [hφ.nrm, norm_zero])
      rw [this, dist_zero_right, hφ.nrm, norm_zero, sub_zero, abs_norm]; linarith
    have nw := norm_pos_iff.2 hw0
    have nw' := norm_pos_iff.2 hw1
    set u := ‖w‖⁻¹ • w
    set u' := ‖w'‖⁻¹ • w'
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, nw.ne']
    have hu' : ‖u'‖ = 1 := by simp [u', norm_smul, nw'.ne']
    have e : φ w = ‖w‖ • φ u := by rw [← hφ.hom _ nw.le]; simp [u, smul_smul, nw.ne']
    have e' : φ w' = ‖w'‖ • φ u' := by rw [← hφ.hom _ nw'.le]; simp [u', smul_smul, nw'.ne']
    have e3 : φ w - φ w' = (‖w‖ - ‖w'‖) • φ u + ‖w'‖ • (φ u - φ u') := by
      rw [e, e', sub_smul, smul_sub]; abel
    rw [dist_eq_norm, e3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hφ.nrm, hu, norm_norm, mul_one, Real.norm_eq_abs]
    have := hsm u u' hu hu'
    rw [dist_eq_norm] at this
    have h5 := norm_nonneg (φ u - φ u')
    nlinarith
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]; linarith [key.1]
  · have := hφ1 y.2 y'.2 (n2 ▸ le_max_right _ _)
    dsimp only
    linarith [key.2]

private theorem hgame (F : FS V) {ε U ν B : ℝ} (hU : 0 < U) (hν : 0 < ν) (hνU : ν ≤ U)
    (hη1 : 6 * U ≤ 1) (hB : 1 / (6 * U) + 1 + 6 * U ≤ B)
    {φ : V → V} (hφ : IsN φ) (hsm : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → dist (φ u) (φ v) ≤ 6 * U)
    (hε : 3 * (6 * U) ≤ ε) (n : ℕ) : ∀ (f K : ℝ × V → ℝ × V) (a b p q : ℝ), IsN f → IsH K →
      St B (fun x => f (K x)) a b p q → U ≤ p - a → p - a + n * ν ≤ 2 * U → U ≤ b - q →
      b - q + n * ν ≤ 2 * U → p < q → b - a ≤ n * U + 6 * U →
      Win F.prod ε (fun x => ((f x).1, φ (f x).2)) := by
  have base : ∀ (f K : ℝ × V → ℝ × V) (a b p q : ℝ), IsN f → IsH K →
      St B (fun x => f (K x)) a b p q → a ≤ p → p < q → q ≤ b → b - a ≤ 6 * U →
      Win F.prod ε (fun x => ((f x).1, φ (f x).2)) := by
    intro f K a b p q hf hK h h1 h2 h3 h4
    have hh := hleaf (ε := ε) (η := 6 * U) (by positivity) hη1 hB hφ hsm hε
      (hf.comp hK.toN) h h1 h2 h3 (by linarith)
    refine .node _ K hK (.leaf _ fun u v hu hv => ?_) (.leaf _ fun u v hu hv => ?_)
    · exact hh _ _ (by rwa [F.prod.norm_fd (by simp)]) (by rwa [F.prod.norm_fd (by simp)])
    · exact hh _ _ (by rwa [F.prod.norm_fd (by simp)]) (by rwa [F.prod.norm_fd (by simp)])
  induction n with
  | zero =>
    intro f K a b p q hf hK h h1 h2 h3 h4 h5 h6
    exact base f K a b p q hf hK h (by linarith) h5 (by linarith) (by simpa using h6)
  | succ n ih =>
    intro f K a b p q hf hK h h1 h2 h3 h4 h5 h6
    by_cases h7 : b - a ≤ 6 * U
    · exact base f K a b p q hf hK h (by linarith) h5 (by linarith) h7
    push Not at h7
    have hn : 0 ≤ (n : ℝ) * ν := by positivity
    push_cast at h2 h4 h6
    obtain ⟨Q, hQ, s1, s2⟩ := h.rep (hf.comp hK.toN) (p' := p + ν) (q' := q - ν) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨k1, k2⟩ := s1.kid F (s2 (by linarith) (by linarith))
    have hN (s : ℝ) (hs : |s| = 1) : IsN (fun x => f (K (Q (h0 F (F.prod.fd s x))))) :=
      hf.comp (hK.toN.comp (hQ.toN.comp ((isH_h0 F).toN.comp (F.prod.isN hs))))
    refine .node _ (K ∘ Q ∘ h0 F) (hK.comp (hQ.comp (isH_h0 F))) ?_ ?_
    · obtain ⟨Q', hQ', s3, -⟩ := k1.rep (hN 1 (by simp)) (p' := p + U) (q' := q - ν) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact ih _ Q' p b (p + U) (q - ν) (hN 1 (by simp)) hQ' s3 (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    · obtain ⟨Q', hQ', s3, -⟩ := k2.rep (hN (-1) (by simp)) (p' := p + ν) (q' := q - U)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ih _ Q' a q (p + ν) (q - U) (hN (-1) (by simp)) hQ' s3 (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)

private theorem hstart (F : FS V) {ε : ℝ} (hε : 0 < ε) : ∃ ε' > 0, ∀ φ : V → V, IsN φ →
    (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → dist (φ u) (φ v) ≤ ε') →
    Win F.prod ε (fun x => (x.1, φ x.2)) := by
  set U := min (1 / 6) (ε / 18) with hU
  have U0 : 0 < U := by positivity
  have U1 : 6 * U ≤ 1 := by linarith [min_le_left (1 / 6) (ε / 18)]
  have U2 : 3 * (6 * U) ≤ ε := by linarith [min_le_right (1 / 6) (ε / 18)]
  refine ⟨6 * U, by positivity, fun φ hφ hsm => ?_⟩
  set B := 1 / (6 * U) + 1 + 6 * U with hB
  have hd : 0 < 1 / (6 * U) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / U)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ U0] at hn
  have hnU : (n : ℝ) * (U / n) = U := by field_simp
  have n1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast n0
    exact_mod_cast this
  refine hgame F (ν := U / n) (B := B) U0 (by positivity) (div_le_self U0.le n1) U1 le_rfl hφ hsm U2
    n (fun x => x) (qm (B - U) 0 1) (-B) B (-B + U) (B - U) IsH.id.toN
    (isH_qm (by linarith) one_pos) ?_ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  intro t v
  have hv := norm_nonneg v
  set l := ‖((t, v) : ℝ × V)‖ / ‖((qT (B - U) 0 1 t ‖v‖, v) : ℝ × V)‖ with hl
  have l0 : 0 ≤ l := by positivity
  simp only [qm, ← hl, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg l0, smul_eq_mul]
  refine ⟨fun h => ?_, fun h => ⟨?_, fun h => absurd h (lt_irrefl _)⟩,
    fun h => ⟨?_, fun h => absurd h (lt_irrefl _)⟩⟩
  · rw [qT, cl_side h]; ring
  · rw [qT, cl_top hv h]
    nlinarith [mul_nonneg l0 (sub_nonneg.2 h)]
  · rw [qT, cl_bot hv h]
    nlinarith [mul_nonneg l0 (by linarith : 0 ≤ -‖v‖ - t)]

private theorem susp (F : FS V) {ε ε' : ℝ} (h : ∀ φ : V → V, IsN φ →
    (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → dist (φ u) (φ v) ≤ ε') →
    Win F.prod ε (fun x => (x.1, φ x.2))) {φ : V → V} (hw : Win F ε' φ) (hφ : IsN φ) :
    Win F.prod ε (fun x => (x.1, φ x.2)) := by
  induction hw with
  | leaf f hf => exact h f hφ hf
  | node f H hH _ _ i1 i2 =>
    refine .node _ (fun x => (x.1, H x.2)) ⟨?_, ?_, ?_, ?_⟩ ?_ ?_
    · exact continuous_fst.prodMk (hH.cont.comp continuous_snd)
    · rintro ⟨t, v⟩ ⟨t', v'⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, hH.inj h.2⟩
    · rintro ⟨t, v⟩; simp [Prod.norm_def, hH.nrm]
    · rintro r hr ⟨t, v⟩; simp [hH.hom r hr]
    · have := i1 (hφ.comp (hH.toN.comp (F.isN (by simp))))
      convert this using 2 with x
      obtain ⟨t, v⟩ := x
      rw [F.prod_fd]
    · have := i2 (hφ.comp (hH.toN.comp (F.isN (by simp))))
      convert this using 2 with x
      obtain ⟨t, v⟩ := x
      rw [F.prod_fd]

private theorem win_prod (F : FS V) (h : ∀ ε > 0, Win F ε id) : ∀ ε > 0, Win F.prod ε id := by
  intro ε hε
  obtain ⟨ε', h0, h1⟩ := hstart F hε
  exact susp F h1 (h ε' h0) IsH.id.toN

/-- the real line with its identity height function -/
private def fsR : FS ℝ where
  y := ContinuousLinearMap.id ℝ ℝ
  e := 1
  ye := rfl
  nrm v := by simp

private theorem win_R : ∀ ε > 0, Win fsR ε id := by
  intro ε hε
  have key (s : ℝ) (u v : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      dist (fsR.fd s u) (fsR.fd s v) ≤ ε := by
    rw [Real.norm_eq_abs] at hu hv
    simp [FS.fd, fsR, hu, hv, hε.le]
  exact .node _ id IsH.id (.leaf _ (key 1)) (.leaf _ (key (-1)))

private theorem game (n : ℕ) : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (F : FS V), Module.finrank ℝ V = n + 1 ∧ ∀ ε > 0, Win F ε id := by
  induction n with
  | zero => exact ⟨ℝ, inferInstance, inferInstance, inferInstance, fsR, by simp, win_R⟩
  | succ n ih =>
    obtain ⟨V, _, _, _, F, h1, h2⟩ := ih
    exact ⟨ℝ × V, inferInstance, inferInstance, inferInstance, F.prod, by
      rw [Module.finrank_prod, h1, Module.finrank_self]; ring, win_prod F h2⟩

end StickyShrink

namespace StickyUnitriangular

/-- infinite upper triangular matrices modulo two -/
private abbrev T := IncidenceAlgebra (ZMod 2) ℕ
/-- invertible upper triangular matrices modulo two -/
private abbrev U := Tˣ

private theorem alg1 {R : Type*} [Ring R] {A B C E : R} (h : B * A = 1) :
    B * C * A - 1 - E = (C - 1 - E) + B * ((C - 1) * (A - 1) - (A - 1) * (C - 1)) := by
  have : (C - 1) * (A - 1) - (A - 1) * (C - 1) = C * A - A * C := by noncomm_ring
  rw [this, mul_sub, ← mul_assoc B A, h]
  noncomm_ring

private theorem alg2 {R : Type*} [Ring R] {A B E : R} (h : B * A = 1) (h2 : E + E = 0) :
    B - 1 - E = B * ((A - 1) * E - (A - 1 - E)) := by
  have : B * ((A - 1) * E - (A - 1 - E)) = (B * A) * E - B * A + B := by noncomm_ring
  rw [this, h]
  have h3 : E = - E := eq_neg_of_add_eq_zero_left h2
  calc _ = B - 1 + -E := by noncomm_ring
    _ = B - 1 + E := by rw [← h3]
    _ = _ := by noncomm_ring

private theorem alg3 {R : Type*} [Ring R] {A B E E' : R} (h : E' * E = 0) :
    A * B - B * A - E * E' = ((A - 1 - E) * (B - 1) + E * (B - 1 - E')) -
      ((B - 1 - E') * (A - 1) + E' * (A - 1 - E)) := by
  have : ((A - 1 - E) * (B - 1) + E * (B - 1 - E')) -
      ((B - 1 - E') * (A - 1) + E' * (A - 1 - E)) = A * B - B * A - E * E' + E' * E := by
    noncomm_ring
  rw [this, h, add_zero]

private theorem alg4 {R : Type*} [Ring R] {A B W E : R} (h : B * A * W = 1) :
    A * B * W - 1 - E = (A * B - B * A - E) * W + E * (W - 1) := by
  rw [sub_mul, sub_mul, h]; noncomm_ring

/-- entries below the `m`-th superdiagonal vanish -/
private def Fl (m : ℕ) (A : T) : Prop := ∀ i j : ℕ, j < i + m → A i j = 0

/-- the elementary matrix at `(i, j)`, which is zero for `j < i` -/
private def El (i j : ℕ) : T where
  toFun a b := if a = i ∧ b = j ∧ i ≤ j then 1 else 0
  eq_zero_of_not_le' a b h := by
    rw [ite_eq_right]; rintro ⟨rfl, rfl, h'⟩; exact h h'

private theorem El_app (i j a b : ℕ) : El i j a b = if a = i ∧ b = j ∧ i ≤ j then 1 else 0 := rfl

private theorem Fl.mono {m n : ℕ} {A : T} (h : Fl m A) (hn : n ≤ m) : Fl n A :=
  fun i j hij => h i j (by omega)

private theorem Fl.add {m : ℕ} {A B : T} (h : Fl m A) (h' : Fl m B) : Fl m (A + B) :=
  fun i j hij => by simp [h i j hij, h' i j hij]

private theorem Fl.sub {m : ℕ} {A B : T} (h : Fl m A) (h' : Fl m B) : Fl m (A - B) :=
  fun i j hij => by simp [h i j hij, h' i j hij]

private theorem Fl.zero (A : T) : Fl 0 A := fun i j hij => A.apply_eq_zero_of_not_le (by omega)

private theorem Fl.mul {m n : ℕ} {A B : T} (h : Fl m A) (h' : Fl n B) : Fl (m + n) (A * B) := by
  intro i j hij
  rw [IncidenceAlgebra.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k < i + m
  · rw [h i k hk, zero_mul]
  · rw [h' k j (by omega), mul_zero]

private theorem fl_El {i j : ℕ} : Fl (j - i) (El i j) := by
  intro a b hab
  rw [El_app, ite_eq_right]; rintro ⟨h1, h2, h3⟩; omega

private theorem El_mul {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) : El i k * El k j = El i j := by
  ext a b
  rw [IncidenceAlgebra.mul_apply]
  simp only [El_app]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single k]
    · simp [hik, hkj, hik.trans hkj]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨hik, hkj⟩) h
  · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : a = i
    · rw [ite_eq_right (c := c = k ∧ b = j ∧ k ≤ j) fun h' => h ⟨h1, h'.2.1⟩, mul_zero]
    · rw [ite_eq_right fun h' => h1 h'.1, zero_mul]

private theorem El_mul_zero {i k j : ℕ} (h : i ≠ j) : El k j * El i k = 0 := by
  ext a b
  rw [IncidenceAlgebra.mul_apply]
  simp only [El_app, IncidenceAlgebra.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : c = j
  · rw [ite_eq_right (c := c = i ∧ _), mul_zero]; rintro ⟨h2, -⟩; omega
  · rw [ite_eq_right, zero_mul]; rintro ⟨-, h2, -⟩; exact h1 h2

private theorem diag (u : U) (i : ℕ) : (u : T) i i = 1 := by
  have h : ((u : T) * ((u⁻¹ : U) : T)) i i = 1 := by simp
  rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton] at h
  generalize (u : T) i i = a at h
  generalize ((u⁻¹ : U) : T) i i = b at h
  revert a b; decide

private theorem Fl.sub_one (u : U) : Fl 1 ((u : T) - 1) := by
  intro i j hij
  rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : j < i.succ) with h | rfl
  · exact ((u : T) - 1).apply_eq_zero_of_not_le (by omega)
  · simp [diag]

/-- For `i < j`, `u` has its first nonzero entry above the diagonal at `(i, j)`. -/
private def Lead (i j : ℕ) (u : U) : Prop := Fl (j - i + 1) ((u : T) - 1 - El i j)

private theorem Lead.fl {i j : ℕ} {u : U} (h : Lead i j u) : Fl (j - i) ((u : T) - 1) := by
  have := (h.mono (Nat.le_succ _)).add (fl_El (i := i) (j := j))
  simpa using this

private theorem Lead.conj {i j : ℕ} {u : U} (h : Lead i j u) (w : U) : Lead i j (w⁻¹ * u * w) := by
  have hw := Fl.sub_one w
  have hu := h.fl
  unfold Lead at h ⊢
  have hi : ((w⁻¹ : U) : T) * (w : T) = 1 := by simp
  have e : ((w⁻¹ * u * w : U) : T) - 1 - El i j = ((u : T) - 1 - El i j) +
      ((w⁻¹ : U) : T) * (((u : T) - 1) * ((w : T) - 1) - ((w : T) - 1) * ((u : T) - 1)) := by
    push_cast
    exact alg1 hi
  rw [e]
  refine h.add ?_
  have h1 := ((hu.mul hw).mono (by omega : j - i + 1 ≤ (j - i) + 1)).sub
    ((hw.mul hu).mono (by omega : j - i + 1 ≤ 1 + (j - i)))
  exact ((Fl.zero _).mul h1).mono (by omega)

private theorem two (x : T) : x + x = 0 := by
  ext i j; simp [CharTwo.add_self_eq_zero]

private theorem Lead.inv {i j : ℕ} (hij : i < j) {u : U} (h : Lead i j u) : Lead i j u⁻¹ := by
  have hu := h.fl
  unfold Lead at h ⊢
  have hi : ((u⁻¹ : U) : T) * (u : T) = 1 := by simp
  have e : ((u⁻¹ : U) : T) - 1 - El i j =
      ((u⁻¹ : U) : T) * (((u : T) - 1) * El i j - ((u : T) - 1 - El i j)) := alg2 hi (two _)
  rw [e]
  exact ((Fl.zero _).mul (((hu.mul fl_El).mono (by omega)).sub h)).mono (by omega)

private theorem Lead.comm {i k j : ℕ} (hik : i < k) (hkj : k < j) {u v : U}
    (hu : Lead i k u) (hv : Lead k j v) : Lead i j (u * v * u⁻¹ * v⁻¹) := by
  have fu := hu.fl
  have fv := hv.fl
  have hw := Fl.sub_one (u⁻¹ * v⁻¹)
  have hi : (v : T) * (u : T) * ((u⁻¹ * v⁻¹ : U) : T) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul]; simp
  have e0 : ((u * v * u⁻¹ * v⁻¹ : U) : T) = (u : T) * (v : T) * ((u⁻¹ * v⁻¹ : U) : T) := by
    rw [mul_assoc (u * v), Units.val_mul, Units.val_mul]
  unfold Lead at hu hv ⊢
  rw [e0]
  generalize ((u⁻¹ * v⁻¹ : U) : T) = W at *
  generalize (u : T) = A at *
  generalize (v : T) = B at *
  have h : Fl (j - i + 1) (A * B - B * A - El i j) := by
    have e : A * B - B * A - El i j = ((A - 1 - El i k) * (B - 1) + El i k * (B - 1 - El k j)) -
        ((B - 1 - El k j) * (A - 1) + El k j * (A - 1 - El i k)) := by
      rw [← El_mul hik.le hkj.le]
      exact alg3 (El_mul_zero (by omega))
    rw [e]
    refine Fl.sub (Fl.add ?_ ?_) (Fl.add ?_ ?_)
    · exact (hu.mul fv).mono (by omega)
    · exact (fl_El.mul hv).mono (by omega)
    · exact (hv.mul fu).mono (by omega)
    · exact (fl_El.mul hu).mono (by omega)
  have e : A * B * W - 1 - El i j = (A * B - B * A - El i j) * W + El i j * (W - 1) := alg4 hi
  rw [e]
  exact ((h.mul (Fl.zero W)).mono (by omega)).add ((fl_El.mul hw).mono (by omega))

/-- the superdiagonal entry as a homomorphism -/
private def sup (k : ℕ) : U →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd ((u : T) k (k + 1))
  map_one' := by simp
  map_mul' u v := by
    have e : Finset.Icc k (k + 1) = {k, k + 1} := by ext x; simp; omega
    rw [← ofAdd_add, Units.val_mul, IncidenceAlgebra.mul_apply, e, Finset.sum_pair (by omega),
      diag, diag, one_mul, mul_one, add_comm]

private theorem lead_one {u : U} {k : ℕ} (h : ∀ i, (u : T) i (i + 1) = if i = k then 1 else 0) :
    Lead k (k + 1) u := by
  intro i j hij
  have hu := Fl.sub_one u
  rw [Nat.add_sub_cancel_left] at hij
  rcases Nat.lt_or_ge j (i + 1) with h1 | h1
  · rw [IncidenceAlgebra.sub_apply, hu i j h1, El_app, ite_eq_right, sub_zero]
    rintro ⟨h2, h3, -⟩; omega
  · obtain rfl : j = i + 1 := by omega
    rw [IncidenceAlgebra.sub_apply, IncidenceAlgebra.sub_apply, h i, El_app,
      IncidenceAlgebra.one_apply, ite_eq_right (by omega : ¬ i = i + 1), sub_zero]
    by_cases h4 : i = k <;> simp [h4]

/-- the entries in the window `[s, s + t]` -/
private def win (s t : ℕ) : T →* T where
  toFun A := ⟨fun i j => if j ≤ t then A (i + s) (j + s) else if i = j then 1 else 0,
    fun i j h => by
      split_ifs with h1 h2
      · exact A.apply_eq_zero_of_not_le (by omega)
      · omega
      · rfl⟩
  map_one' := by
    ext i j
    change (if j ≤ t then (1 : T) (i + s) (j + s) else if i = j then 1 else 0) = (1 : T) i j
    simp only [IncidenceAlgebra.one_apply, Nat.add_right_cancel_iff, ite_self]
  map_mul' A B := by
    ext i j
    rw [IncidenceAlgebra.mul_apply]
    change (if j ≤ t then (A * B) (i + s) (j + s) else if i = j then 1 else 0) =
      ∑ k ∈ Finset.Icc i j, (if k ≤ t then A (i + s) (k + s) else if i = k then 1 else 0) *
        (if j ≤ t then B (k + s) (j + s) else if k = j then 1 else 0)
    by_cases h : j ≤ t
    · simp only [h, ite_true]
      rw [IncidenceAlgebra.mul_apply, ← Finset.map_add_right_Icc, Finset.sum_map]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      simp [hk.2.trans h]
    · simp only [h, ite_false]
      by_cases hij : i ≤ j
      · rw [Finset.sum_eq_single j]
        · simp [h]
        · intro k _ hk; simp [hk]
        · intro h'; exact absurd (Finset.mem_Icc.2 ⟨hij, le_rfl⟩) h'
      · rw [Finset.Icc_eq_empty hij, Finset.sum_empty]
        simp; omega

private theorem win_app (s t : ℕ) (A : T) (i j : ℕ) :
    win s t A i j = if j ≤ t then A (i + s) (j + s) else if i = j then 1 else 0 := rfl

/-- matrices whose windows are elementary at the two corners do not commute -/
private theorem corner {M : ℕ} (hM : 0 < M) {u v : U}
    (hu : Lead 0 M (Units.map (win 0 M) u)) (hu' : Units.map (win M M) u = 1)
    (hv : Units.map (win 0 M) v = 1) (hv' : Lead 0 M (Units.map (win M M) v)) :
    u * v ≠ v * u := by
  have a1 : ∀ i j, i < j → j ≤ M → (u : T) i j = if i = 0 ∧ j = M then 1 else 0 := by
    intro i j h1 h2
    have := hu i j (by omega)
    rw [IncidenceAlgebra.sub_apply, IncidenceAlgebra.sub_apply, Units.coe_map, win_app, El_app,
      IncidenceAlgebra.one_apply, sub_eq_zero] at this
    simpa [h2, h1.ne] using this
  have a2 : ∀ i j, i < j → M ≤ i → j ≤ M + M → (u : T) i j = 0 := by
    intro i j h1 h2 h3
    have := congrArg (fun w : U => (w : T) (i - M) (j - M)) hu'
    simp only [Units.coe_map, win_app, Units.val_one, IncidenceAlgebra.one_apply] at this
    rwa [ite_eq_left (by omega), ite_eq_right (by omega), Nat.sub_add_cancel h2,
      Nat.sub_add_cancel (by omega)] at this
  have b1 : ∀ i j, i < j → j ≤ M → (v : T) i j = 0 := by
    intro i j h1 h2
    have := congrArg (fun w : U => (w : T) i j) hv
    simp only [Units.coe_map, win_app, Units.val_one, IncidenceAlgebra.one_apply] at this
    rwa [ite_eq_left h2, ite_eq_right (by omega)] at this
  have b2 : ∀ i j, i < j → M ≤ i → j ≤ M + M → (v : T) i j =
      if i = M ∧ j = M + M then 1 else 0 := by
    intro i j h1 h2 h3
    have := hv' (i - M) (j - M) (by omega)
    rw [IncidenceAlgebra.sub_apply, IncidenceAlgebra.sub_apply, Units.coe_map, win_app, El_app,
      IncidenceAlgebra.one_apply, sub_eq_zero] at this
    rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.sub_add_cancel h2,
      Nat.sub_add_cancel (by omega), sub_zero] at this
    rw [this]
    congr 1
    simp only [eq_iff_iff]; omega
  intro h
  have h1 := congrArg (fun w : U => (w : T) 0 (M + M)) h
  simp only [Units.val_mul, IncidenceAlgebra.mul_apply] at h1
  have e : ∀ w w' : U, (∀ i, 0 < i → i < M → (w : T) 0 i = 0 ∨ (w' : T) i (M + M) = 0) →
      (∀ i, M < i → i < M + M → (w : T) 0 i = 0 ∨ (w' : T) i (M + M) = 0) →
      ∑ x ∈ Finset.Icc 0 (M + M), (w : T) 0 x * (w' : T) x (M + M) =
        (w' : T) 0 (M + M) + (w : T) 0 M * (w' : T) M (M + M) + (w : T) 0 (M + M) := by
    intro w w' h1 h2
    rw [← Finset.sum_subset (s₁ := {0, M, M + M}) (fun x hx => by simp at hx ⊢; omega)]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, diag, diag]
      ring
    · intro x hx hx'
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hx'
      rw [mul_eq_zero]
      rcases Nat.lt_or_ge x M with h3 | h3
      · exact h1 x (by omega) h3
      · exact h2 x (by omega) (by omega)
  rw [e u v (fun i h1 h2 => .inl ?_) (fun i h1 h2 => .inr ?_),
    e v u (fun i h1 h2 => .inl ?_) (fun i h1 h2 => .inr ?_), a1 0 M hM le_rfl,
    b2 M (M + M) (by omega) le_rfl le_rfl, b1 0 M hM le_rfl] at h1
  · simp only [and_self, ite_true, zero_mul, add_zero, mul_one] at h1
    generalize (v : T) 0 (M + M) = a at h1
    generalize (u : T) 0 (M + M) = b at h1
    revert a b; decide
  · exact b1 0 i h1 h2.le
  · exact a2 i (M + M) h2 h1.le le_rfl
  · rw [a1 0 i h1 h2.le]; simp; omega
  · rw [b2 i (M + M) h2 h1.le le_rfl]; simp; omega

end StickyUnitriangular

namespace StickyMonodromy
open Set StickyCochain

variable {α β γ : Type*} [MetricSpace α] [MetricSpace β] [MetricSpace γ]
variable {G G' : Type*} [Group G] [Group G']

private theorem contr_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Set V}
    (h : Convex ℝ Y) {p : V} (hp : p ∈ Y) : Contr Y := by
  refine ⟨fun x => (1 - x.1) • p + x.1 • x.2, p, by fun_prop, fun t ht y hy => ?_, fun y _ => ?_,
    fun y _ => ?_⟩
  · exact h hp hy (by linarith [ht.2]) ht.1 (by ring)
  · simp
  · simp

private theorem contr_prod {Y : Set α} {Y' : Set β} (h : Contr Y) (h' : Contr Y') :
    Contr (Y ×ˢ Y') := by
  obtain ⟨Φ, p, h1, h2, h3, h4⟩ := h
  obtain ⟨Φ', p', h1', h2', h3', h4'⟩ := h'
  refine ⟨fun x => (Φ (x.1, x.2.1), Φ' (x.1, x.2.2)), (p, p'), ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.prodMk ?_ ?_
    · exact h1.comp (by fun_prop) fun x hx => ⟨hx.1, hx.2.1⟩
    · exact h1'.comp (by fun_prop) fun x hx => ⟨hx.1, hx.2.2⟩
  · exact fun t ht y hy => ⟨h2 t ht _ hy.1, h2' t ht _ hy.2⟩
  · exact fun y hy => Prod.ext (h3 _ hy.1) (h3' _ hy.2)
  · exact fun y hy => Prod.ext (h4 _ hy.1) (h4' _ hy.2)

/-- half spheres are contractible -/
private theorem contr_half {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V →L[ℝ] ℝ)
    {e : V}
    (he : ‖e‖ = 1) (hl : l e = 1) : Contr {x : V | ‖x‖ = 1 ∧ 0 ≤ l x} := by
  have ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ {x : V | ‖x‖ = 1 ∧ 0 ≤ l x}, (1 - t) • e + t • y ≠ 0 := by
    rintro t ⟨t0, t1⟩ y ⟨hy, hy'⟩ h
    have h1 := congrArg l h
    simp only [map_add, map_smul, hl, smul_eq_mul, mul_one, map_zero] at h1
    have h2 := mul_nonneg t0 hy'
    have h3 : t = 1 := by linarith
    subst h3
    simp only [sub_self, zero_smul, one_smul, zero_add] at h
    rw [h, norm_zero] at hy
    exact zero_ne_one hy
  refine ⟨fun x => ‖(1 - x.1) • e + x.1 • x.2‖⁻¹ • ((1 - x.1) • e + x.1 • x.2), e, ?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) ?_) (by fun_prop)
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact norm_ne_zero_iff.2 (ne t ht y hy)
  · intro t ht y hy
    have h1 := norm_pos_iff.2 (ne t ht y hy)
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne'], ?_⟩
    simp only [map_smul, map_add, hl, smul_eq_mul, mul_one]
    have h2 := mul_nonneg ht.1 hy.2
    exact mul_nonneg (inv_nonneg.2 h1.le) (by linarith [ht.2])
  · intro y hy
    simp [hy.1]
  · intro y hy
    simp [he]

private theorem ZG.pull {X : Set α} {Y : Set β} (hY : IsCompact Y) {δ : ℝ} (hδ : 0 < δ)
    {r : α → α → G}
    (h : ZG X δ r) {f : β → α} (hf : ContinuousOn f Y) (hm : ∀ y ∈ Y, f y ∈ X) :
    ∃ η > 0, ZG Y η fun x y => r (f x) (f y) := by
  obtain ⟨η, h0, h1⟩ := ucont hY hf hδ
  exact ⟨η, h0, fun x hx y hy z hz i1 i2 i3 => h _ (hm x hx) _ (hm y hy) _ (hm z hz)
    (h1 x hx y hy i1) (h1 y hy z hz i2) (h1 x hx z hz i3)⟩

/-- `F` trivialises the cocycle `r` on `Y` -/
private def Tv (r : β → β → G) (Y : Set β) (F : β → G) : Prop :=
  ∃ η > 0, ∀ x ∈ Y, ∀ y ∈ Y, dist x y < η → r x y = (F x)⁻¹ * F y

private theorem Tv.exist {X : Set α} {Y : Set β} (hY : IsCompact Y) (hc : Contr Y) {δ : ℝ}
    (hδ : 0 < δ)
    {r : α → α → G} (h : ZG X δ r) {f : β → α} (hf : ContinuousOn f Y) (hm : ∀ y ∈ Y, f y ∈ X) :
    ∃ F, Tv (fun x y => r (f x) (f y)) Y F := by
  obtain ⟨η, h0, h1⟩ := ZG.pull hY hδ h hf hm
  obtain ⟨η', h0', F, hF⟩ := hc.trivG hY h0 h1
  exact ⟨F, η', h0', hF⟩

private theorem Tv.mono {r : β → β → G} {Y Y' : Set β} {F : β → G} (h : Tv r Y F) (hY : Y' ⊆ Y) :
    Tv r Y' F := by
  obtain ⟨η, h0, h1⟩ := h
  exact ⟨η, h0, fun x hx y hy => h1 x (hY hx) y (hY hy)⟩

private theorem Tv.pull {r : β → β → G} {Y : Set β} {F : β → G} (h : Tv r Y F) {Z : Set γ}
    (hZ : IsCompact Z) {f : γ → β} (hf : ContinuousOn f Z) (hm : ∀ z ∈ Z, f z ∈ Y) :
    Tv (fun x y => r (f x) (f y)) Z (fun x => F (f x)) := by
  obtain ⟨η, h0, h1⟩ := h
  obtain ⟨η', h0', h1'⟩ := ucont hZ hf h0
  exact ⟨η', h0', fun x hx y hy hd => h1 _ (hm x hx) _ (hm y hy) (h1' x hx y hy hd)⟩

private theorem Tv.uniq {r r' : β → β → G} {J : Set β} (hJ : IsPreconnected J) {F F' : β → G}
    (h : Tv r J F) (h' : Tv r' J F') (e : ∀ x ∈ J, ∀ y ∈ J, r x y = r' x y) :
    ∀ x ∈ J, ∀ y ∈ J, (F x)⁻¹ * F y = (F' x)⁻¹ * F' y := by
  obtain ⟨η, h0, h1⟩ := h
  obtain ⟨η', h0', h1'⟩ := h'
  have key := locconst (f := fun x => F' x * (F x)⁻¹) hJ (lt_min h0 h0') fun x hx y hy hd => by
    have e1 := h1 x hx y hy (hd.trans_le (min_le_left _ _))
    have e2 := h1' x hx y hy (hd.trans_le (min_le_right _ _))
    rw [← e x hx y hy, e1] at e2
    have e3 : F y = F x * ((F' x)⁻¹ * F' y) := by rw [← e2]; group
    rw [e3]; group
  intro x hx y hy
  have := key x hx y hy
  have e3 : F' y = F' x * (F x)⁻¹ * F y := by rw [this]; group
  rw [e3]; group

omit [MetricSpace α] in
/-- two trivialisations have the same increments along a common path -/
private theorem cmp {r : α → α → G} {f : β → α} {g : γ → α} {Y : Set β} {Y' : Set γ} {F : β → G}
    {F' : γ → G} (h : Tv (fun x y => r (f x) (f y)) Y F) (h' : Tv (fun x y => r (g x) (g y)) Y' F')
    (a : ℝ → β) (b : ℝ → γ) (ha : Continuous a) (hb : Continuous b)
    (m : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Y) (m' : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ Y')
    (e : ∀ t ∈ Icc (0 : ℝ) 1, f (a t) = g (b t)) :
    (F (a 0))⁻¹ * F (a 1) = (F' (b 0))⁻¹ * F' (b 1) := by
  refine Tv.uniq (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (h.pull isCompact_Icc ha.continuousOn m) (h'.pull isCompact_Icc hb.continuousOn m') ?_
    0 (by simp) 1 (by simp)
  intro x hx y hy
  rw [e x hx, e y hy]

/-- the boundary of the square -/
private abbrev bd : Set (ℝ × ℝ) := {p | ‖p‖ = 1}

/-- the upper and lower halves of the boundary of the square -/
private def hf (s : ℝ) : Set (ℝ × ℝ) := {p | ‖p‖ = 1 ∧ 0 ≤ s * p.2}

private theorem isCompact_bd : IsCompact bd := by
  have : bd = Metric.sphere (0 : ℝ × ℝ) 1 := by ext; simp
  rw [this]; exact isCompact_sphere _ _

private theorem isCompact_hf (s : ℝ) : IsCompact (hf s) :=
  isCompact_bd.inter_right (t := {p : ℝ × ℝ | 0 ≤ s * p.2})
    (isClosed_le continuous_const (by fun_prop))

private theorem hf_sub (s : ℝ) : hf s ⊆ bd := fun _ h => h.1

private theorem contr_hf {s : ℝ} (hs : s = 1 ∨ s = -1) : Contr (hf s) := by
  have h := contr_half (V := ℝ × ℝ) (s • ContinuousLinearMap.snd ℝ ℝ ℝ) (e := (0, s))
    (by rcases hs with rfl | rfl <;> simp [Prod.norm_def])
    (by rcases hs with rfl | rfl <;> simp)
  simpa [hf] using h

/-- the base point of the boundary of the square -/
private abbrev P : ℝ × ℝ := (1, 0)
/-- the point of the boundary of the square opposite to the base point -/
private abbrev Q : ℝ × ℝ := (-1, 0)

private theorem P_mem (s : ℝ) : P ∈ hf s := by simp [hf, Prod.norm_def]
private theorem Q_mem (s : ℝ) : Q ∈ hf s := by simp [hf, Prod.norm_def]
private theorem P_bd : P ∈ bd := (P_mem 1).1

/-- `g` is the monodromy of the cocycle `r` around the boundary of the square -/
private def IsMon (r : ℝ × ℝ → ℝ × ℝ → G) (g : G) : Prop :=
  ∃ F₁ F₂, Tv r (hf 1) F₁ ∧ Tv r (hf (-1)) F₂ ∧
  g = (F₁ P)⁻¹ * F₁ Q * (F₂ Q)⁻¹ * F₂ P

private theorem IsMon.exist {X : Set α} {δ : ℝ} (hδ : 0 < δ) {r : α → α → G} (h : ZG X δ r)
    {f : ℝ × ℝ → α} (hc : ContinuousOn f bd) (hm : ∀ y ∈ bd, f y ∈ X) :
    ∃ g, IsMon (fun x y => r (f x) (f y)) g := by
  obtain ⟨F₁, h1⟩ := Tv.exist (isCompact_hf 1) (contr_hf (.inl rfl)) hδ h
    (hc.mono (hf_sub _)) fun y hy => hm y hy.1
  obtain ⟨F₂, h2⟩ := Tv.exist (isCompact_hf (-1)) (contr_hf (.inr rfl)) hδ h
    (hc.mono (hf_sub _)) fun y hy => hm y hy.1
  exact ⟨_, F₁, F₂, h1, h2, rfl⟩

private theorem contr_preconn {Y : Set β} (h : Contr Y) : IsPreconnected Y := by
  obtain ⟨Φ, p, h1, h2, h3, h4⟩ := h
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact isPreconnected_empty
  have hp : p ∈ Y := h4 y₀ hy₀ ▸ h2 0 (by simp) y₀ hy₀
  refine isPreconnected_of_forall p fun y hy => ⟨(fun t => Φ (t, y)) '' Icc 0 1, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; exact h2 t ht y hy
  · exact ⟨0, by simp, h4 y hy⟩
  · exact ⟨1, by simp, h3 y hy⟩
  · exact isPreconnected_Icc.image _ (h1.comp (by fun_prop) fun t ht => ⟨ht, hy⟩)

private theorem IsMon.uniq {r r' : ℝ × ℝ → ℝ × ℝ → G} {g g' : G} (h : IsMon r g) (h' : IsMon r' g')
    (e : ∀ x ∈ bd, ∀ y ∈ bd, r x y = r' x y) : g = g' := by
  obtain ⟨F₁, F₂, h1, h2, rfl⟩ := h
  obtain ⟨F₁', F₂', h1', h2', rfl⟩ := h'
  have e1 := h1.uniq (contr_preconn (contr_hf (.inl rfl))) h1'
    (fun x hx y hy => e x hx.1 y hy.1) P (P_mem _) Q (Q_mem _)
  have e2 := h2.uniq (contr_preconn (contr_hf (.inr rfl))) h2'
    (fun x hx y hy => e x hx.1 y hy.1) Q (Q_mem _) P (P_mem _)
  rw [e1, mul_assoc, e2, ← mul_assoc]

private theorem IsMon.map {r : ℝ × ℝ → ℝ × ℝ → G} {g : G} (h : IsMon r g) (f : G →* G') :
    IsMon (fun x y => f (r x y)) (f g) := by
  obtain ⟨F₁, F₂, ⟨η, h0, h1⟩, ⟨η', h0', h1'⟩, rfl⟩ := h
  refine ⟨fun x => f (F₁ x), fun x => f (F₂ x), ⟨η, h0, fun x hx y hy hd => ?_⟩,
    ⟨η', h0', fun x hx y hy hd => ?_⟩, by simp⟩
  · simp [h1 x hx y hy hd]
  · simp [h1' x hx y hy hd]

private theorem IsMon.gauge {r r' : ℝ × ℝ → ℝ × ℝ → G} {g : G} (h : IsMon r g) {b : ℝ × ℝ → G}
    {η : ℝ}
    (h0 : 0 < η) (e : ∀ x ∈ bd, ∀ y ∈ bd, dist x y < η → r' x y = (b x)⁻¹ * r x y * b y) :
    IsMon r' ((b P)⁻¹ * g * b P) := by
  obtain ⟨F₁, F₂, ⟨η₁, h1, h1'⟩, ⟨η₂, h2, h2'⟩, rfl⟩ := h
  refine ⟨fun x => F₁ x * b x, fun x => F₂ x * b x, ⟨min η η₁, lt_min h0 h1,
      fun x hx y hy hd => ?_⟩,
    ⟨min η η₂, lt_min h0 h2, fun x hx y hy hd => ?_⟩, by group⟩
  · rw [e x hx.1 y hy.1 (hd.trans_le (min_le_left _ _)),
      h1' x hx y hy (hd.trans_le (min_le_right _ _))]; group
  · rw [e x hx.1 y hy.1 (hd.trans_le (min_le_left _ _)),
      h2' x hx y hy (hd.trans_le (min_le_right _ _))]; group

/-- freely homotopic loops have conjugate monodromy -/
private theorem IsMon.hty {X : Set α} {δ : ℝ} (hδ : 0 < δ) {r : α → α → G} (h : ZG X δ r)
    {Φ : ℝ × (ℝ × ℝ) → α} (hc : ContinuousOn Φ (Icc 0 1 ×ˢ bd))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ bd, Φ (t, y) ∈ X) {g g' : G}
    (h0 : IsMon (fun x y => r (Φ (0, x)) (Φ (0, y))) g)
    (h1 : IsMon (fun x y => r (Φ (1, x)) (Φ (1, y))) g') : ∃ w, g' = w⁻¹ * g * w := by
  obtain ⟨η, e0, b, hb⟩ := htyG isCompact_bd hc hm hδ h
  exact ⟨b P, h1.uniq (h0.gauge e0 hb) fun _ _ _ _ => rfl⟩

/-- loops which bound a disc have trivial monodromy -/
private theorem IsMon.disc {X : Set α} {δ : ℝ} (hδ : 0 < δ) {r : α → α → G} (h : ZG X δ r)
    {f : ℝ × ℝ → α} (hc : ContinuousOn f {p | ‖p‖ ≤ 1}) (hm : ∀ y, ‖y‖ ≤ 1 → f y ∈ X) {g : G}
    (hg : IsMon (fun x y => r (f x) (f y)) g) : g = 1 := by
  have e : {p : ℝ × ℝ | ‖p‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  obtain ⟨F, hF⟩ := Tv.exist (Y := {p : ℝ × ℝ | ‖p‖ ≤ 1}) (e ▸ isCompact_closedBall _ _)
    (contr_convex (e ▸ convex_closedBall _ _) (p := 0) (by simp)) hδ h hc hm
  have hs (s : ℝ) : hf s ⊆ {p : ℝ × ℝ | ‖p‖ ≤ 1} := fun p hp => hp.1.le
  exact hg.uniq ⟨F, F, hF.mono (hs _), hF.mono (hs _), by group⟩ fun _ _ _ _ => rfl

private theorem torus_alg {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ e₁ e₂ e₃ e₄ g g' : G}
    (h1 : a₁⁻¹ * a₂ = b₁⁻¹ * b₂) (h2 : a₃⁻¹ * a₄ = b₃⁻¹ * b₄) (h3 : c₁⁻¹ * c₂ = e₁⁻¹ * e₂)
    (h4 : c₃⁻¹ * c₄ = e₃⁻¹ * e₄) (h5 : a₁⁻¹ * a₃ = c₁⁻¹ * c₃) (h6 : a₂⁻¹ * a₄ = c₂⁻¹ * c₄)
    (h7 : b₁⁻¹ * b₃ = e₁⁻¹ * e₃) (h8 : b₂⁻¹ * b₄ = e₂⁻¹ * e₄)
    (hg : g = a₁⁻¹ * a₃ * b₃⁻¹ * b₁) (hg' : g' = a₁⁻¹ * a₂ * c₂⁻¹ * c₁) : g * g' = g' * g := by
  have k1 : b₂ = b₁ * a₁⁻¹ * a₂ := by rw [mul_assoc, h1]; group
  have k2 : b₄ = b₃ * a₃⁻¹ * a₄ := by rw [mul_assoc, h2]; group
  have k3 : c₃ = c₁ * a₁⁻¹ * a₃ := by rw [mul_assoc, h5]; group
  have k4 : c₄ = c₂ * a₂⁻¹ * a₄ := by rw [mul_assoc, h6]; group
  have k5 : e₃ = e₁ * b₁⁻¹ * b₃ := by rw [mul_assoc, h7]; group
  have k6 : e₄ = e₂ * b₂⁻¹ * b₄ := by rw [mul_assoc, h8]; group
  have k7 : e₂ = e₁ * c₁⁻¹ * c₂ := by rw [mul_assoc, h3]; group
  rw [k3, k4, k5, k6, k7, k1, k2] at h4
  have h9 := congrArg (fun t => a₃ * t * (a₄⁻¹ * a₃ * b₃⁻¹ * b₁ * a₁⁻¹)) h4
  have key : Commute (a₃ * b₃⁻¹ * b₁ * a₁⁻¹) (a₁ * c₁⁻¹ * c₂ * a₂⁻¹) := by
    calc _ = _ := by group
      _ = _ := h9.symm
      _ = _ := by group
  have k8 := key.inv_right.eq
  calc g * g' = a₁⁻¹ * ((a₃ * b₃⁻¹ * b₁ * a₁⁻¹) * (a₁ * c₁⁻¹ * c₂ * a₂⁻¹)⁻¹) * a₁ := by
        rw [hg, hg']; group
    _ = g' * g := by rw [k8, hg, hg']; group

/-- the two monodromies on a torus commute -/
private theorem IsMon.torus {X : Set α} {δ : ℝ} (hδ : 0 < δ) {r : α → α → G} (h : ZG X δ r)
    {f : (ℝ × ℝ) × (ℝ × ℝ) → α} (hc : ContinuousOn f (bd ×ˢ bd)) (hm : ∀ y ∈ bd ×ˢ bd, f y ∈ X)
    {g g' : G} (hg : IsMon (fun x y => r (f (x, P)) (f (y, P))) g)
    (hg' : IsMon (fun x y => r (f (P, x)) (f (P, y))) g') : g * g' = g' * g := by
  have ex (s s' : ℝ) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
      ∃ F, Tv (fun x y => r (f x) (f y)) (hf s ×ˢ hf s') F :=
    Tv.exist ((isCompact_hf s).prod (isCompact_hf s')) (contr_prod (contr_hf hs) (contr_hf hs'))
      hδ h
      (hc.mono (prod_mono (hf_sub _) (hf_sub _))) fun y hy => hm y ⟨hy.1.1, hy.2.1⟩
  obtain ⟨A, hA⟩ := ex 1 1 (.inl rfl) (.inl rfl)
  obtain ⟨B, hB⟩ := ex (-1) 1 (.inr rfl) (.inl rfl)
  obtain ⟨C, hC⟩ := ex 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨E, hE⟩ := ex (-1) (-1) (.inr rfl) (.inr rfl)
  have sl1 {s s' : ℝ} {F} (hF : Tv (fun x y => r (f x) (f y)) (hf s ×ˢ hf s') F) {y : ℝ × ℝ}
      (hy : y ∈ hf s') : Tv (fun x x' => r (f (x, y)) (f (x', y))) (hf s) fun x => F (x, y) :=
    hF.pull (isCompact_hf s) (f := fun x => (x, y)) (by fun_prop) fun x hx => ⟨hx, hy⟩
  have sl2 {s s' : ℝ} {F} (hF : Tv (fun x y => r (f x) (f y)) (hf s ×ˢ hf s') F) {x : ℝ × ℝ}
      (hx : x ∈ hf s) : Tv (fun y y' => r (f (x, y)) (f (x, y'))) (hf s') fun y => F (x, y) :=
    hF.pull (isCompact_hf s') (f := fun y => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩
  have e1 := hg.uniq ⟨_, _, sl1 hA (P_mem _), sl1 hB (P_mem _), rfl⟩ fun _ _ _ _ => rfl
  have e2 := hg'.uniq ⟨_, _, sl2 hA (P_mem _), sl2 hC (P_mem _), rfl⟩ fun _ _ _ _ => rfl
  have u1 (x) (hx : ∀ s, x ∈ hf s) := (sl2 hA (hx _)).uniq (contr_preconn (contr_hf (.inl rfl)))
    (sl2 hB (hx _)) (fun _ _ _ _ => rfl) P (P_mem _) Q (Q_mem _)
  have u2 (x) (hx : ∀ s, x ∈ hf s) := (sl2 hC (hx _)).uniq (contr_preconn (contr_hf (.inr rfl)))
    (sl2 hE (hx _)) (fun _ _ _ _ => rfl) P (P_mem _) Q (Q_mem _)
  have u3 (y) (hy : ∀ s, y ∈ hf s) := (sl1 hA (hy _)).uniq (contr_preconn (contr_hf (.inl rfl)))
    (sl1 hC (hy _)) (fun _ _ _ _ => rfl) P (P_mem _) Q (Q_mem _)
  have u4 (y) (hy : ∀ s, y ∈ hf s) := (sl1 hB (hy _)).uniq (contr_preconn (contr_hf (.inr rfl)))
    (sl1 hE (hy _)) (fun _ _ _ _ => rfl) P (P_mem _) Q (Q_mem _)
  have a1 := u1 P P_mem
  have a2 := u1 Q Q_mem
  have a3 := u2 P P_mem
  have a4 := u2 Q Q_mem
  have a5 := u3 P P_mem
  have a6 := u3 Q Q_mem
  have a7 := u4 P P_mem
  have a8 := u4 Q Q_mem
  exact torus_alg a1 a2 a3 a4 a5 a6 a7 a8 e1 e2

end StickyMonodromy

namespace StickyHook
open Set StickyCochain StickyMonodromy

/-- position of the hook along the collar -/
private def Yf (c ρ y : ℝ) : ℝ := max 0 (|y| - c) * ((1 + c * ρ) / (1 - c)) - c * ρ

/-- position of the hook across the slice -/
private def Uf (c ρ y : ℝ) : ℝ := ρ * max (-1) (min (y / c) 1)

/-- the radius of the strand at depth `p` -/
private def rr (p : ℝ) : ℝ := (5 + p) / 8

/-- the open solid hook in the slice -/
private def Ho (c : ℝ) (Y U V : ℝ) : Prop :=
  |V| < 1 / 4 ∧ |U| < 3 / 4 ∧ -(3 / 4 * c) < Y ∧ (1 / 2 < |U| ∨ Y < -(1 / 2 * c))

/-- the slice minus the two hooks -/
private def Zc (c : ℝ) : Set (ℝ × (ℝ × ℝ)) := {x | |x.1| ≤ 1 ∧ ‖x.2‖ ≤ 1 ∧ ¬ Ho c x.1 x.2.1 x.2.2 ∧
  ¬ Ho c (-x.1) x.2.2 x.2.1}

/-- the first hooked tube in the slice -/
private def k1 (c : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (Yf c (rr x.2.1) x.1, (Uf c (rr x.2.1) x.1, x.2.2 / 4))
/-- The second linking tube, obtained by composing `k1 c` with `(Y, U, V) ↦ (-Y, V, U)`
(reflecting height and swapping normal coordinates on the output of `k1 c`). -/
private def k2 (c : ℝ) (x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (-Yf c (rr x.2.1) x.1, (x.2.2 / 4, Uf c (rr x.2.1) x.1))

private theorem cont_Yf {c : ℝ} : Continuous fun x : ℝ × ℝ => Yf c x.1 x.2 := by unfold Yf; fun_prop
private theorem cont_Uf {c : ℝ} : Continuous fun x : ℝ × ℝ => Uf c x.1 x.2 := by unfold Uf; fun_prop

private theorem cont_k1 (c : ℝ) : Continuous (k1 c) := by
  have h : Continuous fun x : ℝ × (ℝ × ℝ) => (rr x.2.1, x.1) := by unfold rr; fun_prop
  unfold k1
  exact (cont_Yf.comp h).prodMk ((cont_Uf.comp h).prodMk (by fun_prop))

private theorem cont_k2 (c : ℝ) : Continuous (k2 c) := by
  have h : Continuous fun x : ℝ × (ℝ × ℝ) => (rr x.2.1, x.1) := by unfold rr; fun_prop
  unfold k2
  exact (cont_Yf.comp h).neg.prodMk
    ((by fun_prop : Continuous fun x : ℝ × (ℝ × ℝ) => x.2.2 / 4).prodMk (cont_Uf.comp h))

variable {c : ℝ}

private theorem Yf_out {ρ y : ℝ} (h : c ≤ |y|) :
    Yf c ρ y = (|y| - c) * ((1 + c * ρ) / (1 - c)) - c * ρ := by
  rw [Yf, max_eq_right (by linarith)]

private theorem Yf_in {ρ y : ℝ} (h : |y| ≤ c) : Yf c ρ y = -(c * ρ) := by
  rw [Yf, max_eq_left (by linarith)]; ring

private theorem Yf_one (h1 : c < 1) {ρ y : ℝ} (h : |y| = 1) : Yf c ρ y = 1 := by
  have : 1 - c ≠ 0 := by linarith
  rw [Yf, h, max_eq_right (by linarith)]; field_simp; ring

private theorem Uf_in (h0 : 0 < c) {ρ y : ℝ} (h : |y| ≤ c) : Uf c ρ y = ρ * (y / c) := by
  rw [abs_le] at h
  rw [Uf, min_eq_left ((div_le_one h0).2 h.2), max_eq_right]
  rw [le_div_iff₀ h0]; linarith

private theorem Uf_pos (h0 : 0 < c) {ρ y : ℝ} (h : c ≤ y) : Uf c ρ y = ρ := by
  rw [Uf, min_eq_right ((one_le_div h0).2 h), max_eq_right (by norm_num), mul_one]

private theorem Uf_neg (h0 : 0 < c) {ρ y : ℝ} (h : y ≤ -c) : Uf c ρ y = -ρ := by
  have : y / c ≤ -1 := by rw [div_le_iff₀ h0]; linarith
  rw [Uf, min_eq_left (by linarith), max_eq_left this]; ring

/-- bounds for the hook -/
private theorem Yf_bd (h0 : 0 < c) (h1 : c < 1) {ρ y : ℝ} (hρ : 0 ≤ ρ) (h : |y| ≤ 1) :
    -(c * ρ) ≤ Yf c ρ y ∧ Yf c ρ y ≤ 1 := by
  have h2 : 0 < 1 - c := by linarith
  have h3 : 0 < (1 + c * ρ) / (1 - c) := by positivity
  rcases le_total |y| c with h4 | h4
  · rw [Yf_in h4]; exact ⟨le_rfl, by nlinarith⟩
  · rw [Yf_out h4]
    have h5 : (1 - c) * ((1 + c * ρ) / (1 - c)) = 1 + c * ρ := by field_simp
    exact ⟨by nlinarith, by nlinarith⟩

private theorem Uf_bd {ρ y : ℝ} (hρ : 0 ≤ ρ) : |Uf c ρ y| ≤ ρ := by
  rw [Uf, abs_mul, abs_of_nonneg hρ]
  refine mul_le_of_le_one_right hρ
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)

/-- the hook is a level set -/
private theorem hook (h0 : 0 < c) {ρ y : ℝ} (hρ : 0 ≤ ρ) :
    |Uf c ρ y| = ρ ∨ Yf c ρ y = -(c * ρ) := by
  rcases le_total |y| c with h | h
  · exact .inr (Yf_in h)
  · left
    rcases le_abs'.1 h with h | h
    · rw [Uf_neg h0 h, abs_neg, abs_of_nonneg hρ]
    · rw [Uf_pos h0 h, abs_of_nonneg hρ]

private theorem rr_bd {p : ℝ} (h : |p| ≤ 1) : 1 / 2 ≤ rr p ∧ rr p ≤ 3 / 4 := by
  rw [abs_le] at h; unfold rr; constructor <;> linarith

private theorem bd_iff {p : ℝ × ℝ} : ‖p‖ = 1 ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ (|p.1| = 1 ∨ |p.2| = 1) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · intro h
    refine ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _, ?_⟩
    rcases max_choice |p.1| |p.2| with h' | h' <;> rw [h'] at h <;> simp [h]
  · rintro ⟨h1, h2, h3 | h3⟩
    · rw [h3, max_eq_left h2]
    · rw [h3, max_eq_right h1]

/-- The boundary (`‖p‖ = 1`) of the first tube lies outside the open hooks. -/
private theorem k1_mem (h0 : 0 < c) (h1 : c < 1) {y : ℝ} (hy : |y| ≤ 1) {p : ℝ × ℝ} (hp : ‖p‖ = 1) :
    k1 c (y, p) ∈ Zc c := by
  obtain ⟨p1, p2, hp⟩ := bd_iff.1 hp
  obtain ⟨r1, r2⟩ := rr_bd p1
  have hr : 0 ≤ rr p.1 := by linarith
  obtain ⟨y1, y2⟩ := Yf_bd h0 h1 hr hy
  have u1 := Uf_bd (c := c) (y := y) hr
  have hk := hook h0 (y := y) hr
  have hq : |p.2 / 4| ≤ 1 / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  refine ⟨abs_le.2 ⟨by dsimp only [k1]; nlinarith, y2⟩, ?_, ?_, ?_⟩
  · simp only [k1, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith) (by linarith)
  · rintro ⟨a1, a2, a3, a4⟩
    simp only [k1] at a1 a2 a3 a4
    rcases hp with hp | hp
    · rcases (abs_eq zero_le_one).1 hp with hp | hp
      · have e : rr p.1 = 3 / 4 := by rw [hp]; norm_num [rr]
        rw [e] at hk a2 a3
        rcases hk with hk | hk <;> linarith
      · have e : rr p.1 = 1 / 2 := by rw [hp]; norm_num [rr]
        rw [e] at a4 u1 y1
        rcases a4 with hk | hk <;> linarith
    · rw [abs_div, hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at a1; linarith
  · rintro ⟨a1, a2, a3, a4⟩
    simp only [k1] at a1 a2 a3 a4
    rcases hk with hk | hk
    · rw [hk] at a1; linarith
    · rw [hk] at a4
      rcases a4 with a4 | a4
      · linarith
      · nlinarith

private theorem k2_mem (h0 : 0 < c) (h1 : c < 1) {y : ℝ} (hy : |y| ≤ 1) {p : ℝ × ℝ} (hp : ‖p‖ = 1) :
    k2 c (y, p) ∈ Zc c := by
  obtain ⟨h1, h2, h3, h4⟩ := k1_mem h0 h1 hy hp
  refine ⟨by simpa [k1, k2] using h1, ?_, by simpa [k1, k2] using h4, by simpa [k1, k2] using h3⟩
  rw [Prod.norm_def, max_comm] at h2
  simpa [k1, k2, Prod.norm_def] using h2

end StickyHook

namespace StickyHook
open Set StickyCochain StickyMonodromy

variable {G : Type*} [Group G] {c : ℝ}

private theorem cmp' {α β γ : Type*} [MetricSpace β] [MetricSpace γ] {r : α → α → G} {f : β → α}
    {g : γ → α} {Y : Set β} {Y' : Set γ} {F : β → G}
    {F' : γ → G} (h : Tv (fun x y => r (f x) (f y)) Y F) (h' : Tv (fun x y => r (g x) (g y)) Y' F')
    (a : ℝ → β) (b : ℝ → γ) {p q : β} {p' q' : γ} (ha : Continuous a) (hb : Continuous b)
    (m : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a t ∈ Y ∧ b t ∈ Y' ∧ f (a t) = g (b t))
    (a0 : a 0 = p) (a1 : a 1 = q) (b0 : b 0 = p') (b1 : b 1 = q') :
    (F p)⁻¹ * F q = (F' p')⁻¹ * F' q' := by
  subst a0 a1 b0 b1
  exact cmp h h' a b ha hb (fun t ht => (m t ht.1 ht.2).1) (fun t ht => (m t ht.1 ht.2).2.1)
    fun t ht => (m t ht.1 ht.2).2.2

/-- the loop around the two strands of the first hook -/
private def fl (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (1, (3 / 4 * p.1, 1 / 4 * p.2))

/-- the loop which runs along the first hook and closes up through the gap -/
private def la (c : ℝ) (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) :=
  ((1 - 1 / 2 * c) / 2 + (1 + 1 / 2 * c) / 2 * p.1, (1 / 2 * p.2, 0))

private theorem mem_hf {s : ℝ} (hs : s = 1 ∨ s = -1) {p q : ℝ} (hp : |p| ≤ 1) (h0 : 0 ≤ q)
    (h1 : q ≤ 1)
    (h : |p| = 1 ∨ q = 1) : (p, s * q) ∈ hf s := by
  have h2 : |s * q| = q := by rcases hs with rfl | rfl <;> simp [abs_of_nonneg h0]
  refine ⟨bd_iff.2 ⟨hp, by rwa [h2], by rwa [h2]⟩, ?_⟩
  rcases hs with rfl | rfl <;> simp [h0]

private theorem fl_hty (h1 : c < 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {p : ℝ × ℝ}
    (hp : ‖p‖ = 1) : ((1, ((1 - t / 4) * p.1, (1 - 3 * t / 4) * p.2)) : ℝ × (ℝ × ℝ)) ∈ Zc c := by
  obtain ⟨p1, p2, hp⟩ := bd_iff.1 hp
  have e1 : |(1 - t / 4) * p.1| = (1 - t / 4) * |p.1| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  have e2 : |(1 - 3 * t / 4) * p.2| = (1 - 3 * t / 4) * |p.2| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [Prod.norm_def, Real.norm_eq_abs, e1, e2]
    exact max_le (by nlinarith [abs_nonneg p.1]) (by nlinarith [abs_nonneg p.2])
  · rintro ⟨a1, a2, -, -⟩
    simp only [e1, e2] at a1 a2
    rcases hp with hp | hp
    · rw [hp] at a2; linarith
    · rw [hp] at a1; linarith
  · rintro ⟨-, -, a3, -⟩
    simp only at a3
    linarith

private theorem la_hty (h0 : 0 < c) (h1 : c < 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {p : ℝ × ℝ}
    (hp : ‖p‖ = 1) : (((1 - t) * ((1 - 1 / 2 * c) / 2 + (1 + 1 / 2 * c) / 2 * p.1) +
      t * (c * rr p.1),
      (((1 - t) / 2 + t / 4) * p.2, 0)) : ℝ × (ℝ × ℝ)) ∈ Zc c := by
  obtain ⟨p1, p2, hp⟩ := bd_iff.1 hp
  have e2 : |((1 - t) / 2 + t / 4) * p.2| = ((1 - t) / 2 + t / 4) * |p.2| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
  have b0 := abs_le.1 p1
  have q1 : 0 ≤ t * c := by positivity
  have q2 : 0 ≤ (1 - t) * c := mul_nonneg (by linarith) h0.le
  have q3 : 0 ≤ (1 - t) * (1 - c) := mul_nonneg (by linarith) (by linarith)
  have q4 : 0 ≤ t * (1 - c) := mul_nonneg t0 (by linarith)
  have q5 : 0 ≤ (1 - t) * (1 + 1 / 2 * c) := mul_nonneg (by linarith) (by linarith)
  have l1 : -(1 / 2 * c) ≤ (1 - t) * ((1 - 1 / 2 * c) / 2 + (1 + 1 / 2 * c) / 2 * p.1) +
      t * (c * rr p.1) := by
    unfold rr; nlinarith [mul_nonneg q5 (by linarith : 0 ≤ 1 + p.1),
      mul_nonneg q1 (by linarith : 0 ≤ 1 + p.1)]
  have l2 : (1 - t) * ((1 - 1 / 2 * c) / 2 + (1 + 1 / 2 * c) / 2 * p.1) +
      t * (c * rr p.1) ≤ 1 := by
    unfold rr; nlinarith [mul_nonneg q5 (by linarith : 0 ≤ 1 - p.1),
      mul_nonneg q1 (by linarith : 0 ≤ 1 - p.1)]
  refine ⟨abs_le.2 ⟨by linarith, l2⟩, ?_, ?_, ?_⟩
  · simp only [Prod.norm_def, Real.norm_eq_abs, e2]
    exact max_le (by nlinarith [abs_nonneg p.2]) (by simp)
  · rintro ⟨-, -, a3, a4⟩
    simp only [e2] at a3 a4
    rcases a4 with a4 | a4
    · nlinarith [abs_nonneg p.2]
    · linarith
  · rintro ⟨a1, -, a3, a4⟩
    simp only [e2] at a1 a3 a4
    rcases a4 with a4 | a4
    · rw [abs_zero] at a4; linarith
    rcases hp with hp | hp
    · rcases (abs_eq zero_le_one).1 hp with hp | hp <;> rw [hp] at a3 a4 <;> unfold rr at a3 a4 <;>
        nlinarith
    · rw [hp] at a1; linarith

private theorem k1_at {y p q : ℝ} : k1 c (y, (p, q)) = (Yf c (rr p) y, (Uf c (rr p) y, q / 4)) :=
  rfl

private theorem hook_alg {A B C D A' B' C' D' X Y m g g₁ g₂ : G} (h1 : A⁻¹ * D = A'⁻¹ * D')
    (h2 : B⁻¹ * C = B'⁻¹ * C') (hg₁ : g₁ = A⁻¹ * B * B'⁻¹ * A')
    (hg : g = (A⁻¹ * B * X⁻¹ * Y * C⁻¹ * D) * (A'⁻¹ * B' * X⁻¹ * Y * C'⁻¹ * D')⁻¹)
    (hg₂ : g₂ = m⁻¹ * X * B⁻¹ * C * Y⁻¹ * m) :
    g = ((m⁻¹ * X * B⁻¹ * A)⁻¹ * g₂⁻¹ * (m⁻¹ * X * B⁻¹ * A)) * g₁⁻¹ *
      ((m⁻¹ * X * B⁻¹ * A)⁻¹ * g₂⁻¹ * (m⁻¹ * X * B⁻¹ * A))⁻¹ * (g₁⁻¹)⁻¹ := by
  have k1 : D' = A' * A⁻¹ * D := by rw [mul_assoc, h1]; group
  have k2 : C' = B' * B⁻¹ * C := by rw [mul_assoc, h2]; group
  subst hg hg₁ hg₂ k1 k2
  group

/-- **the hook relation**: the meridian of the ambient tube is a commutator of conjugates of the
meridians of the two hooks -/
private theorem hook_comm (h0 : 0 < c) (h1 : c < 1) {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) → G} (hr : ZG (Zc c) δ r) {g g₁ g₂ : G}
    (hg : IsMon (fun x y => r (1, x) (1, y)) g)
    (hg₁ : IsMon (fun x y => r (k1 c (1, x)) (k1 c (1, y))) g₁)
    (hg₂ : IsMon (fun x y => r (k2 c (0, x)) (k2 c (0, y))) g₂) :
    ∃ w w', g = w⁻¹ * ((w'⁻¹ * g₂⁻¹ * w') * g₁⁻¹ * (w'⁻¹ * g₂⁻¹ * w')⁻¹ * (g₁⁻¹)⁻¹) * w := by
  have rr1 : rr 1 = 3 / 4 := by norm_num [rr]
  have rr2 : rr (-1) = 1 / 2 := by norm_num [rr]
  -- the two auxiliary loops
  have mfl : ∀ p ∈ bd, fl p ∈ Zc c := fun p hp => by
    have := fl_hty h1 zero_le_one le_rfl hp
    convert this using 1
    simp only [fl]; norm_num
  have mla : ∀ p ∈ bd, la c p ∈ Zc c := fun p hp => by
    have := la_hty h0 h1 le_rfl zero_le_one hp
    convert this using 1
    simp only [la]; ext <;> simp
  obtain ⟨g', hg'⟩ := IsMon.exist hδ hr (f := fl) (by unfold fl; fun_prop) mfl
  obtain ⟨g₂', hg₂'⟩ := IsMon.exist hδ hr (f := la c) (by unfold la; fun_prop) mla
  obtain ⟨w, hw⟩ := IsMon.hty hδ hr
    (Φ := fun x => (1, ((1 - (1 - x.1) / 4) * x.2.1, (1 - 3 * (1 - x.1) / 4) * x.2.2)))
    (g := g') (g' := g) (by fun_prop)
    (fun t ht y hy => fl_hty h1 (by linarith [ht.2]) (by linarith [ht.1]) hy)
    (by convert hg' using 4 <;> simp only [fl] <;> norm_num)
    (by convert hg using 4 <;> norm_num)
  obtain ⟨v, hv⟩ := IsMon.hty hδ hr
    (Φ := fun x => ((1 - x.1) * ((1 - 1 / 2 * c) / 2 + (1 + 1 / 2 * c) / 2 * x.2.1) +
      x.1 * (c * rr x.2.1), (((1 - x.1) / 2 + x.1 / 4) * x.2.2, 0)))
    (g := g₂') (g' := g₂) (by unfold rr; fun_prop)
    (fun t ht y hy => la_hty h0 h1 ht.1 ht.2 hy)
    (by convert hg₂' using 4 <;> simp only [la] <;> ext <;> simp)
    (by
      have e : ∀ x : ℝ × ℝ, k2 c (0, x) = (c * rr x.1, (x.2 / 4, 0)) := fun x => by
        simp only [k2]
        rw [Yf_in (by simpa using h0.le), Uf_in h0 (by simpa using h0.le)]; simp
      simp only [e] at hg₂
      convert hg₂ using 4 <;> ext <;> simp <;> ring)
  -- trivialisations
  obtain ⟨F, hF⟩ : ∃ F, Tv (fun x y => r (id x) (id y))
      {x : ℝ × (ℝ × ℝ) | x.1 = 1 ∧ |x.2.1| ≤ 1 / 2 ∧ |x.2.2| ≤ 1 / 4} F := by
    have e : {x : ℝ × (ℝ × ℝ) | x.1 = 1 ∧ |x.2.1| ≤ 1 / 2 ∧ |x.2.2| ≤ 1 / 4} =
        ({1} : Set ℝ) ×ˢ (Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(1 / 4)) (1 / 4)) := by
      ext ⟨x, u, v⟩
      simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_Icc, abs_le]
    refine Tv.exist (X := Zc c) (δ := δ) ?_ ?_ hδ hr continuousOn_id ?_
    · rw [e]; exact isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
    · refine contr_convex (p := (1, (0, 0))) ?_ (by simp)
      rw [e]; exact (convex_singleton _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
    · rintro ⟨y, u, v⟩ ⟨rfl, hu, hv⟩
      simp only at hu hv
      refine ⟨by simp, ?_, ?_, ?_⟩
      · simp only [id, Prod.norm_def, Real.norm_eq_abs]; exact max_le (by linarith) (by linarith)
      · rintro ⟨-, -, -, a4 | a4⟩
        · simp only [id] at a4; linarith
        · simp only [id] at a4; linarith
      · rintro ⟨-, -, a3, -⟩
        simp only [id] at a3; linarith
  have hE (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ E, Tv (fun x y => r (k1 c x) (k1 c y))
      (Icc (-1) 1 ×ˢ hf s) E := by
    refine Tv.exist (isCompact_Icc.prod (isCompact_hf s)) (contr_prod (contr_convex (convex_Icc _ _)
      (p := (0 : ℝ)) (by simp)) (contr_hf hs)) hδ hr (cont_k1 c).continuousOn ?_
    rintro ⟨y, p⟩ ⟨hy, hp⟩
    exact k1_mem h0 h1 (abs_le.2 hy) hp.1
  obtain ⟨E, hE1⟩ := hE 1 (.inl rfl)
  obtain ⟨E', hE2⟩ := hE (-1) (.inr rfl)
  -- the loop around the strands
  have st (s : ℝ) (hs : s = 1 ∨ s = -1) (L : ℝ × ℝ → G)
      (hL : Tv (fun x y => r (fl x) (fl y)) (hf s) L)
      (E : ℝ × (ℝ × ℝ) → G) (hE : Tv (fun x y => r (k1 c x) (k1 c y)) (Icc (-1) 1 ×ˢ hf s) E) :
      (L P)⁻¹ * L Q = (E (1, P))⁻¹ * E (1, Q) * (F (1, (1 / 2, 0)))⁻¹ * F (1, (-(1 / 2), 0)) *
        (E (-1, Q))⁻¹ * E (-1, P) := by
    have sa : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |s * t / 4| ≤ 1 / 4 := fun t h h' => by
      rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
    have s1 := cmp' hL hE (fun t => (1, s * t)) (fun t => (1, (1, s * t))) (p := P)
      (q := (1, s * 1))
      (p' := (1, P)) (q' := (1, (1, s * 1))) (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨mem_hf hs (by simp) ht ht' (by simp), ⟨by simp, mem_hf hs (by simp) ht ht' (by simp)⟩, by
          rw [k1_at, Yf_one h1 (by simp), Uf_pos h0 h1.le, rr1]
          simp only [fl]; ext <;> simp; ring⟩)
      (by simp) rfl (by simp) rfl
    have s2 := cmp' hL hE (fun t => (1 - t / 3, s * 1)) (fun t => (1, (1 - 2 * t, s * 1)))
      (p := (1, s * 1)) (q := (2 / 3, s * 1)) (p' := (1, (1, s * 1))) (q' := (1, (-1, s * 1)))
      (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨mem_hf hs (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) le_rfl (by simp),
          ⟨by simp, mem_hf hs (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) le_rfl (by simp)⟩, by
          rw [k1_at, Yf_one h1 (by simp), Uf_pos h0 h1.le]
          simp only [fl, rr]; ext <;> simp <;> ring⟩)
      (by simp) (by norm_num) (by simp) (by norm_num)
    have s3 := cmp' hL hF (fun t => (2 / 3 - 4 * t / 3, s * 1))
      (fun t => (1, (1 / 2 - t, s * 1 / 4)))
      (p := (2 / 3, s * 1)) (q := (-(2 / 3), s * 1)) (p' := (1, (1 / 2, s * 1 / 4)))
      (q' := (1, (-(1 / 2), s * 1 / 4)))
      (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨mem_hf hs (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) le_rfl (by simp),
          ⟨rfl, abs_le.2 ⟨by linarith, by linarith⟩, sa 1 (by simp) le_rfl⟩, by
          simp only [fl, id]; ext <;> simp <;> ring⟩)
      (by simp) (by norm_num) (by simp) (by norm_num)
    have s4 := cmp' hL hE (fun t => (-(2 / 3) - t / 3, s * 1)) (fun t => (-1, (-1 + 2 * t, s * 1)))
      (p := (-(2 / 3), s * 1)) (q := (-1, s * 1)) (p' := (-1, (-1, s * 1))) (q' := (-1, (1, s * 1)))
      (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨mem_hf hs (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) le_rfl (by simp),
          ⟨by simp, mem_hf hs (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) le_rfl (by simp)⟩, by
          rw [k1_at, Yf_one h1 (by simp), Uf_neg h0 (by linarith)]
          simp only [fl, rr]; ext <;> simp <;> ring⟩)
      (by simp) (by norm_num) (by simp) (by norm_num)
    have s5 := cmp' hL hE (fun t => (-1, s * (1 - t))) (fun t => (-1, (1, s * (1 - t))))
      (p := (-1, s * 1)) (q := Q)
      (p' := (-1, (1, s * 1))) (q' := (-1, P)) (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨mem_hf hs (by simp) (by linarith) (by linarith) (by simp),
          ⟨by simp, mem_hf hs (by simp) (by linarith) (by linarith) (by simp)⟩, by
          rw [k1_at, Yf_one h1 (by simp), Uf_neg h0 (by linarith), rr1]
          simp only [fl]; ext <;> simp; ring⟩)
      (by simp) (by simp) (by simp) (by simp)
    have s6 := cmp' hF hE (fun t => (1, (1 / 2, s * (1 - t) / 4))) (fun t => (1, (-1, s * (1 - t))))
      (p := (1, (1 / 2, s * 1 / 4))) (q := (1, (1 / 2, 0)))
      (p' := (1, (-1, s * 1))) (q' := (1, Q)) (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨⟨rfl, by norm_num [abs_of_pos], sa _ (by linarith) (by linarith)⟩,
          ⟨by simp, mem_hf hs (by simp) (by linarith) (by linarith) (by simp)⟩, by
          rw [k1_at, Yf_one h1 (by simp), Uf_pos h0 h1.le, rr2]; rfl⟩)
      (by simp) (by simp) (by simp) (by simp)
    have s7 := cmp' hF hE (fun t => (1, (-(1 / 2), s * (1 - t) / 4)))
      (fun t => (-1, (-1, s * (1 - t))))
      (p := (1, (-(1 / 2), s * 1 / 4))) (q := (1, (-(1 / 2), 0)))
      (p' := (-1, (-1, s * 1))) (q' := (-1, Q)) (by fun_prop) (by fun_prop) (fun t ht ht' =>
        ⟨⟨rfl, by norm_num [abs_of_pos], sa _ (by linarith) (by linarith)⟩,
          ⟨by simp, mem_hf hs (by simp) (by linarith) (by linarith) (by simp)⟩, by
          rw [k1_at, Yf_one h1 (by simp), Uf_neg h0 (by linarith), rr2]; rfl⟩)
      (by simp) (by simp) (by simp) (by simp)
    have t3 : (F (1, (1 / 2, s * 1 / 4)))⁻¹ * F (1, (-(1 / 2), s * 1 / 4)) =
        ((F (1, (1 / 2, s * 1 / 4)))⁻¹ * F (1, (1 / 2, 0))) * (F (1, (1 / 2, 0)))⁻¹ *
        F (1, (-(1 / 2), 0)) * ((F (1, (-(1 / 2), s * 1 / 4)))⁻¹ * F (1, (-(1 / 2), 0)))⁻¹ := by
      group
    rw [t3, s6, s7] at s3
    calc _ = ((L P)⁻¹ * L (1, s * 1)) * ((L (1, s * 1))⁻¹ * L (2 / 3, s * 1)) *
          ((L (2 / 3, s * 1))⁻¹ * L (-(2 / 3), s * 1)) *
          ((L (-(2 / 3), s * 1))⁻¹ * L (-1, s * 1)) * ((L (-1, s * 1))⁻¹ * L Q) := by group
      _ = _ := by rw [s1, s2, s3, s4, s5]; group
  -- the inner loop
  have sl (s : ℝ) (hs : s = 1 ∨ s = -1) (L : ℝ × ℝ → G)
      (hL : Tv (fun x y => r (la c x) (la c y)) (hf s) L) :
      (L P)⁻¹ * L Q = (F (1, (0, 0)))⁻¹ * F (1, (s * 1 / 2, 0)) * (E (s * 1, Q))⁻¹ * E (0, Q) := by
    have sq : ∀ t : ℝ, 0 ≤ t → |s * t| = t := fun t h => by
      rcases hs with rfl | rfl <;> simp [abs_of_nonneg h]
    have s1 := cmp' hL hF (fun t => (1, s * t)) (fun t => (1, (s * t / 2, 0))) (p := P)
      (q := (1, s * 1)) (p' := (1, (0, 0))) (q' := (1, (s * 1 / 2, 0))) (by fun_prop) (by fun_prop)
      (fun t ht ht' => ⟨mem_hf hs (by simp) ht ht' (by simp), ⟨rfl, by
        rw [abs_div, sq t ht]; norm_num; linarith, by norm_num⟩, by
          simp only [la, id]; ext <;> simp <;> ring⟩)
      (by simp) rfl (by simp) rfl
    have s2 := cmp' hL hE1 (fun t => (1 - 2 * t, s * 1)) (fun t => (s * (1 - t + t * c), Q))
      (p := (1, s * 1)) (q := (-1, s * 1)) (p' := (s * 1, Q)) (q' := (s * c, Q))
      (by fun_prop) (by fun_prop) (fun t ht ht' => by
        have hz : c ≤ 1 - t + t * c := by nlinarith
        have hz' : 1 - t + t * c ≤ 1 := by nlinarith
        refine ⟨mem_hf hs (abs_le.2 ⟨by linarith, by linarith⟩) (by simp) le_rfl (by simp),
          ⟨abs_le.1 (by rwa [sq _ (by linarith)]), Q_mem _⟩, ?_⟩
        have h2 : 1 - c ≠ 0 := by linarith
        rw [k1_at, rr2, Yf_out (by rwa [sq _ (by linarith)]), sq _ (by linarith)]
        have : Uf c (1 / 2) (s * (1 - t + t * c)) = 1 / 2 * (s * 1) := by
          rcases hs with rfl | rfl
          · rw [Uf_pos h0 (by linarith)]; ring
          · rw [Uf_neg h0 (by linarith)]; ring
        rw [this]
        simp only [la]
        ext
        · simp only; field_simp; ring
        · simp
        · simp)
      (by simp) (by norm_num) (by simp) (by simp)
    have s3 := cmp' hL hE1 (fun t => (-1, s * (1 - t))) (fun t => (s * ((1 - t) * c), Q))
      (p := (-1, s * 1)) (q := Q) (p' := (s * c, Q)) (q' := (0, Q))
      (by fun_prop) (by fun_prop) (fun t ht ht' => by
        have hz : 0 ≤ (1 - t) * c := mul_nonneg (by linarith) h0.le
        have hz' : (1 - t) * c ≤ c := by nlinarith
        have hz2 := sq _ hz
        refine ⟨mem_hf hs (by simp) (by linarith) (by linarith) (by simp),
          ⟨abs_le.1 (by rw [hz2]; linarith), Q_mem _⟩, ?_⟩
        rw [k1_at, rr2, Yf_in (by rwa [hz2]), Uf_in h0 (by rwa [hz2])]
        simp only [la]
        ext
        · simp only; ring
        · simp only; field_simp
        · simp)
      (by simp) (by simp) (by simp) (by simp)
    calc _ = ((L P)⁻¹ * L (1, s * 1)) * ((L (1, s * 1))⁻¹ * L (-1, s * 1)) *
          ((L (-1, s * 1))⁻¹ * L Q) := by group
      _ = _ := by rw [s1, s2, s3]; group
  have o1 := cmp' hE1 hE2 (fun t => (1 - 2 * t, P)) (fun t => (1 - 2 * t, P)) (p := (1, P))
    (q := (-1, P)) (p' := (1, P)) (q' := (-1, P)) (by fun_prop) (by fun_prop) (fun t ht ht' =>
      ⟨⟨⟨by linarith, by linarith⟩, P_mem _⟩, ⟨⟨by linarith, by linarith⟩, P_mem _⟩, rfl⟩)
      (by simp) (by norm_num) (by simp) (by norm_num)
  have o2 := cmp' hE1 hE2 (fun t => (1 - 2 * t, Q)) (fun t => (1 - 2 * t, Q)) (p := (1, Q))
    (q := (-1, Q)) (p' := (1, Q)) (q' := (-1, Q)) (by fun_prop) (by fun_prop) (fun t ht ht' =>
      ⟨⟨⟨by linarith, by linarith⟩, Q_mem _⟩, ⟨⟨by linarith, by linarith⟩, Q_mem _⟩, rfl⟩)
      (by simp) (by norm_num) (by simp) (by norm_num)
  obtain ⟨L₁, L₂, l1, l2, el⟩ := hg'
  obtain ⟨L₃, L₄, l3, l4, el'⟩ := hg₂'
  have pl (s : ℝ) (E) (hE : Tv (fun x y => r (k1 c x) (k1 c y)) (Icc (-1) 1 ×ˢ hf s) E) :
      Tv (fun x y => r (k1 c (1, x)) (k1 c (1, y))) (hf s) fun x => E (1, x) :=
    hE.pull (isCompact_hf s) (f := fun x => (1, x)) (by fun_prop) fun x hx => ⟨by simp, hx⟩
  have eg₁ := hg₁.uniq ⟨_, _, pl 1 E hE1, pl (-1) E' hE2, rfl⟩ fun _ _ _ _ => rfl
  have t1 := st 1 (.inl rfl) L₁ l1 E hE1
  have t2 := st (-1) (.inr rfl) L₂ l2 E' hE2
  have t3 := sl 1 (.inl rfl) L₃ l3
  have t4 := sl (-1) (.inr rfl) L₄ l4
  have fin := hook_alg (g := g') (g₂ := g₂') (m := F (1, (0, 0))) o1 o2 eg₁
    (by
      rw [← t1, ← t2, el]; group)
    (by
      have e : g₂' = ((L₃ P)⁻¹ * L₃ Q) * ((L₄ P)⁻¹ * L₄ Q)⁻¹ := by rw [el']; group
      rw [e, t3, t4]
      norm_num
      group)
  have hv' : g₂'⁻¹ = v * g₂⁻¹ * v⁻¹ := by rw [hv]; group
  rw [hv'] at fin
  refine ⟨w, v⁻¹ * ((F (1, (0, 0)))⁻¹ * F (1, (1 / 2, 0)) * (E (1, Q))⁻¹ * E (1, P)), ?_⟩
  rw [hw, fin]
  group

end StickyHook

namespace StickyTube
open Set StickyShrink StickyCochain StickyMonodromy StickyHook StickyUnitriangular

variable {V E E' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace E] [MetricSpace E']

/-- the solid tube -/
private def Sd (V : Type*) [NormedAddCommGroup V] : Set (V × (ℝ × ℝ)) := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}

/-- the open part of the solid tube -/
private def Op (V : Type*) [NormedAddCommGroup V] : Set (V × (ℝ × ℝ)) := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ < 1}

omit [NormedSpace ℝ V] in
private theorem Op_sub : Op V ⊆ Sd V := fun _ h => ⟨h.1, h.2.le⟩

/-- tubes: maps which embed the solid tube -/
private structure IsT (t : V × (ℝ × ℝ) → E) : Prop where
  cont : ContinuousOn t (Sd V)
  inj : InjOn t (Sd V)

/-- embeddings of the solid tube in itself which preserve its open part -/
private structure IsJ (j : V × (ℝ × ℝ) → V × (ℝ × ℝ)) : Prop where
  cont : ContinuousOn j (Sd V)
  inj : InjOn j (Sd V)
  maps : ∀ x ∈ Sd V, j x ∈ Sd V
  op : ∀ x ∈ Op V, j x ∈ Op V

omit [NormedSpace ℝ V] in
private theorem IsJ.id : IsJ (fun x : V × (ℝ × ℝ) => x) :=
  ⟨continuousOn_id, injOn_id _, fun _ h => h, fun _ h => h⟩

omit [NormedSpace ℝ V] in
private theorem IsJ.comp {j k : V × (ℝ × ℝ) → V × (ℝ × ℝ)} (h : IsJ j) (h' : IsJ k) :
    IsJ (fun x => j (k x)) :=
  ⟨h.cont.comp h'.cont h'.maps, fun _ hx _ hy e => h'.inj hx hy (h.inj (h'.maps _ hx)
    (h'.maps _ hy) e), fun x hx => h.maps _ (h'.maps x hx), fun x hx => h.op _ (h'.op x hx)⟩

omit [NormedSpace ℝ V] in
private theorem IsT.comp {t : V × (ℝ × ℝ) → E} {k : V × (ℝ × ℝ) → V × (ℝ × ℝ)} (h : IsT t)
    (h' : IsJ k) :
    IsT (fun x => t (k x)) :=
  ⟨h.cont.comp h'.cont h'.maps, fun _ hx _ hy e => h'.inj hx hy (h.inj (h'.maps _ hx)
    (h'.maps _ hy) e)⟩

/-- thinning -/
private def th (s : ℝ) (x : V × (ℝ × ℝ)) : V × (ℝ × ℝ) := (x.1, s • x.2)

omit [NormedSpace ℝ V] in
private theorem isJ_th {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : IsJ (th s : V × (ℝ × ℝ) → _) := by
  refine ⟨by unfold th; fun_prop, ?_, ?_, ?_⟩
  · rintro ⟨v, p⟩ - ⟨v', p'⟩ - h
    simp only [th, Prod.mk.injEq] at h
    exact Prod.ext h.1 (smul_right_injective _ h0.ne' h.2)
  · rintro ⟨v, p⟩ ⟨hv, hp⟩
    refine ⟨hv, ?_⟩
    simp only [th, norm_smul, Real.norm_eq_abs, abs_of_pos h0] at hp ⊢
    nlinarith [norm_nonneg p]
  · rintro ⟨v, p⟩ ⟨hv, hp⟩
    refine ⟨hv, ?_⟩
    simp only [th, norm_smul, Real.norm_eq_abs, abs_of_pos h0] at hp ⊢
    nlinarith [norm_nonneg p]

/-- lifting a self-map of the slice to the tube -/
private def lf (F : FS V) (k : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) (x : V × (ℝ × ℝ)) : V × (ℝ × ℝ) :=
  (x.1 + ((k (F.y x.1, x.2)).1 - F.y x.1) • F.e, (k (F.y x.1, x.2)).2)

/-- embeddings of the slice which preserve its ends and map into the open part -/
private structure IsK (k : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) : Prop where
  cont : Continuous k
  inj : ∀ y y' p p', |y| ≤ 1 → |y'| ≤ 1 → ‖p‖ ≤ 1 → ‖p'‖ ≤ 1 → k (y, p) = k (y', p') →
    y = y' ∧ p = p'
  bd : ∀ y p, |y| ≤ 1 → ‖p‖ ≤ 1 → |(k (y, p)).1| ≤ 1
  one : ∀ y p, |y| = 1 → |(k (y, p)).1| = 1
  op : ∀ y p, |y| ≤ 1 → ‖p‖ ≤ 1 → ‖(k (y, p)).2‖ < 1

private theorem y_lf (F : FS V) (k) (x : V × (ℝ × ℝ)) : F.y (lf F k x).1 = (k (F.y x.1, x.2)).1 :=
  by
  simp [lf, F.ye]

private theorem y_le (F : FS V) {v : V} (h : ‖v‖ = 1) : |F.y v| ≤ 1 := by
  rw [← h, F.nrm v]; exact le_max_right _ _

private theorem isJ_lf (F : FS V) {k} (hk : IsK k) : IsJ (lf F k) := by
  have hm : ∀ x ∈ Sd V, ‖(lf F k x).1‖ = 1 := by
    rintro ⟨v, p⟩ ⟨hv, hp⟩
    have hy := y_le F hv
    have e : (lf F k (v, p)).1 - F.y (lf F k (v, p)).1 • F.e = v - F.y v • F.e := by
      rw [y_lf]; simp only [lf, sub_smul]; abel
    rw [F.nrm, e, y_lf]
    have h1 := F.nrm v
    simp only at hv
    rw [hv] at h1
    have h2 := hk.bd _ _ hy hp
    rcases max_choice ‖v - F.y v • F.e‖ |F.y v| with h | h
    · rw [h] at h1; rw [← h1]; exact max_eq_left h2
    · rw [h] at h1
      rw [hk.one _ _ h1.symm]
      refine max_eq_right ?_
      rw [h1, ← h]; exact le_max_left _ _
  have hc := hk.cont
  refine ⟨Continuous.continuousOn (by unfold lf; fun_prop), ?_, ?_, ?_⟩
  · rintro ⟨v, p⟩ ⟨hv, hp⟩ ⟨v', p'⟩ ⟨hv', hp'⟩ h
    have h1 : (k (F.y v, p)).1 = (k (F.y v', p')).1 := by
      have := congrArg (fun z => F.y z.1) h
      simpa only [y_lf] using this
    have h2 : (k (F.y v, p)).2 = (k (F.y v', p')).2 := by
      have := congrArg Prod.snd h
      simpa only [lf] using this
    obtain ⟨h3, h4⟩ := hk.inj _ _ _ _ (y_le F hv) (y_le F hv') hp hp' (Prod.ext h1 h2)
    subst h4
    have h5 := congrArg Prod.fst h
    simp only [lf, h3] at h5
    exact Prod.ext (by simpa using h5) rfl
  · intro x hx
    exact ⟨hm x hx, (hk.op _ _ (y_le F hx.1) hx.2).le⟩
  · intro x hx
    exact ⟨hm x (Op_sub hx), hk.op _ _ (y_le F hx.1) hx.2.le⟩

/-- the closed hook -/
private theorem k1_cl {c : ℝ} (h0 : 0 < c) {y : ℝ} {p : ℝ × ℝ}
    (hp : ‖p‖ ≤ 1) : |(k1 c (y, p)).2.2| ≤ 1 / 4 ∧ |(k1 c (y, p)).2.1| ≤ 3 / 4 ∧
      (1 / 2 ≤ |(k1 c (y, p)).2.1| ∨ (k1 c (y, p)).1 ≤ -(1 / 2 * c)) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hp
  obtain ⟨r1, r2⟩ := rr_bd hp.1
  have hr : 0 ≤ rr p.1 := by linarith
  refine ⟨?_, (Uf_bd hr).trans r2, ?_⟩
  · simp only [k1]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hp.2]
  · rcases hook h0 (y := y) hr with h | h
    · left; simp only [k1]; rw [h]; exact r1
    · right; simp only [k1]; rw [h]; nlinarith

private theorem k1_ho {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {y : ℝ} (hy : |y| ≤ 1) {p : ℝ × ℝ}
    (hp : ‖p‖ < 1) : Ho c (k1 c (y, p)).1 (k1 c (y, p)).2.1 (k1 c (y, p)).2.2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
  obtain ⟨p1, p2⟩ := hp
  rw [abs_lt] at p1
  have r1 : 1 / 2 < rr p.1 := by unfold rr; linarith
  have r2 : rr p.1 < 3 / 4 := by unfold rr; linarith
  have hr : 0 ≤ rr p.1 := by linarith
  refine ⟨?_, (Uf_bd hr).trans_lt r2, ?_, ?_⟩
  · simp only [k1]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  · have := (Yf_bd h0 h1 hr hy).1
    simp only [k1]; nlinarith
  · rcases hook h0 (y := y) hr with h | h
    · left; simp only [k1]; rw [h]; exact r1
    · right; simp only [k1]; rw [h]; nlinarith

private theorem k2_eq (c : ℝ) (x : ℝ × (ℝ × ℝ)) :
    k2 c x = (-(k1 c x).1, ((k1 c x).2.2, (k1 c x).2.1)) := rfl

private theorem Yf_abs {c ρ y : ℝ} (h0 : 0 < c) (h1 : c < 1) (hρ : 0 ≤ ρ) (hy : |y| ≤ 1) :
    |y| - c * (1 + ρ) ≤ Yf c ρ y ∧ Yf c ρ y ≤ |y| := by
  have h2 : 0 < 1 - c := by linarith
  have hy' := abs_nonneg y
  have hcr : 0 ≤ c * ρ := by positivity
  rcases le_total |y| c with h4 | h4
  · rw [Yf_in h4]; constructor <;> nlinarith
  · rw [Yf_out h4]
    have e : (1 + c * ρ) / (1 - c) = 1 + c * (1 + ρ) / (1 - c) := by field_simp; ring
    have h5 : (1 - c) * (c * (1 + ρ) / (1 - c)) = c * (1 + ρ) := by field_simp
    have h6 : 0 ≤ c * (1 + ρ) / (1 - c) := by positivity
    rw [e]
    have h7 := mul_nonneg (by linarith : 0 ≤ |y| - c) h6
    have h8 := mul_nonneg (by linarith : 0 ≤ 1 - |y|) h6
    constructor <;> nlinarith

private theorem isK_k1 {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : IsK (k1 c) := by
  have hr' : ∀ p : ℝ × ℝ, ‖p‖ ≤ 1 → 1 / 2 ≤ rr p.1 := fun p hp =>
    (rr_bd ((le_max_left _ _).trans hp)).1
  refine ⟨cont_k1 c, ?_, ?_, ?_, ?_⟩
  · rintro y y' ⟨p, q⟩ ⟨p', q'⟩ hy hy' hp hp' h
    have r1 := hr' _ hp
    have r2 := hr' _ hp'
    simp only [k1, Prod.mk.injEq] at h r1 r2
    obtain ⟨e1, e2, e3⟩ := h
    -- the level is determined
    have lev : ∀ ρ y, 0 ≤ ρ → |y| ≤ 1 → max |Uf c ρ y| (-(Yf c ρ y) / c) = ρ := by
      intro ρ y hρ hy
      have a1 := Uf_bd (c := c) (y := y) hρ
      have a2 : -(Yf c ρ y) / c ≤ ρ := by
        rw [div_le_iff₀ h0]; linarith [(Yf_bd h0 h1 hρ hy).1]
      rcases hook h0 (y := y) hρ with h | h
      · rw [h]; exact max_eq_left a2
      · rw [h, neg_neg, mul_div_cancel_left₀ _ h0.ne']; exact max_eq_right a1
    have e4 : rr p = rr p' := by
      have a1 := lev (rr p) y (by linarith) hy
      have a2 := lev (rr p') y' (by linarith) hy'
      rw [e1, e2] at a1
      exact a1.symm.trans a2
    have e5 : p = p' := by unfold rr at e4; linarith
    subst e5
    have hρ : 0 < rr p := by linarith
    refine ⟨?_, by rw [show q = q' by linarith]⟩
    generalize rr p = ρ at *
    have h2 : 0 < 1 - c := by linarith
    have mon : ∀ y y', |y| ≤ c → c ≤ |y'| → Yf c ρ y = Yf c ρ y' → |y'| = c := by
      intro y y' h h' e
      rw [Yf_in h, Yf_out h'] at e
      have h3 : 0 < (1 + c * ρ) / (1 - c) := by positivity
      have : (|y'| - c) * ((1 + c * ρ) / (1 - c)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h h3.ne'
    have inn : ∀ y y', |y| ≤ c → |y'| ≤ c → Uf c ρ y = Uf c ρ y' → y = y' := by
      intro y y' h h' e
      rw [Uf_in h0 h, Uf_in h0 h'] at e
      have := mul_left_cancel₀ hρ.ne' e
      field_simp at this; exact this
    rcases le_total |y| c with i1 | i1 <;> rcases le_total |y'| c with i2 | i2
    · exact inn _ _ i1 i2 e2
    · exact inn _ _ i1 (mon _ _ i1 i2 e1).le e2
    · exact inn _ _ (mon _ _ i2 i1 e1.symm).le i2 e2
    · rw [Yf_out i1, Yf_out i2] at e1
      have h3 : 0 < (1 + c * ρ) / (1 - c) := by positivity
      have e6 : |y| = |y'| := by
        have := mul_right_cancel₀ h3.ne' (add_right_cancel (b := -(c * ρ)) (by linarith) :
          (|y| - c) * ((1 + c * ρ) / (1 - c)) = (|y'| - c) * ((1 + c * ρ) / (1 - c)))
        linarith
      rcases le_abs'.1 i1 with j1 | j1 <;> rcases le_abs'.1 i2 with j2 | j2
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at e6; linarith
      · rw [Uf_neg h0 j1, Uf_pos h0 j2] at e2; linarith
      · rw [Uf_pos h0 j1, Uf_neg h0 j2] at e2; linarith
      · rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at e6
  · intro y p hy hp
    have hr := hr' p hp
    have hr2 := (rr_bd ((le_max_left _ _).trans hp)).2
    obtain ⟨b1, b2⟩ := Yf_bd h0 h1 (by linarith : 0 ≤ rr p.1) hy
    simp only [k1]
    exact abs_le.2 ⟨by nlinarith, b2⟩
  · intro y p hy
    simp only [k1, Yf_one h1 hy, abs_one]
  · intro y p hy hp
    obtain ⟨b1, b2, -⟩ := k1_cl h0 (y := y) hp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (by linarith) (by linarith)

private theorem isK_k2 {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : IsK (k2 c) := by
  have h := isK_k1 h0 h1
  refine ⟨cont_k2 c, ?_, ?_, ?_, ?_⟩
  · intro y y' p p' hy hy' hp hp' e
    refine h.inj y y' p p' hy hy' hp hp' ?_
    simp only [k2_eq, Prod.mk.injEq, neg_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.2 e.2.1)
  · intro y p hy hp; rw [k2_eq, abs_neg]; exact h.bd y p hy hp
  · intro y p hy; rw [k2_eq, abs_neg]; exact h.one y p hy
  · intro y p hy hp
    have := h.op y p hy hp
    rw [k2_eq]
    rw [Prod.norm_def, max_comm] at this
    exact this

/-- the kids of a tube -/
private def kd (F : FS V) (H : V → V) (k : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) (x : V × (ℝ × ℝ)) :
    V × (ℝ × ℝ) :=
  (H (lf F k x).1, (lf F k x).2)

private theorem isJ_kd (F : FS V) {H : V → V} (hH : IsH H) {k} (hk : IsK k) : IsJ (kd F H k) := by
  have h := isJ_lf F hk
  have : IsJ (fun x : V × (ℝ × ℝ) => (H x.1, x.2)) := by
    refine ⟨Continuous.continuousOn (by have := hH.cont; fun_prop), ?_, ?_, ?_⟩
    · rintro ⟨v, p⟩ - ⟨v', p'⟩ - e
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (hH.inj e.1) e.2
    · rintro ⟨v, p⟩ ⟨hv, hp⟩; exact ⟨by simpa [hH.nrm] using hv, hp⟩
    · rintro ⟨v, p⟩ ⟨hv, hp⟩; exact ⟨by simpa [hH.nrm] using hv, hp⟩
  exact this.comp h

private theorem kd_ne (F : FS V) {H : V → V} (hH : IsH H) {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    {x x' : V × (ℝ × ℝ)} (hx : x ∈ Sd V) (hx' : x' ∈ Sd V) :
    kd F H (k1 c) x ≠ kd F H (k2 c) x' := by
  intro h
  simp only [kd, Prod.mk.injEq] at h
  have e1 : (k1 c (F.y x.1, x.2)).1 = (k2 c (F.y x'.1, x'.2)).1 := by
    have := congrArg F.y (hH.inj h.1)
    simpa only [y_lf] using this
  have e2 : (k1 c (F.y x.1, x.2)).2 = (k2 c (F.y x'.1, x'.2)).2 := h.2
  obtain ⟨a1, -, a3⟩ := k1_cl h0 (y := F.y x.1) hx.2
  obtain ⟨b1, -, b3⟩ := k1_cl h0 (y := F.y x'.1) hx'.2
  rw [e1, e2] at a3
  rw [e2] at a1
  rw [k2_eq] at a1 a3
  simp only at a1 a3
  rcases a3 with a3 | a3 <;> rcases b3 with b3 | b3 <;> linarith

/-- the refinements of a tube -/
private inductive Rf (F : FS V) : (V × (ℝ × ℝ) → E) → List (V × (ℝ × ℝ) → E) → Prop
  | one (t) : Rf F t [t]
  | thin (t) (s : ℝ) (L) (h0 : 0 < s) (h1 : s ≤ 1) (h : Rf F (fun x => t (th s x)) L) : Rf F t L
  | node (t) (H : V → V) (c : ℝ) (L₁ L₂) (hH : IsH H) (h0 : 0 < c) (h1 : c < 1)
      (h : Rf F (fun x => t (kd F H (k1 c) x)) L₁) (h' : Rf F (fun x => t (kd F H (k2 c) x)) L₂) :
      Rf F t (L₂ ++ L₁)

omit [MetricSpace E] in
private theorem Rf.ne_nil {F : FS V} {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L) : 0 < L.length := by
  induction h with
  | one => simp
  | thin _ _ _ _ _ _ ih => exact ih
  | node _ _ _ _ _ _ _ _ _ _ i1 i2 => rw [List.length_append]; omega

omit [MetricSpace E] in
private theorem Rf.fac {F : FS V} {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L) :
    ∀ u ∈ L, ∃ j, IsJ j ∧ u = fun x => t (j x) := by
  induction h with
  | one t => intro u hu; exact ⟨_, IsJ.id, by simpa using hu⟩
  | thin t s L h0 h1 _ ih =>
    intro u hu
    obtain ⟨j, hj, rfl⟩ := ih u hu
    exact ⟨_, (isJ_th h0 h1).comp hj, rfl⟩
  | node t H c L₁ L₂ hH h0 h1 _ _ i1 i2 =>
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨j, hj, rfl⟩ := i2 u hu
      exact ⟨_, (isJ_kd F hH (isK_k2 h0 h1)).comp hj, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := i1 u hu
      exact ⟨_, (isJ_kd F hH (isK_k1 h0 h1)).comp hj, rfl⟩

private theorem Rf.tube {F : FS V} {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L) (ht : IsT t) :
    ∀ u ∈ L, IsT u := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := h.fac u hu
  exact ht.comp hj

private theorem Rf.disj {F : FS V} {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L) (ht : IsT t) :
    L.Pairwise fun u u' => Disjoint (u '' Sd V) (u' '' Sd V) := by
  induction h with
  | one t => simp
  | thin t s L h0 h1 _ ih => exact ih (ht.comp (isJ_th h0 h1))
  | node t H c L₁ L₂ hH h0 h1 r1 r2 i1 i2 =>
    rw [List.pairwise_append]
    refine ⟨i2 (ht.comp (isJ_kd F hH (isK_k2 h0 h1))), i1 (ht.comp (isJ_kd F hH (isK_k1 h0 h1))),
      fun u hu u' hu' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := r2.fac u hu
    obtain ⟨j', hj', rfl⟩ := r1.fac u' hu'
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    exact kd_ne F hH h0 h1 (hj'.maps _ hx') (hj.maps _ hx)
      (ht.inj ((isJ_kd F hH (isK_k1 h0 h1)).maps _ (hj'.maps _ hx'))
        ((isJ_kd F hH (isK_k2 h0 h1)).maps _ (hj.maps _ hx)) e)

omit [MetricSpace E] [MetricSpace E'] in
private theorem Rf.map {F : FS V} {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L) (g : E → E') :
    Rf F (fun x => g (t x)) (L.map fun u x => g (u x)) := by
  induction h with
  | one t => exact .one _
  | thin t s L h0 h1 _ ih => exact .thin _ s _ h0 h1 ih
  | node t H c L₁ L₂ hH h0 h1 _ _ i1 i2 =>
    rw [List.map_append]; exact .node _ H c _ _ hH h0 h1 i1 i2

omit [MetricSpace E] in
private theorem Rf.bind {F : FS V} {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L)
    (φ : (V × (ℝ × ℝ) → E) → List (V × (ℝ × ℝ) → E)) (hφ : ∀ u ∈ L, Rf F u (φ u)) :
    Rf F t (L.flatMap φ) := by
  induction h with
  | one t => simpa using hφ t (by simp)
  | thin t s L h0 h1 _ ih => exact .thin _ s _ h0 h1 (ih hφ)
  | node t H c L₁ L₂ hH h0 h1 _ _ i1 i2 =>
    rw [List.flatMap_append]
    exact .node _ H c _ _ hH h0 h1 (i1 fun u hu => hφ u (List.mem_append_right _ hu))
      (i2 fun u hu => hφ u (List.mem_append_left _ hu))

/-! ### meridians -/

/-- all meridians of the tube `t` have leading entry `(i, j)` -/
private def Mer (r : E → E → U) (t : V × (ℝ × ℝ) → E) (i j : ℕ) : Prop := ∀ v : V, ‖v‖ = 1 → ∀ g,
  IsMon (fun x y => r (t (v, x)) (t (v, y))) g → Lead i j g

omit [NormedSpace ℝ V] in
private theorem Mer.of_one (hS : IsPathConnected {v : V | ‖v‖ = 1}) {r : E → E → U} {W : Set E}
    {δ : ℝ}
    (hδ : 0 < δ) (hr : ZG W δ r) {t : V × (ℝ × ℝ) → E} (ht : IsT t)
    (hW : ∀ v p, ‖v‖ = 1 → ‖p‖ = 1 → t (v, p) ∈ W) {i j : ℕ} {v₀ : V} (h0 : ‖v₀‖ = 1) {g : U}
    (hg : IsMon (fun x y => r (t (v₀, x)) (t (v₀, y))) g) (hl : Lead i j g) : Mer r t i j := by
  intro v hv g' hg'
  obtain ⟨γ, hγ⟩ := hS.joinedIn v₀ h0 v hv
  have hγ' : ∀ s, ‖γ.extend s‖ = 1 := fun s => hγ _
  obtain ⟨w, rfl⟩ := IsMon.hty hδ hr (Φ := fun x => t (γ.extend x.1, x.2)) (g := g) (g' := g')
    (ht.cont.comp (by have := γ.continuous_extend; fun_prop) fun x hx => ⟨hγ' _, hx.2.le⟩)
    (fun s _ y hy => hW _ _ (hγ' s) hy) (by simpa using hg) (by simpa using hg')
  exact hl.conj w

private theorem isCompact_Zc (c : ℝ) : IsCompact (Zc c) := by
  have h : Zc c = (Icc (-1) 1 ×ˢ Metric.closedBall 0 1) ∩
      ({x : ℝ × (ℝ × ℝ) | Ho c x.1 x.2.1 x.2.2} ∪
      {x : ℝ × (ℝ × ℝ) | Ho c (-x.1) x.2.2 x.2.1})ᶜ := by
    ext x
    simp only [Zc, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, Metric.mem_closedBall,
      dist_zero_right, mem_compl_iff, mem_union, abs_le, not_or]
    tauto
  rw [h]
  refine (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right ?_
  rw [isClosed_compl_iff]
  have key : IsOpen {x : ℝ × (ℝ × ℝ) | Ho c x.1 x.2.1 x.2.2} := by
    have e : {x : ℝ × (ℝ × ℝ) | Ho c x.1 x.2.1 x.2.2} = {x | |x.2.2| < 1 / 4} ∩
        ({x | |x.2.1| < 3 / 4} ∩ ({x | -(3 / 4 * c) < x.1} ∩ ({x | 1 / 2 < |x.2.1|} ∪
          {x | x.1 < -(1 / 2 * c)}))) := by ext x; rfl
    rw [e]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.union ?_ ?_)))
    all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
  exact key.union (key.preimage (by fun_prop :
    Continuous fun x : ℝ × (ℝ × ℝ) => (-x.1, (x.2.2, x.2.1))))

private theorem Rf.mer {F : FS V} {a : V} (ha : ‖a‖ = 1) (hya : F.y a = 0)
    (hS : IsPathConnected {v : V | ‖v‖ = 1}) {r : E → E → U} {W : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hr : ZG W δ r) {t : V × (ℝ × ℝ) → E} {L} (h : Rf F t L) : IsT t →
    (∀ x ∈ Sd V, (∀ u ∈ L, t x ∉ u '' Op V) → t x ∈ W) → ∀ i : ℕ,
    (∀ k (hk : k < L.length), Mer r L[k] (i + k) (i + k + 1)) → Mer r t i (i + L.length) := by
  induction h with
  | one t => intro _ _ i hL; simpa using hL 0 (by simp)
  | thin t s L h0 h1 hR ih =>
    intro ht hW i hL
    have hs := isJ_th (V := V) h0 h1
    have hm := ih (ht.comp hs) (fun x hx hx' => hW _ (hs.maps x hx) hx') i hL
    have hout : ∀ v p, ‖v‖ = 1 → ‖p‖ ≤ 1 → s ≤ ‖p‖ → t (v, p) ∈ W := by
      intro v p hv hp hsp
      refine hW _ ⟨hv, hp⟩ fun u hu => ?_
      obtain ⟨j, hj, rfl⟩ := hR.fac u hu
      rintro ⟨x, hx, e⟩
      have h2 := hj.op x hx
      have h3 := ht.inj (hs.maps _ (Op_sub h2)) ⟨hv, hp⟩ e
      have h4 : ‖p‖ = s * ‖(j x).2‖ := by
        have := congrArg (fun z => ‖z.2‖) h3
        simp only [th, norm_smul, Real.norm_eq_abs, abs_of_pos h0] at this
        exact this.symm
      have h5 := h2.2
      nlinarith
    obtain ⟨g, hg⟩ := IsMon.exist hδ hr (f := fun p => t (a, p))
      (ht.cont.comp (by fun_prop) fun x hx => ⟨ha, le_of_eq hx⟩)
      (fun p hp => hout a p ha (le_of_eq hp) (by rw [show ‖p‖ = 1 from hp]; exact h1))
    obtain ⟨g', hg'⟩ := IsMon.exist hδ hr (f := fun p => t (th s (a, p)))
      (ht.cont.comp (hs.cont.comp (by fun_prop) fun x hx => ⟨ha, le_of_eq hx⟩)
        fun x hx => hs.maps _ ⟨ha, le_of_eq hx⟩)
      (fun p hp => hout a (s • p) ha
        (by
          rw [norm_smul, show ‖p‖ = 1 from hp, Real.norm_eq_abs, abs_of_pos h0, mul_one]
          exact h1)
        (by rw [norm_smul, show ‖p‖ = 1 from hp, Real.norm_eq_abs, abs_of_pos h0, mul_one]))
    have hnn : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ bd, ‖((1 - x.1) * s + x.1) • x.2‖ = (1 - x.1) * s + x.1 := by
      rintro ⟨τ, p⟩ ⟨⟨h2, h3⟩, hp⟩
      have : 0 ≤ (1 - τ) * s := mul_nonneg (by linarith) h0.le
      rw [norm_smul, show ‖p‖ = 1 from hp, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
    obtain ⟨w, rfl⟩ := IsMon.hty hδ hr (Φ := fun x => t (a, ((1 - x.1) * s + x.1) • x.2))
      (g := g') (g' := g)
      (ht.cont.comp (by fun_prop) fun x hx => ⟨ha, by
        rw [hnn x hx]; nlinarith [hx.1.1, hx.1.2]⟩)
      (fun τ hτ p hp => hout _ _ ha (by rw [hnn (τ, p) ⟨hτ, hp⟩]; nlinarith [hτ.1, hτ.2])
        (by rw [hnn (τ, p) ⟨hτ, hp⟩]; nlinarith [hτ.1, hτ.2]))
      (by simpa [th] using hg') (by simpa using hg)
    exact Mer.of_one hS hδ hr ht (fun v p hv hp => hout v p hv hp.le (by rw [hp]; exact h1)) ha hg
      ((hm a ha g' hg').conj w)
  | node t H c L₁ L₂ hH h0 h1 r1 r2 i1 i2 =>
    intro ht hW i hL
    have j1 := isJ_kd F hH (isK_k1 h0 h1)
    have j2 := isJ_kd F hH (isK_k2 h0 h1)
    have m2 : Mer r (fun x => t (kd F H (k2 c) x)) i (i + L₂.length) := by
      refine i2 (ht.comp j2) (fun x hx hx' => hW _ (j2.maps x hx) fun u hu => ?_) i fun k hk => ?_
      · rcases List.mem_append.1 hu with hu | hu
        · exact hx' u hu
        · obtain ⟨j, hj, rfl⟩ := r1.fac u hu
          rintro ⟨x', hx', e⟩
          have h3 := hj.maps _ (Op_sub hx')
          exact kd_ne F hH h0 h1 h3 hx (ht.inj (j1.maps _ h3) (j2.maps _ hx) e)
      · have := hL k (by rw [List.length_append]; omega)
        rwa [List.getElem_append_left hk] at this
    have m1 : Mer r (fun x => t (kd F H (k1 c) x)) (i + L₂.length)
        (i + L₂.length + L₁.length) := by
      refine i1 (ht.comp j1) (fun x hx hx' => hW _ (j1.maps x hx) fun u hu => ?_) _ fun k hk => ?_
      · rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨j, hj, rfl⟩ := r2.fac u hu
          rintro ⟨x', hx', e⟩
          have h3 := hj.maps _ (Op_sub hx')
          exact kd_ne F hH h0 h1 hx h3 (ht.inj (j1.maps _ hx) (j2.maps _ h3) e.symm)
        · exact hx' u hu
      · have := hL (L₂.length + k) (by rw [List.length_append]; omega)
        rw [List.getElem_append_right (by omega)] at this
        simpa [add_assoc] using this
    have hbd : ∀ v p, ‖v‖ = 1 → ‖p‖ = 1 → t (v, p) ∈ W := by
      intro v p hv hp
      refine hW _ ⟨hv, hp.le⟩ fun u hu => ?_
      obtain ⟨j, hj, rfl⟩ := (Rf.node t H c L₁ L₂ hH h0 h1 r1 r2).fac u hu
      rintro ⟨x, hx, e⟩
      have h2 := hj.op x hx
      have h3 := ht.inj (Op_sub h2) ⟨hv, hp.le⟩ e
      rw [h3] at h2
      exact absurd hp h2.2.ne
    -- the slice
    have hsl : ∀ y : ℝ, |y| ≤ 1 → ‖a + y • F.e‖ = 1 := by
      intro y hy
      rw [F.nrm]; simp [hya, F.ye, ha, hy]
    have hlf : ∀ k (z : ℝ × (ℝ × ℝ)), lf F k (a + z.1 • F.e, z.2) =
        (a + (k z).1 • F.e, (k z).2) := by
      rintro k ⟨y, p⟩
      simp only [lf, map_add, hya, map_smul, F.ye, smul_eq_mul, mul_one, zero_add, Prod.mk.injEq,
        and_true]
      rw [sub_smul]; abel
    set f : ℝ × (ℝ × ℝ) → E := fun z => t (H (a + z.1 • F.e), z.2) with hf
    have hfZ : ∀ z ∈ Zc c, f z ∈ W := by
      intro z hz
      have hz1 : (H (a + z.1 • F.e), z.2) ∈ Sd V := ⟨by simp [hH.nrm, hsl _ hz.1], hz.2.1⟩
      refine hW _ hz1 fun u hu => ?_
      have key : ∀ k (hk : IsK k) j, IsJ j → ∀ x ∈ Op V, t (kd F H k (j x)) = f z →
          ∃ y p, |y| ≤ 1 ∧ ‖p‖ < 1 ∧ k (y, p) = z := by
        intro k hk j hj x hx e
        have h2 := hj.op x hx
        have h3 := ht.inj ((isJ_kd F hH hk).maps _ (Op_sub h2)) hz1 e
        simp only [kd, Prod.mk.injEq] at h3
        have h4 := congrArg F.y (hH.inj h3.1)
        rw [y_lf] at h4
        simp only [map_add, hya, map_smul, F.ye, smul_eq_mul, mul_one, zero_add] at h4
        exact ⟨_, _, y_le F h2.1, h2.2, Prod.ext h4 h3.2⟩
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨j, hj, rfl⟩ := r2.fac u hu
        rintro ⟨x, hx, e⟩
        obtain ⟨y, p, hy, hp, rfl⟩ := key _ (isK_k2 h0 h1) j hj x hx e
        refine hz.2.2.2 ?_
        simpa [k2_eq] using k1_ho h0 h1 hy hp
      · obtain ⟨j, hj, rfl⟩ := r1.fac u hu
        rintro ⟨x, hx, e⟩
        obtain ⟨y, p, hy, hp, rfl⟩ := key _ (isK_k1 h0 h1) j hj x hx e
        exact hz.2.2.1 (k1_ho h0 h1 hy hp)
    have hfc : ContinuousOn f (Zc c) :=
      ht.cont.comp (Continuous.continuousOn (by have := hH.cont; fun_prop)) fun z hz =>
        ⟨by simp [hH.nrm, hsl _ hz.1], hz.2.1⟩
    obtain ⟨η, hη, hZ⟩ := ZG.pull (isCompact_Zc c) hδ hr hfc hfZ
    have n0 : ‖a + (0 : ℝ) • F.e‖ = 1 := hsl 0 (by simp)
    have n1 : ‖a + (1 : ℝ) • F.e‖ = 1 := hsl 1 (by simp)
    have n1' : ‖H (a + (1 : ℝ) • F.e)‖ = 1 := by rw [hH.nrm, n1]
    have ec : ∀ v : V, ‖v‖ = 1 → ∀ j, IsJ j →
        ∃ g, IsMon (fun x y => r (t (j (v, x))) (t (j (v, y)))) g ∨
        ¬ ∀ p ∈ bd, t (j (v, p)) ∈ W := by
      intro v hv j hj
      by_cases hh : ∀ p ∈ bd, t (j (v, p)) ∈ W
      · obtain ⟨g, hg⟩ := IsMon.exist hδ hr (f := fun p => t (j (v, p)))
          (ht.cont.comp (hj.cont.comp (by fun_prop) fun x hx => ⟨hv, le_of_eq hx⟩)
            fun x hx => hj.maps _ ⟨hv, le_of_eq hx⟩) hh
        exact ⟨g, .inl hg⟩
      · exact ⟨1, .inr hh⟩
    have e1 : ∀ p, f (k1 c (1, p)) = t (kd F H (k1 c) (a + (1 : ℝ) • F.e, p)) := fun p => by
      simp only [hf, kd]; rw [hlf _ (1, p)]
    have e2 : ∀ p, f (k2 c (0, p)) = t (kd F H (k2 c) (a + (0 : ℝ) • F.e, p)) := fun p => by
      simp only [hf, kd]; rw [hlf _ (0, p)]
    obtain ⟨g, hg⟩ := ec _ n1' _ IsJ.id
    replace hg := hg.resolve_right fun h => h fun p hp => hbd _ _ n1' hp
    obtain ⟨g₁, hg₁⟩ := ec _ n1 _ j1
    replace hg₁ := hg₁.resolve_right fun h => h fun p hp => by
      rw [← e1]; exact hfZ _ (k1_mem h0 h1 (by simp) hp)
    obtain ⟨g₂, hg₂⟩ := ec _ n0 _ j2
    replace hg₂ := hg₂.resolve_right fun h => h fun p hp => by
      rw [← e2]; exact hfZ _ (k2_mem h0 h1 (by simp) hp)
    obtain ⟨w, w', e⟩ := hook_comm h0 h1 hη hZ (g := g) (g₁ := g₁) (g₂ := g₂) hg
      (by simpa only [e1] using hg₁) (by simpa only [e2] using hg₂)
    have l1 := m1 _ n1 _ hg₁
    have l2 := m2 _ n0 _ hg₂
    have p1 := r1.ne_nil
    have p2 := r2.ne_nil
    refine Mer.of_one hS hδ hr ht hbd n1' hg ?_
    rw [e, List.length_append, ← add_assoc]
    exact (Lead.comm (by omega) (by omega) ((l2.inv (by omega)).conj w')
      (l1.inv (by omega))).conj w

end StickyTube

namespace StickyBoundary
open Set StickyCochain StickyMonodromy

variable {α β : Type*} [MetricSpace α] [MetricSpace β]

private theorem H1z.trans {X : Set α} {Y : Set β} (hX : IsCompact X) (hY : IsCompact Y) {f : β → α}
    {g : α → β} (hf : ContinuousOn f Y) (hg : ContinuousOn g X) (mf : ∀ y ∈ Y, f y ∈ X)
    (mg : ∀ x ∈ X, g x ∈ Y) (e : ∀ x ∈ X, f (g x) = x) (h : H1z Y) : H1z X := by
  intro δ hδ a ha
  obtain ⟨η, h0, h1⟩ := ucont hY hf hδ
  obtain ⟨δ', h0', F, hF⟩ := h η h0 (fun x y => a (f x) (f y)) fun x hx y hy z hz i1 i2 i3 =>
    ha _ (mf x hx) _ (mf y hy) _ (mf z hz) (h1 x hx y hy i1) (h1 y hy z hz i2) (h1 x hx z hz i3)
  obtain ⟨η', h2, h3⟩ := ucont hX hg h0'
  refine ⟨η', h2, fun x => F (g x), fun x hx y hy hd => ?_⟩
  have := hF _ (mg x hx) _ (mg y hy) (h3 x hx y hy hd)
  simpa only [e x hx, e y hy] using this

private theorem S2.trans {X X' : Set α} {Y Y' : Set β} (hX' : IsCompact X')
    (hY : IsCompact Y) (hXX : X ⊆ X') {f : β → α}
    {g : α → β} (hf : ContinuousOn f Y) (hg : ContinuousOn g X') (mf : ∀ y ∈ Y, f y ∈ X)
    (mg : ∀ x ∈ X, g x ∈ Y) (mg' : ∀ x ∈ X', g x ∈ Y') (e : ∀ x ∈ X, f (g x) = x) (h : S2 Y Y') :
    S2 X X' := by
  intro δ hδ c hc
  obtain ⟨η, h0, h1⟩ := ucont hY hf hδ
  obtain ⟨δ', h0', c', b, hc', hb⟩ := h η h0 (fun x y z => c (f x) (f y) (f z))
    fun x hx y hy z hz w hw i1 i2 i3 i4 i5 i6 =>
    hc _ (mf x hx) _ (mf y hy) _ (mf z hz) _ (mf w hw) (h1 x hx y hy i1) (h1 x hx z hz i2)
      (h1 x hx w hw i3) (h1 y hy z hz i4) (h1 y hy w hw i5) (h1 z hz w hw i6)
  obtain ⟨η', h2, h3⟩ := ucont hX' hg h0'
  refine ⟨η', h2, fun x y z => c' (g x) (g y) (g z), fun x y => b (g x) (g y), ?_, ?_⟩
  · intro x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
    exact hc' _ (mg' x hx) _ (mg' y hy) _ (mg' z hz) _ (mg' w hw) (h3 x hx y hy i1)
      (h3 x hx z hz i2) (h3 x hx w hw i3) (h3 y hy z hz i4) (h3 y hy w hw i5) (h3 z hz w hw i6)
  · intro x hx y hy z hz i1 i2 i3
    have := hb _ (mg x hx) _ (mg y hy) _ (mg z hz) (h3 x (hXX hx) y (hXX hy) i1)
      (h3 y (hXX hy) z (hXX hz) i2) (h3 x (hXX hx) z (hXX hz) i3)
    simpa only [e x hx, e y hy, e z hz, d1] using this

/-- a cocycle on `S × ∂D` extends, up to a coboundary, to `S × D` -/
private theorem S2_prod {S : Set α} (hS : IsCompact S) (h1 : H1z S) :
    S2 (S ×ˢ bd) (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1}) := by
  intro δ hδ c hc
  have hP : ∀ x ∈ S, (x, P) ∈ S ×ˢ bd := fun x hx => ⟨hx, P_bd⟩
  -- the pulled back cocycle
  have hc' : Z2 (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1}) δ
      fun x y z : α × (ℝ × ℝ) => c (x.1, P) (y.1, P) (z.1, P) := by
    have hd : ∀ x y : α × (ℝ × ℝ), dist x y < δ → dist (x.1, P) (y.1, P) < δ := fun x y h => by
      rw [Prod.dist_eq] at h ⊢
      exact max_lt ((le_max_left _ _).trans_lt h) (by simpa using hδ)
    intro x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
    exact hc _ (hP _ hx.1) _ (hP _ hy.1) _ (hP _ hz.1) _ (hP _ hw.1) (hd _ _ i1) (hd _ _ i2)
      (hd _ _ i3) (hd _ _ i4) (hd _ _ i5) (hd _ _ i6)
  have hsub : bd ⊆ {p : ℝ × ℝ | ‖p‖ ≤ 1} := fun p hp => le_of_eq hp
  -- on the halves the two are cohomologous
  have half : ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ η > 0, ∃ b, Coh2 (S ×ˢ hf s) η c
      (fun x y z => c (x.1, P) (y.1, P) (z.1, P)) b := by
    intro s hs
    obtain ⟨Φ, p, f1, f2, f3, f4⟩ := contr_hf hs
    obtain ⟨η, h0, b, hb⟩ := hty2 (X := S ×ˢ bd) (Y := S ×ˢ hf s) (hS.prod (isCompact_hf s))
      (Φ := fun x => (x.2.1, Φ (x.1, x.2.2)))
      (by
        refine ContinuousOn.prodMk (by fun_prop) (f1.comp (by fun_prop) ?_)
        exact fun x hx => ⟨hx.1, hx.2.2⟩)
      (fun t ht y hy => ⟨hy.1, (f2 t ht _ hy.2).1⟩) hδ hc
    obtain ⟨η', h0', b', hb'⟩ := hty2 (X := S ×ˢ bd) (Y := S ×ˢ hf s) (hS.prod (isCompact_hf s))
      (Φ := fun x => (x.2.1, Φ (x.1, P)))
      (by
        refine ContinuousOn.prodMk (by fun_prop) (f1.comp (by fun_prop) ?_)
        exact fun x hx => ⟨hx.1, P_mem s⟩)
      (fun t ht y hy => ⟨hy.1, (f2 t ht _ (P_mem s)).1⟩) hδ hc
    refine ⟨min η η', lt_min h0 h0', fun x y => b x y + b' x y, fun x hx y hy z hz i1 i2 i3 => ?_⟩
    have e1 := hb x hx y hy z hz (i1.trans_le (min_le_left _ _)) (i2.trans_le (min_le_left _ _))
      (i3.trans_le (min_le_left _ _))
    have e2 := hb' x hx y hy z hz (i1.trans_le (min_le_right _ _)) (i2.trans_le (min_le_right _ _))
      (i3.trans_le (min_le_right _ _))
    simp only [f3 _ hx.2, f3 _ hy.2, f3 _ hz.2, f4 _ hx.2, f4 _ hy.2, f4 _ hz.2, f3 _ (P_mem s),
      f4 _ (P_mem s), Prod.mk.eta, d1] at e1 e2 ⊢
    grind
  obtain ⟨η₁, p1, b₁, hb₁⟩ := half 1 (.inl rfl)
  obtain ⟨η₂, p2, b₂, hb₂⟩ := half (-1) (.inr rfl)
  have hU : S ×ˢ bd = S ×ˢ hf 1 ∪ S ×ˢ hf (-1) := by
    rw [← prod_union]; congr 1
    ext p
    simp only [hf, mem_union, mem_ofPred_eq, ← and_or_left]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rcases le_total 0 p.2 with h' | h'
    · left; linarith
    · right; linarith
  have hI : S ×ˢ hf 1 ∩ S ×ˢ hf (-1) = S ×ˢ {P} ∪ S ×ˢ {Q} := by
    rw [← prod_inter, ← prod_union]; congr 1
    ext ⟨p, q⟩
    simp only [hf, mem_inter_iff, mem_ofPred_eq, mem_union, mem_singleton_iff, P, Q, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      have h4 : q = 0 := by linarith
      subst h4
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs,
        abs_eq zero_le_one] at h1
      simpa using h1
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [Prod.norm_def]
  have hpt : ∀ q : ℝ × ℝ, H1z (S ×ˢ {q}) := fun q =>
    H1z.trans (hS.prod isCompact_singleton) hS (f := fun x => (x, q)) (g := Prod.fst)
      (by fun_prop) (by fun_prop) (fun y hy => ⟨hy, rfl⟩) (fun x hx => hx.1)
      (fun x hx => Prod.ext rfl (by simpa using hx.2.symm)) h1
  have hH : H1z (S ×ˢ hf 1 ∩ S ×ˢ hf (-1)) := by
    rw [hI]
    refine mvH1a (hS.prod isCompact_singleton) (hS.prod isCompact_singleton) (hpt _) (hpt _) ?_
    have : S ×ˢ {P} ∩ S ×ˢ {Q} = (∅ : Set (α × (ℝ × ℝ))) := by
      ext ⟨x, p⟩
      simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, rfl⟩, -, h⟩
      have := congrArg Prod.fst h
      norm_num at this
    rw [this]; exact isPreconnected_empty
  set ε := min δ (min η₁ η₂) with hε
  have ep : 0 < ε := by positivity
  have l0 : ε ≤ δ := by simp [hε]
  have l1 : ε ≤ η₁ := by simp [hε]
  have l2 : ε ≤ η₂ := by simp [hε]
  obtain ⟨δ', h0, b, hb⟩ := mvH2a (hS.prod (isCompact_hf 1)) (hS.prod (isCompact_hf (-1))) hH ep
    (c := fun x y z => c x y z + c (x.1, P) (y.1, P) (z.1, P)) (b₁ := b₁) (b₂ := b₂)
    (by
      rw [← hU]
      intro x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
      have e1 := (hc.mono subset_rfl l0) x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
      have e2 := (hc'.mono (prod_mono subset_rfl hsub) l0) x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
      dsimp only at e2 ⊢
      grind)
    (fun x hx y hy z hz i1 i2 i3 => by
      have := (hb₁.mono subset_rfl l1) x hx y hy z hz i1 i2 i3
      dsimp only at this ⊢
      rw [this]; simp only [Pi.zero_apply]; grind)
    (fun x hx y hy z hz i1 i2 i3 => by
      have := (hb₂.mono subset_rfl l2) x hx y hy z hz i1 i2 i3
      dsimp only at this ⊢
      rw [this]; simp only [Pi.zero_apply]; grind)
  rw [← hU] at hb
  refine ⟨min δ δ', lt_min hδ h0, _, b, hc'.mono subset_rfl (min_le_left _ _),
    fun x hx y hy z hz i1 i2 i3 => ?_⟩
  have := (hb.mono subset_rfl (min_le_right δ δ')) x hx y hy z hz i1 i2 i3
  simp only [Pi.zero_apply] at this
  grind

private theorem isCompact_disc : IsCompact {p : ℝ × ℝ | ‖p‖ ≤ 1} := by
  have : {p : ℝ × ℝ | ‖p‖ ≤ 1} = Metric.closedBall (0 : ℝ × ℝ) 1 := by ext; simp
  rw [this]; exact isCompact_closedBall _ _

/-- the boundary of an embedded tube -/
private theorem S2_tube {S : Set α} (hS : IsCompact S) (h1 : H1z S) {t : α × (ℝ × ℝ) → β}
    (hc : ContinuousOn t (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1})) (hi : InjOn t (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1})) :
    S2 (t '' (S ×ˢ bd)) (t '' (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1})) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · intro δ hδ c hc
    exact ⟨1, one_pos, 0, 0, by simp [Z2], by simp [Coh2]⟩
  have hne : Nonempty (α × (ℝ × ℝ)) := ⟨(x₀, P)⟩
  have hsub : S ×ˢ bd ⊆ S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1} :=
    prod_mono subset_rfl fun p hp => le_of_eq hp
  have hK := hS.prod isCompact_disc
  set g := Function.invFunOn t (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1})
  have hg : ∀ x ∈ S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1}, g (t x) = x := fun x hx =>
    hi.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g (t '' (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1})) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨t '' (S ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1} ∩ C),
      ((hK.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      rw [mem_preimage, hg x hx] at hy
      exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hy⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hg x hx], x, hx, rfl⟩
  refine S2.trans
    (hK.image_of_continuousOn hc) (hS.prod isCompact_bd) (image_mono hsub) (f := t) (g := g)
    (hc.mono hsub) hgc (fun y hy => ⟨y, hy, rfl⟩) ?_ ?_ ?_ (S2_prod hS h1)
  · rintro _ ⟨x, hx, rfl⟩; rwa [hg x (hsub hx)]
  · rintro _ ⟨x, hx, rfl⟩; rwa [hg x hx]
  · rintro _ ⟨x, hx, rfl⟩; rw [hg x (hsub hx)]

/-- the generator of the first cohomology of the boundary of the square -/
private def tta (x y : ℝ × ℝ) : ZMod 2 :=
  if x.1 < 0 ∧ y.1 < 0 then (if 0 ≤ x.2 then 1 else 0) + (if 0 ≤ y.2 then 1 else 0) else 0

private theorem tta_side {x y : ℝ × ℝ} (hx : x ∈ bd) (hd : dist x y < 1 / 2) (h1 : x.1 < 0)
    (h2 : 0 ≤ y.1) : (x.2 = 1 ∧ 0 < y.2) ∨ (x.2 = -1 ∧ y.2 < 0) := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd
  obtain ⟨-, -, h3⟩ := StickyHook.bd_iff.1 hx
  rcases h3 with h3 | h3
  · rw [abs_of_neg h1] at h3; linarith
  · rcases (abs_eq zero_le_one).1 h3 with h3 | h3
    · left; exact ⟨h3, by linarith⟩
    · right; exact ⟨h3, by linarith⟩

private theorem tta_Z1 : Z1 bd (1 / 2) tta := by
  intro x hx y hy z hz h1 h2 h3
  have h1' : dist y x < 1 / 2 := by rwa [dist_comm]
  have h2' : dist z y < 1 / 2 := by rwa [dist_comm]
  have h3' : dist z x < 1 / 2 := by rwa [dist_comm]
  unfold tta
  rcases lt_or_ge x.1 0 with a | a <;> rcases lt_or_ge y.1 0 with b | b <;>
    rcases lt_or_ge z.1 0 with c | c <;> simp only [a, b, c, not_lt.2, and_self, and_true,
      and_false, ite_true, ite_false, add_zero, zero_add]
  · split_ifs <;> decide
  · rcases tta_side hx h3 a c with h | h <;> rcases tta_side hy h2 b c with h' | h' <;>
      first | (exfalso; linarith [h.2, h'.2]) | (rw [h.1, h'.1]; norm_num)
    decide
  · rcases tta_side hx h1 a b with h | h <;> rcases tta_side hz h2' c b with h' | h' <;>
      first | (exfalso; linarith [h.2, h'.2]) | (rw [h.1, h'.1]; norm_num)
    decide
  · rcases tta_side hy h1' b a with h | h <;> rcases tta_side hz h3' c a with h' | h' <;>
      first | (exfalso; linarith [h.2, h'.2]) | (rw [h.1, h'.1]; norm_num)
    decide

private theorem tta_mon :
    IsMon (fun x y => Multiplicative.ofAdd (tta x y)) (Multiplicative.ofAdd 1) := by
  refine ⟨1, fun x => Multiplicative.ofAdd (if x.1 < 0 ∧ 0 ≤ x.2 then 1 else 0),
    ⟨1 / 2, by norm_num, fun x hx y hy hd => ?_⟩, ⟨1 / 2, by norm_num, fun x hx y hy hd => ?_⟩, ?_⟩
  · have h1 : 0 ≤ x.2 := by simpa using hx.2
    have h2 : 0 ≤ y.2 := by simpa using hy.2
    simp only [tta, h1, h2, ite_true, Pi.one_apply, inv_one, mul_one]
    split_ifs <;> decide
  · have h1 : x.2 ≤ 0 := by simpa using hx.2
    have h2 : y.2 ≤ 0 := by simpa using hy.2
    have hd' : dist y x < 1 / 2 := by rwa [dist_comm]
    unfold tta
    rcases lt_or_ge x.1 0 with a | a <;> rcases lt_or_ge y.1 0 with b | b
    · simp only [a, b, and_self, ite_true, true_and]
      split_ifs <;> decide
    · rcases tta_side hx.1 hd a b with h | h
      · linarith [h.2]
      · simp only [a, not_lt.2 b, and_false, false_and, ite_false, h.1]; norm_num
    · rcases tta_side hy.1 hd' b a with h | h
      · linarith [h.2]
      · simp only [b, not_lt.2 a, false_and, ite_false, h.1]; norm_num
    · simp [not_lt.2 a, not_lt.2 b]
  · norm_num [P, Q]
    decide

end StickyBoundary

namespace StickyFill
open Set StickyCochain

variable {α : Type*} [MetricSpace α]

/-- the cocycle condition for the matrix entry `(i, j)` -/
private def Cond (X : Set α) (δ : ℝ) (r : ℕ → ℕ → α → α → ZMod 2) (i j : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y < δ → dist y z < δ → dist x z < δ →
    r i j x z = r i j x y + r i j y z + ∑ k ∈ Finset.Ioo i j, r i k x y * r k j y z

private theorem Cond.mono {X : Set α} {δ δ' : ℝ} {r : ℕ → ℕ → α → α → ZMod 2} {i j : ℕ}
    (h : Cond X δ r i j) (hd : δ' ≤ δ) : Cond X δ' r i j := fun x hx y hy z hz i1 i2 i3 =>
  h x hx y hy z hz (i1.trans_le hd) (i2.trans_le hd) (i3.trans_le hd)

private theorem Cond.congr {X : Set α} {δ : ℝ} {r r' : ℕ → ℕ → α → α → ZMod 2} {i j : ℕ}
    (h : Cond X δ r i j) (e : ∀ a b, i ≤ a → a < b → b ≤ j → r' a b = r a b) (hij : i < j) :
    Cond X δ r' i j := by
  intro x hx y hy z hz i1 i2 i3
  rw [e i j le_rfl hij le_rfl, h x hx y hy z hz i1 i2 i3]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ioo] at hk
  rw [e i k le_rfl hk.1 hk.2.le, e k j hk.1.le hk.2 le_rfl]

/-- the obstruction to the entry `(i, j)` is a two-cocycle -/
private theorem obs {X : Set α} {δ : ℝ} {r : ℕ → ℕ → α → α → ZMod 2} {i j : ℕ}
    (h : ∀ a b, i ≤ a → a < b → b ≤ j → b - a < j - i → Cond X δ r a b) :
    Z2 X δ fun x y z => ∑ k ∈ Finset.Ioo i j, r i k x y * r k j y z := by
  intro x hx y hy z hz w hw i1 i2 i3 i4 i5 i6
  have e1 : ∀ k ∈ Finset.Ioo i j, r i k x z * r k j z w = r i k x y * r k j z w +
      r i k y z * r k j z w + ∑ l ∈ Finset.Ioo i k, r i l x y * r l k y z * r k j z w := by
    intro k hk
    rw [Finset.mem_Ioo] at hk
    rw [h i k le_rfl hk.1 hk.2.le (by omega) x hx y hy z hz i1 i4 i2, add_mul, add_mul,
      Finset.sum_mul]
  have e2 : ∀ k ∈ Finset.Ioo i j, r i k x y * r k j y w = r i k x y * r k j y z +
      r i k x y * r k j z w + ∑ l ∈ Finset.Ioo k j, r i k x y * r k l y z * r l j z w := by
    intro k hk
    rw [Finset.mem_Ioo] at hk
    rw [h k j hk.1.le hk.2 le_rfl (by omega) y hy z hz w hw i4 i6 i5, mul_add, mul_add,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
  have e3 : ∑ k ∈ Finset.Ioo i j, ∑ l ∈ Finset.Ioo i k, r i l x y * r l k y z * r k j z w =
      ∑ k ∈ Finset.Ioo i j, ∑ l ∈ Finset.Ioo k j, r i k x y * r k l y z * r l j z w := by
    refine Finset.sum_comm' fun a b => ?_
    simp only [Finset.mem_Ioo]; omega
  beta_reduce
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  simp only [Finset.sum_add_distrib]
  rw [e3]
  grind

/-- filling in the missing entries of a unitriangular matrix cocycle -/
private theorem fill {X : Set α} (hX : H2z X) {S : Set (ℕ × ℕ)}
    (hS : ∀ i j a b, (i, j) ∈ S → i ≤ a → a < b → b ≤ j → (a, b) ∈ S) {δ : ℝ} (hδ : 0 < δ)
    {r : ℕ → ℕ → α → α → ZMod 2} (hr : ∀ i j, i < j → (i, j) ∈ S → Cond X δ r i j) (n : ℕ) :
    ∃ δ' > 0, ∃ r' : ℕ → ℕ → α → α → ZMod 2, (∀ i j, (i, j) ∈ S → r' i j = r i j) ∧
      ∀ i j, i < j → j ≤ n → Cond X δ' r' i j := by
  classical
  have key : ∀ m : ℕ, ∃ δ' > 0, ∃ r' : ℕ → ℕ → α → α → ZMod 2,
      (∀ i j, (i, j) ∈ S → r' i j = r i j) ∧
      ∀ i j, i < j → j ≤ n → ((i, j) ∈ S ∨ j - i < m) → Cond X δ' r' i j := by
    intro m
    induction m with
    | zero => exact ⟨δ, hδ, r, fun _ _ _ => rfl, fun i j hij _ h => hr i j hij (by simpa using h)⟩
    | succ m ih =>
      obtain ⟨δ₁, dp, r₁, e1, h1⟩ := ih
      have ex : ∀ i, ∃ η > 0, ∃ b : α → α → ZMod 2, i + m ≤ n → 0 < m →
          ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, dist x y < η → dist y z < η → dist x z < η →
          b x z = b x y + b y z + ∑ k ∈ Finset.Ioo i (i + m), r₁ i k x y * r₁ k (i + m) y z := by
        intro i
        by_cases hi : i + m ≤ n ∧ 0 < m
        · have ho := obs (X := X) (δ := δ₁) (r := r₁) (i := i) (j := i + m)
            fun a b ha hab hb hl => h1 a b hab (hb.trans hi.1) (.inr (by omega))
          obtain ⟨η, h0, b, hb⟩ := hX δ₁ dp _ ho
          refine ⟨η, h0, b, fun _ _ x hx y hy z hz i1 i2 i3 => ?_⟩
          have := hb x hx y hy z hz i1 i2 i3
          simp only [d1, Pi.zero_apply] at this
          grind
        · exact ⟨1, one_pos, 0, fun h h' => absurd ⟨h, h'⟩ hi⟩
      choose η h0 b hb using ex
      obtain ⟨δ₂, d2, hd⟩ : ∃ δ₂ > 0, ∀ i ≤ n, δ₂ ≤ η i := by
        refine ⟨(Finset.range (n + 1)).inf' (Finset.nonempty_range_iff.2 (by omega)) η,
          ?_, fun i hi => ?_⟩
        · exact (Finset.lt_inf'_iff _).2 fun i _ => h0 i
        · exact Finset.inf'_le _ (by simp; omega)
      set r₂ : ℕ → ℕ → α → α → ZMod 2 := fun i j =>
        if j = i + m ∧ (i, j) ∉ S then b i else r₁ i j with hr₂
      have es : ∀ i j, (i, j) ∈ S → r₂ i j = r₁ i j := fun i j h => by
        simp only [hr₂]; rw [ite_eq_right]; exact fun h' => h'.2 h
      have el : ∀ i j, j - i < m → r₂ i j = r₁ i j := fun i j h => by
        simp only [hr₂]; rw [ite_eq_right]; rintro ⟨rfl, -⟩; omega
      refine ⟨min δ₁ δ₂, lt_min dp d2, r₂, fun i j h => by rw [es i j h, e1 i j h],
        fun i j hij hj h => ?_⟩
      by_cases hs : (i, j) ∈ S
      · refine ((h1 i j hij hj (.inl hs)).mono (min_le_left _ _)).congr
          (fun a b ha hab hb => ?_) hij
        exact es a b (hS i j a b hs ha hab hb)
      by_cases hm : j - i < m
      · refine ((h1 i j hij hj (.inr hm)).mono (min_le_left _ _)).congr
          (fun a b ha hab hb => ?_) hij
        exact el a b (by omega)
      have hj' : j = i + m := by
        rcases h with h | h
        · exact absurd h hs
        · omega
      subst hj'
      intro x hx y hy z hz i1 i2 i3
      have hd' := (min_le_right δ₁ δ₂).trans (hd i (by omega))
      have := hb i hj (by omega) x hx y hy z hz (i1.trans_le hd') (i2.trans_le hd')
        (i3.trans_le hd')
      have e0 : r₂ i (i + m) = b i := by simp [hr₂, hs]
      rw [e0, this]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ioo] at hk
      rw [el i k (by omega), el k (i + m) (by omega)]
  obtain ⟨δ', h0, r', h1, h2⟩ := key (n + 1)
  exact ⟨δ', h0, r', h1, fun i j hij hj => h2 i j hij hj (.inr (by omega))⟩

end StickyFill

namespace StickySmall
open Set StickyShrink StickyCochain StickyMonodromy StickyHook StickyTube StickyBoundary

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MetricSpace E]

private theorem isCompact_S : IsCompact {v : V | ‖v‖ = 1} := by
  have hps : ProperSpace V := FiniteDimensional.proper ℝ V
  have h : {v : V | ‖v‖ = 1} = Metric.sphere 0 1 := by ext; simp
  rw [h]; exact isCompact_sphere _ _

private theorem isCompact_Sd : IsCompact (Sd V) := isCompact_S.prod isCompact_disc

omit [FiniteDimensional ℝ V] in
private theorem lf_near (F : FS V) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {x : V × (ℝ × ℝ)}
    (hx : x ∈ Sd V) :
    dist (lf F (k1 c) x).1 (F.fd 1 x.1) ≤ 2 * c ∧
      dist (lf F (k2 c) x).1 (F.fd (-1) x.1) ≤ 2 * c := by
  obtain ⟨r1, r2⟩ := rr_bd ((le_max_left _ _).trans hx.2 : |x.2.1| ≤ 1)
  obtain ⟨a1, a2⟩ := Yf_abs h0 h1 (by linarith : 0 ≤ rr x.2.1) (y_le F hx.1)
  have a3 : abs (Yf c (rr x.2.1) (F.y x.1) - |F.y x.1|) ≤ 2 * c :=
    abs_le.2 ⟨by nlinarith, by linarith⟩
  constructor
  · have e : (lf F (k1 c) x).1 - F.fd 1 x.1 = (Yf c (rr x.2.1) (F.y x.1) - |F.y x.1|) • F.e := by
      simp only [lf, FS.fd, k1]; module
    rw [dist_eq_norm, e, norm_smul, F.ne, mul_one]; exact a3
  · have e : (lf F (k2 c) x).1 - F.fd (-1) x.1 =
        (-(Yf c (rr x.2.1) (F.y x.1) - |F.y x.1|)) • F.e := by
      simp only [lf, FS.fd, k2]; module
    rw [dist_eq_norm, e, norm_smul, F.ne, mul_one, norm_neg]; exact a3

private theorem shrink (F : FS V) {ε' : ℝ} {f : V → V} (hw : Win F ε' f) : IsN f → ∀ {G : V → E},
    ContinuousOn G {v | ‖v‖ = 1} → ∀ {ω : ℝ}, (∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → dist u v ≤ ε' →
      dist (G u) (G v) ≤ ω) → ∀ (t : V × (ℝ × ℝ) → E) (η₀ η : ℝ), η₀ < η →
      (∀ x ∈ Sd V, dist (t x) (G (f x.1)) ≤ η₀) →
      ∃ L, Rf F t L ∧ ∀ u ∈ L, ∀ x ∈ Sd V, ∀ y ∈ Sd V, dist (u x) (u y) ≤ 2 * η + ω := by
  induction hw with
  | leaf f h =>
    intro hf G hG ω hω t η₀ η hη ht
    refine ⟨[t], .one t, fun u hu x hx y hy => ?_⟩
    rw [List.mem_singleton] at hu; subst hu
    have h1 := ht x hx
    have h2 := ht y hy
    have h3 := hω _ _ (by rw [hf.nrm, hx.1]) (by rw [hf.nrm, hy.1]) (h _ _ hx.1 hy.1)
    have h4 := dist_triangle4 (u x) (G (f x.1)) (G (f y.1)) (u y)
    rw [dist_comm (G (f y.1)) (u y)] at h4
    linarith
  | node f H hH _ _ i1 i2 =>
    intro hf G hG ω hω t η₀ η hη ht
    have hc : ContinuousOn (fun v => G (f (H v))) {v | ‖v‖ = 1} :=
      hG.comp (hf.cont.comp hH.cont).continuousOn fun v hv => by
        simp only [mem_ofPred_eq] at hv ⊢; rw [hf.nrm, hH.nrm, hv]
    obtain ⟨η', e0, he⟩ := ucont isCompact_S hc (show 0 < (η - η₀) / 2 by linarith)
    set c := min (1 / 2) (η' / 4) with hcd
    have c0 : 0 < c := by positivity
    have c1 : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have c2 : 2 * c < η' := by have := min_le_right (1 / 2) (η' / 4); linarith
    have step : ∀ (k) (hk : IsK k) (s : ℝ), |s| = 1 →
        (∀ x ∈ Sd V, dist (lf F k x).1 (F.fd s x.1) ≤ 2 * c) → ∀ x ∈ Sd V,
        dist (t (kd F H k x)) (G (f (H (F.fd s x.1)))) ≤ (η₀ + η) / 2 := by
      intro k hk s hs hn x hx
      have h1 := ht _ ((isJ_kd F hH hk).maps x hx)
      have h2 := he _ ((isJ_lf F hk).maps x hx).1 (F.fd s x.1)
        (by simp only [mem_ofPred_eq]; rw [F.norm_fd hs, hx.1]) ((hn x hx).trans_lt c2)
      have h3 := dist_triangle (t (kd F H k x)) (G (f (H (lf F k x).1))) (G (f (H (F.fd s x.1))))
      simp only [kd] at h1 h3 ⊢
      linarith
    obtain ⟨L₁, r1, d1⟩ := i1 (hf.comp (hH.toN.comp (F.isN (by simp)))) hG hω _ _ η
      (by linarith) (step _ (isK_k1 c0 c1) 1 (by simp) fun x hx => (lf_near F c0 c1 hx).1)
    obtain ⟨L₂, r2, d2⟩ := i2 (hf.comp (hH.toN.comp (F.isN (by simp)))) hG hω _ _ η
      (by linarith) (step _ (isK_k2 c0 c1) (-1) (by simp) fun x hx => (lf_near F c0 c1 hx).2)
    refine ⟨L₂ ++ L₁, .node t H c L₁ L₂ hH c0 c1 r1 r2, fun u hu => ?_⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact d2 u hu
    · exact d1 u hu

/-- every tube has refinements by small tubes -/
private theorem small1 (F : FS V) (hF : ∀ ε > 0, Win F ε id) {t : V × (ℝ × ℝ) → E} (ht : IsT t)
    {ε : ℝ}
    (hε : 0 < ε) : ∃ L, Rf F t L ∧ ∀ u ∈ L, ∀ x ∈ Sd V, ∀ y ∈ Sd V, dist (u x) (u y) ≤ ε := by
  obtain ⟨η, h0, h1⟩ := ucont isCompact_Sd ht.cont (show 0 < ε / 8 by positivity)
  set s := min 1 (η / 2) with hs
  have s0 : 0 < s := by positivity
  have s1 : s ≤ 1 := min_le_left _ _
  have s2 : s < η := (min_le_right _ _).trans_lt (by linarith)
  have hz : ∀ v : V, ‖v‖ = 1 → (v, (0 : ℝ × ℝ)) ∈ Sd V := fun v hv => ⟨hv, by simp⟩
  obtain ⟨L, r, d⟩ := shrink F (hF (η / 2) (by positivity)) IsH.id.toN
    (G := fun v => t (v, 0)) (ht.cont.comp (by fun_prop) fun v hv => hz v hv) (ω := ε / 8)
    (fun u v hu hv hd => (h1 _ (hz u hu) _ (hz v hv) (by
      rw [Prod.dist_eq]; exact max_lt (hd.trans_lt (by linarith)) (by simpa using h0))).le)
    (fun x => t (th s x)) (ε / 8) (ε / 4) (by linarith) (fun x hx => (h1 _
      ((isJ_th s0 s1).maps x hx) _ (hz _ hx.1) (by
        rw [Prod.dist_eq]
        refine max_lt (by simpa [th] using h0) ?_
        simp only [th, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos s0]
        have := hx.2
        nlinarith [norm_nonneg x.2])).le)
  exact ⟨L, .thin t s L s0 s1 r, fun u hu x hx y hy => (d u hu x hx y hy).trans (by linarith)⟩

private theorem small (F : FS V) (hF : ∀ ε > 0, Win F ε id) {t : V × (ℝ × ℝ) → E} (ht : IsT t)
    {ε : ℝ}
    (hε : 0 < ε) : ∃ L, Rf F t L ∧ 2 ≤ L.length ∧
      ∀ u ∈ L, ∀ x ∈ Sd V, ∀ y ∈ Sd V, dist (u x) (u y) ≤ ε := by
  have c0 : (0 : ℝ) < 1 / 2 := by norm_num
  have c1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨L₁, r1, d1⟩ := small1 F hF (ht.comp (isJ_kd F IsH.id (isK_k1 c0 c1))) hε
  obtain ⟨L₂, r2, d2⟩ := small1 F hF (ht.comp (isJ_kd F IsH.id (isK_k2 c0 c1))) hε
  refine ⟨L₂ ++ L₁, .node t _ _ L₁ L₂ IsH.id c0 c1 r1 r2, ?_, fun u hu => ?_⟩
  · have := r1.ne_nil
    have := r2.ne_nil
    rw [List.length_append]; omega
  · rcases List.mem_append.1 hu with hu | hu
    · exact d2 u hu
    · exact d1 u hu

end StickySmall

namespace StickyDual
open Set StickyShrink StickyCochain StickyMonodromy StickyUnitriangular StickyFill StickyTube
  StickyBoundary StickySmall

private theorem emb_inv {α β : Type*} [MetricSpace α] [MetricSpace β] [Nonempty α] {K : Set α}
    (hK : IsCompact K) {t : α → β} (hc : ContinuousOn t K) (hi : InjOn t K) :
    ∃ g : β → α, ContinuousOn g (t '' K) ∧ ∀ x ∈ K, g (t x) = x := by
  classical
  have hg : ∀ x ∈ K, Function.invFunOn t K (t x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  refine ⟨Function.invFunOn t K, ?_, hg⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨t '' (K ∩ C),
    ((hK.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hg x hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hy⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hg x hx], x, hx, rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- the open part of a tube is open in the ambient space -/
private theorem isOpen_tube {t : V × (ℝ × ℝ) → V × ℝ} (ht : IsT t) : IsOpen (t '' Op V) := by
  have hO : IsOpen {z : V × ℝ | |‖z.1‖ - 1| < 1 / 4 ∧ |z.2| < 1 / 4} := by
    refine IsOpen.inter (s := {z : V × ℝ | |‖z.1‖ - 1| < 1 / 4})
      (t := {z : V × ℝ | |z.2| < 1 / 4}) (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_) <;> fun_prop
  set O : TopologicalSpace.Opens (V × ℝ) := ⟨_, hO⟩ with hOd
  let ret : O → V × (ℝ × ℝ) := fun z => (‖z.1.1‖⁻¹ • z.1.1, (4 * (‖z.1.1‖ - 1), 4 * z.1.2))
  have pos : ∀ z : O, 0 < ‖z.1.1‖ := fun z => by
    have := (abs_lt.1 z.2.1).1; linarith
  have hm : ∀ z, ret z ∈ Op V := by
    intro z
    refine ⟨by simp [ret, norm_smul, (pos z).ne'], ?_⟩
    have h1 := z.2.1
    have h2 := z.2.2
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_lt ?_ ?_
    · simp only [ret]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    · simp only [ret]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have hrc : Continuous ret := by
    have h1 : Continuous fun z : O => ‖z.1.1‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun z => (pos z).ne'
    fun_prop
  have hri : Function.Injective ret := by
    intro z z' h
    simp only [ret, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 : ‖z.1.1‖ = ‖z'.1.1‖ := by linarith
    rw [h4] at h1
    exact Subtype.ext (Prod.ext (smul_right_injective _ (inv_ne_zero (pos z').ne') h1)
      (by linarith))
  have hop := MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted.invarianceOfDomain_chartedSpace
    (M := O) (N := V × ℝ) (modelWithCornersSelf ℝ (V × ℝ)) (modelWithCornersSelf ℝ (V × ℝ)) rfl rfl
    (fun z => t (ret z)) (ht.cont.comp_continuous hrc fun z => Op_sub (hm z))
    (fun z z' h => hri (ht.inj (Op_sub (hm z)) (Op_sub (hm z')) h))
  convert hop.isOpen_range using 1
  ext y
  constructor
  · rintro ⟨⟨v, p, q⟩, ⟨hv, hp⟩, rfl⟩
    simp only at hv hp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
    simp only at hp
    have h1 := abs_lt.1 hp.1
    have hn : ‖(1 + p / 4) • v‖ = 1 + p / 4 := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h4 : (0 : ℝ) < 4 := by norm_num
    refine ⟨⟨((1 + p / 4) • v, q / 4), ?_, ?_⟩, ?_⟩
    · simp only [hn, add_sub_cancel_left, abs_div, abs_of_pos h4]; linarith [hp.1]
    · simp only [abs_div, abs_of_pos h4]; linarith [hp.2]
    · simp only [ret, hn, smul_smul]
      rw [inv_mul_cancel₀ (by linarith), one_smul]
      congr 3 <;> ring
  · rintro ⟨z, rfl⟩; exact ⟨_, hm z, rfl⟩

/-- the complement of the open tubes -/
private def Cm (B : Set (V × ℝ)) (L : List (V × (ℝ × ℝ) → V × ℝ)) : Set (V × ℝ) :=
  {x | x ∈ B ∧ ∀ u ∈ L, x ∉ u '' Op V}

private theorem isCompact_Cm {B : Set (V × ℝ)} (hB : IsCompact B) {L} (hL : ∀ u ∈ L, IsT u) :
    IsCompact (Cm B L) := by
  have h : Cm B L = B ∩ (⋃ u ∈ {u | u ∈ L}, u '' Op V)ᶜ := by ext x; simp [Cm]
  rw [h]
  exact hB.inter_right (isClosed_compl_iff.2 (isOpen_biUnion fun u hu => isOpen_tube (hL u hu)))

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem Sd_eq : Sd V = {v : V | ‖v‖ = 1} ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1} := rfl

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem bd_out {t : V × (ℝ × ℝ) → V × ℝ} (ht : InjOn t (Sd V)) {x : V × (ℝ × ℝ)}
    (hx : x ∈ Sd V) : t x ∉ t '' Op V ↔ x ∈ {v : V | ‖v‖ = 1} ×ˢ bd := by
  constructor
  · intro h
    refine ⟨hx.1, le_antisymm hx.2 (not_lt.1 fun h' => h ⟨x, ⟨hx.1, h'⟩, rfl⟩)⟩
  · rintro ⟨-, h⟩ ⟨y, hy, e⟩
    rw [ht (Op_sub hy) hx e] at hy
    exact absurd h hy.2.ne

private theorem h2_Cm {B : Set (V × ℝ)} (hB : IsCompact B) (h2 : H2z B)
    (h1 : H1z {v : V | ‖v‖ = 1}) :
    ∀ L : List (V × (ℝ × ℝ) → V × ℝ), (∀ u ∈ L, IsT u ∧ u '' Sd V ⊆ B) →
      L.Pairwise (fun u u' => Disjoint (u '' Sd V) (u' '' Sd V)) → H2z (Cm B L)
  | [], _, _ => by simpa [Cm] using h2
  | t :: L, hL, hd => by
    rw [List.pairwise_cons] at hd
    have ih := h2_Cm hB h2 h1 L (fun u hu => hL u (List.mem_cons_of_mem _ hu)) hd.2
    obtain ⟨ht, htB⟩ := hL t List.mem_cons_self
    have hU : Cm B (t :: L) ∪ t '' Sd V = Cm B L := by
      ext x
      constructor
      · rintro (⟨h, h'⟩ | h)
        · exact ⟨h, fun u hu => h' u (List.mem_cons_of_mem _ hu)⟩
        · exact ⟨htB h, fun u hu hx => Set.disjoint_left.1 (hd.1 u hu) h (image_mono Op_sub hx)⟩
      · rintro ⟨h, h'⟩
        by_cases hx : x ∈ t '' Op V
        · exact .inr (image_mono Op_sub hx)
        · refine .inl ⟨h, fun u hu => ?_⟩
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hx
          · exact h' u hu
    have hI : Cm B (t :: L) ∩ t '' Sd V = t '' ({v : V | ‖v‖ = 1} ×ˢ bd) := by
      ext x
      constructor
      · rintro ⟨⟨h, h'⟩, y, hy, rfl⟩
        exact ⟨y, (bd_out ht.inj hy).1 (h' t List.mem_cons_self), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ Sd V := ⟨hy.1, le_of_eq hy.2⟩
        refine ⟨⟨htB ⟨y, hy', rfl⟩, fun u hu => ?_⟩, y, hy', rfl⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact (bd_out ht.inj hy').2 hy
        · exact fun hx => Set.disjoint_left.1 (hd.1 u hu) ⟨y, hy', rfl⟩ (image_mono Op_sub hx)
    refine mvH2b (isCompact_Cm hB fun u hu => (hL u hu).1)
      (isCompact_Sd.image_of_continuousOn ht.cont) (by rwa [hU]) ?_
    rw [hI]
    exact S2_tube isCompact_S h1 ht.cont ht.inj

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- cocycles which extend over a tube have trivial monodromy -/
private theorem dual0 {X : Set (V × ℝ)} {δ : ℝ} (hδ : 0 < δ) {a} (ha : Z1 X δ a)
    {u : V × (ℝ × ℝ) → V × ℝ} (hu : IsT u) (hX : u '' Sd V ⊆ X) {v : V} (hv : ‖v‖ = 1) :
    IsMon (fun x y => Multiplicative.ofAdd (a (u (v, x)) (u (v, y)))) 1 := by
  have hc : ContinuousOn (fun p => u (v, p)) {p : ℝ × ℝ | ‖p‖ ≤ 1} :=
    hu.cont.comp (by fun_prop) fun p hp => ⟨hv, hp⟩
  have hm : ∀ p : ℝ × ℝ, ‖p‖ ≤ 1 → u (v, p) ∈ X := fun p hp => hX ⟨_, ⟨hv, hp⟩, rfl⟩
  obtain ⟨g, hg⟩ := IsMon.exist hδ ha.toZG (f := fun p => u (v, p))
    (hc.mono fun p hp => le_of_eq hp) fun p hp => hm p (le_of_eq hp)
  have := IsMon.disc hδ ha.toZG hc hm hg
  rwa [this] at hg

private theorem IsMon.mul {G : Type*} [CommGroup G] {r r' : ℝ × ℝ → ℝ × ℝ → G} {g g' : G}
    (h : IsMon r g) (h' : IsMon r' g') : IsMon (fun x y => r x y * r' x y) (g * g') := by
  obtain ⟨F₁, F₂, ⟨η₁, h1, h1'⟩, ⟨η₂, h2, h2'⟩, rfl⟩ := h
  obtain ⟨F₃, F₄, ⟨η₃, h3, h3'⟩, ⟨η₄, h4, h4'⟩, rfl⟩ := h'
  refine ⟨fun x => F₁ x * F₃ x, fun x => F₂ x * F₄ x, ⟨min η₁ η₃, lt_min h1 h3,
    fun x hx y hy hd => ?_⟩, ⟨min η₂ η₄, lt_min h2 h4, fun x hx y hy hd => ?_⟩, ?_⟩
  · change r x y * r' x y = (F₁ x * F₃ x)⁻¹ * (F₁ y * F₃ y)
    rw [h1' x hx y hy (hd.trans_le (min_le_left _ _)),
      h3' x hx y hy (hd.trans_le (min_le_right _ _)), mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · change r x y * r' x y = (F₂ x * F₄ x)⁻¹ * (F₂ y * F₄ y)
    rw [h2' x hx y hy (hd.trans_le (min_le_left _ _)),
      h4' x hx y hy (hd.trans_le (min_le_right _ _)), mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · simp only [mul_inv, mul_assoc, mul_left_comm, mul_comm]

private theorem IsMon.near {G : Type*} [Group G] {r r' : ℝ × ℝ → ℝ × ℝ → G} {g : G} (h : IsMon r g)
    {η : ℝ}
    (h0 : 0 < η) (e : ∀ x ∈ bd, ∀ y ∈ bd, dist x y < η → r' x y = r x y) : IsMon r' g := by
  have := h.gauge (b := fun _ => 1) h0 (r' := r') fun x hx y hy hd => by simp [e x hx y hy hd]
  simpa using this

/-- the class dual to a tube -/
private theorem dual {B : Set (V × ℝ)} (hB : IsCompact B) (h2 : H2z B) {t : V × (ℝ × ℝ) → V × ℝ}
    (ht : IsT t) (htB : t '' Sd V ⊆ B) : ∃ δ > 0, ∃ a, Z1 (Cm B [t]) δ a ∧ ∀ v : V, ‖v‖ = 1 →
      IsMon (fun x y => Multiplicative.ofAdd (a (t (v, x)) (t (v, y))))
        (Multiplicative.ofAdd 1) := by
  have hne : Nonempty (V × (ℝ × ℝ)) := ⟨0⟩
  obtain ⟨g, hg, hgt⟩ := emb_inv isCompact_Sd ht.cont ht.inj
  have hU : Cm B [t] ∪ t '' Sd V = B := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact htB h
    · intro h
      by_cases hx : x ∈ t '' Op V
      · exact .inr (image_mono Op_sub hx)
      · exact .inl ⟨h, fun u hu => by rw [List.mem_singleton] at hu; rwa [hu]⟩
  have cK : IsCompact (t '' Sd V) := isCompact_Sd.image_of_continuousOn ht.cont
  have hgI : ∀ x ∈ Cm B [t] ∩ t '' Sd V, (g x).2 ∈ bd := by
    rintro _ ⟨⟨h, h'⟩, y, hy, rfl⟩
    rw [hgt y hy]
    exact ((bd_out ht.inj hy).1 (h' t (by simp))).2
  obtain ⟨η, h0, hη⟩ := ucont cK (f := fun x => (g x).2) (continuous_snd.comp_continuousOn hg)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨δ, hδ, a, e, f, ha, he, hae⟩ := mvH1b (isCompact_Cm hB (L := [t]) (by simpa using ht)) cK
    (by rwa [hU]) h0 (θ := fun x y => tta (g x).2 (g y).2) (fun x hx y hy z hz i1 i2 i3 =>
      tta_Z1 _ (hgI x hx) _ (hgI y hy) _ (hgI z hz) (hη x hx.2 y hy.2 i1) (hη y hy.2 z hz.2 i2)
        (hη x hx.2 z hz.2 i3))
  refine ⟨δ, hδ, a, ha, fun v hv => ?_⟩
  have hc : ContinuousOn (fun p => t (v, p)) bd :=
    ht.cont.comp (by fun_prop) fun p hp => ⟨hv, le_of_eq hp⟩
  obtain ⟨η', h0', hη'⟩ := ucont isCompact_bd hc hδ
  have m1 := IsMon.mul tta_mon (dual0 hδ he ht subset_rfl hv)
  rw [mul_one] at m1
  have m2 := m1.gauge (b := fun p => Multiplicative.ofAdd (f (t (v, p))))
    (r' := fun x y => Multiplicative.ofAdd (a (t (v, x)) (t (v, y)))) h0' (fun x hx y hy hd => by
      have hx' : (v, x) ∈ Sd V := ⟨hv, le_of_eq hx⟩
      have hy' : (v, y) ∈ Sd V := ⟨hv, le_of_eq hy⟩
      have mem : ∀ z : V × (ℝ × ℝ), z ∈ Sd V → z.2 ∈ bd → t z ∈ Cm B [t] ∩ t '' Sd V :=
        fun z hz hz' => ⟨⟨htB ⟨z, hz, rfl⟩, fun u hu => by
          rw [List.mem_singleton] at hu; rw [hu]
          exact (bd_out ht.inj hz).2 ⟨hz.1, hz'⟩⟩, z, hz, rfl⟩
      rw [hae _ (mem _ hx' hx) _ (mem _ hy' hy) (hη' x hx y hy hd), hgt _ hx', hgt _ hy',
        ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
      congr 1
      grind)
  rwa [mul_right_comm, inv_mul_cancel, one_mul] at m2

/-! ### matrices -/

variable {α : Type*} [MetricSpace α]

/-- the unitriangular matrix with the entries `ρ i j x y` for `i < j ≤ n` -/
private def Am (n : ℕ) (ρ : ℕ → ℕ → α → α → ZMod 2) (x y : α) : T where
  toFun i j := if i = j then 1 else if i < j ∧ j ≤ n then ρ i j x y else 0
  eq_zero_of_not_le' i j h := by
    rw [ite_eq_right (by rintro rfl; exact h le_rfl), ite_eq_right fun h' => h h'.1.le]

omit [MetricSpace α] in
private theorem Am_app (n : ℕ) (ρ : ℕ → ℕ → α → α → ZMod 2) (x y : α) (i j : ℕ) :
    Am n ρ x y i j = if i = j then 1 else if i < j ∧ j ≤ n then ρ i j x y else 0 := rfl

omit [MetricSpace α] in
private theorem Am_mul {n : ℕ} {ρ : ℕ → ℕ → α → α → ZMod 2} {x y z : α}
    (h : ∀ i j, i < j → j ≤ n → ρ i j x z = ρ i j x y + ρ i j y z +
      ∑ k ∈ Finset.Ioo i j, ρ i k x y * ρ k j y z) : Am n ρ x y * Am n ρ y z = Am n ρ x z := by
  ext i j
  rw [IncidenceAlgebra.mul_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · by_cases hj : j ≤ n
    · rw [← Finset.insert_left_Ioc hij.le, ← Finset.insert_right_Ioo hij,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [Am_app, hij.ne, hij, hj, and_self, and_true, ite_true, ite_false, one_mul, mul_one]
      rw [h i j hij hj]
      have e : ∀ k ∈ Finset.Ioo i j,
          ((if i = k then 1 else if i < k ∧ k ≤ n then ρ i k x y else 0) *
          if k = j then 1 else if k < j ∧ j ≤ n then ρ k j y z else 0) = ρ i k x y * ρ k j y z := by
        intro k hk
        rw [Finset.mem_Ioo] at hk
        rw [ite_eq_right hk.1.ne, ite_eq_left ⟨hk.1, hk.2.le.trans hj⟩, ite_eq_right hk.2.ne,
          ite_eq_left ⟨hk.2, hj⟩]
      simp only [hj, and_true] at e
      rw [Finset.sum_congr rfl e]
      ring
    · rw [Am_app, ite_eq_right hij.ne, ite_eq_right fun h => hj h.2]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = j
      · subst hk
        rw [Am_app n ρ x y, ite_eq_right hij.ne, ite_eq_right fun h => hj h.2, zero_mul]
      · rw [Am_app n ρ y z, ite_eq_right hk, ite_eq_right fun h => hj h.2, mul_zero]
  · simp [Am_app]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Am_app, ite_eq_right (by omega),
      ite_eq_right (by omega)]

omit [MetricSpace α] in
private theorem Am_one {n : ℕ} {ρ : ℕ → ℕ → α → α → ZMod 2} {x : α}
    (h : ∀ i j, i < j → j ≤ n → ρ i j x x = ρ i j x x + ρ i j x x +
      ∑ k ∈ Finset.Ioo i j, ρ i k x x * ρ k j x x) : Am n ρ x x = 1 := by
  have key : ∀ m i j, j - i < m → i < j → j ≤ n → ρ i j x x = 0 := by
    intro m
    induction m with
    | zero => intro i j h; omega
    | succ m ih =>
      intro i j hm hij hj
      have := h i j hij hj
      rw [Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_Ioo] at hk
        rw [ih i k (by omega) hk.1 (by omega), zero_mul]] at this
      grind
  ext i j
  rw [Am_app, IncidenceAlgebra.one_apply]
  split_ifs with h1 h2
  · rfl
  · exact key _ i j (Nat.lt_succ_self _) h2.1 h2.2
  · rfl

open scoped Classical in
/-- the matrix as a unit -/
private def Rm (n : ℕ) (ρ : ℕ → ℕ → α → α → ZMod 2) (x y : α) : U :=
  if h : Am n ρ x y * Am n ρ y x = 1 ∧ Am n ρ y x * Am n ρ x y = 1 then
    ⟨Am n ρ x y, Am n ρ y x, h.1, h.2⟩ else 1

private theorem Rm_val {X : Set α} {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {ρ : ℕ → ℕ → α → α → ZMod 2}
    (h : ∀ i j, i < j → j ≤ n → Cond X δ ρ i j) {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (hd : dist x y < δ) : (Rm n ρ x y : T) = Am n ρ x y := by
  have hd' : dist y x < δ := by rwa [dist_comm]
  have h1 : ∀ z ∈ X, Am n ρ z z = 1 := fun z hz => Am_one fun i j hij hj =>
    h i j hij hj z hz z hz z hz (by simpa) (by simpa) (by simpa)
  have h2 : Am n ρ x y * Am n ρ y x = 1 ∧ Am n ρ y x * Am n ρ x y = 1 := by
    constructor
    · rw [Am_mul fun i j hij hj => h i j hij hj x hx y hy x hx hd hd' (by simpa), h1 x hx]
    · rw [Am_mul fun i j hij hj => h i j hij hj y hy x hx y hy hd' hd (by simpa), h1 y hy]
  rw [Rm, dite_eq_left h2]

private theorem Rm_ZG {X : Set α} {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {ρ : ℕ → ℕ → α → α → ZMod 2}
    (h : ∀ i j, i < j → j ≤ n → Cond X δ ρ i j) : ZG X δ (Rm n ρ) := by
  intro x hx y hy z hz i1 i2 i3
  refine Units.ext ?_
  rw [Units.val_mul, Rm_val hδ h hx hy i1, Rm_val hδ h hy hz i2, Rm_val hδ h hx hz i3,
    Am_mul fun i j hij hj => h i j hij hj x hx y hy z hz i1 i2 i3]

/-- the matrix cocycle on the complement of the tubes in a list, dual to these tubes -/
private theorem cocycle {B : Set (V × ℝ)} (hB : IsCompact B) (h2 : H2z B)
    (h1 : H1z {v : V | ‖v‖ = 1})
    (L : List (V × (ℝ × ℝ) → V × ℝ)) (hL : ∀ u ∈ L, IsT u ∧ u '' Sd V ⊆ B)
    (hd : L.Pairwise (fun u u' => Disjoint (u '' Sd V) (u' '' Sd V))) (s : ℕ) :
    ∃ δ > 0, ∃ ρ : ℕ → ℕ → V × ℝ → V × ℝ → ZMod 2,
      (∀ i j, i < j → j ≤ s + L.length → Cond (Cm B L) δ ρ i j) ∧
      ∀ k (hk : k < L.length), Mer (Rm (s + L.length) ρ) L[k] (s + k) (s + k + 1) := by
  classical
  have ex : ∀ i : ℕ, ∃ δ > 0, ∃ a, Z1 (Cm B L) δ a ∧ (∀ k (hk : k < L.length), ∀ v : V, ‖v‖ = 1 →
      IsMon (fun x y => Multiplicative.ofAdd (a (L[k] (v, x)) (L[k] (v, y))))
        (Multiplicative.ofAdd (if i = s + k then 1 else 0))) := by
    intro i
    by_cases hi : s ≤ i ∧ i - s < L.length
    · have hm := List.getElem_mem hi.2
      obtain ⟨δ, hδ, a, ha, hma⟩ := dual hB h2 (hL _ hm).1 (hL _ hm).2
      refine ⟨δ, hδ, a, ha.mono (fun x hx => ⟨hx.1, fun u hu => ?_⟩) le_rfl, fun k hk v hv => ?_⟩
      · rw [List.mem_singleton] at hu; rw [hu]; exact hx.2 _ hm
      · by_cases hik : i = s + k
        · rw [ite_eq_left hik]
          have e : i - s = k := by omega
          have key : ∀ m (hm : m < L.length), m = k → L[m] = L[k] := by rintro m hm rfl; rfl
          rw [key _ hi.2 e] at hma
          exact hma v hv
        · rw [ite_eq_right hik]
          have hk' := List.getElem_mem hk
          refine dual0 hδ ha (hL _ hk').1 (fun x hx => ⟨(hL _ hk').2 hx, fun u hu hxu => ?_⟩) hv
          rw [List.mem_singleton] at hu
          rw [hu] at hxu
          have hp := List.pairwise_iff_getElem.1 hd
          rcases lt_or_gt_of_ne (show i - s ≠ k by omega) with h | h
          · exact Set.disjoint_left.1 (hp _ _ hi.2 hk h) (image_mono Op_sub hxu) hx
          · exact Set.disjoint_left.1 (hp _ _ hk hi.2 h) hx (image_mono Op_sub hxu)
    · refine ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ _ _ => by simp, fun k hk v hv => ?_⟩
      rw [ite_eq_right (by rintro rfl; exact hi ⟨by omega, by omega⟩)]
      exact dual0 (X := univ) one_pos (a := 0) (fun _ _ _ _ _ _ _ _ _ => by simp)
        (hL _ (List.getElem_mem hk)).1 (subset_univ _) hv
  choose δ hδ a ha hma using ex
  set n := s + L.length with hn
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ > 0, ∀ i ≤ n, δ₀ ≤ δ i := by
    refine ⟨(Finset.range (n + 1)).inf' (Finset.nonempty_range_iff.2 (by omega)) δ,
      (Finset.lt_inf'_iff _).2 fun i _ => hδ i, fun i hi => Finset.inf'_le _ (by simp; omega)⟩
  obtain ⟨δ', h0', ρ, e1, e2⟩ := fill (h2_Cm hB h2 h1 L hL hd) (S := {q | q.2 ≤ q.1 + 1 ∧ q.2 ≤ n})
    (fun i j a b h h1 h2 h3 => ⟨by have := h.1; simp only at this ⊢; omega,
      by have := h.2; simp only at this ⊢; omega⟩) hδ₀
    (r := fun i j => if j = i + 1 then a i else 0)
    (fun i j hij h => by
      obtain ⟨h1, h2⟩ := h
      simp only at h1 h2
      obtain rfl : j = i + 1 := by omega
      intro x hx y hy z hz i1 i2 i3
      have hl := hle i (by omega)
      have e : Finset.Ioo i (i + 1) = ∅ := by
        ext a; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
      simp only [ite_true, e, Finset.sum_empty, add_zero]
      exact ha i x hx y hy z hz (i1.trans_le hl) (i2.trans_le hl) (i3.trans_le hl)) n
  refine ⟨δ', h0', ρ, e2, fun k hk v hv g hg => lead_one fun i => ?_⟩
  have hk' := List.getElem_mem hk
  have hT := (hL _ hk').1
  have hbd : ∀ p ∈ bd, L[k] (v, p) ∈ Cm B L := by
    intro p hp
    have hp' : (v, p) ∈ Sd V := ⟨hv, le_of_eq hp⟩
    refine ⟨(hL _ hk').2 ⟨_, hp', rfl⟩, fun u hu => ?_⟩
    by_cases hu' : u = L[k]
    · rw [hu']; exact (bd_out hT.inj hp').2 ⟨hv, hp⟩
    · intro hx
      have hsymm : Std.Symm fun u u' : V × (ℝ × ℝ) → V × ℝ => Disjoint (u '' Sd V) (u' '' Sd V) :=
        ⟨fun _ _ h => h.symm⟩
      exact Set.disjoint_left.1 (hd.forall hu hk' hu') (image_mono Op_sub hx) ⟨_, hp', rfl⟩
  obtain ⟨η, h0, hη⟩ := ucont isCompact_bd (f := fun p => L[k] (v, p))
    (hT.cont.comp (by fun_prop) fun p hp => ⟨hv, le_of_eq hp⟩) h0'
  have hs := hg.map (sup i)
  by_cases hin : i + 1 ≤ n
  · have hs' := IsMon.near (hma i k hk v hv) h0 (r' := fun x y =>
      sup i (Rm n ρ (L[k] (v, x)) (L[k] (v, y)))) fun x hx y hy hxy => by
        change Multiplicative.ofAdd ((Rm n ρ (L[k] (v, x)) (L[k] (v, y)) : T) i (i + 1)) = _
        rw [Rm_val h0' e2 (hbd x hx) (hbd y hy) (hη x hx y hy hxy), Am_app, ite_eq_right (by omega),
          ite_eq_left ⟨by omega, hin⟩, e1 i (i + 1) ⟨le_rfl, hin⟩, ite_eq_left rfl]
    exact Multiplicative.ofAdd.injective (hs.uniq hs' fun _ _ _ _ => rfl)
  · have h1' : IsMon (fun _ _ => (1 : Multiplicative (ZMod 2))) 1 :=
      ⟨1, 1, ⟨1, one_pos, by simp⟩, ⟨1, one_pos, by simp⟩, by simp⟩
    have hs' := IsMon.near h1' h0 (r' := fun x y =>
      sup i (Rm n ρ (L[k] (v, x)) (L[k] (v, y)))) fun x hx y hy hxy => by
        change Multiplicative.ofAdd ((Rm n ρ (L[k] (v, x)) (L[k] (v, y)) : T) i (i + 1)) = _
        rw [Rm_val h0' e2 (hbd x hx) (hbd y hy) (hη x hx y hy hxy), Am_app, ite_eq_right (by omega),
          ite_eq_right fun h => hin h.2]
        rfl
    rw [ite_eq_right (by omega)]
    exact Multiplicative.ofAdd.injective (hs.uniq hs' fun _ _ _ _ => rfl)

end StickyDual

namespace StickyModel
open Set StickyShrink StickyMonodromy StickyHook StickyTube

variable {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]

/-- the space which contains the core sphere -/
private abbrev VV (V₁ : Type*) := ℝ × (ℝ × V₁)
/-- the ambient space -/
private abbrev EE (V₁ : Type*) := (ℝ × (ℝ × V₁)) × ℝ

/-- the round tube -/
private def T0 (x : VV V₁ × (ℝ × ℝ)) : EE V₁ := ((1 + x.2.1 / 4) • x.1, x.2.2 / 4)

/-- distance to the core of the round tube -/
private def ph (z : EE V₁) : ℝ := max |‖z.1‖ - 1| |z.2|

omit [NormedSpace ℝ V₁] in
private theorem cont_ph : Continuous (ph : EE V₁ → ℝ) := by unfold ph; fun_prop

/-- the coordinate exchange -/
private def sg (F : FS V₁) (z : EE V₁) : EE V₁ :=
  ((z.1.2.1, (z.1.1, z.1.2.2 + (z.2 - F.y z.1.2.2) • F.e)), F.y z.1.2.2)

private theorem sg_sg (F : FS V₁) (z : EE V₁) : sg F (sg F z) = z := by
  obtain ⟨⟨s, t, v⟩, z⟩ := z
  simp only [sg, map_add, map_smul, F.ye, smul_eq_mul, mul_one, Prod.mk.injEq, true_and]
  constructor
  · module
  · ring

private theorem cont_sg (F : FS V₁) : Continuous (sg F) := by unfold sg; fun_prop

/-- the translation part of the second tube -/
private def bb : EE V₁ := ((1, (-1, 0)), 0)

/-- the second tube is the image of the first one under this homeomorphism -/
private def gg (F : FS V₁) : EE V₁ ≃ₜ EE V₁ where
  toFun z := sg F z + bb
  invFun z := sg F (z - bb)
  left_inv z := by simp [sg_sg]
  right_inv z := by simp [sg_sg]
  continuous_toFun := (cont_sg F).add continuous_const
  continuous_invFun := (cont_sg F).comp (by fun_prop)

/-- the product of the two normal discs at a transverse point -/
private def Th (F : FS V₁) (x x' : ℝ × ℝ) : EE V₁ :=
  ((1 + x.1 / 4, (x'.1 / 4, (x'.2 / 4) • F.e)), x.2 / 4)

private theorem cont_Th (F : FS V₁) : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => Th F p.1 p.2 := by
  unfold Th; fun_prop

private theorem p_le {x : ℝ × ℝ} (h : ‖x‖ ≤ 1) : |x.1| ≤ 1 ∧ |x.2| ≤ 1 :=
  ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private theorem max4 (a b : ℝ) : max |a / 4| |b / 4| = ‖(a, b)‖ / 4 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), max_div_div_right (by norm_num)]

private theorem ph_T0 {x : VV V₁ × (ℝ × ℝ)} (hx : x ∈ Sd (VV V₁)) : ph (T0 x) = ‖x.2‖ / 4 := by
  have h := p_le hx.2
  rw [abs_le] at h
  have : ‖(1 + x.2.1 / 4) • x.1‖ = 1 + x.2.1 / 4 := by
    rw [norm_smul, hx.1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1.1])]
  simp only [ph, T0, this, add_sub_cancel_left]
  exact max4 _ _

private theorem ph_Th (F : FS V₁) {x x' : ℝ × ℝ} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    ph (Th F x x') = ‖x‖ / 4 := by
  have h := p_le hx
  have h' := p_le hx'
  rw [abs_le] at h
  have : ‖((1 + x.1 / 4, (x'.1 / 4, (x'.2 / 4) • F.e)) : VV V₁)‖ = 1 + x.1 / 4 := by
    rw [Prod.norm_def, Prod.norm_def, norm_smul, F.ne, mul_one]
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [abs_of_nonneg (by linarith [h.1.1])]
    exact max_eq_left (max_le (by linarith [h'.1, h.1.1]) (by linarith [h'.2, h.1.1]))
  simp only [ph, Th, this, add_sub_cancel_left]
  exact max4 _ _

private theorem gg_Th (F : FS V₁) (x x' : ℝ × ℝ) : gg F (Th F x x') = Th F x' x := by
  change sg F (Th F x x') + bb = _
  simp only [sg, Th, bb, map_smul, F.ye, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring, ?_⟩, by ring⟩
  module

/-- the point of the core sphere at the transverse intersection -/
private def v0 : VV V₁ := (1, (0, 0))

omit [NormedSpace ℝ V₁] in
private theorem norm_v0 : ‖(v0 : VV V₁)‖ = 1 := by simp [v0, Prod.norm_def]

private theorem T0_Th (F : FS V₁) (x : ℝ × ℝ) : T0 ((v0 : VV V₁), x) = Th F x 0 := by
  simp [T0, Th, v0]

private theorem isT_T0 : IsT (T0 : VV V₁ × (ℝ × ℝ) → EE V₁) := by
  refine ⟨Continuous.continuousOn (by unfold T0; fun_prop), ?_⟩
  rintro ⟨v, p, q⟩ ⟨hv, hp⟩ ⟨v', p', q'⟩ ⟨hv', hp'⟩ h
  simp only [T0] at h hv hv'
  have a := abs_le.1 (p_le hp).1
  have a' := abs_le.1 (p_le hp').1
  simp only at a a'
  obtain ⟨h1, h2⟩ : (1 + p / 4) • v = (1 + p' / 4) • v' ∧ q / 4 = q' / 4 := Prod.ext_iff.1 h
  have h3 := congrArg norm h1
  rw [norm_smul, norm_smul, hv, hv', Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h3
  have h4 : p = p' := by linarith
  have h5 : q = q' := by linarith
  subst h4 h5
  exact Prod.ext (smul_right_injective _ (by linarith : (1 + p / 4) ≠ 0) h1) rfl

end StickyModel

namespace StickyCantor
open Set StickyShrink StickyTube

section sum
variable {X : Type*} [MetricSpace X]

private theorem sep {C F G : Set X} (hC : IsCompact C) (ht : IsTotallyDisconnected C)
    (hF : IsClosed F)
    (hG : IsClosed G) (hd : F ∩ G ∩ C = ∅) : ∃ P Q, IsClosed P ∧ IsClosed Q ∧ P ∪ Q = C ∧
      P ∩ Q = ∅ ∧ F ∩ C ⊆ P ∧ G ∩ C ⊆ Q := by
  have hcs : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have htd : TotallyDisconnectedSpace C := totallyDisconnectedSpace_subtype_iff.2 ht
  obtain ⟨D, h1, h2, h3⟩ := exists_clopen_of_closed_subset_open (X := C)
    (Z := Subtype.val ⁻¹' F) (U := (Subtype.val ⁻¹' G)ᶜ) (hF.preimage continuous_subtype_val)
    (hG.preimage continuous_subtype_val).isOpen_compl fun x hx hx' => by
      have : (x : X) ∈ F ∩ G ∩ C := ⟨⟨hx, hx'⟩, x.2⟩
      rw [hd] at this; exact this
  refine ⟨Subtype.val '' D, Subtype.val '' Dᶜ,
    (h1.1.isCompact.image continuous_subtype_val).isClosed,
    (h1.compl.1.isCompact.image continuous_subtype_val).isClosed, ?_, ?_, ?_, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · rw [← image_inter Subtype.val_injective, inter_compl_self, image_empty]
  · rintro x ⟨hx, hx'⟩; exact ⟨⟨x, hx'⟩, h2 hx, rfl⟩
  · rintro x ⟨hx, hx'⟩; exact ⟨⟨x, hx'⟩, fun h => h3 h hx, rfl⟩

private theorem disc_union {C C' : Set X} (hC : IsCompact C) (ht : IsTotallyDisconnected C)
    (hC' : IsCompact C') (ht' : IsTotallyDisconnected C') : IsTotallyDisconnected (C ∪ C') := by
  intro s hs hp x hx y hy
  by_contra hne
  obtain ⟨P, Q, p1, q1, u1, d1, a1, b1⟩ := sep hC ht (isClosed_singleton (x := x))
    (isClosed_singleton (x := y)) (by
      ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨rfl, h⟩, -⟩; exact hne h)
  have hPC : P ⊆ C := u1 ▸ subset_union_left
  have hQC : Q ⊆ C := u1 ▸ subset_union_right
  obtain ⟨P', Q', p2, q2, u2, d2, a2, b2⟩ := sep hC' ht' (F := {x} ∪ P) (G := {y} ∪ Q)
    (isClosed_singleton.union p1) (isClosed_singleton.union q1) (by
      ext z
      simp only [mem_inter_iff, mem_union, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨rfl | h1, rfl | h2⟩, -⟩
      · exact hne rfl
      · have : z ∈ P ∩ Q := ⟨a1 ⟨rfl, hQC h2⟩, h2⟩
        rw [d1] at this; exact this
      · have : z ∈ P ∩ Q := ⟨h1, b1 ⟨rfl, hPC h1⟩⟩
        rw [d1] at this; exact this
      · have : z ∈ P ∩ Q := ⟨h1, h2⟩
        rw [d1] at this; exact this)
  have hP'C : P' ⊆ C' := u2 ▸ subset_union_left
  have hQ'C : Q' ⊆ C' := u2 ▸ subset_union_right
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hp (P ∪ P') (Q ∪ Q') (p1.union p2)
    (q1.union q2) (fun z hz => by
      rcases hs hz with h | h
      · rw [← u1] at h; exact h.imp (fun h => .inl h) fun h => .inl h
      · rw [← u2] at h; exact h.imp (fun h => .inr h) fun h => .inr h)
    ⟨x, hx, (hs hx).imp (fun h => a1 ⟨rfl, h⟩) fun h => a2 ⟨.inl rfl, h⟩⟩
    ⟨y, hy, (hs hy).imp (fun h => b1 ⟨rfl, h⟩) fun h => b2 ⟨.inl rfl, h⟩⟩
  have e1 : z ∉ P ∩ Q := by rw [d1]; exact notMem_empty z
  have e2 : z ∉ P' ∩ Q' := by rw [d2]; exact notMem_empty z
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · exact e1 ⟨hz, hz'⟩
  · exact e2 ⟨a2 ⟨.inr hz, hQ'C hz'⟩, hz'⟩
  · exact e2 ⟨hz, b2 ⟨.inr hz', hP'C hz⟩⟩
  · exact e2 ⟨hz, hz'⟩

/-- the conditions of the characterisation of the Cantor space -/
private structure IsC (C : Set X) : Prop where
  comp : IsCompact C
  ne : C.Nonempty
  perf : ∀ x ∈ C, ∀ ε > 0, ∃ y ∈ C, y ≠ x ∧ dist y x < ε
  disc : IsTotallyDisconnected C

private theorem IsC.union {C C' : Set X} (h : IsC C) (h' : IsC C') : IsC (C ∪ C') where
  comp := h.comp.union h'.comp
  ne := h.ne.mono subset_union_left
  perf := by
    rintro x (hx | hx) ε hε
    · obtain ⟨y, h1, h2⟩ := h.perf x hx ε hε; exact ⟨y, .inl h1, h2⟩
    · obtain ⟨y, h1, h2⟩ := h'.perf x hx ε hε; exact ⟨y, .inr h1, h2⟩
  disc := disc_union h.comp h.disc h'.comp h'.disc

private theorem IsC.homeo {C : Set X} (h : IsC C) : Nonempty (C ≃ₜ (ℕ → Bool)) := by
  have hcs : CompactSpace C := isCompact_iff_compactSpace.1 h.comp
  have htd : TotallyDisconnectedSpace C := totallyDisconnectedSpace_subtype_iff.2 h.disc
  have hne : Nonempty C := h.ne.to_subtype
  have hpf : PerfectSpace C := ⟨fun x _ => by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨y, hy, hne, hd⟩ := h.perf x x.2 ε hε
    exact ⟨⟨y, hy⟩, ⟨hb hd, mem_univ _⟩, fun e => hne (congrArg Subtype.val e)⟩⟩
  exact DescriptiveSetTheory.CantorSpaceCharacterizationWanted.brouwer_cantor_space_characterization

private theorem IsC.image {Y : Type*} [MetricSpace Y] {C : Set X} (h : IsC C) (g : X ≃ₜ Y) :
    IsC (g '' C) where
  comp := h.comp.image g.continuous
  ne := h.ne.image g
  perf := by
    rintro _ ⟨x, hx, rfl⟩ ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (g.continuous.continuousAt (x := x)) ε hε
    obtain ⟨y, h1, h2, h3⟩ := h.perf x hx δ hδ
    exact ⟨g y, ⟨y, h1, rfl⟩, fun e => h2 (g.injective e), hd h3⟩
  disc := by
    intro s hs hp x hx y hy
    have h1 : (g.symm '' s).Subsingleton := h.disc _ (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hs hz
      simpa using hw) (hp.image _ g.symm.continuous.continuousOn)
    exact g.symm.injective (h1 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

end sum

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace E]

/-- the union of the tubes in a list -/
private def Un (L : List (V × (ℝ × ℝ) → E)) : Set E := ⋃ u ∈ L, u '' Sd V

omit [NormedSpace ℝ V] [MetricSpace E] in
private theorem mem_Un {L : List (V × (ℝ × ℝ) → E)} {x : E} : x ∈ Un L ↔ ∃ u ∈ L, x ∈ u '' Sd V :=
  by
  simp [Un]

omit [NormedSpace ℝ V] in
private theorem compact_Un (hK : IsCompact (Sd V)) {L : List (V × (ℝ × ℝ) → E)}
    (hL : ∀ u ∈ L, IsT u) :
    IsCompact (Un L) := by
  classical
  have : Un L = ⋃ u ∈ L.toFinset, u '' Sd V := by simp [Un]
  rw [this]
  exact L.toFinset.isCompact_biUnion fun u hu =>
    hK.image_of_continuousOn (hL u (List.mem_toFinset.1 hu)).cont

private theorem cantor (F : FS V) (hK : IsCompact (Sd V)) (hne : (Sd V).Nonempty)
    (hsm : ∀ {t : V × (ℝ × ℝ) → E}, IsT t → ∀ {ε : ℝ}, 0 < ε → ∃ L, Rf F t L ∧ 2 ≤ L.length ∧
      ∀ u ∈ L, ∀ x ∈ Sd V, ∀ y ∈ Sd V, dist (u x) (u y) ≤ ε) {t : V × (ℝ × ℝ) → E} (ht : IsT t) :
    ∃ L : ℕ → List (V × (ℝ × ℝ) → E), (∀ k, Rf F t (L k)) ∧ (∀ k, Un (L (k + 1)) ⊆ Un (L k)) ∧
      IsC (⋂ k, Un (L k)) := by
  classical
  have ex : ∀ (k : ℕ) (u : V × (ℝ × ℝ) → E), ∃ L, IsT u → Rf F u L ∧ 2 ≤ L.length ∧
      ∀ u' ∈ L, ∀ x ∈ Sd V, ∀ y ∈ Sd V, dist (u' x) (u' y) ≤ 1 / ((k : ℝ) + 1) := by
    intro k u
    by_cases hu : IsT u
    · obtain ⟨L, h⟩ := hsm hu (ε := 1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨L, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hu⟩
  choose φ hφ using ex
  let L : ℕ → List (V × (ℝ × ℝ) → E) := fun n => Nat.rec [t] (fun k l => l.flatMap (φ k)) n
  have L0 : L 0 = [t] := rfl
  have LS : ∀ k, L (k + 1) = (L k).flatMap (φ k) := fun _ => rfl
  have hR : ∀ k, Rf F t (L k) := by
    intro k
    induction k with
    | zero => exact .one t
    | succ k ih => rw [LS]; exact ih.bind _ fun u hu => (hφ k u (ih.tube ht u hu)).1
  have hT : ∀ k, ∀ u ∈ L k, IsT u := fun k => (hR k).tube ht
  have sub : ∀ k, ∀ u ∈ L k, ∀ u' ∈ φ k u, u' '' Sd V ⊆ u '' Sd V := by
    intro k u hu u' hu'
    obtain ⟨j, hj, rfl⟩ := (hφ k u (hT k u hu)).1.fac u' hu'
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hj.maps x hx, rfl⟩
  have anti : ∀ k, Un (L (k + 1)) ⊆ Un (L k) := by
    intro k x hx
    obtain ⟨u', hu', hx⟩ := mem_Un.1 hx
    rw [LS, List.mem_flatMap] at hu'
    obtain ⟨u, hu, hu'⟩ := hu'
    exact mem_Un.2 ⟨u, hu, sub k u hu u' hu' hx⟩
  have anti' : ∀ i j, i ≤ j → Un (L j) ⊆ Un (L i) := fun i j h =>
    antitone_nat_of_succ_le (f := fun k => Un (L k)) anti h
  have cU : ∀ k, IsCompact (Un (L k)) := fun k => compact_Un hK (hT k)
  -- each tube meets the intersection
  have meet : ∀ k, ∀ u ∈ L k, ∃ x ∈ ⋂ k, Un (L k), x ∈ u '' Sd V := by
    intro k u hu
    have hsub : ∀ j, ∃ u' ∈ L (k + j), u' '' Sd V ⊆ u '' Sd V := by
      intro j
      induction j with
      | zero => exact ⟨u, hu, subset_rfl⟩
      | succ j ih =>
        obtain ⟨u', h1, h2⟩ := ih
        have h3 := (hφ (k + j) u' (hT _ u' h1)).2.1
        have h4 : (φ (k + j) u')[0] ∈ φ (k + j) u' := List.getElem_mem _
        refine ⟨_, ?_, (sub _ u' h1 _ h4).trans h2⟩
        rw [← add_assoc, LS, List.mem_flatMap]
        exact ⟨u', h1, h4⟩
    have hcu : IsCompact (u '' Sd V) := hK.image_of_continuousOn (hT k u hu).cont
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun j => Un (L (k + j)) ∩ u '' Sd V)
      (fun j => inter_subset_inter_left _ (anti (k + j)))
      (fun j => by
        obtain ⟨u', h1, h2⟩ := hsub j
        obtain ⟨p, hp⟩ := hne
        exact ⟨u' p, mem_Un.2 ⟨u', h1, p, hp, rfl⟩, h2 ⟨p, hp, rfl⟩⟩)
      ((cU _).inter hcu) (fun j => ((cU _).inter hcu).isClosed)
    rw [mem_iInter] at hx
    exact ⟨x, mem_iInter.2 fun j => anti' _ _ (Nat.le_add_left j k) (hx j).1, (hx 0).2⟩
  have hdiam : ∀ k, ∀ u ∈ L (k + 1), ∀ x ∈ u '' Sd V, ∀ y ∈ u '' Sd V,
      dist x y ≤ 1 / ((k : ℝ) + 1) := by
    rintro k u hu _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LS, List.mem_flatMap] at hu
    obtain ⟨u', hu', hu⟩ := hu
    exact (hφ k u' (hT k u' hu')).2.2 u hu x hx y hy
  refine ⟨L, hR, anti, ?_, ?_, ?_, ?_⟩
  · exact (cU 0).of_isClosed_subset (isClosed_iInter fun k => (cU k).isClosed) (iInter_subset _ 0)
  · obtain ⟨x, hx, -⟩ := meet 0 t (by simp [L0])
    exact ⟨x, hx⟩
  · intro x hx ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨u, hu, hxu⟩ := mem_Un.1 (mem_iInter.1 hx (k + 1))
    have hu2 := hφ (k + 1) u (hT (k + 1) u hu)
    have hdis := hu2.1.disj (hT (k + 1) u hu)
    have h01 := List.pairwise_iff_getElem.1 hdis 0 1 (by omega) (by omega) (by omega)
    have pick : ∃ u' ∈ φ (k + 1) u, x ∉ u' '' Sd V := by
      by_cases h : x ∈ (φ (k + 1) u)[0] '' Sd V
      · exact ⟨_, List.getElem_mem _, Set.disjoint_left.1 h01 h⟩
      · exact ⟨_, List.getElem_mem _, h⟩
    obtain ⟨u', hu', hx'⟩ := pick
    obtain ⟨y, hy, hyu⟩ := meet (k + 1 + 1) u' (by
      rw [LS (k + 1), List.mem_flatMap]; exact ⟨u, hu, hu'⟩)
    refine ⟨y, hy, fun e => hx' (e ▸ hyu), ?_⟩
    exact (hdiam k u hu y (sub _ u hu u' hu' hyu) x hxu).trans_lt hk
  · intro s hs hp x hx y hy
    have key : ∀ k : ℕ, dist x y ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hsU : s ⊆ Un (L (k + 1)) := fun z hz => mem_iInter.1 (hs hz) (k + 1)
      obtain ⟨u, hu, hxu⟩ := mem_Un.1 (hsU hx)
      have cl : ∀ u ∈ L (k + 1), IsClosed (u '' Sd V) := fun u hu =>
        (hK.image_of_continuousOn (hT (k + 1) u hu).cont).isClosed
      by_cases hyu : y ∈ u '' Sd V
      · exact hdiam k u hu x hxu y hyu
      exfalso
      obtain ⟨u₂, hu₂, hyu₂⟩ := mem_Un.1 (hsU hy)
      set Z := ⋃ u' ∈ (L (k + 1)).toFinset.erase u, u' '' Sd V with hZ
      have cZ : IsClosed Z := isClosed_biUnion_finset fun u' hu' =>
        cl u' (List.mem_toFinset.1 (Finset.mem_of_mem_erase hu'))
      obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hp (u '' Sd V) Z (cl u hu) cZ
        (fun z hz => by
          obtain ⟨u', hu', hzu⟩ := mem_Un.1 (hsU hz)
          by_cases e : u' = u
          · left; rwa [e] at hzu
          · right
            exact mem_biUnion
              (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, List.mem_toFinset.2 hu'⟩)) hzu)
        ⟨x, hx, hxu⟩ ⟨y, hy, mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2
          ⟨fun e => hyu (e ▸ hyu₂), List.mem_toFinset.2 hu₂⟩)) hyu₂⟩
      simp only [hZ, mem_iUnion] at hz'
      obtain ⟨u', hu', hz'⟩ := hz'
      rw [Finset.mem_erase, List.mem_toFinset] at hu'
      have hsymm : Std.Symm fun u u' : V × (ℝ × ℝ) → E => Disjoint (u '' Sd V) (u' '' Sd V) :=
        ⟨fun _ _ h => h.symm⟩
      exact Set.disjoint_left.1 (((hR (k + 1)).disj ht).forall hu'.2 hu hu'.1) hz' hz
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    exact absurd (key k) (not_le.2 hk)

end StickyCantor

namespace StickyLinking
open Set StickyShrink StickyCochain StickyMonodromy StickyUnitriangular StickyFill StickyTube
  StickyBoundary StickySmall StickyDual

/-! ### windows -/

private theorem Rm_win {α : Type*} [MetricSpace α] {n M s : ℕ} (hs : M + s ≤ n) {X : Set α} {δ : ℝ}
    (hδ : 0 < δ) {ρ ρ' : ℕ → ℕ → α → α → ZMod 2} (h : ∀ i j, i < j → j ≤ n → Cond X δ ρ i j)
    (h' : ∀ i j, i < j → j ≤ M → Cond X δ ρ' i j)
    (e : ∀ i j, i < j → j ≤ M → ρ (i + s) (j + s) = ρ' i j) {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (hd : dist x y < δ) : Units.map (win s M) (Rm n ρ x y) = Rm M ρ' x y := by
  refine Units.ext ?_
  rw [Units.coe_map, Rm_val hδ h hx hy hd, Rm_val hδ h' hx hy hd]
  ext i j
  change win s M _ i j = _
  rw [win_app, Am_app, Am_app]
  by_cases hj : j ≤ M
  · rw [ite_eq_left hj]
    by_cases hij : i = j
    · rw [ite_eq_left (by omega), ite_eq_left hij]
    rw [ite_eq_right (by omega), ite_eq_right hij]
    by_cases hl : i < j
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨hl, hj⟩, e i j hl hj]
    · rw [ite_eq_right fun h => hl (by omega), ite_eq_right fun h => hl h.1]
  · rw [ite_eq_right hj, ite_eq_right fun h : i < j ∧ j ≤ M => hj h.2]

private theorem cond_sub {α : Type*} [MetricSpace α] {X Y : Set α} {δ δ' : ℝ}
    {r : ℕ → ℕ → α → α → ZMod 2} {i j : ℕ} (h : Cond X δ r i j) (hX : Y ⊆ X) (hd : δ' ≤ δ) :
    Cond Y δ' r i j := fun x hx y hy z hz i1 i2 i3 =>
  h x (hX hx) y (hX hy) z (hX hz) (i1.trans_le hd) (i2.trans_le hd) (i3.trans_le hd)

/-- gluing two matrix cocycles along the diagonal -/
private theorem join {α : Type*} [MetricSpace α] {X : Set α} (hX : H2z X) {δ : ℝ} (hδ : 0 < δ)
    {M : ℕ}
    {ρ₁ ρ₂ : ℕ → ℕ → α → α → ZMod 2} (h₁ : ∀ i j, i < j → j ≤ M → Cond X δ ρ₁ i j)
    (h₂ : ∀ i j, i < j → j ≤ M → Cond X δ ρ₂ i j) :
    ∃ δ' > 0, ∃ R : α → α → U, ZG X δ' R ∧ ∀ x ∈ X, ∀ y ∈ X, dist x y < δ' →
      Units.map (win 0 M) (R x y) = Rm M ρ₁ x y ∧ Units.map (win M M) (R x y) = Rm M ρ₂ x y := by
  obtain ⟨δ₀, h0, ρ, e, h⟩ := fill hX (S := {q | q.2 ≤ M ∨ M ≤ q.1 ∧ q.2 ≤ M + M})
    (fun i j a b h h1 h2 h3 => by simp only [mem_ofPred_eq] at h ⊢; omega) hδ
    (r := fun i j => if j ≤ M then ρ₁ i j else ρ₂ (i - M) (j - M)) (fun i j hij h => by
      simp only [mem_ofPred_eq] at h
      by_cases hj : j ≤ M
      · exact (h₁ i j hij hj).congr (fun a b _ _ hb => ite_eq_left (hb.trans hj)) hij
      obtain ⟨hi, hj2⟩ := h.resolve_left hj
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hij.le)
      intro x hx y hy z hz i1 i2 i3
      have := h₂ a b (by omega) (by omega) x hx y hy z hz i1 i2 i3
      simp only [hj, ite_false, Nat.add_sub_cancel]
      rw [this, ← Finset.map_add_right_Ioo, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ioo] at hk
      rw [addRightEmbedding_apply, ite_eq_right (by omega), Nat.add_sub_cancel]) (M + M)
  refine ⟨min δ₀ δ, lt_min h0 hδ, Rm (M + M) ρ, Rm_ZG (lt_min h0 hδ) fun i j h1 h2 =>
    (h i j h1 h2).mono (min_le_left _ _), fun x hx y hy hd => ⟨?_, ?_⟩⟩
  · refine Rm_win (by omega) (lt_min h0 hδ) (fun i j h1 h2 => (h i j h1 h2).mono (min_le_left _ _))
      (fun i j h1 h2 => (h₁ i j h1 h2).mono (min_le_right _ _)) (fun i j h1 h2 => ?_) hx hy hd
    rw [e _ _ (.inl (by simpa using h2)), ite_eq_left (by simpa using h2)]; rfl
  · refine Rm_win le_rfl (lt_min h0 hδ) (fun i j h1 h2 => (h i j h1 h2).mono (min_le_left _ _))
      (fun i j h1 h2 => (h₂ i j h1 h2).mono (min_le_right _ _)) (fun i j h1 h2 => ?_) hx hy hd
    rw [e _ _ (.inr ⟨by simp, by simpa using h2⟩), ite_eq_right (by omega), Nat.add_sub_cancel,
      Nat.add_sub_cancel]

/-- the monodromy of a window -/
private theorem IsMon.window {α : Type*} [MetricSpace α] {X : Set α} {δ : ℝ} (hδ : 0 < δ)
    {R R' : α → α → U}
    {s M : ℕ} (h : ∀ x ∈ X, ∀ y ∈ X, dist x y < δ → Units.map (win s M) (R x y) = R' x y)
    {f : ℝ × ℝ → α} (hc : ContinuousOn f bd) (hm : ∀ p ∈ bd, f p ∈ X) {g : U}
    (hg : IsMon (fun x y => R (f x) (f y)) g) :
    IsMon (fun x y => R' (f x) (f y)) (Units.map (win s M) g) := by
  obtain ⟨η, h0, hη⟩ := ucont isCompact_bd hc hδ
  exact IsMon.near (hg.map (Units.map (win s M))) h0 fun x hx y hy hd =>
    (h _ (hm x hx) _ (hm y hy) (hη x hx y hy hd)).symm

/-- two families of tubes which are dual to the coordinate circles of a torus cannot be disjoint -/
private theorem link {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FS V} {a : V} (ha : ‖a‖ = 1) (hya : F.y a = 0) (hS : IsPathConnected {v : V | ‖v‖ = 1})
    (h1 : H1z {v : V | ‖v‖ = 1}) {B : Set (V × ℝ)} (hB : IsCompact B) (h2 : H2z B)
    {t t' : V × (ℝ × ℝ) → V × ℝ} (ht : IsT t) (ht' : IsT t') (hb : t '' Sd V ⊆ B)
    (hb' : t' '' Sd V ⊆ B) {L L' : List (V × (ℝ × ℝ) → V × ℝ)} (hL : Rf F t L) (hL' : Rf F t' L')
    (hd : ∀ u ∈ L, ∀ u' ∈ L', Disjoint (u '' Sd V) (u' '' Sd V)) (hl : L'.length = L.length)
    {f : (ℝ × ℝ) × (ℝ × ℝ) → V × ℝ} (hf : Continuous f)
    (f1 : ∀ x x', ‖x‖ = 1 → ‖x'‖ ≤ 1 → f (x, x') ∈ Cm B L)
    (f2 : ∀ x x', ‖x‖ ≤ 1 → ‖x'‖ = 1 → f (x, x') ∈ Cm B L')
    {Φ Φ' : ℝ × (ℝ × ℝ) → V × ℝ} (c1 : Continuous Φ) (c2 : Continuous Φ')
    (e0 : ∀ y, Φ (0, y) = t (a, y)) (e1 : ∀ y, Φ (1, y) = f (y, P))
    (e0' : ∀ y, Φ' (0, y) = t' (a, y)) (e1' : ∀ y, Φ' (1, y) = f (P, y))
    (m1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖y‖ = 1 → Φ (s, y) ∈ Cm B L)
    (m2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖y‖ = 1 → Φ' (s, y) ∈ Cm B L') : False := by
  have sub : ∀ {t : V × (ℝ × ℝ) → V × ℝ} {L}, Rf F t L → t '' Sd V ⊆ B →
      ∀ u ∈ L, u '' Sd V ⊆ B := by
    intro t L h hB u hu
    obtain ⟨j, hj, rfl⟩ := h.fac u hu
    rintro _ ⟨x, hx, rfl⟩
    exact hB ⟨_, hj.maps x hx, rfl⟩
  have T1 : ∀ u ∈ L, IsT u ∧ u '' Sd V ⊆ B := fun u hu => ⟨hL.tube ht u hu, sub hL hb u hu⟩
  have T2 : ∀ u ∈ L', IsT u ∧ u '' Sd V ⊆ B := fun u hu => ⟨hL'.tube ht' u hu, sub hL' hb' u hu⟩
  obtain ⟨δ₁, d1, ρ₁, k1, n1⟩ := cocycle hB h2 h1 L T1 (hL.disj ht) 0
  obtain ⟨δ₂, d2, ρ₂, k2, n2⟩ := cocycle hB h2 h1 L' T2 (hL'.disj ht') 0
  have hM := hL.ne_nil
  simp only [zero_add] at k1 n1 k2 n2
  have mer2 : Mer (Rm L'.length ρ₂) t' 0 (0 + L'.length) := hL'.mer ha hya hS d2 (Rm_ZG d2 k2) ht'
    (fun x hx h => ⟨hb' ⟨x, hx, rfl⟩, h⟩) 0 (fun k hk => by simpa using n2 k hk)
  rw [hl] at k2 mer2
  set M := L.length with hMd
  have mer1 : Mer (Rm M ρ₁) t 0 (0 + M) := hL.mer ha hya hS d1 (Rm_ZG d1 k1) ht
    (fun x hx h => ⟨hb ⟨x, hx, rfl⟩, h⟩) 0 (fun k hk => by simpa using n1 k hk)
  rw [zero_add] at mer1 mer2
  have hX : H2z (Cm B (L ++ L')) := h2_Cm hB h2 h1 _ (fun u hu => by
    rcases List.mem_append.1 hu with h | h
    · exact T1 u h
    · exact T2 u h) (List.pairwise_append.2 ⟨hL.disj ht, hL'.disj ht', hd⟩)
  have X1 : Cm B (L ++ L') ⊆ Cm B L := fun x hx => ⟨hx.1, fun u hu => hx.2 u (by simp [hu])⟩
  have X2 : Cm B (L ++ L') ⊆ Cm B L' := fun x hx => ⟨hx.1, fun u hu => hx.2 u (by simp [hu])⟩
  have X3 : ∀ x, x ∈ Cm B L → x ∈ Cm B L' → x ∈ Cm B (L ++ L') := fun x h h' =>
    ⟨h.1, fun u hu => by
      rcases List.mem_append.1 hu with hu | hu
      · exact h.2 u hu
      · exact h'.2 u hu⟩
  obtain ⟨δ, hδ, R, hR, hw⟩ := join hX (lt_min d1 d2) (M := M) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
    (fun i j h h' => cond_sub (k1 i j h h') X1 (min_le_left _ _))
    (fun i j h h' => cond_sub (k2 i j h h') X2 (min_le_right _ _))
  have hP : ‖P‖ = 1 := P_bd
  have b1 : ∀ p ∈ bd, f (p, P) ∈ Cm B (L ++ L') := fun p hp =>
    X3 _ (f1 _ _ hp hP.le) (f2 _ _ (le_of_eq hp) hP)
  have b2 : ∀ p ∈ bd, f (P, p) ∈ Cm B (L ++ L') := fun p hp =>
    X3 _ (f1 _ _ hP (le_of_eq hp)) (f2 _ _ hP.le hp)
  have q1 : Continuous fun p : ℝ × ℝ => f (p, P) := by fun_prop
  have q2 : Continuous fun p : ℝ × ℝ => f (P, p) := by fun_prop
  obtain ⟨g, hg⟩ := IsMon.exist hδ hR q1.continuousOn b1
  obtain ⟨g', hg'⟩ := IsMon.exist hδ hR q2.continuousOn b2
  have w1 := fun x hx y hy hd => (hw x hx y hy hd).1
  have w2 := fun x hx y hy hd => (hw x hx y hy hd).2
  have lead : ∀ {r : V × ℝ → V × ℝ → U} {N : List (V × (ℝ × ℝ) → V × ℝ)} {η : ℝ}
      {τ : V × (ℝ × ℝ) → V × ℝ}
      {Ψ : ℝ × (ℝ × ℝ) → V × ℝ} {φ : ℝ × ℝ → V × ℝ} {γ : U}, 0 < η → ZG (Cm B N) η r →
      Mer r τ 0 M → Continuous Ψ → (∀ y, Ψ (0, y) = τ (a, y)) → (∀ y, Ψ (1, y) = φ y) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖y‖ = 1 → Ψ (s, y) ∈ Cm B N) →
      IsMon (fun x y => r (φ x) (φ y)) γ → Lead 0 M γ := by
    intro r N η τ Ψ φ γ hη hr hm hc e0 e1 hmem hγ
    obtain ⟨γ', hγ'⟩ := IsMon.exist hη hr (f := fun y => Ψ (0, y))
      (Continuous.continuousOn (by fun_prop)) fun y hy => hmem 0 (by simp) y hy
    obtain ⟨w, rfl⟩ := IsMon.hty hη hr hc.continuousOn hmem hγ' (g' := γ)
      (by simpa only [e1] using hγ)
    exact (hm a ha γ' (by simpa only [e0] using hγ')).conj w
  refine corner hM (u := g) (v := g') ?_ ?_ ?_ ?_
    (IsMon.torus hδ hR hf.continuousOn (fun y hy => X3 _ (f1 _ _ hy.1 (le_of_eq hy.2))
      (f2 _ _ (le_of_eq hy.1) hy.2)) hg hg')
  · exact lead d1 (Rm_ZG d1 k1) mer1 c1 e0 e1 m1 (IsMon.window hδ w1 q1.continuousOn b1 hg)
  · exact IsMon.disc d2 (Rm_ZG d2 k2) q1.continuousOn (fun y hy => f2 _ _ hy hP)
      (IsMon.window hδ w2 q1.continuousOn b1 hg)
  · exact IsMon.disc d1 (Rm_ZG d1 k1) q2.continuousOn (fun y hy => f1 _ _ hP hy)
      (IsMon.window hδ w1 q2.continuousOn b2 hg')
  · exact lead d2 (Rm_ZG d2 k2) mer2 c2 e0' e1' m2 (IsMon.window hδ w2 q2.continuousOn b2 hg')

end StickyLinking

namespace StickyLinking
open Set StickyShrink StickyCochain StickyMonodromy StickyTube StickyBoundary StickySmall
  StickyModel

variable {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]

private theorem sph_eq {V : Type*} [NormedAddCommGroup V] : {v : V | ‖v‖ = 1} = Metric.sphere 0 1 :=
  by
  ext; simp

private theorem rk [Nontrivial V₁] : 1 < Module.rank ℝ (ℝ × V₁) := by
  have h := Module.finrank_pos (R := ℝ) (M := V₁)
  have := Module.lt_rank_of_lt_finrank (R := ℝ) (M := ℝ × V₁) (n := 1) (by
    rw [Module.finrank_prod, Module.finrank_self]; omega)
  simpa using this

private theorem rk' [Nontrivial V₁] : 1 < Module.rank ℝ (VV V₁) := by
  have := Module.lt_rank_of_lt_finrank (R := ℝ) (M := VV V₁) (n := 1) (by
    have h := Module.finrank_pos (R := ℝ) (M := V₁)
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega)
  simpa using this

private theorem pc_S [Nontrivial V₁] : IsPathConnected {v : VV V₁ | ‖v‖ = 1} := by
  rw [sph_eq]; exact isPathConnected_sphere rk' 0 zero_le_one

/-- the sphere has no first cohomology -/
private theorem h1_S [Nontrivial V₁] : H1z {v : VV V₁ | ‖v‖ = 1} := by
  set l : VV V₁ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × V₁)
  have cA : IsCompact {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ l x} :=
    isCompact_S.inter_right (isClosed_le continuous_const l.continuous)
  have cB : IsCompact {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ (-l) x} :=
    isCompact_S.inter_right (isClosed_le continuous_const (-l).continuous)
  have n1 : ‖((1, 0) : VV V₁)‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((-1, 0) : VV V₁)‖ = 1 := by simp [Prod.norm_def]
  have hA : Contr {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ l x} := contr_half l n1 (by simp [l])
  have hB : Contr {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ (-l) x} := contr_half (-l) n2 (by simp [l])
  have hI : IsPreconnected ({x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ l x} ∩
      {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ (-l) x}) := by
    have e : {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ l x} ∩ {x : VV V₁ | ‖x‖ = 1 ∧ 0 ≤ (-l) x} =
        (fun w : ℝ × V₁ => ((0 : ℝ), w)) '' Metric.sphere 0 1 := by
      ext ⟨s, w⟩
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        have h0 : s = 0 := le_antisymm (by simpa [l] using h3) (by simpa [l] using h2)
        subst h0
        exact ⟨w, by simpa [Prod.norm_def] using h1, rfl⟩
      · rintro ⟨w', h, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have : ‖((0 : ℝ), w')‖ = 1 := by
          rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]; simpa using h
        exact ⟨⟨this, by simp [l]⟩, this, by simp [l]⟩
    rw [e]
    exact (isPreconnected_sphere rk 0 1).image _ (Continuous.continuousOn (by fun_prop))
  have := mvH1a cA cB (hA.h1z cA) (hB.h1z cB) hI
  convert this using 1
  ext x
  constructor
  · intro h
    rcases le_total 0 (l x) with h' | h'
    · exact .inl ⟨h, h'⟩
    · exact .inr ⟨h, by simpa using h'⟩
  · rintro (h | h) <;> exact h.1

end StickyLinking

namespace StickyLinking
open Set StickyShrink StickyCochain StickyMonodromy StickyTube StickyBoundary StickySmall
  StickyModel StickyDual StickyCantor

variable {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]

/-- the thin round tube -/
private def T1 (x : VV V₁ × (ℝ × ℝ)) : EE V₁ := T0 (th (1 / 2) x)

omit [FiniteDimensional ℝ V₁] in
private theorem isT_T1 : IsT (T1 : VV V₁ × (ℝ × ℝ) → EE V₁) :=
  isT_T0.comp (isJ_th (by norm_num) (by norm_num))

/-- small motions do not separate the refined tubes -/
private theorem meets [Nontrivial V₁] (F : FS V₁) : ∃ ε > 0, ∀ h : EE V₁ → EE V₁, Continuous h →
    Function.Injective h → (∀ x, dist (h x) x < ε) → ∀ L, Rf F.prod.prod T1 L →
    ∃ u ∈ L, ∃ u' ∈ L, ¬ Disjoint (u '' Sd (VV V₁)) ((fun x => h (gg F (u' x))) '' Sd (VV V₁)) := by
  have cD : IsCompact ({p : ℝ × ℝ | ‖p‖ ≤ 1} ×ˢ {p : ℝ × ℝ | ‖p‖ ≤ 1}) :=
    isCompact_disc.prod isCompact_disc
  have cT : IsCompact (T0 '' Sd (VV V₁)) := isCompact_Sd.image_of_continuousOn isT_T0.cont
  have cK := (cT.union (cT.image (gg F).continuous)).union (cD.image (cont_Th F))
  obtain ⟨R₀, hR₀⟩ := cK.isBounded.subset_closedBall 0
  set B : Set (EE V₁) := Metric.closedBall 0 (R₀ + 1) with hB
  have cB : IsCompact B := by
    have hps : ProperSpace (EE V₁) := FiniteDimensional.proper ℝ _
    exact isCompact_closedBall _ _
  have near : ∀ x y, x ∈ Metric.closedBall (0 : EE V₁) R₀ → dist y x ≤ 1 → y ∈ B := by
    intro x y hx hy
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle y x 0]
  have B0 : ∀ x, x ∈ Metric.closedBall (0 : EE V₁) R₀ → x ∈ B := fun x hx => near x x hx (by simp)
  have hT0 : ∀ x ∈ Sd (VV V₁), T0 x ∈ Metric.closedBall (0 : EE V₁) R₀ := fun x hx =>
    hR₀ (.inl (.inl ⟨x, hx, rfl⟩))
  have hgT : ∀ x ∈ Sd (VV V₁), gg F (T0 x) ∈ Metric.closedBall (0 : EE V₁) R₀ := fun x hx =>
    hR₀ (.inl (.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩))
  have hTh : ∀ x x', ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 → Th F x x' ∈ Metric.closedBall (0 : EE V₁) R₀ :=
    fun x x' hx hx' => hR₀ (.inr ⟨(x, x'), ⟨hx, hx'⟩, rfl⟩)
  have h2 : H2z B := by
    refine (contr_convex (convex_closedBall _ _) (p := 0) ?_).h2z cB
    have := hT0 (v0, 0) ⟨norm_v0, by simp⟩
    rw [Metric.mem_closedBall] at this ⊢
    rw [dist_self]; linarith [dist_nonneg.trans this]
  have cφ : Continuous fun z => ph ((gg F).symm z) := cont_ph.comp (gg F).symm.continuous
  obtain ⟨η, h0, hη⟩ := ucont cB cφ.continuousOn (show (0 : ℝ) < 1 / 32 by norm_num)
  have sTh : ∀ x x', (gg F).symm (Th F x x') = Th F x' x := fun x x' => by
    rw [← gg_Th F x' x, Homeomorph.symm_apply_apply]
  refine ⟨min 1 η, lt_min one_pos h0, fun h hc hi hd L hL => ?_⟩
  by_contra! hcon
  have hd1 : ∀ x, dist (h x) x ≤ 1 := fun x => ((hd x).trans_le (min_le_left _ _)).le
  have small : ∀ u ∈ L, ∀ x ∈ Sd (VV V₁), ∃ y ∈ Sd (VV V₁), u x = T0 y ∧ ph (T0 y) ≤ 1 / 8 := by
    intro u hu x hx
    obtain ⟨j, hj, rfl⟩ := hL.fac u hu
    have hy := (isJ_th (V := VV V₁) (s := 1 / 2) (by norm_num) (by norm_num)).maps _ (hj.maps x hx)
    refine ⟨_, hy, rfl, ?_⟩
    rw [ph_T0 hy]
    have h3 := (hj.maps x hx).2
    simp only [th, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have o1 : ∀ z ∈ B, 1 / 8 < ph z → z ∈ Cm B L := by
    refine fun z hz h3 => ⟨hz, fun u hu => ?_⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e, h4⟩ := small u hu x (Op_sub hx)
    rw [e] at h3; linarith
  have o2 : ∀ z ∈ B, 1 / 8 + 1 / 32 < ph ((gg F).symm z) →
      z ∈ Cm B (L.map fun u x => h (gg F (u x))) := by
    refine fun z hz h3 => ⟨hz, fun u hu => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e, h4⟩ := small w hw x (Op_sub hx)
    simp only [e] at h3 hz
    have h5 := hη _ hz _ (B0 _ (hgT y hy)) ((hd _).trans_le (min_le_right _ _))
    rw [Homeomorph.symm_apply_apply, Real.dist_eq] at h5
    linarith [(abs_lt.1 h5).2]
  have r1 : Rf F.prod.prod T0 L := .thin _ (1 / 2) L (by norm_num) (by norm_num) hL
  have hPs : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • P‖ ≤ 1 := fun s hs => by
    rw [norm_smul, show ‖P‖ = 1 from P_bd, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_one]
    exact hs.2
  have cTh := cont_Th F
  refine link (F := F.prod.prod) (a := v0) (t := T0) (t' := fun x => h (gg F (T0 x))) (L := L)
    (f := fun p => Th F p.1 p.2) (Φ := fun x => Th F x.2 (x.1 • P))
    (Φ' := fun x => (1 - x.1) • h (Th F (x.1 • P) x.2) + x.1 • Th F (x.1 • P) x.2)
    norm_v0 (by simp [v0, FS.prod]) pc_S h1_S cB h2 isT_T0 ?_ ?_ ?_ r1 (r1.map fun x => h (gg F x))
    ?_ (by simp) cTh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hc.comp_continuousOn ((gg F).continuous.comp_continuousOn isT_T0.cont),
      fun x hx y hy e => isT_T0.inj hx hy ((gg F).injective (hi e))⟩
  · rintro _ ⟨x, hx, rfl⟩; exact B0 _ (hT0 x hx)
  · rintro _ ⟨x, hx, rfl⟩; exact near _ _ (hgT x hx) (hd1 _)
  · intro u hu u' hu'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu'
    exact hcon u hu w hw
  · intro x x' hx hx'
    refine o1 _ (B0 _ (hTh _ _ hx.le hx')) ?_
    rw [ph_Th F hx.le hx', hx]; norm_num
  · intro x x' hx hx'
    refine o2 _ (B0 _ (hTh _ _ hx hx'.le)) ?_
    rw [sTh, ph_Th F hx'.le hx, hx']; norm_num
  · exact cTh.comp (by fun_prop : Continuous fun x : ℝ × (ℝ × ℝ) => (x.2, x.1 • P))
  · have c3 : Continuous fun x : ℝ × (ℝ × ℝ) => Th F (x.1 • P) x.2 :=
      cTh.comp (by fun_prop : Continuous fun x : ℝ × (ℝ × ℝ) => (x.1 • P, x.2))
    have c4 := hc.comp c3
    exact ((continuous_const.sub continuous_fst).smul c4).add (continuous_fst.smul c3)
  · intro y; simp only [zero_smul]; rw [T0_Th F]
  · intro y; simp only [one_smul]
  · intro y
    simp only [zero_smul, sub_zero, one_smul, add_zero]
    rw [T0_Th F, gg_Th]
  · intro y; simp only [one_smul, sub_self, zero_smul, zero_add]
  · intro s hs y hy
    refine o1 _ (B0 _ (hTh _ _ hy.le (hPs s hs))) ?_
    rw [ph_Th F hy.le (hPs s hs), hy]; norm_num
  · intro s hs y hy
    have hz := hTh _ _ (hPs s hs) hy.le
    have e : dist ((1 - s) • h (Th F (s • P) y) + s • Th F (s • P) y) (Th F (s • P) y) <
        min 1 η := by
      have e1 : (1 - s) • h (Th F (s • P) y) + s • Th F (s • P) y - Th F (s • P) y =
          (1 - s) • (h (Th F (s • P) y) - Th F (s • P) y) := by module
      rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), ← dist_eq_norm]
      refine lt_of_le_of_lt ?_ (hd (Th F (s • P) y))
      exact mul_le_of_le_one_left dist_nonneg (by linarith [hs.1])
    have hz' := near _ _ hz (e.trans_le (min_le_left _ _)).le
    refine o2 _ hz' ?_
    have h5 := hη _ hz' _ (B0 _ hz) (e.trans_le (min_le_right _ _))
    rw [sTh, ph_Th F hy.le (hPs s hs), hy, Real.dist_eq] at h5
    linarith [(abs_lt.1 h5).1]

/-- a sticky Cantor set in the model space -/
private theorem model [Nontrivial V₁] (F : FS V₁) (hF : ∀ ε > 0, Win F ε id) :
    ∃ C : Set (EE V₁), IsC C ∧ ∃ ε > 0, ∀ h : EE V₁ → EE V₁, Continuous h →
      Function.Injective h → (∀ x, dist (h x) x < ε) → (h '' C ∩ C).Nonempty := by
  have hne : (Sd (VV V₁)).Nonempty := ⟨(v0, 0), norm_v0, by simp⟩
  obtain ⟨L, hL, anti, hC⟩ := cantor F.prod.prod isCompact_Sd hne
    (fun ht _ hε => small F.prod.prod (win_prod _ (win_prod _ hF)) ht hε) (isT_T1 (V₁ := V₁))
  obtain ⟨ε, h0, hε⟩ := meets F
  refine ⟨(⋂ k, Un (L k)) ∪ gg F '' ⋂ k, Un (L k), hC.union (hC.image _), ε, h0,
    fun h hc hi hd => ?_⟩
  have cU : ∀ k, IsCompact (Un (L k)) := fun k => compact_Un isCompact_Sd ((hL k).tube isT_T1)
  have cU' : ∀ k, IsCompact ((fun x => h (gg F x)) '' Un (L k)) := fun k =>
    (cU k).image (hc.comp (gg F).continuous)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => Un (L k) ∩ (fun x => h (gg F x)) '' Un (L k))
    (fun k => inter_subset_inter (anti k) (image_mono (anti k)))
    (fun k => by
      obtain ⟨u, hu, u', hu', hn⟩ := hε h hc hi hd (L k) (hL k)
      obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.1 hn
      obtain ⟨y, hy, rfl⟩ := hx'
      exact ⟨_, mem_Un.2 ⟨u, hu, hx⟩, u' y, mem_Un.2 ⟨u', hu', y, hy, rfl⟩, rfl⟩)
    ((cU 0).inter (cU' 0)) (fun k => ((cU k).inter (cU' k)).isClosed)
  rw [mem_iInter] at hx
  obtain ⟨y, -, rfl⟩ := (hx 0).2
  have hy : y ∈ ⋂ k, Un (L k) := mem_iInter.2 fun k => by
    obtain ⟨y', hy', e⟩ := (hx k).2
    rwa [(gg F).injective (hi e)] at hy'
  exact ⟨_, ⟨_, .inr ⟨y, hy, rfl⟩, rfl⟩, .inl (mem_iInter.2 fun k => (hx k).1)⟩

/-- sticky Cantor sets in Euclidean spaces, for homeomorphisms -/
private theorem final (d : ℕ) (hd : 4 ≤ d) : ∃ C : Set (EuclideanSpace ℝ (Fin d)),
    Nonempty (C ≃ₜ (ℕ → Bool)) ∧ ∃ ε > (0 : ℝ),
    ∀ h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous h → Function.Injective h → (∀ x, dist (h x) x < ε) → (h '' C ∩ C).Nonempty := by
  obtain ⟨V₁, _, _, _, F, hV, hF⟩ := game (d - 4)
  have hnt : Nontrivial V₁ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC, ε, h0, hε⟩ := model F hF
  let e : EE V₁ ≃L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Module.finrank_prod, Module.finrank_self, hV, finrank_euclideanSpace_fin]; omega)
  set K : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EE V₁)‖ with hK
  have K0 : 0 ≤ K := norm_nonneg _
  refine ⟨e '' C, (hC.image e.toHomeomorph).homeo, ε / (K + 1), by positivity, fun h hc hi hd => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := hε (fun x => e.symm (h (e x)))
    (e.symm.continuous.comp (hc.comp e.continuous))
    (fun x y hxy => e.injective (hi (e.symm.injective hxy))) (fun x => by
      have h1 : e.symm (h (e x)) - x = e.symm (h (e x) - e x) := by simp
      have h2 := (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EE V₁).le_opNorm (h (e x) - e x)
      have h3 := hd (e x)
      rw [dist_eq_norm] at h3
      rw [dist_eq_norm, h1]
      refine lt_of_le_of_lt h2 ?_
      rw [lt_div_iff₀ (by linarith)] at h3
      nlinarith [norm_nonneg (h (e x) - e x)])
  exact ⟨h (e x), ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, hx', by simp⟩

end StickyLinking

/--
Resolved true: Krushkal (Theorem 1) constructs, for every `d ≥ 4`, a wild Cantor set in `ℝ^d` that
cannot be isotoped off itself by any sufficiently small ambient isotopy. Source: Open Problem
Garden, Sticky Cantor sets (node 37293; posted by porton),
http://www.openproblemgarden.org/op/sticky_cantor_sets; resolution: V. Krushkal, Sticky Cantor sets
in ℝ^d, J. Topol. Anal. 10 (2018), 477-482; arXiv:1602.01035, Theorem 1: for any d ≥ 4 there exists
a sticky Cantor set in ℝ^d, where a subset of ℝ^d is sticky if it cannot be isotoped off itself by
any sufficiently small ambient isotopy (Introduction, which cites the question as D. G. Wright,
Pushing a Cantor set off itself, Houston J. Math. 2 (1976), Conjecture 1, and R. J. Daverman,
Problems about finite-dimensional manifolds, Open problems in topology (1990), Problem E8),
https://arxiv.org/abs/1602.01035.
-/
public theorem existsStickyCantorSet_holds : existsStickyCantorSet := by
  intro d hd
  obtain ⟨C, hC, ε, h0, hε⟩ := StickyLinking.final d hd
  exact ⟨C, hC, ε, h0, fun H _ _ h1 =>
    hε (H 1) (H 1).continuous (H 1).injective (h1 1)⟩

end MathlibExt.Topology.StickyCantorSetOpenGardenProblem37293Wanted

end
