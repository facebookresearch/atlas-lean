/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import MathlibExt.Combinatorics.HoneycombLattice
public import MathlibExt.Probability.Configuration.ConfigSpace
public import MathlibExt.Probability.Configuration.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical site percolation on the triangular lattice

We use integer currents on oriented honeycomb edges. The difference of the two incident
face values has zero divergence. Conversely any divergence-free current comes from face
values, by integrating in the two lattice directions. This gives a discrete separation
argument without having to construct a parametrisation of the polygonal boundary.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant

namespace MathlibExt.Probability.CriticalSitePercolationExplorationWanted

/-- Integer coordinates for the sites, which also index the dual hexagonal faces. -/
abbrev Site := ℤ × ℤ

/-- The embedding of the triangular lattice at mesh `δ`: `δ (m + exp(iπ/3) n)`. -/
noncomputable def sitePoint (δ : ℝ) (s : Site) : ℂ :=
  (δ : ℂ) * ((s.1 : ℂ) + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
    (s.2 : ℂ))

/-- The three sites incident to the honeycomb vertex `v = (x, y, side)`, the corners of the
lattice triangle around it: `(x + 1, y + 1)`, `(x + 1, y)` and `(x, y + 1)` when `side` is true,
and `(x, y)`, `(x + 1, y)` and `(x, y + 1)` when it is false. -/
def incidentSites (v : HoneycombVertex) : Finset Site :=
  if v.side then {(v.x + 1, v.y + 1), (v.x + 1, v.y), (v.x, v.y + 1)}
  else {(v.x, v.y), (v.x + 1, v.y), (v.x, v.y + 1)}

/-- A honeycomb vertex is the center of its incident equilateral triangle. -/
noncomputable def vertexPoint (δ : ℝ) (v : HoneycombVertex) : ℂ :=
  (∑ s ∈ incidentSites v, sitePoint δ s) / 3

/-- The closed hexagonal Voronoi face dual to a triangular-lattice site. -/
def hexagon (δ : ℝ) (s : Site) : Set ℂ :=
  {z | ∀ t : Site, dist z (sitePoint δ s) ≤ dist z (sitePoint δ t)}

/-- The geometric union of a finite collection of dual hexagons. -/
def region (δ : ℝ) (F : Finset Site) : Set ℂ :=
  {z | ∃ s ∈ F, z ∈ hexagon δ s}

/-- The cross product `(v - u).re * (z - u).im - (v - u).im * (z - u).re`, twice the signed
area of the triangle `u v z`: a positive value places `z` to the left of the directed segment
`u v`. -/
noncomputable def signedArea (u v z : ℂ) : ℝ :=
  (v - u).re * (z - u).im - (v - u).im * (z - u).re

/-- The incident hexagons on the left and right of a directed honeycomb edge. -/
def EdgeSides (δ : ℝ) (u v : HoneycombVertex) (l r : Site) : Prop :=
  (∃ d : Fin 3, step u d = v) ∧
  l ∈ incidentSites u ∩ incidentSites v ∧ r ∈ incidentSites u ∩ incidentSites v ∧
  0 < signedArea (vertexPoint δ u) (vertexPoint δ v) (sitePoint δ l) ∧
  signedArea (vertexPoint δ u) (vertexPoint δ v) (sitePoint δ r) < 0

/-- A finite nonempty simply connected hexagonal domain with its entire simple boundary
listed counterclockwise. The domain is on the left of each boundary edge. -/
def ValidDomain (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) : Prop :=
  F.Nonempty ∧ IsSimplyConnected (region δ F) ∧ Function.Injective c ∧
  (∀ i, ∃ l r, EdgeSides δ (c i) (c (i + 1)) l r ∧ l ∈ F ∧ r ∉ F) ∧
  (∀ u v l r, EdgeSides δ u v l r → l ∈ F → r ∉ F →
    ∃ i, c i = u ∧ c (i + 1) = v)

/-- An admissible marked boundary tip is incident to exactly one interior hexagon. -/
def AdmissibleMark (F : Finset Site) (v : HoneycombVertex) : Prop :=
  (incidentSites v ∩ F).card = 1

/-- Two triangular-lattice sites are neighbors when their hexagons share a honeycomb edge. -/
def FaceAdjacent (s t : Site) : Prop :=
  s ≠ t ∧ ∃ u v : HoneycombVertex, (∃ d : Fin 3, step u d = v) ∧
    s ∈ incidentSites u ∩ incidentSites v ∧ t ∈ incidentSites u ∩ incidentSites v

/-- The face `s` touches the half-open boundary arc of edges with indices in `[lo, hi)`: `s` is
the hexagon on the left of some directed edge `c i → c (i + 1)` with `lo ≤ i < hi`. -/
def TouchesArc (δ : ℝ) (n : ℕ) (c : Fin (n + 3) → HoneycombVertex)
    (lo hi : ℕ) (s : Site) : Prop :=
  ∃ i : Fin (n + 3), lo ≤ i.val ∧ i.val < hi ∧
    ∃ r, EdgeSides δ (c i) (c (i + 1)) s r

/-- A monochromatic site crossing between two boundary arcs, entirely within the domain. -/
def Crossing (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) (lo₁ hi₁ lo₂ hi₂ : ℕ)
    (color : Bool) (ω : StatMech.ConfigSpace Site) : Prop :=
  ∃ p : List Site, p.Nodup ∧ p.IsChain FaceAdjacent ∧
    (∀ s ∈ p, s ∈ F ∧ ω s = color) ∧
    (∃ s, p.head? = some s ∧ TouchesArc δ n c lo₁ hi₁ s) ∧
    (∃ t, p.getLast? = some t ∧ TouchesArc δ n c lo₂ hi₂ t)

/-- Exposed edges along the black boundary arc, from `c 0` to `c k`. -/
def BlackBoundaryEdge (n : ℕ) (c : Fin (n + 3) → HoneycombVertex)
    (k : Fin (n + 3)) (u v : HoneycombVertex) : Prop :=
  ∃ i : Fin (n + 3), i.val < k.val ∧
    ((c i = u ∧ c (i + 1) = v) ∨ (c i = v ∧ c (i + 1) = u))

/-- Interior face colors are sampled; exterior sides of exposed boundary edges are prescribed
black on the first arc and white on the complementary arc (Dobrushin boundary conditions). -/
def BlackSide (F : Finset Site) (n : ℕ) (c : Fin (n + 3) → HoneycombVertex)
    (k : Fin (n + 3)) (ω : StatMech.ConfigSpace Site) (u v : HoneycombVertex)
    (s : Site) : Prop :=
  (s ∈ F ∧ ω s = true) ∨ (s ∉ F ∧ BlackBoundaryEdge n c k u v)

/-- An edge in the domain or its boundary, with black on the right and white on the left. -/
def SeparatingEdge (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) (k : Fin (n + 3))
    (ω : StatMech.ConfigSpace Site) (u v : HoneycombVertex) : Prop :=
  ∃ l r, EdgeSides δ u v l r ∧ (l ∈ F ∨ r ∈ F) ∧
    ¬ BlackSide F n c k ω u v l ∧ BlackSide F n c k ω u v r

/-- A list `γ` of honeycomb vertices is an exploration path when it starts at `c 0`, ends at
`c k`, visits no vertex twice, each step is a `SeparatingEdge` (an edge of the domain or its
boundary with black on its right and white on its left), and every vertex lies in the domain. -/
def IsExploration (δ : ℝ) (F : Finset Site) (n : ℕ)
    (c : Fin (n + 3) → HoneycombVertex) (k : Fin (n + 3))
    (ω : StatMech.ConfigSpace Site) (γ : List HoneycombVertex) : Prop :=
  γ.head? = some (c 0) ∧ γ.getLast? = some (c k) ∧ γ.Nodup ∧
  γ.IsChain (SeparatingEdge δ F n c k ω) ∧
  ∀ v ∈ γ, vertexPoint δ v ∈ region δ F

/-- Critical site percolation: the product measure `StatMech.bernoulliProductMeasure (1 / 2)` on
colorings `Site → Bool`, with one Bernoulli(1/2) factor per site (mass `1/2` on `true`);
`true` is black and `false` is white. -/
noncomputable def criticalLaw : Measure (StatMech.ConfigSpace Site) :=
  StatMech.bernoulliProductMeasure (1 / 2) (by norm_num)

/-- Exchange black and white at every site, equivalently at every dual hexagonal face. -/
def swapColors (ω : StatMech.ConfigSpace Site) : StatMech.ConfigSpace Site :=
  fun s => !(ω s)

private abbrev V := HoneycombVertex
private abbrev D := Fin 3

/-! ### The oriented edge and its two faces -/

private def left (u : V) (d : D) : Site :=
  if u.side then
    match d.val with
    | 0 => (u.x + 1, u.y)
    | 1 => (u.x + 1, u.y + 1)
    | _ => (u.x, u.y + 1)
  else
    match d.val with
    | 0 => (u.x, u.y + 1)
    | 1 => (u.x, u.y)
    | _ => (u.x + 1, u.y)

private def right (u : V) (d : D) : Site := left (step u d) d

private lemma revRight (u : V) (d : D) : right (step u d) d = left u d := by
  simp [right]

private lemma revLeft (u : V) (d : D) : left (step u d) d = right u d := rfl

private lemma common (u : V) (d : D) (s : Site) :
    s ∈ incidentSites u ∩ incidentSites (step u d) ↔ s = left u d ∨ s = right u d := by
  obtain ⟨x, y, b⟩ := u
  obtain ⟨i, j⟩ := s
  cases b <;> fin_cases d <;> simp [right, left, step, incidentSites] <;> omega

private lemma neighbours {s t : Site} (h : FaceAdjacent s t) :
    ∃ u d, s = left u d ∧ t = right u d := by
  obtain ⟨hne, u, _, ⟨d, rfl⟩, hs, ht⟩ := h
  rw [common] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨u, d, rfl, rfl⟩
  · exact ⟨step u d, d, rfl, (revRight u d).symm⟩
  · exact (hne rfl).elim

private lemma center (δ : ℝ) (x y : ℤ) (b : Bool) :
    vertexPoint δ ⟨x, y, b⟩ =
      (δ : ℂ) * ((x + (if b then 2 else 1) / 3 : ℂ) +
        Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
          (y + (if b then 2 else 1) / 3 : ℂ)) := by
  cases b <;> simp [vertexPoint, incidentSites, sitePoint] <;> ring

private lemma sixthRoot : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
    ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  apply Complex.ext <;> simp

private lemma areaLeft {δ : ℝ} (hδ : 0 < δ) (u : V) (d : D) :
    0 < signedArea (vertexPoint δ u) (vertexPoint δ (step u d)) (sitePoint δ (left u d)) := by
  suffices signedArea (vertexPoint δ u) (vertexPoint δ (step u d)) (sitePoint δ (left u d)) =
      δ ^ 2 * Real.sqrt 3 / 6 by rw [this]; positivity
  obtain ⟨x, y, b⟩ := u
  cases b <;> fin_cases d <;> simp [step, left] <;>
    simp only [center, sitePoint, sixthRoot, signedArea] <;> simp <;> ring

private lemma sides {δ : ℝ} (hδ : 0 < δ) (u : V) (d : D) (s t : Site) :
    EdgeSides δ u (step u d) s t ↔ s = left u d ∧ t = right u d := by
  have hl := areaLeft hδ u d
  have hr : signedArea (vertexPoint δ u) (vertexPoint δ (step u d))
      (sitePoint δ (right u d)) < 0 := by
    have h := areaLeft hδ (step u d) d
    rw [step_step, revLeft] at h
    simp only [signedArea, Complex.sub_re, Complex.sub_im] at h ⊢
    linarith
  rw [EdgeSides, common, common]
  constructor
  · rintro ⟨_, hs | hs, ht | ht, h, h'⟩ <;> subst s <;> subst t <;>
      first | exact ⟨rfl, rfl⟩ | linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨d, rfl⟩, .inl rfl, .inr rfl, hl, hr⟩

-- Twice the excess squared distance, in units of mesh squared, is a sum of
-- three terms of the form z(z-1) with z integral.
private def offset (b : Bool) (x i : ℤ) : ℤ := if b then x + 1 - i else i - x

private noncomputable def excess (i : ℤ) : ℝ := (i : ℝ) * (i - 1 : ℝ)

private lemma excess_nonneg (i : ℤ) : 0 ≤ excess i := by
  unfold excess
  rcases show i ≤ 0 ∨ 1 ≤ i by omega with h | h
  · have hi : (i : ℝ) ≤ 0 := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos hi (by linarith)
  · have hi : (1 : ℝ) ≤ i := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

private lemma distance_sq (δ : ℝ) (x y : ℤ) (b : Bool) (i j : ℤ) :
    dist (vertexPoint δ ⟨x, y, b⟩) (sitePoint δ (i, j)) ^ 2 =
    δ ^ 2 * (1 / 3 + (excess (offset b x i) + excess (offset b y j) +
      excess (offset b x i + offset b y j)) / 2) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  cases b <;> simp only [center, sitePoint, sixthRoot] <;> simp [offset, excess] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring

private lemma inRegion {δ : ℝ} {F : Finset Site} {v : V} {s : Site}
    (hs : s ∈ incidentSites v) (hf : s ∈ F) : vertexPoint δ v ∈ region δ F := by
  refine ⟨s, hf, ?_⟩
  obtain ⟨x, y, b⟩ := v
  rintro ⟨i, j⟩
  apply le_of_sq_le_sq _ dist_nonneg
  rw [distance_sq δ x y b i j]
  have he : dist (vertexPoint δ ⟨x, y, b⟩) (sitePoint δ s) ^ 2 = δ ^ 2 * (1 / 3) := by
    cases b <;>
      simp only [incidentSites, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hs <;>
      rcases hs with rfl | rfl | rfl <;> simp [distance_sq, offset, excess]
  rw [he]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg
    (add_nonneg (add_nonneg (excess_nonneg _) (excess_nonneg _)) (excess_nonneg _))
    (by norm_num))) (sq_nonneg δ)

/-! ### Discrete integration on the whole lattice -/

private abbrev Current := V → D → ℤ
private def Skew (J : Current) := ∀ u d, J (step u d) d = -J u d
private def net (J : Current) (u : V) : ℤ := ∑ d, J u d
private def grad (p : Site → ℤ) : Current := fun u d => p (right u d) - p (left u d)

private lemma grad_skew (p : Site → ℤ) : Skew (grad p) := by
  intro u d
  simp [grad, revRight, revLeft]

private lemma grad_net (p : Site → ℤ) (u : V) : net (grad p) u = 0 := by
  obtain ⟨x, y, b⟩ := u
  cases b <;> simp [net, Fin.sum_univ_three, grad, left, right, step] <;> omega

private lemma primitive (f : ℤ → ℤ) (a : ℤ) :
    ∃ g : ℤ → ℤ, g 0 = a ∧ ∀ i, g (i + 1) - g i = f i := by
  let g (i : ℤ) := Int.inductionOn' (motive := fun _ => ℤ) i 0 a
    (fun k _ t => t + f k) (fun k _ t => t - f (k - 1))
  refine ⟨g, Int.inductionOn'_self, fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · unfold g
    rw [Int.inductionOn'_add_one hi]
    omega
  · have h : g (i + 1 - 1) = g (i + 1) - f (i + 1 - 1) :=
      Int.inductionOn'_sub_one (by omega : i + 1 ≤ 0)
    rw [add_sub_cancel_right] at h
    omega

-- Integrate along the x axis, then up each column. Adding the two triangle equations
-- in a unit square shows that the horizontal increments are correct in every row.
private lemma integrate {J : Current} (hs : Skew J) (hz : ∀ u, net J u = 0) :
    ∃ p, J = grad p := by
  let H (x y : ℤ) := -J ⟨x, y, false⟩ 2
  let K (x y : ℤ) := J ⟨x, y, false⟩ 1
  have square (x y) : H x y + K (x + 1) y = K x y + H x (y + 1) := by
    have hf := hz ⟨x, y, false⟩
    have ht := hz ⟨x, y, true⟩
    have a := hs ⟨x, y, true⟩ 0
    have b := hs ⟨x, y, true⟩ 1
    have c := hs ⟨x, y, true⟩ 2
    simp [net, Fin.sum_univ_three, step, H, K] at hf ht a b c ⊢
    omega
  obtain ⟨g, _, hg⟩ := primitive (fun x => H x 0) 0
  choose f hf hk using fun x => primitive (K x) (g x)
  have hh (x y) : f (x + 1) y - f x y = H x y := by
    induction y using Int.induction_on with
    | zero => rw [hf, hf, hg]
    | succ i ih =>
      have := square x i
      have a := hk x i
      have b := hk (x + 1) i
      omega
    | pred i ih =>
      have := square x (-↑i - 1)
      have a := hk x (-↑i - 1)
      have b := hk (x + 1) (-↑i - 1)
      simp only [sub_add_cancel] at this a b
      omega
  let p : Site → ℤ := fun s => f s.1 s.2
  have low (x y : ℤ) (d : D) : J ⟨x, y, false⟩ d = grad p ⟨x, y, false⟩ d := by
    have h := hz ⟨x, y, false⟩
    have a := hh x y
    have b := hk x y
    simp [net, Fin.sum_univ_three, H, K] at h a b
    fin_cases d <;> simp [p, grad, right, left, step] <;> omega
  refine ⟨p, ?_⟩
  funext ⟨x, y, b⟩ d
  cases b
  · exact low x y d
  · apply neg_injective
    rw [← hs, ← grad_skew]
    fin_cases d <;> exact low _ _ _

end MathlibExt.Probability.CriticalSitePercolationExplorationWanted
