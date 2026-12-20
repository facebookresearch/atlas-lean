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

/-! ### Currents on the boundary -/

variable {δ : ℝ} {F : Finset Site} {n : ℕ} {c : Fin (n + 3) → HoneycombVertex}

-- Only the combinatorial boundary conditions of ValidDomain are needed. In particular,
-- the argument does not require a separate topological separation theorem.
private structure Rim (F : Finset Site) (c : Fin (n + 3) → V) : Prop where
  inj : Function.Injective c
  edge : ∀ i, ∃ d, step (c i) d = c (i + 1)
  boundary : ∀ u d, (left u d ∈ F ∧ right u d ∉ F) ↔ ∃ i, c i = u ∧ c (i + 1) = step u d

private lemma rim (hδ : 0 < δ) (hc : ValidDomain δ F n c) : Rim F c := by
  obtain ⟨_, _, hi, he, hall⟩ := hc
  refine ⟨hi, fun i => ?_, fun u d => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨_, _, h, _⟩ := he i
    exact h.1
  · exact hall _ _ _ _ ((sides hδ u d _ _).2 ⟨rfl, rfl⟩) h.1 h.2
  · rintro ⟨i, rfl, hi'⟩
    obtain ⟨s, t, h, hs, ht⟩ := he i
    rw [hi', sides hδ] at h
    exact ⟨h.1 ▸ hs, h.2 ▸ ht⟩

private def out (c : Fin (n + 3) → V) (a : Fin (n + 3) → ℤ) (u v : V) : ℤ :=
  ∑ i, if c i = u ∧ c (i + 1) = v then a i else 0

private def along (c : Fin (n + 3) → V) (a : Fin (n + 3) → ℤ) : Current :=
  fun u d => out c a u (step u d) - out c a (step u d) u

private lemma along_skew (a : Fin (n + 3) → ℤ) : Skew (along c a) := by
  intro u d
  simp [along]

private lemma Rim.out_eq (r : Rim F c) (a : Fin (n + 3) → ℤ) (i : Fin (n + 3)) :
    out c a (c i) (c (i + 1)) = a i := by
  simp [out, r.inj.eq_iff]

private lemma Rim.out_zero (r : Rim F c) (a : Fin (n + 3) → ℤ) (u : V) (d : D)
    (h : ¬ (left u d ∈ F ∧ right u d ∉ F)) : out c a u (step u d) = 0 := by
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun hi => h ((r.boundary u d).2 ⟨i, hi⟩))

private lemma Rim.along_eq (r : Rim F c) (a : Fin (n + 3) → ℤ) {i : Fin (n + 3)}
    {u : V} {d : D} (hu : c i = u) (hv : c (i + 1) = step u d) : along c a u d = a i := by
  have h := (r.boundary u d).2 ⟨i, hu, hv⟩
  have z := r.out_zero a (step u d) d (by rw [revLeft]; exact fun hh => h.2 hh.1)
  rw [step_step] at z
  rw [along, z, sub_zero, ← hv, ← hu, r.out_eq]

private lemma Rim.along_zero (r : Rim F c) (a : Fin (n + 3) → ℤ) {u : V} {d : D}
    (h : left u d ∈ F ↔ right u d ∈ F) : along c a u d = 0 := by
  have z := r.out_zero a (step u d) d (by rw [revLeft, revRight]; tauto)
  rw [step_step] at z
  rw [along, z, r.out_zero _ _ _ (by tauto), sub_zero]

private lemma sum_step (u v : V) (h : ∃ d, step u d = v) (x : ℤ) :
    (∑ d : D, if v = step u d then x else 0) = x := by
  obtain ⟨d, rfl⟩ := h
  simp [(step_injective u).eq_iff]

private lemma Rim.net_along (r : Rim F c) (a : Fin (n + 3) → ℤ) (u : V) :
    net (along c a) u = (∑ i, if c i = u then a i else 0) -
      ∑ i, if c (i + 1) = u then a i else 0 := by
  simp only [net, along, out, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = u
    · subst u
      simpa using sum_step _ _ (r.edge i) (a i)
    · simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c (i + 1) = u
    · subst u
      obtain ⟨d, hd⟩ := r.edge i
      simpa using sum_step (c (i + 1)) (c i) ⟨d, by rw [← hd, step_step]⟩ (a i)
    · simp [h]

private def pulse (s u : V) : ℤ := if s = u then 1 else 0
private def initial (t i : Fin (n + 3)) : ℤ := if i.val < t.val then 1 else 0

private lemma Rim.net_initial (r : Rim F c) (t : Fin (n + 3)) (u : V) :
    net (along c (initial t)) u = pulse (c 0) u - pulse (c t) u := by
  rw [r.net_along]
  by_cases h : ∃ j, c j = u
  · obtain ⟨j, rfl⟩ := h
    simp only [pulse, r.inj.eq_iff, ← eq_sub_iff_add_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, initial]
    by_cases hj : j = 0
    · subst j
      have hv : ((0 : Fin (n + 3)) - 1).val = n + 2 := by
        rw [Fin.sub_def, Fin.val_zero, Fin.val_one]
        exact Nat.mod_eq_of_lt (by omega : n + 2 < n + 3)
      simp only [hv, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> omega
    · rw [Fin.val_sub_one_of_ne_zero hj]
      simp only [Fin.ext_iff, Fin.val_zero] at hj ⊢
      split_ifs <;> omega
  · push Not at h
    simp [pulse, h]

/-! ### Interface currents -/

private def dye (F : Finset Site) (ω : Site → Bool) (s : Site) : ℤ :=
  if s ∈ F ∧ ω s = true then 1 else 0

private def flow (F : Finset Site) (c : Fin (n + 3) → V) (ω : Site → Bool)
    (a : Fin (n + 3) → ℤ) : Current := grad (dye F ω) + along c a

private lemma net_add (J K : Current) (u : V) : net (J + K) u = net J u + net K u := by
  simp [net, Finset.sum_add_distrib]

private lemma net_sub (J K : Current) (u : V) : net (J - K) u = net J u - net K u := by
  simp [net, Finset.sum_sub_distrib]

private lemma flow_skew (ω : Site → Bool) (a : Fin (n + 3) → ℤ) :
    Skew (flow F c ω a) := by
  intro u d
  simp only [flow, Pi.add_apply]
  rw [grad_skew, along_skew]
  omega

private lemma flow_net (ω : Site → Bool) (a : Fin (n + 3) → ℤ) (u : V) :
    net (flow F c ω a) u = net (along c a) u := by
  rw [flow, net_add, grad_net, zero_add]

private lemma Rim.flow_bound (r : Rim F c) (ω : Site → Bool) {a : Fin (n + 3) → ℤ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) (u : V) (d : D) :
    -1 ≤ flow F c ω a u d ∧ flow F c ω a u d ≤ 1 := by
  have bound (v : V) (e : D) (hl : left v e ∈ F) (hr : right v e ∉ F) :
      -1 ≤ flow F c ω a v e ∧ flow F c ω a v e ≤ 1 := by
    obtain ⟨i, hi, hi'⟩ := (r.boundary _ _).1 ⟨hl, hr⟩
    simp [flow, grad, dye, hr, r.along_eq a hi hi']
    have := ha i
    split_ifs <;> omega
  by_cases h : left u d ∈ F ↔ right u d ∈ F
  · simp only [flow, Pi.add_apply, grad, dye, r.along_zero a h]
    split_ifs <;> omega
  by_cases hl : left u d ∈ F
  · exact bound _ _ hl (by tauto)
  have ht := bound (step u d) d (by rw [revLeft]; tauto) (by rwa [revRight])
  rw [flow_skew] at ht
  omega

private lemma Rim.outside (r : Rim F c) (ω : Site → Bool) (a : Fin (n + 3) → ℤ)
    {u : V} {d : D} (hl : left u d ∉ F) (hr : right u d ∉ F) : flow F c ω a u d = 0 := by
  simp [flow, grad, dye, hl, hr, r.along_zero a (show left u d ∈ F ↔ right u d ∈ F by tauto)]

private lemma incidentPair {u : V} {s t : Site} (hs : s ∈ incidentSites u)
    (ht : t ∈ incidentSites u) (hne : s ≠ t) :
    ∃ d, (left u d = s ∧ right u d = t) ∨ (left u d = t ∧ right u d = s) := by
  obtain ⟨x, y, b⟩ := u
  cases b <;> simp only [incidentSites, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
    Finset.mem_singleton] at hs ht <;> rcases hs with rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | simp [Fin.exists_fin_succ, right, left, step]

private lemma mark_gap {u : V} (hm : AdmissibleMark F u) :
    ∃ d, left u d ∉ F ∧ right u d ∉ F := by
  have hc : (incidentSites u).card = 3 := by
    obtain ⟨x, y, b⟩ := u
    cases b <;> simp [incidentSites]
  have hd : 1 < (incidentSites u \ F).card := by
    unfold AdmissibleMark at hm
    have := Finset.card_sdiff_add_card_inter (incidentSites u) F
    omega
  obtain ⟨s, hs, t, ht, hne⟩ := Finset.one_lt_card.mp hd
  obtain ⟨hs, hsf⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨ht, htf⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨d, h | h⟩ := incidentPair hs ht hne <;> exact ⟨d, by simp [h.1, h.2, hsf, htf]⟩

-- A non-branching current. At a regular vertex this follows from conservation and
-- degree three; at each marked tip one of the three edges is entirely outside.
private def Routed (J : Current) : Prop := ∀ u,
  (∀ d, -1 ≤ J u d ∧ J u d ≤ 1) ∧
  (net J u = 0 ∨ ((net J u = 1 ∨ net J u = -1) ∧ ∃ d, J u d = 0))

private lemma Rim.routed (r : Rim F c) (ω : Site → Bool) {a : Fin (n + 3) → ℤ}
    (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hm : ∀ u, net (along c a) u ≠ 0 → AdmissibleMark F u) : Routed (flow F c ω a) := by
  intro u
  refine ⟨r.flow_bound ω ha u, ?_⟩
  rw [flow_net]
  by_cases h : net (along c a) u = 0
  · exact .inl h
  obtain ⟨d, hl, hr⟩ := mark_gap (hm u h)
  refine .inr ⟨?_, d, r.outside ω a hl hr⟩
  rw [r.net_along] at h ⊢
  by_cases hu : ∃ i, c i = u
  · obtain ⟨i, rfl⟩ := hu
    simp only [r.inj.eq_iff, ← eq_sub_iff_add_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h ⊢
    have := ha i
    have := ha (i - 1)
    omega
  · push Not at hu
    simp [hu] at h

/-! ### The component of a source -/

private def Travel (J : Current) (u v : V) := ∃ d, step u d = v ∧ J u d = 1

private lemma Routed.local_rule {J : Current} (h : Routed J) (u : V) (d e : D) :
    (J u d = J u e → J u d ≠ 0 → d = e) ∧ (net J u = 1 → J u d ≠ -1) := by
  obtain ⟨hb, hn⟩ := h u
  have a := hb 0
  have b := hb 1
  have g := hb 2
  simp only [net, Fin.sum_univ_three] at hn ⊢
  have hs : -1 ≤ J u 0 + J u 1 + J u 2 ∧ J u 0 + J u 1 + J u 2 ≤ 1 := by
    rcases hn with h | ⟨h, _⟩ <;> omega
  have hz : J u 0 + J u 1 + J u 2 = 0 ∨ J u 0 = 0 ∨ J u 1 = 0 ∨ J u 2 = 0 := by
    rcases hn with h | ⟨_, i, hi⟩
    · exact .inl h
    · fin_cases i
      · exact .inr (.inl hi)
      · exact .inr (.inr (.inl hi))
      · exact .inr (.inr (.inr hi))
  clear hn hb
  fin_cases d <;> fin_cases e <;> simp <;> omega

private lemma Routed.deterministic {J : Current} (h : Routed J) {u v w : V}
    (hv : Travel J u v) (hw : Travel J u w) : v = w := by
  obtain ⟨d, rfl, hd⟩ := hv
  obtain ⟨e, rfl, he⟩ := hw
  exact congrArg (step u) ((h.local_rule u d e).1 (hd.trans he.symm) (by omega))

private def Reach (J : Current) (s : V) := Relation.ReflTransGen (Travel J) s

private lemma Routed.no_entry {J : Current} (h : Routed J) (hs : Skew J) {s v : V}
    (hv : Reach J s v) (hn : net J v = 1) : s = v := by
  cases hv with
  | refl => rfl
  | @tail u _ _ he =>
    obtain ⟨d, rfl, hd⟩ := he
    exact ((h.local_rule _ d d).2 hn (by rw [hs, hd])).elim

private lemma Routed.prev {J : Current} (h : Routed J) (hs : Skew J) {s u : V}
    (hn : net J s = 1) (hu : Reach J s u) (d : D) (hd : J u d ≠ 0) :
    Reach J s (step u d) := by
  have hb := (h u).1 d
  by_cases hp : J u d = 1
  · exact Relation.ReflTransGen.tail hu ⟨d, rfl, hp⟩
  have hm : J u d = -1 := by omega
  cases hu with
  | refl => exact ((h.local_rule _ d d).2 hn hm).elim
  | @tail v _ hv he =>
    obtain ⟨e, rfl, he⟩ := he
    have eq := (h.local_rule (step v e) d e).1 (by rw [hm, hs, he]) hd
    rwa [eq, step_step]

private lemma Rim.component (r : Rim F c) (ω : Site → Bool) (a : Fin (n + 3) → ℤ)
    (s : V) : ∃ S : Finset V, ∀ v, v ∈ S ↔ Reach (flow F c ω a) s v := by
  classical
  let corners (p : Site) : Finset V :=
    {⟨p.1, p.2, false⟩, ⟨p.1 - 1, p.2, false⟩, ⟨p.1, p.2 - 1, false⟩,
     ⟨p.1 - 1, p.2 - 1, true⟩, ⟨p.1 - 1, p.2, true⟩, ⟨p.1, p.2 - 1, true⟩}
  have corner (v : V) (p : Site) (hp : p ∈ incidentSites v) : v ∈ corners p := by
    obtain ⟨x, y, b⟩ := v
    cases b <;>
      simp only [incidentSites, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hp <;> rcases hp with rfl | rfl | rfl <;> simp [corners]
  refine ⟨(insert s (F.biUnion corners)).filter (Reach (flow F c ω a) s), fun v => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hv
  cases hv with
  | refl => simp
  | @tail u _ _ he =>
    obtain ⟨d, rfl, hd⟩ := he
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
    by_cases hl : left u d ∈ F
    · exact ⟨_, hl, corner _ _ (Finset.mem_inter.mp ((common u d _).2 (.inl rfl))).2⟩
    by_cases hr : right u d ∈ F
    · exact ⟨_, hr, corner _ _ (Finset.mem_inter.mp ((common u d _).2 (.inr rfl))).2⟩
    have := r.outside ω a hl hr
    omega

private lemma closed_component {J : Current} (h : Routed J) (hs : Skew J) {s : V}
    (hn : net J s = 1) {S : Finset V} (hS : ∀ v, v ∈ S ↔ Reach J s v)
    (v : V) (d : D) (hd : J v d ≠ 0) : step v d ∈ S ↔ v ∈ S := by
  rw [hS, hS]
  refine ⟨fun hv => ?_, fun hv => h.prev hs hn hv d hd⟩
  simpa using h.prev hs hn hv d (by rw [hs]; exact neg_ne_zero.mpr hd)

private lemma cancel_net (J : Current) (hs : Skew J) (S : Finset V)
    (hc : ∀ u d, J u d ≠ 0 → (step u d ∈ S ↔ u ∈ S)) : (∑ u ∈ S, net J u) = 0 := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  let T := S.filter fun u => J u d ≠ 0
  have hT (u) (hu : u ∈ T) : step u d ∈ T := by
    obtain ⟨hu, hd⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(hc u d hd).2 hu, by rw [hs]; exact neg_ne_zero.mpr hd⟩
  have h : (∑ u ∈ T, J u d) = ∑ u ∈ T, -J u d := by
    refine Finset.sum_nbij' (step · d) (step · d) hT hT (fun _ _ => step_step ..)
      (fun _ _ => step_step ..) ?_
    intro u _
    rw [hs, neg_neg]
  rw [Finset.sum_neg_distrib] at h
  have eq : (∑ u ∈ T, J u d) = ∑ u ∈ S, J u d := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hm
    exact by_contra fun hn => hm (Finset.mem_filter.mpr ⟨hu, hn⟩)
  omega

private lemma sum_pulse (S : Finset V) (s : V) :
    (∑ u ∈ S, pulse s u) = if s ∈ S then 1 else 0 := by simp [pulse]

/-! ### Simple paths -/

private def PathIn {α : Type} (R : α → α → Prop) (P : α → Prop) (x y : α) : Prop :=
  ∃ l : List α, l.head? = some x ∧ l.getLast? = some y ∧ l.Nodup ∧ l.IsChain R ∧ ∀ z ∈ l, P z

private lemma PathIn.start {α : Type} {R : α → α → Prop} {P : α → Prop} {x : α}
    (hx : P x) : PathIn R P x x := ⟨[x], rfl, rfl, by simp, by simp, by simpa⟩

private lemma PathIn.extend {α : Type} {R : α → α → Prop} {P : α → Prop} {x y z : α}
    (h : PathIn R P x y) (he : R y z) (hz : P z) : PathIn R P x z := by
  obtain ⟨l, hx, hy, hn, hc, hp⟩ := h
  by_cases hm : z ∈ l
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
    rw [show a ++ z :: b = (a ++ [z]) ++ b by simp] at hx hn hc hp
    rw [List.head?_append_of_ne_nil _ (by simp)] at hx
    exact ⟨a ++ [z], hx, by simp, (List.nodup_append.mp hn).1, hc.left_of_append,
      fun v hv => hp v (List.mem_append_left _ hv)⟩
  have hl : l ≠ [] := by rintro rfl; contradiction
  refine ⟨l ++ [z], by rwa [List.head?_append_of_ne_nil _ hl], by simp, ?_, ?_, ?_⟩
  · rw [List.nodup_append_comm]
    simp [hm, hn]
  · exact hc.append (by simp) (by simpa [hy])
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hp v hv
    · rwa [List.mem_singleton.mp hv]

private lemma unique_chain {J : Current} (h : Routed J) {l m : List V} (hl : l.IsChain (Travel J))
    (hm : m.IsChain (Travel J)) (nl : l.Nodup) (nm : m.Nodup) (hh : l.head? = m.head?)
    (ht : l.getLast? = m.getLast?) : l = m := by
  induction l generalizing m with
  | nil => simpa using hh.symm
  | cons u l ih =>
    cases m with
    | nil => contradiction
    | cons v m =>
      have huv : u = v := Option.some.inj hh
      subst v
      rw [List.nodup_cons] at nl nm
      cases l <;> cases m
      · rfl
      · rw [List.getLast?_singleton, List.getLast?_cons_cons] at ht
        exact (nm.1 (List.mem_of_getLast? ht.symm)).elim
      · rw [List.getLast?_singleton, List.getLast?_cons_cons] at ht
        exact (nl.1 (List.mem_of_getLast? ht)).elim
      · rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at ht
        exact congrArg (List.cons u) (ih hl.tail hm.tail nl.2 nm.2
          (congrArg some (h.deterministic hl.rel hm.rel)) ht)

private lemma wire_rule (P Q B : Prop) [Decidable P] [Decidable Q] [Decidable B]
    (s t : Bool) :
    ((P ∨ Q) ∧ ¬ ((P ∧ s = true) ∨ (¬P ∧ B)) ∧ ((Q ∧ t = true) ∨ (¬Q ∧ B))) ↔
      ((if Q ∧ t = true then 1 else 0 : ℤ) - (if P ∧ s = true then 1 else 0) +
        ((if P ∧ ¬Q ∧ B then 1 else 0) - (if Q ∧ ¬P ∧ B then 1 else 0)) = 1) := by
  by_cases p : P <;> by_cases q : Q <;> by_cases b : B <;> cases s <;> cases t <;>
    norm_num [p, q, b]

private lemma Rim.sep (r : Rim F c) (hδ : 0 < δ) (ω : Site → Bool) (k : Fin (n + 3)) :
    SeparatingEdge δ F n c k ω = Travel (flow F c ω (initial k)) := by
  classical
  funext u v
  apply propext
  suffices key : ∀ d, SeparatingEdge δ F n c k ω u (step u d) ↔
      flow F c ω (initial k) u d = 1 by
    constructor
    · rintro h
      obtain ⟨s, t, e, _⟩ := id h
      obtain ⟨d, rfl⟩ := e.1
      exact ⟨d, rfl, (key d).1 h⟩
    · rintro ⟨d, rfl, h⟩
      exact (key d).2 h
  intro d
  have sep : SeparatingEdge δ F n c k ω u (step u d) ↔
      (left u d ∈ F ∨ right u d ∈ F) ∧ ¬ BlackSide F n c k ω u (step u d) (left u d) ∧
        BlackSide F n c k ω u (step u d) (right u d) := by
    constructor
    · rintro ⟨s, t, h, hst⟩
      obtain ⟨rfl, rfl⟩ := (sides hδ u d s t).1 h
      exact hst
    · exact fun h => ⟨_, _, (sides hδ u d _ _).2 ⟨rfl, rfl⟩, h⟩
  rw [sep]
  have value (v : V) (e : D) : out c (initial k) v (step v e) =
      if left v e ∈ F ∧ right v e ∉ F ∧ BlackBoundaryEdge n c k v (step v e) then 1 else 0 := by
    classical
    by_cases h : left v e ∈ F ∧ right v e ∉ F
    · obtain ⟨i, hi, hi'⟩ := (r.boundary _ _).1 h
      have hf : ¬ ∃ j, c j = step v e ∧ c (j + 1) = v := by
        have hh := r.boundary (step v e) e
        rw [step_step, revLeft, revRight] at hh
        exact fun hx => h.2 (hh.mpr hx).1
      have eq : BlackBoundaryEdge n c k v (step v e) ↔ i.val < k.val := by
        constructor
        · rintro ⟨j, hj, he | he⟩
          · rwa [r.inj (he.1.trans hi.symm)] at hj
          · exact (hf ⟨j, he⟩).elim
        · exact fun ht => ⟨i, ht, .inl ⟨hi, hi'⟩⟩
      simp only [eq, h.1, h.2, not_false_eq_true, true_and]
      rw [← hi', ← hi, r.out_eq]
      rfl
    · rw [r.out_zero _ _ _ h, ite_eq_right (by tauto)]
  have b : BlackBoundaryEdge n c k (step u d) u ↔ BlackBoundaryEdge n c k u (step u d) := by
    simp only [BlackBoundaryEdge, or_comm]
  have hv := value (step u d) d
  rw [revRight, revLeft, step_step, b] at hv
  simp only [flow, Pi.add_apply, grad, along, value u d, hv, BlackSide, dye]
  exact wire_rule _ _ _ _ _

private lemma explore (r : Rim F c) (hδ : 0 < δ) (k : Fin (n + 3)) (hk : k ≠ 0)
    (h0 : AdmissibleMark F (c 0)) (ht : AdmissibleMark F (c k)) (ω : Site → Bool) :
    ∃! l, IsExploration δ F n c k ω l := by
  let J := flow F c ω (initial k)
  have hs : Skew J := flow_skew ω (initial k)
  have hJ : Routed J := by
    apply r.routed
    · intro i
      unfold initial
      split <;> simp
    · intro u hu
      rw [r.net_initial] at hu
      by_cases h : c 0 = u
      · exact h ▸ h0
      by_cases h' : c k = u
      · exact h' ▸ ht
      simp [pulse, h, h'] at hu
  have hn (u : V) : net J u = pulse (c 0) u - pulse (c k) u := by
    unfold J
    rw [flow_net, r.net_initial]
  have src : net J (c 0) = 1 := by simp [hn, pulse, r.inj.eq_iff, hk]
  obtain ⟨S, hS⟩ := r.component ω (initial k) (c 0)
  have hreach : Reach J (c 0) (c k) := by
    have h := cancel_net J hs S (closed_component hJ hs src hS)
    simp only [hn, Finset.sum_sub_distrib, sum_pulse] at h
    have h0S := (hS (c 0)).2 .refl
    apply (hS _).1
    by_contra hnot
    simp [h0S, hnot] at h
  have hpath : ∀ v, Reach J (c 0) v → PathIn (Travel J) (fun u => vertexPoint δ u ∈ region δ F)
      (c 0) v := by
    intro v hv
    induction hv with
    | refl =>
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < (incidentSites (c 0) ∩ F).card by
        rw [show (incidentSites (c 0) ∩ F).card = 1 from h0]; decide)
      exact PathIn.start (inRegion (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hs).2)
    | @tail u v _ he ih =>
      apply ih.extend he
      obtain ⟨d, rfl, hd⟩ := he
      by_cases hl : left u d ∈ F
      · exact inRegion (Finset.mem_inter.mp ((common u d _).2 (.inl rfl))).2 hl
      by_cases hr : right u d ∈ F
      · exact inRegion (Finset.mem_inter.mp ((common u d _).2 (.inr rfl))).2 hr
      exact (zero_ne_one ((r.outside ω (initial k) hl hr).symm.trans hd)).elim
  obtain ⟨l, hh, hl, nd, ch, hp⟩ := hpath _ hreach
  simp only [IsExploration, r.sep hδ]
  refine ⟨l, ⟨hh, hl, nd, ch, hp⟩, ?_⟩
  rintro m ⟨mh, ml, mn, mc, _⟩
  exact unique_chain hJ mc ch mn nd (mh.trans hh.symm) (ml.trans hl.symm)

/-! ### Crossing certificates

A certificate for `t` is a face potential whose differences, after adding the boundary
arc from 0 to `t`, vanish wherever the alternating interface current vanishes. The resulting
current must stay inside the support of that interface. Thus `t` is in the source component.
Conversely, if that component ends at `t`, close it by subtracting the boundary arc and
integrate the resulting current.
-/

private def Certificate (J : Current) (c : Fin (n + 3) → V) (t : Fin (n + 3)) : Prop :=
  ∃ p : Site → ℤ, ∀ u d, J u d = 0 → grad p u d + along c (initial t) u d = 0

private lemma Rim.cert_iff (r : Rim F c) {J : Current} (hs : Skew J) {S : Finset V}
    (hc : ∀ u d, J u d ≠ 0 → (step u d ∈ S ↔ u ∈ S)) (h0 : c 0 ∈ S)
    (t : Fin (n + 3)) (hend : c t ∈ S → ∀ u,
      (if u ∈ S then net J u else 0) = pulse (c 0) u - pulse (c t) u) :
    Certificate J c t ↔ c t ∈ S := by
  constructor
  · rintro ⟨p, hp⟩
    let K := grad p + along c (initial t)
    have sk : Skew K := by
      intro u d
      simp only [K, Pi.add_apply]
      rw [grad_skew, along_skew]
      omega
    have h := cancel_net K sk S (fun u d h => hc u d (fun z => h (hp u d z)))
    simp only [K, net_add, grad_net, zero_add, r.net_initial, Finset.sum_sub_distrib,
      sum_pulse, h0, ↓reduceIte] at h
    split at h <;> simp_all only [sub_zero, one_ne_zero]
  · intro ht
    let K : Current := fun u d => if u ∈ S then J u d else 0
    have sk : Skew K := by
      intro u d
      unfold K
      rw [hs]
      by_cases h : J u d = 0
      · simp [h]
      by_cases hu : u ∈ S <;> simp [hc u d h, hu]
    have hk (u : V) : net K u = pulse (c 0) u - pulse (c t) u := by
      rw [← hend ht]
      by_cases h : u ∈ S <;> simp [net, K, h]
    have sk' : Skew (K - along c (initial t)) := by
      intro u d
      simp only [Pi.sub_apply]
      rw [sk, along_skew]
      omega
    obtain ⟨p, heq⟩ := integrate sk' (fun u => by rw [net_sub, hk, r.net_initial, sub_self])
    refine ⟨p, fun u d hd => ?_⟩
    rw [← heq, Pi.sub_apply, Pi.sub_apply, sub_add_cancel]
    simp [K, hd]

private lemma adjacentLR (u : V) (d : D) (h : left u d ≠ right u d) :
    FaceAdjacent (left u d) (right u d) :=
  ⟨h, u, step u d, ⟨d, rfl⟩, (common _ _ _).2 (.inl rfl), (common _ _ _).2 (.inr rfl)⟩

-- Along the boundary the external faces at two consecutive edges coincide or
-- share an entirely external edge. Hence a certificate is constant on these faces.
private lemma Rim.exterior (r : Rim F c) {p : Site → ℤ}
    (he : ∀ u d, left u d ∉ F → right u d ∉ F → p (left u d) = p (right u d)) :
    ∃ z : ℤ, ∀ (i : Fin (n + 3)) d, step (c i) d = c (i + 1) → p (right (c i) d) = z := by
  choose f hf using r.edge
  let s (i) := right (c i) (f i)
  have outF i : s i ∉ F := ((r.boundary _ _).mpr ⟨i, rfl, (hf i).symm⟩).2
  have adj i : s i ∈ incidentSites (c i) ∩ incidentSites (c (i + 1)) := by
    rw [← hf i, common]
    exact .inr rfl
  have next (i) : p (s (i + 1)) = p (s i) := by
    by_cases h : s (i + 1) = s i
    · rw [h]
    obtain ⟨d, hv | hv⟩ := incidentPair (Finset.mem_inter.mp (adj (i + 1))).1
      (Finset.mem_inter.mp (adj i)).2 h
    · exact hv.1 ▸ hv.2 ▸ he (c (i + 1)) d (by rw [hv.1]; apply outF) (by rw [hv.2]; apply outF)
    · have h' := he (c (i + 1)) d (by rw [hv.1]; apply outF) (by rw [hv.2]; apply outF)
      rwa [hv.1, hv.2, eq_comm] at h'
  refine ⟨p (s 0), fun i d hd => ?_⟩
  rw [step_injective _ (hd.trans (hf i).symm)]
  change p (s i) = p (s 0)
  clear hd d
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← Fin.coeSucc_eq_succ, next, ih]

private def Access (δ : ℝ) (F : Finset Site) (c : Fin (n + 3) → V) (lo hi : ℕ)
    (b : Bool) (ω : Site → Bool) (y : Site) :=
  ∃ x, TouchesArc δ n c lo hi x ∧ PathIn FaceAdjacent (fun s => s ∈ F ∧ ω s = b) x y

private lemma Access.extend {lo hi : ℕ} {b : Bool} {ω : Site → Bool} {y z : Site}
    (ha : Access δ F c lo hi b ω y) (he : FaceAdjacent y z) (hz : z ∈ F ∧ ω z = b) :
    Access δ F c lo hi b ω z := by
  obtain ⟨x, hx, h⟩ := ha
  exact ⟨x, hx, h.extend he hz⟩

private def bit (b : Bool) : ℤ := if b then 1 else 0

private lemma bit_inj {b b' : Bool} : bit b = bit b' ↔ b = b' := by
  cases b <;> cases b' <;> simp [bit]

-- On the two arcs of colour b, the initial segment takes the values 1 and 0,
-- respectively. Its value is constant on arcs of the other colour.
private structure Labels (a : Fin (n + 3) → ℤ) (t : Fin (n + 3)) (b : Bool)
    (lo hi lo' hi' : ℕ) (m : ℤ) : Prop where
  first : ∀ i, lo ≤ i.val → i.val < hi → a i = bit b ∧ initial t i = 1
  last : ∀ i, lo' ≤ i.val → i.val < hi' → a i = bit b ∧ initial t i = 0
  cover : ∀ i, a i = bit b → (lo ≤ i.val ∧ i.val < hi) ∨ (lo' ≤ i.val ∧ i.val < hi')
  other : ∀ i, a i ≠ bit b → initial t i = m

variable {a : Fin (n + 3) → ℤ} {t : Fin (n + 3)} {b : Bool} {lo hi lo' hi' : ℕ}
  {m : ℤ} {ω : Site → Bool}

private lemma Rim.on_edge (r : Rim F c) (a : Fin (n + 3) → ℤ) (ω : Site → Bool)
    {i : Fin (n + 3)} {d : D} (hd : step (c i) d = c (i + 1)) :
    flow F c ω a (c i) d = a i - bit (ω (left (c i) d)) := by
  obtain ⟨hl, hr⟩ := (r.boundary _ _).mpr ⟨i, rfl, hd.symm⟩
  simp [flow, grad, dye, hl, hr, bit, r.along_eq a rfl hd.symm, sub_eq_add_neg, add_comm]

private lemma Rim.cert_forbids (r : Rim F c) (hδ : 0 < δ)
    (lab : Labels a t b lo hi lo' hi' m) (h : Certificate (flow F c ω a) c t) :
    ¬ Crossing δ F n c lo hi lo' hi' b ω := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨z, hz⟩ := r.exterior (p := p) (by
    intro u d hl hr
    have he := hp u d (r.outside ω a hl hr)
    rw [r.along_zero _ (by tauto), grad] at he
    omega)
  have edge (s : Site) (hs : ω s = b) (i : Fin (n + 3)) (ha : a i = bit b)
      (he : ∃ v, EdgeSides δ (c i) (c (i + 1)) s v) : p s = z + initial t i := by
    obtain ⟨v, he⟩ := he
    obtain ⟨d, hd⟩ := r.edge i
    rw [← hd, sides hδ] at he
    have hj := hp (c i) d (by rw [r.on_edge _ _ hd, ← he.1, hs, ha, sub_self])
    rw [grad, hz i d hd, ← he.1, r.along_eq _ rfl hd.symm] at hj
    omega
  rintro ⟨l, _, hc, hall, ⟨x, hx, i, il, ih, he⟩, ⟨y, hy, j, jl, jh, he'⟩⟩
  have hfirst := lab.first i il ih
  have hlast := lab.last j jl jh
  have px := edge x (hall x (List.mem_of_head? hx)).2 i hfirst.1 he
  have py := edge y (hall y (List.mem_of_getLast? hy)).2 j hlast.1 he'
  have eq (s v : Site) (h : FaceAdjacent s v) (hs : s ∈ l) (hv : v ∈ l) : p s = p v := by
    obtain ⟨u, d, rfl, rfl⟩ := neighbours h
    obtain ⟨fs, cs⟩ := hall _ hs
    obtain ⟨fv, cv⟩ := hall _ hv
    have ef : left u d ∈ F ↔ right u d ∈ F := iff_of_true fs fv
    have heq := hp u d (by simp [flow, grad, dye, fs, fv, cs, cv, r.along_zero a ef])
    rw [grad, r.along_zero _ ef] at heq
    omega
  have const (q : List Site) (s : Site) (hs : q.head? = some s) (ht : q.getLast? = some y)
      (hq : q.IsChain FaceAdjacent) (hl : q ⊆ l) : p s = p y := by
    induction q generalizing s with
    | nil => contradiction
    | cons u q ih =>
      have hu : u = s := Option.some.inj hs
      subst u
      cases q with
      | nil => exact congrArg p (Option.some.inj ht)
      | cons v q =>
        rw [List.getLast?_cons_cons] at ht
        exact (eq s v hq.rel (hl (by simp)) (hl (by simp))).trans
          (ih v rfl ht hq.tail (fun _ h => hl (List.mem_cons_of_mem _ h)))
  have same := const l x hx hy hc (fun _ h => h)
  rw [hfirst.2] at px
  rw [hlast.2] at py
  omega

-- If the crossing is absent, mark exactly the sites of colour b connected to the
-- first arc. On the second arc none of them is marked. Give the other colour its
-- constant boundary value. Equal colours then give equal values across every edge.
private lemma Rim.cert_of_absent (r : Rim F c) (hδ : 0 < δ)
    (lab : Labels a t b lo hi lo' hi' m) (hn : ¬ Crossing δ F n c lo hi lo' hi' b ω) :
    Certificate (flow F c ω a) c t := by
  classical
  let A := Access δ F c lo hi b ω
  let p (s : Site) : ℤ := if s ∈ F then (if ω s = b then (if A s then 1 else 0) else m) else 0
  have touch (i : Fin (n + 3)) (d : D) (hd : step (c i) d = c (i + 1)) (v w : ℕ)
      (hv : v ≤ i.val) (hw : i.val < w) : TouchesArc δ n c v w (left (c i) d) := by
    refine ⟨i, hv, hw, right (c i) d, ?_⟩
    rw [← hd, sides hδ]
    exact ⟨rfl, rfl⟩
  have onRim (u : V) (d : D) (hl : left u d ∈ F) (hr : right u d ∉ F)
      (hz : flow F c ω a u d = 0) : grad p u d + along c (initial t) u d = 0 := by
    obtain ⟨i, rfl, he⟩ := (r.boundary _ _).1 ⟨hl, hr⟩
    rw [r.on_edge a ω he.symm, sub_eq_zero] at hz
    rw [grad, r.along_eq _ rfl he]
    suffices p (left (c i) d) = initial t i by rw [this]; simp [p, hr]
    by_cases h : ω (left (c i) d) = b
    · rw [h] at hz
      rcases lab.cover i hz with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · have hA : A (left (c i) d) := ⟨_, touch i d he.symm _ _ hv hw, PathIn.start ⟨hl, h⟩⟩
        simp [p, hl, h, hA, (lab.first i hv hw).2]
      · have hA : ¬ A (left (c i) d) := by
          rintro ⟨x, hx, l, hh, ht, nd, ch, hcol⟩
          exact hn ⟨l, nd, ch, hcol, ⟨x, hh, hx⟩, ⟨_, ht, touch i d he.symm _ _ hv hw⟩⟩
        simp [p, hl, h, hA, (lab.last i hv hw).2]
    · have hne : a i ≠ bit b := by rwa [hz, Ne, bit_inj]
      simp [p, hl, h, lab.other i hne]
  refine ⟨p, fun u d hz => ?_⟩
  by_cases hl : left u d ∈ F
  · by_cases hr : right u d ∈ F
    · have ef := iff_of_true hl hr
      rw [flow, Pi.add_apply, Pi.add_apply, r.along_zero _ ef, add_zero, grad, sub_eq_zero] at hz
      have eq : ω (right u d) = ω (left u d) := by
        apply bit_inj.mp
        simpa [dye, bit, hl, hr] using hz
      rw [r.along_zero _ ef, add_zero, grad, sub_eq_zero]
      by_cases h : left u d = right u d
      · rw [h]
      have hadj := adjacentLR u d h
      have hrev : FaceAdjacent (right u d) (left u d) := by
        obtain ⟨hn', v, w, he, h₁, h₂⟩ := hadj
        exact ⟨hn'.symm, v, w, he, h₂, h₁⟩
      by_cases hcol : ω (left u d) = b
      · have hA : A (left u d) ↔ A (right u d) :=
          ⟨fun h => Access.extend h hadj ⟨hr, eq.trans hcol⟩,
           fun h => Access.extend h hrev ⟨hl, hcol⟩⟩
        simp [p, hl, hr, eq, hA]
      · simp [p, hl, hr, eq, hcol]
    · exact onRim u d hl hr hz
  · by_cases hr : right u d ∈ F
    · have h := onRim (step u d) d (by rwa [revLeft]) (by rwa [revRight])
        (by rw [flow_skew, hz, neg_zero])
      rw [grad_skew, along_skew] at h
      omega
    · rw [r.along_zero _ (by tauto), grad]
      simp [p, hl, hr]

private def alternating (i j k : Fin (n + 3)) : Fin (n + 3) → ℤ :=
  initial i - initial j + initial k

private lemma Rim.net_alt (r : Rim F c) (i j k : Fin (n + 3)) (u : V) :
    net (along c (alternating i j k)) u =
      pulse (c 0) u - pulse (c i) u + pulse (c j) u - pulse (c k) u := by
  have he (v w : V) : out c (alternating i j k) v w =
      out c (initial i) v w - out c (initial j) v w + out c (initial k) v w := by
    unfold out
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp [alternating]
  have ha : along c (alternating i j k) =
      along c (initial i) - along c (initial j) + along c (initial k) := by
    funext v d
    simp only [along, he, Pi.add_apply, Pi.sub_apply]
    omega
  rw [ha, net_add, net_sub, r.net_initial, r.net_initial, r.net_initial]
  omega

private lemma mask_pulse (S : Finset V) (u v : V) :
    (if u ∈ S then pulse v u else 0) = if v ∈ S then pulse v u else 0 := by
  by_cases h : v = u
  · rw [h]
  · simp [pulse, h]

-- With four alternating arcs there are two sources and two sinks. The component
-- reached from the first source cannot include the other source (no entry).
-- Summing divergence over this component shows it contains precisely one sink.
private lemma duality (r : Rim F c) (hδ : 0 < δ) (i j k : Fin (n + 3))
    (hi : 0 < i.val) (hj : i.val < j.val) (hk : j.val < k.val)
    (h0 : AdmissibleMark F (c 0)) (h₁ : AdmissibleMark F (c i))
    (h₂ : AdmissibleMark F (c j)) (h₃ : AdmissibleMark F (c k)) (ω : Site → Bool) :
    Crossing δ F n c 0 i.val j.val k.val true ω ↔
      ¬ Crossing δ F n c i.val j.val k.val (n + 3) false ω := by
  let a := alternating i j k
  have ha (x) : a x = 0 ∨ a x = 1 := by
    simp only [a, alternating, Pi.add_apply, Pi.sub_apply, initial]
    split_ifs <;> omega
  have black : Labels a i true 0 i.val j.val k.val 0 := by
    constructor <;> intro x <;>
      simp only [a, alternating, Pi.add_apply, Pi.sub_apply, initial, bit, ↓reduceIte] <;>
      split_ifs <;> omega
  have white : Labels a k false i.val j.val k.val (n + 3) 1 := by
    constructor <;> intro x <;>
      simp only [a, alternating, Pi.add_apply, Pi.sub_apply, initial, bit, Bool.false_eq_true,
        ↓reduceIte] <;> split_ifs <;> omega
  let J := flow F c ω a
  have hs : Skew J := flow_skew ω a
  have hJ : Routed J := by
    refine r.routed ω ha fun u hu => ?_
    by_cases hu₀ : c 0 = u
    · exact hu₀ ▸ h0
    by_cases hu₁ : c i = u
    · exact hu₁ ▸ h₁
    by_cases hu₂ : c j = u
    · exact hu₂ ▸ h₂
    by_cases hu₃ : c k = u
    · exact hu₃ ▸ h₃
    simp [a, r.net_alt, pulse, hu₀, hu₁, hu₂, hu₃] at hu
  have hn (u : V) : net J u = pulse (c 0) u - pulse (c i) u + pulse (c j) u - pulse (c k) u := by
    unfold J a
    rw [flow_net, r.net_alt]
  have src : net J (c 0) = 1 := by
    simp only [hn, pulse, r.inj.eq_iff, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  have src' : net J (c j) = 1 := by
    simp only [hn, pulse, r.inj.eq_iff, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  obtain ⟨S, hS⟩ := r.component ω a (c 0)
  have hstart : c 0 ∈ S := (hS _).2 .refl
  have hout : c j ∉ S := by
    intro h
    have he : (0 : Fin (n + 3)) = j := r.inj (hJ.no_entry hs ((hS _).1 h) src')
    rw [Fin.ext_iff, Fin.val_zero] at he
    omega
  have hc := closed_component hJ hs src hS
  have one := cancel_net J hs S hc
  simp only [hn, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_pulse, hstart, hout,
    ↓reduceIte] at one
  have alt : c i ∈ S ↔ c k ∉ S := by split_ifs at one <;> first | omega | tauto
  have mask (u : V) : (if u ∈ S then net J u else 0) = pulse (c 0) u -
      (if c i ∈ S then pulse (c i) u else 0) - (if c k ∈ S then pulse (c k) u else 0) := by
    have a₀ := mask_pulse S u (c 0)
    have a₁ := mask_pulse S u (c i)
    have a₂ := mask_pulse S u (c j)
    have a₃ := mask_pulse S u (c k)
    simp only [hstart, hout, ↓reduceIte] at a₀ a₂
    rw [hn, ← a₁, ← a₃]
    by_cases h : u ∈ S <;> simp only [h, ↓reduceIte] at a₀ a₂ ⊢ <;> omega
  have cb : ¬ Crossing δ F n c 0 i.val j.val k.val true ω ↔ c i ∈ S := by
    refine Iff.trans ⟨r.cert_of_absent hδ black, r.cert_forbids hδ black⟩
      (r.cert_iff hs hc hstart i fun h u => ?_)
    simp [mask, h, alt.mp h]
  have cw : ¬ Crossing δ F n c i.val j.val k.val (n + 3) false ω ↔ c k ∈ S := by
    refine Iff.trans ⟨r.cert_of_absent hδ white, r.cert_forbids hδ white⟩
      (r.cert_iff hs hc hstart k fun h u => ?_)
    have hi' : c i ∉ S := fun he => alt.mp he h
    simp [mask, hi', h]
  exact not_iff_not.mp (cb.trans (alt.trans (not_congr cw.symm)))

/-! ### The product law -/

private noncomputable def coin := StatMech.bernoulliMeasure (1 / 2) (by norm_num)

private lemma fair (b : Bool) : coin {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [coin]

private lemma coin_swap : Measure.map Bool.not coin = coin := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable Bool.not) (measurableSet_singleton _)]
  have he : Bool.not ⁻¹' {b} = {!b} := by
    ext x
    cases b <;> cases x <;> simp
  rw [he, fair, fair]

/-- Critical triangular-lattice site percolation and its exploration interface.
The sites embedded by `sitePoint 1` are `ℤ + exp(iπ/3)ℤ`; their dual faces are `hexagon`.
Under `criticalLaw`, site (equivalently face) colors are independent, with each color having
probability `1/2`. The law is invariant under exchanging the colors. In a hexagonal Jordan
domain, a black crossing between opposite arcs is complementary to a white crossing between
the other two arcs. For every coloring and two distinct admissible boundary tips, Dobrushin
boundary conditions determine a unique simple path from the first mark to the second,
keeping black faces on the right and white faces on the left.

The standard discrete-domain conditions are explicit: positive mesh, finitely many nonempty
faces, simple connectivity, an entire simple counterclockwise boundary cycle, distinct marked
tips incident to one interior face, and prescribed exterior colors along the two arcs. The tip
condition supplies the discrete endpoint admissibility omitted by the terse formulation.
Prescribing exterior sides edge by edge covers boundary contacts without requiring one exterior
face to have conflicting colors.
Four cyclically ordered distinct admissible tips specify the complementary crossing arcs;
this excludes an arc junction lying between two differently colored interior faces.

Source: S. Smirnov, *Critical percolation in the plane: conformal invariance, Cardy's formula,
scaling limits*, C. R. Acad. Sci. Paris Sér. I Math. 333 (2001), 239–244,
https://doi.org/10.1016/S0764-4442(01)01991-7.

Source: W. Werner, *Lectures on two-dimensional critical percolation*, IAS/Park City Math. Ser. 16,
AMS (2009), §1.2, https://doi.org/10.1090/pcms/016. -/
public theorem criticalSitePercolation_exploration :
    iIndepFun (fun s ω => ω s) criticalLaw ∧
    (∀ (s : Site) (b : Bool), criticalLaw {ω | ω s = b} = (1 / 2 : ℝ≥0∞)) ∧
    Measure.map swapColors criticalLaw = criticalLaw ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (F : Finset Site) (n : ℕ)
      (c : Fin (n + 3) → HoneycombVertex), ValidDomain δ F n c →
      (∀ i j k : Fin (n + 3), 0 < i.val → i.val < j.val → j.val < k.val →
        AdmissibleMark F (c 0) → AdmissibleMark F (c i) →
        AdmissibleMark F (c j) → AdmissibleMark F (c k) →
        ∀ ω : StatMech.ConfigSpace Site,
          Crossing δ F n c 0 i.val j.val k.val true ω ↔
          ¬ Crossing δ F n c i.val j.val k.val (n + 3) false ω) ∧
      (∀ k : Fin (n + 3), k ≠ 0 → AdmissibleMark F (c 0) →
        AdmissibleMark F (c k) → ∀ ω : StatMech.ConfigSpace Site,
        ∃! γ : List HoneycombVertex, IsExploration δ F n c k ω γ)) := by
  have : IsProbabilityMeasure coin := by unfold coin; infer_instance
  let μ := fun _ : Site => coin
  refine ⟨?_, ?_, ?_, fun δ hδ F n c hc => ?_⟩
  · exact iIndepFun_infinitePi (P := μ) (X := fun _ x => x) (fun _ => measurable_id)
  · intro s b
    change Measure.infinitePi μ ((fun ω => ω s) ⁻¹' {b}) = _
    rw [← Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton _),
      Measure.infinitePi_map_eval]
    exact fair b
  · change Measure.map (fun ω i => !(ω i)) (Measure.infinitePi μ) = Measure.infinitePi μ
    rw [Measure.infinitePi_map_pi μ (f := fun _ => Bool.not)
      (fun _ => measurable_of_countable _)]
    simp only [μ, coin_swap]
  · exact ⟨duality (rim hδ hc) hδ, explore (rim hδ hc) hδ⟩

end MathlibExt.Probability.CriticalSitePercolationExplorationWanted
