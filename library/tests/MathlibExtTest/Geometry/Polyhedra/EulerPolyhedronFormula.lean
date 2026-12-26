/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Polyhedra.EulerPolyhedronFormula
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euler count in edge-count form and subdivided-facet regression

The first example applies the theorem to abstract cellulation data and solves for the number of
edges without using truncated natural-number subtraction. The second constructs a concrete
cellulation of a square pyramid whose square base `[0, 1] × [0, 1] × {0}` is split along a
diagonal into two coplanar triangular cells (`V = 5`, `E = 9`, `F = 6`), verifies every premise
from the fixture, and applies `MetaMathlibExt.euler_polyhedron_formula`.
-/

example
    {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    (P : Set (EuclideanSpace Real (Fin 3)))
    (emb : V → EuclideanSpace Real (Fin 3))
    (hemb : Function.Injective emb)
    (hP : P = convexHull Real (Set.range emb))
    (hinterior : (interior P).Nonempty)
    (edgeEndpoints : E → V × V)
    (hEdge : ∀ e, segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆ P)
    (hEdge_ne : ∀ e, (edgeEndpoints e).1 ≠ (edgeEndpoints e).2)
    (hEdge_atomic : ∀ (e : E) (v : V),
      emb v ∈ segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) →
      v = (edgeEndpoints e).1 ∨ v = (edgeEndpoints e).2)
    (hEdge_inter : ∀ e₁ e₂, e₁ ≠ e₂ → ∀ x,
      x ∈ segment Real (emb (edgeEndpoints e₁).1) (emb (edgeEndpoints e₁).2) →
      x ∈ segment Real (emb (edgeEndpoints e₂).1) (emb (edgeEndpoints e₂).2) →
      ∃ v : V, emb v = x ∧
        (v = (edgeEndpoints e₁).1 ∨ v = (edgeEndpoints e₁).2) ∧
        (v = (edgeEndpoints e₂).1 ∨ v = (edgeEndpoints e₂).2))
    (faceVertices : F → Finset V)
    (hFace : ∀ f, convexHull Real (emb '' ↑(faceVertices f)) ⊆ P)
    (hFace_card : ∀ f, 3 ≤ (faceVertices f).card)
    (hVert_edge : ∀ v, ∃ e, (edgeEndpoints e).1 = v ∨ (edgeEndpoints e).2 = v)
    (hFace_bdry : ∀ f, convexHull Real (emb '' ↑(faceVertices f)) ∩ interior P = ∅)
    (hFace_dim : ∀ f, Module.finrank Real
      (affineSpan Real (convexHull Real (emb '' ↑(faceVertices f)))).direction = 2)
    (hFace_cover : frontier P ⊆
      Set.iUnion (fun f => convexHull Real (emb '' ↑(faceVertices f))))
    (hEdge_two_faces : ∀ e, ∃ f₁ f₂, f₁ ≠ f₂ ∧
      (edgeEndpoints e).1 ∈ faceVertices f₁ ∧
      (edgeEndpoints e).2 ∈ faceVertices f₁ ∧
      segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f₁)) ∧
      (edgeEndpoints e).1 ∈ faceVertices f₂ ∧
      (edgeEndpoints e).2 ∈ faceVertices f₂ ∧
      segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f₂)) ∧
      ∀ f, ((edgeEndpoints e).1 ∈ faceVertices f ∧
        (edgeEndpoints e).2 ∈ faceVertices f ∧
        segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
          convexHull Real (emb '' ↑(faceVertices f))) → f = f₁ ∨ f = f₂)
    (hEdge_no_rev : ∀ e₁ e₂, (edgeEndpoints e₁ = edgeEndpoints e₂ ∨
      ((edgeEndpoints e₁).1 = (edgeEndpoints e₂).2 ∧
       (edgeEndpoints e₁).2 = (edgeEndpoints e₂).1)) → e₁ = e₂)
    (hEdge_complete : ∀ v₁ v₂ : V, v₁ ≠ v₂ →
      segment Real (emb v₁) (emb v₂) ⊆ P →
      segment Real (emb v₁) (emb v₂) ∩ interior P = ∅ →
      (∀ v : V, emb v ∈ segment Real (emb v₁) (emb v₂) → v = v₁ ∨ v = v₂) →
      (∃ f₁ f₂ : F,
        f₁ ≠ f₂ ∧ v₁ ∈ faceVertices f₁ ∧ v₂ ∈ faceVertices f₁ ∧
        segment Real (emb v₁) (emb v₂) ⊆
          convexHull Real (emb '' ↑(faceVertices f₁)) ∧
        v₁ ∈ faceVertices f₂ ∧ v₂ ∈ faceVertices f₂ ∧
        segment Real (emb v₁) (emb v₂) ⊆
          convexHull Real (emb '' ↑(faceVertices f₂)) ∧
        ∀ f : F, (v₁ ∈ faceVertices f ∧ v₂ ∈ faceVertices f ∧
          segment Real (emb v₁) (emb v₂) ⊆
            convexHull Real (emb '' ↑(faceVertices f))) → f = f₁ ∨ f = f₂) →
      ∃ e : E, edgeEndpoints e = (v₁, v₂) ∨ edgeEndpoints e = (v₂, v₁))
    (hFace_incomparable :
      ∀ f₁ f₂, f₁ ≠ f₂ → ¬ (faceVertices f₁ ⊆ faceVertices f₂))
    (hFace_inter : ∀ f₁ f₂, f₁ ≠ f₂ → ∀ x,
      x ∈ convexHull Real (emb '' ↑(faceVertices f₁)) →
      x ∈ convexHull Real (emb '' ↑(faceVertices f₂)) →
      (∃ v, emb v = x) ∨
        (∃ e, x ∈ segment Real (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2)))
    (hFace_boundary : ∀ f, ∀ v ∈ faceVertices f, ∃ e₁ e₂, e₁ ≠ e₂ ∧
      ((edgeEndpoints e₁).1 = v ∨ (edgeEndpoints e₁).2 = v) ∧
      ((edgeEndpoints e₂).1 = v ∨ (edgeEndpoints e₂).2 = v) ∧
      segment Real (emb (edgeEndpoints e₁).1) (emb (edgeEndpoints e₁).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f)) ∧
      segment Real (emb (edgeEndpoints e₂).1) (emb (edgeEndpoints e₂).2) ⊆
        convexHull Real (emb '' ↑(faceVertices f)))
    : (Fintype.card E : ℤ) + 2 = Fintype.card V + Fintype.card F := by
  have h := MetaMathlibExt.euler_polyhedron_formula P emb hemb hP hinterior edgeEndpoints hEdge
    hEdge_ne hEdge_atomic hEdge_inter faceVertices hFace hFace_card hVert_edge hFace_bdry
    hFace_dim hFace_cover hEdge_two_faces hEdge_no_rev hEdge_complete hFace_incomparable
    hFace_inter hFace_boundary
  omega

namespace SubdividedPyramidRegression

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def pt (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] private lemma pt_zero (x y z : ℝ) : pt x y z 0 = x := rfl
@[simp] private lemma pt_one (x y z : ℝ) : pt x y z 1 = y := rfl
@[simp] private lemma pt_two (x y z : ℝ) : pt x y z 2 = z := rfl

private def emb : Fin 5 → E3
  | 0 => pt 0 0 0
  | 1 => pt 1 0 0
  | 2 => pt 1 1 0
  | 3 => pt 0 1 0
  | 4 => pt 0 0 1

-- Edge 4 is the diagonal `(0, 0, 0)-(1, 1, 0)` splitting the square base `z = 0` into the two
-- coplanar triangular cells `faceVertices 0 = {0, 1, 2}` and `faceVertices 1 = {0, 2, 3}`.
private def edgeEndpoints : Fin 9 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 0)
  | 4 => (0, 2)
  | 5 => (0, 4)
  | 6 => (1, 4)
  | 7 => (2, 4)
  | 8 => (3, 4)

private def faceVertices : Fin 6 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {0, 2, 3}
  | 2 => {0, 1, 4}
  | 3 => {0, 3, 4}
  | 4 => {1, 2, 4}
  | 5 => {2, 3, 4}

private def P : Set E3 :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 2 ≤ 1 ∧ p 1 + p 2 ≤ 1}

private def U : Set E3 :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ p 0 + p 2 < 1 ∧ p 1 + p 2 < 1}

private lemma emb_injective : Function.Injective emb := by
  intro a b h
  have h0 : emb a 0 = emb b 0 := congrArg (fun p => p 0) h
  have h1 : emb a 1 = emb b 1 := congrArg (fun p => p 1) h
  have h2 : emb a 2 = emb b 2 := congrArg (fun p => p 2) h
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (simp only [emb, pt_zero, pt_one, pt_two] at h0 h1 h2; linarith)

private lemma convex_P : Convex ℝ P := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp0, hp1, hp2, hp02, hp12⟩
  rcases hq with ⟨hq0, hq1, hq2, hq02, hq12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ a * p 0 + b * q 0; nlinarith
  · show 0 ≤ a * p 1 + b * q 1; nlinarith
  · show 0 ≤ a * p 2 + b * q 2; nlinarith
  · show (a * p 0 + b * q 0) + (a * p 2 + b * q 2) ≤ 1; nlinarith
  · show (a * p 1 + b * q 1) + (a * p 2 + b * q 2) ≤ 1; nlinarith

private lemma isClosed_P : IsClosed P := by
  have c0 : Continuous (fun p : E3 => p 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have c1 : Continuous (fun p : E3 => p 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
  have c2 : Continuous (fun p : E3 => p 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (isClosed_le continuous_const c0).inter <|
    (isClosed_le continuous_const c1).inter <|
    (isClosed_le continuous_const c2).inter <|
    (isClosed_le (c0.add c2) continuous_const).inter <|
    (isClosed_le (c1.add c2) continuous_const)

private lemma isOpen_U : IsOpen U := by
  have c0 : Continuous (fun p : E3 => p 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have c1 : Continuous (fun p : E3 => p 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
  have c2 : Continuous (fun p : E3 => p 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (isOpen_lt continuous_const c0).inter <|
    (isOpen_lt continuous_const c1).inter <|
    (isOpen_lt continuous_const c2).inter <|
    (isOpen_lt (c0.add c2) continuous_const).inter <|
    (isOpen_lt (c1.add c2) continuous_const)

private lemma mem_P_emb (v : Fin 5) : emb v ∈ P := by
  fin_cases v <;> norm_num [P, emb]

private lemma mem_convexHull_of_weights {s : Set E3} {w : Fin 5 → ℝ} {p : E3}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsupp : ∀ i, w i ≠ 0 → emb i ∈ s)
    (hp : ∑ i, w i • emb i = p) : p ∈ convexHull ℝ s := by
  rw [← hp]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i = 1 := by
    rw [← hw1]
    exact Finset.sum_filter_ne_zero (s := Finset.univ)
  have hvec : ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), w i • emb i = ∑ i, w i • emb i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_)
    have : w i = 0 := by simpa using hi
    simp [this]
  rw [← hvec]
  exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hsum
    (fun i hi => subset_convexHull ℝ s (hsupp i (Finset.mem_filter.mp hi).2))

private lemma sum_weights_eq (w0 w1 w2 w3 w4 : ℝ) (p : E3)
    (h0 : w1 + w2 = p 0) (h1 : w2 + w3 = p 1) (h2 : w4 = p 2) :
    ∑ i : Fin 5, ![w0, w1, w2, w3, w4] i • emb i = p := by
  ext j
  fin_cases j
  · simpa [Fin.sum_univ_five, emb, pt] using h0
  · simpa [Fin.sum_univ_five, emb, pt] using h1
  · simpa [Fin.sum_univ_five, emb, pt] using h2

private lemma P_eq_convexHull : P = convexHull ℝ (Set.range emb) := by
  apply Set.Subset.antisymm
  · intro p ⟨hp0, hp1, hp2, hp02, hp12⟩
    by_cases hxy : p 0 ≤ p 1
    · refine mem_convexHull_of_weights (w := ![1 - p 1 - p 2, 0, p 0, p 1 - p 0, p 2])
        ?_ ?_ (fun i _ => Set.mem_range_self i)
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) rfl)
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]; ring
    · refine mem_convexHull_of_weights (w := ![1 - p 0 - p 2, p 0 - p 1, p 1, 0, p 2])
        ?_ ?_ (fun i _ => Set.mem_range_self i)
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) rfl)
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]; ring
  · refine convexHull_min ?_ convex_P
    rintro _ ⟨v, rfl⟩
    exact mem_P_emb v

private lemma interior_P_eq_U : interior P = U := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hpt (a b c : ℝ) (h : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) < ε) :
        p + pt a b c ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
      simpa [Fin.sum_univ_three, pt, Real.norm_eq_abs, sq_abs] using h
    have hhalf : Real.sqrt ((ε / 2) ^ 2) < ε := by
      rw [Real.sqrt_sq (by linarith)]; linarith
    have hneg0 := (hpt (-(ε / 2)) 0 0 (by simpa using hhalf)).1
    have hneg1 := (hpt 0 (-(ε / 2)) 0 (by simpa using hhalf)).2.1
    have hneg2 := (hpt 0 0 (-(ε / 2)) (by simpa using hhalf)).2.2.1
    have hpos0 := (hpt (ε / 2) 0 0 (by simpa using hhalf)).2.2.2.1
    have hpos1 := (hpt 0 (ε / 2) 0 (by simpa using hhalf)).2.2.2.2
    simp only [PiLp.add_apply, pt_zero, pt_one, pt_two] at hneg0 hneg1 hneg2 hpos0 hpos1
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · refine interior_maximal (fun p ⟨h0, h1, h2, h02, h12⟩ =>
      ⟨h0.le, h1.le, h2.le, h02.le, h12.le⟩) isOpen_U

private lemma interior_P_nonempty : (interior P).Nonempty := by
  rw [interior_P_eq_U]
  exact ⟨pt (1 / 4) (1 / 4) (1 / 4), by norm_num [U]⟩

private def faceRegion : Fin 6 → Set E3
  | 0 => {p | p 2 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1}
  | 1 => {p | p 2 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1}
  | 2 => {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 0 + p 2 ≤ 1}
  | 3 => {p | p 0 = 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 1 + p 2 ≤ 1}
  | 4 => {p | p 0 + p 2 = 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ 0 ≤ p 2}
  | 5 => {p | p 1 + p 2 = 1 ∧ 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ 0 ≤ p 2}

private lemma convex_faceRegion (f : Fin 6) : Convex ℝ (faceRegion f) := by
  fin_cases f <;>
  · intro p hp q hq a b ha hb hab
    rcases hp with ⟨hp1, hp2, hp3, hp4⟩
    rcases hq with ⟨hq1, hq2, hq3, hq4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith

private lemma face_eq_faceRegion (f : Fin 6) :
    convexHull ℝ (emb '' ↑(faceVertices f)) = faceRegion f := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_faceRegion f)
    rintro _ ⟨v, hv, rfl⟩
    fin_cases f <;> fin_cases v <;> simp_all [faceVertices, faceRegion, emb]
  · fin_cases f
    · intro p ⟨h2, h1, h10, h01⟩
      refine mem_convexHull_of_weights (w := ![1 - p 0, p 0 - p 1, p 1, 0, 0]) ?_ ?_ ?_
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) (by linarith))
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]
      · intro i hi; fin_cases i <;> simp_all [faceVertices]
    · intro p ⟨h2, h0, h01, h11⟩
      refine mem_convexHull_of_weights (w := ![1 - p 1, 0, p 0, p 1 - p 0, 0]) ?_ ?_ ?_
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) (by linarith))
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]
      · intro i hi; fin_cases i <;> simp_all [faceVertices]
    · intro p ⟨h1, h0, h2, h02⟩
      refine mem_convexHull_of_weights (w := ![1 - p 0 - p 2, p 0, 0, 0, p 2]) ?_ ?_ ?_
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) rfl)
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]; ring
      · intro i hi; fin_cases i <;> simp_all [faceVertices]
    · intro p ⟨h0, h1, h2, h12⟩
      refine mem_convexHull_of_weights (w := ![1 - p 1 - p 2, 0, 0, p 1, p 2]) ?_ ?_ ?_
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) rfl)
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]; ring
      · intro i hi; fin_cases i <;> simp_all [faceVertices]
    · intro p ⟨h02, h1, h10, h2⟩
      refine mem_convexHull_of_weights (w := ![0, p 0 - p 1, p 1, 0, p 2]) ?_ ?_ ?_
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) rfl)
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]; linarith
      · intro i hi; fin_cases i <;> simp_all [faceVertices]
    · intro p ⟨h12, h0, h01, h2⟩
      refine mem_convexHull_of_weights (w := ![0, 0, p 0, p 1 - p 0, p 2]) ?_ ?_ ?_
        (sum_weights_eq _ _ _ _ _ p (by linarith) (by linarith) rfl)
      · intro i; fin_cases i <;> dsimp <;> linarith
      · simp [Fin.sum_univ_five]; linarith
      · intro i hi; fin_cases i <;> simp_all [faceVertices]

private lemma mem_segment_coords {a b x : E3} :
    x ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      x 0 = (1 - t) * a 0 + t * b 0 ∧
      x 1 = (1 - t) * a 1 + t * b 1 ∧
      x 2 = (1 - t) * a 2 + t * b 2 := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨t, ht0, ht1, by simp, by simp, by simp⟩
  · rintro ⟨t, ht0, ht1, h0, h1, h2⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext j; fin_cases j <;> simp [h0, h1, h2]

private lemma edge_subset_face {e : Fin 9} {f : Fin 6}
    (h1 : (edgeEndpoints e).1 ∈ faceVertices f) (h2 : (edgeEndpoints e).2 ∈ faceVertices f) :
    segment ℝ (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2) ⊆
      convexHull ℝ (emb '' ↑(faceVertices f)) :=
  (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Set.mem_image_of_mem emb h1))
    (subset_convexHull ℝ _ (Set.mem_image_of_mem emb h2))

private lemma finrank_triangle {u v w : E3}
    (hlin : ∀ c₁ c₂ : ℝ, c₁ • (v - u) + c₂ • (w - u) = 0 → c₁ = 0 ∧ c₂ = 0) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ ({u, v, w} : Set E3))).direction = 2 := by
  rw [affineSpan_convexHull]
  have hrange : ({u, v, w} : Set E3) = Set.range ![u, v, w] := by
    ext x
    simp
    tauto
  rw [hrange, direction_affineSpan]
  have hind : AffineIndependent ℝ ![u, v, w] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![u, v, w] (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g ⟨1, by decide⟩ • (v - u) + g ⟨2, by decide⟩ • (w - u) = 0 := by
      have hsub : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hsub, Finset.sum_pair (by decide)] at hg
      simpa [vsub_eq_sub] using hg
    obtain ⟨h1, h2⟩ := hlin _ _ hsum
    intro ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact h1
    · exact h2
  have hcard := hind.finrank_vectorSpan (Fintype.card_fin 3)
  simpa using hcard

private lemma finrank_face_triple (a b c : Fin 5)
    (hlin : ∀ c₁ c₂ : ℝ, c₁ • (emb b - emb a) + c₂ • (emb c - emb a) = 0 → c₁ = 0 ∧ c₂ = 0) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (emb '' ↑({a, b, c} : Finset (Fin 5))))).direction =
      2 := by
  have hset : emb '' ↑({a, b, c} : Finset (Fin 5)) = {emb a, emb b, emb c} := by
    ext x
    simp
  rw [hset]
  exact finrank_triangle hlin

private lemma hFace_dim_aux (f : Fin 6) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (emb '' ↑(faceVertices f)))).direction = 2 := by
  fin_cases f <;>
  · dsimp [faceVertices]
    refine finrank_face_triple _ _ _ (fun c₁ c₂ hc => ?_)
    have h0 := congrArg (fun p : E3 => p 0) hc
    have h1 := congrArg (fun p : E3 => p 1) hc
    have h2 := congrArg (fun p : E3 => p 2) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, emb, pt_zero, pt_one, pt_two] at h0 h1 h2
    exact ⟨by linarith, by linarith⟩

private lemma hEdge_atomic_aux (e : Fin 9) (v : Fin 5)
    (hv : emb v ∈ segment ℝ (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2)) :
    v = (edgeEndpoints e).1 ∨ v = (edgeEndpoints e).2 := by
  rw [mem_segment_coords] at hv
  rcases hv with ⟨t, ht0, ht1, h0, h1, h2⟩
  fin_cases e <;> fin_cases v <;>
    simp [edgeEndpoints, emb] at h0 h1 h2 ⊢ <;> linarith

private lemma hEdge_inter_aux (e₁ e₂ : Fin 9) (hne : e₁ ≠ e₂) (x : E3)
    (hx₁ : x ∈ segment ℝ (emb (edgeEndpoints e₁).1) (emb (edgeEndpoints e₁).2))
    (hx₂ : x ∈ segment ℝ (emb (edgeEndpoints e₂).1) (emb (edgeEndpoints e₂).2)) :
    ∃ v : Fin 5, emb v = x ∧
      (v = (edgeEndpoints e₁).1 ∨ v = (edgeEndpoints e₁).2) ∧
      (v = (edgeEndpoints e₂).1 ∨ v = (edgeEndpoints e₂).2) := by
  rw [mem_segment_coords] at hx₁ hx₂
  rcases hx₁ with ⟨s, hs0, hs1, h10, h11, h12⟩
  rcases hx₂ with ⟨t, ht0, ht1, h20, h21, h22⟩
  fin_cases e₁ <;> fin_cases e₂ <;> first
    | exact (hne rfl).elim
    | (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two] at h10 h11 h12 h20 h21 h22;
       first
       | linarith
       | (refine ⟨0, ?_, by decide, by decide⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (refine ⟨1, ?_, by decide, by decide⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (refine ⟨2, ?_, by decide, by decide⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (refine ⟨3, ?_, by decide, by decide⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (refine ⟨4, ?_, by decide, by decide⟩; ext j; fin_cases j <;> simp [emb] <;> linarith))

private lemma hFace_inter_aux (f₁ f₂ : Fin 6) (hne : f₁ ≠ f₂) (x : E3)
    (hx₁ : x ∈ convexHull ℝ (emb '' ↑(faceVertices f₁)))
    (hx₂ : x ∈ convexHull ℝ (emb '' ↑(faceVertices f₂))) :
    (∃ v : Fin 5, emb v = x) ∨
      (∃ e : Fin 9, x ∈ segment ℝ (emb (edgeEndpoints e).1) (emb (edgeEndpoints e).2)) := by
  rw [face_eq_faceRegion] at hx₁ hx₂
  have hseg (e : Fin 9) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
      (h0 : x 0 = (1 - t) * emb (edgeEndpoints e).1 0 + t * emb (edgeEndpoints e).2 0)
      (h1 : x 1 = (1 - t) * emb (edgeEndpoints e).1 1 + t * emb (edgeEndpoints e).2 1)
      (h2 : x 2 = (1 - t) * emb (edgeEndpoints e).1 2 + t * emb (edgeEndpoints e).2 2) :
      (∃ v : Fin 5, emb v = x) ∨
        (∃ e' : Fin 9, x ∈ segment ℝ (emb (edgeEndpoints e').1) (emb (edgeEndpoints e').2)) :=
    Or.inr ⟨e, mem_segment_coords.mpr ⟨t, ht0, ht1, h0, h1, h2⟩⟩
  fin_cases f₁ <;> fin_cases f₂
  all_goals first
    | exact (hne rfl).elim
    | (rcases hx₁ with ⟨a1, a2, a3, a4⟩; rcases hx₂ with ⟨b1, b2, b3, b4⟩;
       first
       | (left; refine ⟨0, ?_⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (left; refine ⟨2, ?_⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (left; refine ⟨4, ?_⟩; ext j; fin_cases j <;> simp [emb] <;> linarith)
       | (refine hseg 0 (x 0) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 1 (x 1) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 2 (1 - x 0) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 3 (1 - x 1) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 4 (x 0) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 5 (x 2) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 6 (x 2) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 7 (x 2) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith))
       | (refine hseg 8 (x 2) ?_ ?_ ?_ ?_ ?_ <;>
           (simp only [edgeEndpoints, emb, pt_zero, pt_one, pt_two]; linarith)))

example : (Fintype.card (Fin 5) : ℤ) - (Fintype.card (Fin 9) : ℤ) +
    (Fintype.card (Fin 6) : ℤ) = 2 := by
  refine MetaMathlibExt.euler_polyhedron_formula P emb emb_injective P_eq_convexHull
    interior_P_nonempty edgeEndpoints ?_ ?_ hEdge_atomic_aux hEdge_inter_aux
    faceVertices ?_ ?_ ?_ ?_ hFace_dim_aux ?_ ?_ ?_ ?_ ?_ hFace_inter_aux ?_
  · -- hEdge
    intro e
    exact convex_P.segment_subset (mem_P_emb _) (mem_P_emb _)
  · -- hEdge_ne
    decide
  · -- hFace
    intro f
    rw [P_eq_convexHull]
    exact convexHull_mono (by rintro _ ⟨v, _, rfl⟩; exact Set.mem_range_self v)
  · -- hFace_card
    decide
  · -- hVert_edge
    decide
  · -- hFace_bdry
    intro f
    rw [face_eq_faceRegion, interior_P_eq_U, Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hpF, hpU⟩
    rcases hpU with ⟨u0, u1, u2, u02, u12⟩
    fin_cases f <;> rcases hpF with ⟨a1, a2, a3, a4⟩ <;> linarith
  · -- hFace_cover
    intro p hp
    rw [isClosed_P.frontier_eq, interior_P_eq_U] at hp
    rcases hp with ⟨⟨p0, p1, p2, p02, p12⟩, hnotU⟩
    have hbdry : p 0 = 0 ∨ p 1 = 0 ∨ p 2 = 0 ∨ p 0 + p 2 = 1 ∨ p 1 + p 2 = 1 := by
      by_contra h
      push Not at h
      exact hnotU ⟨lt_of_le_of_ne p0 (Ne.symm h.1), lt_of_le_of_ne p1 (Ne.symm h.2.1),
        lt_of_le_of_ne p2 (Ne.symm h.2.2.1), lt_of_le_of_ne p02 h.2.2.2.1,
        lt_of_le_of_ne p12 h.2.2.2.2⟩
    rw [Set.mem_iUnion]
    rcases hbdry with h0 | h1 | h2 | h02 | h12
    · exact ⟨3, by rw [face_eq_faceRegion]; exact ⟨h0, p1, p2, p12⟩⟩
    · exact ⟨2, by rw [face_eq_faceRegion]; exact ⟨h1, p0, p2, p02⟩⟩
    · by_cases h10 : p 1 ≤ p 0
      · exact ⟨0, by rw [face_eq_faceRegion]; exact ⟨h2, p1, h10, by linarith⟩⟩
      · exact ⟨1, by rw [face_eq_faceRegion]; exact ⟨h2, p0, by linarith, by linarith⟩⟩
    · exact ⟨4, by rw [face_eq_faceRegion]; exact ⟨h02, p1, by linarith, p2⟩⟩
    · exact ⟨5, by rw [face_eq_faceRegion]; exact ⟨h12, p0, by linarith, p2⟩⟩
  · -- hEdge_two_faces
    intro e
    have hcomb : ∃ f₁ f₂ : Fin 6, f₁ ≠ f₂ ∧
        (edgeEndpoints e).1 ∈ faceVertices f₁ ∧ (edgeEndpoints e).2 ∈ faceVertices f₁ ∧
        (edgeEndpoints e).1 ∈ faceVertices f₂ ∧ (edgeEndpoints e).2 ∈ faceVertices f₂ ∧
        ∀ f : Fin 6, (edgeEndpoints e).1 ∈ faceVertices f ∧
          (edgeEndpoints e).2 ∈ faceVertices f → f = f₁ ∨ f = f₂ := by
      revert e; decide
    obtain ⟨f₁, f₂, hne, h11, h12, h21, h22, huniq⟩ := hcomb
    exact ⟨f₁, f₂, hne, h11, h12, edge_subset_face h11 h12, h21, h22, edge_subset_face h21 h22,
      fun f ⟨hf1, hf2, _⟩ => huniq f ⟨hf1, hf2⟩⟩
  · -- hEdge_no_rev
    decide
  · -- hEdge_complete
    intro v₁ v₂ hne _ _ _ ⟨f₁, f₂, hfne, h11, h12, _, h21, h22, _, _⟩
    have hcomb : ∀ v₁ v₂ : Fin 5, v₁ ≠ v₂ →
        (∃ f₁ f₂ : Fin 6, f₁ ≠ f₂ ∧ v₁ ∈ faceVertices f₁ ∧ v₂ ∈ faceVertices f₁ ∧
          v₁ ∈ faceVertices f₂ ∧ v₂ ∈ faceVertices f₂) →
        ∃ e : Fin 9, edgeEndpoints e = (v₁, v₂) ∨ edgeEndpoints e = (v₂, v₁) := by decide
    exact hcomb v₁ v₂ hne ⟨f₁, f₂, hfne, h11, h12, h21, h22⟩
  · -- hFace_incomparable
    decide
  · -- hFace_boundary
    intro f v hv
    have hcomb : ∀ f : Fin 6, ∀ v ∈ faceVertices f, ∃ e₁ e₂ : Fin 9, e₁ ≠ e₂ ∧
        ((edgeEndpoints e₁).1 = v ∨ (edgeEndpoints e₁).2 = v) ∧
        ((edgeEndpoints e₂).1 = v ∨ (edgeEndpoints e₂).2 = v) ∧
        (edgeEndpoints e₁).1 ∈ faceVertices f ∧ (edgeEndpoints e₁).2 ∈ faceVertices f ∧
        (edgeEndpoints e₂).1 ∈ faceVertices f ∧ (edgeEndpoints e₂).2 ∈ faceVertices f := by
      decide
    obtain ⟨e₁, e₂, hne, hv1, hv2, h11, h12, h21, h22⟩ := hcomb f v hv
    exact ⟨e₁, e₂, hne, hv1, hv2, edge_subset_face h11 h12, edge_subset_face h21 h22⟩

end SubdividedPyramidRegression
