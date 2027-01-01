/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Arbitrarily high-dimensional geodesic triangles

For each positive `d`, a geodesic triangle in a `2 * d`-dimensional orthant space contains a
`d`-simplex. Three ultrametric trees on `2 * d + 2` leaves realize the same dimension bound.

The construction uses a product of tripods. Along one side of the triangle each coordinate
changes branch at a different time. Midpoints of geodesics to the third vertex lie in one orthant,
where second differences at the branch changes give the coordinate basis.
-/

@[expose] public section

namespace WantedExt.Biology.GeodesicTriangleDimensionWanted

/-- Nonnegative coordinates supported on a clique of `R`. The cliques are the faces of
its flag complex, and their coordinate orthants are glued along common faces. -/
def OrthantPoint (ι : Type*) [Fintype ι] (R : ι → ι → Prop) : Type _ :=
  {x : EuclideanSpace ℝ ι // (∀ i, 0 ≤ x i) ∧ {i | 0 < x i}.Pairwise R}

/-- The closed coordinate orthant indexed by the face `s`. -/
def coordinateOrthant {ι : Type*} [Fintype ι] (s : Finset ι) : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, i ∉ s → x i = 0}

/-- The two points belong to a common orthant. -/
def SameOrthant {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (x y : OrthantPoint ι R) : Prop :=
  {i | 0 < x.val i ∨ 0 < y.val i}.Pairwise R

/-- Intrinsic BHV distance: the infimum of the lengths of finite paths whose segments
lie in common orthants, measured using the right-angled Euclidean coordinate metric. -/
noncomputable def bhvDist {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (x y : OrthantPoint ι R) : ℝ :=
  sInf {L | ∃ (k : ℕ) (p : Fin (k + 1) → OrthantPoint ι R),
    p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ i : Fin k, SameOrthant R (p i.castSucc) (p i.succ)) ∧
        L = ∑ i : Fin k, dist (p i.castSucc).val (p i.succ).val}

/-- Closure under metric intervals. -/
def GeodesicallyConvex {X : Type*} (ρ : X → X → ℝ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, ρ x z + ρ z y = ρ x y → z ∈ S

/-- The smallest geodesically convex set containing the given set. -/
def geodesicConvexHull {X : Type*} (ρ : X → X → ℝ) (S : Set X) : Set X :=
  ⋂₀ {C | S ⊆ C ∧ GeodesicallyConvex ρ C}

/-- The geodesic triangle, including the iterated geodesics between its points. -/
noncomputable def geodesicTriangle {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (a b c : OrthantPoint ι R) : Set (OrthantPoint ι R) :=
  geodesicConvexHull (bhvDist R) {a, b, c}

/-- An orthant space has dimension `k` exactly when its largest faces have `k` rays. -/
def OrthantDimension {ι : Type*} [Fintype ι] (R : ι → ι → Prop) (k : ℕ) : Prop :=
  (∀ s : Finset ι, (s : Set ι).Pairwise R → s.card ≤ k) ∧
    ∃ s : Finset ι, (s : Set ι).Pairwise R ∧ s.card = k

/-- A genuine `d`-simplex in one coordinate orthant, wholly contained in `S`. -/
def ContainsSimplex {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (S : Set (OrthantPoint ι R)) (d : ℕ) : Prop :=
  ∃ (s : Finset ι) (v : Fin (d + 1) → EuclideanSpace ℝ ι),
    (s : Set ι).Pairwise R ∧ AffineIndependent ℝ v ∧
      convexHull ℝ (Set.range v) ⊆ coordinateOrthant s ∧
        convexHull ℝ (Set.range v) ⊆ Subtype.val '' S

/-- Dimension at least `d`, measured by the affine dimension of an intersection with
an orthant. -/
noncomputable def DimensionAtLeast {ι : Type*} [Fintype ι] (R : ι → ι → Prop)
    (S : Set (OrthantPoint ι R)) (d : ℕ) : Prop :=
  ∃ s : Finset ι, (s : Set ι).Pairwise R ∧
    d ≤ Module.finrank ℝ
      (affineSpan ℝ ((Subtype.val '' S) ∩ coordinateOrthant s)).direction

/-- Proper clades on exactly `m` labelled leaves, excluding singleton clades. -/
abbrev Clade (m : ℕ) : Type :=
  {C : Finset (Fin m) // 2 ≤ C.card ∧ C ≠ Finset.univ}

/-- Two clades can occur in one rooted tree when nested or disjoint. -/
def NestedOrDisjoint {m : ℕ} (C D : Clade m) : Prop :=
  C.val ⊆ D.val ∨ D.val ⊆ C.val ∨ Disjoint C.val D.val

/-- Ultrametric trees modulo the all-ones direction, in clade-ray coordinates.
Nonnegative lengths on a hierarchy of proper clades parametrize the ultrametric fan;
the common additive offset of pairwise distances is absent from these coordinates. -/
abbrev UltrametricTree (m : ℕ) : Type :=
  OrthantPoint (Clade m) NestedOrDisjoint

open Set
open scoped BigOperators

private abbrev E (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

private structure Tripods (d : ℕ) {ι : Type*} (R : ι → ι → Prop) where
  ray : Fin d × Fin 3 ↪ ι
  compatible : ∀ i j, R (ray i) (ray j) ↔ i.1 ≠ j.1 ∨ i.2 = j.2

variable {d : ℕ} {ι : Type*} [Fintype ι] {R : ι → ι → Prop}

private noncomputable abbrev embed (T : Tripods d R) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ T.ray

private lemma embed_at (T : Tripods d R) (x : E (Fin d × Fin 3)) (u : Fin d × Fin 3) :
    embed T x (T.ray u) = x u := by
  simp [embed, T.ray.injective.extend_apply]

private structure Chart (d : ℕ) where
  pos : Fin d → Fin 3
  neg : Fin d → Fin 3
  ne : ∀ i, pos i ≠ neg i

private noncomputable def coords (F : Chart d) (x : E (Fin d)) : E (Fin d × Fin 3) :=
  WithLp.toLp 2 fun u =>
    if u.2 = F.pos u.1 then max (x u.1) 0 else if u.2 = F.neg u.1 then max (-x u.1) 0 else 0

private lemma coords_nonneg (F : Chart d) (x : E (Fin d)) (u) : 0 ≤ coords F x u := by
  simp only [coords, WithLp.ofLp_toLp]
  split_ifs <;> positivity

private lemma coords_pos (F : Chart d) (x : E (Fin d)) (i k) :
    0 < coords F x (i, k) ↔ (k = F.pos i ∧ 0 < x i) ∨ (k = F.neg i ∧ x i < 0) := by
  simp only [coords, WithLp.ofLp_toLp]
  split_ifs with h h' <;> simp_all [F.ne i]

private lemma embed_pos {T : Tripods d R} {x : E (Fin d × Fin 3)} {j : ι}
    (hj : 0 < embed T x j) : ∃ u, T.ray u = j := by
  by_contra h
  have hz := LinearIsometry.piLpExtendByZero_apply_eq_zero (p := 2) (𝕜 := ℝ)
    (f := T.ray) (show j ∉ range T.ray from h) x
  exact (ne_of_gt hj) hz

private noncomputable def chartPoint (T : Tripods d R) (F : Chart d) (x : E (Fin d)) :
    OrthantPoint ι R := by
  refine ⟨embed T (coords F x), ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ range T.ray
    · obtain ⟨u, rfl⟩ := hj
      rw [embed_at]
      exact coords_nonneg ..
    · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hj]
  · intro j hj k hk _
    obtain ⟨⟨i, a⟩, rfl⟩ := embed_pos hj
    obtain ⟨⟨l, b⟩, rfl⟩ := embed_pos hk
    apply (T.compatible _ _).2
    change i ≠ l ∨ a = b
    by_cases h : i = l
    · subst l
      change 0 < embed T _ _ at hj hk
      rw [embed_at, coords_pos] at hj hk
      exact Or.inr (by rcases hj with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;>
                       rcases hk with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ <;> first | rfl | linarith)
    · exact Or.inl h

private noncomputable def foldCoords (T : Tripods d R) (F : Chart d) (x : OrthantPoint ι R) :
    E (Fin d) := WithLp.toLp 2 fun i => x.val (T.ray (i, F.pos i)) - x.val (T.ray (i, F.neg i))

private lemma fold_chart (T : Tripods d R) (F : Chart d) (x : E (Fin d)) :
    foldCoords T F (chartPoint T F x) = x := by
  ext i
  simp only [foldCoords, chartPoint, WithLp.ofLp_toLp, embed_at, coords,
    ite_eq_right (F.ne i).symm]
  grind

-- On a common orthant at most one of each pair of opposing rays can be active.
private lemma fold_short (T : Tripods d R) (F : Chart d) {x y : OrthantPoint ι R}
    (h : SameOrthant R x y) : dist (foldCoords T F x) (foldCoords T F y) ≤ dist x.val y.val := by
  classical
  let active (i : Fin d) := 0 < x.val (T.ray (i, F.pos i)) ∨ 0 < y.val (T.ray (i, F.pos i))
  let pick (i : Fin d) := T.ray (i, if active i then F.pos i else F.neg i)
  have hinj : Function.Injective pick := fun i j hij => congrArg Prod.fst (T.ray.injective hij)
  have he (i) : dist (foldCoords T F x i) (foldCoords T F y i) =
      dist (x.val (pick i)) (y.val (pick i)) := by
    have hn := x.property.1
    have hn' := y.property.1
    by_cases hp : active i
    · have hzero : ¬ (0 < x.val (T.ray (i, F.neg i)) ∨ 0 < y.val (T.ray (i, F.neg i))) := by
        intro hm
        have rel := h hp hm (fun he => F.ne i (congrArg Prod.snd (T.ray.injective he)))
        simp [T.compatible, F.ne] at rel
      simp only [foldCoords, WithLp.ofLp_toLp, pick, ite_eq_left hp]
      rw [show x.val (T.ray (i, F.neg i)) = 0 by grind,
        show y.val (T.ray (i, F.neg i)) = 0 by grind]
      simp
    · change ¬ (_ ∨ _) at hp
      simp only [foldCoords, WithLp.ofLp_toLp, pick, ite_eq_right (show ¬active i from hp)]
      rw [show x.val (T.ray (i, F.pos i)) = 0 by grind,
        show y.val (T.ray (i, F.pos i)) = 0 by grind]
      simp
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  simp_rw [he]
  let f (j : ι) := dist (x.val j) (y.val j) ^ 2
  change ∑ i, f (pick i) ≤ ∑ j, f j
  rw [← Finset.sum_image (f := f) (s := Finset.univ) hinj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private def Aligned (x y : E (Fin d)) : Prop :=
  ∀ i, (0 ≤ x i ∧ 0 ≤ y i) ∨ (x i ≤ 0 ∧ y i ≤ 0)

private lemma aligned_same (T : Tripods d R) (F : Chart d) {x y : E (Fin d)}
    (h : Aligned x y) : SameOrthant R (chartPoint T F x) (chartPoint T F y) := by
  intro j hj k hk _
  change 0 < embed T _ j ∨ 0 < embed T _ j at hj
  change 0 < embed T _ k ∨ 0 < embed T _ k at hk
  obtain ⟨⟨i, a⟩, rfl⟩ := hj.elim embed_pos embed_pos
  obtain ⟨⟨l, b⟩, rfl⟩ := hk.elim embed_pos embed_pos
  apply (T.compatible _ _).2
  change i ≠ l ∨ a = b
  by_cases hil : i = l
  · subst l
    simp only [embed_at, coords_pos] at hj hk
    have := h i
    grind
  · exact Or.inl hil

private lemma aligned_dist (T : Tripods d R) (F : Chart d) {x y : E (Fin d)}
    (h : Aligned x y) :
    dist (chartPoint T F x).val (chartPoint T F y).val = dist x y := by
  change dist (embed T _) (embed T _) = _
  rw [(embed T).dist_map, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · simp [coords, max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy), apply_ite₂ (fun a b : ℝ => dist a b),
      ite_pow]
  · have aux (u : E (Fin d)) (hu : u i ≤ 0) (k : Fin 3) :
        coords F u (i, k) = if k = F.neg i then -u i else 0 := by
      simp only [coords, WithLp.ofLp_toLp, max_eq_right hu, max_eq_left (neg_nonneg.mpr hu)]
      split_ifs <;> grind [F.ne i]
    simp [aux x hx, aux y hy, apply_ite₂ (fun a b : ℝ => dist a b), ite_pow]

private inductive Walk (R : ι → ι → Prop) (x : OrthantPoint ι R) : OrthantPoint ι R → ℝ → Prop
  | nil : Walk R x x 0
  | snoc {y z L} (w : Walk R x y L) (h : SameOrthant R y z) :
      Walk R x z (L + dist y.val z.val)

private lemma Walk.append {x y z : OrthantPoint ι R} {L M : ℝ}
    (w : Walk R x y L) (v : Walk R y z M) : Walk R x z (L + M) := by
  induction v with
  | nil => simpa using w
  | snoc _ h ih => simpa [add_assoc] using ih.snoc h

private def lengths (x y : OrthantPoint ι R) : Set ℝ :=
  {L | ∃ (k : ℕ) (p : Fin (k + 1) → OrthantPoint ι R),
    p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ i : Fin k, SameOrthant R (p i.castSucc) (p i.succ)) ∧
        L = ∑ i : Fin k, dist (p i.castSucc).val (p i.succ).val}

private lemma Walk.mem_lengths {x y : OrthantPoint ι R} {L : ℝ} (w : Walk R x y L) :
    L ∈ lengths x y := by
  induction w with
  | nil => exact ⟨0, fun _ => x, rfl, rfl, Fin.elim0, by simp⟩
  | @snoc y z M _ h ih =>
    obtain ⟨k, p, hp, hq, hs, rfl⟩ := ih
    refine ⟨k + 1, Fin.snoc p z, ?_, by simp, ?_, ?_⟩
    · change Fin.snoc (α := fun _ => OrthantPoint ι R) p z (0 : Fin (k + 1)).castSucc = x
      rw [Fin.snoc_castSucc, hp]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Fin.snoc_castSucc, hq] using h
      · simpa [← Fin.castSucc_succ] using hs j
    · rw [Fin.sum_univ_castSucc]
      simp [← Fin.castSucc_succ, hq]

private lemma fin_dist_sum {X : Type*} [PseudoMetricSpace X] {k : ℕ} (p : Fin (k + 1) → X) :
    dist (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, dist (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact (dist_triangle _ _ _).trans (add_le_add_left (ih fun i => p i.castSucc) _)

private lemma line_dist (x y : E (Fin d)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist x (AffineMap.lineMap x y t) + dist (AffineMap.lineMap x y t) y = dist x y := by
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  ring

private lemma line_coord (x y : E (Fin d)) (t : ℝ) (i : Fin d) :
    AffineMap.lineMap x y t i = (1 - t) * x i + t * y i := by
  rw [AffineMap.lineMap_apply_module]
  rfl

-- Cut the straight segment at a coordinate zero until each piece lies in one orthant.
private lemma chart_walk (T : Tripods d R) (F : Chart d) (x y : E (Fin d)) :
    Walk R (chartPoint T F x) (chartPoint T F y) (dist x y) := by
  classical
  let bad (u v : E (Fin d)) := Finset.univ.filter (fun i => u i * v i < 0)
  suffices ∀ n, ∀ u v : E (Fin d), (bad u v).card = n →
      Walk R (chartPoint T F u) (chartPoint T F v) (dist u v) from this _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hn
    by_cases hb : (bad u v).Nonempty
    · obtain ⟨i, hi⟩ := hb
      have hi' : u i * v i < 0 := (Finset.mem_filter.mp hi).2
      let t := u i / (u i - v i)
      have hsplit := mul_neg_iff.mp hi'
      have ht : t ∈ Icc 0 1 := by
        rcases hsplit with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨div_nonneg ha.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        · exact ⟨div_nonneg_of_nonpos ha.le (by linarith),
            (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      let z := AffineMap.lineMap u v t
      have hz : z i = 0 := by
        rw [show z i = (1 - t) * u i + t * v i from line_coord ..]
        dsimp [t]
        field_simp [show u i - v i ≠ 0 by rcases hsplit with h | h <;> grind]
        ring
      have good (j : Fin d) (hj : j ∉ bad u v) :
          0 ≤ u j * z j ∧ 0 ≤ z j * v j := by
        have huv : 0 ≤ u j * v j := by simpa [bad] using hj
        rw [show z j = (1 - t) * u j + t * v j from line_coord ..]
        constructor
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (u j)), mul_nonneg ht.1 huv]
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) huv, mul_nonneg ht.1 (sq_nonneg (v j))]
      have smaller (a : Finset (Fin d)) (hnomem : i ∉ a)
          (hsub : ∀ j, j ∉ bad u v → j ∉ a) : a.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨fun j hj => by_contra fun hh => hsub j hh hj, fun he => hnomem (he ▸ hi)⟩
      have h₁ := smaller (bad u z) (by simp [bad, hz])
        (fun j hj => by simpa [bad] using (good j hj).1)
      have h₂ := smaller (bad z v) (by simp [bad, hz])
        (fun j hj => by simpa [bad] using (good j hj).2)
      rw [← line_dist u v ht]
      exact (ih _ h₁ u z rfl).append (ih _ h₂ z v rfl)
    · have ha : Aligned u v := by
        intro i
        have hn : ¬ u i * v i < 0 := fun hh => hb ⟨i, Finset.mem_filter.mpr ⟨by simp, hh⟩⟩
        rw [mul_neg_iff] at hn
        grind
      simpa [aligned_dist T F ha] using
        (Walk.nil (R := R) (x := chartPoint T F u)).snoc (aligned_same T F ha)

private lemma chart_dist (T : Tripods d R) (F : Chart d) (x y : E (Fin d)) :
    bhvDist R (chartPoint T F x) (chartPoint T F y) = dist x y := by
  let A := lengths (chartPoint T F x) (chartPoint T F y)
  have hw : dist x y ∈ A := (chart_walk T F x y).mem_lengths
  have hl : dist x y ∈ lowerBounds A := by
    rintro L ⟨k, p, hp, hq, hs, rfl⟩
    have he := fin_dist_sum (fun i => foldCoords T F (p i))
    simp only [hp, hq, fold_chart] at he
    exact he.trans (Finset.sum_le_sum fun i _ => fold_short T F (hs i))
  exact le_antisymm (csInf_le ⟨_, hl⟩ hw) (le_csInf ⟨_, hw⟩ hl)

private lemma triangle_convex (a b c : OrthantPoint ι R) :
    GeodesicallyConvex (bhvDist R) (geodesicTriangle R a b c) := by
  intro x hx y hy z hz C hC
  exact hC.2 x (hx C hC) y (hy C hC) z hz

private lemma triangle_vertices (a b c : OrthantPoint ι R) :
    ({a, b, c} : Set _) ⊆ geodesicTriangle R a b c := fun _ hx _ hC => hC.1 hx

private lemma chart_segment (T : Tripods d R) (F : Chart d) {S : Set (OrthantPoint ι R)}
    (hS : GeodesicallyConvex (bhvDist R) S) {x y : E (Fin d)}
    (hx : chartPoint T F x ∈ S) (hy : chartPoint T F y ∈ S) {t : ℝ} (ht : t ∈ Icc 0 1) :
    chartPoint T F (AffineMap.lineMap x y t) ∈ S := by
  apply hS _ hx _ hy
  simp only [chart_dist, line_dist x y ht]

private def firstChart (d : ℕ) : Chart d := ⟨fun _ => 0, fun _ => 1, fun _ => by decide⟩

private def lastChart (d : ℕ) : Chart d := ⟨fun _ => 2, fun _ => 0, fun _ => by decide⟩

private noncomputable def returnChart (x : E (Fin d)) : Chart d where
  pos _ := 2
  neg i := if 0 ≤ x i then 0 else 1
  ne i := by split <;> decide

private noncomputable def reflected (x : E (Fin d)) : E (Fin d) :=
  WithLp.toLp 2 fun i => -|x i|

private lemma switch_chart (T : Tripods d R) (x : E (Fin d)) :
    chartPoint T (returnChart x) (reflected x) = chartPoint T (firstChart d) x := by
  apply Subtype.ext
  apply congrArg (embed T)
  ext ⟨i, k⟩
  by_cases hx : 0 ≤ x i
  · fin_cases k <;> simp [coords, reflected, returnChart, firstChart, hx, abs_of_nonneg hx,
      neg_nonpos.mpr hx]
  · have hn := (lt_of_not_ge hx).le
    fin_cases k <;> simp [coords, reflected, returnChart, firstChart, hx, abs_of_nonpos hn,
      hn]

private def thirdRay (T : Tripods d R) : Fin d ↪ ι where
  toFun i := T.ray (i, 2)
  inj' _ _ h := congrArg Prod.fst (T.ray.injective h)

private noncomputable abbrev faceMap (T : Tripods d R) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (thirdRay T)

private lemma chart_on_face (T : Tripods d R) (F : Chart d) (hF : ∀ i, F.pos i = 2)
    {u : E (Fin d)} (hu : ∀ i, 0 ≤ u i) : (chartPoint T F u).val = faceMap T u := by
  ext j
  by_cases hj : j ∈ range T.ray
  · obtain ⟨⟨i, k⟩, rfl⟩ := hj
    change embed T _ _ = _
    rw [embed_at]
    by_cases hk : k = 2
    · subst k
      change coords F u (i, 2) = faceMap T u (thirdRay T i)
      simp [coords, hF, max_eq_left (hu i), faceMap, (thirdRay T).injective.extend_apply]
    · have hj : T.ray (i, k) ∉ range (thirdRay T) := by
        rintro ⟨l, hl⟩
        exact hk (congrArg Prod.snd (T.ray.injective hl)).symm
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hj]
      simp [coords, hF, hk, max_eq_right (neg_nonpos.mpr (hu i))]
  · have hj' : j ∉ range (thirdRay T) := fun ⟨i, hi⟩ => hj ⟨(i, 2), hi⟩
    change embed T _ _ = _
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hj,
      LinearIsometry.piLpExtendByZero_apply_eq_zero hj']

private noncomputable def height (d : ℕ) : E (Fin d) := WithLp.toLp 2 fun _ => (d : ℝ) + 1

private noncomputable def profile (d : ℕ) (t : ℝ) : E (Fin d) :=
  WithLp.toLp 2 fun i => t - ((i.val : ℝ) + 1)

private noncomputable def roof (d : ℕ) (t : ℝ) : E (Fin d) :=
  WithLp.toLp 2 fun i => ((d : ℝ) + 1 - |profile d t i|) / 2

private noncomputable def sampleTriangle (T : Tripods d R) : Set (OrthantPoint ι R) :=
  geodesicTriangle R (chartPoint T (firstChart d) (profile d 0))
    (chartPoint T (firstChart d) (profile d (d + 1))) (chartPoint T (lastChart d) (height d))

private def faceSlice (T : Tripods d R) : Set (E (Fin d)) :=
  {u | (∀ i, 0 ≤ u i) ∧ chartPoint T (lastChart d) u ∈ sampleTriangle T}

private lemma faceSlice_convex (T : Tripods d R) : Convex ℝ (faceSlice T) := by
  intro x hx y hy a b ha hb hab
  have he : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
  rw [he]
  refine ⟨fun i => ?_, chart_segment T _ (triangle_convex _ _ _) hx.2 hy.2 ⟨hb, by linarith⟩⟩
  rw [line_coord]
  exact add_nonneg (mul_nonneg (by linarith) (hx.1 i)) (mul_nonneg hb (hy.1 i))

-- In the chart toward the third vertex, each signed length becomes its negative absolute value.
private lemma roof_mem (T : Tripods d R) {t : ℝ} (ht : t ∈ Icc 0 (d + 1 : ℝ)) :
    roof d t ∈ faceSlice T := by
  let K := (d : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let x := profile d t
  let G := returnChart x
  have hconv : GeodesicallyConvex (bhvDist R) (sampleTriangle T) := triangle_convex _ _ _
  have hverts := triangle_vertices (chartPoint T (firstChart d) (profile d 0))
    (chartPoint T (firstChart d) (profile d K)) (chartPoint T (lastChart d) (height d))
  have hline : AffineMap.lineMap (profile d 0) (profile d K) (t / K) = x := by
    ext i
    rw [line_coord]
    change (1 - t / K) * (0 - _) + t / K * (K - _) = t - _
    field_simp [hK.ne']
    ring
  have hx : chartPoint T G (reflected x) ∈ sampleTriangle T := by
    rw [switch_chart, ← hline]
    exact chart_segment T _ hconv (hverts (by simp)) (hverts (by simp))
      ⟨div_nonneg ht.1 hK.le, (div_le_one hK).2 ht.2⟩
  have posheight (i : Fin d) : 0 ≤ height d i := hK.le
  have hc : chartPoint T G (height d) ∈ sampleTriangle T := by
    have he : chartPoint T G (height d) = chartPoint T (lastChart d) (height d) :=
      Subtype.ext ((chart_on_face T G (fun _ => rfl) posheight).trans
        (chart_on_face T (lastChart d) (fun _ => rfl) posheight).symm)
    exact he ▸ hverts (by simp)
  have hr : ∀ i, 0 ≤ roof d t i := by
    intro i
    have hi : (i.val : ℝ) < d := by exact_mod_cast i.isLt
    change 0 ≤ ((d : ℝ) + 1 - |t - ((i.val : ℝ) + 1)|) / 2
    have := ht.1
    have := ht.2
    have hbound : |t - ((i.val : ℝ) + 1)| ≤ d + 1 :=
      abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
    linarith
  refine ⟨hr, ?_⟩
  have he : chartPoint T (lastChart d) (roof d t) = chartPoint T G (roof d t) :=
    Subtype.ext ((chart_on_face T _ (fun _ => rfl) hr).trans
      (chart_on_face T G (fun _ => rfl) hr).symm)
  rw [he]
  have hmid : AffineMap.lineMap (height d) (reflected x) (1 / 2 : ℝ) = roof d t := by
    ext i
    rw [line_coord]
    change (1 - 1 / 2 : ℝ) * K + 1 / 2 * (-|x i|) = (K - |x i|) / 2
    ring
  rw [← hmid]
  exact chart_segment T G hconv hc hx (by constructor <;> norm_num)

-- Taking a second difference across one branching time isolates its coordinate.
private lemma roof_difference (i : Fin d) :
    (roof d (i.val + 1) - roof d i.val) + (roof d (i.val + 1) - roof d (i.val + 2)) =
      EuclideanSpace.single i 1 := by
  ext j
  simp only [roof, profile, PiLp.add_apply, PiLp.sub_apply, WithLp.ofLp_toLp, PiLp.single_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    simp [hij.ne.symm, abs_of_nonpos (by linarith : (i.val : ℝ) - (j.val + 1) ≤ 0),
      abs_of_nonpos (by linarith : (i.val : ℝ) - j.val ≤ 0),
      abs_of_nonpos (by linarith : (i.val : ℝ) + 2 - (j.val + 1) ≤ 0)]
    ring
  · simp
    ring_nf
  · have h : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from hji)
    simp [hji.ne, abs_of_nonneg (by linarith : 0 ≤ (i.val : ℝ) - (j.val + 1)),
      abs_of_nonneg (by linarith : 0 ≤ (i.val : ℝ) - j.val),
      abs_of_nonneg (by linarith : 0 ≤ (i.val : ℝ) + 2 - (j.val + 1))]
    ring

private lemma faceSlice_span (T : Tripods d R) : vectorSpan ℝ (faceSlice T) = ⊤ := by
  apply top_unique
  intro x _
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply ..,
    ← roof_difference]
  have hi : (i.val : ℝ) + 1 ≤ d := by exact_mod_cast (show i.val + 1 ≤ d from i.isLt)
  have h₀ : roof d i.val ∈ faceSlice T := roof_mem T ⟨by positivity, by linarith⟩
  have h₁ : roof d (i.val + 1) ∈ faceSlice T := roof_mem T ⟨by positivity, by linarith⟩
  have h₂ : roof d (i.val + 2) ∈ faceSlice T := roof_mem T ⟨by positivity, by linarith⟩
  exact Submodule.add_mem _ (vsub_mem_vectorSpan ℝ h₁ h₀) (vsub_mem_vectorSpan ℝ h₁ h₂)

private lemma simplex_in_slice (T : Tripods d R) (hd : 0 < d) :
    ∃ v : Fin (d + 1) → E (Fin d), AffineIndependent ℝ v ∧ range v ⊆ faceSlice T := by
  classical
  obtain ⟨s, hs, he, hi⟩ := exists_affineIndependent ℝ (E (Fin d)) (faceSlice T)
  have hdim : Module.finrank ℝ (vectorSpan ℝ s) = d := by
    rw [← direction_affineSpan, he, direction_affineSpan, faceSlice_span,
      finrank_top, finrank_euclideanSpace_fin]
  have hnon : s.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, vectorSpan_empty, finrank_bot] at hdim
    omega
  let : Nonempty s := hnon.to_subtype
  let : Finite s := (finiteDimensional_iff_finite ℝ hi).mp inferInstance
  let : Fintype s := Fintype.ofFinite s
  have hc := hi.finrank_vectorSpan_add_one
  rw [Subtype.range_coe, hdim] at hc
  let e := (Fintype.equivFinOfCardEq hc.symm).symm
  exact ⟨_, hi.comp_embedding e.toEmbedding, fun _ ⟨j, hj⟩ => hj ▸ hs (e j).property⟩

private lemma tripod_simplex (T : Tripods d R) (hd : 0 < d) :
    ContainsSimplex R (sampleTriangle T) d := by
  classical
  obtain ⟨u, hu, hr⟩ := simplex_in_slice T hd
  let f := faceMap T
  let s := Finset.univ.image (thirdRay T)
  have hc : convexHull ℝ (range (f ∘ u)) ⊆ f '' faceSlice T := by
    apply convexHull_min _ ((faceSlice_convex T).linear_image f.toLinearMap)
    rintro _ ⟨j, rfl⟩
    exact ⟨u j, hr (mem_range_self j), rfl⟩
  refine ⟨s, f ∘ u, ?_, hu.map' f.toLinearMap.toAffineMap f.injective, ?_, ?_⟩
  · intro j hj k hk _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
    exact (T.compatible _ _).2 (Or.inr rfl)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := hc hy
    have he := chart_on_face T (lastChart d) (fun _ => rfl) hv.1
    refine ⟨he ▸ (chartPoint T (lastChart d) v).property.1, fun j hj => ?_⟩
    apply LinearIsometry.piLpExtendByZero_apply_eq_zero
    rintro ⟨i, rfl⟩
    exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := hc hy
    exact ⟨_, hv.2, chart_on_face T (lastChart d) (fun _ => rfl) hv.1⟩

private lemma simplex_dimension {S : Set (OrthantPoint ι R)} (h : ContainsSimplex R S d) :
    DimensionAtLeast R S d := by
  obtain ⟨s, v, hs, hv, horth, htri⟩ := h
  have hsub : range v ⊆ (Subtype.val '' S) ∩ coordinateOrthant s := by
    intro x hx
    have hmem := subset_convexHull ℝ _ hx
    exact ⟨htri hmem, horth hmem⟩
  refine ⟨s, hs, ?_⟩
  rw [direction_affineSpan, ← hv.finrank_vectorSpan (Fintype.card_fin (d + 1))]
  exact Submodule.finrank_mono (vectorSpan_mono ℝ hsub)

private lemma flag_witness (d : ℕ) :
    ∃ (n : ℕ) (R : Fin n → Fin n → Prop), Std.Symm R ∧
      OrthantDimension R (2 * d) ∧ Nonempty (Tripods d R) := by
  classical
  let A := Fin (2 * d) × Fin 3
  let e := Fintype.equivFin A
  let R (x y : Fin (Fintype.card A)) := (e.symm x).1 ≠ (e.symm y).1 ∨ (e.symm x).2 = (e.symm y).2
  let base (i : Fin (2 * d)) := e (i, 0)
  have hbase : Function.Injective base := fun _ _ h => congrArg Prod.fst (e.injective h)
  let idx (i : Fin d) : Fin (2 * d) := ⟨i.val, by omega⟩
  have hidx : Function.Injective idx := fun _ _ h => Fin.ext (congrArg (Fin.val (n := 2 * d)) h)
  refine ⟨_, R, ⟨fun _ _ h => h.elim (fun hn => Or.inl hn.symm) (fun he => Or.inr he.symm)⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    have hsub := Finset.card_le_card_of_injOn (s := s) (t := Finset.univ)
      (fun x => (e.symm x).1) (fun _ _ => Finset.mem_univ _) (by
        intro x hx y hy hxy
        by_contra hne
        have h := hs hx hy hne
        exact hne (e.symm.injective (Prod.ext hxy (h.resolve_left (not_not_intro hxy)))))
    simpa using hsub
  · refine ⟨Finset.univ.image base, ?_, by simp [Finset.card_image_of_injective _ hbase]⟩
    intro x hx y hy _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    simp [R, base]
  · let f : Fin d × Fin 3 ↪ Fin (Fintype.card A) :=
      ⟨fun u => e (idx u.1, u.2), fun u v h =>
        Prod.ext (hidx (congrArg Prod.fst (e.injective h)))
          (congrArg (Prod.snd (α := Fin (2 * d))) (e.injective h))⟩
    refine ⟨⟨f, fun u v => ?_⟩⟩
    change R (e (idx u.1, u.2)) (e (idx v.1, v.2)) ↔ _
    simp [R, hidx.eq_iff]

-- At level i the three child blocks are the prefix through 2i and the next two leaves.
-- A resolution joins exactly two of them.
private def cluster (i : Fin d) (k : Fin 3) : Finset (Fin (2 * d + 2)) :=
  Finset.univ.filter fun x =>
    (x.val ≤ 2 * i.val ∧ k ≠ 0) ∨
    (x.val = 2 * i.val + 1 ∧ k ≠ 1) ∨ (x.val = 2 * i.val + 2 ∧ k ≠ 2)

private def child (i : Fin d) (j : Fin 3) : Fin (2 * d + 2) :=
  ⟨if j = 0 then 0 else 2 * i.val + j.val, by split <;> omega⟩

private lemma child_inj (i : Fin d) : Function.Injective (child i) := by
  intro j k h
  have h' := congrArg Fin.val h
  simp only [child] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

private lemma child_mem (i : Fin d) (k j : Fin 3) : child i j ∈ cluster i k ↔ j ≠ k := by
  fin_cases j <;> fin_cases k <;> simp [child, cluster]

private lemma cluster_bounded {i : Fin d} {k : Fin 3} {x : Fin (2 * d + 2)}
    (hx : x ∈ cluster i k) : x.val ≤ 2 * i.val + 2 := by
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  omega

private def cladeRay (i : Fin d) (k : Fin 3) : Clade (2 * d + 2) := by
  refine ⟨cluster i k, ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ :
        ∃ a b : Fin 3, a ≠ k ∧ b ≠ k ∧ a ≠ b := by fin_cases k <;> decide
    have hsub : {child i a, child i b} ⊆ cluster i k := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff, child_mem] using ⟨ha, hb⟩
    simpa [Finset.card_pair ((child_inj i).ne hab)] using Finset.card_le_card hsub
  · intro h
    let x : Fin (2 * d + 2) := ⟨2 * d + 1, by omega⟩
    have hm : x ∈ cluster i k := h ▸ Finset.mem_univ x
    have hb := cluster_bounded hm
    dsimp [x] at hb
    omega

private lemma cluster_later {i j : Fin d} (h : i < j) (a b : Fin 3) :
    cluster i a ≠ cluster j b := by
  obtain ⟨k, hk, hb⟩ : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ b := by fin_cases b <;> decide
  intro he
  have hm : child j k ∈ cluster i a := he ▸ (child_mem j b k).2 hb
  have hbound := cluster_bounded hm
  simp only [child, ite_eq_right hk] at hbound
  have hpos : 0 < k.val := by omega
  omega

private lemma cladeRay_inj :
    Function.Injective (fun u : Fin d × Fin 3 => cladeRay u.1 u.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have he : cluster i a = cluster j b := congrArg Subtype.val h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (cluster_later hlt a b he).elim
  · have ha : a = b := by
      by_contra hab
      have hm := (child_mem i b a).2 hab
      rw [← he, child_mem] at hm
      exact hm rfl
    simp [ha]
  · exact (cluster_later hgt b a he.symm).elim

private lemma clade_compatible_of_lt {i j : Fin d} (h : i < j) (a b : Fin 3) :
    NestedOrDisjoint (cladeRay i a) (cladeRay j b) := by
  by_cases hb : b = 0
  · apply Or.inr (Or.inr (Finset.disjoint_left.mpr ?_))
    intro x hx hx'
    have hxle := cluster_bounded hx
    change x ∈ cluster j b at hx'
    simp [cluster, hb] at hx'
    omega
  · apply Or.inl
    intro x hx
    have hle := cluster_bounded hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Or.inl ⟨by omega, hb⟩⟩

private lemma clade_incompatible {i : Fin d} {a b : Fin 3} (hab : a ≠ b) :
    ¬NestedOrDisjoint (cladeRay i a) (cladeRay i b) := by
  obtain ⟨k, hka, hkb⟩ : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by fin_cases a <;> fin_cases b <;> decide
  rintro (hs | hs | hd)
  · exact ((child_mem i b b).1 (hs ((child_mem i a b).2 hab.symm))) rfl
  · exact ((child_mem i a a).1 (hs ((child_mem i b a).2 hab))) rfl
  · exact Finset.disjoint_left.mp hd ((child_mem i a k).2 hka) ((child_mem i b k).2 hkb)

private def treeTripods (d : ℕ) : Tripods d (@NestedOrDisjoint (2 * d + 2)) where
  ray := ⟨fun u => cladeRay u.1 u.2, cladeRay_inj⟩
  compatible := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    change NestedOrDisjoint _ _ ↔ i ≠ j ∨ a = b
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact iff_of_true (clade_compatible_of_lt hij a b) (Or.inl hij.ne)
    · by_cases hab : a = b
      · subst b
        exact iff_of_true (Or.inl (Finset.Subset.refl _)) (Or.inr rfl)
      · simp [clade_incompatible (i := i) hab, hab]
    · have h := clade_compatible_of_lt hji b a
      apply iff_of_true _ (Or.inl hji.ne.symm)
      rcases h with hs | hs | hd
      · exact Or.inr (Or.inl hs)
      · exact Or.inl hs
      · exact Or.inr (Or.inr hd.symm)

/-- For every positive integer `d`, a `2d`-dimensional flag-complex orthant space has
three points whose BHV geodesic triangle contains a nondegenerate `d`-simplex.
Moreover, three ultrametric trees on `2d + 2` leaves have a BHV geodesic triangle of
dimension at least `d`. Thus geodesic triangles have no uniform dimension bound.

Ultrametric trees are represented modulo common additive distances by their clade
lengths. Each orthant carries the right-angled Euclidean metric in these lengths;
`bhvDist` is its intrinsic path metric. Dimension of a geodesically convex set is
measured within orthants, using the affine spans of its intersections with orthants.

Source: B. Lin, B. Sturmfels, X. Tang and R. Yoshida, "Convexity in Tree Spaces",
Theorem 3.4 and Corollary 3.5, arXiv:1510.08797 (2015),
https://doi.org/10.48550/arXiv.1510.08797; SIAM Journal on Discrete Mathematics 31
(2017), 2015–2038, https://doi.org/10.1137/16M1079841. -/
public theorem exists_high_dimensional_geodesic_triangles (d : ℕ) (hd : 0 < d) :
    (∃ (n : ℕ) (R : Fin n → Fin n → Prop), Std.Symm R ∧
      OrthantDimension R (2 * d) ∧
        ∃ a b c : OrthantPoint (Fin n) R,
          ContainsSimplex R (geodesicTriangle R a b c) d) ∧
    (∃ a b c : UltrametricTree (2 * d + 2),
      DimensionAtLeast NestedOrDisjoint (geodesicTriangle NestedOrDisjoint a b c) d)
    := by
  obtain ⟨n, R, hsym, hdim, ⟨T⟩⟩ := flag_witness d
  let U := treeTripods d
  exact ⟨⟨n, R, hsym, hdim, _, _, _, tripod_simplex T hd⟩,
    ⟨_, _, _, simplex_dimension (tripod_simplex U hd)⟩⟩

end WantedExt.Biology.GeodesicTriangleDimensionWanted
