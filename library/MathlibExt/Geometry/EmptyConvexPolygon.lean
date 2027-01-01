/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.TwoD
import Mathlib.Analysis.Convex.Combination

/-!
# Empty convex polygons in the plane

We construct Horton sets by interleaving two smaller sets and raising one far enough
above the other. The key observation is that among any four points there is a pair
whose chord has a point of the set above it, and likewise below it. If a selection
meets both halves, such a chord in the lower half and any selected point in the upper
half enclose a point of the set strictly inside their triangle. Thus an empty hull
can have at most three selected points from each half.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record UM-30006771, `EP-216`), CC BY 4.0 (not read; unverified). The proof here uses
only the formal definitions below.
-/

namespace MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted

@[expose] public section

/-- `t ⊆ s` is an empty convex `k`-gon of `s`: `t` has `k` points, none in the convex hull of the
others, and no point of `s` lies in the interior of the convex hull of `t`. -/
def IsEmptyConvexPolygon (s t : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Prop :=
  t ⊆ s ∧ t.card = k ∧
    (∀ p ∈ t, p ∉ convexHull ℝ ((t.erase p : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∀ p ∈ s, p ∉ interior (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))

/-- `g(k)` exists: for some `N`, every set of at least `N` points of `ℝ²` in general position (no
three collinear, `EuclideanGeometry.NonTrilinear`) contains an empty convex `k`-gon. -/
def EmptyConvexPolygonNumberExists (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ s : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ s.card →
    EuclideanGeometry.NonTrilinear (s : Set (EuclideanSpace ℝ (Fin 2))) →
    ∃ t, IsEmptyConvexPolygon s t k

/-- Erdős Problem 216, `k ≥ 7`, stated for some `k ≥ 7`: `g(k)` exists. -/
def emptyConvexPolygonNumberExistsFromSeven : Prop :=
  ∃ k : ℕ, 7 ≤ k ∧ EmptyConvexPolygonNumberExists k

end

open EuclideanGeometry Finset Filter
open scoped EuclideanGeometry EuclideanSpace Topology

noncomputable section

-- Reversing the sign lets us treat the two halves of the construction uniformly.
private def area (e : ℝ) (a b p : ℝ²) : ℝ := e * orientedTriangleArea a b p

variable {e : ℝ} {a b c p : ℝ²} {s t u : Finset ℝ²}

private lemma area_eq (e : ℝ) (a b p : ℝ²) :
    area e a b p = e * ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)) / 2 := by
  simp [area, orientedTriangleArea_eq_det, Matrix.det_fin_three]
  ring

private lemma area_rotate (e : ℝ) (a b p : ℝ²) : area e a b p = area e b p a := by
  simp only [area_eq]
  ring

private lemma area_neg (e : ℝ) (a b p : ℝ²) : area (-e) a b p = area e b a p := by
  simp only [area_eq]
  ring

private lemma not_collinear_of_area (h : 0 < area e a b c) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp hc
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨q, hq⟩ := hv c (by simp)
  apply h.ne'
  rw [hr, hq, area_eq]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

-- The three signed subareas are unnormalized barycentric coordinates. Their strict
-- positivity describes an open set, so membership here really gives *interior*.
private lemma inside_of_area (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hp : 0 < area e a b p) (hq : 0 < area e b c p) (hr : 0 < area e c a p) :
    p ∈ interior (convexHull ℝ (t : Set ℝ²)) := by
  have openSide (x y : ℝ²) : IsOpen {z | 0 < area e x y z} := by
    apply isOpen_lt continuous_const
    change Continuous fun z => area e x y z
    simp only [area_eq]
    fun_prop
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(openSide a b).mem_nhds hp, (openSide b c).mem_nhds hq,
    (openSide c a).mem_nhds hr] with z hz hz' hz''
  let w := ![area e b c z, area e c a z, area e a b z]
  have hw : ∀ i ∈ univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact le_of_lt hz'
    · exact le_of_lt hz''
    · exact le_of_lt hz
  have hpos : 0 < ∑ i, w i := by
    rw [Fin.sum_univ_three]
    exact add_pos (add_pos hz' hz'') hz
  have heq : univ.centerMass w ![a, b, c] = z := by
    ext i
    simp only [centerMass, PiLp.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, div_eq_iff hpos.ne']
    fin_cases i <;> simp [Fin.sum_univ_three, w, area_eq] <;> ring
  rw [← heq]
  apply (convex_convexHull ℝ _).centerMass_mem hw hpos
  intro i _
  apply subset_convexHull
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- All points of `u` lie on the indicated side of every line through two points
of `s`, directed from left to right. -/
private def Across (e : ℝ) (s u : Finset ℝ²) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a 0 < b 0 → ∀ ⦃c⦄, c ∈ u → 0 < area e a b c

private def Interleaves (s u : Finset ℝ²) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a 0 < b 0 → ∃ c ∈ u, a 0 < c 0 ∧ c 0 < b 0

private inductive Horton : Finset ℝ² → Prop
  | single (p : ℝ²) : Horton {p}
  | join {s u : Finset ℝ²} (hs : Horton s) (hu : Horton u)
      (hinj : Set.InjOn (fun a : ℝ² => a 0) ↑(s ∪ u))
      (hsu : Interleaves s u) (hus : Interleaves u s)
      (hup : Across 1 s u) (hdown : Across (-1) u s) : Horton (s ∪ u)

private lemma Across.not_collinear (h : Across e s u)
    (hinj : Set.InjOn (fun a : ℝ² => a 0) (s : Set ℝ²)) ⦃a b c : ℝ²⦄
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ u) (hne : a ≠ b) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rcases lt_or_gt_of_ne (hinj.ne ha hb hne) with hab | hab
  · exact not_collinear_of_area (h ha hb hab hc)
  · rw [Set.insert_comm]
    exact not_collinear_of_area (h hb ha hab hc)

private lemma Horton.general (hs : Horton s) : NonTrilinear (s : Set ℝ²) := by
  induction hs with
  | single p =>
    intro a ha b hb _ _ hab
    exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  | @join s u _ _ hinj _ _ hup hdown ihs ihu =>
    have up := hup.not_collinear (hinj.mono (coe_subset.mpr subset_union_left))
    have down := hdown.not_collinear (hinj.mono (coe_subset.mpr subset_union_right))
    intro a ha b hb c hc hab hbc hac
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc
    · exact ihs ha hb hc hab hbc hac
    · exact up ha hb hc hab
    · rw [Set.pair_comm b c]
      exact up ha hc hb hac
    · rw [Set.insert_comm, Set.pair_comm a c]
      exact down hb hc ha hbc
    · rw [Set.insert_comm, Set.pair_comm a c]
      exact up hb hc ha hbc
    · rw [Set.pair_comm b c]
      exact down ha hc hb hac
    · exact down ha hb hc hab
    · exact ihu ha hb hc hab hbc hac

/-- No point of `s` lies strictly above (for `e = 1`) or strictly below (for `e = -1`)
a chord of `t` with its first coordinate strictly between those of the endpoints. -/
private def Clear (e : ℝ) (s t : Finset ℝ²) : Prop :=
  ∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → ∀ ⦃p⦄, p ∈ s →
    a 0 < p 0 → p 0 < b 0 → ¬ 0 < area e a b p

private lemma card_le_one_of_no_pair (hinj : Set.InjOn (fun a : ℝ² => a 0) (t : Set ℝ²))
    (h : ∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → a 0 < b 0 → False) : t.card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => hinj ha hb ?_
  exact le_antisymm (le_of_not_gt (h hb ha)) (le_of_not_gt (h ha hb))

-- For the upward direction, if a selected point `a` is in the lower half `s`, it
-- must be the only such point by interleaving. On either side of `a` there can be
-- at most one selected upper point: a nearer one would lie above the farther chord.
private lemma Clear.card_join (h : Clear e (s ∪ u) t) (ht : t ⊆ s ∪ u)
    (hinj : Set.InjOn (fun a : ℝ² => a 0) ↑(s ∪ u)) (hsu : Interleaves s u)
    (hup : Across e s u) (hdown : Across (-e) u s) (ih : t ⊆ u → t.card ≤ 3) :
    t.card ≤ 3 := by
  by_cases htu : t ⊆ u
  · exact ih htu
  obtain ⟨a, ha, hau⟩ := not_subset.mp htu
  have has := (mem_union.mp (ht ha)).resolve_right hau
  have hone : (t ∩ s).card ≤ 1 := by
    apply card_le_one_of_no_pair (hinj.mono (coe_subset.mpr (inter_subset_left.trans ht)))
    intro b hb c hc hbc
    obtain ⟨hbt, hbs⟩ := mem_inter.mp hb
    obtain ⟨hct, hcs⟩ := mem_inter.mp hc
    obtain ⟨p, hp, hbp, hpc⟩ := hsu hbs hcs hbc
    exact h hbt hct (mem_union_right _ hp) hbp hpc (hup hbs hcs hbc hp)
  have rest : t.erase a ⊆ u := by
    intro b hb
    obtain ⟨hne, hbt⟩ := mem_erase.mp hb
    exact (mem_union.mp (ht hbt)).resolve_left fun hbs =>
      hne (card_le_one.mp hone b (mem_inter.mpr ⟨hbt, hbs⟩) a (mem_inter.mpr ⟨ha, has⟩))
  have hi := hinj.mono (coe_subset.mpr ((erase_subset a t).trans ht))
  have left : ((t.erase a).filter fun b => b 0 < a 0).card ≤ 1 := by
    apply card_le_one_of_no_pair (hi.mono (coe_subset.mpr (filter_subset _ _)))
    intro b hb p hp hbp
    obtain ⟨hbe, _⟩ := mem_filter.mp hb
    obtain ⟨hpe, hpa⟩ := mem_filter.mp hp
    apply h (mem_of_mem_erase hbe) ha (ht (mem_of_mem_erase hpe)) hbp hpa
    rw [← area_rotate, ← area_neg]
    exact hdown (rest hbe) (rest hpe) hbp has
  have right : ((t.erase a).filter fun b => ¬ b 0 < a 0).card ≤ 1 := by
    apply card_le_one_of_no_pair (hi.mono (coe_subset.mpr (filter_subset _ _)))
    intro p hp b hb hpb
    obtain ⟨hpe, hpa⟩ := mem_filter.mp hp
    obtain ⟨hbe, _⟩ := mem_filter.mp hb
    have hap : a 0 < p 0 := lt_of_le_of_ne (le_of_not_gt hpa)
      (hinj.ne (ht ha) (ht (mem_of_mem_erase hpe)) (mem_erase.mp hpe).1.symm)
    apply h ha (mem_of_mem_erase hbe) (ht (mem_of_mem_erase hpe)) hap hpb
    rw [area_rotate, ← area_neg]
    exact hdown (rest hpe) (rest hbe) hpb has
  have hsum := card_filter_add_card_filter_not (s := t.erase a) (fun b => b 0 < a 0)
  have herase := card_erase_add_one ha
  omega

private lemma Horton.clear_card (hs : Horton s) (ht : t ⊆ s) (he : e = 1 ∨ e = -1)
    (h : Clear e s t) : t.card ≤ 3 := by
  induction hs with
  | single p => exact (card_le_card ht).trans (by simp)
  | @join s u _ _ hinj hsu hus hup hdown ihs ihu =>
    rcases he with rfl | rfl
    · apply h.card_join ht hinj hsu hup hdown
      exact fun htu => ihu htu fun _ ha _ hb _ hp => h ha hb (mem_union_right _ hp)
    · rw [union_comm] at h ht hinj
      apply h.card_join ht hinj hus hdown (by simpa only [neg_neg] using hup)
      exact fun hts => ihs hts fun _ ha _ hb _ hp => h ha hb (mem_union_right _ hp)

-- A chosen point of the opposite half makes any obstruction to clearness
-- an interior point of the hull, even if the obstruction itself was chosen.
private lemma Across.clear (h : Across e s u) (hc : c ∈ u) (hct : c ∈ t)
    (hempty : ∀ p ∈ s, p ∉ interior (convexHull ℝ (t : Set ℝ²))) : Clear e s (t ∩ s) := by
  intro a ha b hb p hp hap hpb hpos
  obtain ⟨hat, has⟩ := mem_inter.mp ha
  obtain ⟨hbt, hbs⟩ := mem_inter.mp hb
  apply hempty p hp
  apply inside_of_area hat hbt hct hpos
  · rw [← area_rotate]
    exact h hp hbs hpb hc
  · rw [area_rotate]
    exact h has hp hap hc

private lemma Horton.card_of_empty (hs : Horton s) (ht : t ⊆ s)
    (hempty : ∀ p ∈ s, p ∉ interior (convexHull ℝ (t : Set ℝ²))) : t.card ≤ 6 := by
  induction hs with
  | single p => exact (card_le_card ht).trans (by simp)
  | @join s u hs hu _ _ _ hup hdown ihs ihu =>
    have es := fun p (hp : p ∈ s) => hempty p (mem_union_left _ hp)
    have eu := fun p (hp : p ∈ u) => hempty p (mem_union_right _ hp)
    by_cases hts : t ⊆ s
    · exact ihs hts es
    by_cases htu : t ⊆ u
    · exact ihu htu eu
    obtain ⟨a, ha, hau⟩ := not_subset.mp htu
    obtain ⟨b, hb, hbs⟩ := not_subset.mp hts
    have has := (mem_union.mp (ht ha)).resolve_right hau
    have hbu := (mem_union.mp (ht hb)).resolve_left hbs
    have low := hs.clear_card inter_subset_right (.inl rfl) (hup.clear hbu hb es)
    have high := hu.clear_card inter_subset_right (.inr rfl) (hdown.clear has ha eu)
    have hcard := card_union_le (t ∩ s) (t ∩ u)
    rw [← inter_union_distrib_left, inter_eq_left.mpr ht] at hcard
    omega

-- Realization on prescribed abscissas. Keeping a free vertical offset `r` in
-- the induction hypothesis lets us raise a whole half without changing its type.
private def point (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

private def chain (n : ℕ) (x y : ℕ → ℝ) (r : ℝ) : Finset ℝ² :=
  (range n).image fun i => point (x i) (y i + r)

private lemma chain_inj (n : ℕ) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ) (r : ℝ) :
    Set.InjOn (fun a : ℝ² => a 0) (chain n x y r : Set ℝ²) := by
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  rw [hx.injective (show x i = x j from hab)]

-- For fixed indices the signed area grows linearly in the signed difference
-- of the offsets, with positive slope. There are only finitely many triples.
private lemma eventually_across (n : ℕ) (e : ℝ) (x y x' y' : ℕ → ℝ) :
    ∀ᶠ d : ℝ in atTop, ∀ r r' : ℝ, e * (r' - r) = d →
      Across e (chain n x y r) (chain n x' y' r') := by
  have bound : ∀ᶠ d : ℝ in atTop, ∀ i ∈ range n, ∀ j ∈ range n, ∀ k ∈ range n,
      x i < x j → -2 * area e (point (x i) (y i)) (point (x j) (y j))
        (point (x' k) (y' k)) < d * (x j - x i) := by
    simp only [eventually_all_finset]
    intro i _ j _ k _
    by_cases hij : x i < x j
    · filter_upwards [eventually_gt_atTop (-2 * area e (point (x i) (y i))
        (point (x j) (y j)) (point (x' k) (y' k)) / (x j - x i))] with d hd
      exact fun _ => (div_lt_iff₀ (sub_pos.mpr hij)).mp hd
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [bound] with d hd
  intro r r' heq a ha b hb hab c hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hc
  specialize hd i hi j hj k hk hab
  rw [← heq] at hd
  simp [area_eq, point] at hd ⊢
  linarith only [hd]

private lemma interleaves_chain {n : ℕ} {x x' : ℕ → ℝ} (y y' : ℕ → ℝ) (r r' : ℝ)
    (h : ∀ i < n, ∀ j < n, x i < x j → ∃ k < n, x i < x' k ∧ x' k < x j) :
    Interleaves (chain n x y r) (chain n x' y' r') := by
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  obtain ⟨k, hk, hik, hkj⟩ := h i (mem_range.mp hi) j (mem_range.mp hj) hab
  exact ⟨_, mem_image_of_mem _ (mem_range.mpr hk), hik, hkj⟩

private lemma chain_split (n : ℕ) (x f g : ℕ → ℝ) (d r : ℝ) :
    chain (n * 2) x (fun i => if i % 2 = 0 then f (i / 2) else g (i / 2) + d) r =
      chain n (fun i => x (2 * i)) f r ∪ chain n (fun i => x (2 * i + 1)) g (d + r) := by
  ext p
  simp only [chain, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases he : i % 2 = 0
    · left
      refine ⟨i / 2, by omega, ?_⟩
      rw [ite_eq_left he, show 2 * (i / 2) = i by omega]
    · right
      refine ⟨i / 2, by omega, ?_⟩
      rw [ite_eq_right he, show 2 * (i / 2) + 1 = i by omega, add_assoc]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨2 * i, by omega, ?_⟩
      rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega]
    · refine ⟨2 * i + 1, by omega, ?_⟩
      rw [ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega, add_assoc]

private lemma exists_horton (m : ℕ) (x : ℕ → ℝ) (hx : StrictMono x) :
    ∃ y : ℕ → ℝ, ∀ r, Horton (chain (2 ^ m) x y r) := by
  induction m generalizing x with
  | zero =>
    refine ⟨fun _ => 0, fun r => ?_⟩
    simp only [chain, pow_zero, range_one, image_singleton]
    exact Horton.single _
  | succ m ih =>
    let even := fun i => x (2 * i)
    let odd := fun i => x (2 * i + 1)
    obtain ⟨f, hf⟩ := ih even fun _ _ h => hx (by omega)
    obtain ⟨g, hg⟩ := ih odd fun _ _ h => hx (by omega)
    obtain ⟨d, hup, hdown⟩ := ((eventually_across (2 ^ m) 1 even f odd g).and
      (eventually_across (2 ^ m) (-1) odd g even f)).exists
    refine ⟨fun i => if i % 2 = 0 then f (i / 2) else g (i / 2) + d, fun r => ?_⟩
    rw [pow_succ, chain_split]
    refine Horton.join (hf r) (hg (d + r)) ?_ ?_ ?_ (hup _ _ (by ring)) (hdown _ _ (by ring))
    · rw [← chain_split]
      exact chain_inj _ hx _ _
    · apply interleaves_chain
      intro i hi j _ hij
      have h : 2 * i < 2 * j := hx.lt_iff_lt.mp hij
      exact ⟨i, hi, hx (by omega), hx (by omega)⟩
    · apply interleaves_chain
      intro i _ j hj hij
      have h : 2 * i + 1 < 2 * j + 1 := hx.lt_iff_lt.mp hij
      exact ⟨j, hj, hx (by omega), hx (by omega)⟩

end

/-- **Erdős problem 216 fails for $k \ge 7$.** For any $k \ge 7$ and any natural number $N$,
there is a finite set $S$ of at least $N$ points in the plane, no three collinear, with no
empty convex $k$-gon. Thus the [existence claim](empty-convex-polygon-number-exists-from.md)
is false. An empty convex $k$-gon would be a $k$-point subset $T$ of $S$ with no vertex in the
convex hull of the other vertices and no point of $S$ in the interior of the convex hull of $T$.

Sources:
- T. F. Bloom, Erdős Problems, [Problem #216](https://www.erdosproblems.com/216)
  (not read; unverified).
- [J. D. Horton, *Sets with no empty convex 7-gons*, Canad. Math. Bull. 26 (1983)
  (pp. 482–484)][horton1983empty] (not read; unverified).
-/
public theorem emptyConvexPolygonNumberExistsFromSeven_refuted :
    ¬ emptyConvexPolygonNumberExistsFromSeven := by
  rintro ⟨k, hk, N, hN⟩
  have hx : StrictMono (fun i : ℕ => (i : ℝ)) := fun _ _ h => Nat.cast_lt.mpr h
  obtain ⟨y, hy⟩ := exists_horton N _ hx
  have hcard : N ≤ (chain (2 ^ N) Nat.cast y 0).card := by
    unfold chain
    rw [card_image_of_injective, card_range]
    · exact Nat.lt_two_pow_self.le
    · exact fun i j hij => hx.injective (congrArg (fun p : ℝ² => p 0) hij)
  obtain ⟨t, ht, htk, _, hempty⟩ := hN _ hcard (hy 0).general
  have := (hy 0).card_of_empty ht hempty
  omega

end MathlibExt.Geometry.EmptyConvexPolygonNumberErdosProblem216Wanted
