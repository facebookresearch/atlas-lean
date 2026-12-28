/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Schur's conjecture on simplices in diameter graphs (Oberwolfach Reports 02/2013)

Oberwolfach workshop Graph Theory (2013), J. Pach, Geometric graph theory, Conjecture 1 (Schur): for
every `n ≥ d + 1`, the maximum number of `(d - 1)`-dimensional simplices in the graph of diameters
of a set of `n` points in `ℝ^d` is `n`.
-/

module

public import MathlibExt.Geometry.SchurDiameterSimplex.Counting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Geometry.SchurDiameterSimplexOWR12330Problem006Wanted

/-!
Source: J. Pach, Geometric graph theory, in Graph Theory, Oberwolfach Reports 10 (2013), Report
02/2013, p. 86, Conjecture 1, DOI 10.4171/OWR/2013/02. UnsolvedMath record UM-30002265
(`OWR-12330-006`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The diameter graph of a finite set `S ⊆ ℝ^d` of diameter `1` joins two points at distance `1`; its
`(d - 1)`-dimensional simplices are the `d`-cliques, i.e. the `d`-element subsets of `S` whose
points are pairwise at distance `1` (`unitSimplices`). "The maximum number is `n`" is stated as
`IsGreatest` over all `n`-point sets of diameter `1` (`Metric.diam = 1`), so it contains both the
upper bound and its attainment, as in Kupavskii-Polyanskii's Conjecture 1 (`D_d(d, n) = n` for `n ≥
d + 1`). The UnsolvedMath record writes `d ≠ 3` because Schur, Perles, Martini and Kupitz had
settled `d = 3`; the statement covers every `d ≥ 1` (for `d = 1` it is immediate; `ℝ⁰` has no set of
diameter `1`).
-/

open Classical in
/-- The `(d - 1)`-dimensional simplices of the diameter graph of a finite set `S ⊆ ℝ^d` of diameter
`1`: the `d`-element subsets of `S` whose points are pairwise at distance `1` (the `d`-cliques of
the graph joining two points of `S` at distance `1`). -/
noncomputable def unitSimplices {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  (S.powersetCard d).filter fun T =>
    (T : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => dist x y = 1

/-- Schur's conjecture: for `d ≥ 1` and `n ≥ d + 1`, the maximum number of `(d - 1)`-dimensional
simplices in the diameter graph of a set of `n` points of `ℝ^d` of diameter `1` is `n`. -/
def schurDiameterSimplexMax : Prop :=
  ∀ d n : ℕ, 1 ≤ d → d + 1 ≤ n →
    IsGreatest {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)), S.card = n ∧
      Metric.diam (S : Set (EuclideanSpace ℝ (Fin d))) = 1 ∧ (unitSimplices S).card = k} n

open Finset

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma mem_unitSimplices {S A : Finset E} :
    A ∈ unitSimplices S ↔ A ⊆ S ∧ A.card = d ∧
      (A : Set E).Pairwise fun x y => dist x y = 1 := by
  classical
  simp only [unitSimplices, mem_filter, mem_powersetCard, and_assoc]

/-- The number of unit simplices in a finite set of diameter at most one in positive
dimension `d` is at most the number of points. -/
theorem card_unitSimplices_le (hd : 0 < d) (S : Finset E)
    (hs : Metric.diam (S : Set E) ≤ 1) : (unitSimplices S).card ≤ S.card :=
  EuclideanGeometry.DiameterSimplex.card_le hd
    (fun _ hx _ hy => (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy).trans hs)
    (fun _ ha => (mem_unitSimplices.mp ha).1) (fun _ ha => (mem_unitSimplices.mp ha).2.1)
    (fun _ ha => (mem_unitSimplices.mp ha).2.2)

/- Fix `d - 1` coordinate vertices of a regular simplex. The remaining two
vertices are the endpoints of an arc: every point of the arc completes the
fixed vertices to a unit simplex, and the arc has diameter one. We use the
same parametrization in dimension one, when the arc is just a segment. -/
private lemma arc_bound {m r s t u v : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : m * u ^ 2 + 2 * r * u = 1 / 4 + s * (1 - s))
    (hf : m * v ^ 2 + 2 * r * v = 1 / 4 + t * (1 - t)) :
    (s - t) ^ 2 + m * (u - v) ^ 2 ≤ 1 := by
  have b (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (s - t) ^ 2 + (s * (1 - s) - t * (1 - t)) ≤ 1 := by
    rcases le_total s t with h | h
    · nlinarith [hs.1, ht.2, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]
    · nlinarith [hs.2, ht.1, mul_nonneg (sub_nonneg.mpr h) ht.1]
  rcases le_total v u with h | h
  · have h' := mul_nonneg (mul_nonneg hm hv) (sub_nonneg.mpr h)
    nlinarith only [he, hf, h', mul_nonneg hr (sub_nonneg.mpr h), b s t hs ht]
  · have h' := mul_nonneg (mul_nonneg hm hu) (sub_nonneg.mpr h)
    nlinarith only [he, hf, h', mul_nonneg hr (sub_nonneg.mpr h), b t s ht hs]

private lemma arc (hd : 0 < d) :
    ∃ (A : Finset E) (q : ℝ → E), A.card + 1 = d ∧
      (A : Set E).Pairwise (fun x y => dist x y = 1) ∧ Function.Injective q ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ A, dist (q t) x = 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (q s) (q t) ≤ 1) ∧
      dist (q 0) (q 1) = 1 := by
  classical
  let o : Fin d := ⟨0, hd⟩
  let I := (univ : Finset (Fin d)).erase o
  let m : ℝ := I.card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let r : ℝ := √(1 / 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let p (i : Fin d) : E := WithLp.toLp 2 fun k => if k = i then r else 0
  have hp (i j : Fin d) (h : i ≠ j) : dist (p i) (p j) = 1 := by
    have hsq : dist (p i) (p j) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, ← add_sum_erase _ _ (mem_univ i),
        sum_eq_single_of_mem j (mem_erase.mpr ⟨h.symm, mem_univ j⟩) (by
          intro k hk hkj
          simp [p, ne_of_mem_erase hk, hkj])]
      simp [p, h, h.symm, Real.dist_eq, hr2]
      norm_num
    nlinarith [dist_nonneg (x := p i) (y := p j)]
  have hinj : Function.Injective p := by
    intro i j e
    by_contra h
    have := hp i j h
    rw [e, dist_self] at this
    exact zero_ne_one this
  have root (t : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ (t ∈ Set.Icc (0 : ℝ) 1 →
      m * u ^ 2 + 2 * r * u = 1 / 4 + t * (1 - t)) := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · let f (u : ℝ) := m * u ^ 2 + 2 * r * u
      have h : 1 / 4 + t * (1 - t) ∈ Set.Icc (f 0) (f r) := by
        unfold f
        constructor
        · nlinarith [ht.1, ht.2]
        · nlinarith [mul_nonneg hm (sq_nonneg r), sq_nonneg (t - 1 / 2)]
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc hr (show ContinuousOn f _ by
        unfold f; fun_prop) h
      exact ⟨u, hu.1, fun _ => he⟩
    exact ⟨0, le_rfl, fun h => (ht h).elim⟩
  choose u hu he using root
  let q (t : ℝ) : E := WithLp.toLp 2 fun k => if k = o then t - 1 / 2 else -u t
  have hq (s t : ℝ) : dist (q s) (q t) ^ 2 = (s - t) ^ 2 + m * (u s - u t) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, ← add_sum_erase _ _ (mem_univ o)]
    have h (k) (hk : k ∈ I) : dist (q s k) (q t k) ^ 2 = (u s - u t) ^ 2 := by
      simp [q, ne_of_mem_erase hk, Real.dist_eq]
    rw [sum_congr (show univ.erase o = I from rfl) h]
    simp [q, Real.dist_eq, m, nsmul_eq_mul]
  have hle (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist (q s) (q t) ≤ 1 := by
    have b := arc_bound hm hr hs ht (hu s) (hu t) (he s hs) (he t ht)
    rw [← hq] at b
    nlinarith
  refine ⟨I.image p, q, ?_, ?_, ?_, ?_, hle, ?_⟩
  · rw [card_image_of_injective _ hinj]
    simpa [I] using card_erase_add_one (mem_univ o)
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact hp i j (fun e => hne (congrArg p e))
  · intro s t h
    have e := congrArg (fun v : E => v o) h
    simpa [q] using e
  · intro t ht x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hio : i ≠ o := ne_of_mem_erase hi
    have h (k) (hk : k ∈ I) : dist (q t k) (p i k) ^ 2 =
        u t ^ 2 + if k = i then r ^ 2 + 2 * r * u t else 0 := by
      by_cases hki : k = i <;> simp [q, p, ne_of_mem_erase hk, hki, Real.dist_eq, hio]
      ring
    have hsq : dist (q t) (p i) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, ← add_sum_erase _ _ (mem_univ o),
        sum_congr (show univ.erase o = I from rfl) h, sum_add_distrib, sum_ite_eq',
        ite_eq_left hi, sum_const, nsmul_eq_mul]
      simp [q, p, hio.symm]
      dsimp [m] at he
      nlinarith [he t ht]
    nlinarith [dist_nonneg (x := q t) (y := p i)]
  · have b := hle 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    nlinarith [hq 0 1, mul_nonneg hm (sq_nonneg (u 0 - u 1)),
      dist_nonneg (x := q 0) (y := q 1)]

private lemma add_unit_vertex {A : Finset E} {x : E}
    (ha : (A : Set E).Pairwise fun u v => dist u v = 1) (hx : ∀ a ∈ A, dist x a = 1) :
    ((insert x A : Finset E) : Set E).Pairwise fun u v => dist u v = 1 := by
  intro u hu v hv hne
  rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
  · exact (hne rfl).elim
  · exact hx _ hv'
  · rw [dist_comm]; exact hx _ hu'
  · exact ha hu' hv' hne

/- All `d + 1` facets of the full unit simplex count. Each extra point on
the open arc gives a new simplex with the fixed face. -/
private lemma attain (hd : 0 < d) (n : ℕ) (hn : d + 1 ≤ n) :
    ∃ S : Finset E, S.card = n ∧ Metric.diam (S : Set E) = 1 ∧ (unitSimplices S).card = n := by
  classical
  obtain ⟨A, q, ha, hu, hi, hq, hle, h01⟩ := arc hd
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : q t ∉ A := by
    intro h
    have := hq t ht _ h
    rw [dist_self] at this
    exact zero_ne_one this
  let Q := insert (q 0) (insert (q 1) A)
  have hQ : Q.card = d + 1 := by
    have h : q 0 ∉ insert (q 1) A := by simp [hi.ne zero_ne_one, hne 0 h0]
    unfold Q
    rw [card_insert_of_notMem h, card_insert_of_notMem (hne 1 h1), ha]
  have qu : (Q : Set E).Pairwise fun u v => dist u v = 1 := by
    refine add_unit_vertex (add_unit_vertex hu (hq 1 h1)) ?_
    intro a h
    rcases mem_insert.mp h with rfl | h
    · exact h01
    · exact hq 0 h0 a h
  have hinf : (q '' Set.Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite zero_lt_one).image hi.injOn
  obtain ⟨T, ht, htc⟩ := hinf.exists_subset_card_eq (n - (d + 1))
  have td : Disjoint T Q := by
    refine disjoint_left.mpr ?_
    intro x hx
    obtain ⟨t, h, rfl⟩ := ht hx
    simp [Q, hi.ne h.1.ne', hi.ne h.2.ne, hne t ⟨h.1.le, h.2.le⟩]
  have aq : A ⊆ Q := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have ta (x) (hx : x ∈ T) : x ∉ A := fun h => disjoint_left.mp td hx (aq h)
  have tq (x) (hx : x ∈ T) : ∃ t ∈ Set.Icc (0 : ℝ) 1, q t = x := by
    obtain ⟨t, h, rfl⟩ := ht hx
    exact ⟨t, ⟨h.1.le, h.2.le⟩, rfl⟩
  let S := T ∪ Q
  have hs : S.card = n := by
    unfold S
    rw [card_union_of_disjoint td, htc, hQ]; omega
  have qs : Q ⊆ S := subset_union_right
  have hmem (x) (hx : x ∈ S) : x ∈ A ∨ ∃ t ∈ Set.Icc (0 : ℝ) 1, q t = x := by
    rcases mem_union.mp hx with h | h
    · exact Or.inr (tq x h)
    rcases mem_insert.mp h with rfl | h
    · exact Or.inr ⟨0, h0, rfl⟩
    rcases mem_insert.mp h with rfl | h
    · exact Or.inr ⟨1, h1, rfl⟩
    exact Or.inl h
  have hdiam : Metric.diam (S : Set E) = 1 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le zero_le_one
      intro x hx y hy
      rcases hmem x hx with h | ⟨s, h, rfl⟩ <;> rcases hmem y hy with k | ⟨t, k, rfl⟩
      · by_cases e : x = y
        · simp [e]
        exact (hu h k e).le
      · rw [dist_comm]; exact (hq t k _ h).le
      · exact (hq s h _ k).le
      · exact hle s h t k
    · exact h01 ▸ Metric.dist_le_diam_of_mem S.finite_toSet.isBounded
        (qs (mem_insert_self _ _)) (qs (mem_insert_of_mem (mem_insert_self _ _)))
  refine ⟨S, hs, hdiam, le_antisymm ((card_unitSimplices_le hd S hdiam.le).trans hs.le) ?_⟩
  let G := T.image fun x => insert x A
  have hg : G.card = T.card := by
    apply card_image_iff.mpr
    intro x hx y _ he
    change insert x A = insert y A at he
    have hx' : x ∈ insert y A := by rw [← he]; exact mem_insert_self _ _
    exact (mem_insert.mp hx').resolve_right (ta x hx)
  have hdis : Disjoint G (Q.powersetCard d) := by
    refine disjoint_left.mpr ?_
    intro B hb hb'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact disjoint_left.mp td hx ((mem_powersetCard.mp hb').1 (mem_insert_self _ _))
  have hsub : G ∪ Q.powersetCard d ⊆ unitSimplices S := by
    intro B hb
    apply mem_unitSimplices.mpr
    rcases mem_union.mp hb with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      have hxA := ta x hx
      obtain ⟨t, hts, rfl⟩ := tq x hx
      exact ⟨insert_subset (mem_union_left _ hx) (Subset.trans aq qs),
        (card_insert_of_notMem hxA).trans ha, add_unit_vertex hu (hq t hts)⟩
    · obtain ⟨hbq, hbc⟩ := mem_powersetCard.mp h
      exact ⟨Subset.trans hbq qs, hbc, qu.mono (show (B : Set E) ⊆ Q from hbq)⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis, hg, htc, card_powersetCard, hQ, Nat.choose_succ_self_right] at hc
  omega

/--
Resolved true: Kupavskii and Polyanskii proved Schur's conjecture in every dimension: for `n ≥ d +
1` the maximum number of `d`-cliques (equivalently `(d - 1)`-dimensional simplices) in a diameter
graph on `n` vertices in `ℝ^d` is `n`. Source: J. Pach, Geometric graph theory, in Graph Theory,
Oberwolfach Reports 10 (2013), Report 02/2013, p. 86, Conjecture 1, DOI 10.4171/OWR/2013/02;
resolution: A. B. Kupavskii and A. Polyanskii, Proof of Schur's conjecture in R^d, Combinatorica 37
(2017), DOI 10.1007/s00493-016-3340-y, arXiv:1402.3694, Theorem 5(1): Schur's conjecture holds in
R^d, where Conjecture 1 (Schur et al.) is D_d(d, n) = n for n ≥ d + 1, D_d(l, n) being the maximum
number of l-cliques in a diameter graph on n vertices in R^d, https://arxiv.org/abs/1402.3694.
-/
theorem schurDiameterSimplexMax_holds : schurDiameterSimplexMax := by
  intro d n hd hn
  refine ⟨attain hd n hn, ?_⟩
  rintro k ⟨S, hs, hdiam, rfl⟩
  exact (card_unitSimplices_le hd S hdiam.le).trans hs.le

end MathlibExt.Geometry.SchurDiameterSimplexOWR12330Problem006Wanted
