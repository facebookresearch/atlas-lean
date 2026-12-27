/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.BoundaryComplex
public import MathlibExt.Geometry.Polytope.EulerPoincare
public import MathlibExt.Combinatorics.CyclicPolytopeFaceCount
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.KreinMilman
import MathlibExt.Analysis.Convex.Straszewicz

/-!
# The upper bound theorem for convex polytopes

McMullen's upper bound theorem bounds the number of proper faces in each dimension by the
corresponding face number of the cyclic polytope with the same dimension and number of vertices.

We center the vertices at their barycenter and perturb the inequalities of the polar in the dual
of their direction space. Each nonempty proper face has an affine basis whose indices are active
together at a vertex of the perturbed polar. A generic linear objective partitions subsets of
active indices into Boolean intervals. Counting the intervals on facets bounds the h-vector
entries, and reversing the objective gives their symmetry.
-/

public section

open Set Finset
open scoped Pointwise
open MathlibExt.Geometry.Polytope
open MathlibExt.Combinatorics.UpperBoundSimplicialSpheresWanted.Combinatorics
open UpperBoundSimplicialSpheresProblem (cyclicH cyclicPolytopeFaceCount)

namespace MathlibExt.Geometry.Polytope.FaceNumbersWanted

variable {n : ℕ}

private abbrev hull (s : Finset (EuclideanSpace ℝ (Fin n))) :=
  convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n)))

private theorem face_inter_span {s : Finset (EuclideanSpace ℝ (Fin n))}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : F ∈ faces s) (hne : F.Nonempty) :
    hull s ∩ (affineSpan ℝ F : Set (EuclideanSpace ℝ (Fin n))) = F := by
  obtain ⟨l, hl⟩ := hF hne
  change F = l.toExposed (hull s) at hl
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ l.toExposed (hull s) := by rwa [← hl]
  have he : F.EqOn l.toLinearMap.toAffineMap (AffineMap.const ℝ _ (l x)) := by
    intro y hy
    have hy' : y ∈ l.toExposed (hull s) := by rwa [← hl]
    exact (hx'.2 y hy'.1).antisymm (hy'.2 x hx'.1)
  refine Subset.antisymm (fun y hy => ?_) (fun y hy => ⟨hF.subset hy, mem_affineSpan ℝ hy⟩)
  rw [hl]
  have hy' : l y = l x := AffineMap.eqOn_affineSpan he hy.2
  exact ⟨hy.1, fun z hz => hy' ▸ hx'.2 z hz⟩

private theorem faceNumber_zero (s : Finset (EuclideanSpace ℝ (Fin n))) :
    faceNumber s 0 = ((hull s).extremePoints ℝ).ncard := by
  have he := exposedPoints_subset_extremePoints (𝕜 := ℝ) (A := hull s)
  have hclosed := ((extremePoints_finite s).subset he).isClosed
  have hconv : Convex ℝ (hull s) := convex_convexHull ℝ _
  have hcompact : IsCompact (hull s) := s.finite_toSet.isCompact_convexHull ℝ
  have hrev := MathlibExt.Analysis.Convex.Straszewicz.straszewicz_theorem hcompact hconv
  rw [hclosed.closure_eq] at hrev
  rw [← he.antisymm hrev, faceNumber, eq_comm]
  refine Set.ncard_congr (fun x _ => {x}) ?_ ?_ ?_
  · intro x hx
    refine ⟨mem_exposedPoints_iff_exposed_singleton.mp hx, singleton_nonempty _, ?_⟩
    simp [AffineSubspace.affineSpan_singleton, AffineSubspace.direction_singleton]
  · intro x y _ _ h
    exact Set.singleton_injective h
  · rintro F ⟨hF, ⟨x, hx⟩, hz⟩
    have hbot := Submodule.finrank_eq_zero.mp hz
    have huniq (y) (hy : y ∈ F) : y = x := by
      have h := AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hx)
      rwa [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h
    have hF' : F = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, huniq⟩
    exact ⟨x, mem_exposedPoints_iff_exposed_singleton.mpr (hF' ▸ hF), hF'.symm⟩

private theorem nonempty_of_dim_pos {s : Finset (EuclideanSpace ℝ (Fin n))}
    (h : 0 < dim s) : s.Nonempty := by
  by_contra hn
  rw [dim, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.coe_empty, convexHull_empty,
    direction_affineSpan, vectorSpan_empty, finrank_bot] at h
  exact (Nat.lt_irrefl 0) h

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev direction (F : Set (Space n)) := (affineSpan ℝ F).direction

private noncomputable def facesOfDim (s : Finset (Space n)) (k : ℕ) : Set (Set (Space n)) :=
  {F | F ∈ faces s ∧ F.Nonempty ∧ Module.finrank ℝ (direction F) = k}

private theorem exists_face_support {s : Finset (Space n)} {F : Set (Space n)}
    (hF : F ∈ faces s) {x : Space n} (hx : x ∈ F) :
    ∃ l : StrongDual ℝ (Space n), (∀ y ∈ hull s, l y ≤ l x) ∧
      ∀ y ∈ hull s, l y = l x ↔ y ∈ F := by
  obtain ⟨l, hl⟩ := hF ⟨x, hx⟩
  change F = l.toExposed (hull s) at hl
  have hx' : x ∈ l.toExposed (hull s) := by rwa [← hl]
  refine ⟨l, hx'.2, fun y hy => ?_⟩
  rw [hl]
  exact ⟨fun e => ⟨hy, fun z hz => e ▸ hx'.2 z hz⟩,
    fun h => (hx'.2 y hy).antisymm (h.2 x hx'.1)⟩

section Partition

variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]

/-- A partition of the subsets of the facets into Boolean intervals. -/
private structure Intervals (A R : P → Finset ι) : Prop where
  sub (p) : R p ⊆ A p
  unique (T : Finset ι) : (∃ p, T ⊆ A p) → ∃! p, R p ⊆ T ∧ T ⊆ A p

private noncomputable def rankFaces (A : P → Finset ι) (j : ℕ) : Finset (Finset ι) := by
  classical
  exact (univ.powersetCard j).filter fun T => ∃ p, T ⊆ A p

private noncomputable def hEntry (R : P → Finset ι) (j : ℕ) : ℕ :=
  (univ.filter fun p => (R p).card = j).card

omit [Fintype ι] in
private theorem interval_count {U D : Finset ι} (h : D ⊆ U) (j : ℕ) :
    ((U.powersetCard j).filter (D ⊆ ·)).card =
      if D.card ≤ j then (U.card - D.card).choose (j - D.card) else 0 := by
  classical
  split_ifs with hj
  · rw [← card_sdiff_of_subset h, ← card_powersetCard]
    apply card_bij (fun T _ => T \ D)
    · intro T hT
      obtain ⟨hT, hDT⟩ := mem_filter.mp hT
      obtain ⟨hTU, hc⟩ := mem_powersetCard.mp hT
      refine mem_powersetCard.mpr ⟨fun _ hx => ?_, by rw [card_sdiff_of_subset hDT, hc]⟩
      exact Finset.mem_sdiff.mpr ⟨hTU (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    · intro T hT S hS he
      have hDT := (mem_filter.mp hT).2
      have hDS := (mem_filter.mp hS).2
      simpa only [Finset.sdiff_union_of_subset hDT, Finset.sdiff_union_of_subset hDS] using
        congrArg (· ∪ D) he
    · intro S hS
      obtain ⟨hS, hc⟩ := mem_powersetCard.mp hS
      have hd : Disjoint S D := disjoint_left.mpr fun i hi => (mem_sdiff.mp (hS hi)).2
      refine ⟨S ∪ D, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset
        (hS.trans sdiff_subset) h, ?_⟩, subset_union_right⟩, ?_⟩
      · rw [card_union_of_disjoint hd, hc]
        omega
      · ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h' => h'.1.resolve_right h'.2, fun h' => ⟨Or.inl h', disjoint_left.mp hd h'⟩⟩
  · apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS, hDS⟩ := mem_filter.mp hS
    exact hj ((Finset.card_le_card hDS).trans_eq (mem_powersetCard.mp hS).2)

private theorem Intervals.transform {A R : P → Finset ι} (H : Intervals A R) {d : ℕ}
    (hd : ∀ p, (A p).card = d) (j : ℕ) :
    (rankFaces A j).card =
      ∑ i ∈ range (j + 1), (d - i).choose (j - i) * hEntry R i := by
  classical
  let L := rankFaces A j
  have hmem {T : Finset ι} : T ∈ L ↔ T.card = j ∧ ∃ p, T ⊆ A p := by
    simp [L, rankFaces]
  let B (p : P) := ((A p).powersetCard j).filter (R p ⊆ ·)
  have hB (T : Finset ι) (p : P) :
      T ∈ B p ↔ T.card = j ∧ R p ⊆ T ∧ T ⊆ A p := by simp [B, and_comm, and_assoc]
  have hc : L.card = ∑ p, (B p).card := by
    calc
      L.card = ∑ T ∈ L, ∑ p : P, (if T ∈ B p then 1 else 0 : ℕ) := by
        rw [Finset.card_eq_sum_ones L]
        apply sum_congr rfl
        intro T hT
        obtain ⟨p, hp, hu⟩ := H.unique T (hmem.mp hT).2
        have he q : T ∈ B q ↔ q = p := ⟨fun h => hu q (hB _ _ |>.mp h).2,
          fun h => h ▸ (hB _ _).mpr ⟨(hmem.mp hT).1, hp⟩⟩
        simp [he]
      _ = ∑ p, (B p).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter]
        have he : L.filter (· ∈ B p) = B p := by
          ext T
          exact mem_filter.trans (and_iff_right_of_imp fun h =>
            hmem.mpr ⟨((hB T p).mp h).1, p, ((hB T p).mp h).2.2⟩)
        simp [he]
  rw [hc]
  calc
    ∑ p, (B p).card = ∑ p, ∑ i ∈ range (j + 1),
        if (R p).card = i then (d - i).choose (j - i) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [interval_count (H.sub p), hd]
      by_cases h : (R p).card ≤ j <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [hEntry, mul_comm]

omit [DecidableEq ι] [Fintype ι] in
private theorem Intervals.invariant [Finite ι] {A R S : P → Finset ι} (H : Intervals A R)
    (K : Intervals A S) {d : ℕ} (hd : ∀ p, (A p).card = d) (j : ℕ) :
    hEntry R j = hEntry S j := by
  classical
  let instIndexFintype := Fintype.ofFinite ι
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he := (H.transform hd j).symm.trans (K.transform hd j)
    simp only [sum_range_succ, Nat.sub_self, Nat.choose_zero_right, one_mul] at he
    have hsum : ∑ i ∈ range j, (d - i).choose (j - i) * hEntry R i =
        ∑ i ∈ range j, (d - i).choose (j - i) * hEntry S i :=
      sum_congr rfl fun i hi => by rw [ih i (mem_range.mp hi)]
    omega

omit [Fintype ι] [Fintype P] in
private theorem Intervals.link {A R : P → Finset ι} (H : Intervals A R) (i : ι) :
    Intervals (fun p : {p // i ∈ A p} => (A p).erase i) (fun p => (R p).erase i) where
  sub p := erase_subset_erase _ (H.sub p)
  unique T h := by
    obtain ⟨v, hv⟩ := h
    have hi : i ∉ T := fun h => notMem_erase _ _ (hv h)
    obtain ⟨p, ⟨hp₁, hp₂⟩, hu⟩ := H.unique (insert i T)
      ⟨v, insert_subset v.property (hv.trans (erase_subset _ _))⟩
    have hpi : i ∈ A p := hp₂ (mem_insert_self _ _)
    refine ⟨⟨p, hpi⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      exact (mem_insert.mp (hp₁ (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hi (e ▸ hx), hp₂ (mem_insert_of_mem hx)⟩
    · rintro ⟨q, hq⟩ ⟨h₁, h₂⟩
      apply Subtype.ext
      apply hu
      refine ⟨?_, insert_subset hq (h₂.trans (erase_subset _ _))⟩
      intro x hx
      by_cases he : x = i
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem (h₁ (mem_erase.mpr ⟨he, hx⟩))

end Partition

section UpperEntries

variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]

omit [Fintype ι] [DecidableEq ι] in
private theorem entry_sum (R : P → Finset ι) (j : ℕ) :
    hEntry R j = ∑ p, if (R p).card = j then 1 else 0 := by
  classical
  simp [hEntry]

omit [Fintype ι] in
private theorem link_entry_sum (A R : P → Finset ι) (i : ι) (j : ℕ) :
    hEntry (fun p : {p // i ∈ A p} => (R p).erase i) j =
      ∑ p, if i ∈ A p ∧ ((R p).erase i).card = j then 1 else 0 := by
  classical
  rw [entry_sum, ← sum_subtype (univ.filter fun p => i ∈ A p) (by simp)
    (fun p => if ((R p).erase i).card = j then 1 else 0), sum_filter]
  exact sum_congr rfl fun p _ => by split_ifs <;> simp_all

omit [DecidableEq ι] in
/-- Sum the entries of index `j` over the links. An interval starting at rank `j` contributes
once for each of its `d - j` free indices. An interval starting at rank `j + 1` contributes
once for each index in its lower endpoint. An orientation placing a given facet first bounds
that facet's contribution by the full entry of index `j`. -/
private theorem Intervals.recurrence {A R : P → Finset ι} (H : Intervals A R) {d : ℕ}
    (hd : ∀ p, (A p).card = d) (hfront : ∀ i, ∃ S, Intervals A S ∧ ∀ p, i ∉ S p)
    (j : ℕ) (hj : j < d) :
    (d - j) * hEntry R j + (j + 1) * hEntry R (j + 1) ≤ Fintype.card ι * hEntry R j := by
  classical
  let L i := hEntry (fun p : {p // i ∈ A p} => (R p).erase i) j
  have hL (i) : L i ≤ hEntry R j := by
    obtain ⟨S, H', hS⟩ := hfront i
    have hc (p : {p // i ∈ A p}) : ((A p).erase i).card = d - 1 := by
      rw [card_erase_of_mem p.property, hd]
    dsimp only [L]
    rw [(H.link i).invariant (H'.link i) hc, H.invariant H' hd, link_entry_sum, entry_sum]
    apply sum_le_sum
    intro p _
    rw [erase_eq_of_notMem (hS p)]
    split_ifs <;> simp_all
  have hp (p) : ∑ i, (if i ∈ A p ∧ ((R p).erase i).card = j then 1 else 0 : ℕ) =
      (if (R p).card = j then d - j else 0) +
      (if (R p).card = j + 1 then j + 1 else 0) := by
    have he (i) : (if i ∈ A p ∧ ((R p).erase i).card = j then 1 else 0 : ℕ) =
        (if (R p).card = j then (if i ∈ A p \ R p then 1 else 0) else 0) +
        (if (R p).card = j + 1 then (if i ∈ R p then 1 else 0) else 0) := by
      by_cases hi : i ∈ R p
      · have hiA := H.sub p hi
        have hpos := card_pos.mpr (show (R p).Nonempty from ⟨i, hi⟩)
        have hiff : (R p).card - 1 = j ↔ (R p).card = j + 1 := by omega
        simp [hiA, hi, card_erase_of_mem, hiff]
      · by_cases hj' : (R p).card = j <;> simp [hi, hj']
    simp_rw [he]
    rw [sum_add_distrib, sum_ite_irrel, sum_ite_irrel]
    simp only [sum_const_zero, ← sum_filter, sum_const, smul_eq_mul, mul_one,
      filter_mem_eq_inter, Finset.univ_inter, card_sdiff_of_subset (H.sub p), hd]
    split_ifs <;> omega
  calc
    _ = ∑ p, ((if (R p).card = j then d - j else 0) +
          (if (R p).card = j + 1 then j + 1 else 0)) := by
      rw [sum_add_distrib]
      simp only [← sum_filter, sum_const, smul_eq_mul, hEntry, mul_comm]
    _ = ∑ i, L i := by
      simp_rw [← hp]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (link_entry_sum A R i j).symm
    _ ≤ ∑ _i : ι, hEntry R j := sum_le_sum fun i _ => hL i
    _ = _ := by simp

omit [DecidableEq ι] in
private theorem Intervals.entry_bound {A R : P → Finset ι} (H : Intervals A R) {d m : ℕ}
    (hd : ∀ p, (A p).card = d) (hm : Fintype.card ι = m) (hdm : d < m)
    (hfront : ∀ i, ∃ S, Intervals A S ∧ ∀ p, i ∉ S p) (j : ℕ) (hj : j ≤ d) :
    hEntry R j ≤ (m - d - 1 + j).choose j := by
  classical
  induction j with
  | zero =>
    rw [Nat.choose_zero_right]
    have he := H.transform hd 0
    have hzero : (rankFaces A 0).card = hEntry R 0 := by
      simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        Nat.choose_zero_right, one_mul] using he
    rw [← hzero]
    exact (card_filter_le _ _).trans_eq (by simp)
  | succ j ih =>
    have hj' : j < d := by omega
    have h := H.recurrence hd hfront j hj'
    rw [hm] at h
    let a := m - d - 1 + j
    have hh : m = (d - j) + (a + 1) := by dsimp [a]; omega
    rw [hh, Nat.add_mul (d - j) (a + 1)] at h
    have h' := Nat.le_of_add_le_add_left h
    have hc := Nat.mul_le_mul_left (a + 1) (ih hj'.le)
    have hn := Nat.add_one_mul_choose_eq a j
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j + 1)
    calc
      hEntry R (j + 1) * (j + 1) = _ := Nat.mul_comm _ _
      _ ≤ _ := h'
      _ ≤ _ := hc
      _ = _ := hn

private theorem Intervals.bound {A R : P → Finset ι} (H : Intervals A R) {d m k : ℕ}
    (hd : ∀ p, (A p).card = d) (hm : Fintype.card ι = m) (hdm : d < m)
    (hfront : ∀ i, ∃ S, Intervals A S ∧ ∀ p, i ∉ S p)
    (hrev : Intervals A (fun p => A p \ R p)) (hk : k < d) :
    (rankFaces A (k + 1)).card ≤ cyclicPolytopeFaceCount m d k := by
  classical
  rw [H.transform hd]
  apply sum_le_sum
  intro j hj
  apply Nat.mul_le_mul_left
  have hj' : j ≤ d := by have := mem_range.mp hj; omega
  unfold cyclicH
  rcases le_total j (d - j) with h | h
  · rw [min_eq_left h]
    exact H.entry_bound hd hm hdm hfront j hj'
  · rw [min_eq_right h]
    have he := H.invariant hrev hd j
    have hr : hEntry (fun p => A p \ R p) j = hEntry R (d - j) := by
      unfold hEntry
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro p _
      rw [card_sdiff_of_subset (H.sub p), hd]
      have hle := (Finset.card_le_card (H.sub p)).trans_eq (hd p)
      omega
    rw [he, hr]
    exact H.entry_bound hd hm hdm hfront _ (Nat.sub_le _ _)

end UpperEntries

section SupportingPlanes

open Module
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private def vecSpan (a : ι → V) (T : Finset ι) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun i : T => a i)

private theorem in_vecSpan {a : ι → V} {T : Finset ι} {i : ι} (hi : i ∈ T) :
    a i ∈ vecSpan a T := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

private theorem vecSpan_le {a : ι → V} {T : Finset ι} {W : Submodule ℝ V}
    (h : ∀ i ∈ T, a i ∈ W) : vecSpan a T ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i i.property)

private noncomputable def tight (a : ι → V) (b : ι → ℝ) (p : Dual ℝ V) (J : Finset ι) :=
  J.filter fun i => p (a i) = b i

private abbrev Feasible (a : ι → V) (b : ι → ℝ) (p : Dual ℝ V) (J : Finset ι) :=
  ∀ i ∈ J, p (a i) ≤ b i

/-- Move in a prescribed direction until the first inequality becomes an equality. -/
private theorem first_hit {a : ι → V} {b : ι → ℝ} {p u : Dual ℝ V} {J : Finset ι}
    (hp : Feasible a b p J) (hu : ∀ i ∈ tight a b p J, u (a i) ≤ 0)
    (hm : ∃ i ∈ J, 0 < u (a i)) : ∃ t : ℝ, 0 < t ∧ Feasible a b (p + t • u) J ∧
      ∃ i ∈ tight a b (p + t • u) J, 0 < u (a i) := by
  classical
  let gains := J.filter fun i => 0 < u (a i)
  obtain ⟨i, hi, hpos⟩ := hm
  obtain ⟨z, hz, hmin⟩ := gains.exists_min_image (fun i => (b i - p (a i)) / u (a i))
    ⟨i, mem_filter.mpr ⟨hi, hpos⟩⟩
  obtain ⟨hzJ, huz⟩ := mem_filter.mp hz
  have hzlt : p (a z) < b z := lt_of_le_of_ne (hp z hzJ) fun he =>
    huz.not_ge (hu z (mem_filter.mpr ⟨hzJ, he⟩))
  let t := (b z - p (a z)) / u (a z)
  have ht : 0 < t := div_pos (sub_pos.mpr hzlt) huz
  refine ⟨t, ht, ?_, z, mem_filter.mpr ⟨hzJ, ?_⟩, huz⟩
  · intro l hl
    change p (a l) + t * u (a l) ≤ b l
    by_cases hg : 0 < u (a l)
    · have h := (le_div_iff₀ hg).mp (hmin l (mem_filter.mpr ⟨hl, hg⟩))
      change t * u (a l) ≤ b l - p (a l) at h
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hg))).trans
        (hp l hl)
  · change p (a z) + (b z - p (a z)) / u (a z) * u (a z) = b z
    rw [div_mul_cancel₀ _ huz.ne']
    ring

/-- Starting at a feasible point, keep its equalities and reach a spanning active set. -/
private theorem reach_span {a : ι → V} {b : ι → ℝ} {p : Dual ℝ V} {J : Finset ι}
    (hp : Feasible a b p J) :
    ∃ q, Feasible a b q J ∧ tight a b p J ⊆ tight a b q J ∧
      vecSpan a (tight a b q J) = vecSpan a J := by
  classical
  let S := J.powerset.filter fun T => ∃ q, Feasible a b q J ∧
    tight a b p J ⊆ T ∧ tight a b q J = T
  have hstart : tight a b p J ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    p, hp, Finset.Subset.rfl, rfl⟩
  obtain ⟨T, hT, hmax⟩ := S.exists_max_image Finset.card ⟨_, hstart⟩
  obtain ⟨q, hq, hpq, rfl⟩ := (mem_filter.mp hT).2
  refine ⟨q, hq, hpq, le_antisymm (vecSpan_le fun _ hi => in_vecSpan (mem_filter.mp hi).1) ?_⟩
  apply vecSpan_le
  intro i hi
  by_contra hn
  obtain ⟨u, hu, hui⟩ := LinearMap.exists_extend_of_notMem
    (0 : vecSpan a (tight a b q J) →ₗ[ℝ] ℝ) hn 1
  have hz l (hl : l ∈ tight a b q J) : u (a l) = 0 :=
    DFunLike.congr_fun hu ⟨a l, in_vecSpan hl⟩
  obtain ⟨t, -, hle, z, hz', huz⟩ := first_hit hq (fun l hl => (hz l hl).le)
    ⟨i, hi, hui ▸ zero_lt_one⟩
  have hsub : tight a b q J ⊆ tight a b (q + t • u) J := by
    intro l hl
    obtain ⟨hlJ, he⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hlJ, by simp [he, hz l hl]⟩
  have hlt : tight a b q J ⊂ tight a b (q + t • u) J :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => huz.ne' (hz z (he ▸ hz'))⟩
  exact (Finset.card_lt_card hlt).not_ge (hmax _ (mem_filter.mpr
    ⟨mem_powerset.mpr (filter_subset _ _), _, hle, hpq.trans hsub, rfl⟩))

variable [Fintype ι]

private abbrev Corner (a : ι → V) (b : ι → ℝ) :=
  {p : Dual ℝ V // Feasible a b p univ ∧ vecSpan a (tight a b p univ) = ⊤}

private noncomputable abbrev active {a : ι → V} {b : ι → ℝ} (p : Corner a b) :=
  tight a b p.val univ

private theorem active_injective {a : ι → V} {b : ι → ℝ} :
    Function.Injective (active (a := a) (b := b)) := by
  intro p q h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hle : vecSpan a (active p) ≤ (p.val - q.val).ker := by
    apply vecSpan_le
    intro i hi
    change p.val (a i) - q.val (a i) = 0
    exact sub_eq_zero.mpr ((mem_filter.mp hi).2.trans (mem_filter.mp (h ▸ hi)).2.symm)
  exact sub_eq_zero.mp (hle (p.property.2.symm ▸ Submodule.mem_top : x ∈ vecSpan a (active p)))

private abbrev SimpleHeights (a : ι → V) (b : ι → ℝ) :=
  ∀ p : Dual ℝ V, LinearIndependent ℝ (fun i : tight a b p univ => a i)

private noncomputable def cornerBasis {a : ι → V} {b : ι → ℝ} (hs : SimpleHeights a b)
    (p : Corner a b) : Basis (active p) ℝ V :=
  Basis.mk (hs p.val) p.property.2.ge

private theorem cornerBasis_apply {a : ι → V} {b : ι → ℝ} (hs : SimpleHeights a b)
    (p : Corner a b) (i : active p) : cornerBasis hs p i = a i :=
  Basis.mk_apply _ _ _

open scoped Classical in
/-- At a simple vertex, releasing one active inequality increases the objective precisely when
its normal has a negative coefficient in the basis expansion of the objective. -/
private noncomputable def rising {a : ι → V} {b : ι → ℝ} (hs : SimpleHeights a b)
    (c : V) (p : Corner a b) : Finset ι :=
  (active p).filter fun i => ∃ hi : i ∈ active p, (cornerBasis hs p).repr c ⟨i, hi⟩ < 0

private theorem rising_mem {a : ι → V} {b : ι → ℝ} {hs : SimpleHeights a b} {c : V}
    {p : Corner a b} (i : active p) :
    i.val ∈ rising hs c p ↔ (cornerBasis hs p).repr c i < 0 := by
  classical
  simp [rising, i.property]

end SupportingPlanes

section Orientations

open Module Filter
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
variable {a : ι → V} {b : ι → ℝ}

private abbrev Generic (hs : SimpleHeights a b) (c : V) :=
  ∀ (p : Corner a b) (i : active p), (cornerBasis hs p).repr c i ≠ 0

private theorem card_active (hs : SimpleHeights a b) (p : Corner a b) :
    (active p).card = finrank ℝ V := by
  rw [← Fintype.card_coe, finrank_eq_card_basis (cornerBasis hs p)]

private theorem uphill_neighbor [FiniteDimensional ℝ V] (hs : SimpleHeights a b) (hz : ∑ i, a i = 0)
    {c : V} {p : Corner a b} {i : active p} (hi : i.val ∈ rising hs c p) :
    ∃ q : Corner a b, (∀ j ∈ active p, j ≠ i → j ∈ active q) ∧ p.val c < q.val c := by
  classical
  let B := cornerBasis hs p
  let u := -(B.coord i)
  have hu (j : active p) : u (a j) = if j = i then -1 else 0 := by
    rw [← cornerBasis_apply hs p j]
    change -(B.repr (B j) i) = _
    by_cases e : i = j <;> simp [Basis.repr_self, e, eq_comm]
  have hui : u (a i) = -1 := by simp [hu]
  have hpos : ∃ j ∈ (univ : Finset ι), 0 < u (a j) := by
    by_contra! h
    have hsum : ∑ j, u (a j) = 0 := by rw [← map_sum, hz, map_zero]
    have := (sum_eq_zero_iff_of_nonpos h).mp hsum i.val (mem_univ _)
    linarith
  obtain ⟨t, ht, hfeas, z, hza, huz⟩ := first_hit p.property.1
    (u := u) (fun j hj => by rw [hu ⟨j, hj⟩]; split_ifs <;> norm_num) hpos
  let q := p.val + t • u
  let T := tight a b q univ
  have keep (j) (hj : j ∈ active p) (hne : j ≠ i.val) : j ∈ T := by
    have he : (⟨j, hj⟩ : active p) ≠ i := fun e => hne (congrArg Subtype.val e)
    have h0 : u (a j) = 0 := (hu ⟨j, hj⟩).trans (by simp [he])
    exact mem_filter.mpr ⟨mem_univ _, by simp [q, h0, (mem_filter.mp hj).2]⟩
  have hzn : z ∉ active p := by
    intro hz'
    rw [hu ⟨z, hz'⟩] at huz
    split_ifs at huz <;> linarith
  have hsub : insert z ((active p).erase i.val) ⊆ T :=
    insert_subset hza fun _ h => keep _ (mem_of_mem_erase h) (ne_of_mem_erase h)
  have hcard := Finset.card_le_card hsub
  rw [card_insert_of_notMem (fun h => hzn (mem_of_mem_erase h)),
    card_erase_of_mem i.property] at hcard
  have hcpos : 0 < (active p).card := card_pos.mpr ⟨_, i.property⟩
  have hc' : (active p).card ≤ T.card := by omega
  have hrank := (finrank_span_eq_card (hs q)).symm
  have htop : vecSpan a T = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [← card_active hs p]
    exact hc'.trans_eq ((Fintype.card_coe T).symm.trans hrank)
  refine ⟨⟨q, hfeas, htop⟩, keep, ?_⟩
  change p.val c < p.val c + t * -(B.repr c i)
  exact lt_add_of_pos_right _ (mul_pos ht (neg_pos.mpr ((rising_mem i).mp hi)))

private theorem unique_max_of_rising {hs : SimpleHeights a b} {c : V} (hc : Generic hs c)
    {p q : Corner a b} {T : Finset ι} (hr : rising hs c p ⊆ T)
    (ht : T ⊆ active q) (hm : p.val c ≤ q.val c) : p = q := by
  classical
  let B := cornerBasis hs p
  let gap i := p.val (B i) - q.val (B i)
  have hgap (i : active p) : 0 ≤ gap i := by
    rw [show gap i = b i - q.val (a i) by
      simp only [gap, B, cornerBasis_apply, (mem_filter.mp i.property).2]]
    exact sub_nonneg.mpr (q.property.1 _ (mem_univ _))
  have hz (i : active p) (hi : B.repr c i < 0) : gap i = 0 := by
    have hq := ht (hr ((rising_mem i).mpr hi))
    simp [gap, B, cornerBasis_apply, (mem_filter.mp i.property).2, (mem_filter.mp hq).2]
  have hnn (i : active p) : 0 ≤ B.repr c i * gap i := by
    by_cases hi : B.repr c i < 0
    · simp [hz i hi]
    · exact mul_nonneg (le_of_not_gt hi) (hgap i)
  have he : ∑ i, B.repr c i * gap i = p.val c - q.val c := by
    simp only [gap, mul_sub, sum_sub_distrib]
    conv_rhs => rw [← B.sum_repr c]
    simp only [map_sum, map_smul, smul_eq_mul]
  have he0 : ∑ i, B.repr c i * gap i = 0 :=
    (he.trans_le (sub_nonpos.mpr hm)).antisymm (sum_nonneg fun i _ => hnn i)
  apply Subtype.ext
  apply B.ext
  intro i
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp he0 i (mem_univ _))).resolve_left (hc p i))

/-- Each face has a unique maximizing vertex. Its defining indices must include every active
index whose release would permit an increase. -/
private theorem oriented_intervals [FiniteDimensional ℝ V] (hs : SimpleHeights a b)
    (hz : ∑ i, a i = 0) {c : V} (hc : Generic hs c) : Intervals active (rising hs c) where
  sub p := by classical exact filter_subset _ _
  unique T h := by
    classical
    let instFiniteCorners : Finite (Corner a b) := Finite.of_injective _ active_injective
    let instCornerFintype := Fintype.ofFinite (Corner a b)
    let S := univ.filter fun p : Corner a b => T ⊆ active p
    obtain ⟨v, hv⟩ := h
    obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => p.val c) ⟨v, by simpa [S] using hv⟩
    have hT := (mem_filter.mp hp).2
    have hr : rising hs c p ⊆ T := by
      intro i hi
      by_contra hn
      obtain ⟨q, hq, hlt⟩ := uphill_neighbor hs hz (i := ⟨i, (mem_filter.mp hi).1⟩) hi
      have hqT : T ⊆ active q := fun j hj => hq j (hT hj) (fun (e : j = i) => hn (e ▸ hj))
      exact hlt.not_ge (hmax q (mem_filter.mpr ⟨mem_univ _, hqT⟩))
    refine ⟨p, ⟨hr, hT⟩, fun q hq => ?_⟩
    exact unique_max_of_rising hc hq.1 hT (hmax q (mem_filter.mpr ⟨mem_univ _, hq.2⟩))

private theorem eventually_linear_ne (x y : ℝ) (hy : y ≠ 0) :
    ∀ᶠ t : ℝ in atTop, t * x + y ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx, hy]
  filter_upwards [eventually_gt_atTop (-y / x)] with t ht he
  have : t = -y / x := (eq_div_iff hx).mpr (by linarith)
  exact ht.ne' this

private theorem exists_generic (hs : SimpleHeights a b) : ∃ c, Generic hs c := by
  classical
  let instFiniteCorners : Finite (Corner a b) := Finite.of_injective _ active_injective
  let W (u : (p : Corner a b) × active p) := ((cornerBasis hs u.1).coord u.2).ker
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W (by
    rintro ⟨p, i⟩ he
    have h : cornerBasis hs p i ∈ W ⟨p, i⟩ := he ▸ Submodule.mem_top
    simp [W, Basis.coord_apply] at h)
  exact ⟨c, fun p i => hc ⟨p, i⟩⟩

private theorem simple_face_bound [DecidableEq ι] [FiniteDimensional ℝ V] (hs : SimpleHeights a b)
    (hz : ∑ i, a i = 0) {d m k : ℕ} (hd : finrank ℝ V = d) (hm : Fintype.card ι = m)
    (hdm : d < m) (hk : k < d) [Fintype (Corner a b)] :
    (rankFaces (active (a := a) (b := b)) (k + 1)).card ≤ cyclicPolytopeFaceCount m d k := by
  classical
  obtain ⟨c, hc⟩ := exists_generic hs
  apply (oriented_intervals hs hz hc).bound (fun p => (card_active hs p).trans hd) hm hdm _ _ hk
  · intro i
    have hgen : ∀ᶠ t : ℝ in atTop, Generic hs (t • a i + c) := by
      simp only [Generic, Filter.eventually_all]
      intro p j
      simpa using eventually_linear_ne ((cornerBasis hs p).repr (a i) j)
        ((cornerBasis hs p).repr c j) (hc p j)
    have hpos : ∀ᶠ t : ℝ in atTop, ∀ (p : Corner a b) (hi : i ∈ active p),
        0 < t + (cornerBasis hs p).repr c ⟨i, hi⟩ := by
      simp only [Filter.eventually_all]
      intro p hi
      filter_upwards [eventually_gt_atTop (-(cornerBasis hs p).repr c ⟨i, hi⟩)] with t ht
      linarith
    obtain ⟨t, ht, hp⟩ := (hgen.and hpos).exists
    refine ⟨_, oriented_intervals hs hz ht, fun p h => ?_⟩
    let j : active p := ⟨i, (oriented_intervals hs hz ht).sub p h⟩
    have hr := (rising_mem j).mp h
    have he : a i = cornerBasis hs p j := (cornerBasis_apply hs p j).symm
    rw [he] at hr
    exact (hp p j.property).not_gt (by simpa using hr)
  · have hc' : Generic hs (-c) := fun p i => by simpa using hc p i
    have he : rising hs (-c) = fun p => active p \ rising hs c p := by
      funext p
      ext i
      by_cases hi : i ∈ active p
      · let j : active p := ⟨i, hi⟩
        rw [Finset.mem_sdiff, and_iff_right hi]
        change j.val ∈ rising hs (-c) p ↔ j.val ∉ rising hs c p
        rw [rising_mem j, rising_mem j]
        simp only [map_neg, Finsupp.neg_apply, neg_lt_zero, not_lt]
        exact lt_iff_le_and_ne.trans (and_iff_left (hc p j).symm)
      · simp [rising, hi]
    rw [← he]
    exact oriented_intervals hs hz hc'

end Orientations

section Perturbation

open Module Filter
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- A single perturbation prevents every dependent subsystem from being tight. -/
private theorem regular_offsets (a : ι → V) : ∃ w : ι → ℝ,
    ∀ᶠ t : ℝ in atTop, SimpleHeights a (fun i => t + w i) := by
  classical
  let D := {T : Finset ι // ¬LinearIndependent ℝ (fun i : T => a i)}
  have dep (T : D) := Fintype.not_linearIndependent_iff.mp T.property
  choose v hv hi using dep
  let L (T : D) : (ι → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i : T.val, v T i • LinearMap.proj i.val
  have eval (T : D) (z : ι → ℝ) : L T z = ∑ i : T.val, v T i * z i := by
    simp [L, LinearMap.sum_apply, smul_eq_mul]
  have hker (T : D) : (L T).ker ≠ ⊤ := by
    obtain ⟨i, hvi⟩ := hi T
    intro he
    let z (j : ι) : ℝ := if j = i.val then 1 else 0
    have hz : z ∈ (L T).ker := he ▸ Submodule.mem_top
    change L T z = 0 at hz
    rw [eval] at hz
    apply hvi
    simpa [z, ← Subtype.ext_iff] using hz
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun T => (L T).ker) hker
  refine ⟨w, ?_⟩
  have hne : ∀ᶠ t : ℝ in atTop, ∀ T : D, L T (fun i => t + w i) ≠ 0 := by
    rw [Filter.eventually_all]
    intro T
    have h := eventually_linear_ne (∑ i, v T i) (L T w) (hw T)
    simpa only [eval, mul_add, sum_add_distrib, ← Finset.sum_mul,
      mul_comm (∑ i, v T i)] using h
  filter_upwards [hne] with t ht
  intro p
  by_contra hn
  let T : D := ⟨tight a (fun i => t + w i) p univ, hn⟩
  apply ht T
  rw [eval]
  have he (i : T.val) : p (a i) = t + w i := (mem_filter.mp i.property).2
  simpa only [map_sum, map_smul, smul_eq_mul, he, map_zero] using congrArg p (hv T)

/-- Refine all prescribed exposed sets at once by varying the right hand sides of the
supporting inequalities. Each refined set spans the same vectors as the original. -/
private theorem refine_supports {U : Type*} [Finite U] {a : ι → V}
    (hspan : vecSpan a univ = ⊤) (J : U → Finset ι) (f : U → Dual ℝ V)
    (hle : ∀ u i, f u (a i) ≤ 1) (he : ∀ u i, f u (a i) = 1 ↔ i ∈ J u) :
    ∃ b, SimpleHeights a b ∧ ∀ u, ∃ T : Finset ι, T ⊆ J u ∧ vecSpan a T = vecSpan a (J u) ∧
      ∃ p : Corner a b, T ⊆ active p := by
  classical
  obtain ⟨w, hw⟩ := regular_offsets a
  let C := ∑ i, |w i|
  have hC i : -C ≤ w i :=
    (neg_le_neg (single_le_sum (fun j _ => abs_nonneg (w j)) (mem_univ i))).trans (neg_abs_le _)
  have start (u) : Feasible a w ((-C) • f u) (J u) := by
    intro i hi
    simpa [(he u i).mpr hi] using hC i
  choose g hg _ hgs using fun u => reach_span (start u)
  have hfeas : ∀ᶠ t : ℝ in atTop, ∀ u i, t * f u (a i) + g u (a i) ≤ t + w i := by
    simp only [Filter.eventually_all]
    intro u i
    by_cases hi : i ∈ J u
    · exact Eventually.of_forall fun t => by simpa [(he u i).mpr hi] using hg u i hi
    · have hp := sub_pos.mpr (lt_of_le_of_ne (hle u i) ((he u i).not.mpr hi))
      filter_upwards [eventually_ge_atTop ((g u (a i) - w i) / (1 - f u (a i)))] with t ht
      have := (div_le_iff₀ hp).mp ht
      linarith
  obtain ⟨t, hs, ht⟩ := (hw.and hfeas).exists
  let b i := t + w i
  refine ⟨b, hs, ?_⟩
  intro u
  let p := t • f u + g u
  have hp : Feasible a b p univ := fun i _ => ht u i
  obtain ⟨q, hq, hpq, hspanq⟩ := reach_span hp
  refine ⟨tight a w (g u) (J u), filter_subset _ _, hgs u, ⟨q, hq, hspanq.trans hspan⟩, ?_⟩
  intro i hi
  apply hpq
  obtain ⟨hiJ, hiw⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _, by simp [p, b, (he u i).mpr hiJ, hiw]⟩

end Perturbation

section FaceRefinement

open Module

private theorem centered_affine_span {ι : Type*} {D : Submodule ℝ (Space n)}
    {a : ι → D} {v : ι → Space n} {o : Space n} (ha : ∀ i, (a i : Space n) = v i - o)
    {J T : Finset ι} (hTJ : T ⊆ J) (hspan : vecSpan a T = vecSpan a J)
    {f : Dual ℝ D} (hf : ∀ i ∈ J, f (a i) = 1) :
    affineSpan ℝ (Set.range fun i : T => v i) = affineSpan ℝ (Set.range fun i : J => v i) := by
  classical
  refine le_antisymm (affineSpan_mono ℝ ?_) (affineSpan_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, hTJ i.property⟩, rfl⟩
  rintro _ ⟨j, rfl⟩
  have hj : a j ∈ vecSpan a T := hspan ▸ in_vecSpan j.property
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hj
  have hsum : ∑ i, c i = 1 := by
    simpa [map_sum, fun i : T => hf i (hTJ i.property), hf j j.property] using congrArg f hc
  have hvec : ∑ i : T, c i • (v i - o) = v j - o := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply, ha] using congrArg D.subtype hc
  simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, sub_left_inj] at hvec
  have hm := affineCombination_mem_affineSpan hsum (fun i : T => v i)
  rwa [affineCombination_eq_linear_combination _ _ _ hsum, hvec] at hm

private theorem hull_extreme_inter {s : Finset (Space n)} {F : Set (Space n)} (hF : F ∈ faces s) :
    convexHull ℝ (F ∩ (hull s).extremePoints ℝ) = F := by
  rw [← hF.isExtreme.extremePoints_eq]
  have hv := (extremePoints_finite s).subset hF.isExtreme.extremePoints_subset_extremePoints
  exact (hv.isClosed_convexHull ℝ).closure_eq.symm.trans
    (closure_convexHull_extremePoints (hF.isCompact (s.finite_toSet.isCompact_convexHull ℝ))
      (hF.convex (convex_convexHull ℝ _)))

private theorem exposed_centered {ι : Type*} [Fintype ι] {s : Finset (Space n)}
    {v : ι → Space n} {D : Submodule ℝ (Space n)} {a : ι → D} {o : Space n}
    (ha : ∀ i, (a i : Space n) = v i - o) (hz : ∑ i, a i = 0)
    (hP : convexHull ℝ (Set.range v) = hull s)
    {F : Set (Space n)} (hF : F ∈ faces s) (hne : F.Nonempty) (hproper : F ≠ hull s) :
    ∃ f : Dual ℝ D, (∀ i, f (a i) ≤ 1) ∧ ∀ i, f (a i) = 1 ↔ v i ∈ F := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, hle, he⟩ := exists_face_support hF hx
  have hv i : v i ∈ hull s := hP ▸ subset_convexHull ℝ _ (Set.mem_range_self i)
  obtain ⟨i, hi⟩ : ∃ i, v i ∉ F := by
    by_contra! hi
    apply hproper
    apply hF.subset.antisymm
    change hull s ⊆ F
    rw [← hP]
    apply convexHull_min ?_ (hF.convex (convex_convexHull ℝ _))
    rintro _ ⟨j, rfl⟩
    exact hi j
  let g := l.toLinearMap.comp D.subtype
  let M := l x - l o
  have hg i : g (a i) = l (v i) - l o := by simp [g, ha]
  have hM : 0 < M := by
    by_contra! hn
    have hnon (j : ι) : g (a j) ≤ 0 := (hg j).le.trans
      (le_trans (sub_le_sub_right (hle _ (hv j)) _) hn)
    have hs : ∑ j, g (a j) = 0 := by rw [← map_sum, hz, map_zero]
    have h := (sum_eq_zero_iff_of_nonpos (fun j _ => hnon j)).mp hs i (mem_univ _)
    have hlt := lt_of_le_of_ne (hle _ (hv i)) ((he _ (hv i)).not.mpr hi)
    rw [hg] at h
    dsimp [M] at hn
    linarith
  refine ⟨M⁻¹ • g, fun i => ?_, fun i => ?_⟩
  · change M⁻¹ * g (a i) ≤ 1
    rw [← div_eq_inv_mul, div_le_one hM, hg]
    exact sub_le_sub_right (hle _ (hv i)) _
  · change M⁻¹ * g (a i) = 1 ↔ _
    rw [← div_eq_inv_mul, div_eq_one_iff_eq hM.ne', hg]
    exact sub_left_inj.trans (he _ (hv i))

private theorem selected_card {ι : Type*} [Fintype ι] {D : Submodule ℝ (Space n)}
    {v : ι → Space n} {a : ι → D} {o : Space n} (ha : ∀ i, (a i : Space n) = v i - o)
    {b : ι → ℝ} (hb : SimpleHeights a b) (p : Corner a b) {T : Finset ι} (ht : T ⊆ active p)
    {F : Set (Space n)} (hspan : affineSpan ℝ (Set.range fun i : T => v i) = affineSpan ℝ F)
    (hne : F.Nonempty) : T.card = finrank ℝ (affineSpan ℝ F).direction + 1 := by
  classical
  let inc (i : T) : active p := ⟨i.val, ht i.property⟩
  have hi : LinearIndependent ℝ (fun i : T => a i) :=
    (hb p.val).comp inc (fun _ _ e => Subtype.ext (congrArg (fun z : active p => z.val) e))
  have hv := (hi.map' D.subtype D.ker_subtype).affineIndependent
  have he : (fun i : T => v i) = o +ᵥ (D.subtype ∘ (fun i : T => a i)) := by
    funext i
    change v i = o + (a i : Space n)
    rw [ha]
    abel
  have hai : AffineIndependent ℝ (fun i : T => v i) := by rw [he]; exact hv.vadd
  have hn : (Set.range fun i : T => v i).Nonempty := by
    by_contra! hn
    rw [(affineSpan_eq_bot ℝ).mpr hn] at hspan
    exact hne.ne_empty ((affineSpan_eq_bot ℝ).mp hspan.symm)
  let instSelectedNonempty : Nonempty T := hn.elim fun _ ⟨i, _⟩ => ⟨i⟩
  have hc := hai.finrank_vectorSpan_add_one
  rwa [← direction_affineSpan, hspan, Fintype.card_coe, eq_comm] at hc

private theorem bound_of_centered_vertices {ι : Type*} [Fintype ι] {d m k : ℕ}
    (s : Finset (Space n)) {D : Submodule ℝ (Space n)} {v : ι → Space n} {a : ι → D}
    {o : Space n} (ha : ∀ i, (a i : Space n) = v i - o)
    (hV : Set.range v = (hull s).extremePoints ℝ) (hP : convexHull ℝ (Set.range v) = hull s)
    (hz : ∑ i, a i = 0) (hspan : vecSpan a univ = ⊤) (hd : finrank ℝ D = d)
    (hm : Fintype.card ι = m) (hdm : d < m) (hk : k < d) (hdim : dim s = d) :
    faceNumber s k ≤ cyclicPolytopeFaceCount m d k := by
  classical
  let U := facesOfDim s k
  let instFaceFintype : Fintype U :=
    ((faces_finite s).subset (fun _ h => h.1 : U ⊆ faces s)).fintype
  let J (u : U) := univ.filter fun i => v i ∈ u.val
  have supp (u : U) := exposed_centered ha hz hP u.property.1 u.property.2.1 (by
    intro he
    have he' := u.property.2.2
    change Module.finrank ℝ (affineSpan ℝ u.val).direction = k at he'
    rw [he] at he'
    exact hk.ne (he'.symm.trans hdim))
  choose f hf hfm using supp
  have hef (u : U) i : f u (a i) = 1 ↔ i ∈ J u := by simpa [J] using hfm u i
  obtain ⟨b, hb, hT⟩ := refine_supports hspan J f hf hef
  choose T hTJ hsp q hq using hT
  let instFiniteCorners : Finite (Corner a b) := Finite.of_injective _ active_injective
  let instCornerFintype := Fintype.ofFinite (Corner a b)
  have hface (u : U) : affineSpan ℝ (Set.range fun i : T u => v i) = affineSpan ℝ u.val := by
    rw [centered_affine_span ha (hTJ u) (hsp u) (fun i hi => (hef u i).mpr hi)]
    have he : Set.range (fun i : J u => v i) = u.val ∩ (hull s).extremePoints ℝ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(mem_filter.mp i.property).2, hV ▸ Set.mem_range_self i.val⟩
      · rintro ⟨hx, hv⟩
        obtain ⟨i, rfl⟩ := hV.symm ▸ hv
        exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, rfl⟩
    rw [he, ← affineSpan_convexHull, hull_extreme_inter u.property.1]
  have hsize (u : U) : (T u).card = k + 1 :=
    (selected_card ha hb (q u) (hq u) (hface u) u.property.2.1).trans
      (congrArg (· + 1) u.property.2.2)
  have hinj : Function.Injective T := by
    intro u w he
    have hs' := (hface u).symm.trans ((congrArg
      (fun S : Finset ι => affineSpan ℝ (Set.range fun i : S => v i)) he).trans (hface w))
    apply Subtype.ext
    exact (face_inter_span u.property.1 u.property.2.1).symm.trans
      (hs' ▸ face_inter_span w.property.1 w.property.2.1)
  let A := active (a := a) (b := b)
  let embed (u : U) : ↥(rankFaces A (k + 1)) :=
    ⟨T u, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hsize u⟩, q u, hq u⟩⟩
  have hcount := Fintype.card_le_of_injective embed (fun _ _ he => hinj (congrArg Subtype.val he))
  have hu : Fintype.card U = faceNumber s k := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_coe_set_eq U
  rw [hu, Fintype.card_coe] at hcount
  exact hcount.trans (simple_face_bound hb hz hd hm hdm hk)

end FaceRefinement

/-- **Upper bound theorem (McMullen).** Let `P = conv s` be a polytope of dimension `d` with `m`
vertices. Then for every `k < d` the number of `k`-dimensional faces of `P` is at most the
number of `k`-dimensional faces of the cyclic polytope `C_d(m)`, given by the h-vector formula
`cyclicPolytopeFaceCount m d k` (P. McMullen, "The maximum numbers of faces of a convex
polytope", Mathematika 17 (1970), 179–184). The polytope need not be simplicial, and need not
be full-dimensional in the ambient space. -/
public theorem upper_bound_theorem {n d m k : ℕ} (s : Finset (EuclideanSpace ℝ (Fin n)))
    (hd : dim s = d) (hm : faceNumber s 0 = m) (hk : k < d) :
    faceNumber s k ≤ cyclicPolytopeFaceCount m d k
    := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let K := hull s
  let ι := K.extremePoints ℝ
  let instVertexFintype : Fintype ι := (extremePoints_finite s).fintype
  let v : ι → E := Subtype.val
  have hm' : Fintype.card ι = m := by
    rw [← hm, faceNumber_zero, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hs := nonempty_of_dim_pos (s := s) (by omega)
  have hP : convexHull ℝ (Set.range v) = K := by
    rw [show Set.range v = K.extremePoints ℝ from Subtype.range_coe]
    have he := hull_extreme_inter (s := s) (F := K) (IsExposed.refl _)
    rwa [Set.inter_eq_right.mpr (extremePoints_subset)] at he
  have hK : K.Nonempty := hs.to_set.convexHull
  have hV : (Set.range v).Nonempty := convexHull_nonempty_iff.mp (hP.symm ▸ hK)
  let instVertexNonempty : Nonempty ι := hV.elim fun _ ⟨i, _⟩ => ⟨i⟩
  have hdm := finrank_vectorSpan_range_add_one_le ℝ v
  rw [← direction_affineSpan, ← affineSpan_convexHull, hP, hm'] at hdm
  change dim s + 1 ≤ m at hdm
  rw [hd] at hdm
  have hcard : 0 < ι.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hm']
    omega
  let o := univ.centerMass (fun _ : ι => (1 : ℝ)) v
  have ho : o ∈ K := hP ▸ univ.centerMass_mem_convexHull
    (fun _ _ => zero_le_one) (by simpa using hcard) (fun i _ => Set.mem_range_self i)
  let D := (affineSpan ℝ K).direction
  have hvK i : v i ∈ K := hP ▸ subset_convexHull ℝ _ (Set.mem_range_self i)
  let a (i : ι) : D := ⟨v i - o, AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (hvK i))
    (mem_affineSpan ℝ ho)⟩
  have ha (i) : (a i : E) = v i - o := rfl
  have hvsum : (Fintype.card ι : ℝ) • o = ∑ i, v i := by
    simp [o, Finset.centerMass, smul_smul, hcard.ne']
  have hz : ∑ i, a i = 0 := by
    apply D.subtype_injective
    simp only [map_sum, map_zero, Submodule.subtype_apply, ha, sum_sub_distrib, sum_const,
      card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hvsum, sub_self]
  have hspan : vecSpan a univ = ⊤ := by
    let i₀ : ι := Classical.choice instVertexNonempty
    have he : D ≤ (vecSpan a univ).map D.subtype := by
      conv_lhs =>
        dsimp only [D]
        rw [← hP, affineSpan_convexHull, direction_affineSpan,
          vectorSpan_range_eq_span_range_vsub_right ℝ v i₀]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨a i - a i₀, (vecSpan a univ).sub_mem (in_vecSpan (mem_univ _))
        (in_vecSpan (mem_univ _)), ?_⟩
      simp [ha]
    apply top_unique
    intro x _
    obtain ⟨y, hy, hxy⟩ := he x.property
    exact D.subtype_injective hxy ▸ hy
  exact bound_of_centered_vertices s ha Subtype.range_coe hP hz hspan hd hm' hdm hk hd

end MathlibExt.Geometry.Polytope.FaceNumbersWanted
