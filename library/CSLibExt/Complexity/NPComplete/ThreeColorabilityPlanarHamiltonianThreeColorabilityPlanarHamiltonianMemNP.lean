/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BookThicknessTwoMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.HamiltonianPathBetweenTwoPointsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Two
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted

/-!
# 3-COLORABILITY on planar Hamiltonian graphs belongs to NP

This module proves `threeColorabilityPlanarHamiltonian_mem_NP`: the decision problem
`threeColorabilityPlanarHamiltonianDec` belongs to NP.

Planarity is given by a straight-line drawing with real coordinates, which a certificate cannot
list. The certificate describes a two-page book embedding instead: the vertices in a line, the
spine, and each edge on one of two pages, so that no two edges of a page cross.

* A finite graph with a two-page book embedding has a crossing-free straight-line drawing with the
  spine from left to right (`isPlanar_of_hasBookEmbedding`). In `exists_drawing`, the edges of one
  page run above the spine vertices that they span and those of the other page below them. The
  proof is by induction on the number of vertices: two neighbours `k, k + 1` on the spine that no
  non-adjacent outer vertex (`i + 2 ≤ k` or `k + 3 ≤ j`) sees on different pages are merged
  (`exists_mergeable`), and in a drawing of the smaller graph
  the merged vertex splits along a short vector of suitable slope (`exists_split_slope`).
* A planar Hamiltonian graph has a two-page book embedding with the vertices in the order of a
  Hamiltonian cycle (`hasBookEmbedding_of_isPlanar`). After a shear the vertices of the drawing have
  distinct abscissas. The parity of the number of edges of the cycle below a point tells on which
  side of the cycle a chord leaves it (`side`), and two chords with interleaved ends that do not
  cross lie on different sides (`side_add_side`). The proof compares parities edge by edge and does
  not use the Jordan curve theorem.

So a well-formed instance of GRAPH K-COLORABILITY with `K = 3` and at least three vertices is a
yes-instance exactly when it is 3-colorable, its graph has a two-page book embedding, and some
listed edge joins the ends of a Hamiltonian path. A certificate consists of a certificate of GRAPH
K-COLORABILITY, one of BOOK THICKNESS AT MOST 2, the code of such an edge and a certificate of
HAMILTONIAN PATH BETWEEN TWO POINTS for its ends, and `mem_NP_of_search` combines the verifiers.

Source: proof of membership in NP derived here for the problem stated in
`WantedExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianWanted` (M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H.
Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (not read; unverified); D. Cavallaro,
*Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische
Universität Berlin (2019), Theorem 4.5 and Lemma 4.6 (not read; unverified); D. P. Dailey,
"Uniqueness of colorability and colorability of planar 4-regular graphs are NP-complete",
Discrete Mathematics 30(3) (1980), 289–293 (not read; unverified); ISGCI, *Information System on
Graph Classes and their Inclusions*, class `gc_1294` (not read; unverified)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian

open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (HasBookEmbedding)
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (ori' segment_comm)

/-! ### From a two-page book embedding to a straight-line drawing -/

-- Arcs of page `true` are drawn above the spine vertices they span, those of page `false` below.
private def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

-- Two pages of arcs `i < j` on the spine `0, …, n - 1`.
private structure Pages (n : ℕ) (R : Bool → ℕ → ℕ → Prop) : Prop where
  lt : ∀ b i j, R b i j → i < j ∧ j < n
  noCross : ∀ b i j k l, R b i j → R b k l → i < k → k < j → j < l → False
  disj : ∀ b i j, i + 2 ≤ j → R b i j → R (!b) i j → False

-- The neighbours `k` and `k + 1` can be merged: no vertex `i` with `i + 2 ≤ k` or `j` with
-- `k + 3 ≤ j` sees them on different pages.
private def Mergeable (R : Bool → ℕ → ℕ → Prop) (k : ℕ) : Prop :=
  (∀ b i, i + 2 ≤ k → R b i k → R (!b) i (k + 1) → False) ∧
    ∀ b j, k + 3 ≤ j → R b k j → R (!b) (k + 1) j → False

private theorem exists_mergeable {n : ℕ} {R : Bool → ℕ → ℕ → Prop} (h : Pages n R)
    (hn : 2 ≤ n) : ∃ k, k + 1 < n ∧ Mergeable R k := by
  by_contra hcon
  have bad : ∀ k, k + 1 < n → (∃ b i, i + 2 ≤ k ∧ R b i k ∧ R (!b) i (k + 1)) ∨
      ∃ b j, k + 3 ≤ j ∧ R b k j ∧ R (!b) (k + 1) j := by
    intro k hk
    by_contra hb
    refine hcon ⟨k, hk, fun b i h₁ h₂ h₃ => hb (.inl ⟨b, i, h₁, h₂, h₃⟩),
      fun b j h₁ h₂ h₃ => hb (.inr ⟨b, j, h₁, h₂, h₃⟩)⟩
  -- An obstruction spanning few vertices forces one spanning fewer.
  have key : ∀ m : ℕ, (∀ b i k, k + 1 ≤ i + m → i + 2 ≤ k → R b i k → R (!b) i (k + 1) → False) ∧
      ∀ b k j, j ≤ k + m → k + 3 ≤ j → R b k j → R (!b) (k + 1) j → False := by
    intro m
    induction m with
    | zero => exact ⟨fun _ _ _ _ _ => by omega, fun _ _ _ _ _ => by omega⟩
    | succ m ih =>
      constructor
      · intro b i k hm hik h₁ h₂
        have hk := (h.lt _ _ _ h₂).2
        rcases bad (i + 1) (by omega) with ⟨c, x, hx, h₃, h₄⟩ | ⟨c, y, hy, h₃, h₄⟩
        · by_cases hc : c = b
          · subst hc
            exact h.noCross _ _ _ _ _ h₃ h₁ (by omega) (by omega) (by omega)
          · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
            exact h.noCross _ _ _ _ _ h₃ h₂ (by omega) (by omega) (by omega)
        · refine ih.2 c (i + 1) y ?_ hy h₃ h₄
          by_contra hlt
          by_cases hc : c = b
          · subst hc
            exact h.noCross _ _ _ _ _ h₁ h₃ (by omega) (by omega) (by omega)
          · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
            exact h.noCross _ _ _ _ _ h₂ h₃ (by omega) (by omega) (by omega)
      · intro b k j hm hkj h₁ h₂
        have hj := (h.lt _ _ _ h₁).2
        obtain ⟨z, rfl⟩ : ∃ z, j = z + 2 := ⟨j - 2, by omega⟩
        rcases bad z (by omega) with ⟨c, x, hx, h₃, h₄⟩ | ⟨c, y, hy, h₃, h₄⟩
        · refine ih.1 c x z ?_ hx h₃ h₄
          by_contra hlt
          by_cases hc : c = b
          · subst hc
            exact h.noCross _ _ _ _ _ h₄ h₂ (by omega) (by omega) (by omega)
          · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
            rw [Bool.not_not] at h₄
            exact h.noCross _ _ _ _ _ h₄ h₁ (by omega) (by omega) (by omega)
        · by_cases hc : c = b
          · subst hc
            exact h.noCross _ _ _ _ _ h₁ h₃ (by omega) (by omega) (by omega)
          · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
            rw [Bool.not_not] at h₄
            exact h.noCross _ _ _ _ _ h₁ h₄ (by omega) (by omega) (by omega)
  rcases bad 0 (by omega) with ⟨b, i, h₁, h₂, h₃⟩ | ⟨b, j, h₁, h₂, h₃⟩
  · omega
  · exact (key j).2 b 0 j (by omega) h₁ h₂ h₃

-- The position of `t` after `k` and `k + 1` are merged.
private def merge (k t : ℕ) : ℕ := if t ≤ k then t else t - 1

private theorem merge_le {k t : ℕ} (h : t ≤ k) : merge k t = t := ite_eq_left h

private theorem merge_gt {k t : ℕ} (h : k < t) : merge k t = t - 1 := ite_eq_right (by omega)

private theorem lt_of_merge_lt {k s t : ℕ} (h : merge k s < merge k t) : s < t := by
  unfold merge at h
  split_ifs at h <;> omega

private theorem merge_cases {k s t : ℕ} (h : s < t) :
    merge k s < merge k t ∨ s = k ∧ t = k + 1 := by
  unfold merge
  split_ifs <;> omega

private def Merged (k : ℕ) (R : Bool → ℕ → ℕ → Prop) (b : Bool) (i j : ℕ) : Prop :=
  i < j ∧ ∃ s t, merge k s = i ∧ merge k t = j ∧ R b s t

private theorem Pages.merged {n k : ℕ} {R : Bool → ℕ → ℕ → Prop} (h : Pages (n + 1) R)
    (hk : k + 1 < n + 1) (hg : Mergeable R k) : Pages n (Merged k R) where
  lt := by
    rintro b _ _ ⟨hij, s, t, rfl, rfl, hR⟩
    have := h.lt _ _ _ hR
    refine ⟨hij, ?_⟩
    unfold merge
    split_ifs <;> omega
  noCross := by
    rintro b _ _ _ _ ⟨-, s, t, rfl, rfl, h₁⟩ ⟨-, u, v, rfl, rfl, h₂⟩ h₃ h₄ h₅
    exact h.noCross _ _ _ _ _ h₁ h₂ (lt_of_merge_lt h₃) (lt_of_merge_lt h₄) (lt_of_merge_lt h₅)
  disj := by
    rintro b _ _ hij ⟨-, s, t, rfl, rfl, h₁⟩ ⟨-, u, v, h₃, h₄, h₂⟩
    unfold merge at hij h₃ h₄
    by_cases hs : s = u
    · subst hs
      by_cases ht : t = v
      · subst ht
        exact h.disj b s t (by split_ifs at hij <;> omega) h₁ h₂
      · have hv : (t = k ∧ v = k + 1 ∨ t = k + 1 ∧ v = k) ∧ s + 2 ≤ k := by
          split_ifs at hij h₃ h₄ <;> omega
        rcases hv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hsk⟩
        · exact hg.1 b s hsk h₁ h₂
        · exact hg.1 (!b) s hsk h₂ (by rwa [Bool.not_not])
    · have hv : (s = k ∧ u = k + 1 ∨ s = k + 1 ∧ u = k) ∧ t = v ∧ k + 3 ≤ t := by
        split_ifs at hij h₃ h₄ <;> omega
      rcases hv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, hkt⟩
      · exact hg.2 b t hkt h₁ h₂
      · exact hg.2 (!b) t hkt h₂ (by rwa [Bool.not_not])

private noncomputable def slope (a b : ℝ × ℝ) : ℝ := (b.2 - a.2) / (b.1 - a.1)

private theorem slope_lt_of_area_pos {a b c : ℝ × ℝ} (h₁ : a.1 < b.1) (h₂ : b.1 < c.1)
    (h : 0 < ori' a b c) : slope a b < slope a c ∧ slope a c < slope b c := by
  unfold slope ori' at *
  constructor <;> rw [div_lt_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

private theorem slope_gt_of_area_neg {a b c : ℝ × ℝ} (h₁ : a.1 < b.1) (h₂ : b.1 < c.1)
    (h : ori' a b c < 0) : slope a c < slope a b ∧ slope b c < slope a c := by
  unfold slope ori' at *
  constructor <;> rw [div_lt_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

-- The merged vertex at `p k` splits along a short vector of slope `s`.
private theorem exists_split_slope {n k : ℕ} {R : Bool → ℕ → ℕ → Prop} (h : Pages (n + 1) R)
    (hk : k + 1 < n + 1) {p : ℕ → ℝ × ℝ} (hx : ∀ i j, i < j → j < n → (p i).1 < (p j).1)
    (hp : ∀ b i t j, Merged k R b i j → i < t → t < j →
      0 < sgn b * ori' (p i) (p t) (p j)) :
    ∃ s : ℝ, (∀ b i, i < k → R b i (k + 1) →
        0 < sgn b * ori' (p i) (p k) ((p k).1 + 1, (p k).2 + s)) ∧
      ∀ b j, k + 1 < j → R b k j →
        0 < sgn b * ori' (p k) ((p k).1 + 1, (p k).2 + s) (p (j - 1)) := by
  classical
  let bound (b : Bool) : Finset ℝ :=
    ((Finset.range (n + 1)).filter fun i => i < k ∧ R b i (k + 1)).image
        (fun i => slope (p i) (p k)) ∪
      ((Finset.range (n + 1)).filter fun j => k + 1 < j ∧ R (!b) k j).image
        (fun j => slope (p k) (p (j - 1)))
  have left {b : Bool} {i : ℕ} (hi : i < k) (hR : R b i (k + 1)) : Merged k R b i k :=
    ⟨hi, i, k + 1, merge_le hi.le, by rw [merge_gt (by omega)]; rfl, hR⟩
  have right {b : Bool} {j : ℕ} (hj : k + 1 < j) (hR : R b k j) : Merged k R b k (j - 1) :=
    ⟨by omega, k, j, merge_le le_rfl, merge_gt (by omega), hR⟩
  have hlt : ∀ x ∈ bound true, ∀ y ∈ bound false, x < y := by
    intro x hx' y hy'
    simp only [bound, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Bool.not_true, Bool.not_false] at hx' hy'
    rcases hx' with ⟨i, ⟨-, hi, hR⟩, rfl⟩ | ⟨j, ⟨hjn, hj, hR⟩, rfl⟩ <;>
      rcases hy' with ⟨i', ⟨-, hi', hR'⟩, rfl⟩ | ⟨j', ⟨hjn', hj', hR'⟩, rfl⟩
    · rcases lt_trichotomy i i' with hii | rfl | hii
      · have := hp _ _ _ _ (left hi hR) hii hi'
        exact (slope_lt_of_area_pos (hx _ _ hii (by omega)) (hx _ _ hi' (by omega))
          (by simpa [sgn] using this)).2
      · exact (h.disj _ _ _ (by omega) hR hR').elim
      · have := hp _ _ _ _ (left hi' hR') hii hi
        exact (slope_gt_of_area_neg (hx _ _ hii (by omega)) (hx _ _ hi (by omega))
          (by simpa [sgn] using this)).2
    · exact (h.noCross _ _ _ _ _ hR hR' hi (by omega) hj').elim
    · exact (h.noCross _ _ _ _ _ hR' hR hi' (by omega) hj).elim
    · rcases lt_trichotomy j j' with hjj | rfl | hjj
      · have := hp _ _ (j - 1) _ (right hj' hR') (by omega) (by omega)
        exact (slope_lt_of_area_pos (hx _ _ (by omega) (by omega)) (hx _ _ (by omega) (by omega))
          (by simpa [sgn] using this)).1
      · exact (h.disj _ _ _ (by omega) hR' hR).elim
      · have := hp _ _ (j' - 1) _ (right hj hR) (by omega) (by omega)
        exact (slope_gt_of_area_neg (hx _ _ (by omega) (by omega)) (hx _ _ (by omega) (by omega))
          (by simpa [sgn] using this)).1
  obtain ⟨s, hlo, hhi⟩ := Order.exists_between_finsets _ _ hlt
  refine ⟨s, fun b i hi hR => ?_, fun b j hj hR => ?_⟩
  · have hpos : 0 < (p k).1 - (p i).1 := sub_pos.mpr (hx _ _ hi (by omega))
    have hmem : slope (p i) (p k) ∈ bound b := Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hR⟩, rfl⟩)
    cases b with
    | true =>
      have := (div_lt_iff₀ hpos).mp (hlo _ hmem)
      simp only [sgn, ori', ↓reduceIte]
      linarith
    | false =>
      have := (lt_div_iff₀ hpos).mp (hhi _ hmem)
      simp only [sgn, ori', Bool.false_eq_true, ↓reduceIte]
      linarith
  · have hjn := (h.lt _ _ _ hR).2
    have hpos : 0 < (p (j - 1)).1 - (p k).1 := sub_pos.mpr (hx _ _ (by omega) (by omega))
    have hmem : slope (p k) (p (j - 1)) ∈ bound (!b) := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj,
        by rwa [Bool.not_not]⟩, rfl⟩)
    cases b with
    | true =>
      have := (lt_div_iff₀ hpos).mp (hhi _ hmem)
      simp only [sgn, ori', ↓reduceIte]
      linarith
    | false =>
      have := (div_lt_iff₀ hpos).mp (hlo _ hmem)
      simp only [sgn, ori', Bool.false_eq_true, ↓reduceIte]
      linarith

-- Every two-page arrangement of arcs has a straight-line drawing with the spine from left to right.
open Filter Topology in
private theorem exists_drawing (n : ℕ) : ∀ R : Bool → ℕ → ℕ → Prop, Pages n R →
    ∃ p : ℕ → ℝ × ℝ, (∀ i j, i < j → j < n → (p i).1 < (p j).1) ∧
      ∀ b i t j, R b i j → i < t → t < j → 0 < sgn b * ori' (p i) (p t) (p j) := by
  induction n with
  | zero => exact fun R h => ⟨fun _ => 0, fun _ _ _ hj => by omega,
      fun b i t j hR _ _ => absurd (h.lt _ _ _ hR).2 (by omega)⟩
  | succ n ih =>
    intro R h
    rcases Nat.lt_or_ge (n + 1) 2 with hn | hn
    · exact ⟨fun _ => 0, fun _ _ _ hj => by omega,
        fun b i t j hR _ _ => absurd (h.lt _ _ _ hR).2 (by omega)⟩
    obtain ⟨k, hk, hg⟩ := exists_mergeable h hn
    obtain ⟨p, hx, hp⟩ := ih _ (h.merged hk hg)
    obtain ⟨s, hl, hr⟩ := exists_split_slope h hk hx hp
    let q (ε : ℝ) (t : ℕ) : ℝ × ℝ :=
      if t = k + 1 then ((p k).1 + ε, (p k).2 + ε * s) else p (merge k t)
    have hq0 (t : ℕ) : q 0 t = p (merge k t) := by
      by_cases ht : t = k + 1
      · subst ht
        simp [q, merge_gt]
      · simp [q, ht]
    have hqk (ε : ℝ) : q ε k = p k := by simp [q, merge_le]
    have hqk' (ε : ℝ) : q ε (k + 1) = ((p k).1 + ε, (p k).2 + ε * s) := by simp [q]
    have hcont (t : ℕ) : Continuous fun ε => q ε t := by
      by_cases ht : t = k + 1
      · subst ht
        simp only [hqk']
        fun_prop
      · simp only [q, ht, ↓reduceIte]
        fun_prop
    have hmerge {t : ℕ} (ht : t < n + 1) : merge k t < n := by
      unfold merge
      split_ifs <;> omega
    have near {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
      (hf.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    have evx : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i < n + 1, ∀ j < n + 1, i < j →
        0 < (q ε j).1 - (q ε i).1 := by
      refine (eventually_all_finite (Set.finite_lt_nat _)).2 fun i _ =>
        (eventually_all_finite (Set.finite_lt_nat _)).2 fun j hj =>
        eventually_imp_distrib_left.2 fun hij => ?_
      rcases merge_cases (k := k) hij with hm | ⟨rfl, rfl⟩
      · refine near (((hcont j).fst).sub (hcont i).fst) ?_
        rw [hq0, hq0]
        exact sub_pos.mpr (hx _ _ hm (hmerge hj))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [hqk, hqk']
        simpa using hε
    have eva : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b, ∀ i < n + 1, ∀ t < n + 1, ∀ j < n + 1, R b i j → i < t →
        t < j → 0 < sgn b * ori' (q ε i) (q ε t) (q ε j) := by
      refine eventually_all.2 fun b => (eventually_all_finite (Set.finite_lt_nat _)).2 fun i _ =>
        (eventually_all_finite (Set.finite_lt_nat _)).2 fun t _ =>
        (eventually_all_finite (Set.finite_lt_nat _)).2 fun j hj =>
        eventually_imp_distrib_left.2 fun hR => eventually_imp_distrib_left.2 fun hit =>
        eventually_imp_distrib_left.2 fun htj => ?_
      rcases merge_cases (k := k) hit with hm | ⟨rfl, rfl⟩
      · rcases merge_cases (k := k) htj with hm' | ⟨rfl, rfl⟩
        · have hi := hcont i
          have ht := hcont t
          have hj' := hcont j
          refine near (f := fun ε => sgn b * ori' (q ε i) (q ε t) (q ε j)) ?_ ?_
          · unfold ori'
            fun_prop
          · simp only [hq0]
            exact hp _ _ _ _ ⟨hm.trans hm', i, j, rfl, rfl, hR⟩ hm hm'
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have hi : q ε i = p i := by
            simp only [q, show i ≠ t + 1 by omega, ↓reduceIte, merge_le hit.le]
          rw [hi, hqk, hqk']
          have := mul_pos hε (hl b i hit hR)
          unfold ori' at this ⊢
          linarith
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hj' : q ε j = p (j - 1) := by
          simp only [q, show j ≠ i + 1 by omega, ↓reduceIte, merge_gt (show i < j by omega)]
        rw [hj', hqk, hqk']
        have := mul_pos hε (hr b j htj hR)
        unfold ori' at this ⊢
        linarith
    obtain ⟨ε, h₁, h₂⟩ := (evx.and eva).exists
    refine ⟨q ε, fun i j hij hj => sub_pos.mp (h₁ i (by omega) j hj hij),
      fun b i t j hR hit htj => ?_⟩
    have hj := (h.lt _ _ _ hR).2
    exact h₂ b i (by omega) t (by omega) j hj hR hit htj

-- The conclusion of the drawing lemmas: `P` is an endpoint of both segments.
private def Common (P a b c d : ℝ × ℝ) : Prop := (P = a ∨ P = b) ∧ (P = c ∨ P = d)

private theorem common_of_nested {a b c d P : ℝ × ℝ} {e : ℝ} (hc : c = a ∨ 0 < e * ori' a c b)
    (hd : d = b ∨ 0 < e * ori' a d b) (hne : ¬(c = a ∧ d = b)) (h₁ : P ∈ SimpleGraph.Segment a b)
    (h₂ : P ∈ SimpleGraph.Segment c d) : Common P a b c d := by
  obtain ⟨s, -, -, hx, hy⟩ := h₁
  obtain ⟨t, ht₀, ht₁, hx', hy'⟩ := h₂
  have hsum : (1 - t) * (e * ori' a c b) + t * (e * ori' a d b) = 0 := by
    have h : ori' a P b = 0 := by
      rw [ori', hx, hy]
      ring
    have h' : ori' a P b = (1 - t) * ori' a c b + t * ori' a d b := by
      rw [ori', hx', hy', ori', ori']
      ring
    linear_combination e * (h - h')
  have left (h : t = 0) : P = c := Prod.ext (by rw [hx', h]; ring) (by rw [hy', h]; ring)
  have right (h : t = 1) : P = d := Prod.ext (by rw [hx', h]; ring) (by rw [hy', h]; ring)
  have za : ori' a a b = 0 := by unfold ori'; ring
  have zb : ori' a b b = 0 := by unfold ori'; ring
  rcases hc with rfl | hc
  · rcases hd with rfl | hd
    · exact (hne ⟨rfl, rfl⟩).elim
    · rw [za] at hsum
      have := left (by simpa [hd.ne'] using hsum)
      exact ⟨.inl this, .inl this⟩
  · rcases hd with rfl | hd
    · rw [zb] at hsum
      have ht : 1 - t = 0 := by simpa [hc.ne'] using hsum
      have := right (by linarith)
      exact ⟨.inr this, .inr this⟩
    · have h₁ := mul_nonneg (sub_nonneg.mpr ht₁) hc.le
      have h₂ := mul_nonneg ht₀ hd.le
      have h₃ : t = 0 := by simpa [hd.ne'] using (by linarith : t * (e * ori' a d b) = 0)
      rw [h₃] at hsum
      simp only [sub_zero, one_mul, zero_mul, add_zero] at hsum
      exact absurd hsum hc.ne'

private theorem common_of_apart {a b c d P : ℝ × ℝ} (hab : a.1 < b.1) (hcd : c.1 < d.1)
    (hbc : b = c ∨ b.1 < c.1) (h₁ : P ∈ SimpleGraph.Segment a b)
    (h₂ : P ∈ SimpleGraph.Segment c d) : Common P a b c d := by
  obtain ⟨s, hs₀, hs₁, hx, hy⟩ := h₁
  obtain ⟨t, ht₀, ht₁, hx', hy'⟩ := h₂
  have h₁ := mul_nonneg (sub_nonneg.mpr hs₁) (sub_pos.mpr hab).le
  have h₂ := mul_nonneg ht₀ (sub_pos.mpr hcd).le
  rcases hbc with rfl | hbc
  · have h₃ : t = 0 := by
      simpa [(sub_pos.mpr hcd).ne'] using (by linarith : t * (d.1 - b.1) = 0)
    have : P = b := Prod.ext (by rw [hx', h₃]; ring) (by rw [hy', h₃]; ring)
    exact ⟨.inr this, .inl this⟩
  · linarith

private theorem not_crossing {a b c d P : ℝ × ℝ} {e : ℝ} (hbc : c.1 < b.1)
    (h₁ : 0 < e * ori' a c b) (h₂ : 0 < -e * ori' c b d) (h₃ : P ∈ SimpleGraph.Segment a b)
    (h₄ : P ∈ SimpleGraph.Segment c d) : False := by
  obtain ⟨s, hs₀, hs₁, hx, hy⟩ := h₃
  obtain ⟨t, ht₀, ht₁, hx', hy'⟩ := h₄
  -- Both sides equal `ori' c b P`, twice the signed area of the triangle `c b P`.
  have key : t * ori' c b d = (1 - s) * ori' a c b := by
    have h : ori' c b P = t * ori' c b d := by
      rw [ori', hx', hy', ori']
      ring
    have h' : ori' c b P = (1 - s) * ori' a c b := by
      rw [ori', hx, hy, ori']
      ring
    rw [← h, h']
  have h₅ := mul_nonneg (sub_nonneg.mpr hs₁) h₁.le
  have h₆ := mul_nonneg ht₀ h₂.le
  have h₇ : t * (-e * ori' c b d) = -((1 - s) * (e * ori' a c b)) := by
    linear_combination -e * key
  have ht : t = 0 :=
    (mul_eq_zero.mp (by linarith : t * (-e * ori' c b d) = 0)).resolve_right h₂.ne'
  have hs : 1 - s = 0 :=
    (mul_eq_zero.mp (by linarith : (1 - s) * (e * ori' a c b) = 0)).resolve_right h₁.ne'
  rw [ht] at hx'
  rw [show s = 1 by linarith] at hx
  linarith

private theorem isPlanar_of_hasBookEmbedding {V : Type} [Finite V] {G : SimpleGraph V}
    (h : HasBookEmbedding G 2) : G.IsPlanar := by
  obtain ⟨pos, hinj, color, hcolor⟩ := h
  obtain ⟨B, hB⟩ := (Set.finite_range pos).bddAbove
  have hlt (v : V) : pos v < B + 1 := Nat.lt_succ_of_le (hB ⟨v, rfl⟩)
  let page (b : Bool) : Fin 2 := if b then 1 else 0
  let R (b : Bool) (i j : ℕ) : Prop :=
    i < j ∧ ∃ v w, ∃ h : G.Adj v w, pos v = i ∧ pos w = j ∧ color ⟨s(v, w), h⟩ = page b
  have hR : Pages (B + 1) R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro b _ _ ⟨hij, v, w, -, rfl, rfl, -⟩
      exact ⟨hij, hlt w⟩
    · rintro b _ _ _ _ ⟨-, v, w, hvw, rfl, rfl, h₁⟩ ⟨-, x, y, hxy, rfl, rfl, h₂⟩ h₃ h₄ h₅
      exact hcolor _ _ ⟨v, w, x, y, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hvw.ne,
        Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, hxy.ne, .inl ⟨h₃, h₄, h₅⟩⟩ (h₁.trans h₂.symm)
    · rintro b _ _ - ⟨-, v, w, hvw, rfl, rfl, h₁⟩ ⟨-, x, y, hxy, hx, hy, h₂⟩
      obtain rfl := hinj hx
      obtain rfl := hinj hy
      have := h₁.symm.trans h₂
      cases b <;> simp [page] at this
  obtain ⟨p, hx, hp⟩ := exists_drawing _ R hR
  have hmono {i j : ℕ} (hij : i < j) (hj : j < B + 1) : (p i).1 < (p j).1 := hx i j hij hj
  have hpinj : Function.Injective fun v => p (pos v) := by
    intro v w he
    by_contra hne
    have hpos : pos v ≠ pos w := fun h => hne (hinj h)
    rcases hpos.lt_or_gt with h | h
    · exact (hmono h (hlt _)).ne (congrArg Prod.fst he)
    · exact (hmono h (hlt _)).ne' (congrArg Prod.fst he)
  have onPage {v w : V} (h : G.Adj v w) (hvw : pos v < pos w) : ∃ b, R b (pos v) (pos w) := by
    have : ∀ a : Fin 2, ∃ b, a = page b := by decide
    obtain ⟨b, hb⟩ := this (color ⟨s(v, w), h⟩)
    exact ⟨b, hvw, v, w, h, rfl, rfl, hb⟩
  -- Three relative positions of two arcs; the others follow by symmetry.
  have nested {b : Bool} {i j k l : ℕ} (h : R b i j) (hik : i ≤ k) (hkl : k < l) (hlj : l ≤ j)
      (hne : ¬(i = k ∧ j = l)) {P : ℝ × ℝ} (h₁ : P ∈ SimpleGraph.Segment (p i) (p j))
      (h₂ : P ∈ SimpleGraph.Segment (p k) (p l)) : Common P (p i) (p j) (p k) (p l) := by
    have hj := (hR.lt _ _ _ h).2
    refine common_of_nested (e := sgn b) ?_ ?_ ?_ h₁ h₂
    · rcases hik.eq_or_lt with rfl | hik
      · exact .inl rfl
      · exact .inr (hp _ _ _ _ h hik (by omega))
    · rcases hlj.eq_or_lt with rfl | hlj
      · exact .inl rfl
      · exact .inr (hp _ _ _ _ h (by omega) hlj)
    · rintro ⟨h₃, h₄⟩
      refine hne ⟨?_, ?_⟩
      · by_contra hn
        exact (hmono (lt_of_le_of_ne hik hn) (by omega)).ne' (congrArg Prod.fst h₃)
      · by_contra hn
        exact (hmono (lt_of_le_of_ne hlj (Ne.symm hn)) hj).ne (congrArg Prod.fst h₄)
  have apart {i j k l : ℕ} (hij : i < j) (hjk : j ≤ k) (hkl : k < l) (hl : l < B + 1) {P : ℝ × ℝ}
      (h₁ : P ∈ SimpleGraph.Segment (p i) (p j)) (h₂ : P ∈ SimpleGraph.Segment (p k) (p l)) :
      Common P (p i) (p j) (p k) (p l) := by
    refine common_of_apart (hmono hij (by omega)) (hmono hkl hl) ?_ h₁ h₂
    exact hjk.eq_or_lt.imp (congrArg p) fun h => hmono h (by omega)
  have crossing {b b' : Bool} {i j k l : ℕ} (h : R b i j) (h' : R b' k l) (hik : i < k)
      (hkj : k < j) (hjl : j < l) {P : ℝ × ℝ} (h₁ : P ∈ SimpleGraph.Segment (p i) (p j))
      (h₂ : P ∈ SimpleGraph.Segment (p k) (p l)) : False := by
    have hl := (hR.lt _ _ _ h').2
    by_cases hb : b' = b
    · subst hb
      exact hR.noCross _ _ _ _ _ h h' hik hkj hjl
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      exact not_crossing (hmono hkj (by omega)) (hp _ _ _ _ h hik hkj)
        (by simpa only [sgn_not] using hp _ _ _ _ h' hkj hjl) h₁ h₂
  have main {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y) (h₁ : pos v < pos w)
      (h₂ : pos x < pos y) (hne : ({v, w} : Set V) ≠ {x, y}) {P : ℝ × ℝ}
      (h₃ : P ∈ SimpleGraph.Segment (p (pos v)) (p (pos w)))
      (h₄ : P ∈ SimpleGraph.Segment (p (pos x)) (p (pos y))) :
      Common P (p (pos v)) (p (pos w)) (p (pos x)) (p (pos y)) := by
    obtain ⟨b, hb⟩ := onPage hvw h₁
    obtain ⟨b', hb'⟩ := onPage hxy h₂
    have hne' : ¬(pos v = pos x ∧ pos w = pos y) := by
      rintro ⟨h, h'⟩
      exact hne (by rw [hinj h, hinj h'])
    have hw := hlt w
    have hy := hlt y
    have cases : pos w ≤ pos x ∨ pos y ≤ pos v ∨ (pos v ≤ pos x ∧ pos y ≤ pos w) ∨
        (pos x ≤ pos v ∧ pos w ≤ pos y) ∨ (pos v < pos x ∧ pos x < pos w ∧ pos w < pos y) ∨
        (pos x < pos v ∧ pos v < pos y ∧ pos y < pos w) := by omega
    rcases cases with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩
    · exact apart h₁ h h₂ hy h₃ h₄
    · exact (apart h₂ h h₁ hw h₄ h₃).symm
    · exact nested hb h h₂ h' hne' h₃ h₄
    · exact (nested hb' h h₁ h' (fun he => hne' ⟨he.1.symm, he.2.symm⟩) h₄ h₃).symm
    · exact (crossing hb hb' h h' h'' h₃ h₄).elim
    · exact (crossing hb' hb h h' h'' h₄ h₃).elim
  refine .inr ⟨fun v => p (pos v), hpinj, fun v w h he => h.ne (hpinj he), ?_⟩
  rintro v w x y hvw hxy hne P ⟨h₁, h₂⟩
  have nv : pos v ≠ pos w := fun h => hvw.ne (hinj h)
  have nx : pos x ≠ pos y := fun h => hxy.ne (hinj h)
  rcases nv.lt_or_gt with a | a <;> rcases nx.lt_or_gt with b | b
  · exact main hvw hxy a b hne h₁ h₂
  · obtain ⟨h₃, h₄⟩ := main hvw hxy.symm a b (by rwa [Set.pair_comm y x]) h₁
      (by rwa [segment_comm])
    exact ⟨h₃, h₄.symm⟩
  · obtain ⟨h₃, h₄⟩ := main hvw.symm hxy a b (by rwa [Set.pair_comm w v])
      (by rwa [segment_comm]) h₂
    exact ⟨h₃.symm, h₄⟩
  · obtain ⟨h₃, h₄⟩ := main hvw.symm hxy.symm a b
      (by rwa [Set.pair_comm w v, Set.pair_comm y x]) (by rwa [segment_comm])
      (by rwa [segment_comm])
    exact ⟨h₃.symm, h₄.symm⟩

/-! ### The parity argument along a Hamiltonian cycle -/

private theorem sum_ends {V : Type} (c : ℕ → V) (F : V → ZMod 2) {l u : ℕ} (h : l ≤ u) :
    ∑ i ∈ Finset.Ico l u, (F (c i) + F (c (i + 1))) = F (c l) + F (c u) := by
  induction u, h using Nat.le_induction with
  | base => simp [CharTwo.add_self_eq_zero]
  | succ u hu ih =>
    rw [Finset.sum_Ico_succ_top hu, ih]
    linear_combination F (c u) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

-- Parities of a drawing: `up v x y` and `dn v x y` say that `v` is above or below the edge `xy`,
-- and `lt x v` that `x` is to the left of `v`.
private structure Parity {V : Type} (G : SimpleGraph V) (up dn : V → V → V → ZMod 2)
    (lt : V → V → ZMod 2) : Prop where
  edges : ∀ v w x y, G.Adj v w → G.Adj x y → v ≠ x → v ≠ y → w ≠ x → w ≠ y →
    up v x y + up w x y = dn x v w + dn y v w
  sides : ∀ u x y, G.Adj x y → u ≠ x → u ≠ y → up u x y + dn u x y = lt x u + lt y u
  order : ∀ u v, u ≠ v → lt u v + lt v u = 1

-- The closed walk `c 0, …, c n = c 0` runs once through its vertices.
private structure Tour {V : Type} (G : SimpleGraph V) (n : ℕ) (c : ℕ → V) : Prop where
  closed : c n = c 0
  inj : ∀ i < n, ∀ j < n, c i = c j → i = j
  adj : ∀ i < n, G.Adj (c i) (c (i + 1))

section
variable {V : Type} {G : SimpleGraph V} {up dn : V → V → V → ZMod 2} {lt : V → V → ZMod 2}
  {n : ℕ} {c : ℕ → V}

private theorem Tour.ne (h : Tour G n c) {i j : ℕ} (hi : i < n) (hj : j ≤ n) (hij : i ≠ j)
    (h0 : 0 < i ∨ j < n) : c i ≠ c j := by
  intro he
  rcases hj.lt_or_eq with hj | rfl
  · exact hij (h.inj i hi j hj he)
  · have := h.inj i hi 0 (by omega) (he.trans h.closed)
    omega

-- How often the arc `c l, …, c u` runs below `v`.
private def arc (up : V → V → V → ZMod 2) (c : ℕ → V) (v : V) (l u : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.Ico l u, up v (c i) (c (i + 1))

private theorem arc_pair (hP : Parity G up dn lt) (hT : Tour G n c) {l u l' u' : ℕ} (hl : l < u)
    (hl' : l' ≤ u') (hu : u ≤ n) (hu' : u' ≤ n)
    (hd : ∀ i j, l ≤ i → i ≤ u → l' ≤ j → j ≤ u' → c i ≠ c j) :
    arc up c (c l') l u + arc up c (c u') l u + arc up c (c l) l' u' + arc up c (c u) l' u' =
      lt (c l') (c l) + lt (c u') (c l) + lt (c l') (c u) + lt (c u') (c u) := by
  have h₁ : arc up c (c l') l u + arc up c (c u') l u =
      ∑ i ∈ Finset.Ico l u, ∑ j ∈ Finset.Ico l' u',
        (dn (c i) (c j) (c (j + 1)) + dn (c (i + 1)) (c j) (c (j + 1))) := by
    rw [arc, arc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← sum_ends c (fun v => up v (c i) (c (i + 1))) hl']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hi hj
    exact hP.edges _ _ _ _ (hT.adj j (by omega)) (hT.adj i (by omega))
      (hd _ _ (by omega) (by omega) (by omega) (by omega)).symm
      (hd _ _ (by omega) (by omega) (by omega) (by omega)).symm
      (hd _ _ (by omega) (by omega) (by omega) (by omega)).symm
      (hd _ _ (by omega) (by omega) (by omega) (by omega)).symm
  have h₂ : ∑ i ∈ Finset.Ico l u, ∑ j ∈ Finset.Ico l' u',
        (dn (c i) (c j) (c (j + 1)) + dn (c (i + 1)) (c j) (c (j + 1))) +
      (arc up c (c l) l' u' + arc up c (c u) l' u') =
      ∑ j ∈ Finset.Ico l' u', ((lt (c j) (c l) + lt (c j) (c u)) +
        (lt (c (j + 1)) (c l) + lt (c (j + 1)) (c u))) := by
    rw [Finset.sum_comm, arc, arc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [sum_ends c (fun v => dn v (c j) (c (j + 1))) hl.le]
    have h₃ := hP.sides (c l) _ _ (hT.adj j (by omega))
      (hd _ _ (by omega) (by omega) (by omega) (by omega))
      (hd _ _ (by omega) (by omega) (by omega) (by omega))
    have h₄ := hP.sides (c u) _ _ (hT.adj j (by omega))
      (hd _ _ (by omega) (by omega) (by omega) (by omega))
      (hd _ _ (by omega) (by omega) (by omega) (by omega))
    linear_combination h₃ + h₄
  rw [sum_ends c (fun v => lt v (c l) + lt v (c u)) hl'] at h₂
  linear_combination h₁ + h₂

open Classical in
-- The side of the closed walk on which the chord `xy` leaves `x`: a sum over the edges of the walk,
-- where an edge at `x` is compared with the chord through its other end and `y`.
private noncomputable def side (up dn : V → V → V → ZMod 2) (c : ℕ → V) (n : ℕ) (x y : V) :
    ZMod 2 :=
  ∑ i ∈ Finset.range n, if c i = x ∨ c (i + 1) = x then
    up y (c i) (c (i + 1)) + (dn (c i) x y + dn (c (i + 1)) x y) else up x (c i) (c (i + 1))

open Classical in
private theorem side_arc_left {x y : V} {l u : ℕ} (hx : ∀ i, l ≤ i → i ≤ u → c i ≠ x) :
    (∑ i ∈ Finset.Ico l u, if c i = x ∨ c (i + 1) = x then
      up y (c i) (c (i + 1)) + (dn (c i) x y + dn (c (i + 1)) x y) else up x (c i) (c (i + 1))) =
      arc up c x l u := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  exact ite_eq_right (not_or.2 ⟨hx _ (by omega) (by omega), hx _ (by omega) (by omega)⟩)

open Classical in
private theorem side_arc_right (hP : Parity G up dn lt) (hT : Tour G n c) {x y : V}
    (hxy : G.Adj x y) {l u : ℕ} (hl : l ≤ u) (hu : u ≤ n)
    (hy : ∀ i, l ≤ i → i ≤ u → c i ≠ y) :
    (∑ i ∈ Finset.Ico l u, if c i = x ∨ c (i + 1) = x then
      up y (c i) (c (i + 1)) + (dn (c i) x y + dn (c (i + 1)) x y) else up x (c i) (c (i + 1))) =
      arc up c y l u + (dn (c l) x y + dn (c u) x y) := by
  rw [← sum_ends c (fun v => dn v x y) hl, arc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  split_ifs with h
  · rfl
  · rw [not_or] at h
    have := hP.edges x y _ _ hxy (hT.adj i (by omega)) (Ne.symm h.1) (Ne.symm h.2)
      (hy _ (by omega) (by omega)).symm (hy _ (by omega) (by omega)).symm
    linear_combination this - up y (c i) (c (i + 1)) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

-- Interleaved chords leave the closed walk on different sides.
private theorem side_add_side (hP : Parity G up dn lt) (hT : Tour G n c) {p q r s : ℕ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs : s < n) (he : G.Adj (c p) (c r))
    (hf : G.Adj (c q) (c s)) :
    side up dn c n (c p) (c r) + side up dn c n (c q) (c s) = 1 := by
  classical
  have split (F : ℕ → ZMod 2) : ∑ i ∈ Finset.range n, F i = ∑ i ∈ Finset.Ico 0 p, F i +
      ∑ i ∈ Finset.Ico p q, F i + ∑ i ∈ Finset.Ico q r, F i + ∑ i ∈ Finset.Ico r s, F i +
      ∑ i ∈ Finset.Ico s n, F i := by
    rw [Finset.sum_Ico_consecutive _ (by omega) hpq.le, Finset.sum_Ico_consecutive _ (by omega)
      hqr.le, Finset.sum_Ico_consecutive _ (by omega) hrs.le,
      Finset.sum_Ico_consecutive _ (by omega) hs.le, Finset.range_eq_Ico]
  have h₁ : side up dn c n (c p) (c r) = _ := split _
  have h₂ : side up dn c n (c q) (c s) = _ := split _
  rw [side_arc_right hP hT he (by omega) (by omega) fun i _ _ =>
      (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_right hP hT he (by omega) (by omega) fun i _ _ =>
      (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_left fun i _ _ => (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_left fun i _ _ => (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_right hP hT he (by omega) (by omega) fun i _ _ =>
      (hT.ne (by omega) (by omega) (by omega) (by omega)).symm] at h₁
  rw [side_arc_left fun i _ _ => (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_right hP hT hf (by omega) (by omega) fun i _ _ =>
      (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_right hP hT hf (by omega) (by omega) fun i _ _ =>
      (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_left fun i _ _ => (hT.ne (by omega) (by omega) (by omega) (by omega)).symm,
    side_arc_left fun i _ _ => (hT.ne (by omega) (by omega) (by omega) (by omega)).symm] at h₂
  have ne {i j : ℕ} (hij : i < j) (hj : j < n) : c i ≠ c j :=
    hT.ne (by omega) (by omega) (by omega) (by omega)
  -- The two pairs of opposite arcs (with the wraparound arc `s..n`, `0..p` split at index `0`).
  have a₁ := arc_pair hP hT (l := p) (u := q) (l' := r) (u' := s) hpq hrs.le (by omega) (by omega)
    fun i j _ _ _ _ => hT.ne (by omega) (by omega) (by omega) (by omega)
  have a₂ := arc_pair hP hT (l := q) (u := r) (l' := s) (u' := n) hqr hs.le (by omega) (by omega)
    fun i j _ _ _ _ => hT.ne (by omega) (by omega) (by omega) (by omega)
  have a₃ := arc_pair hP hT (l := q) (u := r) (l' := 0) (u' := p) hqr (by omega) (by omega)
    (by omega) fun i j _ _ _ _ => hT.ne (by omega) (by omega) (by omega) (by omega)
  have b := hP.edges _ _ _ _ he hf (ne hpq (by omega)) (ne (by omega) hs) (ne hqr (by omega)).symm
    (ne hrs hs)
  have b₁ := hP.sides (c p) _ _ hf (ne hpq (by omega)) (ne (by omega) hs)
  have b₂ := hP.sides (c r) _ _ hf (ne hqr (by omega)).symm (ne hrs hs)
  have o₁ := hP.order _ _ (ne hpq (by omega))
  have o₂ := hP.order _ _ (ne hqr (by omega))
  have o₃ := hP.order _ _ (ne (hpq.trans hqr) (by omega))
  rw [hT.closed] at h₁ a₂
  have two : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  rw [h₁, h₂]
  linear_combination a₁ + a₂ + a₃ - b + b₁ + b₂ + o₁ + o₂ + o₃ + (1 - arc up c (c 0) q r +
    dn (c 0) (c p) (c r) + dn (c p) (c p) (c r) + dn (c q) (c q) (c s) + lt (c s) (c p) +
    lt (c s) (c q) + lt (c 0) (c q) + lt (c s) (c r) + lt (c 0) (c r)) * two

end

/-! ### From a drawing of a Hamiltonian graph to a two-page book embedding -/

-- The height at `u` of the line through `a` and `b`.
private noncomputable def height (a b : ℝ × ℝ) (u : ℝ) : ℝ :=
  a.2 + (u - a.1) * ((b.2 - a.2) / (b.1 - a.1))

private theorem height_left (a b : ℝ × ℝ) : height a b a.1 = a.2 := by simp [height]

private theorem height_right {a b : ℝ × ℝ} (h : a.1 < b.1) : height a b b.1 = b.2 := by
  have : b.1 - a.1 ≠ 0 := (sub_pos.mpr h).ne'
  rw [height, mul_div_cancel₀ _ this]
  ring

private theorem height_comm {a b : ℝ × ℝ} (h : a.1 ≠ b.1) (u : ℝ) :
    height a b u = height b a u := by
  have h₁ : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h.symm
  have h₂ : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr h
  unfold height
  field_simp
  ring

private def Between (a b : ℝ × ℝ) (u : ℝ) : Prop := a.1 < u ∧ u < b.1 ∨ b.1 < u ∧ u < a.1

private theorem between_comm (a b : ℝ × ℝ) (u : ℝ) : Between a b u ↔ Between b a u := or_comm

private theorem between_iff {a b : ℝ × ℝ} (h : a.1 < b.1) (u : ℝ) :
    Between a b u ↔ a.1 < u ∧ u < b.1 :=
  or_iff_left fun h' => by linarith [h'.1, h'.2]

section
variable {V : Type}

open Classical in
private noncomputable def above (g : V → ℝ × ℝ) (v x y : V) : ZMod 2 :=
  if Between (g x) (g y) (g v).1 ∧ height (g x) (g y) (g v).1 < (g v).2 then 1 else 0

open Classical in
private noncomputable def below (g : V → ℝ × ℝ) (v x y : V) : ZMod 2 :=
  if Between (g x) (g y) (g v).1 ∧ (g v).2 < height (g x) (g y) (g v).1 then 1 else 0

open Classical in
private noncomputable def leftOf (g : V → ℝ × ℝ) (x v : V) : ZMod 2 :=
  if (g x).1 < (g v).1 then 1 else 0

private theorem above_comm {g : V → ℝ × ℝ} (hg : Function.Injective fun v => (g v).1) {x y : V}
    (h : x ≠ y) (v : V) : above g v x y = above g v y x := by
  unfold above
  rw [height_comm (fun he => h (hg he)), between_comm]

private theorem below_comm {g : V → ℝ × ℝ} (hg : Function.Injective fun v => (g v).1) {x y : V}
    (h : x ≠ y) (v : V) : below g v x y = below g v y x := by
  unfold below
  rw [height_comm (fun he => h (hg he)), between_comm]

-- A drawing in which disjoint edges do not meet and no vertex lies on another edge.
private structure Clear (G : SimpleGraph V) (g : V → ℝ × ℝ) : Prop where
  inj : Function.Injective fun v => (g v).1
  edges : ∀ v w x y, G.Adj v w → G.Adj x y → v ≠ x → v ≠ y → w ≠ x → w ≠ y → ∀ u,
    (g v).1 ≤ u → u ≤ (g w).1 → (g x).1 ≤ u → u ≤ (g y).1 →
    height (g v) (g w) u ≠ height (g x) (g y) u
  vertex : ∀ u x y, G.Adj x y → u ≠ x → u ≠ y → (g x).1 ≤ (g u).1 → (g u).1 ≤ (g y).1 →
    (g u).2 ≠ height (g x) (g y) (g u).1

private theorem pos_iff_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ u, a ≤ u → u ≤ b → f u ≠ 0) : 0 < f a ↔ 0 < f b := by
  have key := intermediate_value_uIcc (a := a) (b := b) hf.continuousOn
  rw [Set.uIcc_of_le hab] at key
  constructor <;> intro h <;> by_contra hn
  · obtain ⟨u, hu, h⟩ := key (Set.mem_uIcc.mpr (.inr ⟨not_lt.mp hn, h.le⟩))
    exact h0 u hu.1 hu.2 h
  · obtain ⟨u, hu, h⟩ := key (Set.mem_uIcc.mpr (.inl ⟨not_lt.mp hn, h.le⟩))
    exact h0 u hu.1 hu.2 h

private theorem Clear.edges_ordered {G : SimpleGraph V} {g : V → ℝ × ℝ} (h : Clear G g)
    {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y) (h₁ : v ≠ x) (h₂ : v ≠ y) (h₃ : w ≠ x)
    (h₄ : w ≠ y) (hv : (g v).1 < (g w).1) (hx : (g x).1 < (g y).1) :
    above g v x y + above g w x y = below g x v w + below g y v w := by
  -- The gap between the two lines has no zero over the common part of the two edges.
  let D (u : ℝ) : ℝ := height (g v) (g w) u - height (g x) (g y) u
  have hD : Continuous D := by
    unfold D height
    fun_prop
  have hne := h.edges v w x y hvw hxy h₁ h₂ h₃ h₄
  have sign {a b : ℝ} (hab : a ≤ b) (h₁ : (g v).1 ≤ a) (h₂ : b ≤ (g w).1) (h₃ : (g x).1 ≤ a)
      (h₄ : b ≤ (g y).1) : 0 < D a ↔ 0 < D b :=
    pos_iff_pos hD hab fun u ha hb => sub_ne_zero.mpr
      (hne u (h₁.trans ha) (hb.trans h₂) (h₃.trans ha) (hb.trans h₄))
  have dv : height (g x) (g y) (g v).1 < (g v).2 ↔ 0 < D (g v).1 := by
    simp only [D, height_left, sub_pos]
  have dw : height (g x) (g y) (g w).1 < (g w).2 ↔ 0 < D (g w).1 := by
    simp only [D, height_right hv, sub_pos]
  have dx : (g x).2 < height (g v) (g w) (g x).1 ↔ 0 < D (g x).1 := by
    simp only [D, height_left, sub_pos]
  have dy : (g y).2 < height (g v) (g w) (g y).1 ↔ 0 < D (g y).1 := by
    simp only [D, height_right hx, sub_pos]
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [above, below, between_iff hx, between_iff hv, dv, dw, dx, dy]
  have n₁ : (g v).1 ≠ (g x).1 := fun he => h₁ (h.inj he)
  have n₂ : (g v).1 ≠ (g y).1 := fun he => h₂ (h.inj he)
  have n₃ : (g w).1 ≠ (g x).1 := fun he => h₃ (h.inj he)
  have n₄ : (g w).1 ≠ (g y).1 := fun he => h₄ (h.inj he)
  rcases n₁.lt_or_gt with a₁ | a₁ <;> rcases n₄.lt_or_gt with a₄ | a₄
  · rcases n₃.lt_or_gt with a₃ | a₃
    · simp [a₁.not_gt, a₃.not_gt, a₄.not_gt]
    · have := sign a₃.le a₁.le le_rfl le_rfl a₄.le
      simp [a₁, a₃, a₄, a₁.not_gt, a₄.not_gt, this]
  · have := sign hx.le a₁.le a₄.le le_rfl le_rfl
    by_cases hp : 0 < D (g y).1 <;>
      simp [a₁, a₄, a₁.not_gt, a₄.not_gt, a₁.trans hx, hx.trans a₄, this, hp, two]
  · have := sign hv.le le_rfl le_rfl a₁.le a₄.le
    by_cases hp : 0 < D (g w).1 <;>
      simp [a₁, a₄, a₁.not_gt, a₄.not_gt, a₁.trans hv, hv.trans a₄, this, hp, two]
  · rcases n₂.lt_or_gt with a₂ | a₂
    · have := sign a₂.le le_rfl a₄.le a₁.le le_rfl
      simp [a₁, a₂, a₄, a₁.not_gt, a₄.not_gt, this]
    · simp [a₁.not_gt, a₂.not_gt, a₄.not_gt]

private theorem Clear.parity {G : SimpleGraph V} {g : V → ℝ × ℝ} (h : Clear G g) :
    Parity G (above g) (below g) (leftOf g) where
  edges := by
    intro v w x y hvw hxy h₁ h₂ h₃ h₄
    have nv : (g v).1 ≠ (g w).1 := fun he => hvw.ne (h.inj he)
    have nx : (g x).1 ≠ (g y).1 := fun he => hxy.ne (h.inj he)
    rcases nv.lt_or_gt with a | a <;> rcases nx.lt_or_gt with b | b
    · exact h.edges_ordered hvw hxy h₁ h₂ h₃ h₄ a b
    · rw [above_comm h.inj hxy.ne, above_comm h.inj hxy.ne, add_comm (below g x v w)]
      exact h.edges_ordered hvw hxy.symm h₂ h₁ h₄ h₃ a b
    · rw [below_comm h.inj hvw.ne, below_comm h.inj hvw.ne, add_comm (above g v x y)]
      exact h.edges_ordered hvw.symm hxy h₃ h₄ h₁ h₂ a b
    · rw [above_comm h.inj hxy.ne, above_comm h.inj hxy.ne, below_comm h.inj hvw.ne,
        below_comm h.inj hvw.ne, add_comm (below g x w v), add_comm (above g v y x)]
      exact h.edges_ordered hvw.symm hxy.symm h₄ h₃ h₂ h₁ a b
  sides := by
    have key : ∀ u x y, G.Adj x y → u ≠ x → u ≠ y → (g x).1 < (g y).1 →
        above g u x y + below g u x y = leftOf g x u + leftOf g y u := by
      intro u x y hxy h₁ h₂ hx
      have two : (1 : ZMod 2) + 1 = 0 := by decide
      have n₁ : (g u).1 ≠ (g x).1 := fun he => h₁ (h.inj he)
      have n₂ : (g u).1 ≠ (g y).1 := fun he => h₂ (h.inj he)
      simp only [above, below, leftOf, between_iff hx]
      rcases n₁.lt_or_gt with a | a
      · simp [a.not_gt, (a.trans hx).not_gt]
      · rcases n₂.lt_or_gt with b | b
        · rcases (h.vertex u x y hxy h₁ h₂ a.le b.le).lt_or_gt with d | d <;>
            simp [a, b, b.not_gt, d, d.not_gt]
        · simp [a, b, b.not_gt, two]
    intro u x y hxy h₁ h₂
    have nx : (g x).1 ≠ (g y).1 := fun he => hxy.ne (h.inj he)
    rcases nx.lt_or_gt with a | a
    · exact key u x y hxy h₁ h₂ a
    · rw [above_comm h.inj hxy.ne, below_comm h.inj hxy.ne, add_comm (leftOf g x u)]
      exact key u y x hxy.symm h₂ h₁ a
  order := by
    intro u v huv
    have n : (g u).1 ≠ (g v).1 := fun he => huv (h.inj he)
    rcases n.lt_or_gt with a | a <;> simp [leftOf, a, a.not_gt]

-- Shearing a crossing-free drawing gives the vertices distinct abscissas.
private theorem exists_clear [Finite V] {G : SimpleGraph V} [Nonempty V] (h : G.IsPlanar)
    (hdeg : ∀ v, ∃ w, G.Adj v w) : ∃ g : V → ℝ × ℝ, Clear G g := by
  obtain ⟨f, hf, -, hseg⟩ := h.resolve_left (not_not.mpr ‹_›)
  obtain ⟨t, ht⟩ := (Set.finite_range fun vw : V × V =>
    -((f vw.1).1 - (f vw.2).1) / ((f vw.1).2 - (f vw.2).2)).exists_notMem
  let g (v : V) : ℝ × ℝ := ((f v).1 + t * (f v).2, (f v).2)
  have hg : Function.Injective fun v => (g v).1 := by
    intro v w he
    have he' : (f v).1 + t * (f v).2 = (f w).1 + t * (f w).2 := he
    by_cases hy : (f v).2 = (f w).2
    · exact hf (Prod.ext (by rw [hy] at he'; linarith) hy)
    · refine (ht ⟨(v, w), ?_⟩).elim
      rw [div_eq_iff (sub_ne_zero.mpr hy)]
      linarith
  have onSeg {a b : V} {u : ℝ} (hab : (g a).1 < (g b).1) (h₁ : (g a).1 ≤ u) (h₂ : u ≤ (g b).1) :
      (u - t * height (g a) (g b) u, height (g a) (g b) u) ∈ SimpleGraph.Segment (f a) (f b) := by
    have hpos : 0 < (g b).1 - (g a).1 := sub_pos.mpr hab
    refine ⟨(u - (g a).1) / ((g b).1 - (g a).1), div_nonneg (by linarith) hpos.le,
      (div_le_one hpos).mpr (by linarith), ?_, ?_⟩
    · simp only [height, g] at hpos ⊢
      field_simp
      ring
    · simp only [height, g]
      ring
  have ends {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y) (hv : v ≠ x) (hv' : v ≠ y)
      {P : ℝ × ℝ} (h₁ : P ∈ SimpleGraph.Segment (f v) (f w))
      (h₂ : P ∈ SimpleGraph.Segment (f x) (f y)) : P = f w ∧ (w = x ∨ w = y) := by
    have hne : ({v, w} : Set V) ≠ {x, y} := by
      intro he
      have hm : v ∈ ({x, y} : Set V) := he ▸ Set.mem_insert v _
      exact hm.elim hv hv'
    obtain ⟨h₃ | h₃, h₄ | h₄⟩ := hseg hvw hxy hne ⟨h₁, h₂⟩
    · exact (hv (hf (h₃.symm.trans h₄))).elim
    · exact (hv' (hf (h₃.symm.trans h₄))).elim
    · exact ⟨h₃, .inl (hf (h₃.symm.trans h₄))⟩
    · exact ⟨h₃, .inr (hf (h₃.symm.trans h₄))⟩
  refine ⟨g, hg, fun v w x y hvw hxy h₁ h₂ h₃ h₄ u a₁ a₂ a₃ a₄ he => ?_,
    fun u x y hxy h₁ h₂ a₁ a₂ he => ?_⟩
  · have hv := (a₁.trans a₂).lt_of_ne fun he => hvw.ne (hg he)
    have hx := (a₃.trans a₄).lt_of_ne fun he => hxy.ne (hg he)
    have hm := onSeg hv a₁ a₂
    rw [he] at hm
    exact (ends hvw hxy h₁ h₂ hm (onSeg hx a₃ a₄)).2.elim h₃ h₄
  · obtain ⟨w, hw⟩ := hdeg u
    have hx := (a₁.trans a₂).lt_of_ne fun he => hxy.ne (hg he)
    have hm := onSeg hx a₁ a₂
    rw [← he, show ((g u).1 - t * (g u).2, (g u).2) = f u from
      Prod.ext (by simp only [g]; ring) rfl] at hm
    exact hw.ne (hf (ends hw hxy h₁ h₂ ⟨0, le_rfl, zero_le_one, by simp, by simp⟩ hm).1)

private theorem hasBookEmbedding_of_isPlanar [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hP : G.IsPlanar) (hH : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V) : HasBookEmbedding G 2 := by
  classical
  obtain ⟨a, w, hw⟩ := hH (by omega)
  have instLocalAuto1 : Nonempty V := ⟨a⟩
  have hlen := hw.length_eq
  have tour : Tour G w.length w.getVert :=
    { closed := by rw [w.getVert_length, w.getVert_zero]
      inj := fun i hi j hj h => hw.isCycle.getVert_injOn' (Nat.le_sub_one_of_lt hi)
        (Nat.le_sub_one_of_lt hj) h
      adj := fun i hi => w.adj_getVert_succ hi }
  have index : ∀ v, ∃ i < w.length, w.getVert i = v := by
    intro v
    obtain ⟨i, hi, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hw.mem_support v)
    rcases hle.lt_or_eq with hlt | rfl
    · exact ⟨i, hlt, hi⟩
    · exact ⟨0, by omega, tour.closed.symm.trans hi⟩
  choose pos hlt hpos using index
  obtain ⟨g, hg⟩ := exists_clear hP fun v =>
    ⟨w.getVert (pos v + 1), by simpa only [hpos] using tour.adj _ (hlt v)⟩
  let σ := side (above g) (below g) w.getVert w.length
  let color (e : ↥G.edgeSet) : Fin 2 :=
    if ∃ v w, e.val = s(v, w) ∧ pos v < pos w ∧ σ v w = 1 then 1 else 0
  have hcolor {v w : V} (h : G.Adj v w) (hvw : pos v < pos w) :
      color ⟨s(v, w), h⟩ = 1 ↔ σ v w = 1 := by
    have : (∃ x y, s(v, w) = s(x, y) ∧ pos x < pos y ∧ σ x y = 1) ↔ σ v w = 1 := by
      constructor
      · rintro ⟨x, y, he, hxy, hs⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs
        · omega
      · exact fun hs => ⟨v, w, rfl, hvw, hs⟩
    simp only [color, this]
    split_ifs with hs <;> simp [hs]
  have key {v w x y : V} (hvw : G.Adj v w) (hxy : G.Adj x y) (h₁ : pos v < pos x)
      (h₂ : pos x < pos w) (h₃ : pos w < pos y) :
      color ⟨s(v, w), hvw⟩ ≠ color ⟨s(x, y), hxy⟩ := by
    intro he
    have hs := side_add_side hg.parity tour h₁ h₂ h₃ (hlt y) (by simpa only [hpos] using hvw)
      (by simpa only [hpos] using hxy)
    simp only [hpos] at hs
    have hi : σ v w = 1 ↔ σ x y = 1 := by
      rw [← hcolor hvw (h₁.trans h₂), ← hcolor hxy (h₂.trans h₃), he]
    have two : ∀ a b : ZMod 2, a + b = 1 → ¬(a = 1 ↔ b = 1) := by decide
    exact two _ _ hs hi
  refine ⟨pos, fun v w h => by rw [← hpos v, ← hpos w, h], color, ?_⟩
  rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hc⟩
  obtain rfl := (Sym2.mem_and_mem_iff hvw).mp ⟨hv, hw⟩
  obtain rfl := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
  rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact key h₁ h₂ a b c
  · exact (key h₂ h₁ a b c).symm

end

/-! ### Combining certificates -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open IsPolyTime (combine)
open GraphColoring (GraphColoringInstance graphColoringDec)
open BookThicknessTwo (BookThicknessTwoInstance bookThicknessTwoDec)
open HamiltonianPathBetweenTwoPoints (HamiltonianPathBetweenTwoPointsInstance
  HamiltonianPathBetweenTwoPointsFeasible hamiltonianPathBetweenTwoPointsDec)

-- A verifier that also bounds the length of the certificate accepts no certificate of a
-- no-instance, however long.
private theorem exists_sound_verifier {L : DecisionProblem} (hL : L ∈ Cslib.Complexity.NP) :
    ∃ (p : Polynomial ℕ) (V : List Bool → List Bool → Bool),
      IsPolyTime (fun s => V (firstFrame s) (afterFrame s)) ∧
      (∀ x, L x = true → ∃ w, w.length ≤ p.eval x.length ∧ V x w = true) ∧
      ∀ x w, V x w = true → L x = true := by
  obtain ⟨p, R, hR, h⟩ := hL
  refine ⟨p, fun x w =>
    decide (w.length ≤ (List.replicate (p.eval x.length) false).length) && R (x, w), ?_, ?_, ?_⟩
  · exact combine Bool.and
      ((polyPair (polyFirstFrame.comp (polySize p)) polyAfterFrame).comp polyLengthLe)
      ((polyPair polyFirstFrame polyAfterFrame).comp hR)
  · intro x hx
    obtain ⟨w, hw, hr⟩ := (h x).mp hx
    exact ⟨w, hw, by simp [hw, hr]⟩
  · intro x w hw
    simp only [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact (h x).mpr ⟨w, hw⟩

-- A search for a short string `e`, with a test in P and two conditions in NP, stays in NP.
private theorem mem_NP_of_search {A B T : DecisionProblem} {D : List Bool → Bool}
    (hA : A ∈ Cslib.Complexity.NP) (hB : B ∈ Cslib.Complexity.NP) (hD : IsPolyTime D)
    (h₁ : ∀ x, T x = true → A x = true ∧ ∃ e : List Bool, e.length ≤ 4 * (x.length + 1) ∧
      D (delimit x ++ e) = true ∧ B (delimit x ++ e) = true)
    (h₂ : ∀ x e, A x = true → D (delimit x ++ e) = true → B (delimit x ++ e) = true →
      T x = true) : T ∈ Cslib.Complexity.NP := by
  obtain ⟨p, V, hV, hVc, hVs⟩ := exists_sound_verifier hA
  obtain ⟨q, W, hW, hWc, hWs⟩ := exists_sound_verifier hB
  let packed (q : List Bool × List Bool) := delimit q.1 ++ firstFrame (afterFrame q.2)
  refine ⟨Polynomial.C 2 * p + Polynomial.C 8 * (Polynomial.X + 1) + 2 +
      q.comp (Polynomial.C 6 * Polynomial.X + 5),
    fun r => V r.1 (firstFrame r.2) && D (packed r) && W (packed r) (afterFrame (afterFrame r.2)),
    ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have he := polyPack hx ((hw.comp polyAfterFrame).comp polyFirstFrame)
    have h := combine Bool.and (combine Bool.and
      ((polyPack hx (hw.comp polyFirstFrame)).comp hV) (he.comp hD))
      ((polyPack he ((hw.comp polyAfterFrame).comp polyAfterFrame)).comp hW)
    refine polyFromRaw h fun ⟨x, w⟩ => ?_
    have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, packed]
  · obtain ⟨ha, e, he, hd, hb⟩ := h₁ x hx
    obtain ⟨a, hal, hav⟩ := hVc x ha
    obtain ⟨b, hbl, hbv⟩ := hWc _ hb
    refine ⟨delimit a ++ (delimit e ++ b), ?_, by
      simp only [packed, firstFrame_delimit, afterFrame_delimit, hav, hd, hbv, Bool.and_self]⟩
    have hmono := TM2Composition.eval_mono q (show (delimit x ++ e).length ≤ 6 * x.length + 5 by
      simp only [List.length_append, length_delimit]
      omega)
    simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp,
      Polynomial.eval_ofNat] at hbl hmono ⊢
    omega
  · rintro ⟨w, -, hw⟩
    simp only [Bool.and_eq_true] at hw
    exact h₂ x _ (hVs _ _ hw.1.1) hw.1.2 (hWs _ _ hw.2)

/-! ### The parts of an instance -/

-- The vertex count and edge list of an instance `x`.
private def graphPart (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ firstFrame (afterFrame x)

private theorem polyGraphPart : IsPolyTime graphPart :=
  polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)

-- The Hamiltonian path instance made of the graph of `x` and the ends `e`, on `delimit x ++ e`.
private def pathPart (s : List Bool) : List Bool :=
  delimit (firstFrame (firstFrame s)) ++
    (delimit (firstFrame (afterFrame (firstFrame s))) ++ afterFrame s)

private theorem polyPathPart : IsPolyTime pathPart :=
  polyPack (polyFirstFrame.comp polyFirstFrame)
    (polyPack ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame) polyAfterFrame)

private def sameEdge (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame f) = decodeNat (afterFrame e))

-- On `delimit x ++ e`: `x` asks for three colors and has at least three vertices, and `e` is one
-- of its listed edges.
private def closes (s : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame (firstFrame s))) = decodeNat (encodeNat 3)) &&
    decide (decodeNat (encodeNat 2) < decodeNat (firstFrame (firstFrame s))) &&
    anyF sameEdge (afterFrame s) (firstFrame (afterFrame (firstFrame s)))

private theorem polyCloses : IsPolyTime closes := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hsame : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g))
  exact combine Bool.and (combine Bool.and
    (polyNatEq ((f.comp g).comp g) (polyConst _)) (polyNatLt (polyConst _) (f.comp f)))
    (polyAnyF hsame g ((f.comp g).comp f))

private theorem closes_iff {x e : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : GraphColoringInstance)) :
    closes (delimit x ++ e) = true ↔ K = 3 ∧ 3 ≤ n ∧
      (decodeNat (firstFrame e), decodeNat (afterFrame e)) ∈ es := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hK⟩ := decode_pair_fields hr
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hK' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hany : anyF sameEdge e (firstFrame (afterFrame x)) = es.any fun r =>
      decide (r.1 = decodeNat (firstFrame e)) && decide (r.2 = decodeNat (afterFrame e)) := by
    refine anyF_decode he fun b r hb => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := r.1) (b := r.2) hb
    rw [sameEdge, (Option.some.inj h₁ : decodeNat (firstFrame b) = r.1),
      (Option.some.inj h₂ : decodeNat (afterFrame b) = r.2)]
  simp only [closes, firstFrame_delimit, afterFrame_delimit, hn', hK', hany, decode_encodeNat,
    Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr Nat.succ_le_iff.symm ⟨?_, fun h => ⟨_, h, rfl, rfl⟩⟩
  rintro ⟨r, hr, h₁, h₂⟩
  rwa [← h₁, ← h₂]

private theorem bookThicknessTwoDec_graphPart {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : GraphColoringInstance)) :
    bookThicknessTwoDec (graphPart x) = true ↔ BookThicknessTwo.WellFormed (n, es) ∧
      HasBookEmbedding (GraphColoring.Graph (n, es, K)) 2 := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have h : bitDecode (graphPart x) = some ((n, es) : BookThicknessTwoInstance) := by
    simp only [graphPart, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, (decode_pair_fields hr).1, Option.map_some]
  simp only [bookThicknessTwoDec, h, decide_eq_true_eq]
  rfl

private theorem hamiltonianPathDec_pathPart {x e : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : GraphColoringInstance)) :
    hamiltonianPathBetweenTwoPointsDec (pathPart (delimit x ++ e)) = true ↔
      ∃ u v, bitDecode e = some ((u, v) : ℕ × ℕ) ∧
        HamiltonianPathBetweenTwoPoints.WellFormed (n, es, u, v) ∧
        HamiltonianPathBetweenTwoPointsFeasible (n, es, u, v) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have h : bitDecode (α := HamiltonianPathBetweenTwoPointsInstance) (pathPart (delimit x ++ e)) =
      (bitDecode (α := ℕ × ℕ) e).map fun r => (n, es, r) := by
    simp only [pathPart, firstFrame_delimit, afterFrame_delimit]
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, hn]
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp only [Option.bind_some, (decode_pair_fields hr).1, Option.map_map, Function.comp_def]
  rw [hamiltonianPathBetweenTwoPointsDec, h]
  cases he : bitDecode (α := ℕ × ℕ) e with
  | none => simp
  | some r => simp [Prod.ext_iff]

-- The binary code of a listed edge is short.
private theorem length_edge_le {x : List Bool} {n K u v : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : GraphColoringInstance)) (hu : u < n) (hv : v < n) :
    (bitEncode (u, v)).length ≤ 4 * (x.length + 1) := by
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  have hsize : n.size ≤ (firstFrame x).length + 1 := by
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _
  have hlen := length_frames x
  have h₁ := Nat.size_le_size hu.le
  have h₂ := Nat.size_le_size hv.le
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only
  omega

/-- **3-COLORABILITY on planar Hamiltonian graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityPlanarHamiltonian_mem_NP :
    threeColorabilityPlanarHamiltonianDec ∈ Cslib.Complexity.NP := by
  have hbook : (fun x => graphColoringDec x && bookThicknessTwoDec (graphPart x)) ∈
      Cslib.Complexity.NP := by
    refine mem_NP_of_search (D := fun _ => true)
      GraphColoring.Verification.graphColoringDec_mem_NP
      (comp_mem_NP BookThicknessTwo.bookThicknessTwo_mem_NP (polyFirstFrame.comp polyGraphPart))
      (polyHead (polyConst [true])) (fun x hx => ?_) fun x e h₁ _ h₂ => ?_
    · rw [Bool.and_eq_true] at hx
      exact ⟨hx.1, [], by simp, rfl, by simpa only [Function.comp_apply, firstFrame_delimit]
        using hx.2⟩
    · simp only [Function.comp_apply, firstFrame_delimit] at h₂
      rw [h₁, h₂, Bool.and_self]
  refine mem_NP_of_search hbook
    (comp_mem_NP HamiltonianPathBetweenTwoPoints.hamiltonianPathBetweenTwoPoints_mem_NP
      polyPathPart) polyCloses (fun x hx => ?_) fun x e h₁ h₂ h₃ => ?_
  · cases hi : bitDecode (α := GraphColoringInstance) x with
    | none => simp [threeColorabilityPlanarHamiltonianDec, hi] at hx
    | some i =>
      obtain ⟨n, es, K⟩ := i
      simp only [threeColorabilityPlanarHamiltonianDec, hi, decide_eq_true_eq] at hx
      obtain ⟨⟨hw, hK, hplanar, hn, hham⟩, hcol⟩ := hx
      have hn : 3 ≤ n := hn
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hgc : graphColoringDec x = true := by
        simp only [graphColoringDec, hi, decide_eq_true_eq]
        exact ⟨hw, hcol⟩
      have hbt := (bookThicknessTwoDec_graphPart hi).mpr
        ⟨hw, hasBookEmbedding_of_isPlanar hplanar hham (by simpa using hn)⟩
      refine ⟨by rw [hgc, hbt, Bool.and_self], ?_⟩
      obtain ⟨a, b, p, hab, hp, -⟩ :=
        SimpleGraph.isHamiltonian_iff_exists_adj_and_isHamiltonian.mp hham
      have edge : ∃ u v, (u, v) ∈ es ∧ u < n ∧ v < n ∧
          HamiltonianPathBetweenTwoPointsFeasible (n, es, u, v) := by
        rcases hab.2 with he | he
        · exact ⟨a, b, he, a.isLt, b.isLt, a.isLt, b.isLt, p, hp⟩
        · exact ⟨b, a, he, b.isLt, a.isLt, b.isLt, a.isLt, p.reverse, hp.reverse⟩
      obtain ⟨u, v, he, hu, hv, hpath⟩ := edge
      have hd := decode_pair_fields (bitDecode_bitEncode ((u, v) : ℕ × ℕ))
      refine ⟨bitEncode (u, v), length_edge_le hi hu hv, (closes_iff hi).mpr ⟨hK, hn, ?_⟩,
        (hamiltonianPathDec_pathPart hi).mpr ⟨u, v, bitDecode_bitEncode _,
          ⟨⟨by omega, hw⟩, hu, hv⟩, hpath⟩⟩
      rwa [(Option.some.inj hd.1 : decodeNat _ = u), (Option.some.inj hd.2 : decodeNat _ = v)]
  · rw [Bool.and_eq_true] at h₁
    cases hi : bitDecode (α := GraphColoringInstance) x with
    | none => simp [graphColoringDec, hi] at h₁
    | some i =>
      obtain ⟨n, es, K⟩ := i
      obtain ⟨hgc, hbt⟩ := h₁
      simp only [graphColoringDec, hi, decide_eq_true_eq] at hgc
      obtain ⟨hw, hcol⟩ := hgc
      obtain ⟨-, hbook⟩ := (bookThicknessTwoDec_graphPart hi).mp hbt
      obtain ⟨hK, hn, he⟩ := (closes_iff hi).mp h₂
      obtain ⟨u, v, hd, -, hu, hv, p, hp⟩ := (hamiltonianPathDec_pathPart hi).mp h₃
      obtain ⟨hd₁, hd₂⟩ := decode_pair_fields hd
      rw [(Option.some.inj hd₁ : decodeNat _ = u), (Option.some.inj hd₂ : decodeNat _ = v)] at he
      have hadj : (GraphColoring.Graph (n, es, K)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        ⟨fun h => (hw.2 _ he).2.2.1 (congrArg Fin.val h), .inl he⟩
      have hham (q : (GraphColoring.Graph (n, es, K)).Walk ⟨u, hu⟩ ⟨v, hv⟩)
          (hq : q.IsHamiltonian) : (GraphColoring.Graph (n, es, K)).IsHamiltonian := by
        have hlen : q.length = n - 1 := by simpa using hq.length_eq
        exact hq.isHamiltonian_of_adj hadj (by omega)
      simp only [threeColorabilityPlanarHamiltonianDec, hi, decide_eq_true_eq]
      exact ⟨⟨hw, hK, isPlanar_of_hasBookEmbedding hbook, hn, hham p hp⟩, hcol⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian
