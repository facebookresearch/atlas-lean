/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsFixedBoundMemNP
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# MIN-SUM MULTICENTER with unit weights and lengths on planar graphs of maximum degree 3: NP

This module proves that MIN-SUM MULTICENTER, restricted to unit weights and unit lengths on planar
graphs of maximum vertex degree at most `3`, belongs to NP. Undecodable bitstrings, and bitstrings
decoding to an instance which violates one of these restrictions, are no-instances.

## Main results

* `MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree.`
  `minSumMulticenterUnitPlanarMaxDegreeThree_mem_NP`: the decision problem is in NP.

## The certificate

* *Planarity.* Each vertex has a height, all distinct, and each edge has a rank. When an edge
  passes the height of a vertex `v`, all edges at `v` have a smaller rank than it, or all have a
  larger one. A drawing gives such numbers: shear it until the heights are distinct and extend the
  left-to-right order of the edges to a linear order. Conversely, for given heights and ranks the
  abscissae of a straight-line drawing solve a system of strict linear inequalities. By Gordan's
  alternative, an unsolvable system has a nonzero nonnegative combination which vanishes. Its
  partial sums by rank are bending moments, concave in the height away from the vertices of that
  rank, and the topmost edge separating a zero sum from a positive one gives a contradiction.
* *Degrees.* Each vertex has three slots, which contain all its neighbours.
* *Centres.* A point inside an edge can move to one of its two ends without increasing the sum of
  the distances: at least half of the vertices served by it enter it from that end. So the centres
  can be vertices. Each vertex has a label, and a vertex with a positive label has a neighbour with
  a smaller one. The centres are the vertices with label zero, and running totals of the labels and
  of the centres are compared with the two bounds of the instance.

The verifier only scans the lists of the instance and of the certificate, so it runs in polynomial
time, also on strings which are not canonical encodings.

Source: membership in NP is derived here for the problem defined in
`CSLibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThreeDefs`
([M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [ND51], p. 220)][garey1979computers] (not read; unverified); see also
O. Kariv and S. L. Hakimi (1979), doi:10.1137/0137041 (not read; unverified), credited in
`MinSumMulticenterUnitPlanarMaxDegreeThreeDefs`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree

/-! ### Sweeps and their stresses -/

-- Vertices sit at distinct even heights. The edge `e` rises from `lo e` to `hi e` at the rank
-- `x e`. The ranks at a vertex `v` lie in `[p v, q v]`, and edges passing `v` have other ranks.
private structure Sweep (V E : Type*) where
  lo : E → V
  hi : E → V
  y : V → ℤ
  x : E → ℤ
  p : V → ℤ
  q : V → ℤ
  y_inj : Function.Injective y
  even : ∀ v, Even (y v)
  lt : ∀ e, y (lo e) < y (hi e)
  simple : ∀ e f, lo e = lo f → hi e = hi f → e = f
  le : ∀ v, p v ≤ q v
  lo_mem : ∀ e, p (lo e) ≤ x e ∧ x e ≤ q (lo e)
  hi_mem : ∀ e, p (hi e) ≤ x e ∧ x e ≤ q (hi e)
  avoid : ∀ v e, y (lo e) < y v → y v < y (hi e) → x e < p v ∨ q v < x e

namespace Sweep

variable {V E : Type*} [Fintype E]

-- The total of `M` at height `h` over the edges to the left of the rank `c`.
private noncomputable def cut (s : Sweep V E) (M : E → ℤ → ℝ) (c h : ℤ) : ℝ :=
  ∑ e with s.x e < c, M e h

-- `M e h` is the bending moment of the edge `e` at height `h`.
private structure Stress (s : Sweep V E) (M : E → ℤ → ℝ) : Prop where
  below : ∀ e h, h ≤ s.y (s.lo e) → M e h = 0
  above : ∀ e h, s.y (s.hi e) ≤ h → M e h = 0
  concave : ∀ c h, (∀ v, s.y v = h → c ≤ s.p v ∨ s.q v < c) →
    s.cut M c (h + 1) + s.cut M c (h - 1) ≤ 2 * s.cut M c h

variable {s : Sweep V E} {M : E → ℤ → ℝ}

private theorem Stress.inside (S : s.Stress M) {e : E} {h : ℤ} (hM : M e h ≠ 0) :
    s.y (s.lo e) < h ∧ h < s.y (s.hi e) :=
  ⟨lt_of_not_ge fun hh => hM (S.below e h hh), lt_of_not_ge fun hh => hM (S.above e h hh)⟩

private theorem cut_congr {c d h : ℤ} (hc : c ≤ d)
    (hM : ∀ e, c ≤ s.x e → s.x e < d → M e h = 0) : s.cut M c h = s.cut M d h := by
  refine Finset.sum_subset (fun e he => ?_) fun e he hn => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he hn
    exact hM e (not_lt.mp hn) he

private theorem exists_rank {c h : ℤ} (hne : s.cut M c h ≠ s.cut M (c + 1) h) :
    ∃ e, s.x e = c ∧ M e h ≠ 0 := by
  by_contra! hn
  exact hne (cut_congr (by omega) fun e h₁ h₂ => hn e (by omega))

-- At the height of `v` all cuts through the ranks of `v` agree.
private theorem Stress.cut_vertex (S : s.Stress M) {v : V} {c : ℤ} (h₁ : s.p v ≤ c)
    (h₂ : c ≤ s.q v + 1) : s.cut M c (s.y v) = s.cut M (s.p v) (s.y v) := by
  refine (cut_congr h₁ fun e he hc => ?_).symm
  by_contra hM
  have h := S.inside hM
  have := s.avoid v e h.1 h.2
  omega

-- A negative minimum would persist at all larger heights, where every moment vanishes.
private theorem Stress.nonneg (S : s.Stress M) (c h : ℤ) : 0 ≤ s.cut M c h := by
  classical
  obtain ⟨B, hB⟩ := (Set.finite_range fun e => s.y (s.hi e)).bddAbove
  obtain ⟨A, hA⟩ := (Set.finite_range fun e => s.y (s.lo e)).bddBelow
  have top (c h : ℤ) (hh : B ≤ h) : s.cut M c h = 0 :=
    Finset.sum_eq_zero fun e _ => S.above e h ((hB ⟨e, rfl⟩).trans hh)
  have bot (c h : ℤ) (hh : h ≤ A) : s.cut M c h = 0 :=
    Finset.sum_eq_zero fun e _ => S.below e h (hh.trans (hA ⟨e, rfl⟩))
  have fin : (Set.range fun z : ℤ × ℤ => s.cut M z.1 z.2).Finite := by
    refine (((Finset.univ ×ˢ Finset.Icc A B).image
      fun z : Finset E × ℤ => ∑ e ∈ z.1, M e z.2).finite_toSet.insert 0).subset ?_
    rintro _ ⟨⟨c, h⟩, rfl⟩
    by_cases hh : A ≤ h ∧ h ≤ B
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(Finset.univ.filter (s.x · < c), h), by simpa using hh, rfl⟩))
    · refine Or.inl ?_
      rcases not_and_or.mp hh with hh | hh
      · exact bot c h (by omega)
      · exact top c h (by omega)
  obtain ⟨_, ⟨⟨c₀, h₀⟩, rfl⟩, hmin⟩ := Set.exists_min_image _ id fin ⟨_, ⟨(0, 0), rfl⟩⟩
  have least (c h : ℤ) : s.cut M c₀ h₀ ≤ s.cut M c h := hmin _ ⟨(c, h), rfl⟩
  have climb (n : ℕ) : ∃ c, s.cut M c (h₀ + n) = s.cut M c₀ h₀ := by
    induction n with
    | zero => exact ⟨c₀, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd, hfree⟩ : ∃ d, s.cut M d (h₀ + n) = s.cut M c₀ h₀ ∧
          ∀ v, s.y v = h₀ + n → d ≤ s.p v ∨ s.q v < d := by
        by_cases hv : ∃ v, s.y v = h₀ + n ∧ s.p v < c ∧ c ≤ s.q v
        · obtain ⟨v, hy, h₁, h₂⟩ := hv
          refine ⟨s.p v, ?_, fun w hw => Or.inl ?_⟩
          · rw [← hc, ← hy]
            exact (S.cut_vertex h₁.le (by omega)).symm
          · rw [s.y_inj (hw.trans hy.symm)]
        · exact ⟨c, hc, fun v hy => by
            by_contra hn
            exact hv ⟨v, hy, by omega, by omega⟩⟩
      have h₁ := S.concave d _ hfree
      have h₂ := least d (h₀ + n + 1)
      have h₃ := least d (h₀ + n - 1)
      exact ⟨d, by push_cast; rw [← add_assoc]; linarith⟩
  obtain ⟨d, hd⟩ := climb (B - h₀).toNat
  have := least c h
  rw [← hd, top d _ (by omega)] at this
  exact this

private theorem spread {g : ℤ → ℝ} {a b k : ℤ} (nonneg : ∀ h, 0 ≤ g h)
    (concave : ∀ h, a < h → h < b → g (h + 1) + g (h - 1) ≤ 2 * g h) (ha : a < k) (hb : k < b)
    (hk : g k = 0) {h : ℤ} (h₁ : a ≤ h) (h₂ : h ≤ b) : g h = 0 := by
  have up (n : ℕ) : k + n ≤ b → g (k + n) = 0 := by
    induction n with
    | zero => intro _; simpa using hk
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have h₀ := ih (by omega)
      have h₁ := concave (k + n) (by omega) (by omega)
      have h₂ := nonneg (k + n + 1)
      have h₃ := nonneg (k + n - 1)
      rw [← add_assoc]
      linarith
  have down (n : ℕ) : a ≤ k - n → g (k - n) = 0 := by
    induction n with
    | zero => intro _; simpa using hk
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have h₀ := ih (by omega)
      have h₁ := concave (k - n) (by omega) (by omega)
      have h₂ := nonneg (k - n + 1)
      have h₃ := nonneg (k - n - 1)
      rw [← sub_sub]
      linarith
  rcases le_total k h with hh | hh
  · have := up (h - k).toNat (by omega)
    rwa [show k + ((h - k).toNat : ℤ) = h by omega] at this
  · have := down (k - h).toNat (by omega)
    rwa [show k - ((k - h).toNat : ℤ) = h by omega] at this

private theorem last_true {P : ℤ → Prop} {a b : ℤ} (hab : a ≤ b) (ha : P a) (hb : ¬ P b) :
    ∃ t, a ≤ t ∧ t < b ∧ (∀ u, a ≤ u → u ≤ t → P u) ∧ ¬ P (t + 1) := by
  by_contra! hn
  have all (n : ℕ) : a + n ≤ b → ∀ u, a ≤ u → u ≤ a + n → P u := by
    induction n with
    | zero =>
      intro _ u h₁ h₂
      obtain rfl : u = a := by push_cast at h₂; omega
      exact ha
    | succ n ih =>
      intro h u h₁ h₂
      push_cast at h h₂
      rcases h₂.lt_or_eq with h₃ | rfl
      · exact ih (by omega) u h₁ (by omega)
      · have := hn (a + n) (by omega) (by omega) (ih (by omega))
        rwa [add_assoc] at this
  exact hb (all (b - a).toNat (by omega) b hab (by omega))

private theorem first_true {P : ℤ → Prop} {a b : ℤ} (hab : a ≤ b) (ha : ¬ P a) (hb : P b) :
    ∃ t, a ≤ t ∧ t < b ∧ (∀ u, t < u → u ≤ b → P u) ∧ ¬ P t := by
  obtain ⟨t, h₁, h₂, h₃, h₄⟩ := last_true (P := fun u => P (-u)) (neg_le_neg hab)
    (by simpa using hb) (by simpa using ha)
  exact ⟨-(t + 1), by omega, by omega,
    fun u h₅ h₆ => by simpa using h₃ (-u) (by omega) (by omega), h₄⟩

variable (s M) in
private def Flat (c : ℤ) (e : E) : Prop :=
  ∀ h, s.y (s.lo e) ≤ h → h ≤ s.y (s.hi e) → s.cut M c h = 0

variable (s M) in
private def Full (c : ℤ) (e : E) : Prop :=
  ∀ h, s.y (s.lo e) < h → h < s.y (s.hi e) → 0 < s.cut M c h

private theorem Stress.flat (S : s.Stress M) {e : E} {c h : ℤ} (hc : c = s.x e ∨ c = s.x e + 1)
    (h₁ : s.y (s.lo e) < h) (h₂ : h < s.y (s.hi e)) (h₀ : s.cut M c h = 0) : s.Flat M c e := by
  intro k k₁ k₂
  refine spread (S.nonneg c) (fun h h₁ h₂ => S.concave c h fun v hv => ?_) h₁ h₂ h₀ k₁ k₂
  subst hv
  have := s.avoid v e h₁ h₂
  omega

private theorem Stress.full (S : s.Stress M) {e : E} {c h : ℤ} (hc : c = s.x e ∨ c = s.x e + 1)
    (h₁ : s.y (s.lo e) < h) (h₂ : h < s.y (s.hi e)) (h₀ : 0 < s.cut M c h) : s.Full M c e :=
  fun k k₁ k₂ => (S.nonneg c k).lt_of_ne' fun hk => h₀.ne' (S.flat hc k₁ k₂ hk h h₁.le h₂.le)

-- A zero at a vertex persists just above it, on both sides of the edges at the vertex.
private theorem Stress.pinch (S : s.Stress M) {v : V} (h₀ : s.cut M (s.p v) (s.y v) = 0) :
    s.cut M (s.p v) (s.y v + 1) = 0 ∧ s.cut M (s.q v + 1) (s.y v + 1) = 0 := by
  have near (c : ℤ) (hc : c ≤ s.p v ∨ s.q v < c) (h : s.cut M c (s.y v) = 0) :
      s.cut M c (s.y v + 1) = 0 := by
    have h₁ := S.concave c (s.y v) fun w hw => by rwa [s.y_inj hw]
    linarith [S.nonneg c (s.y v + 1), S.nonneg c (s.y v - 1)]
  refine ⟨near _ (.inl le_rfl) h₀, near _ (.inr (by omega)) ?_⟩
  rw [S.cut_vertex (by have := s.le v; omega) le_rfl, h₀]

-- Take the highest vertex at which an edge separating a zero cut from a positive one starts.
-- Two such edges bound a positive region above it. Their upper ends differ, and at the lower
-- of the two the region contains another separating edge, which starts higher.
private theorem Stress.cut_eq_zero (S : s.Stress M) (c h : ℤ) : s.cut M c h = 0 := by
  classical
  by_contra hne
  have pos : 0 < s.cut M c h := (S.nonneg c h).lt_of_ne' hne
  have zero {t k : ℤ} (h₀ : ¬ 0 < s.cut M t k) : s.cut M t k = 0 :=
    le_antisymm (not_lt.mp h₀) (S.nonneg t k)
  have rise {t k : ℤ} (h₀ : ¬ 0 < s.cut M t k) (h₁ : 0 < s.cut M (t + 1) k) :
      ∃ e, s.x e = t ∧ (s.y (s.lo e) < k ∧ k < s.y (s.hi e)) ∧
        s.Flat M t e ∧ s.Full M (t + 1) e := by
    obtain ⟨e, rfl, hM⟩ := exists_rank (by rw [zero h₀]; exact h₁.ne)
    have hi := S.inside hM
    exact ⟨e, rfl, hi, S.flat (.inl rfl) hi.1 hi.2 (zero h₀), S.full (.inr rfl) hi.1 hi.2 h₁⟩
  have fall {t k : ℤ} (h₀ : 0 < s.cut M t k) (h₁ : ¬ 0 < s.cut M (t + 1) k) :
      ∃ e, s.x e = t ∧ (s.y (s.lo e) < k ∧ k < s.y (s.hi e)) ∧
        s.Full M t e ∧ s.Flat M (t + 1) e := by
    obtain ⟨e, rfl, hM⟩ := exists_rank (c := t) (h := k) (by rw [zero h₁]; exact h₀.ne')
    have hi := S.inside hM
    exact ⟨e, rfl, hi, S.full (.inl rfl) hi.1 hi.2 h₀, S.flat (.inr rfl) hi.1 hi.2 (zero h₁)⟩
  have gap {v w : V} (h : s.y v < s.y w) : s.y v + 1 < s.y w := by
    obtain ⟨k, hk⟩ := s.even v
    obtain ⟨l, hl⟩ := s.even w
    omega
  let Mixed (e : E) : Prop := (s.Flat M (s.x e) e ∧ s.Full M (s.x e + 1) e) ∨
    (s.Full M (s.x e) e ∧ s.Flat M (s.x e + 1) e)
  obtain ⟨m, hm⟩ := (Set.finite_range s.x).bddBelow
  have low : ¬ 0 < s.cut M (min m c) h := by
    rw [cut, Finset.sum_eq_zero fun e he => ?_]
    · exact lt_irrefl 0
    · have := hm ⟨e, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      omega
  obtain ⟨t, -, t₁, t₂, t₃⟩ :=
    first_true (P := fun u => 0 < s.cut M u h) (min_le_right m c) low pos
  obtain ⟨e₀, x₀, -, h₀⟩ := rise t₃ (t₂ (t + 1) (by omega) (by omega))
  obtain ⟨e, he, hmax⟩ := (Finset.univ.filter Mixed).exists_max_image (fun e => s.y (s.lo e))
    ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by rwa [x₀])⟩⟩
  obtain ⟨c₁, c₂, k₁, k₂, k₃, k₄⟩ : ∃ c₁ c₂, (s.p (s.lo e) ≤ c₁ ∧ c₁ ≤ s.q (s.lo e) + 1) ∧
      (s.p (s.lo e) ≤ c₂ ∧ c₂ ≤ s.q (s.lo e) + 1) ∧ s.Flat M c₁ e ∧ s.Full M c₂ e := by
    have := s.lo_mem e
    rcases (Finset.mem_filter.mp he).2 with h | h
    · exact ⟨_, _, by omega, by omega, h.1, h.2⟩
    · exact ⟨_, _, by omega, by omega, h.2, h.1⟩
  generalize hu : s.lo e = u at *
  have low₀ : s.cut M (s.p u) (s.y u) = 0 := by
    rw [← S.cut_vertex k₁.1 k₁.2]
    exact k₃ _ (by rw [hu]) (by rw [← hu]; exact (s.lt e).le)
  obtain ⟨z₁, z₂⟩ := S.pinch low₀
  have pos₂ : 0 < s.cut M c₂ (s.y u + 1) :=
    k₄ _ (by rw [hu]; omega) (by rw [← hu]; exact gap (s.lt e))
  obtain ⟨a, a₁, a₂, a₃, a₄⟩ := first_true (P := fun t => 0 < s.cut M t (s.y u + 1)) k₂.1
    (by simp [z₁]) pos₂
  obtain ⟨b, b₁, b₂, b₃, b₄⟩ := last_true (P := fun t => 0 < s.cut M t (s.y u + 1)) k₂.2 pos₂
    (by simp [z₂])
  have mid (t : ℤ) (h₁ : a < t) (h₂ : t ≤ b) : 0 < s.cut M t (s.y u + 1) := by
    rcases le_total t c₂ with h | h
    · exact a₃ t h₁ h
    · exact b₃ t h h₂
  obtain ⟨e₁, x₁, i₁, f₁, g₁⟩ := rise a₄ (mid (a + 1) (by omega) (by omega))
  obtain ⟨e₂, x₂, i₂, f₂, g₂⟩ := fall (mid b (by omega) le_rfl) b₄
  have start {e' : E} (h : s.y (s.lo e') < s.y u + 1 ∧ s.y u + 1 < s.y (s.hi e'))
      (h₁ : s.p u ≤ s.x e') (h₂ : s.x e' ≤ s.q u) : s.lo e' = u := by
    by_contra hn
    have hy : s.y (s.lo e') ≠ s.y u := fun h => hn (s.y_inj h)
    have := s.avoid u e' (by omega) (by omega)
    omega
  have l₁ := start i₁ (by omega) (by omega)
  have l₂ := start i₂ (by omega) (by omega)
  have tops : s.y (s.hi e₁) ≠ s.y (s.hi e₂) := fun h => by
    obtain rfl := s.simple e₁ e₂ (l₁.trans l₂.symm) (s.y_inj h)
    omega
  have clash {e₃ : E} {c₃ : ℤ} (hm : Mixed e₃) (h₁ : a < c₃) (h₂ : c₃ ≤ b)
      (hf : s.Flat M c₃ e₃) (hh : s.y u + 1 < s.y (s.hi e₃)) : False := by
    have hle := hmax e₃ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    exact (mid c₃ h₁ h₂).ne' (hf _ (by omega) hh.le)
  rcases tops.lt_or_gt with hlt | hlt
  · have hw := s.hi_mem e₁
    have huw := s.lt e₁
    rw [l₁] at huw
    have hav := s.avoid (s.hi e₁) e₂ (by rw [l₂]; exact huw) hlt
    have z : s.cut M (s.p (s.hi e₁)) (s.y (s.hi e₁)) = 0 := by
      rw [← S.cut_vertex (c := a) (by omega) (by omega)]
      exact f₁ _ (s.lt e₁).le le_rfl
    have g := f₂ (s.y (s.hi e₁) + 1) (by rw [l₂]; omega) (gap hlt)
    obtain ⟨t, t₁, t₂, t₃, t₄⟩ :=
      first_true (P := fun t => 0 < s.cut M t (s.y (s.hi e₁) + 1)) (a := s.q (s.hi e₁) + 1)
        (by omega) (by simp [(S.pinch z).2]) g
    obtain ⟨e₃, x₃, i₃, f₃, g₃⟩ := rise t₄ (t₃ (t + 1) (by omega) (by omega))
    exact clash (Or.inl (by rw [x₃]; exact ⟨f₃, g₃⟩)) (by omega) t₂.le f₃ (by omega)
  · have hw := s.hi_mem e₂
    have huw := s.lt e₂
    rw [l₂] at huw
    have hav := s.avoid (s.hi e₂) e₁ (by rw [l₁]; exact huw) hlt
    have z : s.cut M (s.p (s.hi e₂)) (s.y (s.hi e₂)) = 0 := by
      rw [← S.cut_vertex (c := b + 1) (by omega) (by omega)]
      exact g₂ _ (s.lt e₂).le le_rfl
    have g := g₁ (s.y (s.hi e₂) + 1) (by rw [l₁]; omega) (gap hlt)
    obtain ⟨t, t₁, t₂, t₃, t₄⟩ :=
      last_true (P := fun t => 0 < s.cut M t (s.y (s.hi e₂) + 1)) (b := s.p (s.hi e₂))
        (by omega) g (by simp [(S.pinch z).1])
    obtain ⟨e₃, x₃, i₃, f₃, g₃⟩ := fall (t₃ t t₁ le_rfl) t₄
    exact clash (Or.inr (by rw [x₃]; exact ⟨f₃, g₃⟩)) (by omega) (by omega) g₃ (by omega)

end Sweep

/-! ### Solving the linear system of a sweep -/

-- Gordan's alternative: separate the origin from the convex hull of the coefficient vectors.
private theorem gordan_alternative {ι V : Type*} [Fintype ι] [Finite V]
    (ℓ : ι → (V → ℝ) →ₗ[ℝ] ℝ) : (∃ X, ∀ i, 0 < ℓ i X) ∨
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ X, ∑ i, w i * ℓ i X = 0 := by
  classical
  have := Fintype.ofFinite V
  let a (i : ι) (v : V) : ℝ := ℓ i fun j => if v = j then 1 else 0
  have expand (i : ι) (X : V → ℝ) : ℓ i X = ∑ v, X v * a i v := (ℓ i).pi_apply_eq_sum_univ X
  by_cases h₀ : (0 : V → ℝ) ∈ convexHull ℝ (Set.range a)
  · rw [convexHull_range_eq_exists_affineCombination] at h₀
    obtain ⟨t, w, hw, hsum, hz⟩ := h₀
    rw [t.affineCombination_eq_linear_combination _ _ hsum] at hz
    refine Or.inr ⟨fun i => if i ∈ t then w i else 0, fun i => ?_, by simpa using hsum,
      fun X => ?_⟩
    · dsimp only
      split_ifs with hi
      exacts [hw i hi, le_rfl]
    · have hv (v : V) : ∑ i ∈ t, w i * a i v = 0 := by simpa using congrFun hz v
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, expand, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [← mul_zero (X v), ← hv v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨f, u, hf₀, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Set.finite_range a).isClosed_convexHull ℝ) h₀
    refine Or.inl ⟨fun v => f fun j => if v = j then 1 else 0, fun i => ?_⟩
    have h₁ : u < f (a i) := hf _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h₂ : f (a i) = ∑ v, a i v * f fun j => if v = j then 1 else 0 :=
      f.toLinearMap.pi_apply_eq_sum_univ (a i)
    rw [map_zero] at hf₀
    rw [expand]
    simp_rw [mul_comm _ (a i _), ← h₂]
    exact hf₀.trans h₁

namespace Sweep

variable {V E : Type*}

-- The height of `e` times the horizontal distance from `e` to `v`, for abscissae in `V → ℝ`.
private def lever (s : Sweep V E) (v : V) (e : E) : (V → ℝ) →ₗ[ℝ] ℝ :=
  ((s.y (s.hi e) : ℝ) - s.y (s.lo e)) • LinearMap.proj v -
    ((s.y (s.hi e) : ℝ) - s.y v) • LinearMap.proj (s.lo e) -
    ((s.y v : ℝ) - s.y (s.lo e)) • LinearMap.proj (s.hi e)

private theorem lever_apply (s : Sweep V E) (v : V) (e : E) (X : V → ℝ) :
    s.lever v e X = ((s.y (s.hi e) : ℝ) - s.y (s.lo e)) * X v -
      ((s.y (s.hi e) : ℝ) - s.y v) * X (s.lo e) - ((s.y v : ℝ) - s.y (s.lo e)) * X (s.hi e) := by
  simp [lever]

-- The abscissae of a straight-line drawing with the prescribed heights and sides.
private theorem stretch [Finite V] [Finite E] (s : Sweep V E) :
    ∃ X : V → ℝ, ∀ v e, s.y (s.lo e) < s.y v → s.y v < s.y (s.hi e) →
      (s.x e < s.p v → 0 < s.lever v e X) ∧ (s.q v < s.x e → s.lever v e X < 0) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  let ι := {z : V × E // s.y (s.lo z.2) < s.y z.1 ∧ s.y z.1 < s.y (s.hi z.2)}
  let ℓ (z : ι) : (V → ℝ) →ₗ[ℝ] ℝ :=
    (if s.x z.1.2 < s.p z.1.1 then (1 : ℝ) else -1) • s.lever z.1.1 z.1.2
  rcases gordan_alternative ℓ with ⟨X, hX⟩ | ⟨w, hw, hsum, hzero⟩
  · refine ⟨X, fun v e h₁ h₂ => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simpa [ℓ, h] using hX ⟨(v, e), h₁, h₂⟩
    · have := s.le v
      simpa [ℓ, show ¬ s.x e < s.p v by omega] using hX ⟨(v, e), h₁, h₂⟩
  exfalso
  let ramp (h : ℤ) (v : V) : ℝ := ((max (h - s.y v) 0 : ℤ) : ℝ)
  let spike (h : ℤ) (v : V) : ℝ := if s.y v = h then 1 else 0
  let part (c : ℤ) : (V → ℝ) →ₗ[ℝ] ℝ := ∑ z : ι with s.x z.1.2 < c, w z • ℓ z
  let M (e : E) (h : ℤ) : ℝ := -∑ z : ι with z.1.2 = e, w z * ℓ z (ramp h)
  let size (z : ι) : ℝ := (s.y (s.hi z.1.2) : ℝ) - s.y (s.lo z.1.2)
  have size_pos (z : ι) : 0 < size z := by
    have := s.lt z.1.2
    exact sub_pos.mpr (by exact_mod_cast this)
  have cut_eq (c h : ℤ) : s.cut M c h = -part c (ramp h) := by
    simp only [Sweep.cut, M, part, Finset.sum_neg_distrib, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm' (t' := Finset.univ.filter fun z : ι => s.x z.1.2 < c)
      (s' := fun z => {z.1.2}) (by
        intro e z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h₁, rfl⟩
          exact ⟨rfl, h₁⟩
        · rintro ⟨rfl, h₁⟩
          exact ⟨h₁, rfl⟩)]
    simp
  have bend (h : ℤ) : ramp (h + 1) + ramp (h - 1) = (2 : ℝ) • ramp h + spike h := by
    funext v
    simp only [ramp, spike, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : max (h + 1 - s.y v) 0 + max (h - 1 - s.y v) 0 =
        2 * max (h - s.y v) 0 + if s.y v = h then 1 else 0 := by
      split_ifs <;> omega
    exact_mod_cast this
  have curve (c h : ℤ) :
      part c (ramp (h + 1)) + part c (ramp (h - 1)) = 2 * part c (ramp h) + part c (spike h) := by
    rw [← map_add, bend, map_add, map_smul, smul_eq_mul]
  have weight (v : V) (z : ι) (h₁ : s.lo z.1.2 ≠ v) (h₂ : s.hi z.1.2 ≠ v) :
      s.lever z.1.1 z.1.2 (spike (s.y v)) = if z.1.1 = v then size z else 0 := by
    simp [lever_apply, spike, s.y_inj.eq_iff, h₁, h₂, size]
  have left (v : V) (c : ℤ) (hc : c ≤ s.p v) : part c (spike (s.y v)) =
      ∑ z : ι with s.x z.1.2 < c, if z.1.1 = v then w z * size z else 0 := by
    simp only [part, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz := (Finset.mem_filter.mp hz).2
    have h₁ := s.lo_mem z.1.2
    have h₂ := s.hi_mem z.1.2
    have e : ℓ z (spike (s.y v)) = if z.1.1 = v then size z else 0 := by
      simp only [ℓ, LinearMap.smul_apply, smul_eq_mul]
      rw [weight v z (by rintro rfl; omega) (by rintro rfl; omega)]
      split_ifs with h₃ h₄ h₄
      · simp
      · simp
      · subst h₄; omega
      · simp
    rw [e, mul_ite, mul_zero]
  have right (v : V) (c : ℤ) (hc : s.q v < c) : part c (spike (s.y v)) =
      ∑ z : ι with ¬ s.x z.1.2 < c, if z.1.1 = v then w z * size z else 0 := by
    have total := hzero (spike (s.y v))
    rw [← Finset.sum_filter_add_sum_filter_not _ fun z : ι => s.x z.1.2 < c] at total
    simp only [part, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [eq_neg_of_add_eq_zero_left total, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz := (Finset.mem_filter.mp hz).2
    have h₁ := s.lo_mem z.1.2
    have h₂ := s.hi_mem z.1.2
    have hle := s.le v
    have e : ℓ z (spike (s.y v)) = if z.1.1 = v then -size z else 0 := by
      simp only [ℓ, LinearMap.smul_apply, smul_eq_mul]
      rw [weight v z (by rintro rfl; omega) (by rintro rfl; omega)]
      split_ifs with h₃ h₄ h₄
      · subst h₄; omega
      · simp
      · simp
      · simp
    rw [e]
    split_ifs <;> simp
  have term (v : V) (z : ι) : 0 ≤ if z.1.1 = v then w z * size z else 0 := by
    split_ifs
    · exact mul_nonneg (hw z) (size_pos z).le
    · exact le_rfl
  have S : s.Stress M := by
    refine ⟨fun e h hh => ?_, fun e h hh => ?_, fun c h hfree => ?_⟩
    · refine neg_eq_zero.mpr (Finset.sum_eq_zero fun z hz => ?_)
      obtain rfl := (Finset.mem_filter.mp hz).2
      have h₁ := z.2.1
      have h₂ := z.2.2
      have h₃ : s.lever z.1.1 z.1.2 (ramp h) = 0 := by
        simp only [lever_apply, ramp, max_eq_right (show h - s.y z.1.1 ≤ 0 by omega),
          max_eq_right (show h - s.y (s.lo z.1.2) ≤ 0 by omega),
          max_eq_right (show h - s.y (s.hi z.1.2) ≤ 0 by omega), Int.cast_zero, mul_zero,
          sub_zero]
      simp only [ℓ, LinearMap.smul_apply, h₃, smul_zero, mul_zero]
    · refine neg_eq_zero.mpr (Finset.sum_eq_zero fun z hz => ?_)
      obtain rfl := (Finset.mem_filter.mp hz).2
      have h₁ := z.2.1
      have h₂ := z.2.2
      have h₃ : s.lever z.1.1 z.1.2 (ramp h) = 0 := by
        simp only [lever_apply, ramp, max_eq_left (show 0 ≤ h - s.y z.1.1 by omega),
          max_eq_left (show 0 ≤ h - s.y (s.lo z.1.2) by omega),
          max_eq_left (show 0 ≤ h - s.y (s.hi z.1.2) by omega), Int.cast_sub]
        ring
      simp only [ℓ, LinearMap.smul_apply, h₃, smul_zero, mul_zero]
    · have h₁ := curve c h
      have h₂ : 0 ≤ part c (spike h) := by
        by_cases hv : ∃ v, s.y v = h
        · obtain ⟨v, rfl⟩ := hv
          rcases hfree v rfl with hc | hc
          · rw [left v c hc]
            exact Finset.sum_nonneg fun z _ => term v z
          · rw [right v c hc]
            exact Finset.sum_nonneg fun z _ => term v z
        · have : spike h = 0 := funext fun v => ite_eq_right fun hy => hv ⟨v, hy⟩
          rw [this, map_zero]
      simp only [cut_eq]
      linarith
  have flat (c h : ℤ) : part c (spike h) = 0 := by
    have e (h : ℤ) : part c (ramp h) = 0 := by
      rw [← neg_eq_zero, ← cut_eq]
      exact S.cut_eq_zero c h
    simpa [e] using (curve c h).symm
  have none (z : ι) : w z = 0 := by
    have fin {A : Finset ι} (hz : z ∈ A)
        (h : ∑ y ∈ A, (if y.1.1 = z.1.1 then w y * size y else 0) = 0) : w z = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => term z.1.1 y).mp h z hz
      rw [ite_eq_left rfl] at this
      exact (mul_eq_zero.mp this).resolve_right (size_pos z).ne'
    rcases s.avoid z.1.1 z.1.2 z.2.1 z.2.2 with h | h
    · exact fin (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
        ((left z.1.1 _ le_rfl).symm.trans (flat _ _))
    · exact fin (Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩)
        ((right z.1.1 (s.q z.1.1 + 1) (by omega)).symm.trans (flat _ _))
  simp [none] at hsum

end Sweep

/-! ### Segments as functions of the height -/

section Lines

variable {V : Type*} {X Y : V → ℝ} {a b : V}

variable (X Y a b) in
-- The abscissa at height `h` on the line through the points of `a` and `b`.
private noncomputable def line (h : ℝ) : ℝ :=
  X a + (h - Y a) * ((X b - X a) / (Y b - Y a))

private theorem line_left : line X Y a b (Y a) = X a := by simp [line]

private theorem line_right (hab : Y a < Y b) : line X Y a b (Y b) = X b := by
  rw [line, mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  ring

private theorem line_mix (l h u : ℝ) : (u - l) * line X Y a b h =
    (u - h) * line X Y a b l + (h - l) * line X Y a b u := by
  unfold line
  ring

private theorem line_of_mem (hab : Y a < Y b) {P : ℝ × ℝ}
    (hP : P ∈ SimpleGraph.Segment (X a, Y a) (X b, Y b)) :
    Y a ≤ P.2 ∧ P.2 ≤ Y b ∧ P.1 = line X Y a b P.2 := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hP
  dsimp only at hx hy
  have hd := sub_pos.mpr hab
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [line, hy, hx, add_sub_cancel_left, mul_assoc, mul_div_cancel₀ _ hd.ne']

private theorem exists_mix (hab : Y a < Y b) {h : ℝ} (h₁ : Y a ≤ h) (h₂ : h ≤ Y b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ line X Y a b h = X a + t * (X b - X a) ∧
      h = Y a + t * (Y b - Y a) := by
  have hd := sub_pos.mpr hab
  refine ⟨(h - Y a) / (Y b - Y a), div_nonneg (sub_nonneg.mpr h₁) hd.le,
    (div_le_one hd).mpr (by linarith), by unfold line; ring, ?_⟩
  rw [div_mul_cancel₀ _ hd.ne']
  ring

private theorem continuous_line : Continuous (line X Y a b) := by
  unfold line
  fun_prop

private theorem segment_comm (P Q : ℝ × ℝ) :
    SimpleGraph.Segment P Q = SimpleGraph.Segment Q P := by
  have h (P Q : ℝ × ℝ) : SimpleGraph.Segment P Q ⊆ SimpleGraph.Segment Q P := by
    rintro _ ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact (h P Q).antisymm (h Q P)

end Lines

/-! ### Ranks give a straight-line drawing -/

section Planarity

variable {V : Type*} {G : SimpleGraph V}

-- Every edge has one rank. An edge `c d` passing the height of `v` has all edges at `v` on the
-- same side.
private def Ranked (G : SimpleGraph V) (y : V → ℕ) (x : V → V → ℕ) : Prop :=
  (∀ a b, G.Adj a b → x a b = x b a) ∧
    ∀ v a b c d, G.Adj v a → G.Adj v b → G.Adj c d → y c < y v → y v < y d →
      x v a ≤ x c d → x v b < x c d

private theorem isPlanar_of_ranked [Finite V] {y : V → ℕ} {x : V → V → ℕ}
    (hy : Function.Injective y) (h : Ranked G y x) : G.IsPlanar := by
  classical
  let E := {e : V × V // G.Adj e.1 e.2 ∧ y e.1 < y e.2}
  have range (v : V) : ∃ p q : ℤ, p ≤ q ∧ (∀ a, G.Adj v a → p ≤ x v a + 1 ∧ (x v a : ℤ) + 1 ≤ q) ∧
      ∀ c d, G.Adj c d → y c < y v → y v < y d → (x c d : ℤ) + 1 < p ∨ q < (x c d : ℤ) + 1 := by
    by_cases hv : ∃ a, G.Adj v a
    · obtain ⟨l, hl, hmin⟩ := Set.exists_min_image {a | G.Adj v a} (x v) (Set.toFinite _) hv
      obtain ⟨r, hr, hmax⟩ := Set.exists_max_image {a | G.Adj v a} (x v) (Set.toFinite _) hv
      refine ⟨x v l + 1, x v r + 1, ?_, fun a ha => ?_, fun c d hcd h₁ h₂ => ?_⟩
      · have := hmin r hr
        omega
      · have := hmin a ha
        have := hmax a ha
        omega
      · have := h.2 v l r c d hl hr hcd h₁ h₂
        omega
    · exact ⟨0, 0, le_rfl, fun a ha => (hv ⟨a, ha⟩).elim, fun c d _ _ _ => by omega⟩
  choose p q hpq hin hout using range
  let s : Sweep V E :=
    { lo := fun e => e.1.1
      hi := fun e => e.1.2
      y := fun v => 2 * y v
      x := fun e => x e.1.1 e.1.2 + 1
      p := p
      q := q
      y_inj := fun a b hab => hy (by simpa using hab)
      even := fun v => even_two_mul _
      lt := fun e => by have := e.2.2; omega
      simple := fun e f h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂)
      le := hpq
      lo_mem := fun e => hin _ _ e.2.1
      hi_mem := fun e => by
        rw [h.1 _ _ e.2.1]
        exact hin _ _ e.2.1.symm
      avoid := fun v e h₁ h₂ => hout v _ _ e.2.1 (by omega) (by omega) }
  obtain ⟨X, hX⟩ := s.stretch
  let Y (v : V) : ℝ := ((s.y v : ℤ) : ℝ)
  have Y_inj : Function.Injective Y := fun a b hab => s.y_inj (Int.cast_injective hab)
  have up (e : E) : Y e.1.1 < Y e.1.2 := Int.cast_lt.mpr (s.lt e)
  let F (v : V) : ℝ × ℝ := (X v, Y v)
  let L (e : E) : ℝ → ℝ := line X Y e.1.1 e.1.2
  have side (v : V) (e : E) (h₁ : Y e.1.1 < Y v) (h₂ : Y v < Y e.1.2) :
      (s.x e < p v → L e (Y v) < X v) ∧ (q v < s.x e → X v < L e (Y v)) := by
    have hl : s.lever v e X = (Y e.1.2 - Y e.1.1) * (X v - L e (Y v)) := by
      have hd := (sub_pos.mpr (up e)).ne'
      rw [Sweep.lever_apply]
      change (Y e.1.2 - Y e.1.1) * X v - (Y e.1.2 - Y v) * X e.1.1 -
        (Y v - Y e.1.1) * X e.1.2 = _
      simp only [L, line]
      field_simp
      ring
    have hd := sub_pos.mpr (up e)
    obtain ⟨h₃, h₄⟩ := hX v e (Int.cast_lt.mp h₁) (Int.cast_lt.mp h₂)
    rw [hl] at h₃ h₄
    exact ⟨fun hx => sub_pos.mp (pos_of_mul_pos_right (h₃ hx) hd.le),
      fun hx => sub_neg.mp (neg_of_mul_neg_right (h₄ hx) hd.le)⟩
  -- The edge `e` has the smaller rank, so it lies to the left of `f`.
  have meet (e f : E) (hef : e ≠ f) (hx : s.x e ≤ s.x f) {P : ℝ × ℝ}
      (he : P ∈ SimpleGraph.Segment (F e.1.1) (F e.1.2))
      (hf : P ∈ SimpleGraph.Segment (F f.1.1) (F f.1.2)) :
      (P = F e.1.1 ∨ P = F e.1.2) ∧ (P = F f.1.1 ∨ P = F f.1.2) := by
    obtain ⟨e₁, e₂, e₃⟩ := line_of_mem (up e) he
    obtain ⟨f₁, f₂, f₃⟩ := line_of_mem (up f) hf
    have ue := up e
    have uf := up f
    let g (h : ℝ) : ℝ := L f h - L e h
    have gP : g P.2 = 0 := sub_eq_zero.mpr (f₃.symm.trans e₃)
    have ea : L e (Y e.1.1) = X e.1.1 := line_left
    have eb : L e (Y e.1.2) = X e.1.2 := line_right ue
    have fa : L f (Y f.1.1) = X f.1.1 := line_left
    have fb : L f (Y f.1.2) = X f.1.2 := line_right uf
    have pe {v : V} (hL : L e (Y v) = X v) (hh : P.2 = Y v) : P = F v :=
      Prod.ext (by rw [e₃, hh]; exact hL) hh
    have pf {v : V} (hL : L f (Y v) = X v) (hh : P.2 = Y v) : P = F v :=
      Prod.ext (by rw [f₃, hh]; exact hL) hh
    have ge (v : V) (hv : p v ≤ s.x e ∧ s.x e ≤ q v) (hL : L e (Y v) = X v)
        (h₁ : Y f.1.1 < Y v) (h₂ : Y v < Y f.1.2) : 0 < g (Y v) := by
      have := s.avoid v f (Int.cast_lt.mp h₁) (Int.cast_lt.mp h₂)
      have := (side v f h₁ h₂).2 (this.resolve_left (by change ¬ s.x f < p v; omega))
      exact sub_pos.mpr (by rwa [hL])
    have gf (v : V) (hv : p v ≤ s.x f ∧ s.x f ≤ q v) (hL : L f (Y v) = X v)
        (h₁ : Y e.1.1 < Y v) (h₂ : Y v < Y e.1.2) : 0 < g (Y v) := by
      have := s.avoid v e (Int.cast_lt.mp h₁) (Int.cast_lt.mp h₂)
      have := (side v e h₁ h₂).1 (this.resolve_right (by change ¬ q v < s.x e; omega))
      exact sub_pos.mpr (by rwa [hL])
    have gA := ge _ (s.lo_mem e) ea
    have gB := ge _ (s.hi_mem e) eb
    have gC := gf _ (s.lo_mem f) fa
    have gD := gf _ (s.hi_mem f) fb
    have bad (l u : ℝ) (h₁ : l ≤ P.2) (h₂ : P.2 ≤ u) (hl : 0 ≤ g l) (hu : 0 ≤ g u)
        (hp : 0 < g l ∧ P.2 < u ∨ 0 < g u ∧ l < P.2) : False := by
      have hm : (u - P.2) * g l + (P.2 - l) * g u = 0 := by
        rw [← mul_zero (u - l), ← gP]
        have hm₁ := line_mix (X := X) (Y := Y) (a := f.1.1) (b := f.1.2) l P.2 u
        have hm₂ := line_mix (X := X) (Y := Y) (a := e.1.1) (b := e.1.2) l P.2 u
        change (u - P.2) * (line _ _ _ _ l - line _ _ _ _ l) +
          (P.2 - l) * (line _ _ _ _ u - line _ _ _ _ u) =
            (u - l) * (line _ _ _ _ P.2 - line _ _ _ _ P.2)
        linarith
      have h₃ := mul_nonneg (sub_nonneg.mpr h₂) hl
      have h₄ := mul_nonneg (sub_nonneg.mpr h₁) hu
      rcases hp with ⟨hp, hh⟩ | ⟨hp, hh⟩
      · linarith [mul_pos (sub_pos.mpr hh) hp]
      · linarith [mul_pos (sub_pos.mpr hh) hp]
    -- `l` is the larger of the two lower ends.
    have finish (l : ℝ) (hl : l = Y e.1.1 ∨ l = Y f.1.1) (h₁ : l ≤ P.2) (he' : Y e.1.1 ≤ l)
        (hf' : Y f.1.1 ≤ l) (h₂ : l < Y e.1.2) (h₃ : l < Y f.1.2) (hg : 0 ≤ g l)
        (hp : 0 < g l ∨ l < P.2 ∧ Y e.1.2 ≠ Y f.1.2) :
        (P = F e.1.1 ∨ P = F e.1.2) ∧ (P = F f.1.1 ∨ P = F f.1.2) := by
      rcases lt_trichotomy (Y e.1.2) (Y f.1.2) with hb | hb | hb
      · have hg' := gB (hf'.trans_lt h₂) hb
        rcases e₂.lt_or_eq with hh | hh
        · exact (bad l _ h₁ e₂ hg hg'.le (hp.imp (⟨·, hh⟩) (⟨hg', ·.1⟩))).elim
        · rw [hh, eq_comm] at gP
          exact (hg'.ne gP).elim
      · rcases e₂.lt_or_eq with hh | hh
        · have hz : g (Y e.1.2) = 0 := by
            change L f _ - L e _ = 0
            rw [eb, hb, fb, Y_inj hb, sub_self]
          exact (bad l _ h₁ e₂ hg hz.ge
            (.inl ⟨hp.resolve_right fun h => h.2 hb, hh⟩)).elim
        · exact ⟨.inr (pe eb hh), .inr (pf fb (hh.trans hb))⟩
      · have hg' := gD (he'.trans_lt h₃) hb
        rcases f₂.lt_or_eq with hh | hh
        · exact (bad l _ h₁ f₂ hg hg'.le (hp.imp (⟨·, hh⟩) (⟨hg', ·.1⟩))).elim
        · rw [hh, eq_comm] at gP
          exact (hg'.ne gP).elim
    rcases lt_trichotomy (Y e.1.1) (Y f.1.1) with ha | ha | ha
    · rcases (f₁.trans e₂).lt_or_eq with hh | hh
      · have hg := gC ha hh
        exact finish _ (.inr rfl) f₁ ha.le le_rfl hh uf hg.le (.inl hg)
      · exact ⟨.inr (pe eb (e₂.antisymm (hh ▸ f₁))), .inl (pf fa ((e₂.trans hh.ge).antisymm f₁))⟩
    · rcases e₁.lt_or_eq with hh | hh
      · have hg : g (Y e.1.1) = 0 := by
          change L f _ - L e _ = 0
          rw [ea, ha, fa, Y_inj ha, sub_self]
        refine finish _ (.inl rfl) e₁ le_rfl ha.ge ue (ha ▸ uf) hg.ge (.inr ⟨hh, fun hb => hef ?_⟩)
        exact Subtype.ext (Prod.ext (Y_inj ha) (Y_inj hb))
      · exact ⟨.inl (pe ea hh.symm), .inl (pf fa (hh.symm.trans ha))⟩
    · rcases (e₁.trans f₂).lt_or_eq with hh | hh
      · have hg := gA ha hh
        exact finish _ (.inl rfl) e₁ le_rfl ha.le ue hh hg.le (.inl hg)
      · exact ⟨.inl (pe ea ((f₂.trans hh.ge).antisymm e₁)), .inr (pf fb (f₂.antisymm (hh ▸ e₁)))⟩
  have orient {v w : V} (hvw : G.Adj v w) : ∃ e : E, ({v, w} : Set V) = {e.1.1, e.1.2} ∧
      ({F v, F w} : Set (ℝ × ℝ)) = {F e.1.1, F e.1.2} ∧
      SimpleGraph.Segment (F v) (F w) = SimpleGraph.Segment (F e.1.1) (F e.1.2) := by
    rcases lt_or_gt_of_ne (fun h => hvw.ne (hy h)) with hlt | hlt
    · exact ⟨⟨(v, w), hvw, hlt⟩, rfl, rfl, rfl⟩
    · exact ⟨⟨(w, v), hvw.symm, hlt⟩, Set.pair_comm _ _, Set.pair_comm _ _, segment_comm _ _⟩
  have F_inj : Function.Injective F := fun a b hab => Y_inj (congrArg Prod.snd hab)
  refine Or.inr ⟨F, F_inj, fun v w hvw h => hvw.ne (F_inj h), ?_⟩
  intro v w a b hvw hab hne P ⟨h₁, h₂⟩
  obtain ⟨e, e₁, e₂, e₃⟩ := orient hvw
  obtain ⟨f, f₁, f₂, f₃⟩ := orient hab
  rw [e₁, f₁] at hne
  rw [e₃] at h₁
  rw [f₃] at h₂
  rw [e₂, f₂]
  have hef : e ≠ f := fun h => hne (by rw [h])
  rcases le_total (s.x e) (s.x f) with hx | hx
  · exact meet e f hef hx h₁ h₂
  · exact (meet f e hef.symm hx h₂ h₁).symm

/-! ### A straight-line drawing gives ranks -/

private theorem exists_nat_rank {α : Type*} [Fintype α] (r : α → ℝ) :
    ∃ n : α → ℕ, (∀ a b, n a < n b ↔ r a < r b) ∧ ∀ a, n a < Fintype.card α := by
  classical
  let S (a : α) := Finset.univ.filter fun b => r b < r a
  have mem {a b : α} : b ∈ S a ↔ r b < r a := by simp [S]
  refine ⟨fun a => (S a).card, fun a b => ⟨fun h => ?_, fun h => ?_⟩, fun a => ?_⟩
  · by_contra hn
    exact h.not_ge (Finset.card_le_card fun c hc =>
      mem.mpr ((mem.mp hc).trans_le (not_lt.mp hn)))
  · refine Finset.card_lt_card ⟨fun c hc => mem.mpr ((mem.mp hc).trans h), fun hs => ?_⟩
    exact lt_irrefl _ (mem.mp (hs (mem.mpr h)))
  · exact Finset.card_lt_univ_of_notMem (x := a) fun h => lt_irrefl _ (mem.mp h)

-- Peel off the element of least key, and insert it between its two neighbourhoods.
private theorem exists_extension {α : Type*} (R : α → α → Prop) (irrefl : ∀ a, ¬ R a a)
    (key : α → ℝ)
    (trans : ∀ m a b, key m ≤ key a → key m ≤ key b → R a m → R m b → R a b) (s : Finset α) :
    ∃ r : α → ℝ, ∀ a ∈ s, ∀ b ∈ s, R a b → r a < r b := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨m, hm, hmin⟩ := s.exists_min_image key hs
    obtain ⟨r, hr⟩ := ih _ (Finset.erase_ssubset hm)
    obtain ⟨k, hk₁, hk₂⟩ := Order.exists_between_finsets
      (((s.erase m).filter (R · m)).image r) (((s.erase m).filter (R m ·)).image r) (by
        simp only [Finset.mem_image, Finset.mem_filter]
        rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ _ ⟨b, ⟨hb, hb'⟩, rfl⟩
        exact hr a ha b hb (trans m a b (hmin a (Finset.mem_of_mem_erase ha))
          (hmin b (Finset.mem_of_mem_erase hb)) ha' hb'))
    refine ⟨Function.update r m k, fun a ha b hb hab => ?_⟩
    by_cases h₁ : a = m
    · subst h₁
      have h₂ : b ≠ a := by rintro rfl; exact irrefl b hab
      rw [Function.update_self, Function.update_of_ne h₂]
      exact hk₂ _ (Finset.mem_image_of_mem r
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h₂, hb⟩, hab⟩))
    rw [Function.update_of_ne h₁]
    by_cases h₂ : b = m
    · subst h₂
      rw [Function.update_self]
      exact hk₁ _ (Finset.mem_image_of_mem r
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h₁, ha⟩, hab⟩))
    · rw [Function.update_of_ne h₂]
      exact hr a (Finset.mem_erase.mpr ⟨h₁, ha⟩) b (Finset.mem_erase.mpr ⟨h₂, hb⟩) hab

-- All but finitely many shears give distinct heights to distinct points.
private theorem exists_shear [Finite V] {f : V → ℝ × ℝ} (hf : Function.Injective f) :
    ∃ ε : ℝ, Function.Injective fun v => (f v).2 + ε * (f v).1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun z : V × V =>
    -((f z.1).2 - (f z.2).2) / ((f z.1).1 - (f z.2).1))
  refine ⟨ε, fun v w h => ?_⟩
  dsimp only at h
  by_cases hd : (f v).1 - (f w).1 = 0
  · have h₁ := sub_eq_zero.mp hd
    rw [h₁] at h
    exact hf (Prod.ext h₁ (add_right_cancel h))
  · refine (hε (Finset.mem_image.mpr ⟨(v, w), Finset.mem_univ _, ?_⟩)).elim
    rw [div_eq_iff hd]
    linarith

private theorem ranked_of_isPlanar [Fintype V] (hG : G.IsPlanar) :
    ∃ (y : V → ℕ) (x : V → V → ℕ), Function.Injective y ∧ Ranked G y x ∧
      (∀ v, y v < Fintype.card V) ∧ ∀ a b, x a b < Fintype.card (V × V) := by
  classical
  rcases hG with hV | ⟨f, hf, -, hcross⟩
  · have := not_nonempty_iff.mp hV
    exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim,
      isEmptyElim⟩
  obtain ⟨ε, Y_inj⟩ := exists_shear hf
  let X (v : V) : ℝ := (f v).1
  let Y (v : V) : ℝ := (f v).2 + ε * (f v).1
  change Function.Injective Y at Y_inj
  let Up (e : V × V) : Prop := G.Adj e.1 e.2 ∧ Y e.1 < Y e.2
  let L (e : V × V) : ℝ → ℝ := line X Y e.1 e.2
  -- Undoing the shear, a common point of two edges is an endpoint of both.
  have apart {e e' : V × V} (he : Up e) (he' : Up e') (hne : e ≠ e') {h : ℝ}
      (h₁ : h ∈ Set.Icc (Y e.1) (Y e.2)) (h₂ : h ∈ Set.Icc (Y e'.1) (Y e'.2))
      (hL : L e h = L e' h) : (h = Y e.1 ∨ h = Y e.2) ∧ (h = Y e'.1 ∨ h = Y e'.2) := by
    have on {e : V × V} (he : Up e) (h₁ : h ∈ Set.Icc (Y e.1) (Y e.2)) :
        (L e h, h - ε * L e h) ∈ SimpleGraph.Segment (f e.1) (f e.2) := by
      obtain ⟨t, t₀, t₁, hx, hy⟩ := exists_mix (X := X) he.2 h₁.1 h₁.2
      refine ⟨t, t₀, t₁, hx, ?_⟩
      change h - ε * line X Y e.1 e.2 h = _
      rw [hx]
      nth_rw 1 [hy]
      simp only [X, Y]
      ring
    have back {v : V} (hv : (L e h, h - ε * L e h) = f v) : h = Y v := by
      change h = (f v).2 + ε * (f v).1
      rw [← hv]
      ring
    have hset : ({e.1, e.2} : Set V) ≠ {e'.1, e'.2} := by
      intro hs
      rcases Set.pair_eq_pair_iff.mp hs with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · exact hne (Prod.ext h₃ h₄)
      · have h₅ := he.2
        rw [h₃, h₄] at h₅
        exact h₅.not_gt he'.2
    obtain ⟨h₃, h₄⟩ := hcross he.1 he'.1 hset ⟨on he h₁, by rw [hL]; exact on he' h₂⟩
    exact ⟨h₃.imp back back, h₄.imp back back⟩
  -- Hence two edges keep their order while they share heights.
  have keep {e e' : V × V} (he : Up e) (he' : Up e') (hne : e ≠ e') {h k : ℝ}
      (h₁ : h ∈ Set.Icc (Y e.1) (Y e.2)) (h₂ : k ∈ Set.Icc (Y e.1) (Y e.2))
      (h₃ : h ∈ Set.Ioo (Y e'.1) (Y e'.2)) (h₄ : k ∈ Set.Ioo (Y e'.1) (Y e'.2)) :
      (L e h < L e' h → L e k < L e' k) ∧ (L e' h < L e h → L e' k < L e k) := by
    have hz : (0 : ℝ) ∉ Set.uIcc (L e' h - L e h) (L e' k - L e k) := by
      intro hz
      obtain ⟨u, hu, hu₀⟩ := intermediate_value_uIcc
        ((continuous_line.sub continuous_line).continuousOn (f := fun u => L e' u - L e u)) hz
      have h₅ := Set.ordConnected_Ioo.uIcc_subset h₃ h₄ hu
      rcases (apart he he' hne (Set.ordConnected_Icc.uIcc_subset h₁ h₂ hu) ⟨h₅.1.le, h₅.2.le⟩
        (sub_eq_zero.mp hu₀).symm).2 with h₆ | h₆
      · exact h₅.1.ne' h₆
      · exact h₅.2.ne h₆
    rw [Set.mem_uIcc, not_or, not_and_or, not_and_or] at hz
    constructor
    · intro hlt
      by_contra hn
      rcases hz.2 with h₅ | h₅ <;> exact h₅ (by linarith)
    · intro hlt
      by_contra hn
      rcases hz.1 with h₅ | h₅ <;> exact h₅ (by linarith)
  let R (e e' : V × V) : Prop := Up e ∧ Up e' ∧
    ∃ h, h ∈ Set.Ioo (Y e.1) (Y e.2) ∧ h ∈ Set.Ioo (Y e'.1) (Y e'.2) ∧ L e h < L e' h
  have irrefl (e : V × V) : ¬ R e e := by
    rintro ⟨-, -, h, -, -, hlt⟩
    exact lt_irrefl _ hlt
  have cl {a b h : ℝ} (hh : h ∈ Set.Ioo a b) : h ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hh
  obtain ⟨r, hr⟩ := exists_extension R irrefl (fun e => Y e.2) (by
    rintro m a b hma hmb ⟨ha, hm, h, h₁, h₂, h₃⟩ ⟨-, hb, k, k₁, k₂, k₃⟩
    have ne₁ : a ≠ m := by rintro rfl; exact irrefl a ⟨ha, ha, h, h₁, h₂, h₃⟩
    have ne₂ : m ≠ b := by rintro rfl; exact irrefl m ⟨hm, hm, k, k₁, k₂, k₃⟩
    have t : max h k ∈ Set.Ioo (Y m.1) (Y m.2) :=
      ⟨lt_max_of_lt_left h₂.1, max_lt h₂.2 k₁.2⟩
    have t₁ : max h k ∈ Set.Ioo (Y a.1) (Y a.2) :=
      ⟨lt_max_of_lt_left h₁.1, t.2.trans_le hma⟩
    have t₂ : max h k ∈ Set.Ioo (Y b.1) (Y b.2) :=
      ⟨lt_max_of_lt_right k₂.1, t.2.trans_le hmb⟩
    exact ⟨ha, hb, _, t₁, t₂, ((keep ha hm ne₁ (cl h₁) (cl t₁) h₂ t).1 h₃).trans
      ((keep hm hb ne₂ (cl k₁) (cl t) k₂ t₂).1 k₃)⟩) Finset.univ
  obtain ⟨n, hn, hn'⟩ := exists_nat_rank r
  obtain ⟨y, hy, hy'⟩ := exists_nat_rank Y
  have rank {e e' : V × V} (h : R e e') : n e < n e' :=
    (hn e e').mpr (hr e (Finset.mem_univ _) e' (Finset.mem_univ _) h)
  -- An edge passing the height of `v` lies strictly to one side of each edge at `v`.
  have side {v : V} {e g : V × V} (he : Up e) (hv : v = e.1 ∨ v = e.2) (hg : Up g)
      (h₁ : Y g.1 < Y v) (h₂ : Y v < Y g.2) :
      X v ≠ L g (Y v) ∧ (X v < L g (Y v) → R e g) ∧ (L g (Y v) < X v → R g e) := by
    have hne : e ≠ g := by
      rintro rfl
      rcases hv with rfl | rfl
      · exact lt_irrefl _ h₁
      · exact lt_irrefl _ h₂
    have hL : L e (Y v) = X v := by
      rcases hv with rfl | rfl
      · exact line_left
      · exact line_right he.2
    have hmem : Y v ∈ Set.Icc (Y e.1) (Y e.2) := by
      rcases hv with rfl | rfl
      · exact ⟨le_rfl, he.2.le⟩
      · exact ⟨he.2.le, le_rfl⟩
    obtain ⟨k, k₁, k₂⟩ : ∃ k, k ∈ Set.Ioo (Y e.1) (Y e.2) ∧ k ∈ Set.Ioo (Y g.1) (Y g.2) := by
      rcases hv with rfl | rfl
      · obtain ⟨k, k₁, k₂⟩ := exists_between (lt_min he.2 h₂)
        exact ⟨k, ⟨k₁, k₂.trans_le (min_le_left _ _)⟩,
          ⟨h₁.trans k₁, k₂.trans_le (min_le_right _ _)⟩⟩
      · obtain ⟨k, k₁, k₂⟩ := exists_between (max_lt he.2 h₁)
        exact ⟨k, ⟨(le_max_left _ _).trans_lt k₁, k₂⟩,
          ⟨(le_max_right _ _).trans_lt k₁, k₂.trans h₂⟩⟩
    have hk := keep he hg hne hmem (cl k₁) ⟨h₁, h₂⟩ k₂
    rw [hL] at hk
    refine ⟨fun h => ?_, fun h => ⟨he, hg, k, k₁, k₂, hk.1 h⟩, fun h => ⟨hg, he, k, k₂, k₁, hk.2 h⟩⟩
    rcases (apart he hg hne hmem ⟨h₁.le, h₂.le⟩ (hL.trans h)).2 with h₃ | h₃
    · exact h₁.ne' h₃
    · exact h₂.ne h₃
  let x (a b : V) : ℕ := if Y a < Y b then n (a, b) else n (b, a)
  have orient {v a : V} (hva : G.Adj v a) :
      ∃ e, Up e ∧ (v = e.1 ∨ v = e.2) ∧ x v a = n e := by
    rcases lt_or_gt_of_ne (fun h => hva.ne (Y_inj h)) with hlt | hlt
    · exact ⟨(v, a), ⟨hva, hlt⟩, .inl rfl, by simp [x, hlt]⟩
    · exact ⟨(a, v), ⟨hva.symm, hlt⟩, .inr rfl, by simp [x, hlt.not_gt]⟩
  refine ⟨y, x, fun a b hab => ?_, ⟨fun a b hab => ?_, fun v a b c d ha hb hcd h₁ h₂ hle => ?_⟩,
    hy', fun a b => ?_⟩
  · refine Y_inj (le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_))
    · exact ((hy _ _).mpr h).ne' hab
    · exact ((hy _ _).mpr h).ne hab
  · rcases lt_or_gt_of_ne (fun h => hab.ne (Y_inj h)) with hlt | hlt
    · simp [x, hlt, hlt.not_gt]
    · simp [x, hlt, hlt.not_gt]
  · rw [hy] at h₁ h₂
    have hg : Up (c, d) := ⟨hcd, h₁.trans h₂⟩
    have hx : x c d = n (c, d) := by simp [x, h₁.trans h₂]
    obtain ⟨e, he, hv, hxe⟩ := orient ha
    obtain ⟨e', he', hv', hxe'⟩ := orient hb
    rw [hx] at hle ⊢
    rw [hxe] at hle
    rw [hxe']
    obtain ⟨hne, -, hgt⟩ := side he hv hg h₁ h₂
    refine rank ((side he' hv' hg h₁ h₂).2.1 (hne.lt_or_gt.resolve_right fun h => ?_))
    exact (rank (hgt h)).not_ge hle
  · dsimp only [x]
    split_ifs
    · exact hn' _
    · exact hn' _

end Planarity

/-! ### Centres at vertices -/

section Centres

open MinSumMulticenter

private abbrev Inst := MinSumMulticenterInstance

variable {i : Inst}

private def Listed (i : Inst) (a b : ℕ) : Prop := ∃ e ∈ i.2.1, e.1 = a ∧ e.2.1 = b

private theorem adj_iff (hw : MinSumMulticenter.WellFormed i) {a b : Fin i.1} :
    (Graph i).Adj a b ↔ Listed i a b ∨ Listed i b a := by
  have hm (a b : ℕ) : (a, b) ∈ i.2.1.map (fun e => (e.1, e.2.1)) ↔ Listed i a b := by
    simp only [List.mem_map, Prod.mk.injEq, Listed]
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hm]
  refine and_iff_right_of_imp ?_
  rintro (⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩) rfl
  all_goals exact (hw.1.2 e he).2.2.1 (h₁.trans h₂.symm)

private theorem edgeLength_eq_one (hw : MinSumMulticenter.WellFormed i)
    (hl : ∀ e ∈ i.2.1, e.2.2 = 1) {a b : Fin i.1} (h : (Graph i).Adj a b) :
    edgeLength i s(a, b) = 1 := by
  unfold edgeLength
  cases hf : i.2.1.find? fun e => s(a, b).map Fin.val = s(e.1, e.2.1) with
  | none =>
    rw [List.find?_eq_none] at hf
    rcases (adj_iff hw).mp h with ⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩
    · exact (hf e he (by simp [h₁, h₂])).elim
    · exact (hf e he (by simp [h₁, h₂, Sym2.eq_swap])).elim
  | some e => simpa using hl e (List.mem_of_find?_eq_some hf)

private theorem walkLength_eq (hw : MinSumMulticenter.WellFormed i)
    (hl : ∀ e ∈ i.2.1, e.2.2 = 1) {a b : Fin i.1} (W : (Graph i).Walk a b) :
    walkLength i W = W.length := by
  induction W with
  | nil => rfl
  | cons h W ih =>
    rw [walkLength, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      edgeLength_eq_one hw hl h, SimpleGraph.Walk.length_cons, ← ih, walkLength, add_comm]

private theorem weight_eq_one (hw : MinSumMulticenter.WellFormed i)
    (h₁ : ∀ w ∈ i.2.2.1, w = 1) (v : Fin i.1) : weight i v = 1 := by
  have hv : v.val < i.2.2.1.length := hw.2.1.symm ▸ v.isLt
  rw [weight, List.getD_eq_getElem _ _ hv]
  exact h₁ _ (List.getElem_mem hv)

-- Upper bounds on the distances to the nearest centre, the centres being the zeros of `d`.
private def Labels (i : Inst) (d : Fin i.1 → ℕ) : Prop :=
  (Finset.univ.filter (d · = 0)).card ≤ i.2.2.2.1 ∧
    (∀ v, d v = 0 ∨ ∃ u, (Graph i).Adj v u ∧ d u < d v) ∧
    (∑ v, d v) * i.2.2.2.2.2 ≤ i.2.2.2.2.1

private theorem feasible_of_labels (hw : MinSumMulticenter.WellFormed i)
    (h₁ : ∀ w ∈ i.2.2.1, w = 1) (hl : ∀ e ∈ i.2.1, e.2.2 = 1) {d : Fin i.1 → ℕ}
    (hd : Labels i d) : MinSumMulticenterFeasible i := by
  classical
  obtain ⟨hc, hs, hb⟩ := hd
  have reach (n : ℕ) : ∀ v, d v = n →
      ∃ u, d u = 0 ∧ ∃ W : (Graph i).Walk v u, W.length ≤ d v := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro v rfl
      rcases hs v with h | ⟨u, hu, hlt⟩
      · exact ⟨v, h, .nil, Nat.zero_le _⟩
      · obtain ⟨z, hz, W, hW⟩ := ih _ hlt u rfl
        exact ⟨z, hz, .cons hu W, by rw [SimpleGraph.Walk.length_cons]; omega⟩
  refine ⟨(Finset.univ.filter (d · = 0)).image fun v => (v, v, 0),
    Finset.card_image_le.trans hc, ?_, fun v => d v, fun v => ?_, ?_⟩
  · intro p hp
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨u, hu, W, hW⟩ := reach _ v rfl
    refine ⟨(u, u, 0), Finset.mem_image_of_mem _ (by simpa using hu), Or.inl ⟨W, ?_⟩⟩
    rw [walkLength_eq hw hl, add_zero]
    exact Nat.cast_le.mpr hW
  · rw [le_div_iff₀ (by exact_mod_cast hw.2.2.2.2.2)]
    simp only [weight_eq_one hw h₁, Nat.cast_one, one_mul]
    exact_mod_cast hb

-- Move a point of the edge `a b` to `a` when at least half of its vertices enter it from `a`:
-- each of them saves `t`, and each of the others pays `t` more.
private theorem slide {F : Finset (Fin i.1)} {a b : Fin i.1} (hab : (Graph i).Adj b a) {t : ℝ}
    (ht : 0 ≤ t) (Q : Fin i.1 → Prop) [DecidablePred Q] {r : Fin i.1 → ℝ}
    (h₁ : ∀ v ∈ F, Q v → ∃ W : (Graph i).Walk v a, (W.length : ℝ) + t ≤ r v)
    (h₂ : ∀ v ∈ F, ¬ Q v → ∃ W : (Graph i).Walk v b, (W.length : ℝ) + (1 - t) ≤ r v)
    (hc : (F.filter (¬ Q ·)).card ≤ (F.filter Q).card) :
    ∃ (m : Fin i.1) (l : Fin i.1 → ℕ), (∀ v ∈ F, ∃ W : (Graph i).Walk v m, W.length ≤ l v) ∧
      ∑ v ∈ F, (l v : ℝ) ≤ ∑ v ∈ F, r v := by
  refine ⟨a, fun v => if Q v then ⌊r v - t⌋₊ else ⌊r v - (1 - t)⌋₊ + 1, fun v hv => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · obtain ⟨W, hW⟩ := h₁ v hv h
      exact ⟨W, Nat.le_floor (by linarith)⟩
    · obtain ⟨W, hW⟩ := h₂ v hv h
      refine ⟨W.concat hab, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      exact Nat.succ_le_succ (Nat.le_floor (by linarith))
  · calc
      _ ≤ ∑ v ∈ F, (r v + if Q v then -t else t) := Finset.sum_le_sum fun v hv => by
        by_cases h : Q v
        · simp only [h, ↓reduceIte]
          obtain ⟨W, hW⟩ := h₁ v hv h
          have := Nat.floor_le (a := r v - t) (by linarith [Nat.cast_nonneg (α := ℝ) W.length])
          linarith
        · simp only [h, ↓reduceIte]
          obtain ⟨W, hW⟩ := h₂ v hv h
          have := Nat.floor_le (a := r v - (1 - t))
            (by linarith [Nat.cast_nonneg (α := ℝ) W.length])
          push_cast
          linarith
      _ = ∑ v ∈ F, r v + (((F.filter (¬ Q ·)).card : ℝ) - (F.filter Q).card) * t := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have : ((F.filter (¬ Q ·)).card : ℝ) ≤ (F.filter Q).card := by exact_mod_cast hc
        nlinarith

private theorem exists_vertex (hw : MinSumMulticenter.WellFormed i)
    (hl : ∀ e ∈ i.2.1, e.2.2 = 1) {F : Finset (Fin i.1)} {p : Fin i.1 × Fin i.1 × ℝ}
    (hp : OnGraph i p) {r : Fin i.1 → ℝ} (hr : ∀ v ∈ F, DistLE i v p (r v)) :
    ∃ (m : Fin i.1) (l : Fin i.1 → ℕ), (∀ v ∈ F, ∃ W : (Graph i).Walk v m, W.length ≤ l v) ∧
      ∑ v ∈ F, (l v : ℝ) ≤ ∑ v ∈ F, r v := by
  classical
  obtain ⟨a, b, t⟩ := p
  simp only [DistLE, walkLength_eq hw hl] at hr
  rcases hp with ⟨hab, ht⟩ | ⟨hab, h₀, h₁⟩
  · dsimp only at hab ht
    subst hab ht
    have near (v : Fin i.1) (hv : v ∈ F) : ∃ W : (Graph i).Walk v a, (W.length : ℝ) ≤ r v := by
      rcases hr v hv with ⟨W, hW⟩ | ⟨W, hW⟩
      · exact ⟨W, by simpa using hW⟩
      · have := Nat.cast_nonneg (α := ℝ) (edgeLength i s(a, a))
        exact ⟨W, by linarith⟩
    refine ⟨a, fun v => ⌊r v⌋₊, fun v hv => ?_, Finset.sum_le_sum fun v hv => ?_⟩
    · obtain ⟨W, hW⟩ := near v hv
      exact ⟨W, Nat.le_floor hW⟩
    · obtain ⟨W, hW⟩ := near v hv
      exact Nat.floor_le ((Nat.cast_nonneg _).trans hW)
  · dsimp only at hab h₀ h₁
    simp only [edgeLength_eq_one hw hl hab, Nat.cast_one] at hr h₁
    let Q (v : Fin i.1) : Prop := ∃ W : (Graph i).Walk v a, (W.length : ℝ) + t ≤ r v
    have other (v : Fin i.1) (hv : v ∈ F) (hn : ¬ Q v) := (hr v hv).resolve_left hn
    rcases le_total (F.filter (¬ Q ·)).card (F.filter Q).card with hc | hc
    · exact slide hab.symm h₀ Q (fun _ _ h => h) other hc
    · refine slide hab (sub_nonneg.mpr h₁) (¬ Q ·) other (fun v _ h => ?_)
        (by simpa only [not_not] using hc)
      simpa only [sub_sub_cancel] using not_not.mp h

private theorem exists_labels (hw : MinSumMulticenter.WellFormed i)
    (h₁ : ∀ w ∈ i.2.2.1, w = 1) (hl : ∀ e ∈ i.2.1, e.2.2 = 1)
    (hf : MinSumMulticenterFeasible i) : ∃ d, Labels i d := by
  classical
  obtain ⟨P, hcard, hon, r, hr, hsum⟩ := hf
  choose c hc hd using hr
  have instLocalAuto1 : Nonempty (Fin i.1) := ⟨⟨0, hw.2.2.1.trans_le hw.2.2.2.1⟩⟩
  choose! m l hwalk hle using fun p (hp : p ∈ P) =>
    exists_vertex hw hl (F := Finset.univ.filter (c · = p)) (hon p hp) (r := r) (by
      intro v hv
      obtain rfl := (Finset.mem_filter.mp hv).2
      exact hd v)
  have near (v : Fin i.1) : ∃ n, ∃ u ∈ P.image m, ∃ W : (Graph i).Walk v u, W.length = n := by
    obtain ⟨W, -⟩ := hwalk (c v) (hc v) v (by simp)
    exact ⟨_, _, Finset.mem_image_of_mem m (hc v), W, rfl⟩
  refine ⟨fun v => Nat.find (near v), ?_, fun v => ?_, ?_⟩
  · refine (Finset.card_le_card (t := P.image m) fun v hv => ?_).trans
      (Finset.card_image_le.trans hcard)
    obtain ⟨u, hu, W, hW⟩ := Nat.find_spec (near v)
    have hz : Nat.find (near v) = 0 := (Finset.mem_filter.mp hv).2
    rw [hz] at hW
    rwa [W.eq_of_length_eq_zero hW]
  · obtain ⟨u, hu, W, hW⟩ := Nat.find_spec (near v)
    cases W with
    | nil => exact Or.inl hW.symm
    | cons h W =>
      refine Or.inr ⟨_, h, (Nat.find_min' (near _) ⟨u, hu, W, rfl⟩).trans_lt ?_⟩
      dsimp only
      rw [← hW, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_self _
  · have total : ((∑ v, Nat.find (near v) : ℕ) : ℝ) ≤ ∑ v, r v := by
      rw [Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to (t := P) (g := c) fun v _ => hc v,
        ← Finset.sum_fiberwise_of_maps_to (t := P) (g := c) fun v _ => hc v]
      refine Finset.sum_le_sum fun p hp => (Finset.sum_le_sum fun v hv => ?_).trans (hle p hp)
      obtain ⟨W, hW⟩ := hwalk p hp v hv
      exact_mod_cast
        (Nat.find_min' (near v) ⟨_, Finset.mem_image_of_mem m hp, W, rfl⟩).trans hW
    simp only [weight_eq_one hw h₁, Nat.cast_one, one_mul] at hsum
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast hw.2.2.2.2.2)).mp (total.trans hsum)

/-! ### The certificate -/

-- The height of a vertex, its distance label, and three slots for its neighbours.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Triple := ℕ × ℕ × ℕ
-- The rows of the vertices, the ranks of the directed edges, and the running totals `(m, s, k)`
-- of the labels and of the centres among the first `m` vertices.
private abbrev Cert := List Row × List Triple × List Triple

private def row (T : List Row) (v : ℕ) : Row := T.getD v (0, 0, 0, 0, 0)

private def Slot (r : Row) (u : ℕ) : Prop := u = r.2.2.1 ∨ u = r.2.2.2.1 ∨ u = r.2.2.2.2

private def EdgeOK (z : Cert) (e : Triple) : Prop :=
  (∃ t ∈ z.2.1, (t.1 = e.1 ∧ t.2.1 = e.2.1) ∧
    ∃ s ∈ z.2.1, (s.1 = e.2.1 ∧ s.2.1 = e.1) ∧ s.2.2 = t.2.2) ∧
    Slot (row z.1 e.1) e.2.1 ∧ Slot (row z.1 e.2.1) e.1

private def Apart (T : List Row) (t s f : Triple) : Prop :=
  t.1 < s.1 ∨ s.1 < t.1 ∨ (row T t.1).1 ≤ (row T f.1).1 ∨ (row T f.2.1).1 ≤ (row T t.1).1 ∨
    f.2.2 < t.2.2 ∨ s.2.2 < f.2.2

private def Final (i : Inst) (c : Triple) : Prop :=
  c.1 = i.1 ∧ c.2.1 * i.2.2.2.2.2 ≤ i.2.2.2.2.1 ∧ c.2.2 ≤ i.2.2.2.1

private def Next (T : List Row) (c b : Triple) : Prop :=
  c.1 + 1 = b.1 ∧ c.2.1 + (row T c.1).2.1 = b.2.1 ∧
    ((0 < (row T c.1).2.1 ∧ c.2.2 = b.2.2) ∨ ((row T c.1).2.1 = 0 ∧ c.2.2 + 1 = b.2.2))

private def Near (i : Inst) (T : List Row) (v : ℕ) : Prop :=
  (row T v).2.1 = 0 ∨ ∃ e ∈ i.2.1, (e.1 = v ∧ (row T e.2.1).2.1 < (row T v).2.1) ∨
    (e.2.1 = v ∧ (row T e.1).2.1 < (row T v).2.1)

private def Step (i : Inst) (z : Cert) (c : Triple) : Prop :=
  c.1 < i.1 ∧ (∃ b ∈ z.2.2, Next z.1 c b) ∧ Near i z.1 c.1 ∧
    ∀ b ∈ z.2.2, b.1 = c.1 ∨ i.1 ≤ b.1 ∨
      (row z.1 b.1).1 < (row z.1 c.1).1 ∨ (row z.1 c.1).1 < (row z.1 b.1).1

private def Check (i : Inst) (z : Cert) : Prop :=
  (MinSumMulticenter.WellFormed i ∧ (∀ w ∈ i.2.2.1, w = 1) ∧ ∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (∀ e ∈ i.2.1, EdgeOK z e) ∧
    (∀ t ∈ z.2.1, ∀ s ∈ z.2.1, ∀ f ∈ z.2.1, Apart z.1 t s f) ∧
    (∃ c ∈ z.2.2, c.1 = 0 ∧ c.2.1 = 0 ∧ c.2.2 = 0) ∧ ∀ c ∈ z.2.2, Final i c ∨ Step i z c

private theorem sound {z : Cert} (h : Check i z) :
    WellFormed i ∧ MinSumMulticenterFeasible i := by
  classical
  obtain ⟨⟨hw, h₁, hl⟩, hE, hX, ⟨c₀, hc₀, h₀⟩, hC⟩ := h
  have walk (m : ℕ) : m ≤ i.1 → ∃ c ∈ z.2.2, c.1 = m ∧
      c.2.1 = ∑ v ∈ Finset.range m, (row z.1 v).2.1 ∧
      c.2.2 = ∑ v ∈ Finset.range m, if (row z.1 v).2.1 = 0 then 1 else 0 := by
    induction m with
    | zero => exact fun _ => ⟨c₀, hc₀, by simpa using h₀⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc, rfl, h₃, h₄⟩ := ih (by omega)
      have hs := (hC c hc).resolve_left fun h => by have := h.1; omega
      obtain ⟨b, hb, h₅, h₆, h₇⟩ := hs.2.1
      refine ⟨b, hb, h₅.symm, ?_, ?_⟩
      · rw [Finset.sum_range_succ, ← h₃, ← h₆]
      · rw [Finset.sum_range_succ, ← h₄]
        split_ifs <;> omega
  have step (v : Fin i.1) : ∃ c ∈ z.2.2, c.1 = v.val ∧ Step i z c := by
    obtain ⟨c, hc, h₂, -⟩ := walk v v.isLt.le
    exact ⟨c, hc, h₂, (hC c hc).resolve_left fun h => by have := h.1; omega⟩
  have mem {t : Triple} {a b k : ℕ} (ht : t ∈ z.2.1) (h₂ : t.1 = a ∧ t.2.1 = b)
      (h₃ : t.2.2 = k) : (a, b, k) ∈ z.2.1 := by
    obtain ⟨rfl, rfl⟩ := h₂
    subst h₃
    exact ht
  have ranks (e : Sym2 (Fin i.1)) : ∃ k, ∀ a b, e = s(a, b) → (Graph i).Adj a b →
      (a.val, b.val, k) ∈ z.2.1 := by
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : (Graph i).Adj a b
      · obtain ⟨k, hk₁, hk₂⟩ : ∃ k, (a.val, b.val, k) ∈ z.2.1 ∧ (b.val, a.val, k) ∈ z.2.1 := by
          rcases (adj_iff hw).mp hab with ⟨e, he, h₂, h₃⟩ | ⟨e, he, h₂, h₃⟩
          · obtain ⟨t, ht, ht', s, hs, hs', hk⟩ := (hE e he).1
            rw [h₂, h₃] at ht' hs'
            exact ⟨_, mem ht ht' rfl, mem hs hs' hk⟩
          · obtain ⟨t, ht, ht', s, hs, hs', hk⟩ := (hE e he).1
            rw [h₂, h₃] at ht' hs'
            exact ⟨_, mem hs hs' hk, mem ht ht' rfl⟩
        refine ⟨k, fun a' b' h _ => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hk₁, hk₂]
      · refine ⟨0, fun a' b' h h' => (hab ?_).elim⟩
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h', h'.symm]
  choose k hk using ranks
  refine ⟨⟨hw, h₁, hl, ?_, fun v => ?_⟩, ?_⟩
  · refine isPlanar_of_ranked (y := fun v => (row z.1 v).1) (x := fun a b => k s(a, b))
      (fun a b hab => ?_) ⟨fun a b _ => by dsimp only; rw [Sym2.eq_swap],
      fun v a b c d ha hb hcd => ?_⟩
    · obtain ⟨c, -, hca, hs⟩ := step a
      obtain ⟨d, hd, hdb, -⟩ := step b
      have h := hs.2.2.2 d hd
      dsimp only at hab
      rw [hca, hdb] at h
      exact Fin.ext (by omega)
    · have h := hX _ (hk _ v a rfl ha) _ (hk _ v b rfl hb) _ (hk _ c d rfl hcd)
      unfold Apart at h
      dsimp only at h ⊢
      omega
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card_of_injOn Fin.val (t := {(row z.1 v).2.2.1, (row z.1 v).2.2.2.1,
      (row z.1 v).2.2.2.2}) (fun u hu => ?_) Fin.val_injective.injOn).trans Finset.card_le_three
    have hs : Slot (row z.1 v) u := by
      rcases (adj_iff hw).mp (by simpa using hu) with ⟨e, he, h₂, h₃⟩ | ⟨e, he, h₂, h₃⟩
      · rw [← h₂, ← h₃]
        exact (hE e he).2.1
      · rw [← h₂, ← h₃]
        exact (hE e he).2.2
    simpa [Slot] using hs
  · obtain ⟨c, hc, h₂, h₃, h₄⟩ := walk i.1 le_rfl
    obtain ⟨-, h₅, h₆⟩ := (hC c hc).resolve_right fun h => by have := h.1; omega
    rw [h₃, Finset.sum_range] at h₅
    rw [h₄, Finset.sum_range] at h₆
    refine feasible_of_labels hw h₁ hl (d := fun v => (row z.1 v).2.1)
      ⟨by rwa [Finset.card_filter], fun v => ?_, h₅⟩
    obtain ⟨c, -, hcv, hs⟩ := step v
    have h := hs.2.2.1
    rw [hcv] at h
    refine h.imp id ?_
    rintro ⟨e, he, ⟨h, hlt⟩ | ⟨h, hlt⟩⟩
    · exact ⟨⟨e.2.1, (hw.1.2 e he).2.1⟩, (adj_iff hw).mpr (.inl ⟨e, he, h, rfl⟩), hlt⟩
    · exact ⟨⟨e.1, (hw.1.2 e he).1⟩, (adj_iff hw).mpr (.inr ⟨e, he, rfl, h⟩), hlt⟩

/-! ### Short certificates -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le)

private theorem small {x : List Bool} (hx : bitDecode x = some i)
    (hw : MinSumMulticenter.WellFormed i) :
    i.1 ≤ x.length ∧ i.2.2.2.2.1 < 2 ^ (x.length + 1) := by
  obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts hx
  obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts h
  obtain ⟨_, _, rfl, hW, h⟩ := decoded_pair_parts h
  obtain ⟨_, _, rfl, -, h⟩ := decoded_pair_parts h
  obtain ⟨u, _, rfl, hp, -⟩ := decoded_pair_parts h
  have h₁ : i.2.2.1.length ≤ _ := decoded_list_length_le hW
  have h₂ : i.2.2.2.2.1.size ≤ u.length + 1 := Option.some.inj hp ▸ size_decodeNat_le u
  rw [← Nat.size_le, ← hw.2.1]
  simp only [List.length_append, length_delimit]
  constructor <;> omega

private theorem length_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl, List.length_append,
    length_delimit]

private theorem complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MinSumMulticenterFeasible i) :
    ∃ z, Check i z ∧ (bitEncode z).length ≤ 200 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨hw, h₁, hl, hG, hdeg⟩ := hw
  obtain ⟨y, k, hy, ⟨hsym, hk⟩, hyn, hkn⟩ := ranked_of_isPlanar hG
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_labels hw h₁ hl hf
  have slots (v : Fin i.1) : ∃ r : Fin i.1 × Fin i.1 × Fin i.1,
      ∀ u, (Graph i).Adj v u → u = r.1 ∨ u = r.2.1 ∨ u = r.2.2 := by
    have h := hdeg v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.length_toList] at h
    have mem (u : Fin i.1) (hu : (Graph i).Adj v u) :
        u ∈ ((Graph i).neighborFinset v).toList := by simpa using hu
    generalize ((Graph i).neighborFinset v).toList = L at h mem
    match L, h with
    | [], _ => exact ⟨(v, v, v), fun u hu => by simpa using mem u hu⟩
    | [a], _ => exact ⟨(a, a, a), fun u hu => by simpa using mem u hu⟩
    | [a, b], _ => exact ⟨(a, b, b), fun u hu => by simpa using mem u hu⟩
    | [a, b, c], _ => exact ⟨(a, b, c), fun u hu => by simpa using mem u hu⟩
    | _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp only [List.length_cons]; omega)
  choose r hr using slots
  let T : List Row := List.ofFn fun v => (y v, d v, (r v).1.val, (r v).2.1.val, (r v).2.2.val)
  let X : List Triple := (Finset.univ.filter fun e : Fin i.1 × Fin i.1 =>
    (Graph i).Adj e.1 e.2).toList.map fun e => (e.1.val, e.2.val, k e.1 e.2)
  let s (m : ℕ) : ℕ := ∑ v ∈ Finset.range m, (row T v).2.1
  let n (m : ℕ) : ℕ := ∑ v ∈ Finset.range m, if (row T v).2.1 = 0 then 1 else 0
  let C : List Triple := (List.range (i.1 + 1)).map fun m => (m, s m, n m)
  have rowT (v : Fin i.1) :
      row T v = (y v, d v, (r v).1.val, (r v).2.1.val, (r v).2.2.val) := by
    rw [row, List.getD_eq_getElem _ _ (by simp [T])]
    simp [T]
  have memX {t : Triple} :
      t ∈ X ↔ ∃ a b, (Graph i).Adj a b ∧ (a.val, b.val, k a b) = t := by simp [X]
  have memC {m : ℕ} (h : m ≤ i.1) : (m, s m, n m) ∈ C :=
    List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩
  have sum_s : s i.1 = ∑ v, d v := by
    change ∑ v ∈ Finset.range i.1, _ = _
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun v _ => by rw [rowT]
  have sum_n : n i.1 = (Finset.univ.filter (d · = 0)).card := by
    change ∑ v ∈ Finset.range i.1, _ = _
    rw [Finset.sum_range, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => by rw [rowT]
  refine ⟨(T, X, C), ⟨⟨hw, h₁, hl⟩, fun e he => ?_, ?_, ⟨_, memC (Nat.zero_le _), rfl, rfl, rfl⟩,
    fun c hc => ?_⟩, ?_⟩
  · let a : Fin i.1 := ⟨e.1, (hw.1.2 e he).1⟩
    let b : Fin i.1 := ⟨e.2.1, (hw.1.2 e he).2.1⟩
    have hab : (Graph i).Adj a b := (adj_iff hw).mpr (.inl ⟨e, he, rfl, rfl⟩)
    refine ⟨⟨_, memX.mpr ⟨a, b, hab, rfl⟩, ⟨rfl, rfl⟩, _, memX.mpr ⟨b, a, hab.symm, rfl⟩,
      ⟨rfl, rfl⟩, (hsym a b hab).symm⟩, ?_, ?_⟩
    · change Slot (row T a) b
      rw [rowT]
      simpa only [Slot, Fin.ext_iff] using hr a b hab
    · change Slot (row T b) a
      rw [rowT]
      simpa only [Slot, Fin.ext_iff] using hr b a hab.symm
  · intro t ht t' ht' f hf
    obtain ⟨v, a, ha, rfl⟩ := memX.mp ht
    obtain ⟨v', b, hb, rfl⟩ := memX.mp ht'
    obtain ⟨c, c', hc, rfl⟩ := memX.mp hf
    simp only [Apart, rowT]
    by_cases hv : v = v'
    · subst hv
      have := hk v a b c c' ha hb hc
      omega
    · have := Fin.val_injective.ne hv
      omega
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hc
    rcases (Nat.lt_succ_iff.mp (List.mem_range.mp hm)).lt_or_eq with hlt | rfl
    · refine Or.inr ⟨hlt, ⟨_, memC (m := m + 1) (by omega), rfl,
        (Finset.sum_range_succ _ _).symm, ?_⟩, ?_, fun b hb => ?_⟩
      · have h : n (m + 1) = n m + if (row T m).2.1 = 0 then 1 else 0 :=
          Finset.sum_range_succ _ _
        dsimp only
        split_ifs at h <;> omega
      · change Near i T (⟨m, hlt⟩ : Fin i.1).val
        rcases hd₂ ⟨m, hlt⟩ with h | ⟨u, hu, hlt'⟩
        · exact Or.inl (by rw [rowT]; exact h)
        · rcases (adj_iff hw).mp hu with ⟨e, he, h₂, h₃⟩ | ⟨e, he, h₂, h₃⟩
          · exact Or.inr ⟨e, he, .inl ⟨h₂, by rw [h₃, rowT, rowT]; exact hlt'⟩⟩
          · exact Or.inr ⟨e, he, .inr ⟨h₃, by rw [h₂, rowT, rowT]; exact hlt'⟩⟩
      · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hb
        dsimp only
        by_cases hlm : l = m
        · exact Or.inl hlm
        rcases lt_or_ge l i.1 with h | h
        · have h₂ := rowT ⟨l, h⟩
          have h₃ := rowT ⟨m, hlt⟩
          dsimp only at h₂ h₃
          rw [h₂, h₃]
          have h₄ : y ⟨l, h⟩ ≠ y ⟨m, hlt⟩ := fun h₄ => hlm (congrArg Fin.val (hy h₄))
          exact Or.inr (Or.inr (lt_or_gt_of_ne h₄))
        · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨rfl, by rw [sum_s]; exact hd₃, by rw [sum_n]; exact hd₁⟩
  · obtain ⟨hn, hp⟩ := small hx hw
    let b := x.length + 1
    have low {a : ℕ} (h : a < 2 ^ b) : (bitEncode a).length ≤ 2 * b := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr h).trans (by omega)
    have index {a : ℕ} (h : a ≤ i.1) : (bitEncode a).length ≤ 2 * b :=
      low ((show a < b by omega).trans Nat.lt_two_pow_self)
    have total {a : ℕ} (h : a ≤ ∑ v, d v) : (bitEncode a).length ≤ 2 * b :=
      low ((h.trans ((Nat.le_mul_of_pos_right _ hw.2.2.2.2.2).trans hd₃)).trans_lt hp)
    have edge (u v : Fin i.1) : (bitEncode (k u v)).length ≤ 2 * b := by
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le, two_mul, pow_add]
      have h := hkn u v
      rw [Fintype.card_prod, Fintype.card_fin] at h
      have h' : i.1 ≤ 2 ^ b := ((show i.1 < b by omega).trans Nat.lt_two_pow_self).le
      exact h.trans_le (Nat.mul_le_mul h' h')
    have hT := length_encode_list_le (18 * b + 4) T fun t ht => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ht
      have := index ((hyn v).le.trans_eq (Fintype.card_fin _))
      have := total (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      have := index (r v).1.isLt.le
      have := index (r v).2.1.isLt.le
      have := index (r v).2.2.isLt.le
      simp only [length_pair]
      omega
    have hX := length_encode_list_le (10 * b + 2) X fun t ht => by
      obtain ⟨u, v, -, rfl⟩ := memX.mp ht
      have := index u.isLt.le
      have := index v.isLt.le
      have := edge u v
      simp only [length_pair]
      omega
    have hC := length_encode_list_le (10 * b + 2) C fun t ht => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ht
      have hm : m ≤ i.1 := Nat.lt_succ_iff.mp (List.mem_range.mp hm)
      have := index hm
      have := total (a := s m) (sum_s ▸ Finset.sum_le_sum_of_subset (Finset.range_mono hm))
      have := index (a := n m) (((Finset.card_filter _ _).symm.trans_le
        (Finset.card_filter_le _ _)).trans ((Finset.card_range m).trans_le hm))
      simp only [length_pair]
      omega
    have lT : T.length ≤ b := by simp only [T, List.length_ofFn]; omega
    have lX : X.length ≤ b * b := by
      rw [List.length_map, Finset.length_toList]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    have lC : C.length ≤ b := by simp only [C, List.length_map, List.length_range]; omega
    have hT := hT.trans (Nat.mul_le_mul_right _ lT)
    have hX := hX.trans (Nat.mul_le_mul_right _ lX)
    have hC := hC.trans (Nat.mul_le_mul_right _ lC)
    have p₁ : 1 ≤ b := by omega
    have p₂ : b ≤ b ^ 2 := Nat.le_self_pow (by decide) b
    have p₃ : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right p₁ (by decide)
    simp only [length_pair]
    change _ ≤ 200 * b ^ 3
    ring_nf at hT hX hC ⊢
    omega

/-! ### The polynomial-time check -/

open CodeGenerationUnfixedVariableLocationsFixedBound (Reads Tests readsId readsConst)

section Machine

variable {α : Type} [BitstringEncoding α]

private theorem reads_mul {a b : α → ℕ} (ha : Reads a) (hb : Reads b) :
    Reads fun x => a x * b x := by
  obtain ⟨A, hA, eA⟩ := ha
  obtain ⟨B, hB, eB⟩ := hb
  refine ⟨_, polyEncodeMul hA hB, fun u x hu => ?_⟩
  change _ = some (a x * b x)
  rw [← show decodeNat (A u) = a x from Option.some.inj (eA u x hu),
    ← show decodeNat (B u) = b x from Option.some.inj (eB u x hu)]
  exact bitDecode_bitEncode _

private theorem reads_row {T : α → List Row} {v : α → ℕ} (hT : Reads T) (hv : Reads v) :
    Reads fun x => row (T x) (v x) := hT.atD hv _

private theorem tests_slot {r : α → Row} {u : α → ℕ} (hr : Reads r) (hu : Reads u) :
    Tests fun x => Slot (r x) (u x) :=
  (hu.eq hr.snd.snd.fst).or ((hu.eq hr.snd.snd.snd.fst).or (hu.eq hr.snd.snd.snd.snd))

private theorem tests_wellFormed {i : α → Inst} (hi : Reads i) :
    Tests fun x => MinSumMulticenter.WellFormed (i x) := by
  have hsimple : Tests fun x =>
      MinimumSpanningTreeDeletingKEdges.Simple (i x).1 (i x).2.1 := by
    obtain ⟨N, hN, eN⟩ := hi.fst
    obtain ⟨L, hL, eL⟩ := hi.snd.fst
    obtain ⟨F, hF, eF⟩ := MinimumSpanningTreeDeletingKEdges.Reads.simple
      (L := fun x => (i x).2.1) (f := fun x => (i x).1) ⟨L, hL, fun h => eL _ _ h⟩
      ⟨N, hN, fun h => eN _ _ h⟩
    exact ⟨F, hF, fun _ _ h => eF h⟩
  have hK := hi.snd.snd.snd.fst
  have zero := readsConst (α := α) 0
  exact hsimple.and ((hi.snd.snd.fst.count hi.fst).and ((zero.lt hK).and ((hK.le hi.fst).and
    ((zero.lt hi.snd.snd.snd.snd.fst).and (zero.lt hi.snd.snd.snd.snd.snd)))))

private theorem tests_edgeOK {z : α → Cert} {e : α → Triple} (hz : Reads z) (he : Reads e) :
    Tests fun x => EdgeOK (z x) (e x) := by
  have X := hz.snd.fst
  refine (X.ex ?_).and ((tests_slot (reads_row hz.fst he.fst) he.snd.fst).and
    (tests_slot (reads_row hz.fst he.snd.fst) he.fst))
  have t := (readsId (α := α × Triple)).snd
  refine ((t.fst.eq he.fst.up).and (t.snd.fst.eq he.snd.fst.up)).and (X.up.ex ?_)
  have s := (readsId (α := (α × Triple) × Triple)).snd
  exact ((s.fst.eq he.snd.fst.up.up).and (s.snd.fst.eq he.fst.up.up)).and
    (s.snd.snd.eq t.snd.snd.up)

private theorem tests_apart {T : α → List Row} {t s f : α → Triple} (hT : Reads T)
    (ht : Reads t) (hs : Reads s) (hf : Reads f) :
    Tests fun x => Apart (T x) (t x) (s x) (f x) := by
  have h {v : α → ℕ} (hv : Reads v) := (reads_row hT hv).fst
  exact (ht.fst.lt hs.fst).or ((hs.fst.lt ht.fst).or (((h ht.fst).le (h hf.fst)).or
    (((h hf.snd.fst).le (h ht.fst)).or
      ((hf.snd.snd.lt ht.snd.snd).or (hs.snd.snd.lt hf.snd.snd)))))

private theorem tests_final {i : α → Inst} {c : α → Triple} (hi : Reads i) (hc : Reads c) :
    Tests fun x => Final (i x) (c x) :=
  (hc.fst.eq hi.fst).and (((reads_mul hc.snd.fst hi.snd.snd.snd.snd.snd).le
    hi.snd.snd.snd.snd.fst).and (hc.snd.snd.le hi.snd.snd.snd.fst))

private theorem tests_step {i : α → Inst} {z : α → Cert} {c : α → Triple} (hi : Reads i)
    (hz : Reads z) (hc : Reads c) : Tests fun x => Step (i x) (z x) (c x) := by
  have d := (reads_row hz.fst hc.fst).snd.fst
  refine (hc.fst.lt hi.fst).and ((hz.snd.snd.ex ?_).and (Tests.and ?_ (hz.snd.snd.all ?_)))
  · have b := (readsId (α := α × Triple)).snd
    have k := hc.snd.snd.up (γ := Triple)
    exact (hc.fst.up.addEq (readsConst 1) b.fst).and ((hc.snd.fst.up.addEq d.up b.snd.fst).and
      ((((readsConst 0).lt d.up).and (k.eq b.snd.snd)).or
        ((d.up.eq (readsConst 0)).and (k.addEq (readsConst 1) b.snd.snd))))
  · refine (d.eq (readsConst 0)).or (hi.snd.fst.ex ?_)
    have e := (readsId (α := α × Triple)).snd
    have near {v : α × Triple → ℕ} (hv : Reads v) :=
      (reads_row hz.fst.up hv).snd.fst.lt d.up
    exact ((e.fst.eq hc.fst.up).and (near e.snd.fst)).or ((e.snd.fst.eq hc.fst.up).and (near e.fst))
  · have b := (readsId (α := α × Triple)).snd
    have h₁ := (reads_row hz.fst.up b.fst).fst
    have h₂ := (reads_row hz.fst hc.fst).fst.up (γ := Triple)
    exact (b.fst.eq hc.fst.up).or ((hi.fst.up.le b.fst).or ((h₁.lt h₂).or (h₂.lt h₁)))

private theorem tests_check : Tests fun x : Inst × Cert => Check x.1 x.2 := by
  have i := (readsId (α := Inst × Cert)).fst
  have z := (readsId (α := Inst × Cert)).snd
  have X := z.snd.fst
  refine ((tests_wellFormed i).and ((i.snd.snd.fst.all ?_).and (i.snd.fst.all ?_))).and
    ((i.snd.fst.all ?_).and ((X.all (X.up.all (X.up.up.all ?_))).and
      ((z.snd.snd.ex ?_).and (z.snd.snd.all ?_))))
  · exact readsId.snd.eq (readsConst 1)
  · exact readsId.snd.snd.snd.eq (readsConst 1)
  · exact tests_edgeOK z.up readsId.snd
  · exact tests_apart z.fst.up.up.up readsId.fst.fst.snd readsId.fst.snd readsId.snd
  · have c := (readsId (α := (Inst × Cert) × Triple)).snd
    exact (c.fst.eq (readsConst 0)).and
      ((c.snd.fst.eq (readsConst 0)).and (c.snd.snd.eq (readsConst 0)))
  · exact (tests_final i.up readsId.snd).or (tests_step i.up z.up readsId.snd)

end Machine

/-- **MIN-SUM MULTICENTER belongs to NP with unit weights and lengths on planar graphs of maximum
degree 3.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minSumMulticenterUnitPlanarMaxDegreeThree_mem_NP :
    minSumMulticenterUnitPlanarMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨F, hF, spec⟩ := tests_check
  have nat := polyDecodable_nat
  have triple := polyDecodable_prod nat (polyDecodable_prod nat nat)
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check (α := Inst) (β := Cert)
    (P := fun i => WellFormed i ∧ MinSumMulticenterFeasible i) (fun x => ?_)
    (check := fun i z => decide (Check i z)) (R := fun x w => F (delimit x ++ w))
    (fun hx hw => ?_) ?_ ?_ (fun hX hW => (polyPack hX hW).comp hF)
    (Polynomial.C 200 * (Polynomial.X + 1) ^ 3) (fun i z h => sound (of_decide_eq_true h))
    (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [minSumMulticenterUnitPlanarMaxDegreeThreeDec, hx]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact spec _ _ (MinimumSpanningTreeDeletingKEdges.pack_ok hx hw)
  · exact polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list triple)
      (polyDecodable_prod (polyDecodable_list nat) triple))
  · exact polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat
      triple))) (polyDecodable_prod (polyDecodable_list triple) (polyDecodable_list triple))
  · obtain ⟨z, hz, hlen⟩ := complete hx h.1 h.2
    exact ⟨z, decide_eq_true hz, by simpa using hlen⟩

end Centres

end MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree
