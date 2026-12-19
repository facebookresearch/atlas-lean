/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Local convexity of the growth function

We use the triangular lattice with an order-three rotation, as in de la Harpe and
Grigorchuk. The two generators are rotations differing by a unit translation. On each
of the three rotation sheets, their word balls are described by bounds on `x`, `y`, and
`x - y`. At positive even radius `2k`, the identity sheet misses the two vertices `(0, ±k)`.
Counting vertical columns gives a strict midpoint defect at every even radius at least ten.

Source: E. I. Khukhro and V. D. Mazurov (eds.), The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.2. UnsolvedMath record
UM-00700286 (`KOU-5.2`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Wanted

/-- Kourovka 5.2 (V. V. Belyaev, N. F. Sesekin): the growth function `f(n)` of an infinite
finitely generated group `G` with respect to a fixed finite generating family `P` (the number of
elements of word length at most `n`, `Group.Generators.growth`) satisfies
`f(n) ≤ (f(n - 1) + f(n + 1)) / 2` for all sufficiently large `n`. -/
@[expose] public def growthFunctionLocallyConvex : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (ι : Type) [Finite ι] (P : Group.Generators G ι),
    ∃ N : ℕ, ∀ n ≥ N, 2 * P.growth n ≤ P.growth (n - 1) + P.growth (n + 1)

private structure Motion where
  r : Fin 3
  x : ℤ
  y : ℤ
  deriving DecidableEq

private def compose (p q : Motion) : Motion :=
  match p.r.val with
  | 0 => ⟨p.r + q.r, p.x + q.x, p.y + q.y⟩
  | 1 => ⟨p.r + q.r, p.x - q.y, p.y + q.x - q.y⟩
  | _ => ⟨p.r + q.r, p.x + q.y - q.x, p.y - q.x⟩

private def reverse (p : Motion) : Motion :=
  match p.r.val with
  | 0 => ⟨0, -p.x, -p.y⟩
  | 1 => ⟨2, p.x - p.y, p.x⟩
  | _ => ⟨1, p.y, p.y - p.x⟩

private instance : Group Motion where
  one := ⟨0, 0, 0⟩
  mul := compose
  inv := reverse
  one_mul := by
    rintro ⟨s, x, y⟩
    change compose ⟨0, 0, 0⟩ ⟨s, x, y⟩ = _
    simp [compose]
  mul_one := by
    rintro ⟨s, x, y⟩
    change compose ⟨s, x, y⟩ ⟨0, 0, 0⟩ = _
    fin_cases s <;> norm_num [compose]
  mul_assoc := by
    rintro ⟨s, x, y⟩ ⟨t, u, v⟩ ⟨w, z, h⟩
    change compose (compose ⟨s, x, y⟩ ⟨t, u, v⟩) ⟨w, z, h⟩ =
      compose ⟨s, x, y⟩ (compose ⟨t, u, v⟩ ⟨w, z, h⟩)
    fin_cases s <;> fin_cases t <;> fin_cases w <;>
      norm_num [compose, Fin.add_def, Motion.mk.injEq] <;> omega
  inv_mul_cancel := by
    rintro ⟨s, x, y⟩
    change compose (reverse ⟨s, x, y⟩) ⟨s, x, y⟩ = ⟨0, 0, 0⟩
    fin_cases s <;> norm_num [reverse, compose, Fin.add_def, Motion.mk.injEq]

private instance : Infinite Motion :=
  Infinite.of_injective (fun x : ℤ => (⟨0, x, 0⟩ : Motion)) (fun _ _ h => congrArg Motion.x h)

private def a : Motion := ⟨1, 0, 0⟩
private def b : Motion := ⟨1, 1, 0⟩
private def generator (i : Bool) : Motion := if i then b else a
private def letter (i sign : Bool) := cond sign (generator i) (generator i)⁻¹

private def eval : List (Bool × Bool) → Motion
  | [] => 1
  | (i, sign) :: l => letter i sign * eval l

private def represented (n : ℕ) (p : Motion) : Prop :=
  ∃ l : List (Bool × Bool), l.length ≤ n ∧ eval l = p

private def widen (S : Motion → Prop) (p : Motion) : Prop :=
  S p ∨ S (a * p) ∨ S (a⁻¹ * p) ∨ S (b * p) ∨ S (b⁻¹ * p)

private lemma undo (i sign : Bool) (p : Motion) : letter i (!sign) * (letter i sign * p) = p := by
  cases sign <;> simp [letter]

private lemma represented_succ (n : ℕ) (p : Motion) :
    represented (n + 1) p ↔ widen (represented n) p := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    cases l with
    | nil => exact Or.inl ⟨[], by simp, rfl⟩
    | cons c l =>
      obtain ⟨i, sign⟩ := c
      have ht : represented n (letter i (!sign) * eval ((i, sign) :: l)) :=
        ⟨l, by simpa using hl, (undo i sign (eval l)).symm⟩
      unfold widen
      cases i <;> cases sign <;> first
        | exact Or.inr (Or.inl ht)
        | exact Or.inr (Or.inr (Or.inl ht))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr ht)))
  · have extend (i sign : Bool) (h : represented n (letter i sign * p)) :
        represented (n + 1) p := by
      obtain ⟨l, hl, he⟩ := h
      exact ⟨(i, !sign) :: l, by simpa using hl, by rw [eval, he, undo]⟩
    rintro (h | h | h | h | h)
    · obtain ⟨l, hl, he⟩ := h
      exact ⟨l, by omega, he⟩
    · exact extend false true h
    · exact extend false false h
    · exact extend true true h
    · exact extend true false h

-- Bounds on the identity sheet do not change at the odd step, except at the two poles.
private def region (odd : Bool) (k : ℕ) (p : Motion) : Prop :=
  let t : ℤ := k
  let l := if odd then -t else 1 - t
  let h := if odd then t + 1 else t
  match p.r.val with
  | 0 => -t ≤ p.x ∧ p.x ≤ t ∧ -t ≤ p.y ∧ p.y ≤ t ∧ -t ≤ p.x - p.y ∧ p.x - p.y ≤ t ∧
      (odd = true ∨ k = 0 ∨ p.x ≠ 0 ∨ -t < p.y ∧ p.y < t)
  | 1 => l ≤ p.x ∧ p.x ≤ h ∧ -t ≤ p.y ∧ p.y ≤ t ∧ l ≤ p.x - p.y ∧ p.x - p.y ≤ h
  | _ => l ≤ p.x ∧ p.x ≤ h ∧ l ≤ p.y ∧ p.y ≤ h ∧ -t ≤ p.x - p.y ∧ p.x - p.y ≤ t

private lemma region_zero (p : Motion) : represented 0 p ↔ region false 0 p := by
  have hz : represented 0 p ↔ (1 : Motion) = p := by
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
      rfl
    · rintro rfl; exact ⟨[], by simp, rfl⟩
  rw [hz]
  obtain ⟨s, x, y⟩ := p
  change Motion.mk 0 0 0 = _ ↔ _
  fin_cases s <;> norm_num [region, Motion.mk.injEq] <;> omega

private lemma region_step (odd : Bool) (k : ℕ) (p : Motion) :
    widen (region odd k) p ↔ region (!odd) (if odd then k + 1 else k) p := by
  obtain ⟨s, x, y⟩ := p
  change (region odd k _ ∨ region odd k (compose a _) ∨ region odd k (compose (reverse a) _) ∨
    region odd k (compose b _) ∨ region odd k (compose (reverse b) _)) ↔ _
  cases odd <;> fin_cases s <;>
    norm_num [a, b, compose, reverse, Fin.add_def, region] <;> omega

private lemma represented_region (k : ℕ) :
    (∀ p, represented (2 * k) p ↔ region false k p) ∧
    (∀ p, represented (2 * k + 1) p ↔ region true k p) := by
  have step (n k : ℕ) (o : Bool) (h : ∀ p, represented n p ↔ region o k p) (p : Motion) :
      represented (n + 1) p ↔ region (!o) (if o then k + 1 else k) p := by
    rw [represented_succ, ← region_step]
    simp only [widen, h]
  induction k with
  | zero => exact ⟨region_zero, step 0 0 false region_zero⟩
  | succ k ih =>
    have he : ∀ p, represented (2 * (k + 1)) p ↔ region false (k + 1) p := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact step _ _ true ih.2
    exact ⟨he, step _ _ false he⟩

private def generators : Group.Generators Motion Bool where
  val := generator
  closure_eq_top := by
    let H := Subgroup.closure (Set.range generator)
    have hm (l : List (Bool × Bool)) : eval l ∈ H := by
      induction l with
      | nil => exact H.one_mem
      | cons c l ih =>
        obtain ⟨i, sign⟩ := c
        have h : generator i ∈ H := Subgroup.subset_closure (Set.mem_range_self i)
        cases sign <;> exact H.mul_mem (by first | exact h | exact H.inv_mem h) ih
    refine eq_top_iff.mpr fun ⟨s, x, y⟩ _ => ?_
    let k := x.natAbs + y.natAbs + 2
    have h : region true k ⟨s, x, y⟩ := by
      have hx := le_abs_self x
      have hx' := neg_abs_le x
      have hy := le_abs_self y
      have hy' := neg_abs_le y
      fin_cases s <;> simp [region, k] <;> omega
    obtain ⟨l, _, he⟩ := ((represented_region k).2 _).mpr h
    exact he ▸ hm l

private lemma word_ball (n : ℕ) (p : Motion) : generators.wordLength p ≤ n ↔ represented n p := by
  have hw (l : List (Bool × Bool)) : generators.wordProd l = eval l := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      obtain ⟨i, sign⟩ := c
      rw [Group.Generators.wordProd_cons, ih]
      rfl
  rw [generators.wordLength_le_iff]
  simp only [represented, hw]

-- Pair the columns x = -i and x = i + 1. In each, the admissible y's are consecutive.
private def col (pos : Bool) (i : ℕ) : ℤ := if pos then (i : ℤ) + 1 else -(i : ℤ)

private def start (odd : Bool) (k : ℕ) (s : Fin 3) (pos : Bool) (i : ℕ) : ℤ :=
  let t : ℤ := k
  if pos then
    if s = 1 && odd then (i : ℤ) - t else (i : ℤ) + 1 - t
  else if (!odd && s = 2) || (!odd && s = 0 && i = 0 && k != 0) then 1 - t else -t

private def width (odd : Bool) (k : ℕ) (s : Fin 3) (pos : Bool) (i : ℕ) : ℕ :=
  if s = 0 then
    if pos then (if i < k then 2 * k - i else 0)
    else if i ≤ k then (if !odd && i = 0 && k != 0 then 2 * k - 1 else 2 * k + 1 - i) else 0
  else if odd then (if i ≤ k then 2 * k + 1 - i else 0)
  else if i < k then 2 * k - i else 0

private lemma row_spec (odd : Bool) (k : ℕ) (s : Fin 3) (pos : Bool) (i : ℕ) (y : ℤ) :
    region odd k ⟨s, col pos i, y⟩ ↔
      i ≤ k ∧ start odd k s pos i ≤ y ∧ y < start odd k s pos i + width odd k s pos i := by
  cases odd <;> fin_cases s <;> cases pos <;>
    simp [region, col, start, width, Bool.and_eq_true] <;> split_ifs <;> omega

private lemma col_inj {p q : Bool} {i j : ℕ} (h : col p i = col q j) : p = q ∧ i = j := by
  cases p <;> cases q <;> simp_all [col] <;> omega

private lemma col_surj (x : ℤ) : ∃ p i, col p i = x := by
  by_cases h : x ≤ 0
  · exact ⟨false, (-x).toNat, by simp [col]; omega⟩
  · exact ⟨true, (x - 1).toNat, by simp [col]; omega⟩

private def column (o : Bool) (k : ℕ) (i : ℕ) (s : Fin 3) (pos : Bool) : Finset Motion :=
  let l := start o k s pos i
  (Finset.Ico l (l + width o k s pos i)).map
    ⟨fun y => ⟨s, col pos i, y⟩, fun _ _ h => congrArg Motion.y h⟩

private lemma mem_column (o : Bool) (k i : ℕ) (s : Fin 3) (pos : Bool) (p : Motion) :
    p ∈ column o k i s pos ↔ s = p.r ∧ col pos i = p.x ∧
      start o k s pos i ≤ p.y ∧ p.y < start o k s pos i + width o k s pos i := by
  obtain ⟨t, x, y⟩ := p
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_map.mp h
    change Motion.mk s (col pos i) z = ⟨t, x, y⟩ at he
    cases he
    exact ⟨rfl, rfl, Finset.mem_Ico.mp hz⟩
  · rintro ⟨rfl, rfl, hl, hh⟩
    exact Finset.mem_map.mpr ⟨y, Finset.mem_Ico.mpr ⟨hl, hh⟩, rfl⟩

private def cells (m : ℕ) := Finset.range m ×ˢ (Finset.univ : Finset (Fin 3 × Bool))

private def model (o : Bool) (k m : ℕ) : Finset Motion :=
  (cells m).biUnion fun c => column o k c.1 c.2.1 c.2.2

private lemma mem_model (o : Bool) (k m : ℕ) (hm : k < m) (p : Motion) :
    p ∈ model o k m ↔ region o k p := by
  obtain ⟨s, x, y⟩ := p
  obtain ⟨pos, i, rfl⟩ := col_surj x
  rw [row_spec]
  constructor
  · intro h
    obtain ⟨⟨j, t, q⟩, _, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨rfl, hc, hl, hh⟩ := (mem_column ..).mp h
    obtain ⟨rfl, rfl⟩ := col_inj hc
    refine ⟨?_, hl, hh⟩
    by_contra! hn
    change k < j at hn
    have hz : width o k t q j = 0 := by unfold width; split_ifs <;> omega
    change y < start o k t q j + width o k t q j at hh
    change start o k t q j ≤ y at hl
    rw [hz] at hh
    omega
  · rintro ⟨hi, hl, hh⟩
    exact Finset.mem_biUnion.mpr ⟨(i, s, pos), by simp [cells]; omega,
      (mem_column ..).mpr ⟨rfl, rfl, hl, hh⟩⟩

private def rowTotal (o : Bool) (k i : ℕ) : ℤ :=
  ∑ q : Fin 3 × Bool, (width o k q.1 q.2 i : ℤ)

private lemma card_model (o : Bool) (k m : ℕ) :
    ((model o k m).card : ℤ) = ∑ i ∈ Finset.range m, rowTotal o k i := by
  have hd : (cells m : Set (ℕ × Fin 3 × Bool)).PairwiseDisjoint
      (fun c => column o k c.1 c.2.1 c.2.2) := by
    rintro ⟨i, s, p⟩ _ ⟨j, t, q⟩ _ h
    apply Finset.disjoint_left.mpr
    intro g hg hh
    obtain ⟨hs, hp, _⟩ := (mem_column ..).mp hg
    obtain ⟨ht, hq, _⟩ := (mem_column ..).mp hh
    obtain ⟨rfl, rfl⟩ := col_inj (hp.trans hq.symm)
    exact h (by simp_all)
  rw [model, Finset.card_biUnion hd]
  simp [cells, Finset.sum_product, column, Int.card_Ico, rowTotal]

private lemma growth_count (o : Bool) (k m : ℕ) (hm : k < m) :
    (generators.growth (2 * k + (if o then 1 else 0)) : ℤ) =
      ∑ i ∈ Finset.range m, rowTotal o k i := by
  have h (p : Motion) : generators.wordLength p ≤ 2 * k + (if o then 1 else 0) ↔
      p ∈ model o k m := by
    rw [word_ball, mem_model o k m hm]
    cases o
    · exact (represented_region k).1 p
    · exact (represented_region k).2 p
  have e := Equiv.subtypeEquivRight h
  rw [Group.Generators.growth, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_model o k m

-- The signed midpoint defect at radius 2k + 2, restricted to one pair of columns.
private def defect (k i : ℕ) : ℤ :=
  2 * rowTotal false (k + 1) i - rowTotal true k i - rowTotal true (k + 1) i

private lemma defect_values (k i : ℕ) (hk : 0 < k) (hi : i < k + 2) :
    defect k i = if i = 0 then 0 else if i < k then 4 else if i = k then (k : ℤ) + 4
      else -(3 * (k : ℤ) + 6) := by
  simp [defect, rowTotal, Fintype.sum_prod_type, Fin.sum_univ_succ, width]
  split_ifs <;> omega

-- The interior column pairs contribute four each, except for the central pair. The two
-- boundary terms give a total defect of 2k - 6, positive for k ≥ 4.
private lemma fails_at (k : ℕ) (hk : 4 ≤ k) :
    generators.growth (2 * k + 1) + generators.growth (2 * k + 3) <
      2 * generators.growth (2 * k + 2) := by
  have h₁ := growth_count true k (k + 2) (by omega)
  have h₂ := growth_count false (k + 1) (k + 2) (by omega)
  have h₃ := growth_count true (k + 1) (k + 2) (by omega)
  simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h₁ h₂ h₃
  rw [show 2 * (k + 1) = 2 * k + 2 by omega] at h₂ h₃
  rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h₃
  have hs : (∑ i ∈ Finset.range (k + 2), defect k i) = 2 * (k : ℤ) - 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsmall : ∑ i ∈ Finset.range k, defect k i = (k : ℤ) * 4 - 4 := by
      calc
        _ = ∑ i ∈ Finset.range k, ((4 : ℤ) - if i = 0 then 4 else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [defect_values k i (by omega) (by omega)]
          split_ifs <;> omega
        _ = _ := by simp [Finset.sum_sub_distrib, show 0 < k by omega]
    rw [hsmall, defect_values k k (by omega) (by omega),
      defect_values k (k + 1) (by omega) (by omega)]
    simp [show k ≠ 0 by omega]
    omega
  simp only [defect, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  omega

/--
Resolved false: de la Harpe and Grigorchuk (Algebra and Logic 37 (1998), 353-356, abstract) refute
the conjecture with the infinite group `⟨a, b | a³ = b³ = (ab)³ = 1⟩`, whose growth function
violates `σ(n) ≤ (σ(n - 1) + σ(n + 1)) / 2` for arbitrarily large `n`; the Kourovka Archive answers
5.2 "No". Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.2
(V. V. Belyaev, N. F. Sesekin); resolution: P. de la Harpe and R. I. Grigorchuk, Local convexity of
the growth function of finitely generated groups and question 5.2 in the Kourovka notebook, Algebra
and Logic 37 (1998), 353-356, abstract: using the group ⟨a, b | a³ = b³ = (ab)³ = 1⟩ the authors
refute the conjecture that the growth function σ(n) of a finitely generated group satisfies σ(n) ≤
(σ(n-1) + σ(n+1))/2 for all sufficiently large n; Kourovka Archive, Problem 5.2: No,
https://doi.org/10.1007/BF02671688.
-/
public theorem growthFunctionLocallyConvex_refuted : ¬ growthFunctionLocallyConvex := by
  intro h
  obtain ⟨N, hN⟩ := h Motion Bool generators
  let k := N + 4
  have hbad := fails_at k (by dsimp [k]; omega)
  have hgood := hN (2 * k + 2) (by dsimp [k]; omega)
  rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega,
    show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hgood
  omega

end MathlibExt.GroupTheory.GrowthFunctionLocalConvexityKourovka5Problem2Wanted
