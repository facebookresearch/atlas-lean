/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RookTheory
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Extreme displacements in a uniform permutation

Plot the dots $(i,\sigma(i))$ of one uniform permutation on $n$ labels in matrix orientation, row
$i$ counted from the top and column $\sigma(i)$ from the left. Their least distances in the taxicab
metric from the bottom-left and top-right corners are the deficits from the largest possible
negative and positive displacements. Strict triangular hit windows give weak inequalities for the
survival events. For a window of width $k$, the survival probability is $(n-k)^k/(n)_k$. Two
opposite windows of widths $k$ and $l$ with $k+l\le n$ use disjoint rows and columns, but their hit
counts need not be independent in a uniform bijection.

The base hit-number identity expresses the joint void as a sum over rook placements.
The triangular row recurrence yields both the Stirling coefficients and the factorial-weighted
avoidance sum. Marking $j$ cells in the opposite triangle changes the available square from
$n$ to $n-j$ while keeping the first corner intact. At widths $k/\sqrt n\to a$ and
$l/\sqrt n\to b$, the marginal survival limits are $e^{-\lambda}$ and $e^{-\mu}$, where
$\lambda=a^2/2$ and $\mu=b^2/2$. The joint survival tends to their product. Subtracting the
product of the *finite* marginal probabilities instead leaves a first-order term
$\lambda\mu e^{-\lambda-\mu}/n$. Its proof retains the change made by deleting the marked
rows and columns before passing to the limit; factorial domination allows summation of
these changes over all orders of inclusion-exclusion.

Source: Alan Frieze and Michał Karoński, *Introduction to Random Graphs*, authors' PDF dated
14 December 2026, §21.1 "Permutations", [§21.1, p. 481](https://www.math.cmu.edu/~af1p/Book.pdf#page=491), for the uniform permutation model only. The corner counts and limits are
derived here using the rook numbers and hit numbers of `RookTheory`.
-/

open Finset Function Filter Topology Equiv
namespace MathlibExt.Probability.RandomPermutationExtremeDisplacements

private abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

private abbrev perm (n : ℕ) := Equiv.Perm (Fin n)

/-- **Displacement corner.** For `true`, the deficit at $(i,j)$ for downward displacement is
$(n-1-i)+j$; for `false` the upward deficit is $i+(n-1-j)$. The board contains the cells
with deficit strictly less than $k$, so the survival event includes equality at $k$.

Source: defined here for the uniform permutation model of Frieze–Karoński, authors' PDF dated
14 December 2026, [§21.1, p. 481](https://www.math.cmu.edu/~af1p/Book.pdf#page=491). -/
@[expose] public def corner (n k : ℕ) (down : Bool) :=
  (univ : Finset (Fin n × Fin n)).filter (fun p ↦
    if down then p.1.rev.val + p.2.val < k else p.1.val + p.2.rev.val < k)

private abbrev valid {n} (s : Board n) :=
    (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card

private abbrev places {n} (b : Board n) := b.powerset.filter valid

private lemma mem_pl {n} {b s : Board n} : s ∈ places b ↔ s ⊆ b ∧ valid s := by
  simp

private lemma valid_sub {n} {s t : Board n} (v : valid t) (l : s ⊆ t) : valid s :=
    ⟨card_image_iff.mpr ((card_image_iff.mp v.1).mono l),
    card_image_iff.mpr ((card_image_iff.mp v.2).mono l)⟩

private lemma separation {n} {a b : Board n} (h₁ : Disjoint (a.image Prod.fst) (b.image Prod.fst))
    (h₂ : Disjoint (a.image Prod.snd) (b.image Prod.snd)) {s t : Board n} (hs : s ⊆ a) (ht : t ⊆ b)
    (vs : valid s) (vt : valid t) : Disjoint s t ∧ valid (s ∪ t) := by
  have d₁ := h₁.mono (image_mono _ hs) (image_mono _ ht)
  have d₂ := h₂.mono (image_mono _ hs) (image_mono _ ht)
  have d : Disjoint s t := disjoint_left.mpr (fun z hz ez ↦
      disjoint_left.mp d₁ (mem_image_of_mem _ hz) (mem_image_of_mem _ ez))
  refine ⟨d, ?_⟩
  unfold valid
  simp only [image_union, card_union_of_disjoint d, card_union_of_disjoint d₁,
    card_union_of_disjoint d₂, vs.1, vs.2, vt.1, vt.2, and_self]

private lemma sum_separate {n} (a b : Board n) (h₁ : Disjoint (a.image Prod.fst) (b.image Prod.fst))
    (h₂ : Disjoint (a.image Prod.snd) (b.image Prod.snd)) (f : ℕ → ℝ) :
    (∑ s ∈ places (a ∪ b), f s.card) = ∑ s ∈ places a, ∑ t ∈ places b, f (s.card + t.card) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun z _ ↦ z.1 ∪ z.2)
  · rintro ⟨s, t⟩ hz
    obtain ⟨p, q⟩ := mem_product.mp hz
    obtain ⟨hs, vs⟩ := mem_pl.mp p
    obtain ⟨ht, vt⟩ := mem_pl.mp q
    exact mem_pl.mpr ⟨union_subset_union hs ht, (separation h₁ h₂ hs ht vs vt).2⟩
  · rintro ⟨s, t⟩ h ⟨s', t'⟩ h' e
    have sp {s t : Board n} (g : (s, t) ∈ places a ×ˢ places b) :
        (s ∪ t) ∩ a = s ∧ (s ∪ t) ∩ b = t := by
      obtain ⟨p, q⟩ := mem_product.mp g
      have l := (mem_pl.mp p).1
      have r := (mem_pl.mp q).1
      have d : Disjoint a b := disjoint_left.mpr (fun z hz ez ↦
          disjoint_left.mp h₁ (mem_image_of_mem _ hz) (mem_image_of_mem _ ez))
      constructor <;> ext i <;> simp only [mem_inter, mem_union]
      all_goals
        have ne : i ∈ a → i ∈ b → False := fun ha hb ↦ disjoint_left.mp d ha hb
        have li : i ∈ s → i ∈ a := fun h ↦ l h
        have ri : i ∈ t → i ∈ b := fun h ↦ r h
        tauto
    apply Prod.ext
    · exact ((sp h).1.symm.trans (congrArg (· ∩ a) e)).trans (sp h').1
    · exact ((sp h).2.symm.trans (congrArg (· ∩ b) e)).trans (sp h').2
  · intro s hs
    obtain ⟨sub, v⟩ := mem_pl.mp hs
    refine ⟨(s ∩ a, s ∩ b), mem_product.mpr ⟨mem_pl.mpr ⟨inter_subset_right,
        valid_sub v inter_subset_left⟩, mem_pl.mpr ⟨inter_subset_right,
        valid_sub v inter_subset_left⟩⟩, ?_⟩
    change (s ∩ a) ∪ (s ∩ b) = s
    rw [← inter_union_distrib_left, inter_eq_left.mpr sub]
  · rintro ⟨s, t⟩ hz
    obtain ⟨p, q⟩ := mem_product.mp hz
    obtain ⟨hs, vs⟩ := mem_pl.mp p
    obtain ⟨ht, vt⟩ := mem_pl.mp q
    rw [card_union_of_disjoint (separation h₁ h₂ hs ht vs vt).1]

private lemma weighted {n} (b : Board n) (k : ℕ) (bd : ∀ t ∈ places b, t.card ≤ k) (f : ℕ → ℝ) :
    (∑ t ∈ places b, f t.card) = ∑ i ∈ range (k + 1), (RookTheory.rookNumber b i : ℝ) * f i := by
  rw [← sum_fiberwise_of_maps_to' (fun t ht ↦ mem_range_succ_iff.mpr (bd t ht)) f]
  simp [RookTheory.rookNumber]

private lemma avoid_sum {n} (b : Board n) :
    (RookTheory.hitNumber b 0 : ℝ) = ∑ t ∈ places b, (-1 : ℝ) ^ t.card *
    (n - t.card).factorial := by
  rw [weighted b n (fun s h ↦ (by rw [←(mem_pl.mp h).2.1]; simpa using
    (s.image Prod.fst).card_le_univ)) (fun i ↦ (-1 : ℝ) ^ i * (n - i).factorial)]
  have e := congrArg (Int.cast (R := ℝ)) (RookTheory.hitNumber_zero_eq_sum b)
  push_cast at e
  rw [e]
  apply sum_congr rfl
  intro j _
  ring
/-! ## Adding rows to a triangular board -/

private def triB {n h} (R C : Fin h ↪ Fin n) (k : ℕ) : Board n :=
    ((univ : Finset (Fin h × Fin h)).filter (fun p ↦ p.1.val < k ∧ p.2 ≤ p.1)).map (R.prodMap C)

private lemma tri_mem {n h} (R C : Fin h ↪ Fin n) (k : ℕ) (z : Fin n × Fin n) :
    z ∈ triB R C k ↔ ∃ i j : Fin h, i.val < k ∧ j ≤ i ∧ z = (R i, C j) := by
  simp [triB, Prod.exists, eq_comm, and_assoc]

private def shifted {n k} (hk : k ≤ n) : Fin k ↪ Fin n where
  toFun i := ⟨n - k + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have eq := congrArg Fin.val h
    change n - k + i.val = n - k + j.val at eq
    omega

private def straight {n k} (hk : k ≤ n) : Fin k ↪ Fin n := Fin.castLEEmb hk

private def turn {n} (b : Bool) : Fin n ≃ Fin n := if b then Equiv.refl _ else Fin.revPerm

private lemma shifted_val {n k} (hk : k ≤ n) (i : Fin k) : (shifted hk i).val = n - k + i.val := rfl

private lemma straight_val {n k} (hk : k ≤ n) (i : Fin k) : (straight hk i).val = i.val := rfl

private lemma corner_tri {n k} (hk : k ≤ n) (b : Bool) :
    corner n k b = triB ((shifted hk).trans (turn b).toEmbedding)
    ((straight hk).trans (turn b).toEmbedding) k := by
  ext z
  rw [tri_mem]
  rcases z with ⟨u, v⟩
  cases b <;> simp only [corner, mem_filter, mem_univ, true_and, Bool.false_eq_true, ite_false,
      ite_true, turn, Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.refl_apply,
      Fin.revPerm_apply, Prod.mk.injEq]
  all_goals constructor
  · intro g
    simp only [Fin.val_rev] at g
    have hu := u.isLt
    have hv := v.isLt
    let i : Fin k := ⟨u.rev.val - (n - k), by have := u.rev.isLt; omega⟩
    let j : Fin k := ⟨v.rev.val, by rw [Fin.val_rev]; omega⟩
    refine ⟨i, j, i.isLt, ?_, ?_, ?_⟩
    all_goals first | apply Fin.ext | change j.val ≤ i.val
    all_goals
      simp only [i, j, Fin.val_rev, shifted_val, straight_val] at *
      omega
  · rintro ⟨i, j, _, l, rfl, rfl⟩
    have := i.isLt
    have := j.isLt
    change j.val ≤ i.val at l
    simp only [Fin.val_rev, shifted_val, straight_val]
    omega
  · intro g
    simp only [Fin.val_rev] at g
    have hu := u.isLt
    have hv := v.isLt
    let i : Fin k := ⟨u.val - (n - k), by have := u.isLt; omega⟩
    let j : Fin k := ⟨v.val, by omega⟩
    refine ⟨i, j, i.isLt, ?_, ?_, ?_⟩
    all_goals first | apply Fin.ext | change j.val ≤ i.val
    all_goals simp only [i, j, shifted_val, straight_val] at *
    all_goals omega
  · rintro ⟨i, j, _, l, rfl, rfl⟩
    have := i.isLt
    have := j.isLt
    change j.val ≤ i.val at l
    simp only [Fin.val_rev, shifted_val, straight_val]
    omega

private abbrev row {n} (a : Fin n) (u : Finset (Fin n)) := u.image (fun c ↦ (a, c))

private def dropRow {n} (a : Fin n) (s : Board n) := s.filter (fun z ↦ z.1 ≠ a)

private def family {n} (a : Fin n) (u : Finset (Fin n)) (s : Board n) :=
    insert s ((u \ s.image Prod.snd).image (fun c ↦ insert (a, c) s))

private lemma drop_old {n} {a : Fin n} {b s : Board n} (na : a ∉ b.image Prod.fst) (hs : s ⊆ b) :
    dropRow a s = s := by
  ext z
  simp only [dropRow, mem_filter, and_iff_left_iff_imp]
  intro hz e
  exact na (e ▸ mem_image_of_mem _ (hs hz))

private lemma drop_insert {n} (a c : Fin n) (s : Board n) :
    dropRow a (insert (a, c) s) = dropRow a s := by
  ext z
  rcases z with ⟨x, y⟩
  by_cases e : x = a <;> simp [dropRow, e]

private lemma recover {n} {a : Fin n} {b s t : Board n} {u : Finset (Fin n)}
    (na : a ∉ b.image Prod.fst) (hs : s ⊆ b) (ht : t ∈ family a u s) : dropRow a t = s := by
  rcases mem_insert.mp ht with rfl | h
  · exact drop_old na hs
  · obtain ⟨c, _, rfl⟩ := mem_image.mp h
    rw [drop_insert, drop_old na hs]

private lemma insert_valid {n} {s : Board n} (v : valid s) {a c : Fin n} (ha : a ∉ s.image Prod.fst)
    (hc : c ∉ s.image Prod.snd) : valid (insert (a, c) s) := by
  have ne : (a, c) ∉ s := fun h ↦ ha (mem_image_of_mem _ h)
  unfold valid
  simp [image_insert, ha, hc, card_insert_of_notMem, ne, v.1, v.2]

private lemma family_eq {n} (b : Board n) (a : Fin n) (u : Finset (Fin n))
    (na : a ∉ b.image Prod.fst) : places (b ∪ row a u) = (places b).biUnion (family a u) := by
  ext p
  constructor
  · intro hp
    obtain ⟨sub, v⟩ := mem_pl.mp hp
    by_cases ex : ∃ c, (a, c) ∈ p
    · obtain ⟨c, hc⟩ := ex
      let s := p.erase (a, c)
      have hs : s ⊆ b := by
        intro z hz
        obtain ⟨ne, mem⟩ := mem_erase.mp hz
        rcases mem_union.mp (sub mem) with zB | zR
        · exact zB
        · obtain ⟨d, _, rfl⟩ := mem_image.mp zR
          exact (ne ((card_image_iff.mp v.1) mem hc rfl)).elim
      have vv := valid_sub v (erase_subset (a, c) p)
      have cu : c ∈ u := by
        rcases mem_union.mp (sub hc) with bad | r
        · exact (na (mem_image_of_mem _ bad)).elim
        · simpa using r
      have cn : c ∉ s.image Prod.snd := by
        intro hh
        obtain ⟨z, hz, eq⟩ := mem_image.mp hh
        obtain ⟨ne, mem⟩ := mem_erase.mp hz
        exact ne ((card_image_iff.mp v.2) mem hc eq)
      exact mem_biUnion.mpr ⟨s, mem_pl.mpr ⟨hs, vv⟩, mem_insert_of_mem (mem_image.mpr ⟨c,
          mem_sdiff.mpr ⟨cu, cn⟩, insert_erase hc⟩)⟩
    · have hs : p ⊆ b := by
        intro z hz
        rcases mem_union.mp (sub hz) with h | h
        · exact h
        · obtain ⟨d, _, rfl⟩ := mem_image.mp h
          exact (ex ⟨d, hz⟩).elim
      exact mem_biUnion.mpr ⟨p, mem_pl.mpr ⟨hs, v⟩, mem_insert_self ..⟩
  · intro hp
    obtain ⟨s, hs, hit⟩ := mem_biUnion.mp hp
    obtain ⟨sub, v⟩ := mem_pl.mp hs
    rcases mem_insert.mp hit with rfl | hit
    · exact mem_pl.mpr ⟨sub.trans subset_union_left, v⟩
    · obtain ⟨c, h, rfl⟩ := mem_image.mp hit
      obtain ⟨cu, cn⟩ := mem_sdiff.mp h
      exact mem_pl.mpr ⟨insert_subset (mem_union_right _ (mem_image_of_mem _ cu))
          (sub.trans subset_union_left), insert_valid v (fun x ↦ na (image_mono _ sub x)) cn⟩

private lemma row_sum {n} (b : Board n) (a : Fin n) (u : Finset (Fin n)) (na : a ∉ b.image Prod.fst)
    (ub : b.image Prod.snd ⊆ u) (f : ℕ → ℝ) :
    (∑ p ∈ places (b ∪ row a u), f p.card) = ∑ t ∈ places b, (f t.card + (u.card - t.card : ℕ) *
        f (t.card + 1)) := by
  rw [family_eq b a u na, sum_biUnion]
  swap
  · intro s hs t ht ne
    apply disjoint_left.mpr
    intro p h k
    exact ne ((recover na (mem_pl.mp hs).1 h).symm.trans (recover na (mem_pl.mp ht).1 k))
  apply sum_congr rfl
  intro s hs
  obtain ⟨sub, v⟩ := mem_pl.mp hs
  have no (c) : (a, c) ∉ s := fun h ↦ na (mem_image_of_mem _ (sub h))
  unfold family
  have fresh : s ∉ (u \ s.image Prod.snd).image (fun c ↦ insert (a, c) s) := by
    intro h
    obtain ⟨c, _, e⟩ := mem_image.mp h
    exact no c (e ▸ mem_insert_self ..)
  rw [sum_insert fresh, sum_image]
  swap
  · intro x hx y hy h
    change insert (a, x) s = insert (a, y) s at h
    have mem : (a, x) ∈ insert (a, y) s := by
      rw [← h]
      exact mem_insert_self ..
    exact (Prod.mk.inj ((mem_insert.mp mem).resolve_right (no x))).2
  simp only [card_insert_of_notMem (no _), sum_const,
    card_sdiff_of_subset ((image_mono _ sub).trans ub), v.2, nsmul_eq_mul]

private def cols {n h} (C : Fin h ↪ Fin n) (k : ℕ) :=
    (univ.filter (fun i : Fin h ↦ i.val < k)).map C

private lemma cols_card {n h k} (C : Fin h ↪ Fin n) (hk : k ≤ h) : (cols C k).card = k := by
  rw [cols, card_map]
  have eq : univ.filter (fun i : Fin h ↦ i.val < k) = univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    constructor
    · intro l
      exact ⟨⟨i.val, l⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [eq, card_map, card_univ, Fintype.card_fin]

private lemma project_tri {n h} (R C : Fin h ↪ Fin n) (k) :
    (triB R C k).image Prod.fst ⊆ cols R k ∧ (triB R C k).image Prod.snd ⊆ cols C k := by
  constructor <;> intro a ha <;> obtain ⟨z, hz, rfl⟩ :=
      mem_image.mp ha <;> obtain ⟨i, j, l, le, rfl⟩ := (tri_mem ..).mp hz
  · exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, l⟩)
  · exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt le l⟩)

private lemma tri_bd {n h k} (R C : Fin h ↪ Fin n) (hk : k ≤ h) {s} (hs : s ∈ places (triB R C k)) :
    s.card ≤ k := by
  obtain ⟨sub, v⟩ := mem_pl.mp hs
  rw [← v.1, ← cols_card R hk]
  exact card_le_card ((image_mono _ sub).trans (project_tri ..).1)

private lemma tri_succ {n h k} (R C : Fin h ↪ Fin n) (hk : k < h) :
    triB R C (k + 1) = triB R C k ∪ row (R ⟨k, hk⟩) (cols C (k + 1)) := by
  ext z
  rw [tri_mem, mem_union, tri_mem]
  constructor
  · rintro ⟨i, j, l, le, rfl⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with lt | e
    · exact Or.inl ⟨i, j, lt, le, rfl⟩
    · right
      have eq : i = ⟨k, hk⟩ := Fin.ext e
      subst i
      exact mem_image_of_mem _ (mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ j, lt_of_le_of_lt le l⟩))
  · rintro (⟨i, j, l, le, rfl⟩ | hh)
    · exact ⟨i, j, by omega, le, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hh
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
      have l := (mem_filter.mp hj).2
      exact ⟨⟨k, hk⟩, j, by simp, by change j.val ≤ k; omega, rfl⟩

private def evalT {n h} (R C : Fin h ↪ Fin n) (k) (f : ℕ → ℝ) := ∑ s ∈ places (triB R C k), f s.card

private lemma eval_zero {n h} (R C : Fin h ↪ Fin n) (f : ℕ → ℝ) : evalT R C 0 f = f 0 := by
  have ez : triB R C 0 = ∅ := by
    simp [triB]
  rw [evalT, ez]
  have pp : places (∅ : Board n) = {∅} := by
    ext s
    simp only [mem_pl, subset_empty, mem_singleton]
    constructor
    · exact fun v ↦ v.1
    · rintro rfl
      exact ⟨rfl, by simp [valid]⟩
  simp [pp]

private lemma eval_succ {n h k} (R C : Fin h ↪ Fin n) (hk : k < h) (f : ℕ → ℝ) :
    evalT R C (k + 1) f = evalT R C k (fun i ↦ f i + (k + 1 - i : ℕ) * f (i + 1)) := by
  have na : R ⟨k, hk⟩ ∉ (triB R C k).image Prod.fst := by
    intro v
    obtain ⟨i, hi, eq⟩ := Finset.mem_map.mp ((project_tri R C k).1 v)
    have e := congrArg Fin.val (R.injective eq)
    have l := (mem_filter.mp hi).2
    change i.val = k at e
    omega
  have ub : (triB R C k).image Prod.snd ⊆ cols C (k + 1) := by
    apply (project_tri R C k).2.trans
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
    exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp hi).2⟩)
  unfold evalT
  rw [tri_succ R C hk, row_sum _ _ _ na ub, cols_card C hk]

/-! ## Stirling numbers and the alternating factorial sum -/

private def r : ℕ → ℕ → ℕ
  | 0, i =>
    if i = 0 then 1 else 0
  | _ + 1, 0 =>
    1
  | k + 1, i + 1 =>
    r k (i + 1) + (k + 1 - i) * r k i

private lemma r0 (k) : r k 0 = 1 := by
  cases k <;> rfl

private lemma r_hi {k i} (l : k < i) : r k i = 0 := by
  induction k generalizing i with
  | zero =>
    simp [r, Nat.ne_of_gt l]
  | succ k ih =>
    cases i with
    | zero =>
      omega
    | succ i =>
      rw [r, ih (by omega), ih (by omega)]
      simp

private lemma r_stir {k i} (l : i ≤ k) : r k i = Nat.stirlingSecond (k + 1) (k + 1 - i) := by
  induction k generalizing i with
  | zero =>
    have e : i = 0 := by
      omega
    subst i
    decide
  | succ k ih =>
    cases i with
    | zero =>
      rw [r0, Nat.sub_zero, Nat.stirlingSecond_self]
    | succ i =>
      by_cases last : i = k
      · subst i
        rw [r, r_hi (by omega), ih le_rfl]
        simp [Nat.stirlingSecond_one_right]
      · have le : i + 1 ≤ k := by
          omega
        rw [r, ih le, ih (by omega), show k + 1 + 1 - (i + 1) = (k + 1 - (i + 1)) + 1 by omega,
          Nat.stirlingSecond_succ_succ, show k + 1 - (i + 1) + 1 = k + 1 - i by omega, add_comm]

private lemma eval_congr {n h} (R C : Fin h ↪ Fin n) {k} (hk : k ≤ h) {f g : ℕ → ℝ}
    (e : ∀ i ≤ k, f i = g i) : evalT R C k f = evalT R C k g :=
  sum_congr rfl (fun _ hs ↦ e _ (tri_bd R C hk hs))

private lemma eval_ind {n h} (R C : Fin h ↪ Fin n) (k i : ℕ) :
    evalT R C k (fun j ↦ if j = i then 1 else 0) = (RookTheory.rookNumber (triB R C k) i : ℝ) := by
  unfold evalT RookTheory.rookNumber
  rw [← sum_filter]
  simp

private lemma rook_tri {n h} (R C : Fin h ↪ Fin n) (k : ℕ) (hk : k ≤ h) (j : ℕ) :
    RookTheory.rookNumber (triB R C k) j = r k j := by
  apply Nat.cast_injective (R := ℝ)
  rw [← eval_ind]
  induction k generalizing j with
  | zero =>
    rw [eval_zero]
    by_cases e : j = 0 <;> simp [r, e, eq_comm]
  | succ k ih =>
    rw [eval_succ R C (by omega)]
    cases j with
    | zero =>
      simp [r, evalT]
    | succ j =>
      have term (i : ℕ) : ((if i = j + 1 then (1 : ℝ) else 0) + (k + 1 - i : ℕ) * (if i + 1 = j +
          1 then 1 else 0)) = (if i = j + 1 then 1 else 0) + (k + 1 - j : ℕ) * (if i =
          j then 1 else 0) := by
        by_cases e : i = j <;> simp [e]
      simp_rw [term]
      unfold evalT
      rw [sum_add_distrib, ← mul_sum]
      change evalT R C k (fun i ↦ if i = j + 1 then 1 else 0) + (k + 1 - j : ℕ) *
          evalT R C k (fun i ↦ if i = j then 1 else 0) = _
      rw [ih (by omega), ih (by omega), r, Nat.cast_add, Nat.cast_mul]

private lemma signed_fact {n h} (R C : Fin h ↪ Fin n) (k : ℕ) (hk : k ≤ h) (m : ℕ) (fit : k ≤ m) :
    evalT R C k (fun i ↦ (-1 : ℝ) ^ i * (m - i).factorial) = ((m - k : ℕ) : ℝ) ^ k *
        (m - k).factorial := by
  induction k generalizing m with
  | zero =>
    simp [eval_zero]
  | succ k ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [eval_succ R C (by omega)]
    let f (i : ℕ) := (-1 : ℝ) ^ i * (u - i).factorial
    have e (i : ℕ) (hi : i ≤ k) : (-1 : ℝ) ^ i * (u + 1 - i).factorial + (k + 1 - i : ℕ) *
        ((-1 : ℝ) ^ (i + 1) * (u + 1 - (i + 1)).factorial) = ((u - k : ℕ) : ℝ) * f i := by
      rw [show u + 1 - i = (u - i) + 1 by omega, Nat.factorial_succ]
      dsimp [f]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (show i ≤ u by omega), Nat.cast_sub (show i ≤ k + 1 by omega),
        Nat.cast_sub (show k ≤ u by omega), Nat.cast_add, Nat.cast_one]
      ring
    rw [eval_congr R C (by omega) e]
    unfold evalT
    rw [← mul_sum]
    change _ * evalT R C k f = _
    unfold f
    rw [ih (by omega) _ (by omega), Nat.succ_sub_succ_eq_sub, pow_succ]
    ring

private lemma corner_bd {n k} (hk : k ≤ n) (b : Bool) {s} (hs : s ∈ places (corner n k b)) :
    s.card ≤ k := by
  rw [corner_tri hk b] at hs
  exact tri_bd _ _ le_rfl hs

private lemma corner_rook {n k} (hk : k ≤ n) (b : Bool) (j) :
    RookTheory.rookNumber (corner n k b) j = r k j := by
  rw [corner_tri hk b, rook_tri _ _ _ le_rfl]

private lemma corner_fact {n k} (hk : k ≤ n) (b : Bool) {m} (hm : k ≤ m) :
    (∑ s ∈ places (corner n k b), (-1 : ℝ) ^ s.card * (m - s.card).factorial) =
    ((m - k : ℕ) : ℝ) ^ k * (m - k).factorial := by
  rw [corner_tri hk b]
  exact signed_fact _ _ _ le_rfl m hm

private lemma corner_sep {n k l} (kl : k + l ≤ n) :
    Disjoint ((corner n l false).image Prod.fst) ((corner n k true).image Prod.fst) ∧
    Disjoint ((corner n l false).image Prod.snd) ((corner n k true).image Prod.snd) := by
  constructor <;> apply disjoint_left.mpr <;> intro i hu hv <;> obtain ⟨⟨a, b⟩, ha, rfl⟩ :=
      mem_image.mp hu <;> obtain ⟨⟨c, d⟩, hc, eq⟩ :=
      mem_image.mp hv <;> simp only [corner, mem_filter, mem_univ, true_and, Bool.false_eq_true,
      ite_false, ite_true, Fin.val_rev] at ha hc <;> dsimp at eq <;> subst_vars <;> omega

private def countOne (n k : ℕ) : ℝ := ((n - k : ℕ) : ℝ) ^ k * (n - k).factorial

private lemma joint_count {n k l} (kl : k + l ≤ n) :
    (RookTheory.hitNumber (corner n l false ∪ corner n k true) 0 : ℝ) = ∑ j ∈ range (l + 1),
    (-1 : ℝ) ^ j * r l j * countOne (n - j) k := by
  rw [avoid_sum, sum_separate _ _ (corner_sep kl).1 (corner_sep kl).2 (fun i ↦ (-1 : ℝ) ^ i *
    (n - i).factorial)]
  have row (s) (hs : s ∈ places (corner n l false)) :
      (∑ t ∈ places (corner n k true), (-1 : ℝ) ^ (s.card + t.card) * (n - (s.card +
      t.card)).factorial) = (-1 : ℝ) ^ s.card * countOne (n - s.card) k := by
    simp_rw [pow_add, ← Nat.sub_sub, mul_assoc, ← mul_sum]
    rw [corner_fact (by omega) true (by have := corner_bd (by omega : l ≤ n) false hs; omega)]
    rfl
  rw [sum_congr rfl row, weighted _ l (fun s hs ↦ corner_bd (by omega) false hs) (fun j ↦
    (-1 : ℝ) ^ j * countOne (n - j) k)]
  apply sum_congr rfl
  intro j _
  rw [corner_rook (by omega)]
  ring

noncomputable section

private def mass (n k : ℕ) : ℝ := countOne n k / n.factorial

private def coeff (n l j : ℕ) : ℝ := (r l j : ℝ) / n.descFactorial j

private def joint (n k l : ℕ) : ℝ :=
    (RookTheory.hitNumber (corner n l false ∪ corner n k true) 0 : ℝ) / n.factorial

private lemma single_mass {n k} (fit : k ≤ n) (b : Bool) :
    (RookTheory.hitNumber (corner n k b) 0 : ℝ) / n.factorial = mass n k := by
  rw [avoid_sum, corner_fact fit b fit]
  rfl

private lemma div_fac {n j : ℕ} (le : j ≤ n) :
    (n.factorial : ℝ) = (n - j).factorial * (n.descFactorial j : ℝ) := by
  exact_mod_cast (Nat.factorial_mul_descFactorial le).symm

private lemma expansion {n k l} (kl : k + l ≤ n) :
    joint n k l = ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * coeff n l j * mass (n - j) k := by
  rw [joint, joint_count kl, sum_div]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [coeff, mass, div_fac (by omega : j ≤ n)]
  field_simp

private lemma marginal_exp {n l} (fit : l ≤ n) :
    mass n l = ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * coeff n l j := by
  rw [← single_mass fit false, avoid_sum, weighted _ l (fun s hs ↦ corner_bd fit false hs) (fun j ↦
    (-1 : ℝ) ^ j * (n - j).factorial), sum_div]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [corner_rook fit, coeff, div_fac (by omega : j ≤ n)]
  field_simp

private lemma correction {n k l : ℕ} (fit : k + l ≤ n) :
    (n : ℝ) * (joint n k l - mass n k * mass n l) = ∑ j ∈ range (l + 1), (-1 : ℝ) ^ j *
    coeff n l j * (n * (mass (n - j) k - mass n k)) := by
  rw [expansion fit, marginal_exp (by omega : l ≤ n), mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  ring
/-! ## Bounds for the staircase coefficients -/

private def tri (k : ℕ) : ℝ := (k : ℝ) * (k + 1) / 2

private lemma tri_s (k : ℕ) : tri (k + 1) = tri k + (k + 1 : ℝ) := by
  unfold tri
  push_cast
  ring

private lemma pow_lower {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (j : ℕ) :
    x ^ (j + 1) + (j + 1 : ℝ) * d * x ^ j ≤ (x + d) ^ (j + 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    rw [pow_succ (x + d) (j + 1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (add_nonneg hx hd))
    push_cast
    simp only [pow_succ]
    nlinarith only [show 0 ≤ (j + 1 : ℝ) * d ^ 2 * x ^ j by positivity]

private lemma r_upper (k j : ℕ) : (r k j : ℝ) * j.factorial ≤ tri k ^ j := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [r, tri]
  | succ k ih =>
    cases j with
    | zero =>
      simp [r0]
    | succ j =>
      have h : ((k + 1 - j : ℕ) : ℝ) ≤ k + 1 := by
        exact_mod_cast Nat.sub_le (k + 1) j
      rw [r, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, tri_s]
      apply le_trans _ (pow_lower (x := tri k) (by unfold tri; positivity) (d := k +
          1) (by positivity) j)
      have a := ih (j + 1)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at a
      have b := mul_le_mul_of_nonneg_left (ih j) (show 0 ≤ (j + 1 : ℝ) * (k + 1) by positivity)
      have c := mul_le_mul_of_nonneg_right h (show 0 ≤ (j + 1 : ℝ) * (r k j : ℝ) *
          j.factorial by positivity)
      nlinarith only [a, b, c]
-- Matchings consisting of disjoint pairs give the leading lower bound; the recurrence
-- below establishes it directly in falling-factorial form.

private lemma r_lower (k j : ℕ) : (k + 1).descFactorial (2 * j) ≤ 2 ^ j * j.factorial * r k j := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero =>
      decide
    | succ j =>
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 1 < 2 * (j + 1))]
      omega
  | succ k ih =>
    cases j with
    | zero =>
      simp [r0]
    | succ j =>
      by_cases fit : 2 * (j + 1) ≤ k + 2
      · have e : (k + 2).descFactorial (2 * (j + 1)) = (k + 1).descFactorial (2 * (j + 1)) + (2 *
            j + 2) * (k + 1 - 2 * j) * (k + 1).descFactorial (2 * j) := by
          rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.succ_descFactorial_succ (k + 1),
            Nat.descFactorial_succ (k + 1) (2 * j + 1), Nat.descFactorial_succ (k + 1) (2 * j)]
          rw [show k + 1 + 1 = (k + 1 - (2 * j + 1)) + (2 * j + 2) by omega]
          ring
        rw [e, r]
        apply (add_le_add (ih (j + 1)) (Nat.mul_le_mul_left _ (ih j))).trans
        have l := Nat.sub_le_sub_left (show j ≤ 2 * j by omega) (k + 1)
        rw [pow_succ, Nat.factorial_succ]
        nlinarith only [Nat.mul_le_mul_right (2 * (j + 1) * 2 ^ j * j.factorial * r k j) l]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k + 2 < 2 * (j + 1))]
        omega

private def scale (n : ℕ) := Real.sqrt n

private lemma sq_scale (n) : scale n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)

private lemma scale_inf : Tendsto scale atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma scale_small {k : ℕ → ℕ} {a : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) /
    scale n) atTop (𝓝 a)) : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0) := by
  have h := hk.mul (tendsto_inv_atTop_zero.comp scale_inf)
  rw [mul_zero] at h
  apply h.congr
  intro n
  change _ / scale n * (scale n)⁻¹ = _
  rw [← sq_scale n]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private lemma tri_lim {k : ℕ → ℕ} {a : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ tri (k n) / n) atTop (𝓝 (a ^ 2 / 2)) := by
  have h := (hk.mul (hk.add (tendsto_inv_atTop_zero.comp scale_inf))).div_const 2
  rw [add_zero, ← sq] at h
  apply h.congr
  intro n
  unfold tri
  rw [← sq_scale n]
  dsimp only [Function.comp_apply]
  ring

private lemma desc_lim (j : ℕ) : Tendsto (fun n : ℕ ↦ (n.descFactorial j : ℝ) / (n : ℝ) ^ j) atTop
    (𝓝 1) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have v := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a :=
        (j : ℝ)) tendsto_natCast_atTop_atTop)
    have b := ih.mul v
    rw [sub_zero, mul_one] at b
    apply b.congr'
    filter_upwards [eventually_ge_atTop j, eventually_gt_atTop 0] with n hn np
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    field_simp

private lemma coeff_lim {l : ℕ → ℕ} {b : ℝ} (h : Tendsto (fun n ↦ (l n : ℝ) / scale n) atTop (𝓝 b))
    (j : ℕ) : Tendsto (fun n ↦ coeff n (l n) j) atTop (𝓝 ((b ^ 2 / 2) ^ j / j.factorial)) := by
  have v := tendsto_inv_atTop_zero.comp scale_inf
  have low : Tendsto (fun n ↦ ((l n + 2 - 2 * j : ℕ) : ℝ) / scale n) atTop (𝓝 b) := by
    have g := h.sub (v.const_mul (2 * j : ℝ))
    have u := h.add (v.const_mul 2)
    norm_num at g u
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' g u _ _ <;>
        filter_upwards [eventually_gt_atTop 0] with n np <;> have sp : 0 < scale n :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr np)
    · have t : l n ≤ (l n + 2 - 2 * j) + 2 * j := by
        omega
      have c : (l n : ℝ) ≤ ((l n + 2 - 2 * j : ℕ) : ℝ) + 2 * j := by
        exact_mod_cast t
      field_simp
      linarith
    · have t := Nat.sub_le (l n + 2) (2 * j)
      field_simp
      exact_mod_cast t
  have a := ((low.pow (2 * j)).div_const ((2 : ℝ) ^ j * j.factorial))
  have c := ((tri_lim h).pow j).div_const (j.factorial : ℝ)
  have shape : b ^ (2 * j) / ((2 : ℝ) ^ j * j.factorial) = (b ^ 2 / 2) ^ j / j.factorial := by
    rw [pow_mul, div_pow]
    ring
  rw [shape] at a
  have z : Tendsto (fun n ↦ (r (l n) j : ℝ) / (n : ℝ) ^ j) atTop (𝓝 ((b ^ 2 / 2) ^ j /
      j.factorial)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a c _ _ <;>
        filter_upwards [eventually_gt_atTop 0] with n np <;> have pos : (0 : ℝ) < n :=
        Nat.cast_pos.mpr np
    · rw [div_pow, pow_mul (scale n), sq_scale]
      have h1 := (Nat.pow_sub_le_descFactorial (l n + 1) (2 * j)).trans (r_lower (l n) j)
      have h2 : (((l n + 2 - 2 * j : ℕ) : ℝ) ^ (2 * j)) ≤ 2 ^ j * (j.factorial : ℝ) *
          r (l n) j := by
        exact_mod_cast h1
      rw [div_right_comm, div_le_div_iff_of_pos_right (pow_pos pos _), div_le_iff₀ (by positivity)]
      nlinarith only [h2]
    · rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have u := r_upper (l n) j
      nlinarith only [mul_le_mul_of_nonneg_right u (pow_nonneg pos.le j)]
  have d := z.div (desc_lim j) one_ne_zero
  rw [div_one] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with n np
  unfold coeff
  dsimp
  field_simp

/-! ## The effect of deleting rows and columns -/

private def factor (n k i : ℕ) : ℝ := (n - k : ℝ) / (n - i : ℝ)

private lemma desc_prod (n k : ℕ) (fit : k ≤ n) :
    (n.descFactorial k : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n), ih (by omega),
      prod_range_succ, mul_comm]

private lemma mass_prod {n k : ℕ} (fit : k ≤ n) : mass n k = ∏ i ∈ range k, factor n k i := by
  unfold mass countOne factor
  rw [div_fac fit, Nat.cast_sub fit, prod_div_distrib, prod_const, card_range, ← desc_prod n k fit]
  field_simp

private lemma sum_triangle (k : ℕ) : (∑ i ∈ range k, ((k : ℝ) - i)) = tri k := by
  induction k with
  | zero =>
    simp [tri]
  | succ k ih =>
    rw [sum_range_succ, tri_s]
    push_cast
    have e (i : ℕ) : (k + 1 : ℝ) - i = ((k : ℝ) - i) + 1 := by
      ring
    simp_rw [e, sum_add_distrib, ih]
    simp
    ring

private lemma factor_pos {n k i : ℕ} (fit : k < n) (h : i < k) : 0 < factor n k i := by
  unfold factor
  exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr fit)) (sub_pos.mpr (Nat.cast_lt.mpr (h.trans fit)))

private lemma mass_bounds {n k : ℕ} (h : k < n) :
    Real.exp (-tri k / (n - k : ℝ)) ≤ mass n k ∧ mass n k ≤ Real.exp (-tri k / n) := by
  have nk : (k : ℝ) < n := Nat.cast_lt.mpr h
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mass_prod h.le]
  have pos := prod_pos (s := range k) (fun i hi ↦ factor_pos h (mem_range.mp hi))
  rw [← Real.le_log_iff_exp_le pos, ← Real.log_le_iff_le_exp pos, Real.log_prod (fun i hi ↦
    (factor_pos h (mem_range.mp hi)).ne'), ← sum_triangle, ← sum_neg_distrib, sum_div, sum_div]
  constructor <;> apply sum_le_sum <;> intro i hi <;> have lt := mem_range.mp hi <;> have ik :
      (i : ℝ) < k := Nat.cast_lt.mpr lt
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (factor_pos h lt))
    unfold factor
    rw [inv_div]
    apply le_of_eq
    field_simp
    ring
  · apply (Real.log_le_sub_one_of_pos (factor_pos h lt)).trans
    have e : factor n k i - 1 = -((k : ℝ) - i) / (n - i : ℝ) := by
      have den : 0 < (n : ℝ) - i := by
        linarith
      unfold factor
      field_simp
      ring
    rw [e, neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by linarith) (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma fits {k l : ℕ → ℕ} (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 0))
    (hl : Tendsto (fun n ↦ (l n : ℝ) / n) atTop (𝓝 0)) : ∀ᶠ n in atTop, 2 * (k n + l n) < n := by
  have u := hk.add hl
  rw [add_zero] at u
  filter_upwards [u.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop 0] with n hn np
  rw [← add_div, div_lt_iff₀ (Nat.cast_pos.mpr np)] at hn
  exact_mod_cast (by linarith : 2 * ((k n : ℝ) + l n) < n)

private lemma mass_lim {k : ℕ → ℕ} {a : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ mass n (k n)) atTop (𝓝 (Real.exp (-a ^ 2 / 2))) := by
  have t := (tri_lim h).neg
  have low := t.div ((tendsto_const_nhds (x := (1 : ℝ))).sub (scale_small h)) (by norm_num)
  rw [sub_zero, div_one] at low
  rw [neg_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (Real.continuous_exp.continuousAt.tendsto.comp low)
      (Real.continuous_exp.continuousAt.tendsto.comp t) _ _ <;>
      filter_upwards [fits (scale_small h) (scale_small h)] with n fit
  · apply le_trans _ (mass_bounds (by omega : k n < n)).1
    apply le_of_eq
    apply congrArg Real.exp
    change - (tri (k n) / n) / (1 - (k n : ℝ) / n) = _
    have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show 1 - (k n : ℝ) / n = (n - k n : ℝ) / n by field_simp]
    field_simp
  · exact (mass_bounds (by omega : k n < n)).2.trans_eq (by simp [neg_div])

private def d (n k j i : ℕ) : ℝ := j * ((k : ℝ) - i) / (((n : ℝ) - k) * ((n : ℝ) - j - i))

private def total (n k j) := ∑ i ∈ range k, d n k j i

private def loss (n k j) := 1 - ∏ i ∈ range k, (1 - d n k j i)
-- Compare the same row factor in the original square and in the reduced square.

private lemma ratio_row {n k j i : ℕ} (fit : k + j < n) (lt : i < k) :
    factor (n - j) k i = factor n k i * (1 - d n k j i) := by
  have hj : j ≤ n := by
    omega
  have a : (k : ℝ) + j < n := by
    exact_mod_cast fit
  have b : (i : ℝ) < k := Nat.cast_lt.mpr lt
  have den1 : 0 < (n : ℝ) - i := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have den2 : 0 < (n : ℝ) - k := by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have den3 : 0 < (n : ℝ) - j - i := by
    linarith
  unfold factor d
  rw [Nat.cast_sub hj]
  field_simp
  ring

private lemma delta_ok {n k j i : ℕ} (fit : k + j < n) (lt : i < k) :
    0 ≤ d n k j i ∧ d n k j i ≤ 1 := by
  have a : (k : ℝ) + j < n := by
    exact_mod_cast fit
  have b : (i : ℝ) < k := Nat.cast_lt.mpr lt
  constructor
  · unfold d
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (mul_nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith))
  · have p := factor_pos (by omega : k < n - j) lt
    rw [ratio_row fit lt] at p
    have l := factor_pos (by omega : k < n) lt
    by_contra! no
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos l.le (by linarith : 1 - d n k j i ≤ 0), p]

private lemma mass_change {n k j : ℕ} (fit : k + j < n) :
    mass (n - j) k - mass n k = -(mass n k) * loss n k j := by
  unfold loss
  rw [mass_prod (by omega : k ≤ n - j), mass_prod (by omega : k ≤ n), prod_congr rfl (fun i hi ↦
    ratio_row fit (mem_range.mp hi)), prod_mul_distrib]
  ring

private lemma sieve {ι : Type*} (s : Finset ι) (u : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    let v := 1 - ∏ i ∈ s, (1 - u i)
    let S := ∑ i ∈ s, u i
    0 ≤ v ∧ v ≤ S ∧ S - v ≤ S ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have ⟨xp, xl⟩ := h x (mem_insert_self ..)
    have sub (i) (hi : i ∈ s) := h i (mem_insert_of_mem hi)
    obtain ⟨vp, vl, err⟩ := ih sub
    dsimp only at *
    rw [sum_insert hx, prod_insert hx]
    let v := 1 - ∏ i ∈ s, (1 - u i)
    let S := ∑ i ∈ s, u i
    change 0 ≤ v at vp
    change v ≤ S at vl
    change S - v ≤ S ^ 2 at err
    rw [show 1 - (1 - u x) * (∏ i ∈ s, (1 - u i)) = u x + (1 - u x) * v by dsimp [v]; ring]
    change _ ∧ _ ≤ u x + S ∧ _ ≤ (u x + S) ^ 2
    have sp := vp.trans vl
    refine ⟨add_nonneg xp (mul_nonneg (by linarith) vp), ?_, ?_⟩ <;> nlinarith only [vl, err,
        mul_nonneg xp vp, mul_nonneg xp (sub_nonneg.mpr vl), sq_nonneg (u x), mul_nonneg xp sp]

private lemma total_bounds {n k j : ℕ} (fit : k + j < n) :
    (j : ℝ) * tri k / n ^ 2 ≤ total n k j ∧ total n k j ≤ j * tri k / (n - k - j : ℝ) ^ 2 := by
  have a : (k : ℝ) + j < n := by
    exact_mod_cast fit
  have pos : 0 < (n : ℝ) - k - j := by
    linarith
  unfold total
  rw [← sum_triangle, mul_sum, sum_div, sum_div]
  constructor <;> apply sum_le_sum <;> intro i hi
  all_goals
    have b : (i : ℝ) ≤ k := Nat.cast_le.mpr (mem_range.mp hi).le
    have v : 0 < (n : ℝ) - k := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have w : 0 < (n : ℝ) - j - i := by linarith
  · apply div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr b)) (mul_pos v w)
    rw [sq]
    apply mul_le_mul _ _ w.le (Nat.cast_nonneg _ ) <;> linarith [Nat.cast_nonneg (α := ℝ) k,
        Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) i]
  · apply div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr b)) (pow_pos pos _)
    rw [sq]
    apply mul_le_mul _ _ pos.le v.le <;> linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma total_lim {k : ℕ → ℕ} {a : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 a))
    (j : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) * total n (k n) j) atTop (𝓝 (j * (a ^ 2 / 2))) := by
  have v : Tendsto (fun n : ℕ ↦ (j : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have sm := scale_small hk
  have lo := (tri_lim hk).const_mul (j : ℝ)
  have den := ((tendsto_const_nhds (x := (1 : ℝ))).sub sm).sub v
  have hi := lo.div (den.pow 2) (by norm_num)
  norm_num only [sub_zero, one_pow, div_one] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi _ _ <;>
      filter_upwards [fits sm v] with n hn <;> have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (total_bounds (by omega : k n + j < n)).1 p.le)
    apply le_of_eq
    field_simp
  · apply (mul_le_mul_of_nonneg_left (total_bounds (by omega : k n + j < n)).2 p.le).trans
    apply le_of_eq
    change _ = (_ * (_ / _)) / (1 - (k n : ℝ) / n - (j : ℝ) / n) ^ 2
    rw [show 1 - (k n : ℝ) / n - (j : ℝ) / n = (n - k n - j : ℝ) / n by field_simp]
    field_simp

private lemma loss_sieve {n k j : ℕ} (fit : k + j < n) :
    0 ≤ loss n k j ∧ loss n k j ≤ total n k j ∧ total n k j - loss n k j ≤ (total n k j) ^ 2 :=
    sieve (range k) (d n k j) (fun _ hi ↦ delta_ok fit (mem_range.mp hi))

private lemma change_lim {k : ℕ → ℕ} {a : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) /
    scale n) atTop (𝓝 a)) (j : ℕ) : Tendsto (fun n : ℕ ↦ (n :
    ℝ) * (mass (n - j) (k n) - mass n (k n))) atTop (𝓝 (-(Real.exp (-a ^ 2 / 2)) * (j * (a ^ 2 /
    2)))) := by
  have fit := fits (scale_small hk) (tendsto_const_nhds.div_atTop (a :=
      (j : ℝ)) tendsto_natCast_atTop_atTop)
  have v := total_lim hk j
  have e := (v.pow 2).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have lo := v.sub e
  rw [sub_zero] at lo
  have l : Tendsto (fun n : ℕ ↦ (n : ℝ) * loss n (k n) j) atTop (𝓝 (j * (a ^ 2 / 2))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo v _ _ <;> filter_upwards [fit] with n hn <;>
        have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    · obtain ⟨_, _, b⟩ := loss_sieve (by omega : k n + j < n)
      change _ - ((n : ℝ) * total n (k n) j) ^ 2 / n ≤ _
      rw [mul_pow, pow_two (n : ℝ), mul_assoc, mul_div_cancel_left₀ _ p.ne']
      nlinarith only [mul_le_mul_of_nonneg_left b p.le]
    · exact mul_le_mul_of_nonneg_left (loss_sieve (by omega : k n + j < n)).2.1 p.le
  apply ((mass_lim hk).neg.mul l).congr'
  filter_upwards [fit] with n hn
  rw [mass_change (by omega : k n + j < n)]
  ring

private lemma change_bd {n k j : ℕ} (hn : 2 * (k + j) < n) :
    ‖(n : ℝ) * (mass (n - j) k - mass n k)‖ ≤ 4 * j * (tri k / n) := by
  have fit : k + j < n := by
    omega
  have p : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have small : 2 * ((k : ℝ) + j) < n := by
    exact_mod_cast hn
  have mpos : 0 ≤ mass n k := by
    unfold mass countOne
    positivity
  have ml : mass n k ≤ 1 := (mass_bounds (by omega : k < n)).2.trans
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (by unfold tri; positivity)) p.le))
  have ⟨lp, lt, _⟩ := loss_sieve fit
  rw [mass_change fit, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg p.le,
    abs_of_nonneg mpos, abs_of_nonneg lp]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left lp ml).trans (lt.trans
      (total_bounds fit).2)) p.le).trans
  have ds : (n : ℝ) / 2 ≤ (n : ℝ) - k - j := by
    linarith
  have z := div_le_div_of_nonneg_left (show 0 ≤ (j : ℝ) * tri k by unfold tri; positivity)
      (show 0 < ((n : ℝ) / 2) ^ 2 by positivity) (pow_le_pow_left₀ (by positivity) ds 2)
  apply (mul_le_mul_of_nonneg_left z p.le).trans_eq
  field_simp
  ring

private lemma coeff_bd {n l j : ℕ} (hj : j ≤ l) (hn : 2 * l < n) :
    coeff n l j ≤ (2 * (tri l / n)) ^ j / j.factorial := by
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have le : (n : ℝ) / 2 ≤ ((n + 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ n + 1)]
    push_cast
    have e : 2 * (j : ℝ) < n := by
      exact_mod_cast (by omega : 2 * j < n)
    linarith
  have D : ((n : ℝ) / 2) ^ j ≤ n.descFactorial j :=
      (pow_le_pow_left₀ (by positivity) le j).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial n j)
  unfold coeff
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by positivity : 0 < (n : ℝ) /
      2) _) D).trans
  rw [show 2 * (tri l / n) = tri l / (n / 2 : ℝ) by ring, div_pow (tri l), div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  exact r_upper l j
/-! ## Summing the first dependence term -/

private def series (x : ℝ) (j : ℕ) := x ^ j / (j.factorial : ℝ)

private lemma series_sum (x : ℝ) : HasSum (series x) (Real.exp x) := by
  change HasSum (fun j : ℕ ↦ x ^ j / j.factorial) _
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma marked_sum (x : ℝ) : HasSum (fun j : ℕ ↦ j * series x j) (x * Real.exp x) := by
  let f (j : ℕ) := (j : ℝ) * series x j
  have h : HasSum (fun j ↦ f (j + 1)) (x * Real.exp x) := by
    apply ((series_sum x).mul_left x).congr_fun
    intro j
    unfold f series
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  simpa [f] using (hasSum_nat_add_iff 1).mp h

private def summand (n k l j : ℕ) :=
    (-1 : ℝ) ^ j * coeff n l j * ((n : ℝ) * (mass (n - j) k - mass n k))

private lemma cov_lim {k l : ℕ → ℕ} {a b : ℝ} (hk : Tendsto (fun n ↦ (k n : ℝ) /
    scale n) atTop (𝓝 a)) (hl : Tendsto (fun n ↦ (l n : ℝ) / scale n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (joint n (k n) (l n) - mass n (k n) *
        mass n (l n))) atTop (𝓝 ((a ^ 2 / 2) * (b ^ 2 / 2) * Real.exp (-(a ^ 2 / 2 + b ^ 2 /
        2)))) := by
  let A := a ^ 2 / 2
  let B := b ^ 2 / 2
  let g (j : ℕ) := (-A * Real.exp (-A)) * ((j : ℝ) * series (-B) j)
  let C := 2 * (B + 1)
  let H := 4 * (A + 1)
  have Cp : 0 ≤ C := by
    unfold C B
    positivity
  have dom := ((marked_sum C).summable.mul_left H)
  have point (j : ℕ) : Tendsto (fun n ↦ summand n (k n) (l n) j) atTop (𝓝 (g j)) := by
    unfold summand
    have v := ((coeff_lim hl j).const_mul ((-1 : ℝ) ^ j)).mul (change_lim hk j)
    have eq : g j = (-1 : ℝ) ^ j * ((b ^ 2 / 2) ^ j / j.factorial) *
        (-(Real.exp (-a ^ 2 / 2)) * (j * (a ^ 2 / 2))) := by
      unfold g series A B
      rw [neg_pow]
      simp only [neg_div]
      ring
    rw [eq]
    exact v
  have fit := fits (scale_small hk) (scale_small hl)
  have bound : ∀ᶠ n in atTop, ∀ j, ‖summand n (k n) (l n) j‖ ≤ H * ((j : ℝ) * series C j) := by
    filter_upwards [fit, (tri_lim hk).eventually_lt_const (show a ^ 2 / 2 < A +
        1 by dsimp [A]; linarith), (tri_lim hl).eventually_lt_const (show b ^ 2 / 2 < B +
        1 by dsimp [B]; linarith)] with n hn ha hb
    intro j
    by_cases le : j ≤ l n
    · unfold summand
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (by unfold coeff; positivity)]
      have c := coeff_bd le (by omega : 2 * l n < n)
      have e := change_bd (by omega : 2 * (k n + j) < n)
      have r : coeff n (l n) j ≤ series C j := by
        apply c.trans
        unfold series C
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (by unfold tri; positivity)
        linarith
      have u : 4 * (j : ℝ) * (tri (k n) / n) ≤ H * j := by
        dsimp [H]
        nlinarith only [mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg (α := ℝ) j)]
      apply (mul_le_mul r (e.trans u) (norm_nonneg _) (by unfold series; positivity)).trans_eq
      ring
    · have zero : summand n (k n) (l n) j = 0 := by
        simp [summand, coeff, r_hi (Nat.lt_of_not_ge le)]
      rw [zero, norm_zero]
      unfold H A series
      positivity
  have t := tendsto_tsum_of_dominated_convergence dom point bound
  have val := (marked_sum (-B)).mul_left (-A * Real.exp (-A))
  change HasSum g _ at val
  rw [val.tsum_eq] at t
  rw [show (a ^ 2 / 2) * (b ^ 2 / 2) * Real.exp (-(a ^ 2 / 2 + b ^ 2 / 2)) = (-A * Real.exp (-A)) *
    (-B * Real.exp (-B)) by dsimp [A, B]; rw [neg_add, Real.exp_add]; ring]
  apply t.congr'
  filter_upwards [fit] with n hn
  rw [correction (by omega : k n + l n ≤ n)]
  apply tsum_eq_sum
  intro j hj
  have gt : l n < j := by
    rw [mem_range] at hj
    omega
  simp [summand, coeff, r_hi gt]

/-! ## Mixed binomial moments -/

private abbrev agrees {n} (σ : perm n) (s : Board n) := ∀ p ∈ s, σ p.1 = p.2

private def cells {n} (b : Board n) (σ : perm n) := b.filter (fun p ↦ σ p.1 = p.2)

private def sized {n} (b : Board n) (i : ℕ) := (places b).filter (fun s ↦ s.card = i)

private lemma binomial_hits {n} (b : Board n) (σ : perm n) (i : ℕ) :
    (cells b σ).card.choose i = ∑ s ∈ sized b i, if agrees σ s then 1 else 0 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_powersetCard]
  congr 1
  ext s
  simp only [sized, mem_filter, mem_powersetCard, mem_powerset]
  constructor
  · rintro ⟨sub, sz⟩
    have ag : agrees σ s := fun p hp ↦ (mem_filter.mp (sub hp)).2
    refine ⟨⟨⟨sub.trans (filter_subset ..), ?_⟩, sz⟩, ag⟩
    constructor <;> apply card_image_of_injOn
    · intro x hx y hy e
      exact Prod.ext e ((ag x hx).symm.trans ((congrArg σ e).trans (ag y hy)))
    · intro x hx y hy e
      exact Prod.ext (σ.injective ((ag x hx).trans (e.trans (ag y hy).symm))) e
  · rintro ⟨⟨⟨sub, _⟩, sz⟩, ag⟩
    exact ⟨fun p hp ↦ mem_filter.mpr ⟨sub hp, ag p hp⟩, sz⟩
-- The extension bijection used inside RookTheory.hitPolynomial_eq_sum_rookNumber,
-- here applied after marking a specified number of hits in each of two corners.

private lemma extensions {n} {s : Board n} (h : valid s) :
    (univ.filter (fun σ : perm n ↦ agrees σ s)).card = (n - s.card).factorial := by
  obtain ⟨e, he⟩ := Perm.exists_extending_pair (fun p : s ↦ p.val.1) (fun p : s ↦ p.val.2)
    (Set.injOn_iff_injective.mp (card_image_iff.mp h.1))
    (Set.injOn_iff_injective.mp (card_image_iff.mp h.2))
  let rows := s.image Prod.fst
  calc
    _ = (permsOfFinset rowsᶜ).card := by
      apply card_equiv (Equiv.mulLeft e⁻¹)
      intro σ
      rw [mem_filter_univ, mem_perms_of_finset_iff]
      constructor
      · intro u x hx
        apply mem_compl.mpr
        rintro hm
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
        apply hx
        change e.symm (σ p.1) = p.1
        rw [u p hp, ← he ⟨p, hp⟩, e.symm_apply_apply]
      · intro u p hp
        have hm : p.1 ∈ rows := mem_image_of_mem _ hp
        have eq : e.symm (σ p.1) = p.1 := by
          by_contra no
          exact mem_compl.mp (u (x := p.1) no) hm
        exact (e.symm_apply_eq.mp eq).trans (he ⟨p, hp⟩)
    _ = _ := by
      rw [card_perms_of_finset, card_compl, Fintype.card_fin, h.1]

-- The base `RookTheory.hitNumber` groups permutations by this count.
/-- **Corner hits.** `hits σ k down` is the number of $i$ with $(i,\sigma(i))$ in `corner n k down`.

Source: defined here for the uniform permutation model of Frieze–Karoński, authors' PDF dated
14 December 2026, [§21.1, p. 481](https://www.math.cmu.edu/~af1p/Book.pdf#page=491). -/
@[expose] public def hits {n} (σ : Equiv.Perm (Fin n)) (k : ℕ) (down : Bool) :=
  ((corner n k down).filter (fun p ↦ σ p.1 = p.2)).card

-- The two corners use disjoint rows and columns, and each pair of rook placements extends in
-- (n-i-j)! ways; dividing the sum by n! gives the mixed binomial moment.
/-- **Mixed binomial moments of the two hit counts.** If $k+l\le n$, then for all $i$, $j$, the sum
over all permutations $\sigma$ of $n$ labels of $\binom{H_-}{i}\binom{H_+}{j}$ equals
$r_i(C_-)\,r_j(C_+)\,(n-i-j)!$, where $H_-$ is `hits σ k true`, $H_+$ is `hits σ l false`, and
$r_i(C_-)$, $r_j(C_+)$ are the numbers of placements of $i$ and $j$ nonattacking rooks in
`corner n k true` and `corner n l false`.

Source: derived here using `RookTheory.rookNumber` and permutation extension counts. -/
public theorem mixed_hits {n k l : ℕ} (fit : k + l ≤ n) (i j : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (hits σ k true).choose i * (hits σ l false).choose j) =
      RookTheory.rookNumber (corner n k true) i * RookTheory.rookNumber (corner n l false) j *
        (n - (i + j)).factorial := by
  classical
  let a := corner n k true
  let b := corner n l false
  change (∑ σ : perm n, (cells a σ).card.choose i * (cells b σ).card.choose j) = _
  simp_rw [binomial_hits, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2, s]
    rw [sum_comm]
  have e (s) (hs : s ∈ sized a i) (t) (ht : t ∈ sized b j) :
      (∑ σ : perm n, (if agrees σ s then 1 else 0) * (if agrees σ t then 1 else 0)) = (n - (i +
      j)).factorial := by
    obtain ⟨ps, si⟩ := mem_filter.mp hs
    obtain ⟨pt, tj⟩ := mem_filter.mp ht
    obtain ⟨sa, vs⟩ := mem_pl.mp ps
    obtain ⟨tb, vt⟩ := mem_pl.mp pt
    obtain ⟨dis, val⟩ := separation (corner_sep fit).1.symm (corner_sep fit).2.symm sa tb vs vt
    have f (σ : perm n) : (if agrees σ s then 1 else 0) * (if agrees σ t then 1 else 0) =
        if agrees σ (s ∪ t) then (1 : ℕ) else 0 := by
      have g : agrees σ (s ∪ t) ↔ agrees σ s ∧ agrees σ t := by
        constructor
        · intro u
          exact ⟨fun p hp ↦ u p (mem_union_left _ hp), fun p hp ↦ u p (mem_union_right _ hp)⟩
        · rintro ⟨x, y⟩ p hp
          exact (mem_union.mp hp).elim (x p) (y p)
      by_cases x : agrees σ s
      · by_cases y : agrees σ t
        · rw [ite_eq_left x, ite_eq_left y, ite_eq_left (g.mpr ⟨x, y⟩), one_mul]
        · rw [ite_eq_left x, ite_eq_right y, ite_eq_right (fun e ↦ y (g.mp e).2), mul_zero]
      · rw [ite_eq_right x, ite_eq_right (fun e ↦ x (g.mp e).1), zero_mul]
    simp_rw [f]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, extensions val,
      card_union_of_disjoint dis, si, tj]
  rw [sum_congr rfl (fun s hs ↦ sum_congr rfl (fun t ht ↦ e s hs t ht))]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  change _ * (_ * _) = _ * _ * _
  rw [← mul_assoc]
  rfl

/-- **Deficit of the most extreme displacement in one direction.** For $n>0$, `deficit σ true`
$=\min_i\big((n-1-i)+\sigma(i)\big)=(n-1)-\max_i(i-\sigma(i))$, the deficit of the largest downward
displacement, and `deficit σ false` $=\min_i\big(i+(n-1-\sigma(i))\big)=(n-1)-\max_i(\sigma(i)-i)$.
For $n=0$ it is $0$.

Source: defined here for the uniform permutation model of Frieze–Karoński, authors' PDF dated
14 December 2026, [§21.1, p. 481](https://www.math.cmu.edu/~af1p/Book.pdf#page=491). -/
@[expose] public def deficit {n : ℕ} (σ : Equiv.Perm (Fin n)) (down : Bool) : ℕ :=
  if hn : 0 < n then univ.inf' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i : Fin n ↦
    if down then i.rev.val + (σ i).val else i.val + (σ i).rev.val) else 0

/-- **Uniform permutation probability.** All $n!$ labeled bijections have equal mass.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF dated
14 December 2026, [§21.1, p. 481](https://www.math.cmu.edu/~af1p/Book.pdf#page=491), model only. -/
@[expose] public def probability (n : ℕ) (q : Equiv.Perm (Fin n) → Prop) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Fin n) // q σ} : ℝ) / n.factorial

private lemma le_gap {n k} (fit : k ≤ n) (σ : perm n) (b : Bool) : k ≤ deficit σ b ↔
    ∀ i, k ≤ (if b then i.rev.val + (σ i).val else i.val + (σ i).rev.val) := by
  by_cases p : 0 < n
  · rw [deficit, dite_eq_left p]
    let H : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, p⟩, mem_univ _⟩
    exact (Finset.le_inf'_iff H _).trans (by simp only [mem_univ, true_implies])
  · obtain rfl : k = 0 := by
      omega
    simp

private lemma avoids {n k} (fit : k ≤ n) (σ : perm n) (b : Bool) :
    k ≤ deficit σ b ↔ ∀ i, (i, σ i) ∉ corner n k b := by
  rw [le_gap fit]
  cases b <;> simp [corner]

private lemma empty_hits {n} (b : Board n) (σ : perm n) :
    (cells b σ).card = 0 ↔ ∀ i, (i, σ i) ∉ b := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro e i h
    exact e (i, σ i) (mem_filter.mpr ⟨h, rfl⟩)
  · rintro e ⟨i, j⟩ h
    obtain ⟨v, w⟩ := mem_filter.mp h
    change σ i = j at w
    subst j
    exact e i v

private lemma pr_hit {n} (b : Board n) (q : perm n → Prop) (e : ∀ σ, q σ ↔ ∀ i, (i, σ i) ∉ b) :
    probability n q = (RookTheory.hitNumber b 0 : ℝ) / n.factorial := by
  classical
  unfold probability
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  unfold RookTheory.hitNumber
  congr 1
  ext σ
  simpa only [cells, mem_filter, mem_univ, true_and] using (e σ).trans (empty_hits b σ).symm

private lemma pr_one {n k} (fit : k ≤ n) (b : Bool) :
    probability n (fun σ ↦ k ≤ deficit σ b) = mass n k :=
    (pr_hit _ _ (fun σ ↦ avoids fit σ b)).trans (single_mass fit b)

private lemma pr_two {n k l} (fit : k + l ≤ n) :
    probability n (fun σ ↦ k ≤ deficit σ true ∧ l ≤ deficit σ false) = joint n k l := by
  apply pr_hit
  intro σ
  rw [avoids (by omega : k ≤ n), avoids (by omega : l ≤ n)]
  simp only [mem_union, not_or, forall_and]
  tauto

/-- **Rook numbers of a displacement corner.** For $j\le k\le n$, the number of ways to place $j$
nonattacking rooks in `corner n k b` is the second-kind Stirling number $S(k+1,k+1-j)$.

Source: derived here by adjoining one row to the triangular board. -/
public theorem staircase_rooks {n k j} (fit : k ≤ n) (small : j ≤ k) (b : Bool) :
    RookTheory.rookNumber (corner n k b) j = Nat.stirlingSecond (k + 1) (k + 1 - j) :=
  (corner_rook fit b j).trans (r_stir small)

-- The threshold zero has probability one.
/-- **Exact one-corner survival.** For $k\le n$, the probability that a uniform permutation $\sigma$
of $n$ labels has `k ≤ deficit σ b` is $(n-k)^k/(n)_k$, where $(n)_k$ is the falling factorial.

Source: derived here from the rook avoidance identity for a staircase. -/
public theorem one_corner {n k : ℕ} (fit : k ≤ n) (b : Bool) :
    probability n (fun σ ↦ k ≤ deficit σ b) = ((n - k : ℕ) : ℝ) ^ k / n.descFactorial k := by
  rw [pr_one fit b, mass, countOne, div_fac fit]
  field_simp

-- Marking j hits in the opposite corner reduces the available square to size n - j but leaves the
-- first staircase intact; inclusion-exclusion uses the actual board rook numbers.
/-- **Exact two-corner survival.** If $k+l\le n$, then for a uniform permutation $\sigma$ of $n$
labels, $\Pr(k\le D_-,\ l\le D_+)=\frac{1}{n!}\sum_{j=0}^{l}(-1)^j\,r_j(C_+)\,(n-j-k)^k\,(n-j-k)!$,
where $D_-$ is `deficit σ true`, $D_+$ is `deficit σ false`, and $r_j(C_+)$ is the number of
placements of $j$ nonattacking rooks in `corner n l false`.

Source: derived here using `RookTheory.hitNumber_zero_eq_sum`. -/
public theorem two_corners {n k l : ℕ} (fit : k + l ≤ n) :
    probability n (fun σ ↦ k ≤ deficit σ true ∧ l ≤ deficit σ false) =
      (∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * RookTheory.rookNumber (corner n l false) j *
        (((n - j - k : ℕ) : ℝ) ^ k * (n - j - k).factorial)) / n.factorial := by
  rw [pr_two fit, joint, joint_count fit]
  simp only [corner_rook (by omega : l ≤ n), countOne]

private lemma pr_one_lim {k : ℕ → ℕ} {a : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 a))
    (b : Bool) :
    Tendsto (fun n ↦ probability n (fun σ ↦ k n ≤ deficit σ b)) atTop (𝓝 (Real.exp (-a ^ 2 /
        2))) := by
  apply (mass_lim h).congr'
  filter_upwards [fits (scale_small h) (scale_small h)] with n hn
  exact (pr_one (by omega) b).symm

/-- **Rayleigh law for each extreme.** For a uniform permutation $\sigma$ of $n$ labels, if
$k(n)/\sqrt n\to a$, then the probability that `k n ≤ deficit σ b` tends to $e^{-a^2/2}$, for either
value of `b`.

Source: derived here by bounding the logarithm of the exact one-corner product. -/
public theorem marginal_limit {k : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) (b : Bool) :
    Tendsto (fun n ↦ probability n (fun σ ↦ k n ≤ deficit σ b)) atTop (𝓝 (Real.exp (-a ^ 2 / 2))) :=
  pr_one_lim h b

/-- **Dependence remaining between opposite extremes.** For a uniform permutation $\sigma$ of $n$
labels, write $D_-$ for `deficit σ true` and $D_+$ for `deficit σ false`. If $k(n)/\sqrt n\to a$ and
$l(n)/\sqrt n\to b$, let $\lambda=a^2/2$, $\mu=b^2/2$ and $Q_n=\Pr(k(n)\le D_-,\ l(n)\le D_+)$. Then
$Q_n\to e^{-\lambda-\mu}$ and
$n\big(Q_n-\Pr(k(n)\le D_-)\Pr(l(n)\le D_+)\big)\to\lambda\mu e^{-\lambda-\mu}$.

Source: derived here by deleting the marked rows and columns and summing the change
in the one-corner product with a summable factorial bound. -/
public theorem joint_limits {k l : ℕ → ℕ} {a b : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a))
    (hl : Tendsto (fun n ↦ (l n : ℝ) / Real.sqrt n) atTop (𝓝 b)) :
    let A := a ^ 2 / 2
    let B := b ^ 2 / 2
    let Q (n : ℕ) := probability n (fun σ ↦ k n ≤ deficit σ true ∧ l n ≤ deficit σ false)
    Tendsto Q atTop (𝓝 (Real.exp (-(A + B)))) ∧
      Tendsto (fun n : ℕ ↦ n * (Q n - probability n (fun σ ↦ k n ≤ deficit σ true) *
        probability n (fun σ ↦ l n ≤ deficit σ false)))
        atTop (𝓝 (A * B * Real.exp (-(A + B)))) := by
  dsimp only
  have fit := fits (scale_small hk) (scale_small hl)
  have lim := cov_lim hk hl
  have cov := lim.congr' (f₂ := fun n : ℕ ↦ (n : ℝ) * (probability n (fun σ ↦ k n ≤ deficit σ true ∧
      l n ≤ deficit σ false) - probability n (fun σ ↦ k n ≤ deficit σ true) * probability n (fun σ ↦
      l n ≤ deficit σ false))) (by filter_upwards [fit] with n hn; rw [pr_two (by omega),
      pr_one (by omega), pr_one (b := false) (by omega)])
  refine ⟨?_, cov⟩
  have diff := cov.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have v := diff.add ((marginal_limit hk true).mul (marginal_limit hl false))
  rw [zero_add, ← Real.exp_add] at v
  rw [show - (a ^ 2 / 2 + b ^ 2 / 2) = -a ^ 2 / 2 + -b ^ 2 / 2 by ring]
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

private lemma abs_event {n k : ℕ} (kn : k ≤ n - 1) (σ : perm n) :
    k ≤ n - 1 - (univ.sup (fun i : Fin n ↦ Nat.dist i.val (σ i).val)) ↔ k ≤ deficit σ true ∧ k ≤
        deficit σ false := by
  have cap : univ.sup (fun i : Fin n ↦ Nat.dist i.val (σ i).val) ≤ n - 1 := by
    apply Finset.sup_le
    intro i _
    have a := i.isLt
    have b := (σ i).isLt
    unfold Nat.dist
    omega
  rw [show (k ≤ n - 1 - (univ.sup (fun i : Fin n ↦ Nat.dist i.val (σ i).val))) ↔
    (univ.sup (fun i : Fin n ↦ Nat.dist i.val (σ i).val) ≤ n - 1 - k) by omega, Finset.sup_le_iff,
    le_gap (by omega : k ≤ n), le_gap (by omega : k ≤ n)]
  simp only [mem_univ, true_implies, ite_true, Bool.false_eq_true, ite_false, ← forall_and,
    Fin.val_rev]
  apply forall_congr'
  intro i
  have a := i.isLt
  have b := (σ i).isLt
  unfold Nat.dist
  omega

-- The deficit of the largest absolute displacement from n - 1 is the smaller one-sided deficit.
/-- **Largest absolute displacement.** For a uniform permutation $\sigma$ of $n$ labels, if
$k(n)/\sqrt n\to a$, then $\Pr\big(k(n)\le n-1-\max_i|\sigma(i)-i|\big)\to e^{-a^2}$.

Source: derived here by taking equal widths in the joint survival law. -/
public theorem absolute_limit {k : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ probability n (fun σ ↦ k n ≤ n - 1 - univ.sup (fun i : Fin n ↦
        Nat.dist i.val (σ i).val))) atTop (𝓝 (Real.exp (-a ^ 2))) := by
  have v := (joint_limits h h).1
  rw [show - (a ^ 2 / 2 + a ^ 2 / 2) = -a ^ 2 by ring] at v
  apply v.congr'
  filter_upwards [fits (scale_small h) (scale_small h)] with n hn
  congr 1
  funext σ
  exact propext (abs_event (by omega) σ).symm

end
end MathlibExt.Probability.RandomPermutationExtremeDisplacements
