/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import MathlibExt.Probability.WignerSemicircle.Walk

import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Fintype.CardEmbedding
import MathlibExt.Combinatorics.NoncrossingPartition.Pairing

/-!
# Counting tree-type closed walks

For `m ≥ 1`, the closed walks `w : Fin (2m) → Fin n` that traverse each of their edges at least
twice and visit `m + 1` vertices are counted by `C_m · n (n - 1) ⋯ (n - m)`, where `C_m` is the
`m`-th Catalan number: up to relabelling their vertices, these walks are the depth-first walks of
the rooted plane trees with `m` edges, which correspond to the Dyck words of semilength `m`
(Anderson, Guionnet and Zeitouni, *An Introduction to Random Matrices*, §2.1.3, Lemma 2.1.6; Tao,
*Topics in Random Matrix Theory*, §2.3.4).

## Proof

The walks are read on `ℕ`: `v t` is the vertex at time `t`, extended periodically, so step `t`
goes from `v t` to `v (t + 1)`.

* Upper bound. Call step `t` an up-step if `v (t + 1)` is visited for the first time at `t + 1`
  (and `t + 1 < 2m`). The `m` up-steps traverse `m` distinct edges; as every edge is traversed at
  least twice and there are `2m` steps, every step traverses the edge of an up-step and every
  edge is traversed exactly twice. Hence every step moves between a vertex and its parent (the
  vertex from which it was first reached), so the depth changes by `±1` at every step; since the
  walk is closed and there are as many up-steps as other steps, every other step goes back to the
  parent. The up/down pattern is therefore a Dyck word of semilength `m`, and the walk is
  determined by this word and by its injective sequence of newly visited vertices.
* Lower bound. Conversely, a noncrossing perfect matching `f` of `{0, …, 2m - 1}` and an injection
  `ι : Fin (m + 1) ↪ Fin n` give the walk `ι ∘ c_f`, where `c_f 0 = 0`, an opener `t < f t` moves to
  a new label and a closer moves back to the vertex before its opener. Distinct pairs give
  distinct walks, and there are `C_m` noncrossing perfect matchings.
-/

namespace MathlibExt.Probability.WignerSemicircle.WalkCatalan

open Finset

/-! ### Walks indexed by `ℕ` -/

/-- The edge of step `t` of `v : ℕ → ℕ`, written with its smaller end first. -/
def edge (v : ℕ → ℕ) (t : ℕ) : ℕ × ℕ := (min (v t) (v (t + 1)), max (v t) (v (t + 1)))

theorem edge_eq_edge_iff {v : ℕ → ℕ} {s t : ℕ} :
    edge v s = edge v t ↔
      (v s = v t ∧ v (s + 1) = v (t + 1)) ∨ (v s = v (t + 1) ∧ v (s + 1) = v t) := by
  simp only [edge, Prod.mk.injEq]
  omega

/-- The first time at which `v` visits the vertex `v t`. -/
def first (v : ℕ → ℕ) (t : ℕ) : ℕ := Nat.find (⟨t, rfl⟩ : ∃ s, v s = v t)

theorem first_le (v : ℕ → ℕ) (t : ℕ) : first v t ≤ t := Nat.find_min' _ rfl

theorem first_congr {v : ℕ → ℕ} {s t : ℕ} (h : v s = v t) : first v s = first v t := by
  have hvt : v (first v t) = v t := Nat.find_spec (⟨t, rfl⟩ : ∃ r, v r = v t)
  have hvs : v (first v s) = v s := Nat.find_spec (⟨s, rfl⟩ : ∃ r, v r = v s)
  apply le_antisymm
  · exact Nat.find_min' _ (by rw [hvt, h])
  · exact Nat.find_min' _ (by rw [hvs, h])

theorem first_first (v : ℕ → ℕ) (t : ℕ) : first v (first v t) = first v t :=
  first_congr (Nat.find_spec (⟨t, rfl⟩ : ∃ s, v s = v t))

theorem first_eq_of_agree {v v' : ℕ → ℕ} {t : ℕ} (h : ∀ s ≤ t, v s = v' s) :
    first v t = first v' t := by
  have hvt' : v' (first v' t) = v' t := Nat.find_spec (⟨t, rfl⟩ : ∃ s, v' s = v' t)
  have hvt : v (first v t) = v t := Nat.find_spec (⟨t, rfl⟩ : ∃ s, v s = v t)
  apply le_antisymm
  · exact Nat.find_min' _ (by rw [h _ (first_le v' t), hvt', h t le_rfl])
  · exact Nat.find_min' _ (by rw [← h _ (first_le v t), hvt, h t le_rfl])

/-- Up-steps: the steps `t` with `t + 1 < k` whose endpoint is visited for the first time. -/
def ups (v : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (range k).filter fun t => t + 1 < k ∧ first v (t + 1) = t + 1

/-- The times `t < k` at which `v` visits a vertex for the first time. -/
def news (v : ℕ → ℕ) (k : ℕ) : Finset ℕ := (range k).filter fun t => first v t = t

theorem mem_ups {v : ℕ → ℕ} {k t : ℕ} : t ∈ ups v k ↔ t + 1 < k ∧ first v (t + 1) = t + 1 := by
  simp only [ups, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by have := h.1; omega, h⟩⟩

theorem ups_subset (v : ℕ → ℕ) (k : ℕ) : ups v k ⊆ range k := filter_subset _ _

theorem mem_news {v : ℕ → ℕ} {k t : ℕ} : t ∈ news v k ↔ t < k ∧ first v t = t := by
  simp only [news, mem_filter, mem_range]

theorem news_eq (v : ℕ → ℕ) {k : ℕ} (hk : 0 < k) :
    news v k = insert 0 ((ups v k).image (· + 1)) := by
  ext x
  simp only [news, ups, mem_insert, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨hx, hf⟩
    rcases x with _ | x
    · exact Or.inl rfl
    · exact Or.inr ⟨x, ⟨by omega, hx, hf⟩, rfl⟩
  · rintro (rfl | ⟨t, ⟨-, ht, hf⟩, rfl⟩)
    · exact ⟨hk, by have := first_le v 0; omega⟩
    · exact ⟨ht, hf⟩

theorem card_news (v : ℕ → ℕ) {k : ℕ} (hk : 0 < k) : (news v k).card = (ups v k).card + 1 := by
  rw [news_eq v hk, card_insert_of_notMem (by simp),
    card_image_of_injective _ (add_left_injective 1)]

/-! ### Tree-type walks -/

/-- A closed walk of length `2m` in which every edge is traversed at least twice and which visits
`m + 1` vertices. -/
structure IsTreeWalk (v : ℕ → ℕ) (m : ℕ) : Prop where
  closed : v (2 * m) = v 0
  mult : ∀ t < 2 * m, 2 ≤ ((range (2 * m)).filter fun s => edge v s = edge v t).card
  card : ((range (2 * m)).image v).card = m + 1

variable {v : ℕ → ℕ} {m : ℕ}

theorem card_ups (h : IsTreeWalk v m) (hm : 0 < m) : (ups v (2 * m)).card = m := by
  have h1 : (range (2 * m)).image v = (news v (2 * m)).image v := by
    ext x
    simp only [mem_image, mem_range, news, mem_filter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨first v t, ⟨lt_of_le_of_lt (first_le v t) ht, first_first v t⟩,
        Nat.find_spec (⟨t, rfl⟩ : ∃ s, v s = v t)⟩
    · rintro ⟨t, ⟨ht, -⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  have h2 : ((news v (2 * m)).image v).card = (news v (2 * m)).card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    simp only [mem_coe, mem_news] at ha hb
    rw [← ha.2, ← hb.2]
    exact first_congr hab
  have h3 := h.card
  rw [h1, h2, card_news v (by omega)] at h3
  omega

theorem ups_edge_inj {k u u' : ℕ} (hu : u ∈ ups v k) (hu' : u' ∈ ups v k)
    (h : edge v u = edge v u') : u = u' := by
  obtain ⟨-, hu⟩ := mem_ups.1 hu
  obtain ⟨-, hu'⟩ := mem_ups.1 hu'
  rcases edge_eq_edge_iff.1 h with ⟨-, h2⟩ | ⟨h1, h2⟩
  · have := first_congr h2
    omega
  · have e1 := first_congr h1
    have e2 := first_congr h2
    have := first_le v u
    have := first_le v u'
    omega

/-- If `s` has at most `2 #T` elements and each fibre of `f` over `T` has at least two elements,
then `f` maps `s` into `T` and each fibre over `T` has exactly two elements. -/
theorem fiber_two {ι β : Type*} [DecidableEq β] (s : Finset ι) (f : ι → β) (T : Finset β)
    (hT : ∀ b ∈ T, 2 ≤ (s.filter fun a => f a = b).card) (hcard : s.card ≤ 2 * T.card) :
    (∀ a ∈ s, f a ∈ T) ∧ ∀ b ∈ T, (s.filter fun a => f a = b).card = 2 := by
  have hA : (s.filter fun a => f a ∈ T).card = ∑ b ∈ T, (s.filter fun a => f a = b).card := by
    rw [card_eq_sum_card_fiberwise (f := f) (s := s.filter fun a => f a ∈ T) (t := T)
      (fun a ha => (mem_filter.1 ha).2)]
    refine sum_congr rfl fun b hb => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun a _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hb, h⟩
  have hle : 2 * T.card ≤ ∑ b ∈ T, (s.filter fun a => f a = b).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hT
  have hsub : s.filter (fun a => f a ∈ T) ⊆ s := filter_subset _ _
  have hAs : s.filter (fun a => f a ∈ T) = s :=
    eq_of_subset_of_card_le hsub (by rw [hA]; omega)
  rw [hAs] at hA
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [← hAs] at ha
    exact (mem_filter.1 ha).2
  · have heq : ∑ _b ∈ T, 2 = ∑ b ∈ T, (s.filter fun a => f a = b).card := by
      rw [sum_const, smul_eq_mul]
      omega
    intro b hb
    exact ((sum_eq_sum_iff_of_le hT).1 heq b hb).symm

theorem tree_structure (h : IsTreeWalk v m) (hm : 0 < m) {t : ℕ} (ht : t < 2 * m) :
    (∃ u ∈ ups v (2 * m), edge v t = edge v u) ∧
      ((range (2 * m)).filter fun s => edge v s = edge v t).card = 2 := by
  have hEU : ((ups v (2 * m)).image (edge v)).card = m := by
    rw [card_image_of_injOn (fun a ha b hb hab => ups_edge_inj ha hb hab), card_ups h hm]
  obtain ⟨h1, h2⟩ := fiber_two (range (2 * m)) (edge v) ((ups v (2 * m)).image (edge v))
    (fun b hb => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
      exact h.mult u (mem_range.1 (ups_subset v _ hu)))
    (by rw [card_range, hEU])
  obtain ⟨u, hu, hue⟩ := mem_image.1 (h1 t (mem_range.2 ht))
  exact ⟨⟨u, hu, hue.symm⟩, h2 _ (h1 t (mem_range.2 ht))⟩

/-! ### Depth -/

/-- The depth of the vertex `v t` in the tree of first visits: the root `v 0` has depth `0`, and
a vertex first reached at time `u > 0` has the depth of `v (u - 1)` plus one. -/
def dep (v : ℕ → ℕ) (t : ℕ) : ℕ :=
  if _h : first v t = 0 then 0 else dep v (first v t - 1) + 1
termination_by t
decreasing_by have := first_le v t; omega

theorem dep_eq (v : ℕ → ℕ) (t : ℕ) :
    dep v t = if first v t = 0 then 0 else dep v (first v t - 1) + 1 := by
  rw [dep.eq_1 v t]
  simp only [dite_eq_ite]

theorem dep_congr {s t : ℕ} (h : v s = v t) : dep v s = dep v t := by
  rw [dep_eq v s, dep_eq v t, first_congr h]

theorem dep_zero (v : ℕ → ℕ) : dep v 0 = 0 := by
  rw [dep_eq, ite_eq_left (by have := first_le v 0; omega)]

theorem dep_succ_of_new {u : ℕ} (hf : first v (u + 1) = u + 1) : dep v (u + 1) = dep v u + 1 := by
  rw [dep_eq v (u + 1), hf, ite_eq_right (Nat.succ_ne_zero u), Nat.add_sub_cancel]

theorem step_cases (h : IsTreeWalk v m) (hm : 0 < m) {t : ℕ} (ht : t < 2 * m) :
    dep v (t + 1) = dep v t + 1 ∨
      (dep v t = dep v (t + 1) + 1 ∧ v (t + 1) = v (first v t - 1)) := by
  obtain ⟨u, hu, he⟩ := (tree_structure h hm ht).1
  have hf : first v (u + 1) = u + 1 := (mem_ups.1 hu).2
  have hd := dep_succ_of_new hf
  rcases edge_eq_edge_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [dep_congr h2, dep_congr h1]
    exact hd
  · right
    refine ⟨?_, ?_⟩
    · rw [dep_congr h1, dep_congr h2]
      exact hd
    · rw [h2, first_congr h1, hf, Nat.add_sub_cancel]

theorem down_step (h : IsTreeWalk v m) (hm : 0 < m) {t : ℕ} (ht : t < 2 * m)
    (hu : t ∉ ups v (2 * m)) :
    dep v t = dep v (t + 1) + 1 ∧ v (t + 1) = v (first v t - 1) := by
  have hsub : ups v (2 * m) ⊆ range (2 * m) := ups_subset v _
  have tele : ∑ s ∈ range (2 * m), dep v (s + 1) = ∑ s ∈ range (2 * m), dep v s := by
    have h1 := sum_range_succ (dep v) (2 * m)
    have h2 := sum_range_succ' (dep v) (2 * m)
    rw [dep_congr h.closed] at h1
    omega
  have hA : ∑ s ∈ range (2 * m) \ ups v (2 * m), dep v (s + 1) +
      ∑ s ∈ ups v (2 * m), dep v (s + 1) = ∑ s ∈ range (2 * m), dep v (s + 1) := sum_sdiff hsub
  have hB : ∑ s ∈ range (2 * m) \ ups v (2 * m), dep v s +
      ∑ s ∈ ups v (2 * m), dep v s = ∑ s ∈ range (2 * m), dep v s := sum_sdiff hsub
  have hC : ∑ s ∈ ups v (2 * m), dep v (s + 1) =
      ∑ s ∈ ups v (2 * m), dep v s + (ups v (2 * m)).card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun s hs => dep_succ_of_new (mem_ups.1 hs).2
  have hR : (range (2 * m) \ ups v (2 * m)).card = (ups v (2 * m)).card := by
    rw [card_sdiff_of_subset hsub, card_range, card_ups h hm]
    omega
  have hD : ∑ s ∈ range (2 * m) \ ups v (2 * m), dep v s =
      ∑ s ∈ range (2 * m) \ ups v (2 * m), (dep v (s + 1) + 1) := by
    rw [sum_add_distrib, ← card_eq_sum_ones, hR]
    omega
  have hle : ∀ s ∈ range (2 * m) \ ups v (2 * m), dep v s ≤ dep v (s + 1) + 1 := by
    intro s hs
    rcases step_cases h hm (mem_range.1 (mem_sdiff.1 hs).1) with h' | ⟨h', -⟩ <;> omega
  have hmem : t ∈ range (2 * m) \ ups v (2 * m) := mem_sdiff.2 ⟨mem_range.2 ht, hu⟩
  have heq := (sum_eq_sum_iff_of_le hle).1 hD t hmem
  rcases step_cases h hm ht with h' | h'
  · omega
  · exact h'

/-! ### The up/down pattern is a Dyck word -/

/-- The up/down pattern of the first `k` steps of `v`. -/
def patt (v : ℕ → ℕ) (k : ℕ) : List DyckStep :=
  (List.range k).map fun t => if t ∈ ups v k then DyckStep.U else DyckStep.D

theorem card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    ((range (i + 1)).filter p).card = ((range i).filter p).card + if p i then 1 else 0 := by
  rw [card_filter, card_filter, sum_range_succ]

theorem count_map_range (g : ℕ → DyckStep) (a : DyckStep) (i : ℕ) :
    ((List.range i).map g).count a = ((range i).filter fun s => g s = a).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, card_filter_range_succ]
    simp [List.count_singleton]

theorem filter_pattU (s S : Finset ℕ) :
    (s.filter fun t => (if t ∈ S then DyckStep.U else DyckStep.D) = DyckStep.U) =
      s.filter fun t => t ∈ S := by
  refine filter_congr fun t _ => ?_
  by_cases h : t ∈ S <;> simp [h]

theorem filter_pattD (s S : Finset ℕ) :
    (s.filter fun t => (if t ∈ S then DyckStep.U else DyckStep.D) = DyckStep.D) =
      s.filter fun t => t ∉ S := by
  refine filter_congr fun t _ => ?_
  by_cases h : t ∈ S <;> simp [h]

theorem height (h : IsTreeWalk v m) (hm : 0 < m) : ∀ i ≤ 2 * m,
    dep v i + ((range i).filter fun s => s ∉ ups v (2 * m)).card =
      ((range i).filter fun s => s ∈ ups v (2 * m)).card := by
  intro i
  induction i with
  | zero => intro _; simp [dep_zero]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    rw [card_filter_range_succ, card_filter_range_succ]
    by_cases hu : i ∈ ups v (2 * m)
    · rw [ite_eq_right (not_not_intro hu), ite_eq_left hu, dep_succ_of_new (mem_ups.1 hu).2]
      omega
    · have := (down_step h hm (by omega) hu).1
      rw [ite_eq_left hu, ite_eq_right hu]
      omega

theorem exists_dyck (h : IsTreeWalk v m) (hm : 0 < m) :
    ∃ p : DyckWord, p.semilength = m ∧ p.toList = patt v (2 * m) := by
  have hcount : ∀ i ≤ 2 * m,
      ((patt v (2 * m)).take i).count DyckStep.U =
        ((range i).filter fun s => s ∈ ups v (2 * m)).card ∧
      ((patt v (2 * m)).take i).count DyckStep.D =
        ((range i).filter fun s => s ∉ ups v (2 * m)).card := by
    intro i hi
    rw [patt, ← List.map_take, List.take_range, min_eq_left hi, count_map_range,
      count_map_range, filter_pattU, filter_pattD]
    exact ⟨rfl, rfl⟩
  have hH := height h hm (2 * m) le_rfl
  rw [dep_congr h.closed, dep_zero] at hH
  have htot : ((range (2 * m)).filter fun s => s ∈ ups v (2 * m)).card +
      ((range (2 * m)).filter fun s => s ∉ ups v (2 * m)).card = 2 * m := by
    rw [card_filter_add_card_filter_not, card_range]
  have hlen : (patt v (2 * m)).length = 2 * m := by simp [patt]
  obtain ⟨hU, hD⟩ := hcount (2 * m) le_rfl
  rw [List.take_of_length_le hlen.le] at hU hD
  refine ⟨⟨patt v (2 * m), by rw [hU, hD]; omega, fun i => ?_⟩, ?_, rfl⟩
  · rcases le_total i (2 * m) with hi | hi
    · obtain ⟨h1, h2⟩ := hcount i hi
      rw [h1, h2]
      have := height h hm i hi
      omega
    · rw [List.take_of_length_le (by rw [hlen]; exact hi), hU, hD]
      omega
  · change (patt v (2 * m)).count DyckStep.U = m
    rw [hU]
    omega

theorem ups_eq_of_patt_eq {v v' : ℕ → ℕ} {k : ℕ} (h : patt v k = patt v' k) :
    ups v k = ups v' k := by
  ext t
  by_cases ht : t < k
  · have := congrArg (fun l => l[t]?) h
    simp only [patt, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.some.injEq] at this
    by_cases h1 : t ∈ ups v k <;> by_cases h2 : t ∈ ups v' k <;> simp_all
  · have h1 : t ∉ ups v k := fun h' => ht (mem_range.1 (ups_subset v k h'))
    have h2 : t ∉ ups v' k := fun h' => ht (mem_range.1 (ups_subset v' k h'))
    simp only [h1, h2]

/-- A tree-type walk is determined by its up-steps and the vertices it visits first. -/
theorem eq_of_agree {v' : ℕ → ℕ} (h : IsTreeWalk v m) (h' : IsTreeWalk v' m) (hm : 0 < m)
    (hups : ups v (2 * m) = ups v' (2 * m)) (hnew : ∀ x ∈ news v (2 * m), v x = v' x) :
    ∀ t < 2 * m, ∀ s ≤ t, v s = v' s := by
  intro t
  induction t with
  | zero =>
    intro _ s hs
    obtain rfl : s = 0 := by omega
    exact hnew 0 (mem_news.2 ⟨by omega, by have := first_le v 0; omega⟩)
  | succ t ih =>
    intro ht s hs
    have ih' := ih (by omega)
    rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
    · exact ih' s (by omega)
    obtain rfl : s = t + 1 := by omega
    by_cases hu : t ∈ ups v (2 * m)
    · exact hnew _ (mem_news.2 ⟨ht, (mem_ups.1 hu).2⟩)
    · have hu' : t ∉ ups v' (2 * m) := by rwa [← hups]
      rw [(down_step h hm (by omega) hu).2, (down_step h' hm (by omega) hu').2,
        ← first_eq_of_agree ih']
      exact ih' _ (by have := first_le v t; omega)

/-! ### Walks on `Fin n` -/

/-- A walk `w : Fin k → Fin n`, extended `k`-periodically to `ℕ`. -/
def extWalk {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) (t : ℕ) : ℕ :=
  w ⟨t % k, Nat.mod_lt _ hk⟩

theorem extWalk_lt {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) {t : ℕ} (ht : t < k) :
    extWalk hk w t = w ⟨t, ht⟩ := by
  simp [extWalk, Nat.mod_eq_of_lt ht]

theorem extWalk_self {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) :
    extWalk hk w k = extWalk hk w 0 := by
  simp [extWalk]

theorem val_finRotate {k : ℕ} (t : Fin k) : (finRotate k t : ℕ) = (t + 1) % k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := t.2; omega⟩
  by_cases h : t = Fin.last k'
  · subst h
    rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.mod_self]
  · have : (t : ℕ) < k' := Fin.val_lt_last h
    rw [coe_finRotate_of_ne_last h, Nat.mod_eq_of_lt (by omega)]

theorem walkEdge_eq {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) (t : Fin k) :
    walkEdge (fun s => (w s : ℕ)) t = edge (extWalk hk w) t := by
  have h1 : (w t : ℕ) = extWalk hk w t := (extWalk_lt hk w t.2).symm
  have h2 : (w (finRotate k t) : ℕ) = extWalk hk w (t + 1) := by
    simp only [extWalk]
    rw [show finRotate k t = ⟨(t + 1) % k, Nat.mod_lt _ hk⟩ from Fin.ext (val_finRotate t)]
  simp only [walkEdge, edge, h1, h2]

theorem card_filter_fin {k : ℕ} (Q : ℕ → Prop) [DecidablePred Q] :
    (univ.filter fun s : Fin k => Q s).card = ((range k).filter Q).card := by
  rw [card_filter, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun s => if Q s then 1 else 0) k

theorem edgeMult_eq {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) (t : Fin k) :
    edgeMult (fun s => (w s : ℕ)) (walkEdge (fun s => (w s : ℕ)) t) =
      ((range k).filter fun s => edge (extWalk hk w) s = edge (extWalk hk w) t).card := by
  unfold edgeMult
  simp only [walkEdge_eq hk]
  exact card_filter_fin (fun s => edge (extWalk hk w) s = edge (extWalk hk w) t)

theorem mult_iff {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) :
    (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ↔
      ∀ t < k, 2 ≤ ((range k).filter fun s => edge (extWalk hk w) s = edge (extWalk hk w) t).card
      := by
  constructor
  · intro H t ht
    have := H _ (mem_image_of_mem _ (mem_univ (⟨t, ht⟩ : Fin k)))
    rwa [edgeMult_eq hk] at this
  · intro H p hp
    obtain ⟨t, -, rfl⟩ := mem_image.1 hp
    rw [edgeMult_eq hk]
    exact H t t.2

theorem walkVertices_eq {k n : ℕ} (hk : 0 < k) (w : Fin k → Fin n) :
    walkVertices (fun t => (w t : ℕ)) = (range k).image (extWalk hk w) := by
  ext x
  simp only [walkVertices, mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.2, extWalk_lt hk w t.2⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, (extWalk_lt hk w ht).symm⟩

theorem treeWalk_iff {n : ℕ} (hk : 0 < 2 * m) (w : Fin (2 * m) → Fin n) :
    ((∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ∧
      (walkVertices (fun t => (w t : ℕ))).card = m + 1) ↔ IsTreeWalk (extWalk hk w) m := by
  rw [mult_iff hk w, walkVertices_eq hk w]
  exact ⟨fun h => ⟨extWalk_self hk w, h.1, h.2⟩, fun h => ⟨h.mult, h.card⟩⟩

/-! ### Upper bound -/

open Classical in
theorem fiber_le {n : ℕ} (hk : 0 < 2 * m) (hm : 0 < m) (l : List DyckStep) :
    (((univ : Finset (Fin (2 * m) → Fin n)).filter fun w => IsTreeWalk (extWalk hk w) m).filter
      fun w => patt (extWalk hk w) (2 * m) = l).card ≤ n.descFactorial (m + 1) := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin (2 * m) → Fin n), F =
      ((univ : Finset (Fin (2 * m) → Fin n)).filter fun w => IsTreeWalk (extWalk hk w) m).filter
        fun w => patt (extWalk hk w) (2 * m) = l := ⟨_, rfl⟩
  rw [← hF]
  rcases F.eq_empty_or_nonempty with hE | ⟨w₀, hw₀⟩
  · rw [hE, card_empty]
    exact Nat.zero_le _
  rw [hF, mem_filter, mem_filter] at hw₀
  obtain ⟨⟨-, hT₀⟩, hl₀⟩ := hw₀
  obtain ⟨G, hG⟩ : ∃ G, G = news (extWalk hk w₀) (2 * m) := ⟨_, rfl⟩
  have hGc : G.card = m + 1 := by rw [hG, card_news _ hk, card_ups hT₀ hm]
  have hmem : ∀ w ∈ F, IsTreeWalk (extWalk hk w) m ∧ news (extWalk hk w) (2 * m) = G := by
    intro w hw
    rw [hF, mem_filter, mem_filter] at hw
    refine ⟨hw.1.2, ?_⟩
    rw [hG, news_eq _ hk, news_eq _ hk, ups_eq_of_patt_eq (hw.2.trans hl₀.symm)]
  let Φ : (Fin (2 * m) → Fin n) → (G → Fin n) := fun w x => w ⟨x.1 % (2 * m), Nat.mod_lt _ hk⟩
  refine (card_le_card_of_injOn Φ (t := univ.filter fun g : G → Fin n => Function.Injective g)
    ?_ ?_).trans ?_
  · intro w hw
    obtain ⟨-, hnews⟩ := hmem w hw
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun x y hxy => Subtype.ext ?_⟩
    have hx : x.1 ∈ news (extWalk hk w) (2 * m) := by rw [hnews]; exact x.2
    have hy : y.1 ∈ news (extWalk hk w) (2 * m) := by rw [hnews]; exact y.2
    have hv : extWalk hk w x.1 = extWalk hk w y.1 := congrArg Fin.val hxy
    rw [mem_news] at hx hy
    rw [← hx.2, ← hy.2]
    exact first_congr hv
  · intro w hw w' hw' hΦ
    obtain ⟨hT, hnews⟩ := hmem w hw
    obtain ⟨hT', -⟩ := hmem w' hw'
    rw [mem_coe, hF, mem_filter] at hw hw'
    have hups := ups_eq_of_patt_eq (hw.2.trans hw'.2.symm)
    have hagree := eq_of_agree hT hT' hm hups (fun x hx => by
      have hxG : x ∈ G := by rw [← hnews]; exact hx
      exact congrArg Fin.val (congrFun hΦ ⟨x, hxG⟩))
    funext t
    apply Fin.ext
    have := hagree t t.2 t le_rfl
    rwa [extWalk_lt hk w t.2, extWalk_lt hk w' t.2] at this
  · rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hGc]

open Classical in
theorem upper (hm : 0 < m) (n : ℕ) (hk : 0 < 2 * m) :
    ((univ : Finset (Fin (2 * m) → Fin n)).filter fun w => IsTreeWalk (extWalk hk w) m).card ≤
      catalan m * n.descFactorial (m + 1) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (List DyckStep),
      S = (univ : Finset {p : DyckWord // p.semilength = m}).image fun p => p.1.toList :=
    ⟨_, rfl⟩
  have hSc : S.card = catalan m := by
    rw [hS, card_image_of_injective _ (fun a b hab => Subtype.ext (DyckWord.ext hab)), card_univ,
      DyckWord.card_dyckWord_semilength_eq_catalan]
  rw [card_eq_sum_card_fiberwise (f := fun w => patt (extWalk hk w) (2 * m)) (t := S) ?_]
  · calc _ ≤ ∑ _l ∈ S, n.descFactorial (m + 1) := sum_le_sum fun l _ => fiber_le hk hm l
      _ = _ := by rw [sum_const, smul_eq_mul, hSc]
  · intro w hw
    rw [mem_coe, mem_filter] at hw
    obtain ⟨p, hp, hpl⟩ := exists_dyck hw.2 hm
    rw [mem_coe, hS, mem_image]
    exact ⟨⟨p, hp⟩, mem_univ _, hpl⟩

/-! ### Lower bound: walks from noncrossing matchings -/

/-- The number of openers `s < f s` among the times `s < t`. -/
def N (f : ℕ → ℕ) (t : ℕ) : ℕ := ((range t).filter fun s => s < f s).card

theorem N_succ (f : ℕ → ℕ) (t : ℕ) : N f (t + 1) = N f t + if t < f t then 1 else 0 :=
  card_filter_range_succ _ t

/-- The canonical walk of a matching `f`: it starts at `0`; an opener `t < f t` moves to the
new label `N f (t + 1)`, and a closer `t` moves back to the vertex at time `f t`. -/
def cw (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if _h : t < f t then N f (t + 1) else cw f (f t)
termination_by t => t
decreasing_by omega

theorem cw_zero (f : ℕ → ℕ) : cw f 0 = 0 := by rw [cw]

theorem cw_up {f : ℕ → ℕ} {t : ℕ} (h : t < f t) : cw f (t + 1) = N f (t + 1) := by
  rw [cw, dite_eq_left h]

theorem cw_down {f : ℕ → ℕ} {t : ℕ} (h : ¬ t < f t) : cw f (t + 1) = cw f (f t) := by
  rw [cw, dite_eq_right h]

theorem cw_le (f : ℕ → ℕ) (t : ℕ) : cw f t ≤ N f t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · rw [cw_zero]
      exact Nat.zero_le _
    · by_cases h : t < f t
      · exact (cw_up h).le
      · rw [cw_down h]
        exact (ih (f t) (by omega)).trans
          (card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega))))

open NoncrossingPartition in
theorem N_two_mul {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) : N f (2 * m) = m := by
  have h1 : ((range (2 * m)).filter fun s => s < f s).card ≤
      ((range (2 * m)).filter fun s => ¬ s < f s).card := by
    refine card_le_card_of_injOn f (fun s hs => ?_) (fun a ha b hb hab => ?_)
    · rw [mem_coe, mem_filter, mem_range] at hs
      rw [mem_coe, mem_filter, mem_range, hf.invol s hs.1]
      exact ⟨hf.lt s hs.1, by omega⟩
    · rw [mem_coe, mem_filter, mem_range] at ha hb
      calc a = f (f a) := (hf.invol a ha.1).symm
        _ = f (f b) := by rw [hab]
        _ = b := hf.invol b hb.1
  have h2 : ((range (2 * m)).filter fun s => ¬ s < f s).card ≤
      ((range (2 * m)).filter fun s => s < f s).card := by
    refine card_le_card_of_injOn f (fun s hs => ?_) (fun a ha b hb hab => ?_)
    · rw [mem_coe, mem_filter, mem_range] at hs
      have hne := hf.ne s hs.1
      rw [mem_coe, mem_filter, mem_range, hf.invol s hs.1]
      exact ⟨hf.lt s hs.1, by omega⟩
    · rw [mem_coe, mem_filter, mem_range] at ha hb
      calc a = f (f a) := (hf.invol a ha.1).symm
        _ = f (f b) := by rw [hab]
        _ = b := hf.invol b hb.1
  have h3 : ((range (2 * m)).filter fun s => s < f s).card +
      ((range (2 * m)).filter fun s => ¬ s < f s).card = 2 * m := by
    rw [card_filter_add_card_filter_not, card_range]
  unfold N
  omega

open NoncrossingPartition in
/-- On an interval `[a, b)` closed under the matching, the canonical walk returns to its start. -/
theorem cw_closed {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) : ∀ b a, a ≤ b → b ≤ 2 * m →
    (∀ s, a ≤ s → s < b → a ≤ f s ∧ f s < b) → cw f b = cw f a := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hab hb hcl
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · rfl
    obtain ⟨s, rfl⟩ : ∃ s, b = s + 1 := ⟨b - 1, by omega⟩
    have hs := hcl s (by omega) (by omega)
    have hne := hf.ne s (by omega)
    have hps : f s < s := by omega
    have hinv := hf.invol s (by omega)
    rw [cw_down (by omega)]
    apply ih (f s) (by omega) a hs.1 (by omega)
    intro r har hrp
    have hr := hcl r har (by omega)
    have hinvr := hf.invol r (by omega)
    refine ⟨hr.1, ?_⟩
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_or_lt_of_le hcon with heq | hlt'
    · have : r = s := by rw [← hinvr, ← heq, hinv]
      omega
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hr.2) with heq2 | hlt2
      · have : f s = r := by rw [← heq2, hinvr]
        omega
      · have := (hf.nested (f s) (f r) hlt' (by rw [hinv]; exact hlt2)).1
        rw [hinvr] at this
        omega

open NoncrossingPartition in
theorem cw_two_mul {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) : cw f (2 * m) = 0 :=
  (cw_closed hf (2 * m) 0 (Nat.zero_le _) le_rfl
    (fun s _ hs => ⟨Nat.zero_le _, hf.lt s hs⟩)).trans (cw_zero f)

open NoncrossingPartition in
theorem cw_match {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) {u : ℕ} (hu : u < f u)
    (hu2 : u < 2 * m) : cw f (f u) = cw f (u + 1) ∧ cw f (f u + 1) = cw f u := by
  have hinv := hf.invol u hu2
  refine ⟨cw_closed hf (f u) (u + 1) (by omega) (hf.lt u hu2).le
    (fun s h1 h2 => ?_), ?_⟩
  · have := hf.nested u s (by omega) h2
    omega
  · rw [cw_down (by rw [hinv]; omega), hinv]

open NoncrossingPartition in
theorem image_cw {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) (hm : 0 < m) :
    (range (2 * m)).image (cw f) = range (m + 1) := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have : cw f t ≤ N f (2 * m) :=
      (cw_le f t).trans (card_le_card (filter_subset_filter _ (range_subset_range.2 ht.le)))
    rw [N_two_mul hf] at this
    omega
  · intro hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact ⟨0, by omega, cw_zero f⟩
    have hex : ∃ j, x ≤ N f j := ⟨2 * m, by rw [N_two_mul hf]; omega⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, ¬ x ≤ N f j := fun j hj => Nat.find_min hex hj
    obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := by
      rcases h0 : Nat.find hex with _ | s
      · rw [h0] at hspec
        simp [N] at hspec
        omega
      · exact ⟨s, rfl⟩
    rw [hs] at hspec hmin
    have h1 := hmin s (by omega)
    rw [N_succ] at hspec
    have hsf : s < f s := by
      by_contra hc
      rw [ite_eq_right hc] at hspec
      omega
    rw [ite_eq_left hsf] at hspec
    have hs2 : s < 2 * m := by
      by_contra hc
      have : N f (2 * m) ≤ N f s :=
        card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega)))
      rw [N_two_mul hf] at this
      omega
    have hfs := hf.lt s hs2
    exact ⟨s + 1, by omega, by rw [cw_up hsf, N_succ, ite_eq_left hsf]; omega⟩

/-- The label `j` (capped at `m`) under an injection `ι : Fin (m + 1) ↪ Fin n`. -/
def lab {n : ℕ} (ι : Fin (m + 1) ↪ Fin n) (j : ℕ) : Fin n := ι ⟨min j m, by omega⟩

theorem lab_val {n : ℕ} (ι : Fin (m + 1) ↪ Fin n) (j : Fin (m + 1)) : lab ι j = ι j := by
  unfold lab
  congr 1
  exact Fin.ext (by simp only; have := j.2; omega)

theorem lab_inj {n : ℕ} (ι : Fin (m + 1) ↪ Fin n) {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : (lab ι a : ℕ) = lab ι b) : a = b := by
  have := ι.injective (Fin.ext h)
  simp only [Fin.mk.injEq] at this
  omega

/-- The walk `ι ∘ c_f`. -/
def W {n : ℕ} (f : ℕ → ℕ) (ι : Fin (m + 1) ↪ Fin n) : Fin (2 * m) → Fin n :=
  fun t => lab ι (cw f t)

open NoncrossingPartition in
theorem extW_eq {n : ℕ} {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) (hk : 0 < 2 * m)
    (ι : Fin (m + 1) ↪ Fin n) {t : ℕ} (ht : t ≤ 2 * m) :
    extWalk hk (W f ι) t = (lab ι (cw f t) : ℕ) := by
  rcases Nat.lt_or_ge t (2 * m) with h | h
  · exact extWalk_lt hk _ h
  · obtain rfl : t = 2 * m := by omega
    rw [extWalk_self, extWalk_lt hk _ hk, cw_two_mul hf]
    change (lab ι (cw f 0) : ℕ) = _
    rw [cw_zero]

open NoncrossingPartition in
theorem edge_W {n : ℕ} {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) (hk : 0 < 2 * m)
    (ι : Fin (m + 1) ↪ Fin n) {t : ℕ} (ht : t < 2 * m) :
    edge (extWalk hk (W f ι)) t = edge (extWalk hk (W f ι)) (f t) := by
  have hne := hf.ne t ht
  have hft := hf.lt t ht
  rw [edge_eq_edge_iff]
  right
  rw [extW_eq hf hk ι (by omega : t ≤ 2 * m), extW_eq hf hk ι (by omega : t + 1 ≤ 2 * m),
    extW_eq hf hk ι (by omega : f t ≤ 2 * m), extW_eq hf hk ι (by omega : f t + 1 ≤ 2 * m)]
  rcases Nat.lt_or_gt_of_ne (Ne.symm hne) with h | h
  · obtain ⟨h1, h2⟩ := cw_match hf h ht
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · have hinv := hf.invol t ht
    obtain ⟨h1, h2⟩ := cw_match hf (show f t < f (f t) by rw [hinv]; exact h) hft
    rw [hinv] at h1 h2
    rw [h1, h2]
    exact ⟨rfl, rfl⟩

open NoncrossingPartition in
theorem isTree_W {n : ℕ} {f : ℕ → ℕ} (hf : IsNCMatching (2 * m) f) (hk : 0 < 2 * m)
    (ι : Fin (m + 1) ↪ Fin n) : IsTreeWalk (extWalk hk (W f ι)) m where
  closed := extWalk_self hk _
  mult := by
    intro t ht
    have hne := hf.ne t ht
    have hft := hf.lt t ht
    have key := edge_W hf hk ι ht
    calc 2 = ({t, f t} : Finset ℕ).card := (card_pair_eq_two_iff.2 (Ne.symm hne)).symm
      _ ≤ _ := card_le_card (by
          intro s hs
          rw [mem_insert, mem_singleton] at hs
          rw [mem_filter, mem_range]
          rcases hs with rfl | rfl
          · exact ⟨ht, rfl⟩
          · exact ⟨hft, key.symm⟩)
  card := by
    rw [image_congr (g := (fun j => (lab ι j : ℕ)) ∘ cw f)
        (fun t ht => extW_eq hf hk ι (mem_range.1 ht).le), ← image_image, image_cw hf (by omega),
      card_image_of_injOn, card_range]
    intro a ha b hb hab
    rw [mem_coe, mem_range] at ha hb
    exact lab_inj ι (by omega) (by omega) hab

open NoncrossingPartition in
theorem W_injective {n : ℕ} (hm : 0 < m) (hk : 0 < 2 * m) {f f' : ℕ → ℕ}
    (hf : IsNCMatching (2 * m) f) (hf' : IsNCMatching (2 * m) f') {ι ι' : Fin (m + 1) ↪ Fin n}
    (h : W f ι = W f' ι') : f = f' ∧ ι = ι' := by
  have hff : f = f' := by
    funext t
    by_cases ht : t < 2 * m
    · have hfib := (tree_structure (isTree_W hf hk ι) hm ht).2
      have e1 := edge_W hf hk ι ht
      have e2 := edge_W hf' hk ι' ht
      rw [← h] at e2
      by_contra hne
      have hne1 := hf.ne t ht
      have hne2 := hf'.ne t ht
      have hsub : ({t, f t, f' t} : Finset ℕ) ⊆ (range (2 * m)).filter fun s =>
          edge (extWalk hk (W f ι)) s = edge (extWalk hk (W f ι)) t := by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rw [mem_filter, mem_range]
        rcases hs with rfl | rfl | rfl
        · exact ⟨ht, rfl⟩
        · exact ⟨hf.lt _ ht, e1.symm⟩
        · exact ⟨hf'.lt _ ht, e2.symm⟩
      have := card_le_card hsub
      rw [hfib, card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm hne1, Ne.symm hne2⟩), card_pair_eq_two_iff.2 hne] at this
      omega
    · rw [hf.fix t (by omega), hf'.fix t (by omega)]
  subst hff
  refine ⟨rfl, DFunLike.ext _ _ fun j => ?_⟩
  have hj : (j : ℕ) ∈ (range (2 * m)).image (cw f) := by
    rw [image_cw hf hm]
    exact mem_range.2 j.2
  obtain ⟨t, ht, htj⟩ := mem_image.1 hj
  rw [← lab_val ι j, ← lab_val ι' j, ← htj]
  exact congrFun h ⟨t, mem_range.1 ht⟩

open Classical in
theorem lower (hm : 0 < m) (n : ℕ) (hk : 0 < 2 * m) :
    catalan m * n.descFactorial (m + 1) ≤
      ((univ : Finset (Fin (2 * m) → Fin n)).filter fun w => IsTreeWalk (extWalk hk w) m).card
      := by
  have hNC : Nat.card (NoncrossingPartition.NCMatching (2 * m)) = catalan m := by
    rw [NoncrossingPartition.card_ncMatching, ite_eq_left (by omega),
      Nat.mul_div_cancel_left _ (by omega)]
  have hE : Nat.card (Fin (m + 1) ↪ Fin n) = n.descFactorial (m + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [← hNC, ← hE, ← Nat.card_prod, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨W p.1.1 p.2, mem_filter.2 ⟨mem_univ _, isTree_W p.1.2 hk p.2⟩⟩) ?_
  rintro ⟨⟨f, hf⟩, ι⟩ ⟨⟨f', hf'⟩, ι'⟩ hp
  obtain ⟨rfl, rfl⟩ := W_injective hm hk hf hf' (congrArg Subtype.val hp)
  rfl

end MathlibExt.Probability.WignerSemicircle.WalkCatalan

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open Finset

/-- **Tree-type closed walks are counted by the Catalan numbers.** For `m ≥ 1`, the number of
closed walks `w : Fin (2m) → Fin n` that traverse each of their edges at least twice and visit
exactly `m + 1` vertices is `C_m · n (n - 1) ⋯ (n - m)`. -/
theorem card_filter_treeWalks {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (univ.filter fun w : Fin (2 * m) → Fin n =>
        (∀ p ∈ walkEdges (fun t => (w t : ℕ)), 2 ≤ edgeMult (fun t => (w t : ℕ)) p) ∧
          (walkVertices (fun t => (w t : ℕ))).card = m + 1).card =
      catalan m * n.descFactorial (m + 1) := by
  classical
  have hk : 0 < 2 * m := by omega
  calc _ = ((univ : Finset (Fin (2 * m) → Fin n)).filter fun w =>
        WalkCatalan.IsTreeWalk (WalkCatalan.extWalk hk w) m).card := by
        congr 1
        ext w
        simp only [mem_filter, mem_univ, true_and]
        exact WalkCatalan.treeWalk_iff hk w
    _ = _ := le_antisymm (WalkCatalan.upper hm n hk) (WalkCatalan.lower hm n hk)

end MathlibExt.Probability.WignerSemicircle
