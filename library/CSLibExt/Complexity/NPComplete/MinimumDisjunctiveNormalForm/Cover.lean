/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormDefs
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD

/-!
# From covers of singletons to DNF minimization

We want to cover the singleton supports on `r` coordinates. Other allowed supports are
specified by a list `d`. To pay for those rows independently of the cover, each gets a
second copy with a private extra bit set. An interval of two rows covers the pair.
Conversely, no term can cover two tagged rows, or both a tagged row and a singleton,
provided no entry of `d` is a singleton. When the first `k` coordinates are mutually
incompatible, a budget of `k + d.length` thus leaves exactly one term per such coordinate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover

open KeyTheorems.KarpLuby

/-- The length-`n` Boolean row whose true positions are the elements of `s` below `n`. -/
@[expose] public def row (n : ℕ) (s : Finset ℕ) : List Bool :=
  (List.range n).map fun i => decide (i ∈ s)

@[expose] public def supports (r : ℕ) (d : List (Finset ℕ)) : List (Finset ℕ) :=
  (List.range r).map (fun i => {i}) ++ (List.range d.length).flatMap fun j =>
    [d.getD j ∅, insert (r + j) (d.getD j ∅)]

/-- On `r + d.length` variables, list all singletons below `r`, and for every index `j` in
`d` list the support at `j` both unchanged and with `r + j` inserted, truncating all supports
to the variable range. The term budget is `k + d.length`. -/
@[expose] public def table (r k : ℕ) (d : List (Finset ℕ)) : MinimumDisjunctiveNormalFormInstance :=
  (r + d.length, (supports r d).map (row (r + d.length)), k + d.length)

public theorem wellFormed_table {r k : ℕ} {d : List (Finset ℕ)} (h : 0 < k + d.length) :
    WellFormed (table r k d) := by
  refine ⟨?_, h⟩
  intro a ha
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
  simp [row, table]

private abbrev Term := List (ℕ × Bool)

private def Hit (t : Term) (s : Finset ℕ) : Prop := ∀ p ∈ t, decide (p.1 ∈ s) = p.2

private theorem get_row {n i : ℕ} (s : Finset ℕ) (hi : i < n) :
    (row n s).getD i false = decide (i ∈ s) := by
  simp [row, List.getD_eq_getElem?_getD, List.getElem?_range hi]

private theorem row_inj {n : ℕ} {s t : Finset ℕ} (hs : s ⊆ Finset.range n)
    (ht : t ⊆ Finset.range n) (h : row n s = row n t) : s = t := by
  ext i
  by_cases hi : i < n
  · have e := congrArg (fun a => a.getD i false) h
    simpa only [get_row _ hi, decide_eq_decide] using e
  · exact iff_of_false (fun h => hi (Finset.mem_range.mp (hs h)))
      (fun h => hi (Finset.mem_range.mp (ht h)))

private theorem exists_row {n : ℕ} {a : List Bool} (ha : a.length = n) :
    ∃ s ⊆ Finset.range n, a = row n s := by
  subst n
  refine ⟨(Finset.range a.length).filter (fun i => a.getD i false), Finset.filter_subset .., ?_⟩
  apply List.ext_getElem (by simp [row])
  intro i hi _
  simp [row, hi]

variable {r k : ℕ} {d : List (Finset ℕ)}

private theorem mem_supports {s : Finset ℕ} : s ∈ supports r d ↔
    (∃ i < r, s = {i}) ∨ s ∈ d ∨ ∃ j < d.length, s = insert (r + j) (d.getD j ∅) := by
  simp only [supports, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  apply or_congr (by simp [eq_comm])
  constructor
  · rintro ⟨j, hj, hj' | hj'⟩
    · rw [hj', List.getD_eq_getElem _ _ hj]
      exact Or.inl (List.getElem_mem hj)
    · exact Or.inr ⟨j, hj, hj'⟩
  · rintro (hs | ⟨j, hj, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
      exact ⟨j, hj, Or.inl (List.getD_eq_getElem _ _ hj).symm⟩
    · exact ⟨j, hj, Or.inr rfl⟩

private theorem bound_get (hd : ∀ s ∈ d, s ⊆ Finset.range r) {j : ℕ} (hj : j < d.length) :
    d.getD j ∅ ⊆ Finset.range r := by
  rw [List.getD_eq_getElem _ _ hj]
  exact hd _ (List.getElem_mem hj)

private theorem bound_support (hd : ∀ s ∈ d, s ⊆ Finset.range r) {s : Finset ℕ}
    (hs : s ∈ supports r d) : s ⊆ Finset.range (r + d.length) := by
  have h := Finset.range_mono (Nat.le_add_right r d.length)
  rcases mem_supports.mp hs with ⟨i, hi, rfl⟩ | hs | ⟨j, hj, rfl⟩
  · exact Finset.singleton_subset_iff.mpr (h (Finset.mem_range.mpr hi))
  · exact (hd _ hs).trans h
  · exact Finset.insert_subset (by simp [hj]) ((bound_get hd hj).trans h)

private theorem feasible_iff (hd : ∀ s ∈ d, s ⊆ Finset.range r) :
    MinimumDisjunctiveNormalFormFeasible (table r k d) ↔
      ∃ E : List Term, E.length ≤ k + d.length ∧
        (∀ t ∈ E, ∀ p ∈ t, p.1 < r + d.length) ∧
        ∀ s ⊆ Finset.range (r + d.length), (∃ t ∈ E, Hit t s) ↔ s ∈ supports r d := by
  unfold MinimumDisjunctiveNormalFormFeasible table
  dsimp only
  refine exists_congr fun E => and_congr_right fun _ => and_congr_right fun hv => ?_
  have rows (s : Finset ℕ) (hs : s ⊆ Finset.range (r + d.length)) :
      (dnfSat (fun i => (row (r + d.length) s).getD i false) E ↔
        row (r + d.length) s ∈ (supports r d).map (row (r + d.length))) ↔
          ((∃ t ∈ E, Hit t s) ↔ s ∈ supports r d) := by
    apply iff_congr
    · refine exists_congr fun t => and_congr_right fun ht => ?_
      exact forall_congr' fun p => forall_congr' fun hp => by simp only [get_row _ (hv t ht p hp)]
    · constructor
      · intro h
        obtain ⟨t, ht, e⟩ := List.mem_map.mp h
        rwa [← row_inj (bound_support hd ht) hs e]
      · exact List.mem_map_of_mem
  constructor
  · exact fun h s hs => (rows s hs).mp (h _ (by simp [row]))
  · intro h a ha
    obtain ⟨s, hs, rfl⟩ := exists_row ha
    exact (rows s hs).mpr (h s hs)

-- One term for the interval of supports [lo, hi].
private def box (n : ℕ) (lo hi : Finset ℕ) : Term :=
  ((List.range n).filter fun i => decide (i ∈ lo ∨ i ∉ hi)).map fun i => (i, decide (i ∈ lo))

private theorem box_bound {n : ℕ} {lo hi : Finset ℕ} {p : ℕ × Bool} (h : p ∈ box n lo hi) :
    p.1 < n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact List.mem_range.mp (List.mem_filter.mp hi).1

private theorem hit_box {n : ℕ} {lo hi s : Finset ℕ} (hl : lo ⊆ Finset.range n)
    (hs : s ⊆ Finset.range n) (hle : lo ⊆ hi) : Hit (box n lo hi) s ↔ lo ⊆ s ∧ s ⊆ hi := by
  simp only [Hit, box, List.forall_mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    decide_eq_decide]
  constructor
  · intro h
    refine ⟨fun i hi => (h i ⟨Finset.mem_range.mp (hl hi), Or.inl hi⟩).mpr hi, ?_⟩
    intro i his
    by_contra hn
    exact hn (hle ((h i ⟨Finset.mem_range.mp (hs his), Or.inr hn⟩).mp his))
  · rintro ⟨h₁, h₂⟩ i ⟨_, h | h⟩
    · exact iff_of_true (h₁ h) h
    · exact iff_of_false (fun hi => h (h₂ hi)) (fun hi => h (hle hi))

/-- A cover of all `r` coordinates by `k` subsets of the coordinate range gives a feasible
DNF for the table if every non-singleton subset (including the empty subset) of each covering
set occurs in `d`, and every support in `d` lies within the range. -/
public theorem feasible_of_cover (hd : ∀ s ∈ d, s ⊆ Finset.range r) (B : ℕ → Finset ℕ)
    (hb : ∀ i < k, B i ⊆ Finset.range r)
    (hall : ∀ i < k, ∀ s ⊆ B i, s.card = 1 ∨ s ∈ d)
    (hc : ∀ x < r, ∃ i < k, x ∈ B i) :
    MinimumDisjunctiveNormalFormFeasible (table r k d) := by
  let n := r + d.length
  let core := (List.range k).map fun i => box n ∅ (B i)
  let extra := (List.range d.length).map fun j => box n (d.getD j ∅) (insert (r + j) (d.getD j ∅))
  refine (feasible_iff hd).mpr ⟨core ++ extra, by simp [core, extra], ?_, ?_⟩
  · intro t ht p hp
    rcases List.mem_append.mp ht with h | h <;>
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h <;> exact box_bound hp
  intro s hs
  have hx (j : ℕ) (hj : j < d.length) :
      Hit (box n (d.getD j ∅) (insert (r + j) (d.getD j ∅))) s ↔
        s = d.getD j ∅ ∨ s = insert (r + j) (d.getD j ∅) := by
    rw [hit_box ((bound_get hd hj).trans (Finset.range_mono (Nat.le_add_right _ _))) hs
      (Finset.subset_insert ..)]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases h : r + j ∈ s
      · exact Or.inr (Finset.Subset.antisymm h₂ (Finset.insert_subset h h₁))
      · refine Or.inl (Finset.Subset.antisymm (fun i hi => ?_) h₁)
        exact (Finset.mem_insert.mp (h₂ hi)).resolve_left (fun e => h (e ▸ hi))
    · rintro (rfl | rfl) <;> simp
  have hcore (i : ℕ) : Hit (box n ∅ (B i)) s ↔ s ⊆ B i := by
    simp [hit_box (Finset.empty_subset _) hs (Finset.empty_subset _), n]
  simp only [core, extra, List.mem_append, or_and_right, exists_or, List.mem_map,
    List.mem_range, exists_exists_and_eq_and, hcore]
  constructor
  · rintro (⟨i, hi, hsi⟩ | ⟨j, hj, hj'⟩)
    · rcases hall i hi s hsi with h | h
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
        exact mem_supports.mpr (.inl ⟨x, Finset.mem_range.mp (hb i hi
          (Finset.singleton_subset_iff.mp hsi)), rfl⟩)
      · exact mem_supports.mpr (.inr (.inl h))
    · rcases (hx j hj).mp hj' with rfl | rfl
      · exact mem_supports.mpr (.inr (.inl (by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)))
      · exact mem_supports.mpr (.inr (.inr ⟨j, hj, rfl⟩))
  · intro h
    rcases mem_supports.mp h with ⟨x, hxr, rfl⟩ | hd' | ⟨j, hj, rfl⟩
    · obtain ⟨i, hi, hxi⟩ := hc x hxr
      exact .inl ⟨i, hi, Finset.singleton_subset_iff.mpr hxi⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd'
      exact .inr ⟨j, hj, (hx j hj).mpr (.inl (List.getD_eq_getElem _ _ hj).symm)⟩
    · exact .inr ⟨j, hj, (hx j hj).mpr (.inr rfl)⟩

-- The largest support in the first r coordinates that avoids the negative literals.
private def free (r : ℕ) (t : Term) := (Finset.range r).filter fun i => (i, false) ∉ t

private theorem free_hit {t : Term} {x : ℕ} (hx : x < r) (h : Hit t {x}) :
    x ∈ free r t ∧ Hit t (free r t) := by
  have hm : x ∈ free r t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,
    fun hn => by simpa using h (x, false) hn⟩
  refine ⟨hm, ?_⟩
  rintro ⟨i, _ | _⟩ hi
  · simp [free, hi]
  · have he : i = x := by simpa using h (i, true) hi
    simpa only [decide_eq_true_eq, he] using hm

private theorem hit_insert {t : Term} {s v : Finset ℕ} {i : ℕ} (hs : Hit t s) (hv : Hit t v)
    (hi : i ∈ v) : Hit t (insert i s) := by
  intro p hp
  by_cases h : p.1 = i
  · simpa [h, hi] using hv p hp
  · simpa [h] using hs p hp

private theorem tagged_unique (hd : ∀ s ∈ d, s ⊆ Finset.range r) {s : Finset ℕ} {j : ℕ}
    (hs : s ∈ supports r d) (hj : r + j ∈ s) : s = insert (r + j) (d.getD j ∅) := by
  rcases mem_supports.mp hs with ⟨i, hi, rfl⟩ | h | ⟨i, hi, rfl⟩
  · have := Finset.mem_singleton.mp hj
    omega
  · have := Finset.mem_range.mp (hd s h hj)
    omega
  · rcases Finset.mem_insert.mp hj with e | h
    · rw [show j = i by omega]
    · have := Finset.mem_range.mp (bound_get hd hi h)
      omega

private theorem no_shared_tag (hd : ∀ s ∈ d, s ⊆ Finset.range r)
    (hns : ∀ s ∈ d, s.card ≠ 1) {t : Term}
    (ht : ∀ s ⊆ Finset.range (r + d.length), Hit t s → s ∈ supports r d)
    {j : ℕ} (hj : j < d.length) (hv : Hit t (insert (r + j) (d.getD j ∅)))
    {x : ℕ} (hx : x < r) (hs : Hit t {x}) : False := by
  have h := hit_insert hs hv (Finset.mem_insert_self ..)
  have hb : insert (r + j) {x} ⊆ Finset.range (r + d.length) :=
    Finset.insert_subset (Finset.mem_range.mpr (by omega))
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega)))
  have he := tagged_unique hd (ht _ hb h) (Finset.mem_insert_self ..)
  have h₁ : r + j ∉ ({x} : Finset ℕ) := by simp; omega
  have h₂ : r + j ∉ d.getD j ∅ := fun e => by
    have := Finset.mem_range.mp (bound_get hd hj e)
    omega
  have eq := congrArg (fun s : Finset ℕ => s.erase (r + j)) he
  simp only [Finset.erase_insert h₁, Finset.erase_insert h₂] at eq
  rw [List.getD_eq_getElem _ _ hj] at eq
  exact hns _ (List.getElem_mem hj) (by rw [← eq]; simp)

/-- Suppose the first `k ≤ r` coordinates are markers, and the extra supports `d` lie below
`r`, are not singletons, and each contain at most one marker. A feasible DNF gives a set
for each marker, containing it and lying below `r`, that is either a singleton or in `d`.
Together these `k` sets cover every coordinate below `r`. -/
public theorem cover_of_feasible (hk : k ≤ r) (hd : ∀ s ∈ d, s ⊆ Finset.range r)
    (hns : ∀ s ∈ d, s.card ≠ 1)
    (hsep : ∀ s ∈ d, ∀ i < k, i ∈ s → ∀ j < k, j ∈ s → i = j)
    (h : MinimumDisjunctiveNormalFormFeasible (table r k d)) :
    ∃ B : ℕ → Finset ℕ, (∀ i < k, i ∈ B i ∧ ((B i).card = 1 ∨ B i ∈ d)) ∧
      ∀ x < r, ∃ i < k, x ∈ B i := by
  obtain ⟨E, hlen, _, he⟩ := (feasible_iff hd).mp h
  have accept (s : Finset ℕ) (hs : s ∈ supports r d) : ∃ e : Fin E.length, Hit (E.get e) s := by
    obtain ⟨t, ht, h⟩ := (he s (bound_support hd hs)).mpr hs
    obtain ⟨e, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨e, h⟩
  have sound (e : Fin E.length) (s : Finset ℕ) (hs : s ⊆ Finset.range (r + d.length))
      (h : Hit (E.get e) s) : s ∈ supports r d :=
    (he s hs).mp ⟨_, List.get_mem E e, h⟩
  have single (x : ℕ) (hx : x < r) : ∃ e : Fin E.length, Hit (E.get e) {x} :=
    accept _ (mem_supports.mpr (.inl ⟨x, hx, rfl⟩))
  have tag (j : Fin d.length) : ∃ e : Fin E.length, Hit (E.get e)
      (insert (r + j.val) (d.getD j.val ∅)) :=
    accept _ (mem_supports.mpr (.inr (.inr ⟨j.val, j.isLt, rfl⟩)))
  choose mark hm using fun i : Fin k => single i.val (lt_of_lt_of_le i.isLt hk)
  choose aux ha using tag
  let B := fun i : Fin k => free r (E.get (mark i))
  have hb (i : Fin k) : i.val ∈ B i ∧ ((B i).card = 1 ∨ B i ∈ d) := by
    obtain ⟨hi, hhit⟩ := free_hit (lt_of_lt_of_le i.isLt hk) (hm i)
    have hr : B i ⊆ Finset.range r := Finset.filter_subset ..
    have hmem := sound (mark i) (B i) (hr.trans (Finset.range_mono (Nat.le_add_right _ _))) hhit
    refine ⟨hi, ?_⟩
    rcases mem_supports.mp hmem with ⟨x, _, hx⟩ | h | ⟨j, _, hj⟩
    · exact .inl (Finset.card_eq_one.mpr ⟨x, hx⟩)
    · exact .inr h
    · have := Finset.mem_range.mp (hr (show r + j ∈ B i by rw [hj]; simp))
      omega
  have disj (i : Fin k) (j : Fin d.length) : mark i ≠ aux j := by
    intro e
    exact no_shared_tag hd hns (sound (aux j)) j.isLt (ha j) (lt_of_lt_of_le i.isLt hk)
      (by rw [← e]; exact hm i)
  have hinj : Function.Injective (Sum.elim mark aux) := by
    rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have hji : j.val ∈ B i := by
        unfold B
        rw [e]
        exact (hb j).1
      have hi := (hb i).1
      congr 1
      apply Fin.ext
      rcases (hb i).2 with h | h
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
        simp only [hx, Finset.mem_singleton] at hi hji
        exact hi.trans hji.symm
      · exact hsep _ h _ i.isLt hi _ j.isLt hji
    · exact (disj i j e).elim
    · exact (disj j i e.symm).elim
    · have hj := ha j
      rw [← e] at hj
      have hhit := hit_insert (ha i) hj (Finset.mem_insert_self ..)
      have hr := bound_support hd (s := insert (r + i.val) (d.getD i.val ∅))
        (mem_supports.mpr (.inr (.inr ⟨i.val, i.isLt, rfl⟩)))
      have hs := sound (aux i) _ (Finset.insert_subset (by simp) hr) hhit
      have heq := tagged_unique hd hs (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      have hji : r + j.val ∈ insert (r + i.val) (d.getD i.val ∅) := by rw [← heq]; simp
      rcases Finset.mem_insert.mp hji with h | h
      · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h).symm)
      · have := Finset.mem_range.mp (bound_get hd i.isLt h)
        omega
  have hsurj : Function.Surjective (Sum.elim mark aux) := by
    by_contra hno
    have hlt := Fintype.card_lt_of_injective_not_surjective _ hinj hno
    simp only [Fintype.card_sum, Fintype.card_fin] at hlt
    omega
  refine ⟨fun i => if hi : i < k then B ⟨i, hi⟩ else ∅, ?_, ?_⟩
  · intro i hi
    simpa only [dite_eq_left hi] using hb ⟨i, hi⟩
  · intro x hx
    obtain ⟨e, hex⟩ := single x hx
    obtain ⟨i | j, rfl⟩ := hsurj e
    · refine ⟨i.val, i.isLt, ?_⟩
      simp only [dite_eq_left i.isLt]
      exact (free_hit hx hex).1
    · exact (no_shared_tag hd hns (sound (aux j)) j.isLt (ha j) hx hex).elim

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover
