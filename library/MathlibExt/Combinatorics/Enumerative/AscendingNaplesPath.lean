/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesDyckPath
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ascending Naples parking preferences

We organize a weakly increasing preference by the car indices at which the preference does
not exceed the index. These indices also identify the positive Up steps of the preference path.

## References

* J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny, and A. R. Vindas Meléndez,
  *Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
  Article A44, Theorem 2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Lattice path of a parking preference.** Let $\alpha = (a_1, \dots, a_n)$ be a sequence of
natural numbers. Its lattice path is the sequence of $2n$ steps, each an Up step $(1, 1)$ or a
Down step $(1, -1)$, obtained by taking, for each spot $s = 1, \dots, n$ in turn, one Up step
for every index $i$ with $a_i = s$ followed by one Down step, and then appending Down steps
until there are $2n$ steps. When every $a_i$ lies in $\{1, \dots, n\}$ this gives exactly $2n$
steps and nothing is appended; if moreover $\alpha$ is weakly increasing, the $i$-th Up step is
preceded by exactly $a_i - 1$ Down steps.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 3, Remark 4. -/
public def preferencePath {n : ℕ} (α : Fin n → ℕ) : Fin (2 * n) → Bool := fun j =>
  ((List.range n).flatMap fun s =>
    List.replicate (Finset.univ.filter fun i => α i = s + 1).card true ++ [false]).getD j false

/-- **The lattice path of $(1, 3, 3, 5, 6, 6)$.** The lattice path of the parking preference
$(1, 3, 3, 5, 6, 6)$ is $\mathrm{UDDUUDDUDUUD}$, where $\mathrm{U}$ is an Up step and
$\mathrm{D}$ a Down step.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 3, Figure 2. -/
public theorem preferencePath_example :
    preferencePath ![1, 3, 3, 5, 6, 6] =
      ![true, false, false, true, true, false, false, true, false, true, true, false] := by
  decide

end

private def GoodIndex {n : ℕ} (α : Fin n → ℕ) (i : ℕ) : Prop :=
  i = 0 ∨ ∃ a : Fin n, a.val + 1 = i ∧ α a ≤ i

private theorem goodIndex_iff {n : ℕ} {α : Fin n → ℕ} (a : Fin n) :
    GoodIndex α (a.val + 1) ↔ α a ≤ a.val + 1 := by
  constructor
  · rintro (hz | ⟨b, hb, h⟩)
    · omega
    · have hab : b = a := Fin.ext (by omega)
      simpa [hab] using h
  · exact fun h => Or.inr ⟨a, rfl, h⟩

private theorem goodIndex_le {n : ℕ} {α : Fin n → ℕ} {i : ℕ}
    (hi : GoodIndex α i) : i ≤ n := by
  rcases hi with rfl | ⟨a, ha, _⟩
  · exact Nat.zero_le _
  · have := a.isLt
    omega

private theorem goodIndex_last {n : ℕ} {α : Fin n → ℕ} (hα : ∀ a, α a ≤ n) :
    GoodIndex α n := by
  by_cases hn : n = 0
  · exact Or.inl hn
  · let a : Fin n := ⟨n - 1, by omega⟩
    exact Or.inr ⟨a, by dsimp [a]; omega, hα a⟩

private theorem nextGoodIndex {n : ℕ} {α : Fin n → ℕ} {i : ℕ} (hi : i < n)
    (hα : ∀ a, α a ≤ n) :
    ∃ j, i < j ∧ GoodIndex α j ∧ ∀ t, i < t → t < j → ¬ GoodIndex α t := by
  classical
  have hex : ∃ j, i < j ∧ GoodIndex α j := ⟨n, hi, goodIndex_last hα⟩
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, hs.1, hs.2, ?_⟩
  intro t hit ht hj
  have hmin := Nat.find_min' hex ⟨hit, hj⟩
  exact (not_le_of_gt ht) hmin

private theorem goodIndex_prefix {n : ℕ} {α : Fin n → ℕ} (hmono : Monotone α)
    {j : ℕ} (hj : GoodIndex α j) (a : Fin n) (ha : a.val < j) : α a ≤ j := by
  rcases hj with rfl | ⟨b, hb, hαb⟩
  · exact (Nat.not_lt_zero _ ha).elim
  · have hab : a ≤ b := by change a.val ≤ b.val; omega
    exact (hmono hab).trans hαb

private theorem goodIndex_end_eq {n : ℕ} {α : Fin n → ℕ} (hmono : Monotone α)
    {i j : ℕ} (hgap : i + 1 < j) (hj : GoodIndex α j)
    (hint : ∀ t, i < t → t < j → ¬ GoodIndex α t) :
    ∃ a : Fin n, a.val + 1 = j ∧ α a = j := by
  rcases hj with hz | ⟨a, ha, hαa⟩
  · omega
  have hpos : 0 < a.val := by omega
  let b : Fin n := ⟨a.val - 1, by have := a.isLt; omega⟩
  have hval : b.val + 1 = j - 1 := by dsimp [b]; omega
  have hb : ¬ GoodIndex α (b.val + 1) := hint _ (by omega) (by omega)
  have hαb : b.val + 1 < α b := lt_of_not_ge fun h => hb ((goodIndex_iff b).mpr h)
  have hba : b ≤ a := by change a.val - 1 ≤ a.val; omega
  have hle := hmono hba
  refine ⟨a, ha, le_antisymm hαa ?_⟩
  omega

private def prefCount {n : ℕ} (α : Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i => α i ≤ s).card

private def equalCount {n : ℕ} (α : Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i => α i = s + 1).card

private theorem prefCount_zero {n : ℕ} {α : Fin n → ℕ} (ha : ∀ i, 1 ≤ α i) :
    prefCount α 0 = 0 := by
  have he : (Finset.univ.filter fun i => α i ≤ 0) = ∅ := by
    ext i
    constructor
    · intro hi
      have hi' := (Finset.mem_filter.mp hi).2
      have := ha i
      exact False.elim (by omega)
    · intro hi
      exact (Finset.notMem_empty _ hi).elim
  simp only [prefCount, he, Finset.card_empty]

private theorem prefCount_succ {n : ℕ} (α : Fin n → ℕ) (s : ℕ) :
    prefCount α (s + 1) = prefCount α s + equalCount α s := by
  let a := Finset.univ.filter (fun i => α i ≤ s)
  let b := Finset.univ.filter (fun i => α i = s + 1)
  have he : Finset.univ.filter (fun i => α i ≤ s + 1) = a ∪ b := by
    ext i
    simp only [a, b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hd : Disjoint a b := Finset.disjoint_left.mpr fun i h1 h2 => by
    simp only [a, b, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  change (Finset.univ.filter (fun i => α i ≤ s + 1)).card = a.card + b.card
  rw [he, Finset.card_union_of_disjoint hd]

private theorem rank_lt_prefCount_iff {n : ℕ} {α : Fin n → ℕ} (hm : Monotone α)
    (i : Fin n) (s : ℕ) : i.val < prefCount α s ↔ α i ≤ s := by
  constructor
  · intro h
    by_contra! hi
    have hsub : (Finset.univ.filter fun j => α j ≤ s) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      exact lt_of_not_ge fun hij => hi.not_ge ((hm hij).trans (Finset.mem_filter.mp hj).2)
    have hc : prefCount α s ≤ i.val := by
      simpa [prefCount] using Finset.card_le_card hsub
    exact (not_le_of_gt h) hc
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j => α j ≤ s) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm (Finset.mem_Iic.mp hj)).trans hi⟩
    have hc : i.val + 1 ≤ prefCount α s := by
      simpa [prefCount] using Finset.card_le_card hsub
    omega

private theorem prefCount_before_le {n : ℕ} {α : Fin n → ℕ} (hm : Monotone α)
    (i : Fin n) (hi : 1 ≤ α i) : prefCount α (α i - 1) ≤ i.val := by
  by_contra! h
  have := (rank_lt_prefCount_iff hm i (α i - 1)).mp h
  omega

private theorem rank_le_prefCount {n : ℕ} {α : Fin n → ℕ} (hm : Monotone α) (i : Fin n) :
    i.val + 1 ≤ prefCount α (α i) :=
  (rank_lt_prefCount_iff hm i (α i)).mpr le_rfl

private def pathChunk {n : ℕ} (α : Fin n → ℕ) (s : ℕ) : List Bool :=
  List.replicate (equalCount α s) true ++ [false]

private def pathPrefix {n : ℕ} (α : Fin n → ℕ) (s : ℕ) : List Bool :=
  (List.range s).flatMap (pathChunk α)

private theorem pathPrefix_succ {n : ℕ} (α : Fin n → ℕ) (s : ℕ) :
    pathPrefix α (s + 1) = pathPrefix α s ++ pathChunk α s := by
  simp [pathPrefix, List.range_succ, List.flatMap_append]

private theorem pathPrefix_length {n : ℕ} {α : Fin n → ℕ} (ha : ∀ i, 1 ≤ α i)
    (s : ℕ) : (pathPrefix α s).length = s + prefCount α s := by
  induction s with
  | zero => simp [pathPrefix, prefCount_zero ha]
  | succ s ih =>
    rw [pathPrefix_succ, List.length_append, ih, prefCount_succ]
    simp only [pathChunk, List.length_append, List.length_replicate, List.length_singleton]
    omega

private theorem pathPrefix_split {n : ℕ} (α : Fin n → ℕ) {s t : ℕ} (hs : s < t) :
    ∃ l, pathPrefix α t = pathPrefix α s ++ (pathChunk α s ++ l) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ t from hs)
  subst t
  induction d with
  | zero => exact ⟨[], by simp [pathPrefix_succ]⟩
  | succ d ih =>
    obtain ⟨l, hl⟩ := ih (by omega)
    exact ⟨l ++ pathChunk α (s + 1 + d), by
      rw [Nat.add_succ, pathPrefix_succ, hl]
      simp [List.append_assoc]⟩

private def upIndex {n : ℕ} (α : Fin n → ℕ) (i : Fin n) : ℕ :=
  i.val + (α i - 1)

private theorem upIndex_lt {n : ℕ} {α : Fin n → ℕ} {i : Fin n} (hi : α i ≤ n) :
    upIndex α i < 2 * n := by
  unfold upIndex
  have := i.isLt
  omega

private theorem upIndex_mono {n : ℕ} {α : Fin n → ℕ} (hm : Monotone α) :
    StrictMono (upIndex α) := by
  intro i j hij
  have hα := hm hij.le
  have hval : i.val < j.val := hij
  unfold upIndex
  omega

private theorem preferencePath_upIndex {n : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) (i : Fin n) :
    preferencePath α ⟨upIndex α i, upIndex_lt (ha i).2⟩ = true := by
  let s := α i - 1
  have hpos := (ha i).1
  have hn := (ha i).2
  have hs : s < n := by dsimp [s]; omega
  have hnext : s + 1 = α i := by dsimp [s]; omega
  have hc := prefCount_before_le hm i hpos
  have hupper := rank_le_prefCount hm i
  have hstep := prefCount_succ α s
  rw [hnext] at hstep
  have hlen := pathPrefix_length (fun i => (ha i).1) s
  have hle : (pathPrefix α s).length ≤ upIndex α i := by
    change (pathPrefix α s).length ≤ i.val + s
    change prefCount α s ≤ i.val at hc
    omega
  have hlt : upIndex α i - (pathPrefix α s).length < equalCount α s := by
    change i.val + s - (pathPrefix α s).length < equalCount α s
    change prefCount α s ≤ i.val at hc
    omega
  obtain ⟨l, hl⟩ := pathPrefix_split α hs
  change (pathPrefix α n).getD (upIndex α i) false = true
  rw [hl, List.getD_append_right _ _ _ _ hle]
  rw [pathChunk, List.append_assoc, List.getD_append _ _ _ _ (by simpa using hlt)]
  exact List.getD_replicate true hlt

private theorem prefCount_le_size {n : ℕ} (α : Fin n → ℕ) (s : ℕ) : prefCount α s ≤ n := by
  simpa [prefCount] using Finset.card_le_card
    (Finset.filter_subset (fun j => α j ≤ s) Finset.univ)

private theorem pathPrefix_getD_true {n : ℕ} {α : Fin n → ℕ} {s : ℕ} (j : ℕ)
    (h : (pathPrefix α s).getD j false = true) :
    ∃ t < s, (pathPrefix α t).length ≤ j ∧
      j < (pathPrefix α t).length + equalCount α t := by
  induction s with
  | zero => simp [pathPrefix] at h
  | succ s ih =>
    rw [pathPrefix_succ] at h
    by_cases hj : j < (pathPrefix α s).length
    · rw [List.getD_append _ _ _ _ hj] at h
      obtain ⟨t, ht, hl, hr⟩ := ih h
      exact ⟨t, by omega, hl, hr⟩
    · have hj' := Nat.le_of_not_gt hj
      rw [List.getD_append_right _ _ _ _ hj', pathChunk] at h
      refine ⟨s, Nat.lt_succ_self _, hj', ?_⟩
      by_contra! hk
      have hc : equalCount α s ≤ j - (pathPrefix α s).length := by omega
      rw [List.getD_append_right _ _ _ _ (by simpa using hc)] at h
      simp only [List.length_replicate] at h
      generalize j - (pathPrefix α s).length - equalCount α s = d at h
      cases d <;> simp [List.getD] at h

private theorem preferencePath_true_iff {n : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) (j : Fin (2 * n)) :
    preferencePath α j = true ↔ ∃ i, upIndex α i = j.val := by
  constructor
  · intro h
    change (pathPrefix α n).getD j.val false = true at h
    obtain ⟨s, _, hl, hr⟩ := pathPrefix_getD_true j.val h
    rw [pathPrefix_length (fun i => (ha i).1)] at hl hr
    let r := j.val - s
    have hlow : prefCount α s ≤ r := by dsimp [r]; omega
    have hstep := prefCount_succ α s
    have hhigh : r < prefCount α (s + 1) := by dsimp [r]; omega
    let i : Fin n := ⟨r, hhigh.trans_le (prefCount_le_size α _)⟩
    have hi : α i ≤ s + 1 := (rank_lt_prefCount_iff hm i _).mp hhigh
    have hi' : ¬α i ≤ s := fun g => (not_lt_of_ge hlow) ((rank_lt_prefCount_iff hm i _).mpr g)
    have hi_eq : α i = s + 1 := by omega
    refine ⟨i, ?_⟩
    simp only [upIndex, hi_eq, i, r]
    omega
  · rintro ⟨i, hi⟩
    have e : j = ⟨upIndex α i, upIndex_lt (ha i).2⟩ := Fin.ext hi.symm
    rw [e]
    exact preferencePath_upIndex ha hm i

private def upsBefore {n : ℕ} (α : Fin n → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => upIndex α i < j).card

private theorem preferencePath_up_card {n : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) (j : ℕ) :
    (Finset.univ.filter fun a : Fin (2 * n) =>
      a.val < j ∧ preferencePath α a = true).card = upsBefore α j := by
  let f (i : Fin n) : Fin (2 * n) := ⟨upIndex α i, upIndex_lt (ha i).2⟩
  have hf : Function.Injective f := fun _ _ e => (upIndex_mono hm).injective (congrArg Fin.val e)
  have e : (Finset.univ.filter fun a : Fin (2 * n) =>
      a.val < j ∧ preferencePath α a = true) =
      (Finset.univ.filter fun i => upIndex α i < j).image f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hj, hp⟩
      obtain ⟨i, hi⟩ := (preferencePath_true_iff ha hm a).mp hp
      exact ⟨i, hi ▸ hj, Fin.ext hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, preferencePath_upIndex ha hm i⟩
  rw [e, Finset.card_image_of_injective _ hf]
  rfl

private theorem preferencePath_height {n j : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) (hj : j ≤ 2 * n) :
    latticeHeight (preferencePath α) j = 2 * (upsBefore α j : ℤ) - (j : ℤ) := by
  unfold latticeHeight
  calc
    _ = ∑ i : Fin (2 * n),
        ((if i.val < j ∧ preferencePath α i = true then (2 : ℤ) else 0) -
          (if i.val < j then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i.val < j <;> cases preferencePath α i <;> simp [hi]
    _ = 2 * (upsBefore α j : ℤ) - (j : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp only [Finset.sum_const, Int.nsmul_eq_mul, mul_one, preferencePath_up_card ha hm,
        Fin.card_filter_val_lt, min_eq_right hj, mul_comm (upsBefore α j : ℤ) 2]

private theorem upsBefore_up {n : ℕ} {α : Fin n → ℕ} (hm : Monotone α) (i : Fin n) :
    upsBefore α (upIndex α i + 1) = i.val + 1 := by
  have e : (Finset.univ.filter fun j => upIndex α j < upIndex α i + 1) = Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Nat.lt_succ_iff]
    exact (upIndex_mono hm).le_iff_le
  simp [upsBefore, e]

private theorem preferencePath_up_positive {n : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) (i : Fin n) :
    0 < latticeHeight (preferencePath α) (upIndex α i + 1) ↔ GoodIndex α (i.val + 1) := by
  rw [preferencePath_height ha hm (Nat.succ_le_of_lt (upIndex_lt (ha i).2)),
    upsBefore_up hm, goodIndex_iff]
  unfold upIndex
  have := (ha i).1
  omega

private theorem lt_upsBefore_iff {n : ℕ} {α : Fin n → ℕ} (hm : Monotone α)
    (i : Fin n) (j : ℕ) : i.val < upsBefore α j ↔ upIndex α i < j := by
  let β (a : Fin n) := upIndex α a + 1
  have hb : Monotone β := fun a b hab => Nat.succ_le_succ ((upIndex_mono hm).monotone hab)
  simpa only [β, prefCount, upsBefore, Nat.succ_le_iff] using rank_lt_prefCount_iff hb i j

private theorem upsBefore_le_size {n : ℕ} (α : Fin n → ℕ) (j : ℕ) : upsBefore α j ≤ n := by
  simpa [upsBefore] using Finset.card_le_card
    (Finset.filter_subset (fun i => upIndex α i < j) Finset.univ)

private theorem previousGoodIndex {n : ℕ} (α : Fin n → ℕ) (s : ℕ) :
    ∃ i ≤ s, GoodIndex α i ∧ ∀ t, i < t → t ≤ s → ¬ GoodIndex α t := by
  induction s with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, by omega⟩
  | succ s ih =>
    by_cases hs : GoodIndex α (s + 1)
    · exact ⟨s + 1, le_rfl, hs, by omega⟩
    · obtain ⟨i, hi, hgi, hlast⟩ := ih
      refine ⟨i, by omega, hgi, fun t ht hts hg => ?_⟩
      by_cases h : t ≤ s
      · exact hlast t ht h hg
      · obtain rfl : t = s + 1 := by omega
        exact hs hg

private def ShortGoodGaps {n : ℕ} (α : Fin n → ℕ) (k : ℕ) : Prop :=
  ∀ i j, GoodIndex α i → GoodIndex α j → i < j →
    (∀ t, i < t → t < j → ¬ GoodIndex α t) → j ≤ i + k + 1

private def RecoversWithin {n : ℕ} (α : Fin n → ℕ) (k : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ 2 * n → latticeHeight (preferencePath α) j < 0 →
    ∃ t, j < t ∧ t ≤ j + 2 * k ∧ t ≤ 2 * n ∧ 0 < latticeHeight (preferencePath α) t

private theorem upsBefore_gap_start {n i j : ℕ} {α : Fin n → ℕ}
    (hm : Monotone α) (hi : GoodIndex α i) (hj : GoodIndex α j) (hij : i + 1 < j)
    (hint : ∀ t, i < t → t < j → ¬ GoodIndex α t) : upsBefore α (2 * i + 1) = i := by
  have hn := goodIndex_le hj
  apply le_antisymm
  · by_contra! hl
    let b : Fin n := ⟨i, by omega⟩
    have hb : b.val < upsBefore α (2 * i + 1) := hl
    have ht := (lt_upsBefore_iff hm b _).mp hb
    have hnot := hint (i + 1) (by omega) hij
    have hαb : i + 1 < α b := lt_of_not_ge fun h => hnot ((goodIndex_iff b).mpr h)
    change i + (α b - 1) < 2 * i + 1 at ht
    omega
  · by_contra! hl
    let b : Fin n := ⟨upsBefore α (2 * i + 1), by omega⟩
    have hb : b.val < i := hl
    have hαb := goodIndex_prefix hm hi b hb
    have ht : upIndex α b < 2 * i + 1 := by unfold upIndex; omega
    exact (Nat.lt_irrefl _) ((lt_upsBefore_iff hm b _).mpr ht)

private theorem recoversWithin_iff_shortGoodGaps {n k : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) :
    RecoversWithin α k ↔ ShortGoodGaps α k := by
  constructor
  · intro h i j hi hj hij hint
    by_cases hgap : i + 1 < j
    · have hjn := goodIndex_le hj
      have hprefix : 2 * i + 1 ≤ 2 * n := by omega
      have hnegative : latticeHeight (preferencePath α) (2 * i + 1) < 0 := by
        rw [preferencePath_height ha hm hprefix, upsBefore_gap_start hm hi hj hgap hint]
        omega
      obtain ⟨t, hit, htk, htn, hpos⟩ := h _ (by omega) hprefix hnegative
      have hheight := hpos
      rw [preferencePath_height ha hm htn] at hheight
      let u := upsBefore α t
      have hu : i < u := by change 0 < 2 * (u : ℤ) - (t : ℤ) at hheight; omega
      have hun : u ≤ n := upsBefore_le_size α t
      let b : Fin n := ⟨u - 1, by omega⟩
      have hb : b.val + 1 = u := by dsimp [b]; omega
      have hseen : upIndex α b < t := (lt_upsBefore_iff hm b t).mp (by
        change u - 1 < u
        omega)
      have hbp := Nat.succ_le_of_lt (upIndex_lt (ha b).2)
      have hgood : GoodIndex α u := by
        rw [← hb, ← preferencePath_up_positive ha hm]
        rw [preferencePath_height ha hm hbp, upsBefore_up hm, hb]
        change 0 < 2 * (u : ℤ) - (t : ℤ) at hheight
        omega
      have hju : j ≤ u := by
        by_contra! hlt
        exact hint _ hu hlt hgood
      obtain ⟨a, haj, hαa⟩ := goodIndex_end_eq hm hgap hj hint
      have hab : a ≤ b := by change a.val ≤ b.val; omega
      have ht := (upIndex_mono hm).monotone hab
      have hh : upIndex α a = 2 * j - 2 := by unfold upIndex; omega
      omega
    · omega
  · intro h t _ htn hneg
    have hheight := hneg
    rw [preferencePath_height ha hm htn] at hheight
    let u := upsBefore α t
    change 2 * (u : ℤ) - (t : ℤ) < 0 at hheight
    have hun : u < n := by omega
    obtain ⟨i, hiu, hi, hprev⟩ := previousGoodIndex α u
    obtain ⟨j, hij, hj, hint⟩ := nextGoodIndex (hiu.trans_lt hun) (fun a => (ha a).2)
    have huj : u < j := by
      by_contra! h
      exact hprev _ hij h hj
    have hjk := h i j hi hj hij hint
    have hgap : i + 1 < j := by
      by_contra! he
      have hu : u = i := by omega
      rcases hj with hj | ⟨a, haj, ha⟩
      · omega
      have hseen : upIndex α a < t := by unfold upIndex; omega
      have ha' := (lt_upsBefore_iff hm a t).mpr hseen
      change a.val < u at ha'
      omega
    obtain ⟨a, haj, hαa⟩ := goodIndex_end_eq hm hgap hj hint
    have ht : t < upIndex α a + 1 := by
      by_contra! hseen
      have ha' := (lt_upsBefore_iff hm a t).mpr (by omega)
      change a.val < u at ha'
      omega
    have hstep : upIndex α a + 1 = 2 * j - 1 := by unfold upIndex; omega
    refine ⟨upIndex α a + 1, ht, by omega, Nat.succ_le_of_lt (upIndex_lt (ha a).2), ?_⟩
    exact (preferencePath_up_positive ha hm a).mpr (haj ▸ hj)

private def OccupiedIn (j : ℕ) (occ : List ℕ) : Prop :=
  occ.Nodup ∧ ∀ x ∈ occ, x ∈ Finset.Icc 1 j

private theorem exists_free_between {i j : ℕ} {occ : List ℕ} (h : OccupiedIn j occ)
    (hlen : occ.length < j) (hfill : ∀ t, 1 ≤ t → t ≤ i → t ∈ occ) :
    ∃ s, i < s ∧ 1 ≤ s ∧ s ≤ j ∧ s ∉ occ := by
  by_contra! hex
  have hs : Finset.Icc 1 j ⊆ occ.toFinset := by
    intro s hs
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hs
    rw [List.mem_toFinset]
    by_cases hi : s ≤ i
    · exact hfill _ hpos hi
    · exact hex s (Nat.lt_of_not_ge hi) hpos hle
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup h.1, Nat.card_Icc] at hc
  omega

private theorem fills_of_length {j : ℕ} {occ : List ℕ} (h : OccupiedIn j occ)
    (hlen : occ.length = j) : ∀ t, 1 ≤ t → t ≤ j → t ∈ occ := by
  have hs : occ.toFinset ⊆ Finset.Icc 1 j := fun t ht => h.2 t (List.mem_toFinset.mp ht)
  have he := Finset.eq_of_subset_of_card_le hs (by
    rw [List.toFinset_card_of_nodup h.1, hlen, Nat.card_Icc]
    omega)
  intro t ht htj
  exact List.mem_toFinset.mp (he ▸ Finset.mem_Icc.mpr ⟨ht, htj⟩)

private def parkedPrefix {n : ℕ} (α : Fin n → ℕ) (k j : ℕ) : Option (List ℕ) :=
  naplesPark n k [] ((List.ofFn α).take j)

private theorem parkedPrefix_succ {n : ℕ} (α : Fin n → ℕ) (k : ℕ) (a : Fin n) :
    parkedPrefix α k (a.val + 1) = (parkedPrefix α k a.val).bind fun occ =>
      (naplesSpot n k occ (α a)).map fun s => s :: occ := by
  have ha : a.val < (List.ofFn α).length := by simp
  unfold parkedPrefix
  rw [List.take_succ_eq_append_getElem ha, naplesPark_append]
  simp only [List.getElem_ofFn]
  congr 1
  funext occ
  cases hspot : naplesSpot n k occ (α a) <;> simp [naplesPark, hspot]

private theorem parkedPrefix_done {n k : ℕ} {α : Fin n → ℕ}
    (h : IsNaplesParkingFunction k α) (j : ℕ) : (parkedPrefix α k j).isSome := by
  obtain ⟨final, hf⟩ := Option.isSome_iff_exists.mp h.2
  rw [← List.take_append_drop j (List.ofFn α), naplesPark_append] at hf
  obtain ⟨occ, hr, _⟩ := Option.bind_eq_some_iff.mp hf
  unfold parkedPrefix
  simp [hr]

/-- **Parking the cars after a filled prefix.** Let every preference of `α` lie in `1..n`, let
`i ≤ m ≤ n`, and suppose the first `i` cars park in the list of spots `occ`, which has length `i`
and no repeated spots, all in `1..i`, and satisfies `P`. Suppose that for every `t` with
`i ≤ t < m`, whenever the first `t` cars park in a list `prev` of length `t` with no repeated
spots, all in `1..m`, that contains every spot in `1..i` and satisfies `P`, car `t` (counting
from `0`) obtains a spot `s ≤ m` with `P (s :: prev)`. Then the first `m` cars park in a list of
length `m` with no repeated spots, all in `1..m`, that satisfies `P`. -/
private theorem parkedPrefix_extend {n k i m : ℕ} {α : Fin n → ℕ}
    (ha : ∀ a, 1 ≤ α a ∧ α a ≤ n) (P : List ℕ → Prop) (him : i ≤ m) (hmn : m ≤ n)
    {occ : List ℕ} (hocc : parkedPrefix α k i = some occ) (hinside : OccupiedIn i occ)
    (hlen : occ.length = i) (hP : P occ)
    (hstep : ∀ t (ht : t < n), i ≤ t → t < m → ∀ prev, parkedPrefix α k t = some prev →
      OccupiedIn m prev → prev.length = t → (∀ s, 1 ≤ s → s ≤ i → s ∈ prev) → P prev →
      ∃ s, naplesSpot n k prev (α ⟨t, ht⟩) = some s ∧ s ≤ m ∧ P (s :: prev)) :
    ∃ out, parkedPrefix α k m = some out ∧ OccupiedIn m out ∧ out.length = m ∧ P out := by
  have hstart : ∃ out, parkedPrefix α k i = some out ∧ OccupiedIn m out ∧
      out.length = i ∧ P out ∧ ∀ s, 1 ≤ s → s ≤ i → s ∈ out := by
    refine ⟨occ, hocc, ⟨hinside.1, fun s hs => ?_⟩, hlen, hP, fills_of_length hinside hlen⟩
    obtain ⟨hp, hi⟩ := Finset.mem_Icc.mp (hinside.2 s hs)
    exact Finset.mem_Icc.mpr ⟨hp, hi.trans him⟩
  have keep : ∀ t, i ≤ t → t ≤ m → ∃ out, parkedPrefix α k t = some out ∧
      OccupiedIn m out ∧ out.length = t ∧ P out ∧ ∀ s, 1 ≤ s → s ≤ i → s ∈ out := by
    intro t
    induction t with
    | zero =>
      intro hit _
      have he : 0 = i := by omega
      rw [he]
      exact hstart
    | succ t ih =>
      intro hit htm
      by_cases he : t + 1 = i
      · rw [he]
        exact hstart
      obtain ⟨prev, hprev, hin, hlen', hPprev, hfilled⟩ := ih (by omega) (by omega)
      let a : Fin n := ⟨t, by omega⟩
      obtain ⟨s, hsel, hsm, hPs⟩ := hstep t a.isLt (by omega) (by omega) prev hprev hin hlen'
        hfilled hPprev
      have hspec := naplesSpot_spec k prev (ha a)
      rw [hsel] at hspec
      obtain ⟨⟨hs₁, _, hsfree⟩, _⟩ := hspec
      refine ⟨s :: prev, ?_, ⟨hin.1.cons hsfree, ?_⟩, by simp [hlen'], hPs, ?_⟩
      · change parkedPrefix α k (a.val + 1) = _
        rw [parkedPrefix_succ, show a.val = t from rfl, hprev]
        simp [a, hsel]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Finset.mem_Icc.mpr ⟨hs₁, hsm⟩
        · exact hin.2 _ hx
      · exact fun x hx hxi => List.mem_cons_of_mem _ (hfilled x hx hxi)
  obtain ⟨out, hr, ho, hl, hPo, _⟩ := keep m him le_rfl
  exact ⟨out, hr, ho, hl, hPo⟩

private theorem park_good_block {n k i j : ℕ} {α : Fin n → ℕ}
    (ha : ∀ a, 1 ≤ α a ∧ α a ≤ n) (hm : Monotone α) (hj : GoodIndex α j)
    (hshort : j ≤ i + k + 1) {occ : List ℕ}
    (hocc : parkedPrefix α k i = some occ) (hinside : OccupiedIn i occ)
    (hlen : occ.length = i) (hij : i ≤ j) :
    ∃ out, parkedPrefix α k j = some out ∧ OccupiedIn j out ∧ out.length = j := by
  have hjn := goodIndex_le hj
  obtain ⟨out, hr, ho, hl, _⟩ := parkedPrefix_extend ha (fun _ => True) hij hjn hocc hinside
    hlen trivial (fun t ht _ htj prev _ hin hlen' hfilled _ => by
      let a : Fin n := ⟨t, ht⟩
      have hαj : α a ≤ j := goodIndex_prefix hm hj a htj
      obtain ⟨s, his, hsp, hsj, hsfree⟩ := exists_free_between hin (by omega) hfilled
      have hreach : α a - k ≤ s := by omega
      have hpick := naplesSpot_spec k prev (ha a)
      cases hsel : naplesSpot n k prev (α a) with
      | none =>
        rw [hsel] at hpick
        exact (not_lt_of_ge hreach (hpick s hsp (hsj.trans hjn) hsfree)).elim
      | some q =>
        rw [hsel] at hpick
        obtain ⟨_, _, hback, hfwd⟩ := hpick
        have hqj : q ≤ j := by
          by_cases hle : s ≤ α a
          · exact (hback s hsp (hsj.trans hjn) hsfree hreach hle).2.trans hαj
          · exact (hfwd s hsp (hsj.trans hjn) hsfree (Nat.lt_of_not_ge hle)).trans hsj
        exact ⟨q, rfl, hqj, trivial⟩)
  exact ⟨out, hr, ho, hl⟩

private theorem long_gap_prevents_parking {n k i j : ℕ} {α : Fin n → ℕ}
    (hpark : IsNaplesParkingFunction k α) (hm : Monotone α) (hj : GoodIndex α j)
    (hlong : i + k + 1 < j) (hint : ∀ t, i < t → t < j → ¬ GoodIndex α t)
    {occ : List ℕ} (hocc : parkedPrefix α k i = some occ)
    (hin : OccupiedIn i occ) (hlen : occ.length = i) : False := by
  have hjn := goodIndex_le hj
  have hα := hpark.1
  have hfree₀ : i + 1 ∉ occ := by
    intro h
    have := (Finset.mem_Icc.mp (hin.2 _ h)).2
    omega
  obtain ⟨out, _, hfin, hlen', hmiss⟩ := parkedPrefix_extend hα (fun out => i + 1 ∉ out)
    (show i ≤ n by omega) le_rfl hocc hin hlen hfree₀
    (fun t ht hit _ prev hp hprev hcard hfilled hfree => by
      let a : Fin n := ⟨t, ht⟩
      have hd := parkedPrefix_done hpark (t + 1)
      change (parkedPrefix α k (a.val + 1)).isSome at hd
      rw [parkedPrefix_succ, show a.val = t from rfl, hp] at hd
      have hspec := naplesSpot_spec k prev (hα a)
      cases hsel : naplesSpot n k prev (α a) with
      | none => simp [hsel] at hd
      | some s =>
        rw [hsel] at hspec
        obtain ⟨⟨_, hs₂, _⟩, hr, hback, _⟩ := hspec
        have hne : s ≠ i + 1 := by
          intro he
          by_cases hearly : t + 1 ≤ i + k + 1
          · have hbad : ¬ GoodIndex α (a.val + 1) := hint _ (by change i < t + 1; omega)
              (show t + 1 < j from by omega)
            have hat : t + 1 < α a := lt_of_not_ge fun h => hbad ((goodIndex_iff a).mpr h)
            let cells := (Finset.Icc 1 (t + 2)).erase (i + 1)
            have hsub : cells ⊆ prev.toFinset := by
              intro x hx
              obtain ⟨hneq, hx⟩ := Finset.mem_erase.mp hx
              obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp hx
              apply List.mem_toFinset.mpr
              by_cases hxi : x ≤ i
              · exact hfilled _ hx₁ hxi
              · by_contra hnot
                have hle := (hback x hx₁ (by have := (hα a).2; omega) hnot
                  (by omega) (by omega)).1
                omega
            have hmem : i + 1 ∈ Finset.Icc 1 (t + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hsize := Finset.card_erase_add_one hmem
            rw [Nat.card_Icc] at hsize
            have hle := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hprev.1, hcard] at hle
            change ((Finset.Icc 1 (t + 2)).erase (i + 1)).card ≤ t at hle
            omega
          · let b : Fin n := ⟨i + k, by omega⟩
            have hbad : ¬ GoodIndex α (b.val + 1) := hint _ (by dsimp [b]; omega)
              (show i + k + 1 < j from hlong)
            have hb : b.val + 1 < α b := lt_of_not_ge fun h => hbad ((goodIndex_iff b).mpr h)
            have hba : b ≤ a := by change i + k ≤ t; omega
            have := hm hba
            change i + k + 1 < α b at hb
            omega
        exact ⟨s, rfl, hs₂, List.not_mem_cons_of_ne_of_not_mem (Ne.symm hne) hfree⟩)
  exact hmiss (fills_of_length hfin hlen' _ (by omega) (by omega))

private theorem good_prefixes_park {n k : ℕ} {α : Fin n → ℕ}
    (ha : ∀ a, 1 ≤ α a ∧ α a ≤ n) (hm : Monotone α)
    (hgap : ∀ i j, GoodIndex α i → GoodIndex α j → i < j →
      (∀ t, i < t → t < j → ¬ GoodIndex α t) →
      ∀ occ, parkedPrefix α k i = some occ → OccupiedIn i occ → occ.length = i →
        j ≤ i + k + 1) :
    ∀ j, GoodIndex α j → ∃ out, parkedPrefix α k j = some out ∧
      OccupiedIn j out ∧ out.length = j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hz : j = 0
    · subst j
      exact ⟨[], rfl, by simp [OccupiedIn], rfl⟩
    · obtain ⟨i, hi, hgi, hint⟩ := previousGoodIndex α (j - 1)
      have hij : i < j := by omega
      have hmid : ∀ t, i < t → t < j → ¬ GoodIndex α t :=
        fun t ht hlt => hint t ht (by omega)
      obtain ⟨occ, hr, hocc, hlen⟩ := ih i hij hgi
      exact park_good_block ha hm hj (hgap i j hgi hj hij hmid occ hr hocc hlen) hr hocc hlen hij.le

private theorem isNaplesParkingFunction_iff_shortGoodGaps {n k : ℕ} {α : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hm : Monotone α) :
    IsNaplesParkingFunction k α ↔ ShortGoodGaps α k := by
  constructor
  · intro hpark
    have hshort : ∀ i j, GoodIndex α i → GoodIndex α j → i < j →
        (∀ t, i < t → t < j → ¬ GoodIndex α t) →
        ∀ occ, parkedPrefix α k i = some occ → OccupiedIn i occ → occ.length = i →
          j ≤ i + k + 1 := by
      intro i j _ hj _ hmid occ hr hin hlen
      by_contra! hlong
      exact long_gap_prevents_parking hpark hm hj hlong hmid hr hin hlen
    have hprefix := good_prefixes_park ha hm hshort
    intro i j hi hj hij hmid
    obtain ⟨occ, hr, hin, hlen⟩ := hprefix i hi
    exact hshort i j hi hj hij hmid occ hr hin hlen
  · intro h
    have hn := goodIndex_last (fun a => (ha a).2)
    obtain ⟨out, hr, _, _⟩ := good_prefixes_park ha hm
      (fun i j hi hj hij hmid _ _ _ _ => h i j hi hj hij hmid) n hn
    have ht : (List.ofFn α).take n = List.ofFn α :=
      List.take_of_length_le (by simp)
    exact ⟨ha, by simpa only [parkedPrefix, ht] using Option.isSome_iff_exists.mpr ⟨out, hr⟩⟩

/-- **Lattice-path criterion for ascending $k$-Naples parking functions.** Let
$\alpha = (a_1, \dots, a_n)$ be a weakly increasing preference with $1 \le a_i \le n$ for every
$i$, and let $h_j$ be the height after the first $j$ steps of the lattice path of $\alpha$, which
has $2n$ steps. Then $\alpha$ is a $k$-Naples parking function if and only if for every $j$
with $1 \le j \le 2n$ and $h_j < 0$ there is a $j'$ with $j < j' \le j + 2k$, $j' \le 2n$ and
$h_{j'} > 0$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 2. -/
public theorem isNaplesParkingFunction_iff_of_monotone {n k : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i ∧ α i ≤ n) (hmono : Monotone α) :
    IsNaplesParkingFunction k α ↔
      ∀ i < 2 * n, latticeHeight (preferencePath α) (i + 1) < 0 →
        ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 * k ∧ j ≤ 2 * n ∧
          0 < latticeHeight (preferencePath α) j := by
  rw [isNaplesParkingFunction_iff_shortGoodGaps hα hmono,
    ← recoversWithin_iff_shortGoodGaps hα hmono]
  constructor
  · intro h i hi hneg
    exact h (i + 1) (by omega) (by omega) hneg
  · intro h j hpos hj hneg
    have e : j - 1 + 1 = j := by omega
    have h' := h (j - 1) (by omega)
    rw [e] at h'
    exact h' hneg

/-- Undo one insertion by moving the inserted car past each smaller preference. -/
private theorem park_of_orderedInsert {n k a : ℕ} {occ prefs : List ℕ}
    (ha : 1 ≤ a ∧ a ≤ n) (hp : ∀ t ∈ prefs, 1 ≤ t ∧ t ≤ n)
    (h : (naplesPark n k occ (prefs.orderedInsert (· ≤ ·) a)).isSome) :
    (naplesPark n k occ (a :: prefs)).isSome := by
  induction prefs generalizing occ with
  | nil => rwa [List.orderedInsert_nil] at h
  | cons b prefs ih =>
    by_cases hab : a ≤ b
    · rwa [List.orderedInsert_cons_of_le _ _ hab] at h
    rw [List.orderedInsert_of_not_le _ _ hab] at h
    have htail := fun t ht => hp t (List.mem_cons_of_mem b ht)
    apply naplesPark_swap_of_le (le_of_not_ge hab) (hp b List.mem_cons_self) ha htail
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hout
    rw [naplesPark, hx, Option.bind_some]
    exact ih htail (Option.isSome_iff_exists.mpr ⟨out, hr⟩)

private theorem park_of_insertionSort {n k : ℕ} {occ prefs : List ℕ}
    (hp : ∀ t ∈ prefs, 1 ≤ t ∧ t ≤ n)
    (h : (naplesPark n k occ (prefs.insertionSort (· ≤ ·))).isSome) :
    (naplesPark n k occ prefs).isSome := by
  induction prefs generalizing occ with
  | nil => rfl
  | cons a prefs ih =>
    have htail := fun t ht => hp t (List.mem_cons_of_mem a ht)
    rw [List.insertionSort_cons] at h
    have h' := park_of_orderedInsert (hp a List.mem_cons_self)
      (fun t ht => htail t ((List.mem_insertionSort _).mp ht)) h
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h'
    obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hout
    rw [naplesPark, hx, Option.bind_some]
    exact ih htail (Option.isSome_iff_exists.mpr ⟨out, hr⟩)

private theorem preferencePath_comp_perm {n : ℕ} (α : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    preferencePath (α ∘ σ) = preferencePath α := by
  have h (s : ℕ) : (Finset.univ.filter fun i => (α ∘ σ) i = s).card =
      (Finset.univ.filter fun i => α i = s).card :=
    Finset.card_equiv σ (by simp)
  funext j
  simp only [preferencePath, h]

/-- **When every rearrangement of a preference is $k$-Naples.** Let
$\alpha = (a_1, \dots, a_n) \in \{1, \dots, n\}^n$ and let $P$ be its lattice path: for each
spot $s = 1, \dots, n$ in turn, one Up step for every car preferring $s$, then one Down step
(this is also the lattice path of the ascending rearrangement of $\alpha$). The height of $P$
after $m$ steps is the number of Up steps minus the number of Down steps among its first $m$
steps. Then every rearrangement of $\alpha$ is a $k$-Naples parking function if and only if,
for every $i$ with $1 \le i \le 2n$ such that the height of $P$ after $i$ steps is negative,
there is a $j$ with $i < j \le i + 2k$ and $j \le 2n$ such that the height of $P$ after $j$
steps is positive.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Corollary 2.7 (published as Corollary 1). -/
public theorem forall_perm_isNaplesParkingFunction_iff {n k : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i ∧ α i ≤ n) :
    (∀ σ : Equiv.Perm (Fin n), IsNaplesParkingFunction k (α ∘ σ)) ↔
      ∀ i < 2 * n, latticeHeight (preferencePath α) (i + 1) < 0 →
        ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 * k ∧ j ≤ 2 * n ∧
          0 < latticeHeight (preferencePath α) j := by
  have hm := Tuple.monotone_sort α
  rw [← preferencePath_comp_perm α (Tuple.sort α),
    ← isNaplesParkingFunction_iff_of_monotone (α := α ∘ Tuple.sort α) (k := k)
      (fun i => hα (Tuple.sort α i)) hm]
  refine ⟨fun h => h _, fun h σ => ⟨fun i => hα (σ i), park_of_insertionSort ?_ ?_⟩⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact hα (σ i)
  · have hp := (List.perm_insertionSort (· ≤ ·) (List.ofFn (α ∘ σ))).trans
      ((σ.ofFn_comp_perm α).trans ((Tuple.sort α).ofFn_comp_perm α).symm)
    rw [hp.eq_of_sortedLE List.sortedLE_insertionSort hm.sortedLE_ofFn]
    exact h.2

end MetaMathlibExt
