/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LuckyCars
import MathlibExt.Combinatorics.Enumerative.LuckyCarBoundaryCounts
import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number of parking functions in which the second spot is lucky

Number the cars and spots of a parking function of length `n ≥ 2` from `0`. The sum over the cars
`i` of `q n i 1`, the number of parking functions in which car `i` prefers spot `1` and parks
there, is `3/4 (n + 1)^(n - 1) - 1/4 (n - 1)^(n - 1)`.

## Main results

* `sum_q_second_spot`: the sum of `q n i 1` over the cars `i`.

## Implementation notes

The proof follows Butler, Hadaway, Lenius, Martens and Moats. Cars preferring spot `2` or later
never take spot `0` or `1`, and the greedy outcome of a parking function is injective. So if
`a < b` are the first two cars that prefer spot `0` or `1`, car `a` parks where it prefers, car
`b` takes spot `1` when car `a` took spot `0`, and some car parks in spot `1` after preferring it
exactly when `a` or `b` prefers spot `1`. Group these parking functions by the set `S` of cars
that prefer spot `0` or `1`, of size `ℓ ≥ 2`: the preferences in `S` can be chosen in
`3 · 2^(ℓ - 2) - 1` ways (some car prefers spot `0`, and `a` and `b` do not both prefer it), and
the others, lowered by `2`, form a partial parking function on `n - 2` spots, counted as reported in
Butler et al., Proposition 8 (a generalization of Pollak's count). This fiber count adapts the
zero-set fibers of `LuckyCarBoundaryCounts` to two spots.
The binomial theorem and its derivative evaluate the resulting sum over `S`.

## References

* Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats,
  *Lucky Cars and Lucky Spots in Parking Functions*, Journal of Integer Sequences 29 (2026),
  [Article 26.1.1](https://cs.uwaterloo.ca/journals/JIS/VOL29/Hadaway/had3.pdf),
  Theorem 12 (p. 8) and its proof (pp. 8–10), using Proposition 8 (p. 6).
-/

namespace MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

open MetaMathlibExt MetaMathlibExt.PollakPartialParking Finset

-- The greedy outcome has one spot per car.
private theorem length_parkSpotsFrom {n : ℕ} (l : List (Fin n)) (occ : Finset (Fin n)) :
    (parkSpotsFrom l occ).length = l.length := by
  induction l generalizing occ with
  | nil => rfl
  | cons a l ih => simp only [parkSpotsFrom, List.length_cons, ih]

-- Each car takes the next free spot, skipping the occupied set and the spots of the earlier cars.
private theorem getD_parkSpotsFrom {n : ℕ} (l : List (Fin n)) (occ : Finset (Fin n)) (i : ℕ)
    (hi : i < l.length) (d : Fin n) :
    (parkSpotsFrom l occ).getD i d =
      nextFreeSpot (occ ∪ ((parkSpotsFrom l occ).take i).toFinset) l[i] := by
  induction l generalizing occ i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp [parkSpotsFrom]
    | succ i =>
      rw [parkSpotsFrom, List.getD_cons_succ, ih _ i (by simpa using hi), List.take_succ_cons,
        List.toFinset_cons, List.getElem_cons_succ, insert_union, union_insert]

-- The greedy outcome as a recursion on the cars: car `i` takes the next free spot at or after its
-- preference, skipping the spots of the earlier cars.
private theorem parkSpots_eq {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    parkSpots f i = nextFreeSpot ((univ.filter fun j => j < i).image (parkSpots f)) (f i) := by
  have hlen : (parkSpotsFrom (List.ofFn f) ∅).length = n := by
    rw [length_parkSpotsFrom, List.length_ofFn]
  have hps (j : Fin n) :
      parkSpots f j = (parkSpotsFrom (List.ofFn f) ∅)[j.val]'(by rw [hlen]; exact j.isLt) :=
    List.getD_eq_getElem _ _ _
  rw [show parkSpots f i = (parkSpotsFrom (List.ofFn f) ∅).getD i.val i from rfl,
    getD_parkSpotsFrom _ _ _ (by simp) i, List.getElem_ofFn, empty_union]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_take_iff_getElem, mem_image, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjn : j < n := lt_of_lt_of_le hj ((min_le_right _ _).trans hlen.le)
    exact ⟨⟨j, hjn⟩, Fin.lt_def.mpr (lt_of_lt_of_le hj (min_le_left _ _)), hps ⟨j, hjn⟩⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.val, lt_min hj (by rw [hlen]; exact j.isLt), (hps j).symm⟩

-- Every car parks at or after its preference.
private theorem le_parkSpots {n : ℕ} (f : Fin n → Fin n) (i : Fin n) : f i ≤ parkSpots f i := by
  rw [parkSpots_eq]
  exact le_nextFreeSpot _ _

-- In a parking function, distinct cars park in distinct spots.
private theorem parkSpots_injective {n : ℕ} {f : Fin n → Fin n} (hf : IsParkingFunction n f) :
    Function.Injective (parkSpots f) := by
  have hs := (linSuccess_iff_isPartialParkingFunction n n f le_rfl).mpr hf
  intro i j h
  rw [Boundary.spot_assign f hs i, Boundary.spot_assign f hs j] at h
  exact linAssign_injective n n f hs h

-- A spot at most `1` is `0` or `1`.
private theorem eq_zero_or_eq_one {m : ℕ} {x : Fin (m + 2)} (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  rw [Fin.le_def, Fin.val_one] at hx
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by rw [h, Fin.val_one]))

-- For a parking function on `m + 2` spots, let `a < b` be the first two cars that prefer spot `0`
-- or `1`. Car `a` takes its preferred spot, and if that is spot `0`, car `b` takes spot `1`. So
-- some car prefers spot `1` and parks there exactly when car `a` or car `b` prefers spot `1`.
private theorem spotOne_lucky_iff {m : ℕ} {f : Fin (m + 2) → Fin (m + 2)}
    (hf : IsParkingFunction _ f) {a b : Fin (m + 2)} (hab : a < b) (ha : f a ≤ 1) (hb : f b ≤ 1)
    (hlow : ∀ j < b, j ≠ a → 1 < f j) :
    (∃ i, f i = 1 ∧ parkSpots f i = 1) ↔ f a = 1 ∨ f b = 1 := by
  have hpa : parkSpots f a = f a :=
    lucky_of_lt_before fun k hk => lt_of_le_of_lt ha (hlow k (hk.trans hab) hk.ne)
  have hpb (h0 : f a = 0) : parkSpots f b = 1 := by
    rw [parkSpots_eq]
    set T := (univ.filter fun j => j < b).image (parkSpots f)
    have h0T : (0 : Fin (m + 2)) ∈ T :=
      mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hab⟩, hpa.trans h0⟩
    have h1T : (1 : Fin (m + 2)) ∉ T := by
      intro h1
      obtain ⟨j, hj, hj1⟩ := mem_image.mp h1
      by_cases hja : j = a
      · rw [hja, hpa, h0] at hj1
        exact absurd hj1 (by simp)
      · have h := (hlow j (mem_filter.mp hj).2 hja).trans_le (le_parkSpots f j)
        rw [hj1] at h
        exact lt_irrefl _ h
    have hmem : (1 : Fin (m + 2)) ∈ univ.filter (fun s => f b ≤ s ∧ s ∉ T) :=
      mem_filter.mpr ⟨mem_univ _, hb, h1T⟩
    unfold nextFreeSpot
    rw [dite_eq_left ⟨_, hmem⟩]
    have hnot := (mem_filter.mp (min'_mem _ ⟨_, hmem⟩)).2.2
    rcases eq_zero_or_eq_one (min'_le _ _ hmem) with hx | hx
    · rw [hx] at hnot
      exact absurd h0T hnot
    · exact hx
  have hinj := parkSpots_injective hf
  constructor
  · rintro ⟨i, hi, hpi⟩
    rcases eq_zero_or_eq_one ha with h0 | h1
    · right
      rw [← hinj (hpi.trans (hpb h0).symm)]
      exact hi
    · exact Or.inl h1
  · rintro (h | h)
    · exact ⟨a, h, hpa.trans h⟩
    · rcases eq_zero_or_eq_one ha with h0 | h1
      · exact ⟨b, h, hpb h0⟩
      · exact ⟨a, h1, hpa.trans h1⟩

-- Since at most one car parks in spot `1`, the sum counts the parking functions in which some car
-- that prefers spot `1` parks there.
private theorem sum_q_one_eq_card (m : ℕ) :
    ∑ i : Fin (m + 2), q (m + 2) i 1 =
      (univ.filter fun f : Fin (m + 2) → Fin (m + 2) =>
        IsParkingFunction _ f ∧ ∃ i, f i = 1 ∧ parkSpots f i = 1).card := by
  classical
  have hq (i : Fin (m + 2)) : q (m + 2) i 1 = (univ.filter fun f : Fin (m + 2) → Fin (m + 2) =>
      IsParkingFunction _ f ∧ f i = 1 ∧ IsLuckyCar f i).card := by
    rw [q, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [hq, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [← card_filter]
  by_cases hf : IsParkingFunction _ f
  · by_cases h : ∃ i, f i = 1 ∧ parkSpots f i = 1
    · obtain ⟨i, hi, hpi⟩ := h
      rw [ite_eq_left ⟨hf, i, hi, hpi⟩, card_eq_one]
      refine ⟨i, eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hf, hi, hpi.trans hi.symm⟩, fun j hj => ?_⟩⟩
      obtain ⟨-, hj1, hpj⟩ := (mem_filter.mp hj).2
      exact parkSpots_injective hf ((show parkSpots f j = f j from hpj).trans (hj1.trans hpi.symm))
    · rw [ite_eq_right fun h' => h h'.2, card_eq_zero, filter_eq_empty_iff]
      rintro j - ⟨-, hj1, hpj⟩
      exact h ⟨j, hj1, (show parkSpots f j = f j from hpj).trans hj1⟩
  · rw [ite_eq_right fun h' => hf h'.1, card_eq_zero, filter_eq_empty_iff]
    rintro j - ⟨h', -⟩
    exact hf h'

-- The subsets of `S` that are nonempty and do not contain both `a` and `b`.
private theorem card_pairFree_subsets {α : Type*} [DecidableEq α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (S.powerset.filter fun Z => Z.Nonempty ∧ ¬(a ∈ Z ∧ b ∈ Z)).card =
      3 * 2 ^ (S.card - 2) - 1 := by
  have hsub : ({a, b} : Finset α) ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  have h2 : 2 ≤ S.card := by simpa [card_pair hab] using card_le_card hsub
  have hboth : (S.powerset.filter fun Z => a ∈ Z ∧ b ∈ Z) = Icc {a, b} S := by
    ext Z
    simp only [mem_filter, mem_powerset, mem_Icc, insert_subset_iff, singleton_subset_iff]
    tauto
  have hsplit := card_filter_add_card_filter_not (s := S.powerset) (fun Z => a ∈ Z ∧ b ∈ Z)
  rw [hboth, card_Icc_finset hsub, card_pair hab, card_powerset] at hsplit
  have hne : (S.powerset.filter fun Z => Z.Nonempty ∧ ¬(a ∈ Z ∧ b ∈ Z)) =
      (S.powerset.filter fun Z => ¬(a ∈ Z ∧ b ∈ Z)).erase ∅ := by
    ext Z
    simp only [mem_filter, mem_erase, mem_powerset, nonempty_iff_ne_empty]
    tauto
  rw [hne, card_erase_of_mem (mem_filter.mpr ⟨empty_mem_powerset S, by simp⟩)]
  have h4 : 2 ^ S.card = 2 ^ (S.card - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel h2]
  omega

-- Fix the set `S` of cars preferring spot `0` or `1`. A preference map with this set is given by
-- the set `Z ⊆ S` of cars preferring spot `0` and the preferences, lowered by `2`, of the cars
-- outside `S`; it is a parking function exactly when `Z` is nonempty and the lowered preferences
-- form a partial parking function on `m` spots. Count those in which `a` and `b` do not both
-- prefer spot `0`.
private theorem low_fiber_card {m : ℕ} (S : Finset (Fin (m + 2))) {a b : Fin (m + 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (univ.filter fun f : Fin (m + 2) → Fin (m + 2) =>
        univ.filter (fun j => f j ≤ 1) = S ∧ IsParkingFunction _ f ∧ (f a = 1 ∨ f b = 1)).card =
      (3 * 2 ^ (S.card - 2) - 1) *
        Nat.card {g : Fin Sᶜ.card → Fin m // IsPartialParkingFunction _ _ g} := by
  classical
  let e := Sᶜ.orderIsoOfFin rfl
  let put (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) (j : Fin (m + 2)) :
      Fin (m + 2) :=
    if h : j ∈ S then (if j ∈ Z then 0 else 1) else (g (e.symm ⟨j, mem_compl.mpr h⟩)).addNat 2
  have put_e (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) (x : Fin Sᶜ.card) :
      put Z g (e x) = (g x).addNat 2 := by
    have hn := mem_compl.mp (e x).property
    simp only [put, dite_eq_right hn]
    change (g (e.symm (e x))).addNat 2 = _
    rw [e.symm_apply_apply]
  have put_S (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) {j : Fin (m + 2)}
      (hj : j ∈ S) : put Z g j = if j ∈ Z then 0 else 1 := by
    simp only [put, dite_eq_left hj]
  have put_out (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) {j : Fin (m + 2)}
      (hj : j ∉ S) : 2 ≤ (put Z g j).val := by
    simp only [put, dite_eq_right hj, Fin.val_addNat]
    omega
  have put_low (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) :
      univ.filter (fun j => put Z g j ≤ 1) = S := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    by_cases hj : j ∈ S
    · simp only [hj, iff_true, put_S Z g hj]
      split_ifs <;> simp
    · simp only [hj, iff_false, not_le, Fin.lt_def, Fin.val_one]
      have := put_out Z g hj
      omega
  have count_one (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) (hZ : Z ⊆ S) :
      (univ.filter fun j => (1 : Fin (m + 2)) ≤ put Z g j) = Zᶜ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    by_cases hj : j ∈ S
    · rw [put_S Z g hj]
      by_cases hz : j ∈ Z <;> simp [hz]
    · have hz : j ∉ Z := fun h => hj (hZ h)
      simp only [hz, not_false_eq_true, iff_true, Fin.le_def, Fin.val_one]
      have := put_out Z g hj
      omega
  have count_high (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) (k : Fin m) :
      (univ.filter fun j => k.addNat 2 ≤ put Z g j).card = (univ.filter fun x => k ≤ g x).card := by
    have h := card_filter_restrict Sᶜ e.toEquiv (fun j => k.addNat 2 ≤ put Z g j) (by
      intro j hj
      refine mem_compl.mpr fun hS => ?_
      rw [put_S Z g hS, Fin.le_def] at hj
      split_ifs at hj <;> simp at hj)
    rw [← h]
    refine congrArg card (filter_congr fun x _ => ?_)
    change k.addNat 2 ≤ put Z g (e x) ↔ _
    rw [put_e, Fin.le_def, Fin.le_def, Fin.val_addNat, Fin.val_addNat]
    omega
  have good (Z : Finset (Fin (m + 2))) (g : Fin Sᶜ.card → Fin m) (hZ : Z ⊆ S) :
      IsParkingFunction _ (put Z g) ↔ Z.Nonempty ∧ IsPartialParkingFunction _ _ g := by
    have hZc : Z.card ≤ m + 2 := by simpa using card_le_univ Z
    constructor
    · intro h
      refine ⟨?_, fun k => ?_⟩
      · have h1 := h 1
        rw [count_one Z g hZ, card_compl, Fintype.card_fin, Fin.val_one] at h1
        exact card_pos.mp (by omega)
      · have hk := h (k.addNat 2)
        rw [count_high, Fin.val_addNat] at hk
        omega
    · rintro ⟨hne, hg⟩ k
      have hkl := k.isLt
      by_cases hk0 : k.val = 0
      · rw [hk0, Nat.sub_zero]
        exact (card_filter_le _ _).trans (by simp)
      by_cases hk1 : k.val = 1
      · have hk : k = 1 := Fin.ext (by rw [hk1, Fin.val_one])
        rw [hk, count_one Z g hZ, card_compl, Fintype.card_fin, Fin.val_one]
        have := card_pos.mpr hne
        omega
      · let k' : Fin m := ⟨k.val - 2, by omega⟩
        have hk : k = k'.addNat 2 := Fin.ext (by simp only [k', Fin.val_addNat]; omega)
        rw [hk, count_high, Fin.val_addNat]
        have := hg k'
        omega
  have hP := card_pairFree_subsets S ha hb hab
  rw [← hP, Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_product]
  symm
  refine card_nbij (fun p => put p.1 p.2) ?_ ?_ ?_
  · rintro ⟨Z, g⟩ hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    obtain ⟨hne, hnot⟩ := (mem_filter.mp hp₁).2
    have hZ : Z ⊆ S := mem_powerset.mp (mem_filter.mp hp₁).1
    have hg := (mem_filter.mp hp₂).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, put_low Z g, (good Z g hZ).mpr ⟨hne, hg⟩, ?_⟩)
    change put Z g a = 1 ∨ put Z g b = 1
    rw [put_S Z g ha, put_S Z g hb]
    by_cases hza : a ∈ Z
    · have hzb : b ∉ Z := fun h => hnot ⟨hza, h⟩
      simp [hzb]
    · simp [hza]
  · rintro ⟨Z, g⟩ hp ⟨Z', g'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at hp hp'
    have h' : put Z g = put Z' g' := h
    have hZ : Z = Z' := by
      ext j
      by_cases hj : j ∈ S
      · have hj' := congrFun h' j
        rw [put_S Z g hj, put_S Z' g' hj] at hj'
        by_cases h1 : j ∈ Z <;> by_cases h2 : j ∈ Z' <;> simp_all [Fin.ext_iff]
      · exact ⟨fun h => absurd (hp.1.1 h) hj, fun h => absurd (hp'.1.1 h) hj⟩
    have hg : g = g' := by
      funext x
      have hx := congrArg Fin.val (congrFun h' (e x))
      rw [put_e, put_e, Fin.val_addNat, Fin.val_addNat] at hx
      exact Fin.ext (by omega)
    rw [hZ, hg]
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    obtain ⟨hlow, hpf, hab'⟩ := hf
    have memS (j : Fin (m + 2)) : j ∈ S ↔ f j ≤ 1 := by
      rw [← hlow]
      simp
    let Z := S.filter fun j => f j = 0
    have hout (x : Fin Sᶜ.card) : 2 ≤ (f (e x)).val := by
      have hn := mem_compl.mp (e x).property
      rw [memS, not_le, Fin.lt_def, Fin.val_one] at hn
      omega
    let g (x : Fin Sᶜ.card) : Fin m :=
      ⟨(f (e x)).val - 2, by have := (f (e x)).isLt; have := hout x; omega⟩
    have hput : put Z g = f := by
      funext j
      by_cases hj : j ∈ S
      · rw [put_S Z g hj]
        by_cases hz : j ∈ Z
        · rw [ite_eq_left hz]
          exact (mem_filter.mp hz).2.symm
        · rw [ite_eq_right hz]
          rcases eq_zero_or_eq_one ((memS j).mp hj) with h0 | h1
          · exact absurd (mem_filter.mpr ⟨hj, h0⟩) hz
          · exact h1.symm
      · obtain ⟨x, hx⟩ := e.surjective ⟨j, mem_compl.mpr hj⟩
        have hval := congrArg Subtype.val hx
        change (e x).val = j at hval
        rw [← hval, put_e]
        apply Fin.ext
        simp only [g, Fin.val_addNat]
        have := hout x
        omega
    have hZS : Z ⊆ S := filter_subset _ _
    obtain ⟨hne, hg⟩ := (good Z g hZS).mp (hput ▸ hpf)
    refine ⟨(Z, g), ?_, hput⟩
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset, mem_univ, true_and]
    refine ⟨⟨hZS, hne, fun ⟨hza, hzb⟩ => ?_⟩, hg⟩
    have h0a := (mem_filter.mp hza).2
    have h0b := (mem_filter.mp hzb).2
    rcases hab' with h | h
    · rw [h0a] at h
      exact absurd h (by simp)
    · rw [h0b] at h
      exact absurd h (by simp)

-- A parking function on `m + 2` spots has at least two cars preferring spot `0` or `1`.
private theorem two_le_card_low {m : ℕ} {f : Fin (m + 2) → Fin (m + 2)}
    (hf : IsParkingFunction _ f) : 2 ≤ (univ.filter fun j => f j ≤ 1).card := by
  have h := (isParkingFunction_iff_card_filter_le _ f).mp hf 1
  rwa [Fin.val_one] at h

-- The two least elements of a set with at least two elements.
private theorem exists_first_two {k : ℕ} (S : Finset (Fin k)) (hS : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ∀ j < b, j ≠ a → j ∉ S := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  have ha : S.min' hne ∈ S := min'_mem S hne
  have hne' : (S.erase (S.min' hne)).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  have hb' := min'_mem _ hne'
  refine ⟨S.min' hne, ha, _, mem_of_mem_erase hb', ?_, fun j hj hja hjS => ?_⟩
  · exact lt_of_le_of_ne (min'_le S _ (mem_of_mem_erase hb')) (ne_of_mem_erase hb').symm
  · exact (min'_le _ j (mem_erase.mpr ⟨hja, hjS⟩)).not_gt hj

/-- **Number of parking functions in which the second spot is lucky.** Number cars and spots
$0, \dots, n-1$, and let $q_n(i, j)$ be the number of parking functions of length $n$ in which
car $i$ prefers spot $j$ and parks there. Then for every $n \ge 2$, in $\mathbb{Q}$,
$$\sum_{i=0}^{n-1} q_n(i, 1) = \frac{3}{4}(n + 1)^{n-1} - \frac{1}{4}(n - 1)^{n-1}.$$
Since at most one car parks in spot $1$, the left side is the number of parking functions of
length $n$ in which the second spot is lucky, that is, the car parking there preferred it.

Source: Steve Butler et al., "Lucky Cars and Lucky Spots in
Parking Functions", Theorem 12. -/
public theorem sum_q_second_spot (n : ℕ) (hn : 2 ≤ n) :
    (∑ i : Fin n, (q n i ⟨1, hn⟩ : ℚ)) =
      3 / 4 * ((n + 1 : ℚ)) ^ (n - 1) -
        1 / 4 * ((n : ℚ) - 1) ^ (n - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (⟨1, hn⟩ : Fin (m + 2)) = 1 := Fin.ext (Fin.val_one m).symm
  rw [h1, ← Nat.cast_sum, sum_q_one_eq_card]
  -- Group the parking functions by the set of cars preferring spot `0` or `1`.
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (m + 2) → Fin (m + 2) =>
      univ.filter fun j => f j ≤ 1) (t := (univ : Finset (Fin (m + 2))).powerset)
    (fun _ _ => mem_powerset.mpr (subset_univ _))]
  have hfib (S : Finset (Fin (m + 2))) :
      ((univ.filter fun f : Fin (m + 2) → Fin (m + 2) =>
          IsParkingFunction _ f ∧ ∃ i, f i = 1 ∧ parkSpots f i = 1).filter
            fun f => (univ.filter fun j => f j ≤ 1) = S).card =
        if 2 ≤ S.card then (3 * 2 ^ (S.card - 2) - 1) *
          Nat.card {g : Fin Sᶜ.card → Fin m // IsPartialParkingFunction _ _ g} else 0 := by
    split_ifs with hS
    · obtain ⟨a, ha, b, hb, hab, hfirst⟩ := exists_first_two S hS
      rw [← low_fiber_card S ha hb hab.ne, filter_filter]
      refine congrArg card (filter_congr fun f _ => ?_)
      constructor
      · rintro ⟨⟨hf, hspot⟩, hlow⟩
        have memS (j : Fin (m + 2)) : j ∈ S ↔ f j ≤ 1 := by
          rw [← hlow]
          simp
        refine ⟨hlow, hf, (spotOne_lucky_iff hf hab ((memS a).mp ha) ((memS b).mp hb)
          fun j hj hja => ?_).mp hspot⟩
        exact lt_of_not_ge fun h => hfirst j hj hja ((memS j).mpr h)
      · rintro ⟨hlow, hf, hab'⟩
        have memS (j : Fin (m + 2)) : j ∈ S ↔ f j ≤ 1 := by
          rw [← hlow]
          simp
        refine ⟨⟨hf, (spotOne_lucky_iff hf hab ((memS a).mp ha) ((memS b).mp hb)
          fun j hj hja => ?_).mpr hab'⟩, hlow⟩
        exact lt_of_not_ge fun h => hfirst j hj hja ((memS j).mpr h)
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro f hf hlow
      exact hS (hlow ▸ two_le_card_low (mem_filter.mp hf).2.1)
  rw [sum_congr rfl fun S _ => hfib S, Nat.cast_sum]
  -- Evaluate the fibers in `ℚ`.
  set N : ℚ := m + 1 with hNdef
  have hN : N ≠ 0 := by rw [hNdef]; positivity
  let g (ℓ : ℕ) : ℚ := (3 / 4 * 2 ^ ℓ - 1) * ((ℓ : ℚ) - 1) * N ^ ((m : ℤ) + 1 - ℓ)
  have hterm (S : Finset (Fin (m + 2))) :
      ((if 2 ≤ S.card then (3 * 2 ^ (S.card - 2) - 1) *
          Nat.card {g : Fin Sᶜ.card → Fin m // IsPartialParkingFunction _ _ g} else 0 : ℕ) : ℚ) =
        g S.card - if S = ∅ then g 0 else 0 := by
    have hc : Sᶜ.card = m + 2 - S.card := by rw [card_compl, Fintype.card_fin]
    have hSle : S.card ≤ m + 2 := by simpa using card_le_univ S
    by_cases h2 : 2 ≤ S.card
    · have hS0 : S ≠ ∅ := fun h => by rw [h, card_empty] at h2; omega
      have hle : Sᶜ.card ≤ m := by omega
      have h3 : 1 ≤ 3 * 2 ^ (S.card - 2) := by
        have := Nat.one_le_two_pow (n := S.card - 2)
        omega
      rw [ite_eq_left h2, ite_eq_right hS0, sub_zero, Nat.cast_mul, Boundary.partial_rat _ _ hle,
        Nat.cast_sub h3, hc]
      have hexp : (((m + 2 - S.card : ℕ) : ℤ) - 1) = (m : ℤ) + 1 - S.card := by omega
      have hpow : (2 : ℚ) ^ S.card = 2 ^ (S.card - 2) * 4 := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel h2]
      rw [hexp, Nat.cast_sub hSle]
      simp only [g, hpow, ← hNdef]
      push_cast
      ring
    · rw [ite_eq_right h2, Nat.cast_zero]
      by_cases hS0 : S = ∅
      · rw [ite_eq_left hS0, hS0, card_empty, sub_self]
      · have hcard : S.card = 1 := by
          have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
          omega
        rw [ite_eq_right hS0, sub_zero, hcard]
        simp [g]
  rw [sum_congr rfl fun S _ => hterm S, sum_sub_distrib, sum_ite_eq' _ ∅,
    ite_eq_left (empty_mem_powerset _)]
  -- The binomial theorem and its derivative over the subsets of the cars.
  set x₂ : ℚ := 2 * N⁻¹ with hx₂
  set x₁ : ℚ := N⁻¹ with hx₁
  have hfac (ℓ : ℕ) : N ^ ((m : ℤ) + 1 - ℓ) = N ^ (m + 1) * N⁻¹ ^ ℓ := by
    rw [show (m : ℤ) + 1 - ℓ = ((m + 1 : ℕ) : ℤ) + -(ℓ : ℤ) by push_cast; ring,
      zpow_add₀ hN, zpow_neg, zpow_natCast, zpow_natCast, inv_pow]
  have hg (ℓ : ℕ) : g ℓ = 3 / 4 * N ^ (m + 1) * ((ℓ : ℚ) * x₂ ^ ℓ - x₂ ^ ℓ) -
      N ^ (m + 1) * ((ℓ : ℚ) * x₁ ^ ℓ - x₁ ^ ℓ) := by
    simp only [g, hfac ℓ, hx₂, hx₁, mul_pow]
    ring
  simp only [hg, sum_sub_distrib, ← mul_sum]
  obtain ⟨hs₂, hm₂⟩ := Boundary.subset_moments (univ : Finset (Fin (m + 2))) x₂
  obtain ⟨hs₁, hm₁⟩ := Boundary.subset_moments (univ : Finset (Fin (m + 2))) x₁
  rw [card_univ, Fintype.card_fin] at hs₂ hm₂ hs₁ hm₁
  rw [hs₂, hm₂, hs₁, hm₁, show m + 2 - 1 = m + 1 from rfl]
  have key₂ : ((m + 2 : ℕ) : ℚ) * x₂ * (1 + x₂) ^ (m + 1) - (1 + x₂) ^ (m + 2) =
      (1 + x₂) ^ (m + 1) := by
    have h : ((m + 2 : ℕ) : ℚ) * x₂ - (1 + x₂) = 1 := by
      rw [hx₂, hx₁, hNdef]
      push_cast
      field_simp
      ring
    rw [pow_succ]
    linear_combination (1 + x₂) ^ (m + 1) * h
  have key₁ : ((m + 2 : ℕ) : ℚ) * x₁ * (1 + x₁) ^ (m + 1) - (1 + x₁) ^ (m + 2) = 0 := by
    have h : ((m + 2 : ℕ) : ℚ) * x₁ - (1 + x₁) = 0 := by
      rw [hx₁, hNdef]
      push_cast
      field_simp
      ring
    rw [pow_succ]
    linear_combination (1 + x₁) ^ (m + 1) * h
  have hpow : N ^ (m + 1) * (1 + x₂) ^ (m + 1) = (N + 2) ^ (m + 1) := by
    rw [← mul_pow]
    congr 1
    rw [hx₂, hx₁]
    field_simp
  have hR₁ : ((m + 2 : ℕ) : ℚ) + 1 = N + 2 := by
    rw [hNdef]
    push_cast
    ring
  have hR₂ : ((m + 2 : ℕ) : ℚ) - 1 = N := by
    rw [hNdef]
    push_cast
    ring
  rw [key₂, key₁, hR₁, hR₂]
  simp only [pow_zero, Nat.cast_zero, zero_mul]
  linear_combination (3 / 4 : ℚ) * hpow

end MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted
