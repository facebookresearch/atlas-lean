/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Combinatorics.Shamir.Avoidance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.GameTheory.ShapleyRandomOrder

/-! # Exposure traces in a uniform vertex order -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Reading the blocks of a matching in a random vertex order -/

section
open Finset

/-- **Arrival times for vertices in rows.** An order on $n$ labelled rows of three slots is a
bijection from the row-slot pairs to the integers $0,\ldots,3n-1$, interpreted as arrival times.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
abbrev VertexOrder (n : ℕ) := (Fin n × Fin 3) ≃ Fin (3 * n)

private lemma exists_first {n : ℕ} (σ : VertexOrder n) (i : Fin n) :
    ∃ c : Fin 3, ∀ d : Fin 3, σ (i, c) ≤ σ (i, d) := by
  obtain ⟨c, _, hc⟩ := univ.exists_min_image (fun c : Fin 3 => σ (i, c)) univ_nonempty
  exact ⟨c, fun d => hc d (mem_univ d)⟩

/-- **Earliest slot in a row.** In a bijective assignment of arrival times to the $3n$ row-slot
pairs, this is the unique slot in a specified row with the smallest assigned time.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
noncomputable def firstSlot {n : ℕ} (σ : VertexOrder n) (i : Fin n) : Fin 3 :=
  (exists_first σ i).choose

private lemma first_le {n : ℕ} (σ : VertexOrder n) (i : Fin n) (d : Fin 3) :
    σ (i, firstSlot σ i) ≤ σ (i, d) := (exists_first σ i).choose_spec d

private lemma first_unique {n : ℕ} (σ : VertexOrder n) (i : Fin n) {c : Fin 3}
    (h : ∀ d : Fin 3, σ (i, c) ≤ σ (i, d)) : firstSlot σ i = c :=
  congrArg Prod.snd (σ.injective ((first_le σ i c).antisymm (h _)))

/-- **Arrival time of a row.** For a row of three slots in a bijective ordering of the $3n$ slots,
its arrival time is the minimum of its three slot times.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
noncomputable def rowTime {n : ℕ} (σ : VertexOrder n) (i : Fin n) := σ (i, firstSlot σ i)

private lemma rowTime_injective {n : ℕ} (σ : VertexOrder n) : Function.Injective (rowTime σ) :=
  fun _ _ h => congrArg Prod.fst (σ.injective h)

/-- **Rows arriving after a specified row.** For row arrival times $t_i$, the rows later than row
$i$ form the set $\{j:t_i<t_j\}$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
noncomputable def laterRows {n : ℕ} (σ : VertexOrder n) (i : Fin n) :=
  univ.filter fun j => rowTime σ i < rowTime σ j

private lemma later_card_lt {n : ℕ} (σ : VertexOrder n) (i : Fin n) : (laterRows σ i).card < n := by
  have h : laterRows σ i ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun he => by
    have hi : i ∈ laterRows σ i := he ▸ mem_univ i
    exact lt_irrefl _ (mem_filter.mp hi).2⟩
  simpa using card_lt_card h

private lemma later_card_anti {n : ℕ} {σ : VertexOrder n} {i j : Fin n}
    (hij : rowTime σ i < rowTime σ j) : (laterRows σ j).card < (laterRows σ i).card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, hij.trans (mem_filter.mp hk).2⟩, ?_⟩
  intro he
  have hj : j ∈ laterRows σ i := mem_filter.mpr ⟨mem_univ _, hij⟩
  rw [← he] at hj
  exact lt_irrefl _ (mem_filter.mp hj).2

/-- **Reverse rank of a matching row.** For a bijective order on $n$ rows of three slots, this is
the permutation sending row $i$ to the number of rows arriving strictly after it. Rank zero is the
last row to arrive.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
noncomputable def blockRank {n : ℕ} (σ : VertexOrder n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (⟨(laterRows σ i).card, later_card_lt σ i⟩ : Fin n)) <|
    Finite.injective_iff_bijective.mp fun i j h => by
      have hc := congrArg Fin.val h
      rcases lt_trichotomy (rowTime σ i) (rowTime σ j) with hlt | heq | hgt
      · exact ((later_card_anti hlt).ne hc.symm).elim
      · exact rowTime_injective σ heq
      · exact ((later_card_anti hgt).ne hc).elim

-- Relabel rows and their coordinates without changing any arrival times.
private def relabel {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 3)) :
    Equiv.Perm (VertexOrder n) := Equiv.equivCongr (π.prodCongr τ) (Equiv.refl _)

private lemma time_relabel {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 3))
    (σ : VertexOrder n) (i : Fin n) (d : Fin 3) : relabel π τ σ (π i, τ d) = σ (i, d) := by
  change σ (π.symm (π i), τ.symm (τ d)) = σ (i, d)
  simp

private lemma slot_relabel {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 3))
    (σ : VertexOrder n) (i : Fin n) : firstSlot (relabel π τ σ) (π i) = τ (firstSlot σ i) := by
  apply first_unique
  intro d
  obtain ⟨c, rfl⟩ := τ.surjective d
  simpa only [time_relabel] using first_le σ i c

private lemma row_relabel {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 3))
    (σ : VertexOrder n) (i : Fin n) : rowTime (relabel π τ σ) (π i) = rowTime σ i := by
  simp only [rowTime, slot_relabel, time_relabel]

private lemma rank_relabel {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 3))
    (σ : VertexOrder n) (i : Fin n) : blockRank (relabel π τ σ) (π i) = blockRank σ i := by
  apply Fin.ext
  change (laterRows (relabel π τ σ) (π i)).card = (laterRows σ i).card
  symm
  apply card_equiv π
  intro j
  simp [laterRows, row_relabel]

private lemma rank_relabel_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin 3))
    (σ : VertexOrder n) : blockRank (relabel π τ σ) = π.symm.trans (blockRank σ) := by
  ext j
  obtain ⟨i, rfl⟩ := π.surjective j
  simp only [rank_relabel, Equiv.trans_apply, Equiv.symm_apply_apply]

-- Read the whole order of the rows and the leading coordinate at a specified reversed rank.
private noncomputable def rankObservation {n : ℕ} (j : Fin n) (σ : VertexOrder n) :
    Equiv.Perm (Fin n) × Fin 3 := (blockRank σ, firstSlot σ ((blockRank σ).symm j))

private lemma observation_relabel {n : ℕ} (j : Fin n) (π : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin 3)) (σ : VertexOrder n) :
    rankObservation j (relabel π τ σ) =
      (π.symm.trans (rankObservation j σ).1, τ (rankObservation j σ).2) := by
  simp only [rankObservation, rank_relabel_eq, Equiv.symm_trans_apply, Equiv.symm_symm,
    slot_relabel]

private lemma observation_fiber_eq {n : ℕ} (j : Fin n) (s t : Equiv.Perm (Fin n) × Fin 3) :
    (univ.filter (fun σ => rankObservation j σ = s)).card =
      (univ.filter (fun σ => rankObservation j σ = t)).card := by
  classical
  let π := s.1.trans t.1.symm
  let τ := Equiv.swap s.2 t.2
  let e := (Equiv.equivCongr π (Equiv.refl (Fin n))).prodCongr τ
  have he (b : Equiv.Perm (Fin n) × Fin 3) : e b = (π.symm.trans b.1, τ b.2) := by
    apply Prod.ext
    · ext i
      rfl
    · rfl
  have hst : e s = t := by
    rw [he]
    apply Prod.ext
    · ext i
      simp [π]
    · exact Equiv.swap_apply_left _ _
  apply card_equiv (relabel π τ)
  intro σ
  simp only [mem_filter, mem_univ, true_and, observation_relabel, ← he, ← hst, e.injective.eq_iff]

-- Under the uniform vertex order the row order is uniform, and its leader at each rank is uniform
-- and independent of the entire row order. This count applies to every joint event, not only atoms.
private lemma uniform_rank_observation {n : ℕ} (j : Fin n)
    (S : Finset (Equiv.Perm (Fin n) × Fin 3)) :
    (univ.filter (fun σ => rankObservation j σ ∈ S)).card *
        Fintype.card (Equiv.Perm (Fin n) × Fin 3) = S.card * Fintype.card (VertexOrder n) := by
  classical
  let base : Equiv.Perm (Fin n) × Fin 3 := (Equiv.refl _, 0)
  let m := (univ.filter (fun σ => rankObservation j σ = base)).card
  have hf (t : Equiv.Perm (Fin n) × Fin 3) :
      (univ.filter (fun σ => rankObservation j σ = t)).card = m := observation_fiber_eq j t base
  have count (T : Finset (Equiv.Perm (Fin n) × Fin 3)) :
      (univ.filter (fun σ => rankObservation j σ ∈ T)).card = T.card * m := by
    rw [← sum_card_fiberwise_eq_card_filter univ T (rankObservation j)]
    simp [hf]
  have total := count univ
  simp only [mem_univ, filter_true, card_univ] at total
  rw [count, total]
  ac_rfl

-- Suffix membership is determined by the observed row order.
private lemma laterRows_iff_rank {n : ℕ} {σ : VertexOrder n} {i b : Fin n} :
    b ∈ laterRows σ i ↔ blockRank σ b < blockRank σ i := by
  simp only [laterRows, mem_filter, mem_univ, true_and]
  change _ ↔ (laterRows σ b).card < (laterRows σ i).card
  refine ⟨later_card_anti, fun h => ?_⟩
  rcases lt_trichotomy (rowTime σ i) (rowTime σ b) with hl | he | hg
  · exact hl
  · obtain rfl := rowTime_injective σ he
    exact (lt_irrefl _ h).elim
  · exact (h.not_ge (later_card_anti hg).le).elim

-- The leading coordinate realizes the row minimum in the original vertex order.
private lemma firstSlot_min {n : ℕ} (σ : VertexOrder n) (i : Fin n) (d : Fin 3) :
    σ (i, firstSlot σ i) ≤ σ (i, d) := first_le σ i d

-- Comparing row minima is equivalent to comparing their reversed ranks in the opposite order.
private lemma blockRank_lt_iff {n : ℕ} {σ : VertexOrder n} {i b : Fin n} :
    blockRank σ b < blockRank σ i ↔ σ (i, firstSlot σ i) < σ (b, firstSlot σ b) := by
  exact (@laterRows_iff_rank _ σ i b).symm.trans
    (Finset.mem_filter.trans (and_iff_right (mem_univ b)))

-- Count the suffix by mapping it to the initial interval of the reversed rank.
private lemma laterRows_card {n : ℕ} (σ : VertexOrder n) (i : Fin n) :
    (laterRows σ i).card = (blockRank σ i).val := by
  rw [← Fin.card_Iio (blockRank σ i)]
  exact card_equiv (blockRank σ) (fun b => (@laterRows_iff_rank _ σ i b).trans mem_Iio.symm)

end

/-! ## Joint law of a leading vertex and the suffix of matching edges -/

section
open Finset MathlibExt.GameTheory.ShapleyValue

private def before {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  univ.filter fun x => π x < π i

private lemma before_card {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (before π i).card = (π i).val := by
  rw [← Fin.card_Iio (π i)]
  apply card_equiv π
  intro x
  simp [before]

private lemma before_count {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => before π i = S)).card =
      S.card.factorial * (n - 1 - S.card).factorial := by
  classical
  let e₀ := finCongr (Fintype.card_fin n)
  let e := (Equiv.symmEquiv (Fin n) (Fin n)).trans (Equiv.equivCongr e₀.symm (Equiv.refl (Fin n)))
  have he (π : Equiv.Perm (Fin n)) : before π i = predecessors (e π) i := by
    ext x
    simp only [before, mem_predecessors, mem_filter, mem_univ, true_and]
    change (π x).val < (π i).val ↔ (π x).val < (π i).val
    rfl
  have h := card_orders_predecessors_eq i S hi
  rw [Fintype.card_subtype] at h
  conv_rhs at h => rw [Fintype.card_fin]
  apply Eq.trans _ h
  apply card_equiv e
  intro π
  simp only [mem_filter, mem_univ, true_and, he]

private lemma observed_before {n : ℕ} (σ : VertexOrder n) (i : Fin n) :
    before (blockRank σ) i = laterRows σ i := by
  ext x
  simp [before, laterRows_iff_rank]

-- Fix the vertex (i,d). For any family of j-subsets of the other rows, this counts vertex orders
-- with this vertex first in its row and with the set of later rows in that family.
open Classical in
private lemma leader_suffix_count {n : ℕ} (i : Fin n) (d : Fin 3) (j : Fin n)
    (B : Finset (Finset (Fin n))) (hB : B ⊆ (univ.erase i).powersetCard j.val) :
    (univ.filter (fun σ : VertexOrder n => firstSlot σ i = d ∧ laterRows σ i ∈ B)).card *
        (3 * n * (n - 1).choose j.val) = B.card * Fintype.card (VertexOrder n) := by
  let P := univ.filter (fun π : Equiv.Perm (Fin n) => before π i ∈ B)
  let S := P ×ˢ ({d} : Finset (Fin 3))
  have hP : P.card = B.card * (j.val.factorial * (n - 1 - j.val).factorial) := by
    rw [show P = _ from rfl, ← sum_card_fiberwise_eq_card_filter univ B (fun π => before π i)]
    have hval (J : Finset (Fin n)) (hJ : J ∈ B) :
        (univ.filter (fun π : Equiv.Perm (Fin n) => before π i = J)).card =
          j.val.factorial * (n - 1 - j.val).factorial := by
      obtain ⟨hJi, hcard⟩ := mem_powersetCard.mp (hB hJ)
      rw [before_count i J (fun hi => (notMem_erase i univ) (hJi hi)), hcard]
    simp [sum_congr rfl hval]
  have hobs (σ : VertexOrder n) :
      rankObservation j σ ∈ S ↔ firstSlot σ i = d ∧ laterRows σ i ∈ B := by
    simp only [S, P, mem_product, mem_filter, mem_univ, true_and, mem_singleton, rankObservation,
      observed_before]
    have hrank (h : laterRows σ i ∈ B) : (blockRank σ).symm j = i := by
      apply (blockRank σ).symm_apply_eq.mpr
      apply Fin.ext
      exact ((mem_powersetCard.mp (hB h)).2.symm.trans (before_card (blockRank σ) i ▸
        congrArg card (observed_before σ i).symm))
    constructor
    · rintro ⟨h, hd⟩
      exact ⟨hrank h ▸ hd, h⟩
    · rintro ⟨hd, h⟩
      exact ⟨h, (hrank h).symm ▸ hd⟩
  have h := uniform_rank_observation j S
  simp only [hobs, S, card_product, card_singleton, mul_one, hP, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin] at h
  have hfac := Nat.choose_mul_factorial_mul_factorial (n := n - 1) (k := j.val) (by omega)
  have hn := Nat.mul_factorial_pred (show n ≠ 0 by have hj := i.isLt; omega)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos j.val.factorial_pos (n - 1 - j.val).factorial_pos)
  calc
    _ = (univ.filter (fun σ : VertexOrder n => firstSlot σ i = d ∧ laterRows σ i ∈ B)).card *
        (n * ((n - 1).choose j.val * j.val.factorial * (n - 1 - j.val).factorial) * 3) := by ring
    _ = _ := by rw [hfac, hn, h]; ring

end

/-! ## The probabilities of the generic layers of a random matching order -/

section
open Finset

private lemma order_card_pos {n : ℕ} : 0 < Fintype.card (VertexOrder n) := by
  let σ : VertexOrder n := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  exact Fintype.card_pos_iff.mpr ⟨σ⟩

open Classical in
private lemma leader_suffix_probability {n : ℕ} (i : Fin n) (d : Fin 3) (j : Fin n)
    (B : Finset (Finset (Fin n))) (hB : B ⊆ (univ.erase i).powersetCard j.val) :
    ((univ.filter (fun σ : VertexOrder n => firstSlot σ i = d ∧ laterRows σ i ∈ B)).card : ℝ) /
        Fintype.card (VertexOrder n) =
      ((B.card : ℝ) / ((univ.erase i).powersetCard j.val).card) / (3 * n) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hj : j.val ≤ n - 1 := by have h := j.isLt; omega
  have hp : (0 : ℝ) < Fintype.card (VertexOrder n) := by exact_mod_cast order_card_pos (n := n)
  have hc : (0 : ℝ) < (n - 1).choose j.val := by exact_mod_cast Nat.choose_pos hj
  have h := leader_suffix_count i d j B hB
  rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [div_div, div_eq_div_iff hp.ne' (by positivity)]
  exact_mod_cast (by simpa [mul_assoc, mul_comm, mul_left_comm] using h)

-- The pivot is first and in a given layer with probability exactly one over the vertex count.
open Classical in
private lemma leader_layer_probability {n : ℕ} (i : Fin n) (d : Fin 3) (j : Fin n) :
    ((univ.filter (fun σ : VertexOrder n => firstSlot σ i = d ∧
      (laterRows σ i).card = j.val)).card : ℝ) / Fintype.card (VertexOrder n) = 1 / (3 * n) := by
  let L := (univ.erase i).powersetCard j.val
  have hpos : 0 < L.card := by
    rw [show L = _ from rfl, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin]
    exact Nat.choose_pos (by have h := j.isLt; omega)
  have hmem (σ : VertexOrder n) : laterRows σ i ∈ L ↔ (laterRows σ i).card = j.val := by
    apply mem_powersetCard.trans (and_iff_right _)
    intro b hb
    have h := (@laterRows_iff_rank _ σ i b).mp hb
    exact mem_erase.mpr ⟨fun he => lt_irrefl _ (he ▸ h), mem_univ _⟩
  have hL : ((L.card : ℝ) / L.card) = 1 := div_self (Nat.cast_ne_zero.mpr hpos.ne')
  have h := leader_suffix_probability i d j L (Subset.rfl)
  simp only [hmem] at h
  exact h.trans (congrArg (· / (3 * n : ℝ)) hL)

-- Given the layer and the leader, the probability of retaining specified rows is a binomial ratio.
open Classical in
private lemma leader_contains_probability {n : ℕ} (i : Fin n) (d : Fin 3) (j : Fin n)
    (C : Finset (Fin n)) (hi : i ∉ C) :
    ((univ.filter (fun σ : VertexOrder n => firstSlot σ i = d ∧
      (laterRows σ i).card = j.val ∧ C ⊆ laterRows σ i)).card : ℝ) / Fintype.card (VertexOrder n) =
      ((j.val.choose C.card : ℝ) / (n - 1).choose C.card) / (3 * n) := by
  let U := univ.erase i
  let L := U.powersetCard j.val
  let B := L.filter (C ⊆ ·)
  have hU : U.card = n - 1 := by simp [U, card_erase_of_mem]
  have hC : C ⊆ U := fun b hb => mem_erase.mpr ⟨fun h => hi (h ▸ hb), mem_univ _⟩
  have hmem (σ : VertexOrder n) : laterRows σ i ∈ B ↔
      (laterRows σ i).card = j.val ∧ C ⊆ laterRows σ i := by
    have hs : laterRows σ i ⊆ U := fun b hb => mem_erase.mpr
      ⟨fun he => (lt_irrefl _ (he ▸ (@laterRows_iff_rank _ σ i b).mp hb)), mem_univ _⟩
    simp only [B, L, mem_filter, mem_powersetCard, hs, true_and]
  have h := leader_suffix_probability i d j B (filter_subset _ _)
  simp only [hmem] at h
  apply h.trans
  congr 1
  have hj : j.val ≤ U.card := by rw [hU]; have hlt := j.isLt; omega
  by_cases hlen : C.card ≤ j.val
  · have hc := Nat.choose_pos (card_le_card hC)
    change (((U.powersetCard j.val).filter (C ⊆ ·)).card : ℝ) / (U.powersetCard j.val).card = _
    rw [card_filter_powersetCard_subset C U _ hC hlen, card_powersetCard, ← hU,
      div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hj).ne')
      (by exact_mod_cast hc.ne')]
    exact_mod_cast (by simpa [mul_comm] using (Nat.choose_mul (n := U.card) hlen).symm)
  · have hem : B = ∅ := eq_empty_iff_forall_notMem.mpr fun J hJ =>
      hlen ((card_le_card (mem_filter.mp hJ).2).trans_eq
        (mem_powersetCard.mp (mem_filter.mp hJ).1).2)
    simp [hem, Nat.choose_eq_zero_of_lt (lt_of_not_ge hlen)]

end

/-! ## Successive revelation of a partition into triples -/

section
open Finset

/-- **Labelling a triple matching by rows and slots.** A layout on $3n$ labelled vertices is a
bijection from $n$ labelled rows of three slots onto the vertices. Forgetting row and slot labels
gives a perfect matching.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, Theorem 4.2)][kahn2023shamir]. -/
abbrev Layout (n : ℕ) := (Fin n × Fin 3) ≃ Fin (3 * n)

/-- **Triple in a layout row.** For a layout $G$ and row $i$, its edge is
$\{G(i,0),G(i,1),G(i,2)\}$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, Theorem 4.2)][kahn2023shamir]. -/
@[expose] def rowEdge {n : ℕ} (G : Layout n) (i : Fin n) : Finset (Fin (3 * n)) :=
  univ.image fun c : Fin 3 => G (i, c)

/-- **Matching edge at a vertex.** For a layout $G$ and vertex $v$, this is the triple in the
unique row containing $v$. If $Y$ is its pair of partners, the full edge is $\{v\}\cup Y$.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Section 4, paragraph before (27))][kahn2023shamir]. -/
@[expose] def edgeAt {n : ℕ} (G : Layout n) (v : Fin (3 * n)) := rowEdge G (G.symm v).1

/-- **Unlabelled edges of a layout.** For a layout with $n$ rows of three vertices, take the set
of all its row triples, forgetting the labels on rows and on their slots.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, Theorem 4.2)][kahn2023shamir]. -/
@[expose] def layoutEdges {n : ℕ} (G : Layout n) := univ.image (rowEdge G)

private lemma mem_row {n : ℕ} {G : Layout n} {i : Fin n} {v : Fin (3 * n)} :
    v ∈ rowEdge G i ↔ (G.symm v).1 = i := by
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    simp
  · intro h
    apply mem_image.mpr
    refine ⟨(G.symm v).2, mem_univ _, ?_⟩
    rw [← h, Prod.mk.eta, G.apply_symm_apply]

/-- **Trace of a matching under a vertex order.** At reverse rank $j$, the trace gives the
matching triple from the row with exactly $j$ rows arriving after it. Each row arrives when the
order first encounters one of its vertices.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(38))][kahn2023shamir]. -/
@[expose]
noncomputable def edgeTrace {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (G : Layout n) (j : Fin n) :=
  rowEdge G ((blockRank (G.trans σ)).symm j)

/-- **Available vertices at a reverse rank.** Given an arbitrary trace $w$ of $n$ vertex sets on
$3n$ vertices, the vertices available at $j<n$ are those not belonging to $w(k)$ for any $k>j$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
@[expose] def available {n : ℕ} (j : Fin n) (w : Fin n → Finset (Fin (3 * n))) :=
  univ.filter fun v => ∀ k, j < k → v ∉ w k

/-- **Next exposed vertex.** Given a permutation of $3n$ vertices, a trace of $n$ vertex sets, and
$j<n$, choose the earliest available vertex in the permutation at rank $j$. If none is available,
return the vertex labelled $j$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
@[expose] noncomputable def pivot {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (j : Fin n)
    (w : Fin n → Finset (Fin (3 * n))) : Fin (3 * n) :=
  if h : (available j w).Nonempty then ((available j w).exists_min_image σ h).choose
  else ⟨j.val, by have hj := j.isLt; omega⟩

/-- **Available set depends only on exposed rows.** Two traces on $3n$ vertices agreeing at every
index strictly greater than $j$ have the same set of available vertices at reverse rank $j$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
lemma available_depends_on_past {n : ℕ} (j : Fin n) (w w' : Fin n → Finset (Fin (3 * n)))
    (h : ∀ k, j < k → w k = w' k) : available j w = available j w' := by
  ext v
  simp only [available, mem_filter, mem_univ, true_and]
  exact ⟨fun a k hk => h k hk ▸ a k hk, fun a k hk => (h k hk).symm ▸ a k hk⟩

/-- **Pivot depends only on exposed rows.** Fix a permutation of $3n$ vertices. Two traces
agreeing at every reverse rank strictly greater than $j$ have the same pivot at $j$, including
when the available sets are empty.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
lemma pivot_depends_on_past {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (j : Fin n)
    (w w' : Fin n → Finset (Fin (3 * n))) (h : ∀ k, j < k → w k = w' k) :
    pivot σ j w = pivot σ j w' := by simp only [pivot, available_depends_on_past j w w' h]

private lemma available_iff {n : ℕ} {σ : Equiv.Perm (Fin (3 * n))} {G : Layout n} {j : Fin n}
    {v : Fin (3 * n)} : v ∈ available j (edgeTrace σ G) ↔
      blockRank (G.trans σ) (G.symm v).1 ≤ j := by
  let r := blockRank (G.trans σ)
  simp only [available, mem_filter, mem_univ, true_and, edgeTrace, mem_row]
  constructor
  · intro h
    by_contra! hh
    exact h (r (G.symm v).1) hh (r.symm_apply_apply _).symm
  · intro h k hk he
    have hr : r (G.symm v).1 = k := r.eq_symm_apply.mp he
    exact (not_le_of_gt hk) (hr ▸ h)

private lemma pivot_trace {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (G : Layout n) (j : Fin n) :
    let e := G.trans σ
    let i := (blockRank e).symm j
    pivot σ j (edgeTrace σ G) = G (i, firstSlot e i) := by
  let e := G.trans σ
  let r := blockRank e
  let i := r.symm j
  let v := G (i, firstSlot e i)
  let S := available j (edgeTrace σ G)
  have hv : v ∈ S := (available_iff (σ := σ) (G := G) (j := j) (v := v)).mpr (by simp [v, i, r, e])
  have hmin (x : Fin (3 * n)) (hx : x ∈ S) : σ v ≤ σ x := by
    have hle : r (G.symm x).1 ≤ r i := by simpa [i] using (@available_iff _ σ G j x).mp hx
    have htime : e (i, firstSlot e i) ≤ e ((G.symm x).1, firstSlot e (G.symm x).1) := by
      exact le_of_not_gt fun h => hle.not_gt ((blockRank_lt_iff (σ := e) (i := _) (b := _)).mpr h)
    apply htime.trans
    simpa only [e, Equiv.trans_apply, Prod.mk.eta, G.apply_symm_apply] using
      firstSlot_min e (G.symm x).1 (G.symm x).2
  change pivot σ j (edgeTrace σ G) = v
  rw [pivot, dite_eq_left (show S.Nonempty from ⟨v, hv⟩)]
  have h := (S.exists_min_image σ ⟨v, hv⟩).choose_spec
  exact σ.injective ((h.2 _ hv).antisymm (hmin _ h.1))

/-- **Revealed triple contains the pivot.** In the trace of a layout under a vertex permutation,
let $T_j$ be the triple at reverse rank $j$ and $v_j$ the pivot. Then $T_j$ is the matching edge
containing $v_j$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
lemma trace_is_pivot_edge {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (G : Layout n) (j : Fin n) :
    edgeTrace σ G j = edgeAt G (pivot σ j (edgeTrace σ G)) := by
  simp [pivot_trace, edgeAt, edgeTrace]

/-- **A revealed triple is available.** For the trace of any layout under any vertex permutation,
the entire triple revealed at rank $j$ lies in the vertex set available at $j$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
lemma trace_subset_available {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (G : Layout n) (j : Fin n) :
    edgeTrace σ G j ⊆ available j (edgeTrace σ G) := by
  intro x hx
  apply (@available_iff _ σ G j x).mpr
  have hr := (mem_row (G := G) (i := _) (v := x)).mp hx
  rw [hr, Equiv.apply_symm_apply]

/-- **A trace determines the matching.** For any ordering of the vertices of a layout $G$, let
$T_j$ be the triple at reverse rank $j$. The set $\{T_j:0\le j<n\}$ equals the set of row
triples of $G$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (29)–(33))][kahn2023shamir]. -/
lemma trace_image {n : ℕ} (σ : Equiv.Perm (Fin (3 * n))) (G : Layout n) :
    univ.image (edgeTrace σ G) = layoutEdges G := by
  ext Y
  simp only [edgeTrace, layoutEdges, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ =>
    ⟨blockRank (G.trans σ) i, by simpa only [Equiv.symm_apply_apply] using h⟩⟩

/-- **Other rows met by a vertex set.** For a layout, a vertex $v$ and a vertex set $Y$, take the
rows containing at least one element of $Y$, then discard the row containing $v$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (34)–(38))][kahn2023shamir]. -/
@[expose] def contacts {n : ℕ} (G : Layout n) (v : Fin (3 * n)) (Y : Finset (Fin (3 * n))) :=
  (Y.image (fun x => (G.symm x).1)).erase (G.symm v).1

private lemma pivot_event_iff {n : ℕ} {σ : Equiv.Perm (Fin (3 * n))} {G : Layout n} {j : Fin n}
    {v : Fin (3 * n)} : pivot σ j (edgeTrace σ G) = v ↔
      firstSlot (G.trans σ) (G.symm v).1 = (G.symm v).2 ∧
      (laterRows (G.trans σ) (G.symm v).1).card = j.val := by
  rw [pivot_trace, laterRows_card, ← Fin.ext_iff]
  let e := G.trans σ
  let r := blockRank e
  change G (r.symm j, firstSlot e (r.symm j)) = v ↔ _
  rw [← G.eq_symm_apply, Prod.ext_iff]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨h ▸ hd, (r.symm_apply_eq.mp h).symm⟩
  · rintro ⟨hd, h⟩
    have hr := r.symm_apply_eq.mpr h.symm
    exact ⟨hr, hr.symm ▸ hd⟩

private lemma pivot_available_event_iff {n : ℕ} {σ : Equiv.Perm (Fin (3 * n))} {G : Layout n}
    {j : Fin n}
    {v : Fin (3 * n)} {Y : Finset (Fin (3 * n))} :
    pivot σ j (edgeTrace σ G) = v ∧ Y ⊆ available j (edgeTrace σ G) ↔
      firstSlot (G.trans σ) (G.symm v).1 = (G.symm v).2 ∧
        (laterRows (G.trans σ) (G.symm v).1).card = j.val ∧
          contacts G v Y ⊆ laterRows (G.trans σ) (G.symm v).1 := by
  let r := blockRank (G.trans σ)
  rw [pivot_event_iff]
  by_cases h : (laterRows (G.trans σ) (G.symm v).1).card = j.val
  · have hr : r (G.symm v).1 = j := Fin.ext ((laterRows_card ..).symm.trans h)
    suffices hh : Y ⊆ available j (edgeTrace σ G) ↔
        contacts G v Y ⊆ laterRows (G.trans σ) (G.symm v).1 by
      simp only [h, true_and, and_true, hh]
    constructor
    · intro hy b hb
      obtain ⟨hne, hh⟩ := mem_erase.mp hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
      apply (laterRows_iff_rank).mpr
      exact lt_of_le_of_ne (hr ▸ (available_iff).mp (hy hx)) (r.injective.ne hne)
    · intro hC x hx
      apply (available_iff).mpr
      by_cases he : (G.symm x).1 = (G.symm v).1
      · rw [he, hr]
      · exact hr ▸ ((laterRows_iff_rank).mp (hC (mem_erase.mpr ⟨he, mem_image_of_mem _ hx⟩))).le
  · simp [h]

end

/-! ## The vertex-order law for any matching on the common vertex set -/

section
open Finset Real

private def changeCoords {n : ℕ} (G : Layout n) :
    Equiv.Perm (Fin (3 * n)) ≃ VertexOrder n := Equiv.equivCongr G.symm (Equiv.refl _)

open Classical in
/-- **Uniform pivot at a given rank.** Fix a layout, a vertex $v$ and $0\le j<n$. Under a uniform
permutation of all $3n$ vertices, the probability that $v$ is the pivot at reverse rank $j$ is
$1/(3n)$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
lemma pivot_probability {n : ℕ} (G : Layout n) (v : Fin (3 * n)) (j : Fin n) :
    ((univ.filter (fun σ => pivot σ j (edgeTrace σ G) = v)).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin (3 * n))) = 1 / (3 * n) := by
  let b := G.symm v
  have h := leader_layer_probability b.1 b.2 j
  rw [Fintype.card_congr (changeCoords G)]
  apply Eq.trans _ h
  congr 2
  apply card_equiv (changeCoords G)
  intro σ
  simp only [mem_filter, mem_univ, true_and, pivot_event_iff]
  rfl

open Classical in
private lemma pivot_available_probability {n : ℕ} (G : Layout n) (v : Fin (3 * n))
    (Y : Finset (Fin (3 * n))) (j : Fin n) :
    ((univ.filter (fun σ => pivot σ j (edgeTrace σ G) = v ∧
      Y ⊆ available j (edgeTrace σ G))).card : ℝ) / Fintype.card (Equiv.Perm (Fin (3 * n))) =
      ((j.val.choose (contacts G v Y).card : ℝ) / (n - 1).choose (contacts G v Y).card) /
        (3 * n) := by
  let b := G.symm v
  have hi : b.1 ∉ contacts G v Y := notMem_erase _ _
  have h := leader_contains_probability b.1 b.2 j (contacts G v Y) hi
  rw [Fintype.card_congr (changeCoords G)]
  apply Eq.trans _ h
  congr 2
  apply card_equiv (changeCoords G)
  intro σ
  simp only [mem_filter, mem_univ, true_and, pivot_available_event_iff]
  rfl

open Classical in
/-- **Joint bound for a pivot and available partners.** Fix a layout, $v$, $Y$ and $0\le j<n$.
Under a uniform vertex permutation the chance that $v$ is the pivot at $j$ and all of $Y$ is
available there is at most $((j+1)/n)^2/(3n)$ if $Y$ meets exactly two rows other than the row of
$v$, and at most $1/(3n)$ otherwise.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 4, (35)–(38))][kahn2023shamir]. -/
lemma pivot_available_le {n : ℕ} (G : Layout n) (v : Fin (3 * n)) (Y : Finset (Fin (3 * n)))
    (j : Fin n) :
    ((univ.filter (fun σ => pivot σ j (edgeTrace σ G) = v ∧
      Y ⊆ available j (edgeTrace σ G))).card : ℝ) / Fintype.card (Equiv.Perm (Fin (3 * n))) ≤
      (if (contacts G v Y).card = 2 then (((j.val : ℝ) + 1) / n) ^ 2 else 1) / (3 * n) := by
  by_cases hc : (contacts G v Y).card = 2
  · rw [ite_eq_left hc, pivot_available_probability, hc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs : contacts G v Y ⊆ univ.erase (G.symm v).1 := fun b hb =>
      mem_erase.mpr ⟨ne_of_mem_erase hb, mem_univ _⟩
    have hbn := card_le_card hs
    simp only [hc, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hbn
    have hj : j.val ≤ n - 1 := by have h := j.isLt; omega
    apply (choose_ratio_le_pow (by omega : 0 < n - 1) hj 2).trans
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hnr : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h := Nat.cast_le (α := ℝ).mpr hj
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    linarith
  · rw [ite_eq_right hc, ← pivot_probability G v j]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    exact card_le_card fun σ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩

end

end MathlibExt.Combinatorics.Shamir
