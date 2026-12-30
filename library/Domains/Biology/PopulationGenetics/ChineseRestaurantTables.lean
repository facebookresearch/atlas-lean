/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.ChineseRestaurant

/-!
# The tables opened in the Chinese restaurant process

For `θ > 0`, in the Chinese restaurant process `crp θ hθ n`, customer `i`, counting from `0`,
opens a new table exactly when no earlier customer sits at its table. The number of tables is the
number of customers who open one, and the indicators of these events are independent, customer
`i` opening a table with probability `θ / (θ + i)`.

## Main result

* `ChineseRestaurant.card_parts_eq_card_opens_and_crp_map_opens`: the number of tables is the
  number of customers who open one, and the openings are independent Bernoulli events.

## References

* [N. Berestycki, *Recent Progress in Coalescent Theory* (proof of Theorem 2.10,
  pp. 58–59)][berestycki2009coalescent]
-/

public section

open Finset

namespace MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

/-- Customer `i` opens a table of `π`: no earlier customer sits at its table. -/
private def opens {n : ℕ} (π : Finpartition (univ : Finset (Fin n))) (i : Fin n) : Bool :=
  decide (∀ j < i, j ∉ π.part i)

/-- Membership in a part of a pulled-back partition. -/
private lemma mem_part_comap {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α → β) (P : Finpartition (univ : Finset β)) (a b : α) :
    a ∈ (P.comap f).part b ↔ f a ∈ P.part (f b) := by
  simp only [Finpartition.mem_part_iff_exists, Finpartition.mem_comap_parts]
  constructor
  · rintro ⟨C, ⟨-, B, hB, rfl⟩, ha, hb⟩
    exact ⟨B, hB, (mem_filter.1 ha).2, (mem_filter.1 hb).2⟩
  · rintro ⟨B, hB, ha, hb⟩
    exact ⟨univ.filter fun x ↦ f x ∈ B, ⟨⟨a, by simp [ha]⟩, B, hB, rfl⟩, by simp [ha],
      by simp [hb]⟩

/-- Seating customer `n` keeps the openings of the earlier customers, and customer `n` opens a
table exactly when the seating choice is a new table. -/
private lemma opens_seat {n : ℕ} (π : Finpartition (univ : Finset (Fin n)))
    (c : Option π.parts) : opens (seat π c) = Fin.snoc (α := fun _ ↦ Bool) (opens π) c.isNone := by
  have hmem (j k : Fin n) :
      Fin.castSucc j ∈ (seat π c).part (Fin.castSucc k) ↔ j ∈ π.part k := by
    rw [← mem_part_comap, comap_castSucc_seat]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    rcases c with _ | ⟨B, hB⟩
    · have hpart : (seat π none).part (Fin.last n) = {Fin.last n} :=
        (seat π none).part_eq_of_mem (by simp [seat]) (mem_singleton_self _)
      simp only [opens, hpart, mem_singleton, Option.isNone_none, decide_eq_true_eq]
      exact fun j hj ↦ hj.ne
    · have hpart : (seat π (some ⟨B, hB⟩)).part (Fin.last n) =
          insert (Fin.last n) (B.map Fin.castSuccEmb) :=
        (seat π (some ⟨B, hB⟩)).part_eq_of_mem (by simp [seat]) (mem_insert_self _ _)
      obtain ⟨b, hb⟩ := π.nonempty_of_mem_parts hB
      simp only [opens, hpart, Option.isNone_some, decide_eq_false_iff_not, not_forall,
        not_not]
      exact ⟨Fin.castSucc b, Fin.castSucc_lt_last b, mem_insert_of_mem (by simpa using hb)⟩
  | cast k =>
    rw [Fin.snoc_castSucc]
    simp only [opens]
    refine decide_eq_decide.2 ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
    · rw [← hmem]
      exact h _ (Fin.castSucc_lt_castSucc_iff.2 hj)
    · induction j using Fin.lastCases with
      | last => exact absurd hj (Fin.castSucc_lt_last k).not_gt
      | cast j =>
        rw [hmem]
        exact h j (Fin.castSucc_lt_castSucc_iff.1 hj)

/-- The tables of a partition are in bijection with the customers who open them. -/
private lemma card_parts_eq_card_opens {n : ℕ} (π : Finpartition (univ : Finset (Fin n))) :
    #π.parts = #(univ.filter fun i ↦ opens π i) := by
  refine card_bij (fun B hB ↦ B.min' (π.nonempty_of_mem_parts hB)) (fun B hB ↦ ?_)
    (fun B hB B' hB' h ↦ ?_) (fun i hi ↦ ?_)
  · have hpart : π.part (B.min' (π.nonempty_of_mem_parts hB)) = B :=
      π.part_eq_of_mem hB (min'_mem _ _)
    simp only [mem_filter, mem_univ, true_and, opens, hpart, decide_eq_true_eq]
    exact fun j hj hjB ↦ (min'_le _ _ hjB).not_gt hj
  · have h1 := π.part_eq_of_mem hB (min'_mem B (π.nonempty_of_mem_parts hB))
    have h2 := π.part_eq_of_mem hB' (min'_mem B' (π.nonempty_of_mem_parts hB'))
    rw [h] at h1
    exact h1.symm.trans h2
  · simp only [mem_filter, mem_univ, true_and, opens, decide_eq_true_eq] at hi
    have hB : π.part i ∈ π.parts := π.part_mem.2 (mem_univ i)
    refine ⟨π.part i, hB, le_antisymm (min'_le _ _ (π.mem_part_self.2 (mem_univ i))) ?_⟩
    refine le_min' _ _ _ fun j hj ↦ ?_
    by_contra hlt
    exact hi j (lt_of_not_ge hlt) hj

/-- The law of the opening of a table by customer `n`: `θ / (n + θ)` for an opening and
`n / (n + θ)` otherwise, whatever the partition of the earlier customers. -/
private lemma sum_seatChoice_isNone {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (π : Finpartition (univ : Finset (Fin n))) (t : Bool) :
    ∑ c, (if t = c.isNone then seatChoice θ hθ π c else 0) =
      ENNReal.ofReal (if t then θ / (θ + n) else n / (θ + n)) := by
  have hsum : ∑ B : π.parts, (#B.1 : ℝ) = n := by
    rw [sum_coe_sort π.parts (fun B ↦ (#B : ℝ))]
    exact_mod_cast (π.sum_card_parts.trans (by simp))
  rw [Fintype.sum_option]
  cases t
  · simp only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte, Option.isNone_some,
      zero_add, seatChoice, PMF.ofFintype_apply, seatWeight]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ ↦ by positivity), ← sum_div, hsum,
      add_comm θ]
  · simp only [Option.isNone_none, ↓reduceIte, Option.isNone_some, Bool.true_eq_false,
      sum_const_zero, add_zero, seatChoice, PMF.ofFintype_apply, seatWeight]
    rw [add_comm θ]

/-- **Bernoulli representation of the number of tables.** Fix $\theta > 0$ and $n$, and say
that customer $i \in \{0, \dots, n - 1\}$ opens a table of a partition $\pi$ of the customers
when no earlier customer sits at its table; let $I_i(\pi)$ be the indicator of this event.
Then the number of tables of every partition $\pi$ is the number of customers who open one,
$\sum_i I_i(\pi)$, and under the Chinese restaurant process `crp θ hθ n` the indicators
$I_0, \dots, I_{n-1}$ are independent, with $\mathbb{P}(I_i = 1) = \theta / (\theta + i)$: the
law of $(I_0, \dots, I_{n-1})$ gives each $b \in \{0, 1\}^n$ the probability
$\prod_i p_i(b_i)$, where $p_i(1) = \theta / (\theta + i)$ and $p_i(0) = i / (\theta + i)$.
With the customers counted from $1$, customer $i$ opens a table with probability
$\theta / (\theta + i - 1)$.

Source: [N. Berestycki, *Recent Progress in Coalescent Theory* (proof of Theorem 2.10,
pp. 58–59)][berestycki2009coalescent]. -/
theorem card_parts_eq_card_opens_and_crp_map_opens {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    let I : Finpartition (univ : Finset (Fin n)) → Fin n → Bool :=
      fun π i ↦ decide (∀ j < i, j ∉ π.part i)
    (∀ π, #π.parts = #(univ.filter fun i ↦ I π i)) ∧
      ∀ b : Fin n → Bool, (crp θ hθ n).map I b =
        ∏ i : Fin n, ENNReal.ofReal (if b i then θ / (θ + i) else i / (θ + i)) := by
  intro I
  refine ⟨card_parts_eq_card_opens, ?_⟩
  change ∀ b : Fin n → Bool, (crp θ hθ n).map opens b = _
  clear I
  induction n with
  | zero =>
    intro b
    have hb : b = opens (⊥ : Finpartition (univ : Finset (Fin 0))) := funext fun i ↦ i.elim0
    rw [hb]
    rw [crp, PMF.pure_map, PMF.pure_apply_self, Fin.prod_univ_zero]
  | succ n ih =>
    intro b
    have hsnoc (π : Finpartition (univ : Finset (Fin n))) (c : Option π.parts) :
        (b = Fin.snoc (α := fun _ ↦ Bool) (opens π) c.isNone) ↔
          (Fin.init b = opens π ∧ b (Fin.last n) = c.isNone) := by
      constructor
      · rintro rfl
        exact ⟨Fin.init_snoc _ _, Fin.snoc_last _ _⟩
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2, Fin.snoc_init_self]
    have hstep (π : Finpartition (univ : Finset (Fin n))) :
        (crpStep θ hθ π).map opens b =
          if Fin.init b = opens π then
            ENNReal.ofReal (if b (Fin.last n) then θ / (θ + n) else n / (θ + n))
          else 0 := by
      rw [crpStep, PMF.map_comp, PMF.map_apply, tsum_fintype]
      simp only [Function.comp_apply, opens_seat, hsnoc]
      by_cases h : Fin.init b = opens π
      · simp only [h, true_and, ↓reduceIte]
        exact sum_seatChoice_isNone hθ π _
      · simp only [h, false_and, ↓reduceIte, sum_const_zero]
    rw [crp, PMF.map_bind, PMF.bind_apply, tsum_fintype]
    simp only [hstep, mul_ite, mul_zero]
    rw [← sum_filter, ← sum_mul, Fin.prod_univ_castSucc]
    congr 1
    · trans ∏ i : Fin n, ENNReal.ofReal (if Fin.init b i then θ / (θ + i) else i / (θ + i))
      · rw [← ih (Fin.init b), PMF.map_apply, tsum_fintype, sum_filter]
        refine sum_congr rfl fun π _ ↦ ?_
        simp only [eq_comm]
      · rfl

end MathlibExt.Biology.PopulationGenetics.ChineseRestaurant
