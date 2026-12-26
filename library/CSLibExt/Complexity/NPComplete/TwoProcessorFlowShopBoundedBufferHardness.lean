/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to the two-processor flow-shop problem with bounded buffer

We derive the reduction here. For a PARTITION input of length `n - 1`, append `n + 1` zeros
so the two parts can have the same size `n`, even on empty input. Replace each entry `a` by
a job `(K * (2 * a + 1), 1)`, where `K` is a power of two larger than `2 * n + 1`. Write `H`
for half the total first-machine work of these jobs. Add two jobs `(1, H)` and set the
deadline to `2 * H + 2 * n + 1`.

* Given a partition, process each batch on machine one during a long operation on machine
  two. The last job of a batch finishes on machine one just as the first starts on machine
  two, so `n - 1` buffer slots suffice.
* Conversely, the two long operations leave only `2 * n + 1` units on machine two. The
  buffer bound forces a batch of `n` ordinary jobs to finish on machine one by time
  `H + 2 * n + 1`, the last one after time `H`. The ordinary jobs' first durations and `H`
  are multiples of `K`, so each batch must have first-machine work exactly `H`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer

open Finset

private def shop (js : List (ℕ × ℕ)) (H n : ℕ) : TwoProcessorFlowShopBoundedBufferInstance :=
  ((1, H) :: (1, H) :: js, 2 * H + 2 * n + 1, n - 1)

-- During one batch, run the ordinary jobs in index order on both machines.
private def earlier {m : ℕ} (s : Finset (Fin m)) (i : Fin m) := s.filter (· < i)

private theorem batch {m H n : ℕ} (hnpos : 0 < n) (w : Fin m → ℕ) (s : Finset (Fin m))
    (hs : s.card = n) (ht : ∑ i ∈ s, w i = H) (b : ℕ) (p q : Fin m → ℕ)
    (hp : ∀ i ∈ s, p i = b + ∑ j ∈ earlier s i, w j)
    (hq : ∀ i ∈ s, q i = b + H + (earlier s i).card) :
    (∀ i ∈ s, b ≤ p i ∧ p i + w i ≤ b + H ∧ b + H ≤ q i ∧ q i < b + H + n) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → p i + w i ≤ p j ∧ q i < q j) ∧
    ∀ u, ∃ i ∈ s, ¬(p i + w i ≤ u ∧ u < q i) := by
  have front (i : Fin m) (hi : i ∈ s) : insert i (earlier s i) ⊆ s :=
    insert_subset hi (filter_subset _ _)
  have hn (i : Fin m) : i ∉ earlier s i := by simp [earlier]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hw := sum_le_sum_of_subset (f := w) (front i hi)
    have hc := card_le_card (front i hi)
    rw [sum_insert (hn i), ht] at hw
    rw [card_insert_of_notMem (hn i), hs] at hc
    rw [hp i hi, hq i hi]
    omega
  · intro i hi j hj hij
    have h : insert i (earlier s i) ⊆ earlier s j := by
      refine insert_subset (mem_filter.mpr ⟨hi, hij⟩) ?_
      exact fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, ((mem_filter.mp hk).2.trans hij)⟩
    have hw := sum_le_sum_of_subset (f := w) h
    have hc := card_le_card h
    rw [sum_insert (hn i)] at hw
    rw [card_insert_of_notMem (hn i)] at hc
    rw [hp i hi, hp j hj, hq i hi, hq j hj]
    omega
  · intro u
    have hne : s.Nonempty := card_pos.mp (hs.symm ▸ hnpos)
    by_cases hu : u < b + H
    · obtain ⟨i, hi, hmax⟩ := s.exists_max_image id hne
      have he : insert i (earlier s i) = s := by
        refine Subset.antisymm (front i hi) fun j hj => ?_
        rcases (show j ≤ i from hmax j hj).eq_or_lt with h | h
        · exact mem_insert.mpr (.inl h)
        · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hj, h⟩))
      rw [← he, sum_insert (hn i)] at ht
      refine ⟨i, hi, ?_⟩
      rw [hp i hi]
      omega
    · obtain ⟨i, hi, hmin⟩ := s.exists_min_image id hne
      have he : earlier s i = ∅ := filter_eq_empty_iff.mpr fun j hj => not_lt.mpr (hmin j hj)
      refine ⟨i, hi, ?_⟩
      rw [hq i hi, he, card_empty]
      omega

private def starts {m : ℕ} (a b : ℕ) (p : Fin m → ℕ) : Fin (m + 2) → ℕ :=
  Fin.cases a (Fin.cases b p)

private theorem forward {js : List (ℕ × ℕ)} {H n : ℕ} (hn : 0 < n) (hH : 0 < H)
    (hw : ∀ i, 0 < (js.get i).1 ∧ (js.get i).2 = 1)
    (s : Finset (Fin js.length)) (hs : s.card = n) (hc : sᶜ.card = n)
    (ht : ∑ i ∈ s, (js.get i).1 = H) (hr : ∑ i ∈ sᶜ, (js.get i).1 = H) :
    TwoProcessorFlowShopBoundedBufferFeasible (shop js H n) := by
  let w (i : Fin js.length) := (js.get i).1
  let b := H + n + 1
  let group (i : Fin js.length) := if i ∈ s then s else sᶜ
  let base (i : Fin js.length) := if i ∈ s then 1 else b
  let p (i : Fin js.length) := base i + ∑ j ∈ earlier (group i) i, w j
  let q (i : Fin js.length) := base i + H + (earlier (group i) i).card
  obtain ⟨L, LL, Lu⟩ := batch hn w s hs ht 1 p q
    (by intro i hi; simp [p, base, group, hi]) (by intro i hi; simp [q, base, group, hi])
  obtain ⟨R, RR, Ru⟩ := batch hn w sᶜ hc hr b p q
    (by intro i hi; simp [p, base, group, mem_compl.mp hi])
    (by intro i hi; simp [q, base, group, mem_compl.mp hi])
  let P := starts 0 (H + n) p
  let Q := starts 1 b q
  let jobs := (1, H) :: (1, H) :: js
  have bounds (i : Fin jobs.length) :
      0 < (jobs.get i).1 ∧ 0 < (jobs.get i).2 ∧ P i + (jobs.get i).1 ≤ Q i ∧
        Q i + (jobs.get i).2 ≤ 2 * H + 2 * n + 1 := by
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
    · change 0 < 1 ∧ 0 < H ∧ 0 + 1 ≤ 1 ∧ 1 + H ≤ _
      omega
    · change 0 < 1 ∧ 0 < H ∧ H + n + 1 ≤ b ∧ b + H ≤ _
      omega
    · change 0 < w j ∧ 0 < (js.get j).2 ∧ p j + w j ≤ q j ∧ q j + (js.get j).2 ≤ _
      rw [(hw j).2]
      refine ⟨(hw j).1, by decide, ?_⟩
      by_cases hj : j ∈ s
      · have := L j hj; omega
      · have := R j (mem_compl.mpr hj); omega
  have sep (i j : Fin jobs.length) (hij : i ≠ j) :
      (P i + (jobs.get i).1 ≤ P j ∧ Q i + (jobs.get i).2 ≤ Q j) ∨
      (P j + (jobs.get j).1 ≤ P i ∧ Q j + (jobs.get j).2 ≤ Q i) := by
    revert hij
    refine Fin.cases ?_ (Fin.cases ?_ fun k => ?_) i <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun l => ?_) j <;> intro h <;>
      try exact (h rfl).elim
    all_goals simp only [P, Q, starts, Fin.cases_zero, Fin.cases_succ, jobs,
      List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ]
    · omega
    · by_cases hl : l ∈ s
      · have := L l hl; omega
      · have := R l (mem_compl.mpr hl); omega
    · omega
    · change (_ ∧ _) ∨ (p l + w l ≤ _ ∧ q l + (js.get l).2 ≤ _)
      rw [(hw l).2]
      by_cases hl : l ∈ s
      · have := L l hl; omega
      · have := R l (mem_compl.mpr hl); omega
    · by_cases hk : k ∈ s
      · have := L k hk; omega
      · have := R k (mem_compl.mpr hk); omega
    · change (p k + w k ≤ _ ∧ q k + (js.get k).2 ≤ _) ∨ (_ ∧ _)
      rw [(hw k).2]
      by_cases hk : k ∈ s
      · have := L k hk; omega
      · have := R k (mem_compl.mpr hk); omega
    · change (p k + w k ≤ p l ∧ q k + (js.get k).2 ≤ q l) ∨
        (p l + w l ≤ p k ∧ q l + (js.get l).2 ≤ q k)
      rw [(hw k).2, (hw l).2]
      have hkl : k ≠ l := fun e => h (e ▸ rfl)
      by_cases hk : k ∈ s <;> by_cases hl : l ∈ s
      · rcases lt_or_gt_of_ne hkl with h' | h'
        · have := LL k hk l hl h'; omega
        · have := LL l hl k hk h'; omega
      · have := L k hk; have := R l (mem_compl.mpr hl); omega
      · have := R k (mem_compl.mpr hk); have := L l hl; omega
      · rcases lt_or_gt_of_ne hkl with h' | h'
        · have := RR k (mem_compl.mpr hk) l (mem_compl.mpr hl) h'; omega
        · have := RR l (mem_compl.mpr hl) k (mem_compl.mpr hk) h'; omega
  refine ⟨P, Q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j he; by_contra h; have := sep i j h; have := bounds i; have := bounds j; omega
  · intro i j he; by_contra h; have := sep i j h; have := bounds i; have := bounds j; omega
  · intro i j h; exact (sep j i (ne_of_lt h ∘ congrArg P)).resolve_right (by omega) |>.1
  · intro i j h; exact (sep j i (ne_of_lt h ∘ congrArg Q)).resolve_right (by omega) |>.2
  · intro i; exact Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge (le_trans (bounds i).2.2.1 hy.1)) hx.2
  · intro i
    change P i + (jobs.get i).1 ≤ 2 * H + 2 * n + 1 ∧ Q i + (jobs.get i).2 ≤ 2 * H + 2 * n + 1
    have := bounds i; omega
  · exact fun i => (bounds i).2.2.1
  · intro u
    let waiting := univ.filter fun i : Fin js.length => p i + w i ≤ u ∧ u < q i
    have sub : ∀ i : Fin jobs.length, P i + (jobs.get i).1 ≤ u ∧ u < Q i →
        i ∈ waiting.image (fun j => j.succ.succ) := by
      refine Fin.cases ?_ (Fin.cases ?_ fun j hj => ?_)
      · change 0 + 1 ≤ u ∧ u < 1 → _; omega
      · change H + n + 1 ≤ u ∧ u < b → _; omega
      · exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
    refine (card_le_card (t := waiting.image (fun j => j.succ.succ))
      (fun i hi => sub i (mem_filter.mp hi).2)).trans (card_image_le.trans ?_)
    change waiting.card ≤ n - 1
    by_cases hu : u < b
    · obtain ⟨i, hi, h⟩ := Lu u
      have hsub : waiting ⊆ s := by
        intro j hj
        by_contra hjs
        have := R j (mem_compl.mpr hjs)
        have := (mem_filter.mp hj).2
        omega
      have hlt := card_lt_card ((ssubset_iff_of_subset hsub).mpr
        ⟨i, hi, fun hw' => h ((mem_filter.mp hw').2)⟩)
      omega
    · obtain ⟨i, hi, h⟩ := Ru u
      have hsub : waiting ⊆ sᶜ := by
        intro j hj
        apply mem_compl.mpr
        intro hjs
        have := L j hjs
        have := (mem_filter.mp hj).2
        omega
      have hlt := card_lt_card ((ssubset_iff_of_subset hsub).mpr
        ⟨i, hi, fun hw' => h ((mem_filter.mp hw').2)⟩)
      omega

-- Cut just after the last possible start of the second long operation. At times H and
-- 2H the buffer holds every job on the corresponding side of the cut that has finished
-- on machine one. At most one more such job can finish in the next 2n+1 time units.
private theorem cut {m H n K : ℕ} (hm : m = 2 * n) (hn : 0 < n) (hk : 2 * n + 1 < K)
    (hH : K ∣ H) (p q w : Fin m → ℕ) (hw : ∀ i, K ≤ w i ∧ K ∣ w i)
    (ht : ∑ i, w i = 2 * H)
    (hp : ∀ i j, i ≠ j → p i + w i ≤ p j ∨ p j + w j ≤ p i)
    (hq : ∀ i, p i + w i ≤ q i ∧ q i ≤ 2 * H + 2 * n + 1 ∧ H < q i ∧
      (q i ≤ H + 2 * n + 1 ∨ 2 * H < q i))
    (hb : ∀ u, (univ.filter fun i => p i + w i ≤ u ∧ u < q i).card ≤ n - 1) :
    ∃ s : Finset (Fin m), s.card = n ∧ ∑ i ∈ s, w i = H := by
  let s := univ.filter fun i => p i + w i ≤ H + 2 * n + 1
  have count (r : Finset (Fin m)) (a : ℕ)
      (h : ∀ i ∈ r, a < q i ∧ p i + w i ≤ a + 2 * n + 1) :
      (r.filter fun i => p i + w i ≤ a).card ≤ n - 1 ∧ r.card ≤ n := by
    let f := fun i => p i + w i ≤ a
    have he : (r.filter f).card ≤ n - 1 := by
      refine le_trans (card_le_card ?_) (hb a)
      intro i hi
      obtain ⟨hir, hi'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _, hi', (h i hir).1⟩
    have hl : (r.filter fun i => ¬ f i).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      obtain ⟨hj, hj'⟩ := mem_filter.mp hj
      by_contra hij
      unfold f at hi' hj'
      have := hp i j hij
      have := h i hi; have := h j hj
      have := hw i; have := hw j
      omega
    have := card_filter_add_card_filter_not (s := r) f
    exact ⟨he, by omega⟩
  have hs := count s H fun i hi => ⟨(hq i).2.2.1, (mem_filter.mp hi).2⟩
  have hc := count sᶜ (2 * H) fun i hi => by
    have hi' : ¬ p i + w i ≤ H + 2 * n + 1 := fun h =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := hq i; omega
  have hcard : s.card = n := by
    rw [card_compl, Fintype.card_fin] at hc
    omega
  obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show (s.filter fun i => p i + w i ≤ H).card < s.card by omega)
  have hjH : H < p j + w j := lt_of_not_ge fun h => hj' (mem_filter.mpr ⟨hj, h⟩)
  -- All work in either time window is a multiple of K, so the slack disappears.
  have fit (r : Finset (Fin m)) (a : ℕ)
      (h : ∀ i ∈ r, a ≤ p i ∧ p i + w i ≤ a + H + 2 * n + 1) : ∑ i ∈ r, w i ≤ H := by
    let I (i) := Ico (p i) (p i + w i)
    have hd : (r : Set (Fin m)).PairwiseDisjoint I := by
      intro i _ j _ hij
      apply disjoint_left.mpr
      intro x hx hy
      have := mem_Ico.mp hx; have := mem_Ico.mp hy; have := hp i j hij
      omega
    have hl : r.biUnion I ⊆ Ico a (a + H + 2 * n + 1) := by
      intro x hx
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      have := mem_Ico.mp hx; have := h i hi
      exact mem_Ico.mpr (by omega)
    have bound := card_le_card hl
    rw [card_biUnion hd, Nat.card_Ico] at bound
    simp only [I, Nat.card_Ico, Nat.add_sub_cancel_left] at bound
    by_contra! hlt
    have hdv := Nat.dvd_sub (dvd_sum (fun i (_ : i ∈ r) => (hw i).2)) hH
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdv
    omega
  have h₁ := fit s 0 fun i hi => ⟨Nat.zero_le _, by simpa using (mem_filter.mp hi).2⟩
  have h₂ := fit sᶜ H fun i hi => by
    have hi' : ¬ p i + w i ≤ H + 2 * n + 1 := fun h =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    have := hp i j (fun e => mem_compl.mp hi (e.symm ▸ hj))
    have := (mem_filter.mp hj).2; have := hq i; omega
  have := sum_add_sum_compl s w
  exact ⟨s, hcard, by omega⟩

private theorem backward {js : List (ℕ × ℕ)} {H n K : ℕ} (hm : js.length = 2 * n)
    (hn : 0 < n) (hk : 2 * n + 1 < K) (hH : K ∣ H)
    (hw : ∀ i, K ≤ (js.get i).1 ∧ K ∣ (js.get i).1)
    (ht : ∑ i, (js.get i).1 = 2 * H)
    (hf : TwoProcessorFlowShopBoundedBufferFeasible (shop js H n)) :
    ∃ s : Finset (Fin js.length), s.card = n ∧ ∑ i ∈ s, (js.get i).1 = H := by
  obtain ⟨P, Q, ⟨hp, hq, hp', hq', _, hd, ho⟩, hb⟩ := hf
  let j (i : Fin js.length) : Fin (shop js H n).1.length := i.succ.succ
  let a : Fin (js.length + 2) := 0
  let b : Fin (js.length + 2) := Fin.succ 0
  have ji : Function.Injective j := fun _ _ e => Fin.succ_injective _ (Fin.succ_injective _ e)
  apply cut hm hn hk hH (P ∘ j) (Q ∘ j) _ hw ht
  · intro i k hne
    rcases lt_or_gt_of_ne (hp.ne (ji.ne hne)) with h | h
    · exact .inl (hp' _ _ h)
    · exact .inr (hp' _ _ h)
  · intro i
    have block (k : Fin (js.length + 2)) (hki : k ≠ j i)
        (hlen : ((shop js H n).1.get k) = (1, H)) :
        1 ≤ Q k ∧ Q k + H ≤ 2 * H + 2 * n + 1 ∧ (Q (j i) < Q k ∨ Q k + H ≤ Q (j i)) := by
      have h1 := ho k
      have h2 := (hd k).2
      rw [hlen] at h1 h2
      refine ⟨le_trans (Nat.le_add_left 1 (P k)) h1, h2, ?_⟩
      rcases lt_or_gt_of_ne (hq.ne hki) with h | h
      · exact .inr (by simpa only [hlen] using hq' _ _ h)
      · exact .inl h
    have ha := block a (Fin.succ_ne_zero i.succ).symm rfl
    have hb' := block b ((Fin.succ_injective _).ne (Fin.succ_ne_zero i).symm) rfl
    have hab : Q a + H ≤ Q b ∨ Q b + H ≤ Q a := by
      rcases lt_or_gt_of_ne (hq.ne (show a ≠ b by simp [a, b])) with h | h
      · exact .inl (hq' _ _ h)
      · exact .inr (hq' _ _ h)
    have hei : P (j i) + (js.get i).1 ≤ Q (j i) := ho _
    have hdi : Q (j i) ≤ 2 * H + 2 * n + 1 := (Nat.le_add_right _ _).trans (hd (j i)).2
    have := hw i
    simp only [Function.comp_apply]
    omega
  · intro u
    exact le_trans (card_le_card_of_injOn j (fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) ji.injOn) (hb u)

/-! ### From PARTITION to two balanced batches -/

private def pool (xs : List ℕ) := xs ++ List.replicate (xs.length + 2) 0

private def item (K a : ℕ) : ℕ × ℕ := (K * (2 * a + 1), 1)

-- Summing the two coordinates keeps track of both work and number of jobs.
private theorem work (K : ℕ) (ys : List ℕ) :
    (ys.map (item K)).sum = (K * (2 * ys.sum + ys.length), ys.length) := by
  induction ys with
  | nil => simp; rfl
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]
    apply Prod.ext <;> simp [item] <;> ring

private theorem balanced (xs : List ℕ) {K : ℕ} (hk : 0 < K) :
    Partition.PartitionFeasible xs ↔ ∃ ys : List (ℕ × ℕ), ys.Sublist ((pool xs).map (item K)) ∧
      ys.sum = (K * (xs.sum + (xs.length + 1)), xs.length + 1) := by
  constructor
  · rintro ⟨ys, hys, hy⟩
    let k := xs.length + 1 - ys.length
    have hs : (ys ++ List.replicate k 0).Sublist (pool xs) :=
      hys.append (List.sublist_replicate_iff.mpr ⟨k, by omega, rfl⟩)
    refine ⟨_, hs.map (item K), ?_⟩
    rw [work, List.sum_append, List.length_append, List.length_replicate, List.sum_replicate]
    have := hys.length_le
    simp only [smul_zero, add_zero]
    rw [show ys.length + k = xs.length + 1 by omega, show 2 * ys.sum = xs.sum by omega]
  · rintro ⟨ys, hys, hy⟩
    obtain ⟨zs, hzs, rfl⟩ := List.sublist_map_iff.mp hys
    obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp hzs
    obtain ⟨k, _, rfl⟩ := List.sublist_replicate_iff.mp hv
    rw [work, List.sum_append, List.sum_replicate, smul_zero, add_zero, Prod.mk.injEq] at hy
    have := Nat.eq_of_mul_eq_mul_left hk hy.1
    exact ⟨u, hu, by omega⟩

open BitstringEncoding

private theorem gadget (xs : List ℕ) {K : ℕ} (hk : 2 * (xs.length + 1) + 1 < K) :
    Partition.partitionDec (bitEncode xs) = twoProcessorFlowShopBoundedBufferDec (bitEncode
      (shop ((pool xs).map (item K)) (K * (xs.sum + (xs.length + 1))) (xs.length + 1))) := by
  let n := xs.length + 1
  let H := K * (xs.sum + n)
  let js := (pool xs).map (item K)
  have hn : 0 < n := Nat.succ_pos _
  have hk' : 0 < K := by omega
  have hH : 0 < H := Nat.mul_pos hk' (by omega)
  have hm : js.length = 2 * n := by simp [js, pool, n]; omega
  have hw (i : Fin js.length) : K ≤ (js.get i).1 ∧ K ∣ (js.get i).1 ∧ (js.get i).2 = 1 := by
    obtain ⟨a, _, he⟩ := List.mem_map.mp (show js.get i ∈ (pool xs).map (item K) from
      List.get_mem _ _)
    rw [← he]
    exact ⟨Nat.le_mul_of_pos_right K (by omega), dvd_mul_right _ _, rfl⟩
  have ht : ∑ i, (js.get i).1 = 2 * H := by
    have he := work K (pool xs)
    change js.sum = _ at he
    rw [← Fin.sum_univ_getElem js] at he
    have hf := congrArg Prod.fst he
    rw [Prod.fst_sum] at hf
    change ∑ i : Fin js.length, (js[i.val]).1 = _
    rw [hf]
    simp [pool, H, n]
    ring
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange js.length) js.get (H, n)
  rw [← List.ofFn_eq_map, List.ofFn_get] at hsub
  have wf : WellFormed (shop js H n) := by simp [WellFormed, shop]
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode, balanced xs hk', hsub]
  change _ ↔ twoProcessorFlowShopBoundedBufferDec (bitEncode (shop js H n)) = true
  simp only [twoProcessorFlowShopBoundedBufferDec, bitDecode_bitEncode, decide_eq_true_eq, wf,
    true_and, List.mem_finRange, implies_true, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
    fun i => (hw i).2.2, sum_const, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨s, ht', hs⟩
    apply forward hn hH (fun i => ⟨hk'.trans_le (hw i).1, (hw i).2.2⟩) s hs
    · rw [card_compl, Fintype.card_fin]; omega
    · exact ht'
    · have := sum_add_sum_compl s (fun i => (js.get i).1); omega
  · intro hf
    obtain ⟨s, hs, ht'⟩ := backward hm hn hk (dvd_mul_right K _) (fun i =>
      ⟨(hw i).1, (hw i).2.1⟩) ht hf
    exact ⟨s, ht', hs⟩

/-! ### Inserting a common binary scale

The polynomial-time sum-and-double map for PARTITION will supply both the long duration
and the list of ordinary workloads. First replace every `a` by `2 ^ d * (2 * a + 1)`, prepending
`d` zero bits and a one to its little-endian payload. Here `d` is the bit length of the padded
list. Count once, then copy the counter for each frame. The running-time bound holds even
on incomplete frames.
-/

open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Turing Function TM2Program Computability StreamScan

private abbrev Bits := List Bool

namespace Scale

-- `some true` starts a frame, `some false` expects a marker, `none` a payload bit.
private def phase (q : Option Bool) (b : Bool) : Option Bool :=
  if q.isNone then some false else if b then none else some true

private def low (d : ℕ) (q : Option Bool) : Bits :=
  if q = some true then rep [true, false] d ++ [true, true] else []

private def stretch (d : ℕ) (q : Option Bool) : Bits → Bits
  | [] => []
  | b :: x => low d q ++ b :: stretch d (phase q b) x

private theorem stretch_encode (d : ℕ) (xs : List ℕ) :
    stretch d (some true) (bitEncode xs) = bitEncode (xs.map fun a => 2 ^ d * (2 * a + 1)) := by
  have body (p r : Bits) : stretch d (some false) (delimit p ++ r) =
      delimit p ++ stretch d (some true) r := by
    induction p with
    | nil => rfl
    | cons b p ih =>
      change true :: b :: stretch d (some false) (delimit p ++ r) = true :: b :: _
      rw [ih]
      rfl
  have prefixBits (p r : Bits) : stretch d (some true) (delimit p ++ r) =
      (rep [true, false] d ++ [true, true]) ++ (delimit p ++ stretch d (some true) r) := by
    rw [← body]
    cases p <;> rfl
  have digits (a : ℕ) : delimit (encodeNat (2 ^ d * (2 * a + 1))) =
      rep [true, false] d ++ [true, true] ++ delimit (encodeNat a) := by
    clear body prefixBits
    induction d with
    | zero => rw [pow_zero, one_mul, Emit3.encodeNat_bit1]; rfl
    | succ d ih =>
      rw [pow_succ', mul_assoc, Emit3.encodeNat_bit0 _ (by positivity), delimit, ih, rep_succ]
      rfl
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change stretch d (some true) (delimit (encodeNat a) ++ bitEncode xs) =
      delimit (encodeNat (2 ^ d * (2 * a + 1))) ++ bitEncode (xs.map fun b => 2 ^ d * (2 * b + 1))
    rw [prefixBits, ih, digits, List.append_assoc]
    simp [List.append_assoc]

-- Stacks 0 through 5 hold input, length, scratch, a disposable counter, reverse
-- output and final output. The left labels implement counting, copying and emission.
private abbrev Label := Fin 8 ⊕ Option Bool

private def prog : Label → TM2.Stmt (fun _ : Fin 6 => Bool) Label Bool
  | .inl 0 => moveB 0 2 some id (.inl 0) (.inl 1)
  | .inl 1 => splitB 2 0 1 some id (fun _ => false) (.inl 1) (.inr (some true))
  | .inl 2 => xfer 1 [⟨3, false⟩, ⟨2, false⟩] (.inl 2) (.inl 3)
  | .inl 3 => xfer 2 [⟨1, false⟩] (.inl 3) (.inl 4)
  | .inl 4 => xferE 3 4 [false, true] (.inl 4) (.inl 5)
  | .inl 5 => emit 4 [true, true] (.inr (some false))
  | .inl 6 => moveB 4 5 some id (.inl 6) (.inl 7)
  | .inl _ => .halt
  | .inr q => .peek 0 (fun _ o => o.isSome) <| .branch id
      (if q = some true then .goto fun _ => .inl 2 else
        .pop 0 (fun _ o => o.getD false) <| .push 4 id <| .goto fun b => .inr (phase q b))
      (.goto fun _ => .inl 6)

private def st (d : ℕ) (x r : Bits) : Fin 6 → Bits
  | 0 => x
  | 1 => cnt false d
  | 4 => r
  | _ => []

private theorem writeLow (d : ℕ) (x r : Bits) :
    Run prog (3 * d + 4) ⟨some (.inl 2), true, st d x r⟩
      ⟨some (.inr (some false)), false, st d x ((low d (some true)).reverse ++ r)⟩ := by
  have cp := copy_run (M := prog) (a := 1) (c := 3) (t := 2)
    (ua := false) (uc := false) (ut := false) (l₁ := .inl 2) (l₂ := .inl 3) (next := .inl 4)
    rfl rfl (by decide) (by decide) (by decide) d 0 true (st d x r) rfl rfl rfl
  let s := update (st d x r) 3 (cnt false d)
  have zeros := xferE_run (M := prog) (self := .inl 4) (next := .inl 5) (k := 3) (o := 4)
    (ys := [false, true]) rfl (by decide) false d false s (by simp [s])
  have rev : (rep [true, false] d).reverse = rep [false, true] d := by
    clear zeros s cp
    induction d with
    | zero => rfl
    | succ d ih => rw [rep_succ, List.reverse_append, ih, rep_succ' [false, true]]; rfl
  have bit : Run prog 1 ⟨some (.inl 5), false, update (update s 3 []) 4
        (rep [false, true] d ++ s 4)⟩
      ⟨some (.inr (some false)), false, st d x ((low d (some true)).reverse ++ r)⟩ := by
    apply Run.single
    simp only [prog, Fin.isValue, emit, update_idem, ne_eq, Fin.reduceEq, not_false_eq_true,
      update_of_ne, stepAux_pushList, TM2.stepAux, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, update_self, low, ↓reduceIte, List.reverse_append,
      rev, TM2.Cfg.mk.injEq, true_and, s]
    funext k
    fin_cases k <;> simp [st]
  exact ((cp.trans zeros).trans bit).of_eq (by omega)

private theorem walk (d : ℕ) (x : Bits) (q : Option Bool) (v : Bool) (r : Bits) :
    RunLe prog (x.length * (3 * d + 6) + 1) ⟨some (.inr q), v, st d x r⟩
      ⟨some (.inl 6), false, st d [] ((stretch d q x).reverse ++ r)⟩ := by
  induction x generalizing q v r with
  | nil =>
    refine (Run.single ?_).le (by simp)
    simp [prog, TM2.stepAux, st, stretch]
  | cons b x ih =>
    have bit (q : Option Bool) (h : q ≠ some true) (v : Bool) (r : Bits) :
        Run prog 1 ⟨some (.inr q), v, st d (b :: x) r⟩ ⟨some (.inr (phase q b)), b,
          st d x (b :: r)⟩ := by
      apply Run.single
      simp only [prog, Fin.isValue, h, ↓reduceIte, TM2.stepAux, st, List.head?_cons,
        Option.isSome_some, id_eq, Option.getD_some, List.tail_cons, ne_eq, Fin.reduceEq,
        not_false_eq_true, update_of_ne, cond_eq_ite, TM2.Cfg.mk.injEq, true_and]
      funext k
      fin_cases k <;> simp [st]
    have one : RunLe prog (3 * d + 6) ⟨some (.inr q), v, st d (b :: x) r⟩
        ⟨some (.inr (phase q b)), b, st d x (b :: (low d q).reverse ++ r)⟩ := by
      by_cases h : q = some true
      · subst q
        have beginFrame : Run prog 1 ⟨some (.inr (some true)), v, st d (b :: x) r⟩
            ⟨some (.inl 2), true, st d (b :: x) r⟩ := Run.single (by simp [prog, TM2.stepAux, st])
        exact ((beginFrame.trans (writeLow d (b :: x) r)).trans
          (bit (some false) (by decide) false _)).le (by omega)
      · simpa [low, h] using (bit q h v r).le (show 1 ≤ 3 * d + 6 by omega)
    simp only [stretch, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    exact (one.trans (ih _ _ _)).mono (by simp [Nat.succ_mul]; omega)

private def scale (x : Bits) := stretch x.length (some true) x

private theorem polyScale : IsPolyTime scale := by
  let c : Host.Comp := {
    K := Fin 6, Γ := fun _ => Bool, L := Label, prog := prog
    ks := List.finRange 6, ks_nodup := List.nodup_finRange _, mem_ks := List.mem_finRange }
  apply Host.isPolyTime_reduction (c := c) (cX := 0) (cO := 5) (gX := id)
    (start := .inl 0) (done := .inl 7) (Equiv.refl Bool) _
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨s, init, sx, stmp, sc, sr⟩ := copyB_run (M := prog) (a := 0) (b := 1) (t := 2)
    (da := some) (dt := some) (ga := id) (gb := fun _ => false) (gt := id)
    (first := .inl 0) (second := .inl 1) (next := .inr (some true)) rfl rfl
    (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl) x [] false
    (update (fun _ => []) 0 (x.map id)) (by simp) rfl rfl
  have es : s = st x.length x [] := by
    funext k
    fin_cases k
    · simpa [st] using sx
    · simpa [st, cnt, List.map_const'] using sc
    · simpa [st] using stmp
    all_goals exact sr _ (by decide) (by decide) (by decide)
  rw [es] at init
  have len (d : ℕ) (y : Bits) (q : Option Bool) :
      (stretch d q y).length ≤ y.length * (2 * d + 3) := by
    have hrep : (rep [true, false] d).length = 2 * d := by
      induction d with
      | zero => rfl
      | succ d ih => rw [rep_succ, List.length_append, ih]; simp; omega
    induction y generalizing q with
    | nil => simp [stretch]
    | cons b y ih =>
      have := ih (phase q b)
      have hl : (low d q).length ≤ 2 * d + 2 := by
        unfold low
        split <;> simp [hrep]
      rw [stretch, List.length_append, List.length_cons, List.length_cons, Nat.succ_mul]
      omega
  obtain ⟨v, t, finish, _, out, _⟩ := moveB_run (M := prog) (self := .inl 6) (next := .inl 7)
    (a := 4) (b := 5) (d := some) (g := id) rfl (by decide)
    (scale x).reverse (scale x).reverse [] false (st x.length [] (scale x).reverse)
    (by simp [st]) rfl rfl
  refine ⟨v, t, ?_, by simpa [c, st] using out⟩
  have mid := walk x.length x (some true) false []
  rw [List.append_nil] at mid
  apply ((init.le le_rfl).trans (mid.trans (finish.le le_rfl))).mono
  have := len x.length x (some true)
  simp [scale, pow_two]
  nlinarith

end Scale

/-! ### Assembling the reduction on bit strings -/

-- Use PARTITION's existing sum-and-double machine as an arithmetic operation.
private def total (x : Bits) := field true false (Partition.reduceToSubsetSum x)
private def twice (x : Bits) := field false true (Partition.reduceToSubsetSum x)

private theorem arithmetic (xs : List ℕ) :
    total (bitEncode xs) = encodeNat xs.sum ∧
    twice (bitEncode xs) = bitEncode (xs.map (· * 2)) := by
  have h : Partition.reduceToSubsetSum (bitEncode xs) =
      delimit (encodeNat xs.sum) ++ bitEncode (xs.map (· * 2)) := by
    rw [Partition.reduceToSubsetSum, bitDecode_bitEncode, DenseSAT.Converter.bitEncode_eq_flatMap
      (xs.map (· * 2))]
    rfl
  simp [total, twice, h, field_delimit]

private def asJobs := FrameMap.frameMap (fun (_ : Unit) b => ((), [true, b]))
  (fun _ => [false, true]) ()

private theorem asJobs_encode (xs : List ℕ) :
    asJobs (bitEncode xs) = bitEncode (xs.map fun a => (a, (1 : ℕ))) := by
  have h (p : Bits) : scan (fun (_ : Unit) b => ((), [true, b]))
      (fun _ => [false, true]) () p = delimit p ++ encodeNat 1 := by
    induction p with
    | nil => rfl
    | cons b p ih => simp only [scan, ih, delimit]; rfl
  change asJobs ((xs.map encodeNat).map delimit).flatten =
    (((xs.map fun a => (a, (1 : ℕ))).map bitEncode).map delimit).flatten
  rw [asJobs, FrameMap.frameMap_frames]
  have hpair (x y : ℕ) : bitEncode (x, y) = delimit (encodeNat x) ++ encodeNat y := rfl
  simp only [List.map_map, Function.comp_def, h, hpair]

private def copies (a : ℕ) := marks (delimit (encodeNat a))

private theorem copies_encode (a : ℕ) (xs : List ℕ) :
    copies a (bitEncode xs) = bitEncode (List.replicate xs.length a) := by
  change marks _ ((xs.map encodeNat).map delimit).flatten =
    (((List.replicate xs.length a).map encodeNat).map delimit).flatten
  rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]

private def pad (x : Bits) := x ++ (delimit (encodeNat 0) ++ (delimit (encodeNat 0) ++ copies 0 x))

-- `x` encodes the original list; `y` encodes the scaled, padded list before doubling.
private def assemble (x y : Bits) : Bits :=
  let h := total y
  let gate := delimit (delimit (encodeNat 1) ++ h)
  let deadline := total (delimit h ++ (delimit h ++ (delimit (encodeNat 1) ++ copies 1 y)))
  delimit (gate ++ (gate ++ asJobs (twice y))) ++ (delimit deadline ++ total (copies 1 x))

private def convert (x : Bits) := assemble x (Scale.scale (pad x))

private theorem polyConvert : IsPolyTime convert := by
  have hc (a : ℕ) : IsPolyTime (copies a) := polyBlocks _ _ _
  have constBits (l : Bits) : IsPolyTime (fun _ : Bits => l) := isPolyTime_const l
  have hp : IsPolyTime pad := polyAppend isPolyTime_id (polyAppend (constBits _)
    (polyAppend (constBits _) (hc 0)))
  have hy := hp.comp Scale.polyScale
  have ht : IsPolyTime total :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField true false)
  have hd : IsPolyTime twice :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp (polyField false true)
  have hg := (polyAppend (constBits (delimit (encodeNat 1))) (hy.comp ht)).comp polyDelimit
  have hh := (hy.comp ht).comp polyDelimit
  have hu := (polyAppend hh (polyAppend hh (polyAppend (constBits (delimit (encodeNat 1)))
    (hy.comp (hc 1))))).comp ht
  have hj : IsPolyTime asJobs := FrameMap.polyFrameMap _ _ _
  exact polyAppend ((polyAppend hg (polyAppend hg ((hy.comp hd).comp hj))).comp polyDelimit)
    (polyAppend (hu.comp polyDelimit) ((hc 1).comp ht))

private theorem assemble_encode (xs ys : List ℕ) :
    assemble (bitEncode xs) (bitEncode ys) = bitEncode
      (((1, ys.sum) :: (1, ys.sum) :: (ys.map (· * 2)).map fun a => (a, 1)),
        2 * ys.sum + ys.length + 1, xs.length) := by
  let ds := ys.sum :: ys.sum :: 1 :: List.replicate ys.length 1
  have hd : total (delimit (encodeNat ys.sum) ++ (delimit (encodeNat ys.sum) ++
      (delimit (encodeNat 1) ++ bitEncode (List.replicate ys.length 1)))) =
      encodeNat (2 * ys.sum + ys.length + 1) := by
    change total (bitEncode ds) = _
    rw [(arithmetic ds).1]
    congr 1
    simp [ds]; omega
  rw [assemble]
  dsimp only
  rw [(arithmetic ys).1, (arithmetic ys).2, asJobs_encode, copies_encode,
    copies_encode, hd, (arithmetic _).1, List.sum_replicate, smul_eq_mul, mul_one,
    ← BinaryNatEncoding.bitEncode_nat 1, ← BinaryNatEncoding.bitEncode_nat ys.sum,
    ← BinaryNatEncoding.bitEncode_nat xs.length,
    ← BinaryNatEncoding.bitEncode_nat (2 * ys.sum + ys.length + 1)]
  rfl

private theorem convert_correct (xs : List ℕ) :
    Partition.partitionDec (bitEncode xs) = twoProcessorFlowShopBoundedBufferDec
      (convert (bitEncode xs)) := by
  have he : pad (bitEncode xs) = bitEncode (pool xs) := by
    rw [pad, copies_encode, pool, DenseSAT.Converter.bitEncode_eq_flatMap (_ ++ _),
      List.flatMap_append, ← DenseSAT.Converter.bitEncode_eq_flatMap,
      ← DenseSAT.Converter.bitEncode_eq_flatMap]
    rfl
  let d := (bitEncode (pool xs)).length
  let K := 2 * 2 ^ d
  let ys := (pool xs).map fun a => 2 ^ d * (2 * a + 1)
  have hk : 2 * (xs.length + 1) + 1 < K := by
    have hl : (pool xs).length ≤ d := decoded_list_length_le (bitDecode_bitEncode _)
    simp [pool] at hl
    have := Nat.lt_two_pow_self (n := d)
    omega
  have hl : ys.length = 2 * (xs.length + 1) := by simp [ys, pool]; omega
  have ht : ys.sum = K * (xs.sum + (xs.length + 1)) := by
    unfold ys
    rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_left _ (fun a : ℕ => a)]
    simp [K, pool, List.map_const']
    ring
  have hj : ((ys.map (· * 2)).map fun a => (a, (1 : ℕ))) = (pool xs).map (item K) := by
    simp only [ys, List.map_map, Function.comp_def, K]
    apply List.map_congr_left
    intro i _
    congr 1
    ring
  rw [convert, he, Scale.scale, Scale.stretch_encode, assemble_encode]
  rw [hj, ht, hl]
  exact gadget xs hk

/-- **SAT reduces to TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS17]; Papadimitriou and
Kanellakis (1980). -/
public theorem satDec_polyManyOneRed_twoProcessorFlowShopBoundedBuffer :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFlowShopBoundedBufferDec := by
  apply (subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨convert ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp polyConvert, fun x => ?_⟩
  -- Even a malformed input is mapped to a canonical PARTITION instance (the list [1]).
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply, Partition.reduceFromSubsetSum]
  cases SSVerify.decodeSS x with
  | none => exact convert_correct [1]
  | some p => exact convert_correct (Partition.fromSubsetSum p.1 p.2)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
