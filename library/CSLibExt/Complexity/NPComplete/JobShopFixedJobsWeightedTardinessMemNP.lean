/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# JOB SHOP WITH `k` JOBS, TOTAL WEIGHTED TARDINESS belongs to NP

The decision problem `jobShopFixedJobsWeightedTardinessDec k` belongs to NP for every fixed
`k ≥ 3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := JobShopFixedJobsWeightedTardinessInstance
private abbrev Op (i : Input) := (j : Job i) × Fin (i.1.2.1.get j).length
private abbrev Triples := List (ℕ × ℕ × ℕ)
-- Each row gives the job's completion time followed by its operation start times.
private abbrev Times := List (ℕ × List ℕ)

private def row (i : Input) (j : ℕ) := i.1.2.1.getD j []
private def start (s : Times) (j l : ℕ) := (s.getD j (0, [])).2.getD l 0
private def doneAt (s : Times) (j : ℕ) := (s.getD j (0, [])).1

/-- The instance `i` with the triples `ts` and the budget `0`. -/
private def late (i : JobShopFixedJobsWeightedTardinessInstance) (ts : List (ℕ × ℕ × ℕ)) :
    JobShopFixedJobsWeightedTardinessInstance :=
  ((i.1.1, i.1.2.1, 0), (ts, i.2.2))

/-- Check that the original and proposed lists each have `k` triples, that release dates and
weights agree, and that the proposed due dates extend the originals by nonnegative amounts
whose weighted sum fits the instance budget. -/
private def triplesCheck (k : ℕ) (i : Input) (ts : Triples) : Bool :=
  decide (i.2.1.length = k) && decide (ts.length = k) &&
    ((List.range k).all fun j =>
      let a := i.2.1.getD j (0, 0, 0)
      let b := ts.getD j (0, 0, 0)
      decide (b.1 = a.1 ∧ b.2.2 = a.2.2 ∧ a.2.1 ≤ b.2.1)) &&
    decide (((List.range k).map fun j =>
      let a := i.2.1.getD j (0, 0, 0)
      a.2.2 * ((ts.getD j (0, 0, 0)).2.1 - a.2.1)).sum ≤ i.1.2.2)

private def shape (k : ℕ) (i : Input) : Bool :=
  let js := i.1.2.1
  let ids := List.range js.length
  decide (js.length = k) && decide (0 < i.1.1) &&
    (js.all fun r => !r.isEmpty) &&
    (js.all fun r => r.all fun t => decide (1 ≤ t.2 ∧ t.2 ≤ i.1.1)) &&
    (js.all fun r => (List.range r.length).all fun l =>
      decide (l + 1 < r.length → (r.getD l (0, 0)).2 ≠ (r.getD (l + 1) (0, 0)).2)) &&
    decide (i.2.1.length = js.length) &&
    (i.2.2.all fun p => decide (p.1 < js.length ∧ p.2 < js.length)) &&
    (ids.all fun a => !decide ((a, a) ∈ i.2.2)) &&
    (ids.all fun a => ids.all fun b => ids.all fun c =>
      decide ((a, b) ∈ i.2.2 → (b, c) ∈ i.2.2 → (a, c) ∈ i.2.2))

private def allOps (i : Input) (p : ℕ → ℕ → Bool) : Bool :=
  (List.range i.1.2.1.length).all fun j => (List.range (row i j).length).all (p j)

private def onTime (i : Input) (s : Times) : Bool :=
  (allOps i fun a l => allOps i fun b r =>
    !decide (((row i a).getD l (0, 0)).2 = ((row i b).getD r (0, 0)).2) ||
      (!decide (start s a l = start s b r) || decide (a = b ∧ l = r)) &&
      (!decide (start s b r < start s a l) ||
        decide (start s b r + ((row i b).getD r (0, 0)).1 ≤ start s a l))) &&
  (allOps i fun j l => (List.range (row i j).length).all fun r =>
    !decide (r = l + 1) || decide (start s j l + ((row i j).getD l (0, 0)).1 ≤ start s j r)) &&
  (allOps i fun j l => !decide (l = 0) || decide ((i.2.1.getD j (0, 0, 0)).1 ≤ start s j l)) &&
  (allOps i fun j l => !decide (l + 1 = (row i j).length) ||
    decide (doneAt s j = start s j l + ((row i j).getD l (0, 0)).1)) &&
  ((List.range i.1.2.1.length).all fun a => allOps i fun b l =>
    !decide ((a, b) ∈ i.2.2) || decide (doneAt s a ≤ start s b l)) &&
  ((List.range i.1.2.1.length).all fun j => decide (doneAt s j ≤ (i.2.1.getD j (0, 0, 0)).2.1))

/-- For a decoded instance, proposed triples and times, check well-formedness for `k` jobs,
the budget for extending due dates, and feasibility of the schedule with every extended deadline
met. Missing time entries default to zero. -/
private def check (k : ℕ) (z : Input × Triples × Times) : Bool :=
  shape k z.1 && triplesCheck k z.1 z.2.1 && onTime (late z.1 z.2.1) z.2.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck (k : ℕ) : PolyRaw (check k) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  unfold check
  simp only [shape, triplesCheck, onTime, allOps, row, start, doneAt, late]
  simp only [ne_eq, imp, Bool.decide_and, decide_not]
  fun_prop

private theorem all_range (n : ℕ) (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ j : Fin n, p j = true := by
  simp [Fin.forall_iff]

private theorem shape_iff (k : ℕ) (i : Input) : shape k i = true ↔ WellFormed k i := by
  have chain (r : List (ℕ × ℕ)) :
      ((List.range r.length).all fun l =>
        decide (l + 1 < r.length → (r.getD l (0, 0)).2 ≠ (r.getD (l + 1) (0, 0)).2)) = true ↔
        r.IsChain (fun t t' => t.2 ≠ t'.2) := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, List.isChain_iff_getElem]
    constructor
    · intro h j hj
      simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hj)]
        using h j (Nat.lt_of_succ_lt hj) hj
    · intro h j hj hnext
      simpa only [List.getD_eq_getElem _ _ hnext, List.getD_eq_getElem _ _ hj] using h j hnext
  simp only [shape, Bool.and_eq_true, all_range]
  simp only [List.all_eq_true, chain, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_false_iff_not, and_assoc]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, t⟩
    exact ⟨a, b, c, d, e, f, g, { irrefl := h, trans := t }⟩
  · rintro ⟨a, b, c, d, e, f, g, ord⟩
    exact ⟨a, b, c, d, e, f, g, ord.irrefl, ord.trans⟩

private theorem allOps_iff (i : Input) (p : ℕ → ℕ → Bool) :
    allOps i p = true ↔ ∀ t : Op i, p t.1 t.2 = true := by
  simp only [allOps, all_range, row, List.getD_eq_get, Sigma.forall]

private theorem onTime_iff (i : Input) (s : Times) : onTime i s = true ↔
    IsSchedule i (fun t => start s t.1 t.2) (fun j => doneAt s j) ∧
    ∀ j : Job i, doneAt s j ≤ dueDate i j := by
  simp only [onTime, Bool.and_eq_true, allOps_iff, all_range, row, List.getD_eq_get,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ← imp_iff_not_or]
  have eq (t u : Op i) : t.1.val = u.1.val ∧ t.2.val = u.2.val ↔ t = u := by
    constructor
    · rintro ⟨h, g⟩
      refine Sigma.ext (Fin.ext h) ?_
      exact (Fin.heq_ext_iff (congrArg (fun j => (i.1.2.1.get j).length) (Fin.ext h))).2 g
    · rintro rfl; exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨⟨⟨⟨⟨hm, ho⟩, hr⟩, hc⟩, hp⟩, hd⟩
    exact ⟨⟨fun t u h e => (eq t u).mp ((hm t u h).1 e), fun t u h => (hm t u h).2,
      fun j l => ho ⟨j, l⟩, fun j l => hr ⟨j, l⟩, fun j l => hc ⟨j, l⟩,
      fun a b h l => hp a ⟨b, l⟩ h⟩, hd⟩
  · rintro ⟨⟨hm, hs, ho, hr, hc, hp⟩, hd⟩
    exact ⟨⟨⟨⟨⟨fun t u h => ⟨fun e => (eq t u).mpr (hm t u h e), hs t u h⟩,
      fun t => ho t.1 t.2⟩, fun t => hr t.1 t.2⟩, fun t => hc t.1 t.2⟩,
      fun a t h => hp a t.1 h t.2⟩, hd⟩

private theorem triples_iff {k : ℕ} {i : Input} (hw : WellFormed k i) (ts : Triples) :
    triplesCheck k i ts = true ↔ ts.length = i.1.2.1.length ∧
      (∀ j : Job i, releaseDate (late i ts) j = releaseDate i j ∧
        weight (late i ts) j = weight i j ∧ dueDate i j ≤ dueDate (late i ts) j) ∧
      ∑ j : Job i, weight i j * (dueDate (late i ts) j - dueDate i j) ≤ i.1.2.2 := by
  rw [← hw.1]
  simp only [triplesCheck, Bool.and_eq_true, all_range, decide_eq_true_eq, hw.2.2.2.2.2.1,
    true_and, and_assoc, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem late_isSchedule {i : Input} {ts : Triples}
    (h : ∀ j : Job i, releaseDate (late i ts) j = releaseDate i j) (σ : Op i → ℕ)
    (C : Job i → ℕ) : IsSchedule (late i ts) σ C ↔ IsSchedule i σ C := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, fun j l hl => h j ▸ h4 j l hl, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, fun j l hl => (h j).symm ▸ h4 j l hl, h5, h6⟩

private theorem sound (k : ℕ) (i : Input) (c : Triples × Times) (h : check k (i, c) = true) :
    WellFormed k i ∧ JobShopFixedJobsWeightedTardinessFeasible i := by
  simp only [check, Bool.and_eq_true, shape_iff, onTime_iff] at h
  obtain ⟨⟨hw, ht⟩, hs, hd⟩ := h
  obtain ⟨-, he, hc⟩ := (triples_iff hw _).mp ht
  refine ⟨hw, _, _, (late_isSchedule (fun j => (he j).1) _ _).mp hs, ?_⟩
  exact le_trans (Finset.sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hd j) _)) hc

-- Tabulate a schedule and extend each deadline just enough to include its completion time.
private def witness (i : Input) (σ : Op i → ℕ) (C : Job i → ℕ) : Triples × Times :=
  (List.ofFn fun j : Job i => (releaseDate i j, max (C j) (dueDate i j), weight i j),
   List.ofFn fun j : Job i => (C j, List.ofFn fun l => σ ⟨j, l⟩))

private theorem accepts {k : ℕ} {i : Input} {σ : Op i → ℕ} {C : Job i → ℕ}
    (hw : WellFormed k i) (hs : IsSchedule i σ C)
    (hc : ∑ j, weight i j * (C j - dueDate i j) ≤ i.1.2.2) :
    check k (i, witness i σ C) = true := by
  have entry {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (d : α) :
      (List.ofFn f).getD j d = f j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  let ts := (witness i σ C).1
  have hr (j : Job i) : releaseDate (late i ts) j = releaseDate i j := by
    simp only [releaseDate, late, ts, witness, entry]
  have hd (j : Job i) : dueDate (late i ts) j = max (C j) (dueDate i j) := by
    simp only [dueDate, late, ts, witness, entry]
  simp only [check, Bool.and_eq_true, shape_iff, triples_iff hw, onTime_iff]
  refine ⟨⟨hw, List.length_ofFn, fun j => ⟨hr j, ?_, (hd j).symm ▸ le_max_right _ _⟩, ?_⟩,
    ?_, ?_⟩
  · simp only [weight, late, witness, entry]
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) hc
    rw [hd j, ← Nat.sub_add_eq_max, Nat.add_sub_cancel]
  · apply (late_isSchedule hr _ _).mpr
    simp only [start, doneAt, witness, late, entry]
    exact hs
  · intro j
    change Job i at j
    rw [hd j]
    simp only [doneAt, witness, entry, le_max_iff, le_refl, true_or]

-- Cap a start time at one block per earlier operation, plus one block for releases.
-- Distinct start times have caps at least one block apart, even for zero-length operations.
private theorem compress {k : ℕ} {i : Input} {σ : Op i → ℕ} {C : Job i → ℕ}
    (hw : WellFormed k i) (hs : IsSchedule i σ C) {B : ℕ} (hb : 0 < B)
    (hr : ∀ j, releaseDate i j ≤ B) (hp : ∀ t : Op i, ((i.1.2.1.get t.1).get t.2).1 ≤ B) :
    ∃ (τ : Op i → ℕ) (D : Job i → ℕ), IsSchedule i τ D ∧ (∀ j, D j ≤ C j) ∧
      (∀ t, τ t ≤ (Fintype.card (Op i) + 2) * B) ∧
      (∀ j, D j ≤ (Fintype.card (Op i) + 2) * B) := by
  let rank (x : ℕ) := (Finset.univ.filter fun t => σ t < x).card
  let cap (x : ℕ) := (rank x + 1) * B
  let τ (t : Op i) := min (σ t) (cap (σ t))
  have step (t u : Op i) (d : ℕ) (hd : d ≤ B) (h : σ t + d ≤ σ u) : τ t + d ≤ τ u := by
    rcases (Nat.le_of_add_right_le h).eq_or_lt with e | lt
    · have hd0 : d = 0 := by omega
      simp only [τ, hd0, Nat.add_zero, e, le_refl]
    have hlt : rank (σ t) < rank (σ u) := by
      refine Finset.card_lt_card ⟨fun v hv => ?_, fun hsub => ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.trans lt⟩
      · exact lt_irrefl (σ t) (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
          ⟨Finset.mem_univ t, lt⟩))).2
    refine le_min ((Nat.add_le_add_right (min_le_left _ _) d).trans h) ?_
    refine (Nat.add_le_add (min_le_right _ _) hd).trans ?_
    unfold cap
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hlt)
  have lt (t u : Op i) (h : σ t < σ u) : τ t < τ u := step t u 1 hb h
  have pos (j : Job i) := List.length_pos_iff.mpr (hw.2.2.1 _ (List.get_mem _ j))
  let last (j : Job i) : Op i :=
    ⟨j, ⟨(i.1.2.1.get j).length - 1, Nat.sub_lt (pos j) Nat.zero_lt_one⟩⟩
  let p (t : Op i) := ((i.1.2.1.get t.1).get t.2).1
  let D (j : Job i) := τ (last j) + p (last j)
  obtain ⟨hm, hn, ho, hrel, hc, hprec⟩ := hs
  have endEq (j : Job i) : C j = σ (last j) + p (last j) :=
    hc j (last j).2 (Nat.sub_add_cancel (pos j))
  have bound (t : Op i) : τ t ≤ (Fintype.card (Op i) + 1) * B :=
    (min_le_right _ _).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Finset.card_le_univ _)))
  refine ⟨τ, D, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t u hm' he
    apply hm t u hm'
    exact le_antisymm (le_of_not_gt fun h => (lt u t h).ne he.symm)
      (le_of_not_gt fun h => (lt t u h).ne he)
  · intro t u hm' h
    have hlt : σ u < σ t := lt_of_not_ge fun h' => (not_le_of_gt h) (step t u 0 (Nat.zero_le _) h')
    exact step u t _ (hp u) (hn t u hm' hlt)
  · exact fun j l r e => step ⟨j, l⟩ ⟨j, r⟩ _ (hp _) (ho j l r e)
  · intro j l e
    exact le_min (hrel j l e) ((hr j).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · intro j l e
    have eq : last j = ⟨j, l⟩ := by
      have el : (last j).2 = l := Fin.ext (Nat.sub_eq_of_eq_add e.symm)
      exact Sigma.ext rfl (heq_of_eq el)
    unfold D
    rw [eq]
    rfl
  · intro a b h l
    exact step (last a) ⟨b, l⟩ _ (hp _) ((endEq a) ▸ hprec a b h l)
  · intro j
    rw [endEq]
    exact Nat.add_le_add_right (min_le_left _ _) _
  · exact fun t => (bound t).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro j
    rw [Nat.succ_mul]
    exact Nat.add_le_add (bound _) (hp _)

open PolyRaw

private theorem witness_length {i : Input} {σ : Op i → ℕ} {C : Job i → ℕ} {n m : ℕ}
    (hj : i.1.2.1.length ≤ n) (hl : ∀ j : Job i, (i.1.2.1.get j).length ≤ n)
    (ht : ∀ j, (releaseDate i j).size ≤ m ∧ (dueDate i j).size ≤ m ∧ (weight i j).size ≤ m)
    (hs : ∀ t, (σ t).size ≤ m) (hc : ∀ j, (C j).size ≤ m) :
    (bitEncode (witness i σ C)).length ≤
      2 * (n * (2 * (5 * m + 2) + 1)) + 1 + n * (2 * (2 * m + 1 + n * (2 * m + 1)) + 1) := by
  rw [length_encode_prod]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) ?_
  · refine (length_encode_list_le _ (5 * m + 2) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro t h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      obtain ⟨hr, hd, hw⟩ := ht j
      have hmax : (max (C j) (dueDate i j)).size ≤ m :=
        Nat.size_le.mpr (max_lt (Nat.size_le.mp (hc j)) (Nat.size_le.mp hd))
      simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · simpa only [witness, List.length_ofFn] using hj
  · refine (length_encode_list_le _ (2 * m + 1 + n * (2 * m + 1)) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · intro t h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      rw [length_encode_prod]
      refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) ?_
      · exact (BinaryNatEncoding.length_bitEncode _).trans_le (hc j)
      · refine (length_encode_list_le _ m ?_).trans (Nat.mul_le_mul_right _ ?_)
        · intro a ha
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
          exact (BinaryNatEncoding.length_bitEncode _).trans_le (hs ⟨j, l⟩)
        · simpa only [List.length_ofFn] using hl j
    · simpa only [witness, List.length_ofFn] using hj

-- For n input bits there are at most n jobs of at most n operations each. With block size
-- 2^n the constructed schedule finishes by (n² + 2) * 2^n, so m bits suffice per time.
open Polynomial in
private noncomputable def limit : Polynomial ℕ :=
  let m := X * X + C 2 + (X + 1)
  C 2 * (X * (C 2 * (C 5 * m + C 2) + 1)) + 1 +
    X * (C 2 * (C 2 * m + 1 + X * (C 2 * m + 1)) + 1)

private theorem complete (k : ℕ) (i : Input)
    (h : WellFormed k i ∧ JobShopFixedJobsWeightedTardinessFeasible i) :
    ∃ c, check k (i, c) = true ∧ (bitEncode c).length ≤ limit.eval (bitEncode i).length := by
  obtain ⟨hw, σ, C, hs, hc⟩ := h
  let n := (bitEncode i).length
  have jobs : (bitEncode i.1.2.1).length ≤ n := (length_encode_fst_le _).trans
    ((length_encode_snd_le _).trans (length_encode_fst_le i))
  have hj := (length_le_encode_list _).trans jobs
  have rows (j : Job i) := (length_encode_mem_le (List.get_mem _ j)).trans jobs
  have hl (j : Job i) := (length_le_encode_list _).trans (rows j)
  have ht (j : Job i) :
      (releaseDate i j).size ≤ n ∧ (dueDate i j).size ≤ n ∧ (weight i j).size ≤ n := by
    have hj' : j.val < i.2.1.length := hw.2.2.2.2.2.1.symm ▸ j.isLt
    have he := (length_encode_mem_le (List.getElem_mem hj')).trans
      ((length_encode_fst_le _).trans (length_encode_snd_le i))
    simp only [releaseDate, dueDate, weight, List.getD_eq_getElem _ _ hj',
      ← BinaryNatEncoding.length_bitEncode]
    have he' := (length_encode_snd_le _).trans he
    exact ⟨(length_encode_fst_le _).trans he, (length_encode_fst_le _).trans he',
      (length_encode_snd_le _).trans he'⟩
  have hp (t : Op i) : ((i.1.2.1.get t.1).get t.2).1 ≤ 2 ^ n := by
    apply Nat.le_of_lt
    rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode]
    exact (length_encode_fst_le _).trans ((length_encode_mem_le (List.get_mem _ t.2)).trans
      (rows t.1))
  obtain ⟨τ, D, hs', hd, htau, hD⟩ := compress hw hs (Nat.two_pow_pos n)
    (fun j => (Nat.size_le.mp (ht j).1).le) hp
  refine ⟨witness i τ D, accepts hw hs' ?_, ?_⟩
  · exact le_trans (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hd j) _)) hc
  have card : Fintype.card (Op i) ≤ n * n := by
    simp only [Op, Fintype.card_sigma, Fintype.card_fin]
    have hsum := Finset.sum_le_card_nsmul Finset.univ _ n (fun j _ => hl j)
    simp only [Finset.card_univ, Job, Fintype.card_fin, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right n hj)
  have cap := (size_mul_le (Fintype.card (Op i) + 2) (2 ^ n)).trans
    (Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self) Nat.size_pow.le)
  have hb {a : ℕ} (ha : a ≤ (Fintype.card (Op i) + 2) * 2 ^ n) :
      a.size ≤ n * n + 2 + (n + 1) :=
    (Nat.size_le_size ha).trans (cap.trans (Nat.add_le_add_right (Nat.add_le_add_right card 2) _))
  simp only [limit, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  refine witness_length hj hl ?_ (fun t => hb (htau t)) (fun j => hb (hD j))
  intro j
  obtain ⟨hr, hd', hw'⟩ := ht j
  have hnm : n ≤ n * n + 2 + (n + 1) := (Nat.le_succ _).trans (Nat.le_add_left _ _)
  exact ⟨hr.trans hnm, hd'.trans hnm, hw'.trans hnm⟩

/-! ### Membership -/

open Polynomial in
/-- **JOB SHOP WITH `k` JOBS, TOTAL WEIGHTED TARDINESS `J|prec;r_i;n=k|Σw_iT_i` belongs to NP for
every fixed `k ≥ 3`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem jobShopFixedJobsWeightedTardiness_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    jobShopFixedJobsWeightedTardinessDec k ∈ Cslib.Complexity.NP := by
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have tc := polyCanonical_list (polyCanonical_prod polyCanonical_nat pc)
  have td := polyDecodable_list (polyDecodable_prod polyDecodable_nat pd)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list pc)) polyCanonical_nat))
      (polyCanonical_prod tc (polyCanonical_list pc)))
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list pd)) polyDecodable_nat))
      (polyDecodable_prod td (polyDecodable_list pd)))
    (polyCanonical_prod tc (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list polyCanonical_nat))))
    (polyDecodable_prod td (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
    ?_ (polyCheck k) (sound k) limit (complete k)
  intro x
  cases h : bitDecode (α := Input) x <;> simp [jobShopFixedJobsWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedTardiness
