/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to single-machine makespan with chains, time lags and unit jobs

Give each vertex of a 3-COLOR instance a chain, with one job per row. The lags enforce the
nominal gaps between consecutive jobs, so the delay from nominal time can only increase. The
first and last rows have no offsets, leaving less than `3n` slack on each chain. Repeat a block
of edge tests more often than the total slack: in one block all delays must be constant.

In a test row only the endpoints move out of the first `3n` slots. Vary their separation by
multiples of three to force different delay residues. Conversely, delay vertex `i` throughout by
`3i` plus its color. This separates vertices outside the test, and colors separate its endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Edges := List (ℕ × ℕ)
private abbrev Test := ℕ × ℕ × ℕ

private def block (n : ℕ) (es : Edges) : List Test :=
  es.flatMap fun e => (List.range (2 * n)).map fun a => (e.1, e.2, a)

private def rows (n : ℕ) (es : Edges) : List Test :=
  (List.range (n * (3 * n) + 1)).flatMap fun _ => block n es

private def blank (n : ℕ) : Test := (n, n, 0)

private def offset (n : ℕ) (t : Test) (i : ℕ) : ℕ :=
  if i = t.1 then 3 * n + 3 * t.2.2 else if i = t.2.1 then 6 * n else 0

private def pitch (n : ℕ) := 12 * n + 1

private def time (n : ℕ) (ts : List Test) (r i : ℕ) :=
  pitch n * r + offset n ((blank n :: ts).getD r (blank n)) i

private def links (n : ℕ) (ts : List Test) : List (ℕ × ℕ × ℕ) :=
  ((blank n :: ts).zip (ts ++ [blank n])).zipIdx.flatMap fun p =>
    (List.range n).map fun i =>
      (n * p.2 + i, n * (p.2 + 1) + i,
        pitch n + offset n p.1.2 i - offset n p.1.1 i - 1)

private def target (n : ℕ) (ts : List Test) : ChainsTimeLagsUnitMakespanInstance :=
  (List.replicate (n * (ts.length + 2)) 1, links n ts, pitch n * (ts.length + 1) + 3 * n)

variable {n : ℕ} {es : Edges} {ts : List Test}

private theorem mem_links (a : ℕ × ℕ × ℕ) :
    a ∈ links n ts ↔ ∃ r ≤ ts.length, ∃ i < n,
      (n * r + i, n * (r + 1) + i, time n ts (r + 1) i - time n ts r i - 1) = a := by
  have pair (r : ℕ) (hr : r < ((blank n :: ts).zip (ts ++ [blank n])).length) :
      ((blank n :: ts).zip (ts ++ [blank n]))[r] =
        ((blank n :: ts).getD r (blank n), ts.getD r (blank n)) := by
    rw [List.getElem_zip, List.getD_eq_getElem (blank n :: ts) _ (by simpa using hr)]
    have hr' : r ≤ ts.length := by simpa using hr
    rcases hr'.eq_or_lt with h | h
    · subst r
      simp [List.getElem_append_right, List.getD]
    · rw [List.getElem_append_left h, List.getD_eq_getElem _ _ h]
  rw [links, List.mem_flatMap, List.exists_mem_zipIdx']
  simp only [pair, List.mem_map, List.mem_range, time, Nat.mul_succ, Nat.add_assoc,
    Nat.add_sub_add_left, List.getD, List.getElem?_cons_succ, exists_prop]
  simp

private theorem nodup_links (n : ℕ) (ts : List Test) (d : ℕ) :
    ((links n ts).map fun a => d + a.1).Nodup := by
  simp only [links, List.map_flatMap, List.map_map, Function.comp_def]
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => List.nodup_range.map (fun _ _ h => by simpa using h), ?_⟩
  rw [List.pairwise_iff_getElem]
  intro r s hr hs hrs x hx hy
  simp only [List.getElem_zipIdx, zero_add, List.mem_map, List.mem_range] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, _, hj⟩ := hy
  have := Nat.mul_le_mul_left n (show r + 1 ≤ s from hrs)
  rw [Nat.mul_succ] at this
  omega

private theorem index_lt {r i : ℕ} (hr : r ≤ ts.length + 1) (hi : i < n) :
    n * r + i < (target n ts).1.length := by
  simp only [target, List.length_replicate]
  have := Nat.mul_le_mul_left n hr
  rw [Nat.mul_succ n (ts.length + 1)]
  omega

private theorem target_wf (n : ℕ) (ts : List Test) : WellFormed (target n ts) := by
  refine ⟨fun _ h => (List.mem_replicate.mp h).2, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨r, hr, i, hi, rfl⟩ := (mem_links (n := n) (ts := ts) a).mp ha
    exact ⟨index_lt (by omega) hi, index_lt (by omega) hi⟩
  · simpa [target] using nodup_links n ts 0
  · have he : ∀ a ∈ links n ts, a.2.1 = n + a.1 := by
      intro a ha
      obtain ⟨r, _, i, _, rfl⟩ := (mem_links a).mp ha
      simp only [Nat.mul_succ]
      omega
    change ((links n ts).map _).Nodup
    rw [List.map_congr_left he]
    exact nodup_links n ts n
  · have step {j k : Job (target n ts)} (h : Arc (target n ts) j k) : j.val < k.val := by
      obtain ⟨l, hl⟩ := h
      obtain ⟨r, hr, i, hi, h⟩ := (mem_links (n := n) (ts := ts) _).mp hl
      simp only [Prod.mk.injEq, Nat.mul_succ] at h
      omega
    have inc {j k : Job (target n ts)} (h : Relation.TransGen (Arc (target n ts)) j k) :
        j.val < k.val := by
      induction h with
      | single e => exact step e
      | tail _ e ih => exact lt_trans ih (step e)
    exact fun j h => (lt_irrefl _) (inc h)

private theorem unit_time (j : Job (target n ts)) : processingTime (target n ts) j = 1 :=
  (target_wf n ts).1 _ (List.get_mem _ j)

private theorem row_spec (n : ℕ) (es : Edges) (r : ℕ) :
    let t := (blank n :: rows n es).getD r (blank n)
    t = blank n ∨ (t.1, t.2.1) ∈ es ∧ t.2.2 < 2 * n := by
  by_cases h : r < (blank n :: rows n es).length
  · rw [List.getD_eq_getElem _ _ h]
    have hm := List.getElem_mem h
    generalize (blank n :: rows n es)[r] = t at hm ⊢
    simp only [List.mem_cons, rows, block, List.mem_flatMap, List.mem_map, List.mem_range] at hm
    rcases hm with he | ⟨_, _, e, he, a, ha, rfl⟩
    · exact Or.inl he
    · exact Or.inr ⟨he, ha⟩
  · simp [List.getD, List.getElem?_eq_none (not_lt.mp h)]

private theorem time_last {i : ℕ} (hi : i < n) :
    time n ts (ts.length + 1) i = pitch n * (ts.length + 1) := by
  simp [time, List.getD, offset, blank, hi.ne]

private theorem starts {c : ℕ → Fin 3} (hc : ColProper c es) :
    ChainsTimeLagsUnitMakespanFeasible (target n (rows n es)) := by
  let ts := rows n es
  let f (r i : ℕ) := time n ts r i + (3 * i + (c i).val)
  have sep {r s i j : ℕ} (h : r < s) (hi : i < n) : f r i < f s j := by
    have hb : offset n ((blank n :: ts).getD r (blank n)) i ≤ 9 * n := by
      rcases row_spec n es r with ht | ⟨_, ht⟩
      · rw [ht]
        simp [offset, blank, hi.ne]
      · unfold offset ts
        split_ifs <;> omega
    have hmul := Nat.mul_le_mul_left (pitch n) (show r + 1 ≤ s from h)
    rw [Nat.mul_succ] at hmul
    have hp : pitch n = 12 * n + 1 := rfl
    unfold f time
    omega
  have inj {r i j : ℕ} (hi : i < n) (hj : j < n) (h : f r i = f r j) : i = j := by
    unfold f time at h
    rcases row_spec n es r with ht | ⟨he, _⟩
    · rw [ht] at h
      simp only [offset, blank, hi.ne, hj.ne, ite_false] at h
      omega
    · have hne := hc _ he
      unfold ts offset at h
      simp only at hne
      split_ifs at h <;> subst_vars <;> omega
  let σ (j : Job (target n ts)) := f (j.val / n) (j.val % n)
  have pos (j : Job (target n ts)) : 0 < n := by
    have h := j.isLt
    simp only [target, List.length_replicate] at h
    exact Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  refine ⟨σ, ⟨?_, fun j k h => by rw [unit_time]; exact h⟩, ?_, ?_⟩
  · intro j k h
    have hj := Nat.mod_lt j.val (pos j)
    have hk := Nat.mod_lt k.val (pos k)
    unfold σ at h
    apply Fin.ext
    rcases lt_trichotomy (j.val / n) (k.val / n) with hlt | he | hgt
    · exact (ne_of_lt (sep hlt hj) h).elim
    · rw [he] at h
      have hm := inj hj hk h
      exact (Nat.div_add_mod j.val n).symm.trans (by rw [he, hm, Nat.div_add_mod])
    · exact (ne_of_gt (sep hgt hk) h).elim
  · intro j k l hl
    obtain ⟨r, _, i, hi, he⟩ := (mem_links (n := n) (ts := ts) _).mp hl
    simp only [Prod.mk.injEq] at he
    obtain ⟨hj, hk, rfl⟩ := he
    have ht : time n ts r i < time n ts (r + 1) i := by
      have hh : f r i < f (r + 1) i := sep (Nat.lt_succ_self r) hi
      exact Nat.lt_of_add_lt_add_right hh
    simp only [unit_time, σ, ← hj, ← hk, Nat.mul_add_div (pos j), Nat.mul_add_mod,
      Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero, f]
    omega
  · intro j
    rw [unit_time]
    have hr : j.val / n < ts.length + 2 := by
      rw [Nat.div_lt_iff_lt_mul (pos j), Nat.mul_comm]
      simpa only [target, List.length_replicate] using j.isLt
    have hi := Nat.mod_lt j.val (pos j)
    have h : σ j ≤ f (ts.length + 1) (j.val % n) := by
      unfold σ
      rcases (Nat.le_of_lt_succ hr).eq_or_lt with he | hl
      · rw [he]
      · exact (sep hl hi).le
    unfold f at h
    rw [time_last hi] at h
    change σ j + 1 ≤ pitch n * (ts.length + 1) + 3 * n
    omega

-- Read off the delay of each job. The lag inequality compares consecutive delays even
-- before we know that each actual start dominates its nominal time.
private theorem delays (h : ChainsTimeLagsUnitMakespanFeasible (target n ts)) :
    ∃ d : ℕ → ℕ → ℕ,
      (∀ i < n, ∀ r s, r ≤ s → s ≤ ts.length + 1 → d r i ≤ d s i) ∧
      (∀ i < n, ∀ r ≤ ts.length + 1, d r i < 3 * n) ∧
      ∀ r ≤ ts.length + 1, ∀ i < n, ∀ j < n,
        time n ts r i + d r i = time n ts r j + d r j → i = j := by
  obtain ⟨σ, hs, hl, hk⟩ := h
  let f (r i : ℕ) := if h : n * r + i < (target n ts).1.length then σ ⟨_, h⟩ else 0
  have cmp (i : ℕ) (hi : i < n) (r s : ℕ) (hrs : r ≤ s) (hs' : s ≤ ts.length + 1) :
      f r i + time n ts s i ≤ f s i + time n ts r i := by
    induction s, hrs using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih =>
      have h₁ := index_lt (ts := ts) (r := s) (by omega) hi
      have h₂ := index_lt hs' hi
      have lag := hl ⟨_, h₁⟩ ⟨_, h₂⟩ (time n ts (s + 1) i - time n ts s i - 1)
        ((mem_links _).mpr ⟨s, by omega, i, hi, rfl⟩)
      rw [unit_time] at lag
      specialize ih (by omega)
      simp only [f, dite_eq_left h₁, dite_eq_left h₂] at ih ⊢
      omega
  have lower (i : ℕ) (hi : i < n) (r : ℕ) (hr : r ≤ ts.length + 1) : time n ts r i ≤ f r i := by
    have h₀ : time n ts 0 i = 0 := by simp [time, List.getD, offset, blank, hi.ne]
    have := cmp i hi 0 r (by omega) hr
    omega
  refine ⟨fun r i => f r i - time n ts r i, ?_, ?_, ?_⟩
  · intro i hi r s hrs hs'
    have := cmp i hi r s hrs hs'
    dsimp only
    omega
  · intro i hi r hr
    have last := index_lt (ts := ts) le_rfl hi
    have bound := hk ⟨_, last⟩
    rw [unit_time] at bound
    change _ + 1 ≤ pitch n * (ts.length + 1) + 3 * n at bound
    have := cmp i hi r _ hr le_rfl
    rw [time_last hi, show f (ts.length + 1) i = σ ⟨_, last⟩ by simp [f, last]] at this
    dsimp only
    omega
  · intro r hr i hi j hj he
    rw [Nat.add_sub_of_le (lower i hi r hr), Nat.add_sub_of_le (lower j hj r hr)] at he
    simp only [f, dite_eq_left (index_lt hr hi), dite_eq_left (index_lt hr hj)] at he
    exact Nat.add_left_cancel (congrArg Fin.val (hs.1 he))

private theorem rows_length (n : ℕ) (es : Edges) (k : ℕ) :
    ((List.range k).flatMap fun _ => block n es).length = k * (block n es).length := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, ih, Nat.succ_mul]

-- Each copy contains every test, in a known interval of row indices.
private theorem has_test {k : ℕ} (hk : k < n * (3 * n) + 1) {t : Test} (ht : t ∈ block n es) :
    ∃ r, k * (block n es).length < r ∧ r ≤ (k + 1) * (block n es).length ∧
      (blank n :: rows n es).getD r (blank n) = t := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  refine ⟨k * (block n es).length + j + 1, by omega, by rw [Nat.succ_mul]; omega, ?_⟩
  have he : rows n es = ((List.range k).flatMap fun _ => block n es) ++
      (block n es ++ (List.range (n * (3 * n) - k)).flatMap fun _ => block n es) := by
    unfold rows
    rw [show n * (3 * n) + 1 = k + 1 + (n * (3 * n) - k) by omega, List.range_add,
      List.range_succ]
    simp [List.flatMap_map]
  simp only [he, List.getD, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [rows_length]; omega), rows_length,
    Nat.add_sub_cancel_left, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rfl

private theorem recover (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : ChainsTimeLagsUnitMakespanFeasible (target n (rows n es))) : ∃ c, ColProper c es := by
  obtain ⟨d, mono, small, inj⟩ := delays h
  let m := (block n es).length
  let b := n * (3 * n) + 1
  have bound {k : ℕ} (hk : k ≤ b) : k * m ≤ (rows n es).length + 1 :=
    (Nat.mul_le_mul_right m hk).trans (by unfold rows; rw [rows_length]; exact Nat.le_succ _)
  have stable : ∃ k < b, ∀ i < n, d (k * m) i = d ((k + 1) * m) i := by
    by_contra! bad
    have grows (k : ℕ) (hk : k ≤ b) : k ≤ ∑ i ∈ Finset.range n, d (k * m) i := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have le (i : ℕ) (hi : i ∈ Finset.range n) : d (k * m) i ≤ d ((k + 1) * m) i :=
          mono i (Finset.mem_range.mp hi) _ _ (Nat.mul_le_mul_right m (Nat.le_succ k)) (bound hk)
        obtain ⟨i, hi, hne⟩ := bad k hk
        have mem := Finset.mem_range.mpr hi
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Finset.sum_lt_sum le ⟨i, mem, (le i mem).lt_of_ne hne⟩))
    have := (grows b le_rfl).trans (Finset.sum_le_card_nsmul _ _ (3 * n) fun i hi =>
      (small i (Finset.mem_range.mp hi) _ (bound le_rfl)).le)
    simp [b] at this
  obtain ⟨k, hk, same⟩ := stable
  let δ := d (k * m)
  refine ⟨fun i => ⟨δ i % 3, by omega⟩, fun e hm eq => ?_⟩
  obtain ⟨hu, hv, hne⟩ := he e hm
  have hu' : δ e.1 < 3 * n := small _ hu _ (bound hk.le)
  have hv' : δ e.2 < 3 * n := small _ hv _ (bound hk.le)
  have residue : δ e.1 % 3 = δ e.2 % 3 := congrArg Fin.val eq
  let a := n + δ e.2 / 3 - δ e.1 / 3
  have ha : a < 2 * n := by unfold a; omega
  have ht : (e.1, e.2, a) ∈ block n es := List.mem_flatMap.mpr
    ⟨e, hm, List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩
  obtain ⟨r, lo, up, test⟩ := has_test hk ht
  have hr := up.trans (bound hk)
  have fixed (i : ℕ) (hi : i < n) : d r i = δ i :=
    le_antisymm ((mono i hi _ _ up (bound hk)).trans (same i hi).ge) (mono i hi _ _ lo.le hr)
  apply hne (inj r hr _ hu _ hv ?_)
  rw [fixed _ hu, fixed _ hv]
  simp only [time, test, offset, hne.symm, ite_false, ite_true]
  unfold a
  omega

/-! ### Polynomial-time construction -/

open Polynomial (X C)

private abbrev GraphData := List Bool × Edges
private abbrev Table := List Bool × List Test

private theorem poly_rows : PolyRaw (fun g : GraphData => rows g.1.length g.2) := by
  have len : PolyRaw (fun l : List Bool => l.length) := PolyRaw.length
  have copies := ((len.natMul ((PolyRaw.const 3).natMul len)).natAdd (PolyRaw.const 1)).range
    (X * (C 3 * X) + 1) (fun l => by
      have := PolyRaw.length_le_encode_list l
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one]
      gcongr)
  have shifts := ((PolyRaw.const 2).natMul len).range (C 2 * X) (fun l => by
    have := PolyRaw.length_le_encode_list l
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega)
  have hb : PolyRaw (fun g : GraphData => block g.1.length g.2) := by
    unfold block
    refine PolyRaw.listFlatMap PolyRaw.snd ?_
    refine PolyRaw.listMap ((PolyRaw.fst.comp PolyRaw.fst).comp shifts) ?_
    exact (PolyRaw.fst.comp PolyRaw.snd_fst).pair
      ((PolyRaw.fst.comp PolyRaw.snd_snd).pair PolyRaw.snd)
  exact PolyRaw.listFlatMap (f := fun g _ => block g.1.length g.2)
    (PolyRaw.fst.comp copies) (PolyRaw.fst.comp hb)

private theorem poly_offset {α : Type} [BitstringEncoding α] {n i : α → ℕ} {t : α → Test}
    (hn : PolyRaw n) (ht : PolyRaw t) (hi : PolyRaw i) :
    PolyRaw (fun x => offset (n x) (t x) (i x)) := by
  have u := (hi.pair (ht.comp PolyRaw.fst)).comp PolyRaw.natEq
  have v := (hi.pair (ht.comp PolyRaw.snd_fst)).comp PolyRaw.natEq
  have left := ((PolyRaw.const 3).natMul hn).natAdd
    ((PolyRaw.const 3).natMul (ht.comp PolyRaw.snd_snd))
  simpa only [offset, decide_eq_true_eq] using
    u.ite left (v.ite ((PolyRaw.const 6).natMul hn) (PolyRaw.const 0))

private theorem poly_links : PolyRaw (fun p : Table => links p.1.length p.2) := by
  have len : PolyRaw (fun p : Table => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have z : PolyRaw (fun p : Table => blank p.1.length) :=
    len.pair (len.pair (PolyRaw.const 0))
  have pairs := ((z.cons PolyRaw.snd).pair (PolyRaw.snd.append z.singleton)).comp PolyRaw.zip
  unfold links
  refine PolyRaw.listFlatMapIdx pairs ?_
  refine PolyRaw.listMap (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.rangeLength)) ?_
  let A := (Table × (Test × Test) × ℕ) × ℕ
  have hn : PolyRaw (fun p : A => p.1.1.1.length) := PolyRaw.fst.comp (PolyRaw.fst.comp len)
  have hr : PolyRaw (fun p : A => p.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have ht : PolyRaw (fun p : A => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have step := ((PolyRaw.const 12).natMul hn).natAdd (PolyRaw.const 1)
  have lag := ((step.natAdd (poly_offset hn (ht.comp PolyRaw.snd) PolyRaw.snd)).natSub
    (poly_offset hn (ht.comp PolyRaw.fst) PolyRaw.snd)).natSub (PolyRaw.const 1)
  exact ((hn.natMul hr).natAdd PolyRaw.snd).pair
    (((hn.natMul (hr.natAdd (PolyRaw.const 1))).natAdd PolyRaw.snd).pair lag)

private theorem poly_target : PolyRaw (fun p : Table => target p.1.length p.2) := by
  have hn : PolyRaw (fun p : Table => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hm : PolyRaw (fun p : Table => p.2.length) := PolyRaw.snd.comp PolyRaw.length
  have jobs := (hn.natMul (hm.natAdd (PolyRaw.const 2))).range (X * (X + C 2)) (fun p => by
    have h := PolyRaw.length_le_encode_list p.1
    have h' := PolyRaw.length_le_encode_list p.2
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      PolyRaw.encode_prod, List.length_append, length_delimit]
    exact Nat.mul_le_mul (by omega) (by omega))
  have ones := jobs.listMap (f := fun _ _ => (1 : ℕ)) (PolyRaw.const 1)
  have step := ((PolyRaw.const 12).natMul hn).natAdd (PolyRaw.const 1)
  have deadline := (step.natMul (hm.natAdd (PolyRaw.const 1))).natAdd ((PolyRaw.const 3).natMul hn)
  exact (ones.pair (poly_links.pair deadline)).congr fun _ => by
    simp only [target, pitch, List.map_const', List.length_range]

-- As in the reduction to Exact Cover by 3-Sets, retain unary fields as lists. A single bit
-- of state distinguishes the doubly framed first endpoint from the other fields.
private def fieldStep : Bool → Bool → Bool × List Bool
  | false, true => (false, List.replicate 5 true ++ [false])
  | true, true => (true, List.replicate 11 true ++ [false])
  | false, false => (true, [false])
  | true, false => (false, [true, false])

private def frame := StreamScan.scan fieldStep (fun _ => [])

private def ticks (n : ℕ) := List.replicate n true

private theorem frame_encode (n : ℕ) (es : Edges) :
    frame false (encodeE n es) = bitEncode (ticks n, es.map fun e => (ticks e.1, ticks e.2)) := by
  have one (m : ℕ) (r : List Bool) :
      frame false (ticks m ++ false :: r) = delimit (bitEncode (ticks m)) ++ frame true r := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show ticks (m + 1) = true :: ticks m from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
  have two (u v : ℕ) (r : List Bool) :
      frame true (ticks u ++ false :: (ticks v ++ false :: r)) =
        delimit (bitEncode (ticks u, ticks v)) ++ frame true r := by
    rw [PolyRaw.encode_pair]
    induction u with
    | zero => exact congrArg (fun l => [true, false] ++ l) (one v r)
    | succ u ih =>
      rw [show ticks (u + 1) = true :: ticks u from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 11 true ++ [false]) ++ l) ih
  rw [encodeE_eq, ← show ticks n = List.replicate n true from rfl, one, PolyRaw.encode_pair]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact two e.1 e.2 _

private abbrev Fields := List Bool × List (List Bool × List Bool)

private def graph (p : Fields) : GraphData :=
  (p.1, p.2.map fun e => (e.1.length, e.2.length))

private theorem poly_graph : PolyRaw graph := by
  unfold graph
  refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap PolyRaw.snd ?_)
  exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)

private theorem target_correct (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      chainsTimeLagsUnitMakespanDec (bitEncode (target n (rows n es))) := by
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper he]
  simp only [chainsTimeLagsUnitMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    target_wf, true_and]
  exact ⟨fun ⟨_, _, hc⟩ => starts hc, fun h =>
    ⟨fun e hm => ⟨(he e hm).1, (he e hm).2.1⟩, recover he h⟩⟩

/-- **SAT reduces to SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu, Hoogeveen and Lenstra (2004), Theorem 24 (NP-hardness,
chains of two jobs); Yu (1996). -/
public theorem satDec_polyManyOneRed_chainsTimeLagsUnitMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec chainsTimeLagsUnitMakespanDec := by
  obtain ⟨f, hf, henc⟩ := poly_graph.comp ((PolyRaw.fst.pair poly_rows).comp poly_target)
  have scan := StreamScan.polyScan fieldStep (fun _ => []) false
  refine ⟨f ∘ frame false ∘ reduceCol, isPolyTime_reduceCol.comp (scan.comp hf), fun x => ?_⟩
  obtain ⟨n, es, hx, he⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, frame_encode, henc]
  simpa only [graph, List.map_map, Function.comp_def, ticks, List.length_replicate, Prod.mk.eta,
    List.map_id'] using target_correct he

end MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
