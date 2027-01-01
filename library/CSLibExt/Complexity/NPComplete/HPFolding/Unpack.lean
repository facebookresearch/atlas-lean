/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Strips
import Mathlib.Tactic

/-!
# Recovering the bin assignment from the rows of a square
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal Finset

variable {d : Data}

theorem Placement.labels (r : Placement d) :
    ∃ g : ℕ → Fin d.bins,
      (∀ i, i + 1 < d.payload.length → d.payload.getD (i + 1) 0 = 2 → g i = g (i + 1)) ∧
      ∀ b : Fin d.bins, ((range d.payload.length).filter fun i => g i = b).card ≤
        d.core + d.room b + d.pad := by
  have gaps (n k : ℕ) :
      let f := ((List.range n).reverse.flatMap fun b => [2, d.roof b]) ++ [2]
      f.getD k 2 ≠ 2 → ∃ b < n, k = 2 * (n - 1 - b) + 1 ∧ f.getD k 2 = d.roof b := by
    induction n generalizing k with
    | zero =>
      rcases k with _ | k <;> simp [List.getD]
    | succ n ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.flatMap_cons, List.cons_append, List.nil_append]
      rcases k with _ | _ | k
      · simp
      · intro _
        exact ⟨n, by omega, by omega, rfl⟩
      · simp only [List.getD_cons_succ]
        intro hk
        obtain ⟨b, hb, e, h⟩ := ih k hk
        exact ⟨b, by omega, by omega, h⟩
  have ex (i : ℕ) : ∃ k, k ≤ d.frame.length + 1 ∧ r.wall k < r.row i +
      (if i < d.payload.length then 0 else 1) := by
    refine ⟨_, le_rfl, ?_⟩
    rw [r.bottom]
    split
    · next h => simpa using (r.inside i h).1
    · omega
  let cut (i : ℕ) := Nat.find (ex i)
  have cross (i : ℕ) (hi : i < d.payload.length) :
      ∃ b : Fin d.bins, cut i = 2 * (d.bins - 1 - b.val) + 2 ∧
        r.wall (cut i) < r.row i ∧ r.row i < r.wall (cut i - 1) ∧
        r.wall (cut i - 1) ≤ r.wall (cut i) + (d.core + d.room b + d.pad) + 1 := by
    have hc : cut i ≤ d.frame.length + 1 ∧ r.wall (cut i) < r.row i := by
      have hc : cut i ≤ d.frame.length + 1 ∧ r.wall (cut i) < r.row i +
          (if i < d.payload.length then 0 else 1) := Nat.find_spec (ex i)
      simpa only [ite_eq_left hi, add_zero] using hc
    have hp : 0 < cut i := by
      by_contra! h
      have hs := (r.inside i hi).2
      rw [Nat.eq_zero_of_le_zero h, r.top] at hc
      omega
    have hd := Nat.find_min (ex i) (m := cut i - 1) (show cut i - 1 < cut i by omega)
    rw [ite_eq_left hi] at hd
    have ha := r.apart i hi (cut i - 1) (by omega)
    have hstep := r.step (cut i - 1) (by omega)
    rw [Nat.sub_add_cancel hp] at hstep
    obtain ⟨b, hb, hk, he⟩ := gaps d.bins (cut i - 1) (by change d.frame.getD _ 2 ≠ 2; omega)
    change d.frame.getD _ 2 = d.roof b at he
    rw [he, Data.roof] at hstep
    refine ⟨⟨b, hb⟩, by dsimp only; omega, hc.2, by omega, ?_⟩
    dsimp only
    omega
  have assign (i : ℕ) : ∃ b : Fin d.bins, i < d.payload.length →
      cut i = 2 * (d.bins - 1 - b.val) + 2 := by
    by_cases hi : i < d.payload.length
    · obtain ⟨b, hb, -⟩ := cross i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨⟨0, by simp [Data.bins]⟩, fun h => (hi h).elim⟩
  choose g hg using assign
  refine ⟨g, ?_, ?_⟩
  · intro i hi hPP
    have hi' : i < d.payload.length := by omega
    have hn := r.consecutive i hi hPP
    have he : cut i = cut (i + 1) := by
      apply Nat.find_congr'
      intro k
      simp only [ite_eq_left hi, ite_eq_left hi', add_zero]
      refine and_congr_right fun hk => ?_
      have h₁ := r.apart i hi' k hk
      have h₂ := r.apart (i + 1) hi k hk
      omega
    have h₁ := hg i hi'
    have h₂ := hg (i + 1) hi
    exact Fin.ext (by omega)
  · intro b
    let k := 2 * (d.bins - 1 - b.val) + 2
    let a := r.wall k + 1
    let n := d.core + d.room b + d.pad
    have hin : Set.MapsTo r.row ↑((range d.payload.length).filter fun i => g i = b)
        ↑(Ico a (a + n)) := by
      intro i h
      obtain ⟨hi, rfl⟩ := mem_filter.mp h
      have hi' := mem_range.mp hi
      obtain ⟨c, hc, h₁, h₂, h₃⟩ := cross i hi'
      have he := hg i hi'
      have : c = g i := Fin.ext (by omega)
      subst c
      apply mem_Ico.mpr
      dsimp only [a, k, n]
      rw [← he]
      omega
    have hl := card_le_card_of_injOn r.row hin (r.distinct.mono fun _ h =>
      mem_range.mp (mem_filter.mp h).1)
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using hl

private inductive Bundles (w : ℕ → ℕ) : List ℕ → List ℕ → Prop
  | nil : Bundles w [] []
  | cons {x : ℕ} {xs next : List ℕ} (pre : List ℕ) (n k : ℕ) (post : List ℕ)
      (size : w x ≤ k + 1) (rest : Bundles w xs next) :
      Bundles w (x :: xs) (pre ++ (n :: List.replicate k 2) ++ post ++ next)

private theorem Bundles.charge {w : ℕ → ℕ} {xs gs : List ℕ} (h : Bundles w xs gs)
    (g : ℕ → Fin d.bins) (off : ℕ)
    (hg : ∀ i, i + 1 < gs.length → gs.getD (i + 1) 0 = 2 →
      g (off + i) = g (off + (i + 1))) :
    ∃ a : Fin xs.length → Fin d.bins, ∀ b,
      (∑ i with a i = b, w (xs.get i)) ≤
        ∑ j ∈ range gs.length, if g (off + j) = b then 1 else 0 := by
  induction h generalizing off with
  | nil => exact ⟨Fin.elim0, by simp⟩
  | @cons x xs next pre n k post size rest ih =>
    let chunk := pre ++ (n :: List.replicate k 2) ++ post
    have gc (i : ℕ) (hi : i + 1 < (chunk ++ next).length) (he : (chunk ++ next)[i+1] = 2) :
        g (off + i) = g (off + (i + 1)) := by
      apply hg i hi
      change (chunk ++ next).getD (i + 1) 0 = 2
      simp only [List.getD, List.getElem?_eq_getElem hi, he, Option.getD_some]
    have hn (i : ℕ) (hi : i + 1 < next.length) (he : next.getD (i + 1) 0 = 2) :
        g (off + chunk.length + i) = g (off + chunk.length + (i + 1)) := by
      simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at he
      rw [add_assoc, add_assoc, ← add_assoc chunk.length]
      apply gc _ (by simp only [List.length_append]; omega)
      rw [List.getElem_append_right (by omega)]
      simpa only [show chunk.length + i + 1 - chunk.length = i + 1 by omega] using he
    obtain ⟨a, ha⟩ := ih _ hn
    let z := g (off + pre.length)
    have hz (t : ℕ) (ht : t ≤ k) : g (off + (pre.length + t)) = z := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [← add_assoc pre.length, ← gc (pre.length + t) (by
          simp only [chunk, List.length_append, List.length_cons, List.length_replicate]; omega)
          (by
            unfold chunk
            rw [List.getElem_append_left (by
                  simp only [List.length_append, List.length_cons, List.length_replicate]; omega),
              List.getElem_append_left (by
                  simp only [List.length_append, List.length_cons, List.length_replicate]; omega),
              List.getElem_append_right (by omega)]
            simp only [show pre.length + t + 1 - pre.length = t + 1 by omega,
              List.getElem_cons_succ, List.getElem_replicate])]
        exact ih (by omega)
    refine ⟨Fin.cons z a, fun b => ?_⟩
    change (∑ i : Fin (xs.length + 1) with (Fin.cons z a : Fin (xs.length + 1) → Fin d.bins) i = b,
      w ((x :: xs).get i)) ≤
      ∑ j ∈ range (chunk ++ next).length, if g (off + j) = b then 1 else 0
    rw [sum_filter, Fin.sum_univ_succ, List.length_append, sum_range_add]
    have tail (i : Fin xs.length) : (x :: xs).get i.succ = xs.get i := rfl
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_cons_zero, tail]
    apply Nat.add_le_add
    · split_ifs with hzb
      · have hlen : k + 1 + pre.length ≤ chunk.length := by
          simp only [chunk, List.length_append, List.length_cons, List.length_replicate]; omega
        change w x ≤ ∑ j ∈ range chunk.length, if g (off + j) = b then 1 else 0
        have hl := sum_le_sum_of_subset (f := fun j => if g (off + j) = b then 1 else 0)
          (range_mono (show pre.length + (k + 1) ≤ chunk.length by omega))
        apply le_trans _ hl
        rw [sum_range_add]
        have hk : (∑ j ∈ range (k + 1), if g (off + (pre.length + j)) = b then 1 else 0) =
            k + 1 := by
          rw [sum_congr rfl (g := fun _ => 1) (fun j hj =>
            ite_eq_left ((hz j (by simpa using mem_range.mp hj)).trans hzb))]
          simp
        omega
      · exact Nat.zero_le _
    · specialize ha b
      rw [sum_filter] at ha
      simpa only [add_assoc, chunk] using ha

theorem Placement.loads (r : Placement d) :
    ∃ a : Fin d.items.length → Fin d.bins, ∀ b : Fin d.bins,
      (∑ i with a i = b, d.weight (d.items.get i)) ≤ d.room b + d.pad := by
  let run (ws : List ℕ) (j : ℕ) := (ws.zipIdx j).flatMap fun t => d.layer t.1 t.2
  have items (xs : List ℕ) (j : ℕ) : Bundles d.weight xs (run (xs.flatMap d.tour) j) := by
    induction xs generalizing j with
    | nil => exact .nil
    | cons x xs ih =>
      let l := List.replicate (2 * d.p - 1) (0 : ℕ)
      let u := List.replicate (6 * d.p - 2) (0 : ℕ)
      have add (ws vs : List ℕ) (k : ℕ) : run (ws ++ vs) k = run ws k ++
          run vs (k + ws.length) := by simp only [run, List.zipIdx_append, List.flatMap_append]
      rw [List.flatMap_cons, add]
      change Bundles _ _ (run (l ++ [d.weight x] ++ u) j ++ _)
      rw [add, add]
      have h := Bundles.cons (w := d.weight) (x := x) (run l j) (d.bridge (j + l.length))
        (d.weight x) ([d.jump] ++ run u (j + (l ++ [d.weight x]).length)) (by omega)
        (ih (j + (d.tour x).length))
      simpa only [run, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
        Data.layer, List.append_assoc, List.cons_append, List.nil_append] using h
  have centres (xs : List ℕ) : Bundles (fun _ => d.core) xs (xs.flatMap d.centre) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      have h := Bundles.cons (w := fun _ => d.core) (x := x) []
        (d.bridge (d.waves.length + x)) (d.core - 1) [] (by omega) ih
      simpa only [List.flatMap_cons, Data.centre, List.append_nil, List.nil_append,
        List.cons_append] using h
  let l := run d.waves 0
  let u := (List.range d.bins).flatMap d.centre
  have he : d.payload = l ++ u := rfl
  obtain ⟨g, hg, hb⟩ := r.labels
  rw [he, List.length_append] at hg hb
  have hl (i : ℕ) (hi : i + 1 < l.length) (h : l.getD (i + 1) 0 = 2) :
      g (0 + i) = g (0 + (i + 1)) := by
    simp only [zero_add]
    apply hg i (by omega)
    simpa only [List.getD, List.getElem?_append_left hi] using h
  have hu (i : ℕ) (hi : i + 1 < u.length) (h : u.getD (i + 1) 0 = 2) :
      g (l.length + i) = g (l.length + (i + 1)) := by
    rw [← add_assoc]
    apply hg _ (by omega)
    simpa only [List.getD, List.getElem?_append_right (show l.length ≤ l.length + i + 1 by omega),
      show l.length + i + 1 - l.length = i + 1 by omega] using h
  obtain ⟨a, ha⟩ := (items d.items 0).charge g 0 hl
  obtain ⟨c, hc⟩ := (centres (List.range d.bins)).charge g l.length hu
  let n (b : Fin d.bins) := (univ.filter fun i => c i = b).card
  have bound (b : Fin d.bins) :
      (∑ i with a i = b, d.weight (d.items.get i)) + n b * d.core ≤ d.core + d.room b + d.pad := by
    apply le_trans _ (hb b)
    have count (s : Finset ℕ) : (s.filter fun i => g i = b).card =
        ∑ i ∈ s, if g i = b then 1 else 0 := by rw [← sum_filter]; simp
    rw [count, sum_range_add]
    apply Nat.add_le_add
    · simpa only [l, Data.waves, zero_add] using ha b
    · simpa only [n, u, sum_const, smul_eq_mul] using hc b
  have small (b : Fin d.bins) (_ : b ∈ univ) : n b ≤ 1 := by
    have ho := bound b
    have hr : d.room b ≤ d.scale * d.budget := by unfold Data.room; split <;> omega
    have hp : d.pad ≤ d.scale := by unfold Data.scale; omega
    have hl : d.room b + d.pad < d.core := by unfold Data.core; omega
    by_contra! ht
    have := Nat.mul_le_mul_right d.core (show 2 ≤ n b by omega)
    omega
  have eq : (∑ b, n b) = ∑ _ : Fin d.bins, 1 := by
    have h := sum_fiberwise univ c (fun _ => (1 : ℕ))
    simpa only [n, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin,
      List.length_range] using h
  refine ⟨a, fun b => ?_⟩
  have h := (sum_eq_sum_iff_of_le small).mp eq b (mem_univ _)
  have e := bound b
  rw [h, one_mul] at e
  omega

theorem unpack (d : Data) (h : Valid d) (r : Placement d) :
    ExactFourBin d.p d.target d.items := by
  obtain ⟨a, ha⟩ := r.loads
  have hp : d.pad < d.scale := by unfold Data.scale Data.pad; omega
  have odd (i : Fin d.items.length) : (a i).val % 2 = 1 := by
    by_contra he
    have ht := ha (a i)
    rw [Data.room, ite_eq_right he, zero_add] at ht
    have hl := single_le_sum (f := fun j => d.weight (d.items.get j)) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_univ i, rfl⟩ : i ∈ univ.filter fun j => a j = a i)
    have hx := hl.trans ht
    have hb : 1 ≤ d.items.get i + d.unit := by unfold Data.unit; omega
    have : d.scale ≤ d.weight (d.items.get i) := by
      simpa only [mul_one, Data.weight] using Nat.mul_le_mul_left d.scale hb
    omega
  let bin (i : Fin d.items.length) : Fin d.p :=
    ⟨(a i).val / 2, by have hk := (a i).isLt; unfold Data.bins at hk; have := odd i; omega⟩
  let part (b : Fin d.p) := univ.filter fun i => bin i = b
  have cap (b : Fin d.p) :
      (∑ i ∈ part b, d.items.get i) + (part b).card * d.unit ≤ d.budget := by
    let z : Fin d.bins := ⟨2 * b.val + 1, by unfold Data.bins; omega⟩
    have he : (univ.filter fun i => a i = z) = part b := by
      ext i
      have := odd i
      simp only [part, mem_filter, mem_univ, true_and, Fin.ext_iff, bin, z]
      omega
    have hz := ha z
    rw [he, Data.room, ite_eq_left (show z.val % 2 = 1 by dsimp [z]; omega)] at hz
    simp only [Data.weight, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at hz
    by_contra! hlt
    have hh := Nat.mul_le_mul_left d.scale (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hh
    omega
  have four (b : Fin d.p) (_ : b ∈ univ) : (part b).card ≤ 4 := by
    have hx := cap b
    unfold Data.budget Data.unit at hx
    by_contra! hgt
    have := Nat.mul_le_mul_right (d.target + 1) (show 5 ≤ (part b).card by omega)
    omega
  have hc : (∑ b, (part b).card) = ∑ _ : Fin d.p, 4 := by
    simpa only [part, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin, h.count,
      one_mul, mul_comm] using sum_fiberwise univ bin (fun _ => (1 : ℕ))
  have hcard (b : Fin d.p) := (sum_eq_sum_iff_of_le four).mp hc b (mem_univ _)
  have fit (b : Fin d.p) (_ : b ∈ univ) : (∑ i ∈ part b, d.items.get i) ≤ d.target := by
    have := cap b
    rw [hcard b, Data.budget] at this
    omega
  have hs : (∑ b, ∑ i ∈ part b, d.items.get i) = ∑ _ : Fin d.p, d.target := by
    unfold part
    rw [sum_fiberwise, ← List.sum_ofFn, List.ofFn_get, h.total]
    simp
  exact ⟨bin, hcard, fun b => (sum_eq_sum_iff_of_le fit).mp hs b (mem_univ _)⟩

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
