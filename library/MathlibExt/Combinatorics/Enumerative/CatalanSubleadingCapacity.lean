/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity
import all MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity

/-!
# Catalan words one unit below maximum capacity

For lengths at least seven, a near-maximal word is an optimal ridge with one floor entry
raised, or a neighboring ridge that already misses the maximum by one. For lengths four
through six the coefficient is counted separately. See Mansour and Shattuck, Corollary 4,
equation (20), pp. 14–15.
-/

namespace MetaMathlibExt
namespace CapacityValley
open Finset

private def floorSet (n d : ℕ) : Finset (Fin n) :=
  univ.filter fun j => d < j.val ∧ j.val < n - d

private def raised {n : ℕ} (d : ℕ) (A : Finset (Fin n)) (j : Fin n) : ℕ :=
  ridgeWord d j + if j ∈ A then 1 else 0

private lemma grow_between {n : ℕ} {w : Fin n → ℕ} (hw : w ∈ catalanWords n)
    {a b : Fin n} (hab : a ≤ b) : w b + a.val ≤ w a + b.val := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have step := ((mem_catalanWords_iff w).mp hw).2.2
    have dec : Antitone (fun i : Fin (n + 1) => (w i : ℤ) - i.val) := by
      apply Fin.antitone_iff_succ_le.mpr; intro i
      have h := step i.castSucc i.succ rfl
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    have h := dec hab; dsimp only at h; omega

-- With a budget of just one missing cell, every non-record column has depth at
-- least d - 1. Only heights 1 and 2 can occur there. The records force both outer ramps.
private lemma frame_shape {n d : ℕ} {w : Fin n → ℕ} (hw : w ∈ catalanWords n) (hd : 2 ≤ d)
    (f : RidgeFrame w d 1) : ∃ A ⊆ floorSet n d, w = raised d A := by
  classical
  obtain ⟨pos, zero, step⟩ := (mem_catalanWords_iff w).mp hw
  let top : Fin (d + 1) := ⟨d, by omega⟩
  let peak := f.left top
  have pk : w peak = d + 1 := f.left_val top
  have earlier := f.left_lt top
  have l_le (a) : f.left a ≤ peak := by
    by_contra! e; have h := f.left_pre a peak e; have := a.isLt; omega
  have located (j : Fin n) (h : capDepth w j + 1 < d) :
      (∃ a, f.left a = j) ∨ ∃ a, f.right a = j := by
    by_contra! miss
    have := f.deficit j miss.1 miss.2; omega
  have ceiling (j : Fin n) : w j ≤ d + 1 := by
    by_contra! big
    obtain ⟨p, _, hp, pre⟩ := first_record w hw j (by omega : 1 ≤ d + 2) big
    have hz := record_depth_zero w p (fun k hk => (pre k hk).trans_eq hp.symm)
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := located p (by omega)
    · have := f.left_val a; have := a.isLt; omega
    · have := f.right_val a; have := a.isLt; omega
  have upper (j : Fin n) : capDepth w j ≤ d + 1 - w j :=
    Nat.sub_le_sub_right ((min_le_left _ _).trans (Finset.sup_le fun k _ => ceiling k)) _
  have high (j : Fin n) (hj : 2 < w j) : (∃ a, f.left a = j) ∨ ∃ a, f.right a = j :=
    located j (by have := upper j; omega)
  have before (j : Fin n) (hj : j ≤ peak) : beforeCap w j ≤ d := by
    apply Finset.sup_le; intro k hk
    have := f.left_pre top k (((mem_filter.mp hk).2).trans_le hj)
    change w k < d + 1 at this; omega
  have prefix₂ (j : Fin n) (hj : j ≤ peak) (h₂ : 2 ≤ w j) : ∃ a, f.left a = j := by
    have hbound := Nat.sub_le_sub_right ((min_le_left (beforeCap w j) (afterCap w j)).trans
      (before j hj)) (w j)
    change capDepth w j ≤ _ at hbound
    apply (located j (by omega)).resolve_right
    rintro ⟨a, rfl⟩; exact (f.right_gt a).not_ge (hj.trans earlier.le)
  have prefix_record (j : Fin n) (hj : j ≤ peak) : ∃ a, f.left a = j := by
    by_contra nope
    have h₁ : w j = 1 := by have := pos j; by_contra ne; exact nope (prefix₂ j hj (by omega))
    obtain ⟨k, hjk, hk, pre⟩ := first_crossing w step j 2 (by omega) ⟨peak, hj, by omega⟩
    have hkp : k ≤ peak := by
      by_contra! lt
      have := pre peak hj lt; omega
    obtain ⟨a, rfl⟩ := prefix₂ k hkp hk.ge
    have low : beforeCap w j ≤ 1 := by
      apply Finset.sup_le; intro l hl
      have h := f.left_pre a l (((mem_filter.mp hl).2).trans hjk)
      have := f.left_val a; omega
    have hz : capDepth w j = 0 := Nat.sub_eq_zero_of_le ((min_le_left _ _).trans (by omega))
    rcases located j (by omega) with l | ⟨a, rfl⟩
    · exact nope l
    · exact (f.right_gt a).not_ge (hj.trans earlier.le)
  have ramp (k : ℕ) : ∀ j : Fin n, j.val = k → j ≤ peak → w j = k + 1 := by
    induction k with
    | zero => intro j hj _; exact zero j hj
    | succ k ih =>
      intro j hj hle
      let prev : Fin n := ⟨k, by have := j.isLt; omega⟩
      have hpj : prev < j := show k < j.val by omega
      obtain ⟨a, rfl⟩ := prefix_record j hle
      have := ih prev rfl (hpj.le.trans hle); have := f.left_pre a prev hpj
      have := step prev (f.left a) hj; have := f.left_val a; omega
  have pi : peak.val = d := by have := ramp peak.val peak rfl le_rfl; omega
  let last : Fin n := ⟨n - 1, by have := peak.isLt; omega⟩
  have last_ge (j : Fin n) : j ≤ last := show j.val ≤ n - 1 by have := j.isLt; omega
  have dz : capDepth w last = 0 := by
    have z : afterCap w last ≤ 0 := Finset.sup_le fun j hj =>
      ((last_ge j).not_gt (mem_filter.mp hj).2).elim
    exact Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (by omega))
  have rv (j : Fin n) (hj : f.pivot < j) (hl : 2 < w j) : ∃ a, f.right a = j := by
    apply (high j hl).resolve_left; rintro ⟨a, rfl⟩; exact (f.left_lt a).not_gt hj
  obtain ⟨a, ha⟩ : ∃ a, f.right a = last := by
    apply (located last (by omega)).resolve_left
    rintro ⟨a, e⟩; exact (f.left_lt a).not_ge (e ▸ last_ge f.pivot)
  let rt : Fin d := ⟨d - 1, by omega⟩
  have endval : w last = d + 1 := by
    have topval := f.right_val rt; change w (f.right rt) = d - 1 + 2 at topval
    rcases eq_or_lt_of_le (last_ge (f.right rt)) with e | e
    · rw [← e]; omega
    · have h := f.right_pre a (f.right rt) (f.right_gt rt).le (ha ▸ e)
      have := a.isLt; omega
  have room := grow_between hw (last_ge f.pivot)
  change w last + f.pivot.val ≤ w f.pivot + (n - 1) at room
  have one := f.pivot_one
  have tail (k : ℕ) (hk : k < d) : ∀ j : Fin n, j.val + k = n - 1 → w j = d + 1 - k := by
    induction k with
    | zero => intro j hj; rwa [show j = last from Fin.ext (by dsimp [last]; omega)]
    | succ k ih =>
      intro j hj
      let nxt : Fin n := ⟨j.val + 1, by have := last.isLt; dsimp [last] at this; omega⟩
      have hn := ih (by omega) nxt (by dsimp [nxt]; omega)
      have pj : f.pivot ≤ j := show f.pivot.val ≤ j.val by omega
      have jn : j < nxt := show j.val < j.val + 1 by omega
      obtain ⟨a, eqn⟩ := rv nxt (pj.trans_lt jn) (by omega)
      have h := f.right_pre a j pj (eqn ▸ jn); have v := f.right_val a; rw [eqn] at v
      have := step j nxt rfl; omega
  let A := (floorSet n d).filter fun j => w j = 2
  refine ⟨A, filter_subset .., ?_⟩; funext j
  have jn := j.isLt
  by_cases hleft : j.val ≤ d
  · have val := ramp j.val j rfl (show j.val ≤ peak.val by omega)
    simp [raised, A, floorSet, ridgeWord, hleft.not_gt, show j.val < d + 1 by omega, val]
  by_cases hright : n - d ≤ j.val
  · have ht := tail (n - 1 - j.val) (by omega) j (by omega)
    simp only [raised, A, floorSet, mem_filter, mem_univ, hright.not_gt, and_false,
      false_and, ite_false, add_zero, ridgeWord, ite_eq_right (by omega : ¬j.val < d + 1)]
    omega
  have mid : j ∈ floorSet n d := by simp [floorSet]; omega
  have hj : w j ≤ 2 := by
    by_contra! big
    rcases high j big with ⟨a, rfl⟩ | ⟨a, eqn⟩
    · have h : (f.left a).val ≤ peak.val := l_le a; omega
    · have va := f.right_val a; rw [eqn] at va
      let k := d + 1 - w j
      let q : Fin n := ⟨n - 1 - k, by dsimp [k]; omega⟩
      have qv := tail k (by dsimp [k]; have := ceiling j; omega) q (by dsimp [q,k]; omega)
      have jq : j < q := show j.val < n - 1 - k by dsimp [k]; omega
      have hq := rv q ((eqn ▸ f.right_gt a).trans jq) (by dsimp [k] at qv; have := ceiling j; omega)
      obtain ⟨a', e⟩ := hq; have va' := f.right_val a'; rw [e] at va'
      have aa : a = a' := Fin.ext (by dsimp [k] at qv; have := ceiling j; omega)
      exact jq.ne (eqn.symm.trans (aa ▸ e))
  have := pos j
  simp only [raised, A, mem_filter, mid, true_and, ridgeWord,
    ite_eq_right (by omega : ¬ j.val < d + 1), Nat.sub_eq_zero_of_le (by omega : j.val ≤ n - d - 1),
    add_zero]; split <;> omega

private lemma flat {n d : ℕ} {j : Fin n} (h : j ∈ floorSet n d) : ridgeWord d j = 1 := by
  obtain ⟨l, r⟩ : d < j.val ∧ j.val < n - d := (mem_filter.mp h).2
  simp [ridgeWord, show ¬ j.val < d + 1 by omega, show j.val - (n - d - 1) = 0 by omega]

private lemma raised_eq {n d : ℕ} {A : Finset (Fin n)} {j : Fin n} (s : A ⊆ floorSet n d)
    (h : ¬ (d < j.val ∧ j.val < n - d)) : raised d A j = ridgeWord d j := by
  have off : j ∉ A := fun hj => h ((mem_filter.mp (s hj)).2)
  simp [raised, off]

private lemma raised_le {n d : ℕ} {A : Finset (Fin n)} (hd : 0 < d) (s : A ⊆ floorSet n d)
    (j : Fin n) : raised d A j ≤ d + 1 := by
  by_cases h : j ∈ A
  · simp [raised, h, flat (s h)]; omega
  · simpa [raised, h] using ridgeWord_le (n := n) d j

private lemma raised_mem {n d : ℕ} {A : Finset (Fin n)} (s : A ⊆ floorSet n d) :
    raised d A ∈ catalanWords n := by
  obtain ⟨p, z, g⟩ := (mem_catalanWords_iff _).mp (ridgeWord_mem (n := n) d)
  refine (mem_catalanWords_iff _).mpr ⟨fun i => (p i).trans (Nat.le_add_right ..), ?_, ?_⟩
  · intro i hi; rw [raised_eq s (by omega), z i hi]
  · intro i j hj
    by_cases h : j ∈ A
    · have pos := p i; simp only [raised, ite_eq_left h, flat (s h)]; omega
    · have hle := g i j hj; simp only [raised, ite_eq_right h, add_zero]; omega

-- The two peaks still have height d + 1. Thus each newly raised floor column removes
-- exactly one water cell, and no ceiling changes.
private lemma raised_capacity {n d : ℕ} {A : Finset (Fin n)} (hd : 0 < d)
    (hn : 2 * (d + 1) ≤ n) (s : A ⊆ floorSet n d) :
    wordCapacity (raised d A) + A.card = wordCapacity (ridgeWord (n := n) d) := by
  let w := raised d A
  have depth (j : Fin n) : capDepth w j + (if j ∈ A then 1 else 0) = capDepth (ridgeWord d) j := by
    rw [show capDepth (ridgeWord d) j = _ from ridgeWord_depth hn j]
    by_cases left : j.val < d + 1
    · have off : j ∉ A := fun h => (show d < j.val from (mem_filter.mp (s h)).2.1).not_ge (by omega)
      rw [ite_eq_left left, ite_eq_right off, add_zero]
      apply Nat.sub_eq_zero_of_le ((min_le_left _ _).trans _)
      apply Finset.sup_le; intro k hk
      have kj : k.val < j.val := (mem_filter.mp hk).2
      dsimp only [w]; rw [raised_eq s (by omega), raised_eq s (by omega)]
      simp only [ridgeWord, ite_eq_left left, ite_eq_left (kj.trans left)]; omega
    rw [ite_eq_right left]
    let peak : Fin n := ⟨d, by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have wp : w peak = d + 1 := by
      dsimp only [w]; rw [raised_eq s (by dsimp [peak]; omega)]; simp [ridgeWord, peak]
    have wl : w last = d + 1 := by
      dsimp only [w]; rw [raised_eq s (by dsimp [last]; omega)]
      simp only [ridgeWord, last, ite_eq_right (by omega : ¬n - 1 < d + 1)]; omega
    by_cases e : j = last
    · rw [e]
      have off : last ∉ A := by
        intro h; have := (mem_filter.mp (s h)).2.2; dsimp [last] at this; omega
      have az : afterCap w last ≤ 0 := Finset.sup_le fun k he => by
        have h : n - 1 < k.val := (mem_filter.mp he).2; have := k.isLt; omega
      have dz : capDepth w last = 0 := Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (by omega))
      rw [dz, ite_eq_right off]; dsimp [last]; omega
    have jl : j < last := lt_of_le_of_ne (show j.val ≤ n - 1 by have := j.isLt; omega) e
    have pj : peak < j := show d < j.val by omega
    have bef : beforeCap w j = d + 1 := le_antisymm (Finset.sup_le fun k _ => raised_le hd s k)
      (wp ▸ Finset.le_sup (mem_filter.mpr ⟨mem_univ peak, pj⟩))
    have aft : afterCap w j = d + 1 := le_antisymm (Finset.sup_le fun k _ => raised_le hd s k)
      (wl ▸ Finset.le_sup (mem_filter.mpr ⟨mem_univ last, jl⟩))
    simp only [capDepth, bef, aft, min_self, w, raised, ridgeWord, ite_eq_right left]
    split <;> rename_i h
    · have := (mem_filter.mp (s h)).2.2; omega
    · omega
  change (∑ j : Fin n, capDepth w j) + A.card = ∑ j : Fin n, capDepth (ridgeWord d) j
  calc
    _ = (∑ j : Fin n, capDepth w j) + ∑ j : Fin n, (if j ∈ A then 1 else 0) := by simp
    _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => depth j

private def bumps (n d : ℕ) : Finset (Fin n → ℕ) := (floorSet n d).image (fun j => raised d {j})

private lemma card_bumps (n d : ℕ) : (bumps n d).card = n - 2 * d - 1 := by
  have injective : Function.Injective (fun j : Fin n => raised d {j}) := by
    intro i j eqn; by_contra ne
    have h := congrFun eqn i; simp [raised, ne] at h
  rw [bumps, card_image_of_injective _ injective]
  have sz : (floorSet n d).card = (Ico (d + 1) (n - d)).card := by
    refine Finset.card_bij' (fun j _ => j.val)
      (fun k hk => ⟨k, by have := (mem_Ico.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; simpa [floorSet, Nat.succ_le_iff] using hj
    · intro k hk; simpa [floorSet, Nat.succ_le_iff] using hk
    · intro j _; rfl
    · intro k _; rfl
  rw [sz, Nat.card_Ico]; omega

private lemma peak_value {n d : ℕ} (hn : 2 * (d + 1) ≤ n) {A : Finset (Fin n)}
    (s : A ⊆ floorSet n d) : ∃ j, raised d A j = d + 1 := by
  let j : Fin n := ⟨d, by omega⟩
  exact ⟨j, by rw [raised_eq s (by dsimp [j]; omega)]; simp [ridgeWord, j]⟩

private lemma peak_unique {n d e : ℕ} {A B : Finset (Fin n)} (hd : 0 < d) (he : 0 < e)
    (nd : 2 * (d + 1) ≤ n) (ne : 2 * (e + 1) ≤ n) (sa : A ⊆ floorSet n d) (sb : B ⊆ floorSet n e)
    (eqn : raised d A = raised e B) : d = e := by
  obtain ⟨j, hj⟩ := peak_value nd sa; obtain ⟨k, hk⟩ := peak_value ne sb
  have h := raised_le hd sa k; rw [eqn, hk] at h
  have h' := raised_le he sb j; rw [← eqn, hj] at h'; omega

-- Twice the capacity of the unperturbed ridge of depth d.
private def score (n d : ℕ) : ℤ := 2 * (n : ℤ) * d - 3 * (d : ℤ) ^ 2 - 3 * d

private lemma ridge_score {n d : ℕ} (hn : 2 * (d + 1) ≤ n) :
    2 * (wordCapacity (ridgeWord (n := n) d) : ℤ) = score n d := by
  have eqn := ridgeWord_capacity hn
  zify at eqn; unfold score; linarith

private def neighbor (n : ℕ) := if n % 3 = 2 then n / 3 + 1 else n / 3 - 1

private lemma neighbor_score (n : ℕ) (hn : 7 ≤ n) :
    score n (n / 3) - score n (neighbor n) = if n % 3 = 0 then 0 else 2 := by
  let e := n / 3
  have E : n = 3 * e + n % 3 := by dsimp [e]; omega
  have pos : 1 ≤ e := by dsimp [e]; omega
  change score n e - score n (if n % 3 = 2 then e + 1 else e - 1) = _
  have r : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases r with r | r | r <;> simp only [r, ↓reduceIte, score] <;>
    push_cast [Nat.cast_sub pos] <;> rw [r] at E <;> zify at E <;> nlinarith [E]

private lemma possible_depth {n d : ℕ}
    (h : score n (n / 3) - score n d ≤ 2) : d = n / 3 ∨ d = neighbor n := by
  let x : ℤ := (d : ℤ) - (n / 3 : ℕ)
  let r : ℤ := (n % 3 : ℕ)
  have E : n = 3 * (n / 3) + n % 3 := by omega
  have eqn : score n (n / 3) - score n d = x * (3 * x + 3 - 2 * r) := by
    have hE : (n : ℤ) = 3 * (n / 3 : ℕ) + r := by dsimp only [r]; exact_mod_cast E
    unfold score; rw [hE]; dsimp [x]; ring
  rw [eqn] at h
  have rlo : 0 ≤ r := by dsimp [r]; omega
  have rhi : r ≤ 2 := by dsimp [r]; omega
  have lo : -1 ≤ x := by
    by_contra! bad
    have := mul_nonneg_of_nonpos_of_nonpos (show x + 2 ≤ 0 by omega)
      (show 3 * x + 3 - 2 * r ≤ 0 by omega)
    nlinarith
  have hi : x ≤ 1 := by
    by_contra! bad
    have := mul_nonneg (show 0 ≤ x - 2 by omega) (show 0 ≤ 3 * x + 3 - 2 * r by omega)
    nlinarith
  rcases (by omega : x = 0 ∨ x = -1 ∨ x = 1) with eq | eq | eq
  · left; dsimp [x] at eq; omega
  · right; rw [eq] at h; have lt : r < 2 := by linarith
    dsimp [r] at lt; rw [neighbor, ite_eq_right (by omega)]; dsimp [x] at eq; omega
  · right; rw [eq] at h; have e : r = 2 := by linarith
    dsimp only [r] at e; rw [neighbor, ite_eq_left (by omega)]; dsimp [x] at eq; omega

private lemma bump_of_frame {n d : ℕ} {w : Fin n → ℕ} (hw : w ∈ catalanWords n)
    (hd : 2 ≤ d) (nd : 2 * (d + 1) ≤ n) (f : RidgeFrame w d 1)
    (cap : wordCapacity w + 1 = wordCapacity (ridgeWord (n := n) d)) : w ∈ bumps n d := by
  obtain ⟨A, s, rfl⟩ := frame_shape hw hd f
  have h := raised_capacity (by omega : 0 < d) nd s
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
  exact mem_image.mpr ⟨j, s (mem_singleton_self _), rfl⟩

private lemma from_bumps {n d : ℕ} (hd : 0 < d) (nd : 2 * (d + 1) ≤ n) {w : Fin n → ℕ}
    (hw : w ∈ bumps n d) : w ∈ catalanWords n ∧
      wordCapacity w + 1 = wordCapacity (ridgeWord (n := n) d) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
  have s := singleton_subset_iff.mpr hj
  exact ⟨raised_mem s, by simpa using raised_capacity hd nd s⟩

private lemma main_count {n : ℕ} (hn : 7 ≤ n) :
    (capacityDist (catalanWords n)).coeff ((capacityDist (catalanWords n)).natDegree - 1) =
      if n % 3 = 0 then 2 * (n / 3 : ℕ) else if n % 3 = 1 then (n / 3 : ℕ) + 1
      else (n / 3 : ℕ) + 2 := by
  classical
  let e := n / 3
  let b := neighbor n
  have he : 2 ≤ e := by dsimp [e]; omega
  have hb : 0 < b := by dsimp [b, neighbor]; split <;> omega
  have nd : 2 * (e + 1) ≤ n := by dsimp [e]; omega
  have nb : 2 * (b + 1) ≤ n := by dsimp [b, neighbor]; split <;> omega
  have diff : e ≠ b := by dsimp [b, e, neighbor]; split <;> omega
  let v := wordCapacity (ridgeWord (n := n) e)
  have ve : 2 * (v : ℤ) = score n e := ridge_score nd
  have vb := ridge_score nb
  have gap : score n e - score n b = if n % 3 = 0 then 0 else 2 := neighbor_score n hn
  have vpos : 0 < v := by
    have eqn := ridgeWord_capacity nd
    change 2 * v + 3 * e ^ 2 + 3 * e = _ at eqn
    nlinarith [Nat.mul_le_mul_right e nd, he]
  have deg : (capacityDist (catalanWords n)).natDegree = v :=
    capacity_dist_degree_at_peak nd (by dsimp [e]; omega) (by dsimp [e]; omega)
      (ridgeWord_capacity nd)
  let extra := if n % 3 = 0 then bumps n b else {ridgeWord (n := n) b}
  have sets : (catalanWords n).filter (fun w => v - 1 = wordCapacity w) = bumps n e ∪ extra := by
    ext w; rw [mem_filter, mem_union]; constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨d, budget, make⟩ := depth_budget_frame w hw
      have lower : 2 * (wordCapacity w : ℤ) ≤ score n d := by zify at budget; unfold score; linarith
      have top : score n e - score n d ≤ 2 := by omega
      have frame (loss : ℕ) (hl : loss < d) (h : score n d ≤ 2 * ((wordCapacity w : ℤ) + loss)) :
          Nonempty (RidgeFrame w d loss) := by
        apply make loss hl; unfold score at h; zify; linarith
      rcases possible_depth top with eq | eq
      · change d = e at eq; subst d; left
        apply bump_of_frame hw he nd (frame 1 (by omega) (by omega)).some; omega
      · change d = b at eq; subst d; right; dsimp only [extra]; split <;> rename_i rem
        · have b₂ : 2 ≤ b := by dsimp [b, neighbor]; rw [rem]; simp; omega
          rw [ite_eq_left rem] at gap
          apply bump_of_frame hw b₂ nb (frame 1 (by omega) (by omega)).some; omega
        · rw [ite_eq_right rem] at gap
          obtain ⟨f⟩ := frame 0 hb (by omega)
          apply mem_singleton.mpr
          apply ridgeWord_of_depth_deficits w hw f.pivot hb f.left f.right f.left_lt f.right_gt
            f.left_val f.right_val f.left_pre f.right_pre
          intro j hl hr; have := f.deficit j hl hr; have := f.depth_le j; omega
    · rintro (h | h)
      · obtain ⟨hw, hcap⟩ := from_bumps (by omega : 0 < e) nd h
        exact ⟨hw, by change wordCapacity w + 1 = v at hcap; omega⟩
      · dsimp only [extra] at h; split at h <;> rename_i rem
        · rw [ite_eq_left rem] at gap
          obtain ⟨hw, hc⟩ := from_bumps hb nb h; exact ⟨hw, by omega⟩
        · rw [ite_eq_right rem] at gap
          obtain rfl := mem_singleton.mp h; exact ⟨ridgeWord_mem _, by omega⟩
  have disj : Disjoint (bumps n e) extra := by
    apply disjoint_left.mpr; intro w hw h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    dsimp only [extra] at h; split at h
    · obtain ⟨j, hj, eq⟩ := mem_image.mp h
      exact diff (peak_unique (by omega) hb nd nb (singleton_subset_iff.mpr hi)
        (singleton_subset_iff.mpr hj) eq.symm)
    · have eq := mem_singleton.mp h
      exact diff (peak_unique (by omega) hb nd nb (singleton_subset_iff.mpr hi)
        (empty_subset _) (eq.trans (by funext j; simp [raised])))
  rw [deg, capacityDist_coeff_eq_card, sets, card_union_of_disjoint disj, card_bumps]
  dsimp only [extra]; split <;> rename_i rem
  · rw [card_bumps]; dsimp [b, neighbor, e]; rw [rem]; simp; omega
  · rw [card_singleton]; dsimp [e]; split <;> omega

-- For the three exceptional lengths, enumerate only height profiles with wᵢ ≤ i + 1.
private def bounded (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun i : Fin n => Icc 1 (i.val + 1))).filter
    fun w => ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1

private lemma bounded_eq (n : ℕ) : catalanWords n = bounded n := by
  ext w
  rw [mem_catalanWords_iff, bounded, mem_filter]
  simp only [Fintype.mem_piFinset, mem_Icc]
  constructor
  · rintro ⟨pos, zero, step⟩
    refine ⟨fun i => ⟨pos i, ?_⟩, step⟩
    let z : Fin n := ⟨0, by have := i.isLt; omega⟩
    have h := grow_between ((mem_catalanWords_iff w).mpr ⟨pos, zero, step⟩)
      (show z ≤ i from Nat.zero_le i.val)
    have := zero z rfl; dsimp only [z] at h this; omega
  · rintro ⟨bound, step⟩
    exact ⟨fun i => (bound i).1, fun i hi => by have := bound i; omega, step⟩

end CapacityValley

open CapacityValley in
/-- **Subleading coefficient of the capacity distribution of Catalan words.** For every $n \ge 4$,
let $\mathcal{A}_n$ be the set of Catalan words of length $n$, let $\alpha$ be the degree of its
capacity distribution $\sum_{w \in \mathcal{A}_n} q^{\operatorname{cap}(w)}$, and let $d_n$ be the
coefficient of $q^{\alpha - 1}$ in it. Then $d_4 = 13$, $d_5 = 7$, $d_6 = 8$, and for $n \ge 7$,
$d_n = 2m$ if $n = 3m$, $d_n = m + 1$ if $n = 3m + 1$ and $d_n = m + 2$ if $n = 3m + 2$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Corollary 4 (`integers-2025-A5-cor-4`). -/
public theorem catalanWords_capacity_subleading_coeff (n : ℕ) (hn : 4 ≤ n) :
    (capacityDist (catalanWords n)).coeff ((capacityDist (catalanWords n)).natDegree - 1) =
      if n = 4 then 13 else if n = 5 then 7 else if n = 6 then 8
      else if n % 3 = 0 then 2 * (n / 3 : ℕ) else if n % 3 = 1 then (n / 3 : ℕ) + 1
      else (n / 3 : ℕ) + 2 := by
  rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n) with rfl | rfl | rfl | large
  · rw [(catalanWords_capacity_natDegree 1).2.1, capacityDist_coeff_eq_card, bounded_eq]
    decide +kernel
  · rw [(catalanWords_capacity_natDegree 1).2.2, capacityDist_coeff_eq_card, bounded_eq]
    decide +kernel
  · rw [(catalanWords_capacity_natDegree 2).1, capacityDist_coeff_eq_card, bounded_eq]
    decide +kernel
  · simpa only [ite_eq_right (by omega : n ≠ 4), ite_eq_right (by omega : n ≠ 5),
      ite_eq_right (by omega : n ≠ 6)] using main_count large

end MetaMathlibExt
