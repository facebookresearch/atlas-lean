/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to SHIFT BRIBERY for Borda

The reduction in
`MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda.satDec_polyManyOneRed_shiftBriberyBorda`
uses exact covers of the vertex and edge-color requirements of a 3-coloring instance.
Each set gives a ballot and its reverse. Two fixed ballots give every requirement candidate
the same score advantage, and the budget charges for the full set whenever a shift is bought.

E. Elkind, P. Faliszewski and A. Slinko, "Swap bribery", Algorithmic Game Theory (SAGT 2009),
Lecture Notes in Computer Science 5814, Springer (2009), 299-310, Theorem 7.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

open MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators
  (IsVote bordaScore bordaVector)
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda (score points)

private def requirements (s : ℕ) := List.range' 1 s

private theorem mem_requirements {s d : ℕ} : d ∈ requirements s ↔ 0 < d ∧ d ≤ s := by
  simp only [requirements, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨d - 1, by omega, by omega⟩

private def rest (s : ℕ) (row : List ℕ) := (requirements s).filter fun d => d ∉ row

private def ballot (s : ℕ) (row : List ℕ) := row ++ 0 :: rest s row

private def fixed (s : ℕ) (v : List ℕ) : List ℕ × List ℕ :=
  (v, List.replicate (v.idxOf 0) (s + 1))

private def selectable (s : ℕ) (row : List ℕ) : List ℕ × List ℕ :=
  (ballot s row, List.replicate row.length row.length)

private def voters (s : ℕ) (rows : List (List ℕ)) : List (List ℕ × List ℕ) :=
  fixed s (requirements s ++ [0]) :: fixed s ((requirements s).reverse ++ [0]) ::
    rows.flatMap fun row => [selectable s row, fixed s (ballot s row).reverse]

private def election (s : ℕ) (rows : List (List ℕ)) : ShiftBriberyBordaInstance :=
  (s + 1, 0, voters s rows, s)

private theorem ballot_perm {s : ℕ} {row : List ℕ}
    (hn : row.Nodup) (hr : row ⊆ requirements s) :
    IsVote (s + 1) (ballot s row) := by
  have huv : (requirements s).Nodup := List.nodup_range'
  have hp : (row ++ rest s row).Perm (requirements s) := by
    refine List.perm_of_nodup_nodup_toFinset_eq ?_ huv ?_
    · rw [List.nodup_append']
      exact ⟨hn, huv.filter _, fun d hd hd' => (of_decide_eq_true (List.mem_filter.mp hd').2) hd⟩
    · ext d
      simp only [List.mem_toFinset, List.mem_append, rest, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.elim (hr ·) And.left, fun h => or_iff_not_imp_left.mpr (fun hd => ⟨h, hd⟩)⟩
  change (row ++ 0 :: rest s row).Perm (List.range (s + 1))
  rw [List.range_eq_range', List.range'_succ]
  change (row ++ 0 :: rest s row).Perm (0 :: requirements s)
  exact (List.perm_middle).trans (hp.cons 0)

private theorem insert_idx {a : List ℕ} (hz : 0 ∉ a) (b : List ℕ) :
    (a ++ 0 :: b).idxOf 0 = a.length := by
  rw [List.idxOf_append_of_notMem hz, List.idxOf_cons_self, Nat.add_zero]

private theorem shift_insert {a b : List ℕ} (ha : 0 ∉ a) (k : ℕ) :
    shift (a ++ 0 :: b) 0 k =
      a.take (a.length - k) ++ 0 :: (a.drop (a.length - k) ++ b) := by
  rw [shift, insert_idx ha, List.erase_append_right _ ha, List.erase_cons_head,
    List.take_append_of_le_length (Nat.sub_le ..), List.drop_append_of_le_length (Nat.sub_le ..)]

private theorem shift_zero (v : List ℕ) (hn : v.Nodup) (h : 0 ∈ v) : shift v 0 0 = v := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  have ha : 0 ∉ a := fun h => List.disjoint_of_nodup_append hn h (by simp)
  simp [shift_insert ha]

private def tally (s : ℕ) (vs : List (List ℕ)) (d : ℕ) :=
  (vs.map fun v => s - v.idxOf d).sum

private theorem borda_eq_tally (s : ℕ) (vs : List (List ℕ)) (d : ℕ) :
    bordaScore (s + 1) vs d = tally s vs d := by
  have one (v : List ℕ) : points (bordaVector (s + 1)) v d = s - v.idxOf d := by
    unfold points bordaVector
    by_cases h : v.idxOf d < s + 1
    · have hi : v.idxOf d < (List.range (s + 1)).reverse.length := by
        simpa only [List.length_reverse, List.length_range] using h
      rw [List.getD_eq_getElem _ _ hi, List.getElem_reverse, List.getElem_range]
      simp
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt h)]
      omega
  simp [bordaScore, score, tally, one, Function.comp_def]

private theorem idx_reverse_add {v : List ℕ} {d : ℕ} (hn : v.Nodup) (hd : d ∈ v) :
    v.idxOf d + v.reverse.idxOf d + 1 = v.length := by
  have hi := List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hd)
  have hj := List.getElem_idxOf hi
  rw [List.getElem_reverse] at hj
  have hk := hn.idxOf_getElem (v.length - 1 - v.reverse.idxOf d) (by
    simp only [List.length_reverse] at hi
    omega)
  rw [hj] at hk
  simp only [List.length_reverse] at hi hk
  omega

private theorem points_reverse {s d : ℕ} {v : List ℕ} (hv : IsVote (s + 1) v)
    (hd : d < s + 1) : (s - v.idxOf d) + (s - v.reverse.idxOf d) = s := by
  have hlen : v.length = s + 1 := hv.length_eq.trans List.length_range
  have hj := idx_reverse_add (hv.nodup_iff.mpr List.nodup_range)
    (hv.mem_iff.mpr (List.mem_range.mpr hd))
  omega

private theorem points_shift {a b : List ℕ} {s k : ℕ}
    (hn : (a ++ 0 :: b).Nodup) (hl : (a ++ 0 :: b).length = s + 1)
    (hk : k ≤ a.length) :
    let v := a ++ 0 :: b
    let w := shift v 0 k
    (s - w.idxOf 0 = s - v.idxOf 0 + k) ∧
      ∀ d ≠ 0, d ∈ v →
        s - w.idxOf d + (if d ∈ a.drop (a.length - k) then 1 else 0) = s - v.idxOf d := by
  let p := a.take (a.length - k)
  let t := a.drop (a.length - k)
  have e : p ++ t = a := List.take_append_drop _ _
  have hp : p.length = a.length - k := by simp [p]
  have hza : 0 ∉ a := by
    exact fun h => List.disjoint_of_nodup_append hn h (by simp)
  have hzp : 0 ∉ p := fun h => hza (List.mem_of_mem_take h)
  have hes : shift (a ++ 0 :: b) 0 k = p ++ 0 :: (t ++ b) := shift_insert hza k
  simp only
  rw [hes, insert_idx hzp, insert_idx hza]
  refine ⟨by simp at hl; omega, fun d hd hm => ?_⟩
  have hn' : (p ++ t ++ 0 :: b).Nodup := by rw [e]; exact hn
  have hiv := List.idxOf_lt_length_of_mem hm
  have ha' : a ++ 0 :: b = p ++ (t ++ 0 :: b) := by rw [← e, List.append_assoc]
  rw [ha']
  by_cases hdp : d ∈ p
  · have hdt : d ∉ t := by
      intro ht
      apply List.disjoint_of_nodup_append (l₁ := p) (l₂ := t ++ 0 :: b)
        (by simpa only [← List.append_assoc] using hn') hdp
      exact List.mem_append_left _ ht
    have hdrop : d ∉ a.drop (a.length - k) := hdt
    simp only [List.idxOf_append_of_mem hdp, hdrop, ite_false, Nat.add_zero]
  · simp only [List.idxOf_append_of_notMem hdp, List.idxOf_cons_ne _ hd.symm]
    by_cases hdt : d ∈ t
    · have hi : t.idxOf d < t.length := List.idxOf_lt_length_of_mem hdt
      have hs : p.length + t.length ≤ s := by
        have h := congrArg List.length e
        simp at h hl
        omega
      rw [List.idxOf_append_of_mem hdt, List.idxOf_append_of_mem hdt]
      have hdrop : d ∈ a.drop (a.length - k) := hdt
      simp only [hdrop, ite_true]
      omega
    · rw [List.idxOf_append_of_notMem hdt, List.idxOf_append_of_notMem hdt,
        List.idxOf_cons_ne _ hd.symm]
      have hdrop : d ∉ a.drop (a.length - k) := hdt
      simp [hdrop, Nat.add_assoc, Nat.add_left_comm]

private def family (s : ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ row ∈ rows, row.Nodup ∧ row ⊆ requirements s

private def pairs (s : ℕ) (rows : List (List ℕ)) : List (List ℕ × List ℕ) :=
  rows.flatMap fun row => [selectable s row, fixed s (ballot s row).reverse]

private def CanShift (w : List ℕ × List ℕ) (r : List ℕ × ℕ) : Prop :=
  ∃ k ≤ w.1.idxOf 0, shift w.1 0 k = r.1 ∧ price w.2 k = r.2

private def cost (rs : List (List ℕ × ℕ)) := (rs.map Prod.snd).sum

private def total (s : ℕ) (rs : List (List ℕ × ℕ)) (d : ℕ) := tally s (rs.map Prod.fst) d

private theorem total_cons (s : ℕ) (r : List ℕ × ℕ) (rs : List (List ℕ × ℕ)) (d : ℕ) :
    total s (r :: rs) d = (s - r.1.idxOf d) + total s rs d := by
  rfl

private theorem feasible_results (s : ℕ) (rows : List (List ℕ)) :
    ShiftBriberyBordaFeasible (election s rows) ↔
      ∃ rs, List.Forall₂ CanShift (voters s rows) rs ∧ cost rs ≤ s ∧
        ∀ d < s + 1, total s rs d ≤ total s rs 0 := by
  let ws := voters s rows
  change (∃ k : Fin ws.length → ℕ, (∀ i, k i ≤ (ws.get i).1.idxOf 0) ∧
    (∑ i, price (ws.get i).2 (k i)) ≤ s ∧
    ∀ d < s + 1,
      bordaScore (s + 1) (List.ofFn fun i => shift (ws.get i).1 0 (k i)) d ≤
      bordaScore (s + 1) (List.ofFn fun i => shift (ws.get i).1 0 (k i)) 0) ↔ _
  simp only [borda_eq_tally]
  constructor
  · rintro ⟨k, hk, hp, hw⟩
    let rs := List.ofFn fun i => (shift (ws.get i).1 0 (k i), price (ws.get i).2 (k i))
    refine ⟨rs, ?_, ?_, ?_⟩
    · change List.Forall₂ CanShift ws rs
      apply List.forall₂_of_length_eq_of_get (by simp [rs])
      intro j hj hjr
      exact ⟨k ⟨j, hj⟩, hk _, by simp [rs], by simp [rs]⟩
    · simpa [cost, rs, List.map_ofFn, List.sum_ofFn, Function.comp_def] using hp
    · simpa [total, rs, List.map_ofFn, Function.comp_def] using hw
  · rintro ⟨rs, hr, hc, hw⟩
    have hh (i : Fin ws.length) : CanShift (ws.get i) (rs.get (i.cast hr.length_eq)) :=
      hr.get i.isLt (i.cast hr.length_eq).isLt
    classical
    choose k hk hshift hprice using hh
    have he : (List.ofFn fun i => rs.get (i.cast hr.length_eq)) = rs := by
      apply List.ext_get
      · simpa using hr.length_eq
      · simp
    refine ⟨k, hk, ?_, ?_⟩
    · have eq := congrArg (List.map Prod.snd) he
      rw [List.map_ofFn] at eq
      rw [← List.sum_ofFn]
      simp_rw [hprice]
      exact eq ▸ hc
    · have eq := congrArg (List.map Prod.fst) he
      rw [List.map_ofFn] at eq
      change (List.ofFn fun i : Fin ws.length => (rs.get (i.cast hr.length_eq)).1) =
        rs.map Prod.fst at eq
      simp_rw [hshift, eq]
      exact hw

private theorem rep_price (j c k : ℕ) (hk : k ≤ j) :
    price (List.replicate j c) k = if k = 0 then 0 else c := by
  cases k with
  | zero => rfl
  | succ k =>
    change (List.replicate j c).getD k 0 = c
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

private theorem fixed_unchanged {s : ℕ} {v : List ℕ} {r : List ℕ × ℕ}
    (hv : IsVote (s + 1) v) (hr : CanShift (fixed s v) r) (hc : r.2 ≤ s) :
    r = (v, 0) := by
  obtain ⟨k, hk, hshift, hprice⟩ := hr
  change price (List.replicate (v.idxOf 0) (s + 1)) k = r.2 at hprice
  change k ≤ v.idxOf 0 at hk
  rw [rep_price _ _ _ hk] at hprice
  have hz : k = 0 := by split at hprice <;> omega
  subst k
  have hs := shift_zero v (hv.nodup_iff.mpr List.nodup_range)
    (hv.mem_iff.mpr (List.mem_range.mpr (by omega)))
  exact Prod.ext (hshift.symm.trans hs) (by simpa using hprice.symm)

private theorem fixed_canShift (s : ℕ) {v : List ℕ} (hv : IsVote (s + 1) v) :
    CanShift (fixed s v) (v, 0) :=
  ⟨0, Nat.zero_le _, shift_zero v (hv.nodup_iff.mpr List.nodup_range)
    (hv.mem_iff.mpr (List.mem_range.mpr (by omega))), rfl⟩

private theorem index_ballot {s : ℕ} {row : List ℕ} (h : row ⊆ requirements s) :
    (ballot s row).idxOf 0 = row.length :=
  insert_idx (fun h0 => by have := mem_requirements.mp (h h0); omega) _

private theorem pair_points {s : ℕ} {row : List ℕ}
    (hn : row.Nodup) (hr : row ⊆ requirements s) {k : ℕ} (hk : k ≤ row.length) :
    let v := ballot s row
    let w := shift v 0 k
    ((s - w.idxOf 0) + (s - v.reverse.idxOf 0) = s + k) ∧
      ∀ d ∈ requirements s,
        (s - w.idxOf d) + (s - v.reverse.idxOf d) +
          (if d ∈ row.drop (row.length - k) then 1 else 0) = s := by
  let v := ballot s row
  have hv := ballot_perm hn hr
  have hl : v.length = s + 1 := hv.length_eq.trans List.length_range
  have hpts := points_shift (hv.nodup_iff.mpr List.nodup_range) hl hk
  have h0 : (s - v.idxOf 0) + (s - v.reverse.idxOf 0) = s :=
    points_reverse hv (d := 0) (by omega)
  have h0' : s - (shift v 0 k).idxOf 0 = s - v.idxOf 0 + k := hpts.1
  refine ⟨?_, fun d hd => ?_⟩
  · change (s - (shift v 0 k).idxOf 0) + (s - v.reverse.idxOf 0) = s + k
    rw [h0', Nat.add_right_comm, h0]
  · obtain ⟨hd0, hds⟩ := mem_requirements.mp hd
    have hmem : d ∈ v := hv.mem_iff.mpr (List.mem_range.mpr (by omega))
    have h₁ : s - (shift v 0 k).idxOf d +
        (if d ∈ row.drop (row.length - k) then 1 else 0) = s - v.idxOf d :=
      hpts.2 d (by omega) hmem
    change (s - (shift v 0 k).idxOf d) + (s - v.reverse.idxOf d) + _ = _
    rw [Nat.add_right_comm, h₁]
    exact points_reverse hv (by omega)

private theorem extract_rows {s : ℕ} {rows : List (List ℕ)} (hf : family s rows)
    {rs : List (List ℕ × ℕ)} (hs : List.Forall₂ CanShift (pairs s rows) rs)
    (hc : cost rs ≤ s) :
    ∃ picked : List (List ℕ), picked.Sublist rows ∧ picked.flatten.length = cost rs ∧
      total s rs 0 ≤ rows.length * s + cost rs ∧
      ∀ d ∈ requirements s, d ∉ picked.flatten → total s rs d = rows.length * s := by
  induction rows generalizing rs with
  | nil =>
    have : rs = [] := List.forall₂_nil_left_iff.mp hs
    subst rs
    exact ⟨[], .slnil, rfl, by simp [total, tally, cost], by simp [total, tally]⟩
  | cons row rows ih =>
    change List.Forall₂ CanShift
      (selectable s row :: fixed s (ballot s row).reverse :: pairs s rows) rs at hs
    obtain ⟨r, qs, hsel, htail, rfl⟩ := List.forall₂_cons_left_iff.mp hs
    obtain ⟨q, rs, hfix, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp htail
    obtain ⟨hn, hh⟩ := hf row (by simp)
    have hv := ballot_perm hn hh
    simp only [cost, List.map_cons, List.sum_cons] at hc
    have eq := fixed_unchanged ((List.reverse_perm _).trans hv) hfix (by omega)
    subst q
    obtain ⟨k, hk, hshift, hprice⟩ := hsel
    change k ≤ (ballot s row).idxOf 0 at hk
    rw [index_ballot hh] at hk
    change price (List.replicate row.length row.length) k = r.2 at hprice
    rw [rep_price _ _ _ hk] at hprice
    obtain ⟨ts, hts, hlen, hp, hd⟩ := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
      hrest (by unfold cost; omega)
    let picked := if k = 0 then ts else row :: ts
    have hsub : picked.Sublist (row :: rows) := by
      unfold picked
      split
      · exact hts.cons row
      · exact hts.cons_cons row
    have hl : picked.flatten.length = cost (r :: ((ballot s row).reverse, 0) :: rs) := by
      by_cases hz : k = 0
      · have hzero : r.2 = 0 := by simpa only [hz, ite_true] using hprice.symm
        simpa only [picked, hz, ite_true, cost, List.map_cons, List.sum_cons, hzero,
          Nat.zero_add] using hlen
      · have hp' : r.2 = row.length := by simpa only [hz, ite_false] using hprice.symm
        simp only [picked, hz, ite_false, List.flatten_cons, List.length_append, hlen,
          cost, List.map_cons, List.sum_cons, Nat.zero_add, hp']
    simp only [selectable] at hshift
    have he := pair_points hn hh hk
    dsimp only at he
    refine ⟨picked, hsub, hl, ?_, fun d hdu hnot => ?_⟩
    · have hkr : k ≤ r.2 := by split at hprice <;> omega
      rw [hshift] at he
      simp only [total_cons, List.length_cons, Nat.succ_mul, cost, List.map_cons, List.sum_cons,
        Nat.zero_add]
      unfold cost at hp
      omega
    · have ht : d ∉ ts.flatten := by
        intro hmem
        apply hnot
        by_cases hz : k = 0
        · simpa only [picked, hz, ite_true] using hmem
        · simp only [picked, hz, ite_false, List.flatten_cons, List.mem_append]
          exact Or.inr hmem
      have hm : d ∉ row.drop (row.length - k) := by
        intro hmem
        by_cases hz : k = 0
        · simp only [hz, Nat.sub_zero, List.drop_length, List.not_mem_nil] at hmem
        · apply hnot
          simp only [picked, hz, ite_false, List.flatten_cons, List.mem_append]
          exact Or.inl (List.mem_of_mem_drop hmem)
      have hlocal := he.2 d hdu
      simp only [hshift, hm, ite_false, Nat.add_zero] at hlocal
      simp only [total_cons, List.length_cons, Nat.succ_mul]
      have htail := hd d hdu ht
      omega

private theorem realize_rows {s : ℕ} {rows picked : List (List ℕ)} (hf : family s rows)
    (hsub : picked.Sublist rows) :
    ∃ rs, List.Forall₂ CanShift (pairs s rows) rs ∧ cost rs = picked.flatten.length ∧
      total s rs 0 = rows.length * s + cost rs ∧
      ∀ d ∈ requirements s,
        total s rs d + (if d ∈ picked.flatten then 1 else 0) ≤ rows.length * s := by
  induction hsub with
  | slnil => exact ⟨[], .nil, rfl, by simp [total, tally, cost], by simp [total, tally]⟩
  | @cons picked rows row sub ih =>
    obtain ⟨hn, hh⟩ := hf row (by simp)
    have hv := ballot_perm hn hh
    obtain ⟨rs, hrs, hc, hp, hd⟩ := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
    let v := ballot s row
    have hsel : CanShift (selectable s row) (v, 0) :=
      ⟨0, Nat.zero_le _, shift_zero v (hv.nodup_iff.mpr List.nodup_range)
        (hv.mem_iff.mpr (List.mem_range.mpr (by omega))), rfl⟩
    refine ⟨(v, 0) :: (v.reverse, 0) :: rs,
      .cons hsel (.cons (fixed_canShift s ((List.reverse_perm _).trans hv)) hrs),
      by simpa [cost] using hc, ?_, fun d hdu => ?_⟩
    · have h := points_reverse hv (d := 0) (by omega)
      simp only [total_cons, cost, List.map_cons, List.sum_cons, Nat.zero_add,
        List.length_cons, Nat.succ_mul]
      unfold cost at hp
      change (s - v.idxOf 0) + (s - v.reverse.idxOf 0) = s at h
      omega
    · have h := points_reverse hv (d := d) (by have := mem_requirements.mp hdu; omega)
      change (s - v.idxOf d) + (s - v.reverse.idxOf d) = s at h
      simp only [total_cons, List.length_cons, Nat.succ_mul]
      have ht := hd d hdu
      omega
  | @cons_cons picked rows row sub ih =>
    obtain ⟨hn, hh⟩ := hf row (by simp)
    have hv := ballot_perm hn hh
    obtain ⟨rs, hrs, hc, hp, hd⟩ := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
    let v := ballot s row
    let w := shift v 0 row.length
    have hsel : CanShift (selectable s row) (w, row.length) := by
      have h := index_ballot hh
      refine ⟨row.length, by simpa only [selectable, h] using le_rfl, rfl, ?_⟩
      change price (List.replicate row.length row.length) row.length = row.length
      rw [rep_price _ _ _ le_rfl]
      split <;> omega
    have h := pair_points hn hh (k := row.length) le_rfl
    refine ⟨(w, row.length) :: (v.reverse, 0) :: rs,
      .cons hsel (.cons (fixed_canShift s ((List.reverse_perm _).trans hv)) hrs),
      by simp [cost, ← hc], ?_, fun d hdu => ?_⟩
    · have he : (s - w.idxOf 0) + (s - v.reverse.idxOf 0) = s + row.length := h.1
      simp only [total_cons, cost, List.map_cons, List.sum_cons, Nat.zero_add,
        List.length_cons, Nat.succ_mul]
      unfold cost at hp
      omega
    · have he := h.2 d hdu
      simp only [Nat.sub_self, List.drop_zero] at he
      change (s - w.idxOf d) + (s - v.reverse.idxOf d) + (if d ∈ row then 1 else 0) = s at he
      have ht := hd d hdu
      simp only [total_cons, List.length_cons, Nat.succ_mul, List.flatten_cons, List.mem_append]
      by_cases ha : d ∈ row <;> by_cases hb : d ∈ picked.flatten <;>
        simp only [ha, hb, or_false, true_or, false_or, ite_true, ite_false] at he ht ⊢ <;>
        omega



private theorem calibration_vote (s : ℕ) :
    IsVote (s + 1) (requirements s ++ [0]) := by
  change (requirements s ++ [0]).Perm (List.range (s + 1))
  rw [List.range_eq_range', List.range'_succ]
  exact List.perm_append_comm

private theorem calibration_reverse (s : ℕ) :
    IsVote (s + 1) ((requirements s).reverse ++ [0]) :=
  ((List.reverse_perm _).append_right _).trans (calibration_vote s)

private theorem wellFormed_election {s : ℕ} {rows : List (List ℕ)} (hf : family s rows) :
    WellFormed (election s rows) := by
  have hfix (v : List ℕ) (hv : IsVote (s + 1) v) :
      (fun w : List ℕ × List ℕ =>
        IsVote (s + 1) w.1 ∧ w.2.length = w.1.idxOf 0 ∧ w.2.Pairwise (· ≤ ·)) (fixed s v) :=
    ⟨hv, List.length_replicate, List.pairwise_replicate.mpr (.inr le_rfl)⟩
  refine ⟨Nat.zero_lt_succ _, fun w hw => ?_⟩
  change w ∈ fixed s (requirements s ++ [0]) :: fixed s ((requirements s).reverse ++ [0]) ::
    pairs s rows at hw
  simp only [List.mem_cons, pairs, List.mem_flatMap, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | ⟨row, hrow, rfl | rfl⟩
  · exact hfix _ (calibration_vote s)
  · exact hfix _ (calibration_reverse s)
  · obtain ⟨hn, hr⟩ := hf row hrow
    exact ⟨ballot_perm hn hr, by
      change (List.replicate row.length row.length).length = (ballot s row).idxOf 0
      rw [List.length_replicate, index_ballot hr],
      List.pairwise_replicate.mpr (.inr le_rfl)⟩
  · obtain ⟨hn, hr⟩ := hf row hrow
    exact hfix _ ((List.reverse_perm _).trans (ballot_perm hn hr))

private theorem calibration_total (s : ℕ) (rs : List (List ℕ × ℕ)) :
    let ts := (requirements s ++ [0], 0) :: ((requirements s).reverse ++ [0], 0) :: rs
    total s ts 0 = total s rs 0 ∧
      ∀ d ∈ requirements s, total s ts d = s + 1 + total s rs d := by
  have h0 : 0 ∉ requirements s := fun h => (Nat.lt_irrefl _) (mem_requirements.mp h).1
  have hu : (requirements s).length = s := List.length_range'
  have hrev : 0 ∉ (requirements s).reverse := by simpa
  refine ⟨by simp only [total_cons, insert_idx h0 [], insert_idx hrev [],
    hu, List.length_reverse, Nat.sub_self, Nat.zero_add], fun d hd => ?_⟩
  have he : (requirements s).idxOf d + (requirements s).reverse.idxOf d + 1 = s :=
    (idx_reverse_add (v := requirements s) List.nodup_range' hd).trans hu
  simp only [total_cons, List.idxOf_append_of_mem hd,
    List.idxOf_append_of_mem (List.mem_reverse.mpr hd)]
  omega

private theorem election_iff_cover {s : ℕ} {rows : List (List ℕ)} (hf : family s rows) :
    ShiftBriberyBordaFeasible (election s rows) ↔
      ∃ picked : List (List ℕ), picked.Sublist rows ∧ picked.flatten.Perm (requirements s) := by
  rw [feasible_results]
  constructor
  · rintro ⟨rs, hr, hc, hw⟩
    change List.Forall₂ CanShift
      (fixed s (requirements s ++ [0]) :: fixed s ((requirements s).reverse ++ [0]) ::
        pairs s rows) rs
      at hr
    obtain ⟨r, ts, h₁, htail, rfl⟩ := List.forall₂_cons_left_iff.mp hr
    obtain ⟨t, rs, h₂, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp htail
    simp only [cost, List.map_cons, List.sum_cons] at hc
    have er := fixed_unchanged (calibration_vote s) h₁ (by omega)
    have et := fixed_unchanged (calibration_reverse s) h₂ (by omega)
    subst r t
    simp only [Nat.zero_add] at hc
    change cost rs ≤ s at hc
    obtain ⟨picked, hs, hl, hp, hd⟩ := extract_rows hf hrest hc
    have hcal := calibration_total s rs
    have hcov : requirements s ⊆ picked.flatten := by
      intro d hdu
      by_contra hnot
      have hx := hd d hdu hnot
      have h := hw d (by have := mem_requirements.mp hdu; omega)
      have hbound : s + 1 + rows.length * s ≤ total s rs 0 := by
        calc
          _ = total s ((requirements s ++ [0], 0) :: ((requirements s).reverse ++ [0], 0) :: rs)
              d := by rw [hcal.2 d hdu, hx]
          _ ≤ _ := h
          _ = _ := hcal.1
      omega
    have hsp : (requirements s).Subperm picked.flatten := List.Nodup.subperm List.nodup_range' hcov
    obtain ⟨xs, hperm, hsub⟩ := List.subperm_iff.mp hsp
    have hsize : (requirements s).length = s := List.length_range'
    have hpLen : xs.length = cost rs := hperm.length_eq.trans hl
    have heq := hsub.eq_of_length_le (by omega)
    exact ⟨picked, hs, heq.symm ▸ hperm.symm⟩
  · rintro ⟨picked, hs, hcover⟩
    obtain ⟨rs, hr, hc, hp, hd⟩ := realize_rows hf hs
    have hsize : picked.flatten.length = s := hcover.length_eq.trans List.length_range'
    let ts := (requirements s ++ [0], 0) :: ((requirements s).reverse ++ [0], 0) :: rs
    refine ⟨ts, .cons (fixed_canShift s (calibration_vote s))
      (.cons (fixed_canShift s (calibration_reverse s)) hr), ?_, fun d hds => ?_⟩
    · simpa only [ts, cost, List.map_cons, List.sum_cons, Nat.zero_add] using
        (hc.trans hsize).le
    · by_cases hzero : d = 0
      · subst d
        exact le_rfl
      have hdu : d ∈ requirements s := mem_requirements.mpr (by omega)
      have hmem := hcover.mem_iff.mpr hdu
      have h := hd d hdu
      simp only [hmem, ite_true] at h
      have hcal := calibration_total s rs
      change total s _ d ≤ total s _ 0
      rw [hcal.1, hcal.2 d hdu, hp, hc, hsize]
      omega

/-! ### Exact covers for 3-colorings -/

open Cslib.Complexity.Karp

private abbrev Choice := Bool × ℕ × ℕ

private def choices (n m : ℕ) : List Choice :=
  ((List.range n) ×ˢ [0, 1, 2]).map (false, ·) ++
    ((List.range m) ×ˢ [0, 1, 2]).map (true, ·)

private theorem mem_choices {n m : ℕ} {b : Bool} {u c : ℕ} :
    (b, u, c) ∈ choices n m ↔ u < (if b then m else n) ∧ c < 3 := by
  have h (c : ℕ) : c ∈ ([0, 1, 2] : List ℕ) ↔ c < 3 := by simp; omega
  cases b <;> simp [choices, h]

private theorem choices_nodup (n m : ℕ) : (choices n m).Nodup := by
  have h (k : ℕ) : ((List.range k) ×ˢ ([0, 1, 2] : List ℕ)).Nodup :=
    List.nodup_range.product (by decide)
  rw [choices, List.nodup_append']
  refine ⟨(h n).map (fun _ _ e => congrArg Prod.snd e),
    (h m).map (fun _ _ e => congrArg Prod.snd e), ?_⟩
  intro x hx hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, h⟩ := List.mem_map.mp hy
  exact Bool.noConfusion (congrArg Prod.fst h)

private def edgeId (n j c : ℕ) := n + 3 * j + c + 1

private def incident (es : List (ℕ × ℕ)) (u j : ℕ) : Bool :=
  es[j]?.any fun e => e.1 == u || e.2 == u

private theorem incident_get {es : List (ℕ × ℕ)} {j u : ℕ} (hj : j < es.length) :
    incident es u j ↔ es[j].1 = u ∨ es[j].2 = u := by
  simp [incident, List.getElem?_eq_getElem hj]

private def rowFor (n : ℕ) (es : List (ℕ × ℕ)) (x : Choice) : List ℕ :=
  if x.1 then [edgeId n x.2.1 x.2.2]
  else (x.2.1 + 1) :: ((List.range es.length).filter (incident es x.2.1)).map
    (fun j => edgeId n j x.2.2)

private theorem mem_vertexRow {n u c d : ℕ} {es : List (ℕ × ℕ)} :
    d ∈ rowFor n es (false, u, c) ↔ d = u + 1 ∨
      ∃ j, j < es.length ∧ incident es u j ∧ edgeId n j c = d := by
  simp [rowFor, and_assoc]

private theorem row_properties {n : ℕ} {es : List (ℕ × ℕ)} {x : Choice}
    (hx : x ∈ choices n es.length) :
    (rowFor n es x).Nodup ∧ rowFor n es x ⊆ requirements (n + 3 * es.length) := by
  obtain ⟨b, u, c⟩ := x
  have hb := mem_choices.mp hx
  cases b
  · obtain ⟨hu, hc⟩ := hb
    simp only [Bool.false_eq_true, ite_false] at hu
    refine ⟨?_, fun d hd => mem_requirements.mpr ?_⟩
    · simp only [rowFor, Bool.false_eq_true, ite_false, List.nodup_cons]
      refine ⟨?_, (List.nodup_range.filter _).map (fun i j h => by unfold edgeId at h; omega)⟩
      intro hm
      obtain ⟨j, -, he⟩ := List.mem_map.mp hm
      unfold edgeId at he
      omega
    · rcases mem_vertexRow.mp hd with rfl | ⟨j, hj, -, rfl⟩
      · omega
      · unfold edgeId
        omega
  · obtain ⟨hu, hc⟩ := hb
    simp only [ite_true] at hu
    refine ⟨by simp [rowFor], fun d hd => ?_⟩
    have he : d = edgeId n u c := by simpa [rowFor] using hd
    exact mem_requirements.mpr (by unfold edgeId at he; omega)

private def graphRows (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (choices n es.length).map (rowFor n es)

private theorem graph_family (n : ℕ) (es : List (ℕ × ℕ)) :
    family (n + 3 * es.length) (graphRows n es) := by
  intro row hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact row_properties hx

private theorem cover_coloring {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {ks : List Choice} (hsub : ks.Sublist (choices n es.length))
    (hcover : (ks.flatMap (rowFor n es)).Perm (requirements (n + 3 * es.length))) :
    ∃ f, ColProper f es := by
  have disj := (List.nodup_flatMap.mp (hcover.nodup_iff.mpr List.nodup_range')).2
  have unique {x y : Choice} {d : ℕ} (hx : x ∈ ks) (hy : y ∈ ks)
      (hdx : d ∈ rowFor n es x) (hdy : d ∈ rowFor n es y) : x = y := by
    by_contra hn
    let rowDisjointSymm :
        Std.Symm (fun x y : Choice => List.Disjoint (rowFor n es x) (rowFor n es y)) :=
      ⟨fun _ _ h => h.symm⟩
    have hdj := @List.Pairwise.set_pairwise _ _ _ disj rowDisjointSymm
    exact (hdj hx hy hn) hdx hdy
  have hv (u : ℕ) (hu : u < n) : ∃ c : Fin 3, (false, u, c.val) ∈ ks := by
    have hm : u + 1 ∈ ks.flatMap (rowFor n es) :=
      hcover.mem_iff.mpr (mem_requirements.mpr (by omega))
    obtain ⟨⟨b, v, c⟩, hmem, hd⟩ := List.mem_flatMap.mp hm
    have hk := mem_choices.mp (hsub.subset hmem)
    cases b
    · rcases mem_vertexRow.mp hd with he | ⟨j, -, -, he⟩
      · have eq : u = v := by omega
        subst v
        exact ⟨⟨c, hk.2⟩, hmem⟩
      · unfold edgeId at he
        omega
    · simp only [rowFor, ite_true, List.mem_singleton] at hd
      unfold edgeId at hd
      omega
  classical
  let f (u : ℕ) : Fin 3 := if hu : u < n then (hv u hu).choose else 0
  have hf (u : ℕ) (hu : u < n) : (false, u, (f u).val) ∈ ks := by
    simpa only [f, dite_eq_left hu] using (hv u hu).choose_spec
  refine ⟨f, fun e he hsame => ?_⟩
  obtain ⟨hu, hv, hne⟩ := hb e he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  let d := edgeId n j (f es[j].1).val
  have h₁ : d ∈ rowFor n es (false, es[j].1, (f es[j].1).val) :=
    mem_vertexRow.mpr (.inr ⟨j, hj, (incident_get hj).mpr (.inl rfl), rfl⟩)
  have h₂ : d ∈ rowFor n es (false, es[j].2, (f es[j].2).val) :=
    mem_vertexRow.mpr (.inr ⟨j, hj, (incident_get hj).mpr (.inr rfl), by rw [← hsame]⟩)
  exact hne (congrArg (fun x : Choice => x.2.1) (unique (hf _ hu) (hf _ hv) h₁ h₂))

private def compatible (es : List (ℕ × ℕ)) (f : ℕ → Fin 3) (x : Choice) : Bool :=
  if x.1 then
    es[x.2.1]?.any fun e => decide ((f e.1).val ≠ x.2.2 ∧ (f e.2).val ≠ x.2.2)
  else decide ((f x.2.1).val = x.2.2)

private theorem selected_vertex {n u c : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → Fin 3} :
    (false, u, c) ∈ (choices n es.length).filter (compatible es f) ↔
      u < n ∧ (f u).val = c := by
  simp only [List.mem_filter, mem_choices, compatible, Bool.false_eq_true, ite_false,
    decide_eq_true_eq]
  have := (f u).isLt
  omega

private theorem selected_edge {n j c : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → Fin 3}
    (hj : j < es.length) :
    (true, j, c) ∈ (choices n es.length).filter (compatible es f) ↔
      c < 3 ∧ (f es[j].1).val ≠ c ∧ (f es[j].2).val ≠ c := by
  simp [mem_choices, compatible, hj]

private theorem coloring_cover {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {f : ℕ → Fin 3} (hf : ColProper f es) :
    ∃ picked : List (List ℕ), picked.Sublist (graphRows n es) ∧
      picked.flatten.Perm (requirements (n + 3 * es.length)) := by
  let ks := (choices n es.length).filter (compatible es f)
  have hs : ks.Sublist (choices n es.length) := List.filter_sublist
  have vertex (u : ℕ) (hu : u < n) :
      ∃! x, x ∈ ks ∧ u + 1 ∈ rowFor n es x := by
    refine ⟨(false, u, (f u).val), ⟨selected_vertex.mpr ⟨hu, rfl⟩,
      mem_vertexRow.mpr (.inl rfl)⟩, ?_⟩
    rintro ⟨b, v, c⟩ ⟨hm, hd⟩
    cases b
    · have hv := selected_vertex.mp hm
      rcases mem_vertexRow.mp hd with he | ⟨j, -, -, he⟩
      · obtain rfl : v = u := by omega
        rw [← hv.2]
      · unfold edgeId at he
        omega
    · simp only [rowFor, ite_true, List.mem_singleton] at hd
      unfold edgeId at hd
      omega
  have edge (j c : ℕ) (hj : j < es.length) (hc : c < 3) :
      ∃! x, x ∈ ks ∧ edgeId n j c ∈ rowFor n es x := by
    have hu := (hb es[j] (List.getElem_mem hj)).1
    have hv := (hb es[j] (List.getElem_mem hj)).2
    have hproper := hf es[j] (List.getElem_mem hj)
    have hcase {b : Bool} {i k : ℕ} (hm : (b, i, k) ∈ ks)
        (hd : edgeId n j c ∈ rowFor n es (b, i, k)) :
        if b then i = j ∧ k = c else (f i).val = c ∧ (es[j].1 = i ∨ es[j].2 = i) := by
      have hkey := mem_choices.mp (hs.subset hm)
      cases b
      · have hi := selected_vertex.mp hm
        rcases mem_vertexRow.mp hd with he | ⟨l, hl, ht, he⟩
        · unfold edgeId at he
          omega
        · obtain rfl : l = j := by have := hkey.2; unfold edgeId at he; omega
          have hk : k = c := by unfold edgeId at he; omega
          exact ⟨hi.2.trans hk, (incident_get hj).mp ht⟩
      · simp only [rowFor, ite_true, List.mem_singleton] at hd
        exact ⟨by have := hkey.2; unfold edgeId at hd; omega,
          by have := hkey.2; unfold edgeId at hd; omega⟩
    by_cases hl : (f es[j].1).val = c
    · refine ⟨(false, es[j].1, c), ⟨selected_vertex.mpr ⟨hu, hl⟩,
        mem_vertexRow.mpr (.inr ⟨j, hj, (incident_get hj).mpr (.inl rfl), rfl⟩)⟩, ?_⟩
      rintro ⟨b, i, k⟩ ⟨hm, hd⟩
      have hx := hcase hm hd
      cases b
      · have hk := (selected_vertex.mp hm).2
        rcases hx.2 with rfl | rfl
        · rw [← hk, hl]
        · exact (hproper (Fin.ext (hl.trans hx.1.symm))).elim
      · obtain ⟨rfl, rfl⟩ := hx
        exact ((selected_edge hj |>.mp hm).2.1 hl).elim
    · by_cases hr : (f es[j].2).val = c
      · refine ⟨(false, es[j].2, c), ⟨selected_vertex.mpr ⟨hv, hr⟩,
          mem_vertexRow.mpr (.inr ⟨j, hj, (incident_get hj).mpr (.inr rfl), rfl⟩)⟩, ?_⟩
        rintro ⟨b, i, k⟩ ⟨hm, hd⟩
        have hx := hcase hm hd
        cases b
        · have hk := (selected_vertex.mp hm).2
          rcases hx.2 with rfl | rfl
          · exact (hl hx.1).elim
          · rw [← hk, hr]
        · obtain ⟨rfl, rfl⟩ := hx
          exact ((selected_edge hj |>.mp hm).2.2 hr).elim
      · refine ⟨(true, j, c), ⟨(selected_edge hj).mpr ⟨hc, hl, hr⟩,
          by simp [rowFor]⟩, ?_⟩
        rintro ⟨b, i, k⟩ ⟨hm, hd⟩
        have hx := hcase hm hd
        cases b
        · rcases hx.2 with rfl | rfl
          · exact (hl hx.1).elim
          · exact (hr hx.1).elim
        · obtain ⟨rfl, rfl⟩ := hx
          rfl
  have every {d : ℕ} (hd : d ∈ requirements (n + 3 * es.length)) :
      ∃! x, x ∈ ks ∧ d ∈ rowFor n es x := by
    obtain ⟨h0, hd⟩ := mem_requirements.mp hd
    by_cases h : d ≤ n
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d)] using vertex (d - 1) (by omega)
    · let t := d - (n + 1)
      have he : edgeId n (t / 3) (t % 3) = d := by unfold edgeId t; omega
      rw [← he]
      exact edge _ _ (by unfold t; omega) (by omega)
  refine ⟨ks.map (rowFor n es), hs.map _, ?_⟩
  change (ks.flatMap (rowFor n es)).Perm _
  refine List.perm_of_nodup_nodup_toFinset_eq ?_ List.nodup_range' ?_
  · apply List.nodup_flatMap.mpr
    refine ⟨fun x hx => (row_properties (hs.subset hx)).1,
      ((choices_nodup n es.length).sublist hs).pairwise_of_forall_ne ?_⟩
    intro x hx y hy hxy d hdx hdy
    obtain ⟨z, _, huniq⟩ := every ((row_properties (hs.subset hx)).2 hdx)
    exact hxy ((huniq x ⟨hx, hdx⟩).trans (huniq y ⟨hy, hdy⟩).symm)
  · ext d
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨fun ⟨x, hx, hdx⟩ => (row_properties (hs.subset hx)).2 hdx,
      fun hd => (every hd).exists⟩

/-! ### Polynomial-time construction of the election -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks marksStep frameMarks_frames)
open Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe polyEncode)
open Computability (encodeNat decodeNat)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def frameList (ps : List Bits) : Bits := ps.flatMap delimit

private theorem frameList_eq (ps : List Bits) : frameList ps = (ps.map delimit).flatten := rfl

private theorem frameList_length_le (ps : List Bits) : ps.length ≤ (frameList ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [frameList, List.flatMap_cons, List.length_cons, List.length_append,
      length_delimit] at *
    omega

-- The unread framed suffix pays for each emission. The remaining space is recomputed
-- from the suffix length, so the bound holds for any output function supplied to the loop.
private noncomputable def emitState (q : Polynomial ℕ) (ctx todo out : Bits) : Bits :=
  delimit ctx ++ (delimit todo ++
    (delimit (List.replicate ((Polynomial.X * q).eval (delimit ctx ++ todo).length) false) ++ out))

private noncomputable def emitNext (q : Polynomial ℕ) (rev : Bool) (f : Bits → Bits) (s : Bits) :=
  let ctx := firstFrame s
  let todo := firstFrame (afterFrame s)
  let out := afterFrame (afterFrame (afterFrame s))
  let extra := f (delimit ctx ++ todo)
  emitState q ctx (afterFrame todo) (if rev then extra ++ out else out ++ extra)

private noncomputable def emitStep (q : Polynomial ℕ) (rev : Bool) (f : Bits → Bits) (s : Bits) :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if (emitNext q rev f s).length ≤ s.length then emitNext q rev f s else s

private theorem polyState (q : Polynomial ℕ) {a b c : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime (fun s => emitState q (a s) (b s) (c s)) :=
  polyPack ha (polyPack hb (polyPack ((polyPack ha hb).comp (polySize _)) hc))

private theorem polyEmitStep (q : Polynomial ℕ) (rev : Bool) {f : Bits → Bits}
    (hf : IsPolyTime f) : IsPolyTime (emitStep q rev f) := by
  have ht := polyAfterFrame.comp polyFirstFrame
  have ho := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have he := (polyPack polyFirstFrame ht).comp hf
  have ha : IsPolyTime (emitNext q rev f) := by
    cases rev
    · exact polyState q polyFirstFrame (ht.comp polyAfterFrame) (polyAppend ho he)
    · exact polyState q polyFirstFrame (ht.comp polyAfterFrame) (polyAppend he ho)
  have hb := polyIte (ht.comp polyIsEmpty) polyId
    (polyIte ((polyPair polyId ha).comp polyLengthLe) ha polyId)
  unfold emitStep
  simpa only [Function.comp_def, id_eq, decide_eq_true_eq] using hb

private theorem emit_step_frame {q : Polynomial ℕ} {rev : Bool} {f : Bits → Bits}
    (hf : ∀ s, (f s).length ≤ q.eval s.length) (ctx p r out : Bits) :
    emitStep q rev f (emitState q ctx (delimit p ++ r) out) =
      emitState q ctx r (if rev then f (delimit ctx ++ (delimit p ++ r)) ++ out
        else out ++ f (delimit ctx ++ (delimit p ++ r))) := by
  let a := (delimit ctx ++ r).length
  let b := (delimit ctx ++ (delimit p ++ r)).length
  let x := f (delimit ctx ++ (delimit p ++ r))
  have hab : a + 1 ≤ b := by simp [a, b, length_delimit]
  have hx : x.length ≤ q.eval b := hf _
  have hpad : a * q.eval a + x.length ≤ b * q.eval b := by
    calc
      _ ≤ a * q.eval b + q.eval b := Nat.add_le_add
        (Nat.mul_le_mul_left _ (TM2Composition.eval_mono q (by omega))) hx
      _ = (a + 1) * q.eval b := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hab
  have he : (emitState q ctx r (if rev then x ++ out else out ++ x)).length ≤
      (emitState q ctx (delimit p ++ r) out).length := by
    have h₁ : (delimit r).length ≤ (delimit (delimit p ++ r)).length := by
      simp [length_delimit]
    have h₂ : (if rev then x ++ out else out ++ x).length = x.length + out.length := by
      cases rev <;> simp [Nat.add_comm]
    have hlen (todo acc : Bits) :
        (emitState q ctx todo acc).length = (delimit ctx).length + (delimit todo).length +
          (2 * ((delimit ctx ++ todo).length * q.eval (delimit ctx ++ todo).length) + 1) +
          acc.length := by
      simp only [emitState, List.length_append, length_delimit, List.length_replicate,
        Polynomial.eval_mul, Polynomial.eval_X]
      omega
    rw [hlen, hlen, h₂]
    change _ + _ + (2 * (a * q.eval a) + 1) + _ ≤ _ + _ + (2 * (b * q.eval b) + 1) + _
    omega
  have hn : (delimit p ++ r).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (by simp [← List.length_pos_iff, length_delimit])
  have hnext : emitNext q rev f (emitState q ctx (delimit p ++ r) out) =
      emitState q ctx r (if rev then x ++ out else out ++ x) := by
    simp only [emitNext, emitState, firstFrame_delimit, afterFrame_delimit, x]
  have hread : firstFrame (afterFrame (emitState q ctx (delimit p ++ r) out)) =
      delimit p ++ r := by simp only [emitState, firstFrame_delimit, afterFrame_delimit]
  simp only [emitStep, hread, hn, Bool.false_eq_true, ite_false, hnext, ite_eq_left he, x]

private def emitted (rev : Bool) (f : Bits → Bits) (ctx : Bits) : List Bits → Bits
  | [] => []
  | p :: ps =>
    let e := f (delimit ctx ++ frameList (p :: ps))
    if rev then emitted rev f ctx ps ++ e else e ++ emitted rev f ctx ps

private theorem emitRun {q : Polynomial ℕ} {rev : Bool} {f : Bits → Bits}
    (hf : ∀ s, (f s).length ≤ q.eval s.length) (ctx : Bits)
    (ps : List Bits) (out : Bits) (k : ℕ) (hk : ps.length ≤ k) :
    (emitStep q rev f)^[k] (emitState q ctx (frameList ps) out) =
      emitState q ctx [] (if rev then emitted rev f ctx ps ++ out
        else out ++ emitted rev f ctx ps) := by
  induction ps generalizing out k with
  | nil =>
    rw [show frameList [] = [] from rfl, show emitted rev f ctx [] = [] from rfl]
    have h : emitStep q rev f (emitState q ctx [] out) = emitState q ctx [] out := by
      simp [emitStep, emitState]
    rw [Function.iterate_fixed h]
    cases rev <;> simp
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      change (emitStep q rev f)^[k]
        (emitStep q rev f (emitState q ctx (delimit p ++ frameList ps) out)) = _
      rw [emit_step_frame hf, ih _ _ (by simpa using hk)]
      cases rev <;> simp [emitted, frameList, List.append_assoc]

private theorem polyEmit (rev : Bool) {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧
      ∀ ctx ps, g (delimit ctx ++ frameList ps) = emitted rev f ctx ps := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have hstep := (polyEmitStep q rev hf).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, emitStep]
    split_ifs <;> omega)
  have hin := polyState q polyFirstFrame polyAfterFrame (polyConst [])
  have hout := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  refine ⟨_, (hin.comp hstep).comp hout, fun ctx ps => ?_⟩
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  have hk : ps.length ≤ (bitEncode (emitState q ctx (frameList ps) [])).length + 1 := by
    have := frameList_length_le ps
    simp [emitState, length_delimit, length_bitEncode_bits]
    omega
  rw [emitRun hq _ _ _ _ hk]
  cases rev <;> simp [emitState]

private def EncodedMap {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ a, g (bitEncode a) = bitEncode (f a)

private theorem EncodedMap.id {α : Type} [BitstringEncoding α] :
    EncodedMap (id : α → α) :=
  ⟨_root_.id, polyId, fun _ => rfl⟩

private theorem EncodedMap.const {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (b : β) : EncodedMap (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => rfl⟩

private theorem EncodedMap.then {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : EncodedMap f) (hg : EncodedMap g) :
    EncodedMap (fun a => g (f a)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨v ∘ u, hu.comp hv, fun a => by simp only [Function.comp_apply, eu, ev]⟩

private theorem EncodedMap.fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    EncodedMap (Prod.fst : α × β → α) :=
  ⟨firstFrame, polyFirstFrame, fun a => firstFrame_delimit (bitEncode a.1) (bitEncode a.2)⟩

private theorem EncodedMap.snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    EncodedMap (Prod.snd : α × β → β) :=
  ⟨afterFrame, polyAfterFrame, fun a => afterFrame_delimit (bitEncode a.1) (bitEncode a.2)⟩

private theorem EncodedMap.pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hf : EncodedMap f) (hg : EncodedMap g) :
    EncodedMap (fun a => (f a, g a)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyPack hu hv, fun a => ?_⟩
  change delimit (u (bitEncode a)) ++ v (bitEncode a) = _
  simp only [eu, ev]
  rfl

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = frameList (l.map bitEncode) := rfl

private theorem EncodedMap.singleton {α : Type} [BitstringEncoding α] :
    EncodedMap (fun a : α => [a]) :=
  ⟨delimit, polyDelimit, fun a => by simp [bitEncode_list, frameList]⟩

private theorem EncodedMap.append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → List β} (hf : EncodedMap f) (hg : EncodedMap g) :
    EncodedMap (fun a => f a ++ g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyAppend hu hv, fun a => ?_⟩
  change u (bitEncode a) ++ v (bitEncode a) = _
  simp [eu, ev, bitEncode_list, frameList, List.flatMap_append]

private theorem EncodedMap.flatMap {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : EncodedMap f) (rev : Bool) :
    EncodedMap (fun a : α × List β => (if rev then a.2.reverse else a.2).flatMap
      (fun b => f (a.1, b))) := by
  obtain ⟨u, hu, eu⟩ := hf
  have hbody := (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp hu
  obtain ⟨v, hv, ev⟩ := polyEmit rev hbody
  refine ⟨v, hv, fun ⟨a, bs⟩ => ?_⟩
  change v (delimit (bitEncode a) ++ bitEncode bs) = _
  rw [bitEncode_list bs, ev]
  induction bs with
  | nil => cases rev <;> rfl
  | cons b bs ih =>
    have h : u (delimit (bitEncode a) ++ bitEncode b) = bitEncode (f (a, b)) := eu (a, b)
    simp only [List.map_cons, emitted, frameList, List.flatMap_cons, Function.comp_apply,
      firstFrame_delimit, afterFrame_delimit] at *
    rw [h, ih]
    cases rev <;> simp [bitEncode_list, frameList, List.flatMap_append]

private theorem EncodedMap.mapOver {α β γ δ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding δ]
    {ctx : α → β} {xs : α → List γ} {f : β × γ → δ}
    (hc : EncodedMap ctx) (hx : EncodedMap xs) (hf : EncodedMap f) :
    EncodedMap (fun a => (xs a).map fun x => f (ctx a, x)) := by
  have h := (hc.pair hx).then ((hf.then EncodedMap.singleton).flatMap false)
  simpa only [Bool.false_eq_true, ite_false, ← List.map_eq_flatMap] using h

private theorem EncodedMap.ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {test : α → Bool} {f g : α → β}
    (ht : EncodedMap test) (hf : EncodedMap f) (hg : EncodedMap g) :
    EncodedMap (fun a => if test a then f a else g a) := by
  obtain ⟨t, ht, et⟩ := ht
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine ⟨_, polyIte (polyHead ht) hu hv, fun a => ?_⟩
  change (if (t (bitEncode a)).headD false then u (bitEncode a) else v (bitEncode a)) = _
  rw [et, eu, ev]
  change (if ([test a] : Bits).headD false then _ else _) = bitEncode (if test a then _ else _)
  cases test a <;> rfl

private theorem EncodedMap.filterOver {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {ctx : α → β} {xs : α → List γ} {f : β × γ → Bool}
    (hc : EncodedMap ctx) (hx : EncodedMap xs) (hf : EncodedMap f) :
    EncodedMap (fun a => (xs a).filter fun x => f (ctx a, x)) := by
  have hm : EncodedMap (fun e : β × γ => if f e then [e.2] else []) :=
    hf.ite (EncodedMap.snd.then EncodedMap.singleton) (EncodedMap.const [])
  have h := (hc.pair hx).then (hm.flatMap false)
  convert h using 2 with a
  change (xs a).filter (fun x => f (ctx a, x)) =
    (xs a).flatMap (fun x => if f (ctx a, x) then [x] else [])
  induction xs a with
  | nil => rfl
  | cons x xs ih => cases hfx : f (ctx a, x) <;> simp [hfx, ih]

open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat)

private theorem EncodedMap.add :
    EncodedMap (fun a : ℕ × ℕ => a.1 + a.2) :=
  ⟨_, polyEncodeAdd polyFirstFrame polyAfterFrame, fun ⟨a, b⟩ => by
    change encodeNat (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) +
      decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b))) = encodeNat (a + b)
    simp⟩

private theorem EncodedMap.mul :
    EncodedMap (fun a : ℕ × ℕ => a.1 * a.2) :=
  ⟨_, polyEncodeMul polyFirstFrame polyAfterFrame, fun ⟨a, b⟩ => by
    change encodeNat (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) *
      decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b))) = encodeNat (a * b)
    simp⟩

private theorem EncodedMap.lt :
    EncodedMap (fun a : ℕ × ℕ => decide (a.1 < a.2)) :=
  ⟨_, (polyNatLt polyFirstFrame polyAfterFrame).comp isPolyTime_singleton, fun ⟨a, b⟩ => by
    change [decide (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) <
      decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b)))] = [decide (a < b)]
    simp⟩

private theorem EncodedMap.eq :
    EncodedMap (fun a : ℕ × ℕ => (a.1 == a.2)) :=
  ⟨_, (polyNatEq polyFirstFrame polyAfterFrame).comp isPolyTime_singleton, fun ⟨a, b⟩ => by
    change [decide (decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)) =
      decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b)))] = [a == b]
    simp only [firstFrame_delimit, afterFrame_delimit, Computability.decode_encodeNat,
      List.cons.injEq, and_true]
    apply Bool.eq_iff_iff.mpr
    simp⟩

private theorem EncodedMap.succ : EncodedMap (fun a : ℕ => a + 1) :=
  (EncodedMap.id.pair (EncodedMap.const 1)).then EncodedMap.add

private theorem EncodedMap.triple : EncodedMap (fun a : ℕ => 3 * a) :=
  ((EncodedMap.const 3).pair EncodedMap.id).then EncodedMap.mul

private theorem EncodedMap.empty {α : Type} [BitstringEncoding α] :
    EncodedMap (List.isEmpty : List α → Bool) := by
  refine ⟨_, polyIsEmpty.comp isPolyTime_singleton, fun xs => ?_⟩
  change [(bitEncode xs).isEmpty] = [xs.isEmpty]
  cases xs with
  | nil => rfl
  | cons a xs =>
    have h : (bitEncode (a :: xs)).isEmpty = false := by
      change (delimit (bitEncode a) ++ frameList (xs.map bitEncode)).isEmpty = false
      rw [List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_length_pos (by simp [length_delimit])
    rw [h]
    rfl

private theorem EncodedMap.reverse {α : Type} [BitstringEncoding α] :
    EncodedMap (List.reverse : List α → List α) := by
  have f : EncodedMap (fun q : Bool × α => [q.2]) :=
    EncodedMap.snd.then EncodedMap.singleton
  simpa using (((EncodedMap.const false).pair EncodedMap.id).then (f.flatMap true))

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding in
open Turing.TM2 MetaMathlibExt.TM2Program in
private theorem polyUnaryLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  let build := UnaryNat.component false
  refine Host.isPolyTime_reduction (c := build) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
  intro s
  let loaded := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (s.map fun _ => EmitSS.U)
  have load : loaded .A = cnt EmitSS.U s.length := by simp [loaded, cnt]
  obtain ⟨v, out, run, eq, -⟩ := UnaryNat.run_raw s.length [] false loaded load
    (by simp [loaded]) (by simp [loaded]) (by simp [loaded]) (by simp [loaded])
  refine ⟨v, out, ?_, ?_⟩
  · simpa [build, loaded] using run
  · change out .O = (encodeNat s.length).map id
    simpa using eq

private theorem EncodedMap.length {α : Type} [BitstringEncoding α] :
    EncodedMap (List.length : List α → ℕ) := by
  refine ⟨_, (polyScan marksStep (fun _ => []) false).comp polyUnaryLength, fun xs => ?_⟩
  change encodeNat (frameMarks (bitEncode xs)).length = encodeNat xs.length
  rw [bitEncode_list, frameList_eq, frameMarks_frames, List.length_replicate, List.length_map]

private theorem EncodedMap.rangeLength : EncodedMap (fun xs : Bits => List.range xs.length) := by
  let blanks := fun s => List.replicate (frameMarks s).length false
  let f := fun s : Bits => delimit (encodeNat (afterFrame (afterFrame s)).length)
  have hf : IsPolyTime f :=
    (polyAfterFrame.comp polyAfterFrame).comp (polyUnaryLength.comp polyDelimit)
  obtain ⟨g, hg, eg⟩ := polyEmit true hf
  have hblank : IsPolyTime blanks := by
    have h := (polyScan marksStep (fun _ => []) false).comp (polySize Polynomial.X)
    simpa only [blanks, frameMarks, Function.comp_def, Polynomial.eval_X] using h
  have hs : IsPolyTime fun s : Bits => delimit [] ++ blanks s :=
    polyAppend (polyConst (delimit [])) hblank
  have len (m : ℕ) : (frameList (List.replicate m [])).length = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      change (false :: frameList (List.replicate m [])).length = m + 1
      simp only [List.length_cons, ih]
  have counts (n : ℕ) :
      emitted true f [] (List.replicate n []) = bitEncode (List.range n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, emitted, frameList, List.flatMap_cons, ih,
        List.range_succ, bitEncode_list, List.map_append, List.flatMap_append]
      change frameList (List.map bitEncode (List.range n)) ++
        delimit (encodeNat (afterFrame (afterFrame
          (delimit [] ++ (delimit [] ++ frameList (List.replicate n []))))).length) = _
      simp [afterFrame_delimit, frameList]
  have mark (xs : Bits) :
      blanks (bitEncode xs) = frameList (List.replicate xs.length []) := by
    rw [bitEncode_list, frameList_eq]
    change List.replicate (frameMarks _).length false = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
    induction xs.length with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      change false :: List.replicate n false = false :: frameList (List.replicate n [])
      rw [ih]
  refine ⟨_, hs.comp hg, fun xs => ?_⟩
  change g (delimit [] ++ blanks (bitEncode xs)) = _
  rw [mark, eg, counts]

private theorem EncodedMap.getD {α : Type} [BitstringEncoding α] (d : α) :
    EncodedMap (fun a : ℕ × List α => a.2.getD a.1 d) := by
  have hp := polyIte (polyFrameLt polyFirstFrame polyAfterFrame)
    (polyFrameAt polyFirstFrame polyAfterFrame) (polyConst (bitEncode d))
  refine ⟨_, hp, fun ⟨j, xs⟩ => ?_⟩
  change (if frameLt (firstFrame (delimit (encodeNat j) ++ bitEncode xs))
    (afterFrame (delimit (encodeNat j) ++ bitEncode xs)) then
      frameAt (firstFrame (delimit (encodeNat j) ++ bitEncode xs))
        (afterFrame (delimit (encodeNat j) ++ bitEncode xs)) else bitEncode d) = _
  simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode (bitDecode_bitEncode xs),
    Computability.decode_encodeNat, decide_eq_true_eq]
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ h]
    simp only [frameAt, bitEncode_list, frameList_eq, undelimitBlocks_flatten_delimit,
      Computability.decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
  · rename_i h
    rw [List.getD_eq_default _ _ (by omega)]

private theorem EncodedMap.cons {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : α → β} {xs : α → List β} (hx : EncodedMap x) (hxs : EncodedMap xs) :
    EncodedMap (fun a => x a :: xs a) :=
  (hx.then EncodedMap.singleton).append hxs

private abbrev Edge := ℕ × ℕ
private abbrev GraphData := List ℕ × ℕ × List Edge

private def trim (xs : List ℕ) (n : ℕ) := xs.filter fun v => v < n

private theorem trim_range {n k : ℕ} (h : n ≤ k) : trim (List.range k) n = List.range n := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ k ih =>
    by_cases hn : n ≤ k
    · simpa [trim, List.range_succ, List.filter_append, Nat.not_lt_of_ge hn] using ih hn
    · have : n = k + 1 := by omega
      subst n
      exact List.filter_eq_self.mpr (by simp)

private theorem codeTrim : EncodedMap (fun a : List ℕ × ℕ => trim a.1 a.2) :=
  EncodedMap.filterOver EncodedMap.snd EncodedMap.fst
    ((EncodedMap.snd.pair EncodedMap.fst).then EncodedMap.lt)

private theorem codeEdgeId :
    EncodedMap (fun a : ℕ × ℕ × ℕ => edgeId a.1 a.2.1 a.2.2) :=
  (((EncodedMap.fst.pair ((EncodedMap.snd.then EncodedMap.fst).then EncodedMap.triple)).then
    EncodedMap.add).pair (EncodedMap.snd.then EncodedMap.snd)).then
      EncodedMap.add |>.then EncodedMap.succ

private theorem codeIncident :
    EncodedMap (fun a : List Edge × ℕ × ℕ => incident a.1 a.2.1 a.2.2) := by
  have hi : EncodedMap (fun a : List Edge × ℕ × ℕ => a.2.2) :=
    EncodedMap.snd.then EncodedMap.snd
  have hu : EncodedMap (fun a : List Edge × ℕ × ℕ => a.2.1) :=
    EncodedMap.snd.then EncodedMap.fst
  have he := (hi.pair EncodedMap.fst).then (EncodedMap.getD (0, 0))
  have h₁ := ((he.then EncodedMap.fst).pair hu).then EncodedMap.eq
  have h₂ := ((he.then EncodedMap.snd).pair hu).then EncodedMap.eq
  have hlt := (hi.pair (EncodedMap.fst.then EncodedMap.length)).then EncodedMap.lt
  have hcode := hlt.ite (h₁.ite (EncodedMap.const true) h₂) (EncodedMap.const false)
  convert hcode using 2 with a
  obtain ⟨es, u, j⟩ := a
  by_cases hj : j < es.length
  · simp only [incident, List.getElem?_eq_getElem hj, Option.any_some, hj,
      decide_true, ite_true, List.getD_eq_getElem _ _ hj]
    cases (es[j].1 == u) <;> rfl
  · simp [incident, hj]

private def graphSize (a : GraphData) := a.2.1 + 3 * a.2.2.length

private theorem codeGraphSize : EncodedMap graphSize :=
  ((EncodedMap.snd.then EncodedMap.fst).pair
    ((EncodedMap.snd.then EncodedMap.snd).then EncodedMap.length |>.then EncodedMap.triple)).then
      EncodedMap.add

private def choicesIn (b : Bool) (is : List ℕ) : List Choice :=
  (is ×ˢ [0, 1, 2]).map (b, ·)

private theorem codeChoicesIn (b : Bool) : EncodedMap (choicesIn b) := by
  let f (x : Bool × ℕ) : List Choice := [(b, x.2, 0), (b, x.2, 1), (b, x.2, 2)]
  have one (c : ℕ) : EncodedMap (fun x : Bool × ℕ => (b, x.2, c)) :=
    (EncodedMap.const b).pair (EncodedMap.snd.pair (EncodedMap.const c))
  have h : EncodedMap f := (one 0).cons ((one 1).cons ((one 2).then EncodedMap.singleton))
  convert ((EncodedMap.const false).pair EncodedMap.id).then (h.flatMap false) using 2 with is
  change choicesIn b is = is.flatMap fun i => [(b, i, 0), (b, i, 1), (b, i, 2)]
  unfold choicesIn
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.product_cons, List.map_append]
    simp only [List.flatMap_cons]
    rw [ih]
    rfl

private def choicesFor (a : GraphData) : List Choice :=
  choicesIn false (trim a.1 a.2.1) ++ choicesIn true (trim a.1 a.2.2.length)

private theorem codeChoicesFor : EncodedMap choicesFor := by
  have hu : EncodedMap (fun a : GraphData => trim a.1 a.2.1) :=
    (EncodedMap.fst.pair (EncodedMap.snd.then EncodedMap.fst)).then codeTrim
  have he : EncodedMap (fun a : GraphData => trim a.1 a.2.2.length) := (EncodedMap.fst.pair
    ((EncodedMap.snd.then EncodedMap.snd).then EncodedMap.length)).then codeTrim
  exact (hu.then (codeChoicesIn false)).append (he.then (codeChoicesIn true))

private def makeRow (a : GraphData × Choice) : List ℕ :=
  let n := a.1.2.1
  let es := a.1.2.2
  let (_, u, c) := a.2
  if a.2.1 then [edgeId n u c] else (u + 1) ::
    (((trim a.1.1 es.length).filter (incident es u)).map fun j => edgeId n j c)

private theorem codeMakeRow : EncodedMap makeRow := by
  have hn : EncodedMap (fun a : GraphData × Choice => a.1.2.1) :=
    (EncodedMap.fst.then EncodedMap.snd).then EncodedMap.fst
  have he : EncodedMap (fun a : GraphData × Choice => a.1.2.2) :=
    (EncodedMap.fst.then EncodedMap.snd).then EncodedMap.snd
  have hu : EncodedMap (fun a : GraphData × Choice => a.2.2.1) :=
    (EncodedMap.snd.then EncodedMap.snd).then EncodedMap.fst
  have hc : EncodedMap (fun a : GraphData × Choice => a.2.2.2) :=
    (EncodedMap.snd.then EncodedMap.snd).then EncodedMap.snd
  have hj := ((EncodedMap.fst.then EncodedMap.fst).pair (he.then EncodedMap.length)).then codeTrim
  have hjs := EncodedMap.filterOver (he.pair hu) hj
    (((EncodedMap.fst.then EncodedMap.fst).pair
      ((EncodedMap.fst.then EncodedMap.snd).pair EncodedMap.snd)).then codeIncident)
  have lab : EncodedMap (fun a : (ℕ × ℕ) × ℕ => edgeId a.1.1 a.2 a.1.2) :=
    (((EncodedMap.fst.then EncodedMap.fst).pair
      (EncodedMap.snd.pair (EncodedMap.fst.then EncodedMap.snd)))).then codeEdgeId
  exact (EncodedMap.snd.then EncodedMap.fst).ite
    (((hn.pair (hu.pair hc)).then codeEdgeId).then EncodedMap.singleton)
      ((hu.then EncodedMap.succ).cons (EncodedMap.mapOver (hn.pair hc) hjs lab))

private abbrev ElectionData := ℕ × List ℕ × List (List ℕ)

private def electionData (a : GraphData) : ElectionData :=
  (graphSize a, (trim a.1 (graphSize a)).map (· + 1), (choicesFor a).map fun x => makeRow (a, x))

private theorem codeElectionData : EncodedMap electionData :=
  codeGraphSize.pair
    ((EncodedMap.mapOver (EncodedMap.const false)
      ((EncodedMap.fst.pair codeGraphSize).then codeTrim)
      (EncodedMap.snd.then EncodedMap.succ)).pair
        (EncodedMap.mapOver EncodedMap.id codeChoicesFor codeMakeRow))

private theorem electionData_range (n b : ℕ) (es : List Edge) (h : n + 3 * es.length ≤ b) :
    electionData (List.range b, n, es) =
      (n + 3 * es.length, requirements (n + 3 * es.length), graphRows n es) := by
  have hv := trim_range (n := n) (k := b) (by omega)
  have he := trim_range (n := es.length) (k := b) (by omega)
  unfold electionData
  simp only [graphSize, trim_range h]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (List.range (n + 3 * es.length)).map (· + 1) = _
    rw [List.range_eq_range', ← List.range'_succ_left]
    rfl
  · simp only [graphRows, choicesFor, hv, he]
    change (choices n es.length).map _ = (choices n es.length).map _
    apply List.map_congr_left
    rintro ⟨fl, u, c⟩ _
    simp [makeRow, rowFor, he]

private def remaining (u row : List ℕ) := u.filter fun c => c ∉ row

private theorem codeRemaining : EncodedMap (fun a : List ℕ × List ℕ => remaining a.1 a.2) := by
  have h := EncodedMap.filterOver EncodedMap.snd EncodedMap.fst EncodedMap.eq
  have hh : EncodedMap (fun a : List ℕ × ℕ => (a.1.filter fun x => a.2 == x).isEmpty) :=
    h.then EncodedMap.empty
  convert EncodedMap.filterOver EncodedMap.snd EncodedMap.fst hh using 2 with a
  unfold remaining
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h x hx hEq
    exact h (hEq.symm ▸ hx)
  · intro h hm
    exact h v hm rfl

private def votePair (a : (ℕ × List ℕ) × List ℕ) : List (List ℕ × List ℕ) :=
  let r := remaining a.1.2 a.2
  let v := a.2 ++ 0 :: r
  [(v, a.2.map fun _ => a.2.length), (v.reverse, r.map fun _ => a.1.1 + 1)]

private theorem codeVotePair : EncodedMap votePair := by
  have hrow : EncodedMap (fun a : (ℕ × List ℕ) × List ℕ => a.2) := EncodedMap.snd
  have hr := ((EncodedMap.fst.then EncodedMap.snd).pair hrow).then codeRemaining
  have hv := hrow.append ((EncodedMap.const 0).cons hr)
  have hp := EncodedMap.mapOver (hrow.then EncodedMap.length) hrow EncodedMap.fst
  have hq := EncodedMap.mapOver
    ((EncodedMap.fst.then EncodedMap.fst).then EncodedMap.succ) hr EncodedMap.fst
  exact (hv.pair hp).cons (((hv.then EncodedMap.reverse).pair hq).then EncodedMap.singleton)

private def fromData (a : ElectionData) : ShiftBriberyBordaInstance :=
  let (s, u, rows) := a
  let prices := u.map fun _ => s + 1
  (s + 1, 0, (u ++ [0], prices) :: (u.reverse ++ [0], prices) ::
    rows.flatMap fun row => votePair ((s, u), row), s)

private theorem codeFromData : EncodedMap fromData := by
  have hs : EncodedMap (Prod.fst : ElectionData → ℕ) := EncodedMap.fst
  have hu : EncodedMap (fun a : ElectionData => a.2.1) := EncodedMap.snd.then EncodedMap.fst
  have hr : EncodedMap (fun a : ElectionData => a.2.2) := EncodedMap.snd.then EncodedMap.snd
  have hp := EncodedMap.mapOver (hs.then EncodedMap.succ) hu EncodedMap.fst
  have hcal₁ := (hu.append (EncodedMap.const [0])).pair hp
  have hcal₂ := ((hu.then EncodedMap.reverse).append (EncodedMap.const [0])).pair hp
  have hrest := ((hs.pair hu).pair hr).then (codeVotePair.flatMap false)
  exact (hs.then EncodedMap.succ).pair
    ((EncodedMap.const 0).pair ((hcal₁.cons (hcal₂.cons hrest)).pair hs))

private theorem fromData_election {s : ℕ} {rows : List (List ℕ)} :
    fromData (s, requirements s, rows) = election s rows := by
  have hu : 0 ∉ requirements s := fun h => (Nat.lt_irrefl _) (mem_requirements.mp h).1
  have hv : 0 ∉ (requirements s).reverse := by simpa
  have hi : (requirements s ++ [0]).idxOf 0 = s := by
    simpa only [requirements, List.length_range'] using insert_idx hu []
  have hj : ((requirements s).reverse ++ [0]).idxOf 0 = s := by
    simpa only [List.length_reverse, requirements, List.length_range'] using insert_idx hv []
  have hrows : (rows.flatMap fun row => votePair ((s, requirements s), row)) =
      rows.flatMap fun row => [selectable s row, fixed s (ballot s row).reverse] := by
    apply List.flatMap_congr
    intro row _
    have hz : 0 ∉ rest s row := fun h => hu (List.mem_filter.mp h).1
    have hzr : 0 ∉ (rest s row).reverse := by simpa
    have he : (ballot s row).reverse.idxOf 0 = (rest s row).length := by
      simp only [ballot, List.reverse_append, List.reverse_cons, List.append_assoc]
      simpa only [List.singleton_append, List.length_reverse] using insert_idx hzr row.reverse
    change
      [(ballot s row, row.map fun _ => row.length),
        ((ballot s row).reverse, (rest s row).map fun _ => s + 1)] = _
    simp only [selectable, fixed, List.map_const', he]
  simp [fromData, election, voters, fixed, List.map_const', hi, hj, hrows,
    show (requirements s).length = s from List.length_range']

/-! ### Reduction on the full range of the SAT reduction -/

open GraphColoring.Hardness (gad target reduceCol_range gad_good graphColoringDec_target)
open GraphColoring.Hardness (convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.CookLevin

private theorem pool_code :
    ∃ f : Bits → Bits, IsPolyTime f ∧
      ∀ x, f x = bitEncode (List.range (22 * x.length)) := by
  obtain ⟨g, hg, eg⟩ := EncodedMap.rangeLength
  have hp := polySize (Polynomial.C 22 * Polynomial.X)
  exact ⟨_, (hp.comp polyEncode).comp hg, fun x => by
    simp [Function.comp_apply, eg]⟩

private def graphInput (pool : Bits → Bits) (x : Bits) :=
  let g := convF x
  let r := afterFrame g
  delimit (pool x) ++ (delimit (firstFrame g) ++ firstFrame r)

private theorem polyGraphInput {pool : Bits → Bits} (hp : IsPolyTime pool) :
    IsPolyTime (graphInput pool) :=
  polyPack hp (polyPack (isPolyTime_convF.comp polyFirstFrame)
    ((isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame))

private theorem graphInput_encode {pool : Bits → Bits}
    (hp : ∀ x, pool x = bitEncode (List.range (22 * x.length))) (n : ℕ) (es : List Edge) :
    graphInput pool (encodeE n es) =
      bitEncode ((List.range (22 * (encodeE n es).length), n + 3 * es.length, gad n es) :
        GraphData) := by
  have he : bitEncode (target n es) =
      delimit (bitEncode (n + 3 * es.length)) ++ (delimit (bitEncode (gad n es)) ++
        bitEncode (3 : ℕ)) := rfl
  rw [graphInput, convF_encodeE, he, hp]
  simp only [firstFrame_delimit, afterFrame_delimit]
  rfl

private theorem pool_bound (n : ℕ) (es : List Edge) :
    n + 3 * es.length + 3 * (gad n es).length ≤ 22 * (encodeE n es).length := by
  have hg (n : ℕ) (es : List Edge) : (gad n es).length = 6 * es.length := by
    induction es generalizing n with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [gad, List.length_append, ih, List.length_cons]
      change 6 + 6 * es.length = 6 * (es.length + 1)
      omega
  have hl (es : List Edge) : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at *
      omega
  rw [hg]
  have := hl es
  simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem graph_bounds {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
  have h := (gad_good n es n le_rfl (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)).2
  intro e he
  obtain ⟨-, h₁, h₂, h₃, -⟩ := h e he
  exact ⟨h₁, h₂, h₃⟩

private theorem election_graph_dec {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hg : GraphColoring.WellFormed ((n, es, 3) : GraphColoring.GraphColoringInstance)) :
    shiftBriberyBordaDec (bitEncode (election (n + 3 * es.length) (graphRows n es))) =
      GraphColoring.graphColoringDec
        (bitEncode ((n, es, 3) : GraphColoring.GraphColoringInstance)) := by
  apply Bool.eq_iff_iff.mpr
  have hw := wellFormed_election (graph_family n es)
  simp only [shiftBriberyBordaDec, GraphColoring.graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, hg, true_and]
  rw [election_iff_cover (graph_family n es)]
  change (∃ picked : List (List ℕ), picked.Sublist (graphRows n es) ∧
    picked.flatten.Perm (requirements (n + 3 * es.length))) ↔ (edgeGraph n es).Colorable 3
  rw [colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨picked, hs, hp⟩
    obtain ⟨ks, hks, rfl⟩ := List.sublist_map_iff.mp hs
    exact cover_coloring hb hks hp
  · rintro ⟨f, hf⟩
    exact coloring_cover (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩) hf

/-- **SAT reduces to SHIFT BRIBERY for Borda.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Elkind, Faliszewski and Slinko (2009), Theorem 7 of the SAGT
2009 version (Theorem 5.1 of arXiv:0905.3885). -/
public theorem satDec_polyManyOneRed_shiftBriberyBorda :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec shiftBriberyBordaDec
    := by
  obtain ⟨g, hg, eg⟩ := codeElectionData.then codeFromData
  obtain ⟨pool, hp, ep⟩ := pool_code
  refine ⟨g ∘ graphInput pool ∘ reduceCol,
    isPolyTime_reduceCol.comp ((polyGraphInput hp).comp hg), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he]
  rw [graphInput_encode ep, eg]
  dsimp only
  rw [electionData_range _ _ _ (pool_bound n es),
    fromData_election, ← graphColoringDec_target hb]
  exact (election_graph_dec (graph_bounds hb)
    (GraphColoring.Hardness.wellFormed_target (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩))).symm

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
