/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Manipulating Borda with two votes

Use the bounded four-item packing construction for 3-colorability. The two ballots encode
interval endpoints, with the residue of an endpoint specifying its bin. Opposite rankings
with a single adjacent exchange set each rival's allowance for the two ballots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators

open CoalitionalManipulationBorda (points score)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory

private abbrev Vote := List ℕ

private theorem point_eq {n c : ℕ} {v : Vote} (hv : IsVote (n + 1) v) (hc : c ≤ n) :
    points (bordaVector (n + 1)) v c + v.idxOf c = n := by
  have h := List.idxOf_lt_length_of_mem (hv.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hc)))
  rw [hv.length_eq, List.length_range] at h
  unfold points bordaVector
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_reverse, List.getElem_range,
    List.length_range]
  omega

private theorem reverse_points {n c : ℕ} {v : Vote} (hv : IsVote (n + 1) v) (hc : c ≤ n) :
    points (bordaVector (n + 1)) v.reverse c = v.idxOf c := by
  have hr : IsVote (n + 1) v.reverse := v.reverse_perm.trans hv
  have h := List.idxOf_lt_length_of_mem (hv.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hc)))
  have hl : v.length = n + 1 := by rw [hv.length_eq, List.length_range]
  have h' : n - v.idxOf c < v.reverse.length := by rw [List.length_reverse]; omega
  have he : v.reverse[n - v.idxOf c] = c := by
    rw [List.getElem_reverse]
    convert List.getElem_idxOf h using 2
    omega
  have hi := (hr.nodup_iff.mpr List.nodup_range).idxOf_getElem _ h'
  rw [he] at hi
  have := point_eq hr hc
  omega

private def transfer (a b : ℕ) (r : Vote) : List Vote :=
  [a :: b :: r, (b :: a :: r).reverse]

private theorem transfer_spec {n a b : ℕ} {r : Vote} (h : IsVote (n + 1) (a :: b :: r))
    (hne : a ≠ b) :
    (∀ v ∈ transfer a b r, IsVote (n + 1) v) ∧
    ∀ c ≤ n, (bordaScore (n + 1) (transfer a b r) c : ℤ) =
      n + (if c = a then 1 else 0) - (if c = b then 1 else 0) := by
  have h' : IsVote (n + 1) (b :: a :: r) := (List.Perm.swap a b r).trans h
  constructor
  · simp only [transfer, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨h, (List.reverse_perm _).trans h'⟩
  intro c hc
  have hp := point_eq h hc
  simp only [bordaScore, score, transfer, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, add_zero, reverse_points h' hc]
  by_cases ha : c = a
  · subst c
    simp [List.idxOf_cons_ne _ hne.symm, hne] at hp ⊢
    omega
  by_cases hb : c = b
  · subst c
    simp [List.idxOf_cons_ne _ hne, hne.symm] at hp ⊢
    omega
  simp only [List.idxOf_cons_ne _ (Ne.symm ha), List.idxOf_cons_ne _ (Ne.symm hb),
    ite_eq_right ha, ite_eq_right hb] at hp ⊢
  omega

private def shifts (n : ℕ) (e : ℕ × ℕ) : List Vote :=
  let r := (List.range n).erase e.2
  let (a, b) := if e.1 < n then (e.2, n) else (n, e.2)
  (List.replicate (min (n * n + n) ((n - e.1) + (e.1 - n))) (transfer a b r)).flatten

private theorem shifts_spec {n t i : ℕ} (hi : i < n) (ht' : t ≤ n * n) :
    (∀ v ∈ shifts n (t, i), IsVote (n + 1) v) ∧
    ∀ c ≤ n, (bordaScore (n + 1) (shifts n (t, i)) c : ℤ) =
      ((n - t) + (t - n) : ℕ) * (n : ℤ) +
        (if c = i then (n : ℤ) - t else 0) + (if c = n then (t : ℤ) - n else 0) := by
  have h : IsVote (n + 1) (n :: i :: (List.range n).erase i) := by
    unfold IsVote
    rw [List.range_succ]
    exact ((List.perm_cons_erase (List.mem_range.mpr hi)).symm.cons n).trans
      (List.perm_append_comm (l₁ := [n]) (l₂ := List.range n))
  have rep (k : ℕ) (V : List Vote) (hv : ∀ v ∈ V, IsVote (n + 1) v) :
      (∀ v ∈ (List.replicate k V).flatten, IsVote (n + 1) v) ∧
      ∀ c, bordaScore (n + 1) (List.replicate k V).flatten c = k * bordaScore (n + 1) V c := by
    induction k with
    | zero => simp [bordaScore, score]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons]
      refine ⟨List.forall_mem_append.mpr ⟨hv, ih.1⟩, fun c => ?_⟩
      rw [Nat.succ_mul, ← ih.2]
      simp only [bordaScore, score, List.map_append, List.sum_append]
      exact add_comm _ _
  unfold shifts
  dsimp only
  rw [min_eq_right (by omega)]
  split
  · rename_i ht
    have hs := transfer_spec ((List.Perm.swap n i _).trans h) hi.ne
    have hr := rep (n - t + (t - n)) _ hs.1
    refine ⟨hr.1, fun c hc => ?_⟩
    rw [hr.2, Nat.cast_mul, hs.2 c hc, Nat.sub_eq_zero_of_le ht.le, add_zero,
      Nat.cast_sub ht.le]
    split_ifs <;> ring
  · rename_i ht
    have hs := transfer_spec h hi.ne'
    have hr := rep (n - t + (t - n)) _ hs.1
    refine ⟨hr.1, fun c hc => ?_⟩
    rw [hr.2, Nat.cast_mul, hs.2 c hc, Nat.sub_eq_zero_of_le (le_of_not_gt ht), zero_add,
      Nat.cast_sub (le_of_not_gt ht)]
    split_ifs <;> ring

private def election (ts : List ℕ) : BordaManipulationInstance :=
  (ts.length + 1, ts.zipIdx.flatMap (shifts ts.length), ts.length)

private theorem honest {n : ℕ} (t : Fin n → ℕ) (hs : (∑ i, t i) + n = n * n) :
    let V := (List.ofFn t).zipIdx.flatMap (shifts n)
    (∀ v ∈ V, IsVote (n + 1) v) ∧
    ∀ i : Fin n, bordaScore (n + 1) V i + t i = bordaScore (n + 1) V n + n + n := by
  let e (i : Fin n) := (t i, i.val)
  have bound (i : Fin n) : t i ≤ n * n := by
    have h := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hz : (List.ofFn t).zipIdx = List.ofFn e := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [e]
  dsimp only
  rw [hz]
  constructor
  · intro v hv
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (shifts_spec i.isLt (bound i)).1 v hv
  intro i
  have calcScore (c : ℕ) (hc : c ≤ n) :
      (bordaScore (n + 1) ((List.ofFn e).flatMap (shifts n)) c : ℤ) =
        (∑ j, (((n - t j) + (t j - n) : ℕ) : ℤ) * n) +
        (∑ j, if c = j.val then (n : ℤ) - t j else 0) +
        (∑ j, if c = n then (t j : ℤ) - n else 0) := by
    have decomp : bordaScore (n + 1) ((List.ofFn e).flatMap (shifts n)) c =
        ∑ j, bordaScore (n + 1) (shifts n (e j)) c := by
      simp only [bordaScore, score, List.flatMap_def, List.map_flatten, List.sum_flatten,
        List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [decomp, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (shifts_spec j.isLt (bound j)).2 c hc
  have h₁ := calcScore i i.isLt.le
  have h₂ := calcScore n le_rfl
  have hn (j : Fin n) : n ≠ j.val := j.isLt.ne'
  simp only [← Fin.ext_iff, i.isLt.ne, hn, ite_false, ite_true, Finset.sum_ite_eq,
    Finset.mem_univ, Finset.sum_const_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum] at h₁ h₂
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hs
  push_cast at hcast
  omega

private theorem realize {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ w, IsVote (n + 1) w ∧ points (bordaVector (n + 1)) w n = n ∧
      ∀ i : Fin n, points (bordaVector (n + 1)) w i = (σ i).val := by
  let r := List.ofFn (fun i => (σ.symm i).val)
  have hp : r.Perm (List.range n) := by
    have eq : List.ofFn (fun i : Fin n => i.val) = List.range n := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      simp
    rw [← eq]
    exact Equiv.Perm.ofFn_comp_perm σ.symm Fin.val
  have hv : IsVote (n + 1) (r ++ [n]) := by
    unfold IsVote
    rw [List.range_succ]
    exact hp.append_right _
  refine ⟨_, (List.reverse_perm _).trans hv, ?_, fun i => ?_⟩
  · rw [reverse_points hv le_rfl, List.idxOf_append_of_notMem]
    · simp [r]
    · simp [hp.mem_iff]
  rw [reverse_points hv i.isLt.le, List.idxOf_append_of_mem (hp.mem_iff.mpr
    (List.mem_range.mpr i.isLt))]
  have h : (σ i).val < r.length := by simp [r]
  have hi := (hp.nodup_iff.mpr List.nodup_range).idxOf_getElem _ h
  simpa [r] using hi

private theorem scores {n : ℕ} {v : Vote} (hv : IsVote (n + 1) v) :
    (∑ i : Fin n, points (bordaVector (n + 1)) v i) + points (bordaVector (n + 1)) v n =
      ∑ i : Fin (n + 1), i.val := by
  let s (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨points (bordaVector (n + 1)) v i, by have := point_eq hv (Nat.le_of_lt_succ i.isLt); omega⟩
  have hi : Function.Injective s := by
    intro i j h
    have hi := point_eq hv (Nat.le_of_lt_succ i.isLt)
    have hj := point_eq hv (Nat.le_of_lt_succ j.isLt)
    have he : points (bordaVector (n + 1)) v i = points (bordaVector (n + 1)) v j :=
      congrArg Fin.val h
    exact Fin.ext ((List.idxOf_inj (hv.mem_iff.mpr (List.mem_range.mpr i.isLt))).mp (by omega))
  let σ := Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hi, rfl⟩)
  have he := σ.sum_comp Fin.val
  rw [Fin.sum_univ_castSucc] at he
  exact he

private theorem restrict {n : ℕ} {v : Vote} (hv : IsVote (n + 1) v)
    (hn : points (bordaVector (n + 1)) v n = n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (σ i).val = points (bordaVector (n + 1)) v i := by
  have hi (i : Fin n) (j : ℕ) (hj : j ≤ n)
      (he : points (bordaVector (n + 1)) v i = points (bordaVector (n + 1)) v j) : i.val = j := by
    have := point_eq hv i.isLt.le
    have := point_eq hv hj
    exact (List.idxOf_inj (hv.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_of_le i.isLt.le)))).mp
      (by omega)
  let s (i : Fin n) : Fin n := ⟨points (bordaVector (n + 1)) v i, by
    have h := point_eq hv i.isLt.le
    exact lt_of_le_of_ne (by omega) (fun he => i.isLt.ne (hi i n le_rfl (he.trans hn.symm)))⟩
  have hs : Function.Injective s := fun i j h =>
    Fin.ext (hi i j j.isLt.le (congrArg Fin.val h))
  exact ⟨Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hs, rfl⟩),
    fun _ => rfl⟩

-- A tie at the top is enough. Conservation of points makes every allowance tight,
-- even though neither manipulator is required in advance to put the favorite first.
private theorem election_iff {n : ℕ} (t : Fin n → ℕ) (hs : (∑ i, t i) + n = n * n) :
    WellFormed (election (List.ofFn t)) ∧ BordaManipulationFeasible (election (List.ofFn t)) ↔
      ∃ u v : Equiv.Perm (Fin n), ∀ i, (u i).val + n = (v i).val + t i + 1 := by
  simp only [WellFormed, BordaManipulationFeasible, election, List.length_ofFn]
  let V := (List.ofFn t).zipIdx.flatMap (shifts n)
  let s (w : Vote) := points (bordaVector (n + 1)) w
  have hV := honest t hs
  have add (w z : Vote) (c : ℕ) : bordaScore (n + 1) (V ++ [w, z]) c =
      bordaScore (n + 1) V c + (s w c + s z c) := by
    simp only [bordaScore, score, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, one_mul, add_zero, s]
  constructor
  · rintro ⟨_, w, z, hw, hz, h⟩
    have aw : s w n ≤ n := Nat.le.intro (point_eq hw le_rfl)
    have az : s z n ≤ n := Nat.le.intro (point_eq hz le_rfl)
    have le (i : Fin n) : s w i + s z i ≤ t i := by
      have h₁ := h i (Nat.lt_succ_of_le i.isLt.le)
      rw [add, add] at h₁
      have h₂ : bordaScore (n + 1) V i + t i = bordaScore (n + 1) V n + n + n := hV.2 i
      omega
    have total : (∑ i : Fin n, (s w i + s z i)) + s w n + s z n = n * n + n := by
      rw [Finset.sum_add_distrib, show ∀ a b c d : ℕ, a + b + c + d = a + c + (b + d) from
        fun a b c d => by omega]
      unfold s
      rw [scores hw, scores hz, Fin.sum_univ_eq_sum_range (fun i => i), ← Nat.mul_two,
        Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.add_mul, one_mul]
    have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
    have tight := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => le i)).mp
      (by omega)
    obtain ⟨u, hu⟩ := restrict hw (show s w n = n by omega)
    obtain ⟨v, hv⟩ := restrict hz (show s z n = n by omega)
    refine ⟨u, v.trans Fin.revPerm, fun i => ?_⟩
    have hi := tight i (Finset.mem_univ _)
    unfold s at hi
    have hlt := (v i).isLt
    rw [hv] at hlt
    rw [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, hu, hv]
    omega
  · rintro ⟨u, v, he⟩
    obtain ⟨w, hw, hw', hw''⟩ := realize u
    obtain ⟨z, hz, hz', hz''⟩ := realize (v.trans Fin.revPerm)
    refine ⟨⟨hV.1, Nat.lt_succ_self _⟩, w, z, hw, hz, ?_⟩
    intro d hd
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hd'
    · exact le_rfl
    let i : Fin n := ⟨d, hd'⟩
    rw [add, add]
    unfold s
    rw [hw', hz', hw'' i, hz'' i, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have h₁ : bordaScore (n + 1) V d + t i = bordaScore (n + 1) V n + n + n := hV.2 i
    have := he i
    omega

-- Fill the unused scores identically on the first ballot and the reversed second ballot.
private theorem fill {X : Type} [Fintype X] {n z : ℕ} (h : Fintype.card X + z = n)
    (u v : X → Fin n) (hu : Function.Injective u) (hv : Function.Injective v)
    (hsub : Set.range u ⊆ Set.range v) :
    ∃ U V : X ⊕ Fin z ≃ Fin n, (∀ i, U (.inl i) = u i) ∧ (∀ i, V (.inl i) = v i) ∧
      ∀ j, U (.inr j) = V (.inr j) := by
  classical
  let e := Equiv.ofInjective u hu
  let f := Equiv.ofInjective v hv
  have he := Fintype.card_congr e
  have hf := Fintype.card_congr f
  have eq := Set.eq_of_subset_of_card_le hsub (hf.symm.trans he).le
  let g : Fin z ≃ ↥(Set.range u)ᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_fin]
    omega)
  let f' := f.trans (Equiv.subtypeEquivRight (p := (· ∈ Set.range v))
    (q := (· ∈ Set.range u)) (fun _ => by rw [eq]))
  let close (a : X ≃ Set.range u) := (a.sumCongr g).trans (Equiv.sumCompl (· ∈ Set.range u))
  exact ⟨close e, close f', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private abbrev Rivals (k p z : ℕ) := (Fin k ⊕ Fin p) ⊕ Fin z

-- In bin r, give each item the two endpoints of its interval in the r-th residue class.
-- The extra rival for r pairs the last endpoint back with the first one.
private theorem place {k p z B n : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 0 < a i)
    (hn : n = p * B + p) (hc : k + p + z = n) (bin : Fin k → Fin p)
    (hs : ∀ r, ∑ i with bin i = r, a i = B) :
    ∃ u v : Rivals k p z ≃ Fin n,
      (∀ i, (u (.inl (.inl i))).val = (v (.inl (.inl i))).val + p * a i) ∧
      (∀ r, (v (.inl (.inr r))).val = (u (.inl (.inr r))).val + p * B) ∧
      ∀ j, u (.inr j) = v (.inr j) := by
  let pre (r : Fin p) (i : ℕ) := Finset.univ.filter fun j => bin j = r ∧ j.val < i
  let start (i : Fin k) := ∑ j ∈ pre (bin i) i, a j
  let stop (i : Fin k) := start i + a i
  have step (i : Fin k) : stop i = ∑ j ∈ pre (bin i) (i.val + 1), a j := by
    have eq : pre (bin i) (i.val + 1) = insert i (pre (bin i) i) := by
      ext j
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : j = i
      · simp [h]
      · have hne := mt Fin.ext h
        simp only [h, false_or]
        omega
    rw [eq, Finset.sum_insert (by simp [pre]), add_comm]
  have upper (i : Fin k) : stop i ≤ B := by
    rw [step, ← hs (bin i)]
    exact Finset.sum_le_sum_of_subset (fun j h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩)
  have lt (i : Fin k) : start i < stop i := Nat.lt_add_of_pos_right (ha i)
  have sep {i j : Fin k} (h : bin i = bin j) (hij : i < j) : stop i ≤ start j := by
    rw [step, h]
    refine Finset.sum_le_sum_of_subset ?_
    intro x hx
    obtain ⟨hx, hx', hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, hx', by omega⟩
  let code (r : Fin p) (x : ℕ) (hx : x ≤ B) : Fin n :=
    ⟨r.val + p * x, by have := Nat.mul_le_mul_left p hx; omega⟩
  have inj {r s : Fin p} {x y : ℕ} (h : r.val + p * x = s.val + p * y) :
      r = s ∧ x = y := by
    have hr := congrArg (· % p) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at hr
    exact ⟨Fin.ext hr, Nat.mul_left_cancel (by omega : 0 < p) (by omega)⟩
  let u : Fin k ⊕ Fin p → Fin n := Sum.elim (fun i => code (bin i) (stop i) (upper i))
    (fun r => code r 0 (Nat.zero_le _))
  let v : Fin k ⊕ Fin p → Fin n := Sum.elim
    (fun i => code (bin i) (start i) ((lt i).le.trans (upper i))) (fun r => code r B le_rfl)
  have hu : Function.Injective u := by
    rintro (i | r) (j | s) h <;> obtain ⟨hr, hx⟩ := inj (congrArg Fin.val h)
    · have := lt i
      have := lt j
      rcases lt_trichotomy i j with h' | h' | h'
      · have := sep hr h'; omega
      · rw [h']
      · have := sep hr.symm h'; omega
    · have := lt i; omega
    · have := lt j; omega
    · rw [hr]
  have hv : Function.Injective v := by
    rintro (i | r) (j | s) h <;> obtain ⟨hr, hx⟩ := inj (congrArg Fin.val h)
    · have := lt i
      have := lt j
      rcases lt_trichotomy i j with h' | h' | h'
      · have := sep hr h'; omega
      · rw [h']
      · have := sep hr.symm h'; omega
    · have := lt i; have := upper i; omega
    · have := lt j; have := upper j; omega
    · rw [hr]
  have ends (r : Fin p) (b : ℕ) :
      ∃ j, (v j).val = r.val + p * ∑ i ∈ pre r b, a i := by
    let rest := Finset.univ.filter fun j => bin j = r ∧ b ≤ j.val
    by_cases h : rest.Nonempty
    · obtain ⟨j, hj, hmin⟩ := rest.exists_min_image Fin.val h
      obtain ⟨_, hr, hb⟩ := Finset.mem_filter.mp hj
      have eq : pre r b = pre (bin j) j := by
        rw [hr]
        ext i
        simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun hi => ⟨hi.1, by omega⟩
        · rintro ⟨hi, hi'⟩
          exact ⟨hi, lt_of_not_ge fun hge => hi'.not_ge
            (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hge⟩))⟩
      refine ⟨.inl j, ?_⟩
      change (bin j).val + p * start j = _
      rw [eq, ← hr]
    · have eq : pre r b = Finset.univ.filter fun i => bin i = r := by
        ext i
        simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact fun hi => lt_of_not_ge fun hge => h ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hi, hge⟩⟩
      rw [eq, hs]
      exact ⟨.inr r, rfl⟩
  have sub : Set.range u ⊆ Set.range v := by
    rintro _ ⟨i | r, rfl⟩
    · obtain ⟨j, hj⟩ := ends (bin i) (i.val + 1)
      rw [← step] at hj
      exact ⟨j, Fin.ext hj⟩
    · obtain ⟨j, hj⟩ := ends r 0
      have eq : pre r 0 = ∅ := by ext; simp [pre]
      rw [eq, Finset.sum_empty] at hj
      exact ⟨j, Fin.ext hj⟩
  obtain ⟨U, V, hU, hV, pad⟩ := fill (z := z) (by simpa using hc) u v hu hv sub
  refine ⟨U, V, fun i => ?_, fun r => ?_, pad⟩
  · rw [hU, hV]
    change (bin i).val + p * (start i + a i) = (bin i).val + p * start i + p * a i
    rw [Nat.mul_add, Nat.add_assoc]
  · rw [hU, hV]
    simp [u, v, code]

-- Each low rival takes a different one of the bottom p scores. In each residue class
-- exactly one such rival accounts for a loss of p * B. All other gains must offset it.
private theorem recover {k p z B n : ℕ} (a : Fin k → ℕ) (hp : 0 < p) (hn : n = p * B + p)
    (u v : Rivals k p z ≃ Fin n)
    (hi : ∀ i, (u (.inl (.inl i))).val = (v (.inl (.inl i))).val + p * a i)
    (hl : ∀ r, (v (.inl (.inr r))).val = (u (.inl (.inr r))).val + p * B)
    (hz : ∀ j, u (.inr j) = v (.inr j)) :
    ∃ bin : Fin k → Fin p, ∀ r, ∑ i with bin i = r, a i = B := by
  let bin (i : Fin k) : Fin p := ⟨(v (.inl (.inl i))).val % p, Nat.mod_lt _ hp⟩
  have low (r : Fin p) : (u (.inl (.inr r))).val < p := by
    have := hl r
    have := (v (.inl (.inr r))).isLt
    omega
  let first (r : Fin p) : Fin p := ⟨_, low r⟩
  have hfirst : Function.Injective first := by
    intro r s h
    have h' := congrArg Fin.val h
    exact Sum.inr.inj (Sum.inl.inj (u.injective (Fin.ext h')))
  let e := Equiv.ofBijective first ((Fintype.bijective_iff_injective_and_card first).mpr
    ⟨hfirst, rfl⟩)
  refine ⟨bin, fun r => ?_⟩
  let f (x : Fin n) := if x.val % p = r.val then x.val else 0
  have items (i : Fin k) : f (u (.inl (.inl i))) =
      f (v (.inl (.inl i))) + p * (if bin i = r then a i else 0) := by
    simp only [f, hi, Nat.add_mul_mod_self_left, Fin.ext_iff, bin]
    split <;> simp
  have lows (j : Fin p) : f (v (.inl (.inr j))) =
      f (u (.inl (.inr j))) + (if e j = r then p * B else 0) := by
    have he : (e j).val = (u (.inl (.inr j))).val := rfl
    simp only [f, hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low j), Fin.ext_iff, he]
    split <;> simp
  have hsum := (u.sum_comp f).trans (v.sum_comp f).symm
  have one : (∑ j, if e j = r then p * B else 0) = p * B := by
    rw [e.sum_comp (fun j => if j = r then p * B else 0)]
    simp
  simp only [Rivals, Fintype.sum_sum_type, items, lows, hz, Finset.sum_add_distrib, one,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_filter]
  exact Nat.mul_left_cancel hp (by omega)

-- Replacing an item w by 5w + 1 makes each bin contain at least four items, by
-- reduction modulo five. Since there are only 4p items, every bin has exactly four.
private theorem pack_iff {p B : ℕ} (ws : List ℕ) (hlen : ws.length = 4 * p) :
    ExactFourBin p B ws ↔ ∃ bin : Fin ws.length → Fin p,
      ∀ r, ∑ i with bin i = r, (5 * ws.get i + 1) = 5 * B + 4 := by
  have eq (bin : Fin ws.length → Fin p) (r : Fin p) :
      (∑ i with bin i = r, (5 * ws.get i + 1)) =
        5 * (∑ i with bin i = r, ws.get i) + (Finset.univ.filter fun i => bin i = r).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨bin, hc, hs⟩
    exact ⟨bin, fun r => by rw [eq, hc, hs]⟩
  rintro ⟨bin, hs⟩
  simp only [eq] at hs
  have le (r : Fin p) : 4 ≤ (Finset.univ.filter fun i => bin i = r).card := by
    have := hs r
    omega
  have card : (∑ r, (Finset.univ.filter fun i => bin i = r).card) = ∑ _ : Fin p, 4 := by
    simpa [hlen, mul_comm] using Finset.sum_fiberwise Finset.univ bin (fun _ => (1 : ℕ))
  have hc (r : Fin p) := (Finset.sum_eq_sum_iff_of_le (fun i _ => le i)).mp card.symm r
    (Finset.mem_univ r)
  exact ⟨bin, fun r => (hc r).symm, fun r => by have := hs r; have := hc r; omega⟩

private def allowances (p B : ℕ) (ws : List ℕ) : List ℕ :=
  let n := p * (5 * B + 4) + p
  ws.map (fun w => n - 1 + p * (5 * w + 1)) ++ List.replicate p (p - 1) ++
    List.replicate (p * (5 * B)) (n - 1)

private theorem allowances_iff {p B : ℕ} (hp : 0 < p) (ws : List ℕ)
    (hlen : ws.length = 4 * p) (hsum : ws.sum = p * B) :
    WellFormed (election (allowances p B ws)) ∧
      BordaManipulationFeasible (election (allowances p B ws)) ↔ ExactFourBin p B ws := by
  let z := p * (5 * B)
  let n := ws.length + p + z
  let C := 5 * B + 4
  let a (i : Fin ws.length) := 5 * ws.get i + 1
  have hn : n = p * C + p := by dsimp [n, z, C]; rw [hlen]; ring
  have hn' : 0 < n := by omega
  let e : Rivals ws.length p z ≃ Fin n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let t : Fin n → ℕ :=
    (Sum.elim (Sum.elim (fun i => n - 1 + p * a i) (fun _ => p - 1)) (fun _ => n - 1)) ∘ e.symm
  have item (i) : t (e (.inl (.inl i))) = n - 1 + p * a i := by simp [t]
  have low (r) : t (e (.inl (.inr r))) = p - 1 := by simp [t]
  have pad (j) : t (e (.inr j)) = n - 1 := by simp [t]
  have ht : allowances p B ws = List.ofFn t := by
    unfold allowances
    dsimp only
    rw [show p * (5 * B + 4) + p = n from hn.symm, List.ofFn_add, List.ofFn_add]
    congr 2
    · refine (congrArg (List.map (fun w => n - 1 + p * (5 * w + 1)))
        (List.ofFn_get ws).symm).trans ?_
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => (item i).symm)
    · exact (List.ofFn_const p (p - 1)).symm.trans (congrArg List.ofFn (funext fun r =>
        (low r).symm))
    · exact (List.ofFn_const z (n - 1)).symm.trans (congrArg List.ofFn (funext fun j =>
        (pad j).symm))
  have ha : (∑ i, a i) = p * C := by
    have h : (∑ i, ws.get i) = ws.sum := by rw [← List.sum_ofFn, List.ofFn_get]
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum, h, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hlen, C]
    ring
  have hs : (∑ i, t i) + n = n * n := by
    rw [← e.sum_comp]
    simp only [Rivals, Fintype.sum_sum_type, item, low, pad, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h₁ : n - 1 + 1 = n := by omega
    have h₂ : p - 1 + 1 = p := by omega
    have h₃ : ws.length + p + z = n := rfl
    nlinarith [congrArg (fun x => (ws.length + z) * x) h₁,
      congrArg (fun x => p * x) h₂, congrArg (fun x => p * x) hn]
  rw [ht, election_iff t hs, pack_iff ws hlen]
  constructor
  · rintro ⟨u, v, h⟩
    apply recover a hp hn (e.trans u) (e.trans v)
    · intro i
      have hi := h (e (.inl (.inl i)))
      rw [item] at hi
      simp only [Equiv.trans_apply]
      omega
    · intro r
      have hr := h (e (.inl (.inr r)))
      rw [low] at hr
      simp only [Equiv.trans_apply]
      omega
    · intro j
      have hj := h (e (.inr j))
      rw [pad] at hj
      simp only [Equiv.trans_apply, Fin.ext_iff]
      omega
  · rintro ⟨bin, hb⟩
    obtain ⟨u, v, hi, hl, hz⟩ := place (z := z) a (fun i => Nat.succ_pos _) hn rfl bin hb
    refine ⟨e.symm.trans u, e.symm.trans v, fun d => ?_⟩
    obtain ⟨(i | r) | j, rfl⟩ := e.surjective d
    · rw [item]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hi]
      omega
    · rw [low]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hl]
      omega
    · rw [pad]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hz]
      omega

-- The cap in `shifts` bounds even a malformed binary allowance. For the actual lists
-- each entry is at most their sum, so the cap has no effect (see `honest`).
private theorem poly_repeat {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {k : α → ℕ} {f : α → β} (hk : PolyRaw (fun x => List.range (k x))) (hf : PolyRaw f) :
    PolyRaw (fun x => List.replicate (k x) (f x)) := by
  refine (PolyRaw.listMap (f := fun x _ => f x) hk (PolyRaw.fst.comp hf)).congr ?_
  intro x
  rw [List.map_const', List.length_range]

private theorem poly_rest : PolyRaw (fun x : List ℕ × ℕ => (List.range x.1.length).erase x.2) := by
  have h : PolyRaw (fun x : List ℕ × ℕ => (List.range x.1.length).flatMap fun i =>
      if i = x.2 then [] else [i]) := by
    refine PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.rangeLength) ?_
    simpa only [decide_eq_true_eq] using
      (((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq).ite
        PolyRaw.nil PolyRaw.snd.singleton : PolyRaw (fun y : (List ℕ × ℕ) × ℕ =>
          if decide (y.2 = y.1.2) then [] else [y.2]))
  refine h.congr fun x => ?_
  rw [List.nodup_range.erase_eq_filter]
  induction List.range x.1.length with
  | nil => rfl
  | cons i l ih => by_cases hi : i = x.2 <;> simp [hi, ih]

private theorem poly_reverse : PolyRaw (fun l : List ℕ => l.reverse) := by
  have h : PolyRaw (fun l : List ℕ => (List.range l.length).flatMap fun i =>
      (l.drop (l.length - (i + 1))).take 1) :=
    PolyRaw.listFlatMap PolyRaw.rangeLength ((PolyRaw.fst.pair
      ((PolyRaw.fst.comp PolyRaw.length).natSub (PolyRaw.snd.comp PolyRaw.succ))).comp
        PolyRaw.dropTakeOne)
  refine h.congr fun l => ?_
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ, List.flatMap_append, List.reverse_cons, ← ih]
    congr 1
    · apply List.flatMap_congr
      intro i hi
      have := List.mem_range.mp hi
      rw [show l.length + 1 - (i + 1) = l.length - (i + 1) + 1 by omega]
      rfl
    · simp

private theorem poly_election : PolyRaw election := by
  let A := List ℕ × ℕ × ℕ
  have n : PolyRaw (fun x : A => x.1.length) := PolyRaw.fst.comp PolyRaw.length
  have t : PolyRaw (fun x : A => x.2.1) := PolyRaw.snd_fst
  have i : PolyRaw (fun x : A => x.2.2) := PolyRaw.snd_snd
  have r := (PolyRaw.fst.pair i).comp poly_rest
  have k := (n.natMul n).natAdd n
  have d := (n.natSub t).natAdd (t.natSub n)
  have cnt := (k.natSub (k.natSub d)).range (Polynomial.X * Polynomial.X + Polynomial.X) (by
    rintro ⟨l, e⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    have hl : l.length ≤ (bitEncode (l, e)).length := by
      rw [PolyRaw.encode_pair, List.length_append, length_delimit]
      have := PolyRaw.length_le_encode_list l
      omega
    apply le_trans (Nat.sub_le _ _)
    exact Nat.add_le_add (Nat.mul_le_mul hl hl) hl)
  have order := ((t.pair n).comp PolyRaw.natLt).ite (i.pair n) (n.pair i)
  have a := order.comp PolyRaw.fst
  have b := order.comp PolyRaw.snd
  have votes := PolyRaw.cons (a.cons (b.cons r)) (((b.cons (a.cons r)).comp poly_reverse).singleton)
  refine PolyRaw.pair (PolyRaw.length.natAdd (PolyRaw.const 1)) (PolyRaw.pair
    (PolyRaw.listFlatMapIdx (f := fun l => shifts l.length) PolyRaw.id ?_) PolyRaw.length)
  exact ((poly_repeat cnt votes).comp PolyRaw.flatten).congr fun x => by
    simp only [shifts, transfer, Nat.sub_sub_eq_min, decide_eq_true_eq]

-- Compute the coordinate counts needed for the public four-item packing lemmas.
section

open Finset

private abbrev Triple := ℕ × ℕ × ℕ

-- Sum by consecutive blocks, in the order used to index the matching coordinates.
private theorem block_sum (f : ℕ → ℕ) (m n : ℕ) :
    (∑ e ∈ range m, ∑ v ∈ range n, f (e * n + v)) = ∑ i ∈ range (m * n), f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem cyclic_sum (m : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, f ((e + 1) % m)) = ∑ e ∈ range m, f e := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    exact congrArg (· + f 0) (sum_congr rfl fun i hi => by
      rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))])

private def edgePort (b c u v w : ℕ) : ℕ × ℕ :=
  if w = u then (b, b + c) else if w = v then (b + 1, b + c)
  else (b + 3 + dummyRank u v w, b + 3 + dummyRank u v w)

-- Delete the two endpoints and reindex the remaining vertices by their rank.
private theorem port_sum {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (b c : ℕ) (f g : ℕ → ℕ) :
    (∑ w ∈ range n, (f (edgePort b c u v w).1 + g (edgePort b c u v w).2)) =
      f b + f (b + 1) + 2 * g (b + c) +
        ∑ d ∈ range (n - 2), (f (b + 3 + d) + g (b + 3 + d)) := by
  let s := ((range n).erase u).erase v
  have hu' := mem_range.mpr hu
  have hv' : v ∈ (range n).erase u := mem_erase.mpr ⟨hne.symm, mem_range.mpr hv⟩
  have mem (i : ℕ) : i ∈ s ↔ i ≠ v ∧ i ≠ u ∧ i < n := by simp [s]
  have hinj : Set.InjOn (dummyRank u v) s := by
    intro i hi j hj h
    rw [Finset.mem_coe, mem] at hi hj
    unfold dummyRank at h
    split_ifs at h <;> omega
  have img : s.image (dummyRank u v) = range (n - 2) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rw [mem] at hj
      rw [mem_range]
      unfold dummyRank
      split_ifs <;> omega
    · rw [card_range, card_image_of_injOn hinj]
      simp only [s, card_erase_of_mem hv', card_erase_of_mem hu', card_range]
      omega
  rw [← sum_erase_add _ _ hu', ← sum_erase_add _ _ hv', ← img, sum_image hinj]
  have rest : (∑ w ∈ s, (f (edgePort b c u v w).1 + g (edgePort b c u v w).2)) =
      ∑ w ∈ s, (f (b + 3 + dummyRank u v w) + g (b + 3 + dummyRank u v w)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem] at hi
    simp [edgePort, hi.1, hi.2.1]
  rw [rest]
  simp only [edgePort, hne.symm, ↓reduceIte]
  omega

private theorem port_block {n u v : ℕ} (hn : 3 ≤ n) (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (b : ℕ) (f g : ℕ → ℕ) :
    (∑ c ∈ range 3, (f (b + 2) + g (b + c) +
      ∑ w ∈ range n, (f (edgePort b c u v w).1 + g (edgePort b c u v w).2))) =
      3 * ∑ w ∈ range (n + 1), (f (b + w) + g (b + w)) := by
  rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add]
  simp only [port_sum hu hv hne, sum_range_succ, sum_range_zero, Nat.add_zero, ← Nat.add_assoc]
  omega

private theorem map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset f List.nodup_range]
  congr 1
  ext i
  simp

private theorem grid_sum (n m : ℕ) (f : ℕ → ℕ → Triple) (F : Triple → ℕ) :
    (((List.range n).flatMap fun v => (List.range m).map (f v)).map F).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, F (f v e) := by
  simp only [List.map_flatten, List.map_map, List.flatMap_def, List.sum_flatten,
    Function.comp_def, map_sum]
  rw [sum_comm]

private def grid (n e v c : ℕ) := 3 * (e * n + v) + c

private def corner (n m e : ℕ) := 3 * n * m + e * (n + 1)

private def edgeTotal (n b c : ℕ) (uv : ℕ × ℕ) (f g : ℕ → ℕ) :=
  f (b + 2) + g (b + c) + ∑ w ∈ range n,
    (f (edgePort b c uv.1 uv.2 w).1 + g (edgePort b c uv.1 uv.2 w).2)

private theorem color_sum (n c : ℕ) (es : List (ℕ × ℕ)) (f g h : ℕ → ℕ) :
    let m := es.length
    let F (t : Triple) := f t.1 + g t.2.1 + h t.2.2
    let U (x : ℕ) := f x + g x + h x
    ((freeTriples n m c).map F).sum + ((passTriples n m c).map F).sum +
      ((absorbTriples n m c).map F).sum + ((portTriples n es c).map F).sum =
      2 * (∑ e ∈ range m, ∑ v ∈ range n, U (grid n e v c)) +
      ∑ e ∈ range m, (edgeTotal n (corner n m e) c (es.getD e (0, 0)) f g +
        ∑ v ∈ range (n + 1), h (corner n m e + v)) := by
  intro m F U
  have hp : ((portTriples n es c).map F).sum = ∑ e ∈ range m, ∑ w ∈ range n,
      (f (edgePort (corner n m e) c (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 w).1 +
        g (edgePort (corner n m e) c (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 w).2 +
          h (grid n e w c)) := by
    unfold portTriples
    rw [grid_sum]
    refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => ?_
    dsimp only [F, edgePort, corner, grid, m]
    split_ifs <;> rfl
  have rot := cyclic_sum m (fun e => ∑ v ∈ range n, g (grid n e v c))
  rw [hp, passTriples, grid_sum, absorbTriples, grid_sum, freeTriples, List.map_map, map_sum]
  simp only [Function.comp_def, U, F, grid, edgeTotal, corner, sum_add_distrib] at rot ⊢
  simp only [sum_range_succ (fun v => h (_ + v)), sum_add_distrib]
  omega

-- A single identity computes all three marginal distributions: every grid label occurs
-- twice per coordinate and every label in an edge block occurs three times.
private theorem marginal_sum (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    let m := es.length
    let F (t : Triple) := f t.1 + g t.2.1 + h t.2.2
    let U (x : ℕ) := f x + g x + h x
    ((colorTriples n es).map F).sum + (∑ x ∈ range (3 * n * m), U x) =
      3 * ∑ x ∈ range ((4 * n + 1) * m), U x := by
  intro m F U
  let cut := 3 * n * m
  let body (c : ℕ) := ((freeTriples n m c).map F).sum + ((passTriples n m c).map F).sum +
    ((absorbTriples n m c).map F).sum + ((portTriples n es c).map F).sum
  have sumBody : ((colorTriples n es).map F).sum = ∑ c ∈ range 3, body c := by
    simp only [body, colorTriples, List.map_append, List.sum_append, sum_range_succ,
      sum_range_zero, m]
    omega
  have gridEq : (∑ c ∈ range 3, ∑ e ∈ range m, ∑ v ∈ range n, U (grid n e v c)) =
      ∑ x ∈ range cut, U x := by
    rw [sum_comm, show cut = m * n * 3 by dsimp [cut]; ring, ← block_sum, ← block_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_comm]
    simp only [grid, Nat.mul_comm 3]
  have edgeEq (e : ℕ) (he' : e ∈ range m) :
      (∑ c ∈ range 3, (edgeTotal n (corner n m e) c (es.getD e (0, 0)) f g +
        ∑ v ∈ range (n + 1), h (corner n m e + v))) =
        3 * ∑ v ∈ range (n + 1), U (cut + (e * (n + 1) + v)) := by
    have hei : e < es.length := mem_range.mp he'
    have hgood := he _ (List.getElem_mem hei)
    rw [List.getD_eq_getElem _ _ hei, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    unfold edgeTotal
    rw [port_block hn hgood.1 hgood.2.1 hgood.2.2, ← Nat.mul_add, ← sum_add_distrib]
    simp only [U, corner, cut, Nat.add_assoc]
  rw [sumBody]
  have rewriteBody (c : ℕ) : body c =
      2 * (∑ e ∈ range m, ∑ v ∈ range n, U (grid n e v c)) +
      ∑ e ∈ range m, (edgeTotal n (corner n m e) c (es.getD e (0, 0)) f g +
        ∑ v ∈ range (n + 1), h (corner n m e + v)) := color_sum n c es f g h
  simp_rw [rewriteBody]
  rw [sum_add_distrib, ← Finset.mul_sum, gridEq, sum_comm, sum_congr rfl edgeEq,
    ← Finset.mul_sum, block_sum (fun x => U (cut + x)),
    show (4 * n + 1) * m = cut + m * (n + 1) by dsimp [cut]; ring,
    sum_range_add]
  dsimp only [cut]
  omega

private theorem coordinate_counts (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let q := (4 * n + 1) * es.length
    let cut := 3 * n * es.length
    let ts := colorTriples n es
    let count (f : Triple → ℕ) := (∀ t ∈ ts, f t < q) ∧
      ∀ i < q, (ts.filter (fun t => decide (f t = i))).length = if i < cut then 2 else 3
    count Prod.fst ∧ count (fun t => t.2.1) ∧ count (fun t => t.2.2) := by
  intro q cut ts count
  let d (i j : ℕ) := if j = i then 1 else 0
  have result (f : Triple → ℕ) (h : ∀ i,
      (ts.map (fun t => d i (f t))).sum + (∑ x ∈ range cut, d i x) =
        3 * ∑ x ∈ range q, d i x) : count f := by
    have eq (i : ℕ) (l : List Triple) : (l.map (fun t => d i (f t))).sum =
        (l.filter fun t => decide (f t = i)).length := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        by_cases h : f x = i <;> simp [h, d, add_comm]
    simp only [eq, d, sum_ite_eq', mem_range] at h
    constructor
    · intro t ht
      have hpos : 0 < (ts.filter fun x => decide (f x = f t)).length :=
        List.length_filter_pos_iff.mpr ⟨t, ht, by simp⟩
      specialize h (f t)
      split_ifs at h <;> omega
    · intro i hi
      specialize h i
      split_ifs at h ⊢ <;> omega
  refine ⟨result _ (fun i => ?_), result _ (fun i => ?_), result _ (fun i => ?_)⟩
  · simpa only [Nat.add_zero] using marginal_sum n es hn he (d i) (fun _ => 0) (fun _ => 0)
  · simpa only [Nat.zero_add, Nat.add_zero] using
      marginal_sum n es hn he (fun _ => 0) (d i) (fun _ => 0)
  · simpa only [Nat.zero_add] using marginal_sum n es hn he (fun _ => 0) (fun _ => 0) (d i)

private theorem triple_count (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  simp only [colorTriples, freeTriples, passTriples, absorbTriples, portTriples, List.length_append,
    List.length_map, List.length_flatMap, List.map_const', List.length_range, List.sum_replicate,
    smul_eq_mul]
  ring

end

-- As in the exact-cover reduction, keep the vertex count in unary. On a terminator the
-- scan changes state: the first endpoint of each edge needs an extra layer of framing.
private abbrev GraphData := List Bool × List (ℕ × ℕ)
private abbrev Runs := List Bool × List (List Bool × List Bool)

private def frameStep (first bit : Bool) : Bool × List Bool :=
  if bit then (first, List.replicate (if first then 11 else 5) true ++ [false])
  else (!first, if first then [true, false] else [false])

private def frameGraph := StreamScan.scan frameStep (fun _ => [])

private def tally (i : ℕ) := List.replicate i true

private def tallyEdge (e : ℕ × ℕ) := (tally e.1, tally e.2)

private theorem frameGraph_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    frameGraph false (encodeE n es) = bitEncode (tally n, es.map tallyEdge) := by
  have short (k : ℕ) (s : List Bool) : frameGraph false (tally k ++ false :: s) =
      delimit (bitEncode (tally k)) ++ frameGraph true s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show tally (k + 1) = true :: tally k from List.replicate_succ,
        List.cons_append, PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun t => (List.replicate 5 true ++ [false]) ++ t) ih
  have long (u v : ℕ) (s : List Bool) :
      frameGraph true (tally u ++ false :: (tally v ++ false :: s)) =
        delimit (bitEncode (tally u, tally v)) ++ frameGraph true s := by
    rw [PolyRaw.encode_pair]
    induction u with
    | zero => exact congrArg (fun t => [true, false] ++ t) (short v s)
    | succ u ih =>
      rw [show tally (u + 1) = true :: tally u from List.replicate_succ,
        List.cons_append, PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun t => (List.replicate 11 true ++ [false]) ++ t) ih
  rw [encodeE_eq, PolyRaw.encode_pair, ← show tally n = List.replicate n true from rfl, short]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact long e.1 e.2 _

private def readGraph (x : Runs) : GraphData :=
  (x.1, x.2.map fun e => (e.1.length, e.2.length))

private theorem poly_readGraph : PolyRaw readGraph :=
  PolyRaw.pair PolyRaw.fst (PolyRaw.listMap
    (f := fun _ (e : List Bool × List Bool) => (e.1.length, e.2.length)) PolyRaw.snd
    ((PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)))

private def partSize (g : GraphData) := (4 * g.1.length + 1) * g.2.length

private theorem poly_partSize : PolyRaw partSize :=
  (((PolyRaw.const 4).natMul (PolyRaw.fst.comp PolyRaw.length)).comp PolyRaw.succ).natMul
    (PolyRaw.snd.comp PolyRaw.length)

-- The triple table needs only a bounded vertex loop and an indexed pass over the edges.
private theorem poly_triples : PolyRaw (fun g : GraphData => colorTriples g.1.length g.2) := by
  let Row := GraphData × ℕ
  let Cell := Row × (ℕ × ℕ) × ℕ
  have n : PolyRaw (fun g : GraphData => g.1.length) := PolyRaw.fst.comp PolyRaw.length
  have m : PolyRaw (fun g : GraphData => g.2.length) := PolyRaw.snd.comp PolyRaw.length
  have base : PolyRaw (fun p : Row =>
      3 * p.1.1.length * p.1.2.length + p.2 * (p.1.1.length + 1)) :=
    (PolyRaw.fst.comp (((PolyRaw.const 3).natMul n).natMul m)).natAdd
      (PolyRaw.snd.natMul (PolyRaw.fst.comp (n.comp PolyRaw.succ)))
  have free (c : ℕ) : PolyRaw (fun g : GraphData => freeTriples g.1.length g.2.length c) :=
    PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.rangeLength)
      ((base.natAdd (PolyRaw.const 2)).pair
        ((base.natAdd (PolyRaw.const c)).pair (base.natAdd (PolyRaw.fst.comp n))))
  have loop (f : GraphData → ℕ → ℕ → ℕ × ℕ → Triple)
      (hf : PolyRaw (fun x : Cell => f x.1.1 x.1.2 x.2.2 x.2.1)) :
      PolyRaw (fun g => (List.range g.1.length).flatMap fun w =>
        (List.range g.2.length).map fun j => f g w j (g.2.getD j (0, 0))) := by
    have h := PolyRaw.listFlatMap
      (f := fun (g : GraphData) w => g.2.zipIdx.map fun e => f g w e.2 e.1)
      (PolyRaw.fst.comp PolyRaw.rangeLength) (PolyRaw.listMapIdx
        (f := fun p e => f p.1 p.2 e.2 e.1) (PolyRaw.fst.comp PolyRaw.snd) hf)
    refine h.congr fun g => List.flatMap_congr fun w _ => ?_
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hlt : i < g.2.length := by simpa using hi
    simp [List.getElem?_eq_getElem hlt]
  have j : PolyRaw (fun x : Cell => x.2.2) := PolyRaw.snd_snd
  have w : PolyRaw (fun x : Cell => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have g : PolyRaw (fun x : Cell => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have b := (g.pair j).comp base
  have idx {u : Cell → ℕ} (hu : PolyRaw u) (c : ℕ) :=
    ((PolyRaw.const 3).natMul ((hu.natMul (g.comp n)).natAdd w)).natAdd (PolyRaw.const c)
  have pass (c : ℕ) : PolyRaw (fun g : GraphData => passTriples g.1.length g.2.length c) := by
    apply loop (fun g w j _ =>
      let k := 3 * (j * g.1.length + w) + c
      (k, k, 3 * g.1.length * g.2.length + j * (g.1.length + 1) + w))
    exact (idx j c).pair ((idx j c).pair (b.natAdd w))
  have absorb (c : ℕ) : PolyRaw (fun g : GraphData => absorbTriples g.1.length g.2.length c) := by
    apply loop (fun g w j _ =>
      let k := 3 * (j * g.1.length + w) + c
      (k, 3 * (((j + 1) % g.2.length) * g.1.length + w) + c, k))
    have next := ((j.comp PolyRaw.succ).pair (g.comp m)).comp BinaryNatArith.natMod_raw
    exact (idx j c).pair ((idx next c).pair (idx j c))
  have port (c : ℕ) : PolyRaw (fun g : GraphData => portTriples g.1.length g.2 c) := by
    apply loop (fun g w j e =>
      let k := 3 * (j * g.1.length + w) + c
      let B := 3 * g.1.length * g.2.length + j * (g.1.length + 1)
      let d := B + 3 + dummyRank e.1 e.2 w
      if w = e.1 then (B, B + c, k) else if w = e.2 then (B + 1, B + c, k) else (d, d, k))
    have u : PolyRaw (fun x : Cell => x.2.1.1) := PolyRaw.snd_fst.comp PolyRaw.fst
    have v : PolyRaw (fun x : Cell => x.2.1.2) := PolyRaw.snd_fst.comp PolyRaw.snd
    have flag {r : Cell → ℕ} (hr : PolyRaw r) :=
      ((hr.pair w).comp PolyRaw.natLt).ite (PolyRaw.const (1 : ℕ)) (PolyRaw.const 0)
    have d := (b.natAdd (PolyRaw.const 3)).natAdd ((w.natSub (flag u)).natSub (flag v))
    have tail := (b.natAdd (PolyRaw.const c)).pair (idx j c)
    have other := ((w.pair v).comp PolyRaw.natEq).ite ((b.comp PolyRaw.succ).pair tail)
      (d.pair (d.pair (idx j c)))
    simpa only [decide_eq_true_eq, dummyRank] using
      ((w.pair u).comp PolyRaw.natEq).ite (b.pair tail) other
  have three {f : ℕ → GraphData → List Triple} (p : ∀ c, PolyRaw (f c)) :=
    ((p 0).append (p 1)).append (p 2)
  exact (((three free).append (three pass)).append (three absorb)).append (three port)

private def bins (g : GraphData) := (9 * g.1.length + 3) * g.2.length

private theorem poly_value {α : Type} [BitstringEncoding α] {q x y z : α → ℕ}
    (d e : ℕ) (hq : PolyRaw q) (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun g => binVal (q g) d (x g) (y g) (z g) e) := by
  have r := (PolyRaw.const 4).natMul hq
  have nine := PolyRaw.const (α := α) (9 : ℕ)
  simp only [binVal, pow_succ, pow_zero, one_mul]
  exact (((((PolyRaw.const d).natMul (nine.natMul ((r.natMul r).natMul r))).natAdd
    (hx.natMul (nine.natMul (r.natMul r)))).natAdd (hy.natMul (nine.natMul r))).natAdd
      (hz.natMul nine)).natAdd (PolyRaw.const e)

private theorem ranges :
    PolyRaw (fun g => List.range (partSize g)) ∧ PolyRaw (fun g => List.range (bins g)) ∧
    PolyRaw (fun g => List.range (bins g * (5 * binTarget (partSize g)))) := by
  let Q : Polynomial ℕ := (Polynomial.C 4 * Polynomial.X + Polynomial.C 1) * Polynomial.X
  let P : Polynomial ℕ := (Polynomial.C 9 * Polynomial.X + Polynomial.C 3) * Polynomial.X
  let R := Polynomial.C 4 * Q
  let T := Polynomial.C 85 * (Polynomial.C 9 * R ^ 3) + Q * (Polynomial.C 9 * R ^ 2) +
    Q * (Polynomial.C 9 * R) + Q * Polynomial.C 9 + Polynomial.C 5
  have size (g : GraphData) : g.1.length ≤ (bitEncode g).length ∧
      g.2.length ≤ (bitEncode g).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list g.1
    have := PolyRaw.length_le_encode_list g.2
    omega
  have q (g : GraphData) : partSize g ≤ Q.eval (bitEncode g).length := by
    simp only [Q, partSize, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size g).1) _) (size g).2
  have p (g : GraphData) : bins g ≤ P.eval (bitEncode g).length := by
    simp only [P, bins, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (size g).1) _) (size g).2
  have t (g : GraphData) : binTarget (partSize g) ≤ T.eval (bitEncode g).length := by
    have h := q g
    have h' := (Nat.sub_le (partSize g) 1).trans h
    simp only [binTarget, binVal, T, R, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow]
    gcongr
  have pb : PolyRaw bins := (((PolyRaw.const 9).natMul (PolyRaw.fst.comp PolyRaw.length)).natAdd
    (PolyRaw.const 3)).natMul (PolyRaw.snd.comp PolyRaw.length)
  have pt : PolyRaw (fun g => binTarget (partSize g)) := by
    have m := poly_partSize.natSub (PolyRaw.const 1)
    exact poly_value 85 5 poly_partSize m m m
  refine ⟨poly_partSize.range Q q, pb.range P p, (pb.natMul ((PolyRaw.const 5).natMul pt)).range
    (P * (Polynomial.C 5 * T)) (fun g => ?_)⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
    Nat.mul_le_mul (p g) (Nat.mul_le_mul_left 5 (t g))

private theorem poly_items : PolyRaw (fun g : GraphData => colorItems g.1.length g.2) := by
  let cut (g : GraphData) := 3 * g.1.length * g.2.length
  have hc : PolyRaw cut := ((PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.length)).natMul
    (PolyRaw.snd.comp PolyRaw.length)
  have q : PolyRaw (fun x : GraphData × ℕ => partSize x.1) := PolyRaw.fst.comp poly_partSize
  have i := (q.natSub (PolyRaw.const 1)).natSub PolyRaw.snd
  have o := PolyRaw.const (α := GraphData × ℕ) (0 : ℕ)
  have xyz {f h : GraphData × ℕ → ℕ} (hf : PolyRaw f) (hh : PolyRaw h) :
      PolyRaw (fun g => (List.range (partSize g)).flatMap fun j =>
        if j < cut g then [f (g, j), h (g, j)] else [f (g, j), h (g, j), h (g, j)]) := by
    refine PolyRaw.listFlatMap ranges.1 ?_
    have lt := (PolyRaw.snd.pair (PolyRaw.fst.comp hc)).comp PolyRaw.natLt
    exact (lt.ite (hf.cons hh.singleton) (hf.cons (hh.cons hh.singleton))).congr
      (fun x => by simp)
  have hx := xyz (poly_value 1 2 q o o i) (poly_value 1 1 q o o i)
  have hy := xyz (poly_value 4 2 q o i o) (poly_value 4 1 q o i o)
  have hz := xyz (poly_value 16 0 q i o o) (poly_value 16 2 q i o o)
  have ht := PolyRaw.listMap (f := fun g t => binVal (partSize g) 64 t.2.2 t.2.1 t.1 1)
    poly_triples (poly_value 64 1 (PolyRaw.fst.comp poly_partSize)
      (PolyRaw.snd_snd.comp PolyRaw.snd) (PolyRaw.snd_snd.comp PolyRaw.fst) PolyRaw.snd_fst)
  exact ((hx.append hy).append hz).append ht

private def fromGraph (g : GraphData) :=
  election (allowances (bins g) (binTarget (partSize g)) (colorItems g.1.length g.2))

private theorem poly_graph : PolyRaw fromGraph := by
  have p : PolyRaw bins := (ranges.2.1.comp PolyRaw.length).congr fun _ => List.length_range
  have z := (ranges.2.2.comp PolyRaw.length).congr
    (g := fun g => bins g * (5 * binTarget (partSize g))) (fun _ => List.length_range)
  have n := ((z.natAdd (p.natMul (PolyRaw.const 4))).natAdd p).natSub (PolyRaw.const 1)
  have hw := PolyRaw.listMap (f := fun g w =>
    bins g * (5 * binTarget (partSize g)) + bins g * 4 + bins g - 1 + bins g * (5 * w + 1))
    poly_items ((PolyRaw.fst.comp n).natAdd ((PolyRaw.fst.comp p).natMul
      (((PolyRaw.const 5).natMul PolyRaw.snd).natAdd (PolyRaw.const 1))))
  have hl := poly_repeat ranges.2.1 (p.natSub (PolyRaw.const 1))
  have hz := poly_repeat ranges.2.2 n
  exact (((hw.append hl).append hz).comp poly_election).congr fun g => by
    simp only [fromGraph, allowances, Nat.mul_add]

private theorem graph_correct (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = bordaManipulationDec (bitEncode (fromGraph (tally n, es))) := by
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  let ts := colorTriples n es
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  have hc : cut ≤ q := by dsimp [cut, q]; nlinarith
  have hp : 0 < ts.length := by rw [triple_count]; nlinarith
  have hl : ts.length = 3 * q - cut := by
    have h : ts.length + cut = 3 * q := by rw [triple_count]; dsimp [cut, q]; ring
    omega
  obtain ⟨hx, hy, hz⟩ := coordinate_counts n es hn he
  have hw : ThreeDimensionalMatching.WellFormed (q, ts) := fun t ht =>
    ⟨hx.1 t ht, hy.1 t ht, hz.1 t ht⟩
  have hlen := (fourBinItems_length_and_pos q cut ts hq hc hl).1
  have hsum := fourBinItems_sum q cut ts hq hc hl hw hx.2 hy.2 hz.2
  have hpck := threeDM_iff_exactFourBin q cut ts hq hw hx.2 hy.2 hz.2
  have ha := allowances_iff hp _ hlen hsum
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right (fun e h =>
    ⟨(he e h).1, (he e h).2.1⟩), colorable_iff_threeDM n es hn hm he, hpck, ← ha]
  simp only [bordaManipulationDec, bitDecode_bitEncode, decide_eq_true_eq, fromGraph, bins,
    partSize, tally, List.length_replicate, ts, triple_count]
  rfl

/-- **SAT reduces to UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Betzler, Niedermeier and Woeginger (2011), Theorem 3.1;
Davies, Katsirelos, Narodytska and Walsh (2011). -/
public theorem satDec_polyManyOneRed_bordaManipulation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bordaManipulationDec := by
  obtain ⟨f, hf, enc⟩ := poly_readGraph.comp poly_graph
  refine ⟨f ∘ frameGraph false ∘ reduceCol, isPolyTime_reduceCol.comp
    ((StreamScan.polyScan frameStep (fun _ => []) false).comp hf), fun x => ?_⟩
  have correct (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
      (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) = bordaManipulationDec (f (frameGraph false (encodeE n es))) := by
    have read : readGraph (tally n, es.map tallyEdge) = (tally n, es) := by
      simp [readGraph, List.map_map, Function.comp_def, tallyEdge, tally]
    simp only [frameGraph_eq, enc, read]
    exact graph_correct n es hn hm he
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    refine correct _ _ h.three_le ?_ (fun e he => h.em_lt e (List.mem_reverse.mp he))
    rw [List.length_reverse]
    exact List.length_pos_of_mem h.palette.1
  · unfold noCol
    exact correct _ _ (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators
