/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Projection
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.CycleSurgery
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group

/-!
# Inserting an entry into both orders

Let `x` be a nonzero position of a framed permutation, with successive alternating successors
`a`, `b`, and `y`. If `a`, `b`, and `y` are pairwise distinct, inserting a new entry before
position `x` and before the value at `y` in value order increases the odd-cycle count by one.

## References

* [T. Hartman and R. Shamir, *A simpler and faster 1.5-approximation algorithm for sorting
  by transpositions*
(§2.3, Lemmas 5–6)][hartmanShamir2006transpositions].
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- Identify an optional old position with its position after insertion at the given gap. -/
def gap {m : ℕ} (x : Fin m) : Option (Fin m) ≃ Fin (m + 1) :=
  (finSuccEquiv' x.castSucc).symm

private theorem gap_some_val {m : ℕ} (x t : Fin m) :
    (gap x (some t)).val = if t.val < x.val then t.val else t.val + 1 := by
  change ((finSuccEquiv' _).symm (some t)).val = _
  rw [finSuccEquiv'_symm_some]
  split_ifs with ht
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show t.castSucc < x.castSucc from ht), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show x.castSucc ≤ t.castSucc from Nat.le_of_not_gt ht),
      Fin.val_succ]

private theorem rotate_gap {n : ℕ} (x : Fin (n + 2)) (z : Option (Fin (n + 2))) :
    finRotate (n + 3) (gap x z) = gap x ((swap none (some x) * (finRotate (n + 2)).optionCongr)
        z) := by
  cases z with
  | none =>
    change finRotate (n + 3) (gap x none) = gap x (swap none (some x) none)
    rw [swap_apply_left]
    apply Fin.ext
    rw [gap_some_val]
    simp only [gap, finSuccEquiv'_symm_none, coe_finRotate, Fin.ext_iff, Fin.val_last,
      Fin.val_castSucc, lt_irrefl, ↓reduceIte]
    split_ifs <;> omega
  | some t =>
    change finRotate (n + 3) (gap x (some t)) =
      gap x (swap none (some x) (some (finRotate (n + 2) t)))
    by_cases he : finRotate (n + 2) t = x
    · have hv := congrArg Fin.val he
      simp only [coe_finRotate, Fin.ext_iff, Fin.val_last] at hv
      rw [he, swap_apply_right]
      apply Fin.ext
      simp only [coe_finRotate, Fin.ext_iff, Fin.val_last, gap_some_val]
      simp only [gap, finSuccEquiv'_symm_none, Fin.val_castSucc]
      split_ifs at * <;> omega
    · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using he)]
      apply Fin.ext
      have hv : (finRotate (n + 2) t).val ≠ x.val := fun eq => he (Fin.ext eq)
      simp only [coe_finRotate, Fin.ext_iff, Fin.val_last, gap_some_val] at hv ⊢
      split_ifs at * <;> omega

/-- Insert a new position before `x` and a new value before the value at `y`. -/
def insertPerm {m : ℕ} (p : Perm (Fin m)) (x y : Fin m) : Perm (Fin (m + 1)) :=
  ((gap x).symm.trans p.optionCongr).trans (gap (p y))

private theorem insertPerm_apply_gap {m : ℕ} (p : Perm (Fin m)) (x y : Fin m) (z : Option (Fin m)) :
    insertPerm p x y (gap x z) = gap (p y) (p.optionCongr z) := by simp [insertPerm]

/-- The list of values of a permutation of positions. -/
def entries {m : ℕ} (p : Perm (Fin m)) : List ℕ := List.ofFn fun x => (p x).val

private theorem framed_entries {n : ℕ} (p : Perm (Fin (n + 2))) (h0 : p 0 = 0)
    (hl : p (Fin.last (n + 1)) = Fin.last (n + 1)) : Framed n (entries p) := by
  have hlen : (entries p).length = n + 2 := List.length_ofFn
  refine ⟨hlen, ?_, ?_, ?_⟩
  · have iden : (List.ofFn (Fin.val : Fin (n + 2) → ℕ)) = List.range (n + 2) := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp only [List.getElem_ofFn, List.getElem_range]
    exact iden ▸ p.ofFn_comp_perm Fin.val
  · rw [List.getD_eq_getElem _ _ (by omega)]
    change (List.ofFn _)[0] = 0
    rw [List.getElem_ofFn]
    exact congrArg Fin.val h0
  · rw [List.getD_eq_getElem _ _ (by omega)]
    change (List.ofFn _)[n + 1] = _
    rw [List.getElem_ofFn]
    exact congrArg Fin.val hl

private theorem entries_toPerm {n : ℕ} {P : Perm (Fin (n + 2))} (h : Framed n
    (entries P)) : h.toPerm = P := by
  refine Equiv.ext fun x => Fin.ext ((h.toPerm_apply_val x).trans ?_)
  change (List.ofFn (fun t => (P t).val))[x.val]'(by simpa only [List.length_ofFn] using x.isLt) =
      (P x).val
  rw [List.getElem_ofFn]

private theorem eq_at_gap_inv {α β γ δ : Type*} (e : α ≃ β) (f : γ ≃ δ) (P : α ≃ γ) (Q : β ≃ δ)
    (h : ∀ i, Q (e i) = f (P i)) (j : γ) : Q.symm (f j) = e (P.symm j) := by
  apply Q.injective
  rw [Q.apply_symm_apply, h, P.apply_symm_apply]

private theorem option_mul {α : Type*} (p q : Perm α) :
    (p * q).optionCongr = p.optionCongr * q.optionCongr := by
  ext z; cases z <;> rfl

private theorem option_inv {α : Type*} (p : Perm α) : p⁻¹.optionCongr = p.optionCongr⁻¹ := by
  ext z; cases z <;> rfl

/-- The new alternating successor is intertwined with the two-swap update on optional old
positions. -/
theorem inserted_action {n : ℕ} {w : List ℕ} (h : Framed n w) (x y : Fin (n + 2))
    (h' : Framed (n + 1) (entries (insertPerm h.toPerm x y))) (z : Option (Fin (n + 2))) :
    h'.cyc (gap x z) = gap x ((swap none (some y) * (swap none (some
        (h.cyc x)) * h.cyc.optionCongr)) z) := by
  let P := h.toPerm
  let Q := insertPerm P x y
  let R := finRotate (n + 2)
  let S := finRotate (n + 3)
  let X := swap none (some x)
  let Y := swap none (some (P y))
  have invR := eq_at_gap_inv (gap x) (gap x) (X * R.optionCongr) S (rotate_gap x)
  have invP := eq_at_gap_inv (gap x) (gap (P y)) P.optionCongr Q (insertPerm_apply_gap P x y)
  have ar : ∀ t, S (gap (P y) t) = gap (P y) ((Y * R.optionCongr) t) := rotate_gap (P y)
  have ap : ∀ t, Q (gap x t) = gap (P y) (P.optionCongr t) := insertPerm_apply_gap P x y
  have δ : h.cyc.optionCongr = P.optionCongr⁻¹ * R.optionCongr * P.optionCongr * R.optionCongr⁻¹ :=
      by
    simp only [Framed.cyc, option_mul, option_inv, P, R]
  have move : Y * P.optionCongr = P.optionCongr * swap none (some y) := by
    change swap none (some (P y)) * P.optionCongr = _
    rw [swap_mul_eq_mul_swap]
    congr 2
    change some (P.symm (P y)) = some y
    rw [P.symm_apply_apply]
  have leftMove : P.optionCongr⁻¹ * Y = swap none (some y) * P.optionCongr⁻¹ := by
    calc P.optionCongr⁻¹ * Y = P.optionCongr⁻¹ * (Y * P.optionCongr) * P.optionCongr⁻¹ := by group
      _ = _ := by rw [move]; group
  have rightMove : h.cyc.optionCongr * X = swap none (some (h.cyc x)) * h.cyc.optionCongr := by
    exact mul_swap_eq_swap_mul h.cyc.optionCongr none (some x)
  rw [Framed.cyc, entries_toPerm h']
  change Q.symm (S (Q (S.symm (gap x z)))) = _
  rw [invR, ap, ar, invP]
  apply congrArg (gap x)
  change (P.optionCongr⁻¹ * (Y * R.optionCongr) * P.optionCongr * (X * R.optionCongr)⁻¹) z = _
  rw [mul_inv_rev, show X⁻¹ = X from swap_inv _ _, ← mul_assoc P.optionCongr⁻¹, leftMove]
  have factor : swap none (some y) * P.optionCongr⁻¹ * R.optionCongr * P.optionCongr *
      (R.optionCongr⁻¹ * X) =
      swap none (some y) * (h.cyc.optionCongr * X) := by rw [δ]; group
  rw [factor, rightMove]

/-- Insertion at nonzero gaps produces another framed permutation. -/
theorem Framed.inserted {n : ℕ} {w : List ℕ} (h : Framed n w) {x y : Fin (n + 2)}
    (hx : x ≠ 0) (hy : y ≠ 0) : Framed (n + 1) (entries (insertPerm h.toPerm x y)) := by
  have h0 : h.toPerm 0 = 0 := Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_zero)
  have hlast : h.toPerm (Fin.last (n + 1)) = Fin.last (n + 1) :=
    Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_last)
  have zeroGap (k : Fin (n + 2)) (hk : k ≠ 0) : gap k (some 0) = 0 := by
    apply Fin.ext
    rw [gap_some_val]
    have hk' : k.val ≠ 0 := fun eq => hk (Fin.ext eq)
    simp [Nat.pos_of_ne_zero hk']
  have lastGap (k : Fin (n + 2)) : gap k (some (Fin.last (n + 1))) = Fin.last (n + 2) := by
    apply Fin.ext
    rw [gap_some_val, Fin.val_last]
    simp only [show ¬ n + 1 < k.val by omega, ↓reduceIte, Fin.val_last]
  apply framed_entries
  · nth_rw 1 [← zeroGap x hx]
    rw [insertPerm_apply_gap]
    change gap (h.toPerm y) (some (h.toPerm 0)) = 0
    rw [h0]
    exact zeroGap _ (fun he => hy (h.toPerm.injective (he.trans h0.symm)))
  · nth_rw 1 [← lastGap x]
    rw [insertPerm_apply_gap]
    change gap (h.toPerm y) (some (h.toPerm (Fin.last (n + 1)))) = Fin.last (n + 2)
    rw [hlast, lastGap]

/-- Cutting off three successive edges with an inserted point gains one odd cycle. -/
theorem Framed.inserted_oddCycles {n : ℕ} {w : List ℕ} (h : Framed n w)
    (x a b y : Fin (n + 2)) (hx : x ≠ 0) (hxa : h.cyc x = a) (hab : h.cyc a = b)
    (hby : h.cyc b = y) (hn : [a, b, y].Nodup) :
    oddCycles (n + 1) (entries (insertPerm h.toPerm x y)) = oddCycles n w + 1 := by
  classical
  have hnz {v t : Fin (n + 2)} (h0 : v ≠ 0) (ht : h.cyc v = t) : t ≠ 0 :=
    fun eq => h0 (h.cyc.injective ((ht.trans eq).trans h.cyc_apply_zero.symm))
  have h' := h.inserted hx (hnz (hnz (hnz hx hxa) hab) hby)
  have transport := oddMass_equiv (gap x) (inserted_action h x y h')
  rw [hxa] at transport
  have hn' : [none, some a, some b, some y].Nodup := by simpa using hn
  have heq := safe_split_mass (σ := h.cyc.optionCongr) hn' rfl (congrArg some hab) (congrArg some
      hby)
  rw [heq, oddMass_option, ← h.oddCycles_add_one, ← h'.oddCycles_add_one] at transport
  exact_mod_cast (add_right_cancel transport)

private theorem Framed.entries_eq {n : ℕ} {w : List ℕ} (h : Framed n w) : entries h.toPerm = w := by
  unfold entries
  apply List.ext_getElem (by rw [List.length_ofFn, h.length_eq])
  intro j hj hw
  rw [List.getElem_ofFn, h.toPerm_apply_val]

private theorem entries_insertPerm {m : ℕ} (P : Perm (Fin m)) (x y : Fin m) :
    entries (insertPerm P x y) = ((entries P).map (liftEntry (P y).val)).insertIdx x.val (P
        y).val := by
  let s := (entries P).map (liftEntry (P y).val)
  have ls : s.length = m := by simp [s, entries]
  have lens : (s.insertIdx x.val (P y).val).length = m + 1 := by
    rw [List.length_insertIdx_of_le_length (by omega), ls]
  have old (a : Fin m) : (insertPerm P x y (gap x (some a))).val = liftEntry (P y).val (P a).val :=
      by
    rw [insertPerm_apply_gap]
    exact gap_some_val _ _
  have atOld (i : Fin m) : s[i.val]'(by omega) = liftEntry (P y).val (P i).val := by
    simp only [s, entries, List.getElem_map, List.getElem_ofFn]
  have point (k : Fin (m + 1)) : (insertPerm P x y k).val =
      (s.insertIdx x.val (P y).val)[k.val]'(by omega) := by
    obtain ⟨z, rfl⟩ := (gap x).surjective k
    cases z with
    | none =>
      rw [insertPerm_apply_gap]
      change (gap (P y) none).val = _
      simp only [gap, finSuccEquiv'_symm_none, Fin.val_castSucc, List.getElem_insertIdx_self]
    | some i =>
      simp only [old, gap_some_val]
      by_cases hi : i.val < x.val
      · simp only [hi, ↓reduceIte, List.getElem_insertIdx_of_lt hi]
        exact (atOld i).symm
      · simp only [hi, ↓reduceIte, List.getElem_insertIdx_of_gt (show x.val < i.val + 1 by omega),
          Nat.add_sub_cancel]
        exact (atOld i).symm
  unfold entries
  apply List.ext_getElem (List.length_ofFn.trans lens.symm)
  intro i hi _
  rw [List.getElem_ofFn]
  exact point ⟨i, by simpa only [List.length_ofFn] using hi⟩

private theorem Framed.parts {n : ℕ} {w : List ℕ}
    (h : Framed n w) : ∃ u : List ℕ, u.length = n ∧ w = Frame 0 (n + 1) u := by
  have len := h.length_eq
  have head := h.head
  have last := h.getElem_last
  cases w with
  | nil => simp at len
  | cons x t =>
    change x = 0 at head
    subst x
    rcases t.eq_nil_or_concat' with rfl | ⟨u, z, rfl⟩
    · simp at len
    · simp only [List.length_cons, List.length_append, List.length_nil] at len
      have hu : u.length = n := by omega
      have hz : z = n + 1 := by
        simpa only [List.getElem_cons_succ, List.getElem_append_right (show u.length ≤ n by omega),
        hu, Nat.sub_self, List.getElem_cons_zero] using last
      exact ⟨u, hu, hz ▸ rfl⟩

private theorem insertIdx_join (a b : List ℕ) (v : ℕ) :
    (a ++ b).insertIdx a.length v = a ++ v :: b := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

/-- Every move budget for the enlarged list also sorts the original list. -/
theorem Framed.sort_of_insertPerm {n m : ℕ} {w : List ℕ} (h : Framed n w)
    {x y : Fin (n + 2)} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : SortingByTranspositionsFeasible
      (entries (insertPerm h.toPerm x y), m)) :
    SortingByTranspositionsFeasible (w, m) := by
  obtain ⟨u, hu, hparts⟩ := h.parts
  let r := (h.toPerm y).val
  let a := u.take (x.val - 1)
  let b := u.drop (x.val - 1)
  have split : a ++ b = u := List.take_append_drop _ _
  have gen : w = Frame 0 ((a ++ b).length + 1) (a ++ b) := by rw [split, hu, hparts]
  have hx' : x.val ≠ 0 := fun eq => hx (Fin.ext eq)
  have hzero : h.toPerm 0 = 0 := Fin.ext (by rw [h.toPerm_apply_val]; exact h.getElem_zero)
  have hr : 0 < r := Nat.pos_of_ne_zero fun eq => hy
      (h.toPerm.injective ((Fin.ext eq).trans hzero.symm))
  have hr' : r ≤ (a ++ b).length + 1 := by rw [split, hu]; exact Nat.le_of_lt_succ (h.toPerm y).isLt
  have cut : a.length + 1 = x.val := by simp only [a, List.length_take]; omega
  have hq := entries_insertPerm h.toPerm x y
  rw [h.entries_eq] at hq
  change entries (insertPerm h.toPerm x y) = (w.map (liftEntry r)).insertIdx x.val r at hq
  conv_rhs at hq => rw [gen]
  have first : liftEntry r 0 = 0 := by simp [liftEntry, hr]
  have final : liftEntry r ((a ++ b).length + 1) = (a ++ b).length + 2 := by
    simp only [liftEntry, Nat.not_lt.mpr hr', ↓reduceIte]
  simp only [Frame, List.map_cons, List.map_append, List.map_nil, List.append_assoc, first,
      final] at hq
  set A := a.map (liftEntry r)
  set B := b.map (liftEntry r)
  change entries (insertPerm h.toPerm x y) = ((0 :: A) ++ (B ++ [(a ++
      b).length + 2])).insertIdx x.val r at hq
  have ca : x.val = (0 :: A).length := by simp [A, cut]
  rw [ca, insertIdx_join] at hq
  rw [gen]
  apply feasible_of_inserted_entry a b r m hr hr'
  rw [hq] at hs
  simpa only [List.cons_append, List.append_assoc] using hs

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
