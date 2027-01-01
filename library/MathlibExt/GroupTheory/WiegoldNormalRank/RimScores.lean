/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.WindingSigns

/-!
# Signs on the signed relator rims

Each primary terminal receives the sign of its comparison with its mate. Give the zero-index
mark the sign of the preceding positive index, and give the outer circle constant sign. Every
positive or negative winding visits the minimum and maximum of the same stacking, in an order
independent of the copy number.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv.Perm

variable {n : ℕ} {s r : Fin n → ℕ}

/-- The exposed boundary occurrence indexed by a genuine terminal. -/
@[expose] public def terminalAt (s : Fin n → ℕ) (x : RimJunctures r) : Outside s r :=
  rimAt s r x.1 x.2.val

/-- The terminal labels do not identify distinct occurrences. -/
public theorem terminalAt_inj (s r : Fin n → ℕ) : Function.Injective (terminalAt s (r := r)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ eq
  have h := Sum.inr_injective ((borderNames s r).symm.injective eq)
  obtain rfl : i = j := congrArg Sigma.fst h
  exact congrArg (Sigma.mk i) (Subtype.ext (by simpa using h))

private def lastTerminal (hr : ∀ i, 1 < r i) (i : Fin n) : RimJunctures r :=
  ⟨i, ⟨⟨r i - 1, by have h := hr i; omega⟩, by dsimp; have h := hr i; omega⟩⟩

/-- Extend terminal signs without inserting a change across the auxiliary juncture. -/
@[expose] public def rimSigns (s r : Fin n → ℕ) (hr : ∀ i, 1 < r i) (c : RimJunctures r → Bool)
    (o : Outside s r) : Bool :=
  match borderNames s r o with
  | .inl _ => false
  | .inr ⟨i, j⟩ => if h : 0 < j.val then c ⟨i, ⟨j, h⟩⟩ else
      c ⟨i, ⟨⟨r i - 1, by have k := hr i; omega⟩, by dsimp; have k := hr i; omega⟩⟩

/-- Only the terminal's own sign is read at the selected rim index. -/
public theorem rimSigns_at (s r : Fin n → ℕ) (hr : ∀ i, 1 < r i) (c : RimJunctures r → Bool)
    (x : RimJunctures r) : rimSigns s r hr c (terminalAt s x) = c x := by
  rcases x with ⟨i, ⟨j, hj⟩⟩; simp [terminalAt, rimAt, rimSigns, hj]

/-- The exterior successor sends the zero index to the last index. -/
public theorem prev_zero {a : ℕ} (ha : 0 < a) :
    (finRotate a).symm ⟨0, ha⟩ = ⟨a - 1, by omega⟩ := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply (finRotate _).symm_apply_eq.mpr
  exact finRotate_last.symm

/-- Outer gaps and the extra mark on each rim cause no change in the original perimeter count. -/
public theorem rimSigns_off (s r : Fin n → ℕ) (hr : ∀ i, 1 < r i) (c : RimJunctures r → Bool)
    (o : Outside s r) (ho : o ∉ Set.range (terminalAt s (r := r))) :
    rimSigns s r hr c o = rimSigns s r hr c (borderOrder s r o) := by
  obtain ⟨z, rfl⟩ := (borderNames s r).symm.surjective o
  rw [borderOrder_step]
  cases z with
  | inl i => simp [rimSigns]
  | inr z =>
    obtain ⟨i, j⟩ := z
    by_cases hj : 0 < j.val
    · exact (ho ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩).elim
    · have h := hr i
      let z : Fin (r i) := ⟨0, (Nat.zero_lt_one.trans h)⟩
      have jz : j = z := Fin.ext (by change j.val = 0; omega)
      subst j
      change rimSigns s r hr c (rimAt s r i z) =
        rimSigns s r hr c (rimAt s r i ((finRotate _).symm z))
      rw [show (finRotate _).symm z = _ from prev_zero (Nat.zero_lt_one.trans h)]
      simp [rimSigns, rimAt, z, show 0 < r i - 1 by omega]

private theorem offset {N : ℕ} (hN : 0 < N) (k : ℤ) (v : Fin N) :
    ∃ a : Fin N, ∀ t : ℕ, rimIndex N k (t * N + a.val + 1) = v.val := by
  have wrap (t a : ℕ) : (t * N + a) % N = a % N := by simp [Nat.add_mod]
  have hv := v.isLt
  by_cases neg : k < 0
  · by_cases z : v.val = 0
    · exact ⟨⟨0, hN⟩, fun t ↦ by simp [rimIndex, neg, z]⟩
    · refine ⟨⟨N - v.val, by omega⟩, fun t ↦ ?_⟩
      simp only [rimIndex, neg, ite_true, Nat.add_sub_cancel, wrap,
        Nat.mod_eq_of_lt (show N - v.val < N by omega), Nat.sub_sub_self hv.le, Nat.mod_eq_of_lt hv]
  · by_cases z : v.val = 0
    · refine ⟨⟨N - 1, by omega⟩, fun t ↦ ?_⟩
      simp [rimIndex, neg, z, Nat.add_assoc, show N - 1 + 1 = N by omega]
    · refine ⟨⟨v.val - 1, by omega⟩, fun t ↦ ?_⟩
      simp only [rimIndex, neg, ite_false, Nat.add_assoc, show v.val - 1 + 1 = v.val by omega,
        wrap, Nat.mod_eq_of_lt hv]

/-- On the original exterior successor there are at least two sign changes per absolute
winding. This counts each visit to an extremum, not just each distinct extremal height. -/
public theorem signed_rim_changes {N : ℕ} (hN : 0 < N) (s r : Fin n → ℕ) (hn : 0 < n)
    (k : Fin n → ℤ) (hk : ∀ i, k i ≠ 0) (len : ∀ i, r i = (k i).natAbs * N + 1)
    {X : Type*} [LinearOrder X] (h : Fin N → X) (m : Equiv.Perm (RimJunctures r))
    (ne : ∀ t, h (traceIndex r k N hN t) ≠ h (traceIndex r k N hN (m t)))
    (sg : Outside s r → Bool) (atTerm : ∀ t, sg (terminalAt s t) =
      decide (h (traceIndex r k N hN t) < h (traceIndex r k N hN (m t)))) :
    2 * (∑ i, (k i).natAbs) ≤ signCount (borderOrder s r) sg := by
  have nz : NeZero N := ⟨hN.ne'⟩
  obtain ⟨lo, _, least⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  obtain ⟨hi, _, most⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  have lower (i : Fin n) : 2 * (k i).natAbs ≤ cyclicChanges ((rimFace s r i 0).map sg) := by
    let F (j : ℕ) := if hj : j < r i then sg (rimAt s r i ⟨j, hj⟩) else false
    let d := (k i).natAbs
    have hd : 0 < d := Int.natAbs_pos.mpr (hk i)
    obtain ⟨u, hu⟩ := offset hN (k i) lo
    obtain ⟨v, hv⟩ := offset hN (k i) hi
    have pos (a : Fin N) (t : ℕ) (ht : t < d) : t * N + a.val + 1 < r i := by
      have le := Nat.mul_le_mul_right N (Nat.succ_le_of_lt ht)
      change (t + 1) * N ≤ (k i).natAbs * N at le
      rw [Nat.succ_mul] at le; rw [len]; have bound := a.isLt; omega
    have terminal (a : Fin N) (t : ℕ) (ht : t < d) :
        let z : RimJunctures r := ⟨i, ⟨⟨t * N + a.val + 1, pos a t ht⟩, Nat.zero_lt_succ _⟩⟩
        F (t * N + a.val + 1) =
          decide (h (traceIndex r k N hN z) < h (traceIndex r k N hN (m z))) := by
      intro z
      rw [show F (t * N + a.val + 1) = sg (terminalAt s z) from dite_eq_left (pos a t ht)]
      exact atTerm z
    have low (t : ℕ) (ht : t < d) : F (t * N + u.val + 1) = true := by
      let z : RimJunctures r := ⟨i, ⟨⟨_, pos u t ht⟩, Nat.zero_lt_succ _⟩⟩
      have eq : traceIndex r k N hN z = lo := Fin.ext (hu t)
      rw [terminal u t ht]; apply decide_eq_true
      exact lt_of_le_of_ne (eq ▸ least _ (Finset.mem_univ _)) (ne z)
    have high (t : ℕ) (ht : t < d) : F (t * N + v.val + 1) = false := by
      let z : RimJunctures r := ⟨i, ⟨⟨_, pos v t ht⟩, Nat.zero_lt_succ _⟩⟩
      have eq : traceIndex r k N hN z = hi := Fin.ext (hv t)
      rw [terminal v t ht]; apply decide_eq_false
      exact not_lt_of_ge (eq ▸ most _ (Finset.mem_univ _))
    have uv : u.val ≠ v.val := by
      intro eq; have h₁ := low 0 hd; rw [eq, high 0 hd] at h₁; contradiction
    have chg := backwards_winding_changes F N d u.val v.val true u.isLt v.isLt uv low high
    have lists : (List.range (r i)).map F = (List.finRange (r i)).map (sg ∘ rimAt s r i) := by
      apply List.ext_getElem (by simp)
      intro j hj _
      have hj' : j < r i := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, F, dite_eq_left hj', Function.comp_apply,
        List.getElem_finRange]; rfl
    rw [← len i] at chg
    simpa only [rimFace, List.rotate_zero, List.map_reverse, List.map_map, ← lists] using chg
  have all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ ↦ lower i)
  rw [← Finset.mul_sum] at all
  have faces := exterior_list s r (fun _ ↦ 0) hn (fun i ↦ by rw [len]; omega)
  have score := sum_circuit_changes _ faces sg
  rw [exterior_successor s r _ hn (fun i ↦ by rw [len]; omega)] at score
  simp only [exteriorFaces, List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at score
  rw [← List.ofFn_eq_map, List.sum_ofFn] at score
  rw [signCount_filter]
  exact all.trans ((Nat.le_add_left _ _).trans_eq score)

end MathlibExt.GroupTheory.WiegoldNormalRank
