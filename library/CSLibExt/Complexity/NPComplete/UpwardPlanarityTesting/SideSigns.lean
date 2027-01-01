/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Path
public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.RotationOrder
import Mathlib.Tactic.IntervalCases

/-!
# A signed contribution from each ladder

Read the side of the first rung using only the sector defined by its two path rays. The
auxiliary chain is disjoint from the cell circuit, so all the other rungs lie on that
same side. Reversing the path complements the sector.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed

open SimpleGraph.UpwardFaces Finset

variable {d : Grid} {e : Link} {i x y : ℕ}

/-- The map index of the rung endpoint opposite the `i`-th intermediate path vertex,
numbering the first such vertex one. -/
def aux (P : Placed d) (e : Link) (i : ℕ) := P.rank (site e (i + 4))

/-- Negate the link size if the sector at index one, from the ray toward index two to
the ray toward index zero, contains the first auxiliary site. Otherwise keep the size. -/
noncomputable def signed (P : Placed d) (e : Link) : ℤ := by
  classical
  exact if ∃ g, Sector P.F (P.atLink e 1) (P.atLink e 2) (P.atLink e 0) g ∧ g (P.aux e 1)
    then -(sizeAt d e : ℤ) else sizeAt d e

/-- The signed magnitude is the prescribed primal weight. -/
theorem signed_abs (P : Placed d) (e : Link) : (P.signed e).natAbs = sizeAt d e := by
  unfold signed
  split <;> simp

open Classical in
/-- The intermediate sites of the bare path as a finite set. -/
noncomputable def mids (P : Placed d) (e : Link) := univ.filter (P.Mid e)

/-- The number of intermediate sites is twice the magnitude. -/
theorem mids_card (P : Placed d) (h : e ∈ links d.1.length) : (P.mids e).card = span d e := by
  classical
  symm
  rw [← card_range (span d e)]
  refine card_bij (fun i _ => P.atLink e (i + 1)) ?_ ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _, i, mem_range.mp hi, rfl⟩
  · exact fun i hi j hj eq => Nat.succ.inj (P.positions h (Nat.succ_le_succ (mem_range.mp hi).le)
      (Nat.succ_le_succ (mem_range.mp hj).le) eq)
  · intro j hj
    obtain ⟨i, hi, e⟩ := (mem_filter.mp hj).2
    exact ⟨i, mem_range.mpr hi, e⟩

/-- No auxiliary site of a ladder is used by any bare cell circuit. -/
theorem aux_off (P : Placed d) (a : x < d.1.length) (b : y < d.1.length)
    (h : e ∈ links d.1.length) (lo : 1 ≤ i) (hi : i ≤ span d e) :
    ¬∃ j, P.square x y (P.aux e i) j := by
  have bnd := sizeAt_le d e
  have act := active_aux h lo hi
  unfold span at hi
  have point (u v : ℕ) (hu : u ≤ d.1.length) (hv : v ≤ d.1.length) : P.aux e i ≠ P.pt u v := by
    intro eq
    have g := P.inj act (active_point hu hv (by omega)) eq
    simp only [site, ite_eq_right (show i + 4 ≠ 0 by omega), ite_eq_right (show i + 4 ≠ 9 by omega),
      Prod.mk.injEq] at g
    split at g <;> omega
  rw [P.on_square a b]
  rintro ((t | t | t | t) | ⟨f, wall, j, hj, eq⟩)
  · exact point _ _ a.le b.le t
  · exact point _ _ a b.le t
  · exact point _ _ a b t
  · exact point _ _ a.le b t
  · rw [P.index hj] at eq
    have m := sizeAt_le d f
    unfold span at hj
    have f' := active_bare (wall.valid a b) (i := j + 1) (.inr (.inr ⟨by omega, hj⟩))
    have inj := P.inj f' act eq
    have fe := private_link (by omega) (by omega) (by omega) inj
    subst f
    have := site_injective e inj
    omega

private theorem rung (P : Placed d) (h : e ∈ links d.1.length) (u : i < span d e) :
    Edge P.F (P.atLink e (i + 1)) (P.aux e (i + 1)) ∧
    (P.atLink e (i + 1) < P.aux e (i + 1) ↔ i % 2 = 0) := by
  have spec (w i : ℕ) (b : w ≤ 2) (a : i < 2 * w) :
      (if i % 2 = 0 then (i + 1, i + 1 + 4) else (i + 1 + 4, i + 1)) ∈ template w := by
    interval_cases w <;> interval_cases i <;> decide
  have a := spec _ _ (sizeAt_le d e) u
  rw [P.index u]
  split at a
  · rename_i e
    have t := P.arc (local_arc h a)
    exact ⟨t.1, iff_of_true t.2 e⟩
  · rename_i e
    have t := P.arc (local_arc h a)
    exact ⟨P.sph.rev t.1, iff_of_false t.2.not_gt e⟩

private theorem chain (P : Placed d) (h : e ∈ links d.1.length) (lo : 1 ≤ i)
    (hi : i < span d e) : Edge P.F (P.aux e i) (P.aux e (i + 1)) := by
  have spec (w i : ℕ) (b : w ≤ 2) (a : 1 ≤ i) (c : i < 2 * w) :
      (i + 4, i + 1 + 4) ∈ template w ∨ (i + 1 + 4, i + 4) ∈ template w := by
    interval_cases w <;> interval_cases i <;> decide
  rcases spec _ _ (sizeAt_le d e) lo hi with t | t
  · exact (P.arc (local_arc h t)).1
  · exact P.sph.rev (P.arc (local_arc h t)).1

variable {P : Placed d} {c q : Fin P.k → Fin P.k → Prop}

private theorem color_aux (A : Side P.F c q) (h : e ∈ links d.1.length)
    (away : ∀ i, 1 ≤ i → i ≤ span d e → ¬∃ j, c (P.aux e i) j)
    (lo : 1 ≤ i) (hi : i ≤ span d e) : P.color q (P.aux e i) ↔ P.color q (P.aux e 1) := by
  induction i, lo using Nat.le_induction with
  | base => rfl
  | succ i l ih =>
    have edge := chain P h l hi
    have t := start_color A (away i l (by omega)) edge
    have k := end_color A (away (i + 1) (by omega) hi) edge
    exact k.symm.trans (t.trans (ih (by omega)))

/-- When a circuit follows the bare path in the forward direction and avoids its
auxiliary sites, the intermediate scores sum to twice the signed link value. -/
theorem forward_sum (A : Side P.F c q) (h : e ∈ links d.1.length)
    (path : ∀ i j, P.Step e i j → c i j)
    (away : ∀ i, 1 ≤ i → i ≤ span d e → ¬∃ j, c (P.aux e i) j) :
    (∑ i ∈ P.mids e, (1 - weight P.F P.cost q i)) = 2 * P.signed e := by
  classical
  by_cases ne : span d e = 0
  · have emp := card_eq_zero.mp ((P.mids_card h).trans ne)
    have := P.signed_abs e
    unfold span at ne
    rw [emp, sum_empty]
    omega
  have one : 1 ≤ span d e := by omega
  have step (i : ℕ) (hi : i ≤ span d e) : c (P.atLink e i) (P.atLink e (i + 1)) :=
    path _ _ ⟨i, hi, rfl, rfl⟩
  have sec := A.sector (step 1 one) (step 0 (Nat.zero_le _))
  have aux₁ := (rung P h (i := 0) one).1
  have eq : (∃ g, Sector P.F (P.atLink e 1) (P.atLink e 2) (P.atLink e 0) g ∧ g (P.aux e 1)) ↔
      P.color q (P.aux e 1) := by
    rw [← end_color A (away 1 le_rfl one) aux₁]
    refine ⟨?_, fun m => ⟨_, sec, m⟩⟩
    rintro ⟨g, hg, m⟩
    exact (Sector.same P.sph hg sec (P.step_dir h one).1 aux₁).mp m
  have value (i : ℕ) (hi : i < span d e) : 1 - weight P.F P.cost q (P.atLink e (i + 1)) =
      if P.color q (P.aux e 1) then -1 else 1 := by
    obtain ⟨g, l⟩ := rung P h hi
    have a := (P.step_dir h hi.le).2
    have b : if (i + 1) % 2 = 0 then P.atLink e (i + 1) < P.atLink e (i + 2)
        else P.atLink e (i + 2) < P.atLink e (i + 1) := (P.step_dir h (Nat.succ_le_of_lt hi)).2
    have same : P.atLink e (i + 1) < P.atLink e (i + 2) ↔
        P.atLink e (i + 1) < P.atLink e i := by split_ifs at a b <;> omega
    have diff : ¬(P.atLink e (i + 1) < P.atLink e (i + 2) ↔
        P.atLink e (i + 1) < P.aux e (i + 1)) := by split at b <;> omega
    have s := A.same_polarity P.switches (step (i + 1) hi) (step i hi.le) same g diff
    have m := (end_color A (away (i + 1) (by omega) hi) g).trans
      (color_aux A h away (by omega) hi)
    split
    · rename_i u; rw [s.1 (m.mpr u)]; decide
    · rename_i u; rw [s.2 (mt m.mp u)]; decide
  have sums : (∑ j ∈ P.mids e, (1 - weight P.F P.cost q j)) =
      ∑ _j ∈ P.mids e, (if P.color q (P.aux e 1) then (-1 : ℤ) else 1) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨i, hi, rfl⟩ := (mem_filter.mp hj).2
    exact value i hi
  rw [sums, sum_const, P.mids_card h, nsmul_eq_mul, signed]
  simp only [eq]
  unfold span
  split <;> omega

/-- A reversed traversal avoiding the auxiliary chain gives the opposite contribution. -/
theorem reverse_sum (A : Side P.F c q) (h : e ∈ links d.1.length)
    (path : ∀ i j, P.Step e i j → c j i)
    (away : ∀ i, 1 ≤ i → i ≤ span d e → ¬∃ j, c (P.aux e i) j) :
    (∑ i ∈ P.mids e, (1 - weight P.F P.cost q i)) = -(2 * P.signed e) := by
  classical
  have off (i) (a : 1 ≤ i) (b : i ≤ span d e) : ¬∃ j, c j (P.aux e i) := by
    rintro ⟨j, t⟩
    exact away i a b (A.loop.around t).2
  rw [← forward_sum A.flip h path off, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have mid : P.Mid e i := (mem_filter.mp hi).2
  obtain ⟨j, g⟩ := ((P.trace h).src i).mpr (.inr mid)
  have := P.switches.toWeights.split q (show i ∈ support P.F from ⟨j, (P.trace h).edge g⟩)
  omega

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Placed
