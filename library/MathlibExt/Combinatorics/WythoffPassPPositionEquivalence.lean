/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass
import Mathlib.Data.Set.Finite.Basic

/-!
# P-positions of Wythoff's game with a pass outside the corner

With a pass still available and at least one pile of size at least nine, Wythoff's game has
exactly the same Grundy-zero positions as classical Wythoff's game plus a pile of one stone.
We certify the corner using the zero-versus-nonzero recursion. Outside the corner, induction on
the total pile size matches zero-valued followers: inside the corner this uses the row, column
and diagonal properties of `B` and `C`, and outside it this uses the induction hypothesis.
The extra move in both games is legal there and leads to the same classical game.

## References

* Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
  INTEGERS 25 (2025), Article G4, pp. 1–13, Lemmas 1 and 3 and Theorem 4.
  https://math.colgate.edu/~integers/zg4/zg4.pdf
-/

namespace MetaMathlibExt

local notation "G" => wythoffExtraMoveGrundy

namespace WythoffPass

private def ordinaryFollowers (x y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range x).image fun u => (u, y)) ∪ ((Finset.range y).image fun v => (x, v)) ∪
    (((Finset.range (min x y + 1)).erase 0).image fun t => (x - t, y - t))

private theorem mem_ordinaryFollowers {x y : ℕ} {q : ℕ × ℕ} :
    q ∈ ordinaryFollowers x y ↔
      (∃ u < x, (u, y) = q) ∨ (∃ v < y, (x, v) = q) ∨
        (∃ t, 1 ≤ t ∧ t ≤ x ∧ t ≤ y ∧ (x - t, y - t) = q) := by
  simp only [ordinaryFollowers, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Finset.mem_erase, Nat.lt_succ_iff, le_min_iff, ← Nat.one_le_iff_ne_zero, and_assoc, or_assoc]

private theorem ordinaryFollower_bounds {x y : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ ordinaryFollowers x y) : q.1 ≤ x ∧ q.2 ≤ y ∧ q.1 + q.2 < x + y := by
  rcases mem_ordinaryFollowers.mp hq with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨t, ht, hx, hy, rfl⟩ <;>
    dsimp <;> omega

private theorem exists_ordinaryFollower_iff (P : ℕ × ℕ → Prop) (x y : ℕ) :
    (∃ q ∈ ordinaryFollowers x y, P q) ↔
      (∃ u < x, P (u, y)) ∨ (∃ v < y, P (x, v)) ∨
        (∃ t, 1 ≤ t ∧ t ≤ x ∧ t ≤ y ∧ P (x - t, y - t)) := by
  constructor
  · rintro ⟨q, hq, hP⟩
    rcases mem_ordinaryFollowers.mp hq with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨t, ht, hx, hy, rfl⟩
    · exact Or.inl ⟨u, hu, hP⟩
    · exact Or.inr (Or.inl ⟨v, hv, hP⟩)
    · exact Or.inr (Or.inr ⟨t, ht, hx, hy, hP⟩)
  · rintro (⟨u, hu, hP⟩ | ⟨v, hv, hP⟩ | ⟨t, ht, hx, hy, hP⟩)
    · exact ⟨_, mem_ordinaryFollowers.mpr (Or.inl ⟨u, hu, rfl⟩), hP⟩
    · exact ⟨_, mem_ordinaryFollowers.mpr (Or.inr (Or.inl ⟨v, hv, rfl⟩)), hP⟩
    · exact ⟨_, mem_ordinaryFollowers.mpr (Or.inr (Or.inr ⟨t, ht, hx, hy, rfl⟩)), hP⟩

-- The finite set of follower values cannot exhaust ℕ, so its complement has a minimum.
private theorem grundy_zero_iff (strict : Bool) (x y : ℕ) (p : Bool) :
    G strict x y p = 0 ↔
      (¬ ∃ q ∈ ordinaryFollowers x y, G strict q.1 q.2 p = 0) ∧
        (p = true → (strict = false ∨ 0 < x + y) → G strict x y false ≠ 0) := by
  let values := ((ordinaryFollowers x y).image fun q => G strict q.1 q.2 p) ∪
    if p = true ∧ (strict = false ∨ 0 < x + y) then {G strict x y false} else ∅
  have hmiss (m : ℕ) : m ∉ values ↔
      (¬ ∃ q ∈ ordinaryFollowers x y, G strict q.1 q.2 p = m) ∧
        (p = true → (strict = false ∨ 0 < x + y) → G strict x y false ≠ m) := by
    simp only [values, Finset.mem_union, not_or, Finset.mem_image]
    apply and_congr_right
    intro _
    by_cases h : p = true ∧ (strict = false ∨ 0 < x + y)
    · simp [h, eq_comm]
    · rw [ite_eq_right h]
      exact ⟨fun _ hp hs => (h ⟨hp, hs⟩).elim, fun _ => Finset.notMem_empty m⟩
  have hmex : G strict x y p = sInf ((↑values : Set ℕ)ᶜ) := by
    rw [wythoffExtraMoveGrundy_eq]
    congr 1
    ext m
    change _ ↔ m ∉ values
    rw [hmiss, exists_ordinaryFollower_iff]
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, and_assoc]
  have hnonempty : ((↑values : Set ℕ)ᶜ).Nonempty := values.exists_notMem
  rw [hmex, Nat.sInf_eq_zero, or_iff_left hnonempty.ne_empty]
  exact hmiss 0

private def cornerSet (strict p : Bool) : Finset (ℕ × ℕ) :=
  if p then (if strict then wythoffPassSetB else wythoffPassSetC) else wythoffPassSetA

-- Check the outcome recursion on the three lists of corner positions from Lemma 1.
private theorem corner_certificate : ∀ (strict p : Bool) (x y : Fin 9),
    ((x.val, y.val) ∈ cornerSet strict p) ↔
      (¬ ∃ q ∈ ordinaryFollowers x y, q ∈ cornerSet strict p) ∧
        (p = true → (strict = false ∨ 0 < x.val + y.val) → (x.val, y.val) ∉ wythoffPassSetA) := by
  decide +kernel

private theorem grundy_zero_iff_mem_corner (strict : Bool) (x y : ℕ) (p : Bool)
    (hx : x < 9) (hy : y < 9) : G strict x y p = 0 ↔ (x, y) ∈ cornerSet strict p := by
  rw [grundy_zero_iff strict x y p, corner_certificate strict p ⟨x, hx⟩ ⟨y, hy⟩]
  refine and_congr (not_congr (exists_congr fun q => and_congr_right fun hq => ?_)) ?_
  · obtain ⟨hqx, hqy, hqsum⟩ := ordinaryFollower_bounds hq
    exact grundy_zero_iff_mem_corner strict q.1 q.2 p (by omega) (by omega)
  · refine forall_congr' fun hp => forall_congr' fun _ => not_congr ?_
    exact grundy_zero_iff_mem_corner strict x y false hx hy
termination_by 2 * (x + y) + p.toNat
decreasing_by
  · omega
  · simp [hp]

private theorem corner_bounds : ∀ (strict : Bool), ∀ q ∈ cornerSet strict true,
    q.1 < 9 ∧ q.2 < 9 := by
  decide +kernel

-- With no extra move remaining, the same recursion determines zero in both variants.
private theorem spent_zero_iff (x y : ℕ) : G true x y false = 0 ↔ G false x y false = 0 := by
  rw [grundy_zero_iff true x y false, grundy_zero_iff false x y false]
  simp only [Bool.false_eq_true, false_implies, and_true]
  refine not_congr (exists_congr fun q => and_congr_right fun hq => ?_)
  have hlt := (ordinaryFollower_bounds hq).2.2
  exact spent_zero_iff q.1 q.2
termination_by x + y
decreasing_by omega

private theorem zero_follower_split (strict : Bool) (x y : ℕ) :
    (∃ q ∈ ordinaryFollowers x y, G strict q.1 q.2 true = 0) ↔
      (∃ q ∈ ordinaryFollowers x y, q ∈ cornerSet strict true) ∨
        (∃ q ∈ ordinaryFollowers x y, (9 ≤ q.1 ∨ 9 ≤ q.2) ∧ G strict q.1 q.2 true = 0) := by
  rw [← exists_or]
  refine exists_congr fun q => ?_
  rw [← and_or_left]
  refine and_congr_right fun _ => ?_
  by_cases hq : q.1 < 9 ∧ q.2 < 9
  · have hout : ¬ (9 ≤ q.1 ∨ 9 ≤ q.2) := by omega
    simpa only [hout, false_and, or_false] using
      grundy_zero_iff_mem_corner strict q.1 q.2 true hq.1 hq.2
  · have hout : 9 ≤ q.1 ∨ 9 ≤ q.2 := by omega
    have hmem : q ∉ cornerSet strict true := fun h => hq (corner_bounds strict q h)
    simp [hout, hmem]

private theorem corner_follower_iff (x y : ℕ) (hxy : 9 ≤ x ∨ 9 ≤ y) :
    (∃ q ∈ ordinaryFollowers x y, q ∈ cornerSet true true) ↔
      (∃ q ∈ ordinaryFollowers x y, q ∈ cornerSet false true) := by
  simp only [cornerSet, ite_true, exists_ordinaryFollower_iff]
  obtain ⟨h₁, h₂, h₃⟩ := wythoffPass_moves_meet_setB_iff_setC x y hxy
  exact or_congr h₁ (or_congr h₂ h₃)

end WythoffPass

open WythoffPass in
/-- **Pass versus a pile of one stone in Wythoff's game.** Let $\mathcal{G}_1(x, y, p)$ be the
Grundy numbers of Wythoff's game with a pass, where $p = 1$ means the pass is still available,
and let $\mathcal{G}_2(x, y, p)$ be the Grundy numbers of the sum of Wythoff's game and a pile of
$p \in \{0, 1\}$ stones. If $x \ge 9$ or $y \ge 9$, then $\mathcal{G}_1(x, y, 1) = 0$ if and only
if $\mathcal{G}_2(x, y, 1) = 0$: away from the $9 \times 9$ corner, Wythoff's game with an
available pass has the same P-positions as Wythoff's game plus a pile of one stone.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Theorem 4 (`integers-2025-G4-thm-4`). -/
public theorem wythoffPassGrundy_eq_zero_iff_plusStone (x y : ℕ) (hxy : 9 ≤ x ∨ 9 ≤ y) :
    wythoffPassGrundy x y true = 0 ↔ wythoffPlusStoneGrundy x y true = 0 := by
  have hpos : 0 < x + y := by omega
  change G true x y true = 0 ↔ G false x y true = 0
  rw [grundy_zero_iff true x y true, grundy_zero_iff false x y true]
  simp only [hpos, or_true, true_implies]
  refine and_congr (not_congr ?_) (spent_zero_iff x y).not
  rw [zero_follower_split true, zero_follower_split false]
  refine or_congr (corner_follower_iff x y hxy) (exists_congr fun q => and_congr_right fun hq =>
    and_congr_right fun hout => ?_)
  have hlt := (ordinaryFollower_bounds hq).2.2
  exact wythoffPassGrundy_eq_zero_iff_plusStone q.1 q.2 hout
termination_by x + y
decreasing_by omega

end MetaMathlibExt
