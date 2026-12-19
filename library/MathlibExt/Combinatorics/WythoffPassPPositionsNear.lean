/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass
import MathlibExt.Combinatorics.WythoffPassGrundyOne
import MathlibExt.Combinatorics.WythoffPassPPositionsCorner
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# P-positions of Wythoff's game with a pass lie near Wythoff's P-positions

Let `𝒢₁(x, y, p)` be the Grundy numbers of Wythoff's game with a one-time pass
(`MetaMathlibExt.wythoffPassGrundy`), where `p = 1` means that the pass is still available and
`p = 0` gives classical Wythoff's game. Every position `(x, y)` with `𝒢₁(x, y, 1) = 0` lies within
Euclidean distance `√20` of a P-position `(v, w)` of classical Wythoff's game, one with
`𝒢₁(v, w, 0) = 0`.

## Main statements

* `MetaMathlibExt.wythoffPass_pPosition_near_wythoff_pPosition`: the statement above.

## Proof

For `x, y ≤ 8`, the P-positions with the pass available form the set `B` of the source's Lemma 1
(p. 7; `MetaMathlibExt.wythoffPass_pPositions_le_eight`), and each of the nine pairs of `B` lies
within squared distance `4` of a classical P-position in the set `A` of that lemma. Otherwise
`𝒢₁(x, y, 1) = 0` means `𝒢₁(x, y, 0) = 1` (the source's Corollary 2, p. 11;
`MetaMathlibExt.wythoffPassGrundy_true_eq_zero_iff`), and it remains to show that every position
of Grundy number `1` in classical Wythoff's game lies within squared distance `20` of a
P-position. This is the source's Corollary 1 (p. 4), which the source derives from Wythoff's
theorem and from a bound of Blass and Fraenkel on the positions of Grundy number `1` (its
Theorems 2 and 3, p. 4). The proof here uses neither.

The zero and one positions of a row `x` are given by greedy recursions: the zero position is
`(x, zRow x)` for the least `zRow x` that is neither the column nor on the diagonal of a zero
position `(u, zRow u)` with `u < x`, and the one position is `(x, oRow x)` for the least such
`oRow x ≠ zRow x` with respect to the one positions. If `x ≤ zRow x`, then `zRow x = x + nZ x`,
where `nZ x` counts the rows `u < x` with `u ≤ zRow u`; hence no two consecutive rows `q` have
`zRow q < q`.

A finite machine follows the one positions row by row. With `nS x` the number of rows `u < x`
with `u ≤ oRow u` and `beta x = x + nS x`, its state at row `x` records `nZ x - nS x`, which of
the diagonals `nS x - 6, ..., nS x + 2` the one positions `(u, oRow u)` with `u < x` and
`u ≤ oRow u` leave unused, which of the columns `beta x - 6, ..., beta x + 2` hold the larger
coordinate of a zero or one position of an earlier row, whether `zRow (x - 1) < x - 1`, and the
difference `phiP` between the numbers of rows `q` with `oRow q < q` and with `zRow q < q` below
the first column that it has not finished. At a row `x ≤ oRow x` the machine places `oRow x` at
the least free column `beta x + e` with `-6 ≤ e ≤ 2`, and at every row it finishes the columns
that no later row can reach, reading off whether the zero and one positions of those rows lie
below the diagonal. The kernel checks that the `239` states reachable from the state at row `10`,
on inputs with no two consecutive rows `q` with `zRow q < q` and with `|phiP| ≤ 1`, are closed
under the step, always place the one position at some `e` with `-5 ≤ e ≤ 2`, and finish only
columns with `|phiP| ≤ 1`. Every finished column is later read as a row, so an induction over the
rows shows that the machine follows the real positions from row `10` on. Then the one position of
a row `x ≥ 10` with `x ≤ oRow x` lies within distance `2` horizontally and `4` vertically of the
zero position of one of the rows `x - 2, ..., x + 1`. The rows `x < 10` are checked against
tables of `zRow` and `oRow`, and the rows with `oRow x < x` follow by symmetry, since `zRow` and
`oRow` are involutions.

## References

* [Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*
  (Theorem 5, p. 11)][miyadera2025wythoffpass], INTEGERS 25 (2025), Article G4. The proof uses its
  Lemma 1 (p. 7) and Corollary 2 (p. 11), and proves its Corollary 1 (p. 4) without its Theorems 2
  and 3 (p. 4).
-/

namespace MetaMathlibExt

namespace WythoffPassNear

/-! ### The mex recursion for the classical Grundy values -/

private def mexSet (x y : ℕ) : Set ℕ :=
  {m | (∀ u, u < x → wythoffPassGrundy u y false ≠ m) ∧
    (∀ v, v < y → wythoffPassGrundy x v false ≠ m) ∧
    (∀ t, 1 ≤ t → t ≤ x → t ≤ y → wythoffPassGrundy (x - t) (y - t) false ≠ m)}

private theorem grundy_eq_sInf (x y : ℕ) :
    wythoffPassGrundy x y false = sInf (mexSet x y) := by
  change wythoffExtraMoveGrundy true x y false = _
  rw [wythoffExtraMoveGrundy_eq true x y false]
  congr 1
  ext m
  simp only [mexSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, fun h => absurd h Bool.false_ne_true⟩⟩

private theorem mexSet_nonempty (x y : ℕ) : (mexSet x y).Nonempty := by
  classical
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    ((Finset.range x).image (fun u => wythoffPassGrundy u y false) ∪
      (Finset.range y).image (fun v => wythoffPassGrundy x v false) ∪
      (Finset.range (x + 1)).image (fun t => wythoffPassGrundy (x - t) (y - t) false))
  refine ⟨m, fun u hu h => hm ?_, fun v hv h => hm ?_, fun t _ htx _ h => hm ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, h⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, h⟩))
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), h⟩)

private theorem grundy_zero_iff_mex (x y : ℕ) :
    wythoffPassGrundy x y false = 0 ↔
      (∀ u, u < x → wythoffPassGrundy u y false ≠ 0) ∧
      (∀ v, v < y → wythoffPassGrundy x v false ≠ 0) ∧
      (∀ t, 1 ≤ t → t ≤ x → t ≤ y → wythoffPassGrundy (x - t) (y - t) false ≠ 0) := by
  rw [grundy_eq_sInf]
  constructor
  · intro h
    have hm := Nat.sInf_mem (mexSet_nonempty x y)
    rw [h] at hm
    exact hm
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le h)

private theorem grundy_one_iff_mex (x y : ℕ) :
    wythoffPassGrundy x y false = 1 ↔ wythoffPassGrundy x y false ≠ 0 ∧
      (∀ u, u < x → wythoffPassGrundy u y false ≠ 1) ∧
      (∀ v, v < y → wythoffPassGrundy x v false ≠ 1) ∧
      (∀ t, 1 ≤ t → t ≤ x → t ≤ y → wythoffPassGrundy (x - t) (y - t) false ≠ 1) := by
  constructor
  · intro h
    have hm := Nat.sInf_mem (mexSet_nonempty x y)
    rw [← grundy_eq_sInf, h] at hm
    exact ⟨by omega, hm⟩
  · rintro ⟨h0, h⟩
    have hle := Nat.sInf_le (s := mexSet x y) h
    rw [← grundy_eq_sInf] at hle
    omega

private theorem grundy_symm (x y : ℕ) :
    wythoffPassGrundy x y false = wythoffPassGrundy y x false := by
  induction hs : x + y using Nat.strong_induction_on generalizing x y with
  | _ s ih =>
    rw [grundy_eq_sInf, grundy_eq_sInf]
    congr 1
    ext m
    simp only [mexSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun u hu => ?_, fun v hv => ?_, fun t ht hty htx => ?_⟩
      · rw [ih (u + x) (by omega) u x rfl]
        exact h2 u hu
      · rw [ih (y + v) (by omega) y v rfl]
        exact h1 v hv
      · rw [ih ((y - t) + (x - t)) (by omega) (y - t) (x - t) rfl]
        exact h3 t ht htx hty
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun u hu => ?_, fun v hv => ?_, fun t ht htx hty => ?_⟩
      · rw [ih (u + y) (by omega) u y rfl]
        exact h2 u hu
      · rw [ih (x + v) (by omega) x v rfl]
        exact h1 v hv
      · rw [ih ((x - t) + (y - t)) (by omega) (x - t) (y - t) rfl]
        exact h3 t ht hty htx

/-! ### Rows of the zero and one positions, by the greedy recursion -/

private noncomputable def zRow (x : ℕ) : ℕ :=
  sInf {y | ∀ u, u < x → zRow u ≠ y ∧ zRow u + x ≠ y + u}
termination_by x
decreasing_by omega

private theorem zRow_def (x : ℕ) :
    zRow x = sInf {y | ∀ u, u < x → zRow u ≠ y ∧ zRow u + x ≠ y + u} := by
  rw [zRow]

private theorem zRow_nonempty (x : ℕ) :
    {y | ∀ u, u < x → zRow u ≠ y ∧ zRow u + x ≠ y + u}.Nonempty := by
  refine ⟨∑ u ∈ Finset.range x, (zRow u + x) + 1, fun u hu => ?_⟩
  have := Finset.single_le_sum (f := fun u => zRow u + x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hu)
  omega

private theorem zRow_spec (x : ℕ) : ∀ u, u < x → zRow u ≠ zRow x ∧ zRow u + x ≠ zRow x + u := by
  have h := Nat.sInf_mem (zRow_nonempty x)
  rwa [← zRow_def] at h

private theorem zRow_le (x y : ℕ) (h : ∀ u, u < x → zRow u ≠ y ∧ zRow u + x ≠ y + u) :
    zRow x ≤ y := by
  rw [zRow_def]
  exact Nat.sInf_le h

private noncomputable def oRow (x : ℕ) : ℕ :=
  sInf {y | y ≠ zRow x ∧ ∀ u, u < x → oRow u ≠ y ∧ oRow u + x ≠ y + u}
termination_by x
decreasing_by omega

private theorem oRow_def (x : ℕ) :
    oRow x = sInf {y | y ≠ zRow x ∧ ∀ u, u < x → oRow u ≠ y ∧ oRow u + x ≠ y + u} := by
  rw [oRow]

private theorem oRow_nonempty (x : ℕ) :
    {y | y ≠ zRow x ∧ ∀ u, u < x → oRow u ≠ y ∧ oRow u + x ≠ y + u}.Nonempty := by
  refine ⟨∑ u ∈ Finset.range x, (oRow u + x) + zRow x + 1, by omega, fun u hu => ?_⟩
  have := Finset.single_le_sum (f := fun u => oRow u + x) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hu)
  omega

private theorem oRow_spec (x : ℕ) :
    oRow x ≠ zRow x ∧ ∀ u, u < x → oRow u ≠ oRow x ∧ oRow u + x ≠ oRow x + u := by
  have h := Nat.sInf_mem (oRow_nonempty x)
  rwa [← oRow_def] at h

private theorem oRow_le (x y : ℕ) (hz : y ≠ zRow x)
    (h : ∀ u, u < x → oRow u ≠ y ∧ oRow u + x ≠ y + u) : oRow x ≤ y := by
  rw [oRow_def]
  exact Nat.sInf_le ⟨hz, h⟩

/-- The diagonal moves from `(x, y)` reach the rows `u < x` along the diagonal `y - x`. -/
private theorem diag_iff (x y : ℕ) (P : ℕ → ℕ → Prop) (r : ℕ → ℕ)
    (hP : ∀ t, 1 ≤ t → t ≤ x → t ≤ y → (P (x - t) (y - t) ↔ y - t = r (x - t))) :
    (∀ t, 1 ≤ t → t ≤ x → t ≤ y → ¬ P (x - t) (y - t)) ↔ ∀ u, u < x → r u + x ≠ y + u := by
  constructor
  · intro h u hu heq
    have h1 := h (x - u) (by omega) (by omega) (by omega)
    rw [hP (x - u) (by omega) (by omega) (by omega)] at h1
    apply h1
    rw [show x - (x - u) = u by omega]
    omega
  · intro h t ht htx hty hp
    rw [hP t ht htx hty] at hp
    exact h (x - t) (by omega) (by omega)

private theorem grundy_zero_iff (x y : ℕ) : wythoffPassGrundy x y false = 0 ↔ y = zRow x := by
  induction hs : x + y using Nat.strong_induction_on generalizing x y with
  | _ s ih =>
    rw [grundy_zero_iff_mex]
    have hcol : (∀ u, u < x → wythoffPassGrundy u y false ≠ 0) ↔ ∀ u, u < x → zRow u ≠ y := by
      refine forall_congr' fun u => imp_congr_right fun hu => ?_
      rw [ne_eq, ih (u + y) (by omega) u y rfl]
      exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    have hrow : (∀ v, v < y → wythoffPassGrundy x v false ≠ 0) ↔ ¬ zRow x < y := by
      constructor
      · intro h hlt
        exact h _ hlt ((ih (x + zRow x) (by omega) x (zRow x) rfl).mpr rfl)
      · intro h v hv h0
        have := (ih (x + v) (by omega) x v rfl).mp h0
        omega
    have hdiag := diag_iff x y (fun a b => wythoffPassGrundy a b false = 0) zRow
      (fun t ht htx hty => ih ((x - t) + (y - t)) (by omega) (x - t) (y - t) rfl)
    simp only [ne_eq] at hdiag ⊢
    rw [hcol, hrow, hdiag]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := zRow_le x y (fun u hu => ⟨h1 u hu, h3 u hu⟩)
      omega
    · rintro rfl
      exact ⟨fun u hu => (zRow_spec x u hu).1, lt_irrefl _, fun u hu => (zRow_spec x u hu).2⟩

private theorem grundy_one_iff (x y : ℕ) : wythoffPassGrundy x y false = 1 ↔ y = oRow x := by
  induction hs : x + y using Nat.strong_induction_on generalizing x y with
  | _ s ih =>
    rw [grundy_one_iff_mex, ne_eq, grundy_zero_iff]
    have hcol : (∀ u, u < x → wythoffPassGrundy u y false ≠ 1) ↔ ∀ u, u < x → oRow u ≠ y := by
      refine forall_congr' fun u => imp_congr_right fun hu => ?_
      rw [ne_eq, ih (u + y) (by omega) u y rfl]
      exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    have hrow : (∀ v, v < y → wythoffPassGrundy x v false ≠ 1) ↔ ¬ oRow x < y := by
      constructor
      · intro h hlt
        exact h _ hlt ((ih (x + oRow x) (by omega) x (oRow x) rfl).mpr rfl)
      · intro h v hv h0
        have := (ih (x + v) (by omega) x v rfl).mp h0
        omega
    have hdiag := diag_iff x y (fun a b => wythoffPassGrundy a b false = 1) oRow
      (fun t ht htx hty => ih ((x - t) + (y - t)) (by omega) (x - t) (y - t) rfl)
    simp only [ne_eq] at hdiag ⊢
    rw [hcol, hrow, hdiag]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have := oRow_le x y h0 (fun u hu => ⟨h1 u hu, h3 u hu⟩)
      omega
    · rintro rfl
      exact ⟨(oRow_spec x).1, fun u hu => ((oRow_spec x).2 u hu).1, lt_irrefl _,
        fun u hu => ((oRow_spec x).2 u hu).2⟩

private theorem zRow_zRow (x : ℕ) : zRow (zRow x) = x := by
  have h := (grundy_zero_iff x (zRow x)).mpr rfl
  rw [grundy_symm] at h
  exact ((grundy_zero_iff _ _).mp h).symm

private theorem oRow_oRow (x : ℕ) : oRow (oRow x) = x := by
  have h := (grundy_one_iff x (oRow x)).mpr rfl
  rw [grundy_symm] at h
  exact ((grundy_one_iff _ _).mp h).symm

/-! ### Wythoff's pairs: an upper zero position sits on the next unused diagonal -/

private noncomputable def nZ : ℕ → ℕ
  | 0 => 0
  | x + 1 => nZ x + if x ≤ zRow x then 1 else 0

private theorem nZ_succ (x : ℕ) : nZ (x + 1) = nZ x + if x ≤ zRow x then 1 else 0 := rfl

private theorem nZ_mono {u v : ℕ} (h : u ≤ v) : nZ u ≤ nZ v := by
  induction v with
  | zero => rw [Nat.le_zero.mp h]
  | succ v ih =>
    rcases Nat.lt_or_ge u (v + 1) with h' | h'
    · have := ih (by omega)
      rw [nZ_succ]
      omega
    · rw [show u = v + 1 by omega]

private theorem nZ_lt {u v : ℕ} (h : u < v) (hu : u ≤ zRow u) : nZ u < nZ v := by
  have h1 : nZ (u + 1) = nZ u + 1 := by rw [nZ_succ, ite_eq_left hu]
  have := nZ_mono (show u + 1 ≤ v by omega)
  omega

private theorem nZ_surj (x d : ℕ) (hd : d < nZ x) : ∃ u, u < x ∧ u ≤ zRow u ∧ nZ u = d := by
  induction x with
  | zero => simp [nZ] at hd
  | succ x ih =>
    rw [nZ_succ] at hd
    by_cases hx : x ≤ zRow x
    · rw [ite_eq_left hx] at hd
      rcases Nat.lt_or_ge d (nZ x) with h | h
      · obtain ⟨u, hu, hu', hd'⟩ := ih h
        exact ⟨u, by omega, hu', hd'⟩
      · exact ⟨x, by omega, hx, by omega⟩
    · rw [ite_eq_right hx] at hd
      obtain ⟨u, hu, hu', hd'⟩ := ih (by omega)
      exact ⟨u, by omega, hu', hd'⟩

private theorem zRow_up (x : ℕ) (hx : x ≤ zRow x) : zRow x = x + nZ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    apply le_antisymm
    · apply zRow_le
      intro u hu
      by_cases hau : u ≤ zRow u
      · rw [ih u hu hau]
        have := nZ_lt hu hau
        omega
      · omega
    · refine Nat.le_of_not_lt fun hlt => ?_
      obtain ⟨u, hu, hau, hd⟩ := nZ_surj x (zRow x - x) (by omega)
      have := (zRow_spec x u hu).2
      rw [ih u hu hau] at this
      omega

/-- Two consecutive rows are never both lower rows of zero positions. -/
private theorem zRow_iso (q : ℕ) (hq : zRow q < q) : ¬ zRow (q + 1) < q + 1 := by
  intro hq1
  have ha := zRow_zRow q
  have ha' := zRow_zRow (q + 1)
  have e1 := zRow_up (zRow q) (by omega)
  have e2 := zRow_up (zRow (q + 1)) (by omega)
  rw [ha] at e1
  rw [ha'] at e2
  rcases lt_trichotomy (zRow q) (zRow (q + 1)) with h | h | h
  · have := nZ_lt h (by omega)
    omega
  · rw [h] at e1
    omega
  · have := nZ_lt h (by omega)
    omega

/-! ### A finite machine for the rows of the Grundy-one positions -/

/-- The state of the machine at a row `x`. Bit `i < 9` of `hol` stands for the diagonal
`nS x + i - 6`, and bit `i` of `ks` and `kz` for the column `beta x + i - 6`; these functions of
the real positions are defined below. -/
private structure RowState where
  /-- `nZ x - nS x + 1`. -/
  phi : ℕ
  /-- The diagonals not yet used by a one position `(u, oRow u)` with `u < x`, `u ≤ oRow u`. -/
  hol : ℕ
  /-- The columns `oRow u ≥ x` of the one positions with `u < x`. -/
  ks : ℕ
  /-- The columns `zRow u ≥ x` of the zero positions with `u < x`. -/
  kz : ℕ
  /-- Whether `zRow (x - 1) < x - 1`. -/
  pzb : Bool
  /-- `phiP (beta x - 5) + 1`, at the first column that the machine has not finished. -/
  ophi : ℕ
deriving DecidableEq

/-- Whether the column of bit `i` can take the one position of the row: its diagonal is unused,
no earlier one position has this column, and it is not the zero position of the row, where `zb`
says whether `zRow x < x`. -/
private def RowState.cand (σ : RowState) (zb : Bool) (i : ℕ) : Bool :=
  σ.hol.testBit i && !σ.ks.testBit i && !(!zb && i == σ.phi + 5)

/-- The least free bit, which places the one position of a row with `x ≤ oRow x`. -/
private def RowState.pick (σ : RowState) (zb : Bool) : ℕ :=
  ((List.range 9).find? (σ.cand zb)).getD 0

private def RowState.ksn (σ : RowState) (zb sb : Bool) : ℕ :=
  if sb then σ.ks else σ.ks ||| 2 ^ σ.pick zb

private def RowState.kzn (σ : RowState) (zb : Bool) : ℕ :=
  if zb then σ.kz else σ.kz ||| 2 ^ (σ.phi + 5)

private def RowState.o1 (σ : RowState) (zb sb : Bool) : ℕ :=
  σ.ophi + ((σ.ksn zb sb).testBit 1).toNat - ((σ.kzn zb).testBit 1).toNat

/-- The state at the next row, after reading `zb = decide (zRow x < x)` and
`sb = decide (oRow x < x)`. -/
private def RowState.next (σ : RowState) (zb sb : Bool) : RowState where
  phi := σ.phi + (if zb then 0 else 1) - (if sb then 0 else 1)
  hol := if sb then σ.hol else ((σ.hol ^^^ 2 ^ σ.pick zb) ||| 2 ^ 9) / 2
  ks := σ.ksn zb sb / (if sb then 2 else 4)
  kz := σ.kzn zb / (if sb then 2 else 4)
  pzb := zb
  ophi := if sb then σ.o1 zb sb
    else σ.o1 zb sb + ((σ.ksn zb sb).testBit 2).toNat - ((σ.kzn zb).testBit 2).toNat

/-- The inputs that the induction guarantees: no two consecutive rows `q` with `zRow q < q`, and
`|phiP| ≤ 1` at the next row. -/
private def RowState.inOK (σ : RowState) (zb sb : Bool) : Bool :=
  (!zb || !σ.pzb) && decide ((if sb then 0 else 1) ≤ σ.phi + (if zb then 0 else 1)) &&
    decide (σ.phi + (if zb then 0 else 1) - (if sb then 0 else 1) ≤ 2)

/-- The finished columns satisfy `|phiP| ≤ 1`. -/
private def RowState.outOK (σ : RowState) (zb sb : Bool) : Bool :=
  decide (((σ.kzn zb).testBit 1).toNat ≤ σ.ophi + ((σ.ksn zb sb).testBit 1).toNat) &&
    decide (σ.o1 zb sb ≤ 2) &&
    (sb || (decide (((σ.kzn zb).testBit 2).toNat ≤ σ.o1 zb sb + ((σ.ksn zb sb).testBit 2).toNat) &&
      decide (σ.o1 zb sb + ((σ.ksn zb sb).testBit 2).toNat - ((σ.kzn zb).testBit 2).toNat ≤ 2)))

/-- At a row with `x ≤ oRow x`, some bit `1 ≤ i < 9` is free and `pick` is the least one. -/
private def RowState.stepOK (σ : RowState) (zb sb : Bool) : Bool :=
  sb || (σ.cand zb (σ.pick zb) && decide (1 ≤ σ.pick zb) && decide (σ.pick zb < 9) &&
    (List.range (σ.pick zb)).all (fun i => !σ.cand zb i))

/-- Bounds on a state; in particular no diagonal below `nS x - 5` is left unused. -/
private def RowState.wf (σ : RowState) : Bool :=
  decide (σ.hol < 512) && decide (σ.ks < 512) && decide (σ.kz < 512) && decide (σ.phi ≤ 2) &&
    decide (σ.ophi ≤ 2) && !σ.hol.testBit 0

-- The states reachable from the state at row `10` on inputs allowed by `RowState.inOK`.
private def reach : List RowState := [
  ⟨2, 448, 16, 41, false, 1⟩, ⟨2, 448, 20, 42, false, 1⟩, ⟨1, 448, 20, 10, true, 1⟩,
  ⟨2, 448, 8, 20, true, 1⟩, ⟨2, 448, 21, 42, false, 1⟩, ⟨1, 448, 21, 10, true, 1⟩,
  ⟨2, 448, 10, 21, true, 0⟩, ⟨1, 416, 37, 18, false, 1⟩, ⟨2, 448, 10, 37, false, 0⟩,
  ⟨2, 448, 18, 37, false, 0⟩, ⟨1, 400, 41, 20, false, 1⟩, ⟨2, 416, 18, 41, false, 0⟩,
  ⟨0, 400, 41, 4, true, 1⟩, ⟨1, 416, 18, 9, true, 0⟩, ⟨2, 448, 18, 41, false, 0⟩,
  ⟨1, 448, 18, 9, true, 0⟩, ⟨2, 448, 5, 18, true, 1⟩, ⟨2, 448, 20, 41, false, 0⟩,
  ⟨1, 448, 20, 9, true, 0⟩, ⟨2, 448, 9, 18, true, 1⟩, ⟨1, 448, 14, 21, false, 0⟩,
  ⟨2, 400, 20, 42, false, 1⟩, ⟨0, 448, 14, 5, true, 0⟩, ⟨1, 400, 20, 10, true, 1⟩,
  ⟨2, 448, 12, 42, false, 1⟩, ⟨1, 448, 12, 10, true, 1⟩, ⟨2, 416, 9, 20, true, 1⟩,
  ⟨0, 448, 14, 9, false, 0⟩, ⟨1, 400, 20, 18, false, 1⟩, ⟨1, 448, 12, 18, false, 1⟩,
  ⟨2, 416, 9, 36, false, 1⟩, ⟨2, 448, 9, 20, true, 1⟩, ⟨1, 416, 36, 18, false, 1⟩,
  ⟨2, 448, 9, 36, false, 1⟩, ⟨2, 448, 17, 36, false, 1⟩, ⟨2, 448, 10, 20, true, 0⟩,
  ⟨2, 448, 10, 36, false, 0⟩, ⟨2, 448, 18, 36, false, 0⟩, ⟨1, 416, 35, 21, false, 1⟩,
  ⟨2, 448, 7, 42, false, 1⟩, ⟨0, 448, 19, 5, true, 1⟩, ⟨1, 448, 7, 10, true, 1⟩,
  ⟨2, 328, 69, 42, false, 1⟩, ⟨1, 392, 37, 10, true, 1⟩, ⟨2, 400, 10, 21, true, 0⟩,
  ⟨0, 448, 19, 9, false, 1⟩, ⟨1, 448, 7, 18, false, 1⟩, ⟨1, 392, 37, 18, false, 1⟩,
  ⟨2, 400, 10, 37, false, 0⟩, ⟨2, 448, 19, 42, false, 1⟩, ⟨1, 448, 19, 10, true, 1⟩,
  ⟨2, 448, 6, 21, true, 0⟩, ⟨1, 416, 35, 18, false, 1⟩, ⟨2, 448, 6, 37, false, 0⟩,
  ⟨0, 448, 19, 10, false, 2⟩, ⟨1, 448, 7, 20, false, 1⟩, ⟨0, 448, 7, 4, true, 1⟩,
  ⟨1, 392, 37, 20, false, 1⟩, ⟨2, 400, 10, 41, false, 0⟩, ⟨0, 392, 37, 4, true, 1⟩,
  ⟨1, 400, 10, 9, true, 0⟩, ⟨1, 416, 35, 20, false, 1⟩, ⟨2, 448, 6, 41, false, 0⟩,
  ⟨0, 448, 19, 4, true, 1⟩, ⟨1, 448, 6, 9, true, 0⟩, ⟨2, 448, 10, 41, false, 0⟩,
  ⟨1, 448, 10, 9, true, 0⟩, ⟨2, 416, 4, 18, true, 1⟩, ⟨2, 448, 4, 18, true, 1⟩,
  ⟨2, 448, 8, 18, true, 1⟩, ⟨1, 400, 40, 21, false, 1⟩, ⟨2, 416, 17, 42, false, 2⟩,
  ⟨0, 400, 40, 5, true, 1⟩, ⟨1, 416, 17, 10, true, 2⟩, ⟨2, 448, 17, 42, false, 2⟩,
  ⟨1, 448, 17, 10, true, 2⟩, ⟨2, 448, 3, 21, true, 1⟩, ⟨0, 448, 20, 9, false, 1⟩,
  ⟨1, 448, 9, 18, false, 2⟩, ⟨1, 416, 33, 18, false, 2⟩, ⟨2, 448, 3, 37, false, 1⟩,
  ⟨2, 416, 19, 42, false, 1⟩, ⟨1, 416, 19, 10, true, 1⟩, ⟨2, 328, 34, 21, true, 0⟩,
  ⟨1, 448, 11, 18, false, 1⟩, ⟨2, 392, 18, 37, false, 0⟩, ⟨0, 448, 20, 10, false, 2⟩,
  ⟨1, 448, 9, 20, false, 2⟩, ⟨0, 448, 9, 4, true, 2⟩, ⟨1, 416, 33, 20, false, 2⟩,
  ⟨2, 448, 3, 41, false, 1⟩, ⟨0, 448, 17, 4, true, 2⟩, ⟨1, 448, 3, 9, true, 1⟩,
  ⟨1, 448, 11, 20, false, 1⟩, ⟨2, 392, 18, 41, false, 0⟩, ⟨0, 448, 11, 4, true, 1⟩,
  ⟨1, 392, 18, 9, true, 0⟩, ⟨2, 400, 5, 18, true, 1⟩, ⟨2, 448, 9, 21, true, 1⟩,
  ⟨2, 448, 9, 37, false, 1⟩, ⟨2, 448, 17, 37, false, 1⟩, ⟨1, 400, 40, 20, false, 1⟩,
  ⟨2, 416, 17, 41, false, 1⟩, ⟨0, 400, 40, 4, true, 1⟩, ⟨1, 416, 17, 9, true, 1⟩,
  ⟨2, 448, 17, 41, false, 1⟩, ⟨1, 448, 17, 9, true, 1⟩, ⟨2, 448, 3, 18, true, 1⟩,
  ⟨1, 448, 9, 21, false, 2⟩, ⟨0, 448, 9, 5, true, 2⟩, ⟨1, 416, 33, 21, false, 2⟩,
  ⟨2, 448, 3, 42, false, 2⟩, ⟨0, 448, 17, 5, true, 2⟩, ⟨1, 448, 3, 10, true, 2⟩,
  ⟨0, 448, 17, 9, false, 2⟩, ⟨1, 448, 3, 18, false, 2⟩, ⟨1, 448, 11, 21, false, 1⟩,
  ⟨2, 392, 18, 42, false, 1⟩, ⟨0, 448, 11, 5, true, 1⟩, ⟨1, 392, 18, 10, true, 1⟩,
  ⟨2, 448, 6, 42, false, 1⟩, ⟨1, 448, 6, 10, true, 1⟩, ⟨2, 400, 5, 20, true, 1⟩,
  ⟨0, 448, 11, 9, false, 1⟩, ⟨1, 392, 18, 18, false, 1⟩, ⟨1, 448, 6, 18, false, 1⟩,
  ⟨2, 400, 5, 36, false, 1⟩, ⟨2, 448, 3, 20, true, 1⟩, ⟨2, 448, 3, 36, false, 1⟩,
  ⟨2, 448, 18, 42, false, 1⟩, ⟨1, 448, 18, 10, true, 1⟩, ⟨2, 448, 5, 20, true, 1⟩,
  ⟨1, 416, 34, 18, false, 1⟩, ⟨2, 448, 5, 36, false, 1⟩, ⟨2, 416, 8, 21, true, 1⟩,
  ⟨2, 416, 8, 37, false, 1⟩, ⟨2, 448, 8, 21, true, 1⟩, ⟨2, 448, 8, 37, false, 1⟩,
  ⟨2, 448, 16, 37, false, 1⟩, ⟨0, 448, 21, 10, false, 2⟩, ⟨1, 448, 10, 20, false, 1⟩,
  ⟨0, 448, 10, 4, true, 1⟩, ⟨1, 416, 34, 20, false, 1⟩, ⟨2, 448, 4, 41, false, 1⟩,
  ⟨0, 448, 18, 4, true, 1⟩, ⟨1, 448, 4, 9, true, 1⟩, ⟨2, 416, 16, 41, false, 1⟩,
  ⟨1, 416, 16, 9, true, 1⟩, ⟨1, 448, 16, 9, true, 1⟩, ⟨2, 448, 1, 18, true, 2⟩,
  ⟨2, 416, 9, 21, true, 1⟩, ⟨2, 416, 9, 37, false, 1⟩, ⟨2, 416, 10, 37, false, 0⟩,
  ⟨2, 448, 5, 41, false, 1⟩, ⟨1, 448, 5, 9, true, 1⟩, ⟨2, 392, 9, 18, true, 1⟩,
  ⟨1, 448, 10, 21, false, 1⟩, ⟨0, 448, 10, 5, true, 1⟩, ⟨1, 416, 34, 21, false, 1⟩,
  ⟨2, 448, 4, 42, false, 2⟩, ⟨0, 448, 18, 5, true, 1⟩, ⟨1, 448, 4, 10, true, 2⟩,
  ⟨0, 448, 18, 9, false, 1⟩, ⟨1, 448, 4, 18, false, 2⟩, ⟨2, 416, 16, 42, false, 2⟩,
  ⟨1, 416, 16, 10, true, 2⟩, ⟨2, 448, 16, 42, false, 2⟩, ⟨1, 448, 16, 10, true, 2⟩,
  ⟨2, 448, 1, 20, true, 2⟩, ⟨1, 448, 8, 18, false, 2⟩, ⟨1, 416, 32, 18, false, 2⟩,
  ⟨2, 448, 1, 36, false, 2⟩, ⟨2, 448, 5, 42, false, 2⟩, ⟨1, 448, 5, 10, true, 2⟩,
  ⟨2, 392, 9, 20, true, 1⟩, ⟨1, 448, 5, 18, false, 2⟩, ⟨2, 392, 9, 36, false, 1⟩,
  ⟨2, 416, 8, 20, true, 1⟩, ⟨2, 416, 8, 36, false, 1⟩, ⟨2, 448, 8, 36, false, 1⟩,
  ⟨2, 448, 16, 36, false, 1⟩, ⟨2, 448, 1, 21, true, 2⟩, ⟨2, 448, 1, 37, false, 2⟩,
  ⟨1, 448, 8, 20, false, 2⟩, ⟨0, 448, 8, 4, true, 2⟩, ⟨1, 416, 32, 20, false, 2⟩,
  ⟨2, 448, 1, 41, false, 2⟩, ⟨0, 448, 16, 4, true, 2⟩, ⟨1, 448, 1, 9, true, 2⟩,
  ⟨2, 392, 9, 21, true, 1⟩, ⟨2, 392, 9, 37, false, 1⟩, ⟨2, 448, 5, 37, false, 1⟩,
  ⟨0, 448, 18, 10, false, 2⟩, ⟨1, 448, 5, 20, false, 2⟩, ⟨0, 448, 5, 4, true, 2⟩,
  ⟨1, 448, 6, 20, false, 1⟩, ⟨2, 392, 9, 41, false, 1⟩, ⟨0, 448, 6, 4, true, 1⟩,
  ⟨1, 392, 9, 9, true, 1⟩, ⟨2, 400, 2, 18, true, 1⟩, ⟨2, 448, 2, 18, true, 1⟩,
  ⟨2, 448, 2, 20, true, 1⟩, ⟨2, 448, 2, 36, false, 1⟩, ⟨2, 416, 5, 18, true, 1⟩,
  ⟨2, 324, 66, 36, false, 0⟩, ⟨2, 448, 2, 21, true, 1⟩, ⟨2, 448, 2, 37, false, 1⟩,
  ⟨2, 448, 2, 41, false, 1⟩, ⟨1, 448, 2, 9, true, 1⟩, ⟨2, 448, 0, 18, true, 2⟩,
  ⟨2, 324, 66, 37, false, 0⟩, ⟨2, 324, 66, 41, false, 0⟩, ⟨1, 388, 34, 9, true, 0⟩,
  ⟨2, 392, 4, 18, true, 1⟩, ⟨2, 448, 0, 20, true, 2⟩, ⟨2, 448, 0, 36, false, 2⟩,
  ⟨2, 448, 2, 42, false, 2⟩, ⟨1, 448, 2, 10, true, 2⟩, ⟨1, 448, 2, 18, false, 2⟩,
  ⟨2, 324, 66, 42, false, 1⟩, ⟨1, 388, 34, 10, true, 1⟩, ⟨2, 392, 4, 20, true, 1⟩,
  ⟨1, 388, 34, 18, false, 1⟩, ⟨2, 392, 4, 36, false, 1⟩, ⟨2, 448, 4, 36, false, 1⟩,
  ⟨2, 324, 33, 18, true, 1⟩, ⟨2, 324, 33, 20, true, 1⟩, ⟨2, 388, 17, 36, false, 1⟩,
  ⟨2, 324, 33, 21, true, 1⟩, ⟨2, 388, 17, 37, false, 1⟩, ⟨2, 388, 17, 41, false, 1⟩,
  ⟨1, 388, 17, 9, true, 1⟩, ⟨2, 392, 2, 18, true, 1⟩, ⟨2, 388, 8, 18, true, 1⟩,
  ⟨2, 388, 8, 20, true, 1⟩, ⟨2, 388, 8, 36, false, 1⟩, ⟨2, 388, 4, 18, true, 1⟩,
  ⟨2, 322, 65, 36, false, 1⟩, ⟨2, 322, 32, 18, true, 1⟩]

private theorem reach_wf : reach.all RowState.wf = true := by decide +kernel

private theorem reach_closed : reach.all (fun σ => [false, true].all (fun zb => [false, true].all
    (fun sb => !σ.inOK zb sb ||
      (σ.stepOK zb sb && σ.outOK zb sb && reach.contains (σ.next zb sb))))) = true := by
  decide +kernel

private theorem reach_step {σ : RowState} (hσ : σ ∈ reach) {zb sb : Bool}
    (h : σ.inOK zb sb = true) :
    σ.stepOK zb sb = true ∧ σ.outOK zb sb = true ∧ σ.next zb sb ∈ reach := by
  have h2 := List.all_eq_true.mp reach_closed σ hσ
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
  have h3 : (!σ.inOK zb sb ||
      (σ.stepOK zb sb && σ.outOK zb sb && reach.contains (σ.next zb sb))) = true := by
    cases zb <;> cases sb
    · exact h2.1.1
    · exact h2.1.2
    · exact h2.2.1
    · exact h2.2.2
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at h3
  exact ⟨h3.1.1, h3.1.2, h3.2⟩

private theorem reach_good {σ : RowState} (hσ : σ ∈ reach) :
    σ.hol < 512 ∧ σ.ks < 512 ∧ σ.kz < 512 ∧ σ.phi ≤ 2 ∧ σ.ophi ≤ 2 ∧
      σ.hol.testBit 0 = false := by
  have h := List.all_eq_true.mp reach_wf σ hσ
  simp only [RowState.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem stepOK_spec {σ : RowState} {zb : Bool} (h : σ.stepOK zb false = true) :
    σ.cand zb (σ.pick zb) = true ∧ 1 ≤ σ.pick zb ∧ σ.pick zb < 9 ∧
      ∀ i, i < σ.pick zb → σ.cand zb i = false := by
  simp only [RowState.stepOK, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem testBit_ge_nine {n i : ℕ} (hn : n < 512) (hi : 9 ≤ i) : n.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (by
    calc (512 : ℕ) = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi))

private theorem next_hol (σ : RowState) (zb : Bool) (i : ℕ) :
    (σ.next zb false).hol.testBit i =
      (decide (9 = i + 1) || (σ.hol.testBit (i + 1) ^^ decide (σ.pick zb = i + 1))) := by
  simp only [RowState.next, Bool.false_eq_true, ite_false, Nat.testBit_div_two, Nat.testBit_or,
    Nat.testBit_xor, Nat.testBit_two_pow]
  cases σ.hol.testBit (i + 1) <;> simp [Bool.or_comm]

private theorem next_ks (σ : RowState) (zb sb : Bool) (i : ℕ) :
    (σ.next zb sb).ks.testBit i = if sb then σ.ks.testBit (i + 1) else
      (σ.ks.testBit (i + 2) || decide (σ.pick zb = i + 2)) := by
  cases sb
  · simp only [RowState.next, RowState.ksn, Bool.false_eq_true, ite_false]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_div_two_pow, Nat.testBit_or,
      Nat.testBit_two_pow]
  · simp only [RowState.next, RowState.ksn, ite_true, Nat.testBit_div_two]

private theorem next_kz (σ : RowState) (zb sb : Bool) (i : ℕ) :
    (σ.next zb sb).kz.testBit i =
      ((σ.kzn zb).testBit (i + if sb then 1 else 2)) := by
  cases sb
  · simp only [RowState.next, Bool.false_eq_true, ite_false]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_div_two_pow]
  · simp only [RowState.next, ite_true, Nat.testBit_div_two]

private theorem kzn_bit (σ : RowState) (zb : Bool) (j : ℕ) :
    (σ.kzn zb).testBit j = (σ.kz.testBit j || (!zb && decide (σ.phi + 5 = j))) := by
  cases zb
  · simp [RowState.kzn, Nat.testBit_or, Nat.testBit_two_pow]
  · simp [RowState.kzn]

private theorem ksn_bit (σ : RowState) (zb sb : Bool) (j : ℕ) :
    (σ.ksn zb sb).testBit j = (σ.ks.testBit j || (!sb && decide (σ.pick zb = j))) := by
  cases sb
  · simp [RowState.ksn, Nat.testBit_or, Nat.testBit_two_pow]
  · simp [RowState.ksn]

/-! ### The real rows read through the machine -/

private noncomputable def nS : ℕ → ℕ
  | 0 => 0
  | x + 1 => nS x + if x ≤ oRow x then 1 else 0

private theorem nS_succ (x : ℕ) : nS (x + 1) = nS x + if x ≤ oRow x then 1 else 0 := rfl

private theorem nS_mono {u v : ℕ} (h : u ≤ v) : nS u ≤ nS v := by
  induction v with
  | zero => rw [Nat.le_zero.mp h]
  | succ v ih =>
    rcases Nat.lt_or_ge u (v + 1) with h' | h'
    · have := ih (by omega)
      rw [nS_succ]
      omega
    · rw [show u = v + 1 by omega]

private noncomputable def beta (x : ℕ) : ℕ := x + nS x

private theorem beta_succ (x : ℕ) :
    beta (x + 1) = beta x + if x ≤ oRow x then 2 else 1 := by
  unfold beta
  rw [nS_succ]
  split_ifs <;> omega

/-- The diagonal `nS x + h ≥ 0` is used by no one position `(u, oRow u)` with `u < x` and
`u ≤ oRow u`. -/
private def Hole (x : ℕ) (h : ℤ) : Prop :=
  0 ≤ (nS x : ℤ) + h ∧ ∀ u, u < x → u ≤ oRow u → (oRow u : ℤ) - u ≠ nS x + h

/-- A one position `(u, oRow u)` with `u < x ≤ oRow u` has its column at `beta x + k`. -/
private def SMark (x : ℕ) (k : ℤ) : Prop :=
  ∃ u, u < x ∧ x ≤ oRow u ∧ (oRow u : ℤ) = beta x + k

/-- A zero position `(u, zRow u)` with `u < x ≤ zRow u` has its column at `beta x + k`. -/
private def ZMark (x : ℕ) (k : ℤ) : Prop :=
  ∃ u, u < x ∧ x ≤ zRow u ∧ (zRow u : ℤ) = beta x + k

private noncomputable def phiP : ℕ → ℤ
  | 0 => 0
  | q + 1 => phiP q + (if oRow q < q then 1 else 0) - (if zRow q < q then 1 else 0)

private theorem phiP_succ (q : ℕ) :
    phiP (q + 1) = phiP q + (if oRow q < q then 1 else 0) - (if zRow q < q then 1 else 0) :=
  rfl

private theorem phiP_eq (x : ℕ) : phiP x = nZ x - nS x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [phiP_succ, ih, nZ_succ, nS_succ]
    split_ifs <;> push_cast <;> omega

private def Faithful (x : ℕ) (σ : RowState) : Prop :=
  (σ.phi : ℤ) = nZ x - nS x + 1 ∧
  (∀ i, i < 9 → (σ.hol.testBit i = true ↔ Hole x ((i : ℤ) - 6))) ∧
  (∀ i, i < 9 → (σ.ks.testBit i = true ↔ SMark x ((i : ℤ) - 6))) ∧
  (∀ i, i < 9 → (σ.kz.testBit i = true ↔ ZMark x ((i : ℤ) - 6))) ∧
  (∀ h : ℤ, h < -6 → ¬ Hole x h) ∧ (∀ h : ℤ, 3 ≤ h → Hole x h) ∧
  (∀ k : ℤ, 3 ≤ k → ¬ SMark x k) ∧ (∀ k : ℤ, 3 ≤ k → ¬ ZMark x k) ∧
  (σ.pzb = true ↔ zRow (x - 1) < x - 1) ∧
  (σ.ophi : ℤ) = phiP (beta x - 5) + 1

private theorem cand_iff (σ : RowState) (zb : Bool) (i : ℕ) :
    σ.cand zb i = true ↔
      σ.hol.testBit i = true ∧ σ.ks.testBit i = false ∧ (zb = false → i ≠ σ.phi + 5) := by
  cases zb <;> simp [RowState.cand, and_assoc]

/-- At a row `x ≤ oRow x`, the machine's choice gives the column of the one position. -/
private theorem oRow_step (x : ℕ) (σ : RowState) (hF : Faithful x σ) (hn : 6 ≤ nS x)
    (hx : x ≤ oRow x) (zb : Bool) (hzb : zb = decide (zRow x < x))
    (hp : σ.cand zb (σ.pick zb) = true) (he1 : 1 ≤ σ.pick zb) (he9 : σ.pick zb < 9)
    (hmin : ∀ i, i < σ.pick zb → σ.cand zb i = false) :
    oRow x = beta x + σ.pick zb - 6 := by
  obtain ⟨hphi, hhol, hks, -, hlow, -, -, -, -, -⟩ := hF
  have hpe := (cand_iff σ zb _).mp hp
  have hb : beta x = x + nS x := rfl
  have key_hole := (hhol _ he9).mp hpe.1
  have key_ks : ¬ SMark x ((σ.pick zb : ℤ) - 6) := fun h => by
    have := (hks _ he9).mpr h
    rw [hpe.2.1] at this
    exact Bool.false_ne_true this
  have hzup : ¬ zRow x < x → zRow x = x + nZ x := fun h => zRow_up x (by omega)
  have hspec := oRow_spec x
  apply le_antisymm
  · apply oRow_le
    · intro heq
      by_cases hzx : zRow x < x
      · omega
      · have hz := hzup hzx
        have hzb' : zb = false := by simp [hzb, hzx]
        have := hpe.2.2 hzb'
        omega
    · intro u hu
      constructor
      · intro heq
        by_cases hxu : x ≤ oRow u
        · exact key_ks ⟨u, hu, hxu, by rw [heq]; omega⟩
        · omega
      · intro heq
        by_cases hu' : u ≤ oRow u
        · exact key_hole.2 u hu hu' (by omega)
        · omega
  · refine Nat.le_of_not_lt fun hlt => ?_
    have hused : ¬ Hole x ((oRow x : ℤ) - beta x) → False := by
      intro hnh
      simp only [Hole, not_and, not_forall, not_not] at hnh
      obtain ⟨u, hu, hu', heq⟩ := hnh (by omega)
      exact (hspec.2 u hu).2 (by omega)
    by_cases hlo : (oRow x : ℤ) - beta x < -6
    · exact hused (hlow _ hlo)
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (oRow x : ℤ) - beta x + 6 by omega)
      have hie : i < σ.pick zb := by omega
      have hpi := hmin i hie
      have hi9 : i < 9 := by omega
      have hh : (i : ℤ) - 6 = (oRow x : ℤ) - beta x := by omega
      by_cases hb1 : σ.hol.testBit i = true
      · by_cases hb2 : σ.ks.testBit i = true
        · obtain ⟨u, hu, -, heq⟩ := (hks i hi9).mp hb2
          exact (hspec.2 u hu).1 (by omega)
        · have hzb' : zb = false ∧ i = σ.phi + 5 := by
            by_contra hc
            have : σ.cand zb i = true := (cand_iff σ zb i).mpr
              ⟨hb1, by simpa using hb2, fun hz hi' => hc ⟨hz, hi'⟩⟩
            rw [hpi] at this
            exact Bool.false_ne_true this
          have hzx : ¬ zRow x < x := by
            intro h
            have := hzb'.1
            simp [hzb, h] at this
          have hz := hzup hzx
          exact hspec.1 (by omega)
      · exact hused (by rw [← hh]; exact fun h => hb1 ((hhol i hi9).mpr h))

private theorem hole_succ_a (x : ℕ) (hx : x ≤ oRow x) (h : ℤ) :
    Hole (x + 1) h ↔ Hole x (h + 1) ∧ (oRow x : ℤ) - x ≠ nS x + (h + 1) := by
  have hn : nS (x + 1) = nS x + 1 := by rw [nS_succ, ite_eq_left hx]
  unfold Hole
  rw [hn]
  push_cast
  constructor
  · rintro ⟨h0, hall⟩
    refine ⟨⟨by omega, fun u hu hu' => ?_⟩, ?_⟩
    · have := hall u (by omega) hu'
      omega
    · have := hall x (by omega) hx
      omega
  · rintro ⟨⟨h0, hall⟩, hx'⟩
    refine ⟨by omega, fun u hu hu' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · have := hall u hu hu'
      omega
    · omega

private theorem hole_succ_b (x : ℕ) (hx : oRow x < x) (h : ℤ) :
    Hole (x + 1) h ↔ Hole x h := by
  have hn : nS (x + 1) = nS x := by rw [nS_succ, ite_eq_right (by omega)]; rfl
  unfold Hole
  rw [hn]
  constructor
  · rintro ⟨h0, hall⟩
    exact ⟨h0, fun u hu hu' => hall u (by omega) hu'⟩
  · rintro ⟨h0, hall⟩
    refine ⟨h0, fun u hu hu' => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · exact hall u hu hu'
    · omega

private theorem sMark_succ_a (x : ℕ) (hn : 6 ≤ nS x) (hx : x ≤ oRow x) (k : ℤ) (hk : -6 ≤ k) :
    SMark (x + 1) k ↔ SMark x (k + 2) ∨ (oRow x : ℤ) = beta x + (k + 2) := by
  have hb : beta (x + 1) = beta x + 2 := by rw [beta_succ, ite_eq_left hx]
  have hb' : beta x = x + nS x := rfl
  unfold SMark
  rw [hb]
  push_cast
  constructor
  · rintro ⟨u, hu, hxu, heq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · exact Or.inl ⟨u, hu, by omega, by omega⟩
    · exact Or.inr (by omega)
  · rintro (⟨u, hu, hxu, heq⟩ | heq)
    · exact ⟨u, by omega, by omega, by omega⟩
    · exact ⟨x, by omega, by omega, by omega⟩

private theorem sMark_succ_b (x : ℕ) (hn : 6 ≤ nS x) (hx : oRow x < x) (k : ℤ) (hk : -6 ≤ k) :
    SMark (x + 1) k ↔ SMark x (k + 1) := by
  have hb : beta (x + 1) = beta x + 1 := by rw [beta_succ, ite_eq_right (by omega)]
  have hb' : beta x = x + nS x := rfl
  unfold SMark
  rw [hb]
  push_cast
  constructor
  · rintro ⟨u, hu, hxu, heq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · exact ⟨u, hu, by omega, by omega⟩
    · omega
  · rintro ⟨u, hu, hxu, heq⟩
    exact ⟨u, by omega, by omega, by omega⟩

private theorem nZ_pos (x : ℕ) (hx : 1 ≤ x) : 1 ≤ nZ x := by
  have h1 : nZ 1 = 1 := by rw [nZ_succ, ite_eq_left (Nat.zero_le _)]; rfl
  have := nZ_mono hx
  omega

private theorem zMark_succ (x : ℕ) (hn : 6 ≤ nS x) (hx1 : 1 ≤ x) (k : ℤ) (hk : -6 ≤ k) (st : ℕ)
    (hst1 : 1 ≤ st) (hst : beta (x + 1) = beta x + st) :
    ZMark (x + 1) k ↔ ZMark x (k + st) ∨ (x ≤ zRow x ∧ (zRow x : ℤ) = beta x + (k + st)) := by
  have hb' : beta x = x + nS x := rfl
  have hzup : x ≤ zRow x → zRow x = x + nZ x := zRow_up x
  have hpos := nZ_pos x hx1
  unfold ZMark
  rw [hst]
  push_cast
  constructor
  · rintro ⟨u, hu, hxu, heq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
    · exact Or.inl ⟨u, hu, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨u, hu, hxu, heq⟩ | ⟨hxz, heq⟩)
    · exact ⟨u, by omega, by omega, by omega⟩
    · have := hzup hxz
      exact ⟨x, by omega, by omega, by omega⟩

/-- The finished columns `beta x - 6 + j` hold the larger coordinate of a one position exactly
when the machine's bit `j` says so. -/
private theorem emit_s (x : ℕ) (hn : 6 ≤ nS x) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : beta x - 6 + j + 6 ≤ beta (x + 1))
    (hall : ∀ d : ℤ, 0 ≤ d → d ≤ (nS (x + 1) : ℤ) - 6 →
      ∃ u, u < x + 1 ∧ u ≤ oRow u ∧ (oRow u : ℤ) - u = d) :
    oRow (beta x - 6 + j) < beta x - 6 + j ↔
      SMark x ((j : ℤ) - 6) ∨ (x ≤ oRow x ∧ (oRow x : ℤ) = beta x + ((j : ℤ) - 6)) := by
  have hb' : beta x = x + nS x := rfl
  have hb1 : beta (x + 1) = x + 1 + nS (x + 1) := rfl
  set q := beta x - 6 + j with hq
  constructor
  · intro hlt
    have hinv := oRow_oRow q
    rcases lt_trichotomy (oRow q) x with h | h | h
    · exact Or.inl ⟨oRow q, h, by omega, by rw [hinv]; omega⟩
    · rw [h] at hinv
      exact Or.inr ⟨by omega, by rw [hinv]; omega⟩
    · exfalso
      obtain ⟨w, hw, hw', hd⟩ := hall ((q : ℤ) - oRow q) (by omega) (by omega)
      have := ((oRow_spec (oRow q)).2 w (by omega)).2
      rw [hinv] at this
      omega
  · rintro (⟨u, hu, hxu, heq⟩ | ⟨hxo, heq⟩)
    · have : oRow u = q := by omega
      rw [← this, oRow_oRow]
      omega
    · have : oRow x = q := by omega
      rw [← this, oRow_oRow]
      omega

private theorem emit_z (x : ℕ) (hn : 6 ≤ nS x) (j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : beta x - 6 + j + 6 ≤ beta (x + 1))
    (hphi : -1 ≤ (nZ (x + 1) : ℤ) - nS (x + 1)) :
    zRow (beta x - 6 + j) < beta x - 6 + j ↔
      ZMark x ((j : ℤ) - 6) ∨ (x ≤ zRow x ∧ (zRow x : ℤ) = beta x + ((j : ℤ) - 6)) := by
  have hb' : beta x = x + nS x := rfl
  have hb1 : beta (x + 1) = x + 1 + nS (x + 1) := rfl
  set q := beta x - 6 + j with hq
  constructor
  · intro hlt
    have hinv := zRow_zRow q
    rcases lt_trichotomy (zRow q) x with h | h | h
    · exact Or.inl ⟨zRow q, h, by omega, by rw [hinv]; omega⟩
    · rw [h] at hinv
      exact Or.inr ⟨by omega, by rw [hinv]; omega⟩
    · exfalso
      have hup := zRow_up (zRow q) (by omega)
      rw [hinv] at hup
      have := nZ_mono (show x + 1 ≤ zRow q by omega)
      omega
  · rintro (⟨u, hu, hxu, heq⟩ | ⟨hxo, heq⟩)
    · have : zRow u = q := by omega
      rw [← this, zRow_zRow]
      omega
    · have : zRow x = q := by omega
      rw [← this, zRow_zRow]
      omega

private theorem ite_zb (x : ℕ) :
    (if decide (zRow x < x) = true then 0 else 1) = if x ≤ zRow x then 1 else 0 := by
  by_cases h : zRow x < x
  · simp [h, show ¬ x ≤ zRow x by omega]
  · simp [h, show x ≤ zRow x by omega]

private theorem ite_sb (x : ℕ) :
    (if decide (oRow x < x) = true then 0 else 1) = if x ≤ oRow x then 1 else 0 := by
  by_cases h : oRow x < x
  · simp [h, show ¬ x ≤ oRow x by omega]
  · simp [h, show x ≤ oRow x by omega]

private theorem ite_toNat {P : Prop} [Decidable P] {b : Bool} (h : P ↔ b = true) :
    (if P then (1 : ℤ) else 0) = (b.toNat : ℤ) := by
  cases b <;> simp_all

private theorem step_phi (x : ℕ) (σ : RowState) (hphi : (σ.phi : ℤ) = nZ x - nS x + 1)
    (hin : σ.inOK (decide (zRow x < x)) (decide (oRow x < x)) = true) :
    ((σ.next (decide (zRow x < x)) (decide (oRow x < x))).phi : ℤ) =
      nZ (x + 1) - nS (x + 1) + 1 := by
  simp only [RowState.inOK, Bool.and_eq_true, decide_eq_true_eq] at hin
  simp only [RowState.next]
  rw [nZ_succ, nS_succ]
  rcases Nat.lt_or_ge (zRow x) x with h1 | h1 <;> rcases Nat.lt_or_ge (oRow x) x with h2 | h2
  · simp [h1, h2, Nat.not_le.mpr h1, Nat.not_le.mpr h2] at hin ⊢; omega
  · simp [h1, h2, Nat.not_le.mpr h1, Nat.not_lt.mpr h2] at hin ⊢; omega
  · simp [h1, h2, Nat.not_lt.mpr h1, Nat.not_le.mpr h2] at hin ⊢; omega
  · simp [h1, h2, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2] at hin ⊢; omega

/-- In a row `x ≤ oRow x` the machine output matches the next row. -/
private theorem step_a (x : ℕ) (hx1 : 1 ≤ x) (hn : 6 ≤ nS x) (σ : RowState) (hσ : σ ∈ reach)
    (hF : Faithful x σ) (hxa : x ≤ oRow x)
    (hin : σ.inOK (decide (zRow x < x)) false = true) :
    Faithful (x + 1) (σ.next (decide (zRow x < x)) false) ∧
      |phiP (beta x - 5 + 1)| ≤ 1 ∧ |phiP (beta x - 5 + 2)| ≤ 1 := by
  set zb := decide (zRow x < x) with hzb
  obtain ⟨hstep, hout, hnext⟩ := reach_step hσ hin
  obtain ⟨hp, he1, he9, hmin⟩ := stepOK_spec hstep
  have hoe := oRow_step x σ hF hn hxa zb hzb hp he1 he9 hmin
  obtain ⟨-, hks512, hkz512, hphi2, -, hbit0⟩ := reach_good hσ
  obtain ⟨-, -, -, hphi2', -, hbit0'⟩ := reach_good hnext
  have hsbx : decide (oRow x < x) = false := by simp; omega
  have hphi' := step_phi x σ hF.1 (by rw [hsbx]; exact hin)
  rw [hsbx] at hphi'
  obtain ⟨hphi, hhol, hks, hkz, hlow, hhigh, hksh, hkzh, -, hophi⟩ := hF
  have hb' : beta x = x + nS x := rfl
  have hbs : beta (x + 1) = beta x + 2 := by rw [beta_succ, ite_eq_left hxa]
  have hns : nS (x + 1) = nS x + 1 := by rw [nS_succ, ite_eq_left hxa]
  have hpe := (cand_iff σ zb _).mp hp
  have hzup : x ≤ zRow x → zRow x = x + nZ x := zRow_up x
  -- holes
  have hhol' : ∀ i, i < 9 →
      ((σ.next zb false).hol.testBit i = true ↔ Hole (x + 1) ((i : ℤ) - 6)) := by
    intro i hi
    rw [next_hol, hole_succ_a x hxa]
    by_cases hi8 : i = 8
    · subst hi8
      simp only [show (9 : ℕ) = 8 + 1 from rfl, decide_true, Bool.true_or, true_iff]
      exact ⟨hhigh _ (by norm_num), by omega⟩
    · have h1 := hhol (i + 1) (by omega)
      push_cast at h1
      rw [show (i : ℤ) + 1 - 6 = (i : ℤ) - 6 + 1 by ring] at h1
      by_cases hei : σ.pick zb = i + 1
      · rw [hei] at hpe
        simp only [hpe.1, hei, decide_true, Bool.xor_true, Bool.not_true, Bool.or_false,
          decide_eq_true_eq]
        constructor
        · intro h; omega
        · rintro ⟨-, h⟩; exact absurd (by omega) h
      · simp only [hei, decide_false, Bool.xor_false, show ¬ 9 = i + 1 by omega, Bool.false_or]
        rw [h1]
        constructor
        · intro h; exact ⟨h, by omega⟩
        · exact fun h => h.1
  have hlow' : ∀ h : ℤ, h < -6 → ¬ Hole (x + 1) h := by
    intro h hh hc
    rw [hole_succ_a x hxa] at hc
    by_cases h6 : h + 1 < -6
    · exact hlow _ h6 hc.1
    · have h0 : h + 1 = ((0 : ℕ) : ℤ) - 6 := by omega
      rw [h0] at hc
      have := (hhol 0 (by norm_num)).mpr hc.1
      rw [hbit0] at this
      exact Bool.false_ne_true this
  have hhigh' : ∀ h : ℤ, 3 ≤ h → Hole (x + 1) h := by
    intro h hh
    rw [hole_succ_a x hxa]
    exact ⟨hhigh _ (by omega), by omega⟩
  -- columns of the one positions
  have hks' : ∀ i, i < 9 →
      ((σ.next zb false).ks.testBit i = true ↔ SMark (x + 1) ((i : ℤ) - 6)) := by
    intro i hi
    rw [next_ks, sMark_succ_a x hn hxa _ (by omega)]
    simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hi2 : i + 2 < 9
    · have h1 := hks (i + 2) hi2
      push_cast at h1
      rw [show (i : ℤ) + 2 - 6 = (i : ℤ) - 6 + 2 by ring] at h1
      rw [h1]
      exact or_congr Iff.rfl ⟨fun h => by omega, fun h => by omega⟩
    · rw [testBit_ge_nine hks512 (by omega)]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · intro h; omega
      · rintro (h | h)
        · exact absurd h (hksh _ (by omega))
        · omega
  have hksh' : ∀ k : ℤ, 3 ≤ k → ¬ SMark (x + 1) k := by
    intro k hk hc
    rw [sMark_succ_a x hn hxa _ (by omega)] at hc
    rcases hc with hc | hc
    · exact hksh _ (by omega) hc
    · omega
  -- columns of the zero positions
  have hkz' : ∀ i, i < 9 →
      ((σ.next zb false).kz.testBit i = true ↔ ZMark (x + 1) ((i : ℤ) - 6)) := by
    intro i hi
    rw [next_kz, kzn_bit, zMark_succ x hn hx1 _ (by omega) 2 (by norm_num) hbs]
    simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    have hzbx : zb = false ↔ x ≤ zRow x := by simp [hzb]
    rw [hzbx]
    by_cases hi2 : i + 2 < 9
    · have h1 := hkz (i + 2) hi2
      push_cast at h1
      rw [show (i : ℤ) + 2 - 6 = (i : ℤ) - 6 + 2 by ring] at h1
      rw [h1]
      refine or_congr Iff.rfl ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
      · have := hzup h; push_cast; omega
      · have := hzup h; omega
    · rw [testBit_ge_nine hkz512 (by omega)]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨h, h'⟩; omega
      · rintro (h | ⟨h, h'⟩)
        · exact absurd h (hkzh _ (by omega))
        · have := hzup h; omega
  have hkzh' : ∀ k : ℤ, 3 ≤ k → ¬ ZMark (x + 1) k := by
    intro k hk hc
    rw [zMark_succ x hn hx1 _ (by omega) 2 (by norm_num) hbs] at hc
    rcases hc with hc | ⟨h, h'⟩
    · exact hkzh _ (by omega) hc
    · have := hzup h; omega
  -- the finished columns
  have hall : ∀ d : ℤ, 0 ≤ d → d ≤ (nS (x + 1) : ℤ) - 6 →
      ∃ u, u < x + 1 ∧ u ≤ oRow u ∧ (oRow u : ℤ) - u = d := by
    intro d hd0 hd
    have hnh : ¬ Hole (x + 1) (d - nS (x + 1)) := by
      by_cases h6 : d - nS (x + 1) < -6
      · exact hlow' _ h6
      · intro hc
        have h0 : d - (nS (x + 1) : ℤ) = ((0 : ℕ) : ℤ) - 6 := by omega
        rw [h0] at hc
        have := (hhol' 0 (by norm_num)).mpr hc
        rw [hbit0'] at this
        exact Bool.false_ne_true this
    simp only [Hole, not_and, not_forall, not_not] at hnh
    obtain ⟨u, hu, hu', heq⟩ := hnh (by omega)
    exact ⟨u, hu, hu', by omega⟩
  have hphiZ : -1 ≤ (nZ (x + 1) : ℤ) - nS (x + 1) := by omega
  have es : ∀ j, 1 ≤ j → j ≤ 2 →
      (oRow (beta x - 6 + j) < beta x - 6 + j ↔ (σ.ksn zb false).testBit j = true) := by
    intro j hj1 hj2
    rw [emit_s x hn j hj1 (by omega) hall, ksn_bit]
    simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    rw [← hks j (by omega)]
    exact or_congr Iff.rfl ⟨fun h => by omega, fun h => ⟨hxa, by omega⟩⟩
  have ez : ∀ j, 1 ≤ j → j ≤ 2 →
      (zRow (beta x - 6 + j) < beta x - 6 + j ↔ (σ.kzn zb).testBit j = true) := by
    intro j hj1 hj2
    rw [emit_z x hn j hj1 (by omega) hphiZ, kzn_bit]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [← hkz j (by omega)]
    have hzbx : zb = false ↔ x ≤ zRow x := by simp [hzb]
    rw [hzbx]
    refine or_congr Iff.rfl ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
    · have := hzup h; omega
    · have := hzup h; omega
  have hq1 : beta x - 5 = beta x - 6 + 1 := by omega
  have hq2 : beta x - 5 + 1 = beta x - 6 + 2 := by omega
  have p1 := phiP_succ (beta x - 6 + 1)
  have p2 := phiP_succ (beta x - 6 + 2)
  have e1s := es 1 le_rfl (by norm_num)
  have e2s := es 2 (by norm_num) le_rfl
  have e1z := ez 1 le_rfl (by norm_num)
  have e2z := ez 2 (by norm_num) le_rfl
  simp only [RowState.outOK, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hout
  obtain ⟨⟨ho1, ho2⟩, ho3, ho4⟩ := hout
  have ho1' : (σ.o1 zb false : ℤ) = phiP (beta x - 5 + 1) + 1 := by
    rw [show beta x - 5 + 1 = beta x - 6 + 1 + 1 by omega, phiP_succ, ite_toNat e1s,
      ite_toNat e1z, ← hq1]
    unfold RowState.o1
    rw [Nat.cast_sub ho1]
    push_cast
    rw [hophi]
    ring
  have ho2' : ((σ.next zb false).ophi : ℤ) = phiP (beta x - 5 + 2) + 1 := by
    simp only [RowState.next, Bool.false_eq_true, ite_false]
    rw [show beta x - 5 + 2 = beta x - 6 + 2 + 1 by omega, phiP_succ, ite_toNat e2s,
      ite_toNat e2z, ← hq2]
    rw [Nat.cast_sub ho3]
    push_cast
    rw [ho1']
    ring
  have hon : (σ.next zb false).ophi ≤ 2 := by
    simp only [RowState.next, Bool.false_eq_true, ite_false]
    exact ho4
  refine ⟨⟨hphi', hhol', hks', hkz', hlow', hhigh', hksh', hkzh', ?_, ?_⟩, ?_, ?_⟩
  · simp [RowState.next, hzb]
  · rw [ho2', hbs, show beta x + 2 - 5 = beta x - 5 + 2 by omega]
  · rw [abs_le]
    constructor <;> omega
  · rw [abs_le]
    constructor <;> omega

/-- In a row `oRow x < x` the machine output matches the next row. -/
private theorem step_b (x : ℕ) (hx1 : 1 ≤ x) (hn : 6 ≤ nS x) (σ : RowState) (hσ : σ ∈ reach)
    (hF : Faithful x σ) (hxb : oRow x < x)
    (hin : σ.inOK (decide (zRow x < x)) true = true) :
    Faithful (x + 1) (σ.next (decide (zRow x < x)) true) ∧ |phiP (beta x - 5 + 1)| ≤ 1 := by
  set zb := decide (zRow x < x) with hzb
  obtain ⟨-, hout, hnext⟩ := reach_step hσ hin
  obtain ⟨-, hks512, hkz512, hphi2, -, hbit0⟩ := reach_good hσ
  have hsbx : decide (oRow x < x) = true := by simp; omega
  have hphi' := step_phi x σ hF.1 (by rw [hsbx]; exact hin)
  rw [hsbx] at hphi'
  obtain ⟨hphi, hhol, hks, hkz, hlow, hhigh, hksh, hkzh, -, hophi⟩ := hF
  have hb' : beta x = x + nS x := rfl
  have hbs : beta (x + 1) = beta x + 1 := by rw [beta_succ, ite_eq_right (by omega)]
  have hns : nS (x + 1) = nS x := by rw [nS_succ, ite_eq_right (by omega)]; rfl
  have hzup : x ≤ zRow x → zRow x = x + nZ x := zRow_up x
  have hhol' : ∀ i, i < 9 →
      ((σ.next zb true).hol.testBit i = true ↔ Hole (x + 1) ((i : ℤ) - 6)) := by
    intro i hi
    rw [hole_succ_b x hxb]
    simp only [RowState.next, ite_true]
    exact hhol i hi
  have hlow' : ∀ h : ℤ, h < -6 → ¬ Hole (x + 1) h := fun h hh => by
    rw [hole_succ_b x hxb]; exact hlow h hh
  have hhigh' : ∀ h : ℤ, 3 ≤ h → Hole (x + 1) h := fun h hh => by
    rw [hole_succ_b x hxb]; exact hhigh h hh
  have hks' : ∀ i, i < 9 →
      ((σ.next zb true).ks.testBit i = true ↔ SMark (x + 1) ((i : ℤ) - 6)) := by
    intro i hi
    rw [next_ks, sMark_succ_b x hn hxb _ (by omega)]
    simp only [ite_true]
    by_cases hi1 : i + 1 < 9
    · have h1 := hks (i + 1) hi1
      push_cast at h1
      rw [show (i : ℤ) + 1 - 6 = (i : ℤ) - 6 + 1 by ring] at h1
      exact h1
    · rw [testBit_ge_nine hks512 (by omega)]
      simp only [Bool.false_eq_true, false_iff]
      exact hksh _ (by omega)
  have hksh' : ∀ k : ℤ, 3 ≤ k → ¬ SMark (x + 1) k := by
    intro k hk hc
    rw [sMark_succ_b x hn hxb _ (by omega)] at hc
    exact hksh _ (by omega) hc
  have hzbx : zb = false ↔ x ≤ zRow x := by simp [hzb]
  have hkz' : ∀ i, i < 9 →
      ((σ.next zb true).kz.testBit i = true ↔ ZMark (x + 1) ((i : ℤ) - 6)) := by
    intro i hi
    rw [next_kz, kzn_bit, zMark_succ x hn hx1 _ (by omega) 1 le_rfl hbs]
    simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [hzbx]
    by_cases hi1 : i + 1 < 9
    · have h1 := hkz (i + 1) hi1
      push_cast at h1
      rw [show (i : ℤ) + 1 - 6 = (i : ℤ) - 6 + 1 by ring] at h1
      rw [h1]
      refine or_congr Iff.rfl ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
      · have := hzup h; push_cast; omega
      · have := hzup h; omega
    · rw [testBit_ge_nine hkz512 (by omega)]
      simp only [Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨h, h'⟩; omega
      · rintro (h | ⟨h, h'⟩)
        · exact absurd h (hkzh _ (by omega))
        · have := hzup h; omega
  have hkzh' : ∀ k : ℤ, 3 ≤ k → ¬ ZMark (x + 1) k := by
    intro k hk hc
    rw [zMark_succ x hn hx1 _ (by omega) 1 le_rfl hbs] at hc
    rcases hc with hc | ⟨h, h'⟩
    · exact hkzh _ (by omega) hc
    · have := hzup h; omega
  have hall : ∀ d : ℤ, 0 ≤ d → d ≤ (nS (x + 1) : ℤ) - 6 →
      ∃ u, u < x + 1 ∧ u ≤ oRow u ∧ (oRow u : ℤ) - u = d := by
    intro d hd0 hd
    have hnh : ¬ Hole (x + 1) (d - nS (x + 1)) := by
      by_cases h6 : d - nS (x + 1) < -6
      · exact hlow' _ h6
      · intro hc
        have h0 : d - (nS (x + 1) : ℤ) = ((0 : ℕ) : ℤ) - 6 := by omega
        rw [h0] at hc
        have := (hhol' 0 (by norm_num)).mpr hc
        simp only [RowState.next, ite_true] at this
        rw [hbit0] at this
        exact Bool.false_ne_true this
    simp only [Hole, not_and, not_forall, not_not] at hnh
    obtain ⟨u, hu, hu', heq⟩ := hnh (by omega)
    exact ⟨u, hu, hu', by omega⟩
  have hphiZ : -1 ≤ (nZ (x + 1) : ℤ) - nS (x + 1) := by omega
  have e1s : oRow (beta x - 6 + 1) < beta x - 6 + 1 ↔ (σ.ksn zb true).testBit 1 = true := by
    rw [emit_s x hn 1 le_rfl (by omega) hall, ksn_bit]
    simp only [Bool.not_true, Bool.false_and, Bool.or_false]
    rw [← hks 1 (by norm_num)]
    exact ⟨fun h => h.elim id fun h' => absurd h'.1 (by omega), Or.inl⟩
  have e1z : zRow (beta x - 6 + 1) < beta x - 6 + 1 ↔ (σ.kzn zb).testBit 1 = true := by
    rw [emit_z x hn 1 le_rfl (by omega) hphiZ, kzn_bit]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rw [← hkz 1 (by norm_num), hzbx]
    refine or_congr Iff.rfl ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
    · have := hzup h; omega
    · have := hzup h; omega
  have hq1 : beta x - 5 = beta x - 6 + 1 := by omega
  simp only [RowState.outOK, Bool.true_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hout
  obtain ⟨ho1, ho2⟩ := hout
  have ho1' : (σ.o1 zb true : ℤ) = phiP (beta x - 5 + 1) + 1 := by
    rw [show beta x - 5 + 1 = beta x - 6 + 1 + 1 by omega, phiP_succ, ite_toNat e1s,
      ite_toNat e1z, ← hq1]
    unfold RowState.o1
    rw [Nat.cast_sub ho1]
    push_cast
    rw [hophi]
    ring
  have hon : (σ.next zb true).ophi = σ.o1 zb true := by simp only [RowState.next, ite_true]
  refine ⟨⟨hphi', hhol', hks', hkz', hlow', hhigh', hksh', hkzh', ?_, ?_⟩, ?_⟩
  · simp [RowState.next, hzb]
  · rw [hon, ho1', hbs, show beta x + 1 - 5 = beta x - 5 + 1 by omega]
  · rw [abs_le]
    constructor <;> omega

/-! ### The first rows, and the induction along the rows -/

private def zT : List ℕ := [0, 2, 1, 5, 7, 3, 10, 4, 13, 15, 6, 18, 20, 8, 23, 9, 26, 28, 11, 31]

private def oT : List ℕ := [1, 0, 2, 6, 8, 7, 3, 5, 4, 14, 16, 19, 21, 20, 9, 25, 10, 29, 31, 11]

private def zFree (x y : ℕ) : Bool :=
  (List.range x).all fun u => zT.getD u 0 != y && zT.getD u 0 + x != y + u

private def oFree (x y : ℕ) : Bool :=
  y != zT.getD x 0 && (List.range x).all fun u => oT.getD u 0 != y && oT.getD u 0 + x != y + u

private theorem zT_ok : (List.range 20).all (fun x => zFree x (zT.getD x 0) &&
    (List.range (zT.getD x 0)).all (fun y => !zFree x y)) = true := by
  decide +kernel

private theorem oT_ok : (List.range 20).all (fun x => oFree x (oT.getD x 0) &&
    (List.range (oT.getD x 0)).all (fun y => !oFree x y)) = true := by
  decide +kernel

private theorem zRow_table (x : ℕ) (hx : x < 20) : zRow x = zT.getD x 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hok := List.all_eq_true.mp zT_ok x (List.mem_range.mpr hx)
    simp only [zFree, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at hok
    apply le_antisymm
    · apply zRow_le
      intro u hu
      rw [ih u hu (by omega)]
      exact hok.1 u hu
    · refine Nat.le_of_not_lt fun hlt => ?_
      have h2 := hok.2 (zRow x) hlt
      simp only [List.all_eq_false, List.mem_range] at h2
      obtain ⟨u, hu, h3⟩ := h2
      have := zRow_spec x u hu
      rw [ih u hu (by omega)] at this
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
      exact h3 ⟨this.1, this.2⟩

private theorem oRow_table (x : ℕ) (hx : x < 20) : oRow x = oT.getD x 0 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hok := List.all_eq_true.mp oT_ok x (List.mem_range.mpr hx)
    simp only [oFree, Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at hok
    have hz := zRow_table x hx
    apply le_antisymm
    · apply oRow_le
      · rw [hz]; exact hok.1.1
      · intro u hu
        rw [ih u hu (by omega)]
        exact hok.1.2 u hu
    · refine Nat.le_of_not_lt fun hlt => ?_
      have h2 := hok.2 (oRow x) hlt
      have hs := oRow_spec x
      simp only [Bool.and_eq_false_iff, List.all_eq_false, List.mem_range, bne_eq_false_iff_eq]
        at h2
      rcases h2 with h2 | ⟨u, hu, h3⟩
      · exact hs.1 (by rw [hz]; exact h2)
      · have := hs.2 u hu
        rw [ih u hu (by omega)] at this
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
        exact h3 ⟨this.1, this.2⟩

private def cntT (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cntT l x + if x ≤ l.getD x 0 then 1 else 0

private def phiT : ℕ → ℤ
  | 0 => 0
  | q + 1 => phiT q + (if oT.getD q 0 < q then 1 else 0) - (if zT.getD q 0 < q then 1 else 0)

private theorem nZ_table (x : ℕ) (hx : x ≤ 20) : nZ x = cntT zT x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [nZ_succ, ih (by omega), zRow_table x (by omega)]; rfl

private theorem nS_table (x : ℕ) (hx : x ≤ 20) : nS x = cntT oT x := by
  induction x with
  | zero => rfl
  | succ x ih => rw [nS_succ, ih (by omega), oRow_table x (by omega)]; rfl

private theorem phiP_table (q : ℕ) (hq : q ≤ 20) : phiP q = phiT q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [phiP_succ, ih (by omega), zRow_table q (by omega), oRow_table q (by omega)]
    rfl

private theorem nS_ten : nS 10 = 6 := by rw [nS_table 10 (by norm_num)]; decide

private theorem nZ_ten : nZ 10 = 7 := by rw [nZ_table 10 (by norm_num)]; decide

private theorem beta_ten : beta 10 = 16 := by unfold beta; rw [nS_ten]

private def σ₀ : RowState := ⟨2, 448, 16, 41, false, 1⟩

private theorem σ₀_mem : σ₀ ∈ reach := List.mem_cons_self

private theorem hole_ten (h : ℤ) :
    Hole 10 h ↔ 0 ≤ 6 + h ∧ ∀ u, u < 10 → u ≤ oT.getD u 0 → (oT.getD u 0 : ℤ) - u ≠ 6 + h := by
  unfold Hole
  rw [nS_ten]
  push_cast
  refine and_congr Iff.rfl (forall_congr' fun u => ?_)
  constructor
  · intro h1 hu; rw [← oRow_table u (by omega)]; exact h1 hu
  · intro h1 hu; rw [oRow_table u (by omega)]; exact h1 hu

private theorem sMark_ten (k : ℤ) :
    SMark 10 k ↔ ∃ u, u < 10 ∧ 10 ≤ oT.getD u 0 ∧ (oT.getD u 0 : ℤ) = 16 + k := by
  unfold SMark
  rw [beta_ten]
  push_cast
  refine exists_congr fun u => ⟨fun ⟨hu, h1, h2⟩ => ?_, fun ⟨hu, h1, h2⟩ => ?_⟩
  · rw [oRow_table u (by omega)] at h1 h2; exact ⟨hu, h1, h2⟩
  · rw [← oRow_table u (by omega)] at h1 h2; exact ⟨hu, h1, h2⟩

private theorem zMark_ten (k : ℤ) :
    ZMark 10 k ↔ ∃ u, u < 10 ∧ 10 ≤ zT.getD u 0 ∧ (zT.getD u 0 : ℤ) = 16 + k := by
  unfold ZMark
  rw [beta_ten]
  push_cast
  refine exists_congr fun u => ⟨fun ⟨hu, h1, h2⟩ => ?_, fun ⟨hu, h1, h2⟩ => ?_⟩
  · rw [zRow_table u (by omega)] at h1 h2; exact ⟨hu, h1, h2⟩
  · rw [← zRow_table u (by omega)] at h1 h2; exact ⟨hu, h1, h2⟩

private theorem base_faithful : Faithful 10 σ₀ := by
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h hh hc => ?_, fun h hh => ?_,
    fun k hk hc => ?_, fun k hk hc => ?_, ?_, ?_⟩
  · rw [nZ_ten, nS_ten]; rfl
  · rw [hole_ten]
    revert i
    decide
  · rw [sMark_ten]
    revert i
    decide
  · rw [zMark_ten]
    revert i
    decide
  · rw [hole_ten] at hc; omega
  · rw [hole_ten]
    refine ⟨by omega, fun u hu _ => ?_⟩
    have : ∀ u, u < 10 → oT.getD u 0 ≤ u + 5 := by decide
    have := this u hu
    omega
  · rw [sMark_ten] at hc
    obtain ⟨u, hu, -, h2⟩ := hc
    have : ∀ u, u < 10 → oT.getD u 0 ≤ 18 := by decide
    have := this u hu
    omega
  · rw [zMark_ten] at hc
    obtain ⟨u, hu, -, h2⟩ := hc
    have : ∀ u, u < 10 → zT.getD u 0 ≤ 18 := by decide
    have := this u hu
    omega
  · rw [zRow_table 9 (by norm_num)]; decide
  · rw [beta_ten, phiP_table 11 (by norm_num)]; rfl

private theorem inOK_of (x : ℕ) (hx : 1 ≤ x) (σ : RowState) (hF : Faithful x σ)
    (hc : |phiP (x + 1)| ≤ 1) :
    σ.inOK (decide (zRow x < x)) (decide (oRow x < x)) = true := by
  obtain ⟨hphi, -, -, -, -, -, -, -, hpzb, -⟩ := hF
  have hpe := phiP_eq (x + 1)
  rw [nZ_succ, nS_succ] at hpe
  rw [abs_le] at hc
  have hiso : zRow x < x → σ.pzb = false := by
    intro h
    have := zRow_iso (x - 1)
    rw [show x - 1 + 1 = x by omega] at this
    cases hp : σ.pzb
    · rfl
    · exact absurd h (this (hpzb.mp hp))
  simp only [RowState.inOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  rcases Nat.lt_or_ge (zRow x) x with h1 | h1 <;> rcases Nat.lt_or_ge (oRow x) x with h2 | h2
  · simp only [h1, h2, Nat.not_le.mpr h1, Nat.not_le.mpr h2, decide_true, ite_true,
      ite_false] at hpe ⊢
    exact ⟨⟨Or.inr (hiso h1), by omega⟩, by omega⟩
  · simp only [h1, Nat.not_lt.mpr h2, Nat.not_le.mpr h1, h2, decide_true, ite_true,
      ite_false] at hpe ⊢
    exact ⟨⟨Or.inr (hiso h1), by omega⟩, by omega⟩
  · simp only [Nat.not_lt.mpr h1, h1, h2, Nat.not_le.mpr h2, decide_false, ite_true,
      ite_false] at hpe ⊢
    exact ⟨⟨by simp, by omega⟩, by omega⟩
  · simp only [Nat.not_lt.mpr h1, h1, Nat.not_lt.mpr h2, h2, decide_false, ite_true,
      ite_false] at hpe ⊢
    exact ⟨⟨by simp, by omega⟩, by omega⟩

private theorem main_inv (x : ℕ) (hx : 10 ≤ x) :
    ∃ σ ∈ reach, Faithful x σ ∧ ∀ q, q + 5 < beta x → |phiP (q + 1)| ≤ 1 := by
  induction x, hx using Nat.le_induction with
  | base =>
    refine ⟨σ₀, σ₀_mem, base_faithful, fun q hq => ?_⟩
    rw [beta_ten] at hq
    rw [phiP_table (q + 1) (by omega)]
    have : ∀ q, q < 11 → |phiT (q + 1)| ≤ 1 := by decide
    exact this q (by omega)
  | succ x hx ih =>
    obtain ⟨σ, hσ, hF, hC⟩ := ih
    have hn : 6 ≤ nS x := by have := nS_mono hx; rw [nS_ten] at this; exact this
    have hb' : beta x = x + nS x := rfl
    have hin := inOK_of x (by omega) σ hF (hC x (by omega))
    by_cases hxa : x ≤ oRow x
    · have hsb : decide (oRow x < x) = false := by simp; omega
      rw [hsb] at hin
      obtain ⟨hF', hc1, hc2⟩ := step_a x (by omega) hn σ hσ hF hxa hin
      have hbs : beta (x + 1) = beta x + 2 := by rw [beta_succ, ite_eq_left hxa]
      refine ⟨_, (reach_step hσ hin).2.2, hF', fun q hq => ?_⟩
      rcases Nat.lt_or_ge (q + 5) (beta x) with h | h
      · exact hC q h
      · rcases Nat.lt_or_ge q (beta x - 4) with h' | h'
        · rw [show q = beta x - 5 by omega]; exact hc1
        · rw [show q + 1 = beta x - 5 + 2 by omega]; exact hc2
    · have hsb : decide (oRow x < x) = true := by simp; omega
      rw [hsb] at hin
      obtain ⟨hF', hc1⟩ := step_b x (by omega) hn σ hσ hF (by omega) hin
      have hbs : beta (x + 1) = beta x + 1 := by rw [beta_succ, ite_eq_right hxa]
      refine ⟨_, (reach_step hσ hin).2.2, hF', fun q hq => ?_⟩
      rcases Nat.lt_or_ge (q + 5) (beta x) with h | h
      · exact hC q h
      · rw [show q = beta x - 5 by omega]; exact hc1

/-! ### Distances to the zero positions -/

private theorem sq_le (a b : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : -4 ≤ b ∧ b ≤ 4) :
    a ^ 2 + b ^ 2 ≤ 20 := by
  nlinarith [ha.1, ha.2, hb.1, hb.2]

private def vT : List ℕ := [0, 0, 2, 3, 4, 4, 0, 0, 0, 9]

private theorem near_small : ∀ x, x < 10 → x ≤ oT.getD x 0 → vT.getD x 0 < 20 ∧
    ((x : ℤ) - vT.getD x 0) ^ 2 + ((oT.getD x 0 : ℤ) - zT.getD (vT.getD x 0) 0) ^ 2 ≤ 20 := by
  decide

private theorem near_up (x : ℕ) (hxa : x ≤ oRow x) :
    ∃ v, ((x : ℤ) - v) ^ 2 + ((oRow x : ℤ) - zRow v) ^ 2 ≤ 20 := by
  rcases Nat.lt_or_ge x 10 with hx | hx
  · have ho := oRow_table x (by omega)
    obtain ⟨hv, hd⟩ := near_small x hx (by rw [← ho]; exact hxa)
    exact ⟨vT.getD x 0, by rw [ho, zRow_table _ hv]; exact hd⟩
  · obtain ⟨σ, hσ, hF, hC⟩ := main_inv x hx
    have hn : 6 ≤ nS x := by have := nS_mono hx; rw [nS_ten] at this; exact this
    have hb' : beta x = x + nS x := rfl
    have hin := inOK_of x (by omega) σ hF (hC x (by omega))
    have hsb : decide (oRow x < x) = false := by simp; omega
    rw [hsb] at hin
    obtain ⟨hstep, -, -⟩ := reach_step hσ hin
    obtain ⟨hp, he1, he9, hmin⟩ := stepOK_spec hstep
    have hoe := oRow_step x σ hF hn hxa _ rfl hp he1 he9 hmin
    obtain ⟨-, -, -, hphi2, -, -⟩ := reach_good hσ
    have hphi := hF.1
    by_cases hzx : zRow x < x
    · have h0 : ¬ zRow (x - 1) < x - 1 := fun h => by
        have := zRow_iso (x - 1) h
        rw [show x - 1 + 1 = x by omega] at this
        exact this hzx
      have z1 := zRow_up (x + 1) (by have := zRow_iso x hzx; omega)
      have z0 := zRow_up (x - 1) (by omega)
      have n1 : nZ (x + 1) = nZ x := by rw [nZ_succ, ite_eq_right (by omega)]; rfl
      have n0 : nZ x = nZ (x - 1) + 1 := by
        have := nZ_succ (x - 1)
        rw [show x - 1 + 1 = x by omega] at this
        rw [this, ite_eq_left (by omega)]
      by_cases hD : x + nZ x ≤ oRow x + 3
      · exact ⟨x + 1, sq_le _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
      · exact ⟨x - 1, sq_le _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
    · have z := zRow_up x (by omega)
      by_cases hD : x + nZ x ≤ oRow x + 4
      · exact ⟨x, sq_le _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
      · by_cases hz1 : zRow (x - 1) < x - 1
        · have h2 : ¬ zRow (x - 2) < x - 2 := fun h => by
            have := zRow_iso (x - 2) h
            rw [show x - 2 + 1 = x - 1 by omega] at this
            exact this hz1
          have z2 := zRow_up (x - 2) (by omega)
          have n2 : nZ (x - 1) = nZ (x - 2) + 1 := by
            have := nZ_succ (x - 2)
            rw [show x - 2 + 1 = x - 1 by omega] at this
            rw [this, ite_eq_left (by omega)]
          have n1 : nZ x = nZ (x - 1) := by
            have := nZ_succ (x - 1)
            rw [show x - 1 + 1 = x by omega] at this
            rw [this, ite_eq_right (by omega)]
            rfl
          exact ⟨x - 2, sq_le _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩
        · have z1 := zRow_up (x - 1) (by omega)
          have n1 : nZ x = nZ (x - 1) + 1 := by
            have := nZ_succ (x - 1)
            rw [show x - 1 + 1 = x by omega] at this
            rw [this, ite_eq_left (by omega)]
          exact ⟨x - 1, sq_le _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩⟩

private theorem near_all (x : ℕ) :
    ∃ v, ((x : ℤ) - v) ^ 2 + ((oRow x : ℤ) - zRow v) ^ 2 ≤ 20 := by
  by_cases hx : x ≤ oRow x
  · exact near_up x hx
  · obtain ⟨v, hv⟩ := near_up (oRow x) (by rw [oRow_oRow]; omega)
    refine ⟨zRow v, ?_⟩
    rw [oRow_oRow] at hv
    rw [zRow_zRow]
    linarith

/-- Every position of Grundy number `1` in classical Wythoff's game lies within squared distance
`20` of a P-position (the source's Corollary 1, p. 4). -/
private theorem grundy_one_near_zero (x y : ℕ) (h : wythoffPassGrundy x y false = 1) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 := by
  rw [grundy_one_iff] at h
  subst h
  obtain ⟨v, hv⟩ := near_all x
  exact ⟨v, zRow v, (grundy_zero_iff v (zRow v)).mpr rfl, hv⟩

private theorem corner (x y : ℕ) (hx : x ≤ 8) (hy : y ≤ 8)
    (h : wythoffPassGrundy x y true = 0) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 := by
  have hB := (wythoffPass_pPositions_le_eight x y hx hy).2.1.mp h
  have hA (v w : ℕ) (hv : v ≤ 8) (hw : w ≤ 8) (hm : (v, w) ∈ wythoffPassSetA) :
      wythoffPassGrundy v w false = 0 :=
    (wythoffPass_pPositions_le_eight v w hv hw).1.mpr hm
  rw [mem_wythoffPassSetB_iff] at hB
  rcases hB with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact ⟨0, 0, hA 0 0 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨1, 2, hA 1 2 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨2, 1, hA 2 1 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨3, 5, hA 3 5 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨5, 3, hA 5 3 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨4, 7, hA 4 7 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨7, 4, hA 7 4 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨4, 7, hA 4 7 (by norm_num) (by norm_num) (by decide), by norm_num⟩
  · exact ⟨7, 4, hA 7 4 (by norm_num) (by norm_num) (by decide), by norm_num⟩

end WythoffPassNear

/-- **P-positions with the pass available lie near Wythoff P-positions.** Let
$\mathcal{G}_1(x, y, p)$ be the Grundy number of Wythoff's game with a one-time pass, where $p = 1$
means the pass is still available and $p = 0$ gives classical Wythoff's game. For all natural
numbers $x, y$ with $\mathcal{G}_1(x, y, 1) = 0$ there exist natural numbers $v, w$ with
$\mathcal{G}_1(v, w, 0) = 0$ and $(x - v)^2 + (y - w)^2 \le 20$, that is, $(v, w)$ lies within
Euclidean distance $\sqrt{20}$ of $(x, y)$.

Source: Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
INTEGERS 25 (2025), Article G4, Theorem 5 (`integers-2025-G4-thm-5`). -/
public theorem wythoffPass_pPosition_near_wythoff_pPosition (x y : ℕ)
    (h : wythoffPassGrundy x y true = 0) :
    ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
      ((x : ℤ) - v) ^ 2 + ((y : ℤ) - w) ^ 2 ≤ 20 := by
  by_cases hc : x ≤ 8 ∧ y ≤ 8
  · exact WythoffPassNear.corner x y hc.1 hc.2 h
  · exact WythoffPassNear.grundy_one_near_zero x y
      ((wythoffPassGrundy_true_eq_zero_iff x y (by omega)).mp h)

end MetaMathlibExt
