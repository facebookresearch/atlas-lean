/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: the instance with its box
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.VertexList
public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.Box
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Integer linear programming in fixed dimension: the instance with its box

The constraints of an instance in dimension `N` that have a right-hand side, together with the box
constraints `±x_j ≤ 2^w - 1`, `w = boxW N i`, all relaxed from `a ⬝ x ≤ β` to `2 a ⬝ x ≤ 2 β + 1`
(`augRows`). Listing them is polynomial-time (`isPolyTime_augRows`), and their real polyhedron is
bounded (`isBounded_polyOf_augRows`). When the instance is valid in dimension `N`, the integer
points of this polyhedron are solutions (`sat_of_mem_polyOf_augRows`), and every integer solution
whose coordinates have absolute value below `2^w` is one of its interior points
(`mem_interior_polyOf_augRows`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-! ### The bound on the coordinates in the box -/

-- The bound `2^w - 1` on the coordinates in the box.
private def boxMag (N : ℕ) (i : Inst) : ℕ := 2 ^ boxW N i - 1

private theorem isPolyTime_boxMag (N : ℕ) : IsPolyTime (boxMag N) := by
  have hm : IsPolyTime fun i : Inst => i.1.length := polyListLength fst
  have hL : IsPolyTime fun i : Inst => (bitEncode i).length :=
    polyListLength MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  have hw : IsPolyTime (boxW N) := polyMulNat hm (polyAddNat (polyAddNat (polyAddNat
    (const N) hm) (const 3)) (polyMulNat hL (const (N + 2))))
  refine polySubNat (polyPow2Nat hw (.X * (.C N + .X + .C 3 + .X * .C (N + 2))) fun i => ?_)
    (const 1)
  have h : i.1.length ≤ (bitEncode i).length := by
    have := length_le_length_bitEncode i.1
    rw [length_bitEncode_prod]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul h (by gcongr)

/-! ### The box constraints -/

-- The row of length `N` whose entry `k` is `±1` (`+` when the sign is true) if `k = j`, and `0`
-- otherwise.
private def unitRow (N j : ℕ) (s : Bool) : List (ℕ × Bool) :=
  (List.range N).map fun k => if k = j then (1, s) else (0, true)

-- The box constraints `±x_j ≤ M` for the numbers `j` in a list, where `x_j` is read as `0` for
-- `j ≥ N`.
private def boxRows (N M : ℕ) : List ℕ → List Row
  | [] => []
  | j :: js => (unitRow N j true, (M, true)) :: (unitRow N j false, (M, true)) :: boxRows N M js

private theorem isPolyTime_boxRows (N : ℕ) (js : List ℕ) :
    IsPolyTime (fun M : ℕ => boxRows N M js) := by
  induction js with
  | nil => exact const []
  | cons j js ih =>
    exact (pair (pair (const _) (pair polyId (const true)))
      ((pair (pair (const _) (pair polyId (const true))) ih).comp cons)).comp cons

-- The relaxed constraint `2 a ⬝ x ≤ 2 β + 1`, which has the same integer solutions as `a ⬝ x ≤ β`.
private def relaxRow (ae : Row) : Row :=
  (ae.1.map fun e => encodeIntILP (2 * decodeIntILP e), encodeIntILP (2 * decodeIntILP ae.2 + 1))

private theorem isPolyTime_relaxRow : IsPolyTime relaxRow := by
  have h2 := polyMulInt (const (α := ℕ × Bool) 2) isPolyTime_decodeIntILP
  exact pair (polyListMap (g := fun p : Bool × (ℕ × Bool) => encodeIntILP (2 * decodeIntILP p.2))
    (const true) fst (snd.comp (h2.comp isPolyTime_encodeIntILP)))
    ((snd.comp (polyAddInt h2 (const 1))).comp isPolyTime_encodeIntILP)

/-- **Relaxed constraints of an instance and its box.** For a natural number $N$ and an instance
with rows $a_r$ and right-hand sides $b_r$, the list of the constraints
$2 a_r \cdot x \le 2 b_r + 1$ for the rows that have a right-hand side, followed by the constraints
$\pm 2 x_j \le 2 (2^w - 1) + 1$ for $j < N$, where $w$ is the width `boxW N i` of the solution box
of the instance $i$. -/
@[no_expose] def augRows (N : ℕ) (i : Inst) : List Row :=
  (i.1.zip i.2 ++ boxRows N (boxMag N i) (List.range N)).map relaxRow

/-- **The relaxed constraints are polynomial-time.** For a fixed natural number $N$, the map
`augRows N` is polynomial-time computable. It sends an instance to the list of the relaxed
constraints of its rows that have a right-hand side and of its solution box in dimension $N$. -/
theorem isPolyTime_augRows (N : ℕ) : IsPolyTime (augRows N) :=
  polyListMap (g := fun p : Bool × Row => relaxRow p.2) (const true)
    (polyListAppend PolyRaw.zip.isPolyTime ((isPolyTime_boxMag N).comp (isPolyTime_boxRows N _)))
    (snd.comp isPolyTime_relaxRow)

private theorem rowHolds_relaxRow (N : ℕ) (ae : Row) (x : Fin N → ℝ) :
    RowHolds N (relaxRow ae) x ↔
      2 * ∑ j : Fin N, (rowEnt ae.1 j : ℝ) * x j ≤
        2 * (decodeIntILP ae.2 : ℝ) + 1 := by
  have h : ∀ j : Fin N, (rowEnt (ae.1.map fun e => encodeIntILP (2 * decodeIntILP e)) j : ℝ) =
      2 * (rowEnt ae.1 j : ℝ) := by
    intro j
    rw [rowEnt, show ((0 : ℕ), true) = encodeIntILP (2 * decodeIntILP (0, true)) from rfl,
      List.getD_map, decode_encodeIntILP]
    push_cast
    rfl
  simp only [RowHolds, relaxRow, h, decode_encodeIntILP, Finset.mul_sum, mul_assoc]
  push_cast
  rfl

private theorem sum_unitRow (N : ℕ) (j : Fin N) (s : Bool) (x : Fin N → ℝ) :
    ∑ k : Fin N, (rowEnt (unitRow N j s) k : ℝ) * x k =
      if s then x j else -x j := by
  have h : ∀ k : Fin N, (rowEnt (unitRow N j s) k : ℝ) * x k =
      if k = j then (if s then x k else -x k) else 0 := by
    intro k
    rw [rowEnt, unitRow, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getElem_range]
    by_cases hk : k = j
    · subst hk
      cases s <;> simp [decodeIntILP]
    · have hk' : (k : ℕ) ≠ j := fun h => hk (Fin.ext h)
      simp [hk, hk', decodeIntILP]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_ite_eq']
  simp

private theorem mem_boxRows {N M : ℕ} {js : List ℕ} {ae : Row} :
    ae ∈ boxRows N M js ↔ ∃ j ∈ js, ∃ s : Bool, ae = (unitRow N j s, (M, true)) := by
  induction js with
  | nil => simp [boxRows]
  | cons j js ih =>
    simp only [boxRows, List.mem_cons, ih, List.mem_cons]
    constructor
    · rintro (h | h | ⟨k, hk, s, rfl⟩)
      · exact ⟨j, Or.inl rfl, true, h⟩
      · exact ⟨j, Or.inl rfl, false, h⟩
      · exact ⟨k, Or.inr hk, s, rfl⟩
    · rintro ⟨k, hk | hk, s, rfl⟩
      · subst hk
        cases s
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨k, hk, s, rfl⟩)

private theorem relax_box_mem {N : ℕ} {i : Inst} (j : Fin N) (s : Bool) :
    relaxRow (unitRow N j s, (boxMag N i, true)) ∈ augRows N i :=
  List.mem_map_of_mem (List.mem_append_right _ (mem_boxRows.2 ⟨j, List.mem_range.2 j.isLt, s,
    rfl⟩))

private theorem abs_le_of_mem_polyOf_augRows {N : ℕ} {i : Inst} {x : Fin N → ℝ}
    (hx : x ∈ polyOf N (augRows N i)) (j : Fin N) : |x j| ≤ boxMag N i + 1 := by
  have h1 := (rowHolds_relaxRow N _ x).1 (hx _ (relax_box_mem j true))
  have h2 := (rowHolds_relaxRow N _ x).1 (hx _ (relax_box_mem j false))
  rw [sum_unitRow] at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true, decodeIntILP_true] at h1 h2
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The relaxed polyhedron is bounded.** For every natural number $N$ and every instance $i$, the
set of the points of $\mathbb{R}^N$ that satisfy the constraints `augRows N i` is bounded. -/
theorem isBounded_polyOf_augRows (N : ℕ) (i : Inst) :
    Bornology.IsBounded (polyOf N (augRows N i)) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := boxMag N i + 1)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs]
  exact abs_le_of_mem_polyOf_augRows hx j

/-- **The relaxed constraints have full length.** For an instance $i$ that is valid in dimension $N$
(every row has $N$ entries, and there is one right-hand side per row), every constraint of
`augRows N i` has exactly $N$ coefficients. -/
theorem augRows_shape {N : ℕ} {i : Inst} (hi : Valid N i) :
    ∀ ae ∈ augRows N i, ae.1.length = N := by
  intro ae hae
  rw [augRows] at hae
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hae
  simp only [relaxRow, List.length_map]
  rcases List.mem_append.1 hb with h | h
  · exact hi.1 _ (List.of_mem_zip h).1
  · obtain ⟨j, -, s, rfl⟩ := mem_boxRows.1 h
    simp [unitRow]

-- The constraints of the instance and of the box, at an integer point with small coordinates.
private theorem rows_of_sat {N : ℕ} {i : Inst} (hi : Valid N i) {x : List ℤ} (hsat : Sat N i x)
    (hsmall : ∀ z ∈ x, z.natAbs < 2 ^ boxW N i) :
    ∀ ae ∈ i.1.zip i.2 ++ boxRows N (boxMag N i) (List.range N),
      ∑ j : Fin N, (rowEnt ae.1 j : ℝ) * ((x.getD j 0 : ℤ) : ℝ) ≤
        (decodeIntILP ae.2 : ℝ) := by
  intro ae hae
  rcases List.mem_append.1 hae with h | h
  · obtain ⟨r, hr, hrr⟩ := List.getElem_of_mem h
    have hr1 : r < i.1.length := by simp at hr; omega
    have hr2 : r < i.2.length := by rw [hi.2]; exact hr1
    have := hsat r hr1
    rw [List.getElem_zip] at hrr
    subst hrr
    rw [← Finset.sum_range (fun j => (rowEnt (i.1[r]) j : ℝ) *
      ((x.getD j 0 : ℤ) : ℝ))]
    simp only [ent, rhs, List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr2] at this
    exact_mod_cast this
  · obtain ⟨j, hj, s, rfl⟩ := mem_boxRows.1 h
    have hjN : j < N := List.mem_range.1 hj
    rw [show j = ((⟨j, hjN⟩ : Fin N) : ℕ) from rfl, sum_unitRow]
    have hz : (x.getD j 0).natAbs ≤ boxMag N i := by
      by_cases hj : j < x.length
      · have := hsmall (x.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
        simp only [boxMag]
        omega
      · rw [List.getD_eq_default _ _ (by omega)]
        exact Nat.zero_le _
    have hz' : |((x.getD j 0 : ℤ) : ℝ)| ≤ boxMag N i := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hz
    simp only [decodeIntILP_true]
    push_cast
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [neg_abs_le ((x.getD j 0 : ℤ) : ℝ)]
    · simp only [↓reduceIte]
      linarith [le_abs_self ((x.getD j 0 : ℤ) : ℝ)]

/-- **Integer solutions in the box are interior points of the relaxed polyhedron.** Let $i$ be an
instance that is valid in dimension $N$ and $x$ a list of integers that satisfies its constraints
and whose elements have absolute value below $2^w$, where $w$ is the width `boxW N i`. Then the
point $(x_0, \dots, x_{N-1})$, with $x_j = 0$ past the end of $x$, is an interior point of the set
of the points of $\mathbb{R}^N$ that satisfy the constraints `augRows N i`. -/
theorem mem_interior_polyOf_augRows {N : ℕ} {i : Inst} (hi : Valid N i) {x : List ℤ}
    (hsat : Sat N i x) (hsmall : ∀ z ∈ x, z.natAbs < 2 ^ boxW N i) :
    (fun j : Fin N => ((x.getD j 0 : ℤ) : ℝ)) ∈ interior (polyOf N (augRows N i)) := by
  have hrows := rows_of_sat hi hsat hsmall
  set L := i.1.zip i.2 ++ boxRows N (boxMag N i) (List.range N) with hL
  let U : Set (Fin N → ℝ) := ⋂ ae ∈ L.toFinset,
    {y | 2 * ∑ j : Fin N, (rowEnt ae.1 j : ℝ) * y j <
      2 * (decodeIntILP ae.2 : ℝ) + 1}
  have hU : IsOpen U := by
    refine isOpen_biInter_finset fun ae _ => ?_
    exact isOpen_lt (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j))) continuous_const
  refine interior_maximal ?_ hU ?_
  · intro y hy ae hae
    rw [augRows, ← hL] at hae
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hae
    rw [rowHolds_relaxRow]
    exact (Set.mem_iInter₂.1 hy b (List.mem_toFinset.2 hb)).le
  · refine Set.mem_iInter₂.2 fun ae hae => ?_
    have := hrows ae (List.mem_toFinset.1 hae)
    change 2 * _ < _
    linarith

/-- **Integer points of the relaxed polyhedron are small.** Let $N$ be a natural number, $i$ an
instance and $x$ a list of integers, read as $0$ past its end. If the point $(x_0, \dots, x_{N-1})$
satisfies the constraints `augRows N i`, then $|x_j| < 2^w$ for every $j < N$, where $w$ is the
width `boxW N i`. -/
theorem small_of_mem_polyOf_augRows {N : ℕ} {i : Inst} {x : List ℤ}
    (hx : (fun j : Fin N => ((x.getD j 0 : ℤ) : ℝ)) ∈ polyOf N (augRows N i)) :
    ∀ z ∈ (List.range N).map (fun j => x.getD j 0), z.natAbs < 2 ^ boxW N i := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
  have hjN : j < N := List.mem_range.1 hj
  have h1 := (rowHolds_relaxRow N _ _).1 (hx _ (relax_box_mem ⟨j, hjN⟩ true))
  have h2 := (rowHolds_relaxRow N _ _).1 (hx _ (relax_box_mem ⟨j, hjN⟩ false))
  rw [sum_unitRow] at h1 h2
  simp only [↓reduceIte, Bool.false_eq_true, decodeIntILP_true] at h1 h2
  have h1' : 2 * x.getD j 0 ≤ 2 * (boxMag N i : ℤ) + 1 := by exact_mod_cast h1
  have h2' : 2 * -x.getD j 0 ≤ 2 * (boxMag N i : ℤ) + 1 := by exact_mod_cast h2
  have hpos : 0 < 2 ^ boxW N i := Nat.two_pow_pos _
  simp only [boxMag] at h1' h2'
  omega

/-- **Integer points of the relaxed polyhedron are solutions.** Let $i$ be an instance that is valid
in dimension $N$ and $x$ a list of integers, read as $0$ past its end. If the point
$(x_0, \dots, x_{N-1})$ satisfies the constraints `augRows N i`, then $x$ satisfies every constraint
of the instance. -/
theorem sat_of_mem_polyOf_augRows {N : ℕ} {i : Inst} (hi : Valid N i) {x : List ℤ}
    (hx : (fun j : Fin N => ((x.getD j 0 : ℤ) : ℝ)) ∈ polyOf N (augRows N i)) : Sat N i x := by
  intro r hr
  have hr2 : r < i.2.length := by rw [hi.2]; exact hr
  have hmem : (i.1[r], i.2[r]) ∈ i.1.zip i.2 := by
    rw [List.mem_iff_getElem]
    exact ⟨r, by simp [hr, hr2], by simp⟩
  have h := (rowHolds_relaxRow N _ _).1 (hx _ (List.mem_map_of_mem (List.mem_append_left _ hmem)))
  rw [← Finset.sum_range (fun j => (rowEnt (i.1[r]) j : ℝ) *
    ((x.getD j 0 : ℤ) : ℝ))] at h
  simp only [ent, rhs, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hr2]
  have h' : 2 * ((Finset.range N).sum fun j => rowEnt (i.1[r]) j *
      x.getD j 0 : ℤ) ≤ 2 * decodeIntILP (i.2[r]) + 1 := by exact_mod_cast h
  have h'' : ((Finset.range N).sum fun j => rowEnt (i.1[r]) j * x.getD j 0 : ℤ) ≤
      decodeIntILP (i.2[r]) := by omega
  exact h''

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
