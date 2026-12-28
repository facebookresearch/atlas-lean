/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: substitution and checking a solution
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.IntArith
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Integer linear programming in fixed dimension: substitution and checking a solution

The integer change of variables `x = W z` and the substitution of a value `k` for the first new
variable turn an instance in dimension `n + 1` into an instance in dimension `n` (`subst`). When the
old instance is valid in dimension `n + 1`, a vector `y` solves the new instance exactly when
`W (k, y)` solves the old one (`sat_subst`). The substitution is polynomial-time
(`isPolyTime_subst`), and so is checking whether an integer vector solves a valid instance (`satB`,
`satB_iff`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

/-! ### Change of variables and substitution -/

/-- **Entry of an integer matrix given by its rows.** For a list $W$ of lists of magnitude–sign
pairs and natural numbers $j, l$, the integer decoded from the $l$-th pair of the $j$-th list, both
counted from $0$, and $0$ when there is no such pair. -/
def matEnt (W : List (List (ℕ × Bool))) (j l : ℕ) : ℤ := rowEnt (W.getD j []) l

/-- **Integer matrix times vector.** For a natural number $n$, a list $W$ of lists of magnitude–sign
pairs and a list $z$ of integers, the list of length $n$ whose entry $j$ is
$\sum_{l < n} W_{jl} z_l$, where missing entries of $W$ and $z$ count as $0$. -/
def matVec (n : ℕ) (W : List (List (ℕ × Bool))) (z : List ℤ) : List ℤ :=
  (List.range n).map fun j => (Finset.range n).sum fun l => matEnt W j l * z.getD l 0

/-- **Length of the product.** For every natural number $n$, every list $W$ of lists of
magnitude–sign pairs and every list $z$ of integers, the product `matVec n W z` has length $n$. -/
theorem length_matVec (n : ℕ) (W : List (List (ℕ × Bool))) (z : List ℤ) :
    (matVec n W z).length = n := by
  simp [matVec]

-- Column `l` of a matrix given by its rows.
private def colOf (W : List (List (ℕ × Bool))) (l : ℕ) : List (ℕ × Bool) :=
  W.map fun row => row.getD l (0, true)

private theorem rowEnt_colOf (W : List (List (ℕ × Bool))) (l j : ℕ) :
    rowEnt (colOf W l) j = matEnt W j l := by
  rw [matEnt, rowEnt, rowEnt, colOf]
  by_cases h : j < W.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ h]
  · have h1 : W.getD j [] = [] := List.getD_eq_default _ _ (by omega)
    have h2 : (W.map fun row => row.getD l (0, true)).getD j (0, true) = (0, true) :=
      List.getD_eq_default _ _ (by simpa using h)
    rw [h1, h2]
    rfl

private theorem isPolyTime_colOf (l : ℕ) :
    IsPolyTime (fun W : List (List (ℕ × Bool)) => colOf W l) :=
  polyListMap (g := fun p : Bool × List (ℕ × Bool) => p.2.getD l (0, true)) (const true) polyId
    (polyListGetD snd (const l) (const _))

-- Entry `l` of the product of the row `a`, read through its first `n + 1` entries with missing
-- entries `0`, and the matrix `W`.
private def rowMat (n : ℕ) (W : List (List (ℕ × Bool))) (a : List (ℕ × Bool)) (l : ℕ) : ℤ :=
  (Finset.range (n + 1)).sum fun j => rowEnt a j * matEnt W j l

private theorem decode_intDot_colOf (n : ℕ) (W : List (List (ℕ × Bool)))
    (a : List (ℕ × Bool)) (l : ℕ) :
    decodeIntILP (intDot (n + 1) (a, colOf W l)) = rowMat n W a l := by
  rw [decode_intDot, rowMat]
  simp only [rowEnt_colOf]

/-- **Substitution in an instance.** For a natural number $n$, an integer matrix $W$ of size $n + 1$
given by its rows, an integer $k$ given by magnitude and sign, and an instance with rows $a_r$ and
right-hand sides $b_r$, the instance obtained by the change of variables $x = W z$ and the
substitution $z_0 = k$. Its row $r$ consists of the entries $1, \dots, n$ of the product $a_r W$ of
the first $n + 1$ entries of $a_r$ with $W$, and its right-hand sides are $b_r - k (a_r W)_0$ for
the rows $a_r$ that have a right-hand side $b_r$. Missing entries of $a_r$ and $W$ count as $0$. -/
@[no_expose] def subst (n : ℕ) (W : List (List (ℕ × Bool))) (k : ℕ × Bool) (i : Inst) : Inst :=
  (i.1.map fun a => (List.range n).map fun l => intDot (n + 1) (a, colOf W (l + 1)),
    (i.1.zip i.2).map fun ae => encodeIntILP
      (decodeIntILP ae.2 - decodeIntILP k * decodeIntILP (intDot (n + 1) (ae.1, colOf W 0))))

/-- **Substitution keeps validity.** If an instance is valid in dimension $n + 1$ (every row has
$n + 1$ entries, and there is one right-hand side per row), then for every integer matrix $W$ given
by its rows and every integer $k$ given by magnitude and sign the instance `subst n W k i` is valid
in dimension $n$. -/
theorem valid_subst {n : ℕ} {i : Inst} (hi : Valid (n + 1) i) (W : List (List (ℕ × Bool)))
    (k : ℕ × Bool) : Valid n (subst n W k i) := by
  refine ⟨fun row hrow => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hrow
    simp
  · simp [subst, hi.2]

-- The left-hand side of constraint `r` at `W z` is that of the row `a W` at `z`.
private theorem sum_ent_matVec (n : ℕ) (W : List (List (ℕ × Bool))) (i : Inst) (r : ℕ)
    (z : List ℤ) :
    (Finset.range (n + 1)).sum (fun j => ent i r j * (matVec (n + 1) W z).getD j 0) =
      (Finset.range (n + 1)).sum (fun l => rowMat n W (i.1.getD r []) l * z.getD l 0) := by
  have h : ∀ j ∈ Finset.range (n + 1), ent i r j * (matVec (n + 1) W z).getD j 0 =
      (Finset.range (n + 1)).sum (fun l => ent i r j * matEnt W j l * z.getD l 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [matVec, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getElem_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rowMat, Finset.sum_mul]
  rfl

/-- **Solutions after a substitution.** Let $i$ be an instance that is valid in dimension $n + 1$,
$W$ an integer matrix of size $n + 1$ given by its rows, $k$ an integer given by magnitude and sign,
and $y$ a list of integers, read as $0$ past its end. Then the vector $W (k, y_0, \dots, y_{n-1})$
satisfies every constraint of $i$ in dimension $n + 1$ exactly when $y$ satisfies every constraint
of the instance `subst n W k i` in dimension $n$. -/
theorem sat_subst {n : ℕ} {i : Inst} (hi : Valid (n + 1) i) (W : List (List (ℕ × Bool)))
    (k : ℕ × Bool) (y : List ℤ) :
    Sat (n + 1) i (matVec (n + 1) W (decodeIntILP k :: y)) ↔ Sat n (subst n W k i) y := by
  have hlen : (subst n W k i).1.length = i.1.length := by simp [subst]
  unfold Sat
  rw [hlen]
  refine forall_congr' fun r => imp_congr_right fun hr => ?_
  have hr2 : r < i.2.length := hi.2 ▸ hr
  have hrow : (subst n W k i).1.getD r [] =
      (List.range n).map fun l => intDot (n + 1) (i.1.getD r [], colOf W (l + 1)) := by
    rw [subst, List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map,
      List.getD_eq_getElem _ _ hr]
  have hent : ∀ l < n, ent (subst n W k i) r l = rowMat n W (i.1.getD r []) (l + 1) := by
    intro l hl
    rw [ent, hrow, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
      List.getElem_range, decode_intDot_colOf]
  have hrhs : rhs (subst n W k i) r = rhs i r - decodeIntILP k * rowMat n W (i.1.getD r []) 0 := by
    rw [rhs, subst, List.getD_eq_getElem _ _ (by simp [hr, hr2]), List.getElem_map,
      List.getElem_zip, decode_encodeIntILP, decode_intDot_colOf, rhs,
      List.getD_eq_getElem _ _ hr2, List.getD_eq_getElem _ _ hr]
  have hsum : (Finset.range n).sum (fun l => ent (subst n W k i) r l * y.getD l 0) =
      (Finset.range n).sum (fun l => rowMat n W (i.1.getD r []) (l + 1) * y.getD l 0) :=
    Finset.sum_congr rfl fun l hl => by rw [hent l (Finset.mem_range.mp hl)]
  rw [sum_ent_matVec, Finset.sum_range_succ', hrhs, hsum]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  constructor <;> intro h <;> linarith

/-- **Substitution in an instance is polynomial-time.** For a fixed natural number $n$, the map
sending an integer matrix $W$ given by its rows, an integer $k$ given by magnitude and sign, and an
instance $i$ to the instance `subst n W k i` is polynomial-time computable. -/
theorem isPolyTime_subst (n : ℕ) :
    IsPolyTime (fun p : (List (List (ℕ × Bool)) × (ℕ × Bool)) × Inst =>
      subst n p.1.1 p.1.2 p.2) := by
  have hrow : IsPolyTime (fun q : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      (List.range n).map fun l => intDot (n + 1) (q.2, colOf q.1 (l + 1))) :=
    (PolyRaw.map_const _ fun l _ => exists_raw (comp2 snd (fst.comp (isPolyTime_colOf (l + 1)))
      (isPolyTime_intDot (n + 1)))).isPolyTime
  have hrhs : IsPolyTime (fun q : (List (List (ℕ × Bool)) × (ℕ × Bool)) ×
      (List (ℕ × Bool) × (ℕ × Bool)) => encodeIntILP (decodeIntILP q.2.2 -
        decodeIntILP q.1.2 * decodeIntILP (intDot (n + 1) (q.2.1, colOf q.1.1 0)))) :=
    (polySubInt ((snd.comp snd).comp isPolyTime_decodeIntILP) (polyMulInt
      ((fst.comp snd).comp isPolyTime_decodeIntILP) ((comp2 (snd.comp fst)
        ((fst.comp fst).comp (isPolyTime_colOf 0)) (isPolyTime_intDot (n + 1))).comp
          isPolyTime_decodeIntILP))).comp isPolyTime_encodeIntILP
  exact pair (polyListMap (fst.comp fst) (snd.comp fst) hrow)
    (polyListMap fst (snd.comp PolyRaw.zip.isPolyTime) hrhs)

/-! ### Checking a candidate solution -/

/-- **Test of a candidate solution.** For a natural number $N$, an instance with rows $a_r$ and
right-hand sides $b_r$, and a list $z$ of magnitude–sign pairs, whether
$\sum_{j < N} a_{rj} z_j \le b_r$ for every row that has a right-hand side, where missing entries
count as $0$. -/
def satB (N : ℕ) (q : Inst × List (ℕ × Bool)) : Bool :=
  (q.1.1.zip q.1.2).all fun ae =>
    decide (decodeIntILP (intDot N (ae.1, q.2)) ≤ decodeIntILP ae.2)

/-- **The test accepts exactly the solutions.** For an instance $i$ that is valid in dimension $N$
and a list $z$ of magnitude–sign pairs, `satB N (i, z)` is true exactly when the vector of the
integers decoded from $z$ satisfies every constraint of $i$ in dimension $N$. -/
theorem satB_iff {N : ℕ} {i : Inst} (hi : Valid N i) (z : List (ℕ × Bool)) :
    satB N (i, z) = true ↔ Sat N i (z.map decodeIntILP) := by
  have hlen := hi.2
  have hterm : ∀ r (hr : r < i.1.length),
      (decide (decodeIntILP (intDot N (i.1[r], z)) ≤ decodeIntILP (i.2[r]'(hlen ▸ hr))) = true ↔
        (Finset.range N).sum (fun j => ent i r j * (z.map decodeIntILP).getD j 0) ≤ rhs i r) := by
    intro r hr
    rw [decide_eq_true_eq, decode_intDot]
    simp only [getD_map_decode, ent, rhs, rowEnt, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ (hlen ▸ hr)]
  simp only [satB, List.all_eq_true]
  constructor
  · intro h r hr
    refine (hterm r hr).1 (h (i.1[r], i.2[r]'(hlen ▸ hr)) ?_)
    rw [List.mem_iff_getElem]
    exact ⟨r, by simp [hlen, hr], by simp⟩
  · intro h ae hae
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hae
    have hr1 : r < i.1.length := by simp at hr; omega
    simpa [List.getElem_zip] using (hterm r hr1).2 (h r hr1)

/-- **Testing a candidate solution is polynomial-time.** For a fixed natural number $N$, the map
`satB N` is polynomial-time computable. On an instance that is valid in dimension $N$ (every row has
$N$ entries, and there is one right-hand side per row), it tests whether a list of magnitude–sign
pairs satisfies every constraint of the instance in dimension $N$. -/
theorem isPolyTime_satB (N : ℕ) : IsPolyTime (satB N) :=
  polyListAll (g := fun p : List (ℕ × Bool) × (List (ℕ × Bool) × (ℕ × Bool)) =>
    decide (decodeIntILP (intDot N (p.2.1, p.1)) ≤ decodeIntILP p.2.2))
    snd (fst.comp PolyRaw.zip.isPolyTime)
    (polyLeInt ((comp2 (snd.comp fst) fst (isPolyTime_intDot N)).comp isPolyTime_decodeIntILP)
      ((snd.comp snd).comp isPolyTime_decodeIntILP))

/-- **Solutions depend on the first coordinates only.** For a natural number $N$, if a list $x$ of
integers, read as $0$ past its end, satisfies every constraint of an instance in dimension $N$, then
so does the list $(x_0, \dots, x_{N-1})$ of length $N$. -/
theorem sat_range_getD {N : ℕ} {i : Inst} {x : List ℤ} (h : Sat N i x) :
    Sat N i ((List.range N).map fun j => x.getD j 0) := by
  intro r hr
  have e : ∀ j ∈ Finset.range N, ent i r j * ((List.range N).map fun j => x.getD j 0).getD j 0 =
      ent i r j * x.getD j 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rw [Finset.sum_congr rfl e]
  exact h r hr

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
