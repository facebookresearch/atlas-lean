/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: one step of lattice reduction as a computation
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.RationalGramSchmidt
public import MathlibExt.Analysis.InnerProductSpace.LatticeReductionStep
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Integer linear programming in fixed dimension: one step of lattice reduction as a computation

A rational matrix `M` is given by its rows and an integer matrix `U` by its columns. One step
(`lllStep`) computes the vectors `b_k = M u_k` (`basisQ`, `latBasis_basisQ`), their Gram–Schmidt
vectors (`gsOf`, `qe_gsOf`), and the size reduction of every `b_k` against the earlier vectors by
Babai's sweep. If two adjacent columns violate `‖v_j‖² ≤ 2 ‖v_{j+1}‖²`, the new columns are the
size-reduced ones with the first such pair swapped, and they replace `U` only if the absolute values
of their entries are at most a bound stored in the state. Otherwise the state stays as it is.

On a valid state (`det M ≠ 0`, `det U = ±1`, squared Gram–Schmidt norms at most `B`, and a stored
bound on the absolute values of the entries of every integer vector `x` with `‖M x‖² ≤ (n + 1) B`)
the step either changes nothing, and then the ratio condition holds, or it divides the potential by
at least `4/3` and keeps the state valid (`lllStep_spec`). Iterating the step once more than the
length of the encoded state (`lllIter`) is polynomial-time (`isPolyTime_lllIter`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MetaMathlibExt.BitstringEncoding InnerProductSpace Matrix MathlibExt.LatticeReduction
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

/-- **Columns of an integer matrix.** Lists of lists of magnitude–sign pairs, one list for each
column. -/
abbrev ZCols := List (List (ℕ × Bool))

/-- **Rows of a rational matrix.** Lists of lists of encoded rationals, one list for each row. -/
abbrev QRows := List (List RatEnc)

/-- **Column of an integer matrix given by its columns.** For a list $U$ of lists of magnitude–sign
pairs and a natural number $k$, the $k$-th list, counted from $0$, and the empty list when there are
at most $k$. -/
def zcol (U : ZCols) (k : ℕ) : List (ℕ × Bool) := U.getD k []

/-- **Reading a column is polynomial-time.** For a fixed natural number $k$, the map sending the
list of the columns of an integer matrix to its column $k$, and to the empty list when there is
none, is polynomial-time computable. -/
theorem isPolyTime_zcol (k : ℕ) : IsPolyTime (fun U : ZCols => zcol U k) :=
  polyListGetD polyId (const k) (const [])

/-! ### The computation -/

/-- **Rational vectors of a matrix and integer columns.** For a natural number $N$, a rational
matrix $M$ given by its rows and an integer matrix $U$ given by its columns $u_0, u_1, \dots$, the
list of the $N$ rational vectors $M u_0, \dots, M u_{N-1}$ of length $N$, where both matrices are
read as $N \times N$ matrices with missing entries $0$. -/
def basisQ (N : ℕ) (q : QRows × ZCols) : List (List RatEnc) :=
  (List.range N).map fun k => (List.range N).map fun i =>
    ratDot N (qgv q.1 i, (zcol q.2 k).map ratOfInt)

/-- **The rational vectors are polynomial-time.** For a fixed natural number $N$, the map
`basisQ N`, which sends the rows of a rational $N \times N$ matrix $M$ and the columns $u_k$ of an
integer $N \times N$ matrix to the vectors $M u_0, \dots, M u_{N-1}$, is polynomial-time
computable. -/
theorem isPolyTime_basisQ (N : ℕ) : IsPolyTime (basisQ N) :=
  (PolyRaw.map_const _ fun k _ => PolyRaw.map_const _ fun i _ => exists_raw (comp2
    (fst.comp (isPolyTime_qgv i)) (polyListMap (g := fun p : Bool × (ℕ × Bool) => ratOfInt p.2)
      (const true) (snd.comp (isPolyTime_zcol k)) (snd.comp isPolyTime_ratOfInt))
        (isPolyTime_ratDot N))).isPolyTime

/-- **Rational Gram–Schmidt vectors of a matrix and integer columns.** For a natural number $N$, a
rational matrix $M$ given by its rows and an integer matrix $U$ given by its columns
$u_0, u_1, \dots$, both read as $N \times N$ matrices with missing entries $0$, the list of the $N$
rational Gram–Schmidt vectors of $M u_0, \dots, M u_{N-1}$. -/
def gsOf (N : ℕ) (q : QRows × ZCols) : List (List RatEnc) := gsQ N N (basisQ N q)

/-- **The rational Gram–Schmidt vectors are polynomial-time.** For a fixed natural number $N$, the
map `gsOf N`, which sends the rows of a rational $N \times N$ matrix $M$ and the columns $u_k$ of an
integer $N \times N$ matrix to the Gram–Schmidt vectors of $M u_0, \dots, M u_{N-1}$, is
polynomial-time computable. -/
theorem isPolyTime_gsOf (N : ℕ) : IsPolyTime (gsOf N) :=
  (isPolyTime_basisQ N).comp (isPolyTime_gsQ N N)

-- Babai's coefficients of `b_k` against the earlier vectors.
private def srKappa (N k : ℕ) (q : QRows × ZCols) : List (ℕ × Bool) :=
  (babSweep N k ((basisQ N q, gsOf N q), qgv (basisQ N q) k)).2

private theorem isPolyTime_srKappa (N k : ℕ) : IsPolyTime (srKappa N k) :=
  (comp2 (pair (isPolyTime_basisQ N) (isPolyTime_gsOf N)) ((isPolyTime_basisQ N).comp
    (isPolyTime_qgv k)) (isPolyTime_babSweep N k)).comp snd

-- The integer coefficients `e_l = δ_{lk} - κ_l` of the size-reduced column `k`.
private def srCoef (N k : ℕ) (q : QRows × ZCols) : List (ℕ × Bool) :=
  (List.range N).map fun l => encodeIntILP ((if l = k then 1 else 0) - rowEnt (srKappa N k q) l)

private theorem isPolyTime_srCoef (N k : ℕ) : IsPolyTime (srCoef N k) :=
  (PolyRaw.map_const _ fun l _ => exists_raw ((polySubInt (const _) ((isPolyTime_srKappa N k).comp
    (isPolyTime_rowEnt l))).comp isPolyTime_encodeIntILP)).isPolyTime

/-- **Row of an integer matrix given by its columns.** For natural numbers $N$ and $i$ and a list
$U$ of lists of magnitude–sign pairs, the list of length $N$ whose element $l$ is the $i$-th pair of
the $l$-th list of $U$, both counted from $0$, and the pair $(0, \mathrm{true})$ of the integer $0$
where there is no such pair. -/
def zrow (N i : ℕ) (U : ZCols) : List (ℕ × Bool) :=
  (List.range N).map fun l => (zcol U l).getD i (0, true)

/-- **Reading a row is polynomial-time.** For fixed natural numbers $N$ and $i$, the map `zrow N i`
is polynomial-time computable. It sends the columns of an integer matrix to the first $N$ entries of
its row $i$, where missing entries count as $0$. -/
theorem isPolyTime_zrow (N i : ℕ) : IsPolyTime (zrow N i) :=
  (PolyRaw.map_const _ fun l _ => exists_raw (polyListGetD (isPolyTime_zcol l) (const i)
    (const _))).isPolyTime

-- The size-reduced columns `u'_k = U e^{(k)}`.
private def srCols (N : ℕ) (q : QRows × ZCols) : ZCols :=
  (List.range N).map fun k => (List.range N).map fun i => intDot N (zrow N i q.2, srCoef N k q)

private theorem isPolyTime_srCols (N : ℕ) : IsPolyTime (srCols N) :=
  (PolyRaw.map_const _ fun k _ => PolyRaw.map_const _ fun i _ => exists_raw (comp2
    (snd.comp (isPolyTime_zrow N i)) (isPolyTime_srCoef N k) (isPolyTime_intDot N))).isPolyTime

-- The index of the column that lands at `k` when columns `j` and `j + 1` are swapped.
private def swapIdx (j k : ℕ) : ℕ := if k = j then j + 1 else if k = j + 1 then j else k

-- The first `N` columns with columns `j` and `j + 1` swapped, for `j + 1 < N`.
private def swapCols (N j : ℕ) (U : ZCols) : ZCols :=
  (List.range N).map fun k => zcol U (swapIdx j k)

private theorem isPolyTime_swapCols (N j : ℕ) : IsPolyTime (swapCols N j) :=
  (PolyRaw.map_const _ fun k _ => exists_raw (isPolyTime_zcol (swapIdx j k))).isPolyTime

-- Whether `‖v_j‖² > 2 ‖v_{j+1}‖²`.
private def violB (N j : ℕ) (q : QRows × ZCols) : Bool :=
  !ratEncLe (ratDot N (qgv (gsOf N q) j, qgv (gsOf N q) j))
    (ratEncMul (false, 2, 1) (ratDot N (qgv (gsOf N q) (j + 1), qgv (gsOf N q) (j + 1))))

private theorem isPolyTime_violB (N j : ℕ) : IsPolyTime (violB N j) := by
  have hv : ∀ i, IsPolyTime (fun q : QRows × ZCols => qgv (gsOf N q) i) :=
    fun i => (isPolyTime_gsOf N).comp (isPolyTime_qgv i)
  exact (comp2 (comp2 (hv j) (hv j) (isPolyTime_ratDot N))
    (comp2 (const (false, 2, 1)) (comp2 (hv (j + 1)) (hv (j + 1)) (isPolyTime_ratDot N))
      isPolyTime_ratEncMul) isPolyTime_ratEncLe).comp bnot

-- The new columns: swap at the first violation from position `j` on (`m` positions), or keep `U`.
private def pickW (N : ℕ) : ℕ → ℕ → QRows × ZCols → ZCols
  | 0, _, q => q.2
  | m + 1, j, q => if violB N j q then swapCols N j (srCols N q) else pickW N m (j + 1) q

private theorem isPolyTime_pickW (N m : ℕ) : ∀ j, IsPolyTime (pickW N m j) := by
  induction m with
  | zero => intro j; exact snd
  | succ m ih =>
    intro j
    exact ite (isPolyTime_violB N j) ((isPolyTime_srCols N).comp (isPolyTime_swapCols N j))
      (ih (j + 1))

-- Whether every entry of every column is at most `E2` in absolute value.
private def fitsB (p : ℕ × ZCols) : Bool :=
  p.2.all fun col => col.all fun e => decide (e.1 ≤ p.1)

private theorem isPolyTime_fitsB : IsPolyTime fitsB :=
  polyListAll (g := fun r : ℕ × List (ℕ × Bool) => r.2.all fun e => decide (e.1 ≤ r.1)) fst snd
    (polyListAll (g := fun r : ℕ × (ℕ × Bool) => decide (r.2.1 ≤ r.1)) fst snd
      (polyLeNat (snd.comp fst) fst))

/-- **State of the lattice reduction.** The rows of a rational matrix, the columns of an integer
matrix, a natural number that serves as a bound on the entries of new columns, and a bit string used
as padding. -/
abbrev LState := (QRows × ZCols) × (ℕ × List Bool)

/-- **One lattice reduction step.** For a natural number $n$ and a state with the rows of a rational
matrix $M$, the columns $u_0, u_1, \dots$ of an integer matrix $U$ and the entry bound $E$, both
matrices being read as square matrices of size $n + 1$: let $b_k = M u_k$ for $k \le n$, let
$v_0, \dots, v_n$ be the Gram–Schmidt vectors of $b_0, \dots, b_n$, and let
$u'_k = u_k - \sum_{l < k} \kappa_{kl} u_l$, where the $\kappa_{kl}$ are the integer coefficients of
Babai's nearest-plane sweep of $b_k$ against $b_0, \dots, b_{k-1}$. If $j$ is the least index below
$n$ with $\|v_j\|^2 > 2 \|v_{j+1}\|^2$, the candidate columns are $u'_0, \dots, u'_n$ with $u'_j$
and $u'_{j+1}$ swapped; if there is none, they are the columns of $U$. The step replaces $U$ by the
candidate columns when all their entries have absolute value at most $E$, and otherwise keeps the
state. -/
@[no_expose] def lllStep (n : ℕ) (s : LState) : LState :=
  if fitsB (s.2.1, pickW (n + 1) n 0 s.1) then ((s.1.1, pickW (n + 1) n 0 s.1), s.2) else s

private theorem isPolyTime_lllStep (n : ℕ) : IsPolyTime (lllStep n) := by
  have hp : IsPolyTime (fun s : LState => pickW (n + 1) n 0 s.1) :=
    fst.comp (isPolyTime_pickW (n + 1) n 0)
  exact ite (comp2 (snd.comp fst) hp isPolyTime_fitsB)
    (pair (pair (fst.comp fst) hp) snd) polyId

/-! ### What the step computes -/

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **Integer matrix of a list of columns.** For a natural number $N$ and a list $U$ of lists of
magnitude–sign pairs, the integer $N \times N$ matrix whose entry $(i, k)$ is the integer decoded
from the $i$-th pair of the $k$-th list, both counted from $0$, and $0$ where there is no such
pair. -/
def Umat (N : ℕ) (U : ZCols) : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i k => rowEnt (zcol U k) i

/-- **Real vectors of the rational vectors.** For a natural number $N$, a rational matrix $M$ given
by its rows and an integer matrix $U$ given by its columns, both read as $N \times N$ matrices, the
real vectors of the members of `basisQ N (M, U)` are the vectors $M u_0, \dots, M u_{N-1}$ for the
columns $u_k$ of $U$. -/
theorem latBasis_basisQ (N : ℕ) (q : QRows × ZCols) :
    (fun k : Fin N => qe N (qgv (basisQ N q) k)) = latBasis (Mmat N q.1) (Umat N q.2) := by
  funext k
  apply WithLp.ofLp_injective 2
  funext i
  change (toRat (qg (qgv (basisQ N q) k) i) : ℝ) = (Mmat N q.1 *ᵥ fun l => (Umat N q.2 l k : ℝ)) i
  rw [basisQ, qgv, qgv_range_map k.isLt, qg_range_map i.isLt, toRat_ratDot, Rat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  simp [Matrix.mulVec, dotProduct, Mmat, Umat, toRat_qg_map_ratOfInt]

/-- **Real vectors of the rational Gram–Schmidt vectors.** For a natural number $N$, a rational
matrix $M$ given by its rows and an integer matrix $U$ given by its columns, both read as
$N \times N$ matrices, and $k < N$, the real vector of member $k$ of `gsOf N (M, U)` is the
Gram–Schmidt vector at $k$ of the family $M u_0, \dots, M u_{N-1}$ for the columns $u_k$ of $U$. -/
theorem qe_gsOf (N : ℕ) (q : QRows × ZCols) (k : Fin N) :
    qe N (qgv (gsOf N q) k) = gramSchmidt ℝ (latBasis (Mmat N q.1) (Umat N q.2)) k := by
  rw [gsOf, qe_gsQ N (basisQ N q) N le_rfl k k.isLt, latBasis_basisQ]

-- The size-reduction matrix.
private def Emat (N : ℕ) (q : QRows × ZCols) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun l k => rowEnt (srCoef N k q) l

private theorem Emat_apply (N : ℕ) (q : QRows × ZCols) (l k : Fin N) :
    Emat N q l k = (if l = k then 1 else 0) - rowEnt (srKappa N k q) l := by
  simp only [Emat, Matrix.of_apply, srCoef]
  rw [rowEnt_range_map l.isLt, decode_encodeIntILP]
  simp only [Fin.ext_iff]

private theorem Umat_srCols (N : ℕ) (q : QRows × ZCols) :
    Umat N (srCols N q) = Umat N q.2 * Emat N q := by
  ext i k
  simp only [Umat, Matrix.of_apply, Matrix.mul_apply, Emat]
  rw [zcol, srCols, qgv_range_map k.isLt, rowEnt_range_map i.isLt, decode_intDot,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [rowEnt, zrow]
  rw [show (decodeIntILP (((List.range N).map fun l => (zcol q.2 l).getD i (0, true)).getD l
    (0, true))) = rowEnt (zcol q.2 l) i by
      rw [show ((List.range N).map fun l => (zcol q.2 l).getD i (0, true)).getD l (0, true) =
        (zcol q.2 l).getD i (0, true) by simp]
      rfl]
  rfl

-- The size reduction. If `det M ≠ 0` and `det U ≠ 0`, the matrix `E` with `U E = srCols` is upper
-- triangular with unit diagonal, and every vector of `latBasis M (U E)` is size reduced against the
-- Gram–Schmidt vectors of `latBasis M U`.
private theorem srCols_spec {n : ℕ} (q : QRows × ZCols) (hM : (Mmat (n + 1) q.1).det ≠ 0)
    (hU : (Umat (n + 1) q.2).det ≠ 0) :
    (Emat (n + 1) q).IsUpperTriangular ∧ (∀ k, Emat (n + 1) q k k = 1) ∧
      ∀ k j : Fin (n + 1), j < k →
        |⟪gramSchmidt ℝ (latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2)) j,
          latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2 * Emat (n + 1) q) k⟫| ≤
        ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2)) j‖ ^ 2 / 2 := by
  set N := n + 1
  set b := latBasis (Mmat N q.1) (Umat N q.2)
  have hli : LinearIndependent ℝ b := linearIndependent_latBasis hM hU
  have hfam : (fun k : Fin N => qe N (qgv (basisQ N q) k)) = b := latBasis_basisQ N q
  -- the sweep for column `k`
  have hsw : ∀ k : Fin N,
      (∀ l, (k : ℕ) ≤ l → rowEnt (srKappa N k q) l = 0) ∧
      Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane
        (fun i : Fin k => b (Fin.castLE (le_of_lt k.isLt) i)) (b k) =
        ∑ l : Fin N, (rowEnt (srKappa N k q) l : ℝ) • b l := by
    intro k
    have hvs : ∀ j (hj : j < (k : ℕ)), qe N (qgv (gsOf N q) j) =
        gramSchmidt ℝ (fun i : Fin k => qe N (qgv (basisQ N q) i)) ⟨j, hj⟩ := by
      intro j hj
      have h1 := qe_gsOf N q ⟨j, by omega⟩
      have h2 := gramSchmidt_castLE (le_of_lt k.isLt) b ⟨j, hj⟩
      have hpre : (fun i : Fin k => qe N (qgv (basisQ N q) i)) =
          fun i : Fin k => b (Fin.castLE (le_of_lt k.isLt) i) := by
        funext i
        rw [← hfam]
        rfl
      rw [hpre, h2]
      exact h1
    obtain ⟨h1, -, h3⟩ := babSweep_spec (le_of_lt k.isLt) (basisQ N q) (gsOf N q)
      (qgv (basisQ N q) k) hvs
    refine ⟨h1, ?_⟩
    have hpre : (fun i : Fin k => qe N (qgv (basisQ N q) i)) =
        fun i : Fin k => b (Fin.castLE (le_of_lt k.isLt) i) := by
      funext i
      rw [← hfam]
      rfl
    have hbk : qe N (qgv (basisQ N q) k) = b k := by rw [← hfam]
    rw [hpre, hbk] at h3
    rw [srKappa, h3, ← Fin.sum_univ_eq_sum_range (fun l => (rowEnt (babSweep N k ((basisQ N q,
      gsOf N q), qgv (basisQ N q) ↑k)).2 l : ℝ) • qe N (qgv (basisQ N q) l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hfam]
  refine ⟨?_, ?_, ?_⟩
  · intro l k hkl
    have hkl' : k < l := hkl
    rw [Emat_apply, ite_eq_right (ne_of_gt hkl'), (hsw k).1 l (le_of_lt hkl')]
    simp
  · intro k
    rw [Emat_apply, ite_eq_left rfl, (hsw k).1 k le_rfl]
    simp
  · intro k j hjk
    have hexp : latBasis (Mmat N q.1) (Umat N q.2 * Emat N q) k =
        b k - Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane
          (fun i : Fin k => b (Fin.castLE (le_of_lt k.isLt) i)) (b k) := by
      rw [latBasis_mul, (hsw k).2]
      simp only [Emat_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [b]
      · intro l _ hlk
        simp [hlk]
      · simp
    rw [hexp]
    have hpli : LinearIndependent ℝ (fun i : Fin k => b (Fin.castLE (le_of_lt k.isLt) i)) :=
      hli.comp _ (Fin.castLE_injective _)
    obtain ⟨-, hbd⟩ := Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane_spec
      (fun i : Fin k => b (Fin.castLE (le_of_lt k.isLt) i)) hpli (b k)
    have h := hbd ⟨j, hjk⟩
    rw [gramSchmidt_castLE (le_of_lt k.isLt) b ⟨j, hjk⟩] at h
    have hj : Fin.castLE (le_of_lt k.isLt) (⟨j, hjk⟩ : Fin k) = j := Fin.ext rfl
    rw [hj] at h
    exact h

private theorem violB_iff {n : ℕ} (q : QRows × ZCols) (j : Fin n) :
    violB (n + 1) j q = true ↔
      2 * ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2)) j.succ‖ ^ 2 <
        ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2)) j.castSucc‖ ^ 2 := by
  have h1 := qe_gsOf (n + 1) q j.castSucc
  have h2 := qe_gsOf (n + 1) q j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  have e1 : ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2)) j.castSucc‖ ^ 2 =
      (toRat (ratDot (n + 1) (qgv (gsOf (n + 1) q) j, qgv (gsOf (n + 1) q) j)) : ℝ) := by
    rw [← h1, ← real_inner_self_eq_norm_sq, inner_qe]
  have e2 : ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) q.1) (Umat (n + 1) q.2)) j.succ‖ ^ 2 =
      (toRat (ratDot (n + 1) (qgv (gsOf (n + 1) q) (j + 1), qgv (gsOf (n + 1) q) (j + 1))) :
        ℝ) := by
    rw [← h2, ← real_inner_self_eq_norm_sq, inner_qe]
  have hdq2 : toRat (false, 2, 1) = 2 := by simp [toRat]
  rw [e1, e2, violB, Bool.not_eq_true', ← Bool.not_eq_true, ratEncLe_iff, toRat_ratEncMul, not_le,
    hdq2]
  constructor <;> intro h <;> exact_mod_cast h

private theorem swapIdx_eq_swap {n : ℕ} (j : Fin n) (k : Fin (n + 1)) :
    swapIdx j k = (Equiv.swap j.castSucc j.succ k : Fin (n + 1)).val := by
  unfold swapIdx
  by_cases h1 : k = j.castSucc
  · subst h1
    simp
  · by_cases h2 : k = j.succ
    · subst h2
      have : (j.succ : ℕ) ≠ j := by simp
      simp
    · have h1' : (k : ℕ) ≠ j := fun e => h1 (Fin.ext (by simpa using e))
      have h2' : (k : ℕ) ≠ j + 1 := fun e => h2 (Fin.ext (by simpa using e))
      simp [h1', h2', Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem Umat_swapCols {n : ℕ} (W : ZCols) (j : Fin n) :
    Umat (n + 1) (swapCols (n + 1) j W) =
      (Umat (n + 1) W).submatrix id (Equiv.swap j.castSucc j.succ) := by
  ext i k
  simp only [Umat, Matrix.of_apply, Matrix.submatrix_apply, id_eq, zcol, swapCols]
  rw [qgv_range_map k.isLt, swapIdx_eq_swap]

private theorem pickW_cases (N : ℕ) (q : QRows × ZCols) :
    ∀ m j, (pickW N m j q = q.2 ∧ ∀ j', j ≤ j' → j' < j + m → violB N j' q = false) ∨
      ∃ j', j ≤ j' ∧ j' < j + m ∧ violB N j' q = true ∧
        pickW N m j q = swapCols N j' (srCols N q) := by
  intro m
  induction m with
  | zero => intro j; left; exact ⟨rfl, fun j' h1 h2 => by omega⟩
  | succ m ih =>
    intro j
    by_cases hv : violB N j q = true
    · right
      exact ⟨j, le_rfl, by omega, hv, by simp [pickW, hv]⟩
    · have hv' : violB N j q = false := by simpa using hv
      have hp : pickW N (m + 1) j q = pickW N m (j + 1) q := by simp [pickW, hv']
      rcases ih (j + 1) with ⟨h1, h2⟩ | ⟨j', h1, h2, h3, h4⟩
      · left
        refine ⟨hp.trans h1, fun j' hj1 hj2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hj1 with h | h
        · rw [← h]; exact hv'
        · exact h2 j' (by omega) (by omega)
      · right
        exact ⟨j', by omega, by omega, h3, hp.trans h4⟩

/-! ### The effect of a step on a valid state -/

private theorem swapIdx_lt {N j k : ℕ} (hj : j + 1 < N) (hk : k < N) : swapIdx j k < N := by
  unfold swapIdx
  split_ifs <;> omega

-- Every entry of the swapped size-reduced columns decodes to an entry of `U E` with the two columns
-- swapped.
private theorem mem_swapCols_srCols {n : ℕ} (q : QRows × ZCols) (j : Fin n) {col : List (ℕ × Bool)}
    (hcol : col ∈ swapCols (n + 1) j (srCols (n + 1) q)) {e : ℕ × Bool} (he : e ∈ col) :
    ∃ i k : Fin (n + 1), decodeIntILP e =
      ((Umat (n + 1) q.2 * Emat (n + 1) q).submatrix id (Equiv.swap j.castSucc j.succ)) i k := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcol
  have hkN : k < n + 1 := List.mem_range.mp hk
  have hidx : swapIdx j k < n + 1 := swapIdx_lt (by omega) hkN
  rw [zcol, srCols, qgv_range_map hidx] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hiN : i < n + 1 := List.mem_range.mp hi
  refine ⟨⟨i, hiN⟩, ⟨k, hkN⟩, ?_⟩
  rw [Matrix.submatrix_apply, id_eq, ← Umat_srCols]
  simp only [Umat, Matrix.of_apply]
  have hs : (Equiv.swap j.castSucc j.succ ⟨k, hkN⟩ : Fin (n + 1)) = ⟨swapIdx j k, hidx⟩ :=
    Fin.ext (swapIdx_eq_swap j ⟨k, hkN⟩).symm
  rw [hs, zcol, srCols, qgv_range_map hidx, rowEnt_range_map hiN]

/-- **One step on a valid state.** Consider a state with the rows of a rational matrix $M$, the
columns of an integer matrix $U$ and the entry bound $E$, both matrices being read as square
matrices of size $n + 1$, such that $\det M \ne 0$ and $\det U = \pm 1$. Let $v_0, \dots, v_n$ be
the Gram–Schmidt vectors of the vectors $M u_0, \dots, M u_n$ for the columns $u_k$ of $U$, and let
$B$ be a real number such that $\|v_l\|^2 \le B$ for every $l$ and such that every
$x \in \mathbb{Z}^{n+1}$ with $\|M x\|^2 \le (n + 1) B$ has all $|x_i| \le E$. Then one of the
following holds.

* The step `lllStep n` does not change the state, and $\|v_j\|^2 \le 2 \|v_{j+1}\|^2$ for every
  $j < n$.
* The step keeps $M$, $E$ and the padding and replaces $U$ by an integer matrix $U'$ with
  $\det U' = \pm 1$ such that the Gram–Schmidt vectors $v'_l$ of the vectors given by $U'$ satisfy
  $\|v'_l\|^2 \le B$ for every $l$, and
  $\prod_{l \le n} \|v'_l\|^{2 (n + 1 - l)} \le \frac34 \prod_{l \le n} \|v_l\|^{2 (n + 1 - l)}$. -/
theorem lllStep_spec {n : ℕ} (s : LState) (hM : (Mmat (n + 1) s.1.1).det ≠ 0)
    (hU : (Umat (n + 1) s.1.2).det = 1 ∨ (Umat (n + 1) s.1.2).det = -1) {B : ℝ}
    (hB : ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s.1.1) (Umat (n + 1) s.1.2)) l‖ ^ 2 ≤ B)
    (hE2 : ∀ x : Fin (n + 1) → ℤ,
      ‖(WithLp.toLp 2 (Mmat (n + 1) s.1.1 *ᵥ fun i => (x i : ℝ)) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 ≤ (n + 1) * B → ∀ i, (x i).natAbs ≤ s.2.1) :
    (lllStep n s = s ∧ ∀ j : Fin n,
      ¬ 2 * ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s.1.1) (Umat (n + 1) s.1.2)) j.succ‖ ^ 2 <
        ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s.1.1) (Umat (n + 1) s.1.2)) j.castSucc‖ ^ 2) ∨
    ((lllStep n s).1.1 = s.1.1 ∧ (lllStep n s).2 = s.2 ∧
      ((Umat (n + 1) (lllStep n s).1.2).det = 1 ∨ (Umat (n + 1) (lllStep n s).1.2).det = -1) ∧
      lllPot (latBasis (Mmat (n + 1) s.1.1) (Umat (n + 1) (lllStep n s).1.2)) ≤
        3 / 4 * lllPot (latBasis (Mmat (n + 1) s.1.1) (Umat (n + 1) s.1.2)) ∧
      ∀ l, ‖gramSchmidt ℝ (latBasis (Mmat (n + 1) s.1.1) (Umat (n + 1) (lllStep n s).1.2)) l‖ ^ 2
        ≤ B) := by
  have hU0 : (Umat (n + 1) s.1.2).det ≠ 0 := by rcases hU with h | h <;> rw [h] <;> decide
  rcases pickW_cases (n + 1) s.1 n 0 with ⟨h1, h2⟩ | ⟨j', -, hjn, hv, hW⟩
  · left
    refine ⟨?_, fun j hj => ?_⟩
    · unfold lllStep
      rw [h1]
      split_ifs <;> rfl
    · have := (violB_iff s.1 j).mpr hj
      rw [h2 j (Nat.zero_le _) (by simp)] at this
      exact Bool.noConfusion this
  · right
    set jf : Fin n := ⟨j', by omega⟩
    have hW' : pickW (n + 1) n 0 s.1 = swapCols (n + 1) (jf : ℕ) (srCols (n + 1) s.1) := hW
    obtain ⟨hEut, hEdiag, hsr⟩ := srCols_spec s.1 hM hU0
    have hviol := (violB_iff s.1 jf).mp hv
    obtain ⟨hdet, hpot, hgs, hvec⟩ := step_spec hM hU hEut hEdiag hsr hB jf hviol
    have hUW : Umat (n + 1) (pickW (n + 1) n 0 s.1) =
        (Umat (n + 1) s.1.2 * Emat (n + 1) s.1).submatrix id (Equiv.swap jf.castSucc jf.succ) := by
      rw [hW', Umat_swapCols, Umat_srCols]
    have hfit : fitsB (s.2.1, pickW (n + 1) n 0 s.1) = true := by
      rw [fitsB, List.all_eq_true]
      intro col hcol
      rw [List.all_eq_true]
      intro e he
      rw [hW'] at hcol
      obtain ⟨i, k, hik⟩ := mem_swapCols_srCols s.1 jf hcol he
      have hb := hE2 (fun i => ((Umat (n + 1) s.1.2 * Emat (n + 1) s.1).submatrix id
        (Equiv.swap jf.castSucc jf.succ)) i k) (hvec k) i
      rw [← hik, natAbs_decodeIntILP] at hb
      exact decide_eq_true hb
    have hstep : lllStep n s = ((s.1.1, pickW (n + 1) n 0 s.1), s.2) := by
      unfold lllStep
      rw [ite_eq_left hfit]
    rw [hstep]
    exact ⟨rfl, rfl, hUW ▸ hdet, hUW ▸ hpot, hUW ▸ hgs⟩

/-! ### The length of the states -/

private theorem len_swapCols_srCols_le {n : ℕ} (q : QRows × ZCols) (j : Fin n) (E2 : ℕ)
    (hfit : fitsB (E2, swapCols (n + 1) j (srCols (n + 1) q)) = true) :
    (bitEncode (swapCols (n + 1) j (srCols (n + 1) q))).length ≤
      (n + 1) * (2 * ((n + 1) * (2 * (2 * E2.size + 2) + 1)) + 1) := by
  have hlen : (swapCols (n + 1) j (srCols (n + 1) q)).length = n + 1 := by simp [swapCols]
  have hcols : ∀ col ∈ swapCols (n + 1) j (srCols (n + 1) q),
      (bitEncode col).length ≤ (n + 1) * (2 * (2 * E2.size + 2) + 1) := by
    intro col hcol
    have hcol' := hcol
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcol
    have hkN : k < n + 1 := List.mem_range.mp hk
    have hidx : swapIdx j k < n + 1 := swapIdx_lt (by omega) hkN
    have hclen : (zcol (srCols (n + 1) q) (swapIdx j k)).length = n + 1 := by
      rw [zcol, srCols, qgv_range_map hidx]
      simp
    have hents : ∀ e ∈ zcol (srCols (n + 1) q) (swapIdx j k),
        (bitEncode e).length ≤ 2 * E2.size + 2 := by
      intro e he
      rw [fitsB, List.all_eq_true] at hfit
      have he2 := List.all_eq_true.mp (hfit _ hcol') e he
      have hle : e.1 ≤ E2 := of_decide_eq_true he2
      rw [len_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode, len_bool]
      have := Nat.size_le_size hle
      omega
    have h2 := length_bitEncode_list_le hents
    rw [hclen] at h2
    exact h2
  have h := length_bitEncode_list_le hcols
  rw [hlen] at h
  exact h

private theorem pickW_eq_or {n : ℕ} (q : QRows × ZCols) :
    pickW (n + 1) n 0 q = q.2 ∨ ∃ j : Fin n, pickW (n + 1) n 0 q = swapCols (n + 1) j
      (srCols (n + 1) q) := by
  rcases pickW_cases (n + 1) q n 0 with ⟨h1, -⟩ | ⟨j', -, hjn, -, hW⟩
  · exact Or.inl h1
  · exact Or.inr ⟨⟨j', by omega⟩, hW⟩

-- The bound on the length of the states along the iteration.
private noncomputable def lllLenPoly (n : ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (2 * (n + 1) * (2 * (n + 1) * 8)) * Polynomial.X +
    Polynomial.C (2 * (n + 1) * (2 * (n + 1) * 10 + 1) + 2 * (n + 1) * (2 * (n + 1) * 8))

private theorem lllStep_iterate_shape {n : ℕ} (s : LState) (i : ℕ) :
    ((lllStep n)^[i] s).1.1 = s.1.1 ∧ ((lllStep n)^[i] s).2 = s.2 ∧
      (((lllStep n)^[i] s).1.2 = s.1.2 ∨
      (bitEncode ((lllStep n)^[i] s).1.2).length ≤
        (n + 1) * (2 * ((n + 1) * (2 * (2 * s.2.1.size + 2) + 1)) + 1)) := by
  induction i with
  | zero => exact ⟨rfl, rfl, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    set t := (lllStep n)^[i] s
    unfold lllStep
    split_ifs with hfit
    · refine ⟨h1, h2, ?_⟩
      rcases pickW_eq_or (n := n) t.1 with hp | ⟨j, hp⟩
      · simp only
        rw [hp]
        exact h3
      · right
        simp only
        rw [hp] at hfit ⊢
        rw [h2] at hfit
        exact len_swapCols_srCols_le t.1 j s.2.1 hfit
    · exact ⟨h1, h2, h3⟩

private theorem len_lllStep_iterate_le {n : ℕ} (s : LState) (i : ℕ) :
    (bitEncode ((lllStep n)^[i] s)).length ≤ (lllLenPoly n).eval (bitEncode s).length := by
  obtain ⟨h1, h2, h3⟩ := lllStep_iterate_shape (n := n) s i
  set t := (lllStep n)^[i] s
  have hE2 : s.2.1.size ≤ (bitEncode s).length := by
    have e1 : (bitEncode s).length = 2 * (bitEncode s.1).length + 1 + (bitEncode s.2).length :=
      len_pair s.1 s.2
    have e2 : (bitEncode s.2).length = 2 * (bitEncode s.2.1).length + 1 +
        (bitEncode s.2.2).length := len_pair s.2.1 s.2.2
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at e2
    omega
  have hs : (bitEncode s).length = 2 * (2 * (bitEncode s.1.1).length + 1 +
      (bitEncode s.1.2).length) + 1 + (bitEncode s.2).length := by
    rw [len_pair s.1 s.2, len_pair s.1.1 s.1.2]
  have htl : (bitEncode t).length = 2 * (2 * (bitEncode s.1.1).length + 1 +
      (bitEncode t.1.2).length) + 1 + (bitEncode s.2).length := by
    rw [len_pair t.1 t.2, len_pair t.1.1 t.1.2, h1, h2]
  have hP : (lllLenPoly n).eval (bitEncode s).length = (bitEncode s).length +
      2 * (n + 1) * (2 * (n + 1) * 8) * (bitEncode s).length +
      (2 * (n + 1) * (2 * (n + 1) * 10 + 1) + 2 * (n + 1) * (2 * (n + 1) * 8)) := by
    simp [lllLenPoly]
  rw [hP]
  rcases h3 with h3 | h3
  · rw [htl, h3, ← hs]
    omega
  · rw [htl]
    have hb : (n + 1) * (2 * ((n + 1) * (2 * (2 * s.2.1.size + 2) + 1)) + 1) ≤
        (n + 1) * (2 * ((n + 1) * (2 * (2 * (bitEncode s).length + 2) + 1)) + 1) := by
      gcongr
    have hexp : (n + 1) * (2 * ((n + 1) * (2 * (2 * (bitEncode s).length + 2) + 1)) + 1) =
        (n + 1) * (2 * (n + 1) * 4) * (bitEncode s).length + (n + 1) * (2 * (n + 1) * 5 + 1) := by
      ring
    nlinarith

/-- **Iterated lattice reduction.** For a natural number $n$ and a state $s$ whose canonical
encoding has $L$ bits, the state obtained from $s$ by $L + 1$ applications of the step
`lllStep n`. -/
def lllIter (n : ℕ) (s : LState) : LState := (lllStep n)^[(bitEncode s).length + 1] s

/-- **The iterated lattice reduction is polynomial-time.** For a fixed natural number $n$, the map
`lllIter n`, which applies the reduction step to a state once more than the length of its encoding,
is polynomial-time computable. -/
theorem isPolyTime_lllIter (n : ℕ) : IsPolyTime (lllIter n) :=
  (isPolyTime_lllStep n).iterate_of_length_bound (lllLenPoly n) fun b i _ =>
    len_lllStep_iterate_le b i

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
