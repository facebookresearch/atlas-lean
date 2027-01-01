/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: a simplex of maximum volume
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.VertexList
public import MathlibExt.Analysis.Convex.MaximumVolumeSimplex
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTime.List
import CSLibExt.Computability.Complexity.PolyTimeKit.List
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# Integer linear programming in fixed dimension: a simplex of maximum volume

The inverse of a rational matrix of a fixed size given by its rows, read as `0` for a singular
matrix, is polynomial-time (`invQ`, `invQ_spec`). So is choosing, from a nonempty list of rational
points of `ℚᴺ`, `N + 1` members whose homogenized determinant has the largest absolute value
(`maxVol`, `maxVol_mem`, `maxVol_hmax`); for the empty list the choice is the empty list. So are the
rows of the edge matrix of a tuple (`edgeRows`, `edgeRows_spec`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MathlibExt.Analysis.Convex.MaximumVolumeSimplex
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

/-! ### Rational inverses -/

/-- **Rows of a rational inverse.** For a natural number $n$ and a list $M$ of lists of encoded
rationals, the $n$ lists of length $n$ whose entry $(i, j)$ is an encoding of the quotient of the
numbers that `ratCode.adj n i j M` and `ratCode.det n M` encode. When $M$ has $n$ rows, this is the
quotient of entry $(i, j)$ of the adjugate by the determinant, for the $n \times n$ matrix with rows
$M$. -/
noncomputable def invQ (n : ℕ) (M : List (List RatEnc)) : List (List RatEnc) :=
  (List.range n).map fun i => (List.range n).map fun j =>
    ratDiv (ratCode.adj n i j M) (ratCode.det n M)

/-- **Rational inverses of fixed size are polynomial-time.** For a fixed natural number $n$, the map
`invQ n` is polynomial-time computable. It sends the rows of a rational $n \times n$ matrix to the
rows of its inverse, where the inverse of a singular matrix is $0$. -/
theorem isPolyTime_invQ (n : ℕ) : IsPolyTime (invQ n) :=
  (PolyRaw.map_const _ fun i _ => PolyRaw.map_const _ fun j _ => exists_raw (comp2
    (ratCode.isPolyTime_adj n i j) (ratCode.isPolyTime_det n) isPolyTime_ratDiv)).isPolyTime

/-- **The computed rows are those of the inverse.** For a list $M$ of exactly $n$ lists of encoded
rationals, the real $n \times n$ matrix `Mmat n (invQ n M)` is the inverse of the real $n \times n$
matrix `Mmat n M`, where the inverse of a singular matrix is $0$. -/
theorem invQ_spec {n : ℕ} {M : List (List RatEnc)} (hM : M.length = n) :
    Mmat n (invQ n M) = (Mmat n M)⁻¹ := by
  have hadj : (Mmat n M).adjugate = (ratCode.mat n M).adjugate.map (Rat.castHom ℝ) :=
    (RingHom.map_adjugate (Rat.castHom ℝ) (ratCode.mat n M)).symm
  ext i j
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, hadj, det_Mmat,
    Matrix.map_apply, ← ratCode.val_adj hM, Mmat, Matrix.of_apply, invQ, qgv,
    qgv_range_map i.isLt, qg_range_map j.isLt, toRat_ratDiv, Rat.cast_div, div_eq_inv_mul]
  rfl

/-! ### Homogenized points -/

-- The rows of the matrix whose columns are the homogenized points `(1, v)` of `vs`.
private def homRows (N : ℕ) (vs : List (List RatEnc)) : List (List RatEnc) :=
  (vs.map fun _ => ratCode.one) :: (List.range N).map fun r => vs.map fun v => qg v r

private theorem isPolyTime_homRows (N : ℕ) : IsPolyTime (homRows N) :=
  comp2 (polyListMap (g := fun _ : Bool × List RatEnc => ratCode.one) (const true) polyId (const _))
    (PolyRaw.map_const _ fun r _ => exists_raw (polyListMap
      (g := fun p : Bool × List RatEnc => qg p.2 r) (const true) polyId
        (snd.comp (isPolyTime_qg r)))).isPolyTime cons

/-- **Real points of a tuple of rational points.** For a natural number $N$ and a list of lists of
encoded rationals, the family of $N + 1$ points of $\mathbb{R}^N$ whose member $c$ is the real point
of the $c$-th list, and $0$ when there are at most $c$ lists. -/
def ptsOf (N : ℕ) (vs : List (List RatEnc)) : Fin (N + 1) → Fin N → ℝ :=
  fun c => toPt N (qgv vs c)

private theorem homMat_ptsOf {N : ℕ} {vs : List (List RatEnc)} (hlen : vs.length = N + 1) :
    homMat (ptsOf N vs) = Mmat (N + 1) (homRows N vs) := by
  ext r c
  have hc : (c : ℕ) < vs.length := by omega
  rw [Mmat, Matrix.of_apply]
  refine Fin.cases ?_ (fun k => ?_) r
  · simp [homMat, homVec, homRows, qgv, qg, hc, ratCode, toRat]
  · have e2 : qgv (homRows N vs) ((k.succ : Fin (N + 1)) : ℕ) = vs.map fun v => qg v k := by
      rw [Fin.val_succ, qgv, homRows, List.getD_cons_succ, qgv_range_map k.isLt]
    have e : qg (vs.map fun v => qg v k) c = qg (qgv vs c) k := by
      rw [qg, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, qgv,
        List.getD_eq_getElem _ _ hc]
    rw [e2, e]
    simp [homMat, homVec, ptsOf, toPt]

/-! ### The simplex of maximum volume -/

-- The key of a tuple: minus the absolute value of its homogenized determinant.
private noncomputable def volKey (N : ℕ) (p : List (List RatEnc) × List (List RatEnc)) : RatEnc :=
  (true, (ratCode.det (N + 1) (homRows N p.2)).2)

private theorem toRat_volKey (N : ℕ) (p : List (List RatEnc) × List (List RatEnc)) :
    (toRat (volKey N p) : ℝ) = -|(Mmat (N + 1) (homRows N p.2)).det| := by
  have h : ∀ r : RatEnc, toRat (true, r.2) = -|toRat r| := fun r => by
    obtain ⟨a, p, q⟩ := r
    cases a <;> simp [toRat, abs_div, neg_div]
  rw [volKey, h, det_Mmat, Rat.cast_neg, Rat.cast_abs]

/-- **Tuple of maximum volume.** For a natural number $N$ and a list $V$ of lists of encoded
rationals, an $(N + 1)$-tuple of members of $V$ whose real points $v_0, \dots, v_N$ maximize the
absolute value of the determinant of the matrix with columns $(1, v_i)$ among all such tuples; the
empty list when $V$ is empty. -/
@[no_expose] noncomputable def maxVol (N : ℕ) (V : List (List RatEnc)) : List (List RatEnc) :=
  argMin (volKey N) (V, (List.replicate (N + 1) V).sections)

/-- **Selecting a tuple of maximum volume is polynomial-time.** For a fixed natural number $N$, the
map `maxVol N` is polynomial-time computable. It sends a nonempty list of rational points of
$\mathbb{Q}^N$ to an $(N + 1)$-tuple of its members of maximum volume, and the empty list to the
empty list. -/
theorem isPolyTime_maxVol (N : ℕ) : IsPolyTime (maxVol N) :=
  (pair polyId (listTuples polyId (N + 1))).comp (isPolyTime_argMin (pair (const true)
    ((snd.comp ((isPolyTime_homRows N).comp (ratCode.isPolyTime_det (N + 1)))).comp snd)))

private theorem maxVol_spec {N : ℕ} {V : List (List RatEnc)} (hV : V ≠ []) :
    maxVol N V ∈ (List.replicate (N + 1) V).sections ∧
      ∀ t ∈ (List.replicate (N + 1) V).sections,
        |(Mmat (N + 1) (homRows N t)).det| ≤ |(Mmat (N + 1) (homRows N (maxVol N V))).det| := by
  obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil V hV
  have hne : (List.replicate (N + 1) V).sections ≠ [] :=
    List.ne_nil_of_mem (mem_sections_replicate.2
      ⟨List.length_replicate .., fun a ha => (List.eq_of_mem_replicate ha).symm ▸ hv₀⟩)
  obtain ⟨h1, h2⟩ := argMin_spec (volKey N) V hne
  refine ⟨h1, fun t ht => ?_⟩
  have h := (Rat.cast_le (K := ℝ)).2 (h2 t ht)
  simp only [toRat_volKey, neg_le_neg_iff] at h
  exact h

/-- **The selected tuple consists of points of the list.** For a natural number $N$ and a nonempty
list $V$ of rational points, `maxVol N V` has length $N + 1$ and all its members are members of
$V$. -/
theorem maxVol_mem {N : ℕ} {V : List (List RatEnc)} (hV : V ≠ []) :
    (maxVol N V).length = N + 1 ∧ ∀ v ∈ maxVol N V, v ∈ V :=
  mem_sections_replicate.1 (maxVol_spec hV).1

/-- **The selected tuple has maximum volume.** Let $N$ be a natural number, $V$ a nonempty list of
rational points of $\mathbb{Q}^N$ and $w_0, \dots, w_N$ points of $\mathbb{R}^N$, each the real
point of a member of $V$. Then the determinant of the matrix with columns $(1, w_i)$ is, in absolute
value, at most that of the matrix with columns $(1, v_i)$ for the real points $v_i$ of
`maxVol N V`. -/
theorem maxVol_hmax {N : ℕ} {V : List (List RatEnc)} (hV : V ≠ [])
    (w : Fin (N + 1) → Fin N → ℝ) (hw : ∀ i, w i ∈ toPt N '' {v | v ∈ V}) :
    |(homMat w).det| ≤ |(homMat (ptsOf N (maxVol N V))).det| := by
  choose vs hvs hvw using hw
  let t := List.ofFn vs
  have ht : t ∈ (List.replicate (N + 1) V).sections :=
    mem_sections_replicate.2 ⟨by simp [t], fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact hvs i⟩
  have hwt : ptsOf N t = w := by
    funext c
    simp only [ptsOf, qgv, t]
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact c.isLt),
      List.getElem_ofFn]
    exact hvw c
  obtain ⟨hm, hmax⟩ := maxVol_spec (N := N) hV
  rw [← hwt, homMat_ptsOf (mem_sections_replicate.1 ht).1,
    homMat_ptsOf (mem_sections_replicate.1 hm).1]
  exact hmax t ht

/-! ### The edge matrix of a tuple -/

/-- **Rows of the edge matrix of a tuple.** For a natural number $N$ and a list of lists of encoded
rationals with members $v_0, v_1, \dots$, the $N$ lists of length $N$ whose entry $(r, k)$ encodes
the difference of the coordinates $r$ of $v_{k+1}$ and $v_0$, where missing members and coordinates
count as $0$. -/
def edgeRows (N : ℕ) (vs : List (List RatEnc)) : List (List RatEnc) :=
  (List.range N).map fun r => (List.range N).map fun k =>
    ratEncSub (qg (qgv vs (k + 1)) r) (qg (qgv vs 0) r)

/-- **The edge matrix is polynomial-time.** For a fixed natural number $N$, the map `edgeRows N` is
polynomial-time computable. It sends a list of rational points $v_0, v_1, \dots$ to the rows of the
$N \times N$ matrix with columns $v_{k+1} - v_0$, $0 \le k < N$, where missing points count as
$0$. -/
theorem isPolyTime_edgeRows (N : ℕ) : IsPolyTime (edgeRows N) :=
  (PolyRaw.map_const _ fun r _ => PolyRaw.map_const _ fun k _ => exists_raw (comp2
    ((isPolyTime_qgv (k + 1)).comp (isPolyTime_qg r))
      ((isPolyTime_qgv 0).comp (isPolyTime_qg r)) isPolyTime_ratEncSub)).isPolyTime

/-- **The computed rows are those of the edge matrix.** For a natural number $N$ and a list `vs` of
lists of encoded rationals with real points $v_0, \dots, v_N \in \mathbb{R}^N$ (`ptsOf N vs`), the
real $N \times N$ matrix `Mmat N (edgeRows N vs)` is the matrix with columns $v_k - v_0$,
$1 \le k \le N$. -/
theorem edgeRows_spec (N : ℕ) (vs : List (List RatEnc)) :
    Mmat N (edgeRows N vs) = edgeMat (ptsOf N vs) := by
  ext r k
  rw [Mmat, Matrix.of_apply, edgeRows, qgv, qgv_range_map r.isLt,
    qg_range_map k.isLt, toRat_ratEncSub]
  simp [edgeMat, ptsOf, toPt]

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
