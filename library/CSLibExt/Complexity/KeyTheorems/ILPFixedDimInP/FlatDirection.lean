/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: an integer point or a flat direction of a hull
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.Substitution
public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.VertexList
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.LatticeStep
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.LinearForm
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.MaxVolumeTuple
import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.Reduction
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Integer linear programming in fixed dimension: an integer point or a flat direction of a hull

For a list `V` of rational points of `ℚⁿ⁺¹`, a polynomial-time map returns an integer vector `z`, an
integer matrix `W` and an integer `k₀`. When every integer point of the convex hull of `V` is an
interior point of the hull, either `z` lies in the hull, or every integer point of the hull is
`W (k₀ + t, y)` for some natural number `t ≤ K` and some integer vector `y`, where `K` depends on
`n` only (`exists_flatCore`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open MetaMathlibExt.BitstringEncoding InnerProductSpace Matrix MathlibExt.LatticeReduction
open MathlibExt.Analysis.Convex.MaximumVolumeSimplex
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Integer matrices by columns -/

-- The rows of an integer matrix given by its columns.
private def zrows (N : ℕ) (U : ZCols) : List (List (ℕ × Bool)) :=
  (List.range N).map fun i => zrow N i U

private theorem isPolyTime_zrows (N : ℕ) : IsPolyTime (zrows N) :=
  (PolyRaw.map_const _ fun i _ => exists_raw (isPolyTime_zrow N i)).isPolyTime

private theorem mat_zrows (N : ℕ) (U : ZCols) : intCode.mat N (zrows N U) = Umat N U := by
  ext i k
  simp only [RingCode.mat, RingCode.entry, Matrix.of_apply, Umat, zrows]
  rw [qgv_range_map i.isLt, zrow]
  rw [show ((List.range N).map fun l => (zcol U l).getD i (0, true)).getD k intCode.zero =
    (zcol U k).getD i (0, true) by simp [intCode]]
  rfl

private theorem length_zrows (N : ℕ) (U : ZCols) : (zrows N U).length = N := by simp [zrows]

-- The last row of `det(U) • adj(U)`, the inverse of `U` when `det U = ±1`.
private noncomputable def lastInvRow (n : ℕ) (U : ZCols) : List (ℕ × Bool) :=
  (List.range (n + 1)).map fun j => intCode.mul (intCode.det (n + 1) (zrows (n + 1) U),
    intCode.adj (n + 1) n j (zrows (n + 1) U))

private theorem isPolyTime_lastInvRow (n : ℕ) : IsPolyTime (lastInvRow n) :=
  (PolyRaw.map_const _ fun j _ => exists_raw (comp2
    ((isPolyTime_zrows (n + 1)).comp (intCode.isPolyTime_det (n + 1)))
    ((isPolyTime_zrows (n + 1)).comp (intCode.isPolyTime_adj (n + 1) n j))
    intCode.isPolyTime_mul)).isPolyTime

private theorem rowEnt_lastInvRow (n : ℕ) (U : ZCols) (j : Fin (n + 1)) :
    rowEnt (lastInvRow n U) j =
      ((Umat (n + 1) U).det • (Umat (n + 1) U).adjugate) (Fin.last n) j := by
  have h := intCode.val_adj (length_zrows (n + 1) U) (Fin.last n) j
  have hd := intCode.val_det (n := n + 1) (zrows (n + 1) U)
  rw [Fin.val_last, mat_zrows] at h
  rw [mat_zrows] at hd
  rw [lastInvRow, rowEnt_range_map j.isLt]
  change intCode.val _ = _
  rw [intCode.val_mul, h, hd]
  rfl

-- The product of an integer matrix (by columns) with an integer vector.
private def zmulvec (N : ℕ) (q : ZCols × List (ℕ × Bool)) : List (ℕ × Bool) :=
  (List.range N).map fun i => intDot N (zrow N i q.1, q.2)

private theorem isPolyTime_zmulvec (N : ℕ) : IsPolyTime (zmulvec N) :=
  (PolyRaw.map_const _ fun i _ => exists_raw (comp2 (fst.comp (isPolyTime_zrow N i)) snd
    (isPolyTime_intDot N))).isPolyTime

private theorem rowEnt_zmulvec (N : ℕ) (U : ZCols) (κ : List (ℕ × Bool)) (i : Fin N) :
    rowEnt (zmulvec N (U, κ)) i = (Umat N U *ᵥ fun l => rowEnt κ l) i := by
  rw [zmulvec, rowEnt_range_map i.isLt, decode_intDot, ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [rowEnt, zrow, Umat, Matrix.of_apply]
  rw [show ((List.range N).map fun l => (zcol U l).getD i (0, true)).getD l (0, true) =
    (zcol U l).getD i (0, true) by simp]

-- The rows of `U` with its last column moved first.
private def rotRows (n : ℕ) (U : ZCols) : List (List (ℕ × Bool)) :=
  (List.range (n + 1)).map fun j => (List.range (n + 1)).map fun l =>
    if l = 0 then (zcol U n).getD j (0, true) else (zcol U (l - 1)).getD j (0, true)

private theorem isPolyTime_rotRows (n : ℕ) : IsPolyTime (rotRows n) := by
  refine (PolyRaw.map_const _ fun j _ => PolyRaw.map_const _ fun l _ => ?_).isPolyTime
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]
    exact exists_raw (polyListGetD (isPolyTime_zcol n) (const j) (const _))
  · simp only [hl, ↓reduceIte]
    exact exists_raw (polyListGetD (isPolyTime_zcol (l - 1)) (const j) (const _))

private theorem matEnt_rotRows (n : ℕ) (U : ZCols) {j l : ℕ} (hj : j < n + 1) (hl : l < n + 1) :
    matEnt (rotRows n U) j l =
      if l = 0 then rowEnt (zcol U n) j else rowEnt (zcol U (l - 1)) j := by
  rw [matEnt, rotRows, qgv_range_map hj, rowEnt]
  rw [show ((List.range (n + 1)).map fun l => if l = 0 then (zcol U n).getD j (0, true) else
      (zcol U (l - 1)).getD j (0, true)).getD l (0, true) = if l = 0 then
      (zcol U n).getD j (0, true) else (zcol U (l - 1)).getD j (0, true) by
    simp [List.getElem?_range hl]]
  split_ifs <;> rfl

private theorem Umat_mul_det_smul_adjugate {n : ℕ} {U : ZCols}
    (hU : (Umat (n + 1) U).det = 1 ∨ (Umat (n + 1) U).det = -1) :
    Umat (n + 1) U * ((Umat (n + 1) U).det • (Umat (n + 1) U).adjugate) = 1 := by
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  rcases hU with h | h <;> simp [h]

private theorem matVec_rotRows {n : ℕ} (U : ZCols) (w : Fin (n + 1) → ℤ) :
    matVec (n + 1) (rotRows n U) (w (Fin.last n) :: List.ofFn fun i : Fin n => w i.castSucc) =
      List.ofFn fun j => (Umat (n + 1) U *ᵥ w) j := by
  refine List.ext_getElem (by simp [matVec]) fun j h1 h2 => ?_
  have hj : j < n + 1 := by simpa [matVec] using h1
  simp only [matVec, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [Finset.sum_range_succ', matEnt_rotRows n U hj (Nat.succ_pos n), Finset.sum_range]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [matEnt_rotRows n U hj (by omega : (l : ℕ) + 1 < n + 1)]
    simp [Umat]

-- The Babai target `M v₀ + (1/(n + 2), …, 1/(n + 2))`.
private def babTarget (n : ℕ) (q : QRows × List RatEnc) : List RatEnc :=
  (List.range (n + 1)).map fun i =>
    ratEncAdd (ratDot (n + 1) (qgv q.1 i, q.2)) (false, 1, n + 2)

private theorem isPolyTime_babTarget (n : ℕ) : IsPolyTime (babTarget n) :=
  (PolyRaw.map_const _ fun i _ => exists_raw (comp2 (comp2 (fst.comp (isPolyTime_qgv i)) snd
    (isPolyTime_ratDot (n + 1))) (const (false, 1, n + 2)) isPolyTime_ratEncAdd)).isPolyTime

private theorem qe_babTarget (n : ℕ) (Mq : QRows) (v0 : List RatEnc) :
    qe (n + 1) (babTarget n (Mq, v0)) =
      WithLp.toLp 2 (Mmat (n + 1) Mq *ᵥ toPt (n + 1) v0 + fun _ => 1 / ((n : ℝ) + 2)) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (toRat (qg (babTarget n (Mq, v0)) i) : ℝ) = _
  have h : toRat (false, 1, n + 2) = 1 / ((n : ℚ) + 2) := by simp [toRat]
  rw [babTarget, qg_range_map i.isLt, toRat_ratEncAdd, toRat_ratDot, h,
    ← Fin.sum_univ_eq_sum_range]
  simp [Matrix.mulVec, dotProduct, Mmat, toPt]

-- The map of `exists_flatCore`.
private noncomputable def flatCoreMap (n : ℕ) (V : List (List RatEnc)) :
    List (ℕ × Bool) × (List (List (ℕ × Bool)) × (ℕ × Bool)) :=
  let ts := maxVol (n + 1) V
  let Mq := invQ (n + 1) (edgeRows (n + 1) ts)
  let Uc := lllRed n Mq
  let κ := (babSweep (n + 1) (n + 1) ((basisQ (n + 1) (Mq, Uc), gsOf (n + 1) (Mq, Uc)),
    babTarget n (Mq, qgv ts 0))).2
  (zmulvec (n + 1) (Uc, κ), (rotRows n Uc, ceilMin (n + 1) (lastInvRow n Uc, V)))

private theorem isPolyTime_flatCoreMap (n : ℕ) : IsPolyTime (flatCoreMap n) := by
  have hts := isPolyTime_maxVol (n + 1)
  have hMq : IsPolyTime (fun V : List (List RatEnc) => invQ (n + 1) (edgeRows (n + 1)
      (maxVol (n + 1) V))) :=
    (hts.comp (isPolyTime_edgeRows (n + 1))).comp (isPolyTime_invQ (n + 1))
  have hUc : IsPolyTime (fun V : List (List RatEnc) => lllRed n (invQ (n + 1) (edgeRows (n + 1)
      (maxVol (n + 1) V)))) := hMq.comp (isPolyTime_lllRed n)
  have hq : IsPolyTime (fun V : List (List RatEnc) => (invQ (n + 1) (edgeRows (n + 1)
      (maxVol (n + 1) V)), lllRed n (invQ (n + 1) (edgeRows (n + 1) (maxVol (n + 1) V))))) :=
    pair hMq hUc
  have htg : IsPolyTime (fun V : List (List RatEnc) => babTarget n (invQ (n + 1) (edgeRows (n + 1)
      (maxVol (n + 1) V)), qgv (maxVol (n + 1) V) 0)) :=
    (pair hMq (hts.comp (isPolyTime_qgv 0))).comp (isPolyTime_babTarget n)
  have hκ := ((pair (pair (hq.comp (isPolyTime_basisQ (n + 1))) (hq.comp (isPolyTime_gsOf (n + 1))))
    htg).comp (isPolyTime_babSweep (n + 1) (n + 1))).comp snd
  have hz := (pair hUc hκ).comp (isPolyTime_zmulvec (n + 1))
  have hW := hUc.comp (isPolyTime_rotRows n)
  have hk := (pair (hUc.comp (isPolyTime_lastInvRow n)) polyId).comp (isPolyTime_ceilMin (n + 1))
  exact pair hz (pair hW hk)

/-- **An integer point or a flat direction of a hull (polynomial-time).** For every natural number
$n$ there are a natural number $K$ and a polynomial-time map sending a list $V$ of rational points
of $\mathbb{Q}^{n+1}$ to an integer vector $z$, a list of rows, read as an integer square matrix $W$
of size $n + 1$, and an integer $k_0$, all integers given by magnitude and sign and missing entries
counting as $0$, such that for every $V$ for which every integer point of the convex hull of $V$ in
$\mathbb{R}^{n+1}$ is an interior point of the hull, one of the following holds: the point $z$ lies
in the hull, or every integer point $x$ of the hull is $x = W (k_0 + t, y)$ for some natural number
$t \le K$ and some integer vector $y$ of length $n$. -/
theorem exists_flatCore (n : ℕ) : ∃ K : ℕ,
    ∃ h : List (List RatEnc) → List (ℕ × Bool) × (List (List (ℕ × Bool)) × (ℕ × Bool)),
      IsPolyTime h ∧ ∀ V : List (List RatEnc),
        (∀ x : List ℤ, (fun j : Fin (n + 1) => ((x.getD j 0 : ℤ) : ℝ)) ∈
            convexHull ℝ (toPt (n + 1) '' {v | v ∈ V}) →
          (fun j : Fin (n + 1) => ((x.getD j 0 : ℤ) : ℝ)) ∈
            interior (convexHull ℝ (toPt (n + 1) '' {v | v ∈ V}))) →
        (fun j : Fin (n + 1) => (rowEnt (h V).1 j : ℝ)) ∈
          convexHull ℝ (toPt (n + 1) '' {v | v ∈ V}) ∨
        ∀ x : List ℤ, x.length = n + 1 → (fun j : Fin (n + 1) => ((x.getD j 0 : ℤ) : ℝ)) ∈
            convexHull ℝ (toPt (n + 1) '' {v | v ∈ V}) →
          ∃ t ≤ K, ∃ y : List ℤ, y.length = n ∧
            x = matVec (n + 1) (h V).2.1 ((decodeIntILP (h V).2.2 + t) :: y) := by
  refine ⟨⌊stepWidth n⌋₊, flatCoreMap n, isPolyTime_flatCoreMap n, fun V hint => ?_⟩
  set S := toPt (n + 1) '' {v | v ∈ V} with hS
  -- an empty or flat point list has no integer point in its hull
  by_cases hVne : V = []
  · right
    intro x _ hx
    have hS0 : S = ∅ := by rw [hS, hVne]; simp
    rw [hS0, convexHull_empty] at hx
    exact absurd hx (Set.notMem_empty _)
  set ts := maxVol (n + 1) V with hts
  have hhmax := maxVol_hmax (N := n + 1) hVne
  by_cases hdetH : (homMat (ptsOf (n + 1) ts)).det = 0
  · right
    intro x _ hx
    have h0 : ∀ w : Fin (n + 1 + 1) → Fin (n + 1) → ℝ, (∀ i, w i ∈ S) → (homMat w).det = 0 := by
      intro w hw
      have h := hhmax w hw
      rw [← hts, hdetH, abs_zero] at h
      exact abs_nonpos_iff.mp h
    have h := hint x hx
    rw [interior_convexHull_eq_empty h0] at h
    exact absurd h (Set.notMem_empty _)
  -- the simplex of maximum volume and its edge matrix
  obtain ⟨hlen, hsub⟩ := maxVol_mem (N := n + 1) hVne
  set T := edgeMat (ptsOf (n + 1) ts) with hTdef
  have hT : T.det ≠ 0 := by rw [hTdef, ← det_homMat_eq_det_edgeMat]; exact hdetH
  have hMT : Mmat (n + 1) (invQ (n + 1) (edgeRows (n + 1) ts)) = T⁻¹ := by
    rw [invQ_spec (by simp [edgeRows]), edgeRows_spec]
  set Mq := invQ (n + 1) (edgeRows (n + 1) ts) with hMq
  have hMlen : Mq.length = n + 1 := by simp [hMq, invQ]
  have hMr : (Mmat (n + 1) Mq).det ≠ 0 := by
    rw [hMT]
    exact (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hT)).ne_zero
  -- the reduced basis
  obtain ⟨hU, hred⟩ := lllRed_spec hMlen hMr
  set Uc := lllRed n Mq with hUc
  have hU0 : (Umat (n + 1) Uc).det ≠ 0 := by rcases hU with h | h <;> rw [h] <;> decide
  have hUUi := Umat_mul_det_smul_adjugate hU
  set Ui := (Umat (n + 1) Uc).det • (Umat (n + 1) Uc).adjugate with hUi
  have hli := linearIndependent_latBasis hMr hU0
  -- Babai's coefficients
  set v₀ := qgv ts 0 with hv₀
  have hvs : ∀ j (hj : j < n + 1), qe (n + 1) (qgv (gsOf (n + 1) (Mq, Uc)) j) =
      gramSchmidt ℝ (fun i : Fin (n + 1) => qe (n + 1) (qgv (basisQ (n + 1) (Mq, Uc)) i))
        ⟨j, hj⟩ := by
    intro j hj
    rw [latBasis_basisQ]
    exact qe_gsOf (n + 1) (Mq, Uc) ⟨j, hj⟩
  obtain ⟨-, -, hbab⟩ := babSweep_spec le_rfl (basisQ (n + 1) (Mq, Uc)) (gsOf (n + 1) (Mq, Uc))
    (babTarget n (Mq, v₀)) hvs
  set κ := (babSweep (n + 1) (n + 1) ((basisQ (n + 1) (Mq, Uc), gsOf (n + 1) (Mq, Uc)),
    babTarget n (Mq, v₀))).2 with hκ
  have hfam := latBasis_basisQ (n + 1) (Mq, Uc)
  have hκ' : Cslib.Algorithms.NumericalLinearAlgebra.Babai.babaiNearestPlane
      (latBasis (Mmat (n + 1) Mq) (Umat (n + 1) Uc))
      (WithLp.toLp 2 (T⁻¹ *ᵥ toPt (n + 1) v₀ + fun _ => 1 / ((n : ℝ) + 2))) =
      ∑ j : Fin (n + 1), (rowEnt κ j : ℝ) • latBasis (Mmat (n + 1) Mq) (Umat (n + 1) Uc) j := by
    rw [hfam, qe_babTarget, hMT, Finset.sum_range] at hbab
    rw [hMT, hbab]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun hfam j
    rw [hMT] at this
    rw [← this]
  -- the hull lies between the simplex and its double
  have hpts : ∀ i, ptsOf (n + 1) ts i ∈ S := by
    intro i
    have hi : (i : ℕ) < ts.length := by rw [hlen]; exact i.isLt
    refine ⟨qgv ts i, hsub _ ?_, rfl⟩
    rw [qgv, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hp0 : ptsOf (n + 1) ts 0 = toPt (n + 1) v₀ := rfl
  have hin : ∀ u : Fin (n + 1) → ℝ, (∀ k, 0 ≤ u k) → ∑ k, u k ≤ 1 →
      toPt (n + 1) v₀ + T *ᵥ u ∈ convexHull ℝ S := by
    intro u hu hsum
    have h := mem_convexHull_of_edge_coords (ptsOf (n + 1) ts) hu hsum
    rw [hp0] at h
    exact convexHull_mono (Set.range_subset_iff.mpr hpts) h
  have hout : ∀ x ∈ convexHull ℝ S, ∃ u : Fin (n + 1) → ℝ,
      x = toPt (n + 1) v₀ + T *ᵥ u ∧ ∀ k, |u k| ≤ 1 := by
    intro x hx
    obtain ⟨u, hu1, hu2⟩ := exists_edge_coords_of_mem_convexHull hpts hhmax hdetH hx
    exact ⟨u, by rw [hu1, hp0], hu2⟩
  have hmap : flatCoreMap n V = (zmulvec (n + 1) (Uc, κ),
      (rotRows n Uc, ceilMin (n + 1) (lastInvRow n Uc, V))) := rfl
  rw [hmap]
  rcases lattice_step T hT (Umat (n + 1) Uc) Ui hUUi
      (latBasis (Mmat (n + 1) Mq) (Umat (n + 1) Uc)) (fun j => by rw [hMT]; rfl) hli hred _
      (toPt (n + 1) v₀) hin hout (fun j => rowEnt κ j) hκ' with h | h
  · left
    have e : (fun j : Fin (n + 1) => (rowEnt (zmulvec (n + 1) (Uc, κ)) j : ℝ)) =
        fun r => ((Umat (n + 1) Uc *ᵥ fun j => rowEnt κ j) r : ℝ) := by
      funext r
      rw [rowEnt_zmulvec]
    rw [e]
    exact h
  · right
    intro x hxlen hx
    set xv : Fin (n + 1) → ℤ := fun j => x.getD j 0 with hxv
    have hform : ∀ y : Fin (n + 1) → ℝ, dotR (n + 1) (lastInvRow n Uc) y =
        ∑ j, (Ui (Fin.last n) j : ℝ) * y j := by
      intro y
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rowEnt_lastInvRow]
    have hw : ∀ v ∈ V, dotR (n + 1) (lastInvRow n Uc) (fun j => (xv j : ℝ)) -
        dotR (n + 1) (lastInvRow n Uc) (toPt (n + 1) v) ≤ stepWidth n := by
      intro v hv
      have h1 := h _ hx (toPt (n + 1) v) (subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
      rw [hform, hform, ← Finset.sum_sub_distrib]
      refine le_trans (le_of_eq ?_) (le_trans (le_abs_self _) h1)
      exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨hlo, hhi⟩ := ceilMin_le_and_le (lastInvRow n Uc) hVne hx hw
    set k₀ := decodeIntILP (ceilMin (n + 1) (lastInvRow n Uc, V)) with hk₀
    -- the new coordinates
    set w := Ui *ᵥ xv with hwdef
    have hwlast : ∑ j : Fin (n + 1), rowEnt (lastInvRow n Uc) j * xv j = w (Fin.last n) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rowEnt_lastInvRow]
    rw [hwlast] at hlo hhi
    refine ⟨(w (Fin.last n) - k₀).toNat, ?_, List.ofFn fun i : Fin n => w i.castSucc, by simp, ?_⟩
    · have hnn : 0 ≤ w (Fin.last n) - k₀ := by omega
      refine Nat.le_floor ?_
      have : (((w (Fin.last n) - k₀).toNat : ℤ) : ℝ) = ((w (Fin.last n) - k₀ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      rw [Int.cast_natCast] at this
      rw [this]
      push_cast
      linarith
    · have hkt : k₀ + ((w (Fin.last n) - k₀).toNat : ℤ) = w (Fin.last n) := by
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      rw [hkt, matVec_rotRows]
      have hUw : Umat (n + 1) Uc *ᵥ w = xv := by
        rw [hwdef, Matrix.mulVec_mulVec, hUUi, Matrix.one_mulVec]
      rw [hUw]
      refine List.ext_getElem (by rw [List.length_ofFn, hxlen]) fun j h1 h2 => ?_
      rw [List.getElem_ofFn]
      exact (List.getD_eq_getElem _ _ h1).symm

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
