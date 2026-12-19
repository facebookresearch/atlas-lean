/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith

/-!
# The tensor GSVD and its angular distance

A pair of arrays shares its column indices, not necessarily its row indices. Each matricization
has its own pair of thin left frames and one common right factor. The core is computed from the
arrays by a change of coordinates; it is not supplied as part of the factorization data.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, Tensor GSVD of patient- and
platform-matched tumor and normal DNA copy-number profiles uncovers chromosome arm-wide patterns of
tumor-exclusive platform-consistent alterations encoding for cell transformation and predicting
ovarian cancer survival, PLoS ONE 10(4) (2015), e0121396, Mathematical Method: Tensor GSVD,
equations (1)–(6) and Theorem 1, and its S1 Appendix, Corollary A and Theorem A,
<https://doi.org/10.1371/journal.pone.0121396>.

For the matrix GSVD the paper cites its references [5–13], among them [7] C. F. Van Loan,
Generalizing the singular value decomposition, SIAM J. Numer. Anal. 13 (1976), 76–83,
<https://doi.org/10.1137/0713009>, and [8] C. C. Paige and M. A. Saunders, Towards a generalized
singular value decomposition, SIAM J. Numer. Anal. 18 (1981), 398–405,
<https://doi.org/10.1137/0718026>. For the angular distance it refers to [12] O. Alter,
P. O. Brown and D. Botstein, Generalized singular value decomposition for comparative analysis of
genome-scale expression data sets of two different organisms, Proc. Natl. Acad. Sci. USA 100
(2003), 3351–3356, <https://doi.org/10.1073/pnas.0530258100>, and [13] C. H. Lee, B. O. Alpert,
P. Sankaranarayanan and O. Alter, GSVD comparison of patient-matched normal and tumor aCGH
profiles reveals global copy-number alterations predicting glioblastoma multiforme survival,
PLoS ONE 7 (2012), e30098, <https://doi.org/10.1371/journal.pone.0030098>.
-/

@[expose] public section

namespace TensorGSVD

open Matrix
open scoped Kronecker NNReal

noncomputable section

/-- A normalized GSVD of a real pair is $A=U_1\operatorname{diag}(\sigma_1)V^T$,
$B=U_2\operatorname{diag}(\sigma_2)V^T$, where $U_i$ is `leftᵢ`, $\sigma_i$ is `σᵢ` and $V$ is
`right`. Both $U_i^T U_i=I$ and all weights are positive. The common $V$ is invertible with unit
columns, not necessarily orthogonal. Labels need not be sorted; decreasing generalized ratios
specify one possible order.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Construction”: equation (2) and the normalization,
invertibility and positivity conventions stated after equation (3),
<https://doi.org/10.1371/journal.pone.0121396>.

Sources: C. F. Van Loan, Generalizing the singular value decomposition, SIAM J. Numer. Anal. 13
(1976), 76–83, <https://doi.org/10.1137/0713009>; C. C. Paige and M. A. Saunders, Towards a
generalized singular value decomposition, SIAM J. Numer. Anal. 18 (1981), 398–405,
<https://doi.org/10.1137/0718026> (references [7] and [8] among the references [5–13] that the 2015
paper cites for the matrix GSVD).

Source: O. Alter, P. O. Brown and D. Botstein, Generalized singular value decomposition for
comparative analysis of genome-scale expression data sets of two different organisms, Proc. Natl.
Acad. Sci. USA 100 (2003), 3351–3356, Mathematical Methods: GSVD, whose genelets are normalized but
not necessarily orthogonal (here the columns of $V$) and whose arraylets are orthonormal (here the
columns of $U_i$), <https://doi.org/10.1073/pnas.0530258100> (reference [12] of the 2015 paper). -/
structure _root_.Matrix.GSVD {K H J : Type*} [Fintype K] [Fintype H] [Fintype J] [DecidableEq J]
    (A : Matrix K J ℝ) (B : Matrix H J ℝ) where
  /-- Thin orthonormal frame for the first input. -/
  left₁ : Matrix K J ℝ
  /-- Thin orthonormal frame for the second input. -/
  left₂ : Matrix H J ℝ
  /-- Common invertible right factor with unit columns. -/
  right : (Matrix J J ℝ)ˣ
  /-- Positive column weights for the first input. -/
  σ₁ : J → ℝ
  /-- Positive column weights for the second input. -/
  σ₂ : J → ℝ
  /-- The first frame has identity Gramian. -/
  gram₁ : left₁ᵀ * left₁ = 1
  /-- The second frame has identity Gramian. -/
  gram₂ : left₂ᵀ * left₂ = 1
  /-- Each common right column has squared length one. -/
  normalized : ∀ j, ∑ i, (right.val i j) ^ 2 = 1
  /-- Every first weight is strictly positive. -/
  pos₁ : ∀ j, 0 < σ₁ j
  /-- Every second weight is strictly positive. -/
  pos₂ : ∀ j, 0 < σ₂ j
  /-- The first factorization uses the transpose of the common right basis. -/
  decomp₁ : A = left₁ * diagonal σ₁ * right.valᵀ
  /-- The second factorization uses the same right basis. -/
  decomp₂ : B = left₂ * diagonal σ₂ * right.valᵀ

private theorem rank_factor {K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    (U : Matrix K J ℝ) (hU : Uᵀ * U = 1) (s : J → ℝ) (hp : ∀ j, 0 < s j)
    (V : (Matrix J J ℝ)ˣ) : (U * diagonal s * V.valᵀ).rank = Fintype.card J := by
  have hd : IsUnit (diagonal s).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne'
  have hv : IsUnit V.valᵀ.det := by
    rw [Matrix.det_transpose]
    exact V.isUnit.map Matrix.detMonoidHom
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hv, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hd]
  refine le_antisymm U.rank_le_card_width ?_
  simpa only [hU, Matrix.rank_one] using Matrix.rank_mul_le_right Uᵀ U

/-- If $(A,B)$ has a normalized positive thin GSVD with columns labeled by `J`, then
$\operatorname{rank}A=\operatorname{rank}B=|J|$; full column rank is a consequence for
witnesses, not an extra field of a witness. -/
theorem _root_.Matrix.GSVD.full_rank {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J]
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B) :
    A.rank = Fintype.card J ∧ B.rank = Fintype.card J :=
  ⟨(congrArg Matrix.rank g.decomp₁).trans (rank_factor _ g.gram₁ _ g.pos₁ _),
    (congrArg Matrix.rank g.decomp₂).trans (rank_factor _ g.gram₂ _ g.pos₂ _)⟩

/-- The signed angular coordinate of a finite ratio is $\arctan(r)-\pi/4$ (equation (5)).

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Interpretation”, equation (5),
<https://doi.org/10.1371/journal.pone.0121396>.

Sources: O. Alter, P. O. Brown and D. Botstein, Generalized singular value decomposition for
comparative analysis of genome-scale expression data sets of two different organisms, Proc. Natl.
Acad. Sci. USA 100 (2003), 3351–3356, <https://doi.org/10.1073/pnas.0530258100>; C. H. Lee, B. O.
Alpert, P. Sankaranarayanan and O. Alter, GSVD comparison of patient-matched normal and tumor aCGH
profiles reveals global copy-number alterations predicting glioblastoma multiforme survival, PLoS
ONE 7 (2012), e30098, <https://doi.org/10.1371/journal.pone.0030098> (references [12, 13], which the
2015 paper cites for this angular distance). -/
def ratioAngle (r : ℝ) : ℝ := Real.arctan r - Real.pi / 4

/-- For signed core entries $s,t$, return no angle if $t=0$, and $\arctan(s/t)-\pi/4$ otherwise.
Only ratios arising from a nonzero pair of corresponding GSVD entries are necessarily positive. -/
def coreAngle (s t : ℝ) : Option ℝ := if t = 0 then none else some (ratioAngle (s / t))

/-- For $0<r$, the centered angle satisfies $-\pi/4<\arctan(r)-\pi/4<\pi/4$. -/
theorem ratioAngle_mem {r : ℝ} (hr : 0 < r) :
    -(Real.pi / 4) < ratioAngle r ∧ ratioAngle r < Real.pi / 4 := by
  unfold ratioAngle
  constructor <;> linarith [Real.arctan_pos.mpr hr, Real.arctan_lt_pi_div_two r]

/-- For every real $r$, $\arctan(r)-\pi/4=0$ if and only if $r=1$. -/
theorem ratioAngle_eq_zero_iff (r : ℝ) : ratioAngle r = 0 ↔ r = 1 :=
  sub_eq_zero.trans Real.arctan_eq_pi_div_four

/-- For $0<r$, $\arctan(r^{-1})-\pi/4=-(\arctan(r)-\pi/4)$: exchanging the two weights
reverses the sign of the angle, not its magnitude. -/
theorem ratioAngle_inv {r : ℝ} (hr : 0 < r) : ratioAngle r⁻¹ = -ratioAngle r := by
  unfold ratioAngle
  rw [Real.arctan_inv_of_pos hr]
  ring

/-- The uncentered angle satisfies $\tan(\mathrm{ratioAngle}(r)+\pi/4)=r$. The two individual
weights need not themselves be sine and cosine in the unit-column normalization. -/
theorem tan_ratioAngle_add (r : ℝ) : Real.tan (ratioAngle r + Real.pi / 4) = r := by
  simp [ratioAngle]

/-- $\arctan(r)-\pi/4\to\pi/4$ as $r\to\infty$. -/
theorem ratioAngle_tendsto_atTop : Filter.Tendsto ratioAngle Filter.atTop (nhds (Real.pi / 4)) := by
  have h : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  unfold ratioAngle
  convert h.sub_const (Real.pi / 4) using 2
  ring

/-- $\arctan(r)-\pi/4\to-\pi/4$ as $r\to0^+$. -/
theorem ratioAngle_tendsto_zero_pos :
    Filter.Tendsto ratioAngle (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.pi / 4))) := by
  have h := (Real.continuous_arctan.continuousAt (x := 0)).tendsto.sub_const (Real.pi / 4)
  unfold ratioAngle
  simpa only [Real.arctan_zero, zero_sub] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

/-- For nonnegative weights $s,t$, return $\arctan(s/t)-\pi/4$ if $t>0$, including $-\pi/4$
when $s=0$. For $t=0<s$ return $\pi/4$; at the origin return no angle. The axis values are
boundary conventions, not angles attained by strictly positive finite weights. -/
def weightAngle (s t : ℝ≥0) : Option ℝ :=
  if t = 0 then (if s = 0 then none else some (Real.pi / 4))
  else some (ratioAngle ((s : ℝ) / t))

/-- For $s\ne0$, `weightAngle s 0` returns $\pi/4$ and `weightAngle 0 s` returns $-\pi/4$. -/
theorem weightAngle_axes {s : ℝ≥0} (hs : s ≠ 0) :
    weightAngle s 0 = some (Real.pi / 4) ∧ weightAngle 0 s = some (-(Real.pi / 4)) := by
  simp [weightAngle, hs, ratioAngle]

/-- Contract the unfolded array as $U^TDT$, using row frame $U$ and right coordinate map $T$. -/
def contract {K J I : Type*} [Fintype K] [Fintype J] (U : Matrix K J ℝ)
    (D : Matrix K J ℝ) (T : Matrix J I ℝ) : Matrix J I ℝ := Uᵀ * D * T

private theorem contract_eq {K J I : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    {U D : Matrix K J ℝ} {s : J → ℝ} {V : Matrix J J ℝ}
    (hU : Uᵀ * U = 1) (hD : D = U * diagonal s * Vᵀ) (T : Matrix J I ℝ) :
    contract U D T = diagonal s * (Vᵀ * T) := by
  rw [contract, hD, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
    Matrix.mul_assoc]

/-- For any right coordinate map $T$, $(U_1^TAT)_{ap}=\sigma_{1a}(V^TT)_{ap}$ and
$(U_2^TBT)_{ap}=\sigma_{2a}(V^TT)_{ap}$, where $U_i$, $\sigma_i$ and $V$ are the data of `g`:
both contracted rows are multiples of the same row. This is the row-mode comparison in
equation (6), independent of tensor order. -/
theorem _root_.Matrix.GSVD.contract_entries {K H J I : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B)
    (T : Matrix J I ℝ) (a : J) (p : I) :
    contract g.left₁ A T a p = g.σ₁ a * (g.right.valᵀ * T) a p ∧
    contract g.left₂ B T a p = g.σ₂ a * (g.right.valᵀ * T) a p := by
  rw [contract_eq g.gram₁ g.decomp₁, contract_eq g.gram₂ g.decomp₂,
    Matrix.diagonal_mul, Matrix.diagonal_mul]
  exact ⟨rfl, rfl⟩

/-- For the frames $U_i$ and weights $\sigma_i$ of `g`, let $x=(U_1^T A T)_{ap}$ and
$y=(U_2^T B T)_{ap}$. Then $x=0$ iff $y=0$. If $y\ne0$ then
$x/y=\sigma_{1a}/\sigma_{2a}$ and the centered angle is $\arctan(\sigma_{1a}/\sigma_{2a})-\pi/4$;
otherwise the angle is absent. -/
theorem _root_.Matrix.GSVD.contract_angles {K H J I : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B)
    (T : Matrix J I ℝ) (a : J) (p : I) :
    let x := contract g.left₁ A T a p
    let y := contract g.left₂ B T a p
    (x = 0 ↔ y = 0) ∧ (y ≠ 0 → x / y = g.σ₁ a / g.σ₂ a) ∧
      coreAngle x y = if y = 0 then none else some (ratioAngle (g.σ₁ a / g.σ₂ a)) := by
  obtain ⟨h₁, h₂⟩ := g.contract_entries T a p
  dsimp only
  rw [h₁, h₂]
  by_cases hz : (g.right.valᵀ * T) a p = 0
  · simp [hz, coreAngle]
  · simp [hz, (g.pos₁ a).ne', (g.pos₂ a).ne', coreAngle, mul_div_mul_right _ _ hz]

/-- Third-order arrays indexed by one row and two matched coordinates. -/
abbrev Array₃ (K X Y : Type*) := K → X → Y → ℝ

/-- Row-preserving unfolding with `K` rows and `X × Y` columns: entry $(k,(x,y))$ is
$D_{k,x,y}$. -/
def rowMode {K X Y : Type*} (D : Array₃ K X Y) : Matrix K (X × Y) ℝ :=
  Matrix.of fun k p => D k p.1 p.2

/-- First column-mode unfolding with `K × Y` rows and `X` columns: entry $((k,y),x)$ is
$D_{k,x,y}$. -/
def xMode {K X Y : Type*} (D : Array₃ K X Y) : Matrix (K × Y) X ℝ :=
  Matrix.of fun p x => D p.1 x p.2

/-- Second column-mode unfolding with `K × X` rows and `Y` columns: entry $((k,x),y)$ is
$D_{k,x,y}$. -/
def yMode {K X Y : Type*} (D : Array₃ K X Y) : Matrix (K × X) Y ℝ :=
  Matrix.of fun p y => D p.1 p.2 y

/-- Factor data for third-order arrays `A` and `B`: matrix GSVDs `row` of
`(rowMode A, rowMode B)`, `x` of `(xMode A, xMode B)` and `y` of `(yMode A, yMode B)`, whose
columns are indexed by `X × Y`, `X` and `Y`, respectively. The row frames $U_i$ come from `row`;
the common right bases $V_x,V_y$ come from `x` and `y`. Thus
$\mathrm{rowMode}(A)=U_1\operatorname{diag}(\sigma_1)V^T$ and
$\mathrm{rowMode}(B)=U_2\operatorname{diag}(\sigma_2)V^T$ with the data of `row`, and likewise for
`x` and `y` with right factors $V_x$ and $V_y$. No core or reconstruction hypothesis is
supplied. -/
structure Pair {K H X Y : Type*} [Fintype K] [Fintype H] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Array₃ K X Y) (B : Array₃ H X Y) where
  row : Matrix.GSVD (rowMode A) (rowMode B)
  x : Matrix.GSVD (xMode A) (xMode B)
  y : Matrix.GSVD (yMode A) (yMode B)

section Coordinates

variable {K H X Y : Type*} [Fintype K] [Fintype H] [Fintype X] [Fintype Y]
variable [DecidableEq X] [DecidableEq Y] {A : Array₃ K X Y} {B : Array₃ H X Y}

/-- The right analysis map is $V^{-T}\otimes W^{-T}$, indexed by pairs in that order. Neither
column basis is assumed orthogonal. -/
def analysisMap (V : (Matrix X X ℝ)ˣ) (W : (Matrix Y Y ℝ)ˣ) : Matrix (X × Y) (X × Y) ℝ :=
  V.invᵀ ⊗ₖ W.invᵀ

/-- $(V^{-T}\otimes W^{-T})(V^T\otimes W^T)=1$: the two column coordinate changes cancel
against the primal synthesis factors. -/
theorem analysisMap_mul_synthesis (V : (Matrix X X ℝ)ˣ) (W : (Matrix Y Y ℝ)ˣ) :
    analysisMap V W * (V.valᵀ ⊗ₖ W.valᵀ) = 1 := by
  rw [analysisMap, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
  simp

/-- The first unfolded core is $R_1=U_1^T\,\mathrm{rowMode}(A)\,(V_x^{-T}\otimes V_y^{-T})$,
where $U_1$ is the first left frame of `g.row` and $V_x,V_y$ are the right factors of `g.x` and
`g.y` (equation (6)). -/
def Pair.core₁ (g : Pair A B) : Matrix (X × Y) (X × Y) ℝ :=
  contract g.row.left₁ (rowMode A) (analysisMap g.x.right g.y.right)

/-- The second unfolded core is $R_2=U_2^T\,\mathrm{rowMode}(B)\,(V_x^{-T}\otimes V_y^{-T})$,
where $U_2$ is the second left frame of `g.row` and $V_x,V_y$ are the same right factors of `g.x`
and `g.y` (equation (6)). -/
def Pair.core₂ (g : Pair A B) : Matrix (X × Y) (X × Y) ℝ :=
  contract g.row.left₂ (rowMode B) (analysisMap g.x.right g.y.right)

/-- The entries $r_1,r_2$ of `g.core₁` and `g.core₂` at $(a,(b,c))$ vanish together. If
$r_2\ne0$ then $r_1/r_2=\sigma_{1a}/\sigma_{2a}$, with the weights $\sigma_i$ of `g.row`, and
their angle is $\arctan(\sigma_{1a}/\sigma_{2a})-\pi/4$. At a common zero the angle is absent
(Theorem 1 on its defined domain).

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, Mathematical Method: Tensor GSVD, “Interpretation”, Theorem 1 and equations (5)–(6),
<https://doi.org/10.1371/journal.pone.0121396>. -/
theorem Pair.core_angles (g : Pair A B) (a : X × Y) (b : X) (c : Y) :
    (g.core₁ a (b, c) = 0 ↔ g.core₂ a (b, c) = 0) ∧
    (g.core₂ a (b, c) ≠ 0 → g.core₁ a (b, c) / g.core₂ a (b, c) = g.row.σ₁ a / g.row.σ₂ a) ∧
    coreAngle (g.core₁ a (b, c)) (g.core₂ a (b, c)) =
      if g.core₂ a (b, c) = 0 then none else some (ratioAngle (g.row.σ₁ a / g.row.σ₂ a)) :=
  g.row.contract_angles _ a (b, c)

private theorem contract_bounds {K H J I : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {D : Matrix K J ℝ} {E : Matrix H J ℝ} (g : Matrix.GSVD D E)
    (T : Matrix J I ℝ) (a : J) (p : I) (h : contract g.left₂ E T a p ≠ 0) :
    let r := contract g.left₁ D T a p / contract g.left₂ E T a p
    0 < r ∧ |ratioAngle r| < Real.pi / 4 := by
  dsimp only
  rw [(g.contract_angles T a p).2.1 h]
  have hr := div_pos (g.pos₁ a) (g.pos₂ a)
  exact ⟨hr, abs_lt.mpr (ratioAngle_mem hr)⟩

/-- For the cores $R_1,R_2$ of `g`, if $R_2(a,p)\ne0$, the ratio $r=R_1(a,p)/R_2(a,p)$ is
positive and
$|\arctan(r)-\pi/4|<\pi/4$, including when both entries are negative. -/
theorem Pair.core_angle_bounds (g : Pair A B) (a : X × Y) (p : X × Y) (h : g.core₂ a p ≠ 0) :
    0 < g.core₁ a p / g.core₂ a p ∧
      |ratioAngle (g.core₁ a p / g.core₂ a p)| < Real.pi / 4 :=
  contract_bounds g.row (analysisMap g.x.right g.y.right) a p h

private theorem recover {K J I : Type*} [Fintype K] [Fintype J] [Fintype I] [DecidableEq J]
    {U D : Matrix K J ℝ} {s : J → ℝ} {V : Matrix J J ℝ} (hU : Uᵀ * U = 1)
    (hD : D = U * diagonal s * Vᵀ) {T : Matrix J I ℝ} {S : Matrix I J ℝ} (hTS : T * S = 1) :
    D = U * contract U D T * S := by
  rw [contract_eq hU hD]
  simpa only [Matrix.mul_assoc, hTS, Matrix.mul_one] using hD

/-- With the computed cores $R_i$ of `g`, the left frames $U_i$ of `g.row` and the right
factors $V_x,V_y$ of `g.x` and `g.y`, $\mathrm{rowMode}(A)=U_1R_1(V_x^T\otimes V_y^T)$ and
$\mathrm{rowMode}(B)=U_2R_2(V_x^T\otimes V_y^T)$, the first identity of equation (6). No square
inverse of the rectangular left frame is needed. -/
theorem Pair.reconstruct (g : Pair A B) :
    rowMode A = g.row.left₁ * g.core₁ * (g.x.right.valᵀ ⊗ₖ g.y.right.valᵀ) ∧
    rowMode B = g.row.left₂ * g.core₂ * (g.x.right.valᵀ ⊗ₖ g.y.right.valᵀ) :=
  ⟨recover g.row.gram₁ g.row.decomp₁ (analysisMap_mul_synthesis _ _),
    recover g.row.gram₂ g.row.decomp₂ (analysisMap_mul_synthesis _ _)⟩

omit [Fintype K] [DecidableEq X] [DecidableEq Y] in
/-- Entrywise, $(UR(V^T\otimes W^T))_{k,(x,y)}=\sum_{a,b,c}U_{ka}R_{a,(b,c)}V_{xb}W_{yc}$:
synthesis is a sum of outer products, with independent indices in each mode. -/
theorem synthesis_apply (U : Matrix K (X × Y) ℝ) (R : Matrix (X × Y) (X × Y) ℝ)
    (V : Matrix X X ℝ) (W : Matrix Y Y ℝ) (k : K) (x : X) (y : Y) :
    (U * R * (Vᵀ ⊗ₖ Wᵀ)) k (x, y) =
      ∑ a, ∑ b, ∑ c, U k a * R a (b, c) * (V x b * W y c) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Matrix.kronecker_apply,
    Matrix.transpose_apply, mul_assoc]

/-- The squared share is $R_{ap}^2/\sum_{ij}R_{ij}^2$ (equation (4)). It represents a
normalized share only for nonzero total mass; Lean division returns zero at zero mass. -/
def significance {I J : Type*} [Fintype I] [Fintype J] (R : Matrix I J ℝ)
    (a : I) (p : J) : ℝ :=
  R a p ^ 2 / (∑ i, ∑ j, R i j ^ 2)

/-- If $\sum_{i,j}R_{ij}^2\ne0$, then $\sum_{a,p}R_{ap}^2/\sum_{i,j}R_{ij}^2=1$. -/
theorem sum_significance {I J : Type*} [Fintype I] [Fintype J] (R : Matrix I J ℝ)
    (h : (∑ i, ∑ j, R i j ^ 2) ≠ 0) : ∑ a, ∑ p, significance R a p = 1 := by
  simpa only [significance, div_eq_mul_inv, ← Finset.sum_mul] using div_self h

/-- For the data $U_i$, $\sigma_i$, $V$ of `g`, $U_1^TAV^{-T}=\operatorname{diag}(\sigma_1)$ and
$U_2^TBV^{-T}=\operatorname{diag}(\sigma_2)$. This uses the right basis of `g` itself, not an
independently chosen matched-mode basis. -/
theorem _root_.Matrix.GSVD.orderTwo {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J]
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B) :
    contract g.left₁ A g.right.invᵀ = diagonal g.σ₁ ∧
    contract g.left₂ B g.right.invᵀ = diagonal g.σ₂ := by
  rw [contract_eq g.gram₁ g.decomp₁, contract_eq g.gram₂ g.decomp₂, ← Matrix.transpose_mul]
  simp

end Coordinates

section Identity

variable {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The identity reference array has entry $1$ at $(p,x,y)$ if $p=(x,y)$, and $0$ otherwise. -/
def identityArray : Array₃ (X × Y) X Y := fun p x y => (1 : Matrix (X × Y) _ ℝ) p (x, y)

omit [Fintype X] [Fintype Y] in
/-- The row unfolding of the identity reference is the identity matrix on pairs. -/
theorem rowMode_identityArray : rowMode (identityArray (X := X) (Y := Y)) = 1 := rfl

/-- For the identity reference, the first and second matched unfoldings have Gramians
$|Y|I_X$ and $|X|I_Y$, respectively. -/
theorem identityArray_grams :
    let D := identityArray (X := X) (Y := Y)
    (xMode D)ᵀ * xMode D = (Fintype.card Y : ℝ) • (1 : Matrix X X ℝ) ∧
    (yMode D)ᵀ * yMode D = (Fintype.card X : ℝ) • (1 : Matrix Y Y ℝ) := by
  constructor
  · ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.mul_apply, Fintype.sum_prod_type, xMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, ite_and]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, xMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, h, Ne.symm h, ite_and]
  · ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.mul_apply, Fintype.sum_prod_type, yMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, ite_and]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, yMode, identityArray, Matrix.one_apply,
        Prod.mk.injEq, h, Ne.symm h, ite_and]

private theorem gram_factor {K J : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    {D U : Matrix K J ℝ} {V : Matrix J J ℝ} {s : J → ℝ} (hU : Uᵀ * U = 1)
    (hD : D = U * diagonal s * Vᵀ) :
    Dᵀ * D = V * diagonal (fun i => s i ^ 2) * Vᵀ := by
  rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal s) (diagonal s), Matrix.diagonal_mul_diagonal, pow_two]

/-- If $A^TA=cI$ for some real $c$, the common right basis $V$ of `g` satisfies $V^TV=I$: an
isotropic Gramian forces it to be orthonormal, and unit column norms remove the remaining
diagonal scaling. -/
theorem _root_.Matrix.GSVD.right_gram_of_scalar {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B)
    {c : ℝ} (h : Aᵀ * A = c • (1 : Matrix J J ℝ)) : g.right.valᵀ * g.right.val = 1 := by
  have hd := (gram_factor g.gram₁ g.decomp₁).symm.trans h
  have he := congrArg (fun Z : Matrix J J ℝ => g.right.inv * Z * g.right.val) hd
  simp only [← Matrix.mul_assoc, g.right.inv_val, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul] at he
  rw [Matrix.mul_assoc] at he
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using
      g.normalized i
  · have e := congrFun (congrFun he i) j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero] at e
    exact ((mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (g.pos₁ i).ne')).trans
      (Matrix.one_apply_ne hij).symm

private theorem singular_frames {K H J : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J]
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B)
    (hV : g.right.valᵀ * g.right.val = 1) :
    (B * Bᵀ) * g.left₂ = g.left₂ * diagonal (fun i => g.σ₂ i ^ 2) ∧
    (Bᵀ * B) * g.right.val = g.right.val * diagonal (fun i => g.σ₂ i ^ 2) := by
  constructor
  · conv_lhs => lhs; rw [show B * Bᵀ = _ from congrArg (fun D : Matrix H J ℝ => D * Dᵀ) g.decomp₂]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc, g.gram₂, Matrix.mul_one, ← Matrix.mul_assoc g.right.valᵀ,
      hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal, pow_two]
  · rw [gram_factor g.gram₂ g.decomp₂, Matrix.mul_assoc _ g.right.valᵀ, hV, Matrix.mul_one]

/-- Let `rowMode A` be the identity, write $B_{(1)},B_{(x)},B_{(y)}$ for `rowMode B`, `xMode B`
and `yMode B`, take $U_2,\sigma_2$ from `g.row`, $V_x,\sigma_{2x}$ from `g.x` and $V_y,\sigma_{2y}$
from `g.y`. Then $V_x^TV_x=I$, $V_y^TV_y=I$,
$(B_{(1)}B_{(1)}^T)U_2=U_2\operatorname{diag}(\sigma_2^2)$,
$(B_{(x)}^TB_{(x)})V_x=V_x\operatorname{diag}(\sigma_{2x}^2)$ and
$(B_{(y)}^TB_{(y)})V_y=V_y\operatorname{diag}(\sigma_{2y}^2)$: the factors of the second
array are orthonormal singular-vector frames of its three unfoldings. This is the factor part of
Theorem A, which states that the tensor GSVD then reduces to the HOSVD of the second array;
`Pair.reconstruct` gives the matching expansion of `rowMode B`.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, S1 Appendix, Theorem A, <https://doi.org/10.1371/journal.pone.0121396>. -/
theorem Pair.identity_hosvd {A : Array₃ (X × Y) X Y} {B : Array₃ H X Y}
    (hI : rowMode A = 1) (g : Pair A B) :
    g.x.right.valᵀ * g.x.right.val = 1 ∧ g.y.right.valᵀ * g.y.right.val = 1 ∧
    (rowMode B * (rowMode B)ᵀ) * g.row.left₂ =
      g.row.left₂ * diagonal (fun a => g.row.σ₂ a ^ 2) ∧
    ((xMode B)ᵀ * xMode B) * g.x.right.val = g.x.right.val * diagonal (fun b => g.x.σ₂ b ^ 2) ∧
    ((yMode B)ᵀ * yMode B) * g.y.right.val = g.y.right.val * diagonal (fun c => g.y.σ₂ c ^ 2) := by
  have he : A = identityArray := by
    funext k x y
    exact congrFun (congrFun hI k) (x, y)
  subst A
  obtain ⟨hx, hy⟩ := identityArray_grams (X := X) (Y := Y)
  have hr := g.row.right_gram_of_scalar (c := 1) (by rw [hI]; simp)
  have hX := g.x.right_gram_of_scalar hx
  have hY := g.y.right_gram_of_scalar hy
  exact ⟨hX, hY, (singular_frames g.row hr).1, (singular_frames g.x hX).2,
    (singular_frames g.y hY).2⟩

end Identity

section Modes

variable {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℕ}

/-- Preserving mode $i$ gives $D_i[(k,r),b]=D[k,p]$, where $p_i=b$ and $p_j=r_j$ for
$j\ne i$. The other matched coordinates become part of the row index. -/
def columnMode {K : Type*} (D : Matrix K ((j : I) → Fin (d j)) ℝ) (i : I) :
    Matrix (K × ((j : {j // j ≠ i}) → Fin (d j.1))) (Fin (d i)) ℝ :=
  Matrix.of fun p b => D p.1 ((Equiv.piSplitAt i (fun j => Fin (d j))).symm (b, p.2))

/-- Factor data for row arrays `A` and `B` whose columns are tuples $p$ of matched indices: a
matrix GSVD `row` of $(A,B)$ and, for every mode $i$, a GSVD `col i` of `columnMode A i` and
`columnMode B i`, whose entries are $A[k,p]$ and $B[h,p]$ at $((k,p_{-i}),p_i)$ and
$((h,p_{-i}),p_i)$. It is data, not an existence algorithm. -/
structure MultiPair {K H : Type*} [Fintype K] [Fintype H]
    (A : Matrix K ((j : I) → Fin (d j)) ℝ) (B : Matrix H ((j : I) → Fin (d j)) ℝ) where
  row : Matrix.GSVD A B
  col : ∀ i, Matrix.GSVD (columnMode A i) (columnMode B i)

/-- For square factors $F_i$, the product map has entry $\prod_i F_i(a_i,b_i)$ at $(a,b)$. -/
def modeProduct (F : (i : I) → Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    Matrix ((j : I) → Fin (d j)) ((j : I) → Fin (d j)) ℝ :=
  Matrix.of fun a b => ∏ i, F i (a i) (b i)

private theorem modeProduct_mul (F G : (i : I) → Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    modeProduct F * modeProduct G = modeProduct (fun i => F i * G i) := by
  classical
  ext a b
  simp only [modeProduct, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i j => F i (a i) j * G i j (b i)).symm

omit [DecidableEq I] in
private theorem modeProduct_one : modeProduct (fun i => (1 : Matrix (Fin (d i)) _ ℝ)) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [modeProduct]
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp fun e => h (funext e)
    rw [Matrix.one_apply_ne h, modeProduct, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

variable {K H : Type*} [Fintype K] [Fintype H]
variable {A : Matrix K ((j : I) → Fin (d j)) ℝ} {B : Matrix H ((j : I) → Fin (d j)) ℝ}

/-- The coordinate change on all matched indices: `modeProduct` of the matrices $V_i^{-T}$,
with entry $\prod_i V_i^{-T}(a_i,b_i)$ at $(a,b)$, where $V_i$ is the right factor of
`g.col i`. -/
def MultiPair.analysis (g : MultiPair A B) := modeProduct fun i => (g.col i).right.invᵀ

/-- The primal synthesis factor: `modeProduct` of the matrices $V_i^T$, with entry
$\prod_i V_i^T(a_i,b_i)$ at $(a,b)$, where $V_i$ is the right factor of `g.col i`. -/
def MultiPair.synthesis (g : MultiPair A B) := modeProduct fun i => (g.col i).right.valᵀ

/-- In every finite order `g.analysis * g.synthesis = 1`: the mode product of the matrices
$V_i^{-T}$ times that of the matrices $V_i^T$ is the identity. -/
theorem MultiPair.analysis_mul_synthesis (g : MultiPair A B) : g.analysis * g.synthesis = 1 := by
  unfold analysis synthesis
  rw [modeProduct_mul]
  simpa [← Matrix.transpose_mul] using (modeProduct_one (d := d))

/-- In arbitrary finite order $A=U_1R_1S$ and $B=U_2R_2S$, where $U_i$ are the left frames of
`g.row`, $R_1=U_1^TAG$ and $R_2=U_2^TBG$ are the cores contracted with $G$ = `g.analysis`, and
$S$ is `g.synthesis`. -/
theorem MultiPair.reconstruct (g : MultiPair A B) :
    A = g.row.left₁ * contract g.row.left₁ A g.analysis * g.synthesis ∧
    B = g.row.left₂ * contract g.row.left₂ B g.analysis * g.synthesis :=
  ⟨recover g.row.gram₁ g.row.decomp₁ g.analysis_mul_synthesis,
    recover g.row.gram₂ g.row.decomp₂ g.analysis_mul_synthesis⟩

/-- In any finite order the two contracted core entries $u,v$ vanish together. If $v\ne0$,
$u/v=\sigma_{1a}/\sigma_{2a}$ and the angle is $\arctan(\sigma_{1a}/\sigma_{2a})-\pi/4$;
a common zero has no angle. -/
theorem MultiPair.core_angles (g : MultiPair A B) (a p : (j : I) → Fin (d j)) :
    let u := contract g.row.left₁ A g.analysis a p
    let v := contract g.row.left₂ B g.analysis a p
    (u = 0 ↔ v = 0) ∧ (v ≠ 0 → u / v = g.row.σ₁ a / g.row.σ₂ a) ∧
      coreAngle u v = if v = 0 then none else some (ratioAngle (g.row.σ₁ a / g.row.σ₂ a)) :=
  g.row.contract_angles _ a p

/-- In any finite order a nonzero denominator gives a positive core ratio $r$ and
$|\arctan(r)-\pi/4|<\pi/4$. -/
theorem MultiPair.core_angle_bounds (g : MultiPair A B) (a p : (j : I) → Fin (d j))
    (h : contract g.row.left₂ B g.analysis a p ≠ 0) :
    let r := contract g.row.left₁ A g.analysis a p / contract g.row.left₂ B g.analysis a p
    0 < r ∧ |ratioAngle r| < Real.pi / 4 :=
  contract_bounds g.row g.analysis a p h

end Modes

section OneMatchedMode

/-- Pull back the two matrices to the matrices with entries $A_{k(i),e(j)}$ and $B_{h(i),e(j)}$
at $(i,j)$. The left frames are relabeled by $(k,e)$ and $(h,e)$ and the common right factor by
$(e,e)$. -/
def _root_.Matrix.GSVD.submatrix {K H J K' H' J' : Type*} [Fintype K] [Fintype H] [Fintype J]
    [DecidableEq J] [Fintype K'] [Fintype H'] [Fintype J'] [DecidableEq J']
    {A : Matrix K J ℝ} {B : Matrix H J ℝ} (g : Matrix.GSVD A B) (k : K' ≃ K) (h : H' ≃ H)
    (e : J' ≃ J) : Matrix.GSVD (A.submatrix k e) (B.submatrix h e) where
  left₁ := g.left₁.submatrix k e
  left₂ := g.left₂.submatrix h e
  right := Matrix.GeneralLinearGroup.reindex ℝ e.symm g.right
  σ₁ := g.σ₁ ∘ e
  σ₂ := g.σ₂ ∘ e
  gram₁ := by
    change g.left₁ᵀ.submatrix e k * g.left₁.submatrix k e = 1
    rw [Matrix.submatrix_mul_equiv, g.gram₁, Matrix.submatrix_one_equiv]
  gram₂ := by
    change g.left₂ᵀ.submatrix e h * g.left₂.submatrix h e = 1
    rw [Matrix.submatrix_mul_equiv, g.gram₂, Matrix.submatrix_one_equiv]
  normalized j := (e.sum_comp fun i => g.right.val i (e j) ^ 2).trans (g.normalized (e j))
  pos₁ j := g.pos₁ (e j)
  pos₂ j := g.pos₂ (e j)
  decomp₁ := by
    change A.submatrix k e = _ * _ * g.right.valᵀ.submatrix e e
    rw [← Matrix.submatrix_diagonal_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← g.decomp₁]
  decomp₂ := by
    change B.submatrix h e = _ * _ * g.right.valᵀ.submatrix e e
    rw [← Matrix.submatrix_diagonal_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← g.decomp₂]

variable {n : ℕ} {K H : Type*} [Fintype K] [Fintype H]

/-- For an order-two array, the one-tuple $a$ labels column $a(\ast)$: the entry at
$(k,a)$ is $D_{k,a(\ast)}$. -/
def singleMode {L : Type*} (D : Matrix L (Fin n) ℝ) : Matrix L (Unit → Fin n) ℝ :=
  of fun k a => D k (a ())

/-- For one matched mode the omitted-index tuple $r$ is empty, so its unfolding row
$(k,r)$ corresponds uniquely to $k$. -/
def singleRow (L : Type*) (n : ℕ) :
    (L × ({i : Unit // i ≠ ()} → Fin n)) ≃ L where
  toFun p := p.1
  invFun k := (k, fun j => False.elim (j.2 (Subsingleton.elim _ _)))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    exact False.elim (j.2 (Subsingleton.elim _ _))
  right_inv _ := rfl

variable {A : Matrix K (Fin n) ℝ} {B : Matrix H (Fin n) ℝ}

/-- Choose compatible factors for a pair of second-order tensors. The sole matched-mode GSVD
and the row GSVD are both transported from the *same* matrix GSVD: each has the frames
$U_i$, weights $\sigma_i$ and right factor $V$ of `g`, with columns relabeled by
$a\mapsto a(\ast)$ in the row GSVD and rows by $(k,r)\mapsto k$ in the matched-mode GSVD. An
arbitrary `MultiPair` need not make this choice, in particular in a repeated-ratio block. -/
def _root_.Matrix.GSVD.toMultiPair (g : Matrix.GSVD A B) :
    MultiPair (d := fun _ : Unit => n) (singleMode A) (singleMode B) where
  row := g.submatrix (Equiv.refl K) (Equiv.refl H) (Equiv.funUnique Unit (Fin n))
  col i := by
    cases i
    exact g.submatrix (singleRow K n) (singleRow H n) (Equiv.refl (Fin n))

/-- For compatible one-mode factors the analysis map is $V^{-T}$, where $V$ is the right
factor of the row GSVD `g.toMultiPair.row`, that is, the right factor of `g` after reindexing
its one-component tuples. -/
theorem _root_.Matrix.GSVD.toMultiPair_analysis (g : Matrix.GSVD A B) :
    g.toMultiPair.analysis = g.toMultiPair.row.right.invᵀ := by
  ext i j
  change (∏ _k : Unit, _) = _
  rw [Fintype.prod_unique]
  rfl

/-- For the compatible factors `g.toMultiPair` of `singleMode A` and `singleMode B`, the computed
cores are $R_i=\operatorname{diag}(\sigma_i)$, $i=1,2$, with the weights $\sigma_i$ of `g` and the
one-component tuples $a$ as labels (diagonal entry $\sigma_i(a(\ast))$). This is the conclusion
$R_i=\Sigma_i$ of Corollary A, that the tensor GSVD of two second-order tensors reduces to their
matrix GSVD, for this compatible choice of factors.

Source: P. Sankaranarayanan, T. E. Schomay, K. A. Aiello and O. Alter, PLoS ONE 10(4) (2015),
e0121396, S1 Appendix, Corollary A, <https://doi.org/10.1371/journal.pone.0121396>. -/
theorem _root_.Matrix.GSVD.toMultiPair_cores (g : Matrix.GSVD A B) :
    let m := g.toMultiPair
    contract m.row.left₁ (singleMode A) m.analysis = diagonal (fun a => g.σ₁ (a ())) ∧
    contract m.row.left₂ (singleMode B) m.analysis = diagonal (fun a => g.σ₂ (a ())) := by
  dsimp only
  rw [g.toMultiPair_analysis]
  exact g.toMultiPair.row.orderTwo

end OneMatchedMode

section TwoMatchedModes

variable {d : Fin 2 → ℕ}

/-- The array as a matrix over tuples: entry $(k,p)$ is $A_{k,p_0,p_1}$, so the tuple $p$
represents the pair $(p_0,p_1)$; mode zero is the first matched coordinate and mode one is the
second. -/
def twoMode {K : Type*} (A : Array₃ K (Fin (d 0)) (Fin (d 1))) :
    Matrix K ((i : Fin 2) → Fin (d i)) ℝ := of fun k p => A k (p 0) (p 1)

/-- In a two-mode unfolding along `i`, the tuple $z$ of remaining coordinates is determined by
its coordinate at the other mode `j`: the equivalence sends $z$ to $z_j$. -/
def otherIndex (d : Fin 2 → ℕ) (i j : Fin 2) (h : j ≠ i) :
    ((z : {l : Fin 2 // l ≠ i}) → Fin (d z.1)) ≃ Fin (d j) := by
  letI : Unique {l : Fin 2 // l ≠ i} :=
    { default := ⟨j, h⟩, uniq := fun z => Subtype.ext (by change z.val = j; have := z.2; omega) }
  exact Equiv.piUnique fun z : {l : Fin 2 // l ≠ i} => Fin (d z.1)

variable {K H : Type*} [Fintype K] [Fintype H]
variable {A : Array₃ K (Fin (d 0)) (Fin (d 1))} {B : Array₃ H (Fin (d 0)) (Fin (d 1))}

/-- Reindex all three GSVDs of a third-order pair into `MultiPair`: the row GSVD is `g.row`
with columns relabeled by $p\mapsto(p_0,p_1)$, and the GSVDs of modes 0 and 1 are `g.x` and
`g.y` with rows relabeled by $(k,r)\mapsto(k,r_1)$ and $(k,r)\mapsto(k,r_0)$. Frames, weights
and right factors keep their entries under these relabelings. -/
def Pair.toMultiPair (g : Pair A B) : MultiPair (twoMode (d := d) A) (twoMode B) where
  row := g.row.submatrix (.refl K) (.refl H) (piFinTwoEquiv fun i => Fin (d i))
  col
    | 0 => g.x.submatrix ((Equiv.refl K).prodCongr (otherIndex d 0 1 (by decide)))
        ((Equiv.refl H).prodCongr (otherIndex d 0 1 (by decide))) (.refl _)
    | 1 => g.y.submatrix ((Equiv.refl K).prodCongr (otherIndex d 1 0 (by decide)))
        ((Equiv.refl H).prodCongr (otherIndex d 1 0 (by decide))) (.refl _)

/-- Read a two-mode tuple GSVD back as the row, first-column and second-column GSVDs of
`A` and `B`, by the inverse relabelings of `Pair.toMultiPair`: `row` is `g.row` with columns
$(x,y)$ read as the tuple $p$ with $p_0=x$, $p_1=y$, and `x`, `y` come from `g.col 0` and
`g.col 1`. In particular existence of a `MultiPair` supplies an actual third-order `Pair`. -/
def MultiPair.toPair (g : MultiPair (twoMode (d := d) A) (twoMode B)) : Pair A B where
  row := g.row.submatrix (.refl K) (.refl H) (piFinTwoEquiv fun i => Fin (d i)).symm
  x := (g.col 0).submatrix ((Equiv.refl K).prodCongr (otherIndex d 0 1 (by decide)).symm)
    ((Equiv.refl H).prodCongr (otherIndex d 0 1 (by decide)).symm) (.refl _)
  y := (g.col 1).submatrix ((Equiv.refl K).prodCongr (otherIndex d 1 0 (by decide)).symm)
    ((Equiv.refl H).prodCongr (otherIndex d 1 0 (by decide)).symm) (.refl _)

/-- `Pair A B` is nonempty if and only if `MultiPair (twoMode A) (twoMode B)` is: nonemptiness
is independent of representing the matched indices as a pair or as a tuple indexed by `Fin 2`.
Neither direction assumes existence of a matrix GSVD. -/
theorem nonempty_pair_iff_multiPair : Nonempty (Pair A B) ↔
    Nonempty (MultiPair (twoMode (d := d) A) (twoMode B)) :=
  ⟨Nonempty.map Pair.toMultiPair, Nonempty.map MultiPair.toPair⟩

/-- Over two matched modes,
$F_0(a_0,p_0)F_1(a_1,p_1)=(F_0\otimes F_1)((a_0,a_1),(p_0,p_1))$: entry $(a,p)$ of the product
is the Kronecker entry with mode zero the outer index. -/
theorem modeProduct_two (F : (i : Fin 2) → Matrix (Fin (d i)) (Fin (d i)) ℝ) :
    modeProduct F = ((F 0) ⊗ₖ (F 1)).submatrix (piFinTwoEquiv fun i => Fin (d i))
      (piFinTwoEquiv fun i => Fin (d i)) := by
  ext a p
  exact Fin.prod_univ_two (fun i => F i (a i) (p i))

/-- The tuple analysis map $G$ is the pair analysis map with both indices relabeled:
$G(a,p)=(V_x^{-T}\otimes V_y^{-T})((a_0,a_1),(p_0,p_1))$ for the right factors $V_x,V_y$ of
`g.x` and `g.y`, products of inverse-transpose entries, not of the primal entries. -/
theorem Pair.toMultiPair_analysis (g : Pair A B) :
    g.toMultiPair.analysis = (analysisMap g.x.right g.y.right).submatrix
      (piFinTwoEquiv fun i => Fin (d i)) (piFinTwoEquiv fun i => Fin (d i)) := by
  unfold MultiPair.analysis
  rw [modeProduct_two]
  rfl

private theorem contract_relabel {L J J' : Type*} [Fintype L] [Fintype J] [Fintype J']
    (e : J' ≃ J) (U D : Matrix L J ℝ) (T : Matrix J J ℝ) :
    contract (U.submatrix id e) (D.submatrix id e) (T.submatrix e e) =
      (contract U D T).submatrix e e := by
  change Uᵀ.submatrix e (Equiv.refl L) * D.submatrix (Equiv.refl L) e * T.submatrix e e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, contract]

/-- Both cores computed by the general tensor construction agree entry by entry with the
third-order cores: `Rᵢ(tuple a, tuple p) = Rᵢ((a₀,a₁),(p₀,p₁))` for each input. -/
theorem Pair.toMultiPair_cores (g : Pair A B) :
    let e := piFinTwoEquiv fun i => Fin (d i)
    let m := g.toMultiPair
    contract m.row.left₁ (twoMode A) m.analysis = g.core₁.submatrix e e ∧
    contract m.row.left₂ (twoMode B) m.analysis = g.core₂.submatrix e e := by
  dsimp only
  rw [g.toMultiPair_analysis]
  let e := piFinTwoEquiv fun i => Fin (d i)
  let T := analysisMap g.x.right g.y.right
  exact ⟨contract_relabel e g.row.left₁ (rowMode A) T,
    contract_relabel e g.row.left₂ (rowMode B) T⟩

end TwoMatchedModes

end

end TensorGSVD
