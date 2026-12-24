/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.Leslie
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reproduction numbers of partial-migration Leslie models with diagonal last-stage survival

Mohapatra, Ohms, Lytle and De Leenheer model a population with two life histories, migrants and
residents, each described by a stage-structured projection matrix of Leslie type: fecundities in
the first row, transitions between consecutive stages on the subdiagonal, and the survival of the
last stage in the last diagonal entry. Its basic reproduction number is `R₀ = ρ(F (I - T)⁻¹)`,
for the fecundity part `F` and the transition part `T` of the matrix (the next-generation
reproduction number of `MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0`, with
`V = I - T`). The two life histories are coupled either through a single pool of eggs, a
fraction `φ` of which become migrants, or through two pools, migrants putting a fraction `φ_s`
of their eggs into the migrant pool and residents a fraction `φ_r` into the resident pool.

## Main definitions

* `projectionMatrix f t`: the `n`-stage projection matrix `A_n`, and
  `reproductionNumber f t`: its `R₀ = ρ(F (I - T)⁻¹)`.
* `singlePoolMatrix`, `singlePoolReproductionNumber`: the coupled model with one egg pool and its
  reproduction number `R^{c1}_0(φ)`.
* `twoPoolMatrix`, `twoPoolReproductionNumber`: the coupled model with two egg pools and its
  reproduction number `R^{c2}_0(φ_s, φ_r)`.
* `stageMap`, `singlePoolMap`, `twoPoolMap`: the density-dependent versions `x ↦ A(x) x` of the
  three models, and `SurvivalAssumptions`: hypotheses (A1)–(A2) on the density-dependent
  transitions.

## Main results

In the first four results the fecundities and transition entries of each life history are
nonnegative and its last-stage entry satisfies `t_n < 1`, so that `I - T` is invertible.

* `reproductionNumber_eq_sum`: `R₀ = ∑ⱼ fⱼ t₁ ⋯ t_{j-1} cⱼ` with `cⱼ = 1` for `j < n` and
  `c_n = 1 / (1 - t_n)`.
* `singlePoolReproductionNumber_eq`: `R^{c1}_0(φ) = φ R^s_0 + (1 - φ) R^r_0` for `φ ∈ [0, 1]`,
  when the egg stages produce no eggs (`f^s_1 = f^r_1 = 0`).
* `twoPoolReproductionNumber_eq`: for `φ_s, φ_r ∈ [0, 1]`, `R^{c2}_0(φ_s, φ_r)` is the spectral
  radius of `[[φ_s R^s_0, (1 - φ_r) R^r_0], [(1 - φ_s) R^s_0, φ_r R^r_0]]`, and its closed form.
* `twoPoolReproductionNumber_extrema`: Proposition 2.1 of Mohapatra, Ohms, Lytle and De Leenheer:
  on `[0, 1]²`, `R^{c2}_0 ≡ R^s_0` when `R^s_0 = R^r_0`; otherwise it has no interior extremum, its
  maximum is the larger of `R^s_0`, `R^r_0`, attained on the edge `φ_s = 1` or `φ_r = 1`, and it
  never exceeds `max(R^s_0, R^r_0)`.
* `survivalAssumptions_bevertonHolt`: Beverton–Holt transitions `bᵢ / (1 + cᵢ x)` with
  `0 < bᵢ ≤ 1` and `cᵢ > 0` satisfy (A1)–(A2).

The global dynamics of the density-dependent models (Theorems 3.6–3.8 of Mohapatra, Ohms, Lytle and
De Leenheer) are stated in `WantedExt.Biology.Ecology.PartialMigrationEggPoolsWanted`, with the
condition `t_n(0) < 1` on the last stage of each life history added.

## Implementation notes

Stages are `Fin n`, the authors' stage `i + 1` being index `i`; stage `0` is the egg stage. The
isolated matrix allows any `n` (for `n = 0` it is empty, for `n = 1` it is `(f 0 + t 0)`) and a
fecundity `f 0` of the egg stage, which the authors' matrices do not have. The single-pool model
acts on `Fin (k + 1) ⊕ Fin l`: the `k + 1` migrant stages, whose stage `0` is the common egg pool,
and the resident stages after the egg stage; its egg pool produces no eggs, and a one-stage life
history (`k = 0` or `l = 0`) contributes no last-stage diagonal entry. The two-pool model acts on
`Fin (k + 1) ⊕ Fin (l + 1)`. As in `R0`, the inverse of a singular matrix is read as the zero
matrix.

Mohapatra, Ohms, Lytle and De Leenheer also read `R^{c1}_0` as the expected number of eggs produced
by one egg over its lifetime (§2.1, p. 4); that reading is not formalized here.

## References

* [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
  migration* (§§2–3)][mohapatra2015partialmigration]
-/

public noncomputable section

open Matrix Set Filter Topology MathlibExt.Biology.Ecology.Leslie
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open scoped ENNReal NNReal

namespace Domains.Biology.Ecology.PartialMigrationEggPools

variable {n k l : ℕ}

/-- **Leslie-type projection matrix with diagonal last-stage survival.** For fecundities
$f_1, \dots, f_n$ and transition entries $t_1, \dots, t_n$ of stages $1, \dots, n$, the $n \times n$
matrix $A_n = L + t_n E_{nn}$, where $L$ has first row $(f_1, \dots, f_n)$, subdiagonal entries
$L_{i+1,i} = t_i$ for $1 \le i < n$ and all other entries $0$, and $E_{nn}$ is the matrix whose only
nonzero entry is a $1$ in position $(n, n)$. Here $t_i$ stands for the passage from stage $i$ to
stage $i + 1$, and $t_n$ for survival in the last stage. For $n = 1$, $t_1$ is added to the single
entry $f_1$: $A_1 = (f_1 + t_1)$. For $n = 0$ there are no stages and no last-stage entry, and $A_0$
is the empty matrix.

Source: introduced here, for the matrix $A_n$ of model (1) of [A. Mohapatra, H. A. Ohms, D. A. Lytle
and P. De Leenheer, *Population models with partial migration* (§2, model (1),
p. 2)][mohapatra2015partialmigration], where the authors define it with first row
$(0, f_2, \dots, f_n)$, $0 \le t_i \le 1$ and the last stage's survival $t_n$ on the diagonal. -/
def projectionMatrix (f t : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  leslieMatrix f t + Matrix.of fun i j => if i.val + 1 = n ∧ j = i then t i else 0

-- Unfolds `projectionMatrix` into main's `leslieMatrix` plus the last-stage entry.
theorem projectionMatrix_def (f t : Fin n → ℝ) :
    projectionMatrix f t =
      leslieMatrix f t + Matrix.of fun i j => if i.val + 1 = n ∧ j = i then t i else 0 := by
  rw [projectionMatrix]

-- The entries of `projectionMatrix`.
theorem projectionMatrix_apply (f t : Fin n → ℝ) (i j : Fin n) :
    projectionMatrix f t i j =
      (if i.val = 0 then f j else if i.val = j.val + 1 then t j else 0) +
        if i.val + 1 = n ∧ j = i then t i else 0 := by
  rw [projectionMatrix_def, Matrix.add_apply, leslieMatrix_apply, Matrix.of_apply]

/-- **Basic reproduction number of a Leslie-type population.** For fecundities $f_1, \dots, f_n$ and
transition entries $t_1, \dots, t_n$, let $A_n$ be the $n \times n$ matrix with first row
$(f_1, \dots, f_n)$, subdiagonal entries $t_1, \dots, t_{n-1}$ (entry $(i + 1, i)$ is $t_i$), $t_n$
added to its entry $(n, n)$, and all other entries $0$. Its basic reproduction number is
$R_0 = \rho(F (I - T)^{-1})$, where $F$ and $T$ are the matrices obtained from $A_n$ by setting
every $t_i$, respectively every $f_i$, to $0$, $I$ is the identity matrix, the inverse of a singular
matrix is read as the zero matrix, and $\rho$ is the spectral radius, the largest modulus of a
complex eigenvalue. For $n = 1$, $A_1 = (f_1 + t_1)$, $F = (f_1)$ and $T = (t_1)$. For $n = 0$ there
are no stages: the matrices are empty, with no eigenvalue, and $R_0 = 0$ (the spectral radius of an
empty matrix is $0$).

Source: introduced here, for the basic reproduction number $R_0$ of [A. Mohapatra, H. A. Ohms, D. A.
Lytle and P. De Leenheer, *Population models with partial migration* (§2,
p. 3)][mohapatra2015partialmigration], where the authors define it for the matrix of model (1), with
first row $(0, f_2, \dots, f_n)$ and $0 \le t_i \le 1$. -/
def reproductionNumber (f t : Fin n → ℝ) : ℝ :=
  R0 (projectionMatrix f 0) (1 - projectionMatrix 0 t)

-- Unfolds `reproductionNumber` into main's next-generation reproduction number `R0`.
theorem reproductionNumber_def (f t : Fin n → ℝ) :
    reproductionNumber f t = R0 (projectionMatrix f 0) (1 - projectionMatrix 0 t) := by
  rw [reproductionNumber]

-- For `t_n ≠ 1`, the expected occupancy `u = (I - T)⁻¹ e₁` of the stages of an isolated life
-- history: `u_j = t₁ ⋯ t_{j-1}`, divided by `1 - t_n` for the last stage.
private def occ (t : Fin (k + 1) → ℝ) (j : Fin (k + 1)) : ℝ :=
  survivorship t j * if j = Fin.last k then (1 - t j)⁻¹ else 1

private theorem projectionMatrix_zero_left_apply (t : Fin n → ℝ) (i j : Fin n) :
    projectionMatrix 0 t i j =
      (if i.val ≠ 0 ∧ i.val = j.val + 1 then t j else 0) +
        if i.val + 1 = n ∧ j = i then t i else 0 := by
  rw [projectionMatrix, Matrix.add_apply, leslieMatrix_apply, Matrix.of_apply]
  congr 1
  by_cases h0 : i.val = 0 <;> simp [h0]

private theorem projectionMatrix_zero_right (f : Fin n → ℝ) :
    projectionMatrix f 0 = vecMulVec (fun i => if i.val = 0 then 1 else 0) f := by
  ext i j
  rw [projectionMatrix, Matrix.add_apply, leslieMatrix_apply, Matrix.of_apply, vecMulVec_apply]
  by_cases h0 : i.val = 0 <;> simp [h0]

private theorem projectionMatrix_zero_zero : projectionMatrix (0 : Fin n → ℝ) 0 = 0 := by
  rw [projectionMatrix_zero_right]
  ext i j
  simp [vecMulVec_apply]

private theorem one_sub_projectionMatrix_isLowerTriangular (t : Fin n → ℝ) :
    (1 - projectionMatrix 0 t).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  rw [Matrix.sub_apply, projectionMatrix_zero_left_apply, one_apply_ne (ne_of_lt hij')]
  have h1 : ¬ (i.val ≠ 0 ∧ i.val = j.val + 1) := by
    rw [Fin.lt_def] at hij'
    omega
  have h2 : ¬ (i.val + 1 = n ∧ j = i) := fun h => (ne_of_lt hij') h.2.symm
  rw [ite_eq_right h1, ite_eq_right h2]
  ring

private theorem one_sub_projectionMatrix_diag (t : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    (1 - projectionMatrix 0 t) i i = 1 - if i = Fin.last k then t i else 0 := by
  rw [Matrix.sub_apply, one_apply_eq, projectionMatrix_zero_left_apply]
  have h1 : ¬ (i.val ≠ 0 ∧ i.val = i.val + 1) := by omega
  rw [ite_eq_right h1, zero_add]
  congr 1
  by_cases hi : i = Fin.last k
  · subst hi
    simp
  · have : ¬ (i.val = k) := fun h => hi (Fin.ext (by simp; omega))
    simp [this, hi]

private theorem one_sub_projectionMatrix_diag_ne_zero {t : Fin (k + 1) → ℝ}
    (ht : t (Fin.last k) ≠ 1) (i : Fin (k + 1)) : (1 - projectionMatrix 0 t) i i ≠ 0 := by
  rw [one_sub_projectionMatrix_diag]
  by_cases hi : i = Fin.last k
  · subst hi
    rw [ite_eq_left rfl]
    exact sub_ne_zero.2 (Ne.symm ht)
  · rw [ite_eq_right hi]
    norm_num

private theorem isUnit_one_sub_projectionMatrix (t : Fin (k + 1) → ℝ)
    (ht : t (Fin.last k) ≠ 1) : IsUnit (1 - projectionMatrix 0 t) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    (one_sub_projectionMatrix_isLowerTriangular t).det_ne_zero_iff]
  exact one_sub_projectionMatrix_diag_ne_zero ht

private theorem projectionMatrix_zero_left_eq_zero_of_lt (t : Fin n → ℝ) {i j : Fin n}
    (hij : i < j) : projectionMatrix 0 t i j = 0 := by
  have h := one_sub_projectionMatrix_isLowerTriangular t hij
  rwa [Matrix.sub_apply, one_apply_ne (ne_of_lt hij), zero_sub, neg_eq_zero] at h

private theorem occ_zero_of_ne_last (t : Fin (k + 1) → ℝ) (hk : (0 : Fin (k + 1)) ≠ Fin.last k) :
    occ t 0 = 1 := by
  simp [occ, hk]

private theorem projectionMatrix_zero_left_mulVec_apply (t v : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) :
    (projectionMatrix 0 t *ᵥ v) i =
      (leslieMatrix 0 t *ᵥ v) i + if i = Fin.last k then t i * v i else 0 := by
  rw [projectionMatrix, add_mulVec, Pi.add_apply]
  congr 1
  simp only [mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : i = Fin.last k
  · subst hi
    simp
  · have : ¬ (i.val = k) := fun h => hi (Fin.ext (by simp; omega))
    simp [this, hi]

private theorem one_sub_projectionMatrix_mulVec_occ (t : Fin (k + 1) → ℝ)
    (ht : t (Fin.last k) ≠ 1) :
    (1 - projectionMatrix 0 t) *ᵥ occ t = Pi.single 0 1 := by
  have h1t : 1 - t (Fin.last k) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  ext i
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, projectionMatrix_zero_left_mulVec_apply]
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0
    rw [leslieMatrix_mulVec_of_val_eq_zero _ _ _ rfl]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Pi.single_eq_same]
    by_cases hk : (0 : Fin (k + 1)) = Fin.last k
    · rw [ite_eq_left hk]
      have hs : survivorship t 0 = 1 := survivorship_of_val_eq_zero t rfl
      have : occ t 0 = (1 - t 0)⁻¹ := by
        rw [occ, ite_eq_left hk, hs, one_mul]
      rw [this]
      have h1t' : 1 - t 0 ≠ 0 := by rwa [hk]
      field_simp
    · rw [ite_eq_right hk, occ_zero_of_ne_last t hk]
      ring
  · set j : Fin (k + 1) := ⟨i.val - 1, by omega⟩ with hj
    have hij : i.val = j.val + 1 := by simp [hj]; omega
    have hjl : j ≠ Fin.last k := by
      intro h
      have := congrArg Fin.val h
      simp [hj] at this
      omega
    have hi0 : i ≠ 0 := fun h => by subst h; simp at hpos
    rw [leslieMatrix_mulVec_of_val_eq_succ _ _ _ hij, Pi.single_eq_of_ne hi0]
    have hsurv := survivorship_of_val_eq_succ t hij
    by_cases hil : i = Fin.last k
    · rw [ite_eq_left hil]
      have h1t' : 1 - t i ≠ 0 := by rwa [hil]
      rw [occ, occ, ite_eq_left hil, ite_eq_right hjl, mul_one, hsurv]
      field_simp
      ring
    · rw [ite_eq_right hil]
      rw [occ, occ, ite_eq_right hil, ite_eq_right hjl, mul_one, mul_one, hsurv]
      ring

/-! ### Next-generation matrices of low rank -/

-- `R₀` of a fecundity part `F = U W` that only puts newborns in a few stages, the columns of `U`:
-- `ρ(U W V⁻¹) = ρ(W V⁻¹ U)`.
private theorem R0_mul {ι p : Type*} [Fintype ι] [DecidableEq ι] [Fintype p]
    (U : Matrix ι p ℝ) (W : Matrix p ι ℝ) (V : Matrix ι ι ℝ) :
    R0 (U * W) V = (spectralRadius ℂ ((W * V⁻¹ * U).map (algebraMap ℝ ℂ))).toReal := by
  rw [R0, Matrix.mul_assoc, Matrix.map_mul, Matrix.spectralRadius_mul_comm, ← Matrix.map_mul]

-- `R₀` of a fecundity part `F = e wᵀ` of rank one: `|w ⬝ (V⁻¹ e)|`.
private theorem R0_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (e w : ι → ℝ)
    (V : Matrix ι ι ℝ) : R0 (vecMulVec e w) V = |w ⬝ᵥ (V⁻¹ *ᵥ e)| := by
  rw [R0, vecMulVec_mul]
  have hmap : (vecMulVec e (w ᵥ* V⁻¹)).map (algebraMap ℝ ℂ) =
      vecMulVec (fun i => (e i : ℂ)) (fun i => ((w ᵥ* V⁻¹) i : ℂ)) := by
    ext i j
    simp [vecMulVec_apply]
  have hdot : (fun i => ((w ᵥ* V⁻¹) i : ℂ)) ⬝ᵥ (fun i => (e i : ℂ)) =
      ((w ᵥ* V⁻¹ ⬝ᵥ e : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hmap, Matrix.spectralRadius_vecMulVec, hdot, ENNReal.coe_toReal, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs, ← dotProduct_mulVec]

private theorem occ_nonneg {t : Fin (k + 1) → ℝ} (ht : 0 ≤ t) (hlast : t (Fin.last k) < 1)
    (j : Fin (k + 1)) : 0 ≤ occ t j := by
  refine mul_nonneg (Finset.prod_nonneg fun i _ => ht i) ?_
  split_ifs with h
  · subst h
    exact inv_nonneg.2 (by linarith)
  · exact zero_le_one

private theorem inv_one_sub_projectionMatrix_mulVec (t : Fin (k + 1) → ℝ)
    (ht : t (Fin.last k) ≠ 1) : (1 - projectionMatrix 0 t)⁻¹ *ᵥ Pi.single 0 1 = occ t := by
  have := (isUnit_one_sub_projectionMatrix t ht).invertible
  exact inv_mulVec_eq_vec (one_sub_projectionMatrix_mulVec_occ t ht).symm

private theorem reproductionNumber_eq_abs (f t : Fin (k + 1) → ℝ) (ht : t (Fin.last k) ≠ 1) :
    reproductionNumber f t = |f ⬝ᵥ occ t| := by
  have he : (fun i : Fin (k + 1) => if i.val = 0 then (1 : ℝ) else 0) = Pi.single 0 1 := by
    ext i
    simp [Pi.single_apply, Fin.val_eq_zero_iff]
  rw [reproductionNumber, projectionMatrix_zero_right, R0_vecMulVec, he,
    inv_one_sub_projectionMatrix_mulVec t ht]

private theorem reproductionNumber_eq_dotProduct {f t : Fin (k + 1) → ℝ} (hf : 0 ≤ f)
    (ht : 0 ≤ t) (hlast : t (Fin.last k) < 1) : reproductionNumber f t = f ⬝ᵥ occ t := by
  rw [reproductionNumber_eq_abs f t hlast.ne, abs_of_nonneg]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (occ_nonneg ht hlast j)

/-- **Explicit basic reproduction number of a Leslie-type population.** Let $A_n$ be the
$n \times n$ matrix with first row $(f_1, \dots, f_n)$, subdiagonal entries $t_1, \dots, t_{n-1}$
(entry $(i + 1, i)$ is $t_i$), $t_n$ added to its entry $(n, n)$, and all other entries $0$, where
the fecundities $f_j$ and the transition entries $t_i$ are nonnegative and $t_n < 1$ (so that
$I - T$ below is invertible). Its basic reproduction number $R_0 = \rho(F (I - T)^{-1})$, with $F$
and $T$ obtained from $A_n$ by setting every $t_i$, respectively every $f_j$, to $0$ and $\rho$ the
spectral radius, is

$$R_0 = \sum_{j=1}^{n} f_j \, t_1 t_2 \cdots t_{j-1} \, c_j,$$

where $c_j = 1$ for $j < n$, $c_n = 1 / (1 - t_n)$, and the empty product $t_1 \cdots t_0$ is $1$.

Source: [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
migration* (§2, Eq. (2), p. 3)][mohapatra2015partialmigration], where the authors state it for
$f_1 = 0$ and $0 \le t_i \le 1$; the bound $t_n < 1$ is added here. -/
theorem reproductionNumber_eq_sum {f t : Fin (k + 1) → ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t)
    (hlast : t (Fin.last k) < 1) :
    reproductionNumber f t =
      ∑ j, f j * survivorship t j * if j = Fin.last k then (1 - t j)⁻¹ else 1 := by
  rw [reproductionNumber_eq_dotProduct hf ht hlast]
  simp only [dotProduct, occ, mul_assoc]

/-! ### Two egg pools -/

/-- **Projection matrix of a partially migrating population with two egg pools.** A migrant life
history has $n$ stages, with fecundities $f^s_1, \dots, f^s_n$ and transition entries
$t^s_1, \dots, t^s_n$, its first stage being the pool of eggs that become migrants; a resident life
history has $m$ stages, with fecundities $f^r_j$ and transition entries $t^r_j$, its first stage
being the pool of eggs that become residents. Migrants put a fraction $\phi_s$ of their eggs into
the migrant pool and $1 - \phi_s$ into the resident pool; residents put a fraction $\phi_r$ into the
resident pool and $1 - \phi_r$ into the migrant pool. The $(n + m) \times (n + m)$ matrix $A_2$, on
the migrant stages followed by the resident stages, has migrant-pool row
$(\phi_s f^s_1, \dots, \phi_s f^s_n, (1 - \phi_r) f^r_1, \dots, (1 - \phi_r) f^r_m)$ and
resident-pool row
$((1 - \phi_s) f^s_1, \dots, (1 - \phi_s) f^s_n, \phi_r f^r_1, \dots, \phi_r f^r_m)$; to these are
added, within each life history, its transition entry $t_i$ in position $(i + 1, i)$ for every stage
$i$ but the last and its last-stage entry $t_n$ in position $(n, n)$ (for $n = 1$ the migrant-pool
diagonal entry is then $\phi_s f^s_1 + t^s_1$, and likewise $\phi_r f^r_1 + t^r_1$ for $m = 1$); all
other entries are $0$.

Source: introduced here, for the matrix $A_2$ of model (6) of [A. Mohapatra, H. A. Ohms, D. A. Lytle
and P. De Leenheer, *Population models with partial migration* (§2.2, model (6),
p. 5)][mohapatra2015partialmigration], where the authors define it for $0 < \phi_s < 1$, from
isolated matrices with first rows $(0, f_2, \dots, f_n)$. -/
def twoPoolMatrix (φs φr : ℝ) (fs ts : Fin (k + 1) → ℝ) (fr tr : Fin (l + 1) → ℝ) :
    Matrix (Fin (k + 1) ⊕ Fin (l + 1)) (Fin (k + 1) ⊕ Fin (l + 1)) ℝ :=
  fromBlocks
    (Matrix.of fun i j => (if i.val = 0 then φs * fs j else 0) + projectionMatrix 0 ts i j)
    (Matrix.of fun i j => if i.val = 0 then (1 - φr) * fr j else 0)
    (Matrix.of fun i j => if i.val = 0 then (1 - φs) * fs j else 0)
    (Matrix.of fun i j => (if i.val = 0 then φr * fr j else 0) + projectionMatrix 0 tr i j)

-- Unfolds `twoPoolMatrix` into its four blocks.
theorem twoPoolMatrix_def (φs φr : ℝ) (fs ts : Fin (k + 1) → ℝ) (fr tr : Fin (l + 1) → ℝ) :
    twoPoolMatrix φs φr fs ts fr tr = fromBlocks
      (Matrix.of fun i j => (if i.val = 0 then φs * fs j else 0) + projectionMatrix 0 ts i j)
      (Matrix.of fun i j => if i.val = 0 then (1 - φr) * fr j else 0)
      (Matrix.of fun i j => if i.val = 0 then (1 - φs) * fs j else 0)
      (Matrix.of fun i j => (if i.val = 0 then φr * fr j else 0) + projectionMatrix 0 tr i j) := by
  rw [twoPoolMatrix]

/-- **Reproduction number of a partially migrating population with two egg pools.** Let a migrant
life history have $n$ stages, with fecundities $f^s_i$ and transition entries $t^s_i$, and a
resident one $m$ stages, with $f^r_j$ and $t^r_j$, the first stage of each being its pool of eggs;
migrants put a fraction $\phi_s$ of their eggs into the migrant pool and $1 - \phi_s$ into the
resident pool, residents $\phi_r$ into the resident pool and $1 - \phi_r$ into the migrant pool. Let
$A_2$ be the $(n + m) \times (n + m)$ matrix whose two pool rows hold these shares of the
fecundities and to which are added, within each life history, $t_i$ in position $(i + 1, i)$ for
every stage $i$ but the last and the last-stage entry $t_n$ in position $(n, n)$; for $n = 1$ the
last stage is the migrant pool, whose diagonal entry is then $\phi_s f^s_1 + t^s_1$, and likewise
$\phi_r f^r_1 + t^r_1$ for $m = 1$. Then $R^{c2}_0(\phi_s, \phi_r) = \rho(F_2 (I - T_2)^{-1})$,
where $F_2$ and $T_2$ are obtained from $A_2$ by setting every $t^s_i$ and $t^r_j$, respectively
every $f^s_i$ and $f^r_j$, to $0$, the inverse of a singular matrix is read as the zero matrix, and
$\rho$ is the spectral radius, the largest modulus of a complex eigenvalue.

Source: introduced here, for $R^{c2}_0$ of [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De
Leenheer, *Population models with partial migration* (§2.2, p. 5)][mohapatra2015partialmigration],
where the authors define it for model (6), with $0 < \phi_s < 1$. -/
def twoPoolReproductionNumber (φs φr : ℝ) (fs ts : Fin (k + 1) → ℝ) (fr tr : Fin (l + 1) → ℝ) :
    ℝ :=
  R0 (twoPoolMatrix φs φr fs 0 fr 0) (1 - twoPoolMatrix φs φr 0 ts 0 tr)

-- Unfolds `twoPoolReproductionNumber` into main's `R0`.
theorem twoPoolReproductionNumber_def (φs φr : ℝ) (fs ts : Fin (k + 1) → ℝ)
    (fr tr : Fin (l + 1) → ℝ) :
    twoPoolReproductionNumber φs φr fs ts fr tr =
      R0 (twoPoolMatrix φs φr fs 0 fr 0) (1 - twoPoolMatrix φs φr 0 ts 0 tr) := by
  rw [twoPoolReproductionNumber]

-- The newborn stages of the two-pool model, as the columns of an `(n + m) × 2` matrix.
private def twoPoolNewborn : Matrix (Fin (k + 1) ⊕ Fin (l + 1)) (Fin 2) ℝ :=
  Matrix.of fun i a => if a = 0 then (if i = Sum.inl 0 then 1 else 0)
    else if i = Sum.inr 0 then 1 else 0

-- The fecundity rows of the two-pool model, into the migrant and the resident egg pool.
private def twoPoolFecundity (φs φr : ℝ) (fs : Fin (k + 1) → ℝ) (fr : Fin (l + 1) → ℝ) :
    Matrix (Fin 2) (Fin (k + 1) ⊕ Fin (l + 1)) ℝ :=
  Matrix.of fun a => if a = 0 then Sum.elim (φs • fs) ((1 - φr) • fr)
    else Sum.elim ((1 - φs) • fs) (φr • fr)

private theorem twoPoolFecundity_zero (φs φr : ℝ) (fs : Fin (k + 1) → ℝ)
    (fr : Fin (l + 1) → ℝ) :
    twoPoolFecundity φs φr fs fr 0 = Sum.elim (φs • fs) ((1 - φr) • fr) := rfl

private theorem twoPoolFecundity_one (φs φr : ℝ) (fs : Fin (k + 1) → ℝ)
    (fr : Fin (l + 1) → ℝ) :
    twoPoolFecundity φs φr fs fr 1 = Sum.elim ((1 - φs) • fs) (φr • fr) := rfl

private theorem twoPoolMatrix_fecundity (φs φr : ℝ) (fs : Fin (k + 1) → ℝ)
    (fr : Fin (l + 1) → ℝ) :
    twoPoolMatrix φs φr fs 0 fr 0 = twoPoolNewborn * twoPoolFecundity φs φr fs fr := by
  ext (i | i) (j | j) <;>
    simp [twoPoolMatrix, twoPoolNewborn, twoPoolFecundity, projectionMatrix_zero_zero,
      Matrix.mul_apply, Fin.sum_univ_two]

private theorem one_sub_twoPoolMatrix_transition (φs φr : ℝ) (ts : Fin (k + 1) → ℝ)
    (tr : Fin (l + 1) → ℝ) :
    1 - twoPoolMatrix φs φr 0 ts 0 tr =
      fromBlocks (1 - projectionMatrix 0 ts) 0 0 (1 - projectionMatrix 0 tr) := by
  rw [← fromBlocks_one]
  ext (i | i) (j | j) <;> simp [twoPoolMatrix, Matrix.one_apply]

private theorem isUnit_one_sub_twoPoolMatrix (φs φr : ℝ) {ts : Fin (k + 1) → ℝ}
    {tr : Fin (l + 1) → ℝ} (hs : ts (Fin.last k) ≠ 1) (hr : tr (Fin.last l) ≠ 1) :
    IsUnit (1 - twoPoolMatrix φs φr 0 ts 0 tr) := by
  rw [one_sub_twoPoolMatrix_transition, isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁,
    IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det]
  exact ⟨isUnit_one_sub_projectionMatrix ts hs, isUnit_one_sub_projectionMatrix tr hr⟩

private theorem inv_one_sub_twoPoolMatrix_mulVec_inl (φs φr : ℝ) {ts : Fin (k + 1) → ℝ}
    {tr : Fin (l + 1) → ℝ} (hs : ts (Fin.last k) ≠ 1) (hr : tr (Fin.last l) ≠ 1) :
    (1 - twoPoolMatrix φs φr 0 ts 0 tr)⁻¹ *ᵥ Pi.single (Sum.inl 0) 1 =
      Sum.elim (occ ts) (0 : Fin (l + 1) → ℝ) := by
  have := (isUnit_one_sub_twoPoolMatrix φs φr hs hr).invertible
  refine inv_mulVec_eq_vec (Eq.symm ?_)
  rw [one_sub_twoPoolMatrix_transition, fromBlocks_mulVec]
  ext (i | i)
  · simp [one_sub_projectionMatrix_mulVec_occ ts hs, Pi.single_apply]
  · simp

private theorem inv_one_sub_twoPoolMatrix_mulVec_inr (φs φr : ℝ) {ts : Fin (k + 1) → ℝ}
    {tr : Fin (l + 1) → ℝ} (hs : ts (Fin.last k) ≠ 1) (hr : tr (Fin.last l) ≠ 1) :
    (1 - twoPoolMatrix φs φr 0 ts 0 tr)⁻¹ *ᵥ Pi.single (Sum.inr 0) 1 =
      Sum.elim (0 : Fin (k + 1) → ℝ) (occ tr) := by
  have := (isUnit_one_sub_twoPoolMatrix φs φr hs hr).invertible
  refine inv_mulVec_eq_vec (Eq.symm ?_)
  rw [one_sub_twoPoolMatrix_transition, fromBlocks_mulVec]
  ext (i | i)
  · simp
  · simp [one_sub_projectionMatrix_mulVec_occ tr hr, Pi.single_apply]

private theorem twoPool_egg_matrix (φs φr : ℝ) {fs ts : Fin (k + 1) → ℝ}
    {fr tr : Fin (l + 1) → ℝ} (hs : ts (Fin.last k) ≠ 1) (hr : tr (Fin.last l) ≠ 1) :
    (twoPoolFecundity φs φr fs fr * (1 - twoPoolMatrix φs φr 0 ts 0 tr)⁻¹ * twoPoolNewborn :
      Matrix (Fin 2) (Fin 2) ℝ) = !![φs * (fs ⬝ᵥ occ ts), (1 - φr) * (fr ⬝ᵥ occ tr);
        (1 - φs) * (fs ⬝ᵥ occ ts), φr * (fr ⬝ᵥ occ tr)] := by
  have key : ∀ a b, (twoPoolFecundity φs φr fs fr * (1 - twoPoolMatrix φs φr 0 ts 0 tr)⁻¹ *
      twoPoolNewborn : Matrix (Fin 2) (Fin 2) ℝ) a b = twoPoolFecundity φs φr fs fr a ⬝ᵥ
        ((1 - twoPoolMatrix φs φr 0 ts 0 tr)⁻¹ *ᵥ fun i => twoPoolNewborn i b) := by
    intro a b
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have col0 : (fun i => (twoPoolNewborn : Matrix (Fin (k + 1) ⊕ Fin (l + 1)) (Fin 2) ℝ) i 0) =
      Pi.single (Sum.inl 0) 1 := by
    ext i
    simp [twoPoolNewborn, Pi.single_apply]
  have col1 : (fun i => (twoPoolNewborn : Matrix (Fin (k + 1) ⊕ Fin (l + 1)) (Fin 2) ℝ) i 1) =
      Pi.single (Sum.inr 0) 1 := by
    ext i
    simp [twoPoolNewborn, Pi.single_apply]
  refine Matrix.ext fun a b => ?_
  rw [key]
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [col0, inv_one_sub_twoPoolMatrix_mulVec_inl φs φr hs hr, twoPoolFecundity_zero,
      sumElim_dotProduct_sumElim]
    simp
  · rw [col1, inv_one_sub_twoPoolMatrix_mulVec_inr φs φr hs hr, twoPoolFecundity_zero,
      sumElim_dotProduct_sumElim]
    simp
  · rw [col0, inv_one_sub_twoPoolMatrix_mulVec_inl φs φr hs hr, twoPoolFecundity_one,
      sumElim_dotProduct_sumElim]
    simp
  · rw [col1, inv_one_sub_twoPoolMatrix_mulVec_inr φs φr hs hr, twoPoolFecundity_one,
      sumElim_dotProduct_sumElim]
    simp

/-! ### The larger root of a quadratic and the spectral radius of a `2 × 2` matrix -/

-- For `S² - 4P ≥ 0`, the larger root `r = (S + √(S² - 4P)) / 2` of `z² - S z + P` lies below
-- `z` iff `z` is right of the vertex and the polynomial is nonnegative at `z`.
private theorem largerRoot_le_iff {S P z : ℝ} (hD : 0 ≤ S ^ 2 - 4 * P) :
    (S + √(S ^ 2 - 4 * P)) / 2 ≤ z ↔ S ≤ 2 * z ∧ 0 ≤ z ^ 2 - S * z + P := by
  have hs := Real.sq_sqrt hD
  have hsn := Real.sqrt_nonneg (S ^ 2 - 4 * P)
  constructor
  · intro h
    have h1 : √(S ^ 2 - 4 * P) ≤ 2 * z - S := by linarith
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_le_mul h1 h1 hsn (by linarith)]
  · rintro ⟨h1, h2⟩
    have h3 : √(S ^ 2 - 4 * P) ≤ 2 * z - S :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    linarith

private theorem lt_largerRoot_iff {S P z : ℝ} (hD : 0 ≤ S ^ 2 - 4 * P) :
    z < (S + √(S ^ 2 - 4 * P)) / 2 ↔ 2 * z < S ∨ z ^ 2 - S * z + P < 0 := by
  rw [← not_le, largerRoot_le_iff hD, not_and_or, not_le, not_le]

-- The spectral radius of a real `2 × 2` matrix with nonnegative trace `τ` and nonnegative product
-- of its off-diagonal entries is its larger eigenvalue `(τ + √(τ² - 4Δ)) / 2`, `Δ` the
-- determinant.
private theorem spectralRadius_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (htr : 0 ≤ M.trace)
    (hoff : 0 ≤ M 0 1 * M 1 0) :
    (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal =
      (M.trace + √(M.trace ^ 2 - 4 * M.det)) / 2 := by
  have hD : 0 ≤ M.trace ^ 2 - 4 * M.det := by
    have : M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) := by
      rw [trace_fin_two, det_fin_two]
      ring
    rw [this]
    positivity
  set τ := M.trace with hτ
  set Δ := M.det with hΔ
  set r := (τ + √(τ ^ 2 - 4 * Δ)) / 2 with hr_def
  set r' := (τ - √(τ ^ 2 - 4 * Δ)) / 2 with hr'_def
  have hs := Real.sq_sqrt hD
  have hsn := Real.sqrt_nonneg (τ ^ 2 - 4 * Δ)
  have hr : 0 ≤ r := by rw [hr_def]; positivity
  have hr' : |r'| ≤ r := abs_le.2 ⟨by rw [hr_def, hr'_def]; linarith,
    by rw [hr_def, hr'_def]; linarith⟩
  have hsum : (r : ℂ) + r' = τ := by
    have : r + r' = τ := by rw [hr_def, hr'_def]; ring
    exact_mod_cast this
  have hprod : (r : ℂ) * r' = Δ := by
    have : r * r' = Δ := by rw [hr_def, hr'_def]; nlinarith [hs]
    exact_mod_cast this
  have hmem : ∀ z : ℂ, z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ z = r ∨ z = r' := by
    intro z
    rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
      MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot]
    have hfac : z ^ 2 - (τ : ℂ) * z + Δ = (z - r) * (z - r') := by
      rw [← hsum, ← hprod]
      ring
    rw [← hτ, ← hΔ, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hsr : spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) = (‖(r : ℂ)‖₊ : ℝ≥0∞) := by
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hz
      rcases hz with hz | rfl
      · rcases (hmem z).1 hz with rfl | rfl
        · exact le_rfl
        · refine ENNReal.coe_le_coe.2 ?_
          rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr]
          exact hr'
      · simp
    · exact le_iSup₂_of_le (f := fun k (_ : k ∈ quasispectrum ℂ (M.map (algebraMap ℝ ℂ))) =>
        (‖k‖₊ : ℝ≥0∞)) (r : ℂ) (spectrum_subset_quasispectrum ℂ _ ((hmem r).2 (Or.inl rfl)))
        le_rfl
  rw [hsr, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-- **The two-egg-pool reproduction number is the spectral radius of a $2 \times 2$ matrix.** Let a
migrant life history with $n$ stages and a resident one with $m$ stages have nonnegative fecundities
$f^s_i$, $f^r_j$ and nonnegative transition entries $t^s_i$, $t^r_j$, with last-stage entries
$t^s_n < 1$ and $t^r_m < 1$ (so that each $I - T$ below is invertible), and basic reproduction
numbers $R^s_0$ and $R^r_0$: $R_0 = \rho(F (I - T)^{-1})$ for the fecundity part $F$ and the
transition part $T$ of the Leslie-type matrix of the life history (first row the fecundities, $t_i$
in position $(i + 1, i)$, and $t_n$ added to the entry in position $(n, n)$; for $n = 1$ the matrix
is $(f_1 + t_1)$), $\rho$ being the spectral radius. Let $\phi_s, \phi_r \in [0, 1]$, and let
$R^{c2}_0(\phi_s, \phi_r) = \rho(F_2 (I - T_2)^{-1})$ be the reproduction number of the coupled
model with two egg pools, in which migrants put a fraction $\phi_s$ of their eggs into the migrant
pool and $1 - \phi_s$ into the resident pool, and residents a fraction $\phi_r$ into the resident
pool and $1 - \phi_r$ into the migrant pool. Then

$$
R^{c2}_0(\phi_s, \phi_r) = \rho\begin{pmatrix}\phi_s R^s_0 & (1 - \phi_r) R^r_0 \\
(1 - \phi_s) R^s_0 & \phi_r R^r_0\end{pmatrix} = \frac{\phi_s R^s_0 + \phi_r R^r_0 +
\sqrt{(\phi_s R^s_0 + \phi_r R^r_0)^2 - 4 R^s_0 R^r_0 (\phi_s + \phi_r - 1)}}{2}.
$$

Source: [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
migration* (§2.2, p. 5)][mohapatra2015partialmigration], where the authors state it for model (6),
with $0 < \phi_s < 1$. -/
theorem twoPoolReproductionNumber_eq {φs φr : ℝ} (hφs : φs ∈ Icc (0 : ℝ) 1)
    (hφr : φr ∈ Icc (0 : ℝ) 1) {fs ts : Fin (k + 1) → ℝ} {fr tr : Fin (l + 1) → ℝ}
    (hfs : 0 ≤ fs) (hts : 0 ≤ ts) (hslast : ts (Fin.last k) < 1) (hfr : 0 ≤ fr) (htr : 0 ≤ tr)
    (hrlast : tr (Fin.last l) < 1) :
    twoPoolReproductionNumber φs φr fs ts fr tr =
        (spectralRadius ℂ ((!![φs * reproductionNumber fs ts, (1 - φr) * reproductionNumber fr tr;
          (1 - φs) * reproductionNumber fs ts, φr * reproductionNumber fr tr]).map
            (algebraMap ℝ ℂ))).toReal ∧
      twoPoolReproductionNumber φs φr fs ts fr tr =
        (φs * reproductionNumber fs ts + φr * reproductionNumber fr tr +
          √((φs * reproductionNumber fs ts + φr * reproductionNumber fr tr) ^ 2 -
            4 * reproductionNumber fs ts * reproductionNumber fr tr * (φs + φr - 1))) / 2 := by
  have h1 : twoPoolReproductionNumber φs φr fs ts fr tr =
      (spectralRadius ℂ ((!![φs * reproductionNumber fs ts, (1 - φr) * reproductionNumber fr tr;
        (1 - φs) * reproductionNumber fs ts, φr * reproductionNumber fr tr]).map
          (algebraMap ℝ ℂ))).toReal := by
    rw [twoPoolReproductionNumber, twoPoolMatrix_fecundity, R0_mul,
      twoPool_egg_matrix φs φr hslast.ne hrlast.ne,
      ← reproductionNumber_eq_dotProduct hfs hts hslast,
      ← reproductionNumber_eq_dotProduct hfr htr hrlast]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hRs : 0 ≤ reproductionNumber fs ts := ENNReal.toReal_nonneg
  have hRr : 0 ≤ reproductionNumber fr tr := ENNReal.toReal_nonneg
  rw [spectralRadius_fin_two]
  · rw [trace_fin_two_of, det_fin_two_of]
    congr 3
    ring
  · rw [trace_fin_two_of]
    have := hφs.1
    have := hφr.1
    positivity
  · simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    have := hφs.2
    have := hφr.2
    have h1' : 0 ≤ 1 - φr := by linarith
    have h2' : 0 ≤ 1 - φs := by linarith
    positivity

/-! ### A single egg pool -/

/-- **Projection matrix of a partially migrating population with a single egg pool.** A
migrant life history has $n$ stages, with fecundities $f^s_1, \dots, f^s_n$ and transition entries
$t^s_1, \dots, t^s_n$, and a resident one $m$ stages, with $f^r_j$ and $t^r_j$; both share their
first stage, a common pool of eggs, a fraction $\phi$ of which become migrants. The matrix $A_1$
acts on $n + m - 1$ stages: the egg pool, the migrant stages $2, \dots, n$ and the resident stages
$2, \dots, m$. Its first row is $(0, f^s_2, \dots, f^s_n, f^r_2, \dots, f^r_m)$, so the egg pool
produces no eggs; its first column has $\phi t^s_1$ in the row of migrant stage $2$ and
$(1 - \phi) t^r_1$ in that of resident stage $2$; within each life history, stage $i \ge 2$ passes
to stage $i + 1$ with entry $t_i$ and the last stage keeps $t_n$ on the diagonal; all other entries
are $0$. The fecundities $f^s_1$, $f^r_1$ are not used, and for $n = 1$ (respectively $m = 1$) there
are no migrant (resident) stages besides the egg pool and that life history contributes no
last-stage entry ($t^s_1$, respectively $t^r_1$, is not used).

Source: introduced here, for the matrix $A_1$ of model (4) of [A. Mohapatra, H. A. Ohms, D. A. Lytle
and P. De Leenheer, *Population models with partial migration* (§2.1, model (4),
p. 4)][mohapatra2015partialmigration], where the authors define it for $0 < \phi < 1$. -/
def singlePoolMatrix (φ : ℝ) (fs ts : Fin (k + 1) → ℝ) (fr tr : Fin (l + 1) → ℝ) :
    Matrix (Fin (k + 1) ⊕ Fin l) (Fin (k + 1) ⊕ Fin l) ℝ :=
  fromBlocks
    (Matrix.of fun i j => if i = 0 then (if j = 0 then 0 else fs j)
      else (if j = 0 then φ else 1) * projectionMatrix 0 ts i j)
    (Matrix.of fun i j => if i = 0 then fr j.succ else 0)
    (Matrix.of fun i j => if j = 0 then (1 - φ) * projectionMatrix 0 tr i.succ 0 else 0)
    (Matrix.of fun i j => projectionMatrix 0 tr i.succ j.succ)

-- Unfolds `singlePoolMatrix` into its four blocks.
theorem singlePoolMatrix_def (φ : ℝ) (fs ts : Fin (k + 1) → ℝ) (fr tr : Fin (l + 1) → ℝ) :
    singlePoolMatrix φ fs ts fr tr = fromBlocks
      (Matrix.of fun i j => if i = 0 then (if j = 0 then 0 else fs j)
        else (if j = 0 then φ else 1) * projectionMatrix 0 ts i j)
      (Matrix.of fun i j => if i = 0 then fr j.succ else 0)
      (Matrix.of fun i j => if j = 0 then (1 - φ) * projectionMatrix 0 tr i.succ 0 else 0)
      (Matrix.of fun i j => projectionMatrix 0 tr i.succ j.succ) := by
  rw [singlePoolMatrix]

/-- **Reproduction number of a partially migrating population with a single egg pool.** Let a
migrant life history with $n$ stages (fecundities $f^s_i$, transition entries $t^s_i$) and a
resident one with $m$ stages ($f^r_j$, $t^r_j$) share a common pool of eggs, a fraction $\phi$ of
which become migrants. Let $A_1$ be the matrix on the egg pool, the migrant stages $2, \dots, n$
and the resident stages $2, \dots, m$ with first row
$(0, f^s_2, \dots, f^s_n, f^r_2, \dots, f^r_m)$, entries $\phi t^s_1$ and $(1 - \phi) t^r_1$ from
the egg pool to migrant and resident stage $2$, entries $t_i$ from stage $i \ge 2$ to stage
$i + 1$ within each life history, and the last-stage entries $t^s_n$, $t^r_m$ on the diagonal;
for $n = 1$ (respectively $m = 1$) there are no migrant (resident) stages besides the egg pool, and
that life history contributes no last-stage entry ($t^s_1$, respectively $t^r_1$, is not used).
Then $R^{c1}_0(\phi) = \rho(F_1 (I - T_1)^{-1})$, where $F_1$ and $T_1$ are obtained from $A_1$ by
setting every $t^s_i$ and $t^r_j$, respectively every $f^s_i$ and $f^r_j$, to $0$, the inverse of a
singular matrix is read as the zero matrix, and $\rho$ is the spectral radius, the largest modulus
of a complex eigenvalue.

Source: introduced here, for $R^{c1}_0$ of [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De
Leenheer, *Population models with partial migration* (§2.1, p. 4)][mohapatra2015partialmigration],
where the authors define it for model (4), with $0 < \phi < 1$. -/
def singlePoolReproductionNumber (φ : ℝ) (fs ts : Fin (k + 1) → ℝ) (fr tr : Fin (l + 1) → ℝ) :
    ℝ :=
  R0 (singlePoolMatrix φ fs 0 fr 0) (1 - singlePoolMatrix φ 0 ts 0 tr)

-- Unfolds `singlePoolReproductionNumber` into main's `R0`.
theorem singlePoolReproductionNumber_def (φ : ℝ) (fs ts : Fin (k + 1) → ℝ)
    (fr tr : Fin (l + 1) → ℝ) :
    singlePoolReproductionNumber φ fs ts fr tr =
      R0 (singlePoolMatrix φ fs 0 fr 0) (1 - singlePoolMatrix φ 0 ts 0 tr) := by
  rw [singlePoolReproductionNumber]

-- The first row of the single-pool model: the fecundities of the non-egg stages.
private def singlePoolFecundity (fs : Fin (k + 1) → ℝ) (fr : Fin (l + 1) → ℝ) :
    Fin (k + 1) ⊕ Fin l → ℝ :=
  Sum.elim (fun j => if j = 0 then 0 else fs j) fun j => fr j.succ

private theorem singlePoolMatrix_fecundity (φ : ℝ) (fs : Fin (k + 1) → ℝ)
    (fr : Fin (l + 1) → ℝ) :
    singlePoolMatrix φ fs 0 fr 0 =
      vecMulVec (Pi.single (Sum.inl 0) 1) (singlePoolFecundity fs fr) := by
  ext (i | i) (j | j)
  · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [singlePoolMatrix, singlePoolFecundity, projectionMatrix_zero_zero, vecMulVec_apply, hi,
        hj]
  all_goals simp [singlePoolMatrix, singlePoolFecundity, projectionMatrix_zero_zero,
    vecMulVec_apply, Pi.single_apply]

-- The transition blocks of the single-pool model.
private def spA (φ : ℝ) (ts : Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = 0 then 0 else (if j = 0 then φ else 1) * projectionMatrix 0 ts i j

private def spC (φ : ℝ) (tr : Fin (l + 1) → ℝ) : Matrix (Fin l) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => if j = 0 then (1 - φ) * projectionMatrix 0 tr i.succ 0 else 0

private def spD (tr : Fin (l + 1) → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j => projectionMatrix 0 tr i.succ j.succ

private theorem one_sub_singlePoolMatrix_transition (φ : ℝ) (ts : Fin (k + 1) → ℝ)
    (tr : Fin (l + 1) → ℝ) :
    1 - singlePoolMatrix φ 0 ts 0 tr =
      fromBlocks (1 - spA φ ts) 0 (-spC (k := k) φ tr) (1 - spD tr) := by
  rw [← fromBlocks_one]
  ext (i | i) (j | j) <;> simp [singlePoolMatrix, spA, spC, spD, Matrix.one_apply]

private theorem isUnit_one_sub_singlePoolMatrix (φ : ℝ) {ts : Fin (k + 1) → ℝ}
    {tr : Fin (l + 1) → ℝ} (hs : ts (Fin.last k) ≠ 1) (hr : tr (Fin.last l) ≠ 1) :
    IsUnit (1 - singlePoolMatrix φ 0 ts 0 tr) := by
  rw [one_sub_singlePoolMatrix_transition, isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂,
    IsUnit.mul_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  constructor
  · have hlt : (1 - spA φ ts).IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      rw [Matrix.sub_apply, one_apply_ne (ne_of_lt hij')]
      simp [spA, projectionMatrix_zero_left_eq_zero_of_lt ts hij']
    rw [hlt.det_ne_zero_iff]
    intro i
    rw [diag_apply]
    by_cases hi : i = 0
    · simp [spA, hi]
    · have h := one_sub_projectionMatrix_diag_ne_zero hs i
      rw [Matrix.sub_apply] at h ⊢
      simpa [spA, hi] using h
  · have hlt : (1 - spD tr).IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      rw [Matrix.sub_apply, one_apply_ne (ne_of_lt hij')]
      simp [spD, projectionMatrix_zero_left_eq_zero_of_lt tr (Fin.succ_lt_succ_iff.2 hij')]
    rw [hlt.det_ne_zero_iff]
    intro i
    rw [diag_apply]
    have h := one_sub_projectionMatrix_diag_ne_zero hr i.succ
    rw [Matrix.sub_apply] at h ⊢
    simpa [spD] using h

-- The occupancy vector of the single-pool model.
private def spOcc (φ : ℝ) (ts : Fin (k + 1) → ℝ) (tr : Fin (l + 1) → ℝ) :
    Fin (k + 1) ⊕ Fin l → ℝ :=
  Sum.elim (fun j => if j = 0 then 1 else φ * occ ts j) fun j => (1 - φ) * occ tr j.succ

private theorem zero_ne_last_of_ne_zero {i : Fin (k + 1)} (hi : i ≠ 0) :
    (0 : Fin (k + 1)) ≠ Fin.last k := by
  intro h
  rw [Fin.zero_eq_last_iff] at h
  subst h
  exact hi (Fin.ext (Nat.lt_one_iff.mp i.isLt))

private theorem one_sub_singlePoolMatrix_mulVec (φ : ℝ) {ts : Fin (k + 1) → ℝ}
    {tr : Fin (l + 1) → ℝ} (hs : ts (Fin.last k) ≠ 1) (hr : tr (Fin.last l) ≠ 1) :
    (1 - singlePoolMatrix φ 0 ts 0 tr) *ᵥ spOcc φ ts tr = Pi.single (Sum.inl 0) 1 := by
  rw [one_sub_singlePoolMatrix_transition, fromBlocks_mulVec]
  have hocc_s := one_sub_projectionMatrix_mulVec_occ ts hs
  have hocc_r := one_sub_projectionMatrix_mulVec_occ tr hr
  ext (i | i)
  · simp only [Sum.elim_inl, zero_mulVec, add_zero, sub_mulVec, one_mulVec, Pi.sub_apply]
    by_cases hi : i = 0
    · subst hi
      simp [spOcc, spA, mulVec, dotProduct]
    · have hk := zero_ne_last_of_ne_zero hi
      have hsum : (spA φ ts *ᵥ (spOcc φ ts tr ∘ Sum.inl)) i =
          φ * (projectionMatrix 0 ts *ᵥ occ ts) i := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = 0
        · subst hj
          simp [spA, spOcc, hi, occ_zero_of_ne_last ts hk]
        · simp [spA, spOcc, hi, hj]
          ring
      have hi' := congrFun hocc_s i
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.single_eq_of_ne hi] at hi'
      rw [hsum]
      simp only [Function.comp_apply, spOcc, Sum.elim_inl, ite_eq_right hi]
      rw [Pi.single_eq_of_ne (fun h => hi (Sum.inl_injective h))]
      linear_combination φ * hi'
  · simp only [Sum.elim_inr, Pi.add_apply, sub_mulVec, one_mulVec, Pi.sub_apply, neg_mulVec,
      Pi.neg_apply]
    have hl : (0 : Fin (l + 1)) ≠ Fin.last l := zero_ne_last_of_ne_zero (Fin.succ_ne_zero i)
    have hC : (spC φ tr *ᵥ (spOcc φ ts tr ∘ Sum.inl)) i =
        (1 - φ) * projectionMatrix 0 tr i.succ 0 := by
      rw [mulVec, dotProduct, Finset.sum_eq_single 0]
      · simp [spC, spOcc]
      · intro j _ hj
        simp [spC, hj]
      · simp
    have hD : (spD tr *ᵥ (spOcc φ ts tr ∘ Sum.inr)) i =
        (1 - φ) * ∑ j : Fin l, projectionMatrix 0 tr i.succ j.succ * occ tr j.succ := by
      simp only [mulVec, dotProduct, Finset.mul_sum, spD, spOcc, Function.comp_apply,
        Sum.elim_inr, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hi' := congrFun hocc_r i.succ
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mulVec,
      dotProduct, Fin.sum_univ_succ, occ_zero_of_ne_last tr hl] at hi'
    rw [hC, hD]
    simp only [Function.comp_apply, spOcc, Sum.elim_inr]
    rw [Pi.single_eq_of_ne (by simp)]
    linear_combination (1 - φ) * hi'

private theorem singlePool_dotProduct {φ : ℝ} {fs ts : Fin (k + 1) → ℝ}
    {fr tr : Fin (l + 1) → ℝ} (hs0 : fs 0 = 0) (hr0 : fr 0 = 0) :
    singlePoolFecundity fs fr ⬝ᵥ spOcc φ ts tr = φ * (fs ⬝ᵥ occ ts) + (1 - φ) * (fr ⬝ᵥ occ tr) := by
  rw [singlePoolFecundity, spOcc, sumElim_dotProduct_sumElim]
  congr 1
  · simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      simp [hs0]
    · simp [hj]
      ring
  · rw [dotProduct, dotProduct, Fin.sum_univ_succ, hr0, zero_mul, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The single-egg-pool reproduction number is the weighted mean of the isolated ones.** Let a
migrant life history with $n$ stages and a resident one with $m$ stages have nonnegative fecundities
$f^s_i$, $f^r_j$ and nonnegative transition entries $t^s_i$, $t^r_j$, with last-stage entries
$t^s_n < 1$ and $t^r_m < 1$ (so that each $I - T$ below is invertible) and egg stages that produce
no eggs ($f^s_1 = f^r_1 = 0$), and basic reproduction numbers $R^s_0$ and $R^r_0$:
$R_0 = \rho(F (I - T)^{-1})$ for the fecundity part $F$ and the transition part $T$ of the
Leslie-type matrix of the life history (first row the fecundities, $t_i$ in position $(i + 1, i)$,
and $t_n$ added to the entry in position $(n, n)$; for $n = 1$ the matrix is $(f_1 + t_1)$), $\rho$
being the spectral radius. Let the two life histories share their egg stage, a fraction
$\phi \in [0, 1]$ of which become migrants. Then the reproduction number
$R^{c1}_0(\phi) = \rho(F_1 (I - T_1)^{-1})$ of this coupled model with a single egg pool is
$R^{c1}_0(\phi) = \phi R^s_0 + (1 - \phi) R^r_0$.

Source: [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
migration* (§2.1, Eq. (5), p. 4)][mohapatra2015partialmigration], where the authors state it for
model (4), with $0 < \phi < 1$. -/
theorem singlePoolReproductionNumber_eq {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) 1)
    {fs ts : Fin (k + 1) → ℝ} {fr tr : Fin (l + 1) → ℝ} (hfs : 0 ≤ fs) (hs0 : fs 0 = 0)
    (hts : 0 ≤ ts) (hslast : ts (Fin.last k) < 1) (hfr : 0 ≤ fr) (hr0 : fr 0 = 0) (htr : 0 ≤ tr)
    (hrlast : tr (Fin.last l) < 1) :
    singlePoolReproductionNumber φ fs ts fr tr =
      φ * reproductionNumber fs ts + (1 - φ) * reproductionNumber fr tr := by
  have := (isUnit_one_sub_singlePoolMatrix φ hslast.ne hrlast.ne).invertible
  rw [singlePoolReproductionNumber, singlePoolMatrix_fecundity, R0_vecMulVec,
    inv_mulVec_eq_vec (one_sub_singlePoolMatrix_mulVec φ hslast.ne hrlast.ne).symm,
    singlePool_dotProduct hs0 hr0, reproductionNumber_eq_dotProduct hfs hts hslast,
    reproductionNumber_eq_dotProduct hfr htr hrlast, abs_of_nonneg]
  have h1 : 0 ≤ fs ⬝ᵥ occ ts := by
    rw [← reproductionNumber_eq_dotProduct hfs hts hslast]
    exact ENNReal.toReal_nonneg
  have h2 : 0 ≤ fr ⬝ᵥ occ tr := by
    rw [← reproductionNumber_eq_dotProduct hfr htr hrlast]
    exact ENNReal.toReal_nonneg
  have := hφ.1
  have h3 : 0 ≤ 1 - φ := by linarith [hφ.2]
  positivity

/-! ### The two-pool reproduction number on the square of allocations -/

-- The closed form `(x a + y b + √((x a + y b)² - 4 a b (x + y - 1))) / 2` of the two-pool
-- reproduction number, for `a = R^s_0`, `b = R^r_0`, `x = φ_s`, `y = φ_r`.
private def c2 (a b x y : ℝ) : ℝ :=
  (x * a + y * b + √((x * a + y * b) ^ 2 - 4 * a * b * (x + y - 1))) / 2

private theorem c2_eq (a b x y : ℝ) :
    c2 a b x y = (x * a + y * b + √((x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)))) / 2 := by
  simp only [c2]
  congr 3
  ring

private theorem c2_comm (a b x y : ℝ) : c2 a b x y = c2 b a y x := by
  simp only [c2]
  rw [show y * b + x * a = x * a + y * b by ring,
    show 4 * b * a * (y + x - 1) = 4 * a * b * (x + y - 1) by ring]

private theorem c2_disc_nonneg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ 1)
    (hy : y ≤ 1) : 0 ≤ (x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)) := by
  have h : (x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)) =
      (x * a - y * b) ^ 2 + 4 * a * b * ((1 - x) * (1 - y)) := by ring
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  rw [h]
  positivity

private theorem le_largerRoot_of_isRoot {S P z : ℝ} (hD : 0 ≤ S ^ 2 - 4 * P)
    (hz : z ^ 2 - S * z + P = 0) : z ≤ (S + √(S ^ 2 - 4 * P)) / 2 := by
  have hsn := Real.sqrt_nonneg (S ^ 2 - 4 * P)
  have hroot : ((S + √(S ^ 2 - 4 * P)) / 2) ^ 2 - S * ((S + √(S ^ 2 - 4 * P)) / 2) + P = 0 := by
    nlinarith [Real.sq_sqrt hD]
  set r := (S + √(S ^ 2 - 4 * P)) / 2 with hr
  have h : (z - r) * (z + r - S) = 0 := by linear_combination hz - hroot
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

private theorem c2_self {a x y : ℝ} (ha : 0 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) : c2 a a x y = a := by
  simp only [c2]
  have h : (x * a + y * a) ^ 2 - 4 * a * a * (x + y - 1) = (a * (2 - x - y)) ^ 2 := by ring
  have h2 : 0 ≤ a * (2 - x - y) := mul_nonneg ha (by linarith)
  rw [h, Real.sqrt_sq h2]
  ring

private theorem c2_le_left {a b x y : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    c2 a b x y ≤ a := by
  have ha : 0 ≤ a := hb.trans hba
  rw [c2_eq, largerRoot_le_iff (c2_disc_nonneg ha hb hx1 hy1)]
  constructor
  · nlinarith
  · have h : a ^ 2 - (x * a + y * b) * a + a * b * (x + y - 1) = a * (1 - x) * (a - b) := by ring
    rw [h]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 0 ≤ a - b := by linarith
    positivity

private theorem c2_one_left {a b y : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hy1 : y ≤ 1) :
    c2 a b 1 y = a := by
  have ha : 0 ≤ a := hb.trans hba
  refine le_antisymm (c2_le_left hb hba le_rfl hy1) ?_
  rw [c2_eq]
  exact le_largerRoot_of_isRoot (c2_disc_nonneg ha hb le_rfl hy1) (by ring)

-- For `0 ≤ b < a` and `0 ≤ y < 1`, the closed form increases strictly in `x` on `[0, 1]`. The
-- condition `y < 1` is needed: for `a = 2`, `b = 1`, `y = 1` it is constant `1` on `[0, 1/2]`.
private theorem c2_lt_c2_left {a b x x' y : ℝ} (hb : 0 ≤ b) (hab : b < a) (hx : 0 ≤ x)
    (hxx' : x < x') (hx' : x' ≤ 1) (hy0 : 0 ≤ y) (hy1 : y < 1) : c2 a b x y < c2 a b x' y := by
  have ha : 0 < a := hb.trans_lt hab
  have hD := c2_disc_nonneg ha.le hb (hxx'.le.trans hx') hy1.le
  have hD' := c2_disc_nonneg ha.le hb hx' hy1.le
  rw [c2_eq, c2_eq, lt_largerRoot_iff hD']
  have hroot : ((x * a + y * b + √((x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)))) / 2) ^ 2 -
      (x * a + y * b) * ((x * a + y * b + √((x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)))) / 2) +
      a * b * (x + y - 1) = 0 := by
    nlinarith [Real.sq_sqrt hD]
  have hsn := Real.sqrt_nonneg ((x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)))
  set r := (x * a + y * b + √((x * a + y * b) ^ 2 - 4 * (a * b * (x + y - 1)))) / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have h1y : 0 < 1 - y := by linarith
  have hba : 0 < a - b := by linarith
  -- `b ≤ r`: `b` is no larger than the larger root, since the polynomial is `≤ 0` at `b`
  have hPb : b ^ 2 - (x * a + y * b) * b + a * b * (x + y - 1) = -(b * ((1 - y) * (a - b))) := by
    ring
  have hbr : b ≤ r := by
    by_contra hlt
    push Not at hlt
    have := ((largerRoot_le_iff hD).1 hlt.le).2
    rw [hPb] at this
    have hb0 : b * ((1 - y) * (a - b)) ≤ 0 := by linarith
    have : b ≤ 0 := by
      by_contra hb'
      push Not at hb'
      have := mul_pos hb' (mul_pos h1y hba)
      linarith
    linarith
  rcases hbr.lt_or_eq with hlt | heq
  · right
    have : (x' - x) * a * (r - b) > 0 := mul_pos (mul_pos (by linarith) ha) (by linarith)
    nlinarith [hroot]
  · left
    have hb0 : b = 0 := by
      have h0 : b * ((1 - y) * (a - b)) = 0 := by
        have := hroot
        rw [← heq] at this
        linarith [hPb]
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (mul_pos h1y hba).ne'
    subst hb0
    rw [← heq]
    have : 0 < x' := hx.trans_lt hxx'
    nlinarith

private theorem not_isLocalMax_of_forall_lt {g : ℝ × ℝ → ℝ} {p v : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε ∈ Ioo 0 δ, g p < g (p + ε • v)) : ¬ IsLocalMax g p := by
  intro hmax
  have hc : Continuous fun ε : ℝ => p + ε • v := by fun_prop
  have ht : Tendsto (fun ε : ℝ => p + ε • v) (𝓝[>] 0) (𝓝 p) := by
    have h0 := hc.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  obtain ⟨ε, hle, hε⟩ := ((ht.eventually hmax).and (Ioo_mem_nhdsGT hδ)).exists
  exact (h ε hε).not_ge hle

private theorem not_isLocalMin_of_forall_lt {g : ℝ × ℝ → ℝ} {p v : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε ∈ Ioo 0 δ, g (p + ε • v) < g p) : ¬ IsLocalMin g p := by
  intro hmin
  have hc : Continuous fun ε : ℝ => p + ε • v := by fun_prop
  have ht : Tendsto (fun ε : ℝ => p + ε • v) (𝓝[>] 0) (𝓝 p) := by
    have h0 := hc.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  obtain ⟨ε, hle, hε⟩ := ((ht.eventually hmin).and (Ioo_mem_nhdsGT hδ)).exists
  exact (h ε hε).not_ge hle

/-- **Mixing the egg pools never beats the better life history.** Let a migrant life history
with $n$ stages and a resident one with $m$ stages have nonnegative fecundities and nonnegative
transition entries, with last-stage entries $t^s_n < 1$ and $t^r_m < 1$ (so that each $I - T$
below is invertible), and basic reproduction numbers $R^s_0$ and $R^r_0$
($R_0 = \rho(F (I - T)^{-1})$ of their Leslie-type matrices, for the fecundity part $F$, the
transition part $T$ and the spectral radius $\rho$). For real $\phi_s$,
$\phi_r$ let $R^{c2}_0(\phi_s, \phi_r) = \rho(F_2 (I - T_2)^{-1})$ be the reproduction number of the
coupled model with two egg pools, in which migrants put a fraction $\phi_s$ of their eggs into the
migrant pool and residents a fraction $\phi_r$ into the resident pool. Let $D = [0, 1]^2$. Then:

1. if $R^s_0 = R^r_0$, then $R^{c2}_0 = R^s_0$ on $D$;
2. if $R^s_0 \ne R^r_0$, then $R^{c2}_0$, as a function on the plane, has no local maximum and no
   local minimum at any point of the open square $(0, 1)^2$;
3. if $R^r_0 < R^s_0$, then $R^{c2}_0 \le R^s_0$ on $D$, with equality at every point
   $(1, \phi_r)$ of $D$;
4. if $R^s_0 < R^r_0$, then $R^{c2}_0 \le R^r_0$ on $D$, with equality at every point
   $(\phi_s, 1)$ of $D$;
5. $R^{c2}_0 \le \max(R^s_0, R^r_0)$ on $D$.

Source: [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
migration* (§2.2, Proposition 2.1 and the paragraph after it,
pp. 5–6)][mohapatra2015partialmigration], where the authors state it for model (6). -/
theorem twoPoolReproductionNumber_extrema {fs ts : Fin (k + 1) → ℝ} {fr tr : Fin (l + 1) → ℝ}
    (hfs : 0 ≤ fs) (hts : 0 ≤ ts) (hslast : ts (Fin.last k) < 1) (hfr : 0 ≤ fr) (htr : 0 ≤ tr)
    (hrlast : tr (Fin.last l) < 1) :
    (reproductionNumber fs ts = reproductionNumber fr tr →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        twoPoolReproductionNumber p.1 p.2 fs ts fr tr = reproductionNumber fs ts) ∧
    (reproductionNumber fs ts ≠ reproductionNumber fr tr →
      ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        ¬ IsLocalMax (fun q : ℝ × ℝ => twoPoolReproductionNumber q.1 q.2 fs ts fr tr) p ∧
        ¬ IsLocalMin (fun q : ℝ × ℝ => twoPoolReproductionNumber q.1 q.2 fs ts fr tr) p) ∧
    (reproductionNumber fr tr < reproductionNumber fs ts →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        twoPoolReproductionNumber p.1 p.2 fs ts fr tr ≤ reproductionNumber fs ts) ∧
      ∀ φr ∈ Icc (0 : ℝ) 1, twoPoolReproductionNumber 1 φr fs ts fr tr = reproductionNumber fs ts) ∧
    (reproductionNumber fs ts < reproductionNumber fr tr →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        twoPoolReproductionNumber p.1 p.2 fs ts fr tr ≤ reproductionNumber fr tr) ∧
      ∀ φs ∈ Icc (0 : ℝ) 1, twoPoolReproductionNumber φs 1 fs ts fr tr = reproductionNumber fr tr) ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      twoPoolReproductionNumber p.1 p.2 fs ts fr tr ≤
        max (reproductionNumber fs ts) (reproductionNumber fr tr) := by
  set a := reproductionNumber fs ts with ha_def
  set b := reproductionNumber fr tr with hb_def
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hg : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      twoPoolReproductionNumber x y fs ts fr tr = c2 a b x y := fun x y hx hy =>
    (twoPoolReproductionNumber_eq hx hy hfs hts hslast hfr htr hrlast).2
  have hle_a : b ≤ a → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      twoPoolReproductionNumber p.1 p.2 fs ts fr tr ≤ a := by
    rintro hba ⟨x, y⟩ ⟨hx, hy⟩
    rw [hg x y hx hy]
    exact c2_le_left hb hba hx.2 hy.2
  have hle_b : a ≤ b → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      twoPoolReproductionNumber p.1 p.2 fs ts fr tr ≤ b := by
    rintro hab ⟨x, y⟩ ⟨hx, hy⟩
    rw [hg x y hx hy, c2_comm]
    exact c2_le_left ha hab hy.2 hx.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro hab ⟨x, y⟩ ⟨hx, hy⟩
    rw [hg x y hx hy, ← hab]
    exact c2_self ha hx.2 hy.2
  · rintro hab ⟨x, y⟩ ⟨hx, hy⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · -- `a < b`: the reproduction number increases strictly with `φ_r`
      refine ⟨not_isLocalMax_of_forall_lt (v := (0, 1)) (δ := 1 - y) (by linarith [hy.2])
        fun ε hε => ?_, not_isLocalMin_of_forall_lt (v := (0, -1)) (δ := y) hy.1 fun ε hε => ?_⟩
      · simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, mul_one]
        rw [hg x y hxI hyI, hg x (y + ε) hxI ⟨by linarith [hy.1, hε.1], by linarith [hε.2]⟩,
          c2_comm, c2_comm a]
        exact c2_lt_c2_left ha hlt hy.1.le (by linarith [hε.1]) (by linarith [hε.2]) hx.1.le hx.2
      · simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, mul_neg,
          mul_one, ← sub_eq_add_neg]
        rw [hg x y hxI hyI, hg x (y - ε) hxI ⟨by linarith [hε.2], by linarith [hε.1, hy.2]⟩,
          c2_comm, c2_comm a]
        exact c2_lt_c2_left ha hlt (by linarith [hε.2]) (by linarith [hε.1]) hy.2.le hx.1.le hx.2
    · -- `b < a`: the reproduction number increases strictly with `φ_s`
      refine ⟨not_isLocalMax_of_forall_lt (v := (1, 0)) (δ := 1 - x) (by linarith [hx.2])
        fun ε hε => ?_, not_isLocalMin_of_forall_lt (v := (-1, 0)) (δ := x) hx.1 fun ε hε => ?_⟩
      · simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, mul_one]
        rw [hg x y hxI hyI, hg (x + ε) y ⟨by linarith [hx.1, hε.1], by linarith [hε.2]⟩ hyI]
        exact c2_lt_c2_left hb hgt hx.1.le (by linarith [hε.1]) (by linarith [hε.2]) hy.1.le hy.2
      · simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, mul_neg,
          mul_one, ← sub_eq_add_neg]
        rw [hg x y hxI hyI, hg (x - ε) y ⟨by linarith [hε.2], by linarith [hε.1, hx.2]⟩ hyI]
        exact c2_lt_c2_left hb hgt (by linarith [hε.2]) (by linarith [hε.1]) hx.2.le hy.1.le hy.2
  · intro hba
    refine ⟨hle_a hba.le, fun y hy => ?_⟩
    rw [hg 1 y ⟨zero_le_one, le_rfl⟩ hy]
    exact c2_one_left hb hba.le hy.2
  · intro hab
    refine ⟨hle_b hab.le, fun x hx => ?_⟩
    rw [hg x 1 hx ⟨zero_le_one, le_rfl⟩, c2_comm]
    exact c2_one_left ha hab.le hx.2
  · intro p hp
    rcases le_total b a with hba | hab
    · exact (hle_a hba p hp).trans (le_max_left _ _)
    · exact (hle_b hab p hp).trans (le_max_right _ _)

/-! ### Density-dependent models -/

/-- **Density-dependent stage map of a Leslie-type population.** For fecundities $f_1, \dots, f_n$
and transition functions $t_1, \dots, t_n : \mathbb{R} \to \mathbb{R}$, the map sending a state
$x = (x_1, \dots, x_n)$ to $A(x) x$, where $A(x)$ is the $n \times n$ matrix with first row
$(f_1, \dots, f_n)$, the entry $t_i(x_i)$ in position $(i + 1, i)$ for $1 \le i < n$, $t_n(x_n)$
added to its entry $(n, n)$, and all other entries $0$: each transition depends on the density of
the stage it leaves. For $n = 1$, $A(x) = (f_1 + t_1(x_1))$; for $n = 0$ there are no stages, and
the state and its image are empty.

Source: introduced here, for the map of model (9) of [A. Mohapatra, H. A. Ohms, D. A. Lytle and P.
De Leenheer, *Population models with partial migration* (§3, model (9),
p. 6)][mohapatra2015partialmigration], where the authors define it with first row
$(0, f_2, \dots, f_n)$. -/
def stageMap (f : Fin n → ℝ) (t : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  projectionMatrix f (fun i => t i (x i)) *ᵥ x

-- Unfolds `stageMap`.
theorem stageMap_def (f : Fin n → ℝ) (t : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    stageMap f t x = projectionMatrix f (fun i => t i (x i)) *ᵥ x := by
  rw [stageMap]

/-- **Density-dependent map of a partially migrating population with a single egg pool.** A
migrant life history has $n$ stages, with fecundities $f^s_i$ and transition functions
$t^s_i : \mathbb{R} \to \mathbb{R}$, and a resident one $m$ stages, with $f^r_j$ and $t^r_j$; both
share their first stage, a common pool of eggs, a fraction $\phi$ of which become migrants. The map
sends a state $X$ of the egg pool, the migrant stages $2, \dots, n$ and the resident stages
$2, \dots, m$ to $A_1(X) X$, where $A_1(X)$ has first row
$(0, f^s_2, \dots, f^s_n, f^r_2, \dots, f^r_m)$, entries $\phi t^s_1(x)$ and $(1 - \phi) t^r_1(x)$
from the egg pool, of density $x$, to migrant and resident stage $2$, within each life history the
entry $t_i(y)$ from stage $i \ge 2$, of density $y$, to stage $i + 1$ and the entry $t_n(y)$ of the
last stage, of density $y$, on the diagonal, and all other entries $0$. The fecundities $f^s_1$ and
$f^r_1$ are not used, and for $n = 1$ (respectively $m = 1$) there are no migrant (resident) stages
besides the egg pool and that life history contributes no last-stage entry ($t^s_1$, respectively
$t^r_1$, is not used).

Source: introduced here, for the map of model (11) of [A. Mohapatra, H. A. Ohms, D. A. Lytle and P.
De Leenheer, *Population models with partial migration* (§3.3, model (11),
p. 9)][mohapatra2015partialmigration], where the authors define it for $0 < \phi < 1$. -/
def singlePoolMap (φ : ℝ) (fs : Fin (k + 1) → ℝ) (ts : Fin (k + 1) → ℝ → ℝ)
    (fr : Fin (l + 1) → ℝ) (tr : Fin (l + 1) → ℝ → ℝ) (X : Fin (k + 1) ⊕ Fin l → ℝ) :
    Fin (k + 1) ⊕ Fin l → ℝ :=
  singlePoolMatrix φ fs (fun i => ts i (X (.inl i))) fr
    (fun j => tr j ((Fin.cons (X (.inl 0)) fun j => X (.inr j) : Fin (l + 1) → ℝ) j)) *ᵥ X

-- Unfolds `singlePoolMap`.
theorem singlePoolMap_def (φ : ℝ) (fs : Fin (k + 1) → ℝ) (ts : Fin (k + 1) → ℝ → ℝ)
    (fr : Fin (l + 1) → ℝ) (tr : Fin (l + 1) → ℝ → ℝ) (X : Fin (k + 1) ⊕ Fin l → ℝ) :
    singlePoolMap φ fs ts fr tr X = singlePoolMatrix φ fs (fun i => ts i (X (.inl i))) fr
      (fun j => tr j ((Fin.cons (X (.inl 0)) fun j => X (.inr j) : Fin (l + 1) → ℝ) j)) *ᵥ X := by
  rw [singlePoolMap]

/-- **Density-dependent map of a partially migrating population with two egg pools.** A migrant life
history has $n$ stages, with fecundities $f^s_i$ and transition functions
$t^s_i : \mathbb{R} \to \mathbb{R}$, its first stage being the pool of eggs that become migrants,
and a resident one $m$ stages, with $f^r_j$ and $t^r_j$, its first stage being the pool of eggs that
become residents; migrants put a fraction $\phi_s$ of their eggs into the migrant pool and
$1 - \phi_s$ into the resident pool, residents a fraction $\phi_r$ into the resident pool and
$1 - \phi_r$ into the migrant pool. The map sends a state $X$ of the $n + m$ stages to $A_2(X) X$,
where $A_2(X)$ has migrant-pool row
$(\phi_s f^s_1, \dots, \phi_s f^s_n, (1 - \phi_r) f^r_1, \dots, (1 - \phi_r) f^r_m)$ and
resident-pool row
$((1 - \phi_s) f^s_1, \dots, (1 - \phi_s) f^s_n, \phi_r f^r_1, \dots, \phi_r f^r_m)$, to which are
added, within each life history, the entry $t_i(y)$ in position $(i + 1, i)$ for every stage $i$ but
the last, of density $y$, and $t_n(y)$ in position $(n, n)$ for the last stage, of density $y$ (for
$n = 1$ added to the migrant-pool diagonal entry, and likewise for $m = 1$); all other entries are
$0$.

Source: introduced here, for the map of model (12) of [A. Mohapatra, H. A. Ohms, D. A. Lytle and P.
De Leenheer, *Population models with partial migration* (§3.4, model (12),
p. 10)][mohapatra2015partialmigration], where the authors define it for $0 < \phi_s, \phi_r < 1$,
from isolated matrices with first rows $(0, f_2, \dots, f_n)$. -/
def twoPoolMap (φs φr : ℝ) (fs : Fin (k + 1) → ℝ) (ts : Fin (k + 1) → ℝ → ℝ)
    (fr : Fin (l + 1) → ℝ) (tr : Fin (l + 1) → ℝ → ℝ) (X : Fin (k + 1) ⊕ Fin (l + 1) → ℝ) :
    Fin (k + 1) ⊕ Fin (l + 1) → ℝ :=
  twoPoolMatrix φs φr fs (fun i => ts i (X (.inl i))) fr (fun j => tr j (X (.inr j))) *ᵥ X

-- Unfolds `twoPoolMap`.
theorem twoPoolMap_def (φs φr : ℝ) (fs : Fin (k + 1) → ℝ) (ts : Fin (k + 1) → ℝ → ℝ)
    (fr : Fin (l + 1) → ℝ) (tr : Fin (l + 1) → ℝ → ℝ) (X : Fin (k + 1) ⊕ Fin (l + 1) → ℝ) :
    twoPoolMap φs φr fs ts fr tr X =
      twoPoolMatrix φs φr fs (fun i => ts i (X (.inl i))) fr (fun j => tr j (X (.inr j))) *ᵥ X := by
  rw [twoPoolMap]

/-- **Assumptions (A1)–(A2) on density-dependent transitions.** A family of functions
$t_1, \dots, t_n : \mathbb{R} \to \mathbb{R}$ satisfies them when, for every $i$: (A1) $t_i$ is
continuously differentiable on $\mathbb{R}_+ = [0, \infty)$, $0 < t_i(x) \le 1$ for $x \ge 0$, and
$t_i$ is strictly decreasing on $\mathbb{R}_+$; (A2) $s_i(x) = x \, t_i(x)$ is strictly increasing
on $\mathbb{R}_+$ and bounded above on $\mathbb{R}_+$.

Source: [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
migration* (§3, (A1)–(A2), p. 7)][mohapatra2015partialmigration]. -/
structure SurvivalAssumptions (t : Fin n → ℝ → ℝ) : Prop where
  /-- Each $t_i$ is continuously differentiable on $[0, \infty)$. -/
  contDiffOn : ∀ i, ContDiffOn ℝ 1 (t i) (Ici 0)
  /-- Each $t_i$ is positive on $[0, \infty)$. -/
  pos : ∀ i x, 0 ≤ x → 0 < t i x
  /-- Each $t_i$ is at most $1$ on $[0, \infty)$. -/
  le_one : ∀ i x, 0 ≤ x → t i x ≤ 1
  /-- Each $t_i$ is strictly decreasing on $[0, \infty)$. -/
  strictAntiOn : ∀ i, StrictAntiOn (t i) (Ici 0)
  /-- Each $s_i(x) = x \, t_i(x)$ is strictly increasing on $[0, \infty)$. -/
  strictMonoOn : ∀ i, StrictMonoOn (fun x => x * t i x) (Ici 0)
  /-- Each $s_i(x) = x \, t_i(x)$ is bounded above on $[0, \infty)$. -/
  bddAbove : ∀ i, ∃ m, ∀ x, 0 ≤ x → x * t i x ≤ m

/-- **Beverton–Holt transitions satisfy (A1)–(A2).** For $0 < b_i \le 1$ and $c_i > 0$, the
functions $t_i(x) = b_i / (1 + c_i x)$ are continuously differentiable on $[0, \infty)$, satisfy
$0 < t_i(x) \le 1$ for $x \ge 0$ and are strictly decreasing there, and $x \, t_i(x)$ is strictly
increasing on $[0, \infty)$ and bounded above there.

Source: [A. Mohapatra, H. A. Ohms, D. A. Lytle and P. De Leenheer, *Population models with partial
migration* (§3, p. 7)][mohapatra2015partialmigration]. -/
theorem survivalAssumptions_bevertonHolt {b c : Fin n → ℝ} (hb : ∀ i, 0 < b i)
    (hb1 : ∀ i, b i ≤ 1) (hc : ∀ i, 0 < c i) :
    SurvivalAssumptions fun i x => b i / (1 + c i * x) where
  contDiffOn i := contDiffOn_const.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
    fun x hx => by
      have : 0 ≤ x := hx
      have := hc i
      positivity
  pos i x hx := by
    have := hb i
    have := hc i
    positivity
  le_one i x hx := by
    have h1 : 0 ≤ c i * x := mul_nonneg (hc i).le hx
    rw [div_le_one (by linarith)]
    linarith [hb1 i]
  strictAntiOn i x hx y hy hxy := by
    have hx' : 0 ≤ x := hx
    have h1 : 0 < 1 + c i * x := by nlinarith [hc i]
    exact div_lt_div_of_pos_left (hb i) h1 (by nlinarith [hc i])
  strictMonoOn i x hx y hy hxy := by
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    have h1 : 0 < 1 + c i * x := by nlinarith [hc i]
    have h2 : 0 < 1 + c i * y := by nlinarith [hc i]
    simp only
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ h1 h2]
    nlinarith [hb i, hc i]
  bddAbove i := ⟨b i / c i, fun x hx => by
    have h1 : 0 < 1 + c i * x := by nlinarith [hc i]
    rw [mul_div_assoc', div_le_div_iff₀ h1 (hc i)]
    nlinarith [hb i, hc i]⟩

end Domains.Biology.Ecology.PartialMigrationEggPools
