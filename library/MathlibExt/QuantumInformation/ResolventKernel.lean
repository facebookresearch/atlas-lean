/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.PosDef


/-!
# Resolvent kernel and its variational characterization

`Matrix.resolventObjective` is the trace quadratic objective,
`Matrix.resolventKernel` its supremum, and `Matrix.resolventOperator` the sum of
left multiplication by `σ` and `t` times right multiplication by `ρ`.

## Main results

* `Matrix.resolventKernel_variational` proves attainment for positive semidefinite
  complex matrices and `t > 0`, the matrix-unit eigenbasis and double-sum formula,
  and the inverse characterization when `σ` is positive definite.

## References

M. B. Ruskai, "Another short and elementary proof of strong subadditivity of
quantum entropy", Reports on Mathematical Physics 60(1):1–12 (2007), Section 2.1,
Section 2.2, statement (II), and Section 2.4, equations (16)–(17).
-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace Matrix

/-- For square complex matrices `ρ, σ, X` on the same finite index type and real `t`,
the objective is `2 Re tr(Xᴴρ) − Re tr(XᴴσX) − t Re tr(XᴴXρ)`. -/
def resolventObjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ X : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  2 * (trace (Xᴴ * ρ)).re - (trace (Xᴴ * σ * X)).re -
    t * (trace (Xᴴ * X * ρ)).re

/-- For square complex matrices `ρ, σ` on the same finite index type and real `t`,
the kernel is the real supremum of `resolventObjective ρ σ X t` over all matrices
`X` of that shape, with value zero if the range is unbounded above. -/
noncomputable def resolventKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  sSup (Set.range fun X => resolventObjective ρ σ X t)

/-- Left multiplication by `σ` plus `t` times right multiplication by `ρ`. -/
def resolventOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  LinearMap.mulLeft ℂ σ + (t : ℂ) • LinearMap.mulRight ℂ ρ

private theorem unit_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : EuclideanSpace ℂ ι) (X : Matrix ι ι ℂ) :
    trace ((vecMulVec (⇑x) (star ⇑y))ᴴ * X) = inner ℂ x (X.toEuclideanLin y) := by
  rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm (⇑y), ← dotProduct_mulVec, dotProduct_comm]
  rfl

private theorem unit_basis {ι : Type*} [Fintype ι]
    (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∃ b : Module.Basis (ι × ι) ℂ (Matrix ι ι ℂ),
      ∀ p, b p = vecMulVec (⇑(v p.1)) (star ⇑(u p.2)) := by
  classical
  let b := (u.toBasis.linearMap v.toBasis).map
    (Matrix.toEuclideanLin.symm :
      (EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) ≃ₗ[ℂ] Matrix ι ι ℂ)
  refine ⟨b, ?_⟩
  rintro ⟨i, j⟩
  change Matrix.toEuclideanLin.symm (u.toBasis.linearMap v.toBasis (i, j)) = _
  have h : u.toBasis.linearMap v.toBasis (i, j) =
      (InnerProductSpace.rankOne ℂ (v i) (u j)).toLinearMap := by
    apply u.toBasis.ext
    intro k
    change (u.toBasis.linearMap v.toBasis (i, j)) (u.toBasis k) = _
    rw [Module.Basis.linearMap_apply_apply]
    simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp u.orthonormal]
  rw [h, InnerProductSpace.symm_toEuclideanLin_rankOne]

private theorem unit_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i j k l : ι) :
    trace ((vecMulVec (⇑(v i)) (star ⇑(u j)))ᴴ *
      vecMulVec (⇑(v k)) (star ⇑(u l))) = if (i, j) = (k, l) then 1 else 0 := by
  rw [conjTranspose_vecMulVec, star_star, vecMulVec_mul_vecMulVec,
    vecMulVec_smul, trace_smul, trace_vecMulVec]
  have hv : star ⇑(v i) ⬝ᵥ ⇑(v k) = inner ℂ (v i) (v k) := dotProduct_comm _ _
  have hu : ⇑(u j) ⬝ᵥ star ⇑(u l) = inner ℂ (u l) (u j) := rfl
  rw [hv, hu, orthonormal_iff_ite.mp v.orthonormal,
    orthonormal_iff_ite.mp u.orthonormal]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj, eq_comm]

private theorem basis_coefficient {ι κ : Type*} [Fintype ι]
    [Finite κ] [DecidableEq κ] (b : Module.Basis κ ℂ (Matrix ι ι ℂ))
    (hb : ∀ p q, trace ((b p)ᴴ * b q) = if p = q then 1 else 0)
    (Y : Matrix ι ι ℂ) (p : κ) : trace ((b p)ᴴ * Y) = b.repr Y p := by
  let := Fintype.ofFinite κ
  conv_lhs => rw [← b.sum_repr Y]
  simp only [Finset.mul_sum, trace_sum]
  simp [hb]

private theorem basis_trace {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℂ (Matrix ι ι ℂ))
    (hb : ∀ p q, trace ((b p)ᴴ * b q) = if p = q then 1 else 0)
    (X Y : Matrix ι ι ℂ) :
    trace (Xᴴ * Y) = ∑ p, star (b.repr X p) * b.repr Y p := by
  conv_lhs => rw [← b.sum_repr X]
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, smul_mul,
    trace_sum, trace_smul, smul_eq_mul, basis_coefficient b hb]

private theorem coordinate_bound (c x : ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hz : d = 0 → c = 0) :
    2 * (star x * c).re - d * Complex.normSq x ≤ Complex.normSq c / d := by
  rcases hd.eq_or_lt with h | h
  · simp [← h, hz h.symm]
  · rw [le_div_iff₀ h]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (d * x.re - c.re), sq_nonneg (d * x.im - c.im)]

private theorem coordinate_value (c : ℂ) (d : ℝ) (hz : d = 0 → c = 0) :
    2 * (star (c / (d : ℂ)) * c).re - d * Complex.normSq (c / (d : ℂ)) =
      Complex.normSq c / d := by
  by_cases hd : d = 0
  · simp [hd, hz hd]
  · simp only [Complex.star_def, map_div₀, Complex.conj_ofReal,
      div_mul_eq_mul_div, Complex.normSq_ofReal,
      ← Complex.normSq_eq_conj_mul_self, Complex.div_ofReal_re, Complex.ofReal_re]
    field_simp
    ring

private theorem eigenvalue_nonneg {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef)
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (hu : ∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j)) (j : ι) : 0 ≤ lam j := by
  have hh : ⇑(u j) ⬝ᵥ star ⇑(u j) = (1 : ℂ) := by
    change inner ℂ (u j) (u j) = 1
    simp [inner_self_eq_norm_sq_to_K, u.orthonormal.1 j]
  have h := hρ.re_dotProduct_nonneg ⇑(u j)
  rw [hu j, dotProduct_comm, smul_dotProduct, hh] at h
  simpa using h

private theorem unit_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) (hρ : ρ.IsHermitian)
    (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam mu : ι → ℝ)
    (hu : ∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j))
    (hv : ∀ i, σ *ᵥ ⇑(v i) = mu i • ⇑(v i)) (i j : ι) :
    resolventOperator ρ σ t (vecMulVec (⇑(v i)) (star ⇑(u j))) =
      ((mu i + t * lam j : ℝ) : ℂ) • vecMulVec (⇑(v i)) (star ⇑(u j)) := by
  have hr : star ⇑(u j) ᵥ* ρ = lam j • star ⇑(u j) := by
    rw [← hρ.eq, vecMul_conjTranspose, star_star, hu j, star_smul]
    simp
  change σ * vecMulVec (⇑(v i)) (star ⇑(u j)) +
    (t : ℂ) • (vecMulVec (⇑(v i)) (star ⇑(u j)) * ρ) = _
  rw [mul_vecMulVec, hv i, vecMulVec_mul, hr, smul_vecMulVec, vecMulVec_smul]
  ext a b
  change (mu i : ℂ) * ((v i) a * star ((u j) b)) +
    (t : ℂ) * ((lam j : ℂ) * ((v i) a * star ((u j) b))) =
    ((mu i + t * lam j : ℝ) : ℂ) * ((v i) a * star ((u j) b))
  rw [Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem unit_coefficient {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (lam : ι → ℝ) (hu : ∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j)) (i j : ι) :
    trace ((vecMulVec (⇑(v i)) (star ⇑(u j)))ᴴ * ρ) =
      (lam j : ℂ) * inner ℂ (v i) (u j) := by
  classical
  rw [unit_trace]
  change (ρ *ᵥ ⇑(u j)) ⬝ᵥ star ⇑(v i) = _
  rw [hu j, smul_dotProduct]
  simp only [Complex.real_smul]
  rfl

private theorem operator_coordinates {ι κ : Type*} [Finite κ] (b : Module.Basis κ ℂ (Matrix ι ι ℂ))
    (A : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (d : κ → ℝ)
    (hA : ∀ p, A (b p) = (d p : ℂ) • b p) (X : Matrix ι ι ℂ) (p : κ) :
    b.repr (A X) p = (d p : ℂ) * b.repr X p := by
  classical
  let := Fintype.ofFinite κ
  conv_lhs => rw [← b.sum_repr X]
  simp only [map_sum, map_smul, hA, smul_smul]
  simp [Finsupp.single_apply, mul_comm]

private theorem objective_coordinates {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix ι ι ℂ) (t : ℝ)
    (b : Module.Basis κ ℂ (Matrix ι ι ℂ))
    (hb : ∀ p q, trace ((b p)ᴴ * b q) = if p = q then 1 else 0)
    (d : κ → ℝ) (hA : ∀ p, resolventOperator ρ σ t (b p) = (d p : ℂ) • b p)
    (X : Matrix ι ι ℂ) :
    resolventObjective ρ σ X t =
      ∑ p : κ, (2 * (star (b.repr X p) * b.repr ρ p).re -
        d p * Complex.normSq (b.repr X p)) := by
  have hobj : resolventObjective ρ σ X t =
      2 * (trace (Xᴴ * ρ)).re - (trace (Xᴴ * resolventOperator ρ σ t X)).re := by
    simp only [resolventObjective, resolventOperator, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      mul_add, Matrix.mul_smul, trace_add, trace_smul, Complex.add_re, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]
    ring
  rw [hobj, basis_trace b hb, basis_trace b hb]
  have hquad (p : κ) :
      (star (b.repr X p) * ((d p : ℂ) * b.repr X p)).re =
        d p * Complex.normSq (b.repr X p) := by
    rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
    simp
  simp only [operator_coordinates b _ d hA, Complex.re_sum, hquad]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

private theorem basis_maximum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix ι ι ℂ) (t : ℝ)
    (b : Module.Basis κ ℂ (Matrix ι ι ℂ))
    (hb : ∀ p q, trace ((b p)ᴴ * b q) = if p = q then 1 else 0)
    (d : κ → ℝ) (hA : ∀ p, resolventOperator ρ σ t (b p) = (d p : ℂ) • b p)
    (hd : ∀ p, 0 ≤ d p) (hz : ∀ p, d p = 0 → b.repr ρ p = 0) :
    IsGreatest (Set.range fun X => resolventObjective ρ σ X t) (resolventKernel ρ σ t) ∧
      resolventKernel ρ σ t = ∑ p, Complex.normSq (b.repr ρ p) / d p := by
  let X := b.equivFun.symm fun p => b.repr ρ p / (d p : ℂ)
  have hx (p : κ) : b.repr X p = b.repr ρ p / (d p : ℂ) := by
    change b.equivFun (b.equivFun.symm _) p = _
    rw [LinearEquiv.apply_symm_apply]
  have hval : resolventObjective ρ σ X t =
      ∑ p, Complex.normSq (b.repr ρ p) / d p := by
    rw [objective_coordinates ρ σ t b hb d hA]
    exact Finset.sum_congr rfl fun p _ => by rw [hx, coordinate_value _ _ (hz p)]
  have hg : IsGreatest (Set.range fun Y => resolventObjective ρ σ Y t)
      (∑ p, Complex.normSq (b.repr ρ p) / d p) := by
    refine ⟨⟨X, hval⟩, ?_⟩
    rintro _ ⟨Y, rfl⟩
    dsimp only
    rw [objective_coordinates ρ σ t b hb d hA]
    exact Finset.sum_le_sum fun p _ => coordinate_bound _ _ _ (hd p) (hz p)
  have hk : resolventKernel ρ σ t = ∑ p, Complex.normSq (b.repr ρ p) / d p :=
    hg.csSup_eq
  exact ⟨hk ▸ hg, hk⟩

private theorem zero_coefficient {ι : Type*} [Fintype ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : 0 < t) (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (lam mu : ι → ℝ) (hu : ∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j))
    (hv : ∀ i, σ *ᵥ ⇑(v i) = mu i • ⇑(v i)) (i j : ι)
    (h : mu i + t * lam j = 0) : (lam j : ℂ) * inner ℂ (v i) (u j) = 0 := by
  have hl := eigenvalue_nonneg ρ hρ u lam hu j
  have hm := eigenvalue_nonneg σ hσ v mu hv i
  have hz : lam j = 0 := by nlinarith
  simp [hz]

private theorem eigenbasis_maximum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : 0 < t) (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (lam mu : ι → ℝ) (hu : ∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j))
    (hv : ∀ i, σ *ᵥ ⇑(v i) = mu i • ⇑(v i)) :
    IsGreatest (Set.range fun X => resolventObjective ρ σ X t) (resolventKernel ρ σ t) ∧
      resolventKernel ρ σ t =
        ∑ j, ∑ i, lam j ^ 2 * ‖inner ℂ (u j) (v i)‖ ^ 2 / (mu i + t * lam j) := by
  classical
  obtain ⟨b, hbe⟩ := unit_basis u v
  have hb (p q : ι × ι) : trace ((b p)ᴴ * b q) = if p = q then 1 else 0 := by
    rw [hbe, hbe, unit_orthogonal]
  let d : ι × ι → ℝ := fun p => mu p.1 + t * lam p.2
  have hA (p : ι × ι) : resolventOperator ρ σ t (b p) = (d p : ℂ) • b p := by
    rw [hbe, unit_eigen ρ σ t hρ.isHermitian u v lam mu hu hv]
  have hc (p : ι × ι) : b.repr ρ p = (lam p.2 : ℂ) * inner ℂ (v p.1) (u p.2) := by
    rw [← basis_coefficient b hb, hbe, unit_coefficient ρ u v lam hu]
  have hd (p : ι × ι) : 0 ≤ d p :=
    add_nonneg (eigenvalue_nonneg σ hσ v mu hv p.1)
      (mul_nonneg ht.le (eigenvalue_nonneg ρ hρ u lam hu p.2))
  have hz (p : ι × ι) (hp : d p = 0) : b.repr ρ p = 0 := by
    rw [hc]
    exact zero_coefficient ρ σ t hρ hσ ht u v lam mu hu hv p.1 p.2 hp
  obtain ⟨hg, hk⟩ := basis_maximum ρ σ t b hb d hA hd hz
  refine ⟨hg, ?_⟩
  rw [hk, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]
  change Complex.normSq ((lam j : ℂ) * inner ℂ (v i) (u j)) /
    (mu i + t * lam j) = _
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    norm_inner_symm, pow_two (lam j)]

private theorem basis_inverse {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix ι ι ℂ) (t : ℝ) (hρ : ρ.IsHermitian)
    (b : Module.Basis κ ℂ (Matrix ι ι ℂ))
    (hb : ∀ p q, trace ((b p)ᴴ * b q) = if p = q then 1 else 0)
    (d : κ → ℝ) (hA : ∀ p, resolventOperator ρ σ t (b p) = (d p : ℂ) • b p)
    (hd : ∀ p, 0 < d p)
    (hk : resolventKernel ρ σ t = ∑ p, Complex.normSq (b.repr ρ p) / d p) :
    ∃ e : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ,
      e.toLinearMap = resolventOperator ρ σ t ∧
      resolventObjective ρ σ (e.symm ρ) t = resolventKernel ρ σ t ∧
      trace (ρ * e.symm ρ) = (resolventKernel ρ σ t : ℂ) := by
  classical
  let A := resolventOperator ρ σ t
  have hinj : Function.Injective A := by
    intro X Y h
    apply b.repr.injective
    ext p
    have hh := congrArg (fun Z => b.repr Z p) h
    rw [operator_coordinates b A d hA, operator_coordinates b A d hA] at hh
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hd p).ne') hh
  let e := LinearEquiv.ofBijective A ⟨hinj, A.surjective_of_injective hinj⟩
  have he : e.toLinearMap = A := rfl
  have hx (p : κ) : b.repr (e.symm ρ) p = b.repr ρ p / (d p : ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (hd p).ne')).mpr
    have h := congrArg (fun Z => b.repr Z p) (e.apply_symm_apply ρ)
    change b.repr (A (e.symm ρ)) p = b.repr ρ p at h
    rw [operator_coordinates b A d hA] at h
    simpa only [mul_comm] using h
  refine ⟨e, he, ?_, ?_⟩
  · rw [objective_coordinates ρ σ t b hb d hA, hk]
    apply Finset.sum_congr rfl
    intro p _
    rw [hx, coordinate_value _ _ (fun h => ((hd p).ne' h).elim)]
  · calc
      trace (ρ * e.symm ρ) = trace (ρᴴ * e.symm ρ) := by rw [hρ.eq]
      _ = ∑ p, star (b.repr ρ p) * b.repr (e.symm ρ) p := basis_trace b hb _ _
      _ = ∑ p, ((Complex.normSq (b.repr ρ p) / d p : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hx, Complex.star_def, ← mul_div_assoc, ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_div]
      _ = (resolventKernel ρ σ t : ℂ) := by rw [hk, Complex.ofReal_sum]

/-- For positive semidefinite complex matrices $\rho,\sigma$ on a finite index type and real
$t > 0$, write
$$
R_t(\rho,\sigma) = \sup_X \Big( 2\operatorname{Re}\operatorname{Tr}(X^*\rho) -
\operatorname{Re}\operatorname{Tr}(X^*\sigma X) -
t\operatorname{Re}\operatorname{Tr}(X^*X\rho) \Big)
$$
for the resolvent kernel `resolventKernel ρ σ t`, the supremum of the resolvent objective over
all square complex matrices $X$ of the same shape. The supremum is attained, also for
singular $\sigma$.

Let $A = L_\sigma + tR_\rho$ be the operator $X \mapsto \sigma X + tX\rho$
(`resolventOperator ρ σ t`), with the Hilbert–Schmidt inner product $\operatorname{Tr}(Y^*Z)$
on matrices and $\langle x,y\rangle = x^*y$ on vectors. For any orthonormal eigenbases
$\rho u_j = \lambda_j u_j$ and $\sigma v_i = \mu_i v_i$, the matrices $E_{ij} = v_iu_j^*$ form a
Hilbert–Schmidt orthonormal basis with $A(E_{ij}) = (\mu_i + t\lambda_j)E_{ij}$. The coefficient
of $\rho$ along $E_{ij}$ is
$$
c_{ij} = \operatorname{Tr}(E_{ij}^*\rho) = \lambda_j\langle v_i,u_j\rangle,
$$
it vanishes when $\mu_i + t\lambda_j = 0$, and
$$
R_t(\rho,\sigma) = \sum_j\sum_i \frac{|c_{ij}|^2}{\mu_i + t\lambda_j} =
\sum_j\sum_i \frac{\lambda_j^2\,|\langle u_j,v_i\rangle|^2}{\mu_i + t\lambda_j},
$$
with every zero-denominator term read as zero. When $\sigma$ is positive definite, $A$ is
invertible, the supremum is attained at $X = A^{-1}(\rho)$, and
$R_t(\rho,\sigma) = \operatorname{Tr}(\rho A^{-1}(\rho))$.

The finite index type expresses the finite-dimensional matrix setting of the source;
no trace normalization or nonemptiness of the index type is required.

Source: M. B. Ruskai, "Another short and elementary proof of strong subadditivity of
quantum entropy", Reports on Mathematical Physics 60(1):1–12 (2007), Section 2.1,
Section 2.2, statement (II), and Section 2.4, equations (16)–(17). These sections give the left and
right multiplication operators, the inverse quadratic form and the completion of the square. They do
not give the singular-case attainment and double-sum formula in the eigenbasis form stated here. -/
public theorem resolventKernel_variational {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (t : ℝ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : 0 < t) :
    let K := resolventKernel ρ σ t
    let A := resolventOperator ρ σ t
    IsGreatest (Set.range fun X => resolventObjective ρ σ X t) K ∧
    (∀ (u v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam mu : ι → ℝ),
      (∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j)) →
      (∀ i, σ *ᵥ ⇑(v i) = mu i • ⇑(v i)) →
      let E := fun i j => vecMulVec (⇑(v i)) (star ⇑(u j))
      (∃ b : Module.Basis (ι × ι) ℂ (Matrix ι ι ℂ), ∀ p, b p = E p.1 p.2) ∧
      (∀ i j k l, trace ((E i j)ᴴ * E k l) = if (i, j) = (k, l) then 1 else 0) ∧
      (∀ i j, A (E i j) = ((mu i + t * lam j : ℝ) : ℂ) • E i j) ∧
      (∀ i j, trace ((E i j)ᴴ * ρ) = (lam j : ℂ) * inner ℂ (v i) (u j)) ∧
      (∀ i j, mu i + t * lam j = 0 → (lam j : ℂ) * inner ℂ (v i) (u j) = 0) ∧
      K = ∑ j, ∑ i, (lam j) ^ 2 * ‖inner ℂ (u j) (v i)‖ ^ 2 / (mu i + t * lam j)) ∧
    (σ.PosDef → ∃ e : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ,
      e.toLinearMap = A ∧ resolventObjective ρ σ (e.symm ρ) t = K ∧
      trace (ρ * e.symm ρ) = (K : ℂ))
    := by
  classical
  let u := hρ.isHermitian.eigenvectorBasis
  let v := hσ.isHermitian.eigenvectorBasis
  let lam := hρ.isHermitian.eigenvalues
  let mu := hσ.isHermitian.eigenvalues
  have hu : ∀ j, ρ *ᵥ ⇑(u j) = lam j • ⇑(u j) :=
    hρ.isHermitian.mulVec_eigenvectorBasis
  have hv : ∀ i, σ *ᵥ ⇑(v i) = mu i • ⇑(v i) :=
    hσ.isHermitian.mulVec_eigenvectorBasis
  refine ⟨(eigenbasis_maximum ρ σ t hρ hσ ht u v lam mu hu hv).1, ?_, ?_⟩
  · intro u v lam mu hu hv
    refine ⟨unit_basis u v, unit_orthogonal u v,
      unit_eigen ρ σ t hρ.isHermitian u v lam mu hu hv,
      unit_coefficient ρ u v lam hu,
      zero_coefficient ρ σ t hρ hσ ht u v lam mu hu hv,
      (eigenbasis_maximum ρ σ t hρ hσ ht u v lam mu hu hv).2⟩
  · intro hpd
    obtain ⟨b, hbe⟩ := unit_basis u v
    have hb (p q : ι × ι) : trace ((b p)ᴴ * b q) = if p = q then 1 else 0 := by
      rw [hbe, hbe, unit_orthogonal]
    let d : ι × ι → ℝ := fun p => mu p.1 + t * lam p.2
    have hA (p : ι × ι) : resolventOperator ρ σ t (b p) = (d p : ℂ) • b p := by
      rw [hbe, unit_eigen ρ σ t hρ.isHermitian u v lam mu hu hv]
    have hd (p : ι × ι) : 0 < d p :=
      add_pos_of_pos_of_nonneg (hpd.eigenvalues_pos p.1)
        (mul_nonneg ht.le (hρ.eigenvalues_nonneg p.2))
    have hk := (basis_maximum ρ σ t b hb d hA (fun p => (hd p).le)
      (fun p h => ((hd p).ne' h).elim)).2
    exact basis_inverse ρ σ t hρ.isHermitian b hb d hA hd hk

end Matrix
