/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RegularSingularConnections
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.Discrete.Basic
import MathlibExt.Analysis.Complex.RationalSingularities
import MathlibExt.Analysis.Matrix.ProductRule
import MathlibExt.Analysis.Meromorphic.LogarithmicDerivativeBound
import MathlibExt.Analysis.Meromorphic.RiemannSphere

/-!
# Horizontal matrices between regular singular connections

Let `A` and `B` be rational matrices with poles in a finite set `S ⊆ ℂ` whose connections are
regular singular at every point of `ℂ` and at infinity. Then every holomorphic matrix function `G`
on `ℂ \ S` with `G' = B G - G A` is given by a unique rational matrix, which is horizontal and has
its poles in `S` (`existsUnique_rational_of_horizontal`).

The algebraic definitions agree with the values of rational functions: the valuation ring at
`a ∈ ℂ` consists of the rational functions without pole at `a` (`mem_finiteLocalRing_iff`), and the
normalized derivation is the complex derivative (`RationalDerivative.hasDerivAt_eval`).
-/

public section

namespace MathlibExt.AlgebraicGeometry.RegularSingularConnections

open Asymptotics Bornology Filter Polynomial Set
open scoped Topology Matrix WithZero

/-! ### Values and derivatives of rational functions -/

/-- The valuation ring of $\mathbb{C}(t)$ at the point $t = a$, for $a \in \mathbb{C}$, consists of
the rational functions whose reduced denominator does not vanish at $a$. -/
theorem mem_finiteLocalRing_iff {a : ℂ} {f : RationalFunctions} :
    f ∈ finiteLocalRing a ↔ f.denom.eval a ≠ 0 := by
  have hmem (p : ℂ[X]) : p ∈ (finitePlace a).asIdeal ↔ p.eval a = 0 :=
    Ideal.mem_span_singleton.trans dvd_iff_isRoot
  have h := (finitePlace a).valuation_div_le_one_iff RationalFunctions f.num f.denom_ne_zero
    fun hd hn ↦ (f.isCoprime_num_denom.map (evalRingHom a)).ne_zero_or_ne_zero.elim
      (· ((hmem _).mp hn)) (· ((hmem _).mp hd))
  rw [ne_eq, ← hmem, ← h]
  simp only [f.num_div_denom]
  rfl

/-- Evaluation at `z` is a ring homomorphism on the local ring at `z`. -/
private noncomputable def evalHom (z : ℂ) : finiteLocalRing z →+* ℂ where
  toFun f := RatFunc.eval (RingHom.id ℂ) z f
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' f g := RatFunc.eval_add _ _ (by simpa using mem_finiteLocalRing_iff.1 f.2)
    (by simpa using mem_finiteLocalRing_iff.1 g.2)
  map_mul' f g := RatFunc.eval_mul _ _ (by simpa using mem_finiteLocalRing_iff.1 f.2)
    (by simpa using mem_finiteLocalRing_iff.1 g.2)

/-- The value of a fraction whose denominator does not vanish. -/
private lemma eval_div (p : ℂ[X]) {q : ℂ[X]} {z : ℂ} (hq : q.eval z ≠ 0) :
    algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q ∈ finiteLocalRing z ∧
      RatFunc.eval (RingHom.id ℂ) z
        (algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q) =
          p.eval z / q.eval z := by
  have hq₀ : q ≠ 0 := by rintro rfl; simp at hq
  set f := algebraMap ℂ[X] RationalFunctions p / algebraMap ℂ[X] RationalFunctions q
  have hf : f.denom.eval z ≠ 0 := fun h ↦
    hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)
  have h := congrArg (eval z) ((RatFunc.num_mul_eq_mul_denom_iff (x := f) hq₀).2 rfl)
  simp only [eval_mul] at h
  exact ⟨mem_finiteLocalRing_iff.2 hf, by
    simpa only [RatFunc.eval, eval₂_id] using (div_eq_div_iff hf hq).2 h⟩

/-- The normalized derivation differentiates polynomials. -/
private lemma derivation_algebraMap (δ : RationalDerivative) (p : ℂ[X]) :
    δ.derivation (algebraMap ℂ[X] RationalFunctions p) =
      algebraMap ℂ[X] RationalFunctions (derivative p) := by
  have h : δ.derivation.compAlgebraMap ℂ[X] = mkDerivation ℂ (1 : RationalFunctions) :=
    derivation_ext (by simp [δ.coordinate])
  simpa [mkDerivation_apply, Algebra.smul_def] using DFunLike.congr_fun h p

/-- **The normalized derivation is the complex derivative.** Let $\delta$ be the $\mathbb{C}$-linear
derivation of $\mathbb{C}(t)$ with $\delta(t) = 1$. If $f \in \mathbb{C}(t)$ has no pole at
$z \in \mathbb{C}$, that is, if $f$ lies in the valuation ring at $z$, then so does $\delta(f)$, and
the function $w \mapsto f(w)$ has complex derivative $\delta(f)(z)$ at $z$. -/
theorem RationalDerivative.hasDerivAt_eval (δ : RationalDerivative) {f : RationalFunctions} {z : ℂ}
    (hf : f ∈ finiteLocalRing z) :
    δ.derivation f ∈ finiteLocalRing z ∧ HasDerivAt (fun w ↦ RatFunc.eval (RingHom.id ℂ) w f)
      (RatFunc.eval (RingHom.id ℂ) z (δ.derivation f)) z := by
  have hz := mem_finiteLocalRing_iff.1 hf
  have hδ : δ.derivation f = algebraMap ℂ[X] RationalFunctions
      (derivative f.num * f.denom - f.num * derivative f.denom) /
        algebraMap ℂ[X] RationalFunctions (f.denom ^ 2) := by
    conv_lhs => rw [← f.num_div_denom]
    simp only [Derivation.leibniz_div, derivation_algebraMap, smul_eq_mul, map_sub, map_mul,
      map_pow]
    ring
  have h := eval_div (derivative f.num * f.denom - f.num * derivative f.denom)
    (q := f.denom ^ 2) (z := z) (by rw [eval_pow]; exact pow_ne_zero 2 hz)
  rw [← hδ] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simpa only [RatFunc.eval, eval₂_id, eval_sub, eval_mul, eval_pow] using
    (f.num.hasDerivAt z).fun_div (f.denom.hasDerivAt z) hz

private lemma eventually_eval_ne_zero {q : ℂ[X]} (hq : q ≠ 0) :
    ∀ᶠ z in cofinite, q.eval z ≠ 0 :=
  q.roots.toFinset.finite_toSet.subset fun z hz ↦ by simpa [hq] using hz

private lemma eventually_mem_finiteLocalRing (f : RationalFunctions) :
    ∀ᶠ z in cofinite, f ∈ finiteLocalRing z :=
  (eventually_eval_ne_zero f.denom_ne_zero).mono fun _ ↦ mem_finiteLocalRing_iff.2

/-! ### Values of rational matrices -/

section Evaluated

variable {l m n : ℕ} {z : ℂ}

private lemma mul_apply_mem {M : Matrix (Fin l) (Fin m) RationalFunctions}
    {N : Matrix (Fin m) (Fin n) RationalFunctions} (hM : ∀ i j, M i j ∈ finiteLocalRing z)
    (hN : ∀ i j, N i j ∈ finiteLocalRing z) (i : Fin l) (j : Fin n) :
    (M * N) i j ∈ finiteLocalRing z := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ ↦ mul_mem (hM i k) (hN k j)

private lemma evaluated_one : evaluated (1 : Matrix (Fin n) (Fin n) RationalFunctions) z = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [evaluated, *]

private lemma evaluated_mul {M : Matrix (Fin l) (Fin m) RationalFunctions}
    {N : Matrix (Fin m) (Fin n) RationalFunctions} (hM : ∀ i j, M i j ∈ finiteLocalRing z)
    (hN : ∀ i j, N i j ∈ finiteLocalRing z) :
    evaluated (M * N) z = evaluated M z * evaluated N z := by
  ext i j
  calc evaluated (M * N) z i j
      = evalHom z (∑ k, ⟨_, hM i k⟩ * ⟨_, hN k j⟩) :=
        congrArg (RatFunc.eval (RingHom.id ℂ) z) (by simp [Matrix.mul_apply])
    _ = ∑ k, evalHom z ⟨_, hM i k⟩ * evalHom z ⟨_, hN k j⟩ := by simp only [map_sum, map_mul]
    _ = (evaluated M z * evaluated N z) i j := by rw [Matrix.mul_apply]; rfl

private lemma evaluated_add {M N : Matrix (Fin m) (Fin n) RationalFunctions}
    (hM : ∀ i j, M i j ∈ finiteLocalRing z) (hN : ∀ i j, N i j ∈ finiteLocalRing z) :
    evaluated (M + N) z = evaluated M z + evaluated N z := by
  ext i j
  exact map_add (evalHom z) ⟨_, hM i j⟩ ⟨_, hN i j⟩

private lemma evaluated_smul {τ : RationalFunctions} {M : Matrix (Fin m) (Fin n) RationalFunctions}
    (hτ : τ ∈ finiteLocalRing z) (hM : ∀ i j, M i j ∈ finiteLocalRing z) :
    evaluated (τ • M) z = RatFunc.eval (RingHom.id ℂ) z τ • evaluated M z := by
  ext i j
  exact map_mul (evalHom z) ⟨τ, hτ⟩ ⟨_, hM i j⟩

private lemma hasDerivAt_evaluated (δ : RationalDerivative)
    {M : Matrix (Fin m) (Fin n) RationalFunctions} (hM : ∀ i j, M i j ∈ finiteLocalRing z) :
    HasDerivAt (evaluated M) (evaluated (M.map δ.derivation) z) z :=
  hasDerivAt_matrix.2 fun i j ↦ (δ.hasDerivAt_eval (hM i j)).2

private lemma eventually_apply_mem (M : Matrix (Fin m) (Fin n) RationalFunctions) :
    ∀ᶠ z in cofinite, ∀ i j, M i j ∈ finiteLocalRing z :=
  eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ eventually_mem_finiteLocalRing (M i j)

/-- Rational matrices with the same values at all but finitely many points are equal. -/
private lemma eq_of_eventually_evaluated_eq {M N : Matrix (Fin m) (Fin n) RationalFunctions}
    (h : ∀ᶠ z in cofinite, evaluated M z = evaluated N z) : M = N := by
  ext i j
  by_contra hne
  obtain ⟨z, hz, hM, hN, hinv⟩ := (h.and ((eventually_apply_mem M).and
    ((eventually_apply_mem N).and (eventually_mem_finiteLocalRing (M i j - N i j)⁻¹)))).exists
  have h₀ : evalHom z (⟨_, hM i j⟩ - ⟨_, hN i j⟩) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun hz i) j
  have h₁ : (⟨_, hM i j⟩ - ⟨_, hN i j⟩) * ⟨_, hinv⟩ = (1 : finiteLocalRing z) :=
    Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.2 hne))
  simpa [h₀] using congrArg (evalHom z) h₁

end Evaluated

/-! ### Logarithmic gauges -/

/-- Over a discrete valuation ring of `ℂ(t)`, a full finite lattice stable under `τ (δ - A)` has a
basis, the columns of `P`, in which this operator has an integral matrix `C`. -/
private lemma exists_logGauge (v : Valuation RationalFunctions ℤᵐ⁰) [v.IsNontrivial]
    (δ : RationalDerivative) (τ : RationalFunctions) {r : ℕ}
    (A : Matrix (Fin r) (Fin r) RationalFunctions)
    (h : ∃ Λ : Submodule v.integer (Fin r → RationalFunctions), Λ.FG ∧
      Submodule.span RationalFunctions (Λ : Set (Fin r → RationalFunctions)) = ⊤ ∧
        ∀ x, x ∈ Λ → τ • connection δ A x ∈ Λ) :
    ∃ P C : Matrix (Fin r) (Fin r) RationalFunctions, IsUnit P.det ∧
      (∀ i j, C i j ∈ v.integer) ∧ τ • P.map δ.derivation = τ • (A * P) + P * C := by
  obtain ⟨Λ, hfg, hspan, hstab⟩ := h
  have : IsFractionRing v.integer RationalFunctions := (Valuation.integer.integers v).isFractionRing
  have : IsPrincipalIdealRing v.integer := Valuation.valuationSubring_isPrincipalIdealRing v
  have : Submodule.IsLattice RationalFunctions Λ := .of_fg _ hfg
  have hr : Module.finrank v.integer Λ = r := by
    rw [← Submodule.IsLattice.finrank_span_eq_finrank RationalFunctions Λ, hspan, finrank_top,
      Module.finrank_fin_fun]
  obtain ⟨b₀, hb₀⟩ := Submodule.IsLattice.exists_basis_linearIndependent RationalFunctions Λ
  let b := b₀.reindex (finCongr hr)
  have hb : LinearIndependent RationalFunctions fun i ↦ (b i).val := by
    simpa [b, Function.comp_def] using hb₀.comp _ (finCongr hr).symm.injective
  let c (j : Fin r) : Fin r →₀ v.integer := b.repr ⟨_, hstab _ (b j).2⟩
  refine ⟨Matrix.of fun i j ↦ (b j).val i, Matrix.of fun i j ↦ (c j i).val,
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hb),
    fun i j ↦ (c j i).2, ?_⟩
  ext i j
  have h := congrArg (fun x : Λ ↦ x.val i) (b.sum_repr ⟨_, hstab _ (b j).2⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply] at h
  refine sub_eq_iff_eq_add'.1 ?_
  calc τ * δ.derivation ((b j).val i) - τ * (A * Matrix.of fun i j ↦ (b j).val i) i j
      = (τ • connection δ A (b j).val) i := (mul_sub _ _ _).symm
    _ = ∑ k, (c j k • b k : Λ).val i := h.symm
    _ = ∑ k, (b k).val i * (c j k).val := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The Leibniz rule for the normalized derivation on matrix products. -/
private lemma map_derivation_mul (δ : RationalDerivative) {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) RationalFunctions) (N : Matrix (Fin m) (Fin n) RationalFunctions) :
    (M * N).map δ.derivation = M.map δ.derivation * N + M * N.map δ.derivation := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, Matrix.add_apply,
    smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The inverse of a logarithmic gauge satisfies the dual equation. -/
private lemma logGauge_inv {δ : RationalDerivative} {τ : RationalFunctions} {r : ℕ}
    {A P C : Matrix (Fin r) (Fin r) RationalFunctions} (hP : IsUnit P.det)
    (h : τ • P.map δ.derivation = τ • (A * P) + P * C) :
    τ • P⁻¹.map δ.derivation + τ • (P⁻¹ * A) + C * P⁻¹ = 0 := by
  have h₁ : P⁻¹ * P = 1 := P.nonsing_inv_mul hP
  have h₂ : P * P⁻¹ = 1 := P.mul_nonsing_inv hP
  have hone : (1 : Matrix (Fin r) (Fin r) RationalFunctions).map δ.derivation = 0 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij <;> simp [*]
  have hd : P⁻¹.map δ.derivation * P = -(P⁻¹ * P.map δ.derivation) :=
    eq_neg_of_add_eq_zero_left (by rw [← map_derivation_mul, h₁, hone])
  have hinv : P⁻¹.map δ.derivation = -(P⁻¹ * P.map δ.derivation * P⁻¹) := by
    rw [← Matrix.neg_mul, ← hd, Matrix.mul_assoc, h₂, Matrix.mul_one]
  have h₃ : P⁻¹ * (A * P) * P⁻¹ = P⁻¹ * A := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ P, h₂, Matrix.mul_one]
  have h₄ : P⁻¹ * (P * C) * P⁻¹ = C * P⁻¹ := by rw [← Matrix.mul_assoc P⁻¹, h₁, Matrix.one_mul]
  rw [hinv, smul_neg, ← Matrix.smul_mul, ← Matrix.mul_smul, h, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, h₃, h₄]
  abel

/-! ### Meromorphy of horizontal matrices -/

open scoped Matrix.Norms.Elementwise in
/-- A matrix function that is holomorphic near `b`, `w ≠ b`, and solves there the linear system
`(w - b) K' = K c - d K` with bounded coefficient matrices is meromorphic at `b`. -/
private lemma meromorphicAt_apply_of_logSystem {m n : ℕ} {K K' : ℂ → Matrix (Fin m) (Fin n) ℂ}
    {c : ℂ → Matrix (Fin n) (Fin n) ℂ} {d : ℂ → Matrix (Fin m) (Fin m) ℂ} {b : ℂ}
    (hK : ∀ᶠ w in 𝓝[≠] b, HasDerivAt K (K' w) w)
    (hKK' : ∀ᶠ w in 𝓝[≠] b, (w - b) • K' w = K w * c w - d w * K w)
    (hc : ∀ i j, (fun w ↦ c w i j) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ))
    (hd : ∀ i j, (fun w ↦ d w i j) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ)) (i : Fin m) (j : Fin n) :
    MeromorphicAt (fun w ↦ K w i j) b := by
  have hKO (i j) : (fun w ↦ K w i j) =O[𝓝[≠] b] fun w ↦ ‖K w‖ :=
    .of_norm_le fun w ↦ (K w).norm_apply_le_norm
  have hO : (fun w ↦ (w - b) • K' w) =O[𝓝[≠] b] K := by
    refine (EventuallyEq.isBigO hKK').trans (isBigO_norm_right.1 ?_)
    refine isBigO_pi (E' := fun _ ↦ Fin n → ℂ) |>.2 fun i ↦ isBigO_pi.2 fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    refine (IsBigO.fun_sum fun k _ ↦ ?_).sub (IsBigO.fun_sum fun k _ ↦ ?_)
    · simpa using (hKO i k).mul (hc k j)
    · simpa using (hd i k).mul (hKO k j)
  obtain ⟨k, hk⟩ := MeromorphicAt.of_isBigO_sub_smul_deriv hK hO
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact ⟨k, (L.analyticAt _).comp hk⟩

/-- Let `G` be horizontal from `A` to `B` off a finite set, and let `σ` be holomorphic near `b`,
`w ≠ b`, with `(w - b) σ' = τ ∘ σ`. If both connections have, for `τ`, a logarithmic gauge whose
matrix is bounded along `σ`, then `G ∘ σ` is meromorphic at `b`. -/
private lemma meromorphicAt_comp_of_logGauge {δ : RationalDerivative} {τ : RationalFunctions}
    {r s : ℕ} {A P C : Matrix (Fin r) (Fin r) RationalFunctions}
    {B Q D : Matrix (Fin s) (Fin s) RationalFunctions}
    (hP : IsUnit P.det) (hPC : τ • P.map δ.derivation = τ • (A * P) + P * C)
    (hQ : IsUnit Q.det) (hQD : τ • Q.map δ.derivation = τ • (B * Q) + Q * D)
    {σ σ' : ℂ → ℂ} {b : ℂ} (hσ : Tendsto σ (𝓝[≠] b) cofinite)
    (hσ' : ∀ᶠ w in 𝓝[≠] b, HasDerivAt σ (σ' w) w ∧
      (w - b) * σ' w = RatFunc.eval (RingHom.id ℂ) (σ w) τ)
    (hm : ∀ f : RationalFunctions,
      MeromorphicAt (fun w ↦ RatFunc.eval (RingHom.id ℂ) (σ w) f) b)
    (hC : ∀ i j, (fun w ↦ evaluated C (σ w) i j) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ))
    (hD : ∀ i j, (fun w ↦ evaluated D (σ w) i j) =O[𝓝[≠] b] fun _ ↦ (1 : ℝ))
    {G : ℂ → Matrix (Fin s) (Fin r) ℂ}
    (hG : ∀ᶠ z in cofinite, HasDerivAt G (evaluated B z * G z - G z * evaluated A z) z)
    (i : Fin s) (j : Fin r) : MeromorphicAt (fun w ↦ G (σ w) i j) b := by
  -- The matrix `H = Q⁻¹ G P` satisfies `τ H' = H C - D H`.
  let H : ℂ → Matrix (Fin s) (Fin r) ℂ := fun z ↦ evaluated Q⁻¹ z * G z * evaluated P z
  let H' : ℂ → Matrix (Fin s) (Fin r) ℂ := fun z ↦
    (evaluated (Q⁻¹.map δ.derivation) z * G z +
      evaluated Q⁻¹ z * (evaluated B z * G z - G z * evaluated A z)) * evaluated P z +
        evaluated Q⁻¹ z * G z * evaluated (P.map δ.derivation) z
  have hH : ∀ᶠ z in cofinite, HasDerivAt H (H' z) z := by
    filter_upwards [hG, eventually_apply_mem Q⁻¹, eventually_apply_mem P] with z hG hQ hP
    exact ((hasDerivAt_evaluated δ hQ).matrix_mul hG).matrix_mul (hasDerivAt_evaluated δ hP)
  have hτ : ∀ᶠ z in cofinite, RatFunc.eval (RingHom.id ℂ) z τ • H' z =
      H z * evaluated C z - evaluated D z * H z := by
    filter_upwards [eventually_mem_finiteLocalRing τ, eventually_apply_mem A,
      eventually_apply_mem B, eventually_apply_mem C, eventually_apply_mem D,
      eventually_apply_mem P, eventually_apply_mem (P.map δ.derivation), eventually_apply_mem Q⁻¹,
      eventually_apply_mem (Q⁻¹.map δ.derivation)] with z hτ hA hB hC hD hP hP' hQ' hQ''
    have hAP := mul_apply_mem hA hP
    have hQB := mul_apply_mem hQ' hB
    have hsmul {k l : ℕ} {M : Matrix (Fin k) (Fin l) RationalFunctions}
        (hM : ∀ i j, M i j ∈ finiteLocalRing z) (i j) : (τ • M) i j ∈ finiteLocalRing z :=
      mul_mem hτ (hM i j)
    have h₁ := congrArg (evaluated · z) hPC
    have h₂ := congrArg (evaluated · z) (logGauge_inv hQ hQD)
    simp only [evaluated_smul hτ hP', evaluated_add (hsmul hAP) (mul_apply_mem hP hC),
      evaluated_smul hτ hAP, evaluated_mul hA hP, evaluated_mul hP hC] at h₁
    simp only [evaluated_add (M := τ • Q⁻¹.map δ.derivation + τ • (Q⁻¹ * B))
      (fun i j ↦ add_mem (hsmul hQ'' i j) (hsmul hQB i j)) (mul_apply_mem hD hQ'),
      evaluated_add (hsmul hQ'') (hsmul hQB), evaluated_smul hτ hQ'', evaluated_smul hτ hQB,
      evaluated_mul hQ' hB, evaluated_mul hD hQ'] at h₂
    replace h₂ := eq_neg_of_add_eq_zero_left (h₂.trans (by ext i j; simp [evaluated]))
    set t : ℂ := RatFunc.eval (RingHom.id ℂ) z τ
    calc t • H' z
        = (t • evaluated (Q⁻¹.map δ.derivation) z + t • (evaluated Q⁻¹ z * evaluated B z)) *
            (G z * evaluated P z) + evaluated Q⁻¹ z * G z *
              (t • evaluated (P.map δ.derivation) z - t • (evaluated A z * evaluated P z)) := by
          simp only [H', smul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_sub]
          abel
      _ = H z * evaluated C z - evaluated D z * H z := by
          rw [h₂, sub_eq_of_eq_add' h₁]
          simp only [H, Matrix.neg_mul, Matrix.mul_assoc]
          abel
  have hGH : ∀ᶠ z in cofinite, G z = evaluated Q z * H z * evaluated P⁻¹ z := by
    filter_upwards [eventually_apply_mem P, eventually_apply_mem P⁻¹, eventually_apply_mem Q,
      eventually_apply_mem Q⁻¹] with z hP₀ hP₁ hQ₀ hQ₁
    have h₁ : evaluated P z * evaluated P⁻¹ z = 1 := by
      rw [← evaluated_mul hP₀ hP₁, P.mul_nonsing_inv hP, evaluated_one]
    have h₂ : evaluated Q z * evaluated Q⁻¹ z = 1 := by
      rw [← evaluated_mul hQ₀ hQ₁, Q.mul_nonsing_inv hQ, evaluated_one]
    simp only [H]
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ (evaluated P z), h₁, Matrix.mul_one,
      ← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hHm (i j) : MeromorphicAt (fun w ↦ H (σ w) i j) b := by
    refine meromorphicAt_apply_of_logSystem (K' := fun w ↦ σ' w • H' (σ w)) ?_ ?_ hC hD i j
    · filter_upwards [hσ.eventually hH, hσ'] with w hw hσw
      exact hasDerivAt_matrix.2 fun i j ↦ (hasDerivAt_matrix.1 hw i j).scomp w hσw.1
    · filter_upwards [hσ.eventually hτ, hσ'] with w hw hσw
      rw [smul_smul, hσw.2, hw]
  have hsum : MeromorphicAt
      (fun w ↦ (evaluated Q (σ w) * H (σ w) * evaluated P⁻¹ (σ w)) i j) b := by
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ ↦ (MeromorphicAt.fun_sum fun l _ ↦ (hm _).mul (hHm l k)).mul (hm _)
  refine hsum.congr ?_
  filter_upwards [hσ.eventually hGH] with w hw
  rw [← hw]

/-- A rational function in the local ring at infinity is bounded near infinity. -/
private lemma isBigO_one_eval_inv_of_mem_infinityLocalRing {f : RationalFunctions}
    (hf : f ∈ infinityLocalRing) :
    (fun w ↦ RatFunc.eval (RingHom.id ℂ) w⁻¹ f) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf₀
  · simp only [RatFunc.eval_zero]
    exact isBigO_zero _ _
  have hv : RatFunc.inftyValuation ℂ f ≤ 1 := by convert! hf
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero ℂ hf₀, ← WithZero.exp_zero,
    WithZero.exp_le_exp, RatFunc.intDegree] at hv
  have hdeg : (0 : ℤ) ≤ f.denom.natDegree - f.num.natDegree := by omega
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg
    (meromorphicAt_eval_div_comp_inv f.num f.denom) (by
      rw [meromorphicOrderAt_eval_div_comp_inv (RatFunc.num_ne_zero hf₀) f.denom_ne_zero]
      exact WithTop.coe_nonneg.mpr hdeg)
  simpa only [RatFunc.eval, eval₂_id] using hc.isBigO_one ℝ

/-- **Horizontal matrices between regular singular connections are rational.** Let
$S \subset \mathbb{C}$ be finite, let $\delta$ be the $\mathbb{C}$-linear derivation of
$\mathbb{C}(t)$ with $\delta(t) = 1$, and let $A$ and $B$ be square matrices of rational functions
with poles in $S$, of sizes $r$ and $s$. Suppose that the connections $\delta - A$ and $\delta - B$
are regular singular at every $a \in \mathbb{C}$ and at infinity: over the valuation ring at $a$,
there is a finitely generated module of rational vectors that spans all rational vectors over
$\mathbb{C}(t)$ and is stable under $(t - a)$ times the connection, and likewise at infinity with
$-t$ in place of $t - a$. Let $G$ be a function from $\mathbb{C}$ to the complex $s \times r$
matrices with
$$G'(z) = B(z)\,G(z) - G(z)\,A(z)$$
at every $z \in \mathbb{C} \setminus S$, where $G'$ is the complex derivative. Then there is exactly
one $s \times r$ matrix $R$ of rational functions with poles in $S$ that is horizontal,
$\delta(R) = B R - R A$, and satisfies $R(z) = G(z)$ for all $z \in \mathbb{C} \setminus S$. -/
theorem existsUnique_rational_of_horizontal (δ : RationalDerivative) (S : Finset ℂ) {r s : ℕ}
    {A : Matrix (Fin r) (Fin r) RationalFunctions} {B : Matrix (Fin s) (Fin s) RationalFunctions}
    (hA : PolesWithin S A) (hB : PolesWithin S B)
    (hAreg : ∀ a, RegularSingularAt δ A a) (hBreg : ∀ a, RegularSingularAt δ B a)
    (hAinf : RegularSingularAtInfinity δ A) (hBinf : RegularSingularAtInfinity δ B)
    {G : ℂ → Matrix (Fin s) (Fin r) ℂ}
    (hG : ∀ z, z ∉ S → HasDerivAt G (evaluatedAt hB z * G z - G z * evaluatedAt hA z) z) :
    ∃! R : Matrix (Fin s) (Fin r) RationalFunctions, ∃ hR : PolesWithin S R,
      HorizontalMatrix δ A B R ∧ ∀ z, z ∉ S → evaluatedAt hR z = G z := by
  have hS : ∀ᶠ z in cofinite, z ∉ S := S.finite_toSet.eventually_cofinite_notMem
  -- `G` is meromorphic at every point of `ℂ` and at infinity.
  have hfin (a : ℂ) (i : Fin s) (j : Fin r) : MeromorphicAt (fun w ↦ G w i j) a := by
    obtain ⟨P, C, hP, hC, hPC⟩ := exists_logGauge ((finitePlace a).valuation RationalFunctions) δ
      (RatFunc.X - RatFunc.C a) A (hAreg a)
    obtain ⟨Q, D, hQ, hD, hQD⟩ := exists_logGauge ((finitePlace a).valuation RationalFunctions) δ
      (RatFunc.X - RatFunc.C a) B (hBreg a)
    have hbdd {f : RationalFunctions} (hf : f ∈ finiteLocalRing a) :
        (fun w ↦ RatFunc.eval (RingHom.id ℂ) w f) =O[𝓝[≠] a] fun _ ↦ (1 : ℝ) :=
      ((δ.hasDerivAt_eval hf).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    refine meromorphicAt_comp_of_logGauge hP hPC hQ hQD (σ := id) (σ' := fun _ ↦ 1)
      (nhdsNE_le_cofinite a) (.of_forall fun w ↦ ⟨hasDerivAt_id w, ?_⟩) (fun f ↦ ?_)
      (fun i j ↦ hbdd (hC i j)) (fun i j ↦ hbdd (hD i j)) (hS.mono hG) i j
    · rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.eval_algebraMap]
      simp
    · simpa only [RatFunc.eval, eval₂_id] using!
        meromorphicOn_univ_eval_div f.num f.denom a (mem_univ a)
  have hinf (i : Fin s) (j : Fin r) : MeromorphicAt (fun w ↦ G w⁻¹ i j) 0 := by
    obtain ⟨P, C, hP, hC, hPC⟩ := exists_logGauge _ δ (-RatFunc.X) A hAinf
    obtain ⟨Q, D, hQ, hD, hQD⟩ := exists_logGauge _ δ (-RatFunc.X) B hBinf
    refine meromorphicAt_comp_of_logGauge hP hPC hQ hQD (σ' := fun w ↦ -(w ^ 2)⁻¹)
      (tendsto_inv₀_nhdsNE_zero.mono_right (le_cofinite ℂ)) ?_ (fun f ↦ ?_)
      (fun i j ↦ isBigO_one_eval_inv_of_mem_infinityLocalRing (hC i j))
      (fun i j ↦ isBigO_one_eval_inv_of_mem_infinityLocalRing (hD i j)) (hS.mono hG) i j
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw₀ : w ≠ 0 := hw
      refine ⟨hasDerivAt_inv hw₀, ?_⟩
      rw [← RatFunc.algebraMap_X, ← map_neg, RatFunc.eval_algebraMap]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, eval₂_neg, eval₂_X, sub_zero]
      field_simp
    · simpa only [RatFunc.eval, eval₂_id] using meromorphicAt_eval_div_comp_inv f.num f.denom
  -- Hence its entries are values of rational functions without poles off `S`.
  choose p q hq hpq _ using fun i j ↦ MeromorphicOn.exists_polynomial_eventuallyEq_div
    (f := fun w ↦ G w i j) (fun a _ ↦ hfin a i j) (hinf i j)
  let R : Matrix (Fin s) (Fin r) RationalFunctions := Matrix.of fun i j ↦
    algebraMap ℂ[X] RationalFunctions (p i j) / algebraMap ℂ[X] RationalFunctions (q i j)
  have hR (z : ℂ) (hz : z ∉ S) (i j) : (R i j).denom.eval z ≠ 0 ∧ evaluated R z i j = G z i j := by
    have ht : Tendsto (fun w ↦ evaluated R w i j) (𝓝[≠] z) (𝓝 (G z i j)) := by
      refine Tendsto.congr' ?_ ((hasDerivAt_matrix.1 (hG z hz) i j).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      filter_upwards [hpq i j z, nhdsNE_le_cofinite z (eventually_eval_ne_zero (hq i j))]
        with w hw hqw
      exact hw.trans (eval_div (p i j) hqw).2.symm
    rcases (R i j).analyticAt_eval_or_pole z with ⟨h, han⟩ | ⟨-, hpole⟩
    · exact ⟨h, tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht⟩
    · exact (ht.not_tendsto (Metric.disjoint_nhds_cobounded _) hpole).elim
  have hRG (z : ℂ) (hz : z ∉ S) : evaluated R z = G z := by ext i j; exact (hR z hz i j).2
  -- The horizontal equation holds since both sides have the same values off `S`.
  suffices h : R.map δ.derivation + R * A = B * R from
    ⟨R, ⟨fun z hz i j ↦ (hR z hz i j).1, fun i j ↦ congrFun (congrFun (eq_sub_of_add_eq h) i) j,
      hRG⟩, fun R' ⟨_, _, hR'⟩ ↦ eq_of_eventually_evaluated_eq (hS.mono fun z hz ↦
        (hR' z hz).trans (hRG z hz).symm)⟩
  refine eq_of_eventually_evaluated_eq (hS.mono fun z hz ↦ ?_)
  have hRz (i j) : R i j ∈ finiteLocalRing z := mem_finiteLocalRing_iff.2 (hR z hz i j).1
  have hAz (i j) : A i j ∈ finiteLocalRing z := mem_finiteLocalRing_iff.2 (hA z hz i j)
  have hBz (i j) : B i j ∈ finiteLocalRing z := mem_finiteLocalRing_iff.2 (hB z hz i j)
  have hR' : evaluated (R.map δ.derivation) z = evaluated B z * G z - G z * evaluated A z := by
    ext i j
    refine (δ.hasDerivAt_eval (hRz i j)).2.unique
      ((hasDerivAt_matrix.1 (hG z hz) i j).congr_of_eventuallyEq ?_)
    filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (hR w hw i j).2
  rw [evaluated_add (M := R.map δ.derivation) (fun i j ↦ (δ.hasDerivAt_eval (hRz i j)).1)
    (mul_apply_mem hRz hAz), evaluated_mul hRz hAz, evaluated_mul hBz hRz, hR', hRG z hz,
    sub_add_cancel]

end MathlibExt.AlgebraicGeometry.RegularSingularConnections
