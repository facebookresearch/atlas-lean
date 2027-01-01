/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Glue

/-!
# Coefficient vectors of point evaluations and their spans
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

namespace HassePrincipleRandomFano

namespace Core

open Finset MvPolynomial
open MathlibExt.AlgebraicGeometry.Bezout (linearForm linearForm_isHomogeneous)

variable {d n : ℕ}

/-- Integer linear form. -/
noncomputable def linZ (c : Fin (n + 1) → ℤ) : MvPolynomial (Fin (n + 1)) ℤ := ∑ i, C (c i) * X i

/-- Coefficient vector (in degree `d`) of an integer polynomial. -/
noncomputable def cvecZ (P : MvPolynomial (Fin (n + 1)) ℤ) : Vec d n := fun m => P.coeff m.1

/-- Coefficient vector (in degree `d`) of a real polynomial. -/
noncomputable def cvec (P : MvPolynomial (Fin (n + 1)) ℝ) : Sp d n :=
  WithLp.toLp 2 fun m => P.coeff m.1

/-- Taking degree-`d` coefficient vectors of real polynomials preserves addition. -/
lemma cvec_add (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    cvec (d := d) (P + Q) = cvec P + cvec Q := by
  ext m; simp [cvec]

private lemma cvec_smul (r : ℝ) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    cvec (d := d) (r • P) = r • cvec P := by
  ext m; simp [cvec]

/-- `cvec` as a linear map. -/
noncomputable def cvecL : MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] Sp d n where
  toFun := cvec
  map_add' := cvec_add
  map_smul' := by exact cvec_smul

/-- Embedding the degree-`d` integer coefficients gives the degree-`d` coefficients after mapping
the polynomial to `ℝ`. -/
lemma toE_cvecZ (P : MvPolynomial (Fin (n + 1)) ℤ) :
    toE (cvecZ (d := d) P) = cvec (map (Int.castRingHom ℝ) P) := by
  ext m; simp [toE, cvecZ, cvec, coeff_map]

/-- The real form with coefficient vector `u`. -/
noncomputable def formOf (u : Sp d n) : MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ m : Mon d n, monomial m.1 (u m)

/-- The real form of a degree-`d` coefficient vector is homogeneous of degree `d`. -/
lemma formOf_isHomogeneous (u : Sp d n) : (formOf u).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial _ m.2

/-- Taking the degree-`d` coefficients of `formOf u` recovers `u`. -/
lemma cvec_formOf (u : Sp d n) : cvec (d := d) (formOf u) = u := by
  ext m
  simp only [cvec, formOf, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ h; rw [ite_eq_right (fun e => h (Subtype.ext e))]
  · simp

/-- Evaluating `formOf u` at an integer point cast to `ℝ` pairs `u` with its monomial vector. -/
lemma eval_formOf (u : Sp d n) (x : Fin (n + 1) → ℤ) :
    eval (fun i => (x i : ℝ)) (formOf u) = inner ℝ u (toE (nu (d := d) x)) := by
  simp [formOf, eval_monomial, Finsupp.prod_fintype, PiLp.inner_apply, toE, nu, mul_comm]

/-- On homogeneous polynomials of degree `d`, the pairing with `ν(x)` is evaluation. -/
lemma inner_cvec_eq_eval {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P.IsHomogeneous d)
    (x : Fin (n + 1) → ℤ) :
    inner ℝ (cvec (d := d) P) (toE (nu (d := d) x)) = eval (fun i => (x i : ℝ)) P := by
  classical
  have hP' : P = formOf (cvec (d := d) P) := by
    ext μ
    simp only [formOf, cvec, coeff_sum, coeff_monomial]
    by_cases hμ : μ.degree = d
    · rw [Finset.sum_eq_single ⟨μ, hμ⟩]
      · simp
      · intro m' _ h
        rw [ite_eq_right]; intro e; exact h (Subtype.ext e)
      · simp
    · rw [Finset.sum_eq_zero fun (m' : Mon d n) _ =>
        ite_eq_right fun (e : m'.1 = μ) => hμ (e ▸ m'.2)]
      by_contra h
      exact hμ (by
        have := hP h
        rwa [Finsupp.degree_eq_weight_one])
  conv_rhs => rw [hP']
  rw [eval_formOf]

/-- Casting an integer linear form to `ℝ` gives the real linear form of the cast coefficients. -/
lemma map_linZ (c : Fin (n + 1) → ℤ) :
    map (Int.castRingHom ℝ) (linZ c) = linearForm (fun i => (c i : ℝ)) := by
  simp [linZ, linearForm, map_sum]

/-- Degree-`d` parts of the coefficient vectors of products of one linear form from each family and
a monomial of degree `d - 2` (natural subtraction). -/
noncomputable def Spair (ℓ ℓ' : Fin n → Fin (n + 1) → ℤ) : Set (Sp d n) :=
  Set.range fun p : Fin n × Fin n × Mon (d - 2) n =>
    toE (cvecZ (d := d) (linZ (ℓ p.1) * linZ (ℓ' p.2.1) * monomial p.2.2.1 1))

/-- For a nonzero integer vector in dimension `n + 1`, every real vector perpendicular to it lies in
the real span of any `n` real-linearly independent integer relations on it. -/
lemma perp_span {x : Fin (n + 1) → ℤ} (hx : x ≠ 0) {ℓ : Fin n → Fin (n + 1) → ℤ}
    (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ))) (hℓx : ∀ j, ∑ i, ℓ j i * x i = 0)
    {c : Fin (n + 1) → ℝ} (hc : c ∈ FanoAlg.Perp (fun i => (x i : ℝ))) :
    c ∈ Submodule.span ℝ (Set.range fun j i => (ℓ j i : ℝ)) := by
  let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => ∑ i, c i * x i
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.mul_sum, mul_assoc] }
  have hle : Submodule.span ℝ (Set.range fun j i => (ℓ j i : ℝ)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
    exact_mod_cast hℓx j
  have hsurj : Function.Surjective φ := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    intro r
    refine ⟨Pi.single i (r / x i), ?_⟩
    simp [φ, Pi.single_apply, hi]
  have hrank : Module.finrank ℝ (LinearMap.ker φ) = n := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at this
    omega
  have heq : Submodule.span ℝ (Set.range fun j i => (ℓ j i : ℝ)) = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hℓ, Fintype.card_fin, hrank]
  rw [heq, LinearMap.mem_ker]
  exact hc

/-- Casting the product of two integer linear forms and a monomial of coefficient one to `ℝ` gives
the product with the two coefficient vectors cast to `ℝ`. -/
lemma map_prod (c c' : Fin (n + 1) → ℤ) (μ : Fin (n + 1) →₀ ℕ) :
    map (Int.castRingHom ℝ) (linZ c * linZ c' * monomial μ 1) =
      linearForm (fun i => (c i : ℝ)) * linearForm (fun i => (c' i : ℝ)) * monomial μ 1 := by
  rw [map_mul, map_mul, map_linZ, map_linZ, map_monomial]; simp

private lemma prod_isHomogeneous (hd : 2 ≤ d) (c c' : Fin (n + 1) → ℝ) (μ : Mon (d - 2) n) :
    (linearForm c * linearForm c' * monomial μ.1 (1 : ℝ)).IsHomogeneous d := by
  have := ((linearForm_isHomogeneous c).mul (linearForm_isHomogeneous c')).mul
    (isHomogeneous_monomial (R := ℝ) 1 μ.2)
  rwa [show 1 + 1 + (d - 2) = d by omega] at this

private lemma Spair_sub_ker (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} {ℓ ℓ' : Fin n → Fin (n + 1) → ℤ}
    (hℓx : ∀ j, ∑ i, ℓ j i * x i = 0) (hℓy : ∀ j, ∑ i, ℓ' j i * y i = 0) :
    Spair (d := d) ℓ ℓ' ⊆ (LinearMap.ker (vals (d := d) x y) : Set (Sp d n)) := by
  rintro _ ⟨⟨i, j, μ⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  ext k; fin_cases k
  all_goals
    simp only [vals, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [toE_cvecZ, map_prod, inner_cvec_eq_eval (prod_isHomogeneous hd _ _ μ)]
    simp only [eval_mul, FanoAlg.eval_lin]
  · rw [show (∑ i_1, (ℓ i i_1 : ℝ) * x i_1) = 0 by exact_mod_cast hℓx i]; simp
  · rw [show (∑ i_1, (ℓ' j i_1 : ℝ) * y i_1) = 0 by exact_mod_cast hℓy j]; simp

/-- Multiplication of a real polynomial by `C r` scales its degree-`d` coefficient vector by `r`. -/
lemma cvec_C_mul (r : ℝ) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    cvec (d := d) (C r * P) = r • cvec P := by
  rw [← smul_eq_C_mul, cvec_smul]

private lemma gen_mem {ℓ ℓ' : Fin n → Fin (n + 1) → ℤ}
    {c c' : Fin (n + 1) → ℝ} (hc : c ∈ Submodule.span ℝ (Set.range fun j i => (ℓ j i : ℝ)))
    (hc' : c' ∈ Submodule.span ℝ (Set.range fun j i => (ℓ' j i : ℝ)))
    {w : MvPolynomial (Fin (n + 1)) ℝ} (hw : w.IsHomogeneous (d - 2)) :
    cvec (d := d) (linearForm c * linearForm c' * w) ∈
      Submodule.span ℝ (Spair (d := d) ℓ ℓ') := by
  classical
  -- the basic products
  have base : ∀ i j, cvec (d := d) (linearForm (fun k => (ℓ i k : ℝ)) *
      linearForm (fun k => (ℓ' j k : ℝ)) * w) ∈ Submodule.span ℝ (Spair (d := d) ℓ ℓ') := by
    intro i j
    have hw' : w = ∑ μ ∈ w.support, C (w.coeff μ) * monomial μ 1 := by
      conv_lhs => rw [w.as_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [C_mul_monomial, mul_one]
    rw [hw', Finset.mul_sum]
    simp only [cvec, coeff_sum]
    have : (WithLp.toLp 2 fun m : Mon d n => ∑ μ ∈ w.support,
        (linearForm (fun k => (ℓ i k : ℝ)) * linearForm (fun k => (ℓ' j k : ℝ)) *
          (C (w.coeff μ) * monomial μ 1)).coeff m.1 : Sp d n) =
        ∑ μ ∈ w.support, w.coeff μ • cvec (d := d) (linearForm (fun k => (ℓ i k : ℝ)) *
          linearForm (fun k => (ℓ' j k : ℝ)) * monomial μ 1) := by
      ext m
      simp only [cvec, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [show linearForm (fun k => (ℓ i k : ℝ)) * linearForm (fun k => (ℓ' j k : ℝ)) *
          (C (w.coeff μ) * monomial μ 1) = C (w.coeff μ) * (linearForm (fun k => (ℓ i k : ℝ)) *
          linearForm (fun k => (ℓ' j k : ℝ)) * monomial μ 1) by ring, coeff_C_mul]
    rw [this]
    refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hdeg : μ.degree = d - 2 := by
      have := hw (mem_support_iff.mp hμ); rwa [Finsupp.degree_eq_weight_one]
    refine ⟨⟨i, j, ⟨μ, hdeg⟩⟩, ?_⟩
    simp only
    rw [toE_cvecZ, map_prod]
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨i, rfl⟩ := hc
    induction hc' using Submodule.span_induction with
    | mem c' hc' =>
      obtain ⟨j, rfl⟩ := hc'
      exact base i j
    | zero =>
      have : linearForm (0 : Fin (n + 1) → ℝ) = 0 := by simp [linearForm]
      rw [this, mul_zero, zero_mul]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [FanoAlg.lin_add, mul_add, add_mul, cvec_add]; exact add_mem ha hb
    | smul r a _ ha =>
      rw [FanoAlg.lin_smul, show linearForm (fun k => (ℓ i k : ℝ)) * (C r * linearForm a) * w =
        C r * (linearForm (fun k => (ℓ i k : ℝ)) * linearForm a * w) by ring, cvec_C_mul]
      exact Submodule.smul_mem _ _ ha
  | zero =>
    have : linearForm (0 : Fin (n + 1) → ℝ) = 0 := by simp [linearForm]
    rw [this, zero_mul, zero_mul]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [FanoAlg.lin_add, add_mul, add_mul, cvec_add]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [FanoAlg.lin_smul, show C r * linearForm a * linearForm c' * w =
      C r * (linearForm a * linearForm c' * w) by ring, cvec_C_mul]
    exact Submodule.smul_mem _ _ ha

/-- The Gram determinant of two integer points. -/
noncomputable def gram (x y : Fin (n + 1) → ℤ) : ℝ :=
  (∑ i, (x i : ℝ) ^ 2) * (∑ i, (y i : ℝ) ^ 2) - (∑ i, (x i : ℝ) * y i) ^ 2

/-- For `d ≥ 2` and nonzero, non-proportional points `x,y`, if each family consists of `n`
independent integer relations of its respective point, `Spair` spans the kernel of simultaneous
evaluation at `x,y`. -/
theorem span_Spair (hd : 2 ≤ d) {x y : Fin (n + 1) → ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : gram x y ≠ 0) {ℓ ℓ' : Fin n → Fin (n + 1) → ℤ}
    (hℓ : LinearIndependent ℝ (fun j i => (ℓ j i : ℝ))) (hℓx : ∀ j, ∑ i, ℓ j i * x i = 0)
    (hℓ' : LinearIndependent ℝ (fun j i => (ℓ' j i : ℝ))) (hℓy : ∀ j, ∑ i, ℓ' j i * y i = 0) :
    Submodule.span ℝ (Spair (d := d) ℓ ℓ') = LinearMap.ker (vals (d := d) x y) := by
  refine le_antisymm (Submodule.span_le.mpr (Spair_sub_ker hd hℓx hℓy)) ?_
  intro u hu
  set X' : Fin (n + 1) → ℝ := fun i => (x i : ℝ)
  set Y' : Fin (n + 1) → ℝ := fun i => (y i : ℝ)
  set a := ∑ i, (x i : ℝ) ^ 2
  set b := ∑ i, (y i : ℝ) ^ 2
  set c := ∑ i, (x i : ℝ) * y i
  have hD : a * b - c ^ 2 ≠ 0 := hg
  let α : Fin (n + 1) → ℝ := fun j => (b * X' j - c * Y' j) / (a * b - c ^ 2)
  let β : Fin (n + 1) → ℝ := fun j => (a * Y' j - c * X' j) / (a * b - c ^ 2)
  have sxx : ∑ j, X' j * X' j = a := by simp [X', a, sq]
  have syy : ∑ j, Y' j * Y' j = b := by simp [Y', b, sq]
  have sxy : ∑ j, Y' j * X' j = c := by simp [X', Y', c, mul_comm]
  have sxy' : ∑ j, X' j * Y' j = c := by simp [X', Y', c]
  have h1 : ∑ j, α j * X' j = 1 := by
    simp only [α, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, sxx, sxy]
    rw [div_eq_one_iff_eq hD]; ring
  have h2 : ∑ j, α j * Y' j = 0 := by
    simp only [α, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, sxy', syy]
    rw [div_eq_zero_iff]; left; ring
  have h3 : ∑ j, β j * X' j = 0 := by
    simp only [β, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, sxx, sxy]
    rw [div_eq_zero_iff]; left; ring
  have h4 : ∑ j, β j * Y' j = 1 := by
    simp only [β, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, syy, sxy']
    field_simp
  have hux : eval X' (formOf u) = 0 := by
    rw [eval_formOf]
    have := congrFun (LinearMap.mem_ker.mp hu) 0
    simpa [vals] using this
  have huy : eval Y' (formOf u) = 0 := by
    rw [eval_formOf]
    have := congrFun (LinearMap.mem_ker.mp hu) 1
    simpa [vals] using this
  have hT := FanoAlg.mem_T h1 h2 h3 h4 hd (formOf_isHomogeneous u) hux huy
  rw [← cvec_formOf (d := d) u]
  change cvecL (formOf u) ∈ _
  refine (Submodule.span_le.mpr ?_ : FanoAlg.T X' Y' (d - 2) ≤
    (Submodule.span ℝ (Spair (d := d) ℓ ℓ')).comap cvecL) hT
  rintro _ ⟨c₁, hc₁, c₂, hc₂, w, hw, rfl⟩
  exact gen_mem (d := d) (perp_span hx hℓ hℓx hc₁) (perp_span hy hℓ' hℓy hc₂) hw

end Core

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
