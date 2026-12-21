/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Bezout.Basic

/-!
# Independence of the affine chart for local intersection lengths

Let `f_k` be homogeneous polynomials, `w` a point, `c ≠ 0`, and `λ`, `μ` linear forms with
`λ(w) = 1` and `μ(c • w) = 1`. The length of the quotient of the local ring at `w` by
`(f, λ - 1)` equals the length of the quotient of the local ring at `c • w` by `(f, μ - 1)`.
-/

@[expose] public section

open MvPolynomial RingTheory.Sequence IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MathlibExt.AlgebraicGeometry.Bezout

namespace ChartIndependence

variable {K : Type*} [Field K] {m : ℕ}

/-- The residue map of the local ring at `q`, i.e. evaluation at `q`. -/
private noncomputable def res (q : Fin m → K) : localRingAt q →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (pointIdeal q).primeCompl) (f := aeval q)
    (fun y => isUnit_iff_ne_zero.mpr fun h =>
      y.2 (RingHom.mem_ker.mpr (by simpa using h)))

/-- The residue map sends the class of a polynomial `g` to `g(q)`. -/
private lemma res_algebraMap (q : Fin m → K) (g : MvPolynomial (Fin m) K) :
    res q (algebraMap _ (localRingAt q) g) = eval q g := by
  rw [res, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp

/-- An element of the local ring at `q` with nonzero residue is a unit. -/
private lemma isUnit_of_res_ne_zero {q : Fin m → K} {x : localRingAt q} (h : res q x ≠ 0) :
    IsUnit x := by
  have hsurj : Function.Surjective (res q) := fun k =>
    ⟨algebraMap _ _ (C k), by rw [res_algebraMap, eval_C]⟩
  have hker : RingHom.ker (res q) = maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hsurj)
  rw [← IsLocalRing.notMem_maximalIdeal, ← hker, RingHom.mem_ker]
  exact h

/-- A polynomial not vanishing at `q` is a unit in the local ring at `q`. -/
private lemma isUnit_algebraMap {q : Fin m → K} {g : MvPolynomial (Fin m) K} (hg : eval q g ≠ 0) :
    IsUnit (algebraMap _ (localRingAt q) g) :=
  isUnit_of_res_ne_zero (by rwa [res_algebraMap])

/-- The scale factor `α / β` in the local ring at `q`. -/
private noncomputable def factor (q : Fin m → K) (α β : MvPolynomial (Fin m) K)
    (hβ : eval q β ≠ 0) :
    localRingAt q :=
  algebraMap _ _ α * ↑(isUnit_algebraMap hβ).unit⁻¹

variable {q : Fin m → K} {α β : MvPolynomial (Fin m) K} {hβ : eval q β ≠ 0}

/-- The residue of the scale factor `α / β` is `α(q) / β(q)`. -/
private lemma res_factor : res q (factor q α β hβ) = eval q α / eval q β := by
  have h1 := congrArg (res q) (isUnit_algebraMap hβ).unit.inv_mul
  rw [map_mul, map_one, IsUnit.unit_spec, res_algebraMap] at h1
  rw [factor, map_mul, res_algebraMap, div_eq_mul_inv, eq_inv_of_mul_eq_one_left h1]

/-- The scale factor `α / β` times `β` is `α`. -/
private lemma factor_mul : factor q α β hβ * algebraMap _ _ β = algebraMap _ _ α := by
  rw [factor, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- The substitution `X_j ↦ (α / β) X_j` into the local ring at `q`. -/
private noncomputable def rescale₀ (q : Fin m → K) (α β : MvPolynomial (Fin m) K)
    (hβ : eval q β ≠ 0) :
    MvPolynomial (Fin m) K →ₐ[K] localRingAt q :=
  aeval (factor q α β hβ • fun j => algebraMap (MvPolynomial (Fin m) K) (localRingAt q) (X j))

/-- The substitution sends `X_j` to `(α / β) X_j`. -/
private lemma rescale₀_X (j : Fin m) :
    rescale₀ q α β hβ (X j) =
      factor q α β hβ * algebraMap (MvPolynomial (Fin m) K) (localRingAt q) (X j) := by
  simp [rescale₀]

/-- Substituting the variables themselves gives the canonical map to the local ring. -/
private lemma aeval_algebraMap_X (g : MvPolynomial (Fin m) K) :
    aeval (fun j => algebraMap (MvPolynomial (Fin m) K) (localRingAt q) (X j)) g =
      algebraMap _ _ g := by
  have := DFunLike.congr_fun
    (aeval_unique (IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (localRingAt q))) g
  simp only [IsScalarTower.coe_toAlgHom'] at this
  exact this.symm

/-- The substitution multiplies a homogeneous polynomial of degree `d` by `(α / β) ^ d`. -/
private lemma rescale₀_of_isHomogeneous {F : MvPolynomial (Fin m) K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    rescale₀ q α β hβ F = factor q α β hβ ^ d * algebraMap _ _ F := by
  rw [rescale₀, aeval_def, ← eval_map, (hF.map _).eval_smul, eval_map, ← aeval_def,
    aeval_algebraMap_X]

/-- If `β` is a linear form, the substitution sends `β` to `α`. -/
private lemma rescale₀_self (hβ1 : β.IsHomogeneous 1) :
    rescale₀ q α β hβ β = algebraMap _ _ α := by
  rw [rescale₀_of_isHomogeneous hβ1, pow_one, factor_mul]

/-- The residue at `q` of the substitution of `g` is `g(p)`, where
`p = (α(q) / β(q)) • q`. -/
private lemma res_rescale₀ {p : Fin m → K} (hp : p = (eval q α / eval q β) • q)
    (g : MvPolynomial (Fin m) K) : res q (rescale₀ q α β hβ g) = eval p g := by
  have : (res q).comp (rescale₀ q α β hβ) = aeval p := by
    ext j
    simp [rescale₀_X, res_factor, res_algebraMap, hp]
  simpa using DFunLike.congr_fun this g

/-- The substitution `X_j ↦ (α / β) X_j`, as a map of local rings from the local ring at the
point `p = (α(q) / β(q)) • q` to the local ring at `q`. -/
private noncomputable def rescale (p q : Fin m → K) (α β : MvPolynomial (Fin m) K)
    (hβ : eval q β ≠ 0)
    (hp : p = (eval q α / eval q β) • q) : localRingAt p →ₐ[K] localRingAt q :=
  IsLocalization.liftAlgHom (M := (pointIdeal p).primeCompl) (f := rescale₀ q α β hβ)
    (fun y => isUnit_of_res_ne_zero (by
      rw [res_rescale₀ hp]
      exact fun h => y.2 (RingHom.mem_ker.mpr h)))

variable {p : Fin m → K} {hp : p = (eval q α / eval q β) • q}

/-- The rescaling map on the class of a polynomial is the substitution. -/
private lemma rescale_algebraMap (g : MvPolynomial (Fin m) K) :
    rescale p q α β hβ hp (algebraMap _ _ g) = rescale₀ q α β hβ g := by
  rw [rescale, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- The rescaling map carries the ideal `(f, β - 1)` at `p` into the ideal `(f, α - 1)` at `q`. -/
private lemma map_span_le {n : ℕ} (f : Fin n → MvPolynomial (Fin m) K) (d : Fin n → ℕ)
    (hd : ∀ k, (f k).IsHomogeneous (d k)) (hβ1 : β.IsHomogeneous 1) :
    (Ideal.span ((Set.range fun k => algebraMap _ (localRingAt p) (f k)) ∪
        {algebraMap _ (localRingAt p) (β - 1)})).map (rescale p q α β hβ hp) ≤
      Ideal.span ((Set.range fun k => algebraMap _ (localRingAt q) (f k)) ∪
        {algebraMap _ (localRingAt q) (α - 1)}) := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx | hx, rfl⟩
  · obtain ⟨k, rfl⟩ := hx
    rw [SetLike.mem_coe, rescale_algebraMap, rescale₀_of_isHomogeneous (hd k)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨k, rfl⟩))
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have h : rescale₀ q α β hβ (β - 1) = algebraMap _ (localRingAt q) (α - 1) := by
      rw [map_sub, map_one, rescale₀_self hβ1, map_sub, map_one]
    rw [SetLike.mem_coe, rescale_algebraMap, h]
    exact Ideal.subset_span (Or.inr rfl)

/-- The rescaling maps for `(α, β)` and `(β, α)` are mutually inverse. -/
private lemma rescale_comp_rescale (hα : eval p α ≠ 0) (hq : q = (eval p β / eval p α) • p)
    (hα1 : α.IsHomogeneous 1) (hβ1 : β.IsHomogeneous 1) :
    (rescale p q α β hβ hp).comp (rescale q p β α hα hq) = AlgHom.id K (localRingAt q) := by
  apply IsLocalization.algHom_ext (pointIdeal q).primeCompl
  apply MvPolynomial.algHom_ext
  intro j
  change rescale p q α β hβ hp (rescale q p β α hα hq
    (algebraMap (MvPolynomial (Fin m) K) (localRingAt q) (X j))) =
      algebraMap (MvPolynomial (Fin m) K) (localRingAt q) (X j)
  have hV : rescale p q α β hβ hp (algebraMap _ (localRingAt p) α) =
      factor q α β hβ * algebraMap _ (localRingAt q) α := by
    rw [rescale_algebraMap, rescale₀_of_isHomogeneous hα1, pow_one]
  have h1 : rescale p q α β hβ hp ↑(isUnit_algebraMap hα).unit⁻¹ *
      (factor q α β hβ * algebraMap _ (localRingAt q) α) = 1 := by
    rw [← hV, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hfac : rescale p q α β hβ hp (factor p β α hα) =
      algebraMap _ _ α * rescale p q α β hβ hp ↑(isUnit_algebraMap hα).unit⁻¹ := by
    rw [factor, map_mul, rescale_algebraMap, rescale₀_self hβ1]
  rw [rescale_algebraMap, rescale₀_X, map_mul, hfac, rescale_algebraMap, rescale₀_X]
  linear_combination (algebraMap (MvPolynomial (Fin m) K) (localRingAt q) (X j)) * h1

/-- A ring isomorphism carrying an ideal `I` onto an ideal `J` preserves the length of the
quotient ring, each quotient being regarded as a module over its own ring. -/
private lemma length_quotient_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) (J : Ideal S) (h : I.map (e : R →+* S) = J) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ J) := by
  have : RingHomSurjective (e : R →+* S) := ⟨e.surjective⟩
  let qe : R ⧸ I ≃+* S ⧸ J := Ideal.quotientEquiv I J e h.symm
  let g : (R ⧸ I) →ₛₗ[(e : R →+* S)] (S ⧸ J) :=
    { toFun := qe
      map_add' := map_add qe
      map_smul' := by
        intro r x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp [qe, Ideal.quotientEquiv_apply, Algebra.smul_def] }
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective g qe.bijective)]

end ChartIndependence

open ChartIndependence in
/-- **Independence of the affine chart.** Let $K$ be a field, $f_1, \dots, f_n \in
K[X_0, \dots, X_{m-1}]$ homogeneous, $w \in K^m$, $c \neq 0$ and $\lambda$, $\mu$ linear forms with
$\lambda(w) = 1$ and $\mu(c w) = 1$. Then the length of
$\mathcal{O}_w / (f_1, \dots, f_n, \lambda - 1)$ over the local ring $\mathcal{O}_w$ of $K^m$ at $w$
equals the length of
$\mathcal{O}_{c w} / (f_1, \dots, f_n, \mu - 1)$ over $\mathcal{O}_{c w}$. -/
theorem length_eq_of_smul {K : Type*} [Field K] {m n : ℕ}
    (f : Fin n → MvPolynomial (Fin m) K) (d : Fin n → ℕ)
    (hd : ∀ k, (f k).IsHomogeneous (d k))
    (w : Fin m → K) (c : K) (hc : c ≠ 0) (a b : Fin m → K)
    (ha : eval w (linearForm a) = 1) (hb : eval (c • w) (linearForm b) = 1) :
    Module.length (localRingAt w)
      (localRingAt w ⧸
        Ideal.span ((Set.range fun k => algebraMap _ (localRingAt w) (f k)) ∪
          {algebraMap _ (localRingAt w) (linearForm a - 1)})) =
    Module.length (localRingAt (c • w))
      (localRingAt (c • w) ⧸
        Ideal.span ((Set.range fun k => algebraMap _ (localRingAt (c • w)) (f k)) ∪
          {algebraMap _ (localRingAt (c • w)) (linearForm b - 1)})) := by
  have hμw : eval w (linearForm b) = c⁻¹ := by
    have h := (linearForm_isHomogeneous b).eval_smul c w
    rw [hb, pow_one] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hlv : eval (c • w) (linearForm a) = c := by
    rw [(linearForm_isHomogeneous a).eval_smul, ha, pow_one, mul_one]
  have hμw0 : eval w (linearForm b) ≠ 0 := by rw [hμw]; exact inv_ne_zero hc
  have hlv0 : eval (c • w) (linearForm a) ≠ 0 := by rw [hlv]; exact hc
  have hp1 : c • w = (eval w (linearForm a) / eval w (linearForm b)) • w := by
    rw [ha, hμw, one_div, inv_inv]
  have hp2 : w = (eval (c • w) (linearForm b) / eval (c • w) (linearForm a)) • (c • w) := by
    rw [hb, hlv, smul_smul, one_div, inv_mul_cancel₀ hc, one_smul]
  have hΦΨ := rescale_comp_rescale (hβ := hμw0) (hp := hp1) hlv0 hp2
    (linearForm_isHomogeneous a) (linearForm_isHomogeneous b)
  have hΨΦ := rescale_comp_rescale (hβ := hlv0) (hp := hp2) hμw0 hp1
    (linearForm_isHomogeneous b) (linearForm_isHomogeneous a)
  let e : localRingAt (c • w) ≃+* localRingAt w :=
    RingEquiv.ofRingHom (rescale (c • w) w (linearForm a) (linearForm b) hμw0 hp1).toRingHom
      (rescale w (c • w) (linearForm b) (linearForm a) hlv0 hp2).toRingHom
      (congrArg AlgHom.toRingHom hΦΨ) (congrArg AlgHom.toRingHom hΨΦ)
  have h1 := map_span_le (hβ := hμw0) (hp := hp1) f d hd (linearForm_isHomogeneous b)
  have h2 := map_span_le (hβ := hlv0) (hp := hp2) f d hd (linearForm_isHomogeneous a)
  refine (length_quotient_eq_of_ringEquiv e _ _ (le_antisymm h1 ?_)).symm
  have hid : (e : localRingAt (c • w) →+* localRingAt w).comp
      (rescale w (c • w) (linearForm b) (linearForm a) hlv0 hp2).toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom hΦΨ
  calc _ = Ideal.map ((e : localRingAt (c • w) →+* localRingAt w).comp
          (rescale w (c • w) (linearForm b) (linearForm a) hlv0 hp2).toRingHom) _ := by
        rw [hid, Ideal.map_id]
    _ = _ := (Ideal.map_map _ _).symm
    _ ≤ _ := Ideal.map_mono h2

end MathlibExt.AlgebraicGeometry.Bezout
