/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.LambdaIntegralTypeKEpsilon
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# From `O' ⊗ M` to modular forms, for the λ-integral forms `M` of type `(k, ε)`

For a ring `O'` over `O` with a map `φ : O' → ℂ` over `O`,
`MetaMathlibExt.DeligneSerre67.tensorToForm` sends `x ⊗ f ↦ φ(x) f`. It lands in the forms of
type `(k, ε)` with coefficients in `φ(O')`, and intertwines base changes of operators; for `N ≠ 0`,
`O` a principal ideal domain and `φ` injective, it is injective
(`MetaMathlibExt.DeligneSerre67.tensorToForm_injective`). A nonzero form with
coefficients in a discrete valuation ring `R ⊆ ℂ` has a multiple with coefficients in `R`, not all
in its maximal ideal (`MetaMathlibExt.DeligneSerre67.exists_smul_not_inMax`).
-/

@[expose] public section

set_option autoImplicit false

open CongruenceSubgroup ModularFormClass Matrix

namespace MetaMathlibExt.DeligneSerre67

/-- Let `ιK : K →+* ℂ` be a ring homomorphism from a field. If finitely many vectors
`v i : Fin m → K` are linearly independent over `K`, their images `ιK ∘ v i` are linearly
independent over `ℂ`. -/
theorem linearIndependent_map_complex {K : Type*} [Field K] (ιK : K →+* ℂ) {ι : Type*} [Finite ι]
    {m : ℕ} {v : ι → Fin m → K} (hv : LinearIndependent K v) :
    LinearIndependent ℂ (fun i => ιK ∘ v i) := by
  classical
  have := Fintype.ofFinite ι
  let C : Matrix (Fin m) ι K := fun n i => v i n
  have hinj : (Matrix.mulVecLin C).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h := Fintype.linearIndependent_iff.mp hv c (by
      ext n
      have := congrFun hc n
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simpa [C, Finset.sum_apply, mul_comm] using this)
    exact funext h
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hGC : LinearMap.toMatrix' G * C = 1 := by
    have := congrArg LinearMap.toMatrix' hG
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
    rwa [show LinearMap.toMatrix' C.mulVecLin = C from LinearMap.toMatrix'_toLin' C] at this
  have hGC' : (LinearMap.toMatrix' G).map ιK * C.map ιK = 1 := by
    rw [← Matrix.map_mul, hGC, Matrix.map_one _ ιK.map_zero ιK.map_one]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hCg : C.map ιK *ᵥ g = 0 := by
    ext n
    have := congrFun hg n
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have : g = ((LinearMap.toMatrix' G).map ιK * C.map ιK) *ᵥ g := by rw [hGC', Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hCg, Matrix.mulVec_zero] at this
  exact fun i => congrFun this i

variable {O : Subring ℂ} {N : ℕ} {k : ℤ} {ε : DirichletCharacter ℂ N}

/-- The `ℂ`-linear map sending a modular form `f` on `Γ₁(N)` of weight `k` to its first `m`
`q`-coefficients, `n ↦ qCoeff f n` for `n < m`. -/
noncomputable def qCoeffLin (N : ℕ) (k : ℤ) (m : ℕ) :
    ModularForm (Gamma1 N) k →ₗ[ℂ] (Fin m → ℂ) where
  toFun f n := qCoeff f n
  map_add' f g := funext fun n => DeligneSerre67.qCoeff_add f g n
  map_smul' c f := funext fun n => qCoeff_smul c f n

/-- Let `O ⊆ ℂ` be a subring and `N ≠ 0`. For a basis `b`, indexed by a finite type, of the
`O`-module of modular forms on `Γ₁(N)` of weight `k` and nebentypus `ε` with `q`-coefficients in
`O`, the forms `b i` are linearly independent over `ℂ`. -/
theorem linearIndependent_complex_of_basis [NeZero N] {ι : Type*} [Finite ι]
    (b : Module.Basis ι O (lambdaIntegral O N k ε)) :
    LinearIndependent ℂ (fun i => (b i : ModularForm (Gamma1 N) k)) := by
  classical
  let K := FractionRing O
  have h1 : LinearIndependent O (fun i => coeffMap O N k ε (b i)) :=
    b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr coeffMap_injective)
  let toK := (Algebra.linearMap O K).compLeft (Fin ((k * ((Gamma1 N).index : ℤ)).toNat / 12 + 1))
  have htoK : Function.Injective toK := fun x y h => funext fun n =>
    IsFractionRing.injective O K (congrFun h n)
  have h2 : LinearIndependent O (fun i => toK (coeffMap O N k ε (b i))) :=
    h1.map' toK (LinearMap.ker_eq_bot.mpr htoK)
  have h3 : LinearIndependent K (fun i => toK (coeffMap O N k ε (b i))) :=
    (LinearIndependent.iff_fractionRing O K).mp h2
  let ιK : K →+* ℂ := IsFractionRing.lift (g := O.subtype) O.subtype_injective
  have h4 := linearIndependent_map_complex ιK h3
  refine LinearIndependent.of_comp (qCoeffLin N k ((k * ((Gamma1 N).index : ℤ)).toNat / 12 + 1)) ?_
  convert h4 using 1
  funext i
  funext n
  simp only [Function.comp_apply, qCoeffLin, LinearMap.coe_mk, AddHom.coe_mk, toK,
    LinearMap.compLeft_apply, Algebra.linearMap_apply, ιK]
  rw [IsFractionRing.lift_algebraMap]
  rfl

open TensorProduct

variable {O' : Type*} [CommRing O'] [Algebra O O'] (φ : O' →+* ℂ)

variable (O N k ε) in
/-- For a subring `O ⊆ ℂ`, an `O`-algebra `O'` and a ring homomorphism `φ : O' →+* ℂ` with
`φ(o) = o` for `o ∈ O`, the `O`-linear map `O' ⊗_O M → M_k(Γ₁(N))`, `x ⊗ f ↦ φ(x) f`, where `M`
is the `O`-module of modular forms on `Γ₁(N)` of weight `k` and nebentypus `ε` with
`q`-coefficients in `O`. -/
noncomputable def tensorToForm (hφ : ∀ o : O, φ (algebraMap O O' o) = o) :
    O' ⊗[O] lambdaIntegral O N k ε →ₗ[O] ModularForm (Gamma1 N) k :=
  TensorProduct.lift (LinearMap.mk₂ O (fun (x : O') (f : lambdaIntegral O N k ε) =>
    φ x • (f : ModularForm (Gamma1 N) k))
    (fun x y f => by rw [map_add, add_smul])
    (fun c x f => by
      rw [Algebra.smul_def, map_mul, hφ, mul_smul]
      rfl)
    (fun x f g => by rw [Submodule.coe_add, smul_add])
    (fun c x f => by
      rw [Submodule.coe_smul, smul_comm]))

/-- `tensorToForm` sends `x ⊗ f` to `φ(x) f`. -/
theorem tensorToForm_tmul (hφ : ∀ o : O, φ (algebraMap O O' o) = o) (x : O')
    (f : lambdaIntegral O N k ε) :
    tensorToForm O N k ε φ hφ (x ⊗ₜ f) = φ x • (f : ModularForm (Gamma1 N) k) := rfl

/-- `tensorToForm` is `φ`-semilinear for the `O'`-action: it sends `y • t` to
`φ(y) • tensorToForm t`. -/
theorem tensorToForm_smul (hφ : ∀ o : O, φ (algebraMap O O' o) = o) (y : O')
    (t : O' ⊗[O] lambdaIntegral O N k ε) :
    tensorToForm O N k ε φ hφ (y • t) = φ y • tensorToForm O N k ε φ hφ t := by
  induction t using TensorProduct.inductionOn with
  | tmul x f =>
    rw [TensorProduct.smul_tmul', tensorToForm_tmul, tensorToForm_tmul, smul_eq_mul, map_mul,
      mul_smul]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]

/-- If an `O`-linear endomorphism `L` of the forms with coefficients in `O` agrees with a
`ℂ`-linear endomorphism `T` of `M_k(Γ₁(N))` on them, then `tensorToForm` sends the base change
`L_{O'}(t)` to `T (tensorToForm t)`. -/
theorem tensorToForm_baseChange (hφ : ∀ o : O, φ (algebraMap O O' o) = o)
    (L : Module.End O (lambdaIntegral O N k ε))
    (T : ModularForm (Gamma1 N) k →ₗ[ℂ] ModularForm (Gamma1 N) k)
    (hL : ∀ f, (L f : ModularForm (Gamma1 N) k) = T f) (t : O' ⊗[O] lambdaIntegral O N k ε) :
    tensorToForm O N k ε φ hφ (L.baseChange O' t) = T (tensorToForm O N k ε φ hφ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x f => rw [LinearMap.baseChange_tmul, tensorToForm_tmul, tensorToForm_tmul, hL, map_smul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- Every value of `tensorToForm` has nebentypus `ε`. -/
theorem tensorToForm_hasNebentypus (hφ : ∀ o : O, φ (algebraMap O O' o) = o)
    (t : O' ⊗[O] lambdaIntegral O N k ε) :
    ModularForm.HasNebentypus ε (tensorToForm O N k ε φ hφ t) := by
  rw [← ModularForm.mem_typeSubmodule]
  induction t using TensorProduct.inductionOn with
  | tmul x f =>
    rw [tensorToForm_tmul]
    exact Submodule.smul_mem _ _ (ModularForm.mem_typeSubmodule.mpr
      (mem_lambdaIntegral.mp f.2).1)
  | add s t hs ht => rw [map_add]; exact Submodule.add_mem _ hs ht

/-- Every `q`-coefficient of a value of `tensorToForm` lies in the image of `φ`. -/
theorem qCoeff_tensorToForm_mem (hφ : ∀ o : O, φ (algebraMap O O' o) = o)
    (t : O' ⊗[O] lambdaIntegral O N k ε) (n : ℕ) :
    qCoeff (tensorToForm O N k ε φ hφ t) n ∈ φ.range := by
  induction t using TensorProduct.inductionOn with
  | tmul x f =>
    rw [tensorToForm_tmul, qCoeff_smul]
    obtain ⟨o, ho⟩ : ∃ o : O, (o : ℂ) = qCoeff f n := ⟨⟨_, (mem_lambdaIntegral.mp f.2).2 n⟩, rfl⟩
    rw [← ho, ← hφ o, ← map_mul]
    exact ⟨_, rfl⟩
  | add s t hs ht => rw [map_add, DeligneSerre67.qCoeff_add]; exact Subring.add_mem _ hs ht

/-- For `N ≠ 0`, `O` a principal ideal domain and `φ` injective, `tensorToForm` is injective. -/
theorem tensorToForm_injective [NeZero N] [IsDomain O] [IsPrincipalIdealRing O]
    (hφ : ∀ o : O, φ (algebraMap O O' o) = o) (hinj : Function.Injective φ) :
    Function.Injective (tensorToForm O N k ε φ hφ) := by
  classical
  have := Module.Finite.of_injective (coeffMap O N k ε) coeffMap_injective
  have := free_lambdaIntegral (O := O) (N := N) (k := k) (ε := ε)
  let b := Module.Free.chooseBasis O (lambdaIntegral O N k ε)
  let b' := Algebra.TensorProduct.basis O' b
  have hli := linearIndependent_complex_of_basis b
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  have hsum : tensorToForm O N k ε φ hφ t =
      ∑ i, φ (b'.repr t i) • (b i : ModularForm (Gamma1 N) k) := by
    conv_lhs => rw [← b'.sum_repr t]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensorToForm_smul, Algebra.TensorProduct.basis_apply, tensorToForm_tmul, map_one,
      one_smul]
  rw [hsum] at ht
  have h0 := Fintype.linearIndependent_iff.mp hli _ ht
  rw [← b'.sum_repr t]
  exact Finset.sum_eq_zero fun i _ => by rw [hinj ((h0 i).trans φ.map_zero.symm), zero_smul]

/-- The `q`-coefficients of a difference of modular forms on `Γ₁(N)` are the differences of their
`q`-coefficients. -/
theorem qCoeff_sub (f g : ModularForm (Gamma1 N) k) (n : ℕ) :
    qCoeff ⇑(f - g) n = qCoeff f n - qCoeff g n := by
  simp only [qCoeff, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods_Gamma1 N) f g, map_sub]

/-- Let `R ⊆ ℂ` be a discrete valuation ring and `g ≠ 0` a modular form on `Γ₁(N)` of weight `k`
with every `q`-coefficient in `R`. Then there is `c ≠ 0` in `ℂ` such that every `q`-coefficient of
`c • g` lies in `R` and some `q`-coefficient of `c • g` is not in the maximal ideal of `R`. -/
theorem exists_smul_not_inMax {R : Subring ℂ} [IsDiscreteValuationRing R]
    {g : ModularForm (Gamma1 N) k} (hg : g ≠ 0) (hR : ∀ n, qCoeff g n ∈ R) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ n, qCoeff ⇑(c • g) n ∈ R) ∧
      ∃ n, ¬CongruentForms.InMax R (qCoeff ⇑(c • g) n) := by
  classical
  obtain ⟨n₀, hn₀⟩ : ∃ n, qCoeff g n ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (ModularForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1 N)
      (PowerSeries.ext fun n => (h n).trans (qCoeff_zero n).symm))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hϖ0' : (ϖ : ℂ) ≠ 0 := fun h => hϖ0 (Subtype.ext h)
  have hx₀ : (⟨_, hR n₀⟩ : R) ≠ 0 := fun h => hn₀ (congrArg Subtype.val h)
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx₀ hϖ
  let P : ℕ → Prop := fun d => ∀ n, ∃ y : R, qCoeff g n = (ϖ : ℂ) ^ d * y
  have hbound : ∀ d, P d → d ≤ v := by
    intro d hd
    obtain ⟨y, hy⟩ := hd n₀
    have hdvd : ϖ ^ d ∣ ϖ ^ v := by
      refine (Associated.dvd_iff_dvd_right hv).mp ⟨y, Subtype.ext ?_⟩
      push_cast
      exact hy
    exact (pow_dvd_pow_iff hϖ0 hϖ.not_isUnit).mp hdvd
  have hP0 : P 0 := fun n => ⟨⟨_, hR n⟩, by simp⟩
  set d := Nat.findGreatest P v with hd
  have hPd : P d := Nat.findGreatest_spec (Nat.zero_le v) hP0
  have hPd1 : ¬P (d + 1) := by
    by_cases h : d + 1 ≤ v
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self d) h
    · exact fun h' => h (hbound _ h')
  choose y hy using hPd
  refine ⟨((ϖ : ℂ) ^ d)⁻¹, inv_ne_zero (pow_ne_zero _ hϖ0'), fun n => ?_, ?_⟩
  · rw [qCoeff_smul, hy n, inv_mul_cancel_left₀ (pow_ne_zero _ hϖ0')]
    exact (y n).2
  · by_contra h
    push Not at h
    apply hPd1
    intro n
    obtain ⟨z, hz, hzn⟩ := h n
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ,
      Ideal.mem_span_singleton] at hz
    obtain ⟨w, rfl⟩ := hz
    refine ⟨w, ?_⟩
    rw [qCoeff_smul, hy n, inv_mul_cancel_left₀ (pow_ne_zero _ hϖ0')] at hzn
    rw [hy n, ← hzn]
    push_cast
    ring

end MetaMathlibExt.DeligneSerre67
