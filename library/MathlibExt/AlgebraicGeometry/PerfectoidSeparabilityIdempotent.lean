/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidUntiltingMaps
public import MathlibExt.RingTheory.Perfectoid.AlmostIdempotent
public import MathlibExt.RingTheory.Perfectoid.PerfectEtale
public import MathlibExt.RingTheory.Perfectoid.PerfectTorsionQuotient

/-!
# Idempotents of a tensor square of perfectoid rings

Let `P ⟶ Q` be a map of affine untilts, with rings `R → S`. The product of an idempotent of
`S ⊗[R] S` with the sharp of a uniformizer of the integral tilt of `Q` is a sum of tensors of
power-bounded elements of `S`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSeparabilityIdempotent.Internal

open CategoryTheory WittVector TensorProduct
open MathlibExt.RingTheory.CompleteHuberPairModels MathlibExt.RingTheory.Perfectoid
open MathlibExt.RingTheory.CompleteHuberPairModels.Internal
open WittUntilt.Internal PerfectTorsionQuotient.Internal
open IntegralTiltModels AffineUntiltingGeometry PerfectoidIntegralTilt.Internal
open PerfectoidUntiltModel.Internal PerfectoidUntiltingMaps.Internal

universe u

variable {p : ℕ} [hp : Fact p.Prime]

section Lift

variable {Y : AffineUntilting p} (G : Frame Y) {A : Type*} [CommRing A]
  (g : IntegralRing p Y.pair →+* A) {ξ' : WittVector p A}

/-- A homomorphism from the integral tilt to a ring induces a homomorphism from the power-bounded
elements to the quotient of the Witt vectors by the image of the distinguished element. -/
private def integralLift (h : WittVector.map g G.ξ = ξ') : Y.pair.powerbounded →+* Untilt ξ' :=
  RingHom.liftOfSurjective (fontaineTheta Y.pair.powerbounded p)
    (surjective_fontaineTheta Y.pair.frobenius_surjective)
    ⟨(Untilt.mk ξ').comp (WittVector.map g), fun x hx ↦ by
      obtain ⟨w, rfl⟩ := G.dvd_of_theta_eq_zero hx
      rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, h, Untilt.mk_eq_zero_iff]
      exact dvd_mul_right _ _⟩

private theorem integralLift_theta (h : WittVector.map g G.ξ = ξ')
    (w : WittVector p (IntegralRing p Y.pair)) :
    integralLift G g h (fontaineTheta Y.pair.powerbounded p w) =
      Untilt.mk ξ' (WittVector.map g w) :=
  RingHom.liftOfSurjective_comp_apply ..

private theorem integralLift_untilt (h : WittVector.map g G.ξ = ξ') (a : IntegralRing p Y.pair) :
    integralLift G g h (PreTilt.untilt a) = Untilt.mk ξ' (teichmuller p (g a)) := by
  rw [← fontaineTheta_teichmuller, integralLift_theta, map_teichmuller]

end Lift

/-- By `Ideal.Quotient.eq_zero_iff_dvd`, some ring map has the multiples of `a` as its kernel. -/
theorem exists_quotient_by {T : Type u} [CommRing T] (a : T) :
    ∃ (T' : Type u) (_ : CommRing T') (q : T →+* T'), ∀ t, q t = 0 ↔ a ∣ t :=
  ⟨T ⧸ Ideal.span {a}, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.eq_zero_iff_dvd a⟩

private theorem nontrivial_integralRing (P : PerfectoidPair p) [IntegralInput p P] :
    Nontrivial (IntegralRing p P) :=
  CharP.nontrivial_of_char_ne_one (R := IntegralRing p P) (v := p) hp.out.ne_one

variable {P Q : AffineUntilting p} (f : P ⟶ Q) (F : Frame Q)

/-- The sharp of `ϖ` times an idempotent is a sum of tensors of power-bounded elements. -/
theorem exists_integral_multiple [Algebra Q.pair.ring P.pair.ring]
    (hf : algebraMap Q.pair.ring P.pair.ring = f.original.hom)
    (e : P.pair.ring ⊗[Q.pair.ring] P.pair.ring) (he : e * e = e) :
    ∃ s : Finset (P.pair.powerbounded × P.pair.powerbounded),
      ((sharp p P.pair (F.map f).ϖ) ⊗ₜ[Q.pair.ring] 1 * e :
        P.pair.ring ⊗[Q.pair.ring] P.pair.ring) =
          ∑ x ∈ s, (x.1 : P.pair.ring) ⊗ₜ[Q.pair.ring] (x.2 : P.pair.ring) := by
  classical
  let G := F.map f
  let := f.integral.toAlgebra
  let := (powerboundedMap f.original).toAlgebra
  -- the tensor square of the integral tilts and its quotient by torsion
  let S₀ := IntegralRing p P.pair
  let A₀ := S₀ ⊗[IntegralRing p Q.pair] S₀
  let μ : A₀ →+* S₀ := (Algebra.TensorProduct.lmul' (IntegralRing p Q.pair) (S := S₀)).toRingHom
  have hS₀ : Nontrivial S₀ := nontrivial_integralRing P.pair
  have hA₀ : Nontrivial A₀ := μ.domain_nontrivial
  have : CharP A₀ p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
    rw [← map_natCast (algebraMap (IntegralRing p Q.pair) A₀), CharP.cast_eq_zero, map_zero]
  have : PerfectRing A₀ p := PerfectEtale.Internal.perfectRing_tensorProduct p
  let w : A₀ := G.ϖ ⊗ₜ 1
  have hμ : ∀ a b : S₀, μ (a ⊗ₜ b) = a * b := fun a b ↦ Algebra.TensorProduct.lmul'_apply_tmul a b
  have hw : ∀ n : ℕ, w ^ n ≠ 0 := by
    intro n hn
    have h1 := congrArg μ hn
    rw [map_pow, hμ, mul_one, map_zero] at h1
    have h2 : (1 : S₀) = 0 := eq_zero_of_mul_eq_zero (a := G.ϖ ^ n)
      (by rw [sharp_pow]; exact G.isUniformizer.isUnit.pow n) (by rw [h1, zero_mul])
    exact one_ne_zero h2
  let A₁ := A₀ ⧸ torsionIdeal w
  have hA₁ : Nontrivial A₁ := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun h ↦ ?_
    rw [Ideal.eq_top_iff_one, mem_torsionIdeal_iff] at h
    obtain ⟨n, hn⟩ := h
    exact hw n (by rwa [mul_one] at hn)
  have : CharP A₁ p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
    rw [← map_natCast (Ideal.Quotient.mk (torsionIdeal w)), CharP.cast_eq_zero, map_zero]
  have : PerfectRing A₁ p := perfectRing_quotient p w
  let a₁ : S₀ →+* A₁ :=
    (Ideal.Quotient.mk (torsionIdeal w)).comp Algebra.TensorProduct.includeLeftRingHom
  let a₂ : S₀ →+* A₁ := (Ideal.Quotient.mk (torsionIdeal w)).comp
    (Algebra.TensorProduct.includeRight : S₀ →ₐ[IntegralRing p Q.pair] A₀).toRingHom
  have hag : a₁.comp f.integral = a₂.comp f.integral := by
    refine RingHom.ext fun r ↦ congrArg (Ideal.Quotient.mk (torsionIdeal w)) ?_
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
  have hagW : (WittVector.map (p := p) a₁).comp (WittVector.map f.integral) =
      (WittVector.map a₂).comp (WittVector.map f.integral) := by
    rw [← WittVector.map_comp, ← WittVector.map_comp, hag]
  -- the distinguished element and the two homomorphisms to the untilt of the quotient
  let ξ₁ := WittVector.map a₁ G.ξ
  have h₂ : WittVector.map a₂ G.ξ = ξ₁ := (RingHom.congr_fun hagW F.ξ).symm
  let k₁ := integralLift G a₁ (rfl : WittVector.map a₁ G.ξ = ξ₁)
  let k₂ := integralLift G a₂ h₂
  have hk : k₁.comp (algebraMap Q.pair.powerbounded P.pair.powerbounded) =
      k₂.comp (algebraMap Q.pair.powerbounded P.pair.powerbounded) := by
    refine RingHom.ext fun r ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_fontaineTheta Q.pair.frobenius_surjective r
    change k₁ (powerboundedMap f.original _) = k₂ (powerboundedMap f.original _)
    rw [← fontaineTheta_map_integral]
    change integralLift G a₁ _ _ = integralLift G a₂ _ _
    rw [integralLift_theta, integralLift_theta]
    exact congrArg (Untilt.mk ξ₁) (RingHom.congr_fun hagW x)
  obtain ⟨H, hH⟩ := exists_tensor_lift k₁ k₂ hk
  let T := P.pair.powerbounded ⊗[Q.pair.powerbounded] P.pair.powerbounded
  let π : ℕ → T := fun n ↦ PreTilt.untilt (rt p G.ϖ n) ⊗ₜ 1
  have hπ : ∀ n, π (n + 1) ^ p = π n := by
    intro n
    change (PreTilt.untilt (rt p G.ϖ (n + 1)) ⊗ₜ 1 : T) ^ p = _
    rw [Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow, rt_succ_pow]
  let ϖ₁ : A₁ := a₁ G.ϖ
  have hϖ₁ : ϖ₁ ∈ nonZeroDivisors A₁ := mk_mem_nonZeroDivisors w
  have hξ₁ : ξ₁ = p + teichmuller p ϖ₁ ^ 2 * WittVector.map a₁ G.z := by
    change WittVector.map a₁ G.ξ = _
    rw [G.ξ_eq, map_add, map_mul, map_pow, map_natCast, map_teichmuller]
  have hHπ : ∀ n, H (π n) = Untilt.mk ξ₁ (teichmuller p (rt p ϖ₁ n)) := by
    intro n
    rw [hH, map_one, mul_one]
    change integralLift G a₁ _ _ = _
    rw [integralLift_untilt, map_rt]
  have hreg : ∀ b, H (π 0) * b = 0 → b = 0 := by
    intro b hb
    obtain ⟨z₀, hz₀⟩ := exists_eq_add_teichmuller_rt hξ₁ 0
    rw [hHπ] at hb
    exact eq_zero_of_mk_teichmuller_mul_eq_zero hϖ₁ hz₀ b hb
  have hdvd : ∀ b, H (π 0) ∣ b ^ p → H (π 1) ∣ b := by
    intro b hb
    rw [hHπ] at hb ⊢
    exact mk_rt_dvd_of_pow hξ₁ 1 (by rw [pow_one]; exact hb)
  -- the comparison modulo the uniformizer
  obtain ⟨T', _, q, hq⟩ := exists_quotient_by (π 0)
  have hpπ : π 0 ∣ (p : T) := by
    obtain ⟨c, hc⟩ := G.isUniformizer.sq_dvd
    refine ⟨π 0 * (c ⊗ₜ 1), ?_⟩
    have h1 : (p : T) = (p : P.pair.powerbounded) ⊗ₜ 1 :=
      (map_natCast (Algebra.TensorProduct.includeLeftRingHom :
        P.pair.powerbounded →+* T) p).symm
    change _ = (PreTilt.untilt G.ϖ ⊗ₜ 1 : T) * ((PreTilt.untilt G.ϖ ⊗ₜ 1 : T) * (c ⊗ₜ 1))
    rw [h1, hc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      one_mul, ← mul_assoc, sq]
  have hlift : ∀ (j : P.pair.powerbounded →+* T), ∃ θ : S₀ →+* T',
      ∀ a, θ a = q (j (PreTilt.untilt a)) := by
    intro j
    refine ⟨(Ideal.Quotient.lift (Ideal.span {(p : P.pair.powerbounded)}) (q.comp j)
      fun x hx ↦ ?_).comp (PreTilt.coeff 0), fun a ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [RingHom.comp_apply, map_mul, map_natCast, hq]
      exact hpπ.mul_right _
    · rw [RingHom.comp_apply, ← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.lift_mk]
      rfl
  obtain ⟨θ₁, hθ₁⟩ := hlift Algebra.TensorProduct.includeLeftRingHom
  obtain ⟨θ₂, hθ₂⟩ := hlift (Algebra.TensorProduct.includeRight :
    P.pair.powerbounded →ₐ[Q.pair.powerbounded] T).toRingHom
  have hθ : θ₁.comp (algebraMap (IntegralRing p Q.pair) S₀) =
      θ₂.comp (algebraMap (IntegralRing p Q.pair) S₀) := by
    refine RingHom.ext fun r ↦ ?_
    change θ₁ (f.integral r) = θ₂ (f.integral r)
    rw [hθ₁, hθ₂, untilt_integral]
    exact congrArg q (Algebra.TensorProduct.tmul_one_eq_one_tmul (PreTilt.untilt r))
  obtain ⟨Θ, hΘ⟩ := exists_tensor_lift (R := IntegralRing p Q.pair) (S₁ := S₀) (S₂ := S₀)
    (B := T') θ₁ θ₂ hθ
  have hcompare : ∀ t : T, ∃ (x : A₀) (W : WittVector p A₁), Θ x = q t ∧ H t = Untilt.mk ξ₁ W ∧
      W.coeff 0 = Ideal.Quotient.mk (torsionIdeal w) x := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ h1 h2 =>
      obtain ⟨x₁, W₁, h11, h12, h13⟩ := h1
      obtain ⟨x₂, W₂, h21, h22, h23⟩ := h2
      refine ⟨x₁ + x₂, W₁ + W₂, by rw [map_add, map_add, h11, h21],
        by rw [map_add, map_add, h12, h22], ?_⟩
      change constantCoeff (W₁ + W₂) = _
      rw [map_add, map_add]
      exact congrArg₂ _ h13 h23
    | tmul a b =>
      obtain ⟨u, rfl⟩ := surjective_fontaineTheta P.pair.frobenius_surjective a
      obtain ⟨v, rfl⟩ := surjective_fontaineTheta P.pair.frobenius_surjective b
      refine ⟨u.coeff 0 ⊗ₜ v.coeff 0, WittVector.map a₁ u * WittVector.map a₂ v, ?_, ?_, ?_⟩
      · obtain ⟨u', hu'⟩ := exists_eq_teichmuller_add u
        obtain ⟨v', hv'⟩ := exists_eq_teichmuller_add v
        have h1 : ∀ (j : P.pair.powerbounded →+* T) (u u' : WittVector p S₀),
            u = teichmuller p (u.coeff 0) + p * u' →
            q (j (fontaineTheta P.pair.powerbounded p u)) = q (j (PreTilt.untilt (u.coeff 0))) := by
          intro j u u' h
          have h2 : fontaineTheta P.pair.powerbounded p u = PreTilt.untilt (u.coeff 0) +
              p * fontaineTheta P.pair.powerbounded p u' := by
            conv_lhs => rw [h, map_add, map_mul, map_natCast, fontaineTheta_teichmuller]
          rw [h2, map_add, map_mul, map_natCast, map_add, map_mul, (hq _).mpr hpπ, zero_mul,
            add_zero]
        rw [hΘ, hθ₁, hθ₂, ← h1 _ u u' hu', ← h1 _ v v' hv', ← map_mul]
        congr 1
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
      · rw [hH, map_mul]
        exact congrArg₂ _ (integralLift_theta G a₁ rfl u) (integralLift_theta G a₂ h₂ v)
      · change constantCoeff (WittVector.map a₁ u * WittVector.map a₂ v) = _
        rw [map_mul]
        change (WittVector.map a₁ u).coeff 0 * (WittVector.map a₂ v).coeff 0 = _
        rw [map_coeff, map_coeff]
        change Ideal.Quotient.mk (torsionIdeal w) (u.coeff 0 ⊗ₜ 1) *
          Ideal.Quotient.mk (torsionIdeal w) (1 ⊗ₜ v.coeff 0) = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hinj : ∀ t, H (π 0) ∣ H t → ∀ k, π 0 ∣ π k * t := by
    intro t ht k
    obtain ⟨x, W, h1, h2, h3⟩ := hcompare t
    obtain ⟨z₀, hz₀⟩ := exists_eq_add_teichmuller_rt hξ₁ 0
    rw [h2, hHπ, mk_teichmuller_dvd_mk_iff hz₀, h3] at ht
    obtain ⟨y, hy⟩ := ht
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h4 : x - w * y ∈ torsionIdeal w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hy]
      exact sub_self _
    have h5 : (rt p G.ϖ k ⊗ₜ 1 : A₀) * (x - w * y) = 0 := by
      refine root_mul_eq_zero p (k := k) ?_ h4
      rw [Algebra.TensorProduct.tmul_pow, one_pow, rt_pow]
    have h6 := congrArg Θ h5
    have h7 : ∀ n, Θ (rt p G.ϖ n ⊗ₜ 1) = q (π n) := by
      intro n
      rw [hΘ, map_one, mul_one, hθ₁]
      rfl
    have h8 : Θ w = 0 := by
      have := h7 0
      rw [(hq _).mpr dvd_rfl] at this
      exact this
    rw [map_mul, map_sub, map_mul, h7, h8, zero_mul, sub_zero, h1, map_zero, ← map_mul, hq] at h6
    exact h6
  -- the map to the tensor square of the rings
  let R := Q.pair.ring
  let S := P.pair.ring
  let i₁ : P.pair.powerbounded →+* S ⊗[R] S :=
    Algebra.TensorProduct.includeLeftRingHom.comp P.pair.powerbounded.subtype
  let i₂ : P.pair.powerbounded →+* S ⊗[R] S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toRingHom.comp
      P.pair.powerbounded.subtype
  have hi : i₁.comp (algebraMap Q.pair.powerbounded P.pair.powerbounded) =
      i₂.comp (algebraMap Q.pair.powerbounded P.pair.powerbounded) := by
    refine RingHom.ext fun r ↦ ?_
    change (f.original.hom r) ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] (f.original.hom r)
    rw [← hf]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (r : R)
  obtain ⟨ι, hι⟩ := exists_tensor_lift i₁ i₂ hi
  have hι' : ∀ a b, ι (a ⊗ₜ b) = (a : S) ⊗ₜ[R] (b : S) := by
    intro a b
    rw [hι]
    change ((a : S) ⊗ₜ[R] (1 : S)) * ((1 : S) ⊗ₜ[R] (b : S)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hπu : IsUnit (ι (π 0)) := by
    rw [hι']
    exact (G.isUniformizer.isUnit.map
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] S))
  -- the uniformizer comes from the base, so that it may be moved between the factors
  have hbase : (1 : P.pair.powerbounded) ⊗ₜ[Q.pair.powerbounded] PreTilt.untilt G.ϖ = π 0 := by
    have h1 : (PreTilt.untilt G.ϖ : P.pair.powerbounded) =
        algebraMap Q.pair.powerbounded P.pair.powerbounded (PreTilt.untilt F.ϖ) :=
      untilt_integral f F.ϖ
    change _ = (PreTilt.untilt G.ϖ : P.pair.powerbounded) ⊗ₜ[Q.pair.powerbounded] 1
    rw [h1]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul _).symm
  have hden : ∀ x : S ⊗[R] S, ∃ (n : ℕ) (t : T), ι t = ι (π 0) ^ n * x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨n, t, ht⟩ := hx
      obtain ⟨m, u, hu⟩ := hy
      refine ⟨n + m, π 0 ^ m * t + π 0 ^ n * u, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ht, hu]
      ring
    | tmul a b =>
      obtain ⟨n, hn⟩ := HuberPair.exists_pow_mul_mem_powerbounded G.isUniformizer.nilpotent a
      obtain ⟨m, hm⟩ := HuberPair.exists_pow_mul_mem_powerbounded G.isUniformizer.nilpotent b
      refine ⟨n + m, (⟨_, hn⟩ : P.pair.powerbounded) ⊗ₜ (⟨_, hm⟩ : P.pair.powerbounded), ?_⟩
      have h1 : ι (π 0) = (1 : S) ⊗ₜ[R] (sharp p P.pair G.ϖ) := by
        rw [← hbase, hι']
        rfl
      have h2 : ι (π 0) = (sharp p P.pair G.ϖ) ⊗ₜ[R] (1 : S) := hι' _ _
      rw [hι', pow_add]
      nth_rewrite 1 [h2]
      rw [h1, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have htors : ∀ t : T, ι t = 0 → ∃ N : ℕ, π 0 ^ N * t = 0 := by
    let loc : T →+* Localization.Away (π 0) := algebraMap T _
    have hloc : IsUnit (loc (π 0)) := IsLocalization.Away.algebraMap_isUnit (π 0)
    have := G.isLocalization
    let l₁ : P.pair.powerbounded →+* Localization.Away (π 0) :=
      loc.comp Algebra.TensorProduct.includeLeftRingHom
    let l₂ : P.pair.powerbounded →+* Localization.Away (π 0) := loc.comp
      (Algebra.TensorProduct.includeRight : P.pair.powerbounded →ₐ[Q.pair.powerbounded] T).toRingHom
    have hl₁ : IsUnit (l₁ (PreTilt.untilt G.ϖ)) := hloc
    have hl₂ : IsUnit (l₂ (PreTilt.untilt G.ϖ)) := by
      change IsUnit (loc ((1 : P.pair.powerbounded) ⊗ₜ PreTilt.untilt G.ϖ))
      rw [hbase]
      exact hloc
    let j₁ : S →+* Localization.Away (π 0) :=
      IsLocalization.Away.lift (PreTilt.untilt G.ϖ : P.pair.powerbounded) hl₁
    let j₂ : S →+* Localization.Away (π 0) :=
      IsLocalization.Away.lift (PreTilt.untilt G.ϖ : P.pair.powerbounded) hl₂
    have hj₁ : ∀ a : P.pair.powerbounded, j₁ (a : S) = loc (a ⊗ₜ 1) := fun a ↦
      IsLocalization.Away.lift_eq (S := S) _ hl₁ a
    have hj₂ : ∀ b : P.pair.powerbounded, j₂ (b : S) = loc (1 ⊗ₜ b) := fun b ↦
      IsLocalization.Away.lift_eq (S := S) _ hl₂ b
    have hj : j₁.comp (algebraMap R S) = j₂.comp (algebraMap R S) := by
      refine HuberPair.ringHom_ext_of_powerbounded (C := Q.pair.toHuberPair) fun r hr ↦ ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, hf]
      have h1 := hj₁ (powerboundedMap f.original ⟨r, hr⟩)
      have h2 := hj₂ (powerboundedMap f.original ⟨r, hr⟩)
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg loc (Algebra.TensorProduct.tmul_one_eq_one_tmul
        (⟨r, hr⟩ : Q.pair.powerbounded))
    obtain ⟨J, hJ⟩ := exists_tensor_lift j₁ j₂ hj
    have hJι : J.comp ι = loc := by
      refine Algebra.TensorProduct.ringHom_ext (RingHom.ext fun a ↦ ?_) (RingHom.ext fun b ↦ ?_)
      · change J (ι (a ⊗ₜ 1)) = loc (a ⊗ₜ 1)
        rw [hι', hJ, hj₁, OneMemClass.coe_one, map_one, mul_one]
      · change J (ι (1 ⊗ₜ b)) = loc (1 ⊗ₜ b)
        rw [hι', hJ, hj₂, OneMemClass.coe_one, map_one, one_mul]
    intro t ht
    have h1 : loc t = 0 := by rw [← hJι, RingHom.comp_apply, ht, map_zero]
    obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (π 0)) _ t).mp h1
    exact ⟨N, hN⟩
  -- conclusion
  obtain ⟨M, t, ht⟩ := hden e
  obtain ⟨N, hN⟩ := htors (t ^ 2 - π 0 ^ M * t) (by
    rw [map_sub, map_mul, map_pow, map_pow, ht, mul_pow, sq e, he]
    ring)
  obtain ⟨t', ht'⟩ :=
    AlmostIdempotent.Internal.exists_eq_of_idempotent hp.out H π hπ hreg hinj hdvd hN
  have hfin : (sharp p P.pair G.ϖ) ⊗ₜ[R] (1 : S) * e = ι t' := by
    have h1 := congrArg ι ht'
    rw [map_mul, map_mul, map_pow, ht, mul_left_comm] at h1
    have h2 := (hπu.pow M).mul_left_cancel h1
    rw [← h2, hι']
    rfl
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t'
  refine ⟨s, hfin.trans ?_⟩
  rw [hs, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ hι' _ _

end MathlibExt.AlgebraicGeometry.PerfectoidSeparabilityIdempotent.Internal
