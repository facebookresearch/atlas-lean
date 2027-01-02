/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
public import MathlibExt.RingTheory.BoundedPrisms
import MathlibExt.AlgebraicGeometry.DirectSummandPerfectDelta
import MathlibExt.AlgebraicGeometry.DirectSummandTelescope
import MathlibExt.RingTheory.AdicCompletion.LocalRing
import MathlibExt.RingTheory.AdicCompletion.RestrictScalars

/-!
# Two systems of roots over a perfect prism

Let `Q` be a prism with bijective Frobenius lift whose residue ring has no `p`-torsion, and let `g`
be an element of `Q`. Then `Q` maps to a prism with bijective Frobenius lift, flat over `Q` modulo
powers of `(p, I)`, that contains compatible systems `x` and `y` of `p`-power roots such that the
images of `x 0 - p` and `y 0 - g` form a weakly regular sequence in its residue ring. The quotient
of that residue ring by the sequence has no `p`-torsion and is flat and faithful over the residue
ring of `Q` modulo every power of `p`.

A ring that is adically complete for an ideal is derived complete for it.

Source: B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4, 2022,
Proposition 7.11).
-/

open CategoryTheory MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms
open scoped TensorProduct

noncomputable section

namespace DirectSummandAux.Internal.FreeRoots

universe u

private abbrev D := ℚ≥0 × ℚ≥0
private abbrev Poly (R : Type u) [CommRing R] := AddMonoidAlgebra R D

private abbrev X (R : Type u) [CommRing R] : Poly R := AddMonoidAlgebra.single (1, 0) 1
private abbrev Y (R : Type u) [CommRing R] : Poly R := AddMonoidAlgebra.single (0, 1) 1

private theorem roots (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] (e : D) :
    ∃ x : ℕ → Poly R, x 0 = AddMonoidAlgebra.single e 1 ∧ ∀ i, x (i + 1) ^ p = x i := by
  have hn : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let d (n : ℕ) : D := (e.1 / p ^ n, e.2 / p ^ n)
  refine ⟨fun n => AddMonoidAlgebra.single (d n) 1, ?_, fun i => ?_⟩
  · simp [d]
  · have h (q : ℚ≥0) : p • (q / (p : ℚ≥0) ^ (i + 1)) = q / (p : ℚ≥0) ^ i := by
      rw [nsmul_eq_mul, pow_succ]
      field_simp
    rw [AddMonoidAlgebra.single_pow, one_pow]
    change AddMonoidAlgebra.single (p • (e.1 / (p : ℚ≥0) ^ (i + 1), e.2 / (p : ℚ≥0) ^ (i + 1)))
      (1 : R) = _
    rw [Prod.smul_mk, h, h]

private theorem perfect_polynomial (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [DeltaRing p R] (hR : Function.Bijective (DeltaRing.frobenius p R)) :
    ∃ φ : Poly R →+* Poly R, Function.Bijective φ ∧
      (∀ x, (p : Poly R) ∣ φ x - x ^ p) ∧
      ∀ r, φ (algebraMap R (Poly R) r) = algebraMap R (Poly R) (DeltaRing.frobenius p R r) := by
  have hp := (Fact.out : p.Prime)
  have hn : (p : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let d : D →+ D := p • AddMonoidHom.id D
  let e : D →+ D := (AddMonoidHom.mulLeft (p : ℚ≥0)⁻¹).prodMap
    (AddMonoidHom.mulLeft (p : ℚ≥0)⁻¹)
  have hed (x : D) : e (d x) = x := by
    change ((p : ℚ≥0)⁻¹ * (p • x.1), (p : ℚ≥0)⁻¹ * (p • x.2)) = x
    rw [nsmul_eq_mul, nsmul_eq_mul, inv_mul_cancel_left₀ hn, inv_mul_cancel_left₀ hn]
  have hde (x : D) : d (e x) = x := by
    change p • ((p : ℚ≥0)⁻¹ * x.1, (p : ℚ≥0)⁻¹ * x.2) = x
    rw [Prod.smul_mk, nsmul_eq_mul, nsmul_eq_mul, mul_inv_cancel_left₀ hn,
      mul_inv_cancel_left₀ hn]
  let F := RingEquiv.ofBijective (DeltaRing.frobenius p R) hR
  let lift (u : D →+ D) (v : R ≃+* R) := (AddMonoidAlgebra.mapDomainRingHom R u).comp
    (AddMonoidAlgebra.mapRingHom D v.toRingHom)
  have single (u : D →+ D) (v : R ≃+* R) (m : D) (r : R) :
      lift u v (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (u m) (v r) := by
    rw [show lift u v = _ from rfl, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  refine ⟨lift d F, Function.bijective_iff_has_inverse.mpr ⟨lift e F.symm, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | single m r => rw [single, single, hed, F.symm_apply_apply]
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | single m r => rw [single, single, hde, F.apply_symm_apply]
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp [hp.ne_zero]
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp a b
      refine ⟨x + y - a * b * c, ?_⟩
      rw [map_add]
      linear_combination hx + hy - hc
    | single m r =>
      rw [single, AddMonoidAlgebra.single_pow]
      change (p : Poly R) ∣ AddMonoidAlgebra.single (p • m) (DeltaRing.frobenius p R r) - _
      rw [← AddMonoidAlgebra.single_sub, DeltaRing.frobenius_sub_pow]
      exact ⟨AddMonoidAlgebra.single (p • m) (DeltaRing.delta p r), by
        rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, zero_add]⟩
  · intro r
    change lift d F (AddMonoidAlgebra.single 0 r) = AddMonoidAlgebra.single 0 (F r)
    rw [single, map_zero]

section Completion

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private theorem tmul_zero (I : Ideal R) (hN : ∀ r ∈ I, ∀ y : N, r • y = 0)
    (x : M) (hx : x ∈ I • (⊤ : Submodule R M)) (y : N) : x ⊗ₜ[R] y = 0 := by
  refine Submodule.smul_induction_on (p := fun z => z ⊗ₜ[R] y = 0) hx ?_ ?_
  · intro r hr m _
    rw [TensorProduct.smul_tmul, hN r hr, TensorProduct.tmul_zero]
  · intro _ _ h₁ h₂
    rw [TensorProduct.add_tmul, h₁, h₂, add_zero]

private theorem tensor_completion (J : Ideal R) (hJ : J.FG) (M : Type u) [AddCommGroup M]
    [Module R M] (n : ℕ) (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) :
    Function.Bijective ((AdicCompletion.of J M).rTensor N) := by
  let U := J ^ n • (⊤ : Submodule R M)
  let C := AdicCompletion J M
  let j := AdicCompletion.of J M
  let e := AdicCompletion.eval J M n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have he : e ∘ₗ j = U.mkQ := LinearMap.ext (AdicCompletion.eval_of J M n)
    have hz' : U.mkQ.rTensor N z = 0 := by
      rw [← he, LinearMap.rTensor_comp, LinearMap.comp_apply, show j.rTensor N z = 0 from hz,
        map_zero]
    obtain ⟨w, rfl⟩ := (rTensor_exact N (LinearMap.exact_subtype_mkQ U) U.mkQ_surjective z).mp hz'
    clear hz hz'
    induction w using TensorProduct.inductionOn with
    | tmul x y => rw [LinearMap.rTensor_tmul]; exact tmul_zero _ hN x.val x.property y
    | add _ _ hx hy => rw [map_add, hx, hy, add_zero]
  · intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | tmul x y =>
      obtain ⟨m, hm⟩ := U.mkQ_surjective (e x)
      have hx : j m - x ∈ J ^ n • (⊤ : Submodule R C) := by
        rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := M) hJ, LinearMap.mem_ker, map_sub,
          sub_eq_zero, AdicCompletion.eval_of]
        exact hm
      refine ⟨m ⊗ₜ[R] y, ?_⟩
      rw [LinearMap.rTensor_tmul, ← sub_eq_zero, ← TensorProduct.sub_tmul]
      exact tmul_zero _ hN _ hx y

private theorem flat_of_completion (J : Ideal R) (hJ : J.FG) (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Flat R M] (C : Type u) [AddCommGroup C] [Module R C]
    (e : AdicCompletion J M ≃ₗ[R] C) : FlatModIdeal R J C := by
  let j := e.toLinearMap ∘ₗ AdicCompletion.of J M
  have h (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
      (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) : Function.Bijective (j.rTensor N) := by
    rw [show j = _ from rfl, LinearMap.rTensor_comp]
    exact (e.rTensor N).bijective.comp (tensor_completion J hJ M n hN)
  intro n N₁ N₂ _ _ _ _ i hi hN a b hab
  have hN₁ (r : R) (hr : r ∈ J ^ n) (y : N₁) : r • y = 0 := by
    apply hi
    rw [map_smul, hN r hr, map_zero]
  obtain ⟨x, rfl⟩ := (h n N₁ hN₁).2 a
  obtain ⟨y, rfl⟩ := (h n N₁ hN₁).2 b
  have he : i.lTensor C ∘ₗ j.rTensor N₁ = j.rTensor N₂ ∘ₗ i.lTensor M := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, he] at hab
  exact congrArg _ (Module.Flat.lTensor_preserves_injective_linearMap i hi ((h n N₂ hN).1 hab))

private theorem faithful_of_completion (J : Ideal R) (hJ : J.FG) (M : Type u) [AddCommGroup M]
    [Module R M] [Module.FaithfullyFlat R M] (C : Type u) [AddCommGroup C] [Module R C]
    (e : AdicCompletion J M ≃ₗ[R] C) : FaithfulModIdeal R J C := by
  intro n N _ _ hN ht
  have hinj := (e.rTensor N).injective.comp (tensor_completion J hJ M n hN).injective
  have : Subsingleton (M ⊗[R] N) := ⟨fun _ _ => hinj (ht.elim _ _)⟩
  exact Module.FaithfullyFlat.lTensor_reflects_triviality R M N

private theorem regular_completion (r : R) (M : Type u) [AddCommGroup M] [Module R M]
    (hr : IsSMulRegular M r) : IsSMulRegular (AdicCompletion (Ideal.span {r}) M) r := by
  let J := Ideal.span {r}
  have hJ : J.FG := Submodule.fg_span_singleton _
  intro x y h
  have hx : r • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact h
  apply sub_eq_zero.mp
  have : IsAdicComplete J (AdicCompletion J M) := AdicCompletion.isAdicComplete hJ
  apply IsHausdorff.haus' (I := J)
  intro n
  rw [SModEq.sub_mem, sub_zero, AdicCompletion.pow_smul_top_eq_ker_eval (M := M) hJ,
    LinearMap.mem_ker]
  let e := AdicCompletion.eval J M (n + 1)
  obtain ⟨z, hz⟩ := (J ^ (n + 1) • (⊤ : Submodule R M)).mkQ_surjective (e (x - y))
  have hm : r • z ∈ J ^ (n + 1) • (⊤ : Submodule R M) := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (J ^ (n + 1) • (⊤ : Submodule R M)).mkQ (r • z) = 0
    rw [map_smul, hz, ← map_smul, hx, map_zero]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨w, _, hw⟩ := hm
  rw [pow_succ', mul_smul] at hw
  have he : AdicCompletion.of J M z - (x - y) ∈ J ^ (n + 1) •
      (⊤ : Submodule R (AdicCompletion J M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := M) hJ, LinearMap.mem_ker,
      map_sub, sub_eq_zero, AdicCompletion.eval_of]
    exact hz
  have he' := Submodule.pow_smul_top_le J (AdicCompletion J M) (Nat.le_succ n) he
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := M) hJ, LinearMap.mem_ker, map_sub,
    sub_eq_zero, AdicCompletion.eval_of] at he'
  rw [← he']
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨w, Submodule.mem_top, hr hw⟩

end Completion

private theorem prism_radical (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p) :
    completionIdeal p Q.ideal ≤ Ring.jacobson Q.ring := by
  intro x hx
  apply Ring.mem_jacobson_iff.mpr
  intro y
  let z := -(x * y)
  have hz : z ∈ completionIdeal p Q.ideal := neg_mem (Ideal.mul_mem_right y _ hx)
  have h := (Telescope.completeAt_iff_bijective z Q.ring).mp (Q.complete z hz)
  obtain ⟨b, hb⟩ := h.2 (fun _ => 1)
  have he (n : ℕ) : b n - z * b (n + 1) = 1 := congrFun hb n
  have hs : (fun i => b (i + 1)) = b := h.1 (funext fun n => (he (n + 1)).trans (he n).symm)
  refine IsUnit.of_mul_eq_one (b 0) ?_
  have h₀ := he 0
  rw [show b (0 + 1) = b 0 from congrFun hs 0] at h₀
  unfold z at h₀
  linear_combination h₀

private theorem cartier_regular {A : Type u} [CommRing A] (d : A)
    (hd : IsCartierIdeal (Ideal.span {d})) : IsRegular d := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  let z := x - y
  have hz : d * z = 0 := by rw [show z = _ from rfl, mul_sub, sub_eq_zero]; exact h
  apply sub_eq_zero.mp
  let L := (LinearMap.mul A A z).ker
  by_contra hn
  have hL : L ≠ ⊤ := fun e => hn (by
    have : (1 : A) ∈ L := e.symm ▸ Submodule.mem_top
    change z * 1 = 0 at this
    simpa using this)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal L hL
  obtain ⟨f, hf, a, ha, he⟩ := hd ⟨m, hm.isPrime⟩
  let j := algebraMap A (Localization.Away f)
  have hdvd : j d ∣ a := Ideal.mem_span_singleton.mp (by
    rw [Ideal.map_span, Set.image_singleton] at he
    rw [show j = _ from rfl, he]
    exact Ideal.mem_span_singleton_self _)
  obtain ⟨w, hw⟩ := hdvd
  have hh : j z = j 0 := by
    rw [map_zero]
    apply ha.left.mul_left_eq_zero_iff.mp
    rw [hw, mul_right_comm, ← map_mul, hz, map_zero, zero_mul]
  obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f)
    (Localization.Away f)).mp hh
  apply hf
  apply hm.isPrime.mem_of_pow_mem n
  apply hle
  change z * f ^ n = 0
  rw [mul_comm]
  exact hn.trans (mul_zero _)

private theorem extend_continuous {A : Type u} [CommRing A] (J : Ideal A) (f : A →+* A)
    (d : ℕ) (hd : (J ^ d).map f ≤ J) :
    ∃ F : AdicCompletion J A →+* AdicCompletion J A,
      ∀ (n : ℕ) (x : AdicCompletion J A) (a : A),
        AdicCompletion.evalₐ J (d * n) x = Ideal.Quotient.mk _ a →
        AdicCompletion.evalₐ J n (F x) = Ideal.Quotient.mk _ (f a) := by
  have h (n : ℕ) : J ^ (d * n) ≤ (J ^ n).comap f := by
    rw [← Ideal.map_le_iff_le_comap, pow_mul, Ideal.map_pow]
    exact pow_le_pow_left' hd n
  let g (n : ℕ) := (Ideal.quotientMap (J ^ n) f (h n)).comp
    (AdicCompletion.evalₐ J (d * n)).toRingHom
  have hg (n : ℕ) (x : AdicCompletion J A) (a : A)
      (ha : AdicCompletion.evalₐ J (d * n) x = Ideal.Quotient.mk _ a) :
      g n x = Ideal.Quotient.mk _ (f a) := by
    change Ideal.quotientMap (J ^ n) f (h n) (AdicCompletion.evalₐ J (d * n) x) = _
    rw [ha]; rfl
  have compat {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (g n) = g m := by
    apply RingHom.ext
    intro x
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective J A x
    rw [RingHom.comp_apply, hg n _ _ (AdicCompletion.evalₐ_mk _ _ _),
      hg m _ _ (AdicCompletion.evalₐ_mk _ _ _)]
    change Ideal.Quotient.mk (J ^ m) (f (s (d * n))) = Ideal.Quotient.mk _ (f (s (d * m)))
    symm
    rw [Ideal.Quotient.eq, ← map_sub]
    apply (h m)
    have he := s.property (Nat.mul_le_mul_left d hmn)
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using he
  refine ⟨AdicCompletion.liftRingHom J g compat, fun n x a ha => ?_⟩
  rw [AdicCompletion.evalₐ_liftRingHom]
  exact hg n x a ha

private theorem completed_frobenius (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]
    (J : Ideal A) (hJ : J.FG) (hp : (p : A) ∈ J)
    (φ : A →+* A) (hφ : Function.Bijective φ) (hl : ∀ a, (p : A) ∣ φ a - a ^ p)
    (hsep : IsHausdorff (J.map (algebraMap A (AdicCompletion J A)))
      (AdicCompletion J A ⧸ Ideal.span {(p : AdicCompletion J A)})) :
    ∃ ψ : AdicCompletion J A →+* AdicCompletion J A, Function.Bijective ψ ∧
      (∀ a, (p : AdicCompletion J A) ∣ ψ a - a ^ p) ∧
      ∀ b, ψ (algebraMap A _ b) = algebraMap A _ (φ b) := by
  let C := AdicCompletion J A
  let j := algebraMap A C
  let e := RingEquiv.ofBijective φ hφ
  let g := e.symm.toRingHom
  have h₁ : (J ^ 1).map φ ≤ J := by
    rw [pow_one, Ideal.map_le_iff_le_comap]
    intro x hx
    change φ x ∈ J
    have hm := Ideal.mem_of_dvd _ (hl x) hp
    simpa using J.add_mem hm (Ideal.pow_mem_of_mem _ hx _ (Fact.out : p.Prime).pos)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, J ^ d ≤ J.comap g := by
    apply Ideal.exists_pow_le_of_le_radical_of_fg _ hJ
    intro x hx
    refine ⟨p, ?_⟩
    rw [Ideal.mem_comap, map_pow]
    have hm := Ideal.mem_of_dvd _ (hl (g x)) hp
    rw [show φ (g x) = x from e.apply_symm_apply x] at hm
    simpa using J.sub_mem hx hm
  let D := d + 1
  have hd' : (J ^ D).map g ≤ J := Ideal.map_le_iff_le_comap.mpr
    ((Ideal.pow_le_pow_right (Nat.le_succ d)).trans hd)
  obtain ⟨F, hF₀⟩ := extend_continuous J φ 1 h₁
  obtain ⟨G, hG⟩ := extend_continuous J g D hd'
  have hF (n : ℕ) (x : C) (a : A) (ha : AdicCompletion.evalₐ J n x = Ideal.Quotient.mk _ a) :
      AdicCompletion.evalₐ J n (F x) = Ideal.Quotient.mk _ (φ a) := by
    apply hF₀ n x a
    rw [one_mul]
    exact ha
  have compat (x : C) {m n : ℕ} (h : m ≤ n) (a : A)
      (ha : AdicCompletion.evalₐ J n x = Ideal.Quotient.mk _ a) :
      AdicCompletion.evalₐ J m x = Ideal.Quotient.mk _ a := by
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective J A x
    rw [AdicCompletion.evalₐ_mk, Ideal.Quotient.eq] at ha ⊢
    have he := s.property h
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at he
    simpa using (J ^ m).add_mem he (Ideal.pow_le_pow_right h ha)
  have hN (n : ℕ) : n ≤ D * n := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
  refine ⟨F, Function.bijective_iff_has_inverse.mpr ⟨G, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (D * n) x)
    rw [hG n _ _ (hF _ _ _ ha.symm), show g (φ a) = a from e.symm_apply_apply a]
    exact (compat x (hN n) a ha.symm).symm
  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (D * n) x)
    rw [hF n _ _ (hG _ _ _ ha.symm), show φ (g a) = a from e.apply_symm_apply a]
    exact (compat x (hN n) a ha.symm).symm
  · intro x
    let q := Ideal.Quotient.mk (Ideal.span {(p : C)})
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsHausdorff.haus' (I := J.map j)
    intro n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
    have he : AdicCompletion.evalₐ J n (F x - x ^ p - j (φ a - a ^ p)) = 0 := by
      rw [map_sub, map_sub, map_pow, hF _ _ _ ha.symm, ← ha,
        show AdicCompletion.evalₐ J n (j (φ a - a ^ p)) = _ from
          AdicCompletion.evalₐ_of J n (φ a - a ^ p), map_sub, map_pow, sub_self]
    have hmem : F x - x ^ p - j (φ a - a ^ p) ∈ (J.map j) ^ n := by
      rw [← Ideal.map_pow]
      have hf := AdicCompletion.factor_eval_eq_evalₐ J
        (F x - x ^ p - j (φ a - a ^ p)) (n := n) (le_of_eq (Ideal.mul_top _))
      have ht := hf.trans he
      have hh : AdicCompletion.eval J A n (F x - x ^ p - j (φ a - a ^ p)) = 0 := by
        obtain ⟨u, hu⟩ := (J ^ n • (⊤ : Submodule A A)).mkQ_surjective
          (AdicCompletion.eval J A n (F x - x ^ p - j (φ a - a ^ p)))
        rw [← hu, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ht
        rw [← hu, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul,
          Ideal.mul_top]
        exact ht
      have hk := LinearMap.mem_ker.mpr hh
      rw [← AdicCompletion.pow_smul_top_eq_ker_eval hJ, Ideal.smul_top_eq_map] at hk
      exact hk
    have hzero : q (j (φ a - a ^ p)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      simpa only [map_natCast] using map_dvd j (hl a)
    rw [SModEq.zero]
    change q (F x - x ^ p) ∈ _
    rw [← sub_zero (q _), ← hzero, ← map_sub]
    have hm := Submodule.smul_mem_smul hmem
      (show (1 : C ⧸ Ideal.span {(p : C)}) ∈ (⊤ : Submodule C _) from Submodule.mem_top)
    rwa [Algebra.smul_def, mul_one] at hm
  · intro b
    apply AdicCompletion.ext_evalₐ
    intro n
    exact (hF n _ b (AdicCompletion.evalₐ_of J n b)).trans
      (AdicCompletion.evalₐ_of J n (φ b)).symm

section Coordinates

variable {A B : Type u} [CommRing A] [CommRing B]

private theorem strict_pair (a b : A) (ha : IsRegular a) (hb : ∀ z, a ∣ b * z → a ∣ z)
    (K : Ideal A) (hK : K = Ideal.span {a} ⊔ Ideal.span {b}) (n : ℕ) (z : A)
    (hz : a * z ∈ K ^ (n + 1)) : z ∈ K ^ n := by
  let U := Ideal.span {a}
  let V := Ideal.span {b}
  have hV : V ≤ K := hK.symm ▸ le_sup_right
  have hpow (m : ℕ) : K ^ (m + 1) ≤ U * K ^ m ⊔ V ^ (m + 1) := by
    induction m with
    | zero => simpa only [zero_add, pow_one, pow_zero, mul_one] using hK.le
    | succ m ih =>
      calc
        K ^ (m + 1 + 1) = (U ⊔ V) * K ^ (m + 1) := by rw [pow_succ' K (m + 1), ← hK]
        _ ≤ U * K ^ (m + 1) ⊔ V ^ (m + 1 + 1) := by
          rw [Ideal.sup_mul]
          refine sup_le le_sup_left ((Ideal.mul_mono_right ih).trans ?_)
          rw [Ideal.mul_sup, mul_left_comm V U, pow_succ' V (m + 1)]
          have hle : V * K ^ m ≤ K ^ (m + 1) := by
            rw [pow_succ']
            exact Ideal.mul_mono_left hV
          exact sup_le_sup (Ideal.mul_mono_right hle) le_rfl
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp (hpow n hz)
  obtain ⟨w, hw, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hcancel (m : ℕ) (t : A) (ht : a ∣ b ^ m * t) : a ∣ t := by
    induction m with
    | zero => simpa using ht
    | succ m ih => rw [pow_succ', mul_assoc] at ht; exact ih (hb _ ht)
  obtain ⟨t, rfl⟩ := hcancel (n + 1) c ⟨z - w, by linear_combination he⟩
  have hz' : z = w + b ^ (n + 1) * t := ha.left (by
    change a * z = a * (w + b ^ (n + 1) * t)
    linear_combination -he)
  rw [hz']
  exact (K ^ n).add_mem hw ((K ^ n).mul_mem_right _ (Ideal.pow_le_pow_right (Nat.le_succ n)
    (Ideal.pow_mem_pow (hV (Ideal.mem_span_singleton_self _)) (n + 1))))

private theorem closed_coordinate (L : Ideal A) [IsAdicComplete L A] (a : A)
    (hs : ∀ (n : ℕ) (z : A), a * z ∈ L ^ (n + 1) → z ∈ L ^ n) :
    IsRegular a ∧ IsAdicComplete L (A ⧸ Ideal.span {a}) := by
  let I := Ideal.span {a}
  let q := Ideal.Quotient.mk I
  constructor
  · apply isLeftRegular_iff_isRegular.mp
    intro x y h
    apply (IsHausdorff.eq_iff_smodEq (I := L)).mpr
    intro n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    apply hs
    rw [mul_sub, show a * x = a * y from h, sub_self]
    exact Ideal.zero_mem _
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have happrox (m : ℕ) : ∃ c, x - a * c ∈ L ^ (m + 1) := by
      have h := SModEq.zero.mp (hz (m + 1))
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq,
        Ideal.mem_quotient_iff_mem_sup] at h
      obtain ⟨u, hu, v, hv, hev⟩ := Submodule.mem_sup.mp h
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hv
      exact ⟨c, by rwa [← hev, add_sub_cancel_right]⟩
    choose c h using happrox
    have hc : ∀ {m n}, m ≤ n → c m ≡ c n [SMOD (L ^ m • ⊤ : Submodule A A)] := by
      intro m n hmn
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      apply hs
      rw [mul_sub, ← sub_sub_sub_cancel_left (a * c n) (a * c m) x]
      exact (L ^ (m + 1)).sub_mem (Ideal.pow_le_pow_right (Nat.succ_le_succ hmn) (h n)) (h m)
    obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := L) (M := A) inferInstance hc
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b, (IsHausdorff.eq_iff_smodEq (I := L)).mpr fun n => ?_⟩
    have hbn := hb n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hbn ⊢
    convert (L ^ n).add_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (h n))
      ((L ^ n).mul_mem_left a hbn) using 1
    ring
  · apply AdicCompletion.of_surjective_iff.mp
    intro x
    obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective L
      (show Function.Surjective (Algebra.linearMap A (A ⧸ I)) from Ideal.Quotient.mk_surjective) x
    obtain ⟨z, rfl⟩ := AdicCompletion.of_surjective L A y
    exact ⟨_, (AdicCompletion.map_of _ _ _).symm⟩

private theorem coordinate (a b : A) (ha : IsRegular a) (hb : ∀ z, a ∣ b * z → a ∣ z)
    (K : Ideal A) (hK : K = Ideal.span {a} ⊔ Ideal.span {b}) (hfg : K.FG) :
    let C := AdicCompletion K A
    let j := algebraMap A C
    IsRegular (j a) ∧ IsAdicComplete (K.map j) (C ⧸ Ideal.span {j a}) := by
  let C := AdicCompletion K A
  let j := algebraMap A C
  let L := K.map j
  have : IsAdicComplete L C := AdicCompletion.isAdicComplete_self K hfg
  apply closed_coordinate L (j a)
  intro n z hz
  obtain ⟨x, y, hy, hxy⟩ := AdicCompletion.exists_eq_algebraMap_add K hfg (n + 1) z
  rw [Ideal.map_pow] at hy
  have he : j (a * x) ∈ L ^ (n + 1) := by
    rw [map_mul]
    have he := (L ^ (n + 1)).sub_mem hz ((L ^ (n + 1)).mul_mem_left (j a) hy)
    rwa [hxy, mul_add, add_sub_cancel_right] at he
  have hx : a * x ∈ K ^ (n + 1) := by
    rw [show L = K.map j from rfl, ← Ideal.map_pow, ← AdicCompletion.ker_evalₐ_eq_map_pow K hfg,
      RingHom.mem_ker, AdicCompletion.evalₐ_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at he
    exact he
  rw [hxy]
  apply (L ^ n).add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ n) hy)
  rw [show L = K.map j from rfl, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (strict_pair a b ha hb K hK n x hx)

private theorem regular_of_approximation (p : ℕ) (f : A →+* B) (hp : IsRegular (p : A))
    (hc : IsAdicComplete (Ideal.span {(p : B)}) B)
    (hi : ∀ n : ℕ, ∀ x, (p : B) ^ n ∣ f x → (p : A) ^ n ∣ x)
    (hs : ∀ n : ℕ, ∀ y, ∃ x, (p : B) ^ n ∣ y - f x) : IsRegular (p : B) := by
  have hzero (y : B) (hy : (p : B) * y = 0) : y = 0 := by
    apply IsHausdorff.haus' (I := Ideal.span {(p : B)})
    intro n
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨x, hx⟩ := hs (n + 1) y
    have hm : (p : A) ^ (n + 1) ∣ (p : A) * x := by
      apply hi
      rw [map_mul, map_natCast]
      have h := dvd_mul_of_dvd_right hx (p : B)
      rwa [mul_sub, hy, zero_sub, dvd_neg] at h
    rw [pow_succ', hp.left.dvd_cancel_left] at hm
    have hh := map_dvd f hm
    rw [map_pow, map_natCast] at hh
    exact (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.le_succ n)).trans hx)).mpr hh
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  exact sub_eq_zero.mp (hzero (x - y) (by rw [mul_sub, sub_eq_zero]; exact h))

private theorem residue_coordinates (p : ℕ) (d : A) (K : Ideal A)
    (hK : K = Ideal.span {(p : A)} ⊔ Ideal.span {d}) (hfg : K.FG)
    (π : A →+* B) (hs : Function.Surjective π) (hk : ∀ a, π a = 0 ↔ d ∣ a)
    (hp : IsRegular (p : B)) (I : Ideal (AdicCompletion K A))
    (hI : I = Ideal.span {algebraMap A (AdicCompletion K A) d})
    (hc : IsAdicComplete (K.map (algebraMap A (AdicCompletion K A))) (AdicCompletion K A ⧸ I)) :
    let C := AdicCompletion K A
    let j := algebraMap A C
    IsRegular (p : C ⧸ I) ∧ IsAdicComplete (Ideal.span {(p : C ⧸ I)}) (C ⧸ I) ∧
      ∃ k : B →+* C ⧸ I,
        (∀ z, (p : C ⧸ I) ∣ k z ↔ (p : B) ∣ z) ∧
        (∀ z : C ⧸ I, ∃ a, (p : C ⧸ I) ∣ z - k a) ∧
        ∀ a, k (π a) = Ideal.Quotient.mk I (j a) := by
  let C := AdicCompletion K A
  let j := algebraMap A C
  let q := Ideal.Quotient.mk I
  let L := K.map j
  have hd : π d = 0 := (hk _).mpr dvd_rfl
  have hjd : q (j d) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hI]
    exact Ideal.mem_span_singleton_self _
  have hKπ : K.map π = Ideal.span {(p : B)} := by
    rw [hK, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, hd, map_natCast, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
  have hLq : L.map q = Ideal.span {(p : C ⧸ I)} := by
    have he : L.map q = K.map (q.comp j) := Ideal.map_map j q
    have hu := congrArg (fun U : Ideal A => U.map (q.comp j)) hK
    rw [he, hu, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, show (q.comp j) d = 0 from hjd, map_natCast,
      Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
  have hcomp : IsAdicComplete (Ideal.span {(p : C ⧸ I)}) (C ⧸ I) := by
    rw [← hLq]
    exact (IsAdicComplete.map_algebraMap_iff L _ (S := C ⧸ I)).mpr hc
  have hg (a : A) (ha : a ∈ RingHom.ker π) : (q.comp j) a = 0 := by
    obtain ⟨w, rfl⟩ := (hk a).mp ha
    rw [RingHom.comp_apply, map_mul, map_mul, hjd, zero_mul]
  let k := (Ideal.Quotient.lift (RingHom.ker π) (q.comp j) hg).comp
    (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom
  have he (a : A) : k (π a) = q (j a) := by
    rw [show k = _ from rfl, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingHom.quotientKerEquivOfSurjective_symm_apply,
      Ideal.Quotient.lift_mk, RingHom.comp_apply]
  have hsurj (n : ℕ) (z : C ⧸ I) : ∃ a, (p : C ⧸ I) ^ n ∣ z - k a := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, y, hy, hxy⟩ := AdicCompletion.exists_eq_algebraMap_add K hfg n x
    rw [Ideal.map_pow] at hy
    refine ⟨π a, ?_⟩
    have hm := Ideal.mem_map_of_mem q hy
    rw [Ideal.map_pow, hLq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hm
    change (p : C ⧸ I) ^ n ∣ q x - k (π a)
    rwa [he, hxy, map_add, add_sub_cancel_left]
  have hstrict (n : ℕ) (z : B) (hz : (p : C ⧸ I) ^ n ∣ k z) : (p : B) ^ n ∣ z := by
    obtain ⟨a, rfl⟩ := hs z
    obtain ⟨w, hw⟩ := hz
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hm : j a - (p : C) ^ n * c ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (j a - (p : C) ^ n * c) = 0
      rw [map_sub, map_mul, map_pow, map_natCast, ← he, sub_eq_zero]
      exact hw
    rw [hI, Ideal.mem_span_singleton] at hm
    obtain ⟨b, hb⟩ := hm
    let e := AdicCompletion.evalₐ K n
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (e b)
    have hpn : (p : A ⧸ K ^ n) ^ n = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (K ^ n)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.pow_mem_pow
      rw [hK]
      exact (show Ideal.span {(p : A)} ≤ Ideal.span {(p : A)} ⊔ Ideal.span {d} from
        le_sup_left) (Ideal.mem_span_singleton_self _)
    have ha : a - d * t ∈ K ^ n := by
      apply Ideal.Quotient.eq.mp
      have heval := congrArg e hb
      rw [map_sub, map_mul, map_pow, map_natCast, hpn, zero_mul, sub_zero, map_mul, ← ht,
        show e (j a) = _ from AdicCompletion.evalₐ_algebraMap K n a,
        show e (j d) = _ from AdicCompletion.evalₐ_algebraMap K n d] at heval
      rw [map_mul]
      exact heval
    have hmem := Ideal.mem_map_of_mem π ha
    rwa [map_sub, map_mul, hd, zero_mul, sub_zero, Ideal.map_pow, hKπ,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  refine ⟨regular_of_approximation p k hp hcomp hstrict hsurj, hcomp, k, ?_, ?_, he⟩
  · intro z
    constructor
    · simpa only [pow_one] using hstrict 1 z
    · intro h
      simpa only [map_natCast] using map_dvd k h
  · intro z
    simpa only [pow_one] using hsurj 1 z

private theorem finsupp_dvd {ι : Type} (r : A) (w : ι →₀ A) (h : ∀ i, r ∣ w i) :
    ∃ u, w = r • u := by
  classical
  choose a ha using h
  let u := Finsupp.onFinset w.support (fun i => if i ∈ w.support then a i else 0)
    (by intro i hi; by_contra h; simp [h] at hi)
  refine ⟨u, Finsupp.ext fun i => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ w.support
  · simpa [u, Finsupp.mem_support_iff.mp hi] using ha i
  · simp [u, Finsupp.notMem_support_iff.mp hi]

private theorem polynomial_quotient (I : Ideal A) (d : A) (hd : I = Ideal.span {d}) :
    let π : Poly A →+* Poly (A ⧸ I) := AddMonoidAlgebra.mapRingHom D (Ideal.Quotient.mk I)
    Function.Surjective π ∧ ∀ z, π z = 0 ↔ algebraMap A (Poly A) d ∣ z := by
  let π : Poly A →+* Poly (A ⧸ I) := AddMonoidAlgebra.mapRingHom D (Ideal.Quotient.mk I)
  have hz (z : Poly A) : π z = 0 ↔ ∀ i, d ∣ z.coeff i := by
    have he (i : D) : (π z).coeff i = 0 ↔ d ∣ z.coeff i := by
      rw [show π = _ from rfl, AddMonoidAlgebra.coeff_mapRingHom,
        Ideal.Quotient.eq_zero_iff_mem, hd, Ideal.mem_span_singleton]
    exact ⟨fun h i => (he i).mp (by rw [h]; rfl),
      fun h => AddMonoidAlgebra.ext (Finsupp.ext fun i => (he i).mpr (h i))⟩
  refine ⟨?_, fun z => ?_⟩
  · intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ hu hv =>
      obtain ⟨u, rfl⟩ := hu
      obtain ⟨v, rfl⟩ := hv
      exact ⟨u + v, map_add _ _ _⟩
    | single m r =>
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨AddMonoidAlgebra.single m t, AddMonoidAlgebra.mapRingHom_single _ _ _⟩
  · rw [hz]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := finsupp_dvd d z.coeff h
      refine ⟨AddMonoidAlgebra.ofCoeff w, ?_⟩
      rw [← Algebra.smul_def]
      exact AddMonoidAlgebra.ext hw
    · rintro ⟨w, rfl⟩ i
      rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _

end Coordinates

private theorem completed_coordinates (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (d : Q.ring) (hd : Q.ideal = Ideal.span {d}) (hr : IsRegular d)
    (hp : IsRegular (p : Q.ring)) (hreg : IsRegular (p : Q.Residue)) :
    let A := Poly Q.ring
    let J := completionIdeal p Q.ideal
    let K := J.map (algebraMap Q.ring A)
    let C := AdicCompletion K A
    let I := Q.ideal.map (algebraMap Q.ring C)
    let j := algebraMap A C
    IsRegular (p : C) ∧ IsRegular (algebraMap Q.ring C d) ∧
      Nonempty (AdicCompletion J A ≃ₗ[Q.ring] C) ∧
      IsHausdorff (K.map j) (C ⧸ Ideal.span {(p : C)}) ∧
      IsRegular (p : C ⧸ I) ∧ IsAdicComplete (Ideal.span {(p : C ⧸ I)}) (C ⧸ I) ∧
      ∃ k : Poly Q.Residue →+* C ⧸ I,
        (∀ z, (p : C ⧸ I) ∣ k z ↔ (p : Poly Q.Residue) ∣ z) ∧
        (∀ z : C ⧸ I, ∃ a, (p : C ⧸ I) ∣ z - k a) ∧
        (∀ a, k (algebraMap Q.Residue _ (Ideal.Quotient.mk Q.ideal a)) =
          Ideal.Quotient.mk I (algebraMap Q.ring C a)) ∧
        k (X Q.Residue) = Ideal.Quotient.mk I (j (X Q.ring)) ∧
        k (Y Q.Residue) = Ideal.Quotient.mk I (j (Y Q.ring)) := by
  let A := Poly Q.ring
  let B := Poly Q.Residue
  let u := algebraMap Q.ring A
  let J := completionIdeal p Q.ideal
  let K := J.map u
  let C := AdicCompletion K A
  let I := Q.ideal.map (algebraMap Q.ring C)
  let j := algebraMap A C
  let π : A →+* B := AddMonoidAlgebra.mapRingHom D (Ideal.Quotient.mk Q.ideal)
  have hK : K = Ideal.span {(p : A)} ⊔ Ideal.span {u d} := by
    unfold K J completionIdeal
    rw [hd, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_natCast]
  have hfg : K.FG := by
    rw [hK]
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have hI : I = Ideal.span {j (u d)} := by
    change Q.ideal.map (algebraMap Q.ring C) = Ideal.span {algebraMap Q.ring C d}
    rw [hd, Ideal.map_span, Set.image_singleton]
  have hdA : IsRegular (u d) :=
    isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (R := Q.ring) (S := A) (x := d) hr.left)
  have hpA : IsRegular (p : A) := by
    rw [← map_natCast u]
    exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (R := Q.ring) (S := A)
      (x := (p : Q.ring)) hp.left)
  have hpB : IsRegular (p : B) := by
    rw [← map_natCast (algebraMap Q.Residue B)]
    exact isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (R := Q.Residue) (S := B)
      (x := (p : Q.Residue)) hreg.left)
  obtain ⟨hπ, hker⟩ := polynomial_quotient Q.ideal d hd
  have h₁ (z : A) (hz : u d ∣ (p : A) * z) : u d ∣ z := by
    have he : π ((p : A) * z) = 0 := (hker _).mpr hz
    rw [map_mul, map_natCast, hpB.left.mul_left_eq_zero_iff] at he
    exact (hker _).mp he
  have h₂ (z : A) (hz : (p : A) ∣ u d * z) : (p : A) ∣ z := by
    obtain ⟨w, hw⟩ := hz
    obtain ⟨a, rfl⟩ := h₁ w ⟨z, hw.symm⟩
    exact ⟨a, hdA.left (hw.trans (mul_left_comm (p : A) (u d) a))⟩
  obtain ⟨hdC, hc⟩ := coordinate (u d) (p : A) hdA h₁ K (hK.trans (sup_comm _ _)) hfg
  obtain ⟨hpC, hs⟩ := coordinate (p : A) (u d) hpA h₂ K hK hfg
  have hci : IsAdicComplete (K.map j) (C ⧸ I) := by rw [hI]; exact hc
  obtain ⟨hr', hc', k, hk, hk', he⟩ := residue_coordinates p (u d) K hK hfg π hπ hker hpB I hI hci
  have hpc : IsRegular (p : C) := by rw [← map_natCast j]; exact hpC
  have hsep : IsHausdorff (K.map j) (C ⧸ Ideal.span {(p : C)}) := by
    rw [← map_natCast j]
    exact hs.toIsHausdorff
  refine ⟨hpc, hdC, ⟨(AdicCompletion.restrictScalarsEquiv A J).symm⟩, hsep,
    hr', hc', k, hk, hk', ?_, ?_, ?_⟩
  · intro a
    exact (show k (algebraMap Q.Residue B (Ideal.Quotient.mk Q.ideal a)) = k (π (u a)) from
      congrArg k (AddMonoidAlgebra.mapRingHom_single (Ideal.Quotient.mk Q.ideal) 0 a).symm).trans
        (he (u a))
  · have h : π (X Q.ring) = X Q.Residue := by
      rw [show π = _ from rfl, X, AddMonoidAlgebra.mapRingHom_single, map_one]
    exact h ▸ he (X Q.ring)
  · have h : π (Y Q.ring) = Y Q.Residue := by
      rw [show π = _ from rfl, Y, AddMonoidAlgebra.mapRingHom_single, map_one]
    exact h ▸ he (Y Q.ring)

/-- An adically complete ring is derived complete. -/
public theorem derived_of_complete {A : Type u} [CommRing A] (J : Ideal A)
    [IsAdicComplete J A] : DerivedAdicCompleteness.IsCompleteRing A J := by
  intro f hf
  apply (Telescope.completeAt_iff_bijective f A).mpr
  constructor
  · intro a b h
    have he (n i : ℕ) : a i - b i ∈ J ^ n := by
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        have hh : a i - f * a (i + 1) = b i - f * b (i + 1) := congrFun h i
        convert Ideal.mul_mem_mul hf (ih (i + 1)) using 1
        linear_combination hh
    ext i
    apply (IsHausdorff.eq_iff_smodEq (I := J)).mpr
    intro n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact he n i
  · intro b
    let a : ℕ → ℕ → A := Nat.rec 0 fun _ y i => b i + f * y (i + 1)
    have step (n i : ℕ) : a (n + 1) i = b i + f * a n (i + 1) := rfl
    have ha (n i : ℕ) : a (n + 1) i - a n i ∈ J ^ n := by
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [step (n + 1) i, step n i, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
        exact Ideal.mul_mem_mul hf (ih _)
    have hc (i : ℕ) : ∀ {m n}, m ≤ n → a m i ≡ a n i [SMOD
        (J ^ m • ⊤ : Submodule A A)] := by
      intro m n h
      induction h with
      | refl => exact SModEq.refl _
      | @step n h ih =>
        apply ih.trans
        apply SModEq.symm
        apply SModEq.mono (Submodule.pow_smul_top_le J A h)
        rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
        exact ha n i
    choose x hx using fun i => IsPrecomplete.prec (I := J) (M := A) inferInstance (hc i)
    refine ⟨x, funext fun i => (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n => ?_⟩
    have hh (j : ℕ) : a n j - x j ∈ J ^ n := by
      simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hx j n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    have h := (J ^ n).add_mem ((J ^ n).neg_mem ((J ^ n).add_mem (ha n i) (hh i)))
      ((J ^ n).mul_mem_left f (hh (i + 1)))
    convert h using 1
    simp only [step, smul_eq_mul]
    ring

private theorem transport_module {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] (h : Nonempty (M ≃ₗ[R] S)) :
    letI := (algebraMap R S).toAlgebra
    Nonempty (M ≃ₗ[R] S) := by
  obtain ⟨e⟩ := h
  have hs (r : R) (x : M) : e (r • x) = algebraMap R S r * e x := by
    rw [map_smul, Algebra.smul_def]
  let ea := e.toAddEquiv
  let : Algebra R S := (algebraMap R S).toAlgebra
  exact ⟨{ ea with map_smul' := hs }⟩

private theorem complete_polynomial (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) (hreg : IsRegular (p : Q.Residue))
    (φ : Poly Q.ring →+* Poly Q.ring) (hφ : Function.Bijective φ)
    (hl : ∀ x, (p : Poly Q.ring) ∣ φ x - x ^ p)
    (hc : ∀ r, φ (algebraMap Q.ring (Poly Q.ring) r) =
      algebraMap Q.ring (Poly Q.ring) (DeltaRing.frobenius p Q.ring r)) :
    ∃ (Q₁ : Prism.{u} p) (f : Q ⟶ Q₁) (j : Poly Q.ring →+* Q₁.ring)
      (k : Poly Q.Residue →+* Q₁.Residue),
      Function.Bijective (DeltaRing.frobenius p Q₁.ring) ∧
      (letI := (Hom.hom f).toAlgebra;
        Nonempty (AdicCompletion (completionIdeal p Q.ideal) (Poly Q.ring) ≃ₗ[Q.ring] Q₁.ring)) ∧
      IsRegular (p : Q₁.Residue) ∧ IsAdicComplete (Ideal.span {(p : Q₁.Residue)}) Q₁.Residue ∧
      (∀ z, (p : Q₁.Residue) ∣ k z ↔ (p : Poly Q.Residue) ∣ z) ∧
      (∀ z : Q₁.Residue, ∃ a, (p : Q₁.Residue) ∣ z - k a) ∧
      (∀ a, k (algebraMap Q.Residue _ a) = Hom.residue p f a) ∧
      k (X Q.Residue) = Ideal.Quotient.mk Q₁.ideal (j (X Q.ring)) ∧
      k (Y Q.Residue) = Ideal.Quotient.mk Q₁.ideal (j (Y Q.ring)) := by
  obtain ⟨d, hd, _⟩ := exists_distinguished_generator_of_le_jacobson p Q hQ (prism_radical p Q)
  have hr := cartier_regular d (hd ▸ Q.cartier)
  have hp : IsRegular (p : Q.ring) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y h
    apply sub_eq_zero.mp
    exact natCast_mul_eq_zero_of_bijective p Q.ring hQ _ (by rw [mul_sub, sub_eq_zero]; exact h)
  let A := Poly Q.ring
  let J := completionIdeal p Q.ideal
  let K := J.map (algebraMap Q.ring A)
  let C := AdicCompletion K A
  let j := algebraMap A C
  let u := algebraMap Q.ring C
  let I := Q.ideal.map u
  have hfg : Q.ideal.FG := by rw [hd]; exact Submodule.fg_span_singleton _
  have hJ : J.FG := (Submodule.fg_span_singleton _).sup hfg
  have hK : K.FG := Ideal.FG.map hJ _
  have hpK : (p : A) ∈ K := by
    rw [← map_natCast (algebraMap Q.ring A)]
    exact Ideal.mem_map_of_mem _ ((show Ideal.span {(p : Q.ring)} ≤ J from le_sup_left)
      (Ideal.mem_span_singleton_self _))
  obtain ⟨hpC, hdC, he, hsep, hpI, hcomp, k, hk, hs, ha, hx, hy⟩ :=
    completed_coordinates p Q d hd hr hp hreg
  obtain ⟨ψ, hψ, hlift, hψj⟩ := completed_frobenius p A K hK hpK φ hφ hl hsep
  let := DeltaRing.ofFrobeniusLift hpC ψ hlift
  have hF : DeltaRing.frobenius p C = ψ := DeltaRing.frobenius_ofFrobeniusLift hpC ψ hlift
  have hu (a : Q.ring) : u a = j (algebraMap Q.ring A a) := rfl
  have hφu (a : Q.ring) : DeltaRing.frobenius p C (u a) = u (DeltaRing.frobenius p Q.ring a) := by
    rw [hF, hu, hu, hψj, hc]
  have hδ (a : Q.ring) : u (DeltaRing.delta p a) = DeltaRing.delta p (u a) := by
    apply hpC.left
    change (p : C) * _ = (p : C) * _
    rw [← DeltaRing.frobenius_sub_pow, hφu, ← map_pow, ← map_sub,
      DeltaRing.frobenius_sub_pow, map_mul, map_natCast]
  have hcar : IsCartierIdeal I := by
    intro t
    let B := Localization.Away (1 : C)
    have : Module.Flat C B := IsLocalization.flat B (Submonoid.powers (1 : C))
    refine ⟨1, t.isPrime.one_notMem, algebraMap C B (u d), isLeftRegular_iff_isRegular.mp ?_, ?_⟩
    · exact IsSMulRegular.of_flat (R := C) (S := B) (x := u d) hdC.left
    · unfold I
      rw [hd, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
  have hcm : DerivedAdicCompleteness.IsCompleteRing C (completionIdeal p I) := by
    have hki : K.map j = completionIdeal p I := by
      have heq : K.map j = J.map u := by
        exact Ideal.map_map (f := algebraMap Q.ring A) (g := j)
      rw [heq]
      change (Ideal.span {(p : Q.ring)} ⊔ Q.ideal).map u = Ideal.span {(p : C)} ⊔ Q.ideal.map u
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← hki]
    have : IsAdicComplete (K.map j) C := AdicCompletion.isAdicComplete_self K hK
    exact derived_of_complete _
  have hm : (p : C) ∈ I ⊔ I.map (DeltaRing.frobenius p C) := by
    have h := Ideal.mem_map_of_mem u Q.p_mem
    rw [map_natCast, Ideal.map_sup, Ideal.map_map] at h
    unfold I
    rw [Ideal.map_map, show (DeltaRing.frobenius p C).comp u =
      u.comp (DeltaRing.frobenius p Q.ring) from RingHom.ext hφu]
    exact h
  have hb : HasBoundedTorsion p I := by
    refine ⟨0, fun z n hz => ?_⟩
    rw [pow_zero, one_mul]
    exact (hpI.pow n).left.mul_left_eq_zero_iff.mp hz
  let Q₁ : Prism.{u} p :=
    { ring := CommRingCat.of C
      ideal := I
      cartier := hcar
      complete := hcm
      p_mem := hm
      bounded := hb }
  let f : Q ⟶ Q₁ := { hom := u, delta := hδ, ideal := le_rfl }
  refine ⟨Q₁, f, j, k, ?_, transport_module (R := Q.ring) (S := C) he, hpI, hcomp,
    hk, hs, ?_, hx, hy⟩
  · change Function.Bijective (DeltaRing.frobenius p C)
    rwa [hF]
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ha a

private def Good (p : ℕ) {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : S) : Prop :=
  let I := Ideal.span {x, y}
  RingTheory.Sequence.IsWeaklyRegular S [x, y] ∧ IsRegular (p : S ⧸ I) ∧
    (letI := ((Ideal.Quotient.mk I).comp f).toAlgebra;
      FlatModIdeal R (Ideal.span {(p : R)}) (S ⧸ I) ∧
        FaithfulModIdeal R (Ideal.span {(p : R)}) (S ⧸ I))

private def NormalForm (p : ℕ) {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (x y : S) : Prop :=
  let I := Ideal.span {x, y}
  RingTheory.Sequence.IsWeaklyRegular S [x, y] ∧
    (letI := ((Ideal.Quotient.mk I).comp f).toAlgebra;
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
        Module.FaithfullyFlat R M ∧ IsSMulRegular M (p : R) ∧
        Nonempty (AdicCompletion (Ideal.span {(p : R)}) M ≃ₗ[R] (S ⧸ I)))

private theorem good_of_normal (p : ℕ) {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : S) (h : NormalForm p f x y) : Good p f x y := by
  let I := Ideal.span {x, y}
  let := ((Ideal.Quotient.mk I).comp f).toAlgebra
  obtain ⟨hxy, M, _, _, hf, hr, ⟨e⟩⟩ := h
  have fg : (Ideal.span {(p : R)}).FG := Submodule.fg_span_singleton _
  refine ⟨hxy, ?_, flat_of_completion _ fg M _ e, faithful_of_completion _ fg M _ e⟩
  have hreg := regular_completion (p : R) M hr
  have ht : IsSMulRegular (S ⧸ I) (p : R) :=
    IsSMulRegular.of_injective e.symm e.symm.injective hreg
  apply isLeftRegular_iff_isRegular.mp
  intro a b hab
  apply ht
  change (p : R) • a = (p : R) • b
  rw [Algebra.smul_def, Algebra.smul_def, map_natCast]
  exact hab

section Division

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

private theorem quotient_complete (p : ℕ) (hS : IsRegular (p : S))
    (hc : IsAdicComplete (Ideal.span {(p : S)}) S) (z : S)
    (hz : ∀ a, (p : S) ∣ z * a → (p : S) ∣ a)
    (q : S →+* T) (hs : Function.Surjective q) (hk : ∀ a, q a = 0 ↔ z ∣ a) :
    IsRegular z ∧ IsRegular (p : T) ∧ IsAdicComplete (Ideal.span {(p : T)}) T := by
  let J := Ideal.span {(p : S)}
  let K := Ideal.span {(p : T)}
  have hdiv (n : ℕ) (a : S) (h : (p : S) ^ n ∣ z * a) : (p : S) ^ n ∣ a := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      obtain ⟨b, rfl⟩ := hz a ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans h)
      rw [pow_succ', mul_left_comm, hS.left.dvd_cancel_left] at h
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih b h)
  have hr : IsRegular z := by
    apply isLeftRegular_iff_isRegular.mp
    intro a b h
    apply sub_eq_zero.mp
    apply IsHausdorff.haus' (I := J)
    intro n
    rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hdiv n _ (by rw [mul_sub, show z * a = z * b from h, sub_self]; exact dvd_zero _)
  have ht : IsRegular (p : T) := by
    have aux (a : T) (h : (p : T) * a = 0) : a = 0 := by
      obtain ⟨a, rfl⟩ := hs a
      obtain ⟨b, hb⟩ := (hk ((p : S) * a)).mp (by rwa [map_mul, map_natCast])
      obtain ⟨c, rfl⟩ := hz b ⟨a, hb.symm⟩
      rw [mul_left_comm z, hS.left.eq_iff] at hb
      exact (hk a).mpr ⟨c, hb⟩
    apply isLeftRegular_iff_isRegular.mp
    intro a b h
    exact sub_eq_zero.mp (aux (a - b) (by rw [mul_sub, sub_eq_zero]; exact h))
  refine ⟨hr, ht, ?_⟩
  let := q.toAlgebra
  have hm : J.map (algebraMap S T) = K := by
    rw [show J = _ from rfl, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro t ht
    obtain ⟨a, rfl⟩ := hs t
    have ha (n : ℕ) : ∃ b : S, (p : S) ^ n ∣ a - z * b := by
      have h := SModEq.zero.mp (ht n)
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨d, rfl⟩ := hs c
      obtain ⟨b, hb⟩ := (hk (a - (p : S) ^ n * d)).mp (by
        rw [map_sub, map_mul, map_pow, map_natCast, hc, sub_self])
      exact ⟨b, d, by linear_combination hb⟩
    choose b hb using ha
    have hca : ∀ {m n}, m ≤ n → b m ≡ b n [SMOD (J ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      apply hdiv
      rw [mul_sub, ← sub_sub_sub_cancel_left (z * b n) (z * b m) a]
      exact dvd_sub ((pow_dvd_pow _ hmn).trans (hb n)) (hb m)
    obtain ⟨c, hc⟩ := IsPrecomplete.prec (I := J) inferInstance hca
    apply (hk a).mpr
    refine ⟨c, (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n => ?_⟩
    have h := hc n
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h ⊢
    convert dvd_add (hb n) (dvd_mul_of_dvd_right h z) using 1
    ring
  · change IsPrecomplete K T
    rw [← hm, IsPrecomplete.map_algebraMap_iff]
    apply AdicCompletion.of_surjective_iff.mp
    intro x
    obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective J
      (show Function.Surjective (Algebra.linearMap S T) from hs) x
    obtain ⟨z, rfl⟩ := AdicCompletion.of_surjective J S y
    exact ⟨_, (AdicCompletion.map_of _ _ _).symm⟩

private def ModBasis (p : ℕ) (R : Type u) [CommRing R] [Algebra R S] {ι : Type}
    (v : ι → S) : Prop :=
  (∀ a : S, ∃ w : ι →₀ R, (p : S) ∣ a - Finsupp.linearCombination R v w) ∧
    ∀ w : ι →₀ R, (p : S) ∣ Finsupp.linearCombination R v w → ∀ i, (p : R) ∣ w i

private theorem shift_basis (p : ℕ) (R : Type u) [CommRing R] [Algebra R S] [Algebra R T]
    {ι κ : Type} (v : ι → S) (hv : ModBasis p R v) (σ : ι → ι) (j : κ → ι)
    (d : ι → ℕ) (hd : ∀ i, d (σ i) = d i + 1) (hi : Function.Injective σ)
    (hj : Function.Injective j) (hdis : ∀ i, σ i ∉ Set.range j)
    (hcover : ∀ i, i ∈ Set.range σ ∨ i ∈ Set.range j) (x : S) (a : R)
    (hx : ∀ i, x * v i = v (σ i) - a • v i) (q : S →ₐ[R] T)
    (hs : Function.Surjective q) (hk : ∀ b, q b = 0 ↔ x ∣ b) :
    (∀ b, (p : S) ∣ x * b → (p : S) ∣ b) ∧ ModBasis p R (fun i => q (v (j i))) := by
  classical
  let F := Finsupp.linearCombination R v
  let G := Finsupp.linearCombination R (fun k => v (j k))
  let H := Finsupp.linearCombination R (fun k => q (v (j k)))
  have hH (w : κ →₀ R) : H w = q (G w) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [map_add, map_add, map_add, h, k]
    | single i r => unfold G H; rw [Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, map_smul]
  have hG (w : κ →₀ R) : F (Finsupp.mapDomain j w) = G w := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => rw [Finsupp.mapDomain_add, map_add, map_add, h, k]
    | single i r => unfold F G; rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
  have hF (u : ι →₀ R) : F (Finsupp.mapDomain σ u - a • u) = x * F u := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add m n h k =>
      rw [Finsupp.mapDomain_add, smul_add, add_sub_add_comm, map_add, h, k, map_add, mul_add]
    | single i r =>
      unfold F
      rw [Finsupp.mapDomain_single, map_sub, map_smul, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, mul_smul_comm, hx, smul_sub, smul_comm a r]
  have huniq (z : S) (w : κ →₀ R) (h : (p : S) ∣ x * z + G w) :
      (p : S) ∣ z ∧ ∀ i, (p : R) ∣ w i := by
    obtain ⟨u, hu⟩ := hv.1 z
    have hcon : (p : S) ∣ F (Finsupp.mapDomain σ u - a • u + Finsupp.mapDomain j w) := by
      rw [map_add, hF, hG]
      convert dvd_sub h (dvd_mul_of_dvd_left hu x) using 1
      unfold F
      ring
    have hcoeff := hv.2 _ hcon
    have hall (i : ι) : (p : R) ∣ u i := by
      by_contra hn
      let s := u.support.filter fun i => ¬(p : R) ∣ u i
      have hmem (i : ι) (hn : ¬(p : R) ∣ u i) : i ∈ s := Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (fun he => hn (he.symm ▸ dvd_zero _)), hn⟩
      obtain ⟨m, hm, hmax⟩ := s.exists_max_image d ⟨i, hmem i hn⟩
      have hb : (p : R) ∣ u (σ m) := by
        by_contra hb
        have := hmax _ (hmem _ hb)
        rw [hd] at this
        omega
      have he := hcoeff (σ m)
      rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.mapDomain_apply_of_injective hi,
        Finsupp.mapDomain_of_notMem_range _ _ (hdis m), add_zero, Finsupp.smul_apply,
        smul_eq_mul] at he
      exact (Finset.mem_filter.mp hm).2
        ((dvd_iff_dvd_of_dvd_sub he).mpr (dvd_mul_of_dvd_right hb a))
    obtain ⟨t, ht⟩ := finsupp_dvd (p : R) u hall
    have hz : (p : S) ∣ F u := by
      rw [ht, map_smul, Algebra.smul_def, map_natCast]
      exact dvd_mul_right _ _
    refine ⟨(dvd_iff_dvd_of_dvd_sub hu).mpr hz, fun i => ?_⟩
    have he := hcoeff (j i)
    have hji : j i ∉ Set.range σ := by
      rintro ⟨m, hm⟩
      exact hdis m ⟨i, hm.symm⟩
    rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.mapDomain_of_notMem_range _ _ hji,
      Finsupp.mapDomain_apply_of_injective hj, Finsupp.smul_apply, smul_eq_mul, zero_sub,
      neg_add_eq_sub] at he
    exact (dvd_iff_dvd_of_dvd_sub he).mpr (dvd_mul_of_dvd_right (hall _) a)
  refine ⟨fun b hb => (huniq b 0 (by simpa using hb)).1, ?_, ?_⟩
  · have hqx : q x = 0 := (hk _).mpr dvd_rfl
    have hb (i : ι) : ∃ w, H w = q (v i) := by
      induction i using WellFounded.induction (measure d).wf with
      | h i ih =>
        rcases hcover i with ⟨l, rfl⟩ | ⟨l, rfl⟩
        · obtain ⟨w, hw⟩ := ih l (show d l < d (σ l) by rw [hd]; omega)
          have he := congrArg q (hx l)
          rw [map_mul, hqx, zero_mul, map_sub, map_smul, eq_comm, sub_eq_zero] at he
          exact ⟨a • w, by rw [map_smul, hw, he]⟩
        · exact ⟨Finsupp.single l 1, (Finsupp.linearCombination_single R _ _).trans (one_smul R _)⟩
    have hspan (u : ι →₀ R) : ∃ w, H w = q (F u) := by
      induction u using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ h k =>
        obtain ⟨m, hm⟩ := h
        obtain ⟨n, hn⟩ := k
        exact ⟨m + n, by rw [map_add, hm, hn, map_add, map_add]⟩
      | single i r =>
        obtain ⟨w, hw⟩ := hb i
        refine ⟨r • w, ?_⟩
        unfold F
        rw [map_smul, hw, Finsupp.linearCombination_single, map_smul]
    intro z
    obtain ⟨z, rfl⟩ := hs z
    obtain ⟨u, hu⟩ := hv.1 z
    obtain ⟨w, hw⟩ := hspan u
    exact ⟨w, by simpa only [H, F, map_natCast, map_sub, hw] using map_dvd q hu⟩
  · intro w hw
    rw [show Finsupp.linearCombination R (fun i => q (v (j i))) w = _ from hH w] at hw
    obtain ⟨z, hz⟩ := hw
    obtain ⟨a, rfl⟩ := hs z
    obtain ⟨b, hb⟩ := (hk ((p : S) * a - G w)).mp (by
      rw [map_sub, map_mul, map_natCast, hz, sub_self])
    exact (huniq b w ⟨a, by linear_combination -hb⟩).2

private theorem basis_completion (p : ℕ) (R : Type u) [CommRing R] [Algebra R S]
    (hS : IsRegular (p : S)) (hc : IsAdicComplete (Ideal.span {(p : S)}) S)
    {ι : Type} (v : ι → S) (hv : ModBasis p R v) :
    Nonempty (AdicCompletion (Ideal.span {(p : R)}) (ι →₀ R) ≃ₗ[R] S) := by
  let J := Ideal.span {(p : R)}
  let M := ι →₀ R
  let F := Finsupp.linearCombination R v
  have : IsAdicComplete J S := by
    apply (IsAdicComplete.map_algebraMap_iff (S := S) J S).mp
    rwa [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmem (r : R) (x : S) : x ∈ Ideal.span {r} • (⊤ : Submodule R S) ↔
      algebraMap R S r ∣ x := by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [Algebra.smul_def, dvd_def, eq_comm]
  have hsurj : Function.Surjective (AdicCompletion.map J F) := by
    apply AdicCompletion.map_surjective_of_mkQ_comp_surjective
    intro x
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨w, hw⟩ := hv.1 z
    refine ⟨w, Eq.symm ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hmem, map_natCast]
    exact hw
  have hdiv (n : ℕ) (w : M) (hw : (p : S) ^ n ∣ F w) : ∃ b, w = (p : R) ^ n • b := by
    induction n generalizing w with
    | zero => exact ⟨w, by simp⟩
    | succ n ih =>
      obtain ⟨u, rfl⟩ := finsupp_dvd (p : R) w (hv.2 w
        ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans hw))
      rw [map_smul, Algebra.smul_def, map_natCast, pow_succ', hS.left.dvd_cancel_left] at hw
      obtain ⟨b, rfl⟩ := ih u hw
      exact ⟨b, by rw [pow_succ', mul_smul]⟩
  have hinj : Function.Injective (AdicCompletion.map J F) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    ext n
    have hy := congrArg (fun z : AdicCompletion J S => z.val n) hx
    change F.reduceModIdeal (J ^ n) (x.val n) = 0 at hy
    obtain ⟨w, hw⟩ := (J ^ n • (⊤ : Submodule R M)).mkQ_surjective (x.val n)
    rw [← hw] at hy ⊢
    change (J ^ n • (⊤ : Submodule R S)).mkQ (F w) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow, hmem,
      map_pow, map_natCast] at hy
    obtain ⟨b, hb⟩ := hdiv n w hy
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨b, Submodule.mem_top, hb.symm⟩
  exact ⟨(LinearEquiv.ofBijective ((AdicCompletion.map J F).restrictScalars R)
    ⟨hinj, hsurj⟩).trans (AdicCompletion.ofLinearEquiv J S).symm⟩

private abbrev Frac := {a : ℚ≥0 // a < 1}

private theorem pair_basis (p : ℕ) (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (hS : IsRegular (p : S)) (hc : IsAdicComplete (Ideal.span {(p : S)}) S)
    (v : D → S) (hv : ModBasis p R v) (x y : S) (a b : R)
    (hx : ∀ i, x * v i = v (i.1 + 1, i.2) - a • v i)
    (hy : ∀ i, y * v i = v (i.1, i.2 + 1) - b • v i) :
    let I := Ideal.span {x, y}
    RingTheory.Sequence.IsWeaklyRegular S [x, y] ∧
      Nonempty (AdicCompletion (Ideal.span {(p : R)}) ((Frac × Frac) →₀ R) ≃ₗ[R] (S ⧸ I)) := by
  let I := Ideal.span {x}
  let J := Ideal.span {x, y}
  let q := Ideal.Quotient.mkₐ R I
  have hs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  have hk (z : S) : q z = 0 ↔ x ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let σ (i : D) : D := (i.1 + 1, i.2)
  let j (i : Frac × ℚ≥0) : D := (i.1.val, i.2)
  have hσ : Function.Injective σ := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    simpa [σ] using h
  have hj : Function.Injective j := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    simpa [j, Subtype.val_inj] using h
  have hd (i : D) : σ i ∉ Set.range j := by
    rintro ⟨l, hl⟩
    have h := congrArg Prod.fst hl
    exact (not_lt_of_ge (show 1 ≤ i.1 + 1 from le_add_self))
      (show i.1 + 1 < 1 from (show l.1.val = i.1 + 1 from h) ▸ l.1.property)
  have hu (i : D) : i ∈ Set.range σ ∨ i ∈ Set.range j := by
    by_cases h : i.1 < 1
    · exact Or.inr ⟨(⟨i.1, h⟩, i.2), rfl⟩
    · exact Or.inl ⟨(i.1 - 1, i.2), Prod.ext (tsub_add_cancel_of_le (not_lt.mp h)) rfl⟩
  obtain ⟨h₁, hv₁⟩ := shift_basis p R v hv σ j (fun i => ⌊i.1⌋₊)
    (fun _ => Nat.floor_add_one zero_le) hσ hj hd hu x a hx q hs hk
  obtain ⟨hx', hr, hc'⟩ := quotient_complete p hS hc x h₁ q.toRingHom hs hk
  have hle : I ≤ J := Ideal.span_mono (by simp)
  let q' := Ideal.Quotient.factorₐ R hle
  have hs' : Function.Surjective q' := Ideal.Quotient.factor_surjective hle
  have hk' (z : S ⧸ I) : q' z = 0 ↔ q y ∣ z := by
    obtain ⟨z, rfl⟩ := hs z
    change Ideal.Quotient.mk J z = 0 ↔ Ideal.Quotient.mk I y ∣ Ideal.Quotient.mk I z
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_span_singleton,
      ← Set.image_singleton, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    unfold J I
    rw [Ideal.span_insert]
  let σ' (i : Frac × ℚ≥0) : Frac × ℚ≥0 := (i.1, i.2 + 1)
  let j' (i : Frac × Frac) : Frac × ℚ≥0 := (i.1, i.2.val)
  have hσ' : Function.Injective σ' := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    simpa [σ'] using h
  have hj' : Function.Injective j' := by
    rintro ⟨r, s⟩ ⟨r', s'⟩ h
    simpa [j', Subtype.val_inj] using h
  have hd' (i : Frac × ℚ≥0) : σ' i ∉ Set.range j' := by
    rintro ⟨l, hl⟩
    have h : l.2.val = i.2 + 1 := congrArg Prod.snd hl
    have hh := l.2.property
    rw [h] at hh
    exact (not_lt_of_ge (show 1 ≤ i.2 + 1 from le_add_self)) hh
  have hu' (i : Frac × ℚ≥0) : i ∈ Set.range σ' ∨ i ∈ Set.range j' := by
    by_cases h : i.2 < 1
    · exact Or.inr ⟨(i.1, ⟨i.2, h⟩), rfl⟩
    · exact Or.inl ⟨(i.1, i.2 - 1), Prod.ext rfl (tsub_add_cancel_of_le (not_lt.mp h))⟩
  have hy' (i : Frac × ℚ≥0) : q y * q (v (j i)) = q (v (j (σ' i))) - b • q (v (j i)) := by
    rw [← map_mul, hy, map_sub, map_smul]
  obtain ⟨h₂, hv₂⟩ := shift_basis p R _ hv₁ σ' j' (fun i => ⌊i.2⌋₊)
    (fun _ => Nat.floor_add_one zero_le) hσ' hj' hd' hu' (q y) b hy' q' hs' hk'
  obtain ⟨hy'', hr', hc''⟩ := quotient_complete p hr hc' (q y) h₂ q'.toRingHom hs' hk'
  refine ⟨?_, basis_completion p R hr' hc'' _ hv₂⟩
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨hx'.left, ?_⟩
  have htop : (Ideal.span {x} • (⊤ : Submodule S S)) = I := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  unfold QuotSMulTop
  rw [← Submodule.ideal_span_singleton_smul, htop]
  exact hy''.left

end Division

private theorem evaluate (p : ℕ) (R S : Type u) [CommRing R] [CommRing S]
    (hR : IsRegular (p : R)) (hS : IsRegular (p : S)) (hc : IsAdicComplete (Ideal.span {(p : S)}) S)
    (k : Poly R →+* S) (hk : ∀ z, (p : S) ∣ k z ↔ (p : Poly R) ∣ z)
    (hs : ∀ z : S, ∃ a, (p : S) ∣ z - k a) (g : R) :
    NormalForm p (k.comp (algebraMap R _)) (k (X R) - p) (k (Y R) - k (algebraMap R _ g)) := by
  let := (k.comp (algebraMap R (Poly R))).toAlgebra
  let e : Poly R ≃ₗ[R] (D →₀ R) := AddMonoidAlgebra.coeffLinearEquiv R
  let v (i : D) := k (AddMonoidAlgebra.single i 1)
  have hl (w : D →₀ R) : Finsupp.linearCombination R v w = k (e.symm w) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hi hj => rw [map_add, map_add, map_add, hi, hj]
    | single i r =>
      rw [Finsupp.linearCombination_single, Algebra.smul_def]
      change k (AddMonoidAlgebra.single 0 r) * k (AddMonoidAlgebra.single i 1) =
        k (AddMonoidAlgebra.single i r)
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hv : ModBasis p R v := by
    constructor
    · intro z
      obtain ⟨w, hw⟩ := hs z
      exact ⟨e w, by rwa [hl, e.symm_apply_apply]⟩
    · intro w hw i
      rw [hl, hk] at hw
      obtain ⟨b, hb⟩ := hw
      have he := congrArg (fun z => e z i) hb
      change e (e.symm w) i = ((p : Poly R) * b).coeff i at he
      rw [e.apply_symm_apply, AddMonoidAlgebra.coeff_natCast_mul] at he
      exact ⟨_, he⟩
  have hx (i : D) : (k (X R) - p) * v i = v (i.1 + 1, i.2) - (p : R) • v i := by
    rw [sub_mul, Algebra.smul_def, map_natCast]
    congr 1
    unfold X v
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, add_comm,
      show i + ((1, 0) : D) = (i.1 + 1, i.2) by ext <;> simp]
  have hy (i : D) : (k (Y R) - k (algebraMap R _ g)) * v i = v (i.1, i.2 + 1) - g • v i := by
    rw [sub_mul, Algebra.smul_def]
    congr 1
    unfold Y v
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, add_comm,
      show i + ((0, 1) : D) = (i.1, i.2 + 1) by ext <;> simp]
  obtain ⟨hxy, he⟩ := pair_basis p R S hS hc v hv _ _ _ _ hx hy
  have : Nonempty (Frac × Frac) := ⟨⟨0, zero_lt_one⟩, ⟨0, zero_lt_one⟩⟩
  refine ⟨hxy, (Frac × Frac) →₀ R, inferInstance, inferInstance, inferInstance, ?_, he⟩
  intro m n h
  exact Finsupp.ext fun i => hR.left (congrArg (fun z : (Frac × Frac) →₀ R => z i) h)

/-- Adjoins two compatible systems of `p`-power roots to a perfect prism. -/
public theorem exists_perfectPrism_free_roots (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) (hreg : IsRegular (p : Q.Residue))
    (g : Q.ring) :
    ∃ (Q₁ : Prism.{u} p) (f₁ : Q ⟶ Q₁) (x y : ℕ → Q₁.ring),
      Function.Bijective (DeltaRing.frobenius p Q₁.ring) ∧
      (∀ i, x (i + 1) ^ p = x i) ∧ (∀ i, y (i + 1) ^ p = y i) ∧
      (letI := (Hom.hom f₁).toAlgebra;
        FlatModIdeal Q.ring (completionIdeal p Q.ideal) Q₁.ring) ∧
      RingTheory.Sequence.IsWeaklyRegular Q₁.Residue
        [Ideal.Quotient.mk Q₁.ideal (x 0 - p), Ideal.Quotient.mk Q₁.ideal (y 0 - Hom.hom f₁ g)] ∧
      IsRegular (p : Q₁.Residue ⧸ Ideal.span {Ideal.Quotient.mk Q₁.ideal (x 0 - p),
        Ideal.Quotient.mk Q₁.ideal (y 0 - Hom.hom f₁ g)}) ∧
      (letI := ((Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk Q₁.ideal (x 0 - p),
          Ideal.Quotient.mk Q₁.ideal (y 0 - Hom.hom f₁ g)})).comp (Hom.residue p f₁)).toAlgebra;
        FlatModIdeal Q.Residue (Ideal.span {(p : Q.Residue)})
          (Q₁.Residue ⧸ Ideal.span {Ideal.Quotient.mk Q₁.ideal (x 0 - p),
            Ideal.Quotient.mk Q₁.ideal (y 0 - Hom.hom f₁ g)}) ∧
        FaithfulModIdeal Q.Residue (Ideal.span {(p : Q.Residue)})
          (Q₁.Residue ⧸ Ideal.span {Ideal.Quotient.mk Q₁.ideal (x 0 - p),
            Ideal.Quotient.mk Q₁.ideal (y 0 - Hom.hom f₁ g)})) := by
  obtain ⟨φ, hφ, hl, hc⟩ := perfect_polynomial p Q.ring hQ
  obtain ⟨Q₁, f, j, k, h₁, hf, hr, hcomp, hk, hs, he, hx, hy⟩ :=
    complete_polynomial p Q hQ hreg φ hφ hl hc
  obtain ⟨x, hx₀, hxs⟩ := roots p Q.ring (1, 0)
  obtain ⟨y, hy₀, hys⟩ := roots p Q.ring (0, 1)
  have hfg : (completionIdeal p Q.ideal).FG := by
    refine (Submodule.fg_span_singleton _).sup ?_
    let S : Set Q.ring := {a | (Q.ideal.map (algebraMap Q.ring (Localization.Away a))).FG}
    refine Ideal.fg_of_localizationSpan S ?_ fun a => a.property
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨a, ha, b, _, hb⟩ := Q.cartier ⟨m, hm.isPrime⟩
    apply ha
    apply hle
    apply Ideal.subset_span
    change (Q.ideal.map (algebraMap Q.ring (Localization.Away a))).FG
    rw [hb]
    exact Submodule.fg_span_singleton _
  have hflat : letI := (Hom.hom f).toAlgebra;
      FlatModIdeal Q.ring (completionIdeal p Q.ideal) Q₁.ring := by
    let := (Hom.hom f).toAlgebra
    exact flat_of_completion _ hfg (Poly Q.ring) Q₁.ring hf.some
  refine ⟨Q₁, f, j ∘ x, j ∘ y, h₁, fun i => ?_, fun i => ?_, hflat, ?_⟩
  · simp only [Function.comp_apply, ← map_pow, hxs]
  · simp only [Function.comp_apply, ← map_pow, hys]
  have h := evaluate p Q.Residue Q₁.Residue hreg hr hcomp k hk hs (Ideal.Quotient.mk Q.ideal g)
  have hmap : k.comp (algebraMap Q.Residue _) = Hom.residue p f := RingHom.ext he
  change x 0 = X Q.ring at hx₀
  change y 0 = Y Q.ring at hy₀
  change Good p (Hom.residue p f) (Ideal.Quotient.mk Q₁.ideal (j (x 0) - p))
    (Ideal.Quotient.mk Q₁.ideal (j (y 0) - Hom.hom f g))
  rw [hx₀, hy₀, map_sub, map_natCast, map_sub]
  rw [hx, hy, he, Hom.residue_mk, hmap] at h
  exact good_of_normal p _ _ _ h

end DirectSummandAux.Internal.FreeRoots
