/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
import MathlibExt.RingTheory.AdicCompletion.RestrictScalars

/-!
# Flatness of the completion of a flat module over a Noetherian ring

Completing an algebra `B` along the principal ideal `(p)` preserves flatness over a Noetherian base,
even if `B` itself is not Noetherian (`complete_flat`).
-/

open TensorProduct

namespace DirectSummandAux.Internal

namespace Completion

variable {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M]
    {L N P : Type*} [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]

private noncomputable def compare (N : Type*) [AddCommGroup N] [Module R N] :
    AdicCompletion I M ⊗[R] N →ₗ[R] AdicCompletion I (M ⊗[R] N) :=
  TensorProduct.lift (LinearMap.flip <|
    LinearMap.restrictScalarsₗ R (AdicCompletion I R) _ _ R ∘ₗ
      AdicCompletion.map I ∘ₗ (TensorProduct.mk R M N).flip)

private theorem compare_tmul (x : AdicCompletion I M) (y : N) :
    compare I M N (x ⊗ₜ[R] y) = AdicCompletion.map I ((TensorProduct.mk R M N).flip y) x :=
  rfl

private theorem compare_natural (f : N →ₗ[R] P) (z : AdicCompletion I M ⊗[R] N) :
    compare I M P (f.lTensor (AdicCompletion I M) z) =
      AdicCompletion.map I (f.lTensor M) (compare I M N z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x y =>
    have e : f.lTensor M ∘ₗ (TensorProduct.mk R M N).flip y =
        (TensorProduct.mk R M P).flip (f y) := by ext; simp
    rw [LinearMap.lTensor_tmul, compare_tmul, compare_tmul, AdicCompletion.map_comp_apply, e]

private theorem compare_free (n : ℕ) : Function.Bijective (compare I M (Fin n → R)) := by
  let e := TensorProduct.piScalarRight R R M (Fin n)
  let d := (AdicCompletion.congr I e).trans
    (AdicCompletion.piEquivOfFintype I (fun _ : Fin n => M))
  let c := TensorProduct.piScalarRight R R (AdicCompletion I M) (Fin n)
  have hd (z : AdicCompletion I M ⊗[R] (Fin n → R)) :
      d (compare I M (Fin n → R) z) = c z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul x y =>
      rw [compare_tmul, LinearEquiv.trans_apply, AdicCompletion.piEquivOfFintype_apply,
        AdicCompletion.congr_apply, AdicCompletion.map_comp_apply]
      funext i
      have he : LinearMap.proj i ∘ₗ (e.toLinearMap ∘ₗ
          (TensorProduct.mk R M (Fin n → R)).flip y) = y i • (LinearMap.id : M →ₗ[R] M) := by
        ext m
        simp [e, piScalarRight_apply, piScalarRightHom_tmul]
      simp only [AdicCompletion.pi, LinearMap.pi_apply, AdicCompletion.map_comp_apply, he,
        map_smul, AdicCompletion.map_id, LinearMap.smul_apply, LinearMap.id_apply, c,
        piScalarRight_apply, piScalarRightHom_tmul]
  exact ⟨fun x y h => c.injective ((hd x).symm.trans ((congrArg d h).trans (hd y))),
    fun x => ⟨c.symm (d x), d.injective ((hd _).trans (c.apply_symm_apply _))⟩⟩

private theorem compare_surjective [Module.Finite R N] :
    Function.Surjective (compare I M N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  intro x
  obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective I (LinearMap.lTensor_surjective M hf) x
  obtain ⟨z, rfl⟩ := (compare_free I M n).2 y
  exact ⟨f.lTensor (AdicCompletion I M) z, compare_natural I M f z⟩

private def Strict (f : N →ₗ[R] P) : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (x : N), f x ∈ (I ^ (n + k) • ⊤ : Submodule R P) →
    ∃ y ∈ (I ^ n • ⊤ : Submodule R N), f y = f x

private theorem strict_finite [IsNoetherianRing R] [Module.Finite R P] (f : N →ₗ[R] P) :
    Strict I f := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I f.range
  refine ⟨k, fun n x hx => ?_⟩
  have h : f x ∈ (I ^ (n + k) • ⊤ : Submodule R P) ⊓ f.range := ⟨hx, ⟨x, rfl⟩⟩
  rw [hk _ (Nat.le_add_left k n), Nat.add_sub_cancel] at h
  change f x ∈ Submodule.map f (I ^ n • ⊤ : Submodule R N)
  rw [Submodule.map_smul'', Submodule.map_top]
  exact Submodule.smul_mono (le_refl _) inf_le_right h

private theorem tensor_quotient_zero (J : Ideal R) (x : M ⊗[R] N)
    (hx : x ∈ (J • ⊤ : Submodule R (M ⊗[R] N))) :
    (J • ⊤ : Submodule R N).mkQ.lTensor M x = 0 := by
  let Q : Submodule R N := J • ⊤
  suffices h : (J • ⊤ : Submodule R (M ⊗[R] N)) ≤ (Q.mkQ.lTensor M).ker from h hx
  refine Submodule.smul_le.mpr fun r hr z hz => ?_
  clear hz
  rw [LinearMap.mem_ker]
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [smul_add, map_add, ha, hb, add_zero]
  | tmul m y =>
    have he : Q.mkQ (r • y) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.smul_mem_smul hr Submodule.mem_top)
    rw [← TensorProduct.tmul_smul, LinearMap.lTensor_tmul, he, tmul_zero]

private theorem strict_lTensor [IsNoetherianRing R] [Module.Flat R M] [Module.Finite R P]
    (f : N →ₗ[R] P) : Strict I (f.lTensor M) := by
  obtain ⟨k, hk⟩ := strict_finite I f
  refine ⟨k, fun n x hx => ?_⟩
  let g := (I ^ (n + k) • ⊤ : Submodule R P).mkQ ∘ₗ f
  have hg : g.lTensor M x = 0 := by
    rw [LinearMap.lTensor_comp_apply]
    exact tensor_quotient_zero M _ _ hx
  obtain ⟨w, rfl⟩ := (Module.Flat.lTensor_exact M g.exact_subtype_ker_map x).mp hg
  clear hx hg
  induction w using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨u, hu, hfu⟩ := ha
    obtain ⟨v, hv, hfv⟩ := hb
    exact ⟨u + v, Submodule.add_mem _ hu hv, by rw [map_add, map_add, map_add, hfu, hfv]⟩
  | tmul m y =>
    have hy : f y ∈ (I ^ (n + k) • ⊤ : Submodule R P) :=
      (Submodule.Quotient.mk_eq_zero _).mp y.property
    obtain ⟨z, hz, hfz⟩ := hk n y hy
    refine ⟨m ⊗ₜ[R] z, ?_, by simp [hfz]⟩
    have h : m ⊗ₜ[R] z ∈ Submodule.map (TensorProduct.mk R M N m)
        (I ^ n • ⊤ : Submodule R N) := ⟨z, hz, rfl⟩
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h

private theorem lift_of_strict {f : L →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (he : Function.Exact f g)
    (h₁ : Strict I f) (h₂ : Strict I g)
    (x : AdicCompletion I N) (hx : AdicCompletion.map I g x = 0) :
    ∃ y : AdicCompletion I L, AdicCompletion.map I f y = x := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  have approx (n : ℕ) : ∃ a : L, (I ^ n • ⊤ : Submodule R N).mkQ (f a) = x.val n := by
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ (x.val (n + j))
    have hgu : g u ∈ (I ^ (n + j) • ⊤ : Submodule R P) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      have h := congrArg (fun z : AdicCompletion I P => z.val (n + j)) hx
      dsimp only [AdicCompletion.map_val_apply] at h
      rw [← hu] at h
      exact h
    obtain ⟨v, hv, hvu⟩ := hj n u hgu
    obtain ⟨a, ha⟩ := (he (u - v)).mp (by rw [map_sub, hvu, sub_self])
    refine ⟨a, ?_⟩
    rw [ha, map_sub, show (I ^ n • ⊤ : Submodule R N).mkQ v = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hv, sub_zero,
      ← x.prop (Nat.le_add_right n j), ← hu]
    rfl
  choose a ha using approx
  have good (m n : ℕ) (hmn : m ≤ n) :
      (I ^ m • ⊤ : Submodule R N).mkQ (f (a n)) = x.val m := by
    rw [← x.prop hmn, ← ha n]
    rfl
  refine ⟨⟨fun n => (I ^ n • ⊤ : Submodule R L).mkQ (a (n + i)), ?_⟩, ?_⟩
  · intro m n hmn
    change Submodule.Quotient.mk (p := (I ^ m • ⊤ : Submodule R L)) (a (n + i)) =
      Submodule.Quotient.mk (a (m + i))
    rw [Submodule.Quotient.eq]
    have h : f (a (n + i) - a (m + i)) ∈ (I ^ (m + i) • ⊤ : Submodule R N) := by
      rw [map_sub, ← Submodule.Quotient.eq]
      exact (good _ _ (Nat.add_le_add_right hmn i)).trans (ha _).symm
    obtain ⟨w, hw, heq⟩ := hi m _ h
    exact hf heq ▸ hw
  · exact AdicCompletion.ext fun n => good n _ (Nat.le_add_right n i)

private theorem flat_completion [IsNoetherianRing R] [Module.Flat R M] :
    Module.Flat R (AdicCompletion I M) := by
  rw [Module.Flat.iff_lTensor_injective']
  intro J
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R J
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective (AdicCompletion I M) hf x
  let g := J.subtype ∘ₗ f
  have he : Function.Exact f.ker.subtype g :=
    f.exact_subtype_ker_map.comp_injective _ J.subtype_injective (map_zero _)
  have hg : AdicCompletion.map I (g.lTensor M) (compare I M _ z) = 0 := by
    rw [← compare_natural, LinearMap.lTensor_comp_apply, hx, map_zero]
  obtain ⟨y, hy⟩ := lift_of_strict I
    (Module.Flat.lTensor_preserves_injective_linearMap _ f.ker.subtype_injective)
    (Module.Flat.lTensor_exact M he) (strict_lTensor I M _) (strict_lTensor I M _) _ hg
  obtain ⟨w, rfl⟩ := compare_surjective I M y
  rw [← compare_natural] at hy
  rw [← (compare_free I M n).1 hy, ← LinearMap.lTensor_comp_apply,
    f.exact_subtype_ker_map.linearMap_comp_eq_zero]
  simp

end Completion

/-- The `p`-adic completion of a flat algebra over a Noetherian ring is flat. -/
public theorem complete_flat (R B : Type*) [CommRing R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] [Module.Flat R B] (p : ℕ) :
    Module.Flat R (AdicCompletion (Ideal.span {(p : B)}) B) := by
  let I : Ideal R := Ideal.span {(p : R)}
  have h : I.map (algebraMap R B) = Ideal.span {(p : B)} := by simp [I, Ideal.map_span]
  rw [← h]
  have := Completion.flat_completion I B
  exact Module.Flat.of_linearEquiv (AdicCompletion.restrictScalarsEquiv B I)

end DirectSummandAux.Internal
