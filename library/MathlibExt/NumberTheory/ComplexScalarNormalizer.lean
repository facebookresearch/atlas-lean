/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Normalizing the complex scalars in the real general linear group

Conjugating multiplication by $i$ inside the scalar subgroup gives a multiplier whose
square is $-1$. Its two possible values distinguish complex-linear from conjugate-linear maps.

## References

* Brian Conrad, Math 248B, *Complex structure and Shimura data*, Lemma 3.1, pp. 3–4,
  <https://math.stanford.edu/~conrad/248BPage/handouts/Cstructure.pdf>.
-/

namespace MathlibExt.NumberTheory

open Complex
open scoped ComplexConjugate

private abbrev PlaneAut := ℂ ≃ₗ[ℝ] ℂ
private noncomputable def scalar (u : ℂˣ) : PlaneAut where
  toFun x := u*x
  invFun x := (u⁻¹).val*x
  left_inv x := by simp
  right_inv x := by simp
  map_add' _ _ := mul_add ..
  map_smul' c z := by simp [Complex.real_smul]; ring

private noncomputable def ρ : ℂˣ →* PlaneAut where
  toFun := scalar
  map_one' := by ext z; change (1:ℂ)*z=z; simp
  map_mul' u v := by ext z; change (↑u*↑v)*z=↑u*(↑v*z); ring

private noncomputable abbrev J : PlaneAut := conjAe.toLinearEquiv
private lemma JJ : J*J=1 := by ext z; exact conj_conj z
private lemma JJinv : J⁻¹=J := by ext z; rfl
private lemma conjugates (u : ℂˣ) : J*ρ u*J⁻¹=ρ (Units.map conjAe.toMonoidHom u) := by
  ext z; change conj ((u:ℂ)*conj z)=conj (u:ℂ)*z; simp
private lemma jmem : J ∈ (Subgroup.normalizer (ρ.range : Set PlaneAut)) := by
  apply Subgroup.mem_normalizer_iff.mpr; intro g; constructor
  · rintro ⟨u,rfl⟩; exact ⟨_,(conjugates u).symm⟩
  · rintro ⟨u,hu⟩; refine ⟨_,(conjugates u).symm.trans ?_⟩
    rw [hu,JJinv]; simp only [← mul_assoc,JJ,one_mul]; rw [mul_assoc,JJ,mul_one]
private lemma jout : J ∉ ρ.range := by
  rintro ⟨u,h⟩; have e : (u:ℂ)*1=conj 1 := LinearEquiv.congr_fun h 1
  have i : (u:ℂ)*I=conj I := LinearEquiv.congr_fun h I
  simp at e; simp only [e,Units.val_one,one_mul,conj_I] at i
  exact I_ne_zero (by linear_combination i/2)

private lemma alternatives (f : PlaneAut)
    (hf : f ∈ (Subgroup.normalizer (ρ.range : Set PlaneAut))) :
    f ∈ ρ.range ∨ f*J ∈ ρ.range := by
  have h := (Subgroup.mem_normalizer_iff.mp hf (ρ (Units.mk0 I I_ne_zero))).mp ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := h
  have acts (z : ℂ) : f (I*z)=(v:ℂ)*f z := by
    have e := LinearEquiv.congr_fun hv (f z)
    change (v:ℂ)*f z=f (I*(f.symm (f z))) at e; simpa using e.symm
  have nz : f 1 ≠ 0 := by simp
  have E : (v:ℂ)^2=I^2 := by
    have H := acts (I*1); rw [← mul_assoc,I_mul_I,neg_one_mul,map_neg,acts] at H
    simp only [I_sq]; apply mul_right_cancel₀ nz; linear_combination -H
  let u := Units.mk0 (f 1) nz
  have rep (z : ℂ) : f z=(z.re:ℂ)*f 1+(z.im:ℂ)*((v:ℂ)*f 1) := by
    conv_lhs => rw [← re_add_im z]
    have A (r : ℝ) : f (r:ℂ)=(r:ℂ)*f 1 := by simpa [Complex.real_smul] using f.map_smul r (1:ℂ)
    rw [map_add,A,show (z.im:ℂ)*I=z.im • I from rfl,f.map_smul,Complex.real_smul]
    rw [show f I=(v:ℂ)*f 1 by simpa using acts 1]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ E with h|h
  · left; refine ⟨u,?_⟩; ext z; change u.val*z=f z
    rw [rep,h]; dsimp [u]; conv_lhs => rhs; rw [← re_add_im z]
    ring
  · right; refine ⟨u,?_⟩; ext z; change u.val*z=f (conj z)
    rw [rep,h]; simp only [conj_re,conj_im,ofReal_neg]; dsimp [u]
    conv_lhs => rhs; rw [← re_add_im z]
    ring

/-- **The normalizer of complex scalars has a second coset acting by conjugation.**
In the group of invertible real-linear maps on the complex line, the subgroup of nonzero
complex scalar multiplications has index two in its normalizer. Precisely its elements and
the maps $z\mapsto u\bar z$ normalize it, and the latter conjugate scalars to their conjugates.

Source: Brian Conrad, Math 248B, *Complex structure and Shimura data*, Lemma 3.1, pp. 3–4,
<https://math.stanford.edu/~conrad/248BPage/handouts/Cstructure.pdf>. This is the standard
complex-line model of the lemma. -/
public theorem complex_scalar_normalizer : ∃ r : ℂˣ →* (ℂ ≃ₗ[ℝ] ℂ),
    (∀ (u : ℂˣ) z, r u z = (u:ℂ)*z) ∧
    r.range.relIndex (Subgroup.normalizer (r.range : Set (ℂ ≃ₗ[ℝ] ℂ))) = 2 ∧
    (∀ f, f ∈ (Subgroup.normalizer (r.range : Set (ℂ ≃ₗ[ℝ] ℂ))) ↔
      f ∈ r.range ∨ ∃ u : ℂˣ, ∀ z, f z = (u:ℂ)*conj z) ∧
    ∀ u : ℂˣ, conjAe.toLinearEquiv * r u * conjAe.toLinearEquiv⁻¹ =
      r (Units.map conjAe.toMonoidHom u) := by
  refine ⟨ρ, fun _ _ ↦ rfl, ?_, ?_, conjugates⟩
  · apply Subgroup.relIndex_eq_two_iff.mpr; refine ⟨J,jmem,fun f hf ↦ ?_⟩
    rcases alternatives f hf with h|h
    · exact Or.inr ⟨h,fun hx ↦ jout ((ρ.range.mul_mem_cancel_left h).mp hx)⟩
    · exact Or.inl ⟨h,fun hx ↦ jout ((ρ.range.mul_mem_cancel_left hx).mp h)⟩
  · intro f; constructor
    · intro hf; rcases alternatives f hf with h|⟨u,h⟩
      · exact Or.inl h
      · right; refine ⟨u,fun z ↦ ?_⟩; have e := LinearEquiv.congr_fun h (conj z)
        change u.val*conj z=f (conj (conj z)) at e; simpa using e.symm
    · rintro (h|⟨u,h⟩)
      · exact ρ.range.le_normalizer h
      · have eq : f=ρ u*J := by ext z; exact h z
        rw [eq]
        exact (Subgroup.normalizer (ρ.range : Set PlaneAut)).mul_mem
          (ρ.range.le_normalizer ⟨_,rfl⟩) jmem

end MathlibExt.NumberTheory
