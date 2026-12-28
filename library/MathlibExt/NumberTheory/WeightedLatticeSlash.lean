/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassCurveUniformizationMetric
import Mathlib.Tactic

/-!
# Homogeneous functions of lattices and the modular transformation law

## References

* J. S. Milne, *Modular Functions and Modular Forms*, Lemma 4.6.
-/

open Complex Set UpperHalfPlane
open scoped MatrixGroups Pointwise UpperHalfPlane
namespace PeriodPair

/-- **The lattice with oriented periods $(u\tau,u)$ as a set of complex numbers.**

Source: J. S. Milne, *Modular Functions and Modular Forms*, v1.31, §4, Lemma 4.6,
pp. 49–50 (notation for the oriented lattice and transformation law). -/
public noncomputable def modularLattice (τ : ℍ) (u : ℂˣ) : Set ℂ :=
  u • ((ofTau τ τ.im_pos.ne').lattice : Set ℂ)

/-- **Full complex lattices, represented by their point sets, not by a chosen pair of periods.**

Source: J. S. Milne, *Modular Functions and Modular Forms*, v1.31, §4, Lemma 4.6,
pp. 49–50 (notation for the oriented lattice and transformation law). -/
public abbrev FullModularLattice := {L : Set ℂ // ∃ (τ : ℍ) (u : ℂˣ), modularLattice τ u = L}

/-- **The full lattice with oriented periods $(u\tau,u)$.**

Source: J. S. Milne, *Modular Functions and Modular Forms*, v1.31, §4, Lemma 4.6,
pp. 49–50 (notation for the oriented lattice and transformation law). -/
public noncomputable def modularLatticeAt (τ : ℍ) (u : ℂˣ) : FullModularLattice :=
  ⟨modularLattice τ u,τ,u,rfl⟩

private noncomputable def den (γ : SL(2, ℤ)) (z : ℍ) : ℂˣ := Units.mk0
  ((γ 1 0:ℂ)*z+γ 1 1) (ModularGroup.denom_apply γ z ▸ denom_ne_zero _ z)

private lemma transform (γ : SL(2, ℤ)) (x : ℍ) :
    ((γ • x : ℍ):ℂ) * (den γ x : ℂ) = (γ 0 0:ℂ)*x+γ 0 1 := by
  rw [coe_specialLinearGroup_apply]
  simp only [den,Units.val_mk0,algebraMap_int_eq,eq_intCast,ofReal_intCast]
  exact div_mul_cancel₀ _ (den γ x).ne_zero

private lemma changeBasis (x y : ℍ) (u v : ℂˣ) :
    modularLatticeAt x u=modularLatticeAt y v ↔ ∃ γ : SL(2, ℤ), y=γ • x ∧ v=u*den γ x := by
  let h : ℂˣ := u⁻¹*v
  have reduce : modularLatticeAt x u=modularLatticeAt y v ↔
      ((ofTau x x.im_pos.ne').lattice : Set ℂ) =
        (h:ℂ) • ((ofTau y y.im_pos.ne').lattice : Set ℂ) := by
    rw [Subtype.ext_iff]
    change u • ((ofTau x x.im_pos.ne').lattice : Set ℂ) =
      v • ((ofTau y y.im_pos.ne').lattice : Set ℂ) ↔ _
    change _ ↔ _=h • ((ofTau y y.im_pos.ne').lattice : Set ℂ)
    rw [show h • ((ofTau y y.im_pos.ne').lattice : Set ℂ) = u⁻¹ • (v • _) from
      mul_smul ..,eq_inv_smul_iff]
  rw [reduce]; constructor
  · intro H
    have gen {w : ℂ} (hw : w∈(ofTau y y.im_pos.ne').lattice) :
        ∃ m n : ℤ, (h:ℂ)*w=m+n*(x:ℂ) := by
      apply mem_lattice_ofTau.mp; change _∈((ofTau x x.im_pos.ne').lattice : Set ℂ)
      rw [H]; exact ⟨w,hw,rfl⟩
    obtain ⟨d,c,ed⟩ := gen (ofTau (y:ℂ) y.im_pos.ne').ω₁_mem_lattice
    obtain ⟨b,a,ea⟩ := gen (ofTau (y:ℂ) y.im_pos.ne').ω₂_mem_lattice
    change (h:ℂ)*1=d+c*(x:ℂ) at ed; rw [mul_one] at ed
    change (h:ℂ)*(y:ℂ)=b+a*(x:ℂ) at ea
    have V := covolume_eq_of_lattice_eq_smul h.ne_zero H
    rw [covolume_ofTau_upperHalfPlane,covolume_ofTau_upperHalfPlane,Complex.sq_norm,ed,
      Complex.normSq_apply] at V
    rw [ed] at ea
    have er := congrArg Complex.re ea; have ei := congrArg Complex.im ea
    simp only [Complex.mul_re,Complex.add_re,Complex.intCast_re,Complex.mul_im,Complex.add_im,
      Complex.intCast_im,coe_re,coe_im,zero_mul,sub_zero,add_zero,zero_add] at V er ei
    have E : ((a:ℝ)*d-b*c)*x.im=x.im := by
      linear_combination (c:ℝ)*x.im*er-((d:ℝ)+c*x.re)*ei-V
    have d1 : a*d-b*c=1 := by
      exact_mod_cast (mul_right_cancel₀ x.im_pos.ne' (E.trans (one_mul _).symm))
    let γ : SL(2, ℤ) := ⟨!![a,b;c,d],by rwa [Matrix.det_fin_two_of]⟩
    have Hden : (den γ x:ℂ)=h := by change (c:ℂ)*x+d=h; rw [ed,add_comm]
    refine ⟨γ,?_,?_⟩
    · apply UpperHalfPlane.ext; apply mul_right_cancel₀ (den γ x).ne_zero
      rw [transform,Hden,ed]; change _=(a:ℂ)*x+b; linear_combination ea
    · rw [show den γ x=h from Units.ext Hden]; simp [h]
  · rintro ⟨γ,rfl,rfl⟩; have hc : h=den γ x := by simp [h]
    rw [hc]
    let a := γ 0 0; let b := γ 0 1; let c := γ 1 0; let d := γ 1 1
    have det : (a:ℂ)*d-b*c=1 := by
      exact_mod_cast (by simpa only [Matrix.det_fin_two] using γ.det_coe : a*d-b*c=1)
    have E := transform γ x; change ((γ • x : ℍ):ℂ)*(den γ x:ℂ)=(a:ℂ)*x+b at E
    have F : (den γ x:ℂ)=(c:ℂ)*x+d := rfl
    ext w; constructor
    · intro hw; obtain ⟨m,n,rfl⟩ := mem_lattice_ofTau.mp hw
      refine ⟨_,mem_lattice_ofTau.mpr ⟨m*a-n*b,n*d-m*c,rfl⟩,?_⟩
      change (den γ x:ℂ)*_= _; push_cast
      linear_combination ((n:ℂ)*d-m*c)*E+((m:ℂ)*a-n*b)*F+((m:ℂ)+n*x)*det
    · rintro ⟨z,hz,rfl⟩; obtain ⟨m,n,rfl⟩ := mem_lattice_ofTau.mp hz
      apply mem_lattice_ofTau.mpr; refine ⟨m*d+n*b,m*c+n*a,?_⟩
      change (den γ x:ℂ)*_= _; push_cast; linear_combination (n:ℂ)*E+(m:ℂ)*F

/-- **Functions of weight $w$ on full lattices**: $F(u\Lambda)=u^{-w}F(\Lambda)$, i.e. homogeneous
of degree $-w$.

Source: J. S. Milne, *Modular Functions and Modular Forms*, v1.31, §4, Lemma 4.6,
pp. 49–50 (notation for the oriented lattice and transformation law). -/
public noncomputable def homogeneousLatticeSpace (w : ℤ) :
    Submodule ℂ (FullModularLattice → ℂ) where
  carrier := {F | ∀ z u, F (modularLatticeAt z u)=(u:ℂ)^(-w)*F (modularLatticeAt z 1)}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg z u; simp [hf z u,hg z u,mul_add]
  smul_mem' := by intro c f hf z u; simp [hf z u,smul_eq_mul]; ring

/-- **Functions satisfying just the full modular transformation law of weight $w$.**

Source: J. S. Milne, *Modular Functions and Modular Forms*, v1.31, §4, Lemma 4.6,
pp. 49–50 (notation for the oriented lattice and transformation law). -/
public noncomputable def fullModularLawSpace (w : ℤ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∀ γ z, f (γ • z)=(den γ z:ℂ)^w*f z}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg γ z; change f (γ • z)+g (γ • z)=_*(_+_); rw [hf γ z,hg γ z,mul_add]
  smul_mem' := by intro c f hf γ z; change c*f (γ • z)=_*(c*_); rw [hf γ z]; ring

/-- **Homogeneous lattice functions are equivalent to functions satisfying the modular law.**
Evaluation at the periods $(\tau,1)$ is linear and invertible. Its inverse evaluated in an
oriented basis $(u\tau,u)$ multiplies the upper-half-plane value by $u^{-2k}$. Neither space
imposes a holomorphy or cusp condition.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, Lemma 4.6 and formulas (3)–(4), pp. 49–50. The transformation and inverse formulas are stated there; the linear packaging is derived here. -/
public theorem weighted_lattice_functions_slash_equivalence (k : ℤ) :
    ∃ E : homogeneousLatticeSpace (2*k) ≃ₗ[ℂ] fullModularLawSpace (2*k),
      (∀ F z, (E F).val z=F.val (modularLatticeAt z 1)) ∧
      ∀ f z u, (E.symm f).val (modularLatticeAt z u)=(u:ℂ)^(-(2*k))*f.val z := by
  classical
  let w := 2*k
  let M : homogeneousLatticeSpace w →ₗ[ℂ] fullModularLawSpace w := {
    toFun := fun F => ⟨fun z => F.val (modularLatticeAt z 1),by
      intro γ z; have h := (changeBasis z (γ • z) 1 (den γ z)).mpr ⟨γ,rfl,by simp⟩
      have eq := F.property (γ • z) (den γ z); rw [←h] at eq
      change F.val (modularLatticeAt (γ • z) 1)=_*F.val (modularLatticeAt z 1)
      rw [eq,zpow_neg]; field_simp⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective M := by
    intro F G eq; ext L; obtain ⟨z,u,h⟩ := L.property
    have e : modularLatticeAt z u=L := Subtype.ext h
    rw [←e,F.property z u,G.property z u]; exact congrArg (_ * ·) (congrArg (fun q => q.val z) eq)
  have surj : Function.Surjective M := by
    intro f
    let val := fun (z:ℍ) (u:ℂˣ) => (u:ℂ)^(-w)*f.val z
    have well {z t u v} (e : modularLatticeAt z u=modularLatticeAt t v) : val z u=val t v := by
      obtain ⟨γ,rfl,rfl⟩ := (changeBasis ..).mp e
      change (u:ℂ)^(-w)*f.val z=((u:ℂ)*(den γ z:ℂ))^(-w)*f.val (γ • z)
      rw [f.property γ z,mul_zpow,zpow_neg,zpow_neg]; field_simp
    choose τ U H using fun L : FullModularLattice => L.property
    let F := fun L => val (τ L) (U L)
    have eval (z u) : F (modularLatticeAt z u)=val z u := well (Subtype.ext (H _))
    refine ⟨⟨F,?_⟩,?_⟩
    · intro z u; rw [eval,eval]; simp [val]
    · ext z; change F (modularLatticeAt z 1)=_; rw [eval]; simp [val]
  let E := LinearEquiv.ofBijective M ⟨inj,surj⟩
  refine ⟨E,fun _ _ => rfl,?_⟩; intro f z u; rw [(E.symm f).property z u]
  exact congrArg (_ * ·) (congrArg (fun q => q.val z) (E.apply_symm_apply f))

end PeriodPair
