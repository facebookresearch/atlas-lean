/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The sign of a complex-conjugation factor set

## References

* J. S. Milne, *Class Field Theory*, IV, §4, p. 139.
-/

namespace groupCohomology
open ComplexConjugate CategoryTheory
private abbrev G := ℂ ≃ₐ[ℝ] ℂ
private abbrev M := Additive ℂˣ
private noncomputable instance realConjugationSignH2DecEq : DecidableEq G := Classical.decEq _
private def uv (x : M) : ℂˣ := x.toMul
private def cv (x : M) : ℂ := uv x
private noncomputable abbrev σ : G := Complex.conjAe
private noncomputable def ρ : Representation ℤ G M where
  toFun g := (MonoidHom.toAdditive (Units.map g.toMonoidHom)).toIntLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl
private noncomputable abbrev A := Rep.of ρ
private lemma casesG (g : G) : g=1 ∨ g=σ := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h|h
  · exact Or.inl (AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
  · exact Or.inr (AlgEquiv.ext (fun x => DFunLike.congr_fun h x))
private lemma sn : σ≠1 := by
  intro h; have H := DFunLike.congr_fun h Complex.I
  change conj Complex.I=Complex.I at H; norm_num [Complex.ext_iff] at H
private lemma ss : σ*σ=1 := AlgEquiv.ext fun x => Complex.conj_conj x
private noncomputable abbrev tag (s : ℤˣ) : M :=
  Additive.ofMul (Units.map (Int.castRingHom ℂ).toMonoidHom s)
private lemma cv_tag (s : ℤˣ) : cv (tag s)=((s:ℤ):ℂ) := rfl
private lemma cv_plus (x y : M) : cv (x+y)=cv x*cv y := rfl
private lemma cv_minus (x y : M) : cv (x-y)=cv x/cv y := Units.val_div_eq_div_val ..
private lemma cv_conj (x : M) : cv (A.ρ σ x)=conj (cv x) := rfl
private noncomputable def factor (s : ℤˣ) : cocycles₂ A := by
  classical
  let c : G × G → M := fun x => if x.1=σ ∧ x.2=σ then tag s else 0
  refine ⟨c,(mem_cocycles₂_def _).mpr ?_⟩; intro g h j
  have fix : A.ρ σ (tag s)=tag s  := by
    apply Additive.toMul.injective; apply Units.ext; change conj (((s:ℤ):ℂ))=((s:ℤ):ℂ); simp
  rcases casesG g with rfl|rfl <;> rcases casesG h with rfl|rfl <;> rcases casesG j with rfl|rfl <;>
    simp [c,ss,Ne.symm sn,fix]
private lemma fval (s : ℤˣ) (g h : G) : factor s (g,h)=if g=σ ∧ h=σ then tag s else 0 := rfl
private noncomputable def char : Additive ℤˣ →+ H2 A where
  toFun s := H2π A (factor s.toMul)
  map_zero' := by
    have e : factor 1=0 := by
      apply cocycles₂_ext; intro g h; rw [fval]; split
      · change tag 1=0; apply Additive.toMul.injective
        exact (Units.map (Int.castRingHom ℂ).toMonoidHom).map_one
      · rfl
    change H2π A (factor 1)=0; rw [e]; exact map_zero _
  map_add' s t := by
    rw [←map_add]; congr 1; apply cocycles₂_ext; intro g h
    change factor _ (g,h)=factor _ (g,h)+factor _ (g,h)
    simp only [fval]; split
    · apply Additive.toMul.injective
      exact (Units.map (Int.castRingHom ℂ).toMonoidHom).map_mul s.toMul t.toMul
    · simp
private lemma trivi : Function.Injective char := by
  apply (injective_iff_map_eq_zero _).mpr; intro s h; apply Additive.toMul.injective
  rcases Int.units_eq_one_or s.toMul with hs|hs; · exact hs
  change H2π A (factor s.toMul)=0 at h; rw [hs,H2π_eq_zero_iff] at h
  obtain ⟨b,hb⟩ := h
  have one := congrFun hb (1,1); rw [d₁₂_hom_apply,fval] at one
  have b1 : b 1=0 := by simpa [sn,Ne.symm sn] using one
  have two := congrFun hb (σ,σ); rw [d₁₂_hom_apply,fval,ss,b1,sub_zero,ite_eq_left (by simp)] at two
  let z := cv (b σ)
  have H := congrArg cv two
  rw [cv_plus,cv_conj,cv_tag] at H; change conj z*z=((-1:ℤˣ):ℤ) at H
  norm_num only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one] at H
  rw [mul_comm,Complex.mul_conj] at H
  have := congrArg Complex.re H; norm_num at this; linarith [Complex.normSq_nonneg z]
private lemma standard (c : cocycles₂ A) (norm : c (1, 1) = 0) :
    ∃ s : ℤˣ, H2π A c=char (Additive.ofMul s) ∧ ((cv (c (σ,σ))).re<0 ↔ s= -1) := by
  let z := cv (c (σ,σ))
  have conjz : conj z=z := by
    have eq := cocycles₂_ρ_map_inv_sub_map_inv c σ
    have si : σ⁻¹=σ := inv_eq_of_mul_eq_one_right ss
    rw [si,show c (σ,1)=0 by rw [cocycles₂_map_one_snd,norm,map_zero],
      norm,sub_self,sub_eq_zero] at eq
    exact congrArg cv eq
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp conjz
  have nr : r≠0 := fun e => (uv (c (σ,σ))).ne_zero (by change z=0; simp [hr,e])
  let s : ℤˣ := if r<0 then -1 else 1
  let w := Real.sqrt |r|; have nw : w≠0 := (Real.sqrt_pos.mpr (abs_pos.mpr nr)).ne'
  let W : M := Additive.ofMul (Units.mk0 (w:ℂ) (by exact_mod_cast nw))
  have val : A.ρ σ W+W=c (σ,σ)-tag s := by
    apply Additive.toMul.injective; apply Units.ext
    change cv (A.ρ σ W+W)=cv (c (σ,σ)-tag s)
    rw [cv_plus,cv_conj,cv_minus,cv_tag]
    change conj (w:ℂ)*w=z/((s:ℤ):ℂ); rw [Complex.conj_ofReal,hr]; norm_cast
    have sq : w*w=|r| := Real.mul_self_sqrt (abs_nonneg r)
    rcases lt_or_gt_of_ne nr with neg|pos
    · simp only [s,ite_eq_left neg,Units.val_neg,Units.val_one,
        Int.cast_neg,Int.cast_one,div_neg,div_one]
      simpa [abs_of_neg neg] using sq
    · simpa [s,not_lt.mpr pos.le,abs_of_pos pos] using sq
  refine ⟨s,(H2π_eq_iff c (factor s)).mpr ?_,?_⟩
  · let b := fun g : G => if g=σ then W else 0
    refine ⟨b,funext fun ⟨g,h⟩ => ?_⟩; change A.ρ g (b h)-b (g*h)+b g=c (g,h)-factor s (g,h)
    have l (x : G) : c (1,x)=0 := (cocycles₂_map_one_fst c x).trans norm
    have r (x : G) : c (x,1)=0 := by rw [cocycles₂_map_one_snd,norm,map_zero]
    rcases casesG g with rfl|rfl <;> rcases casesG h with rfl|rfl <;>
      simp [b,fval,ss,Ne.symm sn,l,r,val]
  · change z.re<0 ↔ _; rw [hr,Complex.ofReal_re]; dsimp [s]; split <;> simp_all
private lemma onto : Function.Surjective char := by
  intro u; refine H2_induction_on u (fun c => ?_)
  let b : G → M := fun _ => c (1,1)
  let B : cocycles₂ A := ⟨_,d₁₂_apply_mem_cocycles₂ b⟩
  have hb : H2π A B=0 := (H2π_eq_zero_iff B).mpr ⟨b,rfl⟩
  have hn : (c-B) (1,1)=0 := by
    change c (1,1)-(A.ρ 1 (c (1,1))-c (1*1,1)+c (1,1))=0; simp
  obtain ⟨s,hs,_⟩ := standard (c-B) hn
  have submap : H2π A (c-B)=H2π A c-H2π A B := (H2π A).hom.map_sub c B
  rw [submap,hb,sub_zero] at hs; exact ⟨Additive.ofMul s,hs.symm⟩

open scoped Classical in
/-- **The sign at conjugation identifies real degree-two cohomology and the Hamilton factor set.**
Let $\operatorname{Gal}(\mathbb C/\mathbb R)$ act on $\mathbb C^\times$. There is an isomorphism
from degree-two cohomology to $\{\pm1\}$ such that every normalized cocycle (value $1$ at the
pair of identities) has real nonzero value at the pair of conjugations, and its sign determines
its cohomology class: the class maps to $-1$ exactly when that value is negative. The factor set
equal to $-1$ at the pair of conjugations and $1$ elsewhere is a cocycle whose class maps to
$-1$. Separately, the multiplication $(z_1,z_2)(w_1,w_2)=(z_1w_1-z_2\bar w_2,
z_1w_2+z_2\bar w_1)$ on $\mathbb C\times\mathbb C$, which is the law $j^2=-1$, $jz=\bar zj$ on
$\mathbb C\oplus\mathbb Cj$, is carried to quaternion multiplication by an $\mathbb R$-linear
bijection $\mathbb C\times\mathbb C\to\mathbb H$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, II, Remark 1.19, p. 66 (normalized cocycles); IV, §4, p. 139 (the computation of
$H^2(\mathbb C/\mathbb R)$, the representing cocycle and the map sending $e_\iota$ to $j$); and
IV, Example 2.14(b), p. 130. -/
public theorem real_conjugation_h2_sign_and_hamilton_factor_set :
    ∃ r : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) (Additive ℂˣ),
      (∀ g z, (r g z).toMul=Units.map g.toMonoidHom z.toMul) ∧
      ∃ e : H2 (Rep.of r) ≃+ Additive ℤˣ,
        (∀ c : cocycles₂ (Rep.of r), c (1,1)=0 →
          let v : Additive ℂˣ := c (Complex.conjAe,Complex.conjAe)
          let z : ℂ := v.toMul
          z=↑z.re ∧ z≠0 ∧ ((e (H2π _ c)).toMul= -1 ↔ z.re<0)) ∧
        ∃ f : cocycles₂ (Rep.of r), (∀ g h, (Additive.toMul (α := ℂˣ) (f (g,h))) =
          if g=Complex.conjAe ∧ h=Complex.conjAe then -1 else 1) ∧ (e (H2π _ f)).toMul= -1 ∧
          ∃ q : (ℂ × ℂ) ≃ₗ[ℝ] Quaternion ℝ, ∀ z w : ℂ × ℂ,
            q (z.1*w.1-z.2*conj w.2,z.1*w.2+z.2*conj w.1)=q z*q w := by
  classical
  let e := AddEquiv.ofBijective char ⟨trivi,onto⟩
  refine ⟨ρ,fun _ _ => rfl,e.symm,?_,factor (-1),?_,?_,?_⟩
  · intro c h; dsimp only; obtain ⟨s,hs,he⟩ := standard c h
    rw [hs]; change _ ∧ _ ∧ ((e.symm (e (Additive.ofMul s))).toMul= -1 ↔ _)
    rw [e.symm_apply_apply]; refine ⟨?_,(uv (c _)).ne_zero,he.symm⟩
    have ec := cocycles₂_ρ_map_inv_sub_map_inv c σ
    rw [show σ⁻¹=σ from inv_eq_of_mul_eq_one_right ss,
      show c (σ,1)=0 by rw [cocycles₂_map_one_snd,h,map_zero],h,sub_self,sub_eq_zero] at ec
    have fix := congrArg (fun a : M => (a.toMul:ℂ)) ec
    obtain ⟨t,et⟩ := Complex.conj_eq_iff_real.mp fix; simp [et]
  · intro g h; rw [fval]; split
    · apply Units.ext; change cv (tag (-1)) = (-1:ℂ); rw [cv_tag]; norm_num
    · rfl
  · exact congrArg Additive.toMul (e.symm_apply_apply (Additive.ofMul (-1)))
  · let q : (ℂ × ℂ) ≃ₗ[ℝ] Quaternion ℝ := {
      toFun := fun (z,w) => ⟨z.re,z.im,w.re,w.im⟩
      invFun := fun x => (⟨x.re,x.imI⟩,⟨x.imJ,x.imK⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by ext <;> simp [Complex.real_smul]  }
    use q; intro z w; ext <;> simp [q,Complex.mul_re,Complex.mul_im] <;> ring

end groupCohomology
