/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination

/-! # The maximal ideal at the origin of the affine cusp -/

namespace MetaMathlibExt
open Polynomial

noncomputable section

private abbrev R (k : Type*) [Field k] := Algebra.adjoin k ({X^2, X^3} : Set k[X])
private abbrev ev (k : Type*) [Field k] := (evalRingHom (0:k)).comp (R k).val.toRingHom
private abbrev a (k : Type*) [Field k] : R k := ⟨X^2, Algebra.subset_adjoin (by simp)⟩
private abbrev b (k : Type*) [Field k] : R k := ⟨X^3, Algebra.subset_adjoin (by simp)⟩
private abbrev M (k : Type*) [Field k] := RingHom.ker (ev k)

private instance primeKerCusp (k : Type*) [Field k] : (M k).IsPrime := RingHom.ker_isPrime _

private lemma coeff1 {k : Type*} [Field k] (f : R k) : (f.val).coeff 1 = 0 := by
  obtain ⟨f,hf⟩ := f
  change f.coeff 1 = 0
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | h
    · simp [coeff_X_pow]
    · rcases h with rfl; simp [coeff_X_pow]
  | algebraMap r => simp [algebraMap_eq]
  | add x y hx hy h k => simp [h,k]
  | mul x y hx hy h k => simp [mul_coeff_one,h,k]

private lemma gens (k : Type*) [Field k] : M k = Ideal.span {a k,b k} := by
  let I := Ideal.span {a k,b k}
  let π := Ideal.Quotient.mk I
  have E (f : R k) : π f = π (algebraMap k (R k) (ev k f)) := by
    obtain ⟨f,hf⟩ := f
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | h
      · have Z : π (a k) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
        simpa [ev,evalRingHom] using Z
      · rcases h with rfl
        have Z : π (b k) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
        simpa [ev,evalRingHom] using Z
    | algebraMap r => simp [ev,evalRingHom,algebraMap_eq]; rfl
    | add x y hx hy h₁ h₂ =>
      change π (⟨x,hx⟩ + ⟨y,hy⟩) = π (algebraMap k _ (ev k (⟨x,hx⟩ + ⟨y,hy⟩)))
      simp only [map_add,h₁,h₂]
    | mul x y hx hy h₁ h₂ =>
      change π (⟨x,hx⟩ * ⟨y,hy⟩) = π (algebraMap k _ (ev k (⟨x,hx⟩ * ⟨y,hy⟩)))
      simp only [map_mul,h₁,h₂]
  apply le_antisymm
  · intro f hf; apply (Ideal.Quotient.eq_zero_iff_mem).mp; change π f = 0
    rw [E f,show ev k f = 0 from hf,map_zero,map_zero]
  · apply Ideal.span_le.mpr; rintro t (rfl | h)
    · change eval 0 (X^2 : k[X]) = 0; simp
    · rcases h with rfl; change eval 0 (X^3 : k[X]) = 0; simp

private lemma compare {T : Type*} [CommRing T] [IsDomain T] [IsLocalRing T] (x y : T)
    (hx : x ≠ 0) (h : (Ideal.span {x,y}).IsPrincipal) : x ∣ y ∨ y ∣ x := by
  obtain ⟨d,hd⟩ := h.principal; change Ideal.span {x,y} = Ideal.span {d} at hd
  have dx : d ∣ x := Ideal.mem_span_singleton.mp
    (hd ▸ Ideal.subset_span (by simp : x ∈ ({x,y}:Set T)))
  have dy : d ∣ y := Ideal.mem_span_singleton.mp
    (hd ▸ Ideal.subset_span (by simp : y ∈ ({x,y}:Set T)))
  obtain ⟨s,es⟩ := dx; obtain ⟨t,et⟩ := dy
  obtain ⟨u,v,e⟩ := Ideal.mem_span_pair.mp (hd.symm ▸ Ideal.mem_span_singleton_self d)
  have nd : d ≠ 0 := fun H ↦ hx (by rw [es,H,zero_mul])
  have E : u*s+v*t=1 := mul_left_cancel₀ nd (by rw [es,et] at e; linear_combination e)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one E with H | H
  · exact Or.inl (es ▸ et ▸ mul_dvd_mul_left d ((isUnit_of_mul_isUnit_right H).dvd))
  · exact Or.inr (et ▸ es ▸ mul_dvd_mul_left d ((isUnit_of_mul_isUnit_right H).dvd))

private lemma localNonprincipal (k : Type*) [Field k] :
    ¬ ((M k).map (algebraMap (R k) (Localization.AtPrime (M k)))).IsPrincipal := by
  let T := Localization.AtPrime (M k)
  let F := algebraMap (R k) T
  have inj := IsLocalization.injective T (M k).primeCompl_le_nonZeroDivisors
  have rel {u v : R k} (h : F u ∣ F v) : ∃ s : (M k).primeCompl, ∃ r : R k, v*s = u*r := by
    obtain ⟨q,hq⟩ := h
    obtain ⟨⟨r,s⟩,h⟩ := IsLocalization.surj (M k).primeCompl q
    refine ⟨s,r,inj ?_⟩; change F (v*s)=F (u*r); rw [map_mul,map_mul,hq,mul_assoc,h]
  intro h
  have spanEq : (M k).map F = Ideal.span {F (a k), F (b k)} := by
    calc (M k).map F = (Ideal.span {a k,b k}).map F := congrArg (Ideal.map F) (gens k)
         _ = _ := by rw [Ideal.map_span,Set.image_pair]
  rw [spanEq] at h
  have nz : a k ≠ 0 := fun e ↦ (pow_ne_zero 2 X_ne_zero) (congrArg Subtype.val e)
  rcases compare (T := T) (F (a k)) (F (b k)) ((map_ne_zero_iff F inj).mpr nz) h with ab | ba
  · obtain ⟨s,r,h⟩ := rel ab
    have E := congrArg Subtype.val h
    change (X:k[X])^3*s.val.val = X^2*r.val at E
    have H : X*s.val.val = r.val := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (by
      calc (X:k[X])^2*(X*s.val.val) = X^3*s.val.val := by ring
           _ = _ := E)
    have z := congrArg (fun p : k[X] ↦ p.coeff 1) H
    rw [coeff_X_mul, coeff1, coeff_zero_eq_eval_zero] at z
    exact s.property z
  · obtain ⟨s,r,h⟩ := rel ba
    have E := congrArg Subtype.val h
    change (X:k[X])^2*s.val.val = X^3*r.val at E
    have H : s.val.val = X*r.val := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) (by
      calc (X:k[X])^2*s.val.val = X^3*r.val := E
           _ = _ := by ring)
    apply s.property; change eval 0 s.val.val = 0; simp [H]

/-- **The ideal of the cuspidal origin is not principal, even after localization there.**
Over any field $k$, let $R=k[t^2,t^3]$ inside $k[t]$. Evaluation at zero has maximal ideal
$\mathfrak m=(t^2,t^3)$ as its kernel. Neither $\mathfrak m$ nor its extension to the local ring
$R_{\mathfrak m}$ can be generated by a single element.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 17, §5.2, worked example, pp. 316–317. -/
public theorem cusp_origin_local_maximal_ideal_nonprincipal (k : Type*) [Field k] :
    let A := Algebra.adjoin k ({X ^ 2, X ^ 3} : Set k[X])
    let m := RingHom.ker ((evalRingHom (0:k)).comp A.val.toRingHom)
    letI : m.IsPrime := RingHom.ker_isPrime _
    m = Ideal.span {⟨X^2,Algebra.subset_adjoin (by simp)⟩,⟨X^3,Algebra.subset_adjoin (by simp)⟩} ∧
    m.IsMaximal ∧ ¬ m.IsPrincipal ∧
      ¬ (m.map (algebraMap A (Localization.AtPrime m))).IsPrincipal := by
  refine ⟨gens k,RingHom.ker_isMaximal_of_surjective _ ?_,?_,localNonprincipal k⟩
  · intro x; exact ⟨algebraMap k (R k) x,by simp [evalRingHom,algebraMap_eq]⟩
  · intro h; apply localNonprincipal k; obtain ⟨z,hz⟩ := h.principal
    change M k = Ideal.span {z} at hz
    let F := algebraMap (R k) (Localization.AtPrime (M k))
    have mapped := congrArg (Ideal.map F) hz
    rw [Ideal.map_span,Set.image_singleton] at mapped
    exact ⟨F z,mapped⟩

end

end MetaMathlibExt
