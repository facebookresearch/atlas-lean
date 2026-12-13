/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SerreProfiles
open WeierstrassCurve

/-- The integral equations of conductor 455 and 2926, respectively. -/
@[expose] public def model : Bool → WeierstrassCurve ℤ
  | false => ⟨1,-1,0,-50,111⟩
  | true => ⟨1,-1,1,1934,-1935⟩
private def factors : Bool → List ℕ
  | false => [5,5,5,7,7,7,7,13]
  | true => [2,2,2,2,2,2,2,2,7,7,7,11,11,11,11,19,19]
private lemma factorList (j : Bool) : (model j).Δ.natAbs.primeFactorsList = factors j := by
  cases j <;> decide +kernel
private lemma minimal (j : Bool) (E : WeierstrassCurve ℤ) (C : VariableChange ℚ)
    (h : C • (model j).map (Int.castRingHom ℚ) = E.map (Int.castRingHom ℚ)) :
    ∃ m : ℤ, 0 < m ∧ E.Δ = m * (model j).Δ := by
  let W := model j; let q : ℚ := (C.u⁻¹ : ℚˣ)
  have hd : (E.Δ:ℚ)=q^12*W.Δ := by
    simpa only [variableChange_Δ,map_Δ,Int.coe_castRingHom,q,W] using
      (congrArg WeierstrassCurve.Δ h).symm
  have hc : (E.c₄:ℚ)=q^4*W.c₄ := by
    simpa only [variableChange_c₄,map_c₄,Int.coe_castRingHom,q,W] using
      (congrArg WeierstrassCurve.c₄ h).symm
  have cp : IsCoprime W.Δ (W.c₄^3) := by cases j <;> decide +kernel
  obtain ⟨a,b,hab⟩ := cp
  have ab : (a:ℚ)*W.Δ+b*(W.c₄:ℚ)^3=1 := by exact_mod_cast hab
  let m := a*E.Δ+b*E.c₄^3
  have e : (m:ℚ)=q^12 := by dsimp [m]; push_cast; rw [hd,hc]; linear_combination q^12*ab
  have nz : q ≠ 0 := Units.ne_zero C.u⁻¹
  have hm : 0<(m:ℚ) := e ▸ (by positivity)
  exact ⟨m,by exact_mod_cast hm,by exact_mod_cast (hd.trans (congrArg (· * (W.Δ:ℚ)) e.symm))⟩

/-- Curve, residue characteristic, singular coordinates, and rational tangent slopes. -/
@[expose] public def fiberData : Fin 7 → Bool × ℕ × ℤ × ℤ × List ℤ :=
  ![(false,5,3,1,[]),(false,7,6,4,[]),(false,13,12,7,[]),(true,2,1,1,[0,1]),
    (true,7,6,0,[]),(true,11,1,10,[1,9]),(true,19,7,15,[4,14])]
/-- The quadratic term of the Weierstrass equation translated to a singular point. -/
@[expose] public def tangent {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x u v : R) :=
  v^2+W.a₁*u*v-(3*x+W.a₂)*u^2
private def poly {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) :=
  y^2+W.a₁*x*y+W.a₃*y-(x^3+W.a₂*x^2+W.a₄*x+W.a₆)
private def singular {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) :=
  poly W x y=0 ∧ W.a₁*y=3*x^2+2*W.a₂*x+W.a₄ ∧ 2*y+W.a₁*x+W.a₃=0
private lemma sing {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y ↔ singular W x y := by
  rw [Affine.nonsingular_iff',Affine.equation_iff']; unfold singular poly
  simp only [sub_ne_zero]; tauto
private lemma translate {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y u v : R)
    (h : singular W x y) : poly W (x+u) (y+v) = tangent W x u v-u^3 := by
  obtain ⟨h0,h1,h2⟩ := h; unfold poly at *; unfold tangent
  linear_combination h0+u*h1+v*h2
private abbrev valid (j : Bool) (p : ℕ) (a b : ℤ) (s : List ℤ) :=
  let W := (model j).map (Int.castRingHom (ZMod p))
  (∀ x y : ZMod p, singular W x y ↔ x=a ∧ y=b) ∧
    (∀ m : ZMod p, tangent W a 1 m=0 ↔ m∈s.map (Int.cast : ℤ → ZMod p))
private lemma fiber (i : Fin 7) : let (j,p,a,b,s) := fiberData i; valid j p a b s := by
  fin_cases i
  · change valid false 5 3 1 []; unfold valid singular; decide +kernel
  · change valid false 7 6 4 []; unfold valid singular; decide +kernel
  · change valid false 13 12 7 []; unfold valid singular; decide +kernel
  · change valid true 2 1 1 [0,1]; unfold valid singular; decide +kernel
  · change valid true 7 6 0 []; unfold valid singular; decide +kernel
  · change valid true 11 1 10 [1,9]; unfold valid singular; decide +kernel
  · change valid true 19 7 15 [4,14]; unfold valid singular; decide +kernel
private def profile (ℓ : ℕ) (L : List ℕ) :=
  ((L.eraseDups.filter (fun p => decide (p≠ℓ ∧ ¬ℓ∣L.count p))).prod,
    if ℓ∣L.count ℓ then 2 else ℓ+1)
/-- For odd primes $ℓ$, the predicted prime-to-$ℓ$ conductor and weight under the
semistable rule below; values at other inputs are placeholders. -/
@[expose] public def target (j : Bool) (ℓ : ℕ) : ℕ × ℕ :=
  if j then
    if ℓ=3 then (418,2) else if ℓ=7 then (418,8) else if ℓ=11 then (266,12) else
      if ℓ=19 then (154,20) else (2926,2)
  else if ℓ=3 then (91,2) else if ℓ=5 then (91,6) else if ℓ=7 then (65,8) else
    if ℓ=13 then (35,14) else (455,2)
private lemma large (j : Bool) (ℓ : ℕ) (h : 19 < ℓ) : profile ℓ (factors j)=target j ℓ := by
  have ne (p : ℕ) (hp : p≤19) : p≠ℓ := by omega
  have nd (n : ℕ) (hn : 0<n) (hn' : n≤8) : ¬ℓ∣n := fun H => by have := Nat.le_of_dvd hn H; omega
  have ct : (factors j).count ℓ=0 := by
    apply List.count_eq_zero.mpr; cases j <;> simp [factors] <;> omega
  have kept (v : ℕ) (hv : v ∈ (factors j).eraseDups) : v ≠ ℓ ∧ ¬ℓ ∣ (factors j).count v := by
    have cond : ∀ i : Bool, (factors i).eraseDups.all (fun k =>
        decide (k≤19 ∧ 0<(factors i).count k ∧ (factors i).count k≤8)) = true := by decide +kernel
    have ⟨b,c,d⟩ := of_decide_eq_true ((List.all_eq_true.mp (cond j)) v hv)
    exact ⟨ne v b, nd _ c d⟩
  have filt := List.filter_eq_self.mpr (fun v h => decide_eq_true (kept v h))
  unfold profile; rw [filt,ct,ite_eq_left (dvd_zero ℓ)]
  have na (p : ℕ) (hp : p ≤ 19) : ℓ ≠ p := (ne p hp).symm
  have out : target j ℓ=if j then (2926,2) else (455,2) := by
    cases j <;> simp [target,na _ (by decide : 3≤19),na _ (by decide : 5≤19),
    na _ (by decide : 7≤19),na _ (by decide : 11≤19),na _ (by decide : 13≤19),
    na _ (by decide : 19≤19)]
  rw [out]; cases j <;> decide +kernel
private lemma classify (j : Bool) (ℓ : ℕ) (hp : ℓ.Prime) (ho : ℓ ≠ 2) :
    profile ℓ (factors j)=target j ℓ := by
  by_cases h : ℓ<20
  · exact (by decide +kernel : ∀ (j : Bool) (p : Fin 20), p.val.Prime → p.val≠2 →
      profile p.val (factors j)=target j p.val) j ⟨ℓ,h⟩ hp ho
  · exact large j ℓ (by omega)
end SerreProfiles
open SerreProfiles WeierstrassCurve

/-- **Equal Serre levels with different weights at conductors 455 and 2926.**
For the integral equations with coefficients (1,−1,0,−50,111) and (1,−1,1,1934,−1935),
the minimal discriminants are 5³·7⁴·13 and −2⁸·7³·11⁴·19². Every bad fiber is nodal;
the first has no split nodes and the second splits at 2, 11 and 19 but not at 7.
For an odd prime ℓ assume the torsion representation is irreducible and use the semistable
local rule: a bad prime away from ℓ contributes once unless ℓ divides its discriminant
valuation; finite flatness at ℓ means that ℓ divides its valuation. Take weight 2 in the
finite-flat case and ℓ+1 otherwise. The first curve has level 91 at 3 and 5, with weights 2
and 6; the second has level 418 at 3 and 7, with weights 2 and 8. The full profiles include
every odd irreducible prime, without assuming a modularity or level-lowering conclusion.

Source: K. Ribet and W. Stein, *Lectures on Serre’s conjectures*, posed as
[Exercise 17, p. 55](https://wstein.org/papers/serre/ribet-stein.pdf#page=59); local rule in
[Theorem 2.10, p. 30](https://wstein.org/papers/serre/ribet-stein.pdf#page=34).
The tangent directions and minimality are computed here. -/
public theorem equal_serre_levels_with_different_weights_at_conductors_455_and_2926 :
    (∀ j, let W := model j
      (W.c₄,W.Δ)=(if j then (-92847,-(2^8*7^3*11^4*19^2)) else (2409,5^3*7^4*13)) ∧
      (∀ (E : WeierstrassCurve ℤ) (C : VariableChange ℚ),
        C • W.map (Int.castRingHom ℚ)=E.map (Int.castRingHom ℚ) → ∃ m : ℤ, 0<m ∧ E.Δ=m*W.Δ) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ≠2 → let D := W.Δ.natAbs
        ((D.primeFactorsList.eraseDups.filter
          (fun p => decide (p≠ℓ ∧ ¬ℓ∣D.factorization p))).prod,
          if ℓ∣D.factorization ℓ then 2 else ℓ+1)=target j ℓ) ∧
    ∀ i : Fin 7, let (j,p,a,b,s) := fiberData i
      let W := (model j).map (Int.castRingHom (ZMod p))
      (∀ x y : ZMod p, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y ↔ x=a ∧ y=b) ∧
      (∀ m : ZMod p, tangent W a 1 m=0 ↔ m∈s.map (Int.cast : ℤ → ZMod p)) ∧
      (∀ u v : ZMod p, let x := a+u; let y := b+v
        y^2+W.a₁*x*y+W.a₃*y-(x^3+W.a₂*x^2+W.a₄*x+W.a₆)=tangent W a u v-u^3) := by
  constructor
  · intro j; refine ⟨by cases j <;> decide +kernel,minimal j,?_⟩
    intro ℓ hp ho
    simpa only [profile,← Nat.primeFactorsList_count_eq,factorList] using classify j ℓ hp ho
  · intro i; generalize e : fiberData i = d; obtain ⟨j,p,a,b,s⟩ := d
    have h := fiber i; rw [e] at h; dsimp only at h ⊢
    exact ⟨fun x y => (sing _ _ _).trans (h.1 x y),h.2,
      fun u v => translate _ _ _ u v ((h.1 _ _).mpr ⟨rfl,rfl⟩)⟩

end MetaMathlibExt
