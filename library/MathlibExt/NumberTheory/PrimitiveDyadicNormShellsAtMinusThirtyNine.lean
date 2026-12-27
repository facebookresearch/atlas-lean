/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! # Primitive powers-of-two norms in the orders of discriminants −39 and −156 -/

namespace MetaMathlibExt
private abbrev A := QuadraticAlgebra ℤ (-10) 1
private def B : A := ⟨2,1⟩
private def C : A := ⟨3,-1⟩
private abbrev N (z : A) := z.re^2+z.re*z.im+10*z.im^2
private lemma norm (z : A) : QuadraticAlgebra.norm z=N z := by rw [QuadraticAlgebra.norm_def]; ring
private lemma prod (x y : A) : N (x*y)=N x*N y := by rw [← norm,← norm,← norm,map_mul]
private lemma nb : N B=16 := by decide
private lemma nc : N C=16 := by decide
private abbrev pure (z : A) := ¬(2∣z.re ∧ 2∣z.im)
private lemma prim (z : A) (n : ℕ) (H : N z = 2 ^ n) : Int.gcd z.re z.im=1 ↔ pure z := by
  rw [Int.gcd_eq_natAbs]; change Nat.Coprime z.re.natAbs z.im.natAbs ↔ _
  rw [Nat.coprime_iff_gcd_eq_one]; constructor
  · rintro g ⟨h,k⟩
    have T : 2∣z.re.natAbs.gcd z.im.natAbs := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h)
        (Int.natAbs_dvd_natAbs.mpr k)
    rw [g] at T
    omega
  · intro h; by_contra! g; obtain ⟨p,P,D⟩ := Nat.exists_prime_and_dvd g
    have a : (p:ℤ)∣z.re := Int.natAbs_dvd_natAbs.mp (D.trans (Nat.gcd_dvd_left ..))
    have b : (p:ℤ)∣z.im := Int.natAbs_dvd_natAbs.mp (D.trans (Nat.gcd_dvd_right ..))
    have E : (p:ℤ)∣(2:ℤ)^n := H ▸ dvd_add (dvd_add (dvd_pow a (by decide))
        (dvd_mul_of_dvd_left a _)) (dvd_mul_of_dvd_right (dvd_pow b (by decide)) _)
    have eq := (P.dvd_of_dvd_pow (by exact_mod_cast E : p∣2^n))
    have e : p=2 := (Nat.dvd_prime Nat.prime_two).mp eq |>.resolve_left P.ne_one
    subst p; exact h ⟨a,b⟩
private lemma descend (z : A) (H : (16 : ℤ) ∣ N z) (h : pure z) :
    (∃ w : A, z=B*w) ∨ ∃ w : A,z=C*w := by
  let a := z.re; let b := z.im
  have c : ∀ i j : ZMod 16, i^2+i*j+10*j^2=0 →
      ((ZMod.castHom (by decide : 2∣16) (ZMod 2)) i≠0 ∨ (ZMod.castHom (by decide : 2∣16)
          (ZMod 2)) j≠0) →
      ((3*i+10*j=0 ∧ -i+2*j=0) ∨ (2*i-10*j=0 ∧ i+3*j=0)) := by decide +kernel
  have t := c (a:ZMod 16) (b:ZMod 16)
      (by norm_cast; exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr H)
  have parity : (ZMod.castHom (by decide : 2∣16) (ZMod 2)) (a:ZMod 16)≠0 ∨ (ZMod.castHom
      (by decide : 2∣16) (ZMod 2)) (b:ZMod 16)≠0 := by
    simp only [map_intCast]
    by_contra! H
    obtain ⟨T,V⟩ := H
    exact h ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp T,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        V⟩
  have dvd (m : ℤ) : ((m:ZMod 16)=0) → (16:ℤ)∣m := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  obtain ⟨x,y⟩|⟨x,y⟩ := t parity
  · obtain ⟨r,R⟩ := dvd (3*a+10*b) (by exact_mod_cast x)
    obtain ⟨s,S⟩ := dvd (-a+2*b) (by exact_mod_cast y)
    left; refine ⟨⟨r,s⟩,QuadraticAlgebra.ext ?_ ?_⟩
    all_goals simp only [B,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; dsimp only [a,
        b] at R S; linarith
  · obtain ⟨r,R⟩ := dvd (2*a-10*b) (by exact_mod_cast x)
    obtain ⟨s,S⟩ := dvd (a+3*b) (by exact_mod_cast y)
    right; refine ⟨⟨r,s⟩,QuadraticAlgebra.ext ?_ ?_⟩
    all_goals simp only [C,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; dsimp only [a,
        b] at R S; linarith
private lemma basic (z : A) (n : ℕ) (L : n < 4) (H : N z = 2 ^ n) :
    z=1 ∨ z= -1 ∨ ¬pure z := by
  have small : (2:ℤ)^n≤8 := by interval_cases n <;> decide
  have k : z.im=0 := by
    by_contra h
    dsimp only [N] at H
    nlinarith [sq_nonneg (2*z.re+z.im),sq_pos_of_ne_zero h]
  have l : -2≤z.re ∧ z.re≤2 := by dsimp only [N] at H; rw [k] at H; constructor <;> nlinarith
  obtain ⟨l,r⟩ := l; interval_cases h : z.re
  all_goals first
    | exact Or.inl (QuadraticAlgebra.ext h k)
    | exact Or.inr (Or.inl (QuadraticAlgebra.ext h k))
    | exact Or.inr (Or.inr (by dsimp only [pure]; rw [h,k]; decide))
private lemma mixed (z : A) : ¬pure (B*(C*z)) := by
  rw [← mul_assoc,show B*C=(16:A) by decide]
  simp [pure,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (16:A).re=16 by decide,
      show (16:A).im=0 by decide]
  constructor <;> omega
private lemma down (g z : A) (H : pure (g * z)) : pure z := by
  rintro ⟨⟨a,A⟩,⟨b,B⟩⟩
  apply H
  dsimp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  rw [A,B]
  constructor <;> ring_nf <;> omega
private def orbit (n : ℕ) (z : A) := ∃ k : ℕ, n=4*k ∧ (z=B^k ∨ z= -(B^k) ∨ z=C^k ∨ z= -(C^k))
private lemma classify (n : ℕ) (z : A) (H : N z = 2 ^ n) (T : pure z) : orbit n z := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases l : n<4
    · rcases basic z n l H with rfl|rfl|h
      · rw [show N (1:A)=1 by decide] at H
        have e := (pow_right_injective₀ (by norm_num : 0<(2:ℤ)) (by decide : (2:ℤ)≠1))
            (show (2:ℤ)^n=2^0 by simpa using H.symm)
        exact ⟨0,e,Or.inl rfl⟩
      · rw [show N (-1:A)=1 by decide] at H
        have e := (pow_right_injective₀ (by norm_num : 0<(2:ℤ)) (by decide : (2:ℤ)≠1))
            (show (2:ℤ)^n=2^0 by simpa using H.symm)
        exact ⟨0,e,Or.inr (Or.inl rfl)⟩
      · contradiction
    have e : (2:ℤ)^n=16*2^(n-4) := by conv_lhs => rw [show n=4+(n-4) by omega,pow_add]; norm_num
    obtain ⟨w,rfl⟩|⟨w,rfl⟩ := descend z (H ▸ ⟨_,e⟩) T
    all_goals
      have nw : N w=2^(n-4) := by
        first | rw [prod,nb,e] at H; linarith | rw [prod,nc,e] at H; linarith
      obtain ⟨k,K,h⟩ := ih (n-4) (by omega) w nw (down _ _ T); refine ⟨k+1,by omega,?_⟩
    all_goals by_cases k0 : k=0
    all_goals try (subst k; rcases h with rfl|rfl|rfl|rfl <;> simp)
    all_goals obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    all_goals rcases h with rfl|rfl|rfl|rfl <;> simp only [pow_succ' _ (j+1),
        mul_neg] at * <;> try tauto
    all_goals exfalso; rw [pow_succ' _ j] at T
    all_goals first
      | exact mixed _ T
      | exact mixed (C^j) (by simpa only [pure,mul_neg,QuadraticAlgebra.re_neg,
          QuadraticAlgebra.im_neg,dvd_neg] using T)
      | exact mixed (B^j) (by simpa only [mul_left_comm C B,pure,mul_neg,
          QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,dvd_neg] using T)
private lemma shape (g : A) (bg : g = B ∨ g = C) (k : ℕ) :
    N (g^(k+1))=2^(4*(k+1)) ∧ (g^(k+1)).im%2=1 ∧ (g^(k+1)).re%2=g.re%2 := by
  induction k with
  | zero => rcases bg with rfl|rfl <;> decide
  | succ k ih =>
    rw [pow_succ g (k+1),prod,ih.1,show 4*(k+1+1)=4*(k+1)+4 by omega,pow_add (2:ℤ) _ 4]
    refine ⟨by congr 1; rcases bg with rfl|rfl <;> decide,?_⟩
    obtain ⟨_,I,R⟩ := ih; rcases bg with rfl|rfl
    · change (B^(k+1)).re%2=2%2 at R
      change (_)%2=1 ∧ (_)%2=2%2
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show B.re=2 by rfl,
          show B.im=1 by rfl]
      constructor <;> omega
    · change (C^(k+1)).re%2=3%2 at R
      change (_)%2=1 ∧ (_)%2=3%2
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show C.re=3 by rfl,
          show C.im= -1 by rfl]
      constructor <;> omega
private lemma ns (z : A) : N (-z)=N z := by dsimp [N]; ring
private lemma full (n : ℕ) (z : A) (hn : 0 < n) :
    (N z = 2 ^ n ∧ Int.gcd z.re z.im=1) ↔ orbit n z := by
  constructor
  · rintro ⟨H,G⟩; exact classify n z H ((prim _ _ H).mp G)
  · rintro ⟨k,rfl,h⟩; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have gen (g : A) (G : g = B ∨ g = C) :
        ∀ z : A, z=g^(j+1) ∨ z= -(g^(j+1)) → N z=2^(4*(j+1)) ∧ Int.gcd z.re z.im=1 := by
      have ⟨N,I,_⟩ := shape g G j; rintro z (rfl|rfl)
      · exact ⟨N,(prim _ _ N).mpr (by rintro ⟨_,h⟩; omega)⟩
      · rw [ns]
        refine ⟨N,(prim _ _ (ns _ ▸ N)).mpr ?_⟩
        simp only [pure,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,dvd_neg]
        rintro ⟨_,h⟩
        omega
    rcases h with h|h|h|h
    · exact gen B (Or.inl rfl) _ (Or.inl h)
    · exact gen B (Or.inl rfl) _ (Or.inr h)
    · exact gen C (Or.inr rfl) _ (Or.inl h)
    · exact gen C (Or.inr rfl) _ (Or.inr h)
private lemma oddIm (n : ℕ) (z : A) (hn : 0 < n) (o : orbit n z) : z.im%2=1 := by
  obtain ⟨k,rfl,h⟩ := o; obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have A := (shape B (Or.inl rfl) i).2.1; have D := (shape C (Or.inr rfl) i).2.1
  rcases h with rfl|rfl|rfl|rfl <;> simp_all only [QuadraticAlgebra.im_neg,
      Nat.succ_eq_add_one] <;> omega
private lemma conductor (x y : ℤ) :
    (x^2+39*y^2=4 ∧ Int.gcd x y=1) → False := by
  rintro ⟨N,G⟩; have Y : y=0 := by by_contra h; nlinarith [sq_nonneg x,sq_pos_of_ne_zero h]
  subst y; simp at G; have L : -1≤x ∧ x≤1 := by omega
  rcases L with ⟨L,R⟩; interval_cases x <;> norm_num at N
private lemma parityGcd (a b : ℤ) (odd : b % 2 = 1) :
    Int.gcd (2*a+b) b=1 ↔ Int.gcd a b=1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one,← Int.isCoprime_iff_gcd_eq_one]; constructor
  · rintro ⟨u,v,H⟩; exact ⟨2*u,u+v,by linear_combination H⟩
  · rintro ⟨u,v,H⟩; refine ⟨-(b/2)*u,v+(a+b/2)*u,?_⟩
    have K : 2*(b/2)=b-1 := by omega
    linear_combination H - u*a*K

/-- **Primitive dyadic norm shells in the two orders of the minus-thirty-nine field.**
In the maximal-order basis $1,ω$, where $ω=(1+√{-39})/2$, a positive exponent occurs only
as $4k$. Its shell consists of the two signs of $(2+ω)^k$ and of its conjugate.
In the basis $1,√{-39}$, the exponents are instead $4k+2$ with $k>0$; double those same
elements to obtain the primitive shell. In both statements the two coordinates are coprime.

Source: K. Conrad, [*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf),
Example 8.5, p. 21, for the splitting of two. The norm shells are derived here. -/
public theorem primitive_dyadic_norm_shells_in_the_two_orders_of_the_minus_thirty_nine_field
    (n : ℕ) (hn : 0 < n) (x y : ℤ) :
    let S (k : ℕ) (z : QuadraticAlgebra ℤ (-10) 1) :=
      let b : QuadraticAlgebra ℤ (-10) 1 := ⟨2,1⟩; let c : QuadraticAlgebra ℤ (-10) 1 := ⟨3,-1⟩
      z=b^k ∨ z= -b^k ∨ z=c^k ∨ z= -c^k
    ((x^2+x*y+10*y^2=2^n ∧ Int.gcd x y=1) ↔ ∃ k, n=4*k ∧ S k ⟨x,y⟩) ∧
      ((x^2+39*y^2=2^n ∧ Int.gcd x y=1) ↔
        ∃ (k : ℕ) (z : QuadraticAlgebra ℤ (-10) 1), 0<k ∧ n=4*k+2 ∧ S k z ∧ x=2*z.re+z.im ∧
            y=z.im) := by
  refine ⟨full n ⟨x,y⟩ hn,?_⟩; constructor
  · rintro ⟨E,G⟩
    have two : (2:ℤ)∣2^n := dvd_pow_self _ (by omega)
    have even : (2:ℤ)∣x^2+39*y^2 := E ▸ two
    have par : x%2=y%2 := by
      have H : ((x:ZMod 2)^2+39*(y:ZMod 2)^2)=0 := by
        norm_cast
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr even
      have F : ∀ a b : ZMod 2, a^2+39*b^2=0 → a=b := by decide
      have Z : ((x-y:ℤ):ZMod 2)=0 := by rw [Int.cast_sub,F _ _ H,sub_self]
      have D := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp Z; change (2:ℤ)∣x-y at D; omega
    have yodd : y%2=1 := by
      by_contra H
      have a : (2:ℤ)∣x := by omega
      have b : (2:ℤ)∣y := by omega
      have D : 2∣Int.gcd x y := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr a)
          (Int.natAbs_dvd_natAbs.mpr b)
      rw [G] at D; omega
    let z : A := ⟨(x-y)/2,y⟩; have X : x=2*z.re+z.im := by change x=2*((x-y)/2)+y; omega
    have form : x^2+39*y^2=4*N z := by
      rw [X]
      change _=4*(z.re^2+z.re*z.im+10*z.im^2)
      change _+39*z.im^2=_
      ring
    have ng : 2<n := by
      by_contra! no; have L : n=1 ∨ n=2 := by omega
      rcases L with rfl|rfl
      · norm_num at E; omega
      · exact conductor x y ⟨by simpa using E,G⟩
    have nn : (2:ℤ)^n=4*2^(n-2) := by conv_lhs => rw [show n=2+(n-2) by omega,pow_add]; norm_num
    have Z : N z=2^(n-2) := by nlinarith only [form,E,nn]
    have g : Int.gcd z.re z.im=1 := (parityGcd z.re z.im yodd).mp (by rwa [← X])
    obtain ⟨k,h,V⟩ := (full (n-2) z (by omega)).mp ⟨Z,g⟩; exact ⟨k,z,by omega,by omega,V,X,rfl⟩
  · rintro ⟨k,z,h,rfl,H,rfl,rfl⟩; have O : orbit (4*k) z := ⟨k,rfl,H⟩
    have ⟨N,G⟩ := (full (4*k) z (by omega)).mpr O; have I := oddIm (4*k) z (by omega) O
    refine ⟨?_,(parityGcd _ _ I).mpr G⟩
    dsimp only [MetaMathlibExt.N] at N
    rw [pow_add]
    norm_num
    nlinarith only [N]

end MetaMathlibExt
