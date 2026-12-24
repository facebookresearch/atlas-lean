/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic

/-! # The class of a prime above two at discriminant −199 -/

namespace MetaMathlibExt
open NumberField Module Ideal
open scoped nonZeroDivisors
private lemma sf : Squarefree (-199:ℤ) := by
  rw [← Int.squarefree_natAbs]; exact (by norm_num : Nat.Prime 199).squarefree
private lemma cardinal {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    {s : 𝓞 K} (hs : s ^ 2 = -199) : classNumber K=9 := by
  have h : (s:K)^2= -199 := by exact_mod_cast congrArg Subtype.val hs
  have D : discr K = -199 := by
    simpa using discr_eq_of_sq_eq hk (m:= -199) (by simpa using h) sf (by decide)
  obtain ⟨δ,H⟩ := exists_sq_eq_discr hk; rw [D] at H
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let r : ℂ := Complex.I*(Real.sqrt 199:ℝ)
  have rs : r^2= -199 := by
    dsimp only [r]; rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have B : (σ δ)^2=r^2 := by rw [← map_pow,H,map_intCast,rs]; norm_num
  obtain ⟨γ,G,T⟩ : ∃ γ : K, γ^2=discr K ∧ σ γ=r := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ B with b|b
    · exact ⟨δ,D ▸ H,b⟩
    · exact ⟨-δ,by simpa [D] using H,by simp [b]⟩
  have A := natCard_classGroup_integralClosure_eq_gaussClassNumber (K:=K) (D:=discr K)
    (by omega) σ G (by simpa [r,D] using T) (mem_integralClosure_iff_of_sq_eq_discr hk G)
  rw [classNumber,← Nat.card_eq_fintype_card]; change Nat.card (ClassGroup (integralClosure ℤ K))=9
  rw [A,D]; decide +kernel

private abbrev A := QuadraticAlgebra ℤ (-50) 1
private lemma omegaEquiv {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    (w : 𝓞 K) (W : w ^ 2 = w - 50) : ∃ e : A ≃+* 𝓞 K, e QuadraticAlgebra.omega=w := by
  let f := QuadraticAlgebra.lift (R:=ℤ) (a:= -50) (b:=1) (A:=𝓞 K) ⟨w,by
    simp [zsmul_eq_mul,← sq,W]; ring⟩
  have val (z : A) : f z=z.re+z.im*w := by rw [QuadraticAlgebra.lift_apply_apply]; simp
  have rel : (2*(w:K)-1)^2=((-199:ℤ):K) := by
    have h : (w:K)^2=(w:K)-50 := by exact_mod_cast congrArg Subtype.val W
    push_cast; linear_combination 4*h
  have inj : Function.Injective f := by
    intro x y h; let z := x-y; have Z : f z=0 := by dsimp [z]; rw [map_sub,h,sub_self]
    rw [val] at Z
    have N : ((z.re:𝓞 K)^2+z.re*z.im+50*(z.im:𝓞 K)^2)=0 := by
      linear_combination ((z.re:𝓞 K)+z.im*(1-w))*Z+z.im^2*W
    have E : z.re^2+z.re*z.im+50*z.im^2=0 := by exact_mod_cast N
    have I : z.im=0 := by nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
    have R : z.re=0 := by rw [I] at E; nlinarith
    exact sub_eq_zero.mp (show z=0 from QuadraticAlgebra.ext R I)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨a,b,B⟩ := (mem_integralClosure_iff_of_sq_eq hk rel sf (by decide) x).mp x.property
    refine ⟨⟨a,b⟩,RingOfIntegers.ext ?_⟩; rw [val]; change (a:K)+b*(w:K)=x; norm_num at B
    exact B.symm
  exact ⟨RingEquiv.ofBijective f.toRingHom ⟨inj,sur⟩,by
    change f _=_; rw [val]; simp [QuadraticAlgebra.omega]⟩
private abbrev L {S : Type*} [CommRing S] (w : S) (m k : ℤ) := span ({(m:S),w-k}:Set S)
private lemma shift {S : Type*} [CommRing S] (w : S) (m k j c : ℤ) (h : k - j = c * m) :
    L w m j=L w m k := by
  have T : w-j=(w-k)+(c:S)*m := by
    have E := congrArg (Int.cast : ℤ → S) h; push_cast at E; linear_combination E
  dsimp only [L]; rw [T,Ideal.span_pair_add_mul_left]
private lemma double {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 50) (m k c : ℤ)
    (h : k ^ 2 - k + 50 = c * (m * 2)) : L w m k*L w 2 k=L w (m*2) k := by
  let z := w-(k:S); let B := L w (m*2) k; let I := L w m k; let J := L w 2 k
  have K : (k:S)^2-k+50=c*((m:S)*2) := by simpa using congrArg (Int.cast : ℤ → S) h
  have Z : z*z=(1-2*(k:S))*z-c*((m:S)*2) := by dsimp [z]; linear_combination W-K
  have n : (m:S)*2∈B := by
    change _∈span {_,_}; exact_mod_cast (show ((↑(m*2):S))∈B from subset_span (by simp))
  have x : z∈B := subset_span (by simp [z]); have im : (m:S)∈I := subset_span (by simp)
  have iz : z∈I := subset_span (by simp [z]); have j2 : (2:S)∈J := subset_span (by simp)
  have jz : z∈J := subset_span (by simp [z]); have M := mul_mem_mul im j2
  apply le_antisymm
  · dsimp only [L]; rw [span_pair_mul_span_pair]; apply span_le.mpr
    rintro t (rfl|rfl|rfl|t)
    · change (m:S)*((2:ℤ):S)∈B; rw [Int.cast_ofNat]; exact n
    · exact B.mul_mem_left _ x
    · exact B.mul_mem_right _ x
    · obtain rfl := Set.mem_singleton_iff.mp t
      exact Z ▸ B.sub_mem (B.mul_mem_left _ x) (B.mul_mem_left _ n)
  · apply span_le.mpr; rintro t (rfl|t)
    · simpa using M
    · obtain rfl := Set.mem_singleton_iff.mp t
      have T : z=z*z+(k:S)*(z*2)+c*((m:S)*2) := by linear_combination -Z
      change z∈I*J; rw [T]
      exact (I*J).add_mem ((I*J).add_mem (mul_mem_mul iz jz)
        ((I*J).mul_mem_left _ (mul_mem_mul iz j2))) ((I*J).mul_mem_left _ M)
private lemma power {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 50) {s : ℤ}
    (hs : s ^ 2 - s + 50 = 512)
    (n : ℕ) (hn : n ≤ 8) : (L w 2 s)^(n+1)=L w (2^(n+1)) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (L w 2 s),ih (by omega),pow_succ (2:ℤ) (n+1)]
    apply double w W _ _ (2^(7-n)); rw [hs]
    rw [← pow_succ (2:ℤ) (n+1),← pow_add,show 7-n+(n+1+1)=9 by omega]; norm_num
private lemma principal {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 50) (k m : ℤ)
    (h : k ^ 2 - k + 50 = m) :
    L w m k=span {w-k} := by
  apply le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr (subset_span (by simp)))
  rintro s (rfl|s)
  · apply mem_span_singleton.mpr; refine ⟨1-w-k,?_⟩
    have E : (k:S)^2-k+50=m := by simpa using congrArg (Int.cast : ℤ → S) h
    linear_combination W-E
  · obtain rfl := Set.mem_singleton_iff.mp s; exact mem_span_singleton_self _
private lemma pairI {A : Type*} [CommRing A] (s p q a b : A) (h : a * p + b * q = 1) :
    span ({p,s}:Set A)*span ({q,s}:Set A)=span {p*q,s} := by
  let I := span ({p,s}:Set A); let J := span ({q,s}:Set A); let L := span ({p*q,s}:Set A)
  have S : s∈L := subset_span (by simp)
  apply le_antisymm
  · rw [span_pair_mul_span_pair]; apply span_le.mpr; intro x hx; rcases hx with rfl|rfl|rfl|hx
    · exact subset_span (by simp)
    · exact L.mul_mem_left _ S
    · exact L.mul_mem_right _ S
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact L.mul_mem_left _ S
  · apply span_le.mpr; rintro x (rfl|hx)
    · exact mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    · have xs := Set.mem_singleton_iff.mp hx; subst x
      have X : p*s∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      have Y : s*q∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      change s∈I*J
      have eqn : s=a*(p*s)+b*(s*q) := by linear_combination -s*h
      exact eqn.symm ▸ (I*J).add_mem ((I*J).mul_mem_left a X) ((I*J).mul_mem_left b Y)

private lemma conjugates {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 50) :
    L w 2 0*L w 2 1=span {2} := by
  let I := L w 2 0; let J := L w 2 1; let B : Ideal S := span {2}
  have wi : w∈I := by
    change w∈span {_,_}; simpa using (subset_span (by simp) : w-(0:ℤ)∈L w 2 0)
  have j2 : (2:S)∈J := subset_span (by simp); have i2 : (2:S)∈I := subset_span (by simp)
  have wj : w-1∈J := subset_span (by simp); apply le_antisymm
  · dsimp only [L]; norm_num only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,sub_zero]
    rw [span_pair_mul_span_pair]
    apply span_le.mpr; rintro x (rfl|rfl|rfl|t) <;> apply mem_span_singleton.mpr
    · exact dvd_mul_right ..
    · exact dvd_mul_right ..
    · exact dvd_mul_left ..
    · obtain rfl := Set.mem_singleton_iff.mp t; exact ⟨-25,by linear_combination W⟩
  · apply (span_singleton_le_iff_mem _).mpr; have E : (2:S)=w*2-2*(w-1) := by ring
    exact E ▸ (I*J).sub_mem (mul_mem_mul wi j2) (mul_mem_mul i2 wj)

/-- **A prime over two generates the cyclic class group of discriminant minus 199.**
Write $w=(1+\sqrt{-199})/2$. For $P=(2,w)$ one has $P^9=(w-22)$, and no earlier
positive power is principal. The primes $(5,w)$ and $(7,w-5)$ represent the fourth and
inverse third powers of its class, respectively.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf),
§4, Table 3, p. 12, for the group structure. The generator and ideal relations are derived. -/
public theorem the_dyadic_prime_class_of_order_nine_at_discriminant_minus_one_hundred_ninety_nine
    {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2) (w : 𝓞 K) (W : w ^ 2 = w - 50) :
    ∃ p q r : (Ideal (𝓞 K))⁰, p.val=span ({2,w}:Set (𝓞 K)) ∧ q.val=span ({5,w}:Set (𝓞 K)) ∧
      r.val=span ({7,w-5}:Set (𝓞 K)) ∧ p.val.IsPrime ∧ q.val.IsPrime ∧ r.val.IsPrime ∧
      p.val^9=span {w-22} ∧ orderOf (ClassGroup.mk0 p)=9 ∧
      (∀ k : ℕ, 0<k → k<9 → ¬(p.val^k).IsPrincipal) ∧
      Subgroup.zpowers (ClassGroup.mk0 p)=⊤ ∧ ClassGroup.mk0 q=(ClassGroup.mk0 p)^4 ∧
      ClassGroup.mk0 r=(ClassGroup.mk0 p)^(-3:ℤ) := by
  classical
  have nz (m k : ℤ) (h : m≠0) : L w m k∈(Ideal (𝓞 K))⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr; intro Z
    have M : (m:𝓞 K)∈L w m k := subset_span (by simp)
    rw [Z] at M; exact h (Int.cast_eq_zero.mp M)
  let p : (Ideal (𝓞 K))⁰ := ⟨L w 2 0,nz _ _ (by decide)⟩
  let b : (Ideal (𝓞 K))⁰ := ⟨L w 2 1,nz _ _ (by decide)⟩
  let q : (Ideal (𝓞 K))⁰ := ⟨L w 5 0,nz _ _ (by decide)⟩
  let r : (Ideal (𝓞 K))⁰ := ⟨L w 7 5,nz _ _ (by decide)⟩
  have Pn (n : ℕ) (h : n≤8) : p.val^(n+1)=L w (2^(n+1)) 22 := by
    change L w 2 0^(n+1)=_; rw [shift w 2 22 0 11 (by decide)]; exact power w W (by decide) n h
  have P : p.val^9=span {w-22} := by
    have E := (Pn 8 (by decide)).trans (principal w W 22 _ (by decide)); simpa using E
  have PQ : b.val^4*q.val=span {w+5} := by
    change (L w 2 1)^4*L w 5 0=_
    rw [shift w 2 (-21) 1 (-11) (by decide),power w W (s:= -21) (by decide) 3 (by decide)]
    norm_num only [show (2:ℤ)^(3+1)=16 by decide]
    rw [shift w 16 (-5) (-21) 1 (by decide),shift w 5 (-5) 0 (-1) (by decide)]
    simp only [L,Int.cast_ofNat,Int.cast_neg,sub_neg_eq_add]
    rw [pairI _ 16 5 1 (-3) (by norm_num)]; norm_num
    simpa [L] using principal w W (-5) 80 (by decide)
  have PR : p.val^3*r.val=span {w+2} := by
    rw [Pn 2 (by decide)]; change L w 8 22*L w 7 5=_
    rw [shift w 8 (-2) 22 (-3) (by decide),shift w 7 (-2) 5 (-1) (by decide)]
    simp only [L,Int.cast_ofNat,Int.cast_neg,sub_neg_eq_add]
    rw [pairI _ 8 7 1 (-1) (by norm_num)]; norm_num
    simpa [L] using principal w W (-2) 56 (by decide)
  have C : p.val*b.val=span {2} := conjugates w W
  obtain ⟨e,F⟩ := omegaEquiv hk w W
  let norm : 𝓞 K →* ℤ := QuadraticAlgebra.norm.comp e.symm.toMonoidHom
  have val (x : 𝓞 K) : norm x=let z := e.symm x; z.re^2+z.re*z.im+50*z.im^2 := by
    change QuadraticAlgebra.norm (e.symm x)=_; rw [QuadraticAlgebra.norm_def]; ring
  have cN (i : ℤ) : norm (w+i)=i^2+i+50 := by
    rw [val,← F,map_add,map_intCast,RingEquiv.symm_apply_apply]
    change (0+i)^2+(0+i)*(1+0)+50*(1+0)^2=_; ring
  have van : ¬(p.val^3).IsPrincipal := by
    rintro ⟨x,X⟩; change p.val^3=span {x} at X
    have eq : span {x^3}=span {w-22} := by rw [← span_singleton_pow,← X,← pow_mul]; exact P
    have Z := Int.associated_iff_natAbs.mp ((span_singleton_eq_span_singleton.mp eq).map norm)
    rw [map_pow,show w-22=w+((-22:ℤ):𝓞 K) by norm_num [sub_eq_add_neg],cN] at Z
    norm_num [Int.natAbs_pow] at Z
    have V : (norm x).natAbs=8 := (Nat.pow_left_inj (by decide : 3≠0)).mp Z
    let a := (e.symm x).re; let b := (e.symm x).im
    have NN : 0≤norm x := by rw [val]; nlinarith [sq_nonneg (2*a+b),sq_nonneg b]
    have N : norm x=8 := by rw [← Int.natAbs_of_nonneg NN,V]; norm_num
    rw [val] at N; change a^2+a*b+50*b^2=8 at N
    have Y : b=0 := by by_contra! h; nlinarith [sq_nonneg (2*a+b),sq_pos_of_ne_zero h]
    rw [Y] at N; have Z : -3≤a ∧ a≤3 := by constructor <;> nlinarith
    obtain ⟨lo,hi⟩ := Z; interval_cases a <;> norm_num at N
  let cl := ClassGroup.mk0 (R:=𝓞 K)
  have pp : cl p^9=1 := by rw [← map_pow,ClassGroup.mk0_eq_one_iff]; exact ⟨_,P⟩
  have non : cl p^3≠1 := by
    rw [← map_pow]; exact (ClassGroup.mk0_eq_one_iff _).not.mpr van
  have ord : orderOf (cl p)=9 := by
    have d := orderOf_dvd_iff_pow_eq_one.mpr pp
    have nd : ¬orderOf (cl p)∣3 := fun h ↦ non (orderOf_dvd_iff_pow_eq_one.mp h)
    have H : orderOf (cl p)∈(9:ℕ).divisors := Nat.mem_divisors.mpr ⟨d,by decide⟩
    rw [show (9:ℕ).divisors={1,3,9} by decide] at H
    simp only [Finset.mem_insert,Finset.mem_singleton] at H; rcases H with e|e|e <;> simp_all
  have nn : (2*w-1)^2=(-199:𝓞 K) := by linear_combination 4*W
  have card := cardinal hk nn
  have cc : cl p*cl b=1 := by rw [← map_mul,ClassGroup.mk0_eq_one_iff]; exact ⟨_,C⟩
  have cq : cl b^4*cl q=1 := by rw [← map_pow,← map_mul,ClassGroup.mk0_eq_one_iff]; exact ⟨_,PQ⟩
  have cr : cl p^3*cl r=1 := by rw [← map_pow,← map_mul,ClassGroup.mk0_eq_one_iff]; exact ⟨_,PR⟩
  have primeL (p : ℕ) (k : ℤ) (pr : p.Prime) (h : (k:ZMod p)*(k:ZMod p)= -50+k) :
      (L w p k).IsPrime := by
    let _ : Fact p.Prime := ⟨pr⟩
    let f := QuadraticAlgebra.lift (R:=ℤ) (a:= -50) (b:=1) (A:=ZMod p) ⟨(k:ZMod p),by simpa using h⟩
    let g := f.toRingHom.comp e.symm.toRingHom
    have val (z : A) : g (e z)=z.re+z.im*(k:ZMod p) := by
      change f (e.symm (e z))=_; rw [e.symm_apply_apply,QuadraticAlgebra.lift_apply_apply]; simp
    have GW : g w=(k:ZMod p) := by rw [← F,val]; simp [QuadraticAlgebra.omega]
    have ker : L w p k=RingHom.ker g := by
      apply le_antisymm (span_le.mpr ?_) ?_
      · rintro x (rfl|T)
        · change g ((p:ℤ):𝓞 K)=0; rw [map_intCast]; simp
        · obtain rfl := Set.mem_singleton_iff.mp T; change g (w-k)=0
          rw [map_sub,GW,map_intCast,sub_self]
      · intro x X; obtain ⟨z,rfl⟩ := e.surjective x; rw [RingHom.mem_ker,val] at X
        have zero : ((z.re+z.im*k:ℤ):ZMod p)=0 := by push_cast; exact X
        obtain ⟨j,J⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
        have formula : e z=(z.re:𝓞 K)+z.im*w := by
          rw [← F,← map_intCast e,← map_intCast e,← map_mul,← map_add]; apply congrArg e
          apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.omega]
        have D : e z=(j:𝓞 K)*p+z.im*(w-k) := by
          rw [formula]; have jj := congrArg (Int.cast : ℤ → 𝓞 K) J; push_cast at jj
          linear_combination jj
        rw [D]; apply Ideal.add_mem
        · apply Ideal.mul_mem_left; exact subset_span (by simp)
        · exact (L w p k).mul_mem_left _ (subset_span (by simp))
    rw [ker]; exact RingHom.ker_isPrime _
  have primeP : p.val.IsPrime := primeL 2 0 (by decide) (by decide)
  have primeQ : q.val.IsPrime := primeL 5 0 (by decide) (by decide)
  have primeR : r.val.IsPrime := primeL 7 5 (by decide) (by decide)
  refine ⟨p,q,r,by simp [p,L],by simp [q,L],by simp [r,L],primeP,primeQ,primeR,P,ord,?_,?_,?_,?_⟩
  · intro k K L H; have e : cl p^k=1 := by rw [← map_pow,ClassGroup.mk0_eq_one_iff]; exact H
    have h := orderOf_dvd_iff_pow_eq_one.mpr e; rw [ord] at h; omega
  · apply Subgroup.eq_top_of_card_eq; rw [Nat.card_zpowers,ord,Nat.card_eq_fintype_card]
    exact card.symm
  · have B : cl b=(cl p)⁻¹ := eq_inv_of_mul_eq_one_right cc
    rw [B,inv_pow] at cq; exact inv_inv (cl p^4) ▸ eq_inv_of_mul_eq_one_right cq
  · change cl r=(cl p^3)⁻¹; exact eq_inv_of_mul_eq_one_right cr

end MetaMathlibExt
