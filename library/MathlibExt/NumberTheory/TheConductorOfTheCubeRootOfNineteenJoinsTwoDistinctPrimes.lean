/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Conductor
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # The conductor over three in the pure cubic field of radicand nineteen -/

namespace MetaMathlibExt
open NumberField Ideal Matrix
open scoped NumberField
variable {S : Type*} [CommRing S]
private abbrev v (a b : S) (i j k : ℤ) : S := i+j*a+k*b
private lemma coordinates (a b : S) (B : Module.Basis (Fin 3) ℤ S) (E : ⇑B = ![1, a, b])
    (i j k : ℤ) : B.equivFun (v a b i j k)=![i,j,k] := by
  have H : v a b i j k=i • B 0+j • B 1+k • B 2 := by simp [E,v,zsmul_eq_mul]
  rw [H]; funext l; simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    Module.Basis.equivFun_apply,Module.Basis.repr_self]; fin_cases l <;> simp
private lemma expand (a b : S) (B : Module.Basis (Fin 3) ℤ S) (E : ⇑B = ![1, a, b]) (z : S) :
    ∃ i j k : ℤ, z=v a b i j k := by
  refine ⟨B.repr z 0,B.repr z 1,B.repr z 2,(B.sum_repr z).symm.trans ?_⟩
  rw [Fin.sum_univ_three]; simp [E,v,zsmul_eq_mul]
private lemma times (a b : S) (A : a ^ 2 = 3 * b - a - 1) (B : b ^ 2 = 4 + 2 * a + b)
    (C : a * b = 6 + b) (i j k m n t : ℤ) :
    v a b i j k*v a b m n t = v a b (i*m-j*n+6*(j*t+k*n)+4*k*t)
      (i*n+j*m-j*n+2*k*t) (i*t+k*m+3*j*n+j*t+k*n+k*t) := by
  dsimp [v]; push_cast; linear_combination (j:S)*n*A+(k:S)*t*B+((j:S)*t+k*n)*C
private noncomputable def rho (a b : S) (A : a ^ 2 = 3 * b - a - 1) (B : b ^ 2 = 4 + 2 * a + b)
    (C : a * b = 6 + b) (e : Module.Basis (Fin 3) ℤ S) (E : ⇑e = ![1, a, b])
    (r : ZMod 3) (R : r ^ 2 = r) : S →+* ZMod 3 := by
  let f (x : S) : ZMod 3 := e.equivFun x 0+e.equivFun x 1+(e.equivFun x 2:ZMod 3)*r
  have F (i j k : ℤ) : f (v a b i j k)=(i:ZMod 3)+j+k*r := by
    dsimp only [f]; rw [coordinates a b e E]; rfl
  refine { toFun := f
           map_one' := by simpa [v] using F 1 0 0
           map_zero' := by simpa [v] using F 0 0 0
           map_add' := fun x y ↦ by simp [f]; ring
           map_mul' := ?_ }
  intro x y; obtain ⟨i,j,k,rfl⟩ := expand a b e E x; obtain ⟨m,n,t,rfl⟩ := expand a b e E y
  rw [times a b A B C,F,F,F]; push_cast; linear_combination (norm := ring_nf) -(k:ZMod 3)*t*R
  simp [show (3:ZMod 3)=0 by decide,show (6:ZMod 3)=0 by decide]
private lemma normAt (a b : S) (A : a ^ 2 = 3 * b - a - 1) (B : b ^ 2 = 4 + 2 * a + b)
    (C : a * b = 6 + b) (e : Module.Basis (Fin 3) ℤ S) (E : ⇑e = ![1, a, b]) (i j k : ℤ) :
    ((Algebra.norm ℤ (v a b i j (3*k)):ℤ):ZMod 19)=((i:ZMod 19)+k)^3 := by
  let z := 3*k
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![i,-j+6*z,6*j+4*z;j,i-j,2*z;z,3*j+z,i+j+z]
  have P (h : Fin 3) : v a b i j z * e h = v a b (M 0 h) (M 1 h) (M 2 h) := by
    rw [E]; fin_cases h <;> dsimp [M,v] <;> push_cast
    · ring
    · linear_combination (j:S)*A+(z:S)*C
    · linear_combination (z:S)*B+(j:S)*C
  have L : Algebra.leftMulMatrix e (v a b i j z)=M := by
    ext l h; rw [Algebra.leftMulMatrix_eq_repr_mul,P]
    exact (congrFun (coordinates a b e E (M 0 h) (M 1 h) (M 2 h)) l).trans
      (by fin_cases l <;> rfl)
  change ((Algebra.norm ℤ (v a b i j z):ℤ):ZMod 19)=_
  rw [Algebra.norm_eq_matrix_det e,L,det_fin_three]; dsimp [M,z]; push_cast; ring_nf
  rw [show (57:ZMod 19)=0 by decide,show (54:ZMod 19)= -3 by decide,
    show (19:ZMod 19)=0 by decide,show (324:ZMod 19)=1 by decide]; ring
private lemma normExt {K : Type*} [Field K] [NumberField K] {I J : Ideal (𝓞 K)}
    (le : I ≤ J) (hi : I.absNorm = J.absNorm) (non : J.absNorm ≠ 0) : I=J := by
  obtain ⟨T,Tp⟩ := Ideal.dvd_iff_le.mpr le; rw [Tp,map_mul] at hi
  have h : T.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero non)
    (show J.absNorm*T.absNorm=J.absNorm*1 by rwa [mul_one])
  rw [Tp,Ideal.absNorm_eq_one_iff.mp h,mul_top]

private lemma sur {R : Type*} [Ring R] (h : R →+* ZMod 3) : Function.Surjective h := by
  intro y; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective y; exact ⟨i,map_intCast ..⟩

/-- **The conductor of the cube-root-of-nineteen order is prime downstairs and split upstairs.**
Let $K$ be a number field and $a,b\in 𝓞_K$ such that $1,a,b$ is a $ℤ$-basis of $S=𝓞_K$ and
$a^2=3b-a-1$, $b^2=4+2a+b$, $ab=6+b$ (equivalently, in this basis, $a^3=19$ and $3b=1+a+a^2$).
Let $T=ℤ[a]$ and let $I$ be the conductor of $T$ in $S$. Then $a^3=19$, and there are ring maps
$f_0,f_1:S\to 𝔽_3$ with $f_i(a)=1$ and $f_i(b)=i$ for $i=0,1$, whose kernels $P_0,P_1$ satisfy:
* $P_0$ and $P_1$ are distinct maximal ideals of norm $3$, and $(3)=P_0^2P_1$;
* $I=(3,a-1)=P_0P_1$, $I$ has norm $9$, and $I$ is not principal;
* an element $x$ of $S$ lies in $T$ if and only if $f_0(x)=f_1(x)$;
* for integers $u,v,w$, $u+va+wa^2\in I$ if and only if $3\mid u+v+w$;
* $x\mapsto(f_0(x),f_1(x))$ induces a ring isomorphism $S/I\cong 𝔽_3\times 𝔽_3$, under which
  $T/(I\cap T)$ corresponds to the diagonal; $I\cap T$ is a prime ideal of $T$ and
  $T/(I\cap T)\cong 𝔽_3$.

Source: K. Conrad, [*The conductor ideal of an order*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/conductor.pdf),
Example 2.5, pp. 3–4. The labeling by the residue of $b$ and the diagonal map are derived here. -/
public theorem the_conductor_of_the_cube_root_of_nineteen_joins_two_distinct_primes
    {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K)
    (A : a ^ 2 = 3 * b - a - 1) (B : b ^ 2 = 4 + 2 * a + b) (C : a * b = 6 + b)
    (e : Module.Basis (Fin 3) ℤ (𝓞 K)) (E : ⇑e = ![1, a, b]) :
    let T := Algebra.adjoin ℤ {a}; let I := conductor ℤ a
    ∃ f g : 𝓞 K →+* ZMod 3, let P := RingHom.ker f; let Q := RingHom.ker g
      a^3=19 ∧ f a=1 ∧ g a=1 ∧ f b=0 ∧ g b=1 ∧ P.IsMaximal ∧ Q.IsMaximal ∧ P≠Q ∧
      P.absNorm=3 ∧ Q.absNorm=3 ∧ I=span {3,a-1} ∧ I=P*Q ∧ span {(3:𝓞 K)}=P^2*Q ∧
      I.absNorm=9 ∧ ¬I.IsPrincipal ∧ (∀ x, x∈T ↔ f x=g x) ∧
      (∀ i j k : ℤ, (i+j*a+k*a^2)∈I ↔ (3:ℤ)∣i+j+k) ∧
      (∃ h : (𝓞 K ⧸ I) ≃+* ZMod 3 × ZMod 3, ∀ x, h (Ideal.Quotient.mk I x)=(f x,g x)) ∧
      (I.comap T.val.toRingHom).IsPrime ∧ Nonempty (T ⧸ I.comap T.val.toRingHom ≃+* ZMod 3) := by
  let T := Algebra.adjoin ℤ {a}; let I := conductor ℤ a
  let f := rho a b A B C e E 0 (by decide); let g := rho a b A B C e E 1 (by decide)
  let P := RingHom.ker f; let Q := RingHom.ker g; let F := f.prod g
  have fv (i j k : ℤ) : f (v a b i j k)=(i:ZMod 3)+j := by
    change (e.equivFun _ 0:ZMod 3)+e.equivFun _ 1+(e.equivFun _ 2:ZMod 3)*0=_
    rw [coordinates a b e E]; simp
  have gv (i j k : ℤ) : g (v a b i j k)=(i:ZMod 3)+j+k := by
    change (e.equivFun _ 0:ZMod 3)+e.equivFun _ 1+(e.equivFun _ 2:ZMod 3)*1=_
    rw [coordinates a b e E]; simp
  have fa : f a=1 := by simpa [v] using fv 0 1 0
  have ga : g a=1 := by simpa [v] using gv 0 1 0
  have fb : f b=0 := by simpa [v] using fv 0 0 1
  have gb : g b=1 := by simpa [v] using gv 0 0 1
  have sf : Function.Surjective F := by
    rintro ⟨x,y⟩; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective y
    refine ⟨v a b i 0 (k-i),Prod.ext ?_ ?_⟩
    · change f _=_; rw [fv]; simp
    · change g _=_; rw [gv]; push_cast; ring
  have mem (x : 𝓞 K) : x∈T ↔ f x=g x := by
    constructor
    · intro H; induction H using Algebra.adjoin_induction with
      | mem w V => obtain rfl := Set.mem_singleton_iff.mp V; rw [fa,ga]
      | algebraMap => simp [eq_intCast]
      | add _ _ _ _ H J => simp [H,J]
      | mul _ _ _ _ H J => simp [H,J]
    · obtain ⟨i,j,k,rfl⟩ := expand a b e E x; rw [fv,gv]; intro h
      have H : (k:ZMod 3)=0 := by linear_combination -h
      obtain ⟨w,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H
      have aa : a∈T := Algebra.subset_adjoin (by simp)
      have V : 3*b=a^2+a+1 := by linear_combination -A
      dsimp [v]; push_cast; rw [mul_right_comm (3:𝓞 K),V]
      exact T.add_mem (T.add_mem (T.intCast_mem _) (T.mul_mem (T.intCast_mem _) aa))
        (T.mul_mem (T.add_mem (T.add_mem (T.pow_mem aa 2) aa) T.one_mem) (T.intCast_mem _))
  have ker : I=RingHom.ker F := by
    ext x; rw [mem_conductor_iff]; change _ ↔ (f x,g x)=(0,0)
    constructor
    · intro H; have L := (mem _).mp (H 1); rw [mul_one] at L
      have M := (mem _).mp (H b); rw [map_mul,map_mul,fb,gb,mul_zero,mul_one] at M
      exact Prod.ext (L.trans M.symm) M.symm
    · rintro H y; rw [mem,map_mul,map_mul,show f x=0 from congrArg Prod.fst H,
        show g x=0 from congrArg Prod.snd H,zero_mul,zero_mul]
  have row (x : 𝓞 K) : x∈I ↔ f x=0 ∧ g x=0 := by
    rw [ker,RingHom.mem_ker]; exact Prod.ext_iff
  have mp : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (sur f)
  have mq : Q.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (sur g)
  have ne : P≠Q := by
    intro H; have M : b∈P := fb; rw [H] at M; exact one_ne_zero (gb.symm.trans M)
  have prod : I=P*Q := by
    rw [mul_eq_inf_of_isCoprime (isCoprime_iff_sup_eq.mpr (mp.coprime_of_ne mq ne))]; ext; apply row
  have nm (h : 𝓞 K →+* ZMod 3) : (RingHom.ker h).absNorm=3 := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective (sur h)).toEquiv,Nat.card_zmod]
  have np := nm f; have nq := nm g; have ni : I.absNorm=9 := by rw [prod,map_mul,np,nq]
  have spanI : I=span {3,a-1} := by
    let J : Ideal (𝓞 K) := span {3,a-1}
    have h3 : (3:𝓞 K)∈J := subset_span (by simp); have ha : a-1∈J := subset_span (by simp)
    apply le_antisymm _ (span_le.mpr ?_)
    · intro x h; obtain ⟨i,j,k,rfl⟩ := expand a b e E x; obtain ⟨h0,h1⟩ := (row _).mp h
      rw [fv] at h0; rw [gv,h0,zero_add] at h1
      obtain ⟨u,U⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (i+j) 3).mp (by push_cast; exact h0)
      obtain ⟨w,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mp h1
      change i+j=3*u at U
      have H : v a b i j ((3:ℤ)*w)=3*(u:𝓞 K)+j*(a-1)+3*((w:𝓞 K)*b) := by
        have V := congrArg (Int.cast : ℤ → 𝓞 K) U; push_cast at V
        dsimp [v]; push_cast; linear_combination V
      change v a b i j (3*w)∈J; rw [H]
      exact J.add_mem (J.add_mem (J.mul_mem_right _ h3) (J.mul_mem_left _ ha))
        (J.mul_mem_right _ h3)
    · rintro _ (rfl|h)
      · exact (row _).mpr ⟨by rw [map_ofNat]; decide,by rw [map_ofNat]; decide⟩
      · obtain rfl := Set.mem_singleton_iff.mp h; exact (row _).mpr ⟨by simp [fa],by simp [ga]⟩
  have factor : P^2*Q=span {(3:𝓞 K)} := by
    rw [pow_two,mul_assoc,← prod]; apply normExt
    · apply Ideal.mul_le.mpr; intro x X y Y; rw [spanI,mem_span_pair] at Y
      obtain ⟨l,m,rfl⟩ := Y; obtain ⟨i,j,k,rfl⟩ := expand a b e E x
      change f _=0 at X; rw [fv] at X
      obtain ⟨u,U⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (i+j) 3).mp (by push_cast; exact X)
      change i+j=3*u at U; have eq := congrArg (Int.cast : ℤ → 𝓞 K) U; push_cast at eq
      have H : v a b i j k*(a-1)=3*((u:𝓞 K)*(a-1)+j*(b-a)+2*k) := by
        dsimp [v]; linear_combination (j:𝓞 K)*A+(k:𝓞 K)*C+(a-1)*eq
      apply mem_span_singleton.mpr; refine ⟨v a b i j k*l+m*((u:𝓞 K)*(a-1)+j*(b-a)+2*k),?_⟩
      linear_combination m*H
    · rw [map_mul,np,ni,show (3:𝓞 K)=((3:ℕ):𝓞 K) by simp,absNorm_span_natCast,
        Module.finrank_eq_card_basis e]; decide
    · rw [show (3:𝓞 K)=((3:ℕ):𝓞 K) by simp,absNorm_span_natCast]; positivity
  have non : ¬I.IsPrincipal := by
    rintro ⟨x,X⟩; have M : x∈I := X ▸ subset_span (by simp)
    obtain ⟨i,j,k,rfl⟩ := expand a b e E x; obtain ⟨h0,h1⟩ := (row _).mp M
    rw [fv] at h0; rw [gv,h0,zero_add] at h1
    obtain ⟨w,W⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mp h1; change k=3*w at W; subst k
    have V := normAt a b A B C e E i j w; rw [X,absNorm_span_singleton] at ni
    have no : ∀ r : ZMod 19, r^3≠9 ∧ r^3≠ -9 := by decide
    rcases Int.natAbs_eq_iff.mp ni with pos|neg
    · rw [pos] at V; exact (no _).1 (by simpa using V.symm)
    · rw [neg] at V; exact (no _).2 (by simpa using V.symm)
  let t := f.comp T.val.toRingHom
  have low : I.comap T.val.toRingHom=RingHom.ker t := by
    ext x; change x.val∈I ↔ f x.val=0; rw [row,← (mem _).mp x.property,and_self]
  refine ⟨f,g,by linear_combination a*A+3*C-A,fa,ga,fb,gb,mp,mq,ne,np,nq,spanI,prod,factor.symm,
    ni,non,mem,?_,?_,?_,?_⟩
  · intro i j k; rw [row]
    simp only [map_add,map_intCast,map_mul,map_pow,fa,ga,one_pow,mul_one,and_self]
    simpa only [Int.cast_add,Nat.cast_ofNat] using ZMod.intCast_zmod_eq_zero_iff_dvd (i+j+k) 3
  · change ∃ h : (𝓞 K ⧸ I) ≃+* ZMod 3 × ZMod 3, ∀ x, h (Ideal.Quotient.mk I x)=F x
    rw [ker]; exact ⟨RingHom.quotientKerEquivOfSurjective sf,fun _ ↦ rfl⟩
  · rw [low]; exact RingHom.ker_isPrime _
  · rw [low]; exact ⟨RingHom.quotientKerEquivOfSurjective (sur _)⟩

end MetaMathlibExt
