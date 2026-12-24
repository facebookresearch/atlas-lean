/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticOrderClassNumber
public import Mathlib.NumberTheory.Zsqrtd.Basic
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

/-! # Ordinary and narrow ideal classes in the three-power orders of the root-two field -/

namespace MetaMathlibExt
private abbrev R := Zsqrtd 2
private def u : Rˣ := Units.mkOfMulEqOne ⟨1,1⟩ ⟨-1,1⟩ (by decide)
private lemma gen1 (z : R) (H : z.norm = 1) : ∃ j : ℤ, z = (u ^ (2 * j)).val ∨ z =
    -(u ^ (2 * j)).val := by
  let s : Pell.Solution₁ 2 := .mk 3 2 (by decide)
  have fs : Pell.IsFundamental s := by
    refine ⟨by decide,by decide,?_⟩; intro b bx; change 3≤b.x
    by_contra! lt; have E := b.prop; have X : b.x=2 := by omega
    have H : 2*b.y^2=3 := by rw [X] at E; linarith
    omega
  let t : Pell.Solution₁ 2 := .mk z.re z.im (by simpa [Zsqrtd.norm_def,pow_two,mul_assoc] using H)
  have lift : Unitary.toUnits s=u^2 := by apply Units.ext; decide
  obtain ⟨j,J|J⟩ := fs.eq_zpow_or_neg_zpow t
  all_goals refine ⟨j,?_⟩; have K := congrArg (fun b : Pell.Solution₁ 2 ↦ (b:R)) J
  all_goals have L : Unitary.toUnits (s^j) = u^(2*j) := by calc
    _ = (Unitary.toUnits s)^j := (Unitary.toUnits (R:=R)).map_zpow (s : unitary R) j
    _ = (u^(2:ℕ))^j := congrArg (·^j) lift
    _ = _ := (zpow_mul u 2 j).symm
  · exact Or.inl (K.trans (congrArg Units.val L))
  · exact Or.inr (K.trans (congrArg (fun b : Rˣ ↦ -b.val) L))
private lemma gen (z : R) (h : z.norm = 1 ∨ z.norm = -1) : ∃ j : ℤ, z = (u ^ j).val ∨ z =
    -(u ^ j).val := by
  rcases h with H|H
  · obtain ⟨j,J⟩ := gen1 z H; exact ⟨2*j,J⟩
  · have G : (z*u⁻¹.val).norm=1 := by rw [Zsqrtd.norm_mul,H]; decide
    obtain ⟨j,J|J⟩ := gen1 _ G
    all_goals refine ⟨2*j+1,?_⟩; rw [zpow_add,zpow_one,Units.val_mul]; have E :=
        congrArg (·*u.val) J
    all_goals rw [mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one] at E
    · exact Or.inl E
    · exact Or.inr (by rwa [neg_mul] at E)
private abbrev F (i : ℕ) : ℤ := 3^(i+1)
private abbrev d (i : ℕ) := 4*3^i
private lemma vf (i : ℕ) : ((F i:ℤ):ZMod 3)=0 := by
  dsimp only [F]
  rw [Int.cast_pow,Int.cast_ofNat,show (3:ZMod 3)=0 by decide,zero_pow (by omega : i+1≠0)]
private lemma cubeLift (i : ℕ) : ∃ b : ℤ, ((u^(d i)).val).im=F i*b ∧
    (((u^(d i)).val).re:ZMod 3)= -1 ∧ (b:ZMod 3)=1 := by
  induction i with
  | zero => exact ⟨4,by decide,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨b,B,A,T⟩ := ih; let z := (u^(d i)).val
    have D : d (i+1)=d i*3 := by dsimp [d]; ring
    have P : (u^(d (i+1))).val=z^3 := by rw [D,pow_mul,Units.val_pow_eq_pow_val]
    let t : ℤ := 3^i; let c := z.re^2*b+6*t^2*b^3
    change z.im=F i*b at B; change (z.re:ZMod 3)= -1 at A
    refine ⟨c,?_,?_,?_⟩
    · rw [P]
      simp only [pow_succ,pow_zero,one_mul,Zsqrtd.im_mul,Zsqrtd.re_mul,B]
      dsimp only [c,t,F];ring
    · rw [P]
      simp only [pow_succ,pow_zero,one_mul,Zsqrtd.im_mul,Zsqrtd.re_mul,B]
      push_cast
      rw [A,show (3:ZMod 3)=0 by decide]
      ring
    · dsimp only [c]; push_cast; rw [A,T,show (6:ZMod 3)=0 by decide]; ring
private lemma linearLift (z : R) (i : ℕ) (b : ℤ) (B : z.im = F i * b) (A : (z.re : ZMod 3) = -1)
    (T : (b : ZMod 3) = 1)
    (j : ℕ) : ∃ v : ℤ, (z^j).im=F i*v ∧ ((z^j).re:ZMod 3)=(-1)^j ∧
      -(v:ZMod 3)=j*(-1)^j := by
  induction j with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨v,V,E,L⟩ := ih; let w := z^j
    refine ⟨w.re*b+v*z.re,?_,?_,?_⟩
    · rw [pow_succ,Zsqrtd.im_mul,V,B]; dsimp only [w];ring
    · rw [pow_succ,pow_succ,Zsqrtd.re_mul,V,B]
      push_cast
      rw [E,A,show (3:ZMod 3)=0 by decide,zero_pow (by omega : i+1≠0)];ring
    · dsimp only [w]; push_cast; rw [E,A,T,pow_succ]; linear_combination -L
private lemma zero3 (a : ℤ) : (a:ZMod 3)=0 ↔ (3:ℤ)∣a := ZMod.intCast_zmod_eq_zero_iff_dvd ..
private lemma period (i n : ℕ) : (F i∣(u^n).val.im) ↔ d i∣n := by
  induction i generalizing n with
  | zero =>
    have P (j : ℕ) : ((u^(4*j)).val.re:ZMod 3)=(-1)^j ∧ ((u^(4*j)).val.im:ZMod 3)=0 := by
      obtain ⟨v,V,E,_⟩ := linearLift (u^4).val 0 4 (by decide) (by decide) (by decide) j
      rw [pow_mul,Units.val_pow_eq_pow_val]; exact ⟨E,by rw [V,Int.cast_mul,vf,zero_mul]⟩
    have tail (k : Fin 4) : ((u^k.val).val.im:ZMod 3)=0 ↔ k=0 := by fin_cases k <;> decide
    let k : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩; let j := n/4
    change (3:ℤ)∣_ ↔ 4∣n
    rw [← zero3 (u^n).val.im,show n=4*j+k.val by dsimp [j,k]; omega,pow_add,Units.val_mul,
        Zsqrtd.im_mul]
    have ⟨X,Y⟩ := P j
    simp only [Int.cast_add,Int.cast_mul]
    rw [X,Y,zero_mul,add_zero,mul_eq_zero]
    simp only [pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:ZMod 3)≠0)),false_or,tail]
    rw [← Fin.val_inj]
    dsimp [k,j];omega
  | succ i ih =>
    have E : F (i+1)=F i*3 := by dsimp [F];ring
    have D : d (i+1)=d i*3 := by dsimp [d];ring
    by_cases h : d i∣n
    · obtain ⟨j,rfl⟩ := h; obtain ⟨b,B,A,T⟩ := cubeLift i
      obtain ⟨v,V,_,L⟩ := linearLift (u^(d i)).val i b B A T j
      rw [pow_mul,Units.val_pow_eq_pow_val,V,E,D,Int.mul_dvd_mul_iff_left (by positivity : F i≠0),
          Nat.mul_dvd_mul_iff_left (by positivity : 0<d i)]
      rw [← zero3 v,← ZMod.natCast_eq_zero_iff j 3]; constructor
      · intro h
        rw [h,neg_zero] at L
        exact (mul_eq_zero.mp L.symm).resolve_right (pow_ne_zero _ (by decide))
      · intro h; rw [h,zero_mul] at L; simpa using L
    · exact iff_of_false (fun bad ↦ h ((ih n).mp ((show F i∣F (i+1) from ⟨3,E⟩).trans bad)))
        (fun bad ↦ h ((show d i∣d (i+1) from ⟨3,D⟩).trans bad))
open NumberField Module Ideal
private lemma integralCoords {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    (m : ℤ) (sf : Squarefree m) (h1 : m ≠ 1) (h4 : m % 4 ≠ 1) (ns : ∀ x : ℤ,m ≠ x * x)
    (s : 𝓞 K) (S : s^2=m) : ∃ e : Zsqrtd m ≃+* 𝓞 K, ∀ z, e z=z.re+z.im*s := by
  let r : {x : 𝓞 K // x*x=(m:ℤ)} := ⟨s,by simpa only [← sq] using S⟩
  let f := Zsqrtd.lift r
  have V (z : Zsqrtd m) : f z=z.re+z.im*s := Zsqrtd.lift_apply_apply r z
  have W : (s:K)^2=m := by exact_mod_cast congrArg Subtype.val S
  have sur : Function.Surjective f := by
    intro x; obtain ⟨a,b,B⟩ := (mem_integralClosure_iff_of_sq_eq hk W sf h1 x).mp x.property
    refine ⟨⟨a,b⟩,RingOfIntegers.ext ?_⟩
    rw [V]
    change (a:K)+b*(s:K)=x
    simpa only [ite_eq_right h4] using B.symm
  exact ⟨RingEquiv.ofBijective f ⟨Zsqrtd.lift_injective r ns,sur⟩,V⟩
private lemma classOne {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2) (s : 𝓞 K)
    (S : s ^ 2 = 2) : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have W : (s:K)^2=(2:ℤ) := by exact_mod_cast congrArg Subtype.val S
  have D := discr_eq_of_sq_eq hk W
      (by rw [← Int.squarefree_natAbs]; exact Nat.prime_two.squarefree : Squarefree (2:ℤ))
      (by decide)
  have T := InfinitePlace.card_add_two_mul_card_eq_rank K; rw [hk] at T
  have L : InfinitePlace.nrComplexPlaces K≤1 := by omega
  rw [D,hk]
  interval_cases h : InfinitePlace.nrComplexPlaces K <;> norm_num
  nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
private lemma threePrime : Prime (3:R) := by
  have dvd (z : R) : (3:R)∣z ↔ (3:ℤ)∣z.norm := by
    constructor
    · rintro ⟨v,rfl⟩
      rw [Zsqrtd.norm_mul,show (3:R).norm=9 by decide]
      exact dvd_mul_of_dvd_left (by decide) _
    · intro h; have H := (zero3 z.norm).mpr h; rw [Zsqrtd.norm_def] at H; push_cast at H
      have chk : ∀ a b : ZMod 3, a*a-2*b*b=0 → a=0 ∧ b=0 := by decide
      obtain ⟨a,b⟩ := chk _ _ H; obtain ⟨x,X⟩ := (zero3 _).mp a; obtain ⟨y,Y⟩ := (zero3 _).mp b
      have r : (3:R).re=3 := by decide
      have k : (3:R).im=0 := by decide
      refine ⟨⟨x,y⟩,Zsqrtd.ext ?_ ?_⟩
      · simpa [Zsqrtd.re_mul,r,k] using X
      · simpa [Zsqrtd.im_mul,r,k] using Y
  refine ⟨by decide,by rw [← Zsqrtd.norm_eq_one_iff];decide,?_⟩
  intro x y h; rw [dvd,Zsqrtd.norm_mul] at h; simpa only [dvd] using Int.prime_three.dvd_mul.mp h
private lemma orderMem {K : Type*} [Field K] [NumberField K] (e : R ≃+* 𝓞 K) (i : ℕ) (z : R) :
    (e z:K)∈orderOfConductor K (3^(i+1)) ↔ F i∣z.im := by
  let n : ℕ := 3^(i+1)
  have V (a b : ℤ) (t : R) : e ((a:R)+(b:R)*t)=(a:𝓞 K)+b*e t := by simp
  constructor
  · rintro ⟨a,y,Y,E⟩; obtain ⟨t,T⟩ := e.surjective (⟨y,Y⟩:𝓞 K)
    have eq : z=(a:R)+(n:R)*t := by
      apply e.injective; rw [map_add,map_intCast,map_mul,map_natCast,T]; apply RingOfIntegers.ext
      change (e z:K)=a+n*y; exact E
    have I := congrArg Zsqrtd.im eq
    simp only [Zsqrtd.im_add,Zsqrtd.im_intCast,Zsqrtd.im_mul,Zsqrtd.im_natCast,Zsqrtd.re_natCast,
        zero_mul,zero_add,add_zero] at I
    exact ⟨t.im,by exact_mod_cast I⟩
  · rintro ⟨b,B⟩; let t : R := ⟨0,b⟩; refine ⟨z.re,e t,(e t).property,?_⟩
    have eq : z=(z.re:R)+(n:R)*t := by
      apply Zsqrtd.ext <;> simp only [t,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,
          Zsqrtd.re_intCast,Zsqrtd.im_intCast,Zsqrtd.re_natCast,Zsqrtd.im_natCast,mul_zero,
          zero_mul,zero_add,add_zero]
      exact_mod_cast B
    have eq' : e z=(z.re:𝓞 K)+(n:𝓞 K)*(e t) := by
      conv_lhs => rw [eq,map_add,map_intCast,map_mul,map_natCast]
    exact congrArg Subtype.val eq'
private lemma unitMem {K : Type*} [Field K] [NumberField K] (e : R ≃+* 𝓞 K) (i : ℕ) (z : Rˣ) :
    let hO := isOrder_orderOfConductor (K:=K) (3^(i+1)) (by positivity)
    Units.mapEquiv e.toMulEquiv z∈hO.unitsInclMap.range ↔ F i∣z.val.im := by
  dsimp only; let hO := isOrder_orderOfConductor (K:=K) (3^(i+1)) (by positivity)
  constructor
  · rintro ⟨v,V⟩
    apply (orderMem e i z.val).mp
    change ((Units.mapEquiv e.toMulEquiv z).val:K)∈_
    rw [← V]
    exact v.val.property
  · intro B; have eq : z.val*z⁻¹.val=1 := z.val_inv
    have A := congrArg Zsqrtd.re eq; have C := congrArg Zsqrtd.im eq
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_one,Zsqrtd.im_one] at A C
    have dvd : z.val.im∣z⁻¹.val.im := ⟨2*z⁻¹.val.im^2-z⁻¹.val.re^2,
        by linear_combination -z⁻¹.val.im*A+z⁻¹.val.re*C⟩
    let x : orderOfConductor K (3^(i+1)) := ⟨(e z.val:K),(orderMem ..).mpr B⟩
    let y : orderOfConductor K (3^(i+1)) := ⟨(e z⁻¹.val:K),(orderMem ..).mpr (B.trans dvd)⟩
    have xy : x*y=1 := by
      apply Subtype.ext; change (e z.val:K)*(e z⁻¹.val:K)=1
      exact congrArg Subtype.val (show e z.val*e z⁻¹.val=1 by rw [← map_mul,eq,map_one])
    exact ⟨Units.mkOfMulEqOne x y xy,rfl⟩
private lemma cyclicIndex {G : Type*} [CommGroup G] (H : Subgroup G) (v z : G) (m : ℕ)
    (Z : z ∈ H) (P : ∀ n : ℕ,v ^ n ∈ H ↔ m ∣ n) (Gens : ∀ x : G, ∃ j : ℤ, x = v ^ j ∨ x =
        z * v ^ j) :
    H.index=m ∧ ∀ x, x∈H ↔ ∃ j : ℤ, x=v^((m:ℤ)*j) ∨ x=z*v^((m:ℤ)*j) := by
  let q := QuotientGroup.mk' H
  have eq (x : G) : q x=1 ↔ x∈H := QuotientGroup.eq_one_iff _
  have nat (n : ℕ) : q v^n=1 ↔ m∣n := by rw [← q.map_pow,eq,P]
  have O : orderOf (q v)=m := Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((nat _).mpr
      dvd_rfl)) ((nat _).mp (pow_orderOf_eq_one _))
  have zm (j : ℤ) : q (z*v^j)=q v^j := by rw [q.map_mul,(eq _).mpr Z,one_mul,q.map_zpow]
  have cyc (t : G ⧸ H) : t∈Subgroup.zpowers (q v) := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H t; obtain ⟨j,rfl|rfl⟩ := Gens x
    · exact ⟨j,(q.map_zpow v j).symm⟩
    · exact ⟨j,(zm j).symm⟩
  refine ⟨(orderOf_eq_card_of_forall_mem_zpowers cyc).symm.trans O,?_⟩;intro x;constructor
  · intro h; obtain ⟨j,rfl|rfl⟩ := Gens x
    all_goals have t := (eq _).mpr h; first | rw [q.map_zpow] at t | rw [zm] at t
    all_goals obtain ⟨k,E⟩ := orderOf_dvd_iff_zpow_eq_one.mpr t; rw [O] at E; exact ⟨k,
        by rw [← E];tauto⟩
  · rintro ⟨j,rfl|rfl⟩; all_goals apply (eq _).mp; first | rw [q.map_zpow] | rw [zm]
    all_goals exact orderOf_dvd_iff_zpow_eq_one.mp (by rw [O];exact dvd_mul_right ..)
private lemma unitIndex {K : Type*} [Field K] [NumberField K] (e : R ≃+* 𝓞 K) (i : ℕ) :
    let H := (isOrder_orderOfConductor (K:=K) (3^(i+1)) (by positivity)).unitsInclMap.range
    let v := Units.mapEquiv e.toMulEquiv u
    H.index=d i ∧ ∀ x : (𝓞 K)ˣ, x∈H ↔ ∃ j : ℤ, x=v^((d i:ℤ)*j) ∨ x= -v^((d i:ℤ)*j) := by
  let H := (isOrder_orderOfConductor (K:=K) (3^(i+1)) (by positivity)).unitsInclMap.range
  let f := Units.mapEquiv e.toMulEquiv; let v := f u
  have P (n : ℕ) : v^n∈H ↔ d i∣n := by
    change f u^n∈H ↔ _
    rw [← map_pow]
    exact (unitMem e i (u^n)).trans (period i n)
  have gen (x : (𝓞 K)ˣ) : ∃ j : ℤ, x=v^j ∨ x= -v^j := by
    obtain ⟨a,rfl⟩ := f.surjective x; have U := Zsqrtd.norm_eq_one_iff.mpr a.isUnit
    obtain ⟨j,J|J⟩ := gen a.val (by omega : a.val.norm=1 ∨ a.val.norm= -1)
    · exact ⟨j,Or.inl (by rw [← map_zpow]; exact congrArg f (Units.ext J))⟩
    · exact ⟨j,Or.inr (by rw [← map_zpow]; apply Units.ext; change e a.val= -e (u^j).val; rw [J,
        map_neg])⟩
  have negmul (a : (𝓞 K)ˣ) : (-1)*a= -a := by apply Units.ext; change -1*a.val= -a.val;ring
  have out := cyclicIndex (G:=(𝓞 K)ˣ) H v (-1) (d i) (show (-1:(𝓞 K)ˣ)∈H from ⟨-1,rfl⟩) P
      (by simpa only [negmul] using gen)
  change H.index=d i ∧ ∀ x : (𝓞 K)ˣ, x∈H ↔ ∃ j : ℤ, x=v^((d i:ℤ)*j) ∨ x= -v^((d i:ℤ)*j)
  refine ⟨out.1,?_⟩; intro x; refine (out.2 x).trans ?_;apply exists_congr;intro j;rw [negmul]
open scoped nonZeroDivisors
private def positivePair {K : Type*} [Field K] (σ τ : K →+* ℝ) : Subgroup Kˣ where
  carrier := {x | 0<σ x ∧ 0<τ x}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by simpa using mul_pos a c,by simpa using mul_pos b d⟩
  inv_mem' := by rintro x ⟨a,b⟩; exact ⟨by simpa using inv_pos.mpr a,by simpa using inv_pos.mpr b⟩
private def samePair {K : Type*} [Field K] (σ τ : K →+* ℝ) : Subgroup Kˣ where
  carrier := {x | 0<σ x*τ x}
  one_mem' := by simp
  mul_mem' := by
    intro a b A B; change 0<σ (a.val*b.val)*τ (a.val*b.val); rw [map_mul,map_mul]
    change 0<σ a*τ a at A; change 0<σ b*τ b at B; convert mul_pos A B using 1; ring
  inv_mem' := by
    intro a A; change 0<σ ((a⁻¹:Kˣ):K)*τ ((a⁻¹:Kˣ):K)
    rw [Units.val_inv_eq_inv_val,map_inv₀,map_inv₀,← mul_inv]; exact inv_pos.mpr A
private lemma narrow {K : Type*} [Field K] (O : Subalgebra ℤ K) [IsFractionRing O K] (σ τ : K →+* ℝ)
    (w : Kˣ) (W : σ w * τ w < 0) (triv : Nat.card (ClassGroup O) = 1)
    (units : ∀ v : Oˣ, ∃ y : Kˣ, (v.val:K)=y.val^2 ∨ (v.val:K)= -y.val^2) :
    ((positivePair σ τ).map (toPrincipalIdeal O K)).index=2 := by
  let p := toPrincipalIdeal O K; let H := samePair σ τ; let S := positivePair σ τ
  have sur : Function.Surjective p := by
    have I : p.range.index=1 := (Nat.card_congr (ClassGroup.equiv (R:=O) K).toEquiv).symm.trans triv
    exact MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp I)
  have ker (z : Kˣ) (h : z∈p.ker) : ∃ v : Oˣ,(v.val:K)=z := by
    have e : (FractionalIdeal.spanSingleton (nonZeroDivisors O)) (z:K)=1 := by
      rw [← coe_toPrincipalIdeal]
      exact congrArg Units.val (MonoidHom.mem_ker.mp h)
    have eq : (FractionalIdeal.spanSingleton (nonZeroDivisors O))
        (1:K)=FractionalIdeal.spanSingleton _ (z:K) := by
      rw [map_one,e]
    obtain ⟨v,V⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp eq
    exact ⟨v,by change (v.val:K)*1=z at V; simpa using V⟩
  have sub : p.ker≤H := by
    intro z h; obtain ⟨v,V⟩ := ker z h; obtain ⟨y,Y|Y⟩ := units v
    all_goals
      change 0<σ z*τ z; rw [← V,Y]; simp only [map_pow,map_neg,neg_mul_neg]
      exact mul_pos (sq_pos_of_ne_zero ((map_ne_zero σ).mpr y.ne_zero))
        (sq_pos_of_ne_zero ((map_ne_zero τ).mpr y.ne_zero))
  have eq : S.map p=H.map p := by
    have inc : S≤H := by intro z hz; change 0<σ z ∧ 0<τ z at hz; exact mul_pos hz.1 hz.2
    apply le_antisymm (Subgroup.map_mono inc)
    rintro _ ⟨z,h,rfl⟩; change 0<σ z*τ z at h
    rcases (mul_pos_iff.mp h) with P|N
    · exact ⟨z,P,rfl⟩
    · have sign : p (-1)=1 := by
        apply Units.ext; rw [coe_toPrincipalIdeal]; change FractionalIdeal.spanSingleton _ (-1:K)=1
        rw [← map_one (FractionalIdeal.spanSingleton O⁰ : K →*₀ FractionalIdeal O⁰ K)]
        apply FractionalIdeal.spanSingleton_eq_spanSingleton.mpr; exact ⟨-1,by simp⟩
      exact ⟨-z,⟨by simpa using neg_pos.mpr N.1,by simpa using neg_pos.mpr N.2⟩,
          by rw [show -z=(-1)*z by simp,p.map_mul,sign,one_mul]⟩
  change (S.map p).index=2; rw [eq,H.index_map_eq sur sub,H.index_eq_two_iff]; refine ⟨w,?_⟩
  intro z; have Z := mul_ne_zero ((map_ne_zero σ).mpr z.ne_zero) ((map_ne_zero τ).mpr z.ne_zero)
  change Xor (0<σ (z.val*w.val)*τ (z.val*w.val)) (0<σ z*τ z)
  rw [map_mul,map_mul,show σ z*σ w*(τ z*τ w)=(σ z*τ z)*(σ w*τ w) by ring,xor_iff_or_and_not_and]
  rcases lt_or_gt_of_ne Z with neg|pos
  · exact ⟨Or.inl (mul_pos_of_neg_of_neg neg W),fun h ↦ neg.not_gt h.2⟩
  · exact ⟨Or.inr pos,fun h ↦ (mul_neg_of_pos_of_neg pos W).not_gt h.1⟩

/-- **Ordinary and narrow classes in three-power orders of the root-two field.**
For $i\geq0$, put $O=ℤ+3^{i+1}ℤ[√2]$. Its units are precisely the signed powers
of $(1+√2)^{4\cdot3^i}$. Every invertible ideal class is principal, but quotienting by
those principal ideals with a totally positive generator gives a group of order two.

Source: K. Conrad, [*Dirichlet’s unit theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf),
Examples 4.1–4.2, p. 8, for the maximal order and conductor three. The conductor tower,
its ordinary class numbers, and its narrow class numbers are derived here. -/
public theorem ordinary_and_narrow_classes_in_the_three_power_orders_of_the_root_two_field
    {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2) (s : 𝓞 K) (S : s ^ 2 = 2) (i : ℕ) :
    let O := orderOfConductor K (3^(i+1))
    let h := isOrder_orderOfConductor (K:=K) (3^(i+1)) (by positivity)
    letI rootTwoOrderFractionRing : IsFractionRing O K := h.isFractionRing
    let ε : (𝓞 K)ˣ := Units.mkOfMulEqOne (1+s) (s-1) (by linear_combination S)
    let m : ℕ := 4*3^i
    h.unitsInclMap.range.index=m ∧
      (∀ x : (𝓞 K)ˣ, x∈h.unitsInclMap.range ↔ ∃ j : ℤ, x=ε^((m:ℤ)*j) ∨ x= -ε^((m:ℤ)*j)) ∧
      Nat.card (ClassGroup O)=1 ∧
      ∀ (σ τ : K →+* ℝ), 0<σ s → τ s<0 → ∀ P : Subgroup Kˣ,
        (∀ x : Kˣ, x∈P ↔ 0<σ x ∧ 0<τ x) → (P.map (toPrincipalIdeal O K)).index=2 := by
  intro O h ε m
  have no : ∀ x : ℤ, 2≠x*x := by
    intro x E
    have h : -1≤x ∧ x≤1 := by constructor <;> nlinarith [sq_nonneg (x-2),sq_nonneg (x+2)]
    obtain ⟨l,u⟩ := h; interval_cases x <;> omega
  obtain ⟨e,V⟩ := integralCoords hk 2
    (by rw [← Int.squarefree_natAbs]; exact Nat.prime_two.squarefree) (by decide) (by decide)
    no s (by norm_num;exact S)
  have uv : Units.mapEquiv e.toMulEquiv u=ε := by
    apply Units.ext;change e (⟨1,1⟩:R)=1+s
    rw [V];norm_num
  obtain ⟨ix,gens⟩ := unitIndex e i; rw [uv] at gens
  have P : Prime (3:𝓞 K) := by simpa only [map_ofNat] using (MulEquiv.prime_iff e).mpr threePrime
  have P' : Prime (3:integralClosure ℤ K) := P
  have pp : Prime (span ({3}:Set (integralClosure ℤ K))) := (Ideal.prime_iff_isPrime
      (by simp)).mpr ((span_singleton_prime (by norm_num : (3:integralClosure ℤ K)≠0)).mpr P')
  have sign : quadraticSplittingSign K 3= -1 := (quadraticSplittingSign_eq_neg_one_iff hk
      (by decide)).mpr ⟨_,by simpa [normalize_eq] using
      UniqueFactorizationMonoid.normalizedFactors_irreducible pp.irreducible⟩
  have card : Nat.card (ClassGroup O)=1 := by
    have form := natCard_classGroup_orderOfConductor hk (3^(i+1)) (by positivity)
    rw [ix,classOne hk s S,Nat.primeFactors_prime_pow (by omega : i+1≠0) (by decide : Nat.Prime 3),
        Finset.prod_singleton,sign] at form
    change (Nat.card (ClassGroup O):ℚ)*(d i:ℕ)=_ at form
    dsimp only [d] at form
    push_cast at form
    rw [pow_succ (3:ℚ)] at form
    have H : (Nat.card (ClassGroup O):ℚ)=1 := by
      nlinarith only [form,pow_pos (by norm_num : (0:ℚ)<3) i, mul_pos (pow_pos
          (by norm_num : (0:ℚ)<3) i) (show (0:ℚ)<1 by decide)]
    exact_mod_cast H
  refine ⟨ix,gens,card,?_⟩
  intro σ τ pos neg P desc
  have eq : P=positivePair σ τ := by ext x;exact desc x
  rw [eq]
  let w : Kˣ := Units.mk0 (s:K) (fun h ↦ by rw [h,map_zero] at pos;exact lt_irrefl _ pos)
  let rootTwoOrderFractionRingProof : IsFractionRing O K := h.isFractionRing
  apply narrow O σ τ w (mul_neg_of_pos_of_neg pos neg) card
  intro a; let x := h.unitsInclMap a
  obtain ⟨j,J|J⟩ := (gens x).mp ⟨a,rfl⟩
  all_goals
    let y := Units.map ((algebraMap (𝓞 K) K).toMonoidHom) (ε^((2*(3:ℤ)^i)*j))
    refine ⟨y,?_⟩
    have E : ε^((d i:ℤ)*j)=(ε^((2*(3:ℤ)^i)*j))^2 := by
      rw [← zpow_natCast,← zpow_mul];congr 1;dsimp [d];ring
    rw [E] at J;have V := congrArg (fun v : (𝓞 K)ˣ ↦ (v.val:K)) J
  · left; simp only [Units.val_pow_eq_pow_val,map_pow] at V; convert V using 1 <;> rfl
  · right
    simp only [Units.val_neg,Units.val_pow_eq_pow_val,map_neg,map_pow] at V
    convert V using 1 <;> rfl

end MetaMathlibExt
