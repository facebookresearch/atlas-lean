/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.Order
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open scoped Quaternion Pointwise
open QuaternionAlgebra

namespace MetaMathlibExt
namespace ThirtySevenOrders

private abbrev Q := ℍ[ℚ,(-2:ℚ),(-37:ℚ)]
private abbrev V := Fin 4 → ℤ
private def base : Fin 4 → Fin 4 → Q := ![
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1/2, 1/2, 1/2, 0⟩, ⟨1/2, 1/4, 0, 1/4⟩],
  ![⟨1, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨1/2, -7/6, 1/6, 0⟩, ⟨1/2, -3/4, 0, 1/4⟩],
  ![⟨3, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨3/2, -1/2, 1/2, 0⟩, ⟨1/2, 3/4, 0, -1/4⟩],
  ![⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1/2, 1/6, -1/6, 0⟩, ⟨1/6, -1/4, 0, 1/12⟩]]
private def coords (k : Fin 4) (x : Q) : Fin 4 → ℚ := ![
  ![1*x.re+(-1)*x.imJ+(-2)*x.imK, 1*x.imI+(-1)*x.imJ+(-1)*x.imK, 2*x.imJ, 4*x.imK],
  ![1*x.re+(-3)*x.imJ+(-2)*x.imK, 1/3*x.imI+7/3*x.imJ+1*x.imK, 6*x.imJ, 4*x.imK],
  ![1/3*x.re+(-1)*x.imJ+2/3*x.imK, 1/3*x.imI+1/3*x.imJ+1*x.imK, 2*x.imJ, (-4)*x.imK],
  ![1*x.re+3*x.imJ+(-2)*x.imK, (-1)*x.imI+(-1)*x.imJ+(-3)*x.imK, (-6)*x.imJ, 12*x.imK]] k
/-- The two orders, the connecting ideal, and its conjugate divided by three, in that order. -/
public def lattice (k : Fin 4) : Submodule ℤ ℍ[ℚ,(-2:ℚ),(-37:ℚ)] :=
  Submodule.span ℤ (Set.range (base k))
private lemma base_mem (k j) : base k j ∈ lattice k := Submodule.subset_span ⟨j,rfl⟩
private lemma rebuild (k : Fin 4) (x : Q) : ∑ i, coords k x i • base k i=x := by
  fin_cases k <;> ext <;> simp [coords,base,Fin.sum_univ_four] <;> ring
private lemma combine (k : Fin 4) (v : V) : ∑ i, v i • base k i ∈ lattice k :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (base_mem k i))
private lemma mem_of_coords (k : Fin 4) (x : Q) (v : V) (h : ∀ i, coords k x i = v i) :
    x ∈ lattice k := by
  rw [←rebuild k x]; simpa only [h,Int.cast_smul_eq_zsmul] using combine k v
private def prodtab : Fin 6 → Fin 3 → Fin 4 :=
  ![![2, 3, 1], ![3, 2, 0], ![2, 0, 2], ![1, 2, 2], ![1, 1, 1], ![0, 0, 0]]
private def cert : Fin 6 → Fin 4 → Fin 16 → ℤ := ![
  ![![-1, 0, 0, 4, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, 0, 3, 0, 0, 0, 0, 0, -2, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![4, 0, -3, -2, 0, 0, 1, -3, 0, 0, 0, 0, 0, 0, 0, 0],
    ![12, 0, -10, -6, 0, 0, 3, -10, 0, 0, 0, 0, 0, 0, 0, 0],
    ![8, 0, -6, -4, 0, 0, 2, -7, 0, 0, 0, 0, 0, 0, 0, 0],
    ![16, 0, -13, -9, 0, 0, 4, -13, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, -1, 1, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0],
    ![3, 3, 0, -3, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0]],
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]
private def qa {α : Type*} (k : Fin 4) (s : Fin 4 → α) := s k
private lemma prods (k : Fin 6) :
    lattice (prodtab k 0)*lattice (prodtab k 1)=lattice (prodtab k 2) := by
  let a := prodtab k 0; let b := prodtab k 1; let c := prodtab k 2
  apply le_antisymm
  · rw [lattice,lattice,Submodule.span_mul_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    let q := base a i*base b j
    refine mem_of_coords c q (fun t => (coords c q t).num) ?_
    exact (by decide +kernel : ∀ (k : Fin 6) (i j t : Fin 4),
      let q := base (prodtab k 0) i*base (prodtab k 1) j
      let r := coords (prodtab k 2) q t; r=(r.num:ℚ)) k i j
  · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    let v (n : Fin 16) := base a ⟨n.val/4,by omega⟩*base b ⟨n.val%4,by omega⟩
    have eq : base c i=∑ n, cert k i n • v n := by
      apply QuaternionAlgebra.ext
      all_goals first
        | exact (by decide +kernel : ∀ (k : Fin 6) (i : Fin 4),
            (base (prodtab k 2) i).re=(∑ n : Fin 16, cert k i n •
              (base (prodtab k 0) ⟨n.val/4,by omega⟩*base (prodtab k 1) ⟨n.val%4,by omega⟩)).re) k i
        | apply (by decide +kernel : ∀ (k : Fin 6) (i : Fin 4),
            (base (prodtab k 2) i).imI=(∑ n : Fin 16, cert k i n •
              (base (prodtab k 0) ⟨n.val/4,by omega⟩*
                base (prodtab k 1) ⟨n.val%4,by omega⟩)).imI) k i
        | apply (by decide +kernel : ∀ (k : Fin 6) (i : Fin 4),
            (base (prodtab k 2) i).imJ=(∑ n : Fin 16, cert k i n •
              (base (prodtab k 0) ⟨n.val/4,by omega⟩*
                base (prodtab k 1) ⟨n.val%4,by omega⟩)).imJ) k i
        | apply (by decide +kernel : ∀ (k : Fin 6) (i : Fin 4),
            (base (prodtab k 2) i).imK=(∑ n : Fin 16, cert k i n •
              (base (prodtab k 0) ⟨n.val/4,by omega⟩*
                base (prodtab k 1) ⟨n.val%4,by omega⟩)).imK) k i
    change base c i ∈ lattice a*lattice b; rw [eq]
    exact Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _
      (Submodule.mul_mem_mul (base_mem a ⟨n.val/4,by omega⟩) (base_mem b ⟨n.val%4,by omega⟩)))
private lemma isOrder (k : Fin 2) : IsOrder (lattice k.castSucc.castSucc) where
  one_mem := by fin_cases k <;> exact base_mem _ 0
  mul_mem := by
    intro x y hx hy
    exact (show lattice k.castSucc.castSucc*lattice k.castSucc.castSucc=
        lattice k.castSucc.castSucc by
      fin_cases k <;> first | exact prods 5 | exact prods 4) ▸ Submodule.mul_mem_mul hx hy
  spanTop := by
    apply top_unique; intro x _; rw [←rebuild k.castSucc.castSucc x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (base_mem _ i))
  fg := Submodule.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩

private def N (x : Q) := x.re^2+2*x.imI^2+37*x.imJ^2+74*x.imK^2
private lemma nmul (x y : Q) : N (x*y)=N x*N y := by simp [N]; ring
private def comb (k : Fin 4) (a : V) := ∑ i, a i • base k i
private lemma repr' {k : Fin 4} {x : Q} (h : x ∈ lattice k) : ∃ a : V, x=comb k a := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; use Pi.single j 1; simp [comb,Pi.single_apply,ite_smul]
  | zero => use 0; simp [comb]
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy; use a+b
    simp [comb,add_smul,Finset.sum_add_distrib]
  | smul n x _ hx => obtain ⟨a,rfl⟩ := hx; use n • a; simp [comb,Finset.smul_sum,mul_smul]
private def polyO (a : V) :=
  a 0^2+2*a 1^2+10*a 2^2+5*a 3^2+a 0*a 2+a 0*a 3+2*a 1*a 2+a 1*a 3+a 2*a 3
private lemma norm_combine (a : V) : N (comb 0 a)=(polyO a:ℚ) := by
  simp [comb,base,N,polyO,Fin.sum_univ_four,zsmul_eq_mul]; ring
private lemma denominator (L : Submodule ℤ Q) (hL : L.FG) :
    ∃ d : ℕ, d≠0 ∧ ∀ x ∈ L, (d:ℤ) • x ∈ lattice 0 := by
  induction L,hL using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d,hd,hx⟩ := exists_natCast_smul_mem_of_mem_span (Λ:=lattice 0) (y:=x) (by
      rw [show Submodule.span ℚ (lattice 0 : Set Q)=⊤ from (isOrder 0).spanTop]; trivial)
    refine ⟨d,hd,?_⟩; intro y hy; obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]; exact (lattice 0).smul_mem _ hx
  | sup A B _ _ ha hb =>
    obtain ⟨a,ha,m⟩ := ha; obtain ⟨b,hb,n⟩ := hb
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩; intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add,Nat.cast_mul]; apply Submodule.add_mem
    · rw [mul_comm,mul_smul]; exact Submodule.smul_mem _ _ (m _ hy)
    · rw [mul_smul]; exact Submodule.smul_mem _ _ (n _ hz)
private lemma nint {M : Submodule ℤ Q} (hm : IsOrder M) {x : Q} (hx : x ∈ M) : ∃ n : ℤ, N x=n := by
  obtain ⟨d,hd,den⟩ := denominator M hm.fg
  have powM (k : ℕ) : x^k ∈ M := by
    induction k with
    | zero => simpa using hm.one_mem
    | succ k hk => simpa [pow_succ] using hm.mul_mem hk hx
  have np (k : ℕ) : N (x^k)=N x^k := by
    induction k with
    | zero => norm_num [N]
    | succ k ih => rw [pow_succ,pow_succ,nmul,ih]
  have bound (k : ℕ) : (N x).den^k≤d^2 := by
    obtain ⟨v,hv⟩ := repr' (den _ (powM k)); have eq := (congrArg N hv).trans (norm_combine v)
    have h : (d:ℚ)^2*(N x)^k=polyO v := by rw [←np,←eq]; simp [N,zsmul_eq_mul]; ring
    have ne : (d:ℚ)≠0 := by exact_mod_cast hd
    have e : (N x)^k=Rat.divInt (polyO v) (d^2) := by
      rw [Rat.divInt_eq_div]; push_cast
      apply (eq_div_iff (pow_ne_zero _ ne)).mpr; linarith only [h]
    have he := Rat.den_dvd (polyO v) ((d:ℤ)^2); rw [←e,Rat.den_pow] at he
    exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hd) _) (by exact_mod_cast he)
  refine ⟨(N x).num,(Rat.den_eq_one_iff _).mp ?_ |>.symm⟩
  have hn := (N x).den_pos
  by_contra h; have gt : 1<(N x).den := by omega
  exact (bound (d^2)).not_gt (Nat.lt_pow_self gt)
private def pair (x y : Q) := N (x+y)-N x-N y
private def dual (w : V) : V := ![20*w 0+w 1-w 2-2*w 3,w 0+10*w 1-w 2-w 3,
  -w 0-w 1+2*w 2,-2*w 0-w 1+4*w 3]
private lemma maxO : IsMaximalOrder (lattice 0) := by
  refine ⟨isOrder 0,fun M hm le => le_antisymm ?_ le⟩
  intro x hx; obtain ⟨n,hn⟩ := nint hm hx
  have integral (i : Fin 4) : ∃ a : ℤ, pair x (base 0 i)=a := by
    have h := le (base_mem 0 i); obtain ⟨b,hb⟩ := nint hm (M.add_mem hx h)
    obtain ⟨c,hc⟩ := nint hm h; exact ⟨b-n-c,by simp [pair,hn,hb,hc]⟩
  choose w hw using integral
  have co (i : Fin 4) : (dual w i:ℚ)=37*coords 0 x i := by
    fin_cases i <;> simp [dual,coords,←hw,base,pair,N] <;> ring
  have identity : (dual w 2)^2*2+(dual w 3)^2=37*(8*n-2*(w 0)^2-(w 1)^2) := by
    exact_mod_cast (show (dual w 2:ℚ)^2*2+(dual w 3:ℚ)^2=37*(8*(n:ℚ)-2*(w 0:ℚ)^2-(w 1:ℚ)^2) by
      rw [co,co,←hn,←hw,←hw]; simp [coords,base,pair,N]; ring)
  have hz : (dual w 2:ZMod 37)^2*2+(dual w 3:ZMod 37)^2=0 := by
    simpa [show (37:ZMod 37)=0 by decide] using
      congrArg (Int.castRingHom (ZMod 37)) identity
  have aa := (by decide +kernel : ∀ a b : ZMod 37, a^2*2+b^2=0 → a=0 ∧ b=0) _ _ hz
  have dv2 : (37:ℤ)∣dual w 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp aa.1
  have dv3 : (37:ℤ)∣dual w 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp aa.2
  have all (i : Fin 4) : (37:ℤ)∣dual w i := by fin_cases i <;> dsimp [dual] at dv2 dv3 ⊢ <;> omega
  choose v hv using all; apply mem_of_coords 0 x v; intro i
  have H : (dual w i:ℚ)=37*(v i:ℚ) := by exact_mod_cast hv i
  linarith only [co i,H]


private abbrev O := lattice 0
private abbrev U := lattice 1
private abbrev I := lattice 2
private abbrev J := lattice 3
private lemma mono {A B C D : Submodule ℤ Q} (h : A ≤ C) (k : B ≤ D) : A * B ≤ C * D :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (h hx) (k hy)
private lemma prod_fg {A B : Submodule ℤ Q} (h : A.FG) (k : B.FG) : (A*B).FG := by
  obtain ⟨s,hs,rfl⟩ := Submodule.fg_def.mp h; obtain ⟨t,ht,rfl⟩ := Submodule.fg_def.mp k
  exact Submodule.fg_def.mpr ⟨s*t,hs.mul ht,by rw [Submodule.span_mul_span]⟩
private lemma lm {A B : Submodule ℤ Q} (h : (1 : Q) ∈ A) : B ≤ A * B :=
  fun b hb => by simpa using Submodule.mul_mem_mul h hb
private lemma rm {A B : Submodule ℤ Q} (h : (1 : Q) ∈ B) : A ≤ A * B :=
  fun a ha => by simpa using Submodule.mul_mem_mul ha h
private lemma maxU : IsMaximalOrder U := by
  have iu : I*J=U := prods 0; have ji : J*I=O := prods 1; have io : I*O=I := prods 2
  have ui : U*I=I := prods 3; have ou := (isOrder 1).one_mem; change (1:Q) ∈ U at ou
  refine ⟨isOrder 1,fun M hm inc => le_antisymm ?_ inc⟩
  let K := J*(M*I)
  have om : O≤K := by rw [←ji,←ui]; exact mono le_rfl (mono inc le_rfl)
  have hMM : M*M=M :=
    le_antisymm (Submodule.mul_le.mpr (fun _ hx _ hy => hm.mul_mem hx hy)) (lm hm.one_mem)
  have hk : IsOrder K := by
    refine ⟨om maxO.1.one_mem,fun {x y} hx hy => ?_,?_,?_⟩
    · have kk : K*K≤K := by
        change J*(M*I)*(J*(M*I))≤J*(M*I)
        rw [mul_assoc J,←mul_assoc (M*I) J,mul_assoc M I J,iu]
        apply mono (le_refl J)
        calc M*U*(M*I) ≤ M*M*(M*I) := mono (mono (le_refl M) inc) (le_refl (M*I))
             _ = M*I := by rw [hMM,←mul_assoc,hMM]
      exact kk (Submodule.mul_mem_mul hx hy)
    · apply top_unique; rw [←maxO.1.spanTop]; exact Submodule.span_mono om
    · apply prod_fg (Submodule.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩)
      exact prod_fg hm.fg (Submodule.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩)
  have ke := maxO.2 K hk om
  have eq : U*(M*U)=U := calc
    U*(M*U) = I*K*J := by dsimp [K]; rw [←iu]; simp only [mul_assoc]
    _ = U := by rw [ke,io,iu]
  rw [←eq]; exact le_trans (rm ou) (lm ou)

private lemma sides (x : Q) :
    ((∀ y ∈ I, x*y ∈ I) ↔ x ∈ U) ∧ ((∀ y ∈ I, y*x ∈ I) ↔ x ∈ O) := by
  have iu : I*J=U := prods 0; have ji : J*I=O := prods 1
  have io : I*O=I := prods 2; have ui : U*I=I := prods 3
  let S := Submodule.span ℤ {x}; have hx : x∈S := Submodule.subset_span (Set.mem_singleton x)
  constructor
  · refine ⟨fun h => ?_, fun hy _ hz => ui ▸ Submodule.mul_mem_mul hy hz⟩
    have le : S*I≤I := by
      apply Submodule.mul_le.mpr; intro a ha b hb
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [smul_mul_assoc]; exact I.smul_mem _ (h _ hb)
    have su : S*U≤U := by rw [←iu,←mul_assoc]; exact mono le le_rfl
    exact su (rm (A:=S) (B:=U) (isOrder 1).one_mem hx)
  · refine ⟨fun h => ?_, fun hy _ hz => io ▸ Submodule.mul_mem_mul hz hy⟩
    have le : I*S≤I := by
      apply Submodule.mul_le.mpr; intro b hb a ha
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [mul_smul_comm]; exact I.smul_mem _ (h _ hb)
    have os : O*S≤O := by rw [←ji,mul_assoc]; exact mono le_rfl le
    exact os (lm (A:=O) (B:=S) maxO.1.one_mem hx)

private lemma bounds (x : Q) (h : N x ≤ 2) :
    -2<x.re ∧ x.re<2 ∧ -1≤x.imI ∧ x.imI≤1 ∧ -2<6*x.imJ ∧ 6*x.imJ<2 ∧ -1<4*x.imK ∧ 4*x.imK<1 := by
  unfold N at h; have a := sq_nonneg x.re; have b := sq_nonneg x.imI
  have c := sq_nonneg x.imJ; have d := sq_nonneg x.imK
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> by_contra! hn <;> nlinarith
private lemma short (k : Fin 2) (x : Q) (hx : x ∈ lattice k.castSucc.castSucc) (h : N x ≤ 2) :
    x=0 ∨ x=1 ∨ x= -1 ∨ k=0 ∧ (x=⟨0,1,0,0⟩ ∨ x=⟨0,-1,0,0⟩) := by
  obtain ⟨v,rfl⟩ := repr' hx
  let r := (v 0:ℚ)+(v 2:ℚ)*2⁻¹+(v 3:ℚ)*2⁻¹
  let s := if k=0 then (v 1:ℚ)+(v 2:ℚ)*2⁻¹+(v 3:ℚ)*4⁻¹
    else (v 1:ℚ)*3+(v 2:ℚ)*(-7/6)+(v 3:ℚ)*(-3/4)
  let t := if k=0 then (v 2:ℚ)*2⁻¹ else (v 2:ℚ)*6⁻¹
  let z := (v 3:ℚ)*4⁻¹
  have B : -2<r ∧ r<2 ∧ -1≤s ∧ s≤1 ∧ -2<6*t ∧ 6*t<2 ∧ -1<4*z ∧ 4*z<1 := by
    fin_cases k <;> simpa [r,s,t,z,comb,Fin.sum_univ_four,base,zsmul_eq_mul] using bounds _ h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := B
  fin_cases k <;> dsimp only [r,s,t,z] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  all_goals dsimp at h₃ h₄ h₅ h₆
  all_goals
    have d : v 3=0 := by
      have lo : (-1:ℤ)<v 3 := by exact_mod_cast (show (-1:ℚ)<v 3 by linarith only [h₇])
      have hi : v 3<(1:ℤ) := by exact_mod_cast (show (v 3:ℚ)<1 by linarith only [h₈])
      omega
  all_goals simp only [d,Int.cast_zero,zero_mul,add_zero] at h₁ h₂ h₃ h₄
  · have cc : v 2=0 := by
      have lo : (-1:ℤ)<v 2 := by exact_mod_cast (show (-1:ℚ)<v 2 by linarith only [h₅])
      have hi : v 2<(1:ℤ) := by exact_mod_cast (show (v 2:ℚ)<1 by linarith only [h₆])
      omega
    simp only [cc,Int.cast_zero,zero_mul,add_zero] at h₁ h₂ h₃ h₄
    have aa : -1≤v 0 ∧ v 0≤1 := by norm_cast at h₁ h₂; omega
    have bb : -1≤v 1 ∧ v 1≤1 := by exact_mod_cast And.intro h₃ h₄
    obtain ⟨a,ha⟩ : ∃ a : Fin 3, v 0=(a.val:ℤ)-1 :=
      ⟨⟨(v 0+1).toNat,by omega⟩,by change v 0=((v 0+1).toNat:ℤ)-1; omega⟩
    obtain ⟨b,hb⟩ : ∃ b : Fin 3, v 1=(b.val:ℤ)-1 :=
      ⟨⟨(v 1+1).toNat,by omega⟩,by change v 1=((v 1+1).toNat:ℤ)-1; omega⟩
    fin_cases a <;> fin_cases b <;>
      norm_num [comb,N,base,Fin.sum_univ_four,ha,hb,cc,d,
        zsmul_eq_mul,QuaternionAlgebra.ext_iff] at h <;>
      norm_num [comb,base,Fin.sum_univ_four,ha,hb,cc,d,
        zsmul_eq_mul,QuaternionAlgebra.ext_iff]
  · have lo : (-2:ℤ)<v 2 := by exact_mod_cast (show (-2:ℚ)<v 2 by linarith only [h₅])
    have hi : v 2<(2:ℤ) := by exact_mod_cast (show (v 2:ℚ)<2 by linarith only [h₆])
    have vl : (-1:ℚ)≤v 2 := by exact_mod_cast (show -1≤v 2 by omega)
    have vu : (v 2:ℚ)≤1 := by exact_mod_cast (show v 2≤1 by omega)
    have bh₁ : (-1:ℤ)<v 1 := by
      exact_mod_cast (show (-1:ℚ)<v 1 by linarith only [h₃,vl])
    have bh₂ : v 1<(1:ℤ) := by
      exact_mod_cast (show (v 1:ℚ)<1 by linarith only [h₄,vu])
    have b : v 1=0 := by omega
    simp only [b,Int.cast_zero,zero_mul,zero_add] at h₃ h₄
    have cl : (-1:ℤ)<v 2 := by exact_mod_cast (show (-1:ℚ)<v 2 by linarith only [h₄])
    have cu : v 2<(1:ℤ) := by exact_mod_cast (show (v 2:ℚ)<1 by linarith only [h₃])
    have c : v 2=0 := by omega
    simp [c] at h₁ h₂; norm_cast at h₁ h₂
    have aa : -1≤v 0 ∧ v 0≤1 := by omega
    obtain ⟨a,ha⟩ : ∃ a : Fin 3, v 0=(a.val:ℤ)-1 :=
      ⟨⟨(v 0+1).toNat,by omega⟩,by change v 0=((v 0+1).toNat:ℤ)-1; omega⟩
    fin_cases a <;> norm_num [comb,base,Fin.sum_univ_four,ha,b,c,d,
      zsmul_eq_mul,QuaternionAlgebra.ext_iff]


private lemma norm_conj (u : Qˣ) (x : Q) : N ((u:Q)*x*↑u⁻¹)=N x := by
  have h : N (u:Q)*N (↑u⁻¹:Q)=1 := by rw [←nmul,u.mul_inv]; norm_num [N]
  rw [nmul,nmul,mul_right_comm,h,one_mul]
private lemma noTwo {x : Q} (hx : x ∈ U) (h : N x = 2) : False := by
  rcases short 1 x hx h.le with rfl|rfl|rfl|⟨bad,_⟩ <;>
    first | exact (by decide : (1:Fin 2)≠0) bad | norm_num [N] at h
private lemma twoO (x : Q) : (x ∈ O ∧ N x=2) ↔ x=⟨0,1,0,0⟩ ∨ x=⟨0,-1,0,0⟩ := by
  constructor
  · rintro ⟨hx,h⟩; rcases short 0 x hx h.le with rfl|rfl|rfl|⟨_,h'⟩ <;>
      first | exact h' | norm_num [N] at h
  · rintro (rfl|rfl)
    · exact ⟨base_mem 0 1,by norm_num [N]⟩
    · exact ⟨show -(base 0 1) ∈ O from O.neg_mem (base_mem 0 1),by norm_num [N]⟩
private lemma units (k : Fin 2) (x : Q) :
    IsUnitOf (lattice k.castSucc.castSucc) x ↔ x=1 ∨ x= -1 := by
  let L := lattice k.castSucc.castSucc; have o := isOrder k
  constructor
  · rintro ⟨hx,v,hv,eq,_⟩; obtain ⟨n,hn⟩ := nint o hx; obtain ⟨m,hm⟩ := nint o hv
    have h : n*m=1 := by exact_mod_cast (show (n:ℚ)*m=1 by rw [←hn,←hm,←nmul,eq]; norm_num [N])
    have pos : 0≤N x := by dsimp [N]; positivity
    have h₁ : n=1 ∨ n= -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨m,h.symm⟩)
    have one : N x=1 := by
      rcases h₁ with h|h
      · rw [hn,h]; norm_num
      · rw [hn,h] at pos; norm_num at pos
    rcases short k x hx (by linarith) with rfl|rfl|rfl|⟨_,h⟩ <;> try simp
    · norm_num [N] at one
    · rcases h with rfl|rfl <;> norm_num [N] at one
  · rintro (rfl|rfl)
    · exact ⟨o.one_mem,1,o.one_mem,mul_one _,mul_one _⟩
    · exact ⟨L.neg_mem o.one_mem,-1,L.neg_mem o.one_mem,by simp,by simp⟩
private lemma nonprincipal : ¬ ∃ u : Qˣ, ∀ x, x ∈ I ↔ ∃ z ∈ O, x=(u:Q)*z := by
  rintro ⟨u,hu⟩; let i : Q := ⟨0,1,0,0⟩
  apply noTwo (x:=(u:Q)*i*↑u⁻¹) ((sides _).1.mp ?_) (by rw [norm_conj]; norm_num [i,N])
  intro y hy; obtain ⟨z,hz,rfl⟩ := (hu y).mp hy
  exact (hu _).mpr ⟨i*z,maxO.1.mul_mem (base_mem 0 1) hz,by simp [mul_assoc]⟩
private lemma thirds (x : Q) : x ∈ J ↔ (3:ℤ) • star x ∈ I := by
  have a (k : Fin 4) : (3:ℤ) • star (base 3 k)=base 2 k := by fin_cases k <;> ext <;> decide +kernel
  have b (k : Fin 4) : (1/3:ℚ) • star (base 2 k)=base 3 k := by
    fin_cases k <;> ext <;> decide +kernel
  constructor
  · intro hx; obtain ⟨v,rfl⟩ := repr' hx
    simp only [comb,star_sum,star_zsmul,Finset.smul_sum,smul_comm (3:ℤ),a]; exact combine 2 v
  · intro hx; obtain ⟨v,h⟩ := repr' hx
    have hh : x=(1/3:ℚ) • star (comb 2 v) := by
      rw [←h,star_zsmul,star_star,←Int.cast_smul_eq_zsmul ℚ,smul_smul]; norm_num
    rw [hh]; unfold comb
    simp only [star_sum,star_zsmul,Finset.smul_sum,smul_comm (1/3:ℚ),b]; exact combine 3 v
private lemma normI (x : Q) (h : x ∈ I) : ∃ n : ℤ, N x=3*n := by
  obtain ⟨v,rfl⟩ := repr' h
  use 3*v 0*v 0+6*v 1*v 1+3*v 2*v 0-2*v 2*v 1+4*v 2*v 2+1*v 3*v 0+3*v 3*v 1+2*v 3*v 3
  simp [comb,base,Fin.sum_univ_four,N,zsmul_eq_mul]; ring

end ThirtySevenOrders

open ThirtySevenOrders in
/-- **An ideal connecting two quaternion order types at discriminant thirty-seven.**
In the rational algebra where i and j anticommute and square to −2 and −37, two maximal
orders are joined by a norm-three ideal. Write $k=ij$. The right order $O$ has $\mathbb Z$-basis
$1,\ i,\ (1+i+j)/2,\ (2+i+k)/4$; the left order $O'$ has basis $1,\ 3i,\ (3-7i+j)/6,\ (2-3i+k)/4$;
the ideal $I$ has basis $3,\ 3i,\ (3-i+j)/2,\ (2+3i-k)/4$; and $I^{-1}$ has basis
$1,\ -i,\ (3+i-j)/6,\ (2-3i+k)/12$. The inverse is the quaternion conjugate of the ideal divided by
three. Both orders have only the scalar units ±1. The right order has two elements of norm two,
namely ±i; the left order has none. The orders are therefore not conjugate, and the connecting right
ideal is not principal. This distinguishes two order types without claiming to enumerate the entire
type set.

Source: John Voight, *Quaternion Algebras*, [§19.2, pp. 304–305](https://jvoight.github.io/quat-book.pdf#page=324).
The norm-two distinction follows from the two norm lattices. -/
public theorem an_ideal_connecting_two_quaternion_order_types_at_discriminant_thirty_seven :
    let A := lattice 0; let B := lattice 1; let X := lattice 2; let Y := lattice 3
    let n := fun q : ℍ[ℚ,(-2:ℚ),(-37:ℚ)] => (q.re^2+2*q.imI^2+37*q.imJ^2+74*q.imK^2 : ℚ)
    IsMaximalOrder A ∧ IsMaximalOrder B ∧ X*Y=B ∧ Y*X=A ∧
    (∀ x, x ∈ Y ↔ (3:ℤ) • star x ∈ X) ∧
    (∀ x, ((∀ y ∈ X, x*y ∈ X) ↔ x ∈ B) ∧ ((∀ y ∈ X, y*x ∈ X) ↔ x ∈ A)) ∧
    (∀ x ∈ X, ∃ m : ℤ, n x=3*(m:ℚ)) ∧ (∃ x ∈ X, n x=9) ∧ (∃ x ∈ X, n x=12) ∧
    (∀ k : Fin 2, ∀ x, IsUnitOf (lattice k.castSucc.castSucc) x ↔ x=1 ∨ x= -1) ∧
    (∀ x, (x ∈ A ∧ n x=2) ↔ x=⟨0,1,0,0⟩ ∨ x=⟨0,-1,0,0⟩) ∧
    (∀ x ∈ B, n x≠2) ∧
    (¬ ∃ u : ℍ[ℚ,(-2:ℚ),(-37:ℚ)]ˣ, ∀ x, x ∈ A ↔ ↑u*x*↑u⁻¹ ∈ B) ∧
    ¬ ∃ u : ℍ[ℚ,(-2:ℚ),(-37:ℚ)]ˣ, ∀ x, x ∈ X ↔ ∃ z ∈ A, x=↑u*z := by
  refine ⟨maxO,maxU,prods 0,prods 1,thirds,sides,normI,⟨_,base_mem 2 0,by norm_num [N,base]⟩,
    ⟨_,base_mem 2 2,by norm_num [N,base]⟩,units,twoO,fun _ hx h => noTwo hx h,?_,nonprincipal⟩
  rintro ⟨u,h⟩; exact noTwo ((h _).mp (base_mem 0 1)) (by rw [norm_conj]; norm_num [N,base])

end MetaMathlibExt
