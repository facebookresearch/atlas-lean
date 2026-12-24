/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! # A marked composition in the order of radicand minus fourteen -/

namespace MetaMathlibExt
open Ideal
private abbrev R := Zsqrtd (-14)
private abbrev a (x y : ℤ) : R := ⟨5*x+2*y,x+y⟩
private abbrev b (u v : ℤ) : R := ⟨4*u+2*v,u-v⟩
private abbrev c (r s : ℤ) : R := ⟨6*r,3*s⟩
private def A : Ideal R := span {⟨5,1⟩,⟨2,1⟩}
private def B : Ideal R := span {⟨4,1⟩,⟨2,-1⟩}
private def C : Ideal R := span {⟨6,0⟩,⟨0,3⟩}
private lemma ma (z : R) : z∈A ↔ ∃ x y : ℤ, a x y=z := by
  rw [A,mem_span_pair]; constructor
  · rintro ⟨⟨i,j⟩,⟨k,l⟩,rfl⟩; exact ⟨i-8*j-6*l,k+13*j+8*l,by apply Zsqrtd.ext <;> dsimp <;> ring⟩
  · rintro ⟨x,y,rfl⟩; exact ⟨x,y,by apply Zsqrtd.ext <;> simp; ring⟩
private lemma mb (z : R) : z∈B ↔ ∃ u v : ℤ, b u v=z := by
  rw [B,mem_span_pair]; constructor
  · rintro ⟨⟨i,j⟩,⟨k,l⟩,rfl⟩; exact ⟨i-j+3*l,k-5*j+l,by apply Zsqrtd.ext <;> dsimp <;> ring⟩
  · rintro ⟨u,v,rfl⟩; exact ⟨u,v,by apply Zsqrtd.ext <;> simp <;> ring⟩
private lemma mc (z : R) : z∈C ↔ ∃ r s : ℤ, c r s=z := by
  rw [C,mem_span_pair]; constructor
  · rintro ⟨⟨i,j⟩,⟨k,l⟩,rfl⟩; exact ⟨i-7*l,2*j+k,by apply Zsqrtd.ext <;> dsimp <;> ring⟩
  · rintro ⟨r,s,rfl⟩; exact ⟨r,s,by apply Zsqrtd.ext <;> simp <;> ring⟩
private lemma basisProducts (r s : ℤ) : ∃ i j k l : ℤ,
    c r s=(i:R)*((⟨5,1⟩:R)*⟨4,1⟩)+j*((⟨5,1⟩:R)*⟨2,-1⟩)+
      k*((⟨2,1⟩:R)*⟨4,1⟩)+l*((⟨2,1⟩:R)*⟨2,-1⟩) := by
  refine ⟨0,2*r+s,r+s,-2*r-s,?_⟩
  apply Zsqrtd.ext <;> simp <;> ring
private lemma product : A*B=C := by
  refine le_antisymm (Ideal.mul_le.mpr ?_) ?_
  · intro x X y Y; obtain ⟨i,j,rfl⟩ := (ma _).mp X; obtain ⟨k,l,rfl⟩ := (mb _).mp Y
    apply (mc _).mpr; exact ⟨i*k+4*i*l-j*k+3*j*l,3*i*k-i*l+2*j*k,by
      apply Zsqrtd.ext <;> dsimp <;> ring⟩
  · intro z Z; obtain ⟨r,s,rfl⟩ := (mc _).mp Z; obtain ⟨i,j,k,l,E⟩ := basisProducts r s; rw [E]
    have m (x y : R) (X : x∈A) (Y : y∈B) (n : ℤ) : (n:R)*(x*y)∈A*B :=
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul X Y)
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
    all_goals apply m <;> exact subset_span (by simp)
private def residue (n : ℕ) (k : ℤ) : R →+ ZMod n where
  toFun z := ((z.re-k*z.im:ℤ):ZMod n)
  map_zero' := by simp
  map_add' x y := by simp; ring
private lemma index {T : Type*} [AddGroup T] (f : R →+ T) (I : Ideal R)
    (ker : I.toAddSubgroup = f.ker) (sur : Function.Surjective f) :
    I.toAddSubgroup.index=Nat.card T := by
  rw [ker,AddSubgroup.index_eq_card]; exact Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv
private lemma sur (n : ℕ) (k : ℤ) : Function.Surjective (residue n k) := by
  intro z; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective z; exact ⟨⟨i,0⟩,by simp [residue]⟩
private lemma indices : A.toAddSubgroup.index=3 ∧ B.toAddSubgroup.index=6 ∧
    C.toAddSubgroup.index=18 := by
  have kerA : A.toAddSubgroup=(residue 3 2).ker := by
    ext ⟨x,y⟩; change _∈A ↔ ((x-2*y:ℤ):ZMod 3)=0; rw [ma,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨i,j,H⟩; have X := congrArg Zsqrtd.re H; have Y := congrArg Zsqrtd.im H
      exact ⟨i,by dsimp at X Y; omega⟩
    · rintro ⟨i,H⟩; exact ⟨i,y-i,by apply Zsqrtd.ext <;> dsimp <;> omega⟩
  have kerB : B.toAddSubgroup=(residue 6 4).ker := by
    ext ⟨x,y⟩; change _∈B ↔ ((x-4*y:ℤ):ZMod 6)=0; rw [mb,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨i,j,H⟩; have X := congrArg Zsqrtd.re H; have Y := congrArg Zsqrtd.im H
      exact ⟨j,by dsimp at X Y; omega⟩
    · rintro ⟨j,H⟩; exact ⟨y+j,j,by apply Zsqrtd.ext <;> dsimp <;> omega⟩
  let f : R →+ ZMod 6 × ZMod 3 :=
    { toFun := fun z ↦ ((z.re:ZMod 6),(z.im:ZMod 3))
      map_zero' := by simp
      map_add' := by intro x y; simp }
  have kerC : C.toAddSubgroup=f.ker := by
    ext ⟨x,y⟩; change _∈C ↔ ((x:ZMod 6),(y:ZMod 3))=0
    rw [mc,Prod.ext_iff]; change _ ↔ (x:ZMod 6)=0 ∧ (y:ZMod 3)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨i,j,H⟩; exact ⟨⟨i,(congrArg Zsqrtd.re H).symm⟩,⟨j,(congrArg Zsqrtd.im H).symm⟩⟩
    · rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩; exact ⟨i,j,rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨x,y⟩; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective y; exact ⟨⟨i,j⟩,rfl⟩
  rw [index _ _ kerA (sur 3 2),index _ _ kerB (sur 6 4),index _ _ kerC onto,Nat.card_prod]
  simp

/-- **Two ideal norm forms in $\mathbb Z[\sqrt{-14}]$ compose into twice a square plus seven
times a square.** Let $s^2=-14$, $A=(5+s,2+s)$, $B=(4+s,2-s)$ and $C=(6,3s)$ in $\mathbb Z[s]$.
Then $AB=C$, and as additive subgroups $A$, $B$ and $C$ have index $3$, $6$ and $18$. The elements
of $A$ are exactly the $x(5+s)+y(2+s)$, those of $B$ the $u(4+s)+v(2-s)$, and those of $C$ the
$6m+3ns$, for integers $x,y,u,v,m,n$. For all integers $x,y,u,v$, the norms of $x(5+s)+y(2+s)$
and $u(4+s)+v(2-s)$ are $3F$ and $6G$ with $F=13x^2+16xy+6y^2$ and $G=5u^2-2uv+3v^2$; their
product is $6m+3ns$ with $m=xu+4xv-yu+3yv$ and $n=3xu-xv+2yu$, its norm is $18(2m^2+7n^2)$, and
$FG=2m^2+7n^2$. Every element of $C$ is an integer combination of the four products of a
generator of $A$ with a generator of $B$.

Source: K. Conrad, [*Factoring in quadratic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/quadraticgrad.pdf),
Example 4.15, p. 9, which poses $AB=(6,3s)$ as an exercise, and §9, p. 24, which proves it from
the prime ideal factorizations of Table 5. Example 6.9, p. 17, computes the ideal norm $6$ of $B$.
The coordinate descriptions, subgroup indices, normalized forms, bilinear law and spanning
certificate are derived here. -/
public theorem a_bilinear_composition_of_norm_forms_in_the_minus_fourteen_order :
    let R := Zsqrtd (-14); let A : Ideal R := span {⟨5,1⟩,⟨2,1⟩}
    let B : Ideal R := span {⟨4,1⟩,⟨2,-1⟩}; let C : Ideal R := span {⟨6,0⟩,⟨0,3⟩}
    let a (x y : ℤ) : R := ⟨5*x+2*y,x+y⟩; let b (u v : ℤ) : R := ⟨4*u+2*v,u-v⟩
    let c (r s : ℤ) : R := ⟨6*r,3*s⟩
    A*B=C ∧ (∀ z, z∈A ↔ ∃ x y, a x y=z) ∧ (∀ z, z∈B ↔ ∃ u v, b u v=z) ∧
    (∀ z, z∈C ↔ ∃ r s, c r s=z) ∧ A.toAddSubgroup.index=3 ∧ B.toAddSubgroup.index=6 ∧
    C.toAddSubgroup.index=18 ∧ (∀ r s : ℤ, ∃ i j k l : ℤ,
      c r s=(i:R)*(a 1 0*b 1 0)+j*(a 1 0*b 0 1)+k*(a 0 1*b 1 0)+l*(a 0 1*b 0 1)) ∧
    ∀ x y u v : ℤ, let r := x*u+4*x*v-y*u+3*y*v; let s := 3*x*u-x*v+2*y*u
      let F := 13*x^2+16*x*y+6*y^2; let G := 5*u^2-2*u*v+3*v^2
      (a x y).norm=3*F ∧ (b u v).norm=6*G ∧ (c r s).norm=18*(2*r^2+7*s^2) ∧
      a x y*b u v=c r s ∧ F*G=2*r^2+7*s^2 := by
  refine ⟨product,ma,mb,mc,indices.1,indices.2.1,indices.2.2,basisProducts,?_⟩
  intro x y u v; refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp [Zsqrtd.norm_def]; ring
  · dsimp [Zsqrtd.norm_def]; ring
  · dsimp [Zsqrtd.norm_def]; ring
  · apply Zsqrtd.ext <;> dsimp <;> ring
  · ring

end MetaMathlibExt
