/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Integral unimodular extensions of a marked planar lattice -/

namespace MetaMathlibExt
private abbrev V := ℝ × ℝ
private abbrev dot (x y : V) := x.1*y.1+x.2*y.2
private abbrev lat (e f : V) := (Submodule.span ℤ ({e,f} : Set V)).toAddSubgroup
private def dual (M : AddSubgroup V) : Set V := {z | ∀ w∈M, ∃ n : ℤ, dot z w=n}
private def L := lat (2,1) (1,3)
private noncomputable def D := lat (3/5,-1/5) (-1/5,2/5)
private def S := lat (1,0) (0,1)
private noncomputable def T := lat (4/5,-3/5) (3/5,4/5)
private noncomputable abbrev d (i j : ℤ) : V := ((2*i-j)/5,(i+2*j)/5)
private lemma basis (e f z : V) : z∈lat e f ↔ ∃ i j : ℤ,
    z=((i:ℝ)*e.1+j*f.1,(i:ℝ)*e.2+j*f.2) := by
  change z∈Submodule.span ℤ {e,f} ↔ _; rw [Submodule.mem_span_pair]
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,zsmul_eq_mul]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr eq_comm eq_comm
private lemma dualBasis (e f z : V) : z∈dual (lat e f) ↔
    (∃ n : ℤ, dot z e=n) ∧ ∃ n : ℤ, dot z f=n := by
  constructor
  · intro h; exact ⟨h _ (Submodule.subset_span (by simp)),h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨⟨u,U⟩,⟨v,W⟩⟩ w H; obtain ⟨i,j,rfl⟩ := (basis _ _ _).mp H
    refine ⟨i*u+j*v,?_⟩; dsimp [dot] at U W ⊢; push_cast; linear_combination (i:ℝ)*U+j*W
private lemma dm (z : V) : z∈D ↔ ∃ i j : ℤ, z=d i j := by
  rw [D,basis]; constructor
  · rintro ⟨i,j,rfl⟩; exact ⟨i,j-i,by ext <;> dsimp <;> push_cast <;> ring⟩
  · rintro ⟨i,j,rfl⟩; exact ⟨i,j+i,by ext <;> dsimp <;> push_cast <;> ring⟩
private lemma lm (z : V) : z∈L ↔ ∃ i j : ℤ, z=d (5*i) (5*j) := by
  rw [L,basis]; constructor
  · rintro ⟨i,j,rfl⟩; exact ⟨i+j,j,by ext <;> dsimp <;> push_cast <;> ring⟩
  · rintro ⟨i,j,rfl⟩; exact ⟨i-j,j,by ext <;> dsimp <;> push_cast <;> ring⟩
private lemma dualL : dual L=(D:Set V) := by
  ext z; rw [L,dualBasis,SetLike.mem_coe,dm]; constructor
  · rintro ⟨⟨i,I⟩,⟨j,J⟩⟩; refine ⟨i,j-i,?_⟩; dsimp [dot] at I J
    apply Prod.ext <;> dsimp <;> push_cast <;> linarith
  · rintro ⟨i,j,rfl⟩; exact ⟨⟨i,by dsimp [dot]; ring⟩,⟨i+j,by dsimp [dot]; push_cast; ring⟩⟩
private lemma pairing (i j x y : ℤ) : dot (d i j) (d x y)=(i*x+j*y:ℤ)/5 := by
  dsimp [dot]; push_cast; ring
private lemma co (i j : ℤ) : (2*(d i j).1+(d i j).2=(i:ℝ)) ∧
    (-(d i j).1+2*(d i j).2=(j:ℝ)) := by dsimp; constructor <;> ring
private lemma discGroup : Nonempty (D ⧸ L.addSubgroupOf D ≃+ ZMod 5 × ZMod 5) := by
  let coord (z : D) : ℤ × ℤ := (⌊2*z.val.1+z.val.2⌋,⌊-z.val.1+2*z.val.2⌋)
  have eq (z : D) (i j : ℤ) (H : z.val=d i j) : coord z=(i,j) := by
    dsimp only [coord]; rw [H,(co ..).1,(co ..).2,Int.floor_intCast,Int.floor_intCast]
  have rep (z : D) : z.val=d (coord z).1 (coord z).2 := by
    obtain ⟨i,j,H⟩ := (dm _).mp z.property; rw [eq _ _ _ H]; exact H
  have add (z w : D) : coord (z+w)=coord z+coord w := by
    apply eq; change z.val+w.val=d _ _; rw [rep z,rep w]; ext <;> dsimp <;> push_cast <;> ring
  let f : D →+ ZMod 5 × ZMod 5 :=
    { toFun z := ((coord z).1,(coord z).2)
      map_zero' := by rw [eq 0 0 0 (by ext <;> norm_num [d])]; rfl
      map_add' := by intro z w; rw [add]; simp }
  have ker : L.addSubgroupOf D=f.ker := by
    ext z; change z.val∈L ↔ (((coord z).1:ZMod 5),((coord z).2:ZMod 5))=0
    rw [lm,Prod.ext_iff]; change _ ↔ ((coord z).1:ZMod 5)=0 ∧ ((coord z).2:ZMod 5)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨i,j,H⟩; rw [eq _ _ _ H]; exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    · rintro ⟨⟨i,I⟩,⟨j,J⟩⟩; change (coord z).1=5*i at I; change (coord z).2=5*j at J
      exact ⟨i,j,by rw [← I,← J]; exact rep z⟩
  have onto : Function.Surjective f := by
    rintro ⟨x,y⟩; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective y
    let z : D := ⟨d i j,(dm _).mpr ⟨i,j,rfl⟩⟩; refine ⟨z,?_⟩
    change (((coord z).1:ZMod 5),((coord z).2:ZMod 5))=(_,_); rw [eq z i j rfl]
  rw [ker]; exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f onto⟩
private lemma std (i j : ℤ) : d i j∈S ↔ (j:ZMod 5)=2*i := by
  rw [S,basis,← sub_eq_zero]; rw [← Int.cast_ofNat (R:=ZMod 5) (n:=2),← Int.cast_mul,← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · rintro ⟨x,_,E⟩; refine ⟨-x,?_⟩; have e := congrArg Prod.fst E
    dsimp at e; exact_mod_cast (show (j:ℝ)-2*i=5*(-x) by linarith)
  · rintro ⟨k,K⟩; refine ⟨-k,i+2*k,?_⟩; change j-2*i=5*k at K
    have J : j=2*i+5*k := by omega
    rw [J]; ext <;> dsimp <;> push_cast <;> ring
private lemma tilt (i j : ℤ) : d i j∈T ↔ (j:ZMod 5)= -2*i := by
  rw [T,basis,← sub_eq_zero]; rw [← Int.cast_ofNat (R:=ZMod 5) (n:=2),← Int.cast_neg,← Int.cast_mul,
    ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · rintro ⟨x,y,E⟩; refine ⟨y,?_⟩; have e := congrArg Prod.fst E; have f := congrArg Prod.snd E
    dsimp at e f; exact_mod_cast (show (j:ℝ)-(-2)*i=5*y by linarith)
  · rintro ⟨k,K⟩; refine ⟨i-2*k,k,?_⟩; change j-(-2)*i=5*k at K
    have J : j= -2*i+5*k := by omega
    rw [J]; ext <;> dsimp <;> push_cast <;> ring
private lemma ortho (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    dual (lat (a,b) (-b,a))=(lat (a,b) (-b,a):Set V) := by
  ext z; rw [dualBasis,SetLike.mem_coe,basis]; constructor
  · rintro ⟨⟨x,X⟩,⟨y,Y⟩⟩; refine ⟨x,y,?_⟩; rw [← X,← Y]; ext <;> dsimp [dot]
    · linear_combination -z.1*h
    · linear_combination -z.2*h
  · rintro ⟨x,y,rfl⟩; constructor
    · refine ⟨x,?_⟩; dsimp [dot]; linear_combination (x:ℝ)*h
    · refine ⟨y,?_⟩; dsimp [dot]; linear_combination (y:ℝ)*h
private lemma selfS : dual S=(S:Set V) := by simpa [S] using ortho 1 0 (by norm_num)
private lemma selfT : dual T=(T:Set V) := by
  convert ortho (4/5) (-3/5) (by norm_num) using 1 <;> norm_num [T]
private lemma limits : L≤S ∧ L≤T ∧ S≠T := by
  have le (z : V) (h : z∈L) : z∈S ∧ z∈T := by
    obtain ⟨i,j,rfl⟩ := (lm _).mp h; rw [std,tilt]; push_cast
    rw [show (5:ZMod 5)=0 by decide]; simp
  refine ⟨fun z h ↦ (le z h).1,fun z h ↦ (le z h).2,?_⟩
  intro eq; have h : d 1 2∈S := (std ..).mpr (by decide); rw [eq,tilt] at h
  exact (by decide : (2:ZMod 5)≠ -2*1) h
private lemma lines : ∀ a b : ZMod 5, a^2+b^2=0 ↔ b=2*a ∨ b= -2*a := by decide +kernel
private lemma classify (M : AddSubgroup V) (H : L ≤ M) (U : dual M = (M : Set V)) : M=S ∨ M=T := by
  have inside (z : V) (m : z∈M) : z∈D := by
    rw [← SetLike.mem_coe,← dualL]; intro w hw; exact (show z∈dual M from U ▸ m) w (H hw)
  have orth (a b x y : ℤ) (m : d a b∈M) (n : d x y∈M) : (a:ZMod 5)*x+b*y=0 := by
    obtain ⟨k,K⟩ := (show d a b∈dual M from U ▸ m) _ n; rw [pairing] at K
    have T : a*x+b*y=5*k := by exact_mod_cast (show ((a*x+b*y:ℤ):ℝ)=5*k by linarith)
    have E := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*x+b*y) 5).mpr ⟨k,T⟩; simpa using E
  have max (N : AddSubgroup V) (self : dual N=(N:Set V)) (le : M≤N) : M=N := by
    apply le_antisymm le; intro z Z; change z∈(M:Set V); rw [← U]; intro w W
    exact (show z∈dual N from self ▸ Z) w (le W)
  by_cases le : M≤S
  · exact Or.inl (max S selfS le)
  · right; apply max T selfT; change ¬(M:Set V) ⊆ (S:Set V) at le
    obtain ⟨w,Mw,Sw⟩ := Set.not_subset.mp le
    obtain ⟨a,b,rfl⟩ := (dm _).mp (inside _ Mw); change d a b ∉ S at Sw; rw [std] at Sw
    intro z Z; obtain ⟨x,y,rfl⟩ := (dm _).mp (inside _ Z); rw [tilt]
    exact (show ∀ a b x y : ZMod 5, a*a+b*b=0 → b≠2*a → a*x+b*y=0 → y= -2*x by decide +kernel)
      _ _ _ _ (orth a b a b Mw Mw) Sw (orth a b x y Mw Z)

private lemma indexFive : L.relIndex S=5 := by
  have coords (z : V) : z∈S ↔ ∃ i j : ℤ, z=((i:ℝ),(j:ℝ)) := by rw [S,basis]; simp
  let f (z : S) : ZMod 5 := ((⌊z.val.1⌋-2*⌊z.val.2⌋:ℤ):ZMod 5)
  have atPair (z : S) (i j : ℤ) (h : z.val=((i:ℝ),(j:ℝ))) : f z=((i-2*j:ℤ):ZMod 5) := by
    dsimp only [f]; rw [h]; simp
  let π : S →+ ZMod 5 :=
    { toFun := f
      map_zero' := by simp [f]
      map_add' := by
        intro z w; obtain ⟨i,j,H⟩ := (coords _).mp z.property
        obtain ⟨u,v,M⟩ := (coords _).mp w.property
        rw [atPair z i j H,atPair w u v M,atPair (z+w) (i+u) (j+v) (by
          change z.val+w.val=_; rw [H,M]; ext <;> simp)]; push_cast; ring }
  have ker : L.addSubgroupOf S=π.ker := by
    ext z; obtain ⟨i,j,H⟩ := (coords _).mp z.property
    change z.val∈L ↔ f z=0; rw [atPair _ _ _ H,ZMod.intCast_zmod_eq_zero_iff_dvd,H,L,basis]
    constructor
    · rintro ⟨a,b,E⟩; have X := congrArg Prod.fst E; have Y := congrArg Prod.snd E
      dsimp at X Y; refine ⟨-b,?_⟩; exact_mod_cast (show (i:ℝ)-2*j=5*(-b) by linarith)
    · rintro ⟨k,K⟩; change i-2*j=5*k at K; refine ⟨j+3*k,-k,?_⟩
      have K' : (i:ℝ)-2*j=5*k := by exact_mod_cast K
      apply Prod.ext <;> dsimp <;> push_cast <;> linarith
  have sur : Function.Surjective π := by
    intro y; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective y
    let z : S := ⟨((i:ℝ),0),(coords _).mpr ⟨i,0,by simp⟩⟩
    refine ⟨z,?_⟩; change f z=_; rw [atPair z i 0 (by simp [z])]; simp
  rw [AddSubgroup.relIndex,ker,AddSubgroup.index_eq_card]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π sur).toEquiv).trans
    (Nat.card_zmod 5)

/-- **The lattice spanned by $(2,1)$ and $(1,3)$ has exactly two self-dual (integral unimodular)
overlattices in $\mathbb{R}^2$.** For the dot product on $\mathbb{R}^2$, let
$L = \mathbb{Z}(2,1) + \mathbb{Z}(1,3)$ and $d(i,j) = ((2i-j)/5, (i+2j)/5)$. Then
$[\mathbb{Z}^2 : L] = 5$; the dual of $L$ is $D = \mathbb{Z}(3/5,-1/5) + \mathbb{Z}(-1/5,2/5)$,
whose points are exactly the $d(i,j)$ with $i, j \in \mathbb{Z}$, while $L$ consists of the
$d(5i,5j)$; $d(i,j) \cdot d(x,y) = (ix+jy)/5$; $D/L \cong (\mathbb{Z}/5)^2$; in $\mathbb{Z}/5$,
$a^2+b^2 = 0$ exactly when $b = \pm 2a$. Finally, an additive subgroup $M$ of $\mathbb{R}^2$
contains $L$ and equals its own dual if and only if $M$ is the standard lattice $\mathbb{Z}^2$ or
the lattice with basis $(4/5,-3/5)$, $(3/5,4/5)$, and these two lattices are distinct.

Source: K. Conrad, [*The different ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf),
Example 2.4, p. 2; Example 2.2 states that $\mathbb{Z}^2$ is self-dual. The orthogonal
reduction, discriminant pairing and exhaustive classification
are derived here from the stated dual basis. -/
public theorem two_unimodular_overlattices_of_the_index_five_binary_dot_product_lattice :
    let V := ℝ × ℝ; let lat (e f : V) := (Submodule.span ℤ ({e,f} : Set V)).toAddSubgroup
    let L := lat (2,1) (1,3); let D := lat (3/5,-1/5) (-1/5,2/5)
    let S := lat (1,0) (0,1); let T := lat (4/5,-3/5) (3/5,4/5)
    let dual (M : AddSubgroup V) := {z : V | ∀ w∈M, ∃ n : ℤ, z.1*w.1+z.2*w.2=n}
    let d (i j : ℤ) : V := ((2*i-j)/5,(i+2*j)/5)
    L.relIndex S=5 ∧ dual L=(D:Set V) ∧ (∀ z, z∈D ↔ ∃ i j, z=d i j) ∧
    (∀ z, z∈L ↔ ∃ i j, z=d (5*i) (5*j)) ∧
    (∀ i j x y, (d i j).1*(d x y).1+(d i j).2*(d x y).2=((i*x+j*y:ℤ):ℝ)/5) ∧
    Nonempty (D ⧸ L.addSubgroupOf D ≃+ ZMod 5 × ZMod 5) ∧
    (∀ a b : ZMod 5, a^2+b^2=0 ↔ b=2*a ∨ b= -2*a) ∧ S≠T ∧
    ∀ M : AddSubgroup V, (L≤M ∧ dual M=(M:Set V)) ↔ M=S ∨ M=T := by
  refine ⟨indexFive,dualL,dm,lm,pairing,discGroup,lines,limits.2.2,?_⟩; intro M; constructor
  · rintro ⟨H,U⟩; exact classify M H U
  · rintro (rfl|rfl)
    · exact ⟨limits.1,selfS⟩
    · exact ⟨limits.2.1,selfT⟩

end MetaMathlibExt
