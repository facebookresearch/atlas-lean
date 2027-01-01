/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CBMSEichler
open Matrix
public abbrev M := Matrix (Fin 2) (Fin 2) ℚ
private def mult (s x : ℚ) := ∃ k:ℤ,x=k*s
public def S (b c : ℕ) : Set M := {x | x 0 0 ∈ AddSubgroup.zmultiples 1 ∧
  x 0 1 ∈ AddSubgroup.zmultiples (1/(b:ℚ)) ∧ x 1 0 ∈ AddSubgroup.zmultiples (c:ℚ) ∧
  x 1 1 ∈ AddSubgroup.zmultiples 1}
private lemma mult_iff (s x : ℚ) : x ∈ AddSubgroup.zmultiples s ↔ mult s x := by
  rw [AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨k,h⟩ => ⟨k,by rw [← h, zsmul_eq_mul]⟩, fun ⟨k,h⟩ => ⟨k,by rw [h, zsmul_eq_mul]⟩⟩
private lemma mem_S {b c : ℕ} {x : M} : x ∈ S b c ↔
    mult 1 (x 0 0) ∧ mult (1/b) (x 0 1) ∧ mult c (x 1 0) ∧ mult 1 (x 1 1) := by
  simp only [S, Set.mem_ofPred_eq, mult_iff]
public def full (O : Subring M) := S 1 72⊆O ∧ ∃ D:ℕ,∀ x∈O,∀ i j,(x i j).den≤D
private lemma selfM (s : ℚ) : mult s s := ⟨1,by simp⟩
private lemma zeroM (s : ℚ) : mult s 0 := ⟨0,by simp⟩
private lemma transM {r s t : ℚ} (x : mult r s) (y : mult s t) : mult r t := by
  obtain ⟨a,rfl⟩:=x; obtain ⟨b,rfl⟩:=y; exact ⟨b*a,by push_cast; ring⟩
private lemma zint : ∃ k:ℤ,(0:ℚ)=k := ⟨0,rfl⟩
private lemma oint : ∃ k:ℤ,(1:ℚ)=k := ⟨1,rfl⟩
private lemma basic (O : Subring M) (h : full O) (i : Fin 2) : Matrix.single i i 1 ∈ O := by
  apply h.1; fin_cases i <;> simp [mem_S,mult,zint,oint]
private lemma corners (O : Subring M) (h : full O) {x : M} (i j : Fin 2) (hx : x ∈ O) :
    Matrix.single i j (x i j)∈O := by
  convert O.mul_mem (O.mul_mem (basic O h i) hx) (basic O h j) using 1
  ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Matrix.single_apply]
private def line (O : Subring M) (i j : Fin 2) : AddSubgroup ℚ where
  carrier:={x | Matrix.single i j x∈O}
  zero_mem':=by simp
  add_mem':=fun ha hb => by simpa [Matrix.single_add] using O.add_mem ha hb
  neg_mem':=fun ha => by simpa [Matrix.single_neg] using O.neg_mem ha
private lemma decomp (O : Subring M) (h : full O) (x : M) : x∈O ↔
    x 0 0∈line O 0 0 ∧ x 0 1∈line O 0 1 ∧ x 1 0∈line O 1 0 ∧ x 1 1∈line O 1 1 := by
  constructor
  · intro e; exact ⟨corners O h 0 0 e,corners O h 0 1 e,corners O h 1 0 e,corners O h 1 1 e⟩
  · rintro ⟨a,b,c,d⟩; convert O.add_mem (O.add_mem a b) (O.add_mem c d) using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma prodL (O : Subring M) (i j k : Fin 2) {x y : ℚ} (h : x ∈ line O i j)
    (g : y ∈ line O j k) : x * y ∈ line O i k := by
  change Matrix.single i k (x*y)∈O; convert O.mul_mem h g using 1
  ext a b; fin_cases j <;> by_cases he : i=a <;> by_cases hg : k=b <;> simp [Matrix.mul_apply,
    Matrix.single_apply,he,hg]
private lemma diag (O : Subring M) (h : full O) (i : Fin 2) (x : ℚ) : x∈line O i i ↔ mult 1 x := by
  constructor
  · intro hx; obtain ⟨D,bound⟩:=h.2
    have po (n : ℕ) : x^n∈line O i i := by
      induction n with
      | zero => rw [pow_zero]; exact basic O h i
      | succ n ih => rw [pow_succ]; exact prodL O i i i ih hx
    have le := bound _ (po D) i i; simp [Rat.den_pow] at le
    have hd:=x.den_pos; have one : x.den=1 := by
      by_contra! h; have g : 1<x.den := by omega
      have e := Nat.lt_pow_self (n:=D) g; omega
    exact ⟨x.num,by simpa using ((Rat.den_eq_one_iff _).mp one).symm⟩
  · rintro ⟨z,rfl⟩; simpa using (line O i i).zsmul_mem (show (1:ℚ)∈line O i i from basic O h i) z
private lemma subZ (H : AddSubgroup ℤ) : ∃ d:ℕ,∀ z:ℤ,z∈H ↔ (d:ℤ)∣z := by
  obtain ⟨g,h⟩:=isAddCyclic_iff_exists_zmultiples_eq_top.mp (AddSubgroup.isAddCyclic H)
  have eq : H=AddSubgroup.zmultiples (g:ℤ) := by
    ext z; constructor
    · intro hz; have he : (⟨z,hz⟩:H)∈AddSubgroup.zmultiples g := h ▸ AddSubgroup.mem_top _
      obtain ⟨k,hk⟩:=he; exact ⟨k,congrArg Subtype.val hk⟩
    · rintro ⟨k,rfl⟩; exact H.zsmul_mem g.2 k
  refine ⟨(g:ℤ).natAbs,?_⟩; intro z
  rw [←Int.mem_zmultiples_iff,Int.zmultiples_natAbs]; exact SetLike.ext_iff.mp eq z
private def numer (H : AddSubgroup ℚ) (s : ℚ) : AddSubgroup ℤ where
  carrier:={x | (x:ℚ)*s∈H}
  zero_mem':=by simp
  add_mem':=fun {x y} a b => by
      change ((x+y:ℤ):ℚ)*s∈H; rw [Int.cast_add,add_mul]; exact H.add_mem a b
  neg_mem':=fun {x} a => by change ((-x:ℤ):ℚ)*s∈H; rw [Int.cast_neg,neg_mul]; exact H.neg_mem a
private lemma lattice (H : AddSubgroup ℚ) (r : ℚ) (bound : ∀ x ∈ H, mult r x) :
    ∃ d:ℕ,∀ x,x∈H ↔ mult ((d:ℚ)*r) x := by
  obtain ⟨d,z⟩:=subZ (numer H r); refine ⟨d,?_⟩; intro x; constructor
  · intro hx; obtain ⟨k,rfl⟩:=bound x hx; obtain ⟨j,rfl⟩:=(z k).mp hx; exact ⟨j,by push_cast; ring⟩
  · rintro ⟨j,rfl⟩; have e : ((d:ℤ)*j:ℤ)∈numer H r := (z _).mpr (dvd_mul_right ..)
    change (((d:ℤ)*j:ℤ):ℚ)*r∈H at e; convert e using 1; push_cast; ring
private lemma natMult (b c : ℕ) : mult (b:ℚ) c ↔ b∣c := by
  constructor
  · rintro ⟨z,h⟩; have h' : (c:ℤ)=z*(b:ℤ) := by exact_mod_cast h
    exact_mod_cast (show (b:ℤ)∣(c:ℤ) from ⟨z,by rw [h',mul_comm]⟩)
  · rintro ⟨k,rfl⟩; exact ⟨k,by push_cast; ring⟩
private lemma classify (O : Subring M) (h : full O) : ∃ b c:ℕ,b∣c ∧ c∣72 ∧ (O:Set M)=S b c := by
  have up : (1:ℚ)∈line O 0 1 := by apply h.1; simp [mem_S,mult,zint,oint]
  have lo : (72:ℚ)∈line O 1 0 := by apply h.1; simp [mem_S,mult,zint]
  obtain ⟨c,L⟩:=lattice (line O 1 0) 1 (fun x hx => by
    have q:=(diag O h 0 _).mp (prodL O 0 1 0 up hx); simpa using q)
  simp only [mul_one] at L
  have c72 : c∣72 := (natMult c 72).mp ((L 72).mp lo)
  have lc : (c:ℚ)∈line O 1 0 := (L _).mpr (selfM _)
  obtain ⟨d,H⟩:=lattice (line O 0 1) (1/72) (fun x hx => by
    obtain ⟨k,hk⟩:=(diag O h 0 _).mp (prodL O 0 1 0 hx lo)
    exact ⟨k,by linarith⟩)
  obtain ⟨a,ha⟩:=(H 1).mp up
  have pa : 0<a := by
    by_contra! e
    have ne : (a:ℚ)≤0 := by exact_mod_cast e
    have dd : 0≤(d:ℚ) := by positivity
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ne dd]
  let b:=a.toNat; have ab : (b:ℚ)=(a:ℚ) := by
    dsimp [b]; exact_mod_cast Int.toNat_of_nonneg (le_of_lt pa)
  have bn : (b:ℚ)≠0 := by rw [ab]; exact_mod_cast (ne_of_gt pa)
  have eq : (d:ℚ)*(1/72)=1/b := by apply (eq_div_iff bn).mpr; rw [ab]; linarith
  rw [eq] at H; have u : 1/(b:ℚ)∈line O 0 1 := (H _).mpr (selfM _)
  obtain ⟨k,hk⟩:=(diag O h 0 _).mp (prodL O 0 1 0 u lc)
  have bc : b∣c := (natMult b c).mp ⟨k,by field_simp at hk; linarith⟩
  exact ⟨b,c,bc,c72,by ext x; exact ((decomp O h x).trans (and_congr (diag O h 0 _) (and_congr
    (H _) (and_congr (L _) (diag O h 1 _))))).trans mem_S.symm⟩
private lemma negM {r x : ℚ} (h : mult r x) : mult r (-x) := by
  obtain ⟨n,rfl⟩:=h; exact ⟨-n,by simp⟩
private def sub (b c : ℕ) (hb : b ≠ 0) (h : b ∣ c) : Subring M where
  carrier:=S b c
  zero_mem':=mem_S.mpr ⟨zeroM _,zeroM _,zeroM _,zeroM _⟩
  one_mem':=mem_S.mpr (by refine ⟨?_,?_,?_,?_⟩ <;> simp [mult,oint])
  neg_mem':=fun h => let ⟨a,b,c,d⟩ := mem_S.mp h; mem_S.mpr ⟨negM a,negM b,negM c,negM d⟩
  add_mem':=by
    intro x y hx hy; replace hx := mem_S.mp hx; replace hy := mem_S.mp hy
    have plus {r a b:ℚ} (h:mult r a) (g:mult r b) : mult r (a+b) := by
      obtain ⟨u,rfl⟩:=h; obtain ⟨v,rfl⟩:=g; exact ⟨u+v,by push_cast; ring⟩
    exact mem_S.mpr
      ⟨plus hx.1 hy.1,plus hx.2.1 hy.2.1,plus hx.2.2.1 hy.2.2.1,plus hx.2.2.2 hy.2.2.2⟩
  mul_mem':=by
    intro x y hx hy; replace hx := mem_S.mp hx; replace hy := mem_S.mp hy
    rcases hx with ⟨⟨a,ea⟩,⟨u,eu⟩,⟨l,el⟩,⟨d,ed⟩⟩
    rcases hy with ⟨⟨a',ea'⟩,⟨u',eu'⟩,⟨l',el'⟩,⟨d',ed'⟩⟩
    obtain ⟨k,rfl⟩:=h
    refine mem_S.mpr ⟨⟨a*a'+u*l'*k,?_⟩,⟨a*u'+u*d',?_⟩,⟨l*a'+d*l',?_⟩,⟨l*u'*k+d*d',?_⟩⟩
    all_goals simp only [Matrix.mul_apply,Fin.sum_univ_two,ea,eu,el,ed,ea',eu',el',ed']; push_cast
    all_goals field_simp
private lemma upDiv {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : mult (1/(b:ℚ)) (1/(a:ℚ)) ↔ a∣b := by
  rw [←natMult]; constructor <;> rintro ⟨z,h⟩ <;> refine ⟨z,?_⟩ <;> field_simp at h ⊢ <;> linarith
private lemma inclusion {b c d e : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) : S b c⊆S d e ↔ b∣d ∧ e∣c := by
  constructor
  · intro h; let x : M := !![0,1/(b:ℚ);(c:ℚ),0]
    have hx : x∈S b c := mem_S.mpr ⟨zeroM _,selfM _,selfM _,zeroM _⟩
    exact ⟨(upDiv hb hd).mp (mem_S.mp (h hx)).2.1,(natMult e c).mp (mem_S.mp (h hx)).2.2.1⟩
  · rintro ⟨u,l⟩ x hx; obtain ⟨a,v,w,z⟩ := mem_S.mp hx
    exact mem_S.mpr ⟨a,transM ((upDiv hb hd).mpr u) v,transM ((natMult e c).mpr l) w,z⟩
public def divs : Fin 12 → ℕ := ![1,2,3,4,6,8,9,12,18,24,36,72]
public abbrev valid (p : Fin 12 × Fin 12) := divs p.1∣divs p.2
public def index (p : Fin 12 × Fin 12) := 72*divs p.1/divs p.2
public def freq : Fin 12 → ℕ := ![1,2,2,3,4,4,3,6,6,8,9,12]
private lemma param (b c : ℕ) (h : b ∣ c) (g : c ∣ 72) : ∃ i j,divs i=b ∧ divs j=c := by
  have z (n:ℕ) (hn:n∣72) : ∃ i,divs i=n := (by decide +kernel : ∀ n:Fin 73,n.val∣72 → ∃ i,
    divs i=n.val) ⟨n,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hn)⟩ hn
  obtain ⟨i,hi⟩:=z b (h.trans g); obtain ⟨j,hj⟩:=z c g; exact ⟨i,j,hi,hj⟩
private lemma boundDen (b c : ℕ) (hb : 0 < b) (x : M) (h : x ∈ S b c) (i j : Fin 2) :
    (x i j).den≤b := by
  rcases mem_S.mp h with ⟨⟨a,ea⟩,⟨u,eu⟩,⟨v,ev⟩,⟨d,ed⟩⟩
  have ediv := Rat.den_dvd u (b:ℤ); rw [Rat.divInt_eq_div] at ediv
  have le : ((u:ℚ)/b).den≤b := Nat.le_of_dvd hb (by exact_mod_cast ediv)
  have low : x 1 0=((v*(b*0+c):ℤ):ℚ) := by rw [ev]; push_cast; ring
  fin_cases i <;> fin_cases j
  · simpa [ea] using (show 1≤b by omega)
  · simpa [eu,div_eq_mul_inv] using le
  · change (x 1 0).den≤b; rw [low,Rat.den_intCast]; omega
  · simpa [ed] using (show 1≤b by omega)
public def matrixOf (b c : ℕ) (a u v d : ℤ) : M := !![(a:ℚ),(u:ℚ)/b;(c:ℚ)*v,d]
public def res (b k : ℕ) (u v : ℤ) : ZMod b × ZMod k := (u,v)
private lemma indexSpec (b c k : ℕ) (hb : 0 < b) (hc : 0 < c) (e : c * k = 72)
    (a u v d a' u' v' d' : ℤ) :
    matrixOf b c a' u' v' d'-matrixOf b c a u v d∈S 1 72 ↔ res b k u v=res b k u' v' := by
  have eb : (b:ℚ)≠0 := by positivity
  have ec : (c:ℚ)≠0 := by positivity
  have eq : (c:ℚ)*k=72 := by exact_mod_cast e
  rw [mem_S]
  change (mult 1 ((a':ℚ)-a) ∧ mult (1/(1:ℚ)) ((u':ℚ)/b-u/b) ∧ mult 72 ((c:ℚ)*v'-c*v) ∧
    mult 1 ((d':ℚ)-d)) ↔ ((u:ZMod b),(v:ZMod k))=((u':ZMod b),(v':ZMod k))
  rw [Prod.mk.injEq,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨_,⟨z,hu⟩,⟨t,hv⟩,_⟩
    refine ⟨⟨z,?_⟩,⟨t,?_⟩⟩
    · have g : (u':ℚ)-u=b*z := by field_simp at hu; linarith
      exact_mod_cast g
    · rw [←eq] at hv
      have g : (v':ℚ)-v=k*t := by apply mul_left_cancel₀ ec; linear_combination hv
      exact_mod_cast g
  · rintro ⟨⟨z,hu⟩,⟨t,hv⟩⟩
    have ux : (u':ℚ)-u=b*z := by exact_mod_cast hu
    have vx : (v':ℚ)-v=k*t := by exact_mod_cast hv
    refine ⟨⟨a'-a,by push_cast; ring⟩,⟨z,?_⟩,⟨t,?_⟩,⟨d'-d,by push_cast; ring⟩⟩
    · field_simp; linarith
    · rw [←eq]; linear_combination (c:ℚ)*vx
private lemma unique (O : Subring M) (h : full O) : ∃! p:Fin 12 × Fin 12,valid p ∧
    (O:Set M)=S (divs p.1) (divs p.2) := by
  obtain ⟨b,c,hb,hc,e⟩:=classify O h; obtain ⟨i,j,rfl,rfl⟩:=param b c hb hc
  have nz : ∀ i,divs i≠0 := by decide +kernel
  refine ⟨(i,j),⟨hb,e⟩,?_⟩; rintro ⟨x,y⟩ ⟨_,q⟩; have g:=e.symm.trans q
  have z:=(inclusion (nz i) (nz x)).mp g.le; have t:=(inclusion (nz x) (nz i)).mp g.ge
  have inj : Function.Injective divs := (by decide +kernel : ∀ i j,divs i=divs j → i=j)
  exact Prod.ext (inj (Nat.dvd_antisymm t.1 z.1)) (inj (Nat.dvd_antisymm z.2 t.2))
end CBMSEichler
open CBMSEichler

/-- **Sixty overorders of the split Eichler order of level seventy-two.**
The split Eichler order $R_0(72)$ consists of the matrices
$\begin{pmatrix}a&u\\72v&d\end{pmatrix}$ with integer $a,u,v,d$. Every full order in
$M_2(\mathbb Q)$ containing it consists uniquely of the matrices
$\begin{pmatrix}a&u/b\\cv&d\end{pmatrix}$ for one pair $b\mid c\mid72$ of positive integers.
The diagonal idempotents separate the four entries. The diagonal entries are integers because
all their powers have bounded denominators. Multiplication then bounds both other entries.
All sixty possibilities occur. The index over $R_0(72)$ is $72b/c$; the numbers at indices
$1,2,3,4,6,8,9,12,18,24,36,72$ are $1,2,2,3,4,4,3,6,6,8,9,12$. The twelve maximal
orders have $b=c$; the maximal order with parameter $d$ contains the order of parameters
$b,c$ exactly when $b\mid d\mid c$, giving 200 incidences.

Source: Henri Darmon, *Rational points on modular elliptic curves*,
[§4.1 and Chapter 4, Exercise 5, p. 55](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=65),
for the terminology of orders only; this enumeration of the overorders is derived here. -/
public theorem sixty_overorders_of_the_split_eichler_order_of_level_seventy_two :
    (∀ O:Subring M,full O → ∃! p:Fin 12×Fin 12,valid p ∧ (O:Set M)=S (divs p.1) (divs p.2)) ∧
    (∀ p:Fin 12×Fin 12,valid p → ∃ O:Subring M,(O:Set M)=S (divs p.1) (divs p.2) ∧ full O) ∧
    (∀ b c k:ℕ,0<b → 0<c → c*k=72 → ∀ a u v d a' u' v' d':ℤ,
      matrixOf b c a' u' v' d'-matrixOf b c a u v d∈S 1 72 ↔ res b k u v=res b k u' v') ∧
    (∀ b k:ℕ,∀ [NeZero b] [NeZero k],∀ t:ZMod b×ZMod k,∃ u v:ℤ,res b k u v=t) ∧
    (∀ b c d e:ℕ,b≠0 → d≠0 → (S b c⊆S d e ↔ b∣d ∧ e∣c)) ∧
    (Finset.univ.filter valid).card=60 ∧
    (∀ i:Fin 12,(Finset.univ.filter fun p => valid p ∧ index p=divs i).card=freq i) ∧
    (Finset.univ.filter fun t:(Fin 12×Fin 12)×Fin 12 => divs t.1.1∣divs t.2 ∧
      divs t.2∣divs t.1.2).card=200 := by
  refine ⟨unique,?_,indexSpec,?_,fun _ _ _ _ hb hd => inclusion hb hd,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  · rintro ⟨i,j⟩ h; have nb:=(by decide +kernel : ∀ i,divs i≠0) i
    exact ⟨sub (divs i) (divs j) nb h,rfl,(inclusion (by decide) nb).mpr ⟨one_dvd _,
      (by decide +kernel : ∀ j,divs j∣72) j⟩,divs i,boundDen _ _ (Nat.pos_of_ne_zero nb)⟩
  · intro b k _ _ t; exact ⟨t.1.val,t.2.val,by simp [res]⟩
end MetaMathlibExt
