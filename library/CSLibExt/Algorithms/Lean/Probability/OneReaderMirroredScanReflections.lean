/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Hidden direction in paired survival scans -/

@[expose] public section
namespace ScanMirror

/-- **The two readings use a length and its complementary length in the same tape.**
The first end is chosen with probability p. The two prefix survivals are u and
v; with full survival T the complementary survivals are T/v and T/u. The first
choice of end remains the same convention at both lengths.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives randomized choices.
These one-reader exposures are local. Defined here. -/
def read (p T u v : ℚ) := (p*u+(1-p)*v,p*T/v+(1-p)*T/u)

/-- **A double-run sensor draws the hidden direction once for two independent trials.**
Its observation is the chance that both trials survive the specified length.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies randomized
trials. The shared-direction readout is local. Defined here. -/
def twice (p u v : ℚ) := p*u^2+(1-p)*v^2

private theorem product (p P T u v U V : ℚ) (phys : 0 < p ∧ p < 1 ∧ 0 < P ∧ P < 1)
    (positive : 0 < T ∧ 0 < u ∧ 0 < v ∧ 0 < U ∧ 0 < V) (eq : read p T u v = read P T U V) :
    u*v=U*V := by
  obtain ⟨tp,up,vp,Up,Vp⟩:=positive
  have one:=congrArg Prod.fst eq; have two:=congrArg Prod.snd eq; dsimp [read] at one two
  have key (p u v : ℚ) (hu : u≠0) (hv : v≠0) : (p*T/v+(1-p)*T/u)*(u*v)=T*(p*u+(1-p)*v) := by
    field_simp [hu,hv]
  have nz : p*T/v+(1-p)*T/u≠0 := (add_pos (div_pos (mul_pos phys.1 tp) vp)
    (div_pos (mul_pos (sub_pos.mpr phys.2.1) tp) up)).ne'
  apply mul_left_cancel₀ nz; rw [key p _ _ up.ne' vp.ne',one,←key P _ _ Up.ne' Vp.ne',two]

/-- **A single shared-direction replication identifies the bias up to exchanging the two ends.**
The length and its complement use the same reader with strictly interior bias.
The full-tape survival is positive and common to the two proposed fits; both
fits have positive end survivals, and the reference end values are distinct. The third read
at this one length distinguishes even biased directions without separately
labeling any of the individual outcomes. A reversal exchanges both end values
and complements the bias.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies randomized
computations. The one-reader calibration is local. Proved here. -/
theorem calibrate (p P T u v U V : ℚ) (phys : 0 < p ∧ p < 1 ∧ 0 < P ∧ P < 1)
    (positive : 0 < T ∧ 0 < u ∧ 0 < v ∧ 0 < U ∧ 0 < V) (unequal : u ≠ v)
    (single : read p T u v = read P T U V) (double : twice p u v = twice P U V) :
    (P=p ∧ U=u ∧ V=v) ∨ (P=1-p ∧ U=v ∧ V=u) := by
  have mul:=product _ _ _ _ _ _ _ phys positive single
  have first:=congrArg Prod.fst single; dsimp [read] at first; dsimp [twice] at double
  have term : (p*u+(1-p)*v)*((u+v)-(U+V))=0 := by linear_combination double + mul - (U+V)*first
  have nz:=add_pos (mul_pos phys.1 positive.2.1) (mul_pos (sub_pos.mpr phys.2.1) positive.2.2.1)
  have sum:=sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left nz.ne')
  have root : (U-u)*(U-v)=0 := by linear_combination mul - U*sum
  rcases mul_eq_zero.mp root with h|h
  · have e:=sub_eq_zero.mp h; subst U
    have e : V=v := by linarith
    subst V
    left; have eq : (P-p)*(u-v)=0 := by linear_combination -first
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr unequal)),rfl,rfl⟩
  · have e:=sub_eq_zero.mp h; subst U
    have e : V=u := by linarith
    subst V
    right; have eq : (P-(1-p))*(u-v)=0 := by linear_combination first
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr unequal)),rfl,rfl⟩

/-- **Two weighted survival profiles may exchange roles only on jointly ordered levels.**
Both reference survival profiles are positive and weakly decreasing on a linear
order of prefix levels. The
reader bias is fixed strictly between zero and one, and the full survival is
positive. All positive decreasing alternatives with the same one-reader panel
are exactly the pointwise exchanges of the two bias-weighted profiles with the
following restriction: if the smaller value at an earlier level is below the
larger value at a later one, the two exchange flags must agree. No finite level
set is required. Known endpoints and consistency between complementary cuts
are separate constraints. At nonfair bias a shared-direction double run detects
an exchange precisely when the two weighted entries at that level are distinct.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives probabilistic choices.
The levelwise ambiguity and witness rule are local. Proved here. -/
theorem profiles {I : Type*} [LinearOrder I] (p T : ℚ) (pp : 0 < p) (pt : p < 1) (tp : 0 < T)
    (u v U V : I → ℚ) (pos : ∀ i, 0 < u i ∧ 0 < v i) (au : Antitone u) (av : Antitone v) :
    let a := fun i => p*u i
    let b := fun i => (1-p)*v i
    (Antitone U ∧ Antitone V ∧ ∀ i, 0 < U i ∧ 0 < V i ∧ read p T (u i) (v i)=read p T (U i) (V i)) ↔
    ∃ w : I → Bool,
      (∀ i, p*U i=(if w i then b i else a i) ∧ (1-p)*V i=(if w i then a i else b i)) ∧
      (∀ i j, i ≤ j → min (a i) (b i) < max (a j) (b j) → w i=w j) ∧
      ∀ i, twice p (u i) (v i)=twice p (U i) (V i) ↔ w i=false ∨ a i=b i ∨ p=1-p := by
  classical
  intro a b; have qp:=sub_pos.mpr pt
  have antia : Antitone a := fun _ _ h => mul_le_mul_of_nonneg_left (au h) pp.le
  have antib : Antitone b := fun _ _ h => mul_le_mul_of_nonneg_left (av h) qp.le
  have obs i (c : Bool) (h : p*U i=(if c then b i else a i))
      (k : (1-p)*V i=(if c then a i else b i)) :
      twice p (u i) (v i)=twice p (U i) (V i) ↔ c=false ∨ a i=b i ∨ p=1-p := by
    cases c
    · simp only [Bool.false_eq_true,ite_false] at h k
      have e:=mul_left_cancel₀ pp.ne' h; have f:=mul_left_cancel₀ qp.ne' k; simp [e,f]
    · simp only [ite_true] at h k; dsimp [a,b] at h k ⊢; simp only [Bool.true_eq_false,false_or]
      have eq : (twice p (u i) (v i)-twice p (U i) (V i))*(p*(1-p))=
          ((1-p)-p)*((p*u i)^2-((1-p)*v i)^2) := by
        dsimp [twice]; linear_combination -(1-p)*(p*U i+(1-p)*v i)*h - p*((1-p)*V i+p*u i)*k
      have plus:=(add_pos (mul_pos pp (pos i).1) (mul_pos qp (pos i).2)).ne'
      rw [sq_sub_sq] at eq; constructor
      · intro d; rw [d,sub_self,zero_mul] at eq
        rcases mul_eq_zero.mp eq.symm with t|t
        · exact Or.inr (sub_eq_zero.mp t).symm
        · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left plus))
      · rintro (d|d)
        · rw [d,sub_self,mul_zero,mul_zero] at eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (mul_ne_zero pp.ne' qp.ne'))
        · rw [←d,sub_self,zero_mul] at eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))
  constructor
  · rintro ⟨UU,VV,panel⟩
    have paired i : ∃ c : Bool,p*U i=(if c then b i else a i) ∧
        (1-p)*V i=(if c then a i else b i) := by
      obtain ⟨up,vp,one⟩:=panel i
      have pr:=product _ _ _ _ _ _ _ ⟨pp,pt,pp,pt⟩ ⟨tp,(pos i).1,(pos i).2,up,vp⟩ one
      have sum:=congrArg Prod.fst one; dsimp [read] at sum
      have root : (p*U i-p*u i)*(p*U i-(1-p)*v i)=0 := by
        linear_combination -(p*U i)*sum + p*(1-p)*pr
      rcases mul_eq_zero.mp root with h|h
      · exact ⟨false,sub_eq_zero.mp h,by dsimp [b]; linarith [sub_eq_zero.mp h]⟩
      · exact ⟨true,sub_eq_zero.mp h,by dsimp [a]; linarith [sub_eq_zero.mp h]⟩
    choose w rule using paired; refine ⟨w,rule,?_,fun i => obs i _ (rule i).1 (rule i).2⟩
    intro i j le overlap; have a1:=antia le; have b1:=antib le
    have a2:=mul_le_mul_of_nonneg_left (UU le) pp.le
    have b2:=mul_le_mul_of_nonneg_left (VV le) qp.le
    have m:=rule i; have n:=rule j; cases wi : w i <;> cases wj : w j <;> simp_all <;> grind
  · rintro ⟨w,rule,keep,_⟩
    have mono i j (le : i≤j) : p*U j≤p*U i ∧ (1-p)*V j≤(1-p)*V i := by
      have a1:=antia le; have b1:=antib le; have k:=keep i j le
      rw [(rule i).1,(rule i).2,(rule j).1,(rule j).2]; cases wi : w i <;> cases wj : w j <;> grind
    refine ⟨fun _ _ le => (mul_le_mul_iff_right₀ pp).mp (mono _ _ le).1,
      fun _ _ le => (mul_le_mul_iff_right₀ qp).mp (mono _ _ le).2,?_⟩
    intro i; obtain ⟨h,k⟩:=rule i; dsimp [a,b] at h k
    have pu:=mul_pos pp (pos i).1; have qv:=mul_pos qp (pos i).2
    cases wi : w i <;> simp only [wi,Bool.false_eq_true,ite_false,ite_true] at h k
    · have eu:=mul_left_cancel₀ pp.ne' h; have ev:=mul_left_cancel₀ qp.ne' k
      simpa [eu,ev] using pos i
    · have Upos : 0<U i := pos_of_mul_pos_right (h ▸ qv) pp.le
      have Vpos : 0<V i := pos_of_mul_pos_right (k ▸ pu) qp.le
      refine ⟨Upos,Vpos,Prod.ext ?_ ?_⟩
      · dsimp [read]; linarith
      · have ratios : p/V i=(1-p)/u i :=
          (div_eq_div_iff Vpos.ne' (pos i).1.ne').2 (by nlinarith [k])
        have ratios' : (1-p)/U i=p/v i :=
          (div_eq_div_iff Upos.ne' (pos i).2.ne').2 (by nlinarith [h])
        dsimp [read]; simp only [mul_comm p T,mul_comm (1-p) T,mul_div_assoc]
        rw [ratios,ratios']; ring

/-- **Complementary cuts on one physical chain must share their nontrivial exchange.**
The same strictly interior rational direction bias applies to each reading.
At two opposite cuts the reference cross-products of positive end survivals
both equal the positive full survival. Given either weighted exchange choice
at each cut, the two reconstructed cross-products both stay correct exactly
when the flags agree or the weighted entries at the first cut coincide. Thus
the physical compatibility test adds an equality of flags, not a new free rate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies randomized choices.
The complementary-cut constraint is local. Proved here. -/
theorem opposite (p T u v x y U V X Y : ℚ) (pp : 0 < p) (pt : p < 1) (tp : 0 < T)
    (pos : 0 < u ∧ 0 < v ∧ 0 < x ∧ 0 < y) (mirror : u * y = T ∧ v * x = T)
    (s t : Bool) (a : p * U = if s then (1 - p) * v else p * u)
    (b : (1 - p) * V = if s then p * u else (1 - p) * v)
    (c : p * X = if t then (1 - p) * y else p * x)
    (d : (1 - p) * Y = if t then p * x else (1 - p) * y) :
    U * Y = T ∧ V * X = T ↔ s = t ∨ p * u = (1 - p) * v := by
  have qp:=sub_pos.mpr pt; have gain:=(mul_pos pp qp).ne'
  have transfer (a b k : ℚ) (h : p*(1-p)*(a*b)=p*(1-p)*k) : a*b=k := mul_left_cancel₀ gain h
  have same : p*u=(1-p)*v ↔ p*x=(1-p)*y := by
    have e : (p*u-(1-p)*v)*(x*y)=T*(p*x-(1-p)*y) := by
      linear_combination p*x*mirror.1 - (1-p)*y*mirror.2
    constructor <;> intro eq
    · rw [eq,sub_self,zero_mul] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left tp.ne')
    · rw [eq,sub_self,mul_zero] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_pos pos.2.2.1 pos.2.2.2).ne')
  cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_true,ite_false] at a b c d
  · have au:=mul_left_cancel₀ pp.ne' a; have bv:=mul_left_cancel₀ qp.ne' b
    have cx:=mul_left_cancel₀ pp.ne' c; have dy:=mul_left_cancel₀ qp.ne' d
    simp [au,bv,cx,dy,mirror]
  · have au:=mul_left_cancel₀ pp.ne' a; have bv:=mul_left_cancel₀ qp.ne' b; subst U; subst V
    simp only [Bool.false_eq_true,false_or]; constructor
    · rintro ⟨h,_⟩; have eq : Y=y := mul_left_cancel₀ pos.1.ne' (h.trans mirror.1.symm)
      exact same.mpr (eq ▸ d.symm)
    · intro e; have h:=same.mp e; rw [←h] at c; rw [h] at d
      exact ⟨(mul_left_cancel₀ qp.ne' d) ▸ mirror.1,(mul_left_cancel₀ pp.ne' c) ▸ mirror.2⟩
  · have cx:=mul_left_cancel₀ pp.ne' c; have dy:=mul_left_cancel₀ qp.ne' d; subst X; subst Y
    simp only [Bool.true_eq_false,false_or]; constructor
    · rintro ⟨h,_⟩; have eq : U=u := mul_right_cancel₀ pos.2.2.2.ne' (h.trans mirror.1.symm)
      exact eq ▸ a
    · intro e; rw [←e] at a; rw [e] at b
      exact ⟨(mul_left_cancel₀ pp.ne' a) ▸ mirror.1,(mul_left_cancel₀ qp.ne' b) ▸ mirror.2⟩
  · refine iff_of_true ⟨transfer _ _ _ ?_,transfer _ _ _ ?_⟩ (Or.inl rfl)
    · linear_combination (1-p)*Y*a + (1-p)*v*d + p*(1-p)*mirror.2
    · linear_combination p*X*b + p*u*c + p*(1-p)*mirror.1

end ScanMirror
