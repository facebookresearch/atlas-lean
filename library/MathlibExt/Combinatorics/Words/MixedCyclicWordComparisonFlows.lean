/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Separating circular word orders from comparisons after random rotations -/

@[expose] public section
namespace TourMix
open Finset

private def bit (x y : ℕ) : ℝ := if x<y then 1 else 0

/-- **Moving the seam gives a new precedence bit for two ranks in a word.**
Ranks are counted from zero. A cut at rank $k$ puts that rank first, leaves
the suffix in its original order and appends the earlier prefix. The bit is
one if rank $i$ precedes $j$ in the resulting word and zero otherwise,
including a comparison of a rank with itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The circular comparison is local. Defined here. -/
def rotated (k i j : ℕ) : ℝ := if (k ≤ i ∧ j < k) ∨ ((k ≤ i ↔ k ≤ j) ∧ i < j) then 1 else 0

private theorem seam (k i j : ℕ) : rotated k i j=bit i j+
    (if k ≤ i then 1 else 0)-(if k ≤ j then 1 else 0) := by
  unfold rotated bit; split_ifs <;> first | omega | norm_num

/-- **A random cut changes base precedence by the difference of two cumulative masses.**
There is a finite roster of possible named cuts, with nonnegative masses
summing to one. For each base rank take the mass of cuts no later than it.
The comparison frequency for two ranks is the original precedence bit plus
the first cumulative mass minus the second. The identity also holds for
signed real masses summing to one and cuts that share a rank.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ranks in a word. The cut-law reading is local. Proved here. -/
theorem cuts {I : Type*} [Fintype I] (r : I → ℕ) (p : I → ℝ) (unit : ∑ k, p k = 1) (i j : ℕ) :
    (∑ k,p k*rotated (r k) i j)=(if i < j then 1 else 0)+
      (∑ k,if r k ≤ i then p k else 0)-(∑ k,if r k ≤ j then p k else 0) := by
  simp_rw [seam,mul_sub,mul_add,mul_ite,mul_one,mul_zero]
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,unit,one_mul]; rfl

/-- **Two independently cut tours produce one array of pooled named comparisons.**
The first tour has base ranks $r$, cumulative cut positions $a$ and mixing
weight $w$; the second has ranks $s$, positions $b$ and weight $1-w$.
Positions may be shifted by a common constant within either tour. For a
physical cut law they are cumulative masses in rank order. No mixture label
or realized cut is reported.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word comparisons. The two-tour experiment is local. Defined here. -/
def readout {I : Type*} (w : ℝ) (r s : I → ℕ) (a b : I → ℝ) (i j : I) : ℝ :=
  w*((if r i < r j then 1 else 0)+a i-a j)+(1-w)*((if s i < s j then 1 else 0)+b i-b j)

private theorem triangle {I : Type*} (w : ℝ) (r s : I → ℕ) (a b : I → ℝ) (o i j : I)
    (ri : r o < r i) (rj : r o < r j) (si : s o < s i) (sj : s o < s j) :
    readout w r s a b o i+readout w r s a b i j-readout w r s a b o j=
      w*bit (r i) (r j)+(1-w)*bit (s i) (s j) := by
  unfold readout bit
  simp only [ite_eq_left ri,ite_eq_left rj,ite_eq_left si,ite_eq_left sj]; ring

private theorem binary {w W : ℝ} (half : 1 / 2 < w) (unit : w < 1)
    (half' : 1 / 2 < W) (unit' : W < 1)
    (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (eq : w * (if a then 1 else 0) + (1 - w) * (if b then 1 else 0) =
      W * (if c then 1 else 0) + (1 - W) * (if d then 1 else 0)) :
    (a ↔ c) ∧ (b ↔ d) ∧ (¬(a ↔ b) → w=W) := by
  by_cases A : a <;> by_cases B : b <;> by_cases C : c <;> by_cases D : d <;>
    simp [A,B,C,D] at eq ⊢ <;> linarith

/-- **Pair frequencies separate two distinct tours with an unknown unequal mixing weight.**
All four proposed base rankings start at the same named anchor; it is
strictly before every other name in each ranking. Both models give their
first tour weight strictly between one half and one. The reference tours
disagree on at least one named comparison. If all pooled pair frequencies
agree, the weights coincide and both anchored comparison orders coincide
separately. No knowledge of the four cut laws is required, even if some
cuts never occur. The comparison statement uses ranks, not their numeric
spacings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed order. The separation of two latent tours is local. Proved here. -/
theorem separate {I : Type*} (o : I) (r s R S : I → ℕ) (a b A B : I → ℝ) (w W : ℝ)
    (hw : 1 / 2 < w) (lw : w < 1) (hW : 1 / 2 < W) (lW : W < 1)
    (root : ∀ i, i ≠ o → r o < r i ∧ s o < s i ∧ R o < R i ∧ S o < S i)
    (different : ∃ i j, ¬(r i < r j ↔ s i < s j))
    (obs : ∀ i j, readout w r s a b i j = readout W R S A B i j) :
    w=W ∧ ∀ i j,(r i<r j ↔ R i<R j) ∧ (s i<s j ↔ S i<S j) := by
  classical
  have local' (i j : I) : (r i<r j ↔ R i<R j) ∧ (s i<s j ↔ S i<S j) ∧
      (¬(r i<r j ↔ s i<s j) → w=W) := by
    by_cases io : i=o
    · subst i; by_cases jo : j=o
      · subst j; simp
      · obtain ⟨a,b,c,d⟩:=root j jo; simp [a,b,c,d]
    by_cases jo : j=o
    · subst j; obtain ⟨a,b,c,d⟩:=root i io; simp [a.not_gt,b.not_gt,c.not_gt,d.not_gt]
    obtain ⟨u,v,U,V⟩:=root i io; obtain ⟨x,y,X,Y⟩:=root j jo
    have l:=triangle w r s a b o i j u x v y
    have h:=triangle W R S A B o i j U X V Y
    rw [obs o i,obs i j,obs o j] at l
    exact binary hw lw hW lW _ _ _ _ (l.symm.trans h)
  obtain ⟨i,j,ij⟩:=different
  exact ⟨(local' i j).2.2 ij,fun k l => ⟨(local' k l).1,(local' k l).2.1⟩⟩

/-- **The remaining cut-position ambiguity is exactly one opposite weighted transfer.**
Fix both base orders, one common anchor, and a mixing weight strictly
between zero and one. All four cut-position lists are centered at zero at
the anchor. Equality of the full comparison arrays is equivalent to the
existence of one real transfer per name, zero at the anchor: its increment
to the first position is divided by the first weight and its opposite
increment to the second by the other weight. Consequently any transfer
keeping both centered lists nondecreasing along their own orders and their
values between zero and one is a realizable cut-position change; equal
neighboring positions allow zero-probability cuts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite word order. The cut-position ambiguity is local. Proved here. -/
theorem transfer {I : Type*} (o : I) (r s : I → ℕ) (a b A B : I → ℝ) (w : ℝ)
    (hw : 0 < w) (lw : w < 1) (az : a o = 0) (bz : b o = 0) (Az : A o = 0) (Bz : B o = 0) :
    (∀ i j,readout w r s a b i j=readout w r s A B i j) ↔
      ∃ t : I → ℝ,t o=0 ∧ ∀ i,A i=a i+t i/w ∧ B i=b i-t i/(1-w) := by
  constructor
  · intro h; refine ⟨fun i => w*(A i-a i),by simp [Az,az],?_⟩; intro i
    have eq:=h i o; simp only [readout,az,bz,Az,Bz,sub_zero] at eq
    constructor
    · field_simp; ring
    · apply (eq_sub_iff_add_eq.mpr ?_); field_simp [ne_of_gt (sub_pos.mpr lw)]; nlinarith only [eq]
  · rintro ⟨t,_,e⟩ i j; have a':=e i; have b':=e j
    simp only [readout,a'.1,a'.2,b'.1,b'.2]; field_simp [ne_of_gt (sub_pos.mpr lw)]; ring

/-- **A route pays each successive directed toll between its first and last names.**
The intermediate names are an ordered finite list, possibly empty or with
repetitions. The direct arc is charged when there is no intermediate name.
The register sums arbitrary real tolls, without assuming symmetry.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered lists. The route-cost register is local. Defined here. -/
def cost {I : Type*} (c : I → I → ℝ) (i j : I) : List I → ℝ
  | [] => c i j
  | k::s => c i k+cost c k j s

/-- **The directed bound is the infimum of all finite route costs.**
For each ordered pair of names give a nonnegative toll, with zero diagonal.
A route from $i$ to $j$ may visit any finite list of intermediate names;
the direct route is included. The directed bound is the infimum of the
sums of its successive tolls. It need not be symmetric.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered lists. The bound used for cut transfers is local. Defined here. -/
noncomputable def bound {I : Type*} (c : I → I → ℝ) (i j : I) :=
  sInf (Set.range (cost c i j))

private theorem lower {I : Type*} (c : I → I → ℝ) (nonneg : ∀ i j, 0 ≤ c i j) (i j : I) :
    ∀ p,0 ≤ cost c i j p := by
  intro p; induction p generalizing i with
  | nil => exact nonneg i j
  | cons a s ih => exact add_nonneg (nonneg i a) (ih a)

private theorem route {I : Type*} (c : I → I → ℝ) (nonneg : ∀ i j, 0 ≤ c i j) (i j : I)
    (s : List I) : bound c i j ≤ cost c i j s :=
  csInf_le ⟨0,fun _ ⟨p,e⟩ => e ▸ lower c nonneg i j p⟩ ⟨s,rfl⟩

private theorem lastHop {I : Type*} (c : I → I → ℝ) (nn : ∀ i j, 0 ≤ c i j) (s i j : I) :
    bound c s j-bound c s i ≤ c i j := by
  suffices h : bound c s j-c i j≤bound c s i by linarith
  apply le_csInf (Set.range_nonempty _); rintro _ ⟨p,rfl⟩
  have app (s : I) (p : List I) : cost c s j (p++[i])=cost c s i p+c i j := by
    induction p generalizing s with
    | nil => rfl
    | cons a ps ih => simp only [List.cons_append,cost,ih,add_assoc]
  have h:=route c nn s j (p++[i]); rw [app] at h; linarith

private theorem bounds {I : Type*} (c : I → I → ℝ) (o i j : I) (nn : ∀ i j, 0 ≤ c i j)
    (diag : ∀ i, c i i = 0) (z : ℝ) :
    (∃ t : I → ℝ,t o=0 ∧ t j-t i=z ∧ ∀ a b,t b-t a ≤ c a b) ↔
      -bound c j i ≤ z ∧ z ≤ bound c i j := by
  have positive' x y : 0 ≤ bound c x y := le_csInf (Set.range_nonempty _)
    (fun _ ⟨s,e⟩ => e ▸ lower c nn x y s)
  have self x : bound c x x=0 := by
    have h:=route c nn x x []; rw [cost,diag] at h; exact le_antisymm h (positive' x x)
  constructor
  · rintro ⟨t,_,rfl,h⟩
    have upper a b : t b-t a≤bound c a b := by
      apply le_csInf (Set.range_nonempty _); rintro _ ⟨p,rfl⟩
      induction p generalizing a with
      | nil => exact h a b
      | cons k p ih => dsimp [cost]; linarith only [ih k,h a k]
    exact ⟨by linarith only [upper j i],upper i j⟩
  · rintro ⟨lo,hi⟩
    let U:=bound c i j; let L:=-bound c j i
    have mix : ∃ q : ℝ,0 ≤ q ∧ q ≤ 1 ∧ q*U+(1-q)*L=z := by
      by_cases eq : U=L
      · exact ⟨0,by norm_num,by norm_num,by change L ≤ z at lo; change z ≤ U at hi; linarith⟩
      have lt : L<U := lt_of_le_of_ne (lo.trans hi) (Ne.symm eq)
      refine ⟨(z-L)/(U-L),div_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr lt.le),
        (div_le_one (sub_pos.mpr lt)).mpr (by linarith),?_⟩; field_simp; ring
    obtain ⟨q,qp,qu,value⟩:=mix
    let t:=fun k => q*(bound c i k-bound c i o)+(1-q)*(bound c j k-bound c j o)
    refine ⟨t,by simp [t],?_,?_⟩
    · dsimp [t]; rw [self,self]; dsimp [U,L] at value; linarith only [value]
    · intro a b; dsimp [t]
      have h:=mul_le_mul_of_nonneg_left (lastHop c nn i a b) qp
      have k:=mul_le_mul_of_nonneg_left (lastHop c nn j a b) (sub_nonneg.mpr qu)
      linarith only [h,k]

/-- **Every cut-transfer contrast in the directed interval is attained by fitted positions.**
The two fixed rank lists use positions centered at one named anchor. In each
list the base comparison bit plus the difference of its two positions is
nonnegative for every ordered pair. For distinct ranks in a finite word
these inequalities are the cut-law constraints: positions are nondecreasing
in rank and span at most one. The first tour has weight strictly between
zero and one. For an arc $i$ to $j$, its toll is the smaller of the first
weighted precedence of $i$ over $j$ and the second weighted precedence of
$j$ over $i$. Over all centered fitted positions satisfying the same cut-law
constraints, the changes in the first weighted position contrast between two
specified names fill the closed interval from the negative reverse route
bound to the forward route bound, including both endpoints. Other pairs
of names can therefore narrow the interval even with the tours fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed word order. The attained interval for the hidden cut laws is local. Proved
here. -/
theorem interval {I : Type*} (o i j : I) (r s : I → ℕ) (a b : I → ℝ) (w z : ℝ)
    (wp : 0 < w) (wl : w < 1) (az : a o = 0) (bz : b o = 0)
    (posA : ∀ x y, 0 ≤ (if r x < r y then (1 : ℝ) else 0) + a x - a y)
    (posB : ∀ x y, 0 ≤ (if s x < s y then (1 : ℝ) else 0) + b x - b y) :
    let c:=fun x y => min (w*((if r x < r y then 1 else 0)+a x-a y))
      ((1-w)*((if s y < s x then 1 else 0)+b y-b x))
    (∃ A B : I → ℝ,A o=0 ∧ B o=0 ∧ (∀ x y,readout w r s a b x y=readout w r s A B x y) ∧
      (∀ x y,0 ≤ (if r x < r y then (1:ℝ) else 0)+A x-A y) ∧
      (∀ x y,0 ≤ (if s x < s y then (1:ℝ) else 0)+B x-B y) ∧ w*((A j-A i)-(a j-a i))=z) ↔
      -bound c j i ≤ z ∧ z ≤ bound c i j := by
  intro c; have v:=sub_pos.mpr wl
  have nn x y : 0 ≤ c x y := le_min (mul_nonneg wp.le (posA x y)) (mul_nonneg v.le (posB y x))
  have dd x : c x x=0 := by simp [c]
  rw [←bounds c o i j nn dd z]
  have holds (t : I → ℝ) (x y : I) : t y-t x ≤ c x y ↔
      (0 ≤ (if r x < r y then (1:ℝ) else 0)+(a x+t x/w)-(a y+t y/w)) ∧
      (0 ≤ (if s y < s x then (1:ℝ) else 0)+(b y-t y/(1-w))-(b x-t x/(1-w))) := by
    dsimp [c]; rw [le_min_iff]; apply and_congr
    · rw [←mul_nonneg_iff_of_pos_left wp]; field_simp; constructor <;> intro h <;> linarith
    · rw [←mul_nonneg_iff_of_pos_left v]; field_simp; constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨A,B,ao,bo,e,X,Y,val⟩
    obtain ⟨t,tz,rel⟩:=(transfer o r s a b A B w wp wl az bz ao bo).mp e
    refine ⟨t,tz,?_,fun x y => (holds t x y).mpr ?_⟩
    · rw [(rel j).1,(rel i).1] at val; field_simp at val; linarith
    · exact ⟨by simpa only [←(rel x).1,←(rel y).1] using X x y,
        by simpa only [←(rel y).2,←(rel x).2] using Y y x⟩
  · rintro ⟨t,tz,val,h⟩; let A:=fun x => a x+t x/w; let B:=fun x => b x-t x/(1-w)
    have ao : A o=0 := by simp [A,az,tz]
    have bo : B o=0 := by simp [B,bz,tz]
    refine ⟨A,B,ao,bo,(transfer o r s a b A B w wp wl az bz ao bo).mpr ⟨t,tz,fun _ => ⟨rfl,rfl⟩⟩,
      fun x y => ((holds t x y).mp (h x y)).1,fun x y => ((holds t y x).mp (h y x)).2,?_⟩
    dsimp [A]; rw [←val]; field_simp; ring

end TourMix
