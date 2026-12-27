/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Fork labels after conditioning away unanimous samples -/

@[expose] public section
namespace ForkCohort
open Finset

/-- **A parse carries rational leaf masses and names on its binary forks.**
The left and right subparses are ordered. A leaf stores its unnormalized
mass and a fork stores a name rather than a probability. The constructor
does not itself impose positivity, a fixed total or distinctness of names.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full ordered binary parses. The labelled mass model is local. Defined here. -/
inductive Parse (I : Type*) where
  | leaf (weight : ℚ)
  | fork (name : I) (left right : Parse I)

/-- **The mass of a subtree is the sum of all of its terminal weights.**
Each terminal occurrence counts once. Reuse of a name at different forks
has no effect on this sum, and no sign assumption enters the definition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse structure. The terminal mass register is local. Defined here. -/
def mass {I : Type*} : Parse I → ℚ
  | .leaf a => a
  | .fork _ l r => mass l + mass r

/-- **The list of fork names records each occurrence in root-first order.**
Leaves have no fork name. Both ordered child lists follow the root name.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse forks. The naming register is local. Defined here. -/
def names {I : Type*} : Parse I → List I
  | .leaf _ => []
  | .fork i l r => i::(names l++names r)

/-- **A child-mass table fits every fork and every leaf has positive mass.**
The two named rational tables give the total mass of the left and right
subtrees at each occurrence. The two tables need not themselves be distributions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The per-occurrence mass test is local. Defined here. -/
def valid {I : Type*} (L R : I → ℚ) : Parse I → Prop
  | .leaf a => 0 < a
  | .fork i l r => L i = mass l ∧ R i = mass r ∧ valid L R l ∧ valid L R r

private theorem bounds {I : Type*} {L R : I → ℚ} (t : Parse I) (v : valid L R t) :
    0 < mass t ∧ ∀ i ∈ names t, 0 < L i ∧ 0 < R i ∧ L i + R i ≤ mass t := by
  induction t with
  | leaf a => exact ⟨v,by simp [names]⟩
  | fork f l r il ir =>
    obtain ⟨a,b,c,d⟩:=v; obtain ⟨pl,hl⟩:=il c; obtain ⟨pr,hr⟩:=ir d
    refine ⟨add_pos pl pr,?_⟩; intro i hi
    rcases List.mem_cons.mp hi with eq|rest
    · subst i; simpa [a,b,mass] using And.intro pl (And.intro pr (le_refl (mass l + mass r)))
    · rcases List.mem_append.mp rest with ml|mr
      · obtain ⟨x,y,z⟩:=hl _ ml; exact ⟨x,y,by dsimp [mass]; linarith⟩
      · obtain ⟨x,y,z⟩:=hr _ mr; exact ⟨x,y,by dsimp [mass]; linarith⟩

/-- **A named child-mass table must be realized throughout one full parse.**
There is an ordered binary parse rooted at the supplied fork name, of total
mass one with positive terminal masses. Every supplied name occurs exactly once. Each
fork has the two recorded child masses in order. Thus counting a fork in a
sample records one named occurrence, without mixing several positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parsing. This complete fork-table realization is local. Defined here. -/
def assembly {I : Type*} (o : I) (L R : I → ℚ) :=
  ∃ l r : Parse I, mass l + mass r = 1 ∧ valid L R (.fork o l r) ∧ (names (.fork o l r)).Nodup ∧
    ∀ i, i ∈ names (.fork o l r)

private theorem top {I : Type*} (L R : I → ℚ) (o : I) (v : assembly o L R) :
    (∀ i, 0 < L i ∧ 0 < R i) ∧ L o + R o = 1 ∧ ∀ i, i ≠ o → L i + R i < 1 := by
  obtain ⟨l,r,total,⟨a,b,vl,vr⟩,_,all⟩:=v; obtain ⟨lp,hl⟩:=bounds l vl; obtain ⟨rp,hr⟩:=bounds r vr
  have e (i) := all i; simp only [names,List.mem_cons,List.mem_append] at e
  refine ⟨?_,by rw [a,b,total],?_⟩
  · intro i; rcases e i with eq|h|h
    · subst i; exact ⟨a ▸ lp,b ▸ rp⟩
    · exact ⟨(hl i h).1,(hl i h).2.1⟩
    · exact ⟨(hr i h).1,(hr i h).2.1⟩
  · intro i ne; rcases (e i).resolve_left ne with h|h
    · have t:=(hl i h).2.2; linarith
    · have t:=(hr i h).2.2; linarith

private theorem direct {I : Type*} (L R : I → ℚ) (o j : I) (v : assembly o L R) (ne : j ≠ o)
    (big : ∀ i, i ≠ o → L i + R i ≤ L j + R j) : L j + R j = L o ∨ L j + R j = R o := by
  obtain ⟨l,r,total,⟨a,b,vl,vr⟩,_,all⟩:=v; have whereJ:=all j
  simp only [names,List.mem_cons,List.mem_append] at whereJ
  have one (t : Parse I) (vt : valid L R t) (sm : mass t < 1) (here : j ∈ names t) :
      L j + R j = mass t := by
    cases t with
    | leaf x => simp [names] at here
    | fork k left right =>
      have bound:=(bounds _ vt).2 j here; have eq : L k + R k = mass (.fork k left right) := by
        rw [vt.1,vt.2.1,mass]
      have ko : k ≠ o := by
        intro same; subst k; rw [a,b,total] at eq; linarith
      exact le_antisymm bound.2.2 (eq ▸ big k ko)
  obtain h|h:=(whereJ.resolve_left ne)
  · left; rw [a]; apply one _ vl _ h; have p:=(bounds _ vr).1; linarith
  · right; rw [b]; apply one _ vr _ h; have p:=(bounds _ vl).1; linarith

/-- **Censoring all unanimous pairs and triples still identifies the root and its common scales.**
Both named child tables are realized by positive full parses of total mass one on the same
finite roster. Each fork name occurs once per tree, and there is a name distinct
from the first root. The root names themselves
are not observed. A pair first separating at a fork has mass twice the product of its child
masses. The triple mass there is three times the same product times the fork mass. In each
arity, suppose all fork readings of the two fits are proportional with one positive factor;
the factors may differ between arities because the unanimous samples were discarded. Then
both factors are one, the roots agree, and every fork has the same unordered pair of child
masses. This also fixes its separation mass at every positive arity without requiring a
match between individual leaf names.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse trees. The two-cohort normalization and identification theorem is local.
Proved here. -/
theorem identify {I : Type*} [Finite I] (l r L R : I → ℚ) (o O : I)
    (first : assembly o l r) (second : assembly O L R) (nested : ∃ i, i ≠ o)
    (a b : ℚ) (pa : 0 < a) (pb : 0 < b)
    (pair : ∀ i, L i * R i = a * (l i * r i))
    (triple : ∀ i, (L i + R i) * (L i * R i) = b * ((l i + r i) * (l i * r i))) :
    o = O ∧ a = 1 ∧ b = 1 ∧ ∀ i, (L i = l i ∧ R i = r i) ∨ (L i = r i ∧ R i = l i) := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨pos,root,below⟩:=top _ _ _ first; obtain ⟨_,root',below'⟩:=top _ _ _ second
  have f i : (L i + R i) * a = (l i + r i) * b := by
    apply mul_right_cancel₀ (mul_pos (pos i).1 (pos i).2).ne'
    have t:=triple i; rw [pair] at t; linear_combination t
  have bound i : l i + r i ≤ 1 := by
    by_cases e : i = o
    · simp [e,root]
    · exact (below i e).le
  have bound' i : L i + R i ≤ 1 := by
    by_cases e : i = O
    · simp [e,root']
    · exact (below' i e).le
  have ab : a = b := by
    have A:=f o; rw [root,one_mul] at A; have B:=f O; rw [root',one_mul] at B
    nlinarith only [A,B,mul_le_mul_of_nonneg_right (bound' o) pa.le,
      mul_le_mul_of_nonneg_right (bound O) pb.le]
  have same i : L i + R i = l i + r i := by
    have e:=f i; rw [←ab] at e; exact mul_right_cancel₀ pa.ne' e
  have rootEq : O = o := by
    by_contra ne; have low:=below O ne; rw [←same,root'] at low; exact low.false
  subst O; obtain ⟨s,sn⟩:=nested; let candidates:=(univ : Finset I).erase o
  obtain ⟨j,inJ,maxJ⟩:=exists_max_image candidates (fun i => l i + r i)
    ⟨s,mem_erase.mpr ⟨sn,mem_univ _⟩⟩
  have big i (ne : i ≠ o) := maxJ i (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have big' i (ne : i ≠ o) : L i + R i ≤ L j + R j := by rw [same,same]; exact big i ne
  have a1:=direct _ _ o j first (mem_erase.mp inJ).1 big
  have a2:=direct _ _ o j second (mem_erase.mp inJ).1 big'; rw [same] at a2
  have prod : L o * R o = l o * r o := by
    have part (z : ℚ) {x y : ℚ} (s : x + y = 1) (atSide : z = x ∨ z = y) :
        x * y = z * (1 - z) := by
      rcases atSide with eq|eq
      · rw [eq,show 1 - x = y by linarith]
      · rw [eq,show 1 - y = x by linarith,mul_comm]
    exact (part _ root' a2).trans (part _ root a1).symm
  have unit : a = 1 := by
    apply mul_right_cancel₀ (mul_pos (pos o).1 (pos o).2).ne'
    rw [←pair,one_mul,prod]
  refine ⟨rfl,unit,ab ▸ unit,fun i => ?_⟩
  have sum:=same i; have p:=pair i; rw [unit,one_mul] at p
  have z : (L i - l i) * (L i - r i) = 0 := by linear_combination (L i) * sum - p
  rcases mul_eq_zero.mp z with eq|eq
  · left; constructor <;> linarith
  · right; constructor <;> linarith


/-- **The first split among independently drawn leaves contributes a local arity mass.**
At a named binary fork, its left and right child masses are $l$ and $r$.
The raw mass of positive-arity samples lying in that fork but not entirely
in either child is $(l + r)^k - l^k - r^k$. The polynomial is defined for any
natural exponent and rational arguments; the sample interpretation uses
positive arity and nonnegative child masses in a normalized tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse forks. The independent-leaf split register is local. Defined here. -/
def splitMass (k : ℕ) (l r : ℚ) := (l + r)^k - l^k - r^k

/-- **Two censored fork histograms determine the discarded mass at every positive arity.**
The finite common roster has at least two fork names. Each fit realizes a
positive full parse of total mass one and uses every name exactly once. The
two fits can have different roots and different ordered child masses. At each
arity the observed frequency of a fork is its raw separation mass divided by
the sum over forks; unanimous leaf samples are not reported. Equal observed
frequencies at arities two and three force equal roots and the same unordered
child masses at each name. The unnormalized separating mass at every named
fork then agrees at every positive arity, so the omitted total is also fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. The censored all-arity conclusion is local. Proved here. -/
theorem conditional {I : Type*} [Fintype I] (l r L R : I → ℚ) (o O : I)
    (first : assembly o l r) (second : assembly O L R) (nested : ∃ i, i ≠ o)
    (equal : ∀ k ∈ ({2,3} : Finset ℕ), ∀ i,
      splitMass k (l i) (r i) / (∑ j, splitMass k (l j) (r j)) =
      splitMass k (L i) (R i) / (∑ j, splitMass k (L j) (R j))) :
    o = O ∧ (∀ i, (L i = l i ∧ R i = r i) ∨ (L i = r i ∧ R i = l i)) ∧
      ∀ k i, splitMass k (L i) (R i) = splitMass k (l i) (r i) := by
  have two (a b : ℚ) : splitMass 2 a b = 2 * (a * b) := by unfold splitMass; ring
  have three (a b : ℚ) : splitMass 3 a b = 3 * ((a + b) * (a * b)) := by unfold splitMass; ring
  let A:=fun k => ∑ i,splitMass k (l i) (r i); let B:=fun k => ∑ i,splitMass k (L i) (R i)
  have pos (l r : I → ℚ) (o : I) (ok : assembly o l r) (k : ℕ) (h : k = 2 ∨ k = 3) :
      0 < ∑ i,splitMass k (l i) (r i) := by
    have each i : 0 < splitMass k (l i) (r i) := by
      have ⟨u,v⟩:=(top _ _ _ ok).1 i; rcases h with rfl|rfl
      · rw [two]; positivity
      · rw [three]; positivity
    exact sum_pos' (fun i _ => (each i).le) ⟨o,mem_univ _,each _⟩
  have a:=pos l r o first 2 (Or.inl rfl); have b:=pos l r o first 3 (Or.inr rfl)
  have c:=pos L R O second 2 (Or.inl rfl); have d:=pos L R O second 3 (Or.inr rfl)
  have raw k (hk : k ∈ ({2,3} : Finset ℕ)) (pa : 0 < A k) (pb : 0 < B k) i :
      splitMass k (L i) (R i) = (B k / A k) * splitMass k (l i) (r i) := by
    have e:=equal k hk i; change _ / A k = _ / B k at e
    have z:=(div_eq_div_iff pa.ne' pb.ne').mp e; field_simp [pa.ne']; linarith only [z]
  have pairs i := raw 2 (by decide) a c i; have triples i:=raw 3 (by decide) b d i
  simp only [two] at pairs; simp only [three] at triples
  obtain ⟨eq,_,_,same⟩:=identify l r L R o O first second nested _ _ (div_pos c a) (div_pos d b)
    (fun i => by linear_combination (pairs i) / 2) (fun i => by linear_combination (triples i) / 3)
  refine ⟨eq,same,fun k i => ?_⟩; rcases same i with ⟨h,j⟩|⟨h,j⟩ <;> rw [h,j]
  unfold splitMass; rw [add_comm]; ring

end ForkCohort
