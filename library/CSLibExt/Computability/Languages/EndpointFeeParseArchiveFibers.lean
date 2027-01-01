/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Archive bills on excerpts of an ordered binary parse -/

@[expose] public section
namespace ParseArchive
open Finset

/-- **A charged excerpt includes the signed merges wholly between its two endpoints.**
Leaves are numbered in order. Each member of a finite roster records a left
and a right leaf number and a rational merge charge. A query with inclusive
endpoints l and r adds the left fee at l, the right fee at r, and the charges
of all recorded spans contained in the excerpt. Leaf charges can be recorded
at singleton spans. Only readings with l at most r are assumed observable.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse yields. The endpoint-charged archive is local. Defined here. -/
def bill {I : Type*} [Fintype I] (L R : I → ℕ) (w : I → ℚ) (a b : ℕ → ℚ) (l r : ℕ) :=
  a l+b r+∑ i,if l≤L i ∧ R i≤r then w i else 0

/-- **Four nonempty excerpt bills identify the total charge at any span of at least three leaves.**
From inclusive left endpoints l and l plus one and right endpoints r and
r plus one form a rectangle of four bills. For l strictly below r, all four
excerpts are nonempty. The algebraic identity holds for any indices.
The signed sum of the four readings is the total charge whose span starts at l
and ends at r plus one. The finite roster, natural position indices and both
endpoint fee tables may otherwise be arbitrary; all monetary values are
rational. Duplicate recorded spans contribute their combined charge.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
contiguous leaf yields. The charged corner reading is local. Proved here. -/
theorem corner {I : Type*} [Fintype I] (L R : I → ℕ) (w : I → ℚ) (a b : ℕ → ℚ) (l r : ℕ) :
    bill L R w a b l (r+1)+bill L R w a b (l+1) r-bill L R w a b l r-
      bill L R w a b (l+1) (r+1)=∑ i,if L i=l ∧ R i=r+1 then w i else 0 := by
  dsimp [bill]; let D:=fun (i : I) x y => if x≤L i ∧ R i≤y then w i else 0
  have eq : (∑ i,D i l (r+1))+(∑ i,D i (l+1) r)-(∑ i,D i l r)-(∑ i,D i (l+1) (r+1))=
      ∑ i,if L i=l ∧ R i=r+1 then w i else 0 := by
    rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]; apply sum_congr rfl; intro i _
    dsimp only [D]; split_ifs <;> first | omega | ring
  dsimp only [D] at eq; linarith

/-- **The large-span charges are the entire information left by arbitrary endpoint fees.**
Consider two rational excerpt bills on leaves numbered zero through n. All
nonempty inclusive excerpts are available; empty excerpts are never read.
The second bill can be made equal to the first on those excerpts by adding
one rational fee per left endpoint and one per right endpoint exactly when
their four-bill corner readings agree at every span of at least three leaves.
In particular a change supported on leaf charges and two-leaf merge charges
can always be absorbed in the endpoint fees. The fees need not be positive.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies leaf positions. The endpoint-fee equivalence is local. Proved here. -/
theorem fees (n : ℕ) (A B : ℕ → ℕ → ℚ) :
    (∃ a b : ℕ → ℚ, ∀ l r, l≤r → r≤n → A l r=B l r+a l+b r) ↔
      ∀ l r,l<r → r<n → A l (r+1)+A (l+1) r-A l r-A (l+1) (r+1)=
        B l (r+1)+B (l+1) r-B l r-B (l+1) (r+1) := by
  constructor
  · rintro ⟨a,b,fit⟩ l r lr rn
    rw [fit l (r+1) (by omega) (by omega),fit (l+1) r (by omega) (by omega),
      fit l r (by omega) (by omega),fit (l+1) (r+1) (by omega) (by omega)]; ring
  · intro sq; let D:=fun i j => A i j-B i j
    have same i j (ij : i<j) (jn : j≤n) : D (i+1) j-D i j=D (i+1) n-D i n := by
      suffices all : ∀ t,j≤t → t≤n → D (i+1) j-D i j=D (i+1) t-D i t from all n jn le_rfl
      intro t jt; induction t,jt using Nat.le_induction with
      | base => simp
      | succ t jt ih => intro tn; have old:=ih (by omega); have delta:=sq i t (by omega) (by omega)
                        dsimp [D] at old ⊢; linarith
    refine ⟨fun i => D i n,fun j => D 0 j-D 0 n,?_⟩; intro i j ij jn
    suffices z : D i j=D i n+(D 0 j-D 0 n) by dsimp [D] at z ⊢; linarith
    induction i with
    | zero => ring
    | succ i ih => have prev:=ih (by omega); have delta:=same i j (by omega) jn; linarith

/-- **An ordered full binary shape has one leaf or two ordered child shapes.**
The leaves are indexed by their left-to-right order. A fork has two nonempty
children; there are no unary nodes or hidden permutations of siblings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parse shapes. The representation is `RegisterIslands.Tree`. -/
abbrev Shape := RegisterIslands.Tree

namespace Shape
export RegisterIslands.Tree (leaf fork)
end Shape

/-- **The population of a shape counts its leaves, not its internal forks.**
The single leaf has population one, and the population of a fork is the sum
of the two child populations with no additional leaf for the fork itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse leaves. The leaf count is `RegisterIslands.size`. -/
abbrev size : Shape → ℕ := RegisterIslands.size

private theorem pos (t : Shape) : 0<size t := by
  induction t with
  | leaf => decide
  | fork l r ih jh => change 0<size l+size r; omega

/-- **Large clades are the half-open leaf spans of forks with at least three leaves.**
For a named starting offset o, the root covers positions o through o plus
the population minus one. The set records start and exclusive end for all
subtrees of population at least three. Leaf and cherry spans are absent.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse yields. The large-clade observation is local. Defined here. -/
def spans : Shape → ℕ → Finset (ℕ × ℕ)
  | .leaf,_ => ∅
  | .fork l r,o => (if 3≤size l+size r then {(o,o+(size l+size r))} else ∅) ∪
      (spans l o ∪ spans r (o+size l))

private theorem bounds {t : Shape} {o : ℕ} {v : ℕ × ℕ} (h : v ∈ spans t o) :
    o≤v.1 ∧ v.1+3≤v.2 ∧ v.2≤o+size t := by
  induction t generalizing o with
  | leaf => simp [spans] at h
  | fork l r ih jh =>
    change _ ∧ _ ∧ _≤o+(size l+size r); rw [spans,mem_union,mem_union] at h
    rcases h with root|(hl|hr)
    · split_ifs at root with big
      · rw [mem_singleton] at root; subst v; simp; omega
      · simp at root
    · have v:=ih hl; omega
    · have v:=jh hr; omega

private theorem root {t : Shape} (big : 3 ≤ size t) (o : ℕ) : (o,o+size t) ∈ spans t o := by
  cases t with
  | leaf => change 3≤1 at big; omega
  | fork l r => change 3≤size l+size r at big; simp [spans, big, size, RegisterIslands.size]

private theorem proper {l r : Shape} {o : ℕ} {v : ℕ × ℕ} (m : v ∈ spans (.fork l r) o)
    (ne : v ≠ (o, o + (size l + size r))) : v.2≤o+size l ∨ o+size l≤v.1 := by
  rw [spans,mem_union,mem_union] at m; rcases m with h|(a|b)
  · split_ifs at h <;> simp_all
  · exact Or.inl (bounds a).2.2
  · exact Or.inr (bounds b).1

private theorem splitSize {l r u v : Shape} {o : ℕ} (eq : spans (.fork l r) o = spans (.fork u v) o)
    (sz : size l + size r = size u + size v) (large : 4 ≤ size l + size r) : size l=size u := by
  have notLess (l r u v : Shape) (s : size l+size r=size u+size v)
      (e : spans (.fork l r) o=spans (.fork u v) o) (hi : 4≤size l+size r) : ¬size l<size u := by
    intro lt; have pl:=pos l; have pr:=pos r; have pu:=pos u; have pv:=pos v
    have uu : size u<3 := by
      by_contra! g; have m:=root g o; have inU : (o,o+size u) ∈ spans (.fork u v) o :=
        mem_union_right _ (mem_union_left _ m)
      rw [←e] at inU
      have prp:=proper inU (by intro same; have h:=congrArg Prod.snd same; dsimp at h; omega)
      simp only at prp; omega
    have rr : size r<3 := by
      by_contra! g; have m:=root g (o+size l)
      have inL : (o+size l,o+size l+size r) ∈ spans (.fork l r) o :=
        mem_union_right _ (mem_union_right _ m)
      rw [e] at inL
      have prp:=proper inL (by intro same; have h:=congrArg Prod.fst same; dsimp at h; omega)
      simp only at prp; omega
    omega
  have a:=notLess l r u v sz eq large; have b:=notLess u v l r sz.symm eq.symm (by omega); omega

private abbrev cherry := Shape.fork .leaf .leaf
private abbrev tinyL := Shape.fork cherry .leaf
private abbrev tinyR := Shape.fork .leaf cherry

private theorem unit {t : Shape} (h : size t = 1) : t=.leaf := by
  cases t with
  | leaf => rfl
  | fork l r => change size l+size r=1 at h; have a:=pos l; have b:=pos r; omega

private theorem pair {t : Shape} (h : size t = 2) : t=cherry := by
  cases t with
  | leaf => contradiction
  | fork l r => change size l+size r=2 at h; have a:=pos l; have b:=pos r
                rw [unit (t:=l) (by omega),unit (t:=r) (by omega)]

private theorem three {t : Shape} (h : size t = 3) : t=tinyL ∨ t=tinyR := by
  cases t with
  | leaf => contradiction
  | fork l r =>
    change size l+size r=3 at h; have a:=pos l; have b:=pos r; by_cases e : size l=1
    · right; rw [unit e,pair (t:=r) (by omega)]
    · left; rw [pair (t:=l) (by omega),unit (t:=r) (by omega)]

private theorem restriction (l r : Shape) (o : ℕ) (p : ℕ × ℕ) :
    (p ∈ spans l o ↔ p ∈ spans (.fork l r) o ∧ p.2≤o+size l) ∧
    (p ∈ spans r (o+size l) ↔ p ∈ spans (.fork l r) o ∧ o+size l≤p.1) := by
  have lp:=pos l; have rp:=pos r
  have fromRoot (h : p ∈ (if 3≤size l+size r then {(o,o+(size l+size r))} else ∅ : Finset _)) :
      p.2=o+(size l+size r) ∧ p.1=o := by split_ifs at h <;> simp_all
  rw [spans]; simp only [mem_union]; constructor <;> constructor
  · intro h; exact ⟨Or.inr (Or.inl h),(bounds h).2.2⟩
  · rintro ⟨h,lim⟩; rcases h with root|le|ri
    · have z:=fromRoot root; omega
    · exact le
    · have z:=bounds ri; omega
  · intro h; exact ⟨Or.inr (Or.inr h),(bounds h).1⟩
  · rintro ⟨h,lim⟩; rcases h with root|le|ri
    · have z:=fromRoot root; omega
    · have z:=bounds le; omega
    · exact ri

/-- **The three-leaf tally counts subtrees with exactly three leaves.**
For a finite ordered full binary shape, count each subtree with exactly three
leaves once. A three-leaf shape contributes one regardless of which adjacent
pair is a cherry. A leaf or a two-leaf fork contributes none.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The three-leaf tally is local. Defined here. -/
def triples : Shape → ℕ
  | .leaf => 0
  | .fork l r => if size l+size r=3 then 1 else triples l+triples r

private def variants : Shape → Finset Shape
  | .leaf => {.leaf}
  | .fork l r => if size l+size r=3 then {tinyL,tinyR} else
      ((variants l) ×ˢ (variants r)).image (fun p => Shape.fork p.1 p.2)

private theorem inVar (t u : Shape) (o : ℕ) :
    u ∈ variants t ↔ size u=size t ∧ spans u o=spans t o := by
  induction t generalizing u o with
  | leaf => simp only [variants,mem_singleton]; constructor
            · rintro rfl; simp
            · rintro ⟨h,_⟩; exact unit h
  | fork l r ih jh =>
    rw [variants]; by_cases tri : size l+size r=3
    · rw [ite_eq_left tri]; have sz : size (.fork l r)=3 := tri
      have eq3 {A B : Shape} (a : size A=3) (b : size B=3) : spans A o=spans B o := by
        rcases three a with rfl|rfl <;> rcases three b with rfl|rfl <;>
          simp [spans, size, RegisterIslands.size]
      constructor
      · intro m; have z : size u=3 := by
          rcases mem_insert.mp m with e|e
          · rw [e]; rfl
          · rw [mem_singleton.mp e]; rfl
        exact ⟨z.trans sz.symm,eq3 z sz⟩
      · rintro ⟨len,_⟩; rcases three (len.trans sz) with rfl|rfl <;> simp
    · rw [ite_eq_right tri]; constructor
      · intro im; obtain ⟨⟨a,b⟩,m,rfl⟩:=mem_image.mp im
        obtain ⟨la,ea⟩:=(ih a o).mp (mem_product.mp m).1
        obtain ⟨lb,eb⟩:=(jh b (o+size l)).mp (mem_product.mp m).2
        exact ⟨by simp [size, RegisterIslands.size, la, lb],by simp [spans,la,lb,ea,eb]⟩
      · rintro ⟨len,eq⟩; cases u with
        | leaf => change 1=size l+size r at len; have a:=pos l; have b:=pos r; omega
        | fork x y =>
          change size x+size y=size l+size r at len
          have cut : size x=size l := by
            by_cases h : 4≤size x+size y; · exact splitSize eq len h
            have a:=pos x; have b:=pos y; have c:=pos l; have d:=pos r; omega
          have yr : size y=size r := by omega
          have xl : spans x o=spans l o := by
            ext p; rw [(restriction x y o p).1,(restriction l r o p).1,eq,cut]
          have rr : spans y (o+size l)=spans r (o+size l) := by
            ext p; rw [←cut,(restriction x y o p).2,cut,(restriction l r o p).2,eq]
          exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨(ih ..).mpr ⟨cut,xl⟩,(jh ..).mpr ⟨yr,rr⟩⟩,rfl⟩

/-- **The number of ordered shapes sharing all large clades is two to the three-leaf tally.**
For a finite ordered full binary shape, fix the leaf count, the starting
offset and the complete set of named clades of three or more leaves. The
rival shapes form a finite set of size two raised to the three-leaf tally.
The alternatives are exactly independent left or right associations at
those three-leaf clades. All other splits, including splits of four-leaf
constituents with two cherry children, are fixed. Leaf labels remain in
the original order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse shapes. The large-span fiber count is local. Proved here. -/
theorem fiber (t : Shape) (o : ℕ) : ∃ F : Finset Shape, F.card=2^(triples t) ∧
    ∀ u,u ∈ F ↔ size u=size t ∧ spans u o=spans t o := by
  refine ⟨variants t,?_,fun u => inVar t u o⟩
  induction t with
  | leaf => simp [variants,triples]
  | fork l r ih jh =>
    rw [variants,triples]; split_ifs
    · decide
    · rw [card_image_of_injective _ (by rintro ⟨a,b⟩ ⟨x,y⟩ e; simpa using e),
        card_product,ih,jh,pow_add]

/-- **A physical archive bill charges the maximal fully contained parse subtrees.**
Give each half-open subtree span a rational cost. For an excerpt from l
inclusive to r exclusive, a fully contained subtree has its single quoted
cost. A leaf outside the excerpt has cost zero. A fork not fully contained
has the sum of its two child bills. Offsets name the leaves in their fixed
left-to-right order. No endpoint fee is included in this register.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse subtrees. The excerpt storage bill is local. Defined here. -/
def archive (cost : ℕ → ℕ → ℚ) : Shape → ℕ → ℕ → ℕ → ℚ
  | .leaf,o,l,r => if l≤o ∧ o+1≤r then cost o (o+1) else 0
  | .fork x y,o,l,r => if l≤o ∧ o+size x+size y≤r then cost o (o+size x+size y)
      else archive cost x o l r+archive cost y (o+size x) l r

private def sums (cost : ℕ → ℕ → ℚ) : Shape → ℕ → ℕ → ℕ → ℚ
  | .leaf,o,l,r => if l≤o ∧ o+1≤r then cost o (o+1) else 0
  | .fork x y,o,l,r => sums cost x o l r+sums cost y (o+size x) l r+
      if l≤o ∧ o+size x+size y≤r then
        cost o (o+size x+size y)-cost o (o+size x)-cost (o+size x) (o+size x+size y) else 0

private theorem full (cost : ℕ → ℕ → ℚ) (t : Shape) (o l r : ℕ) (lo : l ≤ o) (hi : o + size t ≤ r) :
    archive cost t o l r=cost o (o+size t) := by
  cases t with
  | leaf =>
    simpa [archive, size, RegisterIslands.size, lo] using
      (show (if o+1≤r then cost o (o+1) else 0)=cost o (o+1)
      from ite_eq_left hi)
  | fork x y => change o+(size x+size y)≤r at hi
                simp [archive, size, RegisterIslands.size, lo,Nat.add_assoc,hi]

private theorem unpack (cost : ℕ → ℕ → ℚ) (t : Shape) (o l r : ℕ) :
    archive cost t o l r=sums cost t o l r := by
  induction t generalizing o with
  | leaf => rfl
  | fork x y ix iy =>
    rw [archive,sums,←ix,←iy]; split_ifs with contained
    · rw [full cost x _ _ _ contained.1 (by omega),full cost y _ _ _ (by omega) contained.2]; ring
    · ring

/-- **Visible merge savings are nonzero on every subtree of at least three leaves.**
On a finite ordered binary shape with a specified starting offset, the cost
of every subtree of three or more leaves differs from the sum of its child
costs. Leaf costs and two-leaf merge savings are unrestricted rationals.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The visibility condition is local. Defined here. -/
def sound (cost : ℕ → ℕ → ℚ) : Shape → ℕ → Prop
  | .leaf,_ => True
  | .fork x y,i => (3≤size x+size y → cost i (i+size x+size y)≠
      cost i (i+size x)+cost (i+size x) (i+size x+size y)) ∧
      sound cost x i ∧ sound cost y (i+size x)

/-- **A large span occurs with nonzero savings exactly when its physical bill corner is nonzero.**
At an ordered fork its signed saving is the cost of the whole span less its
two child costs. Suppose every fork with three or more leaves has nonzero
saving; costs at smaller nodes have no restriction. For an arbitrary named
starting offset and an excerpt of at least three leaves, the mixed reading
at its two endpoints is nonzero exactly when that excerpt is a constituent.
The four physical bills use half-open excerpts; all four are nonempty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary constituents. The physical archive readout is local. Proved here. -/
theorem visible (cost : ℕ → ℕ → ℚ) (t : Shape) (o : ℕ) :
    sound cost t o → ∀ l r,l+3≤r →
      (archive cost t o l r+archive cost t o (l+1) (r-1)-archive cost t o l (r-1)-
        archive cost t o (l+1) r≠0 ↔ (l,r) ∈ spans t o) := by
  intro live l r wide
  simp_rw [unpack]
  let diff:=fun (T : Shape) i => sums cost T i l r+sums cost T i (l+1) (r-1)-
    sums cost T i l (r-1)-sums cost T i (l+1) r
  change diff t o≠0 ↔ _
  have pulse (a b : ℕ) (v : ℚ) :
      (if l≤a ∧ b≤r then v else 0)+(if l+1≤a ∧ b≤r-1 then v else 0)-
      (if l≤a ∧ b≤r-1 then v else 0)-(if l+1≤a ∧ b≤r then v else 0)=
      (if a=l ∧ b=r then v else 0) := by split_ifs <;> first | omega | ring
  induction t generalizing o with
  | leaf => dsimp [diff,sums]; rw [pulse]; simp [spans,show ¬(o=l ∧ o+1=r) by omega]
  | fork x y ix iy =>
    rw [sound] at live; obtain ⟨saving,lx,ly⟩:=live
    let cut:=o+size x; let e:=cut+size y
    let d:=cost o e-cost o cut-cost cut e
    have update : diff (.fork x y) o=diff x o+diff y cut+(if o=l ∧ e=r then d else 0) := by
      dsimp only [diff,sums,cut,e,d]; linear_combination pulse o (o+size x+size y) _
    rw [update,spans]; simp only [mem_union]
    have hL:=ix o lx; have hR:=iy cut ly; have px:=pos x; have py:=pos y
    by_cases top : o=l ∧ e=r
    · have sz : 3≤size x+size y := by dsimp [e,cut] at top; omega
      have noL : (l,r) ∉ spans x o := by intro m; have h:=bounds m; dsimp [e,cut] at top; omega
      have noR : (l,r) ∉ spans y cut := by intro m; have h:=bounds m; dsimp [cut] at *; omega
      have zL : diff x o=0 := not_ne_iff.mp (fun nz => noL (hL.mp nz))
      have zR : diff y cut=0 := not_ne_iff.mp (fun nz => noR (hR.mp nz))
      have dn : d≠0 := by dsimp [d,e,cut]; have h:=saving sz; exact fun eq => h (by linarith)
      rw [zL,zR,ite_eq_left top,ite_eq_left sz]; simp [dn,top.1,←top.2,e,cut,Nat.add_assoc]
    · have no : (l,r) ∉ (if 3≤size x+size y then {(o,o+(size x+size y))} else ∅ : Finset _) := by
        split_ifs with big
        · rw [mem_singleton]; intro eq; apply top; have a:=congrArg Prod.fst eq
          have b:=congrArg Prod.snd eq; dsimp [e,cut]; simp only at a b; exact ⟨a.symm,by omega⟩
        · simp
      rw [ite_eq_right top]; simp only [no,false_or,add_zero]
      by_cases m : (l,r) ∈ spans x o
      · have other : (l,r) ∉ spans y cut := by
          intro z; have h:=bounds m; have h':=bounds z; dsimp [cut] at *; omega
        have zero : diff y cut=0 := not_ne_iff.mp (fun n => other (hR.mp n))
        simp [zero,hL,m]
      · have zero : diff x o=0 := not_ne_iff.mp (fun n => m (hL.mp n))
        simpa only [zero,zero_add,m,false_or] using hR

end ParseArchive
