/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Calibrating a parse frontier after runs with no surviving leaf are removed -/

@[expose] public section
namespace SurvivorParse
open Finset

/-- **The survival mass of a branch collection is the product of its independent retention rates.**
Use a finite collection of required branches. All must survive; the empty
collection has mass one. On a root-to-leaf route the product is the leaf
survival probability. For two leaves take the union of their required routes,
not a product that counts shared edges twice. The definition also permits
arbitrary rational weights.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parses. Independent branch retention is local. Defined here. -/
def mass {E : Type*} (w : E → ℚ) (S : Finset E) : ℚ := ∏ e ∈ S,w e

/-- **Leaf marginals and joint inclusions are divided by one common nonempty-cohort probability.**
Each named leaf has a finite route of independent edges. An observation run
is kept only when some leaf survives. Write Z for the positive probability of
that event. A leaf report is its route product divided by Z. A pair report
uses the union of both routes divided by the same Z, including duplicate
leaves. The algebraic register is defined for any rational denominator.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies leaf addresses. The conditional inclusion meters are local. Defined here. -/
def survey {I E : Type*} [DecidableEq E] (R : I → Finset E) (w : E → ℚ) (Z : ℚ) :=
  ((fun i => mass w (R i)/Z),fun i j => mass w (R i ∪ R j)/Z)

private theorem pos {E : Type*} {w : E → ℚ} (p : ∀ e, 0 < w e) (S : Finset E) :
    0<mass w S := prod_pos (fun i _ => p i)

private theorem shrink {E : Type*} {w : E → ℚ} (p : ∀ e, 0 < w e)
    (u : ∀ e, w e < 1) {S T : Finset E} (st : S ⊂ T) : mass w T<mass w S := by
  classical
  have rest : (T\S).Nonempty := sdiff_nonempty.mpr st.not_ge
  obtain ⟨k,km⟩:=rest
  have small : mass w (T\S)<1 := by
    dsimp [mass]; rw [←prod_erase_mul _ _ km]
    have hi : (∏ j ∈ (T\S).erase k,w j)≤1 :=
      prod_le_one₀ (fun i _ => (p i).le) (fun i _ => (u i).le)
    exact lt_of_le_of_lt (mul_le_of_le_one_left (p k).le hi) (u k)
  have union : S ∪ (T\S)=T := union_sdiff_of_subset st.le
  rw [←union,mass,prod_union disjoint_sdiff]
  change mass w S*mass w (T\S)<mass w S; exact mul_lt_of_lt_one_right (pos p S) small

private theorem weak {E : Type*} {w : E → ℚ} (p : ∀ e, 0 < w e)
    (u : ∀ e, w e < 1) {S T : Finset E} (st : S ⊆ T) : mass w T≤mass w S := by
  rcases eq_or_ne S T with rfl|h; · exact le_rfl
  exact (shrink p u (Finset.ssubset_iff_subset_ne.mpr ⟨st,h⟩)).le

/-- **The least normalized pair overlap reveals the missing cohort size and every shared product.**
Take a finite set of named leaves, finite root routes, and independent branch
retentions strictly between zero and one. The common cohort denominator is
positive. Some two distinct leaves use disjoint routes, as happens across
the two nonempty root children when there is no unrevealed common root gate.
Divide a joint reading by the product of its two single readings. The least
such ratio over distinct pairs is exactly the cohort denominator. Equality
occurs precisely for disjoint routes. Dividing that minimum by any pair's
ratio recovers its shared route product, also for a repeated leaf. In
particular no root split or nonempty-run count has to be supplied.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies shared parse routes. The missing-cohort calibration is local. Proved here. -/
theorem calibrate {I E : Type*} [DecidableEq E] (R : I → Finset E) (w : E → ℚ)
    (p : ∀ e, 0 < w e) (u : ∀ e, w e < 1) (Z : ℚ) (zp : 0 < Z)
    (cross : ∃ i j, i ≠ j ∧ Disjoint (R i) (R j)) :
    let data:=survey R w Z
    let ratio:=fun i j => data.2 i j/(data.1 i*data.1 j)
    (∀ i j,Z≤ratio i j) ∧ (∃ i j,i≠j ∧ ratio i j=Z) ∧
      (∀ i j,ratio i j=Z ↔ Disjoint (R i) (R j)) ∧
      ∀ i j,Z/ratio i j=mass w (R i ∩ R j) := by
  classical
  intro data ratio
  have calc' i j : ratio i j=Z/mass w (R i∩R j) := by
    have merge : mass w (R i∪R j)*mass w (R i∩R j)=mass w (R i)*mass w (R j) := by
      exact prod_union_inter
    dsimp [ratio,data,survey]; field_simp [zp.ne', (pos p _).ne']; linarith
  have case' i j : ratio i j=Z ↔ Disjoint (R i) (R j) := by
    rw [calc',div_eq_iff (pos p _).ne',disjoint_iff_inter_eq_empty]; constructor
    · intro h; by_contra! no
      have lt:=shrink p u (empty_ssubset.mpr no)
      have bound : mass w (R i∩R j)<1 := by simpa only [mass,prod_empty] using lt
      nlinarith [mul_pos zp (sub_pos.mpr bound)]
    · intro h; rw [h]; simp [mass]
  refine ⟨?_,?_,case',?_⟩
  · intro i j; rw [calc',le_div_iff₀ (pos p _)]
    have h:=weak p u (empty_subset (R i∩R j)); simpa [mass] using mul_le_mul_of_nonneg_left h zp.le
  · obtain ⟨i,j,ij,d⟩:=cross; exact ⟨i,j,ij,(case' i j).mpr d⟩
  · intro i j; rw [calc']; field_simp [zp.ne',(pos p _).ne']

/-- **A common gate before all leaves cannot be identified by nonempty-only surveys.**
Use any two positive cohort denominators and two inclusion
tables with rational entries. An independent positive common gate
multiplies every unconditional inclusion and the nonempty probability by the
same factor. Every single and pair reading remains unchanged. Conversely if
two positive cohort denominators and two inclusion systems give equal readings,
all their unconditional entries scale by exactly the ratio of denominators.
This does not identify the gate by pretending the two root routes are disjoint.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse frontiers. The common-gate ambiguity is local. Proved here. -/
theorem gate {I : Type*} (m n : I → ℚ) (Z T : ℚ) (zp : 0 < Z) (tp : 0 < T) :
    (∀ i, m i/Z = n i/T) ↔ ∀ i, n i=(T/Z)*m i := by
  constructor <;> intro h i <;> have t:=h i
  · field_simp [zp.ne',tp.ne'] at t ⊢; linarith
  · field_simp [zp.ne',tp.ne'] at t ⊢; linarith

/-- **Thresholding pairwise shared products recovers each branch clade exposed by two leaves.**
Give a finite laminar family of leaf clades for independent edges of a
rooted parse. The clade being recovered is recorded and contains the two
specified witnesses. Each edge succeeds with probability
strictly between zero and one. A leaf's route consists of the recorded
clades that contain it. For a recorded clade U and an anchor leaf inside it,
a second leaf belongs to U exactly when its shared route product with the
anchor is at most the product on all supersets of U. If some pair in U shares
no strictly smaller clade, its measured shared product gives that threshold.
Thus every exposed clade is read as a row sublevel set without observing an
internal vertex. Multiple unrecorded unary edges on one stem contribute only
their product; no such edge is inferred separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies nested parse yields. The conditional clade threshold is local. Proved here. -/
theorem clade {I : Type*} [DecidableEq I] (H : Finset (Finset I)) (w : Finset I → ℚ)
    (p : ∀ e, 0 < w e) (u : ∀ e, w e < 1)
    (lam : ∀ U ∈ H, ∀ V ∈ H, Disjoint U V ∨ U ⊆ V ∨ V ⊆ U)
    (U : Finset I) (member : U ∈ H) (a b : I) (am : a ∈ U) (bm : b ∈ U)
    (exposed : ∀ V ∈ H, a ∈ V → b ∈ V → U ⊆ V) :
    let R:=fun i => H.filter (fun V => i ∈ V)
    ∀ j,j ∈ U ↔ mass w (R a ∩ R j)≤mass w (R a ∩ R b) := by
  classical
  intro R j; let top:=H.filter (fun V => U⊆V)
  have eq : R a∩R b=top := by
    ext V; simp only [R,top,mem_inter,mem_filter]; constructor
    · rintro ⟨⟨v,av⟩,_,bv⟩; exact ⟨v,exposed V v av bv⟩
    · rintro ⟨v,inc⟩; exact ⟨⟨v,inc am⟩,v,inc bm⟩
  rw [eq]; constructor
  · intro inside; apply weak p u; intro V vm; obtain ⟨vh,inc⟩:=mem_filter.mp vm
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨vh,inc am⟩,mem_filter.mpr ⟨vh,inc inside⟩⟩
  · intro low; by_contra outside
    have below : R a∩R j⊆top := by
      intro V vm; obtain ⟨l,r⟩:=mem_inter.mp vm; obtain ⟨vh,av⟩:=mem_filter.mp l
      have jv:=(mem_filter.mp r).2; apply mem_filter.mpr; refine ⟨vh,?_⟩
      rcases lam U member V vh with dis|uv|vu
      · exact False.elim (Finset.disjoint_left.mp dis am av)
      · exact uv
      · exact False.elim (outside (vu jv))
    have ut : U ∈ top := mem_filter.mpr ⟨member,Subset.rfl⟩
    have not' : U ∉ R a∩R j := fun h => outside (mem_filter.mp (mem_inter.mp h).2).2
    have proper:=Finset.ssubset_iff_subset_ne.mpr ⟨below,fun eq => not' (eq ▸ ut)⟩
    exact (shrink p u proper).not_ge low

/-- **The ratio of consecutive recovered clade products isolates the intervening edge.**
For a recorded clade and its closest strict recorded ancestor, the branches
on the two root paths differ only by the lower clade. The ratio of the two
positive path products therefore gives its edge retention. The top path has
empty product one. A nontrivial contracted stem instead gives its combined
retention; re-splitting that product among unobserved edges is not unique.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies nested binary forks. The edge-ratio interpretation is local. Proved here. -/
theorem edgeRatio {E : Type*} [DecidableEq E] (w : E → ℚ) (p : ∀ e, 0 < w e)
    (P : Finset E) (e : E) (newEdge : e ∉ P) : mass w (insert e P)/mass w P=w e := by
  apply (div_eq_iff (pos p _).ne').mpr; exact prod_insert newEdge

end SurvivorParse
