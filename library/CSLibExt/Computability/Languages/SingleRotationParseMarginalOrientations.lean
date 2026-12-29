/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! # Recovering the variable spans of a one-rotation parse survey -/

@[expose] public section
namespace RotationDeck
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Two spans conflict when their endpoints strictly interleave.**
A span uses two ordered boundary indices. Sharing a boundary, nesting and
disjointness are not conflicts. On a full compatible span family, a single
rotation removes one internal span and puts the other diagonal in its place.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. The boundary conflict register is local. Defined here. -/
def crosses (a b : ℕ × ℕ) : Prop :=
  (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ a.1 < b.2 ∧ b.2 < a.2)

private def compatible (X : I → I → Prop) (S : Finset I) := ∀ a ∈ S, ∀ b ∈ S, ¬ X a b
private def turn (S : Finset I) (m : I → I) (a : I) := insert (m a) (S.erase a)

/-- **A rotation menu exchanges exactly one variable span for its crossing mate.**
On the roster of variable spans, $S$ is the finite set present before the
rotation. The mate map is an involution exchanging present and absent spans.
Every mated pair conflicts. The base and every result of replacing one
present span by its mate must be compatible for the supplied conflict
relation. Fixed spans shared by all outcomes are not part of this roster.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary forks. The single-exchange menu is local. Defined here. -/
def menu (X : I → I → Prop) (S : Finset I) (m : I → I) :=
  Function.Involutive m ∧ (∀ i, m i ∈ S ↔ i ∉ S) ∧ (∀ i, X i (m i)) ∧
    (∀ a ∈ S, ∀ b ∈ S, ¬ X a b) ∧
    ∀ a ∈ S, ∀ i ∈ insert (m a) (S.erase a), ∀ j ∈ insert (m a) (S.erase a), ¬ X i j

/-- **The marginal of a named span adds its weights across the rotated outputs containing it.**
A finite base set supplies the possible rotations. Rotating $a$ removes
$a$ and inserts $m(a)$. Each carries a rational weight $q(a)$; with unit
total and nonnegative weights this is the probability of seeing the named
span. No full rotated tree or joint occurrence table is reported.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse spans. The marginal survey is local. Defined here. -/
def reading (S : Finset I) (m : I → I) (q : I → ℚ) (j : I) :=
  ∑ a ∈ S, if j ∈ insert (m a) (S.erase a) then q a else 0

private theorem leaves {X : I → I → Prop} {S : Finset I} {m : I → I}
    (l : menu X S m) (a : I) (ha : a ∈ S) (b : I) (conf : X a b) : b = m a := by
  obtain ⟨inv, side,_, base, rotOK⟩:=l
  by_cases hb : b ∈ S
  · exact (base a ha b hb conf).elim
  · have mb := (side b).mpr hb
    by_contra ne
    have neq : a ≠ m b := by intro e; apply ne; rw [e, inv]
    have aa : a ∈ turn S m (m b) := mem_insert_of_mem (mem_erase.mpr ⟨neq, ha⟩)
    have bb : b ∈ turn S m (m b) := by unfold turn; rw [inv]; exact mem_insert_self _ _
    exact rotOK _ mb a aa b bb conf

private theorem fromLeaves {X : I → I → Prop} {S : Finset I} {m : I → I}
    (sym : ∀ {i j}, X i j → X j i) (irr : ∀ a, ¬ X a a) (inv : Function.Involutive m)
    (side : ∀ i, m i ∈ S ↔ i ∉ S) (edge : ∀ i, X i (m i))
    (leaf : ∀ a ∈ S, ∀ b, X a b → b = m a) : menu X S m := by
  have base : compatible X S := by
    intro a ha b hb eq; have e:=leaf a ha b eq; exact ((side a).mp (e ▸ hb)) ha
  refine ⟨inv, side, edge, base,?_⟩; intro a ha i hi j hj bad
  rw [mem_insert] at hi hj
  rcases hi with rfl|hi <;> rcases hj with rfl|hj
  · exact irr _ bad
  · obtain ⟨ne, hj⟩:=mem_erase.mp hj; have e:=leaf _ hj _ (sym bad)
    exact ne (inv.injective e).symm
  · obtain ⟨ne, hi⟩:=mem_erase.mp hi; have e:=leaf _ hi _ bad
    exact ne (inv.injective e).symm
  · exact base _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2 bad

private theorem law {X : I → I → Prop} {S : Finset I} {m : I → I} (l : menu X S m)
    (q : I → ℚ) (normal : ∑ a ∈ S, q a = 1) (i : I) :
    reading S m q i = if i ∈ S then 1 - q i else q (m i) := by
  obtain ⟨inv, side,_,_,_⟩:=l
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]; unfold reading
    rw [←sum_filter]; have eq : S.filter (fun a => i ∈ insert (m a) (S.erase a)) = S.erase i := by
      ext a; by_cases ha : a ∈ S
      · have ni : i ≠ m a := fun e => (side a).mp (e ▸ hi) ha
        simp [hi, ha, ni, ne_comm]
      · simp [ha]
    rw [eq]; have t:=sum_erase_add S q hi; linarith only [t, normal]
  · rw [ite_eq_right hi]; unfold reading
    rw [sum_eq_single_of_mem (m i) ((side i).mpr hi)]
    · simp [inv i]
    · intro a _ ne; have ni : i ≠ m a := by intro e; apply ne; rw [e, inv]
      simp [hi, ni]

private theorem mates {X : I → I → Prop} {S T : Finset I} {m M : I → I}
    (a : menu X S m) (b : menu X T M) : M = m := by
  have atBase i (hi : i ∈ S) : M i = m i := leaves a i hi _ (b.2.2.1 i)
  funext i; by_cases hi : i ∈ S
  · exact atBase _ hi
  · have e:=atBase (m i) ((a.2.1 i).mpr hi); rw [a.1] at e
    exact (congrArg M e).symm.trans (b.1 (m i))

/-- **Only isolated crossing pairs may reverse roles without changing the clade marginals.**
Take a finite base menu for a symmetric irreflexive conflict relation and a
strictly positive unit-total rotation law. Every observed variable marginal
is strictly between zero and one. A rival finite base and mate map have
some positive unit-total law with exactly the same readings if and only if
the mate map is unchanged, the rival selects one end of every pair, and
each newly selected span conflicts only with its old mate. Finally the sum
of the missing marginal masses over the rival base must be one. These
conditions suffice for actual compatible one-exchange outputs, not just for
complementary numbers in the survey.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parses. The marginal inverse is local. Proved here. -/
theorem orientations (X : I → I → Prop) (sym : ∀ {i j}, X i j → X j i) (irr : ∀ i, ¬ X i i)
    (S T : Finset I) (m M : I → I) (start : menu X S m) (q : I → ℚ)
    (total : ∑ i ∈ S, q i = 1) (interior : ∀ i, 0 < reading S m q i ∧ reading S m q i < 1) :
    let v := reading S m q
    (menu X T M ∧ ∃ Q : I → ℚ, (∀ i ∈ T, 0 < Q i) ∧ (∑ i ∈ T, Q i) = 1 ∧ reading T M Q = v) ↔
    M = m ∧ (∀ i, m i ∈ T ↔ i ∉ T) ∧
      (∀ a ∈ T, a ∉ S → ∀ b, X a b → b = m a) ∧ (∑ a ∈ T, (1 - v a)) = 1 := by
  intro v
  have dual i : v (m i) = 1 - v i := by
    dsimp only [v]; rw [law start q total (m i), law start q total i, start.1 i]
    by_cases h : i ∈ S <;> simp [start.2.1, h]
  constructor
  · rintro ⟨rival, Q,_, normal, equal⟩; obtain rfl := mates start rival
    refine ⟨rfl, rival.2.1, fun a ha _ b h => leaves rival a ha b h,?_⟩
    rw [←normal]; apply sum_congr rfl; intro a ha
    have line:=law rival Q normal a; rw [equal, ite_eq_left ha] at line; linarith
  · rintro ⟨rfl, side, changed, normal⟩
    have l := fromLeaves (X := X) sym irr start.1 side start.2.2.1 (by
      intro a ha b h; by_cases old : a ∈ S
      · exact leaves start a old b h
      · exact changed a ha old b h)
    refine ⟨l, fun i => 1 - v i, fun i _ => sub_pos.mpr (interior i).2, normal,?_⟩
    funext i; rw [law l _ normal]; split_ifs
    · ring
    · rw [dual]; ring


/-- **At most two old spans can change roles, and two changes exhaust the active rotation menu.**
Use a finite base and rival of one-rotation span families on the same variable
roster, with a symmetric irreflexive conflict relation. Both sets have
unit-total rotation laws, the rival weights on its base are positive, and the
common marginals are strictly interior. If just one base span changes to its
mate then that span's marginal is exactly one half. If two change, no other
rotation was active. These restrictions apply even when many crossing pairs
are isolated in the incompatibility graph.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary forks. The normalized ambiguity bound is local. Proved here. -/
theorem switches (X : I → I → Prop) (sym : ∀ {i j}, X i j → X j i) (irr : ∀ i, ¬ X i i)
    (S T : Finset I) (m M : I → I) (start : menu X S m) (rival : menu X T M) (q Q : I → ℚ)
    (total : ∑ i ∈ S, q i = 1) (normal : ∑ i ∈ T, Q i = 1) (pos : ∀ i ∈ T, 0 < Q i)
    (interior : ∀ i, 0 < reading S m q i ∧ reading S m q i < 1)
    (eq : reading T M Q = reading S m q) :
    (S \ T).card ≤ 2 ∧ ((S \ T).card=2 → S \ T=S) ∧
      ∀ i, S \ T={i} → reading S m q i=1/2 := by
  classical
  let v:=reading S m q; let w:=fun i => 1-v i
  obtain ⟨_,side,_,normT⟩:=(orientations X sym irr S T m M start q total interior).mp
    ⟨rival,Q,pos,normal,eq⟩
  have ws : ∀ i ∈ S, w i=q i := by
    intro i h; dsimp only [w,v]; rw [law start q total,ite_eq_left h]; ring
  let D := S \ T
  have normS : (∑ i ∈ S,w i)=1 := (sum_congr rfl ws).trans total
  have dual i (h : i ∈ S) : w (m i)=v i := by
    dsimp only [w,v]; rw [law start q total,law start q total,start.1,ite_eq_left h,
      ite_eq_right (fun e => (start.2.1 i).mp e h)]
  have images : D.image m=T \ S := by
    ext i; simp only [mem_image,mem_sdiff]; constructor
    · rintro ⟨a,ha,rfl⟩; obtain ⟨hs,ht⟩:=mem_sdiff.mp ha
      exact ⟨(side a).mpr ht,fun he => (start.2.1 a).mp he hs⟩
    · rintro ⟨ht,hs⟩; exact ⟨m i,mem_sdiff.mpr ⟨(start.2.1 i).mpr hs,fun h => (side i).mp h ht⟩,
        start.1 _⟩
  have part (A B : Finset I) : (∑ i ∈ A \ B, w i)+(∑ i ∈ A ∩ B, w i)=∑ i ∈ A, w i := by
    rw [←sum_union (disjoint_left.mpr (fun i hi hk => (mem_sdiff.mp hi).2 (mem_inter.mp hk).2)),
      show (A \ B) ∪ A ∩ B=A by ext; simp]
  have a:=part S T; have b:=part T S
  rw [←images,sum_image start.1.injective.injOn,inter_comm T S] at b
  have db : (∑ i ∈ D,w (m i))=∑ i ∈ D,v i := sum_congr rfl (fun i hi => dual i (mem_sdiff.mp hi).1)
  rw [db] at b; change (∑ i ∈ D,w i)+_= _ at a
  have spend : (∑ i ∈ D,w i)=∑ i ∈ D,v i := by linarith only [a,b,normS,normT]
  have card : (D.card : ℚ)=2*(∑ i ∈ D,w i) := by
    have ew : (∑ i ∈ D,w i)=(D.card : ℚ)-(∑ i ∈ D,v i) := by
      simp [w,sum_sub_distrib]
    linarith only [spend,ew]
  have fee i : 0 < w i := sub_pos.mpr (interior i).2
  have lim : (∑ i ∈ D,w i) ≤ 1 := normS ▸ sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun i _ _ => (fee i).le)
  refine ⟨by change D.card ≤ 2; exact_mod_cast (show (D.card : ℚ) ≤ 2 by linarith),?_,?_⟩
  · intro two; change D.card = 2 at two
    have spent : (∑ i ∈ D, w i) = 1 := by rw [two] at card; norm_num at card; linarith
    apply Subset.antisymm sdiff_subset; intro i hi; by_contra ne
    have cm : i ∈ S ∩ T := mem_inter.mpr ⟨hi,by by_contra no; exact ne (mem_sdiff.mpr ⟨hi,no⟩)⟩
    have lb:=single_le_sum (f:=w) (fun k _ => (fee k).le) cm
    linarith only [lb,fee i,a,normS,spent]
  · intro i only; change D={i} at only; rw [only] at spend; simp only [sum_singleton] at spend
    change 1-v i=v i at spend; change v i=1/2; linarith

end RotationDeck
