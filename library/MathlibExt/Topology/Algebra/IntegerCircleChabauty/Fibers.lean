/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Arithmetic
public import MathlibExt.Topology.Algebra.IntegerCircleChabauty.Continuity
import Mathlib.Tactic

/-!
# Cluster fibers of actual subgroup operations
-/

public noncomputable section

open Set Function Filter Topology
open scoped OnePoint Topology
namespace Topology.IntegerCircleChabauty

local notation "L" => OnePoint ℕ
open MathlibExt.Topology.ChabautySpaceConnectedRealSubgroupKourovka8Problem61Wanted
local notation "S(" A ")" =>
  {H : Subgroup (Multiplicative A) // IsClosed (H : Set (Multiplicative A))}
attribute [local instance] chabautyTopology

variable {Y : Type*} [TopologicalSpace Y]

@[expose]
def positiveGraph (j : ℕ → Y) (f : Y × Y → Y) : Set ((Y × Y) × Y) :=
  {p | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = ((j a, j b), f (j a, j b))}

lemma transfer_graph (e : L ≃ₜ Y) (j : ℕ → Y) (read : ∀ n, e (label n) = j n)
    (op : ℕ → ℕ → ℕ) (f : Y × Y → Y) (eq : ∀ a b, f (j a, j b) = j (op a b)) (a b c : ℕ) :
    ((j a, j b), j c) ∈ closure (positiveGraph j f) ↔
      ((label a, label b), label c) ∈ closure (finiteGraph op) := by
  let E := (e.prodCongr e).prodCongr e
  have image : E '' finiteGraph op = positiveGraph j f := by
    ext p; constructor
    · rintro ⟨_, ⟨m, n, hm, hn, rfl⟩, rfl⟩; refine ⟨m, n, hm, hn, ?_⟩
      change ((e (label m), e (label n)), e (label (op m n))) = _; simp only [read, eq]
    · rintro ⟨m, n, hm, hn, rfl⟩; refine ⟨_, ⟨m, n, hm, hn, rfl⟩, ?_⟩
      change ((e (label m), e (label n)), e (label (op m n))) = _; simp only [read, eq]
  rw [← image, ← E.image_closure]
  have point : E ((label a, label b), label c) = ((j a, j b), j c) :=
    Prod.ext (Prod.ext (read a) (read b)) (read c)
  rw [← point]; exact E.injective.mem_set_image

lemma full_graph_eq (j : ℕ → Y) (sur : Surjective j) (f : Y × Y → Y)
    (hit : ∀ a b, ((j a, j b), f (j a, j b)) ∈ closure (positiveGraph j f)) :
    closure (range fun p : Y × Y => (p, f p)) = closure (positiveGraph j f) := by
  apply le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨⟨P, Q⟩, rfl⟩; obtain ⟨a, rfl⟩ := sur P; obtain ⟨b, rfl⟩ := sur Q; exact hit a b
  · rintro _ ⟨a, b, _, _, rfl⟩; exact mem_range_self _

lemma transfer_at (e : L ≃ₜ Y) (j : ℕ → Y) (read : ∀ n, e (label n) = j n)
    (op : ℕ → ℕ → ℕ) (f : Y × Y → Y) (eq : ∀ a b, f (j a, j b) = j (op a b)) (a b : ℕ) :
    ContinuousAt f (j a, j b) ↔ ContinuousAt (codeOp op) (label a, label b) := by
  let E := e.prodCongr e
  have funEq : f ∘ E = e ∘ codeOp op := by
    funext ⟨p, q⟩; obtain ⟨i, rfl⟩ := label.surjective p; obtain ⟨k, rfl⟩ := label.surjective q
    change f (e (label i), e (label k)) = e (codeOp op (label i, label k))
    simp only [read, eq, code_read]
  have H := E.comp_continuousAt_iff' f (label a, label b)
  rw [funEq, e.comp_continuousAt_iff] at H
  have point : E (label a, label b) = (j a, j b) := Prod.ext (read a) (read b)
  rwa [point, iff_comm] at H

private lemma own_value (a b : ℕ) : permitted a b (a.gcd b) := by
  by_cases x : a = 0 <;> by_cases y : b = 0 <;> simp [permitted, x, y]

lemma integer_gcd (a b c : ℕ) : ((multiples a, multiples b), multiples c) ∈
    closure (positiveGraph multiples intJoin) ↔ permitted a b c :=
  (transfer_graph integerChart multiples integer_read _ intJoin int_join ..).trans (gcd_fibers ..).1

lemma circle_gcd (a b c : ℕ) : ((roots a, roots b), roots c) ∈
    closure (positiveGraph roots circleMeet) ↔ permitted a b c :=
  (transfer_graph circleChart roots circle_read _ circleMeet circle_meet ..).trans (gcd_fibers ..).1

/-- **Integer sums and circle intersections have the same full divisor-valued cluster fibers.**
Give the closed subgroups of $\mathbb Z$ and of the circle the Chabauty topology, and pairs and
triples of them the product topology. Label $n>0$ by $n\mathbb Z$ and by the $n$-torsion of the
circle; label zero by the zero integer subgroup and the whole circle. For integer sum and circle
intersection, allowing positive inputs alone gives the same graph closure as allowing all
inputs. Over two positive labels the only limiting output is the gcd; over one zero and one
positive label it is any positive divisor of the positive label. Over two zero labels every
subgroup on the respective side is a limiting output.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, only for the identification of $\mathbb R/\mathbb Z$ with the
multiplicative unit circle. The statement, written for $\mathbb R/\mathbb Z$, is derived here. -/
theorem closure_fibers :
    closure (range fun p => (p, intJoin p)) = closure (positiveGraph multiples intJoin) ∧
    closure (range fun p => (p, circleMeet p)) = closure (positiveGraph roots circleMeet) ∧
    ∀ a b c : ℕ,
      (((multiples a, multiples b), multiples c) ∈ closure (positiveGraph multiples intJoin) ↔
        permitted a b c) ∧
      (((roots a, roots b), roots c) ∈ closure (positiveGraph roots circleMeet) ↔
        permitted a b c) := by
  refine ⟨full_graph_eq _ integer_labels.surjective _ ?_,
    full_graph_eq _ circle_labels.surjective _ ?_,
    fun a b c => ⟨integer_gcd .., circle_gcd ..⟩⟩
  · intro a b; rw [int_join]; exact (integer_gcd ..).mpr (own_value ..)
  · intro a b; rw [circle_meet]; exact (circle_gcd ..).mpr (own_value ..)

lemma lcm_fibers (a b c : ℕ) :
    (((multiples a, multiples b), multiples c) ∈ closure (positiveGraph multiples intMeet) ↔
      c = a.lcm b) ∧
    (((roots a, roots b), roots c) ∈ closure (positiveGraph roots circleJoin) ↔ c = a.lcm b) :=
  ⟨(transfer_graph integerChart _ integer_read _ intMeet int_meet ..).trans (lcm_graph.2 ..),
    (transfer_graph circleChart _ circle_read _ circleJoin circle_join ..).trans (lcm_graph.2 ..)⟩

/-- **Continuity of integer and circle subgroup operations at all label pairs.**
Give the closed subgroups of $\mathbb Z$ and of the circle the Chabauty topology, and pairs of
them the product topology. Label $n>0$ denotes $n\mathbb Z$ and the $n$-torsion subgroup of
the circle, so label one denotes $\mathbb Z$ itself and the trivial circle subgroup.
Integer subgroup intersection and circle closed join are continuous everywhere. Integer sum
and circle intersection are continuous at a marked pair exactly when both labels are positive
or one of them is one. Label zero denotes the zero integer subgroup or the full circle.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′3x, 28.Qx, printed p. 153, only for the identification of $\mathbb R/\mathbb Z$ with the
multiplicative unit circle. The statement, written for $\mathbb R/\mathbb Z$, is derived here. -/
theorem subgroup_loci : Continuous intMeet ∧ Continuous circleJoin ∧ ∀ a b : ℕ,
    (ContinuousAt intJoin (multiples a, multiples b) ↔ (0 < a ∧ 0 < b) ∨ a = 1 ∨ b = 1) ∧
    (ContinuousAt circleMeet (roots a, roots b) ↔ (0 < a ∧ 0 < b) ∨ a = 1 ∨ b = 1) := by
  refine ⟨continuous_iff_continuousAt.mpr ?_, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · rintro ⟨p, q⟩; obtain ⟨a, rfl⟩ := integer_labels.surjective p
    obtain ⟨b, rfl⟩ := integer_labels.surjective q
    exact (transfer_at integerChart _ integer_read _ intMeet int_meet a b).mpr lcm_cont.continuousAt
  · rintro ⟨p, q⟩; obtain ⟨a, rfl⟩ := circle_labels.surjective p
    obtain ⟨b, rfl⟩ := circle_labels.surjective q
    exact (transfer_at circleChart _ circle_read _ circleJoin circle_join a b).mpr
      lcm_cont.continuousAt
  · exact fun a b =>
      ⟨(transfer_at integerChart _ integer_read _ intJoin int_join a b).trans (gcd_locus ..),
      (transfer_at circleChart _ circle_read _ circleMeet circle_meet a b).trans (gcd_locus ..)⟩

end Topology.IntegerCircleChabauty
