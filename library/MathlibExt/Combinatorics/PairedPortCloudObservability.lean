/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Cloud projections with indistinguishable port pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, Definition 4.34, zig-zag steps, pp. 110–113. Vadhan defines a local-outer-local walk on
labeled ports. The paired-destination observation model and the symmetry-restricted ambiguity are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedPortCloudObservability
open Finset Relation

/-- **Cloud transition mass when two departure ports enter the same cloud.**
After the first local choice the two relevant departure ports land at possibly different
arrival ports in that cloud. The final local step can change the port, but not the cloud.
The two arrival-port mass profiles here need not agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, Definition 4.34, zig-zag steps, pp. 110–113. Vadhan defines the three zig-zag substeps. The
cloud-only marginal for a paired departure is defined here. -/
def cloud {I J : Type*} [Fintype J] (H : I → I → ℝ) (U V : J → ℝ) (i a b : I) :=
  ∑ j,(H i a*U j+H i b*V j)

/-- **Connected paired departures leave at most one checkerboard in a symmetric port walk.**
Assume symmetric inner transition weights and a family of observed pairs
reachable from one root. Each pair sum is read after terminal probability profiles of mass
one. If the pair graph has no two-coloring, equality forces identical tables. With a
supplied sign coloring, every indistinguishable symmetric difference is one constant times
the product of the two port colors, and all such differences are invisible to every read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, Definition 4.34, zig-zag steps, pp. 110–113. Vadhan keeps both port and outer vertex in the
zig-zag product. The cloud-only ambiguity for pair observations and symmetric inner tables is
proved here. -/
theorem fibers {I J : Type*} [Fintype J] (E : I → I → Prop) (o : I)
    (reach : ∀ j, ReflTransGen E o j) (H K : I → I → ℝ) (h : ∀ i j, H i j = H j i)
    (k : ∀ i j, K i j = K j i) (U V : J → ℝ) (u : (∑ j, U j) = 1) (v : (∑ j, V j) = 1) :
    let agree := ∀ i a b,E a b → cloud H U V i a b=cloud K U V i a b
    let delta := fun i j ↦ H i j-K i j
    let color := fun (s : I → ℝ) ↦ s o=1 ∧ (∀ i,s i=1 ∨ s i= -1) ∧ ∀ a b,E a b → s b= -s a
    (¬(∃ s,color s) → (agree ↔ H=K)) ∧
      ∀ s,color s → (agree ↔ ∃ c : ℝ,∀ i j,delta i j=c*s i*s j) := by
  classical
  intro agree delta color
  have obs : agree ↔ ∀ i a b,E a b → delta i b= -delta i a := by
    dsimp only [agree,cloud,delta]; simp_rw [sum_add_distrib,← mul_sum,u,v,mul_one]
    constructor <;> intro e i a b ab <;> have w := e i a b ab <;> linarith only [w]
  have sym i j : delta i j=delta j i := by dsimp only [delta]; rw [h i j,k i j]
  have prop (r : I → ℝ) (flip : ∀ a b,E a b → r b= -r a) j : r j=r o ∨ r j= -r o := by
    induction reach j with
    | refl => exact Or.inl rfl
    | tail path ab ih => rw [flip _ _ ab]; rcases ih with x|x <;> simp [x]
  constructor
  · intro no; constructor
    · intro eq; funext i j; have flip := obs.mp eq i
      have zero : delta i o=0 := by
        by_contra nz; apply no; use fun a ↦ delta i a/delta i o
        refine ⟨div_self nz,?_,?_⟩
        · intro a; change delta i a/delta i o=1 ∨ delta i a/delta i o= -1
          rcases prop _ flip a with e|e
          · rw [e,div_self nz]; exact Or.inl rfl
          · rw [e,neg_div,div_self nz]; exact Or.inr rfl
        · intro a b ab; change delta i b/delta i o= -(delta i a/delta i o)
          rw [flip a b ab,neg_div]
      rcases prop _ flip j with e|e <;> rw [zero] at e <;> exact sub_eq_zero.mp (by simpa using e)
    · rintro rfl; intro i a b _; rfl
  · intro s col; constructor
    · intro eq; have flip := obs.mp eq
      have row i j : delta i j=delta i o*s j := by
        induction reach j with
        | refl => rw [col.1,mul_one]
        | tail path ab ih => rw [flip _ _ _ ab,col.2.2 _ _ ab,ih,mul_neg]
      refine ⟨delta o o,?_⟩; intro i j; rw [row i j,sym i o,row o i]
    · rintro ⟨c,form⟩; apply obs.mpr; intro i a b ab; rw [form,form,col.2.2 a b ab,mul_neg]

end MathlibExt.Combinatorics.PairedPortCloudObservability
