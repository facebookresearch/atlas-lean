/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Return positions of a first hash-orbit repeat

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static table example, pp. 66–67. Vadhan analyzes
collisions between fixed keys. This enumeration concerns an adaptive orbit of a uniform full
table, not a merely pairwise independent family.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RandomMapFirstRepeatFibers
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Specify one first-repeat orbit.** An injective prefix lists $r+1$ distinct vertices
$v_0, \ldots, v_r$. The map $f$ follows it when $f(v_i) = v_{i+1}$ for $0 \le i < r$ and
$f(v_r) = v_j$ for the given index $0 \le j \le r$. For $r = 0$ this says that $v_0$ is a fixed
point of $f$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static table example, pp. 66–67. The source considers
random functions for static hashing. This event concerns a trajectory discovered by repeatedly
applying one fixed function. -/
def follows {r : ℕ} (v : Fin (r + 1) ↪ A) (j : Fin (r + 1)) (f : A → A) :=
  (∀ i : Fin r,f (v i.castSucc)=v i.succ) ∧ f (v (Fin.last r))=v j

open Classical in
/-- **Count maps giving the prescribed return.** For a finite address space and an
injective orbit prefix of length $r+1$, every choice of the earlier index hit next has the
same number of realizing full tables: all addresses outside the prefix are free. These
classes are disjoint. In particular, conditional on this distinct prefix and on returning
into it at the next step, the return position is uniform. This is not a claim that distinct
steps along the entire orbit can use independent fresh outputs after a repeat.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static table example, pp. 66–67. Vadhan bounds
collisions for a static set. The enumeration here conditions on the ordered sequence of
adaptively visited addresses of a uniform full map. -/
theorem fiber {r : ℕ} (v : Fin (r + 1) ↪ A) (j : Fin (r + 1)) :
    let C := univ.filter (follows v j)
    C.card=(Fintype.card A)^(Fintype.card A-(r + 1)) ∧
      ∀ k, k ≠ j → Disjoint C (univ.filter (follows v k)) := by
  classical
  intro C
  let U := univ.image v
  let next : Fin (r + 1) → A := fun i ↦
    Fin.lastCases (motive := fun _ ↦ A) (v j) (fun k : Fin r ↦ v k.succ) i
  let addr := fun a : A ↦ if h : ∃ i,v i=a then {next h.choose} else (univ : Finset A)
  have specified i : addr (v i)={next i} := by
    dsimp [addr]; rw [dite_eq_left (show ∃ t,v t=v i from ⟨i,rfl⟩)]
    congr 2; exact v.injective (Classical.choose_spec (show ∃ t,v t=v i from ⟨i,rfl⟩))
  have outside a (h : a ∉ U) : addr a=univ := by
    have no : ¬∃ i,v i=a := fun ⟨i,e⟩ ↦ h (mem_image.mpr ⟨i,mem_univ _,e⟩)
    exact dite_eq_right no
  have eq : C=Fintype.piFinset addr := by
    ext f; simp only [C,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨steps,last⟩ a; by_cases ha : a ∈ U
      · obtain ⟨i,_,rfl⟩ := mem_image.mp ha; rw [specified,mem_singleton]
        induction i using Fin.lastCases with
        | last => simpa [next] using last
        | cast i => simpa [next] using steps i
      · rw [outside a ha]; exact mem_univ _
    · intro h; constructor
      · intro i; have m := h (v i.castSucc); rw [specified,mem_singleton] at m; simpa [next] using m
      · have m := h (v (Fin.last r)); rw [specified,mem_singleton] at m; simpa [next] using m
  constructor
  · rw [eq,Fintype.card_piFinset,← prod_mul_prod_compl U]
    have one : (∏ a ∈ U,(addr a).card)=1 := by
      apply prod_eq_one; intro a ha; obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      rw [specified,card_singleton]
    rw [one,one_mul,prod_congr rfl (fun a ha ↦ congrArg Finset.card (outside a (mem_compl.mp ha))),
      prod_const]
    simp [card_compl,U,card_image_of_injective _ v.injective]
  · intro k ne; apply disjoint_left.mpr; intro f hf hg
    have a := (mem_filter.mp hf).2.2; have b := (mem_filter.mp hg).2.2
    exact ne (v.injective (b.symm.trans a))

end MathlibExt.Combinatorics.RandomMapFirstRepeatFibers
