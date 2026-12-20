/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OptimalUniversalCollisionFloor
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# Independent uniform refinement of a finite seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares
public-seed joint laws with a product law. The exact gcd criterion is for deterministic recycling
after disclosure from a fixed uniform source and is derived here.

The largest alphabet is an integer number of output symbols, not necessarily a power of two: to
extract fixed-length fair bits, the number of symbols must be a power of two dividing the gcd.
-/

@[expose] public section
namespace MathlibExt.Probability.IndependentUniformFiberRefinement
open Finset
variable {S Y : Type*} [Fintype S] [Fintype Y] [DecidableEq Y]

/-- **Number of seeds with a given label.** For a map `f` on a finite seed space and a label
`y`, `size f y` is the number of seeds `s` with `f s = y`. It is zero for a label outside the
image of `f`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan discusses
uniform random bits and joint statistical distance. These fibers model a disclosed function of a
uniform seed. -/
abbrev size (f : S → Y) (y : Y) := OptimalUniversalCollisionFloor.count f y

open Classical in
/-- **Recoverable uniform alphabet sizes.** Let the seed space `S` and the label space `Y` be
finite, `f : S → Y`, and `m` a positive integer. There exists a single map `u : S → Fin m` that
splits the seeds of every label into `m` equal parts (for every label `y` and every `j`,
`m` times the number of seeds `s` with `f s = y` and `u s = j` is `size f y`) iff `m` divides the
gcd of all the `size f y`. An empty seed space and unused labels are allowed. When the seed space
is nonempty and the seed is sampled uniformly, the condition on `u` says that, given any label of
positive probability, `u` of the seed is uniform on `Fin m`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Definition 6.16 tests
a joint law against its public marginal times uniform. This exact fiber-divisibility criterion
for deterministic recycling is derived here. -/
theorem criterion (f : S → Y) (m : ℕ) (pos : 0 < m) :
    (∃ u : S → Fin m, ∀ y j, m*#{s | f s=y ∧ u s=j}=size f y) ↔
      m ∣ univ.gcd (size f) := by
  classical
  constructor
  · rintro ⟨u,h⟩; apply Finset.dvd_gcd; intro y _; exact ⟨_,(h y ⟨0,pos⟩).symm⟩
  · intro div
    have each y : m ∣ size f y := div.trans (gcd_dvd (mem_univ y))
    choose k eq using each
    let fiber := fun y ↦ {s : S // f s=y}
    have sz y : Fintype.card (fiber y) = m*k y := by
      simpa [fiber, Fintype.card_subtype, size, OptimalUniversalCollisionFloor.count] using eq y
    let code (y : Y) : fiber y ≃ Fin m × Fin (k y) :=
      (Fintype.equivFinOfCardEq (sz y)).trans finProdFinEquiv.symm
    let u := fun s : S ↦ ((code (f s)) ⟨s,rfl⟩).1
    have localEq (y : Y) (s : fiber y) : u s.val = (code y s).1 := by
      rcases s with ⟨s,rfl⟩; rfl
    refine ⟨u,?_⟩; intro y j
    let T := univ.filter (fun s : S ↦ f s=y ∧ u s=j)
    have bij : T ≃ Fin (k y) := {
      toFun := fun a ↦ (code y ⟨a.val,(mem_filter.mp a.property).2.1⟩).2
      invFun := fun b ↦ ⟨((code y).symm (j,b)).val,mem_filter.mpr ⟨mem_univ _,
        ((code y).symm (j,b)).property,by rw [localEq,(code y).apply_symm_apply]⟩⟩
      left_inv := fun a ↦ by
        apply Subtype.ext; let v : fiber y := ⟨a.val,(mem_filter.mp a.property).2.1⟩
        have first : (code y v).1=j := (localEq y v).symm.trans (mem_filter.mp a.property).2.2
        have pair : (j,(code y v).2)=code y v := Prod.ext first.symm rfl
        change ((code y).symm (j,(code y v).2)).val=v.val; rw [pair,Equiv.symm_apply_apply]
      right_inv := fun b ↦ by
        change (code y ((code y).symm (j,b))).2=b; rw [Equiv.apply_symm_apply] }
    have count : T.card=k y := by simpa using Fintype.card_congr bij
    change m*T.card=size f y; rw [count,eq]

/-- **The maximal feasible alphabet is attained.** Let `S` be finite and nonempty, `Y` finite,
`f : S → Y`, and `d` the gcd of all the `size f y`. Then `d` is positive, even with unused labels;
some map `u : S → Fin d`, a deterministic function of the seed, splits the seeds of every label
into `d` equal parts; and every positive `m` for which some `u : S → Fin m` splits the seeds of
every label into `m` equal parts satisfies `m ≤ d`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan measures
randomness in bits. This exact alphabet-size extremum is derived for the conditional recycling
problem. -/
theorem maximum [Nonempty S] (f : S → Y) :
    let d := univ.gcd (size f)
    0 < d ∧ (∃ u : S → Fin d, ∀ y j,d*#{s | f s=y ∧ u s=j}=size f y) ∧
      ∀ m : ℕ, 0 < m → (∃ u : S → Fin m, ∀ y j,m*#{s | f s=y ∧ u s=j}=size f y) → m ≤ d := by
  classical
  intro d
  have pos : 0 < d := by
    obtain ⟨s⟩ := ‹Nonempty S›
    have hz : 0 < size f (f s) := card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have dv : d ∣ size f (f s) := gcd_dvd (mem_univ _)
    by_contra! h; have z : d=0 := by omega
    rw [z,zero_dvd_iff] at dv; omega
  exact ⟨pos,(criterion f d pos).mpr dvd_rfl,
    fun m hm h ↦ Nat.le_of_dvd pos ((criterion f m hm).mp h)⟩

end MathlibExt.Probability.IndependentUniformFiberRefinement
