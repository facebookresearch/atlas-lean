/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Multiplicity of equilibrium loads at an atomic routing tie -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AtomicRouteTieMultiplicity

open Finset

/-- **No profitable single-driver move.** For parallel routes a driver on route $i$ with
load $x_i>0$ pays $c_i(x_i)$; entering another route $j\ne i$ would cost $c_j(x_j+1)$. Weak
inequalities allow an indifferent driver to stay put.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.4, p. 160, introduces atomic routing.
This equilibrium predicate on parallel-route loads is defined here. -/
def NashLoad {I : Type*} (c : I → ℕ → ℝ) (x : I → ℕ) :=
  ∀ i, 0 < x i → ∀ j, j ≠ i → c i (x i) ≤ c j (x j + 1)

/-- **Load vector selected by tied slots.** Given base loads $a_i$ and a finite set $S$ of
routes, put one extra driver on each member of $S$ and keep all other base loads unchanged.
The set indexes routes, not individual drivers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.4, p. 160, considers indivisible drivers.
This tied-slot selection convention is defined here. -/
def selectLoad {I : Type*} [DecidableEq I] (a : I → ℕ) (S : Finset I) (i : I) :=
  a i + (if i ∈ S then 1 else 0)

private theorem other {I : Type*} [Fintype I] (x y : I → ℕ) (mass : (∑ i, x i) = ∑ i, y i)
    (i : I) (more : y i < x i) : ∃ j, x j < y j := by
  by_contra! all; have lt := sum_lt_sum (s := univ) (fun j _ => all j) ⟨i, mem_univ i, more⟩; omega

/-- **All equilibrium loads at a tie cutoff.** On finitely many parallel routes let costs
be strictly increasing in integer load. Fix a level $L$ and base loads $a_i$: when $a_i>0$
the last occupied slot costs strictly less than $L$, and every next slot costs at least $L$.
Let $T$ be the routes whose next slot costs exactly $L$. For any $k≤|T|$ the complete set
of equilibrium loads at demand $\sum_i a_i+k$ is obtained by adding one driver to each
route of an arbitrary $k$-element subset of $T$. These are different load vectors, so the
number of equilibria in load space is $\binom{|T|}{k}$. This is not a count of labeled profiles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §8.4, pp. 160–162, compares a driver's latency
with its unilateral alternatives. The tied-slot characterization and count are proved here. -/
theorem classify {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℕ → ℝ)
    (strict : ∀ i, StrictMono (c i)) (a : I → ℕ) (L : ℝ) (last : ∀ i, 0 < a i → c i (a i) < L)
    (next : ∀ i, L ≤ c i (a i + 1)) (k : ℕ) :
    let T := univ.filter (fun i => c i (a i + 1)=L)
    k ≤ T.card → let loads := (T.powersetCard k).image (selectLoad a)
    (∀ x : I → ℕ, x ∈ loads ↔ NashLoad c x ∧ (∑ i, x i) = (∑ i, a i) + k) ∧
      loads.card = T.card.choose k := by
  classical
  intro T enough loads
  have total (S : Finset I) : (∑ i, selectLoad a S i) = (∑ i, a i) + S.card := by
    simp [selectLoad, sum_add_distrib]
  have bounds (S : Finset I) (sub : S ⊆ T) (i : I) :
      (0 < selectLoad a S i → c i (selectLoad a S i) ≤ L) ∧ L ≤ c i (selectLoad a S i + 1) := by
    by_cases mem : i ∈ S
    · have tied := (mem_filter.mp (sub mem)).2; simp only [selectLoad, ite_eq_left mem]
      exact ⟨fun _ => tied.le, (next i).trans ((strict i).monotone (by omega))⟩
    · simp only [selectLoad, ite_eq_right mem, add_zero]; exact ⟨fun h => (last i h).le, next i⟩
  refine ⟨?_, ?_⟩
  · intro x; constructor
    · rintro hx; obtain ⟨S, hs, rfl⟩ := mem_image.mp hx; obtain ⟨sub, num⟩ := mem_powersetCard.mp hs
      exact ⟨fun i h j _ => ((bounds S sub i).1 h).trans (bounds S sub j).2, by rw [total, num]⟩
    · rintro ⟨eqm, mass⟩; obtain ⟨S, sub, num⟩ := exists_subset_card_eq enough
      let y := selectLoad a S
      have byY (i) : (0 < y i → c i (y i) ≤ L) ∧ L ≤ c i (y i + 1) := bounds S sub i
      have same : (∑ i, x i) = ∑ i, y i := by dsimp [y]; rw [total, num, mass]
      have tight (i) : (0 < x i → c i (x i) ≤ L) ∧ L ≤ c i (x i + 1) := by
        constructor
        · intro pos; by_cases more : y i < x i
          · obtain ⟨j, hj⟩ := other x y same i more
            have ne : j ≠ i := by rintro rfl; omega
            exact (eqm i pos j ne).trans (((strict j).monotone hj).trans ((byY j).1 (by omega)))
          · exact ((strict i).monotone (le_of_not_gt more)).trans ((byY i).1 (by omega))
        · by_cases less : x i < y i
          · obtain ⟨j, hj⟩ := other y x same.symm i less
            have ne : i ≠ j := by rintro rfl; omega
            exact ((byY j).2.trans ((strict j).monotone hj)).trans (eqm j (by omega) i ne)
          · exact (byY i).2.trans ((strict i).monotone (by omega))
      let E := univ.filter (fun i => a i < x i)
      have base (i) : a i ≤ x i := by
        by_contra! h; have z := ((tight i).2.trans ((strict i).monotone h))
        linarith [last i (by omega)]
      have upper (i) : x i ≤ a i + 1 := by
        by_contra! h; have z := (strict i) h; linarith [(next i), (tight i).1 (by omega)]
      have eq : selectLoad a E=x := by
        funext i; have lo := base i; have hi := upper i
        simp only [selectLoad, E, mem_filter, mem_univ, true_and]; split_ifs <;> omega
      refine mem_image.mpr ⟨E, mem_powersetCard.mpr ⟨?_, ?_⟩, eq⟩
      · intro i hi; have gt := (mem_filter.mp hi).2
        have h : x i=a i + 1 := by have := upper i; omega
        exact mem_filter.mpr ⟨mem_univ _, le_antisymm (h ▸ (tight i).1 (by omega)) (next i)⟩
      · have := total E; rw [eq, mass] at this; omega
  · dsimp only [loads]; rw [card_image_of_injective, card_powersetCard]
    intro S R eq; ext i; have h := congrFun eq i
    by_cases s : i ∈ S <;> by_cases r : i ∈ R <;> simp [selectLoad, s, r] at *

end MathlibExt.GameTheory.AtomicRouteTieMultiplicity
