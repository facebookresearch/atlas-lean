/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! # Indivisible Nash settlements with common unit values -/

@[expose] public section
namespace MathlibExt.GameTheory.SharedUnitSettlements
open Finset

/-- **Product of gains for a settlement of common goods.** The parties already have
nonnegative integral gains $a,b$ above disagreement. Each of $n$ further distinct goods
adds one unit to the gain of whichever party gets it. If the first receives $k$ goods,
with $0≤k≤n$, the Nash product is $(a+k)(b+n-k)$. There are no payments and no goods
are left unassigned. Values outside this feasible range are not compared.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, uses the product
of gains above disagreement. The unit-good objective is defined here. -/
def product (a b n k : ℕ) := (a + k) * (b + (n - k))

private theorem cert (a b n k : ℕ) (kn : k ≤ n) : (∀ j ≤ n, product a b n j ≤ product a b n k) ↔
    (0<k → a + 2 * k ≤ b + n + 1) ∧ (k<n → b + n ≤ a + 2 * k + 1) := by
  let P := fun j : ℕ => ((a:ℤ) + j) * ((b:ℤ) + n - j)
  have cast (j) (hj : j ≤ n) : (product a b n j : ℤ)=P j := by
    dsimp [product, P]; push_cast [Int.ofNat_sub hj]; ring
  have eq j : P k - P j=((k:ℤ) - j) * ((b:ℤ) + n - a - k - j) := by dsimp [P]; ring
  constructor
  · intro h; constructor
    · intro pos; have H := h (k - 1) (by omega); zify at H
      rw [cast _ (by omega), cast _ kn] at H
      have e := eq (k - 1); rw [Int.ofNat_sub (by omega : 1≤k)] at e
      norm_num at e; zify; nlinarith
    · intro less; have H := h (k + 1) (by omega); zify at H
      rw [cast _ (by omega), cast _ kn] at H
      have e := eq (k + 1); push_cast at e; nlinarith
  · rintro ⟨l, r⟩ j jn; apply Int.ofNat_le.mp; rw [cast _ jn, cast _ kn]
    apply sub_nonneg.mp; rw [eq]; rcases lt_trichotomy j k with small|rfl|big
    · exact mul_nonneg (by omega) (by have := l (by omega); omega)
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by have := r (by omega); omega)

open scoped Classical in
/-- **Optimal allocations and their exact multiplicity.** For $n$ distinct common unit
goods write $l=\min(n,\lfloor\max(0,b+n-a)/2\rfloor)$ and
$u=\min(n,\lfloor\max(0,b+n+1-a)/2\rfloor)$. A division maximizes the product of final
gains exactly when the first party receives $l$ or $u$ goods. If these numbers agree there
are $\binom nl$ optimal settlements; otherwise there are $\binom nl+\binom nu$. Over the
integers an odd interior balance therefore allows two neighboring sizes, not necessarily
two equally numerous sets. If one initial gain exceeds the other's by at least $n$, all
goods go to the initially less-endowed party, with the empty case counted once.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.4, p. 211, gives the Nash
product objective. The discrete settlement count is proved here. -/
theorem settlements {I : Type*} [Fintype I] (a b : ℕ) :
    let n := Fintype.card I; let l := min n ((b + n - a) / 2); let u := min n ((b + n + 1 - a) / 2)
    let best := fun S : Finset I => ∀ T : Finset I, product a b n T.card ≤ product a b n S.card
    (∀ S, best S ↔ S.card=l ∨ S.card=u) ∧
      (univ.filter best).card = n.choose l + (if l=u then 0 else n.choose u) := by
  classical
  intro n l u best
  have sizes (S : Finset I) : best S ↔ S.card=l ∨ S.card=u := by
    have sn : S.card≤n := card_le_univ _
    have all : best S ↔ ∀ j ≤ n, product a b n j ≤ product a b n S.card := by
      refine ⟨?_, fun H T => H _ (card_le_univ _)⟩; intro H j jn
      obtain ⟨T, _, eq⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by simpa [n] using jn)
      exact eq ▸ H T
    rw [all, cert a b n S.card sn]; dsimp only [l, u]; omega
  refine ⟨sizes, ?_⟩
  have sets : univ.filter best=(univ : Finset I).powersetCard l ∪ univ.powersetCard u := by
    ext S; simp [sizes, mem_powersetCard]
  rw [sets]; by_cases e : l=u
  · simp [e, n]
  · have dis : Disjoint ((univ : Finset I).powersetCard l) (univ.powersetCard u) := by
      apply disjoint_left.mpr; intro S m v
      exact e ((mem_powersetCard.mp m).2.symm.trans (mem_powersetCard.mp v).2)
    simp [card_union_of_disjoint dis, e, n]

end MathlibExt.GameTheory.SharedUnitSettlements
