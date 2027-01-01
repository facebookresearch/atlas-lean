/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Dispersal after seed-incidence deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182. Vadhan relates disperser support to ordinary
neighborhood size. The adversarial incidence-deletion threshold and cheapest-row witnesses are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DisperserIncidenceErasureBudget
open Finset
variable {X D Y : Type*} [Fintype X] [Fintype D] [Fintype Y]
variable [DecidableEq X] [DecidableEq D] [DecidableEq Y]

/-- **Incidences entering a forbidden output set.** Given a finite input set and a finite
set of forbidden outputs, collect all pairs of an input from the set and a seed taking it to
a forbidden output. Parallel incidences with different seeds count separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182. Proposition 6.20 uses the support of the
neighborhood. This incidence-level failure model is defined here. -/
def bad (f : X → D → Y) (S : Finset X) (T : Finset Y) := (S ×ˢ univ).filter (fun e ↦ f e.1 e.2 ∈ T)

/-- **Row cost to avoid selected outputs.** Count how many seeds at one input produce a
member of the forbidden output set. An adversary must delete every one of these incidences
to make this input contribute no surviving edge to the set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182. The book defines a disperser with intact
seed rows. The cost of deleting part of a row is local. -/
def cost (f : X → D → Y) (T : Finset Y) (x : X) := #{d | f x d ∈ T}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq D] in
private lemma count (f : X → D → Y) (S : Finset X) (T : Finset Y) :
    (bad f S T).card = ∑ x ∈ S, cost f T x := by
  unfold bad cost; rw [card_filter,sum_product]; simp_rw [← card_filter]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq D] in
/-- **Exact erasure-resilient disperser test.** Let the seed type be finite; the input and
output types are arbitrary, and sources and forbidden output sets are finite sets of them.
Every $k$-input source intersects every forbidden output set of size $m$ through a surviving
incidence after deleting at most $b$ distinct input–seed pairs exactly when each such
rectangle contains more than $b$ incidences originally. This says that fewer than $m$ outputs
may be absent from the surviving neighborhood. Erasures are charged per input-seed pair, not
per distinct neighbor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182. The book gives a no-deletion support test.
The budgeted rectangle criterion is derived here. -/
theorem robust (f : X → D → Y) (k m b : ℕ) :
    (∀ E : Finset (X × D), E.card ≤ b → ∀ S : Finset X, S.card=k →
      ∀ T : Finset Y, T.card=m → ∃ x ∈ S, ∃ d : D, (x,d) ∉ E ∧ f x d ∈ T) ↔
      ∀ S : Finset X, S.card=k → ∀ T : Finset Y, T.card=m → b < ∑ x ∈ S,cost f T x := by
  classical
  constructor
  · intro h S sk T tm; by_contra! small
    have e : (bad f S T).card ≤ b := (count f S T).le.trans small
    obtain ⟨x,hx,d,no,hit⟩ := h _ e S sk T tm; exact no (by simp [bad,hx,hit])
  · intro h E eb S sk T tm; by_contra! blocked
    have sub : bad f S T ⊆ E := by
      intro e he; have v := mem_filter.mp he; by_contra no
      exact blocked e.1 (mem_product.mp v.1).1 e.2 no v.2
    have le := (card_le_card sub).trans eb; rw [count] at le; exact (not_lt_of_ge le) (h S sk T tm)

omit [DecidableEq X] [DecidableEq D] in
/-- **Cheapest obstruction and its row ordering.** For feasible finite sizes $k,m$, there
are $m$ outputs and $k$ inputs jointly minimizing the number of deletions needed to miss all
of those outputs. Their input set uses $k$ cheapest row costs against those same outputs:
no unchosen input has strictly smaller cost than a chosen one. The bound is achieved by
deleting precisely the corresponding rectangle. This includes zero-cost pre-existing holes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182. Definition 6.19 requires a minimum
surviving output support without failures. The optimal deletion witness and its order property
are derived here. -/
theorem cheapest (f : X → D → Y) (k m : ℕ) (hk : k ≤ Fintype.card X) (hm : m ≤ Fintype.card Y) :
    ∃ (S : Finset X) (T : Finset Y), S.card=k ∧ T.card=m ∧
      (∀ U : Finset X, U.card=k → ∀ V : Finset Y, V.card=m → (bad f S T).card ≤ (bad f U V).card) ∧
      (∀ x ∈ S, ∀ y ∉ S, cost f T x ≤ cost f T y) := by
  classical
  let A := (univ : Finset X).powersetCard k; let B := (univ : Finset Y).powersetCard m
  obtain ⟨S,_,sz⟩ := (univ : Finset X).exists_subset_card_eq (by simpa using hk)
  obtain ⟨T,_,tz⟩ := (univ : Finset Y).exists_subset_card_eq (by simpa using hm)
  have n : (A ×ˢ B).Nonempty := ⟨(S,T),by simp [A,B,sz,tz]⟩
  obtain ⟨⟨U,V⟩,mem,minimal⟩ := (A ×ˢ B).exists_min_image (fun st ↦ (bad f st.1 st.2).card) n
  have sizes : U.card=k ∧ V.card=m := by simpa [A,B] using mem
  have least (S : Finset X) (sk : S.card=k) (T : Finset Y) (tm : T.card=m) :
      (bad f U V).card ≤ (bad f S T).card := minimal (S,T) (by simp [A,B,sk,tm])
  refine ⟨U,V,sizes.1,sizes.2,least,?_⟩; intro x hx y hy
  have no : y ∉ U.erase x := fun h ↦ hy (mem_of_mem_erase h)
  have eq : (insert y (U.erase x)).card=k := by
    rw [card_insert_of_notMem no,card_erase_of_mem hx]; have pos := card_pos.mpr ⟨x,hx⟩; omega
  have w := least _ eq V sizes.2; rw [count,count,sum_insert no,← sum_erase_add U _ hx] at w; omega

end MathlibExt.Combinatorics.DisperserIncidenceErasureBudget
