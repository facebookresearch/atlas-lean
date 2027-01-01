/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.RelabelSquares
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Root-conditioned initial square counts as bounded-difference functions of independent
retention bits. The score fixes all six cells of the root, so no survival conditioning is
needed to take concentration tails. -/

@[expose] public section

namespace FourFiveColouring

namespace RootInitialization

open Finset MarkedTriangleIncidence AlternatingSquare RelabelSquares MergedPalette
open OneRoundMarginal MarkedTriangleDegrees MeasureTheory unitInterval

/-- **Catalogue selected by the retention table.** From all marked labels take those whose five
required copies are present in the table $\rho$ and whose marked vertex paired with the secondary
colour is absent.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def base {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (ρ : V × C → Bool) : Finset (Label V C) := by classical exact univ.filter (Kept ρ)

/-- **Original squares at a root.** From the alternating-square system of the unrestricted finite
catalogue take exactly the conflicts that contain the specified label $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def rows {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (e : Label V C) := (system univ).filter (e ∈ ·)

/-- **Membership in the original rooted family.** A label set $S$ is an original row at $e$
precisely when $e\in S$, $|S|=4$ and $S$ forms an alternating square.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem in_rows {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    {e : Label V C} {S : Finset (Label V C)} : S ∈ rows e ↔ e ∈ S ∧ S.card = 4 ∧ IsSquare S := by
  classical
  simp [rows, system, and_comm]

/-- **Forcing the retention bits of a root.** On the six cells inspected by $e$, set all entries
to true except the marked vertex paired with the secondary colour. Off those cells leave the
supplied table unchanged.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def clamp {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C) (ρ : V × C → Bool)
    (z : V × C) := if z ∈ cells e then decide (z ≠ (e.mark,e.secondary)) else ρ z

/-- **Rooted-square probe.** Counted as a family, the probe at $e$ consists of the original rows
at $e$ for which every label passes the retention test after forcing the six root cells.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def probed {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (e : Label V C) (ρ : V × C → Bool) : Finset (Finset (Label V C)) := by
  classical exact (rows e).filter fun S => ∀ g ∈ S, Kept (clamp e ρ) g

/- The five kept cells and one absent cell exhaust the root's six prescribed entries. -/
private theorem copy_or_missing {V C : Type*} [DecidableEq V] [DecidableEq C]
    {e : Label V C} {z : V × C} :
    z ∈ (chart V C).copies e ↔ z ∈ cells e ∧ z ≠ (e.mark, e.secondary) := by
  rcases z with ⟨a,i⟩
  simp [cells, chart, keptCopies, Prod.mk.injEq]
  grind only [Label.different]

private theorem clamp_id {V C : Type*} [DecidableEq V] [DecidableEq C] {e : Label V C}
    {ρ : V × C → Bool}
    (h : Kept ρ e) : clamp e ρ = ρ := by
  funext z
  by_cases eq : z = (e.mark,e.secondary)
  · subst z
    simp [clamp, cells, e.inside, h.1]
  · by_cases hc : z ∈ cells e
    · simp [clamp, hc, eq, h.2 _ ((copy_or_missing (e := e)).mpr ⟨hc, eq⟩)]
    · simp [clamp, hc]

/-- **Identification of the initial rooted-square probe.** If $e$ passes the retention test, its
clamped probe is exactly its grade-zero stratum for $M=\varnothing$ and the full retained
catalogue as the available family.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem initial {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    {e : Label V C} {ρ : V × C → Bool} (h : Kept ρ e) :
    probed e ρ = TrackedRows.stratum (base ρ) ∅ (base ρ) e 0 := by
  classical
  ext S
  simp only [probed, mem_filter, in_rows, clamp_id h, TrackedRows.stratum, TrackedRows.slots,
    system, mem_powersetCard, inter_empty, card_empty, sdiff_empty, true_and, base]
  simp only [subset_iff, mem_filter, mem_univ, true_and, mem_erase]
  grind only

/-- **Unforced cells inspected by a row.** For a row $S$ at root $e$, take the union of the cells
inspected by its labels and subtract the six cells of $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def reads {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C) (S : Finset (Label V C)) :=
  S.biUnion cells \ cells e

/-- **Number of rooted rows reading a cell.** The influence bound for cell $z$ at root $e$ is the
number of original rows at $e$ that inspect $z$ outside the cells forced by $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def influence {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (e : Label V C) (z : V × C) := ((rows e).filter fun S => z ∈ reads e S).card

private theorem agree {V C : Type*} [DecidableEq V] [DecidableEq C] {g : Label V C}
    (a b : V × C → Bool)
    (h : ∀ z ∈ cells g, a z = b z) : Kept a g ↔ Kept b g := by
  have missing : (g.mark,g.secondary) ∈ cells g := mem_product.mpr
    ⟨g.inside, mem_insert_of_mem (mem_singleton_self _)⟩
  unfold Kept
  rw [h _ missing]
  apply and_congr_right; intro _
  exact forall_congr' fun z => forall_congr' fun hz => by
    rw [h z ((copy_or_missing (e := g) (z := z)).mp hz).1]

private theorem insertions {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (e : Label V C) (a b : V × C → Bool) (z : V × C) (h : ∀ x, x ≠ z → a x = b x) :
    probed e a \ probed e b ⊆ (rows e).filter fun S => z ∈ reads e S := by
  classical
  intro S hs
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hs
  obtain ⟨hr, keep⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hr, ?_⟩
  by_contra outside
  apply hb (mem_filter.mpr ⟨hr, fun g hg => (agree _ _ ?_).mp (keep g hg)⟩)
  intro x hx
  by_cases hh : x ∈ cells e
  · simp [clamp, hh]
  · have ne : x ≠ z := fun eq => outside (eq ▸ mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨g,hg,hx⟩,hh⟩)
    simp [clamp, hh, h x ne]

/-- **A one-cell bound for the probe.** Changing one retention bit at $z$ changes the number of
probed rows at $e$ by at most the number of original rows reading that unforced cell.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem flip {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (e : Label V C) (a : V × C → Bool) (z : V × C) (b : Bool) :
    |((probed e (Function.update a z b)).card : ℝ) - (probed e a).card| ≤ influence e z := by
  classical
  let x := Function.update a z b
  have eq (y : V × C) (ne : y ≠ z) := Function.update_of_ne ne b a
  have h := card_le_card (insertions e x a z eq)
  have k := card_le_card (insertions e a x z fun y ne => (eq y ne).symm)
  have A := card_sdiff_add_card_inter (probed e x) (probed e a)
  have B := card_sdiff_add_card_inter (probed e a) (probed e x)
  rw [inter_comm] at B
  apply abs_le.mpr
  constructor
  · apply neg_le_sub_iff_le_add.mpr
    exact_mod_cast (show (probed e a).card ≤ (probed e x).card + influence e z by
      dsimp [influence]; omega)
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (show (probed e x).card ≤ influence e z + (probed e a).card by
      dsimp [influence]; omega)

/-- **Total influence of a rooted-square probe.** For finite vertex and colour sets, the sum of
the cell influence bounds at $e$ is at most $24$ times the number of original rows at $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem total {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)] [DecidableEq V]
    [DecidableEq C]
    (e : Label V C) : ∑ z, influence e z ≤ (rows e).card * 24 := by
  classical
  have hi (S : Finset (Label V C)) (hs : S ∈ rows e) : (reads e S).card ≤ 24 := by
    apply (card_le_card sdiff_subset).trans
    refine (card_biUnion_le_card_mul _ _ 6 ?_).trans_eq ?_
    · intro g _; unfold cells; rw [card_product, g.three, card_pair g.different]
    · rw [(in_rows.mp hs).2.1]
  calc
    _ = ∑ S ∈ rows e, (reads e S).card := by
      simp only [influence, card_filter]; rw [sum_comm]
      exact sum_congr rfl fun S _ => by rw [sum_boole]; simp
    _ ≤ ∑ _S ∈ rows e, 24 := sum_le_sum hi
    _ = _ := by simp

end RootInitialization

attribute [inherit_doc RootInitialization.probed] RootInitialization.probed.eq_1
attribute [inherit_doc RootInitialization.rows] RootInitialization.rows.eq_1
attribute [inherit_doc RootInitialization.clamp] RootInitialization.clamp.eq_1
attribute [inherit_doc RootInitialization.influence] RootInitialization.influence.eq_1
attribute [inherit_doc RootInitialization.base] RootInitialization.base.eq_1
attribute [inherit_doc RootInitialization.reads] RootInitialization.reads.eq_1

end FourFiveColouring
