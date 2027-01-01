/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FreshEdgeRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases

/-! Apply the fresh-colour local lemma to the actual unoriented pair and square rows. -/

@[expose] public section

namespace FourFiveColouring

namespace FreshEdgeRows

open Finset FreshColourConstraints MidpointPartners

/-- **Constancy on a finite set of edges.** An assignment is constant on $P$ if $x(e)=x(f)$ for
every $e,f\in P$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def flat {E C : Type*} (x : E → C) (P : Finset E) := ∀ e ∈ P, ∀ f ∈ P, x e = x f

private theorem flat_pair {E C : Type*} [DecidableEq E] {x : E → C} {a b : E} :
    flat x {a,b} ↔ x a = x b := by
  simp [flat]
  tauto

private theorem pair_record {E : Type*} [DecidableEq E] (P : Finset E) (hp : P.card = 2) (t : ℕ) :
    ∃ z : Clash E, z.support = P ∧ z.isSquare = false ∧
      ∀ x : E → Fin t, z.Occurs x ↔ flat x P := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp hp
  let v : Fin 2 → E := ![a, b]
  have inj : Function.Injective v := by
    intro i j eq; fin_cases i <;> fin_cases j <;> simp_all [v, ne.symm]
  refine ⟨.pair ⟨v, inj⟩, ?_, rfl, fun x => (flat_pair (x := x) (a := a) (b := b)).symm⟩
  simp [Clash.support, v, show (univ : Finset (Fin 2)) = {0,1} by decide]

private theorem square_record {E : Type*} [DecidableEq E] (Q : Finset (Finset E))
    (hq : Q.card = 2) (h : ∀ P ∈ Q, P.card = 2) (h4 : (Q.biUnion id).card = 4) (t : ℕ) :
    ∃ z : Clash E, z.support = Q.biUnion id ∧ z.isSquare = true ∧
      ∀ x : E → Fin t, z.Occurs x ↔ ∀ P ∈ Q, flat x P := by
  obtain ⟨P, R, _, rfl⟩ := card_eq_two.mp hq
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (h P (mem_insert_self ..))
  obtain ⟨c,d,_,rfl⟩ := card_eq_two.mp (h R (mem_insert_of_mem (mem_singleton_self _)))
  let v : Fin 4 → E := ![a,b,c,d]
  have eq : univ.image v = ({{a,b},{c,d}} : Finset (Finset E)).biUnion id := by
    simp [v, show (univ : Finset (Fin 4)) = {0,1,2,3} by decide, insert_comm]
  have sz : (univ.image v).card = (univ : Finset (Fin 4)).card := by rw [eq,h4]; rfl
  have inj : Function.Injective v := by
    intro i j ij; exact card_image_iff.mp sz (mem_univ i) (mem_univ j) ij
  refine ⟨.square ⟨v, inj⟩, eq, rfl, ?_⟩
  intro x
  change (x a = x b ∧ x c = x d) ↔ _
  simp [flat_pair]

private theorem count_rows {E : Type*} [DecidableEq E] (P : Finset (Finset E))
    (Q : Finset (Finset (Finset E))) (f : (↑P ⊕ ↑Q) → Clash E)
    (fp : ∀ a : P, (f (.inl a)).support = a.val ∧ (f (.inl a)).isSquare = false)
    (fq : ∀ a : Q, (f (.inr a)).support = a.val.biUnion id ∧ (f (.inr a)).isSquare = true) (e : E) :
    (univ.filter fun i => e ∈ (f i).support ∧ (f i).isSquare = false).card =
      (P.filter (e ∈ ·)).card ∧
    (univ.filter fun i => e ∈ (f i).support ∧ (f i).isSquare = true).card =
      (Q.filter (fun A => e ∈ A.biUnion id)).card := by
  classical
  have pc : ∀ a : P, (f (.inl a)).support = a.val := fun a => (fp a).1
  have ps : ∀ a : P, (f (.inl a)).isSquare = false := fun a => (fp a).2
  have qc : ∀ a : Q, (f (.inr a)).support = a.val.biUnion id := fun a => (fq a).1
  have qs : ∀ a : Q, (f (.inr a)).isSquare = true := fun a => (fq a).2
  constructor <;> rw [card_filter, Fintype.sum_sum_type] <;> simp only [pc, ps, qc, qs,
    Bool.true_eq_false, Bool.false_eq_true, and_true, and_false, ite_false, sum_const_zero,
    add_zero, zero_add]
  · rw [card_filter]; exact sum_attach P (fun x => if e ∈ x then (1 : ℕ) else 0)
  · rw [card_filter]; exact sum_attach Q (fun x => if e ∈ x.biUnion id then (1 : ℕ) else 0)

/-- **A colour assignment avoiding all residual constraints.** Suppose every residual degree and
every residual opposite-partner count is at most $D$. If $t\geq3$ and $t\geq50D$, there is an
assignment of $t$ colours that is not constant on any constrained pair and is not constant on both
pairs of any square constraint.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem colour_residual {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (U : Finset (Finset V)) (F : V → V → Option C) {t D : ℕ} (ht : 3 ≤ t) (hD : 50 * D ≤ t)
    (deg : ∀ x, (nb U x).card ≤ D) (mix : ∀ x y, (U ∩ partners F x y).card ≤ D) :
    ∃ x : Finset V → Fin t, (∀ P ∈ pairs U F, ¬ flat x P) ∧
      ∀ Q ∈ squares U, ¬ ∀ P ∈ Q, flat x P := by
  classical
  let P := pairs U F
  let Q := squares U
  have pr (a : P) := pair_record a.val (mem_powersetCard.mp (mem_filter.mp a.property).1).2 t
  have qr (a : Q) := square_record a.val (mem_powersetCard.mp (mem_filter.mp a.property).1).2
    (fun b hb => (mem_powersetCard.mp ((mem_powersetCard.mp (mem_filter.mp a.property).1).1 hb)).2)
    (mem_filter.mp a.property).2.1 t
  let f : (↑P ⊕ ↑Q) → Clash (Finset V) := Sum.elim (fun a => (pr a).choose) (fun a => (qr a).choose)
  have counts := count_rows P Q f (fun a => ⟨(pr a).choose_spec.1, (pr a).choose_spec.2.1⟩)
    (fun a => ⟨(qr a).choose_spec.1, (qr a).choose_spec.2.1⟩)
  obtain ⟨x, hx⟩ := exists_avoiding f ht hD (fun e => (counts e).1.le.trans
    ((pair_cap U F deg mix e).trans_eq (by omega)))
    (fun e => (counts e).2.le.trans (square_cap U deg e))
  exact ⟨x, fun a ha h => hx (.inl ⟨a, ha⟩) (((pr _).choose_spec.2.2 x).mpr h),
    fun a ha h => hx (.inr ⟨a, ha⟩) (((qr _).choose_spec.2.2 x).mpr h)⟩

end FreshEdgeRows

attribute [inherit_doc FreshEdgeRows.flat] FreshEdgeRows.flat.eq_1

end FourFiveColouring
