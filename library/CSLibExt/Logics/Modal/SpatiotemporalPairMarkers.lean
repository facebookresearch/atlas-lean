/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Spatiotemporal
public import Mathlib.Data.List.FinRange

/-!
# Pair markers in topological temporal models over the natural numbers

A range marker that never returns once it is lost, together with pair markers of which exactly one
holds at each time before a later range time, determines one sequence of pair indices.

## Main results

* `existsUnique_pairIndexSequence`: the range and pair conjuncts select one index at each time
  before the comparison time.

## References

* D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, *Combining Spatial and
  Temporal Logics: Expressiveness vs. Complexity*, Journal of Artificial Intelligence Research 23
  (2005), doi:10.1613/jair.1537 (Appendix B.2).
-/

namespace Cslib.Modal.Spatiotemporal

universe u w

variable {Atom : Type u} {Space : Type w} [TopologicalSpace Space]

/-- A list conjunction holds exactly when each of its members holds. -/
private lemma satisfies_foldr_conj (M : Model Atom ℕ Space) (τ : Term Atom) (t : ℕ)
    (l : List (Formula Atom)) :
    M.satisfies (l.foldr .conj (.truth τ)) t ↔ ∀ φ ∈ l, M.satisfies φ t := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, Formula.truth, Formula.disj, Model.satisfies]
    simp
  | cons φ l ih =>
    rw [List.foldr_cons, List.forall_mem_cons, ← ih]
    rfl

/-- **Pair markers select one index at each step before the comparison time.** Let $M$ be a
topological temporal model over the natural numbers with their usual order, let $k \ge 1$, and let
$r, p_1, \dots, p_k$ be pairwise distinct spatial variables. Let $\rho$ and $\pi_i$ say that $r$
and $p_i$ cover the whole space at the current time. At time $t$, $\Diamond_F$ and $\Box_F$ quantify
over the times strictly greater than $t$, and $\Box_F^+ \psi$ is $\psi \land \Box_F \psi$. Suppose
that $M$ satisfies, at time $0$,
$$\rho \land \Diamond_F \neg\rho \land \Box_F(\neg\rho \to \Box_F \neg\rho)$$
and
$$\Box_F^+\Bigl(\Diamond_F \rho \to \Bigl[\Bigl(\bigvee_{i=1}^k \pi_i\Bigr) \land
\bigwedge_{1 \le i < j \le k} \neg(\pi_i \land \pi_j)\Bigr]\Bigr),$$
and that $M$ satisfies $\rho$ at a time $N \ge 1$. Then $M$ satisfies $\rho$ at every time
$j \le N$, and there is a unique sequence $(i_1, \dots, i_N)$ in $\{1, \dots, k\}$ such that $M$
satisfies $\pi_{i_j}$ at time $j - 1$ for every $1 \le j \le N$.

In Lean the indices of the variables and of the sequence start at $0$. Implication and disjunction
are written with negation and conjunction, and an empty conjunction is a true formula. The proof
uses neither the distinctness of the variables nor $k \ge 1$, which follows from the other
hypotheses.

Source: D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, *Combining Spatial
and Temporal Logics: Expressiveness vs. Complexity*, Journal of Artificial Intelligence Research 23
(2005), doi:10.1613/jair.1537 (Appendix B.2, proof of Theorem 3.6, range and pair conjuncts and the
index sequence extracted after equation (22), pp. 204–205). -/
public theorem existsUnique_pairIndexSequence (M : Model Atom ℕ Space)
    (hM : M.flow = Flow.ofLinearOrder ℕ) {k : ℕ} (_hk : 1 ≤ k) (r : Atom) (p : Fin k → Atom)
    (_hp : Function.Injective p) (_hr : ∀ i, p i ≠ r) :
    let ρ : Formula Atom := .everywhere (.atom r)
    let π : Fin k → Formula Atom := fun i => .everywhere (.atom (p i))
    let imp : Formula Atom → Formula Atom → Formula Atom := fun φ ψ => .neg (.conj φ (.neg ψ))
    let all : List (Formula Atom) → Formula Atom := List.foldr .conj (.truth (.atom r))
    let range : Formula Atom :=
      .conj ρ (.conj (.unary .eventuallyFuture (.neg ρ))
        (.unary .alwaysFuture (imp (.neg ρ) (.unary .alwaysFuture (.neg ρ)))))
    let choice : Formula Atom :=
      imp (.unary .eventuallyFuture ρ)
        (.conj (.neg (all ((List.finRange k).map fun i => .neg (π i))))
          (all (((List.finRange k ×ˢ List.finRange k).filter fun ij => ij.1 < ij.2).map
            fun ij => .neg (.conj (π ij.1) (π ij.2)))))
    let pair : Formula Atom := .conj choice (.unary .alwaysFuture choice)
    M.satisfies range 0 → M.satisfies pair 0 → ∀ N, 1 ≤ N → M.satisfies ρ N →
      (∀ j ≤ N, M.satisfies ρ j) ∧
        ∃! i : Fin N → Fin k, ∀ j : Fin N, M.satisfies (π (i j)) j := by
  intro ρ π imp all range choice pair hrange hpair N hN hρN
  have hbox (φ : Formula Atom) (t : ℕ) :
      M.satisfies (.unary .alwaysFuture φ) t ↔ ∀ s, t < s → M.satisfies φ s := by
    change (∀ s, M.flow.order.lt t s → _) ↔ _
    rw [hM]
    rfl
  have hdiamond (φ : Formula Atom) (t : ℕ) :
      M.satisfies (.unary .eventuallyFuture φ) t ↔ ∃ s, t < s ∧ M.satisfies φ s := by
    change (∃ s, M.flow.order.lt t s ∧ _) ↔ _
    rw [hM]
    rfl
  have himp (φ ψ : Formula Atom) (t : ℕ) :
      M.satisfies (imp φ ψ) t ↔ (M.satisfies φ t → M.satisfies ψ t) := by
    simp only [imp, Model.satisfies, not_and, not_not]
  -- The range marker cannot return after a time at which it fails.
  have hρ : ∀ j ≤ N, M.satisfies ρ j := by
    intro j hj
    by_contra hneg
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hneg hrange.1
    · rcases hj.eq_or_lt with rfl | hjN
      · exact hneg hρN
      · exact (hbox _ _).1 ((himp _ _ _).1 ((hbox _ _).1 hrange.2.2 j hj0) hneg) N hjN hρN
  -- Before time `N` exactly one pair marker holds.
  have hunique (t : ℕ) (ht : t < N) : ∃! i, M.satisfies (π i) t := by
    have hchoice : M.satisfies choice t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact hpair.1
      · exact (hbox _ _).1 hpair.2 t ht0
    obtain ⟨hsome, hdisj⟩ := (himp _ _ _).1 hchoice ((hdiamond _ _).2 ⟨N, ht, hρN⟩)
    have hsome' : ∃ i, M.satisfies (π i) t := by
      by_contra hnone
      refine hsome ((satisfies_foldr_conj ..).2 fun φ hφ => ?_)
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
      exact fun hi => hnone ⟨i, hi⟩
    have hlt {i j : Fin k} (hij : i < j) (hi : M.satisfies (π i) t) (hj : M.satisfies (π j) t) :
        False :=
      (satisfies_foldr_conj ..).1 hdisj (.neg (.conj (π i) (π j)))
        (List.mem_map.2 ⟨(i, j), by simpa using hij, rfl⟩) ⟨hi, hj⟩
    obtain ⟨i, hi⟩ := hsome'
    refine ⟨i, hi, fun j hj => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt h hi hj).elim
    · exact h.symm
    · exact (hlt h hj hi).elim
  choose f hf hfu using fun t : Fin N => hunique t t.2
  exact ⟨hρ, f, hf, fun g hg => funext fun j => hfu j _ (hg j)⟩

end Cslib.Modal.Spatiotemporal
