/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FreshEdgePatterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The terminal local lemma for the concrete uncovered graph and old colouring. -/

@[expose] public section

namespace FourFiveColouring

namespace TerminalFresh

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TestCoverage MidpointPartners
open ResidualGraph FreshEdgeRows OldColouring HistoricalEnvelope HistoryUnion unitInterval

/- Adjacencies on the uncovered graph and missing colours of a matching agree exactly. -/
private theorem neighbors {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (M : Finset (Label V C))
    (x : V) : nb (remain (graphEdges V) M) x = holes (colour M) x := by
  ext y
  simp only [nb, holes, mem_filter, mem_univ, true_and]
  apply and_congr_right; intro ne
  have mem : ({x,y} : Finset V) ∈ graphEdges V := mem_powersetCard.mpr ⟨subset_univ _, card_pair ne⟩
  simp only [remain, mem_sdiff, mem, true_and, no_colour ne]

/-- **Safety of a fresh edge assignment.** Adjacent distinct residual edges must differ in colour.
On four distinct vertices $a,b,c,d$, residual $ab$ and $cd$ must differ if the old connectors $ac$
and $bd$ have the same defined colour. A wholly residual four-cycle cannot have equality on both
pairs of opposite edges.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def Safe {V C : Type*} [DecidableEq V] (U : Finset (Finset V)) (F : V → V → Option C) {t : ℕ}
    (x : Finset V → Fin t) : Prop :=
  (∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a,b} ∈ U → {a,c} ∈ U → x {a,b} ≠ x {a,c}) ∧
  (∀ (w : Fin 4 ↪ V) (i : C), F (w 0) (w 2) = some i → F (w 1) (w 3) = some i →
    {w 0,w 1} ∈ U → {w 2,w 3} ∈ U → x {w 0,w 1} ≠ x {w 2,w 3}) ∧
  ∀ w : Fin 4 ↪ V, {w 0,w 1} ∈ U → {w 2,w 3} ∈ U → {w 0,w 2} ∈ U → {w 1,w 3} ∈ U →
    ¬ (x {w 0,w 1} = x {w 2,w 3} ∧ x {w 0,w 2} = x {w 1,w 3})

private theorem flat_of_eq {E A : Type*} [DecidableEq E] {x : E → A} {a b : E} (h : x a = x b) :
    flat x {a,b} := by simp [flat, h]

/- Concrete residual-colouring existence from two local numerical estimates. -/
private theorem assignment {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (M : Finset (Label V C)) (hm : Matching (chart V C).support M) {t D : ℕ}
    (ht : 3 ≤ t) (htD : 50 * D ≤ t) (deg : ∀ x, (holes (colour M) x).card ≤ D)
    (mix : ∀ x y, (remain (graphEdges V) M ∩ partners (colour M) x y).card ≤ D) :
    ∃ x : Finset V → Fin t, Safe (remain (graphEdges V) M) (colour M) x := by
  classical
  let U := remain (graphEdges V) M
  let F := colour M
  obtain ⟨x, hp, hs⟩ := colour_residual U F ht htD (fun v => (neighbors M v) ▸ deg v) mix
  refine ⟨x, ?_, ?_, ?_⟩
  · intro a b c ab ac bc h h' eq
    exact hp _ (adjacent_row U F ab ac bc h h') (flat_of_eq eq)
  · intro w i h h' hu hv eq
    exact hp _ (mixed_row U F (symmetric hm) w h h' hu hv) (flat_of_eq eq)
  · intro w h₁ h₂ h₃ h₄ eq
    apply hs _ (cycle_row U w h₁ h₂ h₃ h₄)
    intro P hP
    rcases mem_insert.mp hP with rfl | hP
    · exact flat_of_eq eq.1
    · exact (mem_singleton.mp hP) ▸ flat_of_eq eq.2

/-- **Probability of exposure without a safe completion.** On $n\geq2$ vertices with at most $n$
old colours, take $0\leq m\leq T$, $0\leq c\leq1$, rates $q_iD(n)\leq1/48$ and arbitrary dummy
deletions. With the test error $E$, put $v=c^mn+mE$. If $v\leq D$, $4nc^{T-m}+(T-m)E+4v\leq D$,
$t\geq3$ and $t\geq50D$, the probability of exposure at factor $2(1-c)$ but no safe terminal fresh
assignment in $t$ colours is at most $6T(n+n^2)/n^{10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of equation (2) after Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem process {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) {T : ℕ} (q : Fin T → I) (m : ℕ) (hmT : m ≤ T) {c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hs : ∀ t, (q t : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48)
    (Z : ℕ → Finset (Label V C)) {t D : ℕ} (ht : 3 ≤ t) (htD : 50 * D ≤ t) :
    let n := (Fintype.card V : ℝ)
    let E := TestTrajectory.error (SharedAsymptotic.order (Fintype.card V))
    let st := state (chart V C).support (system B) B Z
    let vb := c^m * n + m*E
    let mb := c^(T-m) * (4*n) + (T-m : ℕ)*E + 4*vb
    vb ≤ D → mb ≤ D → mass (weight (fun u => (q u : ℝ))) (fun ω =>
      (∀ i : Fin T, ∀ x ∈ remain (graphEdges V) (st ω i).1,
        2 * (1 - c) ≤ (q i : ℝ) * (CoordinateStar.star (st ω i).2 (.inl x)).card) ∧
      ¬ ∃ x : Finset V → Fin t, Safe (remain (graphEdges V) (st ω T).1) (colour (st ω T).1) x) ≤
      T * ((n + n^2) * (6 / n^10)) := by
  classical
  intro n E st vb mb hv hm
  refine le_trans ?_ (PhaseTests.actual B hk hn q m hmT hc hc' hs Z)
  unfold mass
  refine sum_le_sum fun ω _ => ?_
  split
  · rename_i hbad
    apply le_of_eq (ite_eq_left (And.intro hbad.1 ?_)).symm
    rintro ⟨hd, hp⟩
    apply hbad.2
    exact assignment _ (TestTrajectory.valid B ω Z T).1 ht htD
      (fun v => Nat.cast_le.mp ((hd v).trans hv))
      (fun x y => Nat.cast_le.mp ((hp x y).trans hm))
  · split
    · exact weight_nonneg _ (fun u => (q u).2.1) (fun u => (q u).2.2) _
    · rfl

end TerminalFresh

end FourFiveColouring
