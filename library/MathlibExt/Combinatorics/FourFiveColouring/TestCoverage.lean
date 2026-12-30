/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.AcceptedPromotion
public import MathlibExt.Combinatorics.FourFiveColouring.CoordinateUpdate
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coverage of an actual test set of graph edges. Count incidences of *accepted* labels,
not loss of availability at a surviving support coordinate. -/

@[expose] public section

namespace FourFiveColouring

namespace TestCoverage

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare GroupedMoment HistoryUnion
open unitInterval OneRoundMarginal

/-- **Graph edges supplied by a triangle.** For a label with carrier $T$, its graph-edge set is
$\binom{T}{2}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def edges {V C : Type*} (g : Label V C) := g.triangle.powersetCard 2

/-- **Uncovered members of a test.** For a finite test family $W$, remove the union of all graph
edges of the labels in the selection $N$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def remain {V C : Type*} [DecidableEq V] (W : Finset (Finset V)) (N : Finset (Label V C)) :=
  W \ N.biUnion edges

/-- **Successive removal of covered edges.** Removing the graph edges of $M\cup N$ from $W$ leaves
precisely the result of removing the edges of $M$ and then those of $N$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem remain_union {V C : Type*} [DecidableEq V] [DecidableEq C] (W : Finset (Finset V))
    (M N : Finset (Label V C)) : remain W (M ∪ N) = remain (remain W M) N := by
  ext x
  simp only [remain, mem_sdiff, mem_biUnion, mem_union]
  grind only

private theorem graph_mem {V C : Type*} [DecidableEq V] [DecidableEq C] {g : Label V C}
    {x : Finset V} : Sum.inl x ∈ (chart V C).support g ↔ x ∈ edges g := by
  rw [support_eq]
  simp [MarkedTriangleDegrees.gadgetSupport, edges]

/- In a matching, the graph footprints are disjoint. Summing a test weight over accepted
labels therefore counts newly covered test edges exactly, even for a nonuniform test set. -/
private theorem accounting {V C : Type*} [DecidableEq V] [DecidableEq C] (W : Finset (Finset V))
    {N : Finset (Label V C)} (hm : Matching (chart V C).support N) :
    (remain W N).card + ∑ g ∈ N, (W ∩ edges g).card = W.card := by
  classical
  have eq : W ∩ N.biUnion edges = N.biUnion (fun g => W ∩ edges g) := by
    ext x
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨h, g, hg, hx⟩; exact ⟨g, hg, h, hx⟩
    · rintro ⟨g, hg, h, hx⟩; exact ⟨h, g, hg, hx⟩
  rw [← card_biUnion, ← eq]
  · exact card_sdiff_add_card_inter W _
  · intro g hg f hf hn
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hm g hg f hf hn)
      (graph_mem.mpr (mem_inter.mp hx).2) (graph_mem.mpr (mem_inter.mp hy).2)

/-- **Incidence volume of a graph-edge test.** For a finite test family $W$, sum over $x\in W$ the
numbers of available labels whose support contains $x$ as a graph coordinate.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
def volume {V C : Type*} [DecidableEq V] [DecidableEq C] (W : Finset (Finset V))
    (H : Finset (Label V C)) := ∑ x ∈ W, (CoordinateStar.star H (.inl x)).card

private theorem transpose {V C : Type*} [DecidableEq V] [DecidableEq C] (W : Finset (Finset V))
    (H : Finset (Label V C)) : ∑ g ∈ H, (W ∩ edges g).card = volume W H := by
  classical
  have eq (g : Label V C) : (W ∩ edges g).card = ∑ x ∈ W, if x ∈ edges g then 1 else 0 := by
    simp only [sum_boole, filter_mem_eq_inter, Nat.cast_id]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [CoordinateStar.star, graph_mem, sum_boole, Nat.cast_id]

/- The upper tail for the mass of rejected test incidences in any fixed eligible history.
The maximum weight is three, independent of either star degree or test-set size. -/
private theorem rejects {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (q : I) (v : Label V C → ℝ) (hv : ∀ g, 0 ≤ v g)
    (peak : ∀ g, v g ≤ 3) {U : ℝ} (hu : (∑ g, v g) ≤ U)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let s := (chart V C).support
    let A := fun ω => H ∩ raw ω
    let N := fun ω => accepted s (system B) M (A ω)
    let n := Fintype.card V
    let D := (ResidualProfile.D n : ℝ)
    let cut := fun k : ℕ => cutoff k (SharedAsymptotic.order n) (D ^ (k-1) * U * (q:ℝ)^k) (k*3)
    mass (atom q) (fun ω => (∑ k ∈ ({2,3,4} : Finset ℕ), cut k) < ∑ g ∈ A ω \ N ω, v g) ≤
      3 / (n : ℝ)^10 := by
  classical
  intro s A N n D cut
  let G : Finset ℕ := {2,3,4}
  let score := fun k ω => ∑ g ∈ OutsideRescue.part s (system B) M H (A ω) (raw ω) k, v g
  have ht (k : ℕ) (hg : k ∈ G) : mass (atom q) (fun ω => cut k ≤ score k ω) ≤ 1 / (n : ℝ)^10 := by
    simp only [G, mem_insert, mem_singleton] at hg
    have h := OutsideRescue.tail B M H hm hk (by omega) k (by omega) (by omega) v hv peak
      (by norm_num) hu A raw (atom q) (fun _ => MeasureTheory.measureReal_nonneg) q.2.1 hs
      (raw_law q) (SharedAsymptotic.order n)
    exact h.trans (SharedAsymptotic.failure_le hn)
  refine (DisjointPairEnvelope.union_mass G _ _ (atom q) (fun _ => MeasureTheory.measureReal_nonneg)
    (1 / (n : ℝ)^10) ?_ ht).trans_eq ?_
  · intro ω fail
    have split := OutsideRescue.split_rejected s (system B) (fun _ h => uniform B h) M H (A ω)
      (raw ω) hel inter_subset_left inter_subset_right v hv
    by_contra! h
    exact (not_lt_of_ge (split.trans (sum_le_sum fun k hk => (h k hk).le))) fail
  · rw [show G.card = 3 by decide]; push_cast; ring

/-- **Allowance for rejected hits on test edges.** For order $r$, residual scale $D$, test volume
$U$ and rate $q$, sum the degree-$k$ grouped cutoffs with budgets $D^{k-1}Uq^k$ and $3k$ for
$k=2,3,4$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
noncomputable def allowance (r : ℕ) (D U q : ℝ) := ∑ k ∈ ({2,3,4} : Finset ℕ),
  cutoff k r (D ^ (k - 1) * U * q ^ k) (k * 3)

/-- **Actual graph-edge coverage of a fixed test.** For an eligible matching on $n\geq2$ vertices
with at most $n$ colours and $qD\leq1$, let $U$ be the volume of a test $W$. Except with
probability $6n^{-10}$, the count left uncovered by the accepted labels lies between $|W|-qU-t$
and $|W|-qU+t+A$, with $t$ the logarithmic Bernstein radius at peak three and variance budget
$3qU$, and $A$ the rejection allowance.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.2, properties (III)–(V))][joosMubayi2024] for the application; the formulation here
is derived. -/
theorem one_round {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (q : I) (W : Finset (Finset V))
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let r := SharedAsymptotic.order n
    let D := (ResidualProfile.D n : ℝ)
    let U := (volume W H : ℝ)
    let μ := (q : ℝ) * U
    let t := StratumSurvival.radius r 3 ((q : ℝ) * 3 * U)
    let A := fun ω => H ∩ raw ω
    let N := fun ω => accepted (chart V C).support (system B) M (A ω)
    mass (atom q) (fun ω => ((remain W (N ω)).card : ℝ) < W.card - μ - t ∨
      W.card - μ + t + allowance r D U q < ((remain W (N ω)).card : ℝ)) ≤ 6 / (n : ℝ)^10 := by
  classical
  intro n r D U μ t A N
  let v (g : Label V C) : ℝ := if g ∈ H then (W ∩ edges g).card else 0
  have hv (g : Label V C) : 0 ≤ v g := by dsimp [v]; split <;> positivity
  have peak (g : Label V C) : v g ≤ 3 := by
    dsimp [v]; split
    · have h := (card_le_card (show W ∩ edges g ⊆ edges g from inter_subset_right)).trans_eq
        (show (edges g).card = 3 by rw [edges, card_powersetCard, g.three]; decide)
      exact_mod_cast h
    · norm_num
  have hu : (∑ g, v g) = U := by
    have eq : univ.filter (· ∈ H) = H := by ext; simp
    simp only [v, ← sum_filter, eq, U]
    exact_mod_cast transpose W H
  let rawScore (ω : Label V C → Bool) := ∑ g ∈ raw ω, v g
  let re (ω : Label V C → Bool) := ∑ g ∈ A ω \ N ω, v g
  have acc (ω : Label V C → Bool) : ((remain W (N ω)).card : ℝ) + rawScore ω = W.card + re ω := by
    have sub : N ω ⊆ A ω := accepted_subset ..
    have mat : Matching (chart V C).support (N ω) := by
      intro g hg f hf ne
      simp only [N, accepted, mem_filter] at hg
      exact hg.2.1 f (sub hf) ne
    have bal := accounting W mat
    have vn : ∑ g ∈ N ω, v g = ∑ g ∈ N ω, ((W ∩ edges g).card : ℝ) :=
      sum_congr rfl fun g hg => ite_eq_left (mem_inter.mp (sub hg)).1
    have vr : rawScore ω = ∑ g ∈ A ω, v g := by
      have eq : (raw ω).filter (· ∈ H) = A ω := by ext g; simp [A, and_comm]
      dsimp [rawScore, v]; rw [← sum_filter, eq]
      exact sum_congr rfl fun g hg => (ite_eq_left (mem_inter.mp hg).1).symm
    have split := sum_sdiff sub (f := v)
    have hh : ((remain W (N ω)).card : ℝ) + (∑ g ∈ N ω, v g) = W.card := by
      rw [vn]; exact_mod_cast bal
    rw [vr]; dsimp only [re]; linarith only [hh, split]
  have reTail := rejects B M H hm hel hk hn q v hv peak hu.le hs
  have qpos := q.2.1
  have vv : 0 ≤ (q : ℝ) * 3 * U := by dsimp [U]; positivity
  have tr : 0 ≤ t := by
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp [t, StratumSurvival.radius]; positivity
  have base := LinearFlags.bernstein q v hv peak (by norm_num) hu.le tr
  rw [hu] at base
  have rawTail := base.trans ((StratumSurvival.radius_tail r (by norm_num) vv).trans
    (mul_le_mul_of_nonneg_left (SharedAsymptotic.failure_le hn) (by norm_num : (0 : ℝ) ≤ 2)))
  let bad (i : Bool) (ω : Label V C → Bool) := if i then allowance r D U q < re ω
    else t ≤ |rawScore ω - μ|
  refine (DisjointPairEnvelope.union_mass (univ : Finset Bool) _ bad (atom q)
    (fun _ => MeasureTheory.measureReal_nonneg) (3 / (n : ℝ)^10) ?_ ?_).trans_eq ?_
  · intro ω h
    by_contra! no
    have a : |rawScore ω - μ| < t := lt_of_not_ge (no false (mem_univ _))
    have b : re ω ≤ allowance r D U q := le_of_not_gt (no true (mem_univ _))
    have nn : 0 ≤ re ω := sum_nonneg fun g _ => hv g
    obtain ⟨lo, hi⟩ := abs_lt.mp a
    rcases h with h | h <;> linarith only [h, lo, hi, b, nn, acc ω]
  · intro i _; cases i
    · refine rawTail.trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · exact reTail
  · simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat]; ring

end TestCoverage

attribute [inherit_doc TestCoverage.volume] TestCoverage.volume.eq_1
attribute [inherit_doc TestCoverage.remain] TestCoverage.remain.eq_1
attribute [inherit_doc TestCoverage.edges] TestCoverage.edges.eq_1

end FourFiveColouring
