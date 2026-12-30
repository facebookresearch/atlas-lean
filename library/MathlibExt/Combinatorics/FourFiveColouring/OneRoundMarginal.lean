/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareProxy
public import MathlibExt.Probability.Combinatorics.RandomSubset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Two-sided one-round marginal survival probability for a whole set of live labels. The
reference probability is the exact mass of avoiding their union of raw single-blocker rows. -/

@[expose] public section

namespace FourFiveColouring

namespace OneRoundMarginal

open Finset FiniteNibble HistoryUnion MarkedTriangleIncidence AlternatingSquare
open MeasureTheory unitInterval MathlibExt.Probability.Combinatorics.RandomSubset

/-- **Mass of one activation vector.** For a finite label set, give a Boolean vector its singleton
probability under independent activations with common probability $q\in[0,1]$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def atom {E : Type*} [Fintype E] (q : I) (ω : E → Bool) :=
  (randomSubsetLaw (fun _ : E => q)).real {ω}

/-- **Raw flags in one round.** For the Boolean vector $\omega$, take precisely the finite set of
labels $e$ for which $\omega(e)$ is true.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def raw {E : Type*} [Fintype E] (ω : E → Bool) := univ.filter (fun e => ω e = true)

private theorem as_measure {E : Type*} [Fintype E] [DecidableEq E] (q : I) (P : (E → Bool) → Prop) :
    mass (atom q) P = (randomSubsetLaw (fun _ : E => q)).real {ω | P ω} := by
  classical
  unfold mass atom
  rw [← sum_filter, sum_measureReal_singleton]
  congr 1
  ext ω
  simp

private theorem joint {E : Type*} [Fintype E] [DecidableEq E] (q : I) (T : Finset E) :
    (∑ ω : E → Bool, if T ⊆ raw ω then atom q ω else 0) = (q : ℝ) ^ T.card := by
  classical
  have eq (ω : E → Bool) : T ⊆ raw ω ↔ ω ∈ containsEvent T := by simp [raw,containsEvent,subset_iff]
  calc
    _ = mass (atom q) (fun ω => ω ∈ containsEvent T) := by
      unfold mass
      apply sum_congr rfl
      intro ω _
      by_cases h : T ⊆ raw ω
      · simp [h,(eq ω).mp h]
      · simp [h,mt (eq ω).mpr h]
    _ = _ := by rw [as_measure]; simpa using randomSubsetLaw_real_containsEvent (fun _ => q) T

private theorem avoid {E : Type*} [Fintype E] [DecidableEq E] (q : I) (H U : Finset E)
    (hU : U ⊆ H) : mass (atom q) (fun ω => Disjoint U (H ∩ raw ω)) = (1 - (q : ℝ)) ^ U.card := by
  classical
  rw [as_measure]
  have eq : {ω : E → Bool | Disjoint U (H ∩ raw ω)} = avoidEvent U := by
    ext ω
    change Disjoint U (H ∩ raw ω) ↔ ∀ x ∈ U, ω x = false
    rw [disjoint_left]
    constructor
    · intro h x hx
      cases hbit : ω x
      · rfl
      · exact (h hx (mem_inter.mpr ⟨hU hx,mem_filter.mpr ⟨mem_univ _,hbit⟩⟩)).elim
    · intro h x hx hm
      have hb := (mem_filter.mp (mem_inter.mp hm).2).2
      rw [h x hx] at hb
      contradiction
  rw [eq]
  simpa using randomSubsetLaw_real_avoidEvent (fun _ => q) U

/- At any fixed matching and eligible history, the probability all labels of $J$ truly
survive differs from $(1-q)^{|\cup_{e\in J} K(e)|}$ by at most the sum of their dummy-deletion
probabilities plus $5|J|(qD)^2$. No survival conditioning or independence of survivors is used. -/
private theorem tuple_survival {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H J : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hJ : J ⊆ H)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (q : I)
    (hsmall : (q : ℝ) * SquareProxy.D (Fintype.card V) ≤ 1)
    (Z : (Label V C → Bool) → Finset (Label V C)) :
    let s := (chart V C).support
    let K := killers s (system B) M H
    let N := fun ω => accepted s (system B) M (H ∩ raw ω)
    |mass (atom q) (fun ω => J ⊆ live s (system B) M H (N ω) (Z ω)) -
        (1 - (q : ℝ)) ^ (J.biUnion K).card| ≤
      (∑ e ∈ J, mass (atom q) (fun ω => e ∈ Z ω)) +
        J.card * (5 * ((q : ℝ) * SquareProxy.D (Fintype.card V)) ^ 2) := by
  classical
  let s := (chart V C).support
  let K := killers s (system B) M H
  let A (ω : Label V C → Bool) := H ∩ raw ω
  let N := fun ω => accepted s (system B) M (A ω)
  let delta := 5 * ((q : ℝ) * SquareProxy.D (Fintype.card V)) ^ 2
  let P (e : Label V C) (ω : Label V C → Bool) := e ∈ live s (system B) M H (N ω) (Z ω)
  let R (e : Label V C) (ω : Label V C → Bool) := Disjoint (K e) (A ω)
  have hw (ω : Label V C → Bool) : 0 ≤ atom q ω := measureReal_nonneg
  have cmp := SurvivalProxy.all_compare J P R (atom q) hw
    (fun e => mass (atom q) (fun ω => e ∈ Z ω) + delta) (fun e he =>
      SquareProxy.mismatch_at_history B M H hm hel hk hn e (hJ he) A Z raw
        (fun _ => inter_subset_left) (fun _ => inter_subset_right) (atom q) hw q.2.1
        hsmall (joint q))
  have hUH : J.biUnion K ⊆ H := by
    intro b hb
    obtain ⟨e,_,hm'⟩ := mem_biUnion.mp hb
    simp only [K,FiniteNibble.killers,mem_filter] at hm'
    exact hm'.1
  have hp : mass (atom q) (fun ω => ∀ e ∈ J, R e ω) = (1 - (q : ℝ)) ^ (J.biUnion K).card := by
    refine Eq.trans ?_ (avoid q H _ hUH)
    apply congrArg (mass (atom q))
    funext ω
    exact propext (disjoint_biUnion_left J K (A ω)).symm
  rw [hp,sum_add_distrib] at cmp
  simpa only [Finset.subset_iff, P, A, N, K, s, delta, sum_const, nsmul_eq_mul] using cmp

/- Conditional on a fixed eligible history, the same bounds add for the expected total
surviving weight of a family of tuples. Tuples may overlap and need not be independent.
This estimates an expectation, not the deviation of a realized stratum from that expectation. -/
private theorem weighted_survival {V C α : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (I₀ : Finset α) (J : α → Finset (Label V C))
    (v : α → ℝ) (hv : ∀ i ∈ I₀, 0 ≤ v i) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hJ : ∀ i ∈ I₀, J i ⊆ H)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (q : I)
    (hsmall : (q : ℝ) * SquareProxy.D (Fintype.card V) ≤ 1)
    (Z : (Label V C → Bool) → Finset (Label V C)) :
    let s := (chart V C).support
    let K := killers s (system B) M H
    let N := fun ω => accepted s (system B) M (H ∩ raw ω)
    let L := fun ω => live s (system B) M H (N ω) (Z ω)
    |(∑ ω, atom q ω * ∑ i ∈ I₀ with J i ⊆ L ω, v i) -
        ∑ i ∈ I₀, v i * (1 - (q : ℝ)) ^ ((J i).biUnion K).card| ≤
      ∑ i ∈ I₀, v i * ((∑ e ∈ J i, mass (atom q) (fun ω => e ∈ Z ω)) +
        (J i).card * (5 * ((q : ℝ) * SquareProxy.D (Fintype.card V)) ^ 2)) := by
  classical
  intro s K N L
  have hx : (∑ ω, atom q ω * ∑ i ∈ I₀ with J i ⊆ L ω, v i) =
      ∑ i ∈ I₀, v i * mass (atom q) (fun ω => J i ⊆ L ω) := by
    simp_rw [sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by by_cases h : J i ⊆ L ω <;> simp [h,mul_comm]
  rw [hx,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hv i hi)]
  exact mul_le_mul_of_nonneg_left (tuple_survival B M H (J i) hm hel (hJ i hi) hk hn q hsmall Z)
    (hv i hi)

/-- **Product inclusion for the raw flags.** For a finite set $T$ of labels and independent
activations at rate $q\in[0,1]$, the mass of activation vectors containing $T$ is $q^{|T|}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem raw_law {E : Type*} [Fintype E] [DecidableEq E] (q : I) (T : Finset E) :
    (∑ ω : E → Bool, if T ⊆ raw ω then atom q ω else 0) = (q : ℝ) ^ T.card := joint q T

end OneRoundMarginal

attribute [inherit_doc OneRoundMarginal.raw] OneRoundMarginal.raw.eq_1

end FourFiveColouring
