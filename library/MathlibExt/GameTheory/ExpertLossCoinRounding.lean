/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BernoulliProductTail
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Replacing expert losses by independent coin tosses

A full-information decision strategy chooses a probability distribution on experts after seeing
all losses from earlier rounds. Each loss in $[0,1]$ can be used as the bias of an independent
coin. Averaging a binary-history strategy on the past coins preserves the decider's expected
loss, but the expert selected in hindsight may benefit from rounding. The binary and $[0,1]$
games have the same minimax regret, written as the infimum of worst-case regret.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), author copy dated
13 December 2016, §18.5.1, Theorem 18.5.1 and Corollary 18.5.3, pp. 323–324. The minimax
comparison here assumes a positive number of experts; the finite-prefix measure identity is
proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExpertLossCoinRounding

open MeasureTheory ProbabilityTheory Convexity
open MathlibExt.Probability.Combinatorics.RandomSubset MathlibExt.Probability.BernoulliProductTail
open scoped unitInterval

variable {T n : ℕ}

/-- **Past coordinates.** Before round $t$, the decider sees losses at every expert in rounds
strictly earlier than $t$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, p. 323.
The book uses the losses observed in preceding rounds; their finite coordinate index is
defined here. -/
abbrev Past (n : ℕ) (t : Fin T) := {k : Fin T × Fin n // k.1 < t}

/-- **Causal expert policy.** For $T$ rounds, $n$ experts and loss alphabet $L$, a decision in
round $t$ maps the observed loss history to a mixed strategy over the experts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, p. 323.
The book gives the policy domains for binary and unit-interval losses. The arbitrary-alphabet
version is defined here. -/
abbrev Policy (T n : ℕ) (L : Type) := (t : Fin T) → (Past n t → L) → StdSimplex ℝ (Fin n)

/-- **Averaged policy.** Given past losses in $[0,1]$, each expert's weight is its expected
weight under the binary policy applied to independent coins with those past losses as biases.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1, p. 323. -/
noncomputable def averagePolicy (D : Policy T n Bool) : Policy T n I := fun t p => by
  let w (i : Fin n) := ∫ b, (D t b).weights i ∂randomSubsetLaw p
  refine ⟨Finsupp.equivFunOnFinite.symm w, fun i => ?_, ?_⟩
  · exact integral_nonneg fun b => (D t b).nonneg i
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ i, ∫ b, (D t b).weights i ∂randomSubsetLaw p = 1
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    calc
      _ = ∫ _ : Past n t → Bool, (1 : ℝ) ∂randomSubsetLaw p :=
        integral_congr_ae (.of_forall fun b => (D t b).total_of_fintype)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-- **Decider's cumulative loss.** Each round contributes the mixed strategy's weighted
average of that round's losses; $c$ reads a loss symbol as a real number.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1, pp. 323–324.
For binary or unit-interval losses the book sums weighted one-step losses. The arbitrary
loss-symbol conversion is defined here. -/
noncomputable def decisionLoss {L : Type} (c : L → ℝ) (D : Policy T n L)
    (z : Fin T × Fin n → L) : ℝ :=
  ∑ t, ∑ i, (D t (fun k => z k.val)).weights i * c (z (t, i))

/-- **Best fixed expert's loss.** For $n>0$, the comparator is the least cumulative loss of a
single expert over all rounds, not the sum of the least losses in each round. For $n=0$ the
empty real infimum is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1, p. 323, for a nonempty expert
set; the value at zero experts is this definition’s convention. -/
noncomputable def bestLoss (z : Fin T × Fin n → ℝ) : ℝ := ⨅ i, ∑ t, z (t, i)

/-- **Regret to the best fixed expert.** For a loss sequence $z$ with numerical values $c(z)$,
regret is the decider's cumulative mixed loss minus the best single expert's cumulative loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1, pp. 323–324.
The book compares decision loss to the best fixed expert in its two numerical alphabets.
Real-valued scoring of an arbitrary alphabet is defined here. -/
noncomputable def regret {L : Type} (c : L → ℝ) (D : Policy T n L) (z : Fin T × Fin n → L) : ℝ :=
  decisionLoss c D z - bestLoss (fun k => c (z k))

private theorem independent_bits {α : Type*} [Fintype α] (p : α → I) :
    iIndepFun (fun k (b : α → Bool) => b k) (randomSubsetLaw p) :=
  iIndepFun_pi (X := fun _ (b : Bool) => b) (fun _ => measurable_id.aemeasurable)

private theorem prefix_law (p : Fin T × Fin n → I) (t : Fin T) :
    (randomSubsetLaw p).map (fun b (k : Past n t) => b k.val) =
      randomSubsetLaw (fun k : Past n t => p k.val) := by
  have h := (independent_bits p).precomp (g := fun k : Past n t => k.val) Subtype.val_injective
  rw [h.map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)]
  unfold randomSubsetLaw
  congr 1
  funext k
  exact (measurePreserving_eval _ k.val).map_eq

private theorem weight_times_bit (D : Policy T n Bool) (p : Fin T × Fin n → I) (t : Fin T)
    (i : Fin n) :
    ∫ b, (D t (fun k => b k.val)).weights i * coordVar (t, i) b ∂randomSubsetLaw p =
      (averagePolicy D t (fun k => p k.val)).weights i * (p (t, i) : ℝ) := by
  let S : Set (Fin T × Fin n) := {k | k.1 < t}
  let R : Set (Fin T × Fin n) := {(t, i)}
  have hdis : Disjoint S R := by
    rw [Set.disjoint_singleton_right]
    exact lt_irrefl t
  have h := (independent_bits p).indepFun_set S R hdis (fun k => measurable_pi_apply k)
  let g (w : S → Bool) := (D t w).weights i
  let c (w : R → Bool) : ℝ := if w ⟨(t, i), rfl⟩ then 1 else 0
  have hind := h.comp (φ := g) (ψ := c) Measurable.of_discrete Measurable.of_discrete
  have hprod := hind.integral_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aestronglyMeasurable
  calc
    _ = (∫ b, g (fun k => b k.val) ∂randomSubsetLaw p) *
        (∫ b, coordVar (t, i) b ∂randomSubsetLaw p) := hprod
    _ = _ := by
      rw [integral_coordVar]
      congr 1
      change (∫ b, g (fun k => b k.val) ∂randomSubsetLaw p) =
        ∫ b, g b ∂randomSubsetLaw (fun k : Past n t => p k.val)
      rw [← prefix_law p t]
      exact (integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm

/-- **Rounding fractional losses to random bits.** For any finite horizon, nonempty finite
expert set, causal binary policy $D$ and deterministic loss array $p$ in $[0,1]$, let $B$ consist of
independent Bernoulli bits of means $p_{ti}$. The policy obtained by averaging $D$ over past
bits has cumulative loss equal to the expected binary decision loss. The expected best-expert
loss after rounding is at most the original best-expert loss. Consequently the regret of the
averaged policy is at most the expected regret of $D$ on $B$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, Theorem 18.5.1 and its proof, pp. 323–324. -/
theorem replacing_losses_by_coin_tosses [NeZero n] (D : Policy T n Bool)
    (p : Fin T × Fin n → I) :
    (∫ b, decisionLoss (fun v => if v then 1 else 0) D b ∂randomSubsetLaw p) =
        decisionLoss Subtype.val (averagePolicy D) p ∧
      (∫ b, bestLoss (fun k => coordVar k b) ∂randomSubsetLaw p) ≤ bestLoss (fun k => (p k).val) ∧
      regret Subtype.val (averagePolicy D) p ≤
        ∫ b, regret (fun v => if v then 1 else 0) D b ∂randomSubsetLaw p := by
  have hdec : (∫ b, decisionLoss (fun v => if v then 1 else 0) D b ∂randomSubsetLaw p) =
      decisionLoss Subtype.val (averagePolicy D) p := by
    unfold decisionLoss
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact Finset.sum_congr rfl fun i _ => weight_times_bit D p t i
  have hbest : (∫ b, bestLoss (fun k => coordVar k b) ∂randomSubsetLaw p) ≤
      bestLoss (fun k => (p k).val) := by
    apply le_ciInf
    intro i
    calc
      _ ≤ ∫ b, ∑ t, coordVar (t, i) b ∂randomSubsetLaw p :=
        integral_mono Integrable.of_finite Integrable.of_finite fun b => Finite.ciInf_le _ i
      _ = _ := by
        rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
        simp [integral_coordVar]
  refine ⟨hdec, hbest, ?_⟩
  unfold regret
  rw [integral_sub Integrable.of_finite Integrable.of_finite, hdec]
  exact sub_le_sub_left hbest _

private def bitLoss (b : Bool) : I := if b then 1 else 0

private theorem coe_bitLoss (b : Bool) : (bitLoss b : ℝ) = (if b then 1 else 0) := by
  cases b <;> rfl

private def restrictPolicy (D : Policy T n I) : Policy T n Bool :=
  fun t h => D t (fun k => bitLoss (h k))

private theorem regret_restrict (D : Policy T n I) (b : Fin T × Fin n → Bool) :
    regret (fun v => if v then 1 else 0) (restrictPolicy D) b =
      regret Subtype.val D (fun k => bitLoss (b k)) := by
  simp only [regret, decisionLoss, restrictPolicy, bestLoss, coe_bitLoss]

private theorem regret_bddAbove {L : Type} [NeZero n] (c : L → ℝ)
    (hc : ∀ v, c v ∈ Set.Icc 0 1) (D : Policy T n L) : BddAbove (Set.range (regret c D)) := by
  refine ⟨∑ _ : Fin T, (1 : ℝ), Set.forall_mem_range.mpr fun z => ?_⟩
  have hbest : 0 ≤ bestLoss (fun k => c (z k)) :=
    le_ciInf fun i => Finset.sum_nonneg fun t _ => (hc (z (t, i))).1
  refine (sub_le_self _ hbest).trans (Finset.sum_le_sum fun t _ => ?_)
  let q := D t (fun k => z k.val)
  calc
    ∑ i, q.weights i * c (z (t, i)) ≤ ∑ i, q.weights i := Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (q.nonneg i) (hc (z (t, i))).2
    _ = 1 := q.total_of_fintype

private theorem worstRegret_bddBelow {L : Type} [NeZero n] (c : L → ℝ)
    (hc : ∀ v, c v ∈ Set.Icc 0 1) {a : L} (ha : c a = 0) :
    BddBelow (Set.range fun D : Policy T n L => ⨆ z, regret c D z) := by
  refine ⟨0, Set.forall_mem_range.mpr fun D => ?_⟩
  have hz : regret c D (fun _ => a) = 0 := by simp [regret, decisionLoss, bestLoss, ha]
  exact hz ▸ le_ciSup (regret_bddAbove c hc D) (fun _ => a)

/-- **Binary losses suffice for minimax regret.** For $T$ rounds and $n>0$ experts, the infimum
across causal policies of the supremum of regret over all loss arrays is unchanged when both
the policy's input alphabet and the adversary's losses are restricted from $[0,1]$ to $\{0,1\}$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.1, Corollary 18.5.3, p. 324; infimum–supremum
formulation proved here. -/
theorem minimax_regret_eq_binary (T n : ℕ) [NeZero n] :
    (⨅ D : Policy T n I, ⨆ p, regret Subtype.val D p) =
      ⨅ D : Policy T n Bool, ⨆ b, regret (fun v => if v then 1 else 0) D b := by
  let c (b : Bool) : ℝ := if b then 1 else 0
  have hc (b) : c b ∈ Set.Icc 0 1 := by cases b <;> norm_num [c]
  have hp (v : I) : v.val ∈ Set.Icc 0 1 := v.property
  apply le_antisymm
  · apply le_ciInf
    intro D
    apply ciInf_le_of_le (worstRegret_bddBelow Subtype.val hp (a := (0 : I)) rfl) (averagePolicy D)
    apply ciSup_le
    intro p
    refine (replacing_losses_by_coin_tosses D p).2.2.trans ?_
    have h := integral_mono (μ := randomSubsetLaw p) Integrable.of_finite Integrable.of_finite
      (fun b => Finite.le_ciSup (regret c D) b)
    simpa only [integral_const, probReal_univ, one_smul] using h
  · apply le_ciInf
    intro D
    apply ciInf_le_of_le (worstRegret_bddBelow c hc (a := false) rfl) (restrictPolicy D)
    apply ciSup_le
    intro b
    rw [regret_restrict]
    exact le_ciSup (regret_bddAbove Subtype.val hp D) _

end MathlibExt.GameTheory.ExpertLossCoinRounding
