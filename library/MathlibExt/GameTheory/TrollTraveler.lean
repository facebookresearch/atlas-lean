/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# Troll and Traveler on series-parallel networks

Both players choose a complete source-to-sink path. The traveler pays the troll the sum of the
tolls on the edges common to their two paths. Resistances here are computed by series and
parallel reduction of a given two-terminal construction, not by a law for arbitrary networks.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Example 3.1.3 and Claim 3.1.5, pp. 56–58.
-/

@[expose] public section

namespace MathlibExt.GameTheory.TrollTraveler

open Convexity Finset LemkeHowsonWanted

noncomputable section

/-- **Two-terminal series-parallel network.** Each leaf is a separate directed road with a
strictly positive toll. Series composition joins the first sink to the second source; parallel
composition identifies the two sources and the two sinks.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Definition 3.1.4 (positive resistances and two terminals), p. 56,
and the series and parallel constructions on p. 57. The inductive representation is defined
here. -/
inductive Network where
  | edge (r : ℝ) (hr : 0 < r)
  | series (left right : Network)
  | parallel (left right : Network)

namespace Network

/-- **Pure route.** A single road has one path. A series path traverses a path in each child,
in order; a parallel path traverses a path in exactly one of the two children.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Example 3.1.3 and the constructions on pp. 56–57 (source-to-sink
routes). The finite product and disjoint-sum path types are defined here. -/
def Path : Network → Type
  | .edge .. => Unit
  | .series A B => A.Path × B.Path
  | .parallel A B => A.Path ⊕ B.Path

instance instFintypePath : (G : Network) → Fintype G.Path
  | .edge .. => inferInstanceAs (Fintype Unit)
  | .series A B =>
    letI := instFintypePath A
    letI := instFintypePath B
    inferInstanceAs (Fintype (A.Path × B.Path))
  | .parallel A B =>
    letI := instFintypePath A
    letI := instFintypePath B
    inferInstanceAs (Fintype (A.Path ⊕ B.Path))

/-- **Common-edge toll.** The traveler pays for each edge used by both paths: tolls add across
a series composition, and paths choosing different parallel branches have no common edge.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Example 3.1.3, p. 56. -/
def toll : (G : Network) → G.Path → G.Path → ℝ
  | .edge r _, _, _ => r
  | .series A B, p, q => A.toll p.1 q.1 + B.toll p.2 q.2
  | .parallel A _, .inl p, .inl q => A.toll p q
  | .parallel _ B, .inr p, .inr q => B.toll p q
  | .parallel _ _, .inl _, .inr _ | .parallel _ _, .inr _, .inl _ => 0

/-- **Series-parallel effective resistance.** A leaf has its edge resistance. Series resistances
add, while parallel resistances $R_1,R_2$ combine to $R_1R_2/(R_1+R_2)$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, p. 57 and Figure 3.3. -/
def resistance : Network → ℝ
  | .edge r _ => r
  | .series A B => A.resistance + B.resistance
  | .parallel A B => A.resistance * B.resistance / (A.resistance + B.resistance)

private theorem resistance_pos (G : Network) : 0 < G.resistance := by
  induction G with
  | edge r hr => exact hr
  | series _ _ ha hb => exact add_pos ha hb
  | parallel _ _ ha hb => exact div_pos (mul_pos ha hb) (add_pos ha hb)

/-- **Path probabilities for optimal play.** A leaf has mass one. Series probabilities multiply.
At a parallel junction choose the left or right child with probability $R_2/(R_1+R_2)$ or
$R_1/(R_1+R_2)$ respectively, i.e. proportionally to the child's effective conductance, and use
its own path distribution within that child.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Claim 3.1.5 and Figure 3.3, pp. 57–58 (conductance-proportional
branch choice and optimal play in the components). Independent sampling in series and the
resulting recursive mass on complete paths are the formulation here. -/
def mass : (G : Network) → G.Path → ℝ
  | .edge .., _ => 1
  | .series A B, p => A.mass p.1 * B.mass p.2
  | .parallel A B, .inl p => B.resistance / (A.resistance + B.resistance) * A.mass p
  | .parallel A B, .inr q => A.resistance / (A.resistance + B.resistance) * B.mass q

/-- **Nonnegative path weights.** Every complete path has nonnegative weight under conductance
branching.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Claim 3.1.5, pp. 57–58, specifies the component strategy and
branch probabilities. Nonnegativity of each weight in the recursive path law is proved here. -/
theorem mass_nonneg (G : Network) (p : G.Path) : 0 ≤ G.mass p := by
  induction G with
  | edge => exact zero_le_one
  | series A B ha hb => exact mul_nonneg (ha _) (hb _)
  | parallel A B ha hb =>
    have hs := (add_pos A.resistance_pos B.resistance_pos).le
    cases p with
    | inl x => exact mul_nonneg (div_nonneg B.resistance_pos.le hs) (ha x)
    | inr y => exact mul_nonneg (div_nonneg A.resistance_pos.le hs) (hb y)

/-- **Normalized path weights.** The recursive conductance weights sum to one over all complete
source-to-sink paths.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Claim 3.1.5, pp. 57–58, specifies the component strategy and
branch probabilities. The unit sum of the explicit complete-path weights is proved here. -/
theorem sum_mass (G : Network) : ∑ p, G.mass p = 1 := by
  induction G with
  | edge => change (∑ _ : Unit, (1 : ℝ)) = 1; simp
  | series A B ha hb =>
    change (∑ p : A.Path × B.Path, A.mass p.1 * B.mass p.2) = 1
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, ha, hb]
  | parallel A B ha hb =>
    rw [show (∑ p, (parallel A B).mass p) = _ from Fintype.sum_sum_type _]
    simp only [mass, ← Finset.mul_sum, ha, hb, mul_one, ← add_div, add_comm B.resistance]
    exact div_self (add_pos A.resistance_pos B.resistance_pos).ne'

/-- **Optimal mixed path strategy.** The probability distribution on complete paths with the
recursive conductance weights. The same distribution is used by the toll-maximizing troll and
the toll-minimizing traveler.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Claim 3.1.5, pp. 57–58 (the optimal conductance rule for each
player). Its realization as a finite simplex distribution on complete routes is constructed
here. -/
def strategy (G : Network) : StdSimplex ℝ G.Path :=
  StdSimplex.ofWeights G.mass G.mass_nonneg G.sum_mass

private theorem toll_comm (G : Network) (p q : G.Path) : G.toll p q = G.toll q p := by
  induction G with
  | edge => rfl
  | series _ _ ha hb => exact congrArg₂ (· + ·) (ha _ _) (hb _ _)
  | parallel A B ha hb => cases p <;> cases q <;> simp [toll, ha, hb]

private theorem average_series {α β : Type*} [Fintype α] [Fintype β]
    (a f : α → ℝ) (b g : β → ℝ) (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) :
    (∑ i, ∑ j, (a i * b j) * (f i + g j)) = (∑ i, a i * f i) + ∑ j, b j * g j := by
  simp_rw [show ∀ i j, a i * b j * (f i + g j) = a i * f i * b j + a i * (b j * g j) by
    intro i j; ring]
  simp only [sum_add_distrib, ← Finset.mul_sum, hb, mul_one, ← Finset.sum_mul, ha, one_mul]

private theorem pure_equalizer (G : Network) (q : G.Path) :
    ∑ p, G.mass p * G.toll p q = G.resistance := by
  induction G with
  | edge r _ => change (∑ _ : Unit, (1 : ℝ) * r) = r; simp
  | series A B ha hb =>
    obtain ⟨x, y⟩ := q
    change (∑ p : A.Path × B.Path,
      (A.mass p.1 * B.mass p.2) * (A.toll p.1 x + B.toll p.2 y)) = A.resistance + B.resistance
    rw [Fintype.sum_prod_type, average_series A.mass (A.toll · x) B.mass (B.toll · y)
      A.sum_mass B.sum_mass, ha, hb]
  | parallel A B ha hb =>
    rw [show (∑ p, (parallel A B).mass p * (parallel A B).toll p q) = _ from
      Fintype.sum_sum_type _]
    cases q with
    | inl x =>
      simp only [mass, toll, mul_zero, sum_const_zero, add_zero, mul_assoc, ← Finset.mul_sum, ha,
        resistance]
      ring
    | inr y =>
      simp only [mass, toll, mul_zero, sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum, hb,
        resistance]
      ring

/-- **The conductance strategy equalizes the expected toll.** If either player uses the recursive
path distribution, the expected sum of common-edge tolls equals the effective resistance against
every mixed strategy of the other player, including distributions correlating choices in series.
The two players choose their complete paths independently.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Example 3.1.3 and Claim 3.1.5, pp. 56–58, give the toll game,
value and optimal conductance rule. Exact equalization against every opposing mixed route law,
including dependence between its series choices, is proved here. -/
theorem expected_toll_eq_resistance (G : Network) (p : StdSimplex ℝ G.Path) :
    bilinPayoff G.toll G.strategy p = G.resistance ∧
      bilinPayoff G.toll p G.strategy = G.resistance := by
  constructor
  · rw [bilinPayoff_eq_right]
    simp only [strategy, StdSimplex.ofWeights_weights, G.pure_equalizer, ← sum_mul,
      p.total_of_fintype, one_mul]
  · rw [bilinPayoff_eq_left]
    have h x : (∑ y, G.toll x y * G.strategy.weights y) = G.resistance := by
      simpa only [strategy, StdSimplex.ofWeights_weights, G.toll_comm x, mul_comm (G.mass _)]
        using G.pure_equalizer x
    simp only [h, ← sum_mul, p.total_of_fintype, one_mul]

/-- **Value of Troll and Traveler.** On a two-terminal series-parallel network with positive
road tolls as resistances, the greatest expected toll the troll can guarantee and the least
expected toll the traveler can guarantee not to exceed are both the effective resistance.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §3.1.1, Claim 3.1.5, pp. 57–58. -/
theorem value_eq_resistance (G : Network) :
    IsGreatest {r : ℝ | ∃ p, ∀ q, r ≤ bilinPayoff G.toll p q} G.resistance ∧
      IsLeast {r : ℝ | ∃ q, ∀ p, bilinPayoff G.toll p q ≤ r} G.resistance := by
  constructor
  · refine ⟨⟨G.strategy, fun q => (G.expected_toll_eq_resistance q).1.ge⟩, ?_⟩
    rintro r ⟨p, hp⟩
    exact (hp G.strategy).trans_eq (G.expected_toll_eq_resistance p).2
  · refine ⟨⟨G.strategy, fun p => (G.expected_toll_eq_resistance p).2.le⟩, ?_⟩
    rintro r ⟨q, hq⟩
    exact (G.expected_toll_eq_resistance q).1.symm.trans_le (hq G.strategy)

end Network

end

end MathlibExt.GameTheory.TrollTraveler
