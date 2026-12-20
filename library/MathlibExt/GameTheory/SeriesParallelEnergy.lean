/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Energy certificates for recursively composed toll networks -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SeriesParallelEnergy

/-- **Series-parallel toll expression.** Each leaf is one link with a strictly positive real
toll. A series node carries the same demand through both children; a parallel node allows
the demand to be divided between its two children. Repeated leaves denote separate links.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5 and proof, pp. 57–58, use positive
resistances and series or parallel compositions. This expression type is defined here. -/
inductive Network where
  | edge (r : {x : ℝ // 0 < x})
  | series (a b : Network)
  | parallel (a b : Network)

/-- **Resistance of a toll expression.** A single edge retains its specified positive weight;
series composition adds the two resistances, while parallel composition takes their product
divided by their sum. Each expression consequently has positive finite resistance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5 and Figure 3.3, pp. 57–58, give
these compositions in their computation of the path game's value. -/
def resistance : Network → ℝ
  | .edge r => r.val
  | .series a b => resistance a + resistance b
  | .parallel a b => resistance a * resistance b / (resistance a + resistance b)

private theorem positive (T : Network) : 0 < resistance T := by
  induction T with
  | edge r => exact r.property
  | series a b ha hb => exact add_pos ha hb
  | parallel a b ha hb => exact div_pos (mul_pos ha hb) (add_pos ha hb)

/-- **Attainable flow energies.** A link of toll $r$ carrying demand $x≥0$ costs $rx²$. At a
series node add two attainable costs at the same demand. At a parallel node choose any left
amount $z∈[0,x]$, send $x-z$ right, and add the two attainable energies. This describes
flows, not probability distributions over the players' complete paths.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5, pp. 57–58, concerns expected path-game
payoff. The separate feasible-energy relation for arbitrary nonnegative flows is defined here. -/
inductive Feasible : Network → ℝ → ℝ → Prop where
  | edge (r : {x : ℝ // 0 < x}) (x : ℝ) (hx : 0 ≤ x) : Feasible (.edge r) x (r.val * x ^ 2)
  | series {a b x f g} : Feasible a x f → Feasible b x g → Feasible (.series a b) x (f + g)
  | parallel {a b x z f g} : z ∈ Set.Icc (0 : ℝ) x → Feasible a z f → Feasible b (x - z) g →
      Feasible (.parallel a b) x (f + g)

/-- **Exact penalty for a nonoptimal parallel split.** Let $A,B>0$ be the child resistances
and $x≥0$ the demand. The left demand minimizing the cost with optimal child flows is
$z_*=Bx/(A+B)$. The excess at any split $z$ is $(A+B)(z-z_*)²$. In particular there is
only one minimizing split, also when $x=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5, pp. 57–58, gives the conductance
weights for branching. The exact square penalty and uniqueness for flows are proved here. -/
theorem split_penalty (A B x : ℝ) (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ x) :
    let best := B * x / (A + B)
    best ∈ Set.Icc (0 : ℝ) x ∧ ∀ z : ℝ,
      A * z ^ 2 + B * (x - z) ^ 2 - A * B / (A + B) * x ^ 2 = (A + B) * (z - best) ^ 2 ∧
      (A * z ^ 2 + B * (x - z) ^ 2 = A * B / (A + B) * x ^ 2 ↔ z=best) := by
  intro best; have den := add_pos ha hb
  refine ⟨⟨by dsimp [best]; positivity,
    (div_le_iff₀ den).2 (by nlinarith [mul_nonneg ha.le hx])⟩, ?_⟩
  intro z
  have eq : A * z ^ 2 + B * (x - z) ^ 2 - A * B / (A + B) * x ^ 2 = (A + B) * (z - best) ^ 2 := by
    dsimp [best]; field_simp; ring
  refine ⟨eq,⟨?_, ?_⟩⟩
  · intro h; rw [h, sub_self] at eq
    have t := (mul_eq_zero.mp eq.symm).resolve_left den.ne'; exact sub_eq_zero.mp (by simpa using t)
  · rintro rfl; rw [sub_self] at eq; linarith

/-- **Every demand has an energy minimizer.** On every finite series-parallel toll expression
and for every nonnegative demand $x$, the least feasible flow energy is $R x²$, where $R$
is the recursively computed effective resistance. The proof constructs a flow attaining the
bound, so the statement concerns a minimum, not merely an infimum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Claim 3.1.5, pp. 57–58, identifies the game value
with effective resistance. The minimum-energy characterization for every demand is proved here. -/
theorem least_energy (T : Network) (x : ℝ) (hx : 0 ≤ x) :
    IsLeast {e : ℝ | Feasible T x e} (resistance T * x ^ 2) := by
  induction T generalizing x with
  | edge r => exact ⟨.edge r x hx, fun _ h => by cases h; exact le_rfl⟩
  | series a b ia ib =>
    have left := ia x hx; have right := ib x hx
    change IsLeast _ ((resistance a + resistance b) * x ^ 2); rw [add_mul]
    refine ⟨Feasible.series left.1 right.1, ?_⟩
    intro _ h; cases h with | series f g => exact add_le_add (left.2 f) (right.2 g)
  | parallel a b ia ib =>
    let A := resistance a; let B := resistance b; let z := B * x / (A + B)
    have cut := split_penalty A B x (positive a) (positive b) hx
    have optimal := (cut.2 z).2.2 rfl
    change IsLeast _ (A * B / (A + B) * x ^ 2); constructor
    · rw [← optimal]
      exact Feasible.parallel cut.1 (ia z cut.1.1).1 (ib _ (sub_nonneg.mpr cut.1.2)).1
    · intro E h; cases h with
      | @parallel _ _ _ v f g hv left right =>
        have le := add_le_add ((ia _ hv.1).2 left) ((ib _ (sub_nonneg.mpr hv.2)).2 right)
        change A * v ^ 2 + B * (x - v) ^ 2 ≤ f + g at le
        nlinarith [(cut.2 v).1,
          mul_nonneg (add_pos (positive a) (positive b)).le (sq_nonneg (v - z))]

end MathlibExt.GameTheory.SeriesParallelEnergy
