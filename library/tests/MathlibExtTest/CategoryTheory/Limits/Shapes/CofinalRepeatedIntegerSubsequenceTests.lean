/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.SequentialSubsequenceIntegerTests
meta import Lean.Elab.Tactic.Omega

/-!
# Repeated integer cutoffs and actual normalized sparse primitives

The cutoff floor(n/2) repeats every stage. Selecting even stages produces the
ordinary cutoff n. The new comparison uses the actual original cutoff towers,
product restrictions and finite Roos inverses, and it retains arbitrary
integer coefficient maps. The repeated index is not replaced by a strict one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence
open MathlibExtTest.SequentialSubsequenceInteger

namespace MathlibExtTest.CofinalRepeatedIntegerSubsequence

/-- **Original repeated integer cutoff.**
$c(n)=\lfloor n/2\rfloor\in\mathbb Z$ has values $0,0,1,1,2,2,\ldots$.

Source: derived here.
-/
def c (n : ℕ) : ℤ := (n / 2 : ℕ)

/-- **Monotonicity of the actual repeated cutoff.**
For $n\le m$, $c(n)\le c(m)$. Equal adjacent values are retained.

Source: derived here.
-/
theorem hc : Monotone c := by
  intro n m h
  dsimp [c]
  exact Nat.cast_le.mpr (Nat.div_le_div_right h)

/-- **Cofinality of the actual repeated cutoff.**
For every $z\in\mathbb Z$ there is $n$ with $z<c(n)$.
The witness $2(z^{+}+1)$ uses the original repeated cutoff.

Source: derived here.
-/
theorem hcc : ∀ z : ℤ, ∃ n : ℕ, z < c n := by
  intro z
  refine ⟨2 * (z.toNat + 1), ?_⟩
  dsimp [c]
  have hz : z ≤ (z.toNat : ℤ) := Int.self_le_toNat z
  omega

/-- **Even stages recover the ordinary integer cutoff.**
For the original repeated cutoff $c$ and $r(n)=2n$,
$c(r(n))=n$ as an equality of integer cutoffs.

Source: derived here.
-/
theorem c_even (n : ℕ) : c (evenIndex n) = (n : ℤ) := by
  dsimp [c, evenIndex]
  omega

/-- **The repeated tower is literally reindexed, not replaced.**
For the constant integer family $A_z=\mathbb Z$, the original repeated-cutoff
tower restricted to $r(n)=2n$ equals the same family tower with cutoff $c\circ r$.
The equality retains every zero-prepending map.

Source: derived here.
-/
theorem repeatedTower_reindex :
    evenIndex_monotone.functor.op ⋙ cofinalIntegerProductTailTower (fun _ => Z) c hc =
      cofinalIntegerProductTailTower (fun _ => Z) (c ∘ evenIndex) (hc.comp evenIndex_monotone) :=
  cutoffTower_reindex (fun _ => Z) c hc evenIndex evenIndex_monotone

/-- **Actual normalized repeated-cutoff primitive comparison.**
For $A_z=\mathbb Z$, repeated $c$ and $r(n)=2n$, the actual finite inverses
satisfy $I_c;R_r=Q_r;I_{cr}$. Both cutoffs are cofinal with their displayed
witnesses, and the equation is on the original product objects.

Source: derived here.
-/
theorem repeatedInverse_square :
    cofinalIntegerProductTailRoosInverse (fun _ => Z) c hc hcc ≫
        cutoffProductRestriction (fun _ => Z) c hc evenIndex evenIndex_monotone =
      cutoffDefectRestriction (fun _ => Z) c hc evenIndex evenIndex_monotone ≫
        cofinalIntegerProductTailRoosInverse (fun _ => Z) (c ∘ evenIndex)
          (hc.comp evenIndex_monotone)
          (cutoff_comp_cofinal c hc hcc evenIndex evenIndex_cofinal) :=
  cutoffInverse_restriction (fun _ => Z) c hc hcc evenIndex evenIndex_monotone evenIndex_cofinal

/-- **Actual sparse restriction retains scalar-two coefficients.**
For the original integer family and repeated $c$, take
$\alpha_z=2\,\mathrm{id}_{\mathbb Z}$. Then the original product maps satisfy
$P(T_c\alpha);R_r=R_r;P(T_{cr}\alpha)$ for $r(n)=2n$.
No coefficient is assumed invertible.

Source: derived here.
-/
theorem repeated_scalarTwo_square :
    sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc
      (fun _ => (2 : ℕ) • 𝟙 Z)) ≫
        cutoffProductRestriction (fun _ => Z) c hc evenIndex evenIndex_monotone =
      cutoffProductRestriction (fun _ => Z) c hc evenIndex evenIndex_monotone ≫
        sequentialProductMap (cofinalIntegerProductTailCoefficientMap
          (c ∘ evenIndex) (hc.comp evenIndex_monotone) (fun _ => (2 : ℕ) • 𝟙 Z)) :=
  cutoffSubsequence_product_coefficient c hc evenIndex evenIndex_monotone (fun _ => (2 : ℕ) • 𝟙 Z)

end MathlibExtTest.CofinalRepeatedIntegerSubsequence
