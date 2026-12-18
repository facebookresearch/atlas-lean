/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceRefinementIntervals
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceCoefficientNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# Composition of the original finite transported Roos comparison

A monotone partition of a finite interval composes the two actual defect maps.
The original cokernel projection then gives composition of the induced maps.
Repeated indices contribute zero-length intervals throughout.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Original bonding maps of the selected inverse sequence.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For monotone $r$, an inverse sequence $A$ and $a\le b$, the bonding map of
$r^*A$ is precisely $t^A_{r(a),r(b)}$.

Source: derived here.
-/
theorem bonding_subsequence (r : ℕ → ℕ) (hr : Monotone r) (A : ℕᵒᵖ ⥤ C)
    (a b : ℕ) (h : a ≤ b) :
    bonding (hr.functor.op ⋙ A) a b h = bonding A (r a) (r b) (hr h) := rfl

/-- **A finite monotone partition is the original transported interval sum.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For $A,r,a,k$ with $r$ monotone, write $I^A_{b,\ell}$ for `intervalSum`.
Then
$\sum_{j<k} I^A_{r(a+j),r(a+j+1)-r(a+j)};t^A_{r(a),r(a+j)}
=I^A_{r(a),r(a+k)-r(a)}$.

Source: derived here.
-/
theorem intervalSum_monotone_partition (A : ℕᵒᵖ ⥤ C) (r : ℕ → ℕ)
    (hr : Monotone r) (a k : ℕ) :
    (∑ j ∈ Finset.range k,
      intervalSum A (r (a + j)) (r (a + (j + 1)) - r (a + j)) ≫
        bonding A (r a) (r (a + j)) (hr (Nat.le_add_right a j))) =
      intervalSum A (r a) (r (a + k) - r a) := by
  induction k with
  | zero => simp only [Finset.sum_range_zero, Nat.add_zero, Nat.sub_self, intervalSum_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    exact (intervalSum_between_split A (r a) (r (a + k)) (r (a + (k + 1)))
      (hr (Nat.le_add_right a k)) (hr (Nat.add_le_add_left (Nat.le_succ k) a))).symm

/-- **Finite defects followed by a selected interval sum.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For monotone $r$ and $A$, the actual map $Q_r$ followed by the interval sum
of $r^*A$ equals the original interval between $r(a)$ and $r(a+k)$.

Source: derived here.
-/
theorem defectRestriction_intervalSum (r : ℕ → ℕ) (hr : Monotone r)
    (A : ℕᵒᵖ ⥤ C) (a k : ℕ) :
    defectRestriction r hr A ≫ intervalSum (hr.functor.op ⋙ A) a k =
      intervalSum A (r a) (r (a + k) - r a) := by
  rw [intervalSum, Preadditive.comp_sum]
  calc
    (∑ j ∈ Finset.range k,
        defectRestriction r hr A ≫
          transportedCoordinate (hr.functor.op ⋙ A) a (a + j)
            (Nat.le_add_right a j)) =
        ∑ j ∈ Finset.range k,
          intervalSum A (r (a + j)) (r (a + (j + 1)) - r (a + j)) ≫
            bonding A (r a) (r (a + j)) (hr (Nat.le_add_right a j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [transportedCoordinate, ← Category.assoc, defectRestriction_π,
        bonding_subsequence]
    _ = intervalSum A (r a) (r (a + k) - r a) :=
      intervalSum_monotone_partition A r hr a k

/-- **The two actual finite Roos maps compose in index order.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For monotone $r,s$ and an inverse sequence $A$,
$Q_r^A;Q_s^{r^*A}=Q_{r\circ s}^A$. The original products and zero-length
intervals are retained.

Source: derived here.
-/
theorem defectRestriction_comp (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) :
    defectRestriction r hr A ≫ defectRestriction s hs (hr.functor.op ⋙ A) =
      defectRestriction (r ∘ s) (hr.comp hs) A := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, defectRestriction_π, defectRestriction_intervalSum]
  have h : s n + (s (n + 1) - s n) = s (n + 1) := by
    have hs' := hs (Nat.le_succ n)
    omega
  simp only [h, Function.comp_apply]

/-- **The original identity schedule gives the identity defect map.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence.
For every inverse sequence $A$, $Q_{\mathrm{id}}^A=1_{P_A}$ because every
selected interval has length one.

Source: derived here.
-/
theorem defectRestriction_id (A : ℕᵒᵖ ⥤ C) :
    defectRestriction id monotone_id A = 𝟙 (sequentialProduct A) := by
  apply Pi.hom_ext
  intro n
  simp only [defectRestriction_π, id_eq, Nat.add_sub_cancel_left,
    intervalSum_one, Category.id_comp]

/-- **Composition descends through the original cokernel projections.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence. The cokernel statements also assume cokernels in $C$.
For monotone $r,s$, $A$ and cokernels in $C$,
$\lambda_r^A;\lambda_s^{r^*A}=\lambda_{r\circ s}^A$ on the actual
sequential-difference cokernels.

Source: derived here.
-/
theorem limOneRestriction_comp (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (A : ℕᵒᵖ ⥤ C) [HasCokernels C] :
    limOneRestriction r hr A ≫ limOneRestriction s hs (hr.functor.op ⋙ A) =
      limOneRestriction (r ∘ s) (hr.comp hs) A := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  calc
    sequentialLimOneπ A ≫
        (limOneRestriction r hr A ≫ limOneRestriction s hs (hr.functor.op ⋙ A)) =
        defectRestriction r hr A ≫
          (sequentialLimOneπ (hr.functor.op ⋙ A) ≫
            limOneRestriction s hs (hr.functor.op ⋙ A)) := by
      rw [← Category.assoc, limOneRestriction_projection, Category.assoc]
    _ = defectRestriction r hr A ≫
        (defectRestriction s hs (hr.functor.op ⋙ A) ≫
          sequentialLimOneπ ((hs.functor.op ⋙ hr.functor.op) ⋙ A)) := by
      rw [limOneRestriction_projection]
    _ = (defectRestriction r hr A ≫ defectRestriction s hs (hr.functor.op ⋙ A)) ≫
        sequentialLimOneπ ((hs.functor.op ⋙ hr.functor.op) ⋙ A) :=
      (Category.assoc _ _ _).symm
    _ = defectRestriction (r ∘ s) (hr.comp hs) A ≫
        sequentialLimOneπ ((hr.comp hs).functor.op ⋙ A) := by
      rw [defectRestriction_comp]
    _ = sequentialLimOneπ A ≫ limOneRestriction (r ∘ s) (hr.comp hs) A :=
      (limOneRestriction_projection (r ∘ s) (hr.comp hs) A).symm

/-- **Identity on the actual original Roos cokernel.**

Here $C$ is preadditive with countable products and $A:\mathbb N^{\mathrm{op}}\to C$ is an
inverse sequence. The cokernel statements also assume cokernels in $C$.
For every $A$ with cokernels, $\lambda_{\mathrm{id}}^A=1$; this follows
from the characteristic projection and the original identity defect map.

Source: derived here.
-/
theorem limOneRestriction_id (A : ℕᵒᵖ ⥤ C) [HasCokernels C] :
    limOneRestriction id monotone_id A = 𝟙 (sequentialLimOne A) := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  rw [limOneRestriction_projection, defectRestriction_id,
    Category.id_comp, Category.comp_id]

end CategoryTheory.Limits.SequentialSubsequence
