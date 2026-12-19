/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoModules
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public meta import Mathlib.Tactic

/-!
# Finite backward folds for arbitrary positive-period module extensions

For arbitrary modules \(M,N\), \(t:M\to M\), and word maps \(w_i:N\to M\),
fold the triangular recurrence backwards through a finite word. The length-\(d\)
fold is \(t^d m+\sum_{i<d}t^i w_i(c)\). Its difference from the initial
\(m\)-component is the actual finite kernel relation.

The tower uses actual successor maps \((m,c)\mapsto(t(m)+w_n(c),c)\).
Ring and module-carrier universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral

variable {R : Type uR} [Ring R]

/-- **The actual iterated endomorphism.** For \(t:M\to M\), use the
native bundled endomorphism power and its original forward morphism.

Source: derived here. -/
def power {M : ModuleCat.{vM} R} (t : M ⟶ M) (k : ℕ) : M ⟶ M :=
  ((End.of t) ^ k).asHom

/-- **Zero-fold iterate.** The native endomorphism power at zero is the
identity of the original module.

Source: derived here. -/
@[simp]
theorem power_zero {M : ModuleCat.{vM} R} (t : M ⟶ M) : power t 0 = 𝟙 M := rfl

/-- **Successor iterate.** The original forward map of \(t^{k+1}\) is
\(t^k\) followed by \(t\), using the native reversed-composition End product.

Source: derived here. -/
theorem power_succ {M : ModuleCat.{vM} R} (t : M ⟶ M) (k : ℕ) :
    power t (k + 1) = power t k ≫ t := by
  simpa only [power, pow_succ', End.mul_asHom]

/-- **The finite weighted word map.** Starting at \(i\), sum the actual
maps \(w_{i+j}\) followed by \(t^j\), for \(0\le j<k\). This fixes the
categorical order in the finite relation.

Source: derived here. -/
def wordSum {M N : ModuleCat.{vM} R} (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (k i : ℕ) : N ⟶ M :=
  ∑ j ∈ Finset.range k, w (i + j) ≫ power t j

/-- **The successor finite-word formula.** Remove the first word map,
shift the remaining word, and postcompose its sum by \(t\).

Source: derived here. -/
theorem wordSum_succ {M N : ModuleCat.{vM} R} (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (k i : ℕ) :
    wordSum t w (k + 1) i = wordSum t w k (i + 1) ≫ t + w i := by
  have he : ∀ j, w (i + (j + 1)) ≫ power t (j + 1) =
      (w ((i + 1) + j) ≫ power t j) ≫ t := by
    intro j
    rw [power_succ, ← Category.assoc]
    have hi : i + (j + 1) = (i + 1) + j := by omega
    rw [hi]
  change (∑ j ∈ Finset.range (k + 1), w (i + j) ≫ power t j) =
    (∑ j ∈ Finset.range k, w ((i + 1) + j) ≫ power t j) ≫ t + w i
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, power_zero, Category.comp_id]
  rw [Preadditive.sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact he j

/-- **Actual finite backward fold.** Its terminal value is the initial
\(m\), and each backward step applies \(t\) then adds the corresponding
original word map of the fixed \(c\)-component.

Source: derived here. -/
def backFold (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) : ℕ → ℕ → (PeriodTwo.middle M N ⟶ M)
  | 0, _ => PeriodTwo.first M N
  | k + 1, i => backFold M N t w k (i + 1) ≫ t + PeriodTwo.second M N ≫ w i

/-- **The actual power-and-word-sum fold formula.** The finite backward
fold on the original pair is first projection followed by \(t^k\), plus
second projection followed by \(\sum_{j<k}w_{i+j}t^j\).

Source: derived here. -/
theorem backFold_formula (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (k i : ℕ) :
    backFold M N t w k i = PeriodTwo.first M N ≫ power t k +
      PeriodTwo.second M N ≫ wordSum t w k i := by
  induction k generalizing i with
  | zero => simp [backFold, wordSum]
  | succ k ih =>
    rw [backFold, ih, wordSum_succ, power_succ, Preadditive.add_comp,
      Preadditive.comp_add]
    simp only [Category.assoc]
    abel

/-- **The actual finite-period relation.** On \(M\times N\), use
\((1-t^d)m-\sum_{i<d}t^i w_i(c)\), with its explicit original categorical
word order. This is a morphism, not an expected limit-model hypothesis.

Source: derived here. -/
def relation (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) : PeriodTwo.middle M N ⟶ M :=
  PeriodTwo.first M N ≫ (𝟙 M - power t d) - PeriodTwo.second M N ≫ wordSum t w d 0

/-- **The relation is the initial component minus its full backward fold.**
This equation follows from the proved finite power-and-word-sum formula.

Source: derived here. -/
theorem relation_eq_first_sub_fold (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) :
    relation M N t w d = PeriodTwo.first M N - backFold M N t w d 0 := by
  rw [relation, backFold_formula, Preadditive.comp_sub, Category.comp_id]
  abel

/-- **The actual finite-relation module kernel.** Retain the original
submodule of pairs satisfying the explicit length-\(d\) relation.

Source: derived here. -/
abbrev kernelModule (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) : ModuleCat.{vM} R :=
  ModuleCat.of R (relation M N t w d).hom.ker

/-- **The actual kernel inclusion.** Include the concrete relation
submodule into the original middle pair module.

Source: derived here. -/
def kernelIncl (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (d : ℕ) : kernelModule M N t w d ⟶ PeriodTwo.middle M N :=
  ModuleCat.ofHom (relation M N t w d).hom.ker.subtype

/-- **Actual arbitrary-word triangular bond.** For each \(n\), retain
\((m,c)\mapsto(t(m)+w_n(c),c)\) as a linear map of the original pair module.

Source: derived here. -/
def bond (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) : PeriodTwo.middle M N ⟶ PeriodTwo.middle M N :=
  ModuleCat.ofHom
    ((PeriodTwo.first M N ≫ t + PeriodTwo.second M N ≫ w n).hom.prod
      (PeriodTwo.second M N).hom)

/-- **The original arbitrary-word middle tower.** Use the supplied
triangular bonds as actual native successor maps of an inverse sequence.

Source: derived here. -/
def tower (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) : ℕᵒᵖ ⥤ ModuleCat.{vM} R :=
  Functor.ofOpSequence (X := fun _ => PeriodTwo.middle M N) (bond M N t w)

/-- **Actual native successor reader.** Each chosen successor morphism
of the arbitrary-word tower is exactly the original supplied triangular bond.

Source: derived here. -/
@[simp]
theorem tower_step (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w : ℕ → (N ⟶ M)) (n : ℕ) :
    (tower M N t w).map (homOfLE (Nat.le_succ n)).op = bond M N t w n :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

end CategoryTheory.Limits.PeriodicGeneral
