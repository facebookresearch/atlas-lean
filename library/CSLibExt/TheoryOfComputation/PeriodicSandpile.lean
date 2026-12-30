/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.AbelianSandpile
public import Mathlib.Data.Int.ModEq

/-!
# Periodicity and finite additions for sandpiles on ℤ³

Definitions of periodicity and periodicity with finite additions for integer-valued
configurations, and a finite input format for the three predictions without additions.
-/

public section

namespace Cslib.AbelianSandpileWanted

/-- **Periodic sandpile configurations.** A configuration $S : \mathbb{Z}^3 \to \mathbb{Z}$
is periodic if there are three positive integer periods $n_i$, one per coordinate, such that
$S(v)=S(w)$ whenever $v_i$ and $w_i$ are congruent modulo $n_i$ for every coordinate $i$.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three* (arXiv:1508.00161v2, §1, periodic sandpiles)][cairns2018sandpiles] (not read; unverified). -/
def IsPeriodicSandpile (S : SandpileConfig) : Prop :=
  ∃ n : Fin 3 → ℤ, (∀ i, 1 ≤ n i) ∧
    ∀ v w : SandpileVertex, (∀ i, v i ≡ w i [ZMOD n i]) → S v = S w

lemma isPeriodicSandpile_iff (S : SandpileConfig) :
    IsPeriodicSandpile S ↔ ∃ n : Fin 3 → ℤ, (∀ i, 1 ≤ n i) ∧
      ∀ v w : SandpileVertex, (∀ i, v i ≡ w i [ZMOD n i]) → S v = S w :=
  Iff.rfl

/-- **Finite additions to a periodic sandpile.** A configuration $S : \mathbb{Z}^3 \to
\mathbb{Z}$ is periodic-plus-finite if there is an integer-valued configuration $B$ with a
positive period in each coordinate such that $B(v) \le S(v)$ at every vertex $v$ and equality
holds outside a finite, possibly empty, set.

Source: [H. Cairns, *Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension
Three* (arXiv:1508.00161v2, §1, periodic+finite sandpiles)][cairns2018sandpiles]
(not read; unverified). -/
def IsPeriodicPlusFinite (S : SandpileConfig) : Prop :=
  ∃ B : SandpileConfig, IsPeriodicSandpile B ∧ (∀ v, B v ≤ S v) ∧ {v | B v ≠ S v}.Finite

lemma isPeriodicPlusFinite_iff (S : SandpileConfig) :
    IsPeriodicPlusFinite S ↔
      ∃ B : SandpileConfig, IsPeriodicSandpile B ∧ (∀ v, B v ≤ S v) ∧ {v | B v ≠ S v}.Finite :=
  Iff.rfl

/-- **Finite input for a periodic sandpile.** The input consists of three natural numbers
$a,b,c$ and a finite list of pairs of natural numbers. The periods are $a+1,b+1,c+1$ and each
pair $(p,q)$ encodes the integer $p-q$. -/
abbrev PeriodicSandpileCode := ℕ × ℕ × ℕ × List (ℕ × ℕ)

/-- **Decoding a periodic sandpile.** For input $(a,b,c,L)$ the period box has side lengths
$a+1,b+1,c+1$. At residues $(x,y,z)$ represented by their least nonnegative values, use the
difference of the first and second components of entry $((b+1)x+y)(c+1)+z$ of $L$, counting
from zero. Missing entries give zero and excess entries are ignored. There are no additions. -/
def PeriodicSandpileCode.decode (code : PeriodicSandpileCode) : PeriodicPlusFiniteSandpile :=
  let (a, b, c, values) := code
  { nx := a + 1
    ny := b + 1
    nz := c + 1
    nx_pos := Nat.succ_pos a
    ny_pos := Nat.succ_pos b
    nz_pos := Nat.succ_pos c
    base := fun x y z =>
      let i := (x.val * (b + 1) + y.val) * (c + 1) + z.val
      let (p, q) := values[i]?.getD (0, 0)
      (p : ℤ) - q
    additions := [] }

lemma PeriodicSandpileCode.decode_def (code : PeriodicSandpileCode) :
    code.decode =
      let (a, b, c, values) := code
      { nx := a + 1
        ny := b + 1
        nz := c + 1
        nx_pos := Nat.succ_pos a
        ny_pos := Nat.succ_pos b
        nz_pos := Nat.succ_pos c
        base := fun x y z =>
          let i := (x.val * (b + 1) + y.val) * (c + 1) + z.val
          let (p, q) := values[i]?.getD (0, 0)
          (p : ℤ) - q
        additions := [] } := by
  unfold PeriodicSandpileCode.decode
  rfl

@[simp] lemma PeriodicSandpileCode.decode_additions (code : PeriodicSandpileCode) :
    code.decode.additions = [] := by
  rw [decode_def]

end Cslib.AbelianSandpileWanted
