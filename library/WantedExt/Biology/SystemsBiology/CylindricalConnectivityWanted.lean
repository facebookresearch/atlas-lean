/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.WiringDiagramMinSets
public import Mathlib.Data.List.TFAE

/-!
# Cylindrical connectivity and unique min-sets

Which input sets of a discrete network node determine a unique minimal wiring diagram for
every output assignment: the characterization by cylindrical connectivity and its signed
Boolean form.

## References

* [A. Veliz-Cuba, V. Newsome-Slade and E. S. Dimitrova, *A unified approach to reverse
  engineering and data selection for unique network identification* (Theorems 4.9 and
  4.12)][velizcuba2022unified]
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.WiringDiagramMinSets

/-- **Unique min-sets of discrete data and cylindrical connectivity.** Let $p \ge 1$ and $n$
be natural numbers. Points are elements of $\{0, \dots, p-1\}^n$, with variables
$x_0, \dots, x_{n-1}$; data consist of an input set $V$ of points and an output assignment
$T : V \to \{0, \dots, p-1\}$. A set $W$ of variables is feasible when some function
$f : \{0, \dots, p-1\}^n \to \{0, \dots, p-1\}$ that depends only on the variables in $W$
agrees with $T$ on $V$, and a min-set is a feasible set minimal under inclusion. For the
order $0 < 1 < \dots < p-1$, a function is unate when it is monotone or antitone in each
variable; its signed support contains $x_i$ (activator) when it depends on $x_i$ and is
monotone in it, and $\bar x_i$ (inhibitor) when it depends on $x_i$ and is antitone in it. A
set of signed variables is signed feasible when it contains the signed support of a unate
function that agrees with $T$ on $V$, and a signed min-set is a minimal signed feasible set.
A cylinder is the set of points $s$ with $s_i = u_i$ for all $i$ in a fixed set $N$ of
coordinates, for a fixed point $u$; a set of points is connected when any two of its points
are joined inside it by a sequence whose consecutive points differ in exactly one coordinate
(the empty set is connected); $V$ is cylindrically connected when $C \cap V$ is connected for
every cylinder $C$.

1. For an input set $V$ the following are equivalent: (a) every output assignment has exactly
   one min-set; (b) for every cylinder $C$ and every connected $S \subsetneq C \cap V$ there is
   a connected $S'$ with $S \subsetneq S' \subseteq C \cap V$; (c) $V$ is cylindrically
   connected.
2. For $p = 2$ (Boolean data), conditions (a), (b) and (c) are also equivalent to: (d) every
   output assignment has at most one signed min-set. If moreover $V$ is cylindrically
   connected and $T$ is the restriction to $V$ of a unate function, there is exactly one
   signed min-set.

Source: [A. Veliz-Cuba, V. Newsome-Slade and E. S. Dimitrova, *A unified approach to reverse
engineering and data selection for unique network identification* (Theorems 4.9 and
4.12)][velizcuba2022unified], which are stated there for points of $\mathbb F^n$ over a finite
field $\mathbb F$ whose elements are ordered as $0 < 1 < 2 < \cdots$, Theorem 4.9 also for any
number of states (Section 1.1), and Theorem 4.12 for points of $\{0, 1\}^n$. -/
theorem_wanted unique_minSet_iff_isCylindricallyConnected :
    (∀ (p n : ℕ) [NeZero p] (V : Set (Fin n → Fin p)),
      [∀ T : V → Fin p, ∃! W, Minimal (IsFeasible V T) W,
        ∀ C, IsCylinder C → ∀ S ⊂ C ∩ V, IsHammingConnected S →
          ∃ S', S ⊂ S' ∧ S' ⊆ C ∩ V ∧ IsHammingConnected S',
        IsCylindricallyConnected V].TFAE) ∧
    (∀ (n : ℕ) (V : Set (Fin n → Fin 2)),
      [∀ T : V → Fin 2, ∃! W, Minimal (IsFeasible V T) W,
        ∀ C, IsCylinder C → ∀ S ⊂ C ∩ V, IsHammingConnected S →
          ∃ S', S ⊂ S' ∧ S' ⊆ C ∩ V ∧ IsHammingConnected S',
        IsCylindricallyConnected V,
        ∀ T : V → Fin 2, {W | Minimal (IsSignedFeasible V T) W}.Subsingleton].TFAE ∧
      (IsCylindricallyConnected V → ∀ f : (Fin n → Fin 2) → Fin 2, IsUnate f →
        ∃! W, Minimal (IsSignedFeasible V fun s => f s) W))

end Domains.Biology.SystemsBiology.WiringDiagramMinSets
