/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.ValenceMasking
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option

/-!
# Masked sampling laws for valence-masked graph generation

A sequential generator in the style of Liu, Allamanis, Brockschmidt and Gaunt grows a molecular
graph from a focus node `v`. Each step first draws a neighbour `u` of `v`, or the stop option, from
a softmax over the neighbours that pass the neighbour mask `NeighborAllowed` together with the stop
option, which is never masked. It then draws the order of the new bond from a second softmax, over
the orders that pass a label mask.

The label mask printed in the source compares the order only with the residual budget of the
target, and requires the order to be at least that budget. This file defines it
(`PrintedLabelAllowed`) and the mask with that inequality reversed (`ReversedTargetLabelAllowed`).
For the corrected two-sided mask `LabelAllowed` it defines the two separately normalized laws,
with arbitrary real weights in place of the exponentiated scores of the source, the law of a
whole step and the state each outcome reaches. Its theorems are wanted statements, targets
whose proofs are still to be written.

## Main definitions

* `PrintedLabelAllowed`: the printed label mask, `M_{v↔u} · 1(b*_u - b_u ≤ ℓ)`.
* `ReversedTargetLabelAllowed`: the printed label mask with its inequality reversed.
* `neighborScore`, `neighborNormalizer`, `neighborProb`: the masked neighbour scores with the
  unmasked stop option `none`, their sum, and the neighbour scores divided by that sum.
* `labelScore`, `labelNormalizer`, `labelProb`: the bond-order scores under the corrected mask,
  their sum, and the bond-order scores divided by that sum.
* `transitionProb`, `successor`: the product of the two quotients for a whole step, and the
  state each outcome reaches.

## Main statements

* `printedLabelAllowed_triple_of_implicitValence_eq_one`,
  `exists_printedLabelAllowed_not_isAdmissible`: with one unit of residual budget at each
  endpoint, the printed mask admits a triple bond, which breaks admissibility.
* `reversedTargetLabelAllowed_double_of_implicitValence`,
  `exists_reversedTargetLabelAllowed_not_isAdmissible`: with residual budgets `1` at the focus
  node and `2` at the target, the reversed mask admits a double bond, which breaks admissibility.
* `neighborNormalizer_pos`, `labelNormalizer_pos`: both normalizers are positive.
* `neighborProb_nonneg`, `sum_neighborProb`, `labelProb_nonneg`,
  `labelProb_single_add_double_add_triple`, `transitionProb_total`: the two laws are
  nonnegative and, with the law of a whole step, have total mass one.
* `neighborProb_some_eq_zero`, `labelProb_eq_zero`: masked choices have probability zero.
* `step_successor_of_transitionProb_pos`: from an open focus node, every outcome of positive
  probability is a `Step`.

## Implementation notes

The source writes both laws as softmaxes of learned scores. Here the exponentiated scores are
arbitrary real weights, `w` for the neighbour choice and `x u` for the order given the neighbour
`u`; the statements about positivity and mass assume only that the stop weight is positive, that
the weight of each allowed neighbour is nonnegative and that the weight of each allowed order is
positive. Division is that of `ℝ`, so a quotient by a zero normalizer is `0`. The corrected mask
`LabelAllowed`, the printed neighbour mask `NeighborAllowed` and `Step` are those of the module
`Domains.Chemistry.Cheminformatics.ValenceMasking`.

## References

* [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
  Autoencoders for Molecule Design* (§3, Eq. (1); §5.2, Eq. (3))][liu2019constrained]
-/

@[expose] public section

namespace WantedExt.Chemistry.ValenceMaskingWanted

open Domains.Chemistry.Cheminformatics.ValenceMolecularGraph

variable {V A : Type*} [Fintype V] [DecidableEq V]

/-! ### The printed label mask and its reversal -/

/-- **The printed label mask.** In a generator state `s` with valence budget `ν`, let `b_x` be
the explicit degree of an atom `x`, the sum of the orders of its bonds, and `b*_x` the budget `ν`
of its atom type. A bond of order `ℓ = k.val` from the focus atom `v` to an atom `u` passes this
mask when `u` passes the neighbour mask `NeighborAllowed` from `v` (`b_v < b*_v`, `b_u < b*_u`,
`v ≠ u`, `v` and `u` are not bonded and `u` is not closed) and `ℓ` is at least the residual budget
`b*_u - b_u` of `u`, its implicit valence. Nothing bounds `ℓ` by the residual budget of `v`.

Source: [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
Autoencoders for Molecule Design* (§5.2, after Eq. (3))][liu2019constrained]. -/
def PrintedLabelAllowed (ν : A → ℕ) (s : State V A) (v u : V) (k : BondOrder) : Prop :=
  NeighborAllowed ν s v u ∧ s.molecule.implicitValence ν u ≤ k.val

/-- **The printed label mask with its inequality reversed.** In a generator state `s` with
valence budget `ν`, let `b_x` be the explicit degree of an atom `x`, the sum of the orders of its
bonds, and `b*_x` the budget `ν` of its atom type. A bond of order `ℓ = k.val` from the focus atom
`v` to an atom `u` passes this mask when `u` passes the neighbour mask `NeighborAllowed` from `v`
(`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not closed) and `ℓ` is
at most the residual budget `b*_u - b_u` of `u`. Nothing bounds `ℓ` by the residual budget of `v`.

Source: introduced here, by reversing the inequality of the printed label mask of
[Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
Autoencoders for Molecule Design* (§5.2, after Eq. (3))][liu2019constrained]. -/
def ReversedTargetLabelAllowed (ν : A → ℕ) (s : State V A) (v u : V) (k : BondOrder) : Prop :=
  NeighborAllowed ν s v u ∧ k.val ≤ s.molecule.implicitValence ν u

/-- **The printed label mask admits a triple bond over budget.** In a generator state `s` with
valence budget `ν`, let `b_x` be the sum of the orders of the bonds at an atom `x` and `b*_x` the
budget `ν` of its atom type, and suppose the molecule is `ν`-admissible: `b_x ≤ b*_x` for every
atom. Let `v ≠ u` be atoms that are not bonded, with `u` not closed and residual budgets
`b*_v - b_v = b*_u - b_u = 1`. Then:

* the printed label mask allows a triple bond from `v` to `u`: `u` passes the neighbour mask
  from `v` (`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not
  closed) and `b*_u - b_u ≤ 3`;
* the corrected label mask, which needs `3 ≤ b*_v - b_v` and `3 ≤ b*_u - b_u` besides the
  neighbour mask, rejects it;
* setting the bond between `v` and `u` to a triple bond makes the molecule not `ν`-admissible.

Source: the printed label mask is that of [Q. Liu, M. Allamanis, M. Brockschmidt and
A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§5.2, after
Eq. (3))][liu2019constrained]. The source neither states nor proves this over-budget example. -/
theorem_wanted printedLabelAllowed_triple_of_implicitValence_eq_one {V A : Type*} [Fintype V]
    [DecidableEq V] {ν : A → ℕ} {s : State V A}
    {v u : V} (hs : s.molecule.IsAdmissible ν) (hne : v ≠ u) (hadj : ¬s.molecule.graph.Adj v u)
    (hu : u ∉ s.closed) (hv1 : s.molecule.implicitValence ν v = 1)
    (hu1 : s.molecule.implicitValence ν u = 1) :
    PrintedLabelAllowed ν s v u .triple ∧ ¬LabelAllowed ν s v u .triple ∧
      ¬(s.molecule.setBond hne (some .triple)).IsAdmissible ν

/-- **The reversed mask admits a double bond over budget.** In a generator state `s` with valence
budget `ν`, let `b_x` be the sum of the orders of the bonds at an atom `x` and `b*_x` the budget
`ν` of its atom type, and suppose the molecule is `ν`-admissible: `b_x ≤ b*_x` for every atom.
Let `v ≠ u` be atoms that are not bonded, with `u` not closed and residual budgets
`b*_v - b_v = 1` and `b*_u - b_u = 2`. Then:

* the printed label mask with its inequality reversed allows a double bond from `v` to `u`:
  `u` passes the neighbour mask from `v` (`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are
  not bonded and `u` is not closed) and `2 ≤ b*_u - b_u`;
* the corrected label mask, which needs `2 ≤ b*_v - b_v` and `2 ≤ b*_u - b_u` besides the
  neighbour mask, rejects it;
* setting the bond between `v` and `u` to a double bond makes the molecule not `ν`-admissible.

Source: the reversed mask reverses the printed label mask of [Q. Liu, M. Allamanis,
M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule
Design* (§5.2, after Eq. (3))][liu2019constrained]. The source neither states nor proves this
over-budget example. -/
theorem_wanted reversedTargetLabelAllowed_double_of_implicitValence {V A : Type*} [Fintype V]
    [DecidableEq V] {ν : A → ℕ} {s : State V A}
    {v u : V} (hs : s.molecule.IsAdmissible ν) (hne : v ≠ u) (hadj : ¬s.molecule.graph.Adj v u)
    (hu : u ∉ s.closed) (hv1 : s.molecule.implicitValence ν v = 1)
    (hu2 : s.molecule.implicitValence ν u = 2) :
    ReversedTargetLabelAllowed ν s v u .double ∧ ¬LabelAllowed ν s v u .double ∧
      ¬(s.molecule.setBond hne (some .double)).IsAdmissible ν

/-- **A state where the printed label mask admits a bond over budget.** Take atoms `0` and `1`
of a single atom type with budget `1`, and write `b_x` for the sum of the orders of the bonds at
an atom `x`. Some generator state on these two atoms has a molecule with `b_x ≤ 1` at both atoms,
in which:

* the printed label mask allows a triple bond from `0` to `1`: `b_0 < 1`, `b_1 < 1`, the atoms
  are not bonded, `1` is not closed, and `1 - b_1 ≤ 3`;
* the corrected label mask, which needs `3 ≤ 1 - b_0` and `3 ≤ 1 - b_1` besides the
  neighbour mask, rejects it;
* setting the bond between `0` and `1` to a triple bond gives a molecule in which some atom has
  `b_x > 1`.

Source: the printed label mask is that of [Q. Liu, M. Allamanis, M. Brockschmidt and
A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§5.2, after
Eq. (3))][liu2019constrained]. The source neither states nor proves this over-budget example. -/
theorem_wanted exists_printedLabelAllowed_not_isAdmissible :
    ∃ (s : State (Fin 2) Unit) (hne : (0 : Fin 2) ≠ 1),
      s.molecule.IsAdmissible (fun _ => 1) ∧ PrintedLabelAllowed (fun _ => 1) s 0 1 .triple ∧
        ¬LabelAllowed (fun _ => 1) s 0 1 .triple ∧
        ¬(s.molecule.setBond hne (some .triple)).IsAdmissible (fun _ => 1)

/-- **A state where the reversed mask admits a bond over budget.** Take atoms `0` and `1` whose
atom types `a : Fin 2` have budgets `a + 1`, and write `b_x` for the sum of the orders of the bonds
at an atom `x` and `b*_x` for the budget of its type. Some generator state on these two atoms has a
molecule with `b_x ≤ b*_x` at both atoms, in which:

* the printed label mask with its inequality reversed allows a double bond from `0` to `1`:
  `b_0 < b*_0`, `b_1 < b*_1`, the atoms are not bonded, `1` is not closed, and
  `2 ≤ b*_1 - b_1`;
* the corrected label mask, which needs `2 ≤ b*_0 - b_0` and `2 ≤ b*_1 - b_1` besides the
  neighbour mask, rejects it;
* setting the bond between `0` and `1` to a double bond gives a molecule in which some atom has
  `b_x > b*_x`.

Source: the reversed mask reverses the printed label mask of [Q. Liu, M. Allamanis,
M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule
Design* (§5.2, after Eq. (3))][liu2019constrained]. The source neither states nor proves this
over-budget example. -/
theorem_wanted exists_reversedTargetLabelAllowed_not_isAdmissible :
    ∃ (s : State (Fin 2) (Fin 2)) (hne : (0 : Fin 2) ≠ 1),
      s.molecule.IsAdmissible (fun a => a.val + 1) ∧
        ReversedTargetLabelAllowed (fun a => a.val + 1) s 0 1 .double ∧
        ¬LabelAllowed (fun a => a.val + 1) s 0 1 .double ∧
        ¬(s.molecule.setBond hne (some .double)).IsAdmissible (fun a => a.val + 1)

/-! ### The neighbour law -/

open Classical in
/-- **Neighbour scores.** With focus atom `v` and real weights `w` on the outcomes of the
neighbour choice, standing for the exponentiated scores `exp C(φ_{v,u})` of the source, the stop
option `none` scores `w none`: it is never masked. An atom `some u` scores `w (some u)` when `u`
passes the neighbour mask `NeighborAllowed` from `v`, and `0` otherwise: with `b_x` the sum of the
orders of the bonds at an atom `x` and `b*_x` the budget of its atom type, the mask requires
`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` not bonded, and `u` not closed.

Source: [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
Autoencoders for Molecule Design* (§3, Eq. (1); §5.2, Eq. (3))][liu2019constrained]. -/
noncomputable def neighborScore (ν : A → ℕ) (s : State V A) (v : V) (w : Option V → ℝ) :
    Option V → ℝ
  | none => w none
  | some u => if NeighborAllowed ν s v u then w (some u) else 0

/-- **The neighbour normalizer.** The sum, over the stop option and all atoms, of the neighbour
scores `neighborScore`: the stop weight `w none` plus the weights `w (some u)` of the atoms `u`
that pass the neighbour mask from `v`.

Source: [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
Autoencoders for Molecule Design* (§3, Eq. (1))][liu2019constrained]. -/
noncomputable def neighborNormalizer (ν : A → ℕ) (s : State V A) (v : V) (w : Option V → ℝ) :
    ℝ :=
  ∑ o, neighborScore ν s v w o

/-- **The neighbour law.** The value at the outcome `o`, the stop option `none` or an atom
`some u`, is its neighbour score `neighborScore` (`w none` for stopping, `w (some u)` for an atom
that passes the neighbour mask, `0` otherwise) divided by the neighbour normalizer, the sum of all
the scores. When the normalizer is `0`, every value is `0`, by the convention `x / 0 = 0`. For
arbitrary real weights the values need not form a probability law; the wanted statements
`neighborProb_nonneg` and `sum_neighborProb` say that with a positive stop weight and nonnegative
weights on the allowed atoms they are nonnegative and sum to `1`.

Source: [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
Autoencoders for Molecule Design* (§3, Eq. (1))][liu2019constrained]. -/
noncomputable def neighborProb (ν : A → ℕ) (s : State V A) (v : V) (w : Option V → ℝ)
    (o : Option V) : ℝ :=
  neighborScore ν s v w o / neighborNormalizer ν s v w

/-- **The neighbour normalizer is positive.** Fix a generator state, a focus atom `v` and real
weights `w` on the stop option `none` and on the atoms `some u`. With `b_x` the sum of the orders
of the bonds at an atom `x` and `b*_x` the budget of its atom type, say that `u` passes the
neighbour mask from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and
`u` is not closed. If `w none > 0` and `w (some u) ≥ 0` for every atom `u` that passes the mask,
then the sum of `w none` and of the weights `w (some u)` of the atoms that pass the mask is
positive.

Source: the neighbour softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design* (§3, Eq. (1); §5.2,
Eq. (3))][liu2019constrained]. The source neither states nor proves this positivity. -/
theorem_wanted neighborNormalizer_pos {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v : V} {w : Option V → ℝ}
    (hstop : 0 < w none) (hw : ∀ u, NeighborAllowed ν s v u → 0 ≤ w (some u)) :
    0 < neighborNormalizer ν s v w

/-- **Masked atoms have probability zero.** Fix a generator state, a focus atom `v` and real
weights `w` on the stop option `none` and on the atoms `some u`. With `b_x` the sum of the orders
of the bonds at an atom `x` and `b*_x` the budget of its atom type, say that `u` passes the
neighbour mask from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and
`u` is not closed. Score the stop option by `w none`, an atom that passes the mask by its weight
and any other atom by `0`. If `u` fails the mask, its score divided by the sum of all the scores
is `0`, whatever the weights; a zero sum gives `0` by the convention `x / 0 = 0`.

Source: the masked neighbour softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and
A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§3, Eq. (1);
§5.2, Eq. (3))][liu2019constrained]. The source does not state this as a result. -/
theorem_wanted neighborProb_some_eq_zero {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v u : V} (w : Option V → ℝ)
    (h : ¬NeighborAllowed ν s v u) : neighborProb ν s v w (some u) = 0

/-- **Neighbour probabilities are nonnegative.** Fix a generator state, a focus atom `v` and real
weights `w` on the stop option `none` and on the atoms `some u`. With `b_x` the sum of the orders
of the bonds at an atom `x` and `b*_x` the budget of its atom type, say that `u` passes the
neighbour mask from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and
`u` is not closed. Score the stop option by `w none`, an atom that passes the mask by its weight
and any other atom by `0`. If `w none > 0` and every atom that passes the mask has a nonnegative
weight, then every outcome's score divided by the sum of all the scores is nonnegative.

Source: the neighbour softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained]. The source neither states nor proves this for real weights. -/
theorem_wanted neighborProb_nonneg {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v : V} {w : Option V → ℝ}
    (hstop : 0 < w none) (hw : ∀ u, NeighborAllowed ν s v u → 0 ≤ w (some u)) (o : Option V) :
    0 ≤ neighborProb ν s v w o

/-- **The neighbour law has total mass one.** Fix a generator state, a focus atom `v` and real
weights `w` on the stop option `none` and on the atoms `some u`. With `b_x` the sum of the orders
of the bonds at an atom `x` and `b*_x` the budget of its atom type, say that `u` passes the
neighbour mask from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and
`u` is not closed. Score the stop option by `w none`, an atom that passes the mask by its weight
and any other atom by `0`. If `w none > 0` and every atom that passes the mask has a nonnegative
weight, then the scores divided by the sum of all the scores add up to `1` over the stop option
and all atoms.

Source: the neighbour softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained]. The source neither states nor proves this for real weights. -/
theorem_wanted sum_neighborProb {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v : V} {w : Option V → ℝ}
    (hstop : 0 < w none) (hw : ∀ u, NeighborAllowed ν s v u → 0 ≤ w (some u)) :
    ∑ o, neighborProb ν s v w o = 1

/-! ### The bond-order law -/

open Classical in
/-- **Bond-order scores.** For the focus atom `v`, an atom `u` and real weights `x` on the bond
orders, standing for the exponentiated scores `exp L_ℓ(φ_{v,u})` of the source, the order `k`
scores `x k` when it passes the corrected label mask `LabelAllowed`, and `0` otherwise. With `b_y`
the sum of the orders of the bonds at an atom `y` and `b*_y` the budget of its atom type, the mask
requires that `u` pass the neighbour mask from `v` (`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u`
not bonded, `u` not closed) and that `k.val ≤ b*_v - b_v` and `k.val ≤ b*_u - b_u`.

Source: introduced here, in the softmax form of [Q. Liu, M. Allamanis, M. Brockschmidt and
A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained], with the existing corrected label mask `LabelAllowed` in place of
the printed one. -/
noncomputable def labelScore (ν : A → ℕ) (s : State V A) (v u : V) (x : BondOrder → ℝ)
    (k : BondOrder) : ℝ :=
  if LabelAllowed ν s v u k then x k else 0

/-- **The bond-order normalizer.** The sum of the bond-order scores `labelScore` of the three
orders: the weights `x k` of the orders `k` that pass the corrected label mask.

Source: introduced here, as the normalizer of the softmax of [Q. Liu, M. Allamanis,
M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule
Design* (§3, Eq. (1))][liu2019constrained], with the existing corrected label mask `LabelAllowed`
in place of the printed one. -/
noncomputable def labelNormalizer (ν : A → ℕ) (s : State V A) (v u : V) (x : BondOrder → ℝ) : ℝ :=
  labelScore ν s v u x .single + labelScore ν s v u x .double + labelScore ν s v u x .triple

/-- **The bond-order law.** Given the atom `u`, the value at the order `k` is its bond-order score
`labelScore` (`x k` if `k` passes the corrected label mask, `0` otherwise) divided by the bond-order
normalizer, the sum of the scores of the three orders; it is normalized separately from the
neighbour law. When the normalizer is `0`, every value is `0`, by the convention `x / 0 = 0`. For
arbitrary real weights the values need not form a probability law; the wanted statements
`labelProb_nonneg` and `labelProb_single_add_double_add_triple` say that when `u` passes the
neighbour mask and the allowed orders have positive weights they are nonnegative and sum to `1`.

Source: introduced here, in the softmax form of [Q. Liu, M. Allamanis, M. Brockschmidt and
A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained], with the existing corrected label mask `LabelAllowed` in place of
the printed one. -/
noncomputable def labelProb (ν : A → ℕ) (s : State V A) (v u : V) (x : BondOrder → ℝ)
    (k : BondOrder) : ℝ :=
  labelScore ν s v u x k / labelNormalizer ν s v u x

/-- **The bond-order normalizer is positive.** Fix a generator state, a focus atom `v`, an atom
`u` and real weights `x` on the bond orders `1`, `2`, `3`. With `b_y` the sum of the orders of the
bonds at an atom `y` and `b*_y` the budget of its atom type, say that `u` passes the neighbour mask
from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not closed,
and that the order `k` passes the corrected label mask when moreover `k ≤ b*_v - b_v` and
`k ≤ b*_u - b_u`. If `u` passes the neighbour mask and `x k > 0` for every order `k` that passes the
corrected label mask, then the sum of the weights of the orders that pass it is positive.

Source: the bond-order softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design* (§3, Eq. (1); §5.2,
Eq. (3))][liu2019constrained], with the existing corrected label mask in place of the printed
one. The source neither states nor proves this positivity. -/
theorem_wanted labelNormalizer_pos {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v u : V} {x : BondOrder → ℝ}
    (hN : NeighborAllowed ν s v u) (hx : ∀ k, LabelAllowed ν s v u k → 0 < x k) :
    0 < labelNormalizer ν s v u x

/-- **Masked orders have probability zero.** Fix a generator state, a focus atom `v`, an atom `u`
and real weights `x` on the bond orders `1`, `2`, `3`. With `b_y` the sum of the orders of the
bonds at an atom `y` and `b*_y` the budget of its atom type, say that the order `k` passes the
corrected label mask when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded, `u` is
not closed, `k ≤ b*_v - b_v` and `k ≤ b*_u - b_u`. Score an order that passes the mask by its
weight and any other order by `0`. If `k` fails the mask, its score divided by the sum of the three
scores is `0`, whatever the weights; a zero sum gives `0` by the convention `x / 0 = 0`.

Source: the masked bond-order softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and
A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained], with the existing corrected label mask in place of the printed
one. The source does not state this as a result. -/
theorem_wanted labelProb_eq_zero {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v u : V} (x : BondOrder → ℝ)
    {k : BondOrder} (h : ¬LabelAllowed ν s v u k) : labelProb ν s v u x k = 0

/-- **Bond-order probabilities are nonnegative.** Fix a generator state, a focus atom `v`, an atom
`u` and real weights `x` on the bond orders `1`, `2`, `3`. With `b_y` the sum of the orders of the
bonds at an atom `y` and `b*_y` the budget of its atom type, say that `u` passes the neighbour mask
from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not closed,
and that the order `k` passes the corrected label mask when moreover `k ≤ b*_v - b_v` and
`k ≤ b*_u - b_u`. Score an order that passes the mask by its weight and any other order by `0`. If
`u` passes the neighbour mask and every order that passes the corrected label mask has a positive
weight, then every order's score divided by the sum of the three scores is nonnegative.

Source: the bond-order softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained], with the existing corrected label mask in place of the printed
one. The source neither states nor proves this for real weights. -/
theorem_wanted labelProb_nonneg {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v u : V} {x : BondOrder → ℝ}
    (hN : NeighborAllowed ν s v u) (hx : ∀ k, LabelAllowed ν s v u k → 0 < x k)
    (k : BondOrder) : 0 ≤ labelProb ν s v u x k

/-- **The bond-order law has total mass one.** Fix a generator state, a focus atom `v`, an atom
`u` and real weights `x` on the bond orders `1`, `2`, `3`. With `b_y` the sum of the orders of the
bonds at an atom `y` and `b*_y` the budget of its atom type, say that `u` passes the neighbour mask
from `v` when `b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not closed,
and that the order `k` passes the corrected label mask when moreover `k ≤ b*_v - b_v` and
`k ≤ b*_u - b_u`. Score an order that passes the mask by its weight and any other order by `0`. If
`u` passes the neighbour mask and every order that passes the corrected label mask has a positive
weight, then the scores of the three orders divided by their sum add up to `1`.

Source: the bond-order softmax is that of [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt,
*Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained], with the existing corrected label mask in place of the printed
one. The source neither states nor proves this for real weights. -/
theorem_wanted labelProb_single_add_double_add_triple {V A : Type*} [Fintype V] [DecidableEq V]
    {ν : A → ℕ} {s : State V A} {v u : V}
    {x : BondOrder → ℝ} (hN : NeighborAllowed ν s v u)
    (hx : ∀ k, LabelAllowed ν s v u k → 0 < x k) :
    labelProb ν s v u x .single + labelProb ν s v u x .double +
      labelProb ν s v u x .triple = 1

/-! ### The law of a whole step -/

/-- **The law of a step.** From the focus atom `v`, with neighbour weights `w` and order weights
`x u` for each atom `u`, the outcome `none`, stopping, has the value of the stop option under the
neighbour law `neighborProb`. The outcome `some (u, k)`, a bond of order `k` from `v` to `u`, has
the value of `u` under the neighbour law times that of `k` under the bond-order law `labelProb`
given `u`, computed with the weights `x u`. A factor whose normalizer is `0` is `0`, by the
convention `x / 0 = 0`. For arbitrary real weights the values need not form a probability law;
the wanted statement `transitionProb_total` says that with a positive stop weight, nonnegative
weights on the allowed atoms and positive weights on the allowed orders they sum to `1`.

Source: introduced here, as the product of the two separately normalized laws of [Q. Liu,
M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational Autoencoders for
Molecule Design* (§3, Eq. (1))][liu2019constrained], with the existing corrected label mask
`LabelAllowed` in place of the printed one. -/
noncomputable def transitionProb (ν : A → ℕ) (s : State V A) (v : V) (w : Option V → ℝ)
    (x : V → BondOrder → ℝ) : Option (V × BondOrder) → ℝ
  | none => neighborProb ν s v w none
  | some (u, k) => neighborProb ν s v w (some u) * labelProb ν s v u (x u) k

/-- **The state an outcome reaches.** From the state `s` with focus atom `v`, stopping keeps the
molecule and adds `v` to the closed atoms, and the outcome `some (u, k)` with `u ≠ v` sets the
bond between `v` and `u` to order `k` and keeps the closed atoms. The outcome `some (v, k)` leaves
`s` unchanged.

Source: [Q. Liu, M. Allamanis, M. Brockschmidt and A. L. Gaunt, *Constrained Graph Variational
Autoencoders for Molecule Design* (§3, Termination; §5.2)][liu2019constrained]. -/
def successor (s : State V A) (v : V) : Option (V × BondOrder) → State V A
  | none => ⟨s.molecule, insert v s.closed⟩
  | some (u, k) => if h : v = u then s else ⟨s.molecule.setBond h (some k), s.closed⟩

/-- **The law of a step has total mass one.** Fix a generator state, a focus atom `v`, real
weights `w` on the stop option `none` and the atoms `some u`, and for each atom `u` real weights
`x u` on the bond orders `1`, `2`, `3`. With `b_y` the sum of the orders of the bonds at an atom
`y` and `b*_y` the budget of its atom type, say that `u` passes the neighbour mask from `v` when
`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not closed, and that the
order `k` passes the corrected label mask when moreover `k ≤ b*_v - b_v` and `k ≤ b*_u - b_u`. The
neighbour law divides the score of each outcome (`w none` for stopping, `w (some u)` for an atom
that passes the neighbour mask, `0` otherwise) by the sum of all these scores; the bond-order law
given `u` divides the score of each order (`x u k` if it passes the corrected label mask, `0`
otherwise) by the sum of the three; a zero sum gives `0`. Give stopping its neighbour probability
and the bond of order `k` to `u` the product of the neighbour probability of `u` and the bond-order
probability of `k`. If `w none > 0`, every atom that passes the neighbour mask has a nonnegative
weight and every order that passes the corrected label mask has a positive weight, then the
probability of stopping plus the probabilities of all bonds is `1`.

Source: the two separately normalized laws are those of [Q. Liu, M. Allamanis, M. Brockschmidt
and A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§3,
Eq. (1))][liu2019constrained], with real weights in place of exponentiated scores and the
existing corrected label mask in place of the printed one. The source neither states nor proves
this for real weights. -/
theorem_wanted transitionProb_total {V A : Type*} [Fintype V] [DecidableEq V] {ν : A → ℕ}
    {s : State V A} {v : V} {w : Option V → ℝ}
    {x : V → BondOrder → ℝ} (hstop : 0 < w none)
    (hw : ∀ u, NeighborAllowed ν s v u → 0 ≤ w (some u))
    (hx : ∀ u k, LabelAllowed ν s v u k → 0 < x u k) :
    transitionProb ν s v w x none + ∑ u, (transitionProb ν s v w x (some (u, .single)) +
      transitionProb ν s v w x (some (u, .double)) +
        transitionProb ν s v w x (some (u, .triple))) = 1

/-- **Every outcome of positive probability is a step.** Fix a generator state `s` whose focus
atom `v` is not closed, any real weights `w` on the stop option and the atoms, and any real weights
`x u` on the bond orders for each atom `u`. With `b_y` the sum of the orders of the bonds at an atom
`y` and `b*_y` the budget of its atom type, an atom `u` passes the neighbour mask from `v` when
`b_v < b*_v`, `b_u < b*_u`, `v ≠ u`, `v` and `u` are not bonded and `u` is not closed, and an order
`k` passes the corrected label mask when moreover `k ≤ b*_v - b_v` and `k ≤ b*_u - b_u`. Give
stopping the probability `w none / Z` and a bond of order `k` to `u` the probability
`(w (some u) / Z) · (x u k / Z_u)`, where scores of masked choices are `0`, `Z` is the sum of the
neighbour scores, `Z_u` the sum of the three order scores, and a zero sum gives `0`. Every outcome
of positive probability reaches a state related to `s` by the transition relation `Step`:
stopping reaches the state with `v` added to the closed atoms, and a bond of order `k` to `u`
reaches the state with the bond between `v` and `u` set to order `k`. `Step` relates `s` to the
state that closes a non-closed atom, and to the state that sets the bond between a non-closed atom
and another atom to an order that passes the corrected label mask.

Source: the two separately normalized laws are those of [Q. Liu, M. Allamanis, M. Brockschmidt
and A. L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design* (§3, Eq. (1);
§5.2, Eq. (3))][liu2019constrained], with real weights in place of exponentiated scores and the
existing corrected label mask in place of the printed one. The source neither states nor proves
this. -/
theorem_wanted step_successor_of_transitionProb_pos {V A : Type*} [Fintype V] [DecidableEq V]
    {ν : A → ℕ} {s : State V A} {v : V}
    {w : Option V → ℝ} {x : V → BondOrder → ℝ} (hv : v ∉ s.closed)
    {o : Option (V × BondOrder)} (h : 0 < transitionProb ν s v w x o) :
    Step ν s (successor s v o)

end WantedExt.Chemistry.ValenceMaskingWanted
