/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Subgroup

import Mathlib.Logic.Equiv.Prod

/-!
# Coordinate-fiber sweeps on the binary cube

A slot is a Boolean word indexed by `Fin d`. For a fixed coordinate, each assignment to the
remaining coordinates indexes a two-slot fiber. One fair bit per fiber determines whether to
switch its slots or retain them. The resulting one-layer law is uniform on the subgroup fixing
every fiber setwise: `Equiv.Perm Bool` has cardinality `2` by `Fintype.card_perm`, and
its identity and swap act by XOR with `false` and `true`, respectively. An ordered list of
coordinates gives a sweep with fresh bits at each list position, even at repeated coordinates.
The empty list gives the identity.

The law is on permutations. For an injective list `x : Fin k ↪ (Fin d → Bool)`, the transition row
is a further `PMF.map (fun p ↦ x.trans p.toEmbedding)` on lists of the same length, not a law on
whole permutations. These rows give a `Kernel.ofFunOfCountable` using `PMF.toMeasure` on the
discrete list space. Uniform reference laws are `PMF.uniformFintype` on the respective carriers
(the marked-list carrier is nonempty when given a start). For the permutation Fourier average,
use `MathlibExt.RepresentationTheory.FourierTransformFiniteGroup.fourier` with a representation
of the group of slot permutations and the sweep weights converted to complex numbers.

A change of frame uses a slot equivalence at each endpoint. There is no identification with a
physical shuffle without specifying those equivalences.

## References

* OpenAI, [`BinarySweep.lean`, `Slot`, `coordinateLayer`, `binarySweep`, `binaryLaw` and
  `averageOperator` (lines 9–53)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinarySweep.lean#L9-L53).
  The pinned comparator uses all coordinates in increasing order and real mass functions;
  here the order is explicit and the law is a `PMF`.
-/

@[expose] public section

namespace ProbabilityTheory.BinaryCoordinateSweep

open scoped ENNReal

/-- **Coordinate-fiber sweep law on the binary cube.** For slots `Fin d → Bool` and a list
`order` of coordinates, sample one independent fair bit for each pair of a list position and an
assignment to the coordinates other than the coordinate at that position. At each layer XOR that
bit into the selected coordinate of every word in its fiber, leaving all other coordinates
unchanged. Push the uniform law on these bit tables forward along composition of the layers,
with the earliest acting first. Repetitions use independent bits; the empty list (the only order
in dimension zero) gives identity mass. This is a law on the full permutation group, before any
pushforward to the image of an injective marked list.

Taking `order = List.finRange d` gives the order of OpenAI's
[`BinarySweep.lean`, `coordinateLayer` through `binaryLaw` (lines 12–42)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BinarySweep.lean#L12-L42).
-/
noncomputable def sweepLaw {d : ℕ} (order : List (Fin d)) : PMF (Equiv.Perm (Fin d → Bool)) :=
  (PMF.uniformFintype
    ((k : Fin order.length) → ({i : Fin d // i ≠ order[k]} → Bool) → Equiv.Perm Bool)).map
    fun switches ↦
      (List.finRange order.length).foldl (fun p k ↦
        let split := (Equiv.funSplitAt order[k] Bool).trans
          ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
        p.trans (split.symm.permCongr (Equiv.Perm.sigmaCongrRight (switches k)))) (Equiv.refl _)

open scoped Classical in
/-- **Probability of a specified sweep permutation.** For any coordinate order, including repeats
or the empty list, sum over the switch tables indexed by layer position and off-coordinate word.
A table contributes the reciprocal of the number of tables if its chronological product equals
`p`, and zero otherwise. Thus the mass counts all realizations, including when different switch
tables give the same permutation. -/
theorem sweepLaw_apply {d : ℕ} (order : List (Fin d)) (p : Equiv.Perm (Fin d → Bool)) :
    let Switches := (k : Fin order.length) →
      ({i : Fin d // i ≠ order[k]} → Bool) → Equiv.Perm Bool
    sweepLaw order p = ∑' switches : Switches,
      if p = (List.finRange order.length).foldl (fun f k ↦
        let split := (Equiv.funSplitAt order[k] Bool).trans
          ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
        f.trans (split.symm.permCongr (Equiv.Perm.sigmaCongrRight (switches k)))) (Equiv.refl _)
      then (Fintype.card Switches : ℝ≥0∞)⁻¹ else 0 := by
  dsimp only
  rw [sweepLaw, PMF.map_apply]
  simp only [PMF.uniformFintype_apply]
  apply tsum_congr
  intro switches
  split <;> rfl

private theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  simp only [PMF.map_apply, PMF.uniformFintype_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    exact ite_eq_right (fun h ↦ ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm)))

/-- **Uniform law of a single coordinate layer.** For `j : Fin d`, splitting off the bit at `j`
identifies a word with a pair consisting of its off-`j` assignment and its `j`-bit. In these
coordinates, the layer law is the uniform distribution on the subgroup of permutations that
preserve each off-`j` assignment. The formula transports that uniform law back to cube slots;
on every two-slot fiber there are precisely two choices, the identity and the swap. -/
theorem sweepLaw_singleton (d : ℕ) (j : Fin d) :
    let split := (Equiv.funSplitAt j Bool).trans
      ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)
    let H := (Equiv.Perm.sigmaCongrRightHom (fun _ : ({i : Fin d // i ≠ j} → Bool) ↦ Bool)).range
    sweepLaw [j] = (PMF.uniformFintype H).map (fun p ↦ split.symm.permCongr p.val) := by
  dsimp only
  let f := Equiv.Perm.sigmaCongrRightHom (fun _ : ({i : Fin d // i ≠ j} → Bool) ↦ Bool)
  let u : Unique (Fin [j].length) := inferInstanceAs (Unique (Fin 1))
  let e : _ ≃ ↥f.range := (@Equiv.piUnique _ u (fun k : Fin [j].length ↦
    ({i : Fin d // i ≠ [j][k]} → Bool) → Equiv.Perm Bool)).trans
      (Equiv.ofInjective f Equiv.Perm.sigmaCongrRightHom_injective)
  rw [← uniform_map_equiv e, PMF.map_comp]
  rfl

/-- **Empty sweep.** In every dimension the full permutation law for an empty coordinate list
is the point mass at the identity. -/
@[simp] theorem sweepLaw_nil (d : ℕ) : sweepLaw ([] : List (Fin d)) = PMF.pure (Equiv.refl _) := by
  exact PMF.map_const _ _

/-- **Marked-list transitions in different frames.** Given input and output slot equivalences
from the binary cube into the same carrier `S`, the transition from an injective list `x` in `S`
can be formed in two ways. Push the full sweep law along the endpoint change of frame and then
apply the resulting permutations to `x`; or pull `x` back by the input equivalence, apply the
sweep on the cube, then push its marked-list image law forward by the output equivalence. When
both equivalences are the same, the full permutation transport is conjugation. -/
theorem map_sweepLaw_marked_frame {d k : ℕ} {S : Type*} (order : List (Fin d))
    (eIn eOut : (Fin d → Bool) ≃ S) (x : Fin k ↪ S) :
    ((sweepLaw order).map (fun p ↦ (eIn.symm.trans p).trans eOut)).map
        (fun p ↦ x.trans p.toEmbedding) =
      ((sweepLaw order).map (fun p ↦ (x.trans eIn.symm.toEmbedding).trans p.toEmbedding)).map
        (fun y ↦ y.trans eOut.toEmbedding) := by
  rw [PMF.map_comp, PMF.map_comp]
  rfl

end ProbabilityTheory.BinaryCoordinateSweep
