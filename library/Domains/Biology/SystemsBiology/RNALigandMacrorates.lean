/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.EquilibriumCoarseRate
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.NNReal.Defs

/-! # Macrorates of a ligand-coupled RNA folding landscape

The microstates are the disjoint union of all free conformations and the pocket-bearing
conformations tagged as bound. In particular a conformation without a binding pocket has
no bound counterpart. A macrostate is any finite set, not necessarily a gradient basin.

Sources: F. Kühnl, P. F. Stadler and S. Will, *Tractable RNA–ligand interaction kinetics*
(2017), Methods and Lemmas 1–3. https://doi.org/10.1186/s12859-017-1823-5
-/

@[expose] public section

namespace RNALigand

open FiniteKinetics Function
open scoped NNReal

/-- A ligand landscape on a type `X` of monomer conformations consists of a pocket predicate,
a simple graph of elementary conformational moves, real monomer energies, a negative binding
energy, a positive inverse temperature and three nonnegative rate prefactors. Only finite
macrostates are summed, so the ambient type need not itself be finite.

Sources: Kühnl, Stadler and Will, *Tractable RNA–ligand interaction kinetics* (2017), Methods. -/
structure Landscape (X : Type*) where
  /-- The predicate defining the subset of monomer conformations that can bind the ligand.

Sources: Kühnl, Stadler and Will (2017), Methods, the set `X⁺`. -/
  pocket : X → Prop
  /-- The undirected, loopless graph on `X` of one-base-pair insertions or deletions,
  supplied as data; its restriction to pocket conformations gives the bound folding moves.

Sources: Kühnl, Stadler and Will (2017), Methods, elementary moves. -/
  moves : SimpleGraph X
  /-- The real free energy of each unbound conformation of `X`.

Sources: Kühnl, Stadler and Will (2017), Methods, monomer energies. -/
  energy : X → ℝ
  /-- The constant energy shift `θ < 0` upon ligand binding.

Sources: Kühnl, Stadler and Will (2017), Methods, dimer energies. -/
  binding : {θ : ℝ // θ < 0}
  /-- The positive inverse thermal energy `b = 1/(RT)`, used as a single parameter.

Sources: Kühnl, Stadler and Will (2017), Methods, inverse temperature. -/
  invTemp : {b : ℝ // 0 < b}
  /-- The nonnegative conformational prefactor `A_R`, common to free and bound folding moves.

Sources: Kühnl, Stadler and Will (2017), Methods, reaction-specific factors. -/
  folding : ℝ≥0
  /-- The nonnegative association prefactor `A_a` for a monomer binding its ligand.

Sources: Kühnl, Stadler and Will (2017), Methods, reaction-specific factors. -/
  association : ℝ≥0
  /-- The nonnegative dissociation prefactor `A_d` for a bound conformation losing its ligand.

Sources: Kühnl, Stadler and Will (2017), Methods, reaction-specific factors. -/
  dissociation : ℝ≥0

namespace Landscape

variable {X : Type*} (M : Landscape X)

/-- The microstates of `M` are the disjoint union of `X` (free) and the subtype of
conformations satisfying `M.pocket` (bound). Binding changes the tag, not the conformation.

Sources: Kühnl, Stadler and Will (2017), Methods, monomer and dimer microstates. -/
abbrev State := X ⊕ {x // M.pocket x}

/-- A free conformation `x` has energy `E(x)`; the bound copy of a pocket conformation `x`
has energy `E(x) + θ`, for the landscape's constant negative binding energy `θ`.

Sources: Kühnl, Stadler and Will (2017), Methods, dimer energy. -/
noncomputable def stateEnergy : M.State → ℝ
  | .inl x => M.energy x
  | .inr x => M.energy x + M.binding.val

/-- The unnormalized Boltzmann weight of a free or bound state `x` in `M` is
`exp(-b E(x))`, using the energy of the tagged state and positive inverse temperature `b`.

Sources: Kühnl, Stadler and Will (2017), Methods, Boltzmann probabilities. -/
noncomputable def weight (x : M.State) : ℝ := Real.exp (-M.invTemp.val * M.stateEnergy x)

/-- For any finite set `s` of unbound conformations, `Z[s]` is the sum of their
Boltzmann weights at the landscape's inverse temperature, zero for the empty set.

Sources: Kühnl, Stadler and Will (2017), Methods, restricted partition function. -/
noncomputable def partition (s : Finset X) : ℝ := ∑ x ∈ s, M.weight (.inl x)

/-- On a folding edge within either layer the prefactor is `A_R`; on a change of tag at
the same pocket conformation it is `A_a` going to bound and `A_d` going to free. The
microrate is that prefactor times `exp(-b (max(E(x), E(y)) - E(x)))`, zero on all other
pairs (self-pairs included). Bound energies include the negative binding shift.

Sources: Kühnl, Stadler and Will (2017), Methods, Metropolis microrate constants. -/
noncomputable def microRate (x y : M.State) : ℝ := by
  classical
  let a : ℝ≥0 := match x, y with
    | .inl i, .inl j => if M.moves.Adj i j then M.folding else 0
    | .inr i, .inr j => if M.moves.Adj i.val j.val then M.folding else 0
    | .inl i, .inr j => if i = j.val then M.association else 0
    | .inr i, .inl j => if i.val = j then M.dissociation else 0
  exact a.val * Real.exp (-M.invTemp.val * (max (M.stateEnergy x) (M.stateEnergy y) -
    M.stateEnergy x))

/-- For any two pocket conformations `x, y`, the bound-to-bound microrate equals the
free-to-free microrate, including for non-neighbors. Both layers use the same folding
graph and prefactor, and the bound energies differ from the free energies by a constant.

Sources: Kühnl, Stadler and Will (2017), Lemma 1, microrates. -/
theorem dimer_microRate (x y : {x // M.pocket x}) :
    M.microRate (.inr x) (.inr y) = M.microRate (.inl x.val) (.inl y.val) := by
  simp [microRate, stateEnergy, max_add_add_right]

private theorem free_conditionalWeight (s : Finset X) (x : X) :
    conditionalWeight M.weight (s.map Embedding.inl) (.inl x) =
      conditionalWeight (fun i => M.weight (.inl i)) s x :=
  conditionalWeight_map Embedding.inl M.weight s x

/-- At inverse temperature `b > 0`, suppose every pocket conformation has bound energy
`E(x) + θ` for the same `θ < 0`. For any finite set `s` of pocket conformations and any
pocket conformation `x`, the conditional Boltzmann weights of its bound and free copies in
the corresponding copies of `s` are equal. Both are zero if `x ∉ s`, even when `s` is empty.

Sources: Kühnl, Stadler and Will (2017), Lemma 1, conditional probabilities. -/
theorem dimer_conditionalWeight (s : Finset {x // M.pocket x}) (x : {x // M.pocket x}) :
    conditionalWeight M.weight (s.map Embedding.inr) (.inr x) =
      conditionalWeight M.weight ((s.map (Embedding.subtype M.pocket)).map Embedding.inl)
        (.inl x.val) := by
  rw [M.free_conditionalWeight]
  calc
    _ = conditionalWeight (fun i => M.weight (.inr i)) s x :=
      conditionalWeight_map Embedding.inr M.weight s x
    _ = conditionalWeight (fun i : {v // M.pocket v} => M.weight (.inl i.val)) s x := by
      simpa only [weight, stateEnergy, mul_add, Real.exp_add] using
        conditionalWeight_mul (fun i : {v // M.pocket v} => M.weight (.inl i.val))
          (Real.exp_ne_zero (-M.invTemp.val * M.binding.val)) s x
    _ = _ := (conditionalWeight_map (Embedding.subtype M.pocket)
      (fun i => M.weight (.inl i)) s x).symm

/-- Let `s, t` be finite sets of pocket conformations. Assume both layers use the same
inverse temperature `b > 0`, the same folding edges on pocket conformations and the same
nonnegative folding prefactor `A_R`. Every pocket conformation has bound energy `E(x) + θ`
for one constant `θ < 0`. Then the Metropolis macrorate between the bound copies of `s, t`
equals that between their free copies, even for overlapping or empty sets.

Sources: Kühnl, Stadler and Will (2017), Lemma 1, macrorates. -/
theorem dimer_coarseRate (s t : Finset {x // M.pocket x}) :
    coarseRate M.weight M.microRate (s.map Embedding.inr) (t.map Embedding.inr) =
      coarseRate M.weight M.microRate ((s.map (Embedding.subtype M.pocket)).map Embedding.inl)
        ((t.map (Embedding.subtype M.pocket)).map Embedding.inl) := by
  simp only [coarseRate, Finset.sum_map, Embedding.inl_apply, Embedding.inr_apply,
    Embedding.subtype_apply, M.dimer_conditionalWeight, M.dimer_microRate]

/-- Let `X` have decidable equality (`DecidableEq X`), and let `x` be free and `y` a
pocket conformation. Binding preserves the conformation and lowers its energy by adding
`θ < 0`. At inverse temperature `b > 0` the Metropolis microrate from `x` to bound `y`
is the nonnegative association prefactor `A_a` if `x = y`, and zero otherwise.

Sources: Kühnl, Stadler and Will (2017), Lemma 2, association. -/
theorem association_microRate [DecidableEq X] (x : X) (y : {v // M.pocket v}) :
    M.microRate (.inl x) (.inr y) = if x = y.val then (M.association : ℝ) else 0 := by
  by_cases h : x = y.val
  · subst x
    have he : M.energy y + M.binding.val ≤ M.energy y := le_of_lt (by simpa using M.binding.prop)
    simp [microRate, stateEnergy, max_eq_left he]
  · simp [microRate, h]

/-- Let `X` have decidable equality (`DecidableEq X`), `x` be a pocket conformation and
`y` a free conformation. Unbinding preserves the conformation and takes its energy from
`E(x) + θ` to `E(x)`, where `θ < 0`. For inverse temperature `b > 0` and nonnegative
dissociation prefactor `A_d`, the microrate is `A_d exp(bθ)` if `x = y` and zero otherwise.

Sources: Kühnl, Stadler and Will (2017), Lemma 2, dissociation. -/
theorem dissociation_microRate [DecidableEq X] (x : {v // M.pocket v}) (y : X) :
    M.microRate (.inr x) (.inl y) =
      if x.val = y then (M.dissociation : ℝ) * Real.exp (M.invTemp.val * M.binding.val) else 0 := by
  by_cases h : x.val = y
  · subst y
    have he : M.energy x + M.binding.val ≤ M.energy x := le_of_lt (by simpa using M.binding.prop)
    simp [microRate, stateEnergy, max_eq_right he]
  · simp [microRate, h]

/-- Let `X` have decidable equality (`DecidableEq X`), `s` be a finite free macrostate,
and `t` a finite set of pocket conformations. Binding is possible only at a matching
conformation and is downhill: the bound energy is `E(x) + θ` for fixed `θ < 0`. With
nonnegative association prefactor `A_a` and Boltzmann weights at inverse temperature `b > 0`,
the rate from free `s` to bound `t` is `A_a (Z[s ∩ t] / Z[s])`. The intersection uses
unbound conformations; a zero denominator gives zero.

Sources: Kühnl, Stadler and Will (2017), Lemma 3, association. -/
theorem association_coarseRate [DecidableEq X] (s : Finset X) (t : Finset {x // M.pocket x}) :
    coarseRate M.weight M.microRate (s.map Embedding.inl) (t.map Embedding.inr) =
      M.association * (M.partition (s ∩ t.map (Embedding.subtype M.pocket)) / M.partition s) := by
  calc
    _ = coarseRate (fun x => M.weight (.inl x))
        (fun x y => if x = y then (M.association : ℝ) else 0) s (t.map (Embedding.subtype _)) := by
      simp only [coarseRate, Finset.sum_map, Embedding.inl_apply, Embedding.inr_apply,
        Embedding.subtype_apply, M.free_conditionalWeight, M.association_microRate]
      refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => ?_)
      by_cases h : x = y.val <;> simp [h]
    _ = _ := coarseRate_diagonal _ _ _ _

/-- Let `X` have decidable equality (`DecidableEq X`), `s` be a finite set of free
conformations and `t` a finite set of pocket conformations. A bound conformation `x` has
energy `E(x) + θ` for fixed `θ < 0` and dissociates only to its free copy. For inverse
temperature `b > 0` and nonnegative dissociation prefactor `A_d`, the macrorate from bound
`t` to free `s` is `A_d (Z[s ∩ t] / Z[t]) exp(bθ)`. Both partition functions use unbound
energies; an empty source gives zero.

Sources: Kühnl, Stadler and Will (2017), Lemma 3, dissociation. -/
theorem dissociation_coarseRate [DecidableEq X] (s : Finset X) (t : Finset {x // M.pocket x}) :
    coarseRate M.weight M.microRate (t.map Embedding.inr) (s.map Embedding.inl) =
      M.dissociation * (M.partition (s ∩ t.map (Embedding.subtype M.pocket)) /
        M.partition (t.map (Embedding.subtype M.pocket))) *
        Real.exp (M.invTemp.val * M.binding.val) := by
  calc
    _ = coarseRate (fun x => M.weight (.inl x))
        (fun x y => if x = y then (M.dissociation : ℝ) * Real.exp (M.invTemp.val * M.binding.val)
          else 0) (t.map (Embedding.subtype M.pocket)) s := by
      simp only [coarseRate, Finset.sum_map, Embedding.inl_apply, Embedding.inr_apply,
        Embedding.subtype_apply, M.dimer_conditionalWeight, M.free_conditionalWeight,
        M.dissociation_microRate]
      refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => ?_)
      by_cases h : x.val = y <;> simp [h]
    _ = _ := by
      rw [coarseRate_diagonal, Finset.inter_comm]
      exact mul_right_comm _ _ _

end Landscape

end RNALigand
