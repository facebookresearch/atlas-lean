/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Order.Partition.Finpartition

/-!
# The discrete-time migration–recombination equation and its labelled partitioning process

Individuals carry types at the sites of a finite set `S`, the type at site `i` lying in a
measurable space `X i`, and live in the demes of a finite set `L`. The population of deme `α` is
a finite measure `μ α` on the type space `(i : S) → X i` (a probability measure for a type
distribution). A partition `δ` of the sites (`SitePartition S`) assembles an offspring from
independent parents, one per block of `δ`; `blockProduct δ ν` is the law of the sequence whose
coordinates in each block `A` are read off an independent sample of `ν A`, that is the product
over the blocks `A` of the marginal of `ν A` on the sites in `A`.

With recombination probabilities `r δ` and a backward migration matrix `M` (`M α β` the
probability that an individual in deme `α` had its parent in deme `β`), one generation of the
migration–recombination equation is
`mreStep r M μ α = ∑ δ, r δ • blockProduct δ (fun _ => ∑ β, M α β • μ β)`, that is
`μ_{t+1}(α) = ∑_δ r_δ ⨂_{d ∈ δ} ∑_β M(α, β) μ_t^d(β)`.

A labelled partition (`LabelledPartition S L`) is a partition of the sites whose blocks carry
deme labels. In one step of the labelled partitioning process (`transition r M`) every block `A`
independently draws a partition `c A` with law `r`, is split into its nonempty intersections with
the blocks of `c A` (`splitAll`), and every resulting piece independently picks a parent deme by
`M` from the label of the block it came from (`parentLabel`). The labelled recombinator
`labelledRecombinator σ μ` is the product over the labelled blocks `(A, λ)` of `σ` of the
marginal of `μ λ` on `A`.

The finite-measure product `blockProduct` is the counterpart, for finite measures, of the
product of block marginals of probability measures in
`WantedExt.Biology.LabelledPartitioningDualityWanted`.

## References

* F. Alberti, E. Baake, I. Letter and S. Martínez, *Solving the migration–recombination equation
  from a genealogical point of view*, J. Math. Biol. 82 (2021), article 41; arXiv:2004.08958,
  Section 2.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.MigrationRecombination

open MeasureTheory
open scoped NNReal

/-- The partitions of the finite set `S` of sites into nonempty blocks. -/
abbrev SitePartition (S : Type*) [Fintype S] [DecidableEq S] :=
  Finpartition (Finset.univ : Finset S)

/-- A labelled partition of the sites: a partition together with a label in `L` for each of its
blocks. -/
abbrev LabelledPartition (S L : Type*) [Fintype S] [DecidableEq S] :=
  Σ p : SitePartition S, p.parts → L

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- The block of the partition `p` that contains the site `i`. -/
noncomputable def blockOf (p : SitePartition S) (i : S) : p.parts :=
  ⟨p.part i, p.part_mem.mpr (Finset.mem_univ i)⟩

variable {X : S → Type*} [∀ i, MeasurableSpace (X i)]

/-- Assemble a sequence from one whole sequence `z A` per block `A` of `p`: the coordinate at
site `i` is that of the sequence indexed by the block containing `i`. -/
noncomputable def assemble (p : SitePartition S) (z : p.parts → (i : S) → X i) : (i : S) → X i :=
  fun i => z (blockOf p i) i

/-- **Product of block marginals.** For a partition `p` of the sites and a finite measure `ν A`
on the type space for each block `A`, the image of the product measure `⨂_A ν A` under
`assemble p`: the coordinates in each block `A` are read off an independent sample of `ν A`. For
probability measures this is the product over the blocks `A` of the marginal of `ν A` on `A`. -/
noncomputable def blockProduct (p : SitePartition S) (ν : p.parts → FiniteMeasure ((i : S) → X i)) :
    FiniteMeasure ((i : S) → X i) :=
  (FiniteMeasure.pi ν).map (assemble p)

variable [Fintype L]

/-- **One generation of the migration–recombination equation.** For recombination weights
`r δ` on the partitions of the sites, a backward migration matrix `M` and finite measures `μ β`
on the type space, one per deme, the measure of deme `α` after one generation:
`∑ δ, r δ • blockProduct δ (fun _ => ∑ β, M α β • μ β)`, the product over the blocks `d` of `δ`
of the marginal on `d` of the `M α`-mixture of the deme measures, weighted by `r δ`. Negative
weights are read as `0`. -/
noncomputable def mreStep (r : SitePartition S → ℝ) (M : Matrix L L ℝ)
    (μ : L → FiniteMeasure ((i : S) → X i)) (α : L) : FiniteMeasure ((i : S) → X i) :=
  ∑ δ, (r δ).toNNReal • blockProduct δ (fun _ => ∑ β, (M α β).toNNReal • μ β)

/-- **Labelled recombinator.** For a labelled partition `σ` and finite measures `μ λ` on the type
space, one per deme, the product over the blocks `A` of `σ` of the marginal on `A` of the measure
`μ` of the label of `A`. -/
noncomputable def labelledRecombinator (σ : LabelledPartition S L)
    (μ : L → FiniteMeasure ((i : S) → X i)) : FiniteMeasure ((i : S) → X i) :=
  blockProduct σ.1 fun A => μ (σ.2 A)

/-- The partition obtained from `p` by splitting every block `A` into its nonempty intersections
with the blocks of the partition `c A`. -/
noncomputable def splitAll (p : SitePartition S) (c : p.parts → SitePartition S) :
    SitePartition S :=
  p.bind fun A hA => (c ⟨A, hA⟩).restrict (p.le hA)

/-- For a labelled partition `σ` and a partition `q` each of whose blocks lies inside a block of
`σ` (such as `splitAll σ.1 c`), the label of the block of `σ` that contains the block `e` of `q`,
read at a chosen site of `e`. -/
noncomputable def parentLabel (σ : LabelledPartition S L) (q : SitePartition S) (e : q.parts) :
    L :=
  σ.2 (blockOf σ.1 (Classical.choose (q.nonempty_of_mem_parts e.2)))

open Classical in
/-- **Transition matrix of the labelled partitioning process.** The entry at `(σ, τ)` is the sum,
over the choices of a partition `c A` of the sites for every block `A` of `σ` and of a label
`b e` for every block `e` of `splitAll σ.1 c`, of `∏_A r (c A) * ∏_e M λ_e (b e)` over the choices
whose labelled partition `⟨splitAll σ.1 c, b⟩` is `τ`; here `λ_e` is the label of the block of
`σ` that contains `e`. When `r` is a probability distribution and `M` is row-stochastic, this is
the probability that the next state is `τ` when every block `A` independently draws `c A` with
law `r` and is split into its nonempty intersections with the blocks of `c A`, and every piece
`e` then independently picks its label with law `M λ_e`. -/
noncomputable def transition (r : SitePartition S → ℝ) (M : Matrix L L ℝ) :
    Matrix (LabelledPartition S L) (LabelledPartition S L) ℝ :=
  Matrix.of fun σ τ =>
    ∑ c : σ.1.parts → SitePartition S, (∏ A, r (c A)) *
      ∑ b : (splitAll σ.1 c).parts → L,
        (∏ e, M (parentLabel σ (splitAll σ.1 c) e) (b e)) *
          if (⟨splitAll σ.1 c, b⟩ : LabelledPartition S L) = τ then 1 else 0

end Domains.Biology.PopulationGenetics.MigrationRecombination
