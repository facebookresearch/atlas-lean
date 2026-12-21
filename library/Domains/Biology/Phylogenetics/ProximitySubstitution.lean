/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.PWM
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel

/-!
# Proximity substitution model for conserved binding sites

PhyloGibbs (Siddharthan, Siggia and van Nimwegen 2005) scores windows of aligned orthologous
sequences as binding sites of a transcription factor whose specificity is a weight matrix `w` of
width `ℓ` over a finite alphabet `B` (the nucleotides `Fin 4`, in the order `A, C, G, T`). As in
`Cslib.Bioinformatics.Motifs.PWM`, `w i a` is the weight `w_{a i}` of base `a` at position `i`,
and each column `w i` is a probability vector (`∑ a, w i a = 1`, `w i a ≥ 0`).

**Evolution along a branch.** Each position `i` of a binding site mutates at rate `γ`, and every
mutation fixes base `a` with probability `w i a`: at the events of a Poisson process of rate `γ`
the base is redrawn from `w i`. This is the continuous-time Markov chain with the equal-input
generator `γ (𝟙 (w i)ᵀ - 1)` (`mutationRate`, the F81 model of Felsenstein with equilibrium
`w i`). With the **proximity** `q = e^{-γ t}` of a branch of duration `t` (`proximity`), the
probability that position `i` carries base `a` at the end of the branch given base `b` at its
start is

`T_i(a | b; q) = q 𝟙{a = b} + (1 - q) w i a`

(`transition`, `transition_apply`, `ctmcTransition_mutationRate`): the sticky kernel
`ProbabilityTheory.stickyKernel (w i) q` read from `b` to `a`.

**Windows.** For `N` sequences descending independently from a common ancestor whose base at
position `i` is drawn from `w i`, with proximity `q j` from the ancestor to sequence `j`, the
probability of the column `s` of bases at position `i` is
`columnProb w i q s = ∑ a, w i a * ∏ j, T_i(s j | a; q j)`, and a window with columns `W i` has
probability `windowProb w q W = ∏ i, columnProb w i q (W i)`. The background probability of a
window (`backgroundProb`) is the same expression with background base frequencies `f` in place
of every column of `w`. On a rooted binary tree with branch lengths, the column probability is
Felsenstein's likelihood `BranchLengthTree.columnLik` of the chain with generator
`mutationRate w i γ` and root distribution `w i`; pruning computes it with the matrices `T_i` on
the branches (`pruningTree`), and on the star phylogeny it is `columnProb`. Unlike the convention of
the Biology domain README, where branch lengths are expected substitutions per site, a branch length
here is a duration at the mutation rate `γ`: `γ t` is the expected number of mutation events on a
branch of length `t`, and an event may redraw the same base.

Every algebraic identity holds for all real proximities; the probabilistic reading needs
`0 ≤ q ≤ 1`, which `proximity_mem_Ioc` gives for `γ ≥ 0` and `t ≥ 0`.

## Main definitions

* `proximity γ t = e^{-γ t}`, `mutationRate w i γ` and `transition w i q a b = T_i(a | b; q)`.
* `columnProb`, `windowProb` and `backgroundProb`: column, window and background probabilities
  on a star phylogeny.
* `starTree`: the star phylogeny as a binary tree; `pruningTree`: the pruning tree with the
  matrices `T_i` on the branches.

## Main results

* `ctmcTransition_mutationRate`: over a time `t` the mutation process moves from `b` to `a` with
  probability `T_i(a | b; e^{-γ t})`; `isRateMatrix_mutationRate`: for `γ ≥ 0` its generator is
  a rate matrix; `sum_transition`, `transition_nonneg`: for a probability vector `w i` and
  `0 ≤ q ≤ 1`, `T_i(· | b; q)` is a probability vector.
* `sum_transition_mul_transition`: **composition**,
  `∑ c, T_i(a | c; q₂) T_i(c | b; q₁) = T_i(a | b; q₁ q₂)`.
* `sum_transition_mul_weight`: **stationarity**, `∑ b, T_i(a | b; q) w i b = w i a`;
  `tendsto_transition_zero`: `T_i(a | b; q) → w i a` as `q → 0`.
* `columnProb_eq`: the star-phylogeny formula
  `∑ a, w i a ∏ j (q j 𝟙{s j = a} + (1 - q j) w i (s j))`; `columnLik_starTree`: it is
  Felsenstein's likelihood on the star phylogeny with proximities `e^{-γ t j}`.
* `columnLik_eq_sum_prune`: on any tree, Felsenstein's likelihood is the pruning recursion with
  the matrices `T_i`, summed against `w i` at the root.
* `sum_columnProb`, `sum_windowProb`, `sum_backgroundProb`: the column, window and background
  probabilities sum to `1`; `windowProb_single`: a window of one sequence has the probability
  `PWM.siteLik w s` of a site sampled from `w`.

## References

* R. Siddharthan, E. D. Siggia and E. van Nimwegen, *PhyloGibbs: a Gibbs sampling motif finder
  that incorporates phylogeny*, PLoS Computational Biology 1 (7) (2005) e67,
  doi:10.1371/journal.pcbi.0010067.
* J. Felsenstein, *Evolutionary trees from DNA sequences: a maximum likelihood approach*,
  J. Mol. Evol. 17 (1981), 368–376.
-/

@[expose] public section

open Finset Filter Topology ProbabilityTheory Cslib.Bioinformatics.Phylogenetics

namespace Domains.Biology.Phylogenetics.ProximitySubstitution

variable {B : Type*} [DecidableEq B] {ℓ : ℕ}

/-! ### Evolution along a branch -/

/-- **Proximity of a branch.** The proximity `q = e^{-γ t}` of a branch of duration `t` for the
mutation rate `γ`: the probability that no mutation occurs at a position along the branch.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (the proximity `q = e^{-γ t}`). -/
noncomputable def proximity (γ t : ℝ) : ℝ :=
  Real.exp (-(γ * t))

/-- **Proximities lie in `(0, 1]`.** For a mutation rate `γ ≥ 0` and a duration `t ≥ 0` the
proximity `e^{-γ t}` lies in `(0, 1]`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (the proximity `q = e^{-γ t}`). -/
theorem proximity_mem_Ioc {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) : proximity γ t ∈ Set.Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ ht))⟩

/-- **Proximities multiply along a path.** The proximity of two consecutive branches of durations
`s` and `t` is the product of their proximities.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (inserting an intermediate ancestor
multiplies the proximities). -/
theorem proximity_add (γ s t : ℝ) : proximity γ (s + t) = proximity γ s * proximity γ t := by
  rw [proximity, proximity, proximity, ← Real.exp_add]
  congr 1
  ring

/-- **Mutation process at a position.** The generator `γ (𝟙 (w i)ᵀ - 1)` of the substitution
process at position `i` of a binding site: mutations occur at rate `γ`, and a mutation fixes base
`a` with probability `w i a`, so the base moves from `b` to `a ≠ b` at rate `γ * w i a`
(`mutationRate_apply`). This is the equal-input generator
`ProbabilityTheory.equalInputRate (w i) γ`, Felsenstein's F81 model with equilibrium `w i`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (bases mutate at a constant rate `γ`,
and selection fixes a mutation to `a` with probability `w_{a i}`). -/
noncomputable def mutationRate (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (γ : ℝ) : Matrix B B ℝ :=
  equalInputRate (w i) γ

/-- **Entries of the mutation generator.** The rate from base `b` to base `a` is
`γ (w i a - 𝟙{b = a})`: `γ * w i a` for `a ≠ b`, and `-γ (1 - w i b)` on the diagonal.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (mutation at rate `γ`, fixation of `a`
with probability `w_{a i}`). -/
theorem mutationRate_apply (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (γ : ℝ) (b a : B) :
    mutationRate w i γ b a = γ * (w i a - if b = a then 1 else 0) := by
  simp [mutationRate, equalInputRate, Matrix.sub_apply, Matrix.one_apply]

/-- **The mutation generator is a rate matrix.** For a probability vector `w i` and `γ ≥ 0`,
`mutationRate w i γ` has nonnegative off-diagonal entries and rows summing to `0`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model". -/
theorem isRateMatrix_mutationRate [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ} {γ : ℝ}
    (hw0 : ∀ a, 0 ≤ w i a) (hw : ∑ a, w i a = 1) (hγ : 0 ≤ γ) :
    IsRateMatrix (mutationRate w i γ) :=
  isRateMatrix_equalInputRate hw0 hw hγ

/-- **Proximity transition probability.** `transition w i q a b = T_i(a | b; q)`, the probability
that position `i` carries base `a` at the end of a branch of proximity `q` given base `b` at its
start: `q 𝟙{a = b} + (1 - q) w i a` (`transition_apply`). It is the entry from `b` to `a` of the
sticky kernel `ProbabilityTheory.stickyKernel (w i) q`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17). -/
noncomputable def transition (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (q : ℝ) (a b : B) : ℝ :=
  stickyKernel (w i) q b a

/-- **The proximity transition formula.** `T_i(a | b; q) = q 𝟙{a = b} + (1 - q) w i a`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17). -/
theorem transition_apply (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (q : ℝ) (a b : B) :
    transition w i q a b = q * (if a = b then 1 else 0) + (1 - q) * w i a := by
  rw [transition, stickyKernel_apply]
  by_cases h : a = b
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- **Full proximity keeps the base.** At proximity `1` the base is kept:
`T_i(a | b; 1) = 𝟙{a = b}`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17) at `q = 1`. -/
theorem transition_one (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (a b : B) :
    transition w i 1 a b = if a = b then 1 else 0 := by
  simp [transition_apply]

/-- **Zero proximity samples from the weight matrix.** At proximity `0` the end base is drawn
from `w i` independently of the start: `T_i(a | b; 0) = w i a`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (as `q → 0` the expression reduces to
`w_{a i}`). -/
theorem transition_zero (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (a b : B) :
    transition w i 0 a b = w i a := by
  simp [transition_apply]

/-- **The mutation process has the proximity transition probabilities.** For weights `w i` summing
to `1`, the entry from `b` to `a` of `exp (t • mutationRate w i γ)` is `T_i(a | b; e^{-γ t})` for
all real `γ` and `t`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17). -/
theorem ctmcTransition_mutationRate [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ}
    (hw : ∑ a, w i a = 1) (γ t : ℝ) (a b : B) :
    ctmcTransition (mutationRate w i γ) t b a = transition w i (proximity γ t) a b := by
  rw [mutationRate, ctmcTransition_equalInputRate hw]
  rfl

/-- **Transition probabilities are nonnegative.** For `w i ≥ 0` and `0 ≤ q ≤ 1`,
`T_i(a | b; q) ≥ 0`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17). -/
theorem transition_nonneg {w : Fin ℓ → B → ℝ} {i : Fin ℓ} (hw0 : ∀ a, 0 ≤ w i a) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : B) : 0 ≤ transition w i q a b :=
  stickyKernel_nonneg hw0 hq0 hq1 b a

/-- **Transition probabilities from a base sum to one.** For weights `w i` summing to `1`,
`∑ a, T_i(a | b; q) = 1` for every real `q`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17). -/
theorem sum_transition [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ} (hw : ∑ a, w i a = 1)
    (q : ℝ) (b : B) : ∑ a, transition w i q a b = 1 :=
  sum_stickyKernel hw q b

/-- **Composition of proximities.** For weights `w i` summing to `1`, a branch of proximity `q₁`
followed by one of proximity `q₂` is a branch of proximity `q₁ q₂`:
`∑ c, T_i(a | c; q₂) T_i(c | b; q₁) = T_i(a | b; q₁ q₂)`, so inserting an intermediate ancestor
multiplies proximities.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (18). -/
theorem sum_transition_mul_transition [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ}
    (hw : ∑ a, w i a = 1) (q₁ q₂ : ℝ) (a b : B) :
    ∑ c, transition w i q₂ a c * transition w i q₁ c b = transition w i (q₁ * q₂) a b := by
  have h := congrFun (congrFun (stickyKernel_mul hw q₁ q₂) b) a
  rw [Matrix.mul_apply] at h
  rw [transition, ← h]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- **Stationarity of the weight matrix.** For weights `w i` summing to `1`, a base drawn from `w i`
at the start of a branch is distributed as `w i` at its end: `∑ b, T_i(a | b; q) w i b = w i a` for
every real `q`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (17), with the start base drawn
from the weight matrix as the ancestral base is in Eq. (19). -/
theorem sum_transition_mul_weight [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ}
    (hw : ∑ a, w i a = 1) (q : ℝ) (a : B) : ∑ b, transition w i q a b * w i b = w i a := by
  have h := congrFun (vecMul_stickyKernel hw q) a
  simp only [Matrix.vecMul, dotProduct] at h
  conv_rhs => rw [← h]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **Distant branches sample from the weight matrix.** As the proximity tends to `0`,
`T_i(a | b; q)` tends to `w i a`, the probability of base `a` in a site sampled independently
from the weight matrix.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (as `q → 0` the expression reduces to
`w_{a i}`). -/
theorem tendsto_transition_zero (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (a b : B) :
    Tendsto (fun q => transition w i q a b) (𝓝 0) (𝓝 (w i a)) := by
  have hc : Continuous fun q => transition w i q a b :=
    (continuous_stickyKernel (w i)).matrix_elem b a
  simpa [transition_zero] using hc.tendsto 0

/-! ### Windows on a star phylogeny -/

/-- **Column probability on a star phylogeny.** The probability `P(W_i | w)` of the bases `s j`
at position `i` of `N` aligned sequences that descend independently from a common ancestor with
proximities `q j`, when the ancestral base is drawn from `w i`:
`∑ a, w i a * ∏ j, T_i(s j | a; q j)` (`columnProb_eq` writes it out).

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (19). -/
noncomputable def columnProb [Fintype B] (w : Fin ℓ → B → ℝ) (i : Fin ℓ) {N : ℕ}
    (q : Fin N → ℝ) (s : Fin N → B) : ℝ :=
  ∑ a, w i a * ∏ j, transition w i (q j) (s j) a

/-- **The star-phylogeny formula.** The column probability is
`∑ a, w i a ∏ j (q j 𝟙{s j = a} + (1 - q j) w i (s j))`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eqs. (17) and (19). -/
theorem columnProb_eq [Fintype B] (w : Fin ℓ → B → ℝ) (i : Fin ℓ) {N : ℕ} (q : Fin N → ℝ)
    (s : Fin N → B) :
    columnProb w i q s =
      ∑ a, w i a * ∏ j, (q j * (if s j = a then 1 else 0) + (1 - q j) * w i (s j)) := by
  simp only [columnProb, transition_apply]

/-- **Column probabilities sum to one.** For weights `w i` summing to `1`, the column probabilities
of all `|B| ^ N` columns sum to `1`, for all real proximities.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (19). -/
theorem sum_columnProb [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ} (hw : ∑ a, w i a = 1)
    {N : ℕ} (q : Fin N → ℝ) : ∑ s : Fin N → B, columnProb w i q s = 1 := by
  have h : ∀ a, ∑ s : Fin N → B, ∏ j, transition w i (q j) (s j) a = 1 := by
    intro a
    rw [← Fintype.prod_sum fun j x => transition w i (q j) x a]
    simp [sum_transition hw]
  simp only [columnProb]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, mul_one, hw]

/-- **Window probability on a star phylogeny.** The probability
`P(W | w) = ∏ i, P(W_i | w)` of a window whose column at position `i` is `W i`, the positions
evolving independently, for sequences with proximities `q j` to their common ancestor.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (20), and Results, "Incorporating
Phylogeny", Eq. (4). -/
noncomputable def windowProb [Fintype B] (w : Fin ℓ → B → ℝ) {N : ℕ} (q : Fin N → ℝ)
    (W : Fin ℓ → Fin N → B) : ℝ :=
  ∏ i, columnProb w i q (W i)

/-- **Window probabilities sum to one.** When every column of `w` sums to `1`, the probabilities of
all windows of width `ℓ` sum to `1`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (20). -/
theorem sum_windowProb [Fintype B] {w : Fin ℓ → B → ℝ} (hw : ∀ i, ∑ a, w i a = 1) {N : ℕ}
    (q : Fin N → ℝ) : ∑ W : Fin ℓ → Fin N → B, windowProb w q W = 1 := by
  simp only [windowProb]
  rw [← Fintype.prod_sum fun i s => columnProb w i q s]
  simp [sum_columnProb (hw _)]

/-- **A window of one sequence.** When every column of `w` sums to `1`, a window of a single
sequence `s` has probability `∏ i, w i (s i)` (`PWM.siteLik`), whatever its proximity: the ancestral
base is drawn from `w i` and the base at the leaf is again distributed as `w i`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Results,
"Incorporating Phylogeny", Eqs. (3) and (4). -/
theorem windowProb_single [Fintype B] {w : Fin ℓ → B → ℝ} (hw : ∀ i, ∑ a, w i a = 1)
    (q : Fin 1 → ℝ) (W : Fin ℓ → Fin 1 → B) :
    windowProb w q W = Cslib.Bioinformatics.Motifs.PWM.siteLik w fun i => W i 0 := by
  simp only [windowProb, columnProb, Fin.prod_univ_one, Cslib.Bioinformatics.Motifs.PWM.siteLik]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_transition_mul_weight (hw i) (q 0) (W i 0)]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **Background probability of a window.** The probability of a window under the background:
the window probability with the background base frequencies `f` in place of every column of the
weight matrix.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Results,
"Incorporating Phylogeny" (the background score is the same expression with the WM entries replaced
by background probabilities). -/
noncomputable def backgroundProb [Fintype B] (f : B → ℝ) {N : ℕ} (q : Fin N → ℝ)
    (W : Fin ℓ → Fin N → B) : ℝ :=
  windowProb (fun _ : Fin ℓ => f) q W

/-- **Background probabilities sum to one.** For background frequencies `f` that sum to `1`,
the background probabilities of all windows of width `ℓ` sum to `1`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Results,
"Incorporating Phylogeny". -/
theorem sum_backgroundProb [Fintype B] {f : B → ℝ} (hf : ∑ a, f a = 1) {N : ℕ}
    (q : Fin N → ℝ) : ∑ W : Fin ℓ → Fin N → B, backgroundProb f q W = 1 :=
  sum_windowProb (fun _ => hf) q

/-! ### Trees -/

/-- **Star phylogeny.** The star phylogeny with leaves `lab j` at the ends of branches of
lengths `t j`, `j < n + 2`, from a common root, as a rooted binary tree with branch lengths: a
comb whose internal branches have length `0` and so carry the identity matrix.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model" (star topologies) and "General
phylogenies". -/
def starTree {L : Type*} : (n : ℕ) → (Fin (n + 2) → L) → (Fin (n + 2) → ℝ) → BranchLengthTree L
  | 0, lab, t => .node (t 0) (.leaf (lab 0)) (t 1) (.leaf (lab 1))
  | n + 1, lab, t =>
    .node (t 0) (.leaf (lab 0)) 0 (starTree n (fun j => lab j.succ) fun j => t j.succ)

/-- **Pruning tree of the proximity model.** The pruning tree (`FelsensteinPruning.Tree`) of a
tree with branch lengths under the mutation process at position `i`: a branch of length `t`
carries the matrix `T_i(· | ·; e^{-γ t})`, from the state at the parent to the state at the
child.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "General phylogenies" (Eq. 28). -/
noncomputable def pruningTree {L : Type*} (w : Fin ℓ → B → ℝ) (i : Fin ℓ) (γ : ℝ) :
    BranchLengthTree L → FelsensteinPruning.Tree L B ℝ
  | .leaf l => .leaf l
  | .node a l b r =>
    .node (fun x y => transition w i (proximity γ a) y x) (pruningTree w i γ l)
      (fun x y => transition w i (proximity γ b) y x) (pruningTree w i γ r)

/-- **The mutation process prunes with the proximity matrices.** For weights `w i` summing to `1`,
the pruning tree of the chain with generator `mutationRate w i γ` on a tree with branch lengths is
`pruningTree w i γ`: each branch of length `t` carries `T_i(· | ·; e^{-γ t})`.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "General phylogenies". -/
theorem toTree_mutationRate [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ} (hw : ∑ a, w i a = 1)
    (γ : ℝ) {L : Type*} : ∀ T : BranchLengthTree L,
      T.toTree (mutationRate w i γ) = pruningTree w i γ T
  | .leaf _ => rfl
  | .node a l b r => by
    simp only [BranchLengthTree.toTree, pruningTree, toTree_mutationRate hw γ l,
      toTree_mutationRate hw γ r]
    congr 1 <;> funext x y <;> exact ctmcTransition_mutationRate hw γ _ y x

/-- **Column probability on a tree by pruning.** For weights `w i` summing to `1`, the probability
of the bases `c` at the leaves of a tree `T` with branch lengths, under the mutation process of rate
`γ` at position `i` with the root base drawn from `w i` (Felsenstein's likelihood
`BranchLengthTree.columnLik`), is `∑ a, w i a * prune obs (pruningTree w i γ T) a` with the leaf
data `obs l = Pi.single (c l) 1`, the indicator vector of the base `c l` at leaf `l`: Felsenstein's
pruning recursion with the matrices `T_i` on the branches.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "General phylogenies" (all unknown ancestors are summed over). -/
theorem columnLik_eq_sum_prune [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ}
    (hw : ∑ a, w i a = 1) (γ : ℝ) {L : Type*} (T : BranchLengthTree L) (c : L → B) :
    T.columnLik (mutationRate w i γ) (w i) c =
      ∑ a, w i a * FelsensteinPruning.prune (fun l => Pi.single (c l) 1) (pruningTree w i γ T) a :=
  by rw [BranchLengthTree.columnLik, FelsensteinPruning.likelihood_eq_sum_prune,
    toTree_mutationRate hw]

private theorem prune_starTree [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ}
    (hw : ∑ a, w i a = 1) (γ : ℝ) {L : Type*} (c : L → B) :
    ∀ (n : ℕ) (lab : Fin (n + 2) → L) (t : Fin (n + 2) → ℝ) (a : B),
      FelsensteinPruning.prune (fun l => Pi.single (c l) (1 : ℝ))
          ((starTree n lab t).toTree (mutationRate w i γ)) a =
        ∏ j, transition w i (proximity γ (t j)) (c (lab j)) a
  | 0, lab, t, a => by
    simp [starTree, BranchLengthTree.toTree, FelsensteinPruning.prune, Fin.prod_univ_two,
      ctmcTransition_mutationRate hw, Pi.single_apply]
  | n + 1, lab, t, a => by
    rw [Fin.prod_univ_succ, ← prune_starTree hw γ c n (fun j => lab j.succ) (fun j => t j.succ) a]
    simp [starTree, BranchLengthTree.toTree, FelsensteinPruning.prune,
      ctmcTransition_mutationRate hw, Pi.single_apply, Matrix.one_apply]

/-- **The star-phylogeny formula is Felsenstein's likelihood.** For weights `w i` summing to `1`,
the probability of the bases `c (lab j)` at the leaves of the star phylogeny with branch lengths
`t j` under the mutation process at position `i`, with the ancestral base drawn from `w i`, is the
column probability with the proximities `e^{-γ t j}` of the branches.

Source: Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and
Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (19), and "General phylogenies".
-/
theorem columnLik_starTree [Fintype B] {w : Fin ℓ → B → ℝ} {i : Fin ℓ} (hw : ∑ a, w i a = 1)
    (γ : ℝ) {L : Type*} (n : ℕ) (lab : Fin (n + 2) → L) (t : Fin (n + 2) → ℝ) (c : L → B) :
    (starTree n lab t).columnLik (mutationRate w i γ) (w i) c =
      columnProb w i (fun j => proximity γ (t j)) fun j => c (lab j) := by
  rw [BranchLengthTree.columnLik, FelsensteinPruning.likelihood_eq_sum_prune]
  simp only [columnProb, prune_starTree hw γ c]

end Domains.Biology.Phylogenetics.ProximitySubstitution
