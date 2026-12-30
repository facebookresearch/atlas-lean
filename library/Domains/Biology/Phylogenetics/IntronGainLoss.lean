/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinPruning
public import CSLibExt.Bioinformatics.Phylogenetics.PhyloCSF
public import MathlibExt.Probability.Distributions.Multinomial
public import MathlibExt.Probability.MarkovChain.TwoStateTransition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-identifiability of the root in the two-state intron gain–loss model

In the intron gain–loss model of Nguyen, Yoshihama and Kenmochi (2005), each target site evolves
independently along a rooted binary tree as a two-state Markov chain on `Fin 2` (`0`: intron
absent, `1`: present). Along a branch with gain probability `g` and loss probability `l` the
state changes `0 → 1` with probability `g` and `1 → 0` with probability `l`
(`gainLossMatrix g l`), and the root has the intron with probability `π` (`rootDist π`).

A tree whose root `ρ` has the children `c₁` and `c₂` is
`rootedTree θ t₁ t₂ = Tree.node T₁ t₁ T₂ t₂`, a `Tree` of `FelsensteinPruning`: `t₁` and `t₂` are
the subtrees below `c₁` and `c₂`, which carry the weights of all the other branches (gain–loss
matrices in the intron model; the results hold for any fixed weights), and
`T_k = gainLossMatrix g_k l_k` are the matrices of the two root branches. The five parameters
`θ = (π, g₁, l₁, g₂, l₂)` of the root and its branches form a `RootParams`, and the model's
parameter domain is `RootParams.Admissible`: all five lie in `(0, 1)`. The probability of a leaf
presence/absence pattern `x : L → Fin 2` is Felsenstein's site likelihood with the indicator of
`x` as leaf data (`PhyloCSF.siteLik` and `PhyloCSF.leafData`; `leafPatternProb θ t₁ t₂ x`), and
the likelihood of counts `n x` of the patterns over the target sites is the multinomial mass
function `ProbabilityTheory.multinomialReal` (`patternLikelihood θ t₁ t₂ n`).

The joint law of the states of `c₁` and `c₂` is
`rootJoint θ a b = ∑ s, π_s T₁ s a T₂ s b`, in matrix form `J = T₁ᵀ diag(π₀, π₁) T₂`
(`rootJoint_eq_mul`).

## Main results

* `root_nonidentifiability`: **the leaf-pattern probabilities depend on `θ` only through `J`**,
  whose four entries sum to `1` and are positive for admissible `θ`; at every admissible `θ` with
  `g₁ + l₁ ≠ 1`, the admissible parameters with the same `J`, and so the same likelihood for any
  data, include a continuous two-parameter family through `θ`, parametrized by the values of `π`
  and `g₁` near those of `θ`; if the likelihood over a set of parameters that contains the
  admissible ones attains its maximum at a point with admissible root parameters, it has
  infinitely many maximizers; and none of `π`, `g₁`, `l₁`, `g₂`, `l₂` and the probabilities
  `(1 - π) g_k` and `π l_k` that a site gains or loses the intron on the root branch `k` is a
  function of the leaf-pattern probabilities on the admissible parameters.

The two-parameter family is explicit: with `J` and the marginal `μ₁ = J 𝟙` of `c₁` fixed,
`(π', g₁')` determine `l₁'` through `T₁'ᵀ π' = μ₁`, and `T₂' = diag(π')⁻¹ (T₁'ᵀ)⁻¹ J`, where `T₁'`
is invertible exactly when `g₁' + l₁' ≠ 1` (`det_gainLossMatrix`). When `g₁ + l₁ = 1`, the state
of `c₁` is independent of the root's, and the parameters `(π', g₁, l₁, g₂, l₂')` that keep the
marginal of `c₂` give the same `J`; so infinitely many admissible parameters share the `J` of any
admissible one, which gives the infinitely many maximizers.

## References

* H. D. Nguyen, M. Yoshihama and N. Kenmochi, *New maximum likelihood estimators for eukaryotic
  intron evolution*, PLoS Computational Biology 1 (2005), e79, Methods, Proposition 1, with its
  proof in Protocol S1.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Phylogenetics.IntronGainLoss

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.PhyloCSF (leafData siteLik)
open Filter Set Topology

variable {L : Type*}

/-- **Gain–loss transition matrix of a branch in the intron gain–loss model.** The matrix
`!![1 - g, g; l, 1 - l]`, which is `MathlibExt.Probability.twoStateTransition g l`. For a branch
with gain probability `g` and loss probability `l`, its entry `(i, j)` is the probability that a
site in state `i` at the upper end of the branch is in state `j` at its lower end (`0`: intron
absent, `1`: present).

Source: H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79,
Methods, Equation 4. -/
abbrev gainLossMatrix (g l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  MathlibExt.Probability.twoStateTransition g l

-- The law `(1 - π, π)` of the root's state: intron absent (`0`) or present (`1`).
def rootDist (π : ℝ) : Fin 2 → ℝ :=
  ![1 - π, π]

-- The five parameters of the root and its two branches: the probability `pi` that the root has
-- the intron, and the gain and loss probabilities of the branches to its children `c₁` and `c₂`.
structure RootParams where
  pi : ℝ
  gain₁ : ℝ
  loss₁ : ℝ
  gain₂ : ℝ
  loss₂ : ℝ

namespace RootParams

-- The parameter domain of the model: all five parameters lie in `(0, 1)`.
def Admissible (θ : RootParams) : Prop :=
  θ.pi ∈ Ioo 0 1 ∧ θ.gain₁ ∈ Ioo 0 1 ∧ θ.loss₁ ∈ Ioo 0 1 ∧ θ.gain₂ ∈ Ioo 0 1 ∧
    θ.loss₂ ∈ Ioo 0 1

end RootParams

-- The tree whose root has the children `c₁` and `c₂`, with subtrees `t₁` and `t₂` below them,
-- along branches with the gain–loss matrices of `θ`.
def rootedTree (θ : RootParams) (t₁ t₂ : Tree L (Fin 2) ℝ) : Tree L (Fin 2) ℝ :=
  .node (gainLossMatrix θ.gain₁ θ.loss₁) t₁ (gainLossMatrix θ.gain₂ θ.loss₂) t₂

/-- **Leaf-pattern probability in the intron gain–loss model.** For root parameters `θ` and
subtrees `t₁` and `t₂` below the root's children, `leafPatternProb θ t₁ t₂ x` is the site
likelihood `PhyloCSF.siteLik` of the tree `rootedTree θ t₁ t₂` with root law
`(1 - θ.pi, θ.pi)` at the pattern `x : L → Fin 2`: Felsenstein's likelihood with the indicator of
`x` as leaf data (`PhyloCSF.leafData x`), the sum, over the assignments of states to all nodes
that give each leaf the state `x` assigns to its label, of the probability of the root's state
times the product of the branch weights from each node's state to its children's. In the intron
model the branches of `t₁` and `t₂` also carry gain–loss matrices.

Source: H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79,
Methods, Equations 3 to 5. -/
def leafPatternProb (θ : RootParams) (t₁ t₂ : Tree L (Fin 2) ℝ) (x : L → Fin 2) : ℝ :=
  siteLik (rootedTree θ t₁ t₂) (rootDist θ.pi) x

/-- **Joint law of the root's two children in the intron gain–loss model.**
`rootJoint θ a b = ∑ s, π_s * T₁ s a * T₂ s b`, where `(π₀, π₁) = (1 - π, π)` is the root's law
and `T_k` is the gain–loss matrix of the branch from the root to its child `c_k`: the probability
that `c₁` is in state `a` and `c₂` in state `b`. The quantities `Q_ab` of Nguyen, Yoshihama and
Kenmochi are these probabilities times the number of target sites.

Source: H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79,
Protocol S1, Equations 15 to 18. -/
def rootJoint (θ : RootParams) (a b : Fin 2) : ℝ :=
  ∑ s, rootDist θ.pi s * gainLossMatrix θ.gain₁ θ.loss₁ s a * gainLossMatrix θ.gain₂ θ.loss₂ s b

/-- **Multinomial likelihood of leaf-pattern counts in the intron gain–loss model.** For counts
`n x` of the leaf patterns `x : L → Fin 2` over the target sites, `patternLikelihood θ t₁ t₂ n` is
the multinomial mass function `multinomialReal (∑ x, n x) (leafPatternProb θ t₁ t₂) n`, with
`∑ x, n x` sites, cell probabilities `leafPatternProb θ t₁ t₂ x` and cell counts `n x`.

Source: H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79,
Methods, Equation 6. -/
def patternLikelihood [Fintype L] [DecidableEq L] (θ : RootParams) (t₁ t₂ : Tree L (Fin 2) ℝ)
    (n : (L → Fin 2) → ℕ) : ℝ :=
  ProbabilityTheory.multinomialReal (∑ x, n x) (leafPatternProb θ t₁ t₂) n

/-! ### The transition matrices and the joint law of the root's children -/

@[simp]
theorem gainLossMatrix_zero_zero (g l : ℝ) : gainLossMatrix g l 0 0 = 1 - g := rfl

@[simp]
theorem gainLossMatrix_zero_one (g l : ℝ) : gainLossMatrix g l 0 1 = g := rfl

@[simp]
theorem gainLossMatrix_one_zero (g l : ℝ) : gainLossMatrix g l 1 0 = l := rfl

@[simp]
theorem gainLossMatrix_one_one (g l : ℝ) : gainLossMatrix g l 1 1 = 1 - l := rfl

@[simp]
theorem rootDist_zero (π : ℝ) : rootDist π 0 = 1 - π := rfl

@[simp]
theorem rootDist_one (π : ℝ) : rootDist π 1 = π := rfl

-- The rows of a gain–loss matrix sum to one.
theorem sum_gainLossMatrix (g l : ℝ) (i : Fin 2) : ∑ j, gainLossMatrix g l i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_two]

-- A gain–loss matrix is invertible exactly when `g + l ≠ 1`.
theorem det_gainLossMatrix (g l : ℝ) : (gainLossMatrix g l).det = 1 - g - l := by
  rw [Matrix.det_fin_two]
  simp only [gainLossMatrix_zero_zero, gainLossMatrix_zero_one, gainLossMatrix_one_zero,
    gainLossMatrix_one_one]
  ring

theorem rootJoint_zero_zero (θ : RootParams) :
    rootJoint θ 0 0 = (1 - θ.pi) * (1 - θ.gain₁) * (1 - θ.gain₂) + θ.pi * θ.loss₁ * θ.loss₂ := by
  simp [rootJoint, Fin.sum_univ_two]

theorem rootJoint_zero_one (θ : RootParams) :
    rootJoint θ 0 1 = (1 - θ.pi) * (1 - θ.gain₁) * θ.gain₂ + θ.pi * θ.loss₁ * (1 - θ.loss₂) := by
  simp [rootJoint, Fin.sum_univ_two]

theorem rootJoint_one_zero (θ : RootParams) :
    rootJoint θ 1 0 = (1 - θ.pi) * θ.gain₁ * (1 - θ.gain₂) + θ.pi * (1 - θ.loss₁) * θ.loss₂ := by
  simp [rootJoint, Fin.sum_univ_two]

theorem rootJoint_one_one (θ : RootParams) :
    rootJoint θ 1 1 = (1 - θ.pi) * θ.gain₁ * θ.gain₂ + θ.pi * (1 - θ.loss₁) * (1 - θ.loss₂) := by
  simp [rootJoint, Fin.sum_univ_two]

-- The page's matrix form `J = T₁ᵀ diag(π₀, π₁) T₂`.
theorem rootJoint_eq_mul (θ : RootParams) :
    Matrix.of (rootJoint θ) = (gainLossMatrix θ.gain₁ θ.loss₁).transpose *
      Matrix.diagonal (rootDist θ.pi) * gainLossMatrix θ.gain₂ θ.loss₂ := by
  ext a b
  simp [rootJoint, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  ring

-- The entries of `J` sum to one, so three of them determine it.
theorem sum_rootJoint (θ : RootParams) : ∑ a, ∑ b, rootJoint θ a b = 1 := by
  simp only [Fin.sum_univ_two, rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero,
    rootJoint_one_one]
  ring

-- For admissible parameters every entry of `J` is positive.
theorem rootJoint_pos {θ : RootParams} (hθ : θ.Admissible) (a b : Fin 2) :
    0 < rootJoint θ a b := by
  obtain ⟨⟨hπ0, hπ1⟩, ⟨hg₁0, hg₁1⟩, ⟨hl₁0, hl₁1⟩, ⟨hg₂0, hg₂1⟩, ⟨hl₂0, hl₂1⟩⟩ := hθ
  have hπ : 0 < 1 - θ.pi := by linarith
  have hg₁ : 0 < 1 - θ.gain₁ := by linarith
  have hl₁ : 0 < 1 - θ.loss₁ := by linarith
  have hg₂ : 0 < 1 - θ.gain₂ := by linarith
  have hl₂ : 0 < 1 - θ.loss₂ := by linarith
  revert a b
  simp only [Fin.forall_fin_two, rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero,
    rootJoint_one_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> positivity

/-! ### The leaf-pattern probabilities factor through the joint law of the root's children -/

-- The Markov-property step: the leaf-pattern probability is the sum over the states `a` and `b`
-- of `c₁` and `c₂` of `J a b` times the partial likelihoods of the two subtrees.
theorem leafPatternProb_eq_sum_rootJoint (θ : RootParams) (t₁ t₂ : Tree L (Fin 2) ℝ)
    (x : L → Fin 2) :
    leafPatternProb θ t₁ t₂ x =
      ∑ a, ∑ b, rootJoint θ a b * prune (leafData x) t₁ a * prune (leafData x) t₂ b := by
  rw [leafPatternProb, siteLik, likelihood_eq_sum_prune]
  simp only [rootedTree, prune, rootJoint, Fin.sum_univ_two]
  ring

theorem leafPatternProb_eq_of_rootJoint_eq {θ θ' : RootParams}
    (h : rootJoint θ = rootJoint θ') (t₁ t₂ : Tree L (Fin 2) ℝ) :
    leafPatternProb θ t₁ t₂ = leafPatternProb θ' t₁ t₂ := by
  funext x
  rw [leafPatternProb_eq_sum_rootJoint, leafPatternProb_eq_sum_rootJoint, h]

theorem patternLikelihood_eq_of_rootJoint_eq [Fintype L] [DecidableEq L] {θ θ' : RootParams}
    (h : rootJoint θ = rootJoint θ') (t₁ t₂ : Tree L (Fin 2) ℝ) (n : (L → Fin 2) → ℕ) :
    patternLikelihood θ t₁ t₂ n = patternLikelihood θ' t₁ t₂ n := by
  rw [patternLikelihood, patternLikelihood, leafPatternProb_eq_of_rootJoint_eq h]

/-! ### The two-parameter family of the page -/

-- The probability `μ₁ 1 = J 1 0 + J 1 1` that the child `c₁` has the intron.
private def margin₁ (θ : RootParams) : ℝ :=
  (1 - θ.pi) * θ.gain₁ + θ.pi * (1 - θ.loss₁)

-- The probability that the child `c₂` has the intron.
private def margin₂ (θ : RootParams) : ℝ :=
  (1 - θ.pi) * θ.gain₂ + θ.pi * (1 - θ.loss₂)

-- The loss probability `l₁'` that keeps the marginal of `c₁` for `(π', g₁') = p`.
private def famLoss₁ (θ : RootParams) (p : ℝ × ℝ) : ℝ :=
  ((1 - p.1) * p.2 + p.1 - margin₁ θ) / p.1

-- The entry `T₂' 0 1` of `diag(π')⁻¹ (T₁'ᵀ)⁻¹ J`.
private def famGain₂ (θ : RootParams) (p : ℝ × ℝ) : ℝ :=
  ((margin₁ θ - (1 - p.1) * p.2) * rootJoint θ 0 1 -
      ((1 - p.1) * p.2 + p.1 - margin₁ θ) * rootJoint θ 1 1) / ((margin₁ θ - p.2) * (1 - p.1))

-- The entry `T₂' 1 0` of `diag(π')⁻¹ (T₁'ᵀ)⁻¹ J`.
private def famLoss₂ (θ : RootParams) (p : ℝ × ℝ) : ℝ :=
  ((1 - p.2) * rootJoint θ 1 0 - p.2 * rootJoint θ 0 0) / (margin₁ θ - p.2)

-- The member of the family with root probability `p.1` and gain probability `p.2` on the
-- first branch.
private def family (θ : RootParams) (p : ℝ × ℝ) : RootParams :=
  ⟨p.1, p.2, famLoss₁ θ p, famGain₂ θ p, famLoss₂ θ p⟩

private theorem rootJoint_family (θ : RootParams) {p : ℝ × ℝ} (h0 : p.1 ≠ 0) (h1 : p.1 ≠ 1)
    (hm : p.2 ≠ margin₁ θ) : rootJoint (family θ p) = rootJoint θ := by
  obtain ⟨P, G⟩ := p
  simp only at h0 h1 hm
  have h1' : 1 - P ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hm' : margin₁ θ - G ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  funext a b
  revert a b
  simp only [Fin.forall_fin_two, rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero,
    rootJoint_one_one, family, famLoss₁, famGain₂, famLoss₂]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> simp only [margin₁] <;> ring

private theorem family_self {θ : RootParams} (h0 : θ.pi ≠ 0) (h1 : θ.pi ≠ 1)
    (hd : θ.gain₁ + θ.loss₁ ≠ 1) : family θ (θ.pi, θ.gain₁) = θ := by
  have hm : margin₁ θ - θ.gain₁ = θ.pi * (1 - θ.gain₁ - θ.loss₁) := by
    rw [margin₁]; ring
  have hd' : 1 - θ.gain₁ - θ.loss₁ ≠ 0 := fun h => hd (by linarith)
  have h1' : 1 - θ.pi ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  obtain ⟨π, g₁, l₁, g₂, l₂⟩ := θ
  simp only at h0 h1' hd' hm
  simp only [family, famLoss₁, famGain₂, famLoss₂, hm, rootJoint_zero_zero, rootJoint_zero_one,
    rootJoint_one_zero, rootJoint_one_one, RootParams.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> (try simp only [margin₁]) <;> ring

private theorem isOpen_famDomain (θ : RootParams) :
    IsOpen {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ margin₁ θ} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))

private theorem continuousOn_famLoss₁ (θ : RootParams) :
    ContinuousOn (famLoss₁ θ) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ margin₁ θ} := by
  unfold famLoss₁
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => hp.1

private theorem continuousOn_famGain₂ (θ : RootParams) :
    ContinuousOn (famGain₂ θ) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ margin₁ θ} := by
  unfold famGain₂
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm hp.2.2)) (sub_ne_zero.mpr (Ne.symm hp.2.1))

private theorem continuousOn_famLoss₂ (θ : RootParams) :
    ContinuousOn (famLoss₂ θ) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ margin₁ θ} := by
  unfold famLoss₂
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => sub_ne_zero.mpr (Ne.symm hp.2.2)

-- The construction of the page: near `(π, g₁)`, the parameters `family θ p` are admissible,
-- depend continuously on `p` and have the same `J` as `θ`.
private theorem exists_family {θ : RootParams} (hθ : θ.Admissible)
    (hd : θ.gain₁ + θ.loss₁ ≠ 1) :
    ∃ U ∈ 𝓝 (θ.pi, θ.gain₁),
      ContinuousOn (fun p => (famLoss₁ θ p, famGain₂ θ p, famLoss₂ θ p)) U ∧
        ∀ p ∈ U, (family θ p).Admissible ∧ rootJoint (family θ p) = rootJoint θ := by
  set V := {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ margin₁ θ} with hVdef
  have hπ0 : θ.pi ≠ 0 := ne_of_gt hθ.1.1
  have hπ1 : θ.pi ≠ 1 := ne_of_lt hθ.1.2
  have hθV : (θ.pi, θ.gain₁) ∈ V := by
    refine ⟨hπ0, hπ1, fun h => hd ?_⟩
    have h' : margin₁ θ - θ.gain₁ = θ.pi * (1 - θ.gain₁ - θ.loss₁) := by rw [margin₁]; ring
    have h'' : θ.pi * (1 - θ.gain₁ - θ.loss₁) = 0 := by rw [← h']; simp only at h; rw [← h]; ring
    rcases mul_eq_zero.mp h'' with h3 | h3
    · exact absurd h3 hπ0
    · linarith
  have hV : V ∈ 𝓝 (θ.pi, θ.gain₁) := (isOpen_famDomain θ).mem_nhds hθV
  have hval := family_self hπ0 hπ1 hd
  have hl₁ : famLoss₁ θ (θ.pi, θ.gain₁) = θ.loss₁ := congrArg RootParams.loss₁ hval
  have hg₂ : famGain₂ θ (θ.pi, θ.gain₁) = θ.gain₂ := congrArg RootParams.gain₂ hval
  have hl₂ : famLoss₂ θ (θ.pi, θ.gain₁) = θ.loss₂ := congrArg RootParams.loss₂ hval
  have hadm : ∀ᶠ p in 𝓝 (θ.pi, θ.gain₁), (family θ p).Admissible := by
    have e1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ.pi, θ.gain₁), p.1 ∈ Ioo 0 1 :=
      continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hθ.1)
    have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ.pi, θ.gain₁), p.2 ∈ Ioo 0 1 :=
      continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hθ.2.1)
    have e3 : ∀ᶠ p in 𝓝 (θ.pi, θ.gain₁), famLoss₁ θ p ∈ Ioo 0 1 :=
      ((continuousOn_famLoss₁ θ).continuousAt hV).eventually_mem
        (isOpen_Ioo.mem_nhds (hl₁ ▸ hθ.2.2.1))
    have e4 : ∀ᶠ p in 𝓝 (θ.pi, θ.gain₁), famGain₂ θ p ∈ Ioo 0 1 :=
      ((continuousOn_famGain₂ θ).continuousAt hV).eventually_mem
        (isOpen_Ioo.mem_nhds (hg₂ ▸ hθ.2.2.2.1))
    have e5 : ∀ᶠ p in 𝓝 (θ.pi, θ.gain₁), famLoss₂ θ p ∈ Ioo 0 1 :=
      ((continuousOn_famLoss₂ θ).continuousAt hV).eventually_mem
        (isOpen_Ioo.mem_nhds (hl₂ ▸ hθ.2.2.2.2))
    filter_upwards [e1, e2, e3, e4, e5] with p h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨V ∩ {p | (family θ p).Admissible}, inter_mem hV hadm, ?_, fun p hp => ?_⟩
  · exact ((continuousOn_famLoss₁ θ).prodMk
      ((continuousOn_famGain₂ θ).prodMk (continuousOn_famLoss₂ θ))).mono inter_subset_left
  · exact ⟨hp.2, rootJoint_family θ hp.1.1 hp.1.2.1 hp.1.2.2⟩

/-! ### Infinitely many parameters with the same joint law of the root's children -/

-- When `g₁ + l₁ = 1`: the loss probability `l₂'` that keeps the marginal of `c₂` for `π' = P`.
private def famLoss₂' (θ : RootParams) (P : ℝ) : ℝ :=
  ((1 - P) * θ.gain₂ + P - margin₂ θ) / P

private def family₂ (θ : RootParams) (P : ℝ) : RootParams :=
  ⟨P, θ.gain₁, θ.loss₁, θ.gain₂, famLoss₂' θ P⟩

private theorem rootJoint_family₂ {θ : RootParams} (hd : θ.gain₁ + θ.loss₁ = 1) {P : ℝ}
    (h0 : P ≠ 0) : rootJoint (family₂ θ P) = rootJoint θ := by
  have hl : θ.loss₁ = 1 - θ.gain₁ := by linarith
  funext a b
  revert a b
  simp only [Fin.forall_fin_two, rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero,
    rootJoint_one_one, family₂, famLoss₂', hl]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> simp only [margin₂] <;> ring

-- At every admissible `θ`, infinitely many admissible parameters have the same `J`.
private theorem fiber_infinite {θ : RootParams} (hθ : θ.Admissible) :
    {θ' : RootParams | θ'.Admissible ∧ rootJoint θ' = rootJoint θ}.Infinite := by
  by_cases hd : θ.gain₁ + θ.loss₁ = 1
  · have hcont : ContinuousAt (famLoss₂' θ) θ.pi := by
      unfold famLoss₂'
      exact ContinuousAt.div (by fun_prop) continuousAt_id (ne_of_gt hθ.1.1)
    have hval : famLoss₂' θ θ.pi = θ.loss₂ := by
      have h0 : θ.pi ≠ 0 := ne_of_gt hθ.1.1
      unfold famLoss₂' margin₂
      field_simp
      ring
    have hS : {P : ℝ | P ∈ Ioo 0 1 ∧ famLoss₂' θ P ∈ Ioo 0 1} ∈ 𝓝 θ.pi :=
      inter_mem (isOpen_Ioo.mem_nhds hθ.1)
        (hcont.eventually_mem (isOpen_Ioo.mem_nhds (hval ▸ hθ.2.2.2.2)))
    refine (Set.Infinite.image (f := family₂ θ) (fun P _ Q _ h => congrArg RootParams.pi h)
      (infinite_of_mem_nhds θ.pi hS)).mono ?_
    rintro _ ⟨P, ⟨hP, hl⟩, rfl⟩
    exact ⟨⟨hP, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hl⟩, rootJoint_family₂ hd (ne_of_gt hP.1)⟩
  · obtain ⟨U, hU, -, hfam⟩ := exists_family hθ hd
    have hS : {P : ℝ | (P, θ.gain₁) ∈ U} ∈ 𝓝 θ.pi :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hU
    refine (Set.Infinite.image (f := fun P => family θ (P, θ.gain₁))
      (fun P _ Q _ h => congrArg RootParams.pi h) (infinite_of_mem_nhds θ.pi hS)).mono ?_
    rintro _ ⟨P, hP, rfl⟩
    exact hfam _ hP

/-! ### Two admissible parameters with the same leaf-pattern probabilities -/

private def witness₀ : RootParams :=
  ⟨1 / 2, 1 / 4, 1 / 4, 1 / 4, 1 / 4⟩

private def witness₁ : RootParams :=
  ⟨2 / 5, 1 / 5, 1 / 20, 13 / 36, 7 / 24⟩

private theorem admissible_witness₀ : witness₀.Admissible := by
  simp only [RootParams.Admissible, witness₀, mem_Ioo]
  norm_num

private theorem admissible_witness₁ : witness₁.Admissible := by
  simp only [RootParams.Admissible, witness₁, mem_Ioo]
  norm_num

private theorem rootJoint_witness : rootJoint witness₀ = rootJoint witness₁ := by
  funext a b
  revert a b
  simp only [Fin.forall_fin_two, rootJoint_zero_zero, rootJoint_zero_one, rootJoint_one_zero,
    rootJoint_one_one, witness₀, witness₁]
  norm_num

private theorem not_function_of_leafPatternProb (t₁ t₂ : Tree L (Fin 2) ℝ)
    {q : RootParams → ℝ} (hq : q witness₀ ≠ q witness₁) :
    ¬ ∃ F : ((L → Fin 2) → ℝ) → ℝ, ∀ θ : RootParams, θ.Admissible →
      F (leafPatternProb θ t₁ t₂) = q θ := by
  rintro ⟨F, hF⟩
  apply hq
  rw [← hF _ admissible_witness₀, ← hF _ admissible_witness₁,
    leafPatternProb_eq_of_rootJoint_eq rootJoint_witness]

/-! ### The theorem of the page -/

/-- **Non-identifiability of the root and the two root branches in the intron gain–loss model.**
Let the root of a binary tree have the children `c₁` and `c₂`, with subtrees `t₁` and `t₂` below
them whose branch weights stay fixed, and let `θ = (π, g₁, l₁, g₂, l₂)` be the root's probability
of having the intron and the gain and loss probabilities of the branches from the root to `c₁`
and `c₂`; `θ` is admissible when all five lie in `(0, 1)`. Write `J = rootJoint θ` for the joint
law of the states of `c₁` and `c₂`. Then:

1. for every leaf pattern `x : L → Fin 2`, `leafPatternProb θ t₁ t₂ x` is the sum over the states
   `a` and `b` of `c₁` and `c₂` of `J a b * prune (leafData x) t₁ a * prune (leafData x) t₂ b`,
   where `prune (leafData x) t_k a`, Felsenstein's partial likelihood of the leaves of `t_k`
   given state `a` at `c_k`, does not involve `θ`; the four entries of `J` sum to `1`, so three
   of them determine `J`, and they are positive when `θ` is admissible; and parameters with the
   same `J` have the same leaf-pattern probabilities and the same multinomial likelihood of any
   counts `n`, for all subtrees;
2. if `θ` is admissible and `g₁ + l₁ ≠ 1`, there are a neighbourhood `U` of `(π, g₁)` in `ℝ × ℝ`
   and a map `φ` from `ℝ × ℝ` to root parameters with `φ (π, g₁) = θ`, whose loss probability on
   the first branch and gain and loss probabilities on the second are continuous on `U`, such
   that for every `p ∈ U` the parameter `φ p` has root probability `p.1` and gain probability
   `p.2` on the first branch, is admissible and has the same `J` as `θ`, and hence the same
   likelihood for all subtrees and all counts;
3. for all counts `n`, every set `Θ` of root parameters that contains the admissible ones and
   every set `𝒯` of pairs of subtrees, if the likelihood `patternLikelihood θ' t₁' t₂' n`, as a
   function of `(θ', (t₁', t₂'))`, attains its maximum over `Θ ×ˢ 𝒯` at a point `(θ, t)` with
   `θ` admissible and `t ∈ 𝒯`, then its set of maximizers in `Θ ×ˢ 𝒯` is infinite;
4. for all subtrees, none of the quantities `q θ` among `π`, `g₁`, `l₁`, `g₂`, `l₂`,
   `(1 - π) * g₁`, `π * l₁`, `(1 - π) * g₂` and `π * l₂` (the probabilities that a site gains or
   loses the intron on a root branch) is a function of the leaf-pattern probabilities on the
   admissible parameters: no `F` has `F (leafPatternProb θ t₁ t₂) = q θ` for every admissible
   `θ`.

Nguyen, Yoshihama and Kenmochi state that the maximum-likelihood estimates of `θ` are infinitely
many (Proposition 1) and that the root's intron content and the numbers of gains and losses on
the two root branches cannot be determined; their proof (Protocol S1) is clause 1 with a count of
five parameters against the three free entries of `J`, which clause 2 makes precise.

Source: H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79,
Methods, Proposition 1, and Protocol S1. -/
theorem root_nonidentifiability [Fintype L] [DecidableEq L] :
    (∀ (θ : RootParams) (t₁ t₂ : Tree L (Fin 2) ℝ) (x : L → Fin 2),
      leafPatternProb θ t₁ t₂ x =
        ∑ a, ∑ b, rootJoint θ a b * prune (leafData x) t₁ a * prune (leafData x) t₂ b) ∧
    (∀ θ : RootParams, ∑ a, ∑ b, rootJoint θ a b = 1) ∧
    (∀ θ : RootParams, θ.Admissible → ∀ a b, 0 < rootJoint θ a b) ∧
    (∀ θ θ' : RootParams, rootJoint θ = rootJoint θ' → ∀ t₁ t₂ : Tree L (Fin 2) ℝ,
      leafPatternProb θ t₁ t₂ = leafPatternProb θ' t₁ t₂ ∧
        ∀ n, patternLikelihood θ t₁ t₂ n = patternLikelihood θ' t₁ t₂ n) ∧
    (∀ θ : RootParams, θ.Admissible → θ.gain₁ + θ.loss₁ ≠ 1 →
      ∃ U ∈ 𝓝 (θ.pi, θ.gain₁), ∃ φ : ℝ × ℝ → RootParams, φ (θ.pi, θ.gain₁) = θ ∧
        ContinuousOn (fun p => ((φ p).loss₁, (φ p).gain₂, (φ p).loss₂)) U ∧
        ∀ p ∈ U, (φ p).pi = p.1 ∧ (φ p).gain₁ = p.2 ∧ (φ p).Admissible ∧
          rootJoint (φ p) = rootJoint θ ∧
          ∀ (t₁ t₂ : Tree L (Fin 2) ℝ) (n : (L → Fin 2) → ℕ),
            patternLikelihood (φ p) t₁ t₂ n = patternLikelihood θ t₁ t₂ n) ∧
    (∀ (Θ : Set RootParams) (𝒯 : Set (Tree L (Fin 2) ℝ × Tree L (Fin 2) ℝ))
      (n : (L → Fin 2) → ℕ) (θ : RootParams) (t : Tree L (Fin 2) ℝ × Tree L (Fin 2) ℝ),
      {θ' | θ'.Admissible} ⊆ Θ → θ.Admissible → t ∈ 𝒯 →
      IsMaxOn (fun q : RootParams × (Tree L (Fin 2) ℝ × Tree L (Fin 2) ℝ) =>
        patternLikelihood q.1 q.2.1 q.2.2 n) (Θ ×ˢ 𝒯) (θ, t) →
      {q | q ∈ Θ ×ˢ 𝒯 ∧ IsMaxOn (fun q : RootParams × (Tree L (Fin 2) ℝ × Tree L (Fin 2) ℝ) =>
        patternLikelihood q.1 q.2.1 q.2.2 n) (Θ ×ˢ 𝒯) q}.Infinite) ∧
    (∀ t₁ t₂ : Tree L (Fin 2) ℝ, ∀ q ∈ ([fun θ => θ.pi, fun θ => θ.gain₁, fun θ => θ.loss₁,
        fun θ => θ.gain₂, fun θ => θ.loss₂, fun θ => (1 - θ.pi) * θ.gain₁,
        fun θ => θ.pi * θ.loss₁, fun θ => (1 - θ.pi) * θ.gain₂, fun θ => θ.pi * θ.loss₂] :
          List (RootParams → ℝ)),
      ¬ ∃ F : ((L → Fin 2) → ℝ) → ℝ, ∀ θ : RootParams, θ.Admissible →
        F (leafPatternProb θ t₁ t₂) = q θ) := by
  refine ⟨leafPatternProb_eq_sum_rootJoint, sum_rootJoint, fun θ hθ => rootJoint_pos hθ,
    fun θ θ' h t₁ t₂ => ⟨leafPatternProb_eq_of_rootJoint_eq h t₁ t₂,
      patternLikelihood_eq_of_rootJoint_eq h t₁ t₂⟩, ?_, ?_, ?_⟩
  · intro θ hθ hd
    obtain ⟨U, hU, hcont, hfam⟩ := exists_family hθ hd
    refine ⟨U, hU, family θ, family_self (ne_of_gt hθ.1.1) (ne_of_lt hθ.1.2) hd, hcont,
      fun p hp => ⟨rfl, rfl, (hfam p hp).1, (hfam p hp).2, fun t₁ t₂ n => ?_⟩⟩
    exact patternLikelihood_eq_of_rootJoint_eq (hfam p hp).2 t₁ t₂ n
  · intro Θ 𝒯 n θ t hΘ hθ ht hmax
    refine (Set.Infinite.image (f := fun θ' => (θ', t))
      (fun θ₁ _ θ₂ _ h => congrArg Prod.fst h) (fiber_infinite hθ)).mono ?_
    rintro _ ⟨θ', ⟨hθ', hJ⟩, rfl⟩
    refine ⟨⟨hΘ hθ', ht⟩, isMaxOn_iff.mpr fun q hq => ?_⟩
    have h := isMaxOn_iff.mp hmax q hq
    simp only at h ⊢
    rwa [patternLikelihood_eq_of_rootJoint_eq hJ]
  · intro t₁ t₂ q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact not_function_of_leafPatternProb t₁ t₂ (by simp only [witness₀, witness₁]; norm_num)

end Domains.Biology.Phylogenetics.IntronGainLoss
