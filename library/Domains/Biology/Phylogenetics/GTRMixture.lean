/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthScore
public import CSLibExt.Biology.ComputationalBiology.GeneralMarkovFlattening
public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import Domains.Biology.Phylogenetics.GTRIdentifiability
public import Mathlib.Logic.Equiv.Fin.Basic
public import MathlibExt.Probability.FiniteStatisticalDistance

/-!
# Mixtures of binary phylogenies with a common GTR generator

The rate matrix is a fixed parameter of the experiment, not a random coordinate of a mixture.
The observable at one site is a single column of states, without the component index. The
reconstruction experiment uses binary words for both the alignment and the inferred topologies.
-/

public section

namespace Domains.Biology.Phylogenetics.GTRMixture

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExt.Biology.Phylogenetics.SubstitutionModels (gtrRate)
open MathlibExt.Probability.FiniteStatisticalDistance (mixtureMass productMass)
open Cslib.Bioinformatics.Phylogenetics.BranchLengthScore (bls)
open Cslib.Bioinformatics.Phylogenetics.Splits (DisplaysQuartet)
open Cslib.Turing (RandomTapeTM)
open WantedExt.Biology.ComputationalBiology.GeneralMarkovFlatteningWanted (leafDist leafOf)
open ProbabilityTheory (ctmcTransition)

/-- A mixture on $n$ taxa for a fixed common substitution model. Each of the $\Theta$
components is an unrooted binary tree with bijectively labelled leaves and branch lengths in
$[f,g]$. The weights sum to one and are at least $b$. The probabilistic setting takes $f,b>0$.
The same topology may occur more than once.

Source: [E. Mossel and S. Roch, *Phylogenetic mixtures: Concentration of measure in the
large-tree limit*, arXiv (2011), §2, assumption on mixtures (not read; unverified)]
[mosselRoch2011mixtures]. -/
structure Model (Θ n : ℕ) (f g b : ℝ) where
  /-- Component topologies, indexed before forgetting component order. -/
  tree : Fin Θ → UnrootedBinaryTree (Fin n)
  /-- Length on unordered vertex pairs, extended by zero off the edges. -/
  length : (i : Fin Θ) → Sym2 (tree i).V → ℝ
  /-- Both endpoints of the length interval are allowed. -/
  bounds : ∀ i e, e ∈ (tree i).G.edgeSet → length i e ∈ Set.Icc f g
  /-- Nonedges carry no parameter. -/
  off : ∀ i e, e ∉ (tree i).G.edgeSet → length i e = 0
  /-- Probability of choosing the component at one site. -/
  weight : Fin Θ → ℝ
  /-- Lower bound common to all mixing proportions. -/
  lower : ∀ i, b ≤ weight i
  /-- Normalization of the mixing proportions. -/
  total : ∑ i, weight i = 1

variable {Θ n r k : ℕ} {f g b : ℝ}

/-- The Borel structure of a mixture with $\Theta$ components on $n$ taxa, lengths in $[f,g]$
and weights at least $b$: pull back the Euclidean Borel sets by the weights and all component
leaf distance matrices. The distance of two leaves is the length of their connecting subtree.
In particular, names for internal vertices are not measurable parameters. -/
noncomputable instance Model.instMeasurableSpace : MeasurableSpace (Model Θ n f g b) :=
  MeasurableSpace.comap (fun M => (M.weight, fun (i : Fin Θ) (x y : Fin n) =>
    bls {x, y} (M.tree i) (M.length i))) (borel _)

/-- Independently rename the leaves of each component of a mixture: the old leaf $x$ in
component $i$ receives label $\sigma_i(x)$. Neither the lengths nor the weights change.

Source: [E. Mossel and S. Roch, *Phylogenetic mixtures: Concentration of measure in the
large-tree limit*, arXiv (2011), §2, assumption on mixtures (not read; unverified)]
[mosselRoch2011mixtures]. -/
def Model.relabel (σ : Fin Θ → Equiv.Perm (Fin n)) (M : Model Θ n f g b) : Model Θ n f g b :=
  { M with tree := fun i => { M.tree i with label := (σ i).symm.trans (M.tree i).label } }

/-- Single-site mass at the leaves of component $i$ of a mixture. For GTR frequencies $\pi$
and exchangeabilities $s$, use root distribution $\pi$ at a chosen vertex and transition
$\exp(tQ)$ along each outward branch of length $t$, where $Q$ has off-diagonal entries
$s_{ab}\pi_b$ and zero row sums. Sum over all states at the unobserved vertices. The formula
also takes arbitrary real parameters, without a probability interpretation in general.

Source: [E. Mossel and S. Roch, *Phylogenetic mixtures: Concentration of measure in the
large-tree limit*, arXiv (2011), §2, assumption on mixtures (not read; unverified)]
[mosselRoch2011mixtures]. -/
noncomputable def Model.componentMass (M : Model Θ n f g b) (π : Fin r → ℝ)
    (s : Matrix (Fin r) (Fin r) ℝ) (i : Fin Θ) : (Fin n → Fin r) → ℝ :=
  let T := M.tree i
  leafDist T.G (leafOf T) T.isTree.connected.nonempty.some π
    (fun a c => ctmcTransition (gtrRate π s) (M.length i s(a, c)))

/-- Binary input for $k$ columns of $n$ states from a fixed alphabet of size $r$: unary $n$
and $k$, each terminated by a zero, then one block of $r$ bits per observation in site and
then taxon order. Exactly the bit indexed by the observed state is set. -/
def alignmentWord (X : Fin k → Fin n → Fin r) : List Bool :=
  List.replicate n true ++ [false] ++ List.replicate k true ++ [false] ++
    (List.finRange k).flatMap fun t => (List.finRange n).flatMap fun x =>
      List.ofFn fun a : Fin r => decide (X t x = a)

open Classical in
/-- The topology of an unrooted binary tree on $n$ labels as a word of $n^4$ bits. In
lexicographic order of all ordered quadruples $(x,y,z,w)$, a bit records whether an edge
separates $x,y$ from $z,w$. This convention applies even to repeated labels. -/
noncomputable def quartetWord (T : UnrootedBinaryTree (Fin n)) : List Bool :=
  List.ofFn fun j : Fin (n * n * (n * n)) =>
    let p : Fin (n * n) × Fin (n * n) := finProdFinEquiv.symm j
    let xy : Fin n × Fin n := finProdFinEquiv.symm p.1
    let zw : Fin n × Fin n := finProdFinEquiv.symm p.2
    decide (DisplaysQuartet T xy.1 xy.2 zw.1 zw.2)

/-- Probability of recovering all component topologies from $k$ independent sites, for a
mixture with positive weights and lengths and common GTR parameters $\pi,s$. Average the
success probability of the polynomial-time random-tape machine $D$ over the alignment law.
Each column independently mixes the component leaf laws according to the weights. An output
is correct exactly when it is the concatenation of the component quartet tables in some
order, retaining multiplicities. Outside the probabilistic parameter range this is just the
same weighted sum.

Source: [E. Mossel and S. Roch, *Phylogenetic mixtures: Concentration of measure in the
large-tree limit*, arXiv (2011), §2, Theorems 1–3 (not read; unverified)]
[mosselRoch2011mixtures]. The word encodings and machine convention are specified here. -/
noncomputable def Model.reconstructionSuccess (M : Model Θ n f g b) (π : Fin r → ℝ)
    (s : Matrix (Fin r) (Fin r) ℝ) (k : ℕ) {t q : ℕ} (D : RandomTapeTM t q) (hD : D.IsPPT) : ℝ :=
  let correct := Set.range fun σ : Equiv.Perm (Fin Θ) =>
    (List.finRange Θ).flatMap fun i => quartetWord (M.tree (σ i))
  ∑ X : Fin k → Fin n → Fin r,
    productMass (fun _ : Fin k => mixtureMass M.weight (M.componentMass π s)) X *
      ((D.outputLaw hD (alignmentWord X)).toOuterMeasure correct).toReal

end Domains.Biology.Phylogenetics.GTRMixture
