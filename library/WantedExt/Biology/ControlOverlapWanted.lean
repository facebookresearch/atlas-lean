/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.MultiplicativeMeasurement
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

namespace WantedExt.Biology.ControlOverlapWanted

open MathlibExt.Biology.Omics.Normalization
open MathlibExt.Biology.Omics.CompositionalCoherence
open Domains.Biology.Omics.MultiplicativeMeasurement

-- Distinct taxa are adjacent exactly when some control contains both.
private def overlapGraph {I C : Type*} (S : C → Finset I) : SimpleGraph I :=
  SimpleGraph.fromRel (fun i j => ∃ c, i ∈ S c ∧ j ∈ S c)

-- Supply the nonempty support instance required by the measurement model.
private theorem support_nonempty {I C : Type*} (S : C → Finset I)
    (hS : ∀ c, (S c).Nonempty) (c : C) : Nonempty (S c) :=
  (hS c).to_subtype

-- Apply the existing model to a control's positive abundance representative.
private noncomputable def controlComposition {I C : Type*} [Fintype I]
    (S : C → Finset I) (hS : ∀ c, (S c).Nonempty)
    (a : ∀ c, PosComposition (S c)) (b : PosComposition I) (c : C) :
    PosComposition (S c) :=
  @expectedComposition (S c) _ (support_nonempty S hS c) (a c) (subcomp (S c) b)

-- Compatibility means reproducing every observed share on every support.
private def Compatible {I C : Type*} [Fintype I]
    (S : C → Finset I) (hS : ∀ c, (S c).Nonempty)
    (a : ∀ c, PosComposition (S c)) (o : ∀ c, (S c) → ℝ)
    (b : PosComposition I) : Prop :=
  ∀ c, (controlComposition S hS a b c).val = o c

/-- **Control overlap identifies relative measurement efficiencies.**
Let $I$ be a finite nonempty set of taxa and let controls have nonempty supports
$S_c\subseteq I$ covering $I$. For each control choose a positive representative
$a^c$ of its true abundances, known up to a common factor. Let $b_i>0$ be one
shared efficiency vector and assume the exact observed shares satisfy
$o_i^c=a_i^c b_i/\sum_{j\in S_c}a_j^c b_j$.

Join distinct taxa occurring in a common control, and write $[i]$ for the
connected component of $i$. A positive vector $b'$ is compatible when it
reproduces every observed share using the same abundance representatives.
The compatible vectors are exactly $b'_i=\lambda_{[i]}b_i$ for independently
chosen constants $\lambda_K>0$. All relative efficiencies are identifiable,
meaning every compatible $b'$ satisfies $b'_i/b'_j=b_i/b_j$ for all $i,j$,
if and only if the overlap graph is connected.

For $i,j\in S_c$, $(o_i^c/o_j^c)/(a_i^c/a_j^c)=b_i/b_j$.
Every compatible vector has the same efficiency ratios within each connected
component, and every control lies wholly in one component. The compatibility
characterization includes invariance of all observed shares under arbitrary
positive component rescalings.

Source: Appendix 2 of M. R. McLaren, A. D. Willis and B. J. Callahan,
“Consistent and correctable bias in metagenomic sequencing experiments,”
*eLife* 8 (2019), e46923, states with an informal argument and no proof that
its least-squares bias estimate is uniquely determined up to a common factor
if and only if the taxon co-occurrence network has a single component.
The exact-model characterization of the compatible efficiency vectors stated
here is this formalization's. Results, Equation 3, gives the within-control
ratio identity $(O_i/O_j)/(A_i/A_j) = B_i/B_j$.
https://doi.org/10.7554/eLife.46923.
-/
theorem_wanted control_overlap_identifies_relative_efficiencies
    {I C : Type*} [Fintype I] [Nonempty I]
    (S : C → Finset I) (hS : ∀ c, (S c).Nonempty)
    (hcover : ∀ i, ∃ c, i ∈ S c)
    (a : ∀ c, PosComposition (S c)) (o : ∀ c, (S c) → ℝ)
    (b : PosComposition I) (hmodel : Compatible S hS a o b) :
    (∀ b' : PosComposition I,
      Compatible S hS a o b' ↔
        ∃ scale : (overlapGraph S).ConnectedComponent → ℝ,
          (∀ K, 0 < scale K) ∧
          ∀ i, b'.val i = scale ((overlapGraph S).connectedComponentMk i) * b.val i) ∧
    ((∀ b' : PosComposition I, Compatible S hS a o b' →
        ∀ i j, b'.val i / b'.val j = b.val i / b.val j) ↔
      (overlapGraph S).Connected) ∧
    (∀ (c : C) (i j : S c),
      (o c i / o c j) / ((a c).val i / (a c).val j) = b.val i / b.val j) ∧
    (∀ b' : PosComposition I, Compatible S hS a o b' →
      ∀ i j, (overlapGraph S).Reachable i j →
        b'.val i / b'.val j = b.val i / b.val j) ∧
    (∀ (c : C) (i j : S c),
      (overlapGraph S).connectedComponentMk i =
        (overlapGraph S).connectedComponentMk j)

end WantedExt.Biology.ControlOverlapWanted
