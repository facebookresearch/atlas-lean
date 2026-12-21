/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/GroupTheory/GolodShafarevich.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `golod_shafarevich_inequality` (manifest
`manifests/problems/golod_shafarevich_inequality.toml`, rev 1, submitter Kim Morrison, status
archived), distributed under the Apache License, Version 2.0 (the "License"). You may obtain a
copy of the License at https://www.apache.org/licenses/LICENSE-2.0. Unless required by applicable
law or agreed to in writing, software distributed under the License is distributed on an "AS IS"
BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations under the License. lean-eval
ships no `NOTICE` file.

The adapted portions are `generatorRank`, `trivialZModpRep`, `relationRank` and the statement of
`golod_shafarevich_inequality`. Neither that file nor lean-eval's `LICENSE` names a copyright
holder. The three definitions there are in turn adapted from
`ErdosUnitDistance/Defs/ProPGroups.lean` (logical-intelligence/erdos-unit-distance, commit
97da38b199f84013a0300bfc8204aa4fdc9344d5):
Copyright 2026 The Erdős unit-distance formalization contributors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
ATLAS placed these declarations in the namespace below, recorded the theorem as a wanted
statement, and subsequently moved the declarations to this module and supplied the proof.
Mathematical statements are unchanged.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.GolodShafarevich.Cohomology
public import MathlibExt.GroupTheory.GolodShafarevich.Counting
public import MathlibExt.GroupTheory.GolodShafarevich.MinimalGenerators
public import MathlibExt.GroupTheory.GolodShafarevich.Recurrence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupComparison

/-!
# The Golod–Shafarevich inequality

`golod_shafarevich_inequality` is the Golod–Shafarevich inequality for finite `p`-groups: for a
nontrivial finite `p`-group `Q`,

```
d(Q) ^ 2 < 4 r(Q),
```

where `d(Q)` is the generator rank (minimal size of a generating set) and `r(Q)` is the relation
rank (`𝔽_p`-dimension of `H²(Q; 𝔽_p)`).

The helper definitions `generatorRank`, `trivialZModpRep` and `relationRank` below fix the
meaning of `d(Q)` and `r(Q)`. A finite `p`-group is viewed as a topological group with the
discrete topology, so that topological generation agrees with ordinary generation and continuous
cohomology agrees with ordinary group cohomology. These definitions follow
`ErdosUnitDistance.Defs.ProPGroups`.

This is one of the two external inputs of Logical Intelligence's formalization of the disproof of
Erdős's unit-distance conjecture
(<https://github.com/logical-intelligence/erdos-unit-distance>,
`Hyp_GolodShafarevichInequality`), where it is taken as a hypothesis.

## Proof

Let `A = 𝔽_p[Q]`, `I` its augmentation ideal and `b n = dim_{𝔽_p} A / Iⁿ`, so `b 0 = 0`,
`b 1 = 1` and `b n ≤ |Q|`. Take a generating set `g₁, …, g_d` of minimal size `d = d(Q)` and the
`A`-linear map `φ : Aᵈ → A`, `eᵢ ↦ gᵢ - 1`, whose image is `I`; let `K = ker φ`.

* Minimality of `d` gives, for each `j`, a homomorphism `Q → 𝔽_p` vanishing on the `gᵢ` with
  `i ≠ j` but not on `g_j` (`exists_ne_one_le_ker_of_ne_top`), and hence `K ⊆ I Aᵈ`
  (`relKer_le_augPowPi_one`).
* With `m = dim K / I K`, an explicit 2-cocycle built from a functional on `K / I K` gives an
  injection `(K / I K)* → H²(Q, 𝔽_p)`, so `m ≤ r(Q)`
  (`finrank_relKer_le_finrank_relKerGen_add_finrank_H2`).
* Comparing `φ` with the filtration gives `d b (n + 1) + 1 ≤ b (n + 2) + m b n`
  (`card_mul_add_le`), and a bounded sequence satisfying this forces `d² < 4 m`
  (`sq_lt_four_mul_of_recurrence`).

References: NSW (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Grundlehren 323, Springer 2008), Theorem 3.9.7; J.-P. Serre, *Galois Cohomology*, Chapter I,
Appendix 2, Theorem 1.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevichWanted
namespace GroupTheory

open CategoryTheory

set_option linter.dupNamespace false in
/-- **Generator rank.** For a topological group $G$, the generator rank $d(G)$ is the least
natural number $k$ such that some finite subset of $G$ with $k$ elements generates a dense
subgroup of $G$, that is, a subgroup whose closure is all of $G$. If no finite subset of $G$
generates a dense subgroup, then $d(G)$ is defined to be $0$. For a finite discrete group this is
the ordinary minimal number of generators. -/
noncomputable def generatorRank
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset G, S.card = k ∧
    (Subgroup.closure (S : Set G)).topologicalClosure = ⊤}

set_option linter.dupNamespace false in
/-- **Trivial representation on $\mathbb{Z}/p\mathbb{Z}$.** For a natural number $p$ and a
topological group $G$, this is $\mathbb{Z}/p\mathbb{Z}$, with its discrete topology, regarded as
a continuous representation of $G$ over $\mathbb{Z}/p\mathbb{Z}$ on which every element of $G$
acts as the identity. -/
noncomputable def trivialZModpRep
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TopRep (ZMod p) G :=
  TopRep.of (ContRepresentation.trivial (ZMod p) G (ZMod p))

set_option linter.dupNamespace false in
/-- **Relation rank.** For a prime $p$ and a topological group $G$, the relation rank $r(G)$
is the dimension over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ of the continuous cohomology
group $H^2(G, \mathbb{F}_p)$, where $G$ acts trivially on $\mathbb{F}_p$. If this space is
infinite-dimensional, then $r(G)$ is defined to be $0$. -/
noncomputable def relationRank
    (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ℕ :=
  Module.finrank (ZMod p)
    (continuousCohomology 2 (trivialZModpRep p G))

set_option linter.dupNamespace false in
open MathlibExt.GroupTheory.GolodShafarevich in
/-- **Golod–Shafarevich inequality.** Let $p$ be a prime and let $Q$ be a nontrivial finite
$p$-group, viewed as a topological group with the discrete topology. Then the generator rank
$d(Q)$ and the relation rank $r(Q)$, the dimension over $\mathbb{F}_p$ of the continuous
cohomology group $H^2(Q, \mathbb{F}_p)$ with trivial coefficients, satisfy $d(Q)^2 < 4\, r(Q)$.

Source: NSW (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Grundlehren 323, Springer 2008), Theorem 3.9.7; J.-P. Serre, *Galois Cohomology*, Chapter I,
Appendix 2, Theorem 1. Lean hypothesis: https://github.com/logical-intelligence/erdos-unit-distance
(Hyp_GolodShafarevichInequality). Via leanprover/lean-eval@38361be, problem
`golod_shafarevich_inequality`. -/
theorem golod_shafarevich_inequality
    (p : ℕ) [Fact p.Prime] (Q : Type)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [DiscreteTopology Q] [Finite Q] :
    IsPGroup p Q → Nontrivial Q →
      (generatorRank Q : ℝ) ^ 2 < 4 * (relationRank p Q : ℝ) := by
  intro hQ hnt
  classical
  have : Fintype Q := Fintype.ofFinite Q
  -- In the discrete topology, topological generation is generation.
  have htc : ∀ H : Subgroup Q, H.topologicalClosure = H := fun H =>
    SetLike.coe_injective (by
      rw [Subgroup.topologicalClosure_coe]
      exact (isClosed_discrete _).closure_eq)
  set d := generatorRank Q with hd_def
  have hne : {k : ℕ | ∃ S : Finset Q, S.card = k ∧
      (Subgroup.closure (S : Set Q)).topologicalClosure = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by rw [htc, Finset.coe_univ, Subgroup.closure_univ]⟩
  obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hne
  replace hScard : S.card = d := hScard
  rw [htc] at hS
  have hmin : ∀ T : Finset Q, Subgroup.closure (T : Set Q) = ⊤ → d ≤ T.card := fun T hT =>
    Nat.sInf_le ⟨T, rfl, by rw [htc, hT]⟩
  have hd1 : 1 ≤ d := by
    rw [← hScard, Nat.one_le_iff_ne_zero]
    intro h0
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.coe_empty, Subgroup.closure_empty] at hS
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    exact hx (Subgroup.mem_bot.1 (by rw [hS]; exact Subgroup.mem_top x))
  -- The generating family indexed by `S`.
  let g : S → Q := Subtype.val
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  have hcard : Fintype.card S = d := by rw [Fintype.card_coe, hScard]
  -- Characters separating the generators.
  have hχ : ∀ j : S, ∃ χ : Q →* Multiplicative (ZMod p),
      (∀ i, i ≠ j → χ (g i) = 1) ∧ χ (g j) ≠ 1 := by
    intro j
    have hH : Subgroup.closure ((S.erase j : Finset Q) : Set Q) ≠ ⊤ := by
      intro hH
      have h1 := hmin _ hH
      rw [Finset.card_erase_of_mem j.2, hScard] at h1
      omega
    obtain ⟨χ, hχ1, hHχ⟩ := exists_ne_one_le_ker_of_ne_top hQ hH
    refine ⟨χ, fun i hij => hHχ (Subgroup.subset_closure ?_), fun h => hχ1 ?_⟩
    · exact Finset.mem_erase.2 ⟨fun h' => hij (Subtype.ext h'), i.2⟩
    · have hle : Subgroup.closure (S : Set Q) ≤ χ.ker := by
        rw [Subgroup.closure_le]
        intro x hx
        by_cases hxj : x = j
        · rw [hxj]
          exact h
        · exact hHχ (Subgroup.subset_closure (Finset.mem_erase.2 ⟨hxj, hx⟩))
      rw [hS] at hle
      ext x
      exact hle (Subgroup.mem_top x)
  have hK := relKer_le_augPowPi_one (k := ZMod p) g hχ
  -- Elements of `K` spanning `K` modulo `I K`.
  have hWK : relKerGen (k := ZMod p) g ≤ relKer g := relKerGen_le g
  obtain ⟨m, l, hlK, hKl, hmK⟩ := exists_fin_span_sup_eq hWK
  -- The recurrence and its consequence `d² < 4 m`.
  set N := Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q)
  have hdm : d ^ 2 < 4 * m := by
    refine sq_lt_four_mul_of_recurrence
      (b := fun n => N - Module.finrank (ZMod p) (augPow (ZMod p) Q n)) (N := N) ?_ ?_
      (fun n => Nat.sub_le _ _) hd1 ?_
    · rw [augPow_zero, finrank_top, Nat.sub_self]
    · have := Submodule.finrank_lt
        (s := augIdeal (ZMod p) Q) (fun h => one_notMem_augIdeal (h ▸ Submodule.mem_top))
      change 1 ≤ N - Module.finrank (ZMod p) (augPow (ZMod p) Q 1)
      rw [augPow_one]
      omega
    · intro n
      have := card_mul_add_le g l hg hK hlK hKl n
      rwa [hcard] at this
  -- The bound `m ≤ r(Q)`.
  have hcoh := finrank_relKer_le_finrank_relKerGen_add_finrank_H2 (k := ZMod p) g hg hK
  have hr : relationRank p Q =
      Module.finrank (ZMod p) (groupCohomology.H2 (Rep.trivial (ZMod p) Q (ZMod p))) := by
    exact (ContinuousCohomology.discreteIso (trivialZModpRep p Q) 2).toLinearEquiv.finrank_eq
  have hmr : m ≤ relationRank p Q := by omega
  have : d ^ 2 < 4 * relationRank p Q := by omega
  exact_mod_cast this

end GroupTheory

end MathlibExt.GroupTheory.GolodShafarevichWanted
