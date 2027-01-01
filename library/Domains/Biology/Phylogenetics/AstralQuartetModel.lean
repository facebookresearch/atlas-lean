/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

namespace Domains.Biology.Phylogenetics.AstralQuartetModel

open scoped BigOperators Interval

-- A tree is observed through its displayed quartet splits, not through a rooting.
local notation "QuartetData" => (fun n : ℕ => Finset (Fin n × Fin n × Fin n × Fin n))

/-- **Rooted binary species-tree topology.** On $n$ labeled leaves, the clades
form a hierarchy of $2n-1$ nonempty sets containing every singleton and the
whole leaf set. They are listed from descendants to ancestors: of any two
clades in list order, the first is either properly contained in the second or
disjoint from it. The order of disjoint clades carries no biological meaning. -/
def IsBinaryHierarchy {n : ℕ} (t : List (Finset (Fin n))) : Prop :=
  (Finset.univ : Finset (Fin n)) ∈ t ∧
  (∀ i : Fin n, ({i} : Finset (Fin n)) ∈ t) ∧
  (∀ c ∈ t, c.Nonempty) ∧
  t.Pairwise (fun b c => (b ⊆ c ∧ b ≠ c) ∨ Disjoint b c) ∧
  t.length = 2 * n - 1

open Classical in
/-- **Shortest branch after suppressing the root.** Each nonroot clade $C$
has an incoming branch of positive length $\ell(C)$. If $C$ is a child of
the root, its unrooted edge has length $\ell(C)+\ell(C^{\mathrm c})$;
otherwise its edge retains length $\ell(C)$. The minimum of these unrooted
edge lengths is $f$. -/
def HasShortestUnrootedBranch {n : ℕ} (t : List (Finset (Fin n)))
    (len : Finset (Fin n) → ℝ) (f : ℝ) : Prop :=
  let root : Finset (Fin n) := Finset.univ
  let proper (c : Finset (Fin n)) : Prop := c ∈ t ∧ c ≠ root
  let rootChild (c : Finset (Fin n)) : Prop :=
    proper c ∧ ∀ d ∈ t, c ⊆ d → d = c ∨ d = root
  let unrootedLen (c : Finset (Fin n)) : ℝ :=
    if rootChild c then len c + len (root \ c) else len c
  (∀ c, proper c → 0 < len c) ∧
  (∀ c, proper c → f ≤ unrootedLen c) ∧
  ∃ c, proper c ∧ unrootedLen c = f

open Classical in
/-- **Displayed unrooted quartets.** The split $ij\mid k\ell$ is displayed
when a clade contains both leaves of one pair and neither leaf of the other.
The four labels must be distinct. Writing them with $i<j$, $k<\ell$, and
$i<k$ records each displayed split exactly once. -/
noncomputable def unrootedQuartets {n : ℕ} (h : Finset (Finset (Fin n))) :
    QuartetData n :=
  Finset.univ.filter fun z : Fin n × Fin n × Fin n × Fin n =>
    let (i, j, k, l) := z
    i < j ∧ k < l ∧ i < k ∧ j ≠ k ∧ j ≠ l ∧
      ∃ c ∈ h, (i ∈ c ∧ j ∈ c ∧ k ∉ c ∧ l ∉ c) ∨
               (k ∈ c ∧ l ∈ c ∧ i ∉ c ∧ j ∉ c)

open Classical in
/-- **Unrooted gene-tree probability under the multispecies coalescent.**
This is the probability that one error-free gene genealogy displays exactly
the quartet set $q$. Start with one lineage per leaf. Within each species
branch, each unordered pair of current lineages coalesces at rate $1$,
independently of the processes in disjoint populations. Thus with $k\ge 2$
lineages the waiting time is exponential with rate $\binom{k}{2}$ and the
merging pair is uniform. At a branch endpoint the surviving lineages enter
the parent population; above the root they coalesce without a time limit.
Only the resulting unrooted topology is observed. -/
noncomputable def mscGeneProbability {n : ℕ} (t : List (Finset (Fin n)))
    (len : Finset (Fin n) → ℝ) (q : QuartetData n) : ℝ :=
  -- Retain all gene clades formed so far. Their maximal elements are the
  -- current lineages; the others are needed to read out the final topology.
  let H := Finset (Finset (Fin n))
  let branch (b : Finset (Fin n)) (cont : H → ℝ) : H → ℝ :=
    -- No branch can see more than n - 1 mergers. A missing duration means
    -- the ancestral population above the root, not a branch of length zero.
    let evolve : ℕ → Option ℝ → H → ℝ :=
      Nat.rec (motive := fun _ => Option ℝ → H → ℝ)
        (fun _ h => cont h)
        (fun _ prev dur h =>
          let active := h.filter fun c =>
            c ⊆ b ∧ ∀ d ∈ h, c ⊆ d → c = d
          let r : ℝ := (active.card : ℝ) * ((active.card : ℝ) - 1) / 2
          let pairSum (remaining : Option ℝ) : ℝ :=
            ∑ c ∈ active, ∑ d ∈ active.erase c,
              prev remaining (insert (c ∪ d) h)
          if active.card ≤ 1 then cont h else
            match dur with
            | none => pairSum none / (2 * r)
            | some u =>
              -- Either the branch ends before the first merger, or a pair
              -- merges at time s. The ordered sum counts each pair twice.
              Real.exp (-(r * u)) * cont h +
                (∫ s in (0 : ℝ)..u,
                  (Real.exp (-(r * s)) / 2) * pairSum (some (u - s))))
    evolve n (if b = Finset.univ then none else some (len b))
  (t.foldr branch (fun h => if unrootedQuartets h = q then 1 else 0))
    ((Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))))

/-- **Exact ASTRAL reconstruction rule.** For every nonempty sample of
unrooted binary gene trees with displayed quartet sets $G_1,\ldots,G_m$,
the rule returns the quartet set $Q$ of an unrooted binary tree maximizing
$\sum_{i=1}^{m}|G_i\cap Q|$ over all such trees on the same labels.
Any fixed choice among maximizers is allowed. -/
def IsExactAstral {n : ℕ}
    (estimate : (m : ℕ) → (Fin m → QuartetData n) → QuartetData n) : Prop :=
  let valid (q : QuartetData n) : Prop :=
    ∃ t : List (Finset (Fin n)), IsBinaryHierarchy t ∧ unrootedQuartets t.toFinset = q
  ∀ (m : ℕ), 0 < m → ∀ g : Fin m → QuartetData n, (∀ i, valid (g i)) →
    let score (q : QuartetData n) : ℕ := ∑ i : Fin m, ((g i) ∩ q).card
    valid (estimate m g) ∧ ∀ q, valid q → score q ≤ score (estimate m g)

end Domains.Biology.Phylogenetics.AstralQuartetModel
