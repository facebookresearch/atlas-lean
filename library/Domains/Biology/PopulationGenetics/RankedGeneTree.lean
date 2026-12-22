/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A ranked genealogy in a dated species tree

A ranked tree specifies *which* two lineages merge at each step, not just the clades that
occur. We use the random-joining encoding of unordered pairs on labeled leaves. Both histories
run from the present towards the root (the reverse of the paper's vertex numbering).

Stadler and Degnan attribute enumeration over ranked coalescent histories and the
within-interval joint density to J. H. Degnan, N. A. Rosenberg and T. Stadler, “The probability
distribution of ranked gene trees on a species tree”, Mathematical Biosciences 235 (2012),
45–55, <https://doi.org/10.1016/j.mbs.2011.10.006> (their ref. 18, Background and proof of
Theorem 3). Their forward algorithm avoids enumerating the allocations.

The reference law below follows the first jump of competing unit-rate pairs in continuous
time. It neither tabulates boundary probabilities nor uses a partial fraction expansion.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Table 1, Theorems 1–3, Corollaries 4–5 and Remark 6 (not read; unverified).
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset

/-- A rooted binary species tree on `n` labeled leaves: a prescribed unordered pair merger
at each step and nonnegative divergence ages $a_0<\cdots<a_{n-2}$, youngest first. The age
data are indexed by `Fin (n - 1)`; with at most one leaf there are no divergence ages. -/
structure DatedTree (n : ℕ) where
  history : RankedHistory n
  age : Fin (n - 1) → ℝ
  increasing : StrictMono age
  nonneg : ∀ i, 0 ≤ age i

variable {n : ℕ}

/-- The unranked labeled topology of a merger order $G$ is the clade set
$H(G)=\bigcup_{q=0}^{n-1} P_q(G)$, where $P_q(G)$ is the partition into lineages after $q$
mergers. This retains the labels of the leaves in each clade, not the order of disjoint clades.
For $n=0$ the union is empty. -/
def topology (G : RankedHistory n) : Finset (Finset (Fin n)) :=
  (partitionsOf G).foldl (· ∪ ·) ∅

private theorem mem_fold_union (ss : List (Finset (Finset (Fin n)))) (a : Finset (Finset (Fin n)))
    (B : Finset (Fin n)) : B ∈ ss.foldl (· ∪ ·) a ↔ B ∈ a ∨ ∃ s ∈ ss, B ∈ s := by
  induction ss generalizing a with
  | nil => simp
  | cons s ss ih => simp only [List.foldl_cons, ih, mem_union, List.mem_cons]; aesop

/-- Forgetting merge times gives exactly the MSC clade set starting from singleton leaves. -/
theorem topology_eq_cladesAlong (G : RankedHistory n) :
    topology G = cladesAlong ((List.finRange n).map fun i => {i}) G (n - 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    ext B
    simp only [topology, mem_fold_union, notMem_empty, false_or, partitionsOf, blocksOf,
      List.mem_map, List.mem_range, cladesAlong, Nat.add_sub_cancel, mem_biUnion,
      mem_range, mergeAlong_singletons]
    aesop

/-- For a family $U$ of subsets of the $n$ labeled leaves, the fiber
$\{G : H(G)=U\}$ consists of all ordered pair-merger histories with exactly those clades.
It is empty if no such binary history realizes $U$. -/
def rankings (n : ℕ) (U : Finset (Finset (Fin n))) : Finset (RankedHistory n) :=
  univ.filter fun G => topology G = U

section Counting

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories

private abbrev layer (G : RankedHistory n) (i : ℕ) := (partitionsOf G).getD i ∅
private def seen (G : RankedHistory n) (i : ℕ) := (range (i + 1)).biUnion (layer G)

/-- In a partial merger history, each past clade belongs to a unique current lineage;
internal clades already formed have two disjoint children. -/
private structure Forest {α : Type*} [DecidableEq α] (H P : Finset (Finset α)) : Prop where
  current : P ⊆ H
  nonempty : ∀ B ∈ H, B.Nonempty
  separate : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  cover : ∀ B ∈ H, ∃ X ∈ P, B ⊆ X
  nested : ∀ B ∈ H, ∀ D ∈ H, B ⊆ D ∨ D ⊆ B ∨ Disjoint B D
  split : ∀ B ∈ H, 1 < B.card → ∃ X ∈ H, ∃ Y ∈ H, Disjoint X Y ∧ X ∪ Y = B

private theorem forest_merge {α : Type*} [DecidableEq α] {H P : Finset (Finset α)}
    (h : Forest H P) {X Y : Finset α} (hx : X ∈ P) (hy : Y ∈ P) (hxy : X ≠ Y) :
    Forest (insert (X ∪ Y) H) (insert (X ∪ Y) ((P.erase X).erase Y)) := by
  have past : ∀ B ∈ H, B ⊆ X ∪ Y ∨ Disjoint B (X ∪ Y) := by
    intro B hB
    obtain ⟨Z, hz, hbz⟩ := h.cover B hB
    by_cases e : Z = X
    · exact Or.inl (hbz.trans (e ▸ subset_union_left))
    by_cases f : Z = Y
    · exact Or.inl (hbz.trans (f ▸ subset_union_right))
    exact Or.inr ((disjoint_union_right.mpr ⟨h.separate Z hz X hx e,
      h.separate Z hz Y hy f⟩).mono_left hbz)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (h.current (mem_of_mem_erase (mem_of_mem_erase hB)))
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact (h.nonempty X (h.current hx)).mono subset_union_left
    · exact h.nonempty B hB
  · intro A hA B hB hne
    simp only [mem_insert, mem_erase] at hA hB
    rcases hA with rfl | ⟨ay, ax, ha⟩ <;> rcases hB with rfl | ⟨by', bx, hb⟩
    · exact (hne rfl).elim
    · exact disjoint_union_left.mpr ⟨h.separate X hx B hb bx.symm, h.separate Y hy B hb by'.symm⟩
    · exact disjoint_union_right.mpr ⟨h.separate A ha X hx ax, h.separate A ha Y hy ay⟩
    · exact h.separate A ha B hb hne
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact ⟨_, mem_insert_self .., Subset.rfl⟩
    obtain ⟨Z, hz, hbz⟩ := h.cover B hB
    by_cases e : Z = X
    · exact ⟨_, mem_insert_self .., hbz.trans (e ▸ subset_union_left)⟩
    by_cases f : Z = Y
    · exact ⟨_, mem_insert_self .., hbz.trans (f ▸ subset_union_right)⟩
    exact ⟨Z, mem_insert_of_mem (mem_erase.mpr ⟨f, mem_erase.mpr ⟨e, hz⟩⟩), hbz⟩
  · intro A hA B hB
    rcases mem_insert.mp hA with rfl | ha <;> rcases mem_insert.mp hB with rfl | hb
    · exact Or.inl Subset.rfl
    · exact Or.inr ((past B hb).imp_right fun hdis => hdis.symm)
    · exact (past A ha).imp_right Or.inr
    · exact h.nested A ha B hb
  · intro B hB hc
    rcases mem_insert.mp hB with rfl | hB
    · exact ⟨X, mem_insert_of_mem (h.current hx), Y, mem_insert_of_mem (h.current hy),
        h.separate X hx Y hy hxy, rfl⟩
    obtain ⟨A, ha, D, hd, had, e⟩ := h.split B hB hc
    exact ⟨A, mem_insert_of_mem ha, D, mem_insert_of_mem hd, had, e⟩

private theorem forest_seen (G : RankedHistory n) {i : ℕ} (hi : i < n) :
    Forest (seen G i) (layer G i) := by
  induction i with
  | zero =>
    have he := partitionsOf_getD_zero G
    simp only [seen, zero_add, range_one, singleton_biUnion, layer, he]
    refine ⟨Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro B h; obtain ⟨a, _, rfl⟩ := mem_image.mp h; exact singleton_nonempty a
    · intro X hX Y hY hne
      obtain ⟨a, _, rfl⟩ := mem_image.mp hX
      obtain ⟨b, _, rfl⟩ := mem_image.mp hY
      simpa using fun e => hne (congrArg _ e)
    · exact fun B h => ⟨B, h, Subset.rfl⟩
    · intro X hX Y hY
      obtain ⟨a, _, rfl⟩ := mem_image.mp hX
      obtain ⟨b, _, rfl⟩ := mem_image.mp hY
      by_cases e : a = b
      · exact Or.inl (e ▸ Subset.rfl)
      · exact Or.inr (Or.inr (disjoint_singleton.mpr e))
    · intro X hX hc; obtain ⟨a, _, rfl⟩ := mem_image.mp hX; simp at hc
  | succ i ih =>
    have h := ih (by omega)
    obtain ⟨X, hx, Y, hy, hxy, e⟩ := partitionsOf_getD_succ G hi
    change layer G (i + 1) = _ at e
    have step : seen G (i + 1) = insert (X ∪ Y) (seen G i) := by
      rw [seen, range_add_one, biUnion_insert, e]
      change _ ∪ seen G i = _
      ext B
      simp only [mem_union, mem_insert, mem_erase]
      have hk : B ∈ layer G i → B ∈ seen G i := fun hb => h.current hb
      aesop
    rw [step, e]
    exact forest_merge h hx hy hxy

/-- On a nonempty sample the clades of a ranked sequence of binary mergers form a binary
hierarchy: they contain the root and singletons, are nested or disjoint, and each nonsingleton
clade is the disjoint union of two clades. -/
theorem topology_isBinaryHierarchy (G : RankedHistory n) (hn : 0 < n) :
    IsBinaryHierarchy univ (topology G) := by
  have ht : topology G = seen G (n - 1) := by
    rw [topology_eq_cladesAlong, cladesAlong, seen]
    apply biUnion_congr rfl
    intro i hi
    rw [mergeAlong_singletons]
    have h : i < n := by have := mem_range.mp hi; omega
    simp [layer, partitionsOf, blocksOf, h]
  rw [ht]
  have h := forest_seen G (i := n - 1) (by omega)
  refine ⟨h.current ?_, fun B hb => ⟨h.nonempty B hb, subset_univ B⟩, ?_, h.nested, h.split⟩
  · unfold layer
    rw [partitionsOf_getD_pred G hn.ne']
    exact mem_singleton_self _
  · intro a _
    refine mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), ?_⟩
    unfold layer
    rw [partitionsOf_getD_zero]
    exact mem_image.mpr ⟨a, mem_univ _, rfl⟩

private theorem card_internal_of_binary {S : Finset (Fin n)} {H : Finset (Finset (Fin n))}
    (h : IsBinaryHierarchy S H) : (internalNodes H).card = S.card - 1 := by
  have htotal := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one h
  have hs : H.filter (fun B => ¬ 1 < B.card) = S.image ({·}) := by
    ext B
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hb, hc⟩
      have hp := (h.2.1 B hb).1.card_pos
      obtain ⟨a, he⟩ := card_eq_one.mp (by omega : B.card = 1)
      subst B
      exact ⟨a, (h.2.1 _ hb).2 (mem_singleton_self a), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨h.2.2.1 a ha, by simp⟩
  have he := card_filter_add_card_filter_not (s := H) (fun B => 1 < B.card)
  rw [hs, card_image_of_injective _ singleton_injective] at he
  unfold internalNodes
  omega

/-- In the topology of a ranked history on a nonempty sample, the subtree on a clade `B`
contains `|B|−1` nonsingleton clades (including `B` itself if it is nonsingleton). -/
theorem topology_subtreeInternalCount (G : RankedHistory n) (hn : 0 < n)
    {B : Finset (Fin n)} (hb : B ∈ topology G) :
    subtreeInternalCount (topology G) B = B.card - 1 := by
  have h := card_internal_of_binary (isBinaryHierarchy_filter (topology_isBinaryHierarchy G hn) hb)
  simpa [subtreeInternalCount, internalNodes, filter_filter, and_comm] using h

/-- If the merger histories with clade set `topology G` are in bijection with its labeled
histories (linear extensions of its internal clades), their number times the product of
`|B|−1` over all nonsingleton clades `B` is `(n−1)!`, for `n ≥ 2`. The multiplicative
count is the binary specialization of `card_labeledHistories_mul_prod`; the bijection is
an explicit premise, not a consequence of the hierarchy count. -/
theorem card_rankings_mul_of_equiv (G : RankedHistory n) (hn : 2 ≤ n)
    (e : ↥(rankings n (topology G)) ≃ ↥(labeledHistories (topology G))) :
    (rankings n (topology G)).card *
      ∏ B ∈ (topology G).filter (fun B => 1 < B.card), (B.card - 1) = (n - 1).factorial := by
  have h := topology_isBinaryHierarchy G (by omega)
  have c : (rankings n (topology G)).card = (labeledHistories (topology G)).card := by
    simpa using Fintype.card_congr e
  have root := card_internal_of_binary h
  simp only [card_univ, Fintype.card_fin] at root
  have hprod := card_labeledHistories_mul_prod
    (Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy h)
  rw [root] at hprod
  rw [c, ← hprod]
  congr 1
  exact prod_congr rfl fun B hb => (topology_subtreeInternalCount G (by omega)
    (mem_filter.mp hb).1).symm

end Counting

/-- For a population with descendant leaves $z$, $k_z(q)$ is the number of blocks
$B$ of the gene partition after $q$ prescribed mergers satisfying $B\subseteq z$. -/
def occupancy (G : RankedHistory n) (q : ℕ) (z : Finset (Fin n)) : ℕ :=
  ((blocksAfter G q).filter fun B => B ⊆ z).length

/-- A prefix of $q$ gene mergers fits the extant populations $P$ when every block
$B$ left by that prefix satisfies $B\subseteq z$ for some $z\in P$. For a valid history
and a population partition this tests the prescribed pair constraints, not merely the total
number of available lineages. -/
def fits (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) : Bool :=
  (blocksAfter G q).all fun B => P.any fun z => B ⊆ z

/-- The total hazard after $q$ prescribed mergers is
$\lambda(q)=\sum_{z\in P}\binom{k_z(q)}{2}$, where $k_z(q)$ counts current gene blocks
contained in population $z$. Each eligible unordered pair has rate one, including pairs whose
merger would violate the ranking. The sum ranges over entries of the population list. -/
def totalRate (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) : ℕ :=
  (P.map fun z => (occupancy G q z).choose 2).sum

/-- The lineage cutoff after $r$ finite epochs is
$g_r=n-\max\{q<n:\operatorname{fits}(P_r,G,q)\}$, with empty maximum zero. Here $P_r$ is
the species partition after $r$ species mergers. A gene prefix fits if every remaining block
is contained in one population of $P_r$ (the LCA condition of Eq. 8). -/
def minimumLineages (S : DatedTree n) (G : RankedHistory n) (r : ℕ) : ℕ :=
  n - ((range n).filter fun q => fits (blocksAfter S.history r) G q).sup id

/-- For $0\le e<n-2$, the finite epoch is the pair $(P_{e+1},a_{e+1}-a_e)$:
`blocksAfter S.history (e + 1)` gives the populations and `S.age (e + 1) - S.age e` the
positive elapsed time, with ages in increasing order. Neither terminal edges before $a_0$ nor
the unbounded root population are finite epochs. -/
def epoch (S : DatedTree n) (e : Fin (n - 2)) : List (Finset (Fin n)) × ℝ :=
  (blocksAfter S.history (e.val + 1),
    S.age ⟨e.val + 1, by omega⟩ - S.age ⟨e.val, by omega⟩)

/-- For populations $P$, prefix length $q$, and interval length $t\ge0$, the
ordered waiting-time weight for no merger is $I(q,0,t)=\exp(-\lambda(q)t)$. For $m+1$
prescribed mergers, if $q<n-1$ and the next prefix fits $P$, the weight is

$$I(q,m+1,t)=\int_0^t \exp(-\lambda(q)u) I(q+1,m,t-u)\,du.$$

Otherwise it is zero. The rate of the prescribed pair is one; $\lambda(q)$ counts *all*
eligible pairs. The final no-merger stretch is included. For general real $t$ the definition
uses the oriented interval integral, not a probability interpretation. -/
noncomputable def intervalMass (P : List (Finset (Fin n))) (G : RankedHistory n) :
    ℕ → ℕ → ℝ → ℝ
  | q, 0, t => Real.exp (-(totalRate P G q : ℝ) * t)
  | q, m + 1, t => if q < n - 1 ∧ fits P G (q + 1) then
      ∫ u in (0 : ℝ)..t, Real.exp (-(totalRate P G q : ℝ) * u) *
        intervalMass P G (q + 1) m (t - u)
    else 0

/-- With no prescribed jump the interval factor is survival against *every* eligible pair. -/
theorem intervalMass_noJump (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) (t : ℝ) :
    intervalMass P G q 0 t = Real.exp (-(totalRate P G q : ℝ) * t) := rfl

/-- A positive number of jumps in zero elapsed time has weight zero. -/
theorem intervalMass_zero_time (P : List (Finset (Fin n))) (G : RankedHistory n) (q m : ℕ) :
    intervalMass P G q (m + 1) 0 = 0 := by simp [intervalMass]

/-- Ordered waiting-time weights are nonnegative on intervals of nonnegative duration. -/
theorem intervalMass_nonneg (P : List (Finset (Fin n))) (G : RankedHistory n) (q m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ intervalMass P G q m t := by
  induction m generalizing q t with
  | zero => exact (Real.exp_pos _).le
  | succ m ih =>
    rw [intervalMass]
    split
    · exact intervalIntegral.integral_nonneg ht fun u hu =>
        mul_nonneg (Real.exp_pos _).le (ih _ (sub_nonneg.mpr hu.2))
    · exact le_rfl

/-- Let $r_j=\operatorname{totalRate}(P,G,q+j)$ for $0\le j\le m$. The spectral
expression at duration $t$ is

$$\sum_{j=0}^m \frac{\exp(-r_jt)}{\prod_{0\le k\le m,\ k\ne j}(r_k-r_j)}.$$

Indices run from young to old. The empty product is one. As a real expression this uses
Lean's total division even when rates coincide. No transition interpretation is part of the
definition; equality with the ordered integral on a feasible epoch is the content of Eq. 4. -/
noncomputable def spectral (P : List (Finset (Fin n))) (G : RankedHistory n)
    (q m : ℕ) (t : ℝ) : ℝ :=
  let rate := fun j : ℕ => (totalRate P G (q + j) : ℝ)
  ∑ j ∈ range (m + 1), Real.exp (-rate j * t) / ∏ k ∈ (range (m + 1)).erase j, (rate k - rate j)

/-- With $m=0$, for any populations, history, prefix $q$ and real $t$,
the single spectral term equals the no-jump integral weight $\exp(-\lambda(q)t)$ because
the denominator is an empty product. This also covers $\lambda(q)=0$. -/
theorem spectral_noJump (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) (t : ℝ) :
    spectral P G q 0 t = intervalMass P G q 0 t := by simp [spectral, intervalMass]

/-- For a prescribed ranked history and terminal payoff $K$, let $A(E,q)$ sum
weights over allocations of the remaining mergers to the finite epochs in $E$. It satisfies
$A([],q)=K(q)$ and, for first epoch $(P,t)$ and remaining list $E'$, the recursion

$$A((P,t)::E',q)=\sum_{0\le m<n-q} I_P(q,m,t) A(E',q+m).$$

Here $I_P$ is the ordered interval integral; the sum is empty when $n\le q$. -/
noncomputable def pathSum (G : RankedHistory n) (K : ℕ → ℝ) :
    List (List (Finset (Fin n)) × ℝ) → ℕ → ℝ
  | [], q => K q
  | (P, t) :: es, q => ∑ m ∈ range (n - q),
      intervalMass P G q m t * pathSum G K es (q + m)

/-- Taking the last finite epoch out of an allocation sum passes its one-interval
expectation back as the terminal payoff. This is the (unpruned) conditioning identity. -/
theorem pathSum_append_epoch (G : RankedHistory n) (K : ℕ → ℝ)
    (es : List (List (Finset (Fin n)) × ℝ)) (P : List (Finset (Fin n))) (t : ℝ) (q : ℕ) :
    pathSum G K (es ++ [(P, t)]) q = pathSum G (fun a => ∑ m ∈ range (n - a),
      intervalMass P G a m t * K (a + m)) es q := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨Q, u⟩
    simp only [List.cons_append, pathSum, ih]

/-- Nonnegative terminal payoffs have nonnegative integrated weight over nonnegative epochs. -/
theorem pathSum_nonneg (G : RankedHistory n) {K : ℕ → ℝ} (hK : ∀ a, 0 ≤ K a)
    (es : List (List (Finset (Fin n)) × ℝ)) (hs : ∀ e ∈ es, 0 ≤ e.2) (q : ℕ) :
    0 ≤ pathSum G K es q := by
  induction es generalizing q with
  | nil => exact hK q
  | cons e es ih =>
    rcases e with ⟨P, t⟩
    exact sum_nonneg fun m _ => mul_nonneg
      (intervalMass_nonneg P G q m (hs _ List.mem_cons_self))
      (ih (fun x h => hs x (List.mem_cons_of_mem _ h)) _)

/-- If $q<n$, split the path sum over the same finite epochs and history
by the terminal lineage count. For any real terminal payoff $K$, writing $A_K(q)$ for the
path sum starting at merger $q$ and $J_\ell(a)=\mathbf{1}_{n-a=\ell}$, one has

$$A_K(q)=\sum_{\ell=1}^n A_{J_\ell}(q) K(n-\ell).$$ -/
theorem pathSum_split (G : RankedHistory n) (K : ℕ → ℝ)
    (es : List (List (Finset (Fin n)) × ℝ)) (q : ℕ) (hq : q < n) :
    pathSum G K es q = ∑ ℓ ∈ Icc 1 n,
      pathSum G (fun a => if n - a = ℓ then 1 else 0) es q * K (n - ℓ) := by
  induction es generalizing q with
  | nil =>
    simp only [pathSum, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_Icc,
      show 1 ≤ n - q by omega, Nat.sub_le, and_self, ite_true]
    congr 1
    omega
  | cons e es ih =>
    rcases e with ⟨P, t⟩
    simp only [pathSum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have hqm : q + m < n := by have := mem_range.mp hm; omega
    rw [ih _ hqm, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- For the finite epoch list $E$ in young-to-old order, the boundary
mass is $B_r(\ell)=A_{J_\ell}(E_{<r},0)$, with terminal payoff
$J_\ell(q)=\mathbf{1}_{n-q=\ell}$. It sums allocations compatible with the prescribed
ranking that leave exactly $\ell$ lineages; taking more epochs than exist uses the whole list. -/
noncomputable def boundaryMass (S : DatedTree n) (G : RankedHistory n) (r ℓ : ℕ) : ℝ :=
  pathSum G (fun q => if n - q = ℓ then 1 else 0)
    (((List.finRange (n - 2)).map (epoch S)).take r) 0

/-- With no finite epoch elapsed, $B_0(\ell)=1$ for $\ell=n$ and
$B_0(\ell)=0$ otherwise: all sampled lineages remain at the youngest divergence. -/
theorem boundaryMass_initial (S : DatedTree n) (G : RankedHistory n) (ℓ : ℕ) :
    boundaryMass S G 0 ℓ = if n = ℓ then 1 else 0 := by simp [boundaryMass, pathSum]

/-- After $q$ prescribed mergers in an $n$-leaf history, the factor for its
specified order of all remaining pairs in one population is
$R_n(q)=(\prod_{k=2}^{n-q}\binom{k}{2})^{-1}$. The empty product contributes one. -/
noncomputable def rootSuffix (n q : ℕ) : ℝ :=
  (∏ k ∈ Icc 2 (n - q), (k.choose 2 : ℝ))⁻¹

/-- The probability of the required remaining order is the reciprocal of the number of
ranked histories of the remaining lineages (Theorem 1, Eq. 2). -/
theorem rootSuffix_eq_inv_card (n q : ℕ) :
    rootSuffix n q = (Fintype.card (RankedHistory (n - q)) : ℝ)⁻¹ := by
  rw [rootSuffix, card_rankedHistory, Nat.cast_prod]

/-- For dated species tree $S$ and ranked gene history $G$ on the same
labels, $P(G\mid S)=A_{R_n}(E,0)$, the path sum over all finite epochs $E$ with initial
prefix zero and terminal payoff $R_n(q)=(\prod_{k=2}^{n-q}\binom{k}{2})^{-1}$. Thus both the
finite-interval jump times and the prescribed order above the root enter the weight.
Stadler and Degnan (2012, Background and proof of Theorem 3) attribute the history enumeration
and interval density to Degnan, Rosenberg and Stadler (2012), their reference 18. -/
noncomputable def rankedProbability (S : DatedTree n) (G : RankedHistory n) : ℝ :=
  pathSum G (rootSuffix n) ((List.finRange (n - 2)).map (epoch S)) 0

/-- For $n>0$ labeled leaves let $B_{n-2}(\ell)$ be the
mass reaching the root boundary in the prescribed order with $\ell$ surviving lineages.
Writing $H_\ell$ for the number of ranked histories of $\ell$ lineages, the probability is
$P(G\mid S)=\sum_{\ell=1}^n B_{n-2}(\ell)/H_\ell$. The sum is over all counts, without
LCA pruning; the epoch index uses natural subtraction. -/
theorem rankedProbability_root_all (S : DatedTree n) (G : RankedHistory n) (hn : 0 < n) :
    rankedProbability S G = ∑ ℓ ∈ Icc 1 n,
      boundaryMass S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ) := by
  rw [rankedProbability, pathSum_split _ _ _ _ hn]
  apply sum_congr rfl
  intro ℓ hℓ
  have ht : ((List.finRange (n - 2)).map (epoch S)).length = n - 2 := by simp
  rw [boundaryMass, List.take_of_length_le ht.le, rootSuffix_eq_inv_card,
    Nat.sub_sub_self (mem_Icc.mp hℓ).2, div_eq_mul_inv]

/-- The model assigns nonnegative mass to each prescribed ranked history. -/
theorem rankedProbability_nonneg (S : DatedTree n) (G : RankedHistory n) :
    0 ≤ rankedProbability S G := by
  apply pathSum_nonneg
  · intro a
    exact inv_nonneg.mpr (prod_nonneg fun k _ => Nat.cast_nonneg _)
  · intro e h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact sub_nonneg.mpr (S.increasing (show (⟨j.val, by omega⟩ : Fin (n - 1)) <
      ⟨j.val + 1, by omega⟩ from by simp [Fin.lt_def])).le

/-- A feasible prefix leaves at least the LCA lower bound of lineages. -/
theorem minimumLineages_le (S : DatedTree n) (G : RankedHistory n) {r q : ℕ}
    (hq : q < n) (hf : fits (blocksAfter S.history r) G q = true) :
    minimumLineages S G r ≤ n - q := by
  exact Nat.sub_le_sub_left (Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hq, hf⟩)) n

/-- The initial table is $F_0(\ell)=\mathbf{1}_{\ell=n}$. For finite epoch
$e$ with populations $P$ and duration $t$, put $F_{e+1}(\ell)=0$ for $\ell<g_{e+1}$;
otherwise set

$$F_{e+1}(\ell)=\sum_{k=\max(\ell,g_e)}^n F_e(k) D_P(n-k,k-\ell,t).$$

Here $g_e$ is the minimum-lineage cutoff and $D_P$ the spectral sum. The row after $r$
epochs uses the first $r$ available epochs, including all of them if $r>n-2$. -/
noncomputable def forwardRow (S : DatedTree n) (G : RankedHistory n) (r : ℕ) : ℕ → ℝ :=
  ((List.finRange (n - 2)).take r).foldl (fun prev e ℓ =>
    if minimumLineages S G (e.val + 1) ≤ ℓ then
      ∑ k ∈ Icc (max ℓ (minimumLineages S G e.val)) n,
        prev k * spectral (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2
    else 0) (fun ℓ => if ℓ = n then 1 else 0)

/-- The forward-table expression for the ranked topology is
$\sum_{\ell=g_{n-2}}^n F_{n-2}(\ell)/H_\ell$, where $g$ is the lineage cutoff, $F$ the
spectral forward table, and $H_\ell$ the number of ranked histories on $\ell$ lineages.
Its equality with the ordered waiting-time path sum is a separate statement. -/
noncomputable def tableProbability (S : DatedTree n) (G : RankedHistory n) : ℝ :=
  ∑ ℓ ∈ Icc (minimumLineages S G (n - 2)) n,
    forwardRow S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ)

/-- Assign an internal node its branch length; terminal branches never contain two lineages. -/
def withStem (t : ℝ) : SpeciesTree n → SpeciesTree n
  | .leaf j => .leaf j
  | .node l r _ => .node l r t

/-- Decode the dated merger order into the existing branch-length species tree. A new
internal branch acquires its length (parent age minus birth age) when it next merges.
The smaller selected index is replaced and the larger deleted, exactly as in `blocksAfter`.
The root's unused stem is zero. -/
def DatedTree.toSpeciesTree (S : DatedTree n) (hn : 0 < n) : SpeciesTree n :=
  let initial := (List.finRange n).map fun j => (SpeciesTree.leaf j, (0 : ℝ))
  let defaultTree := SpeciesTree.leaf (⟨0, hn⟩ : Fin n)
  let forest := (List.finRange (n - 1)).foldl (fun bs i =>
    let p := (S.history i).1.map Fin.valEmbedding
    let a := p.min.getD 0
    let b := p.max.getD 0
    let x := bs.getD a (defaultTree, 0)
    let y := bs.getD b (defaultTree, 0)
    let t := S.age i
    let tree := SpeciesTree.node (withStem (t - x.2) x.1) (withStem (t - y.2) y.1) 0
    (bs.set a (tree, t)).eraseIdx b) initial
  (forest.getD 0 (defaultTree, 0)).1

end Domains.Biology.PopulationGenetics.RankedGeneTree
