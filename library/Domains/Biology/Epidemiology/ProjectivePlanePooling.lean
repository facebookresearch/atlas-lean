/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.DifferenceSetProjectivePlane
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Exact definite-defectives decoding with projective-plane pooling matrices

## Pooled testing

`M` samples, each positive or negative, are assigned to `N` pools by a binary pooling matrix
`H : Matrix ι α Bool`, with `H i j = true` when sample `j` goes into pool `i`. In the noiseless
model a pool tests positive exactly when it contains a positive sample (`noiselessOutcome`). The
definite-defectives (DD) decoder (`ddDecode`) declares negative every sample lying in a pool that
tests negative, then declares positive every sample that is the only sample of a positive pool not
yet declared negative; it leaves every other sample undecoded. With correct test results it makes
no mistake: a sample declared negative is negative, and a sample declared positive is positive
(`ddDecode_noiselessOutcome_sound`, for every pooling matrix).

The pool–sample graph of `H` is the bipartite graph on pools and samples with an edge between
pool `i` and sample `j` when `H i j = true` (`poolSampleGraph`). Its girth is at least `6`
exactly when any two distinct samples share at most one pool, and exactly when any two distinct
pools share at most one sample (`six_le_egirth_poolSampleGraph_iff_cols`,
`six_le_egirth_poolSampleGraph_iff_rows`).

## Projective-plane pooling matrices

Let `D ⊆ ZMod (m ^ 2 + m + 1)` be a perfect difference set with `m + 1` elements: every nonzero
residue is `a - b` for exactly one ordered pair `(a, b)` of elements of `D`. Its translates
`ℓ +ᵥ D` are the lines of a finite projective plane of order `m`
(`MetaMathlibExt.perfectDifferenceSet_translates_projectivePlane`). The `m + 1` lines through the
point `0` are deleted; the samples are the remaining `m ^ 2` lines, each recorded by its shift
`ℓ`. For a set `S` of `d₁` of the deleted lines, the pools are the points other than `0` on the
lines of `S`. The projective-plane pooling matrix (`ppolMatrix`) puts sample `ℓ` into pool `B`
when `B ∈ ℓ +ᵥ D`; it is a `d₁ m × m ^ 2` matrix.

## Main result

`exact_dd_decoding_ppolMatrix`: every sample of the projective-plane pooling matrix is in exactly
`d₁` pools and every pool contains exactly `m` samples; two distinct samples share at most one
pool, two distinct pools share at most one sample, and the pool–sample graph has girth at least
`6`; and when `1 ≤ d₁` and at most `d₁ - 1` samples are positive, the DD decoder classifies every
sample correctly from the noiseless outcomes of the `d₁ m` pools alone. The theorem also restates
the facts the construction rests on: the no-false-positive property of DD for every pooling
matrix, the projective plane formed by the translates of `D`, and the numbers of deleted lines,
samples and pools.

The source takes `m` to be a prime power and the first `d₁` lines through `0` in its numbering;
the results hold for every `m` with a perfect difference set of `m + 1` elements and for every
choice of `d₁` lines through `0`. Singer's theorem
(`MetaMathlibExt.singer_cyclic_difference_set_exists`) provides such a set for every prime power
`m`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section II-B (the
DD algorithm, and its proposition citing M. Aldridge, O. Johnson and J. Scarlett, *Group testing:
an information theory perspective*, Lemma 2.2) and Section IV (perfect difference sets and finite
projective planes, the PPoL algorithm, the propositions on degrees and intersections, the girth
corollary and the detection theorem).
-/

open Finset Pointwise

@[expose] public section

namespace Domains.Biology.Epidemiology.ProjectivePlanePooling

section Pooling

variable {ι α : Type*}

/-- **Noiseless outcomes of a pooling matrix.** For a binary pooling matrix `H : Matrix ι α Bool`
(`H i j = true` when sample `j` goes into pool `i`) and the states `x : α → Bool` of the samples
(`x j = true` when sample `j` is positive), pool `i` tests positive exactly when it contains a
positive sample: `noiselessOutcome H x i = true` if and only if `H i j = true` and `x j = true`
for some sample `j`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section II-A: the
noiseless model `y = H x` over the Boolean algebra. -/
def noiselessOutcome [Fintype α] (H : Matrix ι α Bool) (x : α → Bool) (i : ι) : Bool :=
  decide (∃ j, H i j = true ∧ x j = true)

-- The verdicts of the definite-defectives decoder on a sample.
inductive DDVerdict where
  -- The sample is declared negative.
  | negative
  -- The sample is declared positive.
  | positive
  -- The sample is left undecoded.
  | undecoded
  deriving DecidableEq, Repr

-- Step (i) of the DD decoder: sample `j` lies in a pool whose outcome is negative.
def ddCleared (H : Matrix ι α Bool) (y : ι → Bool) (j : α) : Prop :=
  ∃ i, H i j = true ∧ y i = false

-- Step (ii) of the DD decoder: sample `j` lies in a positive pool all of whose other samples
-- satisfy step (i).
def ddFlagged (H : Matrix ι α Bool) (y : ι → Bool) (j : α) : Prop :=
  ∃ i, H i j = true ∧ y i = true ∧ ∀ k, H i k = true → k ≠ j → ddCleared H y k

instance [Fintype ι] (H : Matrix ι α Bool) (y : ι → Bool) : DecidablePred (ddCleared H y) :=
  fun _ => by unfold ddCleared; infer_instance

instance [Fintype ι] [Fintype α] [DecidableEq α] (H : Matrix ι α Bool) (y : ι → Bool) :
    DecidablePred (ddFlagged H y) := fun j =>
  have : ∀ i, Decidable (∀ k, H i k = true → k ≠ j → ddCleared H y k) := fun _ => inferInstance
  by unfold ddFlagged; infer_instance

/-- **Definite-defectives (DD) decoder.** For a binary pooling matrix `H : Matrix ι α Bool`
(`H i j = true` when sample `j` goes into pool `i`) and test outcomes `y : ι → Bool`
(`y i = true` when pool `i` tests positive), the verdict on sample `j` is

* `negative` if `j` lies in a pool `i` with `y i = false` (step (i));
* otherwise `positive` if `j` lies in a pool `i` with `y i = true` all of whose other samples are
  declared negative by step (i), so that `j` is the only sample of that positive pool not yet
  declared negative (step (ii));
* otherwise `undecoded`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section II-B: the DD
algorithm. -/
def ddDecode [Fintype ι] [Fintype α] [DecidableEq α] (H : Matrix ι α Bool) (y : ι → Bool)
    (j : α) : DDVerdict :=
  if ddCleared H y j then .negative else if ddFlagged H y j then .positive else .undecoded

/-- **Pool–sample graph of a pooling matrix.** For a binary pooling matrix `H : Matrix ι α Bool`,
the simple graph on the disjoint union `ι ⊕ α` of pools and samples in which pool `i` and sample
`j` are adjacent exactly when `H i j = true`, with no edge between two pools or between two
samples.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section II-A: a
pooling matrix is the biadjacency matrix of a bipartite graph. -/
def poolSampleGraph (H : Matrix ι α Bool) : SimpleGraph (ι ⊕ α) where
  Adj u v := ∃ i j, H i j = true ∧ (u = .inl i ∧ v = .inr j ∨ u = .inr j ∧ v = .inl i)
  symm := ⟨fun _ _ ⟨i, j, h, hv⟩ => ⟨i, j, h, hv.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun u ⟨i, j, _, hv⟩ => by rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

@[simp] theorem poolSampleGraph_adj_inl_inr (H : Matrix ι α Bool) (i : ι) (j : α) :
    (poolSampleGraph H).Adj (.inl i) (.inr j) ↔ H i j = true := by
  simp [poolSampleGraph]

@[simp] theorem poolSampleGraph_adj_inr_inl (H : Matrix ι α Bool) (i : ι) (j : α) :
    (poolSampleGraph H).Adj (.inr j) (.inl i) ↔ H i j = true := by
  simp [poolSampleGraph]

@[simp] theorem poolSampleGraph_not_adj_inl_inl (H : Matrix ι α Bool) (i i' : ι) :
    ¬ (poolSampleGraph H).Adj (.inl i) (.inl i') := by
  simp [poolSampleGraph]

@[simp] theorem poolSampleGraph_not_adj_inr_inr (H : Matrix ι α Bool) (j j' : α) :
    ¬ (poolSampleGraph H).Adj (.inr j) (.inr j') := by
  simp [poolSampleGraph]

end Pooling

section Soundness

variable {ι α : Type*} [Fintype α]

-- Step (i) with correct outcomes clears only negative samples.
private theorem eq_false_of_ddCleared (H : Matrix ι α Bool) (x : α → Bool) {j : α}
    (h : ddCleared H (noiselessOutcome H x) j) : x j = false := by
  obtain ⟨i, hij, hi⟩ := h
  simp only [noiselessOutcome, decide_eq_false_iff_not, not_exists, not_and] at hi
  cases hx : x j
  · rfl
  · exact absurd hx (by simpa using hi j hij)

-- DD with correct outcomes makes no mistake, for every pooling matrix (Aldridge, Johnson and
-- Scarlett, Lemma 2.2).
theorem ddDecode_noiselessOutcome_sound [Fintype ι] [DecidableEq α] (H : Matrix ι α Bool)
    (x : α → Bool) (j : α) :
    (ddDecode H (noiselessOutcome H x) j = .negative → x j = false) ∧
      (ddDecode H (noiselessOutcome H x) j = .positive → x j = true) := by
  constructor
  · intro h
    unfold ddDecode at h
    split_ifs at h with h₁
    exact eq_false_of_ddCleared H x h₁
  · intro h
    unfold ddDecode at h
    split_ifs at h with h₁ h₂
    obtain ⟨i, hij, hi, hrest⟩ := h₂
    simp only [noiselessOutcome, decide_eq_true_eq] at hi
    obtain ⟨k, hik, hk⟩ := hi
    by_cases hkj : k = j
    · rwa [← hkj]
    · have := eq_false_of_ddCleared H x (hrest k hik hkj)
      rw [hk] at this
      exact absurd this (by decide)

end Soundness

section Girth

variable {ι α : Type*}

-- No two distinct samples lie in two distinct common pools.
private def NoFourCycle (H : Matrix ι α Bool) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' → H i j = true → H i' j = true → H i j' = true → H i' j' = true →
    False

-- The two-colouring of the pool–sample graph by the side of each vertex.
private def sideColoring (H : Matrix ι α Bool) : (poolSampleGraph H).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v => v.isLeft) (by
    rintro (i | j) (i' | j') h <;> simp_all)

private theorem six_le_egirth_poolSampleGraph_iff_noFourCycle (H : Matrix ι α Bool) :
    6 ≤ (poolSampleGraph H).egirth ↔ NoFourCycle H := by
  constructor
  · intro hg i i' j j' hi hj h1 h2 h3 h4
    have a1 : (poolSampleGraph H).Adj (.inl i) (.inr j) :=
      (poolSampleGraph_adj_inl_inr H i j).mpr h1
    have a2 : (poolSampleGraph H).Adj (.inr j) (.inl i') :=
      (poolSampleGraph_adj_inr_inl H i' j).mpr h2
    have a3 : (poolSampleGraph H).Adj (.inl i') (.inr j') :=
      (poolSampleGraph_adj_inl_inr H i' j').mpr h4
    have a4 : (poolSampleGraph H).Adj (.inr j') (.inl i) :=
      (poolSampleGraph_adj_inr_inl H i j').mpr h3
    let w : (poolSampleGraph H).Walk (.inl i) (.inl i) :=
      .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))
    have hw : w.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [hj, hi.symm]
      · simp [hi, hj]
    have := hw.egirth_le_length
    have hlen : w.length = 4 := rfl
    rw [hlen] at this
    have := hg.trans this
    norm_num at this
  · intro hH
    rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have heven : Even w.length := ((sideColoring H).even_length_iff_congr w).mpr Iff.rfl
    have h4 : w.length ≠ 4 := by
      intro hlen
      rcases w with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4', _ | ⟨h5, w⟩⟩⟩⟩⟩
      all_goals simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
      all_goals try omega
      rename_i v1 v2 v3
      have hnd := hw.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      obtain ⟨⟨h12, h13, h1a⟩, ⟨h23, h2a⟩, h3a⟩ := hnd
      rcases a with i | j <;> rcases v1 with i1 | j1 <;> rcases v2 with i2 | j2 <;>
        rcases v3 with i3 | j3 <;>
        simp only [poolSampleGraph_adj_inl_inr, poolSampleGraph_adj_inr_inl,
          poolSampleGraph_not_adj_inl_inl, poolSampleGraph_not_adj_inr_inr] at h1 h2 h3' h4'
      · exact hH i i2 j1 j3 (fun h => h2a (by rw [h])) (fun h => h13 (by rw [h])) h1 h2 h4' h3'
      · exact hH i1 i3 j j2 (fun h => h13 (by rw [h])) (fun h => h2a (by rw [h])) h1 h4' h2 h3'
    have : 6 ≤ w.length := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact_mod_cast this

private theorem noFourCycle_iff_cols [Fintype ι] (H : Matrix ι α Bool) :
    NoFourCycle H ↔ ∀ j j' : α, j ≠ j' →
      (univ.filter fun i => H i j = true ∧ H i j' = true).card ≤ 1 := by
  constructor
  · intro hH j j' hj
    rw [Finset.card_le_one]
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    by_contra hii
    exact hH i i' j j' hii hj hi.1 hi'.1 hi.2 hi'.2
  · intro h i i' j j' hi hj h1 h2 h3 h4
    have := Finset.card_le_one.mp (h j j' hj) i (by simp [h1, h3]) i' (by simp [h2, h4])
    exact hi this

private theorem noFourCycle_iff_rows [Fintype α] (H : Matrix ι α Bool) :
    NoFourCycle H ↔ ∀ i i' : ι, i ≠ i' →
      (univ.filter fun j => H i j = true ∧ H i' j = true).card ≤ 1 := by
  -- The columns of the transpose are the rows of `H`, and its four-cycles are those of `H`.
  refine Iff.trans ?_ (noFourCycle_iff_cols H.transpose)
  constructor
  · intro h j j' i i' hj hi h1 h2 h3 h4
    exact h i i' j j' hi hj h1 h3 h2 h4
  · intro h i i' j j' hi hj h1 h2 h3 h4
    exact h j j' i i' hj hi h1 h3 h2 h4

-- Girth at least `6` is equivalent to two distinct samples sharing at most one pool.
theorem six_le_egirth_poolSampleGraph_iff_cols [Fintype ι] (H : Matrix ι α Bool) :
    6 ≤ (poolSampleGraph H).egirth ↔ ∀ j j' : α, j ≠ j' →
      (univ.filter fun i => H i j = true ∧ H i j' = true).card ≤ 1 :=
  (six_le_egirth_poolSampleGraph_iff_noFourCycle H).trans (noFourCycle_iff_cols H)

-- Girth at least `6` is equivalent to two distinct pools sharing at most one sample.
theorem six_le_egirth_poolSampleGraph_iff_rows [Fintype α] (H : Matrix ι α Bool) :
    6 ≤ (poolSampleGraph H).egirth ↔ ∀ i i' : ι, i ≠ i' →
      (univ.filter fun j => H i j = true ∧ H i' j = true).card ≤ 1 :=
  (six_le_egirth_poolSampleGraph_iff_noFourCycle H).trans (noFourCycle_iff_rows H)

end Girth

section Exact

variable {ι α : Type*} [Fintype ι]

-- If every pool of sample `j` contains a sample of `T`, and `j ∉ T`, and two distinct samples
-- share at most one pool, then `j` lies in at most `|T|` pools.
private theorem card_pools_le_of_forall_exists (H : Matrix ι α Bool)
    (hshare : ∀ j j' : α, j ≠ j' →
      (univ.filter fun i => H i j = true ∧ H i j' = true).card ≤ 1)
    {j : α} {T : Finset α} (hjT : j ∉ T) (h : ∀ i, H i j = true → ∃ k ∈ T, H i k = true) :
    (univ.filter fun i => H i j = true).card ≤ T.card := by
  have : Nonempty α := ⟨j⟩
  choose! f hfT hfH using h
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hi : H i j = true := by simpa using hi
    exact hfT i hi
  · intro i hi i' hi' hii
    have hi : H i j = true := by simpa using hi
    have hi' : H i' j = true := by simpa using hi'
    have hne : j ≠ f i := fun h => hjT (h ▸ hfT i hi)
    have hcard := hshare j (f i) hne
    exact Finset.card_le_one.mp hcard i (by simp [hi, hfH i hi]) i'
      (by simp [hi', hii, hfH i' hi'])

-- Exact decoding for a design whose samples lie in at least `d` pools each, any two of them
-- sharing at most one pool, when at most `d - 1` samples are positive and `1 ≤ d`.
theorem ddDecode_noiselessOutcome_exact [Fintype α] [DecidableEq α] (H : Matrix ι α Bool) {d : ℕ}
    (hd : 1 ≤ d)
    (hdeg : ∀ j : α, d ≤ (univ.filter fun i => H i j = true).card)
    (hshare : ∀ j j' : α, j ≠ j' →
      (univ.filter fun i => H i j = true ∧ H i j' = true).card ≤ 1)
    (x : α → Bool) (hx : (univ.filter fun j => x j = true).card ≤ d - 1) (j : α) :
    ddDecode H (noiselessOutcome H x) j = if x j = true then .positive else .negative := by
  set P := univ.filter fun j => x j = true with hP
  -- Every negative sample is cleared by step (i).
  have hneg : ∀ k, x k = false → ddCleared H (noiselessOutcome H x) k := by
    intro k hk
    by_contra hnc
    simp only [ddCleared, not_exists, not_and, Bool.not_eq_false] at hnc
    have hle := card_pools_le_of_forall_exists H hshare (T := P) (j := k)
      (by simp [hP, hk]) (fun i hi => by
        have := hnc i hi
        simp only [noiselessOutcome, decide_eq_true_eq] at this
        obtain ⟨k', hk', hxk'⟩ := this
        exact ⟨k', by simp [hP, hxk'], hk'⟩)
    have := hdeg k
    omega
  cases hxj : x j
  · simp only [Bool.false_eq_true, ↓reduceIte, ddDecode, hneg j hxj]
  · have hnc : ¬ ddCleared H (noiselessOutcome H x) j := by
      rintro ⟨i, hij, hi⟩
      simp only [noiselessOutcome, decide_eq_false_iff_not, not_exists, not_and] at hi
      exact hi j hij (by simp [hxj])
    have hfl : ddFlagged H (noiselessOutcome H x) j := by
      by_contra hnf
      have hle := card_pools_le_of_forall_exists H hshare (T := P.erase j) (j := j)
        (by simp) (fun i hi => by
          by_contra hno
          push Not at hno
          refine hnf ⟨i, hi, ?_, fun k hk hkj => hneg k ?_⟩
          · simp only [noiselessOutcome, decide_eq_true_eq]
            exact ⟨j, hi, hxj⟩
          · by_contra hxk
            simp only [Bool.not_eq_false] at hxk
            exact absurd hk (by simpa using hno k (by simp [hP, hxk, hkj]))
          )
      have hPj : j ∈ P := by simp [hP, hxj]
      rw [Finset.card_erase_of_mem hPj] at hle
      have := hdeg j
      omega
    simp only [↓reduceIte, ddDecode, hnc, hfl]

end Exact

section PPoL

variable {m : ℕ}

/-- **Samples of a projective-plane pooling matrix.** For a set $D$ of points of
$\mathbb{Z}/(m^2 + m + 1)\mathbb{Z}$, the samples are the shifts $\ell$ whose translate $\ell + D$
does not contain the point $0$: the lines $\ell + D$ that miss $0$.

Source: as defined on the repository page `ppol-matrix.md` in the folder
`projective-plane-pooling-matrices/` of
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing/nested-pool-group-testing/`,
which credits [Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of
pooling matrices for pooled testing of COVID-19*][lin2021constructions] (Section IV-B: the PPoL
algorithm (Algorithm 3), which takes for `S` the first `d₁` lines through `0` in its numbering)
(not read; unverified). -/
def ppolSamples (D : Finset (ZMod (m ^ 2 + m + 1))) : Finset (ZMod (m ^ 2 + m + 1)) :=
  univ.filter fun ℓ => (0 : ZMod (m ^ 2 + m + 1)) ∉ ℓ +ᵥ D

/-- **Pools of a projective-plane pooling matrix.** For a set $D$ of points of
$\mathbb{Z}/(m^2 + m + 1)\mathbb{Z}$ and a set $S$ of shifts, the pools are the points $B \ne 0$
that lie on some translate $s + D$ with $s \in S$.

Source: as defined on the repository page `ppol-matrix.md` in the folder
`projective-plane-pooling-matrices/` of
`graph/roadmap/Biology/epidemiology/epidemic-inference-and-testing/nested-pool-group-testing/`,
which credits [Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of
pooling matrices for pooled testing of COVID-19*][lin2021constructions] (Section IV-B: the PPoL
algorithm (Algorithm 3), which takes for `S` the first `d₁` lines through `0` in its numbering)
(not read; unverified). -/
def ppolPools (D S : Finset (ZMod (m ^ 2 + m + 1))) : Finset (ZMod (m ^ 2 + m + 1)) :=
  S.biUnion fun s => (s +ᵥ D).erase 0

/-- **Projective-plane pooling matrix.** Let `D ⊆ ZMod (m ^ 2 + m + 1)` and let `S` be a set of
shifts. The samples are the shifts `ℓ` with `0 ∉ ℓ +ᵥ D` (the lines `ℓ +ᵥ D` that miss the point
`0`), and the pools are the points `B ≠ 0` lying on some translate `s +ᵥ D` with `s ∈ S`. The
matrix puts sample `ℓ` into pool `B` exactly when `B ∈ ℓ +ᵥ D`. In the construction `D` is a
perfect difference set with `m + 1` elements and `S` is a set of `d₁` shifts `s` with
`0 ∈ s +ᵥ D`, that is, `d₁` of the lines through `0`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-B: the
PPoL algorithm (Algorithm 3), which takes for `S` the first `d₁` lines through `0` in its
numbering. -/
def ppolMatrix (D S : Finset (ZMod (m ^ 2 + m + 1))) :
    Matrix (ppolPools D S) (ppolSamples D) Bool :=
  fun B ℓ => decide ((B : ZMod (m ^ 2 + m + 1)) ∈ (ℓ : ZMod (m ^ 2 + m + 1)) +ᵥ D)

-- Counting the elements of a finite set, read as a type, that satisfy a predicate.
private theorem card_filter_univ_coe {β : Type*} (P : Finset β) (q : β → Prop) [DecidablePred q] :
    (univ.filter fun B : P => q B).card = (P.filter q).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

variable {D : Finset (ZMod (m ^ 2 + m + 1))}

-- Two distinct lines through `0` meet only at `0`.
private theorem disjoint_erase_zero (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {s s' : ZMod (m ^ 2 + m + 1)} (hs : (0 : ZMod (m ^ 2 + m + 1)) ∈ s +ᵥ D)
    (hs' : (0 : ZMod (m ^ 2 + m + 1)) ∈ s' +ᵥ D) (hne : s ≠ s') :
    Disjoint ((s +ᵥ D).erase 0) ((s' +ᵥ D).erase 0) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_erase] at hx hx'
  have h1 := MetaMathlibExt.card_vadd_finset_inter_vadd_finset_eq_one hD hne
  exact hx.1 (Finset.card_le_one.mp h1.le x (Finset.mem_inter.mpr ⟨hx.2, hx'.2⟩) 0
    (Finset.mem_inter.mpr ⟨hs, hs'⟩))

-- There are `m ^ 2` samples.
theorem card_ppolSamples (hcard : D.card = m + 1) :
    (ppolSamples D).card = m ^ 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod (m ^ 2 + m + 1))))
    (fun ℓ => (0 : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D)
  rw [MetaMathlibExt.card_filter_mem_vadd_finset, hcard, Finset.card_univ, ZMod.card] at h
  unfold ppolSamples
  omega

-- There are `d₁ m` pools.
theorem card_ppolPools (hcard : D.card = m + 1)
    (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {S : Finset (ZMod (m ^ 2 + m + 1))} (hS : ∀ s ∈ S, (0 : ZMod (m ^ 2 + m + 1)) ∈ s +ᵥ D) :
    (ppolPools D S).card = S.card * m := by
  unfold ppolPools
  rw [Finset.card_biUnion (fun s hs s' hs' hne => disjoint_erase_zero hD (hS s hs) (hS s' hs') hne)]
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [Finset.card_erase_of_mem (hS s hs), Finset.card_vadd_finset, hcard, Nat.add_sub_cancel])]
  simp

-- Every sample lies in exactly `|S|` pools.
theorem card_pools_of_sample (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {S : Finset (ZMod (m ^ 2 + m + 1))} (hS : ∀ s ∈ S, (0 : ZMod (m ^ 2 + m + 1)) ∈ s +ᵥ D)
    (ℓ : ppolSamples D) :
    (univ.filter fun B => ppolMatrix D S B ℓ = true).card = S.card := by
  have hℓ : (0 : ZMod (m ^ 2 + m + 1)) ∉ (ℓ : ZMod (m ^ 2 + m + 1)) +ᵥ D := by
    have := ℓ.2
    simp only [ppolSamples, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  simp only [ppolMatrix, decide_eq_true_eq]
  rw [card_filter_univ_coe (ppolPools D S) (· ∈ (ℓ : ZMod (m ^ 2 + m + 1)) +ᵥ D)]
  unfold ppolPools
  rw [Finset.filter_biUnion, Finset.card_biUnion (fun s hs s' hs' hne =>
    (disjoint_erase_zero hD (hS s hs) (hS s' hs') hne).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
  rw [Finset.sum_congr rfl (g := fun _ => 1) (fun s hs => by
    have hsℓ : s ≠ (ℓ : ZMod (m ^ 2 + m + 1)) := fun h => hℓ (h ▸ hS s hs)
    have hset : ((s +ᵥ D).erase 0).filter (· ∈ (ℓ : ZMod (m ^ 2 + m + 1)) +ᵥ D) =
        (s +ᵥ D) ∩ ((ℓ : ZMod (m ^ 2 + m + 1)) +ᵥ D) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
      constructor
      · rintro ⟨⟨_, hx⟩, hxℓ⟩
        exact ⟨hx, hxℓ⟩
      · rintro ⟨hx, hxℓ⟩
        exact ⟨⟨fun h => hℓ (h ▸ hxℓ), hx⟩, hxℓ⟩
    rw [hset]
    exact MetaMathlibExt.card_vadd_finset_inter_vadd_finset_eq_one hD hsℓ)]
  simp

-- Every pool contains exactly `m` samples.
theorem card_samples_of_pool (hcard : D.card = m + 1)
    (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {S : Finset (ZMod (m ^ 2 + m + 1))} (B : ppolPools D S) :
    (univ.filter fun ℓ => ppolMatrix D S B ℓ = true).card = m := by
  have hB : (B : ZMod (m ^ 2 + m + 1)) ≠ 0 := by
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp B.2
    exact (Finset.mem_erase.mp hs).1
  simp only [ppolMatrix, decide_eq_true_eq]
  rw [card_filter_univ_coe (ppolSamples D) (fun ℓ => (B : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D)]
  have h := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => (B : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D)
    (fun ℓ => (0 : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D)
  rw [MetaMathlibExt.card_filter_mem_vadd_finset, hcard] at h
  have h1 : ((univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) =>
      (B : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D).filter
        fun ℓ => (0 : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D).card = 1 := by
    obtain ⟨ℓ₀, hℓ₀, huniq⟩ := MetaMathlibExt.existsUnique_mem_vadd_finset_and_mem hD hB
    rw [Finset.card_eq_one]
    refine ⟨ℓ₀, ?_⟩
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => huniq ℓ h, fun h => h ▸ hℓ₀⟩
  rw [h1] at h
  have h2 : (ppolSamples D).filter (fun ℓ => (B : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D) =
      (univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => (B : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D).filter
        fun ℓ => (0 : ZMod (m ^ 2 + m + 1)) ∉ ℓ +ᵥ D := by
    ext ℓ
    simp only [ppolSamples, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [h2]
  omega

-- Two distinct samples share at most one pool.
theorem card_common_pools_le_one (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {S : Finset (ZMod (m ^ 2 + m + 1))} (ℓ ℓ' : ppolSamples D) (hne : ℓ ≠ ℓ') :
    (univ.filter fun B => ppolMatrix D S B ℓ = true ∧ ppolMatrix D S B ℓ' = true).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨B, hB⟩ hBm ⟨B', hB'⟩ hB'm
  simp only [ppolMatrix, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
    true_and] at hBm hB'm
  have h1 := MetaMathlibExt.card_vadd_finset_inter_vadd_finset_eq_one hD
    (fun h => hne (Subtype.ext h))
  exact Subtype.ext (Finset.card_le_one.mp h1.le B (Finset.mem_inter.mpr hBm) B'
    (Finset.mem_inter.mpr hB'm))

-- Two distinct pools share at most one sample.
theorem card_common_samples_le_one (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {S : Finset (ZMod (m ^ 2 + m + 1))} (B B' : ppolPools D S) (hne : B ≠ B') :
    (univ.filter fun ℓ => ppolMatrix D S B ℓ = true ∧ ppolMatrix D S B' ℓ = true).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨ℓ, hℓ⟩ hℓm ⟨ℓ', hℓ'⟩ hℓ'm
  simp only [ppolMatrix, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ,
    true_and] at hℓm hℓ'm
  obtain ⟨ℓ₀, -, huniq⟩ := MetaMathlibExt.existsUnique_mem_vadd_finset_and_mem hD
    (fun h => hne (Subtype.ext h))
  exact Subtype.ext ((huniq ℓ hℓm).trans (huniq ℓ' hℓ'm).symm)

/-- **Exact DD decoding with projective-plane pooling matrices.** Let `m` be a natural number and
`D` an `(m + 1)`-element perfect difference set in `ZMod (m ^ 2 + m + 1)`: every nonzero residue
is `a - b` for exactly one ordered pair `(a, b)` of elements of `D`. Let `S` be a set of `d₁ ≥ 1`
shifts `s` with `0 ∈ s +ᵥ D`, that is, `d₁` of the lines through `0`, and let
`H = ppolMatrix D S` be the projective-plane pooling matrix, whose samples are the shifts `ℓ` with
`0 ∉ ℓ +ᵥ D`, whose pools are the points `B ≠ 0` on the lines of `S`, and which puts sample `ℓ`
into pool `B` when `B ∈ ℓ +ᵥ D`. Then:

1. (DD makes no false positive) for every pooling matrix `H' : Matrix (Fin N) (Fin M) Bool` and
   all sample states `x`, with the noiseless outcomes `noiselessOutcome H' x` the DD decoder
   declares negative only negative samples and declares positive only positive samples;
2. (projective plane) the translates `ℓ +ᵥ D` are pairwise distinct, so there are
   `m ^ 2 + m + 1` of them; each has `m + 1` points; each point lies on exactly `m + 1` of them;
   two distinct translates meet in exactly one point; and two distinct points lie on exactly one
   common translate; for `2 ≤ m` they are the lines of the `Configuration.ProjectivePlane`
   `MetaMathlibExt.translateProjectivePlane`, whose order is `m`;
3. (the construction) exactly `m + 1` translates contain `0`, there are `m ^ 2` samples and
   `d₁ m` pools, so `H` is a `d₁ m × m ^ 2` matrix;
4. (degrees and intersections) every sample is in exactly `d₁` pools and every pool contains
   exactly `m` samples; two distinct samples share at most one pool and two distinct pools share
   at most one sample; and the pool–sample graph of `H` has girth at least `6`
   (`6 ≤ (poolSampleGraph H).egirth`, where `egirth` is `⊤` for a graph with no cycle), which
   for every pooling matrix `H' : Matrix (Fin N) (Fin M) Bool` is equivalent to two distinct
   samples sharing at most one pool and also to two distinct pools sharing at most one sample;
5. (exact decoding) for all sample states `x` with at most `d₁ - 1` positive samples, the DD
   decoder applied to the noiseless outcomes of the `d₁ m` pools declares every positive sample
   positive and every negative sample negative, and leaves no sample undecoded, so the second
   stage of the two-stage protocol DD2, which retests the undecoded samples individually,
   retests none.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021): Section II-B, the
proposition citing M. Aldridge, O. Johnson and J. Scarlett, *Group testing: an information theory
perspective*, Lemma 2.2 (item 1); Section IV-A (item 2); Section IV-B, the PPoL algorithm and its
lemma on the lines through `0` (item 3), the propositions on degrees and intersections and the
girth corollary, whose proof rules out four-cycles (item 4), and the detection theorem (item 5).
Section IV states items 2 to 5, except the equivalence for every pooling matrix in item 4, for a
prime power `m` and for the first `d₁` lines through `0` in its numbering. -/
theorem exact_dd_decoding_ppolMatrix (hcard : D.card = m + 1)
    (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x)
    {S : Finset (ZMod (m ^ 2 + m + 1))} (hS : ∀ s ∈ S, (0 : ZMod (m ^ 2 + m + 1)) ∈ s +ᵥ D)
    {d₁ : ℕ} (hd₁ : S.card = d₁) (hd₁_pos : 1 ≤ d₁) :
    -- 1. DD makes no false positive, for every pooling matrix
    (∀ (N M : ℕ) (H' : Matrix (Fin N) (Fin M) Bool) (x : Fin M → Bool) (j : Fin M),
      (ddDecode H' (noiselessOutcome H' x) j = .negative → x j = false) ∧
        (ddDecode H' (noiselessOutcome H' x) j = .positive → x j = true)) ∧
    -- 2. the translates of `D` form a projective plane of order `m`
    (Function.Injective (fun ℓ : ZMod (m ^ 2 + m + 1) => ℓ +ᵥ D) ∧
      (univ.image fun ℓ : ZMod (m ^ 2 + m + 1) => ℓ +ᵥ D).card = m ^ 2 + m + 1 ∧
      (∀ ℓ : ZMod (m ^ 2 + m + 1), (ℓ +ᵥ D).card = m + 1) ∧
      (∀ x : ZMod (m ^ 2 + m + 1),
        (univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => x ∈ ℓ +ᵥ D).card = m + 1) ∧
      (∀ ℓ ℓ' : ZMod (m ^ 2 + m + 1), ℓ ≠ ℓ' → ((ℓ +ᵥ D) ∩ (ℓ' +ᵥ D)).card = 1) ∧
      (∀ x y : ZMod (m ^ 2 + m + 1), x ≠ y →
        ∃! ℓ : ZMod (m ^ 2 + m + 1), x ∈ ℓ +ᵥ D ∧ y ∈ ℓ +ᵥ D)) ∧
    (∀ hm : 2 ≤ m, letI := MetaMathlibExt.translateProjectivePlane hm hcard hD
      Configuration.ProjectivePlane.order (ZMod (m ^ 2 + m + 1)) (MetaMathlibExt.TranslateLine D) =
        m) ∧
    -- 3. the construction: `m + 1` deleted lines, `m ^ 2` samples and `d₁ m` pools
    ((univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => (0 : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D).card =
        m + 1 ∧
      (ppolSamples D).card = m ^ 2 ∧ (ppolPools D S).card = d₁ * m) ∧
    -- 4. degrees, intersections and girth
    ((∀ ℓ : ppolSamples D, (univ.filter fun B => ppolMatrix D S B ℓ = true).card = d₁) ∧
      (∀ B : ppolPools D S, (univ.filter fun ℓ => ppolMatrix D S B ℓ = true).card = m) ∧
      (∀ ℓ ℓ' : ppolSamples D, ℓ ≠ ℓ' →
        (univ.filter fun B => ppolMatrix D S B ℓ = true ∧ ppolMatrix D S B ℓ' = true).card ≤ 1) ∧
      (∀ B B' : ppolPools D S, B ≠ B' →
        (univ.filter fun ℓ => ppolMatrix D S B ℓ = true ∧ ppolMatrix D S B' ℓ = true).card ≤ 1) ∧
      6 ≤ (poolSampleGraph (ppolMatrix D S)).egirth ∧
      ∀ (N M : ℕ) (H' : Matrix (Fin N) (Fin M) Bool),
        (6 ≤ (poolSampleGraph H').egirth ↔ ∀ j j' : Fin M, j ≠ j' →
          (univ.filter fun i => H' i j = true ∧ H' i j' = true).card ≤ 1) ∧
        (6 ≤ (poolSampleGraph H').egirth ↔ ∀ i i' : Fin N, i ≠ i' →
          (univ.filter fun j => H' i j = true ∧ H' i' j = true).card ≤ 1)) ∧
    -- 5. exact decoding with at most `d₁ - 1` positive samples
    (∀ x : ppolSamples D → Bool, (univ.filter fun ℓ => x ℓ = true).card ≤ d₁ - 1 →
      (∀ ℓ : ppolSamples D, ddDecode (ppolMatrix D S) (noiselessOutcome (ppolMatrix D S) x) ℓ =
        if x ℓ = true then .positive else .negative) ∧
      (univ.filter fun ℓ => ddDecode (ppolMatrix D S) (noiselessOutcome (ppolMatrix D S) x) ℓ =
        .undecoded) = ∅) := by
  subst hd₁
  have hcols : ∀ ℓ ℓ' : ppolSamples D, ℓ ≠ ℓ' →
      (univ.filter fun B => ppolMatrix D S B ℓ = true ∧ ppolMatrix D S B ℓ' = true).card ≤ 1 :=
    fun ℓ ℓ' hne => card_common_pools_le_one hD ℓ ℓ' hne
  refine ⟨fun N M H' x j => ddDecode_noiselessOutcome_sound H' x j,
    MetaMathlibExt.perfectDifferenceSet_translates_projectivePlane hcard hD,
    fun hm => MetaMathlibExt.order_translateProjectivePlane hm hcard hD,
    ⟨by rw [MetaMathlibExt.card_filter_mem_vadd_finset, hcard], card_ppolSamples hcard,
      card_ppolPools hcard hD hS⟩,
    ⟨card_pools_of_sample hD hS, card_samples_of_pool hcard hD, hcols,
      fun B B' hne => card_common_samples_le_one hD B B' hne,
      (six_le_egirth_poolSampleGraph_iff_cols _).mpr hcols,
      fun N M H' => ⟨six_le_egirth_poolSampleGraph_iff_cols H',
        six_le_egirth_poolSampleGraph_iff_rows H'⟩⟩, ?_⟩
  intro x hx
  have hexact := fun ℓ => ddDecode_noiselessOutcome_exact (ppolMatrix D S) hd₁_pos
    (fun ℓ => (card_pools_of_sample hD hS ℓ).ge) hcols x hx ℓ
  refine ⟨hexact, Finset.filter_eq_empty_iff.mpr fun ℓ _ => ?_⟩
  rw [hexact ℓ]
  split_ifs <;> simp

end PPoL

end Domains.Biology.Epidemiology.ProjectivePlanePooling
