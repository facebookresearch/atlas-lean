/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Multi-state perfect phylogeny mixtures and the multi-state sum condition

El-Kebir, Satas, Oesper and Raphael (arXiv:1604.02605, Sections 2–3) model `m` bulk tumour
samples as mixtures of the clones of a multi-state perfect phylogeny. There are `n = |C|`
characters, each with the states `Fin k = {0, …, k - 1}`; `F p c i ≥ 0` is the fraction of
cells of sample `p` in which character `c` has state `i`, and `∑_i F p c i = 1`
(`IsFrequencyTensor`).

**Trees.** An `n,k`-complete perfect phylogeny tree (`CompleteTree`) has a root `v(*,0)` with
all characters in state `0` and one vertex `v(c,i)` for each character–state pair with `i ≠ 0`,
entered by the unique edge labelled `(c, i)`; it is given by its parent map. The state vector
of `v(c,i)` is that of its parent with character `c` changed to `i` (`state`), so the
vertices with state `i` for `c` form the set `T_(c,i)` (`stateClass`).

**Mixtures.** A usage matrix `U` (`IsUsageMatrix`: nonnegative, rows summing to `1`) mixes `T`
into `F` when `f_{p,(c,i)} = ∑_{v ∈ T_(c,i)} u_{p,v}` for all `p`, `c`, `i` (`GeneratedBy`),
that is `F = U B` for the binary matrix `B` of `T` (`generatedBy_iff_mul`); `T` generates `F`
when some usage matrix does (`Generates`, Problem 1).

**Descendant sets.** `D_(c,i) = {j | (c, i) ≺_T (c, j)}` (`descSet`) collects the states of
character `c` below `v(c,i)`; the subtree rooted at `v(c,i)` is the union of the `T_(c,l)`,
`l ∈ D_(c,i)` (`state_mem_descSet_iff`). The cumulative frequency is
`f⁺_p(D_(c,i)) = ∑_{l ∈ D_(c,i)} f_{p,(c,l)}`, and `1` at the root (`cumFreq`).

## Main results

* `generatedBy_usage`, `eq_usage_of_generatedBy` (Lemma 1): the usage formula
  `u_{p,v} = f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w)` (`usage`) mixes `T` into `F`, and it is the
  only matrix that does when there is at least one character
  (`eq_usage_of_generatedBy_of_sum`: the only one with unit row sums, for any `C`).
* `generates_iff_mssc` (Theorem 1): `T` generates `F` iff the multi-state sum condition
  `f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w) ≥ 0` holds at every vertex and sample (`MSSC`).
* `descSet_eq_singleton_of_two`, `cumFreq_some_of_two`, `mssc_iff_of_two`: for two states every
  descendant set is `{1}`, cumulative frequencies are the frequencies of state `1`, and the
  multi-state sum condition is the classical sum condition.
* `IsValidPair` (Definitions 1 and 2): valid descendant set pairs, the labelled edges of the
  multi-state ancestry graph `G_F`; `IsValidPair.mono` (Lemma 2);
  `isValidPair_erase_zero_singleton` (Corollary 1).
* `generates_iff_threaded` (Theorem 2): `T` generates `F` iff `T`, its edges labelled by the
  descendant sets `T` determines, is a threaded spanning tree of `G_F`
  (`IsThreadedSpanningTree`, Definition 3) satisfying the multi-state sum condition.
* `generates_and_consistentWith_iff` (Proposition 2): for state trees `S` (`StateTrees`), `T`
  generates `F` and is consistent with `S` iff `T` is a threaded spanning tree of the cladistic
  ancestry graph `G_(F,S)` (`IsCladisticThreaded`) satisfying the multi-state sum condition for
  the descendant sets of `S` (`MSSCWith`).

For `k = 2` and `m = 2`, `Domains.Biology.CancerGenomics.PerfectPhylogenyPartition`
proves the reduction from SUBSET SUM to the decision problem of
`Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution`. Membership in NP is
stated in `WantedExt/Complexity/NPComplete/PerfectPhylogenyMixtureDeconvolutionWanted.lean`.

## Conventions

* Characters form any finite type `C` with decidable equality; states are `Fin k`, `k ≥ 1`.
  For `k = 1` or `C` empty the tree is the root alone.
* The vertex `v(c,0)` is the root for every `c` (`vtx`), and its descendant set is all of
  `Fin k`; edges out of the root are read as leaving `v(c,0)` for the character `c` of their
  head (`srcPair`).
* The ancestor relation `≺_T` is reflexive.

## References

* M. El-Kebir, G. Satas, L. Oesper and B. J. Raphael, *Multi-state perfect phylogeny mixture
  deconvolution and applications to cancer sequencing*, arXiv:1604.02605 (2016), Sections 2–3
  and Supplementary Sections A.1–A.5.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny

open Finset

/-! ### Iterated parent maps -/

section IterAnc

variable {α : Type*} (up : α → α)

/- `IterAnc up a b` holds when `a = up^[n] b` for some `n ≥ 0`: `a` is reached from `b` by
finitely many applications of `up`, `n = 0` included, so the relation is reflexive. For a parent
map it is the reflexive ancestor relation.

Source: the reflexive ancestor relations `≺_T` (Section 2) and `≺_{S_c}` (Section 3.3) of
arXiv:1604.02605. -/
private def IterAnc (a b : α) : Prop :=
  ∃ n, up^[n] b = a

variable {up}

private theorem IterAnc.refl (a : α) : IterAnc up a a := ⟨0, rfl⟩

private theorem IterAnc.trans {a b c : α} (hab : IterAnc up a b) (hbc : IterAnc up b c) :
    IterAnc up a c := by
  obtain ⟨m, rfl⟩ := hab
  obtain ⟨n, rfl⟩ := hbc
  exact ⟨m + n, by rw [Function.iterate_add_apply]⟩

private theorem IterAnc.up_self (b : α) : IterAnc up (up b) b := ⟨1, rfl⟩

private theorem IterAnc.of_up {a b : α} (h : IterAnc up a (up b)) : IterAnc up a b :=
  h.trans (IterAnc.up_self b)

variable {r : α}

private theorem iterate_root (hr : up r = r) (n : ℕ) : up^[n] r = r :=
  Function.iterate_fixed hr n

/- A point that returns to itself after `p ≥ 1` steps, in a map all of whose orbits reach the
fixed point `r`, is `r`. -/
private theorem eq_root_of_periodic (hr : up r = r) (hreach : ∀ a, ∃ n, up^[n] a = r) {a : α}
    {p : ℕ} (hp : 0 < p) (ha : up^[p] a = a) : a = r := by
  obtain ⟨n, hn⟩ := hreach a
  have hmul : ∀ t, up^[p * t] a = a := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, ha, ih]
  have hle : n ≤ p * n := Nat.le_mul_of_pos_left n hp
  calc a = up^[p * n] a := (hmul n).symm
    _ = up^[p * n - n] (up^[n] a) := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    _ = r := by rw [hn, iterate_root hr]

private theorem IterAnc.antisymm (hr : up r = r) (hreach : ∀ a, ∃ n, up^[n] a = r) {a b : α}
    (hab : IterAnc up a b) (hba : IterAnc up b a) : a = b := by
  obtain ⟨m, hm⟩ := hab
  obtain ⟨n, hn⟩ := hba
  rcases Nat.eq_zero_or_pos (m + n) with h | h
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    exact hm.symm
  · have hb : up^[m + n] b = b := by
      rw [Nat.add_comm, Function.iterate_add_apply, hm, hn]
    have hbr := eq_root_of_periodic hr hreach h hb
    rw [← hm, hbr, iterate_root hr]

private theorem iterAnc_root (hreach : ∀ a, ∃ n, up^[n] a = r) (b : α) : IterAnc up r b :=
  hreach b

private theorem iterAnc_root_iff (hr : up r = r) {a : α} : IterAnc up a r ↔ a = r := by
  constructor
  · rintro ⟨n, hn⟩
    rw [← hn, iterate_root hr]
  · rintro rfl
    exact IterAnc.refl _

/- Away from the root, the ancestors of `b` are `b` itself and the ancestors of `up b`. -/
private theorem iterAnc_iff_eq_or {a b : α} : IterAnc up a b ↔ a = b ∨ IterAnc up a (up b) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn.symm
    | succ n => exact Or.inr ⟨n, by rwa [← Function.iterate_succ_apply]⟩
  · rintro (rfl | h)
    · exact IterAnc.refl a
    · exact h.of_up

/- The ancestors of a point form a chain. -/
private theorem IterAnc.total_of_common {a b w : α} (ha : IterAnc up a w) (hb : IterAnc up b w) :
    IterAnc up a b ∨ IterAnc up b a := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  rcases le_total m n with h | h
  · right
    exact ⟨n - m, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · left
    exact ⟨m - n, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

/- In a finite type, every orbit reaches the fixed point `r` within `|α|` steps. -/
private theorem iterate_card_eq_root [Fintype α] (hr : up r = r) (hreach : ∀ a, ∃ n, up^[n] a = r)
    (a : α) : up^[Fintype.card α] a = r := by
  by_contra hne
  set N := Fintype.card α with hN
  have key : ∀ i j : Fin (N + 1), i.1 < j.1 → up^[i.1] a ≠ up^[j.1] a := by
    intro i j hlt h
    have hp : up^[j.1 - i.1] (up^[i.1] a) = up^[i.1] a := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, h]
    apply hne
    rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), Function.iterate_add_apply,
      eq_root_of_periodic hr hreach (Nat.sub_pos_of_lt hlt) hp, iterate_root hr]
  have hf : Function.Injective fun i : Fin (N + 1) => up^[i.1] a := by
    intro i j h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact key i j hlt h
    · exact key j i hlt h.symm
  have := Fintype.card_le_of_injective _ hf
  rw [Fintype.card_fin, ← hN] at this
  omega

/- In a finite type, `IterAnc` is decided by a search over `|α| + 1` steps. -/
private theorem iterAnc_iff_bounded [Fintype α] (hr : up r = r) (hreach : ∀ a, ∃ n, up^[n] a = r)
    {a b : α} : IterAnc up a b ↔ ∃ n < Fintype.card α + 1, up^[n] b = a := by
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : n < Fintype.card α + 1
    · exact ⟨n, hn, rfl⟩
    · refine ⟨Fintype.card α, Nat.lt_succ_self _, ?_⟩
      rw [iterate_card_eq_root hr hreach, ← Nat.sub_add_cancel (le_of_not_gt (by omega) :
        Fintype.card α ≤ n), Function.iterate_add_apply, iterate_card_eq_root hr hreach,
        iterate_root hr]
  · rintro ⟨n, -, h⟩
    exact ⟨n, h⟩

end IterAnc

/-! ### Complete perfect phylogeny trees -/

/-- A **character–state pair** `(c, i)` with a nonzero state `i ∈ {1, …, k - 1}`, for characters
in `C` and states in `Fin k = {0, …, k - 1}` (`k ≥ 1`). These label the non-root vertices (and
the edges) of a complete perfect phylogeny tree.

Source: arXiv:1604.02605, Supplementary Definition 6 (the labels `[n] × [k - 1]`). -/
abbrev Label (C : Type*) (k : ℕ) [NeZero k] := {x : C × Fin k // x.2 ≠ 0}

/-- The vertices of a complete perfect phylogeny tree: the root `none` (the paper's `v(*,0)`)
and one vertex `some (c, i)` (the paper's `v(c,i)`) for each character–state pair with `i ≠ 0`,
`|C| (k - 1) + 1` vertices in all.

Source: arXiv:1604.02605, Section 2 and Supplementary Section A.1. -/
abbrev Vertex (C : Type*) (k : ℕ) [NeZero k] := Option (Label C k)

/-- The vertex `v(c,i)` of a character–state pair `(c, i)` with `i ∈ Fin k` arbitrary: the root
when `i = 0` (all of `v(1,0), …, v(n,0)` are the root) and `some (c, i)` otherwise.

Source: arXiv:1604.02605, Section 2 and Supplementary Section A.1. -/
def vtx {C : Type*} {k : ℕ} [NeZero k] (p : C × Fin k) : Vertex C k :=
  if h : p.2 = 0 then none else some ⟨p, h⟩

section vtx

variable {C : Type*} {k : ℕ} [NeZero k]

theorem vtx_of_ne {c : C} {j : Fin k} (hj : j ≠ 0) : vtx (c, j) = some ⟨(c, j), hj⟩ := by
  simp [vtx, hj]

theorem vtx_label (y : Label C k) : vtx y.1 = some y := by
  simp [vtx, y.2]

@[simp] theorem vtx_zero (c : C) : vtx (c, (0 : Fin k)) = none := by
  simp [vtx]

end vtx

/-- An **`n,k`-complete perfect phylogeny tree** on the characters `C` (`n = |C|`) with states
`Fin k = {0, …, k - 1}`: a rooted tree whose vertex set `Vertex C k` consists of the root and
one vertex `v(c,i)` for each character–state pair `(c, i)` with `i ≠ 0`, where `v(c,i)` is the
head of the unique edge labelled `(c, i)`. It is given by the parent map of the non-root
vertices; `reachesRoot` says that following parents from any vertex reaches the root, so the
parent map has no cycle and the graph is a tree rooted at the root. Every label `(c, i)`,
`i ≠ 0`, appears on exactly one edge, the one entering `v(c,i)`.

Degenerate cases: for `k = 1` or `C` empty the tree is the root alone.

Source: M. El-Kebir, G. Satas, L. Oesper and B. J. Raphael, *Multi-state perfect phylogeny
mixture deconvolution and applications to cancer sequencing*, arXiv:1604.02605 (2016),
Section 2 and Supplementary Definition 6 (the set `T_{n,k}`). -/
structure CompleteTree (C : Type*) (k : ℕ) [NeZero k] where
  /-- The parent `v_{π(c,i)}` of the vertex `v(c,i)` (arXiv:1604.02605, Supplementary
  Definition 9). -/
  parent : Label C k → Vertex C k
  /-- Following parents from any non-root vertex reaches the root, so the tree is rooted at
  `v(*,0)` (arXiv:1604.02605, Supplementary Definition 6). -/
  reachesRoot : ∀ x, ∃ n, (fun v : Vertex C k => v.bind parent)^[n] (some x) = none

/-- A **frequency tensor** (Supplementary Definition 4): `F p c i` is the fraction of cells of
sample `p` in which character `c` has state `i ∈ Fin k = {0, …, k - 1}`; every entry is
nonnegative and, for each sample and character, the entries over the `k` states sum to `1`.

Source: arXiv:1604.02605, Section 2 and Supplementary Definition 4. -/
def IsFrequencyTensor {S C : Type*} {k : ℕ} (F : S → C → Fin k → ℝ) : Prop :=
  (∀ p c i, 0 ≤ F p c i) ∧ ∀ p c, ∑ i, F p c i = 1

/-- A **usage matrix** (Supplementary Definition 7): `U p v` is the proportion of sample `p`
made of the clone at vertex `v` of a complete perfect phylogeny tree; the entries are
nonnegative and each row (sample) sums to `1` over all `|C| (k - 1) + 1` vertices.

Source: arXiv:1604.02605, Section 2 and Supplementary Definition 7. -/
def IsUsageMatrix {S C : Type*} {k : ℕ} [NeZero k] [Fintype C] (U : S → Vertex C k → ℝ) :
    Prop :=
  (∀ p v, 0 ≤ U p v) ∧ ∀ p, ∑ v, U p v = 1

/-- The **cumulative frequency** `f⁺_p(D) = ∑_{l ∈ D} f_{p,(c,l)}` of a set `D` of states of
character `c` in sample `p`.

Source: arXiv:1604.02605, Section 3.2. -/
def cumSet {S C : Type*} {k : ℕ} (F : S → C → Fin k → ℝ) (p : S) (c : C)
    (D : Finset (Fin k)) : ℝ :=
  ∑ l ∈ D, F p c l

/-- A **valid descendant set pair** (Definition 1) for the character–state pairs `a = (c, i)`
and `b = (d, j)` (states in `Fin k`, `0` allowed): `a ≠ b`, the multi-state ancestry condition
(MSAC) `f⁺_p(D) - f⁺_p(D') ≥ 0` holds in every sample `p`, with `D` read as states of `c` and
`D'` as states of `d`, and `D' ⊊ D` when `c = d`. The **multi-state ancestry graph** `G_F`
(Definition 2) is the edge-labelled directed multigraph on the vertices `v(c,i)` (all `v(c,0)`
being the root) with one edge `v_a → v_b` labelled `(D, D')` for each valid pair; so
`IsValidPair F a b D D'` says that `(v_a, v_b)` with label `(D, D')` is an edge of `G_F`.

Source: arXiv:1604.02605, Section 3.2, Definitions 1 and 2. -/
def IsValidPair {S C : Type*} {k : ℕ} (F : S → C → Fin k → ℝ) (a b : C × Fin k)
    (D D' : Finset (Fin k)) : Prop :=
  a ≠ b ∧ (∀ p, cumSet F p b.1 D' ≤ cumSet F p a.1 D) ∧ (a.1 = b.1 → D' ⊂ D)

/-- **Lemma 2.** For a tensor with nonnegative entries, enlarging the first set and shrinking
the second set of a valid descendant set pair gives a valid descendant set pair.

Source: arXiv:1604.02605, Section 3.2, Lemma 2. -/
theorem IsValidPair.mono {S C : Type*} {k : ℕ} {F : S → C → Fin k → ℝ}
    (hF : ∀ p c i, 0 ≤ F p c i) {a b : C × Fin k} {D₁ D₁' D₂ D₂' : Finset (Fin k)}
    (h : IsValidPair F a b D₁ D₁') (hD : D₁ ⊆ D₂) (hD' : D₂' ⊆ D₁') :
    IsValidPair F a b D₂ D₂' :=
  ⟨h.1, fun p => (sum_le_sum_of_subset_of_nonneg hD' fun i _ _ => hF p _ i).trans
      ((h.2.1 p).trans (sum_le_sum_of_subset_of_nonneg hD fun i _ _ => hF p _ i)),
    fun hc => _root_.ssubset_of_ssubset_of_subset
      (_root_.ssubset_of_subset_of_ssubset hD' (h.2.2 hc)) hD⟩

/-- **State trees** of cladistic characters: for each character `c`, a rooted tree `S_c` on the
states `Fin k = {0, …, k - 1}` with root `0`, given by the parent `parent c j` of each nonzero
state `j`; following parents from any state reaches `0`.

Source: arXiv:1604.02605, Section 3.3 and Supplementary Section A.5. -/
structure StateTrees (C : Type*) (k : ℕ) [NeZero k] where
  /-- The parent of the nonzero state `j` in the state tree `S_c` (arXiv:1604.02605,
  Section 3.3). -/
  parent : C → {j : Fin k // j ≠ 0} → Fin k
  /-- Following parents from any state of `S_c` reaches the root state `0` (arXiv:1604.02605,
  Section 3.3). -/
  reachesZero : ∀ (c : C) (i : Fin k),
    ∃ n, (fun j : Fin k => if h : j = 0 then 0 else parent c ⟨j, h⟩)^[n] i = 0

namespace StateTrees

variable {C : Type*} {k : ℕ} [NeZero k] (St : StateTrees C k)

/-- The parent map of the state tree `S_c` extended to all states: `up c j` is the parent of
`j ≠ 0` in `S_c`, and `up c 0 = 0`.

Source: arXiv:1604.02605, Section 3.3. -/
def up (c : C) (j : Fin k) : Fin k :=
  if h : j = 0 then 0 else St.parent c ⟨j, h⟩

theorem up_zero (c : C) : St.up c 0 = 0 := by
  simp [up]

/-- The ancestor relation `i ≺_{S_c} j` of the state tree `S_c`: `i ≺_{S_c} j` iff
`i = up_c^n(j)` for some `n ≥ 0`, where `up_c = up c` is the parent map of `S_c` with
`up_c(0) = 0` and `up_c^n` is its `n`-fold iterate, `up_c^0(j) = j`. That is, `i` lies on the
path from the root state `0` to `j` in `S_c`, `i = j` included.

Source: arXiv:1604.02605, Section 3.3. -/
def Anc (c : C) (i j : Fin k) : Prop :=
  ∃ n, (St.up c)^[n] j = i

theorem Anc.trans {St : StateTrees C k} {c : C} {i j l : Fin k} (h₁ : St.Anc c i j)
    (h₂ : St.Anc c j l) : St.Anc c i l :=
  IterAnc.trans h₁ h₂

theorem Anc.antisymm {St : StateTrees C k} {c : C} {i j : Fin k} (h₁ : St.Anc c i j)
    (h₂ : St.Anc c j i) : i = j :=
  IterAnc.antisymm (St.up_zero c) (St.reachesZero c) h₁ h₂

theorem anc_iff_bounded (c : C) {i j : Fin k} :
    St.Anc c i j ↔ ∃ n < Fintype.card (Fin k) + 1, (St.up c)^[n] j = i :=
  iterAnc_iff_bounded (St.up_zero c) (St.reachesZero c)

instance decidableAnc (c : C) : DecidableRel (St.Anc c) := fun _ _ =>
  decidable_of_iff _ (St.anc_iff_bounded c).symm

/-- The descendant set `D_(c,i) = {j ∈ Fin k | i ≺_{S_c} j}` that the state tree `S_c`
determines for the state `i ∈ Fin k`, with `≺_{S_c}` the ancestor relation `Anc c`.

Source: arXiv:1604.02605, Section 3.3. -/
def descSet (c : C) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => St.Anc c i j

theorem mem_descSet {c : C} {i j : Fin k} : j ∈ St.descSet c i ↔ St.Anc c i j := by
  simp [descSet]

theorem descSet_zero (c : C) : St.descSet c 0 = univ := by
  ext j
  simp only [mem_descSet, mem_univ, iff_true]
  exact iterAnc_root (St.reachesZero c) j

theorem descSet_subset_iff (c : C) (i j : Fin k) :
    St.descSet c j ⊆ St.descSet c i ↔ St.Anc c i j := by
  constructor
  · intro h
    exact (St.mem_descSet).1 (h ((St.mem_descSet).2 (IterAnc.refl j)))
  · intro h l hl
    exact (St.mem_descSet).2 (h.trans ((St.mem_descSet).1 hl))

/-- `IsParent c i j`: the state `j` is nonzero and `i` is its parent in the state tree `S_c`.

Source: arXiv:1604.02605, Section 3.3 and Supplementary Section A.5. -/
def IsParent (c : C) (i j : Fin k) : Prop :=
  j ≠ 0 ∧ St.up c j = i

end StateTrees

/-- An edge `v_a → v_b` of the **cladistic ancestry graph** `G_(F,S)`, labelled by the
descendant sets `(D_a, D_b)` that the state trees determine: either the characters differ and
the multi-state ancestry condition `f⁺_p(D_b) ≤ f⁺_p(D_a)` holds in every sample, or they are
the same character `c` and the state of `a` is the parent of the state of `b` in `S_c`.

Source: arXiv:1604.02605, Section 3.3 and Supplementary Section A.5. -/
def IsCladisticEdge {S C : Type*} {k : ℕ} [NeZero k] (F : S → C → Fin k → ℝ)
    (St : StateTrees C k) (a b : C × Fin k) : Prop :=
  (a.1 ≠ b.1 ∧
      ∀ p, cumSet F p b.1 (St.descSet b.1 b.2) ≤ cumSet F p a.1 (St.descSet a.1 a.2)) ∨
    (a.1 = b.1 ∧ St.IsParent a.1 a.2 b.2)

namespace CompleteTree

variable {C : Type*} {k : ℕ} [NeZero k] (T : CompleteTree C k)

/-- The parent map of `T` extended to all vertices: `up (some x)` is the parent of `v(x)` and
`up none = none` fixes the root.

Source: arXiv:1604.02605, Supplementary Definition 9 (the parent `π(c,i)`). -/
def up (v : Vertex C k) : Vertex C k :=
  v.bind T.parent

@[simp] theorem up_none : T.up none = none := rfl

@[simp] theorem up_some (x : Label C k) : T.up (some x) = T.parent x := rfl

theorem reach (v : Vertex C k) : ∃ n, T.up^[n] v = none := by
  cases v with
  | none => exact ⟨0, rfl⟩
  | some x => exact T.reachesRoot x

/-- The ancestor relation `u ≺_T v`: `u ≺_T v` iff `u = up^n(v)` for some `n ≥ 0`, where `up`
is the parent map of `T` with `up(v(*,0)) = v(*,0)` and `up^n` is its `n`-fold iterate,
`up^0(v) = v`. That is, `u` lies on the path from the root to `v`, `u = v` included.

Source: arXiv:1604.02605, Section 2. -/
def Anc (u v : Vertex C k) : Prop :=
  ∃ n, T.up^[n] v = u

theorem anc_refl (v : Vertex C k) : T.Anc v v := IterAnc.refl v

theorem Anc.trans {T : CompleteTree C k} {u v w : Vertex C k} (huv : T.Anc u v)
    (hvw : T.Anc v w) : T.Anc u w :=
  IterAnc.trans huv hvw

theorem root_anc (v : Vertex C k) : T.Anc none v :=
  iterAnc_root T.reach v

theorem anc_root_iff {u : Vertex C k} : T.Anc u none ↔ u = none :=
  iterAnc_root_iff (up := T.up) rfl

theorem Anc.antisymm {T : CompleteTree C k} {u v : Vertex C k} (huv : T.Anc u v)
    (hvu : T.Anc v u) : u = v :=
  IterAnc.antisymm (up := T.up) rfl T.reach huv hvu

theorem anc_some_iff {u : Vertex C k} {x : Label C k} :
    T.Anc u (some x) ↔ u = some x ∨ T.Anc u (T.parent x) :=
  iterAnc_iff_eq_or

theorem parent_anc (x : Label C k) : T.Anc (T.parent x) (some x) :=
  IterAnc.up_self (up := T.up) (some x)

theorem Anc.total {T : CompleteTree C k} {u v w : Vertex C k} (hu : T.Anc u w)
    (hv : T.Anc v w) : T.Anc u v ∨ T.Anc v u :=
  IterAnc.total_of_common hu hv

/- No vertex is its own parent's descendant: the parent of `v(c,i)` is never `v(c,i)` itself
or one of its descendants. -/
theorem not_anc_parent (x : Label C k) : ¬ T.Anc (some x) (T.parent x) := by
  intro h
  have := Anc.antisymm h (T.parent_anc x)
  have hp : T.up^[1] (some x) = some x := by simpa using this.symm
  exact absurd (eq_root_of_periodic (up := T.up) rfl T.reach one_pos hp) (by simp)

/- Induction from the root down the tree. -/
theorem induction {P : Vertex C k → Prop} (hroot : P none)
    (hstep : ∀ x, P (T.parent x) → P (some x)) (v : Vertex C k) : P v := by
  obtain ⟨n, hn⟩ := T.reach v
  induction n generalizing v with
  | zero => simpa [show v = none from hn] using hroot
  | succ n ih =>
    cases v with
    | none => exact hroot
    | some x =>
      exact hstep x (ih _ (by rwa [Function.iterate_succ_apply] at hn))

/-! ### Finiteness, state vectors and descendant sets -/

section stateAux

variable [DecidableEq C]

/-- `stateAux n v c` looks at the vertices `v, up(v), up(up(v)), …` in turn, at most `n` of
them, and returns the state `i` of the first one of the form `v(c,i)`, or `0` when it reaches
the root first or has looked at `n` vertices without finding one: `stateAux 0 v c = 0`,
`stateAux (n + 1) v(*,0) c = 0`, and `stateAux (n + 1) v(d,i) c` is `i` if `d = c` and
`stateAux n (up v(d,i)) c` otherwise.

Source: arXiv:1604.02605, Supplementary Definition 9. -/
def stateAux : ℕ → Vertex C k → C → Fin k
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some x, c => if x.1.1 = c then x.1.2 else stateAux n (T.parent x) c

theorem stateAux_add (n m : ℕ) (v : Vertex C k) (hv : T.up^[n] v = none) (c : C) :
    T.stateAux (n + m) v c = T.stateAux n v c := by
  induction n generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hv
    subst hv
    cases m <;> simp [stateAux]
  | succ n ih =>
    cases v with
    | none => rw [show n + 1 + m = (n + m) + 1 by omega]; simp [stateAux]
    | some x =>
      rw [show n + 1 + m = (n + m) + 1 by omega]
      simp only [stateAux]
      rw [ih (T.parent x) (by rwa [Function.iterate_succ_apply] at hv)]

end stateAux

section card

variable [Fintype C]

/- Every vertex reaches the root within `|C| (k - 1) + 1` parent steps. -/
theorem up_iterate_card (v : Vertex C k) : T.up^[Fintype.card (Vertex C k)] v = none :=
  iterate_card_eq_root (up := T.up) rfl T.reach v

/- The ancestor relation is decided by a bounded search. -/
theorem anc_iff_bounded {u v : Vertex C k} :
    T.Anc u v ↔ ∃ n < Fintype.card (Vertex C k) + 1, T.up^[n] v = u :=
  iterAnc_iff_bounded (up := T.up) rfl T.reach

end card

variable [Fintype C] [DecidableEq C]

/-- The **state vector** `a_v ∈ {0, …, k - 1}^C` of the vertex `v` (Supplementary Definition 9,
the rows of `θ(T)`): `T.state v c = T.stateAux N v c`, where `N = |Vertex C k|` is the number
of vertices. That is, `T.state v c` is the state `i` of the first vertex of the form `v(c,i)` among
`v, up(v), …, up^(N-1)(v)`, and `0` if the root comes first or there is none.

Source: arXiv:1604.02605, Supplementary Definition 9, Eq. (4). -/
def state (v : Vertex C k) (c : C) : Fin k :=
  T.stateAux (Fintype.card (Vertex C k)) v c

@[simp] theorem state_none (c : C) : T.state none c = 0 := by
  unfold state
  cases Fintype.card (Vertex C k) <;> simp [stateAux]

theorem state_some (x : Label C k) (c : C) :
    T.state (some x) c = if x.1.1 = c then x.1.2 else T.state (T.parent x) c := by
  unfold state
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (Vertex C k) = N + 1 := ⟨_, Fintype.card_option⟩
  have hreach : T.up^[N] (T.parent x) = none := by
    have := T.up_iterate_card (some x)
    rwa [hN, Function.iterate_succ_apply, up_some] at this
  rw [hN]
  simp only [stateAux]
  rw [T.stateAux_add N 1 _ hreach]

instance decidableAnc : DecidableRel T.Anc := fun _ _ =>
  decidable_of_iff _ T.anc_iff_bounded.symm

/-- The **descendant set** `D_(c,i) = {j ∈ Fin k | v(c,i) ≺_T v(c,j)}` of the non-root vertex
`v(c,i)`, for a label `(c, i)` with `i ≠ 0`, where `v(c,0)` stands for the root (`vtx`): the
states `j` of character `c` whose vertex `v(c,j)` lies in the subtree rooted at `v(c,i)`. It is
defined for the non-root vertices `v(c,i)`, `i ∈ {1, …, k - 1}`, only; `vSet` takes the set at
the root to be all of `Fin k`.

Source: arXiv:1604.02605, Section 3.2 (before Lemma 1). -/
def descSet (y : Label C k) : Finset (Fin k) :=
  univ.filter fun j => T.Anc (some y) (vtx (y.1.1, j))

/-- The children `δ(v)` of a vertex `v`: the non-root vertices whose parent is `v` (empty for a
leaf).

Source: arXiv:1604.02605, Section 2. -/
def children (v : Vertex C k) : Finset (Label C k) :=
  univ.filter fun x => T.parent x = v

/-- The vertex set of the subtree `T^v` rooted at `v`: `T^v = {w ∈ Vertex C k | v ≺_T w}`.

Source: arXiv:1604.02605, Section 3.2 (the subtree `T^(c,i)`). -/
def subtree (v : Vertex C k) : Finset (Vertex C k) :=
  univ.filter fun w => T.Anc v w

/-- The set `T_(c,i)` of vertices at which character `c` has state `i`, for every state
`i ∈ Fin k`, the root state `0` included.

Source: arXiv:1604.02605, Section 2 and Supplementary Definition 5. -/
def stateClass (c : C) (i : Fin k) : Finset (Vertex C k) :=
  univ.filter fun v => T.state v c = i

theorem mem_descSet {y : Label C k} {j : Fin k} :
    j ∈ T.descSet y ↔ T.Anc (some y) (vtx (y.1.1, j)) := by
  simp [descSet]

theorem self_mem_descSet (y : Label C k) : y.1.2 ∈ T.descSet y := by
  rw [mem_descSet, vtx_label]
  exact T.anc_refl _

theorem ne_zero_of_mem_descSet {y : Label C k} {j : Fin k} (h : j ∈ T.descSet y) : j ≠ 0 := by
  rintro rfl
  rw [mem_descSet, vtx_zero, anc_root_iff] at h
  exact Option.some_ne_none _ h

theorem mem_children {v : Vertex C k} {x : Label C k} : x ∈ T.children v ↔ T.parent x = v := by
  simp [children]

theorem mem_subtree {v w : Vertex C k} : w ∈ T.subtree v ↔ T.Anc v w := by
  simp [subtree]

theorem mem_stateClass {c : C} {i : Fin k} {v : Vertex C k} :
    v ∈ T.stateClass c i ↔ T.state v c = i := by
  simp [stateClass]

theorem subtree_none : T.subtree none = univ := by
  ext w
  simp [mem_subtree, T.root_anc w]

/- A nonzero state of character `c` at `v` is introduced on the path from the root to `v`:
`v(c, a_v(c))` is an ancestor of `v`. -/
theorem anc_of_state_ne_zero (v : Vertex C k) (c : C) (h : T.state v c ≠ 0) :
    T.Anc (vtx (c, T.state v c)) v := by
  induction v using T.induction generalizing c with
  | hroot => simp at h
  | hstep x ih =>
    rw [state_some] at h ⊢
    split_ifs at h ⊢ with hc
    · subst hc
      rw [vtx_label]
      exact T.anc_refl _
    · exact (ih c h).trans (T.parent_anc x)

theorem state_mem_descSet_of_anc (y : Label C k) (v : Vertex C k) (h : T.Anc (some y) v) :
    T.state v y.1.1 ∈ T.descSet y := by
  induction v using T.induction with
  | hroot => exact absurd ((T.anc_root_iff).1 h) (Option.some_ne_none _)
  | hstep x ih =>
    rw [state_some]
    split_ifs with hc
    · rw [mem_descSet, ← hc, vtx_label]
      rcases (T.anc_some_iff).1 h with h | h
      · rw [h]; exact T.anc_refl _
      · exact h.trans (T.parent_anc x)
    · rcases (T.anc_some_iff).1 h with h' | h'
      · exact absurd (by rw [Option.some_inj.1 h']) hc
      · exact ih h'

/-- **The subtree rooted at `v(c,i)` is the union of the state classes `T_(c,l)`, `l ∈ D_(c,i)`.**
A vertex `w` descends from `v(c,i)` exactly when the state of character `c` at `w` lies in
the descendant set `D_(c,i)`.

Source: arXiv:1604.02605, Section 3.2 (`T^(c,i) = ⋃_{l ∈ D_(c,i)} T_(c,l)`). -/
theorem state_mem_descSet_iff (y : Label C k) (w : Vertex C k) :
    T.state w y.1.1 ∈ T.descSet y ↔ T.Anc (some y) w := by
  refine ⟨fun h => ?_, T.state_mem_descSet_of_anc y w⟩
  have hne := T.ne_zero_of_mem_descSet h
  exact ((T.mem_descSet).1 h).trans (T.anc_of_state_ne_zero w _ hne)

/-- **Descendant sets of one character are nested exactly along ancestry**: for character–state
pairs `(c, i)` and `(c, j)` of the same character `c`, `i, j ≠ 0`, `D_(c,j) ⊆ D_(c,i)` iff
`(c, i) ≺_T (c, j)`.

Source: arXiv:1604.02605, Section 3.2, Definition 3 (2) and the proof of Theorem 2. -/
theorem descSet_subset_iff (x y : Label C k) (h : x.1.1 = y.1.1) :
    T.descSet y ⊆ T.descSet x ↔ T.Anc (some x) (some y) := by
  constructor
  · intro hsub
    have := (T.mem_descSet).1 (hsub (T.self_mem_descSet y))
    rwa [h, vtx_label] at this
  · intro hxy j hj
    rw [mem_descSet] at hj ⊢
    rw [h]
    exact hxy.trans hj

/-! ### Subtree decompositions -/

theorem subtree_eq_insert (v : Vertex C k) :
    T.subtree v = insert v ((T.children v).biUnion fun x => T.subtree (some x)) := by
  ext w
  simp only [mem_insert, mem_biUnion, mem_subtree, mem_children]
  constructor
  · intro h
    induction w using T.induction with
    | hroot => exact Or.inl ((T.anc_root_iff).1 h).symm
    | hstep x ih =>
      rcases (T.anc_some_iff).1 h with h | h
      · exact Or.inl h.symm
      · rcases ih h with h' | ⟨y, hy, hyx⟩
        · exact Or.inr ⟨x, h', T.anc_refl _⟩
        · exact Or.inr ⟨y, hy, hyx.trans (T.parent_anc x)⟩
  · rintro (rfl | ⟨x, rfl, h⟩)
    · exact T.anc_refl _
    · exact (T.parent_anc x).trans h

theorem not_mem_biUnion_children (v : Vertex C k) :
    v ∉ (T.children v).biUnion fun x => T.subtree (some x) := by
  simp only [mem_biUnion, mem_subtree, mem_children, not_exists, not_and]
  rintro x rfl h
  exact T.not_anc_parent x h

theorem pairwiseDisjoint_subtree_children (v : Vertex C k) :
    (T.children v : Set (Label C k)).PairwiseDisjoint fun x => T.subtree (some x) := by
  intro x hx y hy hxy
  simp only [mem_coe, mem_children] at hx hy
  rw [Function.onFun, disjoint_left]
  intro w hwx hwy
  rw [mem_subtree] at hwx hwy
  rcases Anc.total hwx hwy with h | h
  · rcases (T.anc_some_iff).1 h with h' | h'
    · exact hxy (Option.some_inj.1 h')
    · rw [hy, ← hx] at h'; exact T.not_anc_parent x h'
  · rcases (T.anc_some_iff).1 h with h' | h'
    · exact hxy (Option.some_inj.1 h').symm
    · rw [hx, ← hy] at h'; exact T.not_anc_parent y h'

/- A sum over the subtree rooted at `v` splits into `v` and the subtrees of its children. -/
theorem sum_subtree {M : Type*} [AddCommMonoid M] (g : Vertex C k → M) (v : Vertex C k) :
    ∑ w ∈ T.subtree v, g w = g v + ∑ x ∈ T.children v, ∑ w ∈ T.subtree (some x), g w := by
  rw [T.subtree_eq_insert v, sum_insert (T.not_mem_biUnion_children v),
    sum_biUnion (T.pairwiseDisjoint_subtree_children v)]

theorem subtree_ssubset_of_mem_children {v : Vertex C k} {x : Label C k}
    (hx : x ∈ T.children v) : T.subtree (some x) ⊂ T.subtree v := by
  rw [mem_children] at hx
  refine ⟨fun w hw => ?_, fun h => ?_⟩
  · rw [mem_subtree] at hw ⊢
    exact (hx ▸ T.parent_anc x).trans hw
  · have := h ((T.mem_subtree).2 (T.anc_refl v))
    rw [mem_subtree, ← hx] at this
    exact T.not_anc_parent x this

/- Induction from the leaves up the tree. -/
theorem induction_up {P : Vertex C k → Prop}
    (h : ∀ v, (∀ x ∈ T.children v, P (some x)) → P v) (v : Vertex C k) : P v := by
  induction hn : (T.subtree v).card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    refine h v fun x hx => ih _ ?_ (some x) rfl
    rw [← hn]
    exact card_lt_card (T.subtree_ssubset_of_mem_children hx)

/- A sum over the subtree of `v(c,i)` regroups by the state of character `c`. -/
theorem sum_subtree_eq_sum_descSet {M : Type*} [AddCommMonoid M] (g : Vertex C k → M)
    (y : Label C k) :
    ∑ w ∈ T.subtree (some y), g w = ∑ j ∈ T.descSet y, ∑ w ∈ T.stateClass y.1.1 j, g w := by
  have : T.subtree (some y) = univ.filter fun w => T.state w y.1.1 ∈ T.descSet y := by
    ext w
    simp [mem_subtree, T.state_mem_descSet_iff]
  rw [this, ← sum_fiberwise_eq_sum_filter]
  rfl

/-! ### Mixtures of a tree and the multi-state sum condition -/

variable {S : Type*}

/-- `T.GeneratedBy F U`: mixing the vertices of `T` in the proportions `U` yields `F`, that is
`f_{p,(c,i)} = ∑_{v ∈ T_(c,i)} u_{p,v}` for every sample `p`, character `c` and state `i`
(the root state `0` included), where `T_(c,i)` is the set of vertices at which `c` has state
`i` (`stateClass`).

Source: arXiv:1604.02605, Section 2 (Problem 1) and Supplementary Lemma 6. -/
def GeneratedBy (F : S → C → Fin k → ℝ) (U : S → Vertex C k → ℝ) : Prop :=
  ∀ p c i, F p c i = ∑ v ∈ T.stateClass c i, U p v

/-- The **binary complete perfect phylogeny matrix** `B = ψ(θ(T))` (Supplementary
Definitions 10 and 11): rows are the vertices, columns the character–state pairs `(c, i)`,
`i ∈ Fin k`, and `B_{v,(c,i)} = 1` exactly when character `c` has state `i` at `v`, else `0`.

Source: arXiv:1604.02605, Supplementary Definitions 10 and 11. -/
def binaryMatrix : Matrix (Vertex C k) (C × Fin k) ℝ :=
  Matrix.of fun v q => if T.state v q.1 = q.2 then 1 else 0

/-- **`F = U B`.** `T.GeneratedBy F U` says that the flattened `m × nk` frequency matrix
`[F_0 … F_{k-1}]` equals the product of the usage matrix `U` with the binary matrix `B` of
`T`.

Source: arXiv:1604.02605, Supplementary Lemma 6, Eq. (6). -/
theorem generatedBy_iff_mul (F : S → C → Fin k → ℝ) (U : S → Vertex C k → ℝ) :
    T.GeneratedBy F U ↔
      Matrix.of (fun p (q : C × Fin k) => F p q.1 q.2) = Matrix.of U * T.binaryMatrix := by
  have key : ∀ p c i, (Matrix.of U * T.binaryMatrix) p (c, i) =
      ∑ v ∈ T.stateClass c i, U p v := by
    intro p c i
    simp [Matrix.mul_apply, binaryMatrix, stateClass, sum_filter]
  constructor
  · intro h
    ext p ⟨c, i⟩
    rw [key]
    exact h p c i
  · intro h p c i
    rw [← key]
    exact congrFun (congrFun h p) (c, i)

/-- `T` **generates** `F` (Problem 1, the Perfect Phylogeny Mixture Deconvolution Problem):
some usage matrix `U` (nonnegative, rows summing to `1`) mixes the vertices of `T` into `F`
(that is, `T.GeneratedBy F U`).

Source: arXiv:1604.02605, Section 2 (Problem 1) and Section 3.2 (after Lemma 1). -/
def Generates (F : S → C → Fin k → ℝ) : Prop :=
  ∃ U : S → Vertex C k → ℝ, IsUsageMatrix U ∧ T.GeneratedBy F U

/-- The **cumulative frequency** `f⁺_p(D_v)` of a vertex `v` in sample `p`: for
`v = v(c,i)`, `i ≠ 0`, the total frequency `∑_{l ∈ D_(c,i)} f_{p,(c,l)}` of the states of
character `c` in the descendant set `D_(c,i)` of `(c, i)` (`descSet`); for the root `v(*,0)`,
the value `1`.

Source: arXiv:1604.02605, Section 3.2 (before Lemma 1). -/
def cumFreq (F : S → C → Fin k → ℝ) (p : S) : Vertex C k → ℝ
  | none => 1
  | some y => ∑ j ∈ T.descSet y, F p y.1.1 j

/-- The **usage formula** (Lemma 1, Eq. (1)): `u_{p,v} = f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w)`,
the cumulative frequency of `v` minus those of its children.

Source: arXiv:1604.02605, Section 3.2, Lemma 1. -/
def usage (F : S → C → Fin k → ℝ) (p : S) (v : Vertex C k) : ℝ :=
  T.cumFreq F p v - ∑ x ∈ T.children v, T.cumFreq F p (some x)

/-- The **multi-state sum condition** (MSSC): for every sample `p` and every vertex `v`
(every character–state pair `(c, i)`, the root `(c, 0)` included), the cumulative frequencies
of the children of `v` sum to at most that of `v`:
`f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w) ≥ 0`.

Source: arXiv:1604.02605, Section 3.2, Theorem 1. -/
def MSSC (F : S → C → Fin k → ℝ) : Prop :=
  ∀ p v, ∑ x ∈ T.children v, T.cumFreq F p (some x) ≤ T.cumFreq F p v

/- The usages of a subtree add up to the cumulative frequency of its root. -/
theorem sum_subtree_usage (F : S → C → Fin k → ℝ) (p : S) (v : Vertex C k) :
    ∑ w ∈ T.subtree v, T.usage F p w = T.cumFreq F p v := by
  induction v using T.induction_up with
  | h v ih =>
    rw [T.sum_subtree, sum_congr rfl ih, usage, sub_add_cancel]

/- The usages of all vertices sum to `1`. -/
theorem sum_usage (F : S → C → Fin k → ℝ) (p : S) : ∑ v, T.usage F p v = 1 := by
  rw [← T.subtree_none]
  exact T.sum_subtree_usage F p none

theorem sum_stateClass {M : Type*} [AddCommMonoid M] (g : Vertex C k → M) (c : C) :
    ∑ j, ∑ v ∈ T.stateClass c j, g v = ∑ v, g v :=
  sum_fiberwise _ _ _

/-- **Lemma 1, existence.** For every complete perfect phylogeny tree `T` and every tensor `F`
whose entries over the states of each character sum to `1` in each sample, the usage formula
`u_{p,v} = f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w)` mixes `T` into `F`:
`f_{p,(c,i)} = ∑_{v ∈ T_(c,i)} u_{p,v}` for all `p`, `c` and `i ∈ Fin k`. The usages need not
be nonnegative.

Source: arXiv:1604.02605, Section 3.2, Lemma 1 (proof in Supplementary Section A.2). -/
theorem generatedBy_usage (F : S → C → Fin k → ℝ) (hF : ∀ p c, ∑ i, F p c i = 1) :
    T.GeneratedBy F (T.usage F) := by
  intro p
  have hnz : ∀ y : Label C k,
      ∑ w ∈ T.stateClass y.1.1 y.1.2, T.usage F p w = F p y.1.1 y.1.2 := by
    intro y
    induction hn : (T.descSet y).card using Nat.strong_induction_on generalizing y with
    | _ n ih =>
      have htot : ∑ j ∈ T.descSet y, ∑ w ∈ T.stateClass y.1.1 j, T.usage F p w =
          ∑ j ∈ T.descSet y, F p y.1.1 j := by
        rw [← T.sum_subtree_eq_sum_descSet, T.sum_subtree_usage]
        rfl
      have hrest : ∀ j ∈ (T.descSet y).erase y.1.2,
          ∑ w ∈ T.stateClass y.1.1 j, T.usage F p w = F p y.1.1 j := by
        intro j hj
        obtain ⟨hji, hjD⟩ := mem_erase.1 hj
        have hj0 := T.ne_zero_of_mem_descSet hjD
        set z : Label C k := ⟨(y.1.1, j), hj0⟩ with hz
        have hyz : T.Anc (some y) (some z) := by
          have := (T.mem_descSet).1 hjD
          rwa [vtx_of_ne hj0] at this
        have hsub : T.descSet z ⊆ T.descSet y := (T.descSet_subset_iff y z rfl).2 hyz
        have hnot : y.1.2 ∉ T.descSet z := by
          intro h
          have hzy : T.Anc (some z) (some y) := by
            have := (T.mem_descSet).1 h
            rwa [show z.1.1 = y.1.1 from rfl, vtx_label] at this
          have hyz' := Option.some_inj.1 (Anc.antisymm hyz hzy)
          exact hji (congrArg (fun w : Label C k => w.1.2) hyz').symm
        have hlt : (T.descSet z).card < n := by
          rw [← hn]
          exact card_lt_card ⟨hsub, fun h => hnot (h (T.self_mem_descSet y))⟩
        exact ih _ hlt z rfl
      rw [← insert_erase (T.self_mem_descSet y), sum_insert (notMem_erase _ _),
        sum_insert (notMem_erase _ _), sum_congr rfl hrest] at htot
      linarith
  intro c i
  by_cases hi : i = 0
  · subst hi
    have hall := T.sum_stateClass (T.usage F p) c
    rw [T.sum_usage, ← add_sum_erase _ _ (mem_univ 0)] at hall
    have hF' := hF p c
    rw [← add_sum_erase _ _ (mem_univ 0)] at hF'
    have hrest : ∑ j ∈ univ.erase 0, ∑ v ∈ T.stateClass c j, T.usage F p v =
        ∑ j ∈ univ.erase 0, F p c j :=
      sum_congr rfl fun j hj => hnz ⟨(c, j), (mem_erase.1 hj).1⟩
    linarith
  · exact (hnz ⟨(c, i), hi⟩).symm

/-- **Cumulative frequencies are subtree usages.** If `U` mixes `T` into `F`
(`f_{p,(c,i)} = ∑_{v ∈ T_(c,i)} u_{p,v}` for all `c` and `i`) and the row of sample `p` sums to
`1`, then for every vertex `v` the cumulative frequency `f⁺_p(D_v)` equals `∑_{w ∈ T^v} u_{p,w}`,
the total usage of the subtree rooted at `v` (for the root: the whole row, `1`).

Source: arXiv:1604.02605, Supplementary Section A.2 (Figure A3 and the proof of Lemma 1). -/
theorem cumFreq_eq_sum_subtree {F : S → C → Fin k → ℝ} {U : S → Vertex C k → ℝ}
    (hU : T.GeneratedBy F U) (p : S) (hsum : ∑ v, U p v = 1) (v : Vertex C k) :
    T.cumFreq F p v = ∑ w ∈ T.subtree v, U p w := by
  cases v with
  | none => rw [subtree_none, hsum]; rfl
  | some y =>
    rw [T.sum_subtree_eq_sum_descSet]
    exact sum_congr rfl fun j _ => hU p _ j

/-- **Uniqueness of the usage matrix among matrices with unit row sums.** If `U` mixes `T`
into `F` (`f_{p,(c,i)} = ∑_{v ∈ T_(c,i)} u_{p,v}` for all `p`, `c`, `i`) and each row of `U`
sums to `1`, then `U` is the usage formula: `u_{p,v} = f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w)`. No
hypothesis on `F` is needed, and the set `C` of characters may be empty.

Source: arXiv:1604.02605, Section 3.2, Lemma 1 (uniqueness). -/
theorem eq_usage_of_generatedBy_of_sum {F : S → C → Fin k → ℝ} {U : S → Vertex C k → ℝ}
    (hU : T.GeneratedBy F U) (hsum : ∀ p, ∑ v, U p v = 1) : U = T.usage F := by
  funext p v
  rw [usage, T.cumFreq_eq_sum_subtree hU p (hsum p),
    sum_congr rfl fun x _ => T.cumFreq_eq_sum_subtree hU p (hsum p) (some x), T.sum_subtree,
    add_sub_cancel_right]

/- With at least one character, any matrix that mixes `T` into a tensor whose entries over the
states sum to `1` has rows summing to `1`. -/
theorem sum_eq_one_of_generatedBy [Nonempty C] {F : S → C → Fin k → ℝ}
    {U : S → Vertex C k → ℝ} (hF : ∀ p c, ∑ i, F p c i = 1) (hU : T.GeneratedBy F U) (p : S) :
    ∑ v, U p v = 1 := by
  obtain ⟨c⟩ := ‹Nonempty C›
  rw [← T.sum_stateClass (U p) c, ← hF p c]
  exact sum_congr rfl fun i _ => (hU p c i).symm

/-- **Lemma 1, uniqueness.** With at least one character, the usage formula gives the only
matrix `U` with `f_{p,(c,i)} = ∑_{v ∈ T_(c,i)} u_{p,v}` for all `p`, `c` and `i ∈ Fin k`,
provided the entries of `F` over the states of each character sum to `1`. (With no characters
there are no equations and the root's usage is arbitrary.)

Source: arXiv:1604.02605, Section 3.2, Lemma 1 (uniqueness from the full row rank of `B`,
Supplementary Lemma 7). -/
theorem eq_usage_of_generatedBy [Nonempty C] {F : S → C → Fin k → ℝ}
    {U : S → Vertex C k → ℝ} (hF : ∀ p c, ∑ i, F p c i = 1) (hU : T.GeneratedBy F U) :
    U = T.usage F :=
  T.eq_usage_of_generatedBy_of_sum hU (T.sum_eq_one_of_generatedBy hF hU)

/-- **Theorem 1 (multi-state sum condition).** Let `T` be a complete perfect phylogeny tree and
`F` a tensor whose entries over the states of each character sum to `1` in each sample (as for
a frequency tensor). Then `T` generates `F` — some usage matrix `U` has `F = U B` — if and only
if the multi-state sum condition `f⁺_p(D_v) - ∑_{w ∈ δ(v)} f⁺_p(D_w) ≥ 0` holds for every sample
`p` and vertex `v`; the usage matrix is then the usage formula (`eq_usage_of_generatedBy_of_sum`).

Source: arXiv:1604.02605, Section 3.2, Theorem 1 (proof in Supplementary Section A.3). -/
theorem generates_iff_mssc {F : S → C → Fin k → ℝ} (hF : ∀ p c, ∑ i, F p c i = 1) :
    T.Generates F ↔ T.MSSC F := by
  constructor
  · rintro ⟨U, ⟨hU0, hU1⟩, hgen⟩ p v
    have h0 := hU0 p v
    rw [T.eq_usage_of_generatedBy_of_sum hgen hU1, usage] at h0
    linarith
  · intro h
    refine ⟨T.usage F, ⟨fun p v => ?_, T.sum_usage F⟩, T.generatedBy_usage F hF⟩
    have := h p v
    rw [usage]
    linarith

/-- **Two states: descendant sets are singletons.** For `k = 2` (states `0, 1`) every
character–state pair `(c, 1)` has descendant set `D_(c,1) = {1}`; `cumFreq_some_of_two` and
`mssc_iff_of_two` draw the consequences for cumulative frequencies and the sum condition.

Source: arXiv:1604.02605, Section 3.2 (after Theorem 1) and Section 3.1, (SC). -/
theorem descSet_eq_singleton_of_two (T : CompleteTree C 2) (y : Label C 2) :
    T.descSet y = {y.1.2} := by
  ext j
  rw [mem_singleton]
  constructor
  · intro h
    have key : ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b := by decide
    exact key j y.1.2 (T.ne_zero_of_mem_descSet h) y.2
  · rintro rfl
    exact T.self_mem_descSet y

@[simp] theorem cumFreq_none (F : S → C → Fin k → ℝ) (p : S) : T.cumFreq F p none = 1 := rfl

/-- **Two states: cumulative frequencies are state-`1` frequencies.** For `k = 2`, at every
non-root vertex `v(c,1)` and in every sample `p`, `f⁺_p(D_(c,1)) = f_{p,(c,1)}`.

Source: arXiv:1604.02605, Section 3.2 (after Theorem 1: in the two-state case the cumulative
frequencies equal the input frequencies). -/
theorem cumFreq_some_of_two (T : CompleteTree C 2) (F : S → C → Fin 2 → ℝ) (p : S)
    (y : Label C 2) : T.cumFreq F p (some y) = F p y.1.1 1 := by
  have key : ∀ b : Fin 2, b ≠ 0 → b = 1 := by decide
  simp only [cumFreq, T.descSet_eq_singleton_of_two y, sum_singleton, key _ y.2]

/-- **Two states: the multi-state sum condition is the sum condition.** For `k = 2`, `T`
satisfies the multi-state sum condition for `F` iff in every sample `p` the state-`1`
frequencies of the children of the root sum to at most `1`, and at every vertex `v(c,1)`,
`∑_{(d,1) ∈ δ(c,1)} f_{p,(d,1)} ≤ f_{p,(c,1)}` (the sum condition (SC)).

Source: arXiv:1604.02605, Section 3.1, (SC), and Section 3.2 (after Theorem 1). -/
theorem mssc_iff_of_two (T : CompleteTree C 2) (F : S → C → Fin 2 → ℝ) :
    T.MSSC F ↔ ∀ p, (∑ x ∈ T.children none, F p x.1.1 1 ≤ 1) ∧
      ∀ y : Label C 2, ∑ x ∈ T.children (some y), F p x.1.1 1 ≤ F p y.1.1 1 := by
  simp only [MSSC, cumFreq_some_of_two]
  constructor
  · intro h p
    exact ⟨h p none, fun y => (h p (some y)).trans_eq (T.cumFreq_some_of_two F p y)⟩
  · rintro h p (_ | y)
    · exact (h p).1
    · exact ((h p).2 y).trans_eq (T.cumFreq_some_of_two F p y).symm

/-! ### The multi-state ancestry graph and threaded spanning trees -/

/-- The character–state pair at the tail of the edge entering `v(x)`: the pair of the parent of
`v(x)`, or `(c, 0)` (the root `v(c,0)`) when the parent is the root, `c` the character of `x`.

Source: arXiv:1604.02605, Section 3.2 (Definition 2: all `v(c,0)` are the root). -/
def srcPair (x : Label C k) : C × Fin k :=
  match T.parent x with
  | none => (x.1.1, 0)
  | some y => y.1

/-- The descendant set `D_v` of a vertex: `D_(c,i)` for `v = v(c,i)`, `i ≠ 0`, and all of
`{0, …, k - 1}` for the root (`D_(c,0)` for every character `c`).

Source: arXiv:1604.02605, Section 3.2. -/
def vSet : Vertex C k → Finset (Fin k)
  | none => univ
  | some y => T.descSet y

omit [Fintype C] [DecidableEq C] in
theorem vtx_srcPair (x : Label C k) : vtx (T.srcPair x) = T.parent x := by
  unfold srcPair
  cases T.parent x <;> simp [vtx_label]

theorem cumSet_srcPair {F : S → C → Fin k → ℝ} (hF : ∀ p c, ∑ i, F p c i = 1) (p : S)
    (x : Label C k) :
    cumSet F p (T.srcPair x).1 (T.vSet (T.parent x)) = T.cumFreq F p (T.parent x) := by
  unfold srcPair
  cases T.parent x with
  | none => simp [vSet, cumSet, cumFreq, hF]
  | some y => rfl

/-- **Threading condition (2) holds for the descendant sets of `T`**: for every character `c`
and all states `i, j ∈ Fin k` (state `0` standing for the root, with `D_(c,0) = Fin k`),
`D_(c,j) ⊆ D_(c,i)` iff `(c, i) ≺_T (c, j)`.

Source: arXiv:1604.02605, Section 3.2, Definition 3 (2) and the proof of Theorem 2. -/
theorem vSet_subset_iff (c : C) (i j : Fin k) :
    T.vSet (vtx (c, j)) ⊆ T.vSet (vtx (c, i)) ↔ T.Anc (vtx (c, i)) (vtx (c, j)) := by
  by_cases hi : i = 0
  · subst hi
    simp [vSet, T.root_anc]
  · by_cases hj : j = 0
    · subst hj
      rw [vtx_of_ne hi, vtx_zero]
      simp only [vSet]
      constructor
      · intro h
        exact absurd (h (mem_univ 0)) fun h0 => T.ne_zero_of_mem_descSet h0 rfl
      · intro h
        exact absurd ((T.anc_root_iff).1 h) (Option.some_ne_none _)
    · rw [vtx_of_ne hi, vtx_of_ne hj]
      exact T.descSet_subset_iff _ _ rfl

/-- `T` is a **threaded spanning tree** of the multi-state ancestry graph `G_F`
(Definition 3), each edge `v_π(x) → v(x)` of `T` carrying the label `(D_π(x), D_x)` of the
descendant sets that `T` determines: (1) each such labelled edge is an edge of `G_F`, that is
`(D_π(x), D_x)` is a valid descendant set pair for the pairs of its endpoints (an edge out of
the root counts as leaving `v(c,0)`, `c` the character of `x`, with label `{0, …, k - 1}`); and
(2) for every character `c` and states `i, j`, `D_(c,j) ⊆ D_(c,i)` iff `(c, i) ≺_T (c, j)`. The
condition that adjacent edges agree on the descendant set of their common vertex holds because
each vertex carries one set. The tree spans `G_F`, as both have the vertex set `Vertex C k`.

Clause (2) fixes the edge labels to the descendant sets of `T` itself, so it holds for every
`T` (`vSet_subset_iff`). It does not allow freely chosen labels: for labels chosen freely among
valid descendant set pairs, with the multi-state sum condition read on those labels, the
converse of Theorem 2 fails, as a tree can satisfy (1), (2) and that condition without
generating `F`.

Source: arXiv:1604.02605, Section 3.2, Definition 3. -/
def IsThreadedSpanningTree (F : S → C → Fin k → ℝ) : Prop :=
  (∀ x : Label C k, IsValidPair F (T.srcPair x) x.1 (T.vSet (T.parent x)) (T.descSet x)) ∧
    ∀ (c : C) (i j : Fin k),
      T.vSet (vtx (c, j)) ⊆ T.vSet (vtx (c, i)) ↔ T.Anc (vtx (c, i)) (vtx (c, j))

omit [Fintype C] [DecidableEq C] in
theorem srcPair_ne (x : Label C k) : T.srcPair x ≠ x.1 := by
  intro h
  have := T.vtx_srcPair x
  rw [h, vtx_label] at this
  exact T.not_anc_parent x (this ▸ T.anc_refl _)

/-- **The edges of a generating tree are edges of the ancestry graph.** If `T` generates a
frequency tensor `F`, then for every non-root vertex `v(x)` the edge `v_π(x) → v(x)`, labelled
`(D_π(x), D_x)` (with `D = {0, …, k - 1}` at the root), is an edge of `G_F`:
`f⁺_p(D_x) ≤ f⁺_p(D_π(x))` in every sample, the two pairs differ, and `D_x ⊊ D_π(x)` when the
characters agree.

Source: arXiv:1604.02605, Section 3.2, proof of Theorem 2 (Supplementary Section A.3). -/
theorem isValidPair_of_generates {F : S → C → Fin k → ℝ} (hF : IsFrequencyTensor F)
    (h : T.Generates F) (x : Label C k) :
    IsValidPair F (T.srcPair x) x.1 (T.vSet (T.parent x)) (T.descSet x) := by
  obtain ⟨U, ⟨hU0, hU1⟩, hgen⟩ := h
  refine ⟨T.srcPair_ne x, fun p => ?_, fun hc => ?_⟩
  · rw [T.cumSet_srcPair hF.2]
    change T.cumFreq F p (some x) ≤ _
    rw [T.cumFreq_eq_sum_subtree hgen p (hU1 p), T.cumFreq_eq_sum_subtree hgen p (hU1 p)]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hU0 p w
    rw [mem_subtree] at hw ⊢
    exact (T.parent_anc x).trans hw
  · unfold srcPair at hc
    have hpar := T.parent_anc x
    cases hpx : T.parent x with
    | none =>
      simp only [vSet]
      rw [ssubset_iff_subset_ne]
      refine ⟨subset_univ _, fun h => ?_⟩
      exact T.ne_zero_of_mem_descSet (h ▸ mem_univ (0 : Fin k)) rfl
    | some y =>
      rw [hpx] at hc hpar
      simp only at hc
      simp only [vSet]
      have hsub : T.descSet x ⊆ T.descSet y := (T.descSet_subset_iff y x hc).2 hpar
      rw [ssubset_iff_of_subset hsub]
      refine ⟨y.1.2, T.self_mem_descSet y, fun hy => ?_⟩
      have := (T.mem_descSet).1 hy
      rw [← hc, vtx_label, ← hpx] at this
      exact T.not_anc_parent x this

/-- **Theorem 2 (ancestry-graph characterization).** For a frequency tensor `F`, a complete
perfect phylogeny tree `T` generates `F` if and only if `T`, with each edge labelled by the
descendant sets of its endpoints, is a threaded spanning tree of the multi-state ancestry graph
`G_F` and the multi-state sum condition holds.

The edge labels are fixed to the descendant sets of `T` itself, so threading clause (2) is
`vSet_subset_iff` and holds for every `T`. Freely chosen labels are not allowed: for labels
chosen freely among valid descendant set pairs, with the multi-state sum condition read on
those labels, the converse fails, as a tree can satisfy both conditions without generating `F`.

Source: arXiv:1604.02605, Section 3.2, Theorem 2 (proof in Supplementary Section A.3). -/
theorem generates_iff_threaded {F : S → C → Fin k → ℝ} (hF : IsFrequencyTensor F) :
    T.Generates F ↔ T.IsThreadedSpanningTree F ∧ T.MSSC F := by
  constructor
  · intro h
    exact ⟨⟨T.isValidPair_of_generates hF h, T.vSet_subset_iff⟩,
      (T.generates_iff_mssc hF.2).1 h⟩
  · rintro ⟨-, h⟩
    exact (T.generates_iff_mssc hF.2).2 h

/-- **Corollary 1 (the extreme valid pair).** If `T` generates `F` and
`v(c,i)` is an ancestor of `v(d,j)`, `i, j ≠ 0`, `(c, i) ≠ (d, j)`, then
`({1, …, k - 1}, {j})` is a valid descendant set pair for `(c, i)` and `(d, j)`:
`f_{p,(d,j)} ≤ ∑_{l ≠ 0} f_{p,(c,l)}` in every sample, and `{j} ⊊ {1, …, k - 1}` when
`c = d`.

Source: arXiv:1604.02605, Supplementary Section A.3, Corollary 1. -/
theorem isValidPair_erase_zero_singleton {F : S → C → Fin k → ℝ} (h : T.Generates F)
    {x y : Label C k} (hxy : T.Anc (some x) (some y)) (hne : x ≠ y) :
    IsValidPair F x.1 y.1 (univ.erase 0) {y.1.2} := by
  obtain ⟨U, ⟨hU0, -⟩, hgen⟩ := h
  refine ⟨fun h => hne (Subtype.ext h), fun p => ?_, fun hc => ?_⟩
  · simp only [cumSet, sum_singleton]
    rw [hgen p y.1.1 y.1.2,
      sum_congr rfl fun l _ => hgen p x.1.1 l]
    unfold stateClass
    rw [sum_fiberwise_eq_sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hU0 p w
    replace hw := (mem_filter.1 hw).2
    rw [mem_filter, mem_erase]
    have hyw : T.Anc (some y) w := by
      have := T.anc_of_state_ne_zero w y.1.1 (hw ▸ y.2)
      rwa [hw, vtx_label] at this
    exact ⟨mem_univ _,
      T.ne_zero_of_mem_descSet (T.state_mem_descSet_of_anc x w (hxy.trans hyw)), mem_univ _⟩
  · have hsub : ({y.1.2} : Finset (Fin k)) ⊆ univ.erase 0 := by
      simpa using y.2
    rw [ssubset_iff_of_subset hsub]
    refine ⟨x.1.2, mem_erase.2 ⟨x.2, mem_univ _⟩, fun hx => hne ?_⟩
    exact Subtype.ext (Prod.ext hc (mem_singleton.1 hx))

/-! ### Cladistic characters -/

/-- `T` is **consistent** with the state trees `S`: for every character `c` and states `i, j`,
`(c, i) ≺_T (c, j)` iff `i ≺_{S_c} j` (with `v(c,0)` the root).

Source: arXiv:1604.02605, Section 3.3. -/
def ConsistentWith (St : StateTrees C k) : Prop :=
  ∀ (c : C) (i j : Fin k), T.Anc (vtx (c, i)) (vtx (c, j)) ↔ St.Anc c i j

/-- The cumulative frequency of a vertex computed with the descendant sets of the state
trees: `f⁺_p(D_(c,i)) = ∑_{l ∈ D_(c,i)} f_{p,(c,l)}` with `D_(c,i) = {j | i ≺_{S_c} j}` at
`v(c,i)`, and `1` at the root.

Source: arXiv:1604.02605, Section 3.3. -/
def cladCum (F : S → C → Fin k → ℝ) (St : StateTrees C k) (p : S) : Vertex C k → ℝ
  | none => 1
  | some y => cumSet F p y.1.1 (St.descSet y.1.1 y.1.2)

/-- `T` is a **threaded spanning tree of the cladistic ancestry graph** `G_(F,S)`: every edge
of `T` is an edge of `G_(F,S)` (an edge out of the root leaving `v(c,0)`, `c` the character of
its head), and for every character `c` and states `i, j`, `D_(c,j) ⊆ D_(c,i)` iff
`(c, i) ≺_T (c, j)`, for the descendant sets that the state trees determine (the labels of
`G_(F,S)`).

Source: arXiv:1604.02605, Section 3.3 and Definition 3. -/
def IsCladisticThreaded (F : S → C → Fin k → ℝ) (St : StateTrees C k) : Prop :=
  (∀ x : Label C k, IsCladisticEdge F St (T.srcPair x) x.1) ∧
    ∀ (c : C) (i j : Fin k), St.descSet c j ⊆ St.descSet c i ↔ T.Anc (vtx (c, i)) (vtx (c, j))

/-- The multi-state sum condition for the descendant sets that the state trees determine: for
every sample `p` and vertex `v`, the children's cumulative frequencies `cladCum` add up to at
most that of `v`.

Source: arXiv:1604.02605, Section 3.3, Proposition 2. -/
def MSSCWith (F : S → C → Fin k → ℝ) (St : StateTrees C k) : Prop :=
  ∀ p v, ∑ x ∈ T.children v, cladCum F St p (some x) ≤ cladCum F St p v

theorem descSet_eq_of_consistentWith {St : StateTrees C k} (h : T.ConsistentWith St)
    (y : Label C k) : T.descSet y = St.descSet y.1.1 y.1.2 := by
  ext j
  rw [mem_descSet, StateTrees.mem_descSet, ← h y.1.1 y.1.2 j, Prod.mk.eta, vtx_label]

theorem cladCum_eq_of_consistentWith {St : StateTrees C k} (h : T.ConsistentWith St)
    (F : S → C → Fin k → ℝ) (p : S) (v : Vertex C k) :
    cladCum F St p v = T.cumFreq F p v := by
  cases v with
  | none => rfl
  | some y => simp only [cladCum, cumFreq, cumSet, T.descSet_eq_of_consistentWith h y]

theorem msscWith_iff_of_consistentWith {St : StateTrees C k} (h : T.ConsistentWith St)
    (F : S → C → Fin k → ℝ) : T.MSSCWith F St ↔ T.MSSC F := by
  simp only [MSSCWith, MSSC, T.cladCum_eq_of_consistentWith h]

/-- **Proposition 2 (cladistic case).** For a frequency tensor `F` and state trees `S`, a
complete perfect phylogeny tree `T` generates `F` and is consistent with `S` if and only if `T`
is a threaded spanning tree of the cladistic ancestry graph `G_(F,S)` and the multi-state sum
condition holds for the descendant sets determined by `S`.

Source: arXiv:1604.02605, Section 3.3, Proposition 2 (Supplementary Section A.5). -/
theorem generates_and_consistentWith_iff {F : S → C → Fin k → ℝ} (hF : IsFrequencyTensor F)
    (St : StateTrees C k) :
    T.Generates F ∧ T.ConsistentWith St ↔ T.IsCladisticThreaded F St ∧ T.MSSCWith F St := by
  constructor
  · rintro ⟨hgen, hcons⟩
    refine ⟨⟨fun x => ?_, fun c i j => (St.descSet_subset_iff c i j).trans (hcons c i j).symm⟩,
      (T.msscWith_iff_of_consistentWith hcons F).2 ((T.generates_iff_mssc hF.2).1 hgen)⟩
    have hvalid := T.isValidPair_of_generates hF hgen x
    have hvset : T.vSet (T.parent x) = St.descSet (T.srcPair x).1 (T.srcPair x).2 := by
      unfold srcPair
      cases T.parent x with
      | none => simp [vSet, St.descSet_zero]
      | some y => exact T.descSet_eq_of_consistentWith hcons y
    by_cases hc : (T.srcPair x).1 = x.1.1
    · right
      refine ⟨hc, x.2, ?_⟩
      set a := T.srcPair x with ha
      have hvx : vtx (a.1, x.1.2) = some x := by rw [hc, Prod.mk.eta, vtx_label]
      have hva : vtx (a.1, a.2) = T.parent x := by rw [Prod.mk.eta, ha, vtx_srcPair]
      have h1 : St.Anc a.1 a.2 x.1.2 :=
        (hcons _ _ _).1 (by rw [hva, hvx]; exact T.parent_anc x)
      have hij : a.2 ≠ x.1.2 := by
        intro he
        have := hva
        rw [he, hvx] at this
        exact T.not_anc_parent x (this ▸ T.anc_refl _)
      have h1' : St.Anc a.1 a.2 (St.up a.1 x.1.2) := by
        rcases iterAnc_iff_eq_or.1 h1 with h | h
        · exact absurd h hij
        · exact h
      have h2 : T.Anc (vtx (a.1, St.up a.1 x.1.2)) (some x) := by
        rw [← hvx]
        exact (hcons _ _ _).2 (IterAnc.up_self _)
      rcases (T.anc_some_iff).1 h2 with h3 | h3
      · exfalso
        by_cases h0 : St.up a.1 x.1.2 = 0
        · rw [h0, vtx_zero] at h3
          exact Option.some_ne_none _ h3.symm
        · rw [vtx_of_ne h0] at h3
          have hj : St.up a.1 x.1.2 = x.1.2 :=
            congrArg (fun w : Label C k => w.1.2) (Option.some_inj.1 h3)
          have hp : (St.up a.1)^[1] x.1.2 = x.1.2 := hj
          exact x.2 (eq_root_of_periodic (St.up_zero a.1) (St.reachesZero a.1) one_pos hp)
      · rw [← hva] at h3
        exact (StateTrees.Anc.antisymm h1' ((hcons _ _ _).1 h3)).symm
    · left
      refine ⟨hc, fun p => ?_⟩
      have := hvalid.2.1 p
      rwa [hvset, T.descSet_eq_of_consistentWith hcons x] at this
  · rintro ⟨⟨-, hthr⟩, hm⟩
    have hcons : T.ConsistentWith St := fun c i j =>
      (hthr c i j).symm.trans (St.descSet_subset_iff c i j)
    exact ⟨(T.generates_iff_mssc hF.2).2 ((T.msscWith_iff_of_consistentWith hcons F).1 hm),
      hcons⟩

end CompleteTree

end Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny
