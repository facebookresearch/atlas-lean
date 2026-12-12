/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Grade
import Mathlib.Data.Fin.FlagRange
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.Sort

/-!
# Maximal chains and paths in the Hasse diagram

In a finite bounded partial order `α`, the maximal chains (`Flag α`) are exactly the vertex sets
of the directed paths from `⊥` to `⊤` in the Hasse diagram of `α`: the lists
`⊥ = x₀ ⋖ x₁ ⋖ ⋯ ⋖ xₖ = ⊤` in which each entry covers the previous one (`hassePaths α`). One
direction, for tuples indexed by `Fin (n + 1)`, is Mathlib's `IsMaxChain.range_fin_of_covBy`; here
every maximal chain arises from exactly one such path.

## Main results

* `hassePaths α`: the directed paths from `⊥` to `⊤` in the Hasse diagram of `α`.
* `isMaxChain_of_mem_hassePaths`: the vertices of such a path form a maximal chain.
* `Flag.equivHassePaths`: maximal chains of a finite bounded partial order correspond to these
  paths, a maximal chain being the set of vertices of its path.
-/

@[expose] public section

open List

variable {α : Type*} [PartialOrder α]

/-! ### Directed paths in the Hasse diagram -/

theorem pairwise_lt_of_isChain_covBy {l : List α} (h : l.IsChain (· ⋖ ·)) :
    l.Pairwise (· < ·) :=
  isChain_iff_pairwise.mp (h.imp fun _ _ h => h.lt)

section HassePaths

variable [BoundedOrder α]

/-- **Directed paths from the least to the greatest element of the Hasse diagram.** Let $\alpha$
be a bounded partially ordered set. The Hasse diagram of $\alpha$ is the directed graph on
$\alpha$ with an edge $x \to y$ whenever $y$ covers $x$ ($x < y$ with no element strictly
between). Its directed paths from $\bot$ to $\top$ are the lists $(x_0, x_1, \dots, x_k)$ of
elements of $\alpha$ with $x_0 = \bot$, $x_k = \top$ and $x_{i+1}$ covering $x_i$ for every
$i < k$. -/
def hassePaths (α : Type*) [PartialOrder α] [BoundedOrder α] : Set (List α) :=
  {l | l.IsChain (· ⋖ ·) ∧ l.head? = some ⊥ ∧ l.getLast? = some ⊤}

theorem mem_hassePaths {l : List α} :
    l ∈ hassePaths α ↔ l.IsChain (· ⋖ ·) ∧ l.head? = some ⊥ ∧ l.getLast? = some ⊤ :=
  Iff.rfl

/-- **The vertices of a Hasse path form a maximal chain.** Let $\alpha$ be a bounded partially
ordered set and $(x_0, \dots, x_k)$ a directed path from $\bot$ to $\top$ in its Hasse diagram.
Then $\{x_0, \dots, x_k\}$ is a maximal chain of $\alpha$: any two of its elements are
comparable, and no element of $\alpha$ outside it is comparable with all of them. -/
theorem isMaxChain_of_mem_hassePaths {l : List α} (hl : l ∈ hassePaths α) :
    IsMaxChain (· ≤ ·) {x | x ∈ l} := by
  obtain ⟨hc, hb, ht⟩ := hl
  have hne : l ≠ [] := by
    rintro rfl
    simp at hb
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 :=
    ⟨l.length - 1, by have := length_pos_iff.2 hne; omega⟩
  have hrange : {x | x ∈ l} = Set.range fun i : Fin (n + 1) => l[i.1]'(by have := i.2; omega) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, _, rfl⟩
  rw [hrange]
  refine IsMaxChain.range_fin_of_covBy ?_ ?_ fun k => ?_
  · rw [head?_eq_getElem?, getElem?_eq_getElem (by omega)] at hb
    exact Option.some.inj hb
  · rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)] at ht
    simpa [hn] using Option.some.inj ht
  · exact (isChain_iff_getElem.1 hc k (by omega)).wcovBy

namespace Flag

variable [Finite α]

/-- **Every maximal chain is the vertex set of a Hasse path.** Let $\alpha$ be a finite bounded
partially ordered set and $s$ a maximal chain of $\alpha$. Then there is a directed path from
$\bot$ to $\top$ in the Hasse diagram of $\alpha$ whose vertices are exactly the elements of $s$
(its elements in increasing order). -/
theorem exists_mem_hassePaths (s : Flag α) : ∃ l ∈ hassePaths α, ∀ x, x ∈ l ↔ x ∈ s := by
  classical
  let : Fintype s := Fintype.ofFinite s
  obtain ⟨k, e, -⟩ : ∃ k, ∃ _ : Fin k ≃o s, True := ⟨_, Fintype.orderIsoFinOfCardEq s rfl, trivial⟩
  have hpos : 0 < k := (e.symm ⟨⊥, s.bot_mem⟩).pos
  have hbot : ((e ⟨0, hpos⟩ : s) : α) = ⊥ := by
    obtain ⟨j, hj⟩ := e.surjective ⟨⊥, s.bot_mem⟩
    have : e ⟨0, hpos⟩ ≤ e j := e.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    rw [hj] at this
    exact le_bot_iff.1 this
  have htop : ((e ⟨k - 1, by omega⟩ : s) : α) = ⊤ := by
    obtain ⟨j, hj⟩ := e.surjective ⟨⊤, s.top_mem⟩
    have : e j ≤ e ⟨k - 1, by omega⟩ := e.monotone (Fin.mk_le_mk.2 (by omega))
    rw [hj] at this
    exact top_le_iff.1 this
  have hne : (List.ofFn fun i => (e i : α)) ≠ [] := by
    simp only [ne_eq, ofFn_eq_nil_iff]
    omega
  refine ⟨List.ofFn fun i => (e i : α), ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · refine isChain_ofFn.2 fun i hi => Flag.coe_covBy_coe.2 ((apply_covBy_apply_iff e).2 ?_)
    exact Fin.covBy_iff.2 (Nat.covBy_iff_add_one_eq.2 rfl)
  · rw [head?_eq_some_head hne, head_ofFn, hbot]
  · rw [getLast?_eq_some_getLast hne, getLast_ofFn, htop]
  · simp only [mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact Subtype.mem _
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩

omit [Finite α] in
/-- **The maximal chain of a Hasse path.** Let $\alpha$ be a bounded partially ordered set and
$(x_0, \dots, x_k)$ a directed path from $\bot$ to $\top$ in its Hasse diagram. This is the
maximal chain $\{x_0, \dots, x_k\}$ of $\alpha$ formed by its vertices. -/
def ofHassePath (l : hassePaths α) : Flag α :=
  Flag.ofIsMaxChain {x | x ∈ l.1} (isMaxChain_of_mem_hassePaths l.2)

omit [Finite α] in
theorem mem_ofHassePath {l : hassePaths α} {x : α} : x ∈ ofHassePath l ↔ x ∈ l.1 :=
  Iff.rfl

theorem ofHassePath_bijective : Function.Bijective (ofHassePath (α := α)) := by
  refine ⟨fun l l' h => Subtype.ext ?_, fun s => ?_⟩
  · refine (pairwise_lt_of_isChain_covBy l.2.1).eq_of_mem_iff
      (pairwise_lt_of_isChain_covBy l'.2.1) fun x => ?_
    rw [← mem_ofHassePath, ← mem_ofHassePath, h]
  · obtain ⟨l, hl, hmem⟩ := exists_mem_hassePaths s
    exact ⟨⟨l, hl⟩, SetLike.ext fun x => mem_ofHassePath.trans (hmem x)⟩

/-- **Maximal chains are Hasse paths.** Let $\alpha$ be a finite bounded partially ordered set.
The maximal chains of $\alpha$ are in bijection with the directed paths from $\bot$ to $\top$ in
the Hasse diagram of $\alpha$ (`hassePaths`): a path $(x_0, \dots, x_k)$ corresponds to the
maximal chain $\{x_0, \dots, x_k\}$ of its vertices. -/
noncomputable def equivHassePaths : Flag α ≃ hassePaths α :=
  (Equiv.ofBijective _ ofHassePath_bijective).symm

theorem equivHassePaths_symm_apply (l : hassePaths α) :
    equivHassePaths.symm l = ofHassePath l := by
  simp [equivHassePaths]

theorem mem_equivHassePaths {s : Flag α} {x : α} : x ∈ (equivHassePaths s).1 ↔ x ∈ s := by
  conv_rhs => rw [← equivHassePaths.symm_apply_apply s]
  rw [equivHassePaths_symm_apply, mem_ofHassePath]

end Flag

end HassePaths

