/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.GraphicMatroid
public import CSLibExt.Algorithms.Lean.Greedy.GreedyMatroidCharacterization
public import CSLibExt.Algorithms.Lean.Greedy.HuffmanPrefixFree
public import CSLibExt.Algorithms.Lean.Greedy.IntervalScheduling
public import CSLibExt.Algorithms.Lean.Greedy.OfflineCaching

/-!
# Greedy algorithms: matroids and exchange arguments

This file lists the optimality theorems for the matroid greedy algorithm, Kruskal's algorithm,
earliest-finish interval scheduling, Huffman coding and furthest-in-future caching, with the
hypotheses each one takes; importing it imports all of them. It adds two results: the matroid
greedy theorem for integer weights that are nonnegative on the ground set, compared with every
independent set, and Huffman's theorem for the code that reads off each symbol's root-to-leaf path.

## Matroids

`Cslib.Algorithms.Lean.TimeM.matroidGreedy indep es` scans the list `es` and keeps an element when
the oracle `indep` accepts the kept set together with it. Let `M` be a matroid with
`hind : ∀ S, indep S = true ↔ M.Indep ↑S`, and `w : α → ℕ`.

* `matroidGreedy_indep hind es`: the result is independent and its elements occur in `es`.
* `matroidGreedy_isBase hind es hground`: the result is a base when
  `hground : ∀ x, x ∈ M.E ↔ x ∈ es`.
* `matroidGreedy_optimal hind w hsorted hI hIes`: with `hsorted : es.Pairwise fun a b => w b ≤ w a`,
  every finite independent set `I` whose elements occur in `es` (`hIes`) weighs at most the result.

`matroidGreedy_int_optimal` takes `hground`, `hsorted` and integer weights
that are nonnegative on `M.E` (`hw`), and compares the result with every finite
independent set. Its nonnegativity hypothesis cannot be dropped: with a negative
weight, the empty set can weigh more than the base that the scan returns.

The converse is in `CSLibExt.Algorithms.Lean.Greedy.GreedyMatroidCharacterization`. On a finite
type `α`, `IsIndepSystem indep` says that `indep` accepts the empty set and every subset of a set
it accepts, and `GreedyOptimal indep` that for every `w : α → ℕ` the scan of every duplicate-free
list of all of `α` in nonincreasing order of `w` weighs at least as much as every set that `indep`
accepts. From `hsys : IsIndepSystem indep` and `hopt : GreedyOptimal indep`,
`exists_matroid_of_greedyOptimal hsys hopt` gives a matroid on `α` with ground set `Set.univ` whose
finite independent sets are those that `indep` accepts, and `greedyOptimal_iff_exists_matroid hsys`
is the equivalence. The empty set is needed: the oracle that accepts no set satisfies the subset
condition and, vacuously, `GreedyOptimal`, and it is the independence test of no matroid.

Kruskal's algorithm is the scan on a graphic matroid (`Cslib.Algorithms.Lean.GraphicMatroid`). For
a simple graph `G` on a finite vertex type, `graphicMatroid G` has ground set `G.edgeSet` and the
forests of `G` as independent sets, and `forestOracle_iff` lets `forestOracle G` serve as `hind`;
`kruskal_isForest es`, `kruskal_optimal w hsorted hI hIes` and `kruskal_isBase hground` are the
three results above for this matroid.

## Interval scheduling

`Cslib.Algorithms.Lean.TimeM.intervalSchedule start finish xs` sorts the activities by finish time,
keeps the first, and then keeps each activity that starts no earlier than the last kept one
finishes. `IntervalCompatible start finish a b` is `finish a ≤ start b ∨ finish b ≤ start a`, so
activities that only touch are compatible. `intervalSchedule_correct start finish xs hproper`, with
`hproper : ∀ a ∈ xs, start a < finish a`, says that the result is a subpermutation of `xs` whose
entries are pairwise compatible, and that it is at least as long as every subpermutation of `xs`
whose entries are pairwise compatible. The hypothesis cannot be dropped: on the list of an activity
of zero duration at time `1` followed by the activity `[0, 1)`, the schedule keeps one activity,
while the two are compatible.

## Huffman coding

`Cslib.Algorithms.Lean.huffman input` returns a tree exactly when the list `input` of symbols and
natural-number weights is nonempty and its symbols are distinct (`huffman_isSome`,
`huffman_eq_none_iff`). A code `c : α → List Bool` is prefix-free on a set of symbols
(`MathlibExt.InformationTheory.IsPrefixFree`) when no codeword of one of them is a prefix of the
codeword of another. Let `hresult : huffman input = some tree`.

* `huffman_optimal hresult hcompetitor`, `huffman_encodedLength_optimal hresult hcompetitor`: every
  full tree whose weighted leaves are a permutation of `input` has weighted path length, and encoded
  length, at least that of `tree`.
* `huffman_optimal_prefixFree hresult hcode`: the weighted path length of `tree` is at most the sum
  of `w * (c a).length` over the pairs `(a, w)` of `input`, for every code `c` that is prefix-free
  on the symbols of `input`.
* `huffman_encodedLength_optimal_prefixFree hresult hcode hnonempty`: the same bound for the encoded
  length, which charges one bit to a lone symbol, for codes that give each symbol of positive weight
  a nonempty codeword.

`huffman_pathCode_optimal` states the prefix-free bound for the code that reads off each symbol's
root-to-leaf path in `tree` (`HuffmanTree.pathCode?`), and shows that this code is itself
prefix-free on the symbols of `input`.

## Offline caching

`Cslib.Algorithms.Lean.OfflineCaching.furthestInFuture capacity requests initialCache` evicts the
cached page whose next request is furthest in the future. It is compared with the traces of the
cache system `cacheLTS capacity`, whose steps keep the cached pages on a hit, load a page only on a
miss and evict a page only from a full cache. For an initial cache with distinct pages and at most
`capacity` of them (`hnodup`, `hcapacity`),
`furthestInFuture_misses_le capacity requests initialCache hnodup hcapacity events finalCache
hlegal hrequests` says that the manager has at most as many misses (`misses`) as every such trace
`events` (`hlegal`) that serves exactly `requests` (`hrequests`), and
`furthestInFuture_legal capacity requests initialCache hnodup hcapacity` that the manager's own
events form such a trace.

## Cost model

The results here state optimality, not running time. The objectives are the total weight of a set
(matroids), the number of activities (interval scheduling), the sum of `w * (c a).length` over the
input (Huffman coding; with frequencies as weights, it is the length of the encoded message, and
dividing it by the total weight gives the expected codeword length) and the number of misses
(offline caching). The charges of `matroidGreedy` and `intervalSchedule` are stated in
`matroidGreedy_time` and `intervalSchedule_time`.

## References

* J. Erickson, *Algorithms*, first edition, 2019, Chapter 4 (Greedy Algorithms), Section 4.4:
  Theorem 4.6 (every Huffman code is an optimal prefix-free binary code), page 168, with
  `cost(T) = ∑ f[i] · depth(i)`, page 169.
* J. Erickson, lecture note E, *Matroids*, 2018: nonnegative weights and the maximum-weight basis
  problem (page 2), Theorem E.1 (greedy returns a maximum-weight basis, page 3), Theorem E.2
  (for a subset system that is not a matroid, some weight function makes greedy fail) and the cycle
  matroid, where greedy is Kruskal's algorithm (page 4).
* MIT 6.046J Design and Analysis of Algorithms, Spring 2015, Lecture 1 notes, Interval Scheduling:
  requests with `s(i) < f(i)`, compatible when `f(i) ≤ s(j)` or `f(j) ≤ s(i)` (page 2), and
  Claim 2 (earliest finish time is optimal, page 3).
* D. D. Sleator and R. E. Tarjan, Amortized efficiency of list update and paging rules,
  *Communications of the ACM* 28(2), 1985, Section 4, page 207: longest forward distance (MIN)
  exactly minimizes the number of page faults; the paging rules compared there use demand paging.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.TimeM

/-- **Greedy returns a maximum-weight basis.** Let $M$ be a matroid on a type $\alpha$ with
ground set $E$, let $O$ be an oracle that accepts a finite set $A \subseteq \alpha$ exactly when
$A$ is independent in $M$, and let $w : \alpha \to \mathbb{Z}$ satisfy $w(x) \ge 0$ for every
$x \in E$. Let $L$ be a list in which an element of $\alpha$ occurs if and only if it lies in $E$,
in nonincreasing order of $w$ (whenever $a$ occurs before $b$ in $L$, $w(b) \le w(a)$), and let
$G$ be the set returned by the greedy algorithm with oracle $O$ on $L$. Then $G$ is a base of $M$,
and every finite independent set $I$ of $M$ satisfies $\sum_{x \in I} w(x) \le \sum_{x \in G} w(x)$.
-/
theorem matroidGreedy_int_optimal {α : Type u} [DecidableEq α] {M : Matroid α}
    {indep : Finset α → Bool} (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (w : α → ℤ)
    (hw : ∀ x ∈ M.E, 0 ≤ w x) {es : List α} (hground : ∀ x, x ∈ M.E ↔ x ∈ es)
    (hsorted : es.Pairwise fun a b => w b ≤ w a) :
    M.IsBase ↑(matroidGreedy indep es).ret ∧
      ∀ I : Finset α, M.Indep ↑I → ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x := by
  refine ⟨matroidGreedy_isBase hind es hground, fun I hI => ?_⟩
  have hIsub : ↑I ⊆ M.E := hI.subset_ground
  have hIes : ∀ x ∈ I, x ∈ es := fun x hx => (hground x).1 (hIsub (Finset.mem_coe.2 hx))
  have hGmem : ∀ x ∈ (matroidGreedy indep es).ret, x ∈ M.E :=
    fun x hx => (hground x).2 ((matroidGreedy_indep hind es).2 x hx)
  have hmono : ∀ {a b : α}, a ∈ es → b ∈ es → w b ≤ w a → (w b).toNat ≤ (w a).toNat := by
    intro a b ha hb h
    have hb0 : 0 ≤ w b := hw b ((hground b).2 hb)
    have ha0 : 0 ≤ w a := hw a ((hground a).2 ha)
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg ha0]
    exact h
  have hsorted' : es.Pairwise fun a b => (w b).toNat ≤ (w a).toNat :=
    hsorted.imp_of_mem (fun ha hb h => hmono ha hb h)
  have hopt :=
    matroidGreedy_optimal hind (fun x => (w x).toNat) hsorted' hI hIes
  have hIcast : ((∑ x ∈ I, (w x).toNat : ℕ) : ℤ) = ∑ x ∈ I, w x := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    exact Int.toNat_of_nonneg (hw x (hIsub (Finset.mem_coe.2 hx)))
  have hGcast : ((∑ x ∈ (matroidGreedy indep es).ret, (w x).toNat : ℕ) : ℤ) =
      ∑ x ∈ (matroidGreedy indep es).ret, w x := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    exact Int.toNat_of_nonneg (hw x (hGmem x hx))
  rw [← hIcast, ← hGcast]
  exact_mod_cast hopt

end Cslib.Algorithms.Lean.TimeM

namespace Cslib.Algorithms.Lean

private theorem pathCode?_not_prefix_of_ne {α : Type u} [DecidableEq α]
    (tree : HuffmanTree α) : ∀ {s₁ s₂ : α} {c₁ c₂ : List Bool},
      tree.pathCode? s₁ = some c₁ → tree.pathCode? s₂ = some c₂ →
        s₁ ≠ s₂ → ¬ c₁ <+: c₂ := by
  induction tree with
  | leaf symbol _ =>
      intro s₁ s₂ c₁ c₂ h₁ h₂ hne
      by_cases heq₁ : s₁ = symbol
      · by_cases heq₂ : s₂ = symbol
        · subst heq₁
          subst heq₂
          exact absurd rfl hne
        · simp [HuffmanTree.pathCode?, heq₂] at h₂
      · simp [HuffmanTree.pathCode?, heq₁] at h₁
  | fork left right ihl ihr =>
      intro s₁ s₂ c₁ c₂ h₁ h₂ hne
      simp only [HuffmanTree.pathCode?] at h₁ h₂
      cases hl₁ : left.pathCode? s₁ with
      | some b₁ =>
          simp only [hl₁] at h₁
          cases hl₂ : left.pathCode? s₂ with
          | some b₂ =>
              simp only [hl₂] at h₂
              simp only [Option.some.injEq] at h₁ h₂
              subst h₁
              subst h₂
              intro hpre
              exact ihl hl₁ hl₂ hne ((List.prefix_cons_inj false).mp hpre)
          | none =>
              simp only [hl₂] at h₂
              cases hr₂ : right.pathCode? s₂ with
              | none => simp [hr₂] at h₂
              | some b₂ =>
                  simp only [hr₂, Option.map_some] at h₂
                  simp only [Option.some.injEq] at h₁ h₂
                  subst h₁
                  subst h₂
                  intro hpre
                  rcases hpre with ⟨t, ht⟩
                  simp at ht
      | none =>
          simp only [hl₁] at h₁
          cases hr₁ : right.pathCode? s₁ with
          | none => simp [hr₁] at h₁
          | some b₁ =>
              simp only [hr₁, Option.map_some] at h₁
              cases hl₂ : left.pathCode? s₂ with
              | some b₂ =>
                  simp only [hl₂] at h₂
                  simp only [Option.some.injEq] at h₁ h₂
                  subst h₁
                  subst h₂
                  intro hpre
                  rcases hpre with ⟨t, ht⟩
                  simp at ht
              | none =>
                  simp only [hl₂] at h₂
                  cases hr₂ : right.pathCode? s₂ with
                  | none => simp [hr₂] at h₂
                  | some b₂ =>
                      simp only [hr₂, Option.map_some] at h₂
                      simp only [Option.some.injEq] at h₁ h₂
                      subst h₁
                      subst h₂
                      intro hpre
                      exact ihr hr₁ hr₂ hne
                        ((List.prefix_cons_inj true).mp hpre)

/-- **Huffman codes are optimal prefix-free codes.** Let $L$ be a list of symbol–weight pairs with
natural-number weights, over a symbol type with decidable equality, and suppose Huffman's
algorithm returns the tree $T$ on $L$. For a symbol $a$, let $c_T(a)$ be the root-to-leaf path of
$a$ in $T$, with false for a left edge and true for a right edge (the empty word if $a$ labels no
leaf), so that the lone symbol of a one-leaf tree gets the empty word. Then $c_T$ is prefix-free on
the symbols of $L$, and every binary code $c$ that is prefix-free on the symbols of $L$ satisfies
$\sum_{(a, w) \in L} w \, |c_T(a)| \le \sum_{(a, w) \in L} w \, |c(a)|$. -/
theorem huffman_pathCode_optimal {α : Type u} [DecidableEq α] {input : List (α × ℕ)}
    {tree : HuffmanTree α} (hresult : huffman input = some tree) :
    MathlibExt.InformationTheory.IsPrefixFree
        (fun a : {a // a ∈ input.map Prod.fst} => (tree.pathCode? a.1).getD []) ∧
      ∀ code : α → List Bool,
        MathlibExt.InformationTheory.IsPrefixFree
            (fun a : {a // a ∈ input.map Prod.fst} => code a.1) →
          (input.map fun pair => pair.2 * ((tree.pathCode? pair.1).getD []).length).sum ≤
            (input.map fun pair => pair.2 * (code pair.1).length).sum := by
  have hperm : tree.weightedLeaves.Perm input :=
    huffman_weightedLeaves_perm hresult
  have hnd : (input.map Prod.fst).Nodup := by
    by_contra hdup
    have hnone := huffman_eq_none_iff.mpr (Or.inr hdup)
    rw [hresult] at hnone
    cases hnone
  have hmem : ∀ a : {a // a ∈ input.map Prod.fst}, a.1 ∈ tree.symbols := by
    intro a
    exact (hperm.map Prod.fst).symm.mem_iff.mp a.2
  have hsome : ∀ a : {a // a ∈ input.map Prod.fst},
      ∃ c, tree.pathCode? a.1 = some c := by
    intro a
    have hnn : tree.pathCode? a.1 ≠ none := fun h =>
      (HuffmanTree.pathCode?_eq_none_iff.mp h) (hmem a)
    exact Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hnn)
  refine ⟨?_, ?_⟩
  · intro a₁ a₂ hne hpre
    obtain ⟨c₁, hc₁⟩ := hsome a₁
    obtain ⟨c₂, hc₂⟩ := hsome a₂
    have e₁ : (tree.pathCode? a₁.1).getD [] = c₁ := by
      rw [hc₁, Option.getD_some]
    have e₂ : (tree.pathCode? a₂.1).getD [] = c₂ := by
      rw [hc₂, Option.getD_some]
    simp only [e₁, e₂] at hpre
    exact pathCode?_not_prefix_of_ne tree hc₁ hc₂
      (fun h => hne (Subtype.ext h)) hpre
  · intro code hcode
    have hopt := huffman_optimal_prefixFree hresult hcode
    have hsym : tree.symbols.Nodup := hnd.perm (hperm.map Prod.fst).symm
    have hwl := HuffmanTree.weightedPathLength_eq_sum_pathLengths hsym
    have hget : ∀ o : Option (List Bool),
        (o.map List.length).getD 0 = (o.getD []).length := by
      intro o
      cases o <;> rfl
    have hcongr : (tree.weightedLeaves.map
        fun x => x.2 * (((tree.pathCode? x.1).map List.length).getD 0)).sum =
        (tree.weightedLeaves.map
        fun x => x.2 * (((tree.pathCode? x.1).getD []).length)).sum := by
      congr 1
      apply List.map_congr_left
      intro x _
      rw [hget]
    calc (input.map fun pair => pair.2 * ((tree.pathCode? pair.1).getD []).length).sum
        = (tree.weightedLeaves.map
          fun x => x.2 * ((tree.pathCode? x.1).getD []).length).sum :=
          (hperm.symm.map _).sum_eq
      _ = (tree.weightedLeaves.map
          fun x => x.2 * (((tree.pathCode? x.1).map List.length).getD 0)).sum :=
          hcongr.symm
      _ = tree.weightedPathLength := hwl
      _ ≤ (input.map fun pair => pair.2 * (code pair.1).length).sum := hopt

end Cslib.Algorithms.Lean
