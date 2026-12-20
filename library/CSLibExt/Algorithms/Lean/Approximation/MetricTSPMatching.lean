/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSP
public import MathlibExt.Combinatorics.Matching.GaleShapley
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Rotate

/-!
# A minimum perfect matching on an even set costs at most half a closed walk

The matching bound in the analysis of Christofides' heuristic for the metric traveling
salesperson problem. Let `d` be a cost function that is symmetric and satisfies the triangle
inequality, let `τ` be a closed walk, given as a list of vertices in which repetitions are
allowed and costed by `tourCost`, and let `O` be a finite set with an even number of elements,
each of which `τ` visits. Shortcutting `τ` to one visit of each element of `O` gives a cycle
through `O` that costs no more than `τ`. Its edges, taken alternately, form two perfect
matchings on `O` whose weights add up to the cost of the cycle, so a minimum-weight perfect
matching on `O` costs at most half of `τ`.

A perfect matching on `O` (`PerfectMatchingOn`) is given with each of its pairs written with a
first and a second entry: a subset `A ⊆ O` of first entries and a perfect matching between `A`
and `O \ A`, in the sense of `MathlibExt.Combinatorics.Matching.GaleShapley.PerfectMatching`.

## Main results

* `two_nsmul_weight_le_tourCost`: for a closed walk `τ` visiting every vertex, every
  minimum-weight perfect matching `M` on a set `O` with an even number of elements satisfies
  `2 • M.weight d ≤ tourCost d τ`.
* `two_nsmul_weight_le_tourCost_of_subset`: the same bound when `τ` visits every element of `O`.
* `PerfectMatchingOn.exists_forall_weight_le`: a minimum-weight perfect matching on a set with an
  even number of elements exists.

## References

* N. Christofides, *Worst-Case Analysis of a New Heuristic for the Travelling Salesman
  Problem*, technical report 388, Graduate School of Industrial Administration, Carnegie-Mellon
  University, 1976.
* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 2.4, proof of Theorem 2.13.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MetricTSP

open MathlibExt.Combinatorics.Matching.GaleShapley (PerfectMatching)

variable {V : Type*} {R : Type*}

/-! ### Closed walks -/

section ClosedWalk

variable [AddCommMonoid R]

theorem tourCost_rotate_one (d : V → V → R) (l : List V) :
    tourCost d (l.rotate 1) = tourCost d l := by
  match l with
  | [] => rfl
  | [_] => simp
  | a :: b :: s =>
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, tourCost, pathFrom]
      rw [pathFrom_append]
      simp [pathFrom, add_comm]

theorem tourCost_rotate (d : V → V → R) (l : List V) (n : ℕ) :
    tourCost d (l.rotate n) = tourCost d l := by
  induction n with
  | zero => simp
  | succ n ih => rw [← List.rotate_rotate, tourCost_rotate_one, ih]

variable [LinearOrder R] [IsOrderedAddMonoid R] {d : V → V → R}

theorem pathFrom_le_add_of_ne_nil (htri : ∀ x y z, d x z ≤ d x y + d y z) (q p : V)
    {L : List V} (hL : L ≠ []) : pathFrom d q L ≤ d q p + pathFrom d p L := by
  match L, hL with
  | y :: L, _ =>
      simp only [pathFrom, ← add_assoc]
      exact add_le_add_left (htri q p y) _

theorem pathFrom_append_singleton_le_of_sublist (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {l₁ l₂ : List V} (h : l₁.Sublist l₂) (x z : V) :
    pathFrom d x (l₁ ++ [z]) ≤ pathFrom d x (l₂ ++ [z]) := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | cons a _ ih =>
      calc pathFrom d x (_ ++ [z]) ≤ d x a + pathFrom d a (_ ++ [z]) :=
            pathFrom_le_add_of_ne_nil htri x a (by simp)
        _ ≤ d x a + pathFrom d a (_ ++ [z]) := add_le_add_right (ih a) _
  | cons_cons a _ ih => exact add_le_add_right (ih a) _

theorem pathFrom_nonneg (hd : ∀ x y, 0 ≤ d x y) (x : V) (l : List V) : 0 ≤ pathFrom d x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons y l ih => exact add_nonneg (hd x y) (ih y)

theorem tourCost_nonneg (hd : ∀ x y, 0 ≤ d x y) (l : List V) : 0 ≤ tourCost d l := by
  cases l with
  | nil => exact le_rfl
  | cons h t => exact pathFrom_nonneg hd h _

theorem tourCost_le_tourCost_of_sublist (hd : ∀ x y, 0 ≤ d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {l₁ l₂ : List V} (h : l₁.Sublist l₂) :
    tourCost d l₁ ≤ tourCost d l₂ := by
  cases l₁ with
  | nil => exact tourCost_nonneg hd l₂
  | cons b s =>
      obtain ⟨r₁, r₂, rfl, hb, hs⟩ := List.cons_sublist_iff.1 h
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hb
      have hrot : ((p ++ b :: q) ++ r₂).rotate p.length = b :: (q ++ r₂ ++ p) := by
        rw [List.append_assoc, List.rotate_append_length_eq]
        simp
      rw [← tourCost_rotate d ((p ++ b :: q) ++ r₂) p.length, hrot]
      exact pathFrom_append_singleton_le_of_sublist htri
        ((hs.trans (List.sublist_append_right q r₂)).trans (List.sublist_append_left _ p)) b b

end ClosedWalk

theorem nonneg_of_symm_of_triangle [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {d : V → V → R} (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (x y : V) : 0 ≤ d x y := by
  have h₁ : 0 ≤ d x x := (le_add_iff_nonneg_left (d x y)).1 (htri x x y)
  have h₂ : d x x ≤ d x y + d x y := by simpa [hsymm y x] using htri x y x
  by_contra hneg
  exact (h₁.trans h₂).not_gt (add_neg (not_le.1 hneg) (not_le.1 hneg))

/-! ### Pairing consecutive entries of a list -/

/-- The pairs `(l₀, l₁), (l₂, l₃), …` of consecutive entries of a list `l`, leaving out a last
unpaired entry. -/
private def pairsOf : List V → List (V × V)
  | x :: y :: l => (x, y) :: pairsOf l
  | _ => []

private theorem pairsOf_perm : ∀ l : List V, Even l.length →
    ((pairsOf l).map Prod.fst ++ (pairsOf l).map Prod.snd).Perm l
  | [], _ => by simp [pairsOf]
  | [_], h => by simp at h
  | x :: y :: l, h => by
      have ih := pairsOf_perm l (by simpa [Nat.even_add_one, parity_simps] using h)
      simp only [pairsOf, List.map_cons, List.cons_append]
      exact List.Perm.cons x (List.perm_middle.trans (List.Perm.cons y ih))

section AltCost

variable [AddCommMonoid R]

/-- The total cost `d l₀ l₁ + d l₂ l₃ + ⋯` of the pairs of consecutive entries of a list. -/
private def altCost (d : V → V → R) (l : List V) : R :=
  ((pairsOf l).map fun p => d p.1 p.2).sum

private theorem altCost_cons_cons (d : V → V → R) (x y : V) (l : List V) :
    altCost d (x :: y :: l) = d x y + altCost d l := by
  simp [altCost, pairsOf]

private theorem pathFrom_eq_altCost_add (d : V → V → R) (x : V) (l : List V) :
    pathFrom d x l = altCost d (x :: l) + altCost d l := by
  induction l generalizing x with
  | nil => simp [pathFrom, altCost, pairsOf]
  | cons y l ih =>
      rw [pathFrom, ih y, altCost_cons_cons]
      abel

private theorem altCost_append_singleton (d : V → V → R) (z : V) :
    ∀ l : List V, Even l.length → altCost d (l ++ [z]) = altCost d l
  | [], _ => by simp [altCost, pairsOf]
  | [_], h => by simp at h
  | x :: y :: l, h => by
      rw [List.cons_append, List.cons_append, altCost_cons_cons, altCost_cons_cons,
        altCost_append_singleton d z l (by simpa [Nat.even_add_one, parity_simps] using h)]

/-- The cost of a closed walk of even length is the total cost of its edges in odd position
plus that of its edges in even position. -/
private theorem tourCost_eq_altCost_add (d : V → V → R) {l : List V} (h : Even l.length) :
    tourCost d l = altCost d l + altCost d (l.rotate 1) := by
  match l, h with
  | [], _ => simp [tourCost, altCost, pairsOf]
  | c :: t, h =>
      rw [tourCost, pathFrom_eq_altCost_add, ← List.cons_append, altCost_append_singleton d c _ h,
        List.rotate_cons_succ, List.rotate_zero]

end AltCost

/-- **Perfect matching on a finite set.** Let $O$ be a finite subset of a set $V$. A perfect
matching on $O$, with each of its pairs written with a first and a second entry, consists of a
subset $A \subseteq O$, the set of first entries, and a perfect matching $\mu$ between $A$ and
$O \setminus A$, that is, a bijection $\mu \colon A \to O \setminus A$. It pairs each $a \in A$
with $\mu(a)$, so that its pairs $\{a, \mu(a)\}$, for $a \in A$, contain each element of $O$
exactly once. -/
structure PerfectMatchingOn [DecidableEq V] (O : Finset V) where
  /-- The first entries of the pairs. -/
  firsts : Finset V
  /-- The first entries lie in `O`. -/
  firsts_subset : firsts ⊆ O
  /-- The bijection from the first entries onto the other elements of `O`. -/
  pairing : PerfectMatching firsts ↥(O \ firsts)

namespace PerfectMatchingOn

variable [DecidableEq V] {O : Finset V}

/-- **Weight of a perfect matching on a finite set.** Let $d$ be a cost function on a set $V$,
with values in an additive commutative monoid, and let $M$ be a perfect matching on a finite set
$O \subseteq V$, with set of first entries $A \subseteq O$ and bijection
$\mu \colon A \to O \setminus A$. The weight of $M$ is $\sum_{a \in A} d(a, \mu(a))$, the total
cost of its pairs, the pair of $a$ and $\mu(a)$ costing $d(a, \mu(a))$. -/
def weight [AddCommMonoid R] (d : V → V → R) (M : PerfectMatchingOn O) : R :=
  ∑ a : M.firsts, d a (M.pairing a)

/-- Perfect matchings on `O` as pairs of a subset of `O` and a bijection onto the rest of `O`. -/
private def equivSigma :
    PerfectMatchingOn O ≃ Σ A : O.powerset, PerfectMatching ↥(A : Finset V) ↥(O \ A) where
  toFun M := ⟨⟨M.firsts, Finset.mem_powerset.2 M.firsts_subset⟩, M.pairing⟩
  invFun p := ⟨p.1, Finset.mem_powerset.1 p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (PerfectMatchingOn O) :=
  Finite.of_equiv _ equivSigma.symm

/-- The bijection from the entries of a list `l` in even position onto those in odd position
that maps `l₀` to `l₁`, `l₂` to `l₃`, and so on, as a perfect matching between its entries in even
position and the other elements of `O`, when `l` has even length and lists each element of `O`
exactly once. -/
private def ofListPairing (l : List V) (hl : l.Nodup) (hO : ∀ x, x ∈ l ↔ x ∈ O)
    (he : Even l.length) :
    PerfectMatching ↥((pairsOf l).map Prod.fst).toFinset
      ↥(O \ ((pairsOf l).map Prod.fst).toFinset) :=
  have hperm := pairsOf_perm l he
  have hnd := List.nodup_append.1 (hperm.nodup_iff.2 hl)
  have hmem : ∀ x,
      x ∈ (pairsOf l).map Prod.snd ↔ x ∈ O \ ((pairsOf l).map Prod.fst).toFinset := by
    intro x
    rw [Finset.mem_sdiff, List.mem_toFinset, ← hO, ← hperm.mem_iff, List.mem_append]
    exact ⟨fun hx => ⟨Or.inr hx, fun hx' => hnd.2.2 x hx' x hx rfl⟩,
      fun hx => hx.1.resolve_left hx.2⟩
  (Equiv.subtypeEquivRight fun _ => List.mem_toFinset).trans <|
    (List.Nodup.getEquiv _ hnd.1).symm.trans <|
      (finCongr (by simp)).trans <|
        (List.Nodup.getEquiv _ hnd.2.1).trans (Equiv.subtypeEquivRight hmem)

/-- The perfect matching on `O` that pairs consecutive entries `l₀` with `l₁`, `l₂` with `l₃`,
and so on, of a list `l` of even length that lists each element of `O` exactly once. -/
private def ofList (l : List V) (hl : l.Nodup) (hO : ∀ x, x ∈ l ↔ x ∈ O)
    (he : Even l.length) : PerfectMatchingOn O where
  firsts := ((pairsOf l).map Prod.fst).toFinset
  firsts_subset x hx :=
    (hO x).1 ((pairsOf_perm l he).subset (List.mem_append_left _ (List.mem_toFinset.1 hx)))
  pairing := ofListPairing l hl hO he

private theorem weight_ofList [AddCommMonoid R] (d : V → V → R) (l : List V) (hl : l.Nodup)
    (hO : ∀ x, x ∈ l ↔ x ∈ O) (he : Even l.length) :
    (ofList l hl hO he).weight d = altCost d l := by
  have hnd := List.nodup_append.1 ((pairsOf_perm l he).nodup_iff.2 hl)
  change ∑ a : ↥((pairsOf l).map Prod.fst).toFinset, d a (ofListPairing l hl hO he a) = _
  rw [altCost, ← Fin.sum_univ_getElem]
  symm
  refine Fintype.sum_equiv ((finCongr (by simp)).trans ((List.Nodup.getEquiv _ hnd.1).trans
    (Equiv.subtypeEquivRight fun _ => List.mem_toFinset).symm)) _ _ (fun i => ?_)
  simp only [ofListPairing, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    Equiv.subtypeEquivRight_apply_coe, Equiv.subtypeEquivRight_symm_apply_coe,
    List.Nodup.getEquiv_apply_coe, finCongr_apply, List.get_eq_getElem, List.getElem_map,
    Fin.val_cast]

theorem nonempty_of_even (hO : Even O.card) : Nonempty (PerfectMatchingOn O) :=
  ⟨ofList O.toList O.nodup_toList (fun _ => Finset.mem_toList) (by rwa [Finset.length_toList])⟩

-- A minimum-weight perfect matching exists on a finite set with an even number of elements.
theorem exists_forall_weight_le [AddCommMonoid R] [LinearOrder R] (d : V → V → R)
    (hO : Even O.card) :
    ∃ M : PerfectMatchingOn O, ∀ M' : PerfectMatchingOn O, M.weight d ≤ M'.weight d :=
  haveI := nonempty_of_even hO
  Finite.exists_min _

end PerfectMatchingOn

section Bound

variable [DecidableEq V] [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
  {d : V → V → R}

-- The matching bound for a closed walk that visits every element of `O`.
theorem two_nsmul_weight_le_tourCost_of_subset (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {τ : List V} {O : Finset V}
    (hτ : ∀ v ∈ O, v ∈ τ) (hO : Even O.card) (M : PerfectMatchingOn O)
    (hM : ∀ M' : PerfectMatchingOn O, M.weight d ≤ M'.weight d) :
    2 • M.weight d ≤ tourCost d τ := by
  set C := (τ.filter (· ∈ O)).dedup with hC
  have hCsub : C.Sublist τ := (List.dedup_sublist _).trans List.filter_sublist
  have hCnd : C.Nodup := List.nodup_dedup _
  have hCmem : ∀ x, x ∈ C ↔ x ∈ O := fun x => by
    simp only [hC, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hτ x h, h⟩⟩
  have hClen : C.length = O.card := by
    rw [← List.toFinset_card_of_nodup hCnd]
    congr 1
    ext x
    simp [hCmem]
  have hCeven : Even C.length := hClen ▸ hO
  have hd := nonneg_of_symm_of_triangle hsymm htri
  calc 2 • M.weight d = M.weight d + M.weight d := two_nsmul _
    _ ≤ (PerfectMatchingOn.ofList C hCnd hCmem hCeven).weight d +
        (PerfectMatchingOn.ofList (C.rotate 1) (List.nodup_rotate.2 hCnd)
          (fun x => List.mem_rotate.trans (hCmem x)) (by rwa [List.length_rotate])).weight d :=
        add_le_add (hM _) (hM _)
    _ = tourCost d C := by
        rw [PerfectMatchingOn.weight_ofList, PerfectMatchingOn.weight_ofList,
          tourCost_eq_altCost_add d hCeven]
    _ ≤ tourCost d τ := tourCost_le_tourCost_of_sublist hd htri hCsub

/-- **A minimum-weight perfect matching on an even set costs at most half a closed walk.** Let
$d$ be a cost function on a set $V$ of vertices, with values in a linearly ordered cancellative
additive commutative monoid (such as $\mathbb{R}$), that is symmetric, $d(x, y) = d(y, x)$, and
satisfies the triangle inequality $d(x, z) \le d(x, y) + d(y, z)$, for all vertices $x$, $y$,
$z$. Let $\tau = (\tau_0, \dots, \tau_{k-1})$ be a closed walk visiting every vertex: a list of
vertices, repetitions allowed, in which every vertex occurs, of cost
$d(\tau) = \sum_{i=1}^{k-1} d(\tau_{i-1}, \tau_i) + d(\tau_{k-1}, \tau_0)$, and $0$ when the
list is empty. Let $O$ be a finite set of vertices with an even number of elements. Let $M$ be a
perfect matching on $O$, given by a set $A \subseteq O$ of first entries and a bijection
$\mu \colon A \to O \setminus A$, with weight $d(M) = \sum_{a \in A} d(a, \mu(a))$, and suppose
that $d(M) \le d(M')$ for every perfect matching $M'$ on $O$. Then $2\,d(M) \le d(\tau)$.

Source: N. Christofides, technical report 388, Carnegie-Mellon University, 1976; D. P.
Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, 2011, Section 2.4, proof
of Theorem 2.13. -/
theorem two_nsmul_weight_le_tourCost (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {τ : List V} (hτ : ∀ v, v ∈ τ) {O : Finset V}
    (hO : Even O.card) (M : PerfectMatchingOn O)
    (hM : ∀ M' : PerfectMatchingOn O, M.weight d ≤ M'.weight d) :
    2 • M.weight d ≤ tourCost d τ :=
  two_nsmul_weight_le_tourCost_of_subset hsymm htri (fun v _ => hτ v) hO M hM

end Bound

end Cslib.Algorithms.Lean.MetricTSP
