/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Data.Set.Card

/-!
# Hypercube Turán extremal number for `Q_n`

Scope: this file defines the `n`-dimensional hypercube `Q_n` as a Mathlib
`SimpleGraph` on `Fin n → Bool` and defines `ex(Q_n, H)` as the maximum edge
count over `H`-free `SimpleGraph.Subgraph`s, including non-spanning ones.
It proves the adjacency characterization, the lower bound into the maximum,
the upper bound by the edges of `Q_n`, attainment under nonemptiness, and the
`Q_0` boundary value.

The four parity classes of cube edges are hexagon-free. A simple hexagon uses
exactly three flip directions. If the two edges in its middle direction have the
same parity label, their endpoints agree off that coordinate, so they are the
same edge. A largest class has at least a quarter of the cube's edges, disproving
Erdős Problem 666.

## References

* Marko Pejić, *On the Turán Density of C10 in the Hypercube*, arXiv:2608.12237v2
  (defining text, lines 122–123; subgraph and `H`-free conventions, lines 136–140).
* A. E. Brouwer, I. J. Dejter, and C. Thomassen, *Highly Symmetric Subgraphs of Hypercubes*,
  Journal of Algebraic Combinatorics 2 (1993), 25–29, §3, p. 28.
* F. R. K. Chung, *Subgraphs of a hypercube containing no small even cycles*,
  Journal of Graph Theory 16 (1992), 273–286, independent resolution.
* A separate formalization of the four-color proof by Aristotle and Boris Alexeev appears in
  Lean Proofs, https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos666.lean.

Source: T. F. Bloom, Erdős Problems, Problem #666, https://www.erdosproblems.com/666 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006975 (`EP-666`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose]
public section

namespace SimpleGraph

/-- **Hypercube graph.** For a natural number $n$, the $n$-dimensional hypercube $Q_n$ is the
simple graph whose vertices are the functions from $\{0, \dots, n-1\}$ to the Booleans
$\{\mathrm{true}, \mathrm{false}\}$, with an edge between two vertices exactly when they differ
in exactly one coordinate. -/
def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel (fun x y => ∃! i, x i ≠ y i)

/-- **Adjacency in the hypercube.** For every natural number $n$ and all vertices $x, y$ of the
$n$-dimensional hypercube $Q_n$ (functions from $\{0, \dots, n-1\}$ to the Booleans), $x$ and
$y$ are adjacent in $Q_n$ if and only if there is exactly one coordinate $i$ with
$x_i \ne y_i$. -/
@[simp]
theorem hypercubeGraph_adj (n : ℕ) (x y : Fin n → Bool) :
    (hypercubeGraph n).Adj x y ↔ ∃! i, x i ≠ y i := by
  unfold hypercubeGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · obtain ⟨i, hi, huniq⟩ := h
      exact ⟨i, Ne.symm hi, fun j hj => huniq j (Ne.symm hj)⟩
  · intro h
    have hne : x ≠ y := by
      obtain ⟨i, hi, _⟩ := h
      exact fun heq => hi (congrFun heq i)
    exact ⟨hne, Or.inl h⟩

/-- **No two vertices of the zero-dimensional hypercube are adjacent.** For all vertices $x, y$
of the $0$-dimensional hypercube $Q_0$, $x$ and $y$ are not adjacent in $Q_0$.

Any two vertices agree on all (zero) coordinates. -/
theorem hypercubeGraph_zero_not_adj (x y : Fin 0 → Bool) :
    ¬ (hypercubeGraph 0).Adj x y := by
  rw [hypercubeGraph_adj]
  rintro ⟨i, _, _⟩
  exact Fin.elim0 i

/-- **An edge of the one-dimensional hypercube.** In the $1$-dimensional hypercube $Q_1$, the
constant vertex $\mathrm{true}$ and the constant vertex $\mathrm{false}$ are adjacent. -/
theorem hypercubeGraph_one_adj :
    (hypercubeGraph 1).Adj (fun _ => true) (fun _ => false) := by
  rw [hypercubeGraph_adj]
  exact ⟨0, by simp, fun j _ => Subsingleton.elim j 0⟩

/-- **The zero-dimensional hypercube has no edges.** The edge set of the $0$-dimensional
hypercube $Q_0$ is empty. -/
theorem hypercubeGraph_zero_edgeSet : (hypercubeGraph 0).edgeSet = ∅ := by
  rw [SimpleGraph.edgeSet_eq_empty]
  ext x y
  constructor
  · exact hypercubeGraph_zero_not_adj x y
  · intro h
    simp at h

/-- **Subgraphs of the hypercube have at most as many edges.** For every natural number $n$,
every subgraph of the $n$-dimensional hypercube $Q_n$ has at most as many edges as $Q_n$. -/
theorem hypercubeGraph_subgraph_edgeSet_ncard_le (n : ℕ)
    (S : Subgraph (hypercubeGraph n)) :
    S.edgeSet.ncard ≤ (hypercubeGraph n).edgeSet.ncard :=
  Set.ncard_le_ncard S.edgeSet_subset (Set.toFinite _)

/-- **Hypercube Turán number.** For a natural number $n$ and a simple graph $H$, let $Q_n$ be the
$n$-dimensional hypercube. The hypercube Turán number $\mathrm{ex}(Q_n, H)$ is the largest number
of edges of a subgraph (not necessarily spanning) of $Q_n$ that contains no copy of $H$, that is,
no subgraph isomorphic to $H$; it is $0$ when no such subgraph exists. -/
noncomputable def hypercubeTuranNumber (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ := by
  classical
  exact Finset.sup
    ((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
      (fun m => ∃ S : Subgraph (hypercubeGraph n), H.Free S.coe ∧ S.edgeSet.ncard = m))
    id

/-- **The hypercube Turán number bounds every free subgraph.** For every natural number $n$ and
every simple graph $H$, let $Q_n$ be the $n$-dimensional hypercube and let $\mathrm{ex}(Q_n, H)$
be the hypercube Turán number of $H$ in $Q_n$. If $S$ is a subgraph of $Q_n$ that contains no
copy of $H$, then $S$ has at most $\mathrm{ex}(Q_n, H)$ edges. -/
theorem le_hypercubeTuranNumber (n : ℕ) {W : Type*} {H : SimpleGraph W}
    (S : Subgraph (hypercubeGraph n)) (hfree : H.Free S.coe) :
    S.edgeSet.ncard ≤ hypercubeTuranNumber n H := by
  classical
  unfold hypercubeTuranNumber
  have hmem : S.edgeSet.ncard ∈
      ((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
        (fun m => ∃ S : Subgraph (hypercubeGraph n), H.Free S.coe ∧ S.edgeSet.ncard = m)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hypercubeGraph_subgraph_edgeSet_ncard_le n S), S, hfree, rfl⟩
  have h := Finset.le_sup hmem (f := id)
  simpa using h

/-- **Upper bound for the hypercube Turán number.** For every natural number $n$ and every
simple graph $H$, writing $Q_n$ for the $n$-dimensional hypercube, the hypercube Turán number
$\mathrm{ex}(Q_n, H)$ is at most the number of edges of $Q_n$. -/
theorem hypercubeTuranNumber_le_edgeSet_ncard (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    hypercubeTuranNumber n H ≤ (hypercubeGraph n).edgeSet.ncard := by
  classical
  unfold hypercubeTuranNumber
  apply Finset.sup_le
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨_, S, _, rfl⟩ := hm
  simpa using hypercubeGraph_subgraph_edgeSet_ncard_le n S

/-- **Attainment of the hypercube Turán number.** Let $n$ be a natural number, $H$ a simple
graph, $Q_n$ the $n$-dimensional hypercube, and $\mathrm{ex}(Q_n, H)$ the hypercube Turán number.
If $Q_n$ has at least one subgraph (not necessarily spanning) that contains no copy of $H$, then
some subgraph $S$ of $Q_n$ contains no copy of $H$ and has exactly $\mathrm{ex}(Q_n, H)$ edges. -/
theorem exists_attains_hypercubeTuranNumber (n : ℕ) {W : Type*} {H : SimpleGraph W}
    (hne : ∃ S : Subgraph (hypercubeGraph n), H.Free S.coe) :
    ∃ S : Subgraph (hypercubeGraph n),
      H.Free S.coe ∧ S.edgeSet.ncard = hypercubeTuranNumber n H := by
  classical
  obtain ⟨S₀, hfree₀⟩ := hne
  have hmem₀ : S₀.edgeSet.ncard ∈
      ((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
        (fun m => ∃ S : Subgraph (hypercubeGraph n),
          H.Free S.coe ∧ S.edgeSet.ncard = m)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hypercubeGraph_subgraph_edgeSet_ncard_le n S₀), S₀, hfree₀, rfl⟩
  have hne' : (((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
      (fun m => ∃ S : Subgraph (hypercubeGraph n),
        H.Free S.coe ∧ S.edgeSet.ncard = m)) : Finset ℕ).Nonempty :=
    ⟨_, hmem₀⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne' (id : ℕ → ℕ)
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨_, S, hfree, rfl⟩ := hm
  exact ⟨S, hfree, hsup.symm⟩

/-- **The hypercube Turán number in dimension zero.** For every simple graph $H$, writing $Q_0$
for the $0$-dimensional hypercube, the hypercube Turán number $\mathrm{ex}(Q_0, H)$ is $0$. -/
theorem hypercubeTuranNumber_zero {W : Type*} (H : SimpleGraph W) :
    hypercubeTuranNumber 0 H = 0 := by
  have h := hypercubeTuranNumber_le_edgeSet_ncard 0 H
  rw [hypercubeGraph_zero_edgeSet, Set.ncard_empty] at h
  exact Nat.le_zero.mp h

end SimpleGraph

namespace SimpleGraph

open Finset

local notation "bit₂" b:arg => (Bool.toNat b : ZMod 2)

private theorem cubeBit_injective : Function.Injective (fun b : Bool => bit₂ b) := by decide

private theorem cubeBit_sub_of_ne {a b : Bool} (h : a ≠ b) : bit₂ a - bit₂ b = 1 := by
  revert a b
  decide

private theorem cube_sum_eq_of_agrees {n : ℕ} {x y : Fin n → Bool} {i : Fin n}
    (s : Finset (Fin n)) (hi : i ∉ s) (h : ∀ j ≠ i, x j = y j) :
    ∑ j ∈ s, bit₂ (x j) = ∑ j ∈ s, bit₂ (y j) :=
  sum_congr rfl fun j hj => congrArg (fun b : Bool => bit₂ b) (h j fun e => hi (e ▸ hj))

/-- **Hypercube parity class.** An edge is retained if the parities of the numbers of set
bits strictly below and strictly above the flipped coordinate are the two given parities. -/
def hypercubeParitySubgraph (n : ℕ) (c : ZMod 2 × ZMod 2) : SimpleGraph (Fin n → Bool) where
  Adj x y := ∃ i, x i ≠ y i ∧ (∀ j ≠ i, x j = y j) ∧
    (∑ j ∈ univ with j < i, bit₂ (x j), ∑ j ∈ univ with i < j, bit₂ (x j)) = c
  symm := ⟨by
    rintro x y ⟨i, hi, h, hc⟩
    refine ⟨i, hi.symm, fun j hj => (h j hj).symm, ?_⟩
    rwa [← cube_sum_eq_of_agrees (univ.filter (· < i)) (by simp) h,
      ← cube_sum_eq_of_agrees (univ.filter (i < ·)) (by simp) h]⟩
  loopless := ⟨by rintro x ⟨i, hi, _⟩; exact hi rfl⟩

/-- **Adjacency in a hypercube parity class.** The vertices must differ only at a coordinate
whose lower and upper sums of set bits equal the prescribed parities modulo two. -/
theorem hypercubeParitySubgraph_adj {n : ℕ} {c : ZMod 2 × ZMod 2} {x y : Fin n → Bool} :
    (hypercubeParitySubgraph n c).Adj x y ↔ ∃ i, x i ≠ y i ∧ (∀ j ≠ i, x j = y j) ∧
      (∑ j ∈ univ with j < i, ((x j).toNat : ZMod 2),
        ∑ j ∈ univ with i < j, ((x j).toNat : ZMod 2)) = c := by
  rfl

/-- **Hypercube parity classes consist of cube edges.** Every parity class in dimension `n`
is a spanning subgraph of the `n`-dimensional hypercube. -/
theorem hypercubeParitySubgraph_le (n : ℕ) (c : ZMod 2 × ZMod 2) :
    hypercubeParitySubgraph n c ≤ hypercubeGraph n := by
  intro x y h
  obtain ⟨i, hi, he, _⟩ := hypercubeParitySubgraph_adj.mp h
  exact (hypercubeGraph_adj n x y).mpr ⟨i, hi, fun j hj => by_contra fun hne => hj (he j hne)⟩

private theorem constant_of_cycle_step_eq {α : Type*} (f : Fin 6 → α)
    (h : ∀ k, f (k + 1) = f k) (k : Fin 6) : f k = f 0 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have hsucc : k.castSucc + 1 = k.succ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_castSucc, Fin.val_succ, Fin.val_one]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← hsucc, h, ih]

private theorem cycle_flip_count_dvd_two {n : ℕ} (v : Fin 6 → Fin n → Bool)
    (d : Fin 6 → Fin n) (hflip : ∀ k i, v k i ≠ v (k + 1) i ↔ d k = i) (i : Fin n) :
    2 ∣ (univ.filter fun k => d k = i).card := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  calc
    _ = ∑ k ∈ univ.filter (fun k => d k = i), (1 : ZMod 2) := by
      simp
    _ = ∑ k : Fin 6, (bit₂ (v k i) - bit₂ (v (k + 1) i)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      split_ifs with hk
      · exact (cubeBit_sub_of_ne ((hflip k i).mpr hk)).symm
      · simp [not_ne_iff.mp (mt (hflip k i).mp hk)]
    _ = 0 := by
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin 6))
        (fun k => bit₂ (v k i))).symm

/-- **Hypercube parity classes are hexagon-free.** No copy of the six-cycle lies in a
single lower-and-upper parity class of a hypercube of any dimension. -/
theorem hypercubeParitySubgraph_free_cycleGraph_six (n : ℕ) (c : ZMod 2 × ZMod 2) :
    (cycleGraph 6).Free (hypercubeParitySubgraph n c) := by
  classical
  rintro ⟨f⟩
  let v : Fin 6 → Fin n → Bool := f
  have hv : Function.Injective v := f.injective
  have hedge (k : Fin 6) : (hypercubeParitySubgraph n c).Adj (v k) (v (k + 1)) :=
    f.toHom.map_adj ((cycleGraph_adj (n := 4)).2 (Or.inr (add_sub_cancel_left k 1)))
  choose d hd hsame hcolor using fun k => hypercubeParitySubgraph_adj.mp (hedge k)
  have hflip (k : Fin 6) (i : Fin n) : v k i ≠ v (k + 1) i ↔ d k = i := by
    constructor
    · intro h
      exact (by_contra fun hn => h (hsame k i hn) : i = d k).symm
    · rintro rfl
      exact hd k
  let S := univ.image d
  have hfixed (i : Fin n) (hi : i ∉ S) (k : Fin 6) : v k i = v 0 i := by
    refine constant_of_cycle_step_eq (fun t => v t i) (fun t => ?_) k
    exact (hsame t i (fun ht => hi (mem_image.mpr ⟨t, mem_univ _, ht.symm⟩))).symm
  let m := fun i => (univ.filter fun k => d k = i).card
  have hm (i : Fin n) (hi : i ∈ S) : 2 ≤ m i := by
    obtain ⟨k, _, hk⟩ := mem_image.mp hi
    have hp : 0 < m i := card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    obtain ⟨t, ht⟩ := cycle_flip_count_dvd_two v d hflip i
    change m i = 2 * t at ht
    omega
  have hm_sum : (∑ i ∈ S, m i) = 6 := by
    simpa [m] using (card_eq_sum_card_fiberwise (f := d) (s := univ) (t := S)
      (fun i _ => mem_image_of_mem d (mem_univ i))).symm
  have hle : S.card ≤ 3 := by
    have h := sum_le_sum (s := S) hm
    rw [hm_sum, sum_const, smul_eq_mul] at h
    omega
  have hcard : S.card = 3 := by
    have hinj : Function.Injective (fun k (i : S) => v k i) := by
      intro k l he
      apply hv
      funext i
      by_cases hi : i ∈ S
      · exact congrFun he ⟨i, hi⟩
      · rw [hfixed i hi k, hfixed i hi l]
    have hsize := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe] at hsize
    by_contra! hne
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.card ≤ 2 by omega)
    omega
  let e := S.orderEmbOfFin hcard
  let a := e 0
  let b := e 1
  let z := e 2
  have hab : a < b := e.strictMono (by decide)
  have hbz : b < z := e.strictMono (by decide)
  have hb : b ∈ S := orderEmbOfFin_mem _ _ _
  have hdirs {i : Fin n} (hi : i ∈ S) : i = a ∨ i = b ∨ i = z := by
    obtain ⟨t, rfl⟩ := (Set.ext_iff.mp (range_orderEmbOfFin S hcard) i).mpr hi
    fin_cases t <;> simp [a, b, z, e]
  have hmb : m b = 2 := by
    have h := sum_le_sum (s := S.erase b) fun i hi => hm i (mem_of_mem_erase hi)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hb, hcard] at h
    have he := sum_erase_add S m hb
    rw [hm_sum] at he
    have hb' := hm b hb
    omega
  obtain ⟨k, l, hkl, hklset⟩ := card_eq_two.mp hmb
  have hklmem : ∀ t ∈ ({k, l} : Finset (Fin 6)), d t = b := by
    rw [← hklset]
    exact fun t ht => (mem_filter.mp ht).2
  have hk := hklmem k (by simp)
  have hl := hklmem l (by simp)
  -- In the two parity sums at direction `b`, only `a` and `z` respectively can vary.
  have hget (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
      (hrest : ∀ t ∈ s.erase i, t ∉ S)
      (he : ∑ t ∈ s, bit₂ (v k t) = ∑ t ∈ s, bit₂ (v l t)) : v k i = v l i := by
    have hsum : ∑ t ∈ s.erase i, bit₂ (v k t) = ∑ t ∈ s.erase i, bit₂ (v l t) := by
      refine sum_congr rfl fun t ht => ?_
      rw [hfixed t (hrest t ht) k, hfixed t (hrest t ht) l]
    rw [← sum_erase_add s _ hi, ← sum_erase_add s (fun t => bit₂ (v l t)) hi, hsum] at he
    exact cubeBit_injective (add_left_cancel he)
  have hca := congrArg Prod.fst ((hcolor k).trans (hcolor l).symm)
  have hcz := congrArg Prod.snd ((hcolor k).trans (hcolor l).symm)
  simp only [hk, hl] at hca hcz
  have ha := hget (univ.filter (· < b)) a (mem_filter.mpr ⟨mem_univ _, hab⟩) (by
    intro t ht htS
    obtain ⟨hne, hlt⟩ := mem_erase.mp ht
    have hlt' := (mem_filter.mp hlt).2
    rcases hdirs htS with rfl | rfl | rfl
    · exact hne rfl
    · exact (lt_irrefl _ hlt')
    · exact (not_lt_of_gt hbz hlt')) hca
  have hz := hget (univ.filter (b < ·)) z (mem_filter.mpr ⟨mem_univ _, hbz⟩) (by
    intro t ht htS
    obtain ⟨hne, hlt⟩ := mem_erase.mp ht
    have hlt' := (mem_filter.mp hlt).2
    rcases hdirs htS with rfl | rfl | rfl
    · exact (not_lt_of_gt hab hlt')
    · exact (lt_irrefl _ hlt')
    · exact hne rfl) hcz
  have hother (t : Fin n) (ht : t ≠ b) : v k t = v l t := by
    by_cases hm' : t ∈ S
    · rcases hdirs hm' with rfl | rfl | rfl
      · exact ha
      · exact (ht rfl).elim
      · exact hz
    · rw [hfixed t hm' k, hfixed t hm' l]
  by_cases he : v k b = v l b
  · exact hkl (hv (funext fun t => if ht : t = b then ht ▸ he else hother t ht))
  · have hend (t : Fin 6) (ht : d t = b) (i : Fin n) (hi : i ≠ b) :
        v t i = v (t + 1) i := hsame t i (ht ▸ hi)
    have hbool : ∀ x y z : Bool, x ≠ y → x ≠ z → y = z := by decide
    have h1 : v k = v (l + 1) := by
      funext t
      by_cases ht : t = b
      · subst t
        exact hbool _ _ _ (Ne.symm he) ((hflip l b).mpr hl)
      · exact (hother t ht).trans (hend l hl t ht)
    have h2 : v l = v (k + 1) := by
      funext t
      by_cases ht : t = b
      · subst t
        exact hbool _ _ _ he ((hflip k b).mpr hk)
      · exact (hother t ht).symm.trans (hend k hk t ht)
    have hnext : ∀ k l : Fin 6, k = l + 1 → l ≠ k + 1 := by decide
    exact hnext k l (hv h1) (hv h2)

/-- **Hypercube neighbors and coordinates.** For a binary vector $x$ of length $n$, its
neighbors in the hypercube are in bijection with the $n$ coordinates: coordinate $i$
corresponds to the vertex obtained by flipping bit $i$ of $x$.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.3, pp. 23–24](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=39). -/
noncomputable def hypercubeNeighborEquiv {n : ℕ} (x : Fin n → Bool) :
    (hypercubeGraph n).neighborSet x ≃ Fin n := by
  classical
  let flip (i : Fin n) := Function.update x i (!(x i))
  have hflip (i : Fin n) : (hypercubeGraph n).Adj x (flip i) := by
    rw [hypercubeGraph_adj]
    refine ⟨i, ?_, fun j hj => ?_⟩
    · simp [flip]
    · by_contra hne
      exact hj (by simp [flip, Function.update_of_ne hne])
  refine (Equiv.ofBijective (fun i => (⟨flip i, hflip i⟩ : (hypercubeGraph n).neighborSet x))
    ⟨fun i j hij => ?_, fun ⟨y, hy⟩ => ?_⟩).symm
  · obtain ⟨_, _, huniq⟩ := (hypercubeGraph_adj n x (flip j)).mp (hflip j)
    have hne (l : Fin n) : x l ≠ flip l l := by simp [flip]
    have he : flip i = flip j := congrArg Subtype.val hij
    exact (huniq i (he ▸ hne i)).trans (huniq j (hne j)).symm
  · obtain ⟨i, hi, hu⟩ := (hypercubeGraph_adj n x y).mp hy
    refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
    by_cases hj : j = i
    · subst j
      simpa [flip] using Bool.eq_not_of_ne hi
    · simp [flip, Function.update_of_ne hj, not_ne_iff.mp (mt (hu j) hj)]

/-- **Edge count of a hypercube.** For every dimension `n` including zero, the cube has
`n * 2 ^ (n - 1)` edges. -/
theorem hypercubeGraph_edgeSet_ncard (n : ℕ) :
    (hypercubeGraph n).edgeSet.ncard = n * 2 ^ (n - 1) := by
  classical
  have hdeg (x : Fin n → Bool) : (hypercubeGraph n).degree x = n := by
    rw [← card_neighborSet_eq_degree, Fintype.card_congr (hypercubeNeighborEquiv x),
      Fintype.card_fin]
  have h := (hypercubeGraph n).sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, smul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at h
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← h, pow_succ]
    ac_rfl

/-- **A large hypercube parity class.** In every dimension at least one of the four parity
classes contains at least one quarter of the cube's edges. -/
theorem exists_large_hypercubeParitySubgraph (n : ℕ) :
    ∃ c, (hypercubeGraph n).edgeSet.ncard ≤ 4 * (hypercubeParitySubgraph n c).edgeSet.ncard := by
  classical
  let E := fun c : ZMod 2 × ZMod 2 => (hypercubeParitySubgraph n c).edgeFinset
  have hcover : (hypercubeGraph n).edgeFinset ⊆ univ.biUnion E := by
    intro e
    induction e using Sym2.ind with
    | mk x y =>
      intro he
      have hadj : (hypercubeGraph n).Adj x y := by simpa using he
      obtain ⟨i, hi, hu⟩ := (hypercubeGraph_adj n x y).mp hadj
      let c : ZMod 2 × ZMod 2 :=
        (∑ j ∈ univ with j < i, bit₂ (x j), ∑ j ∈ univ with i < j, bit₂ (x j))
      refine mem_biUnion.mpr ⟨c, mem_univ _, ?_⟩
      change s(x, y) ∈ (hypercubeParitySubgraph n _).edgeFinset
      rw [mem_edgeFinset, mem_edgeSet]
      exact hypercubeParitySubgraph_adj.mpr
        ⟨i, hi, fun j hj => not_ne_iff.mp (mt (hu j) hj), rfl⟩
  obtain ⟨c, hc, heq⟩ := exists_mem_eq_sup univ univ_nonempty (fun c => (E c).card)
  refine ⟨c, ?_⟩
  simp only [← coe_edgeFinset, Set.ncard_coe_finset]
  calc
    _ ≤ (univ.biUnion E).card := card_le_card hcover
    _ ≤ ∑ d, (E d).card := card_biUnion_le
    _ ≤ ∑ _ : ZMod 2 × ZMod 2, (E c).card := by
      exact sum_le_sum fun d hd => heq ▸ le_sup (f := fun c => (E c).card) hd
    _ = _ := by simp [sum_const, smul_eq_mul, Fintype.card_prod, ZMod.card, E]

end SimpleGraph

namespace MathlibExt.GraphTheory.HypercubeHexagonFreeErdosProblem666Wanted

/-- Erdős Problem 666: for every `ε > 0` and every sufficiently large `n`, every subgraph of the
hypercube `Q_n` with at least `ε n 2^(n-1)` edges contains a `6`-cycle `C₆`. -/
def denseHypercubeSubgraphContainsHexagon : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
    H ≤ SimpleGraph.hypercubeGraph n → ε * n * 2 ^ (n - 1) ≤ (H.edgeSet.ncard : ℝ) →
      (SimpleGraph.cycleGraph 6).IsContained H

/--
Chung and Brouwer, Dejter and Thomassen partitioned the edges of `Q_n` into four subgraphs
containing no `C₆`, so one of them has at least `n 2^{n-1} / 4` edges and no `C₆`, and the
claim fails for `ε = 1/4`; erdosproblems.com/666 lists the problem as disproved. Source: T. F.
Bloom, Erdős Problems, Problem #666, https://www.erdosproblems.com/666 (status DISPROVED (LEAN));
resolution: F. R. K. Chung, Subgraphs of a hypercube containing no small even cycles, J. Graph
Theory 16 (1992), 273-286; A. E. Brouwer, I. J. Dejter and C. Thomassen, Highly symmetric subgraphs
of hypercubes, J. Algebraic Combin. 2 (1993), 25-29, erdosproblems.com/666: the answer is no; Chung
and Brouwer-Dejter-Thomassen constructed an edge-partition of Q_n into four subgraphs, each
containing no C₆, https://www.erdosproblems.com/666.
-/
theorem denseHypercubeSubgraphContainsHexagon_refuted :
    ¬ denseHypercubeSubgraphContainsHexagon := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h (1 / 4) (by positivity))
  obtain ⟨c, hc⟩ := SimpleGraph.exists_large_hypercubeParitySubgraph N
  rw [SimpleGraph.hypercubeGraph_edgeSet_ncard] at hc
  have hcard : (N : ℝ) * 2 ^ (N - 1) ≤
      4 * ((SimpleGraph.hypercubeParitySubgraph N c).edgeSet.ncard : ℝ) := by
    exact_mod_cast hc
  have hlarge : (1 / 4 : ℝ) * N * 2 ^ (N - 1) ≤
      ((SimpleGraph.hypercubeParitySubgraph N c).edgeSet.ncard : ℝ) := by
    calc
      _ = (1 / 4 : ℝ) * (N * 2 ^ (N - 1)) := mul_assoc _ _ _
      _ ≤ (1 / 4 : ℝ) * (4 * ((SimpleGraph.hypercubeParitySubgraph N c).edgeSet.ncard : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = _ := by ring
  exact SimpleGraph.hypercubeParitySubgraph_free_cycleGraph_six N c
    (hN N le_rfl _ (SimpleGraph.hypercubeParitySubgraph_le N c) hlarge)

end MathlibExt.GraphTheory.HypercubeHexagonFreeErdosProblem666Wanted
