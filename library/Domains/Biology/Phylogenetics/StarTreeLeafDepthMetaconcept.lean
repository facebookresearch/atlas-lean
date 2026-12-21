/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The star minimizes increasing leaf depth metaconcepts

`WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted.StarVertex` and
`WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted.starTree` describe the rooted star.

## Main results

* `WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted.starTree_minimizes_leafDepthMetaconcept`:
  for `n ≥ 1` and `f` monotone on `[1, ∞)`, the star minimizes the leaf depth metaconcept
  among finite rooted trees with exactly `n` leaves and no vertex with exactly one child;
  under strict monotonicity on `[1, ∞)`, equality holds exactly for trees root-preservingly
  isomorphic to the star.

## References

* M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", Bulletin of
  Mathematical Biology 87(9) (2025), 134, Proposition 3.32 (p. 42), stated there for `f` (strictly)
  increasing on `[1, ∞)` when `n ≥ 2` (Section 2.1, p. 8), and Proposition 3.33(3) (p. 43), which
  prints the minimum value `n * f 1` for every `n`; at `n = 1` the one-vertex tree gives `f 0`.
  doi:10.1007/s11538-025-01509-y.
-/

@[expose] public section

namespace WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted

open WantedExt.Biology.LeafDepthMetaconceptWanted
open scoped NNReal

/-- Star vertices: the root `none` and `n` leaves, or only the root when `n = 1`. -/
abbrev StarVertex (n : ℕ) :=
  Option (Fin (if n = 1 then 0 else n))

/-- The rooted star, with an edge from `none` to every other vertex. -/
def starTree (n : ℕ) : Digraph (StarVertex n) where
  Adj u v := u = none ∧ v ≠ none

instance (n : ℕ) : DecidableRel (starTree n).Adj :=
  fun u v => inferInstanceAs (Decidable (u = none ∧ v ≠ none))

private theorem depth_witness {V : Type*} [Finite V] (G : Digraph V) (r x : V)
    (h : G.IsRootedTree r) :
    ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧ p.getLast? = some x ∧
      p.length = leafDepth G r x + 1 := by
  obtain ⟨l, hl, hx⟩ := List.exists_isChain_cons_of_relationReflTransGen (h.2.2.2 x)
  have hs : {d | ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧
      p.getLast? = some x ∧ p.length = d + 1}.Nonempty := by
    refine ⟨l.length, r :: l, ⟨hl, h.1.nodup_of_isChain hl⟩, rfl, ?_, rfl⟩
    simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil r l), hx]
  exact Nat.sInf_mem hs

/-- The root has depth zero in any digraph. -/
theorem depth_root {V : Type*} (G : Digraph V) (r : V) :
    leafDepth G r r = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨[r], ⟨by simp, by simp⟩, rfl, rfl, rfl⟩

/-- Each nonroot vertex in a finite rooted tree has depth at least one. -/
theorem depth_pos {V : Type*} [Finite V] (G : Digraph V) (r x : V)
    (h : G.IsRootedTree r) (hx : x ≠ r) : 1 ≤ leafDepth G r x := by
  obtain ⟨p, _, hp, hx', hl⟩ := depth_witness G r x h
  by_contra hz
  have hd : leafDepth G r x = 0 := by omega
  rw [hd] at hl
  cases p with
  | nil => simp at hl
  | cons a l =>
      have : l = [] := by simpa using hl
      subst l
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hp hx'
      exact hx (hx'.symm.trans hp)

private theorem depth_one_iff {V : Type*} [Finite V] (G : Digraph V) (r x : V)
    (h : G.IsRootedTree r) : leafDepth G r x = 1 ↔ G.Adj r x := by
  constructor
  · intro hd
    obtain ⟨p, hp, hr, hx, hl⟩ := depth_witness G r x h
    rw [hd] at hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    simp at hr hx
    subst a
    subst b
    simpa using hp.1
  · intro hx
    have hne : x ≠ r := fun he => h.2.1 r (he ▸ hx)
    apply Nat.le_antisymm _ (depth_pos G r x h hne)
    exact Nat.sInf_le ⟨[r, x], ⟨by simpa, by simp [Ne.symm hne]⟩, rfl, rfl, rfl⟩

private theorem maximal_internal {V : Type*} [Finite V] (G : Digraph V)
    (h : G.IsAcyclic) (S : Finset V) (hs : S.Nonempty) :
    ∃ v ∈ S, ∀ w, G.Adj v w → w ∉ S := by
  let := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := h.exists_isTopologicalOrder
  obtain ⟨v, hv, hm⟩ := S.exists_max_image σ hs
  exact ⟨v, hv, fun w hw hws => (not_lt_of_ge (hm w hws)) (hσ hw)⟩

/-- In a finite rooted tree with one leaf and no unary vertices, every vertex is the root. -/
theorem singleton_tree {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : G.IsRootedTree r)
    (hb : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1) (hc : G.leaves.card = 1) :
    ∀ v, v = r := by
  classical
  have hall : ∀ v, v ∈ G.leaves := by
    by_contra hn
    have hs : (Finset.univ.filter fun v => v ∉ G.leaves).Nonempty := by
      push Not at hn
      obtain ⟨v, hv⟩ := hn
      exact ⟨v, by simp [hv]⟩
    obtain ⟨v, hv, hm⟩ := maximal_internal G h.1 _ hs
    have hnleaf : v ∉ G.leaves := (Finset.mem_filter.mp hv).2
    have hsub : Finset.univ.filter (G.Adj v) ⊆ G.leaves := by
      intro w hw
      by_contra hnw
      exact hm w (Finset.mem_filter.mp hw).2 (by simp [hnw])
    have hle : (Finset.univ.filter (G.Adj v)).card ≤ 1 := by
      simpa [hc] using Finset.card_le_card hsub
    have hz : (Finset.univ.filter (G.Adj v)).card = 0 := by
      have := hb v
      omega
    apply hnleaf
    apply Digraph.mem_leaves.mpr
    intro w hw
    have : w ∈ Finset.univ.filter (G.Adj v) := by simp [hw]
    rw [Finset.card_eq_zero.mp hz] at this
    exact Finset.notMem_empty w this
  intro v
  induction h.2.2.2 v with
  | refl => rfl
  | @tail u v _ huv _ => exact False.elim ((Digraph.mem_leaves.mp (hall u)) v huv)

private theorem all_nonroot_leaves {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : G.IsRootedTree r)
    (hl : ∀ x ∈ G.leaves, G.Adj r x) : ∀ v, v ≠ r → v ∈ G.leaves := by
  classical
  intro v hv
  by_contra hv'
  have hs : (Finset.univ.filter fun v => v ≠ r ∧ v ∉ G.leaves).Nonempty :=
    ⟨v, by simp [hv, hv']⟩
  obtain ⟨u, hu, hm⟩ := maximal_internal G h.1 _ hs
  obtain ⟨hur, hul⟩ := (Finset.mem_filter.mp hu).2
  have hchild : ∃ w, G.Adj u w := by
    simpa only [Digraph.mem_leaves, not_forall, not_not] using hul
  obtain ⟨w, hw⟩ := hchild
  have hwr : w ≠ r := fun he => h.2.1 u (he ▸ hw)
  have hwl : w ∈ G.leaves := by
    by_contra hnw
    exact hm w hw (by simp [hwr, hnw])
  obtain ⟨a, _, ha⟩ := h.2.2.1 w hwr
  exact hur ((ha u hw).trans (ha r (hl w hwl)).symm)

private theorem star_rooted (n : ℕ) : (starTree n).IsRootedTree none := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨fun _ h => h.2 rfl, ?_, ?_⟩
  · intro v hv
    exact ⟨none, ⟨rfl, hv⟩, fun _ h => h.1⟩
  · intro v
    by_cases hv : v = none
    · subst v
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨rfl, hv⟩

private theorem star_one_vertex (v : StarVertex 1) : v = none := by
  cases v with
  | none => rfl
  | some i => exact Fin.elim0 i

private theorem star_leaves_ne (n : ℕ) (hn : 1 ≤ n) (hne : n ≠ 1)
    (v : StarVertex n) : v ∈ (starTree n).leaves ↔ v ≠ none := by
  constructor
  · intro hv he
    subst v
    have i : Fin (if n = 1 then 0 else n) := ⟨0, by simp [hne]; omega⟩
    exact Digraph.mem_leaves.mp hv (some i) ⟨rfl, Option.some_ne_none i⟩
  · intro hv
    exact Digraph.mem_leaves.mpr fun _ h => hv h.1

private theorem star_card (n : ℕ) (hn : 1 ≤ n) : (starTree n).leaves.card = n := by
  classical
  by_cases hne : n = 1
  · subst n
    have hs : (starTree 1).leaves = {none} := by
      ext v
      simp only [Finset.mem_singleton]
      have hv := star_one_vertex v
      subst v
      exact ⟨fun _ => rfl, fun _ => Digraph.mem_leaves.mpr fun w h => h.2 (star_one_vertex w)⟩
    simp [hs]
  · have hs : (starTree n).leaves = Finset.univ.erase none := by
      ext v
      simp [star_leaves_ne n hn hne v]
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ none)]
    simp [hne]

private theorem star_branch (n : ℕ) (hn : 1 ≤ n) :
    ∀ v, (Finset.univ.filter ((starTree n).Adj v)).card ≠ 1 := by
  classical
  intro v
  by_cases hn1 : n = 1
  · subst n
    have hs : Finset.univ.filter ((starTree 1).Adj v) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, true_and, iff_false]
      exact fun h => h.2 (star_one_vertex w)
    simp [hs]
  · by_cases hv : v = none
    · subst v
      have hs : Finset.univ.filter ((starTree n).Adj none) = (starTree n).leaves := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, star_leaves_ne n hn hn1 w]
        change (none = none ∧ w ≠ none) ↔ w ≠ none
        simp
      simpa [hs, star_card n hn] using hn1
    · have hs : Finset.univ.filter ((starTree n).Adj v) = ∅ := by
        ext w
        simp [starTree, hv]
      simp [hs]

private theorem singleton_value {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (f : ℝ≥0 → ℝ) (hall : ∀ v, v = r)
    (hroot : ∀ u, ¬ G.Adj u r) : leafDepthMetaconcept G r f = f 0 := by
  classical
  have hs : G.leaves = {r} := by
    ext v
    have hv := hall v
    subst v
    simp only [Finset.mem_singleton, iff_true]
    exact Digraph.mem_leaves.mpr fun w hw => hroot r (hall w ▸ hw)
  simp [leafDepthMetaconcept, hs, depth_root]

private theorem star_value_one (f : ℝ≥0 → ℝ) :
    leafDepthMetaconcept (starTree 1) none f = f 0 :=
  singleton_value _ _ f star_one_vertex (star_rooted 1).2.1

private theorem shape_value {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : G.IsRootedTree r) (f : ℝ≥0 → ℝ)
    (hl : ∀ x ∈ G.leaves, G.Adj r x) :
    leafDepthMetaconcept G r f = (G.leaves.card : ℝ) * f 1 := by
  calc
    leafDepthMetaconcept G r f = ∑ x ∈ G.leaves, f 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(depth_one_iff G r x h).mpr (hl x hx)]
      simp
    _ = (G.leaves.card : ℝ) * f 1 := by simp [nsmul_eq_mul]

private theorem star_value_many (n : ℕ) (hn : 2 ≤ n) (f : ℝ≥0 → ℝ) :
    leafDepthMetaconcept (starTree n) none f = (n : ℝ) * f 1 := by
  have hn' : 1 ≤ n := by omega
  have hn1 : n ≠ 1 := by omega
  rw [shape_value _ _ (star_rooted n) f
    (fun x hx => ⟨rfl, (star_leaves_ne n hn' hn1 x).mp hx⟩), star_card n hn']

/-- The root of a finite rooted tree with at least two leaves is not a leaf. -/
theorem root_not_leaf {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : G.IsRootedTree r) (hc : 2 ≤ G.leaves.card) :
    r ∉ G.leaves := by
  classical
  intro hr
  have hall : ∀ v, v = r := by
    intro v
    induction h.2.2.2 v with
    | refl => rfl
    | @tail u v _ huv ih => exact False.elim (Digraph.mem_leaves.mp hr v (ih ▸ huv))
  have hs : G.leaves ⊆ {r} := fun v _ => Finset.mem_singleton.mpr (hall v)
  have := Finset.card_le_card hs
  simp only [Finset.card_singleton] at this
  omega

private theorem star_shape {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (h : G.IsRootedTree r)
    (hl : ∀ x ∈ G.leaves, G.Adj r x) :
    ∀ u v, G.Adj u v ↔ u = r ∧ v ≠ r := by
  have hall := all_nonroot_leaves G r h hl
  intro u v
  constructor
  · intro huv
    refine ⟨?_, fun he => h.2.1 u (he ▸ huv)⟩
    by_contra hur
    exact Digraph.mem_leaves.mp (hall u hur) v huv
  · rintro ⟨rfl, hv⟩
    exact hl v (hall v hv)

private theorem singleton_iso {V : Type*} (G : Digraph V) (r : V)
    (hall : ∀ v, v = r) (hroot : ∀ u, ¬ G.Adj u r) :
    ∃ e : V ≃ StarVertex 1, e r = none ∧
      ∀ u v, G.Adj u v ↔ (starTree 1).Adj (e u) (e v) := by
  let e : V ≃ StarVertex 1 := Equiv.ofBijective (fun _ => none)
    ⟨fun a b _ => (hall a).trans (hall b).symm, fun v => ⟨r, (star_one_vertex v).symm⟩⟩
  exact ⟨e, rfl, fun u v => ⟨fun h => False.elim (hroot u (hall v ▸ h)),
    fun h => False.elim (h.2 (star_one_vertex (e v)))⟩⟩

private theorem shape_iso {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (n : ℕ) (hn : n ≠ 1)
    (hc : G.leaves.card = n) (hr : r ∉ G.leaves)
    (ha : ∀ u v, G.Adj u v ↔ u = r ∧ v ≠ r)
    (hl : ∀ v, v ≠ r → v ∈ G.leaves) :
    ∃ e : V ≃ StarVertex n, e r = none ∧
      ∀ u v, G.Adj u v ↔ (starTree n).Adj (e u) (e v) := by
  classical
  have hmem : ∀ v, v ≠ r ↔ v ∈ G.leaves := fun v =>
    ⟨hl v, fun hv he => hr (he ▸ hv)⟩
  let a : {v : V // v ≠ r} ≃ {v : V // v ∈ G.leaves} :=
    Equiv.subtypeEquivRight hmem
  have hcard : Fintype.card {v : V // v ≠ r} = n := by
    rw [Fintype.card_congr a]
    simpa using hc
  let b : {v : V // v ≠ r} ≃ Fin (if n = 1 then 0 else n) :=
    Fintype.equivFinOfCardEq (by simpa [hn] using hcard)
  let e : V ≃ StarVertex n := (Equiv.optionSubtypeNe r).symm.trans (Equiv.optionCongr b)
  have her : e r = none := by simp [e]
  refine ⟨e, her, ?_⟩
  intro u v
  change G.Adj u v ↔ e u = none ∧ e v ≠ none
  rw [ha, ← her]
  simp only [ne_eq, e.injective.eq_iff]

/-- For every `n ≥ 1`, the star minimizes the first-order leaf depth metaconcept
among finite rooted trees with `n` leaves and no vertex having exactly one child.
Its value is `n * f 1` when `n ≥ 2` and `f 0` when `n = 1`. If `f` is strictly
increasing on `[1, ∞)`, equality holds exactly for trees root-preservingly
isomorphic to the star, expressing uniqueness of the minimizing tree shape.

Depth counts edges. Monotonicity is required only on `[1, ∞)` in `ℝ≥0`;
values of `f` may be negative, and no condition relating `f 0` to `f 1` is imposed.
The one-leaf star consists of the root alone.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", Bulletin of
Mathematical Biology 87(9) (2025), 134, Proposition 3.32 (p. 42), stated there for `f` (strictly)
increasing on `[1, ∞)` when `n ≥ 2` (Section 2.1, p. 8), and Proposition 3.33(3) (p. 43), which
prints the minimum value `n * f 1` for every `n`; at `n = 1` the one-vertex tree gives `f 0`.
doi:10.1007/s11538-025-01509-y. -/
public theorem starTree_minimizes_leafDepthMetaconcept (n : ℕ)
    (hn : 1 ≤ n) (f : ℝ≥0 → ℝ) (hf : MonotoneOn f (Set.Ici (1 : ℝ≥0))) :
    (starTree n).IsRootedTree none ∧
    (∀ v, (Finset.univ.filter ((starTree n).Adj v)).card ≠ 1) ∧
    (starTree n).leaves.card = n ∧
    (n = 1 → leafDepthMetaconcept (starTree n) none f = f 0) ∧
    (2 ≤ n → leafDepthMetaconcept (starTree n) none f = (n : ℝ) * f 1) ∧
    (∀ {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V)
      (hrooted : G.IsRootedTree r)
      (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
      (hleaves : G.leaves.card = n),
      leafDepthMetaconcept (starTree n) none f ≤ leafDepthMetaconcept G r f ∧
      (StrictMonoOn f (Set.Ici (1 : ℝ≥0)) →
        (leafDepthMetaconcept G r f = leafDepthMetaconcept (starTree n) none f ↔
          ∃ e : V ≃ StarVertex n, e r = none ∧
            ∀ u v, G.Adj u v ↔ (starTree n).Adj (e u) (e v))))
    := by
  classical
  refine ⟨star_rooted n, star_branch n hn, star_card n hn, ?_,
    (fun hn2 => star_value_many n hn2 f), ?_⟩
  · intro hn1
    subst n
    exact star_value_one f
  · intro V _ G _ r hrooted hbranch hleaves
    by_cases hn1 : n = 1
    · rcases hn1 with rfl
      have hall := singleton_tree G r hrooted hbranch hleaves
      have hv := singleton_value G r f hall hrooted.2.1
      refine ⟨?_, fun _ => ?_⟩
      · rw [star_value_one, hv]
      · exact ⟨fun _ => singleton_iso G r hall hrooted.2.1,
          fun _ => hv.trans (star_value_one f).symm⟩
    · have hn2 : 2 ≤ n := by omega
      have hr : r ∉ G.leaves := root_not_leaf G r hrooted (by omega)
      have hdepth : ∀ x ∈ G.leaves, 1 ≤ (leafDepth G r x : ℝ≥0) := by
        intro x hx
        have hxr : x ≠ r := fun he => hr (he ▸ hx)
        exact_mod_cast depth_pos G r x hrooted hxr
      have hterm : ∀ x ∈ G.leaves, f 1 ≤ f (leafDepth G r x : ℝ≥0) :=
        fun x hx => hf (by simp) (hdepth x hx) (hdepth x hx)
      have hsum : (n : ℝ) * f 1 ≤ leafDepthMetaconcept G r f := by
        calc
          (n : ℝ) * f 1 = ∑ x ∈ G.leaves, f 1 := by
            simp [hleaves, nsmul_eq_mul]
          _ ≤ leafDepthMetaconcept G r f := Finset.sum_le_sum hterm
      refine ⟨by rw [star_value_many n hn2]; exact hsum, ?_⟩
      intro hs
      constructor
      · intro heq
        have heqsum : (∑ x ∈ G.leaves, f 1) =
            ∑ x ∈ G.leaves, f (leafDepth G r x : ℝ≥0) := by
          calc
            (∑ x ∈ G.leaves, f 1) = (n : ℝ) * f 1 := by
              simp [hleaves, nsmul_eq_mul]
            _ = leafDepthMetaconcept G r f := by rw [heq, star_value_many n hn2]
        have heach := (Finset.sum_eq_sum_iff_of_le hterm).mp heqsum
        have hl : ∀ x ∈ G.leaves, G.Adj r x := by
          intro x hx
          have hd : (1 : ℝ≥0) = (leafDepth G r x : ℝ≥0) :=
            hs.injOn (by simp) (hdepth x hx) (heach x hx)
          apply (depth_one_iff G r x hrooted).mp
          exact_mod_cast hd.symm
        exact shape_iso G r n hn1 hleaves hr (star_shape G r hrooted hl)
          (all_nonroot_leaves G r hrooted hl)
      · rintro ⟨e, her, ha⟩
        have hl : ∀ x ∈ G.leaves, G.Adj r x := by
          intro x hx
          apply (ha r x).mpr
          refine ⟨her, ?_⟩
          intro he
          have hxr : x = r := e.injective (he.trans her.symm)
          exact hr (hxr ▸ hx)
        rw [shape_value G r hrooted f hl, hleaves, star_value_many n hn2]

end WantedExt.Biology.StarTreeLeafDepthMetaconceptWanted
