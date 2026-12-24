/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# End-devouring sets of rays with prescribed start vertices (Open Problem Garden 735)

Open Problem Garden, End-Devouring Rays (A. Georgakopoulos): let `G` be a graph, `ω` a countable end
of `G`, and `K` an infinite set of pairwise disjoint `ω`-rays. Then there is a set `K'` of pairwise
disjoint `ω`-rays that devours `ω` such that the set of starting vertices of rays in `K'` equals the
set of starting vertices of rays in `K`.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Ideal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.PairwiseChain
import Mathlib.Order.Zorn
import Mathlib.Tactic.Choose

@[expose] public section

namespace MathlibExt.GraphTheory.EndDevouringRaysOpenGardenProblem735Wanted

/-!
Source: Open Problem Garden, End-Devouring Rays (node 735; A. Georgakopoulos),
http://www.openproblemgarden.org/op/end_devouring_rays. UnsolvedMath record UM-00003306 (`OPG-735`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Graphs are arbitrary simple graphs (`V : Type` of any cardinality). A ray is an injective sequence
of vertices with consecutive vertices adjacent, starting at `r 0`; two rays are equivalent when no
finite vertex set separates them (tails in one component of `G - S` for every finite `S`,
Gollin-Heuer, Section 1), and the end `ω` is the class of a fixed ray `r₀`. As on the source page, a
set of rays devours `ω` if every `ω`-ray meets one of them, and `ω` is countable if some countable
set of rays devours it; as in Gollin-Heuer (Section 1), the devouring set is taken to consist of
`ω`-rays (they note that `ω` is countable exactly when it has no uncountable set of disjoint rays).
`K` is required to be infinite, as on the page; for `K = ∅` the claim fails, since the empty set
devours no end.
-/

/-- A ray of `G`: an injective sequence `r 0, r 1, …` of vertices with `r n` adjacent to
`r (n + 1)` for every `n`; its start vertex is `r 0`. -/
def IsRay {V : Type} (G : SimpleGraph V) (r : ℕ → V) : Prop :=
  Function.Injective r ∧ ∀ n, G.Adj (r n) (r (n + 1))

/-- For every finite vertex set `S`, the sequences `r` and `s` eventually avoid `S`, from indices
`m` and `n` with `r m` and `s n` joined by a path in `G - S`. The predicate accepts arbitrary
sequences; for rays, whose tails are paths, it says that the tails lie in one component of
`G - S`, that is, the rays cannot be separated by finitely many vertices. -/
def RaysEquiv {V : Type} (G : SimpleGraph V) (r s : ℕ → V) : Prop :=
  ∀ S : Finset V, ∃ m n, (∀ i, m ≤ i → r i ∉ S) ∧ (∀ j, n ≤ j → s j ∉ S) ∧
    Relation.ReflTransGen (fun x y => x ∉ S ∧ y ∉ S ∧ G.Adj x y) (r m) (s n)

/-- `s` is a ray equivalent to `r₀`. The predicate does not test `IsRay G r₀`, so the reference
sequence `r₀` is arbitrary: on the one-way infinite path, `r₀ n = 2 * n` is not a ray but is
equivalent to the ray `s n = n`. When `r₀` is a ray, `s` is an `ω`-ray for the end `ω` of
`r₀`. -/
def IsEndRay {V : Type} (G : SimpleGraph V) (r₀ s : ℕ → V) : Prop :=
  IsRay G s ∧ RaysEquiv G r₀ s

/-- The set `R` devours the end of `r₀`: every ray equivalent to `r₀` meets some member of `R`.
As in `IsEndRay`, `r₀` is not tested to be a ray; the reading as the end of `r₀` is for a ray
`r₀`. -/
def Devours {V : Type} (G : SimpleGraph V) (r₀ : ℕ → V) (R : Set (ℕ → V)) : Prop :=
  ∀ s, IsEndRay G r₀ s → ∃ r ∈ R, ∃ i j, s i = r j

/-- The rays in `R` are pairwise (vertex-)disjoint. -/
def PairwiseDisjointRays {V : Type} (R : Set (ℕ → V)) : Prop :=
  R.Pairwise fun r s => Disjoint (Set.range r) (Set.range s)

/-- Georgakopoulos's problem: if `ω` (the end of the ray `r₀`) is countable, i.e. some countable set
of `ω`-rays devours it, then for every infinite set `R` of pairwise disjoint `ω`-rays there is a set
`R'` of pairwise disjoint `ω`-rays that devours `ω` and has the same set of start vertices. -/
def endDevouringRays : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (r₀ : ℕ → V), IsRay G r₀ →
    (∃ R₀ : Set (ℕ → V), R₀.Countable ∧ (∀ r ∈ R₀, IsEndRay G r₀ r) ∧ Devours G r₀ R₀) →
    ∀ R : Set (ℕ → V), R.Infinite → (∀ r ∈ R, IsEndRay G r₀ r) → PairwiseDisjointRays R →
      ∃ R' : Set (ℕ → V), (∀ r ∈ R', IsEndRay G r₀ r) ∧ PairwiseDisjointRays R' ∧
        Devours G r₀ R' ∧ (fun r => r 0) '' R' = (fun r => r 0) '' R

/-!
## Proof strategy

Source: [J. Pascal Gollin and Karl Heuer, *Infinite end-devouring sets of rays with prescribed
start vertices* (arXiv:1704.06577v1, §3, Lemma 2 and proof of Theorem 1)][GollinHeuer2017].

We use the vertices of a maximal disjoint family as markers for the end. Instead of specifying
how fast the prefixes grow, we use Mathlib's Rasiowa–Sikorski lemma to meet countably many
requirements on finite restrictions of full ray families. To implement the rerouting argument
we use the region reachable from the free parts of the rays without touching the missed ray.
This lets us reason about paths by induction on reachability rather than choose simple paths.
-/

open Set Function Relation

variable {V : Type} {G : SimpleGraph V} {o r s : ℕ → V}

private abbrev Link (G : SimpleGraph V) (S : Finset V) :=
  ReflTransGen (fun x y => x ∉ S ∧ y ∉ S ∧ G.Adj x y)

private theorem reverseLink {S : Finset V} {x y : V} (h : Link G S x y) : Link G S y x :=
  ReflTransGen.mono (fun _ _ e => ⟨e.2.1, e.1, e.2.2.symm⟩) _ _ (reflTransGen_swap.mpr h)

private theorem along {S : Finset V} (hr : IsRay G r) {m n : ℕ}
    (hm : ∀ i, m ≤ i → r i ∉ S) (h : m ≤ n) : Link G S (r m) (r n) := by
  induction n, h using Nat.le_induction with
  | base => exact .refl
  | succ n hn ih => exact ih.tail ⟨hm n hn, hm _ (by omega), hr.2 n⟩

-- We can request a witness arbitrarily far along the ray.
private theorem witness (hr : IsEndRay G o r) (S : Finset V) (k : ℕ) :
    ∃ m n, k ≤ n ∧ (∀ i, m ≤ i → o i ∉ S) ∧ (∀ i, n ≤ i → r i ∉ S) ∧
      Link G S (o m) (r n) := by
  obtain ⟨m, n, hm, hn, h⟩ := hr.2 S
  exact ⟨m, max k n, le_max_left _ _, hm, fun i hi => hn i (le_trans (le_max_right _ _) hi),
    h.trans (along hr.1 hn (le_max_right _ _))⟩

private theorem dropRay (hr : IsEndRay G o r) (k : ℕ) :
    IsEndRay G o (fun n => r (k + n)) := by
  refine ⟨⟨fun _ _ h => Nat.add_left_cancel (hr.1.1 h), fun n => hr.1.2 (k + n)⟩, ?_⟩
  intro S
  obtain ⟨m, n, hkn, hm, hn, h⟩ := witness hr S k
  refine ⟨m, n - k, hm, fun i hi => hn _ (by omega), ?_⟩
  simpa only [Nat.add_sub_of_le hkn] using h

private theorem extendRay (hs : IsEndRay G o s) (hr : IsRay G r) (k : ℕ)
    (h : ∀ i, r (k + i) = s i) : IsEndRay G o r := by
  refine ⟨hr, fun S => ?_⟩
  obtain ⟨m, n, hm, hn, e⟩ := hs.2 S
  refine ⟨m, k + n, hm, ?_, by rwa [h]⟩
  intro i hi
  rw [← Nat.add_sub_of_le (show k ≤ i by omega), h]
  exact hn _ (by omega)

private theorem joinEnds (ho : IsRay G o) (hr : IsEndRay G o r) (hs : IsEndRay G o s)
    (S : Finset V) : ∃ i j, r i ∉ S ∧ Link G S (r i) (s j) := by
  obtain ⟨a, i, ha, hi, er⟩ := hr.2 S
  obtain ⟨b, j, hb, _, es⟩ := hs.2 S
  exact ⟨i, j, hi i le_rfl, (reverseLink er).trans <|
    (along ho ha (le_max_left a b)).trans <|
      (reverseLink (along ho hb (le_max_right a b))).trans es⟩

private theorem disjoint_countable {D R : Set (ℕ → V)} (hc : D.Countable)
    (hd : Devours G o D) (he : ∀ r ∈ R, IsEndRay G o r) (hp : PairwiseDisjointRays R) :
    R.Countable := by
  let W := ⋃ s ∈ D, range s
  have hw : W.Countable := hc.biUnion fun s _ => countable_range s
  let f (i : R) := range i.val ∩ W
  have h : (univ : Set R) ⊆ {i | (f i).Nonempty} := by
    intro i _
    obtain ⟨s, hs, k, l, e⟩ := hd i (he i i.property)
    exact ⟨i.val k, mem_range_self k, mem_iUnion₂.mpr ⟨s, hs, l, e.symm⟩⟩
  apply countable_univ_iff.mp
  refine (countable_ofPred_nonempty_of_disjoint (f := f) ?_ (fun _ => inter_subset_right) hw).mono h
  intro i j hij
  exact (hp i.property j.property (Subtype.val_injective.ne hij)).mono
    inter_subset_left inter_subset_left

private theorem maximalFamily (G : SimpleGraph V) (o : ℕ → V) :
    ∃ R, (∀ r ∈ R, IsEndRay G o r) ∧ PairwiseDisjointRays R ∧ Devours G o R := by
  let P : Set (Set (ℕ → V)) := {R | (∀ r ∈ R, IsEndRay G o r) ∧ PairwiseDisjointRays R}
  obtain ⟨R, ⟨he, hp⟩, hmax⟩ := zorn_subset P <| by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, hchain.pairwise_sUnion.mpr fun T ht => (hc ht).2⟩,
      fun _ ht => subset_sUnion_of_mem ht⟩
    intro r hr
    obtain ⟨T, ht, hr⟩ := mem_sUnion.mp hr
    exact (hc ht).1 r hr
  refine ⟨R, he, hp, fun r hr => ?_⟩
  by_contra hn
  have hd (s) (hs : s ∈ R) : Disjoint (range r) (range s) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact hn ⟨s, hs, i, j, hj.symm⟩
  have hin : insert r R ∈ P := by
    refine ⟨?_, Set.Pairwise.insert hp fun s hs _ => ⟨hd s hs, (hd s hs).symm⟩⟩
    rintro s (rfl | hs)
    · exact hr
    · exact he s hs
  exact hn ⟨r, hmax hin (subset_insert _ _) (mem_insert _ _), 0, 0, rfl⟩

private theorem jointInjective {D : Set (ℕ → V)} (he : ∀ s ∈ D, IsEndRay G o s)
    (hp : PairwiseDisjointRays D) : Injective (fun p : D × ℕ => p.1.val p.2) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ (e : s.val i = t.val j)
  have h : s = t := by
    by_contra h
    exact disjoint_left.mp (hp s.property t.property (Subtype.val_injective.ne h))
      (mem_range_self i) ⟨j, e.symm⟩
  subst t
  rw [(he s s.property).1.1 e]

-- Reverse implication of Lemma 2 (no maximality needed): for each finite separator,
-- only finitely many markers precede a visit to the separator. This uses joint
-- injectivity of the family, not local finiteness.
private theorem markerCriterion {D : Set (ℕ → V)} (he : ∀ s ∈ D, IsEndRay G o s)
    (hp : PairwiseDisjointRays D) (hr : IsRay G r)
    (hit : ∀ n, ∃ j ≥ n, r j ∈ ⋃ s ∈ D, range s) : IsEndRay G o r := by
  refine ⟨hr, fun S => ?_⟩
  let f (p : D × ℕ) := p.1.val p.2
  have hf : Injective f := jointInjective he hp
  let bad := ⋃ p ∈ f ⁻¹' (S : Set V), p.1.val '' Iic p.2
  have hb : bad.Finite := (S.finite_toSet.preimage hf.injOn).biUnion
    fun p _ => (finite_Iic p.2).image _
  obtain ⟨N, hN⟩ := ((S.finite_toSet.union hb).preimage hr.1.injOn).bddAbove
  obtain ⟨j, hj, hw⟩ := hit (N + 1)
  obtain ⟨s, hs, k, e⟩ := mem_iUnion₂.mp hw
  have hk : ∀ i, k ≤ i → s i ∉ S := by
    intro i hi hiS
    have h : j ≤ N := hN (show r j ∈ (S : Set V) ∪ bad from Or.inr
      (mem_iUnion₂.mpr ⟨(⟨s, hs⟩, i), hiS, k, hi, e⟩))
    omega
  obtain ⟨m, n, hn, hm, _, h⟩ := witness (he s hs) S k
  refine ⟨m, j, hm, ?_, e ▸ h.trans (reverseLink (along (he s hs).1 hk hn))⟩
  intro i hi hiS
  have : i ≤ N := hN (show r i ∈ (S : Set V) ∪ bad from Or.inl hiS)
  omega

/-!
## Blocking the start of a missed ray

Let `r` miss the union `B` of a family of rays, and let `A` consist of the vertices of the
finite prefixes we must preserve. In `reroute` we find a new tail `w` to attach at a point
of `B` outside `A`. A finite part of `w` together with `A` will meet every end-ray from `r 0`.

The first point `r p` accessible from `B` without crossing `A` or any other point of `r`
serves as the entry. We walk back along `r` to the earliest `r k` from which we can still
escape towards the end without meeting the access region or retracing the walk. An escape
from `r 0` missing `A` and this whole segment would let us turn at `k - 1` instead.
-/

private def Escape (G : SimpleGraph V) (o : ℕ → V) (S : Set V) (x : V) : Prop :=
  ∃ t, IsEndRay G o t ∧ t 0 = x ∧ ∀ i, t i ∉ S

private def Suffix (s t : ℕ → V) : Prop := ∃ k, ∀ i, s (k + i) = t i

-- Move the start to a neighbor. If this would create a loop, cut the loop off instead.
private theorem moveStart (hr : IsEndRay G o r) {x : V} (e : G.Adj x (r 0)) :
    ∃ s, IsEndRay G o s ∧ s 0 = x ∧ range s ⊆ insert x (range r) ∧
      ∀ t, Suffix r t → x ∉ range t → Suffix s t := by
  by_cases h : x ∈ range r
  · obtain ⟨k, rfl⟩ := h
    refine ⟨_, dropRay hr k, rfl, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Or.inr (mem_range_self _)
    rintro t ⟨j, hj⟩ ht
    have hkj : k < j := by
      by_contra! h
      exact ht ⟨k - j, by rw [← hj, Nat.add_sub_of_le h]⟩
    exact ⟨j - k, fun i => by dsimp; rw [← Nat.add_assoc, Nat.add_sub_of_le hkj.le, hj]⟩
  let s : ℕ → V := fun n => Nat.casesOn n x r
  have hs : IsRay G s := by
    constructor
    · rintro (_ | i) (_ | j) hij
      · rfl
      · exact (h ⟨j, hij.symm⟩).elim
      · exact (h ⟨i, hij⟩).elim
      · exact congrArg Nat.succ (hr.1.1 hij)
    · rintro (_ | i)
      · exact e
      · exact hr.1.2 i
  refine ⟨s, extendRay hr hs 1 (fun i => by rw [Nat.add_comm]), rfl, ?_, ?_⟩
  · rintro _ ⟨(_ | i), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  rintro t ⟨k, hk⟩ _
  exact ⟨k + 1, fun i => by rw [Nat.succ_add]; exact hk i⟩

private theorem Escape.step {S : Set V} {x y : V} (hy : Escape G o S y)
    (e : G.Adj x y) (hx : x ∉ S) : Escape G o S x := by
  obtain ⟨r, hr, rfl, ha⟩ := hy
  obtain ⟨s, hs, hsx, sub, _⟩ := moveStart hr e
  refine ⟨s, hs, hsx, fun i => ?_⟩
  rcases sub (mem_range_self i) with h | ⟨j, h⟩
  · exact h.symm ▸ hx
  · exact h ▸ ha j

-- B is the union of the completed rays, A the finite set we must not disturb.
-- The zone is reached from B outside A without touching the missed ray r.
private inductive Zone (G : SimpleGraph V) (A B : Set V) (r : ℕ → V) : V → Prop
  | base {x} : x ∈ B → x ∉ A → Zone G A B r x
  | step {x y} : Zone G A B r x → G.Adj x y → y ∉ A → y ∉ range r → Zone G A B r y

variable {A B : Set V} {x : V}

private theorem zone_outside (hd : ∀ i, r i ∉ B) (hx : Zone G A B r x) : x ∉ range r := by
  cases hx with
  | base hb _ => rintro ⟨i, rfl⟩; exact hd i hb
  | step _ _ _ hy => exact hy

-- Carry a prescribed suffix back through the zone to the first vertex of B.
private theorem connectZone {t : ℕ → V} (ht : ∀ i, ¬Zone G A B r (t i))
    (hx : Zone G A B r x) (hs : IsEndRay G o s) (e : G.Adj x (s 0))
    (hb : ∀ i, s i ∉ B) (h : Suffix s t) :
    ∃ y ∈ B, y ∉ A ∧ ∃ w, IsEndRay G o w ∧ G.Adj y (w 0) ∧ (∀ i, w i ∉ B) ∧ Suffix w t := by
  induction hx generalizing s with
  | base hy ha => exact ⟨_, hy, ha, s, hs, e, hb, h⟩
  | @step u y hu eu ha hnot ih =>
    by_cases hy : y ∈ B
    · exact ⟨_, hy, ha, s, hs, e, hb, h⟩
    obtain ⟨w, hw, hw0, sub, keep⟩ := moveStart hs e
    refine ih hw (by rwa [hw0]) (fun i => ?_) (keep t h ?_)
    · rcases sub (mem_range_self i) with h' | ⟨j, h'⟩
      · exact h'.symm ▸ hy
      · exact h' ▸ hb j
    · rintro ⟨i, hi⟩
      exact ht i (hi.symm ▸ Zone.step hu eu ha hnot)

private def Frontier (G : SimpleGraph V) (A B : Set V) (r : ℕ → V) (p : ℕ) : Prop :=
  ∃ x, Zone G A B r x ∧ G.Adj x (r p)

private theorem frontier_exists (ho : IsRay G o) (hr : IsEndRay G o r)
    (hA : A.Finite) (hd : ∀ i, r i ∉ B) (hs : IsEndRay G o s) (hb : ∀ i, s i ∈ B) :
    ∃ p, Frontier G A B r p := by
  obtain ⟨i, j, hi, h⟩ := joinEnds ho hs hr hA.toFinset
  by_contra hn
  have hz : Zone G A B r (s i) := .base (hb i) (by simpa using hi)
  have propagate {y : V} (h' : Link G hA.toFinset (s i) y) : Zone G A B r y := by
    induction h' with
    | refl => exact hz
    | tail _ e ih =>
      refine .step ih e.2.2 (by simpa using e.2.1) ?_
      rintro ⟨k, hk⟩
      exact hn ⟨k, _, ih, by rw [hk]; exact e.2.2⟩
  exact zone_outside hd (propagate h) (mem_range_self j)

-- If a ray from a vertex outside the zone reaches the zone, the last step into it
-- must come from r at or beyond the first frontier. Here those vertices up to p are
-- forbidden, so we can turn onto the tail of r and never enter the zone.
private theorem avoidZone (hr : IsEndRay G o r) (hd : ∀ i, r i ∉ B) (ha : ∀ i, r i ∉ A)
    {p k : ℕ} (hkp : k ≤ p) (hp : ∀ j, Frontier G A B r j → p ≤ j)
    (h : Escape G o (A ∪ r '' Icc k p) (r 0)) :
    Escape G o ((A ∪ {x | Zone G A B r x}) ∪ r '' Icc k p) (r 0) := by
  obtain ⟨s, hs, h0, hfree⟩ := h
  let S := (A ∪ {x | Zone G A B r x}) ∪ r '' Icc k p
  have hstart : ¬Zone G A B r (s 0) := fun hz => zone_outside hd hz ⟨0, h0.symm⟩
  rw [← h0]
  by_cases hex : ∃ n, Zone G A B r (s n)
  · classical
    have aux (n : ℕ) (hz : Zone G A B r (s n))
        (hmin : ∀ m < n, ¬Zone G A B r (s m)) : Escape G o S (s 0) := by
      cases n with
      | zero => exact (hstart hz).elim
      | succ n =>
        have e := (hs.1.2 n).symm
        have hmem : s n ∈ range r := by
          by_contra hn
          exact hmin n (by omega) (.step hz e (fun h' => hfree n (.inl h')) hn)
        obtain ⟨j, hj⟩ := hmem
        have hle := hp j ⟨_, hz, by rwa [hj]⟩
        have hjp : p < j := by
          by_contra! h'
          exact hfree n (.inr ⟨j, ⟨le_trans hkp hle, h'⟩, hj⟩)
        have hesc : Escape G o S (s n) := by
          refine ⟨_, dropRay hr j, hj, fun i h' => ?_⟩
          rcases h' with (h' | h') | ⟨l, hl, he⟩
          · exact ha _ h'
          · exact zone_outside hd h' (mem_range_self _)
          · have := hr.1.1 he
            have := hl.2
            omega
        have back (m : ℕ) (hm : m ≤ n) (he : Escape G o S (s m)) : Escape G o S (s 0) := by
          induction m with
          | zero => exact he
          | succ m ih =>
            refine ih (by omega) (he.step (hs.1.2 m) ?_)
            rintro ((hm' | hm') | hm')
            · exact hfree m (.inl hm')
            · exact hmin m (by omega) hm'
            · exact hfree m (.inr hm')
        exact back n le_rfl hesc
    exact aux (Nat.find hex) (Nat.find_spec hex) (fun _ => Nat.find_min hex)
  refine ⟨s, hs, rfl, fun i => ?_⟩
  rintro ((h' | h') | h')
  · exact hfree i (.inl h')
  · exact hex ⟨i, h'⟩
  · exact hfree i (.inr h')

-- Follow r backwards from p to k, then take an escape from k which avoids that segment.
private theorem turnBack {S : Set V} (hr : IsRay G r) (ha : ∀ i, r i ∉ S) {k p : ℕ}
    (hkp : k ≤ p) (he : Escape G o (S ∪ r '' Ioc k p) (r k)) :
    ∃ t, IsEndRay G o t ∧ t 0 = r p ∧ (∀ i, t i ∉ S) ∧ r '' Icc k p ⊆ range t := by
  suffices ∀ n, k ≤ n → n ≤ p → ∃ t, IsEndRay G o t ∧ t 0 = r n ∧
      (∀ i, t i ∉ S ∪ r '' Ioc n p) ∧ r '' Icc k n ⊆ range t by
    obtain ⟨t, ht, h0, ha', hsub⟩ := this p hkp le_rfl
    exact ⟨t, ht, h0, fun i h => ha' i (.inl h), hsub⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨t, ht, h0, ht'⟩ := he
    intro _
    refine ⟨t, ht, h0, ht', ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨0, by rw [le_antisymm hj.2 hj.1, h0]⟩
  | succ n hn ih =>
    intro hnp
    obtain ⟨t, ht, h0, ht', hsub⟩ := ih (by omega)
    have e : G.Adj (r (n + 1)) (t 0) := by rw [h0]; exact (hr.2 n).symm
    obtain ⟨s, hs, hs0, sub, keep⟩ := moveStart ht e
    obtain ⟨l, hl⟩ := keep t ⟨0, by simp⟩ (by
      rintro ⟨i, hi⟩
      exact ht' i (.inr ⟨_, ⟨Nat.lt_succ_self n, hnp⟩, hi.symm⟩))
    refine ⟨s, hs, hs0, fun i => ?_, ?_⟩
    · rcases sub (mem_range_self i) with h | ⟨j, h⟩
      · rw [h]
        rintro (h' | ⟨j, hj, heq⟩)
        · exact ha _ h'
        · exact hj.1.ne' (hr.1 heq)
      · rw [← h]
        rintro (h' | ⟨m, hm, heq⟩)
        · exact ht' j (.inl h')
        · exact ht' j (.inr ⟨_, ⟨lt_trans (Nat.lt_succ_self n) hm.1, hm.2⟩, heq⟩)
    · rintro _ ⟨j, hj, rfl⟩
      rcases hj.2.eq_or_lt with h | h
      · exact ⟨0, by rw [h, hs0]⟩
      obtain ⟨i, hi⟩ := hsub ⟨j, ⟨hj.1, Nat.le_of_lt_succ h⟩, rfl⟩
      exact ⟨l + i, (hl i).trans hi⟩

-- With p the first frontier, choose the least k permitting the turn. Then the
-- segment [k,p] together with A blocks every escape from r 0.
private theorem blockingSegment (hr : IsEndRay G o r) (hd : ∀ i, r i ∉ B)
    (ha : ∀ i, r i ∉ A) {p : ℕ} (hp : ∀ j, Frontier G A B r j → p ≤ j) :
    ∃ k ≤ p, ¬Escape G o (A ∪ r '' Icc k p) (r 0) ∧
      Escape G o ((A ∪ {x | Zone G A B r x}) ∪ r '' Ioc k p) (r k) := by
  classical
  let S := A ∪ {x | Zone G A B r x}
  have hs (i) : r i ∉ S := by
    rintro (h | h)
    · exact ha i h
    · exact zone_outside hd h (mem_range_self _)
  have hex : ∃ k, k ≤ p ∧ Escape G o (S ∪ r '' Ioc k p) (r k) := by
    refine ⟨p, le_rfl, _, dropRay hr p, rfl, fun i => ?_⟩
    rintro (h | ⟨j, hj, _⟩)
    · exact hs _ h
    · exact hj.1.not_ge hj.2
  let k := Nat.find hex
  obtain ⟨hk, he⟩ := Nat.find_spec hex
  refine ⟨k, hk, ?_, he⟩
  intro h
  have h0 := avoidZone hr hd ha hk hp h
  have hpos : 0 < k := by
    by_contra! h'
    obtain ⟨t, _, ht, ht'⟩ := h0
    exact ht' 0 (.inr ⟨0, ⟨h', Nat.zero_le _⟩, ht.symm⟩)
  have back (n : ℕ) (hn : n < k) : Escape G o (S ∪ r '' Icc k p) (r n) := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      refine (ih (by omega)).step (hr.1.2 n).symm ?_
      rintro (h' | ⟨i, hi, hi'⟩)
      · exact hs _ h'
      · exact hn.not_ge ((hr.1.1 hi') ▸ hi.1)
  obtain ⟨t, ht, ht0, ht'⟩ := back (k - 1) (by omega)
  refine Nat.find_min hex (show k - 1 < k by omega) ⟨(Nat.sub_le k 1).trans hk,
    t, ht, ht0, fun i => ?_⟩
  rintro (h' | ⟨j, hj, hj'⟩)
  · exact ht' i (.inl h')
  · have := hj.1
    exact ht' i (.inr ⟨j, ⟨by omega, hj.2⟩, hj'⟩)

private theorem reroute (ho : IsRay G o) (hr : IsEndRay G o r) (hA : A.Finite)
    (hAB : A ⊆ B) (hd : ∀ i, r i ∉ B) (hs : IsEndRay G o s) (hb : ∀ i, s i ∈ B) :
    ∃ y ∈ B, y ∉ A ∧ ∃ w, IsEndRay G o w ∧ G.Adj y (w 0) ∧ (∀ i, w i ∉ B) ∧
      ∃ M : Set V, M.Finite ∧ M ⊆ range w ∧ ¬Escape G o (A ∪ M) (r 0) := by
  classical
  have ha (i) : r i ∉ A := fun h => hd i (hAB h)
  have hex := frontier_exists ho hr hA hd hs hb
  let p := Nat.find hex
  obtain ⟨x, hx, e⟩ := Nat.find_spec hex
  obtain ⟨k, hk, hblock, he⟩ := blockingSegment hr hd ha (p := p) (fun _ => Nat.find_min' hex)
  have hfree (i) : r i ∉ A ∪ {x | Zone G A B r x} := by
    rintro (h | h)
    · exact ha i h
    · exact zone_outside hd h (mem_range_self _)
  obtain ⟨t, ht, ht0, ht', hsub⟩ := turnBack hr.1 hfree hk he
  have hz (i) : ¬Zone G A B r (t i) := fun h => ht' i (.inr h)
  have htB (i) : t i ∉ B := fun h => hz i (.base h (fun a => ht' i (.inl a)))
  obtain ⟨y, hy, hy', w, hw, ew, hw', l, hl⟩ :=
    connectZone hz hx ht (by rw [ht0]; exact e) htB ⟨0, by simp⟩
  refine ⟨y, hy, hy', w, hw, ew, hw', _, (finite_Icc k p).image r, ?_, hblock⟩
  intro v hv
  obtain ⟨i, hi⟩ := hsub hv
  exact ⟨l + i, (hl i).trans hi⟩

/-! ## Finite restrictions of disjoint families -/

variable {I : Type} {b : I → V} {f : I × ℕ → V}

private structure Valid (G : SimpleGraph V) (o : ℕ → V) (b : I → V) (f : I × ℕ → V) : Prop where
  inj : Injective f
  start : ∀ i, f (i, 0) = b i
  ends : ∀ i, IsEndRay G o (fun n => f (i, n))

-- Replace everything after (i,n) with a fresh ray w.
private theorem splice (hf : Valid G o b f) (i : I) (n : ℕ) {w : ℕ → V}
    (hw : IsEndRay G o w) (e : G.Adj (f (i, n)) (w 0)) (hd : ∀ j, w j ∉ range f) :
    ∃ g, Valid G o b g ∧ range w ⊆ range g ∧
      ∀ p : I × ℕ, (p.1 = i → p.2 ≤ n) → g p = f p := by
  classical
  let g (p : I × ℕ) := if p.1 = i ∧ n < p.2 then w (p.2 - (n + 1)) else f p
  have old (p : I × ℕ) (h : p.1 = i → p.2 ≤ n) : g p = f p :=
    ite_eq_right fun hp => hp.2.not_ge (h hp.1)
  have fresh (j : ℕ) : g (i, n + 1 + j) = w j := by simp [g, show n < n + 1 + j by omega]
  have inj : Injective g := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ heq
    simp only [g] at heq
    split at heq <;> rename_i h <;> split at heq <;> rename_i h'
    · have := hw.1.1 heq
      exact Prod.ext (h.1.trans h'.1.symm) (by dsimp; omega)
    · exact (hd _ ⟨_, heq.symm⟩).elim
    · exact (hd _ ⟨_, heq⟩).elim
    · exact hf.inj heq
  refine ⟨g, ⟨inj, fun a => (old (a, 0) (fun _ => Nat.zero_le _)).trans (hf.start a), ?_⟩,
    ?_, old⟩
  · intro a
    by_cases ha : a = i
    · subst a
      apply extendRay hw _ (n + 1) fresh
      refine ⟨fun _ _ h => congrArg Prod.snd (inj h), fun j => ?_⟩
      change G.Adj (g (i, j)) (g (i, j + 1))
      rcases lt_trichotomy j n with h | rfl | h
      · rw [old (i, j) (fun _ => h.le), old (i, j + 1) (fun _ => h)]
        exact (hf.ends i).1.2 j
      · rw [old (i, j) (fun _ => le_rfl), fresh 0]
        exact e
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [fresh k, Nat.add_assoc, fresh]
        exact hw.1.2 k
    · have heq : (fun n => g (a, n)) = (fun n => f (a, n)) :=
        funext fun j => old (a, j) (fun h => (ha h).elim)
      rw [heq]
      exact hf.ends a
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, fresh j⟩

-- A stage locks finitely many coordinates, with f witnessing simultaneous extendibility.
private structure Stage (G : SimpleGraph V) (o : ℕ → V) (b : I → V) where
  f : I × ℕ → V
  valid : Valid G o b f
  locked : Set (I × ℕ)
  finite : locked.Finite

private instance instPreorderStage : Preorder (Stage G o b) where
  le a c := a.locked ⊆ c.locked ∧ EqOn c.f a.f a.locked
  le_refl _ := ⟨Subset.rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hac hcd :=
    ⟨hac.1.trans hcd.1, fun _ h => (hcd.2 (hac.1 h)).trans (hac.2 h)⟩

private def Blocks (a : Stage G o b) (v : V) : Prop := ¬Escape G o (a.f '' a.locked) v

-- Even when b has infinite range, only finitely many prefixes need protection:
-- an untouched start is itself a legitimate place to attach the new tail.
private theorem canBlock [Nonempty I] (ho : IsRay G o) (a : Stage G o b)
    (hf : Valid G o b f) (hfix : EqOn f a.f a.locked) (hr : IsEndRay G o r)
    (hd : ∀ i, r i ∉ range f) : ∃ c ≥ a, Blocks c (r 0) := by
  let L := ⋃ p ∈ a.locked, (fun j => (p.1, j)) '' Iic p.2
  have hL : L.Finite := a.finite.biUnion fun p _ => (finite_Iic p.2).image _
  have hin : a.locked ⊆ L := fun p hp => mem_iUnion₂.mpr ⟨p, hp, p.2, self_mem_Iic, rfl⟩
  let i₀ := Classical.arbitrary I
  obtain ⟨_, ⟨⟨i, n⟩, rfl⟩, hn, w, hw, e, hw', M, hm, hsub, hblock⟩ :=
    reroute ho hr (hL.image f) (image_subset_range _ _) hd (hf.ends i₀)
      (fun j => mem_range_self (i₀, j))
  obtain ⟨g, hg, hnew, hold⟩ := splice hf i n hw e hw'
  have hagree : EqOn g f L := by
    intro p hp
    refine hold p (fun he => ?_)
    obtain ⟨q, hq, j, hj, rfl⟩ := mem_iUnion₂.mp hp
    by_contra! h
    apply hn
    exact ⟨(i, n), mem_iUnion₂.mpr ⟨q, hq, n, le_trans (le_of_lt h) hj,
      Prod.ext he rfl⟩, rfl⟩
  let c : Stage G o b := ⟨g, hg, L ∪ g ⁻¹' M, hL.union (hm.preimage hg.inj.injOn)⟩
  refine ⟨c, ⟨hin.trans subset_union_left, fun p hp => (hagree (hin hp)).trans (hfix hp)⟩, ?_⟩
  have hcover : f '' L ∪ M ⊆ g '' c.locked := by
    rintro v (⟨p, hp, rfl⟩ | hv)
    · exact ⟨p, Or.inl hp, hagree hp⟩
    · obtain ⟨p, rfl⟩ := hnew (hsub hv)
      exact ⟨p, Or.inr hv, rfl⟩
  rintro ⟨t, ht, ht0, ht'⟩
  exact hblock ⟨t, ht, ht0, fun i h => ht' i (hcover h)⟩

private def Decides (a : Stage G o b) (v : V) : Prop :=
  Blocks a v ∨ ¬∃ c ≥ a, Blocks c v

private def Progress (a : Stage G o b) (W : Set V) (p : I × ℕ) : Prop :=
  p ∈ a.locked ∧ ∃ j ≥ p.2, (p.1, j) ∈ a.locked ∧ a.f (p.1, j) ∈ W

-- There are two kinds of requirement. Either lock a coordinate and a later marker,
-- or decide whether a marker can be blocked. Each can be met above any given stage.
private theorem meetRequirements [Countable I] {W : Set V} (hc : W.Countable)
    (hit : ∀ s, IsEndRay G o s → ∃ i, s i ∈ W) (hf : Valid G o b f) :
    ∃ J : Order.Ideal (Stage G o b),
      (∀ p, ∃ a ∈ J, Progress a W p) ∧ ∀ v ∈ W, ∃ a ∈ J, Decides a v := by
  classical
  let a₀ : Stage G o b := ⟨f, hf, ∅, finite_empty⟩
  have prog (p : I × ℕ) : IsCofinal {a : Stage G o b | Progress a W p} := by
    intro a
    obtain ⟨j, hj⟩ := hit _ (dropRay (a.valid.ends p.1) p.2)
    let c : Stage G o b := ⟨a.f, a.valid, insert p (insert (p.1, p.2 + j) a.locked),
      (a.finite.insert _).insert _⟩
    exact ⟨c, ⟨Or.inl rfl, p.2 + j, Nat.le_add_right _ _, Or.inr (Or.inl rfl), hj⟩,
      fun _ h => Or.inr (Or.inr h), fun _ _ => rfl⟩
  have dec (v : V) : IsCofinal {a : Stage G o b | Decides a v} := by
    intro a
    by_cases h : ∃ c ≥ a, Blocks c v
    · obtain ⟨c, hle, hc⟩ := h
      exact ⟨c, Or.inl hc, hle⟩
    · exact ⟨a, Or.inr h, le_rfl⟩
  let D : (I × ℕ) ⊕ W → Order.Cofinal (Stage G o b) :=
    Sum.elim (fun p => ⟨_, prog p⟩) (fun v => ⟨_, dec v.val⟩)
  let : Countable W := hc.to_subtype
  let : Encodable ((I × ℕ) ⊕ W) := Encodable.ofCountable _
  refine ⟨Order.idealOfCofinals a₀ D, fun p => ?_, fun v hv => ?_⟩
  · obtain ⟨a, h, ha⟩ := Order.cofinal_meets_idealOfCofinals a₀ D (.inl p)
    exact ⟨a, ha, h⟩
  · obtain ⟨a, h, ha⟩ := Order.cofinal_meets_idealOfCofinals a₀ D (.inr ⟨v, hv⟩)
    exact ⟨a, ha, h⟩

-- Directedness makes the value of each locked coordinate independent of the
-- witness stage and lets us check any two coordinates in a common family.
private theorem assemble {D : Set (ℕ → V)} (he : ∀ s ∈ D, IsEndRay G o s)
    (hp : PairwiseDisjointRays D) (J : Order.Ideal (Stage G o b))
    (hprog : ∀ p, ∃ a ∈ J, Progress a (⋃ s ∈ D, range s) p) :
    ∃ g, Valid G o b g ∧ ∀ a ∈ J, EqOn g a.f a.locked := by
  choose a ha h using hprog
  let g (p : I × ℕ) := (a p).f p
  have fixes (c) (hc : c ∈ J) : EqOn g c.f c.locked := by
    intro p hp
    obtain ⟨d, _, hd, hd'⟩ := J.directed _ (ha p) _ hc
    exact (hd.2 (h p).1).symm.trans (hd'.2 hp)
  have both (p q : I × ℕ) : ∃ c : Stage G o b, g p = c.f p ∧ g q = c.f q := by
    obtain ⟨c, hc, hp, hq⟩ := J.directed _ (ha p) _ (ha q)
    exact ⟨c, fixes c hc (hp.1 (h p).1), fixes c hc (hq.1 (h q).1)⟩
  have inj : Injective g := by
    intro p q e
    obtain ⟨c, hp, hq⟩ := both p q
    exact c.valid.inj (hp.symm.trans (e.trans hq))
  refine ⟨g, ⟨inj, fun i => (a (i, 0)).valid.start i, fun i => ?_⟩, fixes⟩
  apply markerCriterion he hp
  · refine ⟨fun _ _ e => congrArg Prod.snd (inj e), fun n => ?_⟩
    obtain ⟨c, hn, hn'⟩ := both (i, n) (i, n + 1)
    change G.Adj (g (i, n)) (g (i, n + 1))
    rw [hn, hn']
    exact (c.valid.ends i).1.2 n
  · intro n
    obtain ⟨j, hj, hj', hw⟩ := (h (i, n)).2
    exact ⟨j, hj, (fixes _ (ha (i, n)) hj').symm ▸ hw⟩

private theorem buildFamily [Countable I] [Nonempty I] (ho : IsRay G o) (hf : Valid G o b f)
    {D : Set (ℕ → V)} (hc : D.Countable) (he : ∀ s ∈ D, IsEndRay G o s)
    (hp : PairwiseDisjointRays D) (hd : Devours G o D) :
    ∃ g, Valid G o b g ∧ ∀ s, IsEndRay G o s → ∃ i, s i ∈ range g := by
  let W := ⋃ s ∈ D, range s
  have hw : W.Countable := hc.biUnion fun s _ => countable_range s
  have hit (s) (hs : IsEndRay G o s) : ∃ i, s i ∈ W := by
    obtain ⟨t, ht, i, j, hij⟩ := hd s hs
    exact ⟨i, mem_iUnion₂.mpr ⟨t, ht, j, hij.symm⟩⟩
  obtain ⟨J, hprog, hdec⟩ := meetRequirements hw hit hf
  obtain ⟨g, hg, hfix⟩ := assemble he hp J hprog
  refine ⟨g, hg, fun s hs => ?_⟩
  by_contra hn
  obtain ⟨k, hk⟩ := hit s hs
  obtain ⟨a, ha, h⟩ := hdec _ hk
  have miss (i) : s (k + i) ∉ range g := fun h' => hn ⟨_, h'⟩
  rcases h with h | h
  · refine h ⟨_, dropRay hs k, rfl, fun i hi => ?_⟩
    obtain ⟨p, hp, e⟩ := hi
    exact miss i ⟨p, (hfix a ha hp).trans e⟩
  · exact h (canBlock ho a hg (hfix a ha) (dropRay hs k) miss)

/--
Resolved true: Gollin and Heuer proved (Theorem 1) that for every countable end `ω` and every set
`R` of disjoint `ω`-rays there is a set of disjoint `ω`-rays with the same start vertices that
devours `ω`, confirming Georgakopoulos's conjecture (the case of infinite `R`). Source: Open Problem
Garden, End-Devouring Rays (node 735; A. Georgakopoulos),
http://www.openproblemgarden.org/op/end_devouring_rays; resolution: J. P. Gollin and K. Heuer,
Infinite end-devouring sets of rays with prescribed start vertices, Discrete Math. 341 (2018),
2117-2120, doi:10.1016/j.disc.2018.04.012; arXiv:1704.06577, Theorem 1: let G be a graph, ω a
countable end of G and R any set of disjoint ω-rays; then there is a set R' of disjoint ω-rays that
devours ω and the start vertices of the rays in R and R' are the same; the abstract and introduction
say this confirms Georgakopoulos's conjecture [3, Problem 1],
https://doi.org/10.1016/j.disc.2018.04.012.
-/
public theorem endDevouringRays_holds : endDevouringRays := by
  -- The counting argument needs only a countable cover by vertex sequences, not
  -- that the members of D₀ are end-rays. The disjoint markers come from D instead.
  -- Infinitude of R supplies the nonemptiness needed to make a connection in canBlock.
  rintro V G o ho ⟨D₀, hc, _, hd⟩ R hi he hp
  obtain ⟨D, heD, hpD, hdD⟩ := maximalFamily G o
  have hcD := disjoint_countable hc hd heD hpD
  let : Countable R := (disjoint_countable hc hd he hp).to_subtype
  let : Nonempty R := hi.nonempty.to_subtype
  have hf : Valid G o (fun i : R => i.val 0) (fun p : R × ℕ => p.1.val p.2) :=
    ⟨jointInjective he hp, fun _ => rfl, fun i => he i i.property⟩
  obtain ⟨g, hg, hhit⟩ := buildFamily ho hf hcD heD hpD hdD
  let F (i : R) (n : ℕ) := g (i, n)
  refine ⟨range F, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hg.ends i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨n, h⟩
    exact hij (congrArg F (congrArg Prod.fst (hg.inj h.symm)))
  · intro s hs
    obtain ⟨k, ⟨i, n⟩, e⟩ := hhit s hs
    exact ⟨F i, mem_range_self i, k, n, e.symm⟩
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.property, (hg.start i).symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨F ⟨s, hs⟩, mem_range_self _, hg.start ⟨s, hs⟩⟩

end MathlibExt.GraphTheory.EndDevouringRaysOpenGardenProblem735Wanted
