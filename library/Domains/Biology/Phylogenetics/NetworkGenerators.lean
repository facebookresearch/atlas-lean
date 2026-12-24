/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CherryCoverCharacterization
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Tactic.Linarith

/-!
# Phylogenetic network generators and the network classes they produce

Janssen and Liu compare generators that grow a rooted binary phylogenetic network from a single
leaf by local events at its current leaves: *speciation* (a leaf becomes a cherry), *extinction*
(a leaf is removed) and three reticulations at two leaves, named after the shapes they draw:
*y-type* (merging), *n-type* (horizontal gene transfer or introgression) and *m-type* (hybrid
speciation). This file defines these events, the networks that finitely many of them produce,
and binary tree-child networks with a temporal labelling.

## Main definitions

* `Event`: the five kinds of events.
* `Step`: one event, as a relation between the arc sets before and after it.
* `Generated`: the networks that finitely many events of given kinds produce from a planted
  single-leaf tree.
* `IsTemporalTreeChild`: binary tree-child networks with a temporal labelling.

The source's four statements about the generated classes (its Lemmas B.1–B.4) are stated
together in `WantedExt.Biology.Phylogenetics.NetworkGeneratorsWanted.generated_network_classes`.
Its Lemma B.2 and the first half of its Lemma B.3 are proved here: `orchard_of_generated`
(speciation and n-type events generate only orchard networks) and
`isTemporalTreeChild_of_generated` (speciation and m-type events generate only binary temporal
tree-child networks). `Generated.mono` says that allowing more kinds of events generates at
least the same networks.

## Implementation notes

Networks are those of `Phylogenetics.CherryCover`: a finite set of arcs between names of a type
`V`, read as a planted network with root `ρ`, which has no parent and one child; orchard
networks are `Phylogenetics.CherryCover.Orchard`, whose reductions end at a planted single-leaf
tree. The networks of the sources have no such root arc: the orchard networks of Janssen and Liu
reduce to a single vertex (§2.1.4), their generators start from a single leaf (Algorithm 5),
and the root of the networks of Borst, van Iersel, Jones and Kelk has an out-degree other than
one (§2.2). Binary networks and tree-child networks are written out where they are used, as
`IsNetwork` together with a bound of three on the number of arcs at each vertex, and as the
existence of a child with at most one parent.

The events use the names of the leaves they act on and give every new vertex a name that no arc
uses yet. Speciation, n-type and m-type events subdivide the arcs entering the leaves they act on,
so those leaves keep their names, and the new internal vertices and new leaves get new names. A
y-type event at leaves `x` and `y` makes `x` the reticulation, with `y` as its only child.

Arcs form a set, so a network has no parallel arcs. A y-type event therefore needs leaves with
different parents, since gluing two sibling leaves would give two parallel arcs. An extinction is
taken only where its result is a network again: the leaf's parent is a tree vertex, which is
suppressed (its other child is joined to its parent), and that parent's parent is not already a
parent of the other child. In the source's Algorithm 5 an extinct leaf stays in the network and
only stops being extant; the substitution in its proof of Lemma B.4 (a y-type event as an n-type
event followed by one extinction, or as an m-type event followed by two) needs extinct leaves
removed and their parents suppressed, as the extinctions here do.

## References

* [R. Janssen and P. Liu, *Comparing the topology of phylogenetic network
  generators*][janssen2021generators]
* [S. Borst, L. van Iersel, M. Jones and S. Kelk, *New FPT algorithms for finding the temporal
  hybridization number for sets of phylogenetic trees*][borst2020temporal]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.NetworkGenerators

open Phylogenetics.CherryCover

/-- **The events of a phylogenetic network generator.** Speciation, extinction, and the
reticulations of y-type (merging), n-type (horizontal gene transfer or introgression) and m-type
(hybrid speciation).

Source: [R. Janssen and P. Liu, *Comparing the topology of phylogenetic network generators*
(§2.3 and Figure 1, p. 4; Appendix B, pp. 19–20)][janssen2021generators]. -/
inductive Event where
  /-- Speciation: a leaf becomes a cherry. -/
  | speciation
  /-- Extinction: a leaf is removed. -/
  | extinction
  /-- A y-type reticulation (merging): two leaves become one reticulation with one leaf child. -/
  | yType
  /-- An n-type reticulation (horizontal gene transfer or introgression). -/
  | nType
  /-- An m-type reticulation (hybrid speciation). -/
  | mType

variable {V : Type*} [DecidableEq V]

/-- **One event of a phylogenetic network generator.** For finite sets $G$ and $H$ of arcs
$(u, v)$ between names in a type $V$, $H$ is obtained from $G$ by one event of a kind $e$ when
the clause of that kind below holds, where a *leaf* of $G$ is a name $x$ with no arc out of $x$,
and a *new* name is one that no arc of $G$ uses.

* Speciation: for an arc $(p, x) \in G$ into a leaf $x$ and two distinct new names $s$ and $a$,
  the arc $(p, x)$ is replaced by $(p, s)$, $(s, x)$ and $(s, a)$.
* Extinction: for arcs $(p, s), (s, x), (s, w) \in G$ with $x \ne w$, $x$ a leaf and
  $(p, w) \notin G$, the arcs $(p, s)$, $(s, x)$ and $(s, w)$ are replaced by $(p, w)$.
* y-type: for arcs $(p, x), (q, y) \in G$ into leaves $x \ne y$ with $p \ne q$, the arc $(q, y)$
  is replaced by $(q, x)$ and $(x, y)$.
* n-type: for arcs $(p, x), (q, y) \in G$ into leaves $x \ne y$ and two distinct new names $s$
  and $t$, the arcs $(p, x)$ and $(q, y)$ are replaced by $(p, s)$, $(s, x)$, $(q, t)$, $(t, y)$
  and the horizontal arc $(s, t)$.
* m-type: for arcs $(p, x), (q, y) \in G$ into leaves $x \ne y$ and four distinct new names
  $s, t, r, z$, the arcs $(p, x)$ and $(q, y)$ are replaced by $(p, s)$, $(s, x)$, $(q, t)$,
  $(t, y)$, $(s, r)$, $(t, r)$ and $(r, z)$.

Source: introduced here, for the speciation, extinction and y-, n- and m-type reticulation events
of [R. Janssen and P. Liu, *Comparing the topology of phylogenetic network generators* (§2.3 and
Figure 1, p. 4; Algorithm 5, p. 18; Appendix B, pp. 19–20)][janssen2021generators]. -/
inductive Step : Event → Finset (V × V) → Finset (V × V) → Prop where
  /-- Speciation at the leaf `x`, whose parent is `p`, with new names `s` and `a`. -/
  | speciation {G : Finset (V × V)} {p x s a : V} (hpx : (p, x) ∈ G) (hx : children G x = ∅)
      (hs : s ∉ G.image Prod.fst ∪ G.image Prod.snd)
      (ha : a ∉ G.image Prod.fst ∪ G.image Prod.snd) (hsa : s ≠ a) :
      Step .speciation G (insert (p, s) (insert (s, x) (insert (s, a) (G.erase (p, x)))))
  /-- Extinction of the leaf `x`, whose parent `s` has parent `p` and other child `w`. -/
  | extinction {G : Finset (V × V)} {p s x w : V} (hps : (p, s) ∈ G) (hsx : (s, x) ∈ G)
      (hsw : (s, w) ∈ G) (hx : children G x = ∅) (hxw : x ≠ w) (hpw : (p, w) ∉ G) :
      Step .extinction G (insert (p, w) (((G.erase (p, s)).erase (s, x)).erase (s, w)))
  /-- A y-type event at the leaves `x` and `y`, whose parents are `p` and `q`. -/
  | yType {G : Finset (V × V)} {p q x y : V} (hpx : (p, x) ∈ G) (hqy : (q, y) ∈ G)
      (hx : children G x = ∅) (hy : children G y = ∅) (hxy : x ≠ y) (hpq : p ≠ q) :
      Step .yType G (insert (q, x) (insert (x, y) (G.erase (q, y))))
  /-- An n-type event at the leaves `x` and `y`, whose parents are `p` and `q`, with new names
  `s` and `t`. -/
  | nType {G : Finset (V × V)} {p q x y s t : V} (hpx : (p, x) ∈ G) (hqy : (q, y) ∈ G)
      (hx : children G x = ∅) (hy : children G y = ∅) (hxy : x ≠ y)
      (hs : s ∉ G.image Prod.fst ∪ G.image Prod.snd)
      (ht : t ∉ G.image Prod.fst ∪ G.image Prod.snd) (hst : s ≠ t) :
      Step .nType G (insert (p, s) (insert (s, x) (insert (q, t) (insert (t, y)
        (insert (s, t) ((G.erase (p, x)).erase (q, y)))))))
  /-- An m-type event at the leaves `x` and `y`, whose parents are `p` and `q`, with new names
  `s`, `t`, `r` and `z`. -/
  | mType {G : Finset (V × V)} {p q x y s t r z : V} (hpx : (p, x) ∈ G) (hqy : (q, y) ∈ G)
      (hx : children G x = ∅) (hy : children G y = ∅) (hxy : x ≠ y)
      (hs : s ∉ G.image Prod.fst ∪ G.image Prod.snd)
      (ht : t ∉ G.image Prod.fst ∪ G.image Prod.snd)
      (hr : r ∉ G.image Prod.fst ∪ G.image Prod.snd)
      (hz : z ∉ G.image Prod.fst ∪ G.image Prod.snd) (hdist : [s, t, r, z].Nodup) :
      Step .mType G (insert (p, s) (insert (s, x) (insert (q, t) (insert (t, y)
        (insert (s, r) (insert (t, r) (insert (r, z) ((G.erase (p, x)).erase (q, y)))))))))

/-- **Networks generated by a set of events.** For a name $\rho$ in a type $V$ and a set $E$ of
kinds of events, a finite set $G$ of arcs between names in $V$ is generated by $E$ from the root
$\rho$ when it is obtained from a planted single-leaf tree $\{(\rho, x)\}$, $x \ne \rho$, by
finitely many events whose kinds lie in $E$. An event of kind $e$ takes a set of arcs to the set
obtained as follows, where a *leaf* is a name $x$ with no arc out of $x$, and a *new* name is
one that no arc uses.

* Speciation: for an arc $(p, x)$ into a leaf $x$ and two distinct new names $s, a$, the arc
  $(p, x)$ is replaced by $(p, s)$, $(s, x)$ and $(s, a)$.
* Extinction: for arcs $(p, s), (s, x), (s, w)$ with $x \ne w$, $x$ a leaf and $(p, w)$ not an
  arc, the arcs $(p, s)$, $(s, x)$ and $(s, w)$ are replaced by $(p, w)$.
* y-type: for arcs $(p, x), (q, y)$ into leaves $x \ne y$ with $p \ne q$, the arc $(q, y)$ is
  replaced by $(q, x)$ and $(x, y)$.
* n-type: for arcs $(p, x), (q, y)$ into leaves $x \ne y$ and two distinct new names $s, t$, the
  arcs $(p, x)$ and $(q, y)$ are replaced by $(p, s)$, $(s, x)$, $(q, t)$, $(t, y)$ and $(s, t)$.
* m-type: for arcs $(p, x), (q, y)$ into leaves $x \ne y$ and four distinct new names
  $s, t, r, z$, the arcs $(p, x)$ and $(q, y)$ are replaced by $(p, s)$, $(s, x)$, $(q, t)$,
  $(t, y)$, $(s, r)$, $(t, r)$ and $(r, z)$.

Source: introduced here, for the networks that the generators of [R. Janssen and P. Liu,
*Comparing the topology of phylogenetic network generators* (§2.3, p. 4; Algorithm 5, p. 18;
Appendix B, pp. 19–20)][janssen2021generators] grow from a single leaf. -/
inductive Generated (ρ : V) (E : Set Event) : Finset (V × V) → Prop where
  /-- The planted single-leaf tree with root `ρ` and leaf `x`. -/
  | single (x : V) (hx : x ≠ ρ) : Generated ρ E {(ρ, x)}
  /-- One more event of a kind in `E`. -/
  | step {e : Event} {G H : Finset (V × V)} (he : e ∈ E) (hG : Generated ρ E G)
      (hstep : Step e G H) : Generated ρ E H

/-- **Binary temporal tree-child networks.** A finite set $G$ of arcs between names in a type
$V$ is a binary temporal tree-child network with root $\rho$ when the following hold, where the
parents and children of a name $v$ are the names $u$ with $(u, v) \in G$ and with $(v, u) \in G$.

* $G$ is a binary planted network with root $\rho$: some map from names to the natural numbers
  increases strictly along every arc, $\rho$ has no parent and one child, every other name used
  by an arc is a leaf (one parent, no child), a tree vertex (one parent, two children) or a
  reticulation (two parents, one child).
* It is tree-child: every name with a child has a child with at most one parent, that is, a
  child that is not a reticulation.
* It has a temporal labelling: a map $\tau$ from names to the nonnegative reals with
  $\tau(u) = \tau(v)$ for every arc $(u, v)$ into a vertex $v$ with at least two parents and
  $\tau(u) < \tau(v)$ for every other arc $(u, v)$.

Source: introduced here, for the binary tree-child networks of [R. Janssen and P. Liu,
*Comparing the topology of phylogenetic network generators* (§2.1, p. 2, and §2.1.4,
p. 3)][janssen2021generators] and the temporal labellings of [S. Borst, L. van Iersel, M. Jones
and S. Kelk, *New FPT algorithms for finding the temporal hybridization number for sets of
phylogenetic trees* (§2.2, pp. 3–4)][borst2020temporal], which are defined there for networks
whose root has no parent and an out-degree other than one. -/
def IsTemporalTreeChild (ρ : V) (G : Finset (V × V)) : Prop :=
  IsNetwork ρ G ∧
    (∀ v ∈ G.image Prod.fst ∪ G.image Prod.snd, (parents G v).card + (children G v).card ≤ 3) ∧
    (∀ v ∈ G.image Prod.fst, ∃ w ∈ children G v, (parents G w).card ≤ 1) ∧
    ∃ τ : V → ℝ, (∀ v, 0 ≤ τ v) ∧ ∀ e ∈ G,
      (2 ≤ (parents G e.2).card → τ e.1 = τ e.2) ∧ ((parents G e.2).card ≤ 1 → τ e.1 < τ e.2)

-- Allowing more kinds of events generates at least the same networks.
theorem Generated.mono {ρ : V} {E F : Set Event} (hEF : E ⊆ F) {G : Finset (V × V)}
    (h : Generated ρ E G) : Generated ρ F G := by
  induction h with
  | single x hx => exact .single x hx
  | step he _ hstep ih => exact .step (hEF he) ih hstep

/-! ### Speciation and n-type events produce orchard networks -/

private theorem notMem_endpoints {G : Finset (V × V)} {s : V} :
    s ∉ G.image Prod.fst ∪ G.image Prod.snd ↔ ∀ e ∈ G, e.1 ≠ s ∧ e.2 ≠ s := by
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
  exact ⟨fun h e he => ⟨h.1 e he, h.2 e he⟩, fun h => ⟨fun e he => (h e he).1,
    fun e he => (h e he).2⟩⟩

private theorem fst_ne_of_children_eq_empty {G : Finset (V × V)} {x : V}
    (hx : children G x = ∅) {e : V × V} (he : e ∈ G) : e.1 ≠ x := by
  intro h
  have hmem : e.2 ∈ children G x := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h⟩, rfl⟩
  rw [hx] at hmem
  exact Finset.notMem_empty _ hmem

private theorem children_eq_empty {G : Finset (V × V)} {x : V} (h : ∀ e ∈ G, e.1 ≠ x) :
    children G x = ∅ := by
  unfold children
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  exact h

private theorem mem_picks {G : Finset (V × V)} {e f : V × V} (he : e ∈ G) (hf : f ∈ G)
    (he' : children G e.2 = ∅) (hf' : children G f.2 = ∅) (hne : e.2 ≠ f.2)
    (h : e.1 = f.1 ∨ (2 ≤ (parents G e.1).card ∧ (f.1, e.1) ∈ G)) : (e, f) ∈ picks G := by
  unfold picks
  refine Finset.mem_filter.mpr ⟨?_, hne, h⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨he, by simp [he']⟩,
    Finset.mem_filter.mpr ⟨hf, by simp [hf']⟩⟩

/-- Suppressing a vertex `s` that subdivides an arc `(p, x)` and touches no arc of `H` gives back
the arc `(p, x)`. -/
private theorem suppress_subdivision {H : Finset (V × V)} {p s x : V}
    (hs : ∀ e ∈ H, e.1 ≠ s ∧ e.2 ≠ s) (hps : p ≠ s) (hxs : x ≠ s) :
    suppress (insert (p, s) (insert (s, x) H)) s = insert (p, x) H := by
  have hpar : parents (insert (p, s) (insert (s, x) H)) s = {p} := by
    ext u
    simp only [parents, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨he | he | he, h2⟩, rfl⟩
      · rw [he]
      · rw [he] at h2
        exact absurd h2 hxs
      · exact absurd h2 (hs e he).2
    · rintro rfl
      exact ⟨(u, s), ⟨Or.inl rfl, rfl⟩, rfl⟩
  have hch : children (insert (p, s) (insert (s, x) H)) s = {x} := by
    ext u
    simp only [children, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨he | he | he, h1⟩, rfl⟩
      · rw [he] at h1
        exact absurd h1 hps
      · rw [he]
      · exact absurd h1 (hs e he).1
    · rintro rfl
      exact ⟨(s, u), ⟨Or.inr (Or.inl rfl), rfl⟩, rfl⟩
  have hprod : ({p} : Finset V).product ({x} : Finset V) = {(p, x)} :=
    Finset.singleton_product_singleton
  unfold suppress
  rw [hpar, hch, hprod]
  simp only [Finset.card_singleton, and_self, ite_true]
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨he | he | he, h1, h2⟩ | he)
    · rw [he] at h2
      exact absurd rfl h2
    · rw [he] at h1
      exact absurd rfl h1
    · exact Or.inr he
    · exact Or.inl he
  · rintro (he | he)
    · exact Or.inr he
    · exact Or.inl ⟨Or.inr (Or.inr he), hs e he⟩

-- Speciation and n-type events generate only orchard networks: the source's Lemma B.2. Each event
-- is undone by one reduction, a cherry for a speciation and a reticulated cherry for an n-type
-- event, so reading the events backwards reduces the network to the planted single-leaf tree.
theorem orchard_of_generated {ρ : V} {G : Finset (V × V)}
    (h : Generated ρ {Event.speciation, Event.nType} G) : Orchard ρ G := by
  induction h with
  | single x hx => exact .leaf x hx.symm
  | @step e K L he _ hstep ih =>
    cases hstep with
    | @speciation _ p x s a hpx hx hs ha hsa =>
      rw [notMem_endpoints] at hs ha
      have hps : p ≠ s := (hs _ hpx).1
      have hxs : x ≠ s := (hs _ hpx).2
      have hxa : x ≠ a := (ha _ hpx).2
      have hpx' : p ≠ x := fst_ne_of_children_eq_empty hx hpx
      refine Orchard.step (e := (s, a)) (f := (s, x)) ?_ ?_
      · refine mem_picks (by simp) (by simp) (children_eq_empty ?_) (children_eq_empty ?_)
          (Ne.symm hxa) (Or.inl rfl)
        · simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨(ha _ hpx).1, hsa, hsa, fun e he => (ha e (Finset.mem_of_mem_erase he)).1⟩
        · simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨hpx', Ne.symm hxs, Ne.symm hxs, fun e he =>
            fst_ne_of_children_eq_empty hx (Finset.mem_of_mem_erase he)⟩
      · have hsa_mem : (s, a) ∉ K.erase (p, x) := fun hmem =>
          (hs _ (Finset.mem_of_mem_erase hmem)).1 rfl
        have herase : (insert (p, s) (insert (s, x) (insert (s, a) (K.erase (p, x))))).erase
            (s, a) = insert (p, s) (insert (s, x) (K.erase (p, x))) := by
          rw [Finset.erase_insert_of_ne (by simp [hps]), Finset.erase_insert_of_ne
            (by simp [hxa]), Finset.erase_insert hsa_mem]
        simp only [pick, ↓reduceIte]
        rw [herase, suppress_subdivision (fun e he => hs e (Finset.mem_of_mem_erase he)) hps hxs,
          Finset.insert_erase hpx]
        exact ih
    | @nType _ p q x y s t hpx hqy hx hy hxy hs ht hst =>
      rw [notMem_endpoints] at hs ht
      have hps : p ≠ s := (hs _ hpx).1
      have hxs : x ≠ s := (hs _ hpx).2
      have hqs : q ≠ s := (hs _ hqy).1
      have hys : y ≠ s := (hs _ hqy).2
      have hpt : p ≠ t := (ht _ hpx).1
      have hxt : x ≠ t := (ht _ hpx).2
      have hqt : q ≠ t := (ht _ hqy).1
      have hyt : y ≠ t := (ht _ hqy).2
      have hpx' : p ≠ x := fst_ne_of_children_eq_empty hx hpx
      have hqx : q ≠ x := fst_ne_of_children_eq_empty hx hqy
      have hpy : p ≠ y := fst_ne_of_children_eq_empty hy hpx
      have hqy' : q ≠ y := fst_ne_of_children_eq_empty hy hqy
      have hH : ∀ e ∈ (K.erase (p, x)).erase (q, y), e ∈ K := fun e he =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
      refine Orchard.step (e := (t, y)) (f := (s, x)) ?_ ?_
      · refine mem_picks (by simp) (by simp) (children_eq_empty ?_) (children_eq_empty ?_)
          (Ne.symm hxy) (Or.inr ⟨?_, by simp⟩)
        · simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨hpy, Ne.symm hys, hqy', Ne.symm hyt, Ne.symm hys, fun e he =>
            fst_ne_of_children_eq_empty hy (hH e he)⟩
        · simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨hpx', Ne.symm hxs, hqx, Ne.symm hxt, Ne.symm hxs, fun e he =>
            fst_ne_of_children_eq_empty hx (hH e he)⟩
        · have hsub : ({q, s} : Finset V) ⊆ parents (insert (p, s) (insert (s, x) (insert (q, t)
              (insert (t, y) (insert (s, t) ((K.erase (p, x)).erase (q, y))))))) t := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            simp only [parents, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
            rcases hu with rfl | rfl
            · exact ⟨(u, t), ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
            · exact ⟨(u, t), ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩, rfl⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hqs] at hcard
          exact hcard
      · have hst_mem : (s, t) ∉ (K.erase (p, x)).erase (q, y) := fun hmem =>
          (hs _ (hH _ hmem)).1 rfl
        have herase : (insert (p, s) (insert (s, x) (insert (q, t) (insert (t, y)
            (insert (s, t) ((K.erase (p, x)).erase (q, y))))))).erase (s, t) =
            insert (q, t) (insert (t, y) (insert (p, s) (insert (s, x)
              ((K.erase (p, x)).erase (q, y))))) := by
          rw [Finset.erase_insert_of_ne (by simp [hps]), Finset.erase_insert_of_ne
            (by simp [hxt]), Finset.erase_insert_of_ne (by simp [hqs]),
            Finset.erase_insert_of_ne (by simp [Ne.symm hst]), Finset.erase_insert hst_mem]
          ext e
          simp only [Finset.mem_insert]
          tauto
        have hfresh_t : ∀ e ∈ insert (p, s) (insert (s, x) ((K.erase (p, x)).erase (q, y))),
            e.1 ≠ t ∧ e.2 ≠ t := by
          simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨⟨hpt, hst⟩, ⟨hst, hxt⟩, fun e he => ht e (hH e he)⟩
        have hfresh_s : ∀ e ∈ insert (q, y) ((K.erase (p, x)).erase (q, y)),
            e.1 ≠ s ∧ e.2 ≠ s := by
          simp only [Finset.mem_insert, forall_eq_or_imp]
          exact ⟨⟨hqs, hys⟩, fun e he => hs e (hH e he)⟩
        have hqy_mem : (q, y) ∈ K.erase (p, x) :=
          Finset.mem_erase.mpr ⟨by simp [hxy.symm], hqy⟩
        have hreorder : insert (q, y) (insert (p, s) (insert (s, x)
            ((K.erase (p, x)).erase (q, y)))) =
            insert (p, s) (insert (s, x) (insert (q, y) ((K.erase (p, x)).erase (q, y)))) := by
          ext e
          simp only [Finset.mem_insert]
          tauto
        simp only [pick, Ne.symm hst, ↓reduceIte]
        rw [herase, suppress_subdivision hfresh_t hqt hyt, hreorder,
          suppress_subdivision hfresh_s hps hxs, Finset.insert_erase hqy_mem,
          Finset.insert_erase hpx]
        exact ih
    | extinction => simp at he
    | yType => simp at he
    | mType => simp at he

/-! ### Speciation and m-type events produce temporal tree-child networks -/

private theorem mem_parents {G : Finset (V × V)} {u v : V} : u ∈ parents G v ↔ (u, v) ∈ G := by
  simp [parents]

private theorem mem_children {G : Finset (V × V)} {u v : V} :
    v ∈ children G u ↔ (u, v) ∈ G := by
  simp [children]

/-- In a network, a leaf has only the parent it is known to have. -/
private theorem parents_eq_of_leaf {ρ : V} {G : Finset (V × V)} (hN : IsNetwork ρ G)
    {p x : V} (hpx : (p, x) ∈ G) (hx : children G x = ∅) : parents G x = {p} := by
  have hp : p ∈ parents G x := mem_parents.mpr hpx
  have hxρ : x ≠ ρ := by
    rintro rfl
    rw [Finset.card_eq_zero.mp hN.2.1] at hp
    exact Finset.notMem_empty _ hp
  have hmem : x ∈ (G.image Prod.fst ∪ G.image Prod.snd).erase ρ :=
    Finset.mem_erase.mpr ⟨hxρ, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hpx, rfl⟩)⟩
  rcases hN.2.2.2 x hmem with ⟨h1, -⟩ | ⟨-, h2⟩
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, Finset.mem_singleton] at hp
    rw [hu, hp]
  · rw [hx, Finset.card_empty] at h2
    exact absurd h2 zero_ne_one

/-- The root of a network has a child. -/
private theorem exists_root_child {ρ : V} {G : Finset (V × V)} (hN : IsNetwork ρ G) :
    ∃ c, (ρ, c) ∈ G := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hN.2.2.1
  exact ⟨c, mem_children.mp (hc ▸ Finset.mem_singleton_self c)⟩

private theorem mem_endpoints_of_mem {G : Finset (V × V)} {u v : V} (h : (u, v) ∈ G) :
    u ∈ G.image Prod.fst ∪ G.image Prod.snd ∧ v ∈ G.image Prod.fst ∪ G.image Prod.snd :=
  ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)⟩

private theorem exists_arc_of_mem_endpoints {G : Finset (V × V)} {v : V}
    (h : v ∈ G.image Prod.fst ∪ G.image Prod.snd) : ∃ u w, (u, w) ∈ G ∧ (v = u ∨ v = w) := by
  rcases Finset.mem_union.mp h with h | h <;> obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp h
  · exact ⟨u, w, huw, Or.inl rfl⟩
  · exact ⟨u, w, huw, Or.inr rfl⟩

/-- A speciation keeps a binary temporal tree-child network binary, temporal and tree-child. -/
private theorem isTemporalTreeChild_speciation {ρ : V} {G : Finset (V × V)} {p x s a : V}
    (hG : IsTemporalTreeChild ρ G) (hpx : (p, x) ∈ G) (hx : children G x = ∅)
    (hs : ∀ e ∈ G, e.1 ≠ s ∧ e.2 ≠ s) (ha : ∀ e ∈ G, e.1 ≠ a ∧ e.2 ≠ a) (hsa : s ≠ a) :
    IsTemporalTreeChild ρ (insert (p, s) (insert (s, x) (insert (s, a) (G.erase (p, x))))) := by
  obtain ⟨hN, hbin, htc, τ, hτ0, hτ⟩ := hG
  have hs1 : ∀ w, (s, w) ∉ G := fun w h => (hs _ h).1 rfl
  have hs2 : ∀ u, (u, s) ∉ G := fun u h => (hs _ h).2 rfl
  have ha1 : ∀ w, (a, w) ∉ G := fun w h => (ha _ h).1 rfl
  have ha2 : ∀ u, (u, a) ∉ G := fun u h => (ha _ h).2 rfl
  have hx1 : ∀ w, (x, w) ∉ G := fun w h => fst_ne_of_children_eq_empty hx h rfl
  have hx2 : ∀ u, (u, x) ∈ G ↔ u = p := fun u => by
    rw [← mem_parents, parents_eq_of_leaf hN hpx hx, Finset.mem_singleton]
  have hps : p ≠ s := (hs _ hpx).1
  have hxs : x ≠ s := (hs _ hpx).2
  have hpa : p ≠ a := (ha _ hpx).1
  have hxa : x ≠ a := (ha _ hpx).2
  have hpx' : p ≠ x := fst_ne_of_children_eq_empty hx hpx
  set H := insert (p, s) (insert (s, x) (insert (s, a) (G.erase (p, x)))) with hHdef
  have memH : ∀ u v, (u, v) ∈ H ↔ (u = p ∧ v = s) ∨ (u = s ∧ v = x) ∨ (u = s ∧ v = a) ∨
      (¬ (u = p ∧ v = x) ∧ (u, v) ∈ G) := by
    intro u v
    simp only [hHdef, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, ne_eq]
  have par_s : parents H s = {p} := by
    ext u
    simp [mem_parents, memH, hxs.symm, hsa, hs2]
  have par_a : parents H a = {s} := by
    ext u
    simp [mem_parents, memH, hsa.symm, hxa.symm, ha2]
  have par_x : parents H x = {s} := by
    ext u
    simp only [mem_parents, memH, Finset.mem_singleton, hxs, hxa, hx2]
    tauto
  have par_old : ∀ v, v ≠ s → v ≠ a → v ≠ x → parents H v = parents G v := by
    intro v hvs hva hvx
    ext u
    simp [mem_parents, memH, hvs, hva, hvx]
  have ch_s : children H s = {x, a} := by
    ext w
    simp [mem_children, memH, hps.symm, hs1]
  have ch_a : children H a = ∅ := by
    ext w
    simp [mem_children, memH, hpa.symm, hsa.symm, ha1]
  let f : V → V := fun w => if w = x then s else w
  have ch_old : ∀ v, v ≠ s → v ≠ a → children H v = (children G v).image f := by
    intro v hvs hva
    ext w
    simp only [mem_children, memH, Finset.mem_image, hvs, false_and, false_or]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hne, hvw⟩)
      · exact ⟨x, hpx, by simp [f]⟩
      · have hwx : w ≠ x := fun h => hne ⟨(hx2 v).mp (h ▸ hvw), h⟩
        exact ⟨w, hvw, by simp [f, hwx]⟩
    · rintro ⟨w', hvw', rfl⟩
      by_cases hw' : w' = x
      · subst hw'
        exact Or.inl ⟨(hx2 v).mp hvw', by simp [f]⟩
      · have hfw : f w' = w' := by simp [f, hw']
        rw [hfw]
        exact Or.inr ⟨fun h => hw' h.2, hvw'⟩
  have card_ch_old : ∀ v, v ≠ s → v ≠ a → (children H v).card = (children G v).card := by
    intro v hvs hva
    rw [ch_old v hvs hva]
    refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h => ?_
    have h₁ : w₁ ≠ s := (hs _ (mem_children.mp hw₁)).2
    have h₂ : w₂ ≠ s := (hs _ (mem_children.mp hw₂)).2
    simp only [f] at h
    split_ifs at h with hw₁x hw₂x hw₂x
    · rw [hw₁x, hw₂x]
    · exact absurd h.symm h₂
    · exact absurd h h₁
    · exact h
  have endpoints_H : ∀ v ∈ H.image Prod.fst ∪ H.image Prod.snd,
      v = s ∨ v = a ∨ v ∈ G.image Prod.fst ∪ G.image Prod.snd := by
    intro v hv
    obtain ⟨u, w, huw, hvuw⟩ := exists_arc_of_mem_endpoints hv
    rcases (memH u w).mp huw with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨-, huwG⟩
    · rcases hvuw with h | h
      · exact Or.inr (Or.inr (h ▸ hu ▸ (mem_endpoints_of_mem hpx).1))
      · exact Or.inl (h.trans hw)
    · rcases hvuw with h | h
      · exact Or.inl (h.trans hu)
      · exact Or.inr (Or.inr (h ▸ hw ▸ (mem_endpoints_of_mem hpx).2))
    · rcases hvuw with h | h
      · exact Or.inl (h.trans hu)
      · exact Or.inr (Or.inl (h.trans hw))
    · rcases hvuw with h | h
      · exact Or.inr (Or.inr (h ▸ (mem_endpoints_of_mem huwG).1))
      · exact Or.inr (Or.inr (h ▸ (mem_endpoints_of_mem huwG).2))
  have old_ne : ∀ v ∈ G.image Prod.fst ∪ G.image Prod.snd, v ≠ s ∧ v ≠ a := by
    intro v hv
    obtain ⟨u, w, huw, rfl | rfl⟩ := exists_arc_of_mem_endpoints hv
    · exact ⟨(hs _ huw).1, (ha _ huw).1⟩
    · exact ⟨(hs _ huw).2, (ha _ huw).2⟩
  obtain ⟨c₀, hc₀⟩ := exists_root_child hN
  have hρs : ρ ≠ s := (hs _ hc₀).1
  have hρa : ρ ≠ a := (ha _ hc₀).1
  have hρx : ρ ≠ x := fun h => hx1 c₀ (h ▸ hc₀)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨rk, hrk⟩ := hN.1
    refine ⟨fun v => if v = s then 2 * rk p + 2 else if v = a then 2 * rk p + 3
      else 2 * rk v + 1, ?_⟩
    rintro ⟨u, v⟩ he
    rcases (memH u v).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, huv⟩
    · simp [hps, hpa]
    · have h := hrk _ hpx
      simp only at h
      simp only [hxs, hxa, ↓reduceIte]
      omega
    · simp [hsa.symm]
    · have h := hrk _ huv
      simp only at h
      simp only [(hs _ huv).1, (hs _ huv).2, (ha _ huv).1, (ha _ huv).2, ↓reduceIte]
      omega
  · rw [par_old ρ hρs hρa hρx]
    exact hN.2.1
  · rw [card_ch_old ρ hρs hρa]
    exact hN.2.2.1
  · intro v hv
    obtain ⟨hvρ, hv⟩ := Finset.mem_erase.mp hv
    by_cases hvs : v = s
    · subst hvs
      left
      rw [par_s, ch_s, Finset.card_pair hxa]
      simp
    by_cases hva : v = a
    · subst hva
      left
      rw [par_a, ch_a]
      simp
    by_cases hvx : v = x
    · subst hvx
      left
      rw [par_x, card_ch_old v hvs hva, hx]
      simp
    have hvG : v ∈ G.image Prod.fst ∪ G.image Prod.snd := by
      rcases endpoints_H v hv with h | h | h
      · exact absurd h hvs
      · exact absurd h hva
      · exact h
    rw [par_old v hvs hva hvx, card_ch_old v hvs hva]
    exact hN.2.2.2 v (Finset.mem_erase.mpr ⟨hvρ, hvG⟩)
  · intro v hv
    by_cases hvs : v = s
    · subst hvs
      rw [par_s, ch_s, Finset.card_pair hxa]
      simp
    by_cases hva : v = a
    · subst hva
      rw [par_a, ch_a]
      simp
    by_cases hvx : v = x
    · subst hvx
      rw [par_x, card_ch_old v hvs hva, hx]
      simp
    have hvG : v ∈ G.image Prod.fst ∪ G.image Prod.snd := by
      rcases endpoints_H v hv with h | h | h
      · exact absurd h hvs
      · exact absurd h hva
      · exact h
    rw [par_old v hvs hva hvx, card_ch_old v hvs hva]
    exact hbin v hvG
  · intro v hv
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp hv
    by_cases hus : u = s
    · subst hus
      exact ⟨x, mem_children.mpr ((memH _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by simp [par_x]⟩
    by_cases hup : u = p
    · subst hup
      exact ⟨s, mem_children.mpr ((memH _ _).mpr (Or.inl ⟨rfl, rfl⟩)), by simp [par_s]⟩
    have huwG : (u, w) ∈ G := by
      rcases (memH u w).mp huw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hup
      · exact absurd h hus
      · exact absurd h hus
      · exact h
    obtain ⟨w', hw', hw'par⟩ := htc u (Finset.mem_image.mpr ⟨_, huwG, rfl⟩)
    have hua : u ≠ a := (ha _ huwG).1
    have hw'G := mem_children.mp hw'
    have hw'x : w' ≠ x := fun h => hup ((hx2 u).mp (h ▸ hw'G))
    refine ⟨w', ?_, ?_⟩
    · rw [ch_old u hus hua]
      exact Finset.mem_image.mpr ⟨w', hw', by simp [f, hw'x]⟩
    · rw [par_old w' (hs _ hw'G).2 (ha _ hw'G).2 hw'x]
      exact hw'par
  · obtain ⟨M, hM⟩ := Finset.exists_le ((G.image Prod.fst ∪ G.image Prod.snd).image τ)
    set c : ℝ := max M 0 + 1 with hc
    have hlt : ∀ u ∈ G.image Prod.fst ∪ G.image Prod.snd, τ u < c := by
      intro u hu
      have := hM _ (Finset.mem_image_of_mem τ hu)
      have := le_max_left M 0
      linarith
    have hc0 : 0 ≤ c := by
      have := le_max_right M 0
      linarith
    refine ⟨fun v => if v = s then c else if v = a ∨ v = x then c + 1 else τ v, ?_, ?_⟩
    · intro v
      dsimp only
      split_ifs
      · exact hc0
      · linarith
      · exact hτ0 v
    · rintro ⟨u, v⟩ he
      rcases (memH u v).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, huv⟩
      · rw [par_s]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp only [hps, hpa, hpx', or_self, ↓reduceIte]
        exact hlt _ (mem_endpoints_of_mem hpx).1
      · rw [par_x]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp [hxs]
      · rw [par_a]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp [hsa.symm]
      · have hus : u ≠ s := (hs _ huv).1
        have hvs : v ≠ s := (hs _ huv).2
        have hua : u ≠ a := (ha _ huv).1
        have hva : v ≠ a := (ha _ huv).2
        have hux : u ≠ x := fun h => hx1 v (h ▸ huv)
        have hvx : v ≠ x := fun h => hne ⟨(hx2 u).mp (h ▸ huv), h⟩
        rw [par_old v hvs hva hvx]
        simp only [hus, hua, hux, hvs, hva, hvx, or_self, ↓reduceIte]
        exact hτ _ huv

/-- An m-type event keeps a binary temporal tree-child network binary, temporal and
tree-child. -/
private theorem isTemporalTreeChild_mType {ρ : V} {G : Finset (V × V)} {p q x y s t r z : V}
    (hG : IsTemporalTreeChild ρ G) (hpx : (p, x) ∈ G) (hqy : (q, y) ∈ G)
    (hx : children G x = ∅) (hy : children G y = ∅) (hxy : x ≠ y)
    (hs : ∀ e ∈ G, e.1 ≠ s ∧ e.2 ≠ s) (ht : ∀ e ∈ G, e.1 ≠ t ∧ e.2 ≠ t)
    (hr : ∀ e ∈ G, e.1 ≠ r ∧ e.2 ≠ r) (hz : ∀ e ∈ G, e.1 ≠ z ∧ e.2 ≠ z)
    (hdist : [s, t, r, z].Nodup) :
    IsTemporalTreeChild ρ (insert (p, s) (insert (s, x) (insert (q, t) (insert (t, y)
      (insert (s, r) (insert (t, r) (insert (r, z) ((G.erase (p, x)).erase (q, y))))))))) := by
  obtain ⟨hN, hbin, htc, τ, hτ0, hτ⟩ := hG
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hst', hsr', hsz'⟩, ⟨htr', htz'⟩, hrz'⟩ := hdist
  have hst : s ≠ t := hst'
  have hsr : s ≠ r := hsr'
  have hsz : s ≠ z := hsz'
  have htr : t ≠ r := htr'
  have htz : t ≠ z := htz'
  have hrz : r ≠ z := hrz'.1
  have hs1 : ∀ w, (s, w) ∉ G := fun w h => (hs _ h).1 rfl
  have hs2 : ∀ u, (u, s) ∉ G := fun u h => (hs _ h).2 rfl
  have ht1 : ∀ w, (t, w) ∉ G := fun w h => (ht _ h).1 rfl
  have ht2 : ∀ u, (u, t) ∉ G := fun u h => (ht _ h).2 rfl
  have hr1 : ∀ w, (r, w) ∉ G := fun w h => (hr _ h).1 rfl
  have hr2 : ∀ u, (u, r) ∉ G := fun u h => (hr _ h).2 rfl
  have hz1 : ∀ w, (z, w) ∉ G := fun w h => (hz _ h).1 rfl
  have hz2 : ∀ u, (u, z) ∉ G := fun u h => (hz _ h).2 rfl
  have hx1 : ∀ w, (x, w) ∉ G := fun w h => fst_ne_of_children_eq_empty hx h rfl
  have hy1 : ∀ w, (y, w) ∉ G := fun w h => fst_ne_of_children_eq_empty hy h rfl
  have hx2 : ∀ u, (u, x) ∈ G ↔ u = p := fun u => by
    rw [← mem_parents, parents_eq_of_leaf hN hpx hx, Finset.mem_singleton]
  have hy2 : ∀ u, (u, y) ∈ G ↔ u = q := fun u => by
    rw [← mem_parents, parents_eq_of_leaf hN hqy hy, Finset.mem_singleton]
  have hps : p ≠ s := (hs _ hpx).1
  have hxs : x ≠ s := (hs _ hpx).2
  have hqs : q ≠ s := (hs _ hqy).1
  have hys : y ≠ s := (hs _ hqy).2
  have hpt : p ≠ t := (ht _ hpx).1
  have hxt : x ≠ t := (ht _ hpx).2
  have hqt : q ≠ t := (ht _ hqy).1
  have hyt : y ≠ t := (ht _ hqy).2
  have hpr : p ≠ r := (hr _ hpx).1
  have hxr : x ≠ r := (hr _ hpx).2
  have hqr : q ≠ r := (hr _ hqy).1
  have hyr : y ≠ r := (hr _ hqy).2
  have hpz : p ≠ z := (hz _ hpx).1
  have hxz : x ≠ z := (hz _ hpx).2
  have hqz : q ≠ z := (hz _ hqy).1
  have hyz : y ≠ z := (hz _ hqy).2
  have hpx' : p ≠ x := fst_ne_of_children_eq_empty hx hpx
  have hqy' : q ≠ y := fst_ne_of_children_eq_empty hy hqy
  set H := insert (p, s) (insert (s, x) (insert (q, t) (insert (t, y)
      (insert (s, r) (insert (t, r) (insert (r, z) ((G.erase (p, x)).erase (q, y)))))))) with hHdef
  have memH : ∀ u v, (u, v) ∈ H ↔ (u = p ∧ v = s) ∨ (u = s ∧ v = x) ∨ (u = q ∧ v = t) ∨
      (u = t ∧ v = y) ∨ (u = s ∧ v = r) ∨ (u = t ∧ v = r) ∨ (u = r ∧ v = z) ∨
      (¬ (u = q ∧ v = y) ∧ ¬ (u = p ∧ v = x) ∧ (u, v) ∈ G) := by
    intro u v
    simp only [hHdef, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq, ne_eq]
  have par_s : parents H s = {p} := by
    ext u
    simp [mem_parents, memH, hxs.symm, hst, hys.symm, hsr, hsz, hs2]
  have par_t : parents H t = {q} := by
    ext u
    simp [mem_parents, memH, hst.symm, hxt.symm, hyt.symm, htr, htz, ht2]
  have par_r : parents H r = {s, t} := by
    ext u
    simp [mem_parents, memH, hsr.symm, hxr.symm, htr.symm, hyr.symm, hrz, hr2]
  have par_z : parents H z = {r} := by
    ext u
    simp [mem_parents, memH, hsz.symm, hxz.symm, htz.symm, hyz.symm, hrz.symm, hz2]
  have par_x : parents H x = {s} := by
    ext u
    simp only [mem_parents, memH, Finset.mem_singleton, hxs, hxt, hxy, hxr, hxz, hx2]
    tauto
  have par_y : parents H y = {t} := by
    ext u
    simp only [mem_parents, memH, Finset.mem_singleton, hys, hyt, hxy.symm, hyr, hyz, hy2]
    tauto
  have par_old : ∀ v, v ≠ s → v ≠ t → v ≠ r → v ≠ z → v ≠ x → v ≠ y →
      parents H v = parents G v := by
    intro v hvs hvt hvr hvz hvx hvy
    ext u
    simp [mem_parents, memH, hvs, hvt, hvr, hvz, hvx, hvy]
  have ch_s : children H s = {x, r} := by
    ext w
    simp [mem_children, memH, hps.symm, hqs.symm, hst, hsr, hs1]
  have ch_t : children H t = {y, r} := by
    ext w
    simp [mem_children, memH, hpt.symm, hqt.symm, hst.symm, htr, ht1]
  have ch_r : children H r = {z} := by
    ext w
    simp [mem_children, memH, hpr.symm, hqr.symm, hsr.symm, htr.symm, hr1]
  have ch_z : children H z = ∅ := by
    ext w
    simp [mem_children, memH, hpz.symm, hqz.symm, hsz.symm, htz.symm, hrz.symm, hz1]
  let f : V → V := fun w => if w = x then s else if w = y then t else w
  have ch_old : ∀ v, v ≠ s → v ≠ t → v ≠ r → children H v = (children G v).image f := by
    intro v hvs hvt hvr
    ext w
    simp only [mem_children, memH, Finset.mem_image, hvs, hvt, hvr, false_and, false_or]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne₁, hne₂, hvw⟩)
      · exact ⟨x, hpx, by simp [f]⟩
      · exact ⟨y, hqy, by simp [f, hxy.symm]⟩
      · have hwx : w ≠ x := fun h => hne₂ ⟨(hx2 v).mp (h ▸ hvw), h⟩
        have hwy : w ≠ y := fun h => hne₁ ⟨(hy2 v).mp (h ▸ hvw), h⟩
        exact ⟨w, hvw, by simp [f, hwx, hwy]⟩
    · rintro ⟨w', hvw', rfl⟩
      by_cases hw'x : w' = x
      · subst hw'x
        exact Or.inl ⟨(hx2 v).mp hvw', by simp [f]⟩
      by_cases hw'y : w' = y
      · subst hw'y
        exact Or.inr (Or.inl ⟨(hy2 v).mp hvw', by simp [f, hxy.symm]⟩)
      have hfw : f w' = w' := by simp [f, hw'x, hw'y]
      rw [hfw]
      exact Or.inr (Or.inr ⟨fun h => hw'y h.2, fun h => hw'x h.2, hvw'⟩)
  have card_ch_old : ∀ v, v ≠ s → v ≠ t → v ≠ r →
      (children H v).card = (children G v).card := by
    intro v hvs hvt hvr
    rw [ch_old v hvs hvt hvr]
    refine Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h => ?_
    have h₁s : w₁ ≠ s := (hs _ (mem_children.mp hw₁)).2
    have h₂s : w₂ ≠ s := (hs _ (mem_children.mp hw₂)).2
    have h₁t : w₁ ≠ t := (ht _ (mem_children.mp hw₁)).2
    have h₂t : w₂ ≠ t := (ht _ (mem_children.mp hw₂)).2
    simp only [f] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
      | exact h | exact absurd h hst | exact absurd h hst.symm | exact absurd h h₁s
      | exact absurd h.symm h₂s | exact absurd h h₁t | exact absurd h.symm h₂t
      | (subst_vars; rfl)
  have endpoints_H : ∀ v ∈ H.image Prod.fst ∪ H.image Prod.snd,
      v = s ∨ v = t ∨ v = r ∨ v = z ∨ v ∈ G.image Prod.fst ∪ G.image Prod.snd := by
    intro v hv
    obtain ⟨u, w, huw, hvuw⟩ := exists_arc_of_mem_endpoints hv
    have hpG := mem_endpoints_of_mem hpx
    have hqG := mem_endpoints_of_mem hqy
    rcases (memH u w).mp huw with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ |
        ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨-, -, huwG⟩ <;> rcases hvuw with h | h <;>
      first
      | exact Or.inl (h.trans hu) | exact Or.inl (h.trans hw)
      | exact Or.inr (Or.inl (h.trans hu)) | exact Or.inr (Or.inl (h.trans hw))
      | exact Or.inr (Or.inr (Or.inl (h.trans hu)))
      | exact Or.inr (Or.inr (Or.inl (h.trans hw)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans hw))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hu ▸ hpG.1))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hw ▸ hpG.2))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hu ▸ hqG.1))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hw ▸ hqG.2))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ (mem_endpoints_of_mem huwG).1))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (h ▸ (mem_endpoints_of_mem huwG).2))))
  have old_ne : ∀ v ∈ G.image Prod.fst ∪ G.image Prod.snd, v ≠ s ∧ v ≠ t ∧ v ≠ r ∧ v ≠ z := by
    intro v hv
    obtain ⟨u, w, huw, rfl | rfl⟩ := exists_arc_of_mem_endpoints hv
    · exact ⟨(hs _ huw).1, (ht _ huw).1, (hr _ huw).1, (hz _ huw).1⟩
    · exact ⟨(hs _ huw).2, (ht _ huw).2, (hr _ huw).2, (hz _ huw).2⟩
  obtain ⟨c₀, hc₀⟩ := exists_root_child hN
  obtain ⟨hρs, hρt, hρr, hρz⟩ := old_ne ρ (mem_endpoints_of_mem hc₀).1
  have hρx : ρ ≠ x := fun h => hx1 c₀ (h ▸ hc₀)
  have hρy : ρ ≠ y := fun h => hy1 c₀ (h ▸ hc₀)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨rk, hrk⟩ := hN.1
    refine ⟨fun v => if v = s then 2 * rk p + 2 else if v = t then 2 * rk q + 2
      else if v = r then 2 * (rk p + rk q) + 3 else if v = z then 2 * (rk p + rk q) + 4
      else 2 * rk v + 1, ?_⟩
    rintro ⟨u, v⟩ he
    have h₁ := hrk _ hpx
    have h₂ := hrk _ hqy
    simp only at h₁ h₂
    rcases (memH u v).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, huv⟩
    · simp only [hps, hpt, hpr, hpz, ↓reduceIte]
      omega
    · simp only [hxs, hxt, hxr, hxz, ↓reduceIte]
      omega
    · simp only [hqs, hqt, hqr, hqz, hst.symm, ↓reduceIte]
      omega
    · simp only [hys, hyt, hyr, hyz, hst.symm, ↓reduceIte]
      omega
    · simp only [hsr.symm, htr.symm, ↓reduceIte]
      omega
    · simp only [hst.symm, htr.symm, hsr.symm, ↓reduceIte]
      omega
    · simp only [hsr.symm, htr.symm, hsz.symm, htz.symm, hrz.symm, ↓reduceIte]
      omega
    · have h := hrk _ huv
      simp only at h
      obtain ⟨hus, hut, hur, huz⟩ := old_ne u (mem_endpoints_of_mem huv).1
      obtain ⟨hvs, hvt, hvr, hvz⟩ := old_ne v (mem_endpoints_of_mem huv).2
      simp only [hus, hut, hur, huz, hvs, hvt, hvr, hvz, ↓reduceIte]
      omega
  · rw [par_old ρ hρs hρt hρr hρz hρx hρy]
    exact hN.2.1
  · rw [card_ch_old ρ hρs hρt hρr]
    exact hN.2.2.1
  · intro v hv
    obtain ⟨hvρ, hv⟩ := Finset.mem_erase.mp hv
    by_cases hvs : v = s
    · subst hvs
      left
      rw [par_s, ch_s, Finset.card_pair hxr]
      simp
    by_cases hvt : v = t
    · subst hvt
      left
      rw [par_t, ch_t, Finset.card_pair hyr]
      simp
    by_cases hvr : v = r
    · subst hvr
      right
      rw [par_r, ch_r, Finset.card_pair hst]
      simp
    by_cases hvz : v = z
    · subst hvz
      left
      rw [par_z, ch_z]
      simp
    by_cases hvx : v = x
    · subst hvx
      left
      rw [par_x, card_ch_old v hvs hvt hvr, hx]
      simp
    by_cases hvy : v = y
    · subst hvy
      left
      rw [par_y, card_ch_old v hvs hvt hvr, hy]
      simp
    have hvG : v ∈ G.image Prod.fst ∪ G.image Prod.snd := by
      rcases endpoints_H v hv with h | h | h | h | h
      · exact absurd h hvs
      · exact absurd h hvt
      · exact absurd h hvr
      · exact absurd h hvz
      · exact h
    rw [par_old v hvs hvt hvr hvz hvx hvy, card_ch_old v hvs hvt hvr]
    exact hN.2.2.2 v (Finset.mem_erase.mpr ⟨hvρ, hvG⟩)
  · intro v hv
    by_cases hvs : v = s
    · subst hvs
      rw [par_s, ch_s, Finset.card_pair hxr]
      simp
    by_cases hvt : v = t
    · subst hvt
      rw [par_t, ch_t, Finset.card_pair hyr]
      simp
    by_cases hvr : v = r
    · subst hvr
      rw [par_r, ch_r, Finset.card_pair hst]
      simp
    by_cases hvz : v = z
    · subst hvz
      rw [par_z, ch_z]
      simp
    by_cases hvx : v = x
    · subst hvx
      rw [par_x, card_ch_old v hvs hvt hvr, hx]
      simp
    by_cases hvy : v = y
    · subst hvy
      rw [par_y, card_ch_old v hvs hvt hvr, hy]
      simp
    have hvG : v ∈ G.image Prod.fst ∪ G.image Prod.snd := by
      rcases endpoints_H v hv with h | h | h | h | h
      · exact absurd h hvs
      · exact absurd h hvt
      · exact absurd h hvr
      · exact absurd h hvz
      · exact h
    rw [par_old v hvs hvt hvr hvz hvx hvy, card_ch_old v hvs hvt hvr]
    exact hbin v hvG
  · intro v hv
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp hv
    by_cases hus : u = s
    · subst hus
      exact ⟨x, mem_children.mpr ((memH _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by simp [par_x]⟩
    by_cases hut : u = t
    · subst hut
      exact ⟨y, mem_children.mpr ((memH _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
        by simp [par_y]⟩
    by_cases hur : u = r
    · subst hur
      refine ⟨z, mem_children.mpr ((memH _ _).mpr ?_), by simp [par_z]⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    by_cases hup : u = p
    · subst hup
      exact ⟨s, mem_children.mpr ((memH _ _).mpr (Or.inl ⟨rfl, rfl⟩)), by simp [par_s]⟩
    by_cases huq : u = q
    · subst huq
      exact ⟨t, mem_children.mpr ((memH _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        by simp [par_t]⟩
    have huwG : (u, w) ∈ G := by
      rcases (memH u w).mp huw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
          ⟨h, -⟩ | ⟨-, -, h⟩
      · exact absurd h hup
      · exact absurd h hus
      · exact absurd h huq
      · exact absurd h hut
      · exact absurd h hus
      · exact absurd h hut
      · exact absurd h hur
      · exact h
    obtain ⟨w', hw', hw'par⟩ := htc u (Finset.mem_image.mpr ⟨_, huwG, rfl⟩)
    have hw'G := mem_children.mp hw'
    have hw'x : w' ≠ x := fun h => hup ((hx2 u).mp (h ▸ hw'G))
    have hw'y : w' ≠ y := fun h => huq ((hy2 u).mp (h ▸ hw'G))
    obtain ⟨hw's, hw't, hw'r, hw'z⟩ := old_ne w' (mem_endpoints_of_mem hw'G).2
    refine ⟨w', ?_, ?_⟩
    · rw [ch_old u hus hut hur]
      exact Finset.mem_image.mpr ⟨w', hw', by simp [f, hw'x, hw'y]⟩
    · rw [par_old w' hw's hw't hw'r hw'z hw'x hw'y]
      exact hw'par
  · obtain ⟨M, hM⟩ := Finset.exists_le ((G.image Prod.fst ∪ G.image Prod.snd).image τ)
    set c : ℝ := max M 0 + 1 with hc
    have hlt : ∀ u ∈ G.image Prod.fst ∪ G.image Prod.snd, τ u < c := by
      intro u hu
      have := hM _ (Finset.mem_image_of_mem τ hu)
      have := le_max_left M 0
      linarith
    have hc0 : 0 ≤ c := by
      have := le_max_right M 0
      linarith
    refine ⟨fun v => if v = s ∨ v = t ∨ v = r then c else if v = x ∨ v = y ∨ v = z then c + 1
      else τ v, ?_, ?_⟩
    · intro v
      dsimp only
      split_ifs
      · exact hc0
      · linarith
      · exact hτ0 v
    · have hpG := (mem_endpoints_of_mem hpx).1
      have hqG := (mem_endpoints_of_mem hqy).1
      rintro ⟨u, v⟩ he
      rcases (memH u v).mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne₁, hne₂, huv⟩
      · rw [par_s]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp only [hps, hpt, hpr, hpx', fst_ne_of_children_eq_empty hy hpx, hpz, or_self,
          ↓reduceIte, true_or]
        exact hlt _ hpG
      · rw [par_x]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp [hxs, hxt, hxr]
      · rw [par_t]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp only [hqs, hqt, hqr, fst_ne_of_children_eq_empty hx hqy, hqy', hqz, or_self,
          ↓reduceIte, true_or, or_true]
        exact hlt _ hqG
      · rw [par_y]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp [hys, hyt, hyr]
      · rw [par_r, Finset.card_pair hst]
        exact ⟨fun _ => by simp, fun h => by omega⟩
      · rw [par_r, Finset.card_pair hst]
        exact ⟨fun _ => by simp, fun h => by omega⟩
      · rw [par_z]
        refine ⟨fun h => by simp at h, fun _ => ?_⟩
        simp [hrz.symm, hsz.symm, htz.symm]
      · obtain ⟨hus, hut, hur, huz⟩ := old_ne u (mem_endpoints_of_mem huv).1
        obtain ⟨hvs, hvt, hvr, hvz⟩ := old_ne v (mem_endpoints_of_mem huv).2
        have hux : u ≠ x := fun h => hx1 v (h ▸ huv)
        have huy : u ≠ y := fun h => hy1 v (h ▸ huv)
        have hvx : v ≠ x := fun h => hne₂ ⟨(hx2 u).mp (h ▸ huv), h⟩
        have hvy : v ≠ y := fun h => hne₁ ⟨(hy2 u).mp (h ▸ huv), h⟩
        rw [par_old v hvs hvt hvr hvz hvx hvy]
        simp only [hus, hut, hur, huz, hux, huy, hvs, hvt, hvr, hvz, hvx, hvy, or_self,
          ↓reduceIte]
        exact hτ _ huv

/-- The planted single-leaf tree is a binary temporal tree-child network. -/
private theorem isTemporalTreeChild_single {ρ x : V} (hx : x ≠ ρ) :
    IsTemporalTreeChild ρ {(ρ, x)} := by
  have par : ∀ v, parents {(ρ, x)} v = if v = x then {ρ} else ∅ := by
    intro v
    ext u
    split_ifs with h
    · subst h
      simp [mem_parents]
    · simp [mem_parents, h]
  have ch : ∀ v, children {(ρ, x)} v = if v = ρ then {x} else ∅ := by
    intro v
    ext w
    split_ifs with h
    · subst h
      simp [mem_children]
    · simp [mem_children, h]
  refine ⟨⟨⟨fun v => if v = x then 1 else 0, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hx.symm]
  · simp [par, hx.symm]
  · simp [ch]
  · intro v hv
    have hv' : v = x := by simpa [Finset.mem_erase, hx.symm] using hv
    subst hv'
    left
    simp [par, ch, hx]
  · intro v hv
    have hv' : v = ρ ∨ v = x := by simpa using hv
    rcases hv' with rfl | rfl <;> simp [par, ch, hx, hx.symm]
  · intro v hv
    have hv' : v = ρ := by simpa using hv
    subst hv'
    exact ⟨x, by simp [ch], by simp [par]⟩
  · refine ⟨fun v => if v = x then 1 else 0, fun v => by positivity, ?_⟩
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    simp [par, hx.symm]

-- Speciation and m-type events generate only binary temporal tree-child networks: the first half
-- of the source's Lemma B.3. Each event keeps the network binary and tree-child, and the labels
-- of the vertices it adds can be chosen above all earlier labels.
theorem isTemporalTreeChild_of_generated {ρ : V} {G : Finset (V × V)}
    (h : Generated ρ {Event.speciation, Event.mType} G) : IsTemporalTreeChild ρ G := by
  induction h with
  | single x hx => exact isTemporalTreeChild_single hx
  | @step e K L he _ hstep ih =>
    cases hstep with
    | speciation hpx hx hs ha hsa =>
      rw [notMem_endpoints] at hs ha
      exact isTemporalTreeChild_speciation ih hpx hx hs ha hsa
    | mType hpx hqy hx hy hxy hs ht hr hz hdist =>
      rw [notMem_endpoints] at hs ht hr hz
      exact isTemporalTreeChild_mType ih hpx hqy hx hy hxy hs ht hr hz hdist
    | extinction => simp at he
    | yType => simp at he
    | nType => simp at he

end Domains.Biology.Phylogenetics.NetworkGenerators
