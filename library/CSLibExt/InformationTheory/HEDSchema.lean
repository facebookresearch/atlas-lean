/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.List.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Formal Hierarchical Event Descriptor (HED) taxonomy schemas

The data of a HED schema: a finite is-a hierarchy given by parent-to-child specialization
edges and a root, globally unique short-form names, per-node validation attribute flags, and a
unit class for each value-taking node. A formal HED taxonomy schema is such data whose
hierarchy is acyclic, rooted and reachable from the root, with injective names; the standard
HED tree schema further gives every non-root node exactly one parent. In a standard HED tree
schema every node has a unique simple path from the root, its canonical long-form path, and
taking the terminal node of a canonical path inverts it.

## Main results

* `InformationTheory.HED.formalHEDTaxonomySchema`: the formal HED taxonomy schemas.
* `InformationTheory.HED.exists_unique_canonicalPath`: unique canonical paths, and the bijection
  between nodes and canonical paths.

Sources: Robbins et al., *NeuroImage* 244 (2021), 118595, Section 2,
https://doi.org/10.1016/j.neuroimage.2021.118595; HED Specification v3.3.0, Sections 3.1.2,
3.1.3.1 and 3.2.1, and Section 8.2.
-/

@[expose] public section

universe u v

namespace InformationTheory.HED

/-- **HED schema attribute flags.** The schema attribute type has exactly the six constructors
`takesValue`, `extensionAllowed`, `unique`, `requireChild`, `reserved`, and
`topLevelTagGroup`. -/
inductive SchemaAttribute
  | takesValue
  | extensionAllowed
  | unique
  | requireChild
  | reserved
  | topLevelTagGroup
  deriving DecidableEq

/-- **HED taxonomy data.** Taxonomy data is a tuple of specialization edges, a root,
short-form names, node attribute sets, and unit classes assigned exactly to value-taking
nodes. -/
structure TaxonomyData (V : Type u) (U : Type v) where
  /-- `edge p c` means that `c` specializes `p`; reversing it gives the `is-a` relation. -/
  edge : V → V → Prop
  /-- The distinguished root is a vertex of `V`. -/
  root : V
  /-- `shortName v` is the short-form name of vertex `v`. -/
  shortName : V → String
  /-- `attributes v` is the set of schema attribute flags assigned to vertex `v`. -/
  attributes : V → Set SchemaAttribute
  /-- `unit v` assigns a unit class to each vertex carrying `takesValue`. -/
  unit : {v : V // SchemaAttribute.takesValue ∈ attributes v} → U

/-- **Formal Hierarchical Event Descriptor (HED) taxonomy schema.**
For finite vertex and unit-class types `V` and `U`, the formal HED taxonomy schemas are the
taxonomy data `S : TaxonomyData V U` satisfying absence of nonempty directed cycles, no
incoming edge at the root, reachability of every vertex from the root (allowing a path of
length zero), and injectivity of the short-form names. The data consists of parent-to-child
specialization edges, a root, short-form names, attribute sets, and a unit-class assignment on
exactly the nodes carrying `takesValue`. The inverse edge relation is the `is-a` relation. The
six attribute flags are precisely the constructors of `SchemaAttribute`, and names are
represented by `String`. With `standardTree = false` these are the general taxonomy
conditions; with `standardTree = true`, every non-root vertex additionally has exactly one
parent, giving the standard HED tree schema.

Sources: Robbins et al., *NeuroImage* 244 (2021), 118595, Section 2,
https://doi.org/10.1016/j.neuroimage.2021.118595;
Bigdely-Shamlo et al., *Frontiers in Neuroinformatics* 10 (2016), 14,
https://doi.org/10.3389/fninf.2016.00014;
HED Specification v3.3.0, Sections 3.1.2, 3.1.3.1 and 3.2.1,
https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/03_HED_formats.md,
and Section 8.2,
https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/08_HED_ontology.md,
matching standard schema 8.3.0. -/
def formalHEDTaxonomySchema (V : Type u) [Finite V] (U : Type v) [Finite U]
    (standardTree : Bool) : Type (max u v) :=
  {S : TaxonomyData V U //
    (∀ v : V, ¬ Relation.TransGen S.edge v v) ∧
    (∀ p : V, ¬ S.edge p S.root) ∧
    (∀ v : V, Relation.ReflTransGen S.edge S.root v) ∧
    Function.Injective S.shortName ∧
    (standardTree = true → ∀ v : V, v ≠ S.root → ∃! p : V, S.edge p v)}

variable {V : Type u} {U : Type v} {S : TaxonomyData V U}

/-- In an acyclic hierarchy every chain of edges is a simple path. -/
private theorem nodup_of_isChain (hacyc : ∀ v : V, ¬ Relation.TransGen S.edge v v)
    {l : List V} (hl : l.IsChain S.edge) : l.Nodup := by
  rw [List.nodup_iff_sublist]
  intro a ha
  have h := (hl.imp fun _ _ h => Relation.TransGen.single h).sublist ha
  exact hacyc a (List.isChain_pair.1 h)

/-- With no edge into the root and a unique parent at every other node, two chains from the root
with the same terminal node are equal. -/
private theorem eq_of_isChain_root (hroot : ∀ p : V, ¬ S.edge p S.root)
    (hparent : ∀ v : V, v ≠ S.root → ∃! p : V, S.edge p v) :
    ∀ p q : List V, p.head? = some S.root → p.IsChain S.edge → q.head? = some S.root →
      q.IsChain S.edge → p.getLast? = q.getLast? → p = q := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro q hp; simp at hp
  | append_singleton l v ih =>
    intro q hp hpc hq hqc hlast
    rcases List.eq_nil_or_concat q with rfl | ⟨m, w, rfl⟩
    · simp at hq
    simp only [List.concat_eq_append] at hq hqc hlast ⊢
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hlast
    subst hlast
    rw [List.isChain_append] at hpc hqc
    rcases List.eq_nil_or_concat l with rfl | ⟨l', u, rfl⟩
    · -- `p = [v]`, so `v` is the root and `q` has no edge into it
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      rcases List.eq_nil_or_concat m with rfl | ⟨m', u', rfl⟩
      · rfl
      · simp only [List.concat_eq_append] at hqc
        exact absurd (hqc.2.2 u' (by simp) _ rfl) (hroot u')
    · simp only [List.concat_eq_append] at hp hpc ih ⊢
      have hl : (l' ++ [u]).head? = some S.root := by
        rw [List.head?_append] at hp
        simpa using hp
      have huv : S.edge u v := hpc.2.2 u (by simp) v rfl
      have hv : v ≠ S.root := fun h => hroot u (h ▸ huv)
      rcases List.eq_nil_or_concat m with rfl | ⟨m', u', rfl⟩
      · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hq
        exact absurd hq hv
      · simp only [List.concat_eq_append] at hq hqc ⊢
        have hm : (m' ++ [u']).head? = some S.root := by
          rw [List.head?_append] at hq
          simpa using hq
        have hu'v : S.edge u' v := hqc.2.2 u' (by simp) v rfl
        have huu' : u = u' := (hparent v hv).unique huv hu'v
        subst huu'
        rw [ih (m' ++ [u]) hl hpc.1 hm hqc.1 (by simp)]

/-- **Unique canonical paths in HED tree schemas.** Let `S` be a finite standard HED tree schema:
its hierarchy is a finite acyclic directed graph with a root of in-degree `0`, every other node
has in-degree `1`, and every node is reachable from the root. Call a list of nodes a *root path*
when it starts at the root, follows edges, and repeats no node: the simple directed paths starting
at the root. Then

1. every node `v` is the terminal node of exactly one root path, its *canonical long-form path*
   `π(v)`;
2. there is a bijection from the nodes to the root paths sending each node `v` to a path with
   terminal node `v`, so that `π` is a bijection whose inverse takes a root path to its terminal
   node.

Source: derived here from the schema rules of [HED Working Group, *HED Specification v3.3.0*
(§3.2.2)][hedspec2024v330], as in [K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig,
*Capturing the nature of events and event context using hierarchical event descriptors (HED)*
(§2.2)][robbins2021hed]. -/
theorem exists_unique_canonicalPath [Finite V] [Finite U] (S : formalHEDTaxonomySchema V U true) :
    (∀ v : V, ∃! π : List V, π.head? = some S.1.root ∧ π.IsChain S.1.edge ∧ π.Nodup ∧
      π.getLast? = some v) ∧
    ∃ e : V ≃ {π : List V // π.head? = some S.1.root ∧ π.IsChain S.1.edge ∧ π.Nodup},
      ∀ v : V, (e v).1.getLast? = some v := by
  obtain ⟨D, hacyc, hroot, hreach, -, htree⟩ := S
  have hparent := htree rfl
  have hex : ∀ v : V, ∃ π : List V, π.head? = some D.root ∧ π.IsChain D.edge ∧ π.Nodup ∧
      π.getLast? = some v := fun v => by
    obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen (hreach v)
    exact ⟨D.root :: l, rfl, hl, nodup_of_isChain hacyc hl,
      by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]⟩
  have huniq : ∀ v : V, ∃! π : List V, π.head? = some D.root ∧ π.IsChain D.edge ∧ π.Nodup ∧
      π.getLast? = some v := fun v => by
    obtain ⟨π, hπ⟩ := hex v
    refine ⟨π, hπ, fun π' hπ' => ?_⟩
    exact eq_of_isChain_root hroot hparent π' π hπ'.1 hπ'.2.1 hπ.1 hπ.2.1
      (hπ'.2.2.2.trans hπ.2.2.2.symm)
  refine ⟨huniq, ?_⟩
  choose π hπ using hex
  -- the terminal node of a root path
  have hne : ∀ p : {π : List V // π.head? = some D.root ∧ π.IsChain D.edge ∧ π.Nodup},
      p.1 ≠ [] := fun p h => by simpa [h] using p.2.1
  refine ⟨⟨fun v => ⟨π v, (hπ v).1, (hπ v).2.1, (hπ v).2.2.1⟩,
    fun p => p.1.getLast (hne p), fun v => ?_, fun p => ?_⟩, fun v => (hπ v).2.2.2⟩
  · have h := (hπ v).2.2.2
    rw [List.getLast?_eq_some_getLast (hne ⟨π v, (hπ v).1, (hπ v).2.1, (hπ v).2.2.1⟩)] at h
    exact Option.some.inj h
  · apply Subtype.ext
    exact (huniq _).unique (hπ _) ⟨p.2.1, p.2.2.1, p.2.2.2,
      List.getLast?_eq_some_getLast (hne p)⟩

end InformationTheory.HED
