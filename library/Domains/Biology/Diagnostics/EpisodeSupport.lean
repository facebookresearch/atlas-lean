/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

/-!
# Episode support in a finite concept hierarchy

An observation window fixes its eligible episodes, the concepts in one vocabulary release, and an
acyclic parent-to-child hierarchy. Direct positive annotations induce the support of a concept: the
eligible episodes annotated to the concept or to one of its descendants. The support is a set, so an
episode is counted once even when several annotations or hierarchy paths witness it.

Source: Y. Peng, Y. Jiang and P. Radivojac, *Enumerating consistent sub-graphs of directed acyclic
graphs: an insight into biomedical ontologies*, §§3.1–3.3,
<https://pmc.ncbi.nlm.nih.gov/articles/PMC6022688/>, for parent-to-child orientation, extended
descendants and inheritance of annotations to ancestors. Cardinalities use the finite-set counting
rules of Lehman, Leighton and Meyer, *Mathematics for Computer Science*, Fall 2010, Chapter 11.
-/

@[expose] public section

noncomputable section

open Set

namespace Domains.Biology.Diagnostics.EpisodeSupport

/-- One observation window and one vocabulary release for episode-level reporting: a finite set of
eligible episodes, a finite set of concepts, and a hierarchy that relates only those concepts,
points from parent to child, and has no nonempty closed path.

Source: Y. Peng, Y. Jiang and P. Radivojac, *Enumerating consistent sub-graphs of directed acyclic
graphs: an insight into biomedical ontologies*, Bioinformatics 34(13) (2018), §3.1 (directed
acyclic graphs, in which an edge $(u, v)$ makes $u$ a parent of $v$) and §3.2 (an ontology is such
a graph, its edges pointing from general to specific terms); the observation window and its
eligible episodes are introduced here. -/
structure ObservationWindow (Episode Concept : Type*) where
  /-- The eligible episodes of the window. -/
  eligible : Set Episode
  /-- The concepts of the vocabulary release. -/
  concepts : Set Concept
  eligible_finite : eligible.Finite
  concepts_finite : concepts.Finite
  /-- The parent-to-child hierarchy on the concepts of the release. -/
  hierarchy : SetRel concepts concepts
  hierarchy_acyclic : ∀ c : concepts,
    ¬ Relation.TransGen (fun a b : concepts ↦ (a, b) ∈ hierarchy) c c

/-- The eligible episodes directly annotated to `c` or to a descendant of `c`. A path of length zero
counts a direct annotation at `c`.

Source: Peng, Jiang and Radivojac, *Enumerating consistent sub-graphs of directed acyclic graphs*,
§3.1 (the extended descendants of a concept: the concept and its descendants) and §3.2 (an object
annotated with a concept is also annotated with all of that concept's ancestors); the set of
annotated episodes is introduced here. -/
def episodeSupport {Episode Concept : Type*} (M : ObservationWindow Episode Concept)
    (J : SetRel M.eligible M.concepts) (c : M.concepts) : Set M.eligible :=
  {e | ∃ d : M.concepts, (e, d) ∈ J ∧
    Relation.ReflTransGen (fun a b : M.concepts ↦ (a, b) ∈ M.hierarchy) c d}

/-- The number of eligible episodes in the support of `c`, each counted once.

Source: derived here, as the cardinality of the finite support set (Lehman, Leighton and Meyer,
*Mathematics for Computer Science*, Fall 2010, §11.1). -/
def reportedCount {Episode Concept : Type*} (M : ObservationWindow Episode Concept)
    (J : SetRel M.eligible M.concepts) (c : M.concepts) : ℕ :=
  (episodeSupport M J c).ncard

/-- The support set and the reported count of every concept of the release.

Source: derived here. -/
def report {Episode Concept : Type*} (M : ObservationWindow Episode Concept)
    (J : SetRel M.eligible M.concepts) : M.concepts → Set M.eligible × ℕ :=
  fun c ↦ (episodeSupport M J c, reportedCount M J c)

/-- A direct annotation contributes its episode to the support of that same concept.

Source: derived here. -/
theorem annotation_mem_episodeSupport {Episode Concept : Type*}
    (M : ObservationWindow Episode Concept) (J : SetRel M.eligible M.concepts)
    {e : M.eligible} {c : M.concepts} (h : (e, c) ∈ J) : e ∈ episodeSupport M J c :=
  ⟨c, h, .refl⟩

/-- Removing direct positive annotations can only remove episodes from every support set.

Source: derived here. -/
theorem episodeSupport_mono_annotations {Episode Concept : Type*}
    (M : ObservationWindow Episode Concept) {J' J : SetRel M.eligible M.concepts}
    (hJ : J' ⊆ J) (c : M.concepts) : episodeSupport M J' c ⊆ episodeSupport M J c := by
  rintro e ⟨d, hed, hcd⟩
  exact ⟨d, hJ hed, hcd⟩

/-- Removing direct positive annotations cannot increase the reported count.

Source: derived here. -/
theorem reportedCount_mono_annotations {Episode Concept : Type*}
    (M : ObservationWindow Episode Concept) {J' J : SetRel M.eligible M.concepts}
    (hJ : J' ⊆ J) (c : M.concepts) : reportedCount M J' c ≤ reportedCount M J c := by
  let _ : Finite M.eligible := M.eligible_finite
  exact Set.ncard_le_ncard (episodeSupport_mono_annotations M hJ c)

@[simp] theorem report_fst {Episode Concept : Type*} (M : ObservationWindow Episode Concept)
    (J : SetRel M.eligible M.concepts) (c : M.concepts) :
    (report M J c).1 = episodeSupport M J c := rfl

@[simp] theorem report_snd {Episode Concept : Type*} (M : ObservationWindow Episode Concept)
    (J : SetRel M.eligible M.concepts) (c : M.concepts) :
    (report M J c).2 = (episodeSupport M J c).ncard := rfl

end Domains.Biology.Diagnostics.EpisodeSupport

namespace WantedExt.Biology.EpisodeSupportWanted

open Domains.Biology.Diagnostics.EpisodeSupport

/-- For one fixed observation window and vocabulary release, `E` is the finite set of eligible
episodes and `C` the finite set of concepts. The acyclic hierarchy `H` consists of validated
parent-to-child inclusions, and `J` consists of direct positive episode annotations.

The first component of the report for `c` is its episode support: episodes annotated to some
descendant of `c`, including `c` itself via a path of length zero. The second component is the
cardinality of that support, counting each episode once regardless of how many annotations or
paths qualify. `H` relates only elements of `C`, so every hierarchy path stays in `C`.

Sources: Peng, Jiang and Radivojac, "Enumerating consistent sub-graphs of directed acyclic graphs",
§§3.1–3.3, https://pmc.ncbi.nlm.nih.gov/articles/PMC6022688/, for parent-to-child orientation and
inheritance of annotations to ancestors. Here the counted objects are episodes, not consistent
subgraphs. Lehman, Leighton and Meyer, "Mathematics for Computer Science", Fall 2010, §11.8,
https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf,
for cardinality of unions of finite sets. -/
noncomputable def episodeSupportAndCount {Episode Concept : Type*}
    (E : Set Episode) (C : Set Concept) (hE : E.Finite) (hC : C.Finite)
    (H : SetRel C C)
    (hH : ∀ c : C, ¬ Relation.TransGen (fun a b : C ↦ (a, b) ∈ H) c c)
    (J : SetRel E C) :
    {report : C → Set E × ℕ // ∀ c : C,
      (report c).1 = {e : E | ∃ d : C, (e, d) ∈ J ∧
        Relation.ReflTransGen (fun a b : C ↦ (a, b) ∈ H) c d} ∧
      (report c).2 = (report c).1.ncard} := by
  let M : ObservationWindow Episode Concept := ⟨E, C, hE, hC, H, hH⟩
  exact ⟨report M J, fun _ ↦ ⟨rfl, rfl⟩⟩

end WantedExt.Biology.EpisodeSupportWanted
