/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.EL
public import Cslib.Logics.Modal.Denotation

/-!
# A single global concept for an ALC TBox

For a finite TBox $T$ of inclusions $C_i \sqsubseteq D_i$, let
$\widehat C_T = \bigsqcap_i (\neg C_i \sqcup D_i)$. An ALC interpretation models $T$ exactly when
the extension of $\widehat C_T$ is the whole domain, and exactly when it models the single
terminological axiom $\widehat C_T \doteq \top$.

## Main definitions

* `Cslib.Logic.Modal.ALC.globalConcept`: the concept $\widehat C_T$.

## Main results

* `Cslib.Logic.Modal.ALC.Interpretation.modelsTBox_iff_globalConcept`: an interpretation models
  $T$ if and only if the extension of $\widehat C_T$ is the whole domain, and if and only if it
  models the axiom $\widehat C_T \doteq \top$.

## Conventions

* The global concept nests the conjunction to the right, with $\top$ for the empty TBox.

Related: `Cslib.Logic.Modal.ALC.Interpretation.ModelsTBox`,
`Cslib.Logic.Modal.ALC.TBox.ofEquivalence`, `Cslib.Logic.finiteAnd`.

## References

* [F. Baader and U. Sattler, *An overview of tableau algorithms for description logics* (§5,
  Definition 4 (p. 15), and §5.2, reduction to one axiom (pp. 17–18 in the linked
  copy))][baader2001tableau] (not read; unverified)
* [M. Krötzsch, F. Simančík and I. Horrocks, *A Description Logic Primer* (§4, Table 2
  (p. 11))][krotzsch2012primer] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Logic.Modal.ALC

universe u v w d

variable {ConceptName : Type u} {Role : Type v} {Individual : Type w}

/-- **Global concept of a TBox.** For a finite TBox
$T = \{C_i \sqsubseteq D_i \mid 1 \le i \le m\}$, the concept
$\widehat C_T = \bigsqcap_{i=1}^m (\neg C_i \sqcup D_i)$ is the conjunction of the concepts
$\neg C_i \sqcup D_i$ for $1 \le i \le m$; for the empty TBox it is the empty conjunction $\top$.

Source: [F. Baader and U. Sattler, *An overview of tableau algorithms for description logics*
(§5.2, reduction to one axiom (pp. 17–18 in the linked copy))][baader2001tableau] (not read;
unverified). -/
def globalConcept : TBox ConceptName Role → Concept ConceptName Role
  | [] => ⊤
  | [g] => g.lhs.not.or g.rhs
  | g :: h :: T => (g.lhs.not.or g.rhs).and (globalConcept (h :: T))

/-- **A single global concept for an ALC TBox.** For a finite TBox
$T = \{C_i \sqsubseteq D_i \mid 1 \le i \le m\}$ let
$\widehat C_T = \bigsqcap_{i=1}^m (\neg C_i \sqcup D_i)$, with empty conjunction $\top$. An ALC
interpretation $\mathcal I$ models $T$ if and only if
$\widehat C_T^{\mathcal I} = \Delta^{\mathcal I}$. Thus the single terminological axiom
$\widehat C_T \doteq \top$ has the same models as $T$: $\mathcal I$ models $T$ if and only if it
models $\widehat C_T \doteq \top$. Here a terminological axiom $C \doteq D$ is the pair of
inclusions $C \sqsubseteq D$ and $D \sqsubseteq C$.

Source: [F. Baader and U. Sattler, *An overview of tableau algorithms for description logics* (§5,
Definition 4 (p. 15), and §5.2, reduction to one axiom (pp. 17–18 in the linked
copy))][baader2001tableau] (not read; unverified); [M. Krötzsch, F. Simančík and I. Horrocks, *A
Description Logic Primer* (§4, Table 2 (p. 11))][krotzsch2012primer] (not read; unverified). -/
theorem Interpretation.modelsTBox_iff_globalConcept
    (I : Interpretation.{u, v, w, d} ConceptName Role Individual) (T : TBox ConceptName Role) :
    (I.ModelsTBox T ↔ (globalConcept T).denotation I.modal = Set.univ) ∧
      (I.ModelsTBox T ↔ I.ModelsTBox (TBox.ofEquivalence (globalConcept T) ⊤)) := by
  -- Pointwise: the global concept holds at a domain element exactly when every inclusion of `T`
  -- holds there.
  have key : ∀ (T : TBox ConceptName Role) (x : I.Domain),
      Satisfies I.modal x (globalConcept T) ↔
        ∀ g ∈ T, Satisfies I.modal x g.lhs → Satisfies I.modal x g.rhs := by
    intro T x
    induction T with
    | nil => exact ⟨fun _ g hg => absurd hg List.not_mem_nil, fun _ => Satisfies.true⟩
    | cons g T ih =>
      have hg : Satisfies I.modal x (g.lhs.not.or g.rhs) ↔
          (Satisfies I.modal x g.lhs → Satisfies I.modal x g.rhs) := by
        rw [imp_iff_not_or]
        exact Iff.rfl
      cases T with
      | nil => simpa [globalConcept] using hg
      | cons h T =>
        change Satisfies I.modal x ((g.lhs.not.or g.rhs).and (globalConcept (h :: T))) ↔ _
        rw [show Satisfies I.modal x ((g.lhs.not.or g.rhs).and (globalConcept (h :: T))) ↔
            Satisfies I.modal x (g.lhs.not.or g.rhs) ∧ Satisfies I.modal x (globalConcept (h :: T))
            from Satisfies.and_iff_and, hg, ih]
        simp only [List.forall_mem_cons]
  have hden : (globalConcept T).denotation I.modal = Set.univ ↔
      ∀ x, Satisfies I.modal x (globalConcept T) := by
    rw [Set.eq_univ_iff_forall]
    exact forall_congr' fun x => satisfies_mem_denotation
  -- The global statements follow from the pointwise equivalence `key` at every element.
  have h1 : I.ModelsTBox T ↔ (globalConcept T).denotation I.modal = Set.univ := by
    rw [hden]
    exact ⟨fun hT x => (key T x).2 fun g hg => hT g hg x,
      fun h g hg x => (key T x).1 (h x) g hg⟩
  refine ⟨h1, h1.trans (hden.trans ?_)⟩
  constructor
  · intro h g hg x _
    simp only [TBox.ofEquivalence, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact Satisfies.true
    · exact h x
  · intro h x
    exact h ⟨⊤, globalConcept T⟩ (by simp [TBox.ofEquivalence]) x Satisfies.true

end Cslib.Logic.Modal.ALC
