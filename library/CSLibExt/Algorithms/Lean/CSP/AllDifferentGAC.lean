/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.AllDifferent
public import CSLibExt.Algorithms.Lean.CSP.GeneralizedArcConsistency

/-!
# Generalized arc consistency of ALLDIFFERENT by matchings

An ALLDIFFERENT constraint is generalized arc consistent exactly when every edge of its value graph
lies in some matching that covers all the variables: a value $a \in D_i$ has a support exactly when
the edge $(x_i, a)$ lies in such a matching, and the GAC closure keeps exactly these edges. After
one maximum matching $M$: if $|M| < p$ no value has a support, and if $|M| = p$ the supported values
are the edges that lie in some maximum matching.

**Setting.** The constraint, its value graph `valueGraph`, its assignments and its covering
matchings are those of `AllDifferent`, with variables `Fin p`, values `Fin v` and domain lists;
`maxMatching` is the augmenting-path matching of `BipartiteMatching`. Supports, generalized arc
consistency and the GAC closure are those of `GeneralizedArcConsistency`, for the constraint
"the tuple is injective" and the domains `domainSets`, the domain lists as finite sets.

* `domainSets`: the domains as finite sets.
* `hasSupport_iff_exists_isCoveringMatching`: supports are edges of covering matchings.
* `isGAC_iff`, `mem_gacClosure_iff`: GAC and the GAC closure.
* `not_hasSupport_of_card_maxMatching_lt`, `hasSupport_iff_exists_maximum_matching`: the two cases
  after one maximum matching.

## References

* J.-C. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94 (1994),
  Theorem 1 and its proof, pp. 362–364, in substance.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AllDifferent

open BipartiteMatching (IsMatching card_le_maxMatching isMatching_maxMatching maxMatching pairs)
open ArcConsistency (HasSupport IsGAC gacClosure)

variable {p v : ℕ} {domains : Fin p → List (Fin v)}

/-- **The domains as finite sets.** The domain list of each variable, as a finite set of values.

Source: derived here. Introduced here, as notation: this definition. -/
def domainSets (domains : Fin p → List (Fin v)) : Fin p → Finset (Fin v) :=
  fun x => (domains x).toFinset

/-- **A value $a \in D_i$ has a support on ALLDIFFERENT exactly when the edge $(x_i, a)$ belongs to
a matching of the value graph that covers all the variables.**

Source: J.-C. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94
(1994), Theorem 1, in substance. Derived here: this statement. -/
theorem hasSupport_iff_exists_isCoveringMatching {x : Fin p} {a : Fin v} :
    HasSupport (fun t : Fin p → Fin v => Function.Injective t) (domainSets domains) x a ↔
      ∃ M, IsCoveringMatching domains M ∧ (x, a) ∈ M := by
  constructor
  · rintro ⟨t, ht, hinj, hti⟩
    have hf : IsAssignment domains t := ⟨fun j => by simpa [domainSets] using ht j, hinj⟩
    exact ⟨assignmentEdges t, hf.isCoveringMatching, mem_assignmentEdges.2 hti⟩
  · rintro ⟨M, hM, hiM⟩
    obtain ⟨⟨f, hf⟩, hfM⟩ := (assignmentEquivCoveringMatching domains).surjective ⟨M, hM⟩
    have hedges : assignmentEdges f = M := congrArg Subtype.val hfM
    refine ⟨f, fun j => by simpa [domainSets] using hf.1 j, hf.2, ?_⟩
    rw [← hedges] at hiM
    exact mem_assignmentEdges.1 hiM

/-- **ALLDIFFERENT is generalized arc consistent exactly when every edge of its value graph belongs
to a matching that covers all the variables.**

Source: J.-C. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94
(1994), Theorem 1, in substance. Derived here: this statement. -/
theorem isGAC_iff :
    IsGAC (fun t : Fin p → Fin v => Function.Injective t) (domainSets domains) ↔
      ∀ e ∈ valueGraph domains, ∃ M, IsCoveringMatching domains M ∧ e ∈ M := by
  constructor
  · rintro h ⟨x, a⟩ he
    exact hasSupport_iff_exists_isCoveringMatching.1
      (h x a (by simpa [domainSets] using mem_valueGraph.1 he))
  · intro h x a ha
    exact hasSupport_iff_exists_isCoveringMatching.2
      (h (x, a) (mem_valueGraph.2 (by simpa [domainSets] using ha)))

/-- **The GAC closure of the domains of ALLDIFFERENT keeps exactly the edges of the value graph that
lie in some matching covering all the variables.**

Source: derived here. -/
theorem mem_gacClosure_iff {x : Fin p} {a : Fin v} :
    a ∈ gacClosure (fun t : Fin p → Fin v => Function.Injective t) (domainSets domains) x ↔
      ∃ M, IsCoveringMatching domains M ∧ (x, a) ∈ M := by
  rw [ArcConsistency.mem_gac_closure]
  exact hasSupport_iff_exists_isCoveringMatching

/-- **If a maximum matching of the value graph has fewer than $p$ edges, no value has a support on
ALLDIFFERENT:** the propagator reports a wipe-out.

Source: J.-C. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94
(1994), Algorithm 1, in substance. Derived here: this statement. -/
theorem not_hasSupport_of_card_maxMatching_lt (h : (pairs (maxMatching domains)).card < p)
    (x : Fin p) (a : Fin v) :
    ¬ HasSupport (fun t : Fin p → Fin v => Function.Injective t) (domainSets domains) x a := by
  rintro hs
  obtain ⟨M, hM, -⟩ := hasSupport_iff_exists_isCoveringMatching.1 hs
  have hcard := (isCoveringMatching_iff_card_eq hM.toIsMatching).1 hM
  have := card_le_maxMatching hM.toIsMatching
  omega

/-- **If a maximum matching of the value graph has $p$ edges, a value $a \in D_i$ has a support on
ALLDIFFERENT exactly when the edge $(x_i, a)$ lies in some maximum matching:** the values to delete
are the edges that lie in no maximum matching.

Source: J.-C. Régin, *A filtering algorithm for constraints of difference in CSPs*, AAAI-94
(1994), Algorithm 1, in substance. Derived here: this statement. -/
theorem hasSupport_iff_exists_maximum_matching (h : (pairs (maxMatching domains)).card = p)
    {x : Fin p} {a : Fin v} :
    HasSupport (fun t : Fin p → Fin v => Function.Injective t) (domainSets domains) x a ↔
      ∃ M, IsMatching domains M ∧ M.card = (pairs (maxMatching domains)).card ∧ (x, a) ∈ M := by
  rw [hasSupport_iff_exists_isCoveringMatching]
  constructor
  · rintro ⟨M, hM, hiM⟩
    exact ⟨M, hM.toIsMatching,
      ((isCoveringMatching_iff_card_eq hM.toIsMatching).1 hM).trans h.symm, hiM⟩
  · rintro ⟨M, hM, hcard, hiM⟩
    exact ⟨M, (isCoveringMatching_iff_card_eq hM).2 (hcard.trans h), hiM⟩

end Cslib.Algorithms.Lean.AllDifferent
