/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.ENat.Lattice

import CSLibExt.MachineLearning.PACLearning.Growth
import MathlibExt.Combinatorics.SetFamily.VCDim

/-!
# Graph dimension of a multiclass concept class

For a class of functions `α → β`, a finite sample is G-shattered if a single reference
labeling allows every agreement pattern on the sample to be realized by a concept in
the class. The graph dimension takes the supremum of these sample sizes in `ℕ∞`, so
unbounded sizes give `⊤` and the empty class has dimension zero. Neither the domain
nor the label type needs to be finite or nonempty.

The dimension is also the extended VC dimension of the Boolean equality classifiers on
`α × β`. For `Bool` labels, it is the extended VC dimension on `α` itself.

## References

* B. K. Natarajan, *On Learning Sets and Functions*, Machine Learning 4 (1989), 67–97.
* Shai Ben-David, Nicolò Cesa-Bianchi, David Haussler and Philip M. Long,
  *Characterizations of Learnability for Classes of {0, ..., n}-Valued Functions*,
  Journal of Computer and System Sciences 50 (1995), 74–86, §2.1 (the graph mappings).
* Amit Daniely, Sivan Sabato, Shai Ben-David and Shai Shalev-Shwartz,
  *Multiclass Learnability and the ERM Principle*, Journal of Machine Learning Research
  16 (2015), 2377–2404, Definition 3 and the binary case noted after Definition 4.
-/

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*}

private def GShatters (C : ConceptClass α β) (W : Set α) : Prop :=
  ∃ f : α → β, ∀ B ⊆ W, ∃ c ∈ C, ∀ x ∈ W, c x = f x ↔ x ∈ B

/-- **Graph dimension of a multiclass concept class.** For a set `C` of functions
`α → β`, take the supremum in `ℕ∞` of the cardinalities of finite sets `W` for which
there is a total reference labeling `f : α → β` such that for every subset `B ⊆ W`
some `c ∈ C` agrees with `f` exactly on `B` within `W`. The reference need not be
chosen in `C`. The supremum is `0` if there are no such sets (in particular when
`C` is empty) and `⊤` if their sizes are unbounded. Neither type is required to be
finite or nonempty. This is the finite-set supremum form of Daniely, Sabato, Ben-David
and Shalev-Shwartz, *Multiclass Learnability and the ERM Principle*, Definition 3;
a reference on `W` extends to the whole domain using the witness for `B = W`. -/
public noncomputable def graphDim (C : ConceptClass α β) : ℕ∞ :=
  ⨆ (W : Finset α) (_ : GShatters C (W : Set α)), (W.card : ℕ∞)

/-- **Upper bounds on graph dimension.** For `d : ℕ∞`, the graph dimension of `C`
is at most `d` iff every finite sample on which the concepts in `C` realize all
subsets as agreement sets with a single total reference labeling has cardinality at
most `d`. -/
public theorem graphDim_le_iff {C : ConceptClass α β} {d : ℕ∞} :
    graphDim C ≤ d ↔ ∀ W : Finset α,
      (∃ f : α → β, ∀ B ⊆ (W : Set α), ∃ c ∈ C,
        ∀ x ∈ (W : Set α), c x = f x ↔ x ∈ B) → (W.card : ℕ∞) ≤ d := by
  simp only [graphDim, iSup_le_iff, GShatters]

private theorem setShatters_iff_realizes {D : ConceptClass α Bool} {W : Set α} :
    SetShatters D W ↔ ∀ B ⊆ W, ∃ b ∈ D, ∀ x ∈ W, b x = true ↔ x ∈ B := by
  constructor
  · intro h B hB
    obtain ⟨b, hb, he⟩ := h B hB
    refine ⟨b, hb, fun x hx => ?_⟩
    simpa [hx] using Set.ext_iff.mp he x
  · intro h B hB
    obtain ⟨b, hb, he⟩ := h B hB
    refine ⟨b, hb, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨hbx, hx⟩ => (he x hx).mp hbx, fun hx => ⟨(he x (hB hx)).mpr hx, hB hx⟩⟩

private def graphEmbedding (f : α → β) : α ↪ α × β :=
  ⟨fun x => (x, f x), fun _ _ h => congrArg Prod.fst h⟩

open scoped Classical in
private theorem setShatters_graph_of_realizes {C : ConceptClass α β}
    {W : Set α} {f : α → β}
    (h : ∀ B ⊆ W, ∃ c ∈ C, ∀ x ∈ W, c x = f x ↔ x ∈ B) :
    SetShatters ((fun c (p : α × β) => decide (c p.1 = p.2)) '' C) (graphEmbedding f '' W) := by
  refine setShatters_iff_realizes.mpr fun B hB => ?_
  obtain ⟨c, hc, he⟩ := h (graphEmbedding f ⁻¹' B) (fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hB hx
    exact (graphEmbedding f).injective hxy ▸ hy)
  refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change decide (c x = f x) = true ↔ x ∈ graphEmbedding f ⁻¹' B
  rw [decide_eq_true_eq]
  exact he x hx

open scoped Classical in
private theorem gShatters_of_setShatters_graph {C : ConceptClass α β} {V : Set (α × β)}
    (h : SetShatters ((fun c (p : α × β) => decide (c p.1 = p.2)) '' C) V) :
    ∃ f : α → β, V = graphEmbedding f '' (Prod.fst '' V) ∧ GShatters C (Prod.fst '' V) := by
  rw [setShatters_iff_realizes] at h
  obtain ⟨_, ⟨f, _, rfl⟩, hf⟩ := h V Set.Subset.rfl
  have hg (p : α × β) (hp : p ∈ V) : graphEmbedding f p.1 = p :=
    Prod.ext rfl (decide_eq_true_eq.mp ((hf p hp).mpr hp))
  refine ⟨f, ?_, f, fun B hB => ?_⟩
  · exact Set.Subset.antisymm (fun p hp => ⟨p.1, ⟨p, hp, rfl⟩, hg p hp⟩)
      (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; rwa [hg p hp])
  · have hsub : graphEmbedding f '' B ⊆ V := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hB hx
      rwa [hg p hp]
    obtain ⟨_, ⟨c, hc, rfl⟩, he⟩ := h (graphEmbedding f '' B) hsub
    refine ⟨c, hc, fun x hx => ?_⟩
    have hx' : graphEmbedding f x ∈ V := by
      obtain ⟨p, hp, rfl⟩ := hx
      rwa [hg p hp]
    specialize he (graphEmbedding f x) hx'
    change (decide (c x = f x) = true ↔ x ∈ graphEmbedding f ⁻¹' (graphEmbedding f '' B)) at he
    rwa [decide_eq_true_eq, Set.preimage_image_eq _ (graphEmbedding f).injective] at he

open scoped Classical in
/-- **VC dimension of the graph classifiers.** The graph dimension of `C` equals the
supremum in `ℕ∞` of sizes of finite sets of pairs shattered by the Boolean class
`{(x, y) ↦ decide (c x = y) | c ∈ C}`. Both sides are `0` when there are no shattered
samples and `⊤` when the shattered sizes are unbounded. -/
public theorem graphDim_eq_iSup_setShatters_graph (C : ConceptClass α β) :
    graphDim C = ⨆ (V : Finset (α × β))
      (_ : SetShatters ((fun c (p : α × β) => decide (c p.1 = p.2)) '' C) (↑V)),
      (V.card : ℕ∞) := by
  apply le_antisymm
  · rw [graphDim_le_iff]
    rintro W ⟨f, hf⟩
    have h : SetShatters ((fun c (p : α × β) => decide (c p.1 = p.2)) '' C)
        (↑(W.map (graphEmbedding f))) := by
      rw [Finset.coe_map]
      exact setShatters_graph_of_realizes hf
    simpa only [Finset.card_map] using
      (le_iSup₂_of_le (W.map (graphEmbedding f)) h le_rfl :
        ((W.map (graphEmbedding f)).card : ℕ∞) ≤ _)
  · refine iSup₂_le fun V hV => ?_
    obtain ⟨f, hf, hW⟩ := gShatters_of_setShatters_graph hV
    have he : (V.image Prod.fst).map (graphEmbedding f) = V := by
      apply Finset.coe_injective
      simpa only [Finset.coe_map, Finset.coe_image] using hf.symm
    rw [← he, Finset.card_map]
    exact le_iSup₂_of_le (V.image Prod.fst) (by simpa only [Finset.coe_image] using hW) le_rfl

private theorem gShatters_bool_iff {C : ConceptClass α Bool} {W : Set α} :
    GShatters C W ↔ SetShatters C W := by
  classical
  rw [setShatters_iff_realizes]
  constructor
  · rintro ⟨f, h⟩ B hB
    obtain ⟨c, hc, he⟩ := h {x ∈ W | f x = decide (x ∈ B)} (fun _ hx => hx.1)
    refine ⟨c, hc, fun x hx => ?_⟩
    have he' : c x = f x ↔ f x = decide (x ∈ B) := by
      simpa only [Set.mem_ofPred_eq, hx, true_and] using he x hx
    have hc' : c x = decide (x ∈ B) := by
      revert he'
      cases f x <;> cases c x <;> cases decide (x ∈ B) <;> decide
    rw [hc', decide_eq_true_eq]
  · exact fun h => ⟨fun _ => true, h⟩

/-- **Graph dimension for Boolean labels.** For a Boolean concept class `C`, its graph
 dimension equals the supremum in `ℕ∞` of sizes of finite samples shattered by `C`
in the ordinary binary sense. This includes empty and unbounded families of sizes. -/
public theorem graphDim_bool (C : ConceptClass α Bool) :
    graphDim C = ⨆ (W : Finset α) (_ : SetShatters C (↑W)), (W.card : ℕ∞) := by
  unfold graphDim
  exact le_antisymm
    (iSup₂_le fun W hW => le_iSup₂_of_le W (gShatters_bool_iff.mp hW) le_rfl)
    (iSup₂_le fun W hW => le_iSup₂_of_le W (gShatters_bool_iff.mpr hW) le_rfl)

/-- **Graph dimension and finite VC dimension.** For a Boolean class `C` with
`HasFiniteVCDim C`, its graph dimension is CSLib's natural-valued `vcDim C`
coerced to `ℕ∞`. -/
public theorem graphDim_bool_eq_vcDim {C : ConceptClass α Bool} (h : HasFiniteVCDim C) :
    graphDim C = (vcDim C : ℕ∞) := by
  rw [graphDim_bool, vcDim, ENat.natCast_sSup h]
  apply le_antisymm
  · exact iSup₂_le fun W hW => le_iSup₂_of_le W.card ⟨W, rfl, hW⟩ le_rfl
  · refine iSup₂_le fun n hn => ?_
    obtain ⟨W, rfl, hW⟩ := hn
    exact le_iSup₂_of_le W hW le_rfl

/-- **Finite-domain bound.** For a class `C` on a finite domain `α`, its graph
 dimension is at most `Fintype.card α`. The class and label type need not be finite. -/
public theorem graphDim_le_card [Fintype α] (C : ConceptClass α β) :
    graphDim C ≤ (Fintype.card α : ℕ∞) := by
  classical
  rw [graphDim_le_iff]
  rintro W ⟨f, hf⟩
  let D : ConceptClass α Bool := (fun c x => decide (c x = f x)) '' C
  have hW : SetShatters D (↑W) := by
    refine setShatters_iff_realizes.mpr fun B hB => ?_
    obtain ⟨c, hc, he⟩ := hf B hB
    exact ⟨_, ⟨c, hc, rfl⟩, by simpa only [decide_eq_true_eq] using he⟩
  let U : Finset α := Finset.univ
  let e : α ↪ U := ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun _ _ h => congrArg Subtype.val h⟩
  have he : Subtype.val '' (↑(W.map e) : Set U) = (↑W : Set α) := by
    rw [Finset.coe_map, Set.image_image]
    exact Set.image_id _
  have ht : (traceFamily D U).Shatters (W.map e) :=
    shatters_traceFamily_iff.mpr (he ▸ hW)
  have hle := ht.card_le_vcDim.trans (Finset.vcDim_le_card (traceFamily D U))
  rw [Finset.card_map, Fintype.card_coe, Finset.card_univ] at hle
  exact_mod_cast hle

end Cslib.MachineLearning.PACLearning
