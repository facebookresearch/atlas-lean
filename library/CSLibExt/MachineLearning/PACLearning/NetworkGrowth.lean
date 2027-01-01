/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.VectorGrowth

/-!
# Product, composition, and precomposition bounds for vector growth

Counting lemmas for layered concept classes, after Shalev-Shwartz and
Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Chapter 20 (Exercises 20.3 and 20.4 generalized): the
growth function of a finite product of classes over a shared domain,
a composition bound that needs no sample-existence hypothesis on the
intermediate type, and monotonicity of growth under injective
precomposition of the domain. These are the assembly steps toward
the growth bound for sign-activation networks (Theorem 20.6).
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

variable {α α' β γ : Type*} {ι : Type*}

/-- Bound the growth function by a uniform per-sample trace bound. -/
private theorem growthFunctionVec_le_of_traces_le [Fintype β]
    (C : ConceptClass α β) (m B : ℕ)
    (h : ∀ s : Finset α, s.card = m → (traceSetVec C s).card ≤ B) :
    growthFunctionVec C m ≤ B := by
  unfold growthFunctionVec
  apply csSup_le'
  rintro n ⟨s, hs, rfl⟩
  rw [← traceSetVec_card_eq_tracesCard]
  exact h s hs

/-- The product class over a finite index type: a labeling is in the
class when every coordinate function lies in the corresponding factor. -/
def piClass {β : ι → Type*} (C : ∀ i, ConceptClass α (β i)) :
    ConceptClass α (∀ i, β i) :=
  {c | ∀ i, (fun x => c x i) ∈ C i}

/-- Growth function of a finite product: at most the product of the
factor growth functions. -/
theorem growthFunctionVec_pi_le [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [Fintype (∀ i, β i)] (C : ∀ i, ConceptClass α (β i)) (m : ℕ) :
    growthFunctionVec (piClass C) m ≤ ∏ i, growthFunctionVec (C i) m := by
  classical
  apply growthFunctionVec_le_of_traces_le
  rintro s rfl
  calc
    _ ≤ (Fintype.piFinset fun i => traceSetVec (C i) s).card := by
      refine Finset.card_le_card_of_surjOn (fun f x i => f i x) ?_
      intro t ht
      obtain ⟨c, hc, htc⟩ := mem_traceSetVec.mp ht
      refine ⟨fun i x => t x i, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
      exact mem_traceSetVec.mpr ⟨fun x => c x i, hc i, fun x => congrFun (htc x) i⟩
    _ = ∏ i, (traceSetVec (C i) s).card := Fintype.card_piFinset _
    _ ≤ _ := Finset.prod_le_prod fun i _ => traceSetVec_card_le_growthFunctionVec (C i) s

/-- Composition bound with the intermediate growth capped by the
intermediate type's cardinality, so no sample-existence hypothesis
on the intermediate type is needed. When an `m`-element sample of
the intermediate type exists, `min m (Fintype.card γ) = m` and this
is the usual composition bound. -/
theorem growthFunctionVec_comp_le_card [Fintype β] [Fintype γ]
    (C₁ : ConceptClass α γ) (C₂ : ConceptClass γ β) (m : ℕ) :
    growthFunctionVec (compClass C₁ C₂) m ≤
      growthFunctionVec C₂ (min m (Fintype.card γ)) *
        growthFunctionVec C₁ m := by
  rw [← Finset.card_univ]
  rcases le_total m (Finset.univ : Finset γ).card with hm | hm
  · rw [min_eq_left hm]
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hm
    exact growthFunctionVec_comp_le C₁ C₂ m ⟨s, hs⟩
  -- When the cap binds, one outer trace on the whole intermediate type suffices.
  rw [min_eq_right hm]
  apply growthFunctionVec_le_of_traces_le
  rintro s rfl
  calc
    _ ≤ (traceSetVec C₂ Finset.univ ×ˢ traceSetVec C₁ s).card := by
      refine Finset.card_le_card_of_surjOn (fun p x => p.1 ⟨p.2 x, Finset.mem_univ _⟩) ?_
      intro t ht
      obtain ⟨c, ⟨c₁, hc₁, c₂, hc₂, hcomp⟩, htc⟩ := mem_traceSetVec.mp ht
      refine ⟨(fun y => c₂ y, fun x => c₁ x), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_traceSetVec.mpr ⟨c₂, hc₂, fun _ => rfl⟩
      · exact mem_traceSetVec.mpr ⟨c₁, hc₁, fun _ => rfl⟩
      · exact funext fun x => ((htc x).trans (hcomp x)).symm
    _ = (traceSetVec C₂ Finset.univ).card * (traceSetVec C₁ s).card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul (traceSetVec_card_le_growthFunctionVec C₂ Finset.univ)
      (traceSetVec_card_le_growthFunctionVec C₁ s)

/-- The class obtained by precomposing every concept with a fixed
domain map. -/
def precompClass (f : α' → α) (C : ConceptClass α β) : ConceptClass α' β :=
  {c | ∃ c' ∈ C, c = c' ∘ f}

/-- Precomposition with an injective domain map does not increase
the growth function. -/
theorem growthFunctionVec_precomp_le [Fintype β] {f : α' → α}
    (hf : Function.Injective f) (C : ConceptClass α β) (m : ℕ) :
    growthFunctionVec (precompClass f C) m ≤ growthFunctionVec C m := by
  classical
  apply growthFunctionVec_le_of_traces_le
  rintro s rfl
  calc
    _ ≤ (traceSetVec C (s.image f)).card := by
      refine Finset.card_le_card_of_surjOn (fun u x => u ⟨f x, Finset.mem_image_of_mem f x.2⟩) ?_
      intro t ht
      obtain ⟨_, ⟨c, hc, rfl⟩, htc⟩ := mem_traceSetVec.mp ht
      exact ⟨fun y => c y, mem_traceSetVec.mpr ⟨c, hc, fun _ => rfl⟩, (funext htc).symm⟩
    _ ≤ growthFunctionVec C (s.image f).card := traceSetVec_card_le_growthFunctionVec C _
    _ = _ := by rw [Finset.card_image_of_injective s hf]

end Cslib.MachineLearning.PACLearning
