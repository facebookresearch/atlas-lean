/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin

/-! # Natarajan dimension and the Natarajan lemma

This file defines N-shattering and the Natarajan dimension for concept classes
over an arbitrary label type, and proves the Natarajan lemma: over a finite
label type of cardinality `k`, a class of Natarajan dimension at most `d`
induces at most `m ^ d * k ^ (2 * d)` distinct restrictions on any nonempty
sample of `m` points.

The public interface is set-based, over `ConceptClass α β`: the class
itself may be infinite; only the sample is finite. Shattering and dimension
need no finiteness on `β`; counting needs `[Fintype β]`. The proof goes
through a private finite-class core (`FinCore`) over `Fin k`: for each
realized labeling, one witness concept is chosen from the class, and the
finite witness class inherits both the trace count and the dimension bound.
The general finite-label case is transported along `β ≃ Fin (Fintype.card β)`.

## Main definitions

- `NShatters C s`: the class `C` N-shatters the sample `s`.
- `NDimLE C d`: the class `C` has Natarajan dimension at most `d`.
- `tracesCard C s`: the number of distinct restrictions of `C` to `s`.

## Main statements

- `nShatters_subset`: N-shattering is hereditary to subsets.
- `nDimLE_mono`: the dimension bound is monotone in `d`.
- `natarajan_lemma`: the Natarajan lemma growth bound.
- `nDimLE_zero`: under a zero-dimensional bound, all concepts agree everywhere.
- `tracesCard_coe_finset`: trace-count bridge for coerced finite classes.
- `natarajan_lemma_finset`: the lemma for executable finite classes.

## References

* B. K. Natarajan, *On learning sets and functions*, Machine Learning 4 (1989), 67-97,
  doi:10.1007/BF00114804.
* S. Shalev-Shwartz and S. Ben-David,
  *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press,
  2014, Chapter 29 (Multiclass Learnability), Definition 29.1 and the Natarajan lemma.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- A concept class `C` over an arbitrary label type *N-shatters* a finite
sample `s` if there are two labelings `f₀ f₁` of the domain, disagreeing at
every point of `s`, such that every subset `t` of `s` is realized by some
concept agreeing with `f₁` on `t` and with `f₀` on the rest of `s`. The class
itself may be infinite. -/
def NShatters {α β : Type*} (C : ConceptClass α β)
    (s : Finset α) : Prop :=
  ∃ f₀ f₁ : α → β, (∀ x ∈ s, f₀ x ≠ f₁ x) ∧
    ∀ t : Finset α, t ⊆ s → ∃ h ∈ C,
      (∀ x ∈ t, h x = f₁ x) ∧ ∀ x ∈ s, x ∉ t → h x = f₀ x

/-- A concept class has *Natarajan dimension at most `d`* if no set of `d + 1`
points is N-shattered by it. Stated in `≤`-form to avoid supremum conventions
for the dimension itself. -/
def NDimLE {α β : Type*} (C : ConceptClass α β) (d : ℕ) : Prop :=
  ∀ s : Finset α, s.card = d + 1 → ¬ NShatters C s

open scoped Classical in
/-- The number of distinct restrictions of the concepts in `C` to the sample
`s`: the labelings of `s` realized by some concept in `C`. The class itself
may be infinite; only the sample is finite. Needs a finite label type. -/
noncomputable def tracesCard {α β : Type*} [Fintype β]
    (C : ConceptClass α β) (s : Finset α) : ℕ :=
  (Finset.univ.filter fun g : s → β =>
    ∃ c ∈ C, ∀ x : s, c x.val = g x).card

/-- N-shattering is hereditary: if `C` N-shatters `s`, it N-shatters every
subset of `s`. -/
theorem nShatters_subset {α β : Type*} (C : ConceptClass α β)
    (s t : Finset α) (h : NShatters C s) (hsub : t ⊆ s) :
    NShatters C t := by
  obtain ⟨f₀, f₁, hne, hwit⟩ := h
  refine ⟨f₀, f₁, fun x hx => hne x (hsub hx), fun u hu => ?_⟩
  obtain ⟨h, mh, h1, h0⟩ := hwit u (hu.trans hsub)
  exact ⟨h, mh, h1, fun x hx hxu => h0 x (hsub hx) hxu⟩

/-- The `NDimLE` bound is monotone in `d`: a `(d' + 1)`-set contains a
`(d + 1)`-subset, to which shattering descends. -/
theorem nDimLE_mono {α β : Type*} (C : ConceptClass α β)
    (d d' : ℕ) (hle : d ≤ d') (hd : NDimLE C d) : NDimLE C d' := by
  intro s hs hsh
  have hle' : d + 1 ≤ s.card := by omega
  obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hle'
  exact hd t hcard (nShatters_subset C s t hsh hts)

/-- Two concepts of `C` that disagree at `x` witness that `C` N-shatters the
singleton `{x}`. -/
private theorem nShatters_singleton_of_ne {α β : Type*} (C : ConceptClass α β)
    {c₁ c₂ : α → β} (m₁ : c₁ ∈ C) (m₂ : c₂ ∈ C) {x : α} (hne : c₁ x ≠ c₂ x) :
    NShatters C {x} := by
  refine ⟨c₁, c₂, ?_, ?_⟩
  · intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact hne
  · intro t ht
    obtain rfl | rfl := Finset.subset_singleton_iff.mp ht
    · exact ⟨c₁, m₁, fun z hz => absurd hz (Finset.notMem_empty z),
        fun z _ _ => rfl⟩
    · exact ⟨c₂, m₂, fun z _ => rfl,
        fun z hz1 hz2 => absurd hz1 hz2⟩

namespace FinCore

/-- For a class `C`, a finite sample `s'`, a point `x` and labels `a, b`, take the concepts in
`C` with value `a` at `x` that agree on `s'` with a concept in `C` with value `b` at `x`. -/
private def branchClass {α β : Type*} (C : ConceptClass α β) (s' : Finset α) (x : α) (a b : β) :
    ConceptClass α β :=
  {h | h ∈ C ∧ h x = a ∧ ∃ h₂ ∈ C, (∀ y ∈ s', h₂ y = h y) ∧ h₂ x = b}

/-- On a domain with decidable equality, let `T ⊆ s'` be finite samples and `a ≠ b` two labels.
If the branch class of `C` for `s'`, `x` and these labels N-shatters `T`, then `C` N-shatters
`insert x T`: choose the partner exactly when the requested subset contains `x`. -/
private theorem nShatters_insert_of_branchClass {α β : Type*} [decEq : DecidableEq α]
    {C : ConceptClass α β} {s' T : Finset α} {x : α} (hT : T ⊆ s') {a b : β}
    (hab : a ≠ b) (h : NShatters (branchClass C s' x a b) T) : NShatters C (insert x T) := by
  obtain ⟨f₀, f₁, hne, hwit⟩ := h
  refine ⟨Function.update f₀ x a, Function.update f₁ x b, fun y hy => ?_, fun U hU => ?_⟩
  · rcases eq_or_ne y x with rfl | hyx
    · simpa using hab
    · simpa [hyx] using hne y (Finset.mem_of_mem_insert_of_ne hy hyx)
  obtain ⟨h₁, ⟨m₁, hxa, h₂, m₂, hagree, hxb⟩, hp₁, hp₀⟩ :=
    hwit (U.erase x) (Finset.subset_insert_iff.mp hU)
  have hext (y : α) (hy : y ∈ T) : (if x ∈ U then h₂ else h₁) y = h₁ y := by
    split
    · exact hagree y (hT hy)
    · rfl
  refine ⟨if x ∈ U then h₂ else h₁, by split <;> assumption, fun y hy => ?_, fun y hy hyU => ?_⟩
  · rcases eq_or_ne y x with rfl | hyx
    · simp [hy, hxb]
    rw [hext y (Finset.mem_of_mem_insert_of_ne (hU hy) hyx), Function.update_of_ne hyx]
    exact hp₁ y (Finset.mem_erase.2 ⟨hyx, hy⟩)
  · rcases eq_or_ne y x with rfl | hyx
    · simp [hyU, hxa]
    have hyT := Finset.mem_of_mem_insert_of_ne hy hyx
    rw [hext y hyT, Function.update_of_ne hyx]
    exact hp₀ y hyT fun h => hyU (Finset.mem_of_mem_erase h)

open Classical in
/-- For a class `C` over finitely many labels and a point `x` in a finite sample `s`, the trace
count on `s` is at most the count on `s.erase x` plus the counts there for the branch classes
indexed by ordered pairs of distinct labels. -/
private theorem tracesCard_erase_le {α β : Type*} [labels : Fintype β]
    (C : ConceptClass α β) (s : Finset α) (x : α) (hx : x ∈ s) :
    tracesCard C s ≤ tracesCard C (s.erase x) + ∑ p ∈ (Finset.univ : Finset β).offDiag,
      tracesCard (branchClass C (s.erase x) x p.1 p.2) (s.erase x) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, -⟩
  · simp [tracesCard]
  let S : ConceptClass α β → Finset (s.erase x → β) := fun D =>
    Finset.univ.filter fun g => ∃ c ∈ D, ∀ y : s.erase x, c y = g y
  -- Choose one extension of each realized restriction. Only the other extensions need a tag.
  have : Nonempty (α → β) := ⟨c₀⟩
  have key : ∀ g ∈ S C, ∃ c ∈ C, ∀ y : s.erase x, c y = g y :=
    fun _ hg => (Finset.mem_filter.1 hg).2
  choose! v hv using key
  let r : (s → β) → s.erase x → β := fun g y => g ⟨y, Finset.mem_of_mem_erase y.2⟩
  let F : (s → β) → (s.erase x → β) × Option (β × β) := fun g =>
    (r g, if g ⟨x, hx⟩ = v (r g) x then none else some (g ⟨x, hx⟩, v (r g) x))
  refine (Finset.card_le_card_of_injOn (t := (S C).image (·, none) ∪
    (Finset.univ : Finset β).offDiag.biUnion fun p =>
      (S (branchClass C (s.erase x) x p.1 p.2)).image (·, some p)) F ?_ ?_).trans ?_
  · intro g hg
    obtain ⟨c, hc, hcg⟩ := (Finset.mem_filter.1 hg).2
    have hcr : ∀ y : s.erase x, c y = r g y := fun y => hcg ⟨y, Finset.mem_of_mem_erase y.2⟩
    have hr : r g ∈ S C := Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, hcr⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases h : g ⟨x, hx⟩ = v (r g) x
    · exact Or.inl (Finset.mem_image.2 ⟨r g, hr, by simp [F, h]⟩)
    · obtain ⟨hvC, hvr⟩ := hv _ hr
      have hbranch : c ∈ branchClass C (s.erase x) x (g ⟨x, hx⟩) (v (r g) x) :=
        ⟨hc, hcg ⟨x, hx⟩, v (r g), hvC, fun y hy => (hvr ⟨y, hy⟩).trans (hcr ⟨y, hy⟩).symm, rfl⟩
      exact Or.inr (Finset.mem_biUnion.2 ⟨(g ⟨x, hx⟩, v (r g) x), by simpa using h,
        Finset.mem_image.2 ⟨r g, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hbranch, hcr⟩,
          by simp [F, h]⟩⟩)
  · intro g₁ _ g₂ _ h
    let label := fun p : (s.erase x → β) × Option (β × β) => p.2.elim (v p.1 x) Prod.fst
    have decode (g : s → β) : label (F g) = g ⟨x, hx⟩ := by
      dsimp only [label, F]
      split_ifs with heq
      · exact heq.symm
      · rfl
    funext y
    by_cases hy : y.1 = x
    · rw [show y = ⟨x, hx⟩ from Subtype.ext hy, ← decode g₁, h, decode]
    · exact congrFun (congrArg Prod.fst h) ⟨y, Finset.mem_erase.2 ⟨hy, y.2⟩⟩
  · exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => Finset.card_image_le)))

/-- Let `C` have a finite label type of size `k` and `s` be a nonempty finite sample. If `C`
N-shatters no subset of `s` of size `d + 1`, its trace count on `s` is at most
`s.card ^ d * k ^ (2 * d)`. -/
private theorem natarajan_aux {α β : Type*} [labels : Fintype β] (s : Finset α) (d : ℕ)
    (C : ConceptClass α β) (hrel : ∀ T ⊆ s, T.card = d + 1 → ¬ NShatters C T) (hs : s.Nonempty) :
    tracesCard C s ≤ s.card ^ d * Fintype.card β ^ (2 * d) := by
  classical
  induction s using Finset.strongInductionOn generalizing d C with
  | _ s ih =>
    cases d with
    | zero =>
      refine (Finset.card_le_one.2 fun g₁ hg₁ g₂ hg₂ => funext fun y => ?_).trans (by simp)
      obtain ⟨c₁, m₁, h₁⟩ := (Finset.mem_filter.1 hg₁).2
      obtain ⟨c₂, m₂, h₂⟩ := (Finset.mem_filter.1 hg₂).2
      rw [← h₁, ← h₂]
      by_contra hne
      exact hrel {y.1} (Finset.singleton_subset_iff.2 y.2) (Finset.card_singleton _)
        (nShatters_singleton_of_ne C m₁ m₂ hne)
    | succ d =>
      obtain ⟨x, hx⟩ := hs
      have hcard := Finset.card_erase_add_one hx
      rcases (s.erase x).eq_empty_or_nonempty with hs' | hs'
      · rw [hs', Finset.card_empty] at hcard
        refine (Finset.card_le_univ _).trans ?_
        rw [Fintype.card_fun, Fintype.card_coe, ← hcard, zero_add, pow_one, one_pow, one_mul]
        exact Nat.le_self_pow (by omega) _
      · specialize ih (s.erase x) (Finset.erase_ssubset hx)
        have herase := ih (d + 1) C (fun T hT => hrel T (hT.trans (Finset.erase_subset _ _))) hs'
        -- In a branch, a shattered subset would gain one point on returning to `C`.
        have hbranch : ∀ p ∈ (Finset.univ : Finset β).offDiag,
            tracesCard (branchClass C (s.erase x) x p.1 p.2) (s.erase x) ≤
              (s.erase x).card ^ d * Fintype.card β ^ (2 * d) := by
          intro p hp
          refine ih d _ ?_ hs'
          intro T hT hTc hsh
          have hxT : x ∉ T := fun h => Finset.notMem_erase x s (hT h)
          apply hrel (insert x T) (Finset.insert_subset hx (hT.trans (Finset.erase_subset _ _)))
          · rw [Finset.card_insert_of_notMem hxT, hTc]
          · exact nShatters_insert_of_branchClass hT (Finset.mem_offDiag.1 hp).2.2 hsh
        have hsum := Finset.sum_le_card_nsmul _ _ _ hbranch
        rw [smul_eq_mul, Finset.offDiag_card, Finset.card_univ] at hsum
        refine (tracesCard_erase_le C s x hx).trans ((add_le_add herase hsum).trans ?_)
        rw [← hcard]
        generalize (s.erase x).card = t
        generalize Fintype.card β = k
        calc t ^ (d + 1) * k ^ (2 * (d + 1)) + (k * k - k) * (t ^ d * k ^ (2 * d))
            ≤ t ^ (d + 1) * k ^ (2 * (d + 1)) + k * k * (t ^ d * k ^ (2 * d)) := by
              gcongr
              exact Nat.sub_le _ _
          _ = t ^ d * (t + 1) * k ^ (2 * (d + 1)) := by ring
          _ ≤ (t + 1) ^ d * (t + 1) * k ^ (2 * (d + 1)) := by
              gcongr
              exact Nat.le_succ t
          _ = (t + 1) ^ (d + 1) * k ^ (2 * (d + 1)) := by rw [pow_succ]

end FinCore

/-- Under `NDimLE C 0`, any two concepts in `C` agree at every point: a
disagreement at `x` would N-shatter the singleton `{x}`. -/
theorem nDimLE_zero {α β : Type*} (C : ConceptClass α β)
    (hd : NDimLE C 0) (c₁ c₂ : α → β) (m₁ : c₁ ∈ C) (m₂ : c₂ ∈ C)
    (x : α) : c₁ x = c₂ x := by
  by_contra hne
  exact hd {x} (Finset.card_singleton x) (nShatters_singleton_of_ne C m₁ m₂ hne)

/-- The Natarajan lemma: if `C` over a finite label type has Natarajan
dimension at most `d`, the number of distinct restrictions of `C` to any
nonempty sample `s` is at most `s.card ^ d * (Fintype.card β) ^ (2 * d)`.
The class may be infinite: the `Fin` case chooses one witness concept in
`C` per realized labeling and applies the finite-class core; the general
case is transported along `β ≃ Fin (Fintype.card β)`.

Corners: the empty sample is excluded by `hs` (a single empty restriction
would exceed `0 ^ d * k ^ (2 * d) = 0` for `d ≥ 1` with `k` the label
cardinality); the empty class gives zero restrictions; `Fintype.card β = 0`
forces no realized labeling on a nonempty sample; at `Fintype.card β = 1`
no nonempty set is N-shattered and the bound holds trivially. -/
theorem natarajan_lemma {α β : Type*} [Fintype β]
    (C : ConceptClass α β) (d : ℕ) (hd : NDimLE C d) (s : Finset α)
    (hs : s.Nonempty) :
    tracesCard C s ≤ s.card ^ d * (Fintype.card β) ^ (2 * d) := by
  classical
  -- Index the finite witness class by realized traces and relabel its concepts in one step.
  let e := Fintype.equivFin β
  let T := {g : s → β // ∃ c ∈ C, ∀ x : s, c x = g x}
  choose c hc hcg using fun g : T => g.property
  let W : ConceptClass α (Fin (Fintype.card β)) := Set.range fun g : T => e ∘ c g
  have htraces : tracesCard C s = tracesCard W s := by
    refine Finset.card_equiv (Equiv.piCongrRight fun _ : s => e) fun g => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hg
      let t : T := ⟨g, hg⟩
      exact ⟨e ∘ c t, ⟨t, rfl⟩, fun x => congrArg e (hcg t x)⟩
    · rintro ⟨_, ⟨t, rfl⟩, h⟩
      exact ⟨c t, hc t, fun x => e.injective (h x)⟩
  have hdW : NDimLE W d := by
    rintro u hu ⟨f₀, f₁, hne, hwit⟩
    refine hd u hu ⟨e.symm ∘ f₀, e.symm ∘ f₁, fun x hx => e.symm.injective.ne (hne x hx), ?_⟩
    intro v hv
    obtain ⟨_, ⟨t, rfl⟩, h₁, h₀⟩ := hwit v hv
    exact ⟨c t, hc t, fun x hx => e.eq_symm_apply.mpr (h₁ x hx),
      fun x hx hxv => e.eq_symm_apply.mpr (h₀ x hx hxv)⟩
  rw [htraces]
  simpa only [Fintype.card_fin] using FinCore.natarajan_aux s d W (fun u _ => hdW u) hs

/-- The set-based trace count on a coerced finite class agrees with the
image-of-finite-class count. -/
theorem tracesCard_coe_finset {α β : Type*} [Fintype β] [DecidableEq β]
    (H : Finset (α → β)) (s : Finset α) :
    tracesCard (↑H : ConceptClass α β) s =
      (H.image fun h (x : s) => h x.val).card := by
  unfold tracesCard
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨c, hc, hcg⟩
    exact ⟨c, hc, funext hcg⟩
  · rintro ⟨h, mh, rfl⟩
    exact ⟨h, mh, fun x => rfl⟩

/-- Finite-class corollary of the Natarajan lemma, stated with a `Finset`
throughout: the dimension hypothesis takes the coerced class and the
conclusion counts the image of the finite class. -/
theorem natarajan_lemma_finset {α β : Type*} [Fintype β] [DecidableEq β]
    (H : Finset (α → β)) (d : ℕ)
    (hd : NDimLE (↑H : ConceptClass α β) d) (s : Finset α)
    (hs : s.Nonempty) :
    (H.image fun h (x : s) => h x.val).card ≤
      s.card ^ d * (Fintype.card β) ^ (2 * d) := by
  rw [← tracesCard_coe_finset]
  exact natarajan_lemma _ d hd s hs

end Cslib.MachineLearning.PACLearning
