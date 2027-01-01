/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.BeliefRevision.KMRevision
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Preorder.Finite

/-!
# Katsuno–Mendelzon update

The Katsuno–Mendelzon update postulates (U1)–(U8) on finite model sets and the representation
theorem (Theorem 3.1): an operator satisfies (U1)–(U8) iff it is induced by a faithful
assignment of partial preorders, one per interpretation, and iff it is induced by such an
assignment of partial orders. Winslett's possible models approach (PMA) is the instance given
by inclusion of difference sets; Example 3.1 shows PMA violates the revision postulate (R2).

Formulas are represented by their model sets (`Interp` and `minSet` are imported from
`KMRevision`), so (U4) is congruence in the model sets and empty model sets are allowed.

## References

* H. Katsuno and A. O. Mendelzon, *On the Difference between Updating a Knowledge Base and
  Revising It*. A preliminary version appeared in KR 1991. Locators follow the 21-page
  extended version: complete formulas §2 (p. 4); PMA §3.1 (p. 6); Example 3.1 (p. 7);
  (U1)–(U8) §3.2 (p. 7); Theorem 3.1 in the Appendix (p. 16), labelled Theorem 3.4 in the
  main text (p. 9); the identity-or-strict-part conversion in the proof sketch (p. 10).
* M. Winslett, *Reasoning about Action Using a Possible Models Approach*, AAAI 1988.
-/

@[expose] public section

namespace Cslib.BeliefRevision

/-! ## Update definitions -/

/-- A model set `A` is complete (KM §2) if for every sentence `C` it implies `C` or implies
`¬C`, that is `A ⊆ C` or `A ⊆ Cᶜ`. The empty (inconsistent) model set is complete; see
`isComplete_iff_card_le_one`. -/
def IsComplete {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Finset (Interp σ)) : Prop :=
  ∀ C : Finset (Interp σ), A ⊆ C ∨ A ⊆ Cᶜ

/-- The Katsuno–Mendelzon update postulates (U1)–(U8) for an operator on model sets, after
Katsuno & Mendelzon, *On the Difference between Updating a Knowledge Base and Revising It*,
§3.2. For model sets `A`, `A₁`, `A₂` (old knowledge bases) and `B`, `B₁`, `B₂`, `C`
(sentences): (U1) the update implies the new sentence; (U2) if `A ⊆ B` the update is `A`;
(U3) nonempty `A` and `B` give a nonempty update; (U4) syntax irrelevance, here congruence in
the model sets; (U5) `upd A B ∩ C ⊆ upd A (B ∩ C)`; (U6) if `upd A B₁ ⊆ B₂` and
`upd A B₂ ⊆ B₁` then `upd A B₁ = upd A B₂`; (U7) if `A` is complete then
`upd A B₁ ∩ upd A B₂ ⊆ upd A (B₁ ∪ B₂)`; (U8) `upd (A₁ ∪ A₂) B = upd A₁ B ∪ upd A₂ B`. -/
structure SatisfiesKMUpdate {σ : Type*} [Fintype σ] [DecidableEq σ]
    (upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)) : Prop where
  u1 : ∀ A B, upd A B ⊆ B
  u2 : ∀ A B, A ⊆ B → upd A B = A
  u3 : ∀ A B, A.Nonempty → B.Nonempty → (upd A B).Nonempty
  u4 : ∀ A A' B B', A = A' → B = B' → upd A B = upd A' B'
  u5 : ∀ A B C, upd A B ∩ C ⊆ upd A (B ∩ C)
  u6 : ∀ A B₁ B₂, upd A B₁ ⊆ B₂ → upd A B₂ ⊆ B₁ → upd A B₁ = upd A B₂
  u7 : ∀ A B₁ B₂, IsComplete A → upd A B₁ ∩ upd A B₂ ⊆ upd A (B₁ ∪ B₂)
  u8 : ∀ A₁ A₂ B, upd (A₁ ∪ A₂) B = upd A₁ B ∪ upd A₂ B

/-- A faithful update assignment (KM §3.2): to each interpretation `I`, a partial preorder
`ord I` on interpretations (reflexive and transitive, not necessarily total), where
`ord I J K` reads `J ≤_I K`, such that `I` is strictly below every other interpretation:
`ord I I J ∧ ¬ ord I J I` whenever `I ≠ J`. Unlike the revision `FaithfulAssignment`, the order
is indexed by an interpretation rather than a model set, and need not be total. -/
structure FaithfulUpdateAssignment (σ : Type*) [Fintype σ] [DecidableEq σ] where
  ord : Interp σ → Interp σ → Interp σ → Prop
  refl : ∀ I J, ord I J J
  trans : ∀ I J K L, ord I J K → ord I K L → ord I J L
  faithful : ∀ I J, I ≠ J → ord I I J ∧ ¬ ord I J I

/-- The identity-or-strict-part reflexification of a relation `R` (KM, proof of Theorem 3.1,
2 ⇒ 3): `J` precedes `K` iff `J = K` or `R J K ∧ ¬ R K J`. It has the same strict part as `R`,
hence the same minimal elements, and it is antisymmetric. It breaks no ties: distinct
`R`-equivalent elements become incomparable. -/
def idOrStrict {α : Type*} (R : α → α → Prop) (J K : α) : Prop :=
  J = K ∨ (R J K ∧ ¬ R K J)

/-- Winslett's `Diff(I, J)` (KM §3.1): the atoms on which `I` and `J` differ. -/
def pmaDiff {σ : Type*} [Fintype σ] [DecidableEq σ] (I J : Interp σ) : Finset σ :=
  Finset.univ.filter fun a => I a ≠ J a

/-- Winslett's order relative to `I` (KM §3.1): `pmaLe I J₁ J₂`, written `J₁ ≤_{I,pma} J₂`,
holds iff `Diff(I, J₁) ⊆ Diff(I, J₂)`. Closeness is inclusion of the sets of changed atoms, not
comparison of their sizes. -/
def pmaLe {σ : Type*} [Fintype σ] [DecidableEq σ] (I J₁ J₂ : Interp σ) : Prop :=
  pmaDiff I J₁ ⊆ pmaDiff I J₂

/-- The PMA orders form a faithful update assignment: each `pmaLe I` is reflexive and
transitive, and `I` is its strict minimum because `Diff(I, I)` is empty. -/
def pmaAssignment (σ : Type*) [Fintype σ] [DecidableEq σ] : FaithfulUpdateAssignment σ where
  ord := pmaLe
  refl := by
    intro I J
    exact Finset.Subset.refl _
  trans := by
    intro I J K L h₁ h₂
    exact Finset.Subset.trans h₁ h₂
  faithful := by
    intro I J hIJ
    unfold pmaLe
    refine ⟨?_, ?_⟩
    · intro a ha
      simp [pmaDiff] at ha
    · intro h
      apply hIJ
      funext a
      by_contra hne
      have ha : a ∈ pmaDiff I J := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
      have hmem := h ha
      simp [pmaDiff] at hmem

/-- Winslett's possible models approach (KM §3.1): each model `I` of the old knowledge base
selects the `≤_{I,pma}`-minimal models of the new sentence (KM's `Incorporate(Mod(μ), I)`), and
the update is the union of these selections. -/
noncomputable def pmaUpdate {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A B : Finset (Interp σ)) : Finset (Interp σ) :=
  A.biUnion fun I => minSet (pmaLe I) B

/-! ## The representation theorem and its instances -/

/-- A model set is complete iff it has at most one model; the empty (inconsistent) model set
is complete. -/
theorem isComplete_iff_card_le_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (Interp σ)) : IsComplete A ↔ A.card ≤ 1 := by
  refine ⟨fun h => Finset.card_le_one.2 fun x hx y hy => ?_, fun h C => ?_⟩
  · rcases h {x} with hC | hC
    · exact (Finset.mem_singleton.1 (hC hy)).symm
    · simpa using hC hx
  · by_cases hC : ∃ x ∈ A, x ∈ C
    · obtain ⟨x, hx, hxC⟩ := hC
      exact .inl fun y hy => Finset.card_le_one.1 h x hx y hy ▸ hxC
    · exact .inr fun y hy => Finset.mem_compl.2 fun hyC => hC ⟨y, hy, hyC⟩

/-- `idOrStrict R` is reflexive. -/
theorem idOrStrict_refl {α : Type*} (R : α → α → Prop) (J : α) : idOrStrict R J J := by
  exact Or.inl rfl

/-- `idOrStrict R` is transitive when `R` is. -/
theorem idOrStrict_trans {α : Type*} {R : α → α → Prop}
    (hR : ∀ J K L, R J K → R K L → R J L) (J K L : α) :
    idOrStrict R J K → idOrStrict R K L → idOrStrict R J L := by
  rintro (rfl | hJK) (rfl | hKL)
  · exact .inl rfl
  · exact .inr hKL
  · exact .inr hJK
  · exact .inr ⟨hR _ _ _ hJK.1 hKL.1, fun hLJ => hKL.2 (hR _ _ _ hLJ hJK.1)⟩

/-- `idOrStrict R` is antisymmetric, for every relation `R`. -/
theorem idOrStrict_antisymm {α : Type*} (R : α → α → Prop) (J K : α) :
    idOrStrict R J K → idOrStrict R K J → J = K := by
  rintro (rfl | hJK) hKJ
  · rfl
  · exact Or.elim hKJ Eq.symm fun h => absurd h.1 hJK.2

/-- `idOrStrict R` has the same strict part as `R` (KM p. 10: `J <_I J'` iff `J <'_I J'`).
In particular it keeps faithfulness. -/
theorem idOrStrict_strict_iff {α : Type*} (R : α → α → Prop) (J K : α) :
    (idOrStrict R J K ∧ ¬ idOrStrict R K J) ↔ (R J K ∧ ¬ R K J) := by
  constructor
  · rintro ⟨rfl | h, hn⟩
    · exact (hn (.inl rfl)).elim
    · exact h
  · intro h
    refine ⟨.inr h, fun hKJ => ?_⟩
    obtain rfl := idOrStrict_antisymm R J K (.inr h) hKJ
    exact h.2 h.1

/-- The identity-or-strict-part conversion keeps every Min set. -/
theorem minSet_idOrStrict {σ : Type*} [Fintype σ] [DecidableEq σ]
    (le : Interp σ → Interp σ → Prop) (B : Finset (Interp σ)) :
    minSet (idOrStrict le) B = minSet le B := by
  apply Finset.ext
  intro I
  simp only [mem_minSet, idOrStrict_strict_iff]

/-- For a faithful update assignment `G` on a finite signature with decidable equality,
if `I` belongs to the finite model set `B`, it is the unique `G.ord I`-minimal model of `B`. -/
private theorem minSet_eq_singleton {σ : Type*} [Fintype σ] [DecidableEq σ]
    (G : FaithfulUpdateAssignment σ) {I : Interp σ} {B : Finset (Interp σ)} (hI : I ∈ B) :
    minSet (G.ord I) B = {I} := by
  ext K
  rw [mem_minSet, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    by_contra hKI
    exact h I hI (G.faithful I K (Ne.symm hKI))
  · rintro rfl
    refine ⟨hI, fun J _ h => ?_⟩
    rcases eq_or_ne K J with rfl | hne
    · exact h.2 h.1
    · exact h.2 (G.faithful K J hne).1

private def fwdOrd {σ : Type*} [Fintype σ]
    (upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ))
    (I J K : Interp σ) : Prop :=
  J ∈ upd {I} {J, K}

/-- For an update operator satisfying (U1)–(U8) on finite model sets over a finite signature
with decidable equality, if `C ⊆ B`, then every model of `upd A B` in `C` belongs to `upd A C`. -/
private theorem u5_restrict {σ : Type*} [Fintype σ] [DecidableEq σ]
    {upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)}
    (h : SatisfiesKMUpdate upd) {A B C : Finset (Interp σ)} (hCB : C ⊆ B)
    {J : Interp σ} (hJB : J ∈ upd A B) (hJC : J ∈ C) : J ∈ upd A C := by
  have hJ := h.u5 A B C (Finset.mem_inter.mpr ⟨hJB, hJC⟩)
  rwa [Finset.inter_eq_right.mpr hCB] at hJ

private theorem fwdOrd_faithful {σ : Type*} [Fintype σ] [DecidableEq σ]
    {upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)}
    (h : SatisfiesKMUpdate upd) {I J : Interp σ} (hne : I ≠ J) :
    fwdOrd upd I I J ∧ ¬ fwdOrd upd I J I := by
  unfold fwdOrd
  rw [h.u2 {I} {I, J} (by simp), h.u2 {I} {J, I} (by simp)]
  simpa using hne.symm

/-- Suppose `upd` satisfies (U1)–(U8) on finite model sets over a finite signature with
decidable equality. If `J` strictly precedes `K` and `K` strictly precedes `L` in the pairwise
relation induced by updating `{I}`, then `J` strictly precedes `L` in that relation. -/
private theorem fwdOrd_strict_trans {σ : Type*} [Fintype σ] [DecidableEq σ]
    {upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)}
    (h : SatisfiesKMUpdate upd) {I J K L : Interp σ}
    (hJK : fwdOrd upd I J K ∧ ¬ fwdOrd upd I K J) (hKL : fwdOrd upd I K L ∧ ¬ fwdOrd upd I L K) :
    fwdOrd upd I J L ∧ ¬ fwdOrd upd I L J := by
  unfold fwdOrd at *
  have hT : upd {I} {J, K, L} = {J} := by
    refine (h.u3 _ _ (Finset.singleton_nonempty I)
      (Finset.insert_nonempty _ _)).subset_singleton_iff.1 fun X hX => ?_
    have hX' := h.u1 _ _ hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX' ⊢
    rcases hX' with rfl | rfl | rfl
    · rfl
    · exact absurd (u5_restrict h (by grind) hX (by simp)) hJK.2
    · exact absurd (u5_restrict h (by grind) hX (by simp)) hKL.2
  have hJL : upd {I} {J, L} = {J} :=
    (h.u6 _ _ _ ((h.u1 _ _).trans (by grind)) (by simp [hT])).trans hT
  have hLJ : L ≠ J := by
    rintro rfl
    exact hJK.2 hKL.1
  rw [Finset.pair_comm L J, hJL]
  simpa using hLJ

private theorem upd_singleton_eq_minSet {σ : Type*} [Fintype σ] [DecidableEq σ]
    {upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)}
    (h : SatisfiesKMUpdate upd) (I : Interp σ) (B : Finset (Interp σ)) :
    upd {I} B = minSet (idOrStrict (fwdOrd upd I)) B := by
  ext J
  simp only [mem_minSet, idOrStrict_strict_iff, fwdOrd]
  refine ⟨fun hJ => ⟨h.u1 _ _ hJ, fun X hX hXJ => hXJ.2 (u5_restrict h ?_ hJ (by simp))⟩, ?_⟩
  · exact Finset.insert_subset (h.u1 _ _ hJ) (by simpa using hX)
  · rintro ⟨hJB, hmin⟩
    have hpair : ∀ X ∈ B, J ∈ upd {I} {J, X} := fun X hX => by
      by_contra hJX
      obtain ⟨Y, hY⟩ := h.u3 {I} {X, J} (Finset.singleton_nonempty I) (Finset.insert_nonempty _ _)
      have hY' := h.u1 _ _ hY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hY'
      rcases hY' with rfl | rfl
      · exact hmin Y hX ⟨hY, hJX⟩
      · exact hJX (by rwa [Finset.pair_comm])
    have key : ∀ S ⊆ B, J ∈ upd {I} (insert J S) := by
      intro S
      induction S using Finset.induction with
      | empty => simpa using hpair J hJB
      | insert X S _ ih =>
          intro hS
          rw [Finset.insert_subset_iff] at hS
          have := h.u7 {I} _ _ ((isComplete_iff_card_le_one _).2 (by simp))
            (Finset.mem_inter.2 ⟨hpair X hS.1, ih hS.2⟩)
          rwa [show insert J (insert X S) = {J, X} ∪ insert J S by grind]
    simpa [hJB] using key B subset_rfl

private theorem upd_eq_biUnion_singleton {σ : Type*} [Fintype σ] [DecidableEq σ]
    {upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)}
    (h : SatisfiesKMUpdate upd) (A B : Finset (Interp σ)) :
    upd A B = A.biUnion fun I => upd {I} B := by
  induction A using Finset.induction with
  | empty => simpa using h.u2 ∅ B (Finset.empty_subset B)
  | insert X S _ ih =>
      rw [Finset.insert_eq, h.u8, ih, Finset.union_biUnion, Finset.singleton_biUnion]

/-- An operator induced by a faithful assignment `G`, in the sense that `upd A B` is the
union over the models `I` of `A` of the `G.ord I`-minimal models of `B` for all `A` and `B`,
satisfies (U1)–(U8). -/
private theorem satisfiesKMUpdate_of_assignment {σ : Type*} [Fintype σ] [DecidableEq σ]
    (upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ))
    (G : FaithfulUpdateAssignment σ)
    (hG : ∀ A B, upd A B = A.biUnion fun I => minSet (G.ord I) B) :
    SatisfiesKMUpdate upd := by
  have hmem {A B J} : J ∈ upd A B ↔
      ∃ I ∈ A, J ∈ B ∧ ∀ K ∈ B, ¬ (G.ord I K J ∧ ¬ G.ord I J K) := by
    simp only [hG, Finset.mem_biUnion, mem_minSet]
  -- For each old model, every candidate lies above a minimal model selected by the update.
  have below {A B : Finset (Interp σ)} {I J : Interp σ} (hI : I ∈ A) (hJ : J ∈ B) :
      ∃ K ∈ upd A B, G.ord I K J := by
    let _ : Preorder (Interp σ) :=
      { le := G.ord I, lt := fun K L => G.ord I K L ∧ ¬ G.ord I L K,
        le_refl := G.refl I, le_trans := G.trans I }
    obtain ⟨K, hKJ, hK⟩ := B.exists_le_minimal hJ
    exact ⟨K, hmem.2 ⟨I, hI, hK.1, fun _ hL => hK.not_lt hL⟩, hKJ⟩
  refine ⟨?u1, ?u2, ?u3, ?u4, ?u5, ?u6, ?u7, ?u8⟩
  case u1 =>
    intro A B J hJ
    obtain ⟨_, _, hB, _⟩ := hmem.1 hJ
    exact hB
  case u2 =>
    intro A B hAB
    rw [hG, Finset.biUnion_congr rfl fun I hI => minSet_eq_singleton G (hAB hI)]
    exact Finset.biUnion_singleton_eq_self
  case u3 =>
    rintro A B ⟨I, hI⟩ ⟨J, hJ⟩
    obtain ⟨K, hK, -⟩ := below hI hJ
    exact ⟨K, hK⟩
  case u4 => exact fun _ _ _ _ hA hB => congrArg₂ upd hA hB
  case u5 =>
    intro A B C J hJ
    obtain ⟨hJ, hC⟩ := Finset.mem_inter.1 hJ
    obtain ⟨I, hI, hB, hmin⟩ := hmem.1 hJ
    exact hmem.2 ⟨I, hI, Finset.mem_inter.2 ⟨hB, hC⟩,
      fun K hK => hmin K (Finset.mem_of_mem_inter_left hK)⟩
  case u6 =>
    intro A B₁ B₂ h₁ h₂
    have incl {B C} (hBC : upd A B ⊆ C) (hCB : upd A C ⊆ B) : upd A B ⊆ upd A C := by
      intro J hJ
      obtain ⟨I, hI, -, hmin⟩ := hmem.1 hJ
      refine hmem.2 ⟨I, hI, hBC hJ, fun K hK hKJ => ?_⟩
      obtain ⟨L, hL, hLK⟩ := below hI hK
      exact hmin L (hCB hL)
        ⟨G.trans I _ _ _ hLK hKJ.1, fun hJL => hKJ.2 (G.trans I _ _ _ hJL hLK)⟩
    exact (incl h₁ h₂).antisymm (incl h₂ h₁)
  case u7 =>
    intro A B₁ B₂ hA J hJ
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hJ
    obtain ⟨I, hI, hB, h1⟩ := hmem.1 h1
    obtain ⟨I', hI', -, h2⟩ := hmem.1 h2
    obtain rfl := Finset.card_le_one.1 ((isComplete_iff_card_le_one A).1 hA) I hI I' hI'
    exact hmem.2 ⟨I, hI, Finset.mem_union_left _ hB,
      fun K hK => (Finset.mem_union.1 hK).elim (h1 K) (h2 K)⟩
  case u8 =>
    intro A₁ A₂ B
    rw [hG, hG, hG, Finset.union_biUnion]

/-- **Katsuno–Mendelzon update representation theorem**, Theorem 3.1, conditions 1 ⇔ 2: an
update operator on model sets satisfies (U1)–(U8) if and only if there is a faithful
assignment of partial preorders such that `upd A B` is the union, over the models `I` of `A`,
of the `G.ord I`-minimal models of `B`, for every `A` and `B`. -/
theorem km_update_representation {σ : Type*} [Fintype σ] [DecidableEq σ]
    (upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)) :
    SatisfiesKMUpdate upd ↔
      ∃ G : FaithfulUpdateAssignment σ,
        ∀ A B, upd A B = A.biUnion fun I => minSet (G.ord I) B := by
  refine ⟨fun h => ?_, fun ⟨G, hG⟩ => satisfiesKMUpdate_of_assignment upd G hG⟩
  refine ⟨⟨fun I => idOrStrict (fwdOrd upd I), fun _ => idOrStrict_refl _, ?_, ?_⟩, ?_⟩
  · rintro I J K L (rfl | h1) (rfl | h2)
    exacts [.inl rfl, .inr h2, .inr h1, .inr (fwdOrd_strict_trans h h1 h2)]
  · exact fun I J hne => (idOrStrict_strict_iff _ _ _).2 (fwdOrd_faithful h hne)
  · intro A B
    rw [upd_eq_biUnion_singleton h]
    exact Finset.biUnion_congr rfl fun I _ => upd_singleton_eq_minSet h I B

/-- Theorem 3.1, conditions 1 ⇔ 3: the same representation with every `G.ord I` a partial
order, that is, antisymmetric as well. -/
theorem km_update_representation_partialOrder {σ : Type*} [Fintype σ] [DecidableEq σ]
    (upd : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)) :
    SatisfiesKMUpdate upd ↔
      ∃ G : FaithfulUpdateAssignment σ, (∀ I J K, G.ord I J K → G.ord I K J → J = K) ∧
        ∀ A B, upd A B = A.biUnion fun I => minSet (G.ord I) B := by
  refine ⟨fun h => ?_, fun ⟨G, _, hG⟩ => satisfiesKMUpdate_of_assignment upd G hG⟩
  obtain ⟨G, hG⟩ := (km_update_representation upd).1 h
  exact ⟨⟨fun I => idOrStrict (G.ord I), fun _ => idOrStrict_refl _,
    fun I => idOrStrict_trans (G.trans I),
    fun I J hne => (idOrStrict_strict_iff _ _ _).2 (G.faithful I J hne)⟩,
    fun _ => idOrStrict_antisymm _, fun A B => by simp only [hG, minSet_idOrStrict]⟩

/-- The PMA order relative to `I` is antisymmetric: an interpretation is determined by `I` and
its `Diff` from `I`. With `pmaAssignment`, PMA is a faithful partial-order assignment. -/
theorem pmaLe_antisymm {σ : Type*} [Fintype σ] [DecidableEq σ] {I J K : Interp σ}
    (h₁ : pmaLe I J K) (h₂ : pmaLe I K J) : J = K := by
  have heq : pmaDiff I J = pmaDiff I K := Finset.Subset.antisymm h₁ h₂
  funext a
  have hmem : (I a ≠ J a) ↔ (I a ≠ K a) := by
    have h := Finset.ext_iff.mp heq a
    simpa [pmaDiff] using h
  cases hI : I a <;> cases hJ : J a <;> cases hK : K a <;> simp_all

/-- Winslett's PMA satisfies (U1)–(U8): it is the instance of Theorem 3.1 given by
`pmaAssignment`. KM derive this from the theorem; it is not a separately numbered result. -/
theorem pma_satisfiesKMUpdate {σ : Type*} [Fintype σ] [DecidableEq σ] :
    SatisfiesKMUpdate (σ := σ) pmaUpdate := by
  apply (km_update_representation_partialOrder pmaUpdate).mpr
  exact ⟨pmaAssignment σ, fun I J K h₁ h₂ => pmaLe_antisymm h₁ h₂, fun A B => rfl⟩

/-- KM Example 3.1, with atom `0` for `b` and atom `1` for `m`, writing `10` for
`![true, false]`: updating `A = {10, 01}`, the models of `(b ∧ ¬m) ∨ (¬b ∧ m)`, by
`B = {10, 11}`, the models of `b`, gives `B`. -/
theorem pma_example_3_1 :
    pmaUpdate ({![true, false], ![false, true]} : Finset (Interp (Fin 2)))
        {![true, false], ![true, true]} = {![true, false], ![true, true]} := by
  ext X
  simp only [pmaUpdate, Finset.mem_biUnion, mem_minSet, pmaLe]
  revert X
  decide

/-- In Example 3.1, `A ∩ B = {10}` is nonempty, so (R2) would require the result `{10}`. -/
theorem km_example_3_1_inter :
    ({![true, false], ![false, true]} ∩ {![true, false], ![true, true]} :
        Finset (Interp (Fin 2))) = {![true, false]} := by
  decide

/-- PMA violates the revision postulate (R2), the field `SatisfiesKM.r2`, on two atoms, as
Example 3.1 witnesses. This is an existential statement about one signature and one operator. -/
theorem pma_violates_r2 :
    ∃ A B : Finset (Interp (Fin 2)), (A ∩ B).Nonempty ∧ pmaUpdate A B ≠ A ∩ B := by
  refine ⟨{![true, false], ![false, true]}, {![true, false], ![true, true]},
    ⟨![true, false], by decide⟩, ?_⟩
  rw [pma_example_3_1, km_example_3_1_inter]
  decide


end Cslib.BeliefRevision
