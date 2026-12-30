/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

/-!
# Katsuno–Mendelzon belief revision: postulates and representation

Revision operators on finite model sets of a finite propositional signature:
the postulates (R1)–(R6) (`SatisfiesKM`), faithful assignments of total
preorders, the representation theorem (`km_representation`: (R1)–(R6) hold
exactly for the operators that select minimal models of a faithful
assignment), and Dalal's Hamming-distance revision (`dalalRev`,
`dalal_satisfiesKM`) as the standard concrete instance.

## References

* H. Katsuno and A. O. Mendelzon, *On the Difference between Updating a
  Knowledge Base and Revising It*, KR 1991, §2.
* M. Dalal, *Investigations into a Theory of Knowledge Base Revision:
  Preliminary Report*, AAAI 1988.
-/

@[expose] public section

namespace Cslib.BeliefRevision

/-- Interpretations of a propositional signature `σ`, which may be any type: assignments of
truth values to the atoms. Finiteness of `σ` and decidable equality are assumptions of the
model-set revision development that uses it (`minSet`, `dalalRev`), not of `Interp`.
Throughout, a propositional formula is represented
semantically by its model set, a `Finset` of interpretations; this is the
semantic representation in which Katsuno–Mendelzon's syntax-irrelevance
postulate (R4) is a congruence property of equality of model sets. -/
abbrev Interp (σ : Type*) : Type _ := σ → Bool

/-- The Katsuno–Mendelzon revision postulates (R1)–(R6) for an operator on
model sets, after Katsuno & Mendelzon, *On the Difference between Updating a
Knowledge Base and Revising It* (KR 1991), §2.1. For model sets `A` (the old
knowledge base), `B` (the new sentence) and `C` (a further sentence):
(R1) the revision implies the new sentence; (R2) if `A ∩ B` is nonempty the
revision is `A ∩ B`; (R3) a satisfiable new sentence has a satisfiable
revision; (R4) syntax irrelevance, here congruence in the model sets;
(R5) `(rev A B) ∩ C ⊆ rev A (B ∩ C)`; (R6) the reverse inclusion when the
left side is nonempty. -/
structure SatisfiesKM {σ : Type*} [Fintype σ] [DecidableEq σ]
    (rev : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)) : Prop where
  r1 : ∀ A B, rev A B ⊆ B
  r2 : ∀ A B, (A ∩ B).Nonempty → rev A B = A ∩ B
  r3 : ∀ A B, B.Nonempty → (rev A B).Nonempty
  r4 : ∀ A A' B B', A = A' → B = B' → rev A B = rev A' B'
  r5 : ∀ A B C, rev A B ∩ C ⊆ rev A (B ∩ C)
  r6 : ∀ A B C, (rev A B ∩ C).Nonempty → rev A (B ∩ C) ⊆ rev A B ∩ C

/-- A faithful assignment (KM §2.2): to each model set `A`, a total preorder
`ord A` on interpretations such that models of `A` are never strictly below
other models of `A`, and every model of `A` is strictly below every
non-model. The third KM clause, dependence only on the model set, is built
into the semantic representation. Here `I` is strictly below `J` for `ord A`
when `ord A I J ∧ ¬ ord A J I`. -/
structure FaithfulAssignment (σ : Type*) [Fintype σ] [DecidableEq σ] where
  ord : Finset (Interp σ) → Interp σ → Interp σ → Prop
  refl : ∀ A I, ord A I I
  trans : ∀ A I J K, ord A I J → ord A J K → ord A I K
  total : ∀ A I J, ord A I J ∨ ord A J I
  faithful_models : ∀ A, ∀ I ∈ A, ∀ J ∈ A, ¬ (ord A I J ∧ ¬ ord A J I)
  faithful_strict : ∀ A, ∀ I ∈ A, ∀ J ∉ A, ord A I J ∧ ¬ ord A J I

open Classical in
/-- The `le`-minimal elements of a finite set of interpretations: `I ∈ B`
with no `J ∈ B` strictly below `I`. -/
noncomputable def minSet {σ : Type*} [Fintype σ] [DecidableEq σ]
    (le : Interp σ → Interp σ → Prop) (B : Finset (Interp σ)) : Finset (Interp σ) :=
  B.filter (fun I => ∀ J ∈ B, ¬ (le J I ∧ ¬ le I J))

theorem mem_minSet {σ : Type*} [Fintype σ] [DecidableEq σ]
    (le : Interp σ → Interp σ → Prop) (B : Finset (Interp σ)) (I : Interp σ) :
    I ∈ minSet le B ↔ I ∈ B ∧ ∀ J ∈ B, ¬ (le J I ∧ ¬ le I J) := by
  classical
  unfold minSet
  exact Finset.mem_filter

theorem minSet_subset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (le : Interp σ → Interp σ → Prop) (B : Finset (Interp σ)) :
    minSet le B ⊆ B := by
  classical
  unfold minSet
  exact Finset.filter_subset _ _

theorem minSet_nonempty_of_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : FaithfulAssignment σ) (A B : Finset (Interp σ)) (hB : B.Nonempty) :
    (minSet (F.ord A) B).Nonempty := by
  let _ : LE (Interp σ) := ⟨F.ord A⟩
  have : IsTrans (Interp σ) LE.le := ⟨F.trans A⟩
  obtain ⟨M, hM⟩ := B.exists_minimal hB
  exact ⟨M, (mem_minSet _ _ _).2 ⟨hM.prop, fun J hJ h => h.2 (hM.2 hJ h.1)⟩⟩

theorem minSet_eq_inter_of_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : FaithfulAssignment σ) (A B : Finset (Interp σ))
    (h : (A ∩ B).Nonempty) : minSet (F.ord A) B = A ∩ B := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨hKA, hKB⟩ := Finset.mem_inter.1 hK
  ext I
  rw [mem_minSet, Finset.mem_inter]
  refine ⟨fun ⟨hI, h⟩ => ⟨?_, hI⟩, fun ⟨hIA, hI⟩ => ⟨hI, fun J _ hJI => ?_⟩⟩
  · by_contra hIA
    exact h K hKB (F.faithful_strict A K hKA I hIA)
  · by_cases hJA : J ∈ A
    · exact F.faithful_models A J hJA I hIA hJI
    · exact hJI.2 (F.faithful_strict A I hIA J hJA).1

theorem minSet_inter_subset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : FaithfulAssignment σ) (A B C : Finset (Interp σ)) :
    minSet (F.ord A) B ∩ C ⊆ minSet (F.ord A) (B ∩ C) := by
  intro I
  simp only [Finset.mem_inter, mem_minSet]
  exact fun ⟨⟨hB, h⟩, hC⟩ => ⟨⟨hB, hC⟩, fun J hJ => h J hJ.1⟩

theorem minSet_subset_inter_of_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : FaithfulAssignment σ) (A B C : Finset (Interp σ))
    (hW : (minSet (F.ord A) B ∩ C).Nonempty) :
    minSet (F.ord A) (B ∩ C) ⊆ minSet (F.ord A) B ∩ C := by
  obtain ⟨W, hW⟩ := hW
  intro I
  simp only [Finset.mem_inter, mem_minSet] at hW ⊢
  refine fun ⟨⟨hB, hC⟩, h⟩ => ⟨⟨hB, fun J hJ hJI => ?_⟩, hC⟩
  have hIW : F.ord A I W := by
    by_contra hIW
    exact h W ⟨hW.1.1, hW.2⟩ ⟨(F.total A I W).resolve_left hIW, hIW⟩
  exact hW.1.2 J hJ ⟨F.trans A _ _ _ hJI.1 hIW, fun hWJ => hJI.2 (F.trans A _ _ _ hIW hWJ)⟩

theorem minSet_satisfiesKM {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : FaithfulAssignment σ) :
    SatisfiesKM (fun A B => minSet (F.ord A) B) where
  r1 := fun A B => minSet_subset _ _
  r2 := fun A B h => minSet_eq_inter_of_nonempty F A B h
  r3 := fun A B hB => minSet_nonempty_of_nonempty F A B hB
  r4 := by
    intro A A' B B' hA hB
    subst hA
    subst hB
    rfl
  r5 := fun A B C => minSet_inter_subset F A B C
  r6 := fun A B C h => minSet_subset_inter_of_nonempty F A B C h

/-- For a finite propositional signature `σ` with decidable equality, if `rev` satisfies
(R1)–(R6), `C ⊆ B` and some `x ∈ C` lies in `rev A B`, then revising `A` by `C` gives
`rev A B ∩ C`: (R5) and (R6) applied to `B` and `C`, with `B ∩ C = C`. -/
private theorem km_rev_eq_inter_of_subset {σ : Type*} [Fintype σ] [DecidableEq σ]
    (rev : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ))
    (hKM : SatisfiesKM rev) (A B C : Finset (Interp σ)) (hCB : C ⊆ B)
    {x : Interp σ} (hxB : x ∈ rev A B) (hxC : x ∈ C) :
    rev A C = rev A B ∩ C := by
  have hInter : B ∩ C = C := Finset.inter_eq_right.mpr hCB
  have hNon : (rev A B ∩ C).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxB, hxC⟩⟩
  have hR5 := hKM.r5 A B C
  have hR6 := hKM.r6 A B C hNon
  rw [hInter] at hR5 hR6
  exact Finset.Subset.antisymm hR6 hR5

/-- For a finite propositional signature `σ` with decidable equality, if `rev` satisfies
(R1)–(R6), then `I` lies in `rev A B` if and only if `I ∈ B` and `I ∈ rev A {I, J}` for every
`J ∈ B`. -/
private theorem km_mem_rev_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {rev : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)}
    (hKM : SatisfiesKM rev) (A B : Finset (Interp σ)) (I : Interp σ) :
    I ∈ rev A B ↔ I ∈ B ∧ ∀ J ∈ B, I ∈ rev A {I, J} := by
  have hpair {I J} (hI : I ∈ B) (hJ : J ∈ B) : ({I, J} : Finset (Interp σ)) ⊆ B := by grind
  refine ⟨fun hI => ⟨hKM.r1 A B hI, fun J hJ => ?_⟩, fun ⟨hI, h⟩ => ?_⟩
  · rw [km_rev_eq_inter_of_subset rev hKM A B _ (hpair (hKM.r1 A B hI) hJ) hI (by simp)]
    exact Finset.mem_inter.2 ⟨hI, by simp⟩
  · obtain ⟨J, hJ⟩ := hKM.r3 A B ⟨I, hI⟩
    have hIJ := h J (hKM.r1 A B hJ)
    rw [km_rev_eq_inter_of_subset rev hKM A B _ (hpair hI (hKM.r1 A B hJ)) hJ (by simp)] at hIJ
    exact (Finset.mem_inter.1 hIJ).1

/-- **Katsuno–Mendelzon representation theorem** (Theorem 2.1): a revision
operator on model sets satisfies (R1)–(R6) if and only if there is a faithful
assignment such that revising by `B` selects the `ord A`-minimal models of
`B`, for every `A` and `B`. -/
theorem km_representation {σ : Type*} [Fintype σ] [DecidableEq σ]
    (rev : Finset (Interp σ) → Finset (Interp σ) → Finset (Interp σ)) :
    SatisfiesKM rev ↔
      ∃ F : FaithfulAssignment σ, ∀ A B, rev A B = minSet (F.ord A) B := by
  constructor
  · intro hKM
    have hiff := km_mem_rev_iff hKM
    -- Revising by a pair keeps at least one of its elements.
    have hor (A : Finset (Interp σ)) (I J) : I ∈ rev A {I, J} ∨ J ∈ rev A {J, I} := by
      obtain ⟨X, hX⟩ := hKM.r3 A {I, J} (Finset.insert_nonempty _ _)
      have hX' := hKM.r1 _ _ hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX'
      rcases hX' with rfl | rfl
      · exact .inl hX
      · exact .inr (Finset.pair_comm I X ▸ hX)
    have hmem {A : Finset (Interp σ)} {I} (hI : I ∈ A) (J) : rev A {I, J} = A ∩ {I, J} :=
      hKM.r2 A _ ⟨I, by simp [hI]⟩
    refine ⟨⟨fun A I J => I ∈ rev A {I, J}, fun A I => ?_, fun A I J K hIJ hJK => ?_, hor,
      fun A I hI J hJ h => h.2 ?_, fun A I hI J hJ => ⟨?_, ?_⟩⟩, fun A B => ?_⟩
    · simpa using hor A I I
    · -- If `y` survives revision by `{I, J, K}` and `x` survives revision by `{x, y}`, then `x`
      -- survives revision by `{I, J, K}`.
      have step {x y} (hx : x ∈ ({I, J, K} : Finset (Interp σ))) (hy : y ∈ rev A {I, J, K})
          (hxy : x ∈ rev A {x, y}) : x ∈ rev A {I, J, K} := by
        rw [km_rev_eq_inter_of_subset rev hKM A {I, J, K} {x, y}
          (Finset.insert_subset hx (by simpa using hKM.r1 _ _ hy)) hy (by simp)] at hxy
        exact (Finset.mem_inter.1 hxy).1
      suffices hI : I ∈ rev A {I, J, K} from ((hiff _ _ _).1 hI).2 K (by simp)
      obtain ⟨X, hX⟩ := hKM.r3 A {I, J, K} (Finset.insert_nonempty _ _)
      have hX' := hKM.r1 _ _ hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX'
      rcases hX' with rfl | rfl | rfl
      · exact hX
      · exact step (by simp) hX hIJ
      · exact step (by simp) (step (by simp) hX hJK) hIJ
    · simp [hmem hJ, hJ]
    · simp [hmem hI, hI]
    · simp [Finset.pair_comm J I, hmem hI, hJ]
    · ext I
      rw [hiff, mem_minSet]
      refine and_congr_right fun _ => forall₂_congr fun J _ => ⟨fun h h' => h'.2 h, fun h => ?_⟩
      by_contra hIJ
      exact h ⟨(hor A I J).resolve_left hIJ, hIJ⟩
  · rintro ⟨F, hF⟩
    obtain rfl : rev = fun A B => minSet (F.ord A) B := funext₂ hF
    exact minSet_satisfiesKM F

/-- Hamming distance between two interpretations: the number of atoms on
which they differ. -/
def dalalDist {σ : Type*} [Fintype σ] [DecidableEq σ] (I J : Interp σ) : ℕ :=
  (Finset.univ.filter fun a => I a ≠ J a).card

/-- The Dalal key of an interpretation `J` relative to a model set `A`: its
least Hamming distance to a model in `A`. Dalal's original construction
(AAAI 1988) assumes a consistent knowledge base, so the empty case needs a
convention: here the key of every interpretation is `0` when `A` is empty
(so every interpretation is then Dalal-equivalent). This totalization is
an explicit extension of Dalal's definition, chosen so that `dalalRev`
satisfies the KM postulates also for the empty base. -/
noncomputable def dalalKey {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (Interp σ)) (J : Interp σ) : ℕ :=
  if h : A.Nonempty then (A.image (fun I => dalalDist I J)).min' (h.image _) else 0

/-- The Dalal preorder: `I` precedes `J` when `I` is at least as close to
`A` as `J` is, in Hamming distance. -/
def dalalLe {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (Interp σ)) (I J : Interp σ) : Prop :=
  dalalKey A I ≤ dalalKey A J

theorem dalalDist_self {σ : Type*} [Fintype σ] [DecidableEq σ] (I : Interp σ) :
    dalalDist I I = 0 := by
  simp [dalalDist]

theorem dalalDist_eq_of_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {I J : Interp σ} (h : dalalDist I J = 0) : I = J := by
  simpa [dalalDist, Finset.filter_eq_empty_iff, funext_iff] using h

theorem dalalKey_eq_zero_of_mem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (Interp σ)) (I : Interp σ) (hI : I ∈ A) : dalalKey A I = 0 := by
  rw [dalalKey, dite_eq_left ⟨I, hI⟩, ← Nat.le_zero]
  exact Finset.min'_le _ _
    (Finset.mem_image.2 ⟨I, hI, dalalDist_self I⟩ : 0 ∈ A.image (dalalDist · I))

theorem dalalKey_pos_of_notMem {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Finset (Interp σ)) (J : Interp σ) (hA : A.Nonempty) (hJ : J ∉ A) :
    0 < dalalKey A J := by
  rw [dalalKey, dite_eq_left hA, Finset.lt_min'_iff, Finset.forall_mem_image]
  exact fun K hK => Nat.pos_of_ne_zero fun h => hJ (dalalDist_eq_of_eq_zero h ▸ hK)

/-- The Dalal assignment is faithful. -/
noncomputable def dalalAssignment (σ : Type*) [Fintype σ] [DecidableEq σ] :
    FaithfulAssignment σ where
  ord := dalalLe
  refl := by
    intro A I
    exact Nat.le_refl _
  trans := by
    intro A I J K h1 h2
    exact Nat.le_trans h1 h2
  total := by
    intro A I J
    exact Nat.le_total _ _
  faithful_models := by
    intro A I hI J hJ hStrict
    have hI0 : dalalKey A I = 0 := dalalKey_eq_zero_of_mem A I hI
    have hJ0 : dalalKey A J = 0 := dalalKey_eq_zero_of_mem A J hJ
    have hJI : dalalLe A J I := by
      unfold dalalLe
      rw [hJ0, hI0]
    exact hStrict.2 hJI
  faithful_strict := by
    intro A I hI J hJ
    have hA : A.Nonempty := ⟨I, hI⟩
    have hI0 : dalalKey A I = 0 := dalalKey_eq_zero_of_mem A I hI
    have hJpos : 0 < dalalKey A J := dalalKey_pos_of_notMem A J hA hJ
    unfold dalalLe
    rw [hI0]
    constructor
    · exact Nat.zero_le _
    · intro hle
      omega

/-- Dalal's revision operator: revise by selecting the models of the new
sentence closest (in Hamming distance) to the old model set `A`, when `A` is nonempty.
For an empty old model set every key `dalalKey ∅ J` is `0`, so `dalalRev ∅ B = B`. -/
noncomputable def dalalRev {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A B : Finset (Interp σ)) : Finset (Interp σ) :=
  minSet (dalalLe A) B

/-- Dalal revision satisfies the KM postulates (nonvacuity of the
representation theorem's right-to-left direction, with an explicitly
constructed operator). -/
theorem dalal_satisfiesKM {σ : Type*} [Fintype σ] [DecidableEq σ] :
    SatisfiesKM (σ := σ) dalalRev := by
  exact minSet_satisfiesKM (dalalAssignment σ)

end Cslib.BeliefRevision
