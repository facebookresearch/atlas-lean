/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Databases.MultivaluedDependencies

/-!
# Project-join normal form implies fourth normal form, which implies BCNF

For a schema `U` with functional dependencies `F` and join dependencies `J` (multivalued
dependencies entering `J` as binary join dependencies), project-join normal form (`IsPJNF`)
implies fourth normal form (`IsFourthNF`), and fourth normal form implies Boyce–Codd normal form,
read on the functional dependencies implied by `F` and `J`.

For project-join normal form, take a nontrivial implied multivalued dependency `X ↠ Y`, with
`Y ⊄ X` and `X ∪ Y ≠ U`. If `X` were not a superkey, the relation of two tuples that agree exactly
on `X` would satisfy every implied key dependency, as no key is contained in `X`; project-join
normal form would make the multivalued dependency hold in it, and the exchanged tuple would differ
from both tuples, on an attribute of `Y \ X` and on one outside `X ∪ Y`. A nontrivial implied
functional dependency `X → Y` implies `X ↠ Y`, and if `X ∪ Y = U` it makes `X` a superkey
directly. Boyce–Codd normal form is the first clause of fourth normal form, and the functional
dependencies derivable by Armstrong's axioms from the implied ones are implied.

## Main results

* `isFourthNF_of_isPJNF_and_isBCNF_of_isFourthNF`: project-join normal form implies fourth normal
  form, and fourth normal form implies Boyce–Codd normal form.

The set of implied functional dependencies `impliedFDs`, its membership lemma `mem_impliedFDs`
and private lemmas are helpers, with `--` comments.

## Implementation notes

* Implication is that of `ImpliesFD` and `ImpliesJD`: over the relations over `U` with values in
  a type `D` that satisfy `F` on `U` and every join dependency of `J`. When `D` has at most one
  value, every functional dependency with both sides in `U` is implied once every join dependency
  of `J` is over `U`, and fourth normal form then holds.
* Boyce–Codd normal form is stated twice: as the source's condition on the implied functional
  dependencies, which is the first clause of `IsFourthNF`, and as `IsBCNF` for the set of implied
  functional dependencies with both sides in `U`.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  http://webdam.inria.fr/Alice/pdfs/all.pdf: Definitions 11.2.1 and 11.2.2 (pp. 251–252) and
  Exercises 11.6 and 11.7 (p. 267); read in the authors' web edition.
* R. Fagin, "Normal forms and relational database operators", *Proceedings of ACM SIGMOD*, 1979,
  Theorem 5 (not read).
-/

@[expose] public section

namespace Cslib.Databases

variable {A D : Type*} [Fintype A] [DecidableEq A] [DecidableEq D]

variable (D) in
-- The functional dependencies with both sides in `U` that `F` and `J` imply over `U`, for values
-- in `D`.
@[nolint docBlame]
noncomputable def impliedFDs (U : Finset A) (F : Finset (FD A)) (J : Finset (JD A)) :
    Finset (FD A) :=
  haveI := Classical.decPred (ImpliesFD D U F J)
  ((U.powerset ×ˢ U.powerset).image fun p => (⟨p.1, p.2⟩ : FD A)).filter (ImpliesFD D U F J)

-- A functional dependency is in `impliedFDs D U F J` exactly when `F` and `J` imply it.
theorem mem_impliedFDs {U : Finset A} {F : Finset (FD A)} {J : Finset (JD A)} {f : FD A} :
    f ∈ impliedFDs D U F J ↔ ImpliesFD D U F J f := by
  classical
  unfold impliedFDs
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(f.lhs, f.rhs), ?_, rfl⟩, h⟩⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h.2.1, Finset.mem_powerset.mpr h.2.2.1⟩

-- If `F` and `J` imply the key dependency `K → U` and `K ⊆ X ⊆ U`, they imply `X → U`.
private theorem impliesFD_key_mono {U K X : Finset A} {F : Finset (FD A)} {J : Finset (JD A)}
    (h : ImpliesFD D U F J ⟨K, U⟩) (hKX : K ⊆ X) (hX : X ⊆ U) : ImpliesFD D U F J ⟨X, U⟩ :=
  ⟨h.1, hX, subset_rfl, fun r hr hF hJ t ht u hu hagree =>
    h.2.2.2 r hr hF hJ t ht u hu fun a ha => hagree a (hKX ha)⟩

-- In project-join normal form, the left side of a nontrivial implied multivalued dependency is a
-- superkey.
private theorem impliesFD_key_of_isPJNF {U : Finset A} {F : Finset (FD A)} {J : Finset (JD A)}
    (h : IsPJNF D U F J) {X Y : Finset A} (hX : X ⊆ U) (hY : Y ⊆ U) (hYX : ¬ Y ⊆ X)
    (hXY : X ∪ Y ≠ U) (hmvd : ImpliesJD D U F J (MVD.toJD U ⟨X, Y⟩)) :
    ImpliesFD D U F J ⟨X, U⟩ := by
  by_contra hXU
  rcases subsingleton_or_nontrivial D with hD | hD
  · apply hXU
    refine ⟨h.1, hX, subset_rfl, fun r hr _ _ t ht u hu _ a ha => ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (((hr t ht) a).mpr ha)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (((hr u hu) a).mpr ha)
    rw [hx, hy, Subsingleton.elim x y]
  obtain ⟨d₀, d₁, hd⟩ := exists_pair_ne D
  -- Two tuples over `U` that agree exactly on `X`.
  let t : Tuple A D := fun a => if a ∈ U then some d₀ else none
  let u : Tuple A D := fun a => if a ∈ U then (if a ∈ X then some d₀ else some d₁) else none
  have htU : t.IsOver U := fun a => by
    by_cases ha : a ∈ U <;> simp [t, ha]
  have huU : u.IsOver U := fun a => by
    by_cases ha : a ∈ U <;> by_cases hb : a ∈ X <;> simp [u, ha, hb]
  have htuX : ∀ a ∈ X, t a = u a := fun a ha => by simp [t, u, hX ha, ha]
  have hne : ∀ a ∈ U, a ∉ X → t a ≠ u a := fun a ha hb => by simp [t, u, ha, hb, hd]
  let r : Finset (Tuple A D) := {t, u}
  have hr : IsOver U r := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact htU
    · rw [Finset.mem_singleton.mp hw]
      exact huU
  -- No implied key is contained in `X`, so the two tuples satisfy every implied key.
  have hkeys : ∀ K ⊆ U, ImpliesFD D U F J ⟨K, U⟩ →
      FD.HoldsIn ⟨K, U⟩ (↑r : Set (Tuple A D)) := by
    intro K hK hKimp
    have hKX : ¬ K ⊆ X := fun hKX => hXU (impliesFD_key_mono hKimp hKX hX)
    obtain ⟨b, hbK, hbX⟩ := Finset.not_subset.mp hKX
    intro w₁ hw₁ w₂ hw₂ hagr a _
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
    · rfl
    · exact absurd (hagr b hbK) (hne b (hK hbK) hbX)
    · exact absurd (hagr b hbK).symm (hne b (hK hbK) hbX)
    · rfl
  have hjd : MVD.HoldsIn U ⟨X, Y⟩ r := h.2 _ (MVD.toJD_isOver hX hY) hmvd r hr hkeys
  obtain ⟨w, hw, hwt, hwu⟩ := (MVD.holdsIn_iff_exchange hr hX hY).mp hjd t (by simp [r]) u
    (by simp [r]) htuX
  obtain ⟨a, haY, haX⟩ := Finset.not_subset.mp hYX
  obtain ⟨b, hbU, hbXY⟩ : ∃ b ∈ U, b ∉ X ∪ Y := Finset.not_subset.mp fun hsub =>
    hXY (Finset.Subset.antisymm (Finset.union_subset hX hY) hsub)
  rcases Finset.mem_insert.mp hw with rfl | hw'
  · have hb := hwu b (Finset.mem_sdiff.mpr ⟨hbU, fun hbY => hbXY (Finset.mem_union_right _ hbY)⟩)
    exact hne b hbU (fun hbX => hbXY (Finset.mem_union_left _ hbX)) hb
  · rw [Finset.mem_singleton.mp hw'] at hwt
    exact hne a (hY haY) haX (hwt a (Finset.mem_union_right _ haY)).symm

/-- **Project-join normal form implies fourth normal form, which implies BCNF.** Let $U$ be a
finite set of attributes and $\Sigma$ a set of dependencies over $U$: a finite set $F$ of
functional dependencies and a finite set $J$ of join dependencies over $U$, multivalued
dependencies entering $J$ as binary join dependencies. Write $\Sigma \models \sigma$ when the
dependency $\sigma$, with its attributes in $U$, holds in every relation over $U$ with values in a
fixed type $D$ that satisfies $F$ on $U$ (every functional dependency derivable from $F$ with both
sides in $U$ holds in it) and every join dependency of $J$, and call $X \subseteq U$ a *superkey*
when $\Sigma \models X \to U$. Then:

1. if $(U, \Sigma)$ is in project-join normal form, that is, every join dependency over $U$
   implied by $\Sigma$ holds in every relation over $U$ with values in $D$ that satisfies every
   key dependency $X \to U$ implied by $\Sigma$, then it is in fourth normal form: for all
   $X, Y \subseteq U$ with $Y \not\subseteq X$, if $\Sigma \models X \to Y$, or if
   $\Sigma \models X \twoheadrightarrow Y$ and $X \cup Y \ne U$, then $X$ is a superkey;
2. if $(U, \Sigma)$ is in fourth normal form, then it is in Boyce–Codd normal form: for all
   $X, Y \subseteq U$ with $Y \not\subseteq X$ and $\Sigma \models X \to Y$, the set $X$ is a
   superkey; and the set of functional dependencies with both sides in $U$ implied by $\Sigma$ is
   in Boyce–Codd normal form on $U$ as a set of functional dependencies: for every dependency
   $X \to Y$ derivable from it by Armstrong's axioms with $X, Y \subseteq U$, either
   $Y \subseteq X$ or $X \to U$ is derivable from it.

Source: derived here, for Exercise 11.7(b) and (c) of S. Abiteboul, R. Hull and V. Vianu,
*Foundations of Databases*, Addison-Wesley, 1995 (read in the authors' web edition), p. 267, and
the remark after Definition 11.2.2 (p. 252), which are stated there for a schema whose
dependencies may be functional, multivalued and join dependencies, with Boyce–Codd normal form as
in its Definition 11.2.1 (p. 251) and project-join normal form as in its Exercise 11.6 (p. 267);
fourth normal form is taken here with the condition $X \cup Y \ne U$ for multivalued
dependencies, and implication over the relations with values in any fixed type. -/
theorem isFourthNF_of_isPJNF_and_isBCNF_of_isFourthNF {U : Finset A} {F : Finset (FD A)}
    {J : Finset (JD A)} :
    (IsPJNF D U F J → IsFourthNF D U F J) ∧
      (IsFourthNF D U F J →
        (∀ X ⊆ U, ∀ Y ⊆ U, ¬ Y ⊆ X → ImpliesFD D U F J ⟨X, Y⟩ → ImpliesFD D U F J ⟨X, U⟩) ∧
          IsBCNF (impliedFDs D U F J) U) := by
  refine ⟨fun h => ⟨h.1, fun X hX Y hY hYX hfd => ?_, fun X hX Y hY hYX hXY hmvd =>
    impliesFD_key_of_isPJNF h hX hY hYX hXY hmvd⟩, fun h => ⟨h.2.1, ?_⟩⟩
  · by_cases hXY : X ∪ Y = U
    · refine ⟨h.1, hX, subset_rfl, fun r hr hF hJ t ht u hu hagree a ha => ?_⟩
      rw [← hXY] at ha
      rcases Finset.mem_union.mp ha with haX | haY
      · exact hagree a haX
      · exact hfd.2.2.2 r hr hF hJ t ht u hu hagree a haY
    · exact impliesFD_key_of_isPJNF h hX hY hYX hXY
        ⟨h.1, MVD.toJD_isOver hX hY, fun r hr hF hJ =>
          MVD.holdsIn_of_holdsIn_fd hr hX hY (hfd.2.2.2 r hr hF hJ)⟩
  · intro X hX Y hY hder
    by_cases hYX : Y ⊆ X
    · exact Or.inl hYX
    · refine Or.inr (Derives.mem (mem_impliedFDs.mpr (h.2.1 X hX Y hY hYX ?_)))
      refine ⟨h.1, hX, hY, fun r hr hF hJ => hder.sound fun f hf => ?_⟩
      exact (mem_impliedFDs.mp hf).2.2.2 r hr hF hJ

end Cslib.Databases
