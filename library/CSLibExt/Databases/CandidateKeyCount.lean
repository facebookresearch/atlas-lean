/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Finset.Powerset

/-!
# The number of candidate keys

This file extends `CSLibExt.Databases.FunctionalDependencies` without changing it.

* `candidateKeys F`: the candidate keys of a finite set `F` of functional dependencies.
* `isAntichain_candidateKeys`: no candidate key is contained in another one.
* `card_candidateKeys_le`: over `n` attributes there are at most `n.choose (n / 2)` candidate
  keys, by Sperner's theorem (`IsAntichain.sperner`).
* `uniformKeyFDs k`: the dependencies `K → A` for all sets `K` of `k` attributes.
  `isCandidateKey_uniformKeyFDs_iff`: for `k ≤ n` its candidate keys are exactly the sets of `k`
  attributes, so for `k = n / 2` the bound is attained (`card_candidateKeys_uniformKeyFDs`).

## References

* [J. Demetrovics, *On the equivalence of candidate keys with Sperner systems*, Acta Cybernetica 4
  (1979), 247–252 (§3, p. 248, and §4, Lemmas 1 and 2, Theorem 2,
  p. 250)][demetrovics1979equivalence].
* §4 (p. 250) of that article credits earlier work of J. Demetrovics, *On the number of candidate
  keys*, Information Processing Letters 7 (1978), 266–269, which was not read for this file.
-/

@[expose] public section

namespace Cslib.Databases

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Candidate keys.** For a finite set $F$ of functional dependencies over a finite set of
attributes, the finite set of all candidate keys of $F$.

Source: derived here. -/
def candidateKeys (F : Finset (FD A)) : Finset (Finset A) :=
  Finset.univ.filter (IsCandidateKey F)

theorem mem_candidateKeys {F : Finset (FD A)} {K : Finset A} :
    K ∈ candidateKeys F ↔ IsCandidateKey F K := by
  simp [candidateKeys]

/-- **Candidate keys form an antichain.** For a finite set $F$ of functional dependencies over a
finite set of attributes, no candidate key of $F$ is contained in a different candidate key of $F$.

Source: [J. Demetrovics, *On the equivalence of candidate keys with Sperner systems*, Acta
Cybernetica 4 (1979), 247–252 (§3, p. 248)][demetrovics1979equivalence], which observes that the
candidate keys of a relation form a Sperner system unless the whole set of attributes is the only
one; the version for sets of functional dependencies is derived here. -/
theorem isAntichain_candidateKeys (F : Finset (FD A)) :
    IsAntichain (· ⊆ ·) (candidateKeys F : Set (Finset A)) := by
  intro K hK K' hK' hne hsub
  rw [Finset.mem_coe, mem_candidateKeys] at hK hK'
  exact hK'.2 K (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hK.1

/-- **At most $\binom{n}{\lfloor n/2 \rfloor}$ candidate keys.** For a finite set $F$ of
functional dependencies over $n$ attributes, $F$ has at most $\binom{n}{\lfloor n/2 \rfloor}$
candidate keys.

Source: [J. Demetrovics, *On the equivalence of candidate keys with Sperner systems*, Acta
Cybernetica 4 (1979), 247–252 (Lemma 1 and Theorem 2, p. 250)][demetrovics1979equivalence], which
bound the candidate keys of a relation; the version for sets of functional dependencies is derived
here. -/
theorem card_candidateKeys_le (F : Finset (FD A)) :
    (candidateKeys F).card ≤ (Fintype.card A).choose (Fintype.card A / 2) :=
  (isAntichain_candidateKeys F).sperner

/-- **The uniform key dependencies.** Let $A$ be a finite set of attributes. For $k \in \mathbb{N}$,
the uniform key dependencies of size $k$ are the functional dependencies $K \to A$ for all subsets
$K \subseteq A$ with $k$ elements.

Source: derived here. -/
def uniformKeyFDs (k : ℕ) : Finset (FD A) :=
  (Finset.univ.powersetCard k).image fun K => ⟨K, Finset.univ⟩

/-- **Superkeys of the uniform key dependencies.** Let $A$ be a finite set of attributes and
$k \le |A|$. A set $K \subseteq A$ is a superkey for the uniform key dependencies of size $k$
exactly when $K$ has at least $k$ elements.

Source: derived here. -/
theorem isSuperkey_uniformKeyFDs_iff {k : ℕ} (hk : k ≤ Fintype.card A) {K : Finset A} :
    IsSuperkey (uniformKeyFDs k) K ↔ k ≤ K.card := by
  constructor
  · intro hK
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, ha⟩ : ∃ a, a ∉ K := by
      by_contra hall
      rw [not_exists_not] at hall
      rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hlt
      omega
    -- Two tuples that agree exactly on `K` satisfy every dependency, since every left side has
    -- more attributes than `K`; but they differ at `a`.
    let t : A → Bool := fun _ => true
    let u : A → Bool := fun b => decide (b ∈ K)
    have hsat : Satisfies ({t, u} : Set (A → Bool)) (uniformKeyFDs k) := by
      intro g hg
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hg
      rw [Finset.mem_powersetCard] at hL
      obtain ⟨b, hbL, hbK⟩ : ∃ b ∈ L, b ∉ K := by
        by_contra hc
        have hLK : L ⊆ K := fun b hb => by
          by_contra hbK
          exact hc ⟨b, hb, hbK⟩
        have := Finset.card_le_card hLK
        omega
      intro x hx y hy hagree
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact fun _ _ => rfl
      · exact absurd (hagree b hbL) (by simp [t, u, hbK])
      · exact absurd (hagree b hbL) (by simp [t, u, hbK])
      · exact fun _ _ => rfl
    have hag : ∀ c ∈ K, t c = u c := fun c hc => by simp [t, u, hc]
    have htu := hK.eq_of_agree hsat (Set.mem_insert t _)
      (Set.mem_insert_of_mem t (Set.mem_singleton u)) hag
    have := congrFun htu a
    simp [t, u, ha] at this
  · intro hK
    obtain ⟨L, hLK, hLc⟩ := Finset.exists_subset_card_eq hK
    have hmem : (⟨L, Finset.univ⟩ : FD A) ∈ uniformKeyFDs k :=
      Finset.mem_image.mpr ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLc⟩, rfl⟩
    exact IsSuperkey.mono (Derives.mem hmem) hLK

/-- **Candidate keys of the uniform key dependencies.** Let $A$ be a finite set of attributes and
$k \le |A|$. The candidate keys of the uniform key dependencies of size $k$ are exactly the
subsets of $A$ with $k$ elements.

Source: derived here. -/
theorem isCandidateKey_uniformKeyFDs_iff {k : ℕ} (hk : k ≤ Fintype.card A) {K : Finset A} :
    IsCandidateKey (uniformKeyFDs k) K ↔ K.card = k := by
  rw [isCandidateKey_iff, isSuperkey_uniformKeyFDs_iff hk]
  constructor
  · rintro ⟨hK, hmin⟩
    by_contra hne
    have hlt : k < K.card := lt_of_le_of_ne hK (Ne.symm hne)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have h := hmin a ha
    rw [isSuperkey_uniformKeyFDs_iff hk, Finset.card_erase_of_mem ha] at h
    omega
  · intro hK
    refine ⟨hK.ge, fun a ha => ?_⟩
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    rw [isSuperkey_uniformKeyFDs_iff hk, Finset.card_erase_of_mem ha]
    omega

theorem candidateKeys_uniformKeyFDs {k : ℕ} (hk : k ≤ Fintype.card A) :
    candidateKeys (uniformKeyFDs (A := A) k) = Finset.univ.powersetCard k := by
  ext K
  rw [mem_candidateKeys, isCandidateKey_uniformKeyFDs_iff hk, Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and]

/-- **The bound is attained.** Let $A$ be a finite set of $n$ attributes. The functional
dependencies $K \to A$ for all subsets $K \subseteq A$ with $\lfloor n/2 \rfloor$ elements have
exactly $\binom{n}{\lfloor n/2 \rfloor}$ candidate keys.

Source: [J. Demetrovics, *On the equivalence of candidate keys with Sperner systems*, Acta
Cybernetica 4 (1979), 247–252 (Theorem 2, p. 250)][demetrovics1979equivalence], which shows that
some relation attains the bound; the attainment by this family of dependencies is derived here. -/
theorem card_candidateKeys_uniformKeyFDs :
    (candidateKeys (uniformKeyFDs (A := A) (Fintype.card A / 2))).card =
      (Fintype.card A).choose (Fintype.card A / 2) := by
  rw [candidateKeys_uniformKeyFDs (Nat.div_le_self _ _), Finset.card_powersetCard,
    Finset.card_univ]

end Cslib.Databases
