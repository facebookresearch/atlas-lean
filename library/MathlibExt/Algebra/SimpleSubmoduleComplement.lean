/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Choosing a complement from a specified family of simple submodules

Given a finite-dimensional algebra `A` over a field `F`, a finite-dimensional `F`-vector space `V`
with a compatible left `A`-module structure, and an indexed family `S` of simple `A`-submodules
whose supremum is `⊤`, every `A`-submodule `W` admits a complement equal to the supremum of an
independent subfamily of `S`.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01, Chapter 7, conventions on p. 101 and Proposition 7.12, pp. 106–107.
-/

@[expose] public section

namespace MathlibExt.Algebra.SimpleSubmoduleComplementWanted

private theorem disjoint_of_isSimple_not_le {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
    {S U : Submodule A V} (hS : IsSimpleModule A S) (hnot : ¬ S ≤ U) : Disjoint S U := by
  have : IsSimpleModule A S := hS
  rw [disjoint_iff]
  let K : Submodule A S := U.comap S.subtype
  rcases eq_bot_or_eq_top K with hbot | htop
  · rw [eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hx.1⟩ : S) ∈ K := hx.2
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · exfalso
    apply hnot
    intro x hxS
    have hmem : (⟨x, hxS⟩ : S) ∈ K := by rw [htop]; trivial
    exact hmem

private theorem iSup_finset_insert {A V I : Type*} [Ring A] [AddCommGroup V] [Module A V]
    [DecidableEq I] (S : I → Submodule A V) (i : I) (J : Finset I) :
    (⨆ j : ((insert i J : Finset I) : Set I), S j) = S i ⊔ ⨆ j : (J : Set I), S j := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rcases Finset.mem_insert.mp j.property with h | hj
    · rw [h]
      exact le_sup_left
    · exact (le_iSup (fun k : (J : Set I) => S k) ⟨j.val, hj⟩).trans le_sup_right
  · refine sup_le ?_ (iSup_le fun j => ?_)
    · exact le_iSup (fun k : ((insert i J : Finset I) : Set I) => S k)
        ⟨i, Finset.mem_insert_self i J⟩
    · exact le_iSup (fun k : ((insert i J : Finset I) : Set I) => S k)
        ⟨j.val, Finset.mem_insert_of_mem j.property⟩

/-- **Choosing a complement from a specified family of simple submodules.** Let `A` be a
finite-dimensional unital algebra over a field `F`, and let `V` be a finite-dimensional
`F`-vector space with a left `A`-module structure compatible with its `F`-action. If a given
indexed family `S` of simple `A`-submodules has supremum `⊤`, then every `A`-submodule `W`
has a complement that is the supremum of an independent subfamily of `S`. The original
family need not be independent. Compatibility of the scalar actions is expressed by
`IsScalarTower F A V`.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01, Chapter 7, conventions on p. 101 and Proposition 7.12, pp. 106–107. -/
@[nolint unusedArguments] -- `[FiniteDimensional F A]` preserves the wanted statement verbatim.
public theorem exists_iSupIndep_isCompl
    (F A V : Type*) [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower F A V]
    [FiniteDimensional F V] (I : Type*) (S : I → Submodule A V)
    (h_simple : ∀ i, IsSimpleModule A (S i)) (h_sum : (⨆ i, S i) = ⊤)
    (W : Submodule A V) :
    ∃ J : Set I, iSupIndep (fun j : J => S j) ∧ IsCompl W (⨆ j : J, S j) := by
  classical
  have hstep : ∀ (n : ℕ) (J : Finset I),
      Module.finrank F V -
        Module.finrank F ((W ⊔ ⨆ j : (J : Set I), S j).restrictScalars F) = n →
      iSupIndep (fun j : (J : Set I) => S j) →
      Disjoint W (⨆ j : (J : Set I), S j) →
      ∃ K : Set I, iSupIndep (fun k : K => S k) ∧ IsCompl W (⨆ k : K, S k) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro J hgap h_ind h_disj
      let U : Submodule A V := W ⊔ ⨆ j : (J : Set I), S j
      by_cases hU : U = ⊤
      · refine ⟨(J : Set I), h_ind, ⟨h_disj, ?_⟩⟩
        rw [codisjoint_iff]
        exact hU
      · have hex : ∃ i : I, ¬ S i ≤ U := by
          by_contra h
          push Not at h
          exact hU (top_le_iff.mp (h_sum ▸ iSup_le h))
        obtain ⟨i, hi⟩ := hex
        have hdisj_i : Disjoint (S i) U := disjoint_of_isSimple_not_le (h_simple i) hi
        let J' : Finset I := insert i J
        have hsup' : (⨆ j : (J' : Set I), S j) = S i ⊔ ⨆ j : (J : Set I), S j :=
          iSup_finset_insert S i J
        have h_disj' : Disjoint W (⨆ j : (J' : Set I), S j) := by
          rw [hsup', disjoint_iff, eq_bot_iff]
          rintro x ⟨hxW, hxST⟩
          rcases Submodule.mem_sup.mp hxST with ⟨s, hs, t, ht, rfl⟩
          have hsU : s ∈ U := by
            have hsub : (s + t) - t ∈ U :=
              U.sub_mem (Submodule.mem_sup_left hxW) (Submodule.mem_sup_right ht)
            simpa using hsub
          have hs0 : s = 0 := by
            have hbot : s ∈ S i ⊓ U := ⟨hs, hsU⟩
            rw [disjoint_iff.mp hdisj_i, Submodule.mem_bot] at hbot
            exact hbot
          subst hs0
          rw [zero_add] at hxW ⊢
          have hbot : t ∈ W ⊓ ⨆ j : (J : Set I), S j := ⟨hxW, ht⟩
          rw [disjoint_iff.mp h_disj, Submodule.mem_bot] at hbot
          exact hbot
        have h_ind' : iSupIndep (fun j : (J' : Set I) => S j) := by
          rw [iSupIndep_def]
          intro k
          by_cases hk : k.val = i
          · rw [hk]
            refine hdisj_i.mono_right ?_
            refine iSup₂_le fun j hj => ?_
            have hj_ne : j.val ≠ i := fun h => hj (Subtype.ext (h.trans hk.symm))
            have hjJ : j.val ∈ J := (Finset.mem_insert.mp j.property).resolve_left hj_ne
            exact (le_iSup (fun m : (J : Set I) => S m) ⟨j.val, hjJ⟩).trans le_sup_right
          · have hkJ : k.val ∈ J := (Finset.mem_insert.mp k.property).resolve_left hk
            let kJ : (J : Set I) := ⟨k.val, hkJ⟩
            have hsup_le : (⨆ (j : (J' : Set I)) (_ : j ≠ k), S j) ≤
                S i ⊔ ⨆ (j : (J : Set I)) (_ : j ≠ kJ), S j := by
              refine iSup₂_le fun j hj => ?_
              rcases Finset.mem_insert.mp j.property with h | hjJ
              · rw [h]
                exact le_sup_left
              · have hj_ne : (⟨j.val, hjJ⟩ : (J : Set I)) ≠ kJ := fun h =>
                  hj (Subtype.ext (congrArg (fun x : (J : Set I) => x.val) h))
                exact (le_iSup₂ (f := fun (m : (J : Set I)) (_ : m ≠ kJ) => S m)
                  ⟨j.val, hjJ⟩ hj_ne).trans le_sup_right
            refine Disjoint.mono_right hsup_le ?_
            rw [disjoint_iff, eq_bot_iff]
            rintro x ⟨hxk, hxST⟩
            rcases Submodule.mem_sup.mp hxST with ⟨s, hs, t, ht, rfl⟩
            have hxU : s + t ∈ U :=
              Submodule.mem_sup_right (le_iSup (fun m : (J : Set I) => S m) kJ hxk)
            have htU : t ∈ U := by
              have hle : (⨆ (j : (J : Set I)) (_ : j ≠ kJ), S j) ≤ U :=
                (iSup₂_le fun m _ => le_iSup (fun r : (J : Set I) => S r) m).trans le_sup_right
              exact hle ht
            have hsU : s ∈ U := by
              have hsub : (s + t) - t ∈ U := U.sub_mem hxU htU
              simpa using hsub
            have hs0 : s = 0 := by
              have hbot : s ∈ S i ⊓ U := ⟨hs, hsU⟩
              rw [disjoint_iff.mp hdisj_i, Submodule.mem_bot] at hbot
              exact hbot
            subst hs0
            rw [zero_add] at hxk ⊢
            have hbot : t ∈ S kJ ⊓ ⨆ (j : (J : Set I)) (_ : j ≠ kJ), S j := ⟨hxk, ht⟩
            rw [disjoint_iff.mp (iSupIndep_def.mp h_ind kJ), Submodule.mem_bot] at hbot
            exact hbot
        let U' : Submodule A V := W ⊔ ⨆ j : (J' : Set I), S j
        have hU_lt : U.restrictScalars F < U'.restrictScalars F := by
          refine lt_of_le_of_ne ?_ ?_
          · intro x hx
            change x ∈ U'
            have hle : U ≤ U' := by
              refine sup_le_sup_left ?_ W
              rw [hsup']
              exact le_sup_right
            exact hle hx
          · intro heq
            apply hi
            intro x hx
            have hxU' : x ∈ U'.restrictScalars F := by
              change x ∈ U'
              dsimp only [U']
              rw [hsup']
              exact Submodule.mem_sup_right (Submodule.mem_sup_left hx)
            rw [← heq] at hxU'
            exact hxU'
        have hrank_lt : Module.finrank F (U.restrictScalars F) <
            Module.finrank F (U'.restrictScalars F) :=
          Submodule.finrank_lt_finrank_of_lt hU_lt
        have hrank_le : Module.finrank F (U'.restrictScalars F) ≤ Module.finrank F V :=
          Submodule.finrank_le _
        have hgap_lt : Module.finrank F V - Module.finrank F (U'.restrictScalars F) < n := by
          rw [← hgap]
          exact Nat.sub_lt_sub_left (lt_of_lt_of_le hrank_lt hrank_le) hrank_lt
        exact ih _ hgap_lt J' rfl h_ind' h_disj'
  refine hstep _ ∅ rfl ?_ ?_
  · rw [iSupIndep_def]
    intro j
    exact False.elim (Finset.notMem_empty j.val j.property)
  · simp

end MathlibExt.Algebra.SimpleSubmoduleComplementWanted
