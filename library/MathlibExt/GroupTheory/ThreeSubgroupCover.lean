/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Scorza's three-subgroup criterion

A finite group is the union of three proper subgroups if and only if it admits a surjective
homomorphism onto the Klein four-group.
-/

namespace MathlibExt.GroupTheory.ThreeSubgroupCover

variable {G : Type*} [Group G] {A B C : Subgroup G}

private lemma exists_exclusive (hB : B ≠ ⊤) (hC : C ≠ ⊤)
    (cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) : ∃ a ∈ A, a ∉ B ∧ a ∉ C := by
  by_contra! h
  have hsub : ((⊤ : Subgroup G) : Set G) ⊆ (B : Set G) ∪ C := by
    intro x _
    rcases cover x with hx | hx
    · exact or_iff_not_imp_left.mpr (h x hx)
    · exact hx
  simpa [hB, hC] using SubgroupClass.subset_union.mp hsub

private lemma index_two_of_cover {a b : G} (ha : a ∈ A) (haB : a ∉ B)
    (hb : b ∈ B) (hbA : b ∉ A) (hbC : b ∉ C) (cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) :
    A.index = 2 := by
  -- If both x and b * x miss A, they cannot both lie in C.
  have memB (x : G) (hx : x ∉ A) (hbx : b * x ∉ A) : x ∈ B := by
    by_contra hxB
    have hxC := ((cover x).resolve_left hx).resolve_left hxB
    rcases (cover (b * x)).resolve_left hbx with h | h
    · exact hxB ((B.mul_mem_cancel_left hb).mp h)
    · exact hbC ((C.mul_mem_cancel_right hxC).mp h)
  refine Subgroup.index_eq_two_iff_exists_notMem_and'.mpr ⟨b, hbA, fun x => ?_⟩
  by_contra! h
  -- The same would hold after right multiplication by a, forcing a into B.
  have hxa := memB (x * a) (by simpa only [A.mul_mem_cancel_right ha] using h.2)
    (by simpa only [← mul_assoc, A.mul_mem_cancel_right ha] using h.1)
  exact haB ((B.mul_mem_cancel_left (memB x h.2 h.1)).mp hxa)

private lemma exists_ker_of_index_two (h : A.index = 2) :
    ∃ f : G →* Multiplicative (ZMod 2), f.ker = A := by
  have := Subgroup.normal_of_index_eq_two h
  let e : G ⧸ A ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq (A.index_eq_card.symm.trans h) (by simp [Nat.card_eq_fintype_card])
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' A), ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']

/-- **Scorza's three-subgroup criterion.** Let $G$ be a finite group and let $C_2$ denote the
cyclic group of order two. There are proper subgroups $A$, $B$ and $C$ of $G$ with
$G = A \cup B \cup C$ if and only if there is a surjective homomorphism
$G \to C_2 \times C_2$.

Source: Gaetano Scorza, *I gruppi che possono pensarsi come somma di tre loro sottogruppi*,
Bollettino dell'Unione Matematica Italiana 5 (1926), 216–218. -/
public theorem three_subgroup_cover_iff (G : Type*) [Group G] [Finite G] :
    (∃ A B C : Subgroup G, A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) ↔
      ∃ f : G →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2), Function.Surjective f := by
  constructor
  · rintro ⟨A, B, C, hA, hB, hC, cover⟩
    have cover' : ∀ x, x ∈ B ∨ x ∈ A ∨ x ∈ C := fun x => or_left_comm.mp (cover x)
    obtain ⟨a, ha, haB, haC⟩ := exists_exclusive hB hC cover
    obtain ⟨b, hb, hbA, hbC⟩ := exists_exclusive hA hC cover'
    have iA := index_two_of_cover ha haB hb hbA hbC cover
    have iB := index_two_of_cover hb hbA ha haB haC cover'
    obtain ⟨f, hf⟩ := exists_ker_of_index_two iA
    obtain ⟨g, hg⟩ := exists_ker_of_index_two iB
    -- The common kernel is proper in B, so its index in G is at least four.
    have hrel : 2 ≤ A.relIndex B :=
      Subgroup.one_lt_index_of_ne_top (H := A.subgroupOf B)
        (fun h => hbA (Subgroup.subgroupOf_eq_top.mp h hb))
    refine ⟨f.prod g, MonoidHom.surjective_of_card_ker_le_div _ ?_⟩
    rw [MonoidHom.ker_prod, hf, hg, Nat.le_div_iff_mul_le Nat.card_pos, ← (A ⊓ B).card_mul_index]
    apply Nat.mul_le_mul_left
    rw [Subgroup.index_inf, iB, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_multiplicative, ZMod.card]
    exact Nat.mul_le_mul_right 2 hrel
  · rintro ⟨f, hf⟩
    -- Pull back the two coordinate axes and the diagonal.
    let D := Multiplicative (ZMod 2)
    let p := MonoidHom.fst D D
    let q := MonoidHom.snd D D
    have proper (H : Subgroup (D × D)) (x : D × D) (hx : x ∉ H) : H.comap f ≠ ⊤ := by
      intro h
      have htop := Subgroup.comap_injective hf (h.trans (Subgroup.comap_top f).symm)
      exact hx (H.eq_top_iff'.mp htop x)
    have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    refine ⟨_, _, _, proper p.ker (Multiplicative.ofAdd 1, 1) hne,
      proper q.ker (1, Multiplicative.ofAdd 1) hne,
      proper (p.eqLocus q) (Multiplicative.ofAdd 1, 1) hne, ?_⟩
    have h : ∀ u v : Multiplicative (ZMod 2), u = 1 ∨ v = 1 ∨ u = v := by decide
    exact fun x => h (f x).1 (f x).2

end MathlibExt.GroupTheory.ThreeSubgroupCover
