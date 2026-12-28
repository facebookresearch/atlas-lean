/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.ThickPerm
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.NormalizedCopies

/-!
# The mixed commutator bound for each individual full preimage
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Select Remak Orbit
open Subgroup hiding commutator
open scoped Pointwise
variable {G : Type*} [Group G] {n : ℕ}

private theorem normalizes_all {ι : Type*} (D : ι → Subgroup G) (Q B : Subgroup G)
    (hperm : ∀ g : G, ∀ i, ∃ j, (D i).map (MulAut.conj g).toMonoidHom = D j)
    (hn : ∀ i, Q ≤ normalizer (D i)) (hB : ⁅B, Q⁆ = B) (i : ι) : B ≤ normalizer (D i) := by
  let K := (normalizer (D i : Set G)).normalCore
  have hQ : Q ≤ K := by
    rw [show K = _ from normalCore_eq_iInf_conjAct _]; apply le_iInf; intro g
    let e := MulAut.conj (ConjAct.ofConjAct g)
    change Q ≤ (normalizer (D i)).map e.toMonoidHom
    rw [map_normalizer_eq_of_bijective _ e.bijective]
    obtain ⟨j, hj⟩ := hperm (ConjAct.ofConjAct g) i
    exact hj.symm ▸ hn j
  exact hB.symm.trans_le (((commutator_mono le_rfl hQ).trans (commutator_le_right B K)).trans
    (normalCore_le _))

/-- If a Sylow slice acts trivially modulo the center on a full preimage of the other side,
the entire other derived subgroup acts trivially modulo the same center there. -/
theorem inactive_bound [Finite G] (A B : Subgroup G) [A.Normal] [B.Normal] (ha :
    Member A) (hb : Member B)
    (ht : A ⊔ B = ⊤) (Q : Sylow 5 G) (F : V (Fin n) ≃* bar A)
    (hn : ∀ i, Q.toSubgroup ≤ normalizer ((full F i).map A.subtype : Subgroup G)) (i : Fin n) :
    let D := (full F i).map A.subtype
    ⁅D, Q.toSubgroup ⊓ B⁆ ≤ innerCenter (der A) → ⁅D, der B⁆ ≤ innerCenter (der A) := by
  let Q₀ := Q.toSubgroup ⊓ B; let Z := innerCenter (der A)
  let Z₂ := secondInside (der A); let D (i : Fin n) := (full F i).map A.subtype
  have zn : Z.Normal := by unfold Z innerCenter; infer_instance
  have sn : Z₂.Normal := by unfold Z₂ secondInside; infer_instance
  have hQ : ∀ j, Q₀ ≤ normalizer (D j ⊔ Z₂ : Subgroup G) := fun j => inf_le_left.trans
    ((le_inf (hn j) ((show normalizer (Z₂ :
      Set G) = ⊤ from normalizer_eq_top_iff.mpr sn).ge.trans' le_top)).trans
      (inf_normalizer_le_normalizer_sup (D j) Z₂))
  have hB := (slice_moved B hb Q).1
  have hN := normalizes_all (fun j => D j ⊔ Z₂) Q₀ (der B) (thick_family A F) hQ hB i
  have narrow {Y : Subgroup G} (s : StableFull Z Q.toSubgroup Y) : StableFull Z Q₀ Y := by
    induction s with
    | start => exact .start
    | add _ hz e hu norm hc ih => exact .add ih hz e hu (inf_le_left.trans norm) hc
  change ⁅D i, Q₀⁆ ≤ Z → ⁅D i, der B⁆ ≤ Z
  exact fun hz => mixed_bound_of_normalization rfl (narrow
    (product_blocks A B ha hb ht Q)) hz hB.symm hN

end HeinekenWitness.Copies
