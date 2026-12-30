/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.PrimeCenter
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Eigen11

/-!
# A normal subgroup of order eleven detected by scalar conjugation
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup hiding commutator
open scoped IsMulCommutative commutatorElement
private instance instElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
private theorem invariant_normal (A : Subgroup G) [A.Normal] (B : Subgroup A)
    (hs : ∀ (g : G) (x : A), x ∈ B → MulAut.conjNormal g x ∈ B) : (B.map A.subtype).Normal := by
  constructor
  rintro _ ⟨b, hb, rfl⟩ g
  exact ⟨MulAut.conjNormal g b, hs g b hb, rfl⟩

/-- A nontrivial normal eleven-subgroup `S` in a finite group yields a normal subgroup of order
eleven if, modulo `S` and a subgroup centralizing it, all commutators and fifth powers vanish. -/
theorem normal_eleven (S C : Subgroup G) [S.Normal] [Nontrivial S] (hp : IsPGroup 11 S)
    (hC : C ≤ centralizer (S : Set G)) (hc : R G ≤ S ⊔ C) (h₅ : ∀ x : G, x ^ 5 ∈ S ⊔ C) :
    ∃ A : Subgroup G, A.Normal ∧ Nat.card A = 11 := by
  classical
  let Z := primeCenter 11 S
  obtain ⟨A, hA⟩ := exists_minimal_of_wellFoundedLT
    (fun A : Subgroup G => A ≤ Z ∧ A.Normal ∧ A ≠ ⊥)
    ⟨Z, le_rfl, inferInstance, primeCenter_ne_bot S hp⟩
  have hAZ := hA.prop.1
  have instAN := hA.prop.2.1
  have instNT := (nontrivial_iff_ne_bot A).mpr hA.prop.2.2
  have commuteS (x : A) {s : G} (hs : s ∈ S) : s * (x : G) = x * s :=
    mem_centralizer_iff.mp (hAZ x.property).1.2 _ hs
  have instAbA : IsMulCommutative A := ⟨⟨fun x y => Subtype.ext (commuteS y (hAZ x.property).1.1)⟩⟩
  let a : G →* MulAut A := MulAut.conjNormal
  have hkill : S ⊔ C ≤ a.ker := by
    apply sup_le
    · intro s hs
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      change s * (x : G) * s⁻¹ = x
      rw [commuteS x hs, mul_inv_cancel_right]
    · intro c hc'
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      change c * (x : G) * c⁻¹ = x
      rw [← mem_centralizer_iff.mp (hC hc') _ (hAZ x.property).1.1, mul_inv_cancel_right]
  have hab (x y : G) : Commute (a x) (a y) := by
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact hkill (hc (commutator_mem_commutator (mem_top x) (mem_top y)))
  have hpow (x : G) : a x ^ 5 = 1 := (map_pow a x 5).symm.trans (hkill (h₅ x))
  have h11 (v : A) : v ^ 11 = 1 := Subtype.ext (hAZ v.property).2
  have minimal (B : Subgroup A) (hBN : (B.map A.subtype).Normal) (hB : B ≠ ⊥) : B = ⊤ := by
    apply map_injective A.subtype_injective
    rw [Subgroup.map_top, range_subtype]
    exact (map_subtype_le B).antisymm (hA.le_of_le ⟨(map_subtype_le B).trans hAZ, hBN,
      (map_eq_bot_iff_of_injective B A.subtype_injective).not.mpr hB⟩ (map_subtype_le B))
  have scalar (x : G) : ∃ k : ℕ, ∀ y : A, a x y = y ^ k := by
    obtain ⟨k, v, hv, he⟩ := multiplicative_eigenvector h11 (a x) (hpow x)
    let B := (a x).toMonoidHom.eqLocus (powMonoidHom k)
    have hBN : (B.map A.subtype).Normal := invariant_normal A B (fun g y hy => by
      change a x (a g y) = (a g y) ^ k
      have hxy : a x y = y ^ k := hy
      exact (DFunLike.congr_fun (hab x g).eq y).trans (by change a g (a x y) = _; rw [hxy,
        map_pow]))
    have hBt := minimal B hBN (fun hb => hv (show v ∈ (⊥ :
      Subgroup A) from hb ▸ (show v ∈ B from he)))
    exact ⟨k, fun y => (show y ∈ B from hBt.symm ▸ mem_top y)⟩
  obtain ⟨v, hv⟩ := exists_ne (1 : A)
  have ho : orderOf v = 11 := orderOf_eq_prime (h11 v) hv
  let B := zpowers v
  have hBN : (B.map A.subtype).Normal := invariant_normal A B (fun g x hx => by
    obtain ⟨k, hk⟩ := scalar g
    change a g x ∈ B
    rw [hk]; exact B.pow_mem hx k)
  exact ⟨B.map A.subtype, hBN, by rw [card_map_of_injective A.subtype_injective,
    Nat.card_zpowers, ho]⟩

end HeinekenWitness.Key
