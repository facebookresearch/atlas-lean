/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Abelian normal subgroups in the unique-involution argument

In an abelian group with at most one involution, squaring has kernel of size at most two.
Iteration bounds the size of an abelian $2$-group by its exponent. In a finite nilpotent
group a maximal abelian normal subgroup is self-centralizing, by applying the center
intersection property in its quotient.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuotientGroup

private theorem square_kernel_card (A : Type*) [CommGroup A]
    (hu : ∀ x y : A, orderOf x = 2 → orderOf y = 2 → x = y) :
    Nat.card (powMonoidHom (α := A) 2).ker ≤ 2 := by
  classical
  let K := (powMonoidHom (α := A) 2).ker
  let f (x : K) : Bool := decide (x.val = 1)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hiff : x.val = 1 ↔ y.val = 1 := by
      change decide (x.val = 1) = decide (y.val = 1) at h
      simpa only [decide_eq_decide] using h
    by_cases hx : x.val = 1
    · exact hx.trans (hiff.mp hx).symm
    · exact hu _ _ (orderOf_eq_prime x.property hx) (orderOf_eq_prime y.property (hx ∘ hiff.mpr))
  exact (Nat.card_le_card_of_injective f hf).trans (by simp)

private theorem card_le_exponent_bound (n : ℕ) (A : Type*) [CommGroup A] [Finite A]
    (hu : ∀ x y : A, orderOf x = 2 → orderOf y = 2 → x = y)
    (he : ∀ x : A, x ^ (2 ^ n) = 1) : Nat.card A ≤ 2 ^ n := by
  induction n generalizing A with
  | zero =>
    have hs : Subsingleton A := subsingleton_of_forall_eq 1 fun x ↦ by simpa using he x
    simp
  | succ n ih =>
    let f := powMonoidHom (α := A) 2
    have hr : Nat.card f.range ≤ 2 ^ n := by
      apply ih
      · intro x y hx hy
        exact Subtype.ext (hu x.val y.val ((orderOf_coe x).trans hx) ((orderOf_coe y).trans hy))
      · rintro ⟨_, a, rfl⟩
        apply Subtype.ext
        change (a ^ 2) ^ (2 ^ n) = 1
        rw [← pow_mul, ← pow_succ', he]
    rw [← card_ker_mul_card_range f, pow_succ']
    exact Nat.mul_le_mul (square_kernel_card A hu) hr

/-- **Abelian two-groups with at most one involution.** If $A$ is a finite abelian $2$-group
and any two elements of order two in $A$ coincide, then $A$ is cyclic.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, proof of Lemma 15.4 after (15.5))][dade1971blocknotes]. -/
public theorem cyclic_of_unique_involution_of_commutative (A : Type*) [Group A]
    [IsMulCommutative A] [Finite A] (hA : IsPGroup 2 A)
    (hu : ∀ x y : A, orderOf x = 2 → orderOf y = 2 → x = y) : IsCyclic A := by
  let instC : CommGroup A := { ‹Group A› with mul_comm := IsMulCommutative.is_comm.comm }
  obtain ⟨m, hm⟩ := hA.exists_exponent_eq_pow
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (G := A) Monoid.ExponentExists.of_finite
  apply isCyclic_of_card_le_orderOf g
  rw [hg, hm]
  exact card_le_exponent_bound m A hu (hm ▸ Monoid.pow_exponent_eq_one)

/-- **Self-centralizing abelian normal subgroup.** Every finite nilpotent group $G$ has an
abelian normal subgroup $A$ satisfying $C_G(A)=A$. One may choose a maximal member of the
finite set of abelian normal subgroups.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, proof of Lemma 15.4, (15.5))][dade1971blocknotes]. -/
public theorem exists_normal_eq_centralizer (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ centralizer (A : Set G) = A := by
  classical
  have hfin : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  let S : Set (Subgroup G) := {A | A.Normal ∧ IsMulCommutative A}
  obtain ⟨A, ha⟩ := (Set.toFinite S).exists_maximal ⟨⊥, inferInstance, inferInstance⟩
  obtain ⟨hn, hc⟩ := ha.prop
  let C := centralizer (A : Set G)
  let q := mk' A
  have hAC : A ≤ C := le_centralizer_iff_isMulCommutative.mpr hc
  refine ⟨A, hn, hc, le_antisymm ?_ hAC⟩
  by_contra hca
  have hN : C.map q ≠ ⊥ := by simpa [Subgroup.map_eq_bot_iff, q] using hca
  have hmeet := Group.IsNilpotent.inf_center_ne_bot_of_normal hN
  obtain ⟨x, hx, hx1⟩ := Set.not_subset.mp (show ¬(C.map q ⊓ center (G ⧸ A)) ≤ ⊥ from
    fun h ↦ hmeet (le_bot_iff.mp h))
  change x ≠ 1 at hx1
  have hcy : zpowers x ≤ center (G ⧸ A) := zpowers_le.mpr hx.2
  have hnZ : (zpowers x).Normal := normal_of_le_center hcy
  let B := (zpowers x).comap q
  have hAB : A ≤ B := by
    intro a haA
    change q a ∈ zpowers x
    rw [show q a = 1 from (eq_one_iff _).mpr haA]
    exact (zpowers x).one_mem
  have hBC : B ≤ C := by
    have hle := comap_mono (f := q) (zpowers_le.mpr hx.1 : zpowers x ≤ C.map q)
    simpa [q, comap_map_eq, sup_eq_left.mpr hAC] using hle
  let f : B →* zpowers x := (q.comp B.subtype).codRestrict _ fun b ↦ b.property
  have hf : f.ker ≤ center B := by
    intro b hb
    have hq : q b.val = 1 := congrArg Subtype.val (show f b = 1 from hb)
    exact mem_center_iff.mpr fun d ↦ Subtype.ext ((hBC d.property _ ((eq_one_iff _).mp hq)).symm)
  have hle : B ≤ A := ha.le_of_ge ⟨inferInstanceAs ((zpowers x).comap q).Normal,
    f.isMulCommutative_of_isCyclic_of_ker_le_center hf⟩ hAB
  obtain ⟨y, _, hy⟩ := hx.1
  have hyB : y ∈ B := by
    change q y ∈ zpowers x
    rw [hy]
    exact mem_zpowers _
  exact hx1 (hy.symm.trans ((eq_one_iff _).mpr (hle hyB)))

end MathlibExt.GroupTheory.GlaubermanZStar
