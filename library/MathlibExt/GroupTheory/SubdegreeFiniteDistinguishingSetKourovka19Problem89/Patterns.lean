/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.PrimitiveLift
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Data.Set.PowersetCard

/-!
# Binary patterns for transitive actions

Suppose a class with witnesses satisfies `HasRegularPatterns C D` with
`D ≥ 2`. In transitive actions of finite members on finite sets of size at
least `D`, we construct `D` inequivalent binary patterns with stabilizer
orbits bounded by `D²`.
-/

namespace DistinguishingSet

open MulAction
open scoped Pointwise

variable {G X : Type} [Group G] [MulAction G X]
variable {C : (G : Type) → [Group G] → Prop} {D : ℕ}

-- In small degree, use distinct sets of labels of the required size.
private theorem small_labels (G X : Type) [Group G] [MulAction G X] [Finite X] [Nonempty X]
    (hn : Nat.card X < D) :
    ∃ p : Fin D → X → Fin D, ∀ i j (g : G), (∀ x, p i x = p j (g • x)) →
      i = j ∧ ∀ x : X, g • x = x := by
  classical
  have hcount : D ≤ D.choose (Nat.card X) := by
    induction D, hn using Nat.le_induction with
    | base => exact (Nat.choose_succ_self_right _).ge
    | succ m hm ih =>
      rw [Nat.choose_succ_left _ _ Nat.card_pos]
      have hpos := Nat.choose_pos (show Nat.card X - 1 ≤ m by omega)
      omega
  obtain ⟨A⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin D) (β := Set.powersetCard (Fin D) (Nat.card X)) (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
        Nat.card_fin]
      exact hcount)
  have he (i : Fin D) : Nonempty (X ≃ ↥(A i : Set (Fin D))) := by
    apply Finite.card_eq.mp
    rw [Nat.card_coe_set_eq, Set.powersetCard.ncard_eq]
  let e (i : Fin D) := (he i).some
  let p (i : Fin D) (x : X) := (e i x).val
  have hr (i : Fin D) : Set.range (p i) = (A i : Set (Fin D)) := by
    rw [show p i = Subtype.val ∘ e i from rfl, (e i).surjective.range_comp,
      Subtype.range_val]
  refine ⟨p, ?_⟩
  intro i j g hg
  have hij : i = j := by
    apply A.injective
    apply SetLike.coe_injective
    rw [← hr, ← hr, show p i = p j ∘ toPerm g from funext hg,
      (toPerm g).surjective.range_comp]
  subst j
  exact ⟨rfl, fun x => (e i).injective (Subtype.ext (hg x).symm)⟩

private theorem primitive_labels [Finite G] [Finite X] [Nonempty X]
    (hd : 2 ≤ D) (hr : HasRegularPatterns C D) (hc : C G) (ht : IsPreprimitive G X) :
    ∃ p : Fin D → X → Fin D, ∀ i j (g : G), (∀ x, p i x = p j (g • x)) →
      i = j ∧ ∀ x : X, g • x = x := by
  classical
  by_cases hn : Nat.card X < D
  · exact small_labels G X hn
  obtain ⟨p, hp⟩ := hr G X hc ht (le_of_not_gt hn)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Prop) (β := Fin D)
    (by simpa using hd)
  exact ⟨fun i x => e (p i x), fun i j g hg => hp i j g (fun x => e.injective (hg x))⟩

-- A single small set at each point works for all patterns in the family.
private def BoundedPatterns (G X : Type) [Group G] [MulAction G X] (D : ℕ) : Prop :=
  ∃ p : Fin D → X → Prop, ∀ x, ∃ s : Set X, s.ncard ≤ D ^ 2 ∧
    ∀ i j (g : G), (∀ y, p i y = p j (g • y)) → i = j ∧ g • x ∈ s

private theorem lift_patterns [Finite X] {B : Set X}
    (f : X →[G] orbit G B) (hf : ∀ x b, f x = b ↔ x ∈ b.val)
    (q : Fin D → orbit G B → Fin D)
    (hq : ∀ i j (g : G), (∀ b, q i b = q j (g • b)) →
      i = j ∧ ∀ b : orbit G B, g • b = b)
    (hp : BoundedPatterns (stabilizer G B) B D) : BoundedPatterns G X D := by
  obtain ⟨p, hp⟩ := hp
  choose t ht using fun b : orbit G B => mem_orbit_iff.mp b.property
  let u (b : orbit G B) (y : B) := t b • y.val
  have hu (b : orbit G B) (y : B) : f (u b y) = b := by
    apply (hf _ _).mpr
    rw [← ht b]
    exact Set.smul_mem_smul_set y.property
  let v (x : X) : B := ⟨(t (f x))⁻¹ • x, by
    rw [← Set.smul_mem_smul_set_iff (a := t (f x)), smul_inv_smul, ht]
    exact (hf _ _).mp rfl⟩
  have huv (x : X) : u (f x) (v x) = x := smul_inv_smul _ _
  have hvu (b : orbit G B) (y : B) : v (u b y) = y := by
    apply Subtype.ext
    change (t (f (u b y)))⁻¹ • u b y = y.val
    rw [hu]
    exact inv_smul_smul _ _
  let r (i : Fin D) (x : X) := p (q i (f x)) (v x)
  have hr (i : Fin D) (b : orbit G B) (y : B) : r i (u b y) = p (q i b) y := by
    simp only [r, hu, hvu]
  -- Compare two translated patterns inside the reference block.
  let k (g : G) (b : orbit G B) : stabilizer G B :=
    ⟨(t (g • b))⁻¹ * (g * t b), by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, ht, inv_smul_eq_iff, ht]
      rfl⟩
  have hk (g : G) (b : orbit G B) (y : B) :
      u (g • b) (k g b • y) = g • u b y := by
    change t (g • b) • ((t (g • b))⁻¹ * (g * t b)) • y.val = _
    rw [mul_smul, smul_inv_smul, mul_smul]
  refine ⟨r, fun x => ?_⟩
  obtain ⟨s, hs, hsep⟩ := hp (v x)
  refine ⟨u (f x) '' s, (Set.ncard_image_le s.toFinite).trans hs, ?_⟩
  intro i j g he
  have hlocal (b : orbit G B) (y : B) :
      p (q i b) y = p (q j (g • b)) (k g b • y) := by
    rw [← hr, ← hr, hk, he]
  have hlabels (b : orbit G B) : q i b = q j (g • b) :=
    (hsep _ _ _ (hlocal b)).1
  obtain ⟨hij, hfix⟩ := hq i j g hlabels
  refine ⟨hij, k g (f x) • v x, (hsep _ _ _ (hlocal (f x))).2, ?_⟩
  have heq := hk g (f x) (v x)
  rwa [hfix, huv] at heq

private theorem patterns_by_size (G X : Type) [Group G] [MulAction G X]
    (hn : D ≤ Nat.card X) (hm : Nat.card X ≤ D ^ 2) : BoundedPatterns G X D := by
  have hs (i : Fin D) : ∃ s : Set X, s.ncard = i.val := by
    obtain ⟨s, _, _, he⟩ := Set.exists_subset_ncard_eq
      (s := (Set.univ : Set X)) (k := i.val) (by rw [Set.ncard_univ]; omega)
    exact ⟨s, he⟩
  choose s hs using hs
  refine ⟨fun i x => x ∈ s i, fun x => ⟨Set.univ, by rwa [Set.ncard_univ], ?_⟩⟩
  intro i j g he
  have hset : g • s i = s j := by
    ext x
    obtain ⟨y, rfl⟩ := (toPerm g : Equiv.Perm X).surjective x
    rw [toPerm_apply, Set.smul_mem_smul_set_iff]
    exact Iff.of_eq (he y)
  exact ⟨Fin.ext (by rw [← hs, ← hs, ← hset, Set.ncard_smul_set]), Set.mem_univ _⟩

private theorem bounded_patterns [Finite G] [Finite X] [IsPretransitive G X]
    (hC : HasWitnesses C) (hd : 2 ≤ D) (hr : HasRegularPatterns C D)
    (hc : C G) (hn : D ≤ Nat.card X) : BoundedPatterns G X D := by
  induction he : Nat.card X using Nat.strong_induction_on generalizing G X with
  | ind n ih =>
    by_cases hm : Nat.card X ≤ D ^ 2
    · exact patterns_by_size G X hn hm
    have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨B, hne, hp, hB, ht, hprim, f, hf, hf'⟩ := primitive_blocks G X
    by_cases hb : D ≤ Nat.card B
    · have hlt : Nat.card B < n := by
        rw [← he, Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hp)
      have hi := ih _ hlt (hC.subgroup hc (stabilizer G B)) hb rfl
      have : Nonempty (orbit G B) := ⟨⟨B, mem_orbit_self B⟩⟩
      obtain ⟨q, hq⟩ := primitive_labels hd hr hc hprim
      exact lift_patterns f hf' q hq hi
    · have ho : D ≤ Nat.card (orbit G B) := by
        by_contra! hlt
        apply hm
        rw [← hB.ncard_block_mul_ncard_orbit_eq hne, ← Nat.card_coe_set_eq,
          ← Nat.card_coe_set_eq, sq]
        exact Nat.mul_le_mul (le_of_not_ge hb) hlt.le
      obtain ⟨p, hsep⟩ := hr G (orbit G B) hc hprim ho
      refine ⟨fun i x => p i (f x), fun x => ⟨(f x).val, ?_, ?_⟩⟩
      · obtain ⟨g, hg⟩ := mem_orbit_iff.mp (f x).property
        rw [← hg, Set.ncard_smul_set, ← Nat.card_coe_set_eq, sq]
        exact (le_of_not_ge hb).trans (Nat.le_mul_of_pos_right D (by omega))
      · intro i j g h
        have heq (b : orbit G B) : p i b = p j (g • b) := by
          obtain ⟨y, rfl⟩ := hf b
          rw [← f.map_smul]
          exact h y
        obtain ⟨hij, hfix⟩ := hsep i j g heq
        exact ⟨hij, (hf' _ _).mp ((f.map_smul _ _).trans (hfix _))⟩

/-- Suppose a class with witnesses satisfies `HasRegularPatterns C D` with
`D ≥ 2`. In each pretransitive action of a finite member on a finite set,
some subset has all its stabilizer orbits of size at most `D²`. -/
public theorem transitive_small_orbits [Finite G] [Finite X] [IsPretransitive G X]
    (hC : HasWitnesses C) (hd : 2 ≤ D) (hr : HasRegularPatterns C D) (hc : C G) :
    ∃ B : Set X, ∀ x : X, Nat.card (orbit (stabilizer G B) x) ≤ D ^ 2 := by
  by_cases hn : D ≤ Nat.card X
  · obtain ⟨p, hp⟩ := bounded_patterns hC hd hr hc hn
    let i : Fin D := ⟨0, by omega⟩
    refine ⟨{x | p i x}, fun x => ?_⟩
    obtain ⟨s, hs, he⟩ := hp x
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard ?_).trans hs
    rintro _ ⟨g, rfl⟩
    exact (he i i g.val (fun y => propext (mem_stabilizer_set.mp g.property y).symm)).2
  · refine ⟨∅, fun x => ?_⟩
    rw [Nat.card_coe_set_eq]
    apply (Set.ncard_le_ncard (Set.subset_univ _)).trans
    rw [Set.ncard_univ, sq]
    exact (le_of_not_ge hn).trans (Nat.le_mul_of_pos_right D (by omega))

end DistinguishingSet
