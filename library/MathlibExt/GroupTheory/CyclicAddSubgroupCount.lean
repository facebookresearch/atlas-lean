/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card

/-!
# Counting cyclic subgroups and elements of prime-power order

* `AddSubgroup.natCard_isAddCyclic_mul_totient`: in an additive group with finitely many elements
  of order `n ≠ 0`, the number of cyclic subgroups of order `n`, times Euler's totient `φ(n)`, is
  the number of elements of order `n`: each such subgroup has `φ(n)` generators
  (`IsAddCyclic.card_addOrderOf_eq_totient`), and each element of order `n` generates exactly one.
* `natCard_addOrderOf_eq_prime_pow_succ`: in an additive commutative group and for a prime `p`, the
  elements of order `p^(m+1)` are the `p^(m+1)`-torsion elements that are not `p^m`-torsion, so
  there are `#G[p^(m+1)] - #G[p^m]` of them when `G[p^(m+1)]` is finite.
-/

@[expose] public section

section GroupTheory

variable {G : Type*} [AddGroup G]

/-- For `n ≠ 0`, the elements of order `n` are in bijection with the pairs of a cyclic subgroup of
order `n` and an element of it of order `n`: an element of order `n` generates a cyclic subgroup of
order `n`, and an element of order `n` of such a subgroup generates it. -/
private noncomputable def generatorsSigmaEquiv {n : ℕ} (hn : n ≠ 0) :
    {g : G // addOrderOf g = n} ≃
      Σ H : {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n},
        {x : G // x ∈ H.1 ∧ addOrderOf x = n} where
  toFun g := ⟨⟨AddSubgroup.zmultiples g.1, inferInstance, by rw [Nat.card_zmultiples, g.2]⟩,
    ⟨g.1, AddSubgroup.mem_zmultiples g.1, g.2⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨H, hcyc, hcard⟩, ⟨x, hxH, hx⟩⟩
    refine Sigma.subtype_ext (Subtype.ext ?_) rfl
    change AddSubgroup.zmultiples x = H
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hn)
    refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hxH) ?_
    rw [Nat.card_zmultiples, hx, hcard]

/-- A cyclic subgroup of order `n ≠ 0` has `φ(n)` elements of order `n`. -/
private theorem natCard_mem_addOrderOf_eq_totient {n : ℕ} (hn : n ≠ 0) (H : AddSubgroup G)
    [IsAddCyclic H] (hcard : Nat.card H = n) :
    Nat.card {x : G // x ∈ H ∧ addOrderOf x = n} = n.totient := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hn)
  have : Fintype H := Fintype.ofFinite H
  classical
  have e : {x : G // x ∈ H ∧ addOrderOf x = n} ≃ {y : H // addOrderOf y = n} :=
    { toFun x := ⟨⟨x.1, x.2.1⟩, by rw [AddSubgroup.addOrderOf_mk]; exact x.2.2⟩
      invFun y := ⟨y.1, y.1.2, by rw [AddSubgroup.addOrderOf_coe]; exact y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine IsAddCyclic.card_addOrderOf_eq_totient ?_
  rw [← Nat.card_eq_fintype_card, hcard]

/-- **Counting cyclic subgroups by their generators.** Let `G` be an additive group and `n ≠ 0`
a natural number such that `G` has finitely many elements of order `n`. Then the number of cyclic
subgroups of `G` of order `n`, times Euler's totient `φ(n)`, is the number of elements of `G` of
order `n`. -/
theorem AddSubgroup.natCard_isAddCyclic_mul_totient {n : ℕ} (hn : n ≠ 0)
    [Finite {g : G // addOrderOf g = n}] :
    Nat.card {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n} * n.totient =
      Nat.card {g : G // addOrderOf g = n} := by
  classical
  let e := generatorsSigmaEquiv (G := G) hn
  have : Finite (Σ H : {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n},
      {x : G // x ∈ H.1 ∧ addOrderOf x = n}) := Finite.of_equiv _ e
  have : Finite {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n} := by
    refine Finite.of_surjective (Sigma.fst : (Σ H : {H : AddSubgroup G //
      IsAddCyclic H ∧ Nat.card H = n}, {x : G // x ∈ H.1 ∧ addOrderOf x = n}) → _) ?_
    rintro ⟨H, hcyc, hcard⟩
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
    have hord : addOrderOf (g : G) = n := by
      rw [AddSubgroup.addOrderOf_coe, addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard]
    exact ⟨⟨⟨H, hcyc, hcard⟩, ⟨g, g.2, hord⟩⟩, rfl⟩
  have : Fintype {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n} := Fintype.ofFinite _
  have : ∀ H : {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n},
      Finite {x : G // x ∈ H.1 ∧ addOrderOf x = n} := fun H => by
    have : Finite H.1 := Nat.finite_of_card_ne_zero (by rw [H.2.2]; exact hn)
    exact Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : H.1))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  rw [Nat.card_congr e, Nat.card_sigma]
  have hfib : ∀ H : {H : AddSubgroup G // IsAddCyclic H ∧ Nat.card H = n},
      Nat.card {x : G // x ∈ H.1 ∧ addOrderOf x = n} = n.totient := fun H => by
    have := H.2.1
    exact natCard_mem_addOrderOf_eq_totient hn H.1 H.2.2
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end GroupTheory

section PrimePower

variable {G : Type*} [AddCommGroup G]

/-- **Elements of order `p^(m+1)`.** Let `G` be an additive commutative group, `p` a prime and
`m` a natural number such that the `p^(m+1)`-torsion of `G` is finite. The number of elements of
`G` of order `p^(m+1)` is `#G[p^(m+1)] - #G[p^m]`. -/
theorem natCard_addOrderOf_eq_prime_pow_succ {p : ℕ} (hp : p.Prime) (m : ℕ)
    [Finite (Submodule.torsionBy ℤ G ((p ^ (m + 1) : ℕ) : ℤ))] :
    Nat.card {g : G // addOrderOf g = p ^ (m + 1)} =
      Nat.card (Submodule.torsionBy ℤ G ((p ^ (m + 1) : ℕ) : ℤ)) -
        Nat.card (Submodule.torsionBy ℤ G ((p ^ m : ℕ) : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set S : Set G := (Submodule.torsionBy ℤ G ((p ^ (m + 1) : ℕ) : ℤ) : Set G)
  set T : Set G := (Submodule.torsionBy ℤ G ((p ^ m : ℕ) : ℤ) : Set G)
  have hS : ∀ g, g ∈ S ↔ p ^ (m + 1) • g = 0 := fun g => by
    change g ∈ Submodule.torsionBy ℤ G _ ↔ _
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  have hT : ∀ g, g ∈ T ↔ p ^ m • g = 0 := fun g => by
    change g ∈ Submodule.torsionBy ℤ G _ ↔ _
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  have hTS : T ⊆ S := fun g hg => by
    rw [hS, pow_succ, mul_nsmul, (hT g).mp hg, nsmul_zero]
  have hSfin : S.Finite := Set.toFinite S
  have hdiff : {g : G | addOrderOf g = p ^ (m + 1)} = S \ T := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hS, hT]
    constructor
    · intro h
      refine ⟨h ▸ addOrderOf_nsmul_eq_zero g, fun h' => ?_⟩
      have := addOrderOf_dvd_of_nsmul_eq_zero h'
      rw [h] at this
      exact absurd (Nat.le_of_dvd (pow_pos hp.pos m) this)
        (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self m)))
    · rintro ⟨h1, h2⟩
      exact addOrderOf_eq_prime_pow h2 h1
  have h1 : Nat.card {g : G // addOrderOf g = p ^ (m + 1)} =
      ({g : G | addOrderOf g = p ^ (m + 1)} : Set G).ncard := by
    rw [← Nat.card_coe_set_eq]; rfl
  rw [h1, hdiff, Set.ncard_sdiff hTS (hSfin.subset hTS), ← Nat.card_coe_set_eq S,
    ← Nat.card_coe_set_eq T]
  rfl

end PrimePower

