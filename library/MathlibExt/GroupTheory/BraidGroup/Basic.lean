/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidEndomorphism.BinaryLinking
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.SemidirectProduct
import MathlibExt.GroupTheory.BraidEndomorphism.Permutation
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.Group

/-!
# Generators, homomorphisms and the Artin action of the braid groups

The braid group on `m + 1` strands is used as the Artin group of type `A_m`, so that it is the same
type as `BraidGroupShared.BraidGroup (m + 1)`. Strands and positions are numbered from `0`. Braids
act on the left: `nu m g j` is the position to which `g` moves the strand that starts at `j`.

## Main definitions

* `Br m`: the braid group on `m + 1` strands.
* `s m k`: its `k`-th standard generator, for `k < m`, and `1` for `k ≥ m`.
* `lift`: the homomorphism out of `Br m` given by a sequence that satisfies the braid relations.
* `expo m`: the exponent sum, with values in `Multiplicative ℤ`.
* `nu m`: the permutation of the positions, as a permutation of `ℕ`.
* `rho m`: Artin's action on the free group on `X₀, X₁, …`, with
  `s m k : X_k ↦ X_{k+1}, X_{k+1} ↦ X_{k+1}⁻¹ X_k X_{k+1}`.

## Main statements

* `nu_eq_strand`: `nu m` is `CoxeterMatrix.ArtinGroup.Braid.strand m`, extended by the identity.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open CoxeterMatrix.ArtinGroup.Braid (generators strand strand_of)

/- The braid group on `m + 1` strands. -/
abbrev Br (m : ℕ) : Type := (CoxeterMatrix.A m).ArtinGroup

/- The `k`-th standard generator, indexed by a natural number; it is `1` for `k ≥ m`. -/
def s (m k : ℕ) : Br m :=
  if h : k < m then CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) ⟨k, h⟩ else 1

theorem s_of_lt {m k : ℕ} (h : k < m) :
    s m k = CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A m) ⟨k, h⟩ := dite_eq_left h

theorem s_of_le {m k : ℕ} (h : m ≤ k) : s m k = 1 := dite_eq_right (by omega)

/-- The entries of `CoxeterMatrix.A m`, by definition. -/
private theorem A_apply (m : ℕ) (i j : Fin m) : (CoxeterMatrix.A m) i j =
    if i = j then 1 else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) := rfl

/-- The braid relation between adjacent generators, by
`CoxeterMatrix.ArtinGroup.Braid.generators`. -/
theorem s_braid {m k : ℕ} (h : k + 1 < m) :
    s m k * s m (k + 1) * s m k = s m (k + 1) * s m k * s m (k + 1) := by
  rw [s_of_lt h, s_of_lt (show k < m by omega)]
  exact (generators m).adj _ _ rfl

/-- Generators that are not adjacent commute, by `CoxeterMatrix.ArtinGroup.Braid.generators`. -/
theorem s_comm {m i j : ℕ} (h : i + 1 < j) : s m i * s m j = s m j * s m i := by
  by_cases hj : j < m
  · rw [s_of_lt hj, s_of_lt (show i < m by omega)]
    exact (generators m).far _ _ h
  · simp [s_of_le (show m ≤ j by omega)]

/- Homomorphisms out of the braid group, from a sequence satisfying the braid relations. -/
def lift {H : Type*} [Group H] (m : ℕ) (f : ℕ → H)
    (h3 : ∀ k, k + 1 < m → f k * f (k + 1) * f k = f (k + 1) * f k * f (k + 1))
    (h2 : ∀ i j, i + 1 < j → j < m → f i * f j = f j * f i) : Br m →* H :=
  PresentedGroup.toGroup (f := fun i : Fin m => f i) (by
    rintro r ⟨i, j, hij, hM, rfl⟩
    rw [CoxeterMatrix.artinRelation, map_mul, map_inv, mul_inv_eq_one,
      CoxeterMatrix.map_alternatingWord, CoxeterMatrix.map_alternatingWord]
    simp only [FreeGroup.lift_apply_of]
    have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rw [A_apply, ite_eq_right hij]
    split_ifs with h
    · rcases h with h | h
      · have := h3 j (by omega)
        rw [h] at this
        simpa [CoxeterMatrix.alternatingWord, mul_assoc] using this.symm
      · have := h3 i (by omega)
        rw [h] at this
        simpa [CoxeterMatrix.alternatingWord, mul_assoc] using this
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · simpa [CoxeterMatrix.alternatingWord] using h2 i j (by omega) j.2
      · simpa [CoxeterMatrix.alternatingWord] using (h2 j i (by omega) i.2).symm)

/-- The value of `lift` at a generator, by `PresentedGroup.toGroup.of`. -/
theorem lift_s {H : Type*} [Group H] {m : ℕ} {f : ℕ → H} {h3 h2} {k : ℕ} (h : k < m) :
    lift m f h3 h2 (s m k) = f k := by
  rw [s_of_lt h]
  exact PresentedGroup.toGroup.of _

/-- The generators generate the braid group, by `PresentedGroup.closure_range_of`. -/
theorem closure_s (m : ℕ) : Subgroup.closure {x | ∃ k < m, x = s m k} = ⊤ := by
  refine Eq.trans ?_ (PresentedGroup.closure_range_of (CoxeterMatrix.A m).artinRelationsSet)
  congr 1
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, (s_of_lt hk).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, (s_of_lt i.2).symm⟩

/- Induction over the generators and their inverses, acting on the left. -/
theorem induction_left {m : ℕ} {p : Br m → Prop} (one : p 1)
    (mul : ∀ k < m, ∀ g, p g → p (s m k * g)) (inv : ∀ k < m, ∀ g, p g → p ((s m k)⁻¹ * g))
    (g : Br m) : p g := by
  have hg : g ∈ Subgroup.closure {x | ∃ k < m, x = s m k} := by rw [closure_s]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih => obtain ⟨k, hk, rfl⟩ := hx; exact mul k hk y ih
  | inv_mul_cancel x hx y _ ih => obtain ⟨k, hk, rfl⟩ := hx; exact inv k hk y ih

theorem eq_one_of_zero (g : Br 0) : g = 1 := by
  induction g using induction_left with
  | one => rfl
  | mul k hk g _ => omega
  | inv k hk g _ => omega

/-- Homomorphisms that agree on the generators are equal, by `MonoidHom.eq_of_eqOn_dense`. -/
theorem hom_ext {H : Type*} [Group H] {m : ℕ} {f g : Br m →* H}
    (h : ∀ k < m, f (s m k) = g (s m k)) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense (closure_s m) ?_
  rintro x ⟨k, hk, rfl⟩
  exact h k hk

/-! ### The exponent sum -/

/- The exponent sum. -/
def expo (m : ℕ) : Br m →* Multiplicative ℤ :=
  lift m (fun _ => Multiplicative.ofAdd 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl)

theorem expo_s {m k : ℕ} (h : k < m) : expo m (s m k) = Multiplicative.ofAdd 1 := lift_s h

/-! ### The permutation of a braid -/

/-- The transpositions of `k`, `k + 1` and of `k + 1`, `k + 2` satisfy the braid relation. This is a
corollary of `Equiv.swap_mul_swap_mul_swap`. -/
theorem swap_braid (k : ℕ) : Equiv.swap k (k + 1) * Equiv.swap (k + 1) (k + 1 + 1) *
    Equiv.swap k (k + 1) = Equiv.swap (k + 1) (k + 1 + 1) * Equiv.swap k (k + 1) *
      Equiv.swap (k + 1) (k + 1 + 1) := by
  rw [Equiv.swap_mul_swap_mul_swap (by omega) (by omega), Equiv.swap_comm k,
    Equiv.swap_comm (k + 1) (k + 1 + 1), Equiv.swap_mul_swap_mul_swap (by omega) (by omega),
    Equiv.swap_comm]

/-- The transpositions of `i`, `i + 1` and of `j`, `j + 1` commute if `i + 1 < j`. This is a
corollary of `Equiv.Perm.disjoint_swap_swap` and `Equiv.Perm.Disjoint.commute`. -/
theorem swap_far {i j : ℕ} (h : i + 1 < j) : Equiv.swap i (i + 1) * Equiv.swap j (j + 1) =
    Equiv.swap j (j + 1) * Equiv.swap i (i + 1) :=
  (Equiv.Perm.disjoint_swap_swap (by simp; omega)).commute.eq

/- The permutation of the positions (numbered from `0`) induced by a braid. -/
def nu (m : ℕ) : Br m →* Equiv.Perm ℕ :=
  lift m (fun k => Equiv.swap k (k + 1)) (fun k _ => swap_braid k) (fun _ _ h _ => swap_far h)

theorem nu_s {m k : ℕ} (h : k < m) : nu m (s m k) = Equiv.swap k (k + 1) := lift_s h

/-- `nu m` is the homomorphism `CoxeterMatrix.ArtinGroup.Braid.strand m` to the permutations of the
`m + 1` positions, extended by the identity. -/
theorem nu_eq_strand (m : ℕ) :
    nu m = (Equiv.Perm.viaEmbeddingHom Fin.valEmbedding).comp (strand m) :=
  hom_ext fun k hk => by
    rw [nu_s hk, s_of_lt hk, MonoidHom.comp_apply, strand_of, Equiv.Perm.viaEmbeddingHom_apply]
    ext j
    by_cases hj : j < m + 1
    · exact (Fin.val_injective.swap_apply (⟨k, hk⟩ : Fin m).castSucc (⟨k, hk⟩ : Fin m).succ
        ⟨j, hj⟩).trans (Equiv.Perm.viaEmbedding_apply _ Fin.valEmbedding ⟨j, hj⟩).symm
    · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by simpa using hj),
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-! ### The Artin action on a free group -/

/- The Artin automorphism: `X_k ↦ X_{k+1}`, `X_{k+1} ↦ X_{k+1}⁻¹ X_k X_{k+1}`. -/
def artinFun (k i : ℕ) : FreeGroup ℕ :=
  if i = k then .of (k + 1) else if i = k + 1 then (.of (k + 1))⁻¹ * .of k * .of (k + 1) else .of i

/- The inverse Artin automorphism. -/
def artinInvFun (k i : ℕ) : FreeGroup ℕ :=
  if i = k then .of k * .of (k + 1) * (.of k)⁻¹ else if i = k + 1 then .of k else .of i

theorem artinFun_self (k : ℕ) : artinFun k k = .of (k + 1) := ite_eq_left rfl

theorem artinFun_succ (k : ℕ) : artinFun k (k + 1) = (.of (k + 1))⁻¹ * .of k * .of (k + 1) := by
  simp [artinFun]

theorem artinFun_ne {k i : ℕ} (h : i ≠ k) (h' : i ≠ k + 1) : artinFun k i = .of i := by
  simp [artinFun, h, h']

theorem artinInvFun_self (k : ℕ) :
    artinInvFun k k = .of k * .of (k + 1) * (.of k)⁻¹ := ite_eq_left rfl

theorem artinInvFun_succ (k : ℕ) : artinInvFun k (k + 1) = .of k := by simp [artinInvFun]

theorem artinInvFun_ne {k i : ℕ} (h : i ≠ k) (h' : i ≠ k + 1) : artinInvFun k i = .of i := by
  simp [artinInvFun, h, h']

/- The Artin automorphism attached to the `k`-th generator. -/
def artinAut (k : ℕ) : MulAut (FreeGroup ℕ) :=
  MonoidHom.toMulEquiv (FreeGroup.lift (artinFun k)) (FreeGroup.lift (artinInvFun k))
    (by
      ext i
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MonoidHom.id_apply]
      rcases eq_or_ne i k with rfl | h0
      · simp only [artinFun_self, FreeGroup.lift_apply_of, artinInvFun_succ]
      rcases eq_or_ne i (k + 1) with rfl | h1
      · simp only [artinFun_succ, map_mul, map_inv, FreeGroup.lift_apply_of, artinInvFun_succ,
          artinInvFun_self]
        group
      · simp only [artinFun_ne h0 h1, FreeGroup.lift_apply_of, artinInvFun_ne h0 h1])
    (by
      ext i
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MonoidHom.id_apply]
      rcases eq_or_ne i k with rfl | h0
      · simp only [artinInvFun_self, map_mul, map_inv, FreeGroup.lift_apply_of, artinFun_succ,
          artinFun_self]
        group
      rcases eq_or_ne i (k + 1) with rfl | h1
      · simp only [artinInvFun_succ, FreeGroup.lift_apply_of, artinFun_self]
      · simp only [artinInvFun_ne h0 h1, FreeGroup.lift_apply_of, artinFun_ne h0 h1])

theorem artinAut_of (k i : ℕ) : artinAut k (.of i) = artinFun k i := FreeGroup.lift_apply_of

theorem artinAut_self (k : ℕ) : artinAut k (.of k) = .of (k + 1) := by
  rw [artinAut_of, artinFun_self]

theorem artinAut_succ (k : ℕ) :
    artinAut k (.of (k + 1)) = (.of (k + 1))⁻¹ * .of k * .of (k + 1) := by
  rw [artinAut_of, artinFun_succ]

theorem artinAut_ne {k i : ℕ} (h : i ≠ k) (h' : i ≠ k + 1) : artinAut k (.of i) = .of i := by
  rw [artinAut_of, artinFun_ne h h']

/-- Automorphisms of the free group that agree on the generators are equal, by
`FreeGroup.ext_hom`. -/
private theorem mulAut_ext {f g : MulAut (FreeGroup ℕ)} (h : ∀ i, f (.of i) = g (.of i)) :
    f = g := by
  have : f.toMonoidHom = g.toMonoidHom := FreeGroup.ext_hom _ _ h
  ext x
  exact DFunLike.congr_fun this x

theorem artin_braid (k : ℕ) : artinAut k * artinAut (k + 1) * artinAut k =
    artinAut (k + 1) * artinAut k * artinAut (k + 1) := by
  refine mulAut_ext fun i => ?_
  simp only [MulAut.mul_apply]
  have e : artinAut (k + 1) (.of k) = .of k := artinAut_ne (by omega) (by omega)
  have e' : artinAut k (.of (k + 1 + 1)) = .of (k + 1 + 1) := artinAut_ne (by omega) (by omega)
  rcases eq_or_ne i k with rfl | h0
  · simp only [artinAut_self, e, e']
  rcases eq_or_ne i (k + 1) with rfl | h1
  · simp only [artinAut_self, artinAut_succ, map_mul, map_inv, e, e']
  rcases eq_or_ne i (k + 1 + 1) with rfl | h2
  · simp only [artinAut_self, artinAut_succ, map_mul, map_inv, e, e']
    group
  · simp only [artinAut_ne h0 h1, artinAut_ne h1 h2]

theorem artin_far {i j : ℕ} (h : i + 1 < j) : artinAut i * artinAut j =
    artinAut j * artinAut i := by
  refine mulAut_ext fun x => ?_
  simp only [MulAut.mul_apply]
  have e1 : artinAut i (.of j) = .of j := artinAut_ne (by omega) (by omega)
  have e2 : artinAut i (.of (j + 1)) = .of (j + 1) := artinAut_ne (by omega) (by omega)
  have e3 : artinAut j (.of i) = .of i := artinAut_ne (by omega) (by omega)
  have e4 : artinAut j (.of (i + 1)) = .of (i + 1) := artinAut_ne (by omega) (by omega)
  rcases eq_or_ne x i with rfl | h0
  · simp only [artinAut_self, e3, e4]
  rcases eq_or_ne x (i + 1) with rfl | h1
  · simp only [artinAut_succ, map_mul, map_inv, e3, e4]
  rcases eq_or_ne x j with rfl | h2
  · simp only [artinAut_self, e1, e2]
  rcases eq_or_ne x (j + 1) with rfl | h3
  · simp only [artinAut_succ, map_mul, map_inv, e1, e2]
  · simp only [artinAut_ne h0 h1, artinAut_ne h2 h3]

/- The Artin action of the braid group on a free group. -/
def rho (m : ℕ) : Br m →* MulAut (FreeGroup ℕ) :=
  lift m artinAut (fun k _ => artin_braid k) (fun _ _ h _ => artin_far h)

theorem rho_s {m k : ℕ} (h : k < m) : rho m (s m k) = artinAut k := lift_s h

end MathlibExt.GroupTheory.BraidGroup
