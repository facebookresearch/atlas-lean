/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Central.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The action of a group on a field that it normalizes

Let `R` be a nontrivial algebra over a field `Z`, `L` a field extension of `Z` in `R`, and
`ρ : G → Rˣ` a homomorphism from a group.

* If every `ρ g` normalizes `L`, conjugation is a homomorphism `φ` from `G` to the automorphisms of
  `L` over `Z` (`exists_conj_action`).
* Suppose that `R` has centre `Z`, that `G` is finite, that `ρ` is injective with an image that
  spans `R`, and that `L` is the span of the image of a normal subgroup `A` of `G` that contains its
  centralizer. Then `φ` exists and has kernel `A`, only the elements of `Z` are fixed by all `φ g`,
  and every `φ g ≠ 1` moves a root of unity in `L` (`exists_primitive_action`).

For a homomorphism `φ` from `G` to the automorphisms of `L` over `Z`:

* if every `φ g ≠ 1` moves a root of unity, all `φ g` commute (`commute_of_torsion_action`);
* if only the elements of `Z` are fixed by all `φ g` and `L` is finite over `Z`, then
  `[L : Z] = |φ(G)|` (`primitive_action_degree`);
* if only the elements of `Z` are fixed by all `φ g`, `R` is finite over `Z` and spanned by the
  image of `ρ`, and `ρ` maps the kernel of `φ` into `L`, then `[R : Z] ≤ |φ(G)| ^ 2`
  (`finrank_le_primitive_action`).

`toRingEquiv_pow` compares powers of an automorphism over `Z` with those of its ring automorphism.
-/

noncomputable section
namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

open Module

variable {Z R G L : Type} [Field Z] [Ring R] [Nontrivial R] [Algebra Z R]
  [Group G] [Field L] [Algebra Z L]

-- If every `ρ g` normalizes the field `ι L`, conjugation is an action of the group on `L`.
public theorem exists_conj_action (ρ : G →* Rˣ) (ι : L →ₐ[Z] R)
    (h : ∀ g x, ∃ y, (ρ g).val * ι x = ι y * (ρ g).val) :
    ∃ φ : G →* Gal(L/Z), ∀ g x, (ρ g).val * ι x = ι (φ g x) * (ρ g).val := by
  choose f hf using h
  have hfu (g : G) (x y : L) (hy : (ρ g).val * ι x = ι y * (ρ g).val) : f g x = y :=
    ι.injective ((ρ g).mul_left_inj.mp ((hf g x).symm.trans hy))
  have hmul (a b : G) (x : L) : f (a * b) x = f a (f b x) := hfu _ _ _ (by
    rw [map_mul, Units.val_mul, mul_assoc, hf, ← mul_assoc, hf, mul_assoc])
  have h1 (x : L) : f 1 x = x := hfu _ _ _ (by rw [map_one, Units.val_one, one_mul, mul_one])
  let σ (g : G) : L ≃ₐ[Z] L :=
    { toFun := f g
      invFun := f g⁻¹
      left_inv := fun x => by rw [← hmul, inv_mul_cancel, h1]
      right_inv := fun x => by rw [← hmul, mul_inv_cancel, h1]
      map_mul' := fun a b => hfu _ _ _ (by
        rw [map_mul, ← mul_assoc, hf, mul_assoc, hf, ← mul_assoc, ← map_mul])
      map_add' := fun a b => hfu _ _ _ (by rw [map_add, mul_add, hf, hf, ← add_mul, ← map_add])
      commutes' := fun z => hfu _ _ _ (by rw [ι.commutes, Algebra.commutes]) }
  exact ⟨{ toFun := σ
           map_one' := AlgEquiv.ext h1
           map_mul' := fun a b => AlgEquiv.ext (hmul a b) }, hf⟩

-- Powers of an automorphism over `Z` and of the underlying ring automorphism agree.
public theorem toRingEquiv_pow (f : Gal(L/Z)) (a : ℕ) :
    f.toRingEquiv ^ a = (f ^ a).toRingEquiv := by
  let φ : Gal(L/Z) →* (L ≃+* L) := ⟨⟨fun g => g.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
  exact (map_pow φ f a).symm

private theorem normalizing_action (ρ : G →* Rˣ) (A : Subgroup G) [A.Normal]
    (ι : L →ₐ[Z] R) (ha : ∀ a ∈ A, (ρ a).val ∈ ι.range)
    (hgen : ∀ W : Submodule Z R, (∀ a ∈ A, (ρ a).val ∈ W) → ∀ x : L, ι x ∈ W) :
    ∃ φ : G →* Gal(L/Z), ∀ g x, (ρ g).val * ι x = ι (φ g x) * (ρ g).val := by
  refine exists_conj_action ρ ι fun g x => ?_
  let f : R →ₗ[Z] R :=
    { toFun := fun r => (ρ g).val * r * ((ρ g)⁻¹).val
      map_add' := fun _ _ => by simp only [mul_add, add_mul]
      map_smul' := fun _ _ => by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  obtain ⟨y, hy⟩ := hgen (ι.range.toSubmodule.comap f) (fun a h => by
    have hh := ha _ (Subgroup.Normal.conj_mem a h g)
    simp only [map_mul, map_inv, Units.val_mul] at hh
    exact hh) x
  refine ⟨y, ?_⟩
  change ι y = (ρ g).val * ι x * ((ρ g)⁻¹).val at hy
  rw [hy, mul_assoc, Units.inv_mul, mul_one]

private theorem kernel_of_action [Finite G] (ρ : G →* Rˣ) (hρ : Function.Injective ρ)
    (A : Subgroup G) (hcent : Subgroup.centralizer (A : Set G) ≤ A)
    (ι : L →ₐ[Z] R) (ha : ∀ a ∈ A, (ρ a).val ∈ ι.range)
    (φ : G →* Gal(L/Z)) (hc : ∀ g x, (ρ g).val * ι x = ι (φ g x) * (ρ g).val) :
    φ.ker = A ∧ ∀ g : G, φ g ≠ 1 → ∃ x : L, 0 < orderOf x ∧ φ g x ≠ x := by
  have hi : Function.Injective ι := ι.injective
  have hfix (g : G) (h : ∀ x : L, 0 < orderOf x → φ g x = x) : g ∈ A := by
    refine hcent (Subgroup.mem_centralizer_iff.mpr fun a ha' => ?_)
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).mp (ha a ha')
    have hpow : x ^ orderOf a = 1 := by
      apply hi
      rw [map_pow, hx, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one,
        map_one, map_one, Units.val_one]
    have ht := h x (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, orderOf_pos a, hpow⟩).orderOf_pos
    apply hρ
    rw [map_mul, map_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, ← hx, hc, ht]
  have hin (g : G) (h : g ∈ A) : φ g = 1 := by
    obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp (ha g h)
    apply AlgEquiv.ext
    intro x
    apply hi
    apply (ρ g).isUnit.mul_left_inj.mp
    change ι (φ g x) * (ρ g).val = ι x * (ρ g).val
    rw [← hc, ← hy, ← map_mul, ← map_mul, mul_comm]
  refine ⟨le_antisymm (fun g hg => hfix g (fun x _ => by rw [MonoidHom.mem_ker.mp hg]; rfl))
    (fun g hg => MonoidHom.mem_ker.mpr (hin g hg)), ?_⟩
  intro g hg
  by_contra! h
  exact hg (hin g (hfix g h))

private theorem fixed_of_spanning [Algebra.IsCentral Z R] (ρ : G →* Rˣ)
    (hs : ∀ W : Submodule Z R, (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W)
    (ι : L →ₐ[Z] R) (φ : G →* Gal(L/Z))
    (hc : ∀ g x, (ρ g).val * ι x = ι (φ g x) * (ρ g).val)
    (x : L) (hx : ∀ g, φ g x = x) : ∃ a : Z, algebraMap Z L a = x := by
  have hm : ι x ∈ Subalgebra.center Z R := by
    rw [Subalgebra.mem_center_iff]
    intro y
    have hy := hs (Subalgebra.centralizer Z ({ι x} : Set R)).toSubmodule (fun g => by
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [hc, hx]) y
    exact (Subalgebra.mem_centralizer_iff Z |>.mp hy _ rfl).symm
  obtain ⟨z, hz⟩ := (Algebra.IsCentral.mem_center_iff Z).mp hm
  exact ⟨z, ι.injective ((ι.commutes _).trans hz.symm)⟩

-- The action on a field spanned by a normal subgroup `A` that contains its centralizer: its kernel
-- is `A`, only `Z` is fixed, and nontrivial automorphisms move roots of unity.
public theorem exists_primitive_action [Finite G] [Algebra.IsCentral Z R] (ρ : G →* Rˣ)
    (hρ : Function.Injective ρ)
    (hs : ∀ W : Submodule Z R, (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W)
    (A : Subgroup G) [A.Normal] (hcent : Subgroup.centralizer (A : Set G) ≤ A)
    (ι : L →ₐ[Z] R) (ha : ∀ a ∈ A, (ρ a).val ∈ ι.range)
    (hgen : ∀ W : Submodule Z R, (∀ a ∈ A, (ρ a).val ∈ W) → ∀ x : L, ι x ∈ W) :
    ∃ φ : G →* Gal(L/Z), (∀ g x, (ρ g).val * ι x = ι (φ g x) * (ρ g).val) ∧
      φ.ker = A ∧ (∀ g : G, φ g ≠ 1 → ∃ x : L, 0 < orderOf x ∧ φ g x ≠ x) ∧
      (∀ x : L, (∀ g, φ g x = x) → ∃ a : Z, algebraMap Z L a = x) := by
  obtain ⟨φ, hc⟩ := normalizing_action ρ A ι ha hgen
  obtain ⟨hk, ht⟩ := kernel_of_action ρ hρ A hcent ι ha φ hc
  exact ⟨φ, hc, hk, ht, fixed_of_spanning ρ hs ι φ hc⟩

-- Automorphisms that are determined by their action on roots of unity commute.
public theorem commute_of_torsion_action (φ : G →* Gal(L/Z))
    (ht : ∀ g : G, φ g ≠ 1 → ∃ x : L, 0 < orderOf x ∧ φ g x ≠ x) (g h : G) :
    Commute (φ g) (φ h) := by
  by_contra hne
  have hbad : φ ((h * g)⁻¹ * (g * h)) ≠ 1 := by
    rw [Ne, map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul]
    exact fun e => hne e.symm
  obtain ⟨x, hx, hm⟩ := ht _ hbad
  have : NeZero (orderOf x) := ⟨hx.ne'⟩
  have hex (a : G) : ∃ i < orderOf x, x ^ i = φ a x :=
    (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one (by
      rw [← map_pow, pow_orderOf_eq_one, map_one])
  obtain ⟨i, _, hi⟩ := hex g
  obtain ⟨j, _, hj⟩ := hex h
  apply hm
  apply (φ (h * g)).injective
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul, map_mul,
    AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hi, ← hj, map_pow, map_pow, ← hi, ← hj,
    pow_right_comm]

-- If only `Z` is fixed, `[L : Z]` is the order of the image of `φ`.
public theorem primitive_action_degree [Module.Finite Z L] (φ : G →* Gal(L/Z))
    (hf : ∀ x : L, (∀ g, φ g x = x) → ∃ a : Z, algebraMap Z L a = x) :
    finrank Z L = Nat.card φ.range := by
  have h : IntermediateField.fixedField φ.range = ⊥ := by
    refine bot_unique fun x hx => IntermediateField.mem_bot.mpr (hf x fun g => ?_)
    exact (IntermediateField.mem_fixedField_iff _ _).mp hx _ ⟨g, rfl⟩
  rw [← IntermediateField.finrank_fixedField_eq_card, h, IntermediateField.finrank_bot']

-- If only `Z` is fixed and `ρ` maps the kernel of `φ` into `L`, the algebra spanned by `ρ` has
-- dimension at most the square of the order of the image of `φ`.
public theorem finrank_le_primitive_action [Module.Finite Z R] (ρ : G →* Rˣ)
    (hs : ∀ W : Submodule Z R, (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W)
    (ι : L →ₐ[Z] R) (φ : G →* Gal(L/Z)) (hk : ∀ a ∈ φ.ker, (ρ a).val ∈ ι.range)
    (hf : ∀ x : L, (∀ g, φ g x = x) → ∃ a : Z, algebraMap Z L a = x) :
    finrank Z R ≤ Nat.card φ.range ^ 2 := by
  classical
  let : Module.Finite Z L := Module.Finite.of_injective ι.toLinearMap ι.injective
  let : Fintype φ.range := Fintype.ofFinite _
  choose f h using φ.rangeRestrict_surjective
  let T : (φ.range → L) →ₗ[Z] R :=
    { toFun := fun v => ∑ i, (ρ (f i)).val * ι (v i)
      map_add' := fun v w => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [Pi.smul_apply, RingHom.id_apply, map_smul,
        mul_smul_comm, Finset.smul_sum] }
  have hT : Function.Surjective T := by
    refine hs (LinearMap.range T) (fun g => ?_)
    let i := φ.rangeRestrict g
    have he : φ (f i) = φ g := congrArg Subtype.val (h i)
    have hmem : (f i)⁻¹ * g ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).mp (hk _ hmem)
    refine ⟨Pi.single i x, ?_⟩
    change ∑ j, (ρ (f j)).val * ι ((Pi.single i x : φ.range → L) j) = _
    rw [Finset.sum_eq_single i, Pi.single_eq_same, hx, ← Units.val_mul, ← map_mul,
      mul_inv_cancel_left]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hle := LinearMap.finrank_le_finrank_of_surjective hT
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    primitive_action_degree φ hf, smul_eq_mul, ← sq] at hle
  exact hle

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
