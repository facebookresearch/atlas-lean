/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Instances.ZMod

/-!
# Locally constant functions and roots of unity

Let `T` be a scheme over a field `K` containing a primitive `n`-th root of unity `ζ`, with `n`
invertible in `K`. The map `b ↦ ζ ^ b` identifies the locally constant functions `T → ℤ/n` with the
global functions on `T` whose `n`-th power is `1`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {T T' : Scheme.{u}} {n : ℕ} [NeZero n]

section ConstFn

variable {R : Type u} [CommRing R]

-- For a scheme `T` over the spectrum of a commutative ring `R`, the ring homomorphism from `R` to
-- the global functions on `T`.
noncomputable def constFn (t : T ⟶ Spec (.of R)) : R →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop).hom

/-- Morphisms to the spectrum of a ring with equal maps `constFn` are equal (`ext_of_isAffine`). -/
lemma eq_of_constFn_eq {t t' : T ⟶ Spec (.of R)} (h : ∀ x, constFn t x = constFn t' x) :
    t = t' := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of R)).inv]
  ext x
  exact h x

/-- The inverse image of the function `constFn t x` (`Scheme.Hom.comp_appTop`). -/
lemma constFn_comp (f : T' ⟶ T) (t : T ⟶ Spec (.of R)) (x : R) :
    constFn (f ≫ t) x = f.appTop.hom (constFn t x) := by
  rw [constFn, constFn, Scheme.Hom.comp_appTop]
  rfl

/-- `constFn` of a morphism given by a ring homomorphism (`Scheme.ΓSpecIso_inv_naturality`). -/
lemma constFn_specMap {E : Type u} [CommRing E] (g : R →+* E) (x : R) :
    constFn (Spec.map (CommRingCat.ofHom g)) x = (Scheme.ΓSpecIso (.of E)).inv.hom (g x) :=
  congrArg (fun φ ↦ φ.hom x) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)).symm

end ConstFn

omit [NeZero n] in
-- Two `n`-th roots of unity with the same values at all points are equal, for `n` invertible.
private lemma eq_of_pow_eq_one_of_evaluation_eq (hn : IsUnit (n : Γ(T, ⊤))) {s s' : Γ(T, ⊤)}
    (hs : s ^ n = 1) (hs' : s' ^ n = 1)
    (h : ∀ x : T, (T.Γevaluation x).hom s = (T.Γevaluation x).hom s') : s = s' := by
  have key : (s - s') * ∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i) = 0 := by
    rw [mul_comm, (Commute.all s s').geom_sum₂_mul, hs, hs', sub_self]
  have hu : IsUnit (∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i)) := by
    refine T.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x _ ↦ ?_
    refine (T.toRingedSpace.mem_basicOpen (U := ⊤) _ x trivial).1 ?_
    change x ∈ T.basicOpen (∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i))
    rw [← Scheme.evaluation_ne_zero_iff_mem_basicOpen _ x trivial]
    intro h0
    have h1 : (T.Γevaluation x).hom (∑ i ∈ Finset.range n, s ^ i * s' ^ (n - 1 - i)) =
        (n : T.residueField x) * (T.Γevaluation x).hom s' ^ (n - 1) := by
      rw [map_sum]
      have : ∀ i ∈ Finset.range n, (T.Γevaluation x).hom (s ^ i * s' ^ (n - 1 - i)) =
          (T.Γevaluation x).hom s' ^ (n - 1) := by
        intro i hi
        have := Finset.mem_range.1 hi
        rw [map_mul, map_pow, map_pow, h x, ← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (n : T.residueField x) ≠ 0 := by
      have := (hn.map (T.Γevaluation x).hom).ne_zero
      rwa [map_natCast] at this
    have h3 : (T.Γevaluation x).hom s' ≠ 0 := by
      intro h3
      have := congrArg (T.Γevaluation x).hom hs'
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp at h2
      · rw [map_pow, h3, zero_pow hn0.ne', map_one] at this
        exact zero_ne_one this
    exact mul_ne_zero h2 (pow_ne_zero _ h3) (h1.symm.trans h0)
  exact sub_eq_zero.1 ((hu.mul_left_eq_zero).1 key)

variable (ζ : K)

-- Let `T` be a scheme over a field `K`, `ζ` an element of `K` and `b : T → ℤ/n` a continuous
-- function. The function `s` on `T` is the exponential `ζ ^ b`: its `n`-th power is `1`, and its
-- value at each point `x` is `ζ ^ b x`.
def IsRootFn (t : T ⟶ Spec (.of K)) (b : C(T, ZMod n)) (s : Γ(T, ⊤)) : Prop :=
  s ^ n = 1 ∧ ∀ x : T, (T.Γevaluation x).hom s = (T.Γevaluation x).hom (constFn t (ζ ^ (b x).val))

variable {ζ}

omit [NeZero n] in
lemma IsRootFn.comp {t : T ⟶ Spec (.of K)} {b : C(T, ZMod n)} {s : Γ(T, ⊤)} (h : IsRootFn ζ t b s)
    (f : T' ⟶ T) : IsRootFn ζ (f ≫ t) (b.comp f.base.hom) (f.appTop.hom s) := by
  refine ⟨by rw [← map_pow, h.1, map_one], fun x ↦ ?_⟩
  have h1 : (f.residueFieldMap x).hom ((T.Γevaluation (f x)).hom s) =
      (T'.Γevaluation x).hom (f.appTop.hom s) := Scheme.Γevaluation_naturality_apply f x s
  have h2 : (f.residueFieldMap x).hom ((T.Γevaluation (f x)).hom (constFn t (ζ ^ (b (f x)).val))) =
      (T'.Γevaluation x).hom (f.appTop.hom (constFn t (ζ ^ (b (f x)).val))) :=
    Scheme.Γevaluation_naturality_apply f x _
  rw [constFn_comp]
  exact h1.symm.trans ((congrArg _ (h.2 (f x))).trans h2)

omit [NeZero n] in
lemma IsRootFn.unique (hn : (n : K) ≠ 0) {t : T ⟶ Spec (.of K)} {b : C(T, ZMod n)}
    {s s' : Γ(T, ⊤)} (h : IsRootFn ζ t b s) (h' : IsRootFn ζ t b s') : s = s' := by
  refine eq_of_pow_eq_one_of_evaluation_eq ?_ h.1 h'.1 fun x ↦ (h.2 x).trans (h'.2 x).symm
  have := (isUnit_iff_ne_zero.2 hn).map (constFn t)
  rwa [map_natCast] at this

variable (hζ : IsPrimitiveRoot ζ n)
include hζ

lemma IsRootFn.mul {t : T ⟶ Spec (.of K)} {b b' : C(T, ZMod n)} {s s' : Γ(T, ⊤)}
    (h : IsRootFn ζ t b s) (h' : IsRootFn ζ t b' s') : IsRootFn ζ t (b + b') (s * s') := by
  refine ⟨by rw [mul_pow, h.1, h'.1, one_mul], fun x ↦ ?_⟩
  rw [map_mul, h.2, h'.2, ← map_mul, ← map_mul, ← pow_add]
  congr 2
  rw [ContinuousMap.add_apply, ZMod.val_add, ← pow_mod_orderOf ζ ((b x).val + (b' x).val),
    ← hζ.eq_orderOf]

omit hζ [NeZero n] in
lemma isRootFn_zero {t : T ⟶ Spec (.of K)} : IsRootFn ζ t (0 : C(T, ZMod n)) 1 :=
  ⟨one_pow n, fun x ↦ by simp⟩

omit [NeZero n] in
-- Let `T` be a scheme over a field, and `ζ` a primitive `n`-th root of unity in this field. Every
-- continuous function `b : T → ℤ/n` has an exponential `ζ ^ b`, that is, a function on `T` whose
-- `n`-th power is `1` and whose value at each point `x` is `ζ ^ b x`.
lemma exists_isRootFn (t : T ⟶ Spec (.of K)) (b : C(T, ZMod n)) : ∃ s, IsRootFn ζ t b s := by
  let U : ZMod n → T.Opens := fun i ↦ ⟨b ⁻¹' {i}, (isOpen_discrete {i}).preimage b.continuous⟩
  have hU : ∀ x : T, x ∈ U (b x) := fun x ↦ rfl
  have hdis : ∀ i j, i ≠ j → U i ⊓ U j = ⊥ := by
    intro i j hij
    rw [eq_bot_iff]
    rintro x ⟨hi, hj⟩
    exact hij ((show b x = i from hi).symm.trans hj)
  obtain ⟨s, hs, -⟩ := T.sheaf.existsUnique_gluing' U ⊤ (fun i ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.2 ⟨b x, hU x⟩)
    (fun i ↦ (T.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom (constFn t (ζ ^ i.val))) (by
      intro i j
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · have : Subsingleton (T.sheaf.obj.obj (op (U i ⊓ U j))) := by
          rw [hdis i j hij]
          exact inferInstanceAs (Subsingleton Γ(T, ⊥))
        exact Subsingleton.elim _ _)
  have hs' : ∀ i, (T.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom s =
      (T.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom (constFn t (ζ ^ i.val)) := hs
  refine ⟨s, ?_, fun x ↦ ?_⟩
  · refine T.sheaf.eq_of_locally_eq' U ⊤ (fun i ↦ homOfLE le_top)
      (fun x _ ↦ Opens.mem_iSup.2 ⟨b x, hU x⟩) _ _ fun i ↦ ?_
    change (T.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom (s ^ n) =
      (T.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op).hom 1
    rw [map_pow, hs', ← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow,
      map_one]
  · have h1 : ∀ a : Γ(T, ⊤), (T.Γevaluation x).hom a = (T.evaluation (U (b x)) x (hU x)).hom
        ((T.presheaf.map (homOfLE (le_top : U (b x) ≤ ⊤)).op).hom a) := by
      intro a
      exact congrArg (T.residue x).hom
        (T.presheaf.germ_res_apply (homOfLE (le_top : U (b x) ≤ ⊤)) x (hU x) a).symm
    rw [h1, h1, hs']

-- Let `T` be a scheme over a field, and `ζ` a primitive `n`-th root of unity in this field, with
-- `n` positive. Every function on `T` whose `n`-th power is `1` is the exponential `ζ ^ b` of a
-- continuous function `b : T → ℤ/n`.
lemma exists_isRootFn_of_pow_eq_one (t : T ⟶ Spec (.of K)) {s : Γ(T, ⊤)} (hs : s ^ n = 1) :
    ∃ b : C(T, ZMod n), IsRootFn ζ t b s := by
  have h1 : ∀ x : T, ∃ i : ZMod n, (T.Γevaluation x).hom s =
      (T.Γevaluation x).hom (constFn t (ζ ^ i.val)) := by
    intro x
    have h2 : IsPrimitiveRoot ((T.Γevaluation x).hom (constFn t ζ)) n :=
      hζ.map_of_injective (f := (T.Γevaluation x).hom.comp (constFn t)) (RingHom.injective _)
    obtain ⟨i, hi, hi'⟩ := h2.eq_pow_of_pow_eq_one (ξ := (T.Γevaluation x).hom s)
      (by rw [← map_pow, hs, map_one])
    refine ⟨i, ?_⟩
    rw [← hi', ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, map_pow]
  choose b hb using h1
  refine ⟨⟨b, ?_⟩, hs, hb⟩
  rw [continuous_iff_isClosed]
  intro V _
  have h3 : b ⁻¹' V = ⋃ i ∈ V, {x | (T.Γevaluation x).hom (s - constFn t (ζ ^ i.val)) = 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, map_sub,
      sub_eq_zero]
    refine ⟨fun hx ↦ ⟨b x, hx, hb x⟩, ?_⟩
    rintro ⟨i, hi, hi'⟩
    have h4 : IsPrimitiveRoot ((T.Γevaluation x).hom (constFn t ζ)) n :=
      hζ.map_of_injective (f := (T.Γevaluation x).hom.comp (constFn t)) (RingHom.injective _)
    have h5 := (hb x).symm.trans hi'
    rw [map_pow, map_pow, map_pow, map_pow] at h5
    have h6 := h4.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h5
    rwa [ZMod.val_injective n h6]
  rw [h3]
  refine (Set.toFinite V).isClosed_biUnion fun i _ ↦ ?_
  have h7 : {x | (T.Γevaluation x).hom (s - constFn t (ζ ^ i.val)) = 0} =
      ((T.basicOpen (s - constFn t (ζ ^ i.val)) : T.Opens) : Set T)ᶜ := by
    ext x
    exact Scheme.evaluation_eq_zero_iff_notMem_basicOpen T x trivial _
  rw [h7]
  exact (T.basicOpen _).isOpen.isClosed_compl

lemma IsRootFn.injective {t : T ⟶ Spec (.of K)} {b b' : C(T, ZMod n)} {s : Γ(T, ⊤)}
    (h : IsRootFn ζ t b s) (h' : IsRootFn ζ t b' s) : b = b' := by
  ext x
  have h4 : IsPrimitiveRoot ((T.Γevaluation x).hom (constFn t ζ)) n :=
    hζ.map_of_injective (f := (T.Γevaluation x).hom.comp (constFn t)) (RingHom.injective _)
  have h5 := (h.2 x).symm.trans (h'.2 x)
  rw [map_pow, map_pow, map_pow, map_pow] at h5
  exact ZMod.val_injective n (h4.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h5)

end AlgebraicGeometry.Scheme
