/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.KummerRelation
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.SplitCompletely
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Infinite
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Hilbert90

/-!
# Matching Kummer classes

Internal step of the reconstruction in Uchida's theorem. For an isomorphism `ϕ` between the Galois
groups of two field extensions `K₁'/K₁` and `K₂'/K₂` and an identification `ι` of their roots of
unity (`IsRootIso`), the relation `KRel` matches Kummer classes of nonzero elements on one open
subgroup for all exponents invertible in `K₁'`. It respects Galois actions, and also products and
powers when `K₁'` is separably closed. In common prime characteristic `p` it descends along `p`-th
powers when `K₂'` is separably closed. For separable closures of global function fields of equal
characteristic and a topological isomorphism `ϕ`, partners are unique in both directions.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

-- For an open subgroup `U` of the absolute Galois group of a global function field, a nonzero `z`
-- fixed by `U` that has an `m`-th root fixed by `U` for every `m` prime to the characteristic is
-- `1`.
private theorem eq_one_of_forall_exists_pow (F : Type*) [Field F] [Finite F] {K K' : Type*}
    [Field K]
    [Field K'] [Algebra K K'] [Algebra (RatFunc F) K] [FunctionField F K] [IsSepClosure K K']
    {U : Subgroup Gal(K'/K)} (hU : IsOpen (U : Set Gal(K'/K))) {z : K'} (hz0 : z ≠ 0)
    (hz : ∀ g ∈ U, g z = z) (h : ∀ m : ℕ, (m : K') ≠ 0 → ∃ w, w ^ m = z ∧ ∀ g ∈ U, g w = w) :
    z = 1 := by
  classical
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : IsGalois K K' := IsSepClosure.isGalois
  set L := IntermediateField.fixedField U
  have hLfix : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen _ hU⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).mp (hLfix ▸ hU)
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc F) L := ((algebraMap K L).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K L := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F L := Module.Finite.trans K L
  let : Algebra F L := ((algebraMap (RatFunc F) L).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := L)
  have := essFiniteType_of_functionField F L
  have hmemL : ∀ y : K', (∀ g ∈ U, g y = y) → y ∈ L := fun y hy =>
    (IntermediateField.mem_fixedField_iff _ _).mpr hy
  let z' : L := ⟨z, hmemL z hz⟩
  suffices hz' : z' = 1 from congrArg Subtype.val hz'
  have hz'0 : z' ≠ 0 := fun h0 => hz0 (congrArg Subtype.val h0)
  have hw : ∀ m : ℕ, (m : K') ≠ 0 → ∃ w : L, w ^ m = z' := fun m hm => by
    obtain ⟨w, hw, hwU⟩ := h m hm
    exact ⟨⟨w, hmemL w hwU⟩, Subtype.ext (by simpa using hw)⟩
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have hord : ∀ (m : ℕ) (w : L), w ^ m = z' → ∀ v : Place F L, v.ord z' = m * v.ord w := by
    intro m w hwm v
    rw [← hwm, ← zpow_natCast, v.ord_zpow]
  -- every order of `z'` vanishes
  have hz'ord : ∀ v : Place F L, v.ord z' = 0 := by
    intro v
    set o := v.ord z'
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = p * o.natAbs + 1 := ⟨_, rfl⟩
    have hm : (m : K') ≠ 0 := by
      rw [hm_def]
      push_cast
      rw [CharP.cast_eq_zero K' p, zero_mul, zero_add]
      exact one_ne_zero
    obtain ⟨w, hw⟩ := hw _ hm
    have h1 : o = (m : ℤ) * v.ord w := hord _ w hw v
    by_contra ho
    have hw0 : v.ord w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact ho h1
    have h5 : |o| = (m : ℤ) * |v.ord w| := by
      rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
    have h6 : (1 : ℤ) ≤ |v.ord w| := Int.one_le_abs hw0
    have h7 : (m : ℤ) = p * |o| + 1 := by
      rw [hm_def]
      push_cast
      ring
    have h4 : (1 : ℤ) ≤ p := by exact_mod_cast hp.one_lt.le
    nlinarith [abs_nonneg o]
  -- the units without zeros or poles form a finite group
  have hfin := finite_lSpace_zero F L
  set c := Nat.card (LSpace (0 : Divisor F L))
  have hc := (natCard_lSpace F L (0 : Divisor F L)).2
  have hmem0 : ∀ u : L, u ≠ 0 → (∀ v : Place F L, v.ord u = 0) → u ∈ LSpace (0 : Divisor F L) :=
    fun u hu h0 => mem_lSpace_iff_ord.mpr (Or.inr fun v => by simp [h0 v])
  let G : Subgroup Lˣ :=
    { carrier := {u | ∀ v : Place F L, v.ord (u : L) = 0}
      one_mem' := fun v => by simp
      mul_mem' := fun {a b} ha hb v => by
        rw [Units.val_mul, v.ord_mul a.ne_zero b.ne_zero, ha v, hb v, add_zero]
      inv_mem' := fun {a} ha v => by
        rw [Units.val_inv_eq_inv_val, v.ord_inv, ha v, neg_zero] }
  have hGinj : Function.Injective fun u : G =>
      (⟨((u : Lˣ) : L), hmem0 _ (u : Lˣ).ne_zero u.2⟩ : LSpace (0 : Divisor F L)) :=
    fun a b hab => by
    have : ((a : Lˣ) : L) = ((b : Lˣ) : L) := congrArg Subtype.val hab
    exact Subtype.ext (Units.ext this)
  have : Finite G := Finite.of_injective _ hGinj
  have hcardG : Nat.card G + 1 = c := by
    have hne : ∀ u : G,
        (⟨((u : Lˣ) : L), hmem0 _ (u : Lˣ).ne_zero u.2⟩ : LSpace (0 : Divisor F L)) ≠ 0 :=
      fun u h0 => (u : Lˣ).ne_zero (congrArg Subtype.val h0)
    let e : G ≃ {x : LSpace (0 : Divisor F L) // x ≠ 0} :=
      { toFun := fun u => ⟨_, hne u⟩
        invFun := fun x => ⟨Units.mk0 (x.1 : L) (fun h0 => x.2 (Subtype.ext h0)), fun v => by
          have h1 := (mem_lSpace_iff_ord.mp x.1.2).resolve_left (fun h0 => x.2 (Subtype.ext h0))
          exact ord_eq_zero_of_forall_nonneg F (fun w => by simpa using h1 w) v⟩
        left_inv := fun u => by ext; rfl
        right_inv := fun x => by ext; rfl }
    rw [Nat.card_congr e]
    have := Fintype.ofFinite (LSpace (0 : Divisor F L))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    have : 1 ≤ c := Nat.card_pos
    omega
  -- `c - 1` is prime to `p`
  have hF : CharP F p := ringChar.charP F
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨k, -, hk⟩ := FiniteField.card F p
  have hell : 1 ≤ ell (0 : Divisor F L) := by
    have h1 : (1 : L) ∈ LSpace (0 : Divisor F L) := one_mem_lSpace_zero
    have : Module.Finite F (LSpace (0 : Divisor F L)) := inferInstance
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1, h1⟩, fun h0 => one_ne_zero (congrArg Subtype.val h0)⟩
  have hcK : ((c - 1 : ℕ) : K') ≠ 0 := by
    have h1 : 1 ≤ c := Nat.card_pos
    rw [Nat.cast_sub h1, show c = Nat.card F ^ ell (0 : Divisor F L) from hc,
      Nat.card_eq_fintype_card, hk, ← pow_mul, Nat.cast_pow,
      CharP.cast_eq_zero K' p, zero_pow (by positivity), zero_sub, Nat.cast_one]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨w, hw⟩ := hw _ hcK
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow] at hw
    · exact hz'0 hw.symm
    · intro h0
      rw [h0, Nat.cast_zero] at hcK
      exact hcK rfl
  have hwG : Units.mk0 w hw0 ∈ G := fun v => by
    have h1 := hord _ w hw v
    rw [hz'ord v] at h1
    have h2 : ((c - 1 : ℕ) : ℤ) ≠ 0 := by
      intro h0
      rw [show ((c - 1 : ℕ) : K') = (((c - 1 : ℕ) : ℤ) : K') by push_cast; rfl, h0,
        Int.cast_zero] at hcK
      exact hcK rfl
    exact (mul_eq_zero.mp h1.symm).resolve_left h2
  have := (pow_card_eq_one' : (⟨_, hwG⟩ : G) ^ Nat.card G = 1)
  have h3 : (Units.mk0 w hw0) ^ (c - 1) = 1 := by
    have h4 : ((⟨_, hwG⟩ : G) ^ Nat.card G : G).1 = (1 : G).1 := congrArg Subtype.val this
    rw [← hcardG, Nat.add_sub_cancel]
    rw [SubgroupClass.coe_pow] at h4
    exact h4
  rw [← hw]
  have := congrArg Units.val h3
  simpa using this

variable {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂] [Field K₁'] [Field K₂']
    [Algebra K₁ K₁'] [Algebra K₂ K₂']

/-- For every `m` invertible in `K₁'`, `ι` restricts to a multiplicative bijection from the `m`-th
roots of unity of `K₁'` to those of `K₂'`, compatible with the Galois actions through `ϕ`. -/
structure IsRootIso (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (ι : K₁' → K₂') : Prop where
  pow_eq_one : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ : K₁'}, ζ ^ m = 1 → ι ζ ^ m = 1
  map_mul : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ ζ' : K₁'}, ζ ^ m = 1 → ζ' ^ m = 1 →
    ι (ζ * ζ') = ι ζ * ι ζ'
  injective : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ ζ' : K₁'}, ζ ^ m = 1 → ζ' ^ m = 1 →
    ι ζ = ι ζ' → ζ = ζ'
  surjective : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ξ : K₂'}, ξ ^ m = 1 → ∃ ζ : K₁', ζ ^ m = 1 ∧ ι ζ = ξ
  map_smul : ∀ {m : ℕ}, (m : K₁') ≠ 0 → ∀ {ζ : K₁'}, ζ ^ m = 1 → ∀ g : Gal(K₁'/K₁),
    ι (g ζ) = ϕ g (ι ζ)

/-- Matching Kummer classes: `x` and `y` are nonzero, and there is an open subgroup `U` such that
`U` fixes `x`, `ϕ U` fixes `y` and, for every `m` invertible in `K₁'`, every `m`-th root `α` of `x`
has an `m`-th root `β` of `y` with `ι (g α / α) = ϕ g β / β` for every `g ∈ U`. -/
def KRel (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (ι : K₁' → K₂') (x : K₁') (y : K₂') : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∃ U : Subgroup Gal(K₁'/K₁), IsOpen (U : Set Gal(K₁'/K₁)) ∧
    (∀ g ∈ U, g x = x) ∧ (∀ g ∈ U, ϕ g y = y) ∧
    ∀ m : ℕ, (m : K₁') ≠ 0 → ∀ α : K₁', α ^ m = x → ∃ β : K₂', β ^ m = y ∧
      ∀ g ∈ U, ι (g α / α) = ϕ g β / β

namespace IsRootIso

variable {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}

-- An identification of roots of unity sends `1` to `1`.
theorem map_one (hι : IsRootIso ϕ ι) : ι 1 = 1 := by
  have h1 : ((1 : ℕ) : K₁') ≠ 0 := by simp
  have h := hι.map_mul h1 (one_pow 1) (one_pow 1)
  have h0 : ι 1 ≠ 0 := fun h0 => by simpa [h0] using hι.pow_eq_one h1 (one_pow 1)
  rw [mul_one] at h
  exact (mul_eq_left₀ h0).mp h.symm

-- On `m`-th roots of unity, for `m` invertible in `K₁'`, an identification of the roots of unity
-- commutes with powers.
theorem map_pow (hι : IsRootIso ϕ ι) {m : ℕ} (hm : (m : K₁') ≠ 0) {ζ : K₁'} (hζ : ζ ^ m = 1)
    (n : ℕ) : ι (ζ ^ n) = ι ζ ^ n := by
  induction n with
  | zero => simpa using hι.map_one
  | succ n ih =>
    rw [pow_succ, hι.map_mul hm (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) hζ, ih,
      pow_succ]

-- On `m`-th roots of unity, for `m` invertible in `K₁'`, an identification of the roots of unity
-- commutes with division.
theorem map_div (hι : IsRootIso ϕ ι) {m : ℕ} (hm : (m : K₁') ≠ 0) {ζ ζ' : K₁'} (hζ : ζ ^ m = 1)
    (hζ' : ζ' ^ m = 1) : ι (ζ / ζ') = ι ζ / ι ζ' := by
  have hz : ζ' ≠ 0 :=
    ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hζ'.trans_ne one_ne_zero)
  have hd : (ζ / ζ') ^ m = 1 := by rw [div_pow, hζ, hζ', div_one]
  have h := hι.map_mul hm hd hζ'
  rw [div_mul_cancel₀ _ hz] at h
  have h0 : ι ζ' ≠ 0 := fun h0 => by
    have := hι.pow_eq_one hm hζ'
    rw [h0, zero_pow (show m ≠ 0 by rintro rfl; simp at hm)] at this
    exact zero_ne_one this
  rw [h, mul_div_cancel_right₀ _ h0]

end IsRootIso

namespace KRel

variable {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)} {ι : K₁' → K₂'}

-- If `α ^ m = x ≠ 0` and `g x = x`, then `(g α / α) ^ m = 1`.
theorem root_pow_eq_one {m : ℕ} {x α : K₁'} (hx : x ≠ 0) (hα : α ^ m = x) {g : Gal(K₁'/K₁)}
    (hg : g x = x) : (g α / α) ^ m = 1 := by
  rw [div_pow, ← map_pow, hα, hg, div_self hx]

-- For `K₁'` separably closed, matching Kummer classes are compatible with products.
theorem mul [IsSepClosed K₁'] (hι : IsRootIso ϕ ι) {x x' : K₁'} {y y' : K₂'}
    (h : KRel ϕ ι x y) (h' : KRel ϕ ι x' y') : KRel ϕ ι (x * x') (y * y') := by
  obtain ⟨hx, hy, U, hU, hUx, hUy, hK⟩ := h
  obtain ⟨hx', hy', U', hU', hUx', hUy', hK'⟩ := h'
  refine ⟨mul_ne_zero hx hx', mul_ne_zero hy hy', U ⊓ U', hU.inter hU', fun g hg => ?_,
    fun g hg => ?_, fun m hm α'' hα'' => ?_⟩
  · rw [map_mul, hUx g hg.1, hUx' g hg.2]
  · rw [map_mul, hUy g hg.1, hUy' g hg.2]
  have : NeZero (m : K₁') := ⟨hm⟩
  obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq x m
  have hα0 : α ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα.trans_ne hx)
  have hα' : (α'' / α) ^ m = x' := by rw [div_pow, hα'', hα, mul_div_cancel_left₀ _ hx]
  obtain ⟨β, hβ, hβU⟩ := hK m hm α hα
  obtain ⟨β', hβ', hβU'⟩ := hK' m hm _ hα'
  refine ⟨β * β', by rw [mul_pow, hβ, hβ'], fun g hg => ?_⟩
  have hα0' : α'' / α ≠ 0 :=
    ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα'.trans_ne hx')
  have e : g α'' / α'' = (g α / α) * (g (α'' / α) / (α'' / α)) := by
    rw [map_div₀]
    have : α'' ≠ 0 := fun h0 => by simp [h0] at hα0'
    have hgα : g α ≠ 0 := (map_ne_zero g).mpr hα0
    field_simp
  rw [e, hι.map_mul hm (root_pow_eq_one hx hα (hUx g hg.1))
    (root_pow_eq_one hx' hα' (hUx' g hg.2)), hβU g hg.1, hβU' g hg.2, map_mul,
    div_mul_div_comm]

-- The element `1` is related to `1`.
theorem one (hι : IsRootIso ϕ ι) : KRel ϕ ι 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, ⊤, by simp, fun g _ => map_one g, fun g _ => map_one _,
    fun m hm α hα => ⟨ι α, hι.pow_eq_one hm hα, fun g _ => ?_⟩⟩
  rw [hι.map_div hm (by rw [← map_pow, hα, map_one]) hα, hι.map_smul hm hα]

-- In prime characteristic `p` and for `K₂'` separably closed, `x` and `y` have matching Kummer
-- classes if `x ^ p` and `y ^ p` do.
theorem proot [IsSepClosed K₂'] {p : ℕ} [hp : Fact p.Prime] [CharP K₁' p] [CharP K₂' p]
    (hι : IsRootIso ϕ ι) {x : K₁'} {y : K₂'} (h : KRel ϕ ι (x ^ p) (y ^ p)) : KRel ϕ ι x y := by
  obtain ⟨hx, hy, U, hU, hUx, hUy, hK⟩ := h
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0, zero_pow hp.out.ne_zero])
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0, zero_pow hp.out.ne_zero])
  have hUx' : ∀ g ∈ U, g x = x := fun g hg =>
    frobenius_inj K₁' p (by simpa only [frobenius_def, map_pow] using hUx g hg)
  refine ⟨hx0, hy0, U, hU, hUx', fun g hg => frobenius_inj K₂' p
    (by simpa only [frobenius_def, map_pow] using hUy g hg), fun m hm α hα => ?_⟩
  have hdvd : ¬ p ∣ m := fun hd => hm ((CharP.cast_eq_zero_iff K₁' p m).mpr hd)
  have hm2 : (m : K₂') ≠ 0 := fun h0 => hdvd ((CharP.cast_eq_zero_iff K₂' p m).mp h0)
  have : NeZero (m : K₂') := ⟨hm2⟩
  have hcop : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hdvd
  obtain ⟨β₁, hβ₁, hβ₁U⟩ := hK m hm (α ^ p) (by rw [← pow_mul, mul_comm, pow_mul, hα])
  obtain ⟨β₀, hβ₀⟩ := IsSepClosed.exists_pow_nat_eq y m
  have hβ₀0 : β₀ ≠ 0 := ne_zero_pow (fun he => hm2 (by rw [he, Nat.cast_zero])) (hβ₀.trans_ne hy0)
  set ξ := β₁ / β₀ ^ p with hξdef
  have hξ : ξ ^ m = 1 := by
    rw [div_pow, hβ₁, ← pow_mul, mul_comm, pow_mul, hβ₀, div_self hy]
  have : NeZero m := ⟨by rintro rfl; simp at hm⟩
  set k := ((p : ZMod m)⁻¹).val
  have hk : p * k ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
      ZMod.coe_mul_inv_eq_one p hcop, Nat.cast_one]
  have hβp : (β₀ * ξ ^ k) ^ p = β₁ := by
    rw [mul_pow, ← pow_mul, mul_comm k p, pow_eq_pow_of_modEq hk hξ, pow_one, hξdef,
      mul_div_cancel₀ _ (pow_ne_zero _ hβ₀0)]
  refine ⟨β₀ * ξ ^ k, ?_, fun g hg => ?_⟩
  · rw [mul_pow, hβ₀, ← pow_mul, mul_comm k m, pow_mul, hξ, one_pow, mul_one]
  have hr := root_pow_eq_one hx0 hα (hUx' g hg)
  have e1 : ι (g α / α) ^ p = ι (g (α ^ p) / α ^ p) := by
    rw [← hι.map_pow hm hr p, div_pow, map_pow]
  have e2 : (ϕ g (β₀ * ξ ^ k) / (β₀ * ξ ^ k)) ^ p = ϕ g β₁ / β₁ := by
    rw [div_pow, ← map_pow, hβp]
  apply frobenius_inj K₂' p
  rw [frobenius_def, frobenius_def, e1, e2]
  exact hβ₁U g hg

-- Matching Kummer classes are compatible with the Galois actions.
theorem smul (hι : IsRootIso ϕ ι) {x : K₁'} {y : K₂'} (h : KRel ϕ ι x y) (g : Gal(K₁'/K₁)) :
    KRel ϕ ι (g x) (ϕ g y) := by
  obtain ⟨hx, hy, U, hU, hUx, hUy, hK⟩ := h
  let U' : Subgroup Gal(K₁'/K₁) := U.comap (MulAut.conj g⁻¹).toMonoidHom
  have hmem : ∀ h, h ∈ U' ↔ g⁻¹ * h * g ∈ U := fun h => by
    simp [U']
  have hU' : IsOpen (U' : Set Gal(K₁'/K₁)) := by
    have e : (U' : Set Gal(K₁'/K₁)) = (fun h => g⁻¹ * h * g) ⁻¹' U := by
      ext h
      exact hmem h
    rw [e]
    exact hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hconj : ∀ h : Gal(K₁'/K₁), h * g = g * (g⁻¹ * h * g) := fun h => by group
  refine ⟨by simpa using hx, by simpa using hy, U', hU', fun h hh => ?_, fun h hh => ?_,
    fun m hm α' hα' => ?_⟩
  · have h1 := hUx _ ((hmem h).mp hh)
    rw [← AlgEquiv.mul_apply, hconj, AlgEquiv.mul_apply, h1]
  · have h1 := hUy _ ((hmem h).mp hh)
    rw [← AlgEquiv.mul_apply, ← map_mul, hconj, map_mul, AlgEquiv.mul_apply, h1]
  have hα : (g⁻¹ α') ^ m = x := by
    rw [← map_pow, hα', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  obtain ⟨β, hβ, hβU⟩ := hK m hm _ hα
  refine ⟨ϕ g β, by rw [← map_pow, hβ], fun h hh => ?_⟩
  set u := g⁻¹ * h * g
  have hu := (hmem h).mp hh
  have hα'' : α' = g (g⁻¹ α') := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e1 : h α' / α' = g (u (g⁻¹ α') / g⁻¹ α') := by
    conv_lhs => rw [hα'', ← AlgEquiv.mul_apply, hconj, AlgEquiv.mul_apply]
    rw [map_div₀]
  rw [e1, hι.map_smul hm (root_pow_eq_one hx hα (hUx u hu)), hβU u hu, map_div₀,
    ← AlgEquiv.mul_apply, ← map_mul, ← hconj, map_mul, AlgEquiv.mul_apply]

-- For `K₁'` separably closed, matching Kummer classes are compatible with powers.
theorem pow [IsSepClosed K₁'] (hι : IsRootIso ϕ ι) {x : K₁'} {y : K₂'} (h : KRel ϕ ι x y)
    (n : ℕ) : KRel ϕ ι (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using one hι
  | succ n ih => simpa [pow_succ] using mul hι ih h

-- Let `ϕ` be a homeomorphism, `K₂'` a separable closure of a global function field `K₂` and `K₁'`
-- separably closed, and let every `m` invertible in `K₂'` be invertible in `K₁'`. An element of
-- `K₁'` has at most one partner in `K₂'` with matching Kummer classes.
theorem uniq (F₂ : Type*) [Field F₂] [Finite F₂] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₂ K₂] [IsSepClosure K₂ K₂'] [IsSepClosed K₁'] (he : IsHomeomorph ϕ)
    (hm12 : ∀ m : ℕ, (m : K₂') ≠ 0 → (m : K₁') ≠ 0) {x : K₁'} {y y' : K₂'}
    (h : KRel ϕ ι x y) (h' : KRel ϕ ι x y') : y = y' := by
  obtain ⟨hx, hy, U, hU, hUx, hUy, hK⟩ := h
  obtain ⟨-, hy', U', hU', hUx', hUy', hK'⟩ := h'
  let V := (U ⊓ U').map ϕ.toMonoidHom
  have hV : IsOpen (V : Set Gal(K₂'/K₂)) := by
    rw [Subgroup.coe_map]
    exact he.isOpenMap _ (hU.inter hU')
  have hmemV : ∀ h ∈ V, ∃ g ∈ U ⊓ U', ϕ g = h := fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
    exact ⟨g, hg, rfl⟩
  have key := eq_one_of_forall_exists_pow F₂ hV (div_ne_zero hy hy') (fun h hh => by
      obtain ⟨g, hg, rfl⟩ := hmemV h hh
      rw [map_div₀, hUy g hg.1, hUy' g hg.2]) (fun m hm => by
      have hm1 := hm12 m hm
      have : NeZero (m : K₁') := ⟨hm1⟩
      obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq x m
      obtain ⟨β, hβ, hβU⟩ := hK m hm1 α hα
      obtain ⟨β', hβ', hβU'⟩ := hK' m hm1 α hα
      have hβ0 : β ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hβ.trans_ne hy)
      have hβ0' : β' ≠ 0 :=
        ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hβ'.trans_ne hy')
      refine ⟨β / β', by rw [div_pow, hβ, hβ'], fun h hh => ?_⟩
      obtain ⟨g, hg, rfl⟩ := hmemV h hh
      have e := (hβU g hg.1).symm.trans (hβU' g hg.2)
      rw [div_eq_div_iff hβ0 hβ0'] at e
      have hgβ' : ϕ g β' ≠ 0 := (map_ne_zero _).mpr hβ0'
      rw [map_div₀, div_eq_div_iff hgβ' hβ0']
      linear_combination e)
  exact (div_eq_one_iff_eq hy').mp key

-- For a separable closure `K₁'` of a global function field `K₁` and an identification `ι` of the
-- roots of unity, an element of `K₂'` is the partner of at most one element of `K₁'`.
theorem inj (F₁ : Type*) [Field F₁] [Finite F₁] [Algebra (RatFunc F₁) K₁]
    [FunctionField F₁ K₁] [IsSepClosure K₁ K₁'] (hι : IsRootIso ϕ ι) {x x' : K₁'} {y : K₂'}
    (h : KRel ϕ ι x y) (h' : KRel ϕ ι x' y) : x = x' := by
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  obtain ⟨hx, hy, U, hU, hUx, hUy, hK⟩ := h
  obtain ⟨hx', -, U', hU', hUx', hUy', hK'⟩ := h'
  have key := eq_one_of_forall_exists_pow F₁ (U := U ⊓ U') (hU.inter hU') (div_ne_zero hx hx')
    (fun g hg => by rw [map_div₀, hUx g hg.1, hUx' g hg.2]) (fun m hm => by
      have : NeZero (m : K₁') := ⟨hm⟩
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      obtain ⟨α, hα⟩ := IsSepClosed.exists_pow_nat_eq x m
      obtain ⟨α', hα'⟩ := IsSepClosed.exists_pow_nat_eq x' m
      obtain ⟨β, hβ, hβU⟩ := hK m hm α hα
      obtain ⟨β', hβ', hβU'⟩ := hK' m hm α' hα'
      have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow hm0] at hβ; exact hy hβ.symm
      have hβ0' : β' ≠ 0 := by rintro rfl; rw [zero_pow hm0] at hβ'; exact hy hβ'.symm
      have hξ : (β' / β) ^ m = 1 := by rw [div_pow, hβ, hβ', div_self hy]
      obtain ⟨ζ, hζ, hιζ⟩ := hι.surjective hm hξ
      have hα0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα.trans_ne hx)
      have hα0' := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα'.trans_ne hx')
      have hζ0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hζ.trans_ne one_ne_zero)
      refine ⟨α * ζ / α', by rw [div_pow, mul_pow, hα, hζ, hα', mul_one], fun g hg => ?_⟩
      have r1 := root_pow_eq_one hx hα (hUx g hg.1)
      have r3 := root_pow_eq_one hx' hα' (hUx' g hg.2)
      have r2 : (g ζ / ζ) ^ m = 1 := by rw [div_pow, ← map_pow, hζ, map_one, div_one]
      have hr12 : (g α / α * (g ζ / ζ)) ^ m = 1 := by rw [mul_pow, r1, r2, one_mul]
      have hgβ : ϕ g β ≠ 0 := (map_ne_zero _).mpr hβ0
      have e : g α / α * (g ζ / ζ) = g α' / α' := by
        apply hι.injective hm hr12 r3
        rw [hι.map_mul hm r1 r2, hι.map_div hm (by rw [← map_pow, hζ, map_one]) hζ,
          hι.map_smul hm hζ, hβU g hg.1, hβU' g hg.2, hιζ, map_div₀]
        field_simp
      have hgα' : g α' ≠ 0 := (map_ne_zero g).mpr hα0'
      rw [map_div₀, map_mul, div_eq_div_iff hgα' hα0']
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hα0 hζ0) hα0'] at e
      linear_combination e)
  exact (div_eq_one_iff_eq hx').mp key

end KRel

/-- Valuation compatibility: if `KRel ϕ ι x y` and `ϕ` maps the decomposition group of `A ≠ ⊤` onto
that of `B ≠ ⊤`, then `x ∈ A` exactly when `y ∈ B`, and `x` lies in the maximal ideal of `A` exactly
when `y` lies in that of `B`. -/
def IsValCompat (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (ι : K₁' → K₂') : Prop :=
  ∀ x y, KRel ϕ ι x y → ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
    (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
    (x ∈ A ↔ y ∈ B) ∧ (x ∈ A.nonunits ↔ y ∈ B.nonunits)

/-- Residue compatibility: if `KRel ϕ ι x y`, `ϕ` maps the decomposition group of `A ≠ ⊤` onto that
of `B ≠ ⊤`, and `ζ ^ m = 1` with `m` invertible in `K₁'`, then `y - ι ζ` lies in the maximal ideal
of `B` whenever `x - ζ` lies in that of `A`. -/
def IsResCompat (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (ι : K₁' → K₂') : Prop :=
  ∀ x y, KRel ϕ ι x y → ∀ (A : ValuationSubring K₁') (B : ValuationSubring K₂'), A ≠ ⊤ → B ≠ ⊤ →
    (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂ →
    ∀ {m : ℕ} {ζ : K₁'}, (m : K₁') ≠ 0 → ζ ^ m = 1 → x - ζ ∈ A.nonunits → y - ι ζ ∈ B.nonunits

-- Let `ϕ` be a homeomorphism, `ι` an identification of the roots of unity and `K₂'/K₂` Galois. Let
-- `m` be invertible in `K₁'` and `α`, integral over `K₁`, have `α ^ m = x` with `x ≠ 0` fixed by an
-- open subgroup `U`. Some `β ≠ 0` has `β ^ m` fixed by `ϕ U` and `ι (g α / α) = ϕ g β / β` for
-- every `g ∈ U`.
theorem exists_partner_of_pow [IsGalois K₂ K₂'] {ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)}
    (he : IsHomeomorph ϕ) {ι : K₁' → K₂'} (hι : IsRootIso ϕ ι) {U : Subgroup Gal(K₁'/K₁)}
    (hU : IsOpen (U : Set Gal(K₁'/K₁))) {x : K₁'} (hx : x ≠ 0) (hUx : ∀ g ∈ U, g x = x)
    {m : ℕ} (hm : (m : K₁') ≠ 0) {α : K₁'} (hα : α ^ m = x) (hαi : IsIntegral K₁ α) :
    ∃ β : K₂', β ≠ 0 ∧ (∀ h ∈ U.map ϕ.toMonoidHom, h (β ^ m) = β ^ m) ∧
      ∀ g ∈ U, ι (g α / α) = ϕ g β / β := by
  classical
  let c : Gal(K₂'/K₂) → K₂' := fun h => ι (ϕ.symm h α / α)
  have hroot : ∀ g ∈ U, (g α / α) ^ m = 1 := fun g hg => KRel.root_pow_eq_one hx hα (hUx g hg)
  have hmemU : ∀ h ∈ U.map ϕ.toMonoidHom, ϕ.symm h ∈ U := fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
    simpa using hg
  have hUo : IsOpen ((U.map ϕ.toMonoidHom : Subgroup Gal(K₂'/K₂)) : Set Gal(K₂'/K₂)) := by
    rw [Subgroup.coe_map]
    exact he.isOpenMap _ hU
  have hc0 : ∀ h ∈ U.map ϕ.toMonoidHom, c h ≠ 0 := fun h hh h0 => by
    have := hι.pow_eq_one hm (hroot _ (hmemU h hh))
    rw [show ι (ϕ.symm h α / α) = c h from rfl, h0, zero_pow] at this
    · exact zero_ne_one this
    · rintro rfl
      simp at hm
  have hcoc : ∀ h ∈ U.map ϕ.toMonoidHom, ∀ h' ∈ U.map ϕ.toMonoidHom,
      c (h * h') = c h * h (c h') := by
    intro h hh h' hh'
    have hg := hmemU h hh
    have hg' := hmemU h' hh'
    have hα0 : α ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα.trans_ne hx)
    have e : ϕ.symm (h * h') α / α = ϕ.symm h (ϕ.symm h' α / α) * (ϕ.symm h α / α) := by
      rw [map_mul, AlgEquiv.mul_apply, map_div₀]
      have : ϕ.symm h α ≠ 0 := (map_ne_zero _).mpr hα0
      field_simp
    have hr' : (ϕ.symm h (ϕ.symm h' α / α)) ^ m = 1 := by
      rw [← map_pow, hroot _ hg', map_one]
    change ι (ϕ.symm (h * h') α / α) = ι (ϕ.symm h α / α) * h (ι (ϕ.symm h' α / α))
    rw [e, hι.map_mul hm hr' (hroot _ hg), hι.map_smul hm (hroot _ hg'), mul_comm]
    simp
  let V : Subgroup Gal(K₂'/K₂) := (IntermediateField.adjoin K₁ {α}).fixingSubgroup.map
    ϕ.toMonoidHom
  have hVo : IsOpen (V : Set Gal(K₂'/K₂)) := by
    have := IntermediateField.adjoin.finiteDimensional hαi
    rw [Subgroup.coe_map]
    exact he.isOpenMap _ (IntermediateField.adjoin K₁ {α}).fixingSubgroup_isOpen
  have hcV : ∀ h ∈ V, c h = 1 := fun h hh => by
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hh
    have hgα : g α = α := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg α
      (IntermediateField.mem_adjoin_simple_self K₁ α)
    have hα0 : α ≠ 0 := ne_zero_pow (fun he => hm (by rw [he, Nat.cast_zero])) (hα.trans_ne hx)
    change ι (ϕ.symm (ϕ g) α / α) = 1
    rw [MulEquiv.symm_apply_apply, hgα, div_self hα0, hι.map_one]
  obtain ⟨β, hβ0, hβ⟩ := exists_eq_smul_div hUo c hc0 hcoc hVo hcV
  refine ⟨β, hβ0, fun h hh => ?_, fun g hg => ?_⟩
  · have h1 := hβ h hh
    have h2 : h β = c h * β := by rw [h1, div_mul_cancel₀ _ hβ0]
    rw [map_pow, h2, mul_pow, hι.pow_eq_one hm (hroot _ (hmemU h hh)), one_mul]
  · have := hβ (ϕ g) (Subgroup.mem_map_of_mem _ hg)
    simpa [c] using this

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
