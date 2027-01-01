/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.RigidValuation
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.WildInertia
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.ProEll

/-!
# A valuation ring on the fixed field of a subgroup of local type

For a prime `ℓ > 3` invertible in the field, the fixed field of a closed subgroup of local type
of an absolute Galois group carries a nontrivial valuation subring `A` such that `1 + x` is an
`ℓ`-th power for every nonzero `x` of the maximal ideal of `A`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

section PowClass

variable (ℓ : ℕ) (E : Type*) [Field E]

open scoped Classical in
-- The class of `x` modulo `ℓ`-th powers (`1` for `x = 0`).
private noncomputable def powClass : E → Eˣ ⧸ (powMonoidHom ℓ : Eˣ →* Eˣ).range := fun x =>
  if hx : x = 0 then 1 else QuotientGroup.mk (Units.mk0 x hx)

variable {ℓ E}

private theorem powClass_of_ne_zero {x : E} (hx : x ≠ 0) :
    powClass ℓ E x = QuotientGroup.mk (Units.mk0 x hx) := by
  simp [powClass, hx]

private theorem powClass_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    powClass ℓ E (x * y) = powClass ℓ E x * powClass ℓ E y := by
  rw [powClass_of_ne_zero (mul_ne_zero hx hy), powClass_of_ne_zero hx, powClass_of_ne_zero hy,
    ← QuotientGroup.mk_mul, Units.mk0_mul]

private theorem powClass_pow {x : E} (hx : x ≠ 0) (n : ℕ) :
    powClass ℓ E (x ^ n) = powClass ℓ E x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, powClass_of_ne_zero one_ne_zero,
      show Units.mk0 (1 : E) one_ne_zero = 1 from Units.ext rfl, QuotientGroup.mk_one]
  | succ n ih => rw [pow_succ, powClass_mul (pow_ne_zero _ hx) hx, ih, pow_succ]

private theorem powClass_eq_one_iff (hℓ : ℓ ≠ 0) {x : E} (hx : x ≠ 0) :
    powClass ℓ E x = 1 ↔ ∃ y : E, y ^ ℓ = x := by
  rw [powClass_of_ne_zero hx, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, by simpa using congrArg Units.val hv⟩
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := fun h0 => hx (by rw [h0, zero_pow hℓ])
    exact ⟨Units.mk0 y hy, Units.ext (by simp)⟩

private theorem isRigidClassMap_powClass_of {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hrigid : ∀ x : E, x ≠ 0 → powClass ℓ E x ≠ 1 → ∃ i : ℕ, ∃ h : E, 1 + x = (-x) ^ i * h ^ ℓ) :
    IsRigidClassMap (powClass ℓ E) ℓ := by
  have hodd : Odd ℓ := (Fact.out : ℓ.Prime).odd_of_ne_two hℓ2
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  have hneg : powClass ℓ E (-1) = 1 :=
    (powClass_eq_one_iff hℓ0 (neg_ne_zero.mpr one_ne_zero)).mpr ⟨-1, hodd.neg_one_pow⟩
  have hnegx : ∀ x : E, x ≠ 0 → powClass ℓ E (-x) = powClass ℓ E x := fun x hx => by
    rw [neg_eq_neg_one_mul, powClass_mul (neg_ne_zero.mpr one_ne_zero) hx, hneg]
    exact one_mul (powClass ℓ E x)
  refine ⟨fun x y hx hy => powClass_mul hx hy, hneg, fun v => ?_, fun x hx0 hcx => ?_⟩
  · induction v using QuotientGroup.induction_on with
    | H u => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨u, rfl⟩
  · obtain ⟨i, h, he⟩ := hrigid x hx0 hcx
    have h1x : 1 + x ≠ 0 := by
      intro h0
      apply hcx
      rw [show x = -1 by linear_combination h0]
      exact hneg
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓ0, mul_zero] at he
      exact h1x he
    refine ⟨i, ?_⟩
    rw [he, powClass_mul (pow_ne_zero _ (neg_ne_zero.mpr hx0)) (pow_ne_zero _ hh0),
      powClass_pow (neg_ne_zero.mpr hx0), powClass_pow hh0, hnegx x hx0]
    have : powClass ℓ E h ^ ℓ = 1 := by
      rw [← powClass_pow hh0, powClass_eq_one_iff hℓ0 (pow_ne_zero _ hh0)]; exact ⟨h, rfl⟩
    rw [this]
    exact mul_one (powClass ℓ E x ^ i)

end PowClass

section Fixed

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

open IntermediateField

omit [IsSepClosure K K'] in
private theorem fixed_of_pow_eq_one {ℓ : ℕ} [NeZero ℓ] {T : Subgroup Gal(K'/K)} {ζ : K'}
    (hζ : IsPrimitiveRoot ζ ℓ)
    (hTζ : ∀ t ∈ T, t ζ = ζ) {η : K'} (hη : η ^ ℓ = 1) : ∀ t ∈ T, t η = η := by
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  intro t ht
  rw [map_pow, hTζ t ht]

-- Let `ℓ` be a prime invertible in `K'`, `T` a closed subgroup fixing a primitive `ℓ`-th root of
-- unity, `ψ : T → ℤ/ℓ` a homomorphism with open kernel and `ψ g ≠ 1`. Some `α ≠ 0` has `α ^ ℓ`
-- fixed by `T`, is fixed by the kernel of `ψ`, and is multiplied by a nontrivial `ℓ`-th root of
-- unity under `g`.
theorem exists_kummer_generator {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : (ℓ : K') ≠ 0)
    (T : Subgroup Gal(K'/K)) (hTc : IsClosed (T : Set Gal(K'/K))) {ζ : K'}
    (hζ : IsPrimitiveRoot ζ ℓ) (hTζ : ∀ t ∈ T, t ζ = ζ) (ψ : T →* Multiplicative (ZMod ℓ))
    (hψ : IsOpen (ψ.ker : Set T)) {g : T} (hg : ψ g ≠ 1) :
    ∃ α : K', α ≠ 0 ∧ (∀ t ∈ T, t (α ^ ℓ) = α ^ ℓ) ∧
      (∀ t : T, ψ t = 1 → (t : Gal(K'/K)) α = α) ∧
      ∃ η : K', η ^ ℓ = 1 ∧ η ≠ 1 ∧ (g : Gal(K'/K)) α = η * α := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  set H : Subgroup Gal(K'/K) := ψ.ker.map T.subtype with hHdef
  have hHc : IsClosed (H : Set Gal(K'/K)) := by
    have hkc : IsClosed (ψ.ker : Set T) := Subgroup.isClosed_of_isOpen _ hψ
    rw [hHdef, Subgroup.coe_map]
    exact hTc.isClosedEmbedding_subtypeVal.isClosedMap _ hkc
  obtain ⟨e, heH, hge⟩ : ∃ e : K', (∀ k ∈ H, k e = e) ∧ (g : Gal(K'/K)) e ≠ e := by
    by_contra hno
    push Not at hno
    have hg' : (g : Gal(K'/K)) ∈ H := by
      have := InfiniteGalois.fixingSubgroup_fixedField (k := K) (K := K') ⟨H, hHc⟩
      change (g : Gal(K'/K)) ∈ (⟨H, hHc⟩ : ClosedSubgroup Gal(K'/K)).1
      rw [← this, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hno x fun k hk => (IntermediateField.mem_fixedField_iff _ _).mp hx k hk
    obtain ⟨k, hk, hkg⟩ := Subgroup.mem_map.mp hg'
    apply hg
    rw [← (Subtype.ext hkg : k = g)]
    exact hk
  have hψℓ : ∀ t : T, ψ t ^ ℓ = 1 := fun t => by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hgℓ : ((g : Gal(K'/K)) ^ ℓ) e = e :=
    heH _ ⟨g ^ ℓ, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]; exact hψℓ g, by simp⟩
  obtain ⟨α, hα0, ⟨η, hηℓ, hη1, hgα⟩, hfix⟩ :=
    exists_resolvent hℓ.one_lt hℓK hζ (hTζ g g.2) hgℓ hge
  have hkerfix : ∀ t : T, ψ t = 1 → (t : Gal(K'/K)) α = α := by
    intro t ht
    refine hfix _ (hTζ t t.2) fun i => ?_
    have hm : ((g ^ i)⁻¹ * t * g ^ i : T) ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, ht, mul_one, map_inv, inv_mul_cancel]
    have h1 := heH _ ⟨_, hm, rfl⟩
    have e1 : (t : Gal(K'/K)) = (g : Gal(K'/K)) ^ i *
        (((g ^ i)⁻¹ * t * g ^ i : T) : Gal(K'/K)) * ((g : Gal(K'/K)) ^ i)⁻¹ := by
      push_cast; group
    rw [e1, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply ((g : Gal(K'/K)) ^ i)⁻¹, inv_mul_cancel,
      AlgEquiv.one_apply, AlgEquiv.mul_apply]
    simp only [Subgroup.coe_subtype] at h1
    rw [h1]
  refine ⟨α, hα0, fun t ht => ?_, hkerfix, η, hηℓ, hη1, hgα⟩
  have hηT := fixed_of_pow_eq_one hζ hTζ hηℓ
  have hgn : ∀ n : ℕ, ((g : Gal(K'/K)) ^ n) α = η ^ n * α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hηT g g.2, hgα]; ring
  set n := (Multiplicative.toAdd (ψ ⟨t, ht⟩) / Multiplicative.toAdd (ψ g)).val
  have hc : Multiplicative.toAdd (ψ g) ≠ 0 := fun h0 => hg (Multiplicative.toAdd.injective h0)
  have hk : ψ ((g ^ n)⁻¹ * ⟨t, ht⟩) = 1 := by
    rw [map_mul, map_inv, map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_zmod_val,
      div_mul_cancel₀ _ hc, neg_add_cancel]
  have hkα := hkerfix _ hk
  have ht' : t = (g : Gal(K'/K)) ^ n * (((g ^ n)⁻¹ * ⟨t, ht⟩ : T) : Gal(K'/K)) := by
    push_cast; group
  rw [ht', AlgEquiv.mul_apply, map_pow, hkα, map_pow, hgn, mul_pow, ← pow_mul, mul_comm n ℓ,
    pow_mul, hηℓ, one_pow, one_mul]

private theorem eq_zero_of_pow_val_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {η : K'} (hηℓ : η ^ ℓ = 1)
    (hη1 : η ≠ 1)
    {m : ZMod ℓ} (hm : η ^ m.val = 1) : m = 0 := by
  have ho : orderOf η = ℓ := orderOf_eq_prime hηℓ hη1
  have hd : orderOf η ∣ m.val := orderOf_dvd_of_pow_eq_one hm
  rw [ho] at hd
  exact (ZMod.val_eq_zero m).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt m))

-- For a prime `ℓ > 3` invertible in `K'`, the fixed field of a closed subgroup of local type has a
-- valuation subring `A ≠ ⊤` such that `1 + x` is an `ℓ`-th power for every nonzero `x` of its
-- maximal ideal.
theorem exists_valuationSubring_fixedField {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3)
    (hℓK : (ℓ : K') ≠ 0) (T : Subgroup Gal(K'/K)) (hTc : IsClosed (T : Set Gal(K'/K)))
    (hT : IsLocalType ℓ T) :
    ∃ A : ValuationSubring (fixedField T), A ≠ ⊤ ∧
      ∀ x : fixedField T, x⁻¹ ∉ A → ∃ y : fixedField T, y ^ ℓ = 1 + x := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have : Algebra.IsAlgebraic K K' := Algebra.IsSeparable.isAlgebraic K K'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  have hTζ : ∀ t ∈ T, t ζ = ζ := fun t ht => apply_eq_self_of_isProPowElement hℓ
    ((hT.proPow ⟨t, ht⟩).map T.subtype continuous_subtype_val) hζ
  set E := fixedField T
  have hmem : ∀ y : K', (∀ t ∈ T, t y = y) → y ∈ E := fun y hy =>
    (IntermediateField.mem_fixedField_iff _ _).mpr hy
  have hfix : ∀ x : E, ∀ t ∈ T, t (x : K') = x := fun x =>
    (IntermediateField.mem_fixedField_iff _ _).mp x.2
  have hodd : Odd ℓ := hℓ.odd_of_ne_two hℓ2
  -- rigidity
  have hc : IsRigidClassMap (powClass ℓ E) ℓ := by
    refine isRigidClassMap_powClass_of hℓ2 fun x hx0 hcx => ?_
    have hnot : ∀ y : K', (∀ t ∈ T, t y = y) → y ^ ℓ ≠ -(x : K') := by
      intro y hy hyx
      apply hcx
      rw [powClass_eq_one_iff hℓ.ne_zero hx0]
      refine ⟨⟨-y, hmem _ fun t ht => by rw [map_neg, hy t ht]⟩, Subtype.ext ?_⟩
      push_cast
      rw [hodd.neg_pow, hyx, neg_neg]
    obtain ⟨i, h, hh, he⟩ := exists_one_sub_eq_mul_pow_of_isTransferRigid hℓ hℓK T
      hT.transferRigid hζ hTζ (fun t ht => by rw [map_neg, hfix x t ht]) hnot
    refine ⟨i, ⟨h, hmem h hh⟩, Subtype.ext ?_⟩
    push_cast
    rw [← he]
    ring
  -- two independent classes
  obtain ⟨χ, hχo, hχs⟩ := hT.twoChars
  let χ₁ : T →* Multiplicative (ZMod ℓ) :=
    (AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod ℓ) (ZMod ℓ))).comp χ
  let χ₂ : T →* Multiplicative (ZMod ℓ) :=
    (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod ℓ) (ZMod ℓ))).comp χ
  have hχ₁o : IsOpen (χ₁.ker : Set T) :=
    Subgroup.isOpen_mono (fun t ht => by simp [χ₁, MonoidHom.mem_ker.mp ht]) hχo
  have hχ₂o : IsOpen (χ₂.ker : Set T) :=
    Subgroup.isOpen_mono (fun t ht => by simp [χ₂, MonoidHom.mem_ker.mp ht]) hχo
  obtain ⟨g₁, hg₁⟩ := hχs (Multiplicative.ofAdd ((1 : ZMod ℓ), (0 : ZMod ℓ)))
  obtain ⟨g₂, hg₂⟩ := hχs (Multiplicative.ofAdd ((0 : ZMod ℓ), (1 : ZMod ℓ)))
  have h11 : χ₁ g₁ ≠ 1 := by
    simp only [χ₁, MonoidHom.coe_comp, Function.comp_apply, hg₁]
    change Multiplicative.ofAdd (1 : ZMod ℓ) ≠ 1
    intro h0
    exact one_ne_zero (Multiplicative.ofAdd.injective h0)
  have h22 : χ₂ g₂ ≠ 1 := by
    simp only [χ₂, MonoidHom.coe_comp, Function.comp_apply, hg₂]
    change Multiplicative.ofAdd (1 : ZMod ℓ) ≠ 1
    intro h0
    exact one_ne_zero (Multiplicative.ofAdd.injective h0)
  have h21 : χ₂ g₁ = 1 := by simp [χ₂, hg₁]
  have h12 : χ₁ g₂ = 1 := by simp [χ₁, hg₂]
  obtain ⟨α₁, hα₁0, hα₁T, hα₁k, η₁, hη₁ℓ, hη₁1, hgα₁⟩ :=
    exists_kummer_generator hℓ hℓK T hTc hζ hTζ χ₁ hχ₁o h11
  obtain ⟨α₂, hα₂0, hα₂T, hα₂k, η₂, hη₂ℓ, hη₂1, hgα₂⟩ :=
    exists_kummer_generator hℓ hℓK T hTc hζ hTζ χ₂ hχ₂o h22
  set x₁ : E := ⟨α₁ ^ ℓ, hmem _ hα₁T⟩
  set x₂ : E := ⟨α₂ ^ ℓ, hmem _ hα₂T⟩
  have hx₁ : x₁ ≠ 0 := fun h0 => pow_ne_zero ℓ hα₁0 (congrArg Subtype.val h0)
  have hx₂ : x₂ ≠ 0 := fun h0 => pow_ne_zero ℓ hα₂0 (congrArg Subtype.val h0)
  have hind : IndepMod ℓ (powClass ℓ E x₁) (powClass ℓ E x₂) := by
    intro m n hmn
    rw [← powClass_pow hx₁, ← powClass_pow hx₂,
      ← powClass_mul (pow_ne_zero _ hx₁) (pow_ne_zero _ hx₂),
      powClass_eq_one_iff hℓ.ne_zero (mul_ne_zero (pow_ne_zero _ hx₁) (pow_ne_zero _ hx₂))]
      at hmn
    obtain ⟨y, hy⟩ := hmn
    have hy0 : (y : K') ≠ 0 := by
      intro h0
      have := congrArg Subtype.val hy
      push_cast at this
      rw [h0, zero_pow hℓ.ne_zero] at this
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hα₁0)) (pow_ne_zero _ (pow_ne_zero _ hα₂0))
        this.symm
    set β := α₁ ^ m.val * α₂ ^ n.val / (y : K')
    have hβ0 : β ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hα₁0) (pow_ne_zero _ hα₂0)) hy0
    have hβℓ : β ^ ℓ = 1 := by
      have := congrArg Subtype.val hy
      push_cast at this
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m.val ℓ, mul_comm n.val ℓ, pow_mul,
        pow_mul, ← this, div_self (pow_ne_zero _ hy0)]
    have hβT := fixed_of_pow_eq_one hζ hTζ hβℓ
    have hyT := hfix y
    refine ⟨eq_zero_of_pow_val_eq_one hη₁ℓ hη₁1 (m := m) ?_,
      eq_zero_of_pow_val_eq_one hη₂ℓ hη₂1 (m := n) ?_⟩
    · have key := hβT g₁ g₁.2
      simp only [β, map_div₀, map_mul, map_pow, hgα₁, hα₂k g₁ h21, hyT g₁ g₁.2] at key
      apply mul_right_cancel₀ hβ0
      rw [one_mul]
      refine Eq.trans ?_ key
      simp only [β]
      ring
    · have key := hβT g₂ g₂.2
      simp only [β, map_div₀, map_mul, map_pow, hgα₂, hα₁k g₂ h12, hyT g₂ g₂.2] at key
      apply mul_right_cancel₀ hβ0
      rw [one_mul]
      refine Eq.trans ?_ key
      simp only [β]
      ring
  obtain ⟨A, hA, hA1⟩ := exists_valuationSubring_of_isRigidClassMap hc hℓ2 hℓ3 hx₁ hx₂ hind
  refine ⟨A, hA, fun x hxi => ?_⟩
  have h1x : 1 + x ≠ 0 := by
    intro h0
    apply hxi
    rw [show x = -1 by linear_combination h0, inv_neg, inv_one]
    exact A.neg_mem _ A.one_mem
  exact (powClass_eq_one_iff hℓ.ne_zero h1x).mp (hA1 x hxi)

end Fixed

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
