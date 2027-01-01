/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalType
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Gluing

/-!
# Tame characters and local cyclotomic matching

Let `K` be a global function field with separable closure `K'`, `A` a nontrivial valuation subring
of `K'` and `m` a natural number invertible in `K`. Every homomorphism with open kernel from the
inertia group of `A` to the `m`-th roots of unity is a power of the tame character `t ↦ t ϖ / ϖ`,
for any `m`-th root `ϖ` of a uniformizer of `A ∩ K`. Consequently, if a topological isomorphism `ϕ`
of the absolute Galois groups of two global function fields maps the decomposition group and the
inertia group of `A` onto those of a nontrivial valuation subring `B`, then `h` and `ϕ h` raise the
primitive `m`-th roots of unity to the same power, for every `h` in the decomposition group of `A`
and every `m` invertible in both fields.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

-- The inertia group of a nontrivial valuation subring is closed.
private theorem isClosed_inertiaSubgroupIn (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) :
    IsClosed (A.inertiaSubgroupIn K : Set Gal(K'/K)) := by
  have heq : (A.inertiaSubgroupIn K : Set Gal(K'/K)) =
      (A.decompositionSubgroup K : Set Gal(K'/K)) ∩
        ⋂ (ω : K') (_ : {n : ℕ // n ≠ 0 ∧ (n : K') ∉ A.nonunits ∧ ω ^ n = 1}),
          {g : Gal(K'/K) | g ω ∈ ({ω} : Set K')} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      SetLike.mem_coe]
    constructor
    · intro hg
      have hgD := Subgroup.map_subtype_le _ hg
      exact ⟨hgD, fun ω n =>
        ((mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hgD).mp hg) ω n.1 n.2.1
          n.2.2.1 n.2.2.2⟩
    · rintro ⟨hgD, h⟩
      exact (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hgD).mpr
        fun ω n hn hnA hω => h ω ⟨n, hn, hnA, hω⟩
  rw [heq]
  exact (isClosed_decompositionSubgroup A).inter
    (isClosed_iInter fun ω => isClosed_iInter fun _ => isClosed_setOf_apply_mem ω {ω})

omit [IsSepClosure K K'] in
-- For an extension `K` of the rational function field over a finite field, a natural number nonzero
-- in `K'` is a unit of every valuation subring of `K'`.
theorem natCast_not_mem_nonunits_of_ne_zero (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] (A : ValuationSubring K') {m : ℕ}
    (hm : (m : K') ≠ 0) : (m : K') ∉ A.nonunits := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  exact natCast_not_mem_nonunits A hp fun hd => hm ((CharP.cast_eq_zero_iff K' p m).mpr hd)

-- For a global function field `K`, the restriction to `K` of a nontrivial valuation subring of `K'`
-- has a uniformizer.
theorem exists_irreducible_comap (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) :
    ∃ π₀ : A.comap (algebraMap K K'), Irreducible π₀ := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  have hBv : A.comap (algebraMap K K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  exact IsDiscreteValuationRing.exists_irreducible
    (placeOfValuationSubring (F := F) (A.comap (algebraMap K K')) hBv).toValuationSubring

section ZModChar

variable {L : Type*} [Field L] {S : Type*} [Group S] {ℓ : ℕ} [NeZero ℓ] {ζ : L}

private theorem zmodChar_invFun (hζ : IsPrimitiveRoot ζ ℓ) (ψ : S →* Lˣ) (hψ : ∀ s, ψ s ^ ℓ = 1)
    (s : S) : (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom
      (Function.invFun (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (ψ s : L)) = ψ s :=
  Function.invFun_eq (by
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (show ((ψ s : Lˣ) : L) ^ ℓ = 1 by
      rw [← Units.val_pow_eq_pow_val, hψ, Units.val_one])
    exact ⟨Multiplicative.ofAdd (i : ZMod ℓ), (AddChar.zmodChar_apply' hζ.pow_eq_one i).trans hi⟩)

-- A homomorphism to `Lˣ` with values in the `ℓ`-th roots of unity, read in `ZMod ℓ`.
private noncomputable def toZModChar (hζ : IsPrimitiveRoot ζ ℓ) (ψ : S →* Lˣ)
    (hψ : ∀ s, ψ s ^ ℓ = 1) :
    S →* Multiplicative (ZMod ℓ) where
  toFun s := Function.invFun (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (ψ s : L)
  map_one' := by
    apply zmodChar_injective hζ
    rw [zmodChar_invFun hζ ψ hψ, map_one, map_one, Units.val_one]
  map_mul' a b := by
    apply zmodChar_injective hζ
    rw [map_mul (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom, zmodChar_invFun hζ ψ hψ,
      zmodChar_invFun hζ ψ hψ, zmodChar_invFun hζ ψ hψ, map_mul ψ, Units.val_mul]

private theorem zmodChar_toZModChar (hζ : IsPrimitiveRoot ζ ℓ) (ψ : S →* Lˣ)
    (hψ : ∀ s, ψ s ^ ℓ = 1) (s : S) :
    (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (toZModChar hζ ψ hψ s) = ψ s :=
  zmodChar_invFun hζ ψ hψ s

private theorem toZModChar_eq_one_iff (hζ : IsPrimitiveRoot ζ ℓ) (ψ : S →* Lˣ)
    (hψ : ∀ s, ψ s ^ ℓ = 1)
    (s : S) : toZModChar hζ ψ hψ s = 1 ↔ ψ s = 1 := by
  constructor
  · intro h
    apply Units.ext
    rw [← zmodChar_toZModChar hζ ψ hψ, h, map_one, Units.val_one]
  · intro h
    apply zmodChar_injective hζ
    rw [zmodChar_toZModChar, h, map_one, Units.val_one]

end ZModChar

section TameCharacter

-- The kernel of a tame character is open.
private theorem isOpen_ker_tameRatio (A : ValuationSubring K') {ϖ : K'} (hϖ0 : ϖ ≠ 0) {m : ℕ}
    (hm : m ≠ 0) (hmA : (m : K') ∉ A.nonunits) (hc : ϖ ^ m ∈ (algebraMap K K').range) :
    IsOpen ((tameRatio A hϖ0 hm hmA hc).ker : Set (A.inertiaSubgroupIn K)) := by
  refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer Gal(K'/K) ϖ).comap
    (A.inertiaSubgroupIn K).subtype) (fun t ht => ?_)
    ((stabilizer_isOpen_of_isIntegral ϖ).preimage continuous_subtype_val)
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [tameRatio_apply, Units.val_one, show (t : Gal(K'/K)) ϖ = ϖ from ht, div_self hϖ0]

private theorem exists_eq_tameRatio_pow_of_prime (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (π₀ : A.comap (algebraMap K K')) (hπ₀ : Irreducible π₀) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : (ℓ : K') ∉ A.nonunits) {r : K'} (hr : r ^ ℓ = algebraMap K K' π₀) (hr0 : r ≠ 0)
    (hc : r ^ ℓ ∈ (algebraMap K K').range) (ψ : A.inertiaSubgroupIn K →* K'ˣ)
    (hψ : IsOpen (ψ.ker : Set (A.inertiaSubgroupIn K))) (hψℓ : ∀ t, ψ t ^ ℓ = 1) :
    ∃ c : ℕ, ∀ t, ψ t = tameRatio A hr0 hℓ.ne_zero hℓA hc t ^ c := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : Algebra.IsAlgebraic K K' := Algebra.IsSeparable.isAlgebraic K K'
  have hℓK : (ℓ : K') ≠ 0 := fun h => hℓA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  let I := A.inertiaSubgroupIn K
  have hID : I ≤ A.decompositionSubgroup K := fun g hg =>
    Subgroup.map_subtype_le _ hg
  have hfix : ∀ t ∈ I, ∀ (ω : K') (n : ℕ), n ≠ 0 → (n : K') ∉ A.nonunits → ω ^ n = 1 →
      t ω = ω := fun t ht =>
    (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA (hID ht)).mp ht
  have hIζ : ∀ t ∈ I, t ζ = ζ := fun t ht => hfix t ht ζ ℓ hℓ.ne_zero hℓA hζ.pow_eq_one
  obtain ⟨β₁, β₂, hβ₁0, hβ₂0, hU₁, hU₂, ⟨n, hn, hnA, hβ₂n⟩, hspan⟩ :=
    exists_kummer_basis F A hA I (isClosed_inertiaSubgroupIn F A hA) hID hℓ hℓA hζ hIζ
  have hSζ : ∀ u : I, I.subtype u ζ = ζ := fun u => hIζ _ u.2
  have hκ₂ : ∀ u, kummerChar I.subtype hζ (fun u => hIζ _ u.2) hβ₂0 hU₂ u = 1 := fun u =>
    (kummerChar_eq_one_iff _ _ _ _ _ u).mpr (hfix _ u.2 β₂ (ℓ * n) (mul_ne_zero hℓ.ne_zero hn)
      (by
        rw [Nat.cast_mul, ValuationSubring.mem_nonunits_iff, map_mul, not_lt]
        exact one_le_mul (not_lt.mp hℓA) (not_lt.mp hnA)) hβ₂n)
  have hUr : ∀ u : I, I.subtype u (r ^ ℓ) = r ^ ℓ := fun u => by
    rw [hr]
    exact (u : Gal(K'/K)).commutes _
  set τ := kummerChar I.subtype hζ hSζ hr0 hUr with hτdef
  have hτ : ∀ u, ((tameRatio A hr0 hℓ.ne_zero hℓA hc u : K'ˣ) : K') =
      (AddChar.zmodChar ℓ hζ.pow_eq_one).toMonoidHom (τ u) :=
    fun u => by
      rw [tameRatio_apply]
      change I.subtype u r / r = _
      rw [apply_eq_zmodChar_kummerChar_mul I.subtype hζ hSζ hr0 hUr u, mul_div_cancel_right₀ _ hr0]
  obtain ⟨s₀, hs₀D, hs₀fix, hs₀r⟩ :=
    exists_mem_inertia_apply_eq_mul F A hA hℓ.ne_zero hℓA π₀ hπ₀ hr hζ.pow_eq_one
  have hs₀I : s₀ ∈ I := (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hs₀D).mpr hs₀fix
  have hτs₀ : τ ⟨s₀, hs₀I⟩ ≠ 1 := by
    rw [Ne, hτdef, kummerChar_eq_one_iff]
    change s₀ r ≠ r
    rw [hs₀r]
    intro h
    exact hζ.ne_one hℓ.one_lt (mul_right_cancel₀ hr0 (h.trans (one_mul r).symm))
  have hτo : IsOpen (τ.ker : Set I) :=
    isOpen_ker_kummerChar I.subtype continuous_subtype_val hζ hSζ hr0 hUr
  set ψ' := toZModChar hζ ψ hψℓ
  have hψ'o : IsOpen (ψ'.ker : Set I) := by
    have : ψ'.ker = ψ.ker := by
      ext u
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, toZModChar_eq_one_iff]
    rw [this]
    exact hψ
  obtain ⟨a', b', hab'⟩ := hspan τ hτo
  obtain ⟨a, b, hab⟩ := hspan ψ' hψ'o
  have h1 : ∀ u, Multiplicative.toAdd (τ u) =
      a' * Multiplicative.toAdd (kummerChar I.subtype hζ (fun u => hIζ _ u.2) hβ₁0 hU₁ u) := by
    intro u
    rw [hab' u, hκ₂ u, toAdd_one, mul_zero, add_zero]
  have h2 : ∀ u, Multiplicative.toAdd (ψ' u) =
      a * Multiplicative.toAdd (kummerChar I.subtype hζ (fun u => hIζ _ u.2) hβ₁0 hU₁ u) := by
    intro u
    rw [hab u, hκ₂ u, toAdd_one, mul_zero, add_zero]
  have ha' : a' ≠ 0 := by
    intro h
    apply hτs₀
    apply Multiplicative.toAdd.injective
    rw [h1, h, zero_mul, toAdd_one]
  refine ⟨(a / a').val, fun u => ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, hτ u, ← map_pow, ← zmodChar_toZModChar hζ ψ hψℓ u]
  congr 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, h2, h1, nsmul_eq_mul, ZMod.natCast_zmod_val]
  field_simp

-- Tame characters. Let `π₀` be a uniformizer below a nontrivial valuation subring `A` of the
-- separable closure `K'` of a global function field, `m ≠ 0` a unit of `A` and `ϖ ^ m = π₀`. Every
-- homomorphism with open kernel from the inertia group of `A` to `K'ˣ` whose `m`-th power is
-- trivial is a power of the tame character `t ↦ t ϖ / ϖ`.
private theorem exists_eq_tameRatio_pow (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (π₀ : A.comap (algebraMap K K')) (hπ₀ : Irreducible π₀) {m : ℕ} (hm : m ≠ 0)
    (hmA : (m : K') ∉ A.nonunits) {ϖ : K'} (hϖ : ϖ ^ m = algebraMap K K' π₀) (hϖ0 : ϖ ≠ 0)
    (hc : ϖ ^ m ∈ (algebraMap K K').range) (ψ : A.inertiaSubgroupIn K →* K'ˣ)
    (hψ : IsOpen (ψ.ker : Set (A.inertiaSubgroupIn K))) (hψm : ∀ t, ψ t ^ m = 1) :
    ∃ c : ℕ, ∀ t, ψ t = tameRatio A hϖ0 hm hmA hc t ^ c := by
  induction m using Nat.strong_induction_on generalizing ϖ ψ with
  | _ m ih =>
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨0, fun t => by simpa using hψm t⟩
  obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨m', rfl⟩ := hℓm
  have hm' : m' ≠ 0 := right_ne_zero_of_mul hm
  have hmK : ((ℓ * m' : ℕ) : K') ≠ 0 := fun h => hmA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  rw [Nat.cast_mul] at hmK
  have hℓA : (ℓ : K') ∉ A.nonunits :=
    natCast_not_mem_nonunits_of_ne_zero (K := K) F A (left_ne_zero_of_mul hmK)
  have hm'A : (m' : K') ∉ A.nonunits :=
    natCast_not_mem_nonunits_of_ne_zero (K := K) F A (right_ne_zero_of_mul hmK)
  have hm'lt : m' < ℓ * m' := by
    have := hℓ.two_le
    have := Nat.pos_of_ne_zero hm'
    nlinarith
  set τ := tameRatio A hϖ0 hm hmA hc with hτdef
  -- the `m'`-th roots step
  have hϖ' : (ϖ ^ ℓ) ^ m' = algebraMap K K' π₀ := by rw [← pow_mul, hϖ]
  have hτo := isOpen_ker_tameRatio (K := K) A hϖ0 hm hmA hc
  obtain ⟨c, hc'⟩ := ih m' hm'lt hm' hm'A hϖ' (pow_ne_zero _ hϖ0) ⟨_, hϖ'.symm⟩ (ψ ^ ℓ)
    (Subgroup.isOpen_mono (fun t ht => by
      rw [MonoidHom.mem_ker] at ht ⊢
      rw [MonoidHom.pow_apply, ht, one_pow]) hψ)
    (fun t => by rw [MonoidHom.pow_apply, ← pow_mul, hψm t])
  have hrat : ∀ t, tameRatio A (pow_ne_zero ℓ hϖ0) hm' hm'A ⟨_, hϖ'.symm⟩ t = τ t ^ ℓ := by
    intro t
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hτdef]
    change (t : Gal(K'/K)) (ϖ ^ ℓ) / ϖ ^ ℓ = ((t : Gal(K'/K)) ϖ / ϖ) ^ ℓ
    rw [map_pow, div_pow]
  set ψ₁ := ψ * (τ ^ c)⁻¹ with hψ₁def
  have hψ₁ : ∀ t, ψ₁ t = ψ t * (τ t ^ c)⁻¹ := fun t => rfl
  have hψ₁ℓ : ∀ t, ψ₁ t ^ ℓ = 1 := by
    intro t
    have h := hc' t
    rw [MonoidHom.pow_apply, hrat] at h
    rw [hψ₁, mul_pow, h, inv_pow, ← pow_mul, ← pow_mul, mul_comm c ℓ, mul_inv_cancel]
  have hr : (ϖ ^ m') ^ ℓ = algebraMap K K' π₀ := by rw [← pow_mul, mul_comm, hϖ]
  have hψ₁o : IsOpen (ψ₁.ker : Set (A.inertiaSubgroupIn K)) := by
    refine Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ τ.ker) (fun t ht => ?_) (hψ.inter hτo)
    have h1 : ψ t = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp ht).1
    have h2 : τ t = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp ht).2
    rw [MonoidHom.mem_ker, hψ₁, h1, h2, one_pow, inv_one, mul_one]
  obtain ⟨c', hc''⟩ := exists_eq_tameRatio_pow_of_prime F A hA π₀ hπ₀ hℓ hℓA hr
    (pow_ne_zero _ hϖ0) ⟨_, hr.symm⟩ ψ₁ hψ₁o hψ₁ℓ
  have hrat2 : ∀ t, tameRatio A (pow_ne_zero m' hϖ0) hℓ.ne_zero hℓA ⟨_, hr.symm⟩ t =
      τ t ^ m' := by
    intro t
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hτdef]
    change (t : Gal(K'/K)) (ϖ ^ m') / ϖ ^ m' = ((t : Gal(K'/K)) ϖ / ϖ) ^ m'
    rw [map_pow, div_pow]
  refine ⟨m' * c' + c, fun t => ?_⟩
  have h := hc'' t
  rw [hrat2, hψ₁] at h
  rw [pow_add, pow_mul, ← h, inv_mul_cancel_right]

-- Conjugating an inertia element by an element of the decomposition group acting on the `m`-th
-- roots of unity by `ζ ↦ ζ ^ k` raises its tame character to the `k`-th power.
private theorem tameRatio_conj (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) {ϖ : K'} (hϖ0 : ϖ ≠ 0) {m : ℕ}
    (hm : m ≠ 0) (hmA : (m : K') ∉ A.nonunits) (hc : ϖ ^ m ∈ (algebraMap K K').range)
    {ζ : K'} (hζ : IsPrimitiveRoot ζ m) {h : Gal(K'/K)} (hh : h ∈ A.decompositionSubgroup K)
    {k : ℕ} (hk : h ζ = ζ ^ k) (t : A.inertiaSubgroupIn K) :
    ((tameRatio A hϖ0 hm hmA hc ⟨h * t * h⁻¹, conj_mem_inertiaSubgroupIn hh t.2⟩ :
      K'ˣ) : K') = ((tameRatio A hϖ0 hm hmA hc t : K'ˣ) : K') ^ k := by
  have : NeZero m := ⟨hm⟩
  change (h * (t : Gal(K'/K)) * h⁻¹) ϖ / ϖ = ((t : Gal(K'/K)) ϖ / ϖ) ^ k
  obtain ⟨π, hπ⟩ := hc
  have hfix : ∀ ω : K', ω ^ m = 1 → (t : Gal(K'/K)) ω = ω := fun ω hω =>
    (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA
      (Subgroup.map_subtype_le _ t.2)).mp t.2 ω m hm hmA hω
  have hratio : ∀ g : Gal(K'/K), (g ϖ / ϖ) ^ m = 1 := fun g => by
    rw [div_pow, ← map_pow, ← hπ, AlgEquiv.commutes, div_self (by rw [hπ]; exact pow_ne_zero _ hϖ0)]
  set ρ := (t : Gal(K'/K)) ϖ / ϖ with hρ
  set ω := h⁻¹ ϖ / ϖ with hω
  have htϖ : (t : Gal(K'/K)) ϖ = ρ * ϖ := by rw [hρ, div_mul_cancel₀ _ hϖ0]
  have hhϖ : h⁻¹ ϖ = ω * ϖ := by rw [hω, div_mul_cancel₀ _ hϖ0]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (hratio t)
  have hhρ : h ρ = ρ ^ k := by
    rw [hρ, ← hj, map_pow, hk, ← pow_mul, ← pow_mul, mul_comm]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hhϖ, map_mul, hfix ω (hratio h⁻¹), htϖ, ← mul_assoc,
    mul_comm ω ρ, mul_assoc, map_mul, ← hhϖ]
  have hinv : h (h⁻¹ ϖ) = ϖ := by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rw [hinv, hhρ, mul_div_cancel_right₀ _ hϖ0]

-- Tame characters of exponent `m` take values in the `m`-th roots of unity.
private theorem tameRatio_pow_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (C : ValuationSubring L) {ϖ : L} (hϖ : ϖ ≠ 0) {m : ℕ} (hm : m ≠ 0)
    (hmC : (m : L) ∉ C.nonunits) (hc : ϖ ^ m ∈ (algebraMap K L).range)
    (t : C.inertiaSubgroupIn K) : tameRatio C hϖ hm hmC hc t ^ m = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  change ((t : L ≃ₐ[K] L) ϖ / ϖ) ^ m = 1
  obtain ⟨π, hπ⟩ := hc
  rw [div_pow, ← map_pow, ← hπ, AlgEquiv.commutes, div_self (by rw [hπ]; exact pow_ne_zero _ hϖ)]

-- Let `ϕ` map the inertia group of `A` onto that of `B`, for nontrivial `A` and `B`, let `m` be
-- invertible in both fields, let `ϖ₁` and `ϖ₂` be `m`-th roots of uniformizers below `A` and `B`,
-- and let `ζ` and `ζ'` be primitive `m`-th roots of unity. For some `c` prime to `m` and every `s`
-- in the inertia group of `A`, `s ϖ₁ / ϖ₁ = ζ ^ k` implies `ϕ s ϖ₂ / ϖ₂ = ζ' ^ (c * k)`.
theorem exists_tameRatio_map_eq_pow {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂]
    [Field K₁'] [Field K₂'] [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁']
    [IsSepClosure K₂ K₂'] (F₁ F₂ : Type*) [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (A : ValuationSubring K₁') (B : ValuationSubring K₂') (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hI : (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    {m : ℕ} (hm₁ : (m : K₁') ≠ 0) (hm₂ : (m : K₂') ≠ 0)
    (π₁ : A.comap (algebraMap K₁ K₁')) (hπ₁ : Irreducible π₁)
    (π₂ : B.comap (algebraMap K₂ K₂')) (hπ₂ : Irreducible π₂) {ϖ₁ : K₁'} {ϖ₂ : K₂'}
    (hϖ₁ : ϖ₁ ^ m = algebraMap K₁ K₁' π₁) (hϖ₂ : ϖ₂ ^ m = algebraMap K₂ K₂' π₂)
    {ζ : K₁'} {ζ' : K₂'} (hζ : IsPrimitiveRoot ζ m) (hζ' : IsPrimitiveRoot ζ' m) :
    ∃ c : ℕ, IsUnit (c : ZMod m) ∧ ∀ s ∈ A.inertiaSubgroupIn K₁, ∀ k : ℕ,
      s ϖ₁ / ϖ₁ = ζ ^ k → ϕ s ϖ₂ / ϖ₂ = ζ' ^ (c * k) := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm₁ (by simp)
  have : NeZero m := ⟨hm0⟩
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K₁) F₁ A hm₁
  have hmB := natCast_not_mem_nonunits_of_ne_zero (K := K₂) F₂ B hm₂
  have hϖ₁0 : ϖ₁ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0, eq_comm, map_eq_zero_iff _ (algebraMap K₁ K₁').injective,
      ZeroMemClass.coe_eq_zero] at hϖ₁
    exact hπ₁.ne_zero hϖ₁
  have hϖ₂0 : ϖ₂ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0, eq_comm, map_eq_zero_iff _ (algebraMap K₂ K₂').injective,
      ZeroMemClass.coe_eq_zero] at hϖ₂
    exact hπ₂.ne_zero hϖ₂
  have hc₁ : ϖ₁ ^ m ∈ (algebraMap K₁ K₁').range := ⟨_, hϖ₁.symm⟩
  have hc₂ : ϖ₂ ^ m ∈ (algebraMap K₂ K₂').range := ⟨_, hϖ₂.symm⟩
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨1, isUnit_one, fun s hs k _ => ?_⟩
    rw [IsPrimitiveRoot.one_right_iff.mp hζ', one_pow]
    have hs' : ϕ s ∈ B.inertiaSubgroupIn K₂ := by
      rw [← hI]
      exact Subgroup.mem_map_of_mem _ hs
    have h := tameRatio_pow_eq_one B hϖ₂0 hm0 hmB hc₂ ⟨ϕ s, hs'⟩
    rw [pow_one] at h
    exact congrArg Units.val h
  set τ₁ := tameRatio A hϖ₁0 hm0 hmA hc₁ with hτ₁
  set τ₂ := tameRatio B hϖ₂0 hm0 hmB hc₂ with hτ₂
  have hmemI : ∀ t : A.inertiaSubgroupIn K₁, ϕ t ∈ B.inertiaSubgroupIn K₂ := fun t => by
    rw [← hI]
    exact Subgroup.mem_map_of_mem _ t.2
  let e : A.inertiaSubgroupIn K₁ →* B.inertiaSubgroupIn K₂ :=
    (ϕ.toMonoidHom.comp (A.inertiaSubgroupIn K₁).subtype).codRestrict _ hmemI
  have he' : Continuous e :=
    (he.continuous.comp continuous_subtype_val).subtype_mk _
  have hτ₂e : ∀ t, (τ₂.comp e) t ^ m = 1 := fun t => tameRatio_pow_eq_one B hϖ₂0 hm0 hmB hc₂ (e t)
  set b := toZModChar hζ' (τ₂.comp e) hτ₂e with hb
  set a := toZModChar hζ τ₁ (tameRatio_pow_eq_one A hϖ₁0 hm0 hmA hc₁) with ha
  -- the transported character, read in `K₁'`
  let ψ : A.inertiaSubgroupIn K₁ →* K₁'ˣ :=
    (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom.toHomUnits.comp b
  have hψm : ∀ t, ψ t ^ m = 1 := fun t => by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom (b t) ^ m = 1
    rw [← map_pow, show b t ^ m = 1 from Multiplicative.toAdd.injective (by
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one]), map_one]
  have hψo : IsOpen (ψ.ker : Set (A.inertiaSubgroupIn K₁)) := by
    have hko := (isOpen_ker_tameRatio (K := K₂) B hϖ₂0 hm0 hmB hc₂).preimage he'
    refine Subgroup.isOpen_mono (H₁ := (τ₂.ker).comap e) (fun t ht => ?_) hko
    rw [Subgroup.mem_comap, MonoidHom.mem_ker] at ht
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom (b t) = 1
    rw [show b t = 1 from (toZModChar_eq_one_iff hζ' (τ₂.comp e) hτ₂e t).mpr ht, map_one]
  obtain ⟨c, hcψ⟩ := exists_eq_tameRatio_pow (K := K₁) F₁ A hA π₁ hπ₁ hm0 hmA hϖ₁ hϖ₁0 hc₁ ψ hψo
    hψm
  -- `b = c • a`
  have hba : ∀ t, Multiplicative.toAdd (b t) = c * Multiplicative.toAdd (a t) := fun t => by
    have h1 : (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom (b t) =
        (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom (a t ^ c) := by
      rw [map_pow, zmodChar_toZModChar]
      have := congrArg Units.val (hcψ t)
      rw [Units.val_pow_eq_pow_val] at this
      exact this
    rw [zmodChar_injective hζ h1, toAdd_pow, nsmul_eq_mul]
  -- an element with tame ratio `ζ'` (exponent `1`) on the second side
  obtain ⟨s₂, hs₂D, hs₂fix, hs₂ϖ⟩ := exists_mem_inertia_apply_eq_mul F₂ B hB hm0 hmB π₂ hπ₂ hϖ₂
    hζ'.pow_eq_one
  have hs₂I := (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F₂) B hB hs₂D).mpr hs₂fix
  rw [← hI] at hs₂I
  obtain ⟨s₁, hs₁I, hs₁⟩ := Subgroup.mem_map.mp hs₂I
  have hb₁ : Multiplicative.toAdd (b ⟨s₁, hs₁I⟩) = 1 := by
    have h1 : (AddChar.zmodChar m hζ'.pow_eq_one).toMonoidHom (b ⟨s₁, hs₁I⟩) =
        (AddChar.zmodChar m hζ'.pow_eq_one).toMonoidHom (Multiplicative.ofAdd 1) := by
      rw [zmodChar_toZModChar, AddChar.toMonoidHom_apply, AddChar.zmodChar_apply, toAdd_ofAdd,
        ZMod.val_one'' hm1, pow_one]
      change ((tameRatio B hϖ₂0 hm0 hmB hc₂ (e ⟨s₁, hs₁I⟩) : K₂'ˣ) : K₂') = ζ'
      rw [tameRatio_apply]
      change ϕ s₁ ϖ₂ / ϖ₂ = ζ'
      rw [show (ϕ s₁ : Gal(K₂'/K₂)) = s₂ from hs₁, hs₂ϖ, mul_div_cancel_right₀ _ hϖ₂0]
    rw [zmodChar_injective hζ' h1, toAdd_ofAdd]
  have hcu : IsUnit (c : ZMod m) := by
    have := hba ⟨s₁, hs₁I⟩
    rw [hb₁] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this.symm⟩
  refine ⟨c, hcu, fun s hs k hk => ?_⟩
  have h1 := hba ⟨s, hs⟩
  have ha' : Multiplicative.toAdd (a ⟨s, hs⟩) = k := by
    have h2 : (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom (a ⟨s, hs⟩) =
        (AddChar.zmodChar m hζ.pow_eq_one).toMonoidHom (Multiplicative.ofAdd (k : ZMod m)) := by
      rw [zmodChar_toZModChar, AddChar.toMonoidHom_apply, AddChar.zmodChar_apply, toAdd_ofAdd,
        ZMod.val_natCast,
        ← pow_eq_pow_mod k hζ.pow_eq_one]
      exact hk
    rw [zmodChar_injective hζ h2, toAdd_ofAdd]
  rw [ha'] at h1
  have h3 : (AddChar.zmodChar m hζ'.pow_eq_one).toMonoidHom (b ⟨s, hs⟩) = ϕ s ϖ₂ / ϖ₂ := by
    rw [zmodChar_toZModChar]
    rfl
  rw [← h3, AddChar.toMonoidHom_apply, AddChar.zmodChar_apply, h1, ← Nat.cast_mul,
    ZMod.val_natCast,
    ← pow_eq_pow_mod _ hζ'.pow_eq_one]

-- Local cyclotomic matching. Let `ϕ` map the decomposition and inertia groups of a nontrivial `A`
-- onto those of a nontrivial `B`, and let `m` be invertible in both fields. If an element `h` of
-- the decomposition group of `A` raises a primitive `m`-th root of unity to the `k`-th power, `ϕ h`
-- does the same to the primitive `m`-th roots of unity of `K₂'`.
theorem pow_eq_of_decompositionSubgroup_map_eq {K₁ K₂ K₁' K₂' : Type*} [Field K₁] [Field K₂]
    [Field K₁'] [Field K₂'] [Algebra K₁ K₁'] [Algebra K₂ K₂'] [IsSepClosure K₁ K₁']
    [IsSepClosure K₂ K₂'] (F₁ F₂ : Type*) [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] [Algebra (RatFunc F₁) K₁] [Algebra (RatFunc F₂) K₂]
    [FunctionField F₁ K₁] [FunctionField F₂ K₂]
    (ϕ : Gal(K₁'/K₁) ≃* Gal(K₂'/K₂)) (he : IsHomeomorph ϕ)
    (A : ValuationSubring K₁') (B : ValuationSubring K₂') (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hD : (A.decompositionSubgroup K₁).map ϕ.toMonoidHom = B.decompositionSubgroup K₂)
    (hI : (A.inertiaSubgroupIn K₁).map ϕ.toMonoidHom = B.inertiaSubgroupIn K₂)
    {m : ℕ} (hm₁ : (m : K₁') ≠ 0) (hm₂ : (m : K₂') ≠ 0) {ζ : K₁'} {ζ' : K₂'}
    (hζ : IsPrimitiveRoot ζ m) (hζ' : IsPrimitiveRoot ζ' m)
    {h : Gal(K₁'/K₁)} (hh : h ∈ A.decompositionSubgroup K₁) {k : ℕ} (hk : h ζ = ζ ^ k) :
    ϕ h ζ' = ζ' ^ k := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm₁ (by simp)
  have : NeZero m := ⟨hm0⟩
  have : IsSepClosed K₁' := IsSepClosure.sep_closed K₁
  have : IsSepClosed K₂' := IsSepClosure.sep_closed K₂
  have : NeZero (m : K₁') := ⟨hm₁⟩
  have : NeZero (m : K₂') := ⟨hm₂⟩
  have hmA := natCast_not_mem_nonunits_of_ne_zero (K := K₁) F₁ A hm₁
  have hmB := natCast_not_mem_nonunits_of_ne_zero (K := K₂) F₂ B hm₂
  obtain ⟨π₁, hπ₁⟩ := exists_irreducible_comap (K := K₁) F₁ A hA
  obtain ⟨π₂, hπ₂⟩ := exists_irreducible_comap (K := K₂) F₂ B hB
  obtain ⟨ϖ₁, hϖ₁⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₁ K₁' π₁) m
  obtain ⟨ϖ₂, hϖ₂⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K₂ K₂' π₂) m
  have hϖ₁0 : ϖ₁ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0, eq_comm, map_eq_zero_iff _ (algebraMap K₁ K₁').injective,
      ZeroMemClass.coe_eq_zero] at hϖ₁
    exact hπ₁.ne_zero hϖ₁
  have hϖ₂0 : ϖ₂ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0, eq_comm, map_eq_zero_iff _ (algebraMap K₂ K₂').injective,
      ZeroMemClass.coe_eq_zero] at hϖ₂
    exact hπ₂.ne_zero hϖ₂
  have hc₁ : ϖ₁ ^ m ∈ (algebraMap K₁ K₁').range := ⟨_, hϖ₁.symm⟩
  have hc₂ : ϖ₂ ^ m ∈ (algebraMap K₂ K₂').range := ⟨_, hϖ₂.symm⟩
  obtain ⟨c, hcu, hc⟩ := exists_tameRatio_map_eq_pow F₁ F₂ ϕ he A B hA hB hI hm₁ hm₂ π₁ hπ₁ π₂
    hπ₂ hϖ₁ hϖ₂ hζ hζ'
  obtain ⟨k', -, hk'⟩ := hζ'.eq_pow_of_pow_eq_one (show (ϕ h ζ') ^ m = 1 by
    rw [← map_pow, hζ'.pow_eq_one, map_one])
  have hϕh : ϕ h ∈ B.decompositionSubgroup K₂ := by
    rw [← hD]
    exact Subgroup.mem_map_of_mem _ hh
  obtain ⟨s₀, hs₀D, hs₀fix, hs₀ϖ⟩ := exists_mem_inertia_apply_eq_mul F₁ A hA hm0 hmA π₁ hπ₁ hϖ₁
    hζ.pow_eq_one
  have hs₀I := (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F₁) A hA hs₀D).mpr hs₀fix
  have hr₀ : s₀ ϖ₁ / ϖ₁ = ζ ^ 1 := by rw [hs₀ϖ, mul_div_cancel_right₀ _ hϖ₁0, pow_one]
  have hI' := conj_mem_inertiaSubgroupIn hh hs₀I
  have e1 : (h * s₀ * h⁻¹) ϖ₁ / ϖ₁ = ζ ^ k := by
    have := tameRatio_conj F₁ A hA hϖ₁0 hm0 hmA hc₁ hζ hh hk ⟨s₀, hs₀I⟩
    rw [tameRatio_apply, tameRatio_apply] at this
    rw [this]
    change (s₀ ϖ₁ / ϖ₁) ^ k = ζ ^ k
    rw [hr₀, pow_one]
  have f1 := hc _ hI' k e1
  have f0 := hc s₀ hs₀I 1 hr₀
  have hs₀I₂ : ϕ s₀ ∈ B.inertiaSubgroupIn K₂ := by
    rw [← hI]
    exact Subgroup.mem_map_of_mem _ hs₀I
  have f2 := tameRatio_conj F₂ B hB hϖ₂0 hm0 hmB hc₂ hζ' hϕh hk'.symm ⟨ϕ s₀, hs₀I₂⟩
  rw [tameRatio_apply, tameRatio_apply] at f2
  have f3 : ϕ (h * s₀ * h⁻¹) ϖ₂ / ϖ₂ = ζ' ^ (c * k') := by
    rw [map_mul, map_mul, map_inv]
    refine f2.trans ?_
    change (ϕ s₀ ϖ₂ / ϖ₂) ^ k' = _
    rw [f0, mul_one, ← pow_mul]
  rw [f1, (hζ'.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ'.eq_orderOf] at f3
  have hkk : (k : ZMod m) = k' := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr f3
    push_cast at this
    exact hcu.mul_left_cancel this
  have hmod : k % m = k' % m := (ZMod.natCast_eq_natCast_iff' k k' m).mp hkk
  rw [← hk', pow_eq_pow_mod k' hζ'.pow_eq_one, pow_eq_pow_mod k hζ'.pow_eq_one, hmod]

end TameCharacter

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
