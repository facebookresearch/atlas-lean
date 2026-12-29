/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Global Kummer characters unramified outside a finite set of primes
-/

/-! ## Homomorphisms from the unit group of a number field to `ℤ/pℤ` -/

section

open NumberField

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField.Units

variable (F : Type*) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

/-- **Primitive `p`-th roots of unity and the torsion order.** A number field $F$ contains a
primitive $p$-th root of unity, for a prime $p$, exactly when $p$ divides the order of the group
of roots of unity of $F$. -/
private theorem exists_isPrimitiveRoot_iff_dvd_torsionOrder :
    (∃ ζ : F, IsPrimitiveRoot ζ p) ↔ p ∣ torsionOrder F := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · rintro ⟨ζ, hζ⟩
    exact dvd_torsionOrder_of_isPrimitiveRoot hζ
  · intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := torsion F) p h
    have h1 : IsPrimitiveRoot x p := hx ▸ IsPrimitiveRoot.orderOf x
    have h2 : IsPrimitiveRoot ((torsion F).subtype x) p :=
      h1.map_of_injective (torsion F).subtype_injective
    have h3 : IsPrimitiveRoot (Units.coeHom (𝓞 F) ((torsion F).subtype x)) p :=
      h2.map_of_injective Units.val_injective
    exact ⟨_, h3.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F)⟩

/-- **Homomorphisms from the roots of unity to $\mathbb{Z}/p\mathbb{Z}$.** For a number field
$F$ and a prime $p$, the homomorphisms from the group of roots of unity of $F$ to
$\mathbb{Z}/p\mathbb{Z}$ form a space of dimension $1$ if $p$ divides the order of that group,
and of dimension $0$ otherwise. -/
private theorem finrank_addMonoidHom_torsion :
    open Classical in
    Module.finrank (ZMod p) (Additive (torsion F) →+ ZMod p) =
      if p ∣ torsionOrder F then 1 else 0 := by
  split_ifs with h
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := torsion F)
    let ev : (Additive (torsion F) →+ ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun f => f (Additive.ofMul g)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective ev := by
      intro f f' hff'
      refine AddMonoidHom.ext fun x => ?_
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Additive.toMul x))
      have hx : x = k • Additive.ofMul g := by
        rw [← ofMul_zpow, hk, ofMul_toMul]
      rw [hx, map_zsmul, map_zsmul]
      exact congrArg (k • ·) hff'
    have : Module.Finite (ZMod p) (Additive (torsion F) →+ ZMod p) :=
      Module.Finite.of_injective ev hinj
    have hle : Module.finrank (ZMod p) (Additive (torsion F) →+ ZMod p) ≤ 1 := by
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_self] at this
    let e : ZMod (Nat.card (Additive (torsion F))) ≃+ Additive (torsion F) :=
      zmodAddCyclicAddEquiv (isAddCyclic_additive_iff.2 inferInstance)
    have hdvd : p ∣ Nat.card (Additive (torsion F)) := h
    let χ : Additive (torsion F) →+ ZMod p :=
      (ZMod.castHom hdvd (ZMod p)).toAddMonoidHom.comp e.symm.toAddMonoidHom
    have hχ : χ ≠ 0 := by
      intro h0
      have h1 : χ (e 1) = 0 := by rw [h0, AddMonoidHom.zero_apply]
      have h2 : χ (e 1) = 1 := by
        change ZMod.castHom hdvd (ZMod p) (e.symm (e 1)) = 1
        rw [AddEquiv.symm_apply_apply, map_one]
      exact one_ne_zero (h2.symm.trans h1)
    have : Nontrivial (Additive (torsion F) →+ ZMod p) := ⟨⟨χ, 0, hχ⟩⟩
    have hpos : 0 < Module.finrank (ZMod p) (Additive (torsion F) →+ ZMod p) :=
      Module.finrank_pos
    omega
  · have : Subsingleton (Additive (torsion F) →+ ZMod p) := by
      constructor
      intro f f'
      have hz : ∀ φ : Additive (torsion F) →+ ZMod p, φ = 0 := by
        intro φ
        refine AddMonoidHom.ext fun x => ?_
        have hw : (torsionOrder F) • x = 0 := by
          rw [← ofMul_toMul x, ← ofMul_pow, torsionOrder, pow_card_eq_one', ofMul_one]
        have h1 : (torsionOrder F) • φ x = 0 := by rw [← map_nsmul, hw, map_zero]
        rw [nsmul_eq_mul] at h1
        have h2 : ((torsionOrder F : ℕ) : ZMod p) ≠ 0 := by
          rwa [Ne, ZMod.natCast_eq_zero_iff]
        exact (mul_eq_zero.mp h1).resolve_left h2
      rw [hz f, hz f']
    exact Module.finrank_zero_of_subsingleton

/-- Dirichlet coordinates for the units of a number field: a root of unity and one integer per
fundamental unit. -/
@[expose] public noncomputable def dirichletDecomp :
    Additive (torsion F) × (Fin (rank F) → ℤ) ≃+ Additive (𝓞 F)ˣ := by
  classical
  let φ : Additive (torsion F) × (Fin (rank F) → ℤ) →+ Additive (𝓞 F)ˣ :=
    { toFun := fun ζe => Additive.ofMul (((Additive.toMul ζe.1 : torsion F) : (𝓞 F)ˣ) *
          ∏ i, fundSystem F i ^ ζe.2 i)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, toMul_add, Subgroup.coe_mul,
          zpow_add, Finset.prod_mul_distrib]
        rw [← ofMul_mul]
        congr 1
        ac_rfl }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · obtain ⟨c, -, huniq⟩ := exist_unique_eq_mul_prod F (Additive.toMul (φ a))
      have ha : (Additive.toMul a.1, a.2) = c := huniq _ rfl
      have hb : (Additive.toMul b.1, b.2) = c := huniq _ (by rw [hab]; rfl)
      have hab' := ha.trans hb.symm
      exact Prod.ext (Additive.toMul.injective (congrArg Prod.fst hab')) (congrArg Prod.snd hab')
    · obtain ⟨⟨ζ, e⟩, hx, -⟩ := exist_unique_eq_mul_prod F (Additive.toMul x)
      refine ⟨(Additive.ofMul ζ, e), ?_⟩
      change Additive.ofMul ((ζ : (𝓞 F)ˣ) * ∏ i, fundSystem F i ^ e i) = x
      rw [← hx, ofMul_toMul]
  exact AddEquiv.ofBijective φ hbij

/-- **Homomorphisms from the units to $\mathbb{Z}/p\mathbb{Z}$.** Let $F$ be a number field with
$r_1$ real and $r_2$ complex places, and let $p$ be a prime. The homomorphisms from the unit group
$\mathcal{O}_F^\times$ to $\mathbb{Z}/p\mathbb{Z}$ form a $\mathbb{Z}/p\mathbb{Z}$-vector space of
dimension $r_1 + r_2 - 1 + \delta$, where $\delta = 1$ if $F$ contains a primitive $p$-th root of
unity and $\delta = 0$ otherwise. -/
public theorem finrank_addMonoidHom_units :
    open Classical in
    Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 +
        (if ∃ ζ : F, IsPrimitiveRoot ζ p then 1 else 0) := by
  classical
  let eqv := dirichletDecomp F
  let L1 : (Additive (𝓞 F)ˣ →+ ZMod p) ≃ₗ[ZMod p]
      (Additive (torsion F) × (Fin (rank F) → ℤ) →+ ZMod p) :=
    { toFun := fun f => f.comp eqv.toAddMonoidHom
      invFun := fun g => g.comp eqv.symm.toAddMonoidHom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => AddMonoidHom.ext fun x => by simp
      right_inv := fun g => AddMonoidHom.ext fun x => by simp }
  let L2 : (Additive (torsion F) × (Fin (rank F) → ℤ) →+ ZMod p) ≃ₗ[ZMod p]
      (Additive (torsion F) →+ ZMod p) × ((Fin (rank F) → ℤ) →+ ZMod p) :=
    { toFun := fun f => (f.comp (AddMonoidHom.inl _ _), f.comp (AddMonoidHom.inr _ _))
      invFun := fun g => g.1.coprod g.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => AddMonoidHom.ext fun x => by
        simp only [AddMonoidHom.coprod_apply, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero,
          zero_add]
      right_inv := fun g => by
        ext x
        · simp
        · simp }
  let L3 : ((Fin (rank F) → ℤ) →+ ZMod p) ≃ₗ[ZMod p] (Fin (rank F) → ZMod p) :=
    (addMonoidHomLequivInt (ZMod p)).trans
      ((Pi.basisFun ℤ (Fin (rank F))).constr (ZMod p)).symm
  have : Finite (Additive (torsion F) →+ ZMod p) :=
    Finite.of_injective _ DFunLike.coe_injective
  have : Module.Finite (ZMod p) (Additive (torsion F) →+ ZMod p) := Module.Finite.of_finite
  have : Module.Finite (ZMod p) ((Fin (rank F) → ℤ) →+ ZMod p) := Module.Finite.equiv L3.symm
  rw [(L1.trans L2).finrank_eq, Module.finrank_prod, finrank_addMonoidHom_torsion,
    L3.finrank_eq, Module.finrank_fin_fun]
  have hrank : rank F = InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 := by
    rw [rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  rw [hrank]
  have hiff := exists_isPrimitiveRoot_iff_dvd_torsionOrder F p
  by_cases h : p ∣ torsionOrder F
  · have h' : ∃ ζ : F, IsPrimitiveRoot ζ p := hiff.mpr h
    simp only [h, h', ↓reduceIte]
    omega
  · have h' : ¬ ∃ ζ : F, IsPrimitiveRoot ζ p := mt hiff.mp h
    simp only [h, h', ↓reduceIte]
    omega

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Exponents of roots of unity -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] {p : ℕ} [Fact p.Prime]

local notation "A" => AlgebraicClosure F
/-- For a primitive p-th root z in a field and p prime, there is a function to ℤ/pℤ inverting
the map that sends an exponent to the corresponding power of z on p-th roots of unity. The
power map takes sums modulo p to products. -/
public theorem log_pow {B : Type} [Field B] {z : B} (hz : IsPrimitiveRoot z p) :
    ∃ ℓ : B → ZMod p, (∀ a : B, a ^ p = 1 → z ^ (ℓ a).val = a) ∧
      (∀ u v : ZMod p, z ^ (u + v).val = z ^ u.val * z ^ v.val) := by
  let e := fun u : ZMod p => z ^ u.val
  refine ⟨Function.invFun e, fun a ha => ?_, fun u v => ?_⟩
  · obtain ⟨i, hi, hi'⟩ := hz.eq_pow_of_pow_eq_one ha
    apply Function.invFun_eq (f := e)
    exact ⟨(i : ZMod p), by simpa [e, ZMod.val_natCast, Nat.mod_eq_of_lt hi] using hi'⟩
  · rw [ZMod.val_add, ← pow_add]
    simpa only [hz.eq_orderOf] using pow_mod_orderOf z (u.val + v.val)

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Descent of Kummer characters and their restriction to inertia -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField

variable {p : ℕ} [Fact p.Prime]

private lemma extend_character {G : Type} [Group G] (ω : G →* (ZMod p)ˣ) (b : G → ZMod p)
    (hb : ∀ x y, ω x = 1 → ω y = 1 → b (x * y) = b x + b y)
    (hi : ∀ x y, ω y = 1 → b (x⁻¹ * y * x) = b y) :
    ∃ χ : Additive G →+ ZMod p, ∀ x, ω x = 1 → χ (Additive.ofMul x) = b x := by
  classical
  let := Fintype.ofFinite ω.range
  let d := Fintype.card ω.range
  have hd : (d : ZMod p) ≠ 0 := by
    have h : d < p := by
      refine lt_of_le_of_lt (Fintype.card_le_of_injective
        (fun u : ω.range => (u : (ZMod p)ˣ)) Subtype.val_injective) ?_
      rw [Fintype.card_units, ZMod.card]
      exact Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
    exact (ZMod.natCast_eq_zero_iff d p).not.mpr (Nat.not_dvd_of_pos_of_lt Fintype.card_pos h)
  let a := ω.rangeRestrict
  choose t ht using fun u => ω.rangeRestrict_surjective u
  let r (x : G) (u : ω.range) := (t (a x * u))⁻¹ * x * t u
  have hr (x : G) (u : ω.range) : ω (r x u) = 1 := by
    have : a (r x u) = 1 := by simp only [a, r, map_mul, map_inv, ht, mul_assoc, inv_mul_cancel]
    exact congrArg Subtype.val this
  let c (x : G) := (∑ u, b (r x u)) / (d : ZMod p)
  have hc (x y : G) : c (x * y) = c x + c y := by
    have h (u : ω.range) : b (r (x * y) u) = b (r x (a y * u)) + b (r y u) := by
      rw [← hb _ _ (hr _ _) (hr _ _)]
      simp [r, map_mul, mul_assoc]
    have he : ∑ u, b (r x (a y * u)) = ∑ u, b (r x u) :=
      Equiv.sum_comp (Equiv.mulLeft (a y)) (fun u => b (r x u))
    simp only [c, h, Finset.sum_add_distrib, he, add_div]
  refine ⟨{ toFun := fun x => c x.toMul
            map_zero' := by simpa using (hc 1 1).symm
            map_add' := fun x y => hc x.toMul y.toMul }, fun x hx => ?_⟩
  have h (u : ω.range) : b (r x u) = b x := by
    have h' : a x = 1 := Subtype.ext hx
    unfold r
    rw [h', one_mul, hi _ _ hx]
  change c x = b x
  simp only [c, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hd

variable (F : Type) [Field F] (M : Type) [Field M] [Algebra F M]

/-- Let p be prime and a field extension contain a primitive p-th root z and a nonzero w. Suppose
the automorphisms fixing z fix the p-th power of w and every quotient of a conjugate of w by w
raised to the corresponding cyclotomic exponent. Then the exponents of z describing the action of
those automorphisms on w extend to an additive character of the full automorphism group. -/
public lemma character_of_eigenradical {z : M} (hz : IsPrimitiveRoot z p) {w : M} (hw : w ≠ 0)
    (hp : ∀ x : Gal(M/F), x z = z → x (w ^ p) = w ^ p)
    (he : ∀ x y : Gal(M/F), y z = z →
      y (x w / w ^ (hz.autToPow F x : ZMod p).val) = x w / w ^ (hz.autToPow F x : ZMod p).val) :
    ∃ χ : Additive Gal(M/F) →+ ZMod p, ∀ x : Gal(M/F), x z = z →
      z ^ (χ (Additive.ofMul x)).val = x w / w := by
  let ω := hz.autToPow F
  have hk (x : Gal(M/F)) : ω x = 1 ↔ x z = z := by
    rw [← Units.val_inj, Units.val_one, ← hz.autToPow_spec F x]
    constructor
    · intro h
      rw [show hz.autToPow F x = ω x from rfl, h, ZMod.val_one, pow_one]
    · intro h
      exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
        (by rw [ZMod.val_one, pow_one]; exact h))
  obtain ⟨ℓ, hℓ, hadd⟩ := log_pow hz
  let b := fun x : Gal(M/F) => ℓ (x w / w)
  have hb (x : Gal(M/F)) (hx : ω x = 1) : z ^ (b x).val = x w / w := by
    apply hℓ
    rw [div_pow, ← map_pow, hp _ ((hk _).mp hx), div_self (pow_ne_zero _ hw)]
  have add (x y : Gal(M/F)) (hx : ω x = 1) (hy : ω y = 1) : b (x * y) = b x + b y := by
    apply ZMod.val_injective
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    have hr : x (y w / w) = y w / w := by rw [← hb y hy, map_pow, (hk x).mp hx]
    rw [hadd, hb x hx, hb y hy, hb _ (by rw [map_mul, hx, hy, one_mul]), ← hr, map_div₀]
    change x (y w) / w = _
    have h0 := (map_ne_zero x).mpr hw
    field_simp
  have conj (x y : Gal(M/F)) (hy : ω y = 1) : b (x⁻¹ * y * x) = b y := by
    have ht : ω (x⁻¹ * y * x) = 1 := by simp [hy]
    have h := he x y ((hk y).mp hy)
    rw [map_div₀, map_pow, div_eq_div_iff (pow_ne_zero _ ((map_ne_zero y).mpr hw))
      (pow_ne_zero _ hw)] at h
    apply ZMod.val_injective
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    apply x.injective
    rw [hb _ ht, map_div₀, map_pow, ← hz.autToPow_spec F x, ← pow_mul, Nat.mul_comm,
      pow_mul, hb y hy, div_pow]
    change x (x.symm (y (x w))) / x w = _
    rw [AlgEquiv.apply_symm_apply, div_eq_div_iff ((map_ne_zero x).mpr hw) (pow_ne_zero _ hw)]
    exact h.trans (mul_comm _ _)
  obtain ⟨χ, hχ⟩ := extend_character ω b add conj
  refine ⟨χ, fun x hx => ?_⟩
  rw [hχ x ((hk x).mpr hx), hb x ((hk x).mpr hx)]

private lemma eq_of_pow_eq_mod_prime {R : Type} [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] {n : ℕ} {x y : R} (hn : (n : R) ∉ P) (hy : y ∉ P)
    (he : x - y ∈ P) (hp : x ^ n = y ^ n) : x = y := by
  have h := geom_sum₂_mul x y n
  rw [hp, sub_self] at h
  rcases mul_eq_zero.mp h with h | h
  · have h' := congrArg (Ideal.Quotient.mk P) h
    simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.mpr he, geom_sum₂_self, map_zero] at h'
    exact False.elim ((mul_ne_zero (by simpa using Ideal.Quotient.eq_zero_iff_mem.not.mpr hn)
      (pow_ne_zero _ (Ideal.Quotient.eq_zero_iff_mem.not.mpr hy))) h')
  · exact sub_eq_zero.mp h

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Characters from a family of distinct Kummer classes -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField IntermediateField

variable (F K M : Type) [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M]
  [Algebra K M] [IsScalarTower F K M] [IsGalois F K] {p : ℕ} [Fact p.Prime]

private lemma autToPow_map {z : K} (hz : IsPrimitiveRoot z p) (x : Gal(M/F)) :
    (hz.map_of_injective (algebraMap K M).injective).autToPow F x =
      hz.autToPow F (x.restrictNormal K) := by
  have hz' := hz.map_of_injective (algebraMap K M).injective
  apply Units.ext
  apply ZMod.val_injective
  apply hz'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hz'.autToPow_spec F x, ← map_pow, hz.autToPow_spec F, AlgEquiv.restrictNormal_commutes]

private lemma eigenradical_character {z : K} (hz : IsPrimitiveRoot z p)
    (hgen : ∀ x : Gal(K/F), x z = z → x = 1) {w : M} (hw : w ≠ 0) {a : K}
    (ha : w ^ p = algebraMap K M a)
    (he : ∀ x : Gal(K/F), ∃ u : K, x a / a ^ (hz.autToPow F x : ZMod p).val = u ^ p) :
    ∃ χ : Additive Gal(M/F) →+ ZMod p, ∀ x : Gal(M/F),
      x (algebraMap K M z) = algebraMap K M z →
        algebraMap K M z ^ (χ (Additive.ofMul x)).val = x w / w := by
  have hz' := hz.map_of_injective (algebraMap K M).injective
  have hf (x : Gal(M/F)) (hx : x (algebraMap K M z) = algebraMap K M z) (t : K) :
      x (algebraMap K M t) = algebraMap K M t := by
    have h : x.restrictNormal K = 1 := hgen _ ((algebraMap K M).injective
      ((AlgEquiv.restrictNormal_commutes x K z).trans hx))
    rw [← AlgEquiv.restrictNormal_commutes, h]
    rfl
  apply character_of_eigenradical F M hz' hw
  · intro x hx
    rw [ha, hf x hx]
  · intro x y hy
    obtain ⟨u, hu⟩ := he (x.restrictNormal K)
    let t := x w / w ^ (hz'.autToPow F x : ZMod p).val
    have ht : t ^ p = (algebraMap K M u) ^ p := by
      unfold t
      rw [div_pow, ← map_pow x, ← pow_mul, Nat.mul_comm, pow_mul, ha,
        ← AlgEquiv.restrictNormal_commutes, autToPow_map F K M hz x, ← map_pow,
        ← map_div₀, hu, map_pow]
    have ht0 : t ≠ 0 := div_ne_zero ((map_ne_zero x).mpr hw) (pow_ne_zero _ hw)
    have hu0 : (algebraMap K M u) ^ p ≠ 0 := ht ▸ pow_ne_zero _ ht0
    have heq : (t / algebraMap K M u) ^ p = 1 := by rw [div_pow, ht, div_self hu0]
    obtain ⟨i, _, hi⟩ := hz'.eq_pow_of_pow_eq_one heq
    have heq' := (eq_div_iff (show algebraMap K M u ≠ 0 from
      fun h => hu0 (by rw [h, zero_pow (Fact.out : p.Prime).ne_zero]))).mp hi
    change y t = t
    rw [← heq', map_mul, map_pow, hy, hf y hy]

omit [IsGalois F K] [Fact p.Prime] in
private lemma same_character [FiniteDimensional K M] [IsGalois K M] {z : K} {w w' : M}
    (hw : w ≠ 0) (hw' : w' ≠ 0) {a a' : K}
    (ha : w ^ p = algebraMap K M a) (ha' : w' ^ p = algebraMap K M a')
    (he : ∀ x : Gal(M/F), x (algebraMap K M z) = algebraMap K M z → x w / w = x w' / w') :
    ∃ u : K, a / a' = u ^ p := by
  have hfix : w / w' ∈ (⊥ : IntermediateField K M) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro x
    have h := he (x.restrictScalars F) (x.commutes z)
    rw [map_div₀, div_eq_div_iff ((map_ne_zero x).mpr hw') hw']
    exact ((div_eq_div_iff hw hw').mp h).trans (mul_comm _ _)
  obtain ⟨u, hu⟩ := mem_bot.mp hfix
  refine ⟨u, (algebraMap K M).injective ?_⟩
  rw [map_div₀, map_pow, hu, div_pow, ha, ha']

omit [Fact p.Prime] in
private lemma inertia_fixes_radical (P : Ideal (𝓞 M)) [P.IsPrime] (hp : (p : 𝓞 M) ∉ P)
    {x : Gal(M/F)} (hx : x ∈ P.inertia Gal(M/F)) (w : 𝓞 M) (hw : w ∉ P)
    (h : x ((w : M) ^ p) = (w : M) ^ p) : x (w : M) = w := by
  have h' : (x • w) ^ p = w ^ p := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow]
    rw [map_pow] at h
    exact h
  exact congrArg (algebraMap (𝓞 M) M)
    (eq_of_pow_eq_mod_prime P hp hw (Ideal.mem_inertia.mp hx w) h')

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Saturating a family of eigenclasses modulo p-th powers -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

namespace Saturation

variable {p : ℕ} [Fact p.Prime] {G X : Type} [Group G] [CommGroup X]
  [MulDistribMulAction G X]

variable (ω : G →* (ZMod p)ˣ) (B : Subgroup X)

/-- The subgroup of p-th powers of elements of a given subgroup of a commutative group. -/
@[expose] public def pPowers (p : ℕ) (B : Subgroup X) := B.map (powMonoidHom p)

private def Eigen (x : X) : Prop := ∀ g : G, (g • x) / x ^ (ω g : ZMod p).val ∈ pPowers p B

private def Stable (G : Type) [Group G] [MulDistribMulAction G X] (B : Subgroup X) : Prop :=
  ∀ g : G, ∀ x ∈ B, g • x ∈ B

private def Packet (T : Finset X) : Prop :=
  (∀ x ∈ T, x ∈ B) ∧ (∀ x ∈ T, Eigen ω B x) ∧
    ∀ x ∈ T, ∀ y ∈ T, x / y ∈ pPowers p B → x = y

variable {ω B}

omit [Fact p.Prime] in
/-- The subgroup of p-th powers of elements of a subgroup is contained in that subgroup. -/
public theorem pow_le : pPowers p B ≤ B :=
  Subgroup.map_le_iff_le_comap.mpr fun _ hx => B.pow_mem hx p

private theorem Eigen.mul {x y : X} (hx : Eigen ω B x) (hy : Eigen ω B y) : Eigen ω B (x * y) := by
  intro g
  rw [smul_mul', mul_pow, ← div_mul_div_comm]
  exact (pPowers p B).mul_mem (hx g) (hy g)

private theorem Eigen.div {x y : X} (hx : Eigen ω B x) (hy : Eigen ω B y) : Eigen ω B (x / y) := by
  intro g
  rw [smul_div', div_pow, div_div_div_comm]
  exact (pPowers p B).div_mem (hx g) (hy g)

private theorem Eigen.pow {x : X} (hx : Eigen ω B x) (n : ℕ) : Eigen ω B (x ^ n) := by
  intro g
  rw [smul_pow', ← pow_mul, Nat.mul_comm, pow_mul, ← div_pow]
  exact (pPowers p B).pow_mem (hx g) _

private theorem Eigen.mono {C : Subgroup X} {x : X} (hx : Eigen ω B x) (h : B ≤ C) :
    Eigen ω C x := fun g => Subgroup.map_mono h (hx g)

private theorem eq_pow_of_zmod_eq {U : Type} [CommGroup U] (x : U) (hx : x ^ p = 1)
    {m n : ℕ} (h : (m : ZMod p) = n) : x ^ m = x ^ n := by
  have hmod : m % p = n % p := by simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  have per : Function.Periodic (fun t : ℕ => x ^ t) p :=
      fun t => by simp only [pow_add, hx, mul_one]
  exact (per.map_mod_nat m).symm.trans ((congrArg (fun t => x ^ t) hmod).trans (per.map_mod_nat n))

variable [Fintype G]

private def project (ω : G →* (ZMod p)ˣ) (x : X) : X :=
  ∏ g : G, (g • x) ^ (ω g⁻¹ : ZMod p).val

private theorem project_eigen (ω : G →* (ZMod p)ˣ) (hB : Stable G B) {x : X} (hx : x ∈ B) :
    Eigen ω B (project ω x) := by
  let q := QuotientGroup.mk' (pPowers p B)
  intro g
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [map_div, div_eq_one]
  unfold project
  rw [← Finset.prod_pow]
  change q (MulDistribMulAction.toMonoidHom X g (∏ i, (i • x) ^ (ω i⁻¹ : ZMod p).val)) = _
  rw [map_prod, map_prod, map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun i => ?_)
  change q (g • ((i • x) ^ (ω i⁻¹ : ZMod p).val)) =
    q ((((g * i) • x) ^ (ω (g * i)⁻¹ : ZMod p).val) ^ (ω g : ZMod p).val)
  rw [smul_pow', ← mul_smul, ← pow_mul, map_pow, map_pow]
  apply eq_pow_of_zmod_eq (p := p)
  · rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, hB (g * i) x hx, rfl⟩
  · rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← Units.val_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]

private theorem project_mod (ω : G →* (ZMod p)ˣ) {x : X} (hx : x ^ p ∈ B)
    (he : ∀ g, g • x / x ^ (ω g : ZMod p).val ∈ B) :
    QuotientGroup.mk' B (project ω x) = QuotientGroup.mk' B x ^ Fintype.card G := by
  let q := QuotientGroup.mk' B
  have hq : q x ^ p = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hx
  have heq (g : G) : q (g • x) = q x ^ (ω g : ZMod p).val := by
    rw [← map_pow]
    exact QuotientGroup.eq_iff_div_mem.mpr (he g)
  have ht (g : G) : q ((g • x) ^ (ω g⁻¹ : ZMod p).val) = q x := by
    rw [map_pow, heq, ← pow_mul]
    refine (eq_pow_of_zmod_eq (q x) hq (n := 1) ?_).trans (pow_one _)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_one,
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  unfold project
  rw [map_prod]
  exact (Fintype.prod_congr _ _ ht).trans (by rw [Finset.prod_const, Finset.card_univ])

omit [Fintype G] in
private theorem root_eigen (hμ : ∀ z : X, z ^ p = 1 → z ∈ B)
    {x : X} (he : Eigen ω B (x ^ p)) (g : G) : g • x / x ^ (ω g : ZMod p).val ∈ B := by
  obtain ⟨y, hy, he'⟩ := he g
  rw [powMonoidHom_apply, smul_pow', ← pow_mul, Nat.mul_comm, pow_mul, ← div_pow] at he'
  have h : (g • x / x ^ (ω g : ZMod p).val) / y ∈ B :=
    hμ _ (by rw [div_pow, he', div_self'])
  simpa only [div_mul_cancel] using B.mul_mem h hy

omit [Fintype G] in
private theorem stable_sup (hB : Stable G B) {x : X} (he : ∀ g, g • x / x ^ (ω g
    : ZMod p).val ∈ B) :
    Stable G (B ⊔ Subgroup.zpowers x) := by
  intro g y hy
  obtain ⟨b, hb, _, hz, rfl⟩ := Subgroup.mem_sup.mp hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  let C := B ⊔ Subgroup.zpowers x
  have hl : B ≤ C := le_sup_left
  have hr : Subgroup.zpowers x ≤ C := le_sup_right
  have hx : g • x ∈ C := by
    simpa only [div_mul_cancel] using C.mul_mem (hl (he g))
      (C.pow_mem (hr (Subgroup.mem_zpowers x)) (ω g : ZMod p).val)
  rw [smul_mul', smul_zpow']
  exact C.mul_mem (hl (hB _ _ hb)) (C.zpow_mem hx _)

omit [MulDistribMulAction G X] in
private theorem decompose {x y : X} (hx : x ^ p ∈ B) (hy : y ∈ B ⊔ Subgroup.zpowers x) :
    ∃ i : Fin p, y / x ^ i.val ∈ B := by
  obtain ⟨b, hb, _, hz, rfl⟩ := Subgroup.mem_sup.mp hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  let q := QuotientGroup.mk' B
  have hp : q x ^ p = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hx
  let i := (n : ZMod p).val
  refine ⟨⟨i, ZMod.val_lt _⟩, QuotientGroup.eq_iff_div_mem.mp ?_⟩
  change q (b * x ^ n) = q (x ^ i)
  rw [map_mul, show q b = 1 from (QuotientGroup.eq_one_iff _).mpr hb, one_mul,
    map_zpow, map_pow, ← zpow_natCast]
  by_cases h : q x = 1
  · simp [h]
  rw [zpow_eq_zpow_iff_modEq, orderOf_eq_prime hp h, ← ZMod.intCast_eq_intCast_iff]
  simp [i]

private theorem move_packet (hG : ¬ p ∣ Fintype.card G) (hB : Stable G B)
    (hμ : ∀ z : X, z ^ p = 1 → z ∈ B) {T : Finset X} (hT : Packet ω B T)
    {y : X} (hy : y ∉ B) (hp : y ^ p ∈ B) (he : Eigen ω B (y ^ p)) :
    let C := B ⊔ Subgroup.zpowers y
    Stable G C ∧ ∃ T' : Finset X, T'.card = T.card ∧ Packet ω C T' := by
  classical
  intro C
  have hl : B ≤ C := le_sup_left
  have hy' : y ∈ C := Subgroup.zpowers_le.mp le_sup_right
  have hC : Stable G C := stable_sup hB (root_eigen hμ he)
  let w := project ω y
  have hw : w ∈ C := C.prod_mem (fun g _ => C.pow_mem (hC g y hy') _)
  have hw' : Eigen ω C w := project_eigen ω hC hy'
  let π := QuotientGroup.mk' B
  let q := QuotientGroup.mk' (pPowers p C)
  have hpow : π y ^ p = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hp
  have hn : π y ≠ 1 := (QuotientGroup.eq_one_iff _).not.mpr hy
  have ho : orderOf (π w) = p := by
    have h : π w = π y ^ Fintype.card G := project_mod ω hp (root_eigen hμ he)
    rw [h]
    apply orderOf_eq_prime
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hpow, one_pow]
    · rw [Ne, ← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime hpow hn]
      exact hG
  have hsub : pPowers p C ≤ B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj⟩ := decompose hp hx
    have h := B.mul_mem (B.pow_mem hj p) (B.pow_mem hp j.val)
    rwa [div_pow, ← pow_mul, Nat.mul_comm, pow_mul, div_mul_cancel] at h
  let v : T → X ⧸ pPowers p C := fun t => q t.val
  choose r hr using fun u : Set.range v => u.2
  let a (t : T) := (r (Set.rangeFactorization v t)).val
  have ha (t : T) : q (a t) = q t.val := hr _
  have hd (t : T) : ∃ j : Fin p, t.val / (a t * (y ^ j.val) ^ p) ∈ pPowers p B := by
    have ht : t.val / a t ∈ pPowers p C := QuotientGroup.eq_iff_div_mem.mp (ha t).symm
    obtain ⟨x, hx, hx'⟩ := ht
    obtain ⟨j, hj⟩ := decompose hp hx
    refine ⟨j, x / y ^ j.val, hj, ?_⟩
    rw [powMonoidHom_apply] at hx' ⊢
    rw [div_pow, hx', div_mul_eq_div_div]
  choose j hj using hd
  let f (t : T) := t.val * w ^ (j t).val
  have inj {t u : T} (h : f t / f u ∈ pPowers p C) : t = u := by
    have hq : q (f t) = q (f u) := QuotientGroup.eq_iff_div_mem.mpr h
    have hπ : π (f t) = π (f u) := QuotientGroup.eq_iff_div_mem.mpr (hsub h)
    simp only [f, map_mul, map_pow,
      show π t.val = 1 from (QuotientGroup.eq_one_iff _).mpr (hT.1 _ t.2),
      show π u.val = 1 from (QuotientGroup.eq_one_iff _).mpr (hT.1 _ u.2), one_mul] at hπ
    have hju : j t = j u := Fin.ext (pow_injOn_Iio_orderOf
      (show (j t).val < orderOf (π w) by rw [ho]; exact (j t).isLt)
      (show (j u).val < orderOf (π w) by rw [ho]; exact (j u).isLt) hπ)
    simp only [f, hju, map_mul, mul_left_inj] at hq
    have hav : a t = a u := congrArg (fun s : Set.range v => (r s).val) (Subtype.ext hq)
    have h' := (pPowers p B).div_mem (hj t) (hj u)
    rw [hju, hav, div_div_div_cancel_right] at h'
    exact Subtype.ext (hT.2.2 _ t.2 _ u.2 h')
  have hf : Function.Injective f := fun _ _ h =>
      inj (by rw [h, div_self']; exact Subgroup.one_mem _)
  refine ⟨hC, Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf,
    Finset.card_univ, Fintype.card_coe], ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact C.mul_mem (hl (hT.1 _ t.2)) (C.pow_mem hw _)
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact ((hT.2.1 _ t.2).mono hl).mul (hw'.pow _)
  · intro x hx z hz h
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    exact congrArg f (inj h)

private theorem saturate (hG : ¬ p ∣ Fintype.card G) (hB : Stable G B)
    (hμ : ∀ z : X, z ^ p = 1 → z ∈ B) {T : Finset X} (hT : Packet ω B T)
    (R : Finset X) (hr : ∀ y : X, (∃ n : ℕ, 0 < n ∧ y ^ n ∈ B) → ∃ r ∈ R, y / r ∈ B) :
    ∃ T' : Finset X, T'.card = T.card ∧ Packet ω ⊤ T' ∧
      ∀ x ∈ T', ∃ n : ℕ, 0 < n ∧ x ^ n ∈ B := by
  classical
  let rad := fun y : X => ∃ n : ℕ, 0 < n ∧ y ^ n ∈ B
  let good (C : Subgroup X) := B ≤ C ∧ (∀ y ∈ C, rad y) ∧ Stable G C ∧
    ∃ W : Finset X, W.card = T.card ∧ Packet ω C W
  have h0 : good B := ⟨le_rfl, fun y hy => ⟨1, Nat.one_pos, by simpa⟩, hB, T, rfl, hT⟩
  let D (C : Subgroup X) := R.filter (· ∉ C)
  let P := fun n : ℕ => ∃ C, good C ∧ (D C).card = n
  have he : ∃ n, P n := ⟨_, B, h0, rfl⟩
  obtain ⟨C, ⟨hl, hc, hs, W, hw, hW⟩, hmin⟩ := Nat.find_spec he
  refine ⟨W, hw, ⟨fun _ _ => Subgroup.mem_top _, fun x hx => (hW.2.1 x hx).mono le_top, ?_⟩,
    fun x hx => hc _ (hW.1 x hx)⟩
  intro x hx z hz h
  obtain ⟨y, _, hy⟩ := h
  rw [powMonoidHom_apply] at hy
  by_cases hcy : y ∈ C
  · exact hW.2.2 x hx z hz ⟨y, hcy, hy⟩
  have hyp : y ^ p ∈ C := hy.symm ▸ C.div_mem (hW.1 _ hx) (hW.1 _ hz)
  have heig : Eigen ω C (y ^ p) := hy.symm ▸ (hW.2.1 _ hx).div (hW.2.1 _ hz)
  obtain ⟨hst, W', hW', hW''⟩ := move_packet hG hs (fun t ht => hl (hμ _ ht)) hW hcy hyp heig
  let C' := C ⊔ Subgroup.zpowers y
  have hc' : C ≤ C' := le_sup_left
  have hcy' : y ∈ C' := Subgroup.zpowers_le.mp le_sup_right
  have hrad (w : X) (hw : w ∈ C') : rad w := by
    obtain ⟨a, ha, _, hb, rfl⟩ := Subgroup.mem_sup.mp hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    have h : (a * y ^ k) ^ p ∈ C := by
      rw [mul_pow, ← zpow_natCast (y ^ k) p, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
      exact C.mul_mem (C.pow_mem ha _) (C.zpow_mem hyp _)
    obtain ⟨n, hn, hB'⟩ := hc _ h
    exact ⟨p * n, Nat.mul_pos (Fact.out : p.Prime).pos hn, by rw [pow_mul]; exact hB'⟩
  have good' : good C' := ⟨hl.trans hc', hrad, hst, W', hW'.trans hw, hW''⟩
  obtain ⟨r, hrR, hyr⟩ := hr _ (hrad _ hcy')
  have hrC : r ∉ C := fun h => hcy (by simpa only [div_mul_cancel] using C.mul_mem (hl hyr) h)
  have hrC' : r ∈ C' := by simpa only [div_div_cancel] using C'.div_mem hcy' (hc' (hl hyr))
  have hlt : D C' ⊂ D C := by
    refine ⟨fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
      fun h => (Finset.mem_filter.mp hx).2 (hc' h)⟩, fun h => ?_⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hrR, hrC⟩))).2 hrC'
  exact False.elim ((Nat.find_min' he (show P (D C').card from ⟨C', good', rfl⟩)).not_gt
    ((Finset.card_lt_card hlt).trans_eq hmin))

end Saturation

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Bounded representatives of the radical of a subgroup -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

open NumberField

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (e : ι → Kˣ)

omit [NumberField K] in
private theorem reduce_powers (y : Kˣ) (n : ℕ) (hn : 0 < n) (a : ι → ℤ)
    (h : y ^ n = ∏ i, e i ^ a i) :
    ∃ (b : ι → ℤ) (r : ι → ℕ), (∀ i, r i < n) ∧
      (y / (∏ i, e i ^ b i)) ^ n = ∏ i, e i ^ r i := by
  have hpos : (0 : ℤ) < n := by exact_mod_cast hn
  have hnon (i) := Int.emod_nonneg (a i) hpos.ne'
  refine ⟨fun i => a i / n, fun i => (a i % n).toNat,
    fun i => (Int.toNat_lt (hnon i)).mpr (Int.emod_lt_of_pos _ hpos), ?_⟩
  rw [div_pow, h, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast _ (a i % n).toNat, Int.toNat_of_nonneg (hnon i), Int.emod_def,
    zpow_sub, zpow_mul', zpow_natCast, div_eq_mul_inv]

omit [NumberField K] in
private theorem integral_of_product_power (he : ∀ i, IsIntegral ℤ (e i : K))
    {y : Kˣ} {n : ℕ} (hn : 0 < n) (r : ι → ℕ) (hy : y ^ n = ∏ i, e i ^ r i) :
    IsIntegral ℤ (y : K) := by
  apply IsIntegral.of_pow hn
  rw [← Units.val_pow_eq_pow_val, hy, Units.coe_prod]
  exact IsIntegral.prod _ (fun i _ => (he i).pow _)

omit [NumberField K] in
private lemma norm_of_product_power {y : Kˣ} {n : ℕ} (hn : 0 < n) (r : ι → ℕ) (hr : ∀ i, r i < n)
    (hy : y ^ n = ∏ i, e i ^ r i) (φ : K →+* ℂ) :
    ‖φ (y : K)‖ ≤ ∏ i, max 1 ‖φ (e i : K)‖ := by
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hy, Units.coe_prod,
    map_prod, norm_prod, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) (hr i).le)

private theorem finite_representatives (he : ∀ i, IsIntegral ℤ (e i : K))
    (B : Subgroup Kˣ) (hb : ∀ i, e i ∈ B) (hg : ∀ x ∈ B, ∃ a : ι → ℤ, x = ∏ i, e i ^ a i) :
    ∃ R : Finset Kˣ, ∀ y : Kˣ, (∃ n : ℕ, 0 < n ∧ y ^ n ∈ B) → ∃ r ∈ R, y / r ∈ B := by
  classical
  let bound (φ : K →+* ℂ) := ∏ i, max 1 ‖φ (e i : K)‖
  let d := Finset.univ.sup' Finset.univ_nonempty bound
  have hf := (Embeddings.finite_of_norm_le K ℂ d).preimage (Units.val_injective.injOn)
  refine ⟨hf.toFinset, fun y hy => ?_⟩
  obtain ⟨n, hn, h⟩ := hy
  obtain ⟨a, ha⟩ := hg _ h
  obtain ⟨b, r, hr, heq⟩ := reduce_powers e y n hn a ha
  refine ⟨y / (∏ i, e i ^ b i), hf.mem_toFinset.mpr ?_, ?_⟩
  · exact ⟨integral_of_product_power e he hn r heq, fun φ =>
      (norm_of_product_power e hn r hr heq φ).trans (Finset.le_sup' bound (Finset.mem_univ φ))⟩
  · rw [div_div_cancel]
    exact B.prod_mem fun i _ => B.zpow_mem (hb i) _

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## Independent eigenclasses from free orbits -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

variable {p : ℕ} [Fact p.Prime] {G X J : Type} [Group G] [Fintype G] [CommGroup X]
  [MulDistribMulAction G X] [Fintype J]

variable (ω : G →* (ZMod p)ˣ) (u : J → X)

private def orbitProd (n : J → G → ℤ) : X := ∏ j, ∏ g : G, (g • u j) ^ n j g

private def weightExp (a : J → ZMod p) (j : J) (g : G) : ℤ :=
  ((ω g⁻¹ : ZMod p).val : ℤ) * (a j).val

private def orbitGroup (ζ : X) : Subgroup X :=
  Subgroup.closure (insert ζ (Set.range (fun jg : J × G => jg.2 • u jg.1)))

private lemma orbitProd_sub (a b : J → G → ℤ) :
    orbitProd u (a - b) = orbitProd u a / orbitProd u b := by
  simp only [orbitProd, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

private lemma orbitProd_mul (a : J → G → ℤ) (n : ℕ) :
    orbitProd u (fun j g => a j g * n) = orbitProd u a ^ n := by
  simp only [orbitProd, zpow_mul, zpow_natCast, Finset.prod_pow]

private lemma orbitProd_weights (a : J → ZMod p) :
    orbitProd u (weightExp ω a) = ∏ j, project ω (u j) ^ (a j).val := by
  simp only [orbitProd, weightExp, zpow_mul, zpow_natCast, project, Finset.prod_pow]

omit [Fintype G] [Fintype J] in
private lemma orbit_mem (ζ : X) (j : J) (g : G) : g • u j ∈ orbitGroup (G := G) u ζ :=
  Subgroup.subset_closure (Or.inr ⟨(j, g), rfl⟩)

omit [Fintype G] [Fintype J] in
private lemma zeta_mem (ζ : X) : ζ ∈ orbitGroup (G := G) u ζ := Subgroup.subset_closure (Or.inl rfl)

private lemma orbitGroup_repr (ζ : X) (x : X) (h : x ∈ orbitGroup (G := G) u ζ) :
    ∃ (m : ℤ) (a : J → G → ℤ), x = ζ ^ m * orbitProd u a := by
  classical
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨⟨j,g⟩, rfl⟩
    · exact ⟨1, 0, by simp [orbitProd]⟩
    · refine ⟨0, fun j' g' => if j' = j then (if g' = g then 1 else 0) else 0, ?_⟩
      simp [orbitProd, apply_ite]
  | one => exact ⟨0, 0, by simp [orbitProd]⟩
  | mul x y _ _ ih jh =>
    obtain ⟨m, a, rfl⟩ := ih
    obtain ⟨n, b, rfl⟩ := jh
    exact ⟨m+n, a+b,
      by simp only [orbitProd, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]; ac_rfl⟩
  | inv x _ ih =>
    obtain ⟨m, a, rfl⟩ := ih
    exact ⟨-m, -a, by simp [orbitProd, Finset.prod_inv_distrib, mul_comm]⟩

omit [Fintype G] [Fintype J] in
private lemma orbitGroup_stable {ζ : X} (hζ : ∀ g : G, g • ζ ∈ Subgroup.zpowers ζ) :
    Stable G (orbitGroup (G := G) u ζ) := by
  intro g x hx
  let B := orbitGroup (G := G) u ζ
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨⟨j,t⟩, rfl⟩
    · exact (show Subgroup.zpowers x ≤ B from Subgroup.zpowers_le.mpr (zeta_mem u x)) (hζ g)
    · change g • t • u j ∈ B
      rw [← mul_smul]
      exact orbit_mem u _ j _
  | one => rw [smul_one]; exact B.one_mem
  | mul _ _ _ _ ih jh => rw [smul_mul']; exact B.mul_mem ih jh
  | inv _ _ ih => rw [smul_inv']; exact B.inv_mem ih

private def OrbitIndependent (ζ : X) : Prop :=
  ∀ n : J → G → ℤ, orbitProd u n ∈ Subgroup.zpowers ζ →
    ∀ j, (∀ g, n j g = n j 1) ∧ (ω = 1 → n j 1 = 0)

private lemma separate_weights (ζ : X) (hi : OrbitIndependent ω u ζ)
    (a b : J → ZMod p) (t : J → G → ℤ)
    (h : orbitProd u (weightExp ω a - weightExp ω b - fun j g => t j g * p) ∈
       Subgroup.zpowers ζ) : a = b := by
  let n := weightExp ω a - weightExp ω b - fun j g => t j g * p
  funext j
  have hn (g : G) : (n j g : ZMod p) = (ω g⁻¹ : ZMod p) * (a j - b j) := by
    simp only [n, Pi.sub_apply, weightExp, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, sub_zero, mul_sub]
  have he : (n j 1 : ZMod p) = a j - b j := by rw [hn, inv_one, map_one, Units.val_one, one_mul]
  by_contra hne
  have ht : ω = 1 := by
    ext g
    have heq : (ω g : ZMod p) * (a j - b j) = (1 : ZMod p) * (a j - b j) := by
      have h' := hn g⁻¹
      have h1 : n j g⁻¹ = n j 1 := (hi _ h j).1 _
      rw [inv_inv, h1, he] at h'
      rw [one_mul]
      exact h'.symm
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne) heq
  have hzero : n j 1 = 0 := (hi _ h j).2 ht
  rw [hzero, Int.cast_zero] at he
  exact hne (sub_eq_zero.mp he.symm)

private lemma eigenpacket (ζ : X) (hζ : ∀ g : G, g • ζ ∈ Subgroup.zpowers ζ)
    (hn : ζ ∉ pPowers p (⊤ : Subgroup X))
    (he : Eigen ω (orbitGroup (G := G) u ζ) ζ) (hi : OrbitIndependent ω u ζ) :
    ∃ T : Finset X, T.card = p ^ (Fintype.card J + 1) ∧ Packet ω (orbitGroup (G := G) u ζ) T := by
  classical
  let B := orbitGroup (G := G) u ζ
  let v (a : J → ZMod p) := orbitProd u (weightExp ω a)
  let f (i : (J → ZMod p) × ZMod p) := ζ ^ i.2.val * v i.1
  have hsep (i j) (h : f i / f j ∈ pPowers p B) : i = j := by
    obtain ⟨x, hx, hpow⟩ := h
    rw [powMonoidHom_apply] at hpow
    obtain ⟨m, t, rfl⟩ := orbitGroup_repr u ζ x hx
    have hr : orbitProd u (weightExp ω i.1 - weightExp ω j.1 - fun k g => t k g * p) ∈
        Subgroup.zpowers ζ := by
      rw [orbitProd_sub, orbitProd_sub, orbitProd_mul]
      change v i.1 / v j.1 / orbitProd u t ^ p ∈ _
      unfold f at hpow
      rw [mul_pow, ← div_mul_div_comm] at hpow
      refine Subgroup.mem_zpowers_iff.mpr ⟨m * p - (i.2.val - (j.2.val : ℤ)), ?_⟩
      rw [zpow_sub, zpow_mul, zpow_natCast, zpow_sub, zpow_natCast, zpow_natCast]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, mul_comm (v i.1 / v j.1)]
      exact hpow
    have heq := separate_weights ω u ζ hi _ _ t hr
    have h' : ζ ^ i.2.val / ζ ^ j.2.val ∈ pPowers p (⊤ : Subgroup X) := by
      have H : f i / f j ∈ pPowers p (⊤ : Subgroup X) :=
        ⟨_, Subgroup.mem_top _, hpow⟩
      simpa only [f, heq, mul_div_mul_right_eq_div] using H
    let q := QuotientGroup.mk' (pPowers p (⊤ : Subgroup X))
    have hq : q ζ ^ p = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨ζ, Subgroup.mem_top _, rfl⟩
    have ho := orderOf_eq_prime hq ((QuotientGroup.eq_one_iff _).not.mpr hn)
    have hv : q (ζ ^ i.2.val) = q (ζ ^ j.2.val) := QuotientGroup.eq_iff_div_mem.mpr h'
    rw [map_pow, map_pow] at hv
    exact Prod.ext heq (ZMod.val_injective p (pow_injOn_Iio_orderOf
      (by rw [Set.mem_Iio, ho]; exact ZMod.val_lt _)
        (by rw [Set.mem_Iio, ho]; exact ZMod.val_lt _) hv))
  have hinj : Function.Injective f := fun _ _ h => hsep _ _ (by
    rw [h, div_self']; exact (pPowers p B).one_mem)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, ZMod.card, pow_succ]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact B.mul_mem (B.pow_mem (zeta_mem u ζ) _) (B.prod_mem fun j _ => B.prod_mem fun g _ =>
      B.zpow_mem (orbit_mem u ζ j g) _)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply (he.pow _).mul
    unfold v
    rw [orbitProd_weights]
    intro g
    change MulDistribMulAction.toMonoidHom X g _ / _ ∈ _
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    exact (pPowers p B).prod_mem fun j _ => ((project_eigen ω (orbitGroup_stable u hζ)
      (show u j ∈ B by simpa using orbit_mem u ζ j (1 : G))).pow (i.1 j).val) g
  · intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hsep i j h)

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## Integral representatives of orbit radicals -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

open NumberField

variable {p : ℕ} [Fact p.Prime] {G J K : Type} [Group G] [Fintype G]
  [Field K] [NumberField K] [MulDistribMulAction G Kˣ] [Fintype J]
  (ω : G →* (ZMod p)ˣ) (u : J → Kˣ) (ζ : Kˣ)

private abbrev generators : Option (J × G) → Kˣ
  | none => ζ
  | some (j, g) => g • u j

omit [NumberField K] [Fintype G] [Fintype J] in
private lemma generators_mem (i : Option (J × G)) : generators u ζ i ∈ orbitGroup (G := G) u ζ := by
  cases i with
  | none => exact zeta_mem u ζ
  | some v => exact orbit_mem u ζ v.1 v.2

omit [NumberField K] in
private lemma generators_repr (x : Kˣ) (hx : x ∈ orbitGroup (G := G) u ζ) :
    ∃ a : Option (J × G) → ℤ, x = ∏ i, generators u ζ i ^ a i := by
  obtain ⟨m, n, rfl⟩ := orbitGroup_repr u ζ _ hx
  refine ⟨fun i => i.elim m (fun j => n j.1 j.2), ?_⟩
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  rfl

omit [NumberField K] in
private theorem integral_representative {ι : Type} [Fintype ι] (e : ι → Kˣ)
    (he : ∀ i, IsIntegral ℤ (e i : K)) {P : Set (Ideal (𝓞 K))} (hP : ∀ I ∈ P, I.IsPrime)
    (hs : ∀ i (I : Ideal (𝓞 K)), I ∈ P → (⟨e i, he i⟩ : 𝓞 K) ∉ I)
    {x : Kˣ} {n : ℕ} (hn : 0 < n) (a : ι → ℤ) (ha : x ^ n = ∏ i, e i ^ a i) :
    ∃ y : Kˣ, ∃ h : IsIntegral ℤ (y : K), (∀ I ∈ P, (⟨y, h⟩ : 𝓞 K) ∉ I) ∧
      y / x ∈ pPowers p ⊤ := by
  obtain ⟨b, r, -, hr⟩ := reduce_powers e x n hn a ha
  let z := ∏ i, e i ^ b i
  let t := ∏ i, e i ^ (b i % p).toNat
  have ht : IsIntegral ℤ (t : K) := by
    unfold t
    rw [Units.coe_prod]
    exact IsIntegral.prod _ (fun i _ => (he i).pow _)
  have hh := integral_of_product_power e he hn r hr
  refine ⟨x / z * t, hh.mul ht, ?_, ?_⟩
  · let w : 𝓞 K := ⟨((x / z : Kˣ) : K), hh⟩
    let s : 𝓞 K := ⟨t, ht⟩
    let f (i) : 𝓞 K := ⟨e i, he i⟩
    have hw : w ^ n = ∏ i, f i ^ r i := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_prod]
      simp only [map_pow]
      have h := congrArg Units.val hr
      rw [Units.val_pow_eq_pow_val, Units.coe_prod] at h
      exact h
    have hs' : s = ∏ i, f i ^ (b i % p).toNat := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_prod]
      simp only [map_pow]
      exact Units.coe_prod _ _
    intro I hI h
    have := hP I hI
    have hpw (k : ι → ℕ) : (∏ i, f i ^ k i) ∉ I := by
      intro hmem
      obtain ⟨j, _, hj⟩ := this.prod_mem_iff.mp hmem
      exact hs j I hI (this.mem_of_pow_mem _ hj)
    change w * s ∈ I at h
    rcases this.mem_or_mem h with h' | h'
    · exact hpw r (hw ▸ I.pow_mem_of_mem h' n hn)
    · exact hpw _ (hs' ▸ h')
  · have htp : t / z = (∏ i, e i ^ (-(b i / p))) ^ p := by
      unfold t z
      rw [← Finset.prod_div_distrib, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      have hnz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hnz),
        Int.emod_def, ← zpow_natCast _ p, ← zpow_mul, div_eq_mul_inv, ← zpow_sub]
      congr 1
      ring
    rw [mul_div_right_comm, div_right_comm, div_self', one_div, inv_mul_eq_div, htp]
    exact ⟨_, Subgroup.mem_top _, rfl⟩

omit [NumberField K] [Fintype G] in
private lemma eigen_of_div {x y : Kˣ} (h : y / x ∈ pPowers p ⊤) (hx : Eigen ω ⊤ x)
    : Eigen ω ⊤ y := by
  obtain ⟨b, _, hb⟩ := h
  rw [powMonoidHom_apply] at hb
  have hbe : Eigen ω ⊤ (b ^ p) := by
    intro g
    rw [smul_pow', ← pow_mul, Nat.mul_comm, pow_mul, ← div_pow]
    exact ⟨_, Subgroup.mem_top _, rfl⟩
  rw [hb] at hbe
  simpa only [div_mul_cancel] using hbe.mul hx

private theorem integral_packet (hG : ¬ p ∣ Fintype.card G)
    (hζ : ∀ g : G, g • ζ ∈ Subgroup.zpowers ζ) (hn : ζ ∉ pPowers p (⊤ : Subgroup Kˣ))
    (he : Eigen ω (orbitGroup (G := G) u ζ) ζ) (hi : OrbitIndependent ω u ζ)
    (hμ : ∀ y : Kˣ, y ^ p = 1 → y ∈ orbitGroup (G := G) u ζ)
    (hint : ∀ i : Option (J × G), IsIntegral ℤ (generators u ζ i : K))
    {P : Set (Ideal (𝓞 K))} (hP : ∀ I ∈ P, I.IsPrime)
    (hs : ∀ i (I : Ideal (𝓞 K)), I ∈ P → (⟨generators u ζ i, hint i⟩ : 𝓞 K) ∉ I) :
    ∃ T : Finset Kˣ, T.card = p ^ (Fintype.card J + 1) ∧ Packet ω ⊤ T ∧
      ∀ x ∈ T, ∃ h : IsIntegral ℤ (x : K), ∀ I ∈ P, (⟨x, h⟩ : 𝓞 K) ∉ I := by
  classical
  obtain ⟨T, hT, ht⟩ := eigenpacket ω u ζ hζ hn he hi
  obtain ⟨R, hR⟩ := finite_representatives (generators u ζ) hint _ (generators_mem u ζ)
    (generators_repr u ζ)
  obtain ⟨W, hw, hw', hwr⟩ := saturate hG (orbitGroup_stable u hζ) hμ ht R hR
  have hex (x : W) : ∃ y : Kˣ, ∃ h : IsIntegral ℤ (y : K),
      (∀ I ∈ P, (⟨y, h⟩ : 𝓞 K) ∉ I) ∧ y / x.val ∈ pPowers p ⊤ := by
    obtain ⟨n, hn, h⟩ := hwr _ x.2
    obtain ⟨a, ha⟩ := generators_repr u ζ _ h
    exact integral_representative _ hint hP hs hn a ha
  choose f hfi hfs hf using hex
  have hinj (x y : W) (heq : f x / f y ∈ pPowers p ⊤) : x = y := by
    let q := QuotientGroup.mk' (pPowers p (⊤ : Subgroup Kˣ))
    have heq' (t : W) : q (f t) = q t.val := QuotientGroup.eq_iff_div_mem.mpr (hf t)
    have hq : q (f x) = q (f y) := QuotientGroup.eq_iff_div_mem.mpr heq
    rw [heq', heq'] at hq
    exact Subtype.ext (hw'.2.2 _ x.2 _ y.2 (QuotientGroup.eq_iff_div_mem.mp hq))
  have hi' : Function.Injective f := fun x y h =>
      hinj _ _ (by rw [h, div_self']; exact Subgroup.one_mem _)
  refine ⟨Finset.univ.image f, ?_, ⟨fun _ _ => Subgroup.mem_top _, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hi', Finset.card_univ, Fintype.card_coe, hw, hT]
  · intro x hx
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    exact eigen_of_div ω (hf x) (hw'.2.1 _ x.2)
  · intro x hx y hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (hinj _ _ h)
  · intro x hx
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hfi x, hfs x⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## The torsion eigenclass of the units -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

open NumberField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem primitive_lift {z w : K} (hz : IsPrimitiveRoot z p) {n : ℕ} (hw : w ^ (p ^ n) = z) :
    IsPrimitiveRoot w (p ^ (n + 1)) := by
  have hp : p.Prime := Fact.out
  have h : w ^ (p ^ (n + 1)) = 1 := by rw [pow_succ, pow_mul, hw, hz.pow_eq_one]
  obtain ⟨m, hm, he⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h)
  have hm' : n < m := by
    by_contra! hmn
    exact hz.ne_one hp.one_lt (hw.symm.trans (orderOf_dvd_iff_pow_eq_one.mp
      (he.symm ▸ Nat.pow_dvd_pow p hmn)))
  rw [← show m = n + 1 from by omega, ← he]
  exact IsPrimitiveRoot.orderOf w

variable [NumberField K]

private theorem highest_root {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ (w : Kˣ) (n : ℕ), (w : K) ^ (p ^ n) = z ∧ IsPrimitiveRoot (w : K) (p ^ (n + 1)) ∧
      w ∉ pPowers p (⊤ : Subgroup Kˣ) := by
  classical
  let P (n : ℕ) := ∃ w : K, w ^ (p ^ n) = z
  have hb (n : ℕ) (hn : P n) : n ≤ Units.torsionOrder K := by
    obtain ⟨w, hw⟩ := hn
    have h := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (primitive_lift hz hw)
    exact le_trans (Nat.le_succ _) (le_trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      (Nat.le_of_dvd (Units.torsionOrder_pos K) h))
  have h0 : P 0 := ⟨z, by simp⟩
  let n := Nat.findGreatest P (Units.torsionOrder K)
  obtain ⟨w, hw⟩ := Nat.findGreatest_spec (hb 0 h0) h0
  have hprim := primitive_lift hz hw
  refine ⟨Units.mk0 w (hprim.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)),
    n, hw, hprim, ?_⟩
  rintro ⟨y, -, hy⟩
  have he : (y : K) ^ p = w := congrArg Units.val hy
  have h1 : P (n+1) := ⟨y, by rw [pow_succ', pow_mul, he]; exact hw⟩
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self n) (hb _ h1) h1

variable (F : Type) [Field F] [Algebra F K]

omit [NumberField K] in
private theorem torsion_eigen {z : K} (hz : IsPrimitiveRoot z p) {w : Kˣ} {n : ℕ}
    (hw : (w : K) ^ (p ^ n) = z) (hprim : IsPrimitiveRoot (w : K) (p ^ (n + 1))) :
    Eigen (hz.autToPow F) (Subgroup.zpowers w) w := by
  intro g
  let i := (hz.autToPow F g : ZMod p).val
  let u : Kˣ := (g • w) / w ^ i
  have h : (u : K) ^ (p ^ n) = 1 := by
    rw [show u = (g • w) / w ^ i from rfl, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
    change (g (w : K) / (w : K) ^ i) ^ (p ^ n) = 1
    rw [div_pow, ← map_pow, ← pow_mul, Nat.mul_comm i, pow_mul, hw, hz.autToPow_spec F]
    exact div_self ((map_ne_zero g).mpr (hz.ne_zero (Fact.out : p.Prime).ne_zero))
  have hwp : IsPrimitiveRoot ((w : K) ^ p) (p ^ n) :=
    IsPrimitiveRoot.pow (pow_pos (Fact.out : p.Prime).pos _) hprim (pow_succ' p n)
  obtain ⟨j, _, hj⟩ := hwp.eq_pow_of_pow_eq_one h
  refine ⟨w ^ j, Subgroup.pow_mem _ (Subgroup.mem_zpowers w) j, ?_⟩
  apply Units.ext
  change ((w : K) ^ j) ^ p = (u : K)
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact hj

omit [NumberField K] in
private theorem roots_mem {z : K} (hz : IsPrimitiveRoot z p) {w : Kˣ} {n : ℕ}
    (hw : (w : K) ^ (p ^ n) = z) {y : Kˣ} (hy : y ^ p = 1) : y ∈ Subgroup.zpowers w := by
  obtain ⟨j, _, hj⟩ := hz.eq_pow_of_pow_eq_one (ξ := (y : K)) (congrArg Units.val hy)
  have he : (w ^ (p ^ n)) ^ j = y := Units.ext (by
    change ((w : K) ^ (p ^ n)) ^ j = (y : K)
    rw [hw, hj])
  exact he ▸ Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers w) _) _

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## Relations among units small off a chosen infinite place -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

open NumberField

variable {K I : Type} [Field K] [NumberField K] [Fintype I]
    (u : I → Kˣ) (v : I → InfinitePlace K)

private def absHom (w : InfinitePlace K) : Kˣ →* ℝ :=
  w.1.toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom K)

omit [NumberField K] in
private lemma small_prod (h : ∀ i, ∀ w : InfinitePlace K, w ≠ v i → w (u i : K) < 1)
    (n : I → ℕ) (hn : ∃ i, 0 < n i) (w : InfinitePlace K) (hw : ∀ i, 0 < n i → w ≠ v i) :
    w ((∏ i, u i ^ n i : Kˣ) : K) < 1 := by
  change absHom w (∏ i, u i ^ n i) < 1
  rw [map_prod, ← Finset.prod_const_one (s := Finset.univ (α := I))]
  refine Finset.prod_lt_prod₀ (fun i _ => InfinitePlace.pos_iff.mpr (u i ^ n i).ne_zero) ?_ ?_
  · intro i _
    cases eq_zero_or_pos (n i) with
    | inl h0 => rw [h0, pow_zero, map_one]
    | inr hp =>
      rw [map_pow]
      exact (pow_lt_one₀ (InfinitePlace.pos_iff.mpr (u i).ne_zero).le (h i w (hw i hp)) hp.ne').le
  · obtain ⟨i, hi⟩ := hn
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [map_pow]
    exact pow_lt_one₀ (InfinitePlace.pos_iff.mpr (u i).ne_zero).le (h _ w (hw _ hi)) hi.ne'

omit [NumberField K] in
private lemma abs_torsion {x : Kˣ} (hx : IsOfFinOrder x) (w : InfinitePlace K) :
    w (x : K) = 1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  apply (pow_left_inj₀ (InfinitePlace.pos_iff.mpr x.ne_zero).le zero_le_one hn.ne').mp
  change (absHom w x) ^ n = _
  rw [← map_pow, h, map_one, one_pow]

omit [NumberField K] in
private lemma abs_prod_eq (n : I → ℤ) (ht : IsOfFinOrder (∏ i, u i ^ n i)) (w : InfinitePlace K) :
    w ((∏ i, u i ^ (n i).toNat : Kˣ) : K) =
      w ((∏ i, u i ^ (-n i).toNat : Kˣ) : K) := by
  have h : (∏ i, u i ^ (n i).toNat) / (∏ i, u i ^ (-n i).toNat) = ∏ i, u i ^ n i := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast_sub_natCast, Int.toNat_sub_toNat_neg]
  rw [← h] at ht
  have e : absHom w ((∏ i, u i ^ (n i).toNat) / ∏ i, u i ^ (-n i).toNat) = 1 :=
    abs_torsion ht w
  have e' := congrArg (absHom w) (div_mul_cancel (∏ i, u i ^ (n i).toNat)
    (∏ i, u i ^ (-n i).toNat))
  rw [map_mul, e, one_mul] at e'
  exact e'.symm

private lemma no_mixed_sign (hinj : Function.Injective v)
    (hint : ∀ i, IsIntegral ℤ (u i : K))
    (h : ∀ i, ∀ w : InfinitePlace K, w ≠ v i → w (u i : K) < 1)
    (n : I → ℤ) (ht : IsOfFinOrder (∏ i, u i ^ n i)) :
    ¬ ((∃ i, 0 < n i) ∧ (∃ j, n j < 0)) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  let t := ∏ i, u i ^ (n i).toNat
  have ht' : IsIntegral ℤ (t : K) := by
    unfold t
    rw [Units.coe_prod]
    exact IsIntegral.prod _ fun i _ => (hint i).pow _
  have hsmall (w : InfinitePlace K) : w (t : K) < 1 := by
    by_cases hw : ∀ k, 0 < (n k).toNat → w ≠ v k
    · exact small_prod u v h (fun k => (n k).toNat) ⟨i, by omega⟩ w hw
    push Not at hw
    obtain ⟨k, hk, rfl⟩ := hw
    unfold t
    rw [abs_prod_eq u n ht]
    refine small_prod u v h (fun k => (-n k).toNat) ⟨j, by omega⟩ _ ?_
    intro l hl he
    obtain rfl := hinj he
    omega
  let a : 𝓞 K := ⟨t, ht'⟩
  have ha : a ≠ 0 := fun e => t.ne_zero (congrArg (algebraMap (𝓞 K) K) e)
  exact (hsmall (v i)).not_ge (InfinitePlace.one_le_of_lt_one ha fun _ _ => hsmall _)

private lemma zero_if_omitted (hinj : Function.Injective v) (hint : ∀ i, IsIntegral ℤ (u i : K))
    (h : ∀ i, ∀ w : InfinitePlace K, w ≠ v i → w (u i : K) < 1)
    (n : I → ℤ) (ht : IsOfFinOrder (∏ i, u i ^ n i))
    (w : InfinitePlace K) (hw : ∀ i, w ≠ v i) : ∀ i, n i = 0 := by
  have he := abs_prod_eq u n ht w
  have hsign := no_mixed_sign u v hinj hint h n ht
  intro i
  rcases lt_trichotomy (n i) 0 with hi | hi | hi
  · have hp : ∀ k, (n k).toNat = 0 := fun k => by
      have hk : ¬ 0 < n k := fun h' => hsign ⟨⟨k, h'⟩, ⟨i, hi⟩⟩
      omega
    have hl := small_prod u v h (fun j => (-n j).toNat) ⟨i, by omega⟩ w (fun j _ => hw j)
    rw [← he] at hl
    simp [hp] at hl
  · exact hi
  · have hp : ∀ k, (-n k).toNat = 0 := fun k => by
      have hk : ¬ n k < 0 := fun h' => hsign ⟨⟨i, hi⟩, ⟨k, h'⟩⟩
      omega
    have hl := small_prod u v h (fun j => (n j).toNat) ⟨i, by omega⟩ w (fun j _ => hw j)
    rw [he] at hl
    simp [hp] at hl

variable {F : Type} [Field F] [Algebra F K] [Fintype Gal(K/F)] {J : Type} [Fintype J]

omit [NumberField K] in
private lemma translate_orbit (a : J → Kˣ) (n : J → Gal(K/F) → ℤ) (g : Gal(K/F)) :
    orbitProd a (fun j t => n j (g * t)) = g⁻¹ • orbitProd a n := by
  unfold orbitProd
  let φ := MulDistribMulAction.toMonoidHom Kˣ g⁻¹
  change _ = φ _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun t => ?_)
  change _ = g⁻¹ • (((g * t) • a j) ^ n j (g * t))
  rw [smul_zpow', ← mul_smul, inv_mul_cancel_left]

private lemma constant_orbit (a : J → Kˣ) (r : J × Gal(K/F) → InfinitePlace K)
    (hinj : Function.Injective r)
    (hint : ∀ j g, IsIntegral ℤ (((g : Gal(K/F)) • a j : Kˣ) : K))
    (h : ∀ j g, ∀ w : InfinitePlace K, w ≠ r (j,g) → w ((g • a j : Kˣ) : K) < 1)
    (n : J → Gal(K/F) → ℤ) (ht : IsOfFinOrder (orbitProd a n)) :
    ∀ j g, n j g = n j 1 := by
  intro j g
  let v (z : J × Gal(K/F)) := z.2 • a z.1
  let d (i : J) (t : Gal(K/F)) := n i (g * t) - n i t
  have hd : IsOfFinOrder (∏ z, v z ^ d z.1 z.2) := by
    rw [Fintype.prod_prod_type]
    change IsOfFinOrder (orbitProd a ((fun i t => n i (g * t)) - n))
    rw [orbitProd_sub, translate_orbit]
    obtain ⟨m, hm, hm'⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by
      rw [div_pow, ← smul_pow', hm', smul_one, div_self']⟩
  have he := no_mixed_sign v r hinj (fun z => hint z.1 z.2) (fun z => h z.1 z.2)
    (fun z => d z.1 z.2) hd
  have hz : ∑ t, d j t = 0 := by
    have e : ∑ t, n j (g * t) = ∑ t, n j t := Equiv.sum_comp (Equiv.mulLeft g) (n j)
    simp only [d, Finset.sum_sub_distrib, e, sub_self]
  have h0 : d j 1 = 0 := by
    rcases lt_trichotomy (d j 1) 0 with h1 | h1 | h1
    · have hle (t : Gal(K/F)) : d j t ≤ 0 := le_of_not_gt fun h' =>
        he ⟨⟨(j,t), h'⟩, ⟨(j,1), h1⟩⟩
      exact False.elim ((Finset.sum_neg' (fun t _ => hle t) ⟨1, Finset.mem_univ _, h1⟩).ne hz)
    · exact h1
    · have hle (t : Gal(K/F)) : 0 ≤ d j t := le_of_not_gt fun h' =>
        he ⟨⟨(j,1), h1⟩, ⟨(j,t), h'⟩⟩
      exact False.elim ((Finset.sum_pos' (fun t _ => hle t) ⟨1, Finset.mem_univ _, h1⟩).ne' hz)
  simpa [d, sub_eq_zero] using h0

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## Free orbits of infinite places and associated units -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

open NumberField InfinitePlace

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {p : ℕ} [Fact p.Prime]

private lemma select_places {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ S : Finset (InfinitePlace F),
      Module.finrank ℚ F ≤ S.card + 1 + Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) ∧
      (∀ v ∈ S, v.IsComplex) ∧ (hz.autToPow F = 1 → ∃ v, v ∉ S) := by
  classical
  let S := Finset.univ.filter (fun v : InfinitePlace F => v.IsComplex)
  have hcard : S.card = nrComplexPlaces F := by
    unfold nrComplexPlaces
    rw [Fintype.card_subtype]
  have h := card_add_two_mul_card_eq_rank F
  have hc (v) (hv : v ∈ S) : v.IsComplex := (Finset.mem_filter.mp hv).2
  rw [finrank_addMonoidHom_units]
  by_cases hζ : ∃ ζ : F, IsPrimitiveRoot ζ p
  · let w := Classical.arbitrary (InfinitePlace F)
    refine ⟨S.erase w, ?_, fun v hv => hc v (Finset.mem_of_mem_erase hv),
      fun _ => ⟨w, Finset.notMem_erase _ _⟩⟩
    rw [ite_eq_left hζ]
    have hle : S.card ≤ (S.erase w).card + 1 := by
      by_cases hw : w ∈ S
      · exact (Finset.card_erase_add_one hw).symm.le
      · rw [Finset.erase_eq_of_notMem hw]; omega
    omega
  · refine ⟨S, by omega, hc, fun hω => (hζ ?_).elim⟩
    have hfix : z ∈ (⊥ : IntermediateField F K) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro x
      rw [← hz.autToPow_spec F x, hω, MonoidHom.one_apply, Units.val_one, ZMod.val_one, pow_one]
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hfix
    exact ⟨w, IsPrimitiveRoot.of_map_of_injective (f := algebraMap F K)
      (hw.symm ▸ hz) (algebraMap F K).injective⟩

omit [NumberField F] [NumberField K] in
private lemma label_injective {S : Finset (InfinitePlace F)} (hc : ∀ v ∈ S, v.IsComplex)
    (t : InfinitePlace F → InfinitePlace K) (ht : ∀ v, (t v).comap (algebraMap F K) = v) :
    Function.Injective (fun a : S × Gal(K/F) => a.2 • t a.1) := by
  have he (g : Gal(K/F)) (v : InfinitePlace F) : (g • t v).comap (algebraMap F K) = v :=
    (InfinitePlace.mem_orbit_iff.mp ⟨g, rfl⟩).symm.trans (ht v)
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  change x • t a.val = y • t b.val at h
  have hab : a = b := Subtype.ext ((he x _).symm.trans
    ((congrArg (fun w => InfinitePlace.comap w (algebraMap F K)) h).trans (he y _)))
  subst b
  have hun : (t a.val).IsUnramified F := isUnramified_iff.mpr
    (Or.inr (by rw [ht]; exact hc _ a.2))
  have hxy : y⁻¹ * x ∈ MulAction.stabilizer Gal(K/F) (t a.val) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  rw [hun.stabilizer_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hxy
  rw [hxy]

private lemma arch_orbits {z : K} (hz : IsPrimitiveRoot z p) (ζ : Kˣ) (hζ : IsOfFinOrder ζ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Kˣ),
      Module.finrank ℚ F ≤ Fintype.card J + 1 +
        Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) ∧
      OrbitIndependent (hz.autToPow F) u ζ ∧
      ∀ j (g : Gal(K/F)), ∃ t : (𝓞 K)ˣ, (t : K) = ((g • u j : Kˣ) : K) := by
  classical
  obtain ⟨S, hcard, hc, ho⟩ := select_places F K hz
  choose t ht using fun v : InfinitePlace F => InfinitePlace.comap_surjective (K := K) v
  choose a ha using fun j : S => Units.dirichletUnitTheorem.exists_unit K (t j.val)
  let u (j : S) := Units.map (algebraMap (𝓞 K) K).toMonoidHom (a j)
  let r (i : S × Gal(K/F)) := i.2 • t i.1.val
  have hunit (j : S) (g : Gal(K/F)) : ∃ b : (𝓞 K)ˣ, (b : K) = ((g • u j : Kˣ) : K) :=
    ⟨Units.map (MulSemiringAction.toRingHom Gal(K/F) (𝓞 K) g).toMonoidHom (a j), rfl⟩
  have hint (j : S) (g : Gal(K/F)) : IsIntegral ℤ ((g • u j : Kˣ) : K) := by
    obtain ⟨b, hb⟩ := hunit j g
    rw [← hb]
    exact b.val.2
  have hsmall (j : S) (g : Gal(K/F)) (w : InfinitePlace K) (hw : w ≠ r (j, g)) :
      w ((g • u j : Kˣ) : K) < 1 := by
    have he : g⁻¹ • w ≠ t j.val := fun h => hw (inv_smul_eq_iff.mp h)
    have h := ha j _ he
    exact (Real.log_neg_iff (InfinitePlace.pos_iff.mpr (g • u j : Kˣ).ne_zero)).mp h
  refine ⟨S, inferInstance, u, by rwa [Fintype.card_coe], ?_, hunit⟩
  intro n hn j
  have htor : IsOfFinOrder (orbitProd u n) := hζ.of_mem_zpowers hn
  have hi : Function.Injective r := label_injective F K hc t ht
  refine ⟨constant_orbit u r hi hint hsmall n htor j, fun hω => ?_⟩
  obtain ⟨v, hv⟩ := ho hω
  have hv' (i : S × Gal(K/F)) : t v ≠ r i := by
    intro h
    have e : (t i.1.val).comap (algebraMap F K) = (t v).comap (algebraMap F K) :=
      InfinitePlace.mem_orbit_iff.mp ⟨i.2, h.symm⟩
    have he : i.1.val = v := (ht _).symm.trans (e.trans (ht _))
    exact hv (he ▸ i.1.property)
  apply zero_if_omitted (fun i : S × Gal(K/F) => i.2 • u i.1) r hi
    (fun i => hint _ _) (fun i => hsmall _ _) (fun i => n i.1 i.2) _ (t v) hv' (j, 1)
  rw [Fintype.prod_prod_type]
  exact htor

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## Independent orbits supported at split primes -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

open NumberField IsDedekindDomain
open scoped Pointwise nonZeroDivisors

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [IsGalois F K] {p : ℕ} [Fact p.Prime]

/-- The condition that a finite prime split completely in every Galois number field extension
generated by a primitive p-th root of unity, meaning that some prime above it has trivial
stabilizer. -/
@[expose] public def CycloSplit (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (z : L),
    IsPrimitiveRoot z p → (∀ x : Gal(L/F), x z = z → x = 1) →
      ∃ P ∈ v.asIdeal.primesOver (𝓞 L), ∀ g : Gal(L/F), g • P = P → g = 1

/-- For any nonzero prime ideal in the ring of integers of a number field, there is a nonzero
integer of the field belonging to that prime ideal and no other prime ideal. -/
public lemma exists_supported (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ Q : Ideal (𝓞 K), Q.IsPrime → (a ∈ Q ↔ P = Q) := by
  let d := Nat.card (ClassGroup (𝓞 K))
  have hd : 0 < d := Nat.card_pos
  have hp : (P ^ d).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem (mem_nonZeroDivisors_of_ne_zero hP) d)).mp
    rw [← SubmonoidClass.mk_pow, map_pow]
    · exact pow_card_eq_one'
    · exact mem_nonZeroDivisors_of_ne_zero hP
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (P ^ d)
  change P ^ d = Ideal.span {a} at ha
  refine ⟨a, ?_, fun Q hQ => ?_⟩
  · intro h
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at ha
    exact pow_ne_zero _ hP ha
  · rw [← Ideal.span_singleton_le_iff_mem, ← ha]
    exact ⟨fun h => (Ideal.IsPrime.isMaximal inferInstance hP).eq_of_le hQ.ne_top
      (Ideal.IsPrime.le_of_pow_le h), fun h => h ▸ Ideal.pow_le_self hd.ne'⟩

/-- The valuation of a nonzero field element represented by an algebraic integer is one exactly
when the integer lies outside the prime ideal. -/
public lemma val_iff (P : HeightOneSpectrum (𝓞 K)) {u : Kˣ} {b : 𝓞 K} (h : (u : K) = b) :
    P.valuationOfNeZero u = 1 ↔ b ∉ P.asIdeal := by
  rw [← WithZero.coe_inj, P.valuationOfNeZero_eq, WithZero.coe_one, h]
  exact P.valuation_eq_one_iff_notMem

omit [NumberField F] [IsGalois F K] in
private lemma supported_orbit (P : Ideal (𝓞 K)) [P.IsPrime] (hn : P ≠ ⊥) :
    ∃ u : Kˣ, ∀ g : Gal(K/F), ∃ b : 𝓞 K, ((g • u : Kˣ) : K) = b ∧
      ∀ Q : Ideal (𝓞 K), Q.IsPrime → (b ∈ Q ↔ g • P = Q) := by
  obtain ⟨a, ha, h⟩ := exists_supported K P hn
  have h0 : (a : K) ≠ 0 := fun he => ha (RingOfIntegers.ext he)
  refine ⟨Units.mk0 a h0, fun g => ⟨g • a, rfl, fun Q hQ => ?_⟩⟩
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := g⁻¹), inv_smul_smul,
    h _ (Ideal.IsPrime.smul _), eq_inv_smul_iff]

variable {J D : Type} [Fintype J] [Fintype D]

omit [IsGalois F K] in
private lemma joint_independence (ω : Gal(K/F) →* (ZMod p)ˣ) (ζ : Kˣ) (hζ : IsOfFinOrder ζ)
    (a : J → Kˣ) (ha : OrbitIndependent ω a ζ)
    (hau : ∀ j (g : Gal(K/F)), ∃ t : (𝓞 K)ˣ, (t : K) = ((g • a j : Kˣ) : K))
    (b : D → Kˣ) (P : D × Gal(K/F) → HeightOneSpectrum (𝓞 K))
    (hb : ∀ d g d' g', (P (d, g)).valuationOfNeZero (g' • b d') = 1 ↔ (d', g') ≠ (d, g)) :
    OrbitIndependent ω (Sum.elim a b) ζ := by
  intro n hn
  let H := orbitProd (G := Gal(K/F)) a (fun j => n (Sum.inl j))
  let T := orbitProd (G := Gal(K/F)) b (fun d => n (Sum.inr d))
  unfold orbitProd at hn
  rw [Fintype.prod_sum_type] at hn
  change H * T ∈ Subgroup.zpowers ζ at hn
  have htor := hζ.of_mem_zpowers hn
  have hzero (d : D) (g : Gal(K/F)) : n (Sum.inr d) g = 0 := by
    let v := (P (d, g)).valuationOfNeZero (K := K)
    have hv : v (H * T) = 1 := by
      obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.mp htor
      apply (pow_eq_one_iff_left hm.ne').mp
      rw [← map_pow, he, map_one]
    have hH : v H = 1 := by
      unfold H orbitProd
      rw [map_prod]
      apply Finset.prod_eq_one
      intro j _
      rw [map_prod]
      apply Finset.prod_eq_one
      intro x _
      obtain ⟨u, hu⟩ := hau j x
      have h : v (x • a j) = 1 := by
        have he : x • a j = Units.map (algebraMap (𝓞 K) K).toMonoidHom u := Units.ext hu.symm
        rw [he]
        exact HeightOneSpectrum.valuation_of_unit_eq _ _
      rw [map_zpow, h, one_zpow]
    rw [map_mul, hH, one_mul] at hv
    unfold T orbitProd at hv
    rw [map_prod, Fintype.prod_eq_single d, map_prod, Fintype.prod_eq_single g, map_zpow,
      IsMulTorsionFree.zpow_eq_one_iff] at hv
    · exact hv.resolve_left (fun h => ((hb d g d g).mp h) rfl)
    · intro t ht
      rw [map_zpow, show v (t • b d) = 1 from (hb d g d t).mpr (by simp [ht]), one_zpow]
    · intro e he
      rw [map_prod]
      apply Finset.prod_eq_one
      intro t _
      rw [map_zpow, show v (t • b e) = 1 from (hb d g e t).mpr (by simp [he]), one_zpow]
  have hT : T = 1 := by simp [T, orbitProd, hzero]
  rw [hT, mul_one] at hn
  rintro (j | d)
  · exact ha (fun j => n (Sum.inl j)) hn j
  · simp [hzero]

end MathlibExt.NumberTheory.ShafarevichRelationRank.Saturation

end

/-! ## Global characters from units and primes -/

section

open NumberField IsDedekindDomain

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

open scoped Classical in
/-- The degree over ℚ plus the number of primes in S splitting completely after adjoining the p-th
roots of unity. -/
@[expose] public noncomputable def weight (S : Finset (HeightOneSpectrum (𝓞 F))) : ℕ :=
  Module.finrank ℚ F + ∑ v ∈ S, if Saturation.CycloSplit F p v then 1 else 0

variable (E : Type) [Field E] [Algebra F E] [NumberField E]

/-- The condition that a function on the automorphism group of a number field extension take
its identity value on each inertia subgroup above a finite prime outside S. -/
@[expose]
public def UnramifiedOutside (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : Gal(E/F) → ZMod p) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S → ∀ P ∈ v.asIdeal.primesOver (𝓞 E),
    ∀ x ∈ P.inertia Gal(E/F), b x = b 1

open scoped Pointwise

section Global

open IntermediateField

variable (K M : Type) [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    [Field M] [NumberField M] [Algebra F M] [Algebra K M] [IsScalarTower F K M]
    [IsGalois F M]

open Saturation

private theorem auxiliary_orbits (S : Finset (HeightOneSpectrum (𝓞 F)))
    {z : K} (hz : IsPrimitiveRoot z p) (hgen : ∀ x : Gal(K/F), x z = z → x = 1)
    {ζ : Kˣ} {n : ℕ} (hζ : IsPrimitiveRoot (ζ : K) (p ^ (n + 1))) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Kˣ),
      weight F p S ≤ Fintype.card J + 1 + Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) ∧
      OrbitIndependent (hz.autToPow F) u ζ ∧
      ∃ h : ∀ i : Option (J × Gal(K/F)), IsIntegral ℤ (generators u ζ i : K),
        ∀ i, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ∀ P ∈ v.asIdeal.primesOver (𝓞 K),
          (⟨generators u ζ i, h i⟩ : 𝓞 K) ∉ P := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have ht : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, pow_pos hp _, Units.ext hζ.pow_eq_one⟩
  obtain ⟨J, _, a, haCard, ha, hau⟩ := arch_orbits F K hz ζ ht
  let D := S.filter (CycloSplit F p)
  have hex (d : D) : ∃ P ∈ d.val.asIdeal.primesOver (𝓞 K),
      ∀ g : Gal(K/F), g • P = P → g = 1 :=
    (Finset.mem_filter.mp d.2).2 K z hz hgen
  choose P hP hfix using hex
  have hne (d : D) : P d ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver d.val.ne_bot (hP d)
  have hpr (d : D) : (P d).IsPrime := (hP d).1
  have hlying (d : D) (g : Gal(K/F)) : (g • P d).LiesOver d.val.asIdeal := by
    have := (hP d).2
    exact Ideal.LiesOver.smul g
  let r : D × Gal(K/F) → HeightOneSpectrum (𝓞 K) := fun i =>
    ⟨i.2 • P i.1, Ideal.IsPrime.smul _,
      have := hlying i.1 i.2
      Ideal.ne_bot_of_liesOver_of_ne_bot i.1.val.ne_bot _⟩
  have hi : Function.Injective r := by
    rintro ⟨e, x⟩ ⟨d, y⟩ h
    have hh : x • P e = y • P d := congrArg HeightOneSpectrum.asIdeal h
    have he : e = d := Subtype.ext (HeightOneSpectrum.ext ((hlying e x).over.trans
      ((congrArg (Ideal.under (𝓞 F)) hh).trans (hlying d y).over.symm)))
    subst d
    have hxy := hfix e (y⁻¹ * x) (by rw [mul_smul, hh, inv_smul_smul])
    rw [inv_mul_eq_one] at hxy
    rw [hxy]
  choose b hb using fun d => supported_orbit F K (P d) (hne d)
  choose el hel hs using hb
  have hval (d : D) (g : Gal(K/F)) (d' : D) (g' : Gal(K/F)) :
      (r (d,g)).valuationOfNeZero (g' • b d') = 1 ↔ (d',g') ≠ (d,g) := by
    rw [val_iff K _ (hel d' g'), ne_eq, not_iff_not, hs d' g' _ (r (d,g)).isPrime]
    constructor
    · intro e
      exact hi (HeightOneSpectrum.ext e)
    · intro e
      exact congrArg (fun t => (r t).asIdeal) e
  let u := Sum.elim a b
  refine ⟨J ⊕ D, inferInstance, u, ?_, joint_independence F K _ _ ht a ha hau b r hval, ?_⟩
  · unfold weight
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_sum,
      Fintype.card_coe]
    change Module.finrank ℚ F + D.card ≤ _
    omega
  · have hgood (i : Option ((J ⊕ D) × Gal(K/F))) : ∃ t : 𝓞 K,
        (generators u ζ i : K) = t ∧ ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
          ∀ Q ∈ v.asIdeal.primesOver (𝓞 K), t ∉ Q := by
      rcases i with _ | ⟨j | d, g⟩
      · let w : 𝓞 K := ⟨ζ, hζ.isIntegral (pow_pos hp _)⟩
        refine ⟨w, rfl, fun v _ Q hQ h => ?_⟩
        have hw : w ^ (p ^ (n + 1)) = 1 := RingOfIntegers.ext hζ.pow_eq_one
        have h' := Q.pow_mem_of_mem h _ (pow_pos hp (n+1))
        rw [hw] at h'
        exact hQ.1.ne_top ((Ideal.eq_top_iff_one Q).mpr h')
      · obtain ⟨t, ht⟩ := hau j g
        exact ⟨t, ht.symm, fun _ _ Q hQ h => hQ.1.ne_top (Q.eq_top_of_isUnit_mem h t.isUnit)⟩
      · refine ⟨el d g, hel d g, fun v hv Q hQ h => ?_⟩
        have eq := (hs d g Q hQ.1).mp h
        have ev : d.val = v := HeightOneSpectrum.ext ((hlying d g).over.trans
          ((congrArg (Ideal.under (𝓞 F)) eq).trans hQ.2.over.symm))
        exact hv (ev ▸ (Finset.mem_filter.mp d.2).1)
    choose t he ht using hgood
    have hint (i : Option ((J ⊕ D) × Gal(K/F))) : IsIntegral ℤ (generators u ζ i : K) := by
      rw [he i]
      exact (t i).2
    refine ⟨hint, fun i v hv Q hQ => ?_⟩
    have eq : (⟨generators u ζ i, hint i⟩ : 𝓞 K) = t i := RingOfIntegers.ext (he i)
    rw [eq]
    exact ht i v hv Q hQ

private theorem many_eigenunits (S : Finset (HeightOneSpectrum (𝓞 F)))
    {z : K} (hz : IsPrimitiveRoot z p) (hgen : ∀ x : Gal(K/F), x z = z → x = 1) :
    ∃ T : Finset (𝓞 K),
      p ^ weight F p S ≤ T.card * p ^ Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) ∧
      (∀ a ∈ T, (a : K) ≠ 0) ∧
      (∀ a ∈ T, ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ∀ P ∈ v.asIdeal.primesOver (𝓞 K), a ∉ P) ∧
      (∀ a ∈ T, ∀ x : Gal(K/F), ∃ u : K, x a / (a : K) ^ (hz.autToPow F x : ZMod p).val = u ^ p) ∧
      ∀ a ∈ T, ∀ a' ∈ T, (∃ u : K, (a : K) / a' = u ^ p) → a = a' := by
  classical
  obtain ⟨ζ, n, hζ, hprim, hn⟩ := highest_root hz
  let ω := hz.autToPow F
  have hω : Function.Injective ω := by
    rw [injective_iff_map_eq_one]
    intro x hx
    apply hgen
    rw [← hz.autToPow_spec F x, show hz.autToPow F = ω from rfl, hx,
      Units.val_one, ZMod.val_one, pow_one]
  have hG : ¬ p ∣ Fintype.card Gal(K/F) := by
    apply Nat.not_dvd_of_pos_of_lt Fintype.card_pos
    apply lt_of_le_of_lt (Fintype.card_le_of_injective _ hω)
    rw [Fintype.card_units, ZMod.card]
    exact Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
  obtain ⟨J, _, u, hcard, hi, hint, hs⟩ := auxiliary_orbits F p K S hz hgen hprim
  have hlt : Subgroup.zpowers ζ ≤ orbitGroup (G := Gal(K/F)) u ζ :=
    Subgroup.zpowers_le.mpr (zeta_mem u ζ)
  have hst (x : Gal(K/F)) : x • ζ ∈ Subgroup.zpowers ζ := by
    obtain ⟨m, -, hm⟩ := hprim.eq_pow_of_pow_eq_one (ξ := x (ζ : K))
      (by rw [← map_pow, hprim.pow_eq_one, map_one])
    have heq : ζ ^ m = x • ζ := Units.ext hm
    exact heq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers ζ) m
  let P := {I : Ideal (𝓞 K) | ∃ v : HeightOneSpectrum (𝓞 F),
    v ∉ S ∧ I ∈ v.asIdeal.primesOver (𝓞 K)}
  have hP : ∀ I ∈ P, I.IsPrime := by rintro I ⟨v, -, h⟩; exact h.1
  obtain ⟨T, hT, ht, hInt⟩ := integral_packet ω u ζ hG hst hn
    ((torsion_eigen F hz hζ hprim).mono hlt) hi
    (fun x hx => hlt (roots_mem hz hζ hx)) hint hP
    (by rintro i I ⟨v, hv, h⟩; exact hs i v hv I h)
  choose hI hI' using fun x : T => hInt x.val x.2
  let a (x : T) : 𝓞 K := ⟨x.val, hI x⟩
  have ha : Function.Injective a := fun x y h => Subtype.ext
    (Units.ext (congrArg (algebraMap (𝓞 K) K) h))
  refine ⟨Finset.univ.image a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_coe, hT, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hcard
  · intro b hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    exact x.val.ne_zero
  · intro b hb v hv I hI
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    exact hI' x I ⟨v, hv, hI⟩
  · intro b hb g
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r, -, hr⟩ := ht.2.1 _ x.2 g
    refine ⟨(r : K), ?_⟩
    have h := congrArg Units.val hr.symm
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val] at h
    rw [div_eq_mul_inv]
    exact h
  · intro b hb c hc h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨r, hr⟩ := h
    have hne : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hr
      exact div_ne_zero x.val.ne_zero y.val.ne_zero hr
    apply congrArg a
    apply Subtype.ext
    apply ht.2.2 _ x.2 _ y.2
    refine ⟨Units.mk0 r hne, Subgroup.mem_top _, Units.ext ?_⟩
    rw [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [div_eq_mul_inv] at hr
    exact hr.symm

omit [IsGalois F M] [NumberField F] [NumberField K] [NumberField M] in
private theorem unramified_char_of_eigenunit (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hpS : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    {z : K} (hz : IsPrimitiveRoot z p) (hgen : ∀ x : Gal(K/F), x z = z → x = 1)
    {a : 𝓞 K} (hu : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ∀ P ∈ v.asIdeal.primesOver (𝓞 K), a ∉ P)
    {w : M} (hw : w ^ p = algebraMap K M a) (hw0 : w ≠ 0)
    {χ : Additive Gal(M/F) →+ ZMod p} (hχ : ∀ x : Gal(M/F),
      x (algebraMap K M z) = algebraMap K M z → algebraMap K M z ^ (χ (Additive.ofMul x)).val =
        x w / w) : UnramifiedOutside F p M S (fun x => χ (Additive.ofMul x)) := by
  intro v hv P hP x hx
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hp : (p : 𝓞 M) ∉ P := by
    intro h
    apply hv (hpS v _)
    rw [hP.2.over, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact h
  have hz' := hz.map_of_injective (algebraMap K M).injective
  let ζ : 𝓞 M := ⟨_, hz'.isIntegral (Fact.out : p.Prime).pos⟩
  have hz1 : ζ ^ p = 1 := RingOfIntegers.ext hz'.pow_eq_one
  have hζ : ζ ∉ P := by
    intro h
    have h' := Ideal.pow_mem_of_mem P h p (Fact.out : p.Prime).pos
    rw [hz1] at h'
    exact hP.1.ne_top ((Ideal.eq_top_iff_one P).mpr h')
  have hfix : x (algebraMap K M z) = algebraMap K M z :=
    inertia_fixes_radical F M P hp hx ζ hζ (by
      change x (algebraMap K M z ^ p) = algebraMap K M z ^ p
      rw [hz'.pow_eq_one, map_one])
  have hxK := hgen (x.restrictNormal K) ((algebraMap K M).injective
    ((AlgEquiv.restrictNormal_commutes x K z).trans hfix))
  let u : 𝓞 M := algebraMap (𝓞 K) (𝓞 M) a
  have hw' : w ^ p = (u : M) := hw
  let b : 𝓞 M := ⟨w, IsIntegral.of_pow (Fact.out : p.Prime).pos (by rw [hw']; exact u.2)⟩
  have hb : b ∉ P := by
    intro h
    have hb' : b ^ p = u := RingOfIntegers.ext hw'
    have : (P.under (𝓞 K)).LiesOver v.asIdeal := Ideal.LiesOver.tower_bot P _ _
    apply hu v hv (P.under (𝓞 K)) ⟨inferInstance, this⟩
    change u ∈ P
    rw [← hb']
    exact Ideal.pow_mem_of_mem P h p (Fact.out : p.Prime).pos
  have hwfix : x w = w := inertia_fixes_radical F M P hp hx b hb (by
    change x (w ^ p) = w ^ p
    rw [hw, ← AlgEquiv.restrictNormal_commutes, hxK]; rfl)
  change χ (Additive.ofMul x) = χ (Additive.ofMul (1 : Gal(M/F)))
  rw [ofMul_one, map_zero]
  apply ZMod.val_injective
  apply hz'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hχ x hfix, hwfix, div_self hw0, ZMod.val_zero, pow_zero]

end Global

open IntermediateField

/-- Let p be prime and let S be a finite set of finite primes of F containing every prime over p.
Given a finite Galois extension of F inside its algebraic closure, some containing finite Galois
extension has a finite set of distinct additive characters modulo p unramified outside S whose
cardinality times p to the dimension of the mod-p dual of the global units is at least p raised
to the weight of S. -/
public theorem global_characters (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hpS : ∀ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal → v ∈ S)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L] :
    ∃ (M : IntermediateField F (AlgebraicClosure F)) (_ : FiniteDimensional F M) (_ : IsGalois F M),
      L ≤ M ∧ ∃ T : Finset (Additive Gal(M/F) →+ ZMod p),
        p ^ weight F p S ≤ T.card * p ^ Module.finrank (ZMod p) (Additive (𝓞 F)ˣ →+ ZMod p) ∧
        ∀ χ ∈ T, UnramifiedOutside F p M S (fun x => χ (Additive.ofMul x)) := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) p
  let K := F⟮z⟯
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have : NumberField K := NumberField.of_module_finite F K
  have : IsCyclotomicExtension {p} F K := hz.intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F K := IsCyclotomicExtension.isGalois {p} F K
  let ζ : K := ⟨z, mem_adjoin_simple_self F z⟩
  have hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap K (AlgebraicClosure F)) (ζ := ζ) hz
      (algebraMap K (AlgebraicClosure F)).injective
  have hgen (x : Gal(K/F)) (h : x ζ = ζ) : x = 1 := by
    have he : x.toAlgHom = (1 : Gal(K/F)).toAlgHom := by
      apply adjoin_algHom_ext F
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      subst u
      exact h
    exact AlgEquiv.ext fun t => DFunLike.congr_fun he t
  obtain ⟨T, hT, hn, hu, he, hd⟩ := many_eigenunits F p K S hζ hgen
  choose w hw using fun a : T => IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure F) a.val) (Fact.out : p.Prime).pos
  let N := adjoin F (Set.range w)
  let M := L ⊔ K ⊔ normalClosure F N (AlgebraicClosure F)
  have : FiniteDimensional F N :=
      finiteDimensional_adjoin fun t _ => Algebra.IsIntegral.isIntegral t
  have : FiniteDimensional F M := by unfold M; infer_instance
  have : IsGalois F M :=
      { to_isSeparable := inferInstance, to_normal := by unfold M; infer_instance }
  have : NumberField M := NumberField.of_module_finite F M
  have hKM : K ≤ M := le_sup_of_le_left le_sup_right
  let : Algebra K M := (inclusion hKM).toRingHom.toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K M (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  have hNM : N ≤ M := le_trans (le_normalClosure N) le_sup_right
  let u (a : T) : M := ⟨w a, hNM (subset_adjoin _ _ (Set.mem_range_self a))⟩
  have hpow (a : T) : u a ^ p = algebraMap K M a.val := by
    apply (algebraMap M (AlgebraicClosure F)).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hw a
  have hne (a : T) : u a ≠ 0 := by
    intro h
    have H := hpow a
    rw [h, zero_pow (Fact.out : p.Prime).ne_zero] at H
    exact ((map_ne_zero _).mpr (hn _ a.2)) H.symm
  choose χ hχ using fun a : T => eigenradical_character F K M hζ hgen (hne a) (hpow a) (he _ a.2)
  have hinj : Function.Injective χ := by
    intro i j hij
    apply Subtype.ext
    apply hd _ i.2 _ j.2
    apply same_character F K M (z := ζ) (hne i) (hne j) (hpow i) (hpow j)
    intro x hx
    rw [← hχ i x hx, ← hχ j x hx, hij]
  refine ⟨M, inferInstance, inferInstance, le_sup_of_le_left le_sup_left,
    Finset.univ.image χ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact hT
  · intro c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    exact unramified_char_of_eigenunit F p K M S hpS hζ hgen (hu _ a.2) (hpow a) (hne a) (hχ a)

end MathlibExt.NumberTheory.ShafarevichRelationRank

end
