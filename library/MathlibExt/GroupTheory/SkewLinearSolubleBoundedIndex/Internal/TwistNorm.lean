/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Matrix
import MathlibExt.Algebra.Central.SkolemNoetherEmbedding
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CommutantDimension
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.CrossedProduct

/-!
# A Galois twist gives a norm

Let `D` be a finite-dimensional central division algebra over a field `K` without elements of order
`p`, where `p` is a prime, and let `L` be a finite Galois extension of `K` inside `M_k(D)`, `k ≠ 0`,
whose centralizer has dimension prime to `p` over `L`. Let conjugation by a unit `u` of `M_k(D)`
induce on `L` an automorphism `σ` that commutes with all automorphisms of `L` over `K`. If `σ` has
order `p ^ t` and `u ^ p ^ t` is the image of an element `ε` of order `p ^ s`, then `p ^ t ≤ k`
(`twisted_cyclic_bound`).

If `s ≥ 1`, some automorphism `τ` of `L` over `K` sends `ε` to `ε ^ b` with `b - 1` prime to `p`,
since `K` has no element of order `p`. By the Skolem–Noether theorem `τ` is conjugation by a unit
`g`. Then `u` and `g * u * g⁻¹` act on `L` in the same way, so they differ by an element `c` of the
centralizer of `L`, and the norm of `c` over `L` shows that `ε ^ ((b - 1) * d)` is a norm for `σ`,
`d` being the dimension of the centralizer. The exponent is prime to `p`, so `ε` is a norm too, and
`split_bound` applies. If `s = 0`, then `ε = 1` is a norm.

`Cent ι` is the centralizer of the image of `ι`, an algebra over `L`. For a finite field extension
`L` of `K` in a finite-dimensional central simple algebra `A` over `K`, `finrank_cent_mul_finrank`
is the formula `[Cent ι : K] * [L : K] = [A : K]`.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

variable {K A L : Type*} [Field K] [Ring A] [Algebra K A] [Field L] [Algebra K L]

-- The centralizer of the image of `ι`.
public abbrev Cent (ι : L →ₐ[K] A) : Subalgebra K A := Subalgebra.centralizer K (Set.range ι)

-- `L` lies in its centralizer.
public theorem mem_cent (ι : L →ₐ[K] A) (x : L) : ι x ∈ Cent ι := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨y, rfl⟩
  rw [← map_mul, ← map_mul, mul_comm]

-- The centralizer of `ι L` is an algebra over `L`.
public noncomputable instance instAlgebraCent (ι : L →ₐ[K] A) : Algebra L (Cent ι) :=
  RingHom.toAlgebra' (ι.codRestrict (Cent ι) (mem_cent ι)).toRingHom (fun c x =>
    Subtype.ext ((Subalgebra.mem_centralizer_iff K).mp x.2 _ ⟨c, rfl⟩))

-- The algebra map from `L` to `Cent ι` is `ι`.
private theorem algebraMap_cent (ι : L →ₐ[K] A) (x : L) : (algebraMap L (Cent ι) x : A) = ι x := rfl

-- Scalars from `K` and from `L` act compatibly on `Cent ι`.
public instance instIsScalarTowerCent (ι : L →ₐ[K] A) : IsScalarTower K L (Cent ι) where
  smul_assoc c x m := by
    apply Subtype.ext
    change ι (c • x) * m = c • (ι x * m)
    rw [map_smul, smul_mul_assoc]

-- Commuting `ι x` past `v` and `v⁻¹`.
private theorem conj_comm (ι : L →ₐ[K] A) (ρ : L ≃+* L) (v : Aˣ)
    (hv : ∀ x, (v : A) * ι x = ι (ρ x) * v) (x : L) :
    ι x * v = v * ι (ρ.symm x) ∧ ↑v⁻¹ * ι x = ι (ρ.symm x) * ↑v⁻¹ := by
  have h1 : ι x * v = v * ι (ρ.symm x) := by rw [hv, RingEquiv.apply_symm_apply]
  refine ⟨h1, ?_⟩
  calc (↑v⁻¹ : A) * ι x = ↑v⁻¹ * (ι x * v) * ↑v⁻¹ := by simp [mul_assoc]
    _ = ↑v⁻¹ * (v * ι (ρ.symm x)) * ↑v⁻¹ := by rw [h1]
    _ = ι (ρ.symm x) * ↑v⁻¹ := by simp [← mul_assoc]

-- Conjugation by a unit `v` normalizing `ι L` through `ρ`, as a ring automorphism of the
-- centralizer.
private noncomputable def conjCent (ι : L →ₐ[K] A) (ρ : L ≃+* L) (v : Aˣ)
    (hv : ∀ x, (v : A) * ι x = ι (ρ x) * v) : Cent ι ≃+* Cent ι where
  toFun m := ⟨v * m * ↑v⁻¹, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    obtain ⟨h1, h2⟩ := conj_comm ι ρ v hv x
    have hm := (Subalgebra.mem_centralizer_iff K).mp m.2 _ ⟨ρ.symm x, rfl⟩
    calc ι x * (v * m * ↑v⁻¹) = (ι x * v) * m * ↑v⁻¹ := by simp [mul_assoc]
      _ = v * (ι (ρ.symm x) * m) * ↑v⁻¹ := by rw [h1]; simp [mul_assoc]
      _ = v * (m * ι (ρ.symm x)) * ↑v⁻¹ := by rw [hm]
      _ = v * m * (ι (ρ.symm x) * ↑v⁻¹) := by simp [mul_assoc]
      _ = v * m * ↑v⁻¹ * ι x := by rw [← h2]; simp [mul_assoc]⟩
  invFun m := ⟨↑v⁻¹ * m * v, by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    have h1 := hv x
    have h2 : ↑v⁻¹ * ι (ρ x) = ι x * ↑v⁻¹ := by
      have := (conj_comm ι ρ v hv (ρ x)).2
      rwa [RingEquiv.symm_apply_apply] at this
    have hm := (Subalgebra.mem_centralizer_iff K).mp m.2 _ ⟨ρ x, rfl⟩
    calc ι x * (↑v⁻¹ * m * v) = (ι x * ↑v⁻¹) * m * v := by simp [mul_assoc]
      _ = ↑v⁻¹ * (ι (ρ x) * m) * v := by rw [← h2]; simp [mul_assoc]
      _ = ↑v⁻¹ * (m * ι (ρ x)) * v := by rw [hm]
      _ = ↑v⁻¹ * m * (ι (ρ x) * v) := by simp [mul_assoc]
      _ = ↑v⁻¹ * m * v * ι x := by rw [← h1]; simp [mul_assoc]⟩
  left_inv m := Subtype.ext (show (↑v⁻¹ : A) * (v * m * ↑v⁻¹) * v = m by simp [mul_assoc])
  right_inv m := Subtype.ext (show (v : A) * (↑v⁻¹ * m * v) * ↑v⁻¹ = m by simp [mul_assoc])
  map_mul' m m' := Subtype.ext (show (v : A) * (m * m') * ↑v⁻¹ =
    (v * m * ↑v⁻¹) * (v * m' * ↑v⁻¹) by simp [mul_assoc])
  map_add' m m' := Subtype.ext (show (v : A) * (m + m') * ↑v⁻¹ =
    v * m * ↑v⁻¹ + v * m' * ↑v⁻¹ by simp [mul_add, add_mul])

-- `conjCent` is conjugation by `v`.
private theorem conjCent_apply (ι : L →ₐ[K] A) (ρ : L ≃+* L) (v : Aˣ)
    (hv : ∀ x, (v : A) * ι x = ι (ρ x) * v) (m : Cent ι) :
    (conjCent ι ρ v hv m : A) = v * m * ↑v⁻¹ := rfl

-- `conjCent` is semilinear over `ρ`.
private theorem conjCent_smul (ι : L →ₐ[K] A) (ρ : L ≃+* L) (v : Aˣ)
    (hv : ∀ x, (v : A) * ι x = ι (ρ x) * v) (ℓ : L) (m : Cent ι) :
    conjCent ι ρ v hv (ℓ • m) = ρ ℓ • conjCent ι ρ v hv m := by
  apply Subtype.ext
  rw [conjCent_apply, Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul,
    algebraMap_cent, algebraMap_cent, conjCent_apply, ← mul_assoc, hv]
  simp only [mul_assoc]

-- Powers of `v` act on `ι L` by powers of `ρ`.
private theorem pow_conj (ι : L →ₐ[K] A) (ρ : L ≃+* L) (v : Aˣ)
    (hv : ∀ x, (v : A) * ι x = ι (ρ x) * v) (j : ℕ) (x : L) :
    ((v ^ j : Aˣ) : A) * ι x = ι ((ρ ^ j) x) * ((v ^ j : Aˣ) : A) := by
  rw [Units.val_pow_eq_pow_val]
  exact pow_mul_eq ι.toRingHom ρ v.val hv j x

-- If `τ ε = ε ^ b`, then `(ε ^ (b - 1)) ^ d` is a norm for `σ`, where `d` is the dimension over `L`
-- of the centralizer of `ι L`.
private theorem exists_norm_of_twist [FiniteDimensional K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] (ι : L →ₐ[K] A) (σ τ : L ≃ₐ[K] L)
    (hστ : ∀ x, σ (τ x) = τ (σ x)) (u : Aˣ) (n b : ℕ) (ε : L) (hε0 : ε ≠ 0) (hb : 1 ≤ b)
    (hu : ∀ x, (u : A) * ι x = ι (σ x) * u) (hun : (u : A) ^ n = ι ε) (hτε : τ ε = ε ^ b) :
    ∃ y : L, (∏ i ∈ Finset.range n, (σ.toRingEquiv ^ i) y) =
      (ε ^ (b - 1)) ^ Module.finrank L (Cent ι) := by
  classical
  have : FiniteDimensional K (Cent ι) :=
    FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (Cent ι))
  have : FiniteDimensional L (Cent ι) := Module.Finite.of_restrictScalars_finite K L (Cent ι)
  obtain ⟨g, hg⟩ := MathlibExt.Algebra.Central.SkolemNoetherEmbedding.exists_unit_conj ι
    (ι.comp τ.toAlgHom)
  have hg' (x : L) : ι (τ x) = g * ι x * ↑g⁻¹ := hg x
  let u' : Aˣ := g * u * g⁻¹
  have hu' (x : L) : (u' : A) * ι x = ι (σ x) * u' := by
    obtain ⟨x', rfl⟩ := τ.surjective x
    change (g * u * ↑g⁻¹ : A) * ι (τ x') = ι (σ (τ x')) * (g * u * ↑g⁻¹)
    rw [hg', hστ, hg']
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (u : A), hu]
    simp only [mul_assoc]
  have hun' : (u' : A) ^ n = ι (ε ^ b) := by
    change ((g * u * g⁻¹ : Aˣ) : A) ^ n = _
    rw [← Units.val_pow_eq_pow_val, conj_pow, Units.val_mul, Units.val_mul,
      Units.val_pow_eq_pow_val, hun, ← hg', hτε]
  have hcmem : (↑u⁻¹ * u' : A) ∈ Cent ι := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨x, rfl⟩
    have h1 : ι x * ↑u⁻¹ = ↑u⁻¹ * ι (σ x) := by
      calc ι x * ↑u⁻¹ = ↑u⁻¹ * (u * ι x) * ↑u⁻¹ := by simp
        _ = ↑u⁻¹ * (ι (σ x) * u) * ↑u⁻¹ := by rw [hu]
        _ = ↑u⁻¹ * ι (σ x) := by simp [mul_assoc]
    rw [← mul_assoc, h1, mul_assoc, ← hu', mul_assoc]
  let c : Cent ι := ⟨_, hcmem⟩
  let ψ (j : ℕ) : Cent ι ≃+* Cent ι :=
    conjCent ι (σ.toRingEquiv ^ j) (u ^ j) (pow_conj ι σ.toRingEquiv u hu j)
  have hψ (j : ℕ) : Algebra.norm L (ψ j c) = (σ.toRingEquiv ^ j) (Algebra.norm L c) := by
    have he : (algebraMap L (Cent ι)).comp ((σ.toRingEquiv ^ j : L ≃+* L) : L →+* L) =
        ((ψ j : Cent ι ≃+* Cent ι) : Cent ι →+* Cent ι).comp (algebraMap L (Cent ι)) := by
      ext x
      simpa [Algebra.smul_def] using
        (conjCent_smul ι _ _ (pow_conj ι σ.toRingEquiv u hu j) x 1).symm
    exact (RingEquiv.symm_apply_eq _).mp (Algebra.norm_eq_of_equiv_equiv _ (ψ j) he c).symm
  let P : ℕ → Cent ι := fun k => ((List.range k).map fun j => ψ (j + 1) c).prod
  have hP (k : ℕ) : P (k + 1) = P k * ψ (k + 1) c := by
    simp [P, List.range_succ, List.prod_append]
  have hpow (k : ℕ) : ((u : A) * c) ^ k = (P k : A) * ((u ^ k : Aˣ) : A) := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      rw [pow_succ, ih, hP, Subalgebra.coe_mul, conjCent_apply,
        mul_assoc (P k : A) _ (((u ^ (k + 1)) : Aˣ) : A), Units.inv_mul_cancel_right,
        pow_succ u, Units.val_mul]
      simp only [mul_assoc]
  have huc : (u : A) * c = u' := by
    change (u : A) * (↑u⁻¹ * u') = u'
    simp
  have hPn : P n = algebraMap L (Cent ι) (ε ^ (b - 1)) := by
    apply Subtype.ext
    have h := hpow n
    rw [huc, hun', Units.val_pow_eq_pow_val, hun] at h
    rw [algebraMap_cent]
    have hεu : ι ε * ι ε⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hε0, map_one]
    calc (P n : A) = (P n : A) * (ι ε * ι ε⁻¹) := by rw [hεu, mul_one]
      _ = ι (ε ^ b) * ι ε⁻¹ := by rw [← mul_assoc, ← h]
      _ = ι (ε ^ (b - 1)) := by
        rw [← map_mul, show b = (b - 1) + 1 by omega, pow_succ, mul_assoc,
          mul_inv_cancel₀ hε0, mul_one, Nat.add_sub_cancel]
  have hnorm (k : ℕ) : Algebra.norm L (P k) =
      ∏ i ∈ Finset.range k, (σ.toRingEquiv ^ (i + 1)) (Algebra.norm L c) := by
    induction k with
    | zero => simp [P]
    | succ k ih => rw [hP, map_mul, ih, hψ, Finset.prod_range_succ]
  refine ⟨σ.toRingEquiv (Algebra.norm L c), ?_⟩
  have h := hnorm n
  rw [hPn, Algebra.norm_algebraMap] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ, RingAut.mul_apply]

-- If `b - 1` and `d` are prime to `p`, then `ε` is a norm for `σ`, so `p ^ t ≤ k`.
private theorem twist_split {K L D : Type} [Field K] [Field L] [Algebra K L]
    [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D]
    {k p t s b : ℕ} [NeZero k] (hp : p.Prime)
    (ι : L →ₐ[K] Matrix (Fin k) (Fin k) D) (σ τ : L ≃ₐ[K] L) (hστ : ∀ x, σ (τ x) = τ (σ x))
    (u : (Matrix (Fin k) (Fin k) D)ˣ) (ξ ε : L)
    (hu : ∀ x, (u : Matrix (Fin k) (Fin k) D) * ι x = ι (σ x) * u)
    (hun : (u : Matrix (Fin k) (Fin k) D) ^ p ^ t = ι ε) (hε : orderOf ε = p ^ s)
    (hσ : σ.toRingEquiv ^ p ^ t = 1) (hfaith : ∀ i : ℕ, (σ.toRingEquiv ^ i) ξ = ξ → p ^ t ∣ i)
    (hτε : τ ε = ε ^ b) (hb1 : 1 ≤ b) (hb : ¬ p ∣ b - 1)
    (hd : ¬ p ∣ Module.finrank L (Cent ι)) : p ^ t ≤ k := by
  have hε0 : ε ≠ 0 := fun h => by
    have h1 := pow_orderOf_eq_one ε
    rw [hε, h, zero_pow (pow_ne_zero _ hp.ne_zero)] at h1
    exact zero_ne_one h1
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨y, hy⟩ := exists_norm_of_twist ι σ τ hστ u (p ^ t) b ε hε0 hb1 hu hun hτε
  -- an element of norm `ε`
  obtain ⟨x, hx⟩ : ∃ x : L, (∏ i ∈ Finset.range (p ^ t), (σ.toRingEquiv ^ i) x) = ε := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · refine ⟨1, ?_⟩
      have : ε = 1 := orderOf_eq_one_iff.mp (by rw [hε, hs0, pow_zero])
      rw [this]
      exact Finset.prod_eq_one fun i _ => map_one _
    set e := (b - 1) * Module.finrank L (Cent ι) with he
    have hcop : e.Coprime (p ^ s) := by
      refine Nat.Coprime.pow_right s ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, he]
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
      · exact hb h1
      · exact hd h1
    obtain ⟨e', -, he'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
      (Nat.one_lt_pow hs0.ne' hp.one_lt)
    refine ⟨y ^ e', ?_⟩
    have h1 : (∏ i ∈ Finset.range (p ^ t), (σ.toRingEquiv ^ i) (y ^ e')) =
        (∏ i ∈ Finset.range (p ^ t), (σ.toRingEquiv ^ i) y) ^ e' := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
    rw [h1, hy, ← pow_mul, ← pow_mul, ← mul_assoc, ← he, ← pow_mod_orderOf, hε, he', pow_one]
  exact split_bound ι.toRingHom
    σ.toRingEquiv ξ ε x u.val (fun a => hu a) hun hσ hfaith hε0 hx

-- Some automorphism of `L` over `K` sends `ε` to `ε ^ b` with `b - 1` prime to `p`, if `K` has no
-- element of order `p`.
private theorem exists_twist {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (ε : L) (hε : orderOf ε = p ^ s)
    (hK : ¬ ∃ ζ : K, orderOf ζ = p) :
    ∃ (τ : L ≃ₐ[K] L) (b : ℕ), 1 ≤ b ∧ τ ε = ε ^ b ∧ ¬ p ∣ b - 1 := by
  set ζ := ε ^ p ^ (s - 1) with hζ
  have hps : p ^ s = p ^ (s - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hs]
  have hζord : orderOf ζ = p := by
    rw [hζ, orderOf_pow' _ (pow_ne_zero _ hp.ne_zero), hε, hps,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hζK : ∃ f : L ≃ₐ[K] L, f ζ ≠ ζ := by
    by_contra! h
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed ζ).mpr h
    apply hK
    refine ⟨z, ?_⟩
    rw [← orderOf_injective (algebraMap K L).toMonoidHom (algebraMap K L).injective z]
    exact (congrArg orderOf hz).trans hζord
  obtain ⟨τ, hτ⟩ := hζK
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hprim : IsPrimitiveRoot ε (p ^ s) := hε ▸ IsPrimitiveRoot.orderOf ε
  obtain ⟨b, -, hb⟩ := hprim.eq_pow_of_pow_eq_one (ξ := τ ε)
    (by rw [← map_pow, hprim.pow_eq_one, map_one])
  have hτζ : τ ζ = ζ ^ b := by rw [hζ, map_pow, ← hb, ← pow_mul, ← pow_mul, mul_comm]
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · exfalso
      have h1 : τ ε = 1 := by rw [← hb, h0, pow_zero]
      have h2 : ε = 1 := τ.injective (h1.trans (map_one τ).symm)
      rw [h2, orderOf_one] at hε
      have h3 : 1 < p ^ s := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hs) hp.one_lt
      omega
    · exact h0
  refine ⟨τ, b, hb1, hb.symm, ?_⟩
  rintro ⟨m, hm⟩
  apply hτ
  rw [hτζ, show b = 1 + p * m by omega, pow_add, pow_one, pow_mul, ← hζord,
    pow_orderOf_eq_one, one_pow, mul_one]

-- If `u` acts on `L` as `σ`, of exact order `p ^ t`, and `u ^ p ^ t` is a root of unity of
-- `p`-power order in `L`, then `p ^ t ≤ k`.
public theorem twisted_cyclic_bound {K L D : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    [Algebra.IsCentral K D] {k p t s : ℕ} [NeZero k] (hp : p.Prime)
    (hK : ¬ ∃ ζ : K, orderOf ζ = p) (ι : L →ₐ[K] Matrix (Fin k) (Fin k) D) (σ : L ≃ₐ[K] L)
    (hcomm : ∀ (τ : L ≃ₐ[K] L) (x : L), σ (τ x) = τ (σ x))
    (u : (Matrix (Fin k) (Fin k) D)ˣ) (ε : L)
    (hu : ∀ x, (u : Matrix (Fin k) (Fin k) D) * ι x = ι (σ x) * u)
    (hun : (u : Matrix (Fin k) (Fin k) D) ^ p ^ t = ι ε) (hε : orderOf ε = p ^ s)
    (hσ : σ.toRingEquiv ^ p ^ t = 1) (hmove : 1 ≤ t → ∃ x : L, (σ.toRingEquiv ^ p ^ (t - 1)) x ≠ x)
    (hd : ¬ p ∣ Module.finrank L (Cent ι)) : p ^ t ≤ k := by
  rcases t with _ | t
  · exact (pow_zero p).trans_le (NeZero.pos k)
  obtain ⟨ξ, hξ⟩ := hmove (Nat.succ_pos t)
  have hfaith := dvd_of_pow_fixed hp σ.toRingEquiv ξ hσ hξ
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have he : ε = 1 := orderOf_eq_one_iff.mp (by rw [hε, pow_zero])
    have : NeZero (p ^ (t + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine split_bound ι.toRingHom σ.toRingEquiv ξ ε 1 u.val (fun a => hu a) hun hσ hfaith
      (he ▸ one_ne_zero) ?_
    rw [he]
    exact Finset.prod_eq_one fun i _ => map_one _
  · obtain ⟨τ, b, hb1, hτ, hb⟩ := exists_twist hp hs ε hε hK
    exact twist_split hp ι σ τ (hcomm τ) u ξ ε hu hun hε hσ hfaith hτ hb1 hb hd

-- `[Cent ι : K] * [L : K] = [A : K]` for a field `L` in a central simple algebra `A`.
public theorem finrank_cent_mul_finrank [FiniteDimensional K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K L] (ι : L →ₐ[K] A) :
    Module.finrank K (Cent ι) * Module.finrank K L = Module.finrank K A := by
  let α : Aᵐᵒᵖ →ₐ[K] Module.End K A := Algebra.lsmul K K A
  have hα (a x : A) : α (MulOpposite.op a) x = x * a := rfl
  let β : L →ₐ[K] Module.End K A := (Algebra.lmul K A).comp ι
  have hβ (ℓ : L) (x : A) : β ℓ x = ι ℓ * x := rfl
  have hαβ : ∀ a ℓ, Commute (α a) (β ℓ) := fun a ℓ => by
    refine LinearMap.ext fun x => ?_
    induction a using MulOpposite.rec' with
    | _ a =>
      change α (MulOpposite.op a) (β ℓ x) = β ℓ (α (MulOpposite.op a) x)
      rw [hα, hα, hβ, hβ, mul_assoc]
  have h := finrank_centralizer_tensor_mul_eq
    α β hαβ
  let C := Subalgebra.centralizer K (Set.range α ∪ Set.range β)
  have hmemC (T : Module.End K A) : T ∈ C ↔
      (∀ a x : A, T (x * a) = T x * a) ∧ ∀ (ℓ : L) (x : A), T (ι ℓ * x) = ι ℓ * T x := by
    rw [Subalgebra.mem_centralizer_iff]
    constructor
    · intro hT
      refine ⟨fun a x => ?_, fun ℓ x => ?_⟩
      · have := LinearMap.congr_fun (hT _ (Or.inl ⟨MulOpposite.op a, rfl⟩)) x
        exact this.symm
      · have := LinearMap.congr_fun (hT _ (Or.inr ⟨ℓ, rfl⟩)) x
        exact this.symm
    · rintro ⟨h1, h2⟩ g hg
      rcases hg with ⟨a, rfl⟩ | ⟨ℓ, rfl⟩
      · refine LinearMap.ext fun x => ?_
        induction a using MulOpposite.rec' with
        | _ a =>
          change α (MulOpposite.op a) (T x) = T (α (MulOpposite.op a) x)
          rw [hα, hα, h1]
      · refine LinearMap.ext fun x => ?_
        change β ℓ (T x) = T (β ℓ x)
        rw [hβ, hβ, h2]
  let e : Cent ι ≃ₗ[K] C :=
    { toFun := fun c => ⟨Algebra.lmul K A c, (hmemC _).mpr ⟨fun a x => (mul_assoc _ _ _).symm,
        fun ℓ x => by
          change (c : A) * (ι ℓ * x) = ι ℓ * (c * x)
          rw [← mul_assoc, ← mul_assoc,
            (Subalgebra.mem_centralizer_iff K).mp c.2 _ ⟨ℓ, rfl⟩]⟩⟩
      invFun := fun T => ⟨T.1 1, by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ ⟨ℓ, rfl⟩
        obtain ⟨h1, h2⟩ := (hmemC _).mp T.2
        have h3 := h2 ℓ 1
        have h4 := h1 (ι ℓ) 1
        rw [mul_one] at h3
        rw [one_mul] at h4
        rw [← h3, h4]⟩
      left_inv := fun c => Subtype.ext (by simp)
      right_inv := fun T => by
        apply Subtype.ext
        refine LinearMap.ext fun x => ?_
        obtain ⟨h1, -⟩ := (hmemC _).mp T.2
        have := h1 x 1
        rw [one_mul] at this
        change (T.1 1) * x = T.1 x
        rw [this]
      map_add' := fun c c' => Subtype.ext (map_add _ _ _)
      map_smul' := fun r c => Subtype.ext (map_smul _ _ _) }
  have hop : Module.finrank K Aᵐᵒᵖ = Module.finrank K A :=
    (MulOpposite.opLinearEquiv K).symm.finrank_eq
  rw [← e.finrank_eq, hop] at h
  have hA : 0 < Module.finrank K A := Module.finrank_pos
  have h' : (Module.finrank K (Cent ι) * Module.finrank K L) * Module.finrank K A =
      Module.finrank K A * Module.finrank K A := by
    calc (Module.finrank K (Cent ι) * Module.finrank K L) * Module.finrank K A
        = Module.finrank K (Cent ι) * (Module.finrank K A * Module.finrank K L) := by ring
      _ = Module.finrank K A ^ 2 := h
      _ = Module.finrank K A * Module.finrank K A := pow_two _
  exact Nat.eq_of_mul_eq_mul_right hA h'

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
