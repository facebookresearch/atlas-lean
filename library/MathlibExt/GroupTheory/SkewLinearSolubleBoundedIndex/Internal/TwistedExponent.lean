/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.TwistNorm
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.LinearPGroups
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.PrimitiveAction

/-!
# The quotient group when the centre lacks roots of unity

For every `k ≠ 0` there is a number `b` such that `|G ⧸ A| ≤ b` in the following situation
(`twisted_quotient_bound`). Let `D` be a finite-dimensional central division algebra over a field
`K` of characteristic zero that has no element of order `p`, where `p` is a prime. Let `L` be a
finite Galois extension of `K` in `M_k(D)` whose automorphisms over `K` commute and whose
centralizer has dimension prime to `p` over `L`. Let `G` be a finite group of units of `M_k(D)` that
normalize `L`, and `A` a normal subgroup of `G` that lies in `L` and contains its centralizer in
`G`, with `G ⧸ A` a `p`-group.

Every element of `G ⧸ A` is the class of an element of `G` of `p`-power order, so by
`twisted_cyclic_bound` its order is at most `k`. So `G ⧸ A` has exponent dividing `k!`, and
`exists_bound_quotient_exponent` applies.
-/

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

-- The order of an element of `p`-power order modulo `A` is at most `k`.
private theorem twisted_exponent_bound {K D L G : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    [Algebra.IsCentral K D] [Group G] {k p t : ℕ} [NeZero k] (hp : p.Prime)
    (hK : ¬ ∃ ζ : K, orderOf ζ = p)
    (hcomm : ∀ (σ τ : L ≃ₐ[K] L) (x : L), σ (τ x) = τ (σ x))
    (θ : G →* (Matrix (Fin k) (Fin k) D)ˣ) (hθ : Function.Injective θ)
    (A : Subgroup G) (hA : Subgroup.centralizer (A : Set G) ≤ A)
    (ι : L →ₐ[K] Matrix (Fin k) (Fin k) D)
    (hAL : ∀ a ∈ A, ((θ a : (Matrix (Fin k) (Fin k) D)ˣ) : Matrix (Fin k) (Fin k) D) ∈ ι.range)
    (hnorm : ∀ (g : G) (x : L), ∃ y : L,
      ((θ g : (Matrix (Fin k) (Fin k) D)ˣ) : Matrix (Fin k) (Fin k) D) * ι x = ι y * θ g)
    (hd : ¬ p ∣ Module.finrank L (Cent ι)) (g : G) (hgp : ∃ e : ℕ, g ^ p ^ e = 1)
    (hg : g ^ p ^ t ∈ A) (hg' : 1 ≤ t → g ^ p ^ (t - 1) ∉ A) : p ^ t ≤ k := by
  classical
  set M := Matrix (Fin k) (Fin k) D
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  obtain ⟨φ, hφ⟩ := exists_conj_action θ ι hnorm
  have hpow (m : ℕ) (x : L) : ((φ g).toRingEquiv ^ m) x = φ (g ^ m) x := by
    rw [toRingEquiv_pow, map_pow]
    rfl
  obtain ⟨ε, hε⟩ := hAL _ hg
  have hun : ((θ g : Mˣ) : M) ^ p ^ t = ι ε := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    exact hε.symm
  obtain ⟨e, he⟩ := hgp
  have hεord : ∃ s, orderOf ε = p ^ s := by
    have h1 : ε ^ p ^ e = 1 := by
      apply hιinj
      have h2 : ((θ (g ^ p ^ t) : Mˣ) : M) ^ p ^ e = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul, mul_comm (p ^ t), pow_mul, he,
          one_pow, map_one, Units.val_one]
      rw [map_pow, map_one]
      change (ι ε) ^ p ^ e = 1
      rw [show ι ε = ((θ (g ^ p ^ t) : Mˣ) : M) from hε]
      exact h2
    obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h1)
    exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hεord
  have hσt : (φ g).toRingEquiv ^ p ^ t = 1 := by
    refine RingEquiv.ext fun x => ?_
    rw [hpow]
    apply hιinj
    apply (Units.mul_left_inj (θ (g ^ p ^ t))).mp
    rw [← hφ, show ((θ (g ^ p ^ t) : Mˣ) : M) = ι ε from hε.symm, ← map_mul, ← map_mul, mul_comm]
    rfl
  have hmove : 1 ≤ t → ∃ x : L, ((φ g).toRingEquiv ^ p ^ (t - 1)) x ≠ x := by
    intro ht
    by_contra! hall
    apply hg' ht
    apply hA
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    obtain ⟨z, hz⟩ := hAL a ha
    have hz' : ι z = ((θ a : Mˣ) : M) := hz
    have hc : ((θ (g ^ p ^ (t - 1)) : Mˣ) : M) * ι z = ι z * θ (g ^ p ^ (t - 1)) := by
      rw [hφ, ← hpow, hall]
    apply hθ
    apply Units.ext
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← hz']
    exact hc.symm
  exact twisted_cyclic_bound hp hK ι (φ g) (hcomm _) (θ g) ε (hφ g) hun hs hσt hmove hd

-- The order of `G ⧸ A` is bounded in terms of `k`.
public theorem twisted_quotient_bound (k : ℕ) [NeZero k] : ∃ b : ℕ, ∀ {K D L G : Type} [Field K]
    [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] [Algebra.IsCentral K D] [Group G] [Finite G] {p : ℕ},
    p.Prime → (¬ ∃ ζ : K, orderOf ζ = p) →
    (∀ (σ τ : L ≃ₐ[K] L) (x : L), σ (τ x) = τ (σ x)) →
    ∀ θ : G →* (Matrix (Fin k) (Fin k) D)ˣ, Function.Injective θ →
    ∀ (A : Subgroup G) [A.Normal], Subgroup.centralizer (A : Set G) ≤ A → IsPGroup p (G ⧸ A) →
    ∀ ι : L →ₐ[K] Matrix (Fin k) (Fin k) D,
    (∀ a ∈ A, ((θ a : (Matrix (Fin k) (Fin k) D)ˣ) : Matrix (Fin k) (Fin k) D) ∈ ι.range) →
    (∀ (g : G) (x : L), ∃ y : L,
      ((θ g : (Matrix (Fin k) (Fin k) D)ˣ) : Matrix (Fin k) (Fin k) D) * ι x = ι y * θ g) →
    ¬ p ∣ Module.finrank L (Cent ι) → Nat.card (G ⧸ A) ≤ b := by
  obtain ⟨b, hb⟩ := exists_bound_quotient_exponent k k.factorial (Nat.factorial_pos k)
  refine ⟨b, fun {K D L G} _ _ _ _ _ _ _ _ _ _ _ _ {p} hp hK hcomm θ hθ A _ hA hpG ι hAL hnorm
    hd => ?_⟩
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap K D).injective
  refine hb D G θ hθ (G ⧸ A) (QuotientGroup.mk' A) (QuotientGroup.mk'_surjective A) fun w => ?_
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hPA : (P : Subgroup G).map (QuotientGroup.mk' A) = ⊤ := by
    let Q := P.mapSurjective (QuotientGroup.mk'_surjective A)
    have h : (Q : Subgroup (G ⧸ A)) = ⊤ :=
      (Q.maximal_isPGroup.eq_of_ge (hpG.to_subgroup ⊤) le_top).symm
    rwa [Sylow.coe_mapSurjective] at h
  obtain ⟨y, hyP, hyw⟩ : ∃ y ∈ (P : Subgroup G), QuotientGroup.mk' A y = w :=
    Subgroup.mem_map.mp (hPA ▸ Subgroup.mem_top w)
  obtain ⟨t, ht⟩ := IsPGroup.iff_orderOf.mp hpG w
  have hyp : ∃ e : ℕ, y ^ p ^ e = 1 := by
    obtain ⟨e, he⟩ := P.isPGroup ⟨y, hyP⟩
    exact ⟨e, congrArg Subtype.val he⟩
  have hyt : y ^ p ^ t ∈ A := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' A (y ^ p ^ t) = 1
    rw [map_pow, hyw, ← ht, pow_orderOf_eq_one]
  have hyt' : 1 ≤ t → y ^ p ^ (t - 1) ∉ A := by
    intro h1 hmem
    have h2 : w ^ p ^ (t - 1) = 1 := by
      rw [← hyw, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hmem
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [ht] at h3
    have h4 := Nat.le_of_dvd (pow_pos hp.pos _) h3
    have h5 : p ^ (t - 1) < p ^ t := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hle := twisted_exponent_bound hp hK hcomm θ hθ A hA ι hAL hnorm hd y hyp hyt hyt'
  rw [← orderOf_dvd_iff_pow_eq_one, ht]
  exact Nat.dvd_factorial (pow_pos hp.pos t) hle

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
