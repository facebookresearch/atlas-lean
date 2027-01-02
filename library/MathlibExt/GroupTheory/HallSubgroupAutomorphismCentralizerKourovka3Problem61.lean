/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.Transfer
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.BurnsidePaqb.CentralCharacter
import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality

/-!
# Hall subgroups of centralizers of automorphisms of prime order

Let `σ` be an automorphism of prime order `p` of a finite group `G`, and let `π` be a set of
natural numbers containing `p`. If `G` has a Hall `π`-subgroup all of whose Sylow subgroups are
cyclic, then the centralizer `C_G(σ)` has a Hall `π`-subgroup. This answers a question of
L. A. Shemetkov.

## Main results

All names below are in the namespace
`MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61Wanted`.

* `automorphismCentralizerHasHallSubgroup`: the statement.
* `automorphismCentralizerHasHallSubgroup_holds`: its proof.

## Proof

The published answer depends on the classification of finite simple groups. The proof in this file
does not: it uses Sylow's theorems, Burnside's transfer theorem and ordinary character theory. It
works in the semidirect product `Γ = G ⋊ ⟨σ⟩`, in which `G` is a normal subgroup of index `p`.

* **An invariant Hall subgroup.** Any two Hall `π`-subgroups with cyclic Sylow subgroups are
  conjugate (`hall_conj`): the Sylow subgroup for the largest prime is normal in each of them, and
  one passes to its normalizer. So the number of conjugates of the given Hall subgroup is prime to
  `p`, and `σ` normalizes one of them, `H`. Let `S` be a Sylow `p`-subgroup of `Γ` that contains
  `σ` and normalizes `H`; then `P = S ∩ G` is cyclic. For each prime `r ∈ π`, the proof shows that
  every `r`-subgroup of `C_G(σ)` has the order of a subgroup of `C_H(σ)`. Hence `C_H(σ)` is a Hall
  `π`-subgroup of `C_G(σ)`.
* **Position of `S`.** For a prime `r ≠ p`, either `S` normalizes a Sylow `r`-subgroup of `H`, or
  `P` is normal in `H` and some Sylow `r`-subgroup `R` of `H` does not centralize `P`, with `PR`
  normalized by `S` (`dichotomy`).
* **Fusion.** If `S` is not abelian, all conjugates of `σ` in `S` are conjugate under `S`; if `S` is
  abelian, they are conjugate under the normalizer of `S`. This settles every case but one: `S` is
  abelian and normalizes a cyclic Sylow `r`-subgroup `R`, and a conjugate `s₁ ∈ S` of `σ`
  centralizes some `y ≠ 1` in `R` that no nontrivial element of `P ≠ 1` centralizes.
* **The remaining case.** Then the normalizer of `S` centralizes `s₁` (`normalizer_fixes`), so
  `s₁ = σ`. Otherwise it induces on `S` a group `E` of `e ≥ 2` automorphisms, which fixes an element
  `τ` of `S` outside `G`. Let `λ` be a linear character of `S` that is trivial at `τ` and injective
  on `P`, and let `α(g) = ∑ (λ(w(s)) - 1)`, summed over `w ∈ E`, where `s ∈ S` is conjugate to the
  `p`-part of `g`. The coefficients of `α` in the irreducible characters are integers whose squares
  sum to `e + 1`, and the coefficient of the trivial character is `-1` (`exists_classFunction`). So
  at most `e` nontrivial irreducible characters occur in `α`. Let `O` be the normal
  `r`-complement of `C_Γ(y)`, which contains `s₁`. On the coset `yO` the function `α` equals
  `∑ (Λ_w - 1)`, where `Λ_w` is the linear character of `Γ` that is trivial on `G` and has the value
  `λ(w(s₁))` at `s₁`. Averaging over `yO`, each of the `e + 1` characters `Λ` among `1` and the
  `Λ_w` yields a nontrivial irreducible `χ` occurring in `α` for which the average of `χ Λ⁻¹` over
  `yO` is nonzero modulo a maximal ideal above `r`. The central character of `χ` at the class of
  `s₁` shows that no `χ` serves two different `Λ`, which contradicts the count
  (`character_contradiction`).

## References

* V. D. Mazurov, A question of L. A. Shemetkov, Algebra and Logic 31 (1992), no. 6, 360-366,
  https://doi.org/10.1007/BF02261729
* Problem statement adapted from UnsolvedMath record UM-00700209 (`KOU-3.61`), dataset
  ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61Wanted

open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted

/-- Kourovka 3.61 (L. A. Shemetkov): let `σ` be an automorphism of prime order `p` of a finite
group `G` that has a Hall `π`-subgroup with cyclic Sylow subgroups, where `p ∈ π`. Then the
centralizer `C_G(σ) = {g | σ g = g}` has a Hall `π`-subgroup. -/
def automorphismCentralizerHasHallSubgroup : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (π : Set ℕ) (p : ℕ) (σ : MulAut G), p.Prime → p ∈ π →
    orderOf σ = p →
    (∃ H : Subgroup G, IsHallPiSubgroup π H ∧ ∀ q : ℕ, q.Prime → ∀ Q : Sylow q H, IsCyclic Q) →
    ∃ K : Subgroup ((σ : G →* G).eqLocus (MonoidHom.id G)), IsHallPiSubgroup π K

end MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61Wanted

end

namespace MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61Wanted

/-! ### Traces, orbit sums and a residue ideal -/

section

open Finset

open Finset

/-! ### traces of finite order operators -/

/-- The trace of an idempotent endomorphism is a natural number. -/
private theorem trace_idem_nat {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P : Module.End ℂ V} (hP : P * P = P) : ∃ d : ℕ, LinearMap.trace ℂ V P = d :=
  ⟨_, (LinearMap.IsIdempotentElem.isProj_range P hP).trace⟩

/-- If $A^M = 1$ and $\omega$ is a primitive $M$-th root of unity, there are natural numbers $d_j$
with $\operatorname{tr}(A^k) = \sum_{j < M} d_j \omega^{jk}$ for every $k$. -/
private theorem trace_pow_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) {M : ℕ} (hM : 0 < M) (hA : A ^ M = 1) {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ,
      LinearMap.trace ℂ V (A ^ k) = ∑ j ∈ range M, (d j : ℂ) * ω ^ (j * k) := by
  have hω0 : ω ≠ 0 := hω.ne_zero hM.ne'
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let F (j t : ℕ) : Module.End ℂ V := (ω⁻¹) ^ (j * t) • A ^ t
  let P (j : ℕ) : Module.End ℂ V := (M : ℂ)⁻¹ • ∑ t ∈ range M, F j t
  have hFM (j : ℕ) : F j M = F j 0 := by
    simp only [F, hA, mul_zero, pow_zero]
    rw [mul_comm j M, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
  have hstep (j t : ℕ) : A * F j t = ω ^ j • F j (t + 1) := by
    simp only [F, mul_smul_comm, smul_smul, ← pow_succ']
    congr 1
    rw [mul_add, pow_add, mul_one, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hω0, one_pow,
      mul_one]
  have hAP (j : ℕ) : A * P j = ω ^ j • P j := by
    simp only [P, mul_smul_comm, mul_sum, hstep, ← smul_sum]
    rw [smul_comm]
    congr 2
    have h1 := sum_range_succ (F j) M
    have h2 := sum_range_succ' (F j) M
    rw [h1, hFM] at h2
    exact (add_right_cancel h2).symm
  have hAkP (k j : ℕ) : A ^ k * P j = ω ^ (j * k) • P j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hAP, smul_smul, ← pow_add, mul_add, mul_one]
  have hsum : ∑ j ∈ range M, P j = 1 := by
    simp only [P, ← smul_sum]
    rw [sum_comm]
    simp only [F, ← sum_smul]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hM)]
    · simp [smul_smul, inv_mul_cancel₀ hMC]
    · intro t ht ht0
      have hz : (∑ i ∈ range M, (ω⁻¹) ^ (i * t)) = 0 := by
        simp only [mul_comm _ t, pow_mul]
        have hne : (ω⁻¹) ^ t ≠ 1 := by
          rw [inv_pow, Ne, inv_eq_one]
          exact hω.pow_ne_one_of_pos_of_lt ht0 (mem_range.mp ht)
        have hg := mul_neg_geom_sum ((ω⁻¹) ^ t) M
        rw [← pow_mul (ω⁻¹) t M, mul_comm t M, pow_mul (ω⁻¹) M t, inv_pow ω M, hω.pow_eq_one,
          inv_one, one_pow, sub_self] at hg
        exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hne.symm)
      rw [hz, zero_smul]
  have hidem (j : ℕ) : P j * P j = P j := by
    conv_lhs => enter [1]; simp only [P]
    rw [smul_mul_assoc, sum_mul]
    have hc (t : ℕ) : F j t * P j = P j := by
      simp only [F, smul_mul_assoc, hAkP, smul_smul, ← mul_pow]
      rw [inv_mul_cancel₀ hω0, one_pow, one_smul]
    simp only [hc, sum_const, card_range]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hMC, one_smul]
  choose d hd using fun j => trace_idem_nat (hidem j)
  refine ⟨d, fun k => ?_⟩
  calc LinearMap.trace ℂ V (A ^ k) = LinearMap.trace ℂ V (A ^ k * ∑ j ∈ range M, P j) := by
        rw [hsum, mul_one]
    _ = ∑ j ∈ range M, (d j : ℂ) * ω ^ (j * k) := by
        simp only [mul_sum, hAkP, map_sum, map_smul, hd, smul_eq_mul, mul_comm]

/-- The trace of an endomorphism of finite order is an algebraic integer. -/
private theorem isIntegral_trace_of_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : Module.End ℂ V) {M : ℕ} (hM : 0 < M) (hA : A ^ M = 1) :
    IsIntegral ℤ (LinearMap.trace ℂ V A) := by
  have hω := Complex.isPrimitiveRoot_exp M hM.ne'
  obtain ⟨d, hd⟩ := trace_pow_eq_sum A hM hA hω
  have h := hd 1
  rw [pow_one] at h
  rw [h]
  refine IsIntegral.sum _ fun j _ => (isIntegral_natCast _).mul ?_
  exact (IsIntegral.of_pow hM (by rw [hω.pow_eq_one]; exact isIntegral_one)).pow _

/-- Let $\iota : K \to G$ be a homomorphism of finite groups, $\eta$ a linear character of $K$ and
$x \in G$ an element commuting with $\iota(K)$. Then $|K|^{-1} \sum_{k \in K} \eta(k) \chi(\iota(k)
x)$ is an algebraic integer for every character $\chi$ of $G$. -/
private theorem isIntegral_average {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    {K : Type*} [Group K] [Fintype K] (ι : K →* G) (η : K →* ℂˣ) (x : G)
    (hx : ∀ k, ι k * x = x * ι k) :
    IsIntegral ℤ ((Nat.card K : ℂ)⁻¹ * ∑ k : K, (η k : ℂ) * ρ.character (ι k * x)) := by
  classical
  have hK : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let e : Module.End ℂ V := (Nat.card K : ℂ)⁻¹ • ∑ k : K, (η k : ℂ) • ρ (ι k)
  let X : Module.End ℂ V := ρ x
  have hcomm : Commute e X := by
    refine Commute.smul_left (Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    change ρ (ι k) * ρ x = ρ x * ρ (ι k)
    rw [← map_mul, ← map_mul, hx k]
  have hke (k : K) : ((η k : ℂ) • ρ (ι k)) * e = e := by
    simp only [e, mul_smul_comm, mul_sum, smul_mul_assoc, smul_smul]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun l => ?_
    simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul]
    rw [mul_comm]
  have hee : e * e = e := by
    conv_lhs => enter [1]; simp only [e]
    rw [smul_mul_assoc, sum_mul]
    simp only [hke, sum_const, card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hK, one_smul]
  have hM : 0 < orderOf x := orderOf_pos x
  have hXM : X ^ orderOf x = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  let B : Module.End ℂ V := e * X + (1 - e)
  have hf : (1 - e) * (1 - e) = 1 - e := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hee, sub_self, sub_zero]
  have hef : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hfe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have hB (n : ℕ) : B ^ n = e * X ^ n + (1 - e) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]
      simp only [B, add_mul, mul_add]
      have h1 : e * X ^ n * (e * X) = e * X ^ (n + 1) := by
        rw [mul_assoc, ← mul_assoc (X ^ n), ← (hcomm.pow_right n).eq, mul_assoc e, ← pow_succ,
          ← mul_assoc, hee]
      have h2 : e * X ^ n * (1 - e) = 0 := by
        rw [(hcomm.pow_right n).eq, mul_assoc, hef, mul_zero]
      have h3 : (1 - e) * (e * X) = 0 := by rw [← mul_assoc, hfe, zero_mul]
      rw [h1, h2, h3, hf, add_zero, zero_add]
  have hBM : B ^ orderOf x = 1 := by rw [hB, hXM, mul_one, add_sub_cancel]
  obtain ⟨d, hd⟩ := trace_idem_nat hf
  have htr : LinearMap.trace ℂ V (e * X) = LinearMap.trace ℂ V B - d := by
    rw [← hd, ← map_sub]
    congr 1
    simp [B]
  have hval : LinearMap.trace ℂ V (e * X) =
      (Nat.card K : ℂ)⁻¹ * ∑ k : K, (η k : ℂ) * ρ.character (ι k * x) := by
    simp only [e, X, smul_mul_assoc, sum_mul, map_smul, map_sum, smul_eq_mul, ← map_mul,
      Representation.character]
  rw [← hval, htr]
  exact (isIntegral_trace_of_pow B hM hBM).sub (isIntegral_natCast d)

/-! ### sums over orbits -/

section Orbits

variable {K X : Type*} [Group K] [Finite K] [MulAction K X] [Fintype X]

omit [Finite K] in
/-- The sum of an invariant function is the sum over the orbits of its value times the orbit size.
-/
private theorem sum_eq_sum_orbits [Fintype (MulAction.orbitRel.Quotient K X)] (F : X → ℂ)
    (hF : ∀ (k : K) (x : X), F (k • x) = F x) :
    ∑ x, F x = ∑ q : MulAction.orbitRel.Quotient K X,
      (Nat.card (MulAction.orbit K q.out) : ℂ) * F q.out := by
  classical
  rw [← sum_fiberwise univ (fun x : X => (Quotient.mk'' x : MulAction.orbitRel.Quotient K X))]
  refine sum_congr rfl fun q _ => ?_
  have hmem (x : X) : (Quotient.mk'' x : MulAction.orbitRel.Quotient K X) = q ↔
      x ∈ MulAction.orbit K q.out := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rw [Quotient.eq'', MulAction.orbitRel_apply]
  have hconst : ∀ x ∈ univ.filter
      (fun x : X => (Quotient.mk'' x : MulAction.orbitRel.Quotient K X) = q),
      F x = F q.out := by
    intro x hx
    obtain ⟨k, hk⟩ := (hmem x).mp (mem_filter.mp hx).2
    rw [← hk]
    exact hF k _
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  congr 2
  rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [hmem]

/-- If $B$ is invariant under $K$ and $B(x) / |K_x|$ is an algebraic integer for every $x$, then
$|K|^{-1} \sum_x B(x)$ is an algebraic integer. -/
private theorem isIntegral_sum_stabilizer (B : X → ℂ) (hB : ∀ (k : K) (x : X), B (k • x) = B x)
    (hint : ∀ x, IsIntegral ℤ ((Nat.card (MulAction.stabilizer K x) : ℂ)⁻¹ * B x)) :
    IsIntegral ℤ ((Nat.card K : ℂ)⁻¹ * ∑ x, B x) := by
  classical
  have hK : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Fintype (MulAction.orbitRel.Quotient K X) := Fintype.ofFinite _
  rw [sum_eq_sum_orbits (K := K) B hB, mul_sum]
  refine IsIntegral.sum _ fun q _ => ?_
  have h := (MulAction.stabilizer K q.out).card_mul_index
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
  have h' : (Nat.card K : ℂ) = (Nat.card (MulAction.stabilizer K q.out) : ℂ) *
      Nat.card (MulAction.orbit K q.out) := by exact_mod_cast h.symm
  have hO : (Nat.card (MulAction.orbit K q.out) : ℂ) ≠ 0 := by
    intro h0
    rw [h', h0, mul_zero] at hK
    exact hK rfl
  have : (Nat.card K : ℂ)⁻¹ * ((Nat.card (MulAction.orbit K q.out) : ℂ) * B q.out) =
      (Nat.card (MulAction.stabilizer K q.out) : ℂ)⁻¹ * B q.out := by
    rw [h', mul_inv, mul_assoc, inv_mul_cancel_left₀ hO]
  rw [this]
  exact hint _

end Orbits

/-! ### a residue ideal above a prime -/

/-- An additive subgroup of $\mathbb{C}$ with the properties of a maximal ideal above $r$ of the
ring of algebraic integers. -/
private structure Residue (r : ℕ) where
  carrier : AddSubgroup ℂ
  isIntegral : ∀ a ∈ carrier, IsIntegral ℤ a
  mul_mem : ∀ a b, IsIntegral ℤ a → b ∈ carrier → a * b ∈ carrier
  prime : ∀ a b, IsIntegral ℤ a → IsIntegral ℤ b → a * b ∈ carrier → a ∈ carrier ∨ b ∈ carrier
  self_mem : (r : ℂ) ∈ carrier
  dvd_of_mem : ∀ n : ℤ, (n : ℂ) ∈ carrier → (r : ℤ) ∣ n

/-- For every prime $r$ there is a maximal ideal above $r$ of the ring of algebraic integers. -/
private theorem exists_residue {r : ℕ} (hr : r.Prime) : Nonempty (Residue r) := by
  let O := integralClosure ℤ ℂ
  have hne : Ideal.span {(r : O)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have h1 : (r : ℂ) * ((u⁻¹ : Oˣ) : O) = 1 := by
      have := congrArg (algebraMap O ℂ) (u.mul_inv)
      rw [hu] at this
      simpa using this
    have h2 : IsIntegral ℤ ((r : ℂ)⁻¹) := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((u⁻¹ : Oˣ) : O).2
    have h3 : IsIntegral ℤ ((r : ℚ)⁻¹) := by
      rw [← isIntegral_algebraMap_iff (B := ℂ)]
      simpa using h2
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
    have h4 : (z : ℚ) * r = 1 := by
      rw [show (z : ℚ) = (r : ℚ)⁻¹ from hz]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne_zero)
    have h5 : z * (r : ℤ) = 1 := by exact_mod_cast h4
    have h6 : (r : ℤ) ∣ 1 := ⟨z, by rw [mul_comm]; exact h5.symm⟩
    exact hr.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h6)
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hne
  have hrI : (r : O) ∈ I := hle (Ideal.mem_span_singleton_self _)
  have hIp := hI.isPrime
  refine ⟨⟨I.toAddSubgroup.map (algebraMap O ℂ).toAddMonoidHom, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · rintro a _ ha ⟨b, hb, rfl⟩
    exact ⟨⟨a, ha⟩ * b, I.mul_mem_left _ hb, rfl⟩
  · rintro a b ha hb ⟨c, hc, h⟩
    have : c = (⟨a, ha⟩ : O) * ⟨b, hb⟩ := Subtype.ext h
    subst this
    rcases hIp.mem_or_mem hc with h | h
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  · exact ⟨(r : O), hrI, by simp⟩
  · rintro n ⟨c, hc, h⟩
    have hcn : c = (n : O) := Subtype.ext (by rw [show (c : ℂ) = n from h]; simp)
    subst hcn
    by_contra hdvd
    have hcop : IsCoprime (r : ℤ) n :=
      (Nat.prime_iff_prime_int.mp hr).coprime_iff_not_dvd.mpr hdvd
    obtain ⟨u, v, huv⟩ := hcop
    refine hI.ne_top ((Ideal.eq_top_iff_one I).mpr ?_)
    have : (1 : O) = (u : O) * (r : O) + (v : O) * (n : O) := by exact_mod_cast huv.symm
    rw [this]
    exact I.add_mem (I.mul_mem_left _ hrI) (I.mul_mem_left _ hc)

/-- Let an $r$-group act on a finite set. Modulo an ideal above $r$, the sum of an invariant
function with algebraic integer values equals its sum over the fixed points. -/
private theorem sum_sub_sum_fixed_mem {r : ℕ} [Fact r.Prime] (I : Residue r) {R X : Type*} [Group R]
    [Finite R] (hR : IsPGroup r R) [MulAction R X] [Fintype X] (F : X → ℂ)
    (hF : ∀ (k : R) (x : X), F (k • x) = F x) (hint : ∀ x, IsIntegral ℤ (F x))
    [DecidablePred (· ∈ MulAction.fixedPoints R X)] :
    ∑ x, F x - ∑ x with x ∈ MulAction.fixedPoints R X, F x ∈ I.carrier := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient R X) := Fintype.ofFinite _
  have hfix (k : R) (x : X) : k • x ∈ MulAction.fixedPoints R X ↔
      x ∈ MulAction.fixedPoints R X := by
    constructor
    · intro h l
      have h1 := h (k * l * k⁻¹)
      rw [smul_smul, inv_mul_cancel_right, mul_smul] at h1
      exact smul_left_cancel k h1
    · intro h
      rw [h k]
      exact h
  rw [sum_filter, ← sum_sub_distrib, sum_eq_sum_orbits (K := R)
    (fun x => F x - if x ∈ MulAction.fixedPoints R X then F x else 0)
    (fun k x => by simp only [hF, hfix])]
  refine I.carrier.sum_mem fun q _ => ?_
  split_ifs with h
  · simp
  · rw [sub_zero]
    obtain ⟨n, hn⟩ := hR.card_orbit (α := X) q.out
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      let _ : Fintype (MulAction.orbit R q.out) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hn
      exact h (MulAction.mem_fixedPoints_iff_card_orbit_eq_one.mpr hn)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hn, Nat.cast_pow, pow_succ, mul_right_comm]
    exact I.mul_mem _ _ (((isIntegral_natCast r).pow _).mul (hint _)) I.self_mem

/-- For primes $p \ne r$, two $p$-th roots of unity congruent modulo an ideal above $r$ are equal.
-/
private theorem rootsOfUnity_eq_of_sub_mem {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (I : Residue r) {a b : ℂ} (ha : a ^ p = 1) (hb : b ^ p = 1) (h : a - b ∈ I.carrier) :
    a = b := by
  by_contra hne
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hb
    exact zero_ne_one hb
  have hai : IsIntegral ℤ a := IsIntegral.of_pow hp.pos (ha ▸ isIntegral_one)
  have hbi : IsIntegral ℤ b := IsIntegral.of_pow hp.pos (hb ▸ isIntegral_one)
  -- `∑ a^i b^(p-1-i) = 0`, and modulo the ideal it is `p b^(p-1)`
  have h0 : ∑ i ∈ range p, a ^ i * b ^ (p - 1 - i) = 0 := by
    have hg := Commute.geom_sum₂_mul (Commute.all a b) p
    rw [ha, hb, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
  have hpow (i : ℕ) : a ^ i - b ^ i ∈ I.carrier := by
    have hg := Commute.geom_sum₂_mul (Commute.all a b) i
    rw [← hg]
    exact I.mul_mem _ _ (IsIntegral.sum _ fun j _ => (hai.pow _).mul (hbi.pow _)) h
  have h1 : ∑ i ∈ range p, a ^ i * b ^ (p - 1 - i) - (p : ℂ) * b ^ (p - 1) ∈ I.carrier := by
    have : (p : ℂ) * b ^ (p - 1) = ∑ i ∈ range p, b ^ i * b ^ (p - 1 - i) := by
      rw [← nsmul_eq_mul, ← card_range p, ← sum_const, card_range]
      refine sum_congr rfl fun i hi => ?_
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (mem_range.mp hi))]
    rw [this, ← sum_sub_distrib]
    refine I.carrier.sum_mem fun i _ => ?_
    rw [← sub_mul, mul_comm]
    exact I.mul_mem _ _ (hbi.pow _) (hpow i)
  rw [h0, zero_sub, neg_mem_iff] at h1
  have h2 : (p : ℂ) ∈ I.carrier := by
    have h3 := I.mul_mem b _ hbi h1
    rwa [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_le, hb, mul_one] at h3
  have h4 := I.dvd_of_mem p (by exact_mod_cast h2)
  exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (by exact_mod_cast h4)).symm

/-! ### rationality from all conjugates being equal -/

/-- If an integer polynomial takes the same value $Q$ at all primitive $M$-th roots of unity, then
$Q$ is an integer. -/
private theorem exists_int_of_aeval_const {M : ℕ} (hM : 0 < M) {ω : ℂ} (hω : IsPrimitiveRoot ω M)
    (E : Polynomial ℤ) (Q : ℂ) (h : ∀ k, k.Coprime M → Polynomial.aeval (ω ^ k) E = Q) :
    ∃ z : ℤ, Q = z := by
  open Polynomial in
  have hdvd : cyclotomic M ℂ ∣ E.map (algebraMap ℤ ℂ) - C Q := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hω, Finset.prod_eq_multiset_prod]
    by_cases h0 : E.map (algebraMap ℤ ℂ) - C Q = 0
    · rw [h0]; exact dvd_zero _
    rw [Multiset.prod_X_sub_C_dvd_iff_le_roots h0, Multiset.le_iff_subset (Finset.nodup _)]
    intro a ha
    have hM' : NeZero M := NeZero.of_pos hM
    obtain ⟨k, hk, hk', rfl⟩ := hω.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hM).mp ha)
    rw [mem_roots h0, IsRoot.def, eval_sub, eval_C, eval_map_algebraMap, h k hk', sub_self]
  open Polynomial in
  obtain ⟨q, hq⟩ := hdvd
  have hm : (cyclotomic M ℤ).Monic := cyclotomic.monic M ℤ
  have h1 : (E %ₘ cyclotomic M ℤ).map (algebraMap ℤ ℂ) = C Q := by
    rw [map_modByMonic _ hm, map_cyclotomic]
    refine (div_modByMonic_unique q (C Q) (cyclotomic.monic M ℂ) ⟨?_, ?_⟩).2
    · rw [← hq]; ring
    · refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_cyclotomic]
      exact_mod_cast Nat.totient_pos.mpr hM
  refine ⟨(E %ₘ cyclotomic M ℤ).coeff 0, ?_⟩
  have h2 := congrArg (fun f => f.coeff 0) h1
  simpa using h2.symm

end

/-! ### Twists of characters and the pigeonhole argument -/

section

open Finset BurnsidePaqb

open Finset BurnsidePaqb

/-- For an irreducible character $\chi$ and $s \in G$ there is an algebraic integer $\omega$ with
$\sum_{k \sim s} \chi(zk) = \omega \chi(z)$ for every $z \in G$. -/
private theorem exists_class_scalar {G : Type} [Group G] [Fintype G] (χ : Irr G) (s : G) :
    ∃ ω : ℂ, IsIntegral ℤ ω ∧
      ∀ z : G, ∑ k ∈ conjClass s, Irr.charFun G χ (z * k) = ω * Irr.charFun G χ z := by
  classical
  let V := (Irr.repBundle G χ).1
  have hs : CategoryTheory.Simple V := (Irr.repBundle G χ).2
  let ρ : Representation ℂ G V := V.ρ
  have hir : ρ.IsIrreducible := irreducible_of_simple_fdrep G V
  have hχ (x : G) : Irr.charFun G χ x = ρ.character x := Irr.charFun_eq_repBundle_char G χ x
  have hnt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨ω, hω⟩ := exists_scalar_of_central ρ (classSum (conjClass s)) (classSum_central' s)
  have hA : ∑ x ∈ conjClass s, ρ x = ω • (1 : Module.End ℂ V) := by
    have hel : ρ.asAlgebraHom (classSum (conjClass s)) = ω • (1 : Module.End ℂ V) :=
      LinearMap.ext (hω ·)
    simpa only [classSum, map_sum, Representation.asAlgebraHom_of] using hel
  have ht (z : G) : ∑ x ∈ conjClass s, ρ.character (z * x) = ω * ρ.character z := by
    have he := congrArg (fun L : Module.End ℂ V ↦ LinearMap.trace ℂ V (ρ z * L)) hA
    simpa only [Representation.character, Finset.mul_sum, map_sum, ρ.map_mul, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul] using he
  refine ⟨ω, ?_, fun z => by simpa only [hχ] using ht z⟩
  have h1 := ht 1
  have hconst : ∀ x ∈ conjClass s, ρ.character (1 * x) = ρ.character s := by
    intro x hx
    obtain ⟨c, hc⟩ := isConj_iff.mp (mem_conjClass_iff.mp hx)
    rw [one_mul, ← hc]
    exact (Representation.char_conj ρ x c).symm
  rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul] at h1
  have hd : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have h2 := classSum_centralScalar_isIntegral ρ s
  rwa [h1, mul_div_cancel_right₀ _ hd] at h2

/-- The values of an irreducible character are algebraic integers. -/
private theorem isIntegral_charFun {G : Type} [Group G] [Finite G] (χ : Irr G) (x : G) :
    IsIntegral ℤ (Irr.charFun G χ x) := by
  rw [Irr.charFun_eq_repBundle_char]
  exact Representation.isIntegral_character _ x

/-- The values of a linear character of a finite group are algebraic integers. -/
private theorem isIntegral_linear {G : Type*} [Group G] [Finite G] (Λ : G →* ℂˣ) (x : G) :
    IsIntegral ℤ ((Λ x : ℂˣ) : ℂ) := by
  refine IsIntegral.of_pow (orderOf_pos x) ?_
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact isIntegral_one

/-- The average of $f$ over the coset $yO$. -/
private noncomputable def cosetAvg {G : Type} [Group G] (O : Subgroup G) [Fintype O] (y : G)
    (f : G → ℂ) : ℂ :=
  (Nat.card O : ℂ)⁻¹ * ∑ u : O, f (y * u)

/-- If $y$ centralizes $O$, the average over $yO$ of an irreducible character times a linear
character is an algebraic integer. -/
private theorem isIntegral_cosetAvg {G : Type} [Group G] [Finite G] (O : Subgroup G) [Fintype O]
    (y : G)
    (hy : ∀ u ∈ O, u * y = y * u) (χ : Irr G) (Λ : G →* ℂˣ) :
    IsIntegral ℤ (cosetAvg O y (fun x => Irr.charFun G χ x * (Λ x : ℂ))) := by
  have h := isIntegral_average (Irr.repBundle G χ).1.ρ O.subtype (Λ.comp O.subtype) y
    (fun u => hy u u.2)
  have h2 := (isIntegral_linear Λ y).mul h
  convert h2 using 1
  simp only [cosetAvg]
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Irr.charFun_eq_repBundle_char, ← hy u u.2]
  simp only [map_mul, Units.val_mul, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype]
  ring

/-- Let the $r$-group $R$ centralize $y$ and normalize $O$, where $y$ centralizes $O$ and $r \nmid
|O|$, and let every conjugate of $s$ centralized by $R$ lie in $O$. If the average of $\chi\Lambda$
over $yO$ is nonzero modulo an ideal above $r$, then $\Lambda(s)\omega$ is congruent to the size of
the class of $s$, where $\sum_{k \sim s} \chi(zk) = \omega \chi(z)$. -/
private theorem twist_congr {G : Type} [Group G] [Fintype G] {r : ℕ} [Fact r.Prime] (I : Residue r)
    (O R : Subgroup G) [Fintype O] (y s : G) (hR : IsPGroup r R)
    (hRO : ∀ t ∈ R, ∀ u ∈ O, t * u * t⁻¹ ∈ O) (hRy : ∀ t ∈ R, t * y = y * t)
    (hOy : ∀ u ∈ O, u * y = y * u) (hOr : ¬ r ∣ Nat.card O)
    (hs : ∀ k, IsConj k s → (∀ t ∈ R, t * k = k * t) → k ∈ O)
    (χ : Irr G) {ω : ℂ} (hωi : IsIntegral ℤ ω)
    (hω : ∀ z : G, ∑ k ∈ conjClass s, Irr.charFun G χ (z * k) = ω * Irr.charFun G χ z)
    (Λ : G →* ℂˣ) (hT : cosetAvg O y (fun x => Irr.charFun G χ x * (Λ x : ℂ)) ∉ I.carrier) :
    (Λ s : ℂ) * ω - ((conjClass s).card : ℂ) ∈ I.carrier := by
  classical
  let f : G → ℂ := fun x => Irr.charFun G χ x * (Λ x : ℂ)
  have hfcl (g h : G) : f (h * g * h⁻¹) = f g := by
    simp only [f, Irr.charFun_classfun, map_mul, map_inv, mul_inv_cancel_comm]
  have hfi (x : G) : IsIntegral ℤ (f x) := (isIntegral_charFun χ x).mul (isIntegral_linear Λ x)
  have hOC : (Nat.card O : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set T := cosetAvg O y f with hTdef
  have hTi : IsIntegral ℤ T := isIntegral_cosetAvg O y hOy χ Λ
  have hTsum : ∑ u : O, f (y * u) = (Nat.card O : ℂ) * T := by
    rw [hTdef, cosetAvg, mul_inv_cancel_left₀ hOC]
  -- sum over the class of `s`
  have hΛs {k : G} (hk : k ∈ conjClass s) : Λ k = Λ s := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (mem_conjClass_iff.mp hk)
    rw [← hc]
    simp only [map_mul, map_inv, mul_inv_cancel_comm]
  have hK (z : G) : ∑ k ∈ conjClass s, f (z * k) = (Λ s : ℂ) * ω * f z := by
    calc ∑ k ∈ conjClass s, f (z * k)
        = ∑ k ∈ conjClass s, (Λ s : ℂ) * (Λ z : ℂ) * Irr.charFun G χ (z * k) := by
          refine sum_congr rfl fun k hk => ?_
          simp only [f, map_mul, Units.val_mul, hΛs hk]
          ring
      _ = (Λ s : ℂ) * ω * f z := by
          rw [← mul_sum, hω]
          simp only [f]
          ring
  -- the action of `R` on `O × class`
  have hcl (t : R) {k : G} (hk : k ∈ conjClass s) : (t : G) * k * (t : G)⁻¹ ∈ conjClass s := by
    rw [mem_conjClass_iff] at hk ⊢
    exact IsConj.trans (isConj_iff.mpr ⟨(t : G)⁻¹, by group⟩) hk
  let _ : MulAction R O :=
    { smul := fun t u => ⟨t * u * (t : G)⁻¹, hRO t t.2 u u.2⟩
      one_smul := fun u => Subtype.ext (by
        change ((1 : R) : G) * u * ((1 : R) : G)⁻¹ = u
        simp)
      mul_smul := fun t t' u => Subtype.ext (by
        change ((t * t' : R) : G) * u * ((t * t' : R) : G)⁻¹ = t * (t' * u * (t' : G)⁻¹) * (t : G)⁻¹
        simp only [Subgroup.coe_mul]
        group) }
  let _ : MulAction R (conjClass s) :=
    { smul := fun t u => ⟨t * u * (t : G)⁻¹, hcl t u.2⟩
      one_smul := fun u => Subtype.ext (by
        change ((1 : R) : G) * u * ((1 : R) : G)⁻¹ = u
        simp)
      mul_smul := fun t t' u => Subtype.ext (by
        change ((t * t' : R) : G) * u * ((t * t' : R) : G)⁻¹ = t * (t' * u * (t' : G)⁻¹) * (t : G)⁻¹
        simp only [Subgroup.coe_mul]
        group) }
  have hsO (t : R) (u : O) : ((t • u : O) : G) = t * u * (t : G)⁻¹ := rfl
  have hsC (t : R) (k : conjClass s) : ((t • k : conjClass s) : G) = t * k * (t : G)⁻¹ := rfl
  have hyt (t : R) (z : G) : y * (t * z * (t : G)⁻¹) = t * (y * z) * (t : G)⁻¹ := by
    have := hRy t t.2
    simp only [← mul_assoc]
    rw [← this]
  have hfixO (u : O) : u ∈ MulAction.fixedPoints R O ↔ ∀ t ∈ R, t * u = u * t := by
    constructor
    · intro h t ht
      have := congrArg Subtype.val (h ⟨t, ht⟩)
      exact mul_inv_eq_iff_eq_mul.mp this
    · intro h t
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h t t.2))
  have hfixC (u : conjClass s) : u ∈ MulAction.fixedPoints R (conjClass s) ↔
      ∀ t ∈ R, t * u = u * t := by
    constructor
    · intro h t ht
      have := congrArg Subtype.val (h ⟨t, ht⟩)
      exact mul_inv_eq_iff_eq_mul.mp this
    · intro h t
      exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h t t.2))
  -- three congruences
  have h1 := sum_sub_sum_fixed_mem I hR (fun u : O => f (y * u))
    (fun t u => by rw [hsO, hyt, hfcl]) (fun u => hfi _)
  have h2 := sum_sub_sum_fixed_mem I hR (fun _ : conjClass s => (1 : ℂ))
    (fun t u => rfl) (fun u => isIntegral_one)
  have h3 := sum_sub_sum_fixed_mem I hR (fun x : O × conjClass s => f (y * x.1 * x.2))
    (fun t x => by
      change f (y * ((t • x.1 : O) : G) * ((t • x.2 : conjClass s) : G)) = _
      rw [hsO, hsC, hyt, ← hfcl (y * x.1 * x.2) t]
      congr 1
      group) (fun u => hfi _)
  -- evaluate the sum over the fixed points of the product
  have h4 : ∑ x : O × conjClass s with x ∈ MulAction.fixedPoints R (O × conjClass s),
      f (y * x.1 * x.2) =
      (∑ k : conjClass s with k ∈ MulAction.fixedPoints R (conjClass s), (1 : ℂ)) *
        ∑ u : O with u ∈ MulAction.fixedPoints R O, f (y * u) := by
    have hfe : (univ.filter fun x : O × conjClass s =>
        x ∈ MulAction.fixedPoints R (O × conjClass s)) =
        (univ.filter fun u : O => u ∈ MulAction.fixedPoints R O) ×ˢ
          (univ.filter fun k : conjClass s => k ∈ MulAction.fixedPoints R (conjClass s)) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_product, MulAction.mem_fixedPoints,
        Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, forall_and]
    rw [hfe, sum_product_right, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [one_mul]
    have hkf := (hfixC k).mp (mem_filter.mp hk).2
    have hkO : (k : G) ∈ O := hs k (mem_conjClass_iff.mp k.2) hkf
    refine sum_equiv (Equiv.mulRight (⟨k, hkO⟩ : O)) (fun u => ?_) (fun u _ => ?_)
    · simp only [mem_filter, mem_univ, true_and, hfixO, Equiv.coe_mulRight, Subgroup.coe_mul]
      constructor
      · intro h t ht
        rw [← mul_assoc, h t ht, mul_assoc, hkf t ht, mul_assoc]
      · intro h t ht
        have h5 := h t ht
        rw [mul_assoc (u : G), ← hkf t ht, ← mul_assoc, ← mul_assoc] at h5
        exact mul_right_cancel h5
    · simp [mul_assoc]
  have h5 : ∑ x : O × conjClass s, f (y * x.1 * x.2) =
      (Λ s : ℂ) * ω * ((Nat.card O : ℂ) * T) := by
    rw [Fintype.sum_prod_type, ← hTsum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← hK]
    exact Finset.sum_coe_sort (conjClass s) (fun k => f (y * u * k))
  rw [h4, h5] at h3
  rw [hTsum] at h1
  have h6 : ∑ k : conjClass s, (1 : ℂ) = ((conjClass s).card : ℂ) := by simp
  rw [h6] at h2
  set A := ∑ u : O with u ∈ MulAction.fixedPoints R O, f (y * u)
  set B := ∑ k : conjClass s with k ∈ MulAction.fixedPoints R (conjClass s), (1 : ℂ)
  have hBi : IsIntegral ℤ B := IsIntegral.sum _ fun _ _ => isIntegral_one
  have h7 : (Nat.card O : ℂ) * T * ((Λ s : ℂ) * ω - ((conjClass s).card : ℂ)) ∈ I.carrier := by
    have e : (Nat.card O : ℂ) * T * ((Λ s : ℂ) * ω - ((conjClass s).card : ℂ)) =
        ((Λ s : ℂ) * ω * ((Nat.card O : ℂ) * T) - B * A) -
          B * ((Nat.card O : ℂ) * T - A) -
          ((Nat.card O : ℂ) * T) * (((conjClass s).card : ℂ) - B) := by ring
    rw [e]
    exact I.carrier.sub_mem (I.carrier.sub_mem h3 (I.mul_mem _ _ hBi h1))
      (I.mul_mem _ _ ((isIntegral_natCast _).mul hTi) h2)
  have h8 : IsIntegral ℤ ((Λ s : ℂ) * ω - ((conjClass s).card : ℂ)) :=
    ((isIntegral_linear Λ s).mul hωi).sub (isIntegral_natCast _)
  rcases I.prime _ _ ((isIntegral_natCast _).mul hTi) h8 h7 with h | h
  · rcases I.prime _ _ (isIntegral_natCast _) hTi h with h | h
    · exact absurd (by exact_mod_cast I.dvd_of_mem (Nat.card O) (by exact_mod_cast h)) hOr
    · exact absurd h hT
  · exact h

/-- The average over $yO$ of a linear character trivial at $y$ is $1$ if the character is trivial on
$O$ and $0$ otherwise. -/
private theorem cosetAvg_linear {G : Type} [Group G] (O : Subgroup G) [Fintype O] (y : G)
    (Λ : G →* ℂˣ)
    (hy : Λ y = 1) [Decidable (∀ u ∈ O, Λ u = 1)] :
    cosetAvg O y (fun x => (Λ x : ℂ)) = if ∀ u ∈ O, Λ u = 1 then 1 else 0 := by
  have hO : (Nat.card O : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [cosetAvg, map_mul, hy, one_mul]
  split_ifs with h
  · rw [sum_congr rfl (fun u _ => by rw [h u u.2, Units.val_one])]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    exact inv_mul_cancel₀ hO
  · push Not at h
    obtain ⟨u, hu, hne⟩ := h
    let f : O →* ℂ := (Units.coeHom ℂ).comp (Λ.comp O.subtype)
    have hf : f ≠ 1 := by
      intro hf
      apply hne
      have := DFunLike.congr_fun hf ⟨u, hu⟩
      exact Units.ext (by simpa [f] using this)
    have := sum_hom_units_eq_zero f hf
    rw [show ∑ u : O, ((Λ (u : G) : ℂˣ) : ℂ) = ∑ u : O, f u from rfl, this, mul_zero]

/-- **Pigeonhole for twists.** There is no class function $\alpha = \sum_\chi c_\chi \chi$ with
integers $c_\chi$, $\sum_\chi c_\chi^2 = |E| + 1$ and $c_1 = -1$ that equals $\sum_{w \in E}
(\Lambda_w - 1)$ on the coset $yO$, where the linear characters $\Lambda_w$ are trivial at $y$ and
take distinct values different from $1$ at $s \in O$, and $y$, $O$, $R$, $s$ and $r$ satisfy the
listed conditions. -/
private theorem character_contradiction {G : Type} [Group G] [Fintype G] {p r : ℕ} (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (α : G → ℂ) (c : Irr G → ℤ)
    (hα : ∀ g, α g = ∑ χ, (c χ : ℂ) * Irr.charFun G χ g)
    {E : Type*} [Fintype E] (hc : ∑ χ, c χ ^ 2 = Fintype.card E + 1) (hc1 : c (Irr.triv G) = -1)
    (O R : Subgroup G) (y s : G) (hR : IsPGroup r R)
    (hRO : ∀ t ∈ R, ∀ u ∈ O, t * u * t⁻¹ ∈ O) (hRy : ∀ t ∈ R, t * y = y * t)
    (hOy : ∀ u ∈ O, u * y = y * u) (hOr : ¬ r ∣ Nat.card O)
    (hsO : s ∈ O) (hsp : s ^ p = 1)
    (hs : ∀ k, IsConj k s → (∀ t ∈ R, t * k = k * t) → k ∈ O)
    (hKr : ¬ r ∣ (conjClass s).card) (hE : ¬ (r : ℤ) ∣ (Fintype.card E : ℤ) - 1)
    (Λ : E → (G →* ℂˣ)) (hΛy : ∀ w, Λ w y = 1) (hΛ1 : ∀ w, Λ w s ≠ 1)
    (hΛi : Function.Injective fun w => Λ w s)
    (hαO : ∀ u ∈ O, α (y * u) = ∑ w, ((Λ w u : ℂ) - 1)) : False := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  let _ : Fintype O := Fintype.ofFinite O
  obtain ⟨I⟩ := exists_residue hr
  let L : Option E → (G →* ℂˣ) := fun j => j.elim 1 fun w => (Λ w)⁻¹
  have hLs : Function.Injective fun j => L j s := by
    rintro (_ | w) (_ | w') h
    · rfl
    · exact absurd (by simpa [L] using h.symm) (hΛ1 w')
    · exact absurd (by simpa [L] using h) (hΛ1 w)
    · exact congrArg some (hΛi (by simpa [L] using h))
  have hLy (j : Option E) : L j y = 1 := by
    rcases j with _ | w
    · rfl
    · simp [L, hΛy]
  let T : Irr G → Option E → ℂ := fun χ j => cosetAvg O y (fun x => Irr.charFun G χ x * (L j x : ℂ))
  have hTi (χ : Irr G) (j : Option E) : IsIntegral ℤ (T χ j) := isIntegral_cosetAvg O y hOy χ (L j)
  -- the averages of `α` against the twists
  have hexp (j : Option E) :
      cosetAvg O y (fun x => α x * (L j x : ℂ)) = ∑ χ, (c χ : ℂ) * T χ j := by
    simp only [cosetAvg, T, hα, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => sum_congr rfl fun u _ => ?_
    ring
  have hval (j : Option E) : cosetAvg O y (fun x => α x * (L j x : ℂ)) =
      ∑ w, (cosetAvg O y (fun x => ((Λ w * L j) x : ℂ)) - cosetAvg O y (fun x => (L j x : ℂ))) := by
    simp only [cosetAvg, ← mul_sub, ← sum_sub_distrib, ← mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [hαO u u.2, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    simp only [MonoidHom.mul_apply, map_mul, hΛy, hLy, one_mul, Units.val_mul]
    ring
  have hlin (Λ' : G →* ℂˣ) (hy' : Λ' y = 1) : cosetAvg O y (fun x => (Λ' x : ℂ)) =
      if ∀ u ∈ O, Λ' u = 1 then 1 else 0 := cosetAvg_linear O y Λ' hy'
  have hsome (w w' : E) : cosetAvg O y (fun x => ((Λ w' * L (some w)) x : ℂ)) =
      if w' = w then 1 else 0 := by
    rw [hlin _ (by rw [MonoidHom.mul_apply, hΛy, hLy, one_mul])]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · have h1 := h s hsO
      exact hΛi (by simpa [L, mul_inv_eq_one] using h1)
    · rintro rfl u -
      simp [L]
  have hLsome (w : E) : cosetAvg O y (fun x => (L (some w) x : ℂ)) = 0 := by
    rw [hlin _ (hLy _), ite_eq_right]
    intro h
    exact hΛ1 w (by simpa [L] using h s hsO)
  have hLnone : cosetAvg O y (fun x => (L none x : ℂ)) = 1 := by
    rw [hlin _ (hLy _), ite_eq_left]
    intro u _
    rfl
  have hΛnone (w : E) : cosetAvg O y (fun x => ((Λ w * L none) x : ℂ)) = 0 := by
    rw [hlin _ (by rw [MonoidHom.mul_apply, hΛy, hLy, one_mul]), ite_eq_right]
    intro h
    exact hΛ1 w (by simpa [L] using h s hsO)
  have htriv (j : Option E) : T (Irr.triv G) j = cosetAvg O y (fun x => (L j x : ℂ)) := by
    simp only [T, Irr.charFun_triv, one_mul]
  -- the sum over the nontrivial characters is an integer prime to `r`
  have hrest (j : Option E) : ∃ n : ℤ, ¬ (r : ℤ) ∣ n ∧
      ∑ χ ∈ univ.erase (Irr.triv G), (c χ : ℂ) * T χ j = n := by
    have h1 := hexp j
    rw [hval j, ← add_sum_erase univ _ (mem_univ (Irr.triv G)), hc1, htriv] at h1
    rcases j with _ | w
    · refine ⟨-((Fintype.card E : ℤ) - 1), by rwa [dvd_neg], ?_⟩
      simp only [hΛnone, hLnone, sum_const, card_univ, nsmul_eq_mul] at h1
      push_cast
      linear_combination -h1
    · refine ⟨1, fun h => hr.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast h)), ?_⟩
      simp only [hsome, hLsome, sub_zero, sum_ite_eq', mem_univ, ite_true, mul_zero,
        zero_add] at h1
      push_cast
      exact h1.symm
  have hex (j : Option E) : ∃ χ, χ ≠ Irr.triv G ∧ c χ ≠ 0 ∧ T χ j ∉ I.carrier := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn, hsum⟩ := hrest j
    refine hn (I.dvd_of_mem n ?_)
    rw [← hsum]
    refine I.carrier.sum_mem fun χ hχ => ?_
    by_cases h0 : c χ = 0
    · simp [h0]
    · exact I.mul_mem _ _ (isIntegral_algebraMap (R := ℤ) (x := c χ))
        (hcon χ (mem_erase.mp hχ).1 h0)
  choose X hX1 hX2 hX3 using hex
  -- pigeonhole
  let A : Finset (Irr G) := (univ.erase (Irr.triv G)).filter fun χ => c χ ≠ 0
  have hA : A.card ≤ Fintype.card E := by
    have h1 : (A.card : ℤ) ≤ ∑ χ ∈ univ.erase (Irr.triv G), c χ ^ 2 := by
      rw [card_filter]
      push_cast
      refine sum_le_sum fun χ _ => ?_
      split_ifs with h
      · have := Int.one_le_abs h
        rw [← sq_abs]
        nlinarith
      · positivity
    rw [← add_sum_erase univ _ (mem_univ (Irr.triv G)), hc1] at hc
    have : (A.card : ℤ) ≤ Fintype.card E := by linarith
    exact_mod_cast this
  obtain ⟨j, -, j', -, hjj, hXX⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (univ : Finset (Option E))) (t := A) (f := X)
    (by rw [card_univ, Fintype.card_option]; omega)
    (fun j _ => by
      simp only [A, coe_filter, mem_erase, mem_univ, and_true, Set.mem_ofPred_eq]
      exact ⟨hX1 j, hX2 j⟩)
  obtain ⟨ω, hωi, hω⟩ := exists_class_scalar (X j) s
  have t1 := twist_congr I O R y s hR hRO hRy hOy hOr hs (X j) hωi hω (L j) (hX3 j)
  have t2 := twist_congr I O R y s hR hRO hRy hOy hOr hs (X j) hωi hω (L j')
    (by rw [hXX]; exact hX3 j')
  have t3 : ω * ((L j s : ℂ) - (L j' s : ℂ)) ∈ I.carrier := by
    have := I.carrier.sub_mem t1 t2
    convert this using 1
    ring
  have hωI : ω ∉ I.carrier := by
    intro h
    have h1 := I.carrier.sub_mem (I.mul_mem _ _ (isIntegral_linear (L j) s) h) t1
    rw [sub_sub_cancel] at h1
    exact hKr (by exact_mod_cast I.dvd_of_mem (conjClass s).card (by exact_mod_cast h1))
  have hpow (j : Option E) : ((L j s : ℂˣ) : ℂ) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hsp, map_one, Units.val_one]
  have t4 := (I.prime _ _ hωi ((isIntegral_linear _ s).sub (isIntegral_linear _ s)) t3).resolve_left
    hωI
  exact hjj (hLs (Units.ext (rootsOfUnity_eq_of_sub_mem hp hr hpr I (hpow j) (hpow j') t4)))

end

/-! ### Decomposition into `p`-parts and averages over conjugates -/

section

open Finset BurnsidePaqb

open Finset BurnsidePaqb

/-! ### functions with polynomial power maps -/

/-- For every $g$ some integer polynomial takes the value $f(g^k)$ at $\omega^k$, for all $k$. -/
private def PolyPow {G : Type} [Group G] (ω : ℂ) (f : G → ℂ) : Prop :=
  ∃ E : G → Polynomial ℤ, ∀ g k, f (g ^ k) = Polynomial.aeval (ω ^ k) (E g)

/-- `PolyPow` is stable under products. -/
private theorem PolyPow.mul {G : Type} [Group G] {ω : ℂ} {f₁ f₂ : G → ℂ} (h₁ : PolyPow ω f₁)
    (h₂ : PolyPow ω f₂) : PolyPow ω fun g => f₁ g * f₂ g := by
  obtain ⟨E₁, h₁⟩ := h₁
  obtain ⟨E₂, h₂⟩ := h₂
  exact ⟨fun g => E₁ g * E₂ g, fun g k => by simp only [h₁, h₂, map_mul]⟩

/-- `PolyPow` holds for $g \mapsto \chi(g^{-1})$, with $\omega$ a primitive $|G|$-th root of unity.
-/
private theorem polyPow_charFun_inv {G : Type} [Group G] [Finite G] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (Nat.card G)) (χ : Irr G) :
    PolyPow ω fun g => Irr.charFun G χ g⁻¹ := by
  have h (g : G) : ∃ E : Polynomial ℤ, ∀ k : ℕ,
      Irr.charFun G χ (g ^ k)⁻¹ = Polynomial.aeval (ω ^ k) E := by
    let ρ : Representation ℂ G _ := (Irr.repBundle G χ).1.ρ
    obtain ⟨d, hd⟩ := trace_pow_eq_sum (ρ g⁻¹) (M := Nat.card G) Nat.card_pos
      (by rw [← map_pow, pow_card_eq_one', map_one]) hω
    refine ⟨∑ j ∈ range (Nat.card G), (d j : Polynomial ℤ) * Polynomial.X ^ j, fun k => ?_⟩
    rw [Irr.charFun_eq_repBundle_char, ← inv_pow]
    simp only [map_sum, map_mul, map_natCast, map_pow, Polynomial.aeval_X]
    have := hd k
    rw [← map_pow] at this
    rw [Representation.character]
    refine this.trans (sum_congr rfl fun j _ => ?_)
    rw [← pow_mul, mul_comm k j]
  choose E hE using h
  exact ⟨E, hE⟩

/-- If `ω` is a primitive `|G|`-th root of unity, the sum over `G` of a function satisfying
`PolyPow ω` is an integer. -/
private theorem exists_int_sum_of_polyPow {G : Type} [Group G] [Fintype G] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (Nat.card G)) {f : G → ℂ} (hf : PolyPow ω f) :
    ∃ z : ℤ, ∑ g, f g = z := by
  obtain ⟨E, hE⟩ := hf
  refine exists_int_of_aeval_const Nat.card_pos hω (∑ g, E g) _ fun k hk => ?_
  rw [map_sum]
  simp only [← hE]
  exact Fintype.sum_equiv (powCoprime hk.symm) _ _ fun g => rfl

/-! ### decomposition into `p`-part and `p'`-part -/

section Decomposition

variable {G : Type} [Group G] [Fintype G] {a m : ℕ}

/-- Exponents $n$ and $n'$ such that $g^n$ and $g^{n'}$ are the $a$-part and the $m$-part of $g$
when $g^{am} = 1$ and $a$, $m$ are coprime. -/
private theorem exists_exponents (hcop : a.Coprime m) : ∃ n n' : ℕ, n ≡ 1 [MOD a] ∧ m ∣ n ∧
    a ∣ n' ∧ n' ≡ 1 [MOD m] ∧ n + n' ≡ 1 [MOD (a * m)] := by
  obtain ⟨n, h1, h2⟩ := Nat.chineseRemainder hcop 1 0
  obtain ⟨n', h3, h4⟩ := Nat.chineseRemainder hcop 0 1
  refine ⟨n, n', h1, (Nat.modEq_zero_iff_dvd).mp h2, (Nat.modEq_zero_iff_dvd).mp h3, h4, ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  exact ⟨by simpa using h1.add h3, by simpa using h2.add h4⟩

omit [Fintype G] in
/-- If $g^b = 1$ and $n \equiv 1$ modulo $b$, then $g^n = g$. -/
private theorem pow_eq_of_modEq {g : G} {b n : ℕ} (hg : g ^ b = 1) (h : n ≡ 1 [MOD b]) :
    g ^ n = g := by
  conv_rhs => rw [← pow_one g]
  exact pow_eq_pow_iff_modEq.mpr (h.of_dvd (orderOf_dvd_of_pow_eq_one hg))

/-- If $|G| = am$ with $a$, $m$ coprime, every element is uniquely a product $hu$ of commuting
elements with $h^a = 1$ and $u^m = 1$. -/
private theorem sum_decomposition [DecidableEq G] (hcard : Nat.card G = a * m) (hcop : a.Coprime m)
    (F : G → ℂ) :
    ∑ g, F g = ∑ h with h ^ a = 1, ∑ u with (u ^ m = 1 ∧ h * u = u * h), F (h * u) := by
  obtain ⟨n, n', h1, h2, h3, h4, h5⟩ := exists_exponents hcop
  have hG (g : G) : g ^ (a * m) = 1 := by rw [← hcard, pow_card_eq_one']
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ => x.1 * x.2) (fun g _ => ⟨g ^ n, g ^ n'⟩) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact mem_univ _
  · intro g _
    simp only [mem_sigma, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, (Commute.pow_pow (Commute.refl g) n n').eq⟩
    · obtain ⟨k, rfl⟩ := h2
      rw [← pow_mul, show m * k * a = a * m * k by ring, pow_mul, hG, one_pow]
    · obtain ⟨k, rfl⟩ := h3
      rw [← pow_mul, show a * k * m = a * m * k by ring, pow_mul, hG, one_pow]
  · rintro ⟨h, u⟩ hx
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx
    obtain ⟨hh, hu, hc⟩ := hx
    have hc' : Commute h u := hc
    have e1 : u ^ n = 1 := by
      obtain ⟨k, rfl⟩ := h2
      rw [pow_mul, hu, one_pow]
    have e2 : h ^ n' = 1 := by
      obtain ⟨k, rfl⟩ := h3
      rw [pow_mul, hh, one_pow]
    simp only [hc'.mul_pow, e1, e2, mul_one, one_mul, pow_eq_of_modEq hh h1,
      pow_eq_of_modEq hu h4]
  · intro g _
    rw [← pow_add]
    exact pow_eq_of_modEq (hG g) h5
  · intro x _
    rfl

end Decomposition

/-! ### averaging over conjugates -/

/-- The number of elements $x$ with $x^{-1} h x \in S$. -/
private noncomputable def conjCount {G : Type} [Group G] (S : Subgroup G) (h : G) : ℕ :=
  Nat.card {x : G // x⁻¹ * h * x ∈ S}

/-- For a class function $F$, the sum of $F(h)$ times the number of $x$ with $x^{-1}hx \in S$ is
$|G|$ times the sum of $F$ over $S$. -/
private theorem sum_mul_conjCount {G : Type} [Group G] [Fintype G] (S : Subgroup G) [Fintype S]
    (F : G → ℂ) (hF : ∀ g h : G, F (h * g * h⁻¹) = F g) :
    ∑ h, F h * conjCount S h = (Nat.card G : ℂ) * ∑ s : S, F s := by
  classical
  have h1 (h : G) : F h * (conjCount S h : ℂ) =
      ∑ x : G, if x⁻¹ * h * x ∈ S then F (x⁻¹ * h * x) else 0 := by
    have h2 (x : G) : F (x⁻¹ * h * x) = F h := by simpa using hF h x⁻¹
    simp only [h2]
    rw [conjCount, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_comm]
  simp only [h1]
  rw [sum_comm]
  have h3 (x : G) : ∑ h : G, (if x⁻¹ * h * x ∈ S then F (x⁻¹ * h * x) else 0) =
      ∑ s : S, F s := by
    have h4 : ∑ h : G, (if x⁻¹ * h * x ∈ S then F (x⁻¹ * h * x) else 0) =
        ∑ h : G, if h ∈ S then F h else 0 :=
      Fintype.sum_equiv ((MulAut.conj x⁻¹).toEquiv) _ _ fun h => by simp
    rw [h4, ← sum_filter]
    exact (sum_subtype (univ.filter (· ∈ S)) (fun x => by simp) F)
  simp only [h3, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]

end

/-! ### Integrality of sums over commuting elements -/

section

open Finset BurnsidePaqb

open Finset BurnsidePaqb

section Alpha

variable {G : Type} [Group G]

/-- The number of cosets $xS$ fixed by $h$. -/
private noncomputable def cosetFix (S : Subgroup G) (h : G) : ℕ := Nat.card {q : G ⧸ S // h • q = q}

/-- The number of $x$ with $x^{-1} h x \in S$ is $|S|$ times the number of cosets of $S$ fixed by
$h$. -/
private theorem conjCount_eq (S : Subgroup G) (h : G) :
    conjCount S h = Nat.card S * cosetFix S h := by
  have h1 := QuotientGroup.card_preimage_mk S {q : G ⧸ S | h • q = q}
  rw [cosetFix, conjCount]
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)) h1
  change _ ↔ h • (QuotientGroup.mk x : G ⧸ S) = QuotientGroup.mk x
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq, smul_eq_mul, mul_assoc]

/-- `conjCount` is a class function. -/
private theorem conjCount_conj (S : Subgroup G) (h z : G) :
    conjCount S (z * h * z⁻¹) = conjCount S h := by
  refine Nat.card_congr ((Equiv.mulLeft z⁻¹).subtypeEquiv fun x => ?_)
  simp [mul_assoc]

/-- `cosetFix` is a class function. -/
private theorem cosetFix_conj (S : Subgroup G) [Finite S] (h z : G) :
    cosetFix S (z * h * z⁻¹) = cosetFix S h := by
  have h1 := conjCount_conj S h z
  rw [conjCount_eq, conjCount_eq] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1

/-- A $p$-element fixes a number of cosets of $S$ prime to $p$ if the index of $S$ is prime to $p$.
-/
private theorem not_dvd_cosetFix [Finite G] {p : ℕ} [Fact p.Prime] (S : Subgroup G)
    (hS : ¬ p ∣ S.index) {h : G} (hh : IsPGroup p (Subgroup.zpowers h)) :
    ¬ p ∣ cosetFix S h := by
  have h1 := hh.card_modEq_card_fixedPoints (G ⧸ S)
  have h2 : Nat.card (MulAction.fixedPoints (Subgroup.zpowers h) (G ⧸ S)) = cosetFix S h := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
    constructor
    · intro hq
      exact hq ⟨h, Subgroup.mem_zpowers h⟩
    · rintro hq ⟨_, n, rfl⟩
      exact (MulAction.mem_stabilizer_iff (G := G) (a := q)).mp
        ((MulAction.stabilizer G q).zpow_mem (MulAction.mem_stabilizer_iff.mpr hq) n)
  rw [h2] at h1
  intro hdvd
  exact hS ((Nat.modEq_zero_iff_dvd).mp (h1.trans ((Nat.modEq_zero_iff_dvd).mpr hdvd)))

variable [Fintype G]

open Classical in
/-- The sum of $\chi((hu)^{-1})$ over the elements $u$ commuting with $h$ with $u^m = 1$. -/
private noncomputable def commSum (m : ℕ) (χ : Irr G) (h : G) : ℂ :=
  ∑ u with (u ^ m = 1 ∧ h * u = u * h), Irr.charFun G χ (h * u)⁻¹

open Classical in
/-- The number of elements $u$ commuting with $h$ with $u^m = 1$. -/
private noncomputable def commCount (m : ℕ) (h : G) : ℕ :=
  (univ.filter fun u : G => u ^ m = 1 ∧ h * u = u * h).card

omit [Fintype G] in
/-- The conditions $u^m = 1$ and $hu = uh$ are invariant under simultaneous conjugation. -/
private theorem comm_conj_iff (m : ℕ) (h z u : G) :
    ((z * u * z⁻¹) ^ m = 1 ∧ z * h * z⁻¹ * (z * u * z⁻¹) = z * u * z⁻¹ * (z * h * z⁻¹)) ↔
      (u ^ m = 1 ∧ h * u = u * h) := by
  rw [conj_pow, conj_eq_one_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro H
    have := congrArg (fun x => z⁻¹ * x * z) H
    simpa [mul_assoc] using this
  · intro H
    have := congrArg (fun x => z * x * z⁻¹) H
    simpa [mul_assoc] using this

/-- `commSum` is a class function. -/
private theorem commSum_conj (m : ℕ) (χ : Irr G) (h z : G) :
    commSum m χ (z * h * z⁻¹) = commSum m χ h := by
  classical
  simp only [commSum]
  symm
  refine sum_equiv (MulAut.conj z).toEquiv (fun u => ?_) fun u _ => ?_
  · simp only [mem_filter, mem_univ, true_and, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      MulAut.conj_apply]
    exact (comm_conj_iff m h z u).symm
  · simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
    rw [← Irr.charFun_classfun G χ (h * u)⁻¹ z]
    congr 1
    group

/-- `commCount` is a class function. -/
private theorem commCount_conj (m : ℕ) (h z : G) :
    commCount m (z * h * z⁻¹) = commCount m h := by
  classical
  simp only [commCount]
  symm
  refine card_equiv (MulAut.conj z).toEquiv fun u => ?_
  simp only [mem_filter, mem_univ, true_and, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulAut.conj_apply]
  exact (comm_conj_iff m h z u).symm

/-- The average over $S$ of a linear character times `commSum` times a power of `cosetFix` is an
algebraic integer. -/
private theorem isIntegral_sum_commSum (m : ℕ) (χ : Irr G) (S : Subgroup G) [Fintype S]
    (lam : S →* ℂˣ) (k : ℕ) :
    IsIntegral ℤ ((Nat.card S : ℂ)⁻¹ *
      ∑ s : S, (lam s : ℂ) * commSum m χ (s : G) * (cosetFix S (s : G) : ℂ) ^ k) := by
  classical
  let U := {u : G // u ^ m = 1}
  let _ : MulAction S U :=
    { smul := fun t u => ⟨t * u * (t : G)⁻¹, by rw [conj_pow, u.2]; simp⟩
      one_smul := fun u => Subtype.ext (by
        change ((1 : S) : G) * u * ((1 : S) : G)⁻¹ = u
        simp)
      mul_smul := fun t t' u => Subtype.ext (by
        change ((t * t' : S) : G) * u * ((t * t' : S) : G)⁻¹ = t * (t' * u * (t' : G)⁻¹) * (t : G)⁻¹
        simp only [Subgroup.coe_mul]
        group) }
  have hsU (t : S) (u : U) : ((t • u : U) : G) = t * u * (t : G)⁻¹ := rfl
  let _ : Fintype (G ⧸ S) := Fintype.ofFinite _
  let X := (Fin k → G ⧸ S) × U
  let B : X → ℂ := fun x => ∑ s : S, if s • x = x then
    (lam s : ℂ) * Irr.charFun G χ ((s : G) * (x.2 : G))⁻¹ else 0
  have hB (t : S) (x : X) : B (t • x) = B x := by
    symm
    refine Fintype.sum_equiv (MulAut.conj t).toEquiv _ _ fun s => ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply]
    refine if_congr ?_ ?_ rfl
    · rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
    · congr 1
      · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      · rw [Prod.smul_snd, hsU, ← Irr.charFun_classfun G χ ((s : G) * (x.2 : G))⁻¹ (t : G)]
        congr 1
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
  have hBint (x : X) :
      IsIntegral ℤ ((Nat.card (MulAction.stabilizer S x) : ℂ)⁻¹ * B x) := by
    let K := MulAction.stabilizer S x
    have hK (k : K) : (k : S) • x = x := k.2
    have hcomm (k : K) : ((k : S) : G) * (x.2 : G) = (x.2 : G) * ((k : S) : G) := by
      have h1 : (((k : S) • x.2 : U) : G) = (x.2 : G) :=
        congrArg (fun y : X => (y.2 : G)) (hK k)
      rw [hsU] at h1
      exact mul_inv_eq_iff_eq_mul.mp h1
    have h1 := isIntegral_average (Irr.repBundle G χ).1.ρ (S.subtype.comp K.subtype)
      (lam⁻¹.comp K.subtype) (x.2 : G)⁻¹ (fun k => (Commute.inv_right (hcomm k)).eq)
    convert h1 using 2
    change ∑ s : S, (if s • x = x then _ else 0) = _
    rw [← sum_filter, sum_subtype (p := fun s => s ∈ K) _ (fun s => by
      simp [K, MulAction.mem_stabilizer_iff])]
    refine Fintype.sum_equiv (Equiv.inv K) _ _ fun k => ?_
    simp only [Equiv.inv_apply, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      MonoidHom.inv_apply, map_inv, inv_inv]
    rw [Irr.charFun_eq_repBundle_char, hcomm k, mul_inv_rev]
  have h := isIntegral_sum_stabilizer (K := S) B hB hBint
  convert h using 2
  simp only [B]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  have h1 (y : Fin k → G ⧸ S) (u : U) : (s • ((y, u) : X) = (y, u)) ↔
      (s • y = y ∧ s • u = u) := by
    rw [Prod.smul_mk, Prod.mk.injEq]
  simp only [h1, ite_and]
  have h2 (y : Fin k → G ⧸ S) : (∑ u : U, if s • y = y then (if s • u = u then
      (lam s : ℂ) * Irr.charFun G χ ((s : G) * (u : G))⁻¹ else 0) else 0) =
      if s • y = y then (lam s : ℂ) * commSum m χ (s : G) else 0 := by
    split_ifs
    · rw [← sum_filter, commSum, mul_sum]
      refine sum_bij (fun u _ => (u : G)) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact ⟨u.2, mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val hu)⟩
      · intro u _ v _ h
        exact Subtype.ext h
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        exact ⟨⟨u, hu.1⟩, by
          simp only [mem_filter, mem_univ, true_and]
          exact Subtype.ext (mul_inv_eq_iff_eq_mul.mpr hu.2), rfl⟩
      · intro u _
        rfl
    · exact sum_const_zero
  simp only [h2]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [cosetFix, ← Nat.cast_pow]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fintype.card_piFinset_const]
  congr 1
  ext y
  simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, funext_iff, Pi.smul_apply]
  rfl

end Alpha

end

/-! ### A class function with few constituents -/

section

open Finset BurnsidePaqb
open scoped Pointwise

section Alpha

variable {G : Type} [Group G]

/-- The sum $\sum_w (\lambda_w(s) - 1)$ for a family of linear characters $\lambda_w$ of $S$. -/
private noncomputable def charSum {S : Subgroup G} {E : Type*} [Fintype E] (lam : E → (S →* ℂˣ))
    (s : S) :
    ℂ := ∑ w, ((lam w s : ℂ) - 1)

open Classical in
/-- The value of `charSum` at an element of $S$ conjugate to $h$, or $0$ if there is none. -/
private noncomputable def charSumExt {S : Subgroup G} {E : Type*} [Fintype E] (lam : E → (S →* ℂˣ))
    (h : G) :
    ℂ := if H : ∃ x : G, x⁻¹ * h * x ∈ S then charSum lam ⟨_, H.choose_spec⟩ else 0

section

variable {S : Subgroup G} {E : Type*} [Fintype E] {lam : E → (S →* ℂˣ)}
  (hstab : ∀ (x : G) (s t : S), x⁻¹ * s * x = t → charSum lam s = charSum lam t)

include hstab in
/-- If `charSum` is invariant under fusion in $S$, then `charSumExt` at $h$ is the value of
`charSum` at any conjugate of $h$ in $S$. -/
private theorem charSumExt_eq {h x : G} {s : S} (hx : x⁻¹ * h * x = s) :
    charSumExt lam h = charSum lam s := by
  have H : ∃ x : G, x⁻¹ * h * x ∈ S := ⟨x, hx ▸ s.2⟩
  rw [charSumExt, dite_eq_left H]
  refine hstab (H.choose⁻¹ * x) _ _ ?_
  rw [← hx]
  group

include hstab in
/-- If `charSum` is invariant under fusion in $S$, then `charSumExt` is a class function. -/
private theorem charSumExt_conj (h z : G) : charSumExt lam (z * h * z⁻¹) = charSumExt lam h := by
  by_cases H : ∃ x : G, x⁻¹ * h * x ∈ S
  · obtain ⟨x, hx⟩ := H
    rw [charSumExt_eq hstab (h := h) (x := x) (s := ⟨_, hx⟩) rfl]
    exact charSumExt_eq hstab (x := z * x) (s := ⟨_, hx⟩) (by group)
  · have H' : ¬ ∃ x : G, x⁻¹ * (z * h * z⁻¹) * x ∈ S := by
      rintro ⟨x, hx⟩
      exact H ⟨z⁻¹ * x, by simpa [mul_assoc] using hx⟩
    rw [charSumExt, charSumExt, dite_eq_right H, dite_eq_right H']

/-- The values of `charSum` are algebraic integers. -/
private theorem isIntegral_charSum [Finite S] (s : S) : IsIntegral ℤ (charSum lam s) :=
  IsIntegral.sum _ fun w _ => (isIntegral_linear (lam w) s).sub isIntegral_one

/-- The values of `charSumExt` are algebraic integers. -/
private theorem isIntegral_charSumExt [Finite S] (h : G) : IsIntegral ℤ (charSumExt lam h) := by
  rw [charSumExt]
  split_ifs
  · exact isIntegral_charSum _
  · exact isIntegral_zero

/-- The values of a nontrivial linear character sum to $0$. -/
private theorem sum_linear {K : Type*} [Group K] [Fintype K] (η : K →* ℂˣ) (h : η ≠ 1) :
    ∑ s : K, (η s : ℂ) = 0 := by
  let f : K →* ℂ := (Units.coeHom ℂ).comp η
  have hf : f ≠ 1 := by
    intro hf
    apply h
    ext x
    exact DFunLike.congr_fun hf x
  exact sum_hom_units_eq_zero f hf

/-- For $e$ nontrivial linear characters, the sum of `charSum` over $S$ is $-e|S|$. -/
private theorem sum_charSum [Fintype S] (hne : ∀ w, lam w ≠ 1) :
    ∑ s, charSum lam s = -((Fintype.card E : ℂ) * Nat.card S) := by
  simp only [charSum]
  rw [sum_comm]
  simp only [sum_sub_distrib, sum_linear _ (hne _), sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card]
  ring

/-- For $e$ distinct nontrivial linear characters, the values of `charSum` at $s$ and $s^{-1}$ have
products summing to $e(e + 1)|S|$. -/
private theorem sum_charSum_mul_inv [Fintype S] (hne : ∀ w, lam w ≠ 1)
    (hinj : Function.Injective lam) :
    ∑ s, charSum lam s * charSum lam s⁻¹ =
      (Nat.card S : ℂ) * ((Fintype.card E : ℂ) * (Fintype.card E + 1)) := by
  classical
  have h1 (s : S) : charSum lam s * charSum lam s⁻¹ = ∑ w, ∑ w', (((lam w * (lam w')⁻¹) s : ℂ) -
      (lam w s : ℂ) - ((lam w')⁻¹ s : ℂ) + 1) := by
    rw [charSum, charSum, sum_mul_sum]
    refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, map_inv, Units.val_mul]
    ring
  have h2 (w w' : E) : ∑ s : S, ((lam w * (lam w')⁻¹) s : ℂ) =
      if w = w' then (Nat.card S : ℂ) else 0 := by
    split_ifs with h
    · subst h
      simp [Nat.card_eq_fintype_card]
    · exact sum_linear _ fun h' => h (hinj (mul_inv_eq_one.mp h'))
  have h4 (w : E) : ∑ s : S, ((lam w)⁻¹ s : ℂ) = 0 :=
    sum_linear _ fun h => hne w (MonoidHom.ext fun x => by
      simpa using DFunLike.congr_fun h x)
  simp only [h1]
  rw [sum_comm]
  have h3 (w : E) : ∑ s : S, ∑ w', (((lam w * (lam w')⁻¹) s : ℂ) -
      (lam w s : ℂ) - ((lam w')⁻¹ s : ℂ) + 1) =
      (Nat.card S : ℂ) + (Fintype.card E : ℂ) * Nat.card S := by
    rw [sum_comm]
    simp only [sum_add_distrib, sum_sub_distrib, h2, sum_linear _ (hne _),
      h4, sum_ite_eq, mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul, mul_one, sub_zero, ← Nat.card_eq_fintype_card (α := S)]
  simp only [h3, sum_const, card_univ, nsmul_eq_mul]
  ring

end

variable [Fintype G]

/-- **A class function with few constituents.** Let $S$ be a subgroup of order $a$ and index $m$ in
$G$ that is a $p$-group, with $p \nmid m$, and let $E$ be a nonempty finite index type with
distinct nontrivial linear characters $\lambda_w$ ($w \in E$) of $S$ whose sum is invariant
under fusion in $S$. Suppose that whenever $\sum_w
(\lambda_w(s) - 1) \ne 0$, the elements $u$ of the centralizer of $s$ with $u^m = 1$ form a subgroup
$O$, the centralizer has order $a|O|$, and $|E| a |O|$ elements conjugate $s$ into $S$. Then there
is a class function $\alpha$ whose value at $hu$, for commuting $h$ and $u$ with $h^a = u^m = 1$, is
$\sum_w (\lambda_w(s) - 1)$ for any conjugate $s \in S$ of $h$. Its coefficients in the irreducible
characters are integers with sum of squares $|E| + 1$, and the coefficient of the trivial character
is $-1$. -/
private theorem exists_classFunction {p a m : ℕ} (hp : p.Prime) (S : Subgroup G) (hS : IsPGroup p S)
    (ha : Nat.card S = a) (ham : Nat.card G = a * m) (hpm : ¬ p ∣ m)
    {E : Type*} [Fintype E] [Nonempty E] (lam : E → (S →* ℂˣ)) (hne : ∀ w, lam w ≠ 1)
    (hinj : Function.Injective lam)
    (hstab : ∀ (x : G) (s t : S), x⁻¹ * s * x = t → charSum lam s = charSum lam t)
    (hloc : ∀ s : S, charSum lam s ≠ 0 → ∃ O : Subgroup G,
      (∀ u, u ∈ O ↔ u ^ m = 1 ∧ (s : G) * u = u * s) ∧
      Nat.card (Subgroup.centralizer {(s : G)}) = a * Nat.card O ∧
      conjCount S (s : G) = Fintype.card E * (a * Nat.card O)) :
    ∃ (α : G → ℂ) (c : Irr G → ℤ), (∀ g, α g = ∑ χ, (c χ : ℂ) * Irr.charFun G χ g) ∧
      ∑ χ, c χ ^ 2 = Fintype.card E + 1 ∧ c (Irr.triv G) = -1 ∧
      ∀ (h u x : G) (s : S), h ^ a = 1 → u ^ m = 1 → h * u = u * h → x⁻¹ * h * x = s →
        α (h * u) = charSum lam s := by
  classical
  have hpF : Fact p.Prime := ⟨hp⟩
  let _ : Fintype S := Fintype.ofFinite S
  have hGC : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ha0 : a ≠ 0 := by rw [← ha]; exact Nat.card_pos.ne'
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero p)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have heC : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨b, hb⟩ : ∃ b, a = p ^ b := by
    obtain ⟨b, hb⟩ := hS.exists_card_eq
    exact ⟨b, by rw [← ha, hb]⟩
  have hcop : a.Coprime m := by
    rw [hb]
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  have hindex : S.index = m := by
    have h1 := S.card_mul_index
    rw [ha, ham] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) h1
  obtain ⟨n, n', hn1, hn2, -, -, -⟩ := exists_exponents hcop
  have hn {h u : G} (hh : h ^ a = 1) (hu : u ^ m = 1) (hc : h * u = u * h) : (h * u) ^ n = h := by
    have hc' : Commute h u := hc
    obtain ⟨k, rfl⟩ := hn2
    rw [hc'.mul_pow, pow_mul u, hu, one_pow, mul_one]
    exact pow_eq_of_modEq hh hn1
  let φ : G → ℂ := charSumExt lam
  have hφc (h z : G) : φ (z * h * z⁻¹) = φ h := charSumExt_conj hstab h z
  -- support of `φ`
  have hφ0 {h : G} (hh : φ h ≠ 0) : ∃ (x : G) (s : S), h = x * s * x⁻¹ ∧ φ h = charSum lam s := by
    by_cases H : ∃ x : G, x⁻¹ * h * x ∈ S
    · obtain ⟨x, hx⟩ := H
      exact ⟨x, ⟨_, hx⟩, by group, charSumExt_eq hstab rfl⟩
    · exact absurd (by simp only [φ, charSumExt, dite_eq_right H]) hh
  have hSa (s : S) : (s : G) ^ a = 1 := by
    rw [← ha, ← Subgroup.coe_pow, pow_card_eq_one', Subgroup.coe_one]
  have hφa {h : G} (hh : φ h ≠ 0) : h ^ a = 1 := by
    obtain ⟨x, s, rfl, -⟩ := hφ0 hh
    rw [conj_pow, hSa]
    group
  have hloc' {h : G} (hh : φ h ≠ 0) :
      Nat.card (MulAction.stabilizer (ConjAct G) h) = a * commCount m h ∧
      conjCount S h = Fintype.card E * (a * commCount m h) ∧
      commCount m h ≠ 0 ∧
      ∀ χ : Irr G, IsIntegral ℤ ((commCount m h : ℂ)⁻¹ * commSum m χ h) := by
    have h0 : Nat.card (MulAction.stabilizer (ConjAct G) h) =
        Nat.card (Subgroup.centralizer {h}) := by
      refine Nat.card_congr (ConjAct.ofConjAct.toEquiv.subtypeEquiv fun g => ?_)
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_centralizer_singleton_iff,
        ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
      rfl
    obtain ⟨x, s, rfl, hs⟩ := hφ0 hh
    obtain ⟨O, hO, h1, h2⟩ := hloc s (hs ▸ hh)
    have h3 : commCount m (s : G) = Nat.card O := by
      rw [commCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, hO]
    have h4 : Nat.card (Subgroup.centralizer {x * (s : G) * x⁻¹}) =
        Nat.card (Subgroup.centralizer {(s : G)}) := by
      refine Nat.card_congr ((MulAut.conj x⁻¹).toEquiv.subtypeEquiv fun g => ?_)
      simp only [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, MulEquiv.toEquiv_eq_coe,
        EquivLike.coe_coe, MulAut.conj_apply, inv_inv]
      constructor
      · intro H
        have := congrArg (fun y => x⁻¹ * y * x) H
        simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one] at this ⊢
        exact this
      · intro H
        have := congrArg (fun y => x * y * x⁻¹) H
        simp only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] at this ⊢
        exact this
    rw [h0, h4, conjCount_conj, commCount_conj, h3]
    refine ⟨h1, h2, Nat.card_pos.ne', fun χ => ?_⟩
    rw [commSum_conj]
    let _ : Fintype O := Fintype.ofFinite O
    have h5 := isIntegral_average (Irr.repBundle G χ).1.ρ O.subtype 1 (s : G)⁻¹
      (fun k => (Commute.inv_right (((hO k).mp k.2).2).symm).eq)
    convert h5 using 2
    simp only [MonoidHom.one_apply, Units.val_one, one_mul, commSum]
    rw [sum_subtype (p := fun u => u ∈ O) _ (fun u => by simp [hO])]
    refine Fintype.sum_equiv (Equiv.inv O) _ _ fun k => ?_
    simp only [Equiv.inv_apply, Subgroup.coe_subtype, Subgroup.coe_inv]
    rw [Irr.charFun_eq_repBundle_char, mul_inv_rev]
  -- averages against class functions
  have hAV (ψ : G → ℂ) (hψ : ∀ g h : G, ψ (h * g * h⁻¹) = ψ g) :
      ∑ h with h ^ a = 1, φ h * ψ h * commCount m h =
        ((Fintype.card E : ℂ) * a)⁻¹ * ((Nat.card G : ℂ) * ∑ s : S, charSum lam s * ψ s) := by
    have h1 := sum_mul_conjCount S (fun h => φ h * ψ h) (fun g h => by rw [hφc, hψ])
    have h2 : ∑ s : S, φ s * ψ s = ∑ s : S, charSum lam s * ψ s :=
      sum_congr rfl fun s _ => by
        rw [show φ s = charSum lam s from charSumExt_eq hstab (x := 1) (by simp)]
    rw [h2] at h1
    rw [← h1, mul_sum, sum_filter]
    refine sum_congr rfl fun h _ => ?_
    by_cases h0 : φ h = 0
    · simp [h0]
    · rw [ite_eq_left (hφa h0), (hloc' h0).2.1]
      push_cast
      field_simp
  let α : G → ℂ := fun g => φ (g ^ n)
  have hαc : IsClassFun G α := by
    intro g h
    simp only [α, conj_pow, hφc]
  let q : Irr G → ℂ := fun χ => (Nat.card G : ℂ)⁻¹ * ∑ g : G, α g * Irr.charFun G χ g⁻¹
  have hq : ∀ g, α g = ∑ χ, q χ * Irr.charFun G χ g := by
    intro g
    have := congrFun (classfun_expand G hαc) g
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hqsum (χ : Irr G) : ∑ g : G, α g * Irr.charFun G χ g⁻¹ = ∑ h, φ h * commSum m χ h := by
    rw [sum_decomposition ham hcop]
    have h1 : ∑ h, φ h * commSum m χ h = ∑ h with h ^ a = 1, φ h * commSum m χ h := by
      rw [sum_filter]
      refine sum_congr rfl fun h _ => ?_
      split_ifs with h2
      · rfl
      · rw [show φ h = 0 from by_contra fun h3 => h2 (hφa h3), zero_mul]
    rw [h1]
    refine sum_congr rfl fun h hh => ?_
    rw [commSum, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    simp only [mem_filter, mem_univ, true_and] at hh hu
    rw [show α (h * u) = φ h by simp only [α, hn hh hu.1 hu.2]]
  -- the coefficients are integral at the primes other than `p`
  have hqa (χ : Irr G) : IsIntegral ℤ ((a : ℂ) * q χ) := by
    have h1 := isIntegral_sum_stabilizer (K := ConjAct G) (X := G)
      (fun h => (a : ℂ) * (φ h * commSum m χ h))
      (fun k h => by
        rw [ConjAct.smul_def, hφc, commSum_conj])
      (fun h => by
        by_cases h0 : φ h = 0
        · simp only [h0, zero_mul, mul_zero]
          exact isIntegral_zero
        · obtain ⟨h2, -, h3, h4⟩ := hloc' h0
          rw [h2]
          have h5 := (isIntegral_charSumExt (lam := lam) h).mul (h4 χ)
          convert h5 using 1
          have : (commCount m h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h3
          push_cast
          field_simp
          exact mul_comm _ _)
    convert h1 using 1
    simp only [q]
    rw [hqsum, ← mul_sum, show Nat.card (ConjAct G) = Nat.card G from rfl]
    ring
  -- the coefficients are integral at `p`
  have hqm (χ : Irr G) : IsIntegral ℤ ((m : ℂ) * q χ) := by
    have htot : 0 < a.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha0)
    obtain ⟨k, hk⟩ : ∃ k, a.totient = k + 1 := ⟨a.totient - 1, by omega⟩
    have ht (h : G) : ∃ t : ℕ, φ h ≠ 0 → (cosetFix S h) ^ (k + 1) = 1 + a * t := by
      by_cases h0 : φ h = 0
      · exact ⟨0, fun h1 => absurd h0 h1⟩
      · have h1 : ¬ p ∣ cosetFix S h := not_dvd_cosetFix S (hindex ▸ hpm) (by
          have h2 : h ^ p ^ b = 1 := hb ▸ hφa h0
          exact IsPGroup.of_card (G := Subgroup.zpowers h)
            (by rw [Nat.card_zpowers]; exact ((Nat.dvd_prime_pow hp).mp
              (orderOf_dvd_of_pow_eq_one h2)).choose_spec.2))
        have h3 : (cosetFix S h).Coprime a := by
          rw [hb]
          exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h1).symm
        have h4 := Nat.ModEq.pow_totient h3
        rw [hk] at h4
        have h5 : 1 ≤ (cosetFix S h) ^ (k + 1) := by
          refine Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h6 => h1 (h6 ▸ dvd_zero p))
        obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h5).mp h4.symm
        exact ⟨t, fun _ => by omega⟩
    choose t ht using ht
    have h1 := sum_mul_conjCount S (fun h => φ h * commSum m χ h * (cosetFix S h : ℂ) ^ k)
      (fun g h => by rw [hφc, commSum_conj, cosetFix_conj])
    have h2 : ∑ h, φ h * commSum m χ h * (cosetFix S h : ℂ) ^ k * conjCount S h =
        a * ∑ h, φ h * commSum m χ h + a * (a * ∑ h, φ h * commSum m χ h * t h) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      by_cases h0 : φ h = 0
      · simp [h0]
      · have h3 : (cosetFix S h : ℂ) ^ (k + 1) = 1 + a * t h := by exact_mod_cast ht h h0
        rw [conjCount_eq, ha]
        push_cast
        linear_combination (φ h * commSum m χ h * a) * h3
    have h3 : IsIntegral ℤ ((a : ℂ)⁻¹ *
        ∑ s : S, φ s * commSum m χ (s : G) * (cosetFix S (s : G) : ℂ) ^ k) := by
      have h4 (w : E) := isIntegral_sum_commSum m χ S (lam w) k
      have h5 := isIntegral_sum_commSum m χ S 1 k
      have h6 := IsIntegral.sum (R := ℤ) (s := (univ : Finset E))
        (fun w => (Nat.card S : ℂ)⁻¹ *
          ∑ s : S, (lam w s : ℂ) * commSum m χ (s : G) * (cosetFix S (s : G) : ℂ) ^ k -
          (Nat.card S : ℂ)⁻¹ * ∑ s : S, (((1 : S →* ℂˣ) s : ℂˣ) : ℂ) * commSum m χ (s : G) *
            (cosetFix S (s : G) : ℂ) ^ k) fun w _ => (h4 w).sub h5
      convert h6 using 1
      rw [ha]
      simp only [← mul_sub, ← sum_sub_distrib, ← mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [show φ s = charSum lam s from charSumExt_eq hstab (x := 1) (by simp), charSum, sum_mul,
        sum_mul]
      refine sum_congr rfl fun w _ => ?_
      simp only [MonoidHom.one_apply, Units.val_one]
      ring
    have h4 : IsIntegral ℤ (∑ h, φ h * commSum m χ h * t h) := by
      refine IsIntegral.sum _ fun h _ =>
        ((isIntegral_charSumExt h).mul ?_).mul (isIntegral_natCast _)
      exact IsIntegral.sum _ fun u _ => isIntegral_charFun χ _
    have h5 := ((isIntegral_natCast m).mul h3).sub h4
    convert h5 using 1
    rw [h2] at h1
    have h6 : ∑ h, φ h * commSum m χ h = (m : ℂ) *
        ∑ s : S, φ s * commSum m χ (s : G) * (cosetFix S (s : G) : ℂ) ^ k -
          a * ∑ h, φ h * commSum m χ h * t h := by
      apply mul_left_cancel₀ haC
      rw [ham] at h1
      push_cast at h1
      linear_combination h1
    simp only [q]
    rw [hqsum, h6, ham]
    push_cast
    field_simp
  -- the coefficients are rational
  have hqrat (χ : Irr G) : ∃ z : ℤ, (Nat.card G : ℂ) * q χ = z := by
    have hω := Complex.isPrimitiveRoot_exp (Nat.card G) Nat.card_pos.ne'
    have h1 : PolyPow (Complex.exp (2 * Real.pi * Complex.I / Nat.card G)) α := by
      have h2 (g : G) : ∃ E : Polynomial ℤ, ∀ k : ℕ, α (g ^ k) =
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / Nat.card G) ^ k) E := by
        by_cases H : ∃ x : G, x⁻¹ * g ^ n * x ∈ S
        · obtain ⟨x, hx⟩ := H
          have h3 (w : E) : ∃ j : ℕ, (lam w ⟨_, hx⟩ : ℂ) =
              Complex.exp (2 * Real.pi * Complex.I / Nat.card G) ^ j := by
            have hM : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
            have h4 : ((lam w ⟨_, hx⟩ : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
              rw [ham, pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow, ← ha, pow_card_eq_one',
                map_one, Units.val_one, one_pow]
            obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one h4
            exact ⟨j, hj.symm⟩
          choose j hj using h3
          refine ⟨∑ w, (Polynomial.X ^ j w - 1), fun k => ?_⟩
          have h5 : α (g ^ k) = charSum lam (⟨_, hx⟩ ^ k) := by
            refine charSumExt_eq hstab (x := x) ?_
            rw [Subgroup.coe_pow, ← pow_mul, mul_comm k n, pow_mul]
            have := conj_pow (i := k) (a := x⁻¹) (b := g ^ n)
            rw [inv_inv] at this
            exact this.symm
          rw [h5, charSum, map_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [map_pow, Units.val_pow_eq_pow_val, hj]
          simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
          rw [← pow_mul, ← pow_mul, mul_comm k (j w)]
        · exact absurd (by
            have h3 : g ^ n ∈ Subgroup.zpowers (g ^ n) := Subgroup.mem_zpowers _
            have h4 : (g ^ n) ^ p ^ b = 1 := by
              obtain ⟨l, rfl⟩ := hn2
              rw [← hb, ← pow_mul, show m * l * a = a * m * l by ring, pow_mul, ← ham,
                pow_card_eq_one', one_pow]
            have h5 : IsPGroup p (Subgroup.zpowers (g ^ n)) :=
              IsPGroup.of_card (by rw [Nat.card_zpowers]; exact ((Nat.dvd_prime_pow hp).mp
                (orderOf_dvd_of_pow_eq_one h4)).choose_spec.2)
            obtain ⟨Q, hQ⟩ := h5.exists_le_sylow
            obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G (hS.toSylow (hindex ▸ hpm)) Q
            refine ⟨x, ?_⟩
            have h6 : g ^ n ∈ (x • hS.toSylow (hindex ▸ hpm) : Sylow p G) := hx ▸ hQ h3
            have h7 : g ^ n ∈ MulAut.conj x • S := h6
            rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h7
            rw [MulAut.smul_def, ← map_inv, MulAut.conj_apply, inv_inv] at h7
            exact h7) H
      choose E' hE' using h2
      exact ⟨E', hE'⟩
    obtain ⟨z, hz⟩ := exists_int_sum_of_polyPow hω (h1.mul (polyPow_charFun_inv hω χ))
    refine ⟨z, ?_⟩
    rw [← hz]
    simp only [q]
    rw [mul_inv_cancel_left₀ hGC]
  have hqint (χ : Irr G) : ∃ z : ℤ, q χ = z := by
    have h1 : IsIntegral ℤ (q χ) := by
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      have h2 := ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := u)).mul (hqa χ)).add
        ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := v)).mul (hqm χ))
      convert h2 using 1
      have h3 : (u : ℂ) * a + v * m = 1 := by exact_mod_cast huv
      simp only [algebraMap_int_eq, eq_intCast]
      linear_combination (-q χ) * h3
    obtain ⟨z, hz⟩ := hqrat χ
    have h2 : q χ = algebraMap ℚ ℂ ((z : ℚ) / Nat.card G) := by
      rw [map_div₀, map_intCast, map_natCast, eq_div_iff hGC, mul_comm]
      exact hz
    rw [h2, isIntegral_algebraMap_iff] at h1
    obtain ⟨z', hz'⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
    refine ⟨z', ?_⟩
    rw [h2, ← hz']
    simp
  choose c hc using hqint
  refine ⟨α, c, fun g => by simpa only [hc] using hq g, ?_, ?_, ?_⟩
  · -- the norm
    have h1 : (Nat.card G : ℂ)⁻¹ * ∑ g, α g * α g⁻¹ = ∑ χ, (c χ : ℂ) ^ 2 := by
      have h2 : ∑ g, α g * α g⁻¹ = ∑ g, ∑ χ, (α g * Irr.charFun G χ g⁻¹) * q χ := by
        refine sum_congr rfl fun g _ => ?_
        rw [hq g⁻¹, mul_sum]
        exact sum_congr rfl fun χ _ => by ring
      rw [h2, sum_comm, mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [← sum_mul, ← mul_assoc, ← hc, sq]
    have h3 : ∑ g, α g * α g⁻¹ = ∑ h with h ^ a = 1, φ h * φ h⁻¹ * commCount m h := by
      rw [sum_decomposition ham hcop]
      refine sum_congr rfl fun h hh => ?_
      rw [commCount, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u hu => ?_
      simp only [mem_filter, mem_univ, true_and] at hh hu
      simp only [α, inv_pow, hn hh hu.1 hu.2]
    have hinv (g h : G) : φ (h * g * h⁻¹)⁻¹ = φ g⁻¹ := by
      rw [← hφc g⁻¹ h]
      congr 1
      group
    have h4 : ∑ s : S, charSum lam s * φ (s : G)⁻¹ = ∑ s : S, charSum lam s * charSum lam s⁻¹ :=
      sum_congr rfl fun s _ => by
        rw [show φ (s : G)⁻¹ = charSum lam s⁻¹ from charSumExt_eq hstab (x := 1) (by simp)]
    rw [h3, hAV (fun h => φ h⁻¹) hinv, h4, sum_charSum_mul_inv hne hinj, ha] at h1
    have h5 : ∑ χ, (c χ : ℂ) ^ 2 = (Fintype.card E : ℂ) + 1 := by
      rw [← h1]
      field_simp
    exact_mod_cast h5
  · -- the trivial character
    have h1 : ∑ g, α g * Irr.charFun G (Irr.triv G) g⁻¹ =
        ∑ h with h ^ a = 1, φ h * 1 * commCount m h := by
      rw [sum_decomposition ham hcop]
      refine sum_congr rfl fun h hh => ?_
      rw [commCount, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun u hu => ?_
      simp only [mem_filter, mem_univ, true_and] at hh hu
      simp only [α, hn hh hu.1 hu.2, Irr.charFun_triv]
    have h2 : q (Irr.triv G) = -1 := by
      simp only [q]
      rw [h1, hAV (fun _ => 1) (fun _ _ => rfl)]
      simp only [mul_one]
      rw [sum_charSum hne, ha]
      field_simp
    rw [hc] at h2
    exact_mod_cast h2
  · intro h u x s hh hu hc hx
    change φ ((h * u) ^ n) = _
    rw [hn hh hu hc]
    exact charSumExt_eq hstab hx

end Alpha

end

/-! ### Relative Sylow subgroups and cyclic `p`-groups -/

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The conjugate $gXg^{-1}$ of a subgroup $X$, that is, `MulAut.conj g • X`. -/
private def conjBy (g : G) (X : Subgroup G) : Subgroup G := MulAut.conj g • X

/-- Membership in $gXg^{-1}$. -/
private theorem mem_conjBy {g x : G} {X : Subgroup G} : x ∈ conjBy g X ↔ g⁻¹ * x * g ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- Conjugates of elements of $X$ lie in $gXg^{-1}$. -/
private theorem conj_mem_conjBy {g x : G} {X : Subgroup G} (hx : x ∈ X) :
    g * x * g⁻¹ ∈ conjBy g X :=
  ⟨x, hx, rfl⟩

/-- $gXg^{-1} \le Y$ if and only if $gxg^{-1} \in Y$ for every $x \in X$. -/
private theorem conjBy_le_iff {g : G} {X Y : Subgroup G} :
    conjBy g X ≤ Y ↔ ∀ x ∈ X, g * x * g⁻¹ ∈ Y := by
  constructor
  · intro h x hx
    exact h (conj_mem_conjBy hx)
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Conjugation of subgroups is monotone. -/
private theorem conjBy_mono (g : G) {X Y : Subgroup G} (h : X ≤ Y) : conjBy g X ≤ conjBy g Y :=
    Subgroup.map_mono h

/-- Conjugation by a product. -/
private theorem conjBy_mul (g h : G) (X : Subgroup G) : conjBy (g * h) X = conjBy g (conjBy h X) :=
    by
  ext x
  simp only [mem_conjBy, mul_inv_rev, mul_assoc]

/-- Conjugation by $1$. -/
private theorem conjBy_one (X : Subgroup G) : conjBy 1 X = X := by
  ext x
  simp [mem_conjBy]

/-- Conjugate subgroups have the same order. -/
private theorem card_conjBy (g : G) (X : Subgroup G) : Nat.card (conjBy g X) = Nat.card X :=
  Nat.card_congr (X.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv.symm

/-- If $gXg^{-1} \le Y$ and $|Y| \le |X|$, then $gXg^{-1} = Y$. -/
private theorem conjBy_eq_of_le [Finite G] {g : G} {X Y : Subgroup G} (h : conjBy g X ≤ Y)
    (hc : Nat.card Y ≤ Nat.card X) : conjBy g X = Y :=
  Subgroup.eq_of_le_of_card_ge h (by rwa [card_conjBy])

/-- In a finite group, $g$ normalizes $X$ if and only if $gxg^{-1} \in X$ for every $x \in X$. -/
private theorem mem_normalizer_iff_forall [Finite G] {g : G} {X : Subgroup G} :
    g ∈ normalizer (X : Set G) ↔ ∀ x ∈ X, g * x * g⁻¹ ∈ X := by
  constructor
  · intro h x hx
    exact (mem_normalizer_iff.mp h x).mp hx
  · intro h
    have h1 := conjBy_eq_of_le (conjBy_le_iff.mpr h) le_rfl
    rw [mem_normalizer_iff]
    intro x
    refine ⟨h x, fun hx => ?_⟩
    rw [← h1, mem_conjBy] at hx
    simpa [mul_assoc] using hx

/-- A conjugate of a $p$-subgroup is a $p$-subgroup. -/
private theorem isPGroup_conjBy {p : ℕ} (g : G) {X : Subgroup G} (h : IsPGroup p X) : IsPGroup p
    (conjBy g X) :=
  h.map _

/-- An element of a $p$-subgroup generates a $p$-subgroup. -/
private theorem isPGroup_zpowers_of_mem {p : ℕ} {X : Subgroup G} (h : IsPGroup p X) {x : G}
    (hx : x ∈ X) : IsPGroup p (zpowers x) :=
  h.to_le (zpowers_le.mpr hx)

/-- An element generates a `p`-subgroup if and only if `x ^ p ^ k = 1` for some `k` (i.e., its
order divides a power of `p`). -/
private theorem isPGroup_zpowers_iff {p : ℕ} {x : G} :
    IsPGroup p (zpowers x) ↔ ∃ k, x ^ p ^ k = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h ⟨x, mem_zpowers x⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k, hk⟩ ⟨_, j, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (x ^ j) ^ p ^ k = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]

/-- `Q ≤ H` is a `p`-subgroup whose relative index in `H` is not divisible by `p` (a Sylow
`p`-subgroup of `H` when `p` is prime). -/
private structure IsSyl (p : ℕ) (Q H : Subgroup G) : Prop where
  le : Q ≤ H
  isPGroup : IsPGroup p Q
  not_dvd : ¬ p ∣ Q.relIndex H

/-- A Sylow $p$-subgroup of $H$ is a Sylow $p$-subgroup of every intermediate subgroup. -/
private theorem IsSyl.mono {p : ℕ} {Q K H : Subgroup G} (h : IsSyl p Q H) (hQK : Q ≤ K)
    (hKH : K ≤ H) :
    IsSyl p Q K :=
  ⟨hQK, h.isPGroup, fun hd => h.not_dvd (hd.trans
    (Dvd.intro _ (relIndex_mul_relIndex Q K H hQK hKH)))⟩

/-- Every $p$-subgroup of $H$ is conjugate in $H$ to a subgroup of a given Sylow $p$-subgroup. -/
private theorem IsSyl.exists_conj_le [Finite G] {p : ℕ} (hp : p.Prime) {Q H X : Subgroup G}
    (h : IsSyl p Q H) (hXH : X ≤ H) (hX : IsPGroup p X) : ∃ g ∈ H, conjBy g X ≤ Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hQ' : IsPGroup p (Q.subgroupOf H) :=
    h.isPGroup.comap_of_injective H.subtype H.subtype_injective
  have hX' : IsPGroup p (X.subgroupOf H) := hX.comap_of_injective H.subtype H.subtype_injective
  obtain ⟨T, hT⟩ := hX'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H T (hQ'.toSylow h.not_dvd)
  refine ⟨g, g.2, conjBy_le_iff.mpr fun x hx => ?_⟩
  have h1 : (⟨x, hXH hx⟩ : H) ∈ (T : Subgroup H) := hT hx
  have h2 : g * ⟨x, hXH hx⟩ * g⁻¹ ∈ ((g • T : Sylow p H) : Subgroup H) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ h1
  rw [hg] at h2
  exact h2

/-- Every subgroup has a Sylow $p$-subgroup. -/
private theorem exists_isSyl [Finite G] {p : ℕ} (hp : p.Prime) (H : Subgroup G) :
    ∃ Q, IsSyl p Q H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T⟩ : Nonempty (Sylow p H) := inferInstance
  refine ⟨(T : Subgroup H).map H.subtype, map_subtype_le _, T.isPGroup.map _, ?_⟩
  rw [relIndex, subgroupOf, comap_map_eq_self_of_injective H.subtype_injective]
  exact T.not_dvd_index

/-- Every $p$-subgroup of $H$ lies in a Sylow $p$-subgroup of $H$. -/
private theorem IsSyl.exists_ge [Finite G] {p : ℕ} (hp : p.Prime) {H X : Subgroup G}
    (hXH : X ≤ H) (hX : IsPGroup p X) : ∃ Q, IsSyl p Q H ∧ X ≤ Q := by
  obtain ⟨Q, hQ⟩ := exists_isSyl hp H
  obtain ⟨g, hg, hle⟩ := hQ.exists_conj_le hp hXH hX
  have h1 : conjBy g⁻¹ Q ≤ H := conjBy_le_iff.mpr fun x hx =>
    H.mul_mem (H.mul_mem (H.inv_mem hg) (hQ.le hx)) (H.inv_mem (H.inv_mem hg))
  refine ⟨conjBy g⁻¹ Q, ⟨h1, isPGroup_conjBy _ hQ.isPGroup, ?_⟩, fun x hx => ?_⟩
  · have e1 := relIndex_mul_card Q H
    have e2 := relIndex_mul_card (conjBy g⁻¹ Q) H
    rw [inf_eq_left.mpr hQ.le] at e1
    rw [inf_eq_left.mpr h1, card_conjBy, ← e1] at e2
    rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos e2]
    exact hQ.not_dvd
  · rw [mem_conjBy, inv_inv]
    exact conjBy_le_iff.mp hle x hx

/-- The order of a $p$-subgroup of $H$ divides the order of a Sylow $p$-subgroup of $H$. -/
private theorem IsSyl.card_dvd [Finite G] {p : ℕ} (hp : p.Prime) {H Q X : Subgroup G}
    (hQ : IsSyl p Q H) (hXH : X ≤ H) (hX : IsPGroup p X) : Nat.card X ∣ Nat.card Q := by
  obtain ⟨g, -, hle⟩ := hQ.exists_conj_le hp hXH hX
  rw [← card_conjBy g X]
  exact card_dvd_of_le hle

/-- A $p$-element normalizing a Sylow $p$-subgroup lies in it. -/
private theorem mem_of_mem_normalizer [Finite G] {p : ℕ} (hp : p.Prime) {S : Subgroup G}
    (hS : IsPGroup p S) (hSi : ¬ p ∣ S.index) {x : G} (hx : x ∈ normalizer (S : Set G))
    (hxp : IsPGroup p (zpowers x)) : x ∈ S := by
  have : Fact p.Prime := ⟨hp⟩
  have h := hxp.inf_normalizer_sylow (hS.toSylow hSi)
  have h1 : x ∈ zpowers x ⊓ normalizer ((hS.toSylow hSi : Sylow p G) : Set G) :=
    ⟨mem_zpowers x, hx⟩
  rw [h] at h1
  exact h1.2

/-- For subgroups $A$ and $B$ of a finite cyclic group, $|A| \mid |B|$ implies $A \le B$. -/
private theorem le_of_card_dvd [Finite G] {C A B : Subgroup G} (hC : IsCyclic C) (hA : A ≤ C)
    (hB : B ≤ C) (h : Nat.card A ∣ Nat.card B) : A ≤ B := by
  have h1 := IsCyclic.subgroup_le_iff_card_dvd (G := C) (H := A.subgroupOf C)
    (K := B.subgroupOf C)
  have h2 : Nat.card (A.subgroupOf C) ∣ Nat.card (B.subgroupOf C) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hA).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hB).toEquiv]
    exact h
  have h3 := h1.mpr h2
  intro x hx
  exact h3 (show (⟨x, hA hx⟩ : C) ∈ A.subgroupOf C from hx)

/-- An element normalizing a finite cyclic subgroup normalizes each of its subgroups. -/
private theorem conj_mem_of_le_cyclic [Finite G] {C A : Subgroup G} (hC : IsCyclic C) (hA : A ≤ C)
    {g : G}
    (hg : ∀ x ∈ C, g * x * g⁻¹ ∈ C) : ∀ x ∈ A, g * x * g⁻¹ ∈ A := by
  have h1 : conjBy g A ≤ C := conjBy_le_iff.mpr fun x hx => hg x (hA hx)
  have h2 := le_of_card_dvd hC h1 hA (by rw [card_conjBy])
  exact conjBy_le_iff.mp h2

/-- Let $x$ normalize the cyclic $p$-subgroup $C$ and commute with a nontrivial element of $C$, and
let $x^m$ centralize $C$ with $p \nmid m$. Then $x$ centralizes $C$. -/
private theorem commute_of_fixed [Finite G] {p : ℕ} (hp : p.Prime) {C : Subgroup G}
    (hC : IsCyclic C)
    (hCp : IsPGroup p C) {x z : G} (hx : ∀ c ∈ C, x * c * x⁻¹ ∈ C) (hz : z ∈ C) (hz1 : z ≠ 1)
    (hxz : x * z = z * x) {m : ℕ} (hm : ¬ p ∣ m) (hxm : ∀ c ∈ C, x ^ m * c = c * x ^ m) :
    ∀ c ∈ C, x * c = c * x := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := hC.exists_generator
  have hgen' (c : G) (hc : c ∈ C) : ∃ k : ℤ, g ^ k = c := by
    obtain ⟨k, hk⟩ := hgen ⟨c, hc⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  obtain ⟨k, hk⟩ := hgen' _ (hx g hg)
  -- conjugation by `x` is the `k`-th power map
  have hpow (c : G) (hc : c ∈ C) : x * c * x⁻¹ = c ^ k := by
    obtain ⟨j, rfl⟩ := hgen' c hc
    rw [← conj_zpow, ← hk, ← zpow_mul, ← zpow_mul, mul_comm]
  have hiter (n : ℕ) (c : G) (hc : c ∈ C) : x ^ n * c * (x ^ n)⁻¹ = c ^ (k ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_inv_rev, show x * x ^ n * c * ((x ^ n)⁻¹ * x⁻¹) =
        x * (x ^ n * c * (x ^ n)⁻¹) * x⁻¹ by group, ih, hpow _ (C.zpow_mem hc _), ← zpow_mul,
        pow_succ]
  -- `p ∣ k - 1`
  have hpk : (p : ℤ) ∣ k - 1 := by
    have h1 : z ^ (k - 1) = 1 := by
      rw [zpow_sub_one, ← hpow z hz, hxz]
      group
    have h2 : (orderOf z : ℤ) ∣ k - 1 := orderOf_dvd_iff_zpow_eq_one.mpr h1
    obtain ⟨j, hj⟩ := hCp ⟨z, hz⟩
    have h3 : orderOf z ∣ p ^ j := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hj)
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp h3
    have h4 : i ≠ 0 := by
      rintro rfl
      exact hz1 (orderOf_eq_one_iff.mp (by simpa using hi))
    refine dvd_trans ?_ h2
    rw [hi]
    exact_mod_cast dvd_pow_self p h4
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := hCp.exists_card_eq
  have hcard (c : G) (hc : c ∈ C) {l : ℤ} (hl : ((p ^ b : ℕ) : ℤ) ∣ l) : c ^ l = 1 := by
    obtain ⟨j, rfl⟩ := hl
    have h1 : c ^ (p ^ b) = 1 := by
      rw [← hb]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨c, hc⟩ : C)))
    rw [zpow_mul, zpow_natCast, h1, one_zpow]
  -- `x ^ (p ^ b)` centralises `C`
  have hpb (c : G) (hc : c ∈ C) : x ^ (p ^ b) * c = c * x ^ (p ^ b) := by
    have h1 : ((p : ℤ) ^ (b + 1)) ∣ k ^ p ^ b - 1 ^ p ^ b :=
      dvd_sub_pow_of_dvd_sub (by exact_mod_cast hpk) b
    have h2 : c ^ (k ^ p ^ b - 1) = 1 := by
      apply hcard c hc
      rw [one_pow] at h1
      exact dvd_trans (by push_cast; exact pow_dvd_pow _ (Nat.le_succ b)) h1
    rw [← mul_inv_eq_iff_eq_mul, hiter _ c hc]
    rw [zpow_sub_one, mul_inv_eq_one] at h2
    exact h2
  intro c hc
  have hcop : (m).Coprime (p ^ b) :=
    (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).symm
  have h1 : x ∈ Subgroup.centralizer {c} := by
    have h2 : x ^ m ∈ Subgroup.centralizer {c} :=
      mem_centralizer_singleton_iff.mpr (hxm c hc)
    have h3 : x ^ (p ^ b) ∈ Subgroup.centralizer {c} :=
      mem_centralizer_singleton_iff.mpr (hpb c hc)
    have h4 : x = (x ^ m) ^ (Nat.gcdA m (p ^ b)) * (x ^ (p ^ b)) ^ (Nat.gcdB m (p ^ b)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
        ← Nat.gcd_eq_gcd_ab, hcop, Nat.cast_one, zpow_one]
    rw [h4]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h2 _) (Subgroup.zpow_mem _ h3 _)
  exact mem_centralizer_singleton_iff.mp h1

/-- If a $q$-element normalizes but does not centralize a cyclic $p$-subgroup, with $q \ne p$, then
$q \mid p - 1$. -/
private theorem dvd_sub_one_of_not_commute [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≠ p) {C : Subgroup G} (hC : IsCyclic C) (hCp : IsPGroup p C) {x : G}
    (hx : ∀ c ∈ C, x * c * x⁻¹ ∈ C) (hxq : IsPGroup q (zpowers x))
    (hne : ∃ c ∈ C, x * c ≠ c * x) : q ∣ p - 1 := by
  have hxn : x ∈ normalizer (C : Set G) := mem_normalizer_iff_forall.mpr hx
  let f := C.normalizerMonoidHom ⟨x, hxn⟩
  have hf : f ≠ 1 := by
    intro h
    obtain ⟨c, hc, hcx⟩ := hne
    apply hcx
    have h1 := congrArg Subtype.val (DFunLike.congr_fun h ⟨c, hc⟩)
    exact mul_inv_eq_iff_eq_mul.mp h1
  obtain ⟨k, hk⟩ := isPGroup_zpowers_iff.mp hxq
  have h1 : f ^ q ^ k = 1 := by
    rw [← map_pow]
    have : (⟨x, hxn⟩ : normalizer (C : Set G)) ^ q ^ k = 1 := Subtype.ext hk
    rw [this, map_one]
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).mp (orderOf_dvd_of_pow_eq_one h1)
  have h4 : i ≠ 0 := by
    rintro rfl
    exact hf (orderOf_eq_one_iff.mp (by simpa using hi))
  have h2 : q ∣ Nat.card (MulAut C) :=
    (hi ▸ dvd_pow_self q h4).trans (orderOf_dvd_natCard f)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := hCp.exists_card_eq
  rw [IsCyclic.card_mulAut, hb] at h2
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [pow_zero, Nat.totient_one] at h2
    exact absurd (Nat.dvd_one.mp h2) hq.one_lt.ne'
  · rw [Nat.totient_prime_pow hp hb0] at h2
    rcases (Nat.Prime.dvd_mul hq).mp h2 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
    · exact h

/-- **Burnside's normal complement theorem in a subgroup.** Let $S$ be a Sylow $p$-subgroup of $G$
contained in $C$, such that the elements of $C$ normalizing $S$ centralize it. Then the elements $u
\in C$ with $u^{|G : S|} = 1$ form a subgroup $O$, and $|C| = |S| |O|$. -/
private theorem exists_complement [Finite G] {p : ℕ} (hp : p.Prime) {S C : Subgroup G}
    (hS : IsPGroup p S) (hSi : ¬ p ∣ S.index) (hSC : S ≤ C)
    (hN : ∀ n ∈ C, n ∈ normalizer (S : Set G) → ∀ s ∈ S, n * s = s * n) :
    ∃ O : Subgroup G, (∀ u, u ∈ O ↔ u ∈ C ∧ u ^ S.index = 1) ∧
      Nat.card C = Nat.card S * Nat.card O := by
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p C := (hS.toSylow hSi).subtype hSC
  have hPmem (x : C) : x ∈ (P : Subgroup C) ↔ (x : G) ∈ S := Iff.rfl
  have hP : normalizer ((P : Subgroup C) : Set C) ≤ centralizer ((P : Subgroup C) : Set C) := by
    intro n hn
    rw [mem_centralizer_iff]
    intro s hs
    refine Subtype.ext (hN n n.2 ?_ s hs).symm
    rw [mem_normalizer_iff_forall]
    intro x hx
    exact (mem_normalizer_iff.mp hn ⟨x, hSC hx⟩).mp hx
  let f := MonoidHom.transferSylow P hP
  have hc : f.ker.IsComplement' (P : Subgroup C) := MonoidHom.ker_transferSylow_isComplement' P hP
  have hcard : Nat.card f.ker * Nat.card (P : Subgroup C) = Nat.card C := hc.card_mul_card
  have hPcard : Nat.card (P : Subgroup C) = Nat.card S :=
    Nat.card_congr (subgroupOfEquivOfLe hSC).toEquiv
  have hOcard : Nat.card (f.ker.map C.subtype) = Nat.card f.ker :=
    Nat.card_congr (f.ker.equivMapOfInjective _ C.subtype_injective).toEquiv.symm
  have hdvd : Nat.card f.ker ∣ S.index := by
    have h1 : Nat.card C ∣ Nat.card G := card_subgroup_dvd_card C
    rw [← S.card_mul_index, ← hcard, hPcard, mul_comm] at h1
    exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h1
  refine ⟨f.ker.map C.subtype, fun u => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.2, ?_⟩
    obtain ⟨j, hj⟩ := hdvd
    have h1 : u ^ Nat.card f.ker = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨u, hu⟩ : f.ker)))
    have h2 : u ^ S.index = 1 := by rw [hj, pow_mul, h1, one_pow]
    exact congrArg Subtype.val h2
  · rintro ⟨huC, hu⟩
    refine ⟨⟨u, huC⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have h1 : (f ⟨u, huC⟩) ^ S.index = 1 := by
      rw [← map_pow, show (⟨u, huC⟩ : C) ^ S.index = 1 from Subtype.ext hu, map_one]
    obtain ⟨b, hb⟩ := P.isPGroup.exists_card_eq
    have h2 : (f ⟨u, huC⟩) ^ (p ^ b) = 1 := by rw [← hb, pow_card_eq_one']
    have hcop : (S.index).Coprime (p ^ b) :=
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hSi)).symm
    have h3 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
    rwa [hcop, pow_one] at h3
  · rw [hOcard, ← hcard, hPcard, mul_comm]

end

/-! ### A normal subgroup of prime index -/

section

open Subgroup

section PrimeIndex

variable {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {N : Subgroup G} [N.Normal]
  (hN : N.index = p)

include hp hN in
/-- A normal subgroup of prime index contains all commutators. -/
private theorem comm_mem_of_index (a b : G) : a⁻¹ * (b * a * b⁻¹) ∈ N := by
  have hpF : Fact p.Prime := ⟨hp⟩
  have hQcyc : IsCyclic (G ⧸ N) := isCyclic_of_prime_card (show Nat.card (G ⧸ N) = p from hN)
  rw [← QuotientGroup.eq]
  let _ : CommGroup (G ⧸ N) := IsCyclic.commGroup
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    mul_comm (b : G ⧸ N) a, mul_inv_cancel_right]

include hN in
/-- A normal subgroup of index $p$ contains all $p$-th powers. -/
private theorem pow_mem_of_index (a : G) : a ^ p ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hN]
  exact pow_card_eq_one'

include hp hN in
/-- If $N$ is normal of prime index and $s \notin N$, every coset of $N$ contains a power of $s$. -/
private theorem exists_zpow_mem {s : G} (hs : s ∉ N) (x : G) : ∃ i : ℤ, x * (s ^ i)⁻¹ ∈ N := by
  have hpF : Fact p.Prime := ⟨hp⟩
  have h1 : (s : G ⧸ N) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
  obtain ⟨i, hi⟩ := mem_zpowers_of_prime_card (show Nat.card (G ⧸ N) = p from hN)
    (g := (s : G ⧸ N)) (g' := (x : G ⧸ N)) h1
  have hi' : (s : G ⧸ N) ^ i = x := hi
  refine ⟨i, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_zpow, hi', mul_inv_cancel]

end PrimeIndex

/-- Let $S$ be an abelian Sylow $p$-subgroup and $N$ a normal subgroup of index $p$. An element
normalizing $S$ and centralizing $S \cap N$ centralizes $S$. -/
private theorem commute_of_normalizer {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {N : Subgroup G} [N.Normal] (hN : N.index = p) {S : Subgroup G} (hS : IsPGroup p S)
    (hSi : ¬ p ∣ S.index) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) {n : G}
    (hn : n ∈ normalizer (S : Set G)) (h1 : ∀ c ∈ S ⊓ N, n * c = c * n) :
    ∀ x ∈ S, n * x = x * n := by
  have hpF : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ : ∃ b, Nat.card S = p ^ b := hS.exists_card_eq
  have hnm : n ^ S.index ∈ S := by
    refine mem_of_mem_normalizer hp hS hSi (Subgroup.pow_mem _ hn _) ?_
    rw [isPGroup_zpowers_iff]
    exact ⟨b, by rw [← hb, ← pow_mul, mul_comm, S.card_mul_index, pow_card_eq_one']⟩
  intro x hx
  obtain ⟨z, hz⟩ : ∃ z, z = x⁻¹ * (n * x * n⁻¹) := ⟨_, rfl⟩
  have hzP : z ∈ S ⊓ N := by
    rw [hz]
    exact ⟨S.mul_mem (S.inv_mem hx) ((mem_normalizer_iff.mp hn x).mp hx),
      comm_mem_of_index hp hN _ _⟩
  have hsz : n * x * n⁻¹ = x * z := by rw [hz, mul_inv_cancel_left]
  have hiter (j : ℕ) : n ^ j * x * (n ^ j)⁻¹ = x * z ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_inv_rev, show n * n ^ j * x * ((n ^ j)⁻¹ * n⁻¹) =
        n * (n ^ j * x * (n ^ j)⁻¹) * n⁻¹ by group, ih,
        show n * (x * z ^ j) * n⁻¹ = (n * x * n⁻¹) * (n * z ^ j * n⁻¹) by group, hsz,
        h1 _ (Subgroup.pow_mem _ hzP j), mul_inv_cancel_right, pow_succ', mul_assoc]
  have hzm : z ^ S.index = 1 := by
    have h2 := hiter S.index
    rw [hSc _ hnm _ hx, mul_inv_cancel_right] at h2
    exact mul_eq_left.mp h2.symm
  have hz1 : z = 1 := by
    have h2 : z ^ (p ^ b) = 1 := by
      rw [← hb]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨z, hzP.1⟩ : S)))
    have hcop : (S.index).Coprime (p ^ b) :=
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hSi)).symm
    have h3 := pow_gcd_eq_one.mpr ⟨hzm, h2⟩
    rwa [hcop, pow_one] at h3
  rw [hz1, mul_one] at hsz
  exact mul_inv_eq_iff_eq_mul.mp hsz

end

/-! ### The normaliser of an abelian Sylow subgroup fixes a centralising element -/

section

open Subgroup BurnsidePaqb

/-- The automorphisms of $S$ induced by conjugation with elements of its normalizer. -/
private abbrev IndAut {G : Type} [Group G] (S : Subgroup G) : Subgroup (MulAut S) :=
  S.normalizerMonoidHom.range

/-- **The normalizer of $S$ centralizes $s_1$.** Let $N$ be a normal subgroup of prime index $p$ in
$G$ and $S$ an abelian Sylow $p$-subgroup such that $S \cap N$ is cyclic and nontrivial. Let $r \ne
p$ be a prime and $R \le N$ a cyclic Sylow $r$-subgroup normalized by $S$. If $s_1 \in S \setminus
N$ centralizes some $y \in R$ with $y \ne 1$ that no nontrivial element of $S \cap N$ centralizes,
then every element normalizing $S$ commutes with $s_1$. -/
private theorem normalizer_fixes {G : Type} [Group G] [Finite G] {p r : ℕ} (hp : p.Prime)
    (hr : r.Prime)
    (hpr : p ≠ r) (N : Subgroup G) [N.Normal] (hN : N.index = p) (S R : Subgroup G)
    (hS : IsPGroup p S) (hSi : ¬ p ∣ S.index) (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hPc : IsCyclic (S ⊓ N : Subgroup G)) (hPne : ∃ z ∈ S ⊓ N, z ≠ 1)
    (hR : IsPGroup r R) (hRc : IsCyclic R) (hRi : ¬ r ∣ R.index) (hRN : R ≤ N)
    (hSR : ∀ x ∈ S, ∀ t ∈ R, x * t * x⁻¹ ∈ R) {y : G} (hy : y ∈ R) (hy1 : y ≠ 1) {s₁ : G}
    (hs₁ : s₁ ∈ S) (hs₁N : s₁ ∉ N) (hs₁y : s₁ * y = y * s₁)
    (hPy : ∀ z ∈ S ⊓ N, z * y = y * z → z = 1) :
    ∀ n ∈ normalizer (S : Set G), n * s₁ * n⁻¹ = s₁ := by
  classical
  have hpF : Fact p.Prime := ⟨hp⟩
  have hrF : Fact r.Prime := ⟨hr⟩
  let _ : Fintype G := Fintype.ofFinite G
  have hPp : IsPGroup p (S ⊓ N : Subgroup G) := hS.to_le inf_le_left
  -- the quotient by `N` is abelian of order `p`
  have hQcard : Nat.card (G ⧸ N) = p := hN
  have hQcyc : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hQcard
  have hs₁p : s₁ ^ p = 1 :=
    hPy _ ⟨S.pow_mem hs₁ _, pow_mem_of_index hN s₁⟩ (Commute.pow_left hs₁y p).eq
  set a := Nat.card S with hadef
  set m := S.index with hmdef
  have ham : Nat.card G = a * m := (S.card_mul_index).symm
  obtain ⟨b, hb⟩ : ∃ b, a = p ^ b := hS.exists_card_eq
  have hSa {x : G} (hx : x ∈ S) : x ^ a = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : S)))
  -- elements of `E`
  have hE (w : IndAut S) : ∃ n ∈ normalizer (S : Set G),
      ∀ x : S, ((w.1 x : S) : G) = n * x * n⁻¹ := by
    obtain ⟨n, hn⟩ := w.2
    exact ⟨n, n.2, fun x => by rw [← hn]; rfl⟩
  have hofN {n : G} (hn : n ∈ normalizer (S : Set G)) :
      ∃ w : IndAut S, ∀ x : S, ((w.1 x : S) : G) = n * x * n⁻¹ :=
    ⟨⟨_, ⟨⟨n, hn⟩, rfl⟩⟩, fun x => rfl⟩
  have hext {w w' : IndAut S} (h : ∀ x : S, w.1 x = w'.1 x) : w = w' :=
    Subtype.ext (MulEquiv.ext h)
  have hwN (w : IndAut S) (x : S) : (x : G)⁻¹ * (w.1 x : S) ∈ N := by
    obtain ⟨n, -, hn⟩ := hE w
    rw [hn]
    exact comm_mem_of_index hp hN _ _
  have hwP (w : IndAut S) {x : S} (hx : (x : G) ∈ N) : ((w.1 x : S) : G) ∈ N := by
    have := N.mul_mem hx (hwN w x)
    rwa [mul_inv_cancel_left] at this
  have hSnorm {n : G} (hn : n ∈ normalizer (S : Set G)) {x : G} (hx : x ∈ S) :
      n * x * n⁻¹ ∈ S := (mem_normalizer_iff.mp hn x).mp hx
  have hnm {n : G} (hn : n ∈ normalizer (S : Set G)) : n ^ m ∈ S := by
    refine mem_of_mem_normalizer hp hS hSi (Subgroup.pow_mem _ hn m) ?_
    rw [isPGroup_zpowers_iff]
    refine ⟨b, ?_⟩
    rw [← hb, ← pow_mul, mul_comm m a, ← ham, pow_card_eq_one']
  -- a nontrivial induced automorphism has no fixed points on `P`
  have hfree (w : IndAut S) {x : S} (hxN : (x : G) ∈ N) (hx1 : x ≠ 1) (hwx : w.1 x = x) :
      w = 1 := by
    obtain ⟨n, hn, hnw⟩ := hE w
    have h1 : ∀ c ∈ S ⊓ N, n * c = c * n := by
      refine commute_of_fixed hp hPc hPp (z := (x : G)) (m := m) (fun c hc => ?_) ⟨x.2, hxN⟩
        (fun h => hx1 (Subtype.ext h)) ?_ hSi (fun c hc => hSc _ (hnm hn) _ hc.1)
      · exact ⟨hSnorm hn hc.1, by
          have := hwP w (x := ⟨c, hc.1⟩) hc.2
          rwa [hnw] at this⟩
      · have := hnw x
        rw [hwx] at this
        exact (mul_inv_eq_iff_eq_mul.mp this.symm)
    refine hext fun s => Subtype.ext ?_
    rw [hnw, commute_of_normalizer hp hN hS hSi hSc hn h1 s s.2, mul_inv_cancel_right]
    rfl
  -- suppose the claim fails
  by_contra hcon
  push Not at hcon
  obtain ⟨n₀, hn₀, hn₀s⟩ := hcon
  obtain ⟨w₀, hw₀⟩ := hofN hn₀
  have hw₀1 : w₀ ≠ 1 := by
    rintro rfl
    exact hn₀s (hw₀ ⟨s₁, hs₁⟩).symm
  let _ : CommGroup S :=
    { (inferInstance : Group S) with mul_comm := fun a b => Subtype.ext (hSc _ a.2 _ b.2) }
  -- the element `τ` fixed by `w₀`
  let P' : Subgroup S := N.subgroupOf S
  let δ : S →* S :=
    { toFun := fun x => x⁻¹ * w₀.1 x
      map_one' := by simp
      map_mul' := fun x y => by
        rw [map_mul, mul_inv]
        exact mul_mul_mul_comm _ _ _ _ }
  have hδN (x : S) : δ x ∈ P' := hwN w₀ x
  have hδinj : Function.Injective (δ.domRestrict P') := by
    rw [injective_iff_map_eq_one]
    intro x hx
    by_contra hx1
    have h1 : (x : S)⁻¹ * w₀.1 x = 1 := hx
    exact hw₀1 (hfree w₀ (x := (x : S)) x.2 (fun h => hx1 (Subtype.ext h))
      (inv_mul_eq_one.mp h1).symm)
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : P', δ z₁ = δ ⟨s₁, hs₁⟩ := by
    let f : P' → P' := fun x => ⟨δ x, hδN x⟩
    have hf : Function.Injective f := fun x y h => hδinj (congrArg Subtype.val h)
    obtain ⟨z₁, hz₁⟩ := (Finite.injective_iff_surjective.mp hf) ⟨δ ⟨s₁, hs₁⟩, hδN _⟩
    exact ⟨z₁, congrArg Subtype.val hz₁⟩
  let σ : S := ⟨s₁, hs₁⟩
  let τ : S := (z₁ : S)⁻¹ * σ
  have hστ : σ = z₁ * τ := by simp [τ]
  have hτ₀ : w₀.1 τ = τ := by
    have h1 : δ τ = 1 := by rw [map_mul, map_inv, hz₁, inv_mul_cancel]
    exact (inv_mul_eq_one.mp h1).symm
  have hz₁N : ((z₁ : S) : G) ∈ N := z₁.2
  have hz₁1 : (z₁ : S) ≠ 1 := by
    intro h
    rw [h, one_mul] at hστ
    rw [← hστ] at hτ₀
    exact hn₀s ((hw₀ σ).symm.trans (congrArg Subtype.val hτ₀))
  have hfix₀ {x : S} (hx : (x : G) ∈ N) (h : w₀.1 x = x) : x = 1 := by
    by_contra hx1
    exact hw₀1 (hfree w₀ hx hx1 h)
  -- `E` is abelian and fixes `τ`
  obtain ⟨z₂, hz₂, hz₂1⟩ := hPne
  have hcommE (w : IndAut S) : w * w₀ = w₀ * w := by
    obtain ⟨g, hg⟩ := hPc.exists_generator
    have hpow (v : IndAut S) : ∃ k : ℤ, ∀ x : S, (x : G) ∈ N → v.1 x = x ^ k := by
      have h1 : ((v.1 ⟨g, g.2.1⟩ : S) : G) ∈ S ⊓ N := ⟨(v.1 _).2, hwP v g.2.2⟩
      obtain ⟨k, hk⟩ := hg ⟨_, h1⟩
      have hk' : (⟨g, g.2.1⟩ : S) ^ k = v.1 ⟨g, g.2.1⟩ :=
        Subtype.ext (congrArg (fun x : (S ⊓ N : Subgroup G) => (x : G)) hk)
      refine ⟨k, fun x hx => ?_⟩
      obtain ⟨j, hj⟩ := hg ⟨x, x.2, hx⟩
      have hj' : (⟨g, g.2.1⟩ : S) ^ j = x :=
        Subtype.ext (congrArg (fun x : (S ⊓ N : Subgroup G) => (x : G)) hj)
      rw [← hj', map_zpow, ← hk', ← zpow_mul, ← zpow_mul, mul_comm]
    obtain ⟨k, hk⟩ := hpow w
    obtain ⟨l, hl⟩ := hpow w₀
    have h2 : (w₀ * w)⁻¹ * (w * w₀) = 1 := by
      refine hfree _ (x := ⟨z₂, hz₂.1⟩) hz₂.2 (fun h => hz₂1 (congrArg Subtype.val h)) ?_
      have h3 : w.1 (w₀.1 ⟨z₂, hz₂.1⟩) = w₀.1 (w.1 ⟨z₂, hz₂.1⟩) := by
        rw [hl ⟨z₂, hz₂.1⟩ hz₂.2, hk ⟨z₂, hz₂.1⟩ hz₂.2, map_zpow, map_zpow,
          hl ⟨z₂, hz₂.1⟩ hz₂.2, hk ⟨z₂, hz₂.1⟩ hz₂.2, ← zpow_mul, ← zpow_mul, mul_comm]
      change (w₀.1 * w.1)⁻¹ (w.1 (w₀.1 _)) = _
      rw [h3]
      exact (w₀.1 * w.1).symm_apply_apply _
    exact (inv_mul_eq_one.mp h2).symm
  have hτ (w : IndAut S) : w.1 τ = τ := by
    have h1 : w₀.1 (w.1 τ) = w.1 τ := by
      have := congrArg (fun v : IndAut S => v.1 τ) (hcommE w)
      change w.1 (w₀.1 τ) = w₀.1 (w.1 τ) at this
      rw [← this, hτ₀]
    have h2 : τ⁻¹ * w.1 τ = 1 := by
      refine hfix₀ (hwN w τ) ?_
      rw [map_mul, map_inv, hτ₀, h1]
    exact (inv_mul_eq_one.mp h2).symm
  have hτN (i : ℤ) (h : ((τ ^ i : S) : G) ∈ N) : τ ^ i = 1 := by
    refine hfix₀ h ?_
    rw [map_zpow, hτ₀]
  -- an element of order `p` in `P` and a linear character
  obtain ⟨z₀, hz₀N, hz₀1, hz₀⟩ : ∃ z₀ : S, (z₀ : G) ∈ N ∧ z₀ ≠ 1 ∧
      ∀ x : S, (x : G) ∈ N → x ≠ 1 → z₀ ∈ zpowers x := by
    have hdvd : p ∣ Nat.card (S ⊓ N : Subgroup G) := by
      obtain ⟨k, hk⟩ := hPp.exists_card_eq
      rw [hk]
      refine dvd_pow_self p ?_
      rintro rfl
      rw [pow_zero, Subgroup.card_eq_one] at hk
      rw [hk] at hz₂
      exact hz₂1 (mem_bot.mp hz₂)
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have hzo : orderOf (z : G) = p := by rw [Subgroup.orderOf_coe, hz]
    refine ⟨⟨z, z.2.1⟩, z.2.2, ?_, fun x hx hx1 => ?_⟩
    · intro h
      have h1 : (z : G) = 1 := congrArg Subtype.val h
      rw [h1, orderOf_one] at hzo
      exact hp.one_lt.ne hzo
    · have hxo : p ∣ orderOf (x : G) := by
        have h1 : orderOf (x : G) ∣ p ^ b := by
          rw [← hb]
          exact orderOf_dvd_of_pow_eq_one (hSa x.2)
        obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp h1
        rw [hi]
        refine dvd_pow_self p ?_
        rintro rfl
        rw [pow_zero, orderOf_eq_one_iff] at hi
        exact hx1 (Subtype.ext hi)
      have h2 : zpowers (z : G) ≤ zpowers (x : G) := by
        refine le_of_card_dvd hPc (zpowers_le.mpr z.2) (zpowers_le.mpr ⟨x.2, hx⟩) ?_
        rw [Nat.card_zpowers, Nat.card_zpowers, hzo]
        exact hxo
      obtain ⟨k, hk⟩ := h2 (mem_zpowers (z : G))
      exact ⟨k, Subtype.ext hk⟩
  obtain ⟨l₀, hl₀τ, hl₀z⟩ : ∃ l₀ : S →* ℂˣ, l₀ τ = 1 ∧ l₀ z₀ ≠ 1 := by
    have h1 : ((z₀ : S) : S ⧸ zpowers τ) ≠ 1 := by
      rw [Ne, QuotientGroup.eq_one_iff]
      rintro ⟨i, hi⟩
      have hi' : τ ^ i = z₀ := hi
      exact hz₀1 (hi' ▸ hτN i (by rw [hi']; exact hz₀N))
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (S ⧸ zpowers τ) ℂ h1
    refine ⟨φ.comp (QuotientGroup.mk' (zpowers τ)), ?_, hφ⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff τ).mpr (mem_zpowers τ), map_one]
  have hl₀ {x : S} (hx : (x : G) ∈ N) (h : l₀ x = 1) : x = 1 := by
    by_contra hx1
    obtain ⟨k, hk⟩ := hz₀ x hx hx1
    apply hl₀z
    rw [← show x ^ k = z₀ from hk, map_zpow, h, one_zpow]
  let lam : IndAut S → (S →* ℂˣ) := fun w => l₀.comp w.1.toMonoidHom
  have hlam (w : IndAut S) (x : S) : lam w x = l₀ (w.1 x) := rfl
  have hlameq {w w' : IndAut S} {x : S} (hx : (x : G) ∈ N) (hx1 : x ≠ 1)
      (h : l₀ (w.1 x) = l₀ (w'.1 x)) : w = w' := by
    have h1 : w.1 x * (w'.1 x)⁻¹ = 1 := by
      refine hl₀ (N.mul_mem (hwP w hx) (N.inv_mem (hwP w' hx))) ?_
      rw [map_mul, map_inv, h, mul_inv_cancel]
    have h2 : w.1 x = w'.1 x := mul_inv_eq_one.mp h1
    have h3 : w'⁻¹ * w = 1 := by
      refine hfree _ hx hx1 ?_
      change (w'.1)⁻¹ (w.1 x) = x
      rw [h2]
      exact w'.1.symm_apply_apply x
    exact (inv_mul_eq_one.mp h3).symm
  have hzp (g : G ⧸ N) (hg : g ≠ 1) (x : G ⧸ N) : x ∈ zpowers g :=
    mem_zpowers_of_prime_card hQcard hg
  have hτN1 : ((τ : S) : G ⧸ N) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]
    intro h
    apply hs₁N
    have := N.mul_mem hz₁N h
    rwa [← Subgroup.coe_mul, ← hστ] at this
  -- `E` acts freely on the support of `charSum lam`
  have hfix {x : S} (hx : charSum lam x ≠ 0) {w : IndAut S} (hw : w.1 x = x) : w = 1 := by
    obtain ⟨i, hi⟩ := hzp _ hτN1 ((x : G) : G ⧸ N)
    have hi' : (((τ : S) : G) : G ⧸ N) ^ i = ((x : G) : G ⧸ N) := hi
    have hv : ((x * (τ ^ i)⁻¹ : S) : G) ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      push_cast
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hi',
        mul_inv_cancel]
    refine hfree w hv (fun h => hx ?_) (by rw [map_mul, map_inv, map_zpow, hτ, hw])
    have h1 : x = τ ^ i := mul_inv_eq_one.mp h
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hlam, h1, map_zpow, hτ, map_zpow, hl₀τ, one_zpow, Units.val_one, sub_self]
  -- fusion in `S` is controlled by its normaliser
  have hfus (g : G) (s : S) (h : g⁻¹ * s * g ∈ S) :
      ∃ w : IndAut S, ((w.1 s : S) : G) = g⁻¹ * s * g := by
    have hc (x : G) (hx : x ∈ S) :
        x ∈ centralizer (((hS.toSylow hSi : Sylow p G) : Subgroup G) : Set G) :=
      mem_centralizer_iff.mpr fun y hy => hSc _ hy _ hx
    obtain ⟨n, hn, hgn⟩ := (hS.toSylow hSi).conj_eq_normalizer_conj_of_mem_centralizer
      (s : G) g (hc _ s.2) (hc _ h)
    obtain ⟨w, hw⟩ := hofN (inv_mem hn)
    exact ⟨w, by rw [hw, hgn, inv_inv]⟩
  have hstab (x : G) (s t : S) (h : x⁻¹ * s * x = t) : charSum lam s = charSum lam t := by
    obtain ⟨w', hw'⟩ := hfus x s (h ▸ t.2)
    have h1 : w'.1 s = t := Subtype.ext (hw'.trans h)
    symm
    refine Fintype.sum_equiv (Equiv.mulRight w') _ _ fun w => ?_
    rw [hlam, hlam, ← h1]
    rfl
  have hloc (s : S) (hs : charSum lam s ≠ 0) : ∃ O : Subgroup G,
      (∀ u, u ∈ O ↔ u ^ m = 1 ∧ (s : G) * u = u * s) ∧
      Nat.card (Subgroup.centralizer {(s : G)}) = a * Nat.card O ∧
      conjCount S (s : G) = Fintype.card (IndAut S) * (a * Nat.card O) := by
    have hSC : S ≤ centralizer {(s : G)} := fun x hx =>
      mem_centralizer_singleton_iff.mpr (hSc _ hx _ s.2)
    obtain ⟨O, hO, hOc⟩ := exists_complement hp hS hSi hSC (fun n hn hnS x hx => by
      obtain ⟨w, hw⟩ := hofN hnS
      have h1 : w = 1 := by
        refine hfix hs (Subtype.ext ?_)
        rw [hw]
        exact mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_singleton_iff.mp hn)
      have h2 := hw ⟨x, hx⟩
      rw [h1] at h2
      exact (mul_inv_eq_iff_eq_mul.mp h2.symm))
    refine ⟨O, fun u => ?_, hOc, ?_⟩
    · rw [hO, mem_centralizer_singleton_iff, and_comm]
      exact and_congr_right fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
    · rw [← hOc, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
      choose n hn hnw using hE
      have hinv (w : IndAut S) : (n w)⁻¹ * s * n w = ((w.1⁻¹ s : S) : G) := by
        have h1 := hnw w (w.1⁻¹ s)
        rw [show w.1 (w.1⁻¹ s) = s from w.1.apply_symm_apply s] at h1
        rw [h1]
        group
      have hc (c : centralizer {(s : G)}) : (c : G)⁻¹ * s * c = s := by
        rw [mul_assoc, ← mem_centralizer_singleton_iff.mp c.2, inv_mul_cancel_left]
      have hcn (w : IndAut S) (c : centralizer {(s : G)}) :
          ((c : G) * n w)⁻¹ * s * (c * n w) = ((w.1⁻¹ s : S) : G) := by
        rw [← hinv, mul_inv_rev, show (n w)⁻¹ * (c : G)⁻¹ * s * (c * n w) =
          (n w)⁻¹ * ((c : G)⁻¹ * s * c) * n w by group, hc]
      let f : IndAut S × centralizer {(s : G)} → {x : G // x⁻¹ * s * x ∈ S} := fun v =>
        ⟨v.2 * n v.1, by rw [hcn]; exact (v.1.1⁻¹ s).2⟩
      symm
      refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
      · rintro ⟨w, c⟩ ⟨w', c'⟩ h
        have h1 : (c : G) * n w = c' * n w' := congrArg Subtype.val h
        have h2 : w.1⁻¹ s = w'.1⁻¹ s := Subtype.ext (by rw [← hcn w c, ← hcn w' c', h1])
        have h3 : w' * w⁻¹ = 1 := by
          refine hfix hs ?_
          change w'.1 (w.1⁻¹ s) = s
          rw [h2]
          exact w'.1.apply_symm_apply s
        have h4 : w' = w := mul_inv_eq_one.mp h3
        subst h4
        exact Prod.ext rfl (Subtype.ext (mul_right_cancel h1))
      · rintro ⟨x, hx⟩
        obtain ⟨w', hw'⟩ := hfus x s hx
        refine ⟨⟨w'⁻¹, ⟨x * (n w'⁻¹)⁻¹, ?_⟩⟩, Subtype.ext (inv_mul_cancel_right _ _)⟩
        have h1 := hinv w'⁻¹
        rw [show ((w'⁻¹ : IndAut S).1⁻¹ s) = w'.1 s by simp, hw'] at h1
        rw [mem_centralizer_singleton_iff]
        have h2 := congrArg (fun z => x * z * (n w'⁻¹)⁻¹) h1
        rw [show x * ((n w'⁻¹)⁻¹ * s * n w'⁻¹) * (n w'⁻¹)⁻¹ = x * (n w'⁻¹)⁻¹ * s by group,
          show x * (x⁻¹ * s * x) * (n w'⁻¹)⁻¹ = s * (x * (n w'⁻¹)⁻¹) by group] at h2
        exact h2
  have hlam1 (w : IndAut S) : lam w ≠ 1 := by
    intro h
    have h1 : l₀ (w.1 z₀) = 1 := DFunLike.congr_fun h z₀
    have h2 := hl₀ (hwP w hz₀N) h1
    exact hz₀1 (w.1.injective (h2.trans (map_one _).symm))
  have hlami : Function.Injective lam := fun w w' h =>
    hlameq hz₀N hz₀1 (DFunLike.congr_fun h z₀)
  obtain ⟨α, c, hα, hc, hc1, hαv⟩ :=
    exists_classFunction hp S hS rfl ham hSi lam hlam1 hlami hstab hloc
  -- the `r`-side
  have hrp : r ≠ p := hpr.symm
  set mr := R.index with hmrdef
  have hamr : Nat.card G = Nat.card R * mr := (R.card_mul_index).symm
  have hRcomm : ∀ t ∈ R, ∀ t' ∈ R, t * t' = t' * t := by
    intro t ht t' ht'
    let _ : CommGroup R := IsCyclic.commGroup
    exact congrArg Subtype.val (mul_comm (⟨t, ht⟩ : R) ⟨t', ht'⟩)
  obtain ⟨br, hbr⟩ : ∃ br, Nat.card R = r ^ br := hR.exists_card_eq
  have hyr : y ^ r ^ br = 1 := by
    rw [← hbr]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨y, hy⟩ : R)))
  have hRCy : R ≤ centralizer {y} := fun t ht =>
    mem_centralizer_singleton_iff.mpr (hRcomm t ht y hy)
  obtain ⟨O, hO, hOc⟩ := exists_complement hr hR hRi hRCy (fun n hn hnR t ht => by
    refine commute_of_fixed hr hRc hR (z := y) (m := mr)
      (fun c hc => (mem_normalizer_iff.mp hnR c).mp hc) hy hy1
      (mem_centralizer_singleton_iff.mp hn) hRi (fun c hc => ?_) t ht
    refine hRcomm _ (mem_of_mem_normalizer hr hR hRi (Subgroup.pow_mem _ hnR mr) ?_) _ hc
    rw [isPGroup_zpowers_iff]
    refine ⟨br, ?_⟩
    rw [← hbr, ← pow_mul, mul_comm mr, ← hamr, pow_card_eq_one'])
  have hOy : ∀ u ∈ O, u * y = y * u := fun u hu =>
    mem_centralizer_singleton_iff.mp ((hO u).mp hu).1
  have hpmr : p ∣ mr := by
    have h1 : p ∣ Nat.card R * mr := by
      rw [← hamr, ← hN]
      exact N.index_dvd_card
    refine ((Nat.Prime.dvd_mul hp).mp h1).resolve_left fun h => ?_
    rw [hbr] at h
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h))
  have hpO {k : G} (hk : k ^ p = 1) (hky : k * y = y * k) : k ∈ O := by
    obtain ⟨j, hj⟩ := hpmr
    exact (hO k).mpr ⟨mem_centralizer_singleton_iff.mpr hky, by
      rw [← hmrdef, hj, pow_mul, hk, one_pow]⟩
  have hs₁R : ∀ t ∈ R, s₁ * t = t * s₁ :=
    commute_of_fixed hr hRc hR (hSR s₁ hs₁) hy hy1 hs₁y (m := p)
      (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
      (fun c _ => by rw [hs₁p, one_mul, mul_one])
  -- the projection onto `⟨s₁⟩` along `N`
  have hs₁Q : (s₁ : G ⧸ N) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
  let q₁ : G ⧸ N →* S := monoidHomOfForallMemZpowers (g := (s₁ : G ⧸ N)) (g' := σ)
    (hzp _ hs₁Q) (by
      have h1 : orderOf (s₁ : G ⧸ N) = p := by
        refine orderOf_eq_prime ?_ hs₁Q
        rw [← QuotientGroup.mk_pow, hs₁p, QuotientGroup.mk_one]
      rw [h1]
      exact orderOf_dvd_of_pow_eq_one (Subtype.ext hs₁p))
  have hq₁ : q₁ (s₁ : G ⧸ N) = σ := monoidHomOfForallMemZpowers_apply_gen _ _
  let pr : G →* S := q₁.comp (QuotientGroup.mk' N)
  have hpr₁ : pr s₁ = σ := hq₁
  have hprN {u : G} (hu : u ∈ N) : pr u = 1 := by
    change q₁ (u : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff u).mpr hu, map_one]
  have hprz (u : G) : ∃ i : ℤ, pr u = σ ^ i ∧ ((pr u : S) : G ⧸ N) = (u : G ⧸ N) := by
    obtain ⟨i, hi⟩ := hzp _ hs₁Q (u : G ⧸ N)
    have hi' : (s₁ : G ⧸ N) ^ i = (u : G ⧸ N) := hi
    have h1 : pr u = σ ^ i := by
      change q₁ (u : G ⧸ N) = _
      rw [← hi', map_zpow, hq₁]
    refine ⟨i, h1, ?_⟩
    rw [h1, ← hi', Subgroup.coe_zpow, QuotientGroup.mk_zpow]
  have hcop : a.Coprime m := by
    rw [hb]
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hSi)
  have hym : y ^ m = 1 := by
    have h1 : orderOf y ∣ r ^ br := orderOf_dvd_of_pow_eq_one hyr
    have h2 : orderOf y ∣ a * m := ham ▸ orderOf_dvd_natCard y
    have h3 : (orderOf y).Coprime a := by
      refine Nat.Coprime.coprime_dvd_left h1 ?_
      rw [hb]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hp).mpr hrp)
    exact orderOf_dvd_iff_pow_eq_one.mp (h3.dvd_of_dvd_mul_left h2)
  let Λ : IndAut S → (G →* ℂˣ) := fun w => (lam w).comp pr
  have hαO : ∀ u ∈ O, α (y * u) = ∑ w, ((Λ w u : ℂ) - 1) := by
    intro u hu
    have huy := hOy u hu
    obtain ⟨n, n', hn1, hn2, hn3, hn4, hn5⟩ := exists_exponents hcop
    have hh : (u ^ n) ^ a = 1 := by
      obtain ⟨k, rfl⟩ := hn2
      rw [← pow_mul, show m * k * a = a * m * k by ring, pow_mul, ← ham, pow_card_eq_one', one_pow]
    have hu' : (u ^ n') ^ m = 1 := by
      obtain ⟨k, rfl⟩ := hn3
      rw [← pow_mul, show a * k * m = a * m * k by ring, pow_mul, ← ham, pow_card_eq_one', one_pow]
    have hyu : Commute y u := huy.symm
    have hyu' : y * u = u ^ n * (y * u ^ n') := by
      rw [← mul_assoc, ← (hyu.pow_right n).eq, mul_assoc, ← pow_add,
        pow_eq_of_modEq (by rw [← ham, pow_card_eq_one']) hn5]
    -- conjugate the `p`-part into `S`
    let A := normalizer (zpowers y : Set G)
    have hSA : S ≤ A := fun x hx => by
      refine mem_normalizer_iff_forall.mpr ?_
      exact conj_mem_of_le_cyclic hRc (zpowers_le.mpr hy) (hSR x hx)
    have hSylA : IsSyl p S A :=
      ⟨hSA, hS, fun h => hSi (h.trans (relIndex_dvd_index_of_le hSA))⟩
    have hhy : u ^ n * y = y * u ^ n := (hyu.symm.pow_left n).eq
    have hhA : zpowers (u ^ n) ≤ A := by
      rw [zpowers_le]
      refine mem_normalizer_iff_forall.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      change y ^ i = u ^ n * y ^ i * (u ^ n)⁻¹
      rw [((show Commute (u ^ n) y from hhy).zpow_right i).eq, mul_inv_cancel_right]
    have hhp : IsPGroup p (zpowers (u ^ n)) :=
      isPGroup_zpowers_iff.mpr ⟨b, by rw [← hb]; exact hh⟩
    obtain ⟨g, hgA, hg⟩ := hSylA.exists_conj_le hp hhA hhp
    have ht := conjBy_le_iff.mp hg _ (mem_zpowers (u ^ n))
    have hty : (g * u ^ n * g⁻¹) * y = y * (g * u ^ n * g⁻¹) := by
      obtain ⟨i, hi⟩ := (mem_normalizer_iff.mp (inv_mem hgA) y).mp (mem_zpowers y)
      have hi' : y ^ i = g⁻¹ * y * g := by simpa using hi
      have h1 : u ^ n * (g⁻¹ * y * g) = g⁻¹ * y * g * u ^ n := by
        rw [← hi']
        exact ((show Commute (u ^ n) y from hhy).zpow_right i).eq
      have h2 := congrArg (fun x => g * x * g⁻¹) h1
      simpa [mul_assoc] using h2
    have hprh : pr (u ^ n) = pr u := by
      rw [map_pow]
      refine pow_eq_of_modEq (b := a) (Subtype.ext ?_) hn1
      exact hSa (pr u).2
    have heq : g * u ^ n * g⁻¹ = pr u := by
      obtain ⟨i, hi1, hi2⟩ := hprz u
      obtain ⟨-, -, hi3⟩ := hprz (u ^ n)
      rw [hprh] at hi3
      have h1 : ((pr u : S) : G)⁻¹ * (g * u ^ n * g⁻¹) = 1 := by
        refine hPy _ ⟨S.mul_mem (S.inv_mem (pr u).2) ht, ?_⟩ ?_
        · let _ : CommGroup (G ⧸ N) := IsCyclic.commGroup
          change _ ∈ N
          rw [← QuotientGroup.eq, hi3, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
            QuotientGroup.mk_inv, mul_comm (g : G ⧸ N), mul_inv_cancel_right]
        · refine (Commute.mul_left (Commute.inv_left ?_) hty).eq
          rw [hi1, Subgroup.coe_zpow]
          exact Commute.zpow_left hs₁y i
      exact (inv_mul_eq_one.mp h1).symm
    rw [hyu', hαv (u ^ n) (y * u ^ n') g⁻¹ (pr u) hh ?_ ?_ (by rw [inv_inv]; exact heq)]
    · rfl
    · rw [(hyu.pow_right n').mul_pow, hym, hu', one_mul]
    · exact ((show Commute (u ^ n) y from hhy).mul_right
        ((Commute.refl u).pow_pow n n')).eq
  have hσ : σ = z₁ * τ := hστ
  have hlamσ (w : IndAut S) : lam w σ = l₀ (w.1 z₁) := by
    rw [hlam, hσ, map_mul, map_mul, hτ, hl₀τ, mul_one]
  have hΛs (w : IndAut S) : Λ w s₁ = l₀ (w.1 z₁) := by
    change lam w (pr s₁) = _
    rw [hpr₁, hlamσ]
  have hΛ1 (w : IndAut S) : Λ w s₁ ≠ 1 := by
    rw [hΛs]
    intro h
    exact hz₁1 (w.1.injective ((hl₀ (hwP w hz₁N) h).trans (map_one _).symm))
  have hΛi : Function.Injective fun w => Λ w s₁ := by
    intro w w' h
    simp only [hΛs] at h
    exact hlameq hz₁N hz₁1 h
  have hpr1 : p ∣ r - 1 := by
    refine dvd_sub_one_of_not_commute hr hp hpr hRc hR (x := (z₀ : G)) (hSR _ z₀.2)
      (isPGroup_zpowers_of_mem hS z₀.2) ⟨y, hy, fun h => hz₀1 (Subtype.ext ?_)⟩
    exact hPy _ ⟨z₀.2, hz₀N⟩ h
  have hcardE : Fintype.card (IndAut S) + 1 ≤ p := by
    have hNe : NeZero p := ⟨hp.ne_zero⟩
    have h1 (w : IndAut S) : Λ w s₁ ∈ rootsOfUnity p ℂ := by
      rw [mem_rootsOfUnity, ← map_pow, hs₁p, map_one]
    let f : Option (IndAut S) → rootsOfUnity p ℂ := fun j =>
      j.elim 1 fun w => ⟨Λ w s₁, h1 w⟩
    have hf : Function.Injective f := by
      rintro (_ | w) (_ | w') h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hΛ1 w')
      · exact absurd (congrArg Subtype.val h) (hΛ1 w)
      · exact congrArg some (hΛi (congrArg Subtype.val h))
    have hfin : Finite (rootsOfUnity p ℂ) :=
      Nat.finite_of_card_ne_zero (by rw [Complex.card_rootsOfUnity]; exact hp.ne_zero)
    have h2 := Nat.card_le_card_of_injective f hf
    rwa [Complex.card_rootsOfUnity, Nat.card_eq_fintype_card, Fintype.card_option] at h2
  have hcardE2 : 1 < Fintype.card (IndAut S) := Fintype.one_lt_card_iff.mpr ⟨w₀, 1, hw₀1⟩
  have hrE : ¬ (r : ℤ) ∣ (Fintype.card (IndAut S) : ℤ) - 1 := by
    intro h
    have h1 : p ≤ r - 1 := Nat.le_of_dvd (by have := hr.one_lt; omega) hpr1
    have h2 := Int.le_of_dvd (by omega) h
    omega
  have hKr : ¬ r ∣ (conjClass s₁).card := by
    have h1 := conjClass_card_mul_centralizer_card s₁
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← (centralizer {s₁}).card_mul_index, mul_comm] at h1
    rw [Nat.eq_of_mul_eq_mul_left Nat.card_pos h1]
    intro h
    exact hRi (h.trans (index_dvd_of_le fun t ht =>
      mem_centralizer_singleton_iff.mpr (hs₁R t ht).symm))
  have hOr : ¬ r ∣ Nat.card O := by
    intro h
    apply hRi
    have h1 : Nat.card (centralizer {y}) ∣ Nat.card G := card_subgroup_dvd_card _
    rw [hOc, hamr] at h1
    exact h.trans (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h1)
  have hRy : ∀ t ∈ R, t * y = y * t := fun t ht => hRcomm t ht y hy
  refine character_contradiction hp hr hpr α c hα hc hc1 O R y s₁ hR ?_ hRy hOy hOr
    (hpO hs₁p hs₁y) hs₁p ?_ hKr hrE Λ (fun w => ?_) hΛ1 hΛi hαO
  · intro t ht u hu
    rw [hO, mem_centralizer_singleton_iff] at hu ⊢
    refine ⟨?_, by rw [conj_pow, hu.2, mul_one, mul_inv_cancel]⟩
    have h1 : Commute t y := hRy t ht
    exact ((h1.mul_left hu.1).mul_left h1.inv_left).eq
  · intro k hk hkR
    refine hpO ?_ (hkR y hy).symm
    obtain ⟨g, hg⟩ := isConj_iff.mp hk
    have h1 : k = g⁻¹ * s₁ * g := by rw [← hg]; group
    rw [h1]
    have := conj_pow (i := p) (a := g⁻¹) (b := s₁)
    rw [inv_inv, hs₁p, mul_one, inv_mul_cancel] at this
    exact this
  · change lam w (pr y) = 1
    rw [hprN (hRN hy), map_one]

end

/-! ### Hall subgroups with cyclic Sylow subgroups -/

section

open Subgroup
open scoped Pointwise

/-! ### Z-groups -/

/-- In a finite group with cyclic Sylow subgroups, the Sylow subgroup for a prime $q$ is normal if
no prime larger than $q$ divides the order of the group. -/
private theorem normal_of_largest {q : ℕ} (hq : q.Prime) : ∀ (n : ℕ) (H : Type) [Group H] [Finite H]
    [IsZGroup H], Nat.card H = n → (∀ l : ℕ, l.Prime → l ∣ Nat.card H → l ≤ q) →
    ∀ Q : Subgroup H, IsPGroup q Q → ¬ q ∣ Q.index → Q.Normal := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ _ _ hn hmax Q hQ hQi
  have hqF : Fact q.Prime := ⟨hq⟩
  by_cases h1 : Nat.card H = 1
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    rw [Subsingleton.elim Q ⊤]
    infer_instance
  set l := (Nat.card H).minFac with hl
  have hlp : l.Prime := Nat.minFac_prime h1
  have hlF : Fact l.Prime := ⟨hlp⟩
  by_cases hlq : l = q
  · -- `H` is a `q`-group
    have h2 : Q.index = 1 := by
      by_contra h3
      obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd h3
      have h4 := htd.trans Q.index_dvd_card
      have h5 : t = q := le_antisymm (hmax t ht h4) (hlq ▸ Nat.minFac_le_of_dvd ht.two_le h4)
      exact hQi (h5 ▸ htd)
    rw [index_eq_one.mp h2]
    infer_instance
  · obtain ⟨P⟩ : Nonempty (Sylow l H) := inferInstance
    have hPc : IsCyclic P := inferInstance
    have hc := hPc.isComplement' hl.symm
    let f := MonoidHom.transferSylow P (hPc.normalizer_le_centralizer hl.symm)
    have hcard : Nat.card f.ker * Nat.card (P : Subgroup H) = Nat.card H := hc.card_mul_card
    have hP1 : 1 < Nat.card (P : Subgroup H) := by
      have h2 : l ∣ Nat.card (P : Subgroup H) := P.dvd_card_of_dvd_card (Nat.minFac_dvd _)
      exact hlp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos h2)
    have hlt : Nat.card f.ker < n := by
      rw [← hn, ← hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos hP1
    have hqel (x : H) (hx : IsPGroup q (zpowers x)) : x ∈ f.ker := by
      rw [MonoidHom.mem_ker]
      obtain ⟨i, hi⟩ := isPGroup_zpowers_iff.mp hx
      obtain ⟨j, hj⟩ := P.isPGroup (f x)
      have h2 : f x ^ q ^ i = 1 := by rw [← map_pow, hi, map_one]
      have h3 := pow_gcd_eq_one.mpr ⟨h2, hj⟩
      have h4 : (q ^ i).Coprime (l ^ j) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hlp).mpr (Ne.symm hlq))
      rwa [h4, pow_one] at h3
    have hQK : Q ≤ f.ker := fun x hx => hqel x (isPGroup_zpowers_of_mem hQ hx)
    have hQ' : IsPGroup q (Q.subgroupOf f.ker) :=
      hQ.comap_of_injective f.ker.subtype f.ker.subtype_injective
    have hQi' : ¬ q ∣ (Q.subgroupOf f.ker).index := fun h =>
      hQi (h.trans (relIndex_dvd_index_of_le hQK))
    have hN := ih _ hlt f.ker rfl
      (fun t ht htd => hmax t ht (htd.trans (card_subgroup_dvd_card _))) (Q.subgroupOf f.ker)
      hQ' hQi'
    constructor
    intro x hx g
    have h2 : IsPGroup q (zpowers (g * x * g⁻¹)) := by
      rw [isPGroup_zpowers_iff]
      obtain ⟨i, hi⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem hQ hx)
      exact ⟨i, by rw [conj_pow, hi, mul_one, mul_inv_cancel]⟩
    have h3 : (⟨g * x * g⁻¹, hqel _ h2⟩ : f.ker) ∈ Q.subgroupOf f.ker := by
      refine mem_of_mem_normalizer hq hQ' hQi' ?_ ?_
      · rw [normalizer_eq_top]
        exact mem_top _
      · rw [isPGroup_zpowers_iff] at h2 ⊢
        obtain ⟨i, hi⟩ := h2
        exact ⟨i, Subtype.ext hi⟩
    exact h3

/-! ### conjugacy of Hall Z-subgroups -/

/-- $H$ is a Hall $\pi$-subgroup of the subgroup $N$. -/
private structure HallIn {G : Type*} [Group G] (π : Set ℕ) (H N : Subgroup G) : Prop where
  le : H ≤ N
  mem : ∀ q : ℕ, q.Prime → q ∣ Nat.card H → q ∈ π
  not_mem : ∀ q : ℕ, q.Prime → q ∣ H.relIndex N → q ∉ π

/-- The order of a Hall $\pi$-subgroup of $N$ divides that of any other. -/
private theorem HallIn.card_dvd {G : Type*} [Group G] [Finite G] {π : Set ℕ} {H₁ H₂ N : Subgroup G}
    (h₁ : HallIn π H₁ N) (h₂ : HallIn π H₂ N) : Nat.card H₁ ∣ Nat.card H₂ := by
  have e1 := relIndex_mul_card H₂ N
  rw [inf_eq_left.mpr h₂.le] at e1
  have h : Nat.card H₁ ∣ H₂.relIndex N * Nat.card H₂ := e1 ▸ card_dvd_of_le h₁.le
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ h
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun k hk hk1 hk2 => ?_)
  exact h₂.not_mem k hk hk1 (h₁.mem k hk hk2)

/-- Conjugates of a Hall $\pi$-subgroup of $N$ by elements normalizing $N$ are Hall $\pi$-subgroups.
-/
private theorem HallIn.conj {G : Type*} [Group G] [Finite G] {π : Set ℕ} {H N : Subgroup G}
    (h : HallIn π H N) {g : G} (hg : ∀ x ∈ N, g * x * g⁻¹ ∈ N) : HallIn π (conjBy g H) N := by
  have hle : conjBy g H ≤ N := conjBy_le_iff.mpr fun x hx => hg x (h.le hx)
  refine ⟨hle, fun q hq hd => h.mem q hq (by rwa [card_conjBy] at hd), fun q hq hd => ?_⟩
  refine h.not_mem q hq ?_
  have e1 := relIndex_mul_card H N
  have e2 := relIndex_mul_card (conjBy g H) N
  rw [inf_eq_left.mpr h.le] at e1
  rw [inf_eq_left.mpr hle, card_conjBy, ← e1] at e2
  rwa [← Nat.eq_of_mul_eq_mul_right Nat.card_pos e2]

/-- For $q \in \pi$, a Sylow $q$-subgroup of a Hall $\pi$-subgroup of $N$ is one of $N$. -/
private theorem HallIn.isSyl {G : Type*} [Group G] [Finite G] {π : Set ℕ} {H N Q : Subgroup G}
    (h : HallIn π H N) {q : ℕ} (hq : q.Prime) (hqπ : q ∈ π) (hQ : IsSyl q Q H) :
    IsSyl q Q N := by
  refine ⟨hQ.le.trans h.le, hQ.isPGroup, fun hd => ?_⟩
  rw [← relIndex_mul_relIndex Q H N hQ.le h.le] at hd
  rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
  · exact hQ.not_dvd h1
  · exact h.not_mem q hq h1 hqπ

/-- A conjugate of a subgroup with cyclic Sylow subgroups has cyclic Sylow subgroups. -/
private theorem isZGroup_conjBy {G : Type*} [Group G] {H : Subgroup G} (h : IsZGroup H) (g : G) :
    IsZGroup (conjBy g H) :=
  IsZGroup.of_injective (f := (H.equivMapOfInjective _ (MulAut.conj g).injective).symm.toMonoidHom)
    (MulEquiv.injective _)

/-- Any two Hall $\pi$-subgroups with cyclic Sylow subgroups of a finite group are conjugate. -/
private theorem hall_conj {π : Set ℕ} : ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
    ∀ H₁ H₂ : Subgroup G, IsZGroup H₁ → IsZGroup H₂ → HallIn π H₁ ⊤ → HallIn π H₂ ⊤ →
    ∃ g, conjBy g H₁ = H₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn H₁ H₂ hZ₁ hZ₂ h₁ h₂
  have hc12 : Nat.card H₁ = Nat.card H₂ := Nat.dvd_antisymm (h₁.card_dvd h₂) (h₂.card_dvd h₁)
  by_cases h1 : Nat.card H₂ = 1
  · refine ⟨1, ?_⟩
    rw [conjBy_one, card_eq_one.mp h1, card_eq_one.mp (hc12.trans h1)]
  -- the largest prime
  obtain ⟨q, hq, hqd, hmax⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card H₂ ∧
      ∀ l : ℕ, l.Prime → l ∣ Nat.card H₂ → l ≤ q := by
    have hne : (Nat.card H₂).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (lt_of_le_of_ne Nat.card_pos (Ne.symm h1))
    refine ⟨_, Nat.prime_of_mem_primeFactors (Finset.max'_mem _ hne),
      Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ hne), fun l hl hld => ?_⟩
    exact Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hl, hld, Nat.card_pos.ne'⟩)
  have hqF : Fact q.Prime := ⟨hq⟩
  have hqπ : q ∈ π := h₂.mem q hq hqd
  obtain ⟨Q₁, hQ₁⟩ := exists_isSyl hq H₁
  obtain ⟨Q, hQ⟩ := exists_isSyl hq H₂
  have hS₁ := h₁.isSyl hq hqπ hQ₁
  have hS := h₂.isSyl hq hqπ hQ
  obtain ⟨g, -, hg⟩ := hS.exists_conj_le hq hS₁.le hS₁.isPGroup
  have hgQ : conjBy g Q₁ = Q :=
    conjBy_eq_of_le hg (Nat.le_of_dvd Nat.card_pos (hS₁.card_dvd hq hS.le hS.isPGroup))
  set H₃ := conjBy g H₁ with hH₃
  have hZ₃ : IsZGroup H₃ := isZGroup_conjBy hZ₁ g
  have h₃ : HallIn π H₃ ⊤ := h₁.conj fun x _ => mem_top _
  have hc32 : Nat.card H₃ = Nat.card H₂ := by rw [hH₃, card_conjBy, hc12]
  have hQH₃ : Q ≤ H₃ := hgQ ▸ conjBy_mono g hQ₁.le
  -- `Q` is normal in both
  have hnorm (K : Subgroup G) (hZ : IsZGroup K) (hKc : Nat.card K = Nat.card H₂) (hQK : Q ≤ K) :
      K ≤ normalizer (Q : Set G) := by
    have hi : ¬ q ∣ (Q.subgroupOf K).index := (hS.mono hQK le_top).not_dvd
    have := normal_of_largest hq _ K rfl (fun l hl hld => hmax l hl (hKc ▸ hld)) (Q.subgroupOf K)
      (hS.isPGroup.comap_of_injective K.subtype K.subtype_injective) hi
    intro x hx
    rw [mem_normalizer_iff_forall]
    intro t ht
    exact this.conj_mem ⟨t, hQK ht⟩ ht ⟨x, hx⟩
  set M := normalizer (Q : Set G) with hM
  have hM₃ : H₃ ≤ M := hnorm H₃ hZ₃ hc32 hQH₃
  have hM₂ : H₂ ≤ M := hnorm H₂ hZ₂ rfl hQ.le
  have hQM : Q ≤ M := le_normalizer
  have hNorm : (Q.subgroupOf M).Normal := normal_in_normalizer
  let ψ := QuotientGroup.mk' (Q.subgroupOf M)
  have hψ : Function.Surjective ψ := QuotientGroup.mk'_surjective _
  have hlt : Nat.card (M ⧸ Q.subgroupOf M) < n := by
    have e1 : Nat.card M = Nat.card (M ⧸ Q.subgroupOf M) * Nat.card (Q.subgroupOf M) :=
      card_eq_card_quotient_mul_card_subgroup _
    have e2 : Nat.card (Q.subgroupOf M) = Nat.card Q :=
      Nat.card_congr (subgroupOfEquivOfLe hQM).toEquiv
    have e3 : 1 < Nat.card Q := by
      have h2 : q ∣ Nat.card Q := by
        have e4 := relIndex_mul_card Q H₂
        rw [inf_eq_left.mpr hQ.le] at e4
        exact ((Nat.Prime.dvd_mul hq).mp (e4 ▸ hqd)).resolve_left hQ.not_dvd
      exact hq.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos h2)
    calc Nat.card (M ⧸ Q.subgroupOf M)
        < Nat.card (M ⧸ Q.subgroupOf M) * Nat.card (Q.subgroupOf M) :=
          lt_mul_of_one_lt_right Nat.card_pos (e2 ▸ e3)
      _ = Nat.card M := e1.symm
      _ ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (card_subgroup_dvd_card M)
      _ = n := hn
  have hbar (K : Subgroup G) (hZ : IsZGroup K) (hK : HallIn π K ⊤) (hKM : K ≤ M) :
      IsZGroup ((K.subgroupOf M).map ψ) ∧ HallIn π ((K.subgroupOf M).map ψ) ⊤ := by
    have hZ' : IsZGroup (K.subgroupOf M) :=
      IsZGroup.of_injective (f := (subgroupOfEquivOfLe hKM).toMonoidHom) (MulEquiv.injective _)
    refine ⟨IsZGroup.of_surjective (ψ.subgroupMap_surjective (K.subgroupOf M)), le_top,
      fun l hl hld => hK.mem l hl ?_, fun l hl hld => hK.not_mem l hl ?_⟩
    · refine hld.trans ((card_map_dvd (K.subgroupOf M) ψ).trans ?_)
      rw [Nat.card_congr (subgroupOfEquivOfLe hKM).toEquiv]
    · rw [relIndex_top_right] at hld ⊢
      exact hld.trans ((index_map_dvd _ hψ).trans (relIndex_dvd_index_of_le hKM))
  obtain ⟨hz₃, hb₃⟩ := hbar H₃ hZ₃ h₃ hM₃
  obtain ⟨hz₂, hb₂⟩ := hbar H₂ hZ₂ h₂ hM₂
  obtain ⟨k, hk⟩ := ih _ hlt (M ⧸ Q.subgroupOf M) rfl _ _ hz₃ hz₂ hb₃ hb₂
  obtain ⟨m, rfl⟩ := hψ k
  refine ⟨m * g, ?_⟩
  rw [conjBy_mul]
  refine conjBy_eq_of_le (conjBy_le_iff.mpr fun x hx => ?_) hc32.ge
  have h2 : ψ m * ψ ⟨x, hM₃ hx⟩ * (ψ m)⁻¹ ∈ (H₂.subgroupOf M).map ψ :=
    hk ▸ conj_mem_conjBy (mem_map_of_mem ψ (show (⟨x, hM₃ hx⟩ : M) ∈ H₃.subgroupOf M from hx))
  obtain ⟨y, hy, hyx⟩ := h2
  rw [← map_inv, ← map_mul, ← map_mul] at hyx
  have h3 : y⁻¹ * (m * ⟨x, hM₃ hx⟩ * m⁻¹) ∈ Q.subgroupOf M := QuotientGroup.eq.mp hyx
  have h4 : (y : G)⁻¹ * (m * x * (m : G)⁻¹) ∈ H₂ := hQ.le h3
  have h5 := H₂.mul_mem (show (y : G) ∈ H₂ from hy) h4
  rwa [mul_inv_cancel_left] at h5

/-! ### invariant conjugates -/

/-- Let the $p$-group $S$ normalize $H$ and permute the $H$-conjugates of $K$. If $K$ is normalized
by a subgroup $J$ whose index in $H$ is prime to $p$, then $S$ normalizes some $H$-conjugate of $K$.
-/
private theorem exists_invariant_conj {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {S H K J : Subgroup G} (hS : IsPGroup p S) (hSH : ∀ x ∈ S, ∀ h ∈ H, x * h * x⁻¹ ∈ H)
    (hK : ∀ x ∈ S, ∃ h ∈ H, conjBy x K = conjBy h K) (hJ : ∀ j ∈ J, conjBy j K = K)
    (hJi : ¬ p ∣ J.relIndex H) : ∃ h ∈ H, ∀ x ∈ S, conjBy x (conjBy h K) = conjBy h K := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : MulAction G (Subgroup G) := MulAction.compHom (Subgroup G) (MulAut.conj (G := G))
  have hsm (g : G) (L : Subgroup G) : g • L = conjBy g L := rfl
  let Ω : Set (Subgroup G) := MulAction.orbit H K
  have hΩ (L : Subgroup G) : L ∈ Ω ↔ ∃ h ∈ H, conjBy h K = L :=
    ⟨fun ⟨h, hh⟩ => ⟨h, h.2, hh⟩, fun ⟨h, hh, hL⟩ => ⟨⟨h, hh⟩, hL⟩⟩
  have hinv (x : G) (hx : x ∈ S) {L : Subgroup G} (hL : L ∈ Ω) : conjBy x L ∈ Ω := by
    obtain ⟨h, hh, rfl⟩ := (hΩ L).mp hL
    obtain ⟨h', hh', he⟩ := hK x hx
    refine (hΩ _).mpr ⟨x * h * x⁻¹ * h', H.mul_mem (hSH x hx h hh) hh', ?_⟩
    rw [conjBy_mul, ← he, ← conjBy_mul, ← conjBy_mul, inv_mul_cancel_right]
  let _ : MulAction S Ω :=
    { smul := fun x L => ⟨conjBy x L, hinv x x.2 L.2⟩
      one_smul := fun L => Subtype.ext (conjBy_one _)
      mul_smul := fun x y L => Subtype.ext (conjBy_mul _ _ _) }
  have hcard : ¬ p ∣ Nat.card Ω := by
    intro h
    apply hJi
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer] at h
    refine h.trans (index_dvd_of_le fun j hj => ?_)
    exact MulAction.mem_stabilizer_iff.mpr (hJ j hj)
  have hfin : Finite Ω := Nat.finite_of_card_ne_zero fun h => hcard (h ▸ dvd_zero p)
  obtain ⟨L, hL⟩ := hS.nonempty_fixed_point_of_prime_not_dvd_card Ω hcard
  obtain ⟨h, hh, hhL⟩ := (hΩ L).mp L.2
  exact ⟨h, hh, fun x hx => by rw [hhL]; exact congrArg Subtype.val (hL ⟨x, hx⟩)⟩

end

/-! ### A `p`-group normalising a Z-group -/

section

open Subgroup

variable {G : Type*} [Group G]

/-- If $xtx^{-1} \in K$ for every $t \in K$, then $xKx^{-1} = K$. -/
private theorem conjBy_eq_self_of_mem [Finite G] {K : Subgroup G} {x : G}
    (hx : ∀ t ∈ K, x * t * x⁻¹ ∈ K) :
    conjBy x K = K :=
  conjBy_eq_of_le (conjBy_le_iff.mpr hx) le_rfl

/-- If $xKx^{-1} = K$, then $xtx^{-1} \in K$ for every $t \in K$. -/
private theorem conj_mem_of_conjBy_eq {K : Subgroup G} {x : G} (h : conjBy x K = K) :
    ∀ t ∈ K, x * t * x⁻¹ ∈ K := conjBy_le_iff.mp h.le

/-- A conjugate of a Sylow $p$-subgroup of $H$ by an element of $H$ is a Sylow $p$-subgroup of $H$.
-/
private theorem IsSyl.conj [Finite G] {p : ℕ} {Q H : Subgroup G} (h : IsSyl p Q H) {g : G}
    (hg : g ∈ H) :
    IsSyl p (conjBy g Q) H := by
  have h1 : conjBy g Q ≤ H := conjBy_le_iff.mpr fun x hx =>
    H.mul_mem (H.mul_mem hg (h.le hx)) (H.inv_mem hg)
  refine ⟨h1, isPGroup_conjBy _ h.isPGroup, ?_⟩
  have e1 := relIndex_mul_card Q H
  have e2 := relIndex_mul_card (conjBy g Q) H
  rw [inf_eq_left.mpr h.le] at e1
  rw [inf_eq_left.mpr h1, card_conjBy, ← e1] at e2
  rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos e2]
  exact h.not_dvd

/-- An element normalizing $H$ sends a Sylow subgroup of $H$ to one of its $H$-conjugates. -/
private theorem IsSyl.exists_conj_eq [Finite G] {p : ℕ} (hp : p.Prime) {Q H : Subgroup G}
    (h : IsSyl p Q H) {x : G} (hx : ∀ t ∈ H, x * t * x⁻¹ ∈ H) :
    ∃ h ∈ H, conjBy x Q = conjBy h Q := by
  have h1 : conjBy x Q ≤ H := conjBy_le_iff.mpr fun t ht => hx t (h.le ht)
  obtain ⟨g, hg, hle⟩ := h.exists_conj_le hp h1 (isPGroup_conjBy _ h.isPGroup)
  have h2 : conjBy g (conjBy x Q) = Q := conjBy_eq_of_le hle (by rw [card_conjBy])
  refine ⟨g⁻¹, H.inv_mem hg, ?_⟩
  conv_rhs => rw [← h2]
  rw [← conjBy_mul, inv_mul_cancel, conjBy_one]

/-- Conjugation commutes with joins of subgroups. -/
private theorem conjBy_sup (g : G) (A B : Subgroup G) : conjBy g
    (A ⊔ B) = conjBy g A ⊔ conjBy g B := Subgroup.map_sup _ _ _

/-- Let a $p$-group $S$ normalize a subgroup $H$ with cyclic Sylow subgroups, and let $r$ be a
prime. Either $S$ normalizes a Sylow $r$-subgroup of $H$, or $H$ has a normal Sylow $p$-subgroup $P$
and a Sylow $r$-subgroup $R$ that does not centralize $P$ such that $S$ normalizes $PR$. -/
private theorem dichotomy [Finite G] {p r : ℕ} (hp : p.Prime) (hr : r.Prime) {S H : Subgroup G}
    (hS : IsPGroup p S) (hZ : IsZGroup H) (hSH : ∀ x ∈ S, ∀ h ∈ H, x * h * x⁻¹ ∈ H) :
    (∃ R, IsSyl r R H ∧ ∀ x ∈ S, ∀ t ∈ R, x * t * x⁻¹ ∈ R) ∨
    (∃ P R, IsSyl p P H ∧ IsSyl r R H ∧ (∀ h ∈ H, ∀ c ∈ P, h * c * h⁻¹ ∈ P) ∧
      (∃ t ∈ R, ∃ c ∈ P, t * c ≠ c * t) ∧ ∀ x ∈ S, ∀ t ∈ P ⊔ R, x * t * x⁻¹ ∈ P ⊔ R) := by
  have hpF : Fact p.Prime := ⟨hp⟩
  have hrF : Fact r.Prime := ⟨hr⟩
  let D : Subgroup G := (commutator H).map H.subtype
  have hDc : IsCyclic (commutator H) := IsZGroup.isCyclic_commutator H
  have hDcyc : IsCyclic D :=
    isCyclic_of_surjective ((commutator H).equivMapOfInjective _ H.subtype_injective)
      (MulEquiv.surjective _)
  have hDn (x : G) (hx : ∀ h ∈ H, x * h * x⁻¹ ∈ H) : ∀ d ∈ D, x * d * x⁻¹ ∈ D := by
    rintro _ ⟨d, hd, rfl⟩
    let φ := H.normalizerMonoidHom ⟨x, mem_normalizer_iff_forall.mpr hx⟩
    have h1 := characteristic_iff_le_comap.mp
      (inferInstance : (commutator H).Characteristic) φ hd
    exact ⟨φ d, h1, rfl⟩
  have hcop := IsZGroup.coprime_commutator_index H
  have hmem {l : ℕ} (hl : l.Prime) (hld : l ∣ Nat.card (commutator H)) {K : Subgroup G}
      (hK : IsPGroup l K) (hKH : K ≤ H) : K ≤ D := by
    intro x hx
    have h1 : (⟨x, hKH hx⟩ : H) ^ (commutator H).index ∈ commutator H :=
      pow_index_mem _ _
    obtain ⟨i, hi⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem hK hx)
    have h2 : (⟨x, hKH hx⟩ : H) ^ l ^ i ∈ commutator H := by
      rw [show (⟨x, hKH hx⟩ : H) ^ l ^ i = 1 from Subtype.ext hi]
      exact one_mem _
    have h3 : ((commutator H).index).Coprime (l ^ i) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.symm ?_)
      rw [Nat.Prime.coprime_iff_not_dvd hl]
      exact fun h => hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hld h)
    have h4 : (⟨x, hKH hx⟩ : H) ∈ commutator H := by
      rw [← QuotientGroup.eq_one_iff] at h1 h2 ⊢
      rw [QuotientGroup.mk_pow] at h1 h2
      have h5 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
      rwa [h3, pow_one] at h5
    exact ⟨_, h4, rfl⟩
  obtain ⟨R, hR⟩ := exists_isSyl hr H
  obtain ⟨P, hP⟩ := exists_isSyl hp H
  -- from a subgroup normalising `R` with index prime to `p`
  have key (J : Subgroup G) (hJ : ∀ j ∈ J, conjBy j R = R) (hJi : ¬ p ∣ J.relIndex H) :
      ∃ R, IsSyl r R H ∧ ∀ x ∈ S, ∀ t ∈ R, x * t * x⁻¹ ∈ R := by
    obtain ⟨h, hh, hinv⟩ := exists_invariant_conj hp (K := R) hS hSH
      (fun x hx => hR.exists_conj_eq hr (hSH x hx)) hJ hJi
    exact ⟨_, hR.conj hh, fun x hx => conj_mem_of_conjBy_eq (hinv x hx)⟩
  by_cases hrD : r ∣ Nat.card (commutator H)
  · exact Or.inl ⟨R, hR, fun x hx => conj_mem_of_le_cyclic hDcyc (hmem hr hrD hR.isPGroup hR.le)
      (hDn x (hSH x hx))⟩
  by_cases hpD : p ∣ Nat.card (commutator H)
  · have hPD : P ≤ D := hmem hp hpD hP.isPGroup hP.le
    have hPS : ∀ x ∈ S, ∀ c ∈ P, x * c * x⁻¹ ∈ P := fun x hx =>
      conj_mem_of_le_cyclic hDcyc hPD (hDn x (hSH x hx))
    have hPH : ∀ x ∈ H, ∀ c ∈ P, x * c * x⁻¹ ∈ P := fun x hx =>
      conj_mem_of_le_cyclic hDcyc hPD
        (hDn x fun h hh => H.mul_mem (H.mul_mem hx hh) (H.inv_mem hx))
    by_cases hc : ∀ t ∈ R, ∀ c ∈ P, t * c = c * t
    · refine Or.inl (key P (fun j hj => conjBy_eq_self_of_mem fun t ht => ?_) hP.not_dvd)
      rw [← hc t ht j hj, mul_inv_cancel_right]
      exact ht
    · push Not at hc
      obtain ⟨t, ht, c, hc, hne⟩ := hc
      right
      obtain ⟨h, hh, hinv⟩ := exists_invariant_conj hp (K := P ⊔ R) (J := P) hS hSH
        (fun x hx => by
          obtain ⟨h, hh, he⟩ := hR.exists_conj_eq hr (hSH x hx)
          refine ⟨h, hh, ?_⟩
          rw [conjBy_sup, conjBy_sup, he, conjBy_eq_self_of_mem (hPS x hx),
            conjBy_eq_self_of_mem (hPH h hh)])
        (fun j hj => conjBy_eq_self_of_mem fun t ht =>
          mul_mem (mul_mem (mem_sup_left hj) ht) (inv_mem (mem_sup_left hj))) hP.not_dvd
      rw [conjBy_sup, conjBy_eq_self_of_mem (hPH h hh)] at hinv
      refine ⟨P, conjBy h R, hP, hR.conj hh, hPH, ⟨_, conj_mem_conjBy ht, _, hPH h hh c hc, ?_⟩,
        fun x hx => conj_mem_of_conjBy_eq (hinv x hx)⟩
      intro he
      apply hne
      have := congrArg (fun y => h⁻¹ * y * h) he
      simpa [mul_assoc] using this
  · -- Frattini
    left
    have hRH : IsPGroup r (R.subgroupOf H) :=
      hR.isPGroup.comap_of_injective H.subtype H.subtype_injective
    let RS : Sylow r H := hRH.toSylow hR.not_dvd
    let A : Subgroup H := normalizer ((R.subgroupOf H : Subgroup H) : Set H)
    let L : Subgroup H := commutator H ⊔ R.subgroupOf H
    have hLn : L.Normal := ⟨fun x hx g => by
      have h1 : g * x * g⁻¹ * x⁻¹ ∈ commutator H :=
        commutator_mem_commutator (mem_top g) (mem_top x)
      have h2 := L.mul_mem (mem_sup_left h1) hx
      rwa [inv_mul_cancel_right] at h2⟩
    have hA : A ⊔ L = ⊤ := RS.normalizer_sup_eq_top' (N := L) le_sup_right
    have hA' : A ⊔ commutator H = ⊤ := by
      rw [← hA]
      refine le_antisymm (sup_le_sup_left le_sup_left _)
        (sup_le le_sup_left (sup_le le_sup_right ?_))
      exact le_normalizer.trans le_sup_left
    have hAi : A.index ∣ Nat.card (commutator H) := by
      have e1 := relIndex_sup_right (H := A) (K := commutator H)
      rw [hA', relIndex_top_right] at e1
      have e2 := relIndex_mul_card (commutator H) A
      have e3 := (commutator H).card_mul_index
      have e4 := A.card_mul_index
      rw [← e1] at e2
      rw [← e4, ← e2] at e3
      refine Dvd.intro_left (Nat.card ((commutator H ⊓ A : Subgroup H))) ?_
      refine Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (commutator H).index_ne_zero_of_finite) ?_
      linarith
    refine key (A.map H.subtype) ?_ ?_
    · rintro _ ⟨j, hj, rfl⟩
      refine conjBy_eq_self_of_mem fun t ht => ?_
      exact (mem_normalizer_iff.mp hj ⟨t, hR.le ht⟩).mp ht
    · rw [relIndex, subgroupOf, comap_map_eq_self_of_injective H.subtype_injective]
      exact fun h => hpD (h.trans hAi)

end

/-! ### Fusion of an element outside the normal subgroup -/

section

open Subgroup

/-! ### fusion of `s` when `S` is not abelian -/

/-- Let $p$ be odd and let $s$, with $s^p = 1$, normalize but not centralize the cyclic $p$-group
$P$. Then every $u \in Ps$ with $u^p = 1$ is conjugate to $s$ under $P$. -/
private theorem exists_conj_of_odd {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp2 : Odd p)
    {P : Subgroup G} (hPc : IsCyclic P) (hPp : IsPGroup p P) {s : G}
    (hsP : ∀ x ∈ P, s * x * s⁻¹ ∈ P) (hs : s ^ p = 1) (hne : ∃ x ∈ P, s * x ≠ x * s) {u : G}
    (hu : u * s⁻¹ ∈ P) (hup : u ^ p = 1) : ∃ t ∈ P, t * s * t⁻¹ = u := by
  have hpF : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨c, hc⟩, hgen⟩ := hPc.exists_generator
  have hgen' (x : G) (hx : x ∈ P) : ∃ k : ℤ, c ^ k = x := by
    obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  obtain ⟨k, hk⟩ := hgen' _ (hsP c hc)
  have hpow (x : G) (hx : x ∈ P) : s * x * s⁻¹ = x ^ k := by
    obtain ⟨j, rfl⟩ := hgen' x hx
    rw [← conj_zpow, ← hk, ← zpow_mul, ← zpow_mul, mul_comm]
  -- `c ^ (1 - k) ≠ 1`
  have hc1 : c ^ (1 - k) ≠ 1 := by
    intro h
    obtain ⟨x, hx, hxs⟩ := hne
    apply hxs
    rw [← mul_inv_eq_iff_eq_mul, hpow x hx]
    obtain ⟨j, rfl⟩ := hgen' x hx
    rw [zpow_sub, zpow_one, mul_inv_eq_one] at h
    rw [← zpow_mul, mul_comm, zpow_mul, ← h]
  obtain ⟨b, hb⟩ := hPp.exists_card_eq
  have hcard {x : G} (hx : x ∈ P) : x ^ p ^ b = 1 := by
    rw [← hb]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : P)))
  have hord {x : G} (hx : x ∈ P) (hx1 : x ≠ 1) : p ∣ orderOf x := by
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one (hcard hx))
    rw [hi]
    refine dvd_pow_self p ?_
    rintro rfl
    exact hx1 (orderOf_eq_one_iff.mp (by simpa using hi))
  -- `k ≡ 1` modulo `p`
  have hiter (n : ℕ) (x : G) (hx : x ∈ P) : s ^ n * x * (s ^ n)⁻¹ = x ^ (k ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_inv_rev, show s * s ^ n * x * ((s ^ n)⁻¹ * s⁻¹) =
        s * (s ^ n * x * (s ^ n)⁻¹) * s⁻¹ by group, ih, hpow _ (P.zpow_mem hx _), ← zpow_mul,
        pow_succ]
  have hk1 : (p : ℤ) ∣ k - 1 := by
    have h1 : c ^ (k ^ p - 1) = 1 := by
      have := hiter p c hc
      rw [hs, one_mul, inv_one, mul_one] at this
      rw [zpow_sub, zpow_one, ← this, mul_inv_cancel]
    have hcne : c ≠ 1 := by
      rintro rfl
      exact hc1 (one_zpow _)
    have h2 : (p : ℤ) ∣ k ^ p - 1 :=
      (Int.natCast_dvd_natCast.mpr (hord hc hcne)).trans (orderOf_dvd_iff_zpow_eq_one.mpr h1)
    have h3 : (p : ℤ) ∣ k ^ p - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card, sub_self]
    have := dvd_sub h2 h3
    rwa [show k ^ p - 1 - (k ^ p - k) = k - 1 by ring] at this
  obtain ⟨j, hj⟩ := hk1
  -- the norm map
  obtain ⟨x, hx⟩ : ∃ x, x = u * s⁻¹ := ⟨_, rfl⟩
  rw [← hx] at hu
  have hus : u = x * s := by rw [hx, inv_mul_cancel_right]
  have hnorm (n : ℕ) : (x * s) ^ n = x ^ (∑ i ∈ Finset.range n, k ^ i) * s ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : s * x ^ (∑ i ∈ Finset.range n, k ^ i) =
          x ^ (k * ∑ i ∈ Finset.range n, k ^ i) * s := by
        rw [← mul_inv_eq_iff_eq_mul, hpow _ (P.zpow_mem hu _), ← zpow_mul, mul_comm]
      rw [pow_succ', ih, Finset.sum_range_succ', pow_zero, mul_assoc, ← mul_assoc s, h1,
        mul_assoc, ← pow_succ', ← mul_assoc, ← zpow_one_add, Finset.mul_sum, add_comm (1 : ℤ)]
      simp only [pow_succ']
  have hxp : x ^ p = 1 := by
    have h1 := hnorm p
    rw [← hus, hup, hs, mul_one] at h1
    have h2 := odd_sq_dvd_geom_sum₂_sub (R := ℤ) (p := p) (a := 1) (b := j) hp2
    simp only [one_pow, mul_one] at h2
    rw [← hj, add_sub_cancel] at h2
    obtain ⟨l, hl⟩ := h2
    have h3 : ∑ i ∈ Finset.range p, k ^ i = p * (1 + p * l) := by linarith
    rw [h3, zpow_mul, zpow_natCast] at h1
    -- `x ^ p` has `p`-power order and `(x ^ p) ^ (1 + p l) = 1`
    by_contra h4
    have h5 : (p : ℤ) ∣ 1 + p * l :=
      (Int.natCast_dvd_natCast.mpr (hord (P.pow_mem hu p) h4)).trans
        (orderOf_dvd_iff_zpow_eq_one.mpr h1.symm)
    have h6 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_mul_right _ _)).mp h5
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast h6))
  -- `x` lies in the group generated by `c ^ (1 - k)`
  have h1 : zpowers x ≤ zpowers (c ^ (1 - k)) := by
    refine le_of_card_dvd hPc (zpowers_le.mpr hu) (zpowers_le.mpr (P.zpow_mem hc _)) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers]
    exact (orderOf_dvd_of_pow_eq_one hxp).trans (hord (P.zpow_mem hc _) hc1)
  obtain ⟨i, hi⟩ := h1 (mem_zpowers x)
  have hi' : (c ^ (1 - k)) ^ i = x := hi
  refine ⟨c ^ i, P.zpow_mem hc _, ?_⟩
  have h2 : s * (c ^ i)⁻¹ = (c ^ i) ^ (-k) * s := by
    rw [← mul_inv_eq_iff_eq_mul, hpow _ (P.inv_mem (P.zpow_mem hc _)), inv_zpow, zpow_neg]
  rw [mul_assoc, h2, ← mul_assoc, ← zpow_one_add, hus, ← hi', ← sub_eq_add_neg, ← zpow_mul,
    ← zpow_mul, mul_comm]

/-- Let $N$ be normal of index $2$ and $S$ a Sylow $2$-subgroup with $S \cap N$ cyclic. If $s \in S
\setminus N$, every conjugate of $s$ in $S$ is conjugate to $s$ under $S$. -/
private theorem exists_conj_of_two {G : Type*} [Group G] [Finite G] {N S : Subgroup G} [N.Normal]
    (hN : N.index = 2) (hS : IsPGroup 2 S) (hSi : ¬ 2 ∣ S.index)
    (hPc : IsCyclic (S ⊓ N : Subgroup G)) {s : G} (hs : s ∈ S) (hsN : s ∉ N) {g : G}
    (hg : g * s * g⁻¹ ∈ S) : ∃ t ∈ S, t * s * t⁻¹ = g * s * g⁻¹ := by
  have hp := Nat.prime_two
  have hpF : Fact (Nat.Prime 2) := ⟨hp⟩
  set P := S ⊓ N with hPdef
  have hPp : IsPGroup 2 P := hS.to_le inf_le_left
  -- orders
  have hSP : Nat.card S = 2 * Nat.card P := by
    have h1 := relIndex_mul_card N S
    have h2 : N.relIndex S = 2 := by
      have h3 : N.relIndex S ∣ 2 := hN ▸ relIndex_dvd_index_of_normal N S
      refine ((Nat.dvd_prime hp).mp h3).resolve_left fun h4 => hsN ?_
      exact relIndex_eq_one.mp h4 hs
    rw [h2, inf_comm] at h1
    exact h1.symm
  have hNG : Nat.card G = 2 * Nat.card N := by rw [← hN, mul_comm, N.card_mul_index]
  have hNP : Nat.card N = Nat.card P * S.index := by
    have h1 := S.card_mul_index
    rw [hSP, hNG, mul_assoc] at h1
    exact (Nat.eq_of_mul_eq_mul_left two_pos h1).symm
  -- the normal `2`-complement of `N`
  let P' : Subgroup N := P.subgroupOf N
  have hP'card : Nat.card P' = Nat.card P :=
    Nat.card_congr (subgroupOfEquivOfLe inf_le_right).toEquiv
  have hP'i : P'.index = S.index := by
    have h1 := P'.card_mul_index
    rw [hP'card, hNP] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hP'p : IsPGroup 2 P' := hPp.comap_of_injective N.subtype N.subtype_injective
  have hP'c : IsCyclic P' :=
    isCyclic_of_surjective (subgroupOfEquivOfLe (inf_le_right : P ≤ N)).symm
      (MulEquiv.surjective _)
  obtain ⟨O, hO, hOc⟩ := exists_complement (G := N) hp hP'p (hP'i ▸ hSi) (C := ⊤) le_top
    (fun n _ hn => by
      by_cases hbot : ∀ z ∈ P', z = 1
      · intro z hz
        rw [hbot z hz, mul_one, one_mul]
      push Not at hbot
      obtain ⟨z₀, hz₀, hz₀1⟩ := hbot
      have hdvd : 2 ∣ Nat.card P' := by
        obtain ⟨k, hk⟩ := hP'p.exists_card_eq
        rw [hk]
        refine dvd_pow_self 2 ?_
        rintro rfl
        rw [pow_zero, Subgroup.card_eq_one] at hk
        rw [hk] at hz₀
        exact hz₀1 (mem_bot.mp hz₀)
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
      have hzo : orderOf (z : N) = 2 := by rw [Subgroup.orderOf_coe, hz]
      have hnz : ∀ t ∈ P', n * t * n⁻¹ ∈ P' := fun t ht => (mem_normalizer_iff.mp hn t).mp ht
      -- the unique involution is fixed
      have hfix : n * (z : N) * n⁻¹ = z := by
        have h1 : zpowers (n * (z : N) * n⁻¹) ≤ zpowers (z : N) := by
          refine le_of_card_dvd hP'c (zpowers_le.mpr (hnz _ z.2)) (zpowers_le.mpr z.2) ?_
          rw [Nat.card_zpowers, Nat.card_zpowers]
          refine orderOf_dvd_of_pow_eq_one ?_
          rw [conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
        obtain ⟨i, hi⟩ := h1 (mem_zpowers _)
        have hi' : (z : N) ^ i = n * (z : N) * n⁻¹ := hi
        have hz2 : (z : N) ^ (2 : ℤ) = 1 := by
          have := pow_orderOf_eq_one (z : N)
          rw [hzo] at this
          exact_mod_cast this
        rcases Int.even_or_odd' i with ⟨l, hl | hl⟩
        · exfalso
          rw [hl, zpow_mul, hz2, one_zpow] at hi'
          have h2 : (z : N) = 1 := by
            have h3 := hi'.symm
            rw [mul_inv_eq_one] at h3
            exact mul_eq_left.mp h3
          rw [h2, orderOf_one] at hzo
          exact absurd hzo (by norm_num)
        · rw [hl, zpow_add, zpow_mul, hz2, one_zpow, one_mul, zpow_one] at hi'
          exact hi'.symm
      refine commute_of_fixed hp hP'c hP'p (z := (z : N)) (m := P'.index) hnz z.2 ?_
        (mul_inv_eq_iff_eq_mul.mp hfix) (hP'i ▸ hSi) (fun c hc => ?_)
      · intro h
        rw [h, orderOf_one] at hzo
        exact absurd hzo (by norm_num)
      · let _ : CommGroup P' := IsCyclic.commGroup
        have h1 : n ^ P'.index ∈ P' := by
          refine mem_of_mem_normalizer hp hP'p (hP'i ▸ hSi) (Subgroup.pow_mem _ hn _) ?_
          obtain ⟨k, hk⟩ := hP'p.exists_card_eq
          rw [isPGroup_zpowers_iff]
          refine ⟨k, ?_⟩
          rw [← hk, ← pow_mul, mul_comm, P'.card_mul_index, pow_card_eq_one']
        exact congrArg Subtype.val (mul_comm (⟨_, h1⟩ : P') ⟨c, hc⟩))
  let K : Subgroup G := O.map N.subtype
  have hKmem (u : G) : u ∈ K ↔ u ∈ N ∧ u ^ S.index = 1 := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h1 := ((hO v).mp hv).2
      rw [hP'i] at h1
      exact ⟨v.2, congrArg Subtype.val h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨u, h1⟩, (hO _).mpr ⟨mem_top _, ?_⟩, rfl⟩
      rw [hP'i]
      exact Subtype.ext h2
  have hKconj (x u : G) (hu : u ∈ K) : x * u * x⁻¹ ∈ K := by
    rw [hKmem] at hu ⊢
    exact ⟨(inferInstance : N.Normal).conj_mem u hu.1 x, by
      rw [conj_pow, hu.2, mul_one, mul_inv_cancel]⟩
  have hKcard : Nat.card K = Nat.card O :=
    Nat.card_congr (O.equivMapOfInjective _ N.subtype_injective).toEquiv.symm
  have hSK {u : G} (h1 : u ∈ S) (h2 : u ∈ K) : u = 1 := by
    obtain ⟨k, hk⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem hS h1)
    have h3 := pow_gcd_eq_one.mpr ⟨((hKmem u).mp h2).2, hk⟩
    have h4 : (S.index).Coprime (2 ^ k) :=
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hSi)).symm
    rwa [h4, pow_one] at h3
  have hcompl : IsComplement' S K := by
    refine isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [hKcard, hSP, hNG]
      have h1 : Nat.card (⊤ : Subgroup N) = Nat.card N := Subgroup.card_top
      rw [h1, hP'card] at hOc
      rw [hOc, mul_assoc]
    · rw [disjoint_def]
      exact fun h1 h2 => hSK h1 h2
  obtain ⟨⟨⟨t, ht⟩, ⟨k, hk⟩⟩, htk⟩ := hcompl.2 g
  have htk' : t * k = g := htk
  refine ⟨t, ht, ?_⟩
  -- `k s k⁻¹ s⁻¹ ∈ K ∩ S = 1`
  have h1 : k * s * k⁻¹ ∈ S := by
    have h2 := S.mul_mem (S.mul_mem (S.inv_mem ht) hg) ht
    rwa [← htk', show t⁻¹ * (t * k * s * (t * k)⁻¹) * t = k * s * k⁻¹ by group] at h2
  have h2 : k * s * k⁻¹ * s⁻¹ = 1 := by
    refine hSK (S.mul_mem h1 (S.inv_mem hs)) ?_
    have h3 := K.mul_mem hk (hKconj s _ (K.inv_mem hk))
    rwa [show k * (s * k⁻¹ * s⁻¹) = k * s * k⁻¹ * s⁻¹ by group] at h3
  have h3 : k * s * k⁻¹ = s := mul_inv_eq_one.mp h2
  rw [← htk', show t * k * s * (t * k)⁻¹ = t * (k * s * k⁻¹) * t⁻¹ by group, h3]

end

/-! ### Hall subgroups of the centraliser -/

section

open Subgroup

/-- The Sylow subgroups of a subgroup with cyclic Sylow subgroups are cyclic. -/
private theorem IsSyl.isCyclic {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) {Q H : Subgroup G}
    (h : IsSyl p Q H) (hZ : IsZGroup H) : IsCyclic Q := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : IsCyclic (Q.subgroupOf H) := IsPGroup.isCyclic_of_isZGroup
    (h.isPGroup.comap_of_injective H.subtype H.subtype_injective)
  exact isCyclic_of_surjective (subgroupOfEquivOfLe h.le) (MulEquiv.surjective _)

/-- If $u$ centralizes $A$, then $gug^{-1}$ centralizes $gAg^{-1}$. -/
private theorem commute_conjBy {G : Type*} [Group G] {A : Subgroup G} {u : G}
    (hA : ∀ a ∈ A, a * u = u * a)
    (g : G) : ∀ w ∈ conjBy g A, w * (g * u * g⁻¹) = (g * u * g⁻¹) * w := by
  rintro _ ⟨a, ha, rfl⟩
  change g * a * g⁻¹ * (g * u * g⁻¹) = g * u * g⁻¹ * (g * a * g⁻¹)
  rw [show g * a * g⁻¹ * (g * u * g⁻¹) = g * (a * u) * g⁻¹ by group, hA a ha]
  group

/-- The situation after choosing an invariant Hall subgroup: $N$ is normal of prime index $p$, $S$
is a Sylow $p$-subgroup normalizing $H \le N$, the Sylow subgroups of $H$ are cyclic, $S \cap N$ is
a Sylow $p$-subgroup of $H$ and of $N$, and $s \in S \setminus N$ satisfies $s^p = 1$. -/
private structure Setup {G : Type*} [Group G] (p : ℕ) (N S H : Subgroup G) (s : G) : Prop where
  prime : p.Prime
  normal : N.Normal
  index : N.index = p
  isPGroup : IsPGroup p S
  not_dvd : ¬ p ∣ S.index
  invariant : ∀ x ∈ S, ∀ h ∈ H, x * h * x⁻¹ ∈ H
  le : H ≤ N
  isZGroup : IsZGroup H
  sylH : IsSyl p (S ⊓ N) H
  sylN : IsSyl p (S ⊓ N) N
  mem : s ∈ S
  not_mem : s ∉ N
  pow : s ^ p = 1

namespace Setup

section

variable {G : Type*} [Group G] [Finite G] {p : ℕ} {N S H : Subgroup G} {s : G}
  (h : Setup p N S H s)

include h

omit [Finite G] in
/-- $S \cap N$ is cyclic. -/
private theorem isCyclic : IsCyclic (S ⊓ N : Subgroup G) := h.sylH.isCyclic h.prime h.isZGroup

omit [Finite G] in
/-- $N$ contains all commutators. -/
private theorem comm_mem (a b : G) : a⁻¹ * (b * a * b⁻¹) ∈ N :=
  have := h.normal
  comm_mem_of_index h.prime h.index a b

omit [Finite G] in
/-- The normalizer of $S$ normalizes $S \cap N$. -/
private theorem conj_mem_inter {x : G} (hx : x ∈ normalizer (S : Set G)) :
    ∀ c ∈ S ⊓ N, x * c * x⁻¹ ∈ S ⊓ N := fun c hc =>
  ⟨(mem_normalizer_iff.mp hx c).mp hc.1, h.normal.conj_mem c hc.2 x⟩

omit [Finite G] in
/-- An element that centralizes $S \cap N$ and some element of $S$ in the coset of $s$ commutes with
$s$. -/
private theorem commute_of_commute {x t : G} (hx : ∀ c ∈ S ⊓ N, x * c = c * x) (ht : t ∈ S)
    (hts : t⁻¹ * s ∈ N) (hxt : x * t = t * x) : x * s = s * x := by
  have h1 : Commute x (t * (t⁻¹ * s)) :=
    Commute.mul_right hxt (hx _ ⟨S.mul_mem (S.inv_mem ht) h.mem, hts⟩)
  rw [mul_inv_cancel_left] at h1
  exact h1.eq

omit [Finite G] in
/-- If $S$ is not abelian, then $s$ does not centralize $S \cap N$. -/
private theorem exists_not_commute (hSc : ¬ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∃ x ∈ S ⊓ N, s * x ≠ x * s := by
  have hN := h.normal
  by_contra hcon
  push Not at hcon
  apply hSc
  have hPc := h.isCyclic
  let _ : CommGroup (S ⊓ N : Subgroup G) := IsCyclic.commGroup
  have hdec (x : G) (hx : x ∈ S) : ∃ x₁ ∈ S ⊓ N, ∃ i : ℤ, x = x₁ * s ^ i := by
    obtain ⟨i, hi⟩ := exists_zpow_mem h.prime h.index h.not_mem x
    exact ⟨_, ⟨S.mul_mem hx (S.inv_mem (S.zpow_mem h.mem i)), hi⟩, i,
      (inv_mul_cancel_right x (s ^ i)).symm⟩
  intro x hx y hy
  obtain ⟨x₁, hx₁, i, rfl⟩ := hdec x hx
  obtain ⟨y₁, hy₁, j, rfl⟩ := hdec y hy
  have e1 : Commute x₁ y₁ := congrArg Subtype.val
    (mul_comm (⟨x₁, hx₁⟩ : (S ⊓ N : Subgroup G)) ⟨y₁, hy₁⟩)
  have e2 : Commute s x₁ := hcon x₁ hx₁
  have e3 : Commute s y₁ := hcon y₁ hy₁
  exact ((e1.mul_right (e2.symm.zpow_right j)).mul_left
    ((e3.zpow_left i).mul_right ((Commute.refl s).zpow_zpow i j))).eq

/-- If $S$ is not abelian, every conjugate of $s$ in $S$ is conjugate to $s$ under $S$. -/
private theorem exists_conj_of_not_comm (hSc : ¬ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) {g : G}
    (hg : g * s * g⁻¹ ∈ S) :
    ∃ t ∈ S, t * s * t⁻¹ = g * s * g⁻¹ := by
  have hN := h.normal
  rcases h.prime.eq_two_or_odd' with h2 | h2
  · subst h2
    exact exists_conj_of_two h.index h.isPGroup h.not_dvd h.isCyclic h.mem h.not_mem hg
  · have hne := h.exists_not_commute hSc
    have hu : g * s * g⁻¹ * s⁻¹ ∈ S ⊓ N := by
      refine ⟨S.mul_mem hg (S.inv_mem h.mem), ?_⟩
      have h3 := h.normal.conj_mem _ (h.comm_mem s g) s
      rwa [mul_inv_cancel_left] at h3
    obtain ⟨t, ht, hts⟩ := exists_conj_of_odd h.prime h2 h.isCyclic h.sylH.isPGroup
      (h.conj_mem_inter (le_normalizer h.mem)) h.pow hne hu
      (by rw [conj_pow, h.pow, mul_one, mul_inv_cancel])
    exact ⟨t, ht.1, hts⟩

/-- If $S$ is abelian, every conjugate of $s$ in $S$ is conjugate to $s$ under the normalizer of
$S$. -/
private theorem fusion_abelian (hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) {g : G}
    (hg : g * s * g⁻¹ ∈ S) : ∃ n ∈ normalizer (S : Set G), g * s * g⁻¹ = n * s * n⁻¹ := by
  have hpF : Fact p.Prime := ⟨h.prime⟩
  have hc (x : G) (hx : x ∈ S) :
      x ∈ centralizer (((h.isPGroup.toSylow h.not_dvd : Sylow p G) : Subgroup G) : Set G) :=
    mem_centralizer_iff.mpr fun y hy => hSc _ hy _ hx
  obtain ⟨n, hn, hgn⟩ := (h.isPGroup.toSylow h.not_dvd).conj_eq_normalizer_conj_of_mem_centralizer
    s g⁻¹ (hc _ h.mem) (hc _ (by rwa [inv_inv]))
  rw [inv_inv] at hgn
  exact ⟨n⁻¹, inv_mem hn, by rw [hgn, inv_inv]⟩

/-- Every $p$-subgroup of $N$ centralizing $s$ has the order of a subgroup of $H$ centralizing $s$.
-/
private theorem exists_part_self {X : Subgroup G} (hXN : X ≤ N) (hXs : ∀ x ∈ X, x * s = s * x)
    (hX : IsPGroup p X) : ∃ Y : Subgroup G, Y ≤ H ∧ (∀ y ∈ Y, y * s = s * y) ∧
      Nat.card Y = Nat.card X := by
  by_cases hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x
  · obtain ⟨g, -, hg⟩ := h.sylN.exists_conj_le h.prime hXN hX
    exact ⟨conjBy g X, hg.trans h.sylH.le, fun y hy => hSc _ (hg hy).1 _ h.mem, card_conjBy g X⟩
  · have hS1 : IsSyl p S ⊤ :=
      ⟨le_top, h.isPGroup, by rw [relIndex_top_right]; exact h.not_dvd⟩
    have h1 : IsPGroup p (X ⊔ zpowers s : Subgroup G) := by
      refine hX.to_sup_of_normal_right' (isPGroup_zpowers_of_mem h.isPGroup h.mem) fun x hx => ?_
      rw [mem_normalizer_iff_forall]
      rintro _ ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      change s ^ i = x * s ^ i * x⁻¹
      rw [((show Commute x s from hXs x hx).zpow_right i).eq, mul_inv_cancel_right]
    obtain ⟨g, -, hg⟩ := hS1.exists_conj_le h.prime le_top h1
    have hgs : g * s * g⁻¹ ∈ S := conjBy_le_iff.mp hg _ (mem_sup_right (mem_zpowers s))
    obtain ⟨t, ht, hts⟩ := h.exists_conj_of_not_comm hSc hgs
    refine ⟨conjBy (t⁻¹ * g) X, ?_, ?_, card_conjBy _ _⟩
    · refine le_trans (fun y hy => ?_) h.sylH.le
      have h2 : conjBy (t⁻¹ * g) X ≤ S := by
        rw [conjBy_le_iff]
        intro x hx
        have h3 := S.mul_mem (S.mul_mem (S.inv_mem ht) (conjBy_le_iff.mp hg _ (mem_sup_left hx))) ht
        rwa [show t⁻¹ * (g * x * g⁻¹) * t = t⁻¹ * g * x * (t⁻¹ * g)⁻¹ by group] at h3
      refine ⟨h2 hy, ?_⟩
      rw [mem_conjBy] at hy
      have h4 := h.normal.conj_mem _ (hXN hy) (t⁻¹ * g)
      rwa [show t⁻¹ * g * ((t⁻¹ * g)⁻¹ * y * (t⁻¹ * g)) * (t⁻¹ * g)⁻¹ = y by group] at h4
    · have h3 : (t⁻¹ * g) * s * (t⁻¹ * g)⁻¹ = s := by
        rw [show (t⁻¹ * g) * s * (t⁻¹ * g)⁻¹ = t⁻¹ * (g * s * g⁻¹) * t by group, ← hts]
        group
      have h4 := commute_conjBy hXs (t⁻¹ * g)
      rwa [h3] at h4

/-- Let $H$ have a normal Sylow $p$-subgroup and an $r$-subgroup $R$ ($r \ne p$) that is Sylow in
both $H$ and $N$, does not centralize $P_1$, and has $P_1 \sqcup R$ normalized by $S$. Then every
$r$-subgroup of $N$ centralizing $s$ has the order of a subgroup of $H$ centralizing $s$. -/
private theorem exists_part_of_not_commute {r : ℕ} (hr : r.Prime) (hrp : r ≠ p)
    {P₁ R X : Subgroup G}
    (hP₁ : IsSyl p P₁ H) (hR : IsSyl r R H) (hRN : IsSyl r R N)
    (hP₁H : ∀ x ∈ H, ∀ c ∈ P₁, x * c * x⁻¹ ∈ P₁) (hne : ∃ t ∈ R, ∃ c ∈ P₁, t * c ≠ c * t)
    (hSL : ∀ x ∈ S, ∀ t ∈ P₁ ⊔ R, x * t * x⁻¹ ∈ P₁ ⊔ R)
    (hXN : X ≤ N) (hXs : ∀ x ∈ X, x * s = s * x) (hX : IsPGroup r X) :
    ∃ Y : Subgroup G, Y ≤ H ∧ (∀ y ∈ Y, y * s = s * y) ∧ Nat.card Y = Nat.card X := by
  have hp := h.prime
  have hNn := h.normal
  have hpF : Fact p.Prime := ⟨hp⟩
  have hrF : Fact r.Prime := ⟨hr⟩
  have hPc := h.isCyclic
  have hPp : IsPGroup p (S ⊓ N : Subgroup G) := h.sylH.isPGroup
  -- `P₁ = S ⊓ N`
  obtain rfl : P₁ = S ⊓ N := by
    obtain ⟨g, hg, hle⟩ := h.sylH.exists_conj_le hp hP₁.le hP₁.isPGroup
    rw [conjBy_eq_self_of_mem (hP₁H g hg)] at hle
    exact eq_of_le_of_card_ge hle
      (Nat.le_of_dvd Nat.card_pos (hP₁.card_dvd hp h.sylH.le h.sylH.isPGroup))
  have hRc : IsCyclic R := hR.isCyclic hr h.isZGroup
  have hsP : ∀ c ∈ S ⊓ N, s * c * s⁻¹ ∈ S ⊓ N := h.conj_mem_inter (le_normalizer h.mem)
  have hRP : ∀ t ∈ R, ∀ c ∈ S ⊓ N, t * c * t⁻¹ ∈ S ⊓ N := fun t ht => hP₁H t (hR.le ht)
  -- `r < p`
  have hrp1 : r ∣ p - 1 := by
    obtain ⟨t, ht, c, hc, htc⟩ := hne
    exact dvd_sub_one_of_not_commute hp hr hrp hPc hPp (hRP t ht)
      (isPGroup_zpowers_of_mem hR.isPGroup ht) ⟨c, hc, htc⟩
  have hrlt : r < p := by
    have := Nat.le_of_dvd (by have := hp.one_lt; omega) hrp1
    have := hp.one_lt
    omega
  have hodd : Odd p := by
    refine hp.odd_of_ne_two ?_
    rintro rfl
    have := hr.two_le
    omega
  -- `R` normalises `S`
  have hsR : ∀ t ∈ R, s⁻¹ * (t * s * t⁻¹) ∈ S ⊓ N := by
    let A := normalizer ((S ⊓ N : Subgroup G) : Set G)
    have hRA : R ≤ A := fun t ht => mem_normalizer_iff_forall.mpr (hRP t ht)
    have hsA : s ∈ A := mem_normalizer_iff_forall.mpr hsP
    have hPn : ((S ⊓ N : Subgroup G).subgroupOf A).Normal := normal_in_normalizer
    let f := QuotientGroup.mk' ((S ⊓ N : Subgroup G).subgroupOf A)
    let C := (R.subgroupOf A).map f
    have hRA' : IsCyclic (R.subgroupOf A) :=
      isCyclic_of_surjective (subgroupOfEquivOfLe hRA).symm (MulEquiv.surjective _)
    have hCc : IsCyclic C :=
      isCyclic_of_surjective (f.subgroupMap (R.subgroupOf A)) (f.subgroupMap_surjective _)
    have hCr : IsPGroup r C :=
      (hR.isPGroup.comap_of_injective A.subtype A.subtype_injective).map _
    have hCL : (S ⊓ N) ⊔ R ≤ (C.comap f).map A.subtype := by
      refine sup_le (fun c hc => ?_) (fun t ht => ?_)
      · refine ⟨⟨c, le_normalizer hc⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, mem_comap]
        have h1 : f ⟨c, le_normalizer hc⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hc
        rw [h1]
        exact one_mem _
      · exact ⟨⟨t, hRA ht⟩, mem_map_of_mem f (show (⟨t, hRA ht⟩ : A) ∈ R.subgroupOf A from ht), rfl⟩
    have hsC : ∀ c ∈ C, f ⟨s, hsA⟩ * c * (f ⟨s, hsA⟩)⁻¹ ∈ C := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨y, hy, hyt⟩ := hCL (hSL s h.mem t (mem_sup_right ht))
      have h1 : y = ⟨s, hsA⟩ * t * ⟨s, hsA⟩⁻¹ := Subtype.ext hyt
      rw [← map_inv, ← map_mul, ← map_mul, ← h1]
      exact hy
    have hsp : IsPGroup p (zpowers (f ⟨s, hsA⟩)) := by
      refine isPGroup_zpowers_iff.mpr ⟨1, ?_⟩
      rw [pow_one, ← map_pow, show (⟨s, hsA⟩ : A) ^ p = 1 from Subtype.ext h.pow, map_one]
    intro t ht
    have h1 : f ⟨s, hsA⟩ * f ⟨t, hRA ht⟩ = f ⟨t, hRA ht⟩ * f ⟨s, hsA⟩ := by
      by_contra hcon
      have h2 := dvd_sub_one_of_not_commute hr hp hrp.symm hCc hCr hsC hsp
        ⟨_, mem_map_of_mem f (show (⟨t, hRA ht⟩ : A) ∈ R.subgroupOf A from ht), hcon⟩
      have h3 := Nat.le_of_dvd (by have := hr.one_lt; omega) h2
      omega
    have h2 : f (⟨s, hsA⟩⁻¹ * (⟨t, hRA ht⟩ * ⟨s, hsA⟩ * ⟨t, hRA ht⟩⁻¹)) = 1 := by
      rw [map_mul, map_mul, map_mul, ← h1, map_inv, map_inv, mul_inv_cancel_right,
        inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff (N := (S ⊓ N : Subgroup G).subgroupOf A) _).mp h2
  have hRS : ∀ t ∈ R, ∀ x ∈ S, t * x * t⁻¹ ∈ S := by
    intro t ht x hx
    obtain ⟨i, hi⟩ := exists_zpow_mem hp h.index h.not_mem x
    have h1 : x * (s ^ i)⁻¹ ∈ S ⊓ N := ⟨S.mul_mem hx (S.inv_mem (S.zpow_mem h.mem i)), hi⟩
    have h2 : t * s * t⁻¹ ∈ S := by
      have := S.mul_mem h.mem (hsR t ht).1
      rwa [mul_inv_cancel_left] at this
    have h3 := S.mul_mem (hRP t ht _ h1).1 (S.zpow_mem h2 i)
    rwa [conj_zpow, show t * (x * (s ^ i)⁻¹) * t⁻¹ * (t * s ^ i * t⁻¹) = t * x * t⁻¹ by group]
      at h3
  -- no nontrivial element of `S ⊓ N` commutes with `R`
  have hnofix : ∀ z ∈ S ⊓ N, (∀ t ∈ R, t * z = z * t) → z = 1 := by
    intro z hz hzR
    by_contra hz1
    obtain ⟨t, ht, c, hc, htc⟩ := hne
    apply htc
    obtain ⟨k, hk⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem hR.isPGroup ht)
    exact commute_of_fixed hp hPc hPp (hRP t ht) hz hz1 (hzR t ht) (m := r ^ k)
      (fun h1 => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h1)).symm)
      (fun c _ => by rw [hk, one_mul, mul_one]) c hc
  -- a fixed point of `R` in the coset of `s`
  obtain ⟨τ, hτS, hτN, hτR⟩ : ∃ τ ∈ S, s⁻¹ * τ ∈ N ∧ ∀ t ∈ R, t * τ = τ * t := by
    let Ω := {y : G // y ∈ S ∧ s⁻¹ * y ∈ N}
    let _ : MulAction R Ω :=
      { smul := fun t y => ⟨t * y * (t : G)⁻¹, hRS t t.2 y y.2.1, by
          have h1 := N.mul_mem y.2.2 (h.comm_mem y t)
          rwa [show s⁻¹ * (y : G) * ((y : G)⁻¹ * (t * y * (t : G)⁻¹)) =
            s⁻¹ * (t * y * (t : G)⁻¹) by group] at h1⟩
        one_smul := fun y => Subtype.ext (by
          change ((1 : R) : G) * y * ((1 : R) : G)⁻¹ = y
          simp)
        mul_smul := fun t t' y => Subtype.ext (by
          change ((t * t' : R) : G) * y * ((t * t' : R) : G)⁻¹ =
            t * (t' * y * (t' : G)⁻¹) * (t : G)⁻¹
          simp only [Subgroup.coe_mul]
          group) }
    have hcard : Nat.card Ω = Nat.card (S ⊓ N : Subgroup G) := by
      refine Nat.card_congr ((Equiv.mulLeft s⁻¹).subtypeEquiv fun y => ?_)
      simp only [Equiv.coe_mulLeft, mem_inf]
      refine and_congr_left fun _ => ⟨S.mul_mem (S.inv_mem h.mem), fun h1 => ?_⟩
      have := S.mul_mem h.mem h1
      rwa [mul_inv_cancel_left] at this
    have hr1 : ¬ r ∣ Nat.card Ω := by
      rw [hcard]
      obtain ⟨b, hb⟩ := hPp.exists_card_eq
      rw [hb]
      exact fun h1 => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1))
    obtain ⟨τ, hτ⟩ := hR.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card Ω hr1
    exact ⟨τ, τ.2.1, τ.2.2, fun t ht =>
      mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hτ ⟨t, ht⟩))⟩
  have hτp : τ ^ p = 1 := by
    have hN := h.normal
    exact hnofix _ ⟨S.pow_mem hτS p, pow_mem_of_index h.index τ⟩
      fun t ht => ((show Commute t τ from hτR t ht).pow_right p).eq
  -- move `X` into `R`
  obtain ⟨g, hgN, hg⟩ := hRN.exists_conj_le hr hXN hX
  by_cases hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x
  · refine ⟨conjBy g X, hg.trans hR.le, ?_, card_conjBy g X⟩
    set W := conjBy g X with hW
    have huW : ∀ w ∈ W, w * (g * s * g⁻¹) = (g * s * g⁻¹) * w := commute_conjBy hXs g
    have hτs : τ⁻¹ * s ∈ N := by
      have := N.inv_mem hτN
      rwa [mul_inv_rev, inv_inv] at this
    by_cases hWP : ∀ w ∈ W, ∀ c ∈ S ⊓ N, w * c = c * w
    · exact fun w hw => h.commute_of_commute (hWP w hw) hτS hτs (hτR w (hg hw))
    -- otherwise `p` does not divide the order of the centraliser of `W` in `N`
    have hcent : ∀ x ∈ N, x ^ p = 1 → (∀ w ∈ W, w * x = x * w) → x = 1 := by
      intro x hxN hxp hxW
      by_contra hx1
      apply hWP
      have h1 : IsPGroup p (zpowers x) := isPGroup_zpowers_iff.mpr ⟨1, by rwa [pow_one]⟩
      obtain ⟨k, hkN, hk⟩ := h.sylN.exists_conj_le hp (zpowers_le.mpr hxN) h1
      have hz := conjBy_le_iff.mp hk x (mem_zpowers x)
      obtain ⟨z, hzdef⟩ : ∃ z, z = k * x * k⁻¹ := ⟨_, rfl⟩
      rw [← hzdef] at hz
      have hz1 : z ≠ 1 := by
        rw [hzdef, Ne, conj_eq_one_iff]
        exact hx1
      let A := N ⊓ normalizer (zpowers z : Set G)
      have hRA : R ≤ A := fun t ht => ⟨h.le (hR.le ht), mem_normalizer_iff_forall.mpr
        (conj_mem_of_le_cyclic hPc (zpowers_le.mpr hz) (hRP t ht))⟩
      have hWk : ∀ w ∈ conjBy k W, w * z = z * w := by
        rw [hzdef]
        exact commute_conjBy hxW k
      have hWN : W ≤ N := hg.trans (hR.le.trans h.le)
      have hWA : conjBy k W ≤ A := by
        intro w hw
        refine ⟨?_, ?_⟩
        · obtain ⟨v, hv, rfl⟩ := hw
          exact h.normal.conj_mem v (hWN hv) k
        · refine mem_normalizer_iff_forall.mpr ?_
          rintro _ ⟨i, rfl⟩
          refine ⟨i, ?_⟩
          change z ^ i = w * z ^ i * w⁻¹
          rw [((show Commute w z from hWk w hw).zpow_right i).eq, mul_inv_cancel_right]
      have hWr : IsPGroup r W := isPGroup_conjBy g hX
      obtain ⟨a, haA, ha⟩ :=
        (hRN.mono hRA inf_le_left).exists_conj_le hr hWA (isPGroup_conjBy k hWr)
      have hWeq : W ≤ conjBy a (conjBy k W) :=
        le_of_card_dvd hRc hg ha (dvd_of_eq ((card_conjBy a _).trans (card_conjBy k W)).symm)
      intro w hw
      -- `w` commutes with `z`
      have hwz : w * z = z * w := by
        have h2 := hWeq hw
        rw [mem_conjBy] at h2
        obtain ⟨i, hi⟩ := (mem_normalizer_iff.mp (inv_mem haA.2) z).mp (mem_zpowers z)
        have hi' : z ^ i = a⁻¹ * z * a := by simpa using hi
        have h3 : (a⁻¹ * w * a) * (a⁻¹ * z * a) = (a⁻¹ * z * a) * (a⁻¹ * w * a) := by
          rw [← hi']
          exact ((show Commute _ z from hWk _ h2).zpow_right i).eq
        have h4 := congrArg (fun y => a * y * a⁻¹) h3
        rwa [show a * (a⁻¹ * w * a * (a⁻¹ * z * a)) * a⁻¹ = w * z by group,
          show a * (a⁻¹ * z * a * (a⁻¹ * w * a)) * a⁻¹ = z * w by group] at h4
      obtain ⟨j, hj⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem hWr hw)
      exact commute_of_fixed hp hPc hPp (hRP w (hg hw)) hz hz1 hwz (m := r ^ j)
        (fun h1 => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h1)).symm)
        (fun c _ => by rw [hj, one_mul, mul_one])
    -- so `⟨τ⟩` is a Sylow subgroup of the centraliser of `W`
    let C := centralizer (W : Set G)
    have hCmem {x : G} : x ∈ C ↔ ∀ w ∈ W, w * x = x * w := mem_centralizer_iff
    have hτC : τ ∈ C := hCmem.mpr fun w hw => hτR w (hg hw)
    have huC : g * s * g⁻¹ ∈ C := hCmem.mpr huW
    obtain ⟨T, hT, hτT⟩ := IsSyl.exists_ge hp (zpowers_le.mpr hτC)
      (isPGroup_zpowers_of_mem h.isPGroup hτS)
    have hTN : ∀ x ∈ T, x ∈ N → x = 1 := by
      intro x hxT hxN
      by_contra hx1
      obtain ⟨i, hi⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem hT.isPGroup hxT)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hi)
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact hx1 (orderOf_eq_one_iff.mp (by simpa using hj))
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have h2 : x ^ p ^ l = 1 := by
        refine hcent _ (N.pow_mem hxN _) ?_ (hCmem.mp (C.pow_mem (hT.le hxT) _))
        rw [← pow_mul, ← pow_succ, ← hj, pow_orderOf_eq_one]
      have h3 := orderOf_dvd_of_pow_eq_one h2
      rw [hj] at h3
      have h4 := Nat.le_of_dvd (pow_pos hp.pos _) h3
      exact absurd h4 (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self l)))
    obtain ⟨c, hcC, hc⟩ := hT.exists_conj_le hp (zpowers_le.mpr huC)
      (isPGroup_zpowers_iff.mpr ⟨1, by
        rw [pow_one, conj_pow, h.pow, mul_one, mul_inv_cancel]⟩)
    have hv := conjBy_le_iff.mp hc _ (mem_zpowers (g * s * g⁻¹))
    have hvτ : (c * g) * s * (c * g)⁻¹ = τ := by
      have hv' : (c * g) * s * (c * g)⁻¹ ∈ T := by
        rwa [show c * (g * s * g⁻¹) * c⁻¹ = (c * g) * s * (c * g)⁻¹ by group] at hv
      have h1 : τ⁻¹ * ((c * g) * s * (c * g)⁻¹) = 1 := by
        refine hTN _ (T.mul_mem (T.inv_mem (hτT (mem_zpowers τ))) hv') ?_
        have h2 := N.mul_mem hτs (h.comm_mem s (c * g))
        rwa [show τ⁻¹ * s * (s⁻¹ * ((c * g) * s * (c * g)⁻¹)) =
          τ⁻¹ * ((c * g) * s * (c * g)⁻¹) by group] at h2
      exact (inv_mul_eq_one.mp h1).symm
    obtain ⟨n, hn, hns⟩ := h.fusion_abelian hSc (g := c * g) (hvτ ▸ hτS)
    rw [hvτ] at hns
    -- `R` centralises `s`
    intro w hw
    have hwR := hg hw
    have hwn : w ∈ normalizer (S : Set G) := mem_normalizer_iff_forall.mpr (hRS w hwR)
    have hδ : ∀ x ∈ S, (w⁻¹ * (n⁻¹ * w * n)) * x = x * (w⁻¹ * (n⁻¹ * w * n)) := by
      refine commute_of_normalizer hp h.index h.isPGroup h.not_dvd hSc
        (mul_mem (inv_mem hwn) (mul_mem (mul_mem (inv_mem hn) hwn) hn)) fun c hc => ?_
      obtain ⟨⟨q, hq⟩, hgen⟩ := hPc.exists_generator
      have hpow (v : G) (hv : v ∈ normalizer (S : Set G)) :
          ∃ k : ℤ, ∀ x ∈ S ⊓ N, v * x * v⁻¹ = x ^ k := by
        obtain ⟨k, hk⟩ := hgen ⟨_, h.conj_mem_inter hv q hq⟩
        have hk' : q ^ k = v * q * v⁻¹ := congrArg Subtype.val hk
        refine ⟨k, fun x hx => ?_⟩
        obtain ⟨j, hj⟩ := hgen ⟨x, hx⟩
        have hj' : q ^ j = x := congrArg Subtype.val hj
        rw [← hj', ← conj_zpow, ← hk', ← zpow_mul, ← zpow_mul, mul_comm]
      obtain ⟨k, hk⟩ := hpow w hwn
      obtain ⟨l, hl⟩ := hpow n hn
      -- compare `n⁻¹ w n` and `w` on `c`
      have h1 : n * (w * c * w⁻¹) * n⁻¹ = w * (n * c * n⁻¹) * w⁻¹ := by
        rw [hk c hc, hl c hc, ← conj_zpow, ← conj_zpow, hk c hc, hl c hc, ← zpow_mul,
          ← zpow_mul, mul_comm]
      have h2 := congrArg (fun y => w⁻¹ * (n⁻¹ * y * n) * w * (w⁻¹ * (n⁻¹ * w * n))) h1
      rw [show w⁻¹ * (n⁻¹ * (n * (w * c * w⁻¹) * n⁻¹) * n) * w * (w⁻¹ * (n⁻¹ * w * n)) =
          c * (w⁻¹ * (n⁻¹ * w * n)) by group,
        show w⁻¹ * (n⁻¹ * (w * (n * c * n⁻¹) * w⁻¹) * n) * w * (w⁻¹ * (n⁻¹ * w * n)) =
          w⁻¹ * (n⁻¹ * w * n) * c by group] at h2
      exact h2.symm
    have h1 : (n⁻¹ * w * n) * s = s * (n⁻¹ * w * n) := by
      have h2 := hτR w hwR
      rw [hns] at h2
      have h3 := congrArg (fun y => n⁻¹ * y * n) h2
      rwa [show n⁻¹ * (w * (n * s * n⁻¹)) * n = (n⁻¹ * w * n) * s by group,
        show n⁻¹ * (n * s * n⁻¹ * w) * n = s * (n⁻¹ * w * n) by group] at h3
    have h2 := hδ s h.mem
    have h3 : w * s * (w⁻¹ * (n⁻¹ * w * n)) = s * w * (w⁻¹ * (n⁻¹ * w * n)) := by
      rw [mul_assoc, ← h2, ← mul_assoc, mul_inv_cancel_left, h1, mul_assoc s w,
        mul_inv_cancel_left]
    exact mul_right_cancel h3
  · -- `S` is not abelian: `τ` is conjugate to `s` in `S`
    have hne' := h.exists_not_commute hSc
    have hu : τ * s⁻¹ ∈ S ⊓ N := by
      refine ⟨S.mul_mem hτS (S.inv_mem h.mem), ?_⟩
      have h3 := h.normal.conj_mem _ hτN s
      rwa [mul_inv_cancel_left] at h3
    obtain ⟨t, ht, hts⟩ := exists_conj_of_odd hp hodd hPc hPp hsP h.pow hne' hu hτp
    refine ⟨conjBy (t⁻¹ * g) X, ?_, ?_, card_conjBy _ _⟩
    · rw [conjBy_mul, conjBy_le_iff]
      intro x hx
      exact h.invariant _ (S.inv_mem ht.1) _ (hR.le (hg hx))
    · have h1 := commute_conjBy (A := conjBy g X) (fun w hw => hτR w (hg hw)) t⁻¹
      rwa [← conjBy_mul, ← hts, show t⁻¹ * (t * s * t⁻¹) * t⁻¹⁻¹ = s by group] at h1

end

/-- Let $S$ normalize an $r$-subgroup $R$ ($r \ne p$) that is Sylow in both $H$ and $N$. Then
every $r$-subgroup of $N$ centralizing $s$ has the order of a subgroup of $H$ centralizing $s$. -/
private theorem exists_part_of_normalizes {G : Type} [Group G] [Finite G] {p : ℕ}
    {N S H : Subgroup G} {s : G}
    (h : Setup p N S H s) {r : ℕ} (hr : r.Prime) (hrp : r ≠ p) {R X : Subgroup G}
    (hR : IsSyl r R H) (hRN : IsSyl r R N) (hSR : ∀ x ∈ S, ∀ t ∈ R, x * t * x⁻¹ ∈ R)
    (hXN : X ≤ N) (hXs : ∀ x ∈ X, x * s = s * x) (hX : IsPGroup r X) :
    ∃ Y : Subgroup G, Y ≤ H ∧ (∀ y ∈ Y, y * s = s * y) ∧ Nat.card Y = Nat.card X := by
  have hp := h.prime
  have hN := h.normal
  have hRc : IsCyclic R := hR.isCyclic hr h.isZGroup
  obtain ⟨g, hgN, hg⟩ := hRN.exists_conj_le hr hXN hX
  refine ⟨conjBy g X, hg.trans hR.le, ?_, card_conjBy g X⟩
  set W := conjBy g X with hW
  have huW : ∀ w ∈ W, w * (g * s * g⁻¹) = (g * s * g⁻¹) * w := commute_conjBy hXs g
  -- a conjugate of `s` in `S` centralising `W`
  let A := normalizer (W : Set G)
  have hSA : S ≤ A := fun x hx =>
    mem_normalizer_iff_forall.mpr (conj_mem_of_le_cyclic hRc hg (hSR x hx))
  have hsylA : IsSyl p S A :=
    ⟨hSA, h.isPGroup, fun h1 => h.not_dvd (h1.trans (relIndex_dvd_index_of_le hSA))⟩
  have huA : zpowers (g * s * g⁻¹) ≤ A := by
    rw [zpowers_le]
    refine mem_normalizer_iff_forall.mpr fun w hw => ?_
    rw [← huW w hw, mul_inv_cancel_right]
    exact hw
  obtain ⟨a, haA, ha⟩ := hsylA.exists_conj_le hp huA (isPGroup_zpowers_iff.mpr ⟨1, by
    rw [pow_one, conj_pow, h.pow, mul_one, mul_inv_cancel]⟩)
  have hu₁ := conjBy_le_iff.mp ha _ (mem_zpowers (g * s * g⁻¹))
  obtain ⟨u, hu⟩ : ∃ u, u = (a * g) * s * (a * g)⁻¹ := ⟨_, rfl⟩
  have huS : u ∈ S := by
    rwa [show a * (g * s * g⁻¹) * a⁻¹ = (a * g) * s * (a * g)⁻¹ by group, ← hu] at hu₁
  have huW' : ∀ w ∈ W, w * u = u * w := by
    intro w hw
    have h1 : a⁻¹ * w * a ∈ W := by
      have := (mem_normalizer_iff.mp (inv_mem haA) w).mp hw
      rwa [inv_inv] at this
    have h2 := congrArg (fun z => a * z * a⁻¹) (huW _ h1)
    rwa [show a * (a⁻¹ * w * a * (g * s * g⁻¹)) * a⁻¹ = w * ((a * g) * s * (a * g)⁻¹) by group,
      show a * (g * s * g⁻¹ * (a⁻¹ * w * a)) * a⁻¹ = ((a * g) * s * (a * g)⁻¹) * w by group,
      ← hu] at h2
  by_cases hSc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x
  · intro w hw
    by_cases hw1 : w = 1
    · rw [hw1, one_mul, mul_one]
    have hup : u ^ p = 1 := by rw [hu, conj_pow, h.pow, mul_one, mul_inv_cancel]
    have hus : u⁻¹ * s ∈ N := by
      have h1 := N.inv_mem (h.comm_mem s (a * g))
      rwa [← hu, mul_inv_rev, inv_inv] at h1
    have huN : u ∉ N := by
      intro h1
      apply h.not_mem
      have := N.mul_mem h1 hus
      rwa [mul_inv_cancel_left] at this
    have hPc := h.isCyclic
    by_cases hfix : ∃ z ∈ S ⊓ N, z ≠ 1 ∧ z * w = w * z
    · obtain ⟨z, hz, hz1, hzw⟩ := hfix
      -- `u⁻¹ s` has order dividing `p`, so it is a power of `z`
      have h1 : (u⁻¹ * s) ^ p = 1 := by
        rw [(show Commute u⁻¹ s from hSc _ (S.inv_mem huS) _ h.mem).mul_pow, h.pow, inv_pow, hup]
        simp
      have h2 : zpowers (u⁻¹ * s) ≤ zpowers z := by
        refine le_of_card_dvd hPc
          (zpowers_le.mpr ⟨S.mul_mem (S.inv_mem huS) h.mem, hus⟩) (zpowers_le.mpr hz) ?_
        rw [Nat.card_zpowers, Nat.card_zpowers]
        refine (orderOf_dvd_of_pow_eq_one h1).trans ?_
        obtain ⟨i, hi⟩ := isPGroup_zpowers_iff.mp (isPGroup_zpowers_of_mem h.isPGroup hz.1)
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hi)
        rw [hj]
        refine dvd_pow_self p ?_
        rintro rfl
        exact hz1 (orderOf_eq_one_iff.mp (by simpa using hj))
      obtain ⟨i, hi⟩ := h2 (mem_zpowers _)
      have hi' : z ^ i = u⁻¹ * s := hi
      have h3 : Commute w (u * (u⁻¹ * s)) := by
        rw [← hi']
        exact Commute.mul_right (huW' w hw) ((show Commute w z from hzw.symm).zpow_right i)
      rw [mul_inv_cancel_left] at h3
      exact h3.eq
    · push Not at hfix
      have hPw : ∀ z ∈ S ⊓ N, z * w = w * z → z = 1 := fun z hz hzw => by
        by_contra hz1
        exact hfix z hz hz1 hzw
      have hsu : s = u := by
        by_cases hP1 : ∃ z ∈ S ⊓ N, z ≠ 1
        · have hRi : ¬ r ∣ R.index := by
            rw [← relIndex_mul_index hRN.le, h.index]
            intro h1
            rcases (Nat.Prime.dvd_mul hr).mp h1 with h2 | h2
            · exact hRN.not_dvd h2
            · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp h2)
          have hkey := normalizer_fixes hp hr hrp.symm N h.index S R h.isPGroup h.not_dvd hSc hPc
            hP1
            hR.isPGroup hRc hRi hRN.le hSR (hg hw) hw1 huS huN (huW' w hw).symm hPw
          obtain ⟨n, hn, hns⟩ := h.fusion_abelian hSc (g := a * g) (hu ▸ huS)
          rw [← hu] at hns
          have h1 := hkey n⁻¹ (inv_mem hn)
          rw [hns, inv_inv, show n⁻¹ * (n * s * n⁻¹) * n = s by group] at h1
          rw [hns]
          exact h1
        · push Not at hP1
          have h1 := hP1 _ ⟨S.mul_mem (S.inv_mem huS) h.mem, hus⟩
          exact (inv_mul_eq_one.mp h1).symm
      rw [hsu]
      exact huW' w hw
  · obtain ⟨t, ht, hts⟩ := h.exists_conj_of_not_comm hSc (g := a * g) (hu ▸ huS)
    rw [← hu] at hts
    intro w hw
    have h1 := huW' _ ((mem_normalizer_iff.mp (hSA ht) w).mp hw)
    rw [← hts] at h1
    have h2 := congrArg (fun z => t⁻¹ * z * t) h1
    rwa [show t⁻¹ * (t * w * t⁻¹ * (t * s * t⁻¹)) * t = w * s by group,
      show t⁻¹ * (t * s * t⁻¹ * (t * w * t⁻¹)) * t = s * w by group] at h2

end Setup

end

/-! ### The centraliser of an element outside the normal subgroup -/

section

open Subgroup

/-- Any two Hall $\pi$-subgroups of $N$ with cyclic Sylow subgroups are conjugate in $N$. -/
private theorem hallIn_conj {G : Type} [Group G] [Finite G] {π : Set ℕ} {N H₁ H₂ : Subgroup G}
    (hZ₁ : IsZGroup H₁) (hZ₂ : IsZGroup H₂) (h₁ : HallIn π H₁ N) (h₂ : HallIn π H₂ N) :
    ∃ g ∈ N, conjBy g H₁ = H₂ := by
  have key (H : Subgroup G) (hZ : IsZGroup H) (h : HallIn π H N) :
      IsZGroup (H.subgroupOf N) ∧ HallIn π (H.subgroupOf N) ⊤ := by
    refine ⟨IsZGroup.of_injective (f := (subgroupOfEquivOfLe h.le).toMonoidHom)
      (MulEquiv.injective _), le_top, fun q hq hd => h.mem q hq ?_, fun q hq hd => ?_⟩
    · rwa [Nat.card_congr (subgroupOfEquivOfLe h.le).toEquiv] at hd
    · rw [relIndex_top_right] at hd
      exact h.not_mem q hq hd
  obtain ⟨a₁, b₁⟩ := key H₁ hZ₁ h₁
  obtain ⟨a₂, b₂⟩ := key H₂ hZ₂ h₂
  obtain ⟨g, hg⟩ := hall_conj _ N rfl _ _ a₁ a₂ b₁ b₂
  refine ⟨g, g.2, conjBy_eq_of_le (conjBy_le_iff.mpr fun x hx => ?_)
    (Nat.le_of_dvd Nat.card_pos (h₂.card_dvd h₁))⟩
  exact conjBy_le_iff.mp hg.le ⟨x, h₁.le hx⟩ hx

/-- Let $N$ be a normal subgroup of prime index $p \in \pi$, and let $s \notin N$ satisfy $s^p = 1$.
If $N$ has a Hall $\pi$-subgroup with cyclic Sylow subgroups, then the centralizer of $s$ in $N$ has
a Hall $\pi$-subgroup. -/
private theorem exists_hallIn_centralizer {G : Type} [Group G] [Finite G] {π : Set ℕ} {p : ℕ}
    (hp : p.Prime) (hpπ : p ∈ π) {N : Subgroup G} [hNn : N.Normal] (hN : N.index = p) {s : G}
    (hs : s ^ p = 1) (hsN : s ∉ N) {H₀ : Subgroup G} (hH₀ : HallIn π H₀ N)
    (hZ₀ : IsZGroup H₀) : ∃ K, HallIn π K (N ⊓ centralizer {s}) := by
  have hpF : Fact p.Prime := ⟨hp⟩
  have hsp : IsPGroup p (zpowers s) := isPGroup_zpowers_iff.mpr ⟨1, by rwa [pow_one]⟩
  -- an invariant Hall subgroup
  obtain ⟨H, hH, hZ, hsH⟩ : ∃ H, HallIn π H N ∧ IsZGroup H ∧
      ∀ x ∈ zpowers s, ∀ h ∈ H, x * h * x⁻¹ ∈ H := by
    obtain ⟨g, hg, hinv⟩ := exists_invariant_conj hp (S := zpowers s) (H := N) (K := H₀) (J := H₀)
      hsp (fun x _ h hh => hNn.conj_mem h hh x)
      (fun x _ => by
        obtain ⟨g, hg, hgx⟩ := hallIn_conj hZ₀ (isZGroup_conjBy hZ₀ x) hH₀
          (hH₀.conj (g := x) fun h hh => hNn.conj_mem h hh x)
        exact ⟨g, hg, hgx.symm⟩)
      (fun j hj => conjBy_eq_self_of_mem fun t ht => H₀.mul_mem (H₀.mul_mem hj ht) (H₀.inv_mem hj))
      (fun hd => hH₀.not_mem p hp hd hpπ)
    exact ⟨conjBy g H₀, hH₀.conj fun h hh => hNn.conj_mem h hh g, isZGroup_conjBy hZ₀ g,
      fun x hx => conj_mem_of_conjBy_eq (hinv x hx)⟩
  -- a Sylow `p`-subgroup of `G` containing `s` and normalising `H`
  have hUn : H ⊔ zpowers s ≤ normalizer (H : Set G) :=
    sup_le le_normalizer fun x hx => mem_normalizer_iff_forall.mpr (hsH x hx)
  obtain ⟨S, hS, hsS⟩ := IsSyl.exists_ge hp (H := H ⊔ zpowers s) le_sup_right hsp
  have hsS' : s ∈ S := hsS (mem_zpowers s)
  have hSi : ¬ p ∣ S.index := by
    rw [← relIndex_mul_index hS.le]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
    · exact hS.not_dvd h1
    -- `|G : H| = p |N : H|` and `p` divides `|H<s> : H|`
    set U := H ⊔ zpowers s
    have e1 : H.relIndex U * U.index = H.relIndex N * p := by
      rw [relIndex_mul_index le_sup_left, ← hN, relIndex_mul_index hH.le]
    have e2 : p ∣ H.relIndex U := by
      have e3 : N.relIndex U = p := by
        have e4 : N.relIndex U ∣ p := hN ▸ relIndex_dvd_index_of_normal N U
        refine ((Nat.dvd_prime hp).mp e4).resolve_left fun e5 => hsN ?_
        exact relIndex_eq_one.mp e5 (mem_sup_right (mem_zpowers s))
      have e4 := relIndex_mul_relIndex H (N ⊓ U) U (le_inf hH.le le_sup_left) inf_le_right
      rw [inf_relIndex_right, e3] at e4
      exact Dvd.intro_left _ e4
    obtain ⟨c, hc⟩ := e2
    obtain ⟨d, hd'⟩ := h1
    rw [hc, hd'] at e1
    have e5 : p * (c * d) = H.relIndex N := by
      refine Nat.eq_of_mul_eq_mul_right hp.pos ?_
      rw [← e1]
      ring
    exact hH.not_mem p hp ⟨_, e5.symm⟩ hpπ
  have hSH : ∀ x ∈ S, ∀ h ∈ H, x * h * x⁻¹ ∈ H := fun x hx =>
    mem_normalizer_iff_forall.mp (hUn (hS.le hx))
  -- `S ⊓ N` is a Sylow subgroup of `H` and of `N`
  have hPH : S ⊓ N ≤ H := by
    rintro x ⟨hxS, hxN⟩
    have h1 : x ∈ (H ⊔ zpowers s : Subgroup G) := hS.le hxS
    have h3 := coe_mul_of_left_le_normalizer_right (zpowers s) H
      fun x hx => mem_normalizer_iff_forall.mpr (hsH x hx)
    rw [sup_comm, ← SetLike.mem_coe, h3] at h1
    obtain ⟨y, hy, z, hz, rfl⟩ := h1
    have h4 : y ∈ N := by
      have := N.mul_mem hxN (N.inv_mem (hH.le hz))
      rwa [mul_inv_cancel_right] at this
    have h5 : y = 1 := by
      obtain ⟨i, rfl⟩ := hy
      by_contra h6
      have h7 : zpowers s ≤ zpowers (s ^ i) := by
        have hcs : IsCyclic (zpowers s) := inferInstance
        refine le_of_card_dvd hcs le_rfl (zpowers_le.mpr ⟨i, rfl⟩) ?_
        have hso : orderOf s = p := orderOf_eq_prime hs (fun h => hsN (h ▸ N.one_mem))
        rw [Nat.card_zpowers, Nat.card_zpowers, hso]
        have h8 : orderOf (s ^ i) ∣ p := by
          refine orderOf_dvd_of_pow_eq_one ?_
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hs, one_zpow]
        rcases (Nat.dvd_prime hp).mp h8 with h9 | h9
        · exact absurd (orderOf_eq_one_iff.mp h9) h6
        · rw [h9]
      exact hsN ((zpowers_le.mpr h4) (h7 (mem_zpowers s)))
    simpa [h5] using hz
  have hPp : IsPGroup p (S ⊓ N : Subgroup G) := hS.isPGroup.to_le inf_le_left
  have hsylN : IsSyl p (S ⊓ N) N := by
    refine ⟨inf_le_right, hPp, fun hd => hSi ?_⟩
    have e1 := relIndex_mul_card N S
    have e2 : N.relIndex S = p := by
      have e4 : N.relIndex S ∣ p := hN ▸ relIndex_dvd_index_of_normal N S
      exact ((Nat.dvd_prime hp).mp e4).resolve_left fun e5 => hsN (relIndex_eq_one.mp e5 hsS')
    have e3 := relIndex_mul_card (S ⊓ N) N
    rw [inf_eq_left.mpr (inf_le_right : S ⊓ N ≤ N)] at e3
    have e4 := N.card_mul_index
    have e5 := S.card_mul_index
    rw [e2, inf_comm] at e1
    rw [hN, ← e3] at e4
    rw [← e1, ← e4] at e5
    have e6 : S.index = (S ⊓ N).relIndex N := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos
        (Nat.card_pos (α := (S ⊓ N : Subgroup G)))) ?_
      rw [e5]
      ring
    rwa [e6]
  have hsylH : IsSyl p (S ⊓ N) H := hsylN.mono hPH hH.le
  have hset : Setup p N S H s :=
    ⟨hp, hNn, hN, hS.isPGroup, hSi, hSH, hH.le, hZ, hsylH, hsylN, hsS', hsN, hs⟩
  -- the parts of the centraliser
  have hpart (r : ℕ) (hr : r.Prime) (hrπ : r ∈ π) (X : Subgroup G) (hXN : X ≤ N)
      (hXs : ∀ x ∈ X, x * s = s * x) (hX : IsPGroup r X) :
      ∃ Y : Subgroup G, Y ≤ H ∧ (∀ y ∈ Y, y * s = s * y) ∧ Nat.card Y = Nat.card X := by
    by_cases hrp : r = p
    · subst hrp
      exact hset.exists_part_self hXN hXs hX
    rcases dichotomy (r := r) hp hr hS.isPGroup hZ hSH with ⟨R, hR, hSR⟩ |
      ⟨P, R, hP, hR, hPH', hne, hSL⟩
    · exact hset.exists_part_of_normalizes hr hrp hR (hH.isSyl hr hrπ hR) hSR hXN hXs hX
    · exact hset.exists_part_of_not_commute hr hrp hP hR (hH.isSyl hr hrπ hR) hPH' hne hSL hXN
        hXs hX
  -- conclusion
  refine ⟨H ⊓ centralizer {s}, inf_le_inf_right _ hH.le,
    fun q hq hd => hH.mem q hq (hd.trans (card_dvd_of_le inf_le_left)), fun r hr hd hrπ => ?_⟩
  obtain ⟨X, hX⟩ := exists_isSyl hr (N ⊓ centralizer {s})
  obtain ⟨Y, hYH, hYs, hYX⟩ := hpart r hr hrπ X (hX.le.trans inf_le_left)
    (fun x hx => mem_centralizer_singleton_iff.mp (hX.le hx).2) hX.isPGroup
  have hYK : Y ≤ H ⊓ centralizer {s} :=
    le_inf hYH fun y hy => mem_centralizer_singleton_iff.mpr (hYs y hy)
  apply hX.not_dvd
  have e1 := relIndex_mul_card (H ⊓ centralizer {s}) (N ⊓ centralizer {s})
  rw [inf_eq_left.mpr (inf_le_inf_right _ hH.le)] at e1
  have e2 := relIndex_mul_card X (N ⊓ centralizer {s})
  rw [inf_eq_left.mpr hX.le] at e2
  obtain ⟨c, hc⟩ := card_dvd_of_le hYK
  rw [hc, hYX, ← e2] at e1
  have e3 : X.relIndex (N ⊓ centralizer {s}) =
      (H ⊓ centralizer {s}).relIndex (N ⊓ centralizer {s}) * c := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := X)) ?_
    rw [← e1]
    ring
  rw [e3]
  exact hd.mul_right c

end

/-! ### The main theorem -/

section

open Subgroup MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted

/-- **The centralizer as a centralizer in the semidirect product.** The statement of
`automorphismCentralizerHasHallSubgroup` for one group, one set and one automorphism, obtained from
`exists_hallIn_centralizer` in $G \rtimes \langle\sigma\rangle$. -/
private theorem exists_isHallPiSubgroup_eqLocus (G : Type) [Group G] [Finite G] (π : Set ℕ) (p : ℕ)
    (σ : MulAut G)
    (hp : p.Prime) (hpπ : p ∈ π) (hσ : orderOf σ = p)
    (h : ∃ H : Subgroup G, IsHallPiSubgroup π H ∧
      ∀ q : ℕ, q.Prime → ∀ Q : Sylow q H, IsCyclic Q) :
    ∃ K : Subgroup ((σ : G →* G).eqLocus (MonoidHom.id G)), IsHallPiSubgroup π K := by
  obtain ⟨H, ⟨hH₁, hH₂⟩, hZ⟩ := h
  have hZ' : IsZGroup H := ⟨fun q hq Q => hZ q hq Q⟩
  let A := zpowers σ
  have hAcard : Nat.card A = p := by rw [Nat.card_zpowers, hσ]
  have hAfin : Finite A := Nat.finite_of_card_ne_zero (hAcard ▸ hp.ne_zero)
  let Γ := G ⋊[A.subtype] A
  have hΓ : Finite Γ := Finite.of_equiv _ (SemidirectProduct.equivProd (φ := A.subtype)).symm
  let ι : G →* Γ := SemidirectProduct.inl
  have hι : Function.Injective ι := SemidirectProduct.inl_injective
  have hNr : ι.range = (SemidirectProduct.rightHom (φ := A.subtype)).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have hNn : ι.range.Normal := by
    rw [hNr]
    infer_instance
  have hNi : ι.range.index = p := by
    rw [hNr, index_ker, MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective,
      card_top, hAcard]
  let σ' : A := ⟨σ, mem_zpowers σ⟩
  let s : Γ := SemidirectProduct.inr σ'
  have hs : s ^ p = 1 := by
    rw [← map_pow, show σ' ^ p = 1 from Subtype.ext (by
      rw [← hσ]
      exact pow_orderOf_eq_one σ), map_one]
  have hsN : s ∉ ι.range := by
    rw [hNr, MonoidHom.mem_ker, SemidirectProduct.rightHom_inr]
    intro h1
    have h2 : σ = 1 := congrArg Subtype.val h1
    rw [h2, orderOf_one] at hσ
    exact hp.one_lt.ne hσ
  have hcs (g : G) : ι g * s = s * ι g ↔ σ g = g := by
    have h1 : ι (σ g) = s * ι g * s⁻¹ :=
      (SemidirectProduct.inl_aut (φ := A.subtype) σ' g).trans (by rw [map_inv])
    rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← h1]
    exact hι.eq_iff
  have hH' : HallIn π (H.map ι) ι.range := by
    refine ⟨map_le_range ι H, fun q hq hd => hH₁ q hq ?_, fun q hq hd => hH₂ q hq ?_⟩
    · rwa [← Nat.card_congr (H.equivMapOfInjective ι hι).toEquiv] at hd
    · have h1 := index_comap (H.map ι) ι
      rw [comap_map_eq_self_of_injective hι] at h1
      rwa [h1]
  have hZH : IsZGroup (H.map ι) :=
    IsZGroup.of_injective (f := (H.equivMapOfInjective ι hι).symm.toMonoidHom)
      (MulEquiv.injective _)
  obtain ⟨K, hK⟩ := exists_hallIn_centralizer hp hpπ hNi hs hsN hH' hZH
  let F := (σ : G →* G).eqLocus (MonoidHom.id G)
  let f : F →* Γ := ι.comp F.subtype
  have hf : Function.Injective f := hι.comp F.subtype_injective
  have hfr : f.range = ι.range ⊓ centralizer {s} := by
    ext x
    rw [mem_inf, mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g, rfl⟩, (hcs g).mpr g.2⟩
    · rintro ⟨⟨g, rfl⟩, h1⟩
      exact ⟨⟨g, (hcs g).mp h1⟩, rfl⟩
  have hKf : (K.comap f).map f = K := map_comap_eq_self (hfr ▸ hK.le)
  refine ⟨K.comap f, fun q hq hd => hK.mem q hq ?_, fun q hq hd => hK.not_mem q hq ?_⟩
  · rw [← hKf]
    rwa [← Nat.card_congr ((K.comap f).equivMapOfInjective f hf).toEquiv]
  · rwa [index_comap, hfr] at hd

end

public section

/--
Resolved true, modulo the classification of finite simple groups: the Kourovka Archive answers 3.61
"Yes, it does, mod CFSG", citing Mazurov, whose paper answers Shemetkov's question on normalizers of
soluble `π`-subgroups in a normal subgroup with a Hall `π`-subgroup with cyclic Sylow subgroups; if
a finite group `G` has a Hall `π`-subgroup with cyclic Sylow subgroups and `σ` is an automorphism of
`G` of prime order `p ∈ π`, then `C_G(σ)` has a Hall `π`-subgroup. Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.61 (L. A. Shemetkov); resolution:
V. D. Mazurov, A question of L. A. Shemetkov, Algebra and Logic 31 (1992), no. 6, 360-366, main
result (N. T. Vorob'ev's zbMATH review, Zbl 0819.20021: modulo CFSG, if a normal subgroup `K` of a
finite group has a Hall `π`-subgroup with cyclic Sylow subgroups and the quotient is a `D_π`-group,
then `N_K(M)` has a Hall `π`-subgroup for every soluble `π`-subgroup `M`); Kourovka Archive of
Solved Problems, Problem 3.61: Yes, it does, mod CFSG, https://doi.org/10.1007/BF02261729.
-/
theorem automorphismCentralizerHasHallSubgroup_holds :
    automorphismCentralizerHasHallSubgroup :=
  fun G _ _ π p σ => exists_isHallPiSubgroup_eqLocus G π p σ

end

end MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61Wanted
