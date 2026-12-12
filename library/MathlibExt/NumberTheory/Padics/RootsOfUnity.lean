/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import MathlibExt.RingTheory.LocalRing.PrincipalUnits

import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import MathlibExt.RingTheory.LocalRing.PrincipalUnitTorsion
import MathlibExt.RingTheory.RootsOfUnityCongruentOne

/-!
# Roots of unity in $\mathbb{Q}_p$ and the units of $\mathbb{Z}_p$

This file determines the roots of unity of $\mathbb{Q}_p$ and splits the unit group of
$\mathbb{Z}_p$ along them, following K. Conrad's notes on Hensel's lemma.

* `PadicInt.existsUnique_pow_eq_self_and_toZMod_eq`: every residue class modulo $p$ contains
  exactly one root of $X^p - X$ in $\mathbb{Z}_p$.
* `PadicInt.card_rootsOfUnity`: $\mathbb{Z}_p$ has exactly $p - 1$ roots of unity of order
  dividing $p - 1$.
* `Padic.isOfFinOrder_iff_pow_sub_one_eq_one`: for odd $p$, the roots of unity of
  $\mathbb{Q}_p$ are the $(p-1)$-th roots of unity.
* `Padic.isOfFinOrder_iff_eq_one_or_eq_neg_one`: the roots of unity of $\mathbb{Q}_2$ are
  $\pm 1$.
* `PadicInt.rootsOfUnityProdPrincipalUnitsMulEquivUnits`: the multiplication map
  $\mu_{p-1} \times (1 + p\mathbb{Z}_p) \to \mathbb{Z}_p^\times$ is a group isomorphism.
* `PadicInt.rootsOfUnityTwoProdPrincipalUnitsMulEquivUnits`: the multiplication map
  $\{\pm 1\} \times (1 + 4\mathbb{Z}_2) \to \mathbb{Z}_2^\times$ is a group isomorphism.

The proofs rest on two facts. Hensel's lemma (`hensels_lemma`) lifts the roots of $X^p - X$
modulo $p$ uniquely. The group $1 + p\mathbb{Z}_p$ for odd $p$, and $1 + 4\mathbb{Z}_2$, has no
torsion; this comes from `IsLocalRing.eq_one_of_pow_eq_one_of_sub_one_mem_maximalIdeal` (orders
prime to $p$) and `eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one` (Conrad's proof of
Theorem 3.1 uses the uniqueness in Hensel's lemma for orders prime to $p$, and a binomial
expansion for $p$-power orders).

## References

* K. Conrad, *Hensel's lemma*, expository notes,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf>: Example 2.10, Theorem 3.1 and
  Theorem 3.2.
-/

@[expose] public section

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

-- An element of `ℤ_[p]` has norm `< 1` exactly when its residue modulo `p` is `0`.
private theorem norm_lt_one_iff_toZMod_eq_zero (z : ℤ_[p]) : ‖z‖ < 1 ↔ toZMod z = 0 := by
  rw [← mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← ker_toZMod, RingHom.mem_ker]

-- Two elements of `ℤ_[p]` are at distance `< 1` exactly when they have the same residue.
private theorem norm_sub_lt_one_iff_toZMod_eq (x y : ℤ_[p]) :
    ‖x - y‖ < 1 ↔ toZMod x = toZMod y := by
  rw [norm_lt_one_iff_toZMod_eq_zero, map_sub, sub_eq_zero]

-- `p ∣ z` in `ℤ_[p]` exactly when the residue of `z` modulo `p` is `0`.
private theorem dvd_iff_toZMod_eq_zero (z : ℤ_[p]) : (p : ℤ_[p]) ∣ z ↔ toZMod z = 0 := by
  rw [← norm_lt_one_iff_dvd, norm_lt_one_iff_toZMod_eq_zero]

-- A unit `u` is a principal unit of level `k` exactly when `p ^ k ∣ u - 1`.
private theorem mem_principalUnits_iff {k : ℕ} {u : ℤ_[p]ˣ} :
    u ∈ IsLocalRing.principalUnits ℤ_[p] k ↔ (p : ℤ_[p]) ^ k ∣ (u : ℤ_[p]) - 1 := by
  rw [IsLocalRing.mem_principalUnits_iff, maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

-- An element of `ℤ_[p]` of infinite `p`-adic multiplicity is `0`.
private theorem eq_zero_of_emultiplicity_eq_top {z : ℤ_[p]} (h : emultiplicity (p : ℤ_[p]) z = ⊤) :
    z = 0 := by
  by_contra hz
  exact (emultiplicity_eq_top.1 h) (FiniteMultiplicity.of_not_isUnit prime_p.not_isUnit hz)

-- `p` is a left-regular element of `ℤ_[p]`.
private theorem isLeftRegular_natCast : IsLeftRegular (p : ℤ_[p]) :=
  fun _ _ h => mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p : ℤ_[p]) ≠ 0) h

-- Only `0` is divisible by every power of `p` in `ℤ_[p]`.
private theorem eq_zero_of_forall_pow_dvd (x : ℤ_[p]) (h : ∀ s : ℕ, (p : ℤ_[p]) ^ s ∣ x) : x = 0 :=
  eq_zero_of_emultiplicity_eq_top (emultiplicity_eq_top.2 fun ⟨s, hs⟩ => hs (h (s + 1)))

section Teichmuller

open Polynomial

/-- **Teichmüller representatives.** For every residue $a$ modulo $p$ there is exactly one
$\omega \in \mathbb{Z}_p$ with $\omega^p = \omega$ and $\omega \equiv a \pmod p$.

Source: K. Conrad, *Hensel's lemma*, Example 2.10 (the unique lift of $k$ to a root of
$X^p - X$). -/
theorem existsUnique_pow_eq_self_and_toZMod_eq (a : ZMod p) :
    ∃! ω : ℤ_[p], ω ^ p = ω ∧ toZMod ω = a := by
  set a₀ : ℤ_[p] := (a.val : ℤ_[p]) with ha₀
  have hres : toZMod a₀ = a := by simp [ha₀]
  have heval : aeval a₀ (X ^ p - X : ℤ_[p][X]) = a₀ ^ p - a₀ := by simp
  have hder : aeval a₀ (derivative (X ^ p - X : ℤ_[p][X])) = (p : ℤ_[p]) * a₀ ^ (p - 1) - 1 := by
    simp [derivative_X_pow]
  have hder1 : ‖aeval a₀ (derivative (X ^ p - X : ℤ_[p][X]))‖ = 1 := by
    rw [hder]
    refine le_antisymm (norm_le_one _) (not_lt.1 fun hlt => ?_)
    rw [norm_lt_one_iff_toZMod_eq_zero] at hlt
    simp at hlt
  have hnorm : ‖aeval a₀ (X ^ p - X : ℤ_[p][X])‖ <
      ‖aeval a₀ (derivative (X ^ p - X : ℤ_[p][X]))‖ ^ 2 := by
    rw [hder1, one_pow, heval, norm_lt_one_iff_toZMod_eq_zero, map_sub, map_pow, hres,
      ZMod.pow_card, sub_self]
  obtain ⟨ω, hω, hωa, -, huniq⟩ := hensels_lemma hnorm
  rw [hder1] at hωa huniq
  refine ⟨ω, ⟨?_, ?_⟩, ?_⟩
  · simpa [sub_eq_zero] using hω
  · rw [← hres, ← norm_sub_lt_one_iff_toZMod_eq]; exact hωa
  · rintro ω' ⟨hω'p, hω'a⟩
    refine huniq ω' (by simp [hω'p]) ?_
    rw [norm_sub_lt_one_iff_toZMod_eq, hω'a, hres]

-- A nonzero root of `X ^ p - X` is a `(p - 1)`-th root of unity.
private theorem pow_sub_one_eq_one_of_pow_eq_self {ω : ℤ_[p]} (h : ω ^ p = ω) (h0 : ω ≠ 0) :
    ω ^ (p - 1) = 1 := by
  have h' : ω ^ (p - 1) * ω = 1 * ω := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le, one_mul]
    exact h
  exact mul_right_cancel₀ h0 h'

/-- **The $(p-1)$-th roots of unity of $\mathbb{Z}_p$.** For every prime $p$, the ring
$\mathbb{Z}_p$ has exactly $p - 1$ elements $\zeta$ with $\zeta^{p-1} = 1$.

Source: K. Conrad, *Hensel's lemma*, Example 2.10 (each residue class modulo $p$ contains exactly
one root of $X^p - X$) and Theorem 3.2 (the group $\mu_{p-1}$). -/
theorem card_rootsOfUnity : Nat.card (rootsOfUnity (p - 1) ℤ_[p]) = p - 1 := by
  let f : rootsOfUnity (p - 1) ℤ_[p] →* (ZMod p)ˣ :=
    (Units.map (toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).comp (rootsOfUnity (p - 1) ℤ_[p]).subtype
  have hf : Function.Bijective f := by
    constructor
    · intro ζ₁ ζ₂ h
      have h' : toZMod ((ζ₁ : ℤ_[p]ˣ) : ℤ_[p]) = toZMod ((ζ₂ : ℤ_[p]ˣ) : ℤ_[p]) :=
        congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
      have hself : ∀ ζ : rootsOfUnity (p - 1) ℤ_[p],
          ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ p = ((ζ : ℤ_[p]ˣ) : ℤ_[p]) := by
        intro ζ
        have hζ : ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) = 1 := (mem_rootsOfUnity' _ _).1 ζ.2
        calc ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ p = ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1 + 1) := by
              rw [Nat.sub_add_cancel hp.out.one_le]
          _ = ((ζ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [pow_succ, hζ, one_mul]
      obtain ⟨ω, -, huniq⟩ := existsUnique_pow_eq_self_and_toZMod_eq (p := p)
        (toZMod ((ζ₂ : ℤ_[p]ˣ) : ℤ_[p]))
      have e1 := huniq _ ⟨hself ζ₁, h'⟩
      have e2 := huniq _ ⟨hself ζ₂, rfl⟩
      exact Subtype.ext (Units.ext (e1.trans e2.symm))
    · intro u
      obtain ⟨ω, ⟨hωp, hωu⟩, -⟩ := existsUnique_pow_eq_self_and_toZMod_eq (p := p) (u : ZMod p)
      have h0 : ω ≠ 0 := by
        rintro rfl
        rw [map_zero] at hωu
        exact u.ne_zero hωu.symm
      have hω1 : ω ^ (p - 1) = 1 := pow_sub_one_eq_one_of_pow_eq_self hωp h0
      have hunit : IsUnit ω := IsUnit.of_pow_eq_one hω1 (Nat.sub_ne_zero_of_lt hp.out.one_lt)
      refine ⟨⟨hunit.unit, (mem_rootsOfUnity' _ _).2 hω1⟩, Units.ext ?_⟩
      simp [f, hωu]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, ZMod.card_units]

end Teichmuller

section Splitting

-- An element of `ℤ_[2]` with nonzero residue modulo `2` is congruent to `1` modulo `2`.
private theorem two_dvd_sub_one_of_toZMod_ne_zero {z : ℤ_[2]} (h : toZMod z ≠ 0) :
    (2 : ℤ_[2]) ∣ z - 1 := by
  have h1 : toZMod z = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ h
  have := (dvd_iff_toZMod_eq_zero (p := 2) (z - 1)).2 (by rw [map_sub, h1, map_one, sub_self])
  exact_mod_cast this

/-- **The Teichmüller splitting of $\mathbb{Z}_p^\times$.** For every prime $p$, multiplication
$(\omega, v) \mapsto \omega v$ is a group isomorphism from $\mu_{p-1} \times (1 + p\mathbb{Z}_p)$
onto $\mathbb{Z}_p^\times$, where $\mu_{p-1}$ is the group of roots of unity in $\mathbb{Z}_p$
of order dividing $p - 1$ and $1 + p\mathbb{Z}_p$ is the group of principal units of level $1$.

Source: K. Conrad, *Hensel's lemma*, Theorem 3.2. -/
noncomputable def rootsOfUnityProdPrincipalUnitsMulEquivUnits :
    rootsOfUnity (p - 1) ℤ_[p] × IsLocalRing.principalUnits ℤ_[p] 1 ≃* ℤ_[p]ˣ :=
  MulEquiv.ofBijective
    ((rootsOfUnity (p - 1) ℤ_[p]).subtype.coprod (IsLocalRing.principalUnits ℤ_[p] 1).subtype)
    (by
      constructor
      · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨ζ, v⟩ hker
        rw [MonoidHom.mem_ker, MonoidHom.coprod_apply] at hker
        have hζv : (ζ : ℤ_[p]ˣ) = (v : ℤ_[p]ˣ)⁻¹ := eq_inv_of_mul_eq_one_left hker
        have hζ1 : (p : ℤ_[p]) ∣ ((ζ : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
          have : (ζ : ℤ_[p]ˣ) ∈ IsLocalRing.principalUnits ℤ_[p] 1 := by
            rw [hζv]; exact inv_mem v.2
          simpa using mem_principalUnits_iff.1 this
        have hζp : ((ζ : ℤ_[p]ˣ) : ℤ_[p]) ^ (p - 1) = 1 := (mem_rootsOfUnity' _ _).1 ζ.2
        have hndvd : ¬p ∣ p - 1 :=
          Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.out.one_lt) (Nat.sub_lt hp.out.pos one_pos)
        have hζ : ζ = 1 :=
          Subtype.ext (Units.ext (IsLocalRing.eq_one_of_pow_eq_one_of_sub_one_mem_maximalIdeal
            (by rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact hζ1)
            (by
              rw [isUnit_iff]
              exact norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 hndvd))
            hζp))
        have hv : v = 1 := by
          rw [hζ] at hζv
          exact Subtype.ext (inv_eq_one.1 hζv.symm)
        simp [hζ, hv]
      · intro u
        have hu0 : toZMod (u : ℤ_[p]) ≠ 0 := (u.isUnit.map toZMod).ne_zero
        obtain ⟨ω, ⟨hωp, hωu⟩, -⟩ := existsUnique_pow_eq_self_and_toZMod_eq (p := p)
          (toZMod (u : ℤ_[p]))
        have h0 : ω ≠ 0 := by
          rintro rfl
          rw [map_zero] at hωu
          exact hu0 hωu.symm
        have hω1 : ω ^ (p - 1) = 1 := pow_sub_one_eq_one_of_pow_eq_self hωp h0
        have hunit : IsUnit ω := IsUnit.of_pow_eq_one hω1 (Nat.sub_ne_zero_of_lt hp.out.one_lt)
        let ζ : rootsOfUnity (p - 1) ℤ_[p] := ⟨hunit.unit, (mem_rootsOfUnity' _ _).2 hω1⟩
        have hζω : ((ζ : ℤ_[p]ˣ) : ℤ_[p]) = ω := rfl
        have hv : u * (ζ : ℤ_[p]ˣ)⁻¹ ∈ IsLocalRing.principalUnits ℤ_[p] 1 := by
          rw [mem_principalUnits_iff, pow_one]
          have hdiff : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - ω := by
            rw [dvd_iff_toZMod_eq_zero, map_sub, hωu, sub_self]
          have heq : ((u * (ζ : ℤ_[p]ˣ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
              ((u : ℤ_[p]) - ω) * (((ζ : ℤ_[p]ˣ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
            rw [Units.val_mul, sub_mul, ← hζω, Units.mul_inv]
          rw [heq]
          exact dvd_mul_of_dvd_left hdiff _
        refine ⟨(ζ, ⟨_, hv⟩), ?_⟩
        change (ζ : ℤ_[p]ˣ) * (u * (ζ : ℤ_[p]ˣ)⁻¹) = u
        rw [mul_comm u, mul_inv_cancel_left])

/-- **The splitting of $\mathbb{Z}_2^\times$.** Multiplication $(\omega, v) \mapsto \omega v$ is
a group isomorphism from $\{\pm 1\} \times (1 + 4\mathbb{Z}_2)$ onto $\mathbb{Z}_2^\times$, where
$\{\pm 1\}$ is the group of square roots of unity in $\mathbb{Z}_2$ and $1 + 4\mathbb{Z}_2$ is
the group of principal units of level $2$.

Source: K. Conrad, *Hensel's lemma*, Theorem 3.2 (the case $p = 2$). -/
noncomputable def rootsOfUnityTwoProdPrincipalUnitsMulEquivUnits :
    rootsOfUnity 2 ℤ_[2] × IsLocalRing.principalUnits ℤ_[2] 2 ≃* ℤ_[2]ˣ :=
  MulEquiv.ofBijective
    ((rootsOfUnity 2 ℤ_[2]).subtype.coprod (IsLocalRing.principalUnits ℤ_[2] 2).subtype)
    (by
      have h4 : ((2 : ℕ) : ℤ_[2]) ^ 2 = 4 := by norm_num
      constructor
      · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨ζ, v⟩ hker
        rw [MonoidHom.mem_ker, MonoidHom.coprod_apply] at hker
        have hζv : (ζ : ℤ_[2]ˣ) = (v : ℤ_[2]ˣ)⁻¹ := eq_inv_of_mul_eq_one_left hker
        have hζ1 : (4 : ℤ_[2]) ∣ ((ζ : ℤ_[2]ˣ) : ℤ_[2]) - 1 := by
          have : (ζ : ℤ_[2]ˣ) ∈ IsLocalRing.principalUnits ℤ_[2] 2 := by
            rw [hζv]; exact inv_mem v.2
          have h' := mem_principalUnits_iff.1 this
          rwa [h4] at h'
        have hζp : ((ζ : ℤ_[2]ˣ) : ℤ_[2]) ^ 2 = 1 := (mem_rootsOfUnity' _ _).1 ζ.2
        have hζ : ζ = 1 :=
          Subtype.ext (Units.ext (eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one (ℓ := 2)
            Nat.prime_two isLeftRegular_natCast eq_zero_of_forall_pow_dvd (m := 2) (by norm_num)
            (by norm_num; exact hζ1) two_ne_zero hζp))
        have hv : v = 1 := by
          rw [hζ] at hζv
          exact Subtype.ext (inv_eq_one.1 hζv.symm)
        simp [hζ, hv]
      · intro u
        have hu0 : toZMod (u : ℤ_[2]) ≠ 0 := (u.isUnit.map toZMod).ne_zero
        obtain ⟨t, ht⟩ := two_dvd_sub_one_of_toZMod_ne_zero hu0
        by_cases h2t : (2 : ℤ_[2]) ∣ t
        · obtain ⟨s, hs⟩ := h2t
          have hu : u ∈ IsLocalRing.principalUnits ℤ_[2] 2 := by
            rw [mem_principalUnits_iff, h4]
            exact ⟨s, by rw [ht, hs]; ring⟩
          refine ⟨(1, ⟨u, hu⟩), ?_⟩
          change (1 : ℤ_[2]ˣ) * u = u
          rw [one_mul]
        · have ht0 : toZMod t ≠ 0 := fun h0 =>
            h2t (by exact_mod_cast (dvd_iff_toZMod_eq_zero (p := 2) t).2 h0)
          obtain ⟨s, hs⟩ := two_dvd_sub_one_of_toZMod_ne_zero ht0
          let ζ : rootsOfUnity 2 ℤ_[2] := ⟨-1, (mem_rootsOfUnity _ _).2 (by norm_num)⟩
          have hv : -u ∈ IsLocalRing.principalUnits ℤ_[2] 2 := by
            rw [mem_principalUnits_iff, h4, Units.val_neg]
            have ht' : t = 1 + 2 * s := by linear_combination hs
            exact ⟨-1 - s, by rw [show (u : ℤ_[2]) = 1 + 2 * t by linear_combination ht, ht']; ring⟩
          refine ⟨(ζ, ⟨-u, hv⟩), ?_⟩
          change (-1 : ℤ_[2]ˣ) * -u = u
          rw [neg_one_mul, neg_neg])

end Splitting

end PadicInt

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The roots of unity of $\mathbb{Q}_p$ for odd $p$.** Let $p$ be an odd prime. An element
$x \in \mathbb{Q}_p$ satisfies $x^n = 1$ for some $n \ge 1$ if and only if $x^{p-1} = 1$.

Source: K. Conrad, *Hensel's lemma*, Theorem 3.1 (the case of odd $p$). -/
theorem isOfFinOrder_iff_pow_sub_one_eq_one (hp2 : p ≠ 2) (x : ℚ_[p]) :
    IsOfFinOrder x ↔ x ^ (p - 1) = 1 := by
  constructor
  · intro hfin
    have hx := hfin.norm_eq_one
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    let z : ℤ_[p] := ⟨x, hx.le⟩
    have hz : z ^ n = 1 := Subtype.ext h
    have hz0 : PadicInt.toZMod z ≠ 0 := by
      intro h0
      rw [← PadicInt.norm_lt_one_iff_toZMod_eq_zero, PadicInt.norm_def] at h0
      exact h0.ne hx
    have hy : (p : ℤ_[p]) ∣ z ^ (p - 1) - 1 := by
      rw [PadicInt.dvd_iff_toZMod_eq_zero, map_sub, map_pow, ZMod.pow_card_sub_one_eq_one hz0,
        map_one, sub_self]
    have hyn : (z ^ (p - 1)) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
    have h1 := congrArg (fun w : ℤ_[p] => (w : ℚ_[p]))
      (eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one hp.out PadicInt.isLeftRegular_natCast
        PadicInt.eq_zero_of_forall_pow_dvd (m := 1) (by have := hp.out.two_le; simp; omega)
        (by simpa using hy) hn.ne' hyn)
    exact h1
  · intro h
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨p - 1, Nat.sub_pos_of_lt hp.out.one_lt, h⟩

/-- **The roots of unity of $\mathbb{Q}_2$.** An element $x \in \mathbb{Q}_2$ satisfies
$x^n = 1$ for some $n \ge 1$ if and only if $x = 1$ or $x = -1$.

Source: K. Conrad, *Hensel's lemma*, Theorem 3.1 (the case $p = 2$). -/
theorem isOfFinOrder_iff_eq_one_or_eq_neg_one (x : ℚ_[2]) :
    IsOfFinOrder x ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hfin
    have hx := hfin.norm_eq_one
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    let z : ℤ_[2] := ⟨x, hx.le⟩
    have hz : z ^ n = 1 := Subtype.ext h
    have hz0 : PadicInt.toZMod z ≠ 0 := by
      intro h0
      rw [← PadicInt.norm_lt_one_iff_toZMod_eq_zero, PadicInt.norm_def] at h0
      exact h0.ne hx
    obtain ⟨t, ht⟩ := PadicInt.two_dvd_sub_one_of_toZMod_ne_zero hz0
    have h4 : (4 : ℤ_[2]) ∣ z ^ 2 - 1 :=
      ⟨t ^ 2 + t, by rw [show z = 1 + 2 * t by linear_combination ht]; ring⟩
    have hz2 : z ^ 2 = 1 := eq_one_of_pow_eq_one_of_natCast_pow_dvd_sub_one (ℓ := 2)
      Nat.prime_two PadicInt.isLeftRegular_natCast PadicInt.eq_zero_of_forall_pow_dvd (m := 2)
      (by norm_num) (by norm_num; exact h4) hn.ne'
      (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])
    have hx2 : x ^ 2 = 1 := by
      exact congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hz2
    have hprod : (x - 1) * (x + 1) = 0 := by linear_combination hx2
    rcases mul_eq_zero.1 hprod with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  · rintro (rfl | rfl)
    · exact IsOfFinOrder.one
    · exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by norm_num⟩

end Padic
