/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.OccupationKets
public import PhyslibExt.QuantumMechanics.FreeScalarField.PeriodicBox

/-!
# Energy shift under creation in a periodic box

## i. Overview

On the finite-particle occupation domain over a finite symmetric set of periodic-box momenta,
this module computes the commutator of the normal-ordered free Hamiltonian
`H₀ = ∑ k, ω_k N_k` with each mode creation operator `a_q†`, and deduces that applying
`a_q†` to any nonzero eigenvector of `H₀` raises its eigenvalue by `ω_q` without annihilating
it.

## ii. Key results

- `WantedExt.Physics.freeScalar_creationEnergyStep`: the commutator identity
  `[H₀, a_q†] = ω_q a_q†` and the resulting eigenvalue shift on nonzero eigenvectors.

## iii. Table of contents

- A. Commutator and eigenvalue shift

## iv. References

- [David Tong, *Quantum Field Theory*, §2.1.1, Eqs. (2.87)–(2.92);
  §2.4, Eqs. (2.116)–(2.118)][tongQFTFreeFields].
- [Michael Dine, *Free Scalar Fields and Homework Set 1*, §1, text after (4),
  Eq. (7)][dineFreeScalar].

## A. Commutator and eigenvalue shift
-/

@[expose] public section

namespace WantedExt.Physics

open Classical in
/-- For positive side length `L` and mass `m`, retain the momenta `2πj/L` indexed by a
nonempty finite set `J` of integer triples closed under negation. On finite complex
superpositions of occupation kets, let `H₀` sum the number operators weighted by
`ω k = √(m² + ‖k‖²)`, with no vacuum term. For each retained `q`, the commutator of `H₀`
with creation at `q` equals `ω q` times that creator. Acting on any nonzero eigenvector
of `H₀` of eigenvalue `E : ℂ`, the creator gives a nonzero eigenvector of eigenvalue
`E + ω q`.

Source: [David Tong, *Quantum Field Theory* (§2.1.1, (2.87)–(2.92); §2.4,
(2.116)–(2.118))][tongQFTFreeFields] for the oscillator step and field commutator;
[Michael Dine, *Free Scalar Fields and Homework Set 1* (§1, text after (4),
Eq. (7))][dineFreeScalar] for the box number operators and weights before vacuum subtraction.
Nonvanishing of `creation q v` for arbitrary nonzero finite superpositions `v` in this truncated
set of modes is **derived here** (not proved in these sources). -/
theorem freeScalar_creationEnergyStep (L m : ℝ) (hL : 0 < L) (hm : 0 < m)
    (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty)
    (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J) :
    let momentum : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) :=
      fun j => WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / L)
    let K := momentum '' (J : Set (Fin 3 → ℤ))
    letI : Fintype K := (J.finite_toSet.image momentum).fintype
    letI : Nonempty K := (hJ.to_set.image momentum).to_subtype
    let ω := (periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.1
    let ladders := MathlibExt.Physics.occupationKets_ladderMaps K
    let operators := ladders.choose_spec.2.choose_spec.2.2.2.2.exists.choose
    let creation := operators.1
    let number := operators.2.2
    let H₀ := ∑ k : K, (ω k : ℂ) • number k
    ∀ q : K,
      H₀.comp (creation q) - (creation q).comp H₀ = (ω q : ℂ) • creation q ∧
      ∀ (v : (K → ℕ) →₀ ℂ) (E : ℂ), v ≠ 0 → H₀ v = E • v →
        creation q v ≠ 0 ∧ H₀ (creation q v) = (E + ω q) • creation q v := by
  intro momentum K ω ladders operators creation number H₀ q
  let annihilation := operators.2.1
  have hspec := ladders.choose_spec.2.choose_spec.2.2.2.2.exists.choose_spec
  have hc : ∀ (k : K) (n : K → ℕ),
      creation k (Finsupp.single n 1) =
        (Real.sqrt ((n k : ℝ) + 1) : ℂ) • Finsupp.single (n + Pi.single k 1) 1 := hspec.1
  have ha : ∀ (k : K) (n : K → ℕ), 0 < n k →
      annihilation k (Finsupp.single n 1) =
        (Real.sqrt (n k : ℝ) : ℂ) • Finsupp.single (n - Pi.single k 1) 1 := hspec.2.1
  have hz : ∀ (k : K) (n : K → ℕ), n k = 0 →
      annihilation k (Finsupp.single n 1) = 0 := hspec.2.2.1
  have hnum : ∀ k : K, number k = (creation k).comp (annihilation k) := hspec.2.2.2
  have hnumber_ket : ∀ (k : K) (n : K → ℕ),
      number k (Finsupp.single n 1) = ((n k : ℝ) : ℂ) • Finsupp.single n 1 := by
    intro k n
    rw [hnum k, LinearMap.comp_apply]
    rcases Nat.eq_zero_or_pos (n k) with h0 | hpos
    · rw [hz k n h0, map_zero, h0]
      simp
    · rw [ha k n hpos, map_smul, hc k (n - Pi.single k 1), smul_smul]
      have hcoord : (n - (Pi.single k 1 : K → ℕ)) k + 1 = n k := by
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      have hadd : (n - (Pi.single k 1 : K → ℕ)) + Pi.single k 1 = n := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [Pi.single_eq_of_ne hi]
      have hsqrt : (Real.sqrt (n k : ℝ) : ℂ) *
          (Real.sqrt (((n - (Pi.single k 1 : K → ℕ)) k : ℝ) + 1) : ℂ) =
          ((n k : ℝ) : ℂ) := by
        have hcast : ((n - (Pi.single k 1 : K → ℕ)) k : ℝ) + 1 = (n k : ℝ) := by
          exact_mod_cast hcoord
        rw [hcast, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      rw [hsqrt, hadd]
  have hcomm_num : ∀ k : K,
      (number k).comp (creation q) - (creation q).comp (number k) =
        if k = q then creation q else 0 := by
    intro k
    apply Finsupp.basisSingleOne.ext
    intro n
    simp only [Finsupp.coe_basisSingleOne, LinearMap.sub_apply, LinearMap.comp_apply,
      hc q n, map_smul, hnumber_ket k (n + Pi.single q 1), hnumber_ket k n, smul_smul]
    by_cases hkq : k = q
    · subst hkq
      simp only [↓reduceIte, Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one]
      rw [← sub_smul]
      conv_rhs => rw [hc k n]
      congr 1
      push_cast
      ring
    · simp only [hkq, ↓reduceIte, LinearMap.zero_apply, Pi.add_apply, Pi.single_eq_of_ne hkq,
        add_zero]
      rw [mul_comm ((n k : ℝ) : ℂ), sub_self]
  have hcomm : H₀.comp (creation q) - (creation q).comp H₀ = (ω q : ℂ) • creation q := by
    have hexpand : H₀.comp (creation q) - (creation q).comp H₀ =
        ∑ k : K,
          (ω k : ℂ) • ((number k).comp (creation q) - (creation q).comp (number k)) := by
      apply LinearMap.ext
      intro v
      simp only [H₀, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
      congr 1 <;> exact Finset.sum_equiv (Equiv.refl K) (by simp) (fun _ _ => rfl)
    rw [hexpand]
    simp [hcomm_num]
  refine ⟨hcomm, ?_⟩
  intro v E hv hEv
  have hne : creation q v ≠ 0 := by
    have hcoeff : ∀ n : K → ℕ,
        creation q v (n + Pi.single q 1) = (Real.sqrt ((n q : ℝ) + 1) : ℂ) * v n := by
      intro n
      have hdecomp : v = ∑ m ∈ v.support, v m • Finsupp.single m 1 := by
        conv_lhs => rw [← Finsupp.sum_single v]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Finsupp.smul_single]
      conv_lhs => rw [hdecomp]
      have hsum : ∀ (s : Finset (K → ℕ)) (f : (K → ℕ) → ((K → ℕ) →₀ ℂ)),
          (∑ m ∈ s, f m) (n + Pi.single q 1) = ∑ m ∈ s, f m (n + Pi.single q 1) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [map_sum, hsum]
      have hterm : ∀ m : K → ℕ,
          creation q (v m • Finsupp.single m 1) (n + Pi.single q 1) =
            if m = n then (Real.sqrt ((n q : ℝ) + 1) : ℂ) * v n else 0 := by
        intro m
        rw [map_smul, hc q m, smul_smul, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hmn : m = n
        · subst hmn
          simp [mul_comm]
        · have hne' : m + Pi.single q 1 ≠ n + Pi.single q 1 := by
            intro h
            exact hmn (add_right_cancel h)
          simp [hmn, hne']
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      by_cases hn : n ∈ v.support
      · simp [hn]
      · simp [hn, Finsupp.notMem_support_iff.mp hn]
    have hsupp : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
    rcases hsupp with ⟨n, hn⟩
    intro hzero
    have hval := hcoeff n
    rw [hzero, Finsupp.zero_apply] at hval
    have hsqrt_ne : (Real.sqrt ((n q : ℝ) + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n q : ℝ) + 1)).ne'
    have hvn_ne : v n ≠ 0 := Finsupp.mem_support_iff.mp hn
    exact mul_ne_zero hsqrt_ne hvn_ne hval.symm
  have heig : H₀ (creation q v) = (E + ω q) • creation q v := by
    have hdiff := congrArg (fun T : Module.End ℂ ((K → ℕ) →₀ ℂ) => T v) hcomm
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hdiff
    have hH : H₀ (creation q v) = creation q (H₀ v) + (ω q : ℂ) • creation q v :=
      eq_add_of_sub_eq' hdiff
    rw [hH, hEv, map_smul, ← add_smul]
  exact ⟨hne, heig⟩

end WantedExt.Physics
