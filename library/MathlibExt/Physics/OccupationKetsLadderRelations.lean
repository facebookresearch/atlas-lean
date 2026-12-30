/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.OccupationKets

/-!
# The bosonic ladder relations of the occupation shifts

On the domain `(K → ℕ) →₀ ℂ` of finite superpositions of occupation kets, the creation and
annihilation maps pinned down by `MathlibExt.Physics.occupationKets_ladderMaps` satisfy the
bosonic ladder relations `[a k, a† j] = δ k j`, `[a k, a j] = 0` and `[a† k, a† j] = 0`. The
statement is phrased for any family of complex-linear maps with the defining values on kets, so it
applies to the maps of that theorem; `occupationKets_ladderMaps_ladderRelations` applies it to
them for a nonempty finite set of modes.
-/

namespace MathlibExt.Physics

/-- **The occupation shifts realize the bosonic ladder relations.** Let $K$ be a set of modes, let
$\mathcal D_K$ be the complex vector space of finite superpositions of the occupation kets
$|n\rangle$, $n \colon K \to \mathbb N$, where $n_k$ is the occupation of mode $k$, and write $e_k$
for the unit occupation at $k$. Let
$a_k^\dagger$ and $a_k$, for $k \in K$, be the occupation shifts: the complex-linear endomorphisms
of $\mathcal D_K$ with $a_k^\dagger |n\rangle = \sqrt{n_k + 1} \, |n + e_k\rangle$, with
$a_k |n\rangle = \sqrt{n_k} \, |n - e_k\rangle$ if $n_k > 0$ and $a_k |n\rangle = 0$ if $n_k = 0$.
Then for all $k, j \in K$, with $[A, B] = AB - BA$, $I$ the identity map of $\mathcal D_K$ and
$\delta_{kj}$ equal to one for $k = j$ and zero otherwise, $[a_k, a_j^\dagger] = \delta_{kj} I$,
$[a_k, a_j] = 0$ and $[a_k^\dagger, a_j^\dagger] = 0$.

Finiteness and nonemptiness of $K$ are not needed.

The sources treat a nonempty finite set of modes.

Source: [David Tong, *Quantum Field Theory* (§2.1.1, Eqs. (2.84)–(2.92), one oscillator, and
§2.2, Eq. (2.95), independent modes)][tongQFTFreeFields] (not read; unverified).

Source: [Michael Dine, *Free Scalar Fields* (§1, Eqs. (3)–(4), Kronecker
normalization)][dineFreeScalar] (not read; unverified). -/
public theorem occupationKets_ladderRelations (K : Type*) [DecidableEq K] :
    let S := K → ℕ
    let D := S →₀ ℂ
    let ket : S → D := fun n => Finsupp.single n 1
    let e : K → S := fun k => Pi.single k 1
    ∀ creation annihilation : K → Module.End ℂ D,
      (∀ (k : K) (n : S),
        creation k (ket n) = (Real.sqrt ((n k : ℝ) + 1) : ℂ) • ket (n + e k)) →
      (∀ (k : K) (n : S), 0 < n k →
        annihilation k (ket n) = (Real.sqrt (n k : ℝ) : ℂ) • ket (n - e k)) →
      (∀ (k : K) (n : S), n k = 0 → annihilation k (ket n) = 0) →
      ∀ k j : K,
        annihilation k * creation j - creation j * annihilation k =
            (if k = j then 1 else 0) ∧
          annihilation k * annihilation j - annihilation j * annihilation k = 0 ∧
          creation k * creation j - creation j * creation k = 0 := by
  intro S D ket e creation annihilation hcre hann hann0 k j
  -- One formula for the annihilation map on every ket.
  have hann' (k : K) (n : S) :
      annihilation k (ket n) = (Real.sqrt (n k : ℝ) : ℂ) • ket (n - e k) := by
    rcases Nat.eq_zero_or_pos (n k) with h | h
    · simp [hann0 k n h, h]
    · exact hann k n h
  -- Both sides of each relation are compared on the ket basis.
  have hext {φ ψ : Module.End ℂ D} (h : ∀ n : S, φ (ket n) = ψ (ket n)) : φ = ψ :=
    Finsupp.basisSingleOne.ext fun n => by simpa using h n
  have hsq (m : ℕ) : (Real.sqrt m : ℂ) * Real.sqrt m = m := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt m.cast_nonneg, Complex.ofReal_natCast]
  have hadd (n m : S) (i : K) : (n + m) i = n i + m i := rfl
  have hsub (n m : S) (i : K) : (n - m) i = n i - m i := rfl
  rcases eq_or_ne k j with rfl | hkj
  · have hself (φ : Module.End ℂ D) : φ - φ = 0 := sub_self φ
    refine ⟨hext fun n => ?_, hself _, hself _⟩
    have hk : e k k = 1 := Pi.single_eq_same k 1
    have h1 : n + e k - e k = n := funext fun i => add_tsub_cancel_right (n i) (e k i)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hcre, hann', map_smul, smul_smul, hadd,
      hsub, hk, h1, ← Nat.cast_add_one, hsq, ↓reduceIte, one_apply_eq_self]
    rcases Nat.eq_zero_or_pos (n k) with h0 | h0
    · simp [h0]
    · have hle : e k ≤ n := update_le_iff.2 ⟨h0, fun i _ => Nat.zero_le (n i)⟩
      have h2 : n - e k + e k = n := funext fun i => tsub_add_cancel_of_le (hle i)
      rw [h2, Nat.sub_add_cancel h0, hsq, ← sub_smul]
      simp
  · have hk : e j k = 0 := Pi.single_eq_of_ne hkj 1
    have hj : e k j = 0 := Pi.single_eq_of_ne hkj.symm 1
    have h1 (n : S) : n + e j - e k = n - e k + e j := by
      funext i
      rcases eq_or_ne i k with rfl | hi
      · simp [hadd, hsub, hk]
      · simp [hadd, hsub, e, hi]
    have h2 (n : S) : n - e j - e k = n - e k - e j := funext fun _ => tsub_right_comm
    have h3 (n : S) : n + e j + e k = n + e k + e j := add_right_comm n (e j) (e k)
    refine ⟨hext fun n => ?_, hext fun n => ?_, hext fun n => ?_⟩ <;>
      simp [hcre, hann', smul_smul, hadd, hsub, hk, hj, hkj, h1, h2 n, h3 n, mul_comm]

/-- **The occupation shifts of a nonempty finite set of modes realize the bosonic ladder
relations.** Let $K$ be a nonempty finite set of modes, let $\mathcal D_K$ be the complex vector
space of finite superpositions of the occupation kets $|n\rangle$, $n \colon K \to \mathbb N$, where
$n_k$ is the occupation of mode $k$, and write $e_k$ for the unit occupation at $k$. There are
complex-linear endomorphisms $a_k^\dagger$ and $a_k$ of $\mathcal D_K$, for $k \in K$, with
$a_k^\dagger |n\rangle = \sqrt{n_k + 1} \, |n + e_k\rangle$, with
$a_k |n\rangle = \sqrt{n_k} \, |n - e_k\rangle$ if $n_k > 0$ and $a_k |n\rangle = 0$ if $n_k = 0$,
and for all $k, j \in K$, with $[A, B] = AB - BA$, $I$ the identity map of $\mathcal D_K$ and
$\delta_{kj}$ equal to one for $k = j$ and zero otherwise, $[a_k, a_j^\dagger] = \delta_{kj} I$,
$[a_k, a_j] = 0$ and $[a_k^\dagger, a_j^\dagger] = 0$.

Source: [David Tong, *Quantum Field Theory* (§2.1.1, Eqs. (2.84)–(2.92), one oscillator, and
§2.2, Eq. (2.95), independent modes)][tongQFTFreeFields] (not read; unverified).

Source: [Michael Dine, *Free Scalar Fields* (§1, Eqs. (3)–(4), Kronecker
normalization)][dineFreeScalar] (not read; unverified). -/
public theorem occupationKets_ladderMaps_ladderRelations (K : Type*) [Finite K] [Nonempty K]
    [DecidableEq K] :
    ∃ creation annihilation : K → Module.End ℂ ((K → ℕ) →₀ ℂ),
      (∀ (k : K) (n : K → ℕ), creation k (Finsupp.single n 1) =
        (Real.sqrt ((n k : ℝ) + 1) : ℂ) • Finsupp.single (n + Pi.single k 1) 1) ∧
      (∀ (k : K) (n : K → ℕ), 0 < n k → annihilation k (Finsupp.single n 1) =
        (Real.sqrt (n k : ℝ) : ℂ) • Finsupp.single (n - Pi.single k 1) 1) ∧
      (∀ (k : K) (n : K → ℕ), n k = 0 → annihilation k (Finsupp.single n 1) = 0) ∧
      ∀ k j : K,
        annihilation k * creation j - creation j * annihilation k =
            (if k = j then 1 else 0) ∧
          annihilation k * annihilation j - annihilation j * annihilation k = 0 ∧
          creation k * creation j - creation j * creation k = 0 := by
  have := Fintype.ofFinite K
  -- The maps of `occupationKets_ladderMaps` have the defining values on kets.
  obtain ⟨_, _, _, _, _, _, _, operators, ⟨hc, ha, hz, _⟩, _⟩ := occupationKets_ladderMaps K
  exact ⟨operators.1, operators.2.1, hc, ha, hz,
    occupationKets_ladderRelations K operators.1 operators.2.1 hc ha hz⟩

end MathlibExt.Physics
