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
    · rw [hann0 k n h, h]
      simp
    · exact hann k n h
  -- Both sides of each relation are compared on the ket basis: linear maps agree when they agree
  -- on kets (`Finsupp.lhom_ext`).
  have hext : ∀ φ ψ : Module.End ℂ D, (∀ n : S, φ (ket n) = ψ (ket n)) → φ = ψ := by
    intro φ ψ h
    apply Finsupp.lhom_ext
    intro n c
    rw [← Finsupp.smul_single_one n c]
    exact (map_smul φ c (ket n)).trans
      ((congrArg (c • ·) (h n)).trans (map_smul ψ c (ket n)).symm)
  have hsq (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  have he (i k : K) : e k i = if i = k then 1 else 0 := by
    simp [e, Pi.single_apply]
  have hadd (n : S) (i k : K) : (n + e k) i = n i + if i = k then 1 else 0 := by
    rw [← he]
    rfl
  have hsub (n : S) (i k : K) : (n - e k) i = n i - if i = k then 1 else 0 := by
    rw [← he]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · apply hext
    intro n
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hcre, hann', map_smul, smul_smul]
    by_cases hkj : k = j
    · subst hkj
      have h1 : n + e k - e k = n := by
        funext i
        rw [hsub, hadd]
        exact Nat.add_sub_cancel (n i) _
      have h2 : ((n + e k) k : ℝ) = (n k : ℝ) + 1 := by rw [hadd]; simp
      rw [h1, h2, hsq _ (by positivity)]
      simp only [↓reduceIte, one_apply_eq_self]
      rcases Nat.eq_zero_or_pos (n k) with h0 | h0
      · simp [h0]
      · have h3 : n - e k + e k = n := by
          funext i
          rw [hadd, hsub]
          by_cases hik : i = k
          · subst hik; simp; omega
          · simp [hik]
        have h4 : (((n - e k) k : ℕ) : ℝ) + 1 = (n k : ℝ) := by
          rw [hsub]
          simp only [↓reduceIte]
          have : n k - 1 + 1 = n k := Nat.sub_add_cancel h0
          exact_mod_cast this
        rw [h3, h4, hsq _ (by positivity), ← sub_smul]
        push_cast
        simp
    · simp only [hkj, ↓reduceIte, LinearMap.zero_apply]
      have h1 : n + e j - e k = n - e k + e j := by
        funext i
        rw [hsub, hadd, hadd, hsub]
        by_cases hik : i = k
        · subst hik; simp [hkj]
        · by_cases hij : i = j
          · subst hij; simp [hik]
          · simp [hik, hij]
      have h2 : ((n + e j) k : ℝ) = (n k : ℝ) := by rw [hadd]; simp [hkj]
      have h3 : (((n - e k) j : ℕ) : ℝ) = (n j : ℝ) := by rw [hsub]; simp [Ne.symm hkj]
      rw [h1, h2, h3, ← sub_smul, mul_comm, sub_self, zero_smul]
  · apply hext
    intro n
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hann', map_smul, smul_smul,
      LinearMap.zero_apply]
    by_cases hkj : k = j
    · subst hkj; exact sub_self _
    · have h1 : n - e j - e k = n - e k - e j := by
        funext i
        rw [hsub, hsub, hsub, hsub]
        omega
      have h2 : (((n - e j) k : ℕ) : ℝ) = (n k : ℝ) := by rw [hsub]; simp [hkj]
      have h3 : (((n - e k) j : ℕ) : ℝ) = (n j : ℝ) := by rw [hsub]; simp [Ne.symm hkj]
      rw [h1, h2, h3, ← sub_smul, mul_comm, sub_self, zero_smul]
  · apply hext
    intro n
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hcre, map_smul, smul_smul,
      LinearMap.zero_apply]
    by_cases hkj : k = j
    · subst hkj; exact sub_self _
    · have h1 : n + e j + e k = n + e k + e j := add_right_comm n (e j) (e k)
      have h2 : ((n + e j) k : ℝ) = (n k : ℝ) := by rw [hadd]; simp [hkj]
      have h3 : ((n + e k) j : ℝ) = (n j : ℝ) := by rw [hadd]; simp [Ne.symm hkj]
      rw [h1, h2, h3, ← sub_smul, mul_comm, sub_self, zero_smul]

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
