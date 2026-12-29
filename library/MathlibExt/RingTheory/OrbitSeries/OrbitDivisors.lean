/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.OrbitColumns
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Clearing Cramer denominators away from a prime orbit

Divide all homogeneous orbit determinants by their common divisor. For each prime one
of the resulting quotients avoids it. Substitution changes each determinant only by a sign,
so the same quotient avoids the whole orbit. Its orbit product clears the coordinates
and is invariant even in positive characteristic.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial

section Factors

variable {k σ : Type*} [CommSemiring k]

private theorem first_degree {f : MvPolynomial σ k} (hf : f ≠ 0) :
    ∃ i ≤ f.totalDegree, homogeneousComponent i f ≠ 0 ∧
      ∀ j < i, homogeneousComponent j f = 0 := by
  classical
  have h : ∃ i, homogeneousComponent i f ≠ 0 := by
    by_contra! he
    exact hf (by simpa [he] using (sum_homogeneousComponent f).symm)
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun j hj => not_ne_iff.mp (Nat.find_min h hj)⟩
  exact le_of_not_gt fun e => Nat.find_spec h (homogeneousComponent_eq_zero _ _ e)

private theorem first_product {f g : MvPolynomial σ k} {i j : ℕ}
    (hi : i ≤ f.totalDegree) (hj : j ≤ g.totalDegree)
    (hf : ∀ a < i, homogeneousComponent a f = 0)
    (hg : ∀ b < j, homogeneousComponent b g = 0) :
    homogeneousComponent (i + j) (f * g) = homogeneousComponent i f * homogeneousComponent j g := by
  have hh (a b : ℕ) := (homogeneousComponent_isHomogeneous a f).mul
    (homogeneousComponent_isHomogeneous b g)
  have vanish (a b : ℕ) (hne : a ≠ i ∨ b ≠ j) :
      homogeneousComponent (i + j) (homogeneousComponent a f * homogeneousComponent b g) = 0 := by
    by_cases ha : a < i
    · rw [hf a ha, zero_mul, map_zero]
    by_cases hb : b < j
    · rw [hg b hb, mul_zero, map_zero]
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hh a b)),
      ite_eq_right (by omega : i + j ≠ a + b)]
  conv_lhs => rw [← sum_homogeneousComponent f, ← sum_homogeneousComponent g]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    (fun a _ ha => Finset.sum_eq_zero fun b _ => vanish a b (.inl ha)),
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    (fun b _ hb => vanish i b (.inr hb))]
  exact homogeneousComponent_eq_self (hh i j)

/-- Every divisor of a nonzero homogeneous polynomial over a commutative semiring without
zero divisors is homogeneous of its total degree. -/
theorem homogeneous_of_dvd [NoZeroDivisors k] {f g : MvPolynomial σ k} {d : ℕ}
    (hf : f.IsHomogeneous d) (hn : f ≠ 0) (h : g ∣ f) : g.IsHomogeneous g.totalDegree := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨hg, ha⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨i, hi, hu, hi'⟩ := first_degree hg
  obtain ⟨j, hj, hv, hj'⟩ := first_degree ha
  have he := first_product hi hj hi' hj'
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hf)] at he
  have hd := hf.totalDegree hn
  rw [totalDegree_mul_of_isDomain hg ha] at hd
  have hdeg : i = g.totalDegree := by
    split at he
    · omega
    · exact ((mul_ne_zero hu hv) he.symm).elim
  have hself : g = homogeneousComponent i g := by
    conv_lhs => rw [← sum_homogeneousComponent g]
    exact Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      fun b hb hne => hi' b (by have := Finset.mem_range.mp hb; omega)
  rw [← hdeg]
  exact hself.symm ▸ homogeneousComponent_isHomogeneous i g

end Factors

private theorem common_divisor {R : Type*} [CommRing R] [IsNoetherianRing R]
    [NormalizedGCDMonoid R] (s : Set R) : ∃ D : R, ∀ u, u ∣ D ↔ ∀ a ∈ s, u ∣ a := by
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (Ideal.span s)
  refine ⟨t.gcd id, fun u => ?_⟩
  have eq : Ideal.span (↑t : Set R) = Ideal.span s := ht
  rw [Finset.dvd_gcd_iff]
  change (∀ b ∈ (↑t : Set R), u ∣ b) ↔ _
  simp_rw [← Ideal.mem_span_singleton]
  exact (show (↑t : Set R) ⊆ (Ideal.span {u} : Ideal R) ↔ s ⊆ (Ideal.span {u} : Ideal R) by
    rw [← Ideal.span_le, ← Ideal.span_le, eq])

variable {p n : ℕ} {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "Gr" => Subgroup (GL (Fin n) (ZMod p))

/-- Substitution by the inverse undoes substitution by a subgroup element. -/
@[simp] theorem substBy_inv (g : G) (a : S) : substBy g⁻¹ (substBy g a) = a := by
  rw [← substBy_mul, mul_inv_cancel, substBy_one]

/-- Substitution by a subgroup element is injective. -/
theorem substBy_injective (g : G) : Function.Injective (substBy g) :=
  Function.LeftInverse.injective (substBy_inv g)

/-- The product of all the substitutions of a polynomial. -/
def orbitNorm (G : Gr) [Fintype G] (a : S) : S := ∏ g : G, substBy g a

variable [Fintype G]

/-- The orbit product is fixed under every substitution in `G`, by `Finset.smul_prod_perm`
for the opposite group. -/
theorem orbitNorm_mem (G : Gr) [Fintype G] (a : S) : orbitNorm G a ∈ fixedRing G := by
  let _ : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G MulOpposite.opEquiv
  have h : orbitNorm G a = ∏ g : Gᵐᵒᵖ, g • a :=
    Equiv.prod_comp MulOpposite.opEquiv (fun g : Gᵐᵒᵖ => g • a)
  rw [h, fixedRing, FixedPoints.mem_subalgebra]
  exact Finset.smul_prod_perm a

/-- By `Finset.dvd_prod_of_mem` at the identity, the polynomial divides its orbit product. -/
theorem dvd_orbitNorm (G : Gr) [Fintype G] (a : S) : a ∣ orbitNorm G a := by
  simpa [orbitNorm] using Finset.dvd_prod_of_mem (fun g : G => substBy g a) (Finset.mem_univ 1)

/-- By `MvPolynomial.IsHomogeneous.prod`, a polynomial homogeneous of degree `d` has orbit
product homogeneous of degree the order of `G` times `d`. -/
theorem orbitNorm_homogeneous (G : Gr) [Fintype G] {a : S} {d : ℕ} (h : a.IsHomogeneous d) :
    (orbitNorm G a).IsHomogeneous (Fintype.card G * d) := by
  simpa [orbitNorm] using IsHomogeneous.prod Finset.univ (fun g : G => substBy g a)
    (fun _ => d) (fun g _ => substBy_homogeneous g h)

variable [Fact p.Prime]

/-- Over the prime field each substitution is injective, so `Finset.prod_ne_zero_iff` gives
a nonzero orbit product for each nonzero polynomial. -/
theorem orbitNorm_ne_zero (G : Gr) [Fintype G] {a : S} (ha : a ≠ 0) : orbitNorm G a ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun g _ h =>
    ha (substBy_injective g (h.trans (map_zero (substBy g)).symm))

private theorem norm_relPrime {u z : S} (hp : Prime u) (hz : ¬u ∣ z)
    (h : ∀ g : G, substBy g z ∣ z) : IsRelPrime (orbitNorm G u) (orbitNorm G z) := by
  have hr : IsRelPrime u (orbitNorm G z) :=
    IsRelPrime.prod_right fun g _ =>
      (hp.irreducible.isRelPrime_iff_not_dvd.mpr hz).of_dvd_right (h g)
  apply IsRelPrime.prod_left
  intro g _ a ha hb
  have hu := map_dvd (substBy g⁻¹) ha
  have hv := map_dvd (substBy g⁻¹) hb
  rw [substBy_inv] at hu
  rw [mem_fixedRing.mp (orbitNorm_mem G z) g⁻¹] at hv
  have e := (hr hu hv).map (substBy g)
  rwa [← substBy_mul, inv_mul_cancel, substBy_one] at e

variable [DecidableEq G]

/-- A square family of homogeneous inputs for `G` with specified degrees and nonzero
orbit determinant. No generation over the fixed subalgebra is assumed. -/
structure Frame (G : Gr) [Fintype G] [DecidableEq G] where
  /-- Input polynomials, one for each column. -/
  b : G → S
  /-- The degree of each column. -/
  d : G → ℕ
  /-- The inputs are homogeneous in those degrees. -/
  hom : ∀ j, (b j).IsHomogeneous (d j)
  /-- The orbit matrix has nonzero determinant. -/
  regular : (orbitMatrix b).det ≠ 0

/-- A polynomial clears the Cramer denominators for a frame if the orbit determinant divides
every Cramer numerator for a substitution column multiplied by that polynomial. -/
def Frame.Clears (c : Frame G) (z : S) : Prop :=
  ∀ (a : S) (j : G), (orbitMatrix c.b).det ∣ z * (orbitMatrix c.b).cramer (column G a) j

private theorem det_transform_dvd (g : G) (b : G → S) :
    substBy g (orbitMatrix b).det ∣ (orbitMatrix b).det := by
  rw [substBy_orbit_det]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.mulRight g)) with h | h <;> simp [h]

private theorem common_cramer {D : S} (h : ∀ c : Frame G, D ∣ (orbitMatrix c.b).det)
    (c : Frame G) (a : S) (j : G) : D ∣ (orbitMatrix c.b).cramer (column G a) j := by
  rw [← sum_homogeneousComponent a, map_sum, map_sum, Finset.sum_apply]
  apply Finset.dvd_sum
  intro i _
  rw [cramer_column]
  let b := Function.update c.b j (homogeneousComponent i a)
  by_cases he : (orbitMatrix b).det = 0
  · exact he.symm ▸ dvd_zero D
  have hb (k : G) : (b k).IsHomogeneous (Function.update c.d j i k) := by
    by_cases e : k = j
    · subst k; simpa [b] using homogeneousComponent_isHomogeneous i a
    · simpa [b, e] using c.hom k
  exact h ⟨b, _, hb, he⟩

private theorem avoid_prime (G : Gr) [Fintype G] [DecidableEq G] {u : S} (hp : Prime u) :
    ∃ (c : Frame G) (z : S), z.IsHomogeneous z.totalDegree ∧ ¬u ∣ z ∧
      (∀ g : G, substBy g z ∣ z) ∧ c.Clears z := by
  let _ : NormalizedGCDMonoid S := Classical.choice inferInstance
  obtain ⟨D, hD⟩ := common_divisor (Set.range fun c : Frame G => (orbitMatrix c.b).det)
  simp only [Set.forall_mem_range] at hD
  have dvd := (hD D).mp dvd_rfl
  obtain ⟨b, d, hb, hne⟩ := exists_orbit_basis G
  have hn : D ≠ 0 := ne_zero_of_dvd_ne_zero hne (dvd ⟨b, d, hb, hne⟩)
  have hex : ∃ c : Frame G, ¬D * u ∣ (orbitMatrix c.b).det := by
    by_contra! he
    have hu := (hD (D * u)).mpr he
    have he' : D * u ∣ D * 1 := by simpa using hu
    exact hp.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hn).mp he'))
  obtain ⟨c, hc⟩ := hex
  obtain ⟨z, hz⟩ := dvd c
  have hom := homogeneous_of_dvd (orbit_det_homogeneous c.hom) c.regular
    (show z ∣ (orbitMatrix c.b).det from ⟨D, hz.trans (mul_comm D z)⟩)
  refine ⟨c, z, hom, fun he => hc (hz.symm ▸ mul_dvd_mul dvd_rfl he), ?_, ?_⟩
  · have div (g : G) : substBy g D ∣ D :=
      (hD _).mpr fun t => (map_dvd (substBy g) (dvd t)).trans (det_transform_dvd g t.b)
    intro g
    have hh := map_dvd (substBy g) (div g⁻¹)
    rw [← substBy_mul, inv_mul_cancel, substBy_one] at hh
    apply (mul_dvd_mul_iff_left hn).mp
    have ht := det_transform_dvd g c.b
    rw [hz, map_mul] at ht
    exact (mul_dvd_mul hh dvd_rfl).trans ht
  · intro a j
    rw [hz, mul_comm D z]
    exact mul_dvd_mul dvd_rfl (common_cramer dvd c a j)

/-- For each prime polynomial over the prime field, some frame admits a nonzero homogeneous
invariant clearing its Cramer denominators and relatively prime to the prime's orbit product. -/
theorem exists_clear_frame (G : Gr) [Fintype G] [DecidableEq G] {u : S} (hp : Prime u) :
    ∃ (c : Frame G) (γ : S) (d : ℕ), γ ≠ 0 ∧ γ.IsHomogeneous d ∧ γ ∈ fixedRing G ∧
      IsRelPrime (orbitNorm G u) γ ∧ c.Clears γ := by
  obtain ⟨c, z, hz, hu, hd, hc⟩ := avoid_prime G hp
  refine ⟨c, orbitNorm G z, _, orbitNorm_ne_zero G (fun h => hu (h ▸ dvd_zero u)),
    orbitNorm_homogeneous G hz, orbitNorm_mem G z, norm_relPrime hp hu hd, ?_⟩
  intro a j
  exact (hc a j).trans (mul_dvd_mul (dvd_orbitNorm G z) dvd_rfl)

end MathlibExt.OrbitSeries
