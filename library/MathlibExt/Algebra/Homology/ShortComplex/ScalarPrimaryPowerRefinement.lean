/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimaryCRTCoordinates
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarDivisibilityMaps

/-!
# Refinement of original primary-power CRT coordinates

Each larger pair of powers receives the smaller torsion and maps onto the
smaller coinvariants. The normalized charts commute with these maps because
their inverse torsion summands retain the original inclusions, and their
quotient coordinates retain the original projections. The two sets of Bezout
coefficients may differ; no coherence of the selected witnesses is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : C)

/-- Smaller nonnegative powers divide larger powers of the original integer. -/
theorem scalarPower_dvd_of_le (p : ℤ) {r R : ℕ} (h : r ≤ R) : p ^ r ∣ p ^ R := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨p ^ t, pow_add p r t⟩

/-- Two original power refinements give divisibility of their product. -/
theorem scalarPowerProduct_dvd_of_le (p q : ℤ) {r s R S : ℕ}
    (hr : r ≤ R) (hs : s ≤ S) : p ^ r * q ^ s ∣ p ^ R * q ^ S :=
  mul_dvd_mul (scalarPower_dvd_of_le p hr) (scalarPower_dvd_of_le q hs)

/-- The normalized torsion chart constructed from original coprime powers. -/
def scalarPrimaryTorsionCRT (p q : ℤ) (r s : ℕ) (h : IsCoprime p q) :
    kernel ((p ^ r * q ^ s) • 𝟙 M) ≅
      kernel (p ^ r • 𝟙 M) ⊞ kernel (q ^ s • 𝟙 M) :=
  scalarTorsionCRT M (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second
    (scalarPowerBezout_identity p q r s h)

/-- The normalized quotient chart constructed from original coprime powers. -/
def scalarPrimaryCoinvariantCRT (p q : ℤ) (r s : ℕ) (h : IsCoprime p q) :
    cokernel ((p ^ r * q ^ s) • 𝟙 M) ≅
      cokernel (p ^ r • 𝟙 M) ⊞ cokernel (q ^ s • 𝟙 M) :=
  scalarCoinvariantCRT M (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second
    (scalarPowerBezout_identity p q r s h)

/-- Refinement of both scalars commutes with the inverse normalized torsion chart. -/
@[reassoc] theorem scalarTorsionCRT_refinement {n m N K a b A B : ℤ}
    (hn : n ∣ N) (hm : m ∣ K) (h : a * n + b * m = 1) (H : A * N + B * K = 1) :
    (scalarTorsionCRT M n m a b h).inv ≫
        scalarTorsionInclusion M (mul_dvd_mul hn hm) =
      biprod.map (scalarTorsionInclusion M hn) (scalarTorsionInclusion M hm) ≫
        (scalarTorsionCRT M N K A B H).inv := by
  apply biprod.hom_ext'
  · apply (cancel_mono (kernel.ι ((N * K) • 𝟙 M))).1
    simp [Category.assoc, scalarTorsionCRT_inl_inv_ι]
  · apply (cancel_mono (kernel.ι ((N * K) • 𝟙 M))).1
    simp [Category.assoc, scalarTorsionCRT_inr_inv_ι]

/-- Refinement of both scalars commutes with the forward normalized quotient chart. -/
@[reassoc] theorem scalarCoinvariantCRT_refinement {n m N K a b A B : ℤ}
    (hn : n ∣ N) (hm : m ∣ K) (h : a * n + b * m = 1) (H : A * N + B * K = 1) :
    scalarCoinvariantReduction M (mul_dvd_mul hn hm) ≫
        (scalarCoinvariantCRT M n m a b h).hom =
      (scalarCoinvariantCRT M N K A B H).hom ≫
        biprod.map (scalarCoinvariantReduction M hn) (scalarCoinvariantReduction M hm) := by
  apply biprod.hom_ext
  · apply (cancel_epi (cokernel.π ((N * K) • 𝟙 M))).1
    simp [Category.assoc, scalarCoinvariantCRT_π_fst]
  · apply (cancel_epi (cokernel.π ((N * K) • 𝟙 M))).1
    simp [Category.assoc, scalarCoinvariantCRT_π_snd]

/-- The primary-power torsion inclusions retain their original component embeddings. -/
@[reassoc] theorem scalarPrimaryTorsionCRT_refinement (p q : ℤ) {r s R S : ℕ}
    (hr : r ≤ R) (hs : s ≤ S) (h : IsCoprime p q) :
    (scalarPrimaryTorsionCRT M p q r s h).inv ≫
        scalarTorsionInclusion M (scalarPowerProduct_dvd_of_le p q hr hs) =
      biprod.map (scalarTorsionInclusion M (scalarPower_dvd_of_le p hr))
          (scalarTorsionInclusion M (scalarPower_dvd_of_le q hs)) ≫
        (scalarPrimaryTorsionCRT M p q R S h).inv :=
  scalarTorsionCRT_refinement M _ _ _ _

/-- The primary-power quotient reductions retain their original component projections. -/
@[reassoc] theorem scalarPrimaryCoinvariantCRT_refinement (p q : ℤ) {r s R S : ℕ}
    (hr : r ≤ R) (hs : s ≤ S) (h : IsCoprime p q) :
    scalarCoinvariantReduction M (scalarPowerProduct_dvd_of_le p q hr hs) ≫
        (scalarPrimaryCoinvariantCRT M p q r s h).hom =
      (scalarPrimaryCoinvariantCRT M p q R S h).hom ≫
        biprod.map (scalarCoinvariantReduction M (scalarPower_dvd_of_le p hr))
          (scalarCoinvariantReduction M (scalarPower_dvd_of_le q hs)) :=
  scalarCoinvariantCRT_refinement M _ _ _ _

/-- Different Bezout choices give the same normalized torsion CRT chart. -/
theorem scalarTorsionCRT_independent {n m a b A B : ℤ}
    (h : a * n + b * m = 1) (H : A * n + B * m = 1) :
    scalarTorsionCRT M n m a b h = scalarTorsionCRT M n m A B H := by
  apply Iso.ext
  have hi := scalarTorsionCRT_refinement M (dvd_refl n) (dvd_refl m) h H
  simp only [scalarTorsionInclusion_refl, Category.comp_id] at hi
  have hm : biprod.map (𝟙 (kernel (n • 𝟙 M))) (𝟙 (kernel (m • 𝟙 M))) = 𝟙 _ := by
    apply biprod.hom_ext <;> simp
  rw [hm, Category.id_comp] at hi
  apply (cancel_mono (scalarTorsionCRT M n m A B H).inv).1
  calc
    (scalarTorsionCRT M n m a b h).hom ≫ (scalarTorsionCRT M n m A B H).inv =
        (scalarTorsionCRT M n m a b h).hom ≫ (scalarTorsionCRT M n m a b h).inv := by rw [hi]
    _ = 𝟙 _ := (scalarTorsionCRT M n m a b h).hom_inv_id
    _ = (scalarTorsionCRT M n m A B H).hom ≫ (scalarTorsionCRT M n m A B H).inv :=
      (scalarTorsionCRT M n m A B H).hom_inv_id.symm

/-- Different Bezout choices give the same normalized quotient CRT chart. -/
theorem scalarCoinvariantCRT_independent {n m a b A B : ℤ}
    (h : a * n + b * m = 1) (H : A * n + B * m = 1) :
    scalarCoinvariantCRT M n m a b h = scalarCoinvariantCRT M n m A B H := by
  apply Iso.ext
  have hi := scalarCoinvariantCRT_refinement M (dvd_refl n) (dvd_refl m) h H
  simp only [scalarCoinvariantReduction_refl, Category.id_comp] at hi
  have hm : biprod.map (𝟙 (cokernel (n • 𝟙 M))) (𝟙 (cokernel (m • 𝟙 M))) = 𝟙 _ := by
    apply biprod.hom_ext <;> simp
  simpa only [hm, Category.comp_id] using hi.symm

end CategoryTheory.ShortComplex
