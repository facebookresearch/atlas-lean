/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import MathlibExt.Analysis.Normed.Field.SpectralNormAlgEquiv
import Mathlib.Tactic

/-!
# Two Gaussian embeddings at the places above two, three and five

## References

* Keith Conrad, *Ostrowski for number fields*, §4.
-/

open Polynomial
namespace Padic

private lemma guard3 : ∀ y : ZMod 3, y^2≠ -1 := by decide

private lemma noRoot {p : ℕ} [Fact p.Prime] (small : p = 2 ∨ p = 3) (x : ℚ_[p]) : x^2≠ -1 := by
  intro e; have h := congrArg norm e
  rw [norm_pow,norm_neg,norm_one] at h
  let z : ℤ_[p] := ⟨x,by change ‖x‖≤1; nlinarith [norm_nonneg x]⟩
  have ez : z^2= -1 := Subtype.ext e
  rcases small with rfl|rfl
  · have E := congrArg (PadicInt.toZModPow (p := 2) 2) ez
    exact (by decide : ∀ y : ZMod 4, y^2≠ -1) _ (by simpa using E)
  · have E := congrArg (PadicInt.toZMod (p := 3)) ez
    exact guard3 _ (by simpa using E)

/-- **Conjugate Gaussian embeddings agree in norm at two and three but differ at five.**
Let $p$ be a prime and $L$ a normed field with an ultrametric norm which is a normed algebra over
$\mathbb{Q}_p$ and a normal extension of $\mathbb{Q}_p$; so the norm of $L$ extends the standard
$p$-adic norm of $\mathbb{Q}_p$ (with $\|p\| = 1/p$), not a rescaled one. Let $t \in L$ satisfy
$t^2 = -1$. If $p = 2$ or $p = 3$, then $\|a + bt\| = \|a - bt\|$ for all $a, b \in \mathbb{Q}_p$.
If $p = 5$, then either $\|2 + t\| = 1$ and $\|2 - t\| = 1/5$, or $\|2 + t\| = 1/5$ and
$\|2 - t\| = 1$.

Source: Keith Conrad, [*Ostrowski for number fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf), §4, p. 6, before Theorem 4.1. The extension to coefficients in $\mathbb{Q}_p$ and the explicit calculation with $2 \pm t$ are derived here. -/
public theorem gaussian_conjugate_padic_absolute_values_two_three_five (p : ℕ) [Fact p.Prime]
    {L : Type*} [NormedField L] [NormedAlgebra ℚ_[p] L] [IsUltrametricDist L] [Normal ℚ_[p] L]
    (t : L) (ht : t ^ 2 = -1) :
    ((p = 2 ∨ p = 3) → ∀ a b : ℚ_[p],
      ‖algebraMap ℚ_[p] L a+algebraMap ℚ_[p] L b*t‖=‖algebraMap ℚ_[p] L a-algebraMap ℚ_[p] L b*t‖) ∧
    (p=5 → (‖2+t‖=1 ∧ ‖2-t‖=1/5) ∨ (‖2+t‖=1/5 ∧ ‖2-t‖=1)) := by
  constructor
  · intro small a b; let f : ℚ_[p][X] := X^2+1
    have ir : Irreducible f := by
      apply irreducible_of_degree_le_three_of_not_isRoot (by
        have d : f.natDegree=2 := by dsimp [f]; compute_degree!
        rw [d]; decide)
      intro u h; apply noRoot small u; have E : u^2+1=0 := by simpa [f,IsRoot.def] using h
      linear_combination E
    have mon : f.Monic := by dsimp [f]; monicity!
    have m₁ := minpoly.eq_of_irreducible_of_monic ir (show aeval t f=0 by simp [f,ht]) mon
    have m₂ := minpoly.eq_of_irreducible_of_monic ir (show aeval (-t) f=0 by simp [f,ht]) mon
    obtain ⟨σ,hσ⟩ := (show IsConjRoot ℚ_[p] t (-t) from m₁.symm.trans m₂).exists_algEquiv
    let z := algebraMap ℚ_[p] L a+algebraMap ℚ_[p] L b*t
    have eq : σ z = algebraMap ℚ_[p] L a-algebraMap ℚ_[p] L b*t := by
      have S : σ t= -t := by rw [map_neg] at hσ; exact neg_eq_iff_eq_neg.mp hσ
      simp [z,S,sub_eq_add_neg]
    change ‖z‖= _
    rw [←eq,NormedAlgebra.norm_algEquiv]
  · rintro rfl
    have normC (j : ℕ) : ‖(j:L)‖=‖(j:ℚ_[5])‖ := by
      rw [←map_natCast (algebraMap ℚ_[5] L),norm_algebraMap']
    have five : ‖(5:L)‖=1/5 := by
      change ‖((5:ℕ):L)‖=_; rw [normC]; simpa using (Padic.norm_p (p := 5))
    have two : ‖(2:L)‖=1 := by
      change ‖((2:ℕ):L)‖=_; rw [normC]
      exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 5)).mpr (by decide : Nat.Coprime 5 2)
    have four : ‖(4:L)‖=1 := by
      change ‖((4:ℕ):L)‖=_; rw [normC]
      exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := 5)).mpr (by decide : Nat.Coprime 5 4)
    have T := congrArg norm ht; rw [norm_pow,norm_neg,norm_one] at T
    have nt : ‖t‖=1 := by nlinarith [norm_nonneg t]
    have A := IsUltrametricDist.norm_add_le_max (2:L) t
    have B := IsUltrametricDist.norm_add_le_max (2:L) (-t)
    rw [two,nt,max_self] at A; rw [two,norm_neg,nt,max_self,←sub_eq_add_neg] at B
    have C := IsUltrametricDist.norm_add_le_max (2+t) (2-t)
    rw [show (2+t)+(2-t)=4 by ring,four] at C
    have D : ‖2+t‖*‖2-t‖=1/5 := by rw [←norm_mul,show (2+t)*(2-t)=5 by linear_combination -ht,five]
    rcases le_total ‖2+t‖ ‖2-t‖ with le|le
    · rw [max_eq_right le] at C; rw [le_antisymm B C,mul_one] at D
      exact Or.inr ⟨D,le_antisymm B C⟩
    · rw [max_eq_left le] at C; rw [le_antisymm A C,one_mul] at D
      exact Or.inl ⟨le_antisymm A C,D⟩

end Padic
