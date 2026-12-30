/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.DirichletCoefficients
public import MathlibExt.NumberTheory.DirichletCharacter.QuadraticCharacterAux
public import Mathlib.NumberTheory.LSeries.Basic
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticReciprocityBridgeNeg
import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The absolutely convergent Dirichlet product of the twisted principal form

Before passing to the limit at one, the representation identity computes the completed series
coefficient by coefficient. The class number used in this step is that of the untwisted form.
-/

namespace MetaMathlibExt.StarkHeegner

private theorem twist_character {D : ℤ} (hD : D < -4) (h4 : D % 4 = 1)
    {k : ℕ} (hk : k = 21 ∨ k = 33) (n : ℕ) :
    kroneckerSym ((k : ℤ) * D) n = jacobiSym (n : ℤ) k * kroneckerSym D n := by
  have hne : (k : ℤ) * D ≠ -1 := by rcases hk with rfl | rfl <;> omega
  induction n using Nat.recOnMul with
  | zero =>
    rw [kroneckerSym_zero, kroneckerSym_zero]
    have ha : ((k : ℤ) * D).natAbs ≠ 1 := by rcases hk with rfl | rfl <;> omega
    simp [ha, show D.natAbs ≠ 1 by omega]
  | one => simp [kroneckerSym_one]
  | prime p hp =>
    rcases eq_or_ne p 2 with rfl | h2
    · rw [kroneckerSym_two, kroneckerSym_two]
      rcases hk with rfl | rfl
      · norm_num [kroneckerAtTwo, show jacobiSym 2 21 = -1 by decide +kernel]
        split_ifs <;> omega
      · norm_num [kroneckerAtTwo, show jacobiSym 2 33 = 1 by decide +kernel]
        split_ifs <;> omega
    · have hkp := jacobiSym_natAbs_eq_kroneckerSym_of_prime_ne_two_of_one_mod_four
        (k : ℤ) p hp h2 (by rcases hk with rfl | rfl <;> decide)
      rw [Int.natAbs_natCast, kroneckerSym_eq_jacobiSym_of_prime_ne_two _ _ hp h2] at hkp
      rw [kroneckerSym_eq_jacobiSym_of_prime_ne_two _ _ hp h2, jacobiSym.mul_left,
        kroneckerSym_eq_jacobiSym_of_prime_ne_two _ _ hp h2, hkp]
  | mul a b ha hb =>
    rw [kroneckerSym_mul _ hne, kroneckerSym_mul _ (by omega : D ≠ -1), Nat.cast_mul,
      jacobiSym.mul_left, ha, hb]
    ring

/-- **Twisted Dirichlet product for one reduced class.** Suppose $D=1-4c<-4$ is fundamental
and $h(D)=1$. For $k\in\{21,33\}$ and $\Re(s)>1$, the product $L(s,\chi_k)L(s,\chi_{kD})$
is the Dirichlet series whose $n$th coefficient is $\chi_k(n)/2$ times the number of integral
representations of $n$ by $x^2+xy+cy^2$; here $\chi_k(n)=(n/k)$ and $\chi_{kD}(n)=(kD/n)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§3, Theorem 17.3)][openmaths2026classnumbersi]. -/
public theorem twisted_product_coefficients {c k : ℕ} (hc : 1 < c) (hk : k = 21 ∨ k = 33)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ) / 2 *
      Nat.card {z : ℤ × ℤ // z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2 = n}) s
      (LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) s *
        LSeries (fun n ↦ (kroneckerSym ((k : ℤ) * (1 - 4 * (c : ℤ))) n : ℂ)) s) := by
  let D := 1 - 4 * (c : ℤ)
  let f := fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)
  let g := fun n ↦ (kroneckerSym ((k : ℤ) * D) n : ℂ)
  have htw (n : ℕ) : g n = f n * (kroneckerSym D n : ℂ) := by
    dsimp only [f, g]
    exact_mod_cast twist_character (by dsimp [D]; omega : D < -4) (by dsimp [D]; omega) hk n
  have hfb (n : ℕ) : ‖f n‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (n : ℤ) k with h | h | h <;> norm_num [f, h]
  obtain ⟨χ, hχ, -⟩ := quadraticDirichletCharacter D hf
  have hgb (n : ℕ) : ‖g n‖ ≤ 1 := by
    have hDN : NeZero D.natAbs := ⟨by dsimp [D]; omega⟩
    let ψ : DirichletCharacter ℂ D.natAbs := χ.ringHomComp (Int.castRingHom ℂ)
    have he : ψ n = (kroneckerSym D n : ℂ) := by simp [ψ, hχ]
    rw [htw, norm_mul, ← he]
    simpa using mul_le_mul (hfb n) (DirichletCharacter.norm_le_one ψ n) (norm_nonneg _) zero_le_one
  have hfs := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hfb n) hs
  have hgs := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hgb n) hs
  refine (LSeriesHasSum_congr _ _ ?_).mp (hfs.LSeriesHasSum.convolution hgs.LSeriesHasSum)
  intro n hn
  have hrep := congrArg (fun z : ℤ ↦ (z : ℂ))
    (principal_count_eq_divisor_sum (Nat.pos_of_ne_zero hn) hc hf hone)
  push_cast at hrep
  rw [LSeries.convolution_def]
  change (∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2) = f n / 2 * _
  rw [hrep]
  have hcoeff (z : ℕ × ℕ) (hz : z ∈ n.divisorsAntidiagonal) :
      f z.1 * g z.2 = f n * kroneckerSym D z.2 := by
    have hm := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [htw, ← mul_assoc]
    congr 1
    dsimp only [f]
    rw [← Int.cast_mul, ← jacobiSym.mul_left, ← Nat.cast_mul, hm]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal' (fun _ v ↦ (kroneckerSym D v : ℂ))]
  ring

end MetaMathlibExt.StarkHeegner
