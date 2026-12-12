/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic

namespace MetaMathlibExt
namespace DyadicMinimalModels
open WeierstrassCurve

/-- The four pairs of short coefficients, in isogeny-class order. -/
public def coefficients : Fin 4 → ℤ × ℤ := ![(-4,0),(-44,-112),(-44,112),(1,0)]
private def curve (i : Fin 4) : WeierstrassCurve ℤ :=
  ⟨0,0,0,(coefficients i).1,(coefficients i).2⟩
private def ds : Fin 4 → ℤ := ![4096,32768,32768,-64]
private lemma delta (i : Fin 4) : (curve i).Δ=ds i := by fin_cases i <;> decide +kernel
private lemma nz (i : Fin 4) : (curve i).Δ≠0 := by rw [delta]; fin_cases i <;> decide
private lemma cFour {a b : ℤ} : (⟨0,0,0,a,b⟩ : WeierstrassCurve ℤ).c₄= -48*a := by
  simp [c₄,b₂,b₄]; ring
private lemma cSix {a b : ℤ} : (⟨0,0,0,a,b⟩ : WeierstrassCurve ℤ).c₆= -864*b := by
  simp [c₆,b₂,b₄,b₆]; ring
private lemma noScale (E : WeierstrassCurve ℤ) : E.c₄ % 4 ≠ 0 ∨ E.c₄ % 16 = 0 := by
  by_cases h : Even E.a₁
  · obtain ⟨k,h⟩ := h; right; apply Int.emod_eq_zero_of_dvd
    rw [c₄,b₂,b₄,h]; exact ⟨(k^2+E.a₂)^2-3*(k*E.a₃+E.a₄),by ring⟩
  · obtain ⟨k,h⟩ := Int.not_even_iff_odd.mp h; left; rw [c₄,b₂,b₄,h]; ring_nf; omega
private lemma denBound {q : ℚ} {a b : ℤ} (h : (a : ℚ) = q ^ 12 * b) (hb : b ≠ 0)
    (small : b.natAbs ≤ 32768) : q.den ≤ 2 := by
  have eq : q^12=Rat.divInt a b := by
    rw [Rat.divInt_eq_div,eq_div_iff (Int.cast_ne_zero.mpr hb)]; exact h.symm
  have dv := Rat.den_dvd a b; rw [←eq,Rat.den_pow] at dv
  have dv' : q.den^12 ∣ b.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr dv)
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) dv'
  by_contra! bad; have h' := Nat.pow_le_pow_left (show 3≤q.den by omega) 12; omega
private lemma unitBound (i : Fin 4) (E : WeierstrassCurve ℤ) (q : ℚ) (qn : q ≠ 0)
    (hd : (E.Δ : ℚ) = q ^ 12 * (curve i).Δ) (hc : (E.c₄ : ℚ) = q ^ 4 * (curve i).c₄) : 1 ≤ |q| := by
  by_contra! bad
  have D := denBound hd (nz i) (by rw [delta]; fin_cases i <;> decide)
  have en := q.num_div_den; have dp := q.den_pos; have nq : q.num≠0 := Rat.num_ne_zero.mpr qn
  have bd : |(q.num:ℚ)| < q.den := by
    rw [←en,abs_div,abs_of_nonneg (by positivity : (0:ℚ)≤q.den)] at bad
    exact (div_lt_one (by positivity)).mp bad
  have a : |q.num|<(q.den:ℤ) := by exact_mod_cast bd
  obtain ⟨l,r⟩ := abs_lt.mp a
  have two : q.den=2 := by omega
  have n : q.num=1 ∨ q.num= -1 := by omega
  rw [delta] at hd
  rcases n with n|n <;> rw [two,n] at en <;> norm_num at en
  all_goals rw [←en] at hc hd; fin_cases i <;> norm_num [curve,coefficients,cFour,delta,ds] at hc hd
  all_goals
    first
    | have e : E.c₄=12 := by exact_mod_cast hc
      rcases noScale E with h|h <;> rw [e] at h <;> contradiction
    | have e : E.c₄=132 := by exact_mod_cast hc
      rcases noScale E with h|h <;> rw [e] at h <;> contradiction
    | have h : (E.Δ:ℚ)*64= -1 := by linarith
      have e : E.Δ*64= -1 := by exact_mod_cast h
      omega
private lemma same (E : WeierstrassCurve ℤ) (a b : ℤ)
    (h₁ : E.a₁ = 0 ∨ E.a₁ = 1) (h₂ : -1 ≤ E.a₂ ∧ E.a₂ ≤ 1) (h₃ : E.a₃ = 0 ∨ E.a₃ = 1)
    (h₄ : E.c₄ = -48 * a) (h₆ : E.c₆ = -864 * b) : E = ⟨0,0,0,a,b⟩ := by
  obtain ⟨A,B,C,D,F⟩ := E; change A=0 ∨ A=1 at h₁; change -1≤B ∧ B≤1 at h₂
  change C=0 ∨ C=1 at h₃
  have b2 : (A^2+4*B)^3%12=0 := by
    apply Int.emod_eq_zero_of_dvd; refine ⟨72*b+3*(A^2+4*B)*(2*D+A*C)-18*(C^2+4*F),?_⟩
    simp only [c₆,b₂,b₄,b₆] at h₆; linear_combination -h₆
  obtain ⟨l,r⟩ := h₂
  rcases h₁ with rfl|rfl <;> interval_cases B <;> norm_num at b2
  rcases h₃ with rfl|rfl <;> norm_num [c₄,c₆,b₂,b₄,b₆] at h₄ h₆
  · congr <;> omega
  · omega
private lemma bounds (i : Fin 4) (E : WeierstrassCurve ℤ) (C : VariableChange ℚ)
    (h : C • (curve i).map (Int.castRingHom ℚ) = E.map (Int.castRingHom ℚ)) :
    |(curve i).Δ|≤|E.Δ| ∧ (|E.Δ|=|(curve i).Δ| →
      (E.a₁=0 ∨ E.a₁=1) → (-1≤E.a₂ ∧ E.a₂≤1) → (E.a₃=0 ∨ E.a₃=1) → E=curve i) := by
  let q : ℚ := (C.u⁻¹ : ℚˣ)
  have hd : (E.Δ:ℚ)=q^12*(curve i).Δ := by
    have e := congrArg WeierstrassCurve.Δ h
    simpa only [variableChange_Δ,map_Δ,Int.coe_castRingHom,q] using e.symm
  have h₄ : (E.c₄:ℚ)=q^4*(curve i).c₄ := by
    have e := congrArg WeierstrassCurve.c₄ h
    simpa only [variableChange_c₄,map_c₄,Int.coe_castRingHom,q] using e.symm
  have h₆ : (E.c₆:ℚ)=q^6*(curve i).c₆ := by
    have e := congrArg WeierstrassCurve.c₆ h
    simpa only [variableChange_c₆,map_c₆,Int.coe_castRingHom,q] using e.symm
  have qa := unitBound i E q (Units.ne_zero C.u⁻¹) hd h₄
  have ab : |(E.Δ:ℚ)|=|q|^12*|((curve i).Δ:ℚ)| := by rw [hd,abs_mul,abs_pow]
  have pos : 0 < |((curve i).Δ:ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (nz i))
  constructor
  · exact_mod_cast (show |((curve i).Δ:ℚ)|≤|(E.Δ:ℚ)| by
      rw [ab]; exact le_mul_of_one_le_left pos.le (one_le_pow₀ qa))
  intro eq h1 h2 h3
  have e : |(E.Δ:ℚ)|=|((curve i).Δ:ℚ)| := by exact_mod_cast eq
  have p : |q|^12=1 := mul_right_cancel₀ pos.ne' (ab.symm.trans (e.trans (one_mul _).symm))
  have one : |q|=1 := by
    by_contra! h; have b := one_lt_pow₀ (lt_of_le_of_ne qa h.symm) (by decide : 12≠0); linarith
  rcases (abs_eq (by decide : (0:ℚ)≤1)).mp one with hq|hq <;> rw [hq] at h₄ h₆ <;> norm_num at h₄ h₆
  all_goals apply same E _ _ h1 h2 h3 <;> first | exact h₄.trans cFour | exact h₆.trans cSix

private def scaled (i : Fin 4) (m : ℤ) : WeierstrassCurve ℤ :=
  ⟨0,0,0,m^4*(coefficients i).1,m^6*(coefficients i).2⟩
private lemma modelScale (i : Fin 4) (m : ℤ) (hm : m ≠ 0) :
    ∃ C : VariableChange ℚ,
      C • (scaled i m).map (Int.castRingHom ℚ)=(curve i).map (Int.castRingHom ℚ) := by
  let u : ℚˣ := Units.mk0 (m:ℚ) (Int.cast_ne_zero.mpr hm)
  use ⟨u,0,0,0⟩; ext <;>
    simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,variableChange_a₆,
      scaled,curve,u,WeierstrassCurve.map,Int.cast_ne_zero.mpr hm]
private lemma deltaScale (i : Fin 4) (m : ℤ) : (scaled i m).Δ=m^12*(curve i).Δ := by
  simp only [scaled,curve,Δ,b₂,b₄,b₆,b₈]; ring
end DyadicMinimalModels
open DyadicMinimalModels WeierstrassCurve

/-- **Four reduced minimal models and the dyadic obstruction at conductor sixty-four.**
For the four short equations y²=x³+ax+b with (a,b) equal to (−4,0), (−44,−112), (−44,112)
and (1,0), the signed minimal discriminants are 4096, 32768, 32768 and −64. Every rational
admissible change to an integral equation has absolute discriminant at least this large.
At equality the target is the original equation if its first and third coefficients are zero
or one and its second coefficient is −1, 0 or 1. Dividing the invariants of the first three
models by weights 16 and 64 gives integer pairs (12,0), (132,1512) and (132,−1512), none
realizable by an integral equation. Replacing a,b by m⁴a,m⁶b with nonzero integer m multiplies
the discriminant by m¹² and leaves the same reduced minimum.

Source: J. E. Cremona, *Algorithms for Modular Elliptic Curves*, second edition,
[§§3.1–3.2, pp. 62–65](https://johncremona.github.io/book/fulltext/chapter3.pdf#page=2) and
[Table 1, p. 115](https://johncremona.github.io/book/fulltext/table1.pdf#page=7).
The table identifies the four curves at conductor 64; the obstruction and minimality are proved
for the equations, without assuming the table’s minimality or computing their conductors. -/
public theorem four_reduced_minimal_models_and_the_dyadic_obstruction_at_conductor_sixty_four :
    (∀ i : Fin 4,let (a,b) := coefficients i
      let W : WeierstrassCurve ℤ := ⟨0,0,0,a,b⟩
      W.Δ=![4096,32768,32768,-64] i ∧
      (∀ (E : WeierstrassCurve ℤ) (C : VariableChange ℚ),
        C • W.map (Int.castRingHom ℚ)=E.map (Int.castRingHom ℚ) →
        |W.Δ|≤|E.Δ| ∧ (|E.Δ|=|W.Δ| → (E.a₁=0 ∨ E.a₁=1) →
          (-1≤E.a₂ ∧ E.a₂≤1) → (E.a₃=0 ∨ E.a₃=1) → E=W)) ∧
      ∀ m : ℤ,m≠0 → let V : WeierstrassCurve ℤ := ⟨0,0,0,m^4*a,m^6*b⟩
        V.Δ=m^12*W.Δ ∧ ∃ C : VariableChange ℚ,
          C • V.map (Int.castRingHom ℚ)=W.map (Int.castRingHom ℚ)) ∧
    (∀ E : WeierstrassCurve ℤ,(E.c₄,E.c₆)∉([(12,0),(132,1512),(132,-1512)] : List (ℤ×ℤ))) := by
  refine ⟨fun i => ⟨delta i,bounds i,fun m h => ⟨deltaScale i m,modelScale i m h⟩⟩,?_⟩
  intro E h; simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases noScale E with b|b <;> rcases h with h|h|h <;> rw [h.1] at b <;> contradiction

end MetaMathlibExt
