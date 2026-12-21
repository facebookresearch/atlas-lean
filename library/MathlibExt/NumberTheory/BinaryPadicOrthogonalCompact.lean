/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Instances.Matrix
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Compactness of the binary p-adic orthogonal group

An integral point obstruction modulo the prime square bounds the anisotropic circle,
including at two. In the split case an isotropic coordinate takes every nonzero p-adic
value on explicit rotation matrices, contradicting boundedness on a compact set.

## References

* Keith Conrad, *Maximal compact subgroups of GLₙ(Qₚ)*, Theorems A.1–A.2, pp. 8–9,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/maxcompact.pdf>.
-/

namespace MathlibExt.NumberTheory

open Matrix Set Polynomial

private lemma nonsq {p : ℕ} [Fact p.Prime] (hp : p % 4 ≠ 1) : ¬IsSquare (-1 : ZMod (p^2)) := by
  have pr : p.Prime := Fact.out
  by_cases h : p=2
  · subst p; decide +revert
  · intro hq; have hw := ZMod.isSquare_neg_one_of_dvd (show p ∣ p^2 by simp [pow_two]) hq
    have : Fact (p ≠ 2) := ⟨h⟩
    have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hw
    have ho := pr.odd_of_ne_two h; obtain ⟨k,hk⟩ := ho; omega

private lemma small {p : ℕ} [Fact p.Prime] (hp : p % 4 ≠ 1) (x y : ℚ_[p]) (h : x ^ 2 + y ^ 2 = 1)
    (hle : ‖y‖ ≤ ‖x‖) : ‖x‖ ≤ 1 := by
  by_contra! H
  have hx : x ≠ 0 := by rintro rfl; rw [norm_zero] at H; linarith
  let u : ℤ_[p] := ⟨y/x,by
    change ‖y/x‖ ≤ 1; rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hx)).mpr hle⟩
  let v : ℤ_[p] := ⟨x⁻¹,by change ‖x⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ H.le⟩
  have hv : ‖v‖ < 1 := by change ‖x⁻¹‖ < 1; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ H
  obtain ⟨k,hk⟩ := (PadicInt.norm_lt_one_iff_dvd v).mp hv
  have he : u^2+1=v^2 := by
    apply PadicInt.coe_inj.mp; change (y/x)^2+1=(x⁻¹)^2; field_simp; linear_combination h
  let ρ := PadicInt.toZModPow (p := p) 2
  have hv2 : ρ (v^2) = 0 := by
    rw [hk,mul_pow,map_mul]; have hz : ρ ((p:ℤ_[p])^2)=0 := by
      rw [map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self]
    rw [hz,zero_mul]
  have hh := congrArg ρ he; rw [map_add,map_one,map_pow,hv2] at hh
  exact nonsq hp ⟨ρ u,by rw [← pow_two]; linear_combination -hh⟩
private lemma circle {p : ℕ} [Fact p.Prime] (hp : p % 4 ≠ 1) (x y : ℚ_[p]) (h : x ^ 2 + y ^ 2 = 1) :
    ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  rcases le_total ‖y‖ ‖x‖ with le|le
  · have H := small hp x y h le; exact ⟨H,le.trans H⟩
  · have H := small hp y x (by rwa [add_comm]) le; exact ⟨le.trans H,H⟩
private lemma sqrtNeg {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) : ∃ i : ℚ_[p], i^2 = -1 := by
  have pr : p.Prime := Fact.out
  have : Fact (p ≠ 2) := ⟨by intro e; subst p; norm_num at hp⟩
  obtain ⟨z,hz⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
  let a : ℤ_[p] := (z.val:ℕ)
  let f : (ℤ_[p])[X] := X^2+1
  have hzero : PadicInt.toZMod (a^2+1) = 0 := by
    simp [a,← hz,pow_two]
  have normlt {x : ℤ_[p]} (hh : PadicInt.toZMod x=0) : ‖x‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd x).mpr
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod]
    exact hh
  have hn : ‖a^2+1‖ < 1 := normlt hzero
  have uz : IsUnit a := by
    by_contra H; have hv := (PadicInt.norm_lt_one_iff_dvd a).mp ((PadicInt.not_isUnit_iff).mp H)
    have hz0 : z=0 := by
      obtain ⟨v,hv⟩ := hv; have hh := congrArg PadicInt.toZMod hv
      simpa [a] using hh
    simp [hz0] at hz
  have ut : IsUnit (2:ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]; have H : ¬‖(2:ℤ_[p])‖ < 1 := by
      rw [show (2:ℤ_[p])=(↑(2:ℕ)) by rfl,PadicInt.norm_natCast_lt_one_iff]; exact
        fun h ↦ (show p ≠ 2 from Fact.out) (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left
          pr.ne_one)
    exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt H)
  have normd : ‖f.derivative.aeval a‖=1 := by
    simpa [f,derivative_pow] using PadicInt.isUnit_iff.mp (ut.mul uz)
  obtain ⟨w,hw,-,-,-⟩ := hensels_lemma (p := p) (F := f) (a := a)
    (by rw [normd,one_pow]; simpa [f] using hn)
  refine ⟨w,?_⟩; have eq : w^2+1=0 := by simpa [f] using hw
  have H : w^2=(-1:ℤ_[p]) := eq_neg_of_add_eq_zero_left eq
  exact congrArg ((↑) : ℤ_[p] → ℚ_[p]) H

/-- **Compactness of the binary orthogonal group over the p-adic numbers.**
For prime $p$, the orthogonal group of $x^2+y^2$ over $\mathbb Q_p$ is compact exactly when
$p\not\equiv1\pmod4$. In that case each member is an orthogonal matrix over $\mathbb Z_p$,
viewed over $\mathbb Q_p$; its inverse, the transpose, is integral as well.

Source: Keith Conrad, *Maximal compact subgroups of GLₙ(Qₚ)*, Theorems A.1–A.2, pp. 8–9,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/maxcompact.pdf>. -/
public theorem binary_padic_orthogonal_compact (p : ℕ) [Fact p.Prime] :
    (IsCompact (Matrix.orthogonalGroup (Fin 2) ℚ_[p] : Set (Matrix (Fin 2) (Fin 2) ℚ_[p])) ↔
      p % 4 ≠ 1) ∧ (p % 4 ≠ 1 → ∀ A ∈ Matrix.orthogonalGroup (Fin 2) ℚ_[p],
        ∃ B ∈ Matrix.orthogonalGroup (Fin 2) ℤ_[p], B.map ((↑) : ℤ_[p] → ℚ_[p]) = A) := by
  let O : Set (Matrix (Fin 2) (Fin 2) ℚ_[p]) := Matrix.orthogonalGroup (Fin 2) ℚ_[p]
  have bound (hp : p % 4 ≠ 1) {A} (hA : A ∈ O) (i j : Fin 2) : ‖A i j‖ ≤ 1 := by
    have H := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℚ_[p]).mp hA) i) i
    have h : (A i 0)^2 + (A i 1)^2 = 1 := by
      simpa [Matrix.mul_apply,Fin.sum_univ_two,pow_two] using H
    have hh := circle hp _ _ h; fin_cases j <;> first | exact hh.1 | exact hh.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hc hp; obtain ⟨i,hi⟩ := sqrtNeg hp
    let φ (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) := ‖A 0 0 + i*A 0 1‖
    have hφ : Continuous φ := by dsimp [φ]; fun_prop
    obtain ⟨b,hb⟩ := hc.bddAbove_image hφ.continuousOn
    have pr : p.Prime := Fact.out
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (by exact_mod_cast pr.one_lt : (1:ℝ)<p)
    let c : ℚ_[p] := (p:ℚ_[p])⁻¹^n
    have hc0 : c ≠ 0 := pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr pr.ne_zero))
    have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
    let u := (c+c⁻¹)/2; let v := (c-c⁻¹)/(2*i)
    have hv : u^2+v^2=1 := by dsimp [u,v]; field_simp; linear_combination (c^4-2*c^2+1)*hi
    let A : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![u,v; -v,u]
    have hA : A ∈ O := by
      apply (Matrix.mem_orthogonalGroup_iff (Fin 2) ℚ_[p]).mpr
      ext a b; fin_cases a <;> fin_cases b
      · simpa [A,Matrix.mul_apply,Fin.sum_univ_two,← sq] using hv
      · simp [A,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
      · simp [A,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
      · simpa [A,Matrix.mul_apply,Fin.sum_univ_two,← sq] using (add_comm _ _).trans hv
    have val : φ A=‖c‖ := by
      apply congrArg norm; change u+i*v=c; dsimp [u,v]; field_simp; ring
    have hh := hb (show φ A ∈ φ '' O from ⟨A,hA,rfl⟩)
    rw [val,show ‖c‖=(p:ℝ)^n by simp [c]] at hh; linarith
  · intro hp; have cls : IsClosed O := by
      change IsClosed {A : Matrix (Fin 2) (Fin 2) ℚ_[p] | A ∈ Matrix.orthogonalGroup _ _}
      simp only [Matrix.mem_orthogonalGroup_iff]; apply isClosed_eq <;> fun_prop
    apply (isCompact_closedBall (0:ℚ_[p]) 1).matrix.of_isClosed_subset cls
    intro A hA i j; simpa [Metric.mem_closedBall,dist_zero_right] using bound hp hA i j
  · intro hp A hA; let B : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j ↦ ⟨A i j,bound hp hA i j⟩
    refine ⟨B,(Matrix.mem_orthogonalGroup_iff (Fin 2) ℤ_[p]).mpr ?_,rfl⟩; ext i j
    have H := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℚ_[p]).mp hA) i) j
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Matrix.one_apply,
      PadicInt.coe_add,PadicInt.coe_mul] at H ⊢
    by_cases e : i=j <;> simpa [B,e] using H

end MathlibExt.NumberTheory
