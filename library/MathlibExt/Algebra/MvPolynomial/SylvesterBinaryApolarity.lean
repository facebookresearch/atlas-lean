/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Sylvester's apolarity criterion for complex binary forms -/

public section
namespace MvPolynomial
namespace BinaryApolarity
open Finset
private abbrev P := MvPolynomial (Fin 2) ℂ
private noncomputable abbrev L (a b : ℂ) : P := C a * X 0 + C b * X 1
private noncomputable abbrev D (a b : ℂ) : P →ₗ[ℂ] P :=
  b • (pderiv 0).toLinearMap - a • (pderiv 1).toLinearMap

private lemma act (a b : ℂ) (F : P) : D a b F = C b * pderiv 0 F - C a * pderiv 1 F := by
  simp [D, C_mul']

private lemma homL (a b : ℂ) : (L a b).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)

private lemma homD {d : ℕ} {F : P} (hF : F.IsHomogeneous (d + 1)) (a b : ℂ) :
    (D a b F).IsHomogeneous d := by
  rw [act]; exact ((hF.pderiv (i := 0)).C_mul b).sub ((hF.pderiv (i := 1)).C_mul a)

private lemma diff_power (a b u v c : ℂ) (d : ℕ) :
    D a b (C c * L u v ^ (d + 1)) = C (c * ((d + 1 : ℕ) : ℂ) * (b * u - a * v)) * L u v ^ d := by
  rw [act]; simp only [pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel]
  have px : pderiv 0 (L u v) = C u := by simp [L, pderiv_X]
  have py : pderiv 1 (L u v) = C v := by simp [L, pderiv_X]
  rw [px, py]; simp only [map_mul, map_sub, C_eq_natCast]; ring

-- In degree d, the kernel of a single factor consists of multiples of its dual power.
-- Euler's identity recovers F from one of its derivatives, without assuming an affine chart.
private lemma kernel (a b : ℂ) (nz : a ≠ 0 ∨ b ≠ 0) {d : ℕ} (F : P)
    (hF : F.IsHomogeneous d) (h : D a b F = 0) : ∃ c : ℂ, F = C c * L a b ^ d := by
  induction d generalizing F with
  | zero =>
    refine ⟨F.coeff 0, ?_⟩; simpa using totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr hF)
  | succ d ih =>
    have comm (i : Fin 2) : D a b (pderiv i F) = 0 := by
      have e := congrArg (pderiv i) h; simp only [act, map_sub, pderiv_C_mul, map_zero] at e ⊢
      simpa only [pderiv_comm i 0 F, pderiv_comm i 1 F] using e
    have euler := hF.sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at euler
    have dep := sub_eq_zero.mp ((act a b F).symm.trans h)
    let n : ℂ := d + 1
    have nn : n ≠ 0 := by dsimp [n]; exact_mod_cast Nat.succ_ne_zero d
    have solve (s c : ℂ) (sn : s ≠ 0)
        (eq : C (n * s) * F = C c * L a b ^ (d + 1)) : ∃ k : ℂ, F = C k * L a b ^ (d + 1) := by
      refine ⟨c / (n * s), ?_⟩; apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero nn sn))
      rw [eq, ← mul_assoc, ← map_mul]; congr 2; field_simp
    rcases nz with ha | hb
    · obtain ⟨c, eq⟩ := ih (pderiv 0 F) hF.pderiv (comm 0)
      apply solve a c ha
      calc C (n * a) * F = C a * (((d + 1 : ℕ) : P) * F) := by simp [n, map_mul]; ring
           _ = L a b * pderiv 0 F := by
             rw [← euler]; dsimp [L]; linear_combination -(X (1 : Fin 2)) * (sub_eq_zero.mpr dep)
           _ = _ := by rw [eq, pow_succ]; ring
    · obtain ⟨c, eq⟩ := ih (pderiv 1 F) hF.pderiv (comm 1)
      apply solve b c hb
      calc C (n * b) * F = C b * (((d + 1 : ℕ) : P) * F) := by simp [n, map_mul]; ring
           _ = L a b * pderiv 1 F := by
             rw [← euler]; dsimp [L]; linear_combination (X (0 : Fin 2)) * (sub_eq_zero.mpr dep)
           _ = _ := by rw [eq, pow_succ]; ring

private noncomputable abbrev iter {r : ℕ} (u v : Fin r → ℂ) (F : P) :=
  (List.ofFn fun i ↦ (u i, v i)).foldl (fun G z ↦ D z.1 z.2 G) F

private lemma criterion {r d : ℕ} (hr : r ≤ d) (u v : Fin r → ℂ)
    (nz : ∀ i, u i ≠ 0 ∨ v i ≠ 0) (dist : ∀ i j, i ≠ j → v i * u j - u i * v j ≠ 0)
    (F : P) (hF : F.IsHomogeneous d) : iter u v F = 0 ↔
      ∃ c : Fin r → ℂ, F = ∑ i, C (c i) * L (u i) (v i) ^ d := by
  induction r generalizing d F with
  | zero => simp [iter, List.ofFn_zero]
  | succ r ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    let a := u 0; let b := v 0
    let U (i : Fin r) := u i.succ; let V (i : Fin r) := v i.succ
    let t (i : Fin r) := ((k + 1 : ℕ) : ℂ) * (b * U i - a * V i)
    have tn (i) : t i ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
      (dist 0 i.succ (Fin.succ_ne_zero i).symm)
    have zero (c : ℂ) : D a b (C c * L a b ^ (k + 1)) = 0 := by
      rw [diff_power]; simp [mul_comm b a]
    have summ (c : Fin r → ℂ) :
        D a b (∑ i, C (c i) * L (U i) (V i) ^ (k + 1)) =
          ∑ i, C (c i * t i) * L (U i) (V i) ^ k := by
      rw [map_sum]; apply sum_congr rfl; intro i _; rw [diff_power, mul_assoc]
    have tail := ih (d := k) (by omega) U V (fun i ↦ nz i.succ)
      (fun i j ne ↦ dist _ _ (fun eq ↦ ne (Fin.succ_injective _ eq))) (D a b F) (homD hF a b)
    change (List.ofFn _).foldl _ F = 0 ↔ _; rw [List.ofFn_succ, List.foldl_cons]
    change iter U V (D a b F) = 0 ↔ _; rw [tail]
    constructor
    · rintro ⟨c, hc⟩
      let w (i) := c i / t i
      let G := ∑ i, C (w i) * L (U i) (V i) ^ (k + 1)
      have gh : G.IsHomogeneous (k + 1) := IsHomogeneous.sum _ _ _ fun i _ ↦
        (show (L (U i) (V i) ^ (k + 1)).IsHomogeneous (k + 1) by
          simpa using (homL _ _).pow (k + 1)).C_mul _
      have same : D a b (F - G) = 0 := by
        rw [map_sub, hc, summ, sub_eq_zero]; apply sum_congr rfl; intro i _
        rw [show w i * t i = c i from div_mul_cancel₀ _ (tn i)]
      obtain ⟨h, eh⟩ := kernel a b (nz 0) (F - G) (hF.sub gh) same
      refine ⟨Fin.cons h w, ?_⟩; rw [Fin.sum_univ_succ]
      simpa [U, V, G, a, b] using sub_eq_iff_eq_add.mp eh
    · rintro ⟨c, hc⟩; refine ⟨fun i ↦ c i.succ * t i, ?_⟩
      rw [Fin.sum_univ_succ] at hc; rw [hc, map_add, zero, zero_add]; apply summ

end BinaryApolarity

/-- **Sylvester's apolarity criterion for binary forms.** Let $F$ be a complex homogeneous
binary polynomial of degree $d$ and let $(u_i:v_i)$ be $r\le d$ distinct projective directions.
Then $F$ is a complex linear combination of the prescribed $(u_ix+v_iy)^d$ if and only if
applying all the operators $v_i\partial_x-u_i\partial_y$ to $F$ gives zero. The coefficients
of the combination may vanish. No slope coordinate is required.

Source: B. Reznick, *On the length of binary forms*, in *Quadratic and Higher Degree Forms*
(2013), pp. 207–232,
[chapter DOI](https://doi.org/10.1007/978-1-4614-7488-3_8), read in
[arXiv:1007.5485v1](https://arxiv.org/pdf/1007.5485v1), §2, Theorem 2.1, (2.1)–(2.4), p. 4,
and the differential-operator reformulation on p. 6. Reznick attributes the theorem to
Sylvester (1851, not read). The empty family is also proved here. -/
theorem sylvester_binary_apolarity {d r : ℕ} (hr : r ≤ d) (u v : Fin r → ℂ)
    (nz : ∀ i, u i ≠ 0 ∨ v i ≠ 0) (distinct : ∀ i j, i ≠ j → v i * u j - u i * v j ≠ 0)
    (F : MvPolynomial (Fin 2) ℂ) (hF : F.IsHomogeneous d) :
    ((List.ofFn fun i ↦ (u i, v i)).foldl (fun G z ↦
      C z.2 * pderiv 0 G - C z.1 * pderiv 1 G) F = 0) ↔
      ∃ c : Fin r → ℂ, F = ∑ i, C (c i) * (C (u i) * X 0 + C (v i) * X 1) ^ d := by
  simpa only [BinaryApolarity.iter, BinaryApolarity.act] using
    BinaryApolarity.criterion hr u v nz distinct F hF

end MvPolynomial
