/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.States.Pure.Qubit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Optimal global fidelity for universal qubit cloning

All output qubits must pass a single test for the full target tensor power.

## i. Overview

Given $N$ copies of an unknown pure qubit, one channel must produce $M\ge N$ output qubits.
For each input $p$ the score is the joint Born probability of the projector onto $p^{\otimes M}$.
The figure of merit is the **infimum over all pure inputs**. Its greatest value over channels is
$(N+1)/(M+1)$, and one channel attains this same probability on every input. The score is not
the fidelity of a randomly selected output qubit.

## ii. Key results

* `WernerCloning.globalFidelity` and `WernerCloning.worstFidelity` define the two scores.
* `WernerCloning.symmetricCloner` is trace-preserving on the full input space, not only on
  symmetric inputs. `WernerCloning.symmetricCloner_on_copies` identifies its output density matrix.
* `WernerCloning.optimal_global_cloning` gives the greatest worst-case score over all joint CPTP
  maps and gives the conditional score of the attaining map for each pure input.

## iii. Table of contents

* A. Tensor powers and the symmetric projector
* B. A probability law resolving the symmetric projector
* C. A dimension bound without restricting the channel
* D. The symmetric cloning map on the full matrix algebra
* E. Global tests and their optimum

## iv. References

R. F. Werner, *Optimal Cloning of Pure States*, [DOI](https://doi.org/10.1103/PhysRevA.58.1827),
read in [arXiv:quant-ph/9804001v1](https://arxiv.org/pdf/quant-ph/9804001v1), (2.1) and
(3.1)–(3.2), p. 5; (3.3)–(3.5), p. 6; and §4, theorem and proof, pp. 9–10. Werner optimizes the
worst-case global fidelity in every finite single-particle dimension and proves uniqueness on the
symmetric input space. Here the single-particle dimension is two; no uniqueness on the full
input space or local-fidelity result is asserted. The full-domain extension is defined here.
-/

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory Finset WithLp
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate

namespace WernerCloning

/-! ## A. Tensor powers and the symmetric projector -/

/-- Complex matrices on finite coordinate spaces. -/
private abbrev M (A B : Type*) :=
  Matrix A B ℂ

/-- Computational register indexed by the positions carrying a one. -/
private abbrev Words (n : ℕ) :=
  Finset (Fin n)

/-- Weight labels of a qubit register, with their binomial multiplicities. -/
private structure Reg (n : ℕ) (X : Type*) [Fintype X] where
  w : X → ℕ
  leN (x : X) : w x ≤ n
  count (i : ℕ) : (univ.filter fun x ↦ w x = i).card = n.choose i

private lemma fc {I : Type*} [Fintype I] (i : ℕ) :
    (univ.filter fun x : Finset I ↦ x.card = i).card = (Fintype.card I).choose i := by
  classical
  rw [← Finset.card_univ, ← Finset.card_powersetCard]; congr 1; ext; simp

/-- Weight distribution of one block of computational words. -/
private def oneReg (n : ℕ) : Reg n (Words n) where
  w x := x.card
  leN x := by simpa using x.card_le_univ
  count i := by rw [fc]; simp

/-- Weight distribution after splitting the qubits into two labelled blocks. -/
private def joinReg (n k : ℕ) : Reg (n + k) (Words n × Words k) where
  w x := x.1.card + x.2.card
  leN x := Nat.add_le_add ((oneReg n).leN x.1) ((oneReg k).leN x.2)
  count i := by
    let e : (Words n × Words k) ≃ Finset (Fin n ⊕ Fin k) := Finset.sumEquiv.symm.toEquiv
    have h (x : Words n × Words k) : (e x).card = x.1.card + x.2.card := card_disjSum ..
    calc
      _ = (univ.filter fun y : Finset (Fin n ⊕ Fin k) ↦ y.card = i).card := by
        rw [← Finset.card_map (f := e.toEmbedding)]; congr 1; ext y
        obtain ⟨x, rfl⟩ := e.surjective y; simp [h]
      _ = _ := by rw [fc]; simp

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

omit [DecidableEq X] in
private lemma shellSum (R : Reg n X) (f : ℕ → ℂ) :
    ∑ x, f (R.w x) = ∑ i ∈ range (n + 1), (n.choose i : ℂ) * f i := by
  have h : ∀ x ∈ (univ : Finset X), R.w x ∈ range (n + 1) := fun x _ ↦
    mem_range.mpr (by have := R.leN x; omega)
  rw [← Finset.sum_fiberwise_of_maps_to h]; apply Finset.sum_congr rfl; intro i _
  calc
    _ = ∑ x ∈ univ.filter (fun x ↦ R.w x = i), f i :=
      Finset.sum_congr rfl fun x hx ↦ congrArg f (mem_filter.mp hx).2
    _ = _ := by simp [R.count]

/-- Common tensor-power amplitude of words of Hamming weight $i$ in $n$ qubits. -/
private def amp (n i : ℕ) (a b : ℂ) :=
  b ^ i * a ^ (n - i)

/-- Normalized tensor power in the supplied register coordinates. -/
private def copies (R : Reg n X) (p : Ket Qubit) : Ket X where
  vec x := amp n (R.w x) (p 0) (p 1)
  normalized' := by
    simp only [amp, norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm _ 2]
    have hn := p.normalized'; rw [Fin.sum_univ_two] at hn
    change ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 = 1 at hn
    have hc :=
      shellSum R (fun i ↦ ((‖p 1‖ ^ 2 : ℝ) : ℂ) ^ i * ((‖p 0‖ ^ 2 : ℝ) : ℂ) ^ (n - i))
    have ha := add_pow ((‖p 1‖ ^ 2 : ℝ) : ℂ) ((‖p 0‖ ^ 2 : ℝ) : ℂ) n
    simp only [← mul_assoc, mul_comm _ (n.choose _ : ℂ)] at ha
    have hh : ((‖p 1‖ ^ 2 : ℝ) : ℂ) + ((‖p 0‖ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by linarith : ‖p 1‖ ^ 2 + ‖p 0‖ ^ 2 = 1)
    rw [hh, one_pow] at ha; simp only [mul_assoc] at ha
    have hreal : ∑ x, (‖p 1‖ ^ 2) ^ (R.w x) * (‖p 0‖ ^ 2) ^ (n - R.w x) = 1 := by
      exact_mod_cast (hc.trans ha.symm)
    simpa only [pow_mul] using hreal

/-- Average within each weight layer, i.e. the projection onto the uniform Dicke vectors. -/
private def proj (R : Reg n X) : M X X :=
  .of fun i j ↦ if R.w j = R.w i then (n.choose (R.w i) : ℂ)⁻¹ else 0

omit [DecidableEq X] in
private lemma cp (R : Reg n X) (i : X) : (n.choose (R.w i) : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.choose_pos (R.leN i)).ne'

omit [DecidableEq X] in
private lemma herm (R : Reg n X) : (proj R).IsHermitian := by
  ext i j
  by_cases h : R.w i = R.w j <;> simp [proj, h, Ne.symm, conjTranspose_apply]

omit [DecidableEq X] in
private lemma fixes (R : Reg n X) (f : ℕ → ℂ) (i : X) :
    ∑ j, proj R i j * f (R.w j) = f (R.w i) := by
  simp only [proj, of_apply, ite_mul, zero_mul]; rw [← Finset.sum_filter]
  calc
    _ = ∑ j ∈ univ.filter (fun j ↦ R.w j = R.w i), (n.choose (R.w i) : ℂ)⁻¹ * f (R.w i) :=
      Finset.sum_congr rfl fun j h ↦ by rw [(mem_filter.mp h).2]
    _ = _ := by simp [R.count, nsmul_eq_mul, cp R i]

omit [DecidableEq X] in
private lemma idem (R : Reg n X) : proj R * proj R = proj R := by
  ext i j
  exact fixes R (fun u ↦ if R.w j = u then (n.choose u : ℂ)⁻¹ else 0) i

omit [DecidableEq X] in
private lemma pos (R : Reg n X) : (proj R).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (proj R); rwa [(herm R).eq, idem] at hh

private lemma cmp (R : Reg n X) : (1 - proj R).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (1 - proj R)
  simpa [conjTranspose_sub, (herm R).eq, sub_mul, mul_sub, idem] using hh

omit [DecidableEq X] in
private lemma traceP (R : Reg n X) : (proj R).trace = (n + 1 : ℂ) := by
  change (∑ i, if R.w i = R.w i then (n.choose (R.w i) : ℂ)⁻¹ else 0) = _
  simp only [ite_true]; rw [shellSum R (fun u ↦ (n.choose u : ℂ)⁻¹)]
  calc
    _ = ∑ i ∈ range (n + 1), (1 : ℂ) :=
      Finset.sum_congr rfl fun i hi ↦
        mul_inv_cancel₀
          (by
            exact_mod_cast (Nat.choose_pos (by have := mem_range.mp hi; omega : i ≤ n)).ne')
    _ = _ := by simp

omit [DecidableEq X] in
private lemma fixes_vec (R : Reg n X) (p : Ket Qubit) :
    proj R *ᵥ (copies R p) = (copies R p : X → ℂ) :=
  funext (fixes R (fun u ↦ amp n u (p 0) (p 1)))

/-- Rank-one density matrix of the tensor-power ket. -/
private def rho (R : Reg n X) (p : Ket Qubit) :=
  (MState.pure (copies R p)).m

private lemma rho_eq (R : Reg n X) (p : Ket Qubit) :
    rho R p = vecMulVec (copies R p) (star (copies R p : X → ℂ)) :=
  rfl

private lemma fixes_rho (R : Reg n X) (p : Ket Qubit) : proj R * rho R p = rho R p := by
  rw [rho_eq, mul_vecMulVec, fixes_vec]

private lemma fixes_rho' (R : Reg n X) (p : Ket Qubit) : rho R p * proj R = rho R p := by
  have hh := congrArg conjTranspose (fixes_rho R p)
  simpa only [conjTranspose_mul, (herm R).eq,
    show (rho R p)ᴴ = rho R p from (MState.pure _).Hermitian.eq] using hh

private lemma rho_idem (R : Reg n X) (p : Ket Qubit) : rho R p * rho R p = rho R p := by
  rw [rho_eq, vecMulVec_mul_vecMulVec]
  have he : star ((copies R p) : X → ℂ) ⬝ᵥ (copies R p : X → ℂ) = 1 :=
    Braket.dot_self_eq_one _
  rw [he, one_smul]

private lemma rho_le (R : Reg n X) (p : Ket Qubit) : rho R p ≤ proj R := by
  change (proj R - rho R p).PosSemidef
  have h := posSemidef_conjTranspose_mul_self (proj R - rho R p)
  simpa [conjTranspose_sub, (herm R).eq,
    show (rho R p)ᴴ = rho R p from (MState.pure _).Hermitian.eq, sub_mul, mul_sub, idem,
    fixes_rho, fixes_rho', rho_idem] using h

/-! ## B. A probability law resolving the symmetric projector -/

/-- Cyclic phase labels for averaging powers of degree at most $m$. -/
private abbrev Z (m : ℕ) :=
  ZMod (m + 1)

/-- Continuous radial test functions indexed by a phase label. -/
private abbrev Fun (m : ℕ) :=
  Z m → C(ℝ, ℂ)

/-- Average uniformly over phase labels and over the unit interval. -/
private def av (m : ℕ) : Fun m →ₗ[ℂ] ℂ where
  toFun f := (m + 1 : ℂ)⁻¹ * (∑ j, ∫ u in (0 : ℝ)..1, f j u)
  map_add' f
    g := by
    simp only [Pi.add_apply, ContinuousMap.add_apply,
      intervalIntegral.integral_add ((f _).continuous.intervalIntegrable ..)
          ((g _).continuous.intervalIntegrable ..),
      Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [intervalIntegral.integral_const_mul, ← Finset.mul_sum]; ring

/-- Unit complex phase of a cyclic label. -/
private def root {m : ℕ} (j : Z m) : ℂ :=
  ZMod.stdAddChar j

private lemma root_norm {m : ℕ} (j : Z m) : ‖root j‖ = 1 := by
  simp [root, ZMod.stdAddChar_apply]

-- The phase count exceeds the absolute value of every weight difference,
-- so distinct weights cannot alias.
private lemma root_orth {m : ℕ} {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    ∑ j : Z m, (root j) ^ a * star ((root j) ^ b) = if a = b then (m + 1 : ℂ) else 0 := by
  have eqn (j : Z m) :
    root j ^ a * star (root j ^ b) = ZMod.stdAddChar (((a : Z m) - (b : Z m)) * j) := by
    rw [sub_mul, AddChar.map_sub_eq_div, ← nsmul_eq_mul, ← nsmul_eq_mul,
      AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, div_eq_mul_inv]
    congr 1; change star ((ZMod.stdAddChar j) ^ b) = _
    change star (root j ^ b) = (root j ^ b)⁻¹
    simp [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_pow, root_norm]
  simp_rw [eqn]; by_cases h : a = b
  · subst b; simp [ZMod.card, Z]
  · have hh : (a : Z m) ≠ (b : Z m) := by
      intro e; apply h
      simpa only [ZMod.val_natCast_of_lt (by omega : a < m + 1),
        ZMod.val_natCast_of_lt (by omega : b < m + 1)] using congrArg ZMod.val e
    rw [ite_eq_right h]
    exact
      AddChar.sum_eq_zero_of_ne_one
        (ZMod.isPrimitive_stdAddChar (m + 1) (sub_ne_zero.mpr hh))

private lemma beta (n a : ℕ) (h : a ≤ n) :
    (∫ x : ℝ in 0..1, (x : ℂ) ^ a * (1 - (x : ℂ)) ^ (n - a)) =
      (n + 1 : ℂ)⁻¹ * (n.choose a : ℂ)⁻¹ := by
  have eqn :
    (∫ x : ℝ in 0..1, (x : ℂ) ^ a * (1 - (x : ℂ)) ^ (n - a)) =
      Complex.betaIntegral ((a : ℂ) + 1) (((n - a : ℕ) : ℂ) + 1) :=
    by simp [Complex.betaIntegral, Complex.cpow_natCast]
  rw [eqn,
    Complex.betaIntegral_eq_Gamma_mul_div _ _
      (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
      (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)]
  have hc : (a : ℂ) + 1 + (((n - a : ℕ) : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) + 1 := by
    push_cast [h]; ring
  rw [hc, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Nat.factorial_succ]
  push_cast
  have hne : (n.choose a : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  field_simp [hne]
  exact_mod_cast
    (by nlinarith only [Nat.choose_mul_factorial_mul_factorial h] :
      a.factorial * (n - a).factorial * n.choose a = n.factorial)

/-- Nonnegative radial factor for a weight layer of the tensor power. -/
private def rad (n w : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt u) ^ w * (Real.sqrt (1 - u)) ^ (n - w)

private lemma rad_cont (n w : ℕ) : Continuous (rad n w) :=
  (Real.continuous_sqrt.pow w).mul
    ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).pow _)

/-- One entry of the ensemble projector as a continuous radial function per phase. -/
private def atom (m n a b : ℕ) : Fun m := fun (j : Z m) ↦
  ⟨fun u : ℝ ↦
    (rad n a u : ℂ) * (rad n b u : ℂ) * (root (m := m) j ^ a * star (root (m := m) j ^ b)),
    ((Complex.continuous_ofReal.comp (rad_cont n a)).mul
          (Complex.continuous_ofReal.comp (rad_cont n b))).mul
      continuous_const⟩

private lemma atom_av (m n a b : ℕ) (hn : n ≤ m) (ha : a ≤ n) (hb : b ≤ n) :
    av m (atom m n a b) = if b = a then (n + 1 : ℂ)⁻¹ * (n.choose a : ℂ)⁻¹ else 0 := by
  change (m + 1 : ℂ)⁻¹ * (∑ j : Z m, ∫ u : ℝ in 0..1, ((rad n a u : ℂ) * rad n b u) * _) = _
  simp_rw [intervalIntegral.integral_mul_const]
  rw [← Finset.mul_sum, root_orth (ha.trans hn) (hb.trans hn)]
  by_cases h : b = a
  · subst b; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hI :
      (∫ u : ℝ in 0..1, (rad n a u : ℂ) * rad n a u) =
        ∫ u : ℝ in 0..1, (u : ℂ) ^ a * (1 - u : ℂ) ^ (n - a) := by
      apply intervalIntegral.integral_congr; intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have h0 := Real.sq_sqrt hu.1; have h1 := Real.sq_sqrt (sub_nonneg.mpr hu.2)
      unfold rad; norm_cast; dsimp only; congr 1
      rw [← sq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a 2, Nat.mul_comm (n - a) 2,
        pow_mul, pow_mul, h0, h1]
    rw [hI, beta _ _ ha]; field_simp
  · simp [h, Ne.symm h]

/-- Qubit with a uniform cyclic phase and specified probability of the one outcome. -/
private def ensemble {m : ℕ} (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (j : Z m) : Ket Qubit where
  vec := ![(Real.sqrt (1 - u) : ℝ), root j * (Real.sqrt u : ℝ)]
  normalized' := by
    simp [Fin.sum_univ_two, root_norm, Real.sq_sqrt hu.1,
      Real.sq_sqrt (sub_nonneg.mpr hu.2)]

private lemma moment_entry {m : ℕ} (R : Reg n X) (i j : X) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (k : Z m) :
    atom m n (R.w i) (R.w j) k u = rho R (ensemble u hu k) i j := by
  change _ = amp n (R.w i) _ _ * star (amp n (R.w j) _ _)
  simp only [atom, ContinuousMap.coe_mk, rad, amp, ensemble, Ket.apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow,
    Complex.ofReal_mul, Complex.ofReal_pow, star_mul, star_pow, Complex.star_def,
    Complex.conj_ofReal]
  ring

private lemma av_congr {m} {f g : Fun m}
    (h : ∀ j u, u ∈ Set.Icc (0 : ℝ) 1 → f j u = g j u) : av m f = av m g := by
  change _ * (∑ j, ∫ u in (0 : ℝ)..1, f j u) = _ * (∑ j, ∫ u in (0 : ℝ)..1, g j u)
  congr 1; apply Finset.sum_congr rfl; intro j _; apply intervalIntegral.integral_congr
  intro u hu; exact h j u (by simpa using hu)

private lemma av_lower {m : ℕ} (f : Fun m) (a : ℝ)
    (h : ∀ j u, u ∈ Set.Icc (0 : ℝ) 1 → a ≤ (f j u).re) : a ≤ (av m f).re := by
  have hj (j : Z m) : a ≤ (∫ u : ℝ in 0..1, f j u).re := by
    have hi := (f j).continuous.intervalIntegrable (a := 0) (b := 1) (μ := volume)
    have hh :=
      intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := volume) (c := a))
        ((Complex.continuous_re.comp (f j).continuous).intervalIntegrable ..) (h j)
    rw [intervalIntegral.integral_const] at hh; simp only [sub_zero, one_smul] at hh
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh ⊢
    exact hh.trans_eq (integral_re (hi.1))
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ univ) ↦ hj j)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hh
  change a ≤ (((m : ℂ) + 1)⁻¹ * _).re
  rw [show ((m : ℂ) + 1)⁻¹ = (((m : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.re_sum]
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith

omit [DecidableEq X] in
private lemma moment {m : ℕ} (R : Reg n X) (hn : n ≤ m) (i j : X) :
    av m (atom m n (R.w i) (R.w j)) = (n + 1 : ℂ)⁻¹ * proj R i j := by
  rw [atom_av _ _ _ _ hn (R.leN _) (R.leN _)]; simp only [proj, of_apply, mul_ite, mul_zero]

/-- Trace pairing of the varying output projector with a fixed operator. -/
private def trfun {m : ℕ} (R : Reg n X) (A : M X X) : Fun m :=
  ∑ i, ∑ j, (A j i) • atom m n (R.w i) (R.w j)

private lemma trfun_eval {m : ℕ} (R : Reg n X) (A : M X X) (j : Z m) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : trfun R A j u = ((rho R (ensemble u hu j)) * A).trace := by
  simp [trfun, Pi.smul_apply, trace, Matrix.diag, Matrix.mul_apply,
    moment_entry R _ _ u hu j, mul_comm]

omit [DecidableEq X] in
private lemma trfun_av {m : ℕ} (R : Reg n X) (hn : n ≤ m) (A : M X X) :
    av m (trfun R A) = (n + 1 : ℂ)⁻¹ * (proj R * A).trace := by
  simp only [trfun, map_sum, map_smul, smul_eq_mul, moment R hn, trace, Matrix.diag,
    Matrix.mul_apply, Finset.mul_sum]
  congr 1; funext i; congr 1; funext j; ring

omit [DecidableEq X] in
private lemma trace_mono {A B C : M X X} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (h : B ≤ C) : (A * B).trace.re ≤ (A * C).trace.re :=
  HermitianMat.inner_mono (A := ⟨A, hA.1⟩) (B := ⟨B, hB⟩) (C := ⟨C, hC⟩)
    (HermitianMat.zero_le_iff.mpr hA) h

/-! ## C. A dimension bound without restricting the channel -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {m : ℕ}

/-- Joint Born weight of the ideal product output against the actual channel output. -/
private def score (R : Reg n X) (S : Reg m Y) (T : CPTPMap X Y) (p : Ket Qubit) :=
  (rho S p * T.map (rho R p)).trace.re

/-- Infimum of the joint score over pure single-qubit inputs. -/
private def worst (R : Reg n X) (S : Reg m Y) (T : CPTPMap X Y) :=
  sInf (Set.range (score R S T))

private lemma under (R : Reg n X) (S : Reg m Y) (T : CPTPMap X Y) (p : Ket Qubit) :
    worst R S T ≤ score R S T p := by
  apply csInf_le _ (Set.mem_range_self _); refine ⟨0, ?_⟩; rintro _ ⟨q, rfl⟩
  have h :=
    trace_mono (A := rho S q) (B := 0) (C := T.map (rho R q)) (MState.pure _).psd (by simp)
      (T.pos ((MState.pure _).psd)).1 (T.pos ((MState.pure _).psd)).nonneg
  simpa [score] using h

-- First enlarge only the input operator to the symmetric projector. The phase and radial
-- averages now involve only the output test, while the channel stays fixed.
private lemma ub (R : Reg n X) (S : Reg m Y) (T : CPTPMap X Y) :
    worst R S T ≤ (n + 1 : ℝ) / (m + 1) := by
  let A := T.map (proj R); have hp : A.PosSemidef := T.pos (pos R)
  have bound (p : Ket Qubit) : worst R S T ≤ (rho S p * A).trace.re := by
    have h : T.map (rho R p) ≤ A := by
      change (T.map (proj R) - T.map (rho R p)).PosSemidef
      rw [← map_sub]; exact T.pos (rho_le R p)
    exact
      (under R S T p).trans
        (trace_mono (MState.pure _).psd (T.pos ((MState.pure _).psd)).1 hp.1 h)
  have hl :=
    av_lower (m := m) (trfun S A) (worst R S T)
      (fun j u hu ↦ by rw [trfun_eval S A j u hu]; exact bound _)
  rw [trfun_av S le_rfl A] at hl
  have hb : (proj S * A).trace.re ≤ (n + 1 : ℝ) := by
    rw [trace_mul_comm]
    have hh := trace_mono (A := A) (B := proj S) (C := 1) hp (herm S) (by simp) (cmp S)
    rw [mul_one, show A.trace = (n + 1 : ℂ) from (T.TP _).trans (traceP R)] at hh
    simpa using hh
  have hc : ((m : ℂ) + 1)⁻¹ = (((m : ℝ) + 1)⁻¹ : ℝ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul] at hl; exact hl.trans (by rw [div_eq_inv_mul]; gcongr)

/-! ## D. The symmetric cloning map on the full matrix algebra -/

private lemma joined (n k : ℕ) (p : Ket Qubit) :
    rho (joinReg n k) p = rho (oneReg n) p ⊗ₖ rho (oneReg k) p := by
  have hv (a : Words n) (b : Words k) :
    copies (joinReg n k) p (a, b) = copies (oneReg n) p a * copies (oneReg k) p b := by
    change amp (n + k) (a.card + b.card) _ _ = amp n a.card _ _ * amp k b.card _ _
    have h1 := (oneReg n).leN a; have h2 := (oneReg k).leN b; change a.card ≤ n at h1
    change b.card ≤ k at h2
    simp only [amp, show n + k - (a.card + b.card) = n - a.card + (k - b.card) by omega,
      pow_add]
    ring
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [rho, MState.pure_apply, kronecker_apply, hv, map_mul]; ring

-- Tracing the ancillary block of a pure tensor product leaves its input block. Apply
-- this entrywise before taking the averages of the two symmetric projectors.
private lemma tail_sum (n k : ℕ) (a b : Words n) :
    ∑ z : Words k, proj (joinReg n k) (a, z) (b, z) =
      ((n + k + 1 : ℕ) : ℂ) / (n + 1) * proj (oneReg n) a b := by
  let m := n + k; let S := joinReg n k; let R := oneReg n
  have h :=
    av_congr (m := m) (f := ∑ z : Words k, atom m m (S.w (a, z)) (S.w (b, z))) (g :=
      atom m n (R.w a) (R.w b))
      (by
        intro j u hu
        rw [moment_entry R a b u hu j]
        simp only [Finset.sum_apply, ContinuousMap.sum_apply]
        calc
          _ = ∑ z : Words k, rho S (ensemble u hu j) (a, z) (b, z) :=
            Finset.sum_congr rfl fun z _ ↦ moment_entry S _ _ u hu j
          _ = _ := by
            dsimp only [S]; rw [joined]
            change ∑ z, rho R _ a b * rho (oneReg k) _ z z = _
            rw [← Finset.mul_sum,
              show ∑ z, rho (oneReg k) (ensemble u hu j) z z = 1 from (MState.pure _).tr',
              mul_one])
  rw [map_sum] at h
  have hh :
    (m + 1 : ℂ)⁻¹ * (∑ z : Words k, proj S (a, z) (b, z)) = (n + 1 : ℂ)⁻¹ * proj R a b := by
    calc
      _ = ∑ z : Words k, av m (atom m m (S.w (a, z)) (S.w (b, z))) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _
        exact (moment (m := m) S le_rfl (a, z) (b, z)).symm
      _ = _ := h.trans (moment (m := m) R (Nat.le_add_right n k) a b)
  change (∑ z : Words k, proj S (a, z) (b, z)) = ((m + 1 : ℕ) : ℂ) / _ * _; push_cast
  have hm : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hm, hn] at hh ⊢; linear_combination hh

/-- Ratio of the two qubit symmetric dimensions. -/
private def alpha (n k : ℕ) : ℂ :=
  ((n : ℂ) + 1) / ((n + k : ℕ) + 1 : ℕ)

/-- Tensor the original block with the identity on the additional output slots. -/
private def extI (n k : ℕ) : MatrixMap (Words n) (Words n × Words k) ℂ where
  toFun A := A ⊗ₖ (1 : M (Words k) (Words k))
  map_add' A B := Matrix.add_kronecker ..
  map_smul' c A := by simp [Matrix.smul_kronecker]

/-- Compress to the input symmetric sector, append the identity, and compress the output. -/
private def baseMap (n k : ℕ) : MatrixMap (Words n) (Words n × Words k) ℂ :=
  MatrixMap.conj (proj (joinReg n k)) ∘ₗ extI n k ∘ₗ MatrixMap.conj (proj (oneReg n))

/-- Replacement by the all-zero word in both output registers. -/
private def rest (n k : ℕ) : CPTPMap (Words n) (Words n × Words k) :=
  CPTPMap.replacement (MState.pure (Ket.basis (∅, ∅)))

/-- Scaled symmetric cloning branch plus the replacement on the orthogonal complement. -/
private def total (n k : ℕ) : MatrixMap (Words n) (Words n × Words k) ℂ :=
  (alpha n k) • baseMap n k + ((rest n k).map ∘ₗ MatrixMap.conj (1 - proj (oneReg n)))

private lemma total_apply (n k : ℕ) (X : M (Words n) (Words n)) :
    let P := proj (oneReg n)
    let Q := proj (joinReg n k)
    total n k X =
      alpha n k • (Q * ((P * X * P) ⊗ₖ (1 : M (Words k) (Words k))) * Q) +
        (rest n k).map ((1 - P) * X * (1 - P)) := by
  intro P Q
  simp only [total, baseMap, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, MatrixMap.conj, LinearMap.coe_mk, AddHom.coe_mk, extI, P, Q,
    conjTranspose_sub, conjTranspose_one, (herm (oneReg n)).eq, (herm (joinReg n k)).eq]

private lemma total_cp (n k : ℕ) : (total n k).IsCompletelyPositive := by
  have he : (extI n k).IsCompletelyPositive :=
    MatrixMap.kron_kronecker_const Matrix.PosSemidef.one
  have hB : (baseMap n k).IsCompletelyPositive :=
    ((MatrixMap.conj_isCompletelyPositive _).comp he).comp
      (MatrixMap.conj_isCompletelyPositive _)
  have ha : (0 : ℂ) ≤ alpha n k := by
    have h0 : 0 ≤ (n + 1 : ℝ) / ((n + k : ℕ) + 1 : ℕ) := by positivity
    rw [show alpha n k = (((n + 1 : ℝ) / ((n + k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by simp [alpha]]
    exact Complex.nonneg_iff.mpr ⟨h0, rfl⟩
  exact (hB.smul ha).add ((MatrixMap.conj_isCompletelyPositive _).comp (rest n k).cp)

private lemma tailTr (n k : ℕ) (A : M (Words n) (Words n)) :
    ((A ⊗ₖ (1 : M (Words k) (Words k))) * proj (joinReg n k)).trace =
      (((n + k + 1 : ℕ) : ℂ) / (n + 1)) * (A * proj (oneReg n)).trace := by
  change
    (∑ x : Words n × Words k,
        ∑ y : Words n × Words k,
          (A ⊗ₖ (1 : M (Words k) (Words k))) x y * proj (joinReg n k) y x) =
      _
  simp only [Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
  unfold Matrix.trace Matrix.diag; rw [Finset.mul_sum]; congr 1; funext i
  rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Finset.mul_sum]; congr 1; funext j
  rw [← Finset.mul_sum, tail_sum]; ring

private lemma compressTr {A : Type*} [Fintype A] (P X : M A A) (h : P * P = P) :
    (P * X * P).trace = (X * P).trace := by rw [trace_mul_cycle, h, trace_mul_comm]

private lemma total_tp (n k : ℕ) : (total n k).IsTracePreserving := by
  intro X; let P := proj (oneReg n); let Q := proj (joinReg n k)
  have hP : P * P = P := idem _; have hQ : Q * Q = Q := idem _
  have hC : (1 - P) * (1 - P) = 1 - P := by simp [sub_mul, mul_sub, hP]
  have hal : alpha n k * (((n + k + 1 : ℕ) : ℂ) / (n + 1)) = 1 := by
    unfold alpha
    field_simp
  rw [total_apply, trace_add, trace_smul, (rest n k).TP, compressTr Q _ hQ, tailTr]
  change alpha n k * _ + _ = _
  rw [← mul_assoc, hal, one_mul]
  change (P * X * P * P).trace + ((1 - P) * X * (1 - P)).trace = X.trace
  rw [Matrix.mul_assoc (P * X), hP, compressTr P X hP, compressTr (1 - P) X hC,
    Matrix.mul_sub, Matrix.mul_one, trace_sub]
  abel

/-- Full cloning channel with its complete-positivity and trace-preservation witnesses. -/
private def cl (n k : ℕ) : CPTPMap (Words n) (Words n × Words k) where
  toLinearMap := total n k
  cp := total_cp n k
  TP := total_tp n k

private lemma clone_apply (n k : ℕ) (p : Ket Qubit) :
    let R := oneReg n
    let S := joinReg n k
    (cl n k).map (rho R p) =
      alpha n k • (proj S * (rho R p ⊗ₖ (1 : M (Words k) (Words k))) * proj S) := by
  intro R S; rw [show (cl n k).map = total n k from rfl, total_apply]
  simp only [R, S, fixes_rho, fixes_rho', sub_mul, one_mul, sub_self, zero_mul, map_zero,
    add_zero]

private lemma achieves (n k : ℕ) (p : Ket Qubit) :
    score (oneReg n) (joinReg n k) (cl n k) p = (n + 1 : ℝ) / ((n + k + 1 : ℕ) : ℝ) := by
  let R := oneReg n; let S := joinReg n k; let A := rho R p
  let B := A ⊗ₖ (1 : M (Words k) (Words k))
  have he : rho S p * B = rho S p := by
    dsimp [S, B, A, R]
    rw [joined, ← mul_kronecker_mul, rho_idem, Matrix.mul_one]
  unfold score; rw [clone_apply, Matrix.mul_smul, trace_smul]
  change (alpha n k * (rho S p * (proj S * B * proj S)).trace).re = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fixes_rho', he, fixes_rho',
    show (rho S p).trace = 1 from (MState.pure _).tr', mul_one]
  rw [show alpha n k = (((n + 1 : ℝ) / ((n + k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by simp [alpha]]; rfl

private lemma achieves_inf (n k : ℕ) :
    worst (oneReg n) (joinReg n k) (cl n k) = (n + 1 : ℝ) / ((n + k + 1 : ℕ) : ℝ) := by
  unfold worst
  rw [show
      score (oneReg n) (joinReg n k) (cl n k) = fun _ ↦ (n + 1 : ℝ) / ((n + k + 1 : ℕ) : ℝ)
      from funext (achieves n k)]
  simp


/-! ## E. Global tests and their optimum -/

/-- **Tensor power of a pure qubit.** An $N$-qubit computational word $x$ is indexed by its
set of one positions. The tensor power $p^{\otimes N}$ has amplitude
$p_1^{|x|}p_0^{N-|x|}$ there, including amplitude one at the empty word for $N=0$.

Source: R. F. Werner, *Optimal Cloning of Pure States*, Phys. Rev. A 58 (1998), no. 3,
1827–1832, [DOI](https://doi.org/10.1103/PhysRevA.58.1827), read in
[arXiv:quant-ph/9804001v1, (3.1), p. 5](https://arxiv.org/pdf/quant-ph/9804001v1#page=5).
The subset indexing of computational words is defined here. -/
def tensorPower (n : ℕ) (p : Ket Qubit) : Ket (Finset (Fin n)) :=
  ⟨fun x ↦ p 1 ^ x.card * p 0 ^ (n-x.card), by exact (copies (oneReg n) p).normalized'⟩

/-- **Joint fidelity for an individual input.** Apply one channel to $N$ identical copies of
$p$ and test its entire output against $p^{\otimes(N+K)}$. The two output blocks have $N$
and $K$ qubits; the channel is not required to act separately on any qubits. This is the trace
of the output against the rank-one target projector, not a product of marginal fidelities.

Source: R. F. Werner, *Optimal Cloning of Pure States*, Phys. Rev. A 58 (1998), no. 3,
1827–1832, [DOI](https://doi.org/10.1103/PhysRevA.58.1827), read in
[arXiv:quant-ph/9804001v1, (2.1), p. 5](https://arxiv.org/pdf/quant-ph/9804001v1#page=5),
specialized to qubits. -/
def globalFidelity {n k : ℕ}
    (T : CPTPMap (Finset (Fin n)) (Finset (Fin n) × Finset (Fin k))) (p : Ket Qubit) : ℝ :=
  let x := MState.pure (tensorPower n p)
  let y := MState.pure (tensorPower n p ⊗ᵠ tensorPower k p)
  (y.m * T.map x.m).trace.re

/-- **Worst-case global fidelity of one channel.** Take the infimum of the joint test probability
over all pure input qubits. The channel must work without a classical description of the input.

Source: R. F. Werner, *Optimal Cloning of Pure States*, Phys. Rev. A 58 (1998), no. 3,
1827–1832, [DOI](https://doi.org/10.1103/PhysRevA.58.1827), read in
[arXiv:quant-ph/9804001v1, (2.1), p. 5](https://arxiv.org/pdf/quant-ph/9804001v1#page=5). -/
def worstFidelity {n k : ℕ}
    (T : CPTPMap (Finset (Fin n)) (Finset (Fin n) × Finset (Fin k))) : ℝ :=
  sInf (Set.range (globalFidelity T))

private lemma tensor_split (n k : ℕ) (p : Ket Qubit) : rho (joinReg n k) p =
    (MState.pure (tensorPower n p ⊗ᵠ tensorPower k p)).m := by
  rw [joined]; ext ⟨a,b⟩ ⟨c,d⟩
  simp only [rho, kronecker_apply, MState.pure_apply]
  change (_ * _) * (_ * _) = (tensorPower n p a * tensorPower k p b) *
    conj (tensorPower n p c * tensorPower k p d)
  change _ = (copies (oneReg n) p a * copies (oneReg k) p b) *
    conj (copies (oneReg n) p c * copies (oneReg k) p d)
  rw [map_mul]; ring

private lemma global_eq (n k : ℕ) (T : CPTPMap (Words n) (Words n × Words k)) :
    globalFidelity T = score (oneReg n) (joinReg n k) T := by
  funext p; unfold globalFidelity score; rw [tensor_split]; rfl

/-- **Symmetric-sector cloning channel.** Write $M=N+K$ and let $P_N,P_M$ be the input and output
symmetric projectors. On a symmetric input operator $X$, the map is
$X\mapsto (N+1)P_M(X\otimes I)P_M/(M+1)$. In the computational basis each projector averages
within a fixed Hamming weight, using all $M$ slots for the output. On the full input algebra,
the symmetric compression is processed by this rule and the complementary branch is replaced
by the all-zero output state. The result is completely positive and trace-preserving even on
inputs outside the tensor-power span.

Source: R. F. Werner, *Optimal Cloning of Pure States*, Phys. Rev. A 58 (1998), no. 3,
1827–1832, [DOI](https://doi.org/10.1103/PhysRevA.58.1827), read in
[arXiv:quant-ph/9804001v1, (3.2)–(3.5), pp. 5–6](https://arxiv.org/pdf/quant-ph/9804001v1#page=6).
Werner defines the channel on the symmetric input space; its full-domain extension with the
all-zero replacement branch is defined here. -/
def symmetricCloner (n k : ℕ) : CPTPMap (Finset (Fin n)) (Finset (Fin n) × Finset (Fin k)) :=
  let P : Matrix (Finset (Fin n)) (Finset (Fin n)) ℂ := .of fun i j ↦
    if j.card = i.card then (n.choose i.card : ℂ)⁻¹ else 0
  let Q : Matrix (Finset (Fin n) × Finset (Fin k)) (Finset (Fin n) × Finset (Fin k)) ℂ :=
    .of fun i j ↦ if j.1.card + j.2.card = i.1.card + i.2.card then
      ((n+k).choose (i.1.card+i.2.card) : ℂ)⁻¹ else 0
  let append : MatrixMap (Finset (Fin n)) (Finset (Fin n) × Finset (Fin k)) ℂ :=
    { toFun A := A ⊗ₖ (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ)
      map_add' A B := Matrix.add_kronecker ..
      map_smul' c A := by simp [Matrix.smul_kronecker] }
  let clean : CPTPMap (Finset (Fin n)) (Finset (Fin n) × Finset (Fin k)) :=
    CPTPMap.replacement (MState.pure (Ket.basis (∅,∅)))
  { toLinearMap := (((n:ℂ)+1)/((n+k+1:ℕ):ℂ)) • (MatrixMap.conj Q ∘ₗ append ∘ₗ MatrixMap.conj P) +
      (clean.map ∘ₗ MatrixMap.conj (1-P))
    cp := by exact total_cp n k
    TP := by exact total_tp n k }

/-- **Output on $N$ identical pure inputs.** In the $M=N+K$ output slots let $S$ be the
orthogonal projector onto the symmetric subspace. The output is exactly
$\frac{N+1}{M+1}S(|p\rangle\langle p|^{\otimes N}\otimes I)S$, including its coherences, not
merely a density matrix with the correct one-qubit marginals.

Source: R. F. Werner, *Optimal Cloning of Pure States*, Phys. Rev. A 58 (1998), no. 3,
1827–1832, [DOI](https://doi.org/10.1103/PhysRevA.58.1827), read in
[arXiv:quant-ph/9804001v1, (3.3)–(3.5), p. 6](https://arxiv.org/pdf/quant-ph/9804001v1#page=6).
-/
theorem symmetricCloner_on_copies (n k : ℕ) (p : Ket Qubit) :
    let S : Matrix (Finset (Fin n) × Finset (Fin k)) (Finset (Fin n) × Finset (Fin k)) ℂ :=
      .of fun i j ↦ if j.1.card+j.2.card = i.1.card+i.2.card then
        ((n+k).choose (i.1.card+i.2.card) : ℂ)⁻¹ else 0
    (symmetricCloner n k).map (MState.pure (tensorPower n p)).m =
      (((n:ℂ)+1)/((n+k+1:ℕ):ℂ)) • (S * ((MState.pure (tensorPower n p)).m ⊗ₖ
        (1 : Matrix (Finset (Fin k)) (Finset (Fin k)) ℂ)) * S) := by
  exact clone_apply n k p

/-- **Optimal worst-case global cloning fidelity.** For $N\le M$, over all joint CPTP channels
from $N$ input qubits to $M$ output qubits, the greatest infimum of the global fidelity over
pure inputs is $(N+1)/(M+1)$. The symmetric cloning channel attains this infimum, and its joint
fidelity equals the same ratio for every input. An arbitrary channel need not obey the bound
on each input separately. The identity-copy boundary $M=N$ has value one.

Source: R. F. Werner, *Optimal Cloning of Pure States*, Phys. Rev. A 58 (1998), no. 3,
1827–1832, [DOI](https://doi.org/10.1103/PhysRevA.58.1827), read in
[arXiv:quant-ph/9804001v1, §4 theorem, pp. 9–10](https://arxiv.org/pdf/quant-ph/9804001v1#page=9),
with (2.1), p. 5 and (3.3)–(3.5), p. 6. Werner proves the dimension ratio, with pointwise
attainment in (3.5), and uniqueness on the symmetric input space; this is its qubit case. No
uniqueness is claimed for extensions outside that space. -/
theorem optimal_global_cloning (n m : ℕ) (hnm : n ≤ m) :
    let k := m-n
    let value := (n+1 : ℝ)/(m+1)
    IsGreatest {f : ℝ | ∃ T : CPTPMap (Finset (Fin n)) (Finset (Fin n) × Finset (Fin k)),
      worstFidelity T = f} value ∧ worstFidelity (symmetricCloner n k) = value ∧
      ∀ p : Ket Qubit, globalFidelity (symmetricCloner n k) p = value := by
  intro k value; have hnk : n+k=m := Nat.add_sub_of_le hnm
  have hw (T : CPTPMap (Words n) (Words n × Words k)) :
      worstFidelity T = worst (oneReg n) (joinReg n k) T := by
    unfold worstFidelity worst; rw [global_eq]
  have hv : ((n+1:ℝ)/((n+k+1:ℕ):ℝ)) = value := by simp [hnk,value]
  have hc : worstFidelity (symmetricCloner n k)=value :=
    (hw _).trans ((achieves_inf n k).trans hv)
  refine ⟨⟨⟨_,hc⟩, ?_⟩, hc, fun p ↦ ?_⟩
  · rintro _ ⟨T,rfl⟩; rw [hw]; have h := ub (oneReg n) (joinReg n k) T
    exact h.trans_eq (by simp [hnk,value])
  · rw [global_eq]; exact (achieves n k p).trans hv

end WernerCloning
