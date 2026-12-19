/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.AjtaiRelaxedBinding
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic

/-!
# Base-b decomposition and Ajtai commitments

`Cslib.Crypto.Protocols.LatticeFolding.ajtaiDigitReduction` reduces integral digits, and
`Cslib.Crypto.Protocols.LatticeFolding.IsAjtaiBalancedDecomposition` specifies their bounds
and integral reconstruction. `Cslib.Crypto.Protocols.LatticeFolding.ajtaiMultilinearExtension`
defines zero-padded interpolation, and
`Cslib.Crypto.Protocols.LatticeFolding.ajtaiRecombineWithCost` counts Horner operations.

## Main results

* `Cslib.Crypto.Protocols.LatticeFolding.ajtaiBaseDecomposition` gives unique balanced digits
  for odd bases at least three under the strict witness norm bound, together with modular,
  commitment and evaluation reconstruction and the counted consistency criterion.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-based Folding Scheme and its
Applications to Succinct Proof Systems*, ASIACRYPT 2025,
[IACR ePrint 2024/257](https://eprint.iacr.org/2024/257), §3.2.2 (equation (11) and Figure 2).
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace Cslib.Crypto.Protocols.LatticeFolding

noncomputable def ajtaiDigitReduction (q j : ℕ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) →+* AjtaiRing q j :=
  AdjoinRoot.map (Int.castRingHom (ZMod q)) (X ^ (2 ^ j) + 1)
    (X ^ (2 ^ j) + 1) (by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact dvd_rfl)

def IsAjtaiBalancedDecomposition {q j m k : ℕ} (b : ℕ)
    (w : Fin m → AjtaiRing q j)
    (d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X])) : Prop :=
  (∀ i a, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (d i a) ≤ ((b : ℝ) - 1) / 2) ∧
    (fun a => ajtaiLift (w a)) = ∑ i, (b : ℤ) ^ i.val • d i

noncomputable def ajtaiMultilinearExtension {q j m ℓ : ℕ}
    (ι : Fin m ↪ (Fin ℓ → Bool)) (w : Fin m → AjtaiRing q j) :
    MvPolynomial (Fin ℓ) (AjtaiRing q j) :=
  ∑ a, MvPolynomial.C (w a) *
    ∏ t, if ι a t then MvPolynomial.X t else 1 - MvPolynomial.X t

noncomputable def ajtaiRecombineWithCost {q j n : ℕ} (b : ℕ)
    (C : List (Fin n → AjtaiRing q j)) : (Fin n → AjtaiRing q j) × ℕ :=
  C.foldr (fun c acc => (c + (b : AjtaiRing q j) • acc.1, acc.2 + 1)) (0, 0)

private def digitCapacity (b : ℕ) (h : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => h + b * digitCapacity b h k

private lemma digitCapacity_spec (b : ℕ) (h : ℤ) (hb : (b : ℤ) = 2 * h + 1)
    (k : ℕ) : 2 * digitCapacity b h k + 1 = (b : ℤ) ^ k := by
  induction k with
  | zero => simp [digitCapacity]
  | succ k ih => simp only [digitCapacity, pow_succ]; nlinarith

private lemma integer_decomposition (b : ℕ) (h : ℤ) (hb : (b : ℤ) = 2 * h + 1)
    (hh : 0 ≤ h) (k : ℕ) (z : ℤ) (hz : |z| ≤ digitCapacity b h k) :
    ∃! d : Fin k → ℤ, (∀ i, |d i| ≤ h) ∧ z = ∑ i, (b : ℤ) ^ i.val * d i := by
  have hbpos : 0 < b := by omega
  have hhalf : (b / 2 : ℕ) = h := by omega
  induction k generalizing z with
  | zero =>
    have hz0 : z = 0 := by simpa [digitCapacity] using hz
    refine ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, ?_⟩, ?_⟩
    · simp [hz0]
    · intro d _; exact Subsingleton.elim _ _
  | succ k ih =>
    let r := z.bmod b
    let t := z.bdiv b
    have hr : |r| ≤ h := by
      have hlow := Int.le_bmod (x := z) hbpos
      have hupp := Int.bmod_lt (x := z) hbpos
      rw [abs_le]
      dsimp [r]
      constructor <;> omega
    have hzt : z = r + b * t := (Int.bmod_add_bdiv z b).symm
    have ht : |t| ≤ digitCapacity b h k := by
      rw [abs_le] at hz hr ⊢
      simp only [digitCapacity] at hz
      constructor
      · by_contra hn
        have : t ≤ -digitCapacity b h k - 1 := by omega
        nlinarith
      · by_contra hn
        have : digitCapacity b h k + 1 ≤ t := by omega
        nlinarith
    obtain ⟨d, hd, huniq⟩ := ih t ht
    refine ⟨Fin.cons r d, ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact Fin.cases hr hd.1 i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
        Fin.val_succ, pow_succ, mul_assoc, mul_comm _ (b : ℤ)]
      rw [← Finset.mul_sum, ← hd.2]
      exact hzt
    · intro e he
      have he0 : e 0 = r := by
        have hsum : z = e 0 + b * ∑ i : Fin k, (b : ℤ) ^ i.val * e i.succ := by
          rw [he.2, Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ,
            mul_assoc, mul_comm _ (b : ℤ), Finset.mul_sum]
        have hmod : z.bmod b = (e 0).bmod b := by rw [hsum]; simp
        have he0b : (e 0).bmod b = e 0 := by
          apply Int.bmod_eq_of_le_mul_two
          · have := (abs_le.mp (he.1 0)).1; omega
          · have := (abs_le.mp (he.1 0)).2; omega
        exact (hmod.trans he0b).symm
      have het : t = ∑ i : Fin k, (b : ℤ) ^ i.val * e i.succ := by
        have heq := he.2
        rw [Fin.sum_univ_succ] at heq
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ,
          mul_assoc, mul_comm _ (b : ℤ)] at heq
        rw [← Finset.mul_sum, he0] at heq
        nlinarith
      have hetail := huniq (fun i => e i.succ) ⟨fun i => he.1 i.succ, het⟩
      ext i
      exact Fin.cases he0 (fun i => congrFun hetail i) i

private lemma recombine_eq {q j n k : ℕ} (b : ℕ)
    (C : Fin k → Fin n → AjtaiRing q j) :
    ajtaiRecombineWithCost b (List.ofFn C) =
      (∑ i, (b : AjtaiRing q j) ^ i.val • C i, k) := by
  induction k with
  | zero => simp [ajtaiRecombineWithCost]
  | succ k ih =>
    rw [List.ofFn_succ]
    change (C 0 + (b : AjtaiRing q j) •
        (ajtaiRecombineWithCost b (List.ofFn fun i => C i.succ)).1,
        (ajtaiRecombineWithCost b (List.ofFn fun i => C i.succ)).2 + 1) = _
    rw [ih]
    simp [Fin.sum_univ_succ, pow_succ, mul_smul, Finset.smul_sum, mul_comm]

set_option backward.isDefEq.respectTransparency false in
private lemma reduction_reconstruction {q j m k : ℕ} (b : ℕ)
    (w : Fin m → AjtaiRing q j)
    (d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]))
    (hd : IsAjtaiBalancedDecomposition b w d) :
    w = ∑ i, (b : AjtaiRing q j) ^ i.val •
      (fun a => ajtaiDigitReduction q j (d i a)) := by
  have hround : ∀ a : AjtaiRing q j, ajtaiDigitReduction q j (ajtaiLift a) = a := by
    intro a
    have hfg : (X ^ (2 ^ j) + 1 : ℤ[X]).map (Int.castRingHom (ZMod q)) =
        (X ^ (2 ^ j) + 1 : (ZMod q)[X]) := by simp
    unfold AjtaiRing at a ⊢
    unfold ajtaiDigitReduction ajtaiLift
    revert a
    change ∀ a : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]),
      AdjoinRoot.map (Int.castRingHom (ZMod q)) (X ^ (2 ^ j) + 1)
        (X ^ (2 ^ j) + 1) (by rw [← hfg])
        (AdjoinRoot.centeredLift (ajtaiMonic j)
          (Eq.mp (congrArg AdjoinRoot hfg.symm) a)) = a
    generalize hg : (X ^ (2 ^ j) + 1 : (ZMod q)[X]) = g at hfg ⊢
    clear hg
    subst g
    intro a
    exact AdjoinRoot.map_centeredLift (ajtaiMonic j) a
  ext a
  have h := congrArg (ajtaiDigitReduction q j) (congrFun hd.2 a)
  simpa [hround, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul,
    ← Int.cast_smul_eq_zsmul] using h

private lemma norm_coordinates (j : ℕ)
    (a : AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X])) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic j) a =
      ‖(AdjoinRoot.powerBasis' (ajtaiMonic j)).basis.equivFun a‖ := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.coeffSupNorm_mk, Module.Basis.equivFun_apply]
  congr 1

private lemma integral_decomposition {q j m k : ℕ} (b : ℕ) (hb : Odd b)
    (w : Fin m → AjtaiRing q j)
    (hw : ajtaiVectorNorm w < (b : ℝ) ^ k / 2) :
    ∃! d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition b w d := by
  classical
  obtain ⟨h, hb⟩ := hb
  have hb' : (b : ℤ) = 2 * h + 1 := by exact_mod_cast hb
  have hh : (0 : ℤ) ≤ h := Int.natCast_nonneg h
  let e := (AdjoinRoot.powerBasis' (ajtaiMonic j)).basis.equivFun
  have hcap := digitCapacity_spec b h hb' k
  have hbR : (b : ℝ) = 2 * (h : ℝ) + 1 := by exact_mod_cast hb
  have hreal : ((b : ℝ) - 1) / 2 = h := by linarith
  have hcoef : ∀ a c, |e (ajtaiLift (w a)) c| ≤ digitCapacity b h k := by
    intro a c
    have hn := norm_le_pi_norm (e (ajtaiLift (w a))) c
    have hs := Finset.le_sup (f := fun a : Fin m =>
      (AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w a))).toNNReal)
      (Finset.mem_univ a)
    have hnn := Real.le_coe_toNNReal (AdjoinRoot.coeffSupNorm (ajtaiMonic j)
      (ajtaiLift (w a)))
    rw [norm_coordinates] at hnn
    have hlt : ‖e (ajtaiLift (w a)) c‖ < (b : ℝ) ^ k / 2 := by
      apply lt_of_le_of_lt hn
      apply lt_of_le_of_lt hnn
      apply lt_of_le_of_lt ?_ hw
      rw [ajtaiVectorNorm]
      rw [norm_coordinates] at hs
      exact_mod_cast hs
    rw [Int.norm_eq_abs, ← Int.cast_abs] at hlt
    have hlt' : 2 * |e (ajtaiLift (w a)) c| < (b : ℤ) ^ k := by
      exact_mod_cast (by linarith : 2 * ((|e (ajtaiLift (w a)) c| : ℤ) : ℝ) < (b : ℝ) ^ k)
    omega
  choose D hD hu using fun a c => integer_decomposition b h hb' hh k
    (e (ajtaiLift (w a)) c) (hcoef a c)
  let d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) :=
    fun i a => e.symm (fun c => D a c i)
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · intro i a
    rw [hreal, norm_coordinates]
    change ‖e (d i a)‖ ≤ (h : ℝ)
    dsimp [d]
    rw [e.apply_symm_apply]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro c
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (hD a c).1 i
  · ext a
    apply e.injective
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, e.map_smul]
    simpa only [d, e.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using (hD a c).2
  · intro d' hd'
    ext i a
    apply e.injective
    ext c
    have hcoords : (fun i => e (d' i a) c) = D a c := by
      apply hu a c
      constructor
      · intro i
        have hd'n := hd'.1 i a
        rw [norm_coordinates] at hd'n
        have hn := (norm_le_pi_norm (e (d' i a)) c).trans hd'n
        rw [hreal, Int.norm_eq_abs, ← Int.cast_abs] at hn
        exact_mod_cast hn
      · have heq := congrArg e (congrFun hd'.2 a)
        simp only [Finset.sum_apply, Pi.smul_apply, map_sum, e.map_smul] at heq
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun heq c
    simpa [d] using congrFun hcoords i

private lemma centered_norm_bound {q : ℕ} {f : ℤ[X]} (hf : f.Monic) (K : ℝ)
    (hK : 0 ≤ K) (a : AdjoinRoot f) (ha : AdjoinRoot.coeffSupNorm hf a ≤ K) :
    AdjoinRoot.coeffSupNorm hf
      (AdjoinRoot.centeredLift hf
        (AdjoinRoot.map (Int.castRingHom (ZMod q)) f _ dvd_rfl a)) ≤ K := by
  classical
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have hm : AdjoinRoot.map (Int.castRingHom (ZMod q)) f _ dvd_rfl (AdjoinRoot.mk f p) =
      AdjoinRoot.mk (f.map (Int.castRingHom (ZMod q))) (p.map (Int.castRingHom (ZMod q))) := by
    simp [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  rw [hm, AdjoinRoot.centeredLift_mk, ← map_modByMonic _ hf]
  let r := p %ₘ f
  have hr : r.degree < (f.natDegree : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hf.ne_zero] using degree_modByMonic_lt p hf
  rw [← Polynomial.sum_fin (fun (i : ℕ) (c : ZMod q) => (monomial i c.valMinAbs : ℤ[X]))
    (by intro i; simp) (n := f.natDegree) (p := r.map (Int.castRingHom (ZMod q)))
    (degree_map_le.trans_lt hr)]
  simp only [coeff_map, Int.coe_castRingHom]
  let s : ℤ[X] := ∑ i : Fin f.natDegree, monomial i
    ((r.coeff i : ZMod q).valMinAbs)
  have hs : s.degree < f.degree := by
    dsimp [s]
    rw [degree_eq_natDegree hf.ne_zero]
    simpa only [← C_mul_X_pow_eq_monomial] using
      Polynomial.degree_sum_fin_lt (fun i : Fin f.natDegree =>
        (r.coeff i : ZMod q).valMinAbs)
  have hcoeff : ∀ i : Fin f.natDegree, s.coeff i = (r.coeff i : ZMod q).valMinAbs := by
    intro i
    simp [s, Polynomial.coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  change AdjoinRoot.coeffSupNorm hf (AdjoinRoot.mk f s) ≤ K
  rw [AdjoinRoot.coeffSupNorm_mk, (modByMonic_eq_self_iff hf).2 hs]
  apply (pi_norm_le_iff_of_nonneg hK).2
  intro i
  rw [hcoeff]
  have hri : ‖r.coeff i‖ ≤ K := by
    rw [AdjoinRoot.coeffSupNorm_mk] at ha
    exact (norm_le_pi_norm (fun i : Fin f.natDegree => r.coeff i) i).trans ha
  apply le_trans ?_ hri
  rcases q with _ | q
  · rfl
  · have hmin := ZMod.natAbs_min_of_le_div_two (q + 1)
      (r.coeff i : ZMod (q + 1)).valMinAbs (r.coeff i)
      (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
    rw [Int.norm_eq_abs, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_abs]
    norm_cast
    simpa only [Int.abs_eq_natAbs, Nat.cast_le] using hmin

set_option backward.isDefEq.respectTransparency false in
private lemma digit_norm_bound {q j : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (a : AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]))
    (ha : AdjoinRoot.coeffSupNorm (ajtaiMonic j) a ≤ K) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic j)
      (ajtaiLift (ajtaiDigitReduction q j a)) ≤ K := by
  have hfg : (X ^ (2 ^ j) + 1 : ℤ[X]).map (Int.castRingHom (ZMod q)) =
      (X ^ (2 ^ j) + 1 : (ZMod q)[X]) := by simp
  unfold ajtaiDigitReduction ajtaiLift
  change AdjoinRoot.coeffSupNorm (ajtaiMonic j)
    (AdjoinRoot.centeredLift (ajtaiMonic j)
      (Eq.mp (congrArg AdjoinRoot hfg.symm)
        (AdjoinRoot.map (Int.castRingHom (ZMod q)) (X ^ (2 ^ j) + 1)
          (X ^ (2 ^ j) + 1) (by rw [← hfg]) a))) ≤ K
  generalize hg : (X ^ (2 ^ j) + 1 : (ZMod q)[X]) = g at hfg ⊢
  clear hg
  subst g
  exact centered_norm_bound (ajtaiMonic j) K hK a ha

/-- **Base-b decomposition commutes with Ajtai commitments.** For odd `b ≥ 3`, a witness
`w ∈ R_q^m` of centered coefficient norm strictly below `b^k / 2` has a unique length-`k`
balanced decomposition of its centered integral lift in `R = ℤ[X]/(X^(2^j) + 1)`.
Every integral digit has coefficient norm at most `(b - 1) / 2`. All divisions in these
inequalities are real divisions. Reduction gives reconstruction in `R_q` and the identity
`Aw = ∑ i, b^i • A(d_i mod q)`; the reduced digit vectors satisfy the same norm bound.

For any injective placement of the witness coordinates in a Boolean cube, zero-pad the
remaining entries. Its multilinear extension is
`∑ a, w_a ∏ t, (if ι(a)_t then X_t else 1 - X_t)`.
Evaluations at every point of `R_q^ℓ` recombine with the same powers of `b`.

For arbitrary claimed digit commitments `C_i`, Horner recombination starts at zero and
processes `C_{k-1}, …, C_0` by `acc := C_i + b • acc`. It returns their weighted sum and
counts exactly `k` scalar multiplications of commitment vectors, including multiplication
of the initial zero. Each such operation multiplies all `n` components by a ring scalar,
so it comprises `n` componentwise ring multiplications; additions and the final equality
comparison are uncharged. The check accepts exactly when the weighted sum of commitment
errors is zero. This is a consistency check, not a claim that each commitment is genuine.

Uniqueness is integral, before reduction; modular reconstruction alone need not be unique.
The elementary identities hold for every natural modulus `q`, including `q = 0` and `q = 1`;
strong sampling and relaxed binding impose no hypotheses here.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-based Folding Scheme and its
Applications to Succinct Proof Systems*, ASIACRYPT 2025,
[IACR ePrint 2024/257](https://eprint.iacr.org/2024/257), §3.2.2 (equation (11) and Figure 2),
for splitting a witness into `k` digit vectors with `w = ∑ i, b^i w_i` and recombining their
commitments and multilinear-extension evaluations with the same powers of `b`; there `b^k = B`,
`‖w‖∞ < B < q/2` and the digits have coefficients of absolute value less than `b`. The balanced
form for odd `b`, uniqueness and the counted Horner check are not stated there. -/
public theorem ajtaiBaseDecomposition {q j m n k : ℕ} (b : ℕ)
    (hb : Odd b) (hb₃ : 3 ≤ b) (w : Fin m → AjtaiRing q j)
    (hw : ajtaiVectorNorm w < (b : ℝ) ^ k / 2)
    (A : Matrix (Fin n) (Fin m) (AjtaiRing q j)) :
    (∃! d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition b w d) ∧
    ∀ d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition b w d →
      let v : Fin k → Fin m → AjtaiRing q j :=
        fun i a => ajtaiDigitReduction q j (d i a)
      w = ∑ i, (b : AjtaiRing q j) ^ i.val • v i ∧
      (∀ i, ajtaiVectorNorm (v i) ≤ ((b : ℝ) - 1) / 2) ∧
      A.mulVec w = ∑ i, (b : AjtaiRing q j) ^ i.val • A.mulVec (v i) ∧
      (∀ (ℓ : ℕ) (ι : Fin m ↪ (Fin ℓ → Bool)) (r : Fin ℓ → AjtaiRing q j),
        MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing q j)) r
            (ajtaiMultilinearExtension ι w) =
          ∑ i, (b : AjtaiRing q j) ^ i.val *
            MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing q j)) r
              (ajtaiMultilinearExtension ι (v i))) ∧
      (∀ C : Fin k → Fin n → AjtaiRing q j,
        ajtaiRecombineWithCost b (List.ofFn C) =
            (∑ i, (b : AjtaiRing q j) ^ i.val • C i, k) ∧
          ((ajtaiRecombineWithCost b (List.ofFn C)).1 = A.mulVec w ↔
            ∑ i, (b : AjtaiRing q j) ^ i.val • (C i - A.mulVec (v i)) = 0))
    := by
  classical
  constructor
  · exact integral_decomposition b hb w hw
  intro d hd
  dsimp only
  let v : Fin k → Fin m → AjtaiRing q j :=
    fun i a => ajtaiDigitReduction q j (d i a)
  have hrec : w = ∑ i, (b : AjtaiRing q j) ^ i.val • v i :=
    reduction_reconstruction b w d hd
  have hcom : A.mulVec w = ∑ i, (b : AjtaiRing q j) ^ i.val • A.mulVec (v i) := by
    rw [hrec, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  refine ⟨hrec, ?_, hcom, ?_, ?_⟩
  · intro i
    have hK : 0 ≤ ((b : ℝ) - 1) / 2 := by
      have : (3 : ℝ) ≤ b := by exact_mod_cast hb₃
      linarith
    rw [ajtaiVectorNorm, ← Real.coe_toNNReal (((b : ℝ) - 1) / 2) hK]
    exact_mod_cast (Finset.sup_le fun a _ => Real.toNNReal_le_toNNReal
      (digit_norm_bound (((b : ℝ) - 1) / 2) hK (d i a) (hd.1 i a)))
  · intro ℓ ι r
    rw [hrec]
    simp only [ajtaiMultilinearExtension, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, Finset.mul_sum]
    rfl
  · intro C
    refine ⟨recombine_eq b C, ?_⟩
    rw [recombine_eq]
    change (∑ i, (b : AjtaiRing q j) ^ i.val • C i) = A.mulVec w ↔
      (∑ i, (b : AjtaiRing q j) ^ i.val • (C i - A.mulVec (v i))) = 0
    rw [hcom]
    simp only [smul_sub]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.symm

end Cslib.Crypto.Protocols.LatticeFolding

end
