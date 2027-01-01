/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Optimal unambiguous discrimination of cyclic pure states

## i. Conclusive and inconclusive outcomes

The signal labels have equal priors. Every incorrect conclusive outcome must have probability
zero on that input. The remaining effect is the inconclusive outcome. The constructed measurement
assigns the directions orthogonal to the signal span entirely to it. That is a choice, not
necessary for every such measurement: a conclusive effect may include an unused direction.

## ii. The Gram constraint

On the signal columns, the conclusive effects compress to a diagonal matrix of successful
probabilities. The Gram matrix must dominate this diagonal. Reciprocal vectors realize the
constraint when the columns are linearly independent. The flat Fourier eigenvectors for a
cyclic orbit then determine its exact optimum.
-/

noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder
open MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum
namespace PhyslibExt.QuantumInfo.CyclicUnambiguousDiscrimination

variable {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
/-- Matrix with one normalized ket per column, with no prior factor. -/
private abbrev X (x : I → Ket d) : Matrix d I ℂ := of fun a i ↦ x i a
/-- The signal Gram matrix. -/
private abbrev G (x : I → Ket d) := (X x)ᴴ * X x
/-- Born probability of declaring label $i$ on input $j$. -/
private abbrev prob (E : POVM (Option I) d) (x : I → Ket d) (i j : I) : ℝ :=
  E.measure (MState.pure (x j)) (some i)
/-- Diagonal matrix of conditional success probabilities. -/
private abbrev D (p : I → ℝ) : Matrix I I ℂ := diagonal fun i ↦ (p i : ℂ)
omit [DecidableEq I] in
/-- Real trace of an effect against a pure signal is its quadratic form. -/
private lemma born (E : POVM (Option I) d) (x : I → Ket d) (i j : I) :
    (prob E x i j : ℂ) = star (x j).vec ⬝ᵥ ((E.mats (some i)).mat *ᵥ (x j).vec) := by
  change (inner ℝ (E.mats (some i)) (MState.pure (x j)).M : ℂ) = _
  refine (HermitianMat.inner_eq_trace_rc (E.mats (some i)) (MState.pure (x j)).M).trans ?_
  change (_ * vecMulVec (x j).vec (star (x j).vec)).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
private lemma compress (E : POVM (Option I) d) (x : I → Ket d)
    (h : ∀ i j, i ≠ j → prob E x i j = 0) (i) :
    (X x)ᴴ * (E.mats (some i)).mat * X x = single i i (prob E x i i : ℂ) := by
  let A := (E.mats (some i)).mat
  have hp : A.PosSemidef := HermitianMat.zero_le_iff.mp (E.nonneg _)
  have kill (j) (hne : i ≠ j) : A *ᵥ (x j).vec = 0 :=
    hp.dotProduct_mulVec_zero_iff.mp (by rw [← born, h i j hne]; rfl)
  have entry (k j) : ((X x)ᴴ * A * X x) k j = star (x k).vec ⬝ᵥ (A *ᵥ (x j).vec) := by
    rw [Matrix.mul_assoc]; rfl
  have herm := (hp.conjTranspose_mul_mul_same (X x)).1
  ext k j; by_cases e : i = j
  · subst j; by_cases f : i = k
    · subst k; rw [entry, ← born]; simp [Matrix.single]
    · have z := congrFun₂ herm.eq i k
      rw [conjTranspose_apply, entry i k, kill k f, dotProduct_zero] at z
      have z' := congrArg (starRingEnd ℂ) z; simpa [Matrix.single, f, eq_comm] using z'
  · rw [entry, kill j e, dotProduct_zero]; simp [Matrix.single, e]
private lemma slack (E : POVM (Option I) d) (x : I → Ket d)
    (h : ∀ i j, i ≠ j → prob E x i j = 0) : (G x - D (fun i ↦ prob E x i i)).PosSemidef := by
  have tot := congrArg HermitianMat.mat E.normalized
  rw [Fintype.sum_option, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
    HermitianMat.mat_one] at tot
  have diag : ∑ i, single i i (prob E x i i : ℂ) = D (fun i ↦ prob E x i i) := by
    ext i j; by_cases e : i = j <;> simp [Matrix.sum_apply, Matrix.single, D, e, ite_and]
  have eq : (X x)ᴴ * (E.mats none).mat * X x = G x - D (fun i ↦ prob E x i i) := by
    apply eq_sub_of_add_eq; rw [← diag]; simp_rw [← compress E x h]; rw [← Matrix.sum_mul]
    rw [← Matrix.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add, tot, Matrix.mul_one]
  rw [← eq]; exact (HermitianMat.zero_le_iff.mp (E.nonneg none)).conjTranspose_mul_mul_same _
omit [DecidableEq d] in
private lemma gram_unit (x : I → Ket d) (li : LinearIndependent ℂ (fun i ↦ (x i).vec)) :
    IsUnit (G x) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have lin : Function.Injective (X x).mulVec := Matrix.mulVec_injective_iff.mpr li
  intro v w eq; apply sub_eq_zero.mp
  have h : G x *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, eq, sub_self]
  exact lin ((Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp h
    |>.trans (Matrix.mulVec_zero _).symm)
private lemma realize (x : I → Ket d) (li : LinearIndependent ℂ (fun i ↦ (x i).vec)) (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : (G x - D p).PosSemidef) : ∃ E : POVM (Option I) d,
      ∀ i j, prob E x i j = if i = j then p i else 0 := by
  let X := X x; let G := Xᴴ * X
  let : Invertible G := (gram_unit x li).invertible
  let Y := X * G⁻¹; let P := X * G⁻¹ * Xᴴ
  have gh : G.IsHermitian := (posSemidef_conjTranspose_mul_self _).1
  have yx : Yᴴ * X = 1 := by
    rw [show Yᴴ = G⁻¹ * Xᴴ by dsimp only [Y]; rw [conjTranspose_mul, gh.inv.eq],
      Matrix.mul_assoc, inv_mul_of_invertible]
  have ph : Pᴴ = P := by
    dsimp only [P]
    rw [conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, gh.inv.eq, Matrix.mul_assoc]
  have pp : P * P = P := by
    dsimp only [P]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, show Xᴴ * X = G from rfl,
      ← Matrix.mul_assoc G⁻¹ G, inv_mul_of_invertible, Matrix.one_mul]
  let C (i : I) := p i • vecMulVec (Y.col i) (star (Y.col i))
  have cp (i) : (C i).PosSemidef := (PosSemidef.outer_self_conj _).smul (hp i)
  have add : ∑ i, C i = Y * D p * Yᴴ := by
    ext a b; simp [C, D, Matrix.sum_apply, Matrix.mul_apply,
      diagonal_apply, Complex.real_smul, vecMulVec_apply, mul_assoc, mul_comm]
  have yg : Y * G * Yᴴ = P := by
    dsimp only [Y, P]; rw [Matrix.mul_assoc X, inv_mul_of_invertible, Matrix.mul_one,
    conjTranspose_mul, gh.inv.eq, Matrix.mul_assoc]
  have pq : (1 - P).PosSemidef := by
    have a := posSemidef_conjTranspose_mul_self (1 - P)
    simpa [conjTranspose_sub, ph, Matrix.sub_mul, Matrix.mul_sub, pp] using a
  have comp : (1 - ∑ i, C i).PosSemidef := by
    have z := hs.mul_mul_conjTranspose_same Y
    change (Y * (G - D p) * Yᴴ).PosSemidef at z; rw [Matrix.mul_sub, Matrix.sub_mul, yg, ← add] at z
    convert pq.add z using 1; abel
  let E : POVM (Option I) d := ⟨fun i ↦ i.elim ⟨1 - ∑ j, C j, comp.1⟩ (fun j ↦ ⟨C j, (cp j).1⟩), by
    intro i; cases i with
    | none => exact HermitianMat.zero_le_iff.mpr comp
    | some i => exact HermitianMat.zero_le_iff.mpr (cp i), by
    apply HermitianMat.ext; rw [HermitianMat.mat_finset_sum, Fintype.sum_option]
    change (1 - ∑ j, C j) + ∑ j, C j = 1; abel⟩
  refine ⟨E, fun i j ↦ ?_⟩
  have ip : star (Y.col i) ⬝ᵥ (x j).vec = (1 : Matrix I I ℂ) i j := congrFun₂ yx i j
  have hh := born E x i j
  change (prob E x i j : ℂ) = star (x j).vec ⬝ᵥ (C i *ᵥ (x j).vec) at hh
  dsimp only [C] at hh; rw [Matrix.smul_mulVec, vecMulVec_mulVec, ip, Matrix.one_apply] at hh
  split_ifs at hh ⊢ with e
  · subst j; have ip' : star (x i).vec ⬝ᵥ Y.col i = 1 := by
      rw [star_dotProduct, ip, Matrix.one_apply_eq, star_one]
    simpa [dotProduct_smul, ip'] using congrArg Complex.re hh
  · simpa [dotProduct_smul] using congrArg Complex.re hh

variable {N : ℕ} [NeZero N]
private lemma circ (x : ZMod N → Ket d) (U : unitaryGroup d ℂ) (period : U ^ N = 1)
    (orbit : ∀ i, (x i).vec = (U ^ i.val).val *ᵥ (x 0).vec) :
    G x = circulant (fun i ↦ G x i 0) := by
  have power (k : ℕ) : U ^ (k % N) = U ^ k := by
    conv_rhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, period, one_pow, mul_one]
  have cov (k i : ZMod N) : (x (k + i)).vec = (U ^ k.val).val *ᵥ (x i).vec := by
    rw [orbit, orbit i, mulVec_mulVec, ZMod.val_add, power, pow_add]; rfl
  have shift (k i j : ZMod N) : G x (k + i) (k + j) = G x i j := by
    change star (x (k + i)).vec ⬝ᵥ (x (k + j)).vec = star (x i).vec ⬝ᵥ (x j).vec
    rw [cov, cov, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      show (U ^ k.val).valᴴ * (U ^ k.val).val = 1 from mem_unitaryGroup_iff'.mp (U ^ k.val).2,
      vecMul_one]
  ext i j; change G x i j = G x (i - j) 0; simpa using shift j (i - j) 0
private lemma spec (g : ZMod N → ℂ) :
    spectrum ℂ (circulant g) = Set.range (circulantEigenvalue N g) := by
  let F := fourierMatrix N; let V := fourierMatrixInv N; let Q := diagonal (circulantEigenvalue N g)
  have fv : F * V = 1 := fourierMatrix_mul_inv; have vf : V * F = 1 := mul_eq_one_comm.mp fv
  have eq : circulant g = F * Q * V := calc _ = circulant g * (F * V) := by rw [fv, Matrix.mul_one]
                                      _ = _ := by
                                        rw [← Matrix.mul_assoc, circulant_mul_fourierMatrix]
  have poly : (circulant g).charpoly = Q.charpoly := by
    rw [eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, vf, Matrix.one_mul]
  ext z; rw [mem_spectrum_iff_isRoot_charpoly, poly, ← mem_spectrum_iff_isRoot_charpoly]; simp [Q]
private lemma flat (r j : ZMod N) : star (fourierVec N r j) * fourierVec N r j = 1 := by
  change star (ZMod.toCircle (j * r) : ℂ) * (ZMod.toCircle (j * r) : ℂ) = 1
  change (starRingEnd ℂ) _ * _ = 1
  rw [Complex.conj_mul']; norm_num [Circle.norm_coe]
private lemma flat_norm (r : ZMod N) : star (fourierVec N r) ⬝ᵥ fourierVec N r = (N : ℂ) := by
  change (∑ j, star (fourierVec N r j) * fourierVec N r j) = _
  simp only [flat, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
omit [DecidableEq d] in
private lemma weight (x : ZMod N → Ket d) (g : ZMod N → ℂ) (hg : G x = circulant g) (r : ZMod N) :
    (circulantEigenvalue N g r).re = N * ∑ a, ‖(N : ℂ)⁻¹ * ((X x) *ᵥ fourierVec N r) a‖ ^ 2 := by
  let f := fourierVec N r; let v := X x *ᵥ f
  have norm : ((∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
    rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro a _
    change (‖v a‖ ^ 2 : ℝ) = (starRingEnd ℂ) _ * _; rw [Complex.conj_mul']; push_cast; rfl
  have e : star v ⬝ᵥ v = circulantEigenvalue N g r * (N : ℂ) := by
    change star (X x *ᵥ f) ⬝ᵥ (X x *ᵥ f) = _
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
    change star f ⬝ᵥ ((G x) *ᵥ f) = _
    rw [hg, circulant_mulVec_fourierVec,
      dotProduct_smul, flat_norm]; rfl
  have rn := congrArg Complex.re (norm.trans e)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero] at rn
  change _ = N * ∑ a, ‖(N : ℂ)⁻¹ * v a‖ ^ 2
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum, rn]
  have hz : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
omit [DecidableEq d] in
private lemma tested (x : ZMod N → Ket d) (g : ZMod N → ℂ) (hg : G x = circulant g) (r : ZMod N)
    (p : ZMod N → ℝ) (hs : (G x - D p).PosSemidef) :
    (∑ i, p i) / N ≤ (circulantEigenvalue N g r).re := by
  let f := fourierVec N r; have q := hs.re_dotProduct_nonneg f
  have dd : star f ⬝ᵥ (D p *ᵥ f) = ∑ i, (p i : ℂ) := by
    apply Finset.sum_congr rfl; intro j _; rw [D, mulVec_diagonal]
    change star (f j) * ((p j : ℂ) * f j) = p j; rw [mul_left_comm, flat, mul_one]
  rw [Matrix.sub_mulVec, dotProduct_sub, hg, circulant_mulVec_fourierVec, dotProduct_smul,
    flat_norm, dd] at q
  change 0 ≤ ((circulantEigenvalue N g r) * (N : ℂ)-∑ i, (p i : ℂ)).re at q
  simp [Complex.mul_re] at q
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))).mpr (by linarith)

/-- **Attainable success probabilities for unambiguous discrimination.** The $N$ signals have
uniform priors. A `some i` outcome identifies label $i$: its Born probability must vanish on
every other input separately. `none` is the inconclusive outcome of the same POVM.

Source: A. Chefles and S. M. Barnett, *Optimum Unambiguous Discrimination Between Linearly
Independent Symmetric States*, Phys. Lett. A 250 (1998), 223–229,
[DOI](https://doi.org/10.1016/S0375-9601%2898%2900827-5), read in arXiv:quant-ph/9807023v1,
[Sec. II, p. 2](https://arxiv.org/pdf/quant-ph/9807023v1#page=2). -/
@[expose] public def successes (x : ZMod N → Ket d) : Set ℝ :=
  {t | ∃ E : POVM (Option (ZMod N)) d,
    (∀ i j, i ≠ j → (E.measure (MState.pure (x j)) (some i) : ℝ) = 0) ∧
      t = (∑ i, (E.measure (MState.pure (x i)) (some i) : ℝ)) / N}

/-- **Optimal error-free discrimination of a finite cyclic orbit.** Suppose the $N$ equally likely
pure signals are linearly independent and $\psi_j=U^j\psi_0$ for a unitary $U$ with $U^N=I$. The
greatest mean probability of a conclusive identification is the least eigenvalue of their
unweighted Gram matrix
$G=X^*X$. Equivalently, it is $N\min_r\|w_r\|^2$, where $w_r$ is the negative-frequency Fourier
component $N^{-1}\sum_j e^{-2\pi irj/N}\psi_j$. The effects act on the whole signal space, and the
case where the signals do not span it is proved here.

Source: A. Chefles and S. M. Barnett, *Optimum Unambiguous Discrimination Between Linearly
Independent Symmetric States*, Phys. Lett. A 250 (1998), 223–229,
[DOI](https://doi.org/10.1016/S0375-9601%2898%2900827-5), read in arXiv:quant-ph/9807023v1,
[(3.1)–(3.3), p. 3](https://arxiv.org/pdf/quant-ph/9807023v1#page=3) and
[(3.15)–(3.16), p. 4](https://arxiv.org/pdf/quant-ph/9807023v1#page=4). They give the optimal
probability as $N\min_r|c_r|^2$ and the Fourier expression for these weights in terms of the
signal overlaps. The least-eigenvalue form is derived here. They assume the signals span the
space. -/
public theorem optimal_cyclic (x : ZMod N → Ket d) (U : unitaryGroup d ℂ) (hU : U ^ N = 1)
    (orbit : ∀ i, (x i).vec = (U ^ i.val).val *ᵥ (x 0).vec)
    (li : LinearIndependent ℂ (fun i ↦ (x i).vec)) :
    let X : Matrix d (ZMod N) ℂ := of fun a i ↦ x i a
    let ev := (posSemidef_conjTranspose_mul_self X).1.eigenvalues
    let m := Finset.univ.inf' Finset.univ_nonempty ev
    let w (r : ZMod N) (a : d) := (N : ℂ)⁻¹ * ∑ j, x j a * ZMod.stdAddChar (-(j * r))
    IsGreatest (successes x) m ∧
      m = N * Finset.univ.inf' Finset.univ_nonempty (fun r ↦ ∑ a, ‖w r a‖ ^ 2) := by
  intro X₀ ev m w
  let g := fun i ↦ G x i 0; let μ := circulantEigenvalue N g
  have hg := circ x U hU orbit; have hgpos := posSemidef_conjTranspose_mul_self (X x)
  have range : Set.range μ = Set.range (fun i ↦ (ev i : ℂ)) := by
    rw [← spec g, ← hg]; convert hgpos.1.spectrum_eq_image_range using 1; ext z; simp [ev, X₀]
  have le (j) : m ≤ ev j := Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ev
  change m = ev j at hj
  obtain ⟨r, hr⟩ : (ev j : ℂ) ∈ Set.range μ := range.symm ▸ Set.mem_range_self j
  have hr' : (μ r).re = m := by rw [hr, Complex.ofReal_re, hj]
  have hm : 0 ≤ m := hj ▸ hgpos.eigenvalues_nonneg j
  have nn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have low : (D (fun _ : ZMod N ↦ m)) = m • (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
    ext i k; by_cases e : i = k <;> simp [D, e, Complex.real_smul]
  have slack' : (G x - D (fun _ : ZMod N ↦ m)).PosSemidef := by
    rw [low, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]
    exact (Matrix.PosSemidef.smul_one_le_of_eigenvalues_iff hgpos.1 m).mp le
  obtain ⟨F, hF⟩ := realize x li (fun _ ↦ m) (fun _ ↦ hm) slack'
  refine ⟨⟨⟨F, fun i k ne ↦ by simpa [ne] using hF i k, ?_⟩, ?_⟩, ?_⟩
  · change m = (∑ i, prob F x i i) / N; simp [hF, ZMod.card, nn]
  · rintro t ⟨E, he, rfl⟩; exact (tested x g hg r _ (slack E x he)).trans_eq hr'
  · let b := fun r ↦ ∑ a, ‖w r a‖ ^ 2
    have val (k) : (μ (-k)).re = N * b k := by
      simpa only [b, w, μ, X, Matrix.of_apply, Matrix.mulVec, dotProduct, fourierVec, mul_neg]
        using weight x g hg (-k)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
    change m = (N : ℝ) * Finset.univ.inf' Finset.univ_nonempty b
    apply le_antisymm
    · rw [hk, ← val]
      obtain ⟨j', ej⟩ : μ (-k) ∈ Set.range (fun i ↦ (ev i : ℂ)) := range ▸ Set.mem_range_self (-k)
      rw [← ej, Complex.ofReal_re]; exact le j'
    · have a := Finset.inf'_le b (Finset.mem_univ (-r))
      have bnd := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) N)
      simpa only [← val, neg_neg, hr'] using bnd

end PhyslibExt.QuantumInfo.CyclicUnambiguousDiscrimination
