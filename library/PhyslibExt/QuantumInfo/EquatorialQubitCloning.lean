/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Optimal one-to-two cloning on the qubit equator

## i. Overview

A cloner receives one pure qubit with equal computational-basis populations and unknown phase.
One tests each reduced output against the original input. The largest fidelity that can be
guaranteed simultaneously for both outputs and every phase is $(1+1/\sqrt2)/2$.

## ii. Key results

* `EquatorialCloning.four_input_bound` bounds the mean of eight fidelities, with two outputs for
  each of the four Pauli $X$ and $Y$ eigenstates, for every CPTP cloner.
* `EquatorialCloning.optimal_cloning` gives the sharp simultaneous guarantee and identifies a
  single-isometry cloner attaining it for both outputs on the entire equator.

## iii. Table of contents

* A. Equatorial inputs and marginal fidelities
* B. An attaining isometry
* C. The four-input bound on the Choi matrix
* D. Optimal fidelity on the equator

## iv. References

D. Bruß, M. Cinchetti, G. M. D'Ariano and C. Macchiavello, *Phase-covariant quantum cloning*,
Physical Review A 62 (2000), no. 1, 012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302),
read in arXiv:quant-ph/9909046v1, (1), p. 1, and §IV, (23)–(25), p. 6, (34)–(37), p. 7.
Their §IV rotates to the real equator, starts with four BB84 states and gives a transformation
with an ancilla. The eight-term mean bound for an unrestricted channel and the alternative
single-isometry attainment below are proved here.
-/

@[expose] public section

noncomputable section

open Matrix HermitianMat Complex Real
open scoped Matrix ComplexOrder RealInnerProductSpace

namespace EquatorialCloning

local notation "Q" => Fin 2
local notation "K" => Fin 2 × Fin 2
private abbrev M (d : Type*) := Matrix d d ℂ
private abbrev C := K × Q

/-! ## A. Equatorial inputs and marginal fidelities -/

private def s : ℝ := √2 / 2

private lemma hs : s ^ 2 = 1 / 2 := by
  unfold s; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sc : (s : ℂ) * (s : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, show s * s = 1 / 2 by nlinarith only [hs]]; norm_num

/-- **Pure equatorial input qubit.** The phase $z$ ranges over the complex unit circle. The ket
is $(|0\rangle+z|1\rangle)/\sqrt2$ in the computational basis.

Source: D. Bruß et al., *Phase-covariant quantum cloning*, Physical Review A 62 (2000), no. 1,
012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302), read in
[arXiv:quant-ph/9909046v1, (1), p. 1](https://arxiv.org/pdf/quant-ph/9909046v1#page=1). -/
def equatorialKet (z : ℂ) (hz : Complex.normSq z = 1) : Ket Q :=
  ⟨![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ) * z], by
    change (∑ i : Q, ‖(![(s : ℂ), (s : ℂ) * z] i)‖ ^ 2) = 1
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mul, Complex.normSq_ofReal, hz]
    nlinarith only [hs]⟩

private def ρ (z : ℂ) (hz : Complex.normSq z = 1) := MState.pure (equatorialKet z hz)
private def P (z : ℂ) : M Q := !![1/2, star z/2; z/2, 1/2]

private lemma rho_m (z : ℂ) (hz : Complex.normSq z = 1) : (ρ z hz).m = P z := by
  ext i j; rw [ρ, MState.pure_apply]
  have zzc : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
  change ![(s : ℂ), (s : ℂ) * z] i * star (![(s : ℂ), (s : ℂ) * z] j) = _
  fin_cases i <;> fin_cases j
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, cons_val_zero,
      RCLike.star_def, conj_ofReal, P, one_div, of_apply, cons_val', cons_val_fin_one]
    linear_combination (norm := ring1) sc
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, cons_val_zero,
      Fin.mk_one, cons_val_one, cons_val_fin_one, star_mul', RCLike.star_def, conj_ofReal, P,
      one_div, of_apply, cons_val']
    linear_combination (norm := ring1) (starRingEnd ℂ) z * sc
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, cons_val_one,
      cons_val_fin_one, Fin.zero_eta, cons_val_zero, RCLike.star_def, conj_ofReal, P, one_div,
      of_apply, cons_val']
    linear_combination (norm := ring1) z * sc
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, Fin.isValue, cons_val_one,
      cons_val_fin_one, star_mul', RCLike.star_def, conj_ofReal, P, one_div, of_apply, cons_val']
    linear_combination (norm := ring1) z * (starRingEnd ℂ) z * sc + zzc / 2

/-- **Fidelities of the two cloned qubits.** Apply any one-to-two qubit channel to the pure
equatorial state of phase $z$. Each number is the Born overlap of its respective reduced output
with the input. No agreement between the two outputs, or between different phases, is assumed.

Source: D. Bruß et al., *Phase-covariant quantum cloning*, Physical Review A 62 (2000), no. 1,
012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302), read in
[arXiv:quant-ph/9909046v1, §IV, after (26), p. 6](https://arxiv.org/pdf/quant-ph/9909046v1#page=6).
The fidelities of both marginals of a general channel are defined here. -/
def marginalFidelities (Φ : CPTPMap Q K) (z : ℂ) (hz : Complex.normSq z = 1) : ℝ × ℝ :=
  let input := MState.pure (equatorialKet z hz)
  ((Φ input).traceRight.exp_val input.M, (Φ input).traceLeft.exp_val input.M)

private def AA (Φ : CPTPMap Q K) (z : ℂ) (hz : Complex.normSq z = 1) :=
  (Φ (ρ z hz)).traceRight.exp_val (ρ z hz).M
private def BB (Φ : CPTPMap Q K) (z : ℂ) (hz : Complex.normSq z = 1) :=
  (Φ (ρ z hz)).traceLeft.exp_val (ρ z hz).M
private def bound : ℝ := (1 + 1 / √2) / 2

private lemma bound_eq : bound = 1 / 2 + s / 2 := by
  unfold bound s; have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); field_simp; nlinarith

/-! ## B. An attaining isometry -/

/-- **An economical equatorial cloning isometry.** Send $|0\rangle$ to $|00\rangle$ and
$|1\rangle$ to $(|01\rangle+|10\rangle)/\sqrt2$. There is no machine register to trace out.

Source: D. Bruß et al., *Phase-covariant quantum cloning*, Physical Review A 62 (2000), no. 1,
012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302), read in
[arXiv:quant-ph/9909046v1, (34)–(35), p. 7](https://arxiv.org/pdf/quant-ph/9909046v1#page=7).
Their attaining transformation (35) uses a two-dimensional ancilla; the alternative isometry
for the computational $xy$ equator is defined here and its optimality is proved here. -/
def embedding : Matrix K Q ℂ := fun a ↦ if a = (0,0) then ![1,0]
  else if a.1 = a.2 then ![0,0] else ![0, ((Real.sqrt 2 / 2 : ℝ) : ℂ)]

private def V : Matrix K Q ℂ := fun a ↦ if a = (0,0) then ![1,0]
  else if a.1 = a.2 then ![0,0] else ![0, (s : ℂ)]

private lemma iso : embeddingᴴ * embedding = 1 := by
  change Vᴴ * V = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, sc]

/-- **Economical channel attaining the equatorial cloning fidelity.** Conjugation by the
isometry $V$ taking $|0\rangle$ to $|00\rangle$ and $|1\rangle$ to
$(|01\rangle+|10\rangle)/\sqrt2$ defines a trace-preserving completely positive map.

Source: D. Bruß et al., *Phase-covariant quantum cloning*, Physical Review A 62 (2000), no. 1,
012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302), read in
[arXiv:quant-ph/9909046v1, (34)–(37), p. 7](https://arxiv.org/pdf/quant-ph/9909046v1#page=7).
The economical attaining channel here differs from their ancilla-assisted construction. -/
def cloner : CPTPMap Q K where
  toLinearMap := MatrixMap.conj embedding
  cp := MatrixMap.conj_isCompletelyPositive _
  TP := by
    intro X; change (embedding * X * embeddingᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso, one_mul]

private def marg (z : ℂ) : M Q := !![3/4, (s : ℂ) * star z/2; (s : ℂ) * z/2, 1/4]

private lemma partials (z : ℂ) (hz : Complex.normSq z = 1) :
    (cloner (ρ z hz)).traceRight.m = marg z ∧ (cloner (ρ z hz)).traceLeft.m = marg z := by
  change (V * (ρ z hz).m * Vᴴ).traceRight = _ ∧ (V * (ρ z hz).m * Vᴴ).traceLeft = _
  rw [rho_m]; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.traceRight, Matrix.traceLeft, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, P, marg] <;> ring_nf <;> linear_combination (norm := ring_nf) sc / 2

private lemma wit (z : ℂ) (hz : Complex.normSq z = 1) :
    AA cloner z hz = bound ∧ BB cloner z hz = bound := by
  have hb : ((marg z * P z).trace).re = bound := by
    have zzc : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
    have h : (marg z * P z).trace = 1/2 + (s : ℂ)/2 := by
      simp [marg, P, Matrix.trace, Fin.sum_univ_two]; linear_combination (norm := ring) (s:ℂ)/2*zzc
    rw [h, bound_eq]; norm_num
  obtain ⟨hA, hB⟩ := partials z hz
  constructor
  · unfold AA; rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    change (((cloner (ρ z hz)).traceRight.m * (ρ z hz).m).trace).re = _; rw [hA, rho_m]; exact hb
  · unfold BB; rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    change (((cloner (ρ z hz)).traceLeft.m * (ρ z hz).m).trace).re = _; rw [hB, rho_m]; exact hb

/-! ## C. The four-input bound on the Choi matrix -/

-- Physlib orders a Choi index as (output, input). Write the graph vertices in reference-A-B order.
private def v (r a b : Q) : C := ((a,b),r)
private def edge (J : M C) (a b : C) := J a b + J b a
private def links (J : M C) :=
  edge J (v 0 0 0) (v 1 1 0) + edge J (v 0 0 0) (v 1 0 1) +
  edge J (v 1 1 1) (v 0 0 1) + edge J (v 1 1 1) (v 0 1 0)

private def output (J : M C) (z : ℂ) : M K := fun a b ↦ ∑ i, ∑ j, P z i j * J (a,i) (b,j)
private def rawScore (J : M C) (z : ℂ) : ℂ :=
  ((output J z).traceRight * P z).trace + ((output J z).traceLeft * P z).trace

-- Expand the four input projectors in the two partial traces; only four undirected edges survive.
-- Extra heartbeats for the ring normalization of the eight Choi contractions.
set_option maxHeartbeats 1500000 in
-- Collect the coefficients of eight Choi contractions.
private lemma quad (J : M C) : rawScore J 1 + rawScore J (-1) + rawScore J I + rawScore J (-I) =
    2 * J.trace + links J := by
  simp only [rawScore, P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.traceRight,
    Matrix.traceLeft, output, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two, links,
    edge, v]
  norm_num [map_ofNat]; ring_nf; simp [Complex.I_sq]; ring

private lemma score_eq (Φ : CPTPMap Q K) (z : ℂ) (hz : Complex.normSq z = 1) :
    AA Φ z hz + BB Φ z hz = (rawScore Φ.choi z).re := by
  unfold AA BB
  rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace]
  change (((Φ.map (ρ z hz).m).traceRight * (ρ z hz).m).trace).re +
    (((Φ.map (ρ z hz).m).traceLeft * (ρ z hz).m).trace).re = _
  have ho : output Φ.choi z = Φ.map (P z) :=
    congrFun (congrArg DFunLike.coe (MatrixMap.choi_map_inv Φ.map)) (P z)
  rw [rho_m]; simp [rawScore, ho]

private def diagRe (J : M C) (a : C) := (J a a).re

-- Test each edge's positive principal block on (1,−√2). Summing the two inequalities at each
-- center gives the √2 bound for the adjacency matrix of the three-vertex star.
private lemma two_by_two (A : M Q) (hA : A.PosSemidef) :
    2 * (A 0 1).re ≤ s * (A 0 0).re + 2 * s * (A 1 1).re := by
  let t : ℂ := (√2 : ℝ)
  let x : Q → ℂ := ![1,-t]
  have h := hA.re_dotProduct_nonneg x
  change 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re at h
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  change 0 ≤ (star (1:ℂ) * (A 0 0 * 1 + A 0 1 * -t) + star (-t) * (A 1 0 * 1 + A 1 1 * -t)).re at h
  have hb : (A 1 0).re = (A 0 1).re := by
    rw [show A 1 0 = star (A 0 1) from (hA.1.apply 1 0).symm]; rfl
  norm_num [t, Complex.add_re, Complex.mul_re, Complex.mul_im, hb] at h
  unfold s; have rt := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  nlinarith only [hr, congrArg (fun t : ℝ ↦ t * (A 0 1).re) rt,
    congrArg (fun t : ℝ ↦ t * √2 * (A 1 1).re) rt]

private lemma spoke (J : M C) (hJ : J.PosSemidef) (a b : C) :
    2 * (J a b).re ≤ s * diagRe J a + 2 * s * diagRe J b :=
  two_by_two (J.submatrix ![a,b] ![a,b]) (hJ.submatrix _)

private lemma links_bound (Φ : CPTPMap Q K) : (links Φ.choi).re ≤ (2*s)*2 := by
  let J := Φ.choi
  have hJ : J.PosSemidef := Φ.choi_PSD_of_CPTP
  have he (a b : C) : (edge J a b).re = 2 * (J a b).re := by
    have hh : J b a = star (J a b) := (hJ.1.apply b a).symm
    simp [edge, hh]; ring
  have tot : ∑ a, diagRe J a = 2 := by
    have h := congrArg Complex.re Φ.Tr_of_choi_of_CPTP
    simpa [Matrix.trace, Matrix.diag_apply, J, diagRe, Complex.re_sum] using h
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at tot
  have pos (a : C) : 0 ≤ diagRe J a := (Complex.nonneg_iff.mp (hJ.diag_nonneg (i := a))).1
  have p := spoke J hJ; change (links J).re ≤ _
  simp only [links, Complex.add_re, he]
  have t := congrArg (fun x : ℝ ↦ 2 * s * x) tot
  have ns : 0 ≤ s := by unfold s; positivity
  unfold v
  nlinarith only [p ((0,0),0) ((1,0),1), p ((0,0),0) ((0,1),1),
    p ((1,1),1) ((0,1),0), p ((1,1),1) ((1,0),0), t,
    mul_nonneg ns (pos ((0,0),1)), mul_nonneg ns (pos ((1,1),0))]

private def ph (i : Fin 4) : ℂ := ![1,-1,I,-I] i
private lemma ph_unit (i : Fin 4) : Complex.normSq (ph i) = 1 := by fin_cases i <;> norm_num [ph]

private lemma mean (Φ : CPTPMap Q K) :
    (∑ i, (AA Φ (ph i) (ph_unit i) + BB Φ (ph i) (ph_unit i))) / 8 ≤ bound := by
  simp_rw [score_eq]; rw [Fin.sum_univ_four]
  change ((rawScore Φ.choi 1).re + (rawScore Φ.choi (-1)).re +
    (rawScore Φ.choi I).re + (rawScore Φ.choi (-I)).re) / 8 ≤ bound
  have h := congrArg Complex.re (quad Φ.choi)
  norm_num only [Complex.add_re, Φ.Tr_of_choi_of_CPTP, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat] at h
  norm_num at h; rw [bound_eq]; linarith only [h, links_bound Φ]

/-- **Four-input bound for equatorial cloning.** Use the four Pauli $X$ and $Y$ eigenstates,
with phases $1,-1,i,-i$. For any CPTP map to two qubits, the arithmetic mean of the eight
single-clone fidelities (both marginals for every input) is at most $(1+1/\sqrt2)/2$.
The channel need not be covariant or symmetric.

Source: D. Bruß et al., *Phase-covariant quantum cloning*, Physical Review A 62 (2000), no. 1,
012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302), read in
[arXiv:quant-ph/9909046v1, §IV, (23)–(25), p. 6](https://arxiv.org/pdf/quant-ph/9909046v1#page=6)
for the four BB84 inputs on the rotated real equator and the symmetric ansatz. The mean bound
for unrestricted channels in the $xy$ basis is proved here. -/
theorem four_input_bound (Φ : CPTPMap Q K) :
    let both := fun (z : ℂ) (hz : Complex.normSq z = 1) ↦
      (marginalFidelities Φ z hz).1 + (marginalFidelities Φ z hz).2
    (both 1 (by norm_num) + both (-1) (by norm_num) + both I (by norm_num) +
      both (-I) (by norm_num)) / 8 ≤ (1 + 1 / Real.sqrt 2) / 2 := by
  have h := mean Φ; rw [Fin.sum_univ_four] at h; exact h

/-! ## D. Optimal fidelity on the equator -/

/-- **Optimal simultaneous guarantee for one-to-two equatorial qubit cloning.** Over all CPTP
maps from one qubit to two, the greatest fidelity guaranteed for both clones on every pure
computational-equator input is $(1+1/\sqrt2)/2$. The economical isometry attains exactly this
fidelity at every phase on each output. No assumption of symmetry or covariance is imposed
on competitors.

Source: D. Bruß et al., *Phase-covariant quantum cloning*, Physical Review A 62 (2000), no. 1,
012302, [DOI](https://doi.org/10.1103/PhysRevA.62.012302), read in
[arXiv:quant-ph/9909046v1, (34)–(37), p. 7](https://arxiv.org/pdf/quant-ph/9909046v1#page=7).
The paper gives the optimal value and attains it with an ancilla. The unrestricted simultaneous
guarantee with the alternative economical witness is proved here. -/
theorem optimal_cloning :
    let B := (1 + 1 / Real.sqrt 2) / 2
    IsGreatest {r : ℝ | ∃ Φ : CPTPMap Q K, ∀ z (hz : Complex.normSq z = 1),
      r ≤ (marginalFidelities Φ z hz).1 ∧ r ≤ (marginalFidelities Φ z hz).2} B ∧
    ∀ z (hz : Complex.normSq z = 1), marginalFidelities cloner z hz = (B,B) := by
  intro B
  have he (z : ℂ) (hz : Complex.normSq z = 1) : marginalFidelities cloner z hz = (B,B) :=
    Prod.ext (wit z hz).1 (wit z hz).2
  refine ⟨⟨⟨cloner, fun z hz ↦
    ⟨(congrArg Prod.fst (he z hz)).ge, (congrArg Prod.snd (he z hz)).ge⟩⟩, ?_⟩, he⟩
  rintro r ⟨Φ, hΦ⟩
  have h (i : Fin 4) : 2 * r ≤ AA Φ (ph i) (ph_unit i) + BB Φ (ph i) (ph_unit i) := by
    obtain ⟨hA,hB⟩ := hΦ (ph i) (ph_unit i); change r ≤ AA _ _ _ at hA; change r ≤ BB _ _ _ at hB
    linarith
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at ht
  change r ≤ bound; linarith only [ht, mean Φ]

end EquatorialCloning
