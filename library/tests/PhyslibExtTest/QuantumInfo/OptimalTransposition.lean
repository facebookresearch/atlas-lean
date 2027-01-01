/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.OptimalTransposition
import Mathlib.Tactic.NormNum

noncomputable section

open OptimalTransposition Matrix Complex
open scoped Matrix Kronecker

namespace OptimalTranspositionExamples

private abbrev Q := Fin 2
private abbrev M := Matrix Q Q ℂ

-- This +Y ket is orthogonal to its conjugate: the identity channel has zero fidelity here,
-- while the optimal transpose approximation reaches 2/3 and reverses its imaginary coherence.
private def yKet : Ket Q := ⟨![(1+I)/2,(-1+I)/2], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]⟩

example : fidelity (CPTPMap.id (dIn := Q)) yKet = 0 ∧ fidelity channel yKet = 2/3 ∧
    ((channel : CPTPMap Q Q) (MState.pure yKet)).m 0 1 = I/6 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fidelity; rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
    change ((MState.pure yKet).m * (MState.pure (conjugateKet yKet)).m).trace.re = _
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, yKet, conjugateKet, Ket.apply,
      MState.pure_apply, Complex.mul_re, Complex.mul_im, map_ofNat]
  · convert (optimal_transposition Q).2 yKet using 1; norm_num
  · change (channel.map (MState.pure yKet).m) 0 1 = _
    rw [channel_apply]; norm_num [Matrix.smul_apply, Matrix.one_apply, yKet, Ket.apply,
      MState.pure_apply, smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

-- A qutrit traceless matrix unit is transposed, not left alone or conjugated entrywise.
example : (channel.map (Matrix.single (0 : Fin 3) 2 I)) 2 0 = I/4 ∧
    (channel.map (Matrix.single (0 : Fin 3) 2 I)) 0 2 = 0 := by
  rw [channel_apply]; norm_num [Matrix.smul_apply, Matrix.single, Matrix.one_apply, smul_eq_mul,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im]

-- In dimension four the SWAP coefficient at (01,10) is 1/20, and the unbalanced (00,11)
-- coefficient vanishes. The high-dimensional test does not enumerate 4⁴ phase strings.
example :
    let pair := fun ψ : Ket (Fin 4) ↦ (MState.pure ψ).m ⊗ₖ (MState.pure ψ).m
    let moment := (1/20 : ℂ) • (∑ i, pair (Ket.basis i)) +
      (1/320 : ℂ) • (∑ k : Fin 4 → Fin 4, pair (phaseKet k))
    moment (0,1) (1,0) = 1/20 ∧ moment (0,0) (1,1) = 0 := by
  intro pair moment
  have h := finite_second_moment (Fin 4)
  change (1 / ((4 : ℂ) * (4+1))) • (∑ i, pair (Ket.basis i)) +
    (4 / ((4 : ℂ)^4 * (4+1))) • (∑ k : Fin 4 → Fin 4, pair (phaseKet k)) = _ at h
  norm_num only [Nat.cast_ofNat, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  have hh : moment = (1/20 : ℂ) • ((1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) +
      Equiv.Perm.permMatrix ℂ (Equiv.prodComm (Fin 4) (Fin 4))) := by
    dsimp only [moment]; convert h using 1; norm_num
  rw [hh]; norm_num [Matrix.smul_apply, Matrix.one_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply]

end OptimalTranspositionExamples
