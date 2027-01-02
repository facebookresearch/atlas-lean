/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Interaction
public import PhyslibExt.QuantumInfo.ChannelTopology

/-!
# Attainment of the value of a quantum interaction

## i. Overview

At a fixed nonempty finite prover workspace in the verifier-first
even-message model of `PhyslibExt.QuantumInfo.Interaction`, the value
of a verifier (the supremum of its acceptance probability over prover
strategies) is attained: the strategy space — an initial state together
with finitely many channels — is compact, and the acceptance
probability is continuous in the strategy through the continuity of
channel application, composition, tensor products, and measurement
from `PhyslibExt.QuantumInfo.ChannelTopology`. This is the
finite-dimensional attainment statement for that fixed workspace.

## ii. Key results

- `exists_acceptProb_eq_value`: some prover attains the value.

## iii. Table of contents

- Continuity in the strategy: `continuous_acceptProb`.
- Attainment: `exists_acceptProb_eq_value`.

## iv. References

John Watrous, "Quantum computational complexity", in Encyclopedia of
Complexity and Systems Science, Springer, 2009 (arXiv:0804.3401), Section
on quantum interactive proof systems.
-/

@[expose] public section

namespace PhyslibExt.QuantumInfo.Interaction

set_option autoImplicit false

open PhyslibExt.QuantumInfo.ChannelTopology

variable {dV dM dP : Type*} [Fintype dV] [DecidableEq dV] [Fintype dM]
  [DecidableEq dM] [Fintype dP] [DecidableEq dP]

/-- A round is continuous in the prover's channel. -/
private lemma continuous_round (Vi : CPTPMap (dV × dM) (dV × dM)) :
    Continuous (fun Pi : CPTPMap (dM × dP) (dM × dP) => round Vi Pi) := by
  unfold round
  exact continuous_compose.comp₂ continuous_const
    (continuous_tensor.comp₂ continuous_const continuous_id)

/-- The `k`-round channel is continuous in the prover's channels. -/
private lemma continuous_run (k : ℕ)
    (Vs : Fin k → CPTPMap (dV × dM) (dV × dM)) :
    Continuous
      (fun Ps : Fin k → CPTPMap (dM × dP) (dM × dP) => run k Vs Ps) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [run_succ]
    exact continuous_compose.comp₂
      ((continuous_round (Vs (Fin.last k))).comp (continuous_apply (Fin.last k)))
      ((ih (Vs ∘ Fin.castSucc)).comp (Pi.continuous_precomp Fin.castSucc))

/-- Acceptance is continuous in the prover strategy, viewed as the pair of
its initial state and its tuple of channels. -/
lemma continuous_acceptProb {k : ℕ} (V : Verifier k dV dM) :
    Continuous (fun P : MState dP × (Fin k → CPTPMap (dM × dP) (dM × dP)) =>
      acceptProb V ⟨P.1, P.2⟩) := by
  unfold acceptProb
  apply (continuous_measure V.accept true).comp'
  simp only [finalState, ← CPTPMap.assoc_eq_MState_assoc]
  refine continuous_channel_apply.comp₂ ?_ ?_
  · exact continuous_compose.comp₂ continuous_const ((continuous_run k V.step).comp continuous_snd)
  · exact continuous_channel_apply.comp₂ continuous_const
      (continuous_state_prod.comp₂ continuous_const continuous_fst)

/-- **Attainment:** at a fixed nonempty finite prover workspace, some
prover strategy attains the value. -/
lemma exists_acceptProb_eq_value [Nonempty dP] {k : ℕ} (V : Verifier k dV dM) :
    ∃ P : Prover k dM dP, acceptProb V P = value V dP := by
  have hcont : Continuous
      (fun P : MState dP × (Fin k → CPTPMap (dM × dP) (dM × dP)) =>
        acceptProb V ⟨P.1, P.2⟩) :=
    continuous_acceptProb V
  have hcontR : Continuous
      (fun P : MState dP × (Fin k → CPTPMap (dM × dP) (dM × dP)) =>
        ((acceptProb V ⟨P.1, P.2⟩ : Prob) : ℝ)) :=
    (Continuous.comp continuous_subtype_val hcont : Continuous _)
  have hcompact : IsCompact
      (Set.univ :
        Set (MState dP × (Fin k → CPTPMap (dM × dP) (dM × dP)))) :=
    isCompact_univ
  have hne : (Set.univ :
      Set (MState dP × (Fin k → CPTPMap (dM × dP) (dM × dP)))).Nonempty :=
    ⟨(default, fun _ => CPTPMap.id), Set.mem_univ _⟩
  obtain ⟨a, -, hmax⟩ := hcompact.exists_isMaxOn hne hcontR.continuousOn
  refine ⟨⟨a.1, a.2⟩, ?_⟩
  apply le_antisymm
  · exact le_value V ⟨a.1, a.2⟩
  · rw [value_le_iff]
    intro P
    obtain ⟨i, s⟩ := P
    have h := isMaxOn_iff.1 hmax (i, s) (Set.mem_univ _)
    exact Subtype.coe_le_coe.mp h

end PhyslibExt.QuantumInfo.Interaction
