/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MultiscaleHedge
import MathlibExt.GameTheory.RegretModificationRules

/-! # Exact runs and meta-days in multi-scale Hedge -/

namespace Cslib.MachineLearning.MultiscaleHedge

open MathlibExt.GameTheory.Regret

/-- For `n ≥ 2` and `0 < ε ≤ 1`, each zero-based thread `k` of `multiscalePlay` partitions
its horizon into a positive number of complete runs of `H^(k+1)` days, each comprising
`H = blockSize n ε` meta-days of `H^k` days. Each day corresponds bijectively to a triple:
its run index, the number of completed meta-days in that run, and its offset within the
current meta-day. The equivalence uses `finProdFinEquiv`. The target range is that of
`multiscalePlay`, but the partition only needs the block size to be positive. -/
public theorem schedule_partition {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (_hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (k : Fin (numThreads ε)) :
    0 < numRuns n ε k ∧ numRuns n ε k * runLength n ε k = horizon n ε ∧
    runLength n ε k = blockSize n ε * metaLength n ε k ∧
    ∃ e : Fin (horizon n ε) ≃ Fin (numRuns n ε k) × Fin (blockSize n ε) × Fin (metaLength n ε k),
      ∀ t, (e t).1.val = runOf n ε k t ∧ (e t).2.1.val = metaDone n ε k t ∧
        (e t).2.2.val = t.val % runLength n ε k % metaLength n ε k := by
  have hr : numRuns n ε k * runLength n ε k = horizon n ε :=
    Nat.div_mul_cancel (pow_dvd_pow _ k.isLt)
  have hm : runLength n ε k = blockSize n ε * metaLength n ε k := pow_succ' _ _
  let runs := (finCongr hr.symm).trans finProdFinEquiv.symm
  let days := (finCongr hm).trans finProdFinEquiv.symm
  refine ⟨?_, hr, hm, runs.trans (Equiv.prodCongr (Equiv.refl _) days), fun _ => ⟨rfl, rfl, rfl⟩⟩
  apply Nat.pos_of_mul_pos_right (b := runLength n ε k)
  rw [hr]
  exact pow_pos (blockSize_pos hn ε) _

/-- With one action, swap regret is zero for every horizon and all play and loss sequences.
This specializes `MathlibExt.GameTheory.Regret.modificationRegret_id_eq_swapRegret` to `Fin 1`. -/
public theorem swapRegret_fin_one {T : ℕ} (play loss : Fin T → Fin 1 → ℝ) :
    swapRegret play loss = 0 := by
  simpa [modificationRegret] using (modificationRegret_id_eq_swapRegret play loss).symm

end Cslib.MachineLearning.MultiscaleHedge
