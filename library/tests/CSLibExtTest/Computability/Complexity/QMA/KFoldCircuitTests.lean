/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.KFoldCircuit

/-!
# Tests: the k-fold threshold verifier circuit
-/

@[expose] public section

namespace CslibTest.Complexity.Classes.QMA

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA

#print axioms kfoldCopyPos_injOn
#print axioms kfoldCopyPos_mem
#print axioms kfoldCopyPos_ne
#print axioms kfoldCounterLayout_injective
#print axioms kfoldCounterLayout_lt
#print axioms kfoldGates_wellFormed
#print axioms acceptProb_applyCircuit_thresholdCounterGates_outputSwap
#print axioms applyCircuit_kfoldFanoutGates

/-- K1-1 copy positions at `k = 2`, `n = 1`, `m = 1`, `a = 1`: copy 0 sends
`0, 1, 2` to `3, 1, 4` and copy 1 sends `0, 1, 2` to `5, 2, 6`. No hypotheses. -/
theorem k1_copy_positions :
    kfoldCopyPos 2 1 1 1 0 0 = 3 ∧
      kfoldCopyPos 2 1 1 1 0 1 = 1 ∧
      kfoldCopyPos 2 1 1 1 0 2 = 4 ∧
      kfoldCopyPos 2 1 1 1 1 0 = 5 ∧
      kfoldCopyPos 2 1 1 1 1 1 = 2 ∧
      kfoldCopyPos 2 1 1 1 1 2 = 6 := by
  decide

#print axioms k1_copy_positions

/-- K1-1 counter layout at `k = 2`, `n = 1`, `m = 1`, `a = 1`: inputs at `3, 5`,
target at `10`, work cells at `7, 8, 9`. No hypotheses. -/
theorem k1_counter_layout :
    kfoldCounterLayout 2 1 1 1 ⟨0, by decide⟩ = 3 ∧
      kfoldCounterLayout 2 1 1 1 ⟨1, by decide⟩ = 5 ∧
      kfoldCounterLayout 2 1 1 1 ⟨2, by decide⟩ = 10 ∧
      kfoldCounterLayout 2 1 1 1 ⟨3, by decide⟩ = 7 ∧
      kfoldCounterLayout 2 1 1 1 ⟨4, by decide⟩ = 8 ∧
      kfoldCounterLayout 2 1 1 1 ⟨5, by decide⟩ = 9 := by
  decide

#print axioms k1_counter_layout

/-- K1-2 layout injectivity at `k = 2`, `n = 1`, `m = 1`, `a = 1`, by deciding the
`Fin 6 → ℕ` function. No hypotheses. -/
theorem k1_layout_injective :
    Function.Injective (kfoldCounterLayout 2 1 1 1) := by
  decide

#print axioms k1_layout_injective

/-- K1-2 degenerate failure at `k = 2`, `n = m = a = 0`: both counter inputs sit at
position `0`, so the layout is not injective and `0 < n + m + a` is necessary. -/
theorem k1_layout_degenerate :
    ¬ Function.Injective (kfoldCounterLayout 2 0 0 0) := by
  intro h
  have heq : kfoldCounterLayout 2 0 0 0 ⟨0, by decide⟩ =
      kfoldCounterLayout 2 0 0 0 ⟨1, by decide⟩ := by
    decide
  have hcon := h heq
  exact absurd (congrArg Fin.val hcon) (by decide)

#print axioms k1_layout_degenerate

/-- K1-3 shared injectivity at `k = 2`, `n = 1`, `m = 1`, `a = 1`, from
`kfoldCounterLayout_injective` with `0 < 1 + 1 + 1`. -/
private theorem k1_readout_inj :
    Function.Injective (kfoldCounterLayout 2 1 1 1) :=
  kfoldCounterLayout_injective (k := 2) (n := 1) (m := 1) (a := 1) (by decide)

/-- K1-3 shared range bound: every layout value is below `11`, from
`kfoldCounterLayout_lt`. -/
private theorem k1_readout_lt :
    ∀ i, kfoldCounterLayout 2 1 1 1 i < 11 :=
  fun i => kfoldCounterLayout_lt (k := 2) (n := 1) (m := 1) (a := 1) i

/-- K1-3 shared target fact: the counter target sits at `10`, hence positive. -/
private theorem k1_readout_tgt :
    0 < kfoldCounterLayout 2 1 1 1
      (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)) := by
  decide

/-- K1-3 shared support fact: `Pi.single 8 1` vanishes whenever the target or a work
cell is set, since its support `8` has bits `7, 8, 9, 10` clear. -/
private theorem k1_readout_vanish :
    ∀ s : Fin (2 ^ 11),
      (qBit (kfoldCounterLayout 2 1 1 1
        (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2))) s.val = 1 ∨
        ∃ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 1 (Fin.natAdd (2 + 1) j)) s.val = 1) →
      Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 s = 0 := by
  intro s h
  by_cases hs : s = 8
  · subst hs
    exfalso
    rcases h with h | h
    · have hne : qBit (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2))) 8 ≠ 1 := by
        decide
      exact hne h
    · obtain ⟨j, hj⟩ := h
      have hne : ∀ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 1 (Fin.natAdd (2 + 1) j)) 8 ≠ 1 := by
        decide
      exact hne j hj
  · exact Pi.single_eq_of_ne hs _

/-- K1-3 shared count: on support `8` exactly one counter input (position `3`) is set,
so the acceptance count is `1`. -/
private theorem k1_readout_count :
    acceptCount (fun i : Fin 2 => decide (qBit
        (kfoldCounterLayout 2 1 1 1 (Fin.castAdd (QuantumGates.thresholdWork 2)
          (Fin.castSucc i))) (8 : Fin (2 ^ 11)).val = 1)) = 1 := by
  simp only [acceptCount, Fin.sum_univ_two]
  have hb0 : qBit (kfoldCounterLayout 2 1 1 1
      (Fin.castAdd (QuantumGates.thresholdWork 2) 0)) 8 = 1 := by
    decide
  have hb1 : qBit (kfoldCounterLayout 2 1 1 1
      (Fin.castAdd (QuantumGates.thresholdWork 2) 1)) 8 = 0 := by
    decide
  simp [hb0, hb1]

/-- K1-3 readout at `k = 2`, `T = 0`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `1`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_zero :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 0
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 1 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_left (by norm_num : ((0 : ℕ) : ℝ) ≤ 1),
      Pi.single_eq_same]
    simp
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_zero

/-- K1-3 readout at `k = 2`, `T = 1`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `1`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_one :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 1
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 1 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_left (by norm_num : ((1 : ℕ) : ℝ) ≤ 1),
      Pi.single_eq_same]
    simp
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_one

/-- K1-3 readout at `k = 2`, `T = 2`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `0`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_two :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 2
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 0 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_right (by norm_num : ¬ ((2 : ℕ) : ℝ) ≤ 1)]
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_two

/-- K1-3 readout at `k = 2`, `T = 3`, on the basis state with exactly input 0 set
(`Pi.single 8 1` over `N = 11`): acceptance `0`. Uses `k1_readout_inj`,
`k1_readout_lt`, `k1_readout_tgt`, `k1_readout_vanish`, `k1_readout_count`, and
`acceptProb_applyCircuit_thresholdCounterGates_outputSwap`. -/
theorem k1_readout_three :
    acceptProb (applyCircuit 11 (QuantumGates.thresholdCounterGates 2 3
        (kfoldCounterLayout 2 1 1 1) ++
        [outputSwap (kfoldCounterLayout 2 1 1 1
          (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)))])
      (Pi.single (8 : Fin (2 ^ 11)) (1 : ℂ))) = 0 := by
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap k1_readout_inj
    k1_readout_lt k1_readout_tgt _ k1_readout_vanish]
  rw [Finset.sum_eq_single_of_mem (8 : Fin (2 ^ 11)) (Finset.mem_univ _)]
  · rw [k1_readout_count, ite_eq_right (by norm_num : ¬ ((3 : ℕ) : ℝ) ≤ 1)]
  · intro b _ hb
    have hz : Pi.single (M := fun _ => ℂ) (8 : Fin (2 ^ 11)) 1 b = 0 :=
      Pi.single_eq_of_ne hb _
    rw [hz]
    simp

#print axioms k1_readout_three

/-- K1-4 fan-out at `k = 2`, `n = 2`, `m = 0`, `a = 0` (`N = 10`) on the input pattern
`basisState [true, false]`: the amplitude moves from index `1` to index `21`, whose
slot bits read `1, 0` in copy 0 (positions `2, 3`) and `1, 0` in copy 1 (positions
`4, 5`). Uses `applyCircuit_kfoldFanoutGates`. -/
theorem k1_fanout_slots :
    applyCircuit (2 + 2 * 0 + kfoldAncilla 2 2 0) (kfoldFanoutGates 2 2 0 0)
        (tensorProd (basisState [true, false])
          (basisState [false, false, false, false, false, false, false, false]))
        (21 : Fin (2 ^ 10)) = 1 ∧
      qBit 2 21 = 1 ∧ qBit 3 21 = 0 ∧ qBit 4 21 = 1 ∧ qBit 5 21 = 0 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have hcirc := applyCircuit_kfoldFanoutGates (k := 2) (n := 2) (m := 0) (a := 0)
    (tensorProd (basisState [true, false])
      (basisState [false, false, false, false, false, false, false, false]))
    (21 : Fin (2 ^ 10))
  rw [hcirc]
  have hF : (((List.range 2).flatMap fun i => (List.range 2).map fun q =>
      (q, kfoldCopyPos 2 2 0 0 i q)).foldr
      (fun p t => QuantumGates.cnotIndex (2 + 2 * 0 + kfoldAncilla 2 2 0) p.1 p.2 t)
      (21 : Fin (2 ^ 10))) = (1 : Fin (2 ^ 10)) := by
    rfl
  rw [hF]
  show (if (1 : ℕ) % 2 ^ 2 = qNumOf [true, false] then (1 : ℂ) else 0) *
      (if (1 : ℕ) / 2 ^ 2 =
        qNumOf [false, false, false, false, false, false, false, false]
        then (1 : ℂ) else 0) = 1
  rw [show qNumOf [true, false] = 1 from by decide,
    show qNumOf [false, false, false, false, false, false, false, false] = 0
      from by decide]
  norm_num

#print axioms k1_fanout_slots

/-- Basis singleton with amplitude `1` (pins the motive explicitly). -/
private abbrev kfoldAssembled_single1 {N : ℕ} (a : Fin (2 ^ N)) :
    Fin (2 ^ N) → ℂ :=
  Pi.single a 1

/-- Pullback of a basis singleton along an involution. -/
private theorem kfoldAssembled_pullback_single {N : ℕ}
    (F : Fin (2 ^ N) → Fin (2 ^ N)) (hF : ∀ s, F (F s) = s)
    (a : Fin (2 ^ N)) :
    (fun s => kfoldAssembled_single1 a (F s)) =
      kfoldAssembled_single1 (F a) := by
  funext s
  simp only [kfoldAssembled_single1]
  by_cases hs : s = F a
  · subst hs
    rw [hF a, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : F s ≠ a := fun hcon => hs (by rw [← hcon, hF s])
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hs]

/-- Combined-index bound for tensor products of singletons. -/
private theorem kfoldAssembled_tensorProd_comb_lt {a b : ℕ}
    (i : Fin (2 ^ a)) (j : Fin (2 ^ b)) :
    i.val + 2 ^ a * j.val < 2 ^ (a + b) := by
  have hi := i.isLt
  have hj := j.isLt
  calc i.val + 2 ^ a * j.val < 2 ^ a + 2 ^ a * j.val :=
        add_lt_add_left hi _
    _ = 2 ^ a * (j.val + 1) := by ring
    _ ≤ 2 ^ a * 2 ^ b :=
        Nat.mul_le_mul_left _ (by omega : j.val + 1 ≤ 2 ^ b)
    _ = 2 ^ (a + b) := by rw [pow_add]

/-- Tensor product of singletons is the combined singleton. -/
private theorem kfoldAssembled_tensorProd_single {a b : ℕ}
    (i : Fin (2 ^ a)) (j : Fin (2 ^ b)) :
    tensorProd (Pi.single i 1) (Pi.single j 1) =
      Pi.single ⟨i.val + 2 ^ a * j.val,
        kfoldAssembled_tensorProd_comb_lt i j⟩ 1 := by
  have hi := i.isLt
  have hmod : (i.val + 2 ^ a * j.val) % 2 ^ a = i.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have hdiv : (i.val + 2 ^ a * j.val) / 2 ^ a = j.val := by
    have hdm := Nat.div_add_mod (i.val + 2 ^ a * j.val) (2 ^ a)
    rw [hmod] at hdm
    conv at hdm => rhs; rw [add_comm]
    have hmul : 2 ^ a * ((i.val + 2 ^ a * j.val) / 2 ^ a) =
        2 ^ a * j.val :=
      add_right_cancel hdm
    exact mul_left_cancel₀ (by positivity) hmul
  funext s
  have hfst : s.val % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
  have hsnd : s.val / 2 ^ a < 2 ^ b :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.pow_add] using s.isLt)
  simp only [tensorProd]
  by_cases h1v : s.val % 2 ^ a = i.val
  · by_cases h2v : s.val / 2 ^ a = j.val
    · have h1 : (⟨s.val % 2 ^ a, hfst⟩ :
          Fin (2 ^ a)) = i := Fin.ext h1v
      have h2 : (⟨s.val / 2 ^ a, hsnd⟩ :
          Fin (2 ^ b)) = j := Fin.ext h2v
      rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      have hdm := Nat.div_add_mod s.val (2 ^ a)
      rw [h2v, h1v] at hdm
      have hcomb : s = ⟨i.val + 2 ^ a * j.val,
          kfoldAssembled_tensorProd_comb_lt i j⟩ := by
        apply Fin.ext
        show s.val = i.val + 2 ^ a * j.val
        rw [← hdm]
        ring
      rw [hcomb, Pi.single_eq_same]
    · have h1 : (⟨s.val % 2 ^ a, hfst⟩ :
          Fin (2 ^ a)) = i := Fin.ext h1v
      have h2 : (⟨s.val / 2 ^ a, hsnd⟩ :
          Fin (2 ^ b)) ≠ j :=
        fun hcon => h2v (congrArg Fin.val hcon)
      rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne h2, mul_zero]
      have hne : s ≠ ⟨i.val + 2 ^ a * j.val,
          kfoldAssembled_tensorProd_comb_lt i j⟩ := by
        intro hcon
        have hval : s.val = i.val + 2 ^ a * j.val :=
          congrArg Fin.val hcon
        have hdiv2 : s.val / 2 ^ a = j.val := by
          rw [hval]
          exact hdiv
        exact h2v hdiv2
      rw [Pi.single_eq_of_ne hne]
  · have h1 : (⟨s.val % 2 ^ a, hfst⟩ :
        Fin (2 ^ a)) ≠ i :=
      fun hcon => h1v (congrArg Fin.val hcon)
    rw [Pi.single_eq_of_ne h1, zero_mul]
    have hne : s ≠ ⟨i.val + 2 ^ a * j.val,
        kfoldAssembled_tensorProd_comb_lt i j⟩ := by
      intro hcon
      have hval : s.val = i.val + 2 ^ a * j.val :=
        congrArg Fin.val hcon
      have hmod2 : s.val % 2 ^ a = i.val := by
        rw [hval]
        exact hmod
      exact h1v hmod2
    rw [Pi.single_eq_of_ne hne]

/-- Initial state for input bit `1` is basis index `7`. -/
private theorem kfoldAssembled_init_true :
    (tensorProd
      (tensorProd (basisState [true] : Fin (2 ^ 1) → ℂ)
        (basisState [true, true] : Fin (2 ^ 2) → ℂ))
      (zeroState (kfoldAncilla 2 1 0)) :
      Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)) → ℂ) =
    Pi.single ⟨7, by decide⟩ 1 := by
  have hb1 : (basisState [true] : Fin (2 ^ 1) → ℂ) =
      Pi.single ⟨1, by decide⟩ 1 := by
    funext s
    fin_cases s <;> simp [basisState, qNumOf]
  have hb2 : (basisState [true, true] : Fin (2 ^ 2) → ℂ) =
      Pi.single ⟨3, by decide⟩ 1 := by
    funext s
    fin_cases s <;> simp [basisState, qNumOf]
  have hz : (zeroState (kfoldAncilla 2 1 0) : Fin (2 ^ 6) → ℂ) =
      Pi.single ⟨0, by decide⟩ 1 := by
    have hq : qNumOf (List.replicate (kfoldAncilla 2 1 0) false) = 0 := by
      decide
    funext s
    simp only [zeroState, basisState, Pi.single_apply, hq]
    by_cases hs : s = ⟨0, by decide⟩
    · subst hs
      simp
    · have hval : s.val ≠ 0 := by
        intro h
        exact hs (Fin.ext h)
      rw [ite_eq_right hval]
      exact (ite_eq_right hs).symm
  rw [hb1, hb2, hz, kfoldAssembled_tensorProd_single,
    kfoldAssembled_tensorProd_single]
  congr 1

/-- Initial state for input bit `0` is basis index `6`. -/
private theorem kfoldAssembled_init_false :
    (tensorProd
      (tensorProd (basisState [false] : Fin (2 ^ 1) → ℂ)
        (basisState [true, true] : Fin (2 ^ 2) → ℂ))
      (zeroState (kfoldAncilla 2 1 0)) :
      Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)) → ℂ) =
    Pi.single ⟨6, by decide⟩ 1 := by
  have hb1 : (basisState [false] : Fin (2 ^ 1) → ℂ) =
      Pi.single ⟨0, by decide⟩ 1 := by
    funext s
    fin_cases s <;> simp [basisState, qNumOf]
  have hb2 : (basisState [true, true] : Fin (2 ^ 2) → ℂ) =
      Pi.single ⟨3, by decide⟩ 1 := by
    funext s
    fin_cases s <;> simp [basisState, qNumOf]
  have hz : (zeroState (kfoldAncilla 2 1 0) : Fin (2 ^ 6) → ℂ) =
      Pi.single ⟨0, by decide⟩ 1 := by
    have hq : qNumOf (List.replicate (kfoldAncilla 2 1 0) false) = 0 := by
      decide
    funext s
    simp only [zeroState, basisState, Pi.single_apply, hq]
    by_cases hs : s = ⟨0, by decide⟩
    · subst hs
      simp
    · have hval : s.val ≠ 0 := by
        intro h
        exact hs (Fin.ext h)
      rw [ite_eq_right hval]
      exact (ite_eq_right hs).symm
  rw [hb1, hb2, hz, kfoldAssembled_tensorProd_single,
    kfoldAssembled_tensorProd_single]
  congr 1

/-- A CNOT maps a basis singleton to the singleton at the image index. -/
private theorem kfoldAssembled_cnot_single {N c t : ℕ} (hct : c ≠ t)
    (hcN : c < N) (htN : t < N) (a : Fin (2 ^ N)) :
    applyCircuit N [QuantumGates.controlledGate QuantumGates.xGate c t]
        (Pi.single a 1) =
      Pi.single (QuantumGates.cnotIndex N c t a) 1 := by
  funext u
  show applyCircuit N [QuantumGates.controlledGate
      QuantumGates.xGate c t] (kfoldAssembled_single1 a) u =
    kfoldAssembled_single1 (QuantumGates.cnotIndex N c t a) u
  have hsing : applyCircuit N [QuantumGates.controlledGate
      QuantumGates.xGate c t] (kfoldAssembled_single1 a) u =
      kfoldAssembled_single1 a (QuantumGates.cnotIndex N c t u) := by
    rw [show applyCircuit N [QuantumGates.controlledGate
        QuantumGates.xGate c t] (kfoldAssembled_single1 a) =
        applyGate N (QuantumGates.controlledGate QuantumGates.xGate c t)
          (kfoldAssembled_single1 a) from rfl]
    simp only [kfoldAssembled_single1]
    exact QuantumGates.applyGate_cnot hct hcN htN _ _
  rw [hsing]
  have htrans := kfoldAssembled_pullback_single
    (QuantumGates.cnotIndex N c t)
    (fun s => QuantumGates.cnotIndex_cnotIndex hct s) a
  exact congrFun htrans u

/-- Fan-out on input `1`: index `7` goes to `31`. -/
private theorem kfoldAssembled_fanout_true :
    applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      (kfoldFanoutGates 2 1 1 0)
      (Pi.single ⟨7, by decide⟩ 1) =
      Pi.single ⟨31, by decide⟩ 1 := by
  funext u
  rw [applyCircuit_kfoldFanoutGates]
  have hpairs : ((List.range 2).flatMap fun i =>
      (List.range 1).map fun q =>
        (q, kfoldCopyPos 2 1 1 0 i q)) = [(0, 3), (0, 4)] := by decide
  rw [hpairs]
  simp only [List.foldr_cons, List.foldr_nil]
  have hF1 : ∀ s, QuantumGates.cnotIndex
      (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 3
      (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 3
        s) = s :=
    fun s => QuantumGates.cnotIndex_cnotIndex (by decide) s
  have hF2 : ∀ s, QuantumGates.cnotIndex
      (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
      (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
        s) = s :=
    fun s => QuantumGates.cnotIndex_cnotIndex (by decide) s
  have t1 := kfoldAssembled_pullback_single _ hF1
    (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  have hF1pt : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0)
      0 3 (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨15, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hF1pt] at t1
  have t2 := kfoldAssembled_pullback_single _ hF2
    (⟨15, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  have hF2pt : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0)
      0 4 (⟨15, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨31, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hF2pt] at t2
  calc kfoldAssembled_single1
          (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 3
            (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
              u))
        = kfoldAssembled_single1
          (⟨15, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
            u) := congrFun t1 _
      _ = kfoldAssembled_single1
          (⟨31, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          u := congrFun t2 u

/-- Fan-out on input `0`: index `6` is fixed. -/
private theorem kfoldAssembled_fanout_false :
    applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      (kfoldFanoutGates 2 1 1 0)
      (Pi.single ⟨6, by decide⟩ 1) =
      Pi.single ⟨6, by decide⟩ 1 := by
  funext u
  rw [applyCircuit_kfoldFanoutGates]
  have hpairs : ((List.range 2).flatMap fun i =>
      (List.range 1).map fun q =>
        (q, kfoldCopyPos 2 1 1 0 i q)) = [(0, 3), (0, 4)] := by decide
  rw [hpairs]
  simp only [List.foldr_cons, List.foldr_nil]
  have hF1 : ∀ s, QuantumGates.cnotIndex
      (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 3
      (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 3
        s) = s :=
    fun s => QuantumGates.cnotIndex_cnotIndex (by decide) s
  have hF2 : ∀ s, QuantumGates.cnotIndex
      (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
      (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
        s) = s :=
    fun s => QuantumGates.cnotIndex_cnotIndex (by decide) s
  have t1 := kfoldAssembled_pullback_single _ hF1
    (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  have hF1pt : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0)
      0 3 (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hF1pt] at t1
  have t2 := kfoldAssembled_pullback_single _ hF2
    (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  have hF2pt : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0)
      0 4 (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hF2pt] at t2
  calc kfoldAssembled_single1
          (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 3
            (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
              u))
        = kfoldAssembled_single1
          (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          (QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 0 4
            u) := congrFun t1 _
      _ = kfoldAssembled_single1
          (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          u := congrFun t2 u

/-- Copies on input `1`: index `31` goes to `7`. -/
private theorem kfoldAssembled_copy_true :
    applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      (kfoldCopyGates 2 1 1 0
        [QuantumGates.controlledGate QuantumGates.xGate 1 0])
      (Pi.single ⟨31, by decide⟩ 1) =
      Pi.single ⟨7, by decide⟩ 1 := by
  have hgs : kfoldCopyGates 2 1 1 0
      [QuantumGates.controlledGate QuantumGates.xGate 1 0] =
      [QuantumGates.controlledGate QuantumGates.xGate 1 3,
       QuantumGates.controlledGate QuantumGates.xGate 2 4] := rfl
  rw [hgs]
  have hsplit : applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      [QuantumGates.controlledGate QuantumGates.xGate 1 3,
       QuantumGates.controlledGate QuantumGates.xGate 2 4]
      (Pi.single ⟨31, by decide⟩ 1) =
      applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
        [QuantumGates.controlledGate QuantumGates.xGate 2 4]
        (applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
          [QuantumGates.controlledGate QuantumGates.xGate 1 3]
          (Pi.single ⟨31, by decide⟩ 1)) := rfl
  rw [hsplit]
  have e0 := kfoldAssembled_cnot_single
    (N := 1 + 2 * 1 + kfoldAncilla 2 1 0) (c := 1) (t := 3)
    (by decide) (by decide) (by decide)
    (⟨31, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  rw [e0]
  have hf0 : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 1 3
      (⟨31, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨23, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hf0]
  have e1 := kfoldAssembled_cnot_single
    (N := 1 + 2 * 1 + kfoldAncilla 2 1 0) (c := 2) (t := 4)
    (by decide) (by decide) (by decide)
    (⟨23, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  rw [e1]
  have hf1 : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 2 4
      (⟨23, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hf1]

/-- Copies on input `0`: index `6` goes to `30`. -/
private theorem kfoldAssembled_copy_false :
    applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      (kfoldCopyGates 2 1 1 0
        [QuantumGates.controlledGate QuantumGates.xGate 1 0])
      (Pi.single ⟨6, by decide⟩ 1) =
      Pi.single ⟨30, by decide⟩ 1 := by
  have hgs : kfoldCopyGates 2 1 1 0
      [QuantumGates.controlledGate QuantumGates.xGate 1 0] =
      [QuantumGates.controlledGate QuantumGates.xGate 1 3,
       QuantumGates.controlledGate QuantumGates.xGate 2 4] := rfl
  rw [hgs]
  have hsplit : applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      [QuantumGates.controlledGate QuantumGates.xGate 1 3,
       QuantumGates.controlledGate QuantumGates.xGate 2 4]
      (Pi.single ⟨6, by decide⟩ 1) =
      applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
        [QuantumGates.controlledGate QuantumGates.xGate 2 4]
        (applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
          [QuantumGates.controlledGate QuantumGates.xGate 1 3]
          (Pi.single ⟨6, by decide⟩ 1)) := rfl
  rw [hsplit]
  have e0 := kfoldAssembled_cnot_single
    (N := 1 + 2 * 1 + kfoldAncilla 2 1 0) (c := 1) (t := 3)
    (by decide) (by decide) (by decide)
    (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  rw [e0]
  have hf0 : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 1 3
      (⟨6, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨14, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hf0]
  have e1 := kfoldAssembled_cnot_single
    (N := 1 + 2 * 1 + kfoldAncilla 2 1 0) (c := 2) (t := 4)
    (by decide) (by decide) (by decide)
    (⟨14, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
  rw [e1]
  have hf1 : QuantumGates.cnotIndex (1 + 2 * 1 + kfoldAncilla 2 1 0) 2 4
      (⟨14, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) =
      (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) := by
    decide
  rw [hf1]

/-- `acceptCount` on two predicates. -/
private theorem kfoldAssembled_acceptCount_two (p : Fin 2 → Bool) :
    acceptCount p =
      (if p 0 then (1 : ℝ) else 0) + (if p 1 then 1 else 0) := by
  unfold acceptCount
  rw [Fin.sum_univ_two]

/-- The target is the counter-layout target position. -/
private theorem kfoldAssembled_target_eq :
    kfoldTarget 2 1 1 0 = kfoldCounterLayout 2 1 1 0
      (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)) := by
  decide

/-- Two-copy CNOT verifier (`k = 2`, `T = 1`, `n = m = 1`, `a = 0`) rejects input `1`
with both witness bits set: the copy outputs are `1 XOR 1 = 0`. -/
theorem kfoldAssembled_cnotVerifier_rejects_one :
    acceptProb (applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      (kfoldGates 2 1 1 1 0
        [QuantumGates.controlledGate QuantumGates.xGate 1 0])
      (tensorProd (tensorProd (basisState [true])
        (basisState [true, true]))
        (zeroState (kfoldAncilla 2 1 0)))) = 0 := by
  have hL : Function.Injective (kfoldCounterLayout 2 1 1 0) := by decide
  have hLN : ∀ i, kfoldCounterLayout 2 1 1 0 i <
      1 + 2 * 1 + kfoldAncilla 2 1 0 := by decide
  have htgt : 0 < kfoldCounterLayout 2 1 1 0
      (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)) := by decide
  have hφ : ∀ s : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)),
      (qBit (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
        (QuantumGates.thresholdWork 2) (Fin.last 2))) s.val = 1 ∨
        ∃ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 0
            (Fin.natAdd (2 + 1) j)) s.val = 1) →
        kfoldAssembled_single1 (⟨7, by decide⟩ :
          Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) s = (0 : ℂ) := by
    intro s h
    by_cases hs : s = (⟨7, by decide⟩ :
      Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
    · subst hs
      exfalso
      have hT : ¬ qBit (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
          (QuantumGates.thresholdWork 2) (Fin.last 2))) 7 = 1 := by decide
      have hW : ¬ ∃ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 0
            (Fin.natAdd (2 + 1) j)) 7 = 1 := by decide
      exact h.elim hT (fun hex => hW hex)
    · simp only [kfoldAssembled_single1]
      exact Pi.single_eq_of_ne hs 1
  rw [kfoldGates, applyCircuit_append, applyCircuit_append,
    applyCircuit_append, kfoldAssembled_init_true,
    kfoldAssembled_fanout_true, kfoldAssembled_copy_true,
    ← applyCircuit_append, kfoldAssembled_target_eq]
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap hL hLN htgt
    (Pi.single (⟨7, by decide⟩ :
      Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) 1) hφ]
  have hL0 : kfoldCounterLayout 2 1 1 0 (Fin.castAdd
      (QuantumGates.thresholdWork 2) (Fin.castSucc (0 : Fin 2))) = 3 := by
    decide
  have hL1 : kfoldCounterLayout 2 1 1 0 (Fin.castAdd
      (QuantumGates.thresholdWork 2) (Fin.castSucc (1 : Fin 2))) = 4 := by
    decide
  have hd0 : decide (qBit 3 7 = 1) = false := by decide
  have hd1 : decide (qBit 4 7 = 1) = false := by decide
  have hac : ¬ ((1 : ℕ) : ℝ) ≤ acceptCount (fun i : Fin 2 => decide (qBit
      (kfoldCounterLayout 2 1 1 0 (Fin.castAdd (QuantumGates.thresholdWork 2)
        (Fin.castSucc i))) 7 = 1)) := by
    simp only [kfoldAssembled_acceptCount_two]
    rw [hL0, hL1, hd0, hd1]
    simp only [Bool.false_eq_true, ite_false]
    norm_num
  have hsum0 : (∑ s : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)),
        if ((1 : ℕ) : ℝ) ≤ acceptCount (fun i : Fin 2 => decide (qBit
          (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
            (QuantumGates.thresholdWork 2) (Fin.castSucc i))) s.val = 1))
        then (starRingEnd ℂ (kfoldAssembled_single1
          (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          s) *
          kfoldAssembled_single1
          (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          s).re
        else 0) =
      (if ((1 : ℕ) : ℝ) ≤ acceptCount (fun i : Fin 2 => decide (qBit
        (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
          (QuantumGates.thresholdWork 2) (Fin.castSucc i))) 7 = 1))
      then (starRingEnd ℂ (kfoldAssembled_single1
        (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
        (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))) *
        kfoldAssembled_single1
        (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
        (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))).re
      else 0) := by
    apply Finset.sum_eq_single
      (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
    · intro b _ hbv
      have hb0 : kfoldAssembled_single1
          (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          b = (0 : ℂ) := by
        simp only [kfoldAssembled_single1]
        exact Pi.single_eq_of_ne hbv 1
      have hw0 : (starRingEnd ℂ (kfoldAssembled_single1
          (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          b) *
          kfoldAssembled_single1
          (⟨7, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          b).re = 0 := by
        rw [hb0]
        simp
      rw [hw0]
      split <;> rfl
    · intro hcon
      exact False.elim (hcon (Finset.mem_univ _))
  exact hsum0.trans (ite_eq_right hac)

#print axioms kfoldAssembled_cnotVerifier_rejects_one

/-- Two-copy CNOT verifier (`k = 2`, `T = 1`, `n = m = 1`, `a = 0`) accepts input `0`
with both witness bits set: the copy outputs are `0 XOR 1 = 1`. -/
theorem kfoldAssembled_cnotVerifier_accepts_zero :
    acceptProb (applyCircuit (1 + 2 * 1 + kfoldAncilla 2 1 0)
      (kfoldGates 2 1 1 1 0
        [QuantumGates.controlledGate QuantumGates.xGate 1 0])
      (tensorProd (tensorProd (basisState [false])
        (basisState [true, true]))
        (zeroState (kfoldAncilla 2 1 0)))) = 1 := by
  have hL : Function.Injective (kfoldCounterLayout 2 1 1 0) := by decide
  have hLN : ∀ i, kfoldCounterLayout 2 1 1 0 i <
      1 + 2 * 1 + kfoldAncilla 2 1 0 := by decide
  have htgt : 0 < kfoldCounterLayout 2 1 1 0
      (Fin.castAdd (QuantumGates.thresholdWork 2) (Fin.last 2)) := by decide
  have hφ : ∀ s : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)),
      (qBit (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
        (QuantumGates.thresholdWork 2) (Fin.last 2))) s.val = 1 ∨
        ∃ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 0
            (Fin.natAdd (2 + 1) j)) s.val = 1) →
        kfoldAssembled_single1 (⟨30, by decide⟩ :
          Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) s = (0 : ℂ) := by
    intro s h
    by_cases hs : s = (⟨30, by decide⟩ :
      Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
    · subst hs
      exfalso
      have hT : ¬ qBit (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
          (QuantumGates.thresholdWork 2) (Fin.last 2))) 30 = 1 := by decide
      have hW : ¬ ∃ j : Fin (QuantumGates.thresholdWork 2),
          qBit (kfoldCounterLayout 2 1 1 0
            (Fin.natAdd (2 + 1) j)) 30 = 1 := by decide
      exact h.elim hT (fun hex => hW hex)
    · simp only [kfoldAssembled_single1]
      exact Pi.single_eq_of_ne hs 1
  rw [kfoldGates, applyCircuit_append, applyCircuit_append,
    applyCircuit_append, kfoldAssembled_init_false,
    kfoldAssembled_fanout_false, kfoldAssembled_copy_false,
    ← applyCircuit_append, kfoldAssembled_target_eq]
  rw [acceptProb_applyCircuit_thresholdCounterGates_outputSwap hL hLN htgt
    (Pi.single (⟨30, by decide⟩ :
      Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0))) 1) hφ]
  have hL0 : kfoldCounterLayout 2 1 1 0 (Fin.castAdd
      (QuantumGates.thresholdWork 2) (Fin.castSucc (0 : Fin 2))) = 3 := by
    decide
  have hL1 : kfoldCounterLayout 2 1 1 0 (Fin.castAdd
      (QuantumGates.thresholdWork 2) (Fin.castSucc (1 : Fin 2))) = 4 := by
    decide
  have hd0 : decide (qBit 3 30 = 1) = true := by decide
  have hd1 : decide (qBit 4 30 = 1) = true := by decide
  have hac : ((1 : ℕ) : ℝ) ≤ acceptCount (fun i : Fin 2 => decide (qBit
      (kfoldCounterLayout 2 1 1 0 (Fin.castAdd (QuantumGates.thresholdWork 2)
        (Fin.castSucc i))) 30 = 1)) := by
    simp only [kfoldAssembled_acceptCount_two]
    rw [hL0, hL1, hd0, hd1]
    simp only [ite_true]
    norm_num
  have hw1 : (starRingEnd ℂ (kfoldAssembled_single1
      (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
      (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))) *
      kfoldAssembled_single1
      (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
      (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))).re
      = 1 := by
    simp only [kfoldAssembled_single1]
    rw [Pi.single_eq_same]
    simp
  have hsum0 : (∑ s : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)),
        if ((1 : ℕ) : ℝ) ≤ acceptCount (fun i : Fin 2 => decide (qBit
          (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
            (QuantumGates.thresholdWork 2) (Fin.castSucc i))) s.val = 1))
        then (starRingEnd ℂ (kfoldAssembled_single1
          (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          s) *
          kfoldAssembled_single1
          (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          s).re
        else 0) =
      (if ((1 : ℕ) : ℝ) ≤ acceptCount (fun i : Fin 2 => decide (qBit
        (kfoldCounterLayout 2 1 1 0 (Fin.castAdd
          (QuantumGates.thresholdWork 2) (Fin.castSucc i))) 30 = 1))
      then (starRingEnd ℂ (kfoldAssembled_single1
        (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
        (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))) *
        kfoldAssembled_single1
        (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
        (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))).re
      else 0) := by
    apply Finset.sum_eq_single
      (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
    · intro b _ hbv
      have hb0 : kfoldAssembled_single1
          (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          b = (0 : ℂ) := by
        simp only [kfoldAssembled_single1]
        exact Pi.single_eq_of_ne hbv 1
      have hw0 : (starRingEnd ℂ (kfoldAssembled_single1
          (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          b) *
          kfoldAssembled_single1
          (⟨30, by decide⟩ : Fin (2 ^ (1 + 2 * 1 + kfoldAncilla 2 1 0)))
          b).re = 0 := by
        rw [hb0]
        simp
      rw [hw0]
      split <;> rfl
    · intro hcon
      exact False.elim (hcon (Finset.mem_univ _))
  exact hsum0.trans (by rw [ite_eq_left hac, hw1])

#print axioms kfoldAssembled_cnotVerifier_accepts_zero

end CslibTest.Complexity.Classes.QMA
