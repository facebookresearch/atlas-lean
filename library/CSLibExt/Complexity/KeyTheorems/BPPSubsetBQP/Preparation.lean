/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.BasisGates
public import CSLibExt.Computability.Complexity.QuantumGates.PathSumGap

/-!
# Random bits and output measurement

A square root of NOT on each clean coin qubit gives equal squared amplitudes. An injective
map of the basis branches preserves their weights, even when arbitrary garbage is retained.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

namespace Simulation

/-- Both entries of the first column of the exact square root of NOT have squared norm one half.
-/
theorem coin_weight (b : Fin 2) :
    Complex.normSq (complexOfGRatMatrix vGate b 0) = 1 / 2 := by
  fin_cases b <;> norm_num [complexOfGRatMatrix, vGate, toComplex_gaussRatEnc, Complex.normSq_apply]

/-- An assignment of `m` independently prepared coin digits has squared amplitude `1 / 2 ^ m`. -/
theorem joint_coin_weight {m : ℕ} (b : Fin m → Fin 2) :
    Complex.normSq (∏ j, complexOfGRatMatrix vGate (b j) 0) = 1 / 2 ^ m := by
  simp [map_prod, coin_weight]

end Simulation

end

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

namespace Simulation

/-- Computational-basis indices for a register of fixed width. -/
abbrev Basis (N : ℕ) := Fin (2 ^ N)
/-- The computational basis vector for one index. -/
noncomputable abbrev ket {N : ℕ} (s : Basis N) : Basis N → ℂ := Pi.single s 1

/-- A single 2-local evolution is linear, directly from its four-term definition. -/
theorem gate_linear {N : ℕ} (g : QGate) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (ψ : ι → Basis N → ℂ) :
    applyGate N g (∑ i, c i • ψ i) = ∑ i, c i • applyGate N g (ψ i) := by
  classical
  funext u
  simp only [applyGate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- A gate list distributes over a finite linear combination of states, preserving its
coefficients. -/
theorem circuit_linear {N : ℕ} (gs : List QGate) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (ψ : ι → Basis N → ℂ) :
    applyCircuit N gs (∑ i, c i • ψ i) = ∑ i, c i • applyCircuit N gs (ψ i) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change applyCircuit N gs (applyGate N g _) = ∑ i, c i • applyCircuit N gs (applyGate N g (ψ i))
    rw [gate_linear, ih]

/-- A spectator embedding sends a basis vector to the column of the local gate, with the other
bits fixed. -/
theorem on_ket {N q p : ℕ} {U : Matrix (Fin 2) (Fin 2) GRat}
    (hq : q < N) (hw : QGateWellFormed N (embeddedGate U q p)) (s : Basis N) :
    applyGate N (embeddedGate U q p) (ket s) =
      ∑ b : Fin 2, complexOfGRatMatrix U b (qBit q s.val) • ket (setQBit N q b s) := by
  classical
  funext u
  simp only [applyGate_embeddedGate hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  trans complexOfGRatMatrix U (qBit q u.val) (qBit q s.val) * ket s (setQBit N q (qBit q s.val) u)
  · apply Finset.sum_eq_single (qBit q s.val)
    · intro b _ hb
      have hne : setQBit N q b u ≠ s := fun e => hb ((qBit_setQBit_self hq b u).symm.trans
        (congrArg (fun z : Basis N => qBit q z.val) e))
      simp [ket, Pi.single_eq_of_ne hne]
    · simp
  · symm
    rw [Finset.sum_eq_single (qBit q u.val)]
    · congr 1
      have iff₀ : u = setQBit N q (qBit q u.val) s ↔ setQBit N q (qBit q s.val) u = s := by
        constructor
        · intro e
          conv_lhs => rw [e]
          rw [setQBit_setQBit hq, setQBit_qBit]
        · intro e
          conv_rhs => rw [← e]
          rw [setQBit_setQBit hq, setQBit_qBit]
      simp only [ket, Pi.single_apply, iff₀]
    · intro b _ hb
      have hne : u ≠ setQBit N q b s := fun e => hb ((qBit_setQBit_self hq b s).symm.trans
        (congrArg (fun z : Basis N => qBit q z.val) e.symm))
      simp [ket, Pi.single_eq_of_ne hne]
    · simp

/-- One embedded square-root-of-NOT gate per coin, with a common spectator qubit. -/
def prepare (start spectator : ℕ) (k : ℕ) : List QGate :=
  (List.range k).map fun j => embeddedGate vGate (start + j) spectator

/-- Install the supplied coin digits in consecutive positions of a basis index. -/
def assignCoins {N : ℕ} : (k start : ℕ) → (Fin k → Fin 2) → Basis N → Basis N
  | 0, _, _, s => s
  | k + 1, start, f, s => assignCoins k (start + 1) (fun i => f i.succ) (setQBit N start (f 0) s)

/-- Installing a coin string preserves bits strictly before or after its assigned interval. -/
theorem assign_other {N : ℕ} (k start j : ℕ) (f : Fin k → Fin 2) (s : Basis N)
    (h : j < start ∨ start + k ≤ j) : qBit j (assignCoins k start f s).val = qBit j s.val := by
  induction k generalizing start s with
  | zero => rfl
  | succ k ih => rw [assignCoins, ih (start + 1) _ _ (by omega), qBit_setQBit_of_ne (by omega)]

/-- Each bit inside the coin interval reads back the digit assigned to it. -/
theorem assign_read {N : ℕ} (k start : ℕ) (hs : start + k ≤ N) (f : Fin k → Fin 2) (s : Basis N)
    (j : Fin k) : qBit (start + j.val) (assignCoins k start f s).val = f j := by
  induction k generalizing start s with
  | zero => exact j.elim0
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.add_zero, assignCoins]
      rw [assign_other _ _ _ _ _ (Or.inl (Nat.lt_succ_self _)), qBit_setQBit_self (by omega)]
    | succ j =>
      simpa only [assignCoins, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val] using
        ih (start + 1) (by omega) (fun i => f i.succ) (setQBit N start (f 0) s) j

/-- Summing over an extra binary digit amounts to summing over its first digit and its remaining
tuple. -/
theorem sum_coins_succ {k : ℕ} {A : Type*} [AddCommMonoid A] (F : (Fin (k + 1) → Fin 2) → A) :
    ∑ f, F f = ∑ b : Fin 2, ∑ g : Fin k → Fin 2, F (Fin.cons b g) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 2)).sum_comp F, Fintype.sum_prod_type]
  rfl

/-- Product of the first-column amplitudes for one assignment of the coins. -/
def amplitude {k : ℕ} (f : Fin k → Fin 2) : ℂ := ∏ j, complexOfGRatMatrix vGate (f j) 0

/-- Preparing a nonempty coin interval applies its first gate and then prepares the suffix. -/
theorem prepare_succ (start p k : ℕ) : prepare start p (k + 1) =
    embeddedGate vGate start p :: prepare (start + 1) p k := by
  simp [prepare, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_assoc,
      Nat.add_comm 1]

/-- Applying the preparation gates to a basis state with clean coin wires gives the sum over all
assignments with their product amplitudes. -/
theorem prepare_ket {N p : ℕ} (hp : p < N) (start k : ℕ) (hsp : p < start)
    (hN : start + k ≤ N) (s : Basis N) (hz : ∀ i < k, qBit (start + i) s.val = 0) :
    applyCircuit N (prepare start p k) (ket s) =
      ∑ f : Fin k → Fin 2, amplitude f • ket (assignCoins k start f s) := by
  induction k generalizing start s with
  | zero => simp [prepare, applyCircuit, assignCoins, amplitude]
  | succ k ih =>
    have hs : start < N := by omega
    have hw := embeddedGate_wellFormed vGate vGate_unitary hsp.ne' hs hp
    have hz₀ : qBit start s.val = 0 := by simpa using hz 0 (by omega)
    have rest (b : Fin 2) := ih (start + 1) (by omega) (by omega)
      (setQBit N start b s) (fun i hi => by
        rw [qBit_setQBit_of_ne (by omega), show start + 1 + i = start + (i + 1) by omega]
        exact hz _ (by omega))
    rw [prepare_succ]
    change applyCircuit N (prepare (start + 1) p k) (applyGate N _ (ket s)) = _
    rw [on_ket hs hw, hz₀, circuit_linear, sum_coins_succ]
    apply Finset.sum_congr rfl
    intro b _
    rw [rest, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro f _
    simp only [smul_smul, assignCoins, Fin.cons_zero, Fin.cons_succ, amplitude, Fin.prod_univ_succ]

/-- The tensor-product initial state is the single basis vector at the padded input index. -/
theorem init_ket (x : List Bool) (a : ℕ) : bqpInitState x a = ket (bqpInitIndex x a) := by
  have hx : qNumOf x < 2 ^ x.length := qNumOf_lt_two_pow_add x 0
  funext t
  change (if t.val % 2 ^ x.length = qNumOf x then (1 : ℂ) else 0) *
    (if t.val / 2 ^ x.length = 0 then 1 else 0) = _
  simp only [ket, Pi.single_apply]
  by_cases he : t = bqpInitIndex x a
  · subst t
    simp [bqpInitIndex, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
  · have hn : t.val ≠ qNumOf x := fun e => he (Fin.ext e)
    by_cases h : t.val / 2 ^ x.length = 0
    · have hl := (Nat.div_eq_zero_iff.mp h).resolve_left (by positivity : 2 ^ x.length ≠ (0 : ℕ))
      simp [h, he, Nat.mod_eq_of_lt hl, hn]
    · simp [h, he]

/-- Every position above the raw input is zero in the initial basis index. -/
theorem init_high (x : List Bool) (a i : ℕ) (hi : x.length ≤ i) :
    qBit i (bqpInitIndex x a).val = 0 := by
  have hx : qNumOf x < 2 ^ x.length := qNumOf_lt_two_pow_add x 0
  have hl := hx.trans_le (Nat.pow_le_pow_right (by decide) hi)
  ext; simp [qBit, bqpInitIndex, Nat.div_eq_of_lt hl]

/-- When basis indices are distinct, the squared amplitude of their superposition at a point
receives at most one contribution. -/
theorem norm_ket_sum {N : ℕ} {ι : Type*} [Fintype ι] (u : ι → Basis N)
    (hu : Function.Injective u) (c : ι → ℂ) (s : Basis N) :
    Complex.normSq ((∑ i, c i • ket (u i)) s) =
      ∑ i, if s = u i then Complex.normSq (c i) else 0 := by
  classical
  by_cases h : ∃ i, u i = s
  · obtain ⟨i, rfl⟩ := h
    simp [ket, Pi.single_apply, hu.eq_iff, Finset.sum_apply]
  · have he (i : ι) : s ≠ u i := fun e => h ⟨i, e.symm⟩
    simp [ket, he, Finset.sum_apply]

/-- The acceptance probability for distinct basis branches is the sum of the weights of the
branches with output bit one. -/
theorem measure_ket_sum {N : ℕ} {ι : Type*} [Fintype ι] (u : ι → Basis N)
    (hu : Function.Injective u) (c : ι → ℂ) :
    acceptProb (∑ i, c i • ket (u i)) = ∑ i, if qBit 0 (u i).val = 1 then
        Complex.normSq (c i) else 0 := by
  classical
  have hn (z : ℂ) : (starRingEnd ℂ z * z).re = Complex.normSq z := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  simp only [acceptProb, hn, norm_ket_sum u hu c]
  trans ∑ s : Basis N, ∑ i, if qBit 0 s.val = 1 then
    (if s = u i then Complex.normSq (c i) else 0) else 0
  · apply Finset.sum_congr rfl
    intro s _; by_cases h : qBit 0 s.val = 1 <;> simp [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (u i)]
  · simp
  · intro s _ he; simp [he]
  · simp

/-- Measure an actual circuit following coin preparation. Its permutation semantics on the support
alone suffices; junk and external work qubits need not form a separate contiguous register. -/
theorem prepare_then_count (x : List Bool) (a start k : ℕ) (hx : x.length ≤ start)
    (hstart : 0 < start) (hk : start + k ≤ x.length + a) (post : List QGate)
    (u : (Fin k → Fin 2) → Basis (x.length + a)) (hu : Function.Injective u)
    (hpost : ∀ f, applyCircuit _ post (ket (assignCoins k start f (bqpInitIndex x a))) = ket (u f))
    (R : List Bool × List Bool → Bool)
    (ho : ∀ f, qBit 0 (u f).val = 1 ↔ R (x, List.ofFn (fun i => finTwoEquiv (f i))) = true) :
    acceptProb (applyCircuit _ (prepare start 0 k ++ post) (bqpInitState x a)) =
      ({r : Fin k → Bool | R (x, List.ofFn r) = true}.ncard : ℝ) / 2 ^ k := by
  classical
  rw [applyCircuit_append, init_ket, prepare_ket (by omega) _ _ hstart hk _
    (fun i _ => init_high _ _ _ (by omega)), circuit_linear]
  simp only [hpost, measure_ket_sum u hu, amplitude, joint_coin_weight, ho]
  let e := Equiv.piCongrRight (fun _ : Fin k => finTwoEquiv)
  let weight := fun r : Fin k → Bool => if R (x, List.ofFn r) then (1 : ℝ) / 2 ^ k else 0
  change ∑ f, weight (e f) = _
  rw [e.sum_comp weight]
  unfold weight
  rw [← Finset.sum_filter]
  have hc : (Finset.univ.filter (fun r : Fin k → Bool => R (x, List.ofFn r) = true)).card =
      {r : Fin k → Bool | R (x, List.ofFn r) = true}.ncard := by
        rw [← Set.ncard_coe_finset]; congr; ext; simp
  simp [hc, div_eq_mul_inv]

end Simulation

end

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Simulation Nand
namespace Compiler

/-- Move a computed verdict into the low qubit without assuming the old value was zero. -/
def readout (q : ℕ) : List QGate :=
  [controlledGate xGate q 0, controlledGate xGate 0 q, controlledGate xGate q 0]

/-- Action of the readout swap on basis indices. -/
def readoutIndex (N q : ℕ) (s : Basis N) := cnotIndex N q 0 (cnotIndex N 0 q (cnotIndex N q 0 s))

/-- The three-gate readout circuit acts on a basis state by the readout index permutation. -/
theorem readout_ket {N q : ℕ} (hp : 0 < q) (hq : q < N) (s : Basis N) :
    applyCircuit N (readout q) (ket s) = ket (readoutIndex N q s) := by
  simp only [readout, applyCircuit, List.foldl_cons, List.foldl_nil, ket, readoutIndex,
    applyGate_cnot_single hp.ne' hq (hp.trans hq), applyGate_cnot_single hp.ne (hp.trans hq) hq]

/-- At its target, CNOT writes the exclusive-or of the control and previous target bits. -/
theorem cnot_read {N c t : ℕ} (ht : t < N) (s : Basis N) :
    readBit t (cnotIndex N c t s) = (readBit c s ^^ readBit t s) := by
  unfold cnotIndex readBit
  by_cases h : qBit c s.val = 1
  · simp only [h, ite_true, qBit_flipBit_self ht, decide_true, Bool.true_xor]
    generalize qBit t s.val = z; fin_cases z <;> rfl
  · simp [h]

/-- The value of any nontarget wire is unchanged by CNOT. -/
theorem cnot_other {N c t j : ℕ} (h : j ≠ t) (s : Basis N) :
    readBit j (cnotIndex N c t s) = readBit j s := by
  unfold cnotIndex; split
  · simp only [readBit, qBit_flipBit_of_ne h]
  · rfl

/-- After the readout swap, qubit zero holds the old verdict bit. -/
theorem readout_correct {N q : ℕ} (hp : 0 < q) (hq : q < N) (s : Basis N) :
    readBit 0 (readoutIndex N q s) = readBit q s := by
  simp only [readoutIndex, cnot_read (hp.trans hq), cnot_read hq, cnot_other hp.ne,
      cnot_other hp.ne']
  cases readBit 0 s <;> cases readBit q s <;> rfl

/-- The readout permutation preserves distinctness of basis branches. -/
theorem readout_inj {N q : ℕ} (h : 0 < q) : Function.Injective (readoutIndex N q) :=
  ((cnotEquiv N q 0 h.ne').injective).comp
    (((cnotEquiv N 0 q h.ne).injective).comp ((cnotEquiv N q 0 h.ne').injective))

/-- The readout swap is well-formed for any in-range nonzero verdict wire. -/
theorem readout_valid {N q : ℕ} (h : 0 < q) (hq : q < N) :
    ∀ g ∈ readout q, QGateWellFormed N g := by
  intro g hg
  simp only [readout, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact controlledGate_wellFormed _ xGate_unitary h.ne' hq (h.trans hq)
  · exact controlledGate_wellFormed _ xGate_unitary h.ne (h.trans hq) hq
  · exact controlledGate_wellFormed _ xGate_unitary h.ne' hq (h.trans hq)

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
