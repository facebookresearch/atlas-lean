/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.SelectCircuit
public import CSLibExt.Computability.Complexity.QMA.EnergyTest.CtrlTest

/-!
# The label-controlled energy test and its acceptance probability

A list `L` of weighted two-qubit Pauli tests, each a record
`((q₁, q₂), ((a₁, a₂), (b₁, b₂)), neg, w)` of two work qubits, the letter bits of a Pauli label
(`a` the `X` part, `b` the `Z` part), a sign flag and a natural weight, is turned into one circuit
on an `m`-qubit work register (the witness together with clean ancillas: the answer qubit `anc`,
the flag qubit `flag` and the pool `pool`) and an index register of `K + R + 1` qubits:

1. `e^{iπ/4} H` on every index qubit: a uniform superposition of label index `i < 2 ^ K`, weight
   value `x < 2 ^ R` and coin `c ∈ {0, 1}`;
2. a CNOT from the coin into the answer qubit;
3. for every test `T = L[i]`, controlled on "label index `i` and `x < w`": the flag is set, the
   coin is removed from the answer qubit, the flag-controlled per-label Pauli test runs, and the
   flag is reset;
4. a swap of the answer qubit into qubit `0`.

The random choice of the test stays in the index register, which no gate after step 1 changes,
so the witness is tested against the classical mixture of the tests: the acceptance probability
on every unit witness `ψ` with clean ancillas is exactly
`1 / 2 - (1 / (2 ^ K 2 ^ R)) ∑_ℓ (σ_ℓ w_ℓ / 2) ⟨ψ|P_ℓ|ψ⟩`, with `σ_ℓ = -1` when the sign flag is
set and `+1` otherwise. Branches where no test is selected accept with the fair coin.

Source: A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, Classical and Quantum Computation,
American Mathematical Society, 2002, Chapter 14 (the local Hamiltonian problem is in QMA:
a random term is measured); T. Morimae, D. Nagaj, and N. Schuch, *Quantum proofs can be verified
using only single qubit measurements*, arXiv:1510.06789, Section IV (the Pauli test).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates

/-! ## Test records -/

/-- **Pauli test record.** A record $((q_1, q_2), ((a_1, a_2), (b_1, b_2)), s, w)$: two work
qubits, the $X$ and $Z$ letter bits of a two-qubit Pauli label, a sign flag and a natural
weight. -/
abbrev PauliTest := (ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool)) × Bool × ℕ

/-- **Addressed qubits.** The two work qubits of a test. -/
def PauliTest.addr (T : PauliTest) : Fin 2 → ℕ := ![T.1.1, T.1.2]

/-- **$X$ letter bits.** The $X$ part of the Pauli label of a test. -/
def PauliTest.xBits (T : PauliTest) : Fin 2 → ZMod 2 := ![zbit T.2.1.1.1, zbit T.2.1.1.2]

/-- **$Z$ letter bits.** The $Z$ part of the Pauli label of a test. -/
def PauliTest.zBits (T : PauliTest) : Fin 2 → ZMod 2 := ![zbit T.2.1.2.1, zbit T.2.1.2.2]

/-- **Sign flag.** Whether a test measures the negated Pauli string. -/
def PauliTest.neg (T : PauliTest) : Bool := T.2.2.1

/-- **Weight.** The natural weight of a test. -/
def PauliTest.weight (T : PauliTest) : ℕ := T.2.2.2

/-- **Sign.** The sign $\sigma = -1$ of a test whose sign flag is set, $\sigma = 1$ otherwise. -/
noncomputable def PauliTest.sign (T : PauliTest) : ℝ := if T.2.2.1 then -1 else 1

/-- **Per-label core of a test.** Basis changes, parity into the answer qubit and the sign flip for
the Pauli label of a test. -/
def PauliTest.core (T : PauliTest) (anc : ℕ) : List QGate :=
  perLabelCore (PauliTest.addr T) (PauliTest.xBits T) (PauliTest.zBits T) (PauliTest.neg T) anc

/-- **Register layout.** Positive, distinct answer and flag qubits and a pool of clean ancillas,
all in the work register, with at least $K + R - 2$ pool qubits. -/
structure LayoutOK (m K R anc flag : ℕ) (pool : List ℕ) : Prop where
  anc_pos : 0 < anc
  flag_pos : 0 < flag
  anc_lt : anc < m
  flag_lt : flag < m
  pool_lt : ∀ q ∈ pool, q < m
  nodup : (anc :: flag :: pool).Nodup
  pool_len : K + R - 2 ≤ pool.length

/-- **Valid test.** Two distinct work qubits outside the ancillas, and a weight at most $2^R$. -/
def TestOK (m R anc flag : ℕ) (pool : List ℕ) (T : PauliTest) : Prop :=
  T.1.1 ≠ T.1.2 ∧ T.1.1 < m ∧ T.1.2 < m ∧ T.1.1 ∉ anc :: flag :: pool ∧
    T.1.2 ∉ anc :: flag :: pool ∧ PauliTest.weight T ≤ 2 ^ R

private theorem TestOK.addr_facts {m R anc flag : ℕ} {pool : List ℕ} {T : PauliTest}
    (h : TestOK m R anc flag pool T) :
    Function.Injective (PauliTest.addr T) ∧ (∀ i, PauliTest.addr T i < m) ∧
      (∀ i, PauliTest.addr T i ≠ anc) ∧ (∀ i, PauliTest.addr T i ≠ flag) ∧
      (∀ i, ∀ q ∈ pool, PauliTest.addr T i ≠ q) := by
  obtain ⟨hne, h1, h2, hn1, hn2, -⟩ := h
  simp only [List.mem_cons, not_or] at hn1 hn2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [PauliTest.addr]
  · intro i
    fin_cases i <;> simpa [PauliTest.addr]
  · intro i
    fin_cases i <;> simp [PauliTest.addr] <;> tauto
  · intro i
    fin_cases i <;> simp [PauliTest.addr] <;> tauto
  · intro i q hq heq
    subst heq
    fin_cases i <;> simp_all [PauliTest.addr]

/-! ## The circuit -/

/-- **Coin qubit.** The top qubit of the index register. -/
def coinQ (m K R : ℕ) : ℕ := m + (K + R)

/-- **Block of one test.** For the test at label index $i$: set the flag in the selected branches,
remove the coin from the answer qubit where the flag is set, run the flag-controlled Pauli test,
and reset the flag. -/
def labelBlock (m K R anc flag : ℕ) (pool : List ℕ) (i : ℕ) (T : PauliTest) : List QGate :=
  selectGates m K R i (PauliTest.weight T) flag anc pool ++
    pcnotGates [(flag, true), (coinQ m K R, true)] anc flag pool ++
    ctrlCore (PauliTest.addr T) (PauliTest.xBits T) (PauliTest.zBits T) (PauliTest.neg T)
      flag anc ++
    selectGates m K R i (PauliTest.weight T) flag anc pool

/-- **Blocks of a list of tests.** The blocks of the tests at consecutive label indices from $i$. -/
def labelBlocks (m K R anc flag : ℕ) (pool : List ℕ) : ℕ → List PauliTest → List QGate
  | _, [] => []
  | i, T :: Ts => labelBlock m K R anc flag pool i T ++ labelBlocks m K R anc flag pool (i + 1) Ts

/-- **Label-controlled energy test circuit.** Uniform preparation of the index register, the coin
into the answer qubit, one block per test, and the answer swapped into qubit $0$, on
$m + (K + (R + 1))$ qubits. -/
def energyTestCircuit (m K R anc flag : ℕ) (pool : List ℕ) (L : List PauliTest) : List QGate :=
  prepGates m (K + (R + 1)) anc ++ pcnotGates [(coinQ m K R, true)] anc flag pool ++
    labelBlocks m K R anc flag pool 0 L ++ [outputSwap anc]

/-! ## Branch bookkeeping -/

/-- **Coin of a branch.** The top bit of the index part. -/
def coinBit (K R : ℕ) (r : ℕ) : Fin 2 := qBit (K + R) r

private theorem splitBit_low {m t q : ℕ} (r : Fin (2 ^ t)) (u : Fin (2 ^ m)) (hq : q < m) :
    splitBit r u q = qBit q u.val := by
  unfold splitBit
  rw [ite_eq_left hq]

private theorem splitBit_high {m t : ℕ} (r : Fin (2 ^ t)) (u : Fin (2 ^ m)) (k : ℕ) :
    splitBit r u (m + k) = qBit k r.val := by
  unfold splitBit
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem fin2_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  revert h
  fin_cases x <;> decide

private theorem fin2_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  revert h
  fin_cases x <;> decide

section Proof

variable {m K R anc flag : ℕ} {pool : List ℕ}

private theorem layout_facts (hL : LayoutOK m K R anc flag pool) :
    anc ≠ flag ∧ anc ∉ pool ∧ flag ∉ pool ∧ pool.Nodup := by
  have h := hL.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- The work state after the coin step: the answer qubit holds the coin. -/
private def coinState (m K R anc : ℕ) (ψ : Fin (2 ^ m) → ℂ) (r : Fin (2 ^ (K + (R + 1))))
    (u : Fin (2 ^ m)) : ℂ :=
  ψ (if coinBit K R r.val = 1 then flipBit m anc u else u)

/-- The outcome of the block run in a branch: the per-label test state if the test at the
branch's label index is selected, the default state otherwise. -/
private def outcome (m anc : ℕ) (ψ : Fin (2 ^ m) → ℂ) : Option PauliTest → ℕ →
    (Fin (2 ^ m) → ℂ) → (Fin (2 ^ m) → ℂ)
  | some T, x, d => if x < PauliTest.weight T then applyCircuit m (PauliTest.core T anc) ψ else d
  | none, _, d => d

private theorem core_clean {T : PauliTest} (hT : TestOK m R anc flag pool T)
    (hL : LayoutOK m K R anc flag pool) {ψ : Fin (2 ^ m) → ℂ} {q : ℕ}
    (hq : q ∈ flag :: pool)
    (hψ : ∀ s : Fin (2 ^ m), qBit q s.val = 1 → ψ s = 0) :
    ∀ s : Fin (2 ^ m), qBit q s.val = 1 → applyCircuit m (PauliTest.core T anc) ψ s = 0 := by
  obtain ⟨_, hlt, hne, hnf, hnp⟩ := hT.addr_facts
  obtain ⟨haf, hap, -, -⟩ := layout_facts hL
  have hqa : q ≠ anc := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Ne.symm haf
    · exact fun h => hap (h ▸ hq)
  have hqaddr : ∀ i, PauliTest.addr T i ≠ q := by
    intro i
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hnf i
    · exact hnp i q hq
  intro s hs
  exact perLabelCore_preserves_qBit _ _ _ hlt hL.anc_pos hL.anc_lt hne hqaddr hqa 0
    (fun u hu => hψ u (fin2_ne_zero hu)) s (by rw [hs]; decide)

/-- **One block.** In the branches selected for the test `T` at label index `i`, whose work
state is the coin state, the block leaves the per-label test state; elsewhere it leaves the work
state unchanged, as long as that state has the flag and the pool at `0`. -/
private theorem applyCircuit_labelBlock (hL : LayoutOK m K R anc flag pool) {i : ℕ}
    {T : PauliTest} (hT : TestOK m R anc flag pool T) (hi : i < 2 ^ K)
    {ψ : Fin (2 ^ m) → ℂ} (hψ : ∀ s : Fin (2 ^ m), (∃ q ∈ anc :: flag :: pool, qBit q s.val = 1) →
      ψ s = 0)
    (α : Fin (2 ^ (K + (R + 1))) → ℂ) (S : Fin (2 ^ (K + (R + 1))) → Fin (2 ^ m) → ℂ)
    (hSflag : ∀ r, OffOn m flag (S r))
    (hSpool : ∀ r (u : Fin (2 ^ m)), (∃ q ∈ pool, qBit q u.val = 1) → S r u = 0)
    (hSsel : ∀ r : Fin (2 ^ (K + (R + 1))), labelIdx K r.val = i →
      weightVal K R r.val < PauliTest.weight T → S r = coinState m K R anc ψ r) :
    applyCircuit (m + (K + (R + 1))) (labelBlock m K R anc flag pool i T) (branchState α S) =
      branchState α (fun r => if labelIdx K r.val = i ∧ weightVal K R r.val < PauliTest.weight T
        then applyCircuit m (PauliTest.core T anc) ψ else S r) := by
  obtain ⟨haf, hap, hfp, hpnd⟩ := layout_facts hL
  obtain ⟨_, hlt, hne, hnf, _⟩ := hT.addr_facts
  have hw : PauliTest.weight T ≤ 2 ^ R := hT.2.2.2.2.2
  have hfws : (flag :: pool).Nodup := (List.nodup_cons.mp hL.nodup).2
  have hKR : K + R ≤ K + (R + 1) := by omega
  have hψflag : OffOn m flag ψ := fun s hs => hψ s ⟨flag, by simp, hs⟩
  have hψanc : ∀ s : Fin (2 ^ m), qBit anc s.val = 1 → ψ s = 0 :=
    fun s hs => hψ s ⟨anc, by simp, hs⟩
  have hψpool : ∀ q ∈ pool, ∀ s : Fin (2 ^ m), qBit q s.val = 1 → ψ s = 0 :=
    fun q hq s hs => hψ s ⟨q, by simp [hq], hs⟩
  set sel : Fin (2 ^ (K + (R + 1))) → Prop :=
    fun r => labelIdx K r.val = i ∧ weightVal K R r.val < PauliTest.weight T with hsel
  have hflip_pool : ∀ q ∈ pool, ∀ u : Fin (2 ^ m), qBit q (flipBit m flag u).val = qBit q u.val :=
    fun q hq u => qBit_flipBit_of_ne (by rintro rfl; exact hfp hq) u
  unfold labelBlock
  simp only [applyCircuit_append]
  -- step 1: set the flag in the selected branches
  rw [applyCircuit_selectGates_branchState hKR hi hw hfws hL.flag_lt hL.pool_lt hL.pool_len
    haf hL.anc_lt α S hSpool]
  -- step 2: remove the coin from the answer qubit where the flag is set
  have hS1pool : ∀ r (u : Fin (2 ^ m)), (∃ q ∈ pool, qBit q u.val = 1) →
      (if sel r then (fun u => S r (flipBit m flag u)) else S r) u = 0 := by
    rintro r u ⟨q, hq, h1⟩
    split_ifs
    · exact hSpool r _ ⟨q, hq, by rw [hflip_pool q hq]; exact h1⟩
    · exact hSpool r u ⟨q, hq, h1⟩
  have hnd2 : ([(flag, true), (coinQ m K R, true)].map Prod.fst ++ anc :: pool).Nodup := by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, coinQ]
    have h := hL.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
    refine ⟨⟨?_, ?_, h.2.1⟩, ⟨?_, fun hq => ?_⟩, h.1.2, h.2.2⟩
    · have := hL.flag_lt
      omega
    · exact Ne.symm h.1.1
    · have := hL.anc_lt
      omega
    · have := hL.pool_lt _ hq
      omega
  have hN2 : ∀ q ∈ [(flag, true), (coinQ m K R, true)].map Prod.fst ++ anc :: pool,
      q < m + (K + (R + 1)) := by
    intro q hq
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      coinQ] at hq
    rcases hq with rfl | rfl | rfl | hq
    · have := hL.flag_lt
      omega
    · omega
    · have := hL.anc_lt
      omega
    · have := hL.pool_lt q hq
      omega
  rw [applyCircuit_pcnotGates_branchState hnd2 hN2 (by simp) (Ne.symm haf)
    (by have := hL.flag_lt; omega)
    hL.anc_lt hL.pool_lt α _ hS1pool]
  have hS2 : (fun r (u : Fin (2 ^ m)) =>
      (if sel r then (fun u => S r (flipBit m flag u)) else S r)
        (if ∀ c ∈ [(flag, true), (coinQ m K R, true)], splitBit r u c.1 = bitOf c.2 then
          flipBit m anc u else u)) =
      fun r => if sel r then (fun u => ψ (flipBit m flag u)) else S r := by
    funext r u
    have hcond : (∀ c ∈ [(flag, true), (coinQ m K R, true)], splitBit r u c.1 = bitOf c.2) ↔
        qBit flag u.val = 1 ∧ coinBit K R r.val = 1 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, coinQ,
        splitBit_low r u hL.flag_lt, splitBit_high, bitOf, ite_true, coinBit]
    by_cases hs : sel r
    · rw [ite_eq_left hs, ite_eq_left hs, hSsel r hs.1 hs.2]
      simp only [coinState]
      by_cases hc : coinBit K R r.val = 1
      · by_cases hf1 : qBit flag u.val = 1
        · rw [ite_eq_left (hcond.mpr ⟨hf1, hc⟩), ite_eq_left hc, flipBit_comm m flag anc,
            flipBit_flipBit]
        · rw [ite_eq_right (fun h => hf1 (hcond.mp h).1), ite_eq_left hc]
          have h1 := qBit_flipBit_eq_one hL.flag_lt hf1
          rw [hψflag _ h1, hψflag _ (by rw [qBit_flipBit_of_ne (Ne.symm haf)]; exact h1)]
      · rw [ite_eq_right (fun h => hc (hcond.mp h).2), ite_eq_right hc]
    · rw [ite_eq_right hs, ite_eq_right hs]
      by_cases hcd : qBit flag u.val = 1 ∧ coinBit K R r.val = 1
      · rw [ite_eq_left (hcond.mpr hcd), hSflag r u hcd.1,
          hSflag r _ (by rw [qBit_flipBit_of_ne (Ne.symm haf)]; exact hcd.1)]
      · rw [ite_eq_right (fun h => hcd (hcond.mp h))]
  rw [hS2]
  -- step 3: the flag-controlled test
  have hrel := ctrlRel_ctrlCore (N := m) (PauliTest.xBits T) (PauliTest.zBits T)
    (PauliTest.neg T) hlt hne hnf (Ne.symm haf) hL.flag_pos hL.anc_pos hL.flag_lt hL.anc_lt
  rw [applyCircuit_branchState_low (ctrlCore_wellFormed _ _ _ hlt hne hnf (Ne.symm haf)
    hL.flag_lt hL.anc_lt)]
  have hS3 : (fun r => applyCircuit m (ctrlCore (PauliTest.addr T) (PauliTest.xBits T)
      (PauliTest.zBits T) (PauliTest.neg T) flag anc)
        (if sel r then (fun u => ψ (flipBit m flag u)) else S r)) =
      fun r => if sel r then (fun u => applyCircuit m (PauliTest.core T anc) ψ (flipBit m flag u))
        else S r := by
    funext r
    split_ifs
    · exact hrel.flip ψ hψflag
    · exact hrel.idle (S r) (hSflag r)
  rw [hS3]
  -- step 4: reset the flag
  have hcorepool : ∀ q ∈ pool, ∀ s : Fin (2 ^ m), qBit q s.val = 1 →
      applyCircuit m (PauliTest.core T anc) ψ s = 0 :=
    fun q hq => core_clean hT hL (List.mem_cons_of_mem flag hq) (hψpool q hq)
  have hS3pool : ∀ r (u : Fin (2 ^ m)), (∃ q ∈ pool, qBit q u.val = 1) →
      (if sel r then (fun u => applyCircuit m (PauliTest.core T anc) ψ (flipBit m flag u))
        else S r) u = 0 := by
    rintro r u ⟨q, hq, h1⟩
    split_ifs
    · exact hcorepool q hq _ (by rw [hflip_pool q hq]; exact h1)
    · exact hSpool r u ⟨q, hq, h1⟩
  rw [applyCircuit_selectGates_branchState hKR hi hw hfws hL.flag_lt hL.pool_lt hL.pool_len
    haf hL.anc_lt α _ hS3pool]
  congr 1
  funext r
  by_cases hs : sel r
  · rw [ite_eq_left hs, ite_eq_left hs]
    have : labelIdx K r.val = i ∧ weightVal K R r.val < PauliTest.weight T := hs
    rw [ite_eq_left this]
    funext u
    simp only [flipBit_flipBit]
  · rw [ite_eq_right hs, ite_eq_right hs]
    have : ¬ (labelIdx K r.val = i ∧ weightVal K R r.val < PauliTest.weight T) := hs
    rw [ite_eq_right this]

/-- **All blocks.** -/
private theorem applyCircuit_labelBlocks (hL : LayoutOK m K R anc flag pool)
    {ψ : Fin (2 ^ m) → ℂ} (hψ : ∀ s : Fin (2 ^ m), (∃ q ∈ anc :: flag :: pool, qBit q s.val = 1) →
      ψ s = 0)
    (α : Fin (2 ^ (K + (R + 1))) → ℂ) :
    ∀ (Ts : List PauliTest) (i : ℕ), (∀ T ∈ Ts, TestOK m R anc flag pool T) →
      i + Ts.length ≤ 2 ^ K → ∀ S : Fin (2 ^ (K + (R + 1))) → Fin (2 ^ m) → ℂ,
      (∀ r, OffOn m flag (S r)) →
      (∀ r (u : Fin (2 ^ m)), (∃ q ∈ pool, qBit q u.val = 1) → S r u = 0) →
      (∀ r : Fin (2 ^ (K + (R + 1))), i ≤ labelIdx K r.val → ∀ T,
        Ts[labelIdx K r.val - i]? = some T → weightVal K R r.val < PauliTest.weight T →
        S r = coinState m K R anc ψ r) →
      applyCircuit (m + (K + (R + 1))) (labelBlocks m K R anc flag pool i Ts)
          (branchState α S) =
        branchState α (fun r => if i ≤ labelIdx K r.val then
          outcome m anc ψ Ts[labelIdx K r.val - i]? (weightVal K R r.val) (S r) else S r) := by
  intro Ts
  induction Ts with
  | nil =>
    intro i _ _ S _ _ _
    change branchState α S = _
    congr 1
    funext r
    split_ifs <;> simp [outcome]
  | cons T Ts ih =>
    intro i hTs hlen S hSflag hSpool hSsel
    have hT := hTs T List.mem_cons_self
    have hi : i < 2 ^ K := by
      simp only [List.length_cons] at hlen
      omega
    change applyCircuit _ (labelBlock m K R anc flag pool i T ++
      labelBlocks m K R anc flag pool (i + 1) Ts) _ = _
    rw [applyCircuit_append, applyCircuit_labelBlock hL hT hi hψ α S hSflag hSpool
      (fun r h1 h2 => hSsel r (by omega) T (by rw [h1, Nat.sub_self]; rfl) h2)]
    have hψflag : ∀ s : Fin (2 ^ m), qBit flag s.val = 1 → ψ s = 0 :=
      fun s hs => hψ s ⟨flag, by simp, hs⟩
    have hψpool : ∀ q ∈ pool, ∀ s : Fin (2 ^ m), qBit q s.val = 1 → ψ s = 0 :=
      fun q hq s hs => hψ s ⟨q, by simp [hq], hs⟩
    rw [ih (i + 1) (fun T' hT' => hTs T' (List.mem_cons_of_mem T hT'))
      (by simp only [List.length_cons] at hlen; omega)]
    · congr 1
      funext r
      by_cases h1 : labelIdx K r.val < i
      · have hA : ¬ (i + 1 ≤ labelIdx K r.val) := by omega
        have hB : ¬ (i ≤ labelIdx K r.val) := by omega
        have hC : ¬ (labelIdx K r.val = i ∧ weightVal K R r.val < PauliTest.weight T) :=
          fun h => by omega
        simp only [hA, hB, hC, ↓reduceIte]
      · by_cases h2 : labelIdx K r.val = i
        · have hA : ¬ (i + 1 ≤ labelIdx K r.val) := by omega
          have hB : i ≤ labelIdx K r.val := by omega
          simp only [hA, hB, ↓reduceIte]
          simp [h2, outcome]
        · have hA : i + 1 ≤ labelIdx K r.val := by omega
          have hB : i ≤ labelIdx K r.val := by omega
          have hC : ¬ (labelIdx K r.val = i ∧ weightVal K R r.val < PauliTest.weight T) :=
            fun h => h2 h.1
          have hsub : labelIdx K r.val - i = (labelIdx K r.val - (i + 1)) + 1 := by omega
          simp only [hA, hB, hC, ↓reduceIte]
          rw [hsub, List.getElem?_cons_succ]
    · intro r
      split_ifs
      · exact fun s hs => core_clean hT hL List.mem_cons_self hψflag s hs
      · exact hSflag r
    · intro r u hu
      split_ifs
      · obtain ⟨q, hq, h1⟩ := hu
        exact core_clean hT hL (List.mem_cons_of_mem flag hq) (hψpool q hq) u h1
      · exact hSpool r u hu
    · intro r hr T' hT' hw'
      have hne : labelIdx K r.val ≠ i := by omega
      rw [ite_eq_right (fun h => hne h.1)]
      have hsub : labelIdx K r.val - i = (labelIdx K r.val - (i + 1)) + 1 := by omega
      exact hSsel r (by omega) T' (by rw [hsub, List.getElem?_cons_succ]; exact hT') hw'

end Proof

/-! ## Acceptance -/

/-- **Pauli expectation.** The quadratic form $\langle\psi|P|\psi\rangle$ of the embedded Pauli
string of a test. -/
noncomputable def PauliTest.expect {m : ℕ} (T : PauliTest) (ψ : Fin (2 ^ m) → ℂ) : ℝ :=
  pauliExpect (PauliTest.addr T) (PauliTest.xBits T) (PauliTest.zBits T) ψ

/-- The fair coin read as an acceptance value. -/
private def coinVal (c : Fin 2) : ℝ := if c = 1 then 1 else 0

/-- The acceptance probability of the branch with label index `i`, weight value `x` and coin `c`. -/
private noncomputable def branchAccept {m : ℕ} (L : List PauliTest) (ψ : Fin (2 ^ m) → ℂ) (i x : ℕ)
    (c : Fin 2) : ℝ :=
  match L[i]? with
  | some T => if x < PauliTest.weight T then (1 - PauliTest.sign T * PauliTest.expect T ψ) / 2
      else coinVal c
  | none => coinVal c

/-- The signed weighted expectation of a test, or `0`. -/
private noncomputable def optTerm {m : ℕ} (ψ : Fin (2 ^ m) → ℂ) : Option PauliTest → ℝ
  | some T => PauliTest.sign T * PauliTest.weight T * PauliTest.expect T ψ
  | none => 0

section Sums

private theorem sum_fin_ite_lt {n w : ℕ} (hw : w ≤ n) (a b : ℝ) :
    ∑ x : Fin n, (if x.val < w then a else b) = w * a + ((n - w : ℕ) : ℝ) * b := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < w then a else b) n]
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range n, (if k < w then a else b) =
      ((min n w : ℕ) : ℝ) * a + ((n - w : ℕ) : ℝ) * b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : n < w
      · rw [ite_eq_left h, show min (n + 1) w = min n w + 1 by omega,
          show n + 1 - w = n - w by omega]
        push_cast
        ring
      · rw [ite_eq_right h, show min (n + 1) w = min n w by omega,
          show n + 1 - w = n - w + 1 by omega]
        push_cast
        ring
  rw [key n, show min n w = w by omega]

private theorem sum_optTerm {m : ℕ} (ψ : Fin (2 ^ m) → ℂ) (L : List PauliTest) {n : ℕ}
    (hn : L.length ≤ n) :
    ∑ i : Fin n, optTerm ψ L[i.val]? = ∑ i : Fin L.length, optTerm ψ (some (L.get i)) := by
  have hR : ∑ i : Fin L.length, optTerm ψ (some (L.get i)) =
      ∑ i : Fin L.length, optTerm ψ L[i.val]? :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [hR, Fin.sum_univ_eq_sum_range (fun k => optTerm ψ L[k]?) n,
    Fin.sum_univ_eq_sum_range (fun k => optTerm ψ L[k]?) L.length]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hn)
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  rw [List.getElem?_eq_none hk]
  rfl

private theorem joinIdx_branch (K R : ℕ) (i : Fin (2 ^ K)) (x : Fin (2 ^ R)) (c : Fin (2 ^ 1)) :
    labelIdx K (joinIdx (joinIdx c x) i).val = i.val ∧
      weightVal K R (joinIdx (joinIdx c x) i).val = x.val ∧
      coinBit K R (joinIdx (joinIdx c x) i).val = qBit 0 c.val := by
  refine ⟨mod_joinIdx _ i, ?_, ?_⟩
  · unfold weightVal
    change (((joinIdx c x).val * 2 ^ K + i.val) / 2 ^ K) % 2 ^ R = x.val
    rw [div_joinIdx (joinIdx c x) i]
    exact mod_joinIdx c x
  · unfold coinBit
    rw [qBit_joinIdx_high (joinIdx c x) i R]
    have h := qBit_joinIdx_high c x 0
    rw [Nat.add_zero] at h
    exact h

private theorem sum_branches (K R : ℕ) (F : ℕ → ℕ → Fin 2 → ℝ) :
    ∑ r : Fin (2 ^ (K + (R + 1))), F (labelIdx K r.val) (weightVal K R r.val) (coinBit K R r.val) =
      ∑ i : Fin (2 ^ K), ∑ x : Fin (2 ^ R), (F i x 0 + F i x 1) := by
  rw [sum_joinIdx (m := K) (t := R + 1), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_joinIdx (m := R) (t := 1), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hb : ∀ c : Fin (2 ^ 1), F (labelIdx K (joinIdx (joinIdx c x) i).val)
      (weightVal K R (joinIdx (joinIdx c x) i).val) (coinBit K R (joinIdx (joinIdx c x) i).val) =
      F i x (qBit 0 c.val) := by
    intro c
    obtain ⟨h1, h2, h3⟩ := joinIdx_branch K R i x c
    rw [h1, h2, h3]
  rw [Finset.sum_congr rfl (fun c _ => hb c),
    Fin.sum_univ_eq_sum_range (fun k => F i x (qBit 0 k)) (2 ^ 1), pow_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

end Sums

section Final

variable {m K R anc flag : ℕ} {pool : List ℕ}

private theorem acceptProb_coin (hL : LayoutOK m K R anc flag pool) {ψ : Fin (2 ^ m) → ℂ}
    (hψ1 : sqNorm ψ = 1) (hanc : ∀ s : Fin (2 ^ m), qBit anc s.val = 1 → ψ s = 0) (c : Fin 2) :
    acceptProb (applyCircuit m [outputSwap anc]
      (fun u => ψ (if c = 1 then flipBit m anc u else u))) = coinVal c := by
  rw [acceptProb_outputSwap hL.anc_pos hL.anc_lt]
  unfold coinVal
  by_cases hc : c = 1
  · simp only [hc, ↓reduceIte]
    rw [← hψ1]
    have hinv : Function.Involutive (flipBit m anc) := flipBit_flipBit m anc
    refine Fintype.sum_bijective (flipBit m anc) hinv.bijective _ _ (fun s => ?_)
    by_cases h : qBit anc s.val = 1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have h1 := qBit_flipBit_eq_one hL.anc_lt h
      rw [hanc _ h1]
      simp
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero (fun s _ => ?_)
    split_ifs with h
    · rw [hanc s h]
      simp
    · rfl

private theorem acceptProb_core (hL : LayoutOK m K R anc flag pool) {T : PauliTest}
    (hT : TestOK m R anc flag pool T) {ψ : Fin (2 ^ m) → ℂ} (hψ1 : sqNorm ψ = 1)
    (hanc : ∀ s : Fin (2 ^ m), qBit anc s.val = 1 → ψ s = 0) :
    acceptProb (applyCircuit m [outputSwap anc] (applyCircuit m (PauliTest.core T anc) ψ)) =
      (1 - PauliTest.sign T * PauliTest.expect T ψ) / 2 := by
  obtain ⟨hinj, hlt, hne, _, _⟩ := hT.addr_facts
  rw [← applyCircuit_append]
  have h := acceptProb_perLabelCircuit (PauliTest.xBits T) (PauliTest.zBits T)
    (PauliTest.neg T) hinj hlt hL.anc_pos hL.anc_lt hne hanc
  rw [hψ1] at h
  exact h

/-- **Acceptance identity of the label-controlled energy test.** Let the work register of $m$
qubits carry the answer qubit, the flag qubit and a pool of clean ancillas (distinct, the answer
and flag qubits positive, at least $K + R - 2$ pool qubits), let every test of $L$ address two
distinct work qubits outside the ancillas and have weight at most $2^R$, and let $L$ have at most
$2^K$ tests. For every unit work state $\psi$ vanishing wherever an ancilla reads $1$, the circuit
on $\psi \otimes |0\rangle$ accepts with probability exactly
$\frac12 - \frac{1}{2^K 2^R} \sum_\ell \frac{\sigma_\ell w_\ell}{2} \langle\psi|P_\ell|\psi\rangle$,
where $\sigma_\ell = \pm 1$ is the sign of test $\ell$, $w_\ell$ its weight and $P_\ell$ its
embedded Pauli string. -/
theorem acceptProb_energyTestCircuit (hL : LayoutOK m K R anc flag pool) (L : List PauliTest)
    (hLok : ∀ T ∈ L, TestOK m R anc flag pool T) (hlen : L.length ≤ 2 ^ K)
    (ψ : Fin (2 ^ m) → ℂ) (hψ1 : sqNorm ψ = 1)
    (hψ : ∀ s : Fin (2 ^ m), (∃ q ∈ anc :: flag :: pool, qBit q s.val = 1) → ψ s = 0) :
    acceptProb (applyCircuit (m + (K + (R + 1))) (energyTestCircuit m K R anc flag pool L)
        (tensorProd ψ (zeroState (K + (R + 1))))) =
      1 / 2 - (1 / (2 ^ K * 2 ^ R)) * ∑ i : Fin L.length,
        (PauliTest.sign (L.get i) * (PauliTest.weight (L.get i) : ℝ) / 2) *
          pauliExpect (PauliTest.addr (L.get i)) (PauliTest.xBits (L.get i))
            (PauliTest.zBits (L.get i)) ψ := by
  obtain ⟨haf, hap, hfp, hpnd⟩ := layout_facts hL
  have hanc : ∀ s : Fin (2 ^ m), qBit anc s.val = 1 → ψ s = 0 :=
    fun s hs => hψ s ⟨anc, by simp, hs⟩
  have hflag : ∀ s : Fin (2 ^ m), qBit flag s.val = 1 → ψ s = 0 :=
    fun s hs => hψ s ⟨flag, by simp, hs⟩
  have hpool : ∀ q ∈ pool, ∀ s : Fin (2 ^ m), qBit q s.val = 1 → ψ s = 0 :=
    fun q hq s hs => hψ s ⟨q, by simp [hq], hs⟩
  set α : Fin (2 ^ (K + (R + 1))) → ℂ := fun _ => omegaAmp ^ (K + (R + 1)) with hα
  unfold energyTestCircuit
  simp only [applyCircuit_append]
  rw [applyCircuit_prepGates hL.anc_lt]
  -- the coin step
  have hnd1 : ([(coinQ m K R, true)].map Prod.fst ++ anc :: pool).Nodup := by
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, coinQ]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨by have := hL.anc_lt; omega, fun hq => ?_⟩
      have := hL.pool_lt _ hq
      omega
    · exact List.nodup_cons.mpr ⟨hap, hpnd⟩
  have hN1 : ∀ q ∈ [(coinQ m K R, true)].map Prod.fst ++ anc :: pool,
      q < m + (K + (R + 1)) := by
    intro q hq
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      coinQ] at hq
    rcases hq with rfl | rfl | hq
    · omega
    · have := hL.anc_lt
      omega
    · have := hL.pool_lt q hq
      omega
  rw [applyCircuit_pcnotGates_branchState hnd1 hN1 (by simp) (Ne.symm haf)
    (by have := hL.flag_lt; omega) hL.anc_lt hL.pool_lt α (fun _ => ψ)
    (fun _ u ⟨q, hq, h1⟩ => hpool q hq u h1)]
  have hcoin : (fun (r : Fin (2 ^ (K + (R + 1)))) (u : Fin (2 ^ m)) =>
      (fun _ => ψ) r (if ∀ c ∈ [(coinQ m K R, true)], splitBit r u c.1 = bitOf c.2 then
        flipBit m anc u else u)) = coinState m K R anc ψ := by
    funext r u
    have hcond : (∀ c ∈ [(coinQ m K R, true)], splitBit r u c.1 = bitOf c.2) ↔
        coinBit K R r.val = 1 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, coinQ, splitBit_high,
        bitOf, ↓reduceIte, coinBit]
    unfold coinState
    by_cases hc : coinBit K R r.val = 1
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]
  rw [hcoin]
  -- the blocks
  have hcflag : ∀ r, OffOn m flag (coinState m K R anc ψ r) := by
    intro r u hu
    unfold coinState
    split_ifs
    · exact hflag _ (by rw [qBit_flipBit_of_ne (Ne.symm haf)]; exact hu)
    · exact hflag u hu
  have hcpool : ∀ r (u : Fin (2 ^ m)), (∃ q ∈ pool, qBit q u.val = 1) →
      coinState m K R anc ψ r u = 0 := by
    rintro r u ⟨q, hq, h1⟩
    unfold coinState
    split_ifs
    · exact hpool q hq _ (by rw [qBit_flipBit_of_ne (by rintro rfl; exact hap hq)]; exact h1)
    · exact hpool q hq u h1
  rw [applyCircuit_labelBlocks hL hψ α L 0 hLok (by omega) _ hcflag hcpool
    (fun _ _ _ _ _ => rfl)]
  -- the output swap and the branch sum
  have hswap : ∀ g ∈ [outputSwap anc], QGateWellFormed m g := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact qGateWellFormed_swap hL.anc_pos hL.anc_lt
  rw [applyCircuit_branchState_low hswap, acceptProb_branchState (by have := hL.anc_lt; omega)]
  have hper : ∀ r : Fin (2 ^ (K + (R + 1))),
      acceptProb (applyCircuit m [outputSwap anc] (if 0 ≤ labelIdx K r.val then
        outcome m anc ψ L[labelIdx K r.val - 0]? (weightVal K R r.val)
          (coinState m K R anc ψ r) else coinState m K R anc ψ r)) =
      branchAccept L ψ (labelIdx K r.val) (weightVal K R r.val) (coinBit K R r.val) := by
    intro r
    rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero]
    unfold branchAccept
    rcases hget : L[labelIdx K r.val]? with _ | T
    · exact acceptProb_coin hL hψ1 hanc _
    · have hT := hLok T (List.mem_of_getElem? hget)
      simp only [outcome]
      split_ifs
      · exact acceptProb_core hL hT hψ1 hanc
      · exact acceptProb_coin hL hψ1 hanc _
  rw [Finset.sum_congr rfl (fun r _ => by rw [hper r])]
  simp only [hα, map_pow, normSq_omegaAmp]
  rw [← Finset.mul_sum, sum_branches K R (branchAccept L ψ)]
  have hpair : ∀ (i : Fin (2 ^ K)) (x : Fin (2 ^ R)),
      branchAccept L ψ i x 0 + branchAccept L ψ i x 1 =
        (match L[i.val]? with
          | some T => if x.val < PauliTest.weight T then
              1 - PauliTest.sign T * PauliTest.expect T ψ else 1
          | none => 1) := by
    intro i x
    unfold branchAccept coinVal
    rcases L[i.val]? with _ | T
    · simp
    · by_cases h : x.val < PauliTest.weight T
      · simp only [h, ↓reduceIte]
        ring
      · simp [h]
  have hrow : ∀ i : Fin (2 ^ K), ∑ x : Fin (2 ^ R),
      (branchAccept L ψ i x 0 + branchAccept L ψ i x 1) = 2 ^ R - optTerm ψ L[i.val]? := by
    intro i
    simp only [hpair]
    rcases hget : L[i.val]? with _ | T
    · simp [optTerm]
    · have hw : PauliTest.weight T ≤ 2 ^ R := (hLok T (List.mem_of_getElem? hget)).2.2.2.2.2
      rw [sum_fin_ite_lt hw]
      simp only [optTerm]
      rw [Nat.cast_sub hw]
      push_cast
      ring
  rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_sub_distrib, sum_optTerm ψ L hlen]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, optTerm]
  have hsum : ∑ i : Fin L.length,
      (PauliTest.sign (L.get i) * (PauliTest.weight (L.get i) : ℝ) / 2) *
        pauliExpect (PauliTest.addr (L.get i)) (PauliTest.xBits (L.get i))
          (PauliTest.zBits (L.get i)) ψ =
      (1 / 2) * ∑ i : Fin L.length, PauliTest.sign (L.get i) *
        (PauliTest.weight (L.get i) : ℝ) * PauliTest.expect (L.get i) ψ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by unfold PauliTest.expect; ring)
  rw [hsum]
  push_cast
  rw [pow_add, pow_add, pow_one, one_div_pow, one_div_pow]
  field_simp

/-! ## Well-formedness and size -/

private theorem wellFormed_mono {N N' : ℕ} {g : QGate} (h : QGateWellFormed N g) (hle : N ≤ N') :
    QGateWellFormed N' g :=
  ⟨h.1, lt_of_lt_of_le h.2.1 hle, h.2.2⟩

private theorem labelBlock_wellFormed (hL : LayoutOK m K R anc flag pool) {i : ℕ}
    {T : PauliTest} (hT : TestOK m R anc flag pool T) :
    ∀ g ∈ labelBlock m K R anc flag pool i T, QGateWellFormed (m + (K + (R + 1))) g := by
  obtain ⟨haf, hap, hfp, hpnd⟩ := layout_facts hL
  obtain ⟨_, hlt, hne, hnf, _⟩ := hT.addr_facts
  have hfws : (flag :: pool).Nodup := (List.nodup_cons.mp hL.nodup).2
  have hsel := selectGates_wellFormed (m := m) (t := K + (R + 1)) (K := K) (R := R) (i := i)
    (w := PauliTest.weight T) (by omega) hfws hL.flag_lt hL.pool_lt haf hL.anc_lt
  intro g hg
  unfold labelBlock at hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact hsel g hg
  · refine pcnotGates_wellFormed ?_ ?_ (Ne.symm haf) (by have := hL.flag_lt; omega) g hg
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, coinQ]
      have h := hL.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at h ⊢
      refine ⟨⟨?_, ?_, h.2.1⟩, ⟨?_, fun hq => ?_⟩, h.1.2, h.2.2⟩
      · have := hL.flag_lt
        omega
      · exact Ne.symm h.1.1
      · have := hL.anc_lt
        omega
      · have := hL.pool_lt _ hq
        omega
    · intro q hq
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        coinQ] at hq
      rcases hq with rfl | rfl | rfl | hq
      · have := hL.flag_lt
        omega
      · omega
      · have := hL.anc_lt
        omega
      · have := hL.pool_lt q hq
        omega
  · exact wellFormed_mono (ctrlCore_wellFormed _ _ _ hlt hne hnf (Ne.symm haf) hL.flag_lt
      hL.anc_lt g hg) (by omega)
  · exact hsel g hg

private theorem labelBlocks_wellFormed (hL : LayoutOK m K R anc flag pool) :
    ∀ (Ts : List PauliTest) (i : ℕ), (∀ T ∈ Ts, TestOK m R anc flag pool T) →
      ∀ g ∈ labelBlocks m K R anc flag pool i Ts, QGateWellFormed (m + (K + (R + 1))) g := by
  intro Ts
  induction Ts with
  | nil => intro i _ g hg; simp [labelBlocks] at hg
  | cons T Ts ih =>
    intro i hTs g hg
    simp only [labelBlocks, List.mem_append] at hg
    rcases hg with hg | hg
    · exact labelBlock_wellFormed hL (hTs T List.mem_cons_self) g hg
    · exact ih (i + 1) (fun T' hT' => hTs T' (List.mem_cons_of_mem T hT')) g hg

/-- **Well-formedness.** Every gate of the energy test circuit is a well-formed gate on
$m + (K + (R + 1))$ qubits. -/
theorem energyTestCircuit_wellFormed (hL : LayoutOK m K R anc flag pool) (L : List PauliTest)
    (hLok : ∀ T ∈ L, TestOK m R anc flag pool T) :
    ∀ g ∈ energyTestCircuit m K R anc flag pool L, QGateWellFormed (m + (K + (R + 1))) g := by
  obtain ⟨haf, hap, hfp, hpnd⟩ := layout_facts hL
  intro g hg
  unfold energyTestCircuit at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hg | hg) | hg) | rfl
  · exact prepGates_wellFormed hL.anc_lt g hg
  · refine pcnotGates_wellFormed ?_ ?_ (Ne.symm haf) (by have := hL.flag_lt; omega) g hg
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, coinQ]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hap, hpnd⟩⟩
      simp only [List.mem_cons, not_or]
      refine ⟨by have := hL.anc_lt; omega, fun hq => ?_⟩
      have := hL.pool_lt _ hq
      omega
    · intro q hq
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        coinQ] at hq
      rcases hq with rfl | rfl | hq
      · omega
      · have := hL.anc_lt
        omega
      · have := hL.pool_lt q hq
        omega
  · exact labelBlocks_wellFormed hL L 0 hLok g hg
  · exact qGateWellFormed_swap hL.anc_pos (by have := hL.anc_lt; omega)

private theorem labelBlock_length_le (i : ℕ) (T : PauliTest) :
    (labelBlock m K R anc flag pool i T).length ≤ 2 * ((R + 1) * (12 * (K + R) + 1)) + 40 := by
  unfold labelBlock
  have h1 := selectGates_length_le m K R i (PauliTest.weight T) flag anc pool
  have h2 := pcnotGates_length_le [(flag, true), (coinQ m K R, true)] anc flag pool
  have h3 := ctrlCore_length_le (PauliTest.addr T) (PauliTest.xBits T) (PauliTest.zBits T)
    (PauliTest.neg T) flag anc
  simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢
  omega

private theorem labelBlocks_length_le :
    ∀ (Ts : List PauliTest) (i : ℕ), (labelBlocks m K R anc flag pool i Ts).length ≤
      Ts.length * (2 * ((R + 1) * (12 * (K + R) + 1)) + 40) := by
  intro Ts
  induction Ts with
  | nil => intro i; simp [labelBlocks]
  | cons T Ts ih =>
    intro i
    simp only [labelBlocks, List.length_append, List.length_cons]
    have := labelBlock_length_le (m := m) (K := K) (R := R) (anc := anc) (flag := flag)
      (pool := pool) i T
    have := ih (i + 1)
    nlinarith

/-- **Polynomial size.** The energy test circuit has at most
$K + R + 15 + |L| (2 (R + 1) (12 (K + R) + 1) + 40)$ gates. -/
theorem energyTestCircuit_length_le (m K R anc flag : ℕ) (pool : List ℕ) (L : List PauliTest) :
    (energyTestCircuit m K R anc flag pool L).length ≤
      K + R + 15 + L.length * (2 * ((R + 1) * (12 * (K + R) + 1)) + 40) := by
  unfold energyTestCircuit
  have h1 := prepGates_length m (K + (R + 1)) anc
  have h2 := pcnotGates_length_le [(coinQ m K R, true)] anc flag pool
  have h3 := labelBlocks_length_le (m := m) (K := K) (R := R) (anc := anc) (flag := flag)
    (pool := pool) L 0
  simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢
  omega

end Final

end Cslib.Complexity.Classes.QMA.EnergyTest
