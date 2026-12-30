/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.BasisWitness
public import CSLibExt.Computability.Complexity.QMA.QCMA
public import CSLibExt.Computability.Complexity.QuantumGates.ToffoliProgram
import CSLibExt.Computability.Complexity.QuantumGates.InputFraming
import CSLibExt.Computability.Complexity.QuantumGates.RelabelAction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FixedLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition

/-!
# QCMA is contained in QMA

When CNOT gates copy the witness register onto fresh ancilla qubits before a circuit runs, the
acceptance probability on a witness $\psi$ is the average, with weights $|\psi_c|^2$, of the
acceptance probabilities of the circuit on the basis witnesses $c$ (`acceptProb_copyGates`). Every
promise problem in QCMA is in QMA (`QCMAPromise.qmaPromise`).

Source: derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.PolynomialEncoding

set_option autoImplicit false

/-- **Copying the witness register.** For an input of length $n$, a witness register of $m$ qubits
and $a$ ancilla qubits, the list, for $i = 0, \dots, m - 1$, of the CNOT gates with control qubit
$n + i$ and target qubit $n + m + a + i$. -/
def copyGates (n m a : ℕ) : List QGate :=
  (List.range m).map fun i => controlledGate xGate (n + i) (n + m + a + i)

theorem copyGates_wellFormed (n m a : ℕ) :
    ∀ g ∈ copyGates n m a, QGateWellFormed (n + m + (a + m)) g := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hi
  exact controlledGate_wellFormed xGate xGate_unitary (by omega) (by omega) (by omega)

private theorem exists_perm_cnot {N c t : ℕ} (hct : c ≠ t) (hc : c < N) (ht : t < N) :
    ∃ σ, ActsAsPerm N [controlledGate xGate c t] σ ∧ ∀ s : Fin (2 ^ N),
      wireBits (σ s).val =
        Function.update (wireBits s.val) t (wireBits s.val t + wireBits s.val c) := by
  refine ⟨cnotEquiv N c t hct, fun ψ s => ?_, fun s => ?_⟩
  · change applyGate N (controlledGate xGate c t) ψ (cnotIndex N c t s) = ψ s
    rw [applyGate_cnot hct hc ht, cnotIndex_cnotIndex hct]
  · rw [cnotEquiv_apply, cnotIndex]
    by_cases h : qBit c s.val = 1
    · rw [ite_eq_left h, wireBits_flipBit ht, wireBits_eq_ite s.val c, ite_eq_left h]
    · rw [ite_eq_right h, wireBits_eq_ite s.val c, ite_eq_right h, add_zero,
        Function.update_eq_self]

-- The copying gates add the witness bits to the last `m` wires.
private theorem exists_perm_copyGates (n m a : ℕ) :
    ∃ σ, ActsAsPerm (n + m + (a + m)) (copyGates n m a) σ ∧
      ∀ (s : Fin (2 ^ (n + m + (a + m)))),
        (∀ q < n + m + a, wireBits (σ s).val q = wireBits s.val q) ∧
        ∀ i < m, wireBits (σ s).val (n + m + a + i) =
          wireBits s.val (n + m + a + i) + wireBits s.val (n + i) := by
  have h : ∀ k ≤ m, ∃ σ, ActsAsPerm (n + m + (a + m))
      ((List.range k).map fun i => controlledGate xGate (n + i) (n + m + a + i)) σ ∧
      ∀ (s : Fin (2 ^ (n + m + (a + m)))) (q : ℕ), wireBits (σ s).val q = wireBits s.val q +
        if n + m + a ≤ q ∧ q < n + m + a + k then wireBits s.val (q - (m + a)) else 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨1, ActsAsPerm.nil _, fun s q => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨σ, h1, h2⟩ := ih (by omega)
      obtain ⟨τ, h3, h4⟩ := exists_perm_cnot (N := n + m + (a + m)) (c := n + k)
        (t := n + m + a + k) (by omega) (by omega) (by omega)
      refine ⟨τ * σ, ?_, fun s q => ?_⟩
      · rw [List.range_succ, List.map_append]
        exact h1.append h3
      · rw [Equiv.Perm.mul_apply, h4]
        by_cases hq : q = n + m + a + k
        · subst hq
          rw [Function.update_self, h2, h2, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), add_zero, add_zero]
          congr 2
          omega
        · rw [Function.update_of_ne hq, h2]
          congr 1
          by_cases h5 : n + m + a ≤ q ∧ q < n + m + a + k
          · rw [ite_eq_left h5, ite_eq_left (by omega)]
          · rw [ite_eq_right h5, ite_eq_right (by omega)]
  obtain ⟨σ, h1, h2⟩ := h m le_rfl
  refine ⟨σ, h1, fun s => ⟨fun q hq => ?_, fun i hi => ?_⟩⟩
  · rw [h2, ite_eq_right (by omega), add_zero]
  · rw [h2, ite_eq_left (by omega)]
    congr 2
    omega

/-! ### The acceptance probability after copying -/

private theorem applyCircuit_zero {N : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) : applyCircuit N gs 0 = 0 := by
  rw [applyCircuit_eq_circuitMatrix_mulVec hgs, Matrix.mulVec_zero]

-- A circuit is linear in the witness.
private theorem applyCircuit_initState_eq_sum {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (ψ : Fin (2 ^ m) → ℂ)
    (u : Fin (2 ^ (x.length + m + a))) :
    applyCircuit (x.length + m + a) gs (initState x m a ψ) u =
      ∑ c, ψ c * applyCircuit (x.length + m + a) gs (initState x m a (Pi.single c 1)) u := by
  have h : ∀ φ : Fin (2 ^ m) → ℂ, applyCircuit (x.length + m + a) gs (initState x m a φ) =
      (circuitMatrix (x.length + m + a) gs * witnessEmbedding x m a).mulVec φ := fun φ => by
    rw [applyCircuit_eq_circuitMatrix_mulVec hgs, ← Matrix.mulVec_mulVec,
      witnessEmbedding_mulVec]
    rfl
  simp only [h, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

-- After copying, the witness `c` and the copied register `cv u` must agree.
private theorem applyCircuit_copyGates_single {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (c : Fin (2 ^ m))
    (u : Fin (2 ^ (x.length + m + (a + m)))) :
    applyCircuit (x.length + m + (a + m)) (copyGates x.length m a ++ gs)
        (initState x m (a + m) (Pi.single c 1)) u =
      if c = relabelView m (x.length + m + a + ·) u then
        applyCircuit (x.length + m + a) gs (initState x m a (Pi.single c 1))
          (relabelView (x.length + m + a) id u)
      else 0 := by
  obtain ⟨t, ht, htx, htc, ht0⟩ := exists_initState_single x c (a + m)
  obtain ⟨s, hs, hsx, hsc, hs0⟩ := exists_initState_single x c a
  obtain ⟨σ, hσ, hbits⟩ := exists_perm_copyGates x.length m a
  obtain ⟨hlow, hcopy⟩ := hbits t
  have hts : ∀ q < x.length + m + a, qBit q (σ t).val = qBit q s.val := fun q hq => by
    rw [wireBits_eq_iff.mp (hlow q hq)]
    by_cases h1 : q < x.length
    · rw [htx q h1, hsx q h1]
    · by_cases h2 : q < x.length + m
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h1)
        rw [htc i (by omega), hsc i (by omega)]
      · rw [ht0 q (not_lt.mp h2), hs0 q (not_lt.mp h2)]
  have htc' : ∀ i < m, qBit (x.length + m + a + i) (σ t).val = qBit i c.val := fun i hi => by
    refine wireBits_eq_iff.mp ?_
    rw [hcopy i hi]
    unfold wireBits
    rw [ht0 _ (by omega), htc i hi]
    exact zero_add _
  have hinj : ∀ p q, p < x.length + m + a → q < x.length + m + a → p ≠ q → id p ≠ id q :=
    fun _ _ _ _ h => h
  have hπ : ∀ p, p < x.length + m + a → id p < x.length + m + (a + m) := fun p hp => by
    simp only [id]
    omega
  have hmap : gs.map (relabelGate id) = gs := by
    conv_rhs => rw [← List.map_id gs]
    refine List.map_congr_left fun g hg => ?_
    unfold relabelGate
    rw [ite_eq_left (show id g.1 < id g.2.1 from (hgs g hg).1)]
    rfl
  rw [applyCircuit_append, ht, hσ.apply_single]
  conv_lhs => rw [← hmap]
  rw [applyCircuit_map_relabelGate hgs hinj hπ]
  have hins : ∀ s', (∀ i < m, qBit (x.length + m + a + i) (relabelInsert (x.length + m + a) id s'
      u).val = qBit (x.length + m + a + i) u.val) := fun s' i hi =>
    qBit_relabelInsert_of_forall_ne _ _ fun q hq h => by simp only [id] at h; omega
  split_ifs with hc
  · congr 1
    rw [hs]
    funext s'
    rw [Pi.single_apply, Pi.single_apply]
    congr 1
    rw [eq_iff_iff]
    constructor
    · intro h
      refine fin_eq_of_qBit_eq fun q hq => ?_
      rw [← hts q hq, ← h]
      exact (qBit_relabelInsert_self hinj hπ s' u hq).symm
    · rintro rfl
      refine fin_eq_of_qBit_eq fun q hq => ?_
      by_cases h1 : q < x.length + m + a
      · rw [hts q h1]
        exact qBit_relabelInsert_self hinj hπ s' u h1
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h1)
        have hi : i < m := by omega
        rw [hins s' i hi, htc' i hi, hc]
        exact (qBit_relabelView m _ u hi).symm
  · have hzero : (fun s' => (Pi.single (σ t) 1 : Fin (2 ^ (x.length + m + (a + m))) → ℂ)
        (relabelInsert (x.length + m + a) id s' u)) = 0 := by
      funext s'
      rw [Pi.single_apply, ite_eq_right]
      · rfl
      · intro h
        refine hc (fin_eq_of_qBit_eq fun i hi => ?_)
        rw [← htc' i hi, ← h, hins s' i hi]
        exact (qBit_relabelView m _ u hi).symm
    rw [hzero, applyCircuit_zero hgs]
    rfl

/-- **Acceptance probability after copying the witness.** Let $G$ be a list of well-formed gates on
$|x| + m + a$ qubits, and let $\psi$ be a vector on $m$ qubits. Apply to the initial state with
input $x$, witness $\psi$ and $a + m$ ancilla qubits the CNOT gates that copy the witness register
onto the last $m$ qubits, and then $G$. The acceptance probability of the result is
$\sum_c |\psi_c|^2 p_c$, where $p_c$ is the acceptance probability after applying $G$ alone to the
initial state with input $x$, the basis state of $c$ as witness and $a$ ancilla qubits. Here the
acceptance probability of a vector, normalised or not, is the sum of the squared moduli of its
amplitudes at the indices whose bit $0$ is $1$.

Source: derived here. -/
theorem acceptProb_copyGates {x : List Bool} {m a : ℕ} {gs : List QGate}
    (hgs : ∀ g ∈ gs, QGateWellFormed (x.length + m + a) g) (ψ : Fin (2 ^ m) → ℂ) :
    acceptProb (applyCircuit (x.length + m + (a + m)) (copyGates x.length m a ++ gs)
      (initState x m (a + m) ψ)) =
      ∑ c, Complex.normSq (ψ c) *
        acceptProb (applyCircuit (x.length + m + a) gs (initState x m a (Pi.single c 1))) := by
  have hgs' : ∀ g ∈ copyGates x.length m a ++ gs,
      QGateWellFormed (x.length + m + (a + m)) g := fun g hg => by
    rcases List.mem_append.mp hg with hg | hg
    · exact copyGates_wellFormed _ _ _ g hg
    · obtain ⟨h1, h2, h3⟩ := hgs g hg
      exact ⟨h1, by omega, h3⟩
  have hborn : ∀ {N : ℕ} (φ : Fin (2 ^ N) → ℂ), acceptProb φ =
      ∑ s, if qBit 0 s.val = 1 then Complex.normSq (φ s) else 0 := fun φ =>
    Finset.sum_congr rfl fun s _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hamp : ∀ u, applyCircuit (x.length + m + (a + m)) (copyGates x.length m a ++ gs)
      (initState x m (a + m) ψ) u = ψ (relabelView m (x.length + m + a + ·) u) *
        applyCircuit (x.length + m + a) gs (initState x m a
          (Pi.single (relabelView m (x.length + m + a + ·) u) 1))
          (relabelView (x.length + m + a) id u) := fun u => by
    rw [applyCircuit_initState_eq_sum hgs',
      Finset.sum_eq_single (relabelView m (x.length + m + a + ·) u)]
    · rw [applyCircuit_copyGates_single hgs, ite_eq_left rfl]
    · intro c _ hc
      rw [applyCircuit_copyGates_single hgs, ite_eq_right hc, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- Reading the first qubits and the copied register is a bijection.
  have hbij : Function.Bijective fun u : Fin (2 ^ (x.length + m + (a + m))) =>
      (relabelView m (x.length + m + a + ·) u, relabelView (x.length + m + a) id u) := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro u v huv
      obtain ⟨h1, h2⟩ := Prod.mk.inj huv
      refine fin_eq_of_qBit_eq fun q hq => ?_
      by_cases h3 : q < x.length + m + a
      · have := congrArg (fun s => qBit q s.val) h2
        simpa only [qBit_relabelView _ _ _ h3, id] using this
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h3)
        have := congrArg (fun s => qBit i s.val) h1
        simpa only [qBit_relabelView _ _ _ (show i < m by omega)] using this
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add]
      congr 1
      omega
  have hzero : ∀ u : Fin (2 ^ (x.length + m + (a + m))),
      qBit 0 u.val = qBit 0 (relabelView (x.length + m + a) id u).val := fun u => by
    by_cases h0 : 0 < x.length + m + a
    · exact (qBit_relabelView _ id u h0).symm
    · have h1 : ∀ {N : ℕ} (v : Fin (2 ^ N)), N = 0 → qBit 0 v.val = 0 := fun v hv => by
        subst hv
        rw [show v = 0 from Subsingleton.elim (α := Fin 1) v 0]
        rfl
      rw [h1 u (by omega), h1 _ (by omega)]
  let F : Fin (2 ^ m) × Fin (2 ^ (x.length + m + a)) → ℝ := fun q =>
    Complex.normSq (ψ q.1) * if qBit 0 q.2.val = 1 then Complex.normSq (applyCircuit
      (x.length + m + a) gs (initState x m a (Pi.single q.1 1)) q.2) else 0
  calc _ = ∑ u, F (relabelView m (x.length + m + a + ·) u,
        relabelView (x.length + m + a) id u) := by
        rw [hborn]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [F, hamp, hzero u, map_mul, mul_ite, mul_zero]
    _ = ∑ q, F q := hbij.sum_comp F
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hborn, Finset.mul_sum]

/-! ### The inclusion -/

-- Basis witnesses are classical witnesses.
private theorem exists_bitstring_witness (x : List Bool) {m : ℕ} (a : ℕ) (gs : List QGate)
    (c : Fin (2 ^ m)) : ∃ w : List Bool, w.length = m ∧
      acceptProb (applyCircuit (x.length + w.length + a) gs
        (initState x w.length a (basisState w))) =
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a (Pi.single c 1))) := by
  have key : ∀ (w : List Bool) (hw : w.length = m), qNumOf w = c.val →
      acceptProb (applyCircuit (x.length + w.length + a) gs
        (initState x w.length a (basisState w))) =
      acceptProb (applyCircuit (x.length + m + a) gs (initState x m a (Pi.single c 1))) := by
    rintro w rfl hc
    rw [basisState_eq_single, show (⟨qNumOf w, qNumOf_lt_two_pow w⟩ : Fin (2 ^ w.length)) = c from
      Fin.ext hc]
  exact ⟨measuredBits m c, measuredBits_length m c,
    key _ (measuredBits_length m c) (qNumOf_measuredBits m c)⟩

private theorem sqNorm_eq_sum_normSq {m : ℕ} (ψ : Fin (2 ^ m) → ℂ) :
    sqNorm ψ = ∑ c, Complex.normSq (ψ c) :=
  Finset.sum_congr rfl fun c _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

-- QCMA is contained in QMA.
theorem QCMAPromise.qmaPromise {Yes No : Set (List Bool)} (h : QCMAPromise Yes No) :
    QMAPromise Yes No := by
  obtain ⟨m, a, s, gates, hpoly, hlen, hwf, hyes, hno⟩ := h
  have ha : ∀ x : List Bool, (a + m).eval x.length = a.eval x.length + m.eval x.length :=
    fun x => Polynomial.eval_add
  refine ⟨m, a + m, m + s,
    fun x => copyGates x.length (m.eval x.length) (a.eval x.length) ++ gates x, ?_, fun x => ?_,
    fun x g hg => ?_, fun x hx => ?_, fun x hx ψ hψ => ?_⟩
  · -- The copying gates are generated in polynomial time.
    have hq : ∀ q : Polynomial ℕ, PolyRaw fun p : List Bool × ℕ => q.eval p.1.length := fun q =>
      (PolyRaw.polyEval q PolyRaw.length).comp_fst
    have hn : PolyRaw fun p : List Bool × ℕ => p.1.length := PolyRaw.length.comp_fst
    refine (PolyRaw.append ((PolyRaw.listMap (h := fun x : List Bool => List.range
      (m.eval x.length)) (f := fun (x : List Bool) i => (x.length + i,
        x.length + m.eval x.length + a.eval x.length + i, entriesOf (ctrlLow xGate)))
      (PolyRaw.range (PolyRaw.polyEval m PolyRaw.length) m fun x =>
        MetaMathlibExt.TM2Composition.eval_mono m (PolyRaw.length_le_encode_list x))
      (PolyRaw.pair (PolyRaw.natAdd hn PolyRaw.snd) (PolyRaw.pair (PolyRaw.natAdd
        (PolyRaw.natAdd (PolyRaw.natAdd hn (hq m)) (hq a)) PolyRaw.snd)
          (PolyRaw.const _)))).congr fun x => ?_) (PolyRaw.of_bits hpoly)).isPolyTime
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [controlledGate, ite_eq_left (by omega)]
  · rw [List.length_append, copyGates, List.length_map, List.length_range, Polynomial.eval_add]
    exact Nat.add_le_add_left (hlen x) _
  · rw [ha]
    rcases List.mem_append.mp hg with hg | hg
    · exact copyGates_wellFormed _ _ _ g hg
    · obtain ⟨h1, h2, h3⟩ := hwf x g hg
      exact ⟨h1, by omega, h3⟩
  · obtain ⟨w, hw, hacc⟩ := hyes x hx
    rw [ha]
    have key : ∀ M, w.length = M → (∀ g ∈ gates x,
        QGateWellFormed (x.length + M + a.eval x.length) g) →
        ∃ ψ : Fin (2 ^ M) → ℂ, sqNorm ψ = 1 ∧ 2 / 3 ≤ acceptProb
          (applyCircuit (x.length + M + (a.eval x.length + M))
            (copyGates x.length M (a.eval x.length) ++ gates x)
            (initState x M (a.eval x.length + M) ψ)) := by
      rintro M rfl hg
      refine ⟨basisState w, sqNorm_basisState w, ?_⟩
      rw [acceptProb_copyGates hg, basisState_eq_single,
        Finset.sum_eq_single ⟨qNumOf w, qNumOf_lt_two_pow w⟩, Pi.single_eq_same, map_one, one_mul,
        ← basisState_eq_single]
      · exact hacc
      · intro c _ hc
        rw [Pi.single_eq_of_ne hc, map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    exact key _ hw (hwf x)
  · rw [ha, acceptProb_copyGates (hwf x)]
    calc _ ≤ ∑ c, Complex.normSq (ψ c) * (1 / 3) := by
          refine Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
          obtain ⟨w, hw, hwc⟩ := exists_bitstring_witness x (a.eval x.length) (gates x) c
          rw [← hwc]
          exact hno x hx w hw
      _ = 1 / 3 := by rw [← Finset.sum_mul, ← sqNorm_eq_sum_normSq, hψ, one_mul]

end Cslib.Complexity.Classes.QMA
