/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Borodin.Internal.CircuitGenerator

/-!
# Uniform circuits of a space-bounded machine

The circuits that decide whether a nondeterministic multi-tape machine accepts its input, when its
computation paths use little space (`acceptCircuit_iff`), with their depth, and two machines that
compute their number of gates and the code of each gate in space linear in a given space bound
(`exists_count_machine`, `exists_gate_machine`). Also a machine that writes `(n + 1) ^ d` in binary
in space linear in this number (`exists_power_machine`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.SpaceBoundedCircuits

open _root_.Turing MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Classes Cslib.Complexity.FlatCircuitGates
open Cslib.Turing.MultiTapeTM.StackProgram
open Cslib.Complexity.CircuitEvaluator Cslib.Complexity.ConfigurationWords
open Cslib.Complexity.ReachabilityCircuit Cslib.Complexity.CircuitGenerator

variable {k : ℕ} {Q : Type} {ntm : MultiTapeNTM k Bool Q}

/-! ### The circuits -/

/-- **The circuit for acceptance.** The circuit for reachability, by repeated squaring, over the
words of `w` bits, with `n` inputs and `numGates w` gates, where `w` is the length of the words of
configurations with `ℓ` columns in the layout `Λ`, and the gates of the first level are given by
`baseGate`: they tell the steps of the nondeterministic machine `ntm` on an input of length `n`.
Under the assumptions of `acceptCircuit_iff` it decides whether the machine accepts its input. -/
noncomputable def acceptCircuit (Λ : Layout Q ntm.q₀) (ℓ n : ℕ) : List (ACGate n) :=
  circuit n (Λ.width k ℓ) (baseGate ntm Λ n ℓ (Computability.encodeNat n))
    (numGates (Λ.width k ℓ))

variable {Λ : Layout Q ntm.q₀} {ℓ n : ℕ}

private lemma one_le_numTracks (k : ℕ) : 1 ≤ numTracks k := Fintype.card_pos

private lemma le_width (Λ : Layout Q ntm.q₀) (ℓ : ℕ) : ℓ ≤ Λ.width k ℓ := by
  have := Nat.mul_le_mul_right ℓ (one_le_numTracks k)
  unfold Layout.width
  omega

/-- The circuit `acceptCircuit Λ ℓ n` has `numGates w` gates, where `w` is the length of the words
of configurations with `ℓ` columns in the layout `Λ`. -/
@[simp] lemma length_acceptCircuit :
    (acceptCircuit Λ ℓ n).length = numGates (Λ.width k ℓ) := length_circuit _ _ _ _

/-- The gate with index `j` of the circuit `acceptCircuit Λ ℓ n` is the gate `gateOf` whose number
is written by the binary form of `j`, for `n` inputs, for words of the length of the words of
configurations with `ℓ` columns in the layout `Λ`, and for the first level given by `baseGate`. -/
lemma getElem_acceptCircuit {j : ℕ} (hj : j < (acceptCircuit Λ ℓ n).length) :
    (acceptCircuit Λ ℓ n)[j] = gateOf n (Λ.width k ℓ)
      (baseGate ntm Λ n ℓ (Computability.encodeNat n)) (Computability.encodeNat j) :=
  getElem_circuit hj

section Bounds

variable (hℓ : (Computability.encodeNat n).length ≤ ℓ)

include hℓ

private lemma baseOk : BaseOk n (Λ.width k ℓ) (baseGate ntm Λ n ℓ (Computability.encodeNat n)) :=
  baseOk_baseGate hℓ (natOf_encodeNat n) _

private lemma length_le_pow : n ≤ 2 ^ (3 * Λ.width k ℓ + 1) := by
  have h1 := le_width (k := k) Λ ℓ
  exact (length_encodeNat_le_iff.mp (by omega : (Computability.encodeNat n).length ≤ _)).le

/-- If the binary form of `n` has at most `ℓ` bits, the circuit `acceptCircuit Λ ℓ n` is well
formed: its gates reference only earlier gates. -/
lemma wellFormed_acceptCircuit : WellFormedCircuit (acceptCircuit Λ ℓ n) :=
  wellFormed_circuit (baseOk hℓ) (length_le_pow (Λ := Λ) hℓ)

/-- If the binary form of `n` has at most `ℓ` bits, the circuit `acceptCircuit Λ ℓ n` has no `mod`
gates. -/
lemma isModFree_acceptCircuit : IsModFree (acceptCircuit Λ ℓ n) := modFree_circuit (baseOk hℓ)

/-- If the binary form of `n` has at most `ℓ` bits, the circuit `acceptCircuit Λ ℓ n` has fan-in at
most two: its conjunctions, disjunctions and `mod` gates have at most two references. -/
lemma isFanInLeTwo_acceptCircuit : IsFanInLeTwo (acceptCircuit Λ ℓ n) :=
  fanIn_circuit (baseOk hℓ)

/-- If the binary form of `n` has at most `ℓ` bits, the circuit `acceptCircuit Λ ℓ n` has depth at
most `1 + w * (w + 1)`, where `w` is the length of the words of configurations with `ℓ` columns in
the layout `Λ`. -/
lemma circuitDepth_acceptCircuit_le :
    circuitDepth (acceptCircuit Λ ℓ n) ≤ 1 + Λ.width k ℓ * (Λ.width k ℓ + 1) :=
  circuitDepth_circuit_le (baseOk hℓ) (length_le_pow (Λ := Λ) hℓ) (numGates_le _)

/-- **The circuit decides acceptance.** Let `x` be an input word of length `n`, let the binary form
of `n` have at most `ℓ` bits, let all computation paths of the nondeterministic machine `ntm` on `x`
visit at most `S` work-tape cells, and let `2 * S < ℓ`. The last gate of the circuit
`acceptCircuit Λ ℓ n` has the value `true` on `x` exactly when some computation path of `ntm` on `x`
ends in a halted configuration with the output `[true]`. -/
theorem acceptCircuit_iff {x : List Bool} (hx : x.length = n) {S : ℕ}
    (hspace : ∀ p : ntm.ComputationPath x, p.space ≤ S) (hS : 2 * S < ℓ) :
    (circuitEval (acceptCircuit Λ ℓ n) fun i => x.getD (i : ℕ) false).getLast? = some true ↔
      ∃ p : ntm.ComputationPath x, p.last.Halted ∧ p.last.output = [true] := by
  subst hx
  have hne : acceptCircuit Λ ℓ x.length ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_acceptCircuit, numGates] at this
    simp at this
  rw [getLast?_circuitEval _ hne, length_acceptCircuit, numGates, Nat.add_sub_cancel,
    Option.some_inj]
  have h1 := gateVal_level (N := numGates (Λ.width k ℓ)) (baseOk (Λ := Λ) hℓ)
    (length_le_pow (Λ := Λ) hℓ) (assign x) (Λ.width k ℓ) (List.replicate (Λ.width k ℓ) true)
    (List.replicate (Λ.width k ℓ) false) (by simp) (by simp) (by rw [numGates]; omega)
  refine h1.trans ?_
  have h2 := path_iff_reflTransGen (E := Edge ntm Λ ℓ (Computability.encodeNat x.length) x)
    (⟨List.replicate (Λ.width k ℓ) false, List.length_replicate⟩ : List.Vector Bool _)
    ⟨List.replicate (Λ.width k ℓ) true, List.length_replicate⟩
    (edge_loop (Nat.le_add_right _ _))
  exact h2.trans (accepts_iff hspace hS hℓ (natOf_encodeNat _) rfl).symm

end Bounds

/-! ### The machines -/

section Machines

variable {k₁ : ℕ} {Q₁ : Type}

/- Reading the input to find out whether it consists of ones, before writing the number of
gates. -/
private noncomputable def cntAllP {m h₀ : ℕ} {D : Type} (tm : MultiTapeTM k₁ Bool Q₁) (A C : ℕ) :
    Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) :=
  .loop (fun _ i _ => decide (i = some true)) (moveP 1) ;;
    .ite (fun _ i _ => i.isNone) (rewindP ;; cntP tm A C) skip

private lemma exec_ones {K σ : Type} {x : List Bool} {B : ℕ} {S : Store K σ x} (hS : S.Fits B)
    (i : ℕ) (hi : S.pos = posAt x i) : ∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → x[a]? = some true) ∧
      x[j]? ≠ some true ∧ Exec x B (.loop (fun _ i _ => decide (i = some true)) (moveP 1)) S
        (S.setPos (posAt x j)) := by
  obtain ⟨m, hm⟩ : ∃ m, x.length - i = m := ⟨_, rfl⟩
  induction m generalizing S i with
  | zero =>
    have hn : x[i]? = none := List.getElem?_eq_none (by omega)
    refine ⟨i, le_rfl, fun a h1 h2 => absurd h2 (by omega), by simp [hn], ?_⟩
    refine (Exec.loopF hS ?_).congr rfl (Store.ext rfl rfl hi.symm rfl)
    simp [Store.eval, hi, inputAt_posAt, hn]
  | succ m ih =>
    by_cases h : x[i]? = some true
    · have h1 := exec_moveP (d := 1) hS
      rw [hi, move_posAt] at h1
      obtain ⟨j, h2, h3, h4, h5⟩ := ih h1.fits.2 (i + 1) rfl (by omega)
      refine ⟨j, by omega, fun a h6 h7 => ?_, h4, .loopT hS ?_ h1 h5⟩
      · rcases Nat.eq_or_lt_of_le h6 with rfl | h8
        · exact h
        · exact h3 a h8 h7
      · simp [Store.eval, hi, inputAt_posAt, h]
    · refine ⟨i, le_rfl, fun a h1 h2 => absurd h2 (by omega), h, ?_⟩
      refine (Exec.loopF hS ?_).congr rfl (Store.ext rfl rfl hi.symm rfl)
      simp [Store.eval, hi, inputAt_posAt, h]

private lemma exec_cntAllP_good {m h₀ : ℕ} {D : Type} {tm : MultiTapeTM k₁ Bool Q₁}
    {A C n v s₁ B : ℕ} (d₀ : D) (hs : tm.RunsInSpace (List.replicate n true) s₁)
    (hT : tm.Computes (List.replicate n true) (Computability.encodeNat v))
    (hB : 2 * s₁ + 1 ≤ B) (hvB : v ≤ B) (hℓB : A * v + C ≤ B) :
    ∃ T, Exec (List.replicate n true) B
      (cntAllP tm A C : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D))
      (Store.init (idle k₁ Q₁, ctl₀ h₀ d₀)) T ∧
        T.out = Computability.encodeNat (numGates (h₀ + m * (A * v + C))) := by
  have hF : (Store.init (idle k₁ Q₁, ctl₀ h₀ d₀) :
      Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) (List.replicate n true)).Fits B := fun _ => by
    simp [Store.init]
  obtain ⟨j, -, -, h1, h2⟩ := exec_ones hF 0 (Fin.ext (by simp [Store.init, posAt]))
  have hnone : (List.replicate n true)[j]? = none := by
    rw [List.getElem?_replicate] at h1 ⊢
    split_ifs at h1 ⊢
    · exact absurd rfl h1
    · rfl
  have h3 := exec_rewindP h2.fits.2
  obtain ⟨T, h4, h5⟩ := exec_cntP (k₁ := k₁) (Q₁ := Q₁) (m := m) (h₀ := h₀) (B := B) d₀ hs hT hB hvB
    hℓB
  exact ⟨T, .seq h2 (.iteT h2.fits.2 (by simp [Store.eval, inputAt_posAt, hnone]) (.seq h3 h4)), h5⟩

private lemma exec_cntAllP_bad {m h₀ : ℕ} {D : Type} {tm : MultiTapeTM k₁ Bool Q₁} {A C B : ℕ}
    (d₀ : D) {x : List Bool} (hx : ∀ n, x ≠ List.replicate n true) :
    ∃ T, Exec x B (cntAllP tm A C : Prog (GenK k₁ m) (GenReg k₁ Q₁ h₀ D))
      (Store.init (idle k₁ Q₁, ctl₀ h₀ d₀)) T ∧ T.out = [] := by
  have hF : (Store.init (idle k₁ Q₁, ctl₀ h₀ d₀) :
      Store (GenK k₁ m) (GenReg k₁ Q₁ h₀ D) x).Fits B := fun _ => by simp [Store.init]
  obtain ⟨j, -, h0, h1, h2⟩ := exec_ones hF 0 (Fin.ext (by simp [Store.init, posAt]))
  refine ⟨_, .seq h2 (.iteF h2.fits.2 ?_ (exec_skip h2.fits.2)), rfl⟩
  simp only [Store.eval, Store.setPos_pos, inputAt_posAt]
  cases hj : x[j]? with
  | some b => rfl
  | none =>
    refine absurd (List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩) (hx x.length)
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hb
    have h3 := h0 a (Nat.zero_le _) (ha.trans_le (List.getElem?_eq_none_iff.mp hj))
    rw [List.getElem?_eq_getElem ha] at h3
    exact Option.some.inj h3

variable {s : ℕ → ℕ} {c₁ c₂ : ℕ}

/-- **The machine for the number of gates.** Let the machine `tm₁` with finitely many states compute
the binary form of `s n` from `1^n` in space `c₁ * s n + c₂`, for every `n`. Then for all `A` and
`C` there are numbers `a` and `b` and one machine with finitely many states that computes from `1^n`
the binary form of the number of gates of the circuit `acceptCircuit Λ (A * s n + C) n` in space
`a * s n + b`, for every `n`, and that computes the empty word in space `b` from every word that
does not consist of ones. -/
theorem exists_count_machine [Finite Q₁] {tm₁ : MultiTapeTM k₁ Bool Q₁}
    (hs : ∀ n, tm₁.Computes (List.replicate n true) (bitEncode (s n)) ∧
      tm₁.RunsInSpace (List.replicate n true) (c₁ * s n + c₂)) (Λ : Layout Q ntm.q₀) (A C : ℕ) :
    ∃ (a b k' : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k' Bool State),
      (∀ n, tm.Computes (List.replicate n true)
          (bitEncode (acceptCircuit Λ (A * s n + C) n).length) ∧
        tm.RunsInSpace (List.replicate n true) (a * s n + b)) ∧
      ∀ x, (∀ n, x ≠ List.replicate n true) → tm.Computes x [] ∧ tm.RunsInSpace x b := by
  obtain ⟨k', State, hfin, tm, h⟩ := exists_machine
    (cntAllP tm₁ A C : Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ Λ.h₀ Unit))
    (idle k₁ Q₁, ctl₀ Λ.h₀ ())
  set K := Fintype.card (GenK k₁ (numTracks k)) with hK
  refine ⟨K * (2 * c₁ + 1 + A), K * (2 * c₂ + 2 + C), k', State, hfin, tm, fun n => ?_,
    fun x hx => ?_⟩
  · have he : (2 * c₁ + 1 + A) * s n + (2 * c₂ + 1 + C) =
        2 * (c₁ * s n + c₂) + 1 + s n + (A * s n + C) := by ring
    obtain ⟨T, h1, h2⟩ := exec_cntAllP_good (m := numTracks k) (h₀ := Λ.h₀) (A := A) (C := C)
      (B := (2 * c₁ + 1 + A) * s n + (2 * c₂ + 1 + C)) () (hs n).2 (hs n).1 (by omega) (by omega)
      (by omega)
    obtain ⟨h3, h4⟩ := h _ _ T h1
    refine ⟨?_, h4.mono (le_of_eq ?_)⟩
    · rw [h2] at h3
      rw [length_acceptCircuit]
      exact h3
    · ring
  · obtain ⟨T, h1, h2⟩ := exec_cntAllP_bad (k₁ := k₁) (Q₁ := Q₁) (tm := tm₁) (m := numTracks k)
      (h₀ := Λ.h₀) (A := A) (C := C) (B := 0) () hx
    obtain ⟨h3, h4⟩ := h _ _ T h1
    rw [h2] at h3
    exact ⟨h3, h4.mono (Nat.mul_le_mul_left _ (by omega))⟩

/-- **The machine for the gates.** Let the machine `tm₁` with finitely many states compute the
binary form of `s n` from `1^n` in space `c₁ * s n + c₂`, for every `n`, let the nondeterministic
machine `ntm` have finitely many states, and let the binary form of `n` have at most `A * s n + C`
bits, for every `n`. Then there are numbers `a` and `b` and one machine with finitely many states
that computes from `pword n J` the code of the gate `gateOf` whose number is written by `J`, for the
inputs, the words and the first level of the circuit `acceptCircuit Λ (A * s n + C) n`, in space
`a * (s n + |J|) + b`, for every `n` and every word `J` of length `|J|`, and that computes the empty
word in space `b` from every word that is not of the form `pword n J`. If `J` is the binary form of
`j`, then `pword n J` encodes the pair `(1^n, j)`. -/
theorem exists_gate_machine [Finite Q₁] [Finite Q] {tm₁ : MultiTapeTM k₁ Bool Q₁}
    (hs : ∀ n, tm₁.Computes (List.replicate n true) (bitEncode (s n)) ∧
      tm₁.RunsInSpace (List.replicate n true) (c₁ * s n + c₂)) (Λ : Layout Q ntm.q₀) {A C : ℕ}
    (hℓ : ∀ n, (Computability.encodeNat n).length ≤ A * s n + C) :
    ∃ (a b k' : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k' Bool State),
      (∀ n J, tm.Computes (pword n J) (bitEncode (acGateToPair
          (gateOf n (Λ.width k (A * s n + C)) (baseGate ntm Λ n (A * s n + C)
            (Computability.encodeNat n)) J))) ∧
        tm.RunsInSpace (pword n J) (a * (s n + J.length) + b)) ∧
      ∀ x, (∀ n J, x ≠ pword n J) → tm.Computes x [] ∧ tm.RunsInSpace x b := by
  obtain ⟨D, hD, d₀, δ, acc, hacc⟩ := recog_stepOk ntm
  obtain ⟨k', State, hfin, tm, h⟩ := exists_machine
    (genP Λ tm₁ A C δ acc : Prog (GenK k₁ (numTracks k)) (GenReg k₁ Q₁ Λ.h₀ D))
    (idle k₁ Q₁, ctl₀ Λ.h₀ d₀)
  set K := Fintype.card (GenK k₁ (numTracks k)) with hK
  set m := numTracks k with hm
  refine ⟨K * (2 * c₁ + 2 + 2 * A + m * A), K * (2 * c₂ + 4 + 2 * C + Λ.h₀ + m * C), k', State,
    hfin, tm, fun n J => ?_, fun x hx => ?_⟩
  · set B := (2 * c₁ + 2 + 2 * A + m * A) * (s n + J.length) +
      (2 * c₂ + 3 + 2 * C + Λ.h₀ + m * C) with hB
    have he : B = 2 * (c₁ * s n + c₂) + 2 * (c₁ * J.length) + 2 * s n + 2 * J.length +
        2 * (A * s n + C) + 2 * (A * J.length) + (Λ.h₀ + m * (A * s n + C)) + m * (A * J.length) +
          3 := by rw [hB]; ring
    have hwidth : Λ.width k (A * s n + C) = Λ.h₀ + m * (A * s n + C) := rfl
    have hn := hℓ n
    generalize hℓ' : A * s n + C = ℓ' at he hwidth hn
    generalize hw' : m * ℓ' = w' at he hwidth
    generalize m * (A * J.length) = e₁ at he
    generalize A * J.length = e₂ at he
    generalize c₁ * J.length = e₃ at he
    obtain ⟨T, h1, h2⟩ := exec_genP (k₁ := k₁) (Q₁ := Q₁) (B := B) Λ hacc (A := A) (C := C)
      (J := J) (hs n).2 (hs n).1 rfl (by omega) (by omega) (by omega) (by omega)
      (by rw [hℓ']; omega) (by omega)
    obtain ⟨h3, h4⟩ := h _ _ T h1
    rw [h2] at h3
    rw [← hℓ']
    refine ⟨h3, h4.mono (le_of_eq ?_)⟩
    rw [hB]
    ring
  · obtain ⟨T, h1, h2⟩ := exec_genP_bad (k₁ := k₁) (Q₁ := Q₁) (x := x) (B := 0) Λ (tm := tm₁)
      (A := A) (C := C) (δ := δ) (acc := acc) d₀ hx
    obtain ⟨h3, h4⟩ := h _ _ T h1
    rw [h2] at h3
    exact ⟨h3, h4.mono (Nat.mul_le_mul_left _ (by omega))⟩

end Machines

/-! ### Powers -/

section Power

/- The stacks of the program that computes powers: a power in unary, a sum of copies of it, a
scratch stack, a binary counter, and the marks already counted. -/
private inductive PowK where
  /- a power in unary -/
  | u
  /- a sum of copies of the power -/
  | v
  /- a scratch stack -/
  | t
  /- a binary counter -/
  | a
  /- the marks already counted -/
  | u'
  deriving DecidableEq

private instance PowK.fintype : Fintype PowK :=
  ⟨{.u, .v, .t, .a, .u'}, fun q => by cases q <;> simp⟩

/- The store with given contents, the input head on the first letter and no output. -/
private def powSt {x : List Bool} (u v a : List Bool) : Store PowK Unit x :=
  ⟨(), fun q => match q with
    | .u => u
    | .v => v
    | .t => []
    | .a => a
    | .u' => [], 1, []⟩

private lemma powSt_fits {x : List Bool} {B : ℕ} {u v a : List Bool} (hu : u.length ≤ B)
    (hv : v.length ≤ B) (ha : a.length ≤ B) : (powSt u v a : Store PowK Unit x).Fits B := by
  intro q
  cases q <;> simp [powSt, hu, hv, ha]

/- Writing `(n + 1) ^ d` in binary, on the input `1^n`. -/
private def powP (d : ℕ) : Prog PowK Unit :=
  pushP .u (fun _ _ _ => true) ;;
    rangeP (fun _ => forInput 1 (copyP .u .t .v) ;; moveAll .v .u) d ;;
    forEach .u .u' (incP .a .t) ;; emitAll .a

private lemma exec_powMul {n p B : ℕ} (hB : (n + 1) * p ≤ B) :
    Exec (List.replicate n true) B (forInput 1 (copyP .u .t .v) ;; moveAll .v .u : Prog PowK Unit)
      (powSt (List.replicate p true) [] [])
      (powSt (List.replicate ((n + 1) * p) true) [] []) := by
  have hle : ∀ i ≤ n, i * p + p ≤ B := by
    intro i hi
    have h1 := Nat.mul_le_mul_right p hi
    rw [Nat.add_mul, Nat.one_mul] at hB
    omega
  have h1 := exec_forInput (B := B) (p := (copyP .u .t .v : Prog PowK Unit)) (grid_ones n)
    (fun i => powSt (List.replicate p true) (List.replicate (i * p) true) [])
    (powSt_fits (by have := hle 0 (by omega); simp; omega) (by simp) (by simp))
    (fun i hi hF => by
      have h := exec_copyP (a := PowK.u) (t := .t) (b := .v) (B := B) (S := (powSt
        (List.replicate p true) (List.replicate (i * p) true) []).setPos ((grid_ones n).pos i))
        (by simp) (by simp) (by simp) hF rfl (by have := hle i (by omega); simp [powSt]; omega)
      refine h.congr rfl ?_
      refine Store.ext rfl (funext fun q => ?_) rfl rfl
      cases q with
      | v =>
        simp only [powSt, Store.setPos_stk, Store.set_stk, ↓reduceIte,
          List.replicate_append_replicate]
        congr 1
        ring
      | _ => simp [powSt])
  have h2 := exec_moveAll (a := PowK.v) (b := .u) (by simp) h1.fits.2
    (by have := hle n le_rfl; simp [powSt]; omega)
  refine .seq (h1.congr ?_ rfl) (h2.congr rfl ?_)
  · refine Store.ext rfl (funext fun q => ?_) rfl rfl
    cases q <;> simp [powSt]
  · refine Store.ext rfl (funext fun q => ?_) rfl rfl
    cases q with
    | u =>
      simp only [powSt, Store.setPos_stk, Store.set_stk, ↓reduceIte, reduceCtorEq,
        List.reverse_replicate, List.replicate_append_replicate]
      congr 1
      ring
    | _ => simp [powSt]

private lemma exec_powP (n d : ℕ) :
    ∃ T, Exec (List.replicate n true) ((n + 1) ^ d + 1) (powP d) (Store.init ()) T ∧
      T.out = Computability.encodeNat ((n + 1) ^ d) := by
  have hpow : ∀ i ≤ d, (n + 1) ^ i ≤ (n + 1) ^ d := fun i hi =>
    Nat.pow_le_pow_right (by omega) hi
  have hinit : (Store.init () : Store PowK Unit (List.replicate n true)) = powSt [] [] [] :=
    Store.ext rfl (funext fun q => by cases q <;> rfl) rfl rfl
  rw [hinit]
  have h1 := exec_pushP (a := PowK.u) (B := (n + 1) ^ d + 1) (f := fun _ _ _ => true)
    (S := (powSt [] [] [] : Store PowK Unit (List.replicate n true)))
    (powSt_fits (by simp) (by simp) (by simp)) (by simp [powSt])
  have h2 := exec_rangeP (B := (n + 1) ^ d + 1) (x := List.replicate n true)
    (p := fun _ => (forInput 1 (copyP .u .t .v) ;; moveAll .v .u : Prog PowK Unit))
    (fun i => powSt (List.replicate ((n + 1) ^ i) true) [] []) d
    (powSt_fits (by simp) (by simp) (by simp)) (fun i hi => by
      have h3 := hpow (i + 1) (by omega)
      rw [pow_succ'] at h3
      have h := exec_powMul (n := n) (p := (n + 1) ^ i) (B := (n + 1) ^ d + 1) (by omega)
      rwa [← pow_succ'] at h)
  have hlen : ∀ i ≤ (n + 1) ^ d, (Computability.encodeNat i).length ≤ (n + 1) ^ d := fun i hi =>
    (length_encodeNat_le_iff.mpr (Nat.lt_two_pow_self (n := i))).trans hi
  have h3 := exec_forEach (x := List.replicate n true) (B := (n + 1) ^ d + 1)
    (p := (incP .a .t : Prog PowK Unit)) (a := PowK.u) (b := .u') (by simp)
    (fun i => powSt (List.replicate ((n + 1) ^ d) true) [] (Computability.encodeNat i))
    ((n + 1) ^ d) (fun _ => rfl) (fun _ => rfl)
    (powSt_fits (by simp) (by simp) ((hlen 0 (Nat.zero_le _)).trans (Nat.le_succ _)))
    (fun i hi R R' _ _ hF => by
      have h := exec_incP (a := PowK.a) (t := .t) (by simp) hF (by simp [powSt])
        (by change (Computability.encodeNat i).length + 1 ≤ _; have := hlen i hi.le; omega)
      refine h.congr rfl ?_
      refine Store.ext rfl (funext fun q => ?_) rfl rfl
      cases q <;> simp [powSt, incBits_encodeNat])
  have h4 := exec_emitAll PowK.a h3.fits.2
  refine ⟨_, .seq h1 (.seq (h2.congr ?_ rfl) (.seq (h3.congr ?_ rfl) h4)), ?_⟩
  · refine Store.ext rfl (funext fun q => ?_) rfl rfl
    cases q <;> simp [powSt, Store.eval]
  · rw [encodeNat_eq_nil.mpr rfl]
  · simp [powSt]

/-- **Powers are space-constructible.** For every `d` there are numbers `c₁` and `c₂` and one
machine with finitely many states that computes from `1^n` the binary form of `(n + 1) ^ d` in space
`c₁ * (n + 1) ^ d + c₂`, for every `n`. -/
theorem exists_power_machine (d : ℕ) :
    ∃ (c₁ c₂ k' : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k' Bool State),
      ∀ n, tm.Computes (List.replicate n true) (bitEncode ((n + 1) ^ d)) ∧
        tm.RunsInSpace (List.replicate n true) (c₁ * (n + 1) ^ d + c₂) := by
  obtain ⟨k', State, hfin, tm, h⟩ := exists_machine (powP d) ()
  refine ⟨Fintype.card PowK, Fintype.card PowK * 2, k', State, hfin, tm, fun n => ?_⟩
  obtain ⟨T, h1, h2⟩ := exec_powP n d
  obtain ⟨h3, h4⟩ := h _ _ T h1
  rw [h2] at h3
  exact ⟨h3, h4.mono (le_of_eq (by ring))⟩

end Power

end Cslib.Complexity.SpaceBoundedCircuits
