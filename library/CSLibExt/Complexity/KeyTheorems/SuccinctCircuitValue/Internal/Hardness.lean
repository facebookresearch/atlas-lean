/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Bits
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Descriptor
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Tableau
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Succinct Circuit Value is EXP-hard

Every problem in `EXP` has a polynomial-time many-one reduction to Succinct Circuit Value
(`polyManyOneRed_of_mem_EXP`).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Turing
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding

/-! ### The gates in polynomial time -/

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- A map that depends on a polynomial-time bit is polynomial-time if it is for each value. -/
private theorem polyRaw_cases {f : Bool → α → β} {b : α → Bool} (hb : PolyRaw b)
    (hf : ∀ c, PolyRaw (f c)) : PolyRaw fun a => f (b a) a :=
  (PolyRaw.ite hb (hf true) (hf false)).congr fun a => by cases b a <;> rfl

private theorem polyRaw_le {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) := .comp (.pair hf hg) BinaryNatArith.natLe_raw

private theorem polyRaw_mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := .comp (.pair hf hg) BinaryNatArith.natMod_raw

attribute [local fun_prop] polyRaw_le polyRaw_mod

private theorem polyRaw_first {k : ℕ} {S : Type} (M : MultiTapeTM k Bool S) (f : Tile k S → ℕ)
    {w : α → List Bool} {H u : α → ℕ} (hw : PolyRaw w) (hH : PolyRaw H) (hu : PolyRaw u) (U : ℕ) :
    PolyRaw fun a => f (row M (w a) (H a) U 0 (u a)) := by
  have h (g : Bool → Bool → Bool → Bool → Bool → ℕ) {b₁ b₂ b₃ b₄ b₅ : α → Bool} (h₁ : PolyRaw b₁)
      (h₂ : PolyRaw b₂) (h₃ : PolyRaw b₃) (h₄ : PolyRaw b₄) (h₅ : PolyRaw b₅) :
      PolyRaw fun a => g (b₁ a) (b₂ a) (b₃ a) (b₄ a) (b₅ a) :=
    polyRaw_cases (f := fun c a => g c (b₂ a) (b₃ a) (b₄ a) (b₅ a)) h₁ fun c₁ =>
    polyRaw_cases (f := fun c a => g c₁ c (b₃ a) (b₄ a) (b₅ a)) h₂ fun c₂ =>
    polyRaw_cases (f := fun c a => g c₁ c₂ c (b₄ a) (b₅ a)) h₃ fun c₃ =>
    polyRaw_cases (f := fun c a => g c₁ c₂ c₃ c (b₅ a)) h₄ fun c₄ =>
    polyRaw_cases (f := fun c _ => g c₁ c₂ c₃ c₄ c) h₅ fun c₅ => .const _
  exact h (fun c₁ c₂ c₃ c₄ c₅ => f (startTile M c₁ c₂ c₃ c₄ c₅)) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)

private theorem polyRaw_gate {k : ℕ} {S : Type} (M : MultiTapeTM k Bool S) (f : Tile k S → ℕ)
    (W : ℕ) (tab : List (ℕ × (ℕ × ℕ) × (ℕ × ℕ))) {H : List Bool × ℕ → ℕ} (hH : PolyRaw H) :
    PolyRaw fun p : List Bool × ℕ => (Dims.mk W (2 * H p) (H p)).gate tab
      (fun u => f (row M p.1 (H p) (2 * H p) 0 u)) p.2 := by
  obtain ⟨r, hr, he⟩ : ∃ r : List Bool × ℕ → ℕ, PolyRaw r ∧
      ∀ p, f (row M p.1 (H p) (2 * H p) 0 (p.2 / W % (2 * H p))) = r p :=
    ⟨_, polyRaw_first M f .fst hH (by fun_prop) 0, fun _ => rfl⟩
  simp only [Dims.gate, Dims.wire, Dims.column, Dims.cell, left, right, he]
  fun_prop

end

/-! ### The circuit of a machine -/

section

variable {k : ℕ} {S : Type} (M : MultiTapeTM k Bool S) (code : Tile k S → ℕ)
  (quad : ℕ → Tile k S × Tile k S × Tile k S × Tile k S) (a b : ℕ)

/-- The circuit of the run of `M` on the word `w`, with `2 ^ m` rows and `2 ^ (m + 1)` columns. A
tile is accepting if the last symbol of the output is `true`. -/
private noncomputable def runCircuit (w : List Bool) (m : ℕ) : ℕ → ℕ × ℕ × ℕ :=
  circuit (next M) (fun r => r.out = some true) code quad (2 ^ a) (2 ^ b)
    ⟨2 ^ a * 2 ^ b, 2 * 2 ^ m, 2 ^ m⟩ (row M w (2 ^ m) (2 * 2 ^ m) 0)

private theorem polyRaw_runCircuit (q : Polynomial ℕ) : PolyRaw fun p : List Bool × ℕ =>
    runCircuit M code quad a b p.1 (q.eval p.1.length) p.2 := by
  have hH : PolyRaw fun p : List Bool × ℕ => 2 ^ q.eval p.1.length := by
    have h : PolyRaw fun p : List Bool × ℕ => List.replicate (q.eval p.1.length) true :=
      .comp .fst (.of_bits (polyReplicate q))
    simpa using polyRaw_two_pow h
  have h := polyRaw_gate M (top code (2 ^ a) (2 ^ b)) (2 ^ a * 2 ^ b) ((List.range
    (2 ^ a * 2 ^ b)).map (entry (next M) (fun r => r.out = some true) code quad (2 ^ a) (2 ^ b))) hH
  unfold runCircuit circuit
  exact h

variable {M code quad a b} (ha : ∀ r, code r + 4 < 2 ^ a)

include ha

private theorem runCircuit_bound (w : List Bool) (m : ℕ) {i N : ℕ} (hi : i < N) :
    (runCircuit M code quad a b w m i).1 < 8 ∧ (runCircuit M code quad a b w m i).2.1 < N ∧
      (runCircuit M code quad a b w m i).2.2 < N :=
  circuit_bound rfl (show 2 ^ m < 2 * 2 ^ m by have := Nat.two_pow_pos m; omega) ha
    (Nat.two_pow_pos b) (Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos b)) _ hi

private theorem value_runCircuit (hcode : Function.Injective code)
    (hquad : ∀ q, ∃ j < 2 ^ b, 0 < j ∧ quad j = q) {w : List Bool} {m n : ℕ} (hm : 2 ≤ m)
    (hn : n = 2 * m + (a + b + 1)) {C : List SCVGate}
    (h : ∀ i < 2 ^ n, succGateInfo C n i = runCircuit M code quad a b w m i) (x : List Bool) :
    succWellFormed C n ∧ ((succEval C n x).getLast? = some true ↔
      (M.runFrom (M.initCfg w) (2 ^ m - 2)).output.getLast? = some true) := by
  have hm₄ : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ m = t + 3 := Nat.exists_eq_add_of_le' (by omega)
  have hn₁ : 2 ^ n = 2 ^ a * 2 ^ b * (2 * 2 ^ m * (t + 3)) := by
    rw [← ht, hn]
    ring
  have hn₂ : n ≤ 2 ^ a * 2 ^ b * (2 * 2 ^ m) := by
    have h₁ : a + b < 2 ^ (a + b) := Nat.lt_two_pow_self
    have h₂ : m < 2 ^ m := Nat.lt_two_pow_self
    rw [← pow_add, hn]
    nlinarith
  have hv := value_circuit (d := ⟨2 ^ a * 2 ^ b, 2 * 2 ^ m, 2 ^ m⟩) rfl
    (show 2 ^ m < 2 * 2 ^ m by omega) ha hcode hquad (τ := row M w (2 ^ m) (2 * 2 ^ m))
    (fun _ _ => rfl) x hn₁ hn₂ h
  rwa [out_row M (by omega) (by omega) (by omega), show t + 1 = 2 ^ m - 2 by omega] at hv

end

/-! ### The reduction -/

/-- Every finite type has an injective numbering below a power of two, with some room. -/
private theorem exists_code (R : Type) [Finite R] :
    ∃ (code : R → ℕ) (a : ℕ), Function.Injective code ∧ ∀ r, code r + 4 < 2 ^ a :=
  ⟨fun r => (Finite.equivFin R r).val, Nat.card R + 4,
    Fin.val_injective.comp (Finite.equivFin R).injective, fun r =>
      (Nat.add_lt_add_right (Finite.equivFin R r).isLt 4).trans Nat.lt_two_pow_self⟩

/-- Every nonempty finite type is enumerated by the numbers `1, …, 2 ^ b - 1` for some `b`. -/
private theorem exists_enum (R : Type) [Finite R] [Nonempty R] :
    ∃ (enum : ℕ → R) (b : ℕ), ∀ r, ∃ j < 2 ^ b, 0 < j ∧ enum j = r := by
  obtain ⟨code, b, hc, hb⟩ := exists_code R
  exact ⟨fun j => Function.invFun code (j - 1), b, fun r => ⟨code r + 1, by have := hb r; omega,
    Nat.succ_pos _, Function.leftInverse_invFun hc r⟩⟩

private theorem steps_le (e c₁ c₂ : ℕ) : c₁ * 2 ^ e + c₂ ≤ 2 ^ (e + (c₁ + c₂ + 2)) - 2 := by
  have h₁ := Nat.mul_le_mul_left (2 ^ e) (Nat.lt_two_pow_self (n := c₁ + c₂ + 2)).le
  have h₂ := Nat.mul_le_mul_right (c₂ + 2) (Nat.two_pow_pos e)
  rw [pow_add]
  apply Nat.le_sub_of_add_le
  linarith

/-- Every problem in `EXP` reduces to Succinct Circuit Value in polynomial time. -/
public theorem polyManyOneRed_of_mem_EXP {L : DecisionProblem} (hL : L ∈ EXP) :
    Cslib.CookLevin.PolyManyOneRed L succinctCircuitValueDec := by
  classical
  obtain ⟨d, hL⟩ := hL
  obtain ⟨c₁, c₂, k, S, _, M, hM, hT, -⟩ := Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mp hL
  have : Nonempty (Tile k S) := ⟨startTile M false false false false false⟩
  obtain ⟨code, a, hcode, ha⟩ := exists_code (Tile k S)
  obtain ⟨quad, b, hquad⟩ := exists_enum (Tile k S × Tile k S × Tile k S × Tile k S)
  -- The circuit has `2 ^ q (|w|)` rows and `2 ^ p (|w|)` gates.
  let q : Polynomial ℕ := .X ^ d + .C (c₁ + c₂ + 2)
  let p : Polynomial ℕ := 2 * q + .C (a + b + 1)
  obtain ⟨C, hC, h⟩ := exists_descriptor
    (info := fun w => runCircuit M code quad a b w (q.eval w.length))
    (polyRaw_runCircuit M code quad a b q) p
  refine ⟨fun w => bitEncode (p.eval w.length, C w, List.replicate (p.eval w.length) false),
    ?_, fun w => ?_⟩
  · have hr : PolyRaw fun w : List Bool => List.replicate (p.eval w.length) true :=
      .of_bits (polyReplicate p)
    have : PolyRaw fun w : List Bool => (p.eval w.length, C w,
        List.replicate (p.eval w.length) false) :=
      (PolyRaw.pair hr.length_comp (.pair hC (PolyRaw.listMap (f := fun _ _ => false) hr
        (.const _)))).congr fun w => by simp
    exact this.isPolyTime.comp PHCollapse.polyEncode
  · obtain ⟨hwf, hinfo⟩ := h w
    have hq : q.eval w.length = w.length ^ d + (c₁ + c₂ + 2) := by simp [q]
    obtain ⟨h₁, h₂⟩ := value_runCircuit (M := M) ha hcode hquad (w := w)
      (m := q.eval w.length) (n := p.eval w.length) (by omega) (by simp [p]) (fun i hi => by
        obtain ⟨g₁, g₂, g₃⟩ := runCircuit_bound (M := M) (quad := quad) (b := b) ha w
          (q.eval w.length) hi
        exact hinfo i hi g₁ g₂ g₃) (List.replicate (p.eval w.length) false)
    have ho : (M.runFrom (M.initCfg w) (2 ^ q.eval w.length - 2)).output =
        [Turing.MultiTapeTM.indicator (langOf L) w] :=
      (Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime
        ((hT w).mono (hq ▸ steps_le ..))).mp (hM w)
    have hL : L w = true ↔ (succEval (C w) (p.eval w.length)
        (List.replicate (p.eval w.length) false)).getLast? = some true := by
      rw [h₂, ho]
      by_cases hw : L w = true <;> simp [Turing.MultiTapeTM.indicator, langOf, hw]
    simp only [succinctCircuitValueDec, bitDecode_bitEncode]
    exact Bool.eq_iff_iff.mpr (hL.trans ⟨fun h => decide_eq_true
      ⟨List.length_replicate, hwf, h₁, h⟩, fun h => (of_decide_eq_true h).2.2.2⟩)

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
