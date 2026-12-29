/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.Tseitin.Basic
public import CSLibExt.Logics.Propositional.CNF.Basic
public import CSLibExt.Logics.Propositional.Legacy.Defs
import Batteries.Data.BitVec.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find

/-!
# Bit-blasting fixed-width bit-vector formulas

Quantifier-free bit-vector terms (`BVTerm`) and formulas (`BVFormula`) of a fixed width, their
bit-blasting into a propositional circuit (`BVFormula.circuit`) and its Tseitin CNF
(`bitblastCNF`). For a width `w ≥ 1` and an injective numbering `ι` of the atoms, the CNF is
satisfiable exactly when the formula holds under some assignment of values to its variables
(`bitblasting_equisatisfiable`).
-/

namespace Cslib.Logic.BitBlastingWanted

open Cslib.Logic.LegacyPL

@[expose] public section

/-- **Propositional atoms for bit-blasting.** The atom `bot` is falsum; `bit n` is the
`n`-th propositional variable. The `w` bits of the `i`-th bit-vector variable are the
atoms `bit (i * w + j)` for `j < w`. -/
inductive BVAtom where
  /-- Falsum. -/
  | bot : BVAtom
  /-- The `n`-th propositional variable. -/
  | bit : ℕ → BVAtom
  deriving DecidableEq

/-- Falsum is `bot`. -/
instance : Bot BVAtom := ⟨.bot⟩

/-- `bot` is the default atom. -/
instance : Inhabited BVAtom := ⟨.bot⟩

/-- **Exclusive-or of two propositions.** `xorProp a b` is `(a ∨ b) ∧ ¬(a ∧ b)`, where
negation is implication into falsum. -/
def xorProp (a b : Proposition BVAtom) : Proposition BVAtom :=
  (a ∨ b) ∧ ((a ∧ b) → (⊥ : Proposition BVAtom))

/-- **Exclusive-or of three propositions.** -/
def xor3Prop (a b c : Proposition BVAtom) : Proposition BVAtom :=
  xorProp (xorProp a b) c

/-- **Majority (carry) of three propositions.** `majProp a b c` holds exactly when at least
two of `a`, `b`, `c` hold; it is the carry-out of a full adder. -/
def majProp (a b c : Proposition BVAtom) : Proposition BVAtom :=
  (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)

/-- **Bi-implication of two propositions.** -/
def iffProp (a b : Proposition BVAtom) : Proposition BVAtom :=
  (a → b) ∧ (b → a)

/-- **Conjunction of a list of propositions.** The empty conjunction is truth. -/
def ands : List (Proposition BVAtom) → Proposition BVAtom
  | [] => (⊤ : Proposition BVAtom)
  | p :: ps => p ∧ ands ps

/-- **Disjunction of a list of propositions.** The empty disjunction is falsum. -/
def ors : List (Proposition BVAtom) → Proposition BVAtom
  | [] => (⊥ : Proposition BVAtom)
  | p :: ps => p ∨ ors ps

/-- **Ripple-carry carries.** `rippleCarry a b k` is the proposition expressing the carry
into bit position `k` when adding the `w`-bit vectors of propositions `a` and `b` with a
ripple-carry adder: carry `0` is falsum, and carry `k + 1` is the majority of the two
operand bits at `k` and the carry at `k` (positions at or above `w` contribute no new
carry). -/
def rippleCarry {w : ℕ} (a b : Fin w → Proposition BVAtom) : ℕ → Proposition BVAtom
  | 0 => (⊥ : Proposition BVAtom)
  | n + 1 =>
    if h : n < w then
      majProp (a ⟨n, h⟩) (b ⟨n, h⟩) (rippleCarry a b n)
    else rippleCarry a b n

/-- **Bitwise equality above position `k`.** `eqAbove a b k` is the conjunction of
`a j ↔ b j` over all positions `j` with `k < j < w`. -/
def eqAbove {w : ℕ} (a b : Fin w → Proposition BVAtom) (k : ℕ) : Proposition BVAtom :=
  ands (((List.finRange w).filter (fun j => decide (k < j.val))).map
    (fun j => iffProp (a j) (b j)))

/-- **Unsigned-less-than comparator circuit.** `ultProp a b` holds exactly when the `w`-bit
vector `a` is strictly below `b` in unsigned order: for some position `k`, `a` has `0` and
`b` has `1` at `k` while all positions above `k` agree. -/
def ultProp {w : ℕ} (a b : Fin w → Proposition BVAtom) : Proposition BVAtom :=
  ors ((List.finRange w).map fun k =>
    ((a k → (⊥ : Proposition BVAtom)) ∧ b k ∧ eqAbove a b k.val))

/-- **Quantifier-free bit-vector terms** over `nVars` variables of width `w`: variables,
constants, addition (modulo `2 ^ w`), and bitwise `∧`, `∨`, `¬`. -/
inductive BVTerm (nVars w : ℕ) where
  /-- Variable `i`. -/
  | var : Fin nVars → BVTerm nVars w
  /-- Constant value. -/
  | const : BitVec w → BVTerm nVars w
  /-- Addition modulo `2 ^ w`. -/
  | add : BVTerm nVars w → BVTerm nVars w → BVTerm nVars w
  /-- Bitwise conjunction. -/
  | and : BVTerm nVars w → BVTerm nVars w → BVTerm nVars w
  /-- Bitwise disjunction. -/
  | or : BVTerm nVars w → BVTerm nVars w → BVTerm nVars w
  /-- Bitwise negation. -/
  | not : BVTerm nVars w → BVTerm nVars w

/-- **Evaluation of a bit-vector term.** Variables read the assignment; `+` is `BitVec`
addition, hence modulo `2 ^ w`; the rest are the bitwise operations. -/
def BVTerm.eval {w nVars : ℕ} : BVTerm nVars w → (Fin nVars → BitVec w) → BitVec w
  | .var i, assign => assign i
  | .const v, _ => v
  | .add s t, assign => s.eval assign + t.eval assign
  | .and s t, assign => s.eval assign &&& t.eval assign
  | .or s t, assign => s.eval assign ||| t.eval assign
  | .not s, assign => ~~~(s.eval assign)

/-- **Bit-blasting of a term.** `BVTerm.bits t j` is the proposition for bit `j` of `t`:
variable bits are distinct propositional variables (`bit (i * w + j)`), constants are
truth or falsum according to their value, addition uses the ripple-carry adder
(`rippleCarry`), and bitwise operations act pointwise. -/
def BVTerm.bits {w nVars : ℕ} : BVTerm nVars w → Fin w → Proposition BVAtom
  | .var i, j => .atom (BVAtom.bit (i.val * w + j.val))
  | .const v, j =>
    if v.toNat.testBit j.val then (⊤ : Proposition BVAtom) else (⊥ : Proposition BVAtom)
  | .add s t, j => xor3Prop (bits s j) (bits t j) (rippleCarry (bits s) (bits t) j.val)
  | .and s t, j => bits s j ∧ bits t j
  | .or s t, j => bits s j ∨ bits t j
  | .not s, j => (bits s j → (⊥ : Proposition BVAtom))

/-- **Quantifier-free bit-vector formulas**: equalities and unsigned `<` comparisons of
terms, closed under `¬`, `∧`, `∨`. -/
inductive BVFormula (nVars w : ℕ) where
  /-- Equality of two terms. -/
  | eq : BVTerm nVars w → BVTerm nVars w → BVFormula nVars w
  /-- Unsigned strictly-less-than of two terms. -/
  | ult : BVTerm nVars w → BVTerm nVars w → BVFormula nVars w
  /-- Negation. -/
  | not : BVFormula nVars w → BVFormula nVars w
  /-- Conjunction. -/
  | and : BVFormula nVars w → BVFormula nVars w → BVFormula nVars w
  /-- Disjunction. -/
  | or : BVFormula nVars w → BVFormula nVars w → BVFormula nVars w

/-- **Evaluation of a bit-vector formula** under an assignment of width-`w` values to the
variables: equality is `BitVec` equality and `<` is unsigned comparison (`BitVec.ult`). -/
def BVFormula.eval {w nVars : ℕ} :
    BVFormula nVars w → (Fin nVars → BitVec w) → Bool
  | .eq s t, assign => s.eval assign == t.eval assign
  | .ult s t, assign => (s.eval assign).ult (t.eval assign)
  | .not φ, assign => !(φ.eval assign)
  | .and φ ψ, assign => φ.eval assign && ψ.eval assign
  | .or φ ψ, assign => φ.eval assign || ψ.eval assign

/-- **Propositional circuit of a formula.** Equalities become the conjunction of the
bitwise bi-implications, unsigned `<` becomes the comparator circuit (`ultProp`), and
the connectives map to their propositional counterparts (negation via implication into
falsum). -/
def BVFormula.circuit {w nVars : ℕ} : BVFormula nVars w → Proposition BVAtom
  | .eq s t =>
    ands ((List.finRange w).map fun j => iffProp (s.bits j) (t.bits j))
  | .ult s t => ultProp (s.bits) (t.bits)
  | .not φ => (circuit φ → (⊥ : Proposition BVAtom))
  | .and φ ψ => circuit φ ∧ circuit ψ
  | .or φ ψ => circuit φ ∨ circuit ψ

/-- **Bit-blasted CNF.** The Tseitin CNF (`tseitinBot`) of the formula's propositional
circuit, with falsum made false. -/
def bitblastCNF {nVars w : ℕ} (φ : BVFormula nVars w) (ι : BVAtom → ℕ) : CNF :=
  Proposition.tseitinBot ι φ.circuit

end

variable {w nVars : ℕ}

/-! ### Evaluation of the circuit gadgets -/

private theorem evalBool_xorProp {v : BVAtom → Bool} (hv : v .bot = false)
    (a b : Proposition BVAtom) :
    (xorProp a b).evalBool v = (a.evalBool v ^^ b.evalBool v) := by
  change ((a.evalBool v || b.evalBool v) && (!(a.evalBool v && b.evalBool v) || v .bot)) = _
  rw [hv]
  cases a.evalBool v <;> cases b.evalBool v <;> rfl

private theorem evalBool_xor3Prop {v : BVAtom → Bool} (hv : v .bot = false)
    (a b c : Proposition BVAtom) :
    (xor3Prop a b c).evalBool v = ((a.evalBool v ^^ b.evalBool v) ^^ c.evalBool v) := by
  rw [xor3Prop, evalBool_xorProp hv, evalBool_xorProp hv]

private theorem evalBool_majProp (v : BVAtom → Bool) (a b c : Proposition BVAtom) :
    (majProp a b c).evalBool v = Bool.atLeastTwo (a.evalBool v) (b.evalBool v) (c.evalBool v) := by
  change ((a.evalBool v && b.evalBool v) || ((a.evalBool v && c.evalBool v) ||
    (b.evalBool v && c.evalBool v))) = _
  cases a.evalBool v <;> cases b.evalBool v <;> cases c.evalBool v <;> rfl

private theorem evalBool_iffProp (v : BVAtom → Bool) (a b : Proposition BVAtom) :
    (iffProp a b).evalBool v = true ↔ a.evalBool v = b.evalBool v := by
  change ((!a.evalBool v || b.evalBool v) && (!b.evalBool v || a.evalBool v)) = true ↔ _
  cases a.evalBool v <;> cases b.evalBool v <;> decide

private theorem evalBool_ands (v : BVAtom → Bool) (l : List (Proposition BVAtom)) :
    (ands l).evalBool v = true ↔ ∀ p ∈ l, p.evalBool v = true := by
  induction l with
  | nil => exact iff_of_true (Bool.not_or_self _) fun _ h => absurd h List.not_mem_nil
  | cons p ps ih =>
    change (p.evalBool v && (ands ps).evalBool v) = true ↔ _
    rw [Bool.and_eq_true, ih, List.forall_mem_cons]

private theorem evalBool_ors {v : BVAtom → Bool} (hv : v .bot = false)
    (l : List (Proposition BVAtom)) :
    (ors l).evalBool v = true ↔ ∃ p ∈ l, p.evalBool v = true := by
  induction l with
  | nil =>
    simp only [ors, List.not_mem_nil, false_and, exists_false, iff_false]
    change ¬v .bot = true
    rw [hv]
    exact Bool.false_ne_true
  | cons p ps ih =>
    change (p.evalBool v || (ors ps).evalBool v) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp only [List.mem_cons, exists_eq_or_imp]

/-! ### Reading bit-vector values from a valuation -/

-- The assignment whose variable `i` has bit `j` equal to the value of the atom `bit (i * w + j)`.
private def decode (v : BVAtom → Bool) (i : Fin nVars) : BitVec w :=
  BitVec.ofFnLE fun j : Fin w => v (.bit (i.val * w + j.val))

private theorem getLsbD_decode (v : BVAtom → Bool) (i : Fin nVars) (j : Fin w) :
    (decode (w := w) v i).getLsbD j = v (.bit (i.val * w + j.val)) := by
  simp [decode]

-- The valuation that gives the atom `bit (i * w + j)` the bit `j` of the value of variable `i`.
private def encode (assign : Fin nVars → BitVec w) : BVAtom → Bool
  | .bot => false
  | .bit n => if h : n / w < nVars then (assign ⟨n / w, h⟩).getLsbD (n % w) else false

private theorem decode_encode (assign : Fin nVars → BitVec w) :
    decode (encode assign) = assign := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have h1 : (i.val * w + j) / w = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (i.val * w + j) % w = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [getLsbD_decode (encode assign) i ⟨j, hj⟩]
  simp only [encode, h1, h2, i.isLt, ↓reduceDIte]

/-! ### Correctness of the bit-blasting -/

-- The ripple-carry carries are the carries of bit-vector addition.
private theorem evalBool_rippleCarry {v : BVAtom → Bool} (hv : v .bot = false)
    {a b : Fin w → Proposition BVAtom} {x y : BitVec w}
    (ha : ∀ j : Fin w, (a j).evalBool v = x.getLsbD j)
    (hb : ∀ j : Fin w, (b j).evalBool v = y.getLsbD j) :
    ∀ n ≤ w, (rippleCarry a b n).evalBool v = BitVec.carry n x y false := by
  intro n
  induction n with
  | zero => intro _; rw [BitVec.carry_zero]; exact hv
  | succ n ih =>
    intro hn
    have h : n < w := hn
    simp only [rippleCarry, h, ↓reduceDIte]
    rw [evalBool_majProp, ha, hb, ih (Nat.le_of_lt h), BitVec.carry_succ]

-- Each bit of a term evaluates to the matching bit of the term's value.
private theorem evalBool_bits {v : BVAtom → Bool} (hv : v .bot = false) (t : BVTerm nVars w) :
    ∀ j : Fin w, (t.bits j).evalBool v = (t.eval (decode v)).getLsbD j := by
  induction t with
  | var i => intro j; exact (getLsbD_decode v i j).symm
  | const c =>
    intro j
    simp only [BVTerm.bits, BVTerm.eval]
    rw [← BitVec.testBit_toNat]
    split
    · rename_i h; rw [h]; exact Bool.not_or_self _
    · rename_i h; rw [Bool.not_eq_true] at h; rw [h]; exact hv
  | add s t ihs iht =>
    intro j
    simp only [BVTerm.bits, BVTerm.eval]
    rw [evalBool_xor3Prop hv, ihs, iht,
      evalBool_rippleCarry hv ihs iht j.val (Nat.le_of_lt j.isLt), BitVec.getLsbD_add j.isLt,
      Bool.xor_assoc]
  | and s t ihs iht =>
    intro j
    simp only [BVTerm.bits, BVTerm.eval]
    rw [BitVec.getLsbD_and, ← ihs, ← iht]
    rfl
  | or s t ihs iht =>
    intro j
    simp only [BVTerm.bits, BVTerm.eval]
    rw [BitVec.getLsbD_or, ← ihs, ← iht]
    rfl
  | not s ihs =>
    intro j
    simp only [BVTerm.bits, BVTerm.eval]
    change (!(s.bits j).evalBool v || v .bot) = _
    rw [hv, Bool.or_false, BitVec.getLsbD_not, ihs, decide_eq_true j.isLt, Bool.true_and]

-- Unsigned `<` holds exactly when, at the most significant position where the two values differ,
-- the first has bit `0` and the second bit `1`.
private theorem ult_iff (x y : BitVec w) :
    x.ult y = true ↔ ∃ k : Fin w, x.getLsbD k = false ∧ y.getLsbD k = true ∧
      ∀ j : Fin w, k < j → x.getLsbD j = y.getLsbD j := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def]
  constructor
  · intro hlt
    classical
    have hex : ∃ j, j < w ∧ x.getLsbD j ≠ y.getLsbD j := by
      by_contra hne
      push Not at hne
      exact absurd hlt (by rw [BitVec.eq_of_getLsbD_eq hne]; exact Nat.lt_irrefl _)
    obtain ⟨j₀, hj₀, hne₀⟩ := hex
    let P : ℕ → Prop := fun j => x.getLsbD j ≠ y.getLsbD j
    let k := Nat.findGreatest P (w - 1)
    have hk : k < w := Nat.lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
    have hPk : P k := Nat.findGreatest_spec (m := j₀) (by omega) hne₀
    have habove : ∀ j, k < j → x.getLsbD j = y.getLsbD j := by
      intro j hj
      by_cases hjw : j < w
      · by_contra h
        exact Nat.findGreatest_is_greatest hj (by omega) h
      · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge y j (by omega)]
    have hcase : x.getLsbD k = false ∧ y.getLsbD k = true := by
      cases hx : x.getLsbD k <;> cases hy : y.getLsbD k
      · exact absurd (hx.trans hy.symm) hPk
      · exact ⟨rfl, rfl⟩
      · exfalso
        have := Nat.lt_of_testBit (n := y.toNat) (m := x.toNat) k
          (by rw [BitVec.testBit_toNat, hy]) (by rw [BitVec.testBit_toNat, hx])
          (fun j hj => by rw [BitVec.testBit_toNat, BitVec.testBit_toNat, habove j hj])
        omega
      · exact absurd (hx.trans hy.symm) hPk
    exact ⟨⟨k, hk⟩, hcase.1, hcase.2, fun j hj => habove j hj⟩
  · rintro ⟨k, hxk, hyk, habove⟩
    refine Nat.lt_of_testBit k (by rw [BitVec.testBit_toNat, hxk])
      (by rw [BitVec.testBit_toNat, hyk]) fun j hj => ?_
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hjw : j < w
    · exact habove ⟨j, hjw⟩ hj
    · rw [BitVec.getLsbD_of_ge x j (by omega), BitVec.getLsbD_of_ge y j (by omega)]

-- The comparator circuit holds exactly when, at some position, the first operand is false and the
-- second true while all higher positions agree.
private theorem evalBool_ultProp {v : BVAtom → Bool} (hv : v .bot = false)
    (a b : Fin w → Proposition BVAtom) :
    (ultProp a b).evalBool v = true ↔ ∃ k : Fin w, (a k).evalBool v = false ∧
      (b k).evalBool v = true ∧ ∀ j : Fin w, k < j → (a j).evalBool v = (b j).evalBool v := by
  rw [ultProp, evalBool_ors hv]
  constructor
  · rintro ⟨p, hp, hpv⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    change ((!(a k).evalBool v || v .bot) && ((b k).evalBool v &&
      (eqAbove a b k.val).evalBool v)) = true at hpv
    rw [hv, Bool.or_false, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hpv
    obtain ⟨h1, h2, h3⟩ := hpv
    refine ⟨k, h1, h2, fun j hj => ?_⟩
    rw [eqAbove, evalBool_ands] at h3
    exact (evalBool_iffProp v _ _).1 (h3 _ (List.mem_map.2
      ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true hj⟩, rfl⟩))
  · rintro ⟨k, h1, h2, h3⟩
    refine ⟨_, List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
    change ((!(a k).evalBool v || v .bot) && ((b k).evalBool v &&
      (eqAbove a b k.val).evalBool v)) = true
    rw [hv, h1, h2, Bool.or_false, Bool.not_false, Bool.true_and, Bool.true_and, eqAbove,
      evalBool_ands]
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact (evalBool_iffProp v _ _).2 (h3 j (of_decide_eq_true (List.mem_filter.1 hj).2))

-- The circuit of a formula evaluates to the formula's value.
private theorem evalBool_circuit {v : BVAtom → Bool} (hv : v .bot = false)
    (φ : BVFormula nVars w) : φ.circuit.evalBool v = φ.eval (decode v) := by
  induction φ with
  | eq s t =>
    apply Bool.eq_iff_iff.mpr
    simp only [BVFormula.circuit, BVFormula.eval, evalBool_ands, List.forall_mem_map,
      List.mem_finRange, true_implies, evalBool_iffProp, evalBool_bits hv, beq_iff_eq]
    constructor
    · intro h
      exact BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
    · intro h j
      rw [h]
  | ult s t =>
    apply Bool.eq_iff_iff.mpr
    rw [BVFormula.circuit, BVFormula.eval, ult_iff, evalBool_ultProp hv]
    simp only [evalBool_bits hv]
  | not φ ih =>
    rw [BVFormula.circuit, BVFormula.eval]
    change (!φ.circuit.evalBool v || v .bot) = _
    rw [hv, Bool.or_false, ih]
  | and φ ψ ihφ ihψ =>
    change (φ.circuit.evalBool v && ψ.circuit.evalBool v) = _
    rw [ihφ, ihψ]
    rfl
  | or φ ψ ihφ ihψ =>
    change (φ.circuit.evalBool v || ψ.circuit.evalBool v) = _
    rw [ihφ, ihψ]
    rfl

set_option linter.unusedVariables false in
/-- **Bit-blasting is equisatisfiable.** Fix a width `w ≥ 1`. Every quantifier-free
bit-vector formula over terms built from variables, constants, addition modulo `2 ^ w`
and bitwise `∧`, `∨`, `¬`, with equality and unsigned `<` comparisons, translates — by
representing each term by `w` propositional variables (`BVTerm.bits`), addition by the
ripple-carry adder circuit (`rippleCarry`), unsigned comparison by the comparator
circuit (`ultProp`), and the resulting circuit by the Tseitin transformation
(`bitblastCNF`, via `Proposition.tseitinBot`) — to a CNF that is satisfiable
(`CNFSat`) if and only if the bit-vector formula holds (`BVFormula.eval`) under some
assignment of width-`w` values. The map `ι` from atoms to variable indices must be
injective; this is the standard hypothesis of the underlying Tseitin
equisatisfiability result (`Cslib.Logic.LegacyPL.Proposition.cnfSat_tseitinBot_iff`).
Source: D. Kroening and O. Strichman, Decision Procedures: An Algorithmic Point of
View, 2nd ed., Springer, 2016, Chapter 6 (Bit Vectors), pp. 135–156. -/
@[nolint unusedArguments]
public theorem bitblasting_equisatisfiable (w nVars : ℕ) (hw : 1 ≤ w)
    (φ : BVFormula nVars w) (ι : BVAtom → ℕ) (hι : Function.Injective ι) :
    CNFSat (bitblastCNF φ ι) ↔
      ∃ assign : Fin nVars → BitVec w, φ.eval assign = true := by
  rw [bitblastCNF, Proposition.cnfSat_tseitinBot_iff hι]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨decode v, (evalBool_circuit hv φ).symm.trans h⟩
  · rintro ⟨assign, h⟩
    refine ⟨encode assign, rfl, ?_⟩
    rw [evalBool_circuit (v := encode assign) rfl, decode_encode]
    exact h

end Cslib.Logic.BitBlastingWanted
