/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Chain
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

set_option autoImplicit false

namespace Cslib.WellBehavedArithmeticCircuitsWanted

open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Complexity
open Cslib.SearchProblemsWanted

/-! Binary magnitudes are little-endian, with zero represented by one zero bit.
Products and lists use the prerequisite's self-delimiting encoding. Circuits store
shared references, never expanded expression trees. We use base-two logarithms
and the standard sup norm on finite real coordinate spaces. These fix conventions
left unspecified by the page; they are representation choices, not extra promises. -/

def readBinary (bits : List Bool) : ℕ := bits.foldr Nat.bit 0

theorem readBinary_bits (n : ℕ) : readBinary n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [readBinary]
  | bit b n h ih => simpa only [Nat.bits_append_bit n b h, readBinary, List.foldr_cons]
      using congrArg (Nat.bit b) ih

def binary (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

local instance : BitstringEncoding ℕ where
  encode := binary
  decode bits := some (readBinary bits)
  decode_encode n := by
    by_cases h : n = 0
    · subst n; rfl
    · simp [binary, h, readBinary_bits]

@[instance_reducible] def encodingVia {α β : Type} [BitstringEncoding β]
    (toCode : α → β) (fromCode : β → Option α)
    (h : ∀ a : α, fromCode (toCode a) = some a) : BitstringEncoding α where
  encode a := bitEncode (toCode a)
  decode bits := (bitDecode bits).bind fromCode
  decode_encode a := by simp [h]

def integerCode : ℤ → Bool × ℕ
  | .ofNat n => (false, n)
  | .negSucc n => (true, n + 1)

local instance : BitstringEncoding ℤ :=
  encodingVia integerCode (fun p => some (if p.1 then -(p.2 : ℤ) else p.2)) (by
    intro z
    cases z <;> simp [integerCode, Int.negSucc_eq])

/-- The numerator and positive denominator of `ℚ` are already reduced. -/
local instance : BitstringEncoding ℚ :=
  encodingVia (fun q : ℚ => (q.num, q.den))
    (fun p : ℤ × ℕ => some (mkRat p.1 p.2)) (by
      intro q
      simp [Rat.mkRat_self])

/-- Magnitude bit length, including one bit for zero; the sign is separate. -/
def bitLength (n : ℕ) : ℕ := max 1 n.size

inductive Operation
  | add | sub | mul | max | min | lt
  deriving DecidableEq

def operationCode : Operation → ℕ
  | .add => 0 | .sub => 1 | .mul => 2 | .max => 3 | .min => 4 | .lt => 5

def readOperation : ℕ → Option Operation
  | 0 => some .add | 1 => some .sub | 2 => some .mul
  | 3 => some .max | 4 => some .min | 5 => some .lt | _ => none

local instance : BitstringEncoding Operation :=
  encodingVia operationCode readOperation (by intro op; cases op <;> rfl)

/-- Inputs and rational constants are vertices, as are the six binary gates. -/
inductive Gate
  | input : ℕ → Gate
  | constant : ℚ → Gate
  | binary : Operation → ℕ → ℕ → Gate
  deriving DecidableEq

abbrev GateCode := ℕ × (ℚ × (Operation × (ℕ × ℕ)))

def gateCode : Gate → GateCode
  | .input i => (0, (0, (.add, (i, 0))))
  | .constant q => (1, (q, (.add, (0, 0))))
  | .binary op i j => (2, (0, (op, (i, j))))

def readGate (p : GateCode) : Option Gate :=
  match p.1 with
  | 0 => some (.input p.2.2.2.1)
  | 1 => some (.constant p.2.1)
  | 2 => some (.binary p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  | _ => none

local instance : BitstringEncoding Gate :=
  encodingVia gateCode readGate (by intro g; cases g <;> rfl)

/-- A finite DAG in topological order; outputs are shared vertex references. -/
structure Circuit where
  inputs : ℕ
  gates : List Gate
  outputs : List ℕ
  deriving DecidableEq

local instance : BitstringEncoding Circuit :=
  encodingVia (fun c : Circuit => (c.inputs, (c.gates, c.outputs)))
    (fun p => some ⟨p.1, p.2.1, p.2.2⟩) (by intro c; rfl)

/-- A circuit is valid when every input gate names an existing input (`j < inputs`), the
operand indices of every binary gate precede the gate, and every output names an existing
gate. -/
def Circuit.Valid (c : Circuit) : Prop :=
  (∀ i : ℕ, ∀ g : Gate, c.gates[i]? = some g →
    match g with
    | .input j => j < c.inputs
    | .constant _ => True
    | .binary _ j k => j < i ∧ k < i) ∧
  ∀ i ∈ c.outputs, i < c.gates.length

/-- Circuit size is the length of its serialized bitstring, including constants. -/
def Circuit.bitSize (c : Circuit) : ℕ := (bitEncode c).length

def Circuit.edge (c : Circuit) (i j : ℕ) : Prop :=
  ∃ op : Operation, ∃ a b : ℕ,
    c.gates[j]? = some (.binary op a b) ∧ (i = a ∨ i = b)

def Circuit.isConstant (c : Circuit) (i : ℕ) : Bool :=
  match c.gates[i]? with
  | some (.constant _) => true
  | _ => false

/-- Only immediate nullary constant operands exempt a multiplication. -/
def Circuit.trueMultiplication (c : Circuit) (i : ℕ) : Bool :=
  match c.gates[i]? with
  | some (.binary .mul a b) => !c.isConstant a && !c.isConstant b
  | _ => false

/-- A nonempty directed path whose last vertex is an output. -/
def Circuit.OutputPath (c : Circuit) (p : List ℕ) : Prop :=
  p.IsChain c.edge ∧ ∃ i ∈ c.outputs, p.getLast? = some i

/-- On every directed path ending at an output, at most `⌊log₂ (bitSize c)⌋` gates are true
multiplications. -/
def Circuit.WellBehaved (c : Circuit) : Prop :=
  ∀ p : List ℕ, c.OutputPath p →
    (p.filter c.trueMultiplication).length ≤ Nat.log 2 c.bitSize

def Operation.evaluate {F : Type} [Field F] [LinearOrder F]
    (op : Operation) (a b : F) : F :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .max => Max.max a b | .min => Min.min a b | .lt => if a < b then 1 else 0

def Gate.evaluate {F : Type} [Field F] [LinearOrder F]
    (x values : List F) (g : Gate) : F :=
  match g with
  | .input i => x.getD i 0
  | .constant q => (q : F)
  | .binary op i j => op.evaluate (values.getD i 0) (values.getD j 0)

/-- All gate values, including dead gates; invalid references have default zero. -/
def Circuit.values {F : Type} [Field F] [LinearOrder F]
    (c : Circuit) (x : List F) : List F :=
  c.gates.foldl (fun values g => values ++ [g.evaluate x values]) []

def Circuit.evaluate {F : Type} [Field F] [LinearOrder F]
    (c : Circuit) (x : List F) : List F :=
  c.outputs.map (fun i => (c.values x).getD i 0)

noncomputable def Circuit.realMap (c : Circuit) (x : Fin c.inputs → ℝ)
    (j : Fin c.outputs.length) : ℝ :=
  (c.evaluate (List.ofFn x)).getD j.val 0

/-- The bound is unary; it has a distinct encoding from binary natural numbers. -/
structure UnaryBound where
  value : ℕ

local instance : BitstringEncoding UnaryBound where
  encode k := List.replicate k.value true
  decode bits := if bits.all id then some ⟨bits.length⟩ else none
  decode_encode k := by simp

/-- Overflow at any gate, with reduced numerator magnitude or denominator too long. -/
def Overflow (c : Circuit) (k : UnaryBound) (x : List ℚ) : Prop :=
  ∃ q ∈ c.values x,
    k.value * (bitEncode x).length < bitLength q.num.natAbs ∨
    k.value * (bitEncode x).length < bitLength q.den

/-- A shared chain of squarings with one real input and one output. -/
def squaringCircuit (n : ℕ) : Circuit :=
  ⟨1, .input 0 :: (List.range n).map (fun i => .binary .mul i i), [n]⟩

/-- An unrestricted-circuit search relation: on an input of length `n`, the unique answer is
the encoding of the output of `squaringCircuit n` at input `2`. -/
noncomputable def squaringSearch : SearchRel :=
  fun input answer => decide
    (answer = bitEncode ((squaringCircuit input.length).evaluate [(2 : ℚ)]))

/-- A circuit on a specified domain with a purported positive Lipschitz bound. -/
structure ContinuousInstance where
  circuit : Circuit
  valid : circuit.Valid
  domain : Set (Fin circuit.inputs → ℝ)
  L : ℚ
  positive : 0 < L

/-- Points `x`, `y` of the instance's domain (any real points) with
`‖f x - f y‖ > L * ‖x - y‖` in the sup norms, where `f` is the circuit's real map and `L` the
purported bound. -/
def Violation (I : ContinuousInstance)
    (x y : Fin I.circuit.inputs → ℝ) : Prop :=
  x ∈ I.domain ∧ y ∈ I.domain ∧
    ‖I.circuit.realMap x - I.circuit.realMap y‖ > (I.L : ℝ) * ‖x - y‖

/-- A finite presentation separates domain and witness serialization from geometry.
The binary header contains the circuit, the rational purported bound, and an opaque
problem-specific payload. `decodePair` may represent any serializable real points. -/
structure ContinuousPresentation where
  ordinary : SearchRel
  decodeInstance : List Bool → Option ContinuousInstance
  binaryHeader : ∀ input : List Bool, ∀ I : ContinuousInstance,
    decodeInstance input = some I → ∃ payload : List Bool,
      bitDecode input = some (I.circuit, (I.L, payload))
  decodePair : (I : ContinuousInstance) → List Bool →
    Option ((Fin I.circuit.inputs → ℝ) × (Fin I.circuit.inputs → ℝ))

def EncodedViolation (P : ContinuousPresentation) (input witness : List Bool) : Prop :=
  ∃ I : ContinuousInstance, P.decodeInstance input = some I ∧
    ∃ x y : Fin I.circuit.inputs → ℝ,
      P.decodePair I witness = some (x, y) ∧ Violation I x y

/-- Ordinary solutions and every encoded violation are accepted. -/
noncomputable def withViolations (P : ContinuousPresentation) : SearchRel :=
  fun input witness => by
    classical
    exact decide (P.ordinary input witness = true ∨ EncodedViolation P input witness)

/-- Explicit witnesses for the prerequisite's search reduction, with violation
preservation imposed on that very same answer map. -/
structure PromisePreservingReduction (P Q : ContinuousPresentation) where
  A : List Bool → List Bool
  B : List Bool × List Bool → Option (List Bool)
  polyA : IsPolyTime A
  polyB : IsPolyTime B
  correct : ∀ input : List Bool,
    ((∀ w : List Bool, withViolations Q (A input) w = false) →
      ∀ z : List Bool, withViolations P input z = false) ∧
    ∀ w : List Bool, withViolations Q (A input) w = true →
      (((∃ z : List Bool, withViolations P input z = true) →
        ∃ z : List Bool, B (input, w) = some z ∧ withViolations P input z = true) ∧
      ((∀ z : List Bool, withViolations P input z = false) → B (input, w) = none))
  violations : ∀ input w : List Bool, EncodedViolation Q (A input) w →
    ∃ z : List Bool, B (input, w) = some z ∧ EncodedViolation P input z

/-- Algorithms and their contracts for the circuit and violation conventions: a
polynomial-time decider of validity together with well-behavedness; a polynomial-time
evaluator, exact on valid well-behaved circuits with correctly sized rational inputs; real
evaluation of correctly sized rational inputs agreeing with rational evaluation on valid circuits;
a polynomial-time decider of overflow on valid circuits with correctly sized rational inputs; the
squaring-circuit facts (validity,
the value `x ^ (2 ^ n)`, and the bit length `2 ^ n + 1` of the numerator at `2`) and
`squaringSearch ∉ FNP`; acceptance of encoded violations; failure of the `L`-Lipschitz bound on
the domain exactly when a violation exists; promise-preserving reductions being search
reductions that preserve violations; and `withViolations P` being in TFNP exactly when it is in
FNP and total. -/
structure CircuitAlgorithmsAndConventions where
  check : Circuit → Bool
  check_poly : IsPolyTimeWithEncoding
    (BitstringEncoding.toEncoding (α := Circuit))
    (BitstringEncoding.toEncoding (α := Bool)) check
  check_correct : ∀ c : Circuit, check c = true ↔ c.Valid ∧ c.WellBehaved
  evaluate : Circuit × List ℚ → Option (List ℚ)
  evaluate_poly : IsPolyTimeWithEncoding
    (BitstringEncoding.toEncoding (α := Circuit × List ℚ))
    (BitstringEncoding.toEncoding (α := Option (List ℚ))) evaluate
  evaluate_correct : ∀ c : Circuit, ∀ x : List ℚ,
    c.Valid → c.WellBehaved → x.length = c.inputs →
      evaluate (c, x) = some (c.evaluate x)
  evaluate_exact : ∀ c : Circuit, ∀ x : List ℚ,
    c.Valid → x.length = c.inputs →
      c.evaluate (x.map (fun q : ℚ => (q : ℝ))) =
        (c.evaluate x).map (fun q : ℚ => (q : ℝ))
  overflow : (Circuit × UnaryBound) × List ℚ → Bool
  overflow_poly : IsPolyTimeWithEncoding
    (BitstringEncoding.toEncoding (α := (Circuit × UnaryBound) × List ℚ))
    (BitstringEncoding.toEncoding (α := Bool)) overflow
  overflow_correct : ∀ c : Circuit, ∀ k : UnaryBound, ∀ x : List ℚ,
    c.Valid → x.length = c.inputs → (overflow ((c, k), x) = true ↔ Overflow c k x)
  squaring_valid : ∀ n : ℕ, (squaringCircuit n).Valid
  squaring_value : ∀ n : ℕ, ∀ x : ℚ,
    (squaringCircuit n).evaluate [x] = [x ^ (2 ^ n)]
  squaring_bits : ∀ n : ℕ,
    bitLength (((squaringCircuit n).evaluate [(2 : ℚ)]).getD 0 0).num.natAbs = 2 ^ n + 1
  squaring_not_fnp : squaringSearch ∉ FNP
  violation_acceptance : ∀ P : ContinuousPresentation, ∀ input witness : List Bool,
    EncodedViolation P input witness → withViolations P input witness = true
  geometric_characterization : ∀ I : ContinuousInstance,
    ¬ LipschitzOnWith ⟨(I.L : ℝ), by exact_mod_cast le_of_lt I.positive⟩
      I.circuit.realMap I.domain ↔
      ∃ x y : Fin I.circuit.inputs → ℝ, Violation I x y
  reduction_is_search_red : ∀ P Q : ContinuousPresentation,
    PromisePreservingReduction P Q → SearchRed (withViolations P) (withViolations Q)
  reduction_preserves : ∀ P Q : ContinuousPresentation,
    ∀ r : PromisePreservingReduction P Q, ∀ input w : List Bool,
      EncodedViolation Q (r.A input) w →
        ∃ z : List Bool, r.B (input, w) = some z ∧ EncodedViolation P input z
  total_search_membership : ∀ P : ContinuousPresentation,
    withViolations P ∈ TFNP ↔ withViolations P ∈ FNP ∧
      ∀ input : List Bool, ∃ witness : List Bool, withViolations P input witness = true

/-- **Well-behaved arithmetic circuits and violation conventions.** Construct a
polynomial-time well-behavedness checker and an exact rational-output evaluator,
with polynomial time measured by the canonical multi-stack Turing-machine
predicate on serialized bits. Output-path bounds permit pruning dead gates; the
evaluator is required to return outputs, not all intermediate values. Supply the
unary-bound overflow verifier for unrestricted circuits, the chained-squaring
bit-growth obstruction to FNP, and the Lipschitz violation and promise-preserving
search-reduction contracts. Instances may compute discontinuous maps, including
through comparison gates; positivity does not assert the purported bound is valid.
Binary circuit and rational encodings, base-two logarithms, sup norms, and the
separate finite witness interface are specified above. FNP balance and verification,
and TFNP totality, remain independent requirements.

Sources: J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani,
"The Complexity of Gradient Descent: CLS = PPAD ∩ PLS", STOC 2021;
Journal of the ACM 70(1), 2023, https://arxiv.org/abs/2011.01929;
C. Daskalakis and C. H. Papadimitriou, "Continuous Local Search", SODA 2011. -/
public def_wanted wellBehavedCircuitAlgorithms : CircuitAlgorithmsAndConventions

end Cslib.WellBehavedArithmeticCircuitsWanted
