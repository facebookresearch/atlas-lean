/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Rank-1 constraint systems

A rank-1 constraint system (R1CS) structure is a tuple `(m, n, ℓ, A, B, C)` with
`A, B, C ∈ F^{m×n}` and `ℓ < n`. An instance is `x ∈ F^ℓ` and a witness is `W ∈ F^{n-ℓ-1}`.
With `z = (W, 1, x) ∈ F^n`, the pair `(x, W)` is satisfying iff `(A z) ∘ (B z) = C z`, where `∘`
is the entrywise (Hadamard) product. Vectors in `F^k` are functions `Fin k → F`, so `∘` is the
pointwise product `*` of functions. Kothapalli, Setty and Tzialla take `F` to be a finite
field; the definitions here use only the operations they need.

Every arithmetic circuit with `k` inputs and `m` multiplication gates is expressed by an R1CS
with `m` constraints and `k + m + 1` variables, one for each of its wires when the wires are
counted as the constant wire `1`, the `k` input wires and the `m` output wires of the
multiplication gates (`R1CS.exists_of_arithmeticCircuit`).

R1CS satisfiability over `F` is also given as a decision problem on bitstrings
(`r1csSatDec`): field elements are written as natural numbers by a fixed injective encoding
`e : F ↪ ℕ`, and a structure with an instance as the tuple `(m, n, ℓ, A, B, C, x)`, each matrix
as the list of its rows.

## References

* Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
  from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR
  posts for CRYPTO 2022.
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Crypto.Protocols

open Matrix

/-- **R1CS structure.** Let $F$ be a type. A rank-1 constraint system (R1CS) structure over $F$ is a
tuple $(m, n, \ell, A, B, C)$ of natural numbers $m, n, \ell$ with $\ell < n$ and matrices
$A, B, C \in F^{m \times n}$. No other bound is assumed: $m = 0$, where the three matrices have
no rows, $\ell = 0$ and $n = \ell + 1$, the least $n$ allowed, are all included.

Source: Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for
CRYPTO 2022: Section 4.1, Definition 10, p. 371. There the three matrices are square,
$A, B, C \in F^{m \times m}$ with $m > \ell$, over a finite field, and the source's $n$ is a bound
on the number of nonzero entries of each matrix; the shape $F^{m \times n}$ with $\ell < n$ is
chosen here. -/
structure R1CS (F : Type*) where
  /-- The number $m$ of constraints, the rows of $A$, $B$ and $C$. -/
  m : ℕ
  /-- The number $n$ of variables, the columns of $A$, $B$ and $C$. -/
  n : ℕ
  /-- The length $\ell$ of an instance. -/
  ℓ : ℕ
  /-- The first matrix $A \in F^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) F
  /-- The second matrix $B \in F^{m \times n}$. -/
  B : Matrix (Fin m) (Fin n) F
  /-- The third matrix $C \in F^{m \times n}$. -/
  C : Matrix (Fin m) (Fin n) F
  /-- The instance length is less than the number of variables: $\ell < n$. -/
  ℓ_lt_n : ℓ < n

namespace R1CS

variable {F : Type*}

/-- **R1CS instance.** Let $F$ be a type. An instance of an R1CS structure $(m, n, \ell, A, B, C)$
over $F$ is a vector $x \in F^{\ell}$, given by its entries $x_j \in F$ for $j < \ell$. For
$\ell = 0$ the only instance is the empty vector.

Source: Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for
CRYPTO 2022: Section 4.1, Definition 10, p. 371, where an instance is likewise a vector
$x \in F^{\ell}$. -/
abbrev Instance (S : R1CS F) : Type _ :=
  Fin S.ℓ → F

/-- **R1CS witness.** Let $F$ be a type. A witness for an R1CS structure $(m, n, \ell, A, B, C)$
over $F$ is a vector $W \in F^{n - \ell - 1}$, given by its entries $W_i \in F$ for
$i < n - \ell - 1$. With $\ell < n$, the natural-number difference $n - \ell - 1$ is not truncated.
For $n = \ell + 1$ the only witness is the empty vector.

Source: Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for
CRYPTO 2022: Section 4.1, Definition 10, p. 371, where a witness lies in $F^{m - \ell - 1}$ for the
size $m$ of the square matrices; with matrices of size $m \times n$ here, it lies in
$F^{n - \ell - 1}$. -/
abbrev Witness (S : R1CS F) : Type _ :=
  Fin (S.n - S.ℓ - 1) → F

/-- **Length of $(W, 1, x)$.** Let $F$ be a type. For every R1CS structure $(m, n, \ell, A, B, C)$
over $F$, which has $\ell < n$, $n = (n - \ell - 1) + (\ell + 1)$, where $-$ is truncated
subtraction of natural numbers.

Source: derived here. -/
theorem n_eq_sub_add (S : R1CS F) : S.n = S.n - S.ℓ - 1 + (S.ℓ + 1) := by
  have := S.ℓ_lt_n
  omega

/-- **The vector $z = (W, 1, x)$.** Let $F$ be a type with a distinguished element $1$. For an R1CS
structure $(m, n, \ell, A, B, C)$ over $F$, an instance $x \in F^{\ell}$ and a witness
$W \in F^{n - \ell - 1}$, the vector $z = (W, 1, x) \in F^n$ lists the entries of $W$, then the
entry $1$, then the entries of $x$: with indices from $0$, $z_i = W_i$ for $i < n - \ell - 1$,
$z_{n - \ell - 1} = 1$ and $z_{n - \ell + j} = x_j$ for $j < \ell$. For $\ell = 0$ the instance is
empty and $z = (W, 1)$; for $n = \ell + 1$ the witness is empty and $z = (1, x)$.

Source: Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for
CRYPTO 2022: Section 4.1, Definition 10, p. 371, where the vector is $Z = (W, x, 1)$; the order
$(W, 1, x)$ is chosen here. -/
def z [One F] (S : R1CS F) (x : S.Instance) (W : S.Witness) : Fin S.n → F :=
  Fin.append W (Fin.cons 1 x) ∘ Fin.cast S.n_eq_sub_add

/-- **Witness entries of $z$.** Let $F$ be a type with a distinguished element $1$. For an R1CS
structure $(m, n, \ell, A, B, C)$ over $F$, an instance $x$, a witness $W$ and an index
$i < n - \ell - 1$, the entry $i$ of $z = (W, 1, x)$ is $W_i$.

Source: derived here. -/
theorem z_apply_of_lt [One F] (S : R1CS F) (x : S.Instance) (W : S.Witness) (i : Fin S.n)
    (h : (i : ℕ) < S.n - S.ℓ - 1) : S.z x W i = W ⟨i, h⟩ := by
  have hi : Fin.cast S.n_eq_sub_add i = Fin.castAdd (S.ℓ + 1) ⟨i, h⟩ := Fin.ext rfl
  simp only [z, Function.comp_apply, hi, Fin.append_left]

/-- **The entry $1$ of $z$.** Let $F$ be a type with a distinguished element $1$. For an R1CS
structure $(m, n, \ell, A, B, C)$ over $F$, an instance $x$ and a witness $W$, the entry
$n - \ell - 1$ of $z = (W, 1, x)$ is $1$.

Source: derived here. -/
theorem z_apply_eq_one [One F] (S : R1CS F) (x : S.Instance) (W : S.Witness) (i : Fin S.n)
    (h : (i : ℕ) = S.n - S.ℓ - 1) : S.z x W i = 1 := by
  have hi : Fin.cast S.n_eq_sub_add i = Fin.natAdd (S.n - S.ℓ - 1) (0 : Fin (S.ℓ + 1)) :=
    Fin.ext (by simp [h])
  simp only [z, Function.comp_apply, hi, Fin.append_right, Fin.cons_zero]

/-- **Instance entries of $z$.** Let $F$ be a type with a distinguished element $1$. For an R1CS
structure $(m, n, \ell, A, B, C)$ over $F$, an instance $x$, a witness $W$ and $j < \ell$, the entry
$n - \ell + j$ of $z = (W, 1, x)$ is $x_j$.

Source: derived here. -/
theorem z_apply_eq_instance [One F] (S : R1CS F) (x : S.Instance) (W : S.Witness) (j : Fin S.ℓ)
    (i : Fin S.n) (h : (i : ℕ) = S.n - S.ℓ + j) : S.z x W i = x j := by
  have := S.ℓ_lt_n
  have hi : Fin.cast S.n_eq_sub_add i = Fin.natAdd (S.n - S.ℓ - 1) j.succ :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
  simp only [z, Function.comp_apply, hi, Fin.append_right, Fin.cons_succ]

/-- **Satisfying pair.** Let $F$ be a non-associative semiring: a commutative additive monoid with
$0$ and a multiplication with $1$ that distributes over addition and has $0$ as an absorbing
element, not necessarily associative. For an R1CS structure $(m, n, \ell, A, B, C)$ over $F$, an
instance $x \in F^{\ell}$ and a witness $W \in F^{n - \ell - 1}$, the pair $(x, W)$ is satisfying
iff $(Az) \circ (Bz) = Cz$ for $z = (W, 1, x)$, where $\circ$ is the entrywise (Hadamard) product,
that is, $(Az)_i \, (Bz)_i = (Cz)_i$ for every $i < m$. The cases $\ell = 0$, with the empty
instance, and $n = \ell + 1$, with the empty witness, are included. For $m = 0$ there is no
condition, and every pair $(x, W)$ is satisfying.

Source: Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for
CRYPTO 2022: Section 4.1, Definition 10, p. 371, which states this condition for $Z = (W, x, 1)$;
the order $(W, 1, x)$ of $z$ is chosen here. -/
def IsSatisfying [NonAssocSemiring F] (S : R1CS F) (x : S.Instance) (W : S.Witness) : Prop :=
  (S.A *ᵥ S.z x W) * (S.B *ᵥ S.z x W) = S.C *ᵥ S.z x W

/-- **Satisfying pairs, entry by entry.** Let $F$ be a non-associative semiring: a commutative
additive monoid with $0$ and a multiplication with $1$ that distributes over addition and has $0$ as
an absorbing element, not necessarily associative. For an R1CS structure $(m, n, \ell, A, B, C)$
over $F$, an instance $x$ and a witness $W$, the pair $(x, W)$ is satisfying iff
$(Az)_i \, (Bz)_i = (Cz)_i$ for every $i < m$, where $z = (W, 1, x)$.

Source: derived here, as the entrywise form of the satisfaction condition of Abhiram Kothapalli,
Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments from Folding Schemes*,
CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for CRYPTO 2022:
Section 4.1, Definition 10, p. 371. -/
theorem isSatisfying_iff [NonAssocSemiring F] (S : R1CS F) (x : S.Instance) (W : S.Witness) :
    S.IsSatisfying x W ↔
      ∀ i, (S.A *ᵥ S.z x W) i * (S.B *ᵥ S.z x W) i = (S.C *ᵥ S.z x W) i :=
  funext_iff

instance [NonAssocSemiring F] [DecidableEq F] (S : R1CS F) (x : S.Instance) (W : S.Witness) :
    Decidable (S.IsSatisfying x W) :=
  inferInstanceAs (Decidable (_ = _))

/-- **Code tuples of R1CS.** The tuples $(m, n, \ell, A', B', C', x')$ of three natural numbers
$m, n, \ell$, three lists $A', B', C'$ of lists of natural numbers and one list $x'$ of natural
numbers. The code of an R1CS structure with an instance is such a tuple.

Source: derived here. -/
abbrev Code : Type :=
  ℕ × ℕ × ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ) × List ℕ

/-- **Code of an R1CS structure with an instance.** Let $F$ be a type. For an injective encoding
$e : F \hookrightarrow \mathbb{N}$ of the elements of $F$, the code of an R1CS structure
$(m, n, \ell, A, B, C)$ over $F$ with an instance $x \in F^{\ell}$ is the tuple
$(m, n, \ell, A', B', C', x')$ with $x' = (e(x_0), \dots, e(x_{\ell - 1}))$ and, for each
$M \in \{A, B, C\}$, $M'$ the list of the $m$ rows of $M$ in order, row $i$ being the list
$(e(M_{i,0}), \dots, e(M_{i,n-1}))$.

Source: derived here. -/
def code (e : F ↪ ℕ) (S : R1CS F) (x : S.Instance) : Code :=
  (S.m, S.n, S.ℓ, List.ofFn (fun i => List.ofFn fun j => e (S.A i j)),
    List.ofFn (fun i => List.ofFn fun j => e (S.B i j)),
    List.ofFn (fun i => List.ofFn fun j => e (S.C i j)), List.ofFn fun j => e (x j))

/-! ### Arithmetic circuits as R1CS -/

section Circuit

open Cslib.Complexity.Algebraic

variable [Ring F] {k : ℕ} {ι : Type*}

/-- The first operand of an arithmetic gate. -/
private def gateLeft {A : Type*} {n : ℕ} : ArithmeticGate F A n → ArithmeticOperand F A n
  | .add a _ | .sub a _ | .mul a _ => a

/-- The second operand of an arithmetic gate. -/
private def gateRight {A : Type*} {n : ℕ} : ArithmeticGate F A n → ArithmeticOperand F A n
  | .add _ b | .sub _ b | .mul _ b => b

/-- The linear form in the variables `Fin N` of an operand: a constant `a` is `a` times the
variable `one`, an input `j` is the variable `input j`, and a node `j` has the form `prev j`. -/
private def operandForm {N n : ℕ} (one : Fin N) (input : Fin k → Fin N)
    (prev : Fin n → Fin N → F) : ArithmeticOperand F (Fin k) n → Fin N → F
  | .constant a => Pi.single one a
  | .input j => Pi.single (input j) 1
  | .node j => prev j

/-- The linear form of a gate: the sum or difference of its operands' forms, or, for a
multiplication, the variable `slot` that holds its value. -/
private def gateForm {N n : ℕ} (one : Fin N) (input : Fin k → Fin N) (slot : Fin N)
    (prev : Fin n → Fin N → F) : ArithmeticGate F (Fin k) n → Fin N → F
  | .add a b => operandForm one input prev a + operandForm one input prev b
  | .sub a b => operandForm one input prev a - operandForm one input prev b
  | .mul _ _ => Pi.single slot 1

/-- The linear forms of the gates of a circuit, gate by gate. -/
private def nodeForm {N : ℕ} (c : ArithmeticCircuit F (Fin k) ι) (one : Fin N)
    (input : Fin k → Fin N) (slot : Fin c.size → Fin N) (i : Fin c.size) : Fin N → F :=
  gateForm one input (slot i)
    (fun j => nodeForm c one input slot ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (c.gate i)
termination_by i.val
decreasing_by exact j.isLt

private theorem operandForm_dotProduct {N n : ℕ} {one : Fin N} {input : Fin k → Fin N}
    {prev : Fin n → Fin N → F} {a : Fin k → F} {computed : Fin n → F} {v : Fin N → F}
    (hone : v one = 1) (hinput : ∀ j, v (input j) = a j)
    (hprev : ∀ j, prev j ⬝ᵥ v = computed j) (o : ArithmeticOperand F (Fin k) n) :
    operandForm one input prev o ⬝ᵥ v = o.evaluate a computed := by
  cases o with
  | constant b => simp [operandForm, ArithmeticOperand.evaluate, hone]
  | input j => simp [operandForm, ArithmeticOperand.evaluate, hinput]
  | node j => simp [operandForm, ArithmeticOperand.evaluate, hprev]

/-- If the variable of every multiplication gate holds the gate's value whenever the earlier
gates' forms are right, then every gate's form gives the gate's value. -/
private theorem nodeForm_dotProduct (c : ArithmeticCircuit F (Fin k) ι) {N : ℕ} {one : Fin N}
    {input : Fin k → Fin N} {slot : Fin c.size → Fin N} {a : Fin k → F} {v : Fin N → F}
    (hone : v one = 1) (hinput : ∀ j, v (input j) = a j)
    (hmul : ∀ (i : Fin c.size) (x y : ArithmeticOperand F (Fin k) i), c.gate i = .mul x y →
      (∀ j : Fin c.size, j < i → nodeForm c one input slot j ⬝ᵥ v = c.evaluateNode a j) →
      v (slot i) = c.evaluateNode a i)
    (i : Fin c.size) : nodeForm c one input slot i ⬝ᵥ v = c.evaluateNode a i := by
  suffices h : ∀ n (i : Fin c.size), i.val < n →
      nodeForm c one input slot i ⬝ᵥ v = c.evaluateNode a i from h _ i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi
    have hprev : ∀ j : Fin i.val,
        nodeForm c one input slot ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ ⬝ᵥ v =
          c.evaluateNode a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ :=
      fun j => ih _ (by simp only; omega)
    rw [nodeForm.eq_1, ArithmeticCircuit.evaluateNode.eq_1]
    generalize hg : c.gate i = g
    cases g with
    | add x y =>
      simp only [gateForm, add_dotProduct, ArithmeticGate.evaluate,
        operandForm_dotProduct hone hinput hprev]
    | sub x y =>
      simp only [gateForm, sub_dotProduct, ArithmeticGate.evaluate,
        operandForm_dotProduct hone hinput hprev]
    | mul x y =>
      have key := hmul i x y hg (fun j hj => ih j (by omega))
      rw [ArithmeticCircuit.evaluateNode.eq_1, hg] at key
      simpa [gateForm] using key

/-- The variable of the constant `1` among the `k + m + 1` variables: variable `m`. -/
private def oneVar (k m : ℕ) : Fin (k + m + 1) :=
  ⟨m, by omega⟩

/-- The variable of input `j < k`: variable `m + 1 + j`. -/
private def inputVar (k m : ℕ) (j : Fin k) : Fin (k + m + 1) :=
  ⟨m + 1 + j, by omega⟩

/-- The variable of the multiplication gate numbered `t < m`: variable `t`. -/
private def witnessVar (k m : ℕ) (t : Fin m) : Fin (k + m + 1) :=
  ⟨t, by omega⟩

open Classical in
/-- The variable that holds the value of gate `i`: for a multiplication gate, the variable of
its number under `e`; for any other gate, unused. -/
private noncomputable def mulSlot (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) (i : Fin c.size) :
    Fin (k + m + 1) :=
  if h : ∃ x y, c.gate i = .mul x y then witnessVar k m (e ⟨i, h⟩) else oneVar k m

/-- The linear forms of the gates of a circuit for the numbering `e` of its multiplication
gates. -/
private noncomputable def circuitForm (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) :
    Fin c.size → Fin (k + m + 1) → F :=
  nodeForm c (oneVar k m) (inputVar k m) (mulSlot c e)

/-- The linear form of the first operand of gate `i`. -/
private noncomputable def leftForm (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) (i : Fin c.size) :
    Fin (k + m + 1) → F :=
  operandForm (oneVar k m) (inputVar k m)
    (fun j => circuitForm c e ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (gateLeft (c.gate i))

/-- The linear form of the second operand of gate `i`. -/
private noncomputable def rightForm (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) (i : Fin c.size) :
    Fin (k + m + 1) → F :=
  operandForm (oneVar k m) (inputVar k m)
    (fun j => circuitForm c e ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (gateRight (c.gate i))

/-- The R1CS of a circuit for the numbering `e` of its multiplication gates: constraint `t`
says that the variable of the gate numbered `t` is the product of the linear forms of its two
operands. -/
private noncomputable abbrev circuitR1CS (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) : R1CS F where
  m := m
  n := k + m + 1
  ℓ := k
  A := Matrix.of fun t => leftForm c e (e.symm t)
  B := Matrix.of fun t => rightForm c e (e.symm t)
  C := Matrix.of fun t => Pi.single (witnessVar k m t) 1
  ℓ_lt_n := by omega

/-- In the variables of `circuitR1CS`, the forms of the gates of a multiplication gate's
operands give their values, provided the earlier gates' forms do. -/
private theorem leftForm_rightForm_dotProduct (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) {a : Fin k → F}
    {v : Fin (k + m + 1) → F} (hone : v (oneVar k m) = 1)
    (hinput : ∀ j, v (inputVar k m j) = a j) (i : Fin c.size)
    (x y : ArithmeticOperand F (Fin k) i) (hg : c.gate i = .mul x y)
    (hprev : ∀ j : Fin c.size, j < i → circuitForm c e j ⬝ᵥ v = c.evaluateNode a j) :
    leftForm c e i ⬝ᵥ v * rightForm c e i ⬝ᵥ v = c.evaluateNode a i := by
  have hprev' : ∀ j : Fin i.val, circuitForm c e ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ ⬝ᵥ v =
      c.evaluateNode a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ :=
    fun j => hprev _ (Fin.mk_lt_of_lt_val j.isLt)
  rw [leftForm, rightForm, hg, ArithmeticCircuit.evaluateNode.eq_1, hg]
  simp only [gateLeft, gateRight, operandForm_dotProduct hone hinput hprev',
    ArithmeticGate.evaluate]

/-- The form of a multiplication gate is its variable. -/
private theorem circuitForm_of_mul (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m) (i : Fin c.size)
    (x y : ArithmeticOperand F (Fin k) i) (hg : c.gate i = .mul x y) :
    circuitForm c e i = Pi.single (witnessVar k m (e ⟨i, x, y, hg⟩)) 1 := by
  have hgate : ∀ prev : Fin i.val → Fin (k + m + 1) → F,
      gateForm (oneVar k m) (inputVar k m) (mulSlot c e i) prev (c.gate i) =
        Pi.single (mulSlot c e i) 1 := by
    intro prev
    rw [hg]
    rfl
  rw [circuitForm, nodeForm.eq_1, hgate, mulSlot, dite_eq_left ⟨x, y, hg⟩]

private theorem circuitR1CS_A_mulVec (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m)
    (v : Fin (circuitR1CS c e).n → F) (t : Fin m) :
    ((circuitR1CS c e).A *ᵥ v) t = leftForm c e (e.symm t) ⬝ᵥ v :=
  rfl

private theorem circuitR1CS_B_mulVec (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m)
    (v : Fin (circuitR1CS c e).n → F) (t : Fin m) :
    ((circuitR1CS c e).B *ᵥ v) t = rightForm c e (e.symm t) ⬝ᵥ v :=
  rfl

private theorem circuitR1CS_C_mulVec (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (e : {i : Fin c.size // ∃ x y, c.gate i = .mul x y} ≃ Fin m)
    (v : Fin (circuitR1CS c e).n → F) (t : Fin m) :
    ((circuitR1CS c e).C *ᵥ v) t = v (witnessVar k m t) := by
  change Pi.single (witnessVar k m t) (1 : F) ⬝ᵥ v = v (witnessVar k m t)
  rw [single_dotProduct, one_mul]

/-- **Arithmetic circuits are expressed by R1CS.** Let $F$ be a ring and let $c$ be an arithmetic
circuit over $F$ with inputs $a = (a_0, \dots, a_{k-1}) \in F^k$, outputs indexed by a type $\iota$
and $m$ multiplication gates (gates that multiply two operands, also when an operand is a constant).
Count as the wires of $c$ the constant wire $1$, the $k$ input wires and the output wires of its $m$
multiplication gates, $k + m + 1$ wires in all (constant operands, additions and subtractions add no
wire). Then there are an R1CS structure $(m', n, \ell, A, B, C)$ over $F$ with $m' = m$ constraints,
$n = k + m + 1$ variables and $\ell = k$, a bijection $\sigma$ from $\{0, \dots, m - 1\}$ onto the
multiplication gates of $c$, and a matrix $O \in F^{\iota \times n}$ such that for every input
$a \in F^k$, taken as the instance: a witness $W \in F^{m}$ makes $(a, W)$ satisfying if and only if
$W_t$ is the value at $a$ of the gate $\sigma(t)$ for every $t < m$; and the outputs of $c$ at $a$
are $O z$ for $z = (W, 1, a)$ with that witness $W$.

Source: derived here, after Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive
Zero-Knowledge Arguments from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the
version the IACR posts for CRYPTO 2022: Section 1, p. 361, and Section 4.1, p. 371, which describe
R1CS as generalizing arithmetic circuit satisfiability. The source states no such correspondence
and no count of wires. -/
theorem exists_of_arithmeticCircuit (c : ArithmeticCircuit F (Fin k) ι) {m : ℕ}
    (hm : Nat.card {i : Fin c.size // ∃ x y, c.gate i = .mul x y} = m) :
    ∃ (S : R1CS F) (h : S.ℓ = k)
      (σ : Fin (S.n - S.ℓ - 1) ≃ {i : Fin c.size // ∃ x y, c.gate i = .mul x y})
      (O : Matrix ι (Fin S.n) F),
      S.m = m ∧ S.n = k + m + 1 ∧
      ∀ a : Fin k → F,
        (∀ W : S.Witness, S.IsSatisfying (a ∘ Fin.cast h) W ↔
          W = fun t => c.evaluateNode a (σ t)) ∧
        c.evaluate a = O *ᵥ S.z (a ∘ Fin.cast h) (fun t => c.evaluateNode a (σ t)) := by
  let e := Finite.equivFinOfCardEq hm
  have hlen : (circuitR1CS c e).n - (circuitR1CS c e).ℓ - 1 = m := by
    change k + m + 1 - k - 1 = m
    omega
  refine ⟨circuitR1CS c e, rfl, (finCongr hlen).trans e.symm,
    Matrix.of fun b => operandForm (oneVar k m) (inputVar k m) (circuitForm c e) (c.output b),
    rfl, rfl, fun a => ?_⟩
  -- The entries of `z` at the variables of the constant, the inputs and the gates.
  have hone : ∀ W : (circuitR1CS c e).Witness,
      (circuitR1CS c e).z (a ∘ Fin.cast rfl) W (oneVar k m) = 1 := fun W =>
    z_apply_eq_one _ _ W _ (by change m = k + m + 1 - k - 1; omega)
  have hinput : ∀ (W : (circuitR1CS c e).Witness) (j : Fin k),
      (circuitR1CS c e).z (a ∘ Fin.cast rfl) W (inputVar k m j) = a j := fun W j =>
    z_apply_eq_instance _ _ W j _ (by change m + 1 + j = k + m + 1 - k + j; omega)
  have hwit : ∀ (W : (circuitR1CS c e).Witness) (t : Fin m),
      (circuitR1CS c e).z (a ∘ Fin.cast rfl) W (witnessVar k m t) =
        W (finCongr hlen.symm t) := fun W t =>
    z_apply_of_lt _ _ W _ (by change (t : ℕ) < k + m + 1 - k - 1; omega)
  -- The gate values, numbered by `σ`, make every gate's form give its value.
  have hforms₀ : ∀ i, circuitForm c e i ⬝ᵥ (circuitR1CS c e).z (a ∘ Fin.cast rfl)
      (fun t => c.evaluateNode a ((finCongr hlen).trans e.symm t)) = c.evaluateNode a i := by
    refine nodeForm_dotProduct c (hone _) (hinput _) (fun i x y hg _ => ?_)
    rw [mulSlot, dite_eq_left ⟨x, y, hg⟩, hwit]
    simp
  refine ⟨fun W => ⟨fun hW => ?_, fun hW => ?_⟩, ?_⟩
  · -- A satisfying witness holds the gate values.
    have hsat := (isSatisfying_iff _ _ W).1 hW
    have hforms : ∀ i,
        circuitForm c e i ⬝ᵥ (circuitR1CS c e).z (a ∘ Fin.cast rfl) W = c.evaluateNode a i := by
      refine nodeForm_dotProduct c (hone W) (hinput W) (fun i x y hg hprev => ?_)
      have ht := hsat (e ⟨i, x, y, hg⟩)
      rw [circuitR1CS_A_mulVec, circuitR1CS_B_mulVec, circuitR1CS_C_mulVec,
        Equiv.symm_apply_apply] at ht
      rw [mulSlot, dite_eq_left ⟨x, y, hg⟩, ← ht]
      exact leftForm_rightForm_dotProduct c e (hone W) (hinput W) i x y hg hprev
    funext t
    obtain ⟨x, y, hg⟩ := ((finCongr hlen).trans e.symm t).2
    have hval := hforms ((finCongr hlen).trans e.symm t)
    rw [circuitForm_of_mul c e _ x y hg, single_dotProduct, one_mul, hwit] at hval
    rw [← hval]
    congr 1
    ext
    simp
  · -- The gate values satisfy every constraint.
    subst hW
    rw [isSatisfying_iff]
    intro t
    obtain ⟨x, y, hg⟩ := (e.symm t).2
    rw [circuitR1CS_A_mulVec, circuitR1CS_B_mulVec, circuitR1CS_C_mulVec,
      leftForm_rightForm_dotProduct c e (hone _) (hinput _) _ x y hg (fun j _ => hforms₀ j),
      hwit]
    simp
  · -- The outputs are linear in `z`.
    funext b
    exact (operandForm_dotProduct (hone _) (hinput _) hforms₀ (c.output b)).symm

end Circuit

end R1CS

open Classical in
/-- **R1CS satisfiability.** For a non-associative semiring $F$ (a commutative additive monoid with
$0$ and a multiplication with $1$ that distributes over addition and has $0$ as an absorbing
element, not necessarily associative) and an injective encoding $e : F \hookrightarrow \mathbb{N}$
of its elements, R1CS satisfiability over $F$ is the decision problem that accepts a bitstring
exactly when it decodes, under the canonical bitstring encoding of tuples of natural numbers and
lists (natural numbers in binary), to the code of an R1CS structure $(m, n, \ell, A, B, C)$ over $F$
with an instance $x$ such that some witness $W$ makes $(x, W)$ satisfying. That code is the tuple
$(m, n, \ell, A', B', C', x')$ with $x' = (e(x_0), \dots, e(x_{\ell - 1}))$ and, for each
$M \in \{A, B, C\}$, $M'$ the list of the $m$ rows of $M$ in order, row $i$ being the list
$(e(M_{i,0}), \dots, e(M_{i,n-1}))$. Every other bitstring is rejected, including one that does not
decode and one that decodes to a tuple that is the code of no R1CS structure with an instance.

Source: Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, *Nova: Recursive Zero-Knowledge Arguments
from Folding Schemes*, CRYPTO 2022, LNCS 13510, pp. 359–388, read in the version the IACR posts for
CRYPTO 2022: Section 4.1, Definition 10, p. 371, for R1CS structures, instances and satisfying
pairs; their encoding as a decision problem on bitstrings is chosen here. -/
noncomputable def r1csSatDec {F : Type*} [NonAssocSemiring F] (e : F ↪ ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun s =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := R1CS.Code) s with
  | some t => decide (∃ (S : R1CS F) (x : S.Instance), S.code e x = t ∧
      ∃ W : S.Witness, S.IsSatisfying x W)
  | none => false

end Cslib.Crypto.Protocols
