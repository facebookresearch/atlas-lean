/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Monomial lower bounds for PCR refutations of small algebraic circuits

We give a direct proof using parallel copies of a polynomial selector. A selector can output
zero, a single specified monomial, or the sum of all monomials of degree at most `ℓ`. Its
wiring is fixed; every nonconstant encoding bit takes different values in the zero and
all-monomials settings.

Freeze one selector in each pair, choosing both the side and the zero/all setting. In a
proof with few distinct monomials we can kill every term involving many pairs. Interpret
the remaining selectors as holes and the monomials as pigeons. A hole assigned a pigeon
outputs its monomial if its target coefficient is still needed, and zero otherwise. All
axioms now vanish identically except for the final sums, which test whether a given pigeon
is absent.

The key invariant uses signed weights over `ZMod 2`, not probabilities. Consistent moments
on small partial injections extend by one degree while sufficiently many holes are left.
This lets us condition on one hole at each multiplication step. Every restricted line
therefore vanishes against every consistent moment functional, whereas the constant `1`
does not. The argument is uniform in the target coefficient vector.
-/

@[expose] public section

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds

open Cslib.Complexity.Algebraic MvPolynomial
open scoped BigOperators

/-- Exponent vectors with each coordinate at most the degree bound. -/
abbrev Exponents (n ℓ : ℕ) := Fin n → Fin (ℓ + 1)

/-- All formal monomials of total degree at most `ℓ`, including the constant monomial. -/
def monomials (n ℓ : ℕ) : Finset (Exponents n ℓ) :=
  Finset.univ.filter (fun m => ∑ j, (m j).val ≤ ℓ)

/-- A monomial of total degree at most `ℓ`. -/
abbrev Monomial (n ℓ : ℕ) := { m : Exponents n ℓ // m ∈ monomials n ℓ }

/-- The formal exponent vector of a degree-bounded monomial. -/
noncomputable def exponent {n ℓ : ℕ} (m : Monomial n ℓ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (m.val j).val)

/-- The constant monomial. -/
def constantMonomial (n ℓ : ℕ) : Monomial n ℓ :=
  ⟨fun _ => 0, by simp [monomials]⟩

/-- Lift scalar operands to formal polynomials, preserving inputs and node references. -/
noncomputable def polynomialOperand {R : Type*} [CommSemiring R] {n k : ℕ} :
    ArithmeticOperand R (Fin n) k → ArithmeticOperand (MvPolynomial (Fin n) R) (Fin n) k
  | .constant r => .constant (C r)
  | .input j => .input j
  | .node j => .node j

/-- Lift arithmetic operations to the formal polynomial ring. -/
noncomputable def polynomialGate {R : Type*} [CommSemiring R] {n k : ℕ} :
    ArithmeticGate R (Fin n) k → ArithmeticGate (MvPolynomial (Fin n) R) (Fin n) k
  | .add a b => .add (polynomialOperand a) (polynomialOperand b)
  | .sub a b => .sub (polynomialOperand a) (polynomialOperand b)
  | .mul a b => .mul (polynomialOperand a) (polynomialOperand b)

/-- Symbolic semantics of the imported circuit, with equality in the polynomial ring. -/
noncomputable def circuitPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (c : ArithmeticCircuit R (Fin n) Unit) : MvPolynomial (Fin n) R :=
  let lifted : ArithmeticCircuit (MvPolynomial (Fin n) R) (Fin n) Unit :=
    { size := c.size
      gate := fun i => polynomialGate (c.gate i)
      output := fun b => polynomialOperand (c.output b) }
  lifted.evaluate X ()

/-- Coefficients of a constant or variable input, using a circuit with no arithmetic gates. -/
noncomputable def leafCoefficient {R : Type*} [CommRing R] {n ℓ : ℕ}
    (m : Monomial n ℓ) (a : ArithmeticOperand R (Fin n) 0) : R :=
  (circuitPolynomial { size := 0, gate := fun i => Fin.elim0 i, output := fun _ => a }).coeff
    (exponent m)

/-- The variables of `AlgCircuit(f,s,ℓ)` (Table 2 in Definition 3.1 of Garlík, Gryaznov, Lu,
Santhanam and Tzameret, arXiv:2610.33938v1 (2026)), for gates `v`, inputs `b` and gates `w` in
`Fin s`, input variables `u_j` with `j : Fin n` and monomials `m` of total degree at most `ℓ`, with
their intended meaning: `coefficient m v`, the coefficient of `m` in the polynomial computed by gate
`v`; `inputCoefficient m v b`, the coefficient of `m` in the polynomial computed by the `b`th
input of `v`; `gateType v`, `0` if `v` is a `+` gate and `1` if it is a `×` gate;
`inputType v b`, `1` if the `b`th input of `v` is a gate and `0` if it is a variable or a
constant; `inputVariableType v b`, `1` if that input is a variable and `0` if it is a constant;
`inputConstant v b`, the value of a constant input; `inputVariable v b j`, `1` if and only if a
variable input is `u_j`; `inputNode v b w`, `1` if and only if a gate input is gate `w` (only
`w < v` occurs in `AlgCircuit`). Gate and input indices are zero-based. -/
inductive EncodingVariable (n s ℓ : ℕ)
  | coefficient : Monomial n ℓ → Fin s → EncodingVariable n s ℓ
  | inputCoefficient : Monomial n ℓ → Fin s → Fin s → EncodingVariable n s ℓ
  | gateType : Fin s → EncodingVariable n s ℓ
  | inputType : Fin s → Fin s → EncodingVariable n s ℓ
  | inputVariableType : Fin s → Fin s → EncodingVariable n s ℓ
  | inputConstant : Fin s → Fin s → EncodingVariable n s ℓ
  | inputVariable : Fin s → Fin s → Fin n → EncodingVariable n s ℓ
  | inputNode : Fin s → Fin s → Fin s → EncodingVariable n s ℓ
  deriving DecidableEq

abbrev EncodingPolynomial (n s ℓ : ℕ) := MvPolynomial (EncodingVariable n s ℓ) (ZMod 2)

/-- Mask selecting a constant input. -/
noncomputable def constantMask {n s ℓ : ℕ} (v b : Fin s) : EncodingPolynomial n s ℓ :=
  (1 - X (.inputType v b)) * (1 - X (.inputVariableType v b))

/-- Mask selecting a variable input. -/
noncomputable def variableMask {n s ℓ : ℕ} (v b : Fin s) : EncodingPolynomial n s ℓ :=
  (1 - X (.inputType v b)) * X (.inputVariableType v b)

/-- Products of child coefficients at the first `ℓ` available inputs. -/
noncomputable def coefficientProduct {n s ℓ : ℕ} (v : Fin s)
    (t : Fin (min ℓ s) → Monomial n ℓ) : EncodingPolynomial n s ℓ :=
  ∏ b, X (.inputCoefficient (t b) v (b.castLE (Nat.min_le_right ℓ s)))

/-- The exponent vector of the product of a tuple of monomials. -/
noncomputable def productExponent {n s ℓ : ℕ}
    (t : Fin (min ℓ s) → Monomial n ℓ) : Fin n →₀ ℕ :=
  ∑ b, exponent (t b)

/-- The polynomial system `AlgCircuit(f,s,ℓ)` over `𝔽₂` (Definition 3.1 of Garlík, Gryaznov, Lu,
Santhanam and Tzameret, arXiv:2610.33938v1 (2026)), for gates `v`, inputs `b` of `v` and gates `w`
(all in `Fin s`), input variables `u_j` (`j : Fin n`) and monomials `m` of total degree at most
`ℓ`. Read as equations `p = 0`, its polynomials state: if the `b`th input of `v` is a constant
(`constantMask v b = 1`), `inputCoefficient m v b` is `inputConstant v b` for the constant
monomial and `0` for every other `m`; if it is a variable (`variableMask v b = 1`), no two
`inputVariable v b j` are `1`, their sum is `1`, and if `inputVariable v b j = 1` then
`inputCoefficient m v b` is `1` for `m = u_j` and `0` for every other `m`; if it is a gate
(`inputType v b = 1`), no two `inputNode v b w` with `w < v` are `1`, their sum over `w < v` is
`1`, and if `inputNode v b w = 1` for some `w < v` then `inputCoefficient m v b` is
`coefficient m w`; if `v` is a `+` gate (`gateType v = 0`), `coefficient m v` is the sum of
`inputCoefficient m v b` over all `b`; if `v` is a `×` gate (`gateType v = 1`),
`coefficient m v` is the sum, over the tuples `t` of monomials for the first `min ℓ s` inputs
whose exponents add up to that of `m`, of the product of `inputCoefficient (t b) v b` over those
inputs, times the product of `inputCoefficient (constantMonomial n ℓ) v b` over the inputs
`b ≥ ℓ`; for such a gate, that product over a tuple `t` of total degree above `ℓ` is `0`, and
`inputCoefficient m v b = 0` for every input `b ≥ ℓ` and non-constant `m`; and the last gate
`v = s - 1` has `coefficient m v` equal to the coefficient of `m` in `f`. Gate and input indices
are zero-based, Boolean axioms are left to PCR, and for `s = 0` the system is empty. -/
noncomputable def algCircuit {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) :
    Set (EncodingPolynomial n s ℓ) :=
  { p |
    (∃ v b : Fin s, ∃ m : Monomial n ℓ,
      p = constantMask v b * (X (.inputCoefficient m v b) -
        leafCoefficient m (.constant (X (.inputConstant v b))))) ∨
    (∃ v b : Fin s, ∃ j j' : Fin n, j ≠ j' ∧
      p = variableMask v b * X (.inputVariable v b j) * X (.inputVariable v b j')) ∨
    (∃ v b : Fin s,
      p = variableMask v b * ((∑ j : Fin n, X (.inputVariable v b j)) - 1)) ∨
    (∃ v b : Fin s, ∃ j : Fin n, ∃ m : Monomial n ℓ,
      p = variableMask v b * X (.inputVariable v b j) *
        (X (.inputCoefficient m v b) - leafCoefficient m (.input j))) ∨
    (∃ v b w w' : Fin s, w < v ∧ w' < v ∧ w ≠ w' ∧
      p = X (.inputType v b) * X (.inputNode v b w) * X (.inputNode v b w')) ∨
    (∃ v b : Fin s,
      p = X (.inputType v b) * ((∑ w ∈ Finset.univ.filter (fun w => w < v),
        X (.inputNode v b w)) - 1)) ∨
    (∃ v b w : Fin s, w < v ∧ ∃ m : Monomial n ℓ,
      p = X (.inputType v b) * X (.inputNode v b w) *
        (X (.inputCoefficient m v b) - X (.coefficient m w))) ∨
    (∃ v : Fin s, ∃ m : Monomial n ℓ,
      p = (1 - X (.gateType v)) *
        (X (.coefficient m v) - ∑ b : Fin s, X (.inputCoefficient m v b))) ∨
    (∃ v : Fin s, ∃ m : Monomial n ℓ,
      p = X (.gateType v) * (X (.coefficient m v) -
        ((∑ t ∈ Finset.univ.filter (fun t : Fin (min ℓ s) → Monomial n ℓ =>
          productExponent t = exponent m),
          coefficientProduct v t) *
        ∏ b ∈ Finset.univ.filter (fun b : Fin s => ℓ ≤ b.val),
          X (.inputCoefficient (constantMonomial n ℓ) v b)))) ∨
    (∃ v : Fin s, ∃ t : Fin (min ℓ s) → Monomial n ℓ,
      ℓ < ∑ b, ∑ j, ((t b).val j).val ∧ p = X (.gateType v) * coefficientProduct v t) ∨
    (∃ v b : Fin s, ℓ ≤ b.val ∧ ∃ m : Monomial n ℓ,
      exponent m ≠ 0 ∧ p = X (.gateType v) * X (.inputCoefficient m v b)) ∨
    (∃ v : Fin s, v.val + 1 = s ∧ ∃ m : Monomial n ℓ,
      p = X (.coefficient m v) - C (f.coeff (exponent m))) }

/-- PCR has a separate formal variable for each variable and its complement. -/
abbrev PCRPolynomial (n s ℓ : ℕ) :=
  MvPolynomial (EncodingVariable n s ℓ × Bool) (ZMod 2)

/-- One step of a PCR proof over `𝔽₂` from `AlgCircuit(f,s,ℓ)` (Definition 2.25 of Garlík,
Gryaznov, Lu, Santhanam and Tzameret, arXiv:2610.33938v1 (2026)), where `(x, false)` is the formal
variable `x` and `(x, true)` its complement: `p` is an axiom of `algCircuit f` written in the
variables `(x, false)`, a Boolean axiom `y ^ 2 - y` for a variable `y` of either kind, a
complementarity axiom `(x, false) + (x, true) - 1`, a combination `a q + b r` with `a, b ∈ 𝔽₂`
of lines `q`, `r` in `previous`, or the product `y q` of a line `q` in `previous` with a
variable `y`. -/
noncomputable def pcrStep {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (previous : List (PCRPolynomial n s ℓ)) (p : PCRPolynomial n s ℓ) : Prop :=
  (∃ q ∈ algCircuit f, p = rename (fun x => (x, false)) q) ∨
  (∃ x : EncodingVariable n s ℓ × Bool, p = X x ^ 2 - X x) ∨
  (∃ x : EncodingVariable n s ℓ, p = X (x, false) + X (x, true) - 1) ∨
  (∃ q ∈ previous, ∃ r ∈ previous, ∃ a b : ZMod 2, p = C a * q + C b * r) ∨
  (∃ q ∈ previous, ∃ x : EncodingVariable n s ℓ × Bool, p = X x * q)

/-- A finite PCR derivation from `AlgCircuit`, ending in the contradiction `1 = 0`. -/
noncomputable def pcrRefutation {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (π : List (PCRPolynomial n s ℓ)) : Prop :=
  π.getLast? = some 1 ∧ ∀ i : Fin π.length, pcrStep f (π.take i.val) (π.get i)

/-- The number `s + n + N ^ ℓ`, where `N` is the number of monomials in `n` variables of total
degree at most `ℓ` (the cardinality of `monomials n ℓ`). -/
def encodingParameter (n s ℓ : ℕ) : ℕ := s + n + (monomials n ℓ).card ^ ℓ

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds

end

noncomputable section

/-! ## Filling compatible faces on injections

An array on `S` is indexed by total maps from pigeons to holes, but ignores coordinates
outside `S`. It is zero on collisions and outside the allowed set of holes. `face i` sums
over the position of pigeon `i`. A cycle has zero faces in the designated directions.
To fill a new face, break its discrepancy into cycles with small support and give the new
pigeon a fresh hole in each piece separately. -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Marginal

open Function Finset

variable {P H : Type} [DecidableEq P] [DecidableEq H] [Fintype H]

private abbrev W (P H : Type) := (P → H) → ZMod 2

private def face (i : P) (w : W P H) : W P H := fun x => ∑ a : H, w (update x i a)

private def cut (i : P) (a : H) (w : W P H) : W P H := fun x => w (update x i a)

private def put (i : P) (a : H) (w : W P H) : W P H := fun x => if x i = a then w x else 0

private structure On (S : Finset P) (U : Finset H) (w : W P H) : Prop where
  dep : ∀ x y, (∀ i ∈ S, x i = y i) → w x = w y
  mem : ∀ x, w x ≠ 0 → ∀ i ∈ S, x i ∈ U
  inj : ∀ x, w x ≠ 0 → ∀ i ∈ S, ∀ j ∈ S, x i = x j → i = j

private structure Cycle (S : Finset P) (U : Finset H) (Z : Finset P) (w : W P H) : Prop
    extends On S U w where
  zero : ∀ i ∈ Z, face i w = 0

variable {S T Z : Finset P} {U V : Finset H} {w v : W P H} {i j : P} {a b : H}

omit [DecidableEq H] in
@[local simp] private theorem face_zero (i : P) : face i (0 : W P H) = 0 := by ext; simp [face]
omit [DecidableEq H] in
@[local simp] private theorem face_sub (i : P) (w v : W P H) :
    face i (w - v) = face i w - face i v := by
  ext; simp [face, sum_sub_distrib]
omit [DecidableEq H] [Fintype H] in
@[local simp] private theorem cut_sub (i : P) (a : H) (w v : W P H) :
    cut i a (w - v) = cut i a w - cut i a v := rfl
omit [Fintype H] in
@[local simp] private theorem cut_put (i : P) (a : H) (w : W P H) :
    cut i a (put i a w) = cut i a w := by
  ext; simp [cut, put]

omit [DecidableEq H] in
private theorem face_comm (hij : i ≠ j) (w : W P H) : face i (face j w) = face j (face i w) := by
  funext x
  simp only [face]
  rw [sum_comm]
  simp_rw [update_comm hij]

omit [DecidableEq H] in
private theorem face_cut (hij : i ≠ j) (a : H) (w : W P H) :
    face i (cut j a w) = cut j a (face i w) := by
  funext x
  simp only [face, cut, update_comm hij]

private theorem face_put (hij : i ≠ j) (a : H) (w : W P H) :
    face i (put j a w) = put j a (face i w) := by
  funext x
  by_cases h : x j = a <;> simp [face, put, update_of_ne hij.symm, h]

omit [DecidableEq H] [Fintype H] in
private theorem On.cut_eq (hw : On S U w) (hi : i ∉ S) (a : H) : cut i a w = w := by
  funext x
  exact hw.dep _ _ fun j hj => update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _

private theorem On.face_put (hw : On S U w) (hi : i ∉ S) (a : H) : face i (put i a w) = w := by
  funext x
  simpa [face, put, cut] using congrFun (hw.cut_eq hi a) x

omit [DecidableEq H] [DecidableEq P] [Fintype H] in
private theorem On.mono (hw : On S U w) (hu : U ⊆ V) : On S V w :=
  ⟨hw.dep, fun x hx i hi => hu (hw.mem x hx i hi), hw.inj⟩

omit [DecidableEq H] [DecidableEq P] [Fintype H] in
private theorem On.sub (hw : On S U w) (hv : On S U v) : On S U (w - v) := by
  refine ⟨fun x y he => by simp [hw.dep x y he, hv.dep x y he], ?_, ?_⟩
  · intro x hx
    by_cases h : w x = 0
    · exact hv.mem x (fun e => hx (by simp [h, e]))
    · exact hw.mem x h
  · intro x hx
    by_cases h : w x = 0
    · exact hv.inj x (fun e => hx (by simp [h, e]))
    · exact hw.inj x h

omit [DecidableEq H] in
private theorem On.face (hw : On S U w) (i : P) : On (S.erase i) U (face i w) := by
  constructor
  · intro x y he
    refine sum_congr rfl fun a _ => hw.dep _ _ ?_
    intro j hj
    by_cases h : j = i
    · simp [h]
    · simpa only [update_of_ne h] using he j (mem_erase.mpr ⟨h, hj⟩)
  · intro x hx j hj
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    simpa [hne] using hw.mem _ ha j hj
  · intro x hx j hj k hk he
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hj', hj⟩ := mem_erase.mp hj
    obtain ⟨hk', hk⟩ := mem_erase.mp hk
    exact hw.inj _ ha j hj k hk (by simpa [hj', hk'] using he)

omit [Fintype H] in
private theorem On.cut (hw : On S U w) (hi : i ∈ S) (a : H) :
    On (S.erase i) (U.erase a) (cut i a w) := by
  constructor
  · intro x y he
    apply hw.dep
    intro j hj
    by_cases h : j = i
    · simp [h]
    · simpa only [update_of_ne h] using he j (mem_erase.mpr ⟨h, hj⟩)
  · intro x hx j hj
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    refine mem_erase.mpr ⟨fun e => hne (hw.inj (update x i a) hx j hj i hi ?_), ?_⟩
    · simp [hne, e]
    · simpa [hne] using hw.mem (update x i a) hx j hj
  · intro x hx j hj k hk he
    obtain ⟨hj', hj⟩ := mem_erase.mp hj
    obtain ⟨hk', hk⟩ := mem_erase.mp hk
    exact hw.inj (update x i a) hx j hj k hk (by simp [hj', hk', he])

omit [Fintype H] in
private theorem On.extend_put (hw : On S U w) (i : P) (ha : a ∉ U) :
    On (insert i S) (insert a U) (put i a w) := by
  constructor
  · intro x y he
    simp only [put, he i (mem_insert_self ..), hw.dep x y (fun j hj => he j (mem_insert_of_mem hj))]
  · intro x hx j hj
    by_cases h : x i = a
    · simp only [put, ite_eq_left h] at hx
      rcases mem_insert.mp hj with rfl | hj
      · simp [h]
      · exact mem_insert_of_mem (hw.mem _ hx _ hj)
    · simp [put, h] at hx
  · intro x hx j hj k hk he
    by_cases h : x i = a
    · simp only [put, ite_eq_left h] at hx
      rcases mem_insert.mp hj with rfl | hjS <;> rcases mem_insert.mp hk with rfl | hkS
      · rfl
      · exact (ha (by rw [← h, he]; exact hw.mem _ hx _ hkS)).elim
      · exact (ha (by rw [← h, ← he]; exact hw.mem _ hx _ hjS)).elim
      · exact hw.inj _ hx j hjS k hkS he
    · simp [put, h] at hx

omit [DecidableEq H] in
private theorem Cycle.sub (hw : Cycle S U Z w) (hv : Cycle S U Z v) : Cycle S U Z (w - v) :=
  ⟨hw.toOn.sub hv.toOn, fun i hi => by rw [face_sub, hw.zero i hi, hv.zero i hi, sub_zero]⟩

private theorem Cycle.cut (hw : Cycle S U Z w) (hi : i ∈ S) (a : H) :
    Cycle (S.erase i) (U.erase a) (Z.erase i) (cut i a w) := by
  refine ⟨hw.toOn.cut hi a, ?_⟩
  intro j hj
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  rw [face_cut hne, hw.zero _ hj]
  rfl

omit [DecidableEq H] [DecidableEq P] [Fintype H] in
private theorem on_zero (S : Finset P) (U : Finset H) : On S U (0 : W P H) :=
  ⟨fun _ _ _ => rfl, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

omit [DecidableEq H] in
private theorem cycle_zero (S : Finset P) (U : Finset H) (Z : Finset P) : Cycle S U Z (0 : W P H) :=
  ⟨on_zero S U, fun i _ => face_zero i⟩

omit [DecidableEq H] [Fintype H] in
private theorem cut_eq_zero (hw : On S U w) (hi : i ∈ S) (ha : a ∉ U) : cut i a w = 0 := by
  funext x
  by_contra h
  exact ha (by simpa using hw.mem (update x i a) h i hi)

private theorem put_cycle (hw : Cycle S U Z w) (hi : i ∉ Z) (ha : a ∉ U) :
    Cycle (insert i S) (insert a U) Z (put i a w) := by
  refine ⟨hw.toOn.extend_put i ha, ?_⟩
  intro j hj
  rw [face_put (show j ≠ i by rintro rfl; contradiction), hw.zero j hj]
  ext; simp [put]

private theorem pair_cycle (hw : Cycle (S.erase i) U (Z.erase i) w) (hi : i ∈ S)
    (ha : a ∉ U) (hb : b ∉ U) :
    Cycle S (insert a (insert b U)) Z (put i a w - put i b w) := by
  have h₁ := hw.toOn.extend_put i ha
  have h₂ := hw.toOn.extend_put i hb
  rw [insert_erase hi] at h₁ h₂
  refine ⟨(h₁.mono (insert_subset_insert a (subset_insert b U))).sub
    (h₂.mono (subset_insert a _)), ?_⟩
  intro j hj
  rw [face_sub]
  by_cases h : j = i
  · subst j
    rw [hw.toOn.face_put (notMem_erase i S), hw.toOn.face_put (notMem_erase i S), sub_self]
  · rw [face_put h, face_put h, hw.zero j (mem_erase.mpr ⟨h,hj⟩)]
    ext; simp [put]

omit [DecidableEq H] [Fintype H] in
private theorem fresh (h : V.card < U.card) : ∃ b ∈ U, b ∉ V := by
  classical
  by_contra! hf
  exact (not_le.mpr h) (card_le_card hf)

omit [DecidableEq H] in
/- A cycle is generated additively by cycles using at most two holes per pigeon. -/
private theorem decompose (hw : Cycle S U Z w) (Q : W P H → Prop) (q0 : Q 0)
    (qs : ∀ f g, Q f → Q g → Q (f - g))
    (base : ∀ V ⊆ U, V.card ≤ 2 * S.card → ∀ f, Cycle S V Z f → Q f) : Q w := by
  classical
  generalize hsize : S.card + U.card = k
  induction k using Nat.strong_induction_on generalizing S U Z w Q with
  | _ k ih =>
    by_cases hu : U.card ≤ 2 * S.card
    · exact base U Subset.rfl hu w hw
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < U.card by omega)
    have step (i : P) (hi : i ∈ S) (f : W P H) (hf : Cycle S U Z f) :
        ∃ v, Q v ∧ Cycle S U Z v ∧ cut i a v = cut i a f ∧
          ∀ j ∈ S, j ≠ i → cut j a v = 0 := by
      let R : W P H → Prop := fun g => ∃ v, Q v ∧ Cycle S U Z v ∧ cut i a v = g ∧
          ∀ j ∈ S, j ≠ i → cut j a v = 0
      have hsc := card_erase_add_one hi
      have huc := card_erase_add_one ha
      refine ih _ (show (S.erase i).card + (U.erase a).card < k by omega) (hf.cut hi a) R
        ⟨0, q0, cycle_zero .., rfl, fun _ _ _ => rfl⟩ ?_ ?_ rfl
      · rintro g g' ⟨v, qv, hv, cv, dv⟩ ⟨v', qv', hv', cv', dv'⟩
        refine ⟨v - v', qs _ _ qv qv', hv.sub hv', by rw [cut_sub, cv, cv'], ?_⟩
        intro j hj hne
        rw [cut_sub, dv j hj hne, dv' j hj hne, sub_zero]
      intro V hV hcard g hg
      obtain ⟨b, hb, hbV⟩ := fresh (show V.card < (U.erase a).card by omega)
      have haV : a ∉ V := fun e => notMem_erase _ _ (hV e)
      have hp := pair_cycle hg hi haV hbV
      have hsub : insert a (insert b V) ⊆ U := insert_subset ha
        (insert_subset (mem_of_mem_erase hb) (hV.trans (erase_subset ..)))
      refine ⟨_, base _ hsub ?_ _ hp, ⟨hp.toOn.mono hsub, hp.zero⟩, ?_, ?_⟩
      · have h' := card_insert_le a (insert b V)
        have h'' := card_insert_le b V
        omega
      · have hab := (mem_erase.mp hb).1.symm
        rw [cut_sub, cut_put, hg.toOn.cut_eq (notMem_erase i S)]
        have : cut i a (put i b g) = 0 := by ext; simp [cut, put, hab]
        rw [this, sub_zero]
      · intro j hj hji
        have hzero := cut_eq_zero hg.toOn (mem_erase.mpr ⟨hji, hj⟩) haV
        funext x
        have h0 : g (update x j a) = 0 := congrFun hzero x
        simp [cut, put, h0]
    have clear (T : Finset P) (ht : T ⊆ S) :
        ∃ v, Q v ∧ Cycle S U Z v ∧ ∀ j ∈ T, cut j a (w - v) = 0 := by
      induction T using Finset.induction_on with
      | empty => exact ⟨0, q0, cycle_zero .., by simp⟩
      | @insert i T hi iT =>
        obtain ⟨v, qv, hv, cv⟩ := iT ((subset_insert i _).trans ht)
        obtain ⟨u, qu, hu', cu, du⟩ := step i (ht (mem_insert_self ..)) _ (hw.sub hv)
        refine ⟨v - (0 - u), qs _ _ qv (qs _ _ q0 qu), hv.sub ((cycle_zero ..).sub hu'), ?_⟩
        intro j hj
        rw [zero_sub, sub_neg_eq_add, ← sub_sub, cut_sub]
        rcases mem_insert.mp hj with rfl | hj
        · rw [cu, sub_self]
        · rw [cv _ hj, du _ (ht (mem_insert_of_mem hj)) (by rintro rfl; contradiction), sub_zero]
    obtain ⟨v, qv, hv, cv⟩ := clear S Subset.rfl
    have hrest := hw.sub hv
    have hr : Cycle S (U.erase a) Z (w - v) := by
      refine ⟨⟨hrest.dep, ?_, hrest.inj⟩, hrest.zero⟩
      intro x hx j hj
      refine mem_erase.mpr ⟨?_, hrest.mem x hx j hj⟩
      intro he
      have hz := congrFun (cv j hj) x
      rw [← he] at hz
      exact hx (by simpa [cut] using hz)
    have huc := card_erase_add_one ha
    have qr := ih _ (show S.card + (U.erase a).card < k by omega) hr Q q0 qs
      (fun V hV => base V (hV.trans (erase_subset ..))) rfl
    simpa using qs _ _ qr (qs _ _ q0 qv)

omit [DecidableEq H] in
/- Add one pigeon while preserving any previously imposed zero marginals. -/
private theorem lift_cycle (hw : Cycle S univ Z w) (hi : i ∉ S) (hz : i ∉ Z)
    (h : 2 * S.card < Fintype.card H) :
    ∃ v, Cycle (insert i S) univ Z v ∧ face i v = w := by
  classical
  refine decompose hw (fun g => ∃ v, Cycle (insert i S) univ Z v ∧ face i v = g)
    ⟨0, cycle_zero .., face_zero _⟩ ?_ ?_
  · rintro g g' ⟨v, hv, cv⟩ ⟨v', hv', cv'⟩
    exact ⟨v - v', hv.sub hv', by rw [face_sub, cv, cv']⟩
  intro V _ hc g hg
  obtain ⟨a, _, ha⟩ := fresh (show V.card < (univ : Finset H).card by rw [card_univ]; omega)
  have hp := put_cycle hg hz ha
  exact ⟨_, ⟨hp.toOn.mono (subset_univ _), hp.zero⟩, hg.toOn.face_put hi _⟩

omit [DecidableEq H] in
/- Every compatible family of codimension-one faces on injections has a filling
when there are more than twice as many holes as pigeons in a face. -/
private theorem fill (S : Finset P) (g : P → W P H)
    (hon : ∀ i ∈ S, On (S.erase i) univ (g i))
    (hcom : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → face j (g i) = face i (g j))
    (hcard : 2 * (S.card - 1) < Fintype.card H) :
    ∃ v, On S univ v ∧ ∀ i ∈ S, face i v = g i := by
  suffices ∀ Z ⊆ S, ∃ v, On S univ v ∧ ∀ i ∈ Z, face i v = g i from this S Subset.rfl
  intro Z hZ
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, on_zero .., by simp⟩
  | @insert i Z hi ih =>
    have hiS := hZ (mem_insert_self ..)
    have hZS := (subset_insert i Z).trans hZ
    obtain ⟨v, hv, hvf⟩ := ih hZS
    have hc : Cycle (S.erase i) univ Z (face i v - g i) := by
      refine ⟨(hv.face i).sub (hon i hiS), ?_⟩
      intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      rw [face_sub, face_comm hne, hvf j hj, hcom i hiS j (hZS hj) hne.symm, sub_self]
    obtain ⟨u, hu, huf⟩ := lift_cycle hc (notMem_erase i S) hi (by
      rw [card_erase_of_mem hiS]; exact hcard)
    rw [insert_erase hiS] at hu
    refine ⟨v - u, hv.sub hu.toOn, ?_⟩
    intro j hj
    rw [face_sub]
    rcases mem_insert.mp hj with rfl | hj
    · rw [huf, sub_sub_cancel]
    · rw [hu.zero _ hj, sub_zero, hvf _ hj]

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Marginal

/-! ## The invariant for low-degree functions on partial matchings

`mark S x` is the indicator that the matching contains every edge specified by `x` on `S`.
A functional is good through degree `d` if it kills every missing-pigeon indicator times
a marker of degree less than `d`. A low-degree test cannot distinguish functionals agreeing
on the markers through degree `d`. We use all good functionals, not just one: after extension
by one degree we can condition on the value of a single hole and still have a good one. -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Marginal

open Function Finset

private structure State (P H : Type) where
  dom : Finset P
  loc : P → H
  inj : ∀ i ∈ dom, ∀ j ∈ dom, loc i = loc j → i = j

private abbrev B := ZMod 2
private abbrev Test (P H : Type) := State P H → B
private abbrev Moment (P H : Type) := Test P H →ₗ[B] B

variable {P H : Type} [DecidableEq P] [DecidableEq H] [Fintype P] [Fintype H]

private def mark (S : Finset P) (x : P → H) : Test P H := by
  classical
  exact fun s => if ∀ i ∈ S, i ∈ s.dom ∧ s.loc i = x i then 1 else 0

private def miss (i : P) : Test P H := fun s => if i ∈ s.dom then 0 else 1

private def edge (i : P) (h : H) : Test P H := fun s => if i ∈ s.dom ∧ s.loc i = h then 1 else 0

private def Good (d : ℕ) (E : Moment P H) : Prop :=
  ∀ S : Finset P, S.card < d → ∀ x : P → H, ∀ i, E (mark S x * miss i) = 0

private def Agree (d : ℕ) (E F : Moment P H) : Prop :=
  ∀ S : Finset P, S.card ≤ d → ∀ x : P → H, E (mark S x) = F (mark S x)

private def Low (d : ℕ) (g : Test P H) : Prop := ∀ E F, Agree d E F → E g = F g

private def Vanishes (d : ℕ) (g : Test P H) : Prop := ∀ E, Good d E → E g = 0

variable {S T : Finset P} {x y : P → H} {i j : P} {a b : H} {E F : Moment P H} {d : ℕ}

omit [Fintype H] in
@[local simp] private theorem mark_empty (x : P → H) : mark ∅ x = 1 := by ext; simp [mark]

omit [Fintype H] in
private theorem mark_congr (he : ∀ i ∈ S, x i = y i) : mark S x = mark S y := by
  funext s
  unfold mark
  have h : (∀ i ∈ S, i ∈ s.dom ∧ s.loc i = x i) ↔ (∀ i ∈ S, i ∈ s.dom ∧ s.loc i = y i) := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [he i hi]
  simp only [h]

omit [Fintype H] in
private theorem mark_insert (hi : i ∉ S) (x : P → H) (a : H) :
    mark (insert i S) (update x i a) = mark S x * edge i a := by
  funext s
  have e : (∀ j ∈ S, j ∈ s.dom ∧ s.loc j = update x i a j) ↔
      (∀ j ∈ S, j ∈ s.dom ∧ s.loc j = x j) := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  simp only [mark, edge, forall_mem_insert, update_self, e, Pi.mul_apply]
  split_ifs <;> simp_all

omit [Fintype H] in
private theorem mark_edge_of_mem (hi : i ∈ S) (x : P → H) (a : H) :
    mark S x * edge i a = if x i = a then mark S x else 0 := by
  funext s
  by_cases hm : ∀ j ∈ S, j ∈ s.dom ∧ s.loc j = x j
  · obtain ⟨hd, hl⟩ := hm i hi
    split <;> simp_all [mark, edge]
  · split <;> simp [mark, hm]

omit [Fintype H] in
private theorem mark_miss_of_mem (hi : i ∈ S) (x : P → H) : mark S x * miss i = 0 := by
  funext s
  by_cases hm : ∀ j ∈ S, j ∈ s.dom ∧ s.loc j = x j
  · simp [miss, (hm i hi).1]
  · simp [mark, hm]

omit [Fintype P] in
private theorem miss_eq (i : P) : (miss i : Test P H) = 1 - ∑ a : H, edge i a := by
  funext s
  by_cases hi : i ∈ s.dom <;> simp [miss, edge, hi]

private theorem moment_on (E : Moment P H) (S : Finset P) : On S univ (fun x => E (mark S x)) := by
  refine ⟨fun _ _ he => congrArg E (mark_congr he), fun _ _ _ _ => mem_univ _, ?_⟩
  intro x hx i hi j hj he
  by_contra ne
  apply hx
  have hzero : mark S x = 0 := by
    funext s
    have bad : ¬ ∀ k ∈ S, k ∈ s.dom ∧ s.loc k = x k := by
      intro h
      exact ne (s.inj i (h i hi).1 j (h j hj).1 (by rw [(h i hi).2, (h j hj).2, he]))
    simp [mark, bad]
  simp [hzero]

private theorem moment_face (hi : i ∈ S) (E : Moment P H) (x : P → H) :
    face i (fun y => E (mark S y)) x =
      E (mark (S.erase i) x) - E (mark (S.erase i) x * miss i) := by
  rw [miss_eq, mul_sub, mul_one, map_sub, sub_sub_cancel, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro a _
  simpa [insert_erase hi] using congrArg E (mark_insert (notMem_erase i S) x a)

private theorem Good.face_eq (hE : Good d E) (hi : i ∈ S) (hs : S.card ≤ d) :
    face i (fun y => E (mark S y)) = fun x => E (mark (S.erase i) x) := by
  funext x
  rw [moment_face hi, hE _ (lt_of_lt_of_le (card_erase_lt_of_mem hi) hs), sub_zero]

/- A prescribed array on each shape, independent of the unused coordinates and zero
on collisions, defines a linear functional on the corresponding matching indicators. -/
private theorem realise (w : Finset P → W P H) (hon : ∀ S, On S univ (w S)) (d : ℕ) :
    ∃ E : Moment P H, ∀ S : Finset P, S.card ≤ d → ∀ x, E (mark S x) = w S x := by
  classical
  suffices aux : ∀ k ≤ d + 1, ∃ E : Moment P H, ∀ S : Finset P,
      k ≤ S.card → S.card ≤ d → ∀ x, E (mark S x) = w S x by
    obtain ⟨E, hE⟩ := aux 0 (Nat.zero_le _)
    exact ⟨E, fun S => hE S (Nat.zero_le _)⟩
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨0, fun S h h' => by omega⟩
  | of_succ k hk ih =>
    obtain ⟨E, hE⟩ := ih
    let tests := (univ : Finset (Finset P × (P → H))).filter (fun z => z.1.card = k)
    have fix (L : Finset (Finset P × (P → H))) (hL : L ⊆ tests) :
        ∃ F : Moment P H,
          (∀ S : Finset P, k + 1 ≤ S.card → S.card ≤ d → ∀ x, F (mark S x) = w S x) ∧
          ∀ z ∈ L, F (mark z.1 z.2) = w z.1 z.2 := by
      induction L using Finset.induction_on with
      | empty => exact ⟨E, hE, by simp⟩
      | @insert z L _ ih =>
        obtain ⟨S, x⟩ := z
        obtain ⟨F, hbig, hfix⟩ := ih ((subset_insert _ _).trans hL)
        by_cases done : F (mark S x) = w S x
        · exact ⟨F, hbig, by rw [forall_mem_insert]; exact ⟨done, hfix⟩⟩
        have hc : S.card = k := (mem_filter.mp (hL (mem_insert_self ..))).2
        have hinj : ∀ i ∈ S, ∀ j ∈ S, x i = x j → i = j := by
          by_cases h : w S x = 0
          · exact (moment_on F S).inj x (by simpa [h] using done)
          · exact (hon S).inj x h
        let s : State P H := ⟨S, x, hinj⟩
        let G : Moment P H := F + (w S x - F (mark S x)) • LinearMap.proj s
        have test (T : Finset P) (y : P → H) (h : ¬ ∀ i ∈ T, i ∈ S ∧ x i = y i) :
            G (mark T y) = F (mark T y) := by simp [G, s, mark, h]
        refine ⟨G, ?_, ?_⟩
        · intro T ht ht' y
          rw [test T y, hbig T ht ht']
          intro h
          have := card_le_card (show T ⊆ S from fun i hi => (h i hi).1)
          omega
        rw [forall_mem_insert]
        constructor
        · have hm : mark S x s = 1 := by simp [mark, s]
          change G (mark S x) = w S x
          simp [G, hm]
        · rintro ⟨T,y⟩ hT
          change G (mark T y) = w T y
          rw [← hfix (T,y) hT]
          apply test
          intro h
          have htc : T.card = k := (mem_filter.mp (hL (mem_insert_of_mem hT))).2
          have heq : T = S := eq_of_subset_of_card_le (fun i hi => (h i hi).1) (by omega)
          subst T
          have he : ∀ i ∈ S, x i = y i := fun i hi => (h i hi).2
          exact done (by rw [mark_congr he, (hon S).dep x y he]; exact hfix (S,y) hT)
    obtain ⟨F, hb, hf⟩ := fix tests Subset.rfl
    refine ⟨F, fun S hs hs' x => ?_⟩
    rcases eq_or_lt_of_le hs with h | h
    · exact hf (S, x) (by simp [tests, h])
    · exact hb S h hs' x

private theorem Good.extend (hE : Good d E) (h : 2 * d < Fintype.card H) :
    ∃ F : Moment P H, Agree d E F ∧ Good (d + 1) F := by
  have extend (S : Finset P) : ∃ v : W P H, On S univ v ∧
      (S.card ≤ d → ∀ x, v x = E (mark S x)) ∧
      (S.card = d + 1 → ∀ i ∈ S, face i v = fun x => E (mark (S.erase i) x)) := by
    by_cases hs : S.card = d + 1
    · obtain ⟨v, hv, hfaces⟩ := fill S (fun i x => E (mark (S.erase i) x))
        (fun i _ => moment_on E _) (by
          intro i hi j hj hne
          rw [hE.face_eq (mem_erase.mpr ⟨hne.symm, hj⟩) (by rw [card_erase_of_mem hi]; omega),
            hE.face_eq (mem_erase.mpr ⟨hne, hi⟩) (by rw [card_erase_of_mem hj]; omega),
            erase_right_comm]) (by omega)
      exact ⟨v, hv, by omega, fun _ => hfaces⟩
    · exact ⟨_, moment_on E S, fun _ _ => rfl, fun h' => (hs h').elim⟩
  choose w hon he hf using extend
  obtain ⟨F, hF⟩ := realise w hon (d + 1)
  have ag : Agree d E F := fun S hs x => by rw [hF S (by omega), he S hs]
  refine ⟨F, ag, ?_⟩
  intro S hs x i
  by_cases hi : i ∈ S
  · rw [mark_miss_of_mem hi, map_zero]
  have hcard := card_insert_of_notMem hi
  have hface : face i (fun y => F (mark (insert i S) y)) = fun y => F (mark S y) := by
    have h' : ∀ y, F (mark S y) = E (mark S y) := fun y => (ag S (by omega) y).symm
    simp_rw [h']
    by_cases hc : (insert i S).card = d + 1
    · have := hf (insert i S) hc i (mem_insert_self ..)
      simp_rw [hF (insert i S) hc.le, erase_insert hi] at *
      exact this
    · have hh : (insert i S).card ≤ d := by omega
      have := hE.face_eq (mem_insert_self i S) hh
      rw [erase_insert hi] at this
      simp_rw [← ag _ hh]
      exact this
  have eq := congrFun hface x
  rw [moment_face (mem_insert_self ..), erase_insert hi] at eq
  exact sub_eq_self.mp eq

private theorem normalised [Nonempty H] (d : ℕ) (h : 2 * d ≤ Fintype.card H) :
    ∃ E : Moment P H, Good d E ∧ E 1 = 1 := by
  induction d with
  | zero =>
    let s : State P H := ⟨∅, fun _ => Classical.arbitrary H, by simp⟩
    exact ⟨LinearMap.proj s, fun _ hs => by omega, rfl⟩
  | succ d ih =>
    obtain ⟨E, hE, h1⟩ := ih (by omega)
    obtain ⟨F, hag, hg⟩ := hE.extend (by omega)
    have := hag ∅ (by simp) (fun _ => Classical.arbitrary H)
    exact ⟨F, hg, by simpa [h1] using this.symm⟩

private def condition (E : Moment P H) (g : Test P H) : Moment P H where
  toFun f := E (f * g)
  map_add' f f' := by simp [add_mul]
  map_smul' c f := by simp

omit [Fintype H] in
private theorem Good.condition_edge (hE : Good (d + 1) E) (j : P) (a : H) :
    Good d (condition E (edge j a)) := by
  intro S hs x i
  change E (mark S x * miss i * edge j a) = 0
  rw [mul_right_comm]
  by_cases hj : j ∈ S
  · rw [mark_edge_of_mem hj]
    split
    · exact hE _ (by omega) x i
    · simp
  · rw [← mark_insert hj]
    exact hE _ (by rw [card_insert_of_notMem hj]; omega) _ _

omit [Fintype H] in
private theorem Agree.condition_edge (hag : Agree (d + 1) E F) (j : P) (a : H) :
    Agree d (condition E (edge j a)) (condition F (edge j a)) := by
  intro S hs x
  change E (mark S x * edge j a) = F (mark S x * edge j a)
  by_cases hj : j ∈ S
  · rw [mark_edge_of_mem hj]
    split
    · exact hag _ (by omega) x
    · simp
  · rw [← mark_insert hj]
    exact hag _ (by rw [card_insert_of_notMem hj]; omega) _

private def label (s : State P H) (a : H) : Option P := by
  classical
  exact if h : ∃ i ∈ s.dom, s.loc i = a then some h.choose else none

omit [DecidableEq P] [Fintype H] [Fintype P] in
private theorem label_iff (s : State P H) (a : H) (i : P) :
    label s a = some i ↔ i ∈ s.dom ∧ s.loc i = a := by
  classical
  unfold label
  split
  · next h =>
      obtain ⟨hm, hl⟩ := h.choose_spec
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ And.intro hm hl,
        fun hi => s.inj _ hm _ hi.1 (hl.trans hi.2.symm)⟩
  · next h => simp only [reduceCtorEq, false_iff]; exact fun e => h ⟨i,e⟩

omit [Fintype H] [Fintype P] in
private theorem edge_label (s : State P H) (a : H) (i : P) :
    edge i a s = if label s a = some i then 1 else 0 := by simp only [label_iff, edge]

omit [Fintype H] in
/- Falling back to the empty hole, then adding differences on occupied holes. -/
private theorem expand_hole (a : H) (g : (H → Option P) → B) :
    (fun s : State P H => g (label s)) =
    (fun s => g (update (label s) a none)) +
    ∑ i : P,
      (fun s => g (update (label s) a (some i)) - g (update (label s) a none)) * edge i a := by
  funext s
  simp only [Pi.add_apply]
  cases he : label s a with
  | none =>
    have h : update (label s) a none = label s := by rw [← he, update_eq_self]
    simp [edge_label, he, h]
  | some i =>
    have h : update (label s) a (some i) = label s := by rw [← he, update_eq_self]
    simp [edge_label, he, h]

variable {f g : Test P H}

omit [Fintype H] in
private theorem Agree.mono {e : ℕ} (hag : Agree d E F) (he : e ≤ d) : Agree e E F :=
  fun S hs => hag S (hs.trans he)

omit [Fintype H] in
private theorem Low.mono {e : ℕ} (hf : Low d f) (he : d ≤ e) : Low e f :=
  fun E F h => hf E F (h.mono he)

omit [Fintype H] in
private theorem Low.zero (d : ℕ) : Low d (0 : Test P H) := fun _ _ _ => by simp

omit [Fintype H] in
private theorem Low.const [Nonempty H] (d : ℕ) (c : B) : Low d (fun _ : State P H => c) := by
  intro E F hag
  have e : E 1 = F 1 := by simpa using hag ∅ (by simp) (fun _ => Classical.arbitrary H)
  have eq : (fun _ : State P H => c) = c • (1 : Test P H) := by ext; simp
  rw [eq, map_smul, map_smul, e]

omit [Fintype H] in
private theorem Low.add (hf : Low d f) (hg : Low d g) : Low d (f + g) := by
  intro E F hag
  rw [map_add, map_add, hf _ _ hag, hg _ _ hag]

omit [Fintype H] in
private theorem Low.sum {ι : Type*} (t : Finset ι) (p : ι → Test P H) (hp : ∀ i ∈ t, Low d (p i)) :
    Low d (∑ i ∈ t, p i) := by
  intro E F hag
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => hp i hi E F hag

omit [Fintype H] in
private theorem Low.mul_edge (hf : Low d f) (i : P) (a : H) : Low (d+1) (f * edge i a) :=
  fun _ _ hag => hf _ _ (hag.condition_edge i a)

omit [Fintype H] in
/- A function of at most `d` holes only tests moments of order at most `d`. -/
private theorem low_of_dep [Nonempty H] (U : Finset H) (g : (H → Option P) → B)
    (hg : ∀ x y, (∀ a ∈ U, x a = y a) → g x = g y) :
    Low U.card (fun s : State P H => g (label s)) := by
  induction U using Finset.induction_on generalizing g with
  | empty =>
    have he : (fun s : State P H => g (label s)) = fun _ => g (fun _ => none) := by
      funext s
      exact hg _ _ (by simp)
    rw [he]
    exact Low.const (P := P) (H := H) _ _
  | @insert a U ha ih =>
    have dep (x y : H → Option P) (h : ∀ b ∈ U, x b = y b) (v : Option P) :
        g (update x a v) = g (update y a v) := by
      apply hg
      intro b hb
      by_cases he : b = a
      · simp [he]
      · simp [he, h b ((mem_insert.mp hb).resolve_left he)]
    rw [card_insert_of_notMem ha, expand_hole a g]
    refine Low.add ((ih (fun x => g (update x a none)) (fun x y h => dep x y h _)).mono
      (Nat.le_succ _)) (Low.sum _ _ ?_)
    intro i _
    exact (ih (fun x => g (update x a (some i)) - g (update x a none))
      (fun x y h => by rw [dep x y h, dep x y h])).mul_edge i a

omit [Fintype H] in
private theorem Vanishes.zero (d : ℕ) : Vanishes d (0 : Test P H) := fun _ _ => map_zero _

omit [Fintype H] in
private theorem Vanishes.add (hf : Vanishes d f) (hg : Vanishes d g) : Vanishes d (f + g) := by
  intro E he
  rw [map_add, hf _ he, hg _ he, add_zero]

omit [Fintype H] in
private theorem Vanishes.smul (hf : Vanishes d f) (c : B) : Vanishes d (c • f) := by
  intro E he
  rw [map_smul, hf _ he, smul_zero]

omit [Fintype H] in
private theorem Vanishes.miss (hd : 0 < d) [Nonempty H] (i : P) :
    Vanishes d (miss i : Test P H) := by
  intro E he
  simpa using he ∅ (by simpa using hd) (fun _ => Classical.arbitrary H) i

/- Multiplying a vanishing line by an arbitrary function on one hole preserves
vanishing if the product still has low degree. -/
private theorem Vanishes.mul_local (hf : Vanishes d f) (a : H) (g : Option P → B)
    (hl : Low d (f * (fun s => g (label s a)))) (h : 2 * d < Fintype.card H) :
    Vanishes d (f * (fun s => g (label s a))) := by
  intro E he
  obtain ⟨F, hag, hF⟩ := he.extend h
  rw [hl _ _ hag]
  have eq : (fun s : State P H => g (label s a)) =
      (g none) • (1 : Test P H) + ∑ i, (g (some i) - g none) • edge i a := by
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    cases hm : label s a <;> simp [edge_label, hm]
  have hh : Good d F := fun S hs => hF S (by omega)
  rw [eq, mul_add, mul_smul_comm, mul_one, map_add, map_smul, hf _ hh, smul_zero, zero_add,
    Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hz : F (f * edge j a) = 0 := hf _ (hF.condition_edge j a)
  rw [mul_smul_comm, map_smul, hz, smul_zero]

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Marginal

/-! ## A restriction common to all lines of the proof

The two independent bits per pair choose one of four possible freezes. For a variable
or its complement which varies in that pair, at least one choice sets it to zero. Thus a
term touching `3 * d` pairs survives in at most `(3/4)^(3*d)` of the worlds. -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open Finset MvPolynomial Marginal

private abbrev Bit := ZMod 2
private abbrev Mode (M : Type) := Option (Option M)

private def output {M : Type} [DecidableEq M] (m : M) : Mode M → Bit
  | none => 0
  | some none => 1
  | some (some j) => if j = m then 1 else 0

private def Local {M I : Type} (g : (I → Mode M) → Bit) : Prop :=
  (∃ c, ∀ a, g a = c) ∨ ∃ i : I, ∃ v : Mode M → Bit, v none ≠ v (some none) ∧
    ∀ a, g a = v (a i)

private abbrev Choice := Bool × Bool
private abbrev World (H : Type) := H → Choice

variable {H M V P : Type} [Fintype H] [DecidableEq H]

/- One bit chooses which block to freeze, the other its frozen value. -/
private def freeze (u : World H) (x : H → Mode M) (i : H × Bool) : Mode M :=
  if i.2 = (u i.1).1 then (if (u i.1).2 then some none else none) else x i.1

/- A single forbidden choice at each of `3d` pairs cuts the number of surviving
worlds by a factor of at least `2 ^ d`. -/
private theorem count_bad (d : ℕ) (U : Finset H) (hu : 3 * d ≤ U.card) (bad : Finset (World H))
    (hk : ∀ i ∈ U, ∃ c, ∀ u ∈ bad, u i ≠ c) :
    2 ^ d * bad.card ≤ Fintype.card (World H) := by
  classical
  obtain ⟨T, htu, ht⟩ := exists_subset_card_eq hu
  have aux : ∀ i, ∃ c, i ∈ T → ∀ u ∈ bad, u i ≠ c := by
    intro i
    by_cases h : i ∈ T
    · obtain ⟨c, hc⟩ := hk i (htu h)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨(false,false), fun e => (h e).elim⟩
  choose c hc using aux
  let A : H → Finset Choice := fun i => if i ∈ T then univ.erase (c i) else univ
  have hb : bad ⊆ Fintype.piFinset A := by
    intro u hu
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ T
    · exact (show u i ∈ A i by simp [A, hi, hc i hi u hu])
    · simp [A, hi]
  have cardA : ∀ i, (A i).card = if i ∈ T then 3 else 4 := by
    intro i
    by_cases hi : i ∈ T <;> simp [A, hi, Choice, card_erase_of_mem]
  have ht' : T.card + Tᶜ.card = Fintype.card H := by
    simp [card_compl, Nat.add_sub_of_le (card_le_univ T)]
  apply (Nat.mul_le_mul_left (2 ^ d) (card_le_card hb)).trans
  rw [Fintype.card_piFinset]
  simp_rw [cardA]
  rw [Finset.prod_ite (fun _ => (3 : ℕ)) (fun _ => 4), filter_mem_eq_inter, univ_inter,
    prod_const, prod_const]
  have hcom : (univ.filter fun i => i ∉ T) = Tᶜ := by ext; simp
  rw [hcom, ← mul_assoc]
  have hw : Fintype.card (World H) = 4 ^ (Fintype.card H) := by simp [World, Choice]
  rw [hw, ← ht', pow_add, ht, pow_mul, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

private theorem avoid_bad {A : Type} (d : ℕ) (L : Finset A) (hL : L.card < 2 ^ d)
    (bad : A → Finset (World H)) (hk : ∀ a ∈ L, 2 ^ d * (bad a).card ≤ Fintype.card (World H)) :
    ∃ u, ∀ a ∈ L, u ∉ bad a := by
  classical
  by_contra! hn
  have hb : univ ⊆ L.biUnion bad := fun u _ => mem_biUnion.mpr (hn u)
  have hcard : Fintype.card (World H) ≤ ∑ a ∈ L, (bad a).card := by
    simpa only [card_univ] using (card_le_card hb).trans card_biUnion_le
  have h := Nat.mul_le_mul_left (2 ^ d) hcard
  rw [Finset.mul_sum] at h
  have h' := h.trans (Finset.sum_le_sum hk)
  rw [sum_const, smul_eq_mul] at h'
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hL Fintype.card_pos)) h'

variable (α : (H × Bool → Mode M) → V → Bit)

/- A variable is killed at pair `i` if some freeze value makes it identically zero. -/
private def Kills (v : V) (i : H) (c : Choice) : Prop :=
  ∀ u : World H, u i = c → ∀ x, α (freeze u x) v = 0

private def touched (μ : V →₀ ℕ) : Finset H := by
  classical
  exact univ.filter fun i => ∃ v ∈ μ.support, ∃ c, Kills α v i c

omit [DecidableEq H] [Fintype H] in
private theorem local_kill (i : H × Bool) (v : V) (g : Mode M → Bit)
    (hg : g none ≠ g (some none)) (hv : ∀ a, α a v = g (a i)) :
    ∃ c, Kills α v i.1 c := by
  have dich : ∀ x y : Bit, x ≠ y → x = 0 ∨ y = 0 := by decide
  rcases dich _ _ hg with h | h
  · exact ⟨(i.2,false), fun u hu x => by rw [hv]; simp [freeze, hu, h]⟩
  · exact ⟨(i.2,true), fun u hu x => by rw [hv]; simp [freeze, hu, h]⟩

private def survivors (μ : V →₀ ℕ) : Finset (World H) := by
  classical
  exact univ.filter fun u => ∀ v ∈ μ.support, ∀ i, ¬ Kills α v i (u i)

private theorem restriction (d : ℕ) (L : Finset (V →₀ ℕ)) (hL : L.card < 2 ^ d) :
    ∃ u : World H, ∀ μ ∈ L, (touched α μ).card ≤ 3 * d ∨ u ∉ survivors α μ := by
  classical
  let W := L.filter fun μ => 3 * d < (touched α μ).card
  obtain ⟨u,hu⟩ := avoid_bad d W (lt_of_le_of_lt (card_filter_le ..) hL) (survivors α) (by
    intro μ hμ
    refine count_bad d _ (mem_filter.mp hμ).2.le _ ?_
    intro i hi
    obtain ⟨v,hv,c,hc⟩ := (mem_filter.mp hi).2
    exact ⟨c, fun u hs he => (mem_filter.mp hs).2 v hv i (he.symm ▸ hc)⟩)
  exact ⟨u, fun μ hμ => or_iff_not_imp_left.mpr fun hn => hu μ
    (mem_filter.mpr ⟨hμ, lt_of_not_ge hn⟩)⟩

variable [Nonempty H] [Fintype P] [DecidableEq P]

private def restrict (u : World H) (β : Option P → Mode M)
    (p : MvPolynomial V Bit) : Test P H :=
  fun s => eval (α (freeze u (β ∘ label s))) p

private theorem low_monomial (loc : ∀ v, Local (fun a => α a v))
    (u : World H) (β : Option P → Mode M)
    (d : ℕ) (μ : V →₀ ℕ) (c : Bit) (hw : (touched α μ).card ≤ d ∨ u ∉ survivors α μ) :
    Low d (restrict α u β (monomial μ c)) := by
  classical
  rcases hw with hw | hw
  · refine (low_of_dep (touched α μ)
      (fun x => eval (α (freeze u (β ∘ x))) (monomial μ c)) ?_).mono hw
    intro x y he
    simp only [eval_monomial, Finsupp.prod]
    congr 1
    refine prod_congr rfl fun v hv => ?_
    rcases loc v with ⟨k,hk⟩ | ⟨i,g,hg,hv'⟩
    · simp only [hk]
    · have hi : i.1 ∈ touched α μ := mem_filter.mpr
        ⟨mem_univ _, v, hv, local_kill α i v g hg hv'⟩
      simp only [hv', freeze, Function.comp_apply, he _ hi]
  · have eq : restrict α u β (monomial μ c) = 0 := by
      funext s
      simp only [survivors, mem_filter, mem_univ, true_and] at hw
      push Not at hw
      obtain ⟨v, hv, i, hi⟩ := hw
      have hz := hi u rfl (β ∘ label s)
      simp only [restrict, eval_monomial, Finsupp.prod, Pi.zero_apply]
      rw [prod_eq_zero hv (by rw [hz, zero_pow (Finsupp.mem_support_iff.mp hv)]), mul_zero]
    rw [eq]
    exact Low.zero d

private theorem low_poly (loc : ∀ v, Local (fun a => α a v)) (u : World H) (β : Option P → Mode M)
    (d : ℕ) (p : MvPolynomial V Bit)
    (hw : ∀ μ ∈ p.support, (touched α μ).card ≤ d ∨ u ∉ survivors α μ) :
    Low d (restrict α u β p) := by
  have eq : restrict α u β p = ∑ μ ∈ p.support, restrict α u β (monomial μ (p.coeff μ)) := by
    funext s
    rw [Finset.sum_apply]
    simp only [restrict, ← map_sum, ← p.as_sum]
  rw [eq]
  exact Low.sum _ _ fun μ hμ => low_monomial α loc u β d μ _ (hw μ hμ)

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

/-! ## Coefficients in one selector

Stage `i` selects monomials of the first `i` variables, for each degree cap `d ≤ ℓ`.
To add variable `j`, split the desired monomial at its exponent `k` of that variable.
The summand multiplies the selector with cap `d - k` by `k` copies of `uⱼ` and a scalar
mask. Thus even the all-monomials setting has no cancellation between paths. -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open Finset MvPolynomial

variable {n ℓ s : ℕ}

private abbrev Mono (n ℓ : ℕ) := Monomial n ℓ
private abbrev Setting (n ℓ : ℕ) := Mode (Mono n ℓ)

private def deg (m : Mono n ℓ) := ∑ j, (m.val j).val

private theorem deg_le (m : Mono n ℓ) : deg m ≤ ℓ := (mem_filter.mp m.property).2

@[local simp] private theorem exp_at (m : Mono n ℓ) (j : Fin n) : exponent m j = (m.val j).val := by
  simp [exponent]

@[local simp] private theorem exp_const : exponent (constantMonomial n ℓ) = 0 := by
  ext; simp [constantMonomial]

private theorem exp_inj : Function.Injective (exponent (n := n) (ℓ := ℓ)) := by
  intro m m' h
  apply Subtype.ext
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private theorem eq_const (m : Mono n ℓ) (h : deg m = 0) : m = constantMonomial n ℓ := by
  apply exp_inj
  ext j
  have := single_le_sum (s := univ) (f := fun k => (m.val k).val) (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  simp [show (m.val j).val = 0 from Nat.eq_zero_of_le_zero (this.trans h.le)]

private def unitMono (hℓ : 0 < ℓ) (j : Fin n) : Mono n ℓ :=
  ⟨fun i => if i = j then ⟨1,by omega⟩ else 0, by
    simp [monomials, apply_ite Fin.val]; omega⟩

@[local simp] private theorem exp_unit (hℓ : 0 < ℓ) (j : Fin n) :
    exponent (unitMono hℓ j) = Finsupp.single j 1 := by
  ext i
  by_cases e : i = j <;> simp [unitMono, e]

private def dropCoord (m : Mono n ℓ) (j : Fin n) : Mono n ℓ :=
  ⟨fun i => if i = j then 0 else m.val i, by
    refine mem_filter.mpr ⟨mem_univ _, le_trans (sum_le_sum ?_) (deg_le m)⟩
    intro i _
    by_cases h : i = j <;> simp [h]⟩

private theorem drop_split (m : Mono n ℓ) (j : Fin n) :
    exponent m = Finsupp.single j (m.val j).val + exponent (dropCoord m j) := by
  ext i
  by_cases e : i = j <;> simp [dropCoord, e]

private theorem deg_split (m : Mono n ℓ) (j : Fin n) :
    deg m = (m.val j).val + deg (dropCoord m j) := by
  have h := congrArg (fun z : Fin n →₀ ℕ => ∑ i, z i) (drop_split m j)
  simpa [deg, Finsupp.single_apply, sum_add_distrib] using h

/- The mask for choosing exponent `k` at variable `j`. -/
private def enabled (a : Setting n ℓ) (j : Fin n) (k : Fin (ℓ + 1)) : Prop :=
  match a with
  | none => False
  | some none => True
  | some (some m) => m.val j = k

/- A degree-capped selector on the first `i` variables. Each allowed monomial has
one path: its exponent at the next variable determines the unique summand. -/
private def Accepts (i d : ℕ) (a : Setting n ℓ) (m : Mono n ℓ) : Prop :=
  deg m ≤ d ∧ (∀ j : Fin n, i ≤ j.val → m.val j = 0) ∧
    ∀ j : Fin n, j.val < i → enabled a j (m.val j)

private def bit (p : Prop) : Bit := by classical exact if p then 1 else 0

@[local simp] private theorem bit_true {p : Prop} (h : p) : bit p = 1 := by simp [bit, h]
@[local simp] private theorem bit_false {p : Prop} (h : ¬ p) : bit p = 0 := by simp [bit, h]

private theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p
  · rw [and_iff_right hp, bit_true hp, one_mul]
  · rw [bit_false (show ¬(p ∧ q) from fun h => hp h.1), bit_false hp, zero_mul]

private def value (i d : ℕ) (a : Setting n ℓ) (m : Mono n ℓ) := bit (Accepts i d a m)

private def gateBit (d : ℕ) (j : Fin n) (k : Fin (ℓ + 1)) (a : Setting n ℓ) :=
  bit (k.val ≤ d ∧ enabled a j k)

private def term (d : ℕ) (j : Fin n) (k : Fin (ℓ + 1)) (a : Setting n ℓ) (m : Mono n ℓ) :=
  if k = m.val j then value (j.val + 1) d a m else 0

private theorem value_zero (d : ℕ) (a : Setting n ℓ) (m : Mono n ℓ) :
    value 0 d a m = if exponent m = 0 then 1 else 0 := by
  have h : Accepts 0 d a m ↔ exponent m = 0 := by
    constructor
    · intro h; ext j; simp [h.2.1 j (Nat.zero_le _)]
    · intro h
      have hm := exp_inj (h.trans exp_const.symm)
      subst m
      simp [Accepts, deg, constantMonomial]
  simp only [value, bit, h]

private theorem value_final (hn : 0 < n) (a : Setting n ℓ) (m : Mono n ℓ) :
    value n ℓ a m = output m a := by
  have hf : Accepts n ℓ a m ↔ ∀ j, enabled a j (m.val j) := by
    exact ⟨fun h j => h.2.2 j j.isLt, fun h => ⟨deg_le m,
      fun j e => (not_le.mpr j.isLt e).elim, fun j _ => h j⟩⟩
  rw [value, hf]
  cases a with
  | none => have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; simp [enabled, output]
  | some a =>
    cases a with
    | none => simp [enabled, output]
    | some q =>
      have h : (∀ j, q.val j = m.val j) ↔ q = m :=
        ⟨fun e => Subtype.ext (funext e), by rintro rfl; simp⟩
      rw [show (∀ j, enabled (some (some q)) j (m.val j)) ↔ q = m from h]
      by_cases e : q = m <;> simp [e, output]

private theorem accepts_step (j : Fin n) (d : ℕ) (a : Setting n ℓ) (m : Mono n ℓ) :
    Accepts (j.val + 1) d a m ↔
      Accepts j.val (d - (m.val j).val) a (dropCoord m j) ∧
      ((m.val j).val ≤ d ∧ enabled a j (m.val j)) := by
  have hd := deg_split m j
  have e (k : Fin n) (hk : k ≠ j) : (dropCoord m j).val k = m.val k := by simp [dropCoord,hk]
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨by omega, ?_, ?_⟩, by omega, h3 _ (by omega)⟩
    · intro k hk
      by_cases h : k = j
      · simp [dropCoord,h]
      · rw [e k h, h2 k (by omega)]
    · intro k hk
      rw [e k (by omega)]
      exact h3 k (by omega)
  · rintro ⟨⟨h1,h2,h3⟩,h4,h5⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      rw [← e k (by omega)]
      exact h2 _ (by omega)
    · intro k hk
      by_cases h : k = j
      · subst k; exact h5
      · rw [← e k h]; exact h3 _ (by omega)

private theorem term_eq (d : ℕ) (j : Fin n) (k : Fin (ℓ + 1)) (a : Setting n ℓ) (m : Mono n ℓ) :
    term d j k a m = if k = m.val j then
      value j.val (d - k.val) a (dropCoord m j) * gateBit d j k a else 0 := by
  unfold term
  split
  · next e => subst k; simp only [value, gateBit, accepts_step j, bit_and]
  · rfl

private theorem term_sum (d : ℕ) (j : Fin n) (a : Setting n ℓ) (m : Mono n ℓ) :
    ∑ k, term d j k a m = value (j.val + 1) d a m := by simp [term]

variable {I : Type}

private theorem local_const (c : Bit) : Local (M := Mono n ℓ) (I := I) (fun _ => c) :=
  Or.inl ⟨c, fun _ => rfl⟩

private theorem local_value (z : I) (i d : ℕ) (m : Mono n ℓ) :
    Local (fun a : I → Setting n ℓ => value i d (a z) m) := by
  by_cases h : Accepts i d (some none) m
  · by_cases hi : i = 0
    · simp only [hi, value_zero]; exact local_const _
    · by_cases hn : n = 0
      · subst n
        have h' (a : Setting 0 ℓ) : value i d a m = 1 := by
          apply bit_true; exact ⟨h.1, h.2.1, fun j => j.elim0⟩
        exact Or.inl ⟨1, fun _ => h' _⟩
      · have hf : ¬ Accepts i d none m := fun p => p.2.2 ⟨0,by omega⟩ (by simp; omega)
        exact Or.inr ⟨z, fun a => value i d a m, by simp [value, hf, h], fun _ => rfl⟩
  · refine Or.inl ⟨0, fun a => bit_false ?_⟩
    intro hv
    exact h ⟨hv.1, hv.2.1, fun _ _ => trivial⟩

private theorem local_term (z : I) (d : ℕ) (j : Fin n) (k : Fin (ℓ + 1)) (m : Mono n ℓ) :
    Local (fun a : I → Setting n ℓ => term d j k (a z) m) := by
  by_cases h : k = m.val j
  · simp only [term, h, ↓reduceIte]; exact local_value ..
  · simp only [term, h, ↓reduceIte]; exact local_const _

private theorem local_gateBit (z : I) (d : ℕ) (j : Fin n) (k : Fin (ℓ + 1)) :
    Local (fun a : I → Setting n ℓ => gateBit d j k (a z)) := by
  by_cases h : k.val ≤ d
  · exact Or.inr ⟨z, gateBit d j k, by simp [gateBit, enabled, h, bit], fun _ => rfl⟩
  · simp only [gateBit, h, false_and, bit_false not_false]; exact local_const _

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

/-! ## Multiplication gate axioms

A tuple contributing a nonzero product must be canonical except for the earlier selector's
monomial in slot `k`. When `k = ℓ` that slot is a trailing scalar: the earlier degree cap
is zero. The overflow condition concerns the first `ℓ` slots before scalar masking, so we
verify it separately. -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open Finset

attribute [local simp] exp_at exp_const exp_unit bit_false

variable {n ℓ s r : ℕ} (hl : 0 < ℓ) (j : Fin n) (k d : Fin (ℓ + 1)) (a : Setting n ℓ)

/- The first `k` inputs are copies of the variable `j`; slot `k` takes a polynomial from
an earlier stage. An extra scalar enables this summand, and unused factors are ones. -/
private def factor (b : ℕ) (m : Mono n ℓ) : Bit :=
  if b < k.val then (if exponent m = Finsupp.single j 1 then 1 else 0)
  else if b = k.val then value j.val (d.val - k.val) a m
  else if exponent m = 0 then (if b = ℓ + 1 then gateBit d.val j k a else 1) else 0

private def tuple (hl : 0 < ℓ) (j : Fin n) (k : Fin (ℓ + 1)) (q : Mono n ℓ) (b : Fin r) :=
  if b.val < k.val then unitMono hl j else if b.val = k.val then q else constantMonomial n ℓ

private def child (k : Fin (ℓ + 1)) (t : Fin r → Mono n ℓ) :=
  if h : k.val < r then t ⟨k.val,h⟩ else constantMonomial n ℓ

private def weight (t : Fin r → Mono n ℓ) : Bit := ∏ b, factor j k d a b.val (t b)

private def scalar (s : ℕ) : Bit :=
  ∏ b ∈ univ.filter (fun b : Fin s => ℓ ≤ b.val), factor j k d a b.val (constantMonomial n ℓ)

private theorem sum_first (hk : k.val ≤ r) :
    (∑ b : Fin r, if b.val < k.val then (Finsupp.single j 1 : Fin n →₀ ℕ) else 0) =
      Finsupp.single j k.val := by
  have hcard : (univ.filter fun b : Fin r => b.val < k.val).card = k.val := by
    let f : Fin k.val → Fin r := fun b => b.castLE hk
    have he : univ.filter (fun b : Fin r => b.val < k.val) = univ.image f := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨⟨b.val,h⟩, rfl⟩, by rintro ⟨b,rfl⟩; exact b.isLt⟩
    rw [he, card_image_of_injective _ (show Function.Injective f from fun i l h =>
      Fin.ext (congrArg (fun b : Fin r => b.val) h)), card_univ, Fintype.card_fin]
  rw [← sum_filter, sum_const, hcard]
  ext i
  by_cases e : i = j <;> simp [e]

private theorem tuple_sum (hl : 0 < ℓ) (q : Mono n ℓ) (hk : k.val ≤ r)
    (hq : k.val = r → q = constantMonomial n ℓ) :
    (∑ b : Fin r, exponent (tuple hl j k q b)) = Finsupp.single j k.val + exponent q := by
  have he (b : Fin r) : exponent (tuple hl j k q b) =
      (if b.val < k.val then Finsupp.single j 1 else 0) +
        (if b.val = k.val then exponent q else 0) := by
    by_cases h : b.val < k.val
    · simp [tuple, h, ne_of_lt h]
    · by_cases e : b.val = k.val <;> simp [tuple, h, e]
  simp_rw [he]
  rw [sum_add_distrib, sum_first j k hk]
  congr 1
  by_cases h : k.val < r
  · have hh (b : Fin r) : b.val = k.val ↔ b = ⟨k.val,h⟩ := by simp [Fin.ext_iff]
    simp [hh]
  · simp [hq (by omega)]

private theorem child_tuple (hl : 0 < ℓ) (q : Mono n ℓ) (hk : k.val ≤ r)
    (hq : k.val = r → q = constantMonomial n ℓ) :
    child k (tuple (r := r) hl j k q) = q := by
  by_cases h : k.val < r
  · simp [child, tuple, h]
  · simp [child, h, hq (by omega)]

private theorem weight_form (hl : 0 < ℓ) (t : Fin r → Mono n ℓ)
    (ht : weight j k d a t ≠ 0) : t = tuple hl j k (child k t) := by
  funext b
  have hn : factor j k d a b.val (t b) ≠ 0 := fun h => ht (prod_eq_zero (mem_univ b) h)
  by_cases h : b.val < k.val
  · simp only [factor, h, ↓reduceIte] at hn
    rw [tuple, ite_eq_left h]
    apply exp_inj
    rw [exp_unit]
    by_contra he; simp [he] at hn
  by_cases e : b.val = k.val
  · have he : k.val < r := by omega
    simp [tuple, e, child, he, show (⟨k.val, he⟩ : Fin r) = b by ext; simp [e]]
  · rw [tuple, ite_eq_right h, ite_eq_right e]
    apply exp_inj
    rw [exp_const]
    by_contra he; simp [factor, h, e, he] at hn

private theorem weight_tuple (hl : 0 < ℓ) (hr : r = ℓ) (q : Mono n ℓ) :
    weight j k d a (tuple (r := r) hl j k q) =
      if k.val < r then value j.val (d.val - k.val) a q else 1 := by
  have he (b : Fin r) : factor j k d a b.val (tuple hl j k q b) =
      if b.val = k.val then value j.val (d.val - k.val) a q else 1 := by
    by_cases h : b.val < k.val
    · simp [factor, tuple, h, ne_of_lt h]
    · have hb : b.val ≠ ℓ + 1 := by omega
      by_cases e : b.val = k.val <;> simp [factor, tuple, h, e, hb]
  unfold weight
  simp_rw [he]
  by_cases hk : k.val < r
  · have hh (b : Fin r) : b.val = k.val ↔ b = ⟨k.val,hk⟩ := by simp [Fin.ext_iff]
    simp [hh, hk]
  · have hh (b : Fin r) : b.val ≠ k.val := by omega
    simp [hh, hk]

private theorem scalar_eq (hs : ℓ + 2 ≤ s) : scalar j k d a s =
    (if k.val = ℓ then value j.val (d.val - k.val) a (constantMonomial n ℓ) else 1) *
      gateBit d.val j k a := by
  let l : Fin s := ⟨ℓ, by omega⟩
  let z : Fin s := ⟨ℓ + 1, by omega⟩
  let U := univ.filter (fun b : Fin s => ℓ ≤ b.val)
  have hlU : l ∈ U := by simp [l,U]
  have hzU : z ∈ U := by simp [z,U]
  have he (b : Fin s) (hb : b ∈ U) : factor j k d a b.val (constantMonomial n ℓ) =
      (if b = l then (if k.val = ℓ then value j.val (d.val - k.val) a
          (constantMonomial n ℓ) else 1) else 1) *
        (if b = z then gateBit d.val j k a else 1) := by
    have h := (mem_filter.mp hb).2
    by_cases h1 : b.val = k.val
    · have hk : k.val = ℓ := by omega
      have h2 : b = l := Fin.ext (by simp [l,h1,hk])
      have h3 : l ≠ z := by simp [l,z,Fin.ext_iff]
      simp [factor, h2, h3, l, z, hk]
    · have hlt : ¬ b.val < k.val := by omega
      by_cases h2 : k.val = ℓ
      · have h3 : b ≠ l := by simp [l, Fin.ext_iff, ← h2, h1]
        simp [factor, h1, hlt, h3, z, Fin.ext_iff]
      · simp [factor, h1, hlt, h2, z, Fin.ext_iff]
  unfold scalar
  rw [prod_congr (s₂ := U) rfl he, prod_mul_distrib, prod_ite_eq', prod_ite_eq',
    ite_eq_left hlU, ite_eq_left hzU]

private theorem trailing (b : ℕ) (hb : ℓ ≤ b) (m : Mono n ℓ) (hm : exponent m ≠ 0) :
    factor j k d a b m = 0 := by
  have hlt : ¬ b < k.val := by omega
  by_cases he : b = k.val
  · have hd : d.val - k.val = 0 := by omega
    have h : ¬ Accepts j.val 0 a m := fun h =>
      hm (by rw [eq_const m (by have := h.1; omega), exp_const])
    simp [factor, he, hd, value, h]
  · simp [factor, hlt, he, hm]

private theorem active (hl : 0 < ℓ) (hr : r = ℓ) (t : Fin r → Mono n ℓ)
    (ht : weight j k d a t ≠ 0) :
    (∑ b, exponent (t b)) = Finsupp.single j k.val + exponent (child k t) ∧
    (child k t).val j = 0 ∧ deg (child k t) ≤ d.val - k.val := by
  have he := weight_form j k d a hl t ht
  have hc : k.val = r → child k t = constantMonomial n ℓ := fun h => by simp [child, h]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [he]
    exact tuple_sum j k hl _ (by omega) hc
  · by_cases h : k.val < r
    · have hne : value j.val (d.val - k.val) a (child k t) ≠ 0 := by
        intro hz
        apply ht
        conv_lhs => rw [he, weight_tuple j k d a hl hr, ite_eq_left h, hz]
      have h' : Accepts j.val (d.val - k.val) a (child k t) := by
        by_contra hb
        exact hne (bit_false hb)
      exact ⟨h'.2.1 j le_rfl, h'.1⟩
    · rw [hc (by omega)]
      simp [deg, constantMonomial]

private theorem overflow (hl : 0 < ℓ) (hr : r = ℓ) (t : Fin r → Mono n ℓ)
    (ht : ℓ < ∑ b, ∑ i, ((t b).val i).val) : weight j k d a t = 0 := by
  by_contra hn
  obtain ⟨he,_,hd⟩ := active j k d a hl hr _ hn
  have h := congrArg (fun z : Fin n →₀ ℕ => ∑ i, z i) he
  have h' : (∑ b, ∑ i, ((t b).val i).val) = k.val + deg (child k t) := by
    rw [sum_comm]
    simpa [deg, Finsupp.single_apply, sum_add_distrib] using h
  omega

private theorem active_unique (hl : 0 < ℓ) (hr : r = ℓ) (m : Mono n ℓ) (t : Fin r → Mono n ℓ)
    (hm : (∑ b, exponent (t b)) = exponent m) (ht : weight j k d a t ≠ 0) :
    k = m.val j ∧ t = tuple hl j k (dropCoord m j) := by
  obtain ⟨he,hj,_⟩ := active j k d a hl hr _ ht
  rw [hm] at he
  have hk : k = m.val j := by
    apply Fin.ext
    simpa [hj] using (DFunLike.congr_fun he j).symm
  have hq : child k t = dropCoord m j := by
    apply exp_inj
    apply add_left_cancel (a := Finsupp.single j k.val)
    rw [← he, hk, ← drop_split]
  exact ⟨hk, (weight_form j k d a hl _ ht).trans (by rw [hq])⟩

private theorem convolution (hl : 0 < ℓ) (hs : ℓ + 2 ≤ s) (m : Mono n ℓ) :
    term d.val j k a m =
      (∑ t ∈ univ.filter (fun t : Fin (min ℓ s) → Mono n ℓ => productExponent t = exponent m),
        weight j k d a t) * scalar j k d a s := by
  have hr : min ℓ s = ℓ := by omega
  rw [term_eq]
  by_cases hk : k = m.val j
  · have hc : k.val = min ℓ s → dropCoord m j = constantMonomial n ℓ := by
      intro h
      apply eq_const
      have := deg_le m
      have := deg_split m j
      omega
    let t : Fin (min ℓ s) → Mono n ℓ := tuple hl j k (dropCoord m j)
    have ht : productExponent t = exponent m := by
      unfold productExponent t
      rw [tuple_sum j k hl _ (by omega) hc, hk, ← drop_split]
    rw [ite_eq_left hk, sum_eq_single_of_mem t (mem_filter.mpr ⟨mem_univ _, ht⟩)]
    · unfold t
      rw [weight_tuple j k d a hl hr, scalar_eq j k d a hs]
      by_cases h : k.val = ℓ
      · rw [hc (by omega), ite_eq_left h, ite_eq_right (by omega : ¬ k.val < min ℓ s), one_mul]
      · rw [ite_eq_right h, ite_eq_left (by omega : k.val < min ℓ s), one_mul]
    · intro u hu hne
      by_contra hn
      exact hne (active_unique j k d a hl hr m u (mem_filter.mp hu).2 hn).2
  · rw [ite_eq_right hk, sum_eq_zero, zero_mul]
    intro t ht
    by_contra hn
    exact hk (active_unique j k d a hl hr m t (mem_filter.mp ht).2 hn).1

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

/-! ## From a row of wires to the encoding variables

Each gate gets an assigned vector of coefficients. All rows must check against the wire
semantics, except that an addition row may have a residual equal to the target coefficient
minus the sum of the selector outputs. Only the last gate needs this exception. -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open MvPolynomial Finset Cslib.Complexity.Algebraic

private abbrev Args (n ℓ r : ℕ) := Fin r × Bool → Setting n ℓ
private abbrev Coefs (n s ℓ r : ℕ) := Fin s → Args n ℓ r → Mono n ℓ → Bit

private structure Gadgets {n s ℓ : ℕ} (f : MvPolynomial (Fin n) Bit) (r : ℕ) where
  inp : (Fin r × Bool → Mode (Monomial n ℓ)) → EncodingVariable n s ℓ → Bit
  locality : ∀ x, Local (fun a => inp a x)
  valid : ∀ q ∈ algCircuit f, (∀ a, eval (inp a) q = 0) ∨
    ∃ m : Monomial n ℓ, ∀ a, eval (inp a) q = f.coeff (exponent m) - ∑ i, output m (a i)

variable {n s ℓ r : ℕ}

/- Each wire is fixed throughout the restriction, except that scalar constants may
be local functions of a single selector. -/
private inductive Wire (n s ℓ r : ℕ) where
  | const (c : Args n ℓ r → Bit)
  | var (j : Fin n)
  | link (w : Fin s)

private def Wire.Ok (v : Fin s) : Wire n s ℓ r → Prop
  | .const c => Local c
  | .var _ => True
  | .link w => w < v

private def Wire.read (A : Coefs n s ℓ r) (a : Args n ℓ r) (m : Mono n ℓ) :
    Wire n s ℓ r → Bit
  | .const c => if exponent m = 0 then c a else 0
  | .var j => if exponent m = Finsupp.single j 1 then 1 else 0
  | .link w => A w a m

private def Wire.constVal (a : Args n ℓ r) : Wire n s ℓ r → Bit
  | .const c => c a
  | _ => 0

private def Wire.isLink : Wire n s ℓ r → Bit
  | .link _ => 1
  | _ => 0

private def Wire.isVar : Wire n s ℓ r → Bit
  | .var _ => 1
  | _ => 0

private def Wire.atVar (j : Fin n) : Wire n s ℓ r → Bit
  | .var k => if j = k then 1 else 0
  | _ => 0

private def Wire.atGate (w : Fin s) : Wire n s ℓ r → Bit
  | .link v => if w = v then 1 else 0
  | _ => 0

variable (A : Coefs n s ℓ r) (f : MvPolynomial (Fin n) Bit)

private def LocalCoefs : Prop := ∀ v m, Local (fun a => A v a m)

private def Residual (f : MvPolynomial (Fin n) Bit) (p : Args n ℓ r → Bit) : Prop :=
  (∀ a, p a = 0) ∨ ∃ m : Mono n ℓ, ∀ a, p a = f.coeff (exponent m) - ∑ i, output m (a i)

private def AddOK (v : Fin s) (w : Fin s → Wire n s ℓ r) : Prop :=
  ∀ m, Residual f (fun a => A v a m - ∑ b, Wire.read A a m (w b))

private def MulOK (v : Fin s) (w : Fin s → Wire n s ℓ r) : Prop :=
  (∀ a m, A v a m =
    ((∑ t ∈ univ.filter (fun t : Fin (min ℓ s) → Mono n ℓ => productExponent t = exponent m),
      ∏ b, Wire.read A a (t b) (w (b.castLE (Nat.min_le_right ℓ s)))) *
      ∏ b ∈ univ.filter (fun b : Fin s => ℓ ≤ b.val), Wire.read A a (constantMonomial n ℓ) (w b))) ∧
  (∀ a (t : Fin (min ℓ s) → Mono n ℓ), ℓ < ∑ b, ∑ j, ((t b).val j).val →
    (∏ b, Wire.read A a (t b) (w (b.castLE (Nat.min_le_right ℓ s)))) = 0) ∧
  ∀ a (b : Fin s), ℓ ≤ b.val → ∀ m, exponent m ≠ 0 → Wire.read A a m (w b) = 0

private def Row (v : Fin s) : Prop := ∃ w : Fin s → Wire n s ℓ r, (∀ b, Wire.Ok v (w b)) ∧
    (AddOK A f v w ∨ MulOK A v w)

private def encode (wire : Fin s → Fin s → Wire n s ℓ r) (op : Fin s → Bit)
    (a : Args n ℓ r) : EncodingVariable n s ℓ → Bit
  | .coefficient m v => A v a m
  | .inputCoefficient m v b => Wire.read A a m (wire v b)
  | .gateType v => op v
  | .inputType v b => (wire v b).isLink
  | .inputVariableType v b => (wire v b).isVar
  | .inputConstant v b => (wire v b).constVal a
  | .inputVariable v b j => (wire v b).atVar j
  | .inputNode v b w => (wire v b).atGate w

private theorem encode_local (wire : Fin s → Fin s → Wire n s ℓ r) (op : Fin s → Bit)
    (hA : LocalCoefs A) (hw : ∀ v b, Wire.Ok v (wire v b)) (x : EncodingVariable n s ℓ) :
    Local (fun a => encode A wire op a x) := by
  cases x with
  | coefficient m v => exact hA v m
  | inputCoefficient m v b =>
    have h := hw v b
    cases e : wire v b with
    | const c =>
      rw [e] at h
      by_cases hz : exponent m = 0
      · simpa only [encode, e, Wire.read, hz, ↓reduceIte] using (show Local c from h)
      · simp only [encode, e, Wire.read, hz, ↓reduceIte]; exact local_const _
    | var j => simp only [encode, e, Wire.read]; exact local_const _
    | link w => simp only [encode, e, Wire.read]; exact hA w m
  | inputConstant v b =>
    have h := hw v b
    cases e : wire v b <;> rw [e] at h <;> simp only [encode, e, Wire.constVal]
    · exact h
    · exact local_const _
    · exact local_const _
  | _ => exact local_const _

private theorem assemble (hA : LocalCoefs A) (hrow : ∀ v, Row A f v)
    (hfin : ∀ v : Fin s, v.val + 1 = s → ∀ a m, A v a m = f.coeff (exponent m)) :
    Nonempty (Gadgets (s := s) (ℓ := ℓ) f r) := by
  classical
  unfold Row at hrow
  choose wire hw hgate using hrow
  let op : Fin s → Bit := fun v => if AddOK A f v (wire v) then 0 else 1
  refine ⟨⟨encode A wire op, encode_local A wire op hA hw, ?_⟩⟩
  intro q hq
  rcases hq with ⟨v,b,m,rfl⟩ | ⟨v,b,j,j',hne,rfl⟩ | ⟨v,b,rfl⟩ | ⟨v,b,j,m,rfl⟩ |
      ⟨v,b,w,w',_,_,hne,rfl⟩ | ⟨v,b,rfl⟩ | ⟨v,b,w,_,m,rfl⟩ | ⟨v,m,rfl⟩ |
      ⟨v,m,rfl⟩ | ⟨v,t,ht,rfl⟩ | ⟨v,b,hb,m,hm,rfl⟩ | ⟨v,hv,m,rfl⟩
  · left; intro a
    cases e : wire v b <;>
      simp [constantMask, encode, e, Wire.isVar, Wire.isLink, Wire.read,
        leafCoefficient, circuitPolynomial, ArithmeticCircuit.evaluate, polynomialOperand,
        ArithmeticOperand.evaluate, coeff_C]
    by_cases h : exponent m = 0 <;> simp [h, Ne.symm, encode, e, Wire.constVal]
  · left; intro a
    cases e : wire v b <;> simp [variableMask, encode, e, Wire.isVar, Wire.isLink, Wire.atVar]
    grind
  · left; intro a
    cases e : wire v b <;> simp [variableMask, encode, e, Wire.isVar, Wire.isLink, Wire.atVar]
  · left; intro a
    cases e : wire v b <;>
      simp [variableMask, encode, e, Wire.isVar, Wire.isLink, Wire.atVar, Wire.read,
        leafCoefficient, circuitPolynomial, ArithmeticCircuit.evaluate, polynomialOperand,
        ArithmeticOperand.evaluate, coeff_X]
    grind
  · left; intro a
    cases e : wire v b <;> simp [encode, e, Wire.isLink, Wire.atGate]
    grind
  · left; intro a
    have h := hw v b
    cases e : wire v b <;> rw [e] at h <;> simp only [Wire.Ok] at h <;>
      simp [encode, e, Wire.isLink, Wire.atGate, h]
  · left; intro a
    cases e : wire v b <;> simp [encode, e, Wire.isLink, Wire.atGate, Wire.read]
    grind
  · by_cases ha : AddOK A f v (wire v)
    · simpa [Residual, encode, op, ha] using ha m
    · left; intro a; simp [encode, op, ha]
  · left; intro a
    by_cases ha : AddOK A f v (wire v)
    · simp [encode, op, ha]
    · have he := ((hgate v).resolve_left ha).1 a m
      simpa [encode, op, ha, coefficientProduct] using sub_eq_zero.mpr he
  · left; intro a
    by_cases ha : AddOK A f v (wire v)
    · simp [encode, op, ha]
    · simpa [encode, op, ha, coefficientProduct] using ((hgate v).resolve_left ha).2.1 a t ht
  · left; intro a
    by_cases ha : AddOK A f v (wire v)
    · simp [encode, op, ha]
    · simpa [encode, op, ha] using ((hgate v).resolve_left ha).2.2 a b hb m hm
  · left; intro a; simp [encode, hfin v hv]

private theorem row_add {I : Type} [Fintype I] (v : Fin s) (src : I → Fin s)
    (he : ∀ i, src i < v) (hc : Fintype.card I ≤ s)
    (hv : ∀ m, Residual f (fun a => A v a m - ∑ i, A (src i) a m)) : Row A f v := by
  classical
  let e : I ↪ Fin s := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb hc)
  let w : Fin s → Wire n s ℓ r := Function.extend e (fun i => Wire.link (src i))
    (fun _ => Wire.const (fun _ => 0))
  have wi (i : I) : w (e i) = Wire.link (src i) := e.injective.extend_apply _ _ _
  have wo (b : Fin s) (hb : b ∉ univ.image e) : w b = Wire.const (fun _ => 0) := by
    have hn : ¬ ∃ i, e i = b := by simpa using hb
    simp [w, hn]
  refine ⟨w, ?_, Or.inl ?_⟩
  · intro b
    by_cases hb : b ∈ univ.image e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [wi]; exact he i
    · rw [wo b hb]; exact local_const _
  · intro m
    have eq (a : Args n ℓ r) : (∑ b, Wire.read A a m (w b)) = ∑ i, A (src i) a m := by
      rw [← sum_subset (subset_univ (univ.image e)) (fun b _ h => by simp [wo b h, Wire.read]),
        sum_image e.injective.injOn]
      simp [wi, Wire.read]
    simp_rw [eq]
    exact hv m

private theorem row_pad (v : Fin s) (hv : ∀ a m, A v a m = 0) : Row A f v := by
  refine ⟨fun _ => .const (fun _ => 0), fun _ => local_const _, Or.inl ?_⟩
  exact fun m => Or.inl fun a => by simp [Wire.read, hv]

private theorem row_mul (hl : 0 < ℓ) (hs : ℓ + 2 ≤ s) (v : Fin s) (j : Fin n)
    (k d : Fin (ℓ + 1)) (z : Fin r × Bool)
    (hv : ∀ a m, A v a m = term d.val j k (a z) m)
    (w₀ : Wire n s ℓ r) (hw₀ : w₀.Ok v)
    (hval : ∀ a m, Wire.read A a m w₀ = value j.val (d.val - k.val) (a z) m) : Row A f v := by
  let w : Fin s → Wire n s ℓ r := fun b =>
    if b.val < k.val then .var j else if b.val = k.val then w₀ else
    if b.val = ℓ + 1 then .const (fun a => gateBit d.val j k (a z)) else .const (fun _ => 1)
  have wr (a : Args n ℓ r) (m : Mono n ℓ) (b : Fin s) :
      Wire.read A a m (w b) = factor j k d (a z) b.val m := by
    unfold w factor
    split_ifs <;> first | exact hval a m | simp [Wire.read, *]
  refine ⟨w, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
  · intro b
    unfold w
    split_ifs
    · trivial
    · exact hw₀
    · exact local_gateBit z _ _ _
    · exact local_const _
  · intro a m
    simp_rw [wr, hv]
    exact convolution j k d _ hl hs m
  · intro a t ht
    simp_rw [wr]
    exact overflow j k d _ hl (by omega) t ht
  · intro a b hb m hm
    rw [wr]
    exact trailing j k d _ _ hb _ hm

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

/-! ## Scheduling all selectors and the final addition -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open MvPolynomial Finset

/- Number a finite set of instructions in any order respecting their levels, leaving
room for the final gate. -/
private theorem schedule {I : Type} [Fintype I] (level : I → ℕ) {s : ℕ} (h : Fintype.card I < s) :
    ∃ e : I ↪ Fin s, (∀ i, (e i).val + 1 < s) ∧ ∀ i j, level i < level j → e i < e j := by
  classical
  let u := Fintype.equivFin I
  let key := fun i => level i * Fintype.card I + (u i).val
  have lt (i j : I) (hij : level i < level j) : key i < key j := by
    have t := Nat.mul_le_mul_right (Fintype.card I) hij
    rw [Nat.succ_mul] at t
    have := (u i).isLt
    unfold key
    omega
  have inj : Function.Injective key := by
    intro i j he
    have e : level i = level j := by
      rcases lt_trichotomy (level i) (level j) with l | l | l
      · exact (ne_of_lt (lt i j l) he).elim
      · exact l
      · exact (ne_of_lt (lt j i l) he.symm).elim
    apply u.injective
    apply Fin.ext
    simp only [key, e, Nat.add_left_cancel_iff] at he
    exact he
  let before (i : I) := univ.filter (fun j => key j < key i)
  have small (i : I) : (before i).card < Fintype.card I := by
    rw [← card_univ]
    exact card_lt_card ⟨filter_subset _ _, fun e => lt_irrefl _ (mem_filter.mp (e (mem_univ i))).2⟩
  let pos (i : I) : Fin s := ⟨(before i).card, (small i).trans h⟩
  have mono (i j : I) (hij : key i < key j) : pos i < pos j := by
    apply Fin.mk_lt_mk.mpr
    apply card_lt_card
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans hij⟩
    · exact fun e => lt_irrefl _ (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ i,hij⟩))).2
  have hinj : Function.Injective pos := by
    intro i j e
    rcases lt_trichotomy (key i) (key j) with l | l | l
    · exact (ne_of_lt (mono i j l) e).elim
    · exact inj l
    · exact (ne_of_lt (mono j i l) e.symm).elim
  exact ⟨⟨pos,hinj⟩, fun i => lt_of_le_of_lt (small i) h, fun i j hl => mono i j (lt i j hl)⟩

private abbrev Slot (n ℓ r : ℕ) := Fin n × (Fin r × Bool) × Fin (ℓ + 1) × Option (Fin (ℓ + 1))

variable {n s ℓ r : ℕ}

private def level : Slot n ℓ r → ℕ
  | (j,_,_,some _) => 2 * j.val
  | (j,_,_,none) => 2 * j.val + 1

private def slotValue : Slot n ℓ r → Args n ℓ r → Mono n ℓ → Bit
  | (j,z,d,some k), a, m => term d.val j k (a z) m
  | (j,z,d,none), a, m => value (j.val + 1) d.val (a z) m

private theorem slot_local (i : Slot n ℓ r) (m : Mono n ℓ) : Local (fun a => slotValue i a m) := by
  rcases i with ⟨j,z,d,_ | k⟩
  · exact local_value z _ _ m
  · exact local_term z _ _ _ m

variable (A : Coefs n s ℓ r) (f : MvPolynomial (Fin n) Bit)
    (e : Slot n ℓ r ↪ Fin s) (hmono : ∀ i j, level i < level j → e i < e j)
    (ha : ∀ i, A (e i) = slotValue i)

include hmono ha in
private theorem slot_row (hl : 0 < ℓ) (hs : ℓ + 2 ≤ s) (i : Slot n ℓ r) : Row A f (e i) := by
  rcases i with ⟨j,z,d,_ | k⟩
  · apply row_add A f _ (fun k : Fin (ℓ + 1) => e (j,z,d,some k))
    · intro k
      apply hmono
      simp [level]
    · rw [Fintype.card_fin]; omega
    · intro m
      left
      intro a
      simp only [ha, slotValue, term_sum, sub_self]
  · have hv : ∀ a m, A (e (j,z,d,some k)) a m = term d.val j k (a z) m := by
      intro a m; rw [ha]; rfl
    by_cases h : j.val = 0
    · refine row_mul A f hl hs _ j k d z hv (.const (fun _ => 1)) (local_const _) ?_
      intro a m
      simp [Wire.read, h, value_zero]
    · let j' : Fin n := ⟨j.val - 1, by omega⟩
      let d' : Fin (ℓ + 1) := ⟨d.val - k.val, by omega⟩
      refine row_mul A f hl hs _ j k d z hv (.link (e (j',z,d',none))) ?_ ?_
      · apply hmono
        simp only [level, j']
        omega
      · intro a m
        simp only [Wire.read, ha, slotValue, d', show j'.val + 1 = j.val by simp [j']; omega]

/- Parallel subcircuits: each can select zero, one monomial, or all monomials. -/
private theorem gadgets (f : MvPolynomial (Fin n) Bit) (hn : 0 < n) (hl : 0 < ℓ)
    (h : 2 * r * (n * (ℓ + 1) * (ℓ + 2) + ℓ + 2) + ℓ + 2 ≤ s) :
    Nonempty (Gadgets (s := s) (ℓ := ℓ) f r) := by
  classical
  have hs : ℓ + 2 ≤ s := by omega
  have hsize : Fintype.card (Slot n ℓ r) < s := by
    have he : Fintype.card (Slot n ℓ r) = 2 * r * (n * (ℓ + 1) * (ℓ + 2)) := by
      simp [Slot]; ring
    rw [he]
    have := Nat.mul_le_mul_left (2*r) (show n * (ℓ + 1) * (ℓ + 2) ≤
      n * (ℓ + 1) * (ℓ + 2) + ℓ + 2 by omega)
    omega
  obtain ⟨e, hlast, hmono⟩ := schedule level hsize
  let pad (v : Fin s) (_ : Args n ℓ r) (m : Mono n ℓ) :=
    if v.val + 1 = s then f.coeff (exponent m) else 0
  let C : Coefs n s ℓ r := Function.extend e slotValue pad
  have he (i) : C (e i) = slotValue i := e.injective.extend_apply _ _ _
  have hp (v : Fin s) (hv : ¬ ∃ i, e i = v) : C v = pad v := by simp [C, hv]
  have last (v : Fin s) (hv : v.val + 1 = s) (a : Args n ℓ r) (m : Mono n ℓ) :
      C v a m = f.coeff (exponent m) := by
    have hne : ¬ ∃ i, e i = v := by rintro ⟨i,rfl⟩; exact (hlast i).ne hv
    rw [hp v hne]; simp [pad, hv]
  refine assemble C f ?_ ?_ last
  · intro v m
    by_cases hv : ∃ i, e i = v
    · obtain ⟨i,rfl⟩ := hv
      simp_rw [he]
      exact slot_local i m
    · simp_rw [hp v hv]
      exact local_const _
  intro v
  by_cases hv : ∃ i, e i = v
  · obtain ⟨i,rfl⟩ := hv
    exact slot_row C f e hmono he hl hs i
  by_cases hfin : v.val + 1 = s
  · let j : Fin n := ⟨n-1, by omega⟩
    let zLast (z : Fin r × Bool) : Slot n ℓ r := (j,z,Fin.last ℓ,none)
    refine row_add C f v (fun z => e (zLast z)) ?_ ?_ ?_
    · intro z
      have := hlast (zLast z)
      exact Fin.lt_def.mpr (by omega)
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have := Nat.mul_le_mul_left (2*r) (show 1 ≤ n * (ℓ + 1) * (ℓ + 2) + ℓ + 2 by omega)
      omega
    · intro m
      refine Or.inr ⟨m, fun a => ?_⟩
      simp only [last v hfin, he, zLast, slotValue, Fin.val_last,
        show j.val + 1 = n by simp [j]; omega, value_final hn]
  · apply row_pad C f v
    intro a m; rw [hp v hv]; simp [pad, hfin]

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

/-! ## Degenerate cases and estimates on the encoding parameter -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open Cslib.Complexity.Algebraic MvPolynomial

/- Number of distinct monomials of a PCR derivation. -/
private def pcrSize {n s ℓ : ℕ} (π : List (PCRPolynomial n s ℓ)) : ℕ :=
  (π.toFinset.biUnion (fun p => p.support)).card

/- Soundness: a Boolean point satisfying `algCircuit f` rules out every refutation. -/
private theorem no_refutation_of_satisfiable {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (α : EncodingVariable n s ℓ → ZMod 2) (hα : ∀ q ∈ algCircuit f, eval α q = 0)
    (π : List (PCRPolynomial n s ℓ)) : ¬ pcrRefutation f π := by
  rintro ⟨hlast, hstep⟩
  let β : EncodingVariable n s ℓ × Bool → ZMod 2 := fun x => if x.2 then 1 - α x.1 else α x.1
  have hbool : ∀ z : ZMod 2, z ^ 2 - z = 0 := by decide
  have key : ∀ i : ℕ, ∀ h : i < π.length, eval β (π[i]'h) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h
      have hprev : ∀ q ∈ π.take i, eval β q = 0 := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        rw [List.getElem_take]
        simp only [List.length_take] at hj
        exact ih j (lt_of_lt_of_le hj (min_le_left _ _)) _
      rcases hstep ⟨i, h⟩ with ⟨q, hq, hp⟩ | ⟨x, hp⟩ | ⟨x, hp⟩ | ⟨q, hq, r, hr, a, b, hp⟩ |
          ⟨q, hq, x, hp⟩
      · simp only [List.get_eq_getElem] at hp
        rw [hp, eval_rename]
        exact hα q hq
      · simp only [List.get_eq_getElem] at hp
        rw [hp]
        simpa using hbool (β x)
      · simp only [List.get_eq_getElem] at hp
        rw [hp]
        simp [β]
      · simp only [List.get_eq_getElem] at hp
        rw [hp]
        simp [hprev q hq, hprev r hr]
      · simp only [List.get_eq_getElem] at hp
        rw [hp]
        simp [hprev q hq]
  have hmem : (1 : PCRPolynomial n s ℓ) ∈ π := List.mem_of_getLast? hlast
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
  have := key j hj
  rw [hjeq, map_one] at this
  exact one_ne_zero this

/- The satisfying point for `ℓ * n = 0`: one `+` gate, the last, adds the constant `f 0`. -/
private def degenerateAssignment {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) :
    EncodingVariable n s ℓ → ZMod 2
  | .coefficient _ v => if v.val + 1 = s then f.coeff 0 else 0
  | .inputCoefficient _ v b => if v.val + 1 = s ∧ b.val = 0 then f.coeff 0 else 0
  | .inputConstant v b => if v.val + 1 = s ∧ b.val = 0 then f.coeff 0 else 0
  | _ => 0

/- **Degenerate cases.** For `ℓ * n = 0` every `algCircuit f` is satisfiable (or empty),
so it has no refutation. -/
private theorem degenerate {n s ℓ : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (h : ℓ * n = 0)
    (π : List (PCRPolynomial n s ℓ)) : ¬ pcrRefutation f π := by
  classical
  have hexp : ∀ m : Monomial n ℓ, exponent m = 0 := by
    intro m
    ext j
    rcases Nat.mul_eq_zero.mp h with hl | hn
    · subst hl
      simp [exponent]
    · subst hn
      exact j.elim0
  have hsum : ∀ (v : Fin s) (c : ZMod 2), (∑ b : Fin s, if b.val = 0 then c else 0) = c := by
    intro v c
    rw [Finset.sum_eq_single ⟨0, v.pos⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [this]
    · simp
  apply no_refutation_of_satisfiable f (degenerateAssignment f)
  intro q hq
  rcases hq with ⟨v, b, m, rfl⟩ | ⟨v, b, j, j', -, rfl⟩ | ⟨v, b, rfl⟩ | ⟨v, b, j, m, rfl⟩ |
      ⟨v, b, w, w', -, -, -, rfl⟩ | ⟨v, b, rfl⟩ | ⟨v, b, w, -, m, rfl⟩ | ⟨v, m, rfl⟩ |
      ⟨v, m, rfl⟩ | ⟨v, t, -, rfl⟩ | ⟨v, b, -, m, -, rfl⟩ | ⟨v, hv, m, rfl⟩
  · simp [constantMask, leafCoefficient, circuitPolynomial, ArithmeticCircuit.evaluate,
      polynomialOperand, ArithmeticOperand.evaluate, degenerateAssignment, hexp]
  · simp [variableMask, degenerateAssignment]
  · simp [variableMask, degenerateAssignment]
  · simp [variableMask, degenerateAssignment]
  · simp [degenerateAssignment]
  · simp [degenerateAssignment]
  · simp [degenerateAssignment]
  · by_cases hv : v.val + 1 = s
    · simp [degenerateAssignment, hv, hsum v]
    · simp [degenerateAssignment, hv]
  · simp [degenerateAssignment]
  · simp [degenerateAssignment]
  · simp [degenerateAssignment]
  · simp [degenerateAssignment, hv, hexp]

private theorem card_monomials_le (n ℓ : ℕ) : (monomials n ℓ).card ≤ 2 ^ (ℓ * n) := by
  classical
  calc (monomials n ℓ).card ≤ (Finset.univ : Finset (Exponents n ℓ)).card :=
        Finset.card_filter_le _ _
    _ = (ℓ + 1) ^ n := by simp [Finset.card_univ]
    _ ≤ (2 ^ ℓ) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self n
    _ = 2 ^ (ℓ * n) := by rw [← pow_mul]

private theorem encodingParameter_le (n s ℓ : ℕ) (h1 : 1 ≤ ℓ * n) :
    encodingParameter n s ℓ ≤ s + ℓ * n + 2 ^ ((ℓ * n) * (ℓ * n)) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hl : 1 ≤ ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  unfold encodingParameter
  have h2 : (monomials n ℓ).card ^ ℓ ≤ 2 ^ ((ℓ * n) * (ℓ * n)) :=
    calc (monomials n ℓ).card ^ ℓ ≤ (2 ^ (ℓ * n)) ^ ℓ :=
          Nat.pow_le_pow_left (card_monomials_le n ℓ) ℓ
      _ = 2 ^ ((ℓ * n) * ℓ) := by rw [← pow_mul]
      _ ≤ 2 ^ ((ℓ * n) * (ℓ * n)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right ℓ hn))
  have h3 : n ≤ ℓ * n := Nat.le_mul_of_pos_left n hl
  omega

private theorem arith_two_pow (u c : ℝ) (hu1 : 1 ≤ u) (hc : 1 ≤ c) :
    u ^ c + u + (2 : ℝ) ^ (u ^ 2) + 1 ≤ (2 : ℝ) ^ (2 + 2 * c * u + u ^ 2) := by
  have hu0 : 0 ≤ u := by linarith
  have hu2 : u ≤ (2 : ℝ) ^ u := by
    have := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (p := u) (by norm_num) hu1
    norm_num at this
    linarith
  set X : ℝ := 2 + 2 * c * u + u ^ 2 with hX
  have hq : (2 : ℝ) ^ (X - 2) = (2 : ℝ) ^ X / 4 := by
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  have key : ∀ y : ℝ, y ≤ X - 2 → (2 : ℝ) ^ y ≤ (2 : ℝ) ^ X / 4 := fun y hy => by
    rw [← hq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have ha : u ^ c ≤ (2 : ℝ) ^ X / 4 := by
    calc u ^ c ≤ ((2 : ℝ) ^ u) ^ c := Real.rpow_le_rpow hu0 hu2 (by linarith)
      _ = (2 : ℝ) ^ (u * c) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ X / 4 := key _ (by nlinarith)
  have hb : u ≤ (2 : ℝ) ^ X / 4 := hu2.trans (key _ (by nlinarith))
  have hc' : (2 : ℝ) ^ (u ^ 2) ≤ (2 : ℝ) ^ X / 4 := key _ (by nlinarith)
  have hd : (1 : ℝ) ≤ (2 : ℝ) ^ X / 4 := by
    have := key 0 (by nlinarith)
    simpa using this
  linarith

private theorem arith_exponent (u c K : ℝ) (hu1 : 1 ≤ u) (hc : 1 ≤ c) (hK : 1 ≤ K)
    (hu : K * (3 + 2 * c) < u) : (2 + 2 * c * u + u ^ 2) * K < u ^ 3 := by
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hcu : c * u ≤ c * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h0 : 2 + 2 * c * u + u ^ 2 ≤ (3 + 2 * c) * u ^ 2 := by nlinarith
  have h1 : (2 + 2 * c * u + u ^ 2) * K ≤ K * (3 + 2 * c) * u ^ 2 := by
    have := mul_le_mul_of_nonneg_right h0 (by linarith : (0 : ℝ) ≤ K)
    linarith
  have h2 : K * (3 + 2 * c) * u ^ 2 < u * u ^ 2 := by nlinarith
  nlinarith

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

/-! ## Restricting a PCR refutation and applying the invariant -/

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

open MvPolynomial Marginal

section PCR

variable {H M V : Type} [Fintype H] [DecidableEq H] [Nonempty H]
  [Fintype M] [DecidableEq M]

/- The target coefficient remaining after accounting for all frozen blocks. -/
private def resid (u : World H) (t : M → Bit) (m : M) : Bit := t m - ∑ i, if (u i).2 then 1 else 0

private def select (u : World H) (t : M → Bit) : Option M → Mode M
  | none => none
  | some m => if resid u t m = 0 then none else some (some m)

omit [Fintype M] [Nonempty H] in
private theorem output_select (u : World H) (t : M → Bit) (m : M) (s : State M H) (i : H) :
    output m (select u t (label s i)) = resid u t m * edge m i s := by
  rw [edge_label]
  cases h : label s i with
  | none => simp [select, output]
  | some j =>
    by_cases e : j = m
    · subst j
      have dich : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
      rcases dich (resid u t m) with h | h <;> simp [select, h, output]
    · by_cases hz : resid u t j = 0 <;> simp [select, hz, e, output]

omit [Fintype M] [Nonempty H] in
private theorem output_resid (u : World H) (t : M → Bit) (m : M) (s : State M H) :
    t m - ∑ i, output m (freeze u (select u t ∘ label s) i) = resid u t m * miss m s := by
  have pair (i : H) : (∑ b, output m (freeze u (select u t ∘ label s) (i,b))) =
      (if (u i).2 then 1 else 0) + resid u t m * edge m i s := by
    rw [← output_select, Fintype.sum_bool]
    cases h : u i with
    | mk a b => cases a <;> cases b <;> simp [freeze, h, output, add_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [pair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sub_sub, miss_eq, Pi.sub_apply,
    Finset.sum_apply, Pi.one_apply, mul_sub, mul_one]
  rfl

private def twin (α : (H × Bool → Mode M) → V → Bit) (a : H × Bool → Mode M)
    (x : V × Bool) : Bit := if x.2 then 1 - α a x.1 else α a x.1

omit [DecidableEq H] [DecidableEq M] [Fintype H] [Fintype M] [Nonempty H] in
private theorem local_twin (α : (H × Bool → Mode M) → V → Bit)
    (hl : ∀ x, Local (fun a => α a x)) (x : V × Bool) : Local (fun a => twin α a x) := by
  rcases hl x.1 with ⟨c,hc⟩ | ⟨i,g,hg,he⟩
  · exact Or.inl ⟨if x.2 then 1 - c else c, fun a => by simp [twin, hc]⟩
  · refine Or.inr ⟨i, (fun v => if x.2 then 1 - g v else g v), ?_, fun a => by simp [twin, he]⟩
    cases x.2 <;> simp [hg]

private theorem vanishes_mul (α : (H × Bool → Mode M) → V → Bit)
    (hl : ∀ x, Local (fun a => α a x)) (u : World H) (β : Option M → Mode M)
    (d : ℕ) (h : 2 * d < Fintype.card H) (q : MvPolynomial V Bit) (x : V)
    (hlo : Low d (restrict α u β (X x * q))) (hq : Vanishes d (restrict α u β q)) :
    Vanishes d (restrict α u β (X x * q)) := by
  obtain ⟨i, g, he⟩ : ∃ i : H, ∃ g : Option M → Bit, ∀ s : State M H,
      α (freeze u (β ∘ label s)) x = g (label s i) := by
    rcases hl x with ⟨c,hc⟩ | ⟨i,g,_,hg⟩
    · exact ⟨Classical.arbitrary H, fun _ => c, fun _ => hc _⟩
    · exact ⟨i.1, fun z => g (freeze u (fun _ => β z) i), fun s => hg (freeze u (β ∘ label s))⟩
  have eq : restrict α u β (X x * q) = restrict α u β q * (fun s => g (label s i)) := by
    funext s
    simp [restrict, he s, mul_comm]
  rw [eq] at hlo ⊢
  exact Vanishes.mul_local hq i g hlo h

/- A PCR refutation under a restriction to local functions on `H` cannot have every
line of low block degree when all base axioms vanish against good moments. -/
private theorem pcr_contradiction {n s ℓ : ℕ} (f : MvPolynomial (Fin n) Bit)
    (α : (H × Bool → Mode M) → EncodingVariable n s ℓ → Bit)
    (hl : ∀ x, Local (fun a => α a x)) (u : World H) (β : Option M → Mode M)
    (d : ℕ) (h : 2 * d < Fintype.card H)
    (hS : ∀ q ∈ algCircuit f, Vanishes d (restrict α u β q))
    (π : List (PCRPolynomial n s ℓ)) (hπ : pcrRefutation f π)
    (hlo : ∀ q ∈ π, Low d (restrict (twin α) u β q)) : False := by
  let R := restrict (twin α) u β
  have key : ∀ i : ℕ, ∀ hi : i < π.length, Vanishes d (R (π[i]'hi)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hprev : ∀ q ∈ π.take i, Vanishes d (R q) := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        rw [List.getElem_take]
        simp only [List.length_take] at hj
        exact ih j (by omega) _
      have low := hlo π[i] (List.getElem_mem hi)
      have step := hπ.2 ⟨i,hi⟩
      simp only [List.get_eq_getElem] at step
      rcases step with ⟨q,hq,eq⟩ | ⟨x,eq⟩ | ⟨x,eq⟩ | ⟨q,hq,r,hr,a,b,eq⟩ | ⟨q,hq,x,eq⟩
      · have e : R π[i] = restrict α u β q := by
          funext s
          rw [eq]
          simp only [R, restrict, eval_rename]
          rfl
        rw [e]
        exact hS q hq
      · have hb : ∀ z : Bit, z ^ 2 - z = 0 := by decide
        have e : R π[i] = 0 := by funext s; simp [eq, R, restrict, hb]
        rw [e]
        exact Vanishes.zero _
      · have e : R π[i] = 0 := by funext s; simp [eq, R, restrict, twin]
        rw [e]
        exact Vanishes.zero _
      · have e : R π[i] = a • R q + b • R r := by funext s; simp [eq, R, restrict]
        rw [e]
        exact ((hprev q hq).smul a).add ((hprev r hr).smul b)
      · rw [eq] at low ⊢
        exact vanishes_mul _ (local_twin α hl) u β d h q x low (hprev q hq)
  obtain ⟨i,hi,h1⟩ := List.mem_iff_getElem.mp (List.mem_of_getLast? hπ.1)
  have hv := key i hi
  rw [h1, show R 1 = 1 by funext s; simp [R, restrict]] at hv
  obtain ⟨E, hE, he⟩ := normalised (P := M) d h.le
  exact one_ne_zero (he.symm.trans (hv E hE))

end PCR

/- Freezing one of each pair of subcircuits reduces a small proof to bounded block degree.
The remaining subcircuits would give a functional pigeonhole refutation. -/
private theorem block_bound {n s ℓ d : ℕ} (f : MvPolynomial (Fin n) Bit)
    (hd : 1 ≤ d) (g : Gadgets (s := s) (ℓ := ℓ) f (8 * d))
    (π : List (PCRPolynomial n s ℓ)) (hπ : pcrRefutation f π) : 2 ^ d ≤ pcrSize π := by
  classical
  by_contra! hsize
  have : Nonempty (Fin (8 * d)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hu⟩ := restriction (twin g.inp) d _ hsize
  let t := fun m : Monomial n ℓ => f.coeff (exponent m)
  have hres : ∀ q ∈ algCircuit f, Vanishes (3 * d) (restrict g.inp u (select u t) q) := by
    intro q hq
    rcases g.valid q hq with hz | ⟨m,hm⟩
    · have eq : restrict g.inp u (select u t) q = 0 := by funext s; exact hz _
      rw [eq]
      exact Vanishes.zero _
    · have eq : restrict g.inp u (select u t) q = resid u t m • miss m := by
        funext s
        exact (hm _).trans (output_resid u t m s)
      rw [eq]
      exact (Vanishes.miss (by omega) m).smul _
  refine pcr_contradiction f _ g.locality u (select u t) _ (by simp; omega) hres π hπ ?_
  intro q hq
  exact low_poly _ (local_twin g.inp g.locality) _ _ _ q fun μ hμ =>
    hu μ (Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hμ⟩)

private theorem budget (n ℓ s : ℕ) (h1 : 1 ≤ ℓ * n) (h : ((ℓ * n : ℕ) : ℝ) ^ (16 : ℝ) ≤ (s : ℝ))
    (hT : 1024 ≤ (s : ℝ) ^ (1 / 4 : ℝ)) :
    ∃ d : ℕ, 1 ≤ d ∧ (s : ℝ) ^ (1 / 4 : ℝ) ≤ d ∧
      2 * (8 * d) * (n * (ℓ + 1) * (ℓ + 2) + ℓ + 2) + ℓ + 2 ≤ s := by
  let u := (s : ℝ) ^ (1 / 4 : ℝ)
  change 1024 ≤ u at hT
  have hu : (s : ℝ) = u ^ 4 := by
    unfold u
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  let L := ℓ * n
  have hL : 1 ≤ L := h1
  have hLu : (L : ℝ) ^ 4 ≤ u := by
    have h' := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), show (16 : ℝ) * (1 / 4) = 4 by norm_num] at h'
    simpa only [L, u, Real.rpow_ofNat] using h'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLu' : (L : ℝ) ^ 2 ≤ u := (pow_le_pow_right₀ hL1 (show 2 ≤ 4 by decide)).trans hLu
  have hnl : 0 < ℓ ∧ 0 < n := by
    constructor <;> apply Nat.pos_of_ne_zero <;> rintro rfl <;> simp at h1
  have hn : n ≤ L := Nat.le_mul_of_pos_left n hnl.1
  have hl : ℓ ≤ L := Nat.le_mul_of_pos_right ℓ hnl.2
  have hC : n * (ℓ + 1) * (ℓ + 2) + ℓ + 2 ≤ 9 * L ^ 2 := by
    have e : n * (ℓ + 1) ≤ 2 * L := by rw [mul_add, mul_one, mul_comm n ℓ]; change L + n ≤ _; omega
    have e₂ : ℓ + 2 ≤ 3 * L := by omega
    nlinarith [Nat.mul_le_mul e e₂, Nat.mul_le_mul_right L hL]
  have hcr : (n : ℝ) * (ℓ + 1) * (ℓ + 2) + ℓ + 2 ≤ 9 * (L : ℝ) ^ 2 := by exact_mod_cast hC
  have hrl : (ℓ : ℝ) ≤ L := by exact_mod_cast hl
  have hu' : (ℓ : ℝ) + 2 ≤ 3 * u := by nlinarith
  have hceil : (⌈u⌉₊ : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨⌈u⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil u, ?_⟩
  suffices (2 : ℝ) * (8 * ⌈u⌉₊) * (n * (ℓ + 1) * (ℓ + 2) + ℓ + 2) + ℓ + 2 ≤ s by
    exact_mod_cast this
  rw [hu]
  have hmul := mul_le_mul (show (2 : ℝ) * (8 * ⌈u⌉₊) ≤ 32 * u by linarith)
    (show (n : ℝ) * (ℓ + 1) * (ℓ + 2) + ℓ + 2 ≤ 9 * u by linarith)
    (by positivity) (by linarith)
  have hu2 : 1024 ≤ u ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)]

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds.Blocks

end

namespace Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds

open Blocks

-- Only the displayed coefficients of `f` occur in the axioms. The estimate therefore
-- holds even for a target with further terms above the truncation degree.
private theorem coefficient_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ threshold : ℕ,
      ∀ n ℓ s : ℕ, ∀ f : MvPolynomial (Fin n) (ZMod 2),
        ((ℓ * n : ℕ) : ℝ) ^ c ≤ (s : ℝ) → threshold ≤ encodingParameter n s ℓ →
        ∀ π : List (PCRPolynomial n s ℓ), pcrRefutation f π →
          encodingParameter n s ℓ ^ k < (π.toFinset.biUnion (fun p => p.support)).card := by
  refine ⟨16, by norm_num, fun k => ?_⟩
  let K := ((k + 1 : ℕ) : ℝ)
  let U := K * (3 + 2 * 16) + 1024
  refine ⟨⌈U ^ (16 : ℕ) + U + (2 : ℝ) ^ (U ^ 2)⌉₊ + 1, ?_⟩
  intro n ℓ s f hs hE π hπ
  by_cases h0 : ℓ * n = 0
  · exact absurd hπ (degenerate f h0 π)
  have h1 : 1 ≤ ℓ * n := Nat.one_le_iff_ne_zero.mpr h0
  let u := (s : ℝ) ^ (1 / 16 : ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hsu : (s : ℝ) = u ^ (16 : ℝ) := by
    unfold u
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hLu : ((ℓ * n : ℕ) : ℝ) ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) hs (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← Real.rpow_mul (by positivity), show (16 : ℝ) * (1 / 16) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have hu1 : 1 ≤ u := le_trans (by exact_mod_cast h1) hLu
  let E := encodingParameter n s ℓ
  have hEu : (E : ℝ) ≤ u ^ (16 : ℝ) + u + (2 : ℝ) ^ (u ^ 2) := by
    rw [← hsu]
    have he := encodingParameter_le n s ℓ h1
    have he' : (E : ℝ) ≤ s + ((ℓ * n : ℕ) : ℝ) + (2 : ℝ) ^ ((ℓ * n) * (ℓ * n)) := by
      exact_mod_cast he
    refine he'.trans (add_le_add (add_le_add le_rfl hLu) ?_)
    rw [← Real.rpow_natCast, Nat.cast_mul, ← sq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (pow_le_pow_left₀ (by positivity) hLu 2)
  have hU : U < u := by
    by_contra! h
    have hb := hEu.trans (add_le_add (add_le_add (Real.rpow_le_rpow hu h (by norm_num)) h)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pow_le_pow_left₀ hu h 2)))
    rw [Real.rpow_ofNat] at hb
    exact (not_le.mpr (show (⌈U ^ (16 : ℕ) + U + (2 : ℝ) ^ (U ^ 2)⌉₊ : ℕ) < E from hE))
      (by exact_mod_cast hb.trans (Nat.le_ceil _))
  have hK : 1 ≤ K := by unfold K; exact_mod_cast Nat.succ_pos _
  have hbig : K * (3 + 2 * 16) < u := by unfold U at hU; linarith
  have hu3 : u ^ (3 : ℕ) ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hsu, ← Real.rpow_mul hu, show (16 : ℝ) * (1 / 4) = 4 by norm_num, Real.rpow_ofNat]
    exact pow_le_pow_right₀ hu1 (by decide)
  have hT : 1024 ≤ (s : ℝ) ^ (1 / 4 : ℝ) := by
    have : (1024 : ℝ) < u := by unfold U at hU; linarith
    exact this.le.trans ((le_self_pow₀ hu1 (by decide : (3 : ℕ) ≠ 0)).trans hu3)
  obtain ⟨d, hd, hsd, hb⟩ := budget n ℓ s h1 hs hT
  obtain ⟨g⟩ := gadgets f (Nat.pos_of_ne_zero (by rintro rfl; simp at h1))
    (Nat.pos_of_ne_zero (by rintro rfl; simp at h1)) hb
  have hbd := block_bound f hd g π hπ
  have he1 : (E : ℝ) ≤ (2 : ℝ) ^ (2 + 2 * 16 * u + u ^ 2) := by
    linarith [arith_two_pow u 16 hu1 (by norm_num)]
  have hex := arith_exponent u 16 K hu1 (by norm_num) hK hbig
  have hlt : (E : ℝ) ^ (k + 1) < (2 : ℝ) ^ d := by
    apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) he1 _)
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) d]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (hex.trans_le (hu3.trans hsd))
  have he0 : 1 ≤ E := by change _ ≤ E at hE; omega
  have : E ^ (k + 1) < 2 ^ d := by exact_mod_cast hlt
  exact (Nat.pow_le_pow_right he0 (Nat.le_succ k)).trans_lt (this.trans_le hbd)

/-- **PCR cannot efficiently prove algebraic circuit lower bounds.** There is a positive
real constant `c` such that, uniformly over all polynomials `f` in `n` variables over
`𝔽₂` of total degree at most `ℓ` and all bounds `s ≥ (ℓ n)^c`, the number of distinct
monomials in every PCR refutation of `AlgCircuit(f,s,ℓ)` grows faster than every
polynomial in the encoding's size parameters. For each exponent `k`, an eventual
threshold is independent of `f`, `n`, `s`, and `ℓ`. No hardness or unsatisfiability
assumption is imposed on `f`. Polynomial identity is formal, not pointwise over `𝔽₂`.

Source: M. Garlík, S. Gryaznov, J. Lu, R. Santhanam and I. Tzameret,
*Meta-Mathematics of Algebraic Complexity*, LICS 2026,
DOI: 10.4230/LIPIcs.LICS.2026.49, Theorem 2 and Definition 14;
arXiv:2610.33938v1 (2026), Theorem 1.2, Definitions 2.25 and 3.1, and the proof of Theorem 3.7. -/
public theorem pcr_algebraic_circuit_lower_bounds :
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ threshold : ℕ,
    ∀ n ℓ s : ℕ, ∀ f : MvPolynomial (Fin n) (ZMod 2),
      f.totalDegree ≤ ℓ → ((ℓ * n : ℕ) : ℝ) ^ c ≤ (s : ℝ) →
      threshold ≤ encodingParameter n s ℓ →
      ∀ π : List (PCRPolynomial n s ℓ), pcrRefutation f π →
        encodingParameter n s ℓ ^ k < (π.toFinset.biUnion (fun p => p.support)).card := by
  obtain ⟨c, hc, hk⟩ := coefficient_bound
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨T, hT⟩ := hk k
  exact ⟨T, fun n ℓ s f _hdeg => hT n ℓ s f⟩

end Cslib.TheoryOfComputation.PolynomialCalculusCircuitLowerBounds
