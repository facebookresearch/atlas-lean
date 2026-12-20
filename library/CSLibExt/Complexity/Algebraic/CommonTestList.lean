/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.ArithmeticCircuit
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic

/-!
# A common nonuniform test list for arithmetic circuits

A list sampled with replacement misses a nonzero polynomial only when every point is a root.
Count these lists for each circuit description and take the union. This gives a single list
working simultaneously for the entire bounded circuit class, rather than a fresh random test
for an already chosen circuit.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint draft, Example 16.1, printed pp. 282–283,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The finite description count below makes the variable and constant conventions explicit.
-/

public section

namespace Cslib.Complexity.Algebraic.CommonTestList

open Finset MvPolynomial

/-- **Source of a wire in a bounded arithmetic program.**
A wire selects a named constant from $K$, one of $n$ input variables, or one of the first $i$
gates. No self-reference or forward reference is possible.

Source: Arora and Barak, 8 January 2007 draft, Example 16.1, p. 282,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The finite alphabet of constants states
the encoding convention used here for the source's size-bounded circuits. -/
abbrev Wire (K : Type*) (n i : ℕ) := K ⊕ (Fin n ⊕ Fin i)

/-- **Straight-line descriptions with one output.**
Each of $m$ ordered binary gates has a three-valued operation tag (add, subtract, multiply) and
two wires to constants, inputs or earlier gates. A final wire selects the output. Unused gates
are permitted; inputs and output selection do not count as gates.

Source: Arora and Barak, 8 January 2007 draft, Example 16.1, p. 282,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is an explicit finite encoding for
the arithmetic circuits in the hitting-list assertion. -/
abbrev Code (K : Type*) (n m : ℕ) :=
  ((i : Fin m) → Fin 3 × Wire K n i.val × Wire K n i.val) × Wire K n m

private def operand {K R : Type*} {n i} (c : K → R) : Wire K n i → ArithmeticOperand R (Fin n) i
  | .inl a => .constant (c a)
  | .inr (.inl j) => .input j
  | .inr (.inr j) => .node j

private def gate {K R : Type*} {n i} (c : K → R) (g : Fin 3 × Wire K n i × Wire K n i) :
    ArithmeticGate R (Fin n) i :=
  if g.1 = 0 then .add (operand c g.2.1) (operand c g.2.2)
  else if g.1 = 1 then .sub (operand c g.2.1) (operand c g.2.2)
  else .mul (operand c g.2.1) (operand c g.2.2)

/-- **Interpret the bounded description as a scalar arithmetic circuit.**
The interpretation specifies the value of each named constant. The output circuit has exactly
$m$ gates with the indicated dependencies and one scalar output. The same description works
over field values and over formal polynomials.

Source: Arora and Barak, 8 January 2007 draft, Example 16.1, p. 282,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The syntax-to-circuit map is the local
implementation of the source's circuit evaluation model. -/
def circuit {K R : Type*} {n m : ℕ} (c : K → R) (P : Code K n m) :
    ArithmeticCircuit R (Fin n) Unit where
  size := m
  gate i := gate c (P.1 i)
  output _ := operand c P.2

private theorem operand_map {K F : Type*} [Field F] {n i : ℕ} (c : K → F)
    (x : Fin n → F) (o : Wire K n i) (v : Fin i → MvPolynomial (Fin n) F) (w : Fin i → F)
    (h : ∀ j, eval x (v j) = w j) :
    eval x ((operand (C ∘ c) o).evaluate X v) = (operand c o).evaluate x w := by
  rcases o with a | j | j <;> simp [operand, ArithmeticOperand.evaluate, h]

private theorem evaluates {K F : Type*} [Field F] {n m} (c : K → F) (P : Code K n m)
    (x : Fin n → F) : eval x ((circuit (C ∘ c) P).evaluate X ()) =
    (circuit c P).evaluate x () := by
  change eval x ((operand (C ∘ c) P.2).evaluate X _) = (operand c P.2).evaluate x _
  apply operand_map c x P.2
  intro i
  refine ArithmeticCircuit.evaluateNode.induct (circuit c P)
    (fun j ↦ eval x ((circuit (C ∘ c) P).evaluateNode X j) = (circuit c P).evaluateNode x j) ?_ i
  intro i ih
  rw [ArithmeticCircuit.evaluateNode.eq_1 (circuit (C ∘ c) P) X i,
    ArithmeticCircuit.evaluateNode.eq_1 (circuit c P) x i]
  change eval x ((gate (C ∘ c) (P.1 i)).evaluate X _) = (gate c (P.1 i)).evaluate x _
  unfold gate; split <;> try split
  all_goals simp only [ArithmeticGate.evaluate, map_add, map_sub, map_mul]
  all_goals congr 1 <;> apply operand_map <;> exact ih

private theorem code_count {K : Type*} [Fintype K] (n m : ℕ) (bound : Fintype.card K + n ≤ m) :
    Fintype.card (Code K n m) ≤ (12 * m ^ 2) ^ m * (2 * m) := by
  classical
  simp only [Code, Wire, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_sum]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _i : Fin m, (12 * m ^ 2) := by
        apply prod_le_prod; intro i _
        have h : Fintype.card K + (n + i.val) ≤ 2 * m := by have := i.isLt; omega
        calc
          _ ≤ 3 * ((2*m) * (2*m)) := by gcongr
          _ = _ := by ring
      _ = _ := by simp
  · omega

private theorem descriptions_lt (m : ℕ) (hm : 4 ≤ m) : (12*m ^ 2)^m * (2*m) < 10^(m ^ 2) := by
  have exp_bound (k : ℕ) : 24 * (k+4)^3 < 10^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have step : k+1+4 ≤ 2*(k+4) := by omega
      have hs := Nat.pow_le_pow_left step 3
      rw [show k+1+4 = (k+4)+1 by omega, pow_succ 10]; nlinarith
  have h : 24 * m ^ 3 < 10 ^ m := by simpa [Nat.sub_add_cancel hm] using exp_bound (m-4)
  have hm' : 2*m ≤ (2*m)^m := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2*m) (show 1 ≤ m by omega)
  calc
    _ ≤ (12*m ^ 2)^m * (2*m)^m := Nat.mul_le_mul_left _ hm'
    _ = (24*m ^ 3)^m := by rw [← mul_pow]; congr 1; ring
    _ < (10 ^ m)^m := Nat.pow_lt_pow_left h (by omega)
    _ = _ := by rw [← pow_mul, pow_two]

private theorem list_exists {I F : Type*} [Fintype I] [Field F] [Fintype F] {n t : ℕ}
    (poly : I → MvPolynomial (Fin n) F) (few : Fintype.card I < 10 ^ t) :
    ∃ xs : Fin t → Fin n → F, ∀ i, poly i ≠ 0 → 10*(poly i).totalDegree < Fintype.card F →
      ∃ j, eval (xs j) (poly i) ≠ 0 := by
  classical
  let W := Fin n → F
  let A := univ.filter (fun i ↦ poly i ≠ 0 ∧ 10*(poly i).totalDegree < Fintype.card F)
  let Z (i : I) := univ.filter (fun x : Fin n → F ↦ eval x (poly i) = 0)
  let B (i : I) := Fintype.piFinset (fun _ : Fin t ↦ Z i)
  have hz (i) (hi : i ∈ A) : 10 * (Z i).card ≤ Fintype.card W := by
    obtain ⟨hn, hd⟩ := (mem_filter.mp hi).2
    have sz := schwartz_zippel_totalDegree hn (univ : Finset F)
    have hq : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hh : (10 : ℚ≥0) * (poly i).totalDegree < Fintype.card F := by exact_mod_cast hd
    simp only [Fintype.piFinset_univ, card_univ] at sz
    change 10 * (Z i).card ≤ Fintype.card (Fin n → F)
    rw [Fintype.card_fun, Fintype.card_fin]; apply_mod_cast (show
      (10 : ℚ≥0) * (Z i).card ≤ (Fintype.card F : ℚ≥0)^n from ?_)
    have hh' := (div_le_div_iff₀ (pow_pos hq n) hq).mp sz
    change (Z i).card * (Fintype.card F : ℚ≥0) ≤ (poly i).totalDegree * _ at hh'
    apply le_of_mul_le_mul_right (a := (Fintype.card F : ℚ≥0)) _ hq
    calc
      _ = 10 * ((Z i).card * (Fintype.card F : ℚ≥0)) := by ring
      _ ≤ 10 * ((poly i).totalDegree * (Fintype.card F : ℚ≥0)^n) := by gcongr
      _ = (10 * (poly i).totalDegree) * (Fintype.card F : ℚ≥0)^n := by ring
      _ ≤ _ := by rw [mul_comm ((Fintype.card F : ℚ≥0)^n)]; gcongr
  have bad (i) (hi : i ∈ A) : 10 ^ t * (B i).card ≤ (Fintype.card W)^t := by
    simpa [B, Fintype.card_piFinset, ← mul_pow] using Nat.pow_le_pow_left (hz i hi) t
  have hu : 10 ^ t * (A.biUnion B).card ≤ A.card * (Fintype.card W)^t := calc
    _ ≤ 10 ^ t * ∑ i ∈ A, (B i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = _ := mul_sum ..
    _ ≤ ∑ _i ∈ A, (Fintype.card W)^t := sum_le_sum bad
    _ = _ := by simp
  have hA : A.card < 10 ^ t := (card_filter_le ..).trans_lt (by simpa using few)
  have pos : 0 < (Fintype.card W)^t := pow_pos Fintype.card_pos _
  have miss : (A.biUnion B).card < (univ : Finset (Fin t → W)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    by_contra! h; nlinarith [Nat.mul_le_mul_left (10 ^ t) h, Nat.mul_lt_mul_of_pos_right hA pos]
  obtain ⟨xs, _, out⟩ := exists_mem_notMem_of_card_lt_card miss
  refine ⟨xs, fun i hn hd ↦ ?_⟩
  by_contra! h; apply out; apply mem_biUnion.mpr
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hn, hd⟩, Fintype.mem_piFinset.mpr
    (fun j ↦ mem_filter.mpr ⟨mem_univ _, h j⟩)⟩

/-- **One quadratic-size test list hits all bounded arithmetic circuits at once.**
Fix a finite field $F$ of size $q$, a finite alphabet $K$ of constant names and their values
$c : K \to F$. Let $m \ge 4$ and $|K| + n \le m$. Then there is a list of $m^2$ points of $F^n$,
depending on $c$, such that every $m$-gate program over these constants whose formal output is a
nonzero polynomial of total degree $d$ with $10d < q$ has nonzero scalar output at some point of
the list. The points may repeat; neither the list nor its
construction is claimed to be uniformly polynomial-time computable.

Source: Arora and Barak, 8 January 2007 draft, Example 16.1, pp. 282–283,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The common quadratic-size list and field
size condition are from the source. The wire encoding, finite gate count and cutoff state the
size convention under which the counting proof works. -/
theorem common_list {K F : Type*} [Fintype K] [Field F] [Fintype F] (c : K → F) {n m : ℕ}
    (hm : 4 ≤ m) (bound : Fintype.card K + n ≤ m) : ∃ xs : Fin (m ^ 2) → Fin n → F,
    ∀ P : Code K n m, let Q := (circuit (C ∘ c) P).evaluate X ()
    Q ≠ 0 → 10 * Q.totalDegree < Fintype.card F → ∃ j, (circuit c P).evaluate (xs j) () ≠ 0 := by
  classical
  obtain ⟨xs, h⟩ := list_exists (t := m ^ 2)
    (fun P : Code K n m ↦ (circuit (C ∘ c) P).evaluate X ())
    ((code_count n m bound).trans_lt (descriptions_lt m hm))
  refine ⟨xs, fun P hn hd ↦ ?_⟩
  obtain ⟨j, hj⟩ := h P hn hd
  exact ⟨j, evaluates c P (xs j) ▸ hj⟩

end Cslib.Complexity.Algebraic.CommonTestList
