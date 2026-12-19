/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! # Uniform recognition of integer polynomial roots -/

public section

namespace IntegerRootSearch

open Finset

private abbrev Signed := ℕ × ℕ
private def val (p : Signed) : ℤ := (p.1 : ℤ) - p.2
private def plus (a b : Signed) : Signed := (a.1 + b.1, a.2 + b.2)
private def times (a b : Signed) : Signed :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private theorem val_plus (a b : Signed) : val (plus a b) = val a + val b := by
  simp [val, plus]; ring
private theorem val_times (a b : Signed) : val (times a b) = val a * val b := by
  simp [val, times]; ring

/-- **A finite code for an integer polynomial of variable arity.**
Store the number of variables together with a list of monomials. Each coefficient is a pair
of natural numbers denoting their integer difference. A monomial lists its variable indices,
repeating an index for a higher power. An empty list of indices gives a constant. An index
outside the declared arity denotes zero, so the semantics is total on all codes.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, Theorem 5.4.3, pp. 174–176, considers encoded integer polynomials.
The concrete monomial-list and signed-coefficient conventions are defined here. -/
abbrev Code := ℕ × List ((ℕ × ℕ) × List ℕ)

/-- **Interpretation as an ordinary multivariate polynomial.**
A code with arity $n$ gives an element of $\mathbb Z[X_0,\ldots,X_{n-1}]$: multiply each
integer coefficient by its listed variables and sum the terms. Out-of-range factors are zero,
and arity zero permits constant polynomials.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, Theorem 5.4.3, pp. 174–176, treats arbitrary integer polynomials.
This interpretation of the chosen codes, including the zero-variable case, is defined here. -/
noncomputable def polynomial (p : Code) : MvPolynomial (Fin p.1) ℤ :=
  (p.2.map fun m => MvPolynomial.C (val m.1) *
    (m.2.map fun i => if h : i < p.1 then MvPolynomial.X ⟨i, h⟩ else 0).prod).sum

/-- **The code covers every integer polynomial.**
For any arity $n$, every multivariate polynomial over the integers in those $n$ variables is
the interpretation of some finite monomial list with declared arity $n$. This is surjectivity,
not uniqueness of syntax; cancelling or redundant terms are allowed.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, Theorem 5.4.3, pp. 174–176, considers encodings of arbitrary integer
polynomials. Surjectivity of this particular monomial-list interpretation is proved here. -/
theorem polynomial_surjective (n : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    ∃ ts, polynomial (n, ts) = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨[((a.toNat, (-a).toNat), [])], ?_⟩
    simp only [polynomial, List.map_cons, List.map_nil, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero, val, Int.toNat_sub_toNat_neg]
  | add p q hp hq =>
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    exact ⟨s ++ t, by simp [polynomial]⟩
  | mul_X p i hp =>
    obtain ⟨s, rfl⟩ := hp
    refine ⟨s.map (fun m => (m.1, m.2 ++ [i.val])), ?_⟩
    simp only [polynomial, List.map_map]
    rw [← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro m _
    simp [i.isLt, mul_assoc]

private def monValue (xs : List Signed) (t : List ℕ) : Signed :=
  t.foldr (fun i b => times (xs.getD i (0,0)) b) (1,0)
private def polyValue (xs : List Signed) (ts : List (Signed × List ℕ)) : Signed :=
  ts.foldr (fun t b => plus (times t.1 (monValue xs t.2)) b) (0,0)

private theorem mon_spec (xs : List Signed) (t : List ℕ) :
    val (monValue xs t) = (t.map fun i => val (xs.getD i (0,0))).prod := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    change val (times (xs.getD i _) (monValue xs t)) = _
    rw [val_times, ih]; rfl

private theorem poly_spec (xs : List Signed) (ts : List (Signed × List ℕ)) :
    val (polyValue xs ts) =
      (ts.map fun m => val m.1 * (m.2.map fun i => val (xs.getD i (0,0))).prod).sum := by
  induction ts with
  | nil => rfl
  | cons m t ih =>
    change val (plus (times m.1 (monValue xs m.2)) (polyValue xs t)) = _
    rw [val_plus, val_times, mon_spec, ih]; rfl

private theorem evaluates (p : Code) (xs : List Signed) (hlen : xs.length = p.1) :
    MvPolynomial.eval (fun i => val (xs.getD i.val (0,0))) (polynomial p) =
      val (polyValue xs p.2) := by
  rw [poly_spec, polynomial, map_list_sum]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, MvPolynomial.eval_C, map_list_prod]
  congr 2
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases hi : i < p.1
  · simp [hi]
  · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xs.length ≤ i), val]

/-- **Executable check of a proposed integral root.**
For a polynomial code of arity $n$, check the length of a supplied list of signed coordinates
and test the polynomial for zero at that tuple. Each pair $(a,b)$ denotes the integer $a-b$;
noncanonical pairs representing the same integer are allowed. Wrong lengths are rejected.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, Theorem 5.4.3, pp. 175–176, tests successive integer tuples by
polynomial evaluation. The signed-pair arithmetic and length check are defined here. -/
def checksRoot (p : Code) (xs : List (ℕ × ℕ)) : Bool :=
  let y := polyValue xs p.2
  decide (xs.length = p.1 ∧ y.1 = y.2)

/-- **The tuple checker accepts exactly the integral roots of the right arity.**
For a monomial-list code and any list of natural pairs, acceptance is equivalent to having the
specified number of coordinates and evaluating to zero at their integer differences. Access to
a missing coordinate is given the default pair $(0,0)$; the separate length test disallows it.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, proof of Theorem 5.4.3, pp. 174–176, uses exact integer evaluation.
Correctness of the concrete checker and padding convention is proved here. -/
theorem checksRoot_iff (p : Code) (xs : List (ℕ × ℕ)) : checksRoot p xs = true ↔
    xs.length = p.1 ∧ MvPolynomial.eval (fun i => ((xs.getD i.val (0,0)).1 : ℤ) -
      (xs.getD i.val (0,0)).2) (polynomial p) = 0 := by
  simp only [checksRoot, decide_eq_true_eq]
  apply and_congr_right
  intro hlen
  have hv := evaluates p xs hlen
  unfold val at hv
  rw [hv, sub_eq_zero, Int.ofNat_inj]

private theorem prim_times : Primrec₂ times :=
  .mk <| Primrec.pair (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd)))

private theorem prim_plus : Primrec₂ plus :=
  .mk <| Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (Primrec.nat_add.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))

private theorem prim_mon : Primrec₂ monValue := by
  apply Primrec₂.mk
  exact Primrec.list_foldr .snd (.const (1,0)) (prim_times.comp
    ((Primrec.list_getD (0,0)).comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (Primrec.snd.comp .snd)).to₂

private theorem prim_poly : Primrec₂ polyValue := by
  apply Primrec₂.mk
  exact Primrec.list_foldr .snd (.const (0,0)) (prim_plus.comp (prim_times.comp
    (Primrec.fst.comp (Primrec.fst.comp .snd))
    (prim_mon.comp (Primrec.fst.comp .fst) (Primrec.snd.comp (Primrec.fst.comp .snd))))
    (Primrec.snd.comp .snd)).to₂

private def check (p : Code) (s : ℕ) : Prop :=
  let xs := Denumerable.ofNat (List Signed) s
  let y := polyValue xs p.2
  xs.length = p.1 ∧ y.1 = y.2

private instance (p : Code) (s : ℕ) : Decidable (check p s) := inferInstanceAs (Decidable (_ ∧ _))

private theorem check_comp : ComputablePred fun z : Code × ℕ => check z.1 z.2 := by
  let X : Code × ℕ → List Signed := fun z => Denumerable.ofNat _ z.2
  have hx : Primrec X := (Primrec.ofNat _).comp .snd
  have hy := prim_poly.comp hx (Primrec.snd.comp Primrec.fst)
  exact ((Primrec.eq.comp (Primrec.list_length.comp hx) (Primrec.fst.comp .fst)).and
    (Primrec.eq.comp (Primrec.fst.comp hy) (Primrec.snd.comp hy))).computablePred

/-- **Integral-root existence is recursively enumerable uniformly in the polynomial.**
Given the arity and finite monomial code of an integer polynomial, there is a single partial
recursive recognizer that halts exactly when some integer tuple makes the polynomial zero.
Negative coordinates and coefficients are allowed; for arity zero the only tuple is empty.
Failure to find a root is not a decision of nonexistence.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, Theorem 5.4.3, p. 176 (algorithm on pp. 174–176), proves enumerability
for encoded integer polynomials by systematic lattice search. Here a partial-recursive predicate
uses a computable list coding of signed tuples rather than visiting them in shell order. -/
theorem root_exists_re : REPred (fun p : Code => ∃ x, MvPolynomial.eval x (polynomial p) = 0) := by
  have search : Partrec fun p : Code => Nat.rfind fun s => Part.some (decide (check p s)) :=
    Partrec.rfind check_comp.decide.partrec
  have hr := search.dom_re
  refine hr.of_eq fun p => ?_
  refine (Nat.rfind_dom (p := fun s => Part.some (decide (check p s)))).trans ?_
  simp only [Part.mem_some_iff, true_eq_decide_iff, Part.some_dom, implies_true, and_true]
  constructor
  · rintro ⟨s, hlen, heq⟩
    refine ⟨_, (evaluates p _ hlen).trans ?_⟩
    change (Int.ofNat _ - Int.ofNat _) = 0
    rw [heq, sub_self]
  · rintro ⟨x, hx⟩
    let xs : List Signed := List.ofFn (fun i => ((x i).toNat, (-(x i)).toNat))
    refine ⟨Encodable.encode xs, ?_⟩
    unfold check
    rw [Denumerable.ofNat_encode]
    have hlen : xs.length = p.1 := List.length_ofFn
    refine ⟨hlen, ?_⟩
    have hv (i : Fin p.1) : val (xs.getD i.val (0,0)) = x i := by
      simp [xs, List.getD_eq_getElem?_getD, i.isLt, val]
      omega
    rw [← funext hv, evaluates p xs hlen] at hx
    simpa [val, sub_eq_zero] using hx

/-- **Number of lattice points inspected in a positive-radius shell.**
For $n$ integer coordinates and radius $d+1$, take the box $[-(d+1),d+1]^n$ and remove the
box $[-d,d]^n$. Its cardinality is $(2d+3)^n-(2d+1)^n$, with natural subtraction truncated
at zero. When $n=0$ the difference is empty at every positive radius.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §5.4.1, p. 175, displays the shell count in the proof of Theorem 5.4.3.
Here the positive radius is written $d+1$, and the empty-dimensional case is included. -/
theorem shell_card (n d : ℕ) :
    let box (r : ℕ) := Fintype.piFinset (fun _ : Fin n => Icc (-(r : ℤ)) (r : ℤ))
    ((box (d+1)) \ (box d)).card = (2*d+3)^n - (2*d+1)^n := by
  dsimp only
  rw [card_sdiff_of_subset]
  · simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, card_univ, Fintype.card_fin]
    congr 1 <;> congr 1 <;> omega
  · intro v hv
    apply Fintype.mem_piFinset.mpr
    intro i
    have := mem_Icc.mp ((Fintype.mem_piFinset.mp hv) i)
    exact mem_Icc.mpr ⟨by omega, by omega⟩

end IntegerRootSearch
