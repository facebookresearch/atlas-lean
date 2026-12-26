/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Abs

/-! # Short integral witnesses from collisions of rounded partial solutions

For $Az=b$ in nonnegative integers, take a solution of minimum coordinate sum. Fix a positive
coordinate $M=z_j$. At times $r=0,\ldots,M$ use the integer vector $\lfloor rz/M\rfloor$.
Its $j$-th coordinate equals $r$ and every coordinate is monotone. Its image under $A$ stays
in a box independent of $M$. A repeated image would let us delete a nonzero nonnegative kernel
vector from the solution. The resulting bound does not round a rational feasible point to an
integer point, an operation which need not preserve feasibility.
-/

@[expose] public section
namespace Cslib.Complexity.IntegralWitness
open Finset
open scoped BigOperators
private def image {I J : Type*} [Fintype J] (A : I → J → ℤ) (z : J → ℕ) (i : I) : ℤ :=
  ∑ j, A i j * (z j : ℤ)
private def pref {J : Type*} (z : J → ℕ) (M r : ℕ) (j : J) := r*z j/M
private theorem bounded_image {I J : Type*} [Fintype J] (A : I → J → ℤ) (b : I → ℤ) (U : ℕ)
    (hA : ∀ i j, |A i j| ≤ (U : ℤ)) (hb : ∀ i, |b i| ≤ (U : ℤ)) (z : J → ℕ)
    (sol : ∀ i, image A z i = b i) (M r : ℕ) (pos : 0 < M) (le : r ≤ M) (i : I) :
    |image A (pref z M r) i| ≤ (((Fintype.card J+1)*U : ℕ) : ℤ) := by
  let e (j : J) := r*z j%M
  have split (j : J) : (M : ℤ)*(pref z M r j : ℤ)+(e j : ℤ) = (r : ℤ)*(z j : ℤ) := by
    exact_mod_cast (show M*(r*z j/M)+(r*z j%M) = r*z j by rw [Nat.add_comm,Nat.mod_add_div])
  have eq : (M : ℤ)*image A (pref z M r) i + (∑ j, A i j*(e j : ℤ)) = (r : ℤ)*b i := by
    rw [←sol i]; simp only [image,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; linear_combination A i j * split j
  have err : |∑ j, A i j*(e j : ℤ)| ≤ (Fintype.card J : ℤ)*(U*M) := calc
    _ ≤ ∑ j, |A i j*(e j : ℤ)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : J, (U : ℤ)*M := by
      apply Finset.sum_le_sum; intro j _; rw [abs_mul,Int.abs_natCast]
      exact mul_le_mul (hA i j) (by exact_mod_cast (Nat.mod_lt _ pos).le)
        (by positivity) (by positivity)
    _ = _ := by simp
  have rb : |(r : ℤ)*b i| ≤ (M : ℤ)*U := by
    rw [abs_mul,Int.abs_natCast]
    exact mul_le_mul (by exact_mod_cast le) (hb i) (abs_nonneg _) (by positivity)
  have both := abs_sub ((r : ℤ)*b i) (∑ j, A i j*(e j : ℤ))
  rw [show (r : ℤ)*b i-(∑ j, A i j*(e j : ℤ)) = M*image A (pref z M r) i by linarith,
    abs_mul,Int.abs_natCast] at both
  apply le_of_mul_le_mul_left (a := (M : ℤ)) _ (by exact_mod_cast pos)
  push_cast; nlinarith only [both,rb,err]
private theorem decrease {I J : Type*} [Fintype J] (A : I → J → ℤ) (z : J → ℕ)
    (c : J) (M : ℕ) (hm : z c = M) (pos : 0 < M) {l r : ℕ} (lr : l < r) (le : r ≤ M)
    (eq : image A (pref z M l) = image A (pref z M r)) :
    ∃ y : J → ℕ, image A y = image A z ∧ ∑ j, y j < ∑ j, z j := by
  let lo := pref z M l; let hi := pref z M r
  have mono (j) : lo j ≤ hi j := Nat.div_le_div_right (Nat.mul_le_mul_right _ lr.le)
  have fit (j) : hi j ≤ z j := by
    calc r*z j/M ≤ M*z j/M := Nat.div_le_div_right (Nat.mul_le_mul_right _ le)
         _ = z j := Nat.mul_div_right _ pos
  have loC : lo c = l := by simp [lo,pref,hm,Nat.mul_div_cancel _ pos]
  have hiC : hi c = r := by simp [hi,pref,hm,Nat.mul_div_cancel _ pos]
  let y j := z j-hi j+lo j
  refine ⟨y,?_,Finset.sum_lt_sum (fun j _ => by dsimp [y]; have := fit j; have := mono j; omega)
    ⟨c,mem_univ _,by dsimp [y]; rw [loC,hiC,hm]; omega⟩⟩
  funext i; have e := congrFun eq i; change image A lo i = image A hi i at e
  have id : image A y i = image A z i - image A hi i + image A lo i := by
    simp only [image,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; dsimp only [y]
    rw [Nat.cast_add,Nat.cast_sub (fit j)]; ring
  rw [id,e]; omega

/-- **Small-solution bound for nonnegative integral equalities.**
For any finite row and column types, suppose integer coefficients and right sides have magnitude
at most $U$ and some nonnegative integer vector solves every equality. Then another such vector
has every coordinate strictly below $(2(p+1)U+1)^m$, for $p$ columns and $m$ rows. Neither
full rank nor a positive lower bound on $U$ or either dimension is required. The proof counts
images of rounded multiples of a minimum-sum solution; it does not construct a fast solver.

Source: small-witness argument supplied here for the integer-assignment certificate in
Arora–Barak, joint 8 January 2007 draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text asserts NP membership, not this bound. -/
theorem small_equalities {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) (b : I → ℤ)
    (U : ℕ) (hA : ∀ i j, |A i j| ≤ (U : ℤ)) (hb : ∀ i, |b i| ≤ (U : ℤ))
    (feasible : ∃ z : J → ℕ, ∀ i, (∑ j, A i j * (z j : ℤ)) = b i) :
    ∃ y : J → ℕ, (∀ i, (∑ j, A i j*(y j : ℤ)) = b i) ∧
      ∀ j, y j < (2*((Fintype.card J+1)*U)+1)^Fintype.card I := by
  classical
  let feasibleAt (n : ℕ) := ∃ z : J → ℕ, image A z = b ∧ ∑ j, z j = n
  obtain ⟨x,hx⟩ := feasible
  have existsN : ∃ n, feasibleAt n := ⟨_,x,funext hx,rfl⟩
  obtain ⟨z,eq,minSum⟩ := Nat.find_spec existsN
  refine ⟨z,fun i => congrFun eq i,fun c => ?_⟩
  let M := z c; let H := (Fintype.card J+1)*U; let K := 2*H+1
  by_cases zero : M = 0
  · change M < K^_; rw [zero]; exact pow_pos (by dsimp [K]; omega) _
  have pos : 0 < M := Nat.pos_of_ne_zero zero
  let a (t : Fin (M+1)) (i : I) := image A (pref z M t.val) i
  have bound (t : Fin (M+1)) (i : I) : |a t i| ≤ (H : ℤ) :=
    bounded_image A b U hA hb z (congrFun eq) M t.val pos (by omega) i
  let addr (t : Fin (M+1)) (i : I) : Fin K := ⟨(a t i+H).toNat,by
    have room := abs_le.mp (bound t i); dsimp [K]; omega⟩
  have inj : Function.Injective addr := by
    intro l r same
    have im : image A (pref z M l.val) = image A (pref z M r.val) := by
      funext i; have eql := congrArg Fin.val (congrFun same i)
      change (a l i+H).toNat = (a r i+H).toNat at eql
      change a l i = a r i
      have hl := abs_le.mp (bound l i); have hr := abs_le.mp (bound r i); omega
    have smaller {j k : Fin (M+1)} (jk : j.val < k.val)
        (e : image A (pref z M j.val) = image A (pref z M k.val)) : False := by
      obtain ⟨y,hy,less⟩ := decrease A z c M rfl pos jk (by have := k.isLt; omega) e
      exact Nat.find_min existsN (less.trans_eq minSum) ⟨y,hy.trans eq,rfl⟩
    apply Fin.ext; rcases lt_trichotomy l.val r.val with h | h | h
    · exact (smaller h im).elim
    · exact h
    · exact (smaller h im.symm).elim
  have card := Fintype.card_le_of_injective addr inj
  change M + 1 ≤ K^Fintype.card I
  simpa [Fintype.card_fun] using card

private theorem signed_small {m n : ℕ} (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ)
    (U : ℕ) (positive : 1 ≤ U) (hA : ∀ i j, |A i j| ≤ (U : ℤ)) (hb : ∀ i, |b i| ≤ (U : ℤ))
    (feas : ∃ x : Fin n → ℤ, ∀ i, (∑ j, A i j * x j) ≤ b i) :
    ∃ z : Fin n → ℤ, (∀ i, (∑ j, A i j*z j) ≤ b i) ∧
      ∀ j, (z j).natAbs < (2*((n+m+1)*U)+1)^m := by
  obtain ⟨x,hx⟩ := feas
  let sign (j : Fin n) : ℤ := if x j < 0 then -1 else 1
  have unit (j) : |sign j| = 1 := by dsimp [sign]; split_ifs <;> decide
  have recover (j) : sign j*(x j).natAbs = x j := by
    rw [Int.natCast_natAbs]; by_cases h : x j < 0 <;>
      simp [sign,h,abs_of_neg,abs_of_nonneg,le_of_not_gt]
  let C (i : Fin m) : Fin n ⊕ Fin m → ℤ := Sum.elim (fun j => A i j*sign j)
    (fun r => if r = i then 1 else 0)
  let slack (i : Fin m) := (b i - ∑ j, A i j * x j).toNat
  have split (z : Fin n ⊕ Fin m → ℕ) (i) :
      (∑ k, C i k*(z k : ℤ)) = (∑ j, A i j*(sign j*(z (.inl j) : ℤ))) + (z (.inr i) : ℤ) := by
    rw [Fintype.sum_sum_type]; simp [C,ite_mul,mul_assoc]
  let init : Fin n ⊕ Fin m → ℕ := Sum.elim (fun j => (x j).natAbs) slack
  have heq (i : Fin m) : (∑ k, C i k*(init k : ℤ)) = b i := by
    rw [split]; simp only [init,Sum.elim_inl,Sum.elim_inr,recover,slack,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hx i))]; ring
  have cb (i k) : |C i k| ≤ (U : ℤ) := by
    rcases k with j | r
    · simpa [C,abs_mul,unit] using hA i j
    · have one : (1 : ℤ) ≤ U := by exact_mod_cast positive
      by_cases e : r = i <;> simp [C,e,one]
  obtain ⟨y,hy,small⟩ := small_equalities C b U cb hb ⟨init,heq⟩
  refine ⟨fun j => sign j*(y (.inl j) : ℤ),fun i => ?_,fun j => ?_⟩
  · have eq := hy i; rw [split] at eq; linarith [Int.natCast_nonneg (y (.inr i))]
  · have e : (sign j*(y (.inl j) : ℤ)).natAbs = y (.inl j) := by
      apply Int.ofNat_inj.mp; rw [Int.natCast_natAbs,abs_mul,unit,one_mul,Int.abs_natCast]
    rw [e]; simpa using small (.inl j)

/-- **Dense rational rows with unrestricted integral variables.**
There are $m$ rows in $n$ unknowns. The `none` field is the right side and `some j` is the
coefficient of variable $j$. Dimensions may be zero; repeated, dependent or contradictory
rows are allowed. Integral assignments must satisfy the rational inequalities themselves.

Source: Arora and Barak, 8 January 2007 joint draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source allows rational coefficients and requires integral coordinates. The row layout is
defined here. -/
abbrev System (m n : ℕ) := Fin m → Option (Fin n) → ℚ

/-- **Integral feasibility, without a size bound on the candidate.**
A signed integer vector makes the left-hand side of every rational row at most its right-hand
side. In contrast to rational feasibility, a rational solution with a common denominator
greater than one is not necessarily an admissible witness.

Source: Arora and Barak, 8 January 2007 joint draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source asks whether there is an integer assignment satisfying the rational inequalities. -/
def Feasible {m n} (R : System m n) := ∃ x : Fin n → ℤ, ∀ i,
  (∑ j, R i (some j)*(x j : ℚ)) ≤ R i none
private def D {n} (a : Option (Fin n) → ℚ) := ∏ k, (a k).den
private def scaled {n} (a : Option (Fin n) → ℚ) (v : Option (Fin n)) : ℤ :=
  (a v).num * ((∏ k ∈ univ.erase v, (a k).den : ℕ) : ℤ)
private theorem clear_eq {n} (a : Option (Fin n) → ℚ) (v : Option (Fin n)) :
    (scaled a v : ℚ) = (D a : ℚ)*a v := by
  have eq : (a v).den * (∏ k ∈ univ.erase v, (a k).den) = D a :=
    univ.mul_prod_erase (fun k => (a k).den) (mem_univ v)
  rw [←eq,scaled,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,←Rat.mul_den_eq_num]; ring
private theorem rows_iff {m n} (R : System m n) (x : Fin n → ℤ) (i : Fin m) :
    (∑ j, scaled (R i) (some j)*x j) ≤ scaled (R i) none ↔
      (∑ j, R i (some j)*(x j : ℚ)) ≤ R i none := by
  have pos : 0 < D (R i) := by
    unfold D; exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => (R i j).den_nz))
  have eq : ((∑ j, scaled (R i) (some j)*x j : ℤ) : ℚ) =
      (D (R i) : ℚ)*(∑ j, R i (some j)*(x j : ℚ)) := by
    simp [Finset.mul_sum,clear_eq,mul_assoc]
  rw [←Int.cast_le (R := ℚ),eq,clear_eq,mul_le_mul_iff_right₀ (by exact_mod_cast pos)]

/-- **Check the integral assignment using only integer row tests.**
For every coefficient, multiply its numerator by the other positive denominators in its row,
including the right-hand side denominator. Compare the scaled integer dot product to the
scaled right-hand side. No common denominator for the *candidate* is accepted or needed.

Source: integer verifier for Arora–Barak, joint 8 January 2007 draft, §2.1, Example 2.2,
p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. Row clearing is supplied here. -/
@[no_expose] def check {m n} (R : System m n) (x : Fin n → ℤ) :=
  decide (∀ i, (∑ j, scaled (R i) (some j)*x j) ≤ scaled (R i) none)

/-- **The integer checker tests the proposed vector, not the rational relaxation.**
For every dense rational system and every signed integer vector, the checker passes iff those
same integer coordinates satisfy every original inequality. This does not assume the field
bounds or the existence of a feasible assignment.

Source: Arora and Barak, 8 January 2007 joint draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source uses an integer assignment as a certificate. The equivalence for this row checker
is proved here. -/
theorem check_iff {m n} (R : System m n) (x : Fin n → ℤ) : check R x = true ↔
    ∀ i, (∑ j, R i (some j)*(x j : ℚ)) ≤ R i none := by simp [check,rows_iff]

/-- **Bit magnitude bound on the rational input fields.**
Every reduced numerator has absolute value at most $2^B$, and every positive denominator is
at most $2^B$, for coefficients and right sides alike. The width is measured in bits and does
not put any bound on an initially supplied feasible assignment.

Source: Arora and Barak, 8 January 2007 joint draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The numerical input bound used to state the certificate length is defined here. -/
def Bounded {m n} (R : System m n) (B : ℕ) := ∀ i j,
  |(R i j).num| ≤ (2 : ℤ)^B ∧ (R i j).den ≤ 2^B
private theorem scale_bound {m n B} (R : System m n) (bounded : Bounded R B) (i v) :
    |scaled (R i) v| ≤ (2 : ℤ)^(B*(n+2)) := by
  let c := (univ : Finset (Option (Fin n))).erase v
  have card : c.card ≤ n+1 := by simp [c]
  have bd : (∏ k ∈ c, (R i k).den) ≤ (2^B)^(n+1) := calc
    _ ≤ ∏ _ ∈ c, 2^B := Finset.prod_le_prod fun k _ => (bounded i k).2
    _ = (2^B)^c.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.two_pow_pos B) card
  simp only [scaled,abs_mul,Int.abs_natCast]
  calc _ ≤ (2 : ℤ)^B*(2^B)^(n+1) :=
         mul_le_mul (bounded i v).1 (by exact_mod_cast bd) (by positivity) (by positivity)
       _ = _ := by rw [←pow_succ',←pow_mul]

/-- **Polynomial number of bits for one integer coordinate.**
The magnitude width $w=m(n+m+3+B(n+2))$ used by `short_certificate` and `binary_certificate`,
where $m,n$ are the dense input dimensions and $B$ bounds input numerator/denominator bit
magnitudes. It is $0$ when $m=0$.

Source: Arora and Barak, 8 January 2007 joint draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source specifies the certificate, not a bit width for its coordinates. This formula gives
the explicit width used here. -/
def width (m n B : ℕ) := m*(n+m+3+B*(n+2))
private theorem room (m n B : ℕ) : (2*((n+m+1)*2^(B*(n+2)))+1)^m ≤ 2^(width m n B) := by
  let p := n+m+1; let C := B*(n+2)
  have pos : 1 ≤ p*2^C := Nat.mul_pos (by dsimp [p]; omega) (Nat.two_pow_pos C)
  have two : p ≤ 2^p := Nat.lt_two_pow_self.le
  have bound : 2*(p*2^C)+1 ≤ 2^(2+p+C) := calc
    _ ≤ 4*(p*2^C) := by omega
    _ ≤ 4*(2^p*2^C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two)
    _ = _ := by rw [pow_add,pow_add]; ring
  have h := Nat.pow_le_pow_left bound m; rw [←pow_mul] at h
  change (2*(p*2^C)+1)^m ≤ _
  convert h using 1; congr 1; dsimp [width,p,C]; ring

/-- **An integrally feasible system has a polynomial-width integer witness.**
Suppose every reduced numerator magnitude and denominator in the rational rows and right-hand
side is at most $2^B$. The system has an integral solution exactly when the integer checker
accepts a vector whose coordinates have magnitude strictly below $2^w$, for the stated width
$w$. There is no vertex or rank requirement. The hypothesis is integral feasibility
(`Feasible`), not rational feasibility, and no efficient search for an integer witness is
asserted.

Source: Arora–Barak, joint 8 January 2007 draft, §2.1, Example 2.2, integer-programming entry,
p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. The text names the assignment
as certificate; the coefficient clearing and integral small-witness proof are supplied here. -/
theorem short_certificate {m n B} (R : System m n) (bounded : Bounded R B) : Feasible R ↔
    ∃ z : Fin n → ℤ, (∀ j, (z j).natAbs < 2^(width m n B)) ∧ check R z = true := by
  constructor
  · rintro ⟨x,ok⟩; let U := 2^(B*(n+2))
    have bounds (i v) : |scaled (R i) v| ≤ (U : ℤ) := by exact_mod_cast scale_bound R bounded i v
    obtain ⟨z,pass,small⟩ := signed_small (fun i j => scaled (R i) (some j))
      (fun i => scaled (R i) none) U
      (Nat.two_pow_pos _) (fun i j => bounds i (some j)) (fun i => bounds i none)
      ⟨x,fun i => (rows_iff R x i).mpr (ok i)⟩
    exact ⟨z,fun j => (small j).trans_le (room m n B),by simpa [check] using pass⟩
  · rintro ⟨x,_,ok⟩; exact ⟨x,(check_iff R x).mp ok⟩

private def field (w : ℕ) (z : ℤ) := List.ofFn fun i : Fin (w+1) =>
  ((2^w+z : ℤ).toNat).testBit i.val
private def readField (w : ℕ) (bits : List Bool) : ℤ := (BitVec.ofBoolListLE bits).toNat - (2 : ℤ)^w
private theorem decode_field (w : ℕ) (z : ℤ) (small : z.natAbs < 2 ^ w) :
    readField w (field w z) = z := by
  let a := (2^w+z : ℤ).toNat
  have mag : |z| < (2 : ℤ)^w := by rw [←Int.natCast_natAbs]; exact_mod_cast small
  have hz := abs_lt.mp mag
  have ae : (a : ℤ) = 2^w+z := Int.toNat_of_nonneg (by omega)
  have limit : a < 2^(w+1) := by
    have lim : (a : ℤ) < 2^(w+1) := by rw [pow_succ,ae]; linarith
    exact_mod_cast lim
  have num : (BitVec.ofBoolListLE (field w z)).toNat = a := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
    by_cases inside : j < w+1
    · simp only [field,List.getElem?_ofFn,inside,↓reduceDIte,Option.getD_some,a]
    · have zero := Nat.testBit_lt_two_pow (limit.trans_le
        (Nat.pow_le_pow_right (by decide) (show w+1 ≤ j by omega)))
      simp [field,inside,zero]
  rw [readField,num,ae]; ring
private def fields (w : ℕ) (z : List ℤ) := z.flatMap (field w)
private def readAll (w : ℕ) : ℕ → List Bool → List ℤ
  | 0,_ => [] | k+1,s => readField w (s.take (w+1)) :: readAll w k (s.drop (w+1))
private theorem read_all (w : ℕ) (z : List ℤ) (small : ∀ j ∈ z, j.natAbs < 2 ^ w) :
    readAll w z.length (fields w z) = z := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have l : (field w a).length = w+1 := by simp [field]
    have eq := List.take_left (l₁ := field w a) (l₂ := fields w z)
    have tail := List.drop_left (l₁ := field w a) (l₂ := fields w z)
    rw [l] at eq tail
    change readField w ((field w a ++ fields w z).take (w+1)) ::
      readAll w z.length ((field w a ++ fields w z).drop (w+1)) = _
    rw [eq,tail,decode_field w a (small _ (by simp)),ih (fun j hj => small j (by simp [hj]))]
private theorem field_len (w : ℕ) (z : List ℤ) : (fields w z).length = z.length*(w+1) := by
  induction z with
  | nil => simp [fields]
  | cons a z ih => simp [fields,field,Nat.succ_mul] at *; omega

/-- **Read a signed integral witness in fixed-width binary fields.**
The magnitude parameter is $w$. Each of the $n$ fields has $w+1$ little-endian bits and is
interpreted as an unsigned integer minus $2^w$. Reject a wrong total length, the extra endpoint
$-2^w$, or a failed integer row test. There is no denominator in the witness layout.

Source: Arora and Barak, 8 January 2007 joint draft, §2.1, Example 2.2, p. 40,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source gives the integer assignment as the witness. The fixed-width signed encoding is
defined here. -/
@[no_expose] def verify {m n} (R : System m n) (w : ℕ) (s : List Bool) :=
  if s.length = n*(w+1) then
    let v := readAll w n s
    (v.all fun j => decide (j.natAbs < 2^w)) && check R (fun j => v[j.val]?.getD 0)
  else false

/-- **An integer solution exists exactly when a polynomial-length binary certificate passes.**
For any dense rational system satisfying the input-field bound $B$, use the stated magnitude
width $w$ and exactly $n(w+1)$ witness bits. A word passes iff its decoded bounded integers
pass the row tests, and some such word exists iff an unrestricted integral solution exists.
The bound includes empty dimensions; no assumption of full rank or a bounded polyhedron is used.

Source: Arora–Barak, joint 8 January 2007 draft, §2.1, Example 2.2 (integer programming),
p. 40, <https://theory.cs.princeton.edu/complexity/book.pdf>. The exact binary layout and the
proof that small integer coordinates suffice are provided here, not asserted by the source. -/
theorem binary_certificate {m n B} (R : System m n) (bounded : Bounded R B) :
    let w := width m n B
    Feasible R ↔ ∃ word : List Bool, word.length = n*(w+1) ∧ verify R w word = true := by
  let w := width m n B; constructor
  · intro feas; obtain ⟨z,small,ok⟩ := (short_certificate R bounded).mp feas
    let zs := List.ofFn z; let word := fields w zs
    have len : zs.length = n := by simp [zs]
    have sz : word.length = n*(w+1) := by simp [word,field_len,len]
    have mag (a) (ha : a ∈ zs) : a.natAbs < 2^w := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact small i
    have dec := read_all w zs mag; rw [len] at dec
    refine ⟨word,sz,?_⟩
    have yes : (zs.all fun j => decide (j.natAbs < 2^w)) = true := List.all_eq_true.mpr
      (fun j hj => decide_eq_true (mag j hj))
    change verify R w (fields w zs) = true; unfold verify
    rw [ite_eq_left sz,dec]; dsimp only; rw [yes,Bool.true_and]; simpa [zs] using ok
  · rintro ⟨word,len,ok⟩; unfold verify at ok; rw [ite_eq_left len,Bool.and_eq_true] at ok
    exact ⟨_,(check_iff R _).mp ok.2⟩

end Cslib.Complexity.IntegralWitness
