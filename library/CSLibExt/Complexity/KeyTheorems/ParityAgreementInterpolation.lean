/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Sqrt

/-! # Interpolating on a sign cube where parity has low degree -/

public section

namespace ParityAgreement

open Finset MvPolynomial

variable {n : ℕ}

local notation "Poly" => MvPolynomial (Fin n) (ZMod 3)
local notation "Cube" => Fin n → Bool

/-- **Sign coordinates over the field of three elements.**
For an $n$-bit point, replace each zero by $+1$ and each one by $-1$ in the field of order three.
The product of these coordinates is $+1$ for even parity and $-1$ for odd parity.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §13.2, p. 241, equation (2) before Lemma 13.6. The source changes
coordinates by adding one modulo three; here the same sign coordinates are indexed by Booleans. -/
@[expose] def signPoint (x : Fin n → Bool) (i : Fin n) : ZMod 3 := if x i then -1 else 1

private noncomputable def mon (S : Finset (Fin n)) : Poly := ∏ i ∈ S, X i

private theorem mon_eval (S : Finset (Fin n)) (x : Cube) :
    eval (signPoint x) (mon S) = ∏ i ∈ S, signPoint x i := by simp [mon]

private theorem mon_degree (S : Finset (Fin n)) : (mon S).totalDegree ≤ S.card := by
  simpa [mon] using totalDegree_finsetProd S (fun i => (X i : Poly))

private theorem mon_multi (S : Finset (Fin n)) (i : Fin n) : (mon S).degreeOf i ≤ 1 := by
  have h := degreeOf_prod_le (R := ZMod 3) i S X
  simpa [mon, degreeOf_X] using h.trans (by simp [degreeOf_X]; split <;> omega)

private def oddVars (v : Fin n →₀ ℕ) := univ.filter fun i => v i % 2 = 1

private theorem odd_card (v : Fin n →₀ ℕ) : (oddVars v).card ≤ v.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (by simp), oddVars, card_filter]
  exact sum_le_sum fun i _ => by split <;> omega

private theorem sign_pow (x : Cube) (i : Fin n) (e : ℕ) :
    signPoint x i ^ e = if e % 2 = 1 then signPoint x i else 1 := by
  have hh : signPoint x i ^ 2 = 1 := by cases hx : x i <;> simp [signPoint, hx]
  calc _ = signPoint x i ^ (e % 2 + 2 * (e / 2)) := by rw [Nat.mod_add_div]
       _ = _ := by rw [pow_add, pow_mul, hh, one_pow, mul_one]; rcases Nat.mod_two_eq_zero_or_one e
                     <;> simp_all

private noncomputable def reduceP (p : Poly) : Poly :=
  ∑ v ∈ p.support, C (p.coeff v) * mon (oddVars v)

private theorem eval_reduce (p : Poly) (x : Cube) : eval (signPoint x) (reduceP p) =
    eval (signPoint x) p := by
  conv_rhs => rw [p.as_sum]
  simp only [reduceP, map_sum, map_mul, eval_C, mon_eval, eval_monomial]
  refine sum_congr rfl fun v _ => congrArg (p.coeff v * ·) ?_
  rw [Finsupp.prod_fintype _ _ (by simp), oddVars, prod_filter]
  exact prod_congr rfl fun i _ => (sign_pow x i _).symm

private theorem reduce_degree (p : Poly) : (reduceP p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro v hv
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact (mon_degree _).trans ((odd_card v).trans (le_totalDegree hv))

private theorem reduce_multi (p : Poly) (i : Fin n) : (reduceP p).degreeOf i ≤ 1 := by
  refine (degreeOf_sum_le i _ _).trans <| Finset.sup_le fun v _ => ?_
  exact (degreeOf_mul_le i _ _).trans (by simpa using mon_multi (oddVars v) i)

private noncomputable def basisPoly (a : Cube) : Poly :=
  ∏ i, C (2 : ZMod 3) * (1 + C (signPoint a i) * X i)

private theorem eval_basis (a x : Cube) :
    eval (signPoint x) (basisPoly a) = if a = x then 1 else 0 := by
  simp only [basisPoly, map_prod, map_mul, map_add, map_one, eval_C, eval_X]
  by_cases h : a = x
  · subst x
    simp only [↓reduceIte]
    apply prod_eq_one
    intro i _; cases ha : a i <;> simp only [signPoint, ha, ↓reduceIte] <;> decide
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases ha : a i <;> cases hx : x i <;> simp_all [signPoint]

private theorem interp (F : Cube → ZMod 3) : ∃ p : Poly, ∀ x, eval (signPoint x) p = F x := by
  refine ⟨∑ a, C (F a) * basisPoly a, fun x => ?_⟩
  simp [map_sum, eval_basis, mul_ite]

private theorem fold_mon (S : Finset (Fin n)) (g : Poly) (x : Cube)
    (hg : eval (signPoint x) g = ∏ i, signPoint x i) :
    eval (signPoint x) (g * mon Sᶜ) = eval (signPoint x) (mon S) := by
  rw [map_mul, hg, mon_eval, mon_eval, ← S.prod_mul_prod_compl (signPoint x), mul_assoc,
    ← prod_mul_distrib]
  have hc : (∏ i ∈ Sᶜ, signPoint x i * signPoint x i) = 1 := by
    apply prod_eq_one
    intro i _; cases h : x i <;> simp [signPoint, h]
  rw [hc, mul_one]

/-- **Low-degree interpolation on a parity agreement set.**
On the Boolean sign cube in $\mathbb F_3^n$, suppose a polynomial $g$ of total degree at most
$d$ equals the product of all sign coordinates throughout a set $G$. Every function from $G$
to $\mathbb F_3$ is represented there by a polynomial with individual degrees at most one and
total degree at most $\lfloor(n+d)/2\rfloor$. No agreement or prescribed values off $G$ are
required. Empty $G$ and width zero are allowed; an empty coordinate product is one.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §13.2, Lemma 13.6 and equation (3), p. 241: with a parity approximant of
degree at most $\sqrt n$, the source gives square-free representatives of degree at most
$n/2+\sqrt n$ on its agreement set. The bound here balances a monomial with its complementary
monomial for an arbitrary degree parameter $d$. -/
theorem interpolate {G : Set (Fin n → Bool)} {g : MvPolynomial (Fin n) (ZMod 3)} {d : ℕ}
    (hdeg : g.totalDegree ≤ d) (hag : ∀ x ∈ G, eval (signPoint x) g = ∏ i, signPoint x i)
    (F : G → ZMod 3) : ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ (n + d) / 2 ∧
      (∀ i, p.degreeOf i ≤ 1) ∧ ∀ x : G, eval (signPoint x.val) p = F x := by
  classical
  obtain ⟨q, hq⟩ := interp (fun x => if h : x ∈ G then F ⟨x, h⟩ else 0)
  let cutoff := (n + d) / 2
  let fold (S : Finset (Fin n)) := if S.card ≤ cutoff then mon S else g * mon Sᶜ
  let p : Poly := ∑ v ∈ q.support, C (q.coeff v) * fold (oddVars v)
  refine ⟨reduceP p, (reduce_degree p).trans ?_, reduce_multi p, ?_⟩
  · apply totalDegree_finsetSum_le
    intro v _
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    simp only [fold]
    split_ifs with h
    · exact (mon_degree _).trans h
    · refine (totalDegree_mul ..).trans ((Nat.add_le_add hdeg (mon_degree _)).trans ?_)
      rw [card_compl, Fintype.card_fin]
      have := card_le_univ (oddVars v)
      simp only [Fintype.card_fin] at this
      dsimp [cutoff] at h ⊢; omega
  · intro x
    rw [eval_reduce]
    have hfold (S : Finset (Fin n)) : eval (signPoint x.val) (fold S) =
        eval (signPoint x.val) (mon S) := by
      dsimp [fold]; split_ifs <;> first | rfl | exact fold_mon _ _ _ (hag _ x.property)
    calc _ = eval (signPoint x.val) (reduceP q) := by simp [p, reduceP, hfold]
         _ = eval (signPoint x.val) q := eval_reduce q _
         _ = _ := by simpa [x.property] using hq x.val

/-- **Square-root-degree parity agreement with zero-one output.**
On a subset $G$ of the $n$-dimensional sign cube over the three-element field, suppose $q$ has
total degree at most $\lfloor\sqrt n\rfloor$ and takes value zero on even inputs in $G$ and one
on odd inputs in $G$. Here even means that the product of the sign coordinates is one. Every
three-valued table on $G$ has a square-free polynomial representative there with total degree
at most $\lfloor n/2\rfloor+\lfloor\sqrt n\rfloor$. This includes $n=0$.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, §13.2, Lemma 13.6 and equation (2), p. 241. The source gives degree
$n/2+\sqrt n$ for functions on the agreement set. Here the integral bound shown above follows
from the balanced cutoff, and the conversion from Boolean parity to its sign is explicit. -/
theorem interpolate_on_parity {G : Set (Fin n → Bool)} {q : MvPolynomial (Fin n) (ZMod 3)}
    (hdeg : q.totalDegree ≤ n.sqrt)
    (hag : ∀ x ∈ G, eval (signPoint x) q = if (∏ i, signPoint x i) = 1 then 0 else 1)
    (F : G → ZMod 3) : ∃ p : MvPolynomial (Fin n) (ZMod 3), p.totalDegree ≤ n / 2 + n.sqrt ∧
      (∀ i, p.degreeOf i ≤ 1) ∧ ∀ x : G, eval (signPoint x.val) p = F x := by
  have hd : (1 + q).totalDegree ≤ n.sqrt :=
    (totalDegree_add ..).trans (by simpa using hdeg)
  have hs (x : Fin n → Bool) : (∏ i, signPoint x i) ^ 2 = 1 := by
    rw [← prod_pow]
    apply prod_eq_one
    intro i _; cases h : x i <;> simp [signPoint, h]
  have hv (x) (hx : x ∈ G) : eval (signPoint x) (1 + q) = ∏ i, signPoint x i := by
    rw [map_add, map_one, hag x hx]
    rcases sq_eq_one_iff.mp (hs x) with h | h <;> rw [h] <;> decide
  obtain ⟨p, hp, hm, he⟩ := interpolate hd hv F
  exact ⟨p, hp.trans (by omega), hm, he⟩

end ParityAgreement
