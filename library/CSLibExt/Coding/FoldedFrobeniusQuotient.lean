/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Multiplicative folding as Frobenius in a polynomial quotient

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, poses an algebraic decoding approach based on a displayed
one-shift congruence. The iterated congruence, the irreducibility of the modulus for a primitive
multiplier and the root count over the quotient field are in V. Guruswami and A. Rudra,
*Explicit codes achieving list decoding capacity: error-correction with optimal redundancy*,
IEEE Trans. Inform. Theory 54(1) (2008), authors' full version,
Lemma 3.5 (§3.3), the proof of Theorem 3.6 and §4 (not read; unverified). Each declaration
below states its scope; there is no interpolation or decoding algorithm. -/

namespace Cslib.CodingTheory.FoldedFrobenius

open Polynomial AdjoinRoot Module Finset

variable {F : Type*} [Field F] [Fintype F]

/-- **Folding modulus.** For a field $F$ of size $q$ and multiplier $γ∈F$, take
$H_γ=X^{q-1}-γ$. The exponent is positive since $q≥2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, displays the modulus X^(q−1)−γ for the one-shift relation. Here
that polynomial is defined for any γ over the q-element field; q≥2 makes the exponent positive.
-/
@[expose] public noncomputable def modulus (γ : F) : F[X] := X ^ (Fintype.card F - 1) - C γ

private lemma root_iterate {A : Type*} [CommRing A] [Algebra F A] {γ : F} {x : A}
    (hx : x ^ (Fintype.card F - 1) = algebraMap F A γ) (i : ℕ) :
    x ^ (Fintype.card F ^ i) = algebraMap F A (γ ^ i) * x := by
  let q := Fintype.card F
  have h : x ^ q = algebraMap F A γ * x := by
    rw [← hx, ← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := F))]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (Fintype.card F), pow_mul, ih, mul_pow, ← map_pow, FiniteField.pow_card,
      h, pow_succ γ, map_mul, mul_assoc]

private lemma root_relation (γ : F) :
    (root (modulus γ)) ^ (Fintype.card F - 1) = algebraMap F (AdjoinRoot (modulus γ)) γ := by
  have h := mk_self (f := modulus γ)
  change mk (modulus γ) (X ^ (Fintype.card F - 1) - C γ) = 0 at h
  simpa only [map_sub, map_pow, mk_X, mk_C, AdjoinRoot.algebraMap_eq, sub_eq_zero] using h

/-- **Every folded shift is an iterated Frobenius.** For a field $F$ with $q$ elements,
any $γ∈F$, any $f∈F[X]$ and any natural $i$, the difference $f(γ^iX)-f(X)^{q^i}$ is
divisible by $H_γ=X^{q-1}-γ$. Equivalently the two residues are equal in $F[X]/(H_γ)$.
No primitivity or irreducibility assumption is needed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, displays the single-shift relation as the basis for a decoding
question. V. Guruswami and A. Rudra,
*Explicit codes achieving list decoding capacity: error-correction with optimal redundancy*,
IEEE Trans. Inform. Theory 54(1) (2008), authors' full version,
Lemma 3.5(2) (§3.3) and §4 (not read; unverified), state f(γ^j X) = f(X)^(q^j) modulo
X^(q−1)−γ for primitive γ and every j ≥ 1. The proof of Lemma 3.5(2) there does not use
primitivity and gives the divisibility by X^(q−1)−γ directly. The statement here is for
arbitrary γ and arbitrary f ∈ F[X]. -/
public theorem shift_congr (γ : F) (f : F[X]) (i : ℕ) :
    mk (modulus γ) (f.comp (C (γ ^ i) * X)) = mk (modulus γ) f ^ (Fintype.card F ^ i) ∧
      modulus γ ∣ f.comp (C (γ ^ i) * X) - f ^ (Fintype.card F ^ i) := by
  let A := AdjoinRoot (modulus γ)
  let x := root (modulus γ)
  let φ := (FiniteField.frobeniusAlgHom F A) ^ i
  have hφ (z : A) : φ z = z ^ (Fintype.card F ^ i) := by
    simp only [φ, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  have h : mk (modulus γ) (f.comp (C (γ ^ i) * X)) = mk (modulus γ) f ^ (Fintype.card F ^ i) := by
    rw [← aeval_eq, aeval_comp, map_mul, aeval_C, aeval_X, ← root_iterate (root_relation γ) i]
    change aeval (x ^ (Fintype.card F ^ i)) f = _
    rw [← hφ x, aeval_algHom_apply, hφ, aeval_eq]
  exact ⟨h, mk_eq_mk.mp (h.trans (map_pow ..).symm)⟩

/-- **Frobenius return times of a binomial root.**
Let $F$ be a finite field with $q$ elements, let $γ$ have multiplicative order exactly $q-1$ in
$F$, and let $x$ in a field extension $L/F$ satisfy $x^{q-1}=γ$. Then $x^{q^i}=x$ holds precisely
for multiples $i$ of $q-1$. In particular the Frobenius orbit of any root in an algebraic closure
has length $q-1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, gives the one-shift congruence, not an orbit-length theorem.
V. Guruswami and A. Rudra,
*Explicit codes achieving list decoding capacity: error-correction with optimal redundancy*,
IEEE Trans. Inform. Theory 54(1) (2008), authors' full version,
proof of Lemma 3.5(1) (§3.3) (not read; unverified): there, a root of a degree-b factor fixed
by the b-th Frobenius forces (q−1) ∣ b. The statement here is the equivalence, for a root in
any field extension of F. -/
public theorem root_fixed_iff {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1))
    {L : Type*} [Field L] [Algebra F L] {x : L}
    (hx : x ^ (Fintype.card F - 1) = algebraMap F L γ) (i : ℕ) :
    x ^ (Fintype.card F ^ i) = x ↔ Fintype.card F - 1 ∣ i := by
  have hn := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
  have hx0 : x ≠ 0 := fun he ↦ (hγ.ne_zero hn.ne') ((algebraMap F L).injective (by
    simpa only [he, zero_pow hn.ne', map_zero] using hx.symm))
  rw [root_iterate hx, ← hγ.pow_eq_one_iff_dvd]
  exact ⟨fun h ↦ (algebraMap F L).injective (by
    rw [map_one]; exact mul_right_cancel₀ hx0 (h.trans (one_mul x).symm)),
    fun h ↦ by rw [h, map_one, one_mul]⟩

private lemma card_adjoin_root {g : F[X]} (hg : g ≠ 0) :
    Nat.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
  let b := powerBasis hg
  let := b.finite
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, b.finrank, powerBasis_dim]

/-- **Primitive folding gives a field quotient.**
Let $F$ be a finite field with $q$ elements and $γ$ have order $q-1$ in $F$. Then $X^{q-1}-γ$ is
irreducible. Consequently its quotient is a field with $q^{q-1}$ elements. The assertion concerns
the particular folding modulus, not an assumption of irreducibility on an auxiliary polynomial.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, motivates the modulus by its shift congruence.
V. Guruswami and A. Rudra,
*Explicit codes achieving list decoding capacity: error-correction with optimal redundancy*,
IEEE Trans. Inform. Theory 54(1) (2008), authors' full version,
Lemma 3.5(1) (§3.3), the proof of Theorem 3.6 and Remark 4.2 (§4) (not read; unverified),
prove X^(q−1)−γ irreducible for primitive γ, use that its quotient is a field, and identify
the quotient's elements with the polynomials of degree below q−1. -/
public theorem primitive_modulus {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) :
    Irreducible (modulus γ) ∧ IsField (AdjoinRoot (modulus γ)) ∧
      Nat.card (AdjoinRoot (modulus γ)) = Fintype.card F ^ (Fintype.card F - 1) := by
  let n := Fintype.card F - 1
  have hn : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd : (modulus γ).natDegree = n := natDegree_X_pow_sub_C γ
  have h0 : modulus γ ≠ 0 := X_pow_sub_C_ne_zero hn γ
  obtain ⟨g, hg, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos _ (hd ▸ hn)) h0
  let L := AdjoinRoot g
  let : Fact (Irreducible g) := ⟨hg⟩
  let b := powerBasis hg.ne_zero
  let := b.finite
  let : Finite L := Module.finite_of_finite F (M := AdjoinRoot g)
  let := Fintype.ofFinite L
  have hx : (root g) ^ n = algebraMap F L γ := by
    have h := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdiv (eval₂_root g)
    change eval₂ (of g) (root g) (X ^ n - C γ) = 0 at h
    change (root g) ^ n = algebraMap F (AdjoinRoot g) γ
    simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, AdjoinRoot.algebraMap_eq]
      using h
  have hc : Fintype.card L = Fintype.card F ^ g.natDegree :=
    Fintype.card_eq_nat_card.trans (card_adjoin_root hg.ne_zero)
  have hfix : (root g) ^ (Fintype.card F ^ g.natDegree) = root g := hc ▸ FiniteField.pow_card _
  have hle := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg))
    ((root_fixed_iff hγ hx g.natDegree).mp hfix)
  have hi := (associated_of_dvd_of_natDegree_le hdiv h0 (hd ▸ hle)).irreducible hg
  exact ⟨hi, isField_iff_irreducible.mpr hi, (card_adjoin_root h0).trans (congrArg (_ ^ ·) hd)⟩

/-- **A finite list bound from a folded linear relation.** Over a field of size $q$, let $γ$
have order $q-1$. Fix a polynomial $b∈F[X]$ (the term not involving $f$) and $s$ coefficient
polynomials $A_j$, with at least one $A_j$ not divisible by $H=X^{q-1}-γ$. Suppose a finite
set of distinct polynomials $f$ of degree below $q-1$ satisfies $b+\sum_{j<s}A_j f(γ^j X)=0$
modulo $H$. Then its size is at most $q^{\max(0,s-1)}$. This counts candidate messages;
it neither constructs an interpolation relation nor asserts a decoding radius or runtime.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, asks for a decoding approach based on one congruence; the same
book's Lemma 17.3.4, p. 357, proves the bound q^(s−1) for an affine relation in the shifts,
and §17.4, Bibliographic Notes, p. 363, credits the bound q^(s−1) to Guruswami and Rudra.
V. Guruswami and A. Rudra,
*Explicit codes achieving list decoding capacity: error-correction with optimal redundancy*,
IEEE Trans. Inform. Theory 54(1) (2008), authors' full version,
§4 (not read; unverified), reduce the shifts by Lemma 3.5 and count roots over the quotient
field. The statement here is for a relation holding modulo X^(q−1)−γ and candidates of degree
below q−1; no interpolation, decoding radius or runtime is proved. -/
public theorem list_bound {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) {s : ℕ}
    (A : Fin s → F[X]) (b : F[X]) (hA : ∃ i, ¬modulus γ ∣ A i) (S : Finset F[X])
    (hdeg : ∀ f ∈ S, f.degree < ((Fintype.card F - 1 : ℕ) : WithBot ℕ))
    (hrel : ∀ f ∈ S, modulus γ ∣ b + ∑ j, A j * f.comp (C (γ ^ j.val) * X)) :
    S.card ≤ Fintype.card F ^ (s - 1) := by
  classical
  let H := modulus γ
  let : Fact (Irreducible H) := ⟨(primitive_modulus hγ).1⟩
  let q := Fintype.card F
  let Q : (AdjoinRoot H)[X] := C (mk H b) + ∑ j, C (mk H (A j)) * X ^ (q ^ j.val)
  have hn (j : Fin s) : 0 < q ^ j.val := pow_pos Fintype.card_pos _
  have hQ : Q ≠ 0 := by
    obtain ⟨i, hi⟩ := hA
    intro h
    have he := congrArg (fun P : (AdjoinRoot H)[X] ↦ P.coeff (q ^ i.val)) h
    have hij (j : Fin s) : q ^ i.val = q ^ j.val ↔ j = i :=
      (Nat.pow_right_injective (Fintype.one_lt_card (α := F))).eq_iff.trans
        (Fin.val_inj.trans eq_comm)
    apply hi
    apply mk_eq_zero.mp
    simpa only [Q, coeff_add, coeff_C, ite_eq_right (hn i).ne', finsetSum_coeff, coeff_C_mul_X_pow,
      hij, sum_ite_eq', mem_univ, ite_true, coeff_zero, zero_add] using he
  have hdegree : Q.natDegree ≤ q ^ (s - 1) := (natDegree_add_le ..).trans (max_le (by simp) <|
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_le ..).trans
      ((natDegree_X_pow ..).le.trans
        (Nat.pow_le_pow_right Fintype.card_pos (by have := i.isLt; omega))))
  have hroot (f : F[X]) (hf : f ∈ S) : Q.IsRoot (mk H f) := by
    have he := mk_eq_zero.mpr (hrel f hf)
    change mk H (b + ∑ j, A j * f.comp (C (γ ^ j.val) * X)) = 0 at he
    simp only [map_add, map_sum, map_mul] at he
    simpa only [H, (shift_congr γ f _).1, Q, IsRoot.def, eval_add, eval_C, eval_finsetSum,
      eval_mul, eval_pow, eval_X, q] using he
  have hi : Set.InjOn (mk H) S := by
    intro f hf g hg he
    by_contra hne
    have hd := degree_le_of_dvd (mk_eq_mk.mp he) (sub_ne_zero.mpr hne)
    have hp := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
    rw [show H = X ^ (q - 1) - C γ from rfl, degree_X_pow_sub_C hp] at hd
    exact (not_lt_of_ge hd) ((degree_sub_le ..).trans_lt (max_lt (hdeg _ hf) (hdeg _ hg)))
  exact (card_le_card_of_injOn (mk H) (fun f hf ↦ Multiset.mem_toFinset.mpr
    ((mem_roots hQ).mpr (hroot f hf))) hi).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hdegree))

end Cslib.CodingTheory.FoldedFrobenius
