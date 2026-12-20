/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# A root-count list bound for Parvaresh–Vardy correlated powers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Construction 5.21 and Theorem 5.22, (5.2)–(5.4), pp. 145–147; here only correlated-power
evaluation and the conditional root-list argument are formalized. -/

namespace Cslib.CodingTheory.ParvareshVardy

open Polynomial AdjoinRoot Finset

variable {F : Type*} [Field F] {h m : ℕ}

/-- **Parvaresh–Vardy coordinate polynomials.** For a message $f$ over a field, a monic
modulus $E$, a natural powering base $h$, and coordinate $i$, take the remainder of
$f^{h^i}$ on division by $E$. Evaluating these polynomials gives the correlated symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Construction 5.21, p. 145; reduces f^(hⁱ) modulo an irreducible E of degree >d over Fq.
Here the coordinate operation only needs a field and a monic modulus. -/
@[expose] public noncomputable def coord (E f : F[X]) (h i : ℕ) : F[X] := (f ^ (h ^ i)) %ₘ E

/-- **PV evaluation word.** Over a field, for a message $f$, monic modulus $E$, power $h$ and
width $m$, the symbol at $y$ is the vector of values at $y$ of the $m$ reduced powers. For
a finite field indexing by the field itself gives the full-length code.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Construction 5.21, p. 145; evaluates m reduced powers at each y∈Fq for degree-≤d
messages; here evaluation is defined over any field, specializing to length q. -/
@[expose] public noncomputable def encode (E f : F[X]) (h m : ℕ) (y : F) (i : Fin m) : F :=
  (coord E f h i.val).eval y

/-- **Compressed interpolant.** Let $E$ be a polynomial over a field. Encode each exponent
vector $b$ of length $m$ with entries below $h$ by $\sum_i b_i h^i$. Use that position in a
univariate polynomial over $F[Y]/(E)$ for the residue of the interpolant coefficient $A_b$.
Thus $A$ specifies exactly the terms $A_b(Y)\prod_i Z_i^{b_i}$, including zero coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, proof of Theorem 5.22, pp. 146–147; forms Q* by substituting successive powers of Z
modulo E; here the bounded exponent box is encoded explicitly by base-h positions. -/
@[expose] public noncomputable def compressed (E : F[X]) (A : (Fin m → Fin h) → F[X]) :
    (AdjoinRoot E)[X] := ∑ b, monomial (finFunctionFinEquiv b).val (mk E (A b))

/-- **Substitution of the correlated coordinates.** Given an interpolant with coefficient
array $A$ on the exponent box $[0,h)^m$, substitute the actual remainder polynomials of
message $f$ and modulus $E$ for the $m$ symbol variables, keeping the message variable free.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Theorem 5.22, (5.2), p. 146; the proof substitutes the reduced coordinates into Q; here
that polynomial is defined for a box of coefficients. -/
@[expose] public noncomputable def substitute (E f : F[X]) (A : (Fin m → Fin h) → F[X]) : F[X] :=
  ∑ b, A b * ∏ i, coord E f h i.val ^ (b i).val

/-- **The digit coefficient survives compression.**
For a field $F$ and a polynomial modulus $E\in F[X]$, a bounded interpolant coefficient array $A$
and any digit vector $b∈[0,h)^m$, the coefficient at the base-$h$ position of $b$ in $Q^*$ is
precisely the residue of $A_b$ modulo $E$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, proof of Theorem 5.22, pp. 146–147; uses distinct base-h exponents. Here, for a field F
and E∈F[X], each digit position has coefficient exactly the corresponding residue modulo E. -/
public theorem compressed_coeff (E : F[X]) (A : (Fin m → Fin h) → F[X]) (b : Fin m → Fin h) :
    (compressed E A).coeff (∑ i, (b i).val * h ^ i.val) = mk E (A b) := by
  classical
  rw [← finFunctionFinEquiv_apply_val b, compressed, finsetSum_coeff, sum_eq_single b]
  · exact coeff_monomial_same ..
  · intro a _ hab
    exact coeff_monomial_of_ne _ (fun he ↦ hab (finFunctionFinEquiv.injective (Fin.ext he.symm)))
  · simp

/-- **Nonzero compressed polynomial of bounded degree.** For a field and a polynomial
modulus $E$, suppose at least one coefficient $A_b$ on the $m$-variable box of exponents
below $h$ is not divisible by $E$. Then $Q^*$ is nonzero and has degree strictly below $h^m$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, proof of Theorem 5.22, pp. 146–147; argues Q* is nonzero after removing E factors. Here
one surviving coefficient implies nonvanishing and degree <hᵐ for a general modulus. -/
public theorem compressed_spec (E : F[X]) (A : (Fin m → Fin h) → F[X]) (hA : ∃ b, ¬ E ∣ A b) :
    compressed E A ≠ 0 ∧ (compressed E A).natDegree < h ^ m := by
  obtain ⟨b, hb⟩ := hA
  constructor
  · intro hz
    apply hb; apply mk_eq_zero.mp
    rw [← compressed_coeff E A b, hz, coeff_zero]
  · have hpos := (finFunctionFinEquiv b).isLt
    apply Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := h ^ m - 1) ?_) (by omega)
    exact fun a _ ↦ (natDegree_monomial_le _).trans (by have := (finFunctionFinEquiv a).isLt; omega)

/-- **Evaluating the compression agrees with reducing the substitution.** For a message $f$
and modulus $E$ over a field, evaluate $Q^*$ on the residue class of $f$. This equals the
class of the polynomial obtained by substituting the $m$ actual reduced powers in the
interpolant $A$ with individual exponents below $h$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Theorem 5.22, reduction after (5.2), pp. 146–147; the book deduces a root from zero
substitution; here quotient evaluation equals reduced substitution for every message. -/
public theorem eval_compressed (E f : F[X]) (A : (Fin m → Fin h) → F[X]) :
    (compressed E A).eval (mk E f) = mk E (substitute E f A) := by
  have hc (i : Fin m) : mk E (coord E f h i.val) = mk E f ^ (h ^ i.val) := by
    rw [coord, modByMonic_eq_sub_mul_div, map_sub, map_mul, mk_self, zero_mul, sub_zero, map_pow]
  simp only [compressed, substitute, eval_finsetSum, eval_monomial, map_sum, map_mul, map_prod,
    map_pow, hc, ← pow_mul, finFunctionFinEquiv_apply_val, prod_pow_eq_pow_sum]
  apply sum_congr rfl
  intro b _
  simp only [Nat.mul_comm (b _).val]

/-- **Root list bound for the reduced relation.** Let $E$ be irreducible over a field and $A$
an interpolant with $m$ exponent digits below $h$ and some coefficient not divisible by $E$.
For any finite collection of distinct messages of degree strictly below $\deg E$, if the
substitution for each message is zero modulo $E$, there are at most $h ^ m - 1$ messages. The
power $h^m$ is positive whenever the coefficient hypothesis holds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, proof of Theorem 5.22, pp. 146–147; counts roots over Fq[Y]/(E); here any finite set of
distinct degree-<deg E messages satisfying the reduced relation has size ≤hᵐ−1 for irreducible
E. -/
public theorem reduced_list {E : F[X]} (hE : Irreducible E) (A : (Fin m → Fin h) → F[X])
    (hA : ∃ b, ¬ E ∣ A b) (S : Finset F[X]) (hd : ∀ f ∈ S, f.degree < E.degree)
    (hr : ∀ f ∈ S, E ∣ substitute E f A) : S.card ≤ h ^ m - 1 := by
  classical
  let := Fact.mk hE
  have hs := compressed_spec E A hA
  have hi : Set.InjOn (mk E) S := by
    intro f hf g hg he
    by_contra hne
    exact (not_lt_of_ge (degree_le_of_dvd (mk_eq_mk.mp he) (sub_ne_zero.mpr hne)))
      ((degree_sub_le ..).trans_lt (max_lt (hd _ hf) (hd _ hg)))
  have hle := card_le_card_of_injOn (t := (compressed E A).roots.toFinset) (mk E) (s := S)
    (fun f hf ↦ Multiset.mem_toFinset.mpr <| (mem_roots hs.1).mpr <| by
      change (compressed E A).eval _ = 0
      rw [eval_compressed]; exact mk_eq_zero.mpr (hr f hf)) hi
  exact (hle.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans
    (Nat.le_sub_one_of_lt hs.2)

/-- **Agreement at enough field points gives a formal polynomial identity.** Let $E$ be
monic and irreducible over a field, with $d=\deg E-1≥0$. Let $A_b$ have degree at most $D$
for every exponent vector $b∈[0,h)^m$, with $h≥1$. At the points of a finite set $T$, let
the received $m$-tuple coincide with the symbol encoded from $f$, and suppose the interpolant
vanishes at each of these received symbols. If $|T|>D+m(h - 1)d$, substituting the actual
coordinate polynomials gives zero in $F[Y]$, before reduction by $E$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Theorem 5.22, (5.2)–(5.3), pp. 146–147; the book uses coefficient degree <dY and εq ≥
dY+(h−1)dm. Here degrees ≤D require strictly more than D+(h−1)dm agreements. -/
public theorem agreement_identity {E : F[X]} (hmon : E.Monic) (hE : Irreducible E) (hh : 0 < h)
    (A : (Fin m → Fin h) → F[X]) {D : ℕ} (hd : ∀ b, (A b).natDegree ≤ D) (f : F[X])
    (r : F → Fin m → F) (T : Finset F) (ha : ∀ y ∈ T, r y = encode E f h m y)
    (hc : ∀ y ∈ T, (∑ b, (A b).eval y * ∏ i, r y i ^ (b i).val) = 0)
    (ht : D + m * ((h - 1) * (E.natDegree - 1)) < T.card) : substitute E f A = 0 := by
  classical
  have hf (i : Fin m) : (coord E f h i.val).natDegree ≤ E.natDegree - 1 :=
    Nat.le_sub_one_of_lt (natDegree_modByMonic_lt _ hmon hE.ne_one)
  have hdeg : (substitute E f A).natDegree ≤ D + m * ((h - 1) * (E.natDegree - 1)) := by
    apply natDegree_sum_le_of_forall_le
    intro b _
    apply natDegree_mul_le.trans (Nat.add_le_add (hd b) ((natDegree_prod_le ..).trans ?_))
    calc
      _ ≤ ∑ _i : Fin m, (h - 1) * (E.natDegree - 1) := sum_le_sum fun i _ ↦
        natDegree_pow_le.trans (Nat.mul_le_mul (Nat.lt_succ_iff.mp <|
          (b i).isLt.trans_eq (Nat.sub_add_cancel hh).symm) (hf i))
      _ = _ := by simp
  by_contra hn
  have hroots : T.val ⊆ (substitute E f A).roots := by
    intro y hy
    apply (mem_roots hn).mpr
    have he := hc y hy
    rw [ha y hy] at he
    simpa only [IsRoot.def, substitute, encode, eval_finsetSum, eval_mul, eval_prod, eval_pow]
      using he
  exact (not_le_of_gt ht) ((card_le_degree_of_subset_roots hroots).trans hdeg)

/-- **PV list bound about a received word.** Let $F$ be a finite field, $E$ monic irreducible
of degree $d+1$, $h≥1$ the power, $m$ the symbol width, and $r$ a received word on all field
points. Suppose a box interpolant $A$ with coefficient degrees at most $D$ vanishes on all
received symbols and has a coefficient not divisible by $E$. For any finite set $S$ of
messages of degree below $\deg E$, at most $h ^ m - 1$ of them agree with $r$ at strictly more
than $D+m(h - 1)d$ points (the agreement count compares entire $m$-tuples). No factoring or
running-time claim is involved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.3, Theorem 5.22, (5.2)–(5.4), pp. 146–147; the book selects parameters for efficient
decoding. Given a valid box interpolant here, ≤hᵐ−1 messages exceed D+(h−1)dm agreements; no
factoring claim. -/
public theorem agreement_list [Fintype F] [DecidableEq F] {E : F[X]} (hmon : E.Monic)
    (hE : Irreducible E) (hh : 0 < h) (A : (Fin m → Fin h) → F[X]) (hA : ∃ b, ¬ E ∣ A b)
    {D : ℕ} (hD : ∀ b, (A b).natDegree ≤ D) (r : F → Fin m → F)
    (hc : ∀ y, (∑ b, (A b).eval y * ∏ i, r y i ^ (b i).val) = 0)
    (S : Finset F[X]) (hS : ∀ f ∈ S, f.degree < E.degree) :
    (S.filter fun f ↦ D + m * ((h - 1) * (E.natDegree - 1)) <
      (univ.filter fun y ↦ r y = encode E f h m y).card).card ≤ h ^ m - 1 := by
  apply reduced_list hE A hA _ (fun f hf ↦ hS f (mem_filter.mp hf).1)
  intro f hf
  rw [agreement_identity hmon hE hh A hD f r (univ.filter fun y ↦ r y = encode E f h m y)
    (fun y hy ↦ (mem_filter.mp hy).2) (fun y _ ↦ hc y) (mem_filter.mp hf).2]
  exact dvd_zero _

end Cslib.CodingTheory.ParvareshVardy
