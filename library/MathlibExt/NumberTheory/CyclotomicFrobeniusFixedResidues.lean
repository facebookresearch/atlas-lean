/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Integer residues in a prime-power cyclotomic order

Raising to the full order of the primitive root kills it modulo the prime. This power map
is an iterate of Frobenius, so on any polynomial in that root it amounts to evaluation at
one in the prime field. A fixed class is therefore an integer residue.

## References

* Keith Conrad, *Kummer's lemma*, Theorem 9 and Corollary 10, pp. 7–8,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/kummer.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

/-- **Frobenius-fixed residues in a prime-power cyclotomic order.**
Let $p$ be prime, $r\ge1$, and $\zeta$ a primitive root of unity of order $p^r$ in a
characteristic-zero field. Put $S=\mathbb Z[\zeta]$. A class in $S/pS$ satisfies $x^p=x$
if and only if it is the image of an ordinary integer. The quotient is by $p$, not by
$1-\zeta$, and the assertion is not restricted to units or to regular primes.

Source: Keith Conrad, *Kummer's lemma*, Theorem 9 and Corollary 10, pp. 7–8,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/kummer.pdf>. The iterated-Frobenius
proof here is derived from the polynomial presentation of the order. -/
public theorem cyclotomic_frobenius_fixed_residues {K : Type*} [Field K] [CharZero K]
    (p r : ℕ) [Fact p.Prime] (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ (r + 1))) :
    let S := Algebra.adjoin ℤ ({ζ} : Set K)
    let I := Ideal.span ({(p:S)} : Set S)
    ∀ x : S ⧸ I, x^p=x ↔ ∃ a : ℤ, x=(a : S ⧸ I) := by
  intro S I x
  let Q := S ⧸ I; let φ : S →+* Q := Ideal.Quotient.mk I
  rcases subsingleton_or_nontrivial Q with h|h
  · exact ⟨fun _ ↦ ⟨0,Subsingleton.elim ..⟩,fun _ ↦ Subsingleton.elim ..⟩
  have hp : p.Prime := Fact.out
  have p0 : (p:Q)=0 := by
    rw [← map_natCast φ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have : CharP Q p := (CharP.charP_iff_prime_eq_zero hp).mpr p0
  have fixed (a : ℤ) : (a:Q)^p=a := by
    have E := congrArg (ZMod.castHom (dvd_refl p) Q) (ZMod.pow_card (a:ZMod p))
    simpa only [map_pow,map_intCast] using E
  refine ⟨fun hx ↦ ?_,fun ⟨a,ha⟩ ↦ ha ▸ fixed a⟩
  have it (n : ℕ) : x^(p^n)=x := by induction n with
                                      | zero => simp
                                      | succ n ih => rw [pow_succ,pow_mul,ih,hx]
  let z : S := ⟨ζ,Algebra.subset_adjoin (by simp)⟩
  have powz : z^(p^(r+1))=1 := Subtype.ext hζ.pow_eq_one
  have all (y : S) : ∃ a : ℤ, (φ y)^(p^(r+1))=a := by
    obtain ⟨v,hv⟩ := y
    induction hv using Algebra.adjoin_induction with
    | mem v hv =>
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨1,by change (φ z)^(p^(r+1))=_; rw [← map_pow,powz,map_one,Int.cast_one]⟩
    | algebraMap v =>
      refine ⟨v,?_⟩; change (φ (v:S))^(p^(r+1)) = _; rw [map_intCast]
      have H (n : ℕ) : (v:Q)^(p^n) = v := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ,pow_mul,ih,fixed]
      exact H _
    | add a b ha hb H J =>
      obtain ⟨i,hi⟩ := H; obtain ⟨j,hj⟩ := J; refine ⟨i+j,?_⟩
      change (φ ((⟨a,ha⟩ : S)+(⟨b,hb⟩ : S)))^_ = _
      rw [map_add,add_pow_char_pow,hi,hj,Int.cast_add]
    | mul a b ha hb H J =>
      obtain ⟨i,hi⟩ := H; obtain ⟨j,hj⟩ := J; refine ⟨i*j,?_⟩
      change (φ ((⟨a,ha⟩ : S)*(⟨b,hb⟩ : S)))^_ = _
      rw [map_mul,mul_pow,hi,hj,Int.cast_mul]
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a,ha⟩ := all y; exact ⟨a,(it (r+1)).symm.trans (hy ▸ ha)⟩

end MathlibExt.NumberTheory
