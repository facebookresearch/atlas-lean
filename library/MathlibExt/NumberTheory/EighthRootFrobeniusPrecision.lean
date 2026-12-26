/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open NumberField IsCyclotomicExtension Polynomial Ideal
open scoped BigOperators

private lemma contractInt (K : Type*) [Field K] [NumberField K] (m a : ℤ) :
    (m : 𝓞 K) ∣ (a : 𝓞 K) ↔ m ∣ a := by
  have eq := Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) (Ideal.span {m})
  have e := SetLike.ext_iff.mp eq a
  rw [Ideal.map_span,Set.image_singleton] at e
  simpa [Ideal.mem_comap,Ideal.mem_span_singleton] using e

private lemma noTwo (p : ℕ) (hp : p.Prime) (h : p ≠ 2) : ¬p ∣ 2 := by
  intro d; exact (Nat.dvd_prime Nat.prime_two).mp d |>.elim hp.ne_one h

private lemma primeFrob {R : Type*} [CommRing R] (p r : ℕ) [Fact p.Prime] (x y : R) :
    (p:R) ∣ (x+y)^(p^r)-(x^(p^r)+y^(p^r)) := by
  let I : Ideal R := span {(p:R)}; let Q := R ⧸ I; let f := Ideal.Quotient.mk I
  have h : (p:Q)=0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (subset_span (by simp))
  by_cases trivial : Subsingleton Q
  · exact mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim (f _) 0))
  let primeFrobNontrivial := not_subsingleton_iff_nontrivial.mp trivial
  let primeFrobChar := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr h
  apply mem_span_singleton.mp; apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  simp [map_sub,map_add,map_pow,add_pow_char_pow]

private lemma exponent (p r : ℕ) [prime : Fact p.Prime] (odd : p ≠ 2) (hr : 0 < r) (k : ℕ) :
    (p:ℤ)^k ∣ (2:ℤ)^(p^r-1)-1 ↔ (p:ℤ)^k ∣ (2:ℤ)^(p-1)-1 := by
  let M := ∑ i∈Finset.range r,p^i
  have id : p^r-1=(p-1)*M := by
    rw [mul_comm]; exact (geom_sum_mul_of_one_le prime.out.one_le r).symm
  have copM : ¬p∣M := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'; dsimp [M]; rw [Finset.sum_range_succ']
    simp only [pow_succ',pow_zero,← Finset.mul_sum]
    exact fun h ↦ prime.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right ..)).mp h)
  let x := (2:ℤ)^(p-1)
  have e : (p:ℤ)∣x-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only [x]; push_cast
    have two : (2:ZMod p) ≠ 0 := by
      simpa only [Nat.cast_ofNat,ZMod.natCast_eq_zero_iff] using
        ((ZMod.natCast_eq_zero_iff (2:ℕ) p).not.mpr (noTwo p prime.out odd))
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one two)
  have geom : IsCoprime (p:ℤ) (∑ i∈Finset.range M,x^i) := by
    apply ((Nat.prime_iff_prime_int.mp prime.out).coprime_iff_not_dvd).mpr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at e ⊢
    have ex : (x:ZMod p)=1 := by push_cast at e; linear_combination e
    simpa [ex,ZMod.natCast_eq_zero_iff] using copM
  rw [id,pow_mul]; change _∣x^M-1 ↔ _∣x-1
  rw [← geom_sum_mul]; constructor
  · exact (show IsCoprime ((p:ℤ)^k) _ from geom.pow_left).dvd_of_dvd_mul_left
  · intro h; exact h.trans (dvd_mul_left ..)

/-- **The exact precision of the second-supplement Frobenius congruence.**
Let $K$ be an eighth cyclotomic field over $\mathbb Q$, and let $\zeta$ be the distinguished
primitive eighth root of unity chosen for $K$ (`zeta 8 ℚ K`), viewed in the ring of integers of $K$.
Put $\tau=\zeta+\zeta^7$. For an odd prime $p$ and $r\ge1$, put $\tau_r=\zeta^{p^r}+\zeta^{7p^r}$.
Some automorphism $\sigma$ of $K$ sends $\zeta$ to $\zeta^p$ and satisfies $\sigma^r(\tau)=\tau_r$,
and $\tau^2=\tau_r^2=2$. For every natural $k$, $\tau^{p^r}\equiv\tau_r\pmod{p^k}$ in the ring of
integers exactly when $p^k\mid2^{p-1}-1$. At $p=1093$ and $p=3511$ the congruence holds exactly for
$k\le2$.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction* (2018), Chapter 4, §§6–7,
pp. 63–65, equation (23) (not read; unverified).
Clark uses the first congruence; the exact precision at all iterates is derived here. -/
public theorem eighth_root_frobenius_precision_at_odd_primes (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {8} ℚ K] (p r : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2) (hr : 0 < r) :
    let z := (zeta_spec 8 ℚ K).toInteger
    let t := z+z^7
    let u := z^(p^r)+(z^7)^(p^r)
    (∃ σ : Gal(K/ℚ), σ • z = z ^ p ∧ (σ ^ r) • t = u) ∧ t^2=2 ∧ u^2=2 ∧
      (∀ k : ℕ, t^(p^r)-u∈Ideal.span {((p:𝓞 K)^k)} ↔ (p:ℤ)^k ∣ (2:ℤ)^(p-1)-1) ∧
      ((p=1093 ∨ p=3511) → ∀ k : ℕ, t^(p^r)-u∈Ideal.span {((p:𝓞 K)^k)} ↔ k≤2) := by
  intro z t u
  have hz : IsPrimitiveRoot z 8 := (zeta_spec 8 ℚ K).toInteger_isPrimitiveRoot
  have square {w : 𝓞 K} (hw : IsPrimitiveRoot w 8) : (w+w^7)^2=2 := by
    have neg : w^4= -1 := (hw.pow (by decide : 0<8) (by decide : 8=4*2)).eq_neg_one_of_two_right
    calc _ = w^2+2*w^8+w^2*(w^4)^3 := by ring
         _ = 2 := by rw [neg,hw.pow_eq_one]; ring
  have cop2 := hp.out.coprime_iff_not_dvd.mpr (noTwo p hp.out odd)
  have pc : (p^r).Coprime 8 := (cop2.pow_right 3).pow_left r
  have t2 := square hz
  have u2 : u^2=2 := by simpa [u,pow_right_comm z 7] using square (hz.pow_of_coprime _ pc)
  let X := t^(p^r)
  have con : (p:𝓞 K) ∣ X-u := primeFrob p r z (z^7)
  have two : IsCoprime (p:𝓞 K) 2 := by
    have c : IsCoprime (p:ℤ) 2 := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cop2)
    simpa using c.map (Int.castRingHom (𝓞 K))
  have cu : IsCoprime (p:𝓞 K) u := by rw [← u2,pow_two] at two; exact two.of_mul_right_left
  obtain ⟨j,hj⟩ := con
  have plus : IsCoprime (p:𝓞 K) (X+u) := by
    rw [show X+u=2*u+(p:𝓞 K)*j by linear_combination hj]
    exact (two.mul_right cu).add_mul_left_right j
  have char (k : ℕ) : t^(p^r)-u∈Ideal.span {((p:𝓞 K)^k)} ↔ (p:ℤ)^k∣(2:ℤ)^(p-1)-1 := by
    rw [mem_span_singleton]; change _∣X-u ↔ _
    have cancel {a b c : 𝓞 K} (h : IsCoprime a c) : a∣b ↔ a∣b*c :=
      ⟨fun hb ↦ hb.trans (dvd_mul_right ..),h.dvd_of_dvd_mul_right⟩
    rw [cancel (show IsCoprime ((p:𝓞 K)^k) _ from plus.pow_left),
      show (X-u)*(X+u)=2*((2:𝓞 K)^(p^r-1)-1) by
      have e : X^2=(2:𝓞 K)^(p^r) := by dsimp [X]; rw [pow_right_comm,t2]
      rw [← Nat.sub_add_cancel (Nat.one_le_pow r p hp.out.pos)] at e; rw [pow_succ] at e
      linear_combination e-u2,mul_comm 2,← cancel (show IsCoprime ((p:𝓞 K)^k) 2 from two.pow_left)]
    have c := contractInt K ((p:ℤ)^k) ((2:ℤ)^(p^r-1)-1); push_cast at c
    exact c.trans (exponent p r odd hr k)
  let unit := ZMod.unitOfCoprime p (by exact cop2.pow_right 3 : p.Coprime 8)
  let sigma := (autEquivPow K (cyclotomic.irreducible_rat (n := 8) (by decide))).symm unit
  have act : sigma • z = z ^ p := by
    apply RingOfIntegers.ext
    have e := autEquivPow_symm_apply_zeta K (cyclotomic.irreducible_rat (by decide)) unit
    change sigma (zeta 8 ℚ K) = (zeta 8 ℚ K)^p
    refine e.trans ?_; change _ ^ (p%8) = _
    simpa only [(zeta_spec 8 ℚ K).eq_orderOf.symm] using pow_mod_orderOf (zeta 8 ℚ K) p
  have iter (j : ℕ) : (sigma^j) • z = z^(p^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,mul_smul,act,smul_pow',ih,← pow_mul,pow_succ]
  have et : (sigma^r) • t = u := by
    let f := MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) (sigma ^ r)
    change f (z + z ^ 7) = z ^ p ^ r + (z ^ 7) ^ p ^ r
    rw [map_add, map_pow]
    change (sigma ^ r) • z + ((sigma ^ r) • z) ^ 7 = _
    rw [iter, pow_right_comm]
  refine ⟨⟨sigma,act,et⟩,t2,u2,char,?_⟩
  have exactTwo (a b : ℤ) (lo : a^2 ∣ b) (hi : ¬a^3 ∣ b) (k : ℕ) : a^k ∣ b ↔ k≤2 := by
    constructor
    · intro h; by_contra! h'; exact hi ((pow_dvd_pow a h').trans h)
    · intro h; exact (pow_dvd_pow a h).trans lo
  rintro (rfl|rfl) k <;> rw [char] <;> apply exactTwo <;> decide +kernel

end
end MetaMathlibExt
