/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib

/-! # Affine polynomial Frobenius congruences over composite moduli -/
namespace MetaMathlibExt
namespace AffineFrobenius
noncomputable section
open Polynomial Finset
private def ok {R : Type*} [CommRing R] (n : ℕ) (a b : R) : Prop :=
  (C a * X + C b) ^ n = C a * X ^ n + C b

private def cond {R : Type*} [CommRing R] (n : ℕ) (a b : R) : Prop :=
  a ^ n = a ∧ b ^ n = b ∧ ∀ i ∈ Icc 1 (n - 1), (n.choose i : R) * a ^ i * b ^ (n - i) = 0

private lemma charac {R : Type*} [CommRing R] (n : ℕ) (N : 1 < n) (a b : R) :
    ok n a b ↔ cond n a b := by
  have cf (i : ℕ) : ((C a * X + C b) ^ n).coeff i = b ^ (n - i) * (n.choose i : R) * a ^ i :=
    by rw [← coeff_X_add_C_pow, ← comp_C_mul_X_coeff]; simp
  have T : (C a * X ^ n + C b).coeff n = a := by
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C];
    simp [show n ≠ 0 by omega]
  have B : (C a * X ^ n + C b).coeff 0 = b := by
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C];
    simp [show 0 ≠ n by omega]
  have I (i : ℕ) (l : 0 < i) (h : i ≠ n) : (C a * X ^ n + C b).coeff i = 0 := by
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C]; simp [h, l.ne']
  constructor
  · intro H;
    have A (i : ℕ) : b ^ (n - i) * (n.choose i : R) * a ^ i = (C a * X ^ n + C b).coeff i :=
      (cf i).symm.trans (congrArg (fun f : R[X] ↦ f.coeff i) H)
    refine
      ⟨by simpa [coeff_C, show n ≠ 0 by omega] using A n, by
        simpa [show 0 ≠ n by omega] using A 0, ?_⟩;
    intro i h; obtain ⟨l, u⟩ := mem_Icc.mp h; have E := A i;
    rw [I i (by omega) (by omega)] at E; linear_combination E
  · rintro ⟨A, B', H⟩; apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i; rw [cf];
    by_cases h : i = 0; · subst i; simpa [show 0 ≠ n by omega] using B'
    by_cases hn : i = n; · subst i; simpa [coeff_C, show n ≠ 0 by omega] using A
    rw [I i (by omega) hn]; by_cases l : i ≤ n;
    · linear_combination H i (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

private abbrev R (p e : ℕ) :=
  ZMod (p ^ e)

private lemma nilFixed {A : Type*} [CommRing A] (x : A) (n e : ℕ) (N : 1 < n) (H : x ^ n = x)
    (Z : x ^ e = 0) : x = 0 := by
  have Q (k : ℕ) : x ^ (n ^ k) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, H]
  have E : e ≤ n ^ e := (Nat.lt_pow_self N).le;
  rw [← Q e, show n ^ e = e + (n ^ e - e) by omega, pow_add, Z, zero_mul]

private lemma fix {p e n : ℕ} (P : p.Prime) (_E : 0 < e) (N : 1 < n) (x : R p e)
    (H : x ^ n = x) : x = 0 ∨ IsUnit x := by
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩; by_cases b : p ∣ x.val
  · left; apply nilFixed x n e N H;
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff];
    exact pow_dvd_pow_of_dvd b e
  · right; rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime];
    exact (P.coprime_iff_not_dvd.mpr b).symm.pow_right _

private def exceptional (p e n : ℕ) : Prop :=
  e = 1 ∧ n = p ^ (Nat.log p n)

private instance de (p e n : ℕ) : Decidable (exceptional p e n) :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma interior {p e n : ℕ} (P : p.Prime) (E : 0 < e) (N : 1 < n) :
    (∀ i ∈ Icc 1 (n - 1), p ^ e ∣ n.choose i) ↔ exceptional p e n := by
  rw [← Finset.dvd_gcd_iff]; by_cases pp : IsPrimePow n
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow pp];
    obtain ⟨k, _, K, hn⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp pp;
    have F := Nat.minFac_prime (by omega : n ≠ 1); constructor
    · intro D;
      have eq : p = n.minFac :=
        (Nat.prime_dvd_prime_iff_eq P F).mp (dvd_trans (dvd_pow_self p E.ne') D);
      have L := Nat.le_of_dvd F.pos D; rw [← eq] at L hn;
      have S : e ≤ 1 := (Nat.pow_le_pow_iff_right P.one_lt).mp (by simpa using L);
      use (by omega : e = 1); rw [hn, Nat.log_pow P.one_lt]
    · rintro ⟨rfl, H⟩; rw [pow_one];
      have D : p ∣ n := H ▸ dvd_pow_self _ (by intro Z; rw [Z, pow_zero] at H; omega);
      have T := P.dvd_of_dvd_pow (hn ▸ D); exact T
  · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow N pp]; constructor
    · intro D;
      exact
        False.elim
          ((not_le_of_gt (Nat.one_lt_pow E.ne' P.one_lt)) (Nat.le_of_dvd (by decide) D))
    · rintro ⟨_, H⟩;
      exact
        False.elim
          (pp
            ((isPrimePow_nat_iff n).mpr
              ⟨p, _, P, by
                by_contra! Z; rw [show Nat.log p n = 0 by omega, pow_zero] at H;
                omega, H.symm⟩))

private lemma localLaw {p e n : ℕ} (P : p.Prime) (E : 0 < e) (N : 1 < n) (a b : R p e) :
    ok n a b ↔ a ^ n = a ∧ b ^ n = b ∧ (a = 0 ∨ b = 0 ∨ exceptional p e n) := by
  rw [charac _ N]; constructor
  · rintro ⟨A, B, I⟩; use A, B; rcases fix P E N a A with z | U
    · exact Or.inl z
    rcases fix P E N b B with z | V
    · exact Or.inr (Or.inl z)
    right; right;
    apply (interior P E N).mp; intro i h; apply (ZMod.natCast_eq_zero_iff ..).mp;
    apply (U.pow i).mul_right_cancel; apply (V.pow (n - i)).mul_right_cancel;
    simpa using I i h
  · rintro ⟨A, B, X⟩; use A, B; intro i hi; obtain ⟨l, h⟩ := mem_Icc.mp hi;
    rcases X with rfl | rfl | X
    · rw [zero_pow (by omega : i ≠ 0), mul_zero, zero_mul]
    · rw [zero_pow (by omega : n - i ≠ 0), mul_zero]
    · have T : ((n.choose i : ℕ) : R p e) = 0 :=
        (ZMod.natCast_eq_zero_iff ..).mpr ((interior P E N).mpr X i hi);
      rw [T, zero_mul, zero_mul]

private abbrev kerPow {G : Type*} [CommGroup G] (k : ℕ) :=
  (powMonoidHom k : G →* G).ker

private lemma unitKer {p e n : ℕ} (_P : p.Prime) (_E : 0 < e) (N : 1 < n) :
    let A := R p e;
    let U := { x : A // IsUnit x ∧ x ^ n = x };
    Nat.card U = Nat.card (kerPow (G := Aˣ) (n - 1)) := by
  intro A U; let k := n - 1;
  have h (x : Aˣ) : x.val ^ n = x.val ↔ x ^ k = 1 := by
    rw [show n = k + 1 by dsimp [k]; omega, pow_succ]; constructor;
    · intro H; apply Units.ext; apply x.isUnit.mul_right_cancel; simpa using H
    intro H; have T := congrArg Units.val H; change x.val ^ k = 1 at T; rw [T, one_mul]
  let f : U ≃ kerPow (G := Aˣ) k :=
    ⟨fun x ↦ ⟨x.prop.1.unit, (h x.prop.1.unit).mp (by simpa using x.prop.2)⟩, fun u ↦
      ⟨u.val.val, u.val.isUnit, (h u.val).mpr u.prop⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦
      Subtype.ext (Units.ext rfl)⟩;
  exact Nat.card_congr f

private lemma equivKer {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) (n : ℕ) :
    Nat.card (kerPow (G := G) n) = Nat.card (kerPow (G := H) n) := by
  apply Nat.card_congr;
  exact
    e.toEquiv.subtypeEquiv
      (fun x ↦ by
        change x ^ n = 1 ↔ e x ^ n = 1; rw [← map_pow, ← map_one e];
        exact e.injective.eq_iff.symm)

private lemma prodKer {G H : Type*} [CommGroup G] [CommGroup H] [Finite G] [Finite H]
    (n : ℕ) :
    Nat.card (kerPow (G := G × H) n) =
      Nat.card (kerPow (G := G) n) * Nat.card (kerPow (G := H) n) := by
  let e : kerPow (G := G × H) n ≃ kerPow (G := G) n × kerPow (G := H) n :=
    ⟨fun x ↦ (⟨x.val.1, congrArg Prod.fst x.prop⟩, ⟨x.val.2, congrArg Prod.snd x.prop⟩),
      fun x ↦ ⟨(x.1.val, x.2.val), Prod.ext x.1.prop x.2.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩;
  rw [Nat.card_congr e, Nat.card_prod]

private def d (p e k : ℕ) :=
  if p = 2 ∧ 3 ≤ e then (Nat.gcd k 2) * (Nat.gcd k (2 ^ (e - 2)))
  else Nat.gcd k ((p - 1) * p ^ (e - 1))

private lemma dExact {p e : ℕ} (P : p.Prime) (E : 0 < e) (k : ℕ) :
    Nat.card (kerPow (G := (R p e)ˣ) k) = d p e k := by
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩;
  classical
  by_cases X : p = 2 ∧ 3 ≤ e
  · obtain ⟨rfl, E3⟩ := X; let nt : Fact (1 < 2 ^ e) := ⟨Nat.one_lt_pow E.ne' (by decide)⟩;
    let G := (R 2 e)ˣ; let A := Subgroup.zpowers (ZMod.unitFive : (R 2 e)ˣ);
    let B := Subgroup.zpowers (-1 : G);
    let C : Subgroup.IsComplement (A : Set G) (B : Set G) :=
      ZMod.isComplement'_zpowers_unitFive_neg_one e
    let φ : A × B →* G :=
      { toFun := fun x ↦ x.1.val * x.2.val, map_one' := by simp,
        map_mul' := by intro x y; dsimp; ac_rfl };
    have I : Function.Bijective φ := C.equiv.symm.bijective;
    rw [← equivKer (MulEquiv.ofBijective φ I), prodKer, IsCyclic.card_powMonoidHom_ker,
      IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers, Nat.card_zpowers,
      ZMod.orderOf_unitFive, Units.orderOf_neg_one, ZMod.ringChar_zmod_n];
    dsimp [d];
    simp [E3,
      show 2 ^ e ≠ 2 by
          have T := Nat.one_lt_pow (by omega : e - 1 ≠ 0) (by decide : 1 < 2);
          rw [show e = (e - 1) + 1 by omega, pow_succ]; omega,
      Nat.gcd_comm, mul_comm]
  · have cy : IsCyclic (R p e)ˣ := by
      by_cases Z : p = 2; · subst p; apply (ZMod.isCyclic_units_two_pow_iff _).mpr; omega
      exact ZMod.isCyclic_units_of_prime_pow p P Z e
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow P E, d, ite_eq_right X, Nat.gcd_comm, Nat.mul_comm]

private lemma localCount {p e n : ℕ} (P : p.Prime) (E : 0 < e) (N : 1 < n) :
    Nat.card { x : R p e × R p e // ok n x.1 x.2 } =
      1 + 2 * d p e (n - 1) + (if exceptional p e n then (d p e (n - 1)) ^ 2 else 0) := by
  classical
  let nz : NeZero (p ^ e) := ⟨pow_ne_zero _ P.ne_zero⟩;
  let nt : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow E.ne' P.one_lt⟩;
  let U : Finset (R p e) := univ.filter (fun x ↦ IsUnit x ∧ x ^ n = x);
  let Z : Finset (R p e) := {0};
  have M (x : R p e) : x ∈ U ↔ IsUnit x ∧ x ^ n = x := by simp [U]
  have M0 : (0 : R p e) ∉ U := by simp [M]
  have F (x : R p e) : x ^ n = x ↔ x = 0 ∨ x ∈ U := by
    constructor;
    · intro A; rcases fix P E N x A with h | h
      · exact Or.inl h
      exact Or.inr ((M x).mpr ⟨h, A⟩)
    · rintro (rfl | H)
      · exact zero_pow (by omega)
      · exact ((M x).mp H).2
  have CU : U.card = d p e (n - 1) := by
    rw [← dExact P E, ← unitKer P E N];
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B := Z ×ˢ Z ∪ (Z ×ˢ U) ∪ (U ×ˢ Z);
  have D1 : Disjoint (Z ×ˢ Z) (Z ×ˢ U) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ h j;
    exact M0 ((show b = 0 by simpa [Z] using (mem_product.mp h).2) ▸ (mem_product.mp j).2)
  have D2 : Disjoint (Z ×ˢ Z ∪ (Z ×ˢ U)) (U ×ˢ Z) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ h j;
    have q : a = 0 := by
      rcases mem_union.mp h with h | h <;> simpa [Z] using (mem_product.mp h).1
    exact M0 (q ▸ (mem_product.mp j).1)
  have D3 : Disjoint B (U ×ˢ U) := by
    rw [disjoint_left]; rintro ⟨a, b⟩ h j; obtain ⟨J, K⟩ := mem_product.mp j;
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h <;>
        exact M0 ((show a = 0 by simpa [Z] using (mem_product.mp h).1) ▸ J)
    · exact M0 ((show b = 0 by simpa [Z] using (mem_product.mp h).2) ▸ K)
  have CB : B.card = 1 + 2 * U.card := by
    dsimp [B];
    rw [card_union_of_disjoint D2, card_union_of_disjoint D1]; simp [Z]; omega
  have totalEq :
    (univ.filter (fun x : R p e × R p e ↦ ok n x.1 x.2)) =
      if exceptional p e n then B ∪ (U ×ˢ U) else B :=
    by
    ext ⟨a, b⟩; simp only [mem_filter, mem_univ, true_and, localLaw P E N, F];
    by_cases X : exceptional p e n <;> simp [X, B, Z] <;> tauto
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, totalEq]; split_ifs with X
  · rw [card_union_of_disjoint D3, CB, card_product, CU, pow_two]
  · rw [CB, CU, add_zero]

private abbrev J (m : ℕ) :=
  ↥m.primeFactors

private abbrev A (m : ℕ) (p : J m) :=
  R p.val (m.factorization p.val)

private lemma crtLaw (m n : ℕ) (M : m ≠ 0) (N : 1 < n) (x : ZMod m × ZMod m) :
    let E := ZMod.equivPi m M;
    ok n x.1 x.2 ↔ ∀ p : J m, ok n (E x.1 p) (E x.2 p) := by
  intro E; rw [charac _ N]; simp_rw [charac _ N];
  have eqn (a b : ZMod m) : a = b ↔ ∀ p : J m, E a p = E b p :=
    E.injective.eq_iff.symm.trans funext_iff;
  dsimp only [cond];
  simp only [eqn, map_pow, map_mul, map_natCast, map_zero, Pi.pow_apply, Pi.mul_apply,
    Pi.zero_apply, Pi.natCast_apply];
  constructor
  · rintro ⟨a, b, c⟩ p; exact ⟨a p, b p, fun i h ↦ c i h p⟩
  · intro H; exact ⟨fun p ↦ (H p).1, fun p ↦ (H p).2.1, fun i h p ↦ (H p).2.2 i h⟩

private lemma total (m n : ℕ) (M : m ≠ 0) (N : 1 < n) :
    Nat.card { x : ZMod m × ZMod m // ok n x.1 x.2 } =
      ∏ p : J m,
        (1 + 2 * d p.val (m.factorization p.val) (n - 1) +
          (if exceptional p.val (m.factorization p.val) n then
            (d p.val (m.factorization p.val) (n - 1)) ^ 2
          else 0)) := by
  classical
  let e := ZMod.equivPi m M;
  let f : (ZMod m × ZMod m) ≃ ((p : J m) → A m p × A m p) :=
    ⟨fun x p ↦ (e x.1 p, e x.2 p), fun g ↦
      (e.symm (fun p ↦ (g p).1), e.symm (fun p ↦ (g p).2)), by intro x; simp, by
      intro g;
      funext p; simp⟩
  let j :
    { x : ZMod m × ZMod m // ok n x.1 x.2 } ≃
      ((p : J m) → { x : A m p × A m p // ok n x.1 x.2 }) :=
    (f.subtypeEquiv (fun x ↦ crtLaw m n M N x)).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr j, Nat.card_pi]; apply prod_congr rfl; intro p _;
  apply localCount (Nat.prime_of_mem_primeFactors p.prop) _ N;
  exact Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization] using p.prop)

end
end AffineFrobenius
open AffineFrobenius Finset Polynomial

/-- **Affine polynomial Frobenius congruences over composite moduli.**

Let $m,n\ge2$ be independent integers. The identity $(aX+b)^n=aX^n+b$ over the residues
modulo $m$ holds precisely when it holds in every prime-power component $p^e$ of $m$.
In each component a coefficient is either zero or a unit whose $(n-1)$st power is one.
Both coefficients may be nonzero together only when $e=1$ and $n$ is a power of $p$.
Thus the number of pairs is a product of local counts $1+2d$, with an additional $d^2$
in the exceptional case. Here $d=\gcd(n-1,(p-1)p^{e-1})$, except when $p=2$ and $e\ge3$,
when $d=\gcd(n-1,2)\gcd(n-1,2^{e-2})$.

Source: A. Granville, [It is easy to determine whether a given integer is prime](https://dms.umontreal.ca/~andrew/PDF/Bulletin04.pdf#page=10),
Bulletin of the American Mathematical Society 42 (2005), §2.8, Theorem 1, pp. 12–13.
Granville gives a polynomial primality criterion. The classification with two variable
coefficients and the count for independent modulus and exponent are derived here. -/
public theorem affine_polynomial_frobenius_congruences (m n : ℕ) (M : 2 ≤ m) (N : 2 ≤ n) :
    let e := m.factorization;
    let E := ZMod.equivPi m (by omega);
    let k := n - 1
    let d (p : ℕ) :=
      if p = 2 ∧ 3 ≤ e p then k.gcd 2 * k.gcd (2 ^ (e p - 2))
      else k.gcd ((p - 1) * p ^ (e p - 1))
    let ex (p : ℕ) := e p = 1 ∧ n = p ^ (Nat.log p n)
    (∀ a b : ZMod m,
        (C a * X + C b) ^ n = C a * X ^ n + C b ↔
          ∀ p : ↥m.primeFactors,
            (E a p) ^ n = E a p ∧ (E b p) ^ n = E b p ∧ (E a p = 0 ∨ E b p = 0 ∨ ex p.val)) ∧
      Nat.card { x : ZMod m × ZMod m // (C x.1 * X + C x.2) ^ n = C x.1 * X ^ n + C x.2 } =
        ∏ p : ↥m.primeFactors,
          (1 + 2 * d p.val +
            (if e p.val = 1 ∧ n = p.val ^ (Nat.log p.val n) then (d p.val) ^ 2 else 0)) :=
  by
  refine ⟨?_, total m n (by omega) N⟩; intro a b;
  apply (crtLaw m n (by omega) N (a, b)).trans; apply forall_congr'; intro p;
  apply localLaw (Nat.prime_of_mem_primeFactors p.prop) _ N;
  exact Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization] using p.prop)

end MetaMathlibExt
