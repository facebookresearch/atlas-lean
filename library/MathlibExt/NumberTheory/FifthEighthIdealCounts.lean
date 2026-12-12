/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.Data.Sym.NatCard
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CyclotomicCounts
open NumberField UniqueFactorizationMonoid
open scoped NumberField
private abbrev Above (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  ↥((Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K))
private abbrev Fiber (K : Type*) [Field K] [NumberField K] (p k : ℕ) :=
  {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k}
variable {K : Type*} [Field K] [NumberField K] {p k : ℕ}
private lemma factorOver (hp : p.Prime) (I : Fiber K p k) {q : Ideal (𝓞 K)}
    (hq : q ∈ normalizedFactors I.val) : q ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) := by
  have h0 : I.val ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by
    rw [I.property]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨hprime, hle⟩ := (Ideal.mem_normalizedFactors_iff h0).mp hq
  refine ⟨hprime, (Ideal.liesOver_span_iff hprime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr ?_⟩
  have hm := hle (Ideal.absNorm_mem I.val)
  rw [I.property, Nat.cast_pow] at hm
  simpa using hprime.mem_of_pow_mem _ hm
private noncomputable def fs (hp : p.Prime) (I : Fiber K p k) : Multiset (Above K p) :=
  (normalizedFactors I.val).pmap Subtype.mk (fun _ h => factorOver hp I h)
private lemma fs_val (hp : p.Prime) (I : Fiber K p k) :
    (fs hp I).map Subtype.val = normalizedFactors I.val := by
      simp [fs, Multiset.map_pmap, Multiset.pmap_eq_map]
private lemma prodNorm (f : ℕ) (h : ∀ q : Above K p, Ideal.absNorm q.val = p ^ f)
    (s : Multiset (Above K p)) : Ideal.absNorm ((s.map Subtype.val).prod) = p ^ (f * s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih => rw [Multiset.map_cons, Multiset.prod_cons, map_mul, h, ih, Multiset.card_cons,
                         Nat.mul_succ, pow_add, mul_comm]
private lemma fsCard (hp : p.Prime) (f : ℕ) (h : ∀ q : Above K p, Ideal.absNorm q.val = p ^ f)
    (I : Fiber K p k) : f * (fs hp I).card = k := by
  have h0 : I.val ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by
    rw [I.property]; exact pow_ne_zero _ hp.ne_zero)
  apply Nat.pow_right_injective hp.one_lt
  change p ^ (f * (fs hp I).card) = p ^ k
  rw [←prodNorm f h (fs hp I), fs_val, Ideal.prod_normalizedFactors_eq_self h0, I.property]
private lemma count_of_norms (hp : p.Prime) {f : ℕ} (hf : f ≠ 0)
    (h : ∀ q : Above K p, Ideal.absNorm q.val = p ^ f) :
    Nat.card (Fiber K p k) = if f ∣ k then (Nat.card (Above K p) + k / f - 1).choose (k /
        f) else 0 := by
  classical
  split_ifs with d
  · have ek : f * (k / f) = k := Nat.mul_div_cancel' d
    let eqv : Sym (Above K p) (k / f) ≃ Fiber K p k := {
      toFun := fun s => ⟨(s.val.map Subtype.val).prod, by rw [prodNorm f h, s.property, ek]⟩
      invFun := fun I => ⟨fs hp I, by
        exact (Nat.mul_left_cancel hf.bot_lt ((fsCard hp f h I).trans ek.symm))⟩
      right_inv := fun I => Subtype.ext (by
        change ((fs hp I).map Subtype.val).prod = I.val
        rw [fs_val, Ideal.prod_normalizedFactors_eq_self]
        exact Ideal.absNorm_eq_zero_iff.not.mp (by rw [I.property]; exact pow_ne_zero _ hp.ne_zero))
      left_inv := fun s => by
        apply Subtype.ext; apply Multiset.map_injective Subtype.val_injective
        rw [fs_val]; apply normalizedFactors_prod_of_prime
        intro q hq; obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hq
        apply Ideal.prime_of_isPrime
        · intro he
          have e := h u
          rw [he, Ideal.absNorm_bot] at e
          exact pow_ne_zero _ hp.ne_zero e.symm
        · exact u.property.1 }
    exact (Nat.card_congr eqv.symm).trans (Sym.natCard_sym_eq_choose _ _)
  · have empty : IsEmpty (Fiber K p k) := ⟨fun I => d ⟨_, (fsCard hp f h I).symm⟩⟩
    simp

private def num (g f k : ℕ) := if f ∣ k then (g + k / f - 1).choose (k / f) else 0
private lemma good (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ K] (hp : p.Prime)
    (hm : ¬p ∣ m) {f : ℕ} (ho : orderOf (p : ZMod m) = f) (hf : 0 < f) :
    Nat.card (Fiber K p k) = num (m.totient / f) f k := by
  let primeP : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let gal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 K) (K ≃ₐ[ℚ] K)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hm,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hm, ho, one_mul,
    IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank m K] at h
  have gc : Nat.card (Above K p) = m.totient / f := by
    change (P.primesOver (𝓞 K)).ncard = _; rw [←h, Nat.mul_div_cancel _ hf]
  rw [count_of_norms hp hf.ne', gc]
  · rfl
  intro q
  let primeQ : q.val.IsPrime := q.property.1
  let liesQ : q.val.LiesOver P := q.property.2
  rw [←Ideal.pow_inertiaDeg p q.val, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K
      q.val hm, ho]
private lemma bad (hp : p.Prime) (j : ℕ) [IsCyclotomicExtension {p ^ (j + 1)} ℚ K] :
    Nat.card (Fiber K p k) = num 1 1 k := by
  let primeP : Fact p.Prime := ⟨hp⟩
  have gc : Nat.card (Above K p) = 1 :=
      IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow p j K
  rw [count_of_norms hp (by decide : 1 ≠ 0), gc]
  · rfl
  intro q; let primeQ : q.val.IsPrime := q.property.1
  let liesQ : q.val.LiesOver (Ideal.span {(p : ℤ)}) := q.property.2
  rw [←Ideal.pow_inertiaDeg p q.val, IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime_pow p
      j K q.val]
private def freq (m p : ℕ) := if p%m = 1 then 1 else if m = 8 ∨ p%m = 4 then 2 else 4
private def cnt (m p k : ℕ) := if p ∣ m then 1 else num (4 / freq m p) (freq m p) k
private lemma orderCalc {m p : ℕ} (hm : m = 5 ∨ m = 8) (hp : p.Coprime m) :
    orderOf (p : ZMod m) = freq m p := by
  have mn : NeZero m := ⟨by rcases hm with rfl|rfl <;> decide⟩
  have aux (z : ZMod m) (hz : z.val.Coprime m) : z ^ freq m z.val = 1 ∧
      ∀ i : Fin 5, 0 < i.val → i.val < freq m z.val → z ^ i.val ≠ 1 := by
    rcases hm with rfl | rfl
    all_goals fin_cases z <;> revert hz <;> decide +kernel
  have hcop : (p%m).Coprime m := by
    change (p%m).gcd m = 1; rw [←Nat.gcd_rec, Nat.gcd_comm]; exact hp
  have eq := aux (p : ZMod m) (by rwa [ZMod.val_natCast])
  have red : freq m (p : ZMod m).val = freq m p := by simp [freq, ZMod.val_natCast]
  rw [red] at eq
  apply (orderOf_eq_iff (by unfold freq; split_ifs <;> decide)).mpr
  refine ⟨eq.1, fun i hi hp' => ?_⟩
  exact eq.2 ⟨i, by unfold freq at hi; split_ifs at hi <;> omega⟩ hp' hi
private lemma counts {m : ℕ} (hm : m = 5 ∨ m = 8) [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (hp : p.Prime) : Nat.card (Fiber K p k) = cnt m p k := by
  unfold cnt; split_ifs with d
  · rcases hm with rfl | rfl
    · have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d
      subst p; simpa [num] using (bad (K := K) (k := k) (by decide : Nat.Prime 5) 0)
    · have dp : p ∣ 2 ^ 3 := d
      have ep : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow dp)
      subst p; simpa [num] using (bad (K := K) (k := k) (by decide : Nat.Prime 2) 2)
  · have deg4 : m.totient = 4 := by rcases hm with rfl|rfl <;> decide
    rw [←deg4]
    exact good m hp d (orderCalc hm (hp.coprime_iff_not_dvd.mpr d)) (by
      unfold freq; split_ifs <;> decide)

private def same (r : ℕ) := r = 1 ∨ r = 19 ∨ r = 29 ∨ r = 39
private def late (r : ℕ) := r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 23 ∨ r = 27 ∨ r = 37
private instance decSame (r : ℕ) : Decidable (same r) := by unfold same; infer_instance
private instance decLate (r : ℕ) : Decidable (late r) := by unfold late; infer_instance
private lemma compare (p : ℕ) (hp : p.Prime) :
    ((∀ k, cnt 5 p k = cnt 8 p k) ↔ same (p%40)) ∧
    (late (p%40) → cnt 5 p 1 = cnt 8 p 1 ∧ cnt 5 p 2 = 0 ∧ cnt 8 p 2 = 2) ∧
    (¬same (p%40) → ¬late (p%40) → cnt 5 p 1 ≠ cnt 8 p 1) := by
  by_cases ex : p = 2 ∨ p = 5
  · have diff : cnt 5 p 1 ≠ cnt 8 p 1 := by rcases ex with rfl|rfl <;> decide
    have hs : ¬same (p%40) := by rcases ex with rfl|rfl <;> decide
    have hl : ¬late (p%40) := by rcases ex with rfl|rfl <;> decide
    exact ⟨⟨fun h => (diff (h 1)).elim, fun h => (hs h).elim⟩, fun h => (hl h).elim, fun _
        _ => diff⟩
  have h5 : ¬p ∣ 5 := fun d => ex (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d))
  have h8 : ¬p ∣ 8 := fun d => ex (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from d))))
  let r : Fin 40 := ⟨p%40, Nat.mod_lt _ (by decide)⟩
  have cop2 : p%2 ≠ 0 := fun h => ex (Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide)
      hp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have cop5 : p%5 ≠ 0 := fun h => ex (Or.inr ((Nat.prime_dvd_prime_iff_eq (by decide)
      hp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have aux := (by decide +kernel : ∀ r : Fin 40, r.val%2 ≠ 0 → r.val%5 ≠ 0 →
    (same r.val → freq 5 r.val = freq 8 r.val) ∧
    (late r.val → freq 5 r.val = 4 ∧ freq 8 r.val = 2) ∧
    (¬same r.val → ¬late r.val → num (4 / freq 5 r.val) (freq 5 r.val) 1 ≠ num (4 / freq 8
        r.val) (freq 8 r.val) 1)) r
    (by dsimp [r]; omega) (by dsimp [r]; omega)
  have eq5 : freq 5 p = freq 5 r.val := by
    unfold freq; dsimp [r]
    rw [show p%40%5 = p%5 by omega]
  have eq8 : freq 8 p = freq 8 r.val := by
    unfold freq; dsimp [r]
    rw [show p%40%8 = p%8 by omega]
  simp only [cnt, ite_eq_right h5, ite_eq_right h8, eq5, eq8]
  constructor
  · constructor
    · intro h; by_contra hn; by_cases hl : late r.val
      · obtain ⟨a, b⟩ := aux.2.1 hl
        have e := h 2
        rw [a, b] at e
        exact (by decide : num (4 / 4) 4 2 ≠ num (4 / 2) 2 2) e
      · exact aux.2.2 hn hl (h 1)
    · intro hs k; rw [aux.1 hs]
  · refine ⟨fun h => ?_, aux.2.2⟩; obtain ⟨a, b⟩ := aux.2.1 h; rw [a, b]; decide
end CyclotomicCounts
open CyclotomicCounts NumberField
open scoped NumberField

/-- **When the fifth and eighth cyclotomic fields have the same ideal counts.**
The numbers of integral ideals of norm $p^k$ in the fifth and eighth cyclotomic fields agree
for every $k$ precisely when $p$ is $1,19,29,39$ modulo forty. For $3,7,13,23,27,37$
modulo forty the counts first differ at $p^2$: zero in the fifth field and two in the eighth.
For every other prime outside the agreement classes, including two and five, they differ at $p$.
In each field the ramified prime has one ideal of each prime-power norm. For the remaining
primes, let $f$ be the multiplicative order of $p$ modulo the conductor and $g=4/f$.
There are no ideals of norm $p^k$ unless $f$ divides $k$; otherwise the count is
$\binom{g+k/f-1}{k/f}$.

Source: derived from the two zeta factorizations in Paul Garrett, *Number theory notes 2011–12*,
examples 3.13–3.16, pp. 20–22,
<https://www-users.cse.umn.edu/~garrett/m/number_theory/Notes_2011-12.pdf#page=20>. -/
public theorem prime_power_ideal_counts_in_the_fifth_and_eighth_cyclotomic_fields
    (p : ℕ) (hp : p.Prime) :
    let count (m k : ℕ) := Nat.card {I : Ideal (𝓞 (CyclotomicField m ℚ)) // Ideal.absNorm I = p ^ k}
    let same := p%40 = 1 ∨ p%40 = 19 ∨ p%40 = 29 ∨ p%40 = 39
    let late := p%40 = 3 ∨ p%40 = 7 ∨ p%40 = 13 ∨ p%40 = 23 ∨ p%40 = 27 ∨ p%40 = 37
    (∀ m : ℕ, (m = 5 ∨ m = 8) → ∀ k : ℕ, count m k = if p ∣ m then 1 else
      let f := orderOf (p : ZMod m)
      if f ∣ k then (4 / f + k / f - 1).choose (k / f) else 0) ∧
    ((∀ k, count 5 k = count 8 k) ↔ same) ∧
    (late → count 5 1 = count 8 1 ∧ count 5 2 = 0 ∧ count 8 2 = 2) ∧
    (¬same → ¬late → count 5 1 ≠ count 8 1) := by
  intro count same late
  have formula (m : ℕ) (hm : m = 5 ∨ m = 8) (k : ℕ) : count m k = cnt m p k := by
    let nonzero : NeZero m := ⟨by rcases hm with rfl|rfl <;> decide⟩
    let ratAlg : Algebra ℚ (CyclotomicField m ℚ) := CyclotomicField.algebra m ℚ
    let cyc : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
        CyclotomicField.isCyclotomicExtension _ _
    exact @counts (CyclotomicField m ℚ) _ _ p k m hm nonzero (by
      convert cyc; exact Subsingleton.elim _ _) hp
  constructor
  · intro m hm k; rw [formula m hm k]; unfold cnt num; by_cases d : p ∣ m
    · simp only [d, ite_true]
    · simp only [d, ite_false, orderCalc hm (hp.coprime_iff_not_dvd.mpr d)]
  · simp only [formula 5 (Or.inl rfl), formula 8 (Or.inr rfl)]; exact compare p hp
end MetaMathlibExt
