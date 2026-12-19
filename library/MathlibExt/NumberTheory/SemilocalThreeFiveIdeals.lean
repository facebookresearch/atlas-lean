/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# Ideals of the semilocal integers at three and five

## References

* A. Sutherland, *18.785 Number Theory I*, Fall 2025, Lecture 3, Example 3.20.
-/

namespace Int

/-- **Denominators away from three and five.**
The multiplicative set of integers whose absolute values are coprime to both $3$ and $5$.
Localizing the integers at this set allows precisely the reduced fractions with denominators
prime to $15$.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 3](https://math.mit.edu/classes/18.785/2025/LectureNotes3.pdf), Fall 2025, Example 3.20, p. 6. -/
public def threeFiveDenominators : Submonoid ℤ where
  carrier := {x | Nat.Coprime 3 x.natAbs ∧ Nat.Coprime 5 x.natAbs}
  one_mem' := by decide
  mul_mem' := fun {x y} hx hy => by
    change _ ∧ _ at hx hy ⊢; rw [natAbs_mul]; exact ⟨hx.1.mul_right hy.1,hx.2.mul_right hy.2⟩

private abbrev S := Localization threeFiveDenominators
private def N (a b : ℕ) := 3^a*5^b
private noncomputable def I (a b : ℕ) : Ideal S := Ideal.span {((N a b : ℕ) : S)}
private noncomputable def ZI (a b : ℕ) : Ideal ℤ := Ideal.span {((N a b : ℕ) : ℤ)}

private lemma mapped (a b : ℕ) : (ZI a b).map (algebraMap ℤ S)=I a b := by
  simp [ZI,I,Ideal.map_span,Set.image_singleton]

private lemma contract (a b : ℕ) : (I a b).under ℤ=ZI a b := by
  apply le_antisymm _ (mapped a b ▸ Ideal.le_comap_map)
  intro x hx; change algebraMap ℤ S x ∈ I a b at hx
  rw [←mapped,IsLocalization.algebraMap_mem_map_algebraMap_iff threeFiveDenominators] at hx
  obtain ⟨m,hm,hd⟩ := hx
  change Nat.Coprime 3 m.natAbs ∧ Nat.Coprime 5 m.natAbs at hm
  have hcop : (N a b).Coprime m.natAbs := (hm.1.pow_left a).mul_left (hm.2.pow_left b)
  change _ ∈ Ideal.span {_} at hd ⊢; rw [Ideal.mem_span_singleton,Int.natCast_dvd] at hd ⊢
  rw [Int.natAbs_mul] at hd; exact hcop.dvd_mul_left.mp hd

private lemma ord (a b c d : ℕ) : I a b ≤ I c d ↔ c ≤ a ∧ d ≤ b := by
  rw [← IsLocalization.under_le_under_iff threeFiveDenominators S,contract,contract]
  change Ideal.span {_} ≤ Ideal.span {_} ↔ _
  rw [Ideal.span_singleton_le_span_singleton,Int.natCast_dvd_natCast]
  constructor
  · intro h
    have u := dvd_trans (dvd_mul_right (3^c) (5^d)) h
    have v := dvd_trans (dvd_mul_left (5^d) (3^c)) h
    have p : (3^c).Coprime (5^b) := ((by decide : Nat.Coprime 3 5).pow_left c).pow_right b
    have q : (5^d).Coprime (3^a) := ((by decide : Nat.Coprime 5 3).pow_left d).pow_right a
    exact ⟨(Nat.pow_dvd_pow_iff_le_right (by decide)).mp (p.dvd_mul_right.mp u),
      (Nat.pow_dvd_pow_iff_le_right (by decide)).mp (q.dvd_mul_left.mp v)⟩
  · rintro ⟨hc,hd⟩; exact Nat.mul_dvd_mul (pow_dvd_pow _ hc) (pow_dvd_pow _ hd)

private lemma nf_nat : ∀ n : ℕ, n ≠ 0 → ∃ a b m, n=N a b*m ∧ (m : ℤ) ∈ threeFiveDenominators := by
  apply induction_on_primes
  · simp
  · exact fun _ => ⟨0,0,1,rfl,threeFiveDenominators.one_mem⟩
  · intro p n hp ih hne; obtain ⟨a,b,m,eqn,hm⟩ := ih (right_ne_zero_of_mul hne)
    by_cases h3 : p=3
    · subst p; exact ⟨a+1,b,m,by rw [eqn]; simp [N,pow_succ]; ring,hm⟩
    by_cases h5 : p=5
    · subst p; exact ⟨a,b+1,m,by rw [eqn]; simp [N,pow_succ]; ring,hm⟩
    have hpm : (p : ℤ) ∈ threeFiveDenominators := by
      change Nat.Coprime 3 p ∧ Nat.Coprime 5 p
      exact ⟨Nat.prime_three.coprime_iff_not_dvd.mpr (fun e => h3 ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_three hp).mp e).symm), Nat.prime_five.coprime_iff_not_dvd.mpr (fun e => h5
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp e).symm)⟩
    refine ⟨a,b,p*m,by rw [eqn]; ring,?_⟩
    rw [Nat.cast_mul]; exact threeFiveDenominators.mul_mem hpm hm

private lemma form (J : Ideal S) (hJ : J ≠ ⊥) : ∃ a b, J = I a b := by
  let K := J.under ℤ
  let z := Submodule.IsPrincipal.generator K
  have en : Ideal.span {((z.natAbs : ℕ) : ℤ)}=K :=
    (Int.span_natAbs z).trans (Ideal.span_singleton_generator K)
  have em : Ideal.span {((z.natAbs : ℕ) : S)}=J := by
    have hh := congrArg (Ideal.map (algebraMap ℤ S)) en
    simpa only [Ideal.map_span,Set.image_singleton,map_natCast,K,
      IsLocalization.map_under threeFiveDenominators S] using hh
  have hn : z.natAbs ≠ 0 := by intro h; rw [h] at em; simp at em; exact hJ em.symm
  obtain ⟨a,b,m,hn,hm⟩ := nf_nat z.natAbs hn
  have hu := IsLocalization.map_units S (⟨(m : ℤ),hm⟩ : threeFiveDenominators)
  change IsUnit (algebraMap ℤ S (m : ℤ)) at hu; rw [map_natCast] at hu
  refine ⟨a,b,?_⟩; rw [←em,hn,Nat.cast_mul,Ideal.span_singleton_mul_right_unit hu]; rfl

private lemma top_eq : I 0 0 = ⊤ := by simp [I,N]
private lemma nonzero_form (a b : ℕ) : I a b ≠ ⊥ := by
  have hM : threeFiveDenominators ≤ nonZeroDivisors ℤ := by
    intro x hx; apply mem_nonZeroDivisors_of_ne_zero; intro h; subst x
    exact (by decide : ¬Nat.Coprime 3 0) hx.1
  intro h; have hg := Ideal.span_singleton_eq_bot.mp h
  have hh := (IsLocalization.to_map_eq_zero_iff (S := S) hM (x := (N a b : ℤ))).mp
    (by simpa using hg)
  have : N a b ≠ 0 := by unfold N; positivity
  exact this (by exact_mod_cast hh)

/-- **Unique ideal exponents and the two maximal ideals at three and five.**
Let $R$ be the localization of $\mathbb Z$ at integers prime to $15$. Every nonzero integral
ideal of $R$, including $R$ itself, is generated by $3^a5^b$ for a unique ordered pair
$(a,b)$ of natural numbers. The only maximal ideals of $R$ are $(3)$ and $(5)$.

Source: A. Sutherland, [*18.785 Number Theory I*, Lecture 3](https://math.mit.edu/classes/18.785/2025/LectureNotes3.pdf), Fall 2025, Example 3.20 and Corollary 3.21, p. 6. The explicit unique-exponent classification is derived here. -/
public theorem semilocal_three_five_ideal_normal_form
    (J : Ideal (Localization threeFiveDenominators)) :
    (J ≠ ⊥ → ∃! ab : ℕ × ℕ,
      J = Ideal.span {(3 : Localization threeFiveDenominators)^ab.1 * 5^ab.2}) ∧
    (J.IsMaximal ↔ J = Ideal.span {3} ∨ J = Ideal.span {5}) := by
  have castI (a b : ℕ) : I a b = Ideal.span {(3 : S)^a * 5^b} := by simp [I,N]
  have c3 : I 1 0 = Ideal.span {3} := by rw [castI]; simp
  have c5 : I 0 1 = Ideal.span {5} := by rw [castI]; simp
  have ordTop (a b : ℕ) : I a b = ⊤ ↔ a=0 ∧ b=0 := by
    rw [←top_le_iff,←top_eq,ord]; omega
  constructor
  · intro hn; obtain ⟨a,b,he⟩ := form J hn
    refine ⟨(a,b),he.trans (castI a b),?_⟩
    rintro ⟨c,d⟩ h; rw [←castI,he] at h
    have := (ord a b c d).mp h.le; have := (ord c d a b).mp h.ge; congr 1 <;> omega
  · rw [←c3,←c5,Ideal.isMaximal_def]
    constructor
    · intro hm
      have pick {K : Ideal S} (hk : K ≠ ⊤) (hj : J ≤ K) : J=K := by
        by_contra e; exact hk (hm.2 K (lt_of_le_of_ne hj e))
      have h3 : I 1 0 ≠ ⊤ := by simp [ordTop]
      have h5 : I 0 1 ≠ ⊤ := by simp [ordTop]
      by_cases hz : J=⊥
      · exact Or.inl (pick h3 (hz ▸ bot_le))
      obtain ⟨a,b,he⟩ := form J hz
      by_cases ha : a=0
      · right; apply pick h5; rw [he,ord]; have := hm.1
        rw [he,ne_eq,ordTop] at this; omega
      · left; apply pick h3; rw [he,ord]; omega
    · rintro (he|he) <;> subst J
      all_goals
        constructor
        · simp [ordTop]
        · intro K hK; obtain ⟨a,b,he⟩ := form K (fun hb => by
                        rw [hb] at hK; exact not_lt_bot hK)
          subst K; have hl := hK.le; rw [ord] at hl; rw [ordTop]
          by_contra! h
          apply hK.not_ge; rw [ord]; omega

end Int
