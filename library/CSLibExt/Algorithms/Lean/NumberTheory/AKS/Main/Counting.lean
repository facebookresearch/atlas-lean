/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Main.Introspective
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The two counting bounds of the AKS proof

Let $\zeta$ be a primitive $r$-th root of unity in a field $F$ containing
$\mathbb{Z}/p\mathbb{Z}$, and consider the values at $\zeta$ of the products of distinct linear
polynomials $X - b$, $b \in B$, for a set $B$ of introspective linear factors.

* Lower bound (Agrawal, Kayal and Saxena, Lemma 4.7): if the introspective exponents take at
  least $t$ residues modulo $r$, two polynomials of degree less than $t$ with the same value at
  $\zeta$ are equal, so when $|B| < t$ the $2^{|B|}$ products over the subsets of $B$ take
  $2^{|B|}$ distinct values.
* Upper bound (Lemma 4.8): if two distinct introspective exponents $m_1 \ne m_2$ are congruent
  modulo $r$, every such value is a root of $Y^{m_1} - Y^{m_2}$, so there are at most
  $\max(m_1, m_2)$ of them.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Lemmas 4.7 and 4.8.
-/

public section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- **Polynomials of small degree are determined by their value at `ζ`.** Let $\zeta$ be a
primitive $r$-th root of unity and let every $u$ in a finite set $T$ of residues $u < r$ be the
residue modulo $r$ of an exponent $m$ with property `good`. If every `good` exponent is
introspective for $f$ and for $g$, both of degree less than $|T|$, and $f(\zeta) = g(\zeta)$, then
$f = g$: the difference vanishes at the $|T|$ distinct powers $\zeta^u$ (Agrawal, Kayal and Saxena,
Lemma 4.7). -/
theorem introspective_eq_of_aeval_eq {ζ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (good : ℕ → Prop) (T : Finset ℕ) (hT : ∀ u ∈ T, u < r ∧ ∃ m, good m ∧ m % r = u)
    {f g : (ZMod p)[X]} (hf : ∀ m, good m → Introspective F r m f)
    (hg : ∀ m, good m → Introspective F r m g) (hdf : f.natDegree < T.card)
    (hdg : g.natDegree < T.card) (heq : aeval ζ f = aeval ζ g) : f = g := by
  classical
  set Q : F[X] := (f - g).map (algebraMap (ZMod p) F) with hQ
  by_cases hQ0 : Q = 0
  · have : f - g = 0 := by
      apply map_injective (algebraMap (ZMod p) F) (algebraMap (ZMod p) F).injective
      rw [← hQ, hQ0, Polynomial.map_zero]
    exact sub_eq_zero.mp this
  exfalso
  have hsub : (T.image (fun u => ζ ^ u)).val ⊆ Q.roots := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨-, m, hm, hmu⟩ := hT u hu
    rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, map_sub, ← hmu,
      ← pow_eq_pow_mod m hζ.pow_eq_one, ← hf m hm ζ hζ.pow_eq_one, ← hg m hm ζ hζ.pow_eq_one,
      heq, sub_self]
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injOn] at hcard
  · have h1 : Q.natDegree ≤ (f - g).natDegree := natDegree_map_le
    have h2 := natDegree_sub_le f g
    omega
  · intro u hu v hv huv
    exact hζ.pow_inj (hT u hu).1 (hT v hv).1 huv

/-- **Few values when two introspective exponents collide modulo `r`.** If $\zeta^r = 1$ and
$m_1 \ne m_2$ are congruent modulo $r$ and introspective for every $f_i$, $i \in I$, then the
values $f_i(\zeta)$ are roots of $Y^{m_1} - Y^{m_2}$, so there are at most $\max(m_1, m_2)$ of
them (Agrawal, Kayal and Saxena, Lemma 4.8). -/
theorem card_image_aeval_le_of_modEq [DecidableEq F] {ζ : F} {r m₁ m₂ : ℕ} (hζ : ζ ^ r = 1)
    (hne : m₁ ≠ m₂) (hmod : m₁ % r = m₂ % r) {ι : Type*} (I : Finset ι)
    (f : ι → (ZMod p)[X]) (h₁ : ∀ i ∈ I, Introspective F r m₁ (f i))
    (h₂ : ∀ i ∈ I, Introspective F r m₂ (f i)) :
    (I.image fun i => aeval ζ (f i)).card ≤ max m₁ m₂ := by
  set Q : F[X] := X ^ m₁ - X ^ m₂ with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ, sub_ne_zero]
    intro h
    have := congrArg natDegree h
    simp only [natDegree_X_pow] at this
    exact hne this
  have hsub : (I.image fun i => aeval ζ (f i)).val ⊆ Q.roots := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_roots hQ0, IsRoot, hQ, eval_sub, eval_pow, eval_X, eval_pow, eval_X,
      h₁ i hi ζ hζ, h₂ i hi ζ hζ, pow_eq_pow_mod m₁ hζ, hmod, ← pow_eq_pow_mod m₂ hζ, sub_self]
  refine (card_le_degree_of_subset_roots hsub).trans ?_
  refine (natDegree_sub_le _ _).trans ?_
  exact max_le_max (natDegree_X_pow_le _) (natDegree_X_pow_le _)

/-- **Many values of products of linear factors.** Under the hypotheses of
`introspective_eq_of_aeval_eq`, if every `good` exponent is introspective for each $X - b$ with
$b \in B$ and $|B| < |T|$, then the products $\prod_{b \in S} (X - b)$ over the subsets
$S \subseteq B$ take $2^{|B|}$ distinct values at $\zeta$ (Agrawal, Kayal and Saxena,
Lemma 4.7). -/
theorem card_image_aeval_prod_X_sub_C [DecidableEq F] {ζ : F} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (good : ℕ → Prop) (T : Finset ℕ) (hT : ∀ u ∈ T, u < r ∧ ∃ m, good m ∧ m % r = u)
    (B : Finset (ZMod p)) (hB : ∀ b ∈ B, ∀ m, good m → Introspective F r m (X - C b))
    (hBT : B.card < T.card) :
    (B.powerset.image fun S => aeval ζ (∏ b ∈ S, (X - C b))).card = 2 ^ B.card := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_powerset]
  intro S hS S' hS' h
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
    Finset.coe_subset] at hS hS'
  have hdeg : ∀ U ⊆ B, (∏ b ∈ U, (X - C b)).natDegree < T.card := by
    intro U hU
    rw [natDegree_finsetProd_X_sub_C_eq_card U fun a => a]
    exact (Finset.card_le_card hU).trans_lt hBT
  have hint : ∀ U ⊆ B, ∀ m, good m → Introspective F r m (∏ b ∈ U, (X - C b)) :=
    fun U hU m hm => introspective_prod U _ fun b hb => hB b (hU hb) m hm
  have hpoly := introspective_eq_of_aeval_eq hζ good T hT (hint S hS) (hint S' hS')
    (hdeg S hS) (hdeg S' hS') h
  have := congrArg roots hpoly
  rw [roots_prod_X_sub_C, roots_prod_X_sub_C] at this
  exact Finset.val_inj.mp this

/-- **Distinct exponents of the form `q ^ i * p ^ j`.** If $q \ge 1$ and $q p$ is not a power of
the prime $p$, then $q^i p^j = q^{i'} p^{j'}$ forces $i = i'$ and $j = j'$ (Agrawal, Kayal and
Saxena, Lemma 4.8, with $q = n / p$). -/
theorem eq_of_pow_mul_pow_eq {q p i j i' j' : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hnot : ¬ ∃ k, q * p = p ^ k) (h : q ^ i * p ^ j = q ^ i' * p ^ j') : i = i' ∧ j = j' := by
  wlog hii : i ≤ i' generalizing i j i' j'
  · obtain ⟨h1, h2⟩ := this h.symm (by omega)
    exact ⟨h1.symm, h2.symm⟩
  rcases hii.eq_or_lt with rfl | hlt
  · refine ⟨rfl, Nat.pow_right_injective hp.two_le ?_⟩
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) hq) h
  · exfalso
    obtain ⟨e, he⟩ : ∃ e, i' = i + (e + 1) := ⟨i' - i - 1, by omega⟩
    rw [he, pow_add, mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) hq) h
    have hdvd : q ∣ p ^ j := by
      rw [h', pow_succ]
      exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact hnot ⟨k + 1, by rw [pow_succ]⟩

end Cslib.Algorithms.Lean.AKS
