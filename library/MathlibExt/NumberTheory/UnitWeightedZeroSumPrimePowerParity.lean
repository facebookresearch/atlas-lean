/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Unit-weighted zero sums from valuation parity

For `r ≥ 1`, take a sequence of length `2 ^ r + r - 1` modulo `2 ^ r` that is
unit-equivalent to a profile with one copy of each `2 ^ i` for `i < r - 1`, an odd number
of copies of `2 ^ (r - 1)`, and zeros elsewhere. No subsequence of length `2 ^ r` has a
unit-weighted sum of zero: a retained lower power of two has a unique least exponent;
if all lower powers are omitted, every top-power entry must be retained.

## References

- Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants of `ℤ_n`*,
  INTEGERS 24 (2024), Article A38, pp. 1–16, Lemma 3.5. Remark 6.2 (p. 9) and Theorem 6.4 (p. 10).
- Simon Griffiths, *The Erdős–Ginzburg–Ziv theorem with units*, Discrete Mathematics 308 (2008),
  pp. 5473–5484, Lemma 2.4 and the remark following it.
-/

namespace MetaMathlibExt

-- Match up the units; each pair cancels using the other member as a weight, with opposite signs.
private theorem exists_unit_weights_of_even_card {ι R : Type*} [Fintype ι] [CommRing R]
    (u : ι → R) (hu : ∀ i, IsUnit (u i)) (h : Even (Fintype.card ι)) :
    ∃ a : ι → R, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * u i = 0 := by
  classical
  obtain ⟨m, hm⟩ := h
  let e : ι ≃ Fin 2 × Fin m := Fintype.equivOfCardEq (by simpa [two_mul] using hm)
  let b (ij : Fin 2 × Fin m) : R :=
    if ij.1 = 0 then u (e.symm (1, ij.2)) else -u (e.symm (0, ij.2))
  refine ⟨b ∘ e, fun i => ?_, ?_⟩
  · dsimp [b, Function.comp]
    split
    · exact hu _
    · exact (hu _).neg
  calc
    _ = ∑ ij : Fin 2 × Fin m, b ij * u (e.symm ij) := by
      apply Fintype.sum_equiv e
      intro i
      simp [Function.comp]
    _ = 0 := by
      rw [Fintype.sum_prod_type_right]
      simp [Fin.sum_univ_two, b, mul_comm]

/-- **Griffiths' criterion for unit-weighted zero sums modulo a prime power.** Let $p$ be a prime,
let $r$ and $k$ be natural numbers, put $n = p^r$, and let
$x_1, \dots, x_k \in \mathbb{Z}/n\mathbb{Z}$. Suppose that for each $i \in [1, r]$ the set
$X_i = \{j : x_j \not\equiv 0 \pmod{p^i}\}$ has an even number of elements. Then there are units
$a_1, \dots, a_k$ of $\mathbb{Z}/n\mathbb{Z}$ with $a_1 x_1 + \dots + a_k x_k = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Lemma 3.5 (`integers-2024-A38-lem-3-5`). -/
public theorem unitWeightedZeroSum_of_even_nonDivisible {p r k : ℕ} (hp : p.Prime)
    (x : Fin k → ZMod (p ^ r))
    (h : ∀ i ∈ Finset.Icc 1 r, Even (Finset.univ.filter fun j => ¬ p ^ i ∣ (x j).val).card) :
    ∃ a : Fin k → ZMod (p ^ r), (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0 := by
  classical
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hlt (j : Fin k) (hj : x j ≠ 0) : multiplicity p (x j).val < r := by
    have hn : (x j).val ≠ 0 := (ZMod.val_eq_zero _).not.mpr hj
    exact lt_of_not_ge fun hr => (x j).val_lt.not_ge <|
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn).2 hr)
  -- Give the zero entries valuation `r`; every other entry has strictly smaller valuation.
  let v (j : Fin k) : Fin (r + 1) :=
    ⟨if x j = 0 then r else multiplicity p (x j).val, by
      split_ifs with hj
      · exact Nat.lt_succ_self r
      · exact (hlt j hj).trans (Nat.lt_succ_self r)⟩
  have hv (j : Fin k) (hj : x j ≠ 0) : (v j : ℕ) = multiplicity p (x j).val := ite_eq_right hj
  have hbelow (i : ℕ) (hi : i ≤ r) (j : Fin k) :
      ((v j : ℕ) < i) ↔ ¬ p ^ i ∣ (x j).val := by
    by_cases hj : x j = 0
    · simp [v, hj, Nat.not_lt.mpr hi]
    · rw [hv j hj, Nat.pow_dvd_iff_le_multiplicity hp.ne_one ((ZMod.val_eq_zero _).not.mpr hj),
        not_le]
  let below (i : ℕ) := Finset.univ.filter fun j : Fin k => (v j : ℕ) < i
  have heven (i : ℕ) (hi : i ≤ r) : Even (below i).card := by
    cases i with
    | zero => simp [below]
    | succ i =>
      simpa only [below, hbelow (i + 1) hi] using
        h (i + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩)
  have hfiber (i : Fin (r + 1)) (hi : (i : ℕ) < r) : Even (Fintype.card {j // v j = i}) := by
    have hsub : below i ⊆ below ((i : ℕ) + 1) := by
      intro j hj
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have heq : (Finset.univ.filter fun j => v j = i) = below ((i : ℕ) + 1) \ below i := by
      ext j
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Fin.ext_iff]
      omega
    rw [Fintype.card_subtype, heq, Finset.card_sdiff_of_subset hsub]
    exact (Nat.even_sub (Finset.card_le_card hsub)).2
      (iff_of_true (heven _ hi) (heven _ hi.le))
  have hweights (i : Fin (r + 1)) :
      ∃ a : {j // v j = i} → ZMod (p ^ r), (∀ j, IsUnit (a j)) ∧ ∑ j, a j * x j = 0 := by
    by_cases hi : (i : ℕ) < r
    · have hnz (j : {j // v j = i}) : x j ≠ 0 := by
        intro hz
        have hvi : (v j : ℕ) = (i : ℕ) := congrArg Fin.val j.property
        have : (i : ℕ) = r := hvi.symm.trans (ite_eq_left hz)
        omega
      let u (j : {j // v j = i}) := (x j).val / p ^ (i : ℕ)
      have hm (j : {j // v j = i}) : multiplicity p (x j).val = (i : ℕ) :=
        (hv j (hnz j)).symm.trans (congrArg Fin.val j.property)
      have hdiv (j : {j // v j = i}) (a : ℕ) : p ^ a ∣ (x j).val ↔ a ≤ (i : ℕ) := by
        rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one ((ZMod.val_eq_zero _).not.mpr (hnz j)), hm j]
      have hfactor (j : {j // v j = i}) : p ^ (i : ℕ) * u j = (x j).val :=
        Nat.mul_div_cancel' ((hdiv j i).2 le_rfl)
      have hunit (j : {j // v j = i}) : IsUnit (u j : ZMod (p ^ r)) := by
        apply (ZMod.isUnit_iff_coprime _ _).2
        refine ((hp.coprime_iff_not_dvd.mpr ?_).symm).pow_right r
        intro hd
        have hmul := Nat.mul_dvd_mul_left (p ^ (i : ℕ)) hd
        rw [← pow_succ, hfactor j, hdiv] at hmul
        omega
      obtain ⟨a, ha, hz⟩ := exists_unit_weights_of_even_card _ hunit (hfiber i hi)
      refine ⟨a, ha, ?_⟩
      calc
        ∑ j, a j * x j = (p : ZMod (p ^ r)) ^ (i : ℕ) * ∑ j, a j * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc
            a j * x j = a j * ((p : ZMod (p ^ r)) ^ (i : ℕ) * u j) := by
              rw [← Nat.cast_pow, ← Nat.cast_mul, hfactor, ZMod.natCast_zmod_val]
            _ = _ := mul_left_comm _ _ _
        _ = 0 := by rw [hz, mul_zero]
    · refine ⟨fun _ => 1, fun _ => isUnit_one, Finset.sum_eq_zero fun j _ => ?_⟩
      have hz : x j = 0 := by
        by_contra hn
        exact hi ((congrArg Fin.val j.property).symm.trans_lt ((hv j hn).trans_lt (hlt j hn)))
      simp [hz]
  choose a ha hsum using hweights
  let c (j : Fin k) : ZMod (p ^ r) := a (v j) ⟨j, rfl⟩
  refine ⟨c, fun j => ha (v j) ⟨j, rfl⟩, ?_⟩
  calc
    _ = ∑ ij : Σ i : Fin (r + 1), {j // v j = i}, a ij.1 ij.2 * x ij.2 := by
      symm
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv v)
      rintro ⟨i, j, hj⟩
      subst i
      rfl
    _ = 0 := by rw [Fintype.sum_sigma]; simp [hsum]

set_option quotPrecheck false in
local notation "HasUnitWeightedZeroSumOfCard" n:max L:max x:max =>
  ∃ I : Finset _, I.card = L ∧
    ∃ a : _ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0

private theorem odd_mul_top_power {k t : ℕ} (ht : Odd t) :
    (t : ZMod (2 ^ (k + 1))) * 2 ^ k = 2 ^ k := by
  have hz : (2 : ZMod (2 ^ (k + 1))) ^ k * 2 = 0 := by
    rw [← pow_succ]
    simpa only [Nat.cast_pow, Nat.cast_two] using ZMod.natCast_self (2 ^ (k + 1))
  obtain ⟨s, rfl⟩ := ht
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_two, add_mul, one_mul,
    mul_comm (2 : ZMod (2 ^ (k + 1))), mul_assoc, mul_comm 2 (2 ^ k), hz, mul_zero, zero_add]

-- Reduce modulo the next power of two: only the terms at exponent `k` survive.
private theorem unit_weighted_sum_ne_zero_of_odd_layer {ι : Type*} {r k : ℕ} (hk : k < r)
    (J : Finset ι) (y a : ι → ZMod (2 ^ r)) (ha : ∀ j ∈ J, IsUnit (a j))
    (hy : ∀ j ∈ J, y j = 0 ∨ ∃ i ≥ k, y j = 2 ^ i)
    (hodd : Odd (J.filter fun j => y j = 2 ^ k).card) :
    ∑ j ∈ J, a j * y j ≠ 0 := by
  classical
  let f := ZMod.castHom (pow_dvd_pow 2 (Nat.succ_le_of_lt hk)) (ZMod (2 ^ (k + 1)))
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  have hf (j : ι) (hj : j ∈ J) : f (a j * y j) =
      if y j = 2 ^ k then 2 ^ k else 0 := by
    by_cases he : y j = 2 ^ k
    · rw [ite_eq_left he, he, map_mul, map_pow, map_ofNat]
      have hu := (ha j hj).map f
      have ho : Odd (f (a j)).val := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd,
          ← ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k),
          ZMod.natCast_zmod_val]
        exact hu
      simpa only [ZMod.natCast_zmod_val] using (odd_mul_top_power (k := k) ho)
    · rw [ite_eq_right he]
      rcases hy j hj with hz | ⟨i, hik, hi⟩
      · rw [hz, mul_zero, map_zero]
      · have hki : k < i := lt_of_le_of_ne hik fun h => he (h ▸ hi)
        have hdvd : (2 : ℕ) ^ (k + 1) ∣ 2 ^ i := pow_dvd_pow 2 (Nat.succ_le_of_lt hki)
        have hz : (2 : ZMod (2 ^ (k + 1))) ^ i = 0 := by
          simpa only [Nat.cast_pow, Nat.cast_two] using (ZMod.natCast_eq_zero_iff _ _).2 hdvd
        rw [hi, map_mul, map_pow, map_ofNat, hz, mul_zero]
  intro hz
  have hs := congrArg f hz
  rw [map_sum, map_zero] at hs
  simp_rw [Finset.sum_congr rfl hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    odd_mul_top_power hodd] at hs
  exact (Nat.not_dvd_of_pos_of_lt (pow_pos (by decide) k)
    (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self k)))
    ((ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast hs))

/-- **Sequences equivalent to the extremal profile have no unit-weighted zero sum of length
$2^r$.** Let $r \ge 1$, $n = 2^r$ and $L = n + r - 1$, and let $U(n)$ be the unit group of
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$. Let $y_1, \dots, y_L \in \mathbb{Z}_n$ be a sequence in
which, for each $i \in \{0, \dots, r - 2\}$, exactly one term equals $2^i$, an odd number of
terms equal $2^{r-1}$, and every term is $0$ or $2^i$ for some $i < r$. Let
$x_1, \dots, x_L \in \mathbb{Z}_n$ be $U(n)$-equivalent to $y$: there are $c \in U(n)$,
$b_1, \dots, b_L \in U(n)$ and a permutation $\sigma$ of $\{1, \dots, L\}$ with
$c \, y_{\sigma(i)} = b_i x_i$ for all $i$. Then $x$ has no $U(n)$-weighted zero-sum subsequence
of length $n$: there is no set $I \subseteq \{1, \dots, L\}$ with $|I| = n$ together with
$a_i \in U(n)$ for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 6.4 (`integers-2024-A38-thm-6-4`). -/
public theorem eExtremal_of_unitEquiv_profile {r : ℕ} (hr : 1 ≤ r)
    (x y : Fin (2 ^ r + r - 1) → ZMod (2 ^ r))
    (hy : (∀ i < r - 1, (Finset.univ.filter fun j => y j = 2 ^ i).card = 1) ∧
      Odd (Finset.univ.filter fun j => y j = 2 ^ (r - 1)).card ∧
      ∀ j, y j = 0 ∨ ∃ i < r, y j = 2 ^ i)
    (hxy : ∃ c : ZMod (2 ^ r), IsUnit c ∧ ∃ σ : Equiv.Perm (Fin (2 ^ r + r - 1)),
      ∃ b : Fin (2 ^ r + r - 1) → ZMod (2 ^ r), (∀ i, IsUnit (b i)) ∧
        ∀ i, c * y (σ i) = b i * x i) :
    ¬ HasUnitWeightedZeroSumOfCard (2 ^ r) (2 ^ r) x := by
  classical
  obtain ⟨c, hc, σ, b, hb, hxy⟩ := hxy
  rintro ⟨I, hI, a, ha, hs⟩
  -- Reindex the subsequence and absorb the unit equivalence into its weights.
  let J := I.map σ.toEmbedding
  let A j := a (σ.symm j) * (↑((hb (σ.symm j)).unit⁻¹) : ZMod (2 ^ r)) * c
  have hJ : J.card = 2 ^ r := by simpa [J] using hI
  have hA (j : _) (hj : j ∈ J) : IsUnit (A j) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa [A] using ((ha i hi).mul ((hb i).unit⁻¹).isUnit).mul hc
  have hz : ∑ j ∈ J, A j * y j = 0 := by
    rw [Finset.sum_map, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, Equiv.toEmbedding_apply, Equiv.symm_apply_apply, mul_assoc, hxy i]
    rw [← mul_assoc (↑((hb i).unit⁻¹) : ZMod (2 ^ r)), (hb i).val_inv_mul, one_mul]
  obtain ⟨hlow, htop, hprofile⟩ := hy
  by_cases hex : ∃ i < r - 1, (J.filter fun j => y j = 2 ^ i).Nonempty
  · let k := Nat.find hex
    obtain ⟨hk, hkJ⟩ := Nat.find_spec hex
    have hcard : (J.filter fun j => y j = 2 ^ k).card = 1 := by
      refine Nat.le_antisymm (?_ : _ ≤ 1) (Finset.card_pos.mpr hkJ)
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J))).trans_eq
        (hlow k hk)
    apply unit_weighted_sum_ne_zero_of_odd_layer (by omega : k < r) J y A hA _ (by simp [hcard]) hz
    intro j hj
    rcases hprofile j with h | ⟨i, _, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_, he⟩
      by_contra! hik
      exact Nat.find_min hex hik ⟨hik.trans hk, ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩⟩
  · -- With no lower exponent selected, the length forces all other indices to be retained.
    have hdistinct {i j : ℕ} (hi : i < r) (hj : j < r)
        (h : (2 : ZMod (2 ^ r)) ^ i = 2 ^ j) : i = j := by
      have hi' : (2 : ℕ) ^ i < 2 ^ r := pow_lt_pow_right₀ (by decide) hi
      have hj' : (2 : ℕ) ^ j < 2 ^ r := pow_lt_pow_right₀ (by decide) hj
      have hcast : (↑((2 : ℕ) ^ i) : ZMod (2 ^ r)) = ↑((2 : ℕ) ^ j) := by
        simpa only [Nat.cast_pow, Nat.cast_two] using h
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hval
      exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hval
    have hsingle (i : Fin (r - 1)) : ∃ j, (Finset.univ.filter fun j => y j = 2 ^ (i : ℕ)) = {j} :=
      Finset.card_eq_one.mp (hlow i i.isLt)
    choose low hlow_eq using hsingle
    have hlow_val (i : Fin (r - 1)) : y (low i) = 2 ^ (i : ℕ) := by
      have hm : low i ∈ Finset.univ.filter (fun j => y j = 2 ^ (i : ℕ)) := by
        rw [hlow_eq i]
        exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hm).2
    have hlow_inj : Function.Injective low := by
      intro i j hij
      apply Fin.ext
      apply hdistinct (i.isLt.trans_le (Nat.sub_le ..)) (j.isLt.trans_le (Nat.sub_le ..))
      rw [← hlow_val i, hij, hlow_val j]
    let lowSet := Finset.univ.map ⟨low, hlow_inj⟩
    have hsub : J ⊆ Finset.univ \ lowSet := by
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro hjlow
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hjlow
      exact hex ⟨i, i.isLt, ⟨low i, Finset.mem_filter.mpr ⟨hj, hlow_val i⟩⟩⟩
    have hfull : J = Finset.univ \ lowSet := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [hJ, Finset.card_sdiff_of_subset (Finset.subset_univ lowSet)]
      simp [lowSet, show 2 ^ r + r - 1 - (r - 1) = 2 ^ r by omega]
    have hke : r - 1 < r := by omega
    have heq : (J.filter fun j => y j = 2 ^ (r - 1)) =
        (Finset.univ.filter fun j => y j = 2 ^ (r - 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
      rw [hfull]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro hjlow
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hjlow
      change y (low i) = 2 ^ (r - 1) at hj
      rw [hlow_val i] at hj
      exact i.isLt.ne (hdistinct (i.isLt.trans hke) hke hj)
    apply unit_weighted_sum_ne_zero_of_odd_layer hke J y A hA _ (by rwa [heq]) hz
    intro j hj
    rcases hprofile j with h | ⟨i, _, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨i, ?_, he⟩
      by_contra! hik
      exact hex ⟨i, hik, ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩⟩

end MetaMathlibExt
