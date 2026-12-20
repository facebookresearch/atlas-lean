/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing
import MathlibExt.Combinatorics.Additive.ConsecutiveOrthogonal
import MathlibExt.Combinatorics.Additive.DavenportElementaryTwo
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity

/-!
# Unit-weighted zero-sum constants

One bit for each prime-power divisor records nondivisibility. A zero sum of these binary
vectors gives unit weights by Griffiths' parity criterion and the Chinese remainder theorem.
For sharpness, use successive prime-prefix products, in order for arbitrary subsequences and
in binary ruler order for intervals. Reduction modulo the next prefix detects a unique minimum.
-/

open scoped ArithmeticFunction.Omega
open Finset

namespace MetaMathlibExt

-- The same binary vectors work for both kinds of subsequence; lifting does not change its support.
private theorem exists_binary_certificate (n : ℕ) (hn : 0 < n) :
    ∃ v : ZMod n → Fin (Ω n) → ZMod 2, ∀ {k : ℕ} (x : Fin k → ZMod n) (I : Finset (Fin k)),
      ∑ i ∈ I, v (x i) = 0 → ∃ a : Fin k → ZMod n,
        (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0 := by
  classical
  let E := ZMod.equivPi n hn.ne'
  let T := Σ p : n.primeFactors, Fin (n.factorization p)
  have hT : Fintype.card T = Ω n := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp [Finsupp.sum, Nat.support_factorization, Finset.sum_attach]
  let f : T ≃ Fin (Ω n) := Fintype.equivFinOfCardEq hT
  let bit (z : ZMod n) (t : T) : ZMod 2 :=
    if ¬ t.1.val ^ (t.2.val + 1) ∣ (E z t.1).val then 1 else 0
  let v (z : ZMod n) (j : Fin (Ω n)) := bit z (f.symm j)
  refine ⟨v, ?_⟩
  intro k x I hI
  let e : Fin I.card ≃ I := I.equivFin.symm
  have reindex {G : Type} [AddCommMonoid G] (g : Fin k → G) :
      ∑ j, g (e j).val = ∑ i ∈ I, g i :=
    (e.sum_comp (fun i : I => g i.val)).trans (sum_coe_sort I g)
  have hs := (reindex (fun i => v (x i))).trans hI
  have coord (p : n.primeFactors) : ∃ b : Fin I.card → ZMod (p.val ^ n.factorization p.val),
      (∀ j, IsUnit (b j)) ∧ ∑ j, b j * E (x (e j).val) p = 0 := by
    apply unitWeightedZeroSum_of_even_nonDivisible (Nat.prime_of_mem_primeFactors p.property)
    intro d hd
    obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp hd
    let t : T := ⟨p, ⟨d - 1, by omega⟩⟩
    have hrow := congrFun hs (f t)
    change (∑ j, v (x (e j).val)) (f t) = 0 at hrow
    rw [Finset.sum_apply] at hrow
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.natCast_card_filter]
    have hbit (z : ZMod n) : v z (f t) =
        if ¬ p.val ^ d ∣ (E z p).val then 1 else 0 := by
      change bit z (f.symm (f t)) = _
      rw [f.symm_apply_apply]
      change (if ¬ p.val ^ (d - 1 + 1) ∣ (E z p).val then (1 : ZMod 2) else 0) = _
      rw [Nat.sub_add_cancel hd₁]
    simpa only [hbit] using hrow
  choose b hb hz using coord
  let c (j : Fin I.card) := E.symm (fun p => b p j)
  have hc (j : Fin I.card) : IsUnit (c j) := (Pi.isUnit_iff.mpr (fun p => hb p j)).map E.symm
  have hzero : ∑ j, c j * x (e j).val = 0 := by
    apply E.injective
    ext p
    simpa [c, sum_apply] using hz p
  let a (i : Fin k) := if hi : i ∈ I then c (e.symm ⟨i, hi⟩) else 1
  refine ⟨a, fun i hi => ?_, ?_⟩
  · simpa only [a, dite_eq_left hi] using hc (e.symm ⟨i, hi⟩)
  · rw [← reindex (fun i => a i * x i)]
    simpa [a] using hzero

private theorem prefix_dvd_prefix (l : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (l.take i).prod ∣ (l.take j).prod := by
  induction l generalizing i j with
  | nil => simp
  | cons p l ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j => simpa using Nat.mul_dvd_mul_left p (ih (Nat.le_of_succ_le_succ h))

private theorem prefix_growth (l : List ℕ) (hl : ∀ p ∈ l, 1 < p) {i : ℕ} (hi : i < l.length) :
    0 < (l.take i).prod ∧ (l.take i).prod < (l.take (i + 1)).prod := by
  induction l generalizing i with
  | nil => simp at hi
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    cases i with
    | zero => simpa using hp
    | succ i =>
      obtain ⟨hpos, hlt⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        (by simpa using hi : i < l.length)
      simpa using And.intro (Nat.mul_pos (by omega : 0 < p) hpos)
        (Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < p))

-- In the modulus given by the next prefix, every higher layer vanishes and the chosen one does not.
private theorem prefix_sum_ne_zero {n k : ℕ} (hn : 0 < n) (rank : Fin k → ℕ)
    (I : Finset (Fin k)) {j : Fin k} (hj : j ∈ I) (hbound : rank j < Ω n)
    (hmin : ∀ i ∈ I, i ≠ j → rank j < rank i) (a : Fin k → ZMod n) (hu : IsUnit (a j)) :
    ∑ i ∈ I, a i * ((n.primeFactorsList.take (rank i)).prod : ℕ) ≠ 0 := by
  let l := n.primeFactorsList
  let d := (l.take (rank j + 1)).prod
  have hd : d ∣ n := ⟨(l.drop (rank j + 1)).prod, by
    rw [← Nat.prod_primeFactorsList hn.ne']; change l.prod = _
    rw [← List.prod_append, List.take_append_drop]⟩
  have hg := prefix_growth l (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).one_lt)
    (show rank j < l.length from hbound)
  let g := ZMod.castHom hd (ZMod d)
  intro hz
  have hs := congrArg g hz
  simp only [map_sum, map_mul, map_natCast, map_zero] at hs
  rw [sum_eq_single_of_mem j hj] at hs
  · obtain ⟨u, hu'⟩ := hu.map g
    rw [← hu'] at hs
    have hzero : ((l.take (rank j)).prod : ZMod d) = 0 := by
      simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
        congrArg (fun z : ZMod d => (↑u⁻¹ : ZMod d) * z) hs
    exact (Nat.not_dvd_of_pos_of_lt hg.1 hg.2) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  · intro i hi hij
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (prefix_dvd_prefix l (hmin i hi hij)), mul_zero]

-- A binary ruler with 2^r - 1 positions: put level zero in the center and repeat the shorter
-- ruler, with its levels increased by one, on each side.
private theorem exists_ruler (r : ℕ) : ∃ f : ℕ → ℕ, ∀ s t : ℕ, s ≤ t → t < 2 ^ r - 1 →
    ∃ j ∈ Icc s t, f j < r ∧ ∀ i ∈ Icc s t, i ≠ j → f j < f i := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun _ _ _ ht => by simp at ht⟩
  | succ r ih =>
    obtain ⟨f, hf⟩ := ih
    let d := 2 ^ r
    have hd : 0 < d := pow_pos (by decide) _
    let g (i : ℕ) := if i = d - 1 then 0 else f (i % d) + 1
    refine ⟨g, fun s t hst ht => ?_⟩
    rw [pow_succ'] at ht
    change t < 2 * d - 1 at ht
    by_cases hmid : d - 1 ∈ Icc s t
    · exact ⟨d - 1, hmid, by simp [g], fun i _ hi => by simp [g, hi]⟩
    have side : ∃ q : ℕ, q ≤ s ∧ t < q + (d - 1) ∧ (q = 0 ∨ q = d) := by
      simp only [mem_Icc, not_and_or, not_le] at hmid
      rcases hmid with h | h
      · exact ⟨d, by omega, by omega, Or.inr rfl⟩
      · exact ⟨0, by omega, by omega, Or.inl rfl⟩
    obtain ⟨q, hqs, htq, hq⟩ := side
    have hg (i : ℕ) (hi : i ∈ Icc s t) : g i = f (i - q) + 1 := by
      obtain ⟨hsi, hit⟩ := mem_Icc.mp hi
      have hne : i ≠ d - 1 := fun h => hmid (h ▸ hi)
      rw [show g i = f (i % d) + 1 from ite_eq_right hne]
      rcases hq with rfl | rfl
      · simp [Nat.mod_eq_of_lt (by omega : i < d)]
      · rw [Nat.mod_eq_sub_mod (by omega : d ≤ i), Nat.mod_eq_of_lt (by omega : i - d < d)]
    obtain ⟨j, hj, hjr, hmin⟩ := hf (s - q) (t - q) (by omega) (by change t - q < d - 1; omega)
    obtain ⟨hsj, hjt⟩ := mem_Icc.mp hj
    have hj' : q + j ∈ Icc s t := mem_Icc.mpr (by omega)
    refine ⟨q + j, hj', by rw [hg _ hj', Nat.add_sub_cancel_left]; omega, fun i hi hij => ?_⟩
    obtain ⟨hsi, hit⟩ := mem_Icc.mp hi
    rw [hg _ hj', hg _ hi, Nat.add_sub_cancel_left]
    exact Nat.succ_lt_succ (hmin _ (mem_Icc.mpr (by omega)) (by omega))

/-- **Unit-weighted zero-sum constants of $\mathbb{Z}_n$.** Let $n$ be a positive integer, let
$U(n)$ be the set of units of $\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$, and let $\Omega(n)$ be the
number of prime factors of $n$ counted with multiplicity. Then $D_{U(n)}(n) = \Omega(n) + 1$ and
$C_{U(n)}(n) = 2^{\Omega(n)}$. Here $D_{U(n)}(n)$ is the least positive integer $k$ such that
every sequence $(x_1, \dots, x_k)$ in $\mathbb{Z}_n$ has a nonempty set $I$ of indices and units
$a_i \in U(n)$ for $i \in I$ with $\sum_{i \in I} a_i x_i = 0$, and $C_{U(n)}(n)$ is defined in
the same way with $I$ restricted to a block $\{s, s+1, \dots, t\}$ of consecutive indices.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *Zero-Sum Constants Related to
the Jacobi Symbol*, Journal of Integer Sequences 27 (2024), Article 24.1.7, Theorem 4
(`jis-2024-24.1.7-thm-4`). -/
public theorem unit_weighted_zero_sum_constants (n : ℕ) (hn : 0 < n) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n, ∃ I : Finset (Fin k), I.Nonempty ∧
      ∃ a : Fin k → ZMod n, (∀ i ∈ I, a i ∈ {z : ZMod n | IsUnit z}) ∧
        ∑ i ∈ I, a i * x i = 0} (Ω n + 1) ∧
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod n, ∃ s t : Fin k, s ≤ t ∧
      ∃ a : Fin k → ZMod n, (∀ i ∈ Icc s t, a i ∈ {z : ZMod n | IsUnit z}) ∧
        ∑ i ∈ Icc s t, a i * x i = 0} (2 ^ Ω n) := by
  classical
  obtain ⟨v, lift⟩ := exists_binary_certificate n hn
  refine ⟨⟨⟨Nat.succ_pos _, fun x => ?_⟩, ?_⟩, ⟨⟨pow_pos (by decide) _, fun x => ?_⟩, ?_⟩⟩
  · obtain ⟨I, hI, w, hw, hz⟩ := (davenport_zmod_two_pow (Ω n)).1.2 (fun i => v (x i))
    refine ⟨I, hI, lift x I ((sum_congr rfl (fun i hi => ?_)).trans hz)⟩
    rw [show w i = 1 from hw i hi, one_smul]
  · rintro k ⟨_, hk⟩
    by_contra! hlt
    obtain ⟨I, hI, a, ha, hz⟩ := hk (fun i => ((n.primeFactorsList.take i.val).prod : ℕ))
    let j := I.min' hI
    have hj := I.min'_mem hI
    apply prefix_sum_ne_zero hn Fin.val I hj (lt_of_lt_of_le j.isLt (by omega)) _ a (ha j hj) hz
    intro i hi hij
    change I.min' hI < i
    exact lt_of_le_of_ne (I.min'_le i hi) (Ne.symm hij)
  · obtain ⟨s, t, hst, h⟩ := exists_consecutive_orthogonal le_rfl (fun j i => v (x i) j)
    refine ⟨s, t, hst, lift x _ (funext fun j => ?_)⟩
    change (∑ i ∈ Icc s t, v (x i)) j = 0
    rw [Finset.sum_apply]
    exact h j
  · rintro k ⟨_, hk⟩
    by_contra! hlt
    obtain ⟨f, hf⟩ := exists_ruler (Ω n)
    obtain ⟨s, t, hst, a, ha, hz⟩ := hk (fun i => ((n.primeFactorsList.take (f i.val)).prod : ℕ))
    obtain ⟨j, hj, hbound, hmin⟩ := hf s t hst (by have := t.isLt; omega)
    have hb := mem_Icc.mp hj
    let u : Fin k := ⟨j, hb.2.trans_lt t.isLt⟩
    have hu : u ∈ Icc s t := mem_Icc.mpr ⟨hb.1, hb.2⟩
    apply prefix_sum_ne_zero hn (fun i => f i.val) _ hu hbound _ a (ha u hu) hz
    intro i hi hne
    obtain ⟨hsi, hit⟩ := mem_Icc.mp hi
    exact hmin i.val (mem_Icc.mpr ⟨hsi, hit⟩) (fun h => hne (Fin.ext h))

end MetaMathlibExt
