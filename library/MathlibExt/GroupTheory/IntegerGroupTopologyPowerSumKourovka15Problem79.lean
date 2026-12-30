/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.RothAuxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.FilterBasis

/-!
# A Hausdorff group topology for the sum of powers

`integerGroupTopologyPowSumTendstoZero_holds` gives a Hausdorff additive group topology
on the integers in which `2ⁿ + 3ⁿ` tends to zero. The construction uses signed sums of
tails of the two sequences of powers. To separate a nonzero integer from zero, we
bound the exponents in its minimal signed representations using Ridout's theorem
with divisibility conditions.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.IntegerGroupTopologyPowerSumKourovka15Problem79Wanted

/-- **Kourovka Problem 15.79 (Protasov's question on the integers).** The statement that there is a
topology on $\mathbb{Z}$ that makes $(\mathbb{Z}, +)$ a Hausdorff topological group and in which
the sequence $(2^n + 3^n)_{n \in \mathbb{N}}$ converges to $0$. -/
def integerGroupTopologyPowSumTendstoZero : Prop :=
  ∃ t : TopologicalSpace ℤ, letI := t; IsTopologicalAddGroup ℤ ∧ T2Space ℤ ∧
    Filter.Tendsto (fun n : ℕ => (2 : ℤ) ^ n + 3 ^ n) Filter.atTop (nhds 0)

section Helpers

open Filter Set
open scoped Pointwise

/-- A signed term of a sequence, with the index in the first coordinate. -/
private def signedTerm (a : ℕ → ℤ) (p : ℕ × Bool) : ℤ :=
  if p.2 then -a p.1 else a p.1

/-- Each slot can contribute at most one signed term, subject to an index threshold. -/
private def signedSums (a : ℕ → ℤ) (f : ℕ → ℕ) : Set ℤ :=
  {x | ∃ (s : Finset ℕ) (w : ℕ → ℕ × Bool),
    (∀ i ∈ s, f i ≤ (w i).1) ∧ (∑ i ∈ s, signedTerm a (w i)) = x}

private theorem signedSums_mono {a : ℕ → ℤ} {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) :
    signedSums a g ⊆ signedSums a f := by
  rintro x ⟨s, w, hw, rfl⟩
  exact ⟨s, w, fun i hi ↦ (h i).trans (hw i hi), rfl⟩

private theorem signedSums_add (a : ℕ → ℤ) (f : ℕ → ℕ) :
    let g := fun i ↦ max (f (2 * i)) (f (2 * i + 1))
    signedSums a g + signedSums a g ⊆ signedSums a f := by
  dsimp only
  rintro _ ⟨_, ⟨s, w, hw, rfl⟩, _, ⟨t, v, hv, rfl⟩, rfl⟩
  let even : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i, by intro i j h; dsimp at h; omega⟩
  let odd : ℕ ↪ ℕ := ⟨fun i ↦ 2 * i + 1, by intro i j h; dsimp at h; omega⟩
  let u : ℕ → ℕ × Bool := fun j ↦ if j % 2 = 0 then w (j / 2) else v (j / 2)
  have he (i : ℕ) : u (even i) = w i := by
    change (if (2 * i) % 2 = 0 then w ((2 * i) / 2) else v ((2 * i) / 2)) = w i
    have hm : (2 * i) % 2 = 0 := by omega
    have hd : (2 * i) / 2 = i := by omega
    rw [ite_eq_left hm, hd]
  have ho (i : ℕ) : u (odd i) = v i := by
    change (if (2 * i + 1) % 2 = 0 then w ((2 * i + 1) / 2) else v ((2 * i + 1) / 2)) = v i
    have hm : (2 * i + 1) % 2 ≠ 0 := by omega
    have hd : (2 * i + 1) / 2 = i := by omega
    rw [ite_eq_right hm, hd]
  have hdisj : Disjoint (s.map even) (t.map odd) := by
    refine Finset.disjoint_left.mpr fun j hj hj' ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj'
    change 2 * k + 1 = 2 * i at hk
    omega
  refine ⟨s.map even ∪ t.map odd, u, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [he]
      exact (le_max_left _ _).trans (hw i hi)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [ho]
      exact (le_max_right _ _).trans (hv i hi)
  · simp only [Finset.sum_union hdisj, Finset.sum_map, he, ho]

private theorem signedSums_neg (a : ℕ → ℤ) (f : ℕ → ℕ) :
    signedSums a f ⊆ (fun x ↦ -x) ⁻¹' signedSums a f := by
  rintro x ⟨s, w, hw, rfl⟩
  refine ⟨s, fun i ↦ ((w i).1, !(w i).2), hw, ?_⟩
  change _ = -(∑ i ∈ s, signedTerm a (w i))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : (w i).2 <;> simp [signedTerm, h]

@[instance_reducible]
private def signedSumsBasis (a : ℕ → ℤ) : AddGroupFilterBasis ℤ :=
  addGroupFilterBasisOfComm (range (signedSums a))
    ⟨_, ⟨fun _ ↦ 0, rfl⟩⟩
    (by
      rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      refine ⟨_, ⟨fun i ↦ max (f i) (g i), rfl⟩, ?_⟩
      exact subset_inter (signedSums_mono fun _ ↦ le_max_left _ _)
        (signedSums_mono fun _ ↦ le_max_right _ _))
    (by
      rintro _ ⟨f, rfl⟩
      exact ⟨∅, fun _ ↦ (0, false), by simp⟩)
    (by
      rintro _ ⟨f, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, signedSums_add a f⟩)
    (by
      rintro _ ⟨f, rfl⟩
      exact ⟨_, ⟨f, rfl⟩, signedSums_neg a f⟩)

/-- Bounds for representations minimal under deletion of terms. -/
private def boundedMinimalSums (a : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, x ≠ 0 → ∀ k : ℕ, ∃ N : ℕ,
    ∀ (s : Finset ℕ) (w : ℕ → ℕ × Bool), s.card ≤ k →
      (∑ i ∈ s, signedTerm a (w i)) = x →
      (∀ t ⊂ s, (∑ i ∈ t, signedTerm a (w i)) ≠ x) →
      ∀ i ∈ s, (w i).1 < N

private theorem minimalSumSubset (g : ℕ → ℤ) (s : Finset ℕ) (x : ℤ)
    (hs : (∑ i ∈ s, g i) = x) :
    ∃ t ⊆ s, (∑ i ∈ t, g i) = x ∧ ∀ u ⊂ t, (∑ i ∈ u, g i) ≠ x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ t ⊂ s, (∑ i ∈ t, g i) = x
    · obtain ⟨t, ht, hsum⟩ := h
      obtain ⟨u, hus, hu, hmin⟩ := ih t ht hsum
      exact ⟨u, hus.trans (Finset.ssubset_iff_subset_ne.mp ht).1, hu, hmin⟩
    · exact ⟨s, Subset.rfl, hs, fun t ht hsum ↦ h ⟨t, ht, hsum⟩⟩

private theorem signedSumsBasis_t2 (a : ℕ → ℤ) (h : boundedMinimalSums a) :
    @T2Space ℤ (signedSumsBasis a).topology := by
  classical
  let := (signedSumsBasis a).topology
  apply ((signedSumsBasis a).t2Space_iff_sInter_subset rfl).mpr
  intro x hx
  by_contra hn
  have hx0 : x ≠ 0 := by simpa using hn
  choose f hf using h x hx0
  have hmem : x ∈ signedSums a (fun i ↦ f (i + 1)) :=
    Set.mem_sInter.mp hx _ ⟨_, rfl⟩
  obtain ⟨s, w, hw, hsum⟩ := hmem
  obtain ⟨t, hts, ht, hmin⟩ := minimalSumSubset (fun i ↦ signedTerm a (w i)) s x hsum
  have htne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at ht
    exact hx0 ht.symm
  let j := t.max' htne
  have hj : j ∈ t := t.max'_mem htne
  have hcard : t.card ≤ j + 1 := by
    calc
      t.card ≤ (Finset.range (j + 1)).card :=
        Finset.card_le_card fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (t.le_max' i hi))
      _ = j + 1 := Finset.card_range _
  exact (Nat.not_lt_of_ge (hw j (hts hj))) (hf (j + 1) t w hcard ht hmin j hj)

private theorem tendsto_signedSumsBasis {a b : ℕ → ℤ} (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (hb : ∀ i, b i = a (n i)) :
    Tendsto b atTop (@nhds ℤ (signedSumsBasis a).topology 0) := by
  refine ((signedSumsBasis a).nhds_zero_hasBasis.tendsto_right_iff).mpr ?_
  rintro _ ⟨f, rfl⟩
  filter_upwards [(tendsto_atTop.mp hn) (f 0)] with i hi
  refine ⟨{0}, fun _ ↦ (n i, false), ?_, ?_⟩
  · simpa using hi
  · simp [signedTerm, hb i]

private theorem gcd_le_of_coprime_factors {P Q A B : ℕ} (h : P.Coprime Q)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (P * A).gcd (Q * B) ≤ A * B := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB))
  have h₁ : (P * A).gcd (Q * B) ∣ P * (A * B) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have h₂ : (P * A).gcd (Q * B) ∣ Q * (A * B) := by
    rw [Nat.mul_comm A B, ← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  simpa [Nat.gcd_mul_right, h.gcd_eq_one] using (Nat.dvd_gcd h₁ h₂)

private theorem retainedPrimePower {p e d n : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hn : n ≠ 0)
    (h : p ^ e ∣ d * n) :
    p ^ n.factorization p ∣ n ∧ p ^ e ≤ d * p ^ n.factorization p := by
  refine ⟨(hp.pow_dvd_iff_le_factorization hn).mpr le_rfl, ?_⟩
  have he := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hd hn)).mp h
  rw [Nat.factorization_mul hd hn, Finsupp.add_apply] at he
  have hpd : p ^ d.factorization p ∣ d := (hp.pow_dvd_iff_le_factorization hd).mpr le_rfl
  calc
    p ^ e ≤ p ^ (d.factorization p + n.factorization p) :=
      pow_le_pow_right₀ hp.one_lt.le he
    _ = p ^ d.factorization p * p ^ n.factorization p := pow_add ..
    _ ≤ d * p ^ n.factorization p :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd)

/-- A quotient of two integers with large powers of distinct primes cannot approximate one
too closely at arbitrarily large scales. -/
private theorem mixedPowersBound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 64) :
    ∃ M : ℕ, ∀ (H : ℝ), 1 < H → (M : ℝ) < H ^ (1 - 5 * δ) →
      ∀ (U V p q : ℕ), U ≠ 0 → V ≠ 0 → 2 ^ p ∣ U → 3 ^ q ∣ V →
        H ^ (1 - δ) ≤ (2 : ℝ) ^ p → H ^ (1 - δ) ≤ (3 : ℝ) ^ q →
        (U : ℝ) ≤ H ^ (1 + δ) → (V : ℝ) ≤ H ^ (1 + δ) →
        |(V : ℝ) - U| ≤ H ^ (1 - 31 * δ) → False := by
  let S : Finset ℕ := {2, 3}
  let μ : ℕ → ℝ := fun l ↦ if l = 2 then 1 - 6 * δ else 0
  let ν : ℕ → ℝ := fun l ↦ if l = 3 then 1 - 6 * δ else 0
  have hμ : ∀ l ∈ S, 0 ≤ μ l := by
    intro l _
    dsimp [μ]
    split <;> linarith
  have hν : ∀ l ∈ S, 0 ≤ ν l := by
    intro l _
    dsimp [ν]
    split <;> linarith
  have hσ : ∑ l ∈ S, (μ l + ν l) = 2 - 12 * δ := by
    norm_num [S, μ, ν, Finset.sum_pair]
    ring
  have hf := MathlibExt.NumberTheory.RothAuxiliary.finite_of_divisible_approximations
    1 (by simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 : ℚ))) δ hδ
    (by linarith) S id μ ν hμ hν (by rw [hσ]; linarith)
  obtain ⟨M, hM⟩ := (hf.image Rat.den).bddAbove
  refine ⟨M, ?_⟩
  intro H hH hHM U V p q hU hV hp hq hP hQ hUl hVl hUV
  have hHpos : 0 < H := by linarith
  let G := U.gcd V
  let N := U / G
  let D := V / G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hU)
  have hGN : G * N = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U V)
  have hGD : G * D = V := Nat.mul_div_cancel' (Nat.gcd_dvd_right U V)
  have hN : N ≠ 0 := by intro he; rw [he, mul_zero] at hGN; exact hU hGN.symm
  have hD : D ≠ 0 := by intro he; rw [he, mul_zero] at hGD; exact hV hGD.symm
  have hND : Nat.Coprime N D := Nat.coprime_div_gcd_div_gcd hG
  let r : ℚ := ⟨(N : ℤ), D, hD, by simpa using hND⟩
  have hGupper : (G : ℝ) ≤ H ^ (4 * δ) := by
    obtain ⟨A, hUA⟩ := hp
    obtain ⟨B, hVB⟩ := hq
    have hA : A ≠ 0 := by intro he; rw [he, mul_zero] at hUA; exact hU hUA
    have hB : B ≠ 0 := by intro he; rw [he, mul_zero] at hVB; exact hV hVB
    have hGAB : G ≤ A * B := by
      simpa [G, hUA, hVB] using gcd_le_of_coprime_factors
        (Nat.coprime_pow_primes p q Nat.prime_two Nat.prime_three (by decide)) hA hB
    have hAux (b : ℝ) (m : ℕ) (hb : H ^ (1 - δ) ≤ b) (hbm : b * m ≤ H ^ (1 + δ)) :
        (m : ℝ) ≤ H ^ (2 * δ) := by
      have hmul : H ^ (1 - δ) * (m : ℝ) ≤ H ^ (1 + δ) :=
        (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans hbm
      have h₀ : H ^ (1 - δ) * H ^ (2 * δ) = H ^ (1 + δ) := by
        rw [← Real.rpow_add hHpos]
        congr 1
        ring
      rw [← h₀] at hmul
      exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hHpos _)
    have hAr : (A : ℝ) ≤ H ^ (2 * δ) := hAux _ _ hP (by
      rw [hUA, Nat.cast_mul, Nat.cast_pow] at hUl
      norm_num at hUl ⊢
      exact hUl)
    have hBr : (B : ℝ) ≤ H ^ (2 * δ) := hAux _ _ hQ (by
      rw [hVB, Nat.cast_mul, Nat.cast_pow] at hVl
      norm_num at hVl ⊢
      exact hVl)
    calc
      (G : ℝ) ≤ (A : ℝ) * B := by exact_mod_cast hGAB
      _ ≤ H ^ (2 * δ) * H ^ (2 * δ) := by gcongr
      _ = H ^ (4 * δ) := by rw [← Real.rpow_add hHpos]; congr 1; ring
  have hDupper : (D : ℝ) ≤ H ^ (1 + δ) :=
    (by exact_mod_cast (Nat.div_le_self V G) : (D : ℝ) ≤ V).trans hVl
  have hVlower : H ^ (1 - δ) ≤ (V : ℝ) :=
    hQ.trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hV) hq)
  have hQuot : (r : ℝ) = (U : ℝ) / V := by
    have hGN' : (G : ℝ) * N = U := by exact_mod_cast hGN
    have hGD' : (G : ℝ) * D = V := by exact_mod_cast hGD
    rw [Rat.cast_def]
    change (N : ℝ) / D = (U : ℝ) / V
    rw [← hGN', ← hGD', mul_div_mul_left _ _ (by positivity : (G : ℝ) ≠ 0)]
  have hApprox : |1 - (r : ℝ)| < 1 / (D : ℝ) ^ (13 * δ) := by
    have hVpos : (0 : ℝ) < V := by positivity
    have he : (1 : ℝ) - (U : ℝ) / V = ((V : ℝ) - U) / V := by
      rw [sub_div, div_self hVpos.ne']
    rw [hQuot, he, abs_div, abs_of_pos hVpos]
    calc
      |(V : ℝ) - U| / V ≤ H ^ (1 - 31 * δ) / H ^ (1 - δ) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hHpos _) hVlower).trans
          (div_le_div_of_nonneg_right hUV (Real.rpow_nonneg hHpos.le _))
      _ = H ^ (-30 * δ) := by rw [← Real.rpow_sub hHpos]; congr 1; ring
      _ < H ^ (-((1 + δ) * (13 * δ))) := by
        apply Real.rpow_lt_rpow_of_exponent_lt hH
        nlinarith [mul_le_mul_of_nonneg_right hδ' hδ.le]
      _ = 1 / (H ^ (1 + δ)) ^ (13 * δ) := by
        rw [Real.rpow_neg hHpos.le, Real.rpow_mul hHpos.le, one_div]
      _ ≤ 1 / (D : ℝ) ^ (13 * δ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hDupper (by positivity)
  have hRetain (X : ℕ) (b : ℝ) (hX : H ^ (1 - δ) ≤ b) (hX' : b ≤ (G : ℝ) * X) :
      H ^ (1 - 5 * δ) ≤ (X : ℝ) := by
    have heq : H ^ (4 * δ) * H ^ (1 - 5 * δ) = H ^ (1 - δ) := by
      rw [← Real.rpow_add hHpos]
      congr 1
      ring
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hHpos (4 * δ))
    rw [heq]
    exact hX.trans (hX'.trans (mul_le_mul_of_nonneg_right hGupper (Nat.cast_nonneg _)))
  have hWeight : (D : ℝ) ^ (1 - 6 * δ) ≤ H ^ (1 - 5 * δ) := by
    calc
      (D : ℝ) ^ (1 - 6 * δ) ≤ (H ^ (1 + δ)) ^ (1 - 6 * δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hDupper (by linarith)
      _ ≤ H ^ (1 - 5 * δ) := by
        rw [← Real.rpow_mul hHpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hH.le (by nlinarith [sq_nonneg δ])
  obtain ⟨ha, ha'⟩ := retainedPrimePower Nat.prime_two hG.ne' hN (by rwa [hGN])
  obtain ⟨hb, hb'⟩ := retainedPrimePower Nat.prime_three hG.ne' hD (by rwa [hGD])
  let a : ℕ → ℕ := fun l ↦ if l = 2 then N.factorization 2 else 0
  let b : ℕ → ℕ := fun l ↦ if l = 3 then D.factorization 3 else 0
  have haLarge : H ^ (1 - 5 * δ) ≤ (2 : ℝ) ^ a 2 := by
    simpa [a] using hRetain (2 ^ N.factorization 2) _ hP (by exact_mod_cast ha')
  have hbLarge : H ^ (1 - 5 * δ) ≤ (3 : ℝ) ^ b 3 := by
    simpa [b] using hRetain (3 ^ D.factorization 3) _ hQ (by exact_mod_cast hb')
  have hr : r ∈ {z : ℚ |
      |(1 : ℝ) - (z : ℝ)| < 1 / Real.rpow (z.den : ℝ)
        (2 + δ - ∑ l ∈ S, (μ l + ν l)) ∧
      ∃ a b : ℕ → ℕ, ((∏ l ∈ S, l ^ a l : ℕ) : ℤ) ∣ z.num ∧
        (∏ l ∈ S, l ^ b l) ∣ z.den ∧
        ∀ l ∈ S, (z.den : ℝ) ^ μ l ≤ (l : ℝ) ^ a l ∧
          (z.den : ℝ) ^ ν l ≤ (l : ℝ) ^ b l} := by
    refine ⟨?_, a, b, ?_, ?_, ?_⟩
    · rw [hσ, show 2 + δ - (2 - 12 * δ) = 13 * δ by ring]
      exact hApprox
    · change (↑(∏ l ∈ S, l ^ a l) : ℤ) ∣ (N : ℤ)
      norm_num [S, a, Finset.prod_pair]
      exact_mod_cast ha
    · change (∏ l ∈ S, l ^ b l) ∣ D
      simpa [S, b, Finset.prod_pair] using hb
    · intro l hl
      have hl' : l = 2 ∨ l = 3 := by simpa [S] using hl
      rcases hl' with rfl | rfl
      · simpa [a, b, μ, ν, r] using hWeight.trans haLarge
      · simpa [a, b, μ, ν, r] using hWeight.trans hbLarge
  have hDle : D ≤ M := hM ⟨r, hr, rfl⟩
  have hbD : ((3 ^ b 3 : ℕ) : ℝ) ≤ D := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (by simpa [b] using hb)
  exact (not_le_of_gt hHM) (hbLarge.trans (by simpa using hbD.trans (by exact_mod_cast hDle)))

/-- The sequence whose even slots are powers of two and whose odd slots are powers of three. -/
private def interleavedPowers (i : ℕ) : ℤ :=
  (if i % 2 = 0 then (2 : ℤ) else 3) ^ (i / 2)

private theorem signedPowers_abs (w : ℕ × Bool) :
    |(signedTerm interleavedPowers w : ℝ)| =
      (if w.1 % 2 = 0 then (2 : ℝ) else 3) ^ (w.1 / 2) := by
  rcases w with ⟨i, sign⟩
  cases sign <;> by_cases h : i % 2 = 0 <;>
    simp [signedTerm, interleavedPowers, h, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (i / 2)),
      abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (i / 2))]

private theorem sumAbs_le {s : Finset ℕ} {g : ℕ → ℤ} {H : ℝ} {k : ℕ}
    (hH : 0 ≤ H) (hcard : s.card ≤ k) (hg : ∀ i ∈ s, |(g i : ℝ)| ≤ H) :
    |(↑(∑ i ∈ s, g i) : ℝ)| ≤ k * H := by
  rw [Int.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (calc
    (∑ i ∈ s, |(g i : ℝ)|) ≤ ∑ _ ∈ s, H := Finset.sum_le_sum hg
    _ = (s.card : ℝ) * H := by simp
    _ ≤ k * H := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hH)

private theorem primePowerDvdGroup {t : Finset ℕ} {w : ℕ → ℕ × Bool} {base : ℕ}
    {L : ℝ} (ht : t.Nonempty) (hL : ∀ i ∈ t, L ≤ |(signedTerm interleavedPowers (w i) : ℝ)|)
    (hb : ∀ i ∈ t, (if (w i).1 % 2 = 0 then (2 : ℕ) else 3) = base) :
    ∃ e : ℕ, L ≤ (base : ℝ) ^ e ∧
      base ^ e ∣ (∑ i ∈ t, signedTerm interleavedPowers (w i)).natAbs := by
  obtain ⟨j, hj, he⟩ := Finset.exists_min_image t (fun i ↦ (w i).1 / 2) ht
  refine ⟨(w j).1 / 2, ?_, ?_⟩
  · have hcast : (if (w j).1 % 2 = 0 then (2 : ℝ) else 3) = (base : ℝ) := by
      exact_mod_cast hb j hj
    simpa only [signedPowers_abs, hcast] using hL j hj
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply Finset.dvd_sum
    intro i hi
    have hcast : (if (w i).1 % 2 = 0 then (2 : ℤ) else 3) = (base : ℤ) := by
      exact_mod_cast hb i hi
    have hdvd : ((base : ℤ) ^ ((w j).1 / 2)) ∣ (base : ℤ) ^ ((w i).1 / 2) :=
      pow_dvd_pow _ (he i hi)
    cases hs : (w i).2 <;>
      simpa [signedTerm, interleavedPowers, hcast, hs] using hdvd

/-- There are more consecutive scale intervals than summands, so at least one is empty. -/
private theorem existsGap (s : Finset ℕ) (k : ℕ) (hcard : s.card ≤ k)
    (v : ℕ → ℝ) (H : ℝ) (hH : 1 < H) (δ : ℕ → ℝ)
    (hδ : Monotone δ) (hstep : ∀ j, δ (j + 1) = 32 * δ j) :
    ∃ j : Fin (k + 1), ∀ i ∈ s, v i ≤ H ^ (1 - 32 * δ j) ∨ H ^ (1 - δ j) < v i := by
  classical
  by_contra! h
  choose i hi hlo hhi using h
  let f : Fin (k + 1) → s := fun j ↦ ⟨i j, hi j⟩
  have hlt (j j' : Fin (k + 1)) (hj : j < j') : v (i j') < v (i j) := by
    have hd : 32 * δ j ≤ δ j' := (hstep j).symm ▸ hδ (Nat.succ_le_of_lt hj)
    calc
      v (i j') ≤ H ^ (1 - δ j') := hhi j'
      _ ≤ H ^ (1 - 32 * δ j) := Real.rpow_le_rpow_of_exponent_le hH.le (by linarith)
      _ < v (i j) := hlo j
  have hf : Function.Injective f := by
    intro j j' he
    have hv : v (i j) = v (i j') := congrArg (fun a : s ↦ v a.1) he
    rcases lt_trichotomy j j' with hlt' | rfl | hgt'
    · exact (ne_of_lt (hlt j j' hlt') hv.symm).elim
    · rfl
    · exact (ne_of_lt (hlt j' j hgt') hv).elim
  have hc : k + 1 ≤ s.card := by simpa using Fintype.card_le_of_injective f hf
  omega

private theorem boundAtGap (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 64) (M : ℕ)
    (hM : ∀ (H : ℝ), 1 < H → (M : ℝ) < H ^ (1 - 5 * δ) →
      ∀ (U V p q : ℕ), U ≠ 0 → V ≠ 0 → 2 ^ p ∣ U → 3 ^ q ∣ V →
        H ^ (1 - δ) ≤ (2 : ℝ) ^ p → H ^ (1 - δ) ≤ (3 : ℝ) ^ q →
        (U : ℝ) ≤ H ^ (1 + δ) → (V : ℝ) ≤ H ^ (1 + δ) →
        |(V : ℝ) - U| ≤ H ^ (1 - 31 * δ) → False)
    {x : ℤ} {k : ℕ} {H : ℝ} (hH : 1 < H)
    (hLarge : (M : ℝ) + |(x : ℝ)| + k < H ^ δ) (s : Finset ℕ) (w : ℕ → ℕ × Bool)
    (hcard : s.card ≤ k)
    (hMax : ∀ i ∈ s, |(signedTerm interleavedPowers (w i) : ℝ)| ≤ H)
    (hAttains : ∃ i ∈ s, |(signedTerm interleavedPowers (w i) : ℝ)| = H)
    (hgap : ∀ i ∈ s, |(signedTerm interleavedPowers (w i) : ℝ)| ≤ H ^ (1 - 32 * δ) ∨
      H ^ (1 - δ) < |(signedTerm interleavedPowers (w i) : ℝ)|)
    (hsum : (∑ i ∈ s, signedTerm interleavedPowers (w i)) = x)
    (hmin : ∀ t ⊂ s, (∑ i ∈ t, signedTerm interleavedPowers (w i)) ≠ x) :
    False := by
  classical
  have hHpos : 0 < H := by linarith
  let g : ℕ → ℤ := fun i ↦ signedTerm interleavedPowers (w i)
  let t := s.filter fun i ↦ H ^ (1 - δ) < |(g i : ℝ)|
  let t₂ := t.filter fun i ↦ (w i).1 % 2 = 0
  let t₃ := t.filter fun i ↦ (w i).1 % 2 ≠ 0
  let A := ∑ i ∈ t₂, g i
  let B := ∑ i ∈ t₃, g i
  have ht : t ⊆ s := Finset.filter_subset _ _
  have ht₂ : t₂ ⊆ t := Finset.filter_subset _ _
  have ht₃ : t₃ ⊆ t := Finset.filter_subset _ _
  have htab : A + B = ∑ i ∈ t, g i := Finset.sum_filter_add_sum_filter_not t _ _
  have htne : t.Nonempty := by
    obtain ⟨i, hi, hgi⟩ := hAttains
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    change |(g i : ℝ)| = H at hgi
    rw [hgi]
    calc
      H ^ (1 - δ) < H ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hH (by linarith)
      _ = H := Real.rpow_one H
  have hAB : A + B ≠ 0 := by
    intro hab
    have hcompl : (∑ i ∈ s \ t, g i) = x := by
      have hh := Finset.sum_sdiff (f := g) ht
      change (∑ i ∈ s, g i) = x at hsum
      linarith [htab]
    have hss : s \ t ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      obtain ⟨i, hi⟩ := htne
      intro he
      exact (Finset.mem_sdiff.mp (he.symm ▸ ht hi)).2 hi
    exact hmin _ hss hcompl
  have hLargek : (k : ℝ) ≤ H ^ δ := by
    linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg (x : ℝ)]
  have hUpper (r : Finset ℕ) (hr : r ⊆ s) :
      |(↑(∑ i ∈ r, g i) : ℝ)| ≤ H ^ (1 + δ) := by
    refine (sumAbs_le hHpos.le ((Finset.card_le_card hr).trans hcard)
      (fun i hi ↦ hMax i (hr hi))).trans ?_
    calc
      (k : ℝ) * H ≤ H ^ δ * H := mul_le_mul_of_nonneg_right hLargek hHpos.le
      _ = H ^ (1 + δ) := by rw [← Real.rpow_add_one hHpos.ne', add_comm]
  have hSmall : |((A + B : ℤ) : ℝ)| ≤ H ^ (1 - 31 * δ) := by
    have hsplit : (∑ i ∈ s \ t, g i) + (A + B) = x := by
      rw [htab, Finset.sum_sdiff ht]
      exact hsum
    have hsmallTerm (i : ℕ) (hi : i ∈ s \ t) : |(g i : ℝ)| ≤ H ^ (1 - 32 * δ) := by
      obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
      exact (hgap i his).resolve_right fun hlt ↦ hit (Finset.mem_filter.mpr ⟨his, hlt⟩)
    have hsmallSum := sumAbs_le (Real.rpow_nonneg hHpos.le (1 - 32 * δ))
      ((Finset.card_le_card (Finset.sdiff_subset : s \ t ⊆ s)).trans hcard) hsmallTerm
    have hEq : A + B = x - ∑ i ∈ s \ t, g i := by linarith
    have hone : 1 ≤ H ^ (1 - 32 * δ) :=
      Real.one_le_rpow hH.le (by linarith)
    rw [hEq, Int.cast_sub]
    calc
      |(x : ℝ) - ↑(∑ i ∈ s \ t, g i)| ≤ |(x : ℝ)| + ↑k * H ^ (1 - 32 * δ) :=
        (abs_sub _ _).trans (add_le_add_right hsmallSum _)
      _ ≤ (|(x : ℝ)| + ↑k) * H ^ (1 - 32 * δ) := by
        nlinarith [mul_le_mul_of_nonneg_left hone (abs_nonneg (x : ℝ))]
      _ ≤ H ^ δ * H ^ (1 - 32 * δ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hHpos.le _)
        linarith [Nat.cast_nonneg (α := ℝ) M]
      _ = H ^ (1 - 31 * δ) := by rw [← Real.rpow_add hHpos]; congr 1; ring
  have hLower₂ (hA : A ≠ 0) : ∃ p, H ^ (1 - δ) ≤ (2 : ℝ) ^ p ∧ 2 ^ p ∣ A.natAbs := by
    apply primePowerDvdGroup (t := t₂) (w := w)
    · by_contra hn; exact hA (by simp [A, Finset.not_nonempty_iff_eq_empty.mp hn])
    · exact fun i hi ↦ (Finset.mem_filter.mp (ht₂ hi)).2.le
    · exact fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2
  have hLower₃ (hB : B ≠ 0) : ∃ q, H ^ (1 - δ) ≤ (3 : ℝ) ^ q ∧ 3 ^ q ∣ B.natAbs := by
    apply primePowerDvdGroup (t := t₃) (w := w)
    · by_contra hn; exact hB (by simp [B, Finset.not_nonempty_iff_eq_empty.mp hn])
    · exact fun i hi ↦ (Finset.mem_filter.mp (ht₃ hi)).2.le
    · exact fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2
  have hNatAbs (a : ℤ) : (a.natAbs : ℝ) = |(a : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hLargeTerm : H ^ (1 - 31 * δ) < H ^ (1 - δ) :=
    Real.rpow_lt_rpow_of_exponent_lt hH (by linarith)
  have hA : A ≠ 0 := by
    intro hz
    have hb : B ≠ 0 := by simpa [hz] using hAB
    obtain ⟨q, hQ, hdiv⟩ := hLower₃ hb
    have hle : ((3 : ℝ) ^ q) ≤ (B.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hdiv
    rw [hNatAbs] at hle
    simpa [hz] using hLargeTerm.not_ge (hQ.trans (hle.trans (by simpa [hz] using hSmall)))
  have hB : B ≠ 0 := by
    intro hz
    obtain ⟨p, hP, hdiv⟩ := hLower₂ hA
    have hle : ((2 : ℝ) ^ p) ≤ (A.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hA) hdiv
    rw [hNatAbs] at hle
    exact hLargeTerm.not_ge (hP.trans (hle.trans (by simpa [hz] using hSmall)))
  obtain ⟨p, hP, hp⟩ := hLower₂ hA
  obtain ⟨q, hQ, hq⟩ := hLower₃ hB
  refine hM H hH ?_ A.natAbs B.natAbs p q (by simpa using hA) (by simpa using hB)
    hp hq hP hQ ?_ ?_ ?_
  · apply lt_of_lt_of_le _ (Real.rpow_le_rpow_of_exponent_le hH.le (by linarith : δ ≤ 1 - 5 * δ))
    linarith [abs_nonneg (x : ℝ), Nat.cast_nonneg (α := ℝ) k]
  · rw [hNatAbs]; exact hUpper t₂ (ht₂.trans ht)
  · rw [hNatAbs]; exact hUpper t₃ (ht₃.trans ht)
  · rw [hNatAbs, hNatAbs]
    have hle : abs (|(B : ℝ)| - |(A : ℝ)|) ≤ |(B : ℝ) + (A : ℝ)| := by
      simpa only [abs_neg, sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub (B : ℝ) (-(A : ℝ))
    exact hle.trans (by simpa only [Int.cast_add, add_comm] using hSmall)

private theorem interleavedPowers_bounded : boundedMinimalSums interleavedPowers := by
  classical
  intro x hx k
  let δ : ℕ → ℝ := fun j ↦ (32 : ℝ) ^ j / (32 : ℝ) ^ (k + 2)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδmono : Monotone δ := by
    intro i j hij
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (by positivity)
  have hδstep (j : ℕ) : δ (j + 1) = 32 * δ j := by
    dsimp only [δ]
    rw [pow_succ, mul_comm ((32 : ℝ) ^ j), mul_div_assoc]
  have hδsmall (j : Fin (k + 1)) : δ j ≤ 1 / 64 := by
    have hj : (j : ℕ) ≤ k := by omega
    calc
      δ j ≤ δ k := hδmono hj
      _ ≤ 1 / 64 := by
        dsimp [δ]
        rw [pow_add]
        norm_num
        have hpos : 0 < (32 : ℝ) ^ k := by positivity
        apply (div_le_iff₀ (by positivity)).2
        linarith
  choose M hM using fun j : Fin (k + 1) ↦ mixedPowersBound (δ j) (hδ j) (hδsmall j)
  let C : ℝ := max 2 ((Finset.univ.sup M : ℕ) + |(x : ℝ)| + k + 1)
  have hC : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let D : ℝ := C ^ (δ 0)⁻¹
  have hD : 1 < D := Real.one_lt_rpow hC (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D + 1)
  refine ⟨N, ?_⟩
  intro s w hcard hsum hmin i hi
  by_contra! hlarge
  let g : ℕ → ℤ := fun i ↦ signedTerm interleavedPowers (w i)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i ↦ |(g i : ℝ)|) ⟨i, hi⟩
  let H : ℝ := |(g j : ℝ)|
  have hnum : ((w i).1 / 2 : ℕ) < 2 ^ ((w i).1 / 2) := Nat.lt_two_pow_self
  have hmag : (((w i).1 / 2 : ℕ) : ℝ) < |(g i : ℝ)| := by
    change _ < |(signedTerm interleavedPowers (w i) : ℝ)|
    rw [signedPowers_abs]
    rcases (em ((w i).1 % 2 = 0)) with he | he
    · rw [ite_eq_left he]
      exact_mod_cast hnum
    · rw [ite_eq_right he]
      exact (by exact_mod_cast hnum : (((w i).1 / 2 : ℕ) : ℝ) < 2 ^ ((w i).1 / 2)).trans_le
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hbig : D < H := by
    have hip : (w i).1 ≤ 2 * ((w i).1 / 2) + 1 := by omega
    have hl : (N : ℝ) ≤ (w i).1 := by exact_mod_cast hlarge
    have hip' : ((w i).1 : ℝ) ≤ 2 * (((w i).1 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hip
    linarith [hmax i hi]
  have hH : 1 < H := hD.trans hbig
  obtain ⟨l, hgap⟩ := existsGap s k hcard (fun i ↦ |(g i : ℝ)|) H hH δ hδmono hδstep
  have hCpow : C < H ^ δ l := by
    calc
      C = D ^ δ 0 := (Real.rpow_inv_rpow (by linarith) (hδ 0).ne').symm
      _ < H ^ δ 0 := Real.rpow_lt_rpow (by linarith) hbig (hδ 0)
      _ ≤ H ^ δ l := Real.rpow_le_rpow_of_exponent_le hH.le (hδmono (Nat.zero_le _))
  have hMC : (M l : ℝ) + |(x : ℝ)| + k < C := by
    have hl : M l ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ l)
    have hl' : (M l : ℝ) ≤ (Finset.univ.sup M : ℕ) := by exact_mod_cast hl
    have hC' : ((Finset.univ.sup M : ℕ) : ℝ) + |(x : ℝ)| + k + 1 ≤ C := le_max_right _ _
    linarith
  exact boundAtGap (δ l) (hδ l) (hδsmall l) (M l) (hM l) hH (hMC.trans hCpow)
    s w hcard hmax ⟨j, hj, rfl⟩ hgap hsum hmin

/-- The arithmetic bound for the interleaved powers suffices for the frozen proposition. -/
private theorem powSum_of_boundedMinimalSums
    (h : boundedMinimalSums interleavedPowers) :
    integerGroupTopologyPowSumTendstoZero := by
  let a := interleavedPowers
  let := (signedSumsBasis a).topology
  let := (signedSumsBasis a).isTopologicalAddGroup
  have h₂ : Tendsto (fun i : ℕ ↦ (2 : ℤ) ^ i) atTop (nhds 0) := by
    apply tendsto_signedSumsBasis (a := a) (fun i ↦ 2 * i)
    · exact tendsto_atTop.mpr fun k ↦ eventually_atTop.mpr ⟨k, fun i hi ↦ by omega⟩
    · intro i
      have hm : (2 * i) % 2 = 0 := by omega
      have hd : (2 * i) / 2 = i := by omega
      simp [a, interleavedPowers, hm, hd]
  have h₃ : Tendsto (fun i : ℕ ↦ (3 : ℤ) ^ i) atTop (nhds 0) := by
    apply tendsto_signedSumsBasis (a := a) (fun i ↦ 2 * i + 1)
    · exact tendsto_atTop.mpr fun k ↦ eventually_atTop.mpr ⟨k, fun i hi ↦ by omega⟩
    · intro i
      have hd : (2 * i + 1) / 2 = i := by omega
      simp [a, interleavedPowers, hd]
  exact ⟨‹TopologicalSpace ℤ›, inferInstance, signedSumsBasis_t2 a h,
    by simpa only [zero_add] using h₂.add h₃⟩

end Helpers

/--
**A Hausdorff group topology on the integers in which 2ⁿ + 3ⁿ tends to zero.** There is a
topology on $\mathbb{Z}$ that makes $(\mathbb{Z}, +)$ a Hausdorff topological group and in which
the sequence $(2^n + 3^n)_{n \in \mathbb{N}}$ converges to $0$. That is, Kourovka Problem 15.79 has
a positive answer.

The Kourovka Archive answers 15.79 "Yes, there does", as follows from Theorem 3 of Ruzsa; another
solution is due to Skresanov.

Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 15.79 (I. V. Protasov) (not read; unverified); resolution: I. Z. Ruzsa, in: Proc. Conf.
Number Theory (Budapest, 1987), Vol. I, Colloq. Math. Soc. János Bolyai 51, North-Holland,
Amsterdam, 1990, 473-504 (not read; unverified); S. V. Skresanov, Group topologies on integers and S-unit equations,
Siberian Math. J. 61 (2020), no. 3, 542-544, arXiv:1911.11963, Ruzsa, Theorem 3, as applied in the
Kourovka Archive, Problem 15.79 (answer: Yes, there does) (not read; unverified); another solution by Skresanov, abstract
(for a finite set of primes S, a Hausdorff group topology on ℤ in which every growing sequence of
S-integers tends to 0; as a corollary, 2ⁿ + 3ⁿ tends to 0 in a Hausdorff group topology),
arXiv:1911.11963 (not read; unverified).
-/
public theorem integerGroupTopologyPowSumTendstoZero_holds :
    integerGroupTopologyPowSumTendstoZero
    := by
  exact powSum_of_boundedMinimalSums interleavedPowers_bounded

end MathlibExt.GroupTheory.IntegerGroupTopologyPowerSumKourovka15Problem79Wanted
