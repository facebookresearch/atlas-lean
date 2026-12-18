/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.Digits.BeattySetComplement
import MathlibExt.NumberTheory.Digits.BasePhiConjugate
import Mathlib.NumberTheory.Rayleigh
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Short end blocks of base phi expansions

WORK IN PROGRESS
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

/-- **Terms of a generalized Beatty sequence from index zero.** For integers $p$, $q$ and $r$, this
is the set of integers $p \lfloor n\varphi \rfloor + qn + r$ for all natural numbers $n \ge 0$,
where $\varphi$ is the golden ratio: the set of values $V(p, q, r)(n)$, $n \ge 0$, of the
generalized Beatty sequence $V(p, q, r)$, which the paper denotes $V_0(p, q, r)$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Section 6 (definition of `V₀`). -/
noncomputable def beattySet₀ (p q r : ℤ) : Set ℤ :=
  Set.range (generalizedBeatty p q r)

/- Golden ratio identities used throughout: `ψ = 1 - φ`, `φ² = φ + 1`, `φ⁻¹ = φ - 1`. -/
private theorem goldenConj_eq_one_sub : ψ = 1 - φ := by
  linarith [Real.goldenRatio_add_goldenConj]

private theorem goldenRatio_sq' : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

private theorem goldenRatio_bounds : 1.6 < φ ∧ φ < 1.62 := by
  have h2 := Real.goldenRatio_sq
  have hp := Real.goldenRatio_pos
  constructor <;> nlinarith

/- A subset of a Bergman expansion is a Bergman expansion. -/
private theorem bergman_mono {S T : Finset ℤ} (h : T ⊆ S) (hS : IsBergmanExpansion S) :
    IsBergmanExpansion T :=
  fun i hi hj => hS i (h hi) (h hj)

/- Sums of `ψ ^ (i - k)` over a Bergman set of positions `≥ k`: they lie in `(φ⁻¹, φ)` when `k`
is a position, and in `(-1, φ⁻¹)` otherwise. -/
private theorem psi_sum_bounds (d : ℕ) : ∀ (k : ℤ) (T : Finset ℤ), IsBergmanExpansion T →
    (∀ i ∈ T, k ≤ i ∧ i < k + d) →
      (k ∈ T → φ - 1 < ∑ i ∈ T, ψ ^ (i - k) ∧ ∑ i ∈ T, ψ ^ (i - k) < φ) ∧
      (k ∉ T → -1 < ∑ i ∈ T, ψ ^ (i - k) ∧ ∑ i ∈ T, ψ ^ (i - k) < φ - 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k T hT hb
  have hψ := goldenConj_eq_one_sub
  have hφ := goldenRatio_bounds
  have hψ0 : ψ ≠ 0 := Real.goldenConj_ne_zero
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := hb i hi
      omega
    subst hT0
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, Finset.sum_empty, not_false_eq_true,
      forall_const, true_and]
    constructor <;> linarith
  -- the bound for a set of positions `≥ k'`, whatever `k'` is
  have hrange : ∀ (k' : ℤ) (T' : Finset ℤ) (d' : ℕ), d' < d → IsBergmanExpansion T' →
      (∀ i ∈ T', k' ≤ i ∧ i < k' + d') →
        -1 < ∑ i ∈ T', ψ ^ (i - k') ∧ ∑ i ∈ T', ψ ^ (i - k') < φ := by
    intro k' T' d' hd' hT' hb'
    obtain ⟨h1, h2⟩ := ih d' hd' k' T' hT' hb'
    by_cases hk : k' ∈ T'
    · obtain ⟨h1, h1'⟩ := h1 hk
      constructor <;> linarith
    · obtain ⟨h2, h2'⟩ := h2 hk
      constructor <;> linarith
  constructor
  · intro hk
    set T' := T.erase k with hT'
    have hsplit : ∑ i ∈ T, ψ ^ (i - k) = 1 + ψ ^ 2 * ∑ i ∈ T', ψ ^ (i - (k + 2)) := by
      rw [← Finset.add_sum_erase T _ hk, sub_self, zpow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_add₀ hψ0]
      congr 1
      push_cast
      ring
    have hbT' : ∀ i ∈ T', k + 2 ≤ i ∧ i < k + 2 + ((d - 2 : ℕ) : ℤ) := by
      intro i hi
      obtain ⟨hik, hiT⟩ := Finset.mem_erase.mp hi
      have h1 := hb i hiT
      have h2 : i ≠ k + 1 := fun h => hT k hk (h ▸ hiT)
      omega
    obtain ⟨hl, hu⟩ := hrange (k + 2) T' (d - 2) (by omega)
      (bergman_mono (Finset.erase_subset k T) hT) hbT'
    rw [hsplit]
    have hψ2 : ψ ^ 2 = 2 - φ := by rw [hψ]; nlinarith [goldenRatio_sq']
    rw [hψ2]
    constructor <;> nlinarith
  · intro hk
    have hsplit : ∑ i ∈ T, ψ ^ (i - k) = ψ * ∑ i ∈ T, ψ ^ (i - (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← zpow_one_add₀ hψ0]
      congr 1
      ring
    have hbT : ∀ i ∈ T, k + 1 ≤ i ∧ i < k + 1 + ((d - 1 : ℕ) : ℤ) := by
      intro i hi
      have h1 := hb i hi
      have h2 : i ≠ k := fun h => hk (h ▸ hi)
      omega
    obtain ⟨hl, hu⟩ := hrange (k + 1) T (d - 1) (by omega) hT hbT
    rw [hsplit]
    generalize ∑ i ∈ T, ψ ^ (i - (k + 1)) = y at hl hu ⊢
    rw [hψ]
    have h1 : (φ - 1) * y < (φ - 1) * φ := mul_lt_mul_of_pos_left hu (by linarith)
    have h2 : (φ - 1) * (-1) < (φ - 1) * y := mul_lt_mul_of_pos_left hl (by linarith)
    have h3 := goldenRatio_sq'
    constructor <;> nlinarith

/- Sums of `φ ^ (i - k)` over a Bergman set of positions `≤ k`: they lie in `[1, φ)` when `k` is
a position, and in `[0, 1)` otherwise. -/
private theorem phi_sum_bounds (d : ℕ) : ∀ (k : ℤ) (T : Finset ℤ), IsBergmanExpansion T →
    (∀ i ∈ T, k - d < i ∧ i ≤ k) →
      (k ∈ T → 1 ≤ ∑ i ∈ T, φ ^ (i - k) ∧ ∑ i ∈ T, φ ^ (i - k) < φ) ∧
      (k ∉ T → 0 ≤ ∑ i ∈ T, φ ^ (i - k) ∧ ∑ i ∈ T, φ ^ (i - k) < 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro k T hT hb
  have hφ := goldenRatio_bounds
  have h3 := goldenRatio_sq'
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hnn : ∀ (k' : ℤ) (T' : Finset ℤ), 0 ≤ ∑ i ∈ T', φ ^ (i - k') := fun k' T' =>
    Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos _).le
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := hb i hi
      omega
    subst hT0
    simp
  have hrange : ∀ (k' : ℤ) (T' : Finset ℤ) (d' : ℕ), d' < d → IsBergmanExpansion T' →
      (∀ i ∈ T', k' - d' < i ∧ i ≤ k') → ∑ i ∈ T', φ ^ (i - k') < φ := by
    intro k' T' d' hd' hT' hb'
    obtain ⟨h1, h2⟩ := ih d' hd' k' T' hT' hb'
    by_cases hk : k' ∈ T'
    · exact (h1 hk).2
    · linarith [(h2 hk).2]
  constructor
  · intro hk
    set T' := T.erase k
    have hsplit : ∑ i ∈ T, φ ^ (i - k) = 1 + (2 - φ) * ∑ i ∈ T', φ ^ (i - (k - 2)) := by
      rw [← Finset.add_sum_erase T _ hk, sub_self, zpow_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (2 - φ) = φ ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_ofNat]
        refine eq_inv_of_mul_eq_one_left ?_
        have key : ∀ x : ℝ, x ^ 2 = x + 1 → (2 - x) * x ^ 2 = 1 := fun x hx => by
          linear_combination (1 - x) * hx
        exact key φ h3
      rw [h2, ← zpow_add₀ hφ0]
      congr 1
      ring
    have hbT' : ∀ i ∈ T', k - 2 - ((d - 2 : ℕ) : ℤ) < i ∧ i ≤ k - 2 := by
      intro i hi
      obtain ⟨hik, hiT⟩ := Finset.mem_erase.mp hi
      have h1 := hb i hiT
      have h2 : i ≠ k - 1 := fun h => hT i hiT (by rw [h]; simpa using hk)
      omega
    have hu := hrange (k - 2) T' (d - 2) (by omega) (bergman_mono (Finset.erase_subset k T) hT)
      hbT'
    have hl := hnn (k - 2) T'
    rw [hsplit]
    constructor <;> nlinarith
  · intro hk
    have hsplit : ∑ i ∈ T, φ ^ (i - k) = (φ - 1) * ∑ i ∈ T, φ ^ (i - (k - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (φ - 1) = φ ^ (-1 : ℤ) := by
        rw [zpow_neg, zpow_one, Real.inv_goldenRatio]
        linarith [Real.goldenRatio_add_goldenConj]
      rw [h2, ← zpow_add₀ hφ0]
      congr 1
      ring
    have hbT : ∀ i ∈ T, k - 1 - ((d - 1 : ℕ) : ℤ) < i ∧ i ≤ k - 1 := by
      intro i hi
      have h1 := hb i hi
      have h2 : i ≠ k := fun h => hk (h ▸ hi)
      omega
    have hu := hrange (k - 1) T (d - 1) (by omega) hT hbT
    have hl := hnn (k - 1) T
    rw [hsplit]
    constructor <;> nlinarith

/- Normalization: every finite set of positions has a Bergman set with the same value, obtained
by repeatedly replacing the highest adjacent pair `i - 1, i` by `i + 1`. -/
private theorem exists_bergman_same_value (n : ℕ) : ∀ S : Finset ℤ, S.card = n →
    ∃ T, IsBergmanExpansion T ∧ basePhiValue T = basePhiValue S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS
  classical
  by_cases hB : IsBergmanExpansion S
  · exact ⟨S, hB, rfl⟩
  let A := S.filter (fun i => i - 1 ∈ S)
  have hA : A.Nonempty := by
    simp only [IsBergmanExpansion, not_forall, not_not] at hB
    obtain ⟨i, hi, hj⟩ := hB
    exact ⟨i + 1, Finset.mem_filter.mpr ⟨hj, by simpa using hi⟩⟩
  set i := A.max' hA
  obtain ⟨hi, hp⟩ : i ∈ S ∧ i - 1 ∈ S := Finset.mem_filter.mp (Finset.max'_mem _ _)
  have hn : i + 1 ∉ S := fun hh => by
    have hle : i + 1 ≤ i :=
      Finset.le_max' A (i + 1) (Finset.mem_filter.mpr ⟨hh, by simpa using hi⟩)
    omega
  set S' := insert (i + 1) ((S.erase i).erase (i - 1))
  have hcard : S'.card < n := by
    have h1 : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, hp⟩
    have h2 : i + 1 ∉ (S.erase i).erase (i - 1) := fun h =>
      hn (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1,
      Finset.card_erase_of_mem hi]
    have hsub : ({i, i - 1} : Finset ℤ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi
      · rw [Finset.mem_singleton.mp hx]; exact hp
    have h2le := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega)] at h2le
    omega
  obtain ⟨T, hT, hval⟩ := ih _ hcard S' rfl
  refine ⟨T, hT, hval.trans ?_⟩
  have h1 : i - 1 ∈ S.erase i := Finset.mem_erase.mpr ⟨by omega, hp⟩
  have h2 : i + 1 ∉ (S.erase i).erase (i - 1) := fun h =>
    hn (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  simp only [basePhiValue_eq_sum, S']
  rw [Finset.sum_insert h2, ← Finset.add_sum_erase S _ hi,
    ← Finset.add_sum_erase (S.erase i) _ h1]
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  have : φ ^ (i + 1) = φ ^ i + φ ^ (i - 1) := by
    rw [show i + 1 = (i - 1) + 2 by ring, show i = (i - 1) + 1 by ring, zpow_add₀ hφ0,
      zpow_add₀ hφ0]
    simp only [zpow_ofNat]
    rw [goldenRatio_sq']
    ring
  rw [this]
  ring

/- Adding `φ ^ k` to a set containing `k`: `2 φ ^ k = φ ^ (k + 1) + φ ^ (k - 2)` moves the digit
up and pushes a carry two places down, which ends below the lowest position. -/
private theorem exists_add_pow (n : ℕ) : ∀ (T : Finset ℤ) (k : ℤ),
    (T.filter (· < k)).card = n → k ∈ T → k + 1 ∉ T → (∀ i ∈ T, i < k → i + 1 ∉ T) →
      ∃ S : Finset ℤ, basePhiValue S = basePhiValue T + φ ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T k hn hk hk1 hbelow
  classical
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hcarry : 2 * φ ^ k = φ ^ (k + 1) + φ ^ (k - 2) := by
    have e1 : φ ^ (k + 1) = φ ^ (k - 2) * φ ^ 3 := by
      rw [← zpow_natCast, ← zpow_add₀ hφ0]; congr 1; push_cast; ring
    have e2 : φ ^ k = φ ^ (k - 2) * φ ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hφ0]; congr 1; push_cast; ring
    rw [e1, e2]
    have h3 := goldenRatio_sq'
    have : φ ^ 3 = 2 * φ + 1 := by nlinarith
    rw [this, h3]
    ring
  set T₁ := insert (k + 1) (T.erase k)
  have hk1' : k + 1 ∉ T.erase k := fun h => hk1 (Finset.mem_of_mem_erase h)
  have hval₁ : basePhiValue T₁ + φ ^ (k - 2) = basePhiValue T + φ ^ k := by
    simp only [basePhiValue_eq_sum, T₁]
    rw [Finset.sum_insert hk1', ← Finset.add_sum_erase T _ hk]
    linarith
  by_cases hk2 : k - 2 ∈ T
  · have hk2' : k - 2 ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, hk2⟩)
    have hkm1 : k - 1 ∉ T := fun h =>
      hbelow (k - 1) h (by omega) (by rw [sub_add_cancel]; exact hk)
    have hlt : (T₁.filter (· < k - 2)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine ⟨fun i hi => ?_, fun h => ?_⟩
      · obtain ⟨hi, hik⟩ := Finset.mem_filter.mp hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi, by omega⟩
      · have := h (Finset.mem_filter.mpr ⟨hk2, by omega⟩)
        simp at this
    obtain ⟨S, hS⟩ := ih _ hlt T₁ (k - 2) rfl hk2'
      (by
        intro h
        have h' : k - 1 ∈ T₁ := by rwa [show k - 2 + 1 = k - 1 by ring] at h
        rcases Finset.mem_insert.mp h' with h | h
        · omega
        · exact hkm1 (Finset.mem_of_mem_erase h))
      (by
        intro i hi hik hi1
        have hiT : i ∈ T := by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · omega
          · exact Finset.mem_of_mem_erase hi
        have hi1T : i + 1 ∈ T := by
          rcases Finset.mem_insert.mp hi1 with h | hi1
          · omega
          · exact Finset.mem_of_mem_erase hi1
        exact hbelow i hiT (by omega) hi1T)
    exact ⟨S, by rw [hS, hval₁]⟩
  · have hk2' : k - 2 ∉ T₁ := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact hk2 (Finset.mem_of_mem_erase h)
    refine ⟨insert (k - 2) T₁, ?_⟩
    simp only [basePhiValue_eq_sum] at hval₁ ⊢
    rw [Finset.sum_insert hk2']
    linarith

/- Bergman's theorem, existence part: every natural number has a base phi expansion. -/
private theorem exists_isBasePhiExpansion (N : ℕ) : ∃ S, IsBasePhiExpansion N S := by
  classical
  induction N with
  | zero => exact ⟨∅, isBasePhiExpansion_zero⟩
  | succ N ih =>
    obtain ⟨T, hT, hval⟩ := ih
    have hset : ∃ S : Finset ℤ, basePhiValue S = (N + 1 : ℕ) := by
      by_cases h0 : (0 : ℤ) ∈ T
      · obtain ⟨S, hS⟩ := exists_add_pow _ T 0 rfl h0 (hT 0 h0) (fun i hi _ => hT i hi)
        exact ⟨S, by rw [hS, hval]; push_cast; simp⟩
      · refine ⟨insert 0 T, ?_⟩
        simp only [basePhiValue_eq_sum] at hval ⊢
        rw [Finset.sum_insert h0, hval]
        push_cast
        simp [add_comm]
    obtain ⟨S, hS⟩ := hset
    obtain ⟨U, hU, hUval⟩ := exists_bergman_same_value _ S rfl
    exact ⟨U, hU, hUval.trans hS⟩

/- Every finite set of integers lies in `(-d, d)` for some natural number `d`. -/
private theorem exists_bound (T : Finset ℤ) : ∃ d : ℕ, ∀ i ∈ T, -(d : ℤ) < i ∧ i < d := by
  refine ⟨∑ i ∈ T, i.natAbs + 1, fun i hi => ?_⟩
  have h := Finset.single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hi
  have h' : ((i.natAbs : ℕ) : ℤ) ≤ ((∑ j ∈ T, j.natAbs : ℕ) : ℤ) := by exact_mod_cast h
  have h1 : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
  have h2 : -i ≤ (i.natAbs : ℤ) := by rw [← Int.natAbs_neg]; exact Int.le_natAbs
  simp only [Nat.cast_add, Nat.cast_one]
  constructor <;> omega

/- **The window of a base phi expansion.** Write the positive part of an expansion `S` of `N` as
`a + bφ` (conjugate `a + bψ`), and put `c = N - a - b`. Then `t = aφ - b` (the conjugate of the
positive part times `φ`) and `s = cφ - b` (the negative part times `φ`) satisfy the bounds below;
the digits at positions `2, 1, 0` and `-1` are read off from them. -/
private theorem window {N : ℕ} {S : Finset ℤ} (hS : IsBasePhiExpansion N S) :
    ∃ a b c : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (N : ℤ) = a + b + c ∧
      -φ < a * φ - b ∧ a * φ - b < φ + 1 ∧ 0 ≤ c * φ - b ∧ c * φ - b < φ ∧
      ((0 : ℤ) ∈ S → 1 < a * φ - b) ∧ ((0 : ℤ) ∉ S → a * φ - b < 1) ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∈ S → a * φ - b < 1 - φ) ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∉ S → 1 - φ < a * φ - b) ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∉ S → (2 : ℤ) ∈ S → 2 - φ < a * φ - b) ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∉ S → (2 : ℤ) ∉ S → a * φ - b < 2 - φ) ∧
      ((-1 : ℤ) ∈ S → 1 ≤ c * φ - b) ∧ ((-1 : ℤ) ∉ S → c * φ - b < 1) := by
  classical
  obtain ⟨hB, hval⟩ := hS
  have hφ := goldenRatio_bounds
  have h3 := goldenRatio_sq'
  have hψ := goldenConj_eq_one_sub
  have hφ0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hψ0 : ψ ≠ 0 := Real.goldenConj_ne_zero
  set Tp := S.filter (fun i => 0 ≤ i) with hTp
  set Tn := S.filter (fun i => ¬ 0 ≤ i) with hTn
  have hBp : IsBergmanExpansion Tp := bergman_mono (Finset.filter_subset _ _) hB
  have hBn : IsBergmanExpansion Tn := bergman_mono (Finset.filter_subset _ _) hB
  choose ra rb hr using fun i : ℤ => BasePhiConjugate.pow_repr i
  set A : ℤ := ∑ i ∈ Tp, ra i
  set B : ℤ := ∑ i ∈ Tp, rb i
  have hu : ∑ i ∈ Tp, φ ^ i = A + B * φ := by
    simp only [A, B, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hr i).1
  have hx : ∑ i ∈ Tp, ψ ^ i = A + B * ψ := by
    simp only [A, B, Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hr i).2
  have hsplit : ∑ i ∈ Tp, φ ^ i + ∑ i ∈ Tn, φ ^ i = N := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hval
  obtain ⟨d, hd⟩ := exists_bound S
  -- the positive part, seen from positions `0`, `1` and `2`
  have hbd : ∀ k : ℤ, 0 ≤ k → (∀ i ∈ Tp, k ≤ i) → ∀ i ∈ Tp, k ≤ i ∧ i < k + d := by
    intro k hk hk' i hi
    have := hd i (Finset.mem_of_mem_filter i hi)
    exact ⟨hk' i hi, by omega⟩
  have hmemp : ∀ k : ℤ, 0 ≤ k → (k ∈ Tp ↔ k ∈ S) := fun k hk => by
    simp [Tp, hk]
  have hP0 := psi_sum_bounds d 0 Tp hBp (hbd 0 le_rfl fun i hi => (Finset.mem_filter.mp hi).2)
  simp only [sub_zero] at hP0
  have hx_lo : -1 < ∑ i ∈ Tp, ψ ^ i := by
    by_cases h : (0 : ℤ) ∈ Tp
    · linarith [(hP0.1 h).1]
    · exact (hP0.2 h).1
  have hx_hi : ∑ i ∈ Tp, ψ ^ i < φ := by
    by_cases h : (0 : ℤ) ∈ Tp
    · exact (hP0.1 h).2
    · linarith [(hP0.2 h).2]
  -- the shifted sums `∑ ψ ^ (i - 1)` and `∑ ψ ^ (i - 2)`
  have hshift : ∀ k : ℤ, ∑ i ∈ Tp, ψ ^ i = ψ ^ k * ∑ i ∈ Tp, ψ ^ (i - k) := fun k => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zpow_add₀ hψ0]
    congr 1
    ring
  -- the negative part, seen from position `-1`
  have hbn : ∀ i ∈ Tn, -1 - (d : ℤ) < i ∧ i ≤ -1 := by
    intro i hi
    obtain ⟨hiS, hi0⟩ := Finset.mem_filter.mp hi
    have := hd i hiS
    constructor <;> omega
  have hN1 := phi_sum_bounds d (-1) Tn hBn hbn
  have hmemn : ((-1 : ℤ) ∈ Tn ↔ (-1 : ℤ) ∈ S) := by simp [Tn]
  have hv : ∑ i ∈ Tn, φ ^ (i - (-1)) = φ * ∑ i ∈ Tn, φ ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zpow_one_add₀ hφ0]
    congr 1
    ring
  rw [hv] at hN1
  -- coordinates
  refine ⟨A, B, N - A - B, ?_, ?_, by ring, ?_⟩
  · -- `A (2φ - 1) = φ x + (φ - 1) u > -φ`
    have hu0 : 0 ≤ ∑ i ∈ Tp, φ ^ i :=
      Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos _).le
    have : (-1 : ℝ) < A := by
      rw [hu] at hu0
      rw [hx, hψ] at hx_lo
      nlinarith
    exact_mod_cast (show (-1 : ℤ) < A by exact_mod_cast this)
  · have hu0 : 0 ≤ ∑ i ∈ Tp, φ ^ i :=
      Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos _).le
    have : (-1 : ℝ) < B := by
      rw [hu] at hu0
      rw [hx, hψ] at hx_hi
      nlinarith
    exact_mod_cast (show (-1 : ℤ) < B by exact_mod_cast this)
  have ht : (A : ℝ) * φ - B = φ * ∑ i ∈ Tp, ψ ^ i := by
    rw [hx, hψ]
    linear_combination (B : ℝ) * h3
  have hs : ((N - A - B : ℤ) : ℝ) * φ - B = φ * ∑ i ∈ Tn, φ ^ i := by
    have hTn' : ∑ i ∈ Tn, φ ^ i = N - A - B * φ := by linarith
    rw [hTn']
    push_cast
    linear_combination (B : ℝ) * h3
  rw [ht, hs]
  -- digits at positions `0`, `1`, `2`
  rw [hmemp 0 le_rfl] at hP0
  have hP1 : (0 : ℤ) ∉ S → ((1 : ℤ) ∈ S → φ - 1 < ∑ i ∈ Tp, ψ ^ (i - 1) ∧
      ∑ i ∈ Tp, ψ ^ (i - 1) < φ) ∧ ((1 : ℤ) ∉ S → -1 < ∑ i ∈ Tp, ψ ^ (i - 1) ∧
      ∑ i ∈ Tp, ψ ^ (i - 1) < φ - 1) := by
    intro h0
    have := psi_sum_bounds d 1 Tp hBp (hbd 1 (by norm_num) fun i hi => by
      obtain ⟨hiS, hi0⟩ := Finset.mem_filter.mp hi
      have : i ≠ 0 := fun h => h0 (h ▸ hiS)
      omega)
    rwa [hmemp 1 (by norm_num)] at this
  have hP2 : (0 : ℤ) ∉ S → (1 : ℤ) ∉ S → ((2 : ℤ) ∈ S → φ - 1 < ∑ i ∈ Tp, ψ ^ (i - 2) ∧
      ∑ i ∈ Tp, ψ ^ (i - 2) < φ) ∧ ((2 : ℤ) ∉ S → -1 < ∑ i ∈ Tp, ψ ^ (i - 2) ∧
      ∑ i ∈ Tp, ψ ^ (i - 2) < φ - 1) := by
    intro h0 h1
    have := psi_sum_bounds d 2 Tp hBp (hbd 2 (by norm_num) fun i hi => by
      obtain ⟨hiS, hi0⟩ := Finset.mem_filter.mp hi
      have : i ≠ 0 := fun h => h0 (h ▸ hiS)
      have : i ≠ 1 := fun h => h1 (h ▸ hiS)
      omega)
    rwa [hmemp 2 (by norm_num)] at this
  have hx1 : φ * ∑ i ∈ Tp, ψ ^ i = -∑ i ∈ Tp, ψ ^ (i - 1) := by
    rw [hshift 1, zpow_one, ← mul_assoc, Real.goldenRatio_mul_goldenConj]
    ring
  have hx2 : φ * ∑ i ∈ Tp, ψ ^ i = (φ - 1) * ∑ i ∈ Tp, ψ ^ (i - 2) := by
    rw [hshift 2, ← mul_assoc]
    congr 1
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, hψ]
    nlinarith [h3]
  rw [hmemn] at hN1
  generalize ∑ i ∈ Tp, ψ ^ i = x at hP0 hx_lo hx_hi hx1 hx2 ⊢
  generalize ∑ i ∈ Tp, ψ ^ (i - 1) = y₁ at hP1 hx1
  generalize ∑ i ∈ Tp, ψ ^ (i - 2) = y₂ at hP2 hx2
  generalize ∑ i ∈ Tn, φ ^ i = v at hN1 ⊢
  have hφ1 : (0 : ℝ) < φ - 1 := by linarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : (-1 : ℤ) ∈ S
    · linarith [(hN1.1 h).1]
    · exact (hN1.2 h).1
  · by_cases h : (-1 : ℤ) ∈ S
    · exact (hN1.1 h).2
    · linarith [(hN1.2 h).2]
  · intro h; have := (hP0.1 h).1; nlinarith
  · intro h; have := (hP0.2 h).2; nlinarith
  · intro h0 h1; have := ((hP1 h0).1 h1).1; linarith
  · intro h0 h1; have := ((hP1 h0).2 h1).2; linarith
  · intro h0 h1 h2; have := ((hP2 h0 h1).1 h2).1
    have : (φ - 1) * (φ - 1) < (φ - 1) * y₂ := mul_lt_mul_of_pos_left this hφ1
    nlinarith
  · intro h0 h1 h2; have := ((hP2 h0 h1).2 h2).2
    have : (φ - 1) * y₂ < (φ - 1) * (φ - 1) := mul_lt_mul_of_pos_left this hφ1
    nlinarith
  · intro h; exact (hN1.1 h).1
  · intro h; exact (hN1.2 h).2

/- **Uniqueness in the window.** Two triples with the same sum `a + b + c` whose points
`(aφ - b, cφ - b)` both lie in the window (with the junction condition) are equal: the window is a
fundamental domain of the lattice of such points. -/
private theorem window_unique {a b c a' b' c' : ℤ} (h : a + b + c = a' + b' + c')
    (h1 : -φ < a * φ - b) (h2 : a * φ - b < φ + 1) (h3 : 0 ≤ c * φ - b) (h4 : c * φ - b < φ)
    (h5 : 1 < a * φ - b → c * φ - b < 1)
    (h1' : -φ < a' * φ - b') (h2' : a' * φ - b' < φ + 1) (h3' : 0 ≤ c' * φ - b')
    (h4' : c' * φ - b' < φ) (h5' : 1 < a' * φ - b' → c' * φ - b' < 1) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hφ := goldenRatio_bounds
  obtain ⟨p, rfl⟩ : ∃ p, b = b' + p := ⟨b - b', by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, c = c' + q := ⟨c - c', by ring⟩
  obtain rfl : a = a' - p - q := by linarith
  push_cast at h1 h2 h3 h4 h5
  have hp1 : p < 2 := by
    by_contra hc
    have : (2 : ℝ) ≤ p := by exact_mod_cast not_lt.mp hc
    nlinarith
  have hp2 : -2 < p := by
    by_contra hc
    have : (p : ℝ) ≤ -2 := by exact_mod_cast not_lt.mp hc
    nlinarith
  have hsq := goldenRatio_sq'
  have hX1 : -φ < (q : ℝ) * φ - p := by linarith
  have hX2 : (q : ℝ) * φ - p < φ := by linarith
  have hY1 : -(2 * φ + 1) < ((p : ℝ) + q) * φ + p := by linarith
  have hY2 : ((p : ℝ) + q) * φ + p < 2 * φ + 1 := by linarith
  have hq3 : (q : ℝ) * φ ^ 2 = q * φ + q := by rw [hsq]; ring
  have hm1 := mul_lt_mul_of_pos_right hX2 Real.goldenRatio_pos
  have hm2 := mul_lt_mul_of_pos_right hX1 Real.goldenRatio_pos
  have e1 : ((q : ℝ) * φ - p) * φ = q * φ ^ 2 - p * φ := by ring
  have e2 : φ * φ = φ ^ 2 := by ring
  have e3 : -φ * φ = -φ ^ 2 := by ring
  rw [e1, e2, hq3, hsq] at hm1
  rw [e1, e3, hq3, hsq] at hm2
  have key1 : (q : ℝ) * (3 * φ + 1) < 4 * φ + 2 := by linarith
  have key2 : -(4 * φ + 2) < (q : ℝ) * (3 * φ + 1) := by linarith
  have hq1 : q < 2 := by
    by_contra hc
    have : (2 : ℝ) ≤ q := by exact_mod_cast not_lt.mp hc
    nlinarith
  have hq2 : -2 < q := by
    by_contra hc
    have : (q : ℝ) ≤ -2 := by exact_mod_cast not_lt.mp hc
    nlinarith
  clear hm1 hm2 key1 key2 hq3 e1 e2 e3 hX1 hX2 hY1 hY2
  interval_cases p <;> interval_cases q <;> push_cast at h1 h2 h3 h4 h5 ⊢
  all_goals first
    | (refine ⟨?_, ?_, ?_⟩ <;> omega)
    | (exfalso; linarith)
    | (exfalso; have := h5' (by linarith); linarith)
    | (exfalso; have := h5 (by linarith); linarith)

/- The floor `⌊nφ⌋` of a multiple of the golden ratio, with strict inequality for `n ≥ 1`. -/
private theorem floor_mul_spec (n : ℕ) :
    (⌊(n : ℝ) * φ⌋ : ℝ) ≤ n * φ ∧ (n : ℝ) * φ < ⌊(n : ℝ) * φ⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem floor_mul_lt {n : ℕ} (hn : 1 ≤ n) : (⌊(n : ℝ) * φ⌋ : ℝ) < n * φ := by
  refine (Int.floor_le _).lt_of_ne fun h => ?_
  have hirr := Real.goldenRatio_irrational.intCast_mul (m := (n : ℤ)) (by omega)
  push_cast at hirr
  exact hirr.ne_int _ h.symm

/- A real number in `(0, 2)` that is an integer multiple of `φ`-free integer data: an integer `z`
with `0 < z * φ < 2 * φ` is `1`. -/
private theorem int_eq_one_of_bounds {z : ℤ} (h1 : (0 : ℝ) < z) (h2 : (z : ℝ) < 2) : z = 1 := by
  have : 0 < z := by exact_mod_cast h1
  have : z < 2 := by exact_mod_cast h2
  omega

private theorem int_eq_zero_of_bounds {z : ℤ} (h1 : (-1 : ℝ) < z) (h2 : (z : ℝ) < 1) : z = 0 := by
  have : -1 < z := by exact_mod_cast h1
  have : z < 1 := by exact_mod_cast h2
  omega

/- `R₁`, forward: a window point with `t ∈ (1, φ + 1)` and `s ∈ [0, 1)` gives a term of
`V₀(1, 2, 1)`. -/
private theorem conv_one_fwd {a b c : ℤ} (hb : 0 ≤ b) (ht1 : 1 < a * φ - b)
    (ht2 : a * φ - b < φ + 1)
    (hs1 : 0 ≤ c * φ - b) (hs2 : c * φ - b < 1) : a + b + c ∈ beattySet₀ 1 2 1 := by
  have hφ := goldenRatio_bounds
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hc : 0 ≤ c := by
    by_contra hc
    have : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    nlinarith
  have hfl : ⌊((c.toNat : ℕ) : ℝ) * φ⌋ = b := by
    rw [Int.floor_eq_iff]
    have : ((c.toNat : ℕ) : ℝ) = c := by exact_mod_cast Int.toNat_of_nonneg hc
    rw [this]
    constructor <;> linarith
  have hac : a - c = 1 := int_eq_one_of_bounds (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨c.toNat, ?_⟩
  simp only [generalizedBeatty, hfl, Int.toNat_of_nonneg hc]
  omega

private theorem conv_one_bwd (n : ℕ) :
    let a : ℤ := n + 1; let b : ℤ := ⌊(n : ℝ) * φ⌋; let c : ℤ := n
    a + b + c = generalizedBeatty 1 2 1 n ∧ 1 < a * φ - b ∧ a * φ - b < φ + 1 ∧
      0 ≤ c * φ - b ∧ c * φ - b < 1 := by
  intro a b c
  obtain ⟨h1, h2⟩ := floor_mul_spec n
  have hφ := goldenRatio_bounds
  refine ⟨by simp only [generalizedBeatty, a, b, c]; ring, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, b, c] <;> push_cast <;> nlinarith

/- `R₁₀`, forward: `t ∈ (-φ, 1 - φ)` gives a term of `V(1, 2, -1)`. -/
private theorem conv_ten_fwd {a b c : ℤ} (ha : 0 ≤ a) (ht1 : -φ < a * φ - b)
    (ht2 : a * φ - b < 1 - φ) (hs1 : 0 ≤ c * φ - b) (hs2 : c * φ - b < φ) :
    a + b + c ∈ beattySet 1 2 (-1) := by
  have hφ := goldenRatio_bounds
  have hfl : ⌊(((a + 1).toNat : ℕ) : ℝ) * φ⌋ = b := by
    rw [Int.floor_eq_iff]
    have : (((a + 1).toNat : ℕ) : ℝ) = a + 1 := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ a + 1)
    rw [this]
    constructor <;> linarith
  have hca : c - a = 1 := int_eq_one_of_bounds (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨(a + 1).toNat, by omega, ?_⟩
  simp only [generalizedBeatty, hfl, Int.toNat_of_nonneg (by omega : 0 ≤ a + 1)]
  omega

private theorem conv_ten_bwd {n : ℕ} (hn : 1 ≤ n) :
    let a : ℤ := n - 1; let b : ℤ := ⌊(n : ℝ) * φ⌋; let c : ℤ := n
    a + b + c = generalizedBeatty 1 2 (-1) n ∧ -φ < a * φ - b ∧ a * φ - b < 1 - φ ∧
      0 ≤ c * φ - b ∧ c * φ - b < 1 := by
  intro a b c
  obtain ⟨h1, h2⟩ := floor_mul_spec n
  have h0 := floor_mul_lt hn
  have hφ := goldenRatio_bounds
  refine ⟨by simp only [generalizedBeatty, a, b, c]; ring, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, b, c] <;> push_cast <;> nlinarith

/- `R₀₀.₀`, forward: `t ∈ (1 - φ, 1)` and `s ∈ [0, 1)` give a term of `V₀(1, 2, 0)`. -/
private theorem conv_zzz_fwd {a b c : ℤ} (hb : 0 ≤ b) (ht1 : 1 - φ < a * φ - b)
    (ht2 : a * φ - b < 1) (hs1 : 0 ≤ c * φ - b) (hs2 : c * φ - b < 1) :
    a + b + c ∈ beattySet₀ 1 2 0 := by
  have hφ := goldenRatio_bounds
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hc : 0 ≤ c := by
    by_contra hc
    have : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    nlinarith
  have hfl : ⌊((c.toNat : ℕ) : ℝ) * φ⌋ = b := by
    rw [Int.floor_eq_iff]
    have : ((c.toNat : ℕ) : ℝ) = c := by exact_mod_cast Int.toNat_of_nonneg hc
    rw [this]
    constructor <;> linarith
  have hac : a - c = 0 := int_eq_zero_of_bounds (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨c.toNat, ?_⟩
  simp only [generalizedBeatty, hfl, Int.toNat_of_nonneg hc]
  omega

private theorem conv_zzz_bwd (n : ℕ) :
    let a : ℤ := n; let b : ℤ := ⌊(n : ℝ) * φ⌋; let c : ℤ := n
    a + b + c = generalizedBeatty 1 2 0 n ∧ 1 - φ < a * φ - b ∧ a * φ - b < 1 ∧
      0 ≤ c * φ - b ∧ c * φ - b < 1 := by
  intro a b c
  obtain ⟨h1, h2⟩ := floor_mul_spec n
  have hφ := goldenRatio_bounds
  refine ⟨by simp only [generalizedBeatty, a, b, c]; ring, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, b, c] <;> push_cast <;> nlinarith

/- `R₀₀.₁`, forward: `t ∈ (1 - φ, 1)` and `s ∈ [1, φ)` give a term of `V(3, 1, 1)`. -/
private theorem conv_zzo_fwd {a b c : ℤ} (ha : 0 ≤ a) (ht1 : 1 - φ < a * φ - b)
    (ht2 : a * φ - b < 1) (hs1 : 1 ≤ c * φ - b) (hs2 : c * φ - b < φ) :
    a + b + c ∈ beattySet 3 1 1 := by
  have hφ := goldenRatio_bounds
  have h3 := goldenRatio_sq'
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hca : c - a = 1 := int_eq_one_of_bounds (by push_cast; nlinarith) (by push_cast; nlinarith)
  have hc : (c : ℝ) = a + 1 := by
    have : c = a + 1 := by omega
    exact_mod_cast this
  -- `k = b - a` has `kφ = a - tφ ∈ (a, a + 1)`
  have hk1 : (a : ℝ) < (b - a) * φ := by rw [hc] at hs2; nlinarith
  have hk2 : ((b - a : ℤ) : ℝ) * φ < a + 1 := by push_cast; rw [hc] at hs1; nlinarith
  have hk : 0 < b - a := by
    by_contra hk
    have : ((b - a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hk
    push_cast at this
    nlinarith
  have hfl : ⌊(((b - a).toNat : ℕ) : ℝ) * φ⌋ = a := by
    rw [Int.floor_eq_iff]
    have : (((b - a).toNat : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [this]
    push_cast at hk2 ⊢
    constructor <;> linarith
  refine ⟨(b - a).toNat, by omega, ?_⟩
  simp only [generalizedBeatty, hfl, Int.toNat_of_nonneg hk.le]
  omega

private theorem conv_zzo_bwd {n : ℕ} (hn : 1 ≤ n) :
    let a : ℤ := ⌊(n : ℝ) * φ⌋; let b : ℤ := ⌊(n : ℝ) * φ⌋ + n; let c : ℤ := ⌊(n : ℝ) * φ⌋ + 1
    a + b + c = generalizedBeatty 3 1 1 n ∧ 1 - φ < a * φ - b ∧ a * φ - b < 1 ∧
      1 ≤ c * φ - b ∧ c * φ - b < φ := by
  intro a b c
  obtain ⟨h1, h2⟩ := floor_mul_spec n
  have h0 := floor_mul_lt hn
  have hφ := goldenRatio_bounds
  have h3 := goldenRatio_sq'
  refine ⟨by simp only [generalizedBeatty, a, b, c]; ring, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, b, c] <;> push_cast <;> nlinarith

/- The expansion of `N` read off from any triple in the window: it is the triple of the
expansion. -/
private theorem window_of_triple {N : ℕ} {a' b' c' : ℤ} (hsum : (N : ℤ) = a' + b' + c')
    (h1 : -φ < a' * φ - b') (h2 : a' * φ - b' < φ + 1) (h3 : 0 ≤ c' * φ - b')
    (h4 : c' * φ - b' < φ) (h5 : 1 < a' * φ - b' → c' * φ - b' < 1) :
    ∃ S, IsBasePhiExpansion N S ∧
      ((0 : ℤ) ∈ S → 1 < a' * φ - b') ∧ ((0 : ℤ) ∉ S → a' * φ - b' < 1) ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∈ S → a' * φ - b' < 1 - φ) ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∉ S → 1 - φ < a' * φ - b') ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∉ S → (2 : ℤ) ∈ S → 2 - φ < a' * φ - b') ∧
      ((0 : ℤ) ∉ S → (1 : ℤ) ∉ S → (2 : ℤ) ∉ S → a' * φ - b' < 2 - φ) ∧
      ((-1 : ℤ) ∈ S → 1 ≤ c' * φ - b') ∧ ((-1 : ℤ) ∉ S → c' * φ - b' < 1) := by
  obtain ⟨S, hS⟩ := exists_isBasePhiExpansion N
  obtain ⟨a, b, c, -, -, hs, k1, k2, k3, k4, d0, d0', d1, d1', d2, d2', dm, dm'⟩ := window hS
  have hj : 1 < a * φ - b → c * φ - b < 1 := by
    intro ht
    have h0 : (0 : ℤ) ∈ S := by
      by_contra h
      linarith [d0' h]
    exact dm' fun hm => hS.1 (-1) hm (by simpa using h0)
  obtain ⟨rfl, rfl, rfl⟩ := window_unique (hs.symm.trans hsum) k1 k2 k3 k4 hj h1 h2 h3 h4 h5
  exact ⟨S, hS, d0, d0', d1, d1', d2, d2', dm, dm'⟩

/- A digit `1` at position `0` forces a digit `0` at position `-1`. -/
private theorem not_neg_one_mem {N : ℕ} {S : Finset ℤ} (hS : IsBasePhiExpansion N S)
    (h0 : (0 : ℤ) ∈ S) : (-1 : ℤ) ∉ S :=
  fun hm => hS.1 (-1) hm (by simpa using h0)

set_option linter.unusedVariables false in
/-- **Short end blocks.** Let $\varphi$ be the golden ratio. For integers $p, q, r$ let
$V(p, q, r)$ be the set of the integers $p \lfloor n\varphi \rfloor + qn + r$ with $n \ge 1$, and
$V_0(p, q, r)$ the same set with $n \ge 0$. Then for every natural number $N \ge 1$:
some base phi expansion of $N$ has digit $1$ at position $0$ if and only if
$N \in V_0(1, 2, 1)$; some base phi expansion of $N$ has digits $1, 0$ at positions $1, 0$ if
and only if $N \in V(1, 2, -1)$; some base phi expansion of $N$ has digits $0, 0, 0$ at
positions $1, 0, -1$ if and only if $N \in V_0(1, 2, 0)$; and some base phi expansion of $N$
has digits $0, 0, 1$ at positions $1, 0, -1$ if and only if $N \in V(3, 1, 1)$.

In the paper's notation: $R_1 = V_0(1, 2, 1)$, $R_{10} = V(1, 2, -1)$,
$R_{00 \cdot 0} = V_0(1, 2, 0)$ and $R_{00 \cdot 1} = V(3, 1, 1)$, on the numbers $N \ge 1$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 6 (`integers-2024-A24-thm-6`). -/
@[nolint unusedArguments]
public theorem basePhi_short_end_blocks (N : ℕ) (hN : 1 ≤ N) :
    (N ∈ basePhiOccurrences 0 [1] ↔ (N : ℤ) ∈ beattySet₀ 1 2 1) ∧
    (N ∈ basePhiOccurrences 1 [1, 0] ↔ (N : ℤ) ∈ beattySet 1 2 (-1)) ∧
    (N ∈ basePhiOccurrences 1 [0, 0, 0] ↔ (N : ℤ) ∈ beattySet₀ 1 2 0) ∧
    (N ∈ basePhiOccurrences 1 [0, 0, 1] ↔ (N : ℤ) ∈ beattySet 3 1 1) := by
  have hφ := goldenRatio_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨S, hS, hblk⟩
    obtain ⟨a, b, c, -, hb, hsum, -, ht2, hs1, -, d0, -, -, -, -, -, -, dm'⟩ := window hS
    have h0 : (0 : ℤ) ∈ S := by simpa [HasDigitBlock] using hblk
    rw [hsum]
    exact conv_one_fwd hb (d0 h0) ht2 hs1 (dm' (not_neg_one_mem hS h0))
  · rintro ⟨n, hn⟩
    obtain ⟨e, t1, t2, s1, s2⟩ := conv_one_bwd n
    obtain ⟨S, hS, d0, d0', -⟩ := window_of_triple (N := N) (by rw [← hn, ← e])
      (by linarith) t2 s1 (by linarith) (fun _ => s2)
    refine ⟨S, hS, ?_⟩
    have : (0 : ℤ) ∈ S := by
      by_contra h
      linarith [d0' h]
    simpa [HasDigitBlock] using this
  · rintro ⟨S, hS, hblk⟩
    obtain ⟨a, b, c, ha, -, hsum, ht1, -, hs1, hs2, -, -, d1, -, -, -, -, -⟩ := window hS
    have h : (1 : ℤ) ∈ S ∧ (0 : ℤ) ∉ S := by simpa [HasDigitBlock] using hblk
    rw [hsum]
    exact conv_ten_fwd ha ht1 (d1 h.2 h.1) hs1 hs2
  · rintro ⟨n, hn1, hn⟩
    obtain ⟨e, t1, t2, s1, s2⟩ := conv_ten_bwd hn1
    obtain ⟨S, hS, d0, d0', d1, d1', -⟩ := window_of_triple (N := N) (by rw [hn, ← e]) t1
      (by linarith) s1 (by linarith) (fun h => by linarith)
    refine ⟨S, hS, ?_⟩
    have h0 : (0 : ℤ) ∉ S := fun h => by linarith [d0 h]
    have h1 : (1 : ℤ) ∈ S := by
      by_contra h
      linarith [d1' h0 h]
    simpa [HasDigitBlock] using ⟨h1, h0⟩
  · rintro ⟨S, hS, hblk⟩
    obtain ⟨a, b, c, -, hb, hsum, -, -, hs1, -, -, d0', -, d1', -, -, -, dm'⟩ := window hS
    have h : (1 : ℤ) ∉ S ∧ (0 : ℤ) ∉ S ∧ (-1 : ℤ) ∉ S := by simpa [HasDigitBlock] using hblk
    rw [hsum]
    exact conv_zzz_fwd hb (d1' h.2.1 h.1) (d0' h.2.1) hs1 (dm' h.2.2)
  · rintro ⟨n, hn⟩
    obtain ⟨e, t1, t2, s1, s2⟩ := conv_zzz_bwd n
    obtain ⟨S, hS, d0, d0', d1, d1', -, -, dm, dm'⟩ := window_of_triple (N := N)
      (by rw [← hn, ← e]) (by linarith) (by linarith) s1 (by linarith) (fun h => by linarith)
    refine ⟨S, hS, ?_⟩
    have h0 : (0 : ℤ) ∉ S := fun h => by linarith [d0 h]
    have h1 : (1 : ℤ) ∉ S := fun h => by linarith [d1 h0 h]
    have hm : (-1 : ℤ) ∉ S := fun h => by linarith [dm h]
    simpa [HasDigitBlock] using ⟨h1, h0, hm⟩
  · rintro ⟨S, hS, hblk⟩
    obtain ⟨a, b, c, ha, -, hsum, -, -, -, hs2, -, d0', -, d1', -, -, dm, -⟩ := window hS
    have h : (1 : ℤ) ∉ S ∧ (0 : ℤ) ∉ S ∧ (-1 : ℤ) ∈ S := by simpa [HasDigitBlock] using hblk
    rw [hsum]
    exact conv_zzo_fwd ha (d1' h.2.1 h.1) (d0' h.2.1) (dm h.2.2) hs2
  · rintro ⟨n, hn1, hn⟩
    obtain ⟨e, t1, t2, s1, s2⟩ := conv_zzo_bwd hn1
    obtain ⟨S, hS, d0, d0', d1, d1', -, -, dm, dm'⟩ := window_of_triple (N := N)
      (by rw [hn, ← e]) (by linarith) (by linarith) (by linarith) s2 (fun h => by linarith)
    refine ⟨S, hS, ?_⟩
    have h0 : (0 : ℤ) ∉ S := fun h => by linarith [d0 h]
    have h1 : (1 : ℤ) ∉ S := fun h => by linarith [d1 h0 h]
    have hm : (-1 : ℤ) ∈ S := by
      by_contra h
      linarith [dm' h]
    simpa [HasDigitBlock] using ⟨h1, h0, hm⟩

end

end MetaMathlibExt
