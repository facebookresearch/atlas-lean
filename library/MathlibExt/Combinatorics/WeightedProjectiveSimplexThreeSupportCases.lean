/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPEighthThreeSupportedFamilyIsNotIdp
import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPIdpReflexiveFloorCharacterization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Zify

/-!
# Cases (i)–(vii) of the three-supported classification

For each support triple `threeSupportFamily c 0 0 x` with `c < 7` and positive multiplicities
`x`, the weighted simplex of the expanded weight list is reflexive and has the integer
decomposition property.

Reflexivity is the divisibility criterion `isReflexive_weightedSimplexList_iff`. For the integer
decomposition property we use the floor criterion `idp_reflexive_floor_characterization`. For a
support value `M = r t`, the height of `b < M` in that criterion is
`(b + ∑ k, x k * (b * r k % M)) / M`, and the floor differences for `c ≤ b` are additive when no
residue `c * r k % M` exceeds `b * r k % M`. It therefore suffices that every `b` of height at
least two dominates, residue by residue, a smaller positive `c`; an induction on `b` then
produces a dominated `c` of height one.

The support value `1` imposes no condition. For every other support value `M` of the seven
families, the residues `r k % M` have one of two shapes. Either they are `P`, with multiplicity
`y`, and `0`, and `M = 1 + y * P`; then `c = 1` works. Or they are `P`, with multiplicity `y`,
`l * Q`, with multiplicity `z`, and `0`, where `Q = 1 + y * P`, `L = 1 + l * z`, `M = Q * L`,
and `P % L` is `0`, `1` or `l`. Then, writing `b = L * m + g` with `g < L`, one of `1`, `L`,
`g` and `L * y * a + 1`, for some `a ≤ m / y`, works.

The source treats types (i), (ii) and (iv) through affine free sums; here all seven types go
through the floor criterion.

## References

* [Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices* (Theorem 9, pp. 9–10, proved
  in §5; Theorem 4, p. 6)][braun2024integer]
-/

namespace MetaMathlibExt

/-! ### Residue arithmetic for one and two weights -/

/-- A remainder is determined by any division identity with a small remainder. -/
private theorem mod_eq_of_add_mul {n b m d : ℕ} (h : m + b * d = n) (hm : m < b) :
    n % b = m :=
  ((Nat.div_mod_unique (by omega)).mpr ⟨h, hm⟩).2

/-- If `M = 1 + y * u` and `b < M` has height at least two for the weight `u` with
multiplicity `y`, then the residue of `b * u` is at least `u`. -/
private theorem one_weight_le_mod {M u y b : ℕ} (hM : M = 1 + y * u) (hb : b < M)
    (h : 2 * M ≤ b + y * (b * u % M)) : u ≤ b * u % M := by
  by_contra hlt
  have h1 : y * (b * u % M) + y ≤ y * u := by
    have := Nat.mul_le_mul_left y (show b * u % M + 1 ≤ u by omega)
    simpa [Nat.mul_add] using this
  omega

/-- For `1 ≤ g < L` and `l < L`, if `P % L` is `0`, `1` or `l` and `g * l % L ≥ l`, then
splitting `g * P` as
`P + (g - 1) * P` produces no carry in the floors modulo `L`. -/
private theorem mul_div_le_add_of_mod {P L l g : ℕ} (hlL : l < L)
    (hρ : P % L = 0 ∨ P % L = 1 ∨ P % L = l) (hg1 : 1 ≤ g) (hg : g < L)
    (he : l ≤ g * l % L) :
    g * P / L ≤ P / L + (g - 1) * P / L := by
  have hL : 0 < L := by omega
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, one_mul, Nat.add_comm, Nat.add_div hL]
  have hcarry : ¬L ≤ P % L + k * P % L := by
    rw [← Nat.mul_mod_mod k P L]
    rcases hρ with h | h | h <;> rw [h]
    · simp only [mul_zero, Nat.zero_mod, add_zero, not_le]
      exact hL
    · rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro hle
      have hmod := Nat.add_mod (k * l) l L
      rw [show k * l + l = (k + 1) * l by ring, Nat.mod_eq_of_lt hlL] at hmod
      have hlt : k * l % L < L := Nat.mod_lt _ hL
      rw [Nat.mod_eq_sub_mod (show k * l % L + l ≥ L by omega),
        Nat.mod_eq_of_lt (show k * l % L + l - L < L by omega)] at hmod
      omega
  simp [hcarry]

/-- The residue of the second weight `l * Q` modulo `Q * L` only depends on `c % L`. -/
private theorem second_residue_eq (Q L l c : ℕ) :
    c * (l * Q) % (Q * L) = Q * (c % L * l % L) := by
  rw [show c * (l * Q) = Q * (c * l) by ring, Nat.mul_mod_mul_left, Nat.mod_mul_mod]

/-- A residue `g < L` of height at least two for the weight `l` with multiplicity `z`,
where `L = 1 + l * z`, satisfies `g * l % L ≥ l` and `g ≥ 2`. -/
private theorem second_part_bounds {l z L g : ℕ} (hL : 1 + l * z = L) (hz : 1 ≤ z) (hg : g < L)
    (h : 2 * L ≤ g + z * (g * l % L)) : l ≤ g * l % L ∧ 2 ≤ g := by
  have hlz : l ≤ l * z := Nat.le_mul_of_pos_right l (by omega)
  have hlL : l < L := by omega
  refine ⟨one_weight_le_mod (by rw [← hL]; ring) hg h, ?_⟩
  rcases Nat.lt_or_ge g 2 with h2 | h2
  · interval_cases g
    · simp at h
      omega
    · rw [one_mul, Nat.mod_eq_of_lt hlL, Nat.mul_comm z l] at h
      omega
  · exact h2

/-- The candidate step when the first residue of `b = L * m + g` does not wrap around. -/
private theorem step_of_no_wrap {P l z Q L m g μ k : ℕ} (hP : 1 ≤ P) (hz : 1 ≤ z)
    (hL : 1 + l * z = L) (hLQ : L * P < Q * L) (hg : g < L)
    (hf : (L * m + g) * P % (Q * L) = L * μ + g * P)
    (hred : 2 * L ≤ k * L + g + z * (g * l % L))
    (hk2 : 2 ≤ k → P ≤ μ ∧ 2 ≤ m) (hk1 : 1 ≤ k → 1 ≤ m) :
    ∃ c, 1 ≤ c ∧ c < L * m + g ∧ c * P % (Q * L) ≤ (L * m + g) * P % (Q * L) ∧
      c * (l * Q) % (Q * L) ≤ Q * (g * l % L) := by
  have hlz : l ≤ l * z := Nat.le_mul_of_pos_right l (by omega)
  have hlL : l < L := by omega
  have hLpos : 0 < L := by omega
  have hPQL : P < Q * L := lt_of_le_of_lt (Nat.le_mul_of_pos_left P hLpos) hLQ
  have hgP : g * P < L * P := Nat.mul_lt_mul_of_pos_right hg hP
  rw [hf]
  by_cases hY2 : 2 * L ≤ g + z * (g * l % L)
  · obtain ⟨hel, hg2⟩ := second_part_bounds hL hz hg hY2
    refine ⟨1, le_rfl, by omega, ?_, ?_⟩
    · rw [one_mul, Nat.mod_eq_of_lt hPQL]
      have := Nat.le_mul_of_pos_left P (show 0 < g by omega)
      omega
    · rw [second_residue_eq, Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_eq_of_lt hlL]
      exact Nat.mul_le_mul_left Q hel
  · by_cases h2 : 2 ≤ k
    · obtain ⟨hPμ, hm2⟩ := hk2 h2
      have hLm : 2 * L ≤ L * m := by
        rw [Nat.mul_comm 2 L]
        exact Nat.mul_le_mul_left L hm2
      refine ⟨L, by omega, by omega, ?_, ?_⟩
      · rw [Nat.mod_eq_of_lt hLQ]
        have := Nat.mul_le_mul_left L hPμ
        omega
      · rw [second_residue_eq]
        simp
    · have hkL : k * L ≤ 1 * L := Nat.mul_le_mul_right L (by omega)
      have hk1' : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          simp at hred
          omega
        · exact h0
      have hg1 : 1 ≤ g := by
        rcases Nat.eq_zero_or_pos g with h0 | h0
        · subst h0
          simp at hred
          omega
        · exact h0
      have hLm : L ≤ L * m := Nat.le_mul_of_pos_right L (hk1 hk1')
      refine ⟨g, hg1, by omega, ?_, ?_⟩
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [second_residue_eq, Nat.mod_eq_of_lt hg]

/-- The candidate step when the first residue of `b = L * (y * α) + g` wraps around. -/
private theorem step_of_wrap {P y l z Q L α g φ : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hQ : 1 + y * P = Q) (hL : 1 + l * z = L) (hρ : P % L = 0 ∨ P % L = 1 ∨ P % L = l)
    (hg : g < L) (hαpos : 1 ≤ α) (hφ : φ + α * L = g * P)
    (hf : (L * (y * α) + g) * P % (Q * L) = φ)
    (hY : 2 * L ≤ g + z * (g * l % L)) :
    ∃ c, 1 ≤ c ∧ c < L * (y * α) + g ∧ c * P % (Q * L) ≤ (L * (y * α) + g) * P % (Q * L) ∧
      c * (l * Q) % (Q * L) ≤ Q * (g * l % L) := by
  have hlz : l ≤ l * z := Nat.le_mul_of_pos_right l (by omega)
  have hlL : l < L := by omega
  have hLpos : 0 < L := by omega
  obtain ⟨hel, hg2⟩ := second_part_bounds hL hz hg hY
  rw [hf]
  have hcv (α' : ℕ) : (L * y * α' + 1) * (l * Q) % (Q * L) = Q * l := by
    rw [second_residue_eq, show L * y * α' + 1 = 1 + L * (y * α') by ring,
      Nat.add_mul_mod_self_left, Nat.one_mod_eq_one.mpr (by omega), one_mul,
      Nat.mod_eq_of_lt hlL]
  have hcu (α' ψ : ℕ) (hψ : ψ + α' * L = P) : (L * y * α' + 1) * P % (Q * L) = ψ := by
    apply mod_eq_of_add_mul (d := α')
    · zify at hψ hQ ⊢
      linear_combination hψ - (L * α' : ℤ) * hQ
    · have : P < Q := by
        have := Nat.le_mul_of_pos_left P (show 0 < y by omega)
        omega
      have := Nat.le_mul_of_pos_right Q hLpos
      omega
  have hyα : L ≤ L * (y * α) := Nat.le_mul_of_pos_right L (Nat.mul_pos (by omega) hαpos)
  rw [← Nat.mul_assoc] at hyα ⊢
  by_cases hαL : α * L ≤ P
  · obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ + α * L = P := ⟨P - α * L, by omega⟩
    refine ⟨L * y * α + 1, by omega, by omega, ?_, ?_⟩
    · rw [hcu α ψ hψ]
      have := Nat.le_mul_of_pos_left P (show 0 < g by omega)
      omega
    · rw [hcv]
      exact Nat.mul_le_mul_left Q hel
  · push Not at hαL
    have hα'L : P / L * L ≤ P := Nat.div_mul_le_self P L
    have hα'lt : P / L < α := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_right L h
      omega
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ + P / L * L = P := ⟨P - P / L * L, by omega⟩
    refine ⟨L * y * (P / L) + 1, by omega, ?_, ?_, ?_⟩
    · have h1 : L * y * (P / L) + L * y ≤ L * y * α := by
        have := Nat.mul_le_mul_left (L * y) (show P / L + 1 ≤ α from hα'lt)
        rwa [Nat.mul_add, Nat.mul_one] at this
      have h2 : L ≤ L * y := Nat.le_mul_of_pos_right L (by omega)
      omega
    · rw [hcu _ ψ hψ]
      have h1 : α ≤ g * P / L := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
      have h2 := mul_div_le_add_of_mod hlL hρ (by omega) hg hel
      have h3 : (g - 1) * P / L * L ≤ (g - 1) * P := Nat.div_mul_le_self _ _
      have h4 : (g - 1) * P + P = g * P := by
        obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      have h5 : α * L ≤ P / L * L + (g - 1) * P / L * L := by
        have := Nat.mul_le_mul_right L (h1.trans h2)
        rwa [Nat.add_mul] at this
      omega
    · rw [hcv]
      exact Nat.mul_le_mul_left Q hel

/-- With `Q = 1 + y * P`, the residue of `(L * (y * α + β) + g) * P` modulo `Q * L` is
`L * (β * P - α) + g * P` when `β < y`, `α ≤ β * P` and `g < L`. -/
private theorem first_residue_of_pos {P y Q L α β g δ : ℕ} (hQ : 1 + y * P = Q) (hβy : β < y)
    (hg : g < L) (hδ : δ + α = β * P) :
    (L * (y * α + β) + g) * P % (Q * L) = L * δ + g * P := by
  have hδP : δ + P ≤ y * P := by
    have := Nat.mul_le_mul_right P (show β + 1 ≤ y by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  apply mod_eq_of_add_mul (d := α)
  · zify at hδ hQ ⊢
    linear_combination (L : ℤ) * hδ - (L * α : ℤ) * hQ
  · have h1 := Nat.mul_le_mul_left L hδP
    have h2 : g * P + P ≤ L * P := by
      have := Nat.mul_le_mul_right P (show g + 1 ≤ L by omega)
      rwa [Nat.add_mul, one_mul] at this
    have h3 : Q * L = L + L * (y * P) := by rw [← hQ]; ring
    rw [Nat.mul_add] at h1
    omega

/-- With `Q = 1 + y * P`, the residue of `(L * (y * α) + g) * P` modulo `Q * L` is
`L * (Q - α) + g * P` when `1 ≤ α ≤ Q` and `g * P < α * L`. -/
private theorem first_residue_of_no_wrap {P y Q L α g ε : ℕ} (hQ : 1 + y * P = Q) (hαpos : 1 ≤ α)
    (hw : g * P < α * L) (hε : ε + α = Q) :
    (L * (y * α) + g) * P % (Q * L) = L * ε + g * P := by
  obtain ⟨α₁, rfl⟩ : ∃ α₁, α = α₁ + 1 := ⟨α - 1, by omega⟩
  apply mod_eq_of_add_mul (d := α₁)
  · zify at hε hQ ⊢
    linear_combination (L : ℤ) * hε - (L : ℤ) * ((α₁ : ℤ) + 1) * hQ
  · have : L * ε + L * (α₁ + 1) = Q * L := by rw [← hε]; ring
    linarith [Nat.mul_comm (α₁ + 1) L]

/-- With `Q = 1 + y * P`, the residue of `(L * (y * α) + g) * P` modulo `Q * L` is
`g * P - α * L` when `α * L ≤ g * P`, `g < L` and `P < Q`. -/
private theorem first_residue_of_wrap {P y Q L α g φ : ℕ} (hQ : 1 + y * P = Q) (hg : g < L)
    (hPQ : P < Q) (hφ : φ + α * L = g * P) :
    (L * (y * α) + g) * P % (Q * L) = φ := by
  apply mod_eq_of_add_mul (d := α)
  · zify at hφ hQ ⊢
    linear_combination hφ - (L * α : ℤ) * hQ
  · have h1 : g * P ≤ L * P := Nat.mul_le_mul_right P hg.le
    have h2 : L * P < L * Q := Nat.mul_lt_mul_of_pos_left hPQ (by omega)
    have h3 : L * Q = Q * L := Nat.mul_comm L Q
    omega

/-- With two weights: let `Q = 1 + y * P`, `L = 1 + l * z` and `M = Q * L`, and suppose that
`P % L` is `0`, `1` or `l`. Every `b < M` of height at least two for the weights `P`, with
multiplicity `y`, and `l * Q`, with multiplicity `z`, dominates some smaller positive `c`. -/
private theorem two_weight_dominates {P y l z b : ℕ} (hP : 1 ≤ P) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hρ : P % (1 + l * z) = 0 ∨ P % (1 + l * z) = 1 ∨ P % (1 + l * z) = l)
    (hbM : b < (1 + y * P) * (1 + l * z))
    (hH : 2 * ((1 + y * P) * (1 + l * z)) ≤ b + y * (b * P % ((1 + y * P) * (1 + l * z))) +
      z * (b * (l * (1 + y * P)) % ((1 + y * P) * (1 + l * z)))) :
    ∃ c, 1 ≤ c ∧ c < b ∧
      c * P % ((1 + y * P) * (1 + l * z)) ≤ b * P % ((1 + y * P) * (1 + l * z)) ∧
      c * (l * (1 + y * P)) % ((1 + y * P) * (1 + l * z)) ≤
        b * (l * (1 + y * P)) % ((1 + y * P) * (1 + l * z)) := by
  generalize hQ : 1 + y * P = Q at *
  generalize hL : 1 + l * z = L at *
  have hyP : P ≤ y * P := Nat.le_mul_of_pos_left P (by omega)
  have hPQ : P < Q := by omega
  have hQpos : 0 < Q := by omega
  have hLpos : 0 < L := by
    have : l ≤ l * z := Nat.le_mul_of_pos_right l (by omega)
    omega
  have hLQ : L * P < Q * L := by
    have := Nat.mul_lt_mul_of_pos_left hPQ hLpos
    linarith [Nat.mul_comm Q L]
  obtain ⟨m, g, hg, rfl⟩ : ∃ m g, g < L ∧ b = L * m + g :=
    ⟨b / L, b % L, Nat.mod_lt _ hLpos, (Nat.div_add_mod b L).symm⟩
  have hbL : (L * m + g) % L = g := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
  rw [second_residue_eq, hbL] at hH
  rw [second_residue_eq Q L l (L * m + g), hbL]
  obtain ⟨α, β, hβ, rfl⟩ : ∃ α β, β < y ∧ m = y * α + β :=
    ⟨m / y, m % y, Nat.mod_lt _ (by omega), (Nat.div_add_mod m y).symm⟩
  have hmQ : y * α + β < Q :=
    Nat.lt_of_mul_lt_mul_left (a := L) (by linarith [Nat.mul_comm Q L])
  have hαP : α ≤ P := Nat.le_of_mul_le_mul_left (show y * α ≤ y * P by omega) (by omega)
  rcases Nat.eq_zero_or_pos β with hβ0 | hβpos
  · subst hβ0
    rw [Nat.add_zero] at hH hmQ ⊢
    rcases Nat.eq_zero_or_pos α with hα0 | hαpos
    · -- `b = g`
      subst hα0
      have hf : (L * (y * 0) + g) * P % (Q * L) = L * 0 + g * P := by
        rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_add]
        exact Nat.mod_eq_of_lt (lt_trans (Nat.mul_lt_mul_of_pos_right hg hP) hLQ)
      rw [hf] at hH
      refine step_of_no_wrap (k := 0) hP hz hL hLQ hg hf ?_ (by omega) (by omega)
      have hid : L * (y * 0) + g + y * (L * 0 + g * P) + z * (Q * (g * l % L)) =
          Q * (0 * L + g + z * (g * l % L)) := by
        zify at hQ ⊢
        linear_combination (g : ℤ) * hQ
      rw [hid] at hH
      exact Nat.le_of_mul_le_mul_left (by linarith) hQpos
    · by_cases hw : g * P < α * L
      · obtain ⟨ε, hε⟩ : ∃ ε, ε + α = Q := ⟨Q - α, by omega⟩
        have hf := first_residue_of_no_wrap hQ hαpos hw hε
        rw [hf] at hH
        refine step_of_no_wrap (k := y) hP hz hL hLQ hg hf ?_ (fun h2 => ⟨?_, ?_⟩)
          (fun _ => Nat.mul_pos (by omega) hαpos)
        · have hid : L * (y * α) + g + y * (L * ε + g * P) + z * (Q * (g * l % L)) =
              Q * (y * L + g + z * (g * l % L)) := by
            zify at hε hQ ⊢
            linear_combination (y * L : ℤ) * hε + (g : ℤ) * hQ
          rw [hid] at hH
          exact Nat.le_of_mul_le_mul_left (by linarith) hQpos
        · have := Nat.mul_le_mul_right P h2
          omega
        · have := Nat.mul_le_mul_right α h2
          omega
      · push Not at hw
        obtain ⟨φ, hφ⟩ : ∃ φ, φ + α * L = g * P := ⟨g * P - α * L, by omega⟩
        have hf := first_residue_of_wrap hQ hg hPQ hφ
        rw [hf] at hH
        refine step_of_wrap hy hz hQ hL hρ hg hαpos hφ hf ?_
        have hid : L * (y * α) + g + y * φ + z * (Q * (g * l % L)) =
            Q * (g + z * (g * l % L)) := by
          zify at hφ hQ ⊢
          linear_combination (y : ℤ) * hφ + (g : ℤ) * hQ
        rw [hid] at hH
        exact Nat.le_of_mul_le_mul_left (by linarith) hQpos
  · have hαP' : α < P := Nat.lt_of_mul_lt_mul_left (a := y) (by omega)
    have hβP : P ≤ β * P := Nat.le_mul_of_pos_left P hβpos
    obtain ⟨δ, hδ⟩ : ∃ δ, δ + α = β * P := ⟨β * P - α, by omega⟩
    have hf := first_residue_of_pos hQ hβ hg hδ
    rw [hf] at hH
    refine step_of_no_wrap (k := β) hP hz hL hLQ hg hf ?_ (fun h2 => ⟨?_, by omega⟩)
      (fun _ => by omega)
    · have hid : L * (y * α + β) + g + y * (L * δ + g * P) + z * (Q * (g * l % L)) =
          Q * (β * L + g + z * (g * l % L)) := by
        zify at hδ hQ ⊢
        linear_combination (y * L : ℤ) * hδ + (L * β + g : ℤ) * hQ
      rw [hid] at hH
      exact Nat.le_of_mul_le_mul_left (by linarith) hQpos
    · have := Nat.mul_le_mul_right P h2
      omega

/-! ### From the floor criterion to a criterion on residues

For support data `r, x` and `M = r t`, assume `M > 0` and `M ∣ 1 + ∑ i, x i * r i`. Put
`R(b) = ∑ k, x k * (b * r k % M)`. For a weight `q j = M` of the expanded list, the height
`b * ((1 + ∑ i ≠ j, q i) / M) - ∑ i ≠ j, b * q i / M` of the floor criterion equals
`(b + R(b)) / M`, and the floor differences are additive when no residue of `c` exceeds the
corresponding residue of `b`. -/

/-- The criterion on residues for the support value `r t`: every `b < r t` of height at least
two dominates, residue by residue, some smaller positive `c`. -/
private def ResidueCriterion {d : ℕ} (r x : Fin d → ℕ) (t : Fin d) : Prop :=
  ∀ b, 1 ≤ b → b < r t → 2 * r t ≤ b + ∑ k, x k * (b * r k % r t) →
    ∃ c, 1 ≤ c ∧ c < b ∧ ∀ k, c * r k % r t ≤ b * r k % r t

/-- Summing a function of the entries of the expanded list weights it by the multiplicities. -/
private theorem sum_get_expandSupport {d : ℕ} (r x : Fin d → ℕ) (f : ℕ → ℕ) :
    ∑ i, f ((expandSupport r x).get i) = ∑ k, x k * f (r k) := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ (expandSupport r x).get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  simp [expandSupport, List.map_flatten, List.sum_flatten, List.sum_ofFn]

/-- Every entry of the expanded list is a support value. -/
private theorem exists_eq_of_mem_expandSupport {d : ℕ} {r x : Fin d → ℕ} {v : ℕ}
    (hv : v ∈ expandSupport r x) : ∃ k, r k = v := by
  obtain ⟨l, hl, hv⟩ := List.mem_flatten.mp hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
  exact ⟨k, (List.mem_replicate.mp hv).2.symm⟩

/-- Floors of multiples are additive when the residue of `c * a` does not exceed that of
`b * a`. -/
private theorem div_sub_div_of_mod_le {a b c M : ℕ} (hM : 0 < M) (hcb : c ≤ b)
    (h : c * a % M ≤ b * a % M) : b * a / M - c * a / M = (b - c) * a / M := by
  have hsplit : b * a = c * a + (b - c) * a := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hcb]
  have hmod : b * a % M = (c * a % M + (b - c) * a % M) % M := by
    rw [hsplit, Nat.add_mod]
  have hlt1 : c * a % M < M := Nat.mod_lt _ hM
  have hlt2 : (b - c) * a % M < M := Nat.mod_lt _ hM
  have hdiv := Nat.add_div (a := c * a) (b := (b - c) * a) hM
  rw [← hsplit] at hdiv
  split_ifs at hdiv with hle
  · rw [Nat.mod_eq_sub_mod hle,
      Nat.mod_eq_of_lt (show c * a % M + (b - c) * a % M - M < M by omega)] at hmod
    omega
  · generalize b * a / M = A at hdiv ⊢
    generalize c * a / M = C at hdiv ⊢
    generalize (b - c) * a / M = D at hdiv ⊢
    omega

/-- Assume `M = r t > 0` and `M ∣ 1 + ∑ i, x i * r i`. The height of the floor criterion
multiplied by `M` is `b + R(b)`. -/
private theorem height_mul_eq {d : ℕ} (r x : Fin d → ℕ) (t : Fin d) (l : List ℕ)
    (hsum : ∀ f : ℕ → ℕ, ∑ i, f (l.get i) = ∑ k, x k * f (r k))
    (hdvd : r t ∣ 1 + ∑ i, x i * r i) (ht : 0 < r t) (j : Fin l.length)
    (hj : l.get j = r t) (b : ℕ) :
    r t * (b * ((1 + ∑ i ∈ Finset.univ.erase j, l.get i) / r t) -
        ∑ i ∈ Finset.univ.erase j, b * l.get i / r t) =
      b + ∑ k, x k * (b * r k % r t) := by
  obtain ⟨s, hs⟩ := hdvd
  have hS : (∑ i ∈ Finset.univ.erase j, l.get i) + r t = ∑ k, x k * r k := by
    have h : (∑ i ∈ Finset.univ.erase j, l.get i) + l.get j = ∑ i, l.get i :=
      Finset.sum_erase_add _ _ (Finset.mem_univ j)
    rw [hj] at h
    rw [h]
    exact hsum id
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      omega
    · exact h0
  obtain ⟨s₁, rfl⟩ : ∃ s₁, s = s₁ + 1 := ⟨s - 1, by omega⟩
  have hquot : (1 + ∑ i ∈ Finset.univ.erase j, l.get i) / r t = s₁ := by
    apply Nat.div_eq_of_eq_mul_right ht
    rw [Nat.mul_add, Nat.mul_one] at hs
    omega
  have hG : (∑ i ∈ Finset.univ.erase j, b * l.get i / r t) + b =
      ∑ k, x k * (b * r k / r t) := by
    have h : (∑ i ∈ Finset.univ.erase j, b * l.get i / r t) + b * l.get j / r t =
        ∑ i, b * l.get i / r t :=
      Finset.sum_erase_add _ _ (Finset.mem_univ j)
    rw [hj, Nat.mul_div_cancel _ ht] at h
    rw [h]
    exact hsum (fun v => b * v / r t)
  have hdm : r t * (∑ k, x k * (b * r k / r t)) + ∑ k, x k * (b * r k % r t) =
      b * ∑ k, x k * r k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := Nat.div_add_mod (b * r k) (r t)
    calc r t * (x k * (b * r k / r t)) + x k * (b * r k % r t)
        = x k * (r t * (b * r k / r t) + b * r k % r t) := by ring
      _ = b * (x k * r k) := by rw [this]; ring
  rw [hquot]
  have hkey : r t * (b * s₁) =
      r t * (∑ i ∈ Finset.univ.erase j, b * l.get i / r t) +
        (b + ∑ k, x k * (b * r k % r t)) := by
    zify at hs hG hdm ⊢
    linear_combination -(b : ℤ) * hs - (r t : ℤ) * hG - hdm
  have hle : ∑ i ∈ Finset.univ.erase j, b * l.get i / r t ≤ b * s₁ :=
    Nat.le_of_mul_le_mul_left (by omega) ht
  rw [Nat.mul_sub, hkey]
  omega

/-- Assume `M = r t > 0` and `M ∣ 1 + ∑ i, x i * r i`, so `M` divides each `b + R(b)`.
Under the residue criterion every positive `b < M` dominates some `c` of height one. -/
private theorem exists_height_one {d : ℕ} {r x : Fin d → ℕ} {t : Fin d}
    (hcls : ResidueCriterion r x t) (hmul : ∀ b, r t ∣ b + ∑ k, x k * (b * r k % r t)) :
    ∀ b, 1 ≤ b → b < r t → ∃ c, 1 ≤ c ∧ c ≤ b ∧
      c + ∑ k, x k * (c * r k % r t) = r t ∧ ∀ k, c * r k % r t ≤ b * r k % r t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb1 hbt
    by_cases h2 : 2 * r t ≤ b + ∑ k, x k * (b * r k % r t)
    · obtain ⟨c', hc'1, hc'b, hdom⟩ := hcls b hb1 hbt h2
      obtain ⟨c, hc1, hcc', hcR, hdom'⟩ := ih c' hc'b hc'1 (by omega)
      exact ⟨c, hc1, by omega, hcR, fun k => (hdom' k).trans (hdom k)⟩
    · obtain ⟨q, hq⟩ := hmul b
      refine ⟨b, hb1, le_rfl, ?_, fun _ => le_rfl⟩
      rcases q with _ | _ | q
      · omega
      · simpa using hq
      · exfalso
        apply h2
        rw [hq]
        have := Nat.mul_le_mul_left (r t) (show 2 ≤ q + 1 + 1 by omega)
        linarith

/-- If every support value divides `1 + ∑ i, x i * r i` and satisfies the criterion on
residues, the simplex of the expanded list is reflexive and has the integer decomposition
property. -/
private theorem reflexive_and_idp_of_residueCriterion {d : ℕ} (r x : Fin d → ℕ) (hr : ∀ k, 1 ≤ r k)
    (hdvd : ∀ k, r k ∣ 1 + ∑ i, x i * r i) (hcls : ∀ t, ResidueCriterion r x t) :
    IsReflexive (weightedSimplexList (expandSupport r x)) ∧
      HasIDP (weightedSimplexList (expandSupport r x)) := by
  have hsum := sum_get_expandSupport r x
  have hmem : ∀ v ∈ expandSupport r x, ∃ k, r k = v := fun _ hv =>
    exists_eq_of_mem_expandSupport hv
  have hlsum : (expandSupport r x).sum = ∑ k, x k * r k := sum_expandSupport r x
  generalize expandSupport r x = l at hsum hmem hlsum ⊢
  have hpos : ∀ i, 1 ≤ l.get i := fun i => by
    obtain ⟨k, hk⟩ := hmem _ (l.get_mem i)
    rw [← hk]
    exact hr k
  have href : IsReflexive (weightedSimplexList l) := by
    refine (isReflexive_weightedSimplexList_iff l fun a ha => ?_).mpr fun a ha => ?_
    · obtain ⟨k, rfl⟩ := hmem a ha
      exact hr k
    · obtain ⟨k, rfl⟩ := hmem a ha
      rw [hlsum]
      exact hdvd k
  refine ⟨href, ?_⟩
  change HasIDP (weightedSimplex l.get)
  rw [idp_reflexive_floor_characterization l.get hpos href]
  intro j b hb1 hbj hheight
  obtain ⟨t, ht⟩ := hmem _ (l.get_mem j)
  have htpos : 0 < r t := hr t
  have hH := height_mul_eq r x t l hsum (hdvd t) htpos j ht.symm
  rw [← ht] at hbj hheight ⊢
  have hmul (c : ℕ) : r t ∣ c + ∑ k, x k * (c * r k % r t) := ⟨_, (hH c).symm⟩
  have h2 : 2 * r t ≤ b + ∑ k, x k * (b * r k % r t) := by
    have := Nat.mul_le_mul_left (r t) hheight
    rw [← hH b]
    linarith
  obtain ⟨c, hc1, hcb, hcR, hdom⟩ := exists_height_one (hcls t) hmul b hb1 hbj
  have hcb' : c < b := by
    rcases Nat.lt_or_ge c b with h | h
    · exact h
    · have : c = b := by omega
      subst this
      omega
  refine ⟨c, hc1, hcb', fun i _ => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hmem _ (l.get_mem i)
    rw [← hk]
    exact div_sub_div_of_mod_le htpos hcb (hdom k)
  · have := hH c
    rw [hcR] at this
    exact (Nat.mul_eq_left htpos.ne').mp this

/-! ### Three support values -/

/-- Three distinct elements of `Fin 3` exhaust it. -/
private theorem fin_three_eq_or {t u w : Fin 3} (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (k : Fin 3) : k = t ∨ k = u ∨ k = w := by
  rw [Ne, Fin.ext_iff] at htu htw huw
  simp only [Fin.ext_iff]
  omega

/-- A sum over `Fin 3`, listed in any order of three distinct elements. -/
private theorem fin_three_sum {t u w : Fin 3} (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (f : Fin 3 → ℕ) : ∑ k, f k = f t + f u + f w := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {t, u, w} := by
    ext k
    simpa using fin_three_eq_or htu htw huw k
  rw [huniv, Finset.sum_insert (by simp [htu, htw]), Finset.sum_insert (by simp [huw]),
    Finset.sum_singleton, Nat.add_assoc]

/-- Residues of multiples only depend on the residue of the factor. -/
private theorem mul_mod_of_mod_eq {a M c v : ℕ} (h : a % M = v) : c * a % M = c * v % M := by
  rw [← Nat.mul_mod_mod, h]

/-- The support value `1` imposes no condition. -/
private theorem residueCriterion_of_eq_one {r x : Fin 3 → ℕ} {t : Fin 3} (ht : r t = 1) :
    ResidueCriterion r x t := by
  intro b hb1 hbt
  omega

/-- A support value `M = 1 + y * P` whose other residues are `P`, with multiplicity `y`, and
`0`. -/
private theorem residueCriterion_one_weight {r x : Fin 3 → ℕ} {t u w : Fin 3} (htu : t ≠ u)
    (htw : t ≠ w) (huw : u ≠ w) {P : ℕ} (hM : r t = 1 + x u * P) (hu : r u % r t = P)
    (hw : r w % r t = 0) : ResidueCriterion r x t := by
  intro b hb1 hbt hH
  have hPM : P < r t := by
    rw [← hu]
    exact Nat.mod_lt _ (by omega)
  rw [fin_three_sum htu htw huw, mul_mod_of_mod_eq (Nat.mod_self (r t)),
    mul_mod_of_mod_eq hu, mul_mod_of_mod_eq hw] at hH
  simp only [Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.add_zero] at hH
  have hle := one_weight_le_mod hM hbt hH
  refine ⟨1, le_rfl, ?_, fun k => ?_⟩
  · by_contra h
    have hb : b = 1 := by omega
    subst hb
    rw [Nat.one_mul, Nat.mod_eq_of_lt hPM] at hH
    omega
  · rcases fin_three_eq_or htu htw huw k with rfl | rfl | rfl
    · simp
    · rw [mul_mod_of_mod_eq hu, mul_mod_of_mod_eq hu, Nat.one_mul, Nat.mod_eq_of_lt hPM]
      exact hle
    · rw [mul_mod_of_mod_eq hw]
      simp

/-- A support value `M = (1 + y * P) * (1 + l * z)` whose other residues are `P`, with
multiplicity `y`, and `l * (1 + y * P)`, with multiplicity `z`. -/
private theorem residueCriterion_two_weight {r x : Fin 3 → ℕ} {t u v : Fin 3} (htu : t ≠ u)
    (htv : t ≠ v) (huv : u ≠ v) {P l : ℕ} (hP : 1 ≤ P) (hy : 1 ≤ x u) (hz : 1 ≤ x v)
    (hρ : P % (1 + l * x v) = 0 ∨ P % (1 + l * x v) = 1 ∨ P % (1 + l * x v) = l)
    (hM : r t = (1 + x u * P) * (1 + l * x v)) (hu : r u % r t = P)
    (hv : r v % r t = l * (1 + x u * P)) : ResidueCriterion r x t := by
  intro b hb1 hbt hH
  rw [fin_three_sum htu htv huv, mul_mod_of_mod_eq (Nat.mod_self (r t)),
    mul_mod_of_mod_eq hu, mul_mod_of_mod_eq hv] at hH
  simp only [Nat.mul_zero, Nat.zero_mod, Nat.zero_add] at hH
  rw [hM] at hH hbt
  obtain ⟨c, hc1, hcb, hcu, hcv⟩ := two_weight_dominates hP hy hz hρ hbt (by omega)
  refine ⟨c, hc1, hcb, fun k => ?_⟩
  rcases fin_three_eq_or htu htv huv k with rfl | rfl | rfl
  · simp
  · rw [mul_mod_of_mod_eq hu, mul_mod_of_mod_eq hu, hM]
    exact hcu
  · rw [mul_mod_of_mod_eq hv, mul_mod_of_mod_eq hv, hM]
    exact hcv

/-! ### The seven families -/

/-- The conclusion for an explicit support triple, from its divisibility and residue
criteria. -/
private theorem reflexive_and_idp_of_triple (x : Fin 3 → ℕ) {r₀ r₁ r₂ : ℕ} (h₀ : 0 < r₀)
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd₀ : r₀ ∣ 1 + (x 0 * r₀ + x 1 * r₁ + x 2 * r₂))
    (hd₁ : r₁ ∣ 1 + (x 0 * r₀ + x 1 * r₁ + x 2 * r₂))
    (hd₂ : r₂ ∣ 1 + (x 0 * r₀ + x 1 * r₁ + x 2 * r₂))
    (hc₀ : ResidueCriterion ![r₀, r₁, r₂] x 0) (hc₁ : ResidueCriterion ![r₀, r₁, r₂] x 1)
    (hc₂ : ResidueCriterion ![r₀, r₁, r₂] x 2) :
    IsReflexive (weightedSimplexList (expandSupport ![r₀, r₁, r₂] x)) ∧
      HasIDP (weightedSimplexList (expandSupport ![r₀, r₁, r₂] x)) := by
  apply reflexive_and_idp_of_residueCriterion
  · intro k
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂
  · intro k
    rw [Fin.sum_univ_three]
    fin_cases k
    · exact hd₀
    · exact hd₁
    · exact hd₂
  · intro t
    fin_cases t
    · exact hc₀
    · exact hc₁
    · exact hc₂

/-- Case (i): the support triple `(1, 1 + x₁, (1 + x₁)(1 + x₂))`. -/
private theorem case_i (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 0 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 0 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hc₁ : ResidueCriterion ![1, 1 + x 0, (1 + x 0) * (1 + x 1)] x 1 :=
    residueCriterion_one_weight (t := 1) (u := 0) (w := 2) (by decide) (by decide) (by decide)
      (P := 1) (show 1 + x 0 = 1 + x 0 * 1 by ring)
      (show 1 % (1 + x 0) = 1 from mod_eq_of_add_mul (d := 0) (by ring) (by omega))
      (show (1 + x 0) * (1 + x 1) % (1 + x 0) = 0 from
        mod_eq_of_add_mul (d := 1 + x 1) (by ring) (by omega))
  have hc₂ : ResidueCriterion ![1, 1 + x 0, (1 + x 0) * (1 + x 1)] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := 1) (l := 1) le_rfl h₀ h₁
      (Or.inr (Or.inl (show 1 % (1 + 1 * x 1) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by omega))))
      (show (1 + x 0) * (1 + x 1) = (1 + x 0 * 1) * (1 + 1 * x 1) by ring)
      (show 1 % ((1 + x 0) * (1 + x 1)) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 0) % ((1 + x 0) * (1 + x 1)) = 1 * (1 + x 0 * 1) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨(1 + x 0) * (1 + x 1) * (1 + x 2), by ring⟩ ⟨(1 + x 1) * (1 + x 2), by ring⟩
    ⟨1 + x 2, by ring⟩ (residueCriterion_of_eq_one rfl) hc₁ hc₂

/-- Case (ii): the support triple `(a, Q, Q a)` with `a = 1 + x₂` and `Q = 1 + x₁ a`. -/
private theorem case_ii (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 1 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 1 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hQ : 1 + x 1 < 1 + x 0 * (1 + x 1) := by nlinarith
  have hc₀ : ResidueCriterion ![1 + x 1, 1 + x 0 * (1 + x 1),
      (1 + x 0 * (1 + x 1)) * (1 + x 1)] x 0 :=
    residueCriterion_one_weight (t := 0) (u := 1) (w := 2) (by decide) (by decide) (by decide)
      (P := 1) (show 1 + x 1 = 1 + x 1 * 1 by ring)
      (show (1 + x 0 * (1 + x 1)) % (1 + x 1) = 1 from
        mod_eq_of_add_mul (d := x 0) (by ring) (by omega))
      (show (1 + x 0 * (1 + x 1)) * (1 + x 1) % (1 + x 1) = 0 from
        mod_eq_of_add_mul (d := 1 + x 0 * (1 + x 1)) (by ring) (by omega))
  have hc₁ : ResidueCriterion ![1 + x 1, 1 + x 0 * (1 + x 1),
      (1 + x 0 * (1 + x 1)) * (1 + x 1)] x 1 :=
    residueCriterion_one_weight (t := 1) (u := 0) (w := 2) (by decide) (by decide) (by decide)
      (P := 1 + x 1) (show 1 + x 0 * (1 + x 1) = 1 + x 0 * (1 + x 1) from rfl)
      (show (1 + x 1) % (1 + x 0 * (1 + x 1)) = 1 + x 1 from
        mod_eq_of_add_mul (d := 0) (by ring) hQ)
      (show (1 + x 0 * (1 + x 1)) * (1 + x 1) % (1 + x 0 * (1 + x 1)) = 0 from
        mod_eq_of_add_mul (d := 1 + x 1) (by ring) (by omega))
  have hc₂ : ResidueCriterion ![1 + x 1, 1 + x 0 * (1 + x 1),
      (1 + x 0 * (1 + x 1)) * (1 + x 1)] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := 1 + x 1) (l := 1) (by omega) h₀ h₁
      (Or.inl (show (1 + x 1) % (1 + 1 * x 1) = 0 from
        mod_eq_of_add_mul (d := 1) (by ring) (by omega)))
      (show (1 + x 0 * (1 + x 1)) * (1 + x 1) = (1 + x 0 * (1 + x 1)) * (1 + 1 * x 1) by ring)
      (show (1 + x 1) % ((1 + x 0 * (1 + x 1)) * (1 + x 1)) = 1 + x 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 0 * (1 + x 1)) % ((1 + x 0 * (1 + x 1)) * (1 + x 1)) =
          1 * (1 + x 0 * (1 + x 1)) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨(1 + x 0 * (1 + x 1)) * (1 + x 2), by ring⟩ ⟨(1 + x 1) * (1 + x 2), by ring⟩
    ⟨1 + x 2, by ring⟩ hc₀ hc₁ hc₂

/-- Case (iii): the support triple `(P, Q, Q (1 + x₂))` with `P = (1 + x₂)(1 + x₃)` and
`Q = 1 + x₁ P`. -/
private theorem case_iii (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 2 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 2 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hP : 1 + x 1 < (1 + x 1) * (1 + x 2) := by nlinarith
  have hPQ : (1 + x 1) * (1 + x 2) < 1 + x 0 * (1 + x 1) * (1 + x 2) := by nlinarith
  have hQ : 1 + x 0 * (1 + x 1) * (1 + x 2) < (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1) := by
    nlinarith
  have hc₀ : ResidueCriterion ![(1 + x 1) * (1 + x 2), 1 + x 0 * (1 + x 1) * (1 + x 2),
      (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1)] x 0 :=
    residueCriterion_two_weight (t := 0) (u := 1) (v := 2) (by decide) (by decide) (by decide)
      (P := 1) (l := 1) le_rfl h₁ h₂
      (Or.inr (Or.inl (show 1 % (1 + 1 * x 2) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by omega))))
      (show (1 + x 1) * (1 + x 2) = (1 + x 1 * 1) * (1 + 1 * x 2) by ring)
      (show (1 + x 0 * (1 + x 1) * (1 + x 2)) % ((1 + x 1) * (1 + x 2)) = 1 from
        mod_eq_of_add_mul (d := x 0) (by ring) (by omega))
      (show (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1) % ((1 + x 1) * (1 + x 2)) =
          1 * (1 + x 1 * 1) from
        mod_eq_of_add_mul (d := x 0 * (1 + x 1)) (by ring) (by omega))
  have hc₁ : ResidueCriterion ![(1 + x 1) * (1 + x 2), 1 + x 0 * (1 + x 1) * (1 + x 2),
      (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1)] x 1 :=
    residueCriterion_one_weight (t := 1) (u := 0) (w := 2) (by decide) (by decide) (by decide)
      (P := (1 + x 1) * (1 + x 2))
      (show 1 + x 0 * (1 + x 1) * (1 + x 2) = 1 + x 0 * ((1 + x 1) * (1 + x 2)) by ring)
      (show (1 + x 1) * (1 + x 2) % (1 + x 0 * (1 + x 1) * (1 + x 2)) =
          (1 + x 1) * (1 + x 2) from mod_eq_of_add_mul (d := 0) (by ring) hPQ)
      (show (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1) % (1 + x 0 * (1 + x 1) * (1 + x 2)) =
          0 from mod_eq_of_add_mul (d := 1 + x 1) (by ring) (by omega))
  have hc₂ : ResidueCriterion ![(1 + x 1) * (1 + x 2), 1 + x 0 * (1 + x 1) * (1 + x 2),
      (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1)] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := (1 + x 1) * (1 + x 2)) (l := 1) (by nlinarith) h₀ h₁
      (Or.inl (show (1 + x 1) * (1 + x 2) % (1 + 1 * x 1) = 0 from
        mod_eq_of_add_mul (d := 1 + x 2) (by ring) (by omega)))
      (show (1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1) =
          (1 + x 0 * ((1 + x 1) * (1 + x 2))) * (1 + 1 * x 1) by ring)
      (show (1 + x 1) * (1 + x 2) % ((1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1)) =
          (1 + x 1) * (1 + x 2) from mod_eq_of_add_mul (d := 0) (by ring) (by omega))
      (show (1 + x 0 * (1 + x 1) * (1 + x 2)) % ((1 + x 0 * (1 + x 1) * (1 + x 2)) * (1 + x 1)) =
          1 * (1 + x 0 * ((1 + x 1) * (1 + x 2))) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨1 + x 0 * (1 + x 1) * (1 + x 2), by ring⟩ ⟨(1 + x 1) * (1 + x 2), by ring⟩
    ⟨1 + x 2, by ring⟩ hc₀ hc₁ hc₂

/-- Case (iv): the support triple `(1, (1 + x₁)(1 + x₃), (1 + x₁)(1 + x₂(1 + x₃)))`. -/
private theorem case_iv (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 3 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 3 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have ha : 1 + x 2 < 1 + x 1 * (1 + x 2) := by nlinarith
  have hc₁ : ResidueCriterion ![1, (1 + x 0) * (1 + x 2), (1 + x 0) * (1 + x 1 * (1 + x 2))] x 1 :=
    residueCriterion_two_weight (t := 1) (u := 0) (v := 2) (by decide) (by decide) (by decide)
      (P := 1) (l := 1) le_rfl h₀ h₂
      (Or.inr (Or.inl (show 1 % (1 + 1 * x 2) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by omega))))
      (show (1 + x 0) * (1 + x 2) = (1 + x 0 * 1) * (1 + 1 * x 2) by ring)
      (show 1 % ((1 + x 0) * (1 + x 2)) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 0) * (1 + x 1 * (1 + x 2)) % ((1 + x 0) * (1 + x 2)) = 1 * (1 + x 0 * 1) from
        mod_eq_of_add_mul (d := x 1) (by ring) (by nlinarith))
  have hc₂ : ResidueCriterion ![1, (1 + x 0) * (1 + x 2), (1 + x 0) * (1 + x 1 * (1 + x 2))] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := 1) (l := 1 + x 2) le_rfl h₀ h₁
      (Or.inr (Or.inl (show 1 % (1 + (1 + x 2) * x 1) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))))
      (show (1 + x 0) * (1 + x 1 * (1 + x 2)) = (1 + x 0 * 1) * (1 + (1 + x 2) * x 1) by ring)
      (show 1 % ((1 + x 0) * (1 + x 1 * (1 + x 2))) = 1 from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 0) * (1 + x 2) % ((1 + x 0) * (1 + x 1 * (1 + x 2))) =
          (1 + x 2) * (1 + x 0 * 1) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨(1 + x 0) * (1 + x 1 * (1 + x 2)) * (1 + x 2), by ring⟩ ⟨1 + x 1 * (1 + x 2), by ring⟩
    ⟨1 + x 2, by ring⟩ (residueCriterion_of_eq_one rfl) hc₁ hc₂

/-- Case (v): the support triple `(R, (1 + x₃) S, S R)` with `R = 1 + (1 + x₃) x₂` and
`S = 1 + x₁ R`. -/
private theorem case_v (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 4 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 4 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hR : 1 + x 2 < 1 + (1 + x 2) * x 1 := by nlinarith
  have hRS : 1 + (1 + x 2) * x 1 < 1 + x 0 * (1 + (1 + x 2) * x 1) := by nlinarith
  have hS : 1 + x 0 * (1 + (1 + x 2) * x 1) <
      (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)) := by nlinarith
  have hc₀ : ResidueCriterion ![1 + (1 + x 2) * x 1, (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)),
      (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)] x 0 :=
    residueCriterion_one_weight (t := 0) (u := 1) (w := 2) (by decide) (by decide) (by decide)
      (P := 1 + x 2) (show 1 + (1 + x 2) * x 1 = 1 + x 1 * (1 + x 2) by ring)
      (show (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)) % (1 + (1 + x 2) * x 1) = 1 + x 2 from
        mod_eq_of_add_mul (d := (1 + x 2) * x 0) (by ring) hR)
      (show (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1) % (1 + (1 + x 2) * x 1) =
          0 from mod_eq_of_add_mul (d := 1 + (1 + (1 + x 2) * x 1) * x 0) (by ring) (by omega))
  have hc₁ : ResidueCriterion ![1 + (1 + x 2) * x 1, (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)),
      (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)] x 1 :=
    residueCriterion_two_weight (t := 1) (u := 0) (v := 2) (by decide) (by decide) (by decide)
      (P := 1 + (1 + x 2) * x 1) (l := 1) (by omega) h₀ h₂
      (Or.inr (Or.inl (show (1 + (1 + x 2) * x 1) % (1 + 1 * x 2) = 1 from
        mod_eq_of_add_mul (d := x 1) (by ring) (by omega))))
      (show (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)) =
          (1 + x 0 * (1 + (1 + x 2) * x 1)) * (1 + 1 * x 2) by ring)
      (show (1 + (1 + x 2) * x 1) % ((1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1))) =
          1 + (1 + x 2) * x 1 from mod_eq_of_add_mul (d := 0) (by ring) (by omega))
      (show (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1) %
          ((1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1))) =
          1 * (1 + x 0 * (1 + (1 + x 2) * x 1)) from
        mod_eq_of_add_mul (d := x 1) (by ring) (by omega))
  have hc₂ : ResidueCriterion ![1 + (1 + x 2) * x 1, (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)),
      (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := 1 + (1 + x 2) * x 1) (l := 1 + x 2) (by omega) h₀ h₁
      (Or.inl (show (1 + (1 + x 2) * x 1) % (1 + (1 + x 2) * x 1) = 0 from Nat.mod_self _))
      (show (1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1) =
          (1 + x 0 * (1 + (1 + x 2) * x 1)) * (1 + (1 + x 2) * x 1) by ring)
      (show (1 + (1 + x 2) * x 1) % ((1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)) =
          1 + (1 + x 2) * x 1 from mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)) %
          ((1 + (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)) =
          (1 + x 2) * (1 + x 0 * (1 + (1 + x 2) * x 1)) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨(1 + x 0 * (1 + (1 + x 2) * x 1)) * (1 + x 2), by ring⟩ ⟨1 + (1 + x 2) * x 1, by ring⟩
    ⟨1 + x 2, by ring⟩ hc₀ hc₁ hc₂

/-- Case (vi): the support triple `(T, (1 + x₃) S, S R)` with `R = 1 + (1 + x₃) x₂`,
`T = (1 + x₃) R` and `S = 1 + x₁ T`. -/
private theorem case_vi (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 5 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 5 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hR : 1 + x 2 < 1 + (1 + x 2) * x 1 := by nlinarith
  have hRT : 1 + (1 + x 2) * x 1 < (1 + x 2) * (1 + (1 + x 2) * x 1) := by nlinarith
  have hTS : (1 + x 2) * (1 + (1 + x 2) * x 1) <
      1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1)) := by nlinarith
  have hS : 1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1)) <
      (1 + x 2) * (1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1))) := by nlinarith
  have hc₀ : ResidueCriterion ![(1 + x 2) * (1 + (1 + x 2) * x 1),
      (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)),
      (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)] x 0 :=
    residueCriterion_two_weight (t := 0) (u := 1) (v := 2) (by decide) (by decide) (by decide)
      (P := 1 + x 2) (l := 1) (by omega) h₁ h₂
      (Or.inl (show (1 + x 2) % (1 + 1 * x 2) = 0 from
        mod_eq_of_add_mul (d := 1) (by ring) (by omega)))
      (show (1 + x 2) * (1 + (1 + x 2) * x 1) = (1 + x 1 * (1 + x 2)) * (1 + 1 * x 2) by ring)
      (show (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)) %
          ((1 + x 2) * (1 + (1 + x 2) * x 1)) = 1 + x 2 from
        mod_eq_of_add_mul (d := (1 + x 2) * x 0) (by ring) (by nlinarith))
      (show (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1) %
          ((1 + x 2) * (1 + (1 + x 2) * x 1)) = 1 * (1 + x 1 * (1 + x 2)) from
        mod_eq_of_add_mul (d := x 0 * (1 + (1 + x 2) * x 1)) (by ring) (by nlinarith))
  have hc₁ : ResidueCriterion ![(1 + x 2) * (1 + (1 + x 2) * x 1),
      (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)),
      (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)] x 1 :=
    residueCriterion_two_weight (t := 1) (u := 0) (v := 2) (by decide) (by decide) (by decide)
      (P := (1 + x 2) * (1 + (1 + x 2) * x 1)) (l := 1) (by nlinarith) h₀ h₂
      (Or.inl (show (1 + x 2) * (1 + (1 + x 2) * x 1) % (1 + 1 * x 2) = 0 from
        mod_eq_of_add_mul (d := 1 + (1 + x 2) * x 1) (by ring) (by omega)))
      (show (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)) =
          (1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1))) * (1 + 1 * x 2) by ring)
      (show (1 + x 2) * (1 + (1 + x 2) * x 1) %
          ((1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1))) =
          (1 + x 2) * (1 + (1 + x 2) * x 1) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1) %
          ((1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1))) =
          1 * (1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1))) from
        mod_eq_of_add_mul (d := x 1) (by ring) (by nlinarith))
  have hc₂ : ResidueCriterion ![(1 + x 2) * (1 + (1 + x 2) * x 1),
      (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)),
      (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := (1 + x 2) * (1 + (1 + x 2) * x 1)) (l := 1 + x 2) (by nlinarith) h₀ h₁
      (Or.inl (show (1 + x 2) * (1 + (1 + x 2) * x 1) % (1 + (1 + x 2) * x 1) = 0 from
        mod_eq_of_add_mul (d := 1 + x 2) (by ring) (by omega)))
      (show (1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1) =
          (1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1))) * (1 + (1 + x 2) * x 1) by ring)
      (show (1 + x 2) * (1 + (1 + x 2) * x 1) %
          ((1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)) =
          (1 + x 2) * (1 + (1 + x 2) * x 1) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 2) * (1 + x 0 * (1 + x 2) * (1 + (1 + x 2) * x 1)) %
          ((1 + (1 + x 2) * (1 + (1 + x 2) * x 1) * x 0) * (1 + (1 + x 2) * x 1)) =
          (1 + x 2) * (1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1))) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨1 + x 0 * ((1 + x 2) * (1 + (1 + x 2) * x 1)), by ring⟩ ⟨1 + (1 + x 2) * x 1, by ring⟩
    ⟨1 + x 2, by ring⟩ hc₀ hc₁ hc₂

/-- Case (vii): the support triple `(1 + x₃, (1 + x₃) A, A R)` with `A = 1 + (1 + x₃) x₁` and
`R = 1 + (1 + x₃) x₂`. -/
private theorem case_vii (x : Fin 3 → ℕ) (hx : ∀ i, 1 ≤ x i) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily 6 0 0 x) x)) ∧
      HasIDP (weightedSimplexList (expandSupport (threeSupportFamily 6 0 0 x) x)) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have hR : 1 + x 2 < 1 + (1 + x 2) * x 1 := by nlinarith
  have hA : 1 + x 2 < 1 + x 0 * (1 + x 2) := by nlinarith
  have hA' : 1 + x 0 * (1 + x 2) < (1 + x 2) * (1 + x 0 * (1 + x 2)) := by nlinarith
  have hc₀ : ResidueCriterion ![1 + x 2, (1 + x 2) * (1 + x 0 * (1 + x 2)),
      (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1)] x 0 :=
    residueCriterion_one_weight (t := 0) (u := 2) (w := 1) (by decide) (by decide) (by decide)
      (P := 1) (show 1 + x 2 = 1 + x 2 * 1 by ring)
      (show (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1) % (1 + x 2) = 1 from
        mod_eq_of_add_mul (d := x 0 + x 1 + (1 + x 2) * x 0 * x 1) (by ring) (by omega))
      (show (1 + x 2) * (1 + x 0 * (1 + x 2)) % (1 + x 2) = 0 from
        mod_eq_of_add_mul (d := 1 + x 0 * (1 + x 2)) (by ring) (by omega))
  have hc₁ : ResidueCriterion ![1 + x 2, (1 + x 2) * (1 + x 0 * (1 + x 2)),
      (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1)] x 1 :=
    residueCriterion_two_weight (t := 1) (u := 0) (v := 2) (by decide) (by decide) (by decide)
      (P := 1 + x 2) (l := 1) (by omega) h₀ h₂
      (Or.inl (show (1 + x 2) % (1 + 1 * x 2) = 0 from
        mod_eq_of_add_mul (d := 1) (by ring) (by omega)))
      (show (1 + x 2) * (1 + x 0 * (1 + x 2)) = (1 + x 0 * (1 + x 2)) * (1 + 1 * x 2) by ring)
      (show (1 + x 2) % ((1 + x 2) * (1 + x 0 * (1 + x 2))) = 1 + x 2 from
        mod_eq_of_add_mul (d := 0) (by ring) (by omega))
      (show (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1) % ((1 + x 2) * (1 + x 0 * (1 + x 2))) =
          1 * (1 + x 0 * (1 + x 2)) from
        mod_eq_of_add_mul (d := x 1) (by ring) (by omega))
  have hc₂ : ResidueCriterion ![1 + x 2, (1 + x 2) * (1 + x 0 * (1 + x 2)),
      (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1)] x 2 :=
    residueCriterion_two_weight (t := 2) (u := 0) (v := 1) (by decide) (by decide) (by decide)
      (P := 1 + x 2) (l := 1 + x 2) (by omega) h₀ h₁
      (Or.inr (Or.inr (show (1 + x 2) % (1 + (1 + x 2) * x 1) = 1 + x 2 from
        mod_eq_of_add_mul (d := 0) (by ring) hR)))
      (show (1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1) =
          (1 + x 0 * (1 + x 2)) * (1 + (1 + x 2) * x 1) by ring)
      (show (1 + x 2) % ((1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1)) = 1 + x 2 from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
      (show (1 + x 2) * (1 + x 0 * (1 + x 2)) % ((1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1)) =
          (1 + x 2) * (1 + x 0 * (1 + x 2)) from
        mod_eq_of_add_mul (d := 0) (by ring) (by nlinarith))
  exact reflexive_and_idp_of_triple x (by positivity) (by positivity) (by positivity)
    ⟨(1 + (1 + x 2) * x 0) * (1 + (1 + x 2) * x 1), by ring⟩ ⟨1 + (1 + x 2) * x 1, by ring⟩
    ⟨1 + x 2, by ring⟩ hc₀ hc₁ hc₂

/-- **Cases (i)–(vii) of the three-support family give IDP reflexive simplices.** Let
$x = (x_1, x_2, x_3)$ be positive integers, and let $r = (r_1, r_2, r_3)$ be the support triple
of any one of the first seven cases, (i)–(vii), of the three-support family with parameters $x$.
Let $q = (r_1^{x_1}, r_2^{x_2}, r_3^{x_3})$ be the list in which each $r_i$ is repeated $x_i$
times. Then the weighted simplex $\Delta_{(1,q)}$, the convex hull of the standard basis vectors
and $-q$, is reflexive and has the integer decomposition property.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 9. -/
public theorem first_seven_three_supported_families_are_idp (x : Fin 3 → ℕ)
    (hxpos : ∀ i, 1 ≤ x i) (c : Fin 7) :
    IsReflexive (weightedSimplexList (expandSupport (threeSupportFamily c.val 0 0 x) x)) ∧
    HasIDP (weightedSimplexList (expandSupport (threeSupportFamily c.val 0 0 x) x)) := by
  fin_cases c
  · exact case_i x hxpos
  · exact case_ii x hxpos
  · exact case_iii x hxpos
  · exact case_iv x hxpos
  · exact case_v x hxpos
  · exact case_vi x hxpos
  · exact case_vii x hxpos

end MetaMathlibExt
