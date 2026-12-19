/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe

/-!
# Level counts for bounded lunar factorizations

Nonmembership in the bounded-factor $d$-Hoeffding extremal set is equivalent to two
absolute-deviation bounds of size $d/2$ holding at every level $1 \le i \le b - 1$: one on
the string's level count and one on the sum of the level counts in every factorization into
strings of the same length. For one-digit strings, the level count is one exactly when the
digit reaches the level, and two strings multiply to a third exactly when its digit is the
minimum of the two inputs.

For binary strings, the level-one count is the cardinality of the support. Two binary strings
multiply to a third exactly when the sumset of their supports in $\mathbb{N}$ is the support of
the third string; the product is not truncated at the string length.

## References

* Benjamin Baily, Justine Dell, Henry L. Fleischmann, Faye Jackson, Ethan Pesikoff,
  Steven J. Miller and Luke Reifenberg, *Indecomposability Over the Max-Min Semiring*,
  Journal of Integer Sequences 28 (2025), Article 25.2.7, pp. 1–12;
  Definition 23 (p. 7) and Lemma 25 (p. 8).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Jackson/jackson5.html
-/

namespace MetaMathlibExt

/-- **Nonextremality bounds both level deviations.** A base-$b$ lunar string of length $n + 1$
is outside the bounded-factor $d$-Hoeffding extremal set if and only if, at every level
$1 \le i \le b - 1$, its level count is within $d/2$ of $(b-i)n/b$ and every factorization
into strings of the same length has total level count within $d/2$ of $(b-i)(n+1)/b$. -/
public theorem notMem_lunarHoeffdingExtremalSet_iff {b n : ℕ} {d : ℝ}
    {h : Fin (n + 1) → Fin b} :
    h ∉ lunarHoeffdingExtremalSet b n d ↔
      ∀ i : ℕ, 1 ≤ i → i ≤ b - 1 →
        |(lunarLevelCount i h : ℝ) - ((b : ℝ) - i) * n / b| ≤ d / 2 ∧
          ∀ f g : Fin (n + 1) → Fin b, maxMinMul (digitSeq f) (digitSeq g) = digitSeq h →
            |(lunarLevelCount i f : ℝ) + lunarLevelCount i g -
              ((b : ℝ) - i) * (n + 1) / b| ≤ d / 2 := by
  constructor
  · intro hH i hi hib
    refine ⟨le_of_not_gt fun hdev => hH ⟨i, hi, hib, Or.inl hdev⟩, ?_⟩
    intro f g hfg
    exact le_of_not_gt fun hdev => hH ⟨i, hi, hib, Or.inr ⟨f, g, hfg, by
      simpa only [Nat.cast_add] using hdev⟩⟩
  · rintro hbound ⟨i, hi, hib, hdev | ⟨f, g, hfg, hdev⟩⟩
    · exact (not_lt_of_ge (hbound i hi hib).1) hdev
    · exact (not_lt_of_ge ((hbound i hi hib).2 f g hfg)) (by
        simpa only [Nat.cast_add] using hdev)

/-- **Level count of a one-digit string.** Its count is one when the digit is at least the
level and zero otherwise. -/
public theorem lunarLevelCount_singleton {b : ℕ} (i : ℕ) (f : Fin 1 → Fin b) :
    lunarLevelCount i f = if i ≤ (f 0 : ℕ) then 1 else 0 := by
  change (Finset.univ.filter fun k : Fin 1 => i ≤ (f k : ℕ)).card = _
  rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.filter_singleton]
  split <;> simp_all

/-- **Max-min product of one-digit strings.** Two such strings multiply to a third one
exactly when the third digit is the minimum of the two input digits. -/
public theorem maxMinMul_digitSeq_singleton_eq_iff {b : ℕ} (f g h : Fin 1 → Fin b) :
    maxMinMul (digitSeq f) (digitSeq g) = digitSeq h ↔ min (f 0 : ℕ) (g 0 : ℕ) = (h 0 : ℕ) := by
  constructor
  · intro hfg
    simpa [maxMinMul_zero, digitSeq] using congrFun hfg 0
  · intro hfg
    funext k
    cases k with
    | zero => simpa [maxMinMul_zero, digitSeq] using hfg
    | succ k =>
      rw [digitSeq_of_le _ (Nat.succ_le_succ (Nat.zero_le k)), maxMinMul]
      refine le_antisymm (Finset.sup_le fun p hp => ?_) (Nat.zero_le _)
      have hsum := Finset.mem_antidiagonal.mp hp
      by_cases hp₁ : 1 ≤ p.1
      · simp [digitSeq_of_le f hp₁]
      · have hp₂ : 1 ≤ p.2 := by omega
        simp [digitSeq_of_le g hp₂]

/-- **Level one counts the support of a binary string.** If the digits are `1` on `s` and `0`
off `s`, the count of digits reaching level one is `s.card`. -/
public theorem lunarLevelCount_binary_support {n : ℕ} (s : Finset (Fin (n + 1))) :
    lunarLevelCount 1 (fun i ↦ if i ∈ s then (1 : Fin 2) else 0) = s.card := by
  unfold lunarLevelCount
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

private theorem digitSeq_binary_support {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    digitSeq (fun i ↦ if i ∈ s then (1 : Fin 2) else 0) k =
      if k ∈ s.image Fin.val then 1 else 0 := by
  by_cases hk : k < n
  · have hmem : k ∈ s.image Fin.val ↔ (⟨k, hk⟩ : Fin n) ∈ s := by
      constructor
      · rintro h
        obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
        exact (Fin.ext e : i = ⟨k, hk⟩) ▸ hi
      · intro h
        exact Finset.mem_image.mpr ⟨⟨k, hk⟩, h, rfl⟩
    by_cases h : (⟨k, hk⟩ : Fin n) ∈ s <;> simp [digitSeq, hk, hmem, h]
  · have hmem : k ∉ s.image Fin.val := by
      rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hk i.isLt
    simp [digitSeq_of_le _ (Nat.le_of_not_gt hk), hmem]

open Pointwise

/-- **Binary max-min products add supports.** Three binary strings with sets of `1`-positions
`f`, `g`, and `h` satisfy the max-min product equation precisely when the sumset of the
supports of `f` and `g` in $\mathbb{N}$ is the support of `h`. The product is not truncated
at the string length. -/
public theorem maxMinMul_digitSeq_binary_support_eq_iff {n : ℕ} (f g h : Finset (Fin n)) :
    maxMinMul (digitSeq (fun i ↦ if i ∈ f then (1 : Fin 2) else 0))
      (digitSeq (fun i ↦ if i ∈ g then (1 : Fin 2) else 0)) =
        digitSeq (fun i ↦ if i ∈ h then (1 : Fin 2) else 0) ↔
      f.image Fin.val + g.image Fin.val = h.image Fin.val := by
  let F := f.image Fin.val
  let G := g.image Fin.val
  let H := h.image Fin.val
  have hmul (k : ℕ) :
      maxMinMul (digitSeq (fun i ↦ if i ∈ f then (1 : Fin 2) else 0))
        (digitSeq (fun i ↦ if i ∈ g then (1 : Fin 2) else 0)) k =
      if k ∈ F + G then 1 else 0 := by
    simp only [maxMinMul, digitSeq_binary_support]
    change (Finset.antidiagonal k).sup (fun p ↦
      min (if p.1 ∈ F then 1 else 0) (if p.2 ∈ G then 1 else 0)) = _
    have hle : (Finset.antidiagonal k).sup (fun p ↦
        min (if p.1 ∈ F then 1 else 0) (if p.2 ∈ G then 1 else 0)) ≤ 1 := by
      apply Finset.sup_le
      intro p _
      apply (min_le_left _ _).trans
      split <;> decide
    have hpos : 0 < (Finset.antidiagonal k).sup (fun p ↦
        min (if p.1 ∈ F then 1 else 0) (if p.2 ∈ G then 1 else 0)) ↔
        k ∈ F + G := by
      rw [Finset.lt_sup_iff, Finset.mem_add]
      constructor
      · rintro ⟨⟨a, b⟩, hab, hp⟩
        rw [lt_min_iff] at hp
        refine ⟨a, ?_, b, ?_, Finset.mem_antidiagonal.mp hab⟩
        · by_contra ha
          simp [ha] at hp
        · by_contra hb
          simp [hb] at hp
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨(a, b), Finset.mem_antidiagonal.mpr rfl, by simp [ha, hb]⟩
    by_cases hk : k ∈ F + G
    · simp only [hk, ite_true]
      exact le_antisymm hle (hpos.mpr hk)
    · simp only [hk, ite_false]
      exact Nat.eq_zero_of_not_pos (mt hpos.mp hk)
  change _ ↔ F + G = H
  constructor
  · intro e
    ext k
    have ek := congrFun e k
    rw [hmul, digitSeq_binary_support] at ek
    change (if k ∈ F + G then 1 else 0) =
      (if k ∈ H then 1 else 0) at ek
    by_cases h₁ : k ∈ F + G <;> by_cases h₂ : k ∈ H <;>
      simp_all
  · intro e
    funext k
    rw [hmul, digitSeq_binary_support, e]

end MetaMathlibExt
