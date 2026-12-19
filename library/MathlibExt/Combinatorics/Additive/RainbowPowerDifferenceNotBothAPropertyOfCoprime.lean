/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceShift

/-!
# Coprime numbers of a non-dominant color cannot both have the `A`-property

Let `c` be a coloring of the positive integers by three distinct colors `R`, `B`, `G` that is
rainbow-free for `x = y + z ^ k`, with `R` dominant and with every color class exceeding
`n / n₀` by arbitrarily large amounts. A positive integer `j` has the `A`-property when some
positive `i` starts an infinite `B`-monochromatic progression of step `j ^ k`. If `j₁` and `j₂`
are coprime positive integers colored `G`, then they do not both have the `A`-property:
shifting a `B`-monochromatic string along the progression of step `j₂ ^ k` (whose shifts meet
every residue class modulo `j₁ ^ k`, since `j₂ ^ k` is coprime to `j₁ ^ k`) until the point just
after it lies on the progression of step `j₁ ^ k` lengthens it by one; this gives arbitrarily
long `B`-monochromatic strings, which contradicts the uniform bound on non-dominant strings.

## References

* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Lemma 5.
-/

namespace MetaMathlibExt

/-- A `B`-monochromatic string starting on the `B`-progression of step `j₂ ^ k` shifts one step
forward along that progression: the shifted string is monochromatic in `B` or `G`, and its first
point lies on the progression, so it is `B`. -/
private theorem blue_string_shift (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (j₂ : ℕ) (hj₂ : 0 < j₂) (hc₂ : c j₂ = G)
    (i₂ : ℕ) (hi₂ : 0 < i₂) (h₂ : ∀ t : ℕ, c (i₂ + t * j₂ ^ k) = B)
    (K u : ℕ) (hK : 1 ≤ K) (hstr : ∀ t < K, c (i₂ + u * j₂ ^ k + t) = B) :
    ∀ t < K, c (i₂ + (u + 1) * j₂ ^ k + t) = B := by
  obtain ⟨e, _he, hshift⟩ := (monochromatic_shift_of_rainbowFree_powDiff k c hrf R G B
    hRG hRB hBG.symm hdom j₂ hj₂ hc₂ (i₂ + u * j₂ ^ k) K (by omega) hstr).1
  have hpoint : c (i₂ + u * j₂ ^ k + j₂ ^ k) = B := by
    have hpos : i₂ + u * j₂ ^ k + j₂ ^ k = i₂ + (u + 1) * j₂ ^ k := by ring
    rw [hpos]
    exact h₂ (u + 1)
  have heB : e = B := by
    have h0 := hshift 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [← h0]
    exact hpoint
  intro t ht
  have ht' := hshift t ht
  rw [heB] at ht'
  have hpos : i₂ + (u + 1) * j₂ ^ k + t = i₂ + u * j₂ ^ k + j₂ ^ k + t := by ring
  rw [hpos]
  exact ht'

/-- Given a `B`-monochromatic string of positive length `K` starting on the `B`-progression
of step `j₂ ^ k`, some later start on that progression carries a `B`-monochromatic string of
length `K + 1`. Every shift of the string by a multiple of `j₂ ^ k` stays `B`. Since `j₂ ^ k`
is coprime to `j₁ ^ k`, some shift is followed directly by a point of the `B`-progression of
step `j₁ ^ k`. -/
private theorem blue_string_lengthen (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (j₁ j₂ : ℕ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hcop : Nat.Coprime j₁ j₂)
    (hc₂ : c j₂ = G)
    (i₁ : ℕ) (h₁ : ∀ t : ℕ, c (i₁ + t * j₁ ^ k) = B)
    (i₂ : ℕ) (hi₂ : 0 < i₂) (h₂ : ∀ t : ℕ, c (i₂ + t * j₂ ^ k) = B)
    (K u : ℕ) (hK : 1 ≤ K) (hstr : ∀ t < K, c (i₂ + u * j₂ ^ k + t) = B) :
    ∃ u' : ℕ, ∀ t < K + 1, c (i₂ + u' * j₂ ^ k + t) = B := by
  have hiter : ∀ m : ℕ, ∀ t < K, c (i₂ + (u + m) * j₂ ^ k + t) = B := by
    intro m
    induction m with
    | zero => simpa using hstr
    | succ m ih =>
        have hstep := blue_string_shift k c hrf R B G hRB hRG hBG hdom
          j₂ hj₂ hc₂ i₂ hi₂ h₂ K (u + m) hK ih
        have heq : u + (m + 1) = (u + m) + 1 := by ring
        rw [heq]
        exact hstep
  have hcop' : Nat.Coprime (j₂ ^ k) (j₁ ^ k) := (hcop.pow k k).symm
  have ha1 : 1 ≤ j₁ ^ k := one_le_pow₀ hj₁
  have hb1 : 1 ≤ j₂ ^ k := one_le_pow₀ hj₂
  have hne : NeZero (j₁ ^ k) := ⟨by omega⟩
  have hres : ∃ m₀ : ℕ, (i₂ + u * j₂ ^ k + K + m₀ * j₂ ^ k) ≡ i₁ [MOD j₁ ^ k] := by
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ((m₀ : ℕ) : ZMod (j₁ ^ k)) =
        (((i₁ : ℕ) : ZMod (j₁ ^ k)) - ((i₂ + u * j₂ ^ k + K : ℕ) : ZMod (j₁ ^ k))) *
        ((((ZMod.unitOfCoprime (j₂ ^ k) hcop')⁻¹ : (ZMod (j₁ ^ k))ˣ)) : ZMod (j₁ ^ k)) :=
      ⟨_, @ZMod.natCast_zmod_val (j₁ ^ k) hne _⟩
    refine ⟨m₀, ?_⟩
    have h1 : ((i₂ + u * j₂ ^ k + K + m₀ * j₂ ^ k : ℕ) : ZMod (j₁ ^ k)) =
        ((i₂ + u * j₂ ^ k + K : ℕ) : ZMod (j₁ ^ k)) + ((m₀ : ℕ) : ZMod (j₁ ^ k)) *
        ((j₂ ^ k : ℕ) : ZMod (j₁ ^ k)) := by simp only [Nat.cast_add, Nat.cast_mul]
    have hsol : ((i₂ + u * j₂ ^ k + K + m₀ * j₂ ^ k : ℕ) : ZMod (j₁ ^ k)) =
        ((i₁ : ℕ) : ZMod (j₁ ^ k)) := by
      rw [h1, hm₀, ← ZMod.coe_unitOfCoprime (j₂ ^ k) hcop', mul_assoc, Units.inv_mul,
        mul_one, add_sub_cancel]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hsol
  obtain ⟨m₀, hm₀'⟩ := hres
  have hmod' : (i₂ + u * j₂ ^ k + K + (m₀ + j₁ ^ k * i₁) * j₂ ^ k) ≡ i₁ [MOD j₁ ^ k] := by
    have heq : i₂ + u * j₂ ^ k + K + (m₀ + j₁ ^ k * i₁) * j₂ ^ k =
        (i₂ + u * j₂ ^ k + K + m₀ * j₂ ^ k) + j₁ ^ k * (i₁ * j₂ ^ k) := by ring
    rw [heq]
    change ((i₂ + u * j₂ ^ k + K + m₀ * j₂ ^ k) + j₁ ^ k * (i₁ * j₂ ^ k)) % j₁ ^ k =
      i₁ % j₁ ^ k
    rw [Nat.add_mul_mod_self_left]
    exact hm₀'
  have hsize : i₁ ≤ i₂ + u * j₂ ^ k + K + (m₀ + j₁ ^ k * i₁) * j₂ ^ k := by
    have h1 : i₁ ≤ j₁ ^ k * i₁ := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : j₁ ^ k * i₁ ≤ m₀ + j₁ ^ k * i₁ := Nat.le_add_left _ _
    have h3 : m₀ + j₁ ^ k * i₁ ≤ (m₀ + j₁ ^ k * i₁) * j₂ ^ k :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hsize).mp hmod'.symm
  have hX : i₂ + u * j₂ ^ k + K + (m₀ + j₁ ^ k * i₁) * j₂ ^ k = i₁ + s * j₁ ^ k := by
    have h1 := Nat.add_sub_of_le hsize
    rw [hs] at h1
    rw [mul_comm s (j₁ ^ k)]
    exact h1.symm
  refine ⟨u + (m₀ + j₁ ^ k * i₁), fun t ht => ?_⟩
  rcases lt_or_eq_of_le (by omega : t ≤ K) with hlt | heq
  · exact hiter (m₀ + j₁ ^ k * i₁) t hlt
  · rw [heq]
    have hpos : i₂ + (u + (m₀ + j₁ ^ k * i₁)) * j₂ ^ k + K = i₁ + s * j₁ ^ k := by
      have heqpos : i₂ + (u + (m₀ + j₁ ^ k * i₁)) * j₂ ^ k + K =
          i₂ + u * j₂ ^ k + K + (m₀ + j₁ ^ k * i₁) * j₂ ^ k := by ring
      rw [heqpos]
      exact hX
    rw [hpos]
    exact h₁ s

set_option linter.unusedVariables false in
/-- **Coprime numbers of a non-dominant color cannot both have the $A$-property.** Let $k$ be a
natural number, let $n_0 \ge 2$ be an integer, and let $c$ be a coloring of the positive
integers by three distinct colors $R$, $B$, $G$ with no rainbow solution of $x - y = z^k$: there
are no positive integers $x, y, z$ with $x = y + z^k$ and $c(x)$, $c(y)$, $c(z)$ pairwise
distinct. For a color $e$ write $N_e(n)$ for the number of $x \in \{1, \dots, n\}$ with
$c(x) = e$, and assume that for every real $M$ there are arbitrarily large $n$ with
$N_e(n) - n / n_0 > M$ for all three colors $e$. Assume that $R$ is dominant: for all positive
integers $i$ and all $\ell \ge 0$, if $c$ takes exactly two colors on
$\{i, i + 1, \dots, i + \ell - 1\}$, then one of them is $R$. Say that a positive integer $j$
has the $A$-property if there is a positive integer $i$ with $c(i + t j^k) = B$ for all
$t \ge 0$. If $j_1$ and $j_2$ are coprime positive integers with $c(j_1) = c(j_2) = G$, then
$j_1$ and $j_2$ do not both have the $A$-property.

The density hypothesis comes from Lemma 4 of the source; it is added because the source's proof
of this lemma ends by contradicting Lemma 4.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Lemma 5
(`integers-2024-A105-lem-5`); `A`-property as defined before Lemma 5 in arXiv:2305.15133. -/
public theorem not_both_aProperty_of_coprime (k : ℕ) (c : ℕ → Fin 3)
    (hrf : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x = y + z ^ k →
      ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z))
    (n₀ : ℕ) (hn₀ : 2 ≤ n₀)
    (hdens : ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ∀ e : Fin 3,
      M < (((Finset.Icc 1 n).filter fun x => c x = e).card : ℝ) - n / n₀)
    (R B G : Fin 3) (hRB : R ≠ B) (hRG : R ≠ G) (hBG : B ≠ G)
    (hdom : ∀ i ℓ : ℕ, 0 < i → ((Finset.Ico i (i + ℓ)).image c).card = 2 →
      R ∈ (Finset.Ico i (i + ℓ)).image c)
    (j₁ j₂ : ℕ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hcop : Nat.Coprime j₁ j₂)
    (hc₁ : c j₁ = G) (hc₂ : c j₂ = G) :
    ¬ ((∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₁ ^ k) = B) ∧
      ∃ i : ℕ, 0 < i ∧ ∀ t : ℕ, c (i + t * j₂ ^ k) = B) := by
  rintro ⟨⟨i₁, _hi₁, h₁⟩, ⟨i₂, hi₂, h₂⟩⟩
  obtain ⟨L, hL⟩ := nondominant_string_length_bounded k c hrf n₀ hn₀ hdens R hdom
  have hlong : ∀ K : ℕ, 1 ≤ K → ∃ u : ℕ, ∀ t < K, c (i₂ + u * j₂ ^ k + t) = B := by
    intro K hK
    refine Nat.le_induction ?base ?step K hK
    · refine ⟨0, fun t ht => ?_⟩
      obtain rfl : t = 0 := by omega
      simpa using h₂ 0
    · intro n hn ih
      obtain ⟨u, hu⟩ := ih
      exact blue_string_lengthen k c hrf R B G hRB hRG hBG hdom j₁ j₂ hj₁ hj₂ hcop hc₂
        i₁ h₁ i₂ hi₂ h₂ n u hn hu
  obtain ⟨u, hu⟩ := hlong (L + 1) (by omega)
  have hpt : c (i₂ + u * j₂ ^ k) = B := by
    have h0 := hu 0 (by omega)
    simpa using h0
  have hLe := hL (i₂ + u * j₂ ^ k) (L + 1) (by omega) (by rw [hpt]; exact hRB.symm)
    (fun t ht => by rw [hu t ht]; exact hpt.symm)
  omega

end MetaMathlibExt
