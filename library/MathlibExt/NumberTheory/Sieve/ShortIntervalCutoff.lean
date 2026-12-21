/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Sieve.ThreePrimeLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Admissibility with the one-fifth exponent bound

The two coefficient bounds below are those of Lemma 12, including the
$2\varepsilon$ loss. We work with a slightly reduced cutoff, not just the
limiting polygon at $\theta=21/40$.
-/

namespace MetaMathlibExt.Buchstab

/-- **Exponent bound inside a Buchstab strip.** If $h\ge1$ and
$1/2-2h(\theta-1/2)\le a\le1/2-2(h-1)(\theta-1/2)$, then the maximum of
$(2h(1-\theta)-a)/(2h-1)$ and $(2(h-1)\theta+a)/(2h-1)$ is at most $1/2$.

Source: [Baker, Harman and Pintz, *The difference between consecutive primes, II*
(§3, (3.16), (3.20) and Lemma 12)][baker2001difference]. -/
public theorem strip_max_le_half {θ a : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hl : 1 / 2 - 2 * h * (θ - 1 / 2) ≤ a)
    (hu : a ≤ 1 / 2 - 2 * ((h : ℝ) - 1) * (θ - 1 / 2)) :
    max ((2 * h * (1 - θ) - a) / (2 * h - 1))
        ((2 * ((h : ℝ) - 1) * θ + a) / (2 * h - 1)) ≤ 1 / 2 := by
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hd : 0 < 2 * (h : ℝ) - 1 := by linarith
  rw [max_le_iff, div_le_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith

/-- **A uniform exponent cutoff for both comparisons.** If $\theta\le 7/13$ and
$u\le 1/2$, then every $b\le(3\theta-1)/2-2\varepsilon$ satisfies both upper
bounds of Lemma 12 with $\alpha^*=u$, including the factor $1/5$ in the second.

Source: [Baker, Harman and Pintz, *The difference between consecutive primes, II*
(§3, Lemma 12, p. 543)][baker2001difference]. -/
public theorem uniform_cutoff_le {θ ε u b : ℝ} (hθ : θ ≤ 7 / 13) (hu : u ≤ 1 / 2)
    (hb : b ≤ (3 * θ - 1) / 2 - 2 * ε) :
    b ≤ min ((3 * θ + 1 - 4 * u) / 2) ((3 + θ - 4 * u) / 5) - 2 * ε := by
  rw [le_sub_iff_add_le, le_min_iff]
  constructor <;> linarith

/-- **Three-prime integral at an exact interval exponent.** For $0\le\varepsilon\le
1/10^6$ take $\theta+\varepsilon=21/40$ and $c=(3\theta-1)/2-2\varepsilon$.
Then the three-prime integral over $c\le b\le1/3$, $b\le a\le1-2b$ is below $0.0864$.
This concerns only this integral, not the other regions of the sieve. -/
public theorem three_prime_loss_with_slack {θ ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1000000)
    (hθ : θ + ε = 21 / 40) :
    (∫ b in ((3 * θ - 1) / 2 - 2 * ε)..(1 / 3 : ℝ),
      ∫ a in b..(1 - 2 * b), 1 / (a * b * (1 - a - b))) < 864 / 10000 := by
  apply three_prime_loss_lt <;> linarith

/-- **Grouping alternatives for the third prime of region C.** For exponents
$b\le a$, $3b\le 1-a$, $a+b+2d\le1$ and $1/4\le c$, either $a\le c$ and
$b+d\le1/2$, or $c<a$ and one of these two alternatives holds:
$a+d\le1/2$ and $b\le c$, or $(1-a-b-d)+b<1/2$ and $b\le c$. The last exchanges
the first prime with the remaining factor.

Source: [Baker, Harman and Pintz, *The difference between consecutive primes, II*
(§6, p. 561, region C)][baker2001difference]. -/
public theorem region_C_grouping {a b d c : ℝ} (hba : b ≤ a) (hreg : 3 * b ≤ 1 - a)
    (hs : a + b + 2 * d ≤ 1) (hc : 1 / 4 ≤ c) :
    (a ≤ c ∧ b + d ≤ 1 / 2) ∨ (c < a ∧ b ≤ c ∧
      (a + d ≤ 1 / 2 ∨ (1 - a - b - d) + b < 1 / 2)) := by
  rcases le_or_gt a c with h | h
  · exact Or.inl ⟨h, by linarith⟩
  · refine Or.inr ⟨h, by linarith, ?_⟩
    rcases le_or_gt (a + d) (1 / 2) with hd | hd
    · exact Or.inl hd
    · exact Or.inr (by linarith)

/-- **The remaining grouped exponent in region D.** If $1/3\le a\le1/2$,
$b\le\max((1-a)/3,a/2)$ and $d\le b$, then both $b$ and $d$ are at most $1/4$.
When $a+d\le1/2$ we can group $a+d$ with $b$; otherwise we can group the
complement $1-a-b-d$ together with $b$, leaving $d$ as the second exponent.
In the latter case the grouped exponent is strictly below $1/2$.
This gives the upper bounds for one more decomposition, not an asymptotic formula. -/
public theorem region_D_grouping {a b d : ℝ} (hlo : 1 / 3 ≤ a) (hhi : a ≤ 1 / 2)
    (hb : b ≤ max ((1 - a) / 3) (a / 2)) (hd : d ≤ b) :
    b ≤ 1 / 4 ∧ d ≤ 1 / 4 ∧
      (a + d ≤ 1 / 2 ∨ (1 - a - b - d) + b < 1 / 2) := by
  have h : b ≤ 1 / 4 := hb.trans (max_le (by linarith) (by linarith))
  refine ⟨h, hd.trans h, ?_⟩
  rcases le_or_gt (a + d) (1 / 2) with hs | hs
  · exact Or.inl hs
  · exact Or.inr (by linarith)

/-- **Admissible exponent pairs for the third prime in region D.** Let
$\theta+\varepsilon=21/40$, $0\le\varepsilon\le 10^{-6}$, $1/3\le a\le1/2$,
$0\le d\le b\le\max((1-a)/3,a/2)$ and $a+b+2d\le1$. If $a+d\le1/2$, take
$(u,v)=(a+d,b)$; otherwise take $(u,v)=(1-a-d,d)$. Then $0\le u\le1/2$,
$0\le v$, and for every $s\le 1/2$ the second exponent satisfies
$v\le\min((3\theta+1-4s)/2,(3+\theta-4s)/5)-2\varepsilon$.
The conclusion checks the length inequalities, not the analytic hypotheses of Lemma 12. -/
public theorem region_D_admissible {a b d θ ε : ℝ} (hlo : 1 / 3 ≤ a) (hhi : a ≤ 1 / 2)
    (hb : b ≤ max ((1 - a) / 3) (a / 2)) (hd : d ≤ b) (hd₀ : 0 ≤ d)
    (hs : a + b + 2 * d ≤ 1) (hθ : θ + ε = 21 / 40)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 1000000) :
    let u := if a + d ≤ 1 / 2 then a + d else 1 - a - d
    let v := if a + d ≤ 1 / 2 then b else d
    0 ≤ u ∧ u ≤ 1 / 2 ∧ 0 ≤ v ∧ ∀ s : ℝ, s ≤ 1 / 2 →
      v ≤ min ((3 * θ + 1 - 4 * s) / 2) ((3 + θ - 4 * s) / 5) - 2 * ε := by
  obtain ⟨hb', hd', _⟩ := region_D_grouping hlo hhi hb hd
  dsimp only
  split <;> refine ⟨by linarith, by linarith, by linarith, fun s h => ?_⟩ <;>
    exact uniform_cutoff_le (by linarith) h (by linarith)

end MetaMathlibExt.Buchstab
