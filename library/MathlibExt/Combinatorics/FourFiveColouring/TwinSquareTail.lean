/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TwinSquareRows
public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateTail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed thirty-second moment suffices for a union bound over pairs of roots. -/

@[expose] public section

namespace FourFiveColouring

namespace TwinSquareRows

open Finset DuplicateDiagrams MarkedTriangleIncidence AlternatingSquare

/-- **Tail coefficient for twin diagrams.** For historical rate bound $Q$, take $F(Q)=5\cdot128^4
C_*Q^4$, where $C_*$ is the uniform twin-diagram coefficient.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def factor (Q : ℝ) := 5 * 128 ^ 4 * ((coeff : ℝ) * Q ^ 4)

private theorem by_support {E : Type*} [DecidableEq E] (J : Finset (Row E))
    (p : Finset E → Prop) [DecidablePred p] :
    (∑ s ∈ (J.image need).filter p, ((J.filter fun u => need u = s).card : ℝ)) =
      ((J.filter fun u => p (need u)).card : ℝ) := by
  exact_mod_cast (show (∑ s ∈ (J.image need).filter p, (J.filter fun u => need u = s).card) = _ by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    apply filter_congr
    intro u hu
    simp [mem_image_of_mem need hu])

/-- **Large activated twin-diagram counts are unlikely.** For disjoint supports on $n>0$ vertices
with at most $n$ colours, take $2\leq k\leq4$ and a nonnegative finite law with inclusion
probabilities $q^{|S|}$ in $X$. If $q\geq0$, $qn^3\leq Q$ and $Q\geq1$, the probability of at
least $F(Q)n^3/\sqrt n$ size-$k$ twin diagrams whose required labels all lie in $X$ is at most
$n^{-16}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {V C Ω : Type*} [Fintype V] [Fintype C] [Fintype Ω] [DecidableEq V] [DecidableEq C]
    (B : Finset (Label V C)) (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    {e a : Label V C} (hd : Disjoint ((chart V C).support e) ((chart V C).support a))
    (k : ℕ) (h₂ : 2 ≤ k) (h₄ : k ≤ 4) (X : Ω → Finset (Label V C)) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {q Q : ℝ} (hq : 0 ≤ q) (hQ : 1 ≤ Q) (hprob : q * (Fintype.card V : ℝ) ^ 3 ≤ Q)
    (hlaw : ∀ S : Finset (Label V C), (∑ ω, if S ⊆ X ω then w ω else 0) = q ^ S.card) :
    let n := Fintype.card V
    let J := diagrams (triples (system B) e) (triples (system B) a) k
    (∑ ω, if factor Q * (n : ℝ) ^ 3 / Real.sqrt n ≤
        ((J.filter fun u => need u ⊆ X ω).card : ℝ) then w ω else 0) ≤ 1 / (n : ℝ) ^ 16 := by
  classical
  let n := Fintype.card V
  let d : ℝ := (n : ℝ) ^ 3
  let J := diagrams (triples (system B) e) (triples (system B) a) k
  let D := J.image need
  let W (s : Finset (Label V C)) : ℝ := (J.filter (fun u => need u = s)).card
  let M : ℝ := coeff * Q ^ 4 * d / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < d := pow_pos hn' _
  have hq' : 0 < Q := zero_lt_one.trans_le hQ
  have hR : 0 < (coeff : ℝ) := by exact_mod_cast (by decide : 0 < coeff)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcost : 0 < factor Q := by unfold factor; positivity
  have ht : 0 < factor Q * d / Real.sqrt n := by positivity
  have hmass (p : Finset (Label V C) → Prop) [DecidablePred p] :
      (∑ s ∈ D.filter p, W s) = ((J.filter fun u => p (need u)).card : ℝ) := by_support J p
  have hlink (P : Finset (Label V C)) (hpk : P.card ≤ k) :
      (∑ s ∈ D with P ⊆ s, W s) * q ^ (k - P.card) ≤ M := by
    rw [hmass]
    apply (le_div_iff₀ hn').mpr
    let j := k - P.card
    have he : k + 1 - P.card = j + 1 := by dsimp [j]; omega
    have hraw := pinned B hk hn hd k h₂ h₄ P hpk
    have h : (((J.filter fun u => P ⊆ need u).card : ℝ) * n) ≤ (coeff : ℝ) * d ^ (j + 1) := by
      dsimp [d]
      exact_mod_cast (show (J.filter fun u => P ⊆ need u).card * n ≤ coeff * (n ^ 3) ^ (j + 1) by
        simpa only [← he] using hraw)
    have hp : (q * d) ^ j ≤ Q ^ 4 := (pow_le_pow_left₀ (by positivity) hprob _).trans
      (pow_le_pow_right₀ hQ (by dsimp [j]; omega))
    calc
      _ = (((J.filter fun u => P ⊆ need u).card : ℝ) * n) * q ^ j := by dsimp [j]; ring
      _ ≤ ((coeff : ℝ) * d ^ (j + 1)) * q ^ j := mul_le_mul_of_nonneg_right h (by positivity)
      _ = ((coeff : ℝ) * d) * (q * d) ^ j := by rw [pow_succ,mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp
        (by positivity : 0 ≤ (coeff : ℝ) * d)).trans_eq (by ring)
  have uni (S : Finset (Label V C)) (hS : S ∈ D) : S.card = k := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hS
    exact (mem_diagrams.mp hu).2.2.2.2
  have tail' := WeightedHypergraphMoment.upperTail_le D W (fun _ _ => Nat.cast_nonneg _) X w hw hq
    hlaw uni (fun _ => M) (fun _ _ => hM) hlink 32 ht
  have scale : (∑ j ∈ range (k + 1), ((k * 32 : ℕ) : ℝ) ^ j * M) ≤ factor Q * d / n := by
    calc
      _ ≤ ∑ _j ∈ range (k + 1), (128 : ℝ) ^ 4 * M := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ hM
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast
          (show k * 32 ≤ 128 by omega)) j).trans (pow_le_pow_right₀ (by norm_num)
          (by have hpin := mem_range.mp hj; omega))
      _ = ((k + 1 : ℕ) : ℝ) * (128 ^ 4 * M) := by simp
      _ ≤ 5 * (128 ^ 4 * M) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k + 1 ≤ 5 by omega)) (by positivity)
      _ = _ := by unfold factor; dsimp [M]; ring
  have hsqrt := Real.sq_sqrt hn'.le
  simp_rw [hmass] at tail'
  refine tail'.trans ?_
  calc
    _ ≤ (1 / Real.sqrt (n : ℝ)) ^ 32 := by
      apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j _ => by positivity) ht.le)
      apply (div_le_div_iff₀ ht (Real.sqrt_pos.mpr hn')).mpr
      refine (mul_le_mul_of_nonneg_right scale (Real.sqrt_nonneg _)).trans_eq ?_
      field_simp
      exact hsqrt
    _ = _ := by rw [one_div, inv_pow, show 32 = 2 * 16 by decide, pow_mul, hsqrt, one_div]

end TwinSquareRows

end FourFiveColouring
