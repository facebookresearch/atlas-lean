/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.DuplicateDiagrams
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single cumulative Bernoulli sample bounds collision counts at every smaller history. -/

@[expose] public section

namespace FourFiveColouring

namespace DuplicateDiagrams

open Finset

private theorem fibres {α β : Type*} [DecidableEq β] (J : Finset α) (f : α → β)
    (p : β → Prop) [DecidablePred p] :
    (∑ s ∈ (J.image f).filter p, ((J.filter (fun u => f u = s)).card : ℝ)) =
      ((J.filter fun u => p (f u)).card : ℝ) := by
  exact_mod_cast (show (∑ s ∈ (J.image f).filter p, (J.filter (fun u => f u = s)).card) = _ by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    apply filter_congr
    intro x hx
    simp [mem_image_of_mem f hx])

/-- **Tail coefficient for duplicate witnesses.** For link coefficient $L$ and rate bound $Q$ use
$C(L,Q)=5\cdot80^4\cdot512L^2Q^4$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def cost (L : ℕ) (Q : ℝ) := 5 * 80 ^ 4 * (512 * (L : ℝ) ^ 2 * Q ^ 4)

/-- **Concentration of collision-diagram counts.** For a triple family let every $j$-pin link have
size at most $Ld^{3-j}$ for $0\leq j\leq3$, and at most that bound divided by $n$ for $j=1,2$.
Assume $L,d,n>0$, $k\in\{3,4\}$, $A\subseteq X$ pointwise and a nonnegative finite law with
inclusion masses $q^{|P|}$ for $X$, $q\geq0$, $qd\leq Q$ and $Q\geq1$. The mass of at least
$C(L,Q)d/\sqrt n$ size-$k$ collision diagrams completed by $A$ is at most $n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem collision_tail {E Ω : Type*} [DecidableEq E] [Fintype Ω] (F : Finset (Finset E))
    (hF : ∀ R ∈ F, R.card = 3) (c : ℕ → ℕ) (hc : ∀ Q, (link F Q).card ≤ c Q.card)
    {L d n k : ℕ} (hL : 0 < L) (hd : 0 < d) (hn : 0 < n) (hk : k = 3 ∨ k = 4)
    (hcap : ∀ j ≤ 3, c j ≤ L * d ^ (3 - j))
    (hsave : ∀ j, 1 ≤ j → j ≤ 2 → c j * n ≤ L * d ^ (3 - j))
    (A X : Ω → Finset E) (hAX : ∀ ω, A ω ⊆ X ω) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {q Q : ℝ} (hq : 0 ≤ q) (hQ : 1 ≤ Q) (hprob : q * d ≤ Q)
    (hlaw : ∀ T : Finset E, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card) :
    (∑ ω, if cost L Q * d / Real.sqrt n ≤ (((rows F k).filter fun u => need u ⊆ A ω).card : ℝ)
        then w ω else 0) ≤ 1 / (n : ℝ) ^ 10 := by
  classical
  let J := rows F k
  let D := J.image need
  let a (s : Finset E) : ℝ := (J.filter (fun u => need u = s)).card
  let B : ℝ := 512 * (L : ℝ) ^ 2 * Q ^ 4 * d / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq' : 0 ≤ Q := zero_le_one.trans hQ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcst : 0 < cost L Q := by unfold cost; positivity
  have ht : 0 < cost L Q * d / Real.sqrt n := by positivity
  have hmass (p : Finset E → Prop) [DecidablePred p] :
      (∑ s ∈ D.filter p, a s) = ((J.filter fun u => p (need u)).card : ℝ) := fibres J need p
  have hkD (s : Finset E) (hs : s ∈ D) : s.card = k := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨p,_,hf⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp hf).2
  have hlink (T : Finset E) (htk : T.card ≤ k) :
      (∑ s ∈ D with T ⊆ s, a s) * q ^ (k - T.card) ≤ B := by
    rw [hmass]
    apply (le_div_iff₀ hn').mpr
    let v := k - T.card
    have hv : k + 1 - T.card = v + 1 := by dsimp [v]; omega
    have hraw := pinned_rows F hF c hc hn hk hcap hsave T htk
    rw [hv] at hraw
    have h : (((J.filter fun u => T ⊆ need u).card : ℝ) * n) ≤ 512 * (L : ℝ) ^ 2 * d ^ (v + 1) := by
      exact_mod_cast hraw
    have hp : (q * d) ^ v ≤ Q ^ 4 := (pow_le_pow_left₀ (by positivity) hprob _).trans
      (pow_le_pow_right₀ hQ (by dsimp [v]; omega))
    calc
      _ = (((J.filter fun u => T ⊆ need u).card : ℝ) * n) * q ^ v := by dsimp [v]; ring
      _ ≤ (512 * (L : ℝ) ^ 2 * d ^ (v + 1)) * q ^ v := mul_le_mul_of_nonneg_right h (by positivity)
      _ = (512 * (L : ℝ) ^ 2 * d) * (q * d) ^ v := by rw [pow_succ,mul_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 512 * (L : ℝ) ^ 2 * d)).trans_eq
        (by ring)
  have tail := WeightedHypergraphMoment.upperTail_le D a (fun _ _ => Nat.cast_nonneg _) X w hw hq
    hlaw hkD (fun _ => B) (fun _ _ => hB) hlink 20 ht
  have factor : (∑ j ∈ range (k + 1), ((k * 20 : ℕ) : ℝ) ^ j * B) ≤
      cost L Q * d / n := by
    calc
      _ ≤ ∑ _j ∈ range (k + 1), (80 : ℝ) ^ 4 * B := by
        refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ hB
        refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((k * 20 : ℕ) : ℝ) ≤ 80 by
          exact_mod_cast (show k * 20 ≤ 80 by omega)) j).trans ?_
        exact pow_le_pow_right₀ (by norm_num) (by have hpin := mem_range.mp hj; omega)
      _ = ((k + 1 : ℕ) : ℝ) * (80 ^ 4 * B) := by simp
      _ ≤ 5 * (80 ^ 4 * B) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k + 1 ≤ 5 by omega)) (by positivity)
      _ = _ := by unfold cost; dsimp [B]; ring
  refine le_trans (sum_le_sum fun ω _ => ?_) (tail.trans ?_)
  · rw [hmass]
    have hsub : (J.filter fun u => need u ⊆ A ω) ⊆ J.filter (fun u => need u ⊆ X ω) :=
      fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.trans (hAX ω)⟩
    have hcards : ((J.filter fun u => need u ⊆ A ω).card : ℝ) ≤
        (J.filter fun u => need u ⊆ X ω).card := by exact_mod_cast card_le_card hsub
    split <;> rename_i h
    · rw [ite_eq_left (h.trans hcards)]
    · split <;> first | exact hw ω | rfl
  · have hsqrt := Real.sq_sqrt hn'.le
    calc
      _ ≤ (1 / Real.sqrt (n : ℝ)) ^ 20 := by
        apply pow_le_pow_left₀ (div_nonneg (sum_nonneg fun j _ => by positivity) ht.le)
        apply (div_le_div_iff₀ ht (Real.sqrt_pos.mpr hn')).mpr
        refine (mul_le_mul_of_nonneg_right factor (Real.sqrt_nonneg _)).trans_eq ?_
        field_simp
        exact hsqrt
      _ = _ := by rw [one_div,inv_pow,show 20 = 2 * 10 by decide,pow_mul,hsqrt,one_div]

end DuplicateDiagrams

end FourFiveColouring
