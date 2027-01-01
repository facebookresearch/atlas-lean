/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SurvivingStar
public import MathlibExt.Combinatorics.UniversalCycles.ProposalStars
import Mathlib.Data.Fintype.Sum

/-!
# A single exposure controlling root weights, active stars, and collision waste
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **One exposure controlling surviving roots, tests and collisions.** Under independent marks
with rational $0\le p_i\le1$ and $p_i\le a$, all proposals have size at most $k$. Available tiles
lie in $H$, have size $k$ and nonnegative weights. Let $W_e$ be the available weight at $e$. Its
joint weight with any distinct edge is at most $\tau$ for $e\in H$. Marking load differs from
$\eta$ by at most $\gamma$ on $H$, is at most $g=\eta+\gamma$ globally, and has distinct-pair
load at most $\lambda$. Take $a,\tau,\eta,\gamma,\lambda,t_r,t_s\ge0$, $t_r k\tau\le1$, $t_s
k\le1$, natural $s$, and tests $T_j\subseteq H$. Write $h=\max(k-1,0)$ and
$E_h=ahg+h\gamma+h^2\lambda$. Require $2\exp(t_r^2 k\tau W_e h g-t_r u_r)\le B$ for each host
edge. For each test of size $m$, require both $2\exp(t_s^2 k m g-t_s u_s)\le B$ and $\exp(k g^2
m)/2^s\le B$. If $(|H|+2|J|)B<1$, one positive-weight outcome satisfies all of the following.
Each untouched root has surviving weight within $W_e E_h+u_r$ of $W_e e^{-h\eta}$. The untouched
count of every test of size $m$ is within $m(ag+\gamma+\lambda)+u_s$ of $m e^{-\eta}$, and its
actual collision waste is at most $2k(k+1)s$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; simultaneous estimates)][glockKuhnLoOsthus2023]. -/
public theorem joint_tracked_exposure {m : ℕ} {E J : Type*} [DecidableEq E] [Fintype J]
    (P : Fin m → Finset E) (L : Finset (Fin m)) (H : Finset E) (T : J → Finset E)
    (inH : ∀ i ∈ L, P i ⊆ H) (test : ∀ j, T j ⊆ H) (v : Fin m → ℝ) (nn : ∀ i ∈ L, 0 ≤ v i)
    (p : Fin m → ℚ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) (size : ∀ i, (P i).card ≤ k)
    (shape : ∀ i ∈ L, (P i).card = k) (τ η γ l a tr ur ts us B : ℝ) (s : ℕ)
    (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hγ : 0 ≤ γ) (hl : 0 ≤ l) (ha : 0 ≤ a) (ht : 0 ≤ tr) (hs : 0 ≤ ts)
    (cap : ∀ i, (p i : ℝ) ≤ a) (scale : tr * (k * τ) ≤ 1) (st : ts * k ≤ 1)
    (joint : ∀ e ∈ H, ∀ f ≠ e, (∑ i ∈ L, if e ∈ P i ∧ f ∈ P i then v i else 0) ≤ τ)
    (load : ∀ e ∈ H, |(∑ i, if e ∈ P i then (p i : ℝ) else 0) - η| ≤ γ)
    (global : ∀ e, (∑ i, if e ∈ P i then (p i : ℝ) else 0) ≤ η + γ)
    (pair : ∀ f g : E, f ≠ g → (∑ i, if f ∈ P i ∧ g ∈ P i then (p i : ℝ) else 0) ≤ l) :
    let W := liveWeight P L v
    let h := ((k - 1 : ℕ) : ℝ)
    let err := a * (h * (η + γ)) + (h * γ + h ^ 2 * l)
    (∀ e ∈ H, 2 * Real.exp (tr ^ 2 * (k * τ) * (W e * (h * (η + γ))) - tr * ur) ≤ B) →
    (∀ j, 2 * Real.exp (ts ^ 2 * k * ((T j).card * (η + γ)) - ts * us) ≤ B) →
    (∀ j, Real.exp (k * (η + γ) ^ 2 * (T j).card) / 2 ^ s ≤ B) →
    ((H.card : ℝ) + 2 * Fintype.card J) * B < 1 → ∃ b : Fin m → Bool, 0 < proposalMass p b ∧
      (∀ e ∈ H, (∀ i, e ∈ P i → b i = false) →
        |liveWeight P (survivingTiles P L b) v e - W e * Real.exp (-(h * η))| ≤ W e * err + ur) ∧
      ∀ j, |((untouchedPart P (T j) b).card : ℝ) - (T j).card * Real.exp (-η)| ≤
        (T j).card * (a * (η + γ) + (γ + l)) + us ∧
        (collisionWaste P (T j) b).card ≤ 2 * k * (k + 1) * s := by
  classical
  intro W h err rootBudget starBudget collisionBudget budget
  let root (e : ↥H) (b : Fin m → Bool) := (∀ i, e.val ∈ P i → b i = false) ∧ W e * err + ur <
    |liveWeight P (survivingTiles P L b) v e - W e * Real.exp (-(h * η))|
  let star (j : J) (b : Fin m → Bool) := (T j).card * (a * (η + γ) + (γ + l)) + us <
    |((untouchedPart P (T j) b).card : ℝ) - (T j).card * Real.exp (-η)|
  let waste (j : J) (b : Fin m → Bool) := 2 * k * (k + 1) * s < (collisionWaste P (T j) b).card
  let bad := Sum.elim root (Sum.elim star waste)
  have prob (z : ↥H ⊕ (J ⊕ J)) : (∑ b, if bad z b then (proposalMass p b : ℝ) else 0) ≤ B := by
    rcases z with e | (j | j)
    · apply le_trans _ ((surviving_root_tail P L v nn e p valid k size shape τ η γ l a tr ur
        hτ hη hl ha ht cap scale (joint _ e.property)
        (fun i hi f hf ↦ load f (inH i hi hf)) pair).trans
          (rootBudget _ e.property))
      apply le_of_eq; apply Finset.sum_congr rfl; intro b _
      by_cases ev : root e b
      · rw [ite_eq_left ev]; exact ite_eq_left (show bad (Sum.inl e) b from ev)
      · rw [ite_eq_right ev]; exact ite_eq_right (show ¬bad (Sum.inl e) b from ev)
    · exact (surviving_star_tail P (T j) p valid k size η γ l a ts us hη hl ha hs cap st
        (fun e he ↦ load e (test j he)) pair).trans (starBudget j)
    · apply le_trans _ ((collision_waste_tail P p valid k size (η + γ) (add_nonneg hη hγ) global
        (T j) s).trans (collisionBudget j))
      apply le_of_eq; apply Finset.sum_congr rfl; intro b _
      by_cases ev : waste j b
      · rw [ite_eq_left ev]; exact ite_eq_left (show bad (Sum.inr (Sum.inr j)) b from ev)
      · rw [ite_eq_right ev]; exact ite_eq_right (show ¬bad (Sum.inr (Sum.inr j)) b from ev)
  have room : (Fintype.card (↥H ⊕ (J ⊕ J)) : ℝ) * B < 1 := by
    simpa only [Fintype.card_sum,Fintype.card_coe,Nat.cast_add,two_mul] using budget
  obtain ⟨b,pos,good⟩ := avoid_proposal_events p valid bad B prob room
  refine ⟨b,pos,fun e he alive ↦ le_of_not_gt (fun neg ↦ good (Sum.inl ⟨e,he⟩) ⟨alive,neg⟩),
    fun j ↦ ⟨le_of_not_gt (good (Sum.inr (Sum.inl j))),le_of_not_gt (good (Sum.inr (Sum.inr j)))⟩⟩

end MathlibExt.Combinatorics.UniversalCycles
