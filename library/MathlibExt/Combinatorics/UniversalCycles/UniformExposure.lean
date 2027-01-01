/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.JointExposure
public import MathlibExt.Combinatorics.UniversalCycles.NibbleScale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Uniform one-round exposure at polynomially many tests
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Uniform exposure with root, test and collision bounds.** Fix $k>0$, natural $d$ and
$C,\eta,\xi>0$. There are $\gamma,N>0$ such that for $n\ge N$ the following holds. Available
tiles and tests lie in $H$, each $|T_j|\le n$, and $|H|+2|J|\le3n^d$. Tiles have at most $k$
edges, exactly $k$ when available. Available weights are nonnegative, with live weight $W_e\le2$
on $H$ and joint weight at most $C/n$ through any $e\in H$ and any distinct edge. Independent
rational marking probabilities lie in $[0,1]$ and are at most $C/n$. Their load is within
$\gamma$ of $\eta$ on $H$, at most $\eta+\gamma$ globally, with distinct-pair load at most $C/n$.
One positive-mass outcome gives every untouched host edge surviving weight within $\xi$ of $W_e
e^{-(k-1)\eta}$. Every untouched test size is within $\xi n$ of $|T_j|e^{-\eta}$, and its
collision waste is at most $C_k\eta^2 n$, where $C_k=2k(k+1)((4k+1)/\log2+1)$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; uniform exposure estimates)][glockKuhnLoOsthus2023]. -/
public theorem uniform_tracked_exposure (k d : ℕ) (hk : 0 < k) (η C ξ : ℝ) (hη : 0 < η)
    (hc : 0 < C) (hx : 0 < ξ) : ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∀ {m : ℕ} {E J : Type*} [DecidableEq E] [Fintype J] (P : Fin m → Finset E)
      (L : Finset (Fin m)) (H : Finset E) (T : J → Finset E), (∀ i ∈ L, P i ⊆ H) →
      (∀ j, T j ⊆ H) → (∀ j, (T j).card ≤ n) → H.card + 2 * Fintype.card J ≤ 3 * n^d →
      ∀ (v : Fin m → ℝ), (∀ i ∈ L, 0 ≤ v i) → (∀ e ∈ H, liveWeight P L v e ≤ 2) →
      ∀ (p : Fin m → ℚ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, (P i).card ≤ k) →
      (∀ i ∈ L, (P i).card = k) → (∀ i, (p i : ℝ) ≤ C/n) →
      (∀ e ∈ H, ∀ f ≠ e, (∑ i ∈ L, if e ∈ P i ∧ f ∈ P i then v i else 0) ≤ C/n) →
      (∀ e ∈ H, |(∑ i, if e ∈ P i then (p i : ℝ) else 0) - η| ≤ γ) →
      (∀ e, (∑ i, if e ∈ P i then (p i : ℝ) else 0) ≤ η + γ) →
      (∀ e f : E, e ≠ f → (∑ i, if e ∈ P i ∧ f ∈ P i then (p i : ℝ) else 0) ≤ C/n) →
      ∃ b : Fin m → Bool, 0 < proposalMass p b ∧ (∀ e ∈ untouchedPart P H b,
        |liveWeight P (survivingTiles P L b) v e - liveWeight P L v e *
          Real.exp (-(((k-1 : ℕ) : ℝ) * η))| ≤ ξ) ∧ ∀ j,
        |((untouchedPart P (T j) b).card : ℝ) - (T j).card * Real.exp (-η)| ≤ ξ*n ∧
        ((collisionWaste P (T j) b).card : ℝ) ≤ collisionCoefficient k * η^2 * n := by
  classical
  obtain ⟨γ,gp,_,N,np,scales⟩ := nibble_round_scales k d hk η C ξ hη hc hx
  refine ⟨γ,gp,N,np,?_⟩
  intro n large m E J de fj P L H T inH tests short events v nonneg lim p ok size shape cap
    joint near global pair
  let z := C / n
  let h := ((k-1 : ℕ) : ℝ)
  have hp : 0 < (n : ℝ) := by exact_mod_cast np.trans_le large
  have zp : 0 ≤ z := div_nonneg hc.le hp.le
  have hn : 0 ≤ h := Nat.cast_nonneg _
  have beta := add_nonneg hη.le gp.le
  obtain ⟨tr,ts,B,s,trp,tsp,bp,sc,st,er,es,rt,star,waste,budget,loss⟩ := scales n large
  let err := z * (h * (η + γ)) + (h * γ + h ^ 2 * z)
  have ep : 0 ≤ err := by dsimp only [err]; positivity
  have mono (x y : ℝ) (le : x ≤ y) : 2 * Real.exp x ≤ 2 * Real.exp y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) (by norm_num)
  have testSize (j) : ((T j).card : ℝ) ≤ n := by exact_mod_cast short j
  obtain ⟨b,pos,root,stars⟩ := joint_tracked_exposure P L H T inH tests v nonneg p ok k size shape z
    η γ z z tr (ξ/2) ts (ξ/2*n) B s zp hη.le gp.le zp zp trp tsp cap sc st joint near global pair
    (fun e he ↦ (mono _ _ (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (lim e he) (mul_nonneg hn beta))
      (mul_nonneg (sq_nonneg tr) (mul_nonneg (Nat.cast_nonneg k) zp))) _)).trans rt)
    (fun j ↦ (mono _ _ (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (testSize j) beta)
      (mul_nonneg (sq_nonneg ts) (Nat.cast_nonneg k)))
      _)).trans star)
    (fun j ↦ (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (testSize j) (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (η+γ)))))
      (by positivity)).trans waste)
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast events) bp).trans_lt budget)
  refine ⟨b,pos,fun e he ↦ ?_,fun j ↦ ⟨?_,?_⟩⟩
  · simp only [untouchedPart, Finset.mem_filter] at he
    obtain ⟨live,alive⟩ := he
    have errBound : 2 * err + ξ/2 ≤ ξ := er
    exact (root e live alive).trans ((add_le_add (mul_le_mul_of_nonneg_right (lim e live) ep)
      (le_refl (ξ/2))).trans errBound)
  · apply (stars j).1.trans
    have nn : 0 ≤ z * (η + γ) + (γ + z) := by positivity
    have bound := mul_le_mul_of_nonneg_right (testSize j) nn
    have endBound := mul_le_mul_of_nonneg_right es hp.le
    change _ ≤ ξ * n; dsimp only [z] at nn bound; nlinarith only [bound,endBound]
  · exact (show ((collisionWaste P (T j) b).card : ℝ) ≤ ((2*k*(k+1)*s : ℕ) : ℝ) by
      exact_mod_cast (stars j).2).trans loss

end MathlibExt.Combinatorics.UniversalCycles
