/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ExposureTransfer
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Actual surviving tile degrees at untouched roots
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Weight of available tiles through a root.** Sum the given real weights of available
indices $i$ whose physical tile contains the root edge $e$. Repeated physical tiles with
different proposal indices are counted with their own weights.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble degrees)][glockKuhnLoOsthus2023]. -/
@[expose] public def liveWeight {I E : Type*} [DecidableEq E] (P : I → Finset E) (L : Finset I)
    (v : I → ℝ) (e : E) := ∑ i ∈ L.filter (fun i ↦ e ∈ P i), v i

/-- **Tiles surviving the entire exposure.** Retain a tile $P_i$ with $i\in L$ when no proposed
tile meets it, including proposals later rejected for collisions. Thus removed test edges
need separate waste accounting in the final packing.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble rounds)][glockKuhnLoOsthus2023]. -/
@[expose] public def survivingTiles {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (L : Finset I) (b : I → Bool) :=
  L.filter fun i ↦ ∀ j ∈ marksOn P (P i), b j = false

private theorem live_erase {m : ℕ} {E : Type*} [DecidableEq E] (P : Fin m → Finset E) (e : E)
    (L : Finset (Fin m)) (v : Fin m → ℝ) (b : Fin m → Bool) (alive : ∀ j, e ∈ P j → b j = false) :
    liveWeight P (survivingTiles P L b) v e = ∑ i ∈ L.filter (fun i ↦ e ∈ P i),
      if ∀ j ∈ marksOn P ((P i).erase e), b j = false then v i else 0 := by
  classical
  rw [liveWeight,← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ ↦ rfl); ext i
  have equiv : (∀ j ∈ marksOn P (P i), b j = false) ↔ ∀ j ∈ marksOn P ((P i).erase e),
      b j = false := by
    constructor
    · intro all j hj; obtain ⟨f,hf,hj⟩ := Finset.mem_biUnion.mp hj
      exact all j (Finset.mem_biUnion.mpr ⟨f, Finset.mem_of_mem_erase hf,hj⟩)
    · intro rest j hj; obtain ⟨f,hf,hj⟩ := Finset.mem_biUnion.mp hj
      by_cases eq : f = e
      · exact alive j (eq ▸ (Finset.mem_filter.mp hj).2)
      · exact rest j (Finset.mem_biUnion.mpr ⟨f,Finset.mem_erase.mpr ⟨eq,hf⟩,hj⟩)
  simp only [survivingTiles,Finset.mem_filter,equiv]; tauto

/-- **Two-sided tail for weight at a surviving root.** Fix an edge $e$. All proposals have size
at most $k$; available tiles have size $k$, nonnegative weights, total weight $W$ through $e$,
and joint weight at most $\tau$ through $e$ and any other edge. Mark independently with rational
$p_i\in[0,1]$ bounded by $a$. Marking loads on available tile edges differ from $\eta$ by at most
$\gamma$; distinct-pair marking loads are at most $\lambda$. Take $a,\eta,\lambda,\tau,t\ge0$ and
$tk\tau\le1$. Put $h=\max(k-1,0)$ (natural subtraction, also for $k=0$), $g=\eta+\gamma$ and
$E_h=ahg+h\gamma+h^2\lambda$. The probability that no mark hits $e$ and its surviving tile weight
differs from $We^{-h\eta}$ by more than $W E_h+u$ is at most $2\exp(t^2 k\tau W h g-tu)$. This is
a joint event under the original product law, not a conditional tail.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; rooted trajectory estimate)][glockKuhnLoOsthus2023]. -/
public theorem surviving_root_tail {m : ℕ} {E : Type*} [DecidableEq E] (P : Fin m → Finset E)
    (L : Finset (Fin m)) (v : Fin m → ℝ) (nn : ∀ i ∈ L, 0 ≤ v i) (e : E)
    (p : Fin m → ℚ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) (size : ∀ i, (P i).card ≤ k)
    (shape : ∀ i ∈ L, (P i).card = k) (τ η γ l a t u : ℝ) (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (hl : 0 ≤ l) (ha : 0 ≤ a) (ht : 0 ≤ t) (cap : ∀ i, (p i : ℝ) ≤ a) (scale : t * (k * τ) ≤ 1)
    (joint : ∀ f ≠ e, (∑ i ∈ L, if e ∈ P i ∧ f ∈ P i then v i else 0) ≤ τ)
    (load : ∀ i ∈ L, ∀ f ∈ P i, |(∑ j, if f ∈ P j then (p j : ℝ) else 0) - η| ≤ γ)
    (pair : ∀ f g : E, f ≠ g → (∑ i, if f ∈ P i ∧ g ∈ P i then (p i : ℝ) else 0) ≤ l) :
    let W := liveWeight P L v e
    let h := ((k - 1 : ℕ) : ℝ)
    let err := a * (h * (η + γ)) + (h * γ + h ^ 2 * l)
    (∑ b : Fin m → Bool, if (∀ j, e ∈ P j → b j = false) ∧
      W * err + u < |liveWeight P (survivingTiles P L b) v e - W * Real.exp (-(h * η))| then
      (proposalMass p b : ℝ) else 0) ≤
        2 * Real.exp (t ^ 2 * (k * τ) * (W * (h * (η + γ))) - t * u) := by
  classical
  intro W h err
  let J := L.filter fun i ↦ e ∈ P i
  let F (i : Fin m) := (P i).erase e
  have ij (i) (hi : i ∈ J) : i ∈ L ∧ e ∈ P i := Finset.mem_filter.mp hi
  have X (f) : (∑ i ∈ J, if f ∈ F i then v i else 0) ≤ τ := by
    by_cases same : f = e
    · subst f; simpa only [F,Finset.notMem_erase,↓reduceIte,Finset.sum_const_zero] using hτ
    · rw [Finset.sum_filter]; apply le_trans _ (joint f same); apply Finset.sum_le_sum; intro i _
      by_cases inE : e ∈ P i <;> simp [F,same,inE]
  have rate := profile_exposure P J F v (fun i hi ↦ nn i (ij i hi).1) p valid k (k-1) size
    (fun i hi ↦ by dsimp only [F]; rw [Finset.card_erase_of_mem (ij i hi).2,shape i (ij i hi).1])
    τ η γ l a t u hτ hη hl ha ht cap scale X
    (fun i hi f hf ↦ load i (ij i hi).1 f (Finset.mem_of_mem_erase hf)) pair
  obtain ⟨near,up,lo⟩ := rate
  apply transfer_exposure_tails _ _ _ _ _ (fun b hb ↦ live_erase P e L v b hb) _ _ _ _ _ near up lo
  intro b; apply Rat.cast_nonneg.mpr; apply Finset.prod_nonneg; intro i _; split_ifs
  · exact (valid i).1
  · exact sub_nonneg.mpr (valid i).2

end MathlibExt.Combinatorics.UniversalCycles
