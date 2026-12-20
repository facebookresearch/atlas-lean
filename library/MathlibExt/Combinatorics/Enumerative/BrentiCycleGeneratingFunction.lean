/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq

/-! # Marking cycles in the excedance generating function -/

namespace MetaMathlibExt

open Finset PowerSeries

-- Reassemble the contribution of each cycle count. Taking the finite image avoids
-- any finiteness condition on the coefficient ring.
private theorem mark_fibers {ι R : Type*} [CommSemiring R] (S : Finset ι) (c : ι → ℕ)
    (w : ι → R) (q : R) :
    (∑ a ∈ S, w a * q ^ c a) = ∑ᶠ k : ℕ, q ^ k * ∑ a ∈ S.filter (fun a ↦ c a = k), w a := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := S.image c) (by
    intro k hk; by_contra hm
    have emp : S.filter (fun a ↦ c a = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro a ha
      obtain ⟨ha, h⟩ := Finset.mem_filter.mp ha
      exact hm (Finset.mem_image.mpr ⟨a, ha, h⟩)
    exact hk (by simp [emp]))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image c) (g := c)
    (fun a ha ↦ Finset.mem_image_of_mem c ha) (fun a ↦ w a * q ^ c a)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha
  rw [(Finset.mem_filter.mp ha).2, mul_comm]

/-- **Reweighting fixed-cycle classes.** Let $R$ be a commutative rational algebra, $x,q\in R$,
and $P_n$ any family of permutations of $n$ elements. Write $e(\sigma)$ for the number of
excedances of $\sigma$ and $c(\sigma)$ for its number of cycles, fixed points included. Suppose
$L(0)=0$ and, for every $k$,
$\sum_{n\ge0}\frac{u^n}{n!}\sum_{\sigma\in P_n,\,c(\sigma)=k}x^{e(\sigma)}=L(u)^k/k!$. Then
$\sum_{n\ge0}\frac{u^n}{n!}\sum_{\sigma\in P_n}x^{e(\sigma)}q^{c(\sigma)}=\exp(qL(u))$.

Source: I.-N. M. Rakotoson and F. Rakotondrajao, *Associated Stirling Eulerian Numbers and
Their q-Analogues*, [Corollaries 43–44, (40)–(41), p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=20),
give the fixed-cycle and cycle-weighted formulas for all permutations, and
[Theorem 35 and its proof, p. 18](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=18)
give the same argument for $r^+$-cycle permutations. Only its statement for an arbitrary
family is new here. -/
public theorem permExcedanceCycleEGF_eq_exp_of_fixed_cycles {R : Type*} [CommRing R] [Algebra ℚ R]
    (P : ∀ n, Equiv.Perm (Fin n) → Prop) [∀ n, DecidablePred (P n)] (x q : R)
    (L : PowerSeries R) (hL0 : constantCoeff L = 0)
    (h : ∀ k : ℕ, permExcedanceCycleEGF (fun n σ ↦ P n σ ∧ cycleQuotientCount σ = k) x 1 =
      ((k.factorial : ℚ)⁻¹) • L ^ k) :
    permExcedanceCycleEGF P x q = subst (C q * L) (exp R) := by
  classical
  have hs : HasSubst (C q * L) := HasSubst.of_constantCoeff_zero' (by simp [hL0])
  ext n
  rw [coeff_subst' hs, coeff_permExcedanceCycleEGF]
  let S := Finset.univ.filter (P n)
  let c : Equiv.Perm (Fin n) → ℕ := cycleQuotientCount
  let w := fun σ ↦ ((n.factorial : ℚ)⁻¹) • x ^ excedanceCount n σ
  calc
    _ = ∑ σ ∈ S, w σ * q ^ c σ := by simp [S, w, c, Finset.smul_sum]
    _ = ∑ᶠ k : ℕ, q ^ k * ∑ σ ∈ S.filter (fun σ ↦ c σ = k), w σ := mark_fibers S c w q
    _ = _ := by
      apply finsum_congr; intro k
      have part := congrArg (coeff n) (h k)
      rw [coeff_permExcedanceCycleEGF, coeff_smul] at part
      have weight : ∑ σ ∈ S.filter (fun a ↦ c a = k), w σ =
          ((k.factorial : ℚ)⁻¹) • coeff n (L ^ k) := by
        simpa only [S, c, w, Finset.filter_filter, ← Finset.smul_sum, one_pow, mul_one] using part
      rw [weight, coeff_exp, mul_pow, ← map_pow, coeff_C_mul]
      simp [Algebra.smul_def, mul_left_comm]

/-- **Brenti's excedance and cycle generating function.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ of $\{0, \dots, n-1\}$ let
$e(\sigma)$ be the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ the number of cycles of
$\sigma$, fixed points included. Let
$A(q,x,u) = \sum_{n \ge 0} \frac{u^n}{n!} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \in R[[u]]$,
the inner sum over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and $A(x,u) = A(1,x,u)$. If
$L \in R[[u]]$ has zero constant term and $\exp(L) = A(x,u)$, where
$\exp(F) = \sum_{m \ge 0} F^m/m!$, then $A(q,x,u) = \exp(qL)$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, [Corollary 44 (Brenti), (41), p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL28/Rakotoson/rakoto12.pdf#page=20).
The formal power is interpreted by exponential substitution in a commutative rational algebra. -/
public theorem permEGF_q_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    permExcedanceCycleEGF (fun _ _ => True) x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) := by
  apply permExcedanceCycleEGF_eq_exp_of_fixed_cycles _ x q L hL0
  intro k; rw [← permEGF_cycleCount_eq x k L hL0 hL]
  ext n; simp only [coeff_permExcedanceCycleEGF, true_and]

end MetaMathlibExt
