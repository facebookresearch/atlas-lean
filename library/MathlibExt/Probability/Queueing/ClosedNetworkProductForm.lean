/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.ClosedRoutingBalance
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
public import Mathlib.Data.Sym.Card

/-! # Gordon–Newell equilibrium for a closed network of single-server queues

A multiset of station labels represents a queue-length vector: the multiplicity of a label is
its queue length. Removing the customer in service leaves a multiset of size one less. For each
such residual configuration, lift a copy of the routing generator to the full state space.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory
open scoped Sym

namespace StochasticMatrix

variable {m : ℕ}
local notation "S" => Fin (m + 1)

-- Each row has a single 1: add one customer at station i to the residual configuration z.
local notation "U[" z "]" => (of fun i x ↦ ite (x = Sym.cons i z) (1 : ℝ) 0)

/-- **Queue-length generator of a closed single-server network.**
For fixed population $K\ge1$, real parameters $\mu_i$ and a routing matrix $P$, a state is a
multiset of $K$ station labels. For positive service rates these parameters specify exponential
service at each occupied station and routing from $i$ to $j$ with probability $p_{ij}$.
For $i\ne j$ the rate of moving one customer from $i$ to $j$ is $\mu_i p_{ij}$, provided $i$ is
occupied; other off-diagonal rates vanish. The diagonal is minus the sum of outgoing rates,
excluding routings back to the same station.

Source: O. J. Boxma, *Stochastic Performance Modelling*,
[§7.2 and §7.6, pp. 52 and 58–59](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=52),
for the service and routing model. The matrix here records state-changing transitions. -/
noncomputable def closedNetworkGenerator (P : StochasticMatrix m) (service : S → ℝ) (k : ℕ) :
    Matrix (Sym S (k + 1)) (Sym S (k + 1)) ℝ :=
  ∑ z : Sym S k, U[z]ᵀ * (diagonal service * (of P.prob - 1)) * U[z]

private abbrev weight {k : ℕ} (v : S → ℝ) (x : Sym S k) := ∏ i, v i ^ x.val.count i

private lemma weight_insert {k : ℕ} (v : S → ℝ) (z : Sym S k) (i : S) :
    weight v (i ::ₛ z) = weight v z * v i := by
  change (∏ j, v j ^ (i ::ₘ z.val).count j) = _
  simp only [Multiset.count_cons, pow_add, prod_mul_distrib, weight]
  congr 1
  simp

private lemma block_entry {k : ℕ} (z : Sym S k) (B : Matrix S S ℝ) (x y : Sym S (k + 1)) :
    (U[z]ᵀ * B * U[z]) x y =
      ∑ j, ∑ i, if y = j ::ₛ z ∧ x = i ::ₛ z then B i j else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, ite_and, sum_ite_irrel, sum_const_zero]

-- A state-changing transfer determines its source, destination and residual population uniquely.
private lemma transfer_unique {k : ℕ} {i j a b : S} {z u : Sym S k} (hij : i ≠ j)
    (hx : i ::ₛ z = a ::ₛ u) (hy : j ::ₛ z = b ::ₛ u) : a = i ∧ b = j ∧ u = z := by
  have count := fun {p q : S} (e : p ::ₛ z = q ::ₛ u) ↦
    congrArg (fun v : Sym S (k + 1) ↦ v.val.count i) e
  have h₁ := count hx
  have h₂ := count hy
  change (i ::ₘ z.val).count i = (a ::ₘ u.val).count i at h₁
  change (j ::ₘ z.val).count i = (b ::ₘ u.val).count i at h₂
  simp only [Multiset.count_cons, ite_eq_right hij] at h₁ h₂
  have ha : a = i := by
    by_contra hn
    have he : z.val.count i + 1 = u.val.count i := by simpa [Ne.symm hn] using h₁
    have hle : u.val.count i ≤ z.val.count i := by
      calc u.val.count i ≤ u.val.count i + (if i = b then 1 else 0) := Nat.le_add_right ..
           _ = z.val.count i := by simpa only [add_zero] using h₂.symm
    omega
  subst a
  obtain rfl := (Sym.cons_inj_right i z u).mp hx
  exact ⟨rfl, ((Sym.cons_inj_left j b z).mp hy).symm, rfl⟩

/-- **Transition rate for a single customer transfer.** With residual population $z$, moving a
customer from $i$ to a different station $j$ has generator entry $\mu_i p_{ij}$ from $z+e_i$
to $z+e_j$, irrespective of how many customers are queued at $i$.

Source: O. J. Boxma, *Stochastic Performance Modelling*,
[§7.2, p. 52 and §7.6, pp. 58–59](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=52),
for single-server service and Markov routing in the closed network. -/
theorem closedNetworkGenerator_transfer (P : StochasticMatrix m) (μ : S → ℝ) {k : ℕ}
    (z : Sym S k) {i j : S} (hij : i ≠ j) :
    P.closedNetworkGenerator μ k (i ::ₛ z) (j ::ₛ z) = μ i * P.prob i j := by
  let B := diagonal μ * (of P.prob - 1)
  have term (u : Sym S k) (b a : S) :
      (if j ::ₛ z = b ::ₛ u ∧ i ::ₛ z = a ::ₛ u then B a b else 0) =
        if u = z then if b = j then if a = i then B i j else 0 else 0 else 0 := by
    by_cases h : j ::ₛ z = b ::ₛ u ∧ i ::ₛ z = a ::ₛ u
    · obtain ⟨rfl, rfl, rfl⟩ := transfer_unique hij h.2 h.1; simp
    · rw [ite_eq_right h]; split_ifs with hu hb ha
      · exact (h (by simp [hu, hb, ha])).elim
      all_goals rfl
  change (∑ u : Sym S k, U[u]ᵀ * B * U[u]) _ _ = _
  simp only [Matrix.sum_apply, block_entry, term, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true,
    sum_const_zero]
  simp [B, hij]

private lemma block_rate {k : ℕ} (z : Sym S k) {B : Matrix S S ℝ} (hb : IsRateMatrix B) :
    IsRateMatrix (U[z]ᵀ * B * U[z]) := by
  constructor
  · intro x y hxy; rw [block_entry]
    apply sum_nonneg; intro j _; apply sum_nonneg; intro i _; split
    · rename_i h; apply hb.nonneg_of_ne; rintro rfl; exact hxy (h.2.trans h.1.symm)
    · exact le_rfl
  · intro x
    simp_rw [block_entry]; rw [sum_comm]; simp_rw [← sum_comm (f := fun i (y : Sym S (k + 1)) ↦
      if y = _ ∧ x = i ::ₛ z then B i _ else 0)]
    simp only [ite_and, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm]; simp only [sum_ite_irrel, hb.sum_row, sum_const_zero, ite_self]

private lemma weighted_block {k : ℕ} (z : Sym S k) (P : StochasticMatrix m) {Λ μ : S → ℝ}
    (hμ : ∀ i, 0 < μ i) (ht : Λ ᵥ* of P.prob = Λ) :
    weight (Λ / μ) ᵥ* (U[z]ᵀ * (diagonal μ * (of P.prob - 1)) * U[z]) = 0 := by
  let v := Λ / μ
  have hU : weight v ᵥ* U[z]ᵀ = weight v z • v := by
    funext i; simp [vecMul, dotProduct, mul_ite, weight_insert]
  have hD : v ᵥ* diagonal μ = Λ := by
    funext i; rw [vecMul_diagonal]; exact div_mul_cancel₀ _ (hμ i).ne'
  change weight v ᵥ* _ = 0
  rw [← vecMul_vecMul, ← vecMul_vecMul, hU, smul_vecMul, ← vecMul_vecMul, hD,
    vecMul_sub, ht, vecMul_one, sub_self, smul_zero, zero_vecMul]

/-- **Stationary product form for a closed queueing network.**
Let a nonempty finite network have one first-come, first-served queue at each station. Service
times are independent exponentials of rates $\mu_i>0$, independent of Markov routing with matrix
$P$.
With fixed population $K\ge1$, let $Q$ be the queue-length generator. If $\Lambda>0$ satisfies
$\Lambda P=\Lambda$, the weights $w(n)=\prod_i(\Lambda_i/\mu_i)^{n_i}$ on states with
$\sum_i n_i=K$ have positive sum $G$. The probability vector $\pi(n)=w(n)/G$ satisfies
$\pi Q=0$ and $\pi e^{tQ}=\pi$ for $t\ge0$. For any two distinct stations the events that each
contains the entire population cannot be independent under this law.

Source: O. J. Boxma, *Stochastic Performance Modelling*,
[§7.6, (7.11)–(7.12) and Remarks 7.10–7.11, p. 59](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=59),
for the equilibrium weights, traffic equations and dependence of queue lengths. -/
theorem closed_network_product_form (P : StochasticMatrix m) (k : ℕ) {Λ μ : S → ℝ}
    (hΛ : ∀ i, 0 < Λ i) (hμ : ∀ i, 0 < μ i) (ht : Λ ᵥ* of P.prob = Λ) :
    let Q := P.closedNetworkGenerator μ k
    let w := fun x : Sym S (k + 1) ↦ ∏ i, (Λ i / μ i) ^ x.val.count i
    let G := ∑ x, w x
    let π := fun x ↦ w x / G
    IsRateMatrix Q ∧ 0 < G ∧ (∀ x, 0 < π x) ∧ (∑ x, π x) = 1 ∧ π ᵥ* Q = 0 ∧
      (∀ t : ℝ, 0 ≤ t → π ᵥ* ctmcTransition Q t = π) ∧
      ∀ i j : S, i ≠ j →
        (∑ x, if x = Sym.replicate (k + 1) i ∧ x = Sym.replicate (k + 1) j then π x else 0) ≠
          π (Sym.replicate (k + 1) i) * π (Sym.replicate (k + 1) j) := by
  intro Q w G π
  let B := diagonal μ * (of P.prob - 1)
  have hb : IsRateMatrix B := by
    constructor
    · intro i j hij; simpa [B, hij] using mul_nonneg (hμ i).le (P.nonneg i j)
    · intro i; simp only [B, diagonal_mul, Matrix.sub_apply, of_apply, Matrix.one_apply,
        ← mul_sum, sum_sub_distrib, P.row_sum, sum_ite_eq, mem_univ, ite_true, sub_self, mul_zero]
  have hr : IsRateMatrix Q := by
    constructor
    · intro x y hxy; simp only [Q, closedNetworkGenerator, Matrix.sum_apply]
      exact sum_nonneg fun z _ ↦ (block_rate z hb).nonneg_of_ne hxy
    · intro x; simp only [Q, closedNetworkGenerator, Matrix.sum_apply]; rw [sum_comm]
      exact sum_eq_zero fun z _ ↦ (block_rate z hb).sum_row x
  have hw (x) : 0 < w x := prod_pos fun i _ ↦ pow_pos (div_pos (hΛ i) (hμ i)) _
  have hG : 0 < G := sum_pos (fun x _ ↦ hw x) univ_nonempty
  have hp (x) : 0 < π x := div_pos (hw x) hG
  have hbal : π ᵥ* Q = 0 := by
    have he : π = G⁻¹ • (weight (Λ / μ) : Sym S (k + 1) → ℝ) := by
      funext x; exact div_eq_inv_mul ..
    rw [he, smul_vecMul]; change G⁻¹ • (weight (Λ / μ) ᵥ* ∑ z : Sym S k,
      U[z]ᵀ * (diagonal μ * (of P.prob - 1)) * U[z]) = _
    rw [vecMul_sum]
    simp only [weighted_block _ P hμ ht, sum_const_zero, smul_zero]
  refine ⟨hr, hG, hp, ?_, hbal, fun t _ ↦ (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition π Q).mp
    hbal t, ?_⟩
  · dsimp only [π]; rw [← sum_div, div_self hG.ne']
  · intro i j hij
    have hne : Sym.replicate (k + 1) i ≠ Sym.replicate (k + 1) j := by
      intro h
      have hi : i ∈ Sym.replicate (k + 1) i := Sym.mem_replicate.mpr ⟨by omega, rfl⟩
      exact hij (Sym.mem_replicate.mp (h ▸ hi : i ∈ Sym.replicate (k + 1) j)).2
    simp only [show ∀ x, ¬(x = Sym.replicate (k + 1) i ∧ x = Sym.replicate (k + 1) j) from
      fun _ h ↦ hne (h.1.symm.trans h.2), ite_false, sum_const_zero]
    exact (mul_pos (hp _) (hp _)).ne

end StochasticMatrix
