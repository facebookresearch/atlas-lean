/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.IrreducibleStateSpaces
public import Domains.Biology.Dynamics.ReversibleMassAction
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Equal net reaction rates at equilibria of mass-action futile cycles

* `network`: the futile cycle with $n$ chains of enzymatic steps
  $P_i + E_i \to C_{i,0} \to \cdots \to C_{i,m_i-1} \to P_{i+1} + E_i$, with $P_n = P_0$.
* `ker_stoichMatrix`: the kernel of its stoichiometric matrix is spanned by the all-ones vector,
  so at any equilibrium of the mass-action system all net reaction rates are equal.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.FutileCycle

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Biophysics.IrreducibleStateSpaces (stoich stoichMatrix)
open Domains.Biology.Dynamics.ReversibleMassAction (netRate)
open scoped Matrix

-- This network is not the `n`-site sequential distributive phosphorylation cycle of
-- `Domains.Biology.Biophysics.FutileCycleSteadyStates`, in which one kinase and one phosphatase
-- act on a chain of phosphoforms: here every chain has its own enzyme and a run of intermediate
-- complexes, and the chains close a cycle of substrates.

/-- **The futile cycle.** Let $n \ge 0$ and $m_0, \dots, m_{n-1} \ge 0$. The futile cycle is the
reaction network whose species are the substrates $P_0, \dots, P_{n-1}$, the enzymes
$E_0, \dots, E_{n-1}$ and the intermediate complexes $C_{i,j}$ for $0 \le i < n$ and
$0 \le j < m_i$, and whose reactions are the steps of the $n$ chains

$$
P_i + E_i \to C_{i,0} \to C_{i,1} \to \cdots \to C_{i,m_i-1} \to P_{i+1} + E_i
\qquad (0 \le i < n),
$$

with $P_n = P_0$ and every stoichiometric coefficient equal to $1$. Chain $i$ has the $m_i + 1$
steps $j = 0, \dots, m_i$: step $0$ consumes $P_i + E_i$, step $j \ge 1$ consumes $C_{i,j-1}$,
step $j < m_i$ produces $C_{i,j}$, and step $m_i$ produces $P_{i+1} + E_i$. When $m_i = 0$,
chain $i$ is the single step $P_i + E_i \to P_{i+1} + E_i$; when $n = 0$, the network has no
species and no reactions.

Each step is one reaction, oriented from $P_i + E_i$ towards $P_{i+1} + E_i$; the page's
reversible steps are reversible through their reverse rate constants.

Numbering the chains and their steps from $0$ is introduced here: chain $i$ is the page's chain
$i + 1$, so $E_i$, $m_i$ and $C_{i,j}$ are the page's $E_{i+1}$, $m_{i+1}$ and $C_{i+1,j+1}$.
Allowing $n = 0$ and $m_i = 0$ is introduced here; the page's setting is the intended one.

Source: as defined on the repository page `graph/roadmap/Biology/systems-biology/`
`enzyme-kinetics/futile-cycles-and-processive-phosphorylation/`
`equal-reaction-rates-at-futile-cycle-equilibria.md`, which credits [S. Rao, *Global stability
of a class of futile cycles* (network (1))][rao2017global] (not read; unverified). -/
def network (n : ℕ) (m : Fin n → ℕ) :
    ReactionNetwork (Fin n ⊕ Fin n ⊕ (Σ i, Fin (m i))) (Σ i : Fin n, Fin (m i + 1)) where
  src ρ :=
    if h : ρ.2.val = 0 then
      Pi.single (Sum.inl ρ.1) 1 + Pi.single (Sum.inr (Sum.inl ρ.1)) 1
    else Pi.single (Sum.inr (Sum.inr ⟨ρ.1, ⟨ρ.2.val - 1, by have := ρ.2.isLt; omega⟩⟩)) 1
  prod ρ :=
    if h : ρ.2.val = m ρ.1 then
      Pi.single (Sum.inl (finRotate n ρ.1)) 1 + Pi.single (Sum.inr (Sum.inl ρ.1)) 1
    else Pi.single (Sum.inr (Sum.inr ⟨ρ.1, ⟨ρ.2.val, by have := ρ.2.isLt; omega⟩⟩)) 1

-- The species and the reactions of the futile cycle.
private abbrev Species (n : ℕ) (m : Fin n → ℕ) : Type := Fin n ⊕ Fin n ⊕ (Σ i, Fin (m i))

private abbrev Reaction (n : ℕ) (m : Fin n → ℕ) : Type := Σ i : Fin n, Fin (m i + 1)

variable {n : ℕ} {m : Fin n → ℕ}

-- The step that consumes each species: the first step of chain `i` consumes `P_i` and `E_i`,
-- and the step `j + 1` of chain `i` consumes `C_{i,j}`.
private def consumer : Species n m → Reaction n m
  | Sum.inl k => ⟨k, 0⟩
  | Sum.inr (Sum.inl i) => ⟨i, 0⟩
  | Sum.inr (Sum.inr ⟨i, j⟩) => ⟨i, j.succ⟩

-- The step that produces each species: the last step of chain `i` produces `P_{i+1}` and
-- `E_i`, and the step `j` of chain `i` produces `C_{i,j}`.
private def producer : Species n m → Reaction n m
  | Sum.inl k => ⟨(finRotate n).symm k, Fin.last _⟩
  | Sum.inr (Sum.inl i) => ⟨i, Fin.last _⟩
  | Sum.inr (Sum.inr ⟨i, j⟩) => ⟨i, j.castSucc⟩

private theorem reaction_eq_iff {i i' : Fin n} {j : Fin (m i + 1)} {j' : Fin (m i' + 1)} :
    (⟨i, j⟩ : Reaction n m) = ⟨i', j'⟩ ↔ i = i' ∧ (j : ℕ) = j' := by
  constructor
  · rintro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    rw [Fin.ext h]

private theorem complex_eq_iff {i i' : Fin n} {j : Fin (m i)} {j' : Fin (m i')} :
    (Sum.inr (Sum.inr ⟨i, j⟩) : Species n m) = Sum.inr (Sum.inr ⟨i', j'⟩) ↔
      i = i' ∧ (j : ℕ) = j' := by
  constructor
  · rintro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    rw [Fin.ext h]

-- Each species occurs with coefficient `1` in the source complex of its consumer, and in no
-- other source complex.
private theorem src_apply (ρ : Reaction n m) (s : Species n m) :
    (network n m).src ρ s = if consumer s = ρ then 1 else 0 := by
  obtain ⟨i, j⟩ := ρ
  rcases s with k | k | ⟨k, l⟩
  · simp only [network, consumer, reaction_eq_iff, Fin.val_zero]
    by_cases hj : (j : ℕ) = 0
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [Pi.add_apply, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
      by_cases hk : k = i
      · simp only [hk, hj, and_self, ite_true]
      · simp only [hk, false_and, ite_false]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Pi.single_apply, reduceCtorEq, ite_false]
      simp only [Ne.symm hj, and_false, ite_false]
  · simp only [network, consumer, reaction_eq_iff, Fin.val_zero]
    by_cases hj : (j : ℕ) = 0
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [Pi.add_apply, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
        ite_false, zero_add]
      by_cases hk : k = i
      · simp only [hk, hj, and_self, ite_true]
      · simp only [hk, false_and, ite_false]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ite_false]
      simp only [Ne.symm hj, and_false, ite_false]
  · simp only [network, consumer, reaction_eq_iff, Fin.val_succ]
    by_cases hj : (j : ℕ) = 0
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [Pi.add_apply, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ite_false,
        add_zero]
      simp only [hj, Nat.add_one_ne_zero, and_false, ite_false]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Pi.single_apply, complex_eq_iff]
      by_cases hk : k = i
      · subst hk
        simp only [show (l : ℕ) = j - 1 ↔ (l : ℕ) + 1 = j by omega]
      · simp only [hk, false_and, ite_false]

-- Each species occurs with coefficient `1` in the product complex of its producer, and in no
-- other product complex.
private theorem prod_apply (ρ : Reaction n m) (s : Species n m) :
    (network n m).prod ρ s = if producer s = ρ then 1 else 0 := by
  obtain ⟨i, j⟩ := ρ
  rcases s with k | k | ⟨k, l⟩
  · simp only [network, producer, reaction_eq_iff, Fin.val_last, Equiv.symm_apply_eq]
    by_cases hj : (j : ℕ) = m i
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [Pi.add_apply, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ite_false, add_zero]
      by_cases hk : k = finRotate n i
      · subst hk
        simp only [Equiv.symm_apply_apply, hj, and_self, ite_true]
      · simp only [hk, false_and, ite_false]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Pi.single_apply, reduceCtorEq, ite_false]
      symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, h⟩
      rw [Equiv.symm_apply_apply] at h
      exact absurd h.symm hj
  · simp only [network, producer, reaction_eq_iff, Fin.val_last]
    by_cases hj : (j : ℕ) = m i
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [Pi.add_apply, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
        ite_false, zero_add]
      by_cases hk : k = i
      · subst hk
        simp only [hj, and_self, ite_true]
      · simp only [hk, false_and, ite_false]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ite_false]
      symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, h⟩
      exact absurd h.symm hj
  · simp only [network, producer, reaction_eq_iff, Fin.val_castSucc]
    by_cases hj : (j : ℕ) = m i
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      simp only [Pi.add_apply, Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ite_false,
        add_zero]
      symm
      rw [ite_eq_right_iff]
      rintro ⟨rfl, h⟩
      have := l.isLt
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      simp only [Pi.single_apply, complex_eq_iff]

-- The row of `S *ᵥ v` at a species is the rate of its producer minus the rate of its consumer.
private theorem mulVec_apply (v : Reaction n m → ℝ) (s : Species n m) :
    (stoichMatrix (network n m) *ᵥ v) s = v (producer s) - v (consumer s) := by
  simp only [Matrix.mulVec, dotProduct, stoichMatrix, stoich, src_apply, prod_apply, sub_mul,
    Finset.sum_sub_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

-- `S *ᵥ v = 0` exactly when all entries of `v` are equal: the rows of `C_{i,j}` make `v`
-- constant along each chain, and the rows of `P_{i+1}` join chain `i` to chain `i + 1`.
private theorem mulVec_eq_zero_iff (v : Reaction n m → ℝ) :
    stoichMatrix (network n m) *ᵥ v = 0 ↔ ∀ ρ ρ', v ρ = v ρ' := by
  constructor
  · intro hv
    have row (s : Species n m) : v (producer s) = v (consumer s) := by
      have := congrFun hv s
      rw [mulVec_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this
    -- Along each chain, every step has the rate of the first one.
    have chain (i : Fin n) (j : Fin (m i + 1)) : v ⟨i, j⟩ = v ⟨i, 0⟩ := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact (row (Sum.inr (Sum.inr ⟨i, j⟩))).symm.trans ih
    -- The first step of chain `i + 1` has the rate of the first step of chain `i`.
    have next (i : Fin n) : v ⟨finRotate n i, 0⟩ = v ⟨i, 0⟩ := by
      have hp : producer (Sum.inl (finRotate n i) : Species n m) = ⟨i, Fin.last _⟩ :=
        reaction_eq_iff.mpr ⟨Equiv.symm_apply_apply _ _, by
          simp only [Fin.val_last, Equiv.symm_apply_apply]⟩
      have := row (Sum.inl (finRotate n i))
      rw [hp] at this
      exact this.symm.trans (chain i _)
    -- So all chains start at the same rate.
    have start : ∀ i i' : Fin n, v ⟨i, 0⟩ = v ⟨i', 0⟩ := by
      cases n with
      | zero => exact fun i => i.elim0
      | succ n =>
        have base (t : ℕ) (ht : t < n + 1) : v ⟨⟨t, ht⟩, 0⟩ = v ⟨0, 0⟩ := by
          induction t with
          | zero => rfl
          | succ t ih =>
            have hr : finRotate (n + 1) ⟨t, by omega⟩ = ⟨t + 1, ht⟩ :=
              finRotate_of_lt (by omega)
            have := next ⟨t, by omega⟩
            rw [hr] at this
            exact this.trans (ih (by omega))
        exact fun i i' => (base i i.isLt).trans (base i' i'.isLt).symm
    rintro ⟨i, j⟩ ⟨i', j'⟩
    rw [chain i j, chain i' j', start i i']
  · intro hv
    funext s
    rw [mulVec_apply, Pi.zero_apply, hv (producer s) (consumer s), sub_self]

/-- **Equal net reaction rates at futile-cycle equilibria.** Let $n \ge 1$ and $m_i \ge 1$ for
every $i$, and let $S$ be the stoichiometric matrix of the futile cycle with $n$ chains, chain $i$
having $m_i$ intermediate complexes: the column of $S$ for a step with source complex $y$ and
product complex $y'$ is $y' - y$. Then the kernel of $S$ is the span of the vector $\mathbf 1$ whose
entries are all $1$. Consequently, take positive forward rate constants $k^+$, one per step,
reverse rate constants $k^-$, one per step, positive on every step but the last of each chain and
$0$ on the last, and any concentration vector $x$, and let $v(x)$ be the vector of net mass-action
rates, whose entry for a step $y \to y'$ is $k^+ x^{y} - k^- x^{y'}$, where
$x^{y} = \prod_s x_s^{y_s}$ over the species $s$. If $S\,v(x) = 0$, then all entries of $v(x)$ are
equal.

The hypotheses $n \ge 1$ and $m_i \ge 1$ are the page's; the proof does not use them, as its
argument holds for any number of chains of any lengths. The hypotheses on the rate constants are
the page's; the proof does not use them, as $S\,v = 0$ forces equal entries for every vector $v$.

Source: as stated on the repository page `graph/roadmap/Biology/systems-biology/`
`enzyme-kinetics/futile-cycles-and-processive-phosphorylation/`
`equal-reaction-rates-at-futile-cycle-equilibria.md`, which credits [S. Rao, *Global stability
of a class of futile cycles* (network (1), Equation (3), Lemma 1)][rao2017global] (not read;
unverified). -/
theorem ker_stoichMatrix (_hn : 1 ≤ n) (_hm : ∀ i, 1 ≤ m i) :
    LinearMap.ker (stoichMatrix (network n m)).mulVecLin =
        Submodule.span ℝ {(1 : (Σ i : Fin n, Fin (m i + 1)) → ℝ)} ∧
      ∀ (kf kr : (Σ i : Fin n, Fin (m i + 1)) → ℝ) (x : Fin n ⊕ Fin n ⊕ (Σ i, Fin (m i)) → ℝ)
        (_hkf : ∀ ρ, 0 < kf ρ)
        (_hkr : ∀ ρ : Σ i : Fin n, Fin (m i + 1), (ρ.2 : ℕ) < m ρ.1 → 0 < kr ρ)
        (_hlast : ∀ i, kr ⟨i, Fin.last (m i)⟩ = 0),
        stoichMatrix (network n m) *ᵥ netRate (network n m) kf kr x = 0 →
          ∀ ρ ρ', netRate (network n m) kf kr x ρ = netRate (network n m) kf kr x ρ' := by
  refine ⟨?_, fun kf kr x _ _ _ hx => (mulVec_eq_zero_iff _).mp hx⟩
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  constructor
  · intro hv
    by_cases h : Nonempty (Σ i : Fin n, Fin (m i + 1))
    · obtain ⟨ρ₀⟩ := h
      exact ⟨v ρ₀, funext fun ρ => by simp [hv ρ₀ ρ]⟩
    · exact ⟨0, funext fun ρ => (h ⟨ρ⟩).elim⟩
  · rintro ⟨a, rfl⟩ ρ ρ'
    simp

end Domains.Biology.Dynamics.FutileCycle
