/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sattolo's shuffle of two or more cards gives every cycle through all cards the same probability

What changes if a shuffle never lets a card swap with itself? Sattolo's shuffle of $n$ cards in
positions $0, \dots, n - 1$ works as follows: for $j = 1, \dots, n - 1$, swap position $j$ with a
position drawn uniformly from $0, \dots, j - 1$, the draws independent. For $n \ge 2$ the result is
a single cycle through all $n$ positions, so no card stays in place; distinct draws give distinct
results, and each of the $(n - 1)!$ cycles through all $n$ positions comes out with probability
$1/(n - 1)!$, every other permutation with probability $0$. For $n = 1$ the only order is the
identity. The Fisher–Yates shuffle draws from $0, \dots, j$ instead.

**Setting.** A sequence of draws for $n = m + 1$ cards gives, for each $k < m$, a position
$d_k \in \{0, \dots, k\}$, the draw for position $k + 1$; the uniform law on these sequences is the
law of independent uniform draws. The result is the permutation
$\mathrm{swap}(1, d_0) \circ \mathrm{swap}(2, d_1) \circ \dots \circ \mathrm{swap}(m, d_{m-1})$ of
the positions.

* `sattolo`: the permutation obtained from a sequence of draws.
* `sattolo_cycleType`: for $n = 1$ the result is the identity; for $n \ge 2$ it is a single cycle
  through all $n$ positions.
* `sattolo_injective`: distinct sequences of draws give distinct permutations.
* `sattolo_law`: for $n \ge 2$, independent uniform draws give each cycle through all $n$ positions
  probability $1/(n - 1)!$ and every other permutation probability $0$.

**Reading.** For $3$ cards the two sequences of draws give two different orders, and both move every
card; for $52$ cards no sequence of draws leaves a card in place; for $4$ cards the identity has
probability $0$ and the rotation by one position probability $1/6$ (tests).

## References

* S. Sattolo, *An algorithm to generate a random cyclic permutation*, Information Processing Letters
  22 (1986).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Sattolo

open PMF Equiv Equiv.Perm

/-- **Sattolo's shuffle of $n = m + 1$ cards for given draws: for $j = 1, \dots, n - 1$, swap
position $j$ with the drawn position $d_{j-1} \in \{0, \dots, j - 1\}$.** For $m \ge 0$ and a
sequence of draws $d_0, \dots, d_{m-1}$ with $d_k \in \{0, \dots, k\}$, the permutation
$\mathrm{swap}(1, d_0) \circ \mathrm{swap}(2, d_1) \circ \dots \circ \mathrm{swap}(m, d_{m-1})$ of
$\{0, \dots, m\}$, where $\mathrm{swap}(u, v)$ exchanges $u$ and $v$; the empty product, for
$m = 0$, is the identity.

Source: introduced here, as notation, for the algorithm of S. Sattolo, *An algorithm to generate a
random cyclic permutation*, Information Processing Letters 22 (1986). -/
def sattolo {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) : Perm (Fin (m + 1)) :=
  (List.ofFn fun k : Fin m => swap k.succ (Fin.castLE (Nat.succ_le_succ k.2.le) (d k))).prod

-- The swap of position `k + 1` with the drawn position `d k ≤ k`.
private def step {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) (k : Fin m) : Perm (Fin (m + 1)) :=
  swap k.succ (Fin.castLE (Nat.succ_le_succ k.2.le) (d k))

-- The product of the first `j` swaps.
private def pre {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) (j : ℕ) : Perm (Fin (m + 1)) :=
  ((List.ofFn (step d)).take j).prod

-- No swap gives the identity.
private theorem pre_zero {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) : pre d 0 = 1 := by
  simp [pre]

-- One more swap multiplies on the right.
private theorem pre_succ {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) (j : ℕ) (hj : j < m) :
    pre d (j + 1) = pre d j * step d ⟨j, hj⟩ := by
  unfold pre
  rw [List.prod_take_succ _ _ (by simpa using hj), List.getElem_ofFn]

-- All the swaps give the shuffle.
private theorem pre_m {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) : pre d m = sattolo d := by
  unfold pre sattolo
  rw [List.take_of_length_le (by simp)]
  rfl

-- The drawn position for position `k + 1` is at most `k`.
private theorem step_val {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) (k : Fin m) :
    ((Fin.castLE (Nat.succ_le_succ k.2.le) (d k) : Fin (m + 1)) : ℕ) ≤ k := by
  simp only [Fin.val_castLE]
  exact Nat.lt_succ_iff.1 (d k).2

-- After `j` swaps, the positions above `j` are untouched.
private theorem pre_fix {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) :
    ∀ j, j ≤ m → ∀ x : Fin (m + 1), j < x.val → pre d j x = x := by
  intro j
  induction j with
  | zero => intro _ x _; simp [pre_zero]
  | succ j ih =>
    intro hj x hx
    rw [pre_succ d j (by omega), Perm.mul_apply, step]
    have h1 : x ≠ (⟨j, by omega⟩ : Fin m).succ := by
      intro h; rw [h] at hx; simp at hx
    have h2 : x ≠ Fin.castLE (Nat.succ_le_succ (⟨j, by omega⟩ : Fin m).2.le) (d ⟨j, by omega⟩) := by
      intro h
      have := step_val d ⟨j, by omega⟩
      rw [← h] at this
      simp at this
      omega
    rw [swap_apply_of_ne_of_ne h1 h2]
    exact ih (by omega) x (by omega)

-- Multiplying a cycle on the right by the swap of a fixed point `a` and a moved point `c`
-- gives a cycle.
private theorem isCycle_mul_swap {α : Type*} [DecidableEq α] [Finite α] {σ : Perm α}
    (hσ : IsCycle σ) {a c : α} (ha : σ a = a) (hc : σ c ≠ c) : IsCycle (σ * swap a c) := by
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hτc : (σ * swap a c) c = a := by simp [swap_apply_right, ha]
  have hτa : (σ * swap a c) a = σ c := by simp [swap_apply_left]
  have hτy : ∀ y, y ≠ a → y ≠ c → (σ * swap a c) y = σ y := by
    intro y h1 h2
    simp [swap_apply_of_ne_of_ne h1 h2]
  have hca : SameCycle (σ * swap a c) c a := ⟨1, by simp only [zpow_one]; exact hτc⟩
  have key : ∀ k : ℕ, SameCycle (σ * swap a c) c ((σ ^ k) c) := by
    intro k
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hz : (σ ^ k) c = c
      · rw [hz, ← hτa]
        exact sameCycle_apply_right.2 hca
      · have hza : (σ ^ k) c ≠ a := by
          intro h
          apply hac
          have hk : (σ ^ k) a = a := pow_apply_eq_self_of_apply_eq_self ha k
          exact (σ ^ k).injective (hk.trans h.symm)
        rw [← hτy _ hza hz]
        exact sameCycle_apply_right.2 ih
  refine ⟨c, by rw [hτc]; exact hac, fun y hy => ?_⟩
  by_cases hya : y = a
  · rw [hya]; exact hca
  by_cases hyc : y = c
  · rw [hyc]
  have hσy : σ y ≠ y := by rwa [← hτy y hya hyc]
  obtain ⟨k, -, hk⟩ := (hσ.sameCycle hc hσy).exists_pow_eq'
  rw [← hk]
  exact key k

-- After `j ≥ 1` swaps, the product is a cycle that moves exactly the positions `0, …, j`.
private theorem pre_cycle {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) :
    ∀ j, 1 ≤ j → j ≤ m → IsCycle (pre d j) ∧ ∀ x : Fin (m + 1), (pre d j x ≠ x ↔ x.val ≤ j) := by
  intro j hj1
  induction j with
  | zero => omega
  | succ j ih =>
    intro hjm
    set a : Fin (m + 1) := (⟨j, by omega⟩ : Fin m).succ with ha_def
    set c : Fin (m + 1) := Fin.castLE (Nat.succ_le_succ (⟨j, by omega⟩ : Fin m).2.le)
      (d ⟨j, by omega⟩) with hc_def
    have hcv : c.val ≤ j := step_val d ⟨j, by omega⟩
    have hav : a.val = j + 1 := by simp [ha_def]
    have hac : a ≠ c := fun h => by rw [← h] at hcv; omega
    rw [pre_succ d j (by omega)]
    change IsCycle (pre d j * swap a c) ∧ ∀ x, ((pre d j * swap a c) x ≠ x ↔ x.val ≤ j + 1)
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [pre_zero, one_mul]
      refine ⟨isCycle_swap hac, fun x => ?_⟩
      rw [swap_apply_ne_self_iff]
      constructor
      · rintro ⟨-, rfl | rfl⟩ <;> omega
      · intro hx
        refine ⟨hac, ?_⟩
        rcases Nat.lt_or_ge x.val 1 with h | h
        · right; ext; omega
        · left; ext; omega
    obtain ⟨hcyc, hsupp⟩ := ih (by omega) (by omega)
    have hfa : pre d j a = a := pre_fix d j (by omega) a (by omega)
    have hfc : pre d j c ≠ c := (hsupp c).2 hcv
    refine ⟨isCycle_mul_swap hcyc hfa hfc, fun x => ?_⟩
    by_cases hxa : x = a
    · subst hxa
      simp only [Perm.mul_apply, swap_apply_left, hav, le_refl, iff_true]
      intro h
      exact hac ((pre d j).injective (hfa.trans h.symm))
    by_cases hxc : x = c
    · subst hxc
      simp only [Perm.mul_apply, swap_apply_right, hfa]
      exact ⟨fun _ => by omega, fun _ => hac⟩
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxc, hsupp x]
    have : x.val ≠ j + 1 := fun h => hxa (Fin.ext (h.trans hav.symm))
    omega

/-- **For every sequence of draws, Sattolo's shuffle returns the identity for $n = 1$ and a single
cycle through all $n$ positions for $n \ge 2$.** For $n = m + 1$ and every sequence of draws, the
result is the identity when $m = 0$, and its cycle type is the single cycle of length $m + 1$ when
$m \ge 1$.

Source: in substance, S. Sattolo, *An algorithm to generate a random cyclic permutation*,
Information Processing Letters 22 (1986). Derived here: the statement. -/
theorem sattolo_cycleType {m : ℕ} (d : (k : Fin m) → Fin (k + 1)) :
    (m = 0 → sattolo d = 1) ∧ (1 ≤ m → (sattolo d).cycleType = {m + 1}) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · subst hm
    simp [sattolo]
  · obtain ⟨hcyc, hsupp⟩ := pre_cycle d m hm le_rfl
    rw [pre_m] at hcyc hsupp
    rw [hcyc.cycleType]
    have : (sattolo d).support = Finset.univ := by
      ext x
      simp only [mem_support, Finset.mem_univ, iff_true]
      exact (hsupp x).2 (Nat.lt_succ_iff.1 x.2)
    rw [this, Finset.card_univ, Fintype.card_fin]

/-- **Distinct sequences of draws give distinct results of Sattolo's shuffle.** For every $m$, the
map from sequences of draws $d_k \in \{0, \dots, k\}$, $k < m$, to permutations of $\{0, \dots, m\}$
is injective.

Source: in substance, S. Sattolo, *An algorithm to generate a random cyclic permutation*,
Information Processing Letters 22 (1986). Derived here: the statement. -/
theorem sattolo_injective {m : ℕ} : Function.Injective (sattolo (m := m)) := by
  intro d d' h
  -- decoding the last swap
  have dec : ∀ j (hj : j < m), pre d (j + 1) = pre d' (j + 1) →
      d ⟨j, hj⟩ = d' ⟨j, hj⟩ ∧ pre d j = pre d' j := by
    intro j hj he
    have key : ∀ e : (k : Fin m) → Fin (k + 1),
        (pre e (j + 1))⁻¹ (⟨j, hj⟩ : Fin m).succ =
          Fin.castLE (Nat.succ_le_succ (⟨j, hj⟩ : Fin m).2.le) (e ⟨j, hj⟩) := by
      intro e
      rw [Perm.inv_eq_iff_eq, pre_succ e j hj, Perm.mul_apply, step, swap_apply_right]
      exact (pre_fix e j hj.le _ (by simp)).symm
    have hd : d ⟨j, hj⟩ = d' ⟨j, hj⟩ := by
      have := (key d).symm.trans
        ((congrArg (fun p => p⁻¹ (⟨j, hj⟩ : Fin m).succ) he).trans (key d'))
      exact Fin.castLE_injective _ this
    refine ⟨hd, ?_⟩
    have h1 : pre d j = pre d (j + 1) * step d ⟨j, hj⟩ := by
      rw [pre_succ d j hj, step, mul_assoc, swap_mul_self, mul_one]
    have h2 : pre d' j = pre d' (j + 1) * step d' ⟨j, hj⟩ := by
      rw [pre_succ d' j hj, step, mul_assoc, swap_mul_self, mul_one]
    rw [h1, h2, he, step, step, hd]
  have hall : ∀ t, t ≤ m → pre d (m - t) = pre d' (m - t) := by
    intro t
    induction t with
    | zero => intro _; simpa [pre_m] using h
    | succ t ih =>
      intro ht
      have := (dec (m - (t + 1)) (by omega) (by
        rw [show m - (t + 1) + 1 = m - t by omega]
        exact ih (by omega))).2
      exact this
  funext k
  have := dec k.val k.2 (by
    have := hall (m - (k.val + 1)) (by omega)
    rwa [show m - (m - (k.val + 1)) = k.val + 1 by omega] at this)
  exact this.1

-- There are `m!` sequences of draws.
private theorem card_draws (m : ℕ) : Fintype.card ((k : Fin m) → Fin (k + 1)) = m.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun k => k + 1), Finset.prod_range_add_one_eq_factorial]

/-- **For $n \ge 2$ cards, Sattolo's shuffle (for $j = 1, \dots, n - 1$, swap position $j$ with a
position drawn uniformly from $0, \dots, j - 1$, the draws independent) gives each cycle through all
$n$ positions probability $1/(n - 1)!$ and every other permutation probability $0$.** For
$n = m + 1$ with $m \ge 1$ and every permutation $\sigma$ of $\{0, \dots, m\}$, the law of the
result under the uniform law on sequences of draws gives $\sigma$ the weight $1/m!$ when $\sigma$ is
a single cycle of length $m + 1$, and $0$ otherwise.

Source: in substance, S. Sattolo, *An algorithm to generate a random cyclic permutation*,
Information Processing Letters 22 (1986). Derived here: the statement. -/
theorem sattolo_law {m : ℕ} (hm : 1 ≤ m) (σ : Perm (Fin (m + 1))) :
    (uniformFintype ((k : Fin m) → Fin (k + 1))).map sattolo σ =
      if σ.cycleType = {m + 1} then ((m.factorial : ENNReal))⁻¹ else 0 := by
  set S : Finset (Perm (Fin (m + 1))) := Finset.univ.filter fun g => g.cycleType = {m + 1}
  have hS : S.card = m.factorial := by
    have := card_of_cycleType_singleton (α := Fin (m + 1)) (n := m + 1) (by omega) (by simp)
    simpa [S, Nat.choose_self] using this
  have himg : Finset.univ.image sattolo = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hg
      simp [S, (sattolo_cycleType d).2 hm]
    · rw [Finset.card_image_of_injective _ sattolo_injective, Finset.card_univ, card_draws, hS]
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformFintype_apply, card_draws]
  split_ifs with hσ
  · have hmem : σ ∈ Finset.univ.image sattolo := by
      rw [himg]
      simp [S, hσ]
    obtain ⟨d, -, hd⟩ := Finset.mem_image.1 hmem
    refine (Fintype.sum_eq_single d fun e he => ite_eq_right_of_eq_false _ _ (eq_false fun h =>
      he (sattolo_injective (h.symm.trans hd.symm)))).trans ?_
    simp [hd]
  · refine Finset.sum_eq_zero fun e _ => ite_eq_right_of_eq_false _ _ (eq_false fun he => hσ ?_)
    rw [he]
    exact (sattolo_cycleType e).2 hm

end Cslib.Algorithms.Lean.Sattolo
