/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian

open MetaMathlibExt

-- Excedance counts on small perms.
example : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
example : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
example : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
example : excedanceCount 2 (Equiv.swap (0 : Fin 2) 1) = 1 := by decide

example : IsRMinusAssociatedCyclePerm 2 1 (1 : Equiv.Perm (Fin 1)) := by
  unfold IsRMinusAssociatedCyclePerm
  simp

private theorem assoc_swap : IsRAssociatedCyclePerm 1 2 (Equiv.swap (0 : Fin 2) 1) := by
  unfold IsRAssociatedCyclePerm
  constructor
  · decide
  · have hcycle : (Equiv.swap (0 : Fin 2) 1).IsCycle :=
      Equiv.Perm.isCycle_swap (by decide)
    have hsupp : (Equiv.swap (0 : Fin 2) 1).support.card = 2 := by decide
    have hct : (Equiv.swap (0 : Fin 2) 1).cycleType = {2} := by
      rw [hcycle.cycleType, hsupp]
    rw [hct]
    simp

example : rMinusAssociatedStirlingEulerian 2 0 1 = 0 := by
  have hQ : ∀ σ : Equiv.Perm (Fin 0), excedanceCount 0 σ ≠ 1 := by decide
  unfold rMinusAssociatedStirlingEulerian
  simp [hQ]

-- A prescribed singleton orbit leaves the full excedance sum on the remaining labels.
example (n : ℕ) (x : ℕ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
      Finset.univ.filter (σ.SameCycle 0) = {0}), x ^ excedanceCount (n + 1) σ) =
    ∑ q : Equiv.Perm (Fin n), x ^ excedanceCount n q := by
  have hb : ({0} : Finset (Fin (n + 1)))ᶜ.card = n := by simp [Finset.card_compl]
  have he : excedanceCount 1 (1 : Equiv.Perm (Fin 1)) = 0 := by decide
  simpa [Finset.univ_unique, Finset.filter_singleton, he] using
    sum_excedanceCount_fixedOrbit x {0} (Finset.card_singleton _) hb
      (Finset.mem_singleton_self _) (fun _ => True) (fun _ => True) (fun _ _ _ _ => Iff.rfl)

-- The statically named arguments are part of the public API.
example (r n m : ℕ) (hr : 1 ≤ r) (hm : m ≤ n) (hn : r + 1 ≤ n) :
    rAssociatedStirlingEulerian r (n + 1) m =
      ∑ j ∈ Finset.Icc r n, n.choose j *
        ∑ i ∈ Finset.Icc 1 m,
          circularEulerian (j + 1) i * rAssociatedStirlingEulerian r (n - j) (m - i) :=
  rAssociatedStirlingEulerian_succ (r := r) (n := n) (m := m) (hr := hr) (hm := hm) (hn := hn)

example : rAssociatedStirlingEulerian 1 3 0 = 0 := by
  rw [rAssociatedStirlingEulerian_succ 1 2 0 (by decide) (by decide) (by decide)]
  simp

private theorem sum_Icc_one_two (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have h : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
    ext x
    simp
    omega
  rw [h, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton]

private theorem sum_Icc_one_three (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 3, f i = f 1 + (f 2 + f 3) := by
  have h : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by
    ext x
    simp
    omega
  rw [h, Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]

private theorem assoc_one_zero : rAssociatedStirlingEulerian 1 1 0 = 0 := by decide
private theorem assoc_one_one : rAssociatedStirlingEulerian 1 1 1 = 0 := by decide
private theorem assoc_empty (m : ℕ) :
    rAssociatedStirlingEulerian 1 0 m = if m = 0 then 1 else 0 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext p
    have hp : p = 1 := Equiv.ext (fun i => Fin.elim0 i)
    simp [hp]
  have hp : IsRAssociatedCyclePerm 1 0 1 := by
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    simp
  have he : excedanceCount 0 (1 : Equiv.Perm (Fin 0)) = 0 := by decide
  rw [rAssociatedStirlingEulerian, hu, Finset.filter_singleton, ite_eq_left hp,
    Finset.filter_singleton]
  by_cases hm : m = 0
  · simp only [he, hm, ite_true, Finset.card_singleton]
  · simp only [he, hm, Ne.symm hm, ite_false, Finset.card_empty]

private theorem assoc_two_one : rAssociatedStirlingEulerian 1 2 1 = 1 := by
  let p := Equiv.swap (0 : Fin 2) 1
  have hcases : ∀ q : Equiv.Perm (Fin 2), q = 1 ∨ q = p := by decide
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, p} := by
    ext q
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using hcases q
  have h₁ : ¬ IsRAssociatedCyclePerm 1 2 1 := by
    intro h
    exact (Nat.lt_irrefl 1) (h.1 0 rfl)
  have hp : IsRAssociatedCyclePerm 1 2 p := assoc_swap
  have he : excedanceCount 2 p = 1 := by decide
  rw [rAssociatedStirlingEulerian, hu, Finset.filter_insert, ite_eq_right h₁,
    Finset.filter_singleton, ite_eq_left hp, Finset.filter_singleton, ite_eq_left he,
    Finset.card_singleton]

-- In degree three, the only contributing block contains every point.
example : rAssociatedStirlingEulerian 1 3 1 = 1 := by
  rw [rAssociatedStirlingEulerian_succ 1 2 1 (by decide) (by decide) (by decide)]
  norm_num [sum_Icc_one_two, assoc_one_zero, assoc_empty, circularEulerian_small.2.2.1]

example : rAssociatedStirlingEulerian 1 3 2 = 1 := by
  rw [rAssociatedStirlingEulerian_succ 1 2 2 (by decide) (by decide) (by decide)]
  norm_num [sum_Icc_one_two, assoc_one_one, assoc_one_zero, assoc_empty, circularEulerian_small.2.2.2]

-- At four points, the marked block can be a transposition or a full cycle.
private theorem transposition_contribution :
    (3 : ℕ).choose 1 *
      (∑ i ∈ Finset.Icc 1 2, circularEulerian 2 i * rAssociatedStirlingEulerian 1 2 (2 - i)) =
      3 := by
  have h₂₁ : circularEulerian 2 1 = 1 := by decide
  have h₂₂ : circularEulerian 2 2 = 0 := by decide
  norm_num [sum_Icc_one_two, h₂₁, h₂₂, assoc_two_one]

private theorem full_cycle_contribution :
    (3 : ℕ).choose 3 *
      (∑ i ∈ Finset.Icc 1 2, circularEulerian 4 i * rAssociatedStirlingEulerian 1 0 (2 - i)) =
      4 := by
  have h₄₂ : circularEulerian 4 2 = 4 := by decide
  norm_num [sum_Icc_one_two, assoc_empty, h₄₂]

example : rAssociatedStirlingEulerian 1 4 2 = 7 := by
  rw [rAssociatedStirlingEulerian_succ 1 3 2 (by decide) (by decide) (by decide), sum_Icc_one_three]
  change (3 : ℕ).choose 1 *
    (∑ i ∈ Finset.Icc 1 2, circularEulerian 2 i * rAssociatedStirlingEulerian 1 2 (2 - i)) +
      ((3 : ℕ).choose 2 *
        (∑ i ∈ Finset.Icc 1 2, circularEulerian 3 i * rAssociatedStirlingEulerian 1 1 (2 - i)) +
      (3 : ℕ).choose 3 *
        (∑ i ∈ Finset.Icc 1 2, circularEulerian 4 i * rAssociatedStirlingEulerian 1 0 (2 - i))) = 7
  rw [transposition_contribution, full_cycle_contribution]
  norm_num [sum_Icc_one_two, assoc_one_zero, assoc_one_one]
