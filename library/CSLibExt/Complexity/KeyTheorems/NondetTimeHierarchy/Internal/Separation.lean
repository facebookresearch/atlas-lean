/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Diagonal
import CSLibExt.Computability.Complexity.NEXPSubsetEXPSPACE

/-! # A language that separates quadratic from linear nondeterministic time -/

noncomputable section

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open _root_.Turing
open Cslib.Complexity.Classes

-- The language of the universal program with a quadratic clock.
public def universalLanguage : Set (List Bool) :=
  {x | ∃ t, RunIn (universal (0 : Fin 4) 1 2 3 : Language (Letter (Fin 4) (Sym Unit)))
    (clockBound x.length) (initStore 0 .bit x) t}

public theorem universalLanguage_mem : universalLanguage ∈ NTIME (fun n ↦ n ^ 2) :=
  mem_NTIME_of_program (0 : Fin 4) (Sym.bit (σ := Unit)) (by simp [default_sym])
    (isRegular_universal 0 1 2 3)

-- Every language in `NTIME (n ^ 2)` is decided by a deterministic machine that halts on every
-- input.
public theorem exists_decider {L : Set (List Bool)} (hL : L ∈ NTIME (fun n ↦ n ^ 2)) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeTM k Bool State),
      Cslib.Turing.MultiTapeTM.Decides M L := by
  classical
  have h1 : langOf (fun x ↦ decide (x ∈ L)) = L := by
    ext x
    simp [langOf]
  have h2 : (fun x ↦ decide (x ∈ L)) ∈ NEXP := by
    refine ⟨2 * Polynomial.X, ?_⟩
    rw [h1]
    obtain ⟨c₁, c₂, k, State, hState, M, hM⟩ := hL
    refine ⟨c₁, c₂, k, State, hState, M, fun x p hp ↦ hM.1 x p (le_trans ?_ hp), hM.2⟩
    refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
    change x.length ^ 2 ≤ 2 ^ (2 * Polynomial.X : Polynomial ℕ).eval x.length
    have h3 : (2 * Polynomial.X : Polynomial ℕ).eval x.length = x.length * 2 := by
      simp [mul_comm]
    rw [h3, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  obtain ⟨d, hd⟩ := MetaMathlibExt.Complexity.KeyTheorems.NEXPSubsetEXPSPACE.nexp_subset_expspace h2
  rw [h1] at hd
  obtain ⟨-, -, k, State, hState, M, hM, -⟩ := Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp hd
  exact ⟨k, State, hState, M, hM⟩

-- The language of the diagonal program for `M` with a quadratic clock.
public def diagonalLanguage {k : ℕ} {State : Type} (M : MultiTapeTM k Bool State) :
    Set (List Bool) :=
  {x | ∃ t, RunIn (diagonal M) (clockBound x.length) (initStore (.inl 0) .bit x) t}

public theorem diagonalLanguage_mem {k : ℕ} {State : Type} [Finite State]
    (M : MultiTapeTM k Bool State) : diagonalLanguage M ∈ NTIME (fun n ↦ n ^ 2) :=
  mem_NTIME_of_program (.inl 0 : Ix k) Sym.bit (by simp [default_sym]) (isRegular_diagonal M)

-- The diagonal language of a deterministic machine that decides the language of the universal
-- program is not in `NTIME (n)`.
public theorem diagonalLanguage_notMem {k : ℕ} {State : Type} {R : MultiTapeTM k Bool State}
    (hR : Cslib.Turing.MultiTapeTM.Decides R universalLanguage) :
    diagonalLanguage R ∉ NTIME (fun n ↦ n) := by
  classical
  rintro ⟨c₁, c₂, k', State', hState, M, hM⟩
  obtain ⟨tbl, C, hC⟩ := exists_table M hM
  -- a description that is long enough
  obtain ⟨p', hp', hpC⟩ : ∃ p', describe tbl (C + 11) = p' ++ [false] ∧ C + 10 ≤ p'.length :=
    ⟨_, describe_succ tbl (C + 10), le_length_describe tbl (C + 10)⟩
  have hz : ∀ m, describe tbl (C + 11) ++ List.replicate m true =
      p' ++ false :: List.replicate m true := by simp [hp']
  have hlen : ∀ m, (p' ++ false :: List.replicate m true).length = p'.length + 1 + m := by
    intro m
    simp
    omega
  have hclock : ∀ m, 4 * (p'.length + 1 + m) + 10 + C * (p'.length + 1 + m + 1) ≤
      clockBound (p'.length + 1 + m) := by
    intro m
    have : C + 10 ≤ p'.length + 1 + m := by omega
    simp only [clockBound]
    nlinarith
  -- the universal language on the description
  have hU : p' ++ [false] ∈ universalLanguage ↔
      p' ++ false :: List.replicate 1 true ∈ diagonalLanguage R := by
    have h := hC (C + 11) 0 Unit (Fin 4) 0 1 2 3 (initStore 0 .bit (p' ++ [false])) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [hz]; rfl) (by simp [initStore, tp_nil]) (by simp [initStore, tp_nil])
      (by simp [initStore, tp_nil])
    rw [hz, hz, hlen] at h
    constructor
    · rintro ⟨t, ht⟩
      exact h.1 t ht.run
    · intro h1
      obtain ⟨t, ht⟩ := h.2 h1
      refine ⟨t, ht.mono ?_⟩
      have h2 := hclock 0
      simp only [Nat.add_zero, List.length_append, List.length_singleton] at h2 ⊢
      omega
  -- the run of the decider on the description
  obtain ⟨u, hu, hout⟩ := hR (p' ++ [false])
  have hex : ∃ u, (R.runFrom (R.initCfg (p' ++ [false])) u).Halted := ⟨u, hu⟩
  -- as long as the decider has not halted, the answer does not change with one more `true`
  have hstep : ∀ m, ¬ (R.runFrom (R.initCfg (p' ++ [false])) m).Halted →
      (p' ++ false :: List.replicate m true ∈ diagonalLanguage R ↔
        p' ++ false :: List.replicate (m + 1) true ∈ diagonalLanguage R) := by
    intro m hm
    obtain ⟨s, hZ, hA, hF, hS, h⟩ := run_diagonal R p' m
    obtain ⟨h1, -, h3⟩ := h _ rfl
    have h4 := hC (C + 11) m (Option State × Option Bool) (Ix k) (.inl 0) (.inl 1) (.inl 2) (.inl 3)
      s (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by rw [hz]; exact hZ) hA hF hS
    rw [hz, hz, hlen] at h4
    constructor
    · rintro ⟨t, ht⟩
      rcases h1 t ht.run with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact absurd h5 hm
      · exact h4.1 t h5
    · intro h5
      obtain ⟨t, ht⟩ := h4.2 h5
      refine ⟨t, (h3 hm _ t ht).mono ?_⟩
      rw [hlen]
      exact hclock m
  -- once it has halted, the answer is the opposite
  have hhalt : ∀ m, (R.runFrom (R.initCfg (p' ++ [false])) m).Halted →
      (p' ++ false :: List.replicate m true ∈ diagonalLanguage R ↔
        p' ++ [false] ∉ universalLanguage) := by
    intro m hm
    have heq : R.runFrom (R.initCfg (p' ++ [false])) m =
        R.runFrom (R.initCfg (p' ++ [false])) u := by
      rcases le_total m u with h | h
      · exact (MultiTapeTM.runFrom_eq_of_halt R _ h hm).symm
      · exact MultiTapeTM.runFrom_eq_of_halt R _ h hu
    have hlast : (R.runFrom (R.initCfg (p' ++ [false])) m).output.getLast? =
        some (MultiTapeTM.indicator universalLanguage (p' ++ [false])) := by
      rw [heq, hout]
      rfl
    obtain ⟨s, -, -, -, -, h⟩ := run_diagonal R p' m
    obtain ⟨h1, h2, -⟩ := h _ rfl
    constructor
    · rintro ⟨t, ht⟩ hmem
      rcases h1 t ht.run with ⟨-, h5⟩ | ⟨h5, -⟩
      · rw [hlast] at h5
        simp [MultiTapeTM.indicator, hmem] at h5
      · exact h5 hm
    · intro hmem
      obtain ⟨t, ht⟩ := h2 hm (by rw [hlast]; simp [MultiTapeTM.indicator, hmem])
      refine ⟨t, ht.mono ?_⟩
      rw [hlen]
      exact (Nat.le_add_right _ _).trans (hclock m)
  -- from one `true` to the first time at which the decider has halted
  obtain ⟨m₀, hm₀, hmin⟩ : ∃ m₀, (R.runFrom (R.initCfg (p' ++ [false])) m₀).Halted ∧
      ∀ m < m₀, ¬ (R.runFrom (R.initCfg (p' ++ [false])) m).Halted :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  have hpos : 1 ≤ m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with rfl | h
    · exact absurd hm₀ (Option.some_ne_none R.q₀)
    · exact h
  have hchain : ∀ m, 1 ≤ m → m ≤ m₀ → (p' ++ false :: List.replicate 1 true ∈ diagonalLanguage R ↔
      p' ++ false :: List.replicate m true ∈ diagonalLanguage R) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ ↦ Iff.rfl
    | succ m _ ih => exact fun h ↦ (ih (by omega)).trans (hstep m (hmin m (by omega)))
  have h1 := (hchain m₀ hpos le_rfl).trans (hhalt m₀ hm₀)
  rw [← hU] at h1
  exact iff_not_self h1

end Cslib.Complexity.NondetTimeHierarchy.Internal
