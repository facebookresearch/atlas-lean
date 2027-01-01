/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Log
import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights
import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bits needed to distinguish labelled perfect matchings

Count graphs, not orderings of their edge lists. The unique neighbor of each vertex gives
a permutation whose cycles all have length two. The last half of the odd factors in the
count suffice for a bit lower bound, even when different graphs get different code lengths.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Parallel.MPC

open Finset MetaMathlibExt

/-- Graphs on `2 * m` labelled vertices whose entire edge set is a perfect matching. -/
abbrev Matching (m : ℕ) := {G : SimpleGraph (Fin (2 * m)) // (⊤ : G.Subgraph).IsPerfectMatching}

variable {m b : ℕ}

/-- A perfect matching graph on `2 * m` labelled vertices has exactly `m` edges, by
`SimpleGraph.Subgraph.IsMatching.ncard_verts_eq_two_mul_ncard_edgeSet`. -/
theorem matching_edges (G : Matching m) : G.val.edgeSet.ncard = m := by
  have h := G.property.1.ncard_verts_eq_two_mul_ncard_edgeSet
  change (Set.univ : Set (Fin (2 * m))).ncard = 2 * G.val.edgeSet.ncard at h
  rw [Set.ncard_univ, Nat.card_fin] at h
  omega

private abbrev pairs (m : ℕ) := univ.filter (IsRCyclePerm 2 (2 * m))

private theorem matching_equiv (m : ℕ) : Nonempty (Matching m ≃ ↥(pairs m)) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have inv (σ : ↥(pairs m)) : Function.Involutive σ.val := by
    have hc := (isRCyclePerm_iff σ.val).mp (mem_filter.mp σ.property).2
    have hs : σ.val ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr hc.2
    intro i
    simpa [pow_two] using congrArg (fun τ : Equiv.Perm (Fin (2 * m)) => τ i) hs
  let graph (σ : ↥(pairs m)) : Matching m :=
    ⟨{ Adj := fun i j => σ.val i = j
       symm := ⟨fun i j h => h ▸ inv σ i⟩
       loopless := ⟨fun i h => by
         have hc := (isRCyclePerm_iff σ.val).mp (mem_filter.mp σ.property).2
         exact absurd (hc.1 i h) (by decide)⟩ },
      SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun i =>
        ⟨σ.val i, rfl, fun _ h => Eq.symm h⟩⟩
  refine ⟨(Equiv.ofBijective graph ⟨?_, ?_⟩).symm⟩
  · intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have hi : (graph σ).val.Adj i (σ.val i) := rfl
    rw [h] at hi
    exact Eq.symm hi
  · intro G
    have unique : ∀ i, ∃! j, G.val.Adj i j :=
      SimpleGraph.Subgraph.isPerfectMatching_iff.mp G.property
    choose f hf using fun i => (unique i).exists
    have hff : Function.Involutive f := fun i =>
      (unique (f i)).unique (hf (f i)) (hf i).symm
    let σ : Equiv.Perm (Fin (2 * m)) := ⟨f, f, hff, hff⟩
    have hσ : σ ∈ pairs m := by
      refine mem_filter.mpr ⟨mem_univ _, (isRCyclePerm_iff σ).mpr ⟨?_, ?_⟩⟩
      · intro i h
        exact ((hf i).ne (Eq.symm h)).elim
      · apply Equiv.Perm.pow_prime_eq_one_iff.mp
        rw [pow_two]
        exact Equiv.ext hff
    refine ⟨⟨σ, hσ⟩, Subtype.ext (SimpleGraph.ext ?_)⟩
    funext i j
    change (f i = j) = G.val.Adj i j
    exact propext ⟨fun h => h ▸ hf i, fun h => (unique i).unique (hf i) h⟩

/-- There are `(2 * m - 1)‼` perfect matching graphs on `2 * m` labelled vertices, including
one graph when `m = 0` (natural subtraction). -/
theorem matching_count (m : ℕ) : Nat.card (Matching m) = (2 * m - 1).doubleFactorial := by
  obtain ⟨e⟩ := matching_equiv m
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hh : ((pairs m).card : ℚ) = ((2 * m).factorial : ℚ) / (2 ^ m * m.factorial) := by
    simpa [pairs] using fixedPointFreeInvolution_excedance_cycle_sum (1 : ℚ) 1 m
  have hmul : (pairs m).card * (2 ^ m * m.factorial) = (2 * m).factorial := by
    exact_mod_cast (eq_div_iff (by positivity)).mp hh
  apply Nat.mul_right_cancel (m := 2 ^ m * m.factorial) (by positivity)
  rw [hmul, ← Nat.doubleFactorial_two_mul, mul_comm (Nat.doubleFactorial (2 * m - 1))]
  cases m with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact Nat.factorial_eq_mul_doubleFactorial _

private theorem last_factors (m k : ℕ) (hk : 2 * k ≤ m) :
    m ^ k ≤ (2 * m - 1).doubleFactorial := by
  have aux (j : ℕ) : m ^ j ≤ (2 * (m - k + j) - 1).doubleFactorial := by
    induction j with
    | zero => rw [pow_zero]; exact Nat.doubleFactorial_pos _
    | succ j ih =>
      by_cases hm : m = 0
      · simp [hm]
      rw [show 2 * (m - k + (j + 1)) - 1 = (2 * (m - k + j) - 1) + 2 by omega,
        Nat.doubleFactorial_add_two, pow_succ, mul_comm (m ^ j)]
      exact Nat.mul_le_mul (by omega) ih
  simpa [Nat.sub_add_cancel (show k ≤ m by omega)] using aux k

private theorem bits_of_card_le (hm : 2 ≤ m) (h : Nat.card (Matching m) ≤ 2 ^ b) :
    2 * m * Nat.log 2 (2 * m) ≤ 12 * b := by
  rw [matching_count] at h
  have hk : 2 ^ (Nat.log 2 m * (m / 2)) ≤ 2 ^ b := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : m ≠ 0)) _).trans
      ((last_factors m (m / 2) (by omega)).trans h)
  have hl := Nat.log_mono_right (b := 2) hk
  rw [Nat.log_pow (by decide), Nat.log_pow (by decide)] at hl
  have hj := Nat.log_pos (by decide : 1 < 2) hm
  have hx : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
    rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hy := Nat.mul_le_mul (show 2 * m ≤ 6 * (m / 2) by omega)
    (show Nat.log 2 (2 * m) ≤ 2 * Nat.log 2 m by omega)
  exact hy.trans (by nlinarith)

/-- Any injective encoding of the perfect matching graphs on `2 * m ≥ 4` labelled vertices
in exactly `b` bits satisfies `2m ⌊log₂(2m)⌋ ≤ 12b`. -/
theorem matching_bits (hm : 2 ≤ m) (enc : Matching m → Fin b → Bool)
    (hinj : Function.Injective enc) : 2 * m * Nat.log 2 (2 * m) ≤ 12 * b := by
  apply bits_of_card_le hm
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective enc hinj

private theorem short_lists (b : ℕ) (T : Finset (List Bool)) (h : ∀ x ∈ T, x.length ≤ b) :
    T.card < 2 ^ (b + 1) := by
  induction b generalizing T with
  | zero =>
    have h0 : T ⊆ {[]} := by simpa [Finset.subset_iff] using h
    exact lt_of_le_of_lt (card_le_card h0) (by simp)
  | succ b ih =>
    let p (x : List Bool) := x.length = b + 1
    have top : (T.filter p).card ≤ 2 ^ (b + 1) := by
      simpa [p] using (card_filter_length_eq_le (T := T) (s := b + 1))
    have rest := ih (T.filter fun x => ¬ p x) (by
      intro x hx
      obtain ⟨hx, hne⟩ := mem_filter.mp hx
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (h x hx) hne))
    rw [← card_filter_add_card_filter_not (s := T) p, pow_succ]
    omega

/-- With variable lengths at most `b`, an injective encoding of perfect matching graphs on
`2 * m ≥ 4` labelled vertices satisfies `2m ⌊log₂(2m)⌋ ≤ 12(b+1)`. -/
theorem matching_list_bits (hm : 2 ≤ m) (enc : Matching m → List Bool)
    (hinj : Function.Injective enc) (hlen : ∀ G, (enc G).length ≤ b) :
    2 * m * Nat.log 2 (2 * m) ≤ 12 * (b + 1) := by
  classical
  apply bits_of_card_le hm
  have h := short_lists b (univ.image enc) (by
    intro x hx
    obtain ⟨G, _, rfl⟩ := mem_image.mp hx
    exact hlen G)
  rw [card_image_of_injective _ hinj, card_univ, ← Nat.card_eq_fintype_card] at h
  exact h.le

/-- For any natural constant `C` and threshold `k`, some `m ≥ k` forces every injective
bit-list encoding of matching graphs on `2 * m` vertices to use more than `C * (2 * m + m)`
bits on some graph. Thus vertices plus edges do not give a linear bit bound. -/
theorem no_linear_matching_bits (C k : ℕ) :
    ∃ m ≥ k, ∀ enc : Matching m → List Bool, Function.Injective enc →
      ∃ G, C * (2 * m + m) < (enc G).length := by
  let m := 2 ^ (18 * C + k + 7)
  have hm : 18 * C + k + 7 < m := Nat.lt_two_pow_self
  refine ⟨m, by omega, fun enc hinj => ?_⟩
  by_contra! hlen
  have hb := matching_list_bits (by omega) enc hinj hlen
  have hl : 18 * C + k + 7 ≤ Nat.log 2 (2 * m) :=
    Nat.le_log_of_pow_le (by decide) (show m ≤ 2 * m by omega)
  nlinarith [Nat.mul_le_mul_left (2 * m) hl]

end Cslib.Algorithms.Lean.Parallel.MPC
