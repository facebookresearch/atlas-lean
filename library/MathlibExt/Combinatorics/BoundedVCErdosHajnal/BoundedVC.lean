/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.CapacityIteration
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.GrowBlockade
import MathlibExt.Combinatorics.BoundedVCErdosHajnal.FixedRestricted
import Mathlib.Tactic.Positivity

/-!
# Erdős–Hajnal for bounded neighborhood VC-dimension

Induct on the number of rows of a forbidden bipartite pattern. The fixed restricted subset
starts the iteration; the row-deleted pattern supplies its sparsification step. A table of
bounded VC-dimension omits the bipartite membership pattern on one more coordinate.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset

private theorem pattern_empty {J : Type} [Finite J] (H : Fin 0 → J → Bool) :
    ∃ a : ℕ, 0 < a ∧ PatternEH H a := by
  let instJ : Fintype J := Fintype.ofFinite J
  let d := Fintype.card J + 1
  refine ⟨2 * d, by dsimp [d]; omega, ?_⟩
  intro V _ R sym hf
  classical
  have hn : Fintype.card V < Fintype.card J := by
    by_contra! ge
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le ge
    exact hf ⟨⟨Fin.elim0, fun i => i.elim0⟩, g, fun i => i.elim0, fun i => i.elim0⟩
  let S : Finset V := univ
  have hs : S.card = Fintype.card V := card_univ
  have le : Fintype.card V ≤ capacity R S ^ d := by
    by_cases h : 2 ≤ S.card
    · have hp := two_le_capacity R sym h
      exact (hn.le.trans (Nat.le_succ _)).trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp d))
    · rcases S.eq_empty_or_nonempty with emp | ne
      · rw [← hs, emp]; simp
      · have hp : 0 < capacity R S :=
          Nat.mul_pos (homNumber_pos false ne) (homNumber_pos true ne)
        have h₁ := Nat.pow_pos hp (n := d)
        omega
  obtain ⟨U, _, c, hu, size⟩ := hom_of_capacity_power R le
  exact ⟨U, c, hu, size⟩

private theorem pattern_succ {J : Type} [Finite J] {m a : ℕ} (H : Fin (m + 1) → J → Bool)
    (ih : PatternEH (fun i : Fin m => H i.succ) a) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ PatternEH H d := by
  classical
  let instJ : Fintype J := Fintype.ofFinite J
  let s₀ := max 32 (Fintype.card J + 1)
  have h₀ : 32 ≤ s₀ := le_max_left ..
  have hj : Fintype.card J < s₀ := Nat.lt_of_succ_le (le_max_right ..)
  obtain ⟨e, step⟩ := refine_or_join H ih ha
  obtain ⟨M, _, base⟩ := fixed_restricted H (s₀ ^ 2) (by positivity)
  let t := max e M
  let d := s₀ * t + 3
  refine ⟨2 * d, by dsimp [d]; omega, ?_⟩
  intro V _ R sym hf
  have init (S : Finset V) : ∃ F ⊆ S, ∃ c, Restricted R c (s₀ ^ 2) F ∧
      S.card ≤ F.card * s₀ ^ t := by
    let f := Function.Embedding.subtype (· ∈ S)
    obtain ⟨U, c, hu, wide⟩ :=
      base (fun x y => R (f x) (f y)) (fun x y => sym _ _) (free_pullback hf f)
    have hM : M ≤ s₀ ^ t := Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ s₀) M).trans
        (Nat.pow_le_pow_right (by omega) (le_max_right e M)))
    refine ⟨U.map f, ?_, c, (restricted_map (e := f)).mpr hu, ?_⟩
    · rintro _ hx
      obtain ⟨x, _, rfl⟩ := mem_map.mp hx
      exact x.property
    · simpa using wide.trans (Nat.mul_le_mul_left U.card hM)
  have cap := capacity_iteration R sym (s₀ := s₀) (t := t) (by omega) init (S := univ)
  have res : Fintype.card V ≤ capacity R univ ^ d := by
    rw [← card_univ]
    apply cap
    intro F s c low hr
    have widen := Nat.pow_le_pow_right (by omega : 0 < s) (le_max_left e M)
    rcases step R sym hf F s c (h₀.trans low) (hj.trans_le low) hr with
      ⟨U, sub, c', h, wide⟩ | ⟨L, len, pairs, wide⟩
    · exact Or.inl ⟨U, sub, c', h, wide.trans (Nat.mul_le_mul_left _ widen)⟩
    · exact Or.inr ⟨L, len, pairs, fun A hA => ⟨(wide A hA).1,
        (wide A hA).2.trans (Nat.mul_le_mul_left _ widen)⟩⟩
  obtain ⟨U, _, c, hom, width⟩ := hom_of_capacity_power R res
  exact ⟨U, c, hom, width⟩

/-- Every fixed bipartite Boolean pattern has a positive integer Erdős–Hajnal exponent in
reciprocal form: all symmetric tables omitting that pattern have polynomial-size homogeneous sets.

Source: [T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*
(§3, Lemmas 3.3 and 3.7)][nguyenScottSeymour2025boundedVC]. -/
public theorem pattern_erdos_hajnal {J : Type} [Finite J] (m : ℕ) (H : Fin m → J → Bool) :
    ∃ a : ℕ, 0 < a ∧ PatternEH H a := by
  induction m with
  | zero => exact pattern_empty H
  | succ m ih =>
    obtain ⟨a, ha, h⟩ := ih (fun i => H i.succ)
    exact pattern_succ H h ha

/-- For fixed neighborhood VC-dimension at most `d`, every finite symmetric Boolean table
has a homogeneous set whose cardinality to a fixed positive integer power bounds its order.

Source: [T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*
(Theorem 1.2)][nguyenScottSeymour2025boundedVC]. -/
public theorem bounded_vc_erdos_hajnal (d : ℕ) : ∃ a : ℕ, 0 < a ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Bool),
      (∀ x y, R x y = R y x) → (univ.image (row R)).vcDim ≤ d →
      ∃ S : Finset V, ∃ c, Hom R c S ∧ Fintype.card V ≤ S.card ^ a := by
  let H (i : Fin (d + 1)) (S : Finset (Fin (d + 1))) := decide (i ∈ S)
  obtain ⟨a, ha, h⟩ := pattern_erdos_hajnal (d + 1) H
  refine ⟨a, ha, fun R sym hd => h R sym (fun copy => ?_)⟩
  have e := (card_le_vcDim_of_membership sym copy).trans hd
  simp at e

end MathlibExt.Combinatorics.PureBlocks
