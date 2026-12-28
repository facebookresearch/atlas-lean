/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.Junctures
public import MathlibExt.GroupTheory.WiegoldNormalRank.LexAction
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A single ordered action separating all junctures

One real action distinguishes each unequal pair, possibly a different action for each pair. The
diagonal action on a lexicographic product keeps the relator fixed and distinguishes all pairs.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Function

/-- Suppose every syllable acts nontrivially in a faithful action on the line. If the syllable
sequence has even period `n` and no smaller positive even period, there is an ordered action
in which the word fixes a point and its proper prefixes, including the empty prefix, send
that point to pairwise distinct points. -/
public theorem relative_stacking {A : Type*} [Group A] (ρ : A →* ℝ ≃o ℝ) (hρ : Injective ρ)
    {n : ℕ} {g : ℕ → A} (hg : Periodic g n) (hn : n % 2 = 0) (ha : ∀ j, ρ (g j) ≠ 1)
    (hmin : ∀ d, 0 < d → d < n → d % 2 = 0 → ¬ Periodic g d) :
    ∃ (σ : A ∗ A →* Lex (Fin (n * n) → ℝ) ≃o Lex (Fin (n * n) → ℝ)) (x : Lex (Fin (n * n) → ℝ)),
      σ (alternatingPrefix g n)⁻¹ x = x ∧
        Injective (fun i : Fin n ↦ σ (alternatingPrefix g i.val)⁻¹ x) := by
  classical
  have sep (i j : Fin n) (h : i < j) : ∃ T : CycleTrace g n, T.pos i.val ≠ T.pos j.val := by
    let d := j.val - i.val
    have hd : 0 < d := Nat.sub_pos_of_lt h
    have hd' : d < n := (Nat.sub_le ..).trans_lt j.isLt
    have e : i.val + d = j.val := by dsimp [d]; omega
    obtain ⟨T, hT⟩ := distinguish_junctures ρ hρ hg hn ha i.val hd hd' (hmin _ hd hd')
    exact ⟨T, (e ▸ hT).symm⟩
  have coord (v : Fin n × Fin n) : ∃ (σ : A ∗ A →* ℝ ≃o ℝ) (x : ℝ),
      σ (alternatingPrefix g n)⁻¹ x = x ∧ (v.1 < v.2 →
        σ (alternatingPrefix g v.1.val)⁻¹ x ≠ σ (alternatingPrefix g v.2.val)⁻¹ x) := by
    by_cases hv : v.1 < v.2
    · obtain ⟨T, hT⟩ := sep _ _ hv
      refine ⟨T.act, T.pos 0, (T.apply_prefix n).trans (by simpa using T.periodic 0), ?_⟩
      simpa only [T.apply_prefix] using fun _ : v.1 < v.2 ↦ hT
    · exact ⟨1, 0, rfl, fun h ↦ (hv h).elim⟩
  choose σ x hw hp using coord
  let E : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let acts (i : Fin (n * n)) := σ (E.symm i)
  let xs (i : Fin (n * n)) := x (E.symm i)
  refine ⟨lexAction acts, toLex xs, lexAction_fixed_and_injective acts xs _ _ (fun i ↦ hw _) ?_⟩
  have e (i j : Fin n) (h : i < j) : ∃ k, acts k (alternatingPrefix g i.val)⁻¹ (xs k) ≠
      acts k (alternatingPrefix g j.val)⁻¹ (xs k) :=
    ⟨E (i, j), by simpa only [acts, xs, Equiv.symm_apply_apply] using hp (i, j) h⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact e _ _ h
  · obtain ⟨k, hk⟩ := e _ _ h
    exact ⟨k, hk.symm⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
