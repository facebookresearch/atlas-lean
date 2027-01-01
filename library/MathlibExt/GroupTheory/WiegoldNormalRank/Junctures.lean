/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.RotationTrace
import MathlibExt.GroupTheory.WiegoldNormalRank.PrefixSeparation

/-!
# Separating arbitrary pairs of junctures

If two positions always coincide, their predecessors coincide whenever the two preceding
syllables agree. The interval construction rules out a first disagreement. Thus a nonzero even
gap that cannot be separated is itself a period of the syllable sequence.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Function

variable {A : Type*} [Group A] {g : ℕ → A} {n : ℕ}

private theorem cut_witness (hg : Periodic g n) (hn : 0 < n) (he : n % 2 = 0) (i d : ℕ)
    {σ : A ∗ A →* ℝ ≃o ℝ} {x : ℝ}
    (hf : σ (alternatingPrefix (fun j ↦ g (i + j)) n)⁻¹ x = x)
    (hd : σ (alternatingPrefix (fun j ↦ g (i + j)) d)⁻¹ x ≠ x) :
    ∃ T : CycleTrace g n, T.pos (i + d) ≠ T.pos i := by
  obtain ⟨U, hU⟩ := trace_of_fixed (hg.const_add i) he σ x hf
  obtain ⟨T, hT⟩ := U.unshift hg hn
  refine ⟨T, ?_⟩
  have h₀ := hT 0
  rw [add_zero] at h₀
  simpa only [hT, h₀, hU, alternatingPrefix, List.range_zero, List.map_nil, List.prod_nil,
    inv_one, map_one, RelIso.one_apply] using hd

private theorem even_mismatch (ρ : A →* ℝ ≃o ℝ) (hg : Periodic g n) (hn : n % 2 = 0)
    (ha : ∀ j, ρ (g j) ≠ 1) {i d : ℕ} (hpos : 0 < d) (hlt : d < n) (hd : d % 2 = 0)
    (hne : ρ (g (i + d)) ≠ ρ (g i)) :
    ∃ T : CycleTrace g n, T.pos (i + 1 + d) ≠ T.pos (i + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hpos.trans hlt).ne'
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let l j := g (i + 1 + j)
  have hlast : ρ (l p) ≠ ρ (l k) := by
    simpa [l, show i + 1 + p = i + (p + 1) by omega,
      show i + 1 + k = i + (k + 1) by omega, hg i] using hne
  obtain ⟨σ, x, hf, hm⟩ := separate_even_prefix_of_ne ρ l (p := p) (k := k) (by omega) (by omega)
    (by omega) (fun j _ ↦ ha _) hlast
  exact cut_witness hg (by omega) hn (i + 1) _ hf hm

/-- A positive gap smaller than the word length can be separated at any cut, provided it is
not an even period of the syllable sequence. -/
public theorem distinguish_junctures (ρ : A →* ℝ ≃o ℝ) (hρ : Injective ρ) (hg : Periodic g n)
    (hn : n % 2 = 0) (ha : ∀ j, ρ (g j) ≠ 1) (i : ℕ) {d : ℕ} (hpos : 0 < d) (hlt : d < n)
    (hmin : d % 2 = 0 → ¬ Periodic g d) : ∃ T : CycleTrace g n, T.pos (i + d) ≠ T.pos i := by
  have hnpos := hpos.trans hlt
  by_cases hodd : d % 2 = 1
  · obtain ⟨σ, x, hf, hm⟩ := separate_odd_prefix ρ (fun j ↦ g (i + j)) hn hodd hlt.le
      (fun _ _ ↦ ha _)
    exact cut_witness hg hnpos hn i d hf hm
  have heven : d % 2 = 0 := by omega
  by_contra! hbad
  let Bad (t : ℕ) := ∀ T : CycleTrace g n, T.pos (t + d) = T.pos t
  have prev (t : ℕ) (h : Bad (t + 1)) : g (t + d) = g t ∧ Bad t := by
    have he : g (t + d) = g t := by
      apply hρ
      by_contra hh
      obtain ⟨T, hT⟩ := even_mismatch ρ hg hn ha hpos hlt heven hh
      exact hT (h T)
    refine ⟨he, fun T ↦ (T.act (atSlot t (g t))⁻¹).injective ?_⟩
    have htag : atSlot (t + d : ℕ) (g (t + d)) = atSlot t (g t) := by
      simp only [atSlot, he, show ((t + d : ℕ) : ℤ) % 2 = (t : ℤ) % 2 by omega]
    calc T.act (atSlot t (g t))⁻¹ (T.pos (t + d)) = T.pos (t + d + 1) := htag ▸ T.step (t + d)
      _ = T.pos (t + 1 + d) := by rw [add_right_comm t d 1]
      _ = T.pos (t + 1) := h T
      _ = _ := (T.step t).symm
  have back (t j : ℕ) (h : Bad (t + j)) : Bad t := by
    induction j with
    | zero => exact h
    | succ j ih => exact ih (prev (t + j) h).2
  have far (j : ℕ) : Bad (i + j * n) := by
    intro T
    rw [show i + j * n + d = i + d + j * n by omega]
    exact (T.periodic.nat_mul j (i + d)).trans ((hbad T).trans (T.periodic.nat_mul j i).symm)
  apply hmin heven
  intro t
  have bound : t + 1 ≤ i + (t + 1) * n := by
    have h := Nat.le_mul_of_pos_right (t + 1) hnpos
    omega
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le bound
  exact (prev t (back (t + 1) b (hb ▸ far (t + 1)))).1

end MathlibExt.GroupTheory.WiegoldNormalRank
