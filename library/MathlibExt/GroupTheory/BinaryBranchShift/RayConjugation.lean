/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.DirectedRay

/-!
# Inner automorphisms along the directed ray

Consider charts of a finite-index subgroup. Once the directed letters have small images
on the all-ones source ray, the bit-one section of the swap image follows the iteration
of `turn`. At the two values given by `reaches`, the images of all generators determine
an inner automorphism explicitly.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

private theorem on_letters {σ τ : MulAut Γ} (h : ∀ i, σ (gen i) = τ (gen i)) : σ = τ := by
  ext g : 1
  obtain ⟨w, rfl⟩ := spelling g
  induction w with
  | nil => simp
  | cons i w ih => rw [eval_cons, map_mul, map_mul, h, ih]

private lemma swap_section (g : Γ) : sec (g * gen a * g⁻¹) true = turn g := by
  have he : root (gen a) (root g true) = root g false := by
    rw [root_gen, pass, ← root_not]
    rfl
  rw [sec_mul, root_mul, he, sec_cancel, sec_mul, sec_gen]
  simp [turn, part]

namespace Chart

variable {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} {p : Chart D}

/-- The section at bit one of the image of the swap. -/
noncomputable def swapPart (p : Chart D) := sec (p.aut (gen a)) true

private theorem swap_data (h : p.Short) :
    root (p.aut (gen a)) false = true ∧ sec (p.aut (gen a)) false = p.swapPart⁻¹ := by
  have hr := p.root_aut (gen a) false
  simp only [h.fixed_d.2, root_gen, pass] at hr
  refine ⟨hr, ?_⟩
  have ht := sec_cancel (p.aut (gen a)) true
  rw [root_flip hr, ← map_inv, inv_gen] at ht
  exact ht

/-- In a short chart of a finite-index subgroup, the child numbered one sends the swap to its
conjugate by `swapPart`, with `swapPart` on the left. -/
theorem Short.child_swap (h : p.Short) :
    (p.child true).aut (gen a) = p.swapPart * gen a * p.swapPart⁻¹ := by
  have hf : root (gen a * gen b * gen a) false = false := by simp [pass]
  have ht := p.sec_aut hf true
  have hg : sec (gen a * gen b * gen a) true = gen a := by simp [pass, part]
  rw [hg, h.fixed_d.2, map_mul, map_mul, sec_mul, root_mul,
    root_flip (swap_data h).1, sec_mul, root_flip (swap_data h).1] at ht
  have hr := p.root_aut (gen b) false
  have hb := p.sec_aut (g := gen b) (by simp [pass]) false
  simp only [h.fixed_d.2, root_gen, pass] at hr
  simp only [h.fixed_d.2, sec_gen, part, h.fixed.2.2] at hb
  change _ * sec (p.aut (gen b)) false * sec (p.aut (gen a)) (root (p.aut (gen b)) false) =
    _ at ht
  rw [hr, hb, (swap_data h).2] at ht
  exact ht.symm

/-- Starting from a short chart of a finite-index subgroup, after `n` steps down the all-ones
source ray the chart is short and its swap section equals the `n`-fold iterate of `turn` on the
original swap section. -/
theorem Short.ray_turn (h : p.Short) (n : ℕ) :
    (p.ray n).Short ∧ (p.ray n).swapPart = turn^[n] p.swapPart := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    have he : p.ray (n + 1) = (p.ray n).child true := Function.iterate_succ_apply' _ _ _
    rw [he, Function.iterate_succ_apply', ← ih.2]
    refine ⟨ih.1.next, ?_⟩
    unfold swapPart
    rw [ih.1.child_swap, swap_section]
    rfl

private theorem short_inner (h : p.Short) (he : p.swapPart = 1 ∨ p.swapPart = gen b) :
    ∃ g : Γ, p.aut = MulAut.conj g⁻¹ := by
  have hr := (swap_data h).1
  have ht := (swap_data h).2
  rcases he with he | he
  · have ha : p.aut (gen a) = gen a := by
      apply split_ext (hr.trans (by simp [pass]))
      rintro (_ | _)
      · simp [ht, he, part]
      · simpa [part] using (show sec (p.aut (gen a)) true = 1 from he)
    refine ⟨1, on_letters ?_⟩
    intro i
    cases i <;> simp [ha, h.fixed.1, h.fixed.2.1, h.fixed_d.1]
  have ha : p.aut (gen a) = gen d * gen a * gen d := by
    apply split_ext (hr.trans (by simp [pass]))
    rintro (_ | _)
    · simp [ht, he, pass, part]
    · simpa [pass, part] using (show sec (p.aut (gen a)) true = gen b from he)
  refine ⟨gen d, on_letters ?_⟩
  obtain ⟨_, _, db, _, dc, bd⟩ := klein_table
  intro i
  cases i <;> simp [MulAut.conj_apply, ha, h.fixed.1, h.fixed.2.1, h.fixed_d.1,
    db, dc, bd, klein_table.2.1]

/-- From a chart of a finite-index subgroup, some chart along the all-ones source ray has an
inner induced automorphism. -/
theorem inner_on_ray (p : Chart D) :
    ∃ (n : ℕ) (g : Γ), (p.ray n).aut = MulAut.conj g⁻¹ := by
  obtain ⟨n, hn⟩ := p.ray_short
  obtain ⟨m, hm⟩ := reaches (p.ray n).swapPart
  obtain ⟨hs, he⟩ := (hn n le_rfl).ray_turn m
  rw [← he] at hm
  obtain ⟨g, hg⟩ := short_inner hs hm
  refine ⟨m + n, g, ?_⟩
  unfold ray at *
  rw [Function.iterate_add_apply]
  exact hg

end Chart

end MathlibExt.GroupTheory.BinaryBranchShift
