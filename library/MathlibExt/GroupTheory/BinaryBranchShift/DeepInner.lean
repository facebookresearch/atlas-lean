/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.InnerSections

/-!
# Uniform inner action by single letters

Transport the inner chart on the directed ray to every source vertex
on the same relative level. Below each such vertex contraction makes
the conjugating sections small. Finite binary levels give uniform
bounds, first within a chart and then across all source vertices.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

private def EventuallyBelow (P : List Bool → Prop) (v : List Bool) :=
  ∃ d : ℕ, ∀ t : List Bool, d ≤ t.length → P (v ++ t)

private theorem uniform_below {P : List Bool → Prop} {v : List Bool} (n : ℕ)
    (h : ∀ w : List Bool, w.length = n → EventuallyBelow P (v ++ w)) :
    EventuallyBelow P v := by
  induction n generalizing v with
  | zero => simpa using h [] rfl
  | succ n ih =>
    have hh (i : Bool) : EventuallyBelow P (v ++ [i]) := by
      apply ih
      intro t ht
      simpa using h (i :: t) (by simp [ht])
    obtain ⟨a, ha⟩ := hh false
    obtain ⟨b, hb⟩ := hh true
    refine ⟨max a b + 1, ?_⟩
    rintro (_ | ⟨i, t⟩) ht
    · simp at ht
    cases i
    · simpa using ha t (by simp at ht; omega)
    · simpa using hb t (by simp at ht; omega)

namespace Chart

variable {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} (p : Chart D)

private theorem ray_source (n : ℕ) :
    (p.ray n).src = p.src ++ List.replicate n true := by
  induction n with
  | zero => simp [ray]
  | succ n ih =>
    have he : p.ray (n + 1) = (p.ray n).child true := Function.iterate_succ_apply' _ _ _
    rw [he, child_src, ih, List.append_assoc, List.replicate_succ']

private theorem inner_level :
    ∃ n : ℕ, ∀ w : List Bool, w.length = n →
      ∃ (q : Chart D) (g : Γ), q.src = p.src ++ w ∧ q.aut = MulAut.conj g⁻¹ := by
  obtain ⟨n, g, hg⟩ := p.inner_on_ray
  refine ⟨n, fun w hw => ?_⟩
  have hl := p.left.trans (List.prefix_append p.src w).length_le
  obtain ⟨u, hu⟩ := D.forward _ hl
  have hp := (p.matched.prefix hu).mpr (List.prefix_append _ _)
  have hr := p.right.trans hp.length_le
  obtain ⟨σ, hσ⟩ := hu.induced (D.full _ hl) (D.full _ hr)
  let q : Chart D := ⟨_, _, hl, hr, hu, σ, hσ⟩
  obtain ⟨x, hx, _⟩ := transport (v := List.replicate n true) (w := w) (by simp [hw]) 1
  obtain ⟨k, hk, hv, he⟩ := D.full p.src p.left x
  have ht : act k (p.ray n).src = q.src := by
    rw [ray_source, act_append, hv, he, hx]
  obtain ⟨a, ha⟩ := translate_inner (q := q) ⟨k, hk⟩ ht hg
  exact ⟨q, a, rfl, ha⟩

private theorem small_below :
    EventuallyBelow (fun v => ∃ (q : Chart D) (g : Γ),
      q.src = v ∧ Small g ∧ q.aut = MulAut.conj g⁻¹) p.src := by
  obtain ⟨n, hn⟩ := p.inner_level
  apply uniform_below n
  intro w hw
  obtain ⟨q, g, he, hg⟩ := hn w hw
  obtain ⟨d, hd⟩ := contracts g
  refine ⟨d, fun t ht => ?_⟩
  obtain ⟨r, hr, hi⟩ := inner_below hg t
  exact ⟨r, _, by rw [hr, he], hd t ht, hi⟩

/-- Given a cut for an automorphism of a finite-index subgroup, every sufficiently deep vertex
is the source of a chart for this cut whose induced map is conjugation by a letter or the
identity. -/
theorem deep_inner (D : Cut s) :
    ∃ d : ℕ, ∀ v : List Bool, d ≤ v.length →
      ∃ (q : Chart D) (g : Γ), q.src = v ∧ Small g ∧ q.aut = MulAut.conj g⁻¹ := by
  obtain ⟨d, hd⟩ := deep_match s D.depth
  let P (v : List Bool) := ∃ (q : Chart D) (g : Γ),
    q.src = v ∧ Small g ∧ q.aut = MulAut.conj g⁻¹
  have h : EventuallyBelow P [] := by
    apply uniform_below (max d D.depth)
    intro w hw
    obtain ⟨u, hu, hm⟩ := hd w (by omega)
    have hl : D.depth ≤ w.length := by omega
    obtain ⟨σ, hσ⟩ := hm.induced (D.full _ hl) (D.full _ hu)
    exact small_below (⟨w, u, hl, hu, hm, σ, hσ⟩ : Chart D)
  simpa [EventuallyBelow, P] using h

end Chart

end MathlibExt.GroupTheory.BinaryBranchShift
