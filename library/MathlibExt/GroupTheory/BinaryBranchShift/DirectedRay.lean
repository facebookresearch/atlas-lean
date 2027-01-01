/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryBranchShift.Charts

/-!
# Directed letters along a ray

In a chart of a finite-index subgroup, follow the source child numbered one. The
corresponding target bits are initially unknown. By contraction, the images of the
three directed letters eventually have length at most one in every chart on this path.
The trivial section of `d` distinguishes it, and then the occurrence of `d` as a
section distinguishes `c`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BinaryBranchShift

open Letter

/-- The nonidentity letters that fix the root. -/
def DirectedLetter (x : Letter) := x = b ∨ x = c ∨ x = d

/-- Each directed letter acts nontrivially. -/
theorem directed_ne_one {x : Letter} (h : DirectedLetter x) : gen x ≠ 1 := by
  have ha : gen a ≠ 1 := by
    intro he
    have ht := congrArg (fun g => root g false) he
    simp [pass] at ht
  have hb : gen b ≠ 1 := by
    intro he
    exact ha (by simpa [part] using congrArg (fun g => sec g false) he)
  rcases h with rfl | rfl | rfl
  · exact hb
  · intro he
    exact ha (by simpa [part] using congrArg (fun g => sec g false) he)
  · intro he
    exact hb (by simpa [part] using congrArg (fun g => sec g true) he)

private lemma predecessor {x : Letter} (h : DirectedLetter x) :
    ∃ y, DirectedLetter y ∧ root (gen y) false = false ∧ sec (gen y) true = gen x := by
  rcases h with rfl | rfl | rfl
  · exact ⟨d, by simp [DirectedLetter, pass, part]⟩
  · exact ⟨b, by simp [DirectedLetter, pass, part]⟩
  · exact ⟨c, by simp [DirectedLetter, pass, part]⟩

namespace Chart

variable {H : Subgroup Γ} [H.FiniteIndex] {s : MulAut H} {D : Cut s} (p : Chart D)

/-- For a chart of a finite-index subgroup, descend `n` steps along the all-ones source ray. -/
noncomputable def ray (n : ℕ) := (fun q : Chart D => q.child true)^[n] p

/-- All three directed letters have small images. -/
def Short (p : Chart D) := ∀ x, DirectedLetter x → Small (p.aut (gen x))

private theorem ray_image (n : ℕ) {x : Letter} (h : DirectedLetter x) :
    ∃ y, DirectedLetter y ∧ ∃ t : List Bool, t.length = n ∧
      (p.ray n).aut (gen x) = atVertex (p.aut (gen y)) t := by
  induction n generalizing x with
  | zero => exact ⟨x, h, [], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, hr, he⟩ := predecessor h
    obtain ⟨y, hy, t, ht, ha⟩ := ih hz
    refine ⟨y, hy, t ++ [(p.ray n).bit true], by simp [ht], ?_⟩
    have hw := (p.ray n).sec_aut hr true
    rw [he, ha] at hw
    rw [atVertex_append]
    unfold ray
    rw [Function.iterate_succ_apply']
    exact hw.symm

/-- For a chart of a finite-index subgroup, all sufficiently deep charts along the all-ones
source ray have small images of the directed letters. -/
theorem ray_short : ∃ n : ℕ, ∀ m ≥ n, (p.ray m).Short := by
  obtain ⟨i, hi⟩ := contracts (p.aut (gen b))
  obtain ⟨j, hj⟩ := contracts (p.aut (gen c))
  obtain ⟨k, hk⟩ := contracts (p.aut (gen d))
  refine ⟨max i (max j k), fun m hm x hx => ?_⟩
  obtain ⟨y, hy, t, ht, he⟩ := p.ray_image m hx
  rw [he]
  rcases hy with rfl | rfl | rfl
  · exact hi _ (by omega)
  · exact hj _ (by omega)
  exact hk _ (by omega)

variable {p}

/-- For a chart of a finite-index subgroup, if the directed letters have small images then they
still do at the child numbered one. -/
theorem Short.next (h : p.Short) : (p.child true).Short := by
  intro x hx
  obtain ⟨y, hy, hr, he⟩ := predecessor hx
  have ht := p.sec_aut hr true
  rw [he] at ht
  rw [← ht]
  exact (h _ hy).atVertex [p.bit true]

private theorem short_directed (h : p.Short) {x : Letter} (hx : DirectedLetter x) :
    ∃ y, DirectedLetter y ∧ p.aut (gen x) = gen y := by
  obtain ⟨y, hy⟩ := h x hx
  have hr : root (gen x) false = false := by rcases hx with rfl | rfl | rfl <;> simp [pass]
  have hp := p.root_aut (gen x) false
  rw [hr, hy] at hp
  have hn : p.aut (gen x) ≠ 1 := fun he =>
    directed_ne_one hx (p.aut.injective (he.trans (map_one p.aut).symm))
  refine ⟨y, ?_, hy⟩
  cases y <;> simp_all [DirectedLetter, pass]

private theorem small_d {y : Letter} (hy : DirectedLetter y) {i : Bool}
    (he : sec (gen y) i = 1) : y = d ∧ i = false := by
  have ha : gen a ≠ 1 := by
    intro h
    have ht := congrArg (fun g => root g false) h
    simp [pass] at ht
  have hb := directed_ne_one (x := b) (by simp [DirectedLetter])
  have hc := directed_ne_one (x := c) (by simp [DirectedLetter])
  have hd := directed_ne_one (x := d) (by simp [DirectedLetter])
  rcases hy with rfl | rfl | rfl <;> cases i <;> simp_all [part]

/-- For a chart of a finite-index subgroup, small images of the directed letters imply that the
automorphism fixes `d` and the bit map is the identity. -/
theorem Short.fixed_d (h : p.Short) : p.aut (gen d) = gen d ∧ ∀ i, p.bit i = i := by
  obtain ⟨y, hy, he⟩ := short_directed h (x := d) (by simp [DirectedLetter])
  have ht := p.sec_aut (g := gen d) (by simp [pass]) false
  rw [he] at ht
  obtain ⟨rfl, hf⟩ := small_d hy (i := p.bit false) (by simpa [part] using ht)
  refine ⟨he, ?_⟩
  rintro (_ | _)
  · exact hf
  have hn := p.bit_injective.ne (by decide : true ≠ false)
  rw [hf] at hn
  exact Bool.eq_true_of_not_eq_false hn

/-- For a chart of a finite-index subgroup, small images of the directed letters imply that the
automorphism fixes `c` and `b` and its zero child fixes `a`. -/
theorem Short.fixed (h : p.Short) :
    p.aut (gen c) = gen c ∧ p.aut (gen b) = gen b ∧
      (p.child false).aut (gen a) = gen a := by
  have hc : p.aut (gen c) = gen c := by
    obtain ⟨y, hy, he⟩ := short_directed h (x := c) (by simp [DirectedLetter])
    have ht := p.sec_aut (g := gen c) (by simp [pass]) true
    have hv : sec (gen y) true = gen d := by
      simpa [he, h.fixed_d.2, part, h.next.fixed_d.1] using ht
    rcases hy with rfl | rfl | rfl
    · have hcd : gen c = gen d := by simpa [part] using hv
      have hh := klein_table.2.1
      rw [hcd, gen_sq] at hh
      exact (directed_ne_one (x := b) (by simp [DirectedLetter]) hh.symm).elim
    · exact he
    · have hh : gen c = gen d := p.aut.injective (he.trans h.fixed_d.1.symm)
      exact he.trans hh.symm
  refine ⟨hc, ?_, ?_⟩
  · rw [← klein_table.2.1, map_mul, hc, h.fixed_d.1]
  · simpa [hc, h.fixed_d.2, part] using
      (p.sec_aut (g := gen c) (by simp [pass]) false).symm

end Chart

end MathlibExt.GroupTheory.BinaryBranchShift
