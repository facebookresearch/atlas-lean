/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network

/-!
# Reading and extending colors

The signal of an occurrence is its port color. The direct wire at row two equates the two
copies, the row-one wires propagate equality, and each test forces distinct signals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network

open Function Slot

variable {n : ℕ} {E : Type} (p : Equiv.Perm (E × Ix n))

/-- For any wiring permutation `p`, the network has a total coloring in `n + 4` colors iff
its occurrences have signals in that palette that agree across `p` and differ at each test. -/
public theorem paint_iff : Paint p ↔
    ∃ g : E × Ix n → Hue n, (∀ o, g (p o) = g o) ∧ ∀ e, Injective (fun t => g (e, t)) := by
  constructor
  · rintro ⟨c, d, hc, hd, hinj, he⟩
    let g (s : Bool) (o : E × Ix n) := d (o.1, test s) o.2
    have signal (s : Bool) (o : E × Ix n) (i : Ix n) :
        d (o.1, row s o.2 i) 0 = g s o := by
      let r (i) := (o.1, row s o.2 i)
      let b (j) := (o.1, col s o.2 j)
      have eq (i j) : d (r i) j.succ = d (b j) i :=
        he _ _ _ _ (by simp [r, b, nbr]) rfl
      have ht : d (r 0) 0 = g s o :=
        he _ _ _ _ (by simp [r, nbr, far]) rfl
      refine Eq.trans ?_ ht
      apply ports_eq (fun i => c (r i)) (fun j => c (b j)) (fun i j => d (r i) j.succ)
        (fun i => d (r i) 0)
      · intro i j
        simpa [r, b, nbr] using hc (r i) j.succ
      · exact fun _ _ => hd _ _
      · intro i j
        rw [eq]
        exact hd _ _
      · exact fun i j => (hinj (r i)).ne (Fin.succ_ne_zero j)
      · exact fun _ => hd _ _
      · exact fun i => (hinj (r i)).comp (Fin.succ_injective _)
      · intro j x y h
        simp only [eq] at h
        exact hinj _ h
    have mirror (o) : g false o = g true o := by
      rw [← signal false o 2, ← signal true o 2]
      have h0 : (2 : Ix n) ≠ 0 := by
        simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
      have h1 : (2 : Ix n) ≠ 1 := by
        simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)]
      apply he <;> simp [nbr, far, h0, h1]
    refine ⟨g false, fun o => ?_, fun e => hinj (e, test false)⟩
    rw [mirror (p o), ← signal true (p o) 1, ← signal false o 1]
    apply he <;> simp [nbr, far, turn]
  rintro ⟨g, hg, hi⟩
  have missing (e : E) : ∃ m, ∀ t, g (e, t) ≠ m := by
    by_contra! h
    have hs : Surjective (fun t => g (e, t)) := h
    have := Fintype.card_le_of_surjective _ hs
    simp [Ix, Hue] at this
  choose m hm using missing
  obtain ⟨a, b, hab⟩ := mirrored_rows p g (fun o => m o.1) (fun o => hm o.1 o.2) hg
  let r (s : Bool) := if s then b else a
  have hr (s o) : Injective (r s o) := by
    cases s
    · exact (hab o).1
    · exact (hab o).2.1
  have hr' (s o i) : r s o i ≠ g o := by
    cases s
    · exact (hab o).2.2.1 i
    · exact (hab o).2.2.2.1 i
  have ht (s o) : r s o 0 ≠ m o.1 := by
    cases s
    · exact (hab o).2.2.2.2.1
    · exact (hab o).2.2.2.2.2.1
  have hl (s o) : r s o 1 ≠ r (!s) (turn p s o) 1 := by
    cases s
    · exact (hab o).2.2.2.2.2.2.1
    · simpa [r, turn] using (hab (p.symm o)).2.2.2.2.2.2.1.symm
  have hm' (s o i) (h0 : i ≠ 0) (h1 : i ≠ 1) : r s o i ≠ r (!s) o i := by
    have h := (hab o).2.2.2.2.2.2.2 i h0 h1
    cases s
    · exact h
    · exact h.symm
  let c : E × Slot n → Hue n
    | (e, test _) => m e
    | (e, row s t i) => r s (e, t) i
    | (e, col _ t _) => g (e, t)
  -- The internal edges are a cyclic Latin rectangle on the complement of the signal.
  let d : E × Slot n → Ix n → Hue n
    | (e, test _) => fun t => g (e, t)
    | (e, row s t i) => Fin.cons (g (e, t)) (fun j => r s (e, t) (i + j.succ))
    | (e, col s t j) => fun i => r s (e, t) (i + j.succ)
  refine ⟨c, d, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e, s | ⟨s, t, i⟩ | ⟨s, t, j⟩⟩ l
    · exact (ht s (e, l)).symm
    · cases l using Fin.cases with
      | succ j => simpa [nbr, c] using hr' s (e, t) i
      | zero =>
        by_cases h0 : i = 0
        · simpa [h0, c, nbr, far] using ht s (e, t)
        by_cases h1 : i = 1
        · simpa [h1, c, nbr, far] using hl s (e, t)
        simpa [c, nbr, far, h0, h1] using hm' s (e, t) i h0 h1
    · exact (hr' s (e, t) l).symm
  · rintro ⟨e, s | ⟨s, t, i⟩ | ⟨s, t, j⟩⟩ l
    · exact hm e l
    · cases l using Fin.cases with
      | zero => simpa [d, c] using (hr' s (e, t) i).symm
      | succ j =>
        simp only [d, c, Fin.cons_succ]
        apply (hr s (e, t)).ne
        simp
    · exact hr' _ _ _
  · rintro ⟨e, s | ⟨s, t, i⟩ | ⟨s, t, j⟩⟩
    · exact hi e
    · apply Fin.cons_injective_of_injective
      · rintro ⟨j, h⟩
        exact hr' _ _ _ h
      · intro x y h
        exact Fin.succ_injective _ (add_left_cancel (hr s (e, t) h))
    · intro x y h
      exact add_right_cancel (hr s (e, t) h)
  · intro v l w q hw hq
    suffices ∃ j, nbr p (nbr p v l) j = v ∧ d v l = d (nbr p v l) j by
      obtain ⟨j, hj, he⟩ := this
      rw [hw] at hj he
      rwa [← nbr_injective p w (hj.trans hq.symm)]
    rcases v with ⟨e, s | ⟨s, t, i⟩ | ⟨s, t, j⟩⟩
    · exact ⟨0, by simp [nbr, far, d]⟩
    · cases l using Fin.cases with
      | succ j => exact ⟨i, by simp [nbr, d]⟩
      | zero =>
        by_cases h : i = 0
        · exact ⟨t, by simp [nbr, d, far, h]⟩
        have hback := hg (p.symm (e, t))
        rw [p.apply_symm_apply] at hback
        refine ⟨0, ?_⟩
        by_cases h1 : i = 1 <;> cases s <;> simp [nbr, far, h, h1, d, turn, hg, hback]
    · exact ⟨j.succ, by simp [nbr, d]⟩

/-- Positions zero and one name the endpoints. Any later position belongs only to this edge. -/
@[expose] public def key (x : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  if x.2 = 0 then (0, x.1.1, 0) else if x.2 = 1 then (0, x.1.2, 0) else (x.2, x.1)

/-- Suppose `edge` is injective and the `p`-invariant signals with values in `Fin (n + 4)`
are exactly those constant on each fiber of `key`. The network has a total coloring iff the
endpoints of `edge` can be properly colored with `n + 4` colors. -/
public theorem signals_iff (edge : E → ℕ × ℕ) (hinj : Injective edge)
    (hcycle : ∀ g : E × Ix n → Hue n, (∀ o, g (p o) = g o) ↔
      g.FactorsThrough (fun o => key (edge o.1, o.2.val))) :
    Paint p ↔ ∃ c : ℕ → Hue n, ∀ e, c (edge e).1 ≠ c (edge e).2 := by
  rw [paint_iff]
  constructor
  · rintro ⟨g, hg, hi⟩
    obtain ⟨c, rfl⟩ := (factorsThrough_iff g).mp ((hcycle g).mp hg)
    refine ⟨fun x => c (0, x, 0), fun e => ?_⟩
    simpa [key, Function.comp_def] using (hi e).ne (show (0 : Ix n) ≠ 1 by simp)
  rintro ⟨c, hc⟩
  -- Place the two prescribed colors by successive transpositions.
  have he (e) : ∃ f : Ix n → Hue n, Injective f ∧ f 0 = c (edge e).1 ∧ f 1 = c (edge e).2 := by
    let a := c (edge e).1
    let b := c (edge e).2
    let σ := Equiv.swap (0 : Hue n) a
    let τ := Equiv.swap (σ 1) b
    have h0 : σ 0 = a := Equiv.swap_apply_left _ _
    have ha : a ≠ σ 1 := h0 ▸ σ.injective.ne (by simp : (0 : Hue n) ≠ 1)
    refine ⟨fun i => τ (σ i.castSucc), τ.injective.comp (σ.injective.comp
      (Fin.castSucc_injective _)), ?_, ?_⟩
    · simp only [Fin.castSucc_zero, h0]
      exact Equiv.swap_apply_of_ne_of_ne ha (hc e)
    · simp only [Fin.castSucc_one]
      exact Equiv.swap_apply_left _ _
  choose f hf h0 h1 using he
  refine ⟨fun o => f o.1 o.2, (hcycle (fun o => f o.1 o.2)).mpr ?_, hf⟩
  rintro ⟨e, i⟩ ⟨e', j⟩ h
  change key (edge e, i.val) = key (edge e', j.val) at h
  change f e i = f e' j
  simp only [key, Fin.val_eq_zero_iff, show ∀ l : Ix n, l.val = 1 ↔ l = 1 from
    fun l => by simpa using (Fin.val_inj (a := l) (b := 1))] at h
  split_ifs at h <;> simp_all only [Prod.mk.injEq, true_and, and_true, Fin.val_inj,
    Fin.val_eq_zero_iff, eq_comm (a := (0 : ℕ)), hinj.eq_iff] <;> grind

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network
