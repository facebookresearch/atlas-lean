/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Turn

/-!
# Vertex weights

Consider a finite minimal offending layout satisfying the square rules, action
compatibility and fold condition. A balanced vertex of the first type gets at
least 78 units from three or more turns or the two-turn bound. A balanced vertex
of the second type gets that much from thirteen turns. At lower degree the
relative girth condition gives a fold. Any such fold forces a unique marked
singleton, which in turn determines the vertex containing the fold. Hence at most
two vertices can fall below the bound.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite

variable {D : Type} [Finite D] {G H C L : Type*} [Group G] [Group H] [MulAction Gᵐᵒᵖ C]
  {j : Bool → H →* G} {S : Bool → G → G → G → G → Prop} {A : G → ℕ}
  {s : Finset D} {F J V : Perm D} {t : D → Bool} {v : Bool → C → L} {p : D → C}
  {w r : D → G} {g : D → H} {a b : D} {xs : List D}

omit [Finite D] in
private theorem consecutive (c : Circuit V a xs) {u k : List D} {x y : D}
    (e : a :: xs = u ++ x :: y :: k) : V x = y ∧ x ≠ y := by
  have hn := c.nodup
  rw [e] at hn
  have ne : x ≠ y := fun h => (List.nodup_append.mp hn).2.1.notMem (by simp [h])
  refine ⟨?_, ne⟩
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact c.route.1
  | cons z u =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact (segment_append.mp c.route).2.1

namespace Layout

variable (h : Layout j S A v s F J t p w r g)
include h

/-- In a finite layout a vertex cycle through a selected dart stays in the
selected set and has constant origin type. -/
theorem along (ha : a ∈ s) (e : (F * J).SameCycle a b) : b ∈ s ∧ t b = t a := by
  obtain ⟨n, rfl⟩ := e.exists_nat_pow_eq
  clear e
  induction n with
  | zero => simp [ha]
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ⟨(h.face _).mpr ((h.partner _).mpr ih.1), (h.same_type ih.1).trans ih.2⟩

private theorem first_type (ha : a ∈ s) (ta : t a = false)
    (c : Circuit (F * J) a xs) (bal : Balanced (F * J) w a) :
    78 ≤ ((a :: xs).map fun d => angle A (t d) (r d)).sum := by
  have sa := h.bare a ha
  rw [ta] at sa
  match xs with
  | [] =>
    have e := (balanced_fixed (show (F * J) a = a from c.route)).mp bal
    rw [h.at_corner ha, ta] at e
    exact (h.rules.nonzero sa _ _ e).elim
  | [b] =>
    have tb := (h.along ha (show (F * J).SameCycle a b from c.mem_iff.mp (by simp))).2.trans ta
    simpa [ta, tb, angle] using h.pair_bound ha ta c bal
  | b :: d :: l =>
    obtain ⟨hb, tb⟩ := h.along ha (c.mem_iff.mp (show b ∈ _ from by simp))
    obtain ⟨hd, td⟩ := h.along ha (c.mem_iff.mp (show d ∈ _ from by simp))
    have sb := h.bare b hb
    have sd := h.bare d hd
    rw [tb, ta] at sb
    rw [td, ta] at sd
    have u := h.rules.lower sa
    have u' := h.rules.lower sb
    have u'' := h.rules.lower sd
    simp only [List.map_cons, List.sum_cons, tb, td, ta, angle, Bool.false_eq_true, ite_false]
    omega

private theorem short_fold (ha : a ∈ s) (ta : t a = true)
    (c : Circuit (F * J) a xs) (bal : Balanced (F * J) w a) (small : (a :: xs).length ≤ 12) :
    ∃ d ∈ s, (F * J).SameCycle a d ∧ (F * J) (F d) = F d ∧ marked (F * J) w (F d) ∧
      ∀ i q k z, v i q = v k z := by
  have here (x) (hx : x ∈ a :: xs) : x ∈ s ∧ t x = true :=
    (h.along ha (c.mem_iff.mp hx)).imp_right (fun u => u.trans ta)
  have raw (x) (hx : x ∈ a :: xs) : ∃ y z u, S true (r x) y z u := by
    obtain ⟨m, e⟩ := here x hx
    exact ⟨_, _, _, e ▸ h.bare x m⟩
  let f (x) := g (F.symm x)
  have prod : ((a :: xs).map fun x => (j true (f x))⁻¹ * r x * j true (g x)).prod = 1 := by
    have eq : (a :: xs).map (fun x => (j true (f x))⁻¹ * r x * j true (g x)) =
        (a :: xs).map w := by
      apply List.map_inj_left.mpr
      intro x hx
      obtain ⟨m, e⟩ := here x hx
      rw [h.at_corner m, e]
      rfl
    rw [eq, List.map_cons, List.prod_cons, c.product bal]
  obtain ⟨x, y, l, k, e, inv, eq⟩ := h.rules.short D r f g (a :: xs) (by simp) small raw prod
  obtain ⟨xy, ne⟩ := consecutive c e
  have mx : x ∈ a :: xs := by rw [e]; simp
  obtain ⟨hx, tx⟩ := here x mx
  subst y
  exact ⟨x, hx, c.mem_iff.mp mx, h.fold_mark hx tx ne (by simpa [f] using eq) inv⟩

private theorem bound (ha : a ∈ s) (c : Circuit (F * J) a xs)
    (small : ((a :: xs).map fun d => angle A (t d) (r d)).sum < 78) :
    marked (F * J) w a ∨
      ∃ d ∈ s, (F * J).SameCycle a d ∧ (F * J) (F d) = F d ∧ marked (F * J) w (F d) ∧
        ∀ i q k z, v i q = v k z := by
  by_cases bal : Balanced (F * J) w a
  · cases ta : t a with
    | false => exact (small.not_ge (h.first_type ha ta c bal)).elim
    | true =>
      have eq : (a :: xs).map (fun d => angle A (t d) (r d)) =
          (a :: xs).map (fun _ => 6) := by
        apply List.map_inj_left.mpr
        intro d hd
        simp [angle, (h.along ha (c.mem_iff.mp hd)).2, ta]
      rw [eq, List.map_const', List.sum_replicate, smul_eq_mul] at small
      exact .inr (h.short_fold ha ta c bal (by omega))
  exact .inl bal

/-- In a finite layout two vertex representatives suffice to cover all selected
vertex cycles of weight below 78. They may coincide. -/
theorem exceptions :
    ∃ x y, ∀ a ∈ s, ∀ xs, Circuit (F * J) a xs →
      ((a :: xs).map fun d => angle A (t d) (r d)).sum < 78 →
      (F * J).SameCycle a x ∨ (F * J).SameCycle a y := by
  by_cases fold : ∃ d ∈ s, (F * J) (F d) = F d ∧ marked (F * J) w (F d) ∧
      ∀ i q k z, v i q = v k z
  · obtain ⟨d, hd, fixed, md, same⟩ := fold
    have marked_eq (b) (hb : b ∈ s) (mb : marked (F * J) w b) : b = F d :=
      SameCycle.eq_of_right (h.bad.apart b hb mb _ ((h.face _).mpr hd) md (same _ _ _ _)) fixed
    refine ⟨F d, d, ?_⟩
    intro a ha xs c small
    rcases h.bound ha c small with ma | ⟨e, he, ae, _, me, _⟩
    · exact .inl ((marked_eq a ha ma).sameCycle _)
    have ed := F.injective (marked_eq _ ((h.face _).mpr he) me)
    exact .inr (ed ▸ ae)
  have mark (a) (ha : a ∈ s) (xs) (c : Circuit (F * J) a xs)
      (small : ((a :: xs).map fun d => angle A (t d) (r d)).sum < 78) : marked (F * J) w a := by
    rcases h.bound ha c small with ma | ⟨e, he, _, f, m, k⟩
    · exact ma
    exact (fold ⟨e, he, f, m, k⟩).elim
  obtain ⟨x, hx, mx⟩ := h.bad.present
  by_cases two : ∃ y ∈ s, marked (F * J) w y ∧ ¬ (F * J).SameCycle x y
  · obtain ⟨y, hy, my, ne⟩ := two
    exact ⟨x, y, fun a ha l c u => (h.bad.few a ha (mark a ha l c u) x hx mx y hy my).imp_right
      (fun e => e.resolve_right ne)⟩
  push Not at two
  exact ⟨x, x, fun a ha l c u => .inl (two _ ha (mark a ha l c u)).symm⟩

end Layout

end MathlibExt.GroupTheory.PeriodicStabilizer
