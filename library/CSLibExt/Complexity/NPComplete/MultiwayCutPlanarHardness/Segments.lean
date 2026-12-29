/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarDefs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inserting triangles along drawn edges

The invariant is a separating line for each pair of distinct edges, with at most one endpoint
of each edge on the line. A point just off the midpoint of an edge stays strictly on its side
of every separator for that edge. This permits repeated subdivisions without moving old edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open Filter Topology

/-- An oriented edge; the drawing ignores the orientation. -/
abbrev Edge := ℕ × ℕ

/-- A real affine functional on the plane, represented by two coefficients and a constant. -/
def side (l : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ := l.1 * p.1 + l.2.1 * p.2 + l.2.2

/-- Edges that agree as unordered pairs. -/
def Same (a b : Edge) : Prop := a = b ∨ a = b.swap

/-- Both endpoints are on the nonpositive side, at least one strictly so. -/
def Below (p : ℕ → ℝ × ℝ) (l : ℝ × ℝ × ℝ) (a : Edge) : Prop :=
  side l (p a.1) ≤ 0 ∧ side l (p a.2) ≤ 0 ∧ side l (p a.1) + side l (p a.2) < 0

/-- Equal unoriented edges or edges separated by an affine functional. -/
def Apart (p : ℕ → ℝ × ℝ) (a b : Edge) : Prop :=
  Same a b ∨ ∃ l, Below p l a ∧ Below p (-l) b

/-- A drawing separating any distinct edge pair by an affine functional. Unused vertices
up to any prescribed bound can be retained. -/
def Drawable (es : List Edge) : Prop :=
  ∀ n : ℕ, ∃ p : ℕ → ℝ × ℝ, Set.InjOn p (Set.Iio n) ∧
    (∀ e ∈ es, p e.1 ≠ p e.2) ∧ ∀ a ∈ es, ∀ b ∈ es, Apart p a b

/-- Each entry names a new vertex together with its two neighbors. -/
def forks (fs : List (ℕ × Edge)) : List Edge :=
  fs.flatMap fun (z, a, b) => [(a, z), (b, z)]

variable {es : List Edge} {p : ℕ → ℝ × ℝ} {a b : Edge}

private theorem side_neg (l : ℝ × ℝ × ℝ) (x : ℝ × ℝ) : side (-l) x = -side l x := by
  simp only [side, Prod.fst_neg, Prod.snd_neg]
  ring

private theorem Apart.symm (h : Apart p a b) : Apart p b a := by
  rcases h with (rfl | rfl) | ⟨l, ha, hb⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr ⟨-l, hb, by rwa [neg_neg]⟩

private theorem Apart.swap (h : Apart p a b) : Apart p a.swap b := by
  rcases h with (rfl | rfl) | ⟨l, ha, hb⟩
  · exact .inl (.inr rfl)
  · exact .inl (.inl rfl)
  · exact .inr ⟨l, ⟨ha.2.1, ha.1, by rw [add_comm]; exact ha.2.2⟩, hb⟩

/-- If `es` is drawable and every edge of `ds` occurs in `es` up to reversal, then `ds` is
drawable. -/
theorem Drawable.restrict {ds : List Edge} (h : Drawable es)
    (hs : ∀ a ∈ ds, ∃ e ∈ es, Same a e) : Drawable ds := by
  intro n
  obtain ⟨p, hp, he, hd⟩ := h n
  have ht (a) (ha : a ∈ ds) (b) (hb : b ∈ es) : Apart p a b := by
    obtain ⟨e, hmem, hsame⟩ := hs a ha
    rcases hsame with rfl | rfl
    · exact hd _ hmem b hb
    · exact (hd _ hmem b hb).swap
  refine ⟨p, hp, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, hmem, hsame⟩ := hs a ha
    rcases hsame with rfl | rfl
    · exact he _ hmem
    · exact (he _ hmem).symm
  · intro a ha b hb
    obtain ⟨e, hmem, hsame⟩ := hs b hb
    rcases hsame with rfl | rfl
    · exact ht _ ha _ hmem
    · exact (ht _ ha _ hmem).symm.swap.symm

private theorem Below.segment {l : ℝ × ℝ × ℝ} (h : Below p l a) {x : ℝ × ℝ}
    (hx : x ∈ SimpleGraph.Segment (p a.1) (p a.2)) :
    side l x ≤ 0 ∧ (side l x = 0 → x = p a.1 ∨ x = p a.2) := by
  obtain ⟨t, ht, hu, h₁, h₂⟩ := hx
  have eq : side l x = (1 - t) * side l (p a.1) + t * side l (p a.2) := by
    unfold side
    rw [h₁, h₂]
    ring
  obtain ⟨ha, hb, hs⟩ := h
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) ha
  have h₄ := mul_nonpos_of_nonneg_of_nonpos ht hb
  refine ⟨eq.trans_le (add_nonpos h₃ h₄), fun hz => ?_⟩
  rcases ht.eq_or_lt with ht | ht
  · left; apply Prod.ext <;> simp [h₁, h₂, ← ht]
  rcases hu.eq_or_lt with hu | hu
  · right; apply Prod.ext <;> simp [h₁, h₂, hu]
  have h₅ : (1 - t) * side l (p a.1) = 0 := by linarith
  have h₆ : t * side l (p a.2) = 0 := by linarith
  rw [(mul_eq_zero.mp h₅).resolve_left (sub_pos.mpr hu).ne',
    (mul_eq_zero.mp h₆).resolve_left ht.ne'] at hs
  simp at hs

/-- A drawable edge list defines a planar graph on `Fin n` for every `n`. -/
theorem Drawable.planar {n : ℕ} (h : Drawable es) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  obtain ⟨p, hinj, _, hsep⟩ := h n
  have hi : Function.Injective (fun v : Fin n => p v.val) := fun v w eq =>
    Fin.ext (hinj v.isLt w.isLt eq)
  have adj {v w : Fin n} (h : (Cslib.Complexity.Karp.edgeGraph n es).Adj v w) :
      (v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es := (SimpleGraph.fromRel_adj _ _ _ |>.mp h).2
  refine .inr ⟨_, hi, fun _ _ hv => hi.ne hv.ne, ?_⟩
  intro v w x y hv hx hne z hz
  have hpair : Apart p (v.val, w.val) (x.val, y.val) := by
    rcases adj hv with h₁ | h₁ <;> rcases adj hx with h₂ | h₂
    · exact hsep _ h₁ _ h₂
    · exact (hsep _ h₁ _ h₂).symm.swap.symm
    · exact (hsep _ h₁ _ h₂).swap
    · exact (hsep _ h₁ _ h₂).swap.symm.swap.symm
  rcases hpair with (eq | eq) | ⟨l, hl, hr⟩
  · obtain ⟨e, f⟩ := Prod.mk.inj eq
    exact False.elim (hne (by rw [Fin.ext e, Fin.ext f]))
  · obtain ⟨e, f⟩ := Prod.mk.inj eq
    exact False.elim (hne (by rw [Fin.ext e, Fin.ext f, Set.pair_comm]))
  · obtain ⟨h₁, h₂⟩ := hl.segment hz.1
    obtain ⟨h₃, h₄⟩ := hr.segment hz.2
    rw [side_neg] at h₃
    exact ⟨h₂ (by linarith), h₄ (by rw [side_neg]; linarith)⟩

private noncomputable def peak (u v : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((u.1 + v.1) / 2 - t * (v.2 - u.2), (u.2 + v.2) / 2 + t * (v.1 - u.1))

private theorem peak_avoids (u v w : ℝ × ℝ) (h : u ≠ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), peak u v t ≠ w := by
  by_cases he : peak u v 0 = w
  · subst w
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    intro eq
    have e := congrArg Prod.fst eq
    have f := congrArg Prod.snd eq
    simp only [peak, zero_mul, sub_zero, add_zero, sub_eq_self, add_eq_left, mul_eq_zero,
      ht.ne', false_or, sub_eq_zero] at e f
    exact h (Prod.ext f.symm e.symm)
  · have hc : ContinuousAt (peak u v) 0 := by unfold peak; fun_prop
    exact (hc.eventually_ne he).filter_mono nhdsWithin_le_nhds

private theorem triangular (a : Edge) (z : ℕ) (h : p a.1 ≠ p a.2)
    {t : ℝ} (ht : 0 < t) (hz : p z = peak (p a.1) (p a.2) t) :
    Apart p (a.1, z) a ∧ Apart p (a.2, z) a ∧ Apart p (a.1, z) (a.2, z) := by
  let u := p a.1
  let v := p a.2
  let x := v.1 - u.1
  let y := v.2 - u.2
  have hd : 0 < x ^ 2 + y ^ 2 := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have ht' := mul_pos ht hd
  let line := fun (r s : ℝ) (w : ℝ × ℝ) => (r, s, -(r * w.1 + s * w.2))
  refine ⟨.inr ⟨line (t*x+y) (t*y-x) u, ?_⟩, .inr ⟨line (y-t*x) (-x-t*y) v, ?_⟩,
    .inr ⟨line x y (p z), ?_⟩⟩ <;>
    simp only [Below, side_neg] <;>
    simp only [hz, side, line, peak, x, y, u, v] at * <;>
    constructor <;> refine ⟨?_, ?_, ?_⟩ <;> linarith only [hd, ht']

private theorem peak_side {l : ℝ × ℝ × ℝ} (h : Below p l a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), side l (peak (p a.1) (p a.2) t) < 0 := by
  have hc : Continuous (fun t => side l (peak (p a.1) (p a.2) t)) := by
    unfold side peak
    fun_prop
  refine (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.eventually_lt_const ?_
  have hs := h.2.2
  simp only [peak, side] at hs ⊢
  linarith

private theorem Drawable.fork (h : Drawable es) (ha : a ∈ es) {z : ℕ}
    (hf : ∀ e ∈ es, z ≠ e.1 ∧ z ≠ e.2) :
    Drawable (es ++ [(a.1, z), (a.2, z)]) := by
  intro n
  obtain ⟨p, hi, hne, hp⟩ := h n
  let q := fun t => peak (p a.1) (p a.2) t
  have safe : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b ∈ es,
      Same a b ∨ ∃ l, Below p l a ∧ Below p (-l) b ∧ side l (q t) < 0 := by
    apply (eventually_all_finite es.finite_toSet).mpr
    intro b hb
    rcases hp a ha b hb with he | ⟨l, hl, hr⟩
    · exact Eventually.of_forall fun _ => .inl he
    · exact (peak_side hl).mono fun _ hlt => .inr ⟨l, hl, hr, hlt⟩
  have free : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin n, q t ≠ p i.val :=
    eventually_all.mpr fun i => peak_avoids _ _ _ (hne a ha)
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hs, hfree, h₁, h₂⟩ := (pos.and (safe.and (free.and
    ((peak_avoids _ _ (p a.1) (hne a ha)).and (peak_avoids _ _ (p a.2) (hne a ha)))))).exists
  let f := Function.update p z (q t)
  have fz : f z = q t := Function.update_self ..
  have old (e) (he : e ∈ es) : f e.1 = p e.1 ∧ f e.2 = p e.2 :=
    ⟨Function.update_of_ne (hf e he).1.symm .., Function.update_of_ne (hf e he).2.symm ..⟩
  obtain ⟨fa, fb⟩ := old a ha
  have hn : f a.1 ≠ f a.2 := by rw [fa, fb]; exact hne a ha
  obtain ⟨h₃, h₄, h₅⟩ := triangular a z hn (t := t) ht (by rw [fa, fb, fz])
  have aux (e) (he : e ∈ es) : Apart f (a.1, z) e ∧ Apart f (a.2, z) e := by
    rcases hs e he with (rfl | rfl) | ⟨l, hl, hr, hlt⟩
    · exact ⟨h₃, h₄⟩
    · exact ⟨h₃.symm.swap.symm, h₄.symm.swap.symm⟩
    · have hbelow : Below f (-l) e := by
        unfold Below; rw [(old e he).1, (old e he).2]; exact hr
      refine ⟨.inr ⟨l, ?_, hbelow⟩, .inr ⟨l, ?_, hbelow⟩⟩
      · simp only [Below, fa, fz]
        exact ⟨hl.1, hlt.le, add_neg_of_nonpos_of_neg hl.1 hlt⟩
      · simp only [Below, fb, fz]
        exact ⟨hl.2.1, hlt.le, add_neg_of_nonpos_of_neg hl.2.1 hlt⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy e
    by_cases ex : x = z
    · subst x
      by_cases ey : y = z
      · exact ey.symm
      · rw [fz, show f y = p y from Function.update_of_ne ey ..] at e
        exact False.elim (hfree ⟨y, hy⟩ e)
    rw [show f x = p x from Function.update_of_ne ex ..] at e
    by_cases ey : y = z
    · subst y
      rw [fz] at e
      exact False.elim (hfree ⟨x, hx⟩ e.symm)
    rw [show f y = p y from Function.update_of_ne ey ..] at e
    exact hi hx hy e
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (he | rfl | rfl)
    · rw [(old e he).1, (old e he).2]; exact hne e he
    · simpa only [fa, fz] using (show p a.1 ≠ q t from h₁.symm)
    · simpa only [fb, fz] using (show p a.2 ≠ q t from h₂.symm)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (he | rfl | rfl) d (hd | rfl | rfl)
    · rcases hp e he d hd with heq | ⟨l, hl, hr⟩
      · exact .inl heq
      · right
        refine ⟨l, ?_⟩
        simp only [Below, (old e he).1, (old e he).2, (old d hd).1, (old d hd).2]
        exact ⟨hl, hr⟩
    · exact (aux e he).1.symm
    · exact (aux e he).2.symm
    · exact (aux d hd).1
    · exact .inl (.inl rfl)
    · exact h₅
    · exact (aux d hd).2
    · exact h₅.symm
    · exact .inl (.inl rfl)

/-- A drawable list remains drawable after adjoining two-edge paths between endpoints of
existing edges, provided their middle vertices are pairwise distinct and avoid every original
endpoint. -/
theorem Drawable.forks (h : Drawable es) (fs : List (ℕ × Edge))
    (hn : (fs.map Prod.fst).Nodup)
    (hf : ∀ t ∈ fs, ∀ e ∈ es, t.1 ≠ e.1 ∧ t.1 ≠ e.2)
    (he : ∀ t ∈ fs, ∃ e ∈ es, Same t.2 e) :
    Drawable (es ++ ArrayCut.forks fs) := by
  induction fs with
  | nil => simpa [ArrayCut.forks] using h
  | cons t fs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have h' := ih hn.2 (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      (fun u hu => he u (List.mem_cons_of_mem _ hu))
    have ht := hf t List.mem_cons_self
    obtain ⟨e, hm, hsame⟩ := he t List.mem_cons_self
    have hf' : ∀ d ∈ es ++ ArrayCut.forks fs, t.1 ≠ d.1 ∧ t.1 ≠ d.2 := by
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact ht d hd
      obtain ⟨u, hu, hd⟩ := List.mem_flatMap.mp hd
      have htu : t.1 ≠ u.1 := fun eq => hn.1 (List.mem_map.mpr ⟨u, hu, eq.symm⟩)
      obtain ⟨g, hg, hsame'⟩ := he u (List.mem_cons_of_mem _ hu)
      obtain ⟨h₁, h₂⟩ := ht g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rcases hsame' with eq | eq <;>
        simp only [eq] <;> first | exact ⟨h₁, htu⟩ | exact ⟨h₂, htu⟩
    apply (h'.fork (List.mem_append_left _ hm) hf').restrict
    intro d hd
    refine ⟨d, ?_, .inl rfl⟩
    simp only [List.mem_append, ArrayCut.forks, List.flatMap_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hd ⊢
    rcases hsame with eq | eq <;> simp only [eq] at hd <;> tauto

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
