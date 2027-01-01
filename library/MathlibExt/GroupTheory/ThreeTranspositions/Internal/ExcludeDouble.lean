/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.Reference
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Excluding the 360-point chart in an infinite reduced system

Choose a last attainable bound for a profile with an infinite fibre and both
kinds of incidence. Comparing the fibre with a reflected copy gives a strictly
later bound on the third point. A second comparison gives at least the original
bound, so a third point in another infinite fibre can be returned to this one.
These are the two tests needed for the finite-fibre argument.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence

open Bounds Fibre Subgroup

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {x y : G} {P : Nat → Prop}
  {m n k : Nat}

private abbrev H (p : Nat → G) := points p 360
private abbrev infiniteTraces (D : Set G) (p : Nat → G) := subjects D p 360 (varied D (H p))
private abbrev present (p : Nat → G) (t : G) := fun i => Commute (p i) t
private abbrev op := doubleChart.op
private abbrev R (x y : G) := x * y * x⁻¹

private lemma bit {m : Nat} (h : m ≠ 0) : ∃ i, m.testBit i = true := by
  by_contra! e
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [e i]

private lemma clipped {i : Nat} : (clip n m).testBit i = true ↔ m.testBit i = true ∧ i < n := by
  simp only [clip, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]

private lemma xor (x y : Bool) : (x ^^ y) = true →
    (x = true ∧ y = false) ∨ (x = false ∧ y = true) := by cases x <;> cases y <;> decide

private lemma swap_comm {a b i : G} (s : Reduced G D) (ha : a ∈ D)
    (ca : Commute i a) (nb : ¬ Commute i b) : ¬ Commute i (R a b) := by
  intro q
  have tw : a * (a * b * a⁻¹) * a⁻¹ = b := by
    have e : a * a = 1 := by rw [← pow_two, s.sq a ha]
    rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, ← mul_inv_rev, e, inv_one, mul_one]
  exact nb (tw ▸ (ca.mul_right q).mul_right ca.inv_right)

private lemma incident (s : Reduced G D) (hx : x ∈ D) (hy : y ∈ D) (xy : ¬ Commute x y)
    (u : Profile p 360 m x) (v : Profile p 360 n y) :
    Knows (present p (R x y)) (clip 360 (m &&& n)) ∧
      Knows (fun i => ¬ present p (R x y) i) (clip 360 (m ^^^ n)) := by
  constructor
  · intro i hi
    obtain ⟨c, l⟩ := clipped.mp hi
    rw [Nat.testBit_and, Bool.and_eq_true] at c
    have a := (u i l).mpr c.1
    exact (a.mul_right ((v i l).mpr c.2)).mul_right a.inv_right
  intro i hi
  obtain ⟨c, l⟩ := clipped.mp hi
  rw [Nat.testBit_xor] at c
  rcases xor _ _ c with ⟨a, b⟩ | ⟨a, b⟩
  · exact swap_comm s hx ((u _ l).mpr a) (fun e => by simpa [b] using (v i l).mp e)
  have eq : R x y = R y x := s.cross _ hx _ hy xy
  rw [eq]
  exact swap_comm s hy ((v _ l).mpr b) (fun e => by simpa [a] using (u i l).mp e)

private lemma noSmall (s : Reduced G D) (h : Realized D p 360 op) (hx : x ∈ D)
    (tr : Trace p x 360 P) {m : Nat} (short : m ∈ doubleShort ∨ m ∈ testShort)
    (e : Exact P 36 m) : False :=
  notShort s short ⟨p, h.inDouble, x, hx, fun i hi =>
    (tr i (by omega)).symm.trans (e i hi)⟩

private lemma localTest (s : Reduced G D) (h : Realized D p 360 op) (hx : x ∈ D) :
    Local doubleTable testShort (present p x) := by
  constructor
  · exact h.bounded
  · intro g c i hi b
    by_cases l : g < 360
    · have v := (ownTrace p x 360).reflect h s g l i hi
      rw [c.eq, mul_inv_cancel_right] at v
      apply v.mp
      change Commute (p (doubleChart.op g i)) x
      simpa only [doubleTable, doubleMove, ite_eq_left l, present] using b
    simpa only [doubleTable, doubleMove, ite_eq_right l, present] using b
  · intro w m hm e
    obtain ⟨g, _, v⟩ := (ownTrace p x 360).word h s hx w
    exact noSmall s h (s.stable g _ hx) v (.inr hm) e

private lemma chartFamily (s : Reduced G D) (h : Realized D p 360 op) :
    Family doubleTable.n doubleTable.r doubleTable.a (infiniteTraces D p) :=
  h.family s (h.varied s)

private lemma third_test (s : Reduced G D) (h : Realized D p 360 op) (hx : x ∈ D) (hy : y ∈ D)
    (xy : ¬ Commute x y) (u : Profile p 360 m x) (v : Profile p 360 n y) (t : Test)
    (test : compareAt doubleTable testShort k m n t = true) :
    R x y ∈ fewPoints D (H p) ∨
      (varied D (H p) (R x y) ∧ Attains doubleTable (present p (R x y)) k) := by
  have ht := s.stable x y hy
  by_cases b : (slice D (H p) (R x y)).Finite
  · exact .inl ⟨ht, b⟩
  rw [compareAt, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨pos, neg⟩ := incident s hx hy xy u v
  obtain ⟨i, ci⟩ := bit test.1.2
  obtain ⟨j, cj⟩ := bit test.1.1
  have d : varied D (H p) (R x y) := ⟨b,
    ⟨_, ⟨i, (clipped.mp ci).2, rfl⟩, pos i ci⟩, _, ⟨j, (clipped.mp cj).2, rfl⟩, neg j cj⟩
  have f : infiniteTraces D p (present p (R x y)) := ⟨_, ht, d, ownTrace _ _ _⟩
  exact .inr ⟨d, Test.sound (chartFamily s h) f (localTest s h ht) _ pos neg test.2⟩

private lemma next (s : Reduced G D) (h : Realized D p 360 op) (hx : x ∈ D)
    (d : varied D (H p) x) (stop : Last doubleTable (infiniteTraces D p) k)
    {l : Nat} (a : Attains doubleTable (present p x) l) : l ≤ k := by
  obtain ⟨j, lj, jh, w, b⟩ := a
  have f : infiniteTraces D p (present p x) := ⟨x, hx, d, ownTrace _ _ _⟩
  exact lj.trans (le_of_not_gt (fun e => stop j e ⟨jh, _, Bounds.moved (chartFamily s h) f w, b⟩))

private lemma returnTo (s : Reduced G D) (h : Realized D p 360 op) (hx : x ∈ D)
    (d : varied D (H p) x) (stop : Last doubleTable (infiniteTraces D p) k)
    (a : Attains doubleTable (present p x) k) (size : (doubleRow k).width = 360)
    (turn : (doubleRow k).turn = 0) :
    ∃ g ∈ closure (H p), Profile p 360 (doubleRow k).pattern (R g x) := by
  have f : infiniteTraces D p (present p x) := ⟨x, hx, d, ownTrace _ _ _⟩
  obtain ⟨j, le, jh, w, b⟩ := a
  have r := Bounds.moved (chartFamily s h) f w
  have eq := le_antisymm le (le_of_not_gt (fun e => stop j e ⟨jh, _, r, b⟩))
  subst j
  have z := terminal doubleTable (chartFamily s h) doubleChecked jh stop r b
  change Exact (_ ∘ act doubleMove (doubleRow k).turn) (doubleRow k).width _ at z
  rw [turn, size] at z
  obtain ⟨g, hg, t⟩ := (ownTrace p x 360).word h s hx w
  exact ⟨g, hg, t.profile z⟩

omit [Group G] in
private lemma finiteH (p : Nat → G) : (H p).Finite := by
  apply (Set.finite_range (fun i : Fin 360 => p i.val)).subset
  rintro x ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi⟩, rfl⟩

private lemma hit {i : Nat} (a : Profile p 360 m x) (hi : i < 360)
    (v : m.testBit i = false) : ¬ Commute (p i) x := fun e => by
  simpa [v] using (a i hi).mp e

private lemma reflected (s : Reduced G D) (h : Realized D p 360 op) (a : Profile p 360 m x)
    {i : Nat} (hi : i < 360) (e : ∀ j < 360, n.testBit j = m.testBit (op i j)) :
    Profile p 360 n (R (p i) x) := by
  apply ((ownTrace p x 360).reflect h s i hi).profile
  intro j hj
  rw [e j hj]
  exact a _ (h.2 i hi j hj).1

private lemma strict (s : Reduced G D) (h : Realized D p 360 op)
    (hk : k < 52) (stop : Last doubleTable (infiniteTraces D p) k)
    (size : (doubleRow k).width = 360) (turn : (doubleRow k).turn = 0)
    (a : Profile p 360 (doubleRow k).pattern x)
    (subset : sub (basis id (doubleRow k).generators) (clip 360 (doubleRow k).pattern) = true)
    {l : Nat} (hl : l < 360) (miss : (doubleRow k).pattern.testBit l = false)
    {u v : G} (hu : u ∈ slice D (H p) x) (hv : v ∈ slice D (H p) x)
    (c : Commute (p l) (R u v)) :
    R u v ∈ fewPoints D (H p) ∨ ∀ z ∈ H p, Commute z (R u v) := by
  have ht : R u v ∈ D := s.stable _ _ hv.1
  by_cases fin : (slice D (H p) (R u v)).Finite
  · exact .inl ⟨ht, fin⟩
  right
  by_contra! fail
  have t : infiniteTraces D p (present p (R u v)) :=
    ⟨_, ht, ⟨fin, ⟨_, ⟨l, hl, rfl⟩, c⟩, fail⟩, ownTrace _ _ _⟩
  have all : Knows (present p (R u v)) (clip 360 (doubleRow k).pattern) := by
    intro i hi
    obtain ⟨m, lt⟩ := clipped.mp hi
    have gu := ((a.ofSame hu.2) i lt).mpr m
    have gv := ((a.ofSame hv.2) i lt).mpr m
    exact (gu.mul_right gv).mul_right gu.inv_right
  have eq := terminal doubleTable (chartFamily s h) doubleChecked hk stop t (smaller subset all)
  change Exact (present p (R u v) ∘ act doubleMove (doubleRow k).turn)
    (doubleRow k).width (doubleRow k).pattern at eq
  rw [turn, size] at eq
  have bad := (eq l hl).mp c
  simp [miss] at bad

private lemma tests (s : Reduced G D) (h : Realized D p 360 op)
    (hk : k < 52) (stop : Last doubleTable (infiniteTraces D p) k)
    (size : (doubleRow k).width = 360) (turn : (doubleRow k).turn = 0)
    (a : Profile p 360 (doubleRow k).pattern x) (b : varied D (H p) x)
    (t : Comparisons) (usable : Comparisons.check doubleTable testShort k t = true) : False := by
  simp only [Comparisons.check, Bool.and_eq_true, decide_eq_true_eq] at usable
  obtain ⟨⟨⟨⟨sub, hl, hi, hj, nl, ni, nj, ij⟩, masks⟩, pair⟩, cross⟩ := usable
  have maps (i : Nat) (lt : i < 360) := checkAll_sound masks i lt
  simp only [Bool.and_eq_true, beq_iff_eq] at maps
  have left (v : G) (hv : v ∈ slice D (H p) x) : Profile p 360 t.firstMask (R (p t.first) v) :=
    reflected s h (a.ofSame hv.2) hi (fun _ l => (maps _ l).1.2)
  have right (v : G) (hv : v ∈ slice D (H p) x) : Profile p 360 t.secondMask (R (p t.second) v) :=
    reflected s h (a.ofSame hv.2) hj (fun _ l => (maps _ l).2)
  have hd : H p ⊆ D := by rintro _ ⟨i, _, rfl⟩; exact h.1 i
  have lh : p t.axis ∈ H p := ⟨_, hl, rfl⟩
  apply b.1
  refine finiteByTests (A := slice D (H p) x) (L := {p t.axis}) (H := H p)
    (B := fewPoints D (H p)) (a := p t.first) (b := p t.second) s (fun _ m => m.1)
    (Set.singleton_subset_iff.mpr lh) hd (Set.finite_singleton _) (Set.singleton_nonempty _)
    (fewPoints_finite D (finiteH _)) ?_ ?_ ?_ ⟨_, hi, rfl⟩ ⟨_, hj, rfl⟩ ?_ ?_
  · rintro z rfl v hv
    exact hit (a.ofSame hv.2) hl nl
  · rintro z rfl u hu v hv adj
    have l : Profile p 360 t.axisMask (R (p t.axis) v) :=
      reflected s h (a.ofSame hv.2) hl (fun _ lt => (maps _ lt).1.1)
    rcases third_test s h hu.1 (s.stable _ _ hv.1) adj (a.ofSame hu.2) l _ pair with q | ⟨d, w⟩
    · exact q
    exact (Nat.not_succ_le_self k (next s h (s.stable _ _ (s.stable _ _ hv.1)) d stop w)).elim
  · intro u hu v hv _ c
    exact strict s h hk stop size turn a sub hl nl hu hv (c _ rfl)
  · intro v hv
    exact ⟨hit (a.ofSame hv.2) hi ni, hit (a.ofSame hv.2) hj nj, hit (right v hv) hi ij⟩
  · intro u hu v hv r₁ r₂ adj z
    left
    have l : r₁ ∈ D := s.stable _ _ hu.1
    have r : r₂ ∈ D := s.stable _ _ hv.1
    rcases third_test s h l r adj (left _ hu) (right _ hv) _ cross with q | ⟨d, w⟩
    · exact .inl q.2
    obtain ⟨g, hg, pr⟩ := returnTo s h (s.stable _ _ r) d stop w size turn
    refine .inr ⟨g, hg, s.stable g _ (s.stable _ _ r), ?_⟩
    rintro _ ⟨j, lt, rfl⟩
    exact (a j lt).trans (pr j lt).symm

/- An infinite reduced space cannot contain the 360-point reflection chart. -/
private theorem noLargeChart (s : Reduced G D) (inf : D.Infinite)
    (h : Realized D p 360 doubleChart.op) : False := by
  have neq : p 0 ≠ p 1 := by
    have n : ¬ Commute (p 0) (p 1) := by
      rw [(h.2 0 (by decide) 1 (by decide)).2.1]; decide +kernel
    exact fun e => n (by rw [e])
  have hd : H p ⊆ D := by rintro _ ⟨i, _, rfl⟩; exact h.1 i
  obtain ⟨y, hy, v⟩ := exists_varied s inf (finiteH p) hd
    (x := p 0) (y := p 1) ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ neq
  obtain ⟨j, hj, stop, P, ⟨t, ht, b, tr⟩, eq⟩ := maximal doubleTable (chartFamily s h)
    ⟨_, y, hy, v, ownTrace p y 360⟩ doubleChecked
  change Exact P (doubleRow j).width (doubleRow j).pattern at eq
  rcases comparisons j hj with ⟨lt, small⟩ | ⟨size, turn, q⟩
  · rw [lt] at eq
    exact noSmall s h ht tr (.inl small) eq
  rw [size] at eq
  have a := tr.profile eq
  rcases q with zero | full | one | ⟨c, r⟩
  · obtain ⟨_, ⟨i, hi, rfl⟩, m⟩ := b.2.1
    simpa [zero] using (a i hi).mp m
  · obtain ⟨_, ⟨i, hi, rfl⟩, m⟩ := b.2.2
    apply m
    apply (a i hi).mpr
    rw [full]
    exact (show ∀ a b : Nat, b < a → ((1 <<< a) - 1 : Nat).testBit b = true from by
      intro a b lt
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact lt) 360 i hi
  · apply b.1
    apply Set.Subsingleton.finite
    intro u hu v hv
    exact (identified s h hu.1 (a.ofSame hu.2) one).trans
      (identified s h hv.1 (a.ofSame hv.2) one).symm
  exact tests s h hj stop size turn a b c r

/- Consequently a two-per-fibre trace cannot occur on a base chart. -/
public theorem noDouble (s : Reduced G D) (inf : D.Infinite) : ¬ Occurs D 34635832 := by
  rintro ⟨p, a, t, ht, pr⟩
  obtain ⟨q, h, _⟩ := doubleChartExtension s a ht pr
  exact noLargeChart s inf h

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence
