/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.PlaceSection
public import MathlibExt.GroupTheory.ThreeTranspositions.Internal.ForceSection
import Mathlib.Algebra.Group.End

/-!
# Consistency of the phase comparisons

A reflection fixing the base line can carry any rich point to one of the selected
partners in the chart. It also fixes a second selected partner. The comparison at
that second partner shows that the reflection preserves the reference phase, so
the comparisons at the selected partners suffice for all rich points.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section

variable {G : Type} [Group G] {D : Set G} {p : Nat → G} {t u y z : G}

private abbrev R (a b : G) := a * b * a⁻¹
private abbrev op := sectionChart.op

open Classical in
private noncomputable def mark (t u : G) : Bool := decide (Commute u t)

private noncomputable def compare (e x y t : G) :=
  compareBits (mark t y) (mark t (R x (R e y))) (mark t (R e (R x y)))
    (mark t (R e y)) (mark t (R e (R x (R e y)))) (mark t (R x y))

private noncomputable def covered (e x y t : G) :=
  let pair (j : G) := mark t j || mark t (R e j)
  pair y || pair (R x y) || pair (R x (R e y))

private def Rich (D : Set G) (p : Nat → G) (t : G) :=
  t ∈ D ∧ ¬ Commute (p 0) t ∧ ¬ Commute (p 1) t ∧ ¬ Commute (p 2) t

private lemma shift (g x y : G) : Commute (R g x) (R g y) ↔ Commute x y := by
  change Commute (MulAut.conj g x) (MulAut.conj g y) ↔ _
  simp only [Commute, SemiconjBy, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

private lemma fixed (c : Commute y z) : R y z = z := mul_inv_eq_iff_eq_mul.mpr c.eq

private lemma conj (z x y : G) : R z (R x y) = R (R z x) (R z y) := by
  simp [R, mul_assoc]

private lemma along (s : Reduced G D) (hu : u ∈ D) (y z : G) :
    Commute y (R u z) ↔ Commute (R u y) z := by
  have eq : R u (R u z) = z := by
    change MulAut.conj u (MulAut.conj u z) = z
    rw [← MulAut.mul_apply, ← map_mul, ← pow_two, s.sq _ hu, map_one]; rfl
  rw [← shift u y, eq]

private lemma third (h : Realized D p 165 op) : R (p 0) (p 1) = p 2 :=
  (h.2 0 (by decide) 1 (by decide)).2.2.trans (congrArg p (by decide +kernel : op 0 1 = 2))

private lemma readPlane (h : Realized D p 165 op) {i : Nat} (hi : i < 165)
    {b : Nat → Bool} (e : ∀ j < 165, mark t (p j) = b j) :
    compare (p 0) (p 1) (p i) t = colour i b ∧ covered (p 0) (p 1) (p i) t = covers i b := by
  have q (j : Nat) (hj : j < 165) : R (p 0) (p j) = p (op 0 j) :=
    (h.2 0 (by decide) _ hj).2.2
  have r (j : Nat) (hj : j < 165) : R (p 1) (p j) = p (op 1 j) :=
    (h.2 1 (by decide) _ hj).2.2
  have a := (h.2 0 (by decide) i hi).1
  have c := (h.2 1 (by decide) i hi).1
  have d := (h.2 1 (by decide) _ a).1
  have f := (h.2 0 (by decide) _ c).1
  have g := (h.2 0 (by decide) _ d).1
  simp only [compare, covered, q _ hi, r _ hi, r _ a, q _ c, q _ d, e _ hi, e _ a, e _ c,
    e _ d, e _ f, e _ g, colour, covers, op, and_self]

private lemma profile (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    (m : Rich D p t) : ∃ k < 507, 165 ≤ k ∧ Profile p 165 (mask k) t ∧ richMask k := by
  obtain ⟨k, hk, low, v⟩ := catalogue s inf h m.1
  refine ⟨k, hk, low, v, ?_, ?_, ?_⟩
  · simpa using mt (v 0 (by decide)).mpr m.2.1
  · simpa using mt (v 1 (by decide)).mpr m.2.2.1
  simpa using mt (v 2 (by decide)).mpr m.2.2.2

private lemma selected (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    {i : Nat} (hi : i < 16) (m : Rich D p t) :
    covered (p 0) (p 1) (p (partner i)) t = true ∧
      compare (p 0) (p 1) (p (partner i)) t =
        (compare (p 0) (p 1) (p 3) (p (partner i)) == compare (p 0) (p 1) (p 3) t) := by
  classical
  obtain ⟨k, hk, low, v, rich⟩ := profile s inf h m
  have test := checkAll_sound signs (k - 165) (by omega)
  dsimp only at test
  rw [Nat.sub_add_cancel low, ite_eq_left rich] at test
  have w := checkAll_sound test i hi
  simp only [Bool.and_eq_true, beq_iff_eq] at w
  have l := (of_decide_eq_true (checkAll_sound goodPartners i hi)).1
  have et (j : Nat) (hj : j < 165) : mark t (p j) = (mask k).testBit j := by
    rw [mark, Bool.eq_iff_iff, decide_eq_true_eq, v j hj]
  have eu (j : Nat) (hj : j < 165) :
      mark (p (partner i)) (p j) = (op j (partner i) == partner i) := by
    rw [mark, Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, (h.2 j hj _ l).2.1]
  rw [(readPlane h l et).1, (readPlane h l et).2,
    (readPlane h (i := 3) (by decide) eu).1, (readPlane h (i := 3) (by decide) et).1]
  exact w

private lemma transport (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    (m : Rich D p y) :
    ∃ z ∈ D, ∃ a < 16, ∃ b < 16, Commute z (p 0) ∧ Commute z (p 1) ∧ Commute z (p 2) ∧
      R z y = p (partner a) ∧ Commute z (p (partner b)) := by
  obtain ⟨k, hk, low, v, rich⟩ := profile s inf h m
  have test := checkAll_sound links (k - 165) (by omega)
  dsimp only at test
  rw [Nat.sub_add_cancel low, decide_eq_true_eq] at test
  obtain ⟨ha, hb, u, w, c, f, g, j⟩ := test rich
  let a := bridge k % 16
  let b := bridge k / 16
  let i := partner a
  have l : i < 165 := (of_decide_eq_true (checkAll_sound goodPartners a ha)).1
  have q := (of_decide_eq_true (checkAll_sound goodPartners b hb)).1
  have n : ¬ Commute (p i) y := fun e => by simpa [u, i, a] using (v _ l).mp e
  have moved (r : Nat) (hr : r < 165) (e : (mask k).testBit (op i r) = true) :
      Commute (R (p i) y) (p r) := by
    apply Commute.symm
    rw [along s (h.1 _)]
    have eq : R (p i) (p r) = p (op i r) := (h.2 i l r hr).2.2
    rw [eq]; exact (v _ (h.2 _ l _ hr).1).mpr e
  refine ⟨_, s.stable (p i) _ m.1, a, ha, b, hb, moved 0 (by decide) f, moved 1 (by decide) g,
    moved 2 (by decide) j, exchange s (h.1 i) m.1 n, ?_⟩
  have ca := (h.2 _ l _ q).2.1.mpr c
  have cb := (v _ q).mpr w
  exact (ca.mul_left cb.symm).mul_left ca.inv_left

private lemma transfer {e x : G} (a : Commute z e) (b : Commute z x) (y t : G) :
    compare e x (R z y) (R z t) = compare e x y t ∧
      covered e x (R z y) (R z t) = covered e x y t := by
  classical
  have m (v : G) : mark (R z t) (R z v) = mark t v := by
    rw [mark, mark, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, shift]
  have l (v : G) : R e (R z v) = R z (R e v) := by rw [conj z e, fixed a]
  have r (v : G) : R x (R z v) = R z (R x v) := by rw [conj z x, fixed b]
  simp only [compare, covered, l, r, m, and_self]

private lemma formula (s : Reduced G D) (inf : D.Infinite) (h : Realized D p 165 op)
    (hy : Rich D p y) (ht : Rich D p t) :
    covered (p 0) (p 1) y t = true ∧ compare (p 0) (p 1) y t =
      (compare (p 0) (p 1) (p 3) y == compare (p 0) (p 1) (p 3) t) := by
  obtain ⟨z, hz, a, ha, b, hb, e, x, k, m, n⟩ := transport s inf h hy
  have preserve {v : G} (hv : Rich D p v) : Rich D p (R z v) := by
    refine ⟨s.stable _ _ hv.1, ?_, ?_, ?_⟩
    · rw [along s hz, fixed e]; exact hv.2.1
    · rw [along s hz, fixed x]; exact hv.2.2.1
    rw [along s hz, fixed k]; exact hv.2.2.2
  have phase {v : G} (hv : Rich D p v) :
      compare (p 0) (p 1) (p 3) (R z v) = compare (p 0) (p 1) (p 3) v := by
    have t₁ := (transfer e x (p (partner b)) v).1
    rw [fixed n, (selected s inf h hb (preserve hv)).2, (selected s inf h hb hv).2] at t₁
    exact (show ∀ p x y : Bool, (p == x) = (p == y) → x = y by decide) _ _ _ t₁
  have u := selected s inf h ha (preserve ht)
  have q := phase hy
  rw [m] at q
  rw [← m, (transfer e x y t).2, (transfer e x y t).1, m, q, phase ht] at u
  exact u

/- Every comparison around a line uses one common orientation, and no test misses its plane. -/
public theorem aligned (s : Reduced G D) (inf : D.Infinite) (plane : SingletonPlane D)
    {e : G} (he : e ∈ D) : FourRows.AlignedAt D e := by
  obtain ⟨p, h⟩ := sectionExists s inf plane
  intro x hx y hy xy t ht
  obtain ⟨q, a, rfl, rfl⟩ := placed s inf h he hx.1 hx.2
  have rich {v : G} (m : v ∈ FourRows.near D (q 0))
      (n : ¬ Commute (q 1) v ∧ ¬ Commute (R (q 0) (q 1)) v) : Rich D q v :=
    ⟨m.1, m.2, n.1, by rw [← third a]; exact n.2⟩
  have ry := rich hy xy
  constructor
  · let p₀ (v : G) := mark t v || mark t (R (q 0) v)
    change (p₀ (q 1) || p₀ y || p₀ (R (q 1) y) || p₀ (R (q 1) (R (q 0) y))) = true
    by_cases c : Commute (q 1) t
    · simp [p₀, mark, c]
    by_cases d : Commute (R (q 0) (q 1)) t
    · simp [p₀, mark, d]
    have u := (formula s inf a ry (rich ht ⟨c, d⟩)).1
    rw [Bool.or_assoc, Bool.or_assoc]
    exact (Bool.or_eq_true _ _).mpr (.inr (by rw [← Bool.or_assoc]; exact u))
  intro xt u hu xu
  have rt := rich ht xt
  have ru := rich hu xu
  change (compare (q 0) (q 1) y t == compare (q 0) (q 1) y u) = compare (q 0) (q 1) t u
  rw [(formula s inf a ry rt).2, (formula s inf a ry ru).2, (formula s inf a rt ru).2]
  exact (show ∀ b c d : Bool, ((b == c) == (b == d)) = (c == d) by decide) _ _ _

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.Incidence.Section
