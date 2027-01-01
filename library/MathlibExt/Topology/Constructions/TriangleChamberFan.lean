/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.TriangleChamberStars

/-! # Radial and angular fibers in a closed chamber cap -/

public noncomputable section
open Convexity Set Function Topology
open scoped unitInterval
namespace TriangleSurface

private lemma cap_eq (p : Equiv.Perm (Fin 3)) (r s t u : I) :
    capWeights p r t = capWeights p s u ↔ r = s ∧ (r = 0 ∨ t = u) := by
  constructor
  · intro h
    have hj (i : Fin 3) := congrArg (fun w : StdSimplex ℝ (Fin 3) ↦ w.weights (p i)) h
    have h0 := hj 0; have h2 := hj 2
    simp only [cap_apply] at h0 h2
    change 1 - 3 / 4 * r.val = 1 - 3 / 4 * s.val at h0
    change 3 / 4 * r.val * t.val = 3 / 4 * s.val * u.val at h2
    have rs : r = s := Subtype.ext (by linarith)
    subst s; refine ⟨rfl, ?_⟩
    by_cases z : r = 0
    · exact Or.inl z
    · have nz : r.val ≠ 0 := by simpa only [unitInterval.coe_ne_zero] using z
      apply Or.inr; apply Subtype.ext
      exact (mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 / 4 : ℝ) ≠ 0) nz)) h2
  · rintro ⟨rfl, rfl | rfl⟩
    · apply StdSimplex.ext; apply Finsupp.ext; intro j; obtain ⟨i, rfl⟩ := p.surjective j
      rw [cap_apply, cap_apply]; fin_cases i <;> simp
    · rfl

namespace Chambers
variable {D : Type*} (C : Chambers D) (p : Equiv.Perm (Fin 3)) {a : D} (q : (C.ends p).Tour a)

private lemma only_one {A : Fin 3 → Prop} {k : Fin 3} (h : ∀ i, A i → i = k) {d e : D}
    (v : C.Walk A d e) : d = e ∨ C.across k d = e := by
  induction v with
  | rel d e u =>
    obtain ⟨i, hi, rfl⟩ := u
    exact Or.inr (congrArg (fun j ↦ C.across j d) (h i hi).symm)
  | refl => exact Or.inl rfl
  | symm d e _ ih =>
    rcases ih with rfl | eq
    · exact Or.inl rfl
    · exact Or.inr ((congrArg (C.across k) eq.symm).trans (C.back k d))
  | trans d e f _ _ ih jh =>
    rcases ih with rfl | eq <;> rcases jh with rfl | eq' <;> first
      | exact Or.inl rfl
      | exact Or.inr eq
      | exact Or.inr eq'
      | exact Or.inl ((C.back k d).symm.trans ((congrArg (C.across k) eq).trans eq'))

private lemma no_step {A : Fin 3 → Prop} (h : ∀ i, ¬ A i) {d e : D} (v : C.Walk A d e) : d = e := by
  induction v with
  | rel d e u => obtain ⟨i, hi, _⟩ := u; exact (h i hi).elim
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

private lemma zero_at (r t : I) (hr : r ≠ 0) {i : Fin 3} (h : (capWeights p r t).weights i = 0) :
    (i = p 1 ∧ t = 1) ∨ (i = p 2 ∧ t = 0) := by
  obtain ⟨j, rfl⟩ := p.surjective i; rw [cap_apply] at h
  have nz : r.val ≠ 0 := unitInterval.coe_ne_zero.mpr hr
  fin_cases j
  · change 1 - 3 / 4 * r.val = 0 at h; exfalso; linarith [r.2.2]
  · change 3 / 4 * r.val * (1 - t.val) = 0 at h
    have z := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) nz)
    exact Or.inl ⟨rfl, Subtype.ext (by change t.val = 1; linarith)⟩
  · change 3 / 4 * r.val * t.val = 0 at h
    exact Or.inr ⟨rfl, Subtype.ext ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) nz))⟩

@[expose]
def fanPoint (i : Fin q.length) (b : Bool) (r t : I) := C.point (C.row p q i b) (capWeights p r t)

private lemma atCenter (i : Fin q.length) (b : Bool) (t : I) :
    C.fanPoint p q i b 0 t = C.point a (capWeights p 0 0) := by
  apply (C.point_eq ..).mpr; refine ⟨(cap_eq p ..).mpr ⟨rfl, .inl rfl⟩, ?_⟩
  have path := (C.in_rows p q _).mpr ⟨i, b, rfl⟩
  have hz (j : Fin 3) : (capWeights p 0 t).weights j = 0 ↔ j ≠ p 0 := by
    obtain ⟨j, rfl⟩ := p.surjective j; rw [cap_apply]; fin_cases j <;> simp [p.injective.eq_iff]
  simp_rw [hz]; exact Relation.EqvGen.symm _ _ path

private lemma left_read (i j : Fin q.length) (b c : Bool) :
    C.across (p 2) (C.row p q i b) = C.row p q j c ↔
      (b = true ∧ c = false ∧ finRotate q.length i = j) ∨
        (b = false ∧ c = true ∧ finRotate q.length j = i) := by
  cases b
  · have h : C.across (p 2) (q.even i) = C.row p q j c ↔
        q.even i = C.across (p 2) (C.row p q j c) :=
      ⟨fun eq ↦ (C.back _ _).symm.trans (congrArg (C.across _) eq),
       fun eq ↦ (congrArg (C.across _) eq).trans (C.back _ _)⟩
    cases c
    · obtain ⟨k, rfl⟩ := (finRotate q.length).surjective i
      have hl := (congrArg (C.across (p 2)) (C.row_left p q k).symm).trans (C.back _ _)
      change C.across (p 2) (q.even _) = q.even j ↔ _; rw [hl]; simp [Ne.symm (q.apart j k)]
    · change C.across (p 2) (q.even i) = C.row p q j true ↔ _; rw [h]
      change q.even i = C.across (p 2) (q.odd j) ↔ _
      rw [C.row_left]; simp [q.even_inj.eq_iff, eq_comm]
  · change C.across (p 2) (q.odd i) = C.row p q j c ↔ _
    rw [C.row_left]; cases c <;> simp [row, q.even_inj.eq_iff, q.apart]

/-- **Radius and angle determine a point in the marked chamber cap.**

Fix a chamber structure, a permutation $p$ of the three colors and a tour $q$ of length $n$
for the crossings of the sides opposite $p(2)$ and $p(1)$. For an index $k < n$, a row of
the tour (the first for `b = false`, the second for `b = true`) and $r, t \in [0, 1]$, the
point `fanPoint p q k b r t` is the quotient point of the $k$-th chamber of that row with
weights $1 - 3r/4$, $3r(1-t)/4$ and $3rt/4$ at the colors $p(0)$, $p(1)$, $p(2)$
(`capWeights p r t`). Its angle `Angle.coord k b t` is $k + t/2$ (first row) or
$k + 1 - t/2$ (second row) in $\mathbb{R}/n\mathbb{Z}$. Two such points are equal exactly
when their radii $r$ agree and either that radius is zero or their angles agree.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
lemma fan_fibers (i j : Fin q.length) (b c : Bool) (r s t u : I) :
    C.fanPoint p q i b r t = C.fanPoint p q j c s u ↔
      r = s ∧ (r = 0 ∨ Angle.coord i b t = Angle.coord j c u) := by
  constructor
  · intro eq
    obtain ⟨hw, path⟩ := (C.point_eq ..).mp eq
    obtain ⟨rfl, hr | rfl⟩ := (cap_eq p ..).mp hw
    · exact ⟨rfl, Or.inl hr⟩
    by_cases hr : r = 0
    · exact ⟨rfl, Or.inl hr⟩
    refine ⟨rfl, Or.inr ((Angle.fibers ..).mpr ⟨rfl, ?_⟩)⟩
    by_cases z : t = 0
    · obtain h | h := C.only_one (k := p 2) (fun k hk ↦ ((zero_at p r t hr hk).resolve_left
        (fun a ↦ by rw [z] at a; exact zero_ne_one a.2)).1) path
      · exact Or.inl ((C.row_eq ..).mp h)
      · exact Or.inr (.inr ⟨z, (C.left_read ..).mp h⟩)
    by_cases o : t = 1
    · obtain h | h := C.only_one (k := p 1) (fun k hk ↦ ((zero_at p r t hr hk).resolve_right
        (fun a ↦ by rw [o] at a; exact one_ne_zero a.2)).1) path
      · exact Or.inl ((C.row_eq ..).mp h)
      · rw [row_right] at h; exact Or.inr (.inl ⟨o, ((C.row_eq ..).mp h).1⟩)
    exact Or.inl ((C.row_eq ..).mp (C.no_step (fun k hk ↦ (zero_at p r t hr hk).elim
      (fun a ↦ o a.2) (fun a ↦ z a.2)) path))
  · rintro ⟨rfl, rfl | angle⟩
    · exact (C.atCenter p q i b t).trans (C.atCenter p q j c u).symm
    obtain ⟨rfl, h⟩ := (Angle.fibers ..).mp angle
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, lr⟩
    · rfl
    · have step (v : Bool) : C.fanPoint p q i v r 1 = C.fanPoint p q i (!v) r 1 := by
        unfold fanPoint; rw [← C.row_right p q i v]
        exact C.paired _ (capWeights p r 1) (p 1) (by rw [cap_apply]; simp)
      cases b <;> cases c <;> first | rfl | exact step false | exact step true
    · have eq := (C.left_read p q i j b c).mpr lr
      exact (C.paired _ (capWeights p r 0) (p 2) (by rw [cap_apply]; simp)).trans
        (congrArg (fun d ↦ C.point d _) eq)

end Chambers
end TriangleSurface
