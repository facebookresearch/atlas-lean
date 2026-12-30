/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic
public import MathlibExt.AlgebraicGeometry.BrillNoetherCech
import Mathlib.Tactic

noncomputable section

/-!
# Relative polynomial differential forms

Polynomial differential forms in `r` fibre variables and their pullback under changes of coordinates
whose Jacobian is constant on the fibres. In characteristic zero, closed forms of positive degree
have primitives, and for an affine bundle of rank `r` exactness above `r` for the forms gives
exactness above `2r` for the functions on the base.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

universe u

-- A commuting double complex, with horizontal degree second.
private structure Grid where
  V : ℕ → ℕ → Type u
  [add : ∀ i j, AddCommGroup (V i j)]
  v : ∀ i j, V i j →+ V (i + 1) j
  h : ∀ i j, V i j →+ V i (j + 1)
  vv : ∀ i j x, v (i + 1) j (v i j x) = 0
  hh : ∀ i j x, h i (j + 1) (h i j x) = 0
  vh : ∀ i j x, v i (j + 1) (h i j x) = h (i + 1) j (v i j x)

attribute [instance] Grid.add

namespace Grid

variable (G : Grid.{u})

-- Exactness and truncation conditions in the vertical direction.
private def Resolves (n : ℕ) : Prop :=
  (∀ i j (x : G.V (i + 1) j), G.v (i + 1) j x = 0 → ∃ y, G.v i j y = x) ∧
  ∀ j (x : G.V n j), G.v n j x = 0

-- Exactness condition on rows above the bound.
private def RowBound (b : ℕ) : Prop :=
  ∀ i j, b ≤ j → ∀ x : G.V i (j + 1), G.h i (j + 1) x = 0 → ∃ y, G.h i j y = x

-- A nonzero horizontal cohomology class of the zeroth vertical kernel in degree `q + 1`.
private def Obstruction (q : ℕ) : Prop :=
  ∃ z : G.V 0 (q + 1), G.v 0 (q + 1) z = 0 ∧ G.h 0 (q + 1) z = 0 ∧
    ¬ ∃ y : G.V 0 q, G.v 0 q y = 0 ∧ G.h 0 q y = z

private theorem lift {n b : ℕ} (V : G.Resolves n) (B : G.RowBound b)
    (s i j : ℕ) (hi : i + s = n) (hj : b + s ≤ j) (z : G.V i (j + 1))
    (hz : G.v i (j + 1) z = 0) (hz' : G.h i (j + 1) z = 0) :
    ∃ y : G.V i j, G.v i j y = 0 ∧ G.h i j y = z := by
  induction s generalizing i j with
  | zero =>
    obtain ⟨y, hy⟩ := B i j (by omega) z hz'
    change i = n at hi
    subst i
    exact ⟨y, V.2 j y, hy⟩
  | succ s ih =>
    obtain _ | j := j
    · omega
    obtain ⟨y, hy⟩ := B i (j + 1) (by omega) z hz'
    obtain ⟨w, hw, hw'⟩ := ih (i + 1) j (by omega) (by omega) (G.v i (j + 1) y)
      (G.vv _ _ _) (by rw [← G.vh, hy, hz])
    obtain ⟨a, ha⟩ := V.1 i j w hw
    exact ⟨y - G.h i j a, by rw [map_sub, G.vh, ha, hw', sub_self],
      by rw [map_sub, G.hh, sub_zero, hy]⟩

-- The degree bound for an obstruction given vertical exactness, truncation and the row bound.
private theorem bound {n b q : ℕ} (V : G.Resolves n) (B : G.RowBound b) (H : G.Obstruction q) :
    q + 1 ≤ n + b := by
  obtain ⟨z, hz, hz', h⟩ := H
  by_contra! hq
  exact h (G.lift V B n 0 q (zero_add _) (by omega) z hz hz')

end Grid
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k E : Type u} [Field k] [AddCommGroup E] [Module k E] {ι : Type}

-- Coordinate directions with commuting derivatives and one-variable primitives.
private structure Directions (k E : Type u) [Field k] [AddCommGroup E] [Module k E] (ι : Type) where
  d : ι → E →ₗ[k] E
  integral : ι → E →ₗ[k] E
  dd : ∀ i j f, d i (d j f) = d j (d i f)
  primitive : ∀ i f, d i (integral i f) = f
  other : ∀ i j, i ≠ j → ∀ f, d i (integral j f) = integral j (d i f)

namespace Directions

variable (P : Directions k E ι)

-- The exterior derivative written recursively using the first direction.
private def diff : (n : ℕ) → Tuple ι E n → Tuple ι E (n + 1)
  | 0, f => fun t ↦ P.d (t 0) (f Fin.elim0)
  | n + 1, f => fun t ↦ P.d (t 0) (f (Fin.tail t)) - diff n (insert (t 0) f) (Fin.tail t)

private theorem ins_diff (n : ℕ) (i : ι) (f : Tuple ι E (n + 1)) :
    insert i (P.diff (n + 1) f) = P.d i ∘ f - P.diff n (insert i f) := by
  funext t
  have ht : Fin.tail (Fin.cons i t : Fin (n + 2) → ι) = t := by funext j; simp [Fin.tail]
  simp only [insert, diff, Fin.cons_zero, ht, Pi.sub_apply, Function.comp_apply]

private theorem diff_sub (n : ℕ) (f g : Tuple ι E n) :
    P.diff n (f - g) = P.diff n f - P.diff n g := by
  induction n with
  | zero => funext t; simp [diff]
  | succ n ih =>
    funext t
    change P.d (t 0) (f (Fin.tail t) - g (Fin.tail t)) -
      P.diff n (insert (t 0) f - insert (t 0) g) (Fin.tail t) = _
    rw [ih, map_sub]; simp only [diff, Pi.sub_apply]; abel

private theorem diff_zero (n : ℕ) : P.diff n 0 = 0 := by
  have h := P.diff_sub n 0 0
  rwa [sub_self, sub_self] at h

private theorem diff_neg (n : ℕ) (f : Tuple ι E n) : P.diff n (-f) = -P.diff n f := by
  simpa only [P.diff_zero, zero_sub] using P.diff_sub n 0 f

private theorem diff_smul (n : ℕ) (c : k) (f : Tuple ι E n) :
    P.diff n (c • f) = c • P.diff n f := by
  induction n with
  | zero => funext t; simp [diff]
  | succ n ih =>
    funext t
    change P.d (t 0) (c • f (Fin.tail t)) - P.diff n (c • insert (t 0) f) (Fin.tail t) = _
    rw [ih, map_smul]; simp only [diff, Pi.smul_apply, smul_sub]

-- The differential, as a linear map on tuples.
private def derivative (n : ℕ) : Tuple ι E n →ₗ[k] Tuple ι E (n + 1) where
  toFun := P.diff n
  map_add' f g := private_decl% (by
    simpa only [P.diff_neg, sub_neg_eq_add] using P.diff_sub n f (-g))
  map_smul' := private_decl% P.diff_smul n

private theorem diff_d (i : ι) (n : ℕ) (f : Tuple ι E n) :
    P.diff n (P.d i ∘ f) = P.d i ∘ P.diff n f := by
  induction n with
  | zero => funext t; exact P.dd _ _ _
  | succ n ih =>
    funext t
    change P.d (t 0) (P.d i (f (Fin.tail t))) -
      P.diff n (P.d i ∘ insert (t 0) f) (Fin.tail t) = _
    rw [ih, P.dd]; simp only [Function.comp_apply, diff, map_sub]

-- Commutation of the directions makes the square of the exterior differential vanish.
private theorem square (n : ℕ) (f : Tuple ι E n) : P.diff (n + 1) (P.diff n f) = 0 := by
  induction n with
  | zero =>
    funext t
    change P.d (t 0) (P.d (Fin.tail t 0) (f Fin.elim0)) -
      P.d (Fin.tail t 0) (P.d (t 0) (f Fin.elim0)) = 0
    rw [P.dd, sub_self]
  | succ n ih =>
    funext t
    change P.d (t 0) (P.diff (n + 1) f (Fin.tail t)) -
      P.diff (n + 1) (insert (t 0) (P.diff (n + 1) f)) (Fin.tail t) = 0
    rw [P.ins_diff, P.diff_sub, P.diff_d, ih, sub_zero, Function.comp_apply, sub_self]

private theorem ins_sub {n : ℕ} (i : ι) (f g : Tuple ι E (n + 1)) :
    insert i (f - g) = insert i f - insert i g := rfl

private theorem ins_comp {n : ℕ} (i : ι) (L : E →ₗ[k] E) (f : Tuple ι E (n + 1)) :
    insert i (L ∘ f) = L ∘ insert i f := rfl

-- The exterior derivative preserves alternation.
private theorem alt_diff {n : ℕ} {f : Tuple ι E n} (h : Alt n f) : Alt (n + 1) (P.diff n f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [P.ins_diff]; exact (alt_map h (fun _ ↦ P.d x)).sub (ih (h.ins x))
    · rw [P.ins_diff, ins_sub, ins_comp]
      cases n with
      | zero =>
        funext t
        have ht : t = Fin.elim0 := Subsingleton.elim _ _
        rw [ht]; simp [insert, diff]
      | succ n => rw [P.ins_diff, h.2.1, P.diff_zero, sub_zero, sub_self]
    · rw [P.ins_diff, P.ins_diff, ins_sub, ins_sub, ins_comp, ins_comp]
      cases n with
      | zero =>
        funext t
        have ht : t = Fin.elim0 := Subsingleton.elim _ _
        rw [ht]; simp [insert, diff]
      | succ n => rw [P.ins_diff, P.ins_diff, h.2.2 x y, P.diff_neg]; abel

private theorem ins_closed {n : ℕ} (i : ι) {f : Tuple ι E (n + 1)} (h : P.diff (n + 1) f = 0) :
    P.d i ∘ f = P.diff n (insert i f) := by
  apply sub_eq_zero.mp
  rw [← P.ins_diff, h]; rfl

private theorem ins_primitive {n : ℕ} (i : ι) {f : Tuple ι E (n + 1)} (h : Alt (n + 1) f) :
    insert i (P.diff n (P.integral i ∘ insert i f)) = insert i f := by
  cases n with
  | zero =>
    funext t
    have ht : t = Fin.elim0 := Subsingleton.elim _ _
    rw [ht]; exact P.primitive _ _
  | succ n =>
    rw [P.ins_diff, ins_comp, h.2.1, show P.integral i ∘ (0 : Tuple ι E n) = 0 from
      funext fun _ ↦ map_zero _, P.diff_zero, sub_zero]
    exact funext fun _ ↦ P.primitive _ _

private theorem ins_other {n : ℕ} {i j : ι} (hne : j ≠ i) {f : Tuple ι E (n + 1)}
    (ha : Alt (n + 1) f) (h : P.diff (n + 1) f = 0) (hj : insert j f = 0) :
    insert j (P.diff n (P.integral i ∘ insert i f)) = 0 := by
  have hd : P.d j ∘ f = 0 := by rw [P.ins_closed j h, hj, P.diff_zero]
  have ht : P.d j ∘ (P.integral i ∘ insert i f) = 0 := by
    funext a
    exact (P.other _ _ hne _).trans ((congrArg (P.integral i)
      (congrFun hd (Fin.cons i a))).trans (map_zero _))
  cases n with
  | zero => funext t; exact congrFun ht Fin.elim0
  | succ n =>
    rw [P.ins_diff, ht, ins_comp, ha.2.2 j i, hj,
      show insert i (0 : Tuple ι E (n + 1)) = 0 from rfl,
      neg_zero, show P.integral i ∘ (0 : Tuple ι E n) = 0 from funext fun _ ↦ map_zero _,
      P.diff_zero, sub_self]

-- Primitives for closed alternating cochains in positive degree with finitely many directions and
-- the integration operators in `Directions`.
private theorem poincare [Finite ι] {n : ℕ} (f : Tuple ι E (n + 1)) (ha : Alt (n + 1) f)
    (h : P.diff (n + 1) f = 0) : ∃ g : Tuple ι E n, Alt n g ∧ P.diff n g = f := by
  classical
  let := Fintype.ofFinite ι
  have step (s : Finset ι) : ∃ g : Tuple ι E n, Alt n g ∧
      ∀ i ∈ s, insert i (f - P.diff n g) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, alt_zero _, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg, hz⟩ := ih
      let u := f - P.diff n g
      have hu : Alt (n + 1) u := ha.sub (P.alt_diff hg)
      have hd : P.diff (n + 1) u = 0 := by
        rw [show u = _ from rfl, P.diff_sub, h, P.square, sub_self]
      let t := P.integral i ∘ insert i u
      have ht : Alt n t := alt_map (hu.ins i) (fun _ ↦ P.integral i)
      refine ⟨g + t, alt_add hg ht, fun j hj ↦ ?_⟩
      change insert j (f - P.derivative n (g + t)) = 0
      rw [map_add, ←sub_sub, ins_sub]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact sub_eq_zero.mpr (P.ins_primitive _ hu).symm
      · exact sub_eq_zero.mpr ((hz j hj).trans
          (P.ins_other (i := i) (by rintro rfl; contradiction) hu hd (hz j hj)).symm)
  obtain ⟨g, hg, he⟩ := step Finset.univ
  refine ⟨g, hg, (sub_eq_zero.mp ?_).symm⟩
  funext a
  have e : (Fin.cons (a 0) (Fin.tail a) : Fin (n + 1) → ι) = a := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
  exact (congrArg (f - P.diff n g) e.symm).trans (congrFun (he (a 0) (Finset.mem_univ _)) _)

end Directions
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
open MvPolynomial Finsupp
variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {ι : Type}

-- Coordinate primitive on polynomials over an algebra over a characteristic-zero field.
private def integrate (k R : Type u) [Field k] [CommRing R] [Algebra k R] (i : ι) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (basisMonomials ι R).constr R fun a ↦ monomial (a + single i 1)
    (algebraMap k R ((a i : k) + 1)⁻¹)

omit [CharZero k] in
private theorem integrate_monomial (i : ι) (a : ι →₀ ℕ) (r : R) :
    integrate k R i (monomial a r) =
      monomial (a + single i 1) (r * algebraMap k R ((a i : k) + 1)⁻¹) := by
  have he : monomial a r = r • basisMonomials ι R a := by
    simp [coe_basisMonomials, smul_monomial]
  rw [he, map_smul, integrate, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

private theorem primitive (i : ι) (p : MvPolynomial ι R) :
    pderiv i (integrate k R i p) = p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial a r =>
    rw [integrate_monomial, pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply,
      Finsupp.single_eq_same, mul_assoc]
    have h : (a i : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a i)
    rw [show ((a i + 1 : ℕ) : R) = algebraMap k R ((a i : k) + 1) by simp,
      ← map_mul, inv_mul_cancel₀ h, map_one, mul_one]

omit [CharZero k] in
private theorem commute_other (i j : ι) (h : i ≠ j) (p : MvPolynomial ι R) :
    pderiv i (integrate k R j p) = integrate k R j (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial a r =>
    have hd : a + single j 1 - single i 1 = a - single i 1 + single j 1 := by
      ext l; by_cases he : i = l
      · subst l; simp [Ne.symm h]
      · simp [he]
    rw [integrate_monomial, pderiv_monomial, pderiv_monomial, integrate_monomial, hd,
      Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne (Ne.symm h), tsub_zero, mul_right_comm]

-- Commuting partial derivatives and polynomial primitives over any algebra over a field of
-- characteristic zero.
private def polynomialDirections (k R : Type u) [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (ι : Type) : Directions k (MvPolynomial ι R) ι where
  d i := (pderiv i).toLinearMap.restrictScalars k
  integral i := (integrate k R i).restrictScalars k
  dd i j p := pderiv_comm i j p
  primitive := private_decl% (primitive (k := k) (R := R) (ι := ι))
  other := private_decl% (commute_other (k := k) (R := R) (ι := ι))

-- Constancy criterion by partial derivatives over an algebra over a characteristic-zero field.
private theorem constant_of_derivatives (k : Type u) [Field k] [CharZero k] [Algebra k R]
    (p : MvPolynomial ι R) (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext a
  rw [coeff_C]
  by_cases ha : a = 0
  · subst a; simp
  rw [ite_eq_right (Ne.symm ha)]
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h; exact ha (Finsupp.ext h)
  have hl : single i 1 ≤ a := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  let b := a - single i 1
  have he := coeff_pderiv (i := i) p b
  rw [h i, show b + single i 1 = a from tsub_add_cancel_of_le hl] at he
  have hu : IsUnit ((b i : R) + 1) := by
    have ht : (b i : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b i)
    simpa using ht.isUnit.map (algebraMap k R)
  exact (hu.mul_left_eq_zero.mp (by simpa using he.symm))

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k F : Type u} [Field k] [AddCommGroup F] [Module k F] {ι : Type}

-- A resolution on the nonempty tuples of an affine cover. All coefficient spaces of a fixed
-- degree lie in the same vector space, so restriction is inclusion.
private structure Resolution (A : Set ι → Submodule k F) (r : ℕ) where
  E : ℕ → Type u
  [add : ∀ i, AddCommGroup (E i)]
  [scalar : ∀ i, Module k (E i)]
  B : ∀ i, Set ι → Submodule k (E i)
  mono : ∀ i, Monotone (B i)
  d : ∀ i, E i →ₗ[k] E (i + 1)
  j : F →ₗ[k] E 0
  hin : Function.Injective j
  j_mem : ∀ s, s.Nonempty → ∀ x ∈ A s, j x ∈ B 0 s
  d_mem : ∀ i s, s.Nonempty → ∀ x ∈ B i s, d i x ∈ B (i + 1) s
  aug : ∀ x, d 0 (j x) = 0
  dd : ∀ i x, d (i + 1) (d i x) = 0
  stop : ∀ s, s.Nonempty → ∀ x ∈ B r s, d r x = 0
  ker : ∀ s, s.Nonempty → ∀ x ∈ B 0 s, d 0 x = 0 → ∃ y ∈ A s, j y = x
  exact : ∀ i s, s.Nonempty → ∀ x ∈ B (i + 1) s, d (i + 1) x = 0 → ∃ y ∈ B i s, d i y = x

attribute [instance] Resolution.add Resolution.scalar

namespace Resolution

variable {A : Set ι → Submodule k F} {r : ℕ} (P : Resolution A r)

-- Differential on alternating tuples of sections, taken on each intersection.
private def vertical (i n : ℕ) :
    sections ι (P.B i) (n + 1) →ₗ[k] sections ι (P.B (i + 1)) (n + 1) where
  toFun z := ⟨P.d i ∘ z.val, alt_map z.property.1 (fun _ ↦ P.d i),
    fun t ↦ P.d_mem i _ (Set.range_nonempty _) _ (z.property.2 t)⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

-- The double complex of a resolution on this cover.
private def grid : Grid where
  V i n := sections ι (P.B i) (n + 1)
  v i n := (P.vertical i n).toAddMonoidHom
  h i n := (differential _ (P.mono i) (n + 1)).toAddMonoidHom
  vv i _ _ := Subtype.ext (funext fun _ ↦ P.dd i _)
  hh _ _ _ := Subtype.ext (Cover.square _ _)
  vh i n z := Subtype.ext (natural (P.d i).toAddMonoidHom (n + 1) z.val).symm

private theorem resolves : P.grid.Resolves r := by
  constructor
  · intro i n z hz
    change sections ι (P.B (i + 1)) (n + 1) at z
    have hh (t) : P.d (i + 1) (z.val t) = 0 := congrFun (congrArg Subtype.val hz) t
    obtain ⟨x, hx, hx'⟩ := lift_sections (P.B i) (P.d i) z.val z.property.1
      (fun t ↦ P.exact i _ (Set.range_nonempty _) _ (z.property.2 t) (hh t))
    exact ⟨⟨x, hx⟩, Subtype.ext (funext hx')⟩
  · intro n z
    exact Subtype.ext (funext fun t ↦ P.stop _ (Set.range_nonempty _) _ (z.property.2 t))

private theorem row_bound {b : ℕ} (hb : ∀ i n, b < n → ExactAt (P.B i) n) :
    P.grid.RowBound b := by
  intro i n hn z hz
  obtain ⟨x, hx, hx'⟩ := hb i (n + 1) (by omega) z.val z.property (congrArg Subtype.val hz)
  exact ⟨⟨x, hx⟩, Subtype.ext hx'⟩

private theorem obstruction {n : ℕ} (h : ¬ ExactAt A (n + 1)) : P.grid.Obstruction n := by
  unfold ExactAt at h
  push Not at h
  obtain ⟨z, hz, he, hn⟩ := h
  have hz' : P.j ∘ z ∈ sections ι (P.B 0) (n + 2) :=
    ⟨alt_map hz.1 (fun _ ↦ P.j), fun t ↦ P.j_mem _ (Set.range_nonempty _) _ (hz.2 t)⟩
  refine ⟨⟨_, hz'⟩, Subtype.ext (funext fun _ ↦ P.aug _), Subtype.ext ?_, ?_⟩
  · exact (natural P.j.toAddMonoidHom _ z).trans (by rw [he]; exact funext fun _ ↦ map_zero _)
  · rintro ⟨x, hx, hx'⟩
    have hh (t) : P.d 0 (x.val t) = 0 := congrFun (congrArg Subtype.val hx) t
    obtain ⟨y, hy, hy'⟩ := lift_sections A P.j x.val x.property.1
      (fun t ↦ P.ker _ (Set.range_nonempty _) _ (x.property.2 t) (hh t))
    apply hn y hy
    have ht := natural P.j.toAddMonoidHom _ y
    rw [show P.j.toAddMonoidHom ∘ y = x.val from funext hy'] at ht
    have hh' : del (n + 1) x.val = P.j ∘ z := congrArg Subtype.val hx'
    rw [hh'] at ht
    exact funext fun t ↦ P.hin (congrFun ht.symm t)

-- Transfer of the row bound through a length-`r` resolution on nonempty tuples.
private theorem dimension_shift {b : ℕ} (hb : ∀ i n, b < n → ExactAt (P.B i) n) (n : ℕ)
    (hn : r + b < n) : ExactAt A n := by
  obtain _ | n := n
  · omega
  by_contra h
  exact hn.not_ge (P.grid.bound P.resolves (P.row_bound hb) (P.obstruction h))

end Resolution
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
variable {k R S T : Type u} [Field k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T] {ι : Type} [Fintype ι]

open MvPolynomial

-- A map of polynomial algebras equipped with its constant Jacobian in the fibre variables.
public structure Change (k : Type u) [Field k] (ι : Type) [Fintype ι] (R S : Type u)
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] where
  base : R →ₐ[k] S
  f : MvPolynomial ι R →ₐ[k] MvPolynomial ι S
  constants : ∀ a, f (C a) = C (base a)
  J : ι → ι → S
  chain : ∀ i p, pderiv i (f p) = ∑ j, J i j • f (pderiv j p)

namespace Change

variable (P : Change k ι R S) (Q : Change k ι S T)

-- Identity coordinate change.
@[expose]
public def identity (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (R : Type u)
    [CommRing R] [Algebra k R] : Change k ι R R where
  base := AlgHom.id _ _
  f := AlgHom.id _ _
  constants _ := rfl
  J i j := if i = j then 1 else 0
  chain i p := by simp [ite_smul]

-- Uniqueness of the fibre Jacobian for the specified substitution.
@[ext] public theorem ext {P Q : Change k ι R S} (h : P.f = Q.f) : P = Q := by
  classical
  have he (P : Change k ι R S) (i j : ι) : pderiv i (P.f (X j)) = C (P.J i j) := by
    rw [P.chain]
    simp [pderiv_X, Pi.single_apply, apply_ite, Algebra.smul_def]
  have hh : P.J = Q.J := by
    funext i j; apply C_injective; rw [← he, ← he, h]
  have hb : P.base = Q.base := by
    ext a; apply C_injective (σ := ι); rw [← P.constants, ← Q.constants, h]
  cases P; cases Q; congr

private theorem map_scalar (a : R) (p : MvPolynomial ι R) : P.f (a • p) = P.base a • P.f p := by
  rw [← C_mul', map_mul, P.constants, C_mul']

-- Composition of coordinate substitutions.
@[expose]
public def thenMap : Change k ι R T where
  base := Q.base.comp P.base
  f := Q.f.comp P.f
  constants a := by rw [AlgHom.comp_apply, P.constants, Q.constants]; rfl
  J i l := ∑ j, Q.J i j * Q.base (P.J j l)
  chain i p := by
    rw [AlgHom.comp_apply, Q.chain]
    simp only [P.chain, map_sum, Finset.smul_sum, Q.map_scalar, Finset.sum_smul,
      AlgHom.comp_apply, mul_smul]
    exact Finset.sum_comm

-- Pullback of tuples of coefficients of polynomial forms.
@[expose]
public def pull : (n : ℕ) → Tuple ι (MvPolynomial ι R) n → Tuple ι (MvPolynomial ι S) n
  | 0, f => fun _ ↦ P.f (f Fin.elim0)
  | n + 1, f => fun t ↦ ∑ j, P.J (t 0) j • pull n (insert j f) (Fin.tail t)

-- Inserting an output direction expands against the corresponding row of the Jacobian.
private theorem insert_pull (n : ℕ) (i : ι) (f : Tuple ι (MvPolynomial ι R) (n + 1)) :
    insert i (P.pull (n + 1) f) = ∑ j, P.J i j • P.pull n (insert j f) := by
  funext t
  have he : Fin.tail (Fin.cons i t : Fin (n + 1) → ι) = t := by funext a; simp [Fin.tail]
  simp only [insert, pull, Fin.cons_zero, he, Finset.sum_apply, Pi.smul_apply]

omit [Fintype ι] in
private theorem by_insert {n : ℕ} {E : Type u} (f g : Tuple ι E (n + 1))
    (h : ∀ i, insert i f = insert i g) : f = g := by
  funext a
  have e : (Fin.cons (a 0) (Fin.tail a) : Fin (n + 1) → ι) = a := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
  exact (congrArg f e.symm).trans ((congrFun (h (a 0)) (Fin.tail a)).trans (congrArg g e))

private theorem pull_add (n : ℕ) (f g : Tuple ι (MvPolynomial ι R) n) :
    P.pull n (f + g) = P.pull n f + P.pull n g := by
  induction n with
  | zero => funext t; simp [pull]
  | succ n ih =>
    apply by_insert
    intro i
    change insert i (P.pull (n + 1) (f + g)) =
      insert i (P.pull (n + 1) f) + insert i (P.pull (n + 1) g)
    rw [P.insert_pull, P.insert_pull, P.insert_pull, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    change P.J i j • P.pull n (insert j f + insert j g) = _
    rw [ih, smul_add]

private theorem pull_smul (n : ℕ) (a : k) (f : Tuple ι (MvPolynomial ι R) n) :
    P.pull n (a • f) = a • P.pull n f := by
  induction n with
  | zero => funext t; simp [pull]
  | succ n ih =>
    apply by_insert
    intro i
    change insert i (P.pull (n + 1) (a • f)) = a • insert i (P.pull (n + 1) f)
    rw [P.insert_pull, P.insert_pull, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    change P.J i j • P.pull n (a • insert j f) = _
    rw [ih, smul_comm]

-- Pullback, as a linear map over the base field.
@[expose]
public def linear (n : ℕ) : Tuple ι (MvPolynomial ι R) n →ₗ[k] Tuple ι (MvPolynomial ι S) n where
  toFun := P.pull n
  map_add' := private_decl% (P.pull_add n)
  map_smul' := private_decl% (P.pull_smul n)

omit [Fintype ι] in
private theorem insert_sum {ι' : Type} [Fintype ι'] {n : ℕ}
    (f : ι' → Tuple ι (MvPolynomial ι S) (n + 1)) (i : ι) :
    insert i (∑ j, f j) = ∑ j, insert i (f j) := by
  funext t; simp only [insert, Finset.sum_apply]

private theorem twice {n : ℕ} (x y : ι) (f : Tuple ι (MvPolynomial ι R) (n + 2)) :
    insert x (insert y (P.pull (n + 2) f)) =
      ∑ i, ∑ j, P.J y i • P.J x j • P.pull n (insert j (insert i f)) := by
  rw [P.insert_pull, insert_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  change P.J y i • insert x (P.pull (n + 1) (insert i f)) = _
  rw [P.insert_pull, Finset.smul_sum]

private theorem swap {n : ℕ} (x y : ι) {f : Tuple ι (MvPolynomial ι R) (n + 2)}
    (h : Alt (n + 2) f) :
    insert x (insert y (P.pull (n + 2) f)) = -insert y (insert x (P.pull (n + 2) f)) := by
  rw [P.twice, P.twice, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [h.2.2 j i, show P.pull n (-insert i (insert j f)) = -P.pull n (insert i (insert j f))
    from (P.linear n).map_neg _, smul_neg, smul_neg, smul_comm]

-- Pullback preserves the alternating condition, in characteristic zero.
public theorem alternating [CharZero k] {n : ℕ} {f : Tuple ι (MvPolynomial ι R) n} (h : Alt n f) :
    Alt n (P.pull n f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n + 2 =>
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ P.swap i j h⟩
      · rw [P.insert_pull]
        let T := sections ι (fun _ ↦ (⊤ : Submodule k (MvPolynomial ι S))) (n + 1)
        have he : (∑ j, P.J i j • P.pull (n + 1) (insert j f)) ∈ T := by
          apply T.sum_mem
          intro j _
          refine ⟨?_, fun _ ↦ trivial⟩
          have h' := ih (n + 1) (by omega) (h.ins j)
          change Alt (n + 1) (fun a ↦ P.J i j • P.pull (n + 1) (insert j f) a)
          simp only [Algebra.smul_def]
          exact alt_map h' (fun _ ↦ LinearMap.mulLeft k (algebraMap S (MvPolynomial ι S) (P.J i j)))
        exact he.1
      · let x := insert i (insert i (P.pull (n + 2) f))
        have he : (2 : k) • x = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero]; exact P.swap i i h
        exact (smul_eq_zero.mp he).resolve_left (by norm_num)

private theorem pull_sum {J : Type} [Fintype J] (n : ℕ) (f : J → Tuple ι (MvPolynomial ι R) n) :
    P.pull n (∑ i, f i) = ∑ i, P.pull n (f i) := map_sum (P.linear n) f _

-- Polynomial functions are pulled back as scalars multiplying a form.
public theorem pull_mul (n : ℕ) (a : MvPolynomial ι R) (f : Tuple ι (MvPolynomial ι R) n) :
    P.pull n (a • f) = P.f a • P.pull n f := by
  induction n with
  | zero => funext t; simp [pull]
  | succ n ih =>
    apply by_insert; intro i
    change insert i (P.pull (n + 1) (a • f)) = P.f a • insert i (P.pull (n + 1) f)
    rw [P.insert_pull, P.insert_pull, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change P.J i j • P.pull n (a • insert j f) = _
    rw [ih, smul_comm]

private theorem pull_base (n : ℕ) (a : R) (f : Tuple ι (MvPolynomial ι R) n) :
    P.pull n (a • f) = P.base a • P.pull n f := by
  have he {B : Type u} [CommRing B] (u : B) (v : Tuple ι (MvPolynomial ι B) n) :
      (C u : MvPolynomial ι B) • v = u • v := by
    funext t; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, C_mul']
  rw [← he a f, P.pull_mul, P.constants, he]

-- Composition of pullbacks is pullback by the composite.
public theorem pull_comp (n : ℕ) (f : Tuple ι (MvPolynomial ι R) n) :
    (P.thenMap Q).pull n f = Q.pull n (P.pull n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply by_insert; intro i
    rw [insert_pull, Q.insert_pull]
    simp only [P.insert_pull, Q.pull_sum, Q.pull_base, Finset.smul_sum, ih]
    rw [Finset.sum_comm (f := fun j l ↦
      Q.J i j • Q.base (P.J j l) • Q.pull n (P.pull n (insert l f)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change (∑ j, Q.J i j * Q.base (P.J j l)) • _ = _
    rw [Finset.sum_smul]; simp only [mul_smul]

-- The identity substitution fixes forms.
public theorem pull_id [DecidableEq ι] (n : ℕ) (f : Tuple ι (MvPolynomial ι R) n) :
    (identity k ι R).pull n f = f := by
  induction n with
  | zero =>
    funext a; exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    apply by_insert; intro i
    rw [insert_pull]; simp_rw [ih]; simp [identity, ite_smul]

variable [CharZero k]

omit [Fintype ι] in
private theorem diff_base (n : ℕ) (s : S) (f : Tuple ι (MvPolynomial ι S) n) :
    (polynomialDirections k S ι).diff n (s • f) = s • (polynomialDirections k S ι).diff n f := by
  induction n with
  | zero =>
    funext a; exact (pderiv (R := S) (a 0)).map_smul s _
  | succ n ih =>
    funext a
    let D := polynomialDirections k S ι
    change pderiv (a 0) (s • f (Fin.tail a)) - D.diff n (s • insert (a 0) f) (Fin.tail a) =
      s • (pderiv (a 0) (f (Fin.tail a)) - D.diff n (insert (a 0) f) (Fin.tail a))
    unfold D; rw [ih, Derivation.map_smul, smul_sub]; rfl

omit [CharZero k] in
private theorem derive_pull (n : ℕ) (f : Tuple ι (MvPolynomial ι R) n) (i : ι) :
    (pderiv i) ∘ P.pull n f = ∑ j, P.J i j • P.pull n (pderiv j ∘ f) := by
  induction n with
  | zero =>
    funext a; rw [Finset.sum_apply]; exact P.chain i _
  | succ n ih =>
    apply by_insert
    intro l
    change pderiv i ∘ insert l (P.pull (n + 1) f) = _
    rw [P.insert_pull, insert_sum]
    have ht (m : ι) : insert l (P.J i m • P.pull (n + 1) (pderiv m ∘ f)) =
        ∑ j, P.J i m • P.J l j • P.pull n (pderiv m ∘ insert j f) := by
      change P.J i m • insert l (P.pull (n + 1) (pderiv m ∘ f)) = _
      rw [P.insert_pull, Finset.smul_sum]; rfl
    simp_rw [ht]
    funext a
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, map_sum, Derivation.map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd := congrFun (ih (insert j f)) a
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply] at hd
    rw [hd, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

-- The fibrewise differential commutes with coordinate changes, in characteristic zero.
private theorem pull_diff (n : ℕ) (f : Tuple ι (MvPolynomial ι R) n) :
    (polynomialDirections k S ι).diff n (P.pull n f) =
      P.pull (n + 1) ((polynomialDirections k R ι).diff n f) := by
  induction n with
  | zero => funext a; exact P.chain (a 0) _
  | succ n ih =>
    let D := polynomialDirections k S ι
    let D' := polynomialDirections k R ι
    have hh {B : Type u} [CommRing B] [Algebra k B] (i : ι)
        (g : Tuple ι (MvPolynomial ι B) (n + 1)) :
        insert i ((polynomialDirections k B ι).diff (n + 1) g) =
          pderiv i ∘ g - (polynomialDirections k B ι).diff n (insert i g) := by
      funext t
      have ht : Fin.tail (Fin.cons i t : Fin (n + 2) → ι) = t := by funext a; simp [Fin.tail]
      simp only [insert, Directions.diff, Fin.cons_zero, ht, Pi.sub_apply, Function.comp_apply]; rfl
    apply by_insert
    intro i
    rw [hh, P.insert_pull, P.derive_pull, P.insert_pull]
    have hsum (g : ι → Tuple ι (MvPolynomial ι S) n) :
        D.diff n (∑ i, g i) = ∑ i, D.diff n (g i) := map_sum (D.derivative n) g _
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hh, diff_base, ih, ← smul_sub]
    exact congrArg (P.J i j • ·) ((P.linear (n + 1)).map_sub (pderiv j ∘ f)
      ((polynomialDirections k R ι).diff n (insert j f))).symm

end Change
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover

universe u
open MvPolynomial
variable {k R B : Type u} [Field k] [CommRing R] [CommRing B] [Algebra k R] [Algebra k B]
  {ι : Type} {r : ℕ}

namespace Change

variable (P : Change k (Fin r) R B)

-- Injectivity on forms under the stated left inverse and polynomial injectivity hypotheses.
public theorem injective_pull (hf : Function.Injective P.f)
    (K : Fin r → Fin r → B) (hK : ∀ l j, ∑ i, K l i * P.J i j = if l = j then 1 else 0)
    (n : ℕ) : Function.Injective (P.pull n) := by
  induction n with
  | zero =>
    intro a b h
    funext t
    have ht : t = Fin.elim0 := Subsingleton.elim _ _
    rw [ht]; exact hf (congrFun h Fin.elim0)
  | succ n ih =>
    have recov (l : Fin r) (a : Tuple (Fin r) (MvPolynomial (Fin r) R) (n + 1)) :
        (∑ i, K l i • insert i (P.pull (n + 1) a)) = P.pull n (insert l a) := by
      simp only [P.insert_pull, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, hK]
      simp [ite_smul]
    intro a b h
    funext t
    have hh : insert (t 0) a = insert (t 0) b := ih (by rw [← recov, ← recov, h])
    have he : (Fin.cons (t 0) (Fin.tail t) : Fin (n + 1) → Fin r) = t := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
    exact (congrArg a he.symm).trans ((congrFun hh (Fin.tail t)).trans (congrArg b he))

-- The subspace of forms obtained from this polynomial chart.
@[expose]
public def forms (n : ℕ) : Submodule k (Tuple (Fin r) (MvPolynomial (Fin r) B) n) :=
  (sections (Fin r) (fun _ ↦ (⊤ : Submodule k (MvPolynomial (Fin r) R))) n).map (P.linear n)

-- Membership in the image is witnessed by an alternating preimage.
public theorem mem_forms {n : ℕ} {z : Tuple (Fin r) (MvPolynomial (Fin r) B) n} :
    z ∈ P.forms n ↔ ∃ f, Alt n f ∧ P.pull n f = z := by
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf.1, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, ⟨hf, fun _ ↦ trivial⟩, rfl⟩

variable [CharZero k]

-- Polynomial chart transitions preserve forms, in characteristic zero.
public theorem forms_le {S : Type u} [CommRing S] [Algebra k S] (Q : Change k (Fin r) S B)
    (L : Change k (Fin r) R S) (he : L.thenMap Q = P) (n : ℕ) : P.forms n ≤ Q.forms n := by
  intro z hz
  obtain ⟨f, hf, rfl⟩ := (P.mem_forms).mp hz
  exact Q.mem_forms.mpr ⟨_, L.alternating hf, by rw [← he, L.pull_comp]⟩

-- Exterior differentiation preserves forms from a given chart, in characteristic zero.
private theorem diff_mem {n : ℕ} {z : Tuple (Fin r) (MvPolynomial (Fin r) B) n}
    (h : z ∈ P.forms n) : (polynomialDirections k B (Fin r)).diff n z ∈ P.forms (n + 1) := by
  obtain ⟨f, hf, rfl⟩ := P.mem_forms.mp h
  exact P.mem_forms.mpr ⟨_, (polynomialDirections k R (Fin r)).alt_diff hf, (P.pull_diff n f).symm⟩

-- A primitive for a closed form of positive degree in a chart with injective pullback, in
-- characteristic zero.
private theorem primitive (hin : ∀ n, Function.Injective (P.pull n)) (n : ℕ)
    (z : Tuple (Fin r) (MvPolynomial (Fin r) B) (n + 1)) (h : z ∈ P.forms (n + 1))
    (hz : (polynomialDirections k B (Fin r)).diff (n + 1) z = 0) :
    ∃ w ∈ P.forms n, (polynomialDirections k B (Fin r)).diff n w = z := by
  obtain ⟨f, hf, rfl⟩ := P.mem_forms.mp h
  rw [P.pull_diff] at hz
  have hd : (polynomialDirections k R (Fin r)).diff (n + 1) f = 0 :=
    hin _ (hz.trans (P.linear _).map_zero.symm)
  obtain ⟨g, hg, hg'⟩ := (polynomialDirections k R (Fin r)).poincare _ hf hd
  exact ⟨_, P.mem_forms.mpr ⟨g, hg, rfl⟩, by rw [P.pull_diff, hg']⟩

-- Descent of a closed zero-form in a chart with injective pullback, in characteristic zero.
private theorem closed_zero (hin : ∀ n, Function.Injective (P.pull n))
    (z : Tuple (Fin r) (MvPolynomial (Fin r) B) 0) (h : z ∈ P.forms 0)
    (hz : (polynomialDirections k B (Fin r)).diff 0 z = 0) :
    ∃ c : R, (fun _ ↦ C (P.base c)) = z := by
  obtain ⟨f, hf, rfl⟩ := P.mem_forms.mp h
  rw [P.pull_diff] at hz
  have hd : (polynomialDirections k R (Fin r)).diff 0 f = 0 :=
    hin _ (hz.trans (P.linear _).map_zero.symm)
  have he := constant_of_derivatives k (f Fin.elim0) (fun i ↦ congrFun hd (fun _ ↦ i))
  refine ⟨(f Fin.elim0).coeff 0, funext fun _ ↦ ?_⟩
  change _ = P.f (f Fin.elim0)
  exact (P.constants _).symm.trans (congrArg P.f he.symm)

end Change

-- Local coordinate maps on an affine-space bundle with injective action on forms and regular
-- affine changes of coordinates on smaller intersections.
public structure AffineBundle (A : Set ι → Subalgebra k B) (r : ℕ) where
  chart : ∀ s, Change k (Fin r) (A s) B
  base : ∀ s, (chart s).base = (A s).val
  faithful : ∀ s, s.Nonempty → ∀ n, Function.Injective ((chart s).pull n)
  transition : ∀ s t, s.Nonempty → s ⊆ t → ∃ L : Change k (Fin r) (A s) (A t),
    L.thenMap (chart t) = chart s

namespace AffineBundle

variable [CharZero k] {A : Set ι → Subalgebra k B} (P : AffineBundle A r)

-- The coefficient system of relative polynomial forms, using a zero space on the empty tuple
-- since only the non-augmented complex is used for the rows.
@[expose]
public def forms (n : ℕ) (s : Set ι) : Submodule k (Tuple (Fin r) (MvPolynomial (Fin r) B) n) := by
  classical
  exact if s.Nonempty then (P.chart s).forms n else ⊥

-- The fibrewise polynomial de Rham resolution in characteristic zero.
private def resolution : Resolution (fun s ↦ (A s).toSubmodule) r where
  E i := Tuple (Fin r) (MvPolynomial (Fin r) B) i
  B := P.forms
  mono i := by
    intro s t h
    by_cases hs : s.Nonempty
    · obtain ⟨L, hL⟩ := P.transition s t hs h
      simpa only [forms, hs, hs.mono h, ↓reduceIte] using (P.chart s).forms_le (P.chart t) L hL i
    · simp [forms, hs]
  d := (polynomialDirections k B (Fin r)).derivative
  j := { toFun := fun x _ ↦ C x
         map_add' := fun x y ↦ funext fun _ ↦ map_add C x y
         map_smul' := fun a x ↦ funext fun _ ↦ by simp [Algebra.smul_def] }
  hin x y h := by
    apply C_injective (σ := Fin r)
    exact congrFun h Fin.elim0
  j_mem s hs x hx := by
    simp only [forms, hs, ↓reduceIte]
    apply (P.chart s).mem_forms.mpr
    refine ⟨fun _ ↦ C (⟨x, hx⟩ : A s), by trivial, ?_⟩
    funext t
    change (P.chart s).f (C (⟨x, hx⟩ : A s)) = C x
    rw [(P.chart s).constants, P.base]; rfl
  d_mem i s hs x hx := by
    simp only [forms, hs, ↓reduceIte] at hx ⊢
    exact (P.chart s).diff_mem hx
  aug _ := funext fun _ ↦ pderiv_C
  dd i x := (polynomialDirections k B (Fin r)).square i x
  stop s hs x hx := by
    simp only [forms, hs, ↓reduceIte] at hx
    obtain ⟨f, hf, rfl⟩ := (P.chart s).mem_forms.mp hx
    exact ((polynomialDirections k B (Fin r)).alt_diff ((P.chart s).alternating hf)).too_long
      (by simp)
  ker s hs x hx hd := by
    simp only [forms, hs, ↓reduceIte] at hx
    obtain ⟨c, hc⟩ := (P.chart s).closed_zero (P.faithful s hs) x hx hd
    rw [P.base] at hc
    exact ⟨_, c.property, hc⟩
  exact i s hs x hx hd := by
    simp only [forms, hs, ↓reduceIte] at hx ⊢
    exact (P.chart s).primitive (P.faithful s hs) i x hx hd

-- Shift from the row bound `r` to the base bound `2r` for the affine bundle in characteristic
-- zero.
public theorem shift (h : ∀ i n, r < n → ExactAt (P.forms i) n) (n : ℕ) (hn : 2 * r < n) :
    ExactAt (fun s ↦ (A s).toSubmodule) n :=
  P.resolution.dimension_shift (b := r) h n (by omega)

end AffineBundle
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal.Cover
