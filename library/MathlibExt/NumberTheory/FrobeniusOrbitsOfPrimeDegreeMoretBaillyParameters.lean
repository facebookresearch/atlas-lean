/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Frobenius on the coordinate orbits of a projective line
-/
namespace MoretBaillyOrbits
open Finset Function Polynomial
private abbrev J :=
  Fin 4

private abbrev Mat :=
  J × J × J × J

private def add4 : J → J → J :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

private def mul4 : J → J → J :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]]

private def det4 (m : Mat) : J :=
  add4 (mul4 m.1 m.2.2.2) (mul4 m.2.1 m.2.2.1)

private def grp : Finset Mat :=
  univ.filter fun m => det4 m = 1

private def id4 : Mat :=
  (1, 0, 0, 1)

private def inv (m : Mat) : Mat :=
  (m.2.2.2, m.2.1, m.2.2.1, m.1)

private def comp (m n : Mat) : Mat :=
  (add4 (mul4 m.1 n.1) (mul4 m.2.1 n.2.2.1), add4 (mul4 m.1 n.2.1) (mul4 m.2.1 n.2.2.2),
    add4 (mul4 m.2.2.1 n.1) (mul4 m.2.2.2 n.2.2.1),
    add4 (mul4 m.2.2.1 n.2.1) (mul4 m.2.2.2 n.2.2.2))

private def pow4 (m : Mat) : ℕ → Mat
  | 0 => id4
  | n + 1 => comp m (pow4 m n)

private def ord (m : Mat) : ℕ :=
  if m = id4 then 1 else if pow4 m 2 = id4 then 2 else if pow4 m 3 = id4 then 3 else 5

private def countBase (m : Mat) : ℕ :=
  (univ.filter fun x : J =>
      mul4 x (add4 (mul4 m.2.2.1 x) m.2.2.2) = add4 (mul4 m.1 x) m.2.1).card

private def deg (m : Mat) : ℕ :=
  if m.2.2.1 = 0 then 4 else 5

private lemma data0 :
    grp.card = 60 ∧
      id4 ∈ grp ∧
        (∀ m ∈ grp,
          inv m ∈ grp ∧
            comp (inv m) m = id4 ∧
              comp m (inv m) = id4 ∧
                pow4 m (ord m) = id4 ∧ (ord m = 1 ∨ ord m = 2 ∨ ord m = 3 ∨ ord m = 5)) :=
  by decide +kernel

private lemma data1 :
    ∀ m ∈ grp, ∀ n ∈ grp, comp m n ∈ grp ∧ (comp (inv n) m = id4 ↔ n = m) := by
  decide +kernel

private lemma scalar : ∀ m ∈ grp, m.2.2.1 = 0 → m.2.1 = 0 → m.2.2.2 = m.1 → m = id4 := by
  decide +kernel

private lemma census :
    (∑ m ∈ grp, if ord m = 3 then deg m - countBase m else 0) = 60 ∧
      (∑ m ∈ grp, if ord m = 5 then deg m - countBase m else 0) = 120 :=
  by decide +kernel

private def val {K : Type*} [Field K] (u : K) : J → K :=
  ![0, 1, u, u + 1]

private lemma arithmetic {K : Type*} [Field K] [CharP K 2] (u : K)
    (hu : u ^ 2 + u + 1 = 0) :
    (∀ i j, val u (add4 i j) = val u i + val u j) ∧
      (∀ i j, val u (mul4 i j) = val u i * val u j) := by
  have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2
  constructor
  · intro i j; fin_cases i <;> fin_cases j
    · change 0 = 0 + 0; ring
    · change 1 = 0 + 1; ring
    · change u = 0 + u; ring
    · change (u + 1) = 0 + (u + 1); ring
    · change 1 = 1 + 0; ring
    · change 0 = 1 + 1; linear_combination ((-1 : K) + (0 : K) * u) * ch
    · change (u + 1) = 1 + u; ring
    · change u = 1 + (u + 1); linear_combination ((-1 : K) + (0 : K) * u) * ch
    · change u = u + 0; ring
    · change (u + 1) = u + 1; ring
    · change 0 = u + u; linear_combination ((0 : K) + (-1 : K) * u) * ch
    · change 1 = u + (u + 1); linear_combination ((0 : K) + (-1 : K) * u) * ch
    · change (u + 1) = (u + 1) + 0; ring
    · change u = (u + 1) + 1; linear_combination ((-1 : K) + (0 : K) * u) * ch
    · change 1 = (u + 1) + u; linear_combination ((0 : K) + (-1 : K) * u) * ch
    · change 0 = (u + 1) + (u + 1); linear_combination ((-1 : K) + (-1 : K) * u) * ch
  · intro i j; fin_cases i <;> fin_cases j
    · change 0 = 0 * 0; ring
    · change 0 = 0 * 1; ring
    · change 0 = 0 * u; ring
    · change 0 = 0 * (u + 1); ring
    · change 0 = 1 * 0; ring
    · change 1 = 1 * 1; ring
    · change u = 1 * u; ring
    · change (u + 1) = 1 * (u + 1); ring
    · change 0 = u * 0; ring
    · change u = u * 1; ring
    · change (u + 1) = u * u
      linear_combination (-1 : K) * hu + ((1 : K) + (1 : K) * u) * ch
    · change 1 = u * (u + 1)
      linear_combination (-1 : K) * hu + ((1 : K) + (0 : K) * u) * ch
    · change 0 = (u + 1) * 0; ring
    · change (u + 1) = (u + 1) * 1; ring
    · change 1 = (u + 1) * u
      linear_combination (-1 : K) * hu + ((1 : K) + (0 : K) * u) * ch
    · change u = (u + 1) * (u + 1); linear_combination (-1 : K) * hu

private def F {K : Type*} [Field K] [CharP K 2] : K →+* K :=
  (frobenius K 2).comp (frobenius K 2)

private lemma fr {K : Type*} [Field K] [CharP K 2] (x : K) : F x = x ^ 4 := by
  change (x ^ 2) ^ 2 = x ^ 4; ring

private lemma baseField {K : Type*} [Field K] [CharP K 2] (u : K)
    (hu : u ^ 2 + u + 1 = 0) :
    Function.Injective (val u) ∧ (∀ x : K, F x = x ↔ ∃ j, val u j = x) := by
  have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have n : u ≠ 0 := by intro e; rw [e] at hu; norm_num at hu
  have o : u ≠ 1 := by
    intro e; rw [e] at hu; norm_num at hu
    exact one_ne_zero (by linear_combination hu - ch : (1 : K) = 0)
  have h : u + 1 ≠ 0 := by intro e; apply o; linear_combination e - ch
  have j : u + 1 ≠ 1 := by intro e; apply n; linear_combination e
  have k : u + 1 ≠ u := by intro e; apply one_ne_zero (α := K); linear_combination e
  constructor
  · intro a b; fin_cases a <;> fin_cases b <;> simp [val, Fin.isValue] <;> grind
  · intro x; rw [fr]
    have eq : x ^ 4 - x = x * (x - 1) * (x - u) * (x - (u + 1)) := by
      linear_combination (-x ^ 2 + x) * hu + (x ^ 3 * (u + 1) - x - x ^ 2 * u) * ch
    constructor
    · intro e; rw [e, sub_self, eq_comm] at eq
      rcases
        (by simpa [mul_eq_zero] using eq :
          ((x = 0 ∨ x - 1 = 0) ∨ x - u = 0) ∨ x - (u + 1) = 0) with
        ((a | a) | a) | a
      · exact ⟨0, a.symm⟩
      · exact ⟨1, (sub_eq_zero.mp a).symm⟩
      · exact ⟨2, (sub_eq_zero.mp a).symm⟩
      · exact ⟨3, (sub_eq_zero.mp a).symm⟩
    · rintro ⟨i, rfl⟩; apply sub_eq_zero.mp; rw [eq]
      fin_cases i <;> simp [val, Fin.isValue]

private def trans {K : Type*} [Field K] (u : K) (m : Mat) (x : K) : K :=
  (val u m.1 * x + val u m.2.1) / (val u m.2.2.1 * x + val u m.2.2.2)

private lemma detEq {K : Type*} [Field K] [CharP K 2] {u : K} (hu : u ^ 2 + u + 1 = 0)
    {m : Mat} (hm : m ∈ grp) :
    val u m.1 * val u m.2.2.2 - val u m.2.1 * val u m.2.2.1 = 1 := by
  obtain ⟨a, b⟩ := arithmetic u hu; have e := congrArg (val u) (mem_filter.mp hm).2
  change val u (add4 _ _) = 1 at e; rw [a, b, b] at e
  have ch : (2 : K) = 0 := CharP.cast_eq_zero _ 2
  linear_combination e - val u m.2.1 * val u m.2.2.1 * ch

private lemma fixval {K : Type*} [Field K] [CharP K 2] {u : K} (hu : u ^ 2 + u + 1 = 0)
    (i : J) : F (val u i) = val u i :=
  ((baseField _ hu).2 _).mpr ⟨i, rfl⟩

private lemma commute {K : Type*} [Field K] [CharP K 2] {u : K} (hu : u ^ 2 + u + 1 = 0)
    (m : Mat) (x : K) : F (trans u m x) = trans u m (F x) := by
  simp only [trans, map_div₀, map_add, map_mul, fixval hu]

private lemma denom {K : Type*} [Field K] [CharP K 2] {u : K} (hu : u ^ 2 + u + 1 = 0)
    {m : Mat} (hm : m ∈ grp) {x : K} (hx : F x ≠ x) :
    val u m.2.2.1 * x + val u m.2.2.2 ≠ 0 := by
  intro h; have e := congrArg F h; simp only [map_zero, map_add, map_mul, fixval hu] at e
  by_cases z : val u m.2.2.1 = 0
  · have q := detEq hu hm; rw [z, zero_mul, zero_add] at h; rw [z, h] at q; ring_nf at q
    exact zero_ne_one q
  · exact hx (mul_left_cancel₀ z (by linear_combination e - h))

private lemma idAct {K : Type*} [Field K] (u x : K) : trans u id4 x = x := by
  simp [trans, id4, val, Fin.isValue]

private lemma pres {K : Type*} [Field K] [CharP K 2] {u : K} (hu : u ^ 2 + u + 1 = 0)
    {m : Mat} (hm : m ∈ grp) {x : K} (hx : F x ≠ x) : F (trans u m x) ≠ trans u m x := by
  rw [commute hu]; intro q; unfold trans at q
  rw [div_eq_div_iff (denom hu hm (F.injective.ne hx)) (denom hu hm hx)] at q
  have e := detEq hu hm; apply hx; linear_combination q - (F x - x) * e

private lemma composition {K : Type*} [Field K] [CharP K 2] {u : K}
    (hu : u ^ 2 + u + 1 = 0) {m n : Mat} (hm : m ∈ grp) (hn : n ∈ grp) {x : K}
    (hx : F x ≠ x) : trans u (comp m n) x = trans u m (trans u n x) := by
  have hmn := (data1 m hm n hn).1; have v := denom hu hmn hx
  have w := denom hu hm (pres hu hn hx); have z := denom hu hn hx
  change _ / _ = _ / _; rw [div_eq_div_iff v w]; obtain ⟨pa, pm⟩ := arithmetic u hu
  simp only [comp, pa, pm, trans]; field_simp; ring

private lemma iterF {K : Type*} [Field K] [CharP K 2] (n : ℕ) (x : K) :
    (F (K := K))^[n] x = x ^ (4 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, fr, Nat.pow_succ 4 n, pow_mul]

section Action
variable {K : Type*} [Field K] [CharP K 2] {u : K}
private lemma minper {x : K} {l : ℕ} (hp : l.Prime) (hn : F x ≠ x)
    (h : IsPeriodicPt F l x) : minimalPeriod F x = l := by
  rcases (Nat.dvd_prime hp).mp h.minimalPeriod_dvd with e | e
  · exact (hn (minimalPeriod_eq_one_iff_isFixedPt.mp e)).elim
  · exact e

private lemma powMem {m : Mat} (hm : m ∈ grp) (n : ℕ) : pow4 m n ∈ grp := by
  induction n with
  | zero => exact data0.2.1
  | succ n ih => exact (data1 _ hm _ ih).1

private lemma iterComm (hu : u ^ 2 + u + 1 = 0) (m : Mat) (n : ℕ) (x : K) :
    (F (K := K))^[n] (trans u m x) = trans u m (F^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply' F n x, ih, commute hu]

private lemma periodOrd (hu : u ^ 2 + u + 1 = 0) {m : Mat} (hm : m ∈ grp) {x : K}
    (hx : F x ≠ x) (he : F x = trans u m x) : IsPeriodicPt F (ord m) x := by
  have q (n : ℕ) : F^[n] x = trans u (pow4 m n) x := by
    induction n with
    | zero => exact (idAct u x).symm
    | succ n ih =>
      rw [iterate_succ_apply, he, iterComm hu, ih, pow4,
        composition hu hm (powMem hm n) hx]
  change F^[ord m] x = x; rw [q, (data0.2.2 m hm).2.2.2.1, idAct]

private lemma orderMatches (hu : u ^ 2 + u + 1 = 0) {m : Mat} (hm : m ∈ grp) {x : K}
    (hx : F x ≠ x) (he : F x = trans u m x) {l : ℕ} (hl : l.Prime) :
    IsPeriodicPt F l x ↔ ord m = l := by
  have h := periodOrd hu hm hx he
  constructor
  · intro p; have dvd := h.minimalPeriod_dvd; rw [minper hl hx p] at dvd
    rcases (data0.2.2 m hm).2.2.2.2 with d | d | d | d
    · rw [d] at dvd; exact (hl.not_dvd_one dvd).elim
    all_goals
      rw [d] at dvd ⊢
      exact ((Nat.dvd_prime (by decide)).mp dvd).resolve_left hl.ne_one |>.symm
  · intro h'; rwa [← h']

omit [CharP K 2] in
private lemma threeRoots {a b c x y z : K} (p : a * x ^ 2 + b * x + c = 0)
    (q : a * y ^ 2 + b * y + c = 0) (r : a * z ^ 2 + b * z + c = 0) (e : x ≠ y)
    (f : x ≠ z) (h : y ≠ z) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have xy : (x - y) * (a * (x + y) + b) = 0 := by linear_combination p - q
  have xz : (x - z) * (a * (x + z) + b) = 0 := by linear_combination p - r
  have s := (mul_eq_zero.mp xy).resolve_left (sub_ne_zero.mpr e)
  have t := (mul_eq_zero.mp xz).resolve_left (sub_ne_zero.mpr f)
  have yz : a * (y - z) = 0 := by linear_combination s - t
  have ha := (mul_eq_zero.mp yz).resolve_right (sub_ne_zero.mpr h)
  rw [ha, zero_mul, zero_add] at s
  exact ⟨ha, s, by simpa only [ha, s, zero_mul, zero_add] using p⟩

private lemma free (hu : u ^ 2 + u + 1 = 0) {m : Mat} (hm : m ∈ grp) {x : K} {l : ℕ}
    (hl : l.Prime) (hodd : 2 < l) (hn : F x ≠ x) (hp : IsPeriodicPt F l x)
    (hx : trans u m x = x) : m = id4 := by
  let z := fun i : ℕ => F^[i] x
  have inj : Set.InjOn z (Set.Iio l) := by
    rw [← minper hl hn hp]
    exact iterate_injOn_Iio_minimalPeriod
  have diff {i j : ℕ} (hi : i < l) (hj : j < l) (ne : i ≠ j) : z i ≠ z j := fun h =>
    ne (inj hi hj h)
  have eq (i : ℕ) :
    val u m.2.2.1 * (z i) ^ 2 + (val u m.2.2.2 - val u m.1) * z i - val u m.2.1 = 0 := by
    have fi : F (z i) ≠ z i := by
      change F (F^[i] x) ≠ F^[i] x
      rw [← iterate_succ_apply' (⇑F) i x, iterate_succ_apply]
      exact (F.injective.iterate _).ne hn
    have j := congrArg (F^[i]) hx; rw [iterComm hu] at j
    change trans u m (z i) = z i at j; unfold trans at j
    rw [div_eq_iff (denom hu hm fi)] at j; linear_combination -j
  have eq' (i : ℕ) :
    val u m.2.2.1 * (z i) ^ 2 + (val u m.2.2.2 - val u m.1) * z i + (-val u m.2.1) = 0 :=
    by simpa only [sub_eq_add_neg] using eq i
  obtain ⟨a, b, c⟩ :=
    threeRoots (eq' 0) (eq' 1) (eq' 2) (diff (by omega) (by omega) (by decide))
      (diff (by omega) hodd (by decide)) (diff (by omega) hodd (by decide))
  have vi : Function.Injective (val u) := (baseField _ hu).1
  exact
    scalar m hm (vi (show val u m.2.2.1 = val u 0 from a))
      (vi (show val u m.2.1 = val u 0 from neg_eq_zero.mp c)) (vi (sub_eq_zero.mp b))

private lemma injOrbit (hu : u ^ 2 + u + 1 = 0) {x : K} {l : ℕ} (hl : l.Prime)
    (ho : 2 < l) (hn : F x ≠ x) (hp : IsPeriodicPt F l x) :
    Set.InjOn (fun m => trans u m x) (grp : Set Mat) := by
  intro m hm n hn' e; have hnv : inv n ∈ grp := (data0.2.2 n hn').1
  have c := congrArg (trans u (inv n)) e
  rw [← composition hu hnv hm hn, ← composition hu hnv hn' hn, (data0.2.2 n hn').2.1,
    idAct] at c
  exact (((data1 m hm n hn').2).mp (free hu (data1 _ hnv _ hm).1 hl ho hn hp c)).symm

end Action
section Roots
variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K]
private noncomputable def fieldPts (l : ℕ) : Finset K :=
  (X ^ (4 ^ l) - X : K[X]).roots.toFinset

private noncomputable def basePts (u : K) : Finset K :=
  univ.image (val u)

private noncomputable def domain (u : K) (l : ℕ) : Finset K :=
  fieldPts l \ basePts u

private lemma fieldSpec {l : ℕ} (hl : 0 < l) (x : K) :
    x ∈ fieldPts l ↔ IsPeriodicPt F l x := by
  have hn : 1 < 4 ^ l := one_lt_pow₀ (by decide) (by omega); change _ ↔ F^[l] x = x
  simp only [fieldPts, Multiset.mem_toFinset, mem_roots (X_pow_sub_X_ne_zero hn),
    IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, iterF]

private lemma baseSpec {u : K} (hu : u ^ 2 + u + 1 = 0) (x : K) :
    x ∈ basePts u ↔ F x = x := by simp [basePts, (baseField u hu).2]

private lemma domSpec {u : K} (hu : u ^ 2 + u + 1 = 0) {l : ℕ} (hl : 0 < l) (x : K) :
    x ∈ domain u l ↔ IsPeriodicPt F l x ∧ F x ≠ x := by
  rw [domain, mem_sdiff, fieldSpec hl, baseSpec hu]

private lemma domCard [IsAlgClosed K] {u : K} (hu : u ^ 2 + u + 1 = 0) {l : ℕ}
    (hl : 0 < l) : (domain u l).card = 4 ^ l - 4 := by
  have hn : 1 < 4 ^ l := one_lt_pow₀ (by decide) (by omega)
  have c : (4 : K) = 0 := by
    have eq2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    linear_combination 2 * eq2
  have hd : (X ^ (4 ^ l) - X : K[X]).derivative = -1 := by
    simp [derivative_X_pow, Nat.cast_pow, c, zero_pow (by omega : l ≠ 0)]
  have sep : (X ^ (4 ^ l) - X : K[X]).Separable := by
    rw [separable_def, hd]
    exact isCoprime_one_right.neg_right
  have f : (fieldPts (K := K) l).card = 4 ^ l := by
    rw [fieldPts, Multiset.toFinset_card_of_nodup (nodup_roots sep), ←
      (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_X hn]
  have g : (basePts u).card = 4 := by
    rw [basePts, card_image_of_injective _ (baseField _ hu).1]; rfl
  have sub : basePts u ⊆ fieldPts l := by
    intro x hx; rw [fieldSpec hl]
    have h : IsFixedPt F x := (baseSpec hu _).mp hx; exact h.isPeriodicPt l
  rw [domain, card_sdiff_of_subset sub, f, g]

private noncomputable def poly (u : K) (m : Mat) : K[X] :=
  C (val u m.2.2.1) * X ^ 5 + C (val u m.2.2.2) * X ^ 4 - C (val u m.1) * X -
    C (val u m.2.1)

private noncomputable def zeros (u : K) (m : Mat) : Finset K :=
  (poly u m).roots.toFinset

omit [DecidableEq K] in
private lemma polys {u : K} (hu : u ^ 2 + u + 1 = 0) {m : Mat} (hm : m ∈ grp) :
    (poly u m).Separable ∧ (poly u m).natDegree = deg m := by
  let a := val u m.1; let b := val u m.2.1; let c := val u m.2.2.1; let d := val u m.2.2.2
  have det : a * d - b * c = 1 := detEq hu hm
  have e2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have e4 : (4 : K) = 0 := by linear_combination 2 * e2
  have e5 : (5 : K) = 1 := by linear_combination 2 * e2
  have hd : (poly u m).derivative = C c * X ^ 4 - C a := by
    simp [poly, derivative_pow, e4, e5, a, c]
  constructor
  · refine ⟨C c, -(C c * X + C d), ?_⟩; rw [hd]
    change C c * (C c * X ^ 5 + C d * X ^ 4 - C a * X - C b) + _ = 1
    have eq := congrArg (C (R := K)) det; simp only [map_sub, map_mul, map_one] at eq
    linear_combination eq
  · by_cases z : m.2.2.1 = 0
    · have cz : c = 0 := by simp [c, z, val]
      have dz : d ≠ 0 := by intro j; rw [cz, j] at det; simp at det
      simp only [deg, z, ite_true]
      change (C c * X ^ 5 + C d * X ^ 4 - C a * X - C b).natDegree = 4
      rw [cz, C_0, zero_mul, zero_add]; compute_degree!
    · have cz : c ≠ 0 := (baseField u hu).1.ne z; rw [deg, ite_eq_right z]
      change (C c * X ^ 5 + C d * X ^ 4 - C a * X - C b).natDegree = 5; compute_degree!

private lemma zeroSpec {u : K} (hu : u ^ 2 + u + 1 = 0) {m : Mat} (hm : m ∈ grp) (x : K) :
    x ∈ zeros u m ↔
      F x * (val u m.2.2.1 * x + val u m.2.2.2) = val u m.1 * x + val u m.2.1 := by
  rw [zeros, Multiset.mem_toFinset, mem_roots (polys hu hm).1.ne_zero, IsRoot.def, fr]
  simp only [poly, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  constructor <;> intro e <;> linear_combination e

private lemma baseCount {u : K} (hu : u ^ 2 + u + 1 = 0) {m : Mat} (hm : m ∈ grp) :
    ((zeros u m) ∩ basePts u).card = countBase m := by
  obtain ⟨pa, pm⟩ := arithmetic u hu
  have vi : Function.Injective (val u) := (baseField _ hu).1
  let A : Finset J :=
    univ.filter fun x => mul4 x (add4 (mul4 m.2.2.1 x) m.2.2.2) = add4 (mul4 m.1 x) m.2.1
  have eq : zeros u m ∩ basePts u = A.image (val u) := by
    ext y; simp only [mem_inter, mem_image]; constructor
    · rintro ⟨hm', h⟩; obtain ⟨i, rfl⟩ := ((baseField _ hu).2 _).mp ((baseSpec hu _).mp h)
      refine ⟨i, mem_filter.mpr ⟨mem_univ _, vi ?_⟩, rfl⟩
      simpa only [pm, pa, fixval hu] using (zeroSpec hu hm _).mp hm'
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(zeroSpec hu hm _).mpr ?_, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
      have eq := congrArg (val u) (mem_filter.mp hi).2
      simpa only [pa, pm, fixval hu] using eq
  rw [eq, card_image_of_injective _ vi]; rfl

private lemma fixedCount [IsAlgClosed K] {u : K} (hu : u ^ 2 + u + 1 = 0) {m : Mat}
    (hm : m ∈ grp) {l : ℕ} (hl : l.Prime) :
    ((domain u l).filter (fun x => F x = trans u m x)).card =
      if ord m = l then deg m - countBase m else 0 := by
  have iff (x : K) (h : F x ≠ x) : x ∈ zeros u m ↔ F x = trans u m x := by
    rw [zeroSpec hu hm, trans, eq_div_iff (denom hu hm h)]
  by_cases d : ord m = l
  · rw [ite_eq_left d]
    have eq :
      (domain u l).filter (fun x => F x = trans u m x) =
        zeros u m \ (zeros u m ∩ basePts u) := by
      ext x; simp only [mem_filter, domSpec hu hl.pos, mem_sdiff, mem_inter, baseSpec hu]
      constructor
      · rintro ⟨⟨_, n⟩, h⟩; exact ⟨(iff x n).mpr h, fun e => n e.2⟩
      · rintro ⟨z, h⟩; have n : F x ≠ x := fun e => h ⟨z, e⟩; have e := (iff x n).mp z
        exact ⟨⟨(orderMatches hu hm n e hl).mpr d, n⟩, e⟩
    rw [eq, card_sdiff_of_subset inter_subset_left, baseCount hu hm, zeros,
      Multiset.toFinset_card_of_nodup (nodup_roots (polys hu hm).1), ←
      (IsAlgClosed.splits _).natDegree_eq_card_roots, (polys hu hm).2]
  · rw [ite_eq_right d, card_eq_zero, filter_eq_empty_iff]; intro x hx e
    have ⟨p, n⟩ := (domSpec hu hl.pos _).mp hx; exact d ((orderMatches hu hm n e hl).mp p)

end Roots
section Orbits
variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {u : K}
private def orb (u x : K) : Finset K :=
  grp.image (fun m => trans u m x)

private def shift (O : Finset K) : Finset K :=
  O.image F

omit [CharP K 2] in
private lemma own (u x : K) : x ∈ orb u x :=
  mem_image.mpr ⟨id4, data0.2.1, idAct _ _⟩

private lemma orbitEq (hu : u ^ 2 + u + 1 = 0) {x y : K} (hx : F x ≠ x)
    (hy : y ∈ orb u x) : orb u y = orb u x := by
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hy
  have subs (n : Mat) (hn : n ∈ grp) (z : K) (hz : F z ≠ z) :
    orb u (trans u n z) ⊆ orb u z := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨comp p n, (data1 _ hp _ hn).1, composition hu hp hn hz⟩
  apply Subset.antisymm (subs m hm x hx)
  have h := subs (inv m) (data0.2.2 _ hm).1 (trans u m x) (pres hu hm hx)
  rwa [← composition hu (data0.2.2 _ hm).1 hm hx, (data0.2.2 _ hm).2.1, idAct] at h

private lemma shiftOrb (hu : u ^ 2 + u + 1 = 0) (x : K) : shift (orb u x) = orb u (F x) :=
  by simp only [shift, orb, image_image, Function.comp_def, commute hu]

private lemma iterOrb (hu : u ^ 2 + u + 1 = 0) (n : ℕ) (x : K) :
    shift^[n] (orb u x) = orb u (F^[n] x) := by
  induction n with
  | zero => rfl
  | succ n h => rw [iterate_succ_apply', iterate_succ_apply' (⇑F) n x, h, shiftOrb hu]

private lemma orbSub (hu : u ^ 2 + u + 1 = 0) {l : ℕ} (hl : 0 < l) {x : K}
    (hx : x ∈ domain u l) : orb u x ⊆ domain u l := by
  obtain ⟨hp, hn⟩ := (domSpec hu hl _).mp hx; intro y hy
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hy; apply (domSpec hu hl _).mpr
  refine ⟨?_, pres hu hm hn⟩; change F^[l] (trans u m x) = _; rw [iterComm hu, hp.eq]

private lemma orbitFiber (hu : u ^ 2 + u + 1 = 0) {l : ℕ} (hl : 0 < l) {O : Finset K}
    (hO : O ∈ (domain u l).image (orb u)) :
    ((domain u l).filter fun y => orb u y = O) = O := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hO; have n := ((domSpec hu hl _).mp hx).2; ext y
  rw [mem_filter]; constructor
  · rintro ⟨_, eq⟩; exact eq ▸ own u y
  · intro h; exact ⟨orbSub hu hl hx h, orbitEq hu n h⟩

private lemma sizeOrb (hu : u ^ 2 + u + 1 = 0) {l : ℕ} (hl : l.Prime) (ho : 2 < l) {x : K}
    (hx : x ∈ domain u l) : (orb u x).card = 60 := by
  obtain ⟨p, n⟩ := (domSpec hu hl.pos _).mp hx
  exact (card_image_of_injOn (injOrbit hu hl ho n p)).trans data0.1

private lemma shiftCond (hu : u ^ 2 + u + 1 = 0) {x : K} (hx : F x ≠ x) :
    shift (orb u x) = orb u x ↔ F x ∈ orb u x := by
  rw [shiftOrb hu]; constructor
  · intro e; rw [← e]; exact own _ _
  · exact orbitEq hu hx

private lemma orbitNumbers [IsAlgClosed K] (hu : u ^ 2 + u + 1 = 0) {l : ℕ} (hl : l.Prime)
    (ho : 2 < l) :
    let O := (domain u l).image (orb u)
    O.card = (4 ^ l - 4) / 60 ∧
      (O.filter (fun A => shift A = A)).card =
        (if l = 3 then 1 else if l = 5 then 2 else 0) := by
  intro O; let S := domain u l; let H := O.filter (fun A => shift A = A)
  have each (o : Finset K) (h : o ∈ O) : o.card = 60 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h; exact sizeOrb hu hl ho hx
  have all : (4 ^ l - 4) = O.card * 60 := by
    calc
      _ = S.card := (domCard hu hl.pos).symm
      _ = ∑ o ∈ O, (S.filter fun x => orb u x = o).card := (card_eq_sum_card_image _ _)
      _ = ∑ o ∈ O, 60 :=
        (sum_congr rfl fun o h => by rw [orbitFiber hu hl.pos h, each o h])
      _ = _ := by simp
  refine ⟨by rw [all, Nat.mul_div_cancel _ (by decide : 0 < 60)], ?_⟩
  have countH : ∑ m ∈ grp, (S.filter fun x => F x = trans u m x).card = H.card * 60 := by
    have point (x : K) (hx : x ∈ S) :
      (grp.filter fun m => F x = trans u m x).card = if orb u x ∈ H then 1 else 0 := by
      obtain ⟨hp, hn⟩ := (domSpec hu hl.pos _).mp hx
      have mem : orb u x ∈ H ↔ F x ∈ orb u x := by
        simp only [H, mem_filter, shiftCond hu hn,
          show orb u x ∈ O from mem_image_of_mem _ hx, true_and]
      by_cases z : F x ∈ orb u x
      · obtain ⟨m, hm, e⟩ := mem_image.mp z; rw [ite_eq_left (mem.mpr z)]
        have eq : (grp.filter fun n => F x = trans u n x) = { m } := by
          ext n; rw [mem_filter, mem_singleton]; constructor
          · rintro ⟨hn', eq⟩; exact injOrbit hu hl ho hn hp hn' hm (eq.symm.trans e.symm)
          · rintro rfl; exact ⟨hm, e.symm⟩
        rw [eq, card_singleton]
      · rw [ite_eq_right (mt mem.mp z), card_eq_zero, filter_eq_empty_iff]
        exact fun m hm e => z (mem_image.mpr ⟨m, hm, e.symm⟩)
    calc
      _ = ∑ x ∈ S, (grp.filter fun m => F x = trans u m x).card := by
        simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
      _ = ∑ x ∈ S, if orb u x ∈ H then 1 else 0 := (sum_congr rfl point)
      _ = (S.filter fun x => orb u x ∈ H).card := by
        simp only [card_eq_sum_ones, sum_filter]
      _ = ∑ o ∈ H, (S.filter fun x => orb u x = o).card :=
        (sum_card_fiberwise_eq_card_filter S H _).symm
      _ = ∑ o ∈ H, 60 :=
        (sum_congr rfl fun o h => by
          have q := (mem_filter.mp h).1
          rw [orbitFiber hu hl.pos q, each o q])
      _ = _ := by simp
  have e : (∑ m ∈ grp, if ord m = l then deg m - countBase m else 0) = H.card * 60 :=
    (sum_congr rfl (fun m hm => (fixedCount hu hm hl).symm)).trans countH
  change H.card = _; split
  · rename_i h; subst l; rw [census.1] at e; omega
  · rename_i h; split
    · rename_i h5; subst l; rw [census.2] at e; omega
    · rename_i h5
      have z : (∑ m ∈ grp, if ord m = l then deg m - countBase m else 0) = 0 :=
        sum_eq_zero fun m hm => by
          have d := (data0.2.2 _ hm).2.2.2.2
          rw [ite_eq_right (by omega : ord m ≠ l)]
      omega

end Orbits
section Cycles
variable {A : Type*} [DecidableEq A] {f : A → A} {l : ℕ}
private def cyc (f : A → A) (l : ℕ) (x : A) : Finset A :=
  (range l).image (fun n => f^[n] x)

private lemma memCycle {x : A} (hl : 0 < l) : x ∈ cyc f l x :=
  mem_image.mpr ⟨0, mem_range.mpr hl, rfl⟩

private lemma cycleSame {x y : A} (hl : 0 < l) (h : IsPeriodicPt f l x)
    (hy : y ∈ cyc f l x) : cyc f l y = cyc f l x := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy; have small := mem_range.mp hj
  ext z; constructor
  · intro hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact
      mem_image.mpr
        ⟨(i + j) % l, mem_range.mpr (Nat.mod_lt _ hl), by
          rw [h.iterate_mod_apply, iterate_add_apply]⟩
  · intro hz; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(i + l - j) % l, mem_range.mpr (Nat.mod_lt _ hl), ?_⟩
    have hp : IsPeriodicPt f l (f^[j] x) := by
      change f^[l] (f^[j] x) = _
      rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, h.eq]
    rw [hp.iterate_mod_apply, ← iterate_add_apply, show i + l - j + j = i + l by omega,
      iterate_add_apply, h.eq]

private lemma cycSize {x : A} (hl : l.Prime) (hf : IsPeriodicPt f l x) :
    (cyc f l x).card = if f x = x then 1 else l := by
  split
  · rename_i h; have fix : IsFixedPt f x := h
    have e : cyc f l x = { x } := by
      ext y; rw [mem_singleton]; constructor
      · rintro h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact (fix.iterate i).eq
      · rintro rfl; exact memCycle hl.pos
    rw [e, card_singleton]
  · rename_i n
    have q : minimalPeriod f x = l :=
      ((Nat.dvd_prime hl).mp hf.minimalPeriod_dvd).resolve_left
        (fun h => n (minimalPeriod_eq_one_iff_isFixedPt.mp h))
    apply
      (card_image_of_injOn
            (fun i hi j hj eq =>
              iterate_injOn_Iio_minimalPeriod
                (by rw [Set.mem_Iio, q]; exact mem_range.mp hi)
                (by rw [Set.mem_Iio, q]; exact mem_range.mp hj) eq)).trans
        (card_range l)

private lemma cyclePartition {T : Finset A} (hl : l.Prime)
    (closed : ∀ x ∈ T, ∀ n, f^[n] x ∈ T) (per : ∀ x ∈ T, IsPeriodicPt f l x) (n : ℕ) :
    let Z := T.image (cyc f l)
    ((Z.filter fun z => z.card = n).card * n) =
      (T.filter fun x => (cyc f l x).card = n).card := by
  intro Z; let G := Z.filter fun z => z.card = n
  have fiber (z : Finset A) (hz : z ∈ Z) : (T.filter fun y => cyc f l y = z) = z := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; ext y; rw [mem_filter]; constructor
    · rintro ⟨_, e⟩; exact e ▸ memCycle (f := f) (x := y) hl.pos
    · intro h; obtain ⟨i, _, e⟩ := mem_image.mp h
      exact ⟨e ▸ closed x hx i, cycleSame hl.pos (per x hx) h⟩
  have g (x : A) (hx : x ∈ T) : cyc f l x ∈ G ↔ (cyc f l x).card = n := by
    rw [mem_filter]; simp only [show cyc f l x ∈ Z from mem_image_of_mem _ hx, true_and]
  calc
    _ = ∑ z ∈ G, n := by simp [G]
    _ = ∑ z ∈ G, (T.filter fun y => cyc f l y = z).card :=
      (sum_congr rfl fun z h => by have a := mem_filter.mp h; rw [fiber z a.1, a.2])
    _ = (T.filter fun x => cyc f l x ∈ G).card :=
      (sum_card_fiberwise_eq_card_filter _ _ _)
    _ = _ := congrArg card (filter_congr g)

end Cycles
section Combined
variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] [IsAlgClosed K] {u : K}
private lemma cycleFacts (hu : u ^ 2 + u + 1 = 0) {l : ℕ} (hl : l.Prime) (ho : 2 < l) :
    let O := (domain u l).image (orb u)
    let Z := O.image (cyc shift l)
    (∀ o ∈ O, ∀ n, shift^[n] o ∈ O) ∧
      (∀ o ∈ O, IsPeriodicPt shift l o) ∧
        (∀ o ∈ O, (cyc shift l o).card = if shift o = o then 1 else l) ∧
          (∀ z ∈ Z, (z.biUnion id).card = z.card * 60) ∧
            (l = 5 →
              (Z.filter fun z => (z.biUnion id).card = 60).card = 2 ∧
                (Z.filter fun z => (z.biUnion id).card = 300).card = 3) := by
  intro O Z
  have cl (o : Finset K) (h : o ∈ O) (n : ℕ) : shift^[n] o ∈ O := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h; obtain ⟨per, hn⟩ := (domSpec hu hl.pos _).mp hx
    rw [iterOrb hu]; apply mem_image_of_mem; apply (domSpec hu hl.pos _).mpr; constructor
    · change F^[l] (F^[n] x) = _
      rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, per.eq]
    · rw [← iterate_succ_apply' (⇑F) n x, iterate_succ_apply]
      exact (F.injective.iterate _).ne hn
  have per (o : Finset K) (h : o ∈ O) : IsPeriodicPt shift l o := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h; change shift^[l] _ = _
    rw [iterOrb hu, ((domSpec hu hl.pos _).mp hx).1.eq]
  have unionSize (z : Finset (Finset K)) (hz : z ∈ Z) :
    (z.biUnion id).card = z.card * 60 := by
    obtain ⟨o, ho', rfl⟩ := mem_image.mp hz
    have contained : cyc shift l o ⊆ O := by
      intro b hb
      obtain ⟨n, _, rfl⟩ := mem_image.mp hb; exact cl _ ho' _
    rw [card_biUnion]; swap
    · intro i hi j hj hij; apply disjoint_left.mpr; intro t hti htj
      have a := orbitFiber hu hl.pos (contained hi)
      have b := orbitFiber hu hl.pos (contained hj); change t ∈ i at hti
      change t ∈ j at htj; rw [← a] at hti; rw [← b] at htj
      exact hij ((mem_filter.mp hti).2.symm.trans (mem_filter.mp htj).2)
    calc
      _ = ∑ k ∈ cyc shift l o, 60 :=
        sum_congr rfl fun k hk => by
          obtain ⟨x, hx, rfl⟩ := mem_image.mp (contained hk)
          exact sizeOrb hu hl ho hx
      _ = _ := by simp
  refine ⟨cl, per, fun o h => cycSize hl (per o h), unionSize, ?_⟩
  intro h5; subst l
  have ⟨num, numfixed⟩ := orbitNumbers hu (by decide : Nat.Prime 5) (by decide)
  change O.card = 17 at num; change (O.filter fun o => shift o = o).card = 2 at numfixed
  have non : (O.filter fun o => shift o ≠ o).card = 15 := by
    have eq :
      (O.filter fun o => shift o = o).card + (O.filter fun o => shift o ≠ o).card =
        O.card :=
      card_filter_add_card_filter_not _
    rw [num, numfixed] at eq; omega
  have isOne :
    (O.filter fun o => (cyc shift 5 o).card = 1) = O.filter (fun o => shift o = o) :=
    filter_congr fun o h => by rw [cycSize hl (per o h)]; split <;> simp_all
  have isFive :
    (O.filter fun o => (cyc shift 5 o).card = 5) = O.filter (fun o => shift o ≠ o) :=
    filter_congr fun o h => by rw [cycSize hl (per o h)]; split <;> simp_all
  have which (n : ℕ) :
    (Z.filter fun z => (z.biUnion id).card = n * 60) = (Z.filter fun z => z.card = n) :=
    filter_congr fun z hz => by rw [unionSize z hz]; omega
  have k := cyclePartition hl cl per 1; have j := cyclePartition hl cl per 5
  dsimp only at k j; rw [isOne, numfixed] at k; rw [isFive, non] at j
  change (Z.filter fun z => z.card = 1).card * 1 = 2 at k
  change (Z.filter fun z => z.card = 5).card * 5 = 15 at j
  change
    (Z.filter fun z => (z.biUnion id).card = 1 * 60).card = 2 ∧
      (Z.filter fun z => (z.biUnion id).card = 5 * 60).card = 3
  rw [which, which]; constructor <;> omega

end Combined
private def scale4 (m : Mat) : Mat :=
  let d := det4 m
  (mul4 d m.1, mul4 d m.2.1, mul4 d m.2.2.1, mul4 d m.2.2.2)

private lemma scaleGood : ∀ m : Mat, det4 m ≠ 0 → scale4 m ∈ grp := by decide +kernel

private lemma description {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {u : K}
    (hu : u ^ 2 + u + 1 = 0) (x y : K) :
    y ∈ orb u x ↔
      ∃ a b c d : K,
        a ^ 4 = a ∧
          b ^ 4 = b ∧
            c ^ 4 = c ∧ d ^ 4 = d ∧ a * d - b * c ≠ 0 ∧ (a * x + b) / (c * x + d) = y := by
  constructor
  · intro h; obtain ⟨m, hm, e⟩ := mem_image.mp h
    have v (i : J) : (val u i) ^ 4 = val u i := by rw [← fr, fixval hu]
    exact ⟨_, _, _, _, v _, v _, v _, v _, (detEq hu hm).trans_ne one_ne_zero, e⟩
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, det, e⟩
    have v (t : K) (h : t ^ 4 = t) : ∃ i, val u i = t :=
      (baseField _ hu).2 t |>.mp (by rw [fr, h])
    obtain ⟨a, rfl⟩ := v a ha; obtain ⟨b, rfl⟩ := v b hb; obtain ⟨c, rfl⟩ := v c hc
    obtain ⟨d, rfl⟩ := v d hd; let m : Mat := (a, b, c, d)
    obtain ⟨pa, pm⟩ := arithmetic u hu; have ch : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have dm : val u (det4 m) = val u a * val u d - val u b * val u c := by
      simp only [det4, m, pa, pm]; linear_combination val u b * val u c * ch
    have nz : val u (det4 m) ≠ 0 := dm ▸ det
    have nm : det4 m ≠ 0 := by intro h; rw [h] at nz; exact nz rfl
    refine mem_image.mpr ⟨scale4 m, scaleGood m nm, ?_⟩; rw [← e]
    change
      (val u (mul4 (det4 m) a) * x + val u (mul4 (det4 m) b)) /
          (val u (mul4 (det4 m) c) * x + val u (mul4 (det4 m) d)) =
        _
    simp only [pm]
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, mul_div_mul_left _ _ nz]

/--
**Frobenius on prime-degree Moret–Bailly parameter orbits.** Let $\ell$ be an odd prime and
let $S=\mathbf F_{4^\ell}\setminus\mathbf F_4$. The group $G=\operatorname{PGL}_2(\mathbf
F_4)$ acts on $S$ by fractional linear transformations. The fourth-power Frobenius commutes
with $G$ and hence permutes its orbits.

Every $G$-orbit has size 60. Of the $(4^\ell-4)/60$ orbits, exactly one is fixed by
Frobenius if $\ell=3$, exactly two if $\ell=5$, and none otherwise. Every nonfixed orbit
belongs to a Frobenius cycle of length $\ell$. In particular, at $\ell=5$ the combined
action has two orbits of size 60 and three of size 300. This concerns changes of projective
coordinates on the parameter line, not an equivalence of polarized abelian surfaces.

Source: Valentijn Karemaker, [Geometry and arithmetic of moduli spaces of abelian varieties in positive characteristic](https://swc-math.github.io/aws/2024/2024KaremakerNotes.pdf#page=44), §4.4.2, pp. 43–44, the projective Moret–Bailly parameter and the distinction by field of definition. The finite coordinate-orbit and Frobenius counts are derived here.
-/
public theorem frobenius_orbits_of_prime_degree_moret_bailly_parameters {K : Type*}
    [Field K] [IsAlgClosed K] [CharP K 2] [DecidableEq K] (l : ℕ) (hl : l.Prime)
    (ho : 2 < l) :
    let frob (x : K) : K := x ^ 4
    let step (o : Finset K) : Finset K := o.image frob
    ∃ (S : Finset K) (orbit : K → Finset K),
      (∀ x, x ∈ S ↔ x ^ (4 ^ l) = x ∧ frob x ≠ x) ∧
        S.card = 4 ^ l - 4 ∧
          (∀ x ∈ S,
              ∀ y,
                y ∈ orbit x ↔
                  ∃ a b c d : K,
                    a ^ 4 = a ∧
                      b ^ 4 = b ∧
                        c ^ 4 = c ∧
                          d ^ 4 = d ∧ a * d - b * c ≠ 0 ∧ (a * x + b) / (c * x + d) = y) ∧
            (∀ x ∈ S, (orbit x).card = 60 ∧ step (orbit x) = orbit (frob x)) ∧
              let O := S.image orbit
              let cycles := O.image fun o => (range l).image fun n => step^[n] o
              O.card = (4 ^ l - 4) / 60 ∧
                O.image step = O ∧
                  (O.filter (fun o => step o = o)).card =
                      (if l = 3 then 1 else if l = 5 then 2 else 0) ∧
                    (∀ o ∈ O,
                        Function.minimalPeriod step o = if step o = o then 1 else l) ∧
                      (∀ z ∈ cycles, (z.biUnion id).card = z.card * 60) ∧
                        (l = 5 →
                          (cycles.filter fun z => (z.biUnion id).card = 60).card = 2 ∧
                            (cycles.filter fun z => (z.biUnion id).card = 300).card =
                              3) := by
  intro frob step
  have quadDeg : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by compute_degree!
  obtain ⟨u, hu0⟩ :=
    IsAlgClosed.exists_root (X ^ 2 + X + 1 : K[X])
      (Polynomial.degree_ne_of_natDegree_ne (n := 0) (p := (X ^ 2 + X + 1 : K[X]))
        (by rw [quadDeg]; decide))
  have hu : u ^ 2 + u + 1 = 0 := by simpa [IsRoot.def] using hu0
  have fs : (⇑(F (K := K))) = frob := funext fr
  have st : step = shift (K := K) := by funext o; change o.image frob = o.image F; rw [fs]
  refine
    ⟨domain u l, orb u, ?_, domCard hu hl.pos, fun x _ y => description hu x y, ?_, ?_⟩
  · intro x; rw [domSpec hu hl.pos]; change (F^[l] x = x ∧ F x ≠ x) ↔ _; rw [iterF, fr]
  · intro x hx; exact ⟨sizeOrb hu hl ho hx, by rw [st, shiftOrb hu, fs]⟩
  · intro O cycles; obtain ⟨n, fixed⟩ := orbitNumbers hu hl ho
    obtain ⟨cl, per, _, un, sp⟩ := cycleFacts hu hl ho
    have sur : O.image shift = O := by
      ext o; constructor
      · intro h; obtain ⟨x, hx, rfl⟩ := mem_image.mp h; exact cl x hx 1
      · intro h; refine mem_image.mpr ⟨shift^[l - 1] o, cl o h _, ?_⟩
        rw [← iterate_succ_apply' (shift (K := K)) (l - 1) o,
          show (l - 1).succ = l by
        omega]
        exact (per o h).eq
    refine ⟨n, by rw [st, sur], by simpa only [st] using fixed, ?_, ?_, ?_⟩
    · intro o h; rw [st]; split
      · rename_i e; exact minimalPeriod_eq_one_iff_isFixedPt.mpr e
      · rename_i e
        exact
          ((Nat.dvd_prime hl).mp (per o h).minimalPeriod_dvd).resolve_left
            (fun q => e (minimalPeriod_eq_one_iff_isFixedPt.mp q))
    · have e : cycles = O.image (cyc shift l) := by dsimp only [cycles]; rw [st]; rfl
      rw [e]; exact un
    · have e : cycles = O.image (cyc shift l) := by dsimp only [cycles]; rw [st]; rfl
      rw [e]; exact sp


end MoretBaillyOrbits
