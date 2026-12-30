/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Common fixed abscissas of Legendre duplication
-/
namespace LegendreAbscissaIntersections
open Finset
private def a {K : Type*} [Field K] (x : K) :=
  6 * x ^ 2 - 4 * x ^ 3

private def b {K : Type*} [Field K] (x : K) :=
  4 * x ^ 3 - 3 * x ^ 4

private def den {K : Type*} [Field K] (t x : K) :=
  4 * x * (x - 1) * (x - t)

private def fixes {K : Type*} [Field K] (t x : K) : Prop :=
  den t x ≠ 0 ∧ (x ^ 2 - t) ^ 2 / den t x = x

private def eqn {K : Type*} [Field K] (x t : K) :=
  t ^ 2 - a x * t + b x

private lemma fixedRoot {K : Type*} [Field K] {t x : K} (h2 : (2 : K) ≠ 0) (ht : t ≠ 0)
    (ht' : t ≠ 1) : fixes t x ↔ eqn x t = 0 := by
  have e : (x ^ 2 - t) ^ 2 - x * den t x = eqn x t := by unfold den eqn a b; ring
  constructor
  · rintro ⟨hd, h⟩; rw [← e, (div_eq_iff hd).mp h, sub_self]
  · intro h; rw [← e, sub_eq_zero] at h
    have hd : den t x ≠ 0 := by
      intro z; rw [z, mul_zero] at h
      have u := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h)
      have q : (4 : K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1; ring
      rcases
        (by simpa [den, mul_eq_zero, q, sub_eq_zero, or_assoc] using z :
          x = 0 ∨ x = 1 ∨ x = t) with
        w | w | w
      · exact ht (by simpa [w] using u.symm)
      · exact ht' (by simpa [w] using u.symm)
      · rw [w] at u
        exact (mul_ne_zero ht (sub_ne_zero.mpr ht')) (by linear_combination u)
    exact ⟨hd, (div_eq_iff hd).mpr h⟩

private lemma pairRoots {K : Type*} [Field K] {s t x : K} (hne : s ≠ t) :
    (eqn x s = 0 ∧ eqn x t = 0) ↔ s + t = a x ∧ s * t = b x := by
  unfold eqn; constructor
  · rintro ⟨h, k⟩; have z : (s - t) * (s + t - a x) = 0 := by linear_combination h - k
    have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hne))
    exact ⟨e, by rw [← e] at h; linear_combination -h⟩
  · rintro ⟨h, k⟩; rw [← h, ← k]; constructor <;> ring

private lemma shared {K : Type*} [Field K] {s t x : K} (h2 : (2 : K) ≠ 0)
    (hs : s ≠ 0 ∧ s ≠ 1) (ht : t ≠ 0 ∧ t ≠ 1) (hne : s ≠ t) :
    (fixes s x ∧ fixes t x) ↔ s + t = a x ∧ s * t = b x := by
  rw [fixedRoot h2 hs.1 hs.2, fixedRoot h2 ht.1 ht.2, pairRoots hne]

private lemma collision {K : Type*} [Field K] {x y : K} (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hne : x ≠ y) (h : a x = a y) (j : b x = b y) :
    x + y = 1 ∧ 2 * x * y = -1 := by
  let u := x + y; let v := x * y
  have hxy := sub_ne_zero.mpr hne
  have g : (x - y) * (6 * u - 4 * u ^ 2 + 4 * v) = 0 := by
    dsimp [u, v]; unfold a at h
    linear_combination h
  have k : (x - y) * (4 * (u ^ 2 - v) - 3 * u * (u ^ 2 - 2 * v)) = 0 := by
    dsimp [u, v]
    unfold b at j; linear_combination j
  have g1 := (mul_eq_zero.mp g).resolve_left hxy
  have k1 := (mul_eq_zero.mp k).resolve_left hxy
  have z : 2 * 3 * (u * (u - 1) * (u - 2)) = 0 := by
    linear_combination 2 * k1 + (2 - 3 * u) * g1
  have zz := (mul_eq_zero.mp z).resolve_left (mul_ne_zero h2 h3)
  have elim (t : K) (e : u = t) (e' : t ^ 2 - 4 * v = 0) : False := by
    have hsq : (x - y) ^ 2 = 0 := by
      rw [← e] at e'; dsimp [u, v] at e'
      linear_combination e'
    exact (pow_ne_zero _ hxy) hsq
  rcases
    (by simpa only [mul_eq_zero, sub_eq_zero] using zz : (u = 0 ∨ u = 1) ∨ u = 2) with
    (e | e) | e
  · exact (elim 0 e (by rw [e] at g1; linear_combination -g1)).elim
  · refine ⟨e, ?_⟩; rw [e] at g1; apply (mul_left_cancel₀ h2); dsimp [v] at g1
    linear_combination g1
  · exact (elim 2 e (by rw [e] at g1; linear_combination -g1)).elim

private lemma atSpecial {K : Type*} [Field K] {x : K} (e : 2 * x ^ 2 - 2 * x - 1 = 0) :
    a x = 1 ∧ 4 * b x = -1 := by
  unfold a b; constructor
  · linear_combination (1 - 2 * x) * e
  · linear_combination (-6 * x ^ 2 + 2 * x - 1) * e

private lemma fromTwo {K : Type*} [Field K] {s t x y : K} (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hne : x ≠ y) (h : s + t = a x ∧ s * t = b x)
    (j : s + t = a y ∧ s * t = b y) :
    x + y = 1 ∧ (2 * x - 1) ^ 2 = 3 ∧ s + t = 1 ∧ 4 * s * t = -1 := by
  obtain ⟨e, k⟩ := collision h2 h3 hne (h.1.symm.trans j.1) (h.2.symm.trans j.2)
  have e' : 2 * x ^ 2 - 2 * x - 1 = 0 := by linear_combination 2 * x * e - k
  have z := atSpecial e'
  exact
    ⟨e, by linear_combination 2 * e', h.1.trans z.1, by linear_combination 4 * h.2 + z.2⟩

private lemma specIff {K : Type*} [Field K] {s t x : K} (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hp : s + t = 1 ∧ 4 * s * t = -1) :
    (s + t = a x ∧ s * t = b x) ↔ (2 * x - 1) ^ 2 = 3 := by
  obtain ⟨hs, ht⟩ := hp; constructor
  · rintro ⟨p, q⟩; have y : a x = 1 := p.symm.trans hs
    have z : 4 * b x = -1 := by linear_combination ht - 4 * q
    unfold a at y; unfold b at z
    have f : 3 * (2 * x ^ 2 - 2 * x - 1) = 0 := by
      linear_combination (6 * x + 1) * y - 2 * z
    have k := (mul_eq_zero.mp f).resolve_left h3; linear_combination 2 * k
  · intro e; have g : 2 * (2 * x ^ 2 - 2 * x - 1) = 0 := by linear_combination e
    obtain ⟨p, q⟩ := atSpecial ((mul_eq_zero.mp g).resolve_left h2)
    exact
      ⟨hs.trans p.symm, by
        apply (mul_left_cancel₀ (mul_ne_zero h2 h2))
        linear_combination ht - q⟩

section Counting
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
private def allowed : Finset K :=
  univ \ {0, 1}

private def pairs : Finset (Finset K) :=
  allowed.powersetCard 2

private def pars (x : K) : Finset K :=
  univ.filter (fun t => eqn x t = 0)

private def fiber (U : Finset K) : Finset K :=
  univ.filter fun x => pars x = U

private lemma allowedMem (x : K) : x ∈ allowed ↔ x ≠ 0 ∧ x ≠ 1 := by simp [allowed]

private lemma parsMem (x t : K) : t ∈ pars x ↔ eqn x t = 0 := by simp [pars]

private lemma pairMem (U : Finset K) :
    U ∈ pairs ↔ ∃ s t : K, s ≠ t ∧ (s ≠ 0 ∧ s ≠ 1) ∧ (t ≠ 0 ∧ t ≠ 1) ∧ U = { s, t } := by
  rw [pairs, mem_powersetCard, card_eq_two]; constructor
  · rintro ⟨sub, s, t, ne, rfl⟩
    exact
      ⟨s, t, ne, (allowedMem _).mp (sub (by simp)), (allowedMem _).mp (sub (by simp)),
        rfl⟩
  · rintro ⟨s, t, ne, hs, ht, rfl⟩
    exact ⟨by simpa [insert_subset_iff, allowedMem] using And.intro hs ht, s, t, ne, rfl⟩

private lemma parsEq {x s t : K} (h : s ≠ t) :
    pars x = { s, t } ↔ s + t = a x ∧ s * t = b x := by
  constructor
  · intro e; apply (pairRoots h).mp
    constructor <;> apply (parsMem _ _).mp <;> rw [e] <;> simp
  · rintro ⟨e, k⟩; ext v; rw [parsMem]
    have h' : eqn x v = (v - s) * (v - t) := by unfold eqn; rw [← e, ← k]; ring
    simp [h', mul_eq_zero, sub_eq_zero]

omit [Fintype K] [DecidableEq K] in
private lemma ab (x : K) : a x ^ 2 - 4 * b x = 16 * (x * (x - 1)) ^ 3 := by
  unfold a b
  ring

private def rset : Finset K :=
  univ \ {0, 1, -1}

private def project (r : K) : K :=
  1 / (1 - r ^ 2)

private def conic : Finset K :=
  rset.image project

private lemma rmem (r : K) : r ∈ rset ↔ r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by simp [rset]

private lemma nzDen {r : K} (h : r ∈ rset) : 1 - r ^ 2 ≠ 0 := by
  have ⟨_, h1, h2⟩ := (rmem _).mp h; intro e
  have z : (r - 1) * (r + 1) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp z with v | v
  · exact h1 (sub_eq_zero.mp v)
  · exact h2 (by linear_combination v)

private lemma conicMem (x : K) :
    x ∈ conic ↔ x ≠ 0 ∧ x ≠ 1 ∧ ∃ y : K, y ^ 2 = x * (x - 1) := by
  constructor
  · rintro h; obtain ⟨r, hr, rfl⟩ := mem_image.mp h; have e := nzDen hr
    have nr := ((rmem r).mp hr).1; unfold project
    refine ⟨div_ne_zero one_ne_zero e, ?_, r / (1 - r ^ 2), ?_⟩
    · intro h'; have q := (div_eq_iff e).mp h'; apply pow_ne_zero 2 nr
      linear_combination q
    · field_simp; ring
  · rintro ⟨n, o, y, h⟩; let r := y / x
    have eq : 1 - r ^ 2 = 1 / x := by dsimp [r]; field_simp; linear_combination -h
    have z : 1 / x ≠ 0 := div_ne_zero one_ne_zero n
    have f : 1 - r ^ 2 ≠ 0 := eq.trans_ne z
    apply mem_image.mpr; refine ⟨r, (rmem _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e; rw [e] at eq; norm_num at eq; apply o; field_simp at eq
      linear_combination eq
    · intro e; apply f; rw [e]; ring
    · intro e; apply f; rw [e]; ring
    · simp [project, eq]

private lemma conicCard (h2 : (2 : K) ≠ 0) :
    (conic (K := K)).card * 2 = Fintype.card K - 3 := by
  have n : (1 : K) ≠ -1 := by intro q; apply h2; linear_combination q
  have co (r : K) (hr : r ∈ rset) :
    (rset.filter fun t => project t = project r) = {r, -r} := by
    have h := ((rmem r).mp hr); ext t; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht, e⟩; unfold project at e
      have e' := (div_eq_div_iff (nzDen ht) (nzDen hr)).mp e
      have z : (t - r) * (t + r) = 0 := by linear_combination e'
      rcases mul_eq_zero.mp z with v | v
      · exact Or.inl (sub_eq_zero.mp v)
      · exact Or.inr (by linear_combination v)
    · rintro (rfl | rfl)
      · exact ⟨hr, rfl⟩
      · refine
          ⟨(rmem _).mpr
              ⟨neg_ne_zero.mpr h.1, fun q => h.2.2 (by linear_combination -q), fun q =>
                h.2.1 (neg_inj.mp q)⟩,
            by simp [project]⟩
  have size (x : K) (hx : x ∈ conic) : (rset.filter fun t => project t = x).card = 2 := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    have ne : r ≠ -r := by
      intro e
      exact mul_ne_zero h2 ((rmem _).mp hr).1 (by linear_combination e)
    simp [co _ hr, ne]
  have red : (rset (K := K)).card = Fintype.card K - 3 := by
    rw [rset, card_sdiff_of_subset (subset_univ _)]; simp [n]
  calc
    _ = ∑ x ∈ conic (K := K), 2 := by simp
    _ = ∑ x ∈ conic (K := K), (rset.filter fun r => project r = x).card :=
      (sum_congr rfl fun x hx => (size x hx).symm)
    _ = (rset (K := K)).card := (card_eq_sum_card_image project rset).symm
    _ = _ := red

private lemma regularPars (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (x : K) :
    pars x ∈ pairs ↔ x ∈ conic ∧ x ≠ 4 / 3 ∧ x ≠ -1 / 3 := by
  have f0 : b x = x ^ 3 * (4 - 3 * x) := by unfold b; ring
  have f1 : 1 - a x + b x = -(x - 1) ^ 3 * (3 * x + 1) := by unfold a b; ring
  constructor
  · rintro h; obtain ⟨s, t, ne, hs, ht, e⟩ := (pairMem _).mp h
    obtain ⟨j, k⟩ := (parsEq ne).mp e
    have nz : b x ≠ 0 := k ▸ mul_ne_zero hs.1 ht.1
    have nz' : 1 - a x + b x ≠ 0 := by
      rw [← j, ← k]
      convert mul_ne_zero (sub_ne_zero.mpr hs.2) (sub_ne_zero.mpr ht.2) using 1; ring
    have hx : x ≠ 0 := by intro q; rw [f0, q] at nz; norm_num at nz
    have h1 : x ≠ 1 := by intro q; rw [f1, q] at nz'; norm_num at nz'
    have disc : (s - t) ^ 2 = 16 * (x * (x - 1)) ^ 3 := by rw [← ab, ← j, ← k]; ring
    refine ⟨(conicMem _).mpr ⟨hx, h1, (s - t) / (4 * (x * (x - 1))), ?_⟩, ?_, ?_⟩
    · have nd := mul_ne_zero hx (sub_ne_zero.mpr h1)
      have four : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring
      field_simp; linear_combination disc
    · intro q; apply nz; rw [f0, q]; field_simp; ring
    · intro q; apply nz'; rw [f1, q]; field_simp; ring
  · rintro ⟨h, e, f⟩; obtain ⟨n, o, y, hy⟩ := (conicMem _).mp h
    let d := 4 * (x * (x - 1)) * y; let s := (a x + d) / 2; let t := (a x - d) / 2
    have yy : y ≠ 0 := by
      intro z; rw [z, zero_pow (by decide : 2 ≠ 0)] at hy
      exact mul_ne_zero n (sub_ne_zero.mpr o) hy.symm
    have four : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring
    have nd : d ≠ 0 :=
      mul_ne_zero (mul_ne_zero four (mul_ne_zero n (sub_ne_zero.mpr o))) yy
    have de : d ^ 2 = a x ^ 2 - 4 * b x := by
      dsimp [d]; rw [ab]
      linear_combination (16 * (x * (x - 1)) ^ 2) * hy
    have ne : s ≠ t := by
      intro h'; dsimp [s, t] at h'; field_simp at h'
      exact mul_ne_zero h2 nd (by linear_combination h')
    have j : s + t = a x := by dsimp [s, t]; field_simp; ring
    have k : s * t = b x := by dsimp [s, t]; field_simp; linear_combination -de
    have p : s * t ≠ 0 := by
      rw [k, f0]; apply mul_ne_zero (pow_ne_zero _ n); intro z
      apply e; apply (eq_div_iff h3).mpr; linear_combination -z
    have q : (s - 1) * (t - 1) ≠ 0 := by
      have eq : (s - 1) * (t - 1) = 1 - a x + b x := by rw [← j, ← k]; ring
      rw [eq, f1]
      apply mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr o))); intro z
      apply f; apply (eq_div_iff h3).mpr; linear_combination z
    apply (pairMem _).mpr
    refine
      ⟨s, t, ne, ⟨left_ne_zero_of_mul p, sub_ne_zero.mp (left_ne_zero_of_mul q)⟩,
        ⟨right_ne_zero_of_mul p, sub_ne_zero.mp (right_ne_zero_of_mul q)⟩,
        (parsEq ne).mpr ⟨j, k⟩⟩

private def special (c : K) : Finset K :=
  univ.filter fun z => (2 * z - 1) ^ 2 = c

private lemma splitSpecial {c r : K} (h2 : (2 : K) ≠ 0) (hr : r ^ 2 = c) :
    special c = {(1 + r) / 2, (1 - r) / 2} := by
  ext x; simp only [special, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  rw [← hr]; constructor
  · intro e; have f : ((2 * x - 1) - r) * ((2 * x - 1) + r) = 0 := by linear_combination e
    rcases mul_eq_zero.mp f with h | h
    · left; apply (eq_div_iff h2).mpr; linear_combination h
    · right; apply (eq_div_iff h2).mpr; linear_combination h
  · rintro (rfl | rfl) <;> field_simp <;> ring

omit [Fintype K] [DecidableEq K] in
private lemma splitNe {r : K} (h2 : (2 : K) ≠ 0) (hr : r ≠ 0) :
    (1 + r) / 2 ≠ (1 - r) / 2 := by
  intro e; field_simp at e
  exact mul_ne_zero h2 hr (by linear_combination e)

private lemma squareCard {r c : K} (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) (hr : r ^ 2 = c) :
    (special c).card = 2 := by
  have nz : r ≠ 0 := fun h => hc (by rw [← hr, h]; ring)
  simp [splitSpecial h2 hr, splitNe h2 nz]

private lemma excParams {s t : K} (h2 : (2 : K) ≠ 0) (e : s + t = 1 ∧ 4 * s * t = -1) :
    special 2 = { s, t } := by
  have r : (2 * s - 1) ^ 2 = 2 := by linear_combination (4 * s) * e.1 - e.2
  rw [splitSpecial h2 r,
    show (1 + (2 * s - 1)) / 2 = s by apply (div_eq_iff h2).mpr; ring,
    show (1 - (2 * s - 1)) / 2 = t by
      apply (div_eq_iff h2).mpr
      linear_combination -2 * e.1]

private lemma fibSpec {s t : K} (ne : s ≠ t) (x : K) :
    x ∈ fiber { s, t } ↔ s + t = a x ∧ s * t = b x := by
  simp only [fiber, mem_filter, mem_univ, true_and, parsEq ne]

private lemma bigFiber {U : Finset K} (hm : U ∈ pairs) (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (h : 1 < (fiber U).card) :
    U = special 2 ∧ fiber U = special 3 ∧ (∃ r : K, r ^ 2 = 2) ∧ ∃ r : K, r ^ 2 = 3 := by
  obtain ⟨s, t, ne, _, _, rfl⟩ := (pairMem _).mp hm
  obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp h
  obtain ⟨_, ex, st, pr⟩ :=
    fromTwo h2 h3 diff ((fibSpec ne x).mp hx) ((fibSpec ne y).mp hy)
  have ht : (2 * s - 1) ^ 2 = 2 := by linear_combination (4 * s) * st - pr
  refine ⟨(excParams h2 ⟨st, pr⟩).symm, ?_, ⟨_, ht⟩, ⟨_, ex⟩⟩; ext z
  rw [fibSpec ne, specIff h2 h3 ⟨st, pr⟩]; simp [special]

private lemma double (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {r q : K} (hr : r ^ 2 = 2)
    (hq : q ^ 2 = 3) : special (2 : K) ∈ pairs ∧ (fiber (special (2 : K))).card = 2 := by
  let s : K := (1 + r) / 2; let t : K := (1 - r) / 2
  have nz : r ≠ 0 := by
    intro h; rw [h, zero_pow (by decide : 2 ≠ 0)] at hr
    exact h2 hr.symm
  have ne : s ≠ t := splitNe h2 nz
  have j : s + t = 1 := by dsimp [s, t]; field_simp; ring
  have pr : 4 * s * t = -1 := by
    rw [show 4 * s * t = 1 - r ^ 2 by dsimp [s, t]; field_simp; ring, hr]; ring
  have no : s * t ≠ 0 := by intro e; rw [mul_assoc, e, mul_zero] at pr; simp at pr
  have oo : (s - 1) * (t - 1) ≠ 0 := by convert no using 1; linear_combination -j
  have eq : special 2 = { s, t } := excParams h2 ⟨j, pr⟩; rw [eq]; constructor
  · exact
      (pairMem _).mpr
        ⟨s, t, ne, ⟨left_ne_zero_of_mul no, sub_ne_zero.mp (left_ne_zero_of_mul oo)⟩,
          ⟨right_ne_zero_of_mul no, sub_ne_zero.mp (right_ne_zero_of_mul oo)⟩, rfl⟩
  · have e : fiber { s, t } = special (3 : K) := by
      ext z
      rw [fibSpec ne, specIff h2 h3 ⟨j, pr⟩]; simp [special]
    rw [e, squareCard h2 h3 hq]

private lemma counts (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (large : 7 ≤ Fintype.card K) :
    let count (i : ℕ) := ((pairs (K := K)).filter (fun U => (fiber U).card = i)).card
    let L := (Fintype.card K - 7) / 2
    let e := if (∃ r : K, r ^ 2 = 2) ∧ (∃ r : K, r ^ 2 = 3) then 1 else 0
    count 2 = e ∧ count 1 = L - 2 * e ∧ count 0 = (Fintype.card K - 2).choose 2 - L + e := by
  intro count L e
  have two : count 2 = e := by
    by_cases z : (∃ r : K, r ^ 2 = 2) ∧ ∃ r : K, r ^ 2 = 3
    · obtain ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ := z; have both := double h2 h3 hr hq
      have E : ((pairs (K := K)).filter fun U => (fiber U).card = 2) = {special 2} := by
        ext U; rw [mem_filter, mem_singleton]; constructor
        · rintro ⟨hm, h⟩; exact (bigFiber hm h2 h3 (by omega)).1
        · rintro rfl; exact both
      dsimp [count, e]; rw [E]
      simp [show (∃ r : K, r ^ 2 = 2) from ⟨r, hr⟩,
        show (∃ r : K, r ^ 2 = 3) from ⟨q, hq⟩]
    · have E : ((pairs (K := K)).filter fun U => (fiber U).card = 2) = ∅ := by
        rw [filter_eq_empty_iff]; intro U h j; exact z (bigFiber h h2 h3 (by omega)).2.2
      dsimp [count, e]; rw [E]; simp [z]
  have max2 (U : Finset K) (hU : U ∈ pairs) : (fiber U).card ≤ 2 := by
    by_contra! h
    obtain ⟨_, v, _, r, hr⟩ := bigFiber hU h2 h3 (by omega)
    rw [v, squareCard h2 h3 hr] at h; omega
  let S := conic (K := K); let U : Finset K := {4 / 3, -1 / 3}
  have hu : U ⊆ S := by
    intro x hx
    rcases (by simpa [U] using hx : x = 4 / 3 ∨ x = -1 / 3) with rfl | rfl <;>
      apply (conicMem _).mpr
    · refine ⟨div_ne_zero (by convert mul_ne_zero h2 h2 using 1; ring) h3, ?_, 2 / 3, ?_⟩
      · intro h; field_simp at h
        exact one_ne_zero (by linear_combination h : (1 : K) = 0)
      · field_simp; ring
    · refine ⟨div_ne_zero (neg_ne_zero.mpr one_ne_zero) h3, ?_, 2 / 3, ?_⟩
      · intro h; field_simp at h; exact mul_ne_zero h2 h2 (by linear_combination -h)
      · field_simp; ring
  have w : (4 / 3 : K) ≠ -1 / 3 := by
    intro j; field_simp at j; apply h5
    linear_combination j
  have W : U.card = 2 := by simp [U, w]
  have cc := conicCard h2
  have tot : (univ.filter (fun x : K => pars x ∈ pairs)).card = L := by
    have eq : (univ.filter fun x : K => pars x ∈ pairs) = S \ U := by
      ext
      simp [S, U, regularPars h2 h3]
    rw [eq, card_sdiff_of_subset hu, W]; dsimp [S, L]; omega
  have inc : ∑ u ∈ pairs (K := K), (fiber u).card = L :=
    (sum_card_fiberwise_eq_card_filter univ pairs pars).trans tot
  have mass : count 1 + 2 * count 2 = L := by
    rw [← inc]; unfold count
    rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter, mul_sum, ←
      sum_add_distrib]
    apply sum_congr rfl; intro u hu'; have v := max2 u hu'; split_ifs <;> omega
  have all : count 0 + count 1 + count 2 = (Fintype.card K - 2).choose 2 := by
    have eq : (pairs (K := K)).card = (Fintype.card K - 2).choose 2 := by
      rw [pairs, card_powersetCard, allowed, card_sdiff_of_subset (subset_univ _)]; simp
    rw [← eq]; unfold count
    rw [card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones, card_eq_sum_ones,
      sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro u hu'; have v := max2 u hu'; split_ifs <;> omega
  have half : L ≤ (Fintype.card K - 2).choose 2 := by
    dsimp [L]
    calc
      _ ≤ Fintype.card K - 2 := by omega
      _ = (Fintype.card K - 2).choose 1 := by simp
      _ ≤ _ := Nat.choose_le_succ_of_lt_half_left (by omega)
  omega

end Counting
private def leg {K : Type*} [Field K] (t : K) : WeierstrassCurve K :=
  ⟨0, -(1 + t), 0, t, 0⟩

private lemma torsion {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (t x : K) :
    fixes t x ↔
      ∃ y : K,
        ∃ h : (leg t).toAffine.Nonsingular x y,
          3 • (WeierstrassCurve.Affine.Point.some x y h) = 0 := by
  let W := (leg t).toAffine
  have eqY (y : K) : W.Equation x y ↔ y ^ 2 = x * (x - 1) * (x - t) := by
    rw [W.equation_iff]; dsimp [W, leg]; constructor <;> intro h <;> linear_combination h
  have negY (y : K) : W.negY x y = -y := by simp [W, leg, WeierstrassCurve.Affine.negY]
  have criterion (y : K) (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (3 • (WeierstrassCurve.Affine.Point.some x y h) = 0) ↔
      (x ^ 2 - t) ^ 2 / den t x = x := by
    let P := WeierstrassCurve.Affine.Point.some x y h
    have rep : (P + P).xRep = ![(x ^ 2 - t) ^ 2 / den t x, 1] := by
      rw [WeierstrassCurve.Affine.Point.xRep_add_self_of_Y_ne h hn]; congr 2
      all_goals
        dsimp [W, leg, den, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
          WeierstrassCurve.b₂]
        ring
    have q : (P + P).xRep = P.xRep ↔ (x ^ 2 - t) ^ 2 / den t x = x := by
      rw [rep]
      change ![_, (1 : K)] = ![x, 1] ↔ _; simp
    rw [← q, WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff]
    change 3 • P = 0 ↔ P + P = P ∨ P + P = -P
    have np : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero h
    constructor
    · intro e; right; apply eq_neg_of_add_eq_zero_left
      simpa only [succ_nsmul, zero_nsmul, zero_add] using e
    · rintro (e | e)
      · exact
          (np
              (add_left_cancel
                (show P + P = P + 0 by simpa only [add_zero] using e))).elim
      · simp only [succ_nsmul, zero_nsmul, zero_add, e, neg_add_cancel]
  constructor
  · rintro ⟨d, e⟩
    obtain ⟨y, hy⟩ :=
      IsAlgClosed.exists_pow_nat_eq (x * (x - 1) * (x - t)) (n := 2) (by decide)
    have ny : y ≠ 0 := by
      intro z; apply d; unfold den
      linear_combination -4 * hy + 4 * y * z
    have hn : y ≠ W.negY x y := by
      rw [negY]; intro v
      exact mul_ne_zero h2 ny (by linear_combination v)
    have ns : W.Nonsingular x y :=
      (W.nonsingular_iff x y).mpr
        ⟨(eqY y).mpr hy,
          Or.inr (by simpa [W, leg, WeierstrassCurve.Affine.negY] using hn)⟩
    exact ⟨y, ns, (criterion y ns hn).mpr e⟩
  · rintro ⟨y, h, e⟩; let P := WeierstrassCurve.Affine.Point.some x y h
    have hn : y ≠ W.negY x y := by
      intro v
      have q : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq v
      change 3 • P = 0 at e
      rw [show 3 • P = P + P + P by simp only [succ_nsmul, zero_nsmul, zero_add], q,
        zero_add] at e
      exact WeierstrassCurve.Affine.Point.some_ne_zero h e
    have ny : y ≠ 0 := by intro z; apply hn; rw [negY, z, neg_zero]
    have hq := (eqY y).mp h.1
    have dn : den t x = 4 * y ^ 2 := by unfold den; linear_combination -4 * hq
    refine
      ⟨dn.trans_ne
          (mul_ne_zero (by convert mul_ne_zero h2 h2 using 1; ring) (pow_ne_zero _ ny)),
        (criterion y h hn).mp e⟩

private lemma setDouble {K : Type*} [Field K] {s t x : K} (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hs : s ≠ 0 ∧ s ≠ 1) (ht : t ≠ 0 ∧ t ≠ 1) (hne : s ≠ t)
    (p : s + t = 1 ∧ 4 * s * t = -1) : (fixes s x ∧ fixes t x) ↔ (2 * x - 1) ^ 2 = 3 :=
  (shared h2 hs ht hne).trans (specIff h2 h3 p)

private lemma feq {K : Type*} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    {U : Finset K} (hU : U ∈ pairs) :
    fiber U =
      univ.filter (fun x => ∀ t ∈ U, den t x ≠ 0 ∧ (x ^ 2 - t) ^ 2 / den t x = x) := by
  obtain ⟨s, t, ne, hs, ht, rfl⟩ := (pairMem _).mp hU; ext x
  rw [fibSpec ne, ← shared h2 hs ht ne]; simp [fixes]

private instance instPrime23 : Fact (Nat.Prime 23) :=
  ⟨by decide⟩

private instance instFix23 (t x : ZMod 23) : Decidable (fixes t x) := by
  unfold fixes
  infer_instance

private lemma ex23 :
    (univ.filter (fun x : ZMod 23 => (fixes 3 x) ∧ (fixes 21 x)) : Finset (ZMod 23)) =
      { 4, 20 } :=
  by unfold fixes den; decide +kernel

/--
**Shared three-torsion abscissas on two Legendre fibers.** Let $K$ be an algebraically closed
field in which $2\ne0$ and $3\ne0$. For $t\in K$ let $E_t:y^2=x(x-1)(x-t)$ and let
$f_t(x)=(x^2-t)^2/(4x(x-1)(x-t))$ be its duplication map on abscissas. Call $x\in K$ a finite
fixed point of $f_t$ when $4x(x-1)(x-t)\ne0$ and $f_t(x)=x$. For every $t\in K$, including the
singular cubics $t=0,1$, the finite fixed points of $f_t$ are exactly the abscissas of the
nonsingular affine points $P$ of $E_t$ with $3P=0$. For distinct parameters
$s,t\in K\setminus\{0,1\}$, an $x\in K$ is a finite fixed point of both maps exactly when
$$s+t=6x^2-4x^3,\qquad st=4x^3-3x^4.$$
In $K$ at most two abscissas are shared. The unique unordered pair $\{s,t\}$ with
two is $\{(1+\sqrt2)/2,(1-\sqrt2)/2\}$, and its abscissas are $(1\pm\sqrt3)/2$.

For a prime $p\ge7$, count unordered pairs in $\mathbf F_p\setminus\{0,1\}$ with distinct
parameters. Write $L=(p-7)/2$ and let $e=1$ if both 2 and 3 are squares modulo $p$, and
$e=0$ otherwise. Exactly $e$ pairs have two common finite $\mathbf F_p$-abscissas, $L-2e$
have one, and $\binom{p-2}{2}-L+e$ have none. The ordinates need not lie in $\mathbf F_p$.
For $p=23$ the pair $\{3,21\}$ shares $4$ and $20$.

Source: Laura DeMarco, [Arithmetic dynamics and intersection problems](https://swc-math.github.io/aws/2023/2023DeMarcoNotes.pdf#page=2), §1.1, equation (1.2), p. 2, and §4.5, pp. 18–20, for the torsion-intersection context. The three-torsion classification and finite-field counts are derived here.
-/
public theorem shared_three_torsion_abscissas_of_distinct_legendre_fibers {K : Type*}
    [Field K] [DecidableEq K] [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (s t : K) (hs : s ≠ 0 ∧ s ≠ 1) (ht : t ≠ 0 ∧ t ≠ 1) (hne : s ≠ t) (p : ℕ)
    [Fact p.Prime] (hp : 7 ≤ p) :
    let D (u x : K) : K := 4 * x * (x - 1) * (x - u)
    let fix (u x : K) : Prop := D u x ≠ 0 ∧ (x ^ 2 - u) ^ 2 / D u x = x
    (∀ u x : K,
        let W : WeierstrassCurve K := ⟨0, -(1 + u), 0, u, 0⟩
        fix u x ↔
          ∃ y : K,
            ∃ h : W.toAffine.Nonsingular x y,
              3 • WeierstrassCurve.Affine.Point.some x y h = 0) ∧
      (∀ x,
          (fix s x ∧ fix t x) ↔
            s + t = 6 * x ^ 2 - 4 * x ^ 3 ∧ s * t = 4 * x ^ 3 - 3 * x ^ 4) ∧
        (∀ x y,
            x ≠ y →
              fix s x ∧ fix t x →
                fix s y ∧ fix t y →
                  x + y = 1 ∧ (2 * x - 1) ^ 2 = 3 ∧ s + t = 1 ∧ 4 * s * t = -1) ∧
          (∃ u v : K,
              u ^ 2 = 2 ∧
                v ^ 2 = 3 ∧
                  ((∃ x y, x ≠ y ∧ (fix s x ∧ fix t x) ∧ (fix s y ∧ fix t y)) ↔
                      ({ s, t } : Finset K) = {(1 + u) / 2, (1 - u) / 2}) ∧
                    (({ s, t } : Finset K) = {(1 + u) / 2, (1 - u) / 2} →
                      ∀ x, (fix s x ∧ fix t x) ↔ x = (1 + v) / 2 ∨ x = (1 - v) / 2)) ∧
            (let good : Finset (ZMod p) := univ \ {0, 1}
              let U := good.powersetCard 2
              let cnt (i : ℕ) :=
                (U.filter
                    (fun z : Finset (ZMod p) =>
                      (univ.filter
                            (fun x : ZMod p =>
                              ∀ t ∈ z,
                                4 * x * (x - 1) * (x - t) ≠ 0 ∧
                                  (x ^ 2 - t) ^ 2 / (4 * x * (x - 1) * (x - t)) =
                                    x)).card =
                        i)).card
              let L := (p - 7) / 2
              let e :=
                if (∃ r : ZMod p, r ^ 2 = 2) ∧ (∃ r : ZMod p, r ^ 2 = 3) then 1 else 0
              cnt 2 = e ∧ cnt 1 = L - 2 * e ∧ cnt 0 = (p - 2).choose 2 - L + e) ∧
              (univ.filter
                  (fun x : ZMod 23 =>
                    4 * x * (x - 1) * (x - 3) ≠ 0 ∧
                      (x ^ 2 - 3) ^ 2 = x * (4 * x * (x - 1) * (x - 3)) ∧
                        4 * x * (x - 1) * (x - 21) ≠ 0 ∧
                          (x ^ 2 - 21) ^ 2 = x * (4 * x * (x - 1) * (x - 21)))) =
                { 4, 20 } := by
  intro D fix
  have eq (x : K) : (fix s x ∧ fix t x) ↔ s + t = a x ∧ s * t = b x := shared h2 hs ht hne
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (n := 2) (by decide)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (3 : K) (n := 2) (by decide)
  have hV : (1 + v) / 2 ≠ (1 - v) / 2 := splitNe h2 (fun z => h3 (by rw [← hv, z]; ring))
  have convS :
    ({ s, t } : Finset K) = {(1 + r) / 2, (1 - r) / 2} ↔ s + t = 1 ∧ 4 * s * t = -1 := by
    have rs : (1 + r) / 2 + (1 - r) / 2 = 1 := by field_simp; ring
    have rp : 4 * ((1 + r) / 2) * ((1 - r) / 2) = -1 := by
      rw [show 4 * ((1 + r) / 2) * ((1 - r) / 2) = 1 - r ^ 2 by
      field_simp; ring, hr]
      ring
    constructor
    · intro e
      have f : s = (1 + r) / 2 ∨ s = (1 - r) / 2 := by
        simpa only [mem_insert, mem_singleton] using
          (e ▸ (show s ∈ ({ s, t } : Finset K) by simp) :
            s ∈ ({(1 + r) / 2, (1 - r) / 2} : Finset K))
      have g : t = (1 + r) / 2 ∨ t = (1 - r) / 2 := by
        simpa only [mem_insert, mem_singleton] using
          (e ▸ (show t ∈ ({ s, t } : Finset K) by simp) :
            t ∈ ({(1 + r) / 2, (1 - r) / 2} : Finset K))
      rcases f with f | f <;> rcases g with g | g <;> rw [f, g] at hne ⊢ <;>
        first
        | contradiction
        | exact ⟨rs, rp⟩
        | exact ⟨by linear_combination rs, by linear_combination rp⟩
    · rintro ⟨j, k⟩
      have e : (s - t) ^ 2 = r ^ 2 := by rw [hr]; linear_combination (s + t + 1) * j - k
      have h : (s - t - r) * (s - t + r) = 0 := by linear_combination e
      rcases mul_eq_zero.mp h with h | h
      · have f : s = (1 + r) / 2 := by apply (eq_div_iff h2).mpr; linear_combination j + h
        have g : t = (1 - r) / 2 := by apply (eq_div_iff h2).mpr; linear_combination j - h
        rw [f, g]
      · have f : s = (1 - r) / 2 := by apply (eq_div_iff h2).mpr; linear_combination j + h
        have g : t = (1 + r) / 2 := by apply (eq_div_iff h2).mpr; linear_combination j - h
        rw [f, g, pair_comm]
  have vx (x : K) : (2 * x - 1) ^ 2 = 3 ↔ x = (1 + v) / 2 ∨ x = (1 - v) / 2 := by
    constructor
    · intro z
      have e : (2 * x - 1 - v) * (2 * x - 1 + v) = 0 := by linear_combination z - hv
      rcases mul_eq_zero.mp e with e | e
      · left; apply (eq_div_iff h2).mpr; linear_combination e
      · right; apply (eq_div_iff h2).mpr; linear_combination e
    · rintro (rfl | rfl) <;> field_simp <;> linear_combination hv
  have convX (h : ({ s, t } : Finset K) = {(1 + r) / 2, (1 - r) / 2}) (x : K) :
    (fix s x ∧ fix t x) ↔ x = (1 + v) / 2 ∨ x = (1 - v) / 2 :=
    (setDouble h2 h3 hs ht hne (convS.mp h)).trans (vx x)
  refine
    ⟨torsion h2, eq, fun x y ne e f => fromTwo h2 h3 ne ((eq x).mp e) ((eq y).mp f),
      ⟨r, v, hr, hv, ?_, convX⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨x, y, ne, xx, yy⟩
      exact convS.mpr (fromTwo h2 h3 ne ((eq x).mp xx) ((eq y).mp yy)).2.2
    · intro h; exact ⟨_, _, hV, (convX h _).mpr (.inl rfl), (convX h _).mpr (.inr rfl)⟩
  · intro good U cnt L e
    have nz (n : ℕ) (h : 0 < n) (j : n < p) : (n : ZMod p) ≠ 0 := fun z =>
      Nat.not_dvd_of_pos_of_lt h j ((CharP.cast_eq_zero_iff _ p n).mp z)
    have t2 : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by omega)
    have t3 : (3 : ZMod p) ≠ 0 := nz 3 (by decide) (by omega)
    have t5 : (5 : ZMod p) ≠ 0 := nz 5 (by decide) (by omega)
    have ff (i : ℕ) :
      cnt i = ((pairs (K := ZMod p)).filter (fun U => (fiber U).card = i)).card := by
      dsimp [cnt]; apply congrArg Finset.card; apply filter_congr; intro z hz
      rw [feq t2 hz]; rfl
    rw [ff, ff, ff]
    simpa only [ZMod.card, L, e] using
      counts t2 t3 t5 (by simpa only [ZMod.card] using hp)
  · decide +kernel


end LegendreAbscissaIntersections
