/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Counting rational functions with prescribed poles

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 8-4.
-/
open Polynomial Finset
namespace RatFunc
variable {k : Type*} [Field k] [Fintype k]
private abbrev good (S : Finset k[X]) (n : ℕ) :=
  { a : k[X] // a.degree < n ∧ ∀ t ∈ S, ¬t ∣ a }

omit [Fintype k] in
private lemma finiteGood [Finite k] (S : Finset k[X]) (n : ℕ) : Finite (good S n) := by
  let e := degreeLTEquiv k n
  apply
    Finite.of_injective
      (fun a : good S n => e ⟨a.val, Polynomial.mem_degreeLT.mpr a.prop.1⟩)
  exact fun _ _ h =>
    Subtype.ext (congrArg (fun x : Polynomial.degreeLT k n => x.val) (e.injective h))

private lemma goodCount (S : Finset k[X]) (mon : ∀ t ∈ S, t.Monic)
    (irr : ∀ t ∈ S, Irreducible t) (n : ℕ) (bn : (∑ t ∈ S, t.natDegree) ≤ n) :
    (Nat.card (good S n) : ℚ) =
      (Fintype.card k : ℚ) ^ n * ∏ t ∈ S, (1 - ((Fintype.card k : ℚ) ^ t.natDegree)⁻¹) := by
  classical
    induction S using Finset.induction_on generalizing n with
  |
    empty =>
    let e : good (∅ : Finset k[X]) n ≃ Polynomial.degreeLT k n :=
      Equiv.subtypeEquivRight fun a => by simp [Polynomial.mem_degreeLT]
    rw [Nat.card_congr (e.trans (degreeLTEquiv k n).toEquiv), Nat.card_fun, Nat.card_fin,
      prod_empty, mul_one, Nat.cast_pow, Nat.card_eq_fintype_card]
  | @insert t S ts ih =>
    have tm := mon t (mem_insert_self ..); have ti := irr t (mem_insert_self ..)
    have monS := fun q (h : q ∈ S) => mon q (mem_insert_of_mem h)
    have irrS := fun q (h : q ∈ S) => irr q (mem_insert_of_mem h)
    rw [sum_insert ts] at bn; let d := t.natDegree; have dn : d ≤ n := by omega
    let W := good S n; let Y := { a : W // t ∣ a.val }; let N := { a : W // ¬t ∣ a.val }
    let no : N ≃ good (insert t S) n :=
      {
        toFun := fun a =>
          ⟨a.val.val, a.val.2.1, by
            simpa only [Finset.forall_mem_insert] using And.intro a.2 a.val.2.2⟩,
        invFun := fun a =>
          ⟨⟨a.val, a.2.1, fun _ h => a.2.2 _ (mem_insert_of_mem h)⟩,
            a.2.2 t (mem_insert_self ..)⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have size (b : k[X]) : (t * b).degree < n ↔ b.degree < (n - d : ℕ) := by
      by_cases z : b = 0
      · simp [z]
      rw [degree_mul, degree_eq_natDegree tm.ne_zero, degree_eq_natDegree z, ←
        Nat.cast_add, Nat.cast_lt, Nat.cast_lt]
      change d + b.natDegree < n ↔ _; omega
    have nd (q : k[X]) (hq : q ∈ S) : ¬q ∣ t := fun h =>
      ts
        ((Polynomial.eq_of_monic_of_associated (monS q hq) tm
            ((irrS q hq).associated_of_dvd ti h)) ▸
          hq)
    have tests (b : k[X]) : (∀ q ∈ S, ¬q ∣ t * b) ↔ ∀ q ∈ S, ¬q ∣ b := by
      refine ⟨fun H q hq qb => H q hq (dvd_mul_of_dvd_right qb _), ?_⟩; intro H q hq qb
      exact H q hq (((irrS q hq).prime.dvd_mul.mp qb).resolve_left (nd q hq))
    let yes (b : good S (n - d)) : Y :=
      ⟨⟨t * b.val, (size b.val).mpr b.2.1, (tests b.val).mpr b.2.2⟩, dvd_mul_right ..⟩
    have bij : Function.Bijective yes := by
      refine
        ⟨fun i j h =>
          Subtype.ext (mul_left_cancel₀ tm.ne_zero (congrArg (fun v : Y => v.val.val) h)),
          ?_⟩
      intro u; obtain ⟨b, hb⟩ := u.2; change u.val.val = t * b at hb
      refine
        ⟨⟨b, (size b).mp (hb ▸ u.val.2.1), (tests b).mp (hb ▸ u.val.2.2)⟩,
          Subtype.ext (Subtype.ext hb.symm)⟩
    have fw := finiteGood S n
    have parts := Nat.card_congr (Equiv.sumCompl (fun a : W => t ∣ a.val))
    rw [Nat.card_sum] at parts; change Nat.card Y + Nat.card N = Nat.card W at parts
    rw [← Nat.card_congr (Equiv.ofBijective yes bij), Nat.card_congr no] at parts
    have partCount :
      (Nat.card (good S (n - d)) : ℚ) + Nat.card (good (insert t S) n) = Nat.card W := by
      exact_mod_cast parts
    rw [ih monS irrS (n - d) (by dsimp [d]; omega),
      show (Nat.card W : ℚ) = _ from ih monS irrS n (by omega)] at partCount
    rw [prod_insert ts]; let q : ℚ := Fintype.card k
    have qn : q ≠ 0 := by dsimp [q]; positivity
    have ep : q ^ n = q ^ (n - d) * q ^ d := by rw [← pow_add, Nat.sub_add_cancel dn]
    change _ = q ^ n * ((1 - (q ^ d)⁻¹) * _)
    change q ^ (n - d) * _ + _ = q ^ n * _ at partCount
    let a := ∏ t ∈ S, (1 - ((Fintype.card k : ℚ) ^ t.natDegree)⁻¹)
    change _ = q ^ n * ((1 - (q ^ d)⁻¹) * a)
    change q ^ (n - d) * a + _ = q ^ n * a at partCount; rw [ep] at partCount ⊢
    rw [show
        q ^ (n - d) * q ^ d * ((1 - (q ^ d)⁻¹) * a) =
          q ^ (n - d) * q ^ d * a - q ^ (n - d) * a
        by
    field_simp]
    linarith

private noncomputable abbrev den (S : Finset k[X]) (e : k[X] → ℕ) :=
  ∏ t ∈ S, t ^ (e t)

omit [Fintype k] in
private lemma copTests (S : Finset k[X]) (e : k[X] → ℕ) (pos : ∀ t ∈ S, 0 < e t)
    (irr : ∀ t ∈ S, Irreducible t) (b : k[X]) : IsCoprime b (den S e) ↔ ∀ t ∈ S, ¬t ∣ b := by
  rw [den, IsCoprime.prod_right_iff]
  exact
    forall_congr' fun t =>
      forall_congr' fun ht =>
        (IsCoprime.pow_right_iff (pos t ht)).trans
          (isCoprime_comm.trans (irr t ht).coprime_iff_not_dvd)

private noncomputable abbrev frac (k : Type*) [Field k] (a b : k[X]) : RatFunc k :=
  algebraMap k[X] _ a / algebraMap k[X] _ b

omit [Fintype k] in
private lemma reduced {a b : k[X]} (m : b.Monic) (h : IsCoprime a b) :
    (frac k a b).num = a ∧ (frac k a b).denom = b := by
  classical
  let z := frac k a b
  have eq := (num_mul_eq_mul_denom_iff (x := z) (p := a) m.ne_zero).mpr rfl
  have db : z.denom ∣ b := denom_div_dvd a b
  have bd : b ∣ z.denom := h.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  have same : z.denom = b :=
    Polynomial.eq_of_monic_of_associated (monic_denom z) m (associated_of_dvd_dvd db bd)
  exact ⟨mul_right_cancel₀ m.ne_zero (by simpa only [same] using eq), same⟩

private abbrev bounded (b : k[X]) (n : ℕ) :=
  { z : RatFunc k // z.denom = b ∧ z.num.degree < n }

private noncomputable def entries (S : Finset k[X]) (e : k[X] → ℕ)
    (pos : ∀ t ∈ S, 0 < e t) (irr : ∀ t ∈ S, Irreducible t) (mon : (den S e).Monic)
    (n : ℕ) : good S n ≃ bounded (den S e) n
    where
  toFun
    a :=
    ⟨frac k a.val _, (reduced mon ((copTests S e pos irr _).mpr a.2.2)).2, by
      rw [(reduced mon ((copTests S e pos irr _).mpr a.2.2)).1]; exact a.2.1⟩
  invFun
    z :=
    ⟨z.val.num, z.2.2,
      (copTests S e pos irr _).mp (by simpa only [z.2.1] using isCoprime_num_denom z.val)⟩
  left_inv a := Subtype.ext (reduced mon ((copTests S e pos irr _).mpr a.2.2)).1
  right_inv
    z :=
    Subtype.ext
      (by
        change frac k z.val.num _ = z.val
        exact (congrArg (frac k z.val.num) z.2.1.symm).trans (num_div_denom _))

private lemma exactCount (S : Finset k[X]) (e : k[X] → ℕ) (hpos : ∀ t ∈ S, 0 < e t)
    (hm : ∀ t ∈ S, t.Monic) (hi : ∀ t ∈ S, Irreducible t) (h : ℕ) :
    let B := den S e
    let d := B.natDegree + h
    let q : ℚ := Fintype.card k
    (Nat.card { z : RatFunc k // z.denom = B ∧ z.intDegree.toNat = h } : ℚ) =
      q ^ (d + 1) * (∏ t ∈ S, (1 - (q ^ t.natDegree)⁻¹)) *
        (if h = 0 then 1 else 1 - q⁻¹) := by
  classical
  intro B d q; have bm : B.Monic := monic_prod_of_monic _ _ fun i he => (hm i he).pow _
  have db : B.natDegree = ∑ t ∈ S, t.natDegree * e t := by
    dsimp only [B, den]
    rw [natDegree_prod _ _ (fun t he => pow_ne_zero _ (hm t he).ne_zero)]
    simp [natDegree_pow, mul_comm]
  have sm : ∑ t ∈ S, t.natDegree ≤ d := by
    dsimp [d]; rw [db]
    apply le_trans _ (Nat.le_add_right _ _)
    exact sum_le_sum fun i he => Nat.le_mul_of_pos_right _ (hpos i he)
  let X := { z : RatFunc k // z.denom = B ∧ z.intDegree.toNat = h }
  let U := bounded B (d + 1); let T := bounded B d
  let prod : ℚ := ∏ t ∈ S, (1 - (q ^ t.natDegree)⁻¹)
  have count (n : ℕ) (nz : n ≥ ∑ t ∈ S, t.natDegree) :
    (Nat.card (bounded B n) : ℚ) = q ^ n * prod := by
    rw [← Nat.card_congr (entries S e hpos hi bm n)]; exact goodCount S hm hi n nz
  have fin : Finite U := (entries S e hpos hi bm (d + 1)).finite_iff.mp (finiteGood S _)
  have crit (z : RatFunc k) (eq : z.denom = B) :
    z.intDegree.toNat = h ↔
      z.num.degree < (d + 1 : ℕ) ∧ (h = 0 ∨ ¬z.num.degree < (d : ℕ)) := by
    dsimp only [RatFunc.intDegree]; rw [eq]; dsimp only [d]; by_cases zero : z.num = 0
    · rw [zero]; simp only [natDegree_zero, degree_zero]
      have z0 (j : ℕ) : (⊥ : WithBot ℕ) < ↑j := WithBot.bot_lt_coe _
      simp [z0, eq_comm]
    · rw [degree_eq_natDegree zero, Nat.cast_lt, Nat.cast_lt]; omega
  by_cases z : h = 0
  · have eq : X ≃ U :=
      Equiv.subtypeEquivRight fun x => by
        apply and_congr_right; intro ex; rw [crit x ex]
        simp only [z, true_or, and_true]
    rw [Nat.card_congr eq, count _ (by omega)]; simp [z, prod]
  · let low (u : U) := u.val.num.degree < (d : ℕ)
    let eL : { u : U // low u } ≃ T :=
      { toFun := fun u => ⟨u.val.val, u.val.2.1, u.2⟩,
        invFun := fun v =>
          ⟨⟨v.val, v.2.1, v.2.2.trans (by exact_mod_cast Nat.lt_succ_self d)⟩, v.2.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    let eH : { u : U // ¬low u } ≃ X :=
      {
        toFun := fun u =>
          ⟨u.val.val, u.val.2.1, (crit _ u.val.2.1).mpr ⟨u.val.2.2, Or.inr u.2⟩⟩,
        invFun := fun v =>
          ⟨⟨v.val, v.2.1, ((crit _ v.2.1).mp v.2.2).1⟩,
            (((crit _ v.2.1).mp v.2.2).2.resolve_left z)⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have sum := Nat.card_congr (Equiv.sumCompl low)
    rw [Nat.card_sum, Nat.card_congr eL, Nat.card_congr eH] at sum
    have eq : (Nat.card T : ℚ) + Nat.card X = Nat.card U := by exact_mod_cast sum
    rw [count _ sm, count _ (by omega)] at eq; change (Nat.card X : ℚ) = _
    simp only [z, ite_false, pow_succ]; change _ = q ^ d * q * prod * (1 - q⁻¹)
    have nz : q ≠ 0 := by dsimp [q]; positivity
    rw [show q ^ d * q * prod * (1 - q⁻¹) = q ^ (d + 1) * prod - q ^ d * prod by
        rw [pow_succ]; field_simp]
    linarith

/-- **The number of rational functions with prescribed exact poles.**
Let $k$ have $q$ elements, $B=\prod_v \pi_v^{e_v}$ a monic polynomial with distinct monic
irreducible $\pi_v$ and $e_v>0$, and $h\ge0$, so $d=\deg B+h$. The rational functions $f\in k(x)$
with reduced denominator $B$ and pole order $h$ at infinity number
$q^{d+1}\prod_v(1-q^{-\deg\pi_v})$, times $1-q^{-1}$ if $h>0$. For instance, over $\mathbb F_3$ with
$B=x^2(x^2+1)$ and $h=1$ there are $288$. This counts functions, not their classes modulo
multiplication by constants.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 8-4, p. 152, with Milne’s solution on pp. 158–159. The exercise identifies the normalized orders and proves the product formula; the exact-pole count is derived here.
-/
public theorem rational_function_exact_pole_divisor_count (k : Type*) [Field k]
    [Fintype k] (S : Finset k[X]) (e : k[X] → ℕ) (h : ℕ) (pos : ∀ t ∈ S, 0 < e t)
    (hm : ∀ t ∈ S, t.Monic) (hi : ∀ t ∈ S, Irreducible t) :
    let B := ∏ t ∈ S, t ^ (e t)
    let q : ℚ := Fintype.card k
    let d := B.natDegree + h
    (Nat.card { z : RatFunc k // z.denom = B ∧ z.intDegree.toNat = h } : ℚ) =
        q ^ (d + 1) * (∏ t ∈ S, (1 - (q ^ t.natDegree)⁻¹)) *
          (if h = 0 then 1 else 1 - q⁻¹) ∧
      Nat.card
          { z : RatFunc (ZMod 3) //
            z.denom = Polynomial.X ^ 2 * (Polynomial.X ^ 2 + 1) ∧
              (RatFunc.intDegree (K := ZMod 3) z).toNat = 1 } =
        288 := by
  classical
  intro B q d; refine ⟨exactCount S e pos hm hi h, ?_⟩
  let x := (Polynomial.X : (ZMod 3)[X]); let y := x ^ 2 + 1
  let s : Finset ((ZMod 3)[X]) := { x, y }
  let v (f : (ZMod 3)[X]) := if f = x then 2 else 1
  have dx : x.natDegree = 1 := natDegree_X
  have dy : y.natDegree = 2 := by dsimp [y, x]; compute_degree!
  have ne : x ≠ y := fun e => by have := congrArg natDegree e; omega
  have ir : Irreducible y := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [dy]; decide
    · intro i; change (x ^ 2 + 1).eval i ≠ 0
      simp only [x, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      exact (by decide +kernel : ∀ j : ZMod 3, j ^ 2 + 1 ≠ 0) i
  have ps (f) (hf : f ∈ s) : 0 < v f := by dsimp only [v]; split <;> decide
  have ms (f) (hf : f ∈ s) : f.Monic := by
    rcases Finset.mem_insert.mp hf with rfl | e
    · exact monic_X
    · rw [Finset.mem_singleton.mp e]; dsimp [y, x]; monicity!
  have ins (f) (hf : f ∈ s) : Irreducible f := by
    rcases Finset.mem_insert.mp hf with rfl | e
    · exact irreducible_X
    · exact Finset.mem_singleton.mp e ▸ ir
  have ex := exactCount s v ps ms ins 1
  have be : den s v = x ^ 2 * y := by simp [den, s, v, ne, ne.symm]
  have deg : (x ^ 2 * y).natDegree = 4 := by
    rw [natDegree_mul (pow_ne_zero _ (by exact Polynomial.X_ne_zero))
        (ms y (by simp [s])).ne_zero,
      natDegree_pow, dx, dy]
  dsimp only at ex; rw [be, deg] at ex; norm_num [s, ne, dx, dy, ZMod.card] at ex
  exact_mod_cast ex


end RatFunc
