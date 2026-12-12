/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Counting real quadratic units by the trace

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 5-1.
-/

namespace NumberField
open Polynomial Finset
private abbrev quad (x : ℝ) :=
  IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧ (minpoly ℚ x).natDegree = 2

private noncomputable abbrev tval (s : Bool) (x : ℝ) : ℝ :=
  if s then x + x⁻¹ else x⁻¹ - x

private noncomputable abbrev polyFor (a b : ℤ) : ℤ[X] :=
  X ^ 2 + C a * X + C b

private lemma eqRoot {a b : ℤ} {x : ℝ} : aeval x (polyFor a b) = x ^ 2 + a * x + b := by
  simp [polyFor]

private lemma ctUnit {x : ℝ} (hx : 0 < x) (int : IsIntegral ℤ x) (iv : IsIntegral ℤ x⁻¹) :
    IsUnit ((minpoly ℤ x).coeff 0) := by
  obtain ⟨q, mq, rq⟩ := iv
  let _quadraticTraceReciprocal : Invertible x⁻¹ :=
    invertibleOfNonzero (inv_ne_zero hx.ne')
  have rev := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℝ) x⁻¹ q).mpr rq
  rw [invOf_eq_inv, inv_inv] at rev
  obtain ⟨g, hg⟩ :=
    minpoly.isIntegrallyClosed_dvd int (show aeval x q.reverse = 0 from rev)
  have ct := congrArg (constantCoeff (R := ℤ)) hg
  rw [map_mul, constantCoeff_apply, coeff_zero_reverse, mq.leadingCoeff] at ct
  exact isUnit_iff_dvd_one.mpr ⟨_, ct⟩

private lemma qual_of_eq {x : ℝ} (hx : 0 < x) (h1 : x < 1) (a b : ℤ)
    (unit : b = 1 ∨ b = -1) (eq : x ^ 2 + a * x + b = 0) : quad x := by
  let f := polyFor a b; have mon : f.Monic := by dsimp [f, polyFor]; monicity!
  have root : aeval x f = 0 := eqRoot.trans eq
  have int : IsIntegral ℤ x := ⟨f, mon, root⟩
  have iv : IsIntegral ℤ x⁻¹ := by
    refine ⟨polyFor (a * b) b, by dsimp [polyFor]; monicity!, ?_⟩
    change aeval (x⁻¹) _ = 0; rw [eqRoot]; push_cast; field_simp
    rcases unit with rfl | rfl <;> push_cast at eq ⊢ <;>
      first
      | linear_combination eq
      | linear_combination -eq
  have bound := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd int root) mon.ne_zero
  have dg : f.natDegree = 2 := by dsimp [f, polyFor]; compute_degree!
  rw [dg] at bound
  have lb : 2 ≤ (minpoly ℤ x).natDegree :=
    (minpoly.two_le_natDegree_iff int).mpr
      (by
        rintro ⟨z, h⟩; change (z : ℝ) = x at h
        have zz : (0 : ℤ) < z ∧ z < 1 := by
          exact_mod_cast (show (0 : ℝ) < z ∧ (z : ℝ) < 1 by rw [h]; exact ⟨hx, h1⟩)
        omega)
  refine ⟨int, iv, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int,
    (minpoly.monic int).natDegree_map]
  omega

private lemma charUnit {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    quad x ↔ ∃ (s : Bool) (z : ℤ), tval s x = z := by
  constructor
  · rintro ⟨int, iv, deg⟩
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int,
      (minpoly.monic int).natDegree_map] at deg
    obtain ⟨a, b, f⟩ :=
      isMonicOfDegree_two_iff.mp
        (show (minpoly ℤ x).IsMonicOfDegree 2 from ⟨deg, minpoly.monic int⟩)
    have rt := minpoly.aeval ℤ x; rw [f, eqRoot] at rt
    have unit := ctUnit hx int iv; rw [f] at unit
    have u : IsUnit b := by simpa using unit
    rcases Int.isUnit_iff.mp u with rfl | rfl
    · refine ⟨true, -a, ?_⟩; change x + x⁻¹ = ((-a : ℤ) : ℝ); push_cast; field_simp
      push_cast at rt; linear_combination rt
    · refine ⟨false, a, ?_⟩; change x⁻¹ - x = (a : ℝ); field_simp; push_cast at rt
      linear_combination -rt
  · rintro ⟨s, z, h⟩
    cases s with
    | false =>
      apply qual_of_eq hx h1 z (-1) (Or.inr rfl); change x⁻¹ - x = (z : ℝ) at h
      field_simp at h; push_cast; linear_combination -h
    | true =>
      apply qual_of_eq hx h1 (-z) 1 (Or.inl rfl); change x + x⁻¹ = (z : ℝ) at h
      field_simp at h; push_cast; linear_combination h

private lemma strict {x y : ℝ} (xpos : 0 < x) (xy : x < y) (y1 : y < 1) (s : Bool) :
    tval s y < tval s x := by
  have ypos := xpos.trans xy
  have prod : x * y < 1 :=
    lt_trans (mul_lt_mul_of_pos_right (xy.trans y1) ypos) (by simpa using y1)
  cases s with
  | false => change y⁻¹ - y < x⁻¹ - x; linarith [(inv_lt_inv₀ ypos xpos).mpr xy]
  | true =>
    change y + y⁻¹ < x + x⁻¹; field_simp
    nlinarith [mul_pos (sub_pos.mpr xy) (sub_pos.mpr prod)]

private lemma incompatible {x : ℝ} (hx : 0 < x) (h1 : x < 1) (m n : ℤ)
    (p : tval true x = m) (q : tval false x = n) : False := by
  change x + x⁻¹ = (m : ℝ) at p; change x⁻¹ - x = (n : ℝ) at q
  have lo : (0 : ℤ) < m - n := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) - n by linarith)
  have hi : m - n < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) - n < 2 by linarith)
  have eq := show m - n = 1 by omega
  have eq' : (m : ℝ) - n = 1 := by exact_mod_cast eq
  have half : x = 1 / 2 := by linarith
  rw [half] at p; norm_num at p
  have cmp : (4 : ℤ) < 2 * m ∧ 2 * m < 6 := by
    exact_mod_cast
      (show (4 : ℝ) < 2 * (m : ℝ) ∧ 2 * (m : ℝ) < 6 by constructor <;> linarith)
  omega

private abbrev U (a b : ℝ) :=
  { x : ℝ // x ∈ Set.Icc a b ∧ quad x }

private noncomputable def window (s : Bool) (a b : ℝ) : Finset ℤ :=
  Finset.Icc ⌈tval s b⌉ ⌊tval s a⌋

private lemma inWindow (s : Bool) (a b : ℝ) (z : ℤ) :
    z ∈ window s a b ↔ tval s b ≤ z ∧ (z : ℝ) ≤ tval s a := by
  rw [window, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private lemma dle {a b : ℝ} (pa : 0 < a) (ab : a ≤ b) (b1 : b < 1) (s : Bool) :
    tval s b ≤ tval s a := by
  rcases ab.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (strict pa h b1 s).le

private lemma cont (s : Bool) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (tval s) (Set.Icc a b) := by
  have inv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  cases s with
  | false => exact inv.sub continuousOn_id
  | true => exact continuousOn_id.add inv

private lemma windowEquiv {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) (hb : b < 1) :
    ∃ e : (↥(window true a b) ⊕ ↥(window false a b)) ≃ U a b,
      (∀ i, tval true (e (.inl i)).val = i.val) ∧
        (∀ i, tval false (e (.inr i)).val = i.val) := by
  classical
  have get (s : Bool) (i : ↥(window s a b)) :
    ∃ x : ℝ, x ∈ Set.Icc a b ∧ tval s x = i.val :=
    intermediate_value_Icc' ab (cont s ha) ((inWindow ..).mp i.property)
  choose u hu hv using get
  have good (s : Bool) (i : ↥(window s a b)) : quad (u s i) :=
    (charUnit (ha.trans_le (hu s i).1) ((hu s i).2.trans_lt hb)).mpr ⟨s, i.val, hv s i⟩
  let G (s : Bool) (i : ↥(window s a b)) : U a b := ⟨u s i, hu s i, good s i⟩
  let F : (↥(window true a b) ⊕ ↥(window false a b)) → U a b :=
    Sum.elim (G true) (G false)
  have ident (s : Bool) (x y : U a b) (h : tval s x.val = tval s y.val) : x = y := by
    apply Subtype.ext; rcases lt_trichotomy x.val y.val with lt | eq | gt
    · exact
        False.elim
          ((strict (ha.trans_le x.property.1.1) lt (y.property.1.2.trans_lt hb) s).ne
            h.symm)
    · exact eq
    · exact
        False.elim
          ((strict (ha.trans_le y.property.1.1) gt (x.property.1.2.trans_lt hb) s).ne h)
  have inj (s : Bool) : Function.Injective (G s) := by
    intro i j eq; apply Subtype.ext
    exact
      Int.cast_injective (α := ℝ)
        ((hv s i).symm.trans
          ((congrArg (fun z : U a b => tval s z.val) eq).trans (hv s j)))
  have cross (i : ↥(window true a b)) (j : ↥(window false a b)) : G true i ≠ G false j := by
    intro e
    exact
      incompatible (ha.trans_le (hu true i).1) ((hu true i).2.trans_lt hb) i.val j.val
        (hv true i) ((congrArg (fun z : U a b => tval false z.val) e).trans (hv false j))
  have fi : Function.Injective F := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (inj true h)
    · exact False.elim (cross i j h)
    · exact False.elim (cross j i h.symm)
    · exact congrArg Sum.inr (inj false h)
  have fs : Function.Surjective F := by
    intro x
    obtain ⟨s, z, t⟩ :=
      (charUnit (ha.trans_le x.property.1.1) (x.property.1.2.trans_lt hb)).mp x.property.2
    let i : ↥(window s a b) :=
      ⟨z,
        (inWindow ..).mpr
          ⟨t ▸ dle (ha.trans_le x.property.1.1) x.property.1.2 hb s,
            t ▸ dle ha x.property.1.1 (x.property.1.2.trans_lt hb) s⟩⟩
    have e : G s i = x := ident s _ _ ((hv s i).trans t.symm)
    cases s with
    | false => exact ⟨.inr i, e⟩
    | true => exact ⟨.inl i, e⟩
  exact ⟨Equiv.ofBijective F ⟨fi, fs⟩, hv true, hv false⟩

private lemma abundant (M : ℝ) (hm : 0 < M) :
    Set.Infinite {x : ℝ | 0 < x ∧ x < M ∧ quad x} := by
  let b := min (M / 2) (1 / 2 : ℝ); have bp : 0 < b := lt_min (by linarith) (by norm_num)
  have bm : b < M := (min_le_left ..).trans_lt (by linarith)
  have b1 : b < 1 := (min_le_right ..).trans_lt (by norm_num)
  let m (n : ℕ) : ℤ := ⌈tval true b⌉ + n
  have get (n : ℕ) : ∃ x : ℝ, x ∈ Set.Icc 0 b ∧ x ^ 2 - (m n : ℝ) * x + 1 = 0 := by
    have le : tval true b ≤ (m n : ℝ) := by
      dsimp [m]; push_cast
      linarith [Int.le_ceil (tval true b), Nat.cast_nonneg (α := ℝ) n]
    have v := mul_le_mul_of_nonneg_right le bp.le; change (b + b⁻¹) * b ≤ _ at v
    rw [add_mul, inv_mul_cancel₀ bp.ne'] at v
    exact
      intermediate_value_Icc' bp.le (f := fun x : ℝ => x ^ 2 - (m n : ℝ) * x + 1)
        (by fun_prop) ⟨by nlinarith, by norm_num⟩
  choose u win eq using get
  have un (n) : 0 < u n :=
    lt_of_le_of_ne (win n).1 (by intro e; have h := eq n; rw [← e] at h; norm_num at h)
  have tr (n) : tval true (u n) = (m n : ℝ) := by
    change u n + (u n)⁻¹ = _
    field_simp [(un n).ne']; linear_combination eq n
  apply Set.infinite_of_injective_forall_mem (f := u)
  · intro n k e
    have v : (m n : ℝ) = m k := (tr n).symm.trans ((congrArg (tval true) e).trans (tr k))
    have z : m n = m k := by exact_mod_cast v
    dsimp [m] at z; omega
  · intro n
    exact
      ⟨un n, (win n).2.trans_lt bm,
        (charUnit (un n) ((win n).2.trans_lt b1)).mpr ⟨true, m n, tr n⟩⟩

/-- **Real quadratic units in a closed trace window.**
Let $0<a\le b<1$. The real quadratic units $\varepsilon\in[a,b]$ of norm $1$ correspond bijectively,
via $t=\varepsilon+\varepsilon^{-1}$, to the integers $t$ with $b+1/b\le t\le a+1/a$; those of norm
$-1$ correspond, via $t=\varepsilon^{-1}-\varepsilon$, to the integers $t$ with
$1/b-b\le t\le 1/a-a$. The interval from one eighth to one half contains twelve such units, but
every interval from zero to a positive bound contains infinitely many.

Source: posed as an exercise in J. S. Milne,
[*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08,
Exercise 5-1, p. 94, with counterexamples on p. 156. The parametrization and counts are
derived here. -/
public theorem quadratic_units_in_a_real_interval_by_integral_trace (a b : ℝ) (ha : 0 < a)
    (ab : a ≤ b) (hb : b < 1) :
    let Q := fun x : ℝ => IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹ ∧ (minpoly ℚ x).natDegree = 2
    let S := fun l h : ℝ => { x : ℝ // x ∈ Set.Icc l h ∧ Q x }
    let P := Finset.Icc ⌈b + b⁻¹⌉ ⌊a + a⁻¹⌋
    let N := Finset.Icc ⌈b⁻¹ - b⌉ ⌊a⁻¹ - a⌋
    (∃ e : (↥P ⊕ ↥N) ≃ S a b,
        (∀ i,
            let x := (e (.inl i)).val
            x + x⁻¹ = i.val) ∧
          (∀ j,
            let x := (e (.inr j)).val
            x⁻¹ - x = j.val)) ∧
      Nat.card (S a b) = P.card + N.card ∧
        Nat.card (S (1 / 8) (1 / 2)) = 12 ∧
          ∀ M : ℝ, 0 < M → Set.Infinite {x : ℝ | 0 < x ∧ x < M ∧ Q x} := by
  intro Q S P N; obtain ⟨e, ep, en⟩ := windowEquiv ha ab hb
  have card (l h : ℝ) (hl : 0 < l) (lh : l ≤ h) (hh : h < 1) :
    Nat.card (U l h) = (window true l h).card + (window false l h).card := by
    obtain ⟨g, _, _⟩ := windowEquiv hl lh hh; rw [← Nat.card_congr g, Nat.card_sum]; simp
  refine ⟨⟨e, ep, en⟩, card _ _ ha ab hb, ?_, abundant⟩
  change Nat.card (U (1 / 8) (1 / 2)) = 12
  rw [card _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [window, tval, Int.card_Icc]


end NumberField
