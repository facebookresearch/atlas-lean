/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TopologicalRNAStructures
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# RNA shape decomposition: enumeration

For `1 ≤ r`, `gf_decorations` counts an exterior secondary structure and, at each shape arc,
a stem and two secondary intervals. This counts decorations, not RNA structures directly:
`shape_identity_of_fiber_equivs` transfers the count given a bijection between the two classes
at each fixed vertex count and arc count.

## References

* [T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*
  (§3, Theorem 7 and Corollaries 1–2; §9, equation (18))][LiReidys2016Statistics].
-/

@[expose] public section

/-! ### Counting finite fibers with two nonnegative weights -/

open Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition
namespace Enumeration
noncomputable section

/-- The two exponents, for vertices and arcs. -/
abbrev Degree := Fin 2 →₀ ℕ
/-- Rational formal series in the two weights. -/
abbrev Series := MvPowerSeries (Fin 2) ℚ
/-- Objects of weight exactly `e`. -/
abbrev Fiber {α : Type} (w : α → Degree) (e : Degree) := {a // w a = e}

/-- A class of objects with finitely many representatives of each bidegree. -/
structure Graded where
  /-- The underlying objects. -/
  obj : Type
  /-- The vertex and arc degrees of an object. -/
  wt : obj → Degree
  /-- There are only finitely many objects of any specified degree. -/
  finite : ∀ e, Finite (Fiber wt e)

attribute [instance] Graded.finite

/-- Count actual objects of each bidegree. -/
def gf (A : Graded) : Series := fun e => (Nat.card (Fiber A.wt e) : ℚ)

/-- Split a product fiber along the finite antidiagonal of its weight. -/
def prodEquiv (A B : Graded) (e : Degree) :
    Fiber (fun x : A.obj × B.obj => A.wt x.1 + B.wt x.2) e ≃
      Σ p : ↥(antidiagonal e), Fiber A.wt p.val.1 × Fiber B.wt p.val.2 where
  toFun x := ⟨⟨(A.wt x.1.1, B.wt x.1.2), mem_antidiagonal.mpr x.2⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  invFun := fun ⟨p, a, b⟩ => ⟨(a.1, b.1), by
    change A.wt a.1 + B.wt b.1 = e
    rw [a.2, b.2]; exact mem_antidiagonal.mp p.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨u, v⟩, h⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩
    change A.wt a = u at ha
    change B.wt b = v at hb
    subst u; subst v; rfl

/-- Ordered pairs with componentwise additive weights. -/
def prod (A B : Graded) : Graded where
  obj := A.obj × B.obj
  wt x := A.wt x.1 + B.wt x.2
  finite e := Finite.of_equiv _ (prodEquiv A B e).symm

/-- Counting ordered pairs gives the product of the two series. -/
lemma gf_prod (A B : Graded) : gf (prod A B) = gf A * gf B := by
  ext e
  rw [MvPowerSeries.coeff_mul]
  change (Nat.card (Fiber (fun x : A.obj × B.obj => A.wt x.1 + B.wt x.2) e) : ℚ) = _
  rw [Nat.card_congr (prodEquiv A B e), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul]
  exact sum_coe_sort (antidiagonal e) (fun p => MvPowerSeries.coeff p.1 (gf A) *
    MvPowerSeries.coeff p.2 (gf B))

/-- One object of the prescribed bidegree. -/
def atom (d : Degree) : Graded := ⟨Unit, fun _ => d, fun _ => inferInstance⟩

/-- A single object contributes one monomial. -/
lemma gf_atom (d : Degree) : gf (atom d) = MvPowerSeries.monomial d 1 := by
  ext e
  rw [MvPowerSeries.coeff_monomial]
  change (Nat.card {x : Unit // d = e} : ℚ) = _
  by_cases h : e = d
  · subst e
    simp
  · have hempty : IsEmpty {x : Unit // d = e} := ⟨fun x => h x.2.symm⟩
    simp [h]

/-- Ordered tuples, with their sum of weights. -/
def tuple (A : Graded) : ℕ → Graded
  | 0 => atom 0
  | k + 1 => prod A (tuple A k)

/-- Ordered tuples of length `k` are counted by the `k`th power. -/
lemma gf_tuple (A : Graded) (k : ℕ) : gf (tuple A k) = gf A ^ k := by
  induction k with
  | zero => simp [tuple, gf_atom, MvPowerSeries.monomial_zero_eq_C]
  | succ k ih => rw [tuple, gf_prod, ih, pow_succ']

/-- Only finitely many length indices can contribute to a given bidegree. -/
def sigmaFiber (C : ℕ → Graded) (bound : ∀ k (x : (C k).obj), k ≤ (C k).wt x 1)
    (e : Degree) : Fiber (fun x : Σ k, (C k).obj => (C x.1).wt x.2) e ≃
        Σ k : Fin (e 1 + 1), Fiber (C k).wt e where
  toFun := fun ⟨⟨k, x⟩, h⟩ => ⟨⟨k, by
    have hle := bound k x
    change (C k).wt x = e at h
    rw [h] at hle
    omega⟩, ⟨x, h⟩⟩
  invFun := fun ⟨k, x⟩ => ⟨⟨k, x.1⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A disjoint union over lengths bounded by the arc degree. -/
def sumClass (C : ℕ → Graded) (bound : ∀ k (x : (C k).obj), k ≤ (C k).wt x 1) : Graded where
  obj := Σ k, (C k).obj
  wt x := (C x.1).wt x.2
  finite e := Finite.of_equiv _ (sigmaFiber C bound e).symm

/-- At fixed bidegree the disjoint union only uses indices up to the arc degree. -/
lemma coeff_sumClass (C : ℕ → Graded) (bound : ∀ k (x : (C k).obj), k ≤ (C k).wt x 1)
    (e : Degree) : MvPowerSeries.coeff e (gf (sumClass C bound)) =
      ∑ k ∈ range (e 1 + 1), MvPowerSeries.coeff e (gf (C k)) := by
  change (Nat.card (Fiber (fun x : Σ k, (C k).obj => (C x.1).wt x.2) e) : ℚ) = _
  rw [Nat.card_congr (sigmaFiber C bound e), Nat.card_sigma, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Every component of an object in this class consumes at least one arc. -/
def Positive (A : Graded) := ∀ x, 1 ≤ A.wt x 1

/-- Each positive-weight slot uses at least one arc. -/
lemma tuple_bound {A : Graded} (h : Positive A) : ∀ k (x : (tuple A k).obj), k ≤ (tuple A k).wt x 1
  | 0, _ => Nat.zero_le _
  | k + 1, x => by
    change k + 1 ≤ A.wt x.1 1 + (tuple A k).wt x.2 1
    have h₁ := h x.1
    have h₂ := tuple_bound h k x.2
    omega

private lemma empty_coeff {A : Graded} {e : Degree} (h : ∀ a, A.wt a ≠ e) :
    MvPowerSeries.coeff e (gf A) = 0 := by
  have hempty : IsEmpty (Fiber A.wt e) := ⟨fun x => h x.val x.property⟩
  change (Nat.card (Fiber A.wt e) : ℚ) = 0
  exact_mod_cast (@Nat.card_of_isEmpty _ hempty)

/-- There is no object of bidegree zero when every object has an arc. -/
lemma cc_positive {A : Graded} (h : Positive A) : (gf A).constantCoeff = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply empty_coeff
  intro a ha
  have h₁ := h a
  simp [ha] at h₁

/-- Substitution reduces to a finite sum bounded by the requested arc count. -/
lemma coeff_subst_range (A : Graded) (h : Positive A) (s : PowerSeries ℚ) (e : Degree) :
    MvPowerSeries.coeff e (s.subst (gf A)) =
      ∑ k ∈ range (e 1 + 1), PowerSeries.coeff k s * MvPowerSeries.coeff e (gf A ^ k) := by
  rw [PowerSeries.coeff_subst (.of_constantCoeff_zero (cc_positive h))]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hnot
  have hgt : e 1 < k := by simpa using hnot
  apply hk
  change PowerSeries.coeff k s * MvPowerSeries.coeff e (gf A ^ k) = 0
  rw [← gf_tuple, empty_coeff, mul_zero]
  intro a ha
  have hle := tuple_bound h k a
  rw [ha] at hle
  omega

/-- Variable-length ordered tuples of objects of positive arc degree. -/
def seq (A : Graded) (h : Positive A) : Graded := sumClass (tuple A) (tuple_bound h)

/-- The series for a sequence is the geometric series of its entries. -/
lemma gf_seq (A : Graded) (h : Positive A) : gf (seq A h) = (1 - gf A)⁻¹ := by
  have hs : PowerSeries.HasSubst (gf A) := .of_constantCoeff_zero (cc_positive h)
  have he : gf (seq A h) = (PowerSeries.mk (1 : ℕ → ℚ)).subst (gf A) := by
    ext e
    rw [seq, coeff_sumClass, coeff_subst_range _ h]
    simp [gf_tuple]
  apply (MvPowerSeries.eq_inv_iff_mul_eq_one (by simp [cc_positive h])).mpr
  rw [he]
  have hm := congrArg (PowerSeries.substAlgHom (R := ℚ) hs) (PowerSeries.mk_one_mul_one_sub_eq_one
    ℚ)
  simpa only [map_one, map_sub, map_mul, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom]
    using hm

/-- Remove all objects of bidegree zero. -/
def nonzero (A : Graded) : Graded where
  obj := {a : A.obj // A.wt a ≠ 0}
  wt x := A.wt x.val
  finite e := Finite.of_injective (fun x => (⟨x.val.val, x.property⟩ : Fiber A.wt e))
    (by intro x y h; exact Subtype.ext (Subtype.ext ((Subtype.mk.inj h) : x.val.val = y.val.val)))

/-- Removing objects of bidegree zero subtracts the constant term. -/
lemma gf_nonzero (A : Graded) : gf (nonzero A) = gf A - MvPowerSeries.C (gf A).constantCoeff := by
  classical
  ext e
  rw [map_sub, MvPowerSeries.coeff_C]
  by_cases he : e = 0
  · subst e
    rw [ite_eq_left rfl, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, sub_self]
    exact empty_coeff (fun a => a.2)
  · rw [ite_eq_right he, sub_zero]
    apply congrArg Nat.cast
    exact Nat.card_congr {
      toFun := fun x => (⟨x.val.val, x.property⟩ : Fiber A.wt e)
      invFun := fun x => ⟨⟨x.val, by rw [x.property]; exact he⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A finite label type, with zero weight for every label. -/
def labels (T : Type) [Finite T] : Graded := ⟨T, fun _ => 0, fun _ => inferInstance⟩

/-- Unweighted labels contribute their cardinality as a constant. -/
lemma gf_labels (T : Type) [Finite T] : gf (labels T) = MvPowerSeries.C (Nat.card T : ℚ) := by
  ext e
  rw [MvPowerSeries.coeff_C]
  by_cases he : e = 0
  · subst e
    change (Nat.card {x : T // (0 : Degree) = 0} : ℚ) = _
    simp
  · rw [ite_eq_right he]
    exact empty_coeff (fun _ => Ne.symm he)

/-- Choose a label of arity `k` and decorate its `k` ordered slots. -/
def choice (T : ℕ → Type) [∀ k, Finite (T k)] (A : Graded) (h : Positive A) : Graded :=
  sumClass (fun k => prod (labels (T k)) (tuple A k))
    (fun k x => by simpa only [prod, labels, zero_add] using tuple_bound h k x.2)

/-- Label choice and independent slot decoration give power-series substitution. -/
lemma gf_choice (T : ℕ → Type) [∀ k, Finite (T k)] (A : Graded) (h : Positive A) :
    gf (choice T A h) = (PowerSeries.mk fun k => (Nat.card (T k) : ℚ)).subst (gf A) := by
  ext e
  rw [choice, coeff_sumClass, coeff_subst_range _ h]
  simp only [gf_prod, gf_tuple, gf_labels, MvPowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

end
end Enumeration
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition

/-! ### The graded decorations of an RNA shape -/

open Domains.Biology.ComputationalBiology.TopologicalRNAStructures MetaMathlibExt Finset
namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition
open Enumeration
noncomputable section

/-- Structures of the specified genus and bidegree satisfying both length bounds. -/
abbrev RNA (g lam r : ℕ) (e : Degree) := {σ : PartialChordDiagram (e 0) //
  σ.genus = g ∧ IsStructure lam r σ ∧ σ.arcCount = e 1}

/-- Forget an explicitly repeated weight index. -/
def forgetDegree (T : Degree → Type) (e : Degree) : Fiber (Sigma.fst (β := T)) e ≃ T e where
  toFun := fun ⟨⟨_, x⟩, h⟩ => h ▸ x
  invFun x := ⟨⟨e, x⟩, rfl⟩
  left_inv := by rintro ⟨⟨d, x⟩, h⟩; change d = e at h; subst e; rfl
  right_inv _ := rfl

/-- The graded class of all such structures, graded by vertices and arcs. -/
def diagrams (g lam r : ℕ) : Graded where
  obj := Σ e, RNA g lam r e
  wt := Sigma.fst
  finite e := Finite.of_equiv _ (forgetDegree _ e).symm

/-- Counting these graded objects recovers the original bivariate generating function. -/
lemma gf_diagrams (g lam r : ℕ) : gf (diagrams g lam r) = genFun g lam r := by
  classical
  ext e
  rw [coeff_genFun]
  change (Nat.card (Fiber (Sigma.fst (β := RNA g lam r)) e) : ℚ) = _
  let fintypeRNA : Fintype (RNA g lam r e) := Fintype.ofFinite _
  rw [Nat.card_congr (forgetDegree ..), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- One physical arc, with its two endpoint vertices. -/
def arc : Graded := atom (Finsupp.single 0 2 + Finsupp.single 1 1)

/-- A single arc contributes positively to the arc degree. -/
lemma arc_pos : Positive arc := by intro x; simp [arc, atom]

/-- A single arc has weight `x²y`. -/
lemma gf_arc : gf arc = (arcMonomial : Series) := by
  simp only [arc, gf_atom, arcMonomial, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
    MvPolynomial.coe_X]
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]

/-- A ladder consists of the required initial `r` arcs and an arbitrary extension of arcs. -/
def ladder (r : ℕ) := prod (tuple arc r) (seq arc arc_pos)

/-- A ladder has an obligatory segment of length `r` and an arbitrary extension. -/
lemma gf_ladder (r : ℕ) : gf (ladder r) = (arcMonomial : Series) ^ r * (1 - (arcMonomial
    : Series))⁻¹ := by
  rw [ladder, gf_prod, gf_tuple, gf_seq, gf_arc]

/-- A ladder with a positive mandatory length contains an arc. -/
lemma ladder_pos {r : ℕ} (hr : 1 ≤ r) : Positive (ladder r) := by
  intro x
  change 1 ≤ ((tuple arc r).wt x.1) 1 + _
  exact (hr.trans (tuple_bound arc_pos r x.1)).trans (Nat.le_add_right ..)

/-- The two interval slots of an inflated shape arc, in backbone order. -/
def intervals (lam r : ℕ) := prod (diagrams 0 lam r) (diagrams 0 lam r)

/-- A pair of separating intervals, at least one of which has a vertex. -/
def separator (lam r : ℕ) := nonzero (intervals lam r)

/-- Two independent secondary intervals give the square of the secondary series. -/
lemma gf_intervals (lam r : ℕ) : gf (intervals lam r) = genFun 0 lam r ^ 2 := by
  rw [intervals, gf_prod, gf_diagrams, sq]

/-- Exactly one pair of secondary intervals has weight zero. -/
lemma gf_separator (lam r : ℕ) : gf (separator lam r) = genFun 0 lam r ^ 2 - 1 := by
  rw [separator, gf_nonzero, gf_intervals, map_pow, constantCoeff_genFun]
  simp

/-- A product has positive arc degree when its first factor does. -/
lemma prod_pos {A : Graded} (h : Positive A) (B : Graded) : Positive (prod A B) :=
  fun x => (h x.1).trans (Nat.le_add_right ..)

/-- A stem consists of an initial ladder followed by a sequence of ladders, each carrying
its own nonempty pair of separating intervals. -/
def stem (lam r : ℕ) (hr : 1 ≤ r) := prod (ladder r)
  (seq (prod (ladder r) (separator lam r)) (prod_pos (ladder_pos hr) _))

/-- A decorated shape arc carries its stem and the intervals before its two endpoint blocks. -/
def StemDec (lam r : ℕ) (hr : 1 ≤ r) := prod (stem lam r hr) (intervals lam r)

/-- Every decorated stem has positive arc degree. -/
lemma stemDec_pos (lam r : ℕ) (hr : 1 ≤ r) : Positive (StemDec lam r hr) :=
  prod_pos (prod_pos (ladder_pos hr) _) _

/-- The generating function of a stem with two exterior intervals is the shape argument. -/
lemma gf_stemDec (lam r : ℕ) (hr : 1 ≤ r) : gf (StemDec lam r hr) = shapeArgument lam r := by
  simp only [StemDec, stem, gf_prod, gf_seq, gf_ladder, gf_intervals, gf_separator,
    shapeArgument, MvPolynomial.coe_pow]
  let t : Series := arcMonomial
  let D := genFun 0 lam r
  let K := t ^ r * (1 - t)⁻¹
  have ht : t.constantCoeff = 0 := by simp [t, arcMonomial]
  have ht' : (1 - t).constantCoeff ≠ 0 := by simp [ht]
  have hK : K * (1 - t) = t ^ r := by rw [← MvPowerSeries.eq_mul_inv_iff_mul_eq ht']
  have hK0 : K.constantCoeff = 0 := by simp [K, ht, zero_pow (by omega : r ≠ 0)]
  have h₁ : (1 - K * (D^2 - 1)).constantCoeff ≠ 0 := by simp [hK0]
  have h₂ : (1 - t - t ^ r * (D^2 - 1)).constantCoeff ≠ 0 := by
    simp [ht, zero_pow (by omega : r ≠ 0)]
  change K * (1 - K * (D ^ 2 - 1))⁻¹ * D ^ 2 = t ^ r * D ^ 2 * (1 - t - t ^ r * (D ^ 2 - 1))⁻¹
  apply (MvPowerSeries.eq_mul_inv_iff_mul_eq h₂).mpr
  have hd : 1 - t - t ^ r * (D ^ 2 - 1) = (1 - t) * (1 - K * (D ^ 2 - 1)) := by
    linear_combination (D ^ 2 - 1) * hK
  rw [hd, ← hK]
  linear_combination K * D ^ 2 * (1 - t) * MvPowerSeries.inv_mul_cancel _ h₁

/-- Actual linear shapes of the specified genus, with their original endpoint labeling. -/
abbrev Shape (g m : ℕ) := {σ : PartialChordDiagram (2 * m) // IsShape σ ∧ σ.genus = g}

private lemma card_shape (g m : ℕ) : Nat.card (Shape g m) = shapeCount g m := by
  classical
  let fintypeShape : Fintype (Shape g m) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- An exterior interval followed by a choice of shape and one stem decoration per shape arc. -/
def decorations (g lam r : ℕ) (hr : 1 ≤ r) := prod (diagrams 0 lam r)
  (choice (Shape g) (StemDec lam r hr) (stemDec_pos lam r hr))

/-- The sum over all decorated shapes, counting vertices and arcs. -/
theorem gf_decorations (g lam r : ℕ) (hr : 1 ≤ r) : gf (decorations g lam r hr) =
    genFun 0 lam r * (shapeSeries g).subst (shapeArgument lam r) := by
  rw [decorations, gf_prod, gf_diagrams, gf_choice, gf_stemDec]
  simp only [card_shape, shapeSeries]

/-- A bijection at each bidegree suffices; no further formal-series calculation is needed. -/
theorem shape_identity_of_fiber_equivs {g lam r : ℕ} (hr : 1 ≤ r)
    (E : ∀ e, RNA g lam r e ≃ Fiber (decorations g lam r hr).wt e) :
    genFun g lam r = genFun 0 lam r * (shapeSeries g).subst (shapeArgument lam r) := by
  rw [← gf_decorations _ _ _ hr, ← gf_diagrams]
  ext e
  apply congrArg Nat.cast
  exact Nat.card_congr ((forgetDegree _ e).trans (E e))

end
end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition

/-! ### Interval words between consecutive arcs of a stem -/

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.StemWord

variable {α : Type}

/-- Extra arcs of the first ladder, then one separator and a count of extra arcs per next ladder. -/
abbrev Code (α : Type) := ℕ × List (α × ℕ)

/-- Read the pairs of gaps from outside to inside. `none` means both gaps are empty. -/
def parse : List (Option α) → Code α
  | [] => (0, [])
  | none :: xs => let d := parse xs; (d.1 + 1, d.2)
  | some a :: xs => let d := parse xs; (0, (a, d.1) :: d.2)

/-- Reinsert the empty gaps of each pure ladder and the separating pair between adjacent ladders. -/
def expand (d : Code α) : List (Option α) :=
  List.replicate d.1 none ++ d.2.flatMap (fun (a, k) => some a :: List.replicate k none)

private lemma parse_nones (k : ℕ) (w : List (Option α)) :
    parse (List.replicate k none ++ w) = (k + (parse w).1, (parse w).2) := by
  induction k with
  | zero => simp
  | succ k hk =>
    simp only [List.replicate_succ, List.cons_append, parse, hk, Prod.mk.injEq, and_true]
    omega

/-- Reinserting the separating and empty gaps recovers the original word. -/
lemma expand_parse (w : List (Option α)) : expand (parse w) = w := by
  induction w with
  | nil => rfl
  | cons o w ih =>
    cases o with
    | none => simpa [parse, expand, List.replicate_succ] using congrArg (List.cons none) ih
    | some a => simpa [parse, expand, List.append_assoc] using congrArg (List.cons (some a)) ih

/-- Reading the expanded gaps recovers both ladder counts and all separators. -/
lemma parse_expand (d : Code α) : parse (expand d) = d := by
  obtain ⟨k, l⟩ := d
  induction l generalizing k with
  | nil => simpa [expand, parse] using parse_nones k ([] : List (Option α))
  | cons p l ih =>
    rcases p with ⟨a, m⟩
    change parse (List.replicate k none ++ (some a :: (expand (m, l)))) = _
    rw [parse_nones, parse, ih]
    simp

/-- Nonnegative extra-arc counts and separating gap pairs uniquely specify a raw gap word. -/
def wordEquiv : List (Option α) ≃ Code α := ⟨parse, expand, expand_parse, parse_expand⟩

/-- A separator, or the start of the word, starts a new physical ladder. After every such cut
there are at least `k` consecutive empty gap pairs. Thus that ladder has at least `k+1` arcs. -/
def Long (k : ℕ) (w : List (Option α)) :=
  (List.replicate k none <+: w) ∧ ∀ p s (x : α), w = p ++ some x :: s → List.replicate k none <+: s

private lemma initial {k : ℕ} {w : List (Option α)} : List.replicate k none <+: w ↔ k ≤ (parse w).1
    := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp [parse, List.replicate_succ]
    | cons a w => cases a <;> simp [parse, List.replicate_succ, ih]

/-- At least the required number of empty gaps follow every nonempty separator. -/
def After (k : ℕ) (w : List (Option α)) :=
  ∀ p s (x : α), w = p ++ some x :: s → List.replicate k none <+: s

private lemma after_cons {k : ℕ} {o : Option α} {w : List (Option α)} :
    After k (o :: w) ↔ (∀ a, o = some a → List.replicate k none <+: w) ∧ After k w := by
  refine ⟨fun h => ⟨fun a ha => h [] w a (by simp [ha]),
    fun p s a ha => h (o :: p) s a (by simp [ha])⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ p s a he
  cases p with
  | nil => simp only [List.nil_append, List.cons.injEq] at he; exact he.2 ▸ h₁ a he.1
  | cons b p => exact h₂ p s a (List.cons.inj he).2

private lemma after_iff {k : ℕ} {w : List (Option α)} : After k w ↔ ∀ z ∈ (parse w).2, k ≤ z.2 := by
  induction w with
  | nil => simp [After, parse]
  | cons o w ih => cases o <;> simp [after_cons, ih, initial, parse]

/-- The local condition at each beginning of a physical ladder is exactly the lower bound on
all run lengths in the parsed description. -/
theorem long_iff {k : ℕ} {w : List (Option α)} :
    Long k w ↔ k ≤ (parse w).1 ∧ ∀ z ∈ (parse w).2, k ≤ z.2 :=
  and_congr initial after_iff

/-- Restore the mandatory minimum length in every ladder of a code. -/
def shiftUp (k : ℕ) (d : Code α) : Code α := (d.1 + k, d.2.map fun z => (z.1, z.2 + k))
/-- Remove the mandatory minimum length from every ladder of a code. -/
def shiftDown (k : ℕ) (d : Code α) : Code α := (d.1 - k, d.2.map fun z => (z.1, z.2 - k))

/-- Raw gap words satisfying the minimum-ladder condition correspond bijectively to an extra
length for the first ladder and a list of separators with extra lengths for the other ladders. -/
def longEquiv (k : ℕ) : {w : List (Option α) // Long k w} ≃ Code α where
  toFun w := shiftDown k (parse w.1)
  invFun d := ⟨expand (shiftUp k d), by
    rw [long_iff, parse_expand]
    constructor
    · exact Nat.le_add_left ..
    · rintro p hp
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
      exact Nat.le_add_left ..⟩
  right_inv := by rintro ⟨q, l⟩; simp [parse_expand, shiftDown, shiftUp, List.map_map,
    Function.comp_def]
  left_inv w := by
    apply Subtype.ext
    have h := long_iff.mp w.2
    change expand (shiftUp k (shiftDown k (parse w.1))) = w.1
    conv_rhs => rw [← expand_parse w.1]
    congr 1
    apply Prod.ext
    · exact Nat.sub_add_cancel h.1
    · simp only [shiftUp, shiftDown, List.map_map]
      conv_rhs => rw [← List.map_id (l := (parse w.1).2)]
      exact List.map_congr_left fun z hz => Prod.ext rfl (Nat.sub_add_cancel (h.2 z hz))

open Enumeration

/-- Read a fixed-length nested tuple as a list. -/
def readTuple (A : Graded) : (k : ℕ) → (tuple A k).obj → List A.obj
  | 0, _ => []
  | k + 1, x => x.1 :: readTuple A k x.2

/-- Pack a list as a fixed-length tuple and its length index. -/
def storeList (A : Graded) : List A.obj → Σ k, (tuple A k).obj
  | [] => ⟨0, ()⟩
  | x::xs => let p := storeList A xs; ⟨p.1 + 1, x, p.2⟩

/-- Reading a stored list returns that list. -/
lemma read_store (A : Graded) (xs : List A.obj) :
    readTuple A (storeList A xs).1 (storeList A xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

/-- Storing the list of tuple entries recovers its length and every entry. -/
lemma store_read (A : Graded) : ∀ k (t : (tuple A k).obj), storeList A (readTuple A k t) = ⟨k, t⟩
  | 0, _ => rfl
  | k + 1, t => by
    change (fun p : Σ k, (tuple A k).obj => (⟨p.1 + 1, t.1, p.2⟩ : Σ k, (tuple A k).obj))
      (storeList A (readTuple A k t.2)) = _
    rw [store_read A k t.2]
    rfl

/-- The finite tuples with a chosen length are ordinary finite lists. -/
def seqList (A : Graded) (h : Positive A) : (seq A h).obj ≃ List A.obj :=
  ⟨fun p => readTuple A p.1 p.2, storeList A, fun ⟨k, t⟩ => store_read A k t, read_store A⟩

/-- The unique sequence of a prescribed number of bare arcs. -/
def arcTuple : (k : ℕ) → (tuple arc k).obj
  | 0 => ()
  | k + 1 => ((), arcTuple k)

private lemma arcTuple_unique : ∀ k (u : (tuple arc k).obj), arcTuple k = u
  | 0, _ => rfl
  | k + 1, u => Prod.ext rfl (arcTuple_unique k u.2)

/-- A pure ladder is uniquely determined by its number of arcs beyond the mandatory `r`. -/
def ladderLength (r : ℕ) : (ladder r).obj ≃ ℕ where
  toFun x := x.2.1
  invFun k := (arcTuple r, ⟨k, arcTuple k⟩)
  left_inv := by rintro ⟨a, ⟨k, b⟩⟩; rw [← arcTuple_unique r a, ← arcTuple_unique k b]
  right_inv _ := rfl

/-- Stems are precisely the gap words with at least `r-1` empty gap pairs after every cut. -/
noncomputable def stemEquivWord (lam r : ℕ) (hr : 1 ≤ r) : (stem lam r hr).obj ≃
    {w : List (Option (separator lam r).obj) // Long (r - 1) w} :=
  let A := prod (ladder r) (separator lam r)
  let E := (Equiv.prodCongr (ladderLength r) (Equiv.refl (separator lam r).obj)).trans
    (Equiv.prodComm ..)
  (Equiv.prodCongr (ladderLength r) ((seqList A (by
    intro x
    have hlen := tuple_bound (A := arc) (by intro u; simp [arc, atom]) r x.1.1
    change 1 ≤ ((tuple arc r).wt x.1.1 1 + _) + _
    omega)).trans (Equiv.listEquivOfEquiv E))).trans (longEquiv (r - 1)).symm

/-- Reading a tuple preserves the sum of its bidegrees. -/
lemma tuple_weight (A : Graded) : ∀ k (t : (tuple A k).obj), (tuple A k).wt t = ((readTuple A k
    t).map A.wt).sum
  | 0, _ => rfl
  | k + 1, t => by change A.wt t.1 + _ = _; exact congrArg (A.wt t.1 + ·) (tuple_weight A k t.2)

private lemma arcTuple_weight : ∀ k (t : (tuple arc k).obj), (tuple arc k).wt t = k • arc.wt ()
  | 0, _ => (zero_nsmul _).symm
  | k + 1, t => by change arc.wt () + _ = _; rw [arcTuple_weight k t.2, add_nsmul, one_nsmul,
    add_comm]

private lemma ladder_weight (r : ℕ) (x : (ladder r).obj) : (ladder r).wt x = (r + ladderLength r x)
    • arc.wt () := by
  change (tuple arc r).wt x.1 + (tuple arc x.2.1).wt x.2.2 = _
  rw [arcTuple_weight, arcTuple_weight, add_nsmul]; rfl

/-- Sum of just the nonempty separating-interval weights. -/
def sepSum {α : Type} {M : Type} [AddCommMonoid M] (g : α → M) (w : List (Option α)) :=
  (w.map (fun o => o.elim 0 g)).sum

private lemma sepSum_expand {M : Type} [AddCommMonoid M] (g : α → M) (d : Code α) :
    sepSum g (expand d) = (d.2.map (fun p => g p.1)).sum := by
  obtain ⟨k, l⟩ := d
  induction l generalizing k with
  | nil => simp [sepSum, expand]
  | cons p l ih =>
    obtain ⟨a, m⟩ := p
    change sepSum g (List.replicate k none ++ some a :: expand (m, l)) = _
    simpa [sepSum] using congrArg (g a + ·) (ih m)

private lemma expand_length (d : Code α) : (expand d).length = d.1 + (d.2.map (fun p =>
    p.2 + 1)).sum := by
  rcases d with ⟨k, l⟩
  induction l generalizing k with
  | nil => simp [expand]
  | cons p l ih =>
    rcases p with ⟨a, m⟩
    change (List.replicate k none ++ some a :: expand (m, l)).length = k + _
    simp [ih]; omega

/-- Encode a stem by its extra ladder lengths and separating interval pairs. -/
noncomputable def rawCode (lam r : ℕ) (hr : 1 ≤ r) (x : (stem lam r hr).obj) : Code (separator lam
    r).obj :=
  (ladderLength r x.1, (readTuple (prod (ladder r) (separator lam r)) x.2.1 x.2.2).map fun p =>
    (p.2, ladderLength r p.1))

private lemma word_value (lam r : ℕ) (hr : 1 ≤ r) (x : (stem lam r hr).obj) :
    (stemEquivWord lam r hr x).val = expand (shiftUp (r - 1) (rawCode lam r hr x)) := rfl

private lemma sum_ladder_tail (lam r : ℕ) (l : List ((ladder r).obj × (separator lam r).obj)) :
    (l.map (fun p => (ladder r).wt p.1 + (separator lam r).wt p.2)).sum =
      (l.map (fun p => r + ladderLength r p.1)).sum • arc.wt () + (l.map (fun p =>
        (separator lam r).wt p.2)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ladder_weight]
    conv_rhs => rw [add_nsmul (arc.wt ())]
    exact add_add_add_comm _ _ _ _

/-- The word has one more arc than positions and carries exactly the nonempty separators;
both vertex and arc weights of the typed stem are preserved. -/
theorem word_weight (lam r : ℕ) (hr : 1 ≤ r) (x : (stem lam r hr).obj) :
    (stem lam r hr).wt x = ((stemEquivWord lam r hr x).val.length + 1) • arc.wt () +
      sepSum (separator lam r).wt (stemEquivWord lam r hr x).val := by
  let A := prod (ladder r) (separator lam r)
  change (ladder r).wt x.1 + (tuple A x.2.1).wt x.2.2 = _
  rw [word_value, expand_length, sepSum_expand, ladder_weight, tuple_weight]
  let xs : List ((ladder r).obj × (separator lam r).obj) := readTuple A x.2.1 x.2.2
  change _ + (xs.map (fun p => (ladder r).wt p.1 + (separator lam r).wt p.2)).sum = _
  rw [sum_ladder_tail lam r xs]
  simp only [shiftUp, rawCode, List.map_map, Function.comp_def]
  have he (p : (ladder r).obj × (separator lam r).obj) : ladderLength r p.1 + (r - 1) + 1 = r +
    ladderLength r p.1 := by omega
  change _ = (ladderLength r x.1 + (r - 1) + (xs.map (fun p => ladderLength r p.1 + (r - 1) +
    1)).sum + 1) • arc.wt () + (xs.map (fun p => (separator lam r).wt p.2)).sum
  simp_rw [he]
  conv_rhs => rw [show ∀ a b : ℕ, a + (r - 1) + b + 1 = (r + a) + b by omega, add_nsmul (arc.wt ())]
  exact (add_assoc ..).symm

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.ShapeDecomposition.StemWord
