/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Trace
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
import MathlibExt.Algebra.Homology.QuasiIsoElements
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Inverting weak equivalences by descent in length

Over a field the cycles of an acyclic complex are projective. We split the
incoming differentials onto cycles and extend homotopies over tensor words.
At the level of the direct sum we descend through the finite support of a pair
of elements.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

open Columns

variable {k : Type u} [Field k] {X Y : Cochains k}

private lemma kproj (X : Cochains k) : X.IsKProjective where
  nonempty_homotopy_zero {Y} f h := by
    let s : Splitting Y := Splitting.ofEdgewise fun i j _ ↦ by
      let d := (Y.d i j).hom
      obtain ⟨u, hu⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
      obtain ⟨v, hv⟩ := u.exists_extend
      refine ⟨ModuleCat.ofHom v, ?_⟩
      ext x
      change d ((v.comp d.range.subtype) (d.rangeRestrict x)) = d x
      rw [hv]
      exact congrArg Subtype.val (LinearMap.congr_fun hu (d.rangeRestrict x))
    simpa only [Category.comp_id, Limits.comp_zero] using
      Nonempty.intro ((s.contractingHomotopy h).compLeft f)

private lemma tensor_quasi (f : X ⟶ Y) (M : Cochains k) (hf : QuasiIso f) :
    QuasiIso (f ⊗ₘ 𝟙 M) := by
  let _ := kproj X
  let _ := kproj Y
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKProjective.quasiIso_iff f).mp hf
  refine homotopyEquivalences_le_quasiIso _ _ _ ⟨⟨e.hom ⊗ₘ 𝟙 M, e.inv ⊗ₘ 𝟙 M, ?_, ?_⟩, rfl⟩
  all_goals
    rw [tensorHom_comp_tensorHom, Category.id_comp, ← id_tensorHom_id,
      tensorHom_eq_mapBifunctorMap, tensorHom_eq_mapBifunctorMap]
  · exact mapBifunctorMapHomotopy₁ e.homotopyHomInvId _ _ _
  · exact mapBifunctorMapHomotopy₁ e.homotopyInvHomId _ _ _

variable {r i j : ℤ}

private def Fills (f : X ⟶ Y) : Prop :=
  ∀ {r i j : ℤ}, r + 1 = i → i + 1 = j → ∀ (x : X.X j) (y : Y.X i),
    (X.d j (j + 1)).hom x = 0 → (f.f j).hom x = (Y.d i j).hom y →
    ∃ (a : X.X i) (b : Y.X r), (X.d i j).hom a = x ∧ (Y.d r i).hom b = y - (f.f i).hom a

private lemma fills_of_quasi {f : X ⟶ Y} (hf : QuasiIso f) : Fills f := by
  intro r i j hr hi x y hx hy
  obtain ⟨inj, -⟩ := (moduleCat_quasiIsoAt_iff f i j (j + 1)
    ((ComplexShape.up ℤ).prev_eq' hi) (by simp)).mp (hf.quasiIsoAt j)
  obtain ⟨a, ha⟩ := inj x hx y hy.symm
  have ec : (Y.d i j).hom (y - (f.f i).hom a) = 0 := by
    rw [map_sub, Hom.comm_apply, ha, hy, sub_self]
  obtain ⟨-, surj⟩ := (moduleCat_quasiIsoAt_iff f r i j
    ((ComplexShape.up ℤ).prev_eq' hr) ((ComplexShape.up ℤ).next_eq' hi)).mp (hf.quasiIsoAt i)
  obtain ⟨c, b, hc, hb⟩ := surj _ ec
  refine ⟨a + c, b, by rw [map_add, ha, hc, add_zero], ?_⟩
  rw [map_add, ← sub_sub]
  exact eq_sub_of_add_eq' hb

/-- Over a field, a cochain map induces an isomorphism in degree `n` if it detects
boundaries among cycles there and every target cycle there lifts modulo boundaries. -/
lemma homology_iso_of_lifts (f : X ⟶ Y) (n : ℤ)
    (inj : ∀ (x : X.X n) (y : Y.X (n - 1)), (X.d n (n + 1)).hom x = 0 →
      (Y.d (n - 1) n).hom y = (f.f n).hom x → ∃ a, (X.d (n - 1) n).hom a = x)
    (surj : ∀ y : Y.X n, (Y.d n (n + 1)).hom y = 0 →
      ∃ a b, (X.d n (n + 1)).hom a = 0 ∧ (Y.d (n - 1) n).hom b = y - (f.f n).hom a) :
    IsIso (homologyMap f n) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap,
    moduleCat_quasiIsoAt_iff f (n - 1) n (n + 1) (by simp) (by simp)]
  refine ⟨fun x hx y ↦ inj x y hx, fun y hy ↦ ?_⟩
  obtain ⟨a, b, ha, hb⟩ := surj y hy
  exact ⟨a, b, ha, add_eq_of_eq_sub' hb⟩

private lemma quasi_of_fills {f : X ⟶ Y} (hf : Fills f) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine homology_iso_of_lifts f n ?_ ?_
  · intro x y hx hy
    obtain ⟨a, _, ha, _⟩ := hf (by omega : n - 2 + 1 = n - 1) (by omega : n - 1 + 1 = n)
      x y hx hy.symm
    exact ⟨a, ha⟩
  · intro y hy
    exact hf (by omega : n - 1 + 1 = n) rfl 0 y (map_zero _) (by rw [map_zero, hy])

namespace Columns

variable {P Q : Columns k} {n : ℕ}

private def below (P : Columns k) (r : ℤ) (n : ℕ) (x : P.Values r) : Prop :=
  ∀ m, n ≤ m → x m = 0

private lemma below_zero {x : P.Values r} (hx : below P r 0 x) : x = 0 :=
  DFinsupp.ext fun m ↦ hx m (Nat.zero_le _)

private lemma below_inc (P : Columns k) (l : ℕ) (e : j = r + l) (x : (P.term l).X j) :
    below P r (l + 1) (P.inc r l e x) := by
  subst j
  intro m hm
  exact DirectSum.of_eq_of_ne _ _ _ (by omega : m ≠ l)

private lemma inc_same (P : Columns k) (l : ℕ) (x : P.Piece r l) :
    (P.inc r l rfl x) l = x := DirectSum.lof_apply k l x

private lemma bounded_support (P : Columns k) (r : ℤ) (x : P.Values r) :
    ∃ n, below P r n x := by
  obtain ⟨n, hn⟩ := (DFinsupp.finite_support x).bddAbove
  exact ⟨n + 1, fun m hm ↦ by_contra fun h ↦ (Nat.not_le_of_lt hm) (hn (show x m ≠ 0 from h))⟩

private lemma drop_top {x : P.Values r} (hx : below P r (n + 1) x) :
    below P r n (x - P.inc r n rfl (x n)) := by
  intro m hm
  rw [DFinsupp.sub_apply]
  rcases hm.eq_or_lt with h | h
  · subst m
    rw [inc_same, sub_self]
  · rw [hx m h, below_inc P _ _ _ m h, sub_zero]

private lemma triangular (F : P.Values r →ₗ[k] Q.Values i)
    (g : ∀ l, P.Piece r l → Q.Piece i l)
    (high : ∀ l x, below Q i (l + 1) (F (P.inc r l rfl x)))
    (top : ∀ l x, (F (P.inc r l rfl x)) l = g l x)
    {x : P.Values r} (hx : below P r (n + 1) x) :
    below Q i (n + 1) (F x) ∧ (F x) n = g n (x n) := by
  suffices H : ∀ d, ∀ v, below P r d v → below Q i d (F v) by
    have v := H n _ (drop_top hx) n le_rfl
    rw [map_sub, DFinsupp.sub_apply, sub_eq_zero] at v
    exact ⟨H _ x hx, v.trans (top _ _)⟩
  intro d
  induction d with
  | zero =>
    intro v hv m _
    rw [below_zero hv, map_zero]
    rfl
  | succ d ih =>
    intro v hv m hm
    have w := ih _ (drop_top hv) m (by omega)
    rw [map_sub, DFinsupp.sub_apply, high d _ m hm, sub_zero] at w
    exact w

/-- The projection `DirectSum.component` at length `l` in total degree `r`. -/
private abbrev coord (P : Columns k) (r : ℤ) (l : ℕ) : P.Values r →ₗ[k] P.Piece r l :=
  DirectSum.component k ℕ (P.Piece r) l

private lemma top_d (h : r + 1 = i) {x : P.Values r} (hx : below P r (n + 1) x) :
    below P i (n + 1) ((P.total.d r i).hom x) ∧
      P.coord i n ((P.total.d r i).hom x) =
        (n : ℤ).negOnePow • ((P.term n).d (r + n) (i + n)).hom (x n) := by
  refine triangular (P := P) (Q := P) (P.total.d r i).hom
    (fun l y ↦ (l : ℤ).negOnePow • ((P.term l).d (r + l) (i + l)).hom y) ?_ ?_ hx
  · intro l y
    cases l with
    | zero =>
      erw [P.d_zero _ h (by omega : r + ↑(0 : ℕ) + 1 = i + ↑(0 : ℕ))]
      exact below_inc _ _ _ _
    | succ l =>
      erw [P.d_succ _ _ h (by omega : r + ↑(l + 1) + 1 = i + ↑(l + 1))]
      intro m hm
      erw [DFinsupp.add_apply, DFinsupp.smul_apply, below_inc P _ _ _ m hm,
        below_inc P _ _ _ m (by omega), smul_zero, add_zero]
  · intro l y
    cases l with
    | zero =>
      erw [P.d_zero _ h (by omega : r + ↑(0 : ℕ) + 1 = i + ↑(0 : ℕ)), inc_same]
      erw [show (↑(0 : ℕ) : ℤ).negOnePow = 1 from rfl, one_smul]
    | succ l =>
      erw [P.d_succ _ _ h (by omega : r + ↑(l + 1) + 1 = i + ↑(l + 1)),
        DFinsupp.add_apply, DFinsupp.smul_apply, inc_same, below_inc P _ _ _ _ le_rfl,
        add_zero]

private lemma top_map (F : P.total ⟶ Q.total) (f : ∀ l, P.term l ⟶ Q.term l)
    (hf : ∀ l (x : P.Piece r l), (F.f r).hom (P.inc r l rfl x) =
      Q.inc r l rfl (((f l).f (r + l)).hom x)) {x : P.Values r} (hx : below P r (n + 1) x) :
    below Q r (n + 1) ((F.f r).hom x) ∧
      Q.coord r n ((F.f r).hom x) = ((f n).f (r + n)).hom (x n) := by
  refine triangular (P := P) (Q := Q) (F.f r).hom
    (fun l y ↦ ((f l).f (r + l)).hom y) ?_ ?_ hx
  · intro l z
    erw [hf]
    exact below_inc _ _ _ _
  · intro l z
    erw [hf, inc_same]

private lemma below_sub {x y : P.Values r} (hx : below P r n x) (hy : below P r n y) :
    below P r n (x - y) := by
  intro m hm
  rw [DFinsupp.sub_apply, hx m hm, hy m hm, sub_zero]

private lemma lower_bound {x : P.Values r} (hx : below P r (n + 1) x)
    (e : P.coord r n x = 0) : below P r n x := by
  intro m hm
  rcases hm.eq_or_lt with h | h
  · subst m
    exact e
  exact hx m h

private lemma closed_index {t s : ℤ} {x : X.X t} (e : t + 1 = s)
    (h : (X.d t s).hom x = 0) : (X.d t (t + 1)).hom x = 0 := by
  subst s
  exact h

variable (F : P.total ⟶ Q.total) (f : ∀ l, P.term l ⟶ Q.term l)
  (hf : ∀ (r : ℤ) l (x : P.Piece r l), (F.f r).hom (P.inc r l rfl x) =
    Q.inc r l rfl (((f l).f (r + l)).hom x))
  (hq : ∀ l, QuasiIso (f l))

include hf hq in
private lemma fill_top (hr : r + 1 = i) (hi : i + 1 = j)
    {x : P.Values j} {y : Q.Values i}
    (hx : below P j (n + 1) x) (hy : below Q i (n + 1) y)
    (ex : (P.total.d j (j + 1)).hom x = 0) (ey : (F.f j).hom x = (Q.total.d i j).hom y) :
    ∃ (a : P.Piece i n) (b : Q.Piece r n),
      (n : ℤ).negOnePow • ((P.term n).d (i + n) (j + n)).hom a = x n ∧
      (n : ℤ).negOnePow • ((Q.term n).d (r + n) (i + n)).hom b =
        y n - ((f n).f (i + n)).hom a := by
  have sx := (top_d (rfl : j + 1 = _) hx).2
  rw [ex, map_zero, eq_comm, smul_eq_zero_iff_eq] at sx
  have sy := (top_map F f (hf j) hx).2.symm
  rw [ey, (top_d hi hy).2, ← map_zsmul_unit] at sy
  obtain ⟨a, b, ha, hb⟩ := fills_of_quasi (hq n) (by omega : r + n + 1 = i + n)
    (by omega : i + n + 1 = j + n) (x n) ((n : ℤ).negOnePow • y n)
    (closed_index (by omega) sx) sy
  refine ⟨(n : ℤ).negOnePow • a, b, ?_, ?_⟩
  · rw [map_zsmul_unit, ha, smul_smul, Int.units_mul_self, one_smul]
  · rw [hb, smul_sub, smul_smul, Int.units_mul_self, one_smul, map_zsmul_unit]

include hf hq in
private lemma fill_below (hr : r + 1 = i) (hi : i + 1 = j)
    {x : P.total.X j} {y : Q.total.X i} (hx : below P j n x) (hy : below Q i n y)
    (ex : (P.total.d j (j + 1)).hom x = 0) (ey : (F.f j).hom x = (Q.total.d i j).hom y) :
    ∃ (a : P.total.X i) (b : Q.total.X r),
      (P.total.d i j).hom a = x ∧ (Q.total.d r i).hom b = y - (F.f i).hom a := by
  induction n generalizing x y with
  | zero =>
    rw [below_zero hx, below_zero hy]
    exact ⟨0, 0, map_zero _, by rw [map_zero, map_zero, sub_zero]⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := fill_top F f hf hq hr hi hx hy ex ey
    let u := P.inc i n rfl a
    let v := Q.inc r n rfl b
    have hu : below P i (n + 1) u := below_inc _ _ _ _
    have hv : below Q r (n + 1) v := below_inc _ _ _ _
    obtain ⟨du, eu⟩ := top_d hi hu
    obtain ⟨dv, ev⟩ := top_d hr hv
    obtain ⟨fu, ef⟩ := top_map F f (hf i) hu
    have hx' : below P j n (x - (P.total.d i j).hom u) := by
      apply lower_bound (below_sub hx du)
      erw [map_sub, eu, show u n = a from inc_same P n a, ha]
      exact sub_self _
    have hy' : below Q i n (y - (F.f i).hom u - (Q.total.d r i).hom v) := by
      apply lower_bound (below_sub (below_sub hy fu) dv)
      erw [map_sub, map_sub, ef, ev, show u n = a from inc_same P n a,
        show v n = b from inc_same Q n b, hb]
      exact sub_self _
    have ex' : (P.total.d j (j + 1)).hom (x - (P.total.d i j).hom u) = 0 := by
      rw [map_sub, ex, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, d_comp_d,
        ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]
    have ey' : (F.f j).hom (x - (P.total.d i j).hom u) =
        (Q.total.d i j).hom (y - (F.f i).hom u - (Q.total.d r i).hom v) := by
      have zero : (Q.total.d i j).hom ((Q.total.d r i).hom v) = 0 :=
        Q.total.d_comp_d_apply _ _ _ v
      rw [map_sub, map_sub, map_sub, ey, Hom.comm_apply, zero, sub_zero]
    obtain ⟨c, d, hc, hd⟩ := ih hx' hy' ex' ey'
    refine ⟨c + (show P.total.X i from u), d + (show Q.total.X r from v), ?_, ?_⟩
    · rw [map_add, hc, sub_add_cancel]
    · rw [map_add, hd, map_add]
      abel

/-- A chain map between direct-sum totals which acts separately by a
quasi-isomorphism on every length is a quasi-isomorphism over a field. -/
lemma quasi_total (F : P.total ⟶ Q.total) (f : ∀ l, P.term l ⟶ Q.term l)
    (hf : ∀ (r : ℤ) l (x : P.Piece r l), (F.f r).hom (P.inc r l rfl x) =
      Q.inc r l rfl (((f l).f (r + l)).hom x))
    (hq : ∀ l, QuasiIso (f l)) : QuasiIso F := by
  apply quasi_of_fills
  intro r i j hr hi x y hx hy
  obtain ⟨n, hn⟩ := bounded_support P j x
  obtain ⟨m, hm⟩ := bounded_support Q i y
  exact fill_below F f hf hq hr hi (n := max n m)
    (fun l h ↦ hn l (by omega)) (fun l h ↦ hm l (by omega)) hx hy

end Columns

variable (A : DGAlgebra k)

/-- The trace functor over a field takes module weak equivalences to
quasi-isomorphisms of the bar totals. -/
lemma trace_quasi {V W : Coeff A} (f : V ⟶ W)
    (hf : moduleWeakEquivalences (fun x ↦ canonicalEvaluation x) f) :
    QuasiIso (onClosed (traceFunctor A) f) := by
  refine Columns.quasi_total (P := bar A V) (Q := bar A W) _ (blockMap A f)
    (fun _ l x ↦ trace_inc A f l rfl x) ?_
  intro l
  exact tensor_quasi _ _ (hf (Opposite.op (Opposite.op (point A), point A)))

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
