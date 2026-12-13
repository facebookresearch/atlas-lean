/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.HeegaardCoordinates
public import MathlibExt.Topology.Knot.CyclicSeam
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import MathlibExt.Topology.Convenient.QuotientProduct
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import Mathlib.Tactic

noncomputable section
open Set Function Topology Metric FundamentalGroup
open MathlibExt.Topology.Homotopy.VanKampenWanted
open scoped unitInterval
namespace TorusKnot

private def half : I := ⟨1/2, by norm_num⟩
private lemma hpos : 0 < half := by change (0:ℝ) < 1/2; norm_num
private lemma hlt : half < 1 := by change (1/2:ℝ) < 1; norm_num
-- Integral Bézout coordinates: the knot is the zero transverse coordinate.
private def angles {m n : ℕ} (c : m.Coprime n) :
    (UnitAddCircle × UnitAddCircle) ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun z := (m.gcdA n • z.1 + m.gcdB n • z.2, (m : ℤ) • z.2 - (n : ℤ) • z.1)
  invFun z := ((m : ℤ) • z.1 - m.gcdB n • z.2, (n : ℤ) • z.1 + m.gcdA n • z.2)
  left_inv := by
    rintro ⟨x, y⟩; apply Prod.ext
    · change _ - _ = x
      calc _ = ((m : ℤ)*m.gcdA n+(n : ℤ)*m.gcdB n) • x := by module
           _ = x := by simp only [← Nat.gcd_eq_gcd_ab, c.gcd_eq_one, Nat.cast_one, one_smul]
    · change _ + _ = y
      calc _ = ((m : ℤ)*m.gcdA n+(n : ℤ)*m.gcdB n) • y := by module
           _ = y := by simp only [← Nat.gcd_eq_gcd_ab, c.gcd_eq_one, Nat.cast_one, one_smul]
  right_inv := by
    rintro ⟨u, v⟩; apply Prod.ext
    · change _ + _ = u
      calc _ = ((m : ℤ)*m.gcdA n+(n : ℤ)*m.gcdB n) • u := by module
           _ = u := by simp only [← Nat.gcd_eq_gcd_ab, c.gcd_eq_one, Nat.cast_one, one_smul]
    · change _ - _ = v
      calc _ = ((m : ℤ)*m.gcdA n+(n : ℤ)*m.gcdB n) • v := by module
           _ = v := by simp only [← Nat.gcd_eq_gcd_ab, c.gcd_eq_one, Nat.cast_one, one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private lemma slope {m n : ℕ} (c : m.Coprime n) (u : UnitAddCircle) :
    (angles c).symm (u, 0) = (m • u, n • u) := by
  change ((m:ℤ) • u - _ • (0:UnitAddCircle), (n:ℤ) • u + _ • (0:UnitAddCircle)) = _; simp

/-- **The spherical exterior of the primitive torus slope.** Remove the image of the
curve with longitude $mu$ and meridian $nu$ on the common boundary torus of the two
solid tori. The exterior here is the open point-set complement, not the complement of
an open tubular neighborhood.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public def exterior (m n : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (range fun u : UnitAddCircle ↦ heegaard (half, m • u, n • u))ᶜ
public theorem mem_exterior (m n : ℕ) (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z ∈ exterior m n ↔ ¬∃ u : UnitAddCircle, heegaard (⟨1/2, by norm_num⟩, m • u, n • u) = z :=
  Iff.rfl
public theorem exterior_open (m n : ℕ) : IsOpen (exterior m n) :=
  (isCompact_range (f := fun u : UnitAddCircle ↦ heegaard (half, m • u, n • u))
    (by fun_prop)).isClosed.isOpen_compl
private lemma off {m n : ℕ} (c : m.Coprime n) (t : I) (z : UnitAddCircle × UnitAddCircle) :
    heegaard (t, z) ∈ exterior m n ↔ t ≠ half ∨ (angles c z).2 ≠ 0 := by
  classical
  change (¬∃ u : UnitAddCircle, heegaard (half, m • u, n • u) = heegaard (t, z)) ↔ _
  constructor
  · intro h; by_contra! e; obtain ⟨rfl, eq⟩ := e; apply h; refine ⟨(angles c z).1, ?_⟩
    rw [← slope c]; apply congrArg heegaard; refine Prod.ext rfl ?_; apply (angles c).injective
    rw [Homeomorph.apply_symm_apply]; exact Prod.ext rfl eq.symm
  · rintro h ⟨u, eu⟩; obtain ⟨e, hx, hy⟩ := (heegaard_eq ..).mp eu
    have a := hx.resolve_left hlt.ne; have b := hy.resolve_left hpos.ne'
    have ez : (angles c).symm (u, 0) = z := (slope c u).trans (Prod.ext a b)
    rcases h with h|h
    · exact h e.symm
    · exact h (by rw [← ez, Homeomorph.apply_symm_apply])

-- The chart k=false has the first core, k=true the second. Choose the open collar by
-- omitting the continuation of the knot's slope into the opposite solid torus.
private def orient (k : Bool) (t : I) := if k then σ t else t
private def label (k : Bool) (z : UnitAddCircle × UnitAddCircle) := if k then z.2 else z.1
private def good {m n : ℕ} (c : m.Coprime n) (k : Bool) (p : I × UnitAddCircle × UnitAddCircle) :=
  orient k p.1 < 1 ∧ (orient k p.1 < half ∨ (angles c p.2).2 ≠ 0)
private lemma orient_half (k : Bool) : orient k half = half := by
  cases k; · rfl
  apply Subtype.ext; change (1-(1/2):ℝ) = 1/2; norm_num
private lemma or_inv (k : Bool) (t : I) : orient k (orient k t) = t := by cases k <;> simp [orient]
private lemma atEnd (k : Bool) : orient k (if k then 1 else 0) = 0 := by cases k <;> simp [orient]
private lemma orient_cont (k : Bool) : Continuous (orient k) := by
  cases k; exacts [continuous_id, unitInterval.continuous_symm]
private lemma sat {m n : ℕ} (c : m.Coprime n) (k : Bool) {p q} (h : heegaard p = heegaard q) :
    good c k p ↔ good c k q := by
  obtain ⟨e, hx, hy⟩ := (heegaard_eq p q).mp h
  unfold good; rw [← e]; by_cases b : p.1 = 0
  · cases k <;> simp [orient, b, hpos]
  by_cases b' : p.1 = 1
  · cases k <;> simp [orient, b', hpos]
  rw [show p.2 = q.2 from Prod.ext (hx.resolve_left b') (hy.resolve_left b)]
private def chartSet {m n : ℕ} (c : m.Coprime n) (k : Bool) := heegaard '' {p | good c k p}
private lemma mem_chart {m n : ℕ} (c : m.Coprime n) (k : Bool) (p) :
    heegaard p ∈ chartSet c k ↔ good c k p :=
  ⟨fun ⟨_, hq, eq⟩ ↦ (sat c k eq).mp hq, fun h ↦ ⟨p, h, rfl⟩⟩
private lemma chart_open {m n : ℕ} (c : m.Coprime n) (k : Bool) : IsOpen (chartSet c k) := by
  rw [← heegaard_quotient.isOpen_preimage]
  rw [show heegaard ⁻¹' chartSet c k = {p | good c k p} from Set.ext (mem_chart c k)]
  exact (isOpen_lt ((orient_cont k).comp continuous_fst) continuous_const).inter
    ((isOpen_lt ((orient_cont k).comp continuous_fst) continuous_const).union
      (isOpen_ne_fun (continuous_snd.comp
        ((angles c).continuous.comp continuous_snd)) continuous_const))
private lemma chart_off {m n : ℕ} (c : m.Coprime n) (k : Bool) : chartSet c k ⊆ exterior m n := by
  rintro _ ⟨⟨t, z⟩, h, rfl⟩; apply (off c t z).mpr
  by_cases he : t = half
  · subst t; exact Or.inr (h.2.resolve_left (by rw [orient_half]; exact lt_irrefl _))
  · exact Or.inl he
private def piece {m n : ℕ} (c : m.Coprime n) (k : Bool) : Set (exterior m n) :=
  (Subtype.val : exterior m n → _) ⁻¹' chartSet c k
private lemma piece_open {m n : ℕ} (c : m.Coprime n) (k) : IsOpen (piece c k) :=
  (chart_open c k).preimage continuous_subtype_val
private lemma cover {m n : ℕ} (c : m.Coprime n) : piece c false ∪ piece c true = univ := by
  apply eq_univ_of_forall; rintro ⟨a, h⟩; obtain ⟨⟨t, z⟩, rfl⟩ := heegaard_quotient.surjective a
  change heegaard (t, z) ∈ chartSet c false ∨ heegaard (t, z) ∈ chartSet c true
  rw [mem_chart, mem_chart]; rcases lt_trichotomy t half with lo|e|hi
  · exact Or.inl ⟨lo.trans hlt, Or.inl lo⟩
  · subst t; exact Or.inl ⟨hlt, Or.inr (((off c ..).mp h).resolve_left (not_not.mpr rfl))⟩
  · right; have lt : σ t < half := (unitInterval.strictAnti_symm hi) |>.trans_eq (orient_half true)
    exact ⟨lt.trans hlt, Or.inl lt⟩

private def domain {m n : ℕ} (c : m.Coprime n) (k : Bool) := {p | good c k p}
private def chartQ {m n : ℕ} (c : m.Coprime n) (k : Bool) : C(domain c k, piece c k) where
  toFun p :=
    ⟨⟨heegaard p.val, chart_off c k ((mem_chart c k _).mpr p.2)⟩, (mem_chart c k _).mpr p.2⟩
  continuous_toFun := by fun_prop
private lemma chart_surj {m n : ℕ} (c : m.Coprime n) (k) : Surjective (chartQ c k) := by
  rintro ⟨⟨z, _⟩, h⟩; obtain ⟨p, rfl⟩ := heegaard_quotient.surjective z
  exact ⟨⟨p, (mem_chart c k p).mp h⟩, rfl⟩
private lemma chart_quot {m n : ℕ} (c : m.Coprime n) (k) : IsQuotientMap (chartQ c k) := by
  have E : heegaard ⁻¹' chartSet c k = domain c k := Set.ext (mem_chart c k)
  let e := (Homeomorph.setCongr E).symm
  let v : chartSet c k ≃ₜ piece c k :=
    { toFun := fun z ↦ ⟨⟨z.val, chart_off c k z.2⟩, z.2⟩
      invFun := fun z ↦ ⟨z.val.val, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact v.isQuotientMap.comp ((heegaard_quotient.restrictPreimage_isOpen
    (chart_open c k)).comp e.isQuotientMap)
private lemma lab_ok {m n : ℕ} (c : m.Coprime n) (k) :
    (fun p : domain c k ↦ label k p.val.2).FactorsThrough (chartQ c k) := by
  intro a b e; obtain ⟨_, x, y⟩ := (heegaard_eq ..).mp (congrArg (fun z : piece c k ↦ z.val.val) e)
  have h := a.2.1; cases k
  · exact x.resolve_left h.ne
  · apply y.resolve_left; intro he; change σ a.val.1 < 1 at h; rw [he, unitInterval.symm_zero] at h
    exact (lt_irrefl _ h)
private def labMap {m n : ℕ} (c : m.Coprime n) (k : Bool) : C(domain c k, UnitAddCircle) :=
  ⟨fun p ↦ label k p.val.2, by
    cases k; exacts [continuous_fst.comp (continuous_snd.comp continuous_subtype_val),
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)]⟩
private def coreProj {m n : ℕ} (c : m.Coprime n) (k) : C(piece c k, UnitAddCircle) :=
  (chart_quot c k).lift (labMap c k) (lab_ok c k)
private lemma proj_chart {m n : ℕ} (c : m.Coprime n) (k) (p : domain c k) :
    coreProj c k (chartQ c k p) = label k p.val.2 :=
  DFunLike.congr_fun ((chart_quot c k).lift_comp (labMap c k) (lab_ok c k)) p

private def axisPt (k : Bool) (a : UnitAddCircle) := (orient k 0, a, a)
private lemma axis_good {m n : ℕ} (c : m.Coprime n) (k a) : good c k (axisPt k a) := by
  unfold good axisPt; dsimp only; rw [or_inv]; exact ⟨zero_lt_one, Or.inl hpos⟩
private def axis {m n : ℕ} (c : m.Coprime n) (k) : C(UnitAddCircle, piece c k) :=
  (chartQ c k).comp ⟨fun a ↦ ⟨axisPt k a, axis_good c k a⟩, by unfold axisPt; fun_prop⟩
private lemma proj_axis {m n : ℕ} (c : m.Coprime n) (k) (a : UnitAddCircle) :
    coreProj c k (axis c k a) = a := by
  rw [show axis c k a = chartQ c k ⟨axisPt k a, axis_good c k a⟩ from rfl, proj_chart]
  cases k <;> rfl
private def along (k : Bool) (s t : I) := orient k (s * orient k t)
private lemma along_good {m n : ℕ} (c : m.Coprime n) (k) (s : I) (p : domain c k) :
    good c k (along k s p.val.1, p.val.2) := by
  change orient k (orient k _) < 1 ∧ (orient k (orient k _) < half ∨ _); rw [or_inv]
  have le := unitInterval.mul_le_right (x := s) (y := orient k p.val.1)
  exact ⟨le.trans_lt p.2.1, p.2.2.imp_left le.trans_lt⟩
private lemma along_cont (k) : Continuous (Function.uncurry (along k)) := by
  change Continuous (fun p : I × I ↦ orient k (p.1 * orient k p.2))
  exact (orient_cont k).comp (continuous_fst.mul ((orient_cont k).comp continuous_snd))
private def slider {m n : ℕ} (c : m.Coprime n) (k) : C(I × domain c k, piece c k) :=
  (chartQ c k).comp ⟨fun p ↦ ⟨(along k p.1 p.2.val.1, p.2.val.2), along_good c k p.1 p.2⟩, by
    apply Continuous.subtype_mk
    exact ((along_cont k).comp (continuous_fst.prodMk (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd)))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))⟩
private def timeQ {m n : ℕ} (c : m.Coprime n) (k) := (ContinuousMap.id I).prodMap (chartQ c k)
private lemma tq {m n : ℕ} (c : m.Coprime n) (k) : IsQuotientMap (timeQ c k) :=
  (chart_quot c k).prodMap_right
private lemma slide_ok {m n : ℕ} (c : m.Coprime n) (k) : FactorsThrough (slider c k)
    (timeQ c k) := by
  rintro ⟨s, ⟨⟨t, x, y⟩, h⟩⟩ ⟨s', ⟨⟨t', x', y'⟩, _⟩⟩ eq
  obtain rfl : s = s' := congrArg (fun u : I × piece c k ↦ u.1) eq
  have he : heegaard (t, x, y) = heegaard (t', x', y') :=
    congrArg (fun u : I × piece c k ↦ u.2.val.val) eq
  obtain ⟨rfl, ex, ey⟩ := (heegaard_eq ..).mp he
  apply Subtype.ext; apply Subtype.ext; apply (heegaard_eq ..).mpr; refine ⟨rfl, ?_, ?_⟩
  · rcases ex with e | e; · change t = 1 at e; subst t; cases k
                            · exact (lt_irrefl _ h.1).elim
                            · left; simp [along, orient]
    exact Or.inr e
  · rcases ey with e | e; · change t = 0 at e; subst t; cases k
                            · left; simp [along, orient]
                            · exact (lt_irrefl _ (by simpa [orient] using h.1 : (1 : I) < 1)).elim
    exact Or.inr e
private def slide {m n : ℕ} (c : m.Coprime n) (k) := (tq c k).lift (slider c k) (slide_ok c k)
private lemma slide_at {m n : ℕ} (c : m.Coprime n) (k) (s : I) (p : domain c k) :
    slide c k (s, chartQ c k p) = chartQ c k ⟨(along k s p.val.1, p.val.2), along_good c k s p⟩ :=
  DFunLike.congr_fun ((tq c k).lift_comp (slider c k) (slide_ok c k)) (s, p)
private def deform {m n : ℕ} (c : m.Coprime n) (k) :
    ((axis c k).comp (coreProj c k)).Homotopy (ContinuousMap.id _) where
  toContinuousMap := slide c k
  map_zero_left p := by
    obtain ⟨z, rfl⟩ := chart_surj c k p
    change slide c k (0, chartQ c k z) = axis c k (coreProj c k _); rw [slide_at, proj_chart]
    apply Subtype.ext; apply Subtype.ext; apply (heegaard_eq ..).mpr
    change along k 0 z.val.1 = orient k 0 ∧ _; cases k <;> simp [along, orient, axisPt, label]
  map_one_left p := by
    obtain ⟨z, rfl⟩ := chart_surj c k p
    change slide c k (1, chartQ c k z) = chartQ c k z; rw [slide_at]
    apply congrArg (chartQ c k); apply Subtype.ext; refine Prod.ext ?_ rfl
    change orient k (1 * orient k _) = _; rw [one_mul, or_inv]
private def homCore {m n : ℕ} (c : m.Coprime n) (k) : ContinuousMap.HomotopyEquiv
    (piece c k) UnitAddCircle where
  toFun := coreProj c k
  invFun := axis c k
  left_inv := ⟨deform c k⟩
  right_inv := by
    rw [show (coreProj c k).comp (axis c k) = ContinuousMap.id _ from ContinuousMap.ext
    (proj_axis c k)]

private def overlap {m n : ℕ} (c : m.Coprime n) := piece c false ∩ piece c true
private lemma both {m n : ℕ} (c : m.Coprime n) (p : I × UnitAddCircle × UnitAddCircle) :
    good c false p ∧ good c true p ↔
      (0 < p.1 ∧ p.1 < 1) ∧ (angles c p.2).2 ≠ 0 := by
  change (_ < 1 ∧ (_ < half ∨ _)) ∧ (σ p.1 < 1 ∧ (σ p.1 < half ∨ _)) ↔ _
  have eq : σ p.1 < 1 ↔ 0 < p.1 := by
    rw [← unitInterval.symm_zero]; exact unitInterval.strictAnti_symm.lt_iff_gt
  rw [eq]; constructor
  · rintro ⟨⟨a, b⟩, e, f⟩; refine ⟨⟨e, a⟩, ?_⟩; by_contra hn
    have x := b.resolve_right (not_not.mpr hn); have y := f.resolve_right (not_not.mpr hn)
    change p.1.val < 1/2 at x; change 1-p.1.val < 1/2 at y; linarith
  · rintro ⟨⟨a, b⟩, e⟩; exact ⟨⟨b, Or.inr e⟩, a, Or.inr e⟩
private def band {m n : ℕ} (c : m.Coprime n) : C(UnitAddCircle × (↥(Ioo (0 : ℝ) 1) ×
    ↥(({0} : Set UnitAddCircle)ᶜ)), overlap c) := by
  let p (z : UnitAddCircle × (↥(Ioo (0 : ℝ) 1) ×
    ↥(({0} : Set UnitAddCircle)ᶜ))) : I × UnitAddCircle × UnitAddCircle :=
    (⟨z.2.1.val, z.2.1.2.1.le, z.2.1.2.2.le⟩, (angles c).symm (z.1, z.2.2.val))
  have h z : good c false (p z) ∧ good c true (p z) := by
    apply (both c _).mpr; refine ⟨z.2.1.2, ?_⟩
    change ((angles c) ((angles c).symm _)).2 ≠ 0; rw [Homeomorph.apply_symm_apply]; exact z.2.2.2
  exact ⟨fun z ↦ ⟨(chartQ c false ⟨p z, (h z).1⟩).val, (mem_chart ..).mpr (h z).1,
      (mem_chart ..).mpr (h z).2⟩, by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact heegaard.continuous.comp
      (by unfold p; fun_prop)⟩
private def innerSet {m n : ℕ} (c : m.Coprime n) := chartSet c false ∩ chartSet c true
private lemma in_inner {m n : ℕ} (c : m.Coprime n) (p) : heegaard p ∈ innerSet c ↔
    (0 < p.1 ∧ p.1 < 1) ∧ (angles c p.2).2 ≠ 0 :=
  (and_congr (mem_chart c false p) (mem_chart c true p)).trans (both c p)
private def midCoords {m n : ℕ} (c : m.Coprime n) : (heegaard ⁻¹' innerSet c) ≃ₜ UnitAddCircle ×
    (↥(Ioo (0 : ℝ) 1) × ↥(({0} : Set UnitAddCircle)ᶜ)) where
  toFun p := ((angles c p.val.2).1, ⟨p.val.1.val, ((in_inner c p.val).mp p.2).1⟩,
    ⟨(angles c p.val.2).2, ((in_inner c p.val).mp p.2).2⟩)
  invFun z := ⟨(⟨z.2.1.val, z.2.1.2.1.le, z.2.1.2.2.le⟩, (angles c).symm (z.1, z.2.2.val)), by
    apply (in_inner c _).mpr; refine ⟨z.2.1.2, ?_⟩
    change ((angles c) ((angles c).symm _)).2 ≠ 0; rw [Homeomorph.apply_symm_apply]; exact z.2.2.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((angles c).symm_apply_apply p.val.2))
  right_inv z := by
    apply Prod.ext
    · exact congrArg (fun b : UnitAddCircle × UnitAddCircle ↦ b.1) ((angles c).apply_symm_apply
        (z.1, z.2.2.val))
    · refine Prod.ext rfl ?_
      exact Subtype.ext (congrArg (fun b : UnitAddCircle × UnitAddCircle ↦ b.2)
        ((angles c).apply_symm_apply (z.1, z.2.2.val)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private def bandHomeo {m n : ℕ} (c : m.Coprime n) : UnitAddCircle × (↥(Ioo (0 : ℝ) 1) ×
    ↥(({0} : Set UnitAddCircle)ᶜ)) ≃ₜ overlap c := by
  let Q := heegaard.restrictPreimage (innerSet c)
  have q : IsQuotientMap Q :=
    heegaard_quotient.restrictPreimage_isOpen ((chart_open c false).inter (chart_open c true))
  have inj : Injective Q := by
    rintro ⟨p, hp⟩ ⟨w, hw⟩ eq; obtain ⟨t, l, r⟩ := (heegaard_eq p w).mp (congrArg Subtype.val eq)
    have h := (in_inner c p).mp hp
    exact Subtype.ext (Prod.ext t (Prod.ext (l.resolve_left h.1.2.ne) (r.resolve_left h.1.1.ne')))
  let e := Equiv.ofBijective Q ⟨inj, q.surjective⟩
  let u : (heegaard ⁻¹' innerSet c) ≃ₜ innerSet c :=
    {toEquiv := e, continuous_toFun := q.continuous, continuous_invFun := q.continuous_iff.mpr (by
      convert continuous_id using 1; exact funext e.symm_apply_apply)}
  let v : innerSet c ≃ₜ overlap c :=
    { toFun := fun z ↦ ⟨⟨z.val, chart_off c false z.2.1⟩, z.2⟩
      invFun := fun z ↦ ⟨z.val.val, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (midCoords c).symm.trans (u.trans v)
private lemma band_apply {m n : ℕ} (c : m.Coprime n) (z : UnitAddCircle × (↥(Ioo (0 : ℝ) 1) ×
    ↥(({0} : Set UnitAddCircle)ᶜ))) :
    bandHomeo c z = band c z := rfl
private def v₀ : ↥(({0} : Set UnitAddCircle)ᶜ) := ⟨((1/2:ℝ) : UnitAddCircle), by
  change ((1/2:ℝ) : UnitAddCircle) ≠ 0
  intro e; have bad := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ))
    (by norm_num : (1/2:ℝ) ∈ Ico 0 1)).mp e; norm_num at bad⟩
private def m₀ : ↥(Ioo (0 : ℝ) 1) := ⟨1/2, by norm_num⟩
private def waist {m n : ℕ} (c : m.Coprime n) : C(UnitAddCircle, overlap c) :=
  (band c).comp ⟨fun u ↦ (u, m₀, v₀), continuous_id.prodMk continuous_const⟩
private def base {m n : ℕ} (c : m.Coprime n) := waist c 0
private lemma mid_contract : ContractibleSpace (↥(Ioo (0 : ℝ) 1) ×
    ↥(({0} : Set UnitAddCircle)ᶜ)) := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0
  have v : ContractibleSpace e.source := (convex_Ioo ..).contractibleSpace ⟨1/2, by norm_num [e]⟩
  have w : ContractibleSpace ↥(({0} : Set UnitAddCircle)ᶜ) :=
    e.toHomeomorphSourceTarget.symm.contractibleSpace
  have h : ContractibleSpace ↥(Ioo (0 : ℝ) 1) :=
    (convex_Ioo ..).contractibleSpace ⟨1/2, by norm_num⟩
  infer_instance
private def seamEquiv {m n : ℕ} (c : m.Coprime n) : ContinuousMap.HomotopyEquiv
    (overlap c) UnitAddCircle := by
  have := mid_contract
  exact (bandHomeo c).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl UnitAddCircle).prodCongr
    (ContractibleSpace.hequiv_unit _).some).trans
      (Homeomorph.prodUnique UnitAddCircle Unit).toHomotopyEquiv)
private lemma seam_waist {m n : ℕ} (c : m.Coprime n) (u : UnitAddCircle) : seamEquiv c
    (waist c u) = u := by
  change ((bandHomeo c).symm (band c (u, m₀, v₀))).1 = u
  rw [← band_apply, Homeomorph.symm_apply_apply]
private def leftBase {m n : ℕ} (c : m.Coprime n) (k : Bool) : piece c k :=
  ⟨(base c).val, by cases k; exacts [(base c).2.1, (base c).2.2]⟩
private def inPiece {m n : ℕ} (c : m.Coprime n) (k : Bool) : C(overlap c, piece c k) :=
  ⟨fun z ↦ ⟨z.val, by cases k; exacts [z.2.1, z.2.2]⟩, by fun_prop⟩
private lemma waist_proj {m n : ℕ} (c : m.Coprime n) (k : Bool) (u : UnitAddCircle) :
    coreProj c k (inPiece c k (waist c u)) = label k ((angles c).symm (u, v₀.val)) := by
  let p : I × UnitAddCircle × UnitAddCircle := (half, (angles c).symm (u, v₀.val))
  have h : good c k p := by
    refine ⟨?_, Or.inr ?_⟩
    · change orient k half < 1; rw [orient_half]; exact hlt
    · change ((angles c) ((angles c).symm _)).2 ≠ 0
      rw [Homeomorph.apply_symm_apply]; exact v₀.2
  exact proj_chart c k ⟨p, h⟩

private def coord {Z : Type*} [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Z UnitAddCircle)
    (b : Z) := (mulEquivOfHomotopyEquivAt e b (e b) rfl).trans (AddCircle.windingNumberIso (e b))
private lemma coord_apply {Z : Type*} [TopologicalSpace Z] (e :
    ContinuousMap.HomotopyEquiv Z UnitAddCircle)
    (b : Z) (g : FundamentalGroup Z b) : coord e b g = AddCircle.windingNumberIso _
      (map e.toFun b g) := by
  change AddCircle.windingNumberIso _ (mapOfEq e.toFun rfl g) = _; rw [mapOfEq_rfl]
private lemma connected {Z : Type*} [TopologicalSpace Z] (e :
    ContinuousMap.HomotopyEquiv Z UnitAddCircle) :
    PathConnectedSpace Z := by
  let H := e.left_inv.some
  exact ⟨⟨e.invFun 0⟩, fun x y ↦ ⟨(H.evalAt x).symm.trans
    (((PathConnectedSpace.somePath (e x) (e y)).map e.invFun.continuous).trans (H.evalAt y))⟩⟩
private def seamPath {m n : ℕ} (c : m.Coprime n) : Path (base c) (base c) :=
  (AddCircle.zsmulLoop (1:ℝ) 0 1).map (waist c).continuous
private lemma seamPath_at {m n : ℕ} (c : m.Coprime n) (t : I) : seamPath c t = waist c
    (t.val : UnitAddCircle) := by
  change waist c (AddCircle.zsmulLoop _ _ _ t) = _; rw [AddCircle.zsmulLoop_apply]; simp
private lemma degree_of_lift {Z : Type*} [TopologicalSpace Z] (e :
    ContinuousMap.HomotopyEquiv Z UnitAddCircle)
    {z : Z} (p : Path z z) (f : C(I, ℝ)) (eq : ∀ t, (f t : UnitAddCircle) = e (p t)) (k : ℤ)
    (len : f 1 - f 0 = k) : coord e z (.of (.mk p)) = Multiplicative.ofAdd k := by
  rw [coord_apply]; change AddCircle.windingNumber (.of (.mk (p.map e.toFun.continuous))) = k
  have h := AddCircle.windingNumber_eq_div (p.map e.toFun.continuous) f (funext eq)
  exact_mod_cast (by simpa only [div_one, len] using h : (AddCircle.windingNumber (.of (.mk
    (p.map e.toFun.continuous))) : ℝ) = k)
private lemma seam_gen {m n : ℕ} (c : m.Coprime n) :
    (coord (seamEquiv c) (base c)).symm (.ofAdd 1) = .of (.mk (seamPath c)) := by
  apply (coord (seamEquiv c) (base c)).injective; rw [MulEquiv.apply_symm_apply]; symm
  apply degree_of_lift _ _ (ContinuousMap.subtypeVal I)
  · intro t; rw [seamPath_at, seam_waist]; rfl
  · norm_num
private def turns (m n : ℕ) (k : Bool) := if k then n else m
private lemma translated {m n : ℕ} (c : m.Coprime n) (k : Bool) (u : UnitAddCircle) :
    label k ((angles c).symm (u, v₀.val)) = turns m n k • u + label k ((angles c).symm
      (0, v₀.val)) := by
  cases k <;> simp [angles, label, turns, sub_eq_add_neg]
private lemma piece_degree {m n : ℕ} (c : m.Coprime n) (k : Bool) :
    map (inPiece c k) (base c) ((coord (seamEquiv c) (base c)).symm (.ofAdd 1)) =
      ((coord (homCore c k) (leftBase c k)).symm (.ofAdd 1)) ^ turns m n k := by
  rw [seam_gen]; apply (coord (homCore c k) (leftBase c k)).injective
  rw [map_pow, MulEquiv.apply_symm_apply]
  let d := turns m n k; let a := label k ((angles c).symm (0, v₀.val))
  let v : ℝ := (AddCircle.equivIco (1:ℝ) 0 a).val
  have hv : (v : UnitAddCircle) = a := AddCircle.coe_equivIco
  have e := degree_of_lift (homCore c k) ((seamPath c).map (inPiece c k).continuous)
    (⟨fun t ↦ d*t.val+v, by fun_prop⟩ : C(I, ℝ)) (k := (d : ℤ)) (by
      intro t; change (((d:ℝ)*t.val+v : ℝ) : UnitAddCircle) = coreProj c k (inPiece c k
        (seamPath c t))
      rw [seamPath_at, waist_proj, translated, AddCircle.coe_add, hv]
      congr 1; rw [← nsmul_eq_mul, AddCircle.coe_nsmul]) (by simp)
  exact e.trans (show Multiplicative.ofAdd (d:ℤ) = Multiplicative.ofAdd (1:ℤ) ^ d by
    change (d:ℤ) = d • (1:ℤ); simp)

public def seamBase {m n : ℕ} (c : m.Coprime n) : exterior m n := (base c).val
public def coreCircle {m n : ℕ} (c : m.Coprime n) (k : Bool) : C(UnitAddCircle, exterior m n) :=
  (ContinuousMap.subtypeVal (piece c k)).comp (axis c k)
public theorem coreCircle_apply {m n : ℕ} (c : m.Coprime n) (k : Bool) (u : UnitAddCircle) :
    (coreCircle c k u).val = heegaard (if k then 1 else 0, u, u) := by
  cases k <;> change heegaard (orient _ 0, _, _) = heegaard (_, _, _) <;> simp [orient]
public def coreClass {m n : ℕ} (c : m.Coprime n) (k : Bool) : FundamentalGroup _ (seamBase c) :=
  map (ContinuousMap.subtypeVal (piece c k)) (leftBase c k)
    ((coord (homCore c k) (leftBase c k)).symm (.ofAdd 1))

private lemma maps_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C]
    (f : C(A, B)) (g : C(B, C)) (a : A) (v : FundamentalGroup A a) :
    map (g.comp f) a v = map g (f a) (map f a v) := by
  have h := mapOfEq_comp (x := a) f g rfl rfl rfl
  simp only [mapOfEq_rfl] at h; exact DFunLike.congr_fun h v
/-- **The two generators are transported positive core circles.** Each based class is the
image of a positive turn on the corresponding solid-torus core, transported from that
core to the same point on the seam.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem coreClass_marked {m n : ℕ} (c : m.Coprime n) (k : Bool) :
    ∃ u : UnitAddCircle, ∃ p : Path (coreCircle c k u) (seamBase c), coreClass c k =
      fundamentalGroupMulEquivOfPath p (map (coreCircle c k) u
        ((AddCircle.windingNumberIso u).symm (.ofAdd 1))) := by
  let b := leftBase c k; let u := coreProj c k b; let g := (coord (homCore c k) b).symm (.ofAdd 1)
  let f := ContinuousMap.subtypeVal (piece c k); let p := (deform c k).evalAt b
  have W : map (coreProj c k) b g = (AddCircle.windingNumberIso u).symm (.ofAdd 1) := by
    apply (AddCircle.windingNumberIso u).injective
    exact (coord_apply (homCore c k) b g).symm.trans ((coord _ b).apply_symm_apply _ |>.trans
      ((AddCircle.windingNumberIso u).apply_symm_apply _).symm)
  have M := map_homotopy_naturality (deform c k) b g
  have hid : map (ContinuousMap.id _) b g = g := (DFunLike.congr_fun (mapOfEq_rfl _ b) g).symm.trans
    (DFunLike.congr_fun (mapOfEq_id b rfl) g)
  refine ⟨u, p.map f.continuous, ?_⟩
  have first := congrArg (map f b) (M.trans hid).symm
  refine first.trans ?_
  refine (map_fundamentalGroupMulEquivOfPath f p _).trans (congrArg (fundamentalGroupMulEquivOfPath
    (p.map f.continuous)) ?_)
  have eq := (maps_comp (coreProj c k) (axis c k) b g).trans (congrArg (map (axis c k) u) W)
  exact (congrArg (map f (axis c k u)) eq).trans (maps_comp (axis c k) f u _).symm

/-- **The spherical torus-knot group has one relation between the two core generators.**
For a primitive positive slope $(m, n)$ the group of the complement in the three-sphere is
$\langle a, b\mid a^m=b^n\rangle$. The generators are the positive turns of the two cores,
transported to the common basepoint.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem spherical {m n : ℕ} (c : m.Coprime n) :
    ∃ e : PresentedGroup {coreRelator m n} ≃* FundamentalGroup _ (seamBase c),
      e (.of false) = coreClass c false ∧ e (.of true) = coreClass c true := by
  exact cyclic_cover m n _ _ (piece_open c false) (piece_open c true) (cover c)
    (isPathConnected_iff_pathConnectedSpace.mpr (connected (homCore c false)))
    (isPathConnected_iff_pathConnectedSpace.mpr (connected (homCore c true)))
    (isPathConnected_iff_pathConnectedSpace.mpr (connected (seamEquiv c))) (base c)
    (coord (homCore c false) _) (coord (homCore c true) _) (coord (seamEquiv c) _)
    (piece_degree c false) (piece_degree c true)

-- The common circle is parallel to the removed knot, at transverse angle one half.
public def seamCircle {m n : ℕ} (c : m.Coprime n) : C(UnitAddCircle, exterior m n) :=
  (ContinuousMap.subtypeVal (overlap c)).comp (waist c)
public theorem seamCircle_zero {m n : ℕ} (c : m.Coprime n) : seamCircle c 0 = seamBase c := by rfl
public theorem seam_powers {m n : ℕ} (c : m.Coprime n) :
    let g := mapOfEq (seamCircle c) (seamCircle_zero c) (.of (.mk (AddCircle.zsmulLoop 1 0 1)))
    g = coreClass c false ^ m ∧ g = coreClass c true ^ n := by
  have h (k : Bool) : map (seamCircle c) 0 (.of (.mk (AddCircle.zsmulLoop 1 0 1))) =
      coreClass c k ^ turns m n k := by
    have eq := piece_degree c k; rw [seam_gen] at eq
    let f := ContinuousMap.subtypeVal (piece c k)
    let g := (coord (homCore c k) (leftBase c k)).symm (.ofAdd 1)
    have lhs : map (seamCircle c) 0 (.of (.mk (AddCircle.zsmulLoop 1 0 1))) =
        map f (leftBase c k) (map (inPiece c k) (base c) (.of (.mk (seamPath c)))) := rfl
    exact lhs.trans ((congrArg (map f (leftBase c k)) eq).trans (map_pow _ g _))
  have eq :=
    DFunLike.congr_fun (mapOfEq_rfl (seamCircle c) 0) (.of (.mk (AddCircle.zsmulLoop 1 0 1)))
  exact ⟨eq.trans (h false), eq.trans (h true)⟩
public theorem exterior_pathConnected {m n : ℕ} (c : m.Coprime n) : PathConnectedSpace
    (exterior m n) := by
  rw [pathConnectedSpace_iff_univ, ← cover c]
  exact (isPathConnected_iff_pathConnectedSpace.mpr (connected (homCore c false))).union
    (isPathConnected_iff_pathConnectedSpace.mpr (connected (homCore c true))) ⟨_, (base c).2⟩

/-- **The parallel slope cylinder in the torus-knot exterior.** For coprime $m,n$ fix the
Bézout coefficients $\alpha$ = `m.gcdA n` and $\beta$ = `m.gcdB n`, so $\alpha m+\beta n=1$. This
map from $[0,1]\times S^1$ into the exterior sends $(t,u)$ to the point with Heegaard
coordinates $(t,\ mu-\beta/2,\ nu+\alpha/2)$, with angles taken modulo one. Another choice of
Bézout coefficients can give other angles.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. The coordinates are derived here. -/
public def ribbon {m n : ℕ} (c : m.Coprime n) : C(I × UnitAddCircle, exterior m n) :=
  ⟨fun p ↦ ⟨heegaard (p.1, (angles c).symm (p.2, v₀.val)), (off c ..).mpr (Or.inr (by
    rw [Homeomorph.apply_symm_apply]; exact v₀.2))⟩, by fun_prop⟩
public theorem ribbon_mid {m n : ℕ} (c : m.Coprime n) (u : UnitAddCircle) :
    ribbon c (⟨1/2, by norm_num⟩, u) = seamCircle c u := by rfl

public theorem ribbon_ends {m n : ℕ} (c : m.Coprime n) : ∃ a b : UnitAddCircle, ∀ u,
    ribbon c (0, u) = coreCircle c false (m • u + a) ∧
    ribbon c (1, u) = coreCircle c true (n • u + b) := by
  refine ⟨-(m.gcdB n • v₀.val), m.gcdA n • v₀.val, fun u ↦ ⟨?_, ?_⟩⟩
  · apply Subtype.ext; rw [coreCircle_apply]; apply (heegaard_eq ..).mpr
    exact ⟨rfl, Or.inr (by simp [angles, sub_eq_add_neg]), Or.inl rfl⟩
  · apply Subtype.ext; rw [coreCircle_apply]; apply (heegaard_eq ..).mpr
    exact ⟨rfl, Or.inl rfl, Or.inr (by simp [angles])⟩

/-- **The two power cylinders in the torus-knot exterior.** The embedded spine has the
quotient topology of a circle times an interval. At height zero identify parameters with
the same $m$th power, and at height one parameters with the same $n$th power; no points
with different heights are identified. In the interior the circle parameter is unique.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem ribbon_model {m n : ℕ} (c : m.Coprime n) : IsQuotientMap (rangeFactorization
    (ribbon c)) ∧
    ∀ p q, ribbon c p = ribbon c q ↔ p.1 = q.1 ∧ (p.1 = 1 ∨ m • p.2 = m • q.2) ∧
      (p.1 = 0 ∨ n • p.2 = n • q.2) := by
  refine ⟨.of_surjective_continuous (rangeFactorization_surjective)
    ((ribbon c).continuous.subtype_mk _), ?_⟩
  rintro ⟨s, u⟩ ⟨t, v⟩; rw [Subtype.ext_iff]; change heegaard _ = heegaard _ ↔ _
  rw [heegaard_eq]; change (_ ∧ (_ ∨ (m:ℤ) • u - _ = (m:ℤ) • v - _) ∧
    (_ ∨ (n:ℤ) • u + _ = (n:ℤ) • v + _)) ↔ _; simp

-- Cut the transverse circle opposite the knot. The cylinder over a square presents
-- the sphere; removing the knot punctures each square at its centre.
private def readTime (z : closedBall (0 : Fin 2 → ℝ) 1) : I := ⟨(z.val 0+1)/2, by
  have h := abs_le.mp ((pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp z.2) 0)
  constructor <;> linarith⟩
private def readTrans (z : closedBall (0 : Fin 2 → ℝ) 1) : UnitAddCircle :=
  ((z.val 1 / 2 : ℝ) : UnitAddCircle)
private def sheet {m n : ℕ} (c : m.Coprime n) :
    C(UnitAddCircle × closedBall (0 : Fin 2 → ℝ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun p ↦ heegaard (readTime p.2, (angles c).symm (p.1, readTrans p.2)), by
    apply heegaard.continuous.comp; apply Continuous.prodMk
    · apply Continuous.subtype_mk; exact (((continuous_apply 0).comp
        (continuous_subtype_val.comp continuous_snd)).add continuous_const).div_const _
    · apply (angles c).symm.continuous.comp; apply continuous_fst.prodMk
      exact (AddCircle.continuous_mk' (1:ℝ)).comp (((continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_snd)).div_const _)⟩
private lemma trans_onto (v : UnitAddCircle) : ∃ a : ℝ, |a| ≤ 1 ∧
    ((a/2 : ℝ) : UnitAddCircle) = v := by
  let r := AddCircle.equivIco (1:ℝ) (-1/2) v
  refine ⟨2*r.val, abs_le.mpr ⟨by linarith [r.2.1], by linarith [r.2.2]⟩, ?_⟩
  rw [show 2*r.val/2 = r.val by ring]; exact AddCircle.coe_equivIco
private lemma sheet_surj {m n : ℕ} (c : m.Coprime n) : Surjective (sheet c) := by
  intro v; obtain ⟨⟨t, x, y⟩, rfl⟩ := heegaard_quotient.surjective v
  obtain ⟨a, ha, eq⟩ := trans_onto ((angles c) (x, y)).2
  let z : closedBall (0 : Fin 2 → ℝ) 1 := ⟨![2*t.val-1, a], by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i; exacts [abs_le.mpr ⟨by dsimp; linarith [t.2.1], by dsimp; linarith
      [t.2.2]⟩, ha]⟩
  refine ⟨(((angles c) (x, y)).1, z), ?_⟩; apply congrArg heegaard; apply Prod.ext
  · apply Subtype.ext; change (2*t.val-1+1)/2 = _; ring
  · change (angles c).symm (_, ((a/2:ℝ):UnitAddCircle)) = _; rw [eq]
    exact (angles c).symm_apply_apply _
private lemma phase_eq {a b : ℝ} (ha : |a| < 1) (hb : |b| ≤ 1)
    (e : ((a / 2 : ℝ) : UnitAddCircle) = (b / 2 : ℝ)) : a = b := by
  have h : (((a-b)/2 : ℝ) : UnitAddCircle) = 0 := by rw [sub_div, AddCircle.coe_sub, e, sub_self]
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h; rw [zsmul_eq_mul, mul_one] at hi
  have l : -1 < i := by
    exact_mod_cast (by linarith [(abs_lt.mp ha).1, (abs_le.mp hb).2] : (-1:ℝ) < i)
  have r : i < 1 := by exact_mod_cast (by linarith [(abs_lt.mp ha).2, (abs_le.mp hb).1] : (i:ℝ) < 1)
  obtain rfl : i = 0 := by omega
  norm_num at hi; linarith
private lemma sheet_off {m n : ℕ} (c : m.Coprime n) (p : UnitAddCircle × closedBall
    (0 : Fin 2 → ℝ) 1) :
    sheet c p ∈ exterior m n ↔ p.2.val ≠ 0 := by
  change heegaard _ ∈ _ ↔ _; rw [off c, Homeomorph.apply_symm_apply]
  have zero (h : readTime p.2 = half) (e : readTrans p.2 = 0) : p.2.val = 0 := by
    have et := congrArg Subtype.val h; change (p.2.val 0+1)/2 = 1/2 at et
    have at₁ := (phase_eq (a := 0) (b := p.2.val 1) (by norm_num)
      ((pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp p.2.2) 1) (by simpa
        [readTrans] using e.symm))
    funext i; fin_cases i; exacts [by dsimp; linarith, at₁.symm]
  constructor
  · rintro (h|h) eq
    · apply h; apply Subtype.ext; change (p.2.val 0+1)/2 = 1/2; rw [eq]; norm_num
    · apply h; change ((p.2.val 1 / 2 : ℝ) : UnitAddCircle) = 0; rw [eq]; norm_num
  · intro h; by_contra! bad; exact h (zero bad.1 bad.2)
private lemma sheet_unique {m n : ℕ} (c : m.Coprime n) {p q : UnitAddCircle × closedBall
    (0 : Fin 2 → ℝ) 1}
    (lt : ‖p.2.val‖ < 1) (e : sheet c p = sheet c q) : p = q := by
  obtain ⟨t, hx, hy⟩ := (heegaard_eq ..).mp e
  have h i : |p.2.val i| < 1 := (norm_le_pi_norm p.2.val i).trans_lt lt
  have et := congrArg Subtype.val t; change (p.2.val 0+1)/2 = (q.2.val 0+1)/2 at et
  have h₀ : readTime p.2 ≠ 0 := by intro v; have ev := congrArg Subtype.val v
                                   change (p.2.val 0+1)/2 = 0 at ev; linarith [(abs_lt.mp (h 0)).1]
  have h₁ : readTime p.2 ≠ 1 := by intro v; have ev := congrArg Subtype.val v
                                   change (p.2.val 0+1)/2 = 1 at ev; linarith [(abs_lt.mp (h 0)).2]
  have ea := (angles c).symm.injective (Prod.ext (hx.resolve_left h₁) (hy.resolve_left h₀))
  refine Prod.ext (congrArg (fun z : UnitAddCircle × UnitAddCircle ↦ z.1) ea) ?_; apply Subtype.ext
  funext i; fin_cases i
  · change p.2.val 0 = q.2.val 0; linarith
  · exact phase_eq (h 1) ((pi_norm_le_iff_of_nonneg zero_le_one).mp
      (mem_closedBall_zero_iff.mp q.2.2) 1)
      (congrArg (fun z : UnitAddCircle × UnitAddCircle ↦ z.2) ea)

private def punctSheet {m n : ℕ} (c : m.Coprime n) := (sheet c).restrictPreimage (exterior m n)
private lemma punctQ {m n : ℕ} (c : m.Coprime n) : IsQuotientMap (punctSheet c) :=
  (IsQuotientMap.of_surjective_continuous (sheet_surj c)
    (sheet c).continuous).restrictPreimage_isOpen (exterior_open m n)
-- Push each punctured square onto its frame. Only frame points are identified,
-- and all of them stay fixed, including both sides of the cut.
private def scale {m n : ℕ} (c : m.Coprime n) (s : I) (v : ↥(sheet c ⁻¹' exterior m n)) :=
  (1-s.val) + s.val * ‖v.val.2.val‖⁻¹
private lemma scale_pos {m n : ℕ} (c : m.Coprime n) (s : I) (v) : 0 < scale c s v := by
  have N := norm_pos_iff.mpr ((sheet_off c _).mp v.2); unfold scale
  rcases eq_or_lt_of_le s.2.1 with e | h
  · rw [← e]; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2) (mul_pos h (inv_pos.mpr N))
private lemma scaled_norm {m n : ℕ} (c : m.Coprime n) (s : I) (v) :
    ‖scale c s v • v.val.2.val‖ = (1-s.val)*‖v.val.2.val‖+s.val := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos ..)]; unfold scale
  rw [add_mul, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ((sheet_off c _).mp v.2)), mul_one]
private def move {m n : ℕ} (c : m.Coprime n) (s : I) (v : ↥(sheet c ⁻¹' exterior m n)) :
    ↥(sheet c ⁻¹' exterior m n) := by
  let z : closedBall (0 : Fin 2 → ℝ) 1 :=
    ⟨scale c s v • v.val.2.val, mem_closedBall_zero_iff.mpr (by
    rw [scaled_norm]; nlinarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.val.2.2)
      (sub_nonneg.mpr s.2.2)])⟩
  exact ⟨(v.val.1, z), (sheet_off ..).mpr (smul_ne_zero (scale_pos ..).ne'
    ((sheet_off c _).mp v.2))⟩
private lemma fixed {m n : ℕ} (c : m.Coprime n) (s : I) (v : ↥(sheet c ⁻¹' exterior m n))
    (h : ‖v.val.2.val‖ = 1) : move c s v = v := by
  apply Subtype.ext; refine Prod.ext rfl ?_; apply Subtype.ext; change scale c s v • _ = _
  rw [show scale c s v = 1 by unfold scale; rw [h]; ring, one_smul]
private def push {m n : ℕ} (c : m.Coprime n) : C(I × ↥(sheet c ⁻¹' exterior m n), exterior m n) :=
  (punctSheet c).comp ⟨fun p ↦ move c p.1 p.2, by
    have hn (p : I × ↥(sheet c ⁻¹' exterior m n)) : ‖p.2.val.2.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((sheet_off c _).mp p.2.2)
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    apply Continuous.subtype_mk
    change Continuous fun p : I × ↥(sheet c ⁻¹' exterior m n) ↦ scale c p.1 p.2 • p.2.val.2.val
    unfold scale; fun_prop (disch := first | exact hn | exact hn _)⟩
private def pTime {m n : ℕ} (c : m.Coprime n) := (ContinuousMap.id I).prodMap (punctSheet c)
private lemma pquot {m n : ℕ} (c : m.Coprime n) : IsQuotientMap (pTime c) :=
  (punctQ c).prodMap_right
private lemma respects {m n : ℕ} (c : m.Coprime n) : FactorsThrough (push c) (pTime c) := by
  rintro ⟨s, p⟩ ⟨s', q⟩ e; obtain rfl : s = s' := congrArg (fun u : I × exterior m n ↦ u.1) e
  have eq : sheet c p.val = sheet c q.val := congrArg (fun u : I × exterior m n ↦ u.2.val) e
  by_cases h : p = q; · rw [h]
  have front (x y : ↥(sheet c ⁻¹' exterior m n)) (he : sheet c x.val = sheet c y.val)
    (ne : x ≠ y) : ‖x.val.2.val‖ = 1 :=
    eq_of_le_of_not_lt (mem_closedBall_zero_iff.mp x.val.2.2) fun lt ↦ ne (Subtype.ext
      (sheet_unique c lt he))
  change punctSheet c (move c s p) = punctSheet c (move c s q)
  rw [fixed c s p (front _ _ eq h), fixed c s q (front _ _ eq.symm (Ne.symm h))]
  exact Subtype.ext eq

private lemma sum_onto (k : ℕ) (hk : 0 < k) (d a : UnitAddCircle) :
    ∃ u : UnitAddCircle, k • u + d = a := by
  let r := (AddCircle.equivIco (1:ℝ) 0 (a-d)).val
  refine ⟨((r/k:ℝ):UnitAddCircle), ?_⟩; rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
    show (k:ℝ)*(r/k) = r by field_simp [(show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne')]]
  exact (congrArg (· + d) (show (r : UnitAddCircle) = a-d from AddCircle.coe_equivIco)).trans
    (sub_add_cancel ..)
private lemma norm_max (z : Fin 2 → ℝ) : ‖z‖ = max |z 0| |z 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left ..))).mpr
    intro i; fin_cases i; exacts [le_max_left .., le_max_right ..]
  · exact max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
private lemma on_spine {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : m.Coprime n)
    (v : ↥(sheet c ⁻¹' exterior m n)) (h : ‖v.val.2.val‖ = 1) : punctSheet c v ∈ range
      (ribbon c) := by
  let z := v.val.2; let t := readTime z; let a := (angles c).symm (v.val.1, readTrans z)
  have hit (s : I) (u : UnitAddCircle) (p : heegaard (s, (angles c).symm (u, v₀.val)) = heegaard
    (t, a)) :
      punctSheet c v ∈ range (ribbon c) := ⟨(s, u), Subtype.ext p⟩
  change ‖z.val‖ = 1 at h; rw [norm_max] at h
  rcases le_total |z.val 0| |z.val 1| with h₀ | h₁
  · rw [max_eq_right h₀] at h; apply hit t v.val.1; suffices ev : readTrans z = v₀.val by rw [← ev]
    change ((z.val 1 / 2 : ℝ) : UnitAddCircle) = ((1/2:ℝ):UnitAddCircle)
    rcases (abs_eq zero_le_one).mp h with e|e
    · rw [e]
    · rw [e, ← AddCircle.coe_add_period (1:ℝ) (-1/2)]; norm_num
  · rw [max_eq_left h₁] at h; rcases (abs_eq zero_le_one).mp h with e|e
    · have et : t = 1 := Subtype.ext (by change (z.val 0+1)/2 = 1; rw [e]; norm_num)
      obtain ⟨u, hu⟩ := sum_onto n hn (m.gcdA n • v₀.val) a.2
      apply hit 1 u; apply (heegaard_eq ..).mpr
      exact ⟨et.symm, Or.inl rfl, Or.inr (by simpa [angles] using hu)⟩
    · have et : t = 0 := Subtype.ext (by change (z.val 0+1)/2 = 0; rw [e]; norm_num)
      obtain ⟨u, hu⟩ := sum_onto m hm (-(m.gcdB n • v₀.val)) a.1
      apply hit 0 u; apply (heegaard_eq ..).mpr
      exact ⟨et.symm, Or.inr (by simpa [angles, sub_eq_add_neg] using hu), Or.inl rfl⟩
private lemma ribbon_rep {m n : ℕ} (c : m.Coprime n) (p : I × UnitAddCircle) :
    ∃ z : ↥(sheet c ⁻¹' exterior m n), punctSheet c z = ribbon c p ∧ ‖z.val.2.val‖ = 1 := by
  let w : closedBall (0 : Fin 2 → ℝ) 1 := ⟨![2*p.1.val-1, 1], by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i; exacts [abs_le.mpr ⟨by dsimp; linarith [p.1.2.1], by dsimp; linarith
      [p.1.2.2]⟩, by norm_num]⟩
  have nz : w.val ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1 : (1:ℝ) = 0)
  refine ⟨⟨(p.2, w), (sheet_off c _).mpr nz⟩, Subtype.ext ?_, ?_⟩
  · change heegaard (readTime w, (angles c).symm _) = heegaard (p.1, (angles c).symm _)
    rw [show readTime w = p.1 from Subtype.ext (by change (2*p.1.val-1+1)/2 = _; ring)]; rfl
  · exact le_antisymm (mem_closedBall_zero_iff.mp w.2) (by simpa [w] using norm_le_pi_norm w.val 1)
private def sweep {m n : ℕ} (c : m.Coprime n) := (pquot c).lift (push c) (respects c)
private lemma sweep_at {m n : ℕ} (c : m.Coprime n) (s : I) (p : ↥(sheet c ⁻¹' exterior m n)) :
    sweep c (s, punctSheet c p) = punctSheet c (move c s p) :=
  DFunLike.congr_fun ((pquot c).lift_comp (push c) (respects c)) (s, p)

/-- **For positive coprime `m` and `n`, the two power cylinders form a deformation retract of the
spherical torus-knot complement.**
Both core circles and the cylinder joining them are fixed throughout the deformation.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Example 1.24, pp. 47–49. -/
public theorem onto_ribbon {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : m.Coprime n) :
    ∃ r : C(exterior m n, range (ribbon c)),
      Nonempty ((ContinuousMap.id _).HomotopyRel ((ContinuousMap.subtypeVal _).comp r) (range
        (ribbon c))) := by
  have last (z) : sweep c (1, z) ∈ range (ribbon c) := by
    obtain ⟨p, rfl⟩ := (punctQ c).surjective z; rw [sweep_at]; apply on_spine hm hn
    change ‖scale c 1 p • _‖ = 1; rw [scaled_norm]; simp
  let r : C(exterior m n, range (ribbon c)) := ⟨fun z ↦ ⟨sweep c (1, z), last z⟩,
    ((sweep c).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ⟨⟨⟨sweep c, ?_, fun _ ↦ rfl⟩, ?_⟩⟩⟩
  · rintro z; obtain ⟨p, rfl⟩ := (punctQ c).surjective z
    change sweep c (0, punctSheet c p) = punctSheet c p
    rw [sweep_at]; apply congrArg (punctSheet c); apply Subtype.ext; refine Prod.ext rfl ?_
    apply Subtype.ext; change scale c 0 p • _ = _; simp [scale]
  · rintro t y ⟨p, rfl⟩; obtain ⟨z, hz, hnorm⟩ := ribbon_rep c p
    change sweep c (t, ribbon c p) = ribbon c p; rw [← hz, sweep_at, fixed c t z hnorm]

end TorusKnot
end
