/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Topology.Configuration.Evaluation

/-!
# Ordered simplices in the unit interval and the clipping homotopy

The ordered simplex `unitInterval.OrderedSimplex n` is the space of monotone `n`-tuples
`u 0 ≤ u 1 ≤ ⋯` in the unit interval. For `n = 3` it is the simplex
`{(x, y, z) | 0 ≤ x ≤ y ≤ z ≤ 1}` that Budney and Gabai use as the relevant component of the
compactified configuration space `C₃⟨I⟩` (Notation 12.4). It is compact, and the coordinatewise
straight-line homotopy `unitInterval.OrderedSimplex.lineMapHomotopy` joins any two maps into it;
in particular it is contractible.

Given closed intervals `[l i, r i]` of the unit interval, each lying strictly to the left of
the next, the coordinatewise retraction `unitInterval.clip` onto them sends every tuple to a
strictly increasing one. For three intervals, the last of them a point, this is the retraction
`p = (p₁, p₂, p₃)` of Budney and Gabai's Definition 12.12. The straight-line path from a
monotone tuple to its clipping is strictly increasing at every positive time, so for an
injective map `γ` of the unit interval its images are pairwise distinct: every point of the
ordered simplex is `γ`-ready in the sense of Definition 12.12. For three intervals this is
Lemma 12.13; the statement for `n` intervals is derived here. The map
`unitInterval.OrderedSimplex.clipEvaluation` packages the evaluation as a continuous map into
the ordered configuration space. Finally, a coordinate outside the interior of its interval stays
outside it along the whole path, the exclusion used in the proof of Proposition 12.15.

## References

* R. Budney and D. Gabai, *Knotted 3-balls in S⁴*, arXiv:1912.09029v3 (2021),
  Notation 12.4, Definition 12.12, Lemma 12.13 and Proposition 12.15,
  https://arxiv.org/abs/1912.09029v3
-/

@[expose] public noncomputable section

open Function Set
open scoped unitInterval

namespace unitInterval

/-! ### Straight lines in the unit interval -/

/-- The point `(1 - t) • a + t • b` of the unit interval, given by Mathlib's
`AffineMap.lineMap`. -/
def lineMap (a b t : I) : I :=
  ⟨AffineMap.lineMap (a : ℝ) b (t : ℝ), (convex_Icc 0 1).lineMap_mem a.2 b.2 t.2⟩

variable {a a' b b' t : I}

@[simp]
lemma coe_lineMap (a b t : I) : (lineMap a b t : ℝ) = AffineMap.lineMap (a : ℝ) b (t : ℝ) :=
  rfl

@[simp]
lemma lineMap_zero (a b : I) : lineMap a b 0 = a :=
  Subtype.ext <| AffineMap.lineMap_apply_zero _ _

@[simp]
lemma lineMap_one (a b : I) : lineMap a b 1 = b :=
  Subtype.ext <| AffineMap.lineMap_apply_one _ _

@[simp]
lemma lineMap_self (a t : I) : lineMap a a t = a :=
  Subtype.ext <| AffineMap.lineMap_same_apply _ _

lemma lineMap_mono (ha : a ≤ a') (hb : b ≤ b') : lineMap a b t ≤ lineMap a' b' t :=
  lineMap_mono_endpoints (E := ℝ) ha hb t.2.1 t.2.2

lemma lineMap_lt_lineMap (ha : a ≤ a') (hb : b < b') (ht : 0 < t) :
    lineMap a b t < lineMap a' b' t :=
  (lineMap_mono_left (E := ℝ) ha t.2.2).trans_lt (lineMap_strict_mono_right (E := ℝ) hb ht)

@[fun_prop]
lemma _root_.Continuous.unitInterval_lineMap {X : Type*} [TopologicalSpace X] {f g h : X → I}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ lineMap (f x) (g x) (h x) := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_ring']
  fun_prop

/-! ### Ordered simplices -/

/-- The ordered simplex of monotone `n`-tuples `u 0 ≤ u 1 ≤ ⋯` in the unit interval. -/
abbrev OrderedSimplex (n : ℕ) := {u : Fin n → I // Monotone u}

variable {n : ℕ}

lemma isClosed_setOf_monotone : IsClosed {u : Fin n → I | Monotone u} := by
  simp only [Monotone, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)

instance : CompactSpace (OrderedSimplex n) :=
  isCompact_iff_compactSpace.mp isClosed_setOf_monotone.isCompact

instance : Inhabited (OrderedSimplex n) :=
  ⟨⟨fun _ ↦ 0, monotone_const⟩⟩

namespace OrderedSimplex

/-- The coordinatewise point `(1 - t) • p + t • q` of the ordered simplex. -/
def lineMap (p q : OrderedSimplex n) (t : I) : OrderedSimplex n :=
  ⟨fun i ↦ unitInterval.lineMap (p.1 i) (q.1 i) t, fun _ _ hij ↦ lineMap_mono (p.2 hij) (q.2 hij)⟩

@[simp]
lemma coe_lineMap_apply (p q : OrderedSimplex n) (t : I) (i : Fin n) :
    (lineMap p q t : Fin n → I) i = unitInterval.lineMap (p.1 i) (q.1 i) t :=
  rfl

@[fun_prop]
lemma _root_.Continuous.orderedSimplex_lineMap {X : Type*} [TopologicalSpace X]
    {f g : X → OrderedSimplex n} {h : X → I} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun x ↦ lineMap (f x) (g x) (h x) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i ↦ ?_
  have hf' : Continuous fun x ↦ (f x).1 i := (continuous_apply i).comp (by fun_prop)
  have hg' : Continuous fun x ↦ (g x).1 i := (continuous_apply i).comp (by fun_prop)
  exact hf'.unitInterval_lineMap hg' hh

/-- If the target tuple is strictly increasing, then every point of the straight-line path to it
at a positive time is strictly increasing. -/
lemma strictMono_lineMap (p q : OrderedSimplex n) (hq : StrictMono q.1) {t : I} (ht : 0 < t) :
    StrictMono (lineMap p q t).1 :=
  fun _ _ hij ↦ lineMap_lt_lineMap (p.2 hij.le) (hq hij) ht

/-- The coordinatewise straight-line homotopy between two maps into the ordered simplex. -/
def lineMapHomotopy {X : Type*} [TopologicalSpace X] (f g : C(X, OrderedSimplex n)) :
    f.Homotopy g where
  toFun z := lineMap (f z.2) (g z.2) z.1
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext <| funext fun i ↦ by simp
  map_one_left x := Subtype.ext <| funext fun i ↦ by simp

@[simp]
lemma lineMapHomotopy_apply {X : Type*} [TopologicalSpace X] (f g : C(X, OrderedSimplex n))
    (z : I × X) : lineMapHomotopy f g z = lineMap (f z.2) (g z.2) z.1 :=
  rfl

instance : ContractibleSpace (OrderedSimplex n) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨default, ⟨lineMapHomotopy _ _⟩⟩

end OrderedSimplex

/-! ### Clipping to separated intervals -/

variable (l r : Fin n → I) (hlr : ∀ i, l i ≤ r i)

/-- The coordinatewise retraction of an `n`-tuple onto the closed intervals `[l i, r i]`,
given by Mathlib's `Set.projIcc`. -/
def clip (u : Fin n → I) : Fin n → I :=
  fun i ↦ (projIcc (l i) (r i) (hlr i) (u i) : I)

lemma clip_mem (u : Fin n → I) (i : Fin n) : clip l r hlr u i ∈ Icc (l i) (r i) :=
  (projIcc (l i) (r i) (hlr i) (u i)).2

lemma clip_of_mem {u : Fin n → I} {i : Fin n} (hu : u i ∈ Icc (l i) (r i)) :
    clip l r hlr u i = u i :=
  congrArg Subtype.val (projIcc_of_mem (hlr i) hu)

lemma continuous_clip : Continuous (clip l r hlr) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp <|
    continuous_projIcc.comp (continuous_apply i)

/-- If each interval lies strictly to the left of the next, clipping produces strictly
increasing tuples. -/
lemma strictMono_clip (hsep : ∀ i j, i < j → r i < l j) (u : Fin n → I) :
    StrictMono (clip l r hlr u) :=
  fun i j hij ↦ ((clip_mem l r hlr u i).2.trans_lt (hsep i j hij)).trans_le (clip_mem l r hlr u j).1

namespace OrderedSimplex

variable (hsep : ∀ i j, i < j → r i < l j)

/-- Clipping to separated intervals, as a map of the ordered simplex to itself. For three
intervals, the last of them a point, this is the retraction `p` of Budney and Gabai's
Definition 12.12; the version for `n` intervals is derived here. -/
def clip : C(OrderedSimplex n, OrderedSimplex n) where
  toFun p := ⟨unitInterval.clip l r hlr p.1, (strictMono_clip l r hlr hsep p.1).monotone⟩
  continuous_toFun := ((continuous_clip l r hlr).comp continuous_subtype_val).subtype_mk _

@[simp]
lemma coe_clip_apply (p : OrderedSimplex n) :
    (clip l r hlr hsep p : Fin n → I) = unitInterval.clip l r hlr p.1 :=
  rfl

/-- For an injective map `γ` of the unit interval, at every positive time the straight-line path
from a point of the ordered simplex to its clipping evaluates under `γ` to pairwise distinct
points. For three intervals, the last of them a point, this is Budney and Gabai's Lemma 12.13
(every point is `γ`-ready); the statement for `n` separated intervals is derived here. -/
lemma injective_comp_lineMap_clip {X : Type*} {γ : I → X} (hγ : Injective γ)
    (p : OrderedSimplex n) {t : I} (ht : 0 < t) :
    Injective (γ ∘ (lineMap p (clip l r hlr hsep p) t).1) :=
  hγ.comp (strictMono_lineMap p _ (strictMono_clip l r hlr hsep p.1) ht).injective

/-- The evaluation of the clipping homotopy of Budney and Gabai's Definition 12.12 under an
injective path `γ`, at positive times, as a continuous map into the ordered configuration
space. -/
def clipEvaluation {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (hγ : Injective γ) :
    C({t : I // 0 < t} × OrderedSimplex n, ConfigurationSpace (Fin n) X) :=
  ConfigurationSpace.lift
    ⟨fun z i ↦ γ ((lineMap z.2 (clip l r hlr hsep z.2) z.1.1).1 i), continuous_pi fun i ↦
      γ.continuous.comp <| (continuous_apply i).comp <| continuous_subtype_val.comp <|
        continuous_snd.orderedSimplex_lineMap ((clip l r hlr hsep).continuous.comp continuous_snd)
          (continuous_subtype_val.comp continuous_fst)⟩
    fun z ↦ injective_comp_lineMap_clip l r hlr hsep hγ z.2 z.1.2

@[simp]
lemma coe_clipEvaluation_apply {X : Type*} [TopologicalSpace X] (γ : C(I, X))
    (hγ : Injective γ) (z : {t : I // 0 < t} × OrderedSimplex n) (i : Fin n) :
    (clipEvaluation l r hlr hsep γ hγ z : Fin n → X) i =
      γ (unitInterval.lineMap (z.2.1 i) (unitInterval.clip l r hlr z.2.1 i) z.1.1) :=
  rfl

end OrderedSimplex

/-- A point outside the open interval `(l, r)` stays outside it along the straight-line path to
its retraction onto `[l, r]`. This is the exclusion used in the proof of Budney and Gabai's
Proposition 12.15. -/
lemma lineMap_projIcc_notMem_Ioo {l r x : I} (h : l ≤ r) (hx : x ∉ Ioo l r) (t : I) :
    lineMap x (projIcc l r h x) t ∉ Ioo l r := by
  rintro ⟨h₁, h₂⟩
  rcases le_or_gt x l with hxl | hlx
  · rw [projIcc_of_le_left h hxl] at h₁
    exact h₁.not_ge ((lineMap_mono hxl le_rfl).trans_eq (lineMap_self l t))
  · have hrx : r ≤ x := not_lt.1 fun hxr ↦ hx ⟨hlx, hxr⟩
    rw [projIcc_of_right_le h hrx] at h₂
    exact h₂.not_ge ((lineMap_self r t).symm.trans_le (lineMap_mono hrx le_rfl))

end unitInterval
