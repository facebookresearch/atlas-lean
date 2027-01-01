/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.Linarith

/-!
# Local modifications of branching random walks

For discrete-time branching random walks, changing reproduction laws on a set preserves
avoidance of that set and the componentwise order between its extinction vector and any
other extinction vector. The model uses the extremal fixed points of the offspring
generating map.

The statement follows the ATLAS page *Local modifications preserve extinction order*,
Setting and Theorem. The page credits D. Bertacchi and F. Zucca, *On the Critical
Parameters of Branching Random Walks*, Mathematics 13 (2025), 2962, §2 and Theorem 3.2.
-/

noncomputable section

open MeasureTheory Set
open scoped unitInterval ENNReal

namespace BranchingRandomWalk

variable {X : Type*}

-- A four-point inequality stable under multiplication of nonnegative functions.
private lemma mul_pair {a b c d e f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hh : 0 ≤ h) (had : a ≤ d) (hbd : b ≤ d)
    (heh : e ≤ h) (hfh : f ≤ h) (hab : a + b ≤ c + d) (hef : e + f ≤ g + h) :
    a * e + b * f ≤ c * g + d * h := by
  rcases le_total (a + b) d with hl | hl
  · linarith only [mul_le_mul_of_nonneg_left heh ha, mul_le_mul_of_nonneg_left hfh hb,
      mul_le_mul_of_nonneg_right hl hh, mul_nonneg hc hg]
  · linarith only [mul_nonneg (sub_nonneg.mpr had) (sub_nonneg.mpr hfh),
      mul_nonneg (sub_nonneg.mpr hbd) (sub_nonneg.mpr heh),
      mul_le_mul_of_nonneg_left hef (sub_nonneg.mpr hl), mul_le_mul_of_nonneg_right hab hg]

private lemma prod_mono {a b : X → I} (hab : a ≤ b) (s : Multiset X) :
    (s.map a).prod ≤ (s.map b).prod :=
  Multiset.prod_map_le_prod_map₀ a b (fun _ _ => bot_le) (fun x _ => hab x)

private lemma prod_pair {a b c d : X → I} (ha : a ≤ d) (hb : b ≤ d)
    (hab : ∀ x, (a x : ℝ) + b x ≤ (c x : ℝ) + d x) (s : Multiset X) :
    ((s.map a).prod : ℝ) + (s.map b).prod ≤ ((s.map c).prod : ℝ) + (s.map d).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Icc.coe_mul]
    exact mul_pair (a x).2.1 (b x).2.1 (c x).2.1 (s.map c).prod.2.1 (s.map d).prod.2.1
      (ha x) (hb x) (prod_mono ha s) (prod_mono hb s) (hab x) ih

private def FourPoint (G : (X → I) →o (X → I)) : Prop :=
  ∀ {a b c d : X → I}, a ≤ d → b ≤ d → (∀ x, (a x : ℝ) + b x ≤ (c x : ℝ) + d x) →
    ∀ x, (G a x : ℝ) + G b x ≤ (G c x : ℝ) + G d x

section GeneratingMap

variable [Countable X] [MeasurableSpace (X →₀ ℕ)] [MeasurableSingletonClass (X →₀ ℕ)]
    (μ : X → Measure (X →₀ ℕ)) [∀ x, IsProbabilityMeasure (μ x)]

private def monomial (z : X → I) (f : X →₀ ℕ) : ℝ :=
  ((f.toMultiset.map z).prod : ℝ)

private lemma integrable_monomial (z : X → I) (x : X) : Integrable (monomial z) (μ x) := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
  apply ae_of_all
  intro f
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ monomial z f from (f.toMultiset.map z).prod.2.1)]
  exact (f.toMultiset.map z).prod.2.2

private def generating : (X → I) →o (X → I) where
  toFun z x := ⟨∫ f, monomial z f ∂μ x, by
    refine ⟨integral_nonneg (fun f => (f.toMultiset.map z).prod.2.1), ?_⟩
    have h := integral_mono (integrable_monomial μ z x) (integrable_const (1 : ℝ))
      (fun f => (f.toMultiset.map z).prod.2.2)
    simpa using h⟩
  monotone' a b hab x := integral_mono (integrable_monomial μ a x)
    (integrable_monomial μ b x) fun f => prod_mono hab f.toMultiset

private lemma generating_fourPoint : FourPoint (generating μ) := by
  intro a b c d ha hb hab x
  change (∫ f, monomial a f ∂μ x) + (∫ f, monomial b f ∂μ x) ≤
    (∫ f, monomial c f ∂μ x) + (∫ f, monomial d f ∂μ x)
  rw [← integral_add (integrable_monomial μ a x) (integrable_monomial μ b x),
    ← integral_add (integrable_monomial μ c x) (integrable_monomial μ d x)]
  exact integral_mono ((integrable_monomial μ a x).add (integrable_monomial μ b x))
    ((integrable_monomial μ c x).add (integrable_monomial μ d x))
    fun f => prod_pair ha hb hab f.toMultiset

end GeneratingMap

section Comparison

variable (G H : (X → I) →o (X → I)) (A B : Set X)

-- Greatest post-fixed vector vanishing on A; least pre-fixed vector above it.
private def avoid : X → I := sSup {z | (∀ x ∈ A, z x = 0) ∧ z ≤ G z}

private def extinction : X → I := sInf {z | avoid G A ≤ z ∧ G z ≤ z}

private lemma avoid_zero {x : X} (hx : x ∈ A) : avoid G A x = 0 := by
  apply le_antisymm _ bot_le
  rw [avoid, sSup_apply]
  exact iSup_le fun z => (z.property.1 x hx).le

private lemma avoid_post : avoid G A ≤ G (avoid G A) :=
  sSup_le fun _ hz => hz.2.trans (G.mono (le_sSup hz))

private lemma avoid_le_extinction : avoid G A ≤ extinction G A :=
  le_sInf fun _ hz => hz.1

private lemma extinction_pre : G (extinction G A) ≤ extinction G A :=
  le_sInf fun _ hz => (G.mono (sInf_le hz)).trans hz.2

variable {G H A B}

private lemma avoid_congr (h : ∀ z x, x ∉ A → G z x = H z x) :
    avoid G A = avoid H A := by
  have aux (F K : (X → I) →o (X → I)) (hk : ∀ z x, x ∉ A → F z x = K z x) :
      avoid F A ≤ avoid K A := by
    refine le_sSup ⟨fun _ hx => avoid_zero F A hx, fun x => ?_⟩
    by_cases hx : x ∈ A
    · rw [avoid_zero F A hx]; exact bot_le
    · rw [← hk _ _ hx]; exact avoid_post F A x
  exact le_antisymm (aux G H h) (aux H G fun z x hx => (h z x hx).symm)

-- The positive part of u + v - 1 vanishes on both sets and is post-fixed for H.
private lemma joint_bound (hg : FourPoint G) (h : ∀ z x, x ∉ A → G z x = H z x)
    (B : Set X) (x : X) :
    (avoid G A x : ℝ) + avoid G B x ≤ (avoid H B x : ℝ) + 1 := by
  let u := avoid G A
  let v := avoid G B
  let w : X → I := fun y => ⟨max 0 ((u y : ℝ) + v y - 1), le_max_left _ _,
    max_le zero_le_one (by linarith only [(u y).2.2, (v y).2.2])⟩
  have hw (y : X) : (u y : ℝ) + v y ≤ (w y : ℝ) + (1 : X → I) y := by
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  have hw' : w ≤ avoid H B := by
    refine le_sSup ⟨?_, ?_⟩
    · intro y hy
      apply Subtype.ext
      exact max_eq_left (by change (u y : ℝ) + avoid G B y - 1 ≤ 0
                            rw [avoid_zero G B hy, Icc.coe_zero]; linarith only [(u y).2.2])
    · intro y
      change max 0 ((u y : ℝ) + v y - 1) ≤ (H w y : ℝ)
      refine max_le (H w y).2.1 ?_
      by_cases hy : y ∈ A
      · have hu : (u y : ℝ) = 0 := Icc.coe_eq_zero.mpr (avoid_zero G A hy)
        linarith only [hu, (v y).2.2, (H w y).2.1]
      · rw [← h w y hy]
        have h₁ : (u y : ℝ) ≤ G u y := avoid_post G A y
        have h₂ : (v y : ℝ) ≤ G v y := avoid_post G B y
        have hfour := hg (d := 1) le_top le_top hw y
        linarith only [h₁, h₂, hfour, (G 1 y).2.2]
  exact (hw x).trans (add_le_add_left (show (w x : ℝ) ≤ avoid H B x from hw' x) _)

-- A pre-fixed majorant for G gives a first, weaker comparison with extinction under H.
private lemma double_bound (hg : FourPoint G) (h : ∀ z x, x ∉ A → G z x = H z x)
    (hAB : extinction G A ≤ extinction G B) (x : X) :
    (avoid G A x : ℝ) + avoid G A x ≤ (extinction H B x : ℝ) + 1 := by
  let u := avoid G A
  let t := extinction H B
  let z : X → I := fun y => ⟨min 1 ((t y : ℝ) + 1 - u y),
    le_min zero_le_one (by linarith only [(u y).2.2, (t y).2.1]), min_le_left _ _⟩
  have hz (y : X) : (u y : ℝ) + z y ≤ (t y : ℝ) + (1 : X → I) y := by
    exact le_sub_iff_add_le'.mp (min_le_right _ _)
  have hz' : extinction G B ≤ z := by
    refine sInf_le ⟨?_, ?_⟩
    · intro y
      change (avoid G B y : ℝ) ≤ min 1 ((t y : ℝ) + 1 - u y)
      refine le_min (avoid G B y).2.2 ?_
      have ht : (avoid H B y : ℝ) ≤ t y := avoid_le_extinction H B y
      exact le_sub_iff_add_le'.mpr ((joint_bound hg h B y).trans (by gcongr))
    · intro y
      change (G z y : ℝ) ≤ min 1 ((t y : ℝ) + 1 - u y)
      refine le_min (G z y).2.2 ?_
      by_cases hy : y ∈ A
      · have hu : (u y : ℝ) = 0 := Icc.coe_eq_zero.mpr (avoid_zero G A hy)
        linarith only [hu, (G z y).2.2, (t y).2.1]
      · have hu : (u y : ℝ) ≤ G u y := avoid_post G A y
        have ht : (G t y : ℝ) ≤ t y := by rw [h t y hy]; exact extinction_pre H B y
        have hfour := hg (d := 1) le_top le_top hz y
        linarith only [hu, ht, hfour, (G 1 y).2.2]
  have hux : (u x : ℝ) ≤ z x := ((avoid_le_extinction G A).trans (hAB.trans hz')) x
  exact (add_le_add le_rfl hux).trans (hz x)

-- Reflect the deficit across u. The resulting vector is post-fixed, so cannot exceed u.
private lemma transfer (hg : FourPoint G) (hh : FourPoint H)
    (h : ∀ z x, x ∉ A → G z x = H z x) (hAB : extinction G A ≤ extinction G B) :
    extinction H A ≤ extinction H B := by
  let u := avoid H A
  let t := extinction H B
  have hb (x : X) : (u x : ℝ) + u x ≤ (t x : ℝ) + 1 := by
    rw [show u = avoid G A from (avoid_congr h).symm]
    exact double_bound hg h hAB x
  let p : X → I := fun x => ⟨max (u x : ℝ) ((u x : ℝ) + u x - t x),
    (u x).2.1.trans (le_max_left _ _), max_le (u x).2.2 (by linarith only [hb x])⟩
  have hup : u ≤ p := fun x => show (u x : ℝ) ≤ (p x : ℝ) from le_max_left _ _
  have hp (x : X) : (u x : ℝ) + u x ≤ (t x : ℝ) + p x :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  have hpu : p ≤ u := by
    refine le_sSup ⟨?_, ?_⟩
    · intro x hx
      have hu : (u x : ℝ) = 0 := Icc.coe_eq_zero.mpr (avoid_zero H A hx)
      apply Subtype.ext
      change max (u x : ℝ) ((u x : ℝ) + u x - t x) = 0
      rw [max_eq_left (by linarith only [hu, (t x).2.1]), hu]
    · intro x
      change max (u x : ℝ) ((u x : ℝ) + u x - t x) ≤ (H p x : ℝ)
      have hu : (u x : ℝ) ≤ H u x := avoid_post H A x
      have ht : (H t x : ℝ) ≤ t x := extinction_pre H B x
      exact max_le (hu.trans (H.mono hup x)) (by linarith only [hu, ht, hh hup hup hp x])
  refine sInf_le ⟨fun x => ?_, extinction_pre H B⟩
  have hpx : (p x : ℝ) ≤ u x := hpu x
  change (u x : ℝ) ≤ t x
  linarith only [hp x, hpx]

end Comparison

/-- **Local modifications preserve extinction order.** On a countable site space, let `μ`
and `ν` be reproduction laws on finite offspring configurations, one probability measure
per site. The mean row sums are uniformly bounded and in every communicating class some
site has a positive chance of a number of children in that class different from one.
These two regularity conditions are retained from the setting but are not needed for
the comparison. The generating map `G` averages the product over all children, with
multiplicity. We use its fixed-point model: `q₀` (no visit, counting generation zero)
is the greatest post-fixed vector vanishing on the specified set; `q` (eventual absence)
is the least pre-fixed vector dominating `q₀`.

Agreement off `A` gives identical `q₀` vectors for `A` and makes `q A ≤ q B` equivalent
for the two walks for every `B`. If the laws also agree off `B`, the same holds for
`q A = q B`. All vector relations are componentwise.

Statement: ATLAS, *Local modifications preserve extinction order*, Theorem, credited there
to D. Bertacchi and F. Zucca, *On the Critical Parameters of Branching Random Walks*,
Mathematics 13 (2025), 2962, Theorem 3.2. -/
public theorem localModification [Countable X] [MeasurableSpace (X →₀ ℕ)]
    [MeasurableSingletonClass (X →₀ ℕ)] (μ ν : X → Measure (X →₀ ℕ))
    [∀ x, IsProbabilityMeasure (μ x)] [∀ x, IsProbabilityMeasure (ν x)]
    (_regular : ∀ ρ ∈ ({μ, ν} : Set (X → Measure (X →₀ ℕ))),
      let m (x y : X) := ∫⁻ f, (f y : ℝ≥0∞) ∂ρ x
      let reaches := Relation.ReflTransGen (fun x y => 0 < m x y)
      let classOf (x : X) := {y | reaches x y ∧ reaches y x}
      (⨆ x, ∑' y, m x y) < ⊤ ∧ ∀ x, ∃ y ∈ classOf x,
        ρ y {f | f.sum (fun w _ => (classOf y).indicator f w) = 1} < 1)
    (A : Set X) (hA : EqOn μ ν Aᶜ) :
    let G (ρ : X → Measure (X →₀ ℕ)) (z : X → I) (x : X) :=
      ∫ f, ((f.toMultiset.map z).prod : ℝ) ∂ρ x
    let q₀ (ρ : X → Measure (X →₀ ℕ)) (S : Set X) :=
      sSup {z : X → I | (∀ x ∈ S, z x = 0) ∧ ∀ x, (z x : ℝ) ≤ G ρ z x}
    let q (ρ : X → Measure (X →₀ ℕ)) (S : Set X) :=
      sInf {z : X → I | q₀ ρ S ≤ z ∧ ∀ x, G ρ z x ≤ (z x : ℝ)}
    q₀ μ A = q₀ ν A ∧ ∀ B : Set X, (q μ A ≤ q μ B ↔ q ν A ≤ q ν B) ∧
      (EqOn μ ν Bᶜ → (q μ A = q μ B ↔ q ν A = q ν B)) := by
  have agree {S : Set X} (hs : EqOn μ ν Sᶜ) (z : X → I) (x : X) (hx : x ∉ S) :
      generating μ z x = generating ν z x := by
    apply Subtype.ext
    change (∫ f, monomial z f ∂μ x) = ∫ f, monomial z f ∂ν x
    rw [hs hx]
  have order {S T : Set X} (hs : EqOn μ ν Sᶜ) :
      extinction (generating μ) S ≤ extinction (generating μ) T ↔
        extinction (generating ν) S ≤ extinction (generating ν) T :=
    ⟨transfer (generating_fourPoint μ) (generating_fourPoint ν) (agree hs),
      transfer (generating_fourPoint ν) (generating_fourPoint μ)
        fun z x hx => (agree hs z x hx).symm⟩
  refine ⟨avoid_congr (agree hA), fun B => ⟨order hA, fun hB => ?_⟩⟩
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (order hA) (order hB)

end BranchingRandomWalk
