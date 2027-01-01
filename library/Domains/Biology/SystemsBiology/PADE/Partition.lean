/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFormula
public import Mathlib.Tactic.Inclusion.Core.ToSet
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rectangular partition of a piecewise-affine differential equation model

A comparison with a threshold fixes a switch interval. Comparisons with focal values also
fix the signs attained by each component of the differential inclusion, even on a face.
We use the componentwise interval extension, not a claim that its product equals the joint
convex hull of limiting vector fields.
-/

@[expose] public section

open Set Inclusion Cslib.Complexity SignType

namespace Domains.Biology.SystemsBiology.PADE

variable {n q : ℕ}

/-- A model with $n$ coordinates and $q$ labeled thresholds. Label $j$ tests coordinate
`axis j` against `θ j`. Synthesis term $l$ for coordinate $i$ has a positive rate $\kappa_{il}$
and a `Cslib.Complexity.BooleanFormula` in these tests. Decay rates $\gamma_i$ are positive.
Thresholds have the units of their coordinates, synthesis rates those units per unit time,
and decay rates inverse time. Labels may share a value.

Source: G. Batt, M. Page, I. Cantone, G. Goessler, P. Monteiro and H. de Jong, *Efficient
parameter search for qualitative models of regulatory networks using symbolic model checking*,
Bioinformatics (2010), §2.3, (1)–(3), doi:10.1093/bioinformatics/btq387 (PMC2935427)
(not read; unverified). -/
structure Model (n q : ℕ) where
  axis : Fin q → Fin n
  θ : Fin q → ℝ
  terms : Fin n → ℕ
  κ : (i : Fin n) → Fin (terms i) → ℝ
  γ : Fin n → ℝ
  rule : (i : Fin n) → Fin (terms i) → BooleanFormula q
  synthesis_pos : ∀ i l, 0 < κ i l
  decay_pos : ∀ i, 0 < γ i

/-- Evaluate Boolean gates on intervals. `Inclusion.IntervalBool.false`, `.undetermined`
and `.true` denote $[0,0]$, $[0,1]$ and $[1,1]$. Negation sends $[a,b]$ to $[1-b,1-a]$.
Conjunction and disjunction take the minimum and maximum of corresponding endpoints. -/
def evaluate (v : Fin q → IntervalBool) : BooleanFormula q → IntervalBool
  | .input j => v j
  | .const b => if b then .true else .false
  | .and p r => (evaluate v p).and (evaluate v r)
  | .or p r => (evaluate v p).or (evaluate v r)
  | .not p => (evaluate v p).not

namespace Model

variable (M : Model n q)

/-- The positive step is $[0,0]$ below its threshold, $[1,1]$ above it, and $[0,1]$ at it.
Its negation in `evaluate` is the negative step. -/
noncomputable def switches (x : Fin n → ℝ) (j : Fin q) : IntervalBool :=
  match sign (x (M.axis j) - M.θ j) with
  | .neg => .false
  | .zero => .undetermined
  | .pos => .true

/-- The interval value of synthesis term $l$ in coordinate $i$ at $x$. -/
noncomputable def regulation (x : Fin n → ℝ) (i : Fin n) (l : Fin (M.terms i)) : IntervalBool :=
  evaluate (M.switches x) (M.rule i l)

/-- Terms contributing to the lower (`false`) or upper (`true`) synthesis endpoint. The
lower sum uses only definitely active terms; the upper uses all possibly active terms. -/
noncomputable def active (x : Fin n → ℝ) (i : Fin n) (upper : Bool) : Finset (Fin (M.terms i)) :=
  Finset.univ.filter fun l ↦ if upper then !(M.regulation x i l).not.isTrue
    else (M.regulation x i l).isTrue

/-- Total synthesis at the selected endpoint of the regulation intervals. -/
noncomputable def production (x : Fin n → ℝ) (i : Fin n) (upper : Bool) : ℝ :=
  ∑ l ∈ M.active x i upper, M.κ i l

/-- Component interval with switches evaluated at $x$ and decay evaluated at $z$. Setting
$z=x_i$ gives the allowed values of $\dot x_i$: the interval sum of the synthesis terms
minus $\gamma_i x_i$. -/
noncomputable def fieldAt (x : Fin n → ℝ) (i : Fin n) (z : ℝ) : Set ℝ :=
  Icc (M.production x i false - M.γ i * z) (M.production x i true - M.γ i * z)

/-- The two production endpoints are ordered, including on a switching plane. -/
theorem production_le (x : Fin n → ℝ) (i : Fin n) :
    M.production x i false ≤ M.production x i true := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ ↦ (M.synthesis_pos i l).le)
  intro l hl
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  cases he : M.regulation x i l <;> simp_all [IntervalBool.not, IntervalBool.isTrue]

/-- The focal value of coordinate $i$ for an active subset $J$, including zero when $J$ is
empty. It is measured in the same units as $x_i$. -/
noncomputable def focal (i : Fin n) (J : Finset (Fin (M.terms i))) : ℝ :=
  (∑ l ∈ J, M.κ i l) / M.γ i

/-- The finite set of cuts on axis $i$: its thresholds and the focal values of every
subset of its synthesis terms. Coincident cuts occur only once. -/
noncomputable def cuts (i : Fin n) : Finset ℝ :=
  ((Finset.univ.filter fun j ↦ M.axis j = i).image M.θ) ∪ Finset.univ.image (M.focal i)

/-- The position of a state relative to every cutting plane: below, on or above. -/
noncomputable def profile (x : Fin n → ℝ) (i : Fin n) (c : ↥(M.cuts i)) : SignType :=
  sign (x i - c.val)

variable {M} {x y : Fin n → ℝ}

/-- States in the same comparison class have identical interval-valued regulation. -/
theorem regulation_eq (h : M.profile x = M.profile y) : M.regulation x = M.regulation y := by
  have e : M.switches x = M.switches y := by
    funext j
    have cut : M.θ j ∈ M.cuts (M.axis j) := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    have hs : sign (x (M.axis j) - M.θ j) = sign (y (M.axis j) - M.θ j) :=
      congrFun (congrFun h (M.axis j)) ⟨_, cut⟩
    rw [switches, switches, hs]
  funext i l
  rw [regulation, regulation, e]

/-- The production interval is constant on each comparison class. -/
theorem production_eq (h : M.profile x = M.profile y) : M.production x = M.production y := by
  funext i u
  simp only [production, active, regulation_eq h]

private lemma sign_image {a b : ℝ} (hab : a ≤ b) :
    sign '' Icc a b = Icc (sign a) (sign b) := by
  refine Set.Subset.antisymm (sign.monotone.image_Icc_subset) ?_
  rintro s ⟨ha, hb⟩
  cases s with
  | neg => exact ⟨a, left_mem_Icc.mpr hab, le_antisymm ha bot_le⟩
  | zero => exact ⟨0, ⟨sign_nonpos_iff.mp ha, sign_nonneg_iff.mp hb⟩, sign_zero⟩
  | pos => exact ⟨b, right_mem_Icc.mpr hab, le_antisymm le_top hb⟩

private lemma endpoint (h : M.profile x = M.profile y) (i : Fin n) (u : Bool) :
    sign (M.production x i u - M.γ i * x i) = sign (M.production y i u - M.γ i * y i) := by
  let c := M.focal i (M.active x i u)
  have hc : c ∈ M.cuts i := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  have e : sign (x i - c) = sign (y i - c) := congrFun (congrFun h i) ⟨_, hc⟩
  have factor (z : ℝ) : M.production x i u - M.γ i * z = -M.γ i * (z - c) := by
    have hγ := (M.decay_pos i).ne'
    dsimp [c, focal, production]
    field_simp
    ring
  rw [← production_eq h, factor, factor, sign_mul, sign_mul, e]

/-- The sets of signs attained by the component intervals agree at any two states with
the same threshold and focal comparisons. Zero is included exactly when attainable. -/
theorem signs_eq (h : M.profile x = M.profile y) (i : Fin n) :
    sign '' M.fieldAt x i (x i) = sign '' M.fieldAt y i (y i) := by
  rw [fieldAt, fieldAt, sign_image (sub_le_sub (M.production_le x i) le_rfl),
    sign_image (sub_le_sub (M.production_le y i) le_rfl), endpoint h, endpoint h]

private lemma evaluate_exact (v : Fin q → Bool) (p : BooleanFormula q) :
    evaluate (fun j ↦ if v j then .true else .false) p =
      if p.eval v then IntervalBool.true else .false := by
  induction p with
  | input j => rfl
  | const b => rfl
  | and p r hp hr =>
    rw [evaluate, hp, hr, BooleanFormula.eval]
    cases p.eval v <;> cases r.eval v <;> rfl
  | or p r hp hr =>
    rw [evaluate, hp, hr, BooleanFormula.eval]
    cases p.eval v <;> cases r.eval v <;> rfl
  | not p hp =>
    rw [evaluate, hp, BooleanFormula.eval]
    cases p.eval v <;> rfl

/-- Off every threshold the interval field is the singleton given by the ordinary Boolean
right-hand side. The input for label $j$ tests whether its coordinate exceeds $\theta_j$. -/
theorem fieldAt_off_threshold (h : ∀ j, x (M.axis j) ≠ M.θ j) (i : Fin n) :
    M.fieldAt x i (x i) =
      {(∑ l, if (M.rule i l).eval (fun j ↦ decide (M.θ j < x (M.axis j))) then M.κ i l else 0)
        - M.γ i * x i} := by
  let v := fun j ↦ decide (M.θ j < x (M.axis j))
  have e : M.switches x = fun j ↦ if v j then .true else .false := by
    funext j
    rcases lt_or_gt_of_ne (h j) with l | g
    · simp [switches, v, sign_neg (sub_neg.mpr l), not_lt.mpr l.le]
    · simp [switches, v, sign_pos (sub_pos.mpr g), g]
  have prod (u : Bool) : M.production x i u =
      ∑ l, if (M.rule i l).eval v then M.κ i l else 0 := by
    rw [production, active, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [regulation, e, evaluate_exact]
    cases u <;> cases (M.rule i l).eval v <;> rfl
  rw [fieldAt, prod, prod, Icc_self]

variable (M)

/-- The one-dimensional part containing $r$: all real numbers on the same side of every
cut of axis $i$ as $r$, with equality to a cut distinguished from either strict inequality. -/
noncomputable def band (i : Fin n) (r : ℝ) : Set ℝ :=
  ⋂ c ∈ M.cuts i, {s | sign (s - c) = sign (r - c)}

/-- Each band is the singleton at a cut or an open interval, possibly unbounded. -/
theorem band_shape (i : Fin n) (r : ℝ) :
    (r ∈ M.cuts i ∧ M.band i r = {r}) ∨
      (r ∉ M.cuts i ∧ IsOpen (M.band i r) ∧ (M.band i r).OrdConnected) := by
  by_cases hr : r ∈ M.cuts i
  · refine Or.inl ⟨hr, Set.ext fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
    · have h : sign (s - r) = sign (r - r) := mem_iInter₂.mp hs r hr
      simpa [sub_eq_zero] using h
    · rintro rfl
      exact mem_iInter₂.mpr fun _ _ ↦ rfl
  have side (c : ℝ) (hc : c ∈ M.cuts i) :
      IsOpen {s | sign (s - c) = sign (r - c)} ∧
        OrdConnected {s | sign (s - c) = sign (r - c)} := by
    rcases lt_or_gt_of_ne (show r ≠ c from fun e ↦ hr (e.symm ▸ hc)) with l | g
    · have e : {s | sign (s - c) = sign (r - c)} = Iio c := by
        ext s
        rw [mem_ofPred_eq, sign_neg (sub_neg.mpr l), sign_eq_neg_one_iff, sub_neg, mem_Iio]
      rw [e]
      exact ⟨isOpen_Iio, ordConnected_Iio⟩
    · have e : {s | sign (s - c) = sign (r - c)} = Ioi c := by
        ext s
        rw [mem_ofPred_eq, sign_pos (sub_pos.mpr g), sign_eq_one_iff, sub_pos, mem_Ioi]
      rw [e]
      exact ⟨isOpen_Ioi, ordConnected_Ioi⟩
  exact Or.inr ⟨hr, isOpen_biInter_finset (fun c hc ↦ (side c hc).1),
    ordConnected_biInter (fun c hc ↦ (side c hc).2)⟩

/-- **Rectangular partition of a PADE model.** On a state space $\Omega$ in the nonnegative
orthant, cut axis $i$ at each of its thresholds and at each focal value
$\sum_{l\in J}\kappa_{il}/\gamma_i$ for a subset $J$ of the synthesis terms. States in a
common domain have identical comparisons with all these cuts. The definition restricts the
ambient rectangular cells to $\Omega$ and also works on any subset of real coordinate space.

Source: G. Batt, M. Page, I. Cantone, G. Goessler, P. Monteiro and H. de Jong, *Efficient
parameter search for qualitative models of regulatory networks using symbolic model checking*,
Bioinformatics (2010), §2.3, (1)–(3), and §3.1 (credited there to Batt et al., 2008),
doi:10.1093/bioinformatics/btq387 (PMC2935427) (not read; unverified). -/
noncomputable def domains (Ω : Set (Fin n → ℝ)) : Set (Set Ω) :=
  (Setoid.ker fun x : Ω ↦ M.profile x.val).classes

/-- The domains form a finite partition of $\Omega$. Each domain is the restriction of a
product of bands, which `band_shape` identifies as singleton faces or open intervals. On
that domain both the interval-valued regulation and every set of component signs are constant.
Here `SignType.sign` takes the values $-1,0,1$ on negative, zero and positive components,
respectively. The assertions include simultaneous threshold and focal equalities.

Source: G. Batt, M. Page, I. Cantone, G. Goessler, P. Monteiro and H. de Jong, *Efficient
parameter search for qualitative models of regulatory networks using symbolic model checking*,
Bioinformatics (2010), §3.1 (credited there to Batt et al., 2008),
doi:10.1093/bioinformatics/btq387 (PMC2935427) (not read; unverified). -/
theorem partition (Ω : Set (Fin n → ℝ)) :
    (M.domains Ω).Finite ∧ Setoid.IsPartition (M.domains Ω) ∧
    ∀ D ∈ M.domains Ω,
      (∃ x : Ω, D = {y : Ω | ∀ i, y.val i ∈ M.band i (x.val i)}) ∧
      ∀ x ∈ D, ∀ y ∈ D, M.regulation x.val = M.regulation y.val ∧
        ∀ i, sign '' M.fieldAt x.val i (x.val i) = sign '' M.fieldAt y.val i (y.val i) := by
  refine ⟨Setoid.finite_classes_ker _, Setoid.isPartition_classes _, ?_⟩
  rintro _ ⟨z, rfl⟩
  constructor
  · refine ⟨z, Set.ext fun y ↦ ?_⟩
    change M.profile y.val = M.profile z.val ↔ _
    simp only [mem_ofPred_eq, band, mem_iInter₂, funext_iff, profile, Subtype.forall]
  · intro x hx y hy
    have e : M.profile x.val = M.profile y.val :=
      (show M.profile x.val = M.profile z.val from hx).trans
        (show M.profile y.val = M.profile z.val from hy).symm
    exact ⟨regulation_eq e, signs_eq e⟩

end Model
end Domains.Biology.SystemsBiology.PADE
