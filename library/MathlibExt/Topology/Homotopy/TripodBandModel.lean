/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic

/-! # The mapping torus of a tripod with two arms interchanged -/
public noncomputable section
open Function Set Topology
namespace TripodBands
local notation "I" => unitInterval
local notation "T" => UnitAddCircle
local notation "S" => Icc (-1:ℝ) 1
local notation "Ambient" => T × ℝ × ℂ
/-- The map sending $t$ in the unit interval to its class in $\mathbb R/\mathbb Z$. -/
def clock : C(I, T) :=
  ⟨fun t ↦ (t.val : T), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

private lemma clock0 : clock 0 = 0 := rfl

private lemma clock1 : clock 1 = 0 :=
  AddCircle.coe_period 1

private lemma clock_onto : Surjective clock := by
  intro z
  let a := AddCircle.equivIco 1 0 z
  exact ⟨⟨a.val, a.property.1, by simpa using a.property.2.le⟩, AddCircle.coe_equivIco⟩

private lemma c0 {t : I} : clock t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h; obtain ⟨n, e⟩ := (AddCircle.coe_eq_zero_iff ..).mp h
    rw [zsmul_eq_mul, mul_one] at e
    have a : (0 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n from e ▸ t.property.1)
    have b : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 from e ▸ t.property.2)
    interval_cases n <;>
      first
      | exact .inl (Subtype.ext (by simpa using e.symm))
      | exact .inr (Subtype.ext (by simpa using e.symm))
  · rintro (rfl | rfl)
    · exact clock0
    · exact clock1

private lemma atTime {s t : I} (h : clock s = clock t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  by_cases hs : s = 1
  · subst s; rcases c0.mp (h.symm.trans clock1) with e | e
    · exact .inr (.inr ⟨rfl, e⟩)
    · exact .inl e.symm
  by_cases ht : t = 1
  · subst t; rcases c0.mp (h.trans clock1) with e | e
    · exact .inr (.inl ⟨e, rfl⟩)
    · exact (hs e).elim
  left; apply Subtype.ext
  apply
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0)
        ⟨s.property.1, by
          simpa using lt_of_le_of_ne s.property.2 (fun e ↦ hs (Subtype.ext e))⟩
        ⟨t.property.1, by
          simpa using lt_of_le_of_ne t.property.2 (fun e ↦ ht (Subtype.ext e))⟩).mp
  exact h

private def unit (t : I) : Circle :=
  Real.fourierChar (t.val / 2)

private lemma unitC : Continuous unit :=
  Real.continuous_fourierChar.comp (continuous_subtype_val.div_const _)

private lemma unit0 : unit 0 = 1 := by unfold unit; simp

private lemma unit1 : unit 1 = -1 := by
  apply Subtype.ext
  change (Real.fourierChar (1 / 2) : ℂ) = _
  rw [Real.fourierChar_apply, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

private def realArm (j : Fin 3) (r : I) : ℝ :=
  if j = 0 then r.val else 0

private def signArm (j : Fin 3) (r : I) : ℝ :=
  if j = 0 then 0 else if j = 1 then r.val else -r.val

-- The fixed arm uses the real coordinate. The other two arms form one signed
-- diameter whose line in the complex plane turns through half a revolution.
private def emb (j : Fin 3) (r t : I) : Ambient :=
  (clock t, realArm j r, (signArm j r : ℂ) * (unit t).val)

private lemma embC (j : Fin 3) : Continuous (Function.uncurry (emb j)) := by
  apply Continuous.prodMk (clock.continuous.comp continuous_snd); apply Continuous.prodMk
  · by_cases h : j = 0 <;> simp only [realArm, h, ite_true, ite_false] <;>
      first
      | exact continuous_subtype_val.comp continuous_fst
      | exact continuous_const
  · apply Continuous.mul _ (continuous_subtype_val.comp (unitC.comp continuous_snd))
    apply Complex.continuous_ofReal.comp; fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val.comp continuous_fst
    · exact (continuous_subtype_val.comp continuous_fst).neg

local notation "Ribbon" => Fin 3 × I × I
/-- The coordinate point of arm $j$ at radius $r$ and time $t$, in
$(\mathbb R/\mathbb Z)\times\mathbb R\times\mathbb C$: it is $([t],r,0)$ for $j=0$,
$([t],0,re^{\pi it})$ for $j=1$ and $([t],0,-re^{\pi it})$ for $j=2$. -/
def raw (p : Ribbon) : Ambient :=
  emb p.1 p.2.1 p.2.2

/-- The image of `raw`, with the subspace topology. `torusModel` identifies it with the mapping
torus `MappingTorus`. -/
abbrev Space :=
  ↥(range raw)

/-- The point `raw (j, r, t)` of `Space`: radius $r$ on arm $j$ at time $t$. -/
def point (j : Fin 3) (r t : I) : Space :=
  ⟨emb j r t, ⟨(j, r, t), rfl⟩⟩

/-- The continuous map from three parameter rectangles onto `Space` sending $(j,r,t)$ to
`point j r t`. -/
def parametrization : C(Ribbon, Space) :=
  ⟨fun p ↦ point p.1 p.2.1 p.2.2,
    (continuous_prod_of_discrete_left.mpr embC).subtype_mk _⟩

lemma quotient : IsQuotientMap parametrization :=
  .of_surjective_continuous (by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩)
    parametrization.continuous

lemma pointC (j : Fin 3) : Continuous (Function.uncurry (point j)) :=
  (embC j).subtype_mk _

private lemma arms {i j : Fin 3} {r s : I} (a : realArm i r = realArm j s)
    (b : signArm i r = signArm j s) : r = s ∧ (r = 0 ∨ i = j) := by
  have len (j : Fin 3) (u : I) : realArm j u + |signArm j u| = u.val := by
    fin_cases j <;> simp [realArm, signArm, abs_of_nonneg u.property.1]
  have e : r = s :=
    Subtype.ext
      ((len i r).symm.trans ((congrArg₂ (· + ·) a (congrArg abs b)).trans (len j s)))
  subst s; refine ⟨rfl, ?_⟩; by_cases h : r = 0
  · exact .inl h
  · right
    have hn : r.val ≠ 0 := fun eq ↦ h (Subtype.ext eq)
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exfalso; simp [realArm, signArm, hn] at a b
    all_goals exact hn (by linarith)

/-- The permutation of the arm labels that fixes $0$ and exchanges $1$ and $2$. -/
@[expose]
def flip (j : Fin 3) : Fin 3 :=
  ![0, 2, 1] j

private lemma flip2 (j : Fin 3) : flip (flip j) = j := by fin_cases j <;> rfl

private lemma flip_a (j : Fin 3) (r : I) : realArm (flip j) r = realArm j r := by
  fin_cases j <;> rfl

private lemma flip_b (j : Fin 3) (r : I) : signArm (flip j) r = -signArm j r := by
  fin_cases j <;> simp [flip, signArm]

private lemma same (i j : Fin 3) (r s t : I) :
    point i r t = point j s t ↔ r = s ∧ (r = 0 ∨ i = j) := by
  constructor
  · intro e; apply arms (congrArg (fun x : Space ↦ x.val.2.1) e)
    have h := congrArg (fun x : Space ↦ x.val.2.2) e
    change (signArm i r : ℂ) * (unit t).val = (signArm j s : ℂ) * (unit t).val at h
    exact_mod_cast mul_right_cancel₀ (Circle.coe_ne_zero _) h
  · rintro ⟨rfl, (rfl | rfl)⟩
    · apply Subtype.ext
      fin_cases i <;> fin_cases j <;> simp [emb, point, realArm, signArm]
    · rfl

lemma twist (j : Fin 3) (r : I) : point j r 1 = point (flip j) r 0 := by
  apply Subtype.ext; change emb j r 1 = emb (flip j) r 0
  simp [emb, clock0, clock1, flip_a, flip_b, unit0, unit1]

/-- **Identifications in the three rectangles of the tripod mapping torus.**

Two rectangle points represent the same point exactly when their radial parameters agree and
their time and arm labels match as follows. At equal times the arms agree unless the radius is
zero. At opposite endpoints of time they agree after the arm permutation unless the radius is
zero. There are no other identifications.

Source: Derived here for the common deformation-retract construction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
Exercise 17(b), printed p. 19. -/
lemma point_eq (i j : Fin 3) (r s t u : I) :
    point i r t = point j s u ↔
      r = s ∧
        ((t = u ∧ (r = 0 ∨ i = j)) ∨
          (((t = 1 ∧ u = 0) ∨ (t = 0 ∧ u = 1)) ∧ (r = 0 ∨ flip i = j))) := by
  constructor
  · intro e
    rcases atTime (congrArg (fun x : Space ↦ x.val.1) e) with v | ⟨lt, rt⟩ | ⟨lt, rt⟩
    · subst u; obtain ⟨h, q⟩ := (same ..).mp e; exact ⟨h, .inl ⟨rfl, q⟩⟩
    · subst t; subst u; rw [twist] at e; obtain ⟨h, q⟩ := (same ..).mp e
      exact
        ⟨h, .inr ⟨.inr ⟨rfl, rfl⟩, q.imp id (fun f ↦ (congrArg flip f).trans (flip2 _))⟩⟩
    · subst t; subst u; rw [twist] at e; obtain ⟨h, q⟩ := (same ..).mp e
      exact ⟨h, .inr ⟨.inl ⟨rfl, rfl⟩, q⟩⟩
  · rintro ⟨rfl, ⟨rfl, q⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, q⟩⟩
    · exact (same ..).mpr ⟨rfl, q⟩
    · rw [twist]; exact (same ..).mpr ⟨rfl, q⟩
    · rw [twist]
      exact
        (same ..).mpr ⟨rfl, q.imp id (fun f ↦ (flip2 _).symm.trans (congrArg flip f))⟩

private lemma hub_eq (i j : Fin 3) (t : I) : point i 0 t = point j 0 t :=
  (same ..).mpr ⟨rfl, Or.inl rfl⟩

/-- The point $(1-s)r$ of the unit interval. -/
def shrink (s r : I) : I :=
  Set.Icc.convexComb r 0 s

private def retain (ann : Bool) (x : Space) : Prop :=
  if ann then x.val.2.2 = 0 else x.val.2.1 = 0

/-- The two target subspaces of `Space`. `surface true` is the set of points whose complex
coordinate is zero, and `surface false` is the set of points whose real coordinate is zero. -/
def surface (ann : Bool) :=
  {x : Space | retain ann x}

/-- Whether arm $j$ is left unchanged by the deformation onto `surface ann`: true exactly when
"$j=0$" and `ann` have the same truth value. -/
def keep (ann : Bool) (j : Fin 3) :=
  (j == 0) == ann

private lemma membership (ann : Bool) (j : Fin 3) (r t : I) :
    point j r t ∈ surface ann ↔ r = 0 ∨ keep ann j = true := by
  cases ann <;> fin_cases j <;>
    simp [surface, retain, point, emb, keep, realArm, signArm, Circle.coe_ne_zero]

private def ambientH (ann : Bool) (s : I) (v : Ambient) : Ambient :=
  (v.1, (if ann then v.2.1 else (1 - s.val) * v.2.1),
    (if ann then ((1 - s.val : ℝ) : ℂ) * v.2.2 else v.2.2))

private lemma ambient_point (ann : Bool) (j : Fin 3) (r t s : I) :
    ambientH ann s (emb j r t) = emb j (if keep ann j then r else shrink s r) t := by
  cases ann <;> fin_cases j <;>
      simp [emb, keep, ambientH, realArm, signArm, shrink, Set.Icc.coe_convexComb] <;>
    ring

private lemma ambientC (ann : Bool) :
    Continuous (fun p : I × Space ↦ ambientH ann p.1 p.2.val) := by
  have x := continuous_subtype_val.comp (continuous_snd (X := I) (Y := Space))
  have v := continuous_snd.comp x
  cases ann <;> apply Continuous.prodMk (continuous_fst.comp x) <;>
    apply Continuous.prodMk
  · exact
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp v)
  · exact continuous_snd.comp v
  · exact continuous_fst.comp v
  · exact
      (Complex.continuous_ofReal.comp
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
        (continuous_snd.comp v)

/-- The point of `Space` obtained from $x$ by multiplying by $1-s$ the coordinate that
`surface ann` requires to vanish: the complex coordinate when `ann` is true, the real
coordinate when it is false. -/
def move (ann : Bool) (s : I) (x : Space) : Space :=
  ⟨ambientH ann s x.val, by
    obtain ⟨_, ⟨j, r, t⟩, rfl⟩ := x
    exact ⟨(j, if keep ann j then r else shrink s r, t), (ambient_point ..).symm⟩⟩

lemma move_point (ann : Bool) (j : Fin 3) (r t s : I) :
    move ann s (point j r t) = point j (if keep ann j then r else shrink s r) t :=
  Subtype.ext (ambient_point ..)

private lemma moveC (ann : Bool) : Continuous (Function.uncurry (move ann)) :=
  (ambientC ann).subtype_mk _

private lemma move0 (ann : Bool) (x : Space) : move ann 0 x = x := by
  apply Subtype.ext
  cases ann <;> simp [move, ambientH]

private lemma move1 (ann : Bool) (x : Space) : move ann 1 x ∈ surface ann := by
  cases ann <;> simp [move, ambientH, retain, surface]

private lemma fixes (ann : Bool) (x : Space) (hx : x ∈ surface ann) (s : I) :
    move ann s x = x := by
  apply Subtype.ext; cases ann
  · change x.val.2.1 = 0 at hx
    change (x.val.1, (1 - s.val) * x.val.2.1, x.val.2.2) = x.val; rw [hx, mul_zero, ← hx]
  · change x.val.2.2 = 0 at hx
    change (x.val.1, x.val.2.1, ((1 - s.val : ℝ) : ℂ) * x.val.2.2) = x.val
    rw [hx, mul_zero, ← hx]

/-- The map from `Space` to `surface ann` sending $x$ to `move ann 1 x`. -/
def retract (ann : Bool) : C(Space, surface ann) :=
  ⟨fun x ↦ ⟨move ann 1 x, move1 ..⟩,
    ((moveC ann).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The homotopy from the identity of `Space` to `retract ann` followed by the inclusion of
`surface ann`, given by $(s,x)\mapsto$ `move ann s x`. -/
def deformation (ann : Bool) :
    (ContinuousMap.id Space).Homotopy
      ((ContinuousMap.subtypeVal (surface ann)).comp (retract ann)) where
  toFun := Function.uncurry (move ann)
  continuous_toFun := moveC ann
  map_zero_left := move0 ann
  map_one_left _ := rfl

lemma relative (ann : Bool) (s : I) (x : surface ann) :
    deformation ann (s, x.val) = x.val :=
  fixes ann x.val x.property s

lemma retracts (ann : Bool) (x : surface ann) : retract ann x.val = x :=
  Subtype.ext (relative ann 1 x)

private def zeroPoint (t : T) : Space :=
  ⟨(t, 0, 0), by
    obtain ⟨s, hs⟩ := clock_onto t
    exact ⟨(0, 0, s), Prod.ext hs (by simp [raw, emb, realArm, signArm])⟩⟩

/-- The map from $\mathbb R/\mathbb Z$ to `Space` sending $t$ to $(t,0,0)$. -/
def core : C(T, Space) :=
  ⟨zeroPoint, (continuous_id.prodMk continuous_const).subtype_mk _⟩

lemma intersection : surface true ∩ surface false = range core := by
  ext x; constructor
  · rintro ⟨b, a⟩
    refine
      ⟨x.val.1,
        Subtype.ext
          (Prod.ext rfl
            (Prod.ext (show 0 = x.val.2.1 from a.symm)
              (show 0 = x.val.2.2 from b.symm)))⟩
  · rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩

private def straight (p : T × I) : surface true :=
  ⟨⟨(p.1, p.2.val, 0), by
      obtain ⟨s, hs⟩ := clock_onto p.1
      exact ⟨(0, p.2, s), Prod.ext hs (by simp [raw, emb, realArm, signArm])⟩⟩,
    rfl⟩

private lemma straight_pt (r t : I) : (straight (clock t, r)).val = point 0 r t := by
  apply Subtype.ext; change (clock t, r.val, 0) = emb 0 r t; simp [emb, realArm, signArm]

/-- The homeomorphism from $(\mathbb R/\mathbb Z)\times[0,1]$ onto `surface true` sending $(t,r)$
to $(t,r,0)$. -/
def annulus : T × I ≃ₜ surface true := by
  let f := straight
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ?_) ?_
  · constructor
    · rintro ⟨t, r⟩ ⟨u, s⟩ e
      exact
        Prod.ext (congrArg (fun x : surface true ↦ x.val.val.1) e)
          (Subtype.ext (congrArg (fun x : surface true ↦ x.val.val.2.1) e))
    · rintro ⟨⟨_, ⟨j, r, t⟩, rfl⟩, hx⟩; change point j r t ∈ surface true at hx
      rcases (membership ..).mp hx with e | h
      · subst r
        exact ⟨(clock t, 0), Subtype.ext ((straight_pt 0 t).trans (hub_eq 0 j t))⟩
      · have z : j = 0 := by simpa [keep] using h
        subst j; exact ⟨(clock t, r), Subtype.ext (straight_pt r t)⟩
  · exact
      ((continuous_fst.prodMk
                ((continuous_subtype_val.comp continuous_snd).prodMk
                  continuous_const)).subtype_mk
            _).subtype_mk
        _

private def signed (a : S) (t : I) : Ambient :=
  (clock t, 0, (a.val : ℂ) * (unit t).val)

private def bandPt (p : S × I) : surface false := by
  have arm : ∃ j : Fin 3, ∃ r : I, realArm j r = 0 ∧ signArm j r = p.1.val := by
    by_cases h : 0 ≤ p.1.val
    · exact ⟨1, ⟨_, h, p.1.property.2⟩, rfl, rfl⟩
    · exact ⟨2, ⟨-p.1.val, by linarith, by linarith [p.1.property.1]⟩, rfl, neg_neg _⟩
  exact
    ⟨⟨signed p.1 p.2, by
        obtain ⟨j, r, h, k⟩ := arm
        exact
          ⟨(j, r, p.2),
            Prod.ext rfl
              (Prod.ext h (congrArg (fun z : ℝ ↦ (z : ℂ) * (unit p.2).val) k))⟩⟩,
      rfl⟩

private def signedMap : C(S × I, surface false) :=
  ⟨bandPt,
    (((clock.continuous.comp continuous_snd).prodMk
              (continuous_const.prodMk
                ((Complex.continuous_ofReal.comp
                      (continuous_subtype_val.comp continuous_fst)).mul
                  (continuous_subtype_val.comp (unitC.comp continuous_snd))))).subtype_mk
          _).subtype_mk
      _⟩

/-- The point $-a$ of $[-1,1]$. -/
def negS (a : S) : S :=
  ⟨-a.val, by constructor <;> linarith [a.property.1, a.property.2]⟩

-- The usual rectangle model: the only generating identifications are the two ends, reversed.
inductive ReverseEnds : S × I → S × I → Prop where
  | seam (a : S) : ReverseEnds (a, 1) (negS a, 0)

/-- The quotient of $[-1,1]\times[0,1]$ that identifies $(a,1)$ with $(-a,0)$ for every $a$. -/
abbrev Mobius :=
  Quot ReverseEnds

/-- The class of $(a,t)$ in `Mobius`. -/
def rectangle (a : S) (t : I) : Mobius :=
  Quot.mk _ (a, t)

private lemma signed_onto : Surjective signedMap := by
  rintro ⟨⟨_, ⟨j, r, t⟩, rfl⟩, hx⟩; have h : realArm j r = 0 := hx
  refine ⟨(⟨signArm j r, ?_⟩, t), ?_⟩
  · fin_cases j <;> simp [signArm] <;> constructor <;>
      linarith [r.property.1, r.property.2]
  · apply Subtype.ext; apply Subtype.ext; exact Prod.ext rfl (Prod.ext h.symm rfl)

private lemma signed_seam (a : S) : signedMap (a, 1) = signedMap (negS a, 0) := by
  apply Subtype.ext; apply Subtype.ext; change signed a 1 = signed (negS a) 0
  simp [signed, negS, unit0, unit1, clock0, clock1]

private lemma signed_factor : FactorsThrough (Quot.mk ReverseEnds) signedMap := by
  rintro ⟨a, t⟩ ⟨b, u⟩ h; have e := congrArg (fun z : surface false ↦ z.val.val.1) h
  rcases atTime (s := t) (t := u) e with ht | ⟨h0, h1⟩ | ⟨h1, h0⟩
  · subst u; have w := congrArg (fun z : surface false ↦ z.val.val.2.2) h
    have ab : a = b := by
      apply Subtype.ext
      exact_mod_cast mul_right_cancel₀ (Circle.coe_ne_zero (unit t)) w
    rw [ab]
  · subst t; subst u; have w := congrArg (fun z : surface false ↦ z.val.val.2.2) h
    change (a.val : ℂ) * (unit 0).val = (b.val : ℂ) * (unit 1).val at w
    rw [unit0, unit1] at w
    have ab : a = negS b := by
      apply Subtype.ext; change a.val = -b.val
      exact_mod_cast (show (a.val : ℂ) = -(b.val : ℂ) by simpa using w)
    rw [ab]; exact (Quot.sound (ReverseEnds.seam b)).symm
  · subst t; subst u; have w := congrArg (fun z : surface false ↦ z.val.val.2.2) h
    change (a.val : ℂ) * (unit 1).val = (b.val : ℂ) * (unit 0).val at w
    rw [unit0, unit1] at w
    have ab : b = negS a := by
      apply Subtype.ext; change b.val = -a.val
      exact_mod_cast (show (b.val : ℂ) = -(a.val : ℂ) by simpa using w.symm)
    rw [ab]; exact Quot.sound (ReverseEnds.seam a)

private def toMobius : C(Mobius, surface false) :=
  ⟨Quot.lift signedMap (by rintro _ _ ⟨a⟩; exact signed_seam a),
    continuous_quot_lift _ signedMap.continuous⟩

/-- The homeomorphism from `Mobius` onto `surface false` sending the class of $(a,t)$ to
$([t],0,ae^{\pi it})$. -/
def mobius : Mobius ≃ₜ surface false := by
  apply
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toMobius ?_)
      toMobius.continuous
  constructor
  · rintro ⟨x⟩ ⟨y⟩ e; exact signed_factor e
  · intro z; obtain ⟨x, h⟩ := signed_onto z; exact ⟨Quot.mk _ x, h⟩

lemma annulus_core (t : T) : (annulus (t, 0)).val = core t := by rfl

lemma mobius_core (t : I) :
    (mobius (rectangle ⟨0, by norm_num, by norm_num⟩ t)).val = core (clock t) := by
  apply Subtype.ext; change signed _ t = (clock t, 0, 0); simp [signed]

lemma frame_at (j : Fin 3) (r t : I) : (parametrization (j, r, t)) = point j r t := by
  rfl

lemma covers (x : Space) : ∃ j r t, point j r t = x := by
  obtain ⟨⟨j, r, t⟩, e⟩ := quotient.surjective x; exact ⟨j, r, t, e⟩

lemma at_arm_zero (j : Fin 3) (t : I) : point j 0 t = core (t.val : T) := by
  apply Subtype.ext; change emb j 0 t = (clock t, 0, 0)
  fin_cases j <;> simp [emb, realArm, signArm]

lemma annulus_at (r t : I) : (annulus ((t.val : T), r)).val = point 0 r t :=
  straight_pt ..

lemma flip_cases : flip 0 = 0 ∧ flip 1 = 2 ∧ flip 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

lemma all_surfaces : surface true ∪ surface false = univ := by
  apply eq_univ_of_forall; intro x; obtain ⟨j, r, t, rfl⟩ := covers x
  fin_cases j <;>
    first
    | exact Or.inl ((membership ..).mpr (.inr rfl))
    | exact Or.inr ((membership ..).mpr (.inr rfl))

/-- The point of arm $j$ at radius $r$ in $\mathbb R\times\mathbb R$: $(r,0)$ for $j=0$, $(0,r)$
for $j=1$ and $(0,-r)$ for $j=2$. -/
def legVec (p : Fin 3 × I) :=
  (realArm p.1 p.2, signArm p.1 p.2)

/-- The image of `legVec`, with the subspace topology: three unit segments joined at the origin. -/
abbrev Tripod :=
  ↥(range legVec)

/-- The point at radius $r$ on arm $j$ of `Tripod`. -/
def arm (j : Fin 3) (r : I) : Tripod :=
  ⟨_, ⟨(j, r), rfl⟩⟩

private def invol (x : Tripod) : Tripod :=
  ⟨(x.val.1, -x.val.2), by
    obtain ⟨_, ⟨j, r⟩, rfl⟩ := x
    exact ⟨(flip j, r), Prod.ext (flip_a ..) (flip_b ..)⟩⟩

/-- The homeomorphism of `Tripod` sending $(a,b)$ to $(a,-b)$. `monodromy_arm` shows that it fixes
arm $0$ and exchanges arms $1$ and $2$. -/
def monodromy : Tripod ≃ₜ Tripod where
  toFun := invol
  invFun := invol
  left_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val).neg).subtype_mk
      _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val).neg).subtype_mk
      _

lemma monodromy_arm (j : Fin 3) (r : I) : monodromy (arm j r) = arm (flip j) r :=
  Subtype.ext (Prod.ext (flip_a j r).symm (flip_b j r).symm)

inductive Ends : Tripod × I → Tripod × I → Prop where
  | join (x : Tripod) : Ends (x, 1) (monodromy x, 0)

/-- The quotient of `Tripod` times $[0,1]$ that identifies $(x,1)$ with $(\mathrm{monodromy}\,x,0)$
for every $x$. -/
abbrev MappingTorus :=
  Quot Ends

private def sweep (p : Tripod × I) : Space :=
  ⟨(clock p.2, p.1.val.1, (p.1.val.2 : ℂ) * (unit p.2).val), by
    obtain ⟨⟨_, ⟨j, r⟩, rfl⟩, t⟩ := p; exact ⟨(j, r, t), rfl⟩⟩

private def sweepMap : C(Tripod × I, Space) :=
  ⟨sweep,
    ((clock.continuous.comp continuous_snd).prodMk
          ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((Complex.continuous_ofReal.comp
                  (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).mul
              (continuous_subtype_val.comp (unitC.comp continuous_snd))))).subtype_mk
      _⟩

private def model : C(MappingTorus, Space) :=
  ⟨Quot.lift sweepMap
      (by
        rintro _ _ ⟨x⟩; obtain ⟨_, ⟨j, r⟩, rfl⟩ := x
        change point j r 1 = sweepMap (monodromy (arm j r), 0); rw [monodromy_arm]
        exact twist ..),
    continuous_quot_lift _ sweepMap.continuous⟩

private lemma arm_join {i j : Fin 3} {r : I} (h : r = 0 ∨ i = j) : arm i r = arm j r := by
  rcases h with rfl | rfl
  · apply Subtype.ext
    fin_cases i <;> fin_cases j <;> simp [arm, legVec, realArm, signArm]
  · rfl

/-- A homeomorphism from `MappingTorus` onto `Space`; `torus_point` gives its value on each
representative. -/
def torusModel : MappingTorus ≃ₜ Space := by
  let par : C(Fin 3 × I, Tripod) :=
    ⟨fun p ↦ arm p.1 p.2,
      continuous_prod_of_discrete_left.mpr
        (by
          intro j
          fin_cases j <;> apply Continuous.subtype_mk
          · exact continuous_subtype_val.prodMk continuous_const
          · exact continuous_const.prodMk continuous_subtype_val
          · exact continuous_const.prodMk continuous_subtype_val.neg)⟩
  let _ : CompactSpace Tripod :=
    (show Surjective par from by
          rintro ⟨_, ⟨j, r⟩, rfl⟩
          exact ⟨(j, r), rfl⟩).compactSpace
      par.continuous
  apply
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective model ?_)
      model.continuous
  constructor
  · rintro ⟨⟨⟨_, ⟨i, r⟩, rfl⟩, t⟩⟩ ⟨⟨⟨_, ⟨j, s⟩, rfl⟩, u⟩⟩ eq
    change point i r t = point j s u at eq
    change Quot.mk Ends (arm i r, t) = Quot.mk Ends (arm j s, u)
    rcases (point_eq ..).mp eq with ⟨rfl, ⟨rfl, h⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h⟩⟩
    · rw [arm_join h]
    · rw [← arm_join h, ← monodromy_arm]; exact Quot.sound (Ends.join _)
    · have e : arm i r = arm (flip j) r :=
        arm_join (h.imp id (fun h ↦ (flip2 i).symm.trans (congrArg flip h)))
      rw [e, ← monodromy_arm]; exact (Quot.sound (Ends.join _)).symm
  · intro z; obtain ⟨j, r, t, e⟩ := covers z; exact ⟨Quot.mk Ends (arm j r, t), e⟩

/-- **Tripod mapping-torus coordinates in the common annulus and Möbius-band space.**

The homeomorphism from the tripod mapping torus to the three-rectangle space sends the class
of the point of radius $r$ on arm $j$ at time $t$ to the corresponding rectangle point
$(j,r,t)$.

Source: Derived here for the common deformation-retract construction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
Exercise 17(b), printed p. 19. -/
lemma torus_point (j : Fin 3) (r t : I) :
    torusModel (Quot.mk Ends (arm j r, t)) = point j r t := by rfl

lemma rectangle_seam (a : S) : rectangle a 1 = rectangle (negS a) 0 :=
  Quot.sound (ReverseEnds.seam a)

lemma neg_value (a : S) : (negS a).val = -a.val := by rfl

lemma band_coordinates (a : S) (t : I) :
    ((mobius (rectangle a t)).val).val =
      (clock t, 0, (a.val : ℂ) * (Real.fourierChar (t.val / 2) : ℂ)) :=
  by rfl

lemma core_embedding : IsEmbedding core :=
  (show LeftInverse (fun x : Space ↦ x.val.1) core from fun _ ↦ rfl).isEmbedding
    (continuous_fst.comp continuous_subtype_val) core.continuous

/-- **Both deformations of the tripod mapping torus in arm coordinates.**

The annular deformation keeps arm zero fixed and changes the radius on each other arm from $r$
to $(1-s)r$ at time $s$. The Möbius-band deformation keeps the two other arms fixed and
applies the same radial contraction to arm zero. Neither deformation changes the circle
parameter.

Source: Derived here for the common deformation-retract construction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
Exercise 17(b), printed p. 19. -/
lemma move_at (b : Bool) (j : Fin 3) (r t s : I) :
    deformation b (s, point j r t) =
      point j (if (j == 0) == b then r else Set.Icc.convexComb r 0 s) t :=
  move_point ..

lemma annulus_arms (j : Fin 3) (r t : I) : point j r t ∈ surface true ↔ r = 0 ∨ j = 0 :=
  by rw [membership]; simp [keep]

lemma band_arms (j : Fin 3) (r t : I) : point j r t ∈ surface false ↔ r = 0 ∨ j ≠ 0 := by
  rw [membership]; simp [keep]

lemma clock_at (t : I) : clock t = (t.val : T) := by rfl

/-- **The annulus boundary circle is the central circle of the embedded Möbius band.**

The intersection of the two target subspaces is exactly the image of an embedded circle. In
the annular coordinates it is the boundary at radial parameter zero. In the rectangle with
reversed ends giving the Möbius band it is the middle line at signed coordinate zero.

Source: Derived here for the common deformation-retract construction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
Exercise 17(b), printed p. 19. -/
lemma marked_intersection : IsEmbedding core ∧ surface true ∩ surface false = range core ∧
    (∀ t : T, (annulus (t, 0)).val = core t) ∧
    ∀ t : I, (mobius (rectangle ⟨0, by norm_num, by norm_num⟩ t)).val = core (t.val : T) :=
  ⟨core_embedding, intersection, annulus_core, mobius_core⟩

lemma arm_coordinates (r : I) : (arm 0 r).val = (r.val, 0) ∧
    (arm 1 r).val = (0, r.val) ∧ (arm 2 r).val = (0, -r.val) := ⟨rfl, rfl, rfl⟩

end TripodBands
