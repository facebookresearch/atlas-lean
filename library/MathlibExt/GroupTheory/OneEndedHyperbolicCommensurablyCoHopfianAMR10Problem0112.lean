/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.GroupTheory.Index
public import MathlibExt.GroupTheory.HyperbolicGroup

import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.End
import Mathlib.Combinatorics.SimpleGraph.Ends.Properties

/-!
# Isomorphic subgroups of finite and infinite index in a one-ended hyperbolic group

The right-angled Coxeter group on three paths of lengths two, three and three between common
endpoints contains two copies of the same Coxeter group. Two cosets of one copy cover the
ambient group. The other copy lies in the kernel of a surjection onto the infinite dihedral group.

Integer coordinates record which generators shorten a word. The absence of a four-cycle bounds
Gromov products after common initial generators have been removed. Removing a clique leaves the
diagram connected, which gives connectivity outside word balls and uniqueness of the Cayley
graph end.


## Attribution
Source: M. Bestvina, Questions in Geometric Group Theory (updated July 2004), Q 1.12 (Whyte),
https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf. UnsolvedMath record UM-01100112
(`AMR-010-0112`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneEndedHyperbolicCommensurablyCoHopfianAMR10Problem0112Wanted

/-- `Γ` is one-ended: for some finite generating set `S`, the Cayley graph `SimpleGraph.mulCayley S`
has exactly one end (Mathlib's `SimpleGraph.end`: the compatible choices of a connected component
of the complement of every finite set of vertices). -/
def IsOneEnded (Γ : Type*) [Group Γ] : Prop :=
  ∃ S : Finset Γ, Subgroup.closure (S : Set Γ) = ⊤ ∧
    (SimpleGraph.mulCayley (S : Set Γ)).end.ncard = 1

/-- Whyte's question (Bestvina Q 1.12), answered: some one-ended word-hyperbolic group has a
finite-index subgroup isomorphic to a subgroup of infinite index. -/
def oneEndedHyperbolicFiniteIndexIsoInfiniteIndex : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.IsHyperbolic Γ ∧ IsOneEnded Γ ∧
    ∃ H K : Subgroup Γ, H.FiniteIndex ∧ K.index = 0 ∧ Nonempty (H ≃* K)

private def rightAngled {ι : Type} [DecidableEq ι] (edge : ι → ι → Bool) : CoxeterMatrix ι where
  M i j := if i = j then 1 else if edge i j || edge j i then 2 else 0
  isSymm := by
    ext i j
    change (if j = i then 1 else if edge j i || edge i j then 2 else 0) = _
    by_cases h : i = j
    · subst j
      rfl
    · simp only [h, Ne.symm h, ↓reduceIte, Bool.or_comm (edge j i)]
  diagonal i := by simp
  off_diagonal i j hij := by simp only [hij, ↓reduceIte]; split <;> decide

private inductive Vertex
  | u | v | s | a | b | c | d
  deriving DecidableEq

private instance instFintypeVertex : Fintype Vertex where
  elems := {.u, .v, .s, .a, .b, .c, .d}
  complete i := by cases i <;> decide

private def edge : Vertex → Vertex → Bool
  | .u, .s | .s, .v | .u, .a | .a, .b | .b, .v | .u, .c | .c, .d | .d, .v => true
  | _, _ => false

private abbrev diagram := rightAngled edge

private def liftRA {ι G : Type} [DecidableEq ι] [Monoid G] {e : ι → ι → Bool}
    (f : ι → G) (inv : ∀ i, f i * f i = 1)
    (comm : ∀ i j, e i j = true → Commute (f i) (f j)) : (rightAngled e).Group →* G :=
  (rightAngled e).toCoxeterSystem.lift ⟨f, by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa using inv i
    · change (f i * f j) ^ (if i = j then 1 else if e i j || e j i then 2 else 0) = 1
      simp only [hij, ↓reduceIte]
      split
      · rename_i h
        have hcomm : Commute (f i) (f j) := by
          rcases Bool.or_eq_true_iff.mp h with h | h
          · exact comm i j h
          · exact (comm j i h).symm
        simp [hcomm.mul_pow, pow_two, inv]
      · exact pow_zero _⟩

@[simp] private theorem liftRA_simple {ι G : Type} [DecidableEq ι] [Monoid G] {e : ι → ι → Bool}
    (f : ι → G) (sq co) (i : ι) : liftRA f sq co ((rightAngled e).simple i) = f i :=
  (rightAngled e).toCoxeterSystem.lift_apply_simple _ _

private def reflection : Vertex → DihedralGroup 0
  | .a => .sr 0
  | .c => .sr 1
  | _ => 1

private def dihedralQuotient : diagram.Group →* DihedralGroup 0 :=
  liftRA reflection (by intro i; cases i <;> simp [reflection])
    (by intro i j h; cases i <;> cases j <;> simp_all [edge, reflection])

private theorem dihedralQuotient_surjective : Function.Surjective dihedralQuotient := by
  have ha : dihedralQuotient (diagram.simple .a) = .sr 0 := liftRA_simple ..
  have hc : dihedralQuotient (diagram.simple .c) = .sr 1 := liftRA_simple ..
  have rot : dihedralQuotient (diagram.simple .a * diagram.simple .c) = .r 1 := by
    simp [map_mul, ha, hc]
  have hr (n : ℤ) : dihedralQuotient ((diagram.simple .a * diagram.simple .c) ^ n) = .r n := by
    rw [map_zpow, rot, DihedralGroup.r_one_zpow]
    rfl
  rintro (n | n)
  · change ℤ at n
    exact ⟨(diagram.simple .a * diagram.simple .c) ^ (n : ℤ), hr n⟩
  · change ℤ at n
    exact ⟨diagram.simple .a * (diagram.simple .a * diagram.simple .c) ^ (n : ℤ),
      by rw [map_mul, ha, hr]; exact congrArg DihedralGroup.sr (zero_add (n : ZMod 0))⟩

private inductive CoverVertex
  | l | r | s | x | y | z | x' | y' | z'
  deriving DecidableEq

private def coverEdge : CoverVertex → CoverVertex → Bool
  | .l, .s | .s, .r | .l, .x | .x, .y | .y, .z | .z, .r
  | .l, .x' | .x', .y' | .y', .z' | .z', .r => true
  | _, _ => false

private abbrev cover := rightAngled coverEdge

private abbrev W := diagram.Group
private abbrev D := cover.Group

private theorem simple_sq {ι : Type} (m : CoxeterMatrix ι) (i : ι) :
    m.simple i * m.simple i = 1 :=
  m.toCoxeterSystem.simple_mul_simple_self i

private def linked {ι : Type} [DecidableEq ι] (e : ι → ι → Bool) (i j : ι) :=
  decide (i = j) || e i j || e j i

private theorem commute_linked {ι : Type} [DecidableEq ι] {e : ι → ι → Bool} {i j : ι}
    (h : linked e i j = true) : Commute ((rightAngled e).simple i) ((rightAngled e).simple j) := by
  by_cases eq : i = j
  · subst j
    exact Commute.refl _
  · have he : (e i j || e j i) = true := by simpa [linked, eq] using h
    have hm : (rightAngled e) i j = 2 := by
      change (if i = j then 1 else if e i j || e j i then 2 else 0) = 2
      simp only [eq, he, ↓reduceIte]
    have rel := (rightAngled e).toCoxeterSystem.simple_mul_simple_pow i j
    rw [hm, pow_two] at rel
    let a := (rightAngled e).simple i
    let b := (rightAngled e).simple j
    change a * b * (a * b) = 1 at rel
    change a * b = b * a
    have ha : a⁻¹ = a := (rightAngled e).toCoxeterSystem.inv_simple i
    have hb : b⁻¹ = b := (rightAngled e).toCoxeterSystem.inv_simple j
    calc
      a * b = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left rel
      _ = b * a := by rw [mul_inv_rev, ha, hb]

private abbrev gen := diagram.simple

private def conjugate (a b : W) : W := MulAut.conj a b

private theorem commute_conjugates {a b : W} (t : W) (h : Commute a b) :
    Commute (conjugate t a) (conjugate t b) := h.map (MulAut.conj t)

private theorem commute_conjugate {a b t : W} (ht : Commute a t) (hb : Commute a b) :
    Commute a (conjugate t b) :=
  (ht.mul_right hb).mul_right ht.inv_right

private def finiteGen : CoverVertex → W
  | .l => gen .v
  | .r => conjugate (gen .u) (gen .v)
  | .s => gen .s
  | .x => gen .b
  | .y => gen .a
  | .z => conjugate (gen .u) (gen .b)
  | .x' => gen .d
  | .y' => gen .c
  | .z' => conjugate (gen .u) (gen .d)

private def infiniteGen : CoverVertex → W
  | .l => gen .v
  | .r => gen .u
  | .s => gen .s
  | .x => gen .b
  | .y => conjugate (gen .a) (gen .v)
  | .z => conjugate (gen .a) (gen .s)
  | .x' => gen .d
  | .y' => conjugate (gen .c) (gen .v)
  | .z' => conjugate (gen .c) (gen .s)

private theorem conjugate_sq (t : W) (i : Vertex) :
    conjugate t (gen i) * conjugate t (gen i) = 1 := by
  rw [conjugate, ← map_mul, simple_sq, map_one]

private def finiteHom : D →* W := liftRA finiteGen
  (by intro i; cases i <;> first | exact simple_sq _ _ | exact conjugate_sq _ _)
  (by
    intro i j h
    cases i <;> cases j <;> try contradiction
    all_goals dsimp only [finiteGen]
    all_goals first
      | exact commute_linked (by decide)
      | exact commute_conjugates _ (commute_linked (by decide))
      | exact commute_conjugate (commute_linked (by decide)) (commute_linked (by decide)))

private def infiniteHom : D →* W := liftRA infiniteGen
  (by intro i; cases i <;> first | exact simple_sq _ _ | exact conjugate_sq _ _)
  (by
    intro i j h
    cases i <;> cases j <;> try contradiction
    all_goals dsimp only [infiniteGen]
    all_goals first
      | exact commute_linked (by decide)
      | exact commute_conjugates _ (commute_linked (by decide))
      | exact commute_conjugate (commute_linked (by decide)) (commute_linked (by decide))
      | exact (commute_conjugate (commute_linked (by decide)) (commute_linked (by decide))).symm)

@[simp] private theorem finiteHom_gen (i : CoverVertex) :
    finiteHom (cover.simple i) = finiteGen i := liftRA_simple ..

@[simp] private theorem infiniteHom_gen (i : CoverVertex) :
    infiniteHom (cover.simple i) = infiniteGen i := liftRA_simple ..

private def readLetter : Option CoverVertex → D
  | none => 1
  | some i => cover.simple i

private def compatible : Option CoverVertex → Option CoverVertex → Bool
  | some i, some j => linked coverEdge i j
  | _, _ => true

private theorem readLetter_commute {i j : Option CoverVertex} (h : compatible i j = true) :
    Commute (readLetter i) (readLetter j) := by
  cases i <;> cases j <;> first | exact Commute.one_left _ | exact Commute.one_right _
                                | exact commute_linked h

private theorem readLetter_sq (i : Option CoverVertex) : readLetter i * readLetter i = 1 := by
  cases i <;> first | exact one_mul _ | exact simple_sq _ _

private def step {Q : Type} (shift : Vertex → Q → Q) (letter : Vertex → Q → Option CoverVertex)
    (i : Vertex) : Function.End (Q × D) :=
  fun p => (shift i p.1, readLetter (letter i p.1) * p.2)

-- Each generator changes the sheet and prepends a letter in the subgroup presentation.
private def coverAction {Q : Type} (shift : Vertex → Q → Q)
    (letter : Vertex → Q → Option CoverVertex)
    (square : ∀ i q, shift i (shift i q) = q ∧ letter i (shift i q) = letter i q)
    (comm : ∀ i j, edge i j = true → ∀ q, shift i (shift j q) = shift j (shift i q) ∧
      letter i (shift j q) = letter i q ∧ letter j (shift i q) = letter j q ∧
      compatible (letter i q) (letter j q) = true) : W →* Function.End (Q × D) :=
  liftRA (step shift letter) (by
    intro i
    funext ⟨q, d⟩
    obtain ⟨hs, hl⟩ := square i q
    change (_, readLetter _ * (readLetter _ * d)) = (q, d)
    dsimp only [step]
    simp only [hs, hl, ← mul_assoc, readLetter_sq, one_mul])
    (by
      intro i j hij
      funext ⟨q, d⟩
      obtain ⟨hs, hl, hr, hc⟩ := comm i j hij q
      change (_, readLetter _ * (readLetter _ * d)) = (_, readLetter _ * (readLetter _ * d))
      dsimp only [step]
      rw [hs, hl, hr, ← mul_assoc, (readLetter_commute hc).eq, mul_assoc])

private def flipSheet : Vertex → Bool → Bool
  | .u, q => !q
  | _, q => q

private def finiteLetter : Vertex → Bool → Option CoverVertex
  | .u, _ => none
  | .v, false => some .l
  | .v, true => some .r
  | .s, _ => some .s
  | .a, _ => some .y
  | .b, false => some .x
  | .b, true => some .z
  | .c, _ => some .y'
  | .d, false => some .x'
  | .d, true => some .z'

private def finiteAction := coverAction flipSheet finiteLetter
  (by intro i q; cases i <;> cases q <;> decide)
  (by intro i j h q; cases i <;> cases j <;> try contradiction
      all_goals cases q <;> decide)

private inductive Sheet | base | first | second
  deriving DecidableEq

private def switchSheet : Vertex → Sheet → Sheet
  | .a, .base => .first
  | .a, .first => .base
  | .c, .base => .second
  | .c, .second => .base
  | _, q => q

private def infiniteLetter : Vertex → Sheet → Option CoverVertex
  | .s, .base => some .s
  | .s, .first => some .z
  | .s, .second => some .z'
  | .v, .base => some .l
  | .v, .first => some .y
  | .v, .second => some .y'
  | .u, _ => some .r
  | .b, .base | .b, .first => some .x
  | .d, .base | .d, .second => some .x'
  | _, _ => none

private def infiniteAction := coverAction switchSheet infiniteLetter
  (by intro i q; cases i <;> cases q <;> exact ⟨rfl, rfl⟩)
  (by intro i j h q; cases i <;> cases j <;> try contradiction
      all_goals cases q <;> exact ⟨rfl, rfl, rfl, rfl⟩)

-- On the base sheet, each proposed embedding acts by left multiplication on its source.
private theorem injective_of_action {Q : Type} (f : D →* W) (ρ : W →* Function.End (Q × D)) (q : Q)
    (h : ∀ i d, ρ (f (cover.simple i)) (q, d) = (q, cover.simple i * d)) :
    Function.Injective f := by
  have reads (w : D) : ∀ d, ρ (f w) (q, d) = (q, w * d) := by
    apply cover.toCoxeterSystem.simple_induction w
    · exact h
    · intro d
      simp only [map_one, one_mul]
      rfl
    · intro x y hx hy d
      rw [map_mul, map_mul]
      change ρ (f x) (ρ (f y) (q, d)) = _
      rw [hy, hx, mul_assoc]
  intro x y eq
  have he := (reads x 1).symm.trans ((congrArg (fun w => ρ w (q, 1)) eq).trans (reads y 1))
  simpa using congrArg Prod.snd he

private theorem gen_inv (i : Vertex) : (gen i)⁻¹ = gen i :=
  diagram.toCoxeterSystem.inv_simple i

private theorem end_mul {α : Type} (f g : Function.End α) (x : α) :
    (f * g) x = f (g x) := rfl

private theorem finiteAction_gen (i : Vertex) :
    finiteAction (gen i) = step flipSheet finiteLetter i := by
  unfold finiteAction coverAction
  apply liftRA_simple

private theorem infiniteAction_gen (i : Vertex) :
    infiniteAction (gen i) = step switchSheet infiniteLetter i := by
  unfold infiniteAction coverAction
  apply liftRA_simple

private theorem finite_injective : Function.Injective finiteHom := by
  apply injective_of_action finiteHom finiteAction false
  intro i d
  cases i <;> simp [finiteGen, conjugate, MulAut.conj_apply, gen_inv, finiteAction_gen, end_mul,
    step, flipSheet, finiteLetter, readLetter]

private theorem infinite_injective : Function.Injective infiniteHom := by
  apply injective_of_action infiniteHom infiniteAction .base
  intro i d
  cases i <;> simp [infiniteGen, conjugate, MulAut.conj_apply, gen_inv, infiniteAction_gen, end_mul,
    step, switchSheet, infiniteLetter, readLetter]

private def representative : Bool → W
  | false => 1
  | true => gen .u

private theorem changeSheet (i : Vertex) (p : Bool) :
    gen i * representative p =
      representative (flipSheet i p) * finiteHom (readLetter (finiteLetter i p)) := by
  cases i <;> cases p <;>
    simp only [representative, flipSheet, finiteLetter, readLetter, Bool.not_false, Bool.not_true,
      map_one, one_mul, mul_one, finiteHom_gen, finiteGen, conjugate, MulAut.conj_apply, gen_inv,
      mul_assoc, simple_sq]
  all_goals first
    | exact (commute_linked (by decide)).eq
    | rw [← mul_assoc, ← mul_assoc, simple_sq]; simp

private theorem finite_index : finiteHom.range.FiniteIndex := by
  have rep (w : W) : ∃ (p : Bool) (d : D), w = representative p * finiteHom d := by
    apply diagram.toCoxeterSystem.simple_induction_left w
    · exact ⟨false, 1, by simp [representative]⟩
    · rintro x i ⟨p, d, rfl⟩
      refine ⟨flipSheet i p, readLetter (finiteLetter i p) * d, ?_⟩
      change gen i * (representative p * finiteHom d) = _
      rw [← mul_assoc, changeSheet, mul_assoc, map_mul]
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun p => QuotientGroup.mk (s := finiteHom.range) (representative p))
  intro t
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨p, d, rfl⟩ := rep w
  exact ⟨p, (QuotientGroup.mk_mul_of_mem (s := finiteHom.range) _ ⟨d, rfl⟩).symm⟩

private theorem dihedral_gen (i : Vertex) : dihedralQuotient (gen i) = reflection i :=
  liftRA_simple ..

private theorem infinite_index : infiniteHom.range.index = 0 := by
  have hk : infiniteHom.range ≤ dihedralQuotient.ker := by
    rintro _ ⟨d, rfl⟩
    change dihedralQuotient (infiniteHom d) = 1
    apply cover.toCoxeterSystem.simple_induction d
    · intro i
      change dihedralQuotient (infiniteHom (cover.simple i)) = 1
      cases i <;> simp [infiniteGen, conjugate, MulAut.conj_apply, dihedral_gen, reflection]
    · simp
    · intro x y hx hy
      simp [hx, hy]
  have hzero : dihedralQuotient.ker.index = 0 := by
    rw [Subgroup.index_ker, dihedralQuotient.range_eq_top.mpr dihedralQuotient_surjective]
    simp
  exact zero_dvd_iff.mp (hzero ▸ Subgroup.index_dvd_of_le hk)

private theorem subgroupPair : ∃ H K : Subgroup W,
    H.FiniteIndex ∧ K.index = 0 ∧ Nonempty (H ≃* K) :=
  ⟨finiteHom.range, infiniteHom.range, finite_index, infinite_index,
    ⟨(MonoidHom.ofInjective finite_injective).symm.trans
      (MonoidHom.ofInjective infinite_injective)⟩⟩

private def touches (i j : Vertex) : Bool := edge i j || edge j i

private abbrev Near (i j : Vertex) := touches i j = true

private theorem near_symm {i j : Vertex} (h : Near i j) : Near j i := by
  simpa only [Near, touches, Bool.or_comm] using h

private theorem near_ne {i j : Vertex} (h : Near i j) : i ≠ j := by
  rintro rfl
  cases i <;> contradiction

private theorem swap {i j : Vertex} (h : Near i j) (w : W) :
    gen i * (gen j * w) = gen j * (gen i * w) := by
  have c : Commute (gen i) (gen j) := commute_linked (by
    change (edge i j || edge j i) = true at h
    simp [linked, Bool.or_assoc, h])
  rw [← mul_assoc, c.eq, mul_assoc]

@[simp] private theorem undo (i : Vertex) (w : W) : gen i * (gen i * w) = w :=
  diagram.toCoxeterSystem.simple_mul_simple_cancel_left i

private def mirror (i : Vertex) (v : Vertex → ℤ) (k : Vertex) : ℤ :=
  if k = i then -v i else if Near i k then v k else v k + 2 * v i

private def numbers : W →* Function.End (Vertex → ℤ) :=
  liftRA mirror (by
    intro i
    funext v k
    change mirror i (mirror i v) k = v k
    by_cases hk : k = i
    · subst k
      simp [mirror]
    · simp only [mirror, hk, ↓reduceIte]
      split <;> omega)
    (by
      intro i j e
      have h : Near i j := by simp [Near, touches, e]
      have ij := near_ne h
      have ji := ij.symm
      funext v k
      change mirror i (mirror j v) k = mirror j (mirror i v) k
      by_cases ki : k = i
      · subst k
        simp only [mirror, ite_eq_left h, ite_eq_left (near_symm h),
          ite_eq_right ij, ite_eq_right ji, ↓reduceIte]
      by_cases kj : k = j
      · subst k
        simp only [mirror, ite_eq_left h, ite_eq_left (near_symm h),
          ite_eq_right ij, ite_eq_right ji, ↓reduceIte]
      simp only [mirror, ki, kj, ij, ji, ite_eq_left h, ite_eq_left (near_symm h), ↓reduceIte]
      split_ifs <;> omega)

private def height (w : W) : Vertex → ℤ := numbers w (fun _ => 1)

@[simp] private theorem height_one (i : Vertex) : height 1 i = 1 := by
  unfold height
  rw [map_one]
  rfl

private theorem height_step (i : Vertex) (w : W) : height (gen i * w) = mirror i (height w) := by
  have eq : numbers (gen i) = mirror i := by unfold numbers; apply liftRA_simple
  unfold height
  rw [map_mul, end_mul, eq]

@[simp] private theorem height_same (i : Vertex) (w : W) :
    height (gen i * w) i = -height w i := by simp [height_step, mirror]

private theorem height_near {i j : Vertex} (h : Near i j) (w : W) :
    height (gen i * w) j = height w j := by
  rw [height_step, mirror, ite_eq_right (near_ne h).symm, ite_eq_left h]

private def Independent (i j : Vertex) := i ≠ j ∧ ¬Near i j

private theorem height_far {i j : Vertex} (h : Independent i j) (w : W) :
    height (gen i * w) j = height w j + 2 * height w i := by
  simp [height_step, mirror, h.1.symm, h.2]

-- A positive move prepends a generator whose current coordinate is positive.
-- We show that such paths have minimum length and reach every group element.
private inductive Good : W → ℕ → Prop
  | one : Good 1 0
  | step {w n} (i : Vertex) : Good w n → 0 < height w i → Good (gen i * w) (n + 1)

private theorem Good.sum_pos {w n} (g : Good w n) :
    ∀ i j, Independent i j → 0 < height w i + height w j := by
  induction g with
  | one => simp
  | @step w n k g hk ih =>
    intro i j hij
    have old := ih i j hij
    by_cases ki : k = i
    · subst k
      rw [height_same, height_far hij]
      omega
    by_cases kj : k = j
    · subst k
      have hji : Independent j i := ⟨hij.1.symm, fun h => hij.2 (near_symm h)⟩
      rw [height_same, height_far hji]
      omega
    simp only [height_step, mirror, Ne.symm ki, Ne.symm kj, ↓reduceIte]
    split_ifs <;> omega

private theorem Good.nonzero {w n} (g : Good w n) : ∀ i, height w i ≠ 0 := by
  induction g with
  | one => simp
  | @step w n j g hj ih =>
    intro i
    by_cases eq : j = i
    · subst i
      rw [height_same]
      omega
    by_cases h : Near j i
    · rw [height_near h]
      exact ih i
    have hij : Independent j i := ⟨eq, h⟩
    have := g.sum_pos _ _ hij
    rw [height_far hij]
    omega

private theorem Good.peel {w n} (g : Good w n) (i : Vertex) (hi : height w i < 0) :
    ∃ m, n = m + 1 ∧ Good (gen i * w) m := by
  induction g with
  | one => simp at hi
  | @step w n j g hj ih =>
    by_cases eq : j = i
    · subst i
      exact ⟨n, rfl, by simpa using g⟩
    by_cases h : Near j i
    · rw [height_near h] at hi
      obtain ⟨m, rfl, gm⟩ := ih hi
      refine ⟨m + 1, rfl, ?_⟩
      rw [swap (near_symm h)]
      exact gm.step j (by rwa [height_near (near_symm h)])
    have hij : Independent j i := ⟨eq, h⟩
    have := g.sum_pos _ _ hij
    rw [height_far hij] at hi
    omega

private def generators : Group.Generators W Vertex := ⟨gen, diagram.subgroupClosure_range_simple⟩

private noncomputable abbrev len := generators.wordLength

private theorem signed_cons (i : Vertex) (b : Bool) (l : List (Vertex × Bool)) :
    generators.wordProd ((i, b) :: l) = gen i * generators.wordProd l := by
  cases b <;> simp [Group.Generators.wordProd_cons, generators, gen_inv]

private theorem Good.le_length {w n} (g : Good w n) (l : List (Vertex × Bool))
    (eq : generators.wordProd l = w) : n ≤ l.length := by
  induction l generalizing w n with
  | nil =>
    rw [generators.wordProd_nil] at eq
    cases g with
    | one => simp
    | @step w n i g h =>
      have hn := height_same i w
      rw [← eq, height_one] at hn
      omega
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    rw [signed_cons] at eq
    subst w
    let v := generators.wordProd l
    by_cases h : height (gen i * v) i < 0
    · obtain ⟨m, rfl, gm⟩ := g.peel i h
      have hm := ih (w := v) (by simpa [v] using gm) rfl
      simpa using hm
    · have hn := g.nonzero i
      have hp : 0 < height (gen i * v) i := by change height (gen i * v) i ≠ 0 at hn; omega
      have gm : Good v (n + 1) := by simpa using g.step i hp
      have hm := ih gm rfl
      simp only [List.length_cons]
      omega

private theorem Good.length_eq {w n} (g : Good w n) : len w = n := by
  apply le_antisymm
  · induction g with
    | one => simp
    | @step w n i _ _ ih =>
      apply (generators.wordLength_le_iff _).2
      obtain ⟨l, hl, rfl⟩ := (generators.wordLength_le_iff _).1 ih
      exact ⟨(i, true) :: l, by simpa using hl, signed_cons ..⟩
  · obtain ⟨l, hl, eq⟩ := generators.exists_isGeodesic w
    simpa only [← eq, hl.eq] using g.le_length l eq

private theorem good (w : W) : Good w (len w) := by
  apply diagram.toCoxeterSystem.simple_induction_left w
  · simpa using Good.one
  · intro v i gv
    change Good (gen i * v) (len (gen i * v))
    by_cases hi : 0 < height v i
    · have g := gv.step i hi
      rwa [g.length_eq]
    · have := gv.nonzero i
      obtain ⟨m, _, gm⟩ := gv.peel i (by omega)
      rwa [gm.length_eq]

private theorem len_up {w i} (h : 0 < height w i) : len (gen i * w) = len w + 1 :=
  ((good w).step i h).length_eq

private theorem len_down {w i} (h : height w i < 0) : len (gen i * w) + 1 = len w := by
  have := len_up (w := gen i * w) (i := i) (by simpa using h)
  simpa using this.symm

private theorem exists_down {w : W} (h : w ≠ 1) : ∃ i, height w i < 0 := by
  generalize eq : len w = n
  have g : Good w n := eq ▸ good w
  cases g with
  | one => contradiction
  | step i _ hi => exact ⟨i, by simpa using hi⟩

private abbrev Down (w : W) (i : Vertex) := height w i < 0

private theorem neighbors_of_down {w i j} (hi : Down w i) (hj : Down w j) (hne : i ≠ j) :
    Near i j := by
  by_contra h
  have := (good w).sum_pos i j ⟨hne, h⟩
  change height w i < 0 at hi
  change height w j < 0 at hj
  omega

private theorem down_after_up {w i j} (hi : 0 < height w i) (hj : Down (gen i * w) j)
    (ne : i ≠ j) : Near i j ∧ Down w j := by
  by_cases h : Near i j
  · exact ⟨h, by simpa only [Down, height_near h] using hj⟩
  have hfar : Independent i j := ⟨ne, h⟩
  have := (good w).sum_pos i j hfar
  change height (gen i * w) j < 0 at hj
  rw [height_far hfar] at hj
  omega

private def apart (x y : W) := ∀ i, Down x i → ¬Down y i

private theorem left_diff (i : Vertex) (x y : W) :
    (gen i * x)⁻¹ * (gen i * y) = x⁻¹ * y := by
  simp [mul_assoc, gen_inv]

private theorem length_of_apart (x y : W) (h : apart x y) :
    len (x⁻¹ * y) = len x + len y := by
  by_cases hx : x = 1
  · simp [hx]
  obtain ⟨i, hi⟩ := exists_down hx
  have hy := h i hi
  have hpos : 0 < height y i := lt_of_le_of_ne (le_of_not_gt hy) ((good y).nonzero i).symm
  have ha : apart (gen i * x) (gen i * y) := by
    intro j hxj hyj
    have ne : i ≠ j := by
      rintro rfl
      change height (gen i * x) i < 0 at hxj
      rw [height_same] at hxj
      exact (not_lt_of_ge (neg_nonneg.mpr hi.le)) hxj
    obtain ⟨near, neg⟩ := down_after_up hpos hyj ne
    exact h j (by simpa only [Down, height_near near] using hxj) neg
  have shorter := length_of_apart _ _ ha
  rw [left_diff, len_up hpos] at shorter
  have := len_down hi
  omega
termination_by len x
decreasing_by exact Nat.lt_of_succ_le (len_down hi).le

-- The Gromov product at the identity counts common initial letters of geodesics.
private noncomputable def overlap (x y : W) : ℝ :=
  ((len x : ℝ) + len y - len (x⁻¹ * y)) / 2

private theorem overlap_nonneg (x y : W) : 0 ≤ overlap x y := by
  have h := generators.wordLength_mul_le x⁻¹ y
  rw [generators.wordLength_inv] at h
  unfold overlap
  have hc : (len (x⁻¹ * y) : ℝ) ≤ len x + len y := by exact_mod_cast h
  linarith

private theorem overlap_zero {x y : W} (h : apart x y) : overlap x y = 0 := by
  simp [overlap, length_of_apart _ _ h]

private theorem overlap_step {x y i} (hx : Down x i) (hy : Down y i) :
    overlap x y = overlap (gen i * x) (gen i * y) + 1 := by
  have h₁ : (len (gen i * x) : ℝ) + 1 = len x := by exact_mod_cast len_down hx
  have h₂ : (len (gen i * y) : ℝ) + 1 = len y := by exact_mod_cast len_down hy
  unfold overlap
  rw [left_diff]
  linarith

private theorem two_steps {x y : W} (h : 1 < overlap x y) :
    ∃ i j, Down x i ∧ Down y i ∧ Down (gen i * x) j ∧ Down (gen i * y) j := by
  by_contra hn
  by_cases a : apart x y
  · linarith [overlap_zero a]
  unfold apart at a
  push Not at a
  obtain ⟨i, hx, hy⟩ := a
  have b : apart (gen i * x) (gen i * y) := fun j hj hj' => hn ⟨i, j, hx, hy, hj, hj'⟩
  linarith [overlap_step hx hy, overlap_zero b]

private theorem no_square : ∀ i k j l : Vertex,
    i ≠ k → j ≠ l → Near i j → Near i l → Near k j → ¬Near k l := by decide

-- Without a common descent, two successive shared descents on each side of the
-- triple would give four vertices of a square in the diagram.
private theorem triple_of_overlaps {x y z : W} (hxy : 1 < overlap x y) (hyz : 1 < overlap y z) :
    ∃ i, Down x i ∧ Down y i ∧ Down z i := by
  by_contra hn
  have ht (i) (hx : Down x i) (hy : Down y i) (hz : Down z i) := hn ⟨i, hx, hy, hz⟩
  obtain ⟨i, k, xi, yi, xk, yk⟩ := two_steps hxy
  obtain ⟨j, l, yj, zj, yl, zl⟩ := two_steps hyz
  have ij : Near i j := neighbors_of_down yi yj (fun eq => ht i xi yi (eq ▸ zj))
  have kj : Near k j := by
    apply neighbors_of_down yk (show Down (gen i * y) j by rwa [Down, height_near ij])
    rintro rfl
    exact ht k (by simpa only [Down, height_near ij] using xk) yj zj
  have il : Near i l := by
    apply neighbors_of_down (show Down (gen j * y) i by rwa [Down, height_near (near_symm ij)]) yl
    rintro rfl
    exact ht i xi yi (by simpa only [Down, height_near (near_symm ij)] using zl)
  have ykl : Down (gen j * (gen i * y)) k := by rwa [Down, height_near (near_symm kj)]
  have yll : Down (gen j * (gen i * y)) l := by rwa [swap (near_symm ij), Down, height_near il]
  have kl : Near k l := by
    apply neighbors_of_down ykl yll
    rintro rfl
    exact ht k (by simpa only [Down, height_near il] using xk)
      (by simpa only [Down, height_near il] using yk)
      (by simpa only [Down, height_near (near_symm kj)] using zl)
  have ik : i ≠ k := by
    rintro rfl
    change height (gen i * y) i < 0 at yk
    rw [height_same] at yk
    exact (not_lt_of_ge (neg_nonneg.mpr yi.le)) yk
  have jl : j ≠ l := by
    rintro rfl
    change height (gen j * y) j < 0 at yl
    rw [height_same] at yl
    exact (not_lt_of_ge (neg_nonneg.mpr yj.le)) yl
  exact no_square i k j l ik jl ij il kj kl

private theorem overlap_triangle (x y z : W) :
    min (overlap x y) (overlap y z) - 1 ≤ overlap x z := by
  by_cases h : 1 < min (overlap x y) (overlap y z)
  · obtain ⟨i, hx, hy, hz⟩ := triple_of_overlaps (lt_min_iff.mp h).1 (lt_min_iff.mp h).2
    have shorter := overlap_triangle (gen i * x) (gen i * y) (gen i * z)
    rw [overlap_step hx hy, overlap_step hy hz, overlap_step hx hz, min_add_add_right]
    linarith
  · linarith [overlap_nonneg x z, le_of_not_gt h]
termination_by len x
decreasing_by exact Nat.lt_of_succ_le (len_down hx).le

private theorem hyperbolic : Group.IsHyperbolic W := by
  refine ⟨Vertex, inferInstance, generators, 1, zero_le_one, ?_⟩
  let instLocalAuto1 := generators.normedGroup
  have gp (w x y : W) : Metric.gromovProduct w x y = overlap (w⁻¹ * x) (w⁻¹ * y) := by
    rw [Metric.gromovProduct_eq]
    change ((len (w⁻¹ * x) : ℝ) + len (w⁻¹ * y) - len (x⁻¹ * y)) / 2 = _
    simp [overlap, mul_assoc]
  intro w x y z
  simpa only [gp] using overlap_triangle (w⁻¹ * x) (w⁻¹ * y) (w⁻¹ * z)

private theorem forall_vertex {P : Vertex → Prop} :
    (∀ i, P i) ↔ P .u ∧ P .v ∧ P .s ∧ P .a ∧ P .b ∧ P .c ∧ P .d :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _⟩, by
    rintro ⟨hu, hv, hs, ha, hb, hc, hd⟩ i
    cases i <;> assumption⟩

-- Deleting a clique leaves the diagram connected.
private theorem values_on_complement {β : Type*} (ok : Vertex → Prop) (f : Vertex → β)
    (clique : ∀ i j, linked edge i j = false → ok i ∨ ok j)
    (along : ∀ i j, edge i j = true → ok i → ok j → f i = f j)
    (i j : Vertex) (hi : ok i) (hj : ok j) : f i = f j := by
  simp [forall_vertex, linked, edge] at clique along
  cases i <;> cases j <;> grind only

private theorem some_up (w : W) : ∃ i, 0 < height w i := by
  have h := (good w).sum_pos .u .v ⟨by decide, by decide⟩
  by_cases hu : 0 < height w .u
  · exact ⟨.u, hu⟩
  · exact ⟨.v, by omega⟩

private noncomputable def uphill (w : W) : Vertex := (some_up w).choose

private theorem uphill_pos (w : W) : 0 < height w (uphill w) := (some_up w).choose_spec

private theorem uphill_values {β : Type*} (f : W → β) (w : W)
    (along : ∀ x i, len w < len x → len w < len (gen i * x) → f x = f (gen i * x))
    (i j : Vertex) (hi : 0 < height w i) (hj : 0 < height w j) :
    f (gen i * w) = f (gen j * w) := by
  apply values_on_complement (fun k => 0 < height w k) (fun k => f (gen k * w)) _ _ i j hi hj
  · intro k l h
    have sep : Independent k l := by
      simpa [Independent, linked, Near, touches, Bool.or_assoc] using h
    have := (good w).sum_pos k l sep
    omega
  · intro k l h hk hl
    have near : Near k l := by simp [Near, touches, h]
    have up₁ := len_up hk
    have up₂ := len_up hl
    have up₃ := len_up (w := gen k * w) (i := l) (by rwa [height_near near])
    have up₄ := len_up (w := gen l * w) (i := k) (by rwa [height_near (near_symm near)])
    have e₁ := along (gen k * w) l (by omega) (by omega)
    have e₂ := along (gen l * w) k (by omega) (by omega)
    rw [swap near] at e₂
    exact e₁.trans e₂.symm

-- An edge-constant function outside a ball extends over the next inner sphere by
-- taking its value at any uphill neighbor.
private theorem exterior_constant {β : Type*} (n : ℕ) (f : W → β)
    (along : ∀ x i, n ≤ len x → n ≤ len (gen i * x) → f x = f (gen i * x))
    (x y : W) (hx : n ≤ len x) (hy : n ≤ len y) : f x = f y := by
  classical
  induction n generalizing f x y with
  | zero =>
    have base (z : W) : f 1 = f z := by
      apply diagram.toCoxeterSystem.simple_induction_left z
      · rfl
      · intro v i ih
        exact ih.trans (along v i (Nat.zero_le _) (Nat.zero_le _))
    exact (base x).symm.trans (base y)
  | succ n ih =>
    let F (v : W) := if n < len v then f v else f (gen (uphill v) * v)
    have lift (v : W) (i : Vertex) (hv : n ≤ len v) (hs : n ≤ len (gen i * v))
        (up : 0 < height v i) : F v = F (gen i * v) := by
      have inc := len_up up
      have big : n < len (gen i * v) := by omega
      by_cases hv' : n < len v
      · simpa only [F, hv', big, ↓reduceIte] using along v i hv' big
      · have eq : n = len v := by omega
        simp only [F, hv', big, ↓reduceIte]
        exact uphill_values f v (eq ▸ along) _ _ (uphill_pos v) up
    have extended (v : W) (i : Vertex) (hv : n ≤ len v) (hs : n ≤ len (gen i * v)) :
        F v = F (gen i * v) := by
      by_cases up : 0 < height v i
      · exact lift v i hv hs up
      · have hn := (good v).nonzero i
        have pos : 0 < height (gen i * v) i := by rw [height_same]; omega
        simpa using (lift (gen i * v) i hs (by simpa using hv) pos).symm
    change n < len x at hx
    change n < len y at hy
    simpa only [F, hx, hy, ↓reduceIte] using ih F extended x y hx.le hy.le

private theorem finite_ball (n : ℕ) : {x : W | len x ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : W)).subset
    intro x hx
    exact Set.mem_singleton_iff.mpr (generators.wordLength_eq_zero_iff.mp (Nat.le_zero.mp hx))
  | succ n ih =>
    let B := {x : W | len x ≤ n}
    have finite : (⋃ i : Vertex, (fun x => gen i * x) '' B).Finite :=
      Set.finite_iUnion fun i => ih.image (fun x => gen i * x)
    apply (finite.insert 1).subset
    intro w hw
    by_cases h : w = 1
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    obtain ⟨i, hi⟩ := exists_down h
    apply Set.mem_insert_of_mem
    apply Set.mem_iUnion.mpr
    refine ⟨i, gen i * w, ?_, undo i w⟩
    change len w ≤ n + 1 at hw
    change len (gen i * w) ≤ n
    have := len_down hi
    omega

private theorem all_lengths (n : ℕ) : ∃ w : W, len w = n := by
  induction n with
  | zero => exact ⟨1, generators.wordLength_one⟩
  | succ n ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨gen (uphill w) * w, len_up (uphill_pos w)⟩

private abbrev cayley := SimpleGraph.mulCayley (Set.range gen)

private theorem adj_step (i : Vertex) (w : W) : cayley.Adj w (w * gen i) := by
  apply (SimpleGraph.mulCayley_adj' _ _ _).2
  refine ⟨?_, gen i, Set.mem_range_self _, Or.inl rfl⟩
  intro h
  have e : gen i = 1 := mul_left_cancel (a := w) (h.symm.trans (mul_one w).symm)
  have hn := height_same i (1 : W)
  rw [e, mul_one, height_one] at hn
  omega

private noncomputable abbrev radius (K : Finset W) := K.sup len

private theorem outside {K : Finset W} {w : W} (h : radius K < len w) : w ∉ (K : Set W) :=
  fun hw => (Nat.not_lt_of_ge (Finset.le_sup (f := len) hw)) h

private theorem far_eq (K : Finset W) {x y : W} (hx : radius K < len x)
    (hy : radius K < len y) :
    cayley.componentComplMk (outside hx) = cayley.componentComplMk (outside hy) := by
  classical
  let f (w : W) : cayley.ComponentCompl K :=
    if h : w⁻¹ ∉ (K : Set W) then cayley.componentComplMk h
    else cayley.componentComplMk (outside hx)
  have agree (v : W) (i : Vertex) (hv : radius K < len v) (hs : radius K < len (gen i * v)) :
      f v = f (gen i * v) := by
    have nv := outside (K := K) (w := v⁻¹) (by
      simpa only [len, Group.Generators.wordLength_inv] using hv)
    have ns := outside (K := K) (w := (gen i * v)⁻¹) (by
      simpa only [len, Group.Generators.wordLength_inv] using hs)
    simp only [f, dite_eq_left nv, dite_eq_left ns]
    apply cayley.componentComplMk_eq_of_adj
    simpa only [mul_inv_rev, gen_inv] using adj_step i v⁻¹
  have same := exterior_constant (n := radius K + 1) f agree x⁻¹ y⁻¹
    (by simpa using hx) (by simpa using hy)
  simpa only [f, inv_inv, dite_eq_left (outside hx), dite_eq_left (outside hy)] using same

private noncomputable def farPoint (K : Finset W) := (all_lengths (radius K + 1)).choose

private theorem farPoint_far (K : Finset W) : radius K < len (farPoint K) := by
  rw [farPoint, (all_lengths _).choose_spec]
  exact Nat.lt_succ_self _

private noncomputable def farComponent (K : Finset W) : cayley.ComponentCompl K :=
  cayley.componentComplMk (outside (farPoint_far K))

private theorem unique_end : cayley.end.ncard = 1 := by
  let s (K : (Finset W)ᵒᵖ) : cayley.componentComplFunctor.obj K := farComponent K.unop
  have sec : s ∈ cayley.end := by
    intro L K h
    have sub : K.unop ⊆ L.unop := CategoryTheory.le_of_op_hom h
    have far : radius K.unop < len (farPoint L.unop) :=
      lt_of_le_of_lt (Finset.sup_mono sub) (farPoint_far L.unop)
    change (farComponent L.unop).hom sub = farComponent K.unop
    exact far_eq K.unop far (farPoint_far K.unop)
  apply Set.ncard_eq_one.mpr
  refine ⟨s, Set.eq_singleton_iff_unique_mem.mpr ⟨sec, ?_⟩⟩
  intro t ht
  funext K
  have inf := cayley.end_componentCompl_infinite ⟨t, ht⟩ K
  obtain ⟨w, hw, hn⟩ := (inf.sdiff (finite_ball (radius K.unop))).nonempty
  obtain ⟨out, eq⟩ := hw
  have far : radius K.unop < len w := Nat.lt_of_not_ge hn
  exact eq.symm.trans (far_eq K.unop far (farPoint_far K.unop))

private theorem one_ended : IsOneEnded W := by
  classical
  refine ⟨(Set.finite_range gen).toFinset, ?_⟩
  rw [(Set.finite_range gen).coe_toFinset]
  exact ⟨diagram.subgroupClosure_range_simple, unique_end⟩

/--
Resolved true: Stark and Woodhouse proved that there are one-ended hyperbolic groups that are not
commensurably coHopfian, i.e. with a finite-index subgroup isomorphic to an infinite-index subgroup
(for example fundamental groups of simple surface amalgams). Source: M. Bestvina, Questions in
Geometric Group Theory (updated July 2004), Q 1.12 (Whyte),
https://www.math.utah.edu/~bestvina/eprints/questions-updated.pdf; resolution: E. Stark and D. J.
Woodhouse, Hyperbolic groups that are not commensurably coHopfian, Int. Math. Res. Not. IMRN,
arXiv:1812.07799, Theorem 1.1: "There exist one-ended hyperbolic groups that are not commensurably
coHopfian", where Γ is commensurably coHopfian if no finite-index subgroup of Γ is isomorphic to an
infinite-index subgroup; stated as answering Whyte's Q 1.12 on Bestvina's list,
https://arxiv.org/abs/1812.07799.
-/
public theorem oneEndedHyperbolicFiniteIndexIsoInfiniteIndex_holds :
    oneEndedHyperbolicFiniteIndexIsoInfiniteIndex :=
  ⟨W, inferInstance, hyperbolic, one_ended, subgroupPair⟩

end MathlibExt.GroupTheory.OneEndedHyperbolicCommensurablyCoHopfianAMR10Problem0112Wanted
