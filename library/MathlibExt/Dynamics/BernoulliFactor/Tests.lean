/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BernoulliFactor.Reserve
public import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

/-!
# Tests on labeled edges

At each mark one bit is left unused. In each of the other rows, a label selects one of two bits
in each column and takes their sum modulo two. Two different labels can be varied independently:
use a column where their choices differ. This gives the required product formula on simple cycles,
which need at most two labels at any one origin.
-/

@[expose] public section

namespace MathlibExt.Dynamics.BernoulliFactor

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
open MeasureTheory ProbabilityTheory Finset

variable {G J : Type} [Group G]

open Fin.CommRing in
/-- `CharTwo.add_self_eq_zero` for a binary label. -/
lemma bit_twice (b : Fin 2) : b + b = 0 := CharTwo.add_self_eq_zero b

omit [Group G] in
lemma preserving_add (m : Config G) :
    MeasurePreserving (fun x => x + m) (twoShiftMeasure G) (twoShiftMeasure G) := by
  let u := uniformOn (Set.univ : Set (Fin 2))
  have hp (a : G) : u.map (fun b => b + m a) = u := by
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      show (fun c => c + m a) ⁻¹' {b} = {b - m a} by
        ext c; exact (eq_sub_iff_add_eq : c = b - m a ↔ _).symm]
    simp [u, uniformOn_univ]
  refine ⟨Measurable.of_eval fun a => (measurable_pi_apply a).add_const _, ?_⟩
  change (Measure.infinitePi (fun _ : G => u)).map (fun x a => x a + m a) = _
  rw [Measure.infinitePi_map_pi _ (f := fun a b => b + m a) (fun _ => measurable_of_countable _)]
  simp_rw [hp]
  rfl

/-- Bits in the block reserved at a site. Only read this block at a mark. -/
def Reserve.bits (R : Reserve G J) (x : Config G) (g : G) : J → Fin 2 :=
  fun i => x (g * R.pos i)

@[fun_prop] lemma Reserve.measurable_bits (R : Reserve G J) (g : G) :
    Measurable (fun x => R.bits x g) := Measurable.of_eval fun _ => measurable_pi_apply _

/-- A fixed modification, independent of the input, supported on one block. -/
noncomputable def Reserve.mask (R : Reserve G J) (g : G) (u : J → Fin 2) : Config G :=
  Function.extend (fun i => g * R.pos i) u 0

lemma Reserve.mask_marks (R : Reserve G J) (g : G) (u : J → Fin 2) {x : Config G}
    (hx : view g x ∈ R.event) (h : G) :
    view h (x + R.mask g u) ∈ R.event ↔ view h x ∈ R.event := by
  refine (R.stable x _ g hx ?_ h).symm
  intro a ha
  have he : ¬ ∃ i, g * R.pos i = a := by simpa [eq_comm] using ha
  simp [mask, Function.extend_apply' _ _ _ he]

lemma Reserve.bits_add (R : Reserve G J) (x y : Config G) (g : G) :
    R.bits (x + y) g = R.bits x g + R.bits y g := rfl

lemma Reserve.bits_mask (R : Reserve G J) (g : G) (u : J → Fin 2) : R.bits (R.mask g u) g = u := by
  funext i
  exact ((mul_right_injective g).comp R.pos.injective).extend_apply u 0 i

lemma Reserve.bits_other (R : Reserve G J) {g h : G} {x : Config G} (hg : view g x ∈ R.event)
    (hh : view h x ∈ R.event) (hne : g ≠ h) (u : J → Fin 2) : R.bits (R.mask g u) h = 0 := by
  funext j
  exact Function.extend_apply' (f := fun i => g * R.pos i) u (0 : Config G) (h * R.pos j)
    fun ⟨i, hi⟩ => hne (R.separate _ _ _ hg hh i j hi)

/-- Equal fibers of a finite random variable have their common relative mass on `E`. -/
lemma uniform_mass {Ω α : Type} [MeasurableSpace Ω] [Fintype α] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (Y : Ω → α)
    (hm : ∀ a, MeasurableSet {x | Y x = a}) (b : α)
    (he : ∀ a, μ (E ∩ {x | Y x = a}) = μ (E ∩ {x | Y x = b})) :
    μ.real (E ∩ {x | Y x = b}) = μ.real E / Fintype.card α := by
  let F (a : α) := E ∩ {x | Y x = a}
  have hd : Pairwise (Function.onFun Disjoint F) := fun _ _ h => Set.disjoint_left.mpr
    (fun _ hx hy => h (hx.2.symm.trans hy.2))
  have h : E = ⋃ a, F a := by ext; simp [F]
  have hn : 0 < (Fintype.card α : ℝ) := by
    let _ : Nonempty α := ⟨b⟩
    exact_mod_cast Fintype.card_pos (α := α)
  rw [eq_div_iff hn.ne', mul_comm]
  conv_rhs => rw [h, measureReal_iUnion_fintype hd (fun a => hE.inter (hm a))]
  simp only [Measure.real, F, he, sum_const, card_univ, nsmul_eq_mul]

/-- The last bit, indexed by `none`, is not used by any test. -/
abbrev Block (l k : ℕ) := Option (Fin k × Fin l × Fin 2)

/-- A vertex and a slot, not just its two endpoints, identify an edge. -/
abbrev Edge (G : Type) (l : ℕ) := G × (Fin l → Fin 2)

variable {l k : ℕ}

/-- The vector of parity checks for a slot. -/
def test (s : Fin l → Fin 2) (u : Block l k → Fin 2) (t : Fin k) : Fin 2 :=
  ∑ a, u (some (t, a, s a))

lemma test_add (s : Fin l → Fin 2) (u v : Block l k → Fin 2) :
    test s (u + v) = test s u + test s v := by funext t; simp [test, sum_add_distrib]

/-- Alter all rows in a single column. -/
def column (a : Fin l) (b : Fin 2) (v : Fin k → Fin 2) : Block l k → Fin 2
  | none => 0
  | some (t, i, c) => if i = a ∧ c = b then v t else 0

lemma test_column (a : Fin l) (b : Fin 2) (v : Fin k → Fin 2) (s : Fin l → Fin 2) :
    test s (column a b v) = if s a = b then v else 0 := by
  funext t
  rw [test, sum_eq_single a]
  · by_cases h : s a = b <;> simp [column, h]
  · exact fun i _ hi => by simp [column, hi]
  · simp

/-- A test passes when all its rows vanish. -/
def passes (R : Reserve G (Block l k)) (x : Config G) (e : Edge G l) : Prop :=
  test e.2 (R.bits x e.1) = 0

@[fun_prop] lemma measurable_test (R : Reserve G (Block l k)) (e : Edge G l) :
    Measurable fun x => test e.2 (R.bits x e.1) :=
  (measurable_of_countable (test e.2)).comp (R.measurable_bits _)

lemma measurable_passes (R : Reserve G (Block l k)) (e : Edge G l) :
    MeasurableSet {x | passes R x e} := measurableSet_eq_fun (measurable_test R e) measurable_const

/-- At each edge of the set, there is at most one other edge with the same origin. -/
def TwoPerSite (F : Finset (Edge G l)) : Prop :=
  ∀ e ∈ F, ∀ a ∈ F, ∀ b ∈ F, a ≠ e → b ≠ e → a.1 = e.1 → b.1 = e.1 → a = b

omit [Group G] in
open Classical in
private lemma free_column (hl : 0 < l) {F : Finset (Edge G l)} (e : Edge G l)
    (he : e ∉ F) (ht : TwoPerSite (insert e F)) :
    ∃ i, ∀ a ∈ F, a.1 = e.1 → a.2 i ≠ e.2 i := by
  classical
  by_cases hex : ∃ a ∈ F, a.1 = e.1
  · obtain ⟨a, ha, h⟩ := hex
    have had : a.2 ≠ e.2 := fun hs => he ((Prod.ext h hs : a = e) ▸ ha)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp had
    refine ⟨i, fun b hb hb' => ?_⟩
    have eq := ht e (mem_insert_self _ _) b (mem_insert_of_mem hb) a (mem_insert_of_mem ha)
      (ne_of_mem_of_not_mem hb he) (ne_of_mem_of_not_mem ha he) hb' h
    exact eq.symm ▸ hi
  · exact ⟨⟨0, hl⟩, fun a ha h => (hex ⟨a, ha, h⟩).elim⟩

lemma tests_mass (R : Reserve G (Block l k)) (hl : 0 < l) {E : Set (Config G)}
    (hE : MeasurableSet E) (hfix : ∀ x ∈ E, ∀ y, (∀ g, view g y ∈ R.event ↔ view g x ∈ R.event) →
      y ∈ E) (F : Finset (Edge G l)) (ht : TwoPerSite F)
    (ha : ∀ x ∈ E, ∀ e ∈ F, view e.1 x ∈ R.event) :
    (twoShiftMeasure G).real (E ∩ {x | ∀ e ∈ F, passes R x e}) =
      (twoShiftMeasure G).real E * ((1 / 2 : ℝ) ^ k) ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert e F he ih =>
    obtain ⟨i, hi⟩ := free_column hl e he ht
    let A := E ∩ {x | ∀ a ∈ F, passes R x a}
    let Y := fun x => test e.2 (R.bits x e.1)
    have hm : MeasurableSet A := by
      apply hE.inter
      simp only [← Set.iInter_ofPred]
      exact MeasurableSet.biInter F.countable_toSet fun a _ => measurable_passes R a
    have hmY (v) : MeasurableSet {x | Y x = v} :=
      measurableSet_eq_fun (measurable_test R e) measurable_const
    have hunif (v) : twoShiftMeasure G (A ∩ {x | Y x = v}) =
        twoShiftMeasure G (A ∩ {x | Y x = 0}) := by
      let u := column i (e.2 i) v
      let m := R.mask e.1 u
      have hshift (x : Config G) (hx : x ∈ A) : x + m ∈ A := by
        have hg := ha x hx.1 e (mem_insert_self _ _)
        refine ⟨hfix x hx.1 _ (R.mask_marks _ _ hg), fun a h => ?_⟩
        unfold passes
        rw [R.bits_add, test_add, show test a.2 (R.bits x a.1) = 0 from hx.2 a h, zero_add]
        by_cases hne : e.1 = a.1
        · rw [← hne, show R.bits m e.1 = u from R.bits_mask _ _, test_column]
          simp [hi a h hne.symm]
        · rw [show R.bits m a.1 = 0 from R.bits_other hg (ha x hx.1 a (mem_insert_of_mem h)) hne u]
          funext; simp [test]
      have hYY (x : Config G) : Y (x + m) = Y x + v := by
        unfold Y
        rw [R.bits_add, test_add, show R.bits m e.1 = u from R.bits_mask _ _, test_column]
        simp
      rw [← (preserving_add m).measure_preimage (hm.inter (hmY v)).nullMeasurableSet]
      congr 1
      ext x
      have hA : x + m ∈ A ↔ x ∈ A := ⟨fun h => by
        have h0 : m + m = 0 := funext fun _ => bit_twice _
        simpa [add_assoc, h0] using hshift _ h, hshift x⟩
      change (x + m ∈ A ∧ Y (x + m) = v) ↔ x ∈ A ∧ Y x = 0
      rw [hA, hYY, add_eq_right]
    have hval := uniform_mass hm Y hmY 0 hunif
    have hsmall : TwoPerSite F := fun a ha' b hb c hc => ht a (mem_insert_of_mem ha') b
      (mem_insert_of_mem hb) c (mem_insert_of_mem hc)
    have ih' : (twoShiftMeasure G).real A = _ :=
      ih hsmall (fun x hx a h => ha x hx a (mem_insert_of_mem h))
    have heq : E ∩ {x | ∀ a ∈ insert e F, passes R x a} = A ∩ {x | Y x = 0} := by
      ext; simp [A, passes, Y, and_left_comm, and_comm]
    rw [heq, hval, ih', card_insert_of_notMem he, pow_succ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, div_eq_mul_inv,
      one_div, mul_assoc]

end MathlibExt.Dynamics.BernoulliFactor
