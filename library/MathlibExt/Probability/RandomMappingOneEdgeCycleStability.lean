/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Arcsine
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Cycle stability under one-edge resampling in a random mapping

Fix an origin $x$ in a uniform random endofunction on $n$ labels. Retain the other
$n-1$ images and draw a fresh uniform image for $x$, possibly its old one. Let $K$ count
labels that reach $x$, including $x$ itself. Its first-hit basin does not depend on the
outgoing edge at $x$. Given the basin, the origin is cyclic before and after the change
according to two independent Bernoulli trials with parameter $K/n$. Distinct targets
change the entire periodic set precisely when at least one makes $x$ cyclic. Two sets
of equal size may differ.

Conditional on old cyclicity, $K/n$ converges to the standard arcsine distribution.
The proof size-biases the singleton basin law, applies Stirling's formula in the interior,
and obtains an integrable arcsine bound even on the endpoint cells. Symmetry of the
finite weights, with its missing zero endpoint accounted for, gives the persistence and
change constants. Persistence given cyclicity tends to $1/2$, whereas any change in the
periodic set has probability asymptotic to $3\sqrt{\pi/2}/(2\sqrt n)$.

Source: Frieze–Karoński, *Introduction to Random Graphs*, authors' PDF dated December 14,
2026, [§21.2 "Mappings", Lemma 21.4, printed p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494), for the mapping model and
rooted-forest enumeration. The first-hit basin law is an input, not a new result of this
module; its counting argument is retained privately as the finite input.
-/

noncomputable section
open Finset Equiv Function Filter Topology MeasureTheory ProbabilityTheory
namespace MathlibExt.Probability.RandomMappingOneEdgeCycleStability

/-! ## Counting input: the first-hit basin law -/

open scoped Classical in
private def basin {V} [Fintype V] (R : Finset V) (f : V → V) :=
  univ.filter (fun x ↦ ∃ k : ℕ, f^[k] x ∈ R)

private inductive Route {V : Type*} (R : Finset V) (f : V → V) : V → V → Prop where
  | stop {v} : v ∈ R → Route R f v v
  | step {v z} : v ∉ R → Route R f (f v) z → Route R f v z

private lemma terminal {V R f} {x z : V} (h : Route R f x z) : z ∈ R := by
  induction h with
  | stop hx =>
    exact hx
  | step _ _ ih =>
    exact ih

private lemma unique_end {V R f} {x z w : V} (a : Route R f x z) (b : Route R f x w) : z = w := by
  induction a with
  | stop h =>
    cases b with
    | stop =>
      rfl
    | step t =>
      contradiction
  | step h _ ih =>
    cases b with
         | stop t =>
           contradiction
         | step _ s =>
           exact ih s

private lemma mem_basin {V} [Fintype V] (R : Finset V) (f : V → V) (x : V) :
    x ∈ basin R f ↔ ∃ z, Route R f x z := by
  classical
  simp only [basin, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, h⟩
    induction k generalizing x with
    | zero =>
      exact ⟨x, .stop h⟩
    | succ k ih =>
      by_cases b : x ∈ R
      · exact ⟨x, .stop b⟩
      · obtain ⟨z, hz⟩ := ih (f x) (by simpa only [iterate_succ_apply] using h)
        exact ⟨z, .step b hz⟩
  · rintro ⟨z, h⟩
    induction h with
    | stop h =>
      exact ⟨0, h⟩
    | step _ _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

private abbrev All {V} (R : Finset V) (f : V → V) := ∀ x, ∃ z, Route R f x z

private lemma route_map {V W} {R : Finset V} {S : Finset W} {f g} (e : V → W) (pres : ∀ x, e x ∈ S ↔
    x ∈ R) (comm : ∀ x, x ∉ R → e (f x) = g (e x)) {x z} (path :
    Route R f x z) : Route S g (e x) (e z) := by
  induction path with
  | stop h =>
    exact .stop ((pres _).mpr h)
  | step h _ ih =>
    exact .step (mt (pres _).mp h) (comm _ h ▸ ih)

private lemma route_iter {V R f} {x z : V} (p : Route R f x z) : ∃ k : ℕ, f^[k] x ∈ R := by
  induction p with
  | stop h =>
    exact ⟨0, h⟩
  | step _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

private lemma change_targets {V} [DecidableEq V] (R : Finset V) (a : V) (fresh : a ∉ R) (f : V →
    V) : All R f ↔ All (insert a R) f ∧ ¬ Route (insert a R) f (f a) a := by
  classical
  let S := insert a R
  have trunc {x z} (p : Route R f x z) : ∃ w, Route S f x w := by
    induction p with
    | stop h =>
      exact ⟨_, .stop (mem_insert_of_mem h)⟩
    | @step v z hn _ ih =>
      by_cases e : v = a
      · subst v
        exact ⟨_, .stop (mem_insert_self ..)⟩
      · obtain ⟨w, hw⟩ := ih
        exact ⟨w, .step (by simp [S, e, hn]) hw⟩
  constructor
  · intro all
    refine ⟨fun x ↦ (all x).elim (fun _ p ↦ trunc p), ?_⟩
    intro loop
    have hits (y : V) : ∃ k : ℕ, f^[k] y ∈ R := route_iter (all y).choose_spec
    let D (y : V) := Nat.find (hits y)
    have drop (y) (hy : y ∉ R) : D (f y) < D y := by
      have spec : f^[D y] y ∈ R := Nat.find_spec (hits y)
      cases e : D y with
      | zero =>
        rw [e] at spec
        exact (hy spec).elim
      | succ t =>
        rw [e, iterate_succ_apply] at spec
        exact Nat.lt_succ_of_le (Nat.find_min' _ spec)
    have decrease {v t} (w : Route S f v t) : D t ≤ D v := by
      induction w with
      | stop =>
        rfl
      | step h _ ih =>
        exact ih.trans (drop _ (fun hy ↦ h (mem_insert_of_mem hy))).le
    exact (not_le_of_gt (drop a fresh)) (decrease loop)
  · rintro ⟨all, good⟩
    obtain ⟨t, pt⟩ := all (f a)
    have lift {x y} (p : Route S f x y) (endOK : y ≠ a) : Route R f x y := by
      induction p with
      | stop h =>
        exact .stop ((mem_insert.mp h).resolve_left endOK)
      | step h _ ih =>
        exact .step (fun hy ↦ h (mem_insert_of_mem hy)) (ih endOK)
    have fromA := Route.step fresh (lift pt (fun eq ↦ good (eq ▸ pt)))
    have extend {x y} (q : Route S f x y) : ∃ z, Route R f x z := by
      induction q with
      | @stop y h =>
        rcases mem_insert.mp h with e | e
        · subst y
          exact ⟨t, fromA⟩
        · exact ⟨y, .stop e⟩
      | step h _ ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨z, .step (fun hy ↦ h (mem_insert_of_mem hy)) hz⟩
    exact fun v ↦ extend (all v).choose_spec

open scoped Classical in
private def counts {V} [Fintype V] [DecidableEq V] (R : Finset V) :=
    (univ.filter (fun f : V → V ↦ All R f)).card
-- Swap two possible first targets, transporting the forest while keeping the
-- domain index of the distinguished outgoing target edge fixed.

private lemma count_step {V} [Fintype V] [DecidableEq V] (R : Finset V) (a : V) (fresh : a ∉ R) :
    counts R * (R.card + 1) = counts (insert a R) * R.card := by
  classical
  let S := insert a R
  have ha : a ∈ S := mem_insert_self ..
  let dest (f : V → V) := if h : All S f then (h (f a)).choose else a
  have endp (f : V → V) (h : All S f) : Route S f (f a) (dest f) := by
    simpa only [dest, dite_eq_left h] using (h (f a)).choose_spec
  let U := univ.filter (fun f : V → V ↦ All S f)
  let B (j : V) := (U.filter (fun f ↦ dest f = j)).card
  have same (j : V) (hj : j ∈ S) : B a = B j := by
    let e := Equiv.swap a j
    have pres (x) : e x ∈ S ↔ x ∈ S := by
      by_cases b : x = a <;> by_cases c : x = j <;> simp [e, Equiv.swap_apply_def, b, c, hj, ha]
    let F (f : V → V) (x : V) := if x ∈ S then e (f x) else e (f (e x))
    have inv : Involutive F := by
      intro f
      funext x
      by_cases h : x ∈ S <;> simp [F, h, pres, e]
    have rm (f : V → V) {x z} (p : Route S f x z) : Route S (F f) (e x) (e z) :=
        route_map e pres (fun v hv ↦ by simp [F, pres, hv, e]) p
    have fw (f : V → V) (h : All S f) : All S (F f) := by
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨_, rm f (h x).choose_spec⟩
    have all (f : V → V) : All S (F f) ↔ All S f := ⟨fun h ↦ inv f ▸ fw (F f) h, fw f⟩
    have endF (f : V → V) (h : All S f) : dest (F f) = e (dest f) := by
      apply unique_end (endp _ (fw f h))
      have he := rm f (endp f h)
      simpa [F, ha] using he
    unfold B U
    rw [filter_filter, filter_filter, card_filter, card_filter, ← Equiv.sum_comp (inv.toPerm F)
      (fun f ↦ if All S f ∧ dest f = j then 1 else 0)]
    apply sum_congr rfl
    intro f _
    change _ = (if All S (F f) ∧ dest (F f) = j then 1 else 0)
    by_cases h : All S f
    · have cmp := e.injective.eq_iff (a := dest f) (b := a)
      rw [show e a = j from Equiv.swap_apply_left .., ← endF f h] at cmp
      split_ifs <;> tauto
    · simp only [h, mt (all f).mp h, false_and, ite_false]
  have sum : (∑ j ∈ S, B j) = counts S := by
    unfold B
    rw [sum_card_fiberwise_eq_card_filter]
    have eq : U.filter (fun f ↦ dest f ∈ S) = U :=
        filter_eq_self.mpr (fun f hf ↦ terminal (endp f (mem_filter.mp hf).2))
    rw [eq]
    rfl
  rw [sum_congr rfl (g := fun _ ↦ B a) (fun j hj ↦ (same j hj).symm), sum_const,
    nsmul_eq_mul] at sum
  have sz : S.card = R.card + 1 := card_insert_of_notMem fresh
  rw [sz] at sum
  have eq : U.filter (fun f ↦ dest f ≠ a) = univ.filter (fun f : V → V ↦ All R f) := by
    ext f
    simp only [U, mem_filter, mem_univ, true_and, change_targets R a fresh]
    apply and_congr_right
    intro h
    exact not_congr ⟨fun e ↦ by have z := endp f h; simpa only [e] using z, fun p ↦
        unique_end (endp f h) p⟩
  have ct := card_filter_add_card_filter_not (s := U) (p := fun f ↦ dest f = a)
  rw [eq] at ct
  have cR : (univ.filter (fun f : V → V ↦ All R f)).card = counts R := rfl
  have cS : U.card = counts S := rfl
  rw [cR, cS] at ct
  change B a + counts R = counts S at ct
  nlinarith only [sum, ct, congrArg (·*(R.card + 1)) ct]

private lemma count_all {V} [Fintype V] [DecidableEq V] (R : Finset V) :
    counts R * Fintype.card V = R.card * (Fintype.card V) ^ (Fintype.card V) := by
  classical
  generalize eq : Fintype.card V - R.card = k
  induction k using Nat.strong_induction_on generalizing R with
  | ind k ih =>
    by_cases full : R = univ
    · subst R
      have yes (f : V → V) : All univ f := fun x ↦ ⟨x, .stop (mem_univ _)⟩
      unfold counts
      rw [filter_true_of_mem (fun f _ ↦ yes f), card_univ, card_univ, Fintype.card_fun, mul_comm]
    obtain ⟨a, ha⟩ : ∃ a, a ∉ R := by
      by_contra! h
      exact full (eq_univ_of_forall h)
    have sz := card_insert_of_notMem ha
    have le := card_le_univ (insert a R)
    rw [sz] at le
    have z := ih (Fintype.card V - (R.card + 1)) (by omega) (insert a R) (by rw [sz])
    rw [sz] at z
    have st := count_step R a ha
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < R.card + 1)
    calc
      _ = (counts R * (R.card + 1)) * Fintype.card V := by
        ring
      _ = (counts (insert a R) * Fintype.card V) * R.card := by
        rw [st]
        ring
      _ = _ := by
        rw [z]
        ring

private lemma pull {V W} {R : Finset V} {S : Finset W} {f g} (e : V → W) (pres : ∀ x, e x ∈ S ↔
    x ∈ R) (comm : ∀ x, x ∉ R → e (f x) = g (e x)) {v z} (p :
    Route S g v z) : ∀ x, e x = v → ∃ t, Route R f x t ∧ e t = z := by
  induction p with
  | stop h =>
    rintro x rfl
    exact ⟨x, .stop ((pres _).mp h), rfl⟩
  | step h _ ih =>
    rintro x rfl
    have out := mt (pres x).mpr h
    obtain ⟨t, q, eq⟩ := ih (f x) (comm x out)
    exact ⟨t, .step out q, eq⟩

private abbrev Forest {V} (R : Finset V) := {g : V → V // (∀ x ∈ R, g x = x) ∧ All R g}

private def freeze {V} [DecidableEq V] (R : Finset V) (f : V → V) :=
    fun x ↦ if x ∈ R then x else f x

private lemma modify {V} {R : Finset V} {f g : V → V} (eq : ∀ x, x ∉ R → f x = g x) :
    All R f → All R g := fun h x ↦ ⟨_, route_map id (fun _ ↦ Iff.rfl) eq (h x).choose_spec⟩

private def freezeEq {V} [DecidableEq V] (R : Finset V) :
    {f : V → V // All R f} ≃ Forest R × (R → V) where
  toFun f := (⟨freeze R f.val, fun x h ↦ by simp [freeze, h], modify (fun x h ↦ by simp [freeze,
      h]) f.2⟩, fun x ↦ f.val x)
  invFun z := ⟨fun x ↦ if h : x ∈ R then z.2 ⟨x, h⟩ else z.1.val x, modify (fun x h ↦
      by simp [h]) z.1.2.2⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ R <;> simp [freeze, h]
  right_inv := by
    rintro ⟨g, b⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases h : x ∈ R <;> simp [freeze, h, g.2.1]
    · funext x
      simp [x.2]

private lemma forest_law {V} [Fintype V] (R : Finset V) (pos : 0 < Fintype.card V) :
    (Nat.card (Forest R) : ℝ) * (Fintype.card V : ℝ) = (R.card : ℝ) * (Fintype.card V : ℝ) ^
    (Fintype.card V - R.card) := by
  classical
  have count : Nat.card {f : V → V // All R f} = counts R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [Nat.card_congr (freezeEq R), Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := R), Fintype.card_coe] at count
  have z := count_all R
  rw [← count] at z
  have e : ((Nat.card (Forest R) : ℝ) * (Fintype.card V : ℝ) ^ R.card) * (Fintype.card V : ℝ) =
      (R.card : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card V) := by
    exact_mod_cast z
  have pow : (Fintype.card V : ℝ) ^ (Fintype.card V) = (Fintype.card V : ℝ) ^
      (Fintype.card V - R.card) * (Fintype.card V : ℝ) ^ R.card := by
    rw [← pow_add, Nat.sub_add_cancel (card_le_univ R)]
  apply (mul_left_inj' (pow_ne_zero R.card (Nat.cast_ne_zero.mpr pos.ne') :
      (Fintype.card V : ℝ) ^ R.card ≠ 0)).mp
  rw [pow] at e
  linear_combination e

private def onSet {V} [DecidableEq V] (R S : Finset V) := S.attach.filter (fun x ↦ x.val ∈ R)

private lemma mem_on {V} [DecidableEq V] (R S : Finset V) (x : S) : x ∈ onSet R S ↔ x.val ∈ R := by
  simp [onSet]

private lemma card_on {V} [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) :
    (onSet R S).card = R.card := by
  apply card_bij (fun x _ ↦ x.val)
  · intro x h
    exact (mem_on ..).mp h
  · intro x _ y _
    exact Subtype.ext
  · intro y h
    exact ⟨⟨y, sub h⟩, (mem_on ..).mpr h, rfl⟩

private abbrev Code {V} [Fintype V] [DecidableEq V] (R S : Finset V) :=
    Forest (onSet R S) × (R → V) × ((Sᶜ : Finset V) → (Sᶜ : Finset V))

private def draw {V} [Fintype V] [DecidableEq V] {R S : Finset V} (z : Code R S) (x : V) := if h :
    x ∈ R then z.2.1 ⟨x, h⟩ else if i :
    x ∈ S then (z.1.val ⟨x, i⟩).val else (z.2.2 ⟨x, mem_compl.mpr i⟩).val

private lemma basin_draw {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S)
    (z : Code R S) : basin R (draw z) = S := by
  ext x
  rw [mem_basin]
  constructor
  · rintro ⟨t, h⟩
    induction h with
    | stop h =>
      exact sub h
    | @step v t hn _ ih =>
      by_contra hv
      have b := (z.2.2 ⟨v, mem_compl.mpr hv⟩).2
      exact (mem_compl.mp b) (by simpa [draw, hn, hv] using ih)
  · intro hx
    let v : S := ⟨x, hx⟩
    obtain ⟨t, h⟩ := z.1.2.2 v
    exact ⟨_, route_map Subtype.val (fun i ↦ (mem_on R S i).symm) (fun i hi ↦ by simp [draw, i.2,
        mt (mem_on ..).mpr hi]) h⟩

private lemma root_subset {V} [Fintype V] (R : Finset V) (f : V → V) : R ⊆ basin R f :=
    fun x h ↦ (mem_basin ..).mpr ⟨x, .stop h⟩

private lemma forward {V} [Fintype V] {R : Finset V} (f : V → V) (x : V) (h : x ∉ R) :
    f x ∈ basin R f ↔ x ∈ basin R f := by
  rw [mem_basin, mem_basin]
  constructor
  · rintro ⟨t, q⟩
    exact ⟨t, .step h q⟩
  · rintro ⟨t, q⟩
    cases q with
    | stop e =>
      contradiction
    | step _ e =>
      exact ⟨t, e⟩
-- Read a map with a specified basin into the three independent coordinates.

private def split {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) (f : {f : V → V //
    basin R f = S}) : Code R S := by
  have cl (x) (hx : x ∉ R) : f.val x ∈ S ↔ x ∈ S := by
    simpa only [f.2] using forward f.val x hx
  let g (x : S) : S := if h : x.val ∈ R then x else ⟨f.val x, (cl x h).mpr x.2⟩
  have comm (x : S) (h : x ∉ onSet R S) : (g x).val = f.val x := by
    simp [g, mt (mem_on ..).mpr h]
  have all (x : S) : ∃ z, Route (onSet R S) g x z := by
    have b := (mem_basin R f.val x).mp (by rw [f.2]; exact x.2)
    obtain ⟨z, h⟩ := b
    obtain ⟨t, q, _⟩ := pull Subtype.val (fun x ↦ (mem_on ..).symm) comm h x rfl
    exact ⟨t, q⟩
  exact (⟨g, fun x h ↦ by simp [g, (mem_on ..).mp h], all⟩, fun x ↦ f.val x, fun x ↦ ⟨f.val x,
      mem_compl.mpr (mt (cl x (fun h ↦ (mem_compl.mp x.2) (sub h))).mp (mem_compl.mp x.2))⟩)

private def splitEquiv {V} [Fintype V] [DecidableEq V] {R S : Finset V} (sub : R ⊆ S) :
    {f : V → V // basin R f = S} ≃ Code R S where
  toFun := split sub
  invFun z := ⟨draw z, basin_draw sub z⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ R <;> by_cases c : x ∈ S <;> simp [draw, split, h, c]
  right_inv := by
    rintro ⟨g, b, c⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      apply Subtype.ext
      by_cases h : x.val ∈ R
      · simpa [split, draw, h] using (g.2.1 x ((mem_on ..).mpr h)).symm
      · simp [split, draw, h]
    · apply Prod.ext
      · funext x
        simp [split, draw]
      · funext x
        apply Subtype.ext
        have h : x.val ∉ S := mem_compl.mp x.2
        have b : x.val ∉ R := fun w ↦ h (sub w)
        simp [split, draw, h, b]

private def uniform {V : Type*} [Finite V] (P : V → Prop) :=
  (Nat.card {v : V // P v} : ℝ) / (@Fintype.card V (Fintype.ofFinite V) : ℝ)

private lemma uniform_card {V : Type*} [Finite V] (P : V → Prop) :
    uniform P = (Nat.card {v : V // P v} : ℝ) / (Nat.card V : ℝ) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card (α := V)]
  rfl

private lemma card_map {V} [Fintype V] :
    Nat.card (V → V) = (Fintype.card V) ^ (Fintype.card V) := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card]

private lemma pr_sum {V} [Fintype V] (P : V → Prop) [DecidablePred P] :
    uniform P = (∑ v, if P v then 1 else 0) / (Fintype.card V : ℝ) := by
  classical
  simp only [uniform_card]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

private lemma spec {V} [Fintype V] {R S : Finset V} (sub : R ⊆ S) (hs : S.Nonempty) :
    uniform (fun f : V → V ↦ basin R f = S) = (R.card : ℝ) / S.card * ((S.card : ℝ) /
    (Fintype.card V : ℝ)) ^ (S.card - R.card) * (((Fintype.card V - S.card : ℕ) : ℝ) /
    (Fintype.card V : ℝ)) ^ (Fintype.card V - S.card) := by
  classical
  let n := Fintype.card V
  let t := S.card
  let r := R.card
  let q := n - t
  have sr : r ≤ t := card_le_card sub
  have tn : t ≤ n := card_le_univ S
  have ht : (0 : ℝ) < t := by
    exact_mod_cast card_pos.mpr hs
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (card_pos.mpr hs) tn)
  have f := forest_law (onSet R S) (by simpa using card_pos.mpr hs)
  rw [Fintype.card_coe, card_on sub] at f
  have c := Nat.card_congr (splitEquiv sub)
  change _ = Nat.card (Forest (onSet R S) × (R → V) × ((Sᶜ : Finset V) → (Sᶜ : Finset V))) at c
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := R), Nat.card_eq_fintype_card (α := ↥(Sᶜ : Finset V)),
    Fintype.card_coe, card_compl] at c
  simp only [uniform_card]
  rw [card_map, c]
  push_cast
  change _ / (n : ℝ) ^ n = (r : ℝ) / t * ((t : ℝ) / n) ^ (t - r) * ((q : ℝ) / n) ^ q
  have ff : (Nat.card (Forest (onSet R S)) : ℝ) * t = (r : ℝ) * (t : ℝ) ^ (t - r) := f
  have power : (n : ℝ) ^ n = (n : ℝ) ^ r * ((n : ℝ) ^ (t - r) * (n : ℝ) ^ q) := by
    rw [← pow_add, ← pow_add]
    congr 1
    dsimp only [q]
    omega
  rw [power, div_pow, div_pow]
  change (Nat.card (Forest (onSet R S)) : ℝ) * ((n : ℝ) ^ r * (q : ℝ) ^ q) / _ = _
  field_simp
  linear_combination ff

private lemma add_sets {V} [Fintype V] [DecidableEq V] (R : Finset V) (k : ℕ) (P : Finset V →
    ℝ) (h : ∀ S ∈ (Rᶜ : Finset _).powersetCard k, uniform (fun f : V → V ↦ basin R f = R∪S) =
    P S) : uniform (fun f : V → V ↦ (basin R f).card = R.card + k) = ∑ S ∈ (Rᶜ :
    Finset _).powersetCard k, P S := by
  classical
  let T := (Rᶜ : Finset _).powersetCard k
  rw [← sum_congr rfl h]
  simp_rw [pr_sum]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro f _
  let B := basin R f
  have sub : R ⊆ B := root_subset ..
  have bij (S : Finset V) (hs : S ∈ T) : B = R∪S ↔ S = B \ R := by
    have no := (mem_powersetCard.mp hs).1
    constructor
    · intro e
      rw [e]
      ext x
      by_cases h : x ∈ R
      · have q : x ∉ S := fun hx ↦ (mem_compl.mp (no hx)) h
        simp [q, h]
      · simp [h]
    · rintro rfl
      exact (union_sdiff_of_subset sub).symm
  have row (S : Finset V) (hs : S ∈ T) :
      (if basin R f = R∪S then (1 : ℝ) else 0) = (if S = B \ R then 1 else 0) := by
    split_ifs <;> first | rfl | (have z := bij S hs; tauto)
  rw [sum_congr rfl row]
  have inside : B \ R ⊆ Rᶜ := fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2
  have sz := card_sdiff_of_subset sub
  by_cases e : B.card = R.card + k
  · have hk : (B \ R).card = k := by
      omega
    simp [e, show B \ R ∈ T from mem_powersetCard.mpr ⟨inside, hk⟩, ← show B = basin R f from rfl,
      T]
  · have hk : (B \ R).card ≠ k := by
      have l := card_le_card sub
      omega
    simp [e, ← show B = basin R f from rfl, T, mem_powersetCard, inside, hk]

private theorem size_law {n t : ℕ} (R : Finset (Fin n)) (hr : R.Nonempty) (lo : R.card ≤ t) :
    uniform (fun f : Fin n → Fin n ↦ (basin R f).card = t) =
      (R.card : ℝ) / t * ((n - R.card).choose (t - R.card) : ℝ) *
        ((t : ℝ) / n) ^ (t - R.card) * (((n - t : ℕ) : ℝ) / n) ^ (n - t) := by
  classical
  let k := t - R.card
  let mass := (R.card : ℝ) / t * ((t : ℝ) / n) ^ k * (((n - t : ℕ) : ℝ) / n) ^ (n - t)
  have eq : R.card + k = t := by
    dsimp [k]
    omega
  have row (S : Finset (Fin n)) (hs : S ∈ (Rᶜ : Finset _).powersetCard k) :
      uniform (fun f : Fin n → Fin n ↦ basin R f = R∪S) = mass := by
    have z := spec (R := R) (S := R∪S) subset_union_left (hr.mono subset_union_left)
    have dis : Disjoint R S := Finset.disjoint_left.mpr (fun x hx hsx ↦
        (mem_compl.mp ((mem_powersetCard.mp hs).1 hsx)) hx)
    have sz : (R∪S).card = t := by
      rw [card_union_of_disjoint dis, (mem_powersetCard.mp hs).2, eq]
    simpa only [sz, Fintype.card_fin] using z
  have e := add_sets R k (fun _ ↦ mass) row
  rw [eq, sum_const, nsmul_eq_mul, card_powersetCard, card_compl, Fintype.card_fin] at e
  rw [e]
  dsimp [k, mass]
  ring


/-! ## Resampling one origin -/

open scoped Classical in
-- The outgoing image of `x` does not affect this count.
/-- **Population reaching one origin.** `basinSize f x` is the number of labels $v$ with
$f^k(v)=x$ for some $k\ge0$, counting $x$ itself.

Source: defined here, for the singleton first-hit basin. -/
@[expose] public def basinSize {V} [Fintype V] (f : V → V) (x : V) :=
  (univ.filter (fun v ↦ ∃ k : ℕ, f^[k] v ∈ ({x} : Finset V))).card

private lemma basinSize_eq {V} [Fintype V] (f : V → V) (x : V) :
    basinSize f x = (basin {x} f).card := rfl

private lemma reach {V} [Fintype V] {f : V → V} {x y : V} :
    y ∈ basin {x} f ↔ ∃ k : ℕ, f^[k] y = x := by
  classical simp [basin]

private lemma up_basin {V} [Fintype V] [DecidableEq V] (f : V → V) (x y : V) :
    basin {x} (update f x y) = basin {x} f := by
  ext v
  rw [mem_basin, mem_basin]
  have h (u : V) (hu : u ∉ ({x} : Finset V)) : update f x y u = f u :=
    update_of_ne (by simpa using hu) ..
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, route_map id (fun _ ↦ Iff.rfl) h hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, route_map id (fun _ ↦ Iff.rfl) (fun u hu ↦ (h u hu).symm) hz⟩

private lemma periodic_image {V} (f : V → V) (x : V) :
    x ∈ periodicPts f ↔ ∃ k : ℕ, f^[k] (f x) = x := by
  rw [mem_periodicPts]
  constructor
  · rintro ⟨k, hk, eq⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨m, by simpa only [IsPeriodicPt, IsFixedPt, iterate_succ_apply] using eq⟩
  · rintro ⟨m, e⟩
    exact ⟨m + 1, by omega, by simpa only [IsPeriodicPt, IsFixedPt, iterate_succ_apply] using e⟩

/-- **Cyclicity after resampling.** The marked origin is cyclic exactly when its new
image belongs to the first-hit basin in the original table.

Source: derived here by closing a path to the marked label. -/
public theorem cyclic_update {V} [DecidableEq V] (f : V → V) (x y : V) :
    x ∈ periodicPts (update f x y) ↔ ∃ k : ℕ, f^[k] y = x := by
  have transfer {f g : V → V} (off : ∀ u, u ≠ x → f u = g u) {v : V} (k : ℕ)
      (h : f^[k] v = x) : ∃ j : ℕ, g^[j] v = x := by
    induction k generalizing v with
    | zero => exact ⟨0, h⟩
    | succ k ih =>
      by_cases eq : v = x
      · exact ⟨0, eq⟩
      · obtain ⟨j, ej⟩ := ih (by simpa only [iterate_succ_apply] using h)
        exact ⟨j + 1, by rwa [iterate_succ_apply, ← off _ eq]⟩
  rw [periodic_image, update_self]
  constructor <;> rintro ⟨k, hk⟩
  · exact transfer (fun u hu ↦ update_of_ne hu ..) k hk
  · exact transfer (fun u hu ↦ (update_of_ne hu ..).symm) k hk

private lemma per_iter {V} {f : V → V} {z : V} (hz : z ∈ periodicPts f) (i : ℕ) :
    f^[i] z ∈ periodicPts f := by
  obtain ⟨k, hk, e⟩ := hz
  refine ⟨k, hk, ?_⟩
  change f^[k] (f^[i] z) = f^[i] z
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, e.eq]

-- Every directed cycle survives taking images; conversely a path of $n$ steps on $n$ labels has
-- already repeated some vertex, so its final vertex is periodic.
/-- **Periodic vertices are the image after $n$ steps.** For a self-map $f$ of a finite type $V$,
the periodic points of $f$ are exactly the image of $f^{|V|}$.

Source: the cycle-and-in-trees decomposition in Frieze–Karoński, authors' PDF dated 14 December
2026, [§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
public theorem periodic_set_eq_image {V : Type*} [Fintype V] (f : V → V) :
    periodicPts f = Set.range (f^[Fintype.card V]) := by
  let n := Fintype.card V
  ext v
  constructor
  · intro hv
    have pre (k : ℕ) (v : V) (h : v ∈ periodicPts f) : ∃ w, f^[k] w = v := by
      induction k generalizing v with
      | zero => exact ⟨v, rfl⟩
      | succ k ih =>
        obtain ⟨u, hu, e⟩ := (bijOn_periodicPts f).surjOn h
        obtain ⟨w, hw⟩ := ih u hu
        exact ⟨w, by rwa [iterate_succ_apply', hw]⟩
    exact pre n v hv
  · rintro ⟨w, rfl⟩
    let path (j : Fin (n + 1)) := f^[j.val] w
    obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt path (by simp [n])
    have witness {i j : Fin (n + 1)} (lt : i < j) (eq : path i = path j) :
        f^[n] w ∈ periodicPts f := by
      have pi : path i ∈ periodicPts f := by
        refine ⟨j.val - i.val, by omega, ?_⟩
        change f^[j.val - i.val] (f^[i.val] w) = f^[i.val] w
        rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]
        exact eq.symm
      have h := per_iter pi (n - i.val)
      change f^[n - i.val] (f^[i.val] w) ∈ periodicPts f at h
      rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at h
    rcases lt_or_gt_of_ne ne with h | h
    · exact witness h eq
    · exact witness h eq.symm

private lemma no_cross {V} {f g : V → V} {x : V}
    (h : ∀ u, u ≠ x → f u = g u) (nc : x ∉ periodicPts f) : periodicPts f ⊆ periodicPts g := by
  intro z hz
  have e (i : ℕ) : g^[i] z = f^[i] z := by
    induction i with
    | zero =>
      rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact (h _ (fun q ↦ nc (q ▸ per_iter hz i))).symm
  obtain ⟨k, hk, hz⟩ := hz
  exact ⟨k, hk, (e k).trans hz.eq⟩

/-- **Equality of the entire periodic sets.** Changing the origin's image changes the set
of periodic labels exactly if the images differ and at least one makes the origin cyclic.
Equality here is not equality merely of cardinalities.

Source: derived here using bijectivity on periodic labels. -/
public theorem periodic_set_changed {V} [DecidableEq V] (f : V → V) (x y : V) :
    periodicPts f ≠ periodicPts (update f x y) ↔ f x ≠ y ∧
      (x ∈ periodicPts f ∨ x ∈ periodicPts (update f x y)) := by
  let g := update f x y
  have off (u : V) (hu : u ≠ x) : f u = g u := (update_of_ne hu ..).symm
  have self : g x = y := update_self ..
  constructor
  · intro ne
    constructor
    · intro e
      apply ne
      rw [← e, update_eq_self]
    · by_contra! no
      exact ne (Set.Subset.antisymm (no_cross off no.1) (no_cross (fun u h ↦ (off u h).symm) no.2))
  · rintro ⟨ne, hx⟩ eq
    change periodicPts f = periodicPts g at eq
    have xg : x ∈ periodicPts g := hx.elim (fun h ↦ eq ▸ h) id
    have gx : g x ∈ periodicPts f := eq.symm ▸ per_iter xg 1
    obtain ⟨w, hw, e⟩ := (bijOn_periodicPts f).surjOn gx
    by_cases h : w = x
    · subst w
      exact ne (e.trans self)
    · have e' : g w = g x := (off w h).symm.trans e
      exact h ((bijOn_periodicPts g).injOn (eq ▸ hw) xg e')

/-! ## Finite coupled law -/

-- Every theorem with an origin `x : Fin n` has $n>0$.
/-- **Coupled expectation on a nonempty label set.** `coupled F` is the sum of `F f y` over all
endofunctions $f$ of `Fin n` and all labels $y$, divided by $n^n\cdot n$. For $n>0$ this is the
expectation when $f$ and a fresh target $y$ are sampled independently and uniformly; the old target
can be drawn again. On zero labels there is no target to sample: the raw expression is zero even for
a constant-one statistic, not an expectation under a probability law.

Source: the one-edge experiment defined here for the mapping model of Frieze–Karoński, authors' PDF
dated 14 December 2026, [§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def coupled {n : ℕ} (F : (Fin n → Fin n) → Fin n → ℝ) :=
  (∑ f, ∑ y, F f y) / ((n : ℝ) ^ n * n)

private abbrev V (n : ℕ) := Fin n

private abbrev Map (n : ℕ) := V n → V n

private def av {n} (F : Map n → ℝ) := (∑ f, F f) / (n : ℝ) ^ n

private def vav {n} (F : V n → ℝ) := (∑ y, F y) / (n : ℝ)

private lemma iterE {n} (F : Map n → V n → ℝ) : coupled F = av (fun f ↦ vav (F f)) := by
  unfold coupled av vav
  rw [← sum_div, div_div, mul_comm]

private def flip {V} [DecidableEq V] (x : V) : (V → V) × V ≃ (V → V) × V where
  toFun z := (update z.1 x z.2, z.1 x)
  invFun z := (update z.1 x z.2, z.1 x)
  left_inv := by
    rintro ⟨f, y⟩
    simp
  right_inv := by
    rintro ⟨f, y⟩
    simp

private lemma smooth {n} (x : V n) (F : Map n → ℝ) :
    av F = av (fun f ↦ vav (fun z ↦ F (update f x z))) := by
  have pos : 0 < n := Nat.zero_lt_of_lt x.isLt
  have h := (flip x).sum_comp (fun z ↦ F z.1)
  simp only [Fintype.sum_prod_type] at h
  change (∑ f, ∑ z, F (update f x z)) = ∑ f : Map n, ∑ _ : V n, F f at h
  unfold av vav
  rw [← sum_div, h]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  field_simp

private lemma in_avg {n} (B : Finset (V n)) (u v : ℝ) [NeZero n] :
    vav (fun z ↦ if z ∈ B then u else v) = (B.card : ℝ) / n * u + (1 - (B.card : ℝ) / n) * v := by
  unfold vav
  rw [sum_ite, filter_mem_eq_inter, univ_inter]
  have h : (univ.filter (fun i : V n ↦ i ∉ B)) = Bᶜ := by
    ext i
    simp
  have nz : (n : ℝ) ≠ 0 := by
    exact_mod_cast NeZero.ne n
  rw [h]
  have fit : B.card ≤ n := by simpa using card_le_univ B
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub fit]
  field_simp [nz]

private lemma ad {n} (F G : Map n → ℝ) : av (fun f ↦ F f + G f) = av F + av G := by
  unfold av
  rw [sum_add_distrib, add_div]

private lemma am {n} (a : ℝ) (F : Map n → ℝ) : av (fun f ↦ a * F f) = a * av F := by
  unfold av
  rw [← mul_sum, mul_div_assoc]

private abbrev frac {n} (x : V n) (f : Map n) := (basinSize f x : ℝ) / n

open scoped Classical in
/-- **Two-snapshot cyclicity table given the basin size.** For a uniform endofunction $f$ of `Fin n`
and an independent uniform label $y$ replacing $f(x)$ (computed with `coupled`), the test function
takes the basin size $K$ (`basinSize f x`) and two flags: whether $x$ is periodic for $f$, and
whether it is periodic for $f$ with $f(x)$ replaced by $y$. Given $K$, the flags are independent
Bernoulli with parameter $K/n$.

Source: derived here using uniform replacement at the origin. -/
public theorem cyclicity_table {n} (x : Fin n) (F : ℕ → Bool → Bool → ℝ) :
    coupled (fun f y ↦ F (basinSize f x) (decide (x ∈ periodicPts f)) (decide (x ∈ periodicPts
        (update f x y)))) =
    (∑ f : Fin n → Fin n, let k := basinSize f x; let p := (k : ℝ) / n;
      p * (p * F k true true + (1 - p) * F k true false) + (1 - p) * (p * F k false true + (1 - p) *
          F k false false)) / (n : ℝ) ^ n := by
  classical
  let : NeZero n := ⟨(Nat.zero_lt_of_lt x.isLt).ne'⟩
  rw [iterE, smooth x]
  apply congrArg av
  funext f
  let B := basin {x} f
  let k := B.card
  have e (z) : x ∈ periodicPts (update f x z) ↔ z ∈ B := (cyclic_update ..).trans reach.symm
  have w (z y : V n) : x ∈ periodicPts (update (update f x z) x y) ↔ y ∈ B := by
    rw [update_idem]
    exact e y
  simp only [basinSize_eq, up_basin, e, w]
  change vav (fun z ↦ vav (fun y ↦ F k (decide (z ∈ B)) (decide (y ∈ B)))) = _
  have row (b : Bool) (y : V n) : F k b (decide (y ∈ B)) =
      if y ∈ B then F k b true else F k b false := by
    split_ifs <;> simp_all
  simp_rw [row, in_avg]
  let G (b : Bool) := (k : ℝ) / n * F k b true + (1 - (k : ℝ) / n) * F k b false
  change vav (fun z ↦ G (decide (z ∈ B))) = _
  have rr (z : V n) : G (decide (z ∈ B)) = if z ∈ B then G true else G false := by
    split_ifs <;> simp_all
  simp_rw [rr, in_avg]
  rfl

open scoped Classical in
/-- **Change probability for a fixed cut table.** With all off-origin entries fixed, draw both
targets uniformly. Writing $p=K/n$ with $K$ = `basinSize f x`, the fraction of ordered draws that
change the periodic set is $2p-p^2-p/n$.

Source: derived here by separating the inside and outside targets. -/
public theorem fixed_cut_change {n} (f : Fin n → Fin n) (x : Fin n) :
    (∑ z, ∑ y, if periodicPts (update f x z) ≠ periodicPts (update f x y) then (1 : ℝ) else 0) /
        (n : ℝ) ^ 2 = let p := (basinSize f x : ℝ) / n; 2 * p - p ^ 2 - p / n := by
  classical
  let : NeZero n := ⟨(Nat.zero_lt_of_lt x.isLt).ne'⟩
  rw [pow_two, ← div_div, sum_div]
  change vav (fun z ↦ vav (fun y ↦ if periodicPts (update f x z) ≠ periodicPts (update f x y)
    then (1 : ℝ) else 0)) = _
  let B := basin {x} f
  let p := (B.card : ℝ) / n
  have h (z y : V n) : periodicPts (update f x z) ≠ periodicPts (update f x y) ↔
      z ≠ y ∧ (z ∈ B ∨ y ∈ B) := by
    have id : update (update f x z) x y = update f x y := update_idem ..
    conv_lhs => rhs; rw [← id]
    rw [periodic_set_changed, update_self, update_idem, cyclic_update, cyclic_update, ← reach,
      ← reach]
  simp_rw [h]
  have row (z : V n) : vav (fun y : V n ↦ if z ≠ y ∧ (z ∈ B ∨ y ∈ B) then (1 : ℝ) else 0) =
      if z ∈ B then 1 - 1 / (n : ℝ) else p := by
    by_cases hz : z ∈ B
    · simp only [hz, true_or, and_true, ite_true]
      unfold vav
      have eq (y : V n) : (if z ≠ y then (1 : ℝ) else 0) = 1 - (if z = y then 1 else 0) := by
        by_cases e : z = y <;> simp [e]
      simp_rw [eq, sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_ite_eq,
        mem_univ, ite_true]
      have pos : 0 < n := Nat.zero_lt_of_lt x.isLt
      field_simp
    · simp only [hz, false_or, ite_false]
      have e (y : V n) : z ≠ y ∧ y ∈ B ↔ y ∈ B := ⟨And.right, fun hy ↦ ⟨fun eq ↦ hz (eq ▸ hy), hy⟩⟩
      simp_rw [e, in_avg]
      dsimp only [p]
      ring
  simp_rw [row, in_avg]
  change p * (1 - 1 / (n : ℝ)) + (1 - p) * p = 2 * p - p ^ 2 - p / n
  ring

open scoped Classical in
-- A fresh target in the basin changes the set if the old target was outside; if the old target
-- was inside, every different target changes it; the diagonal correction is $K/n^2$.
/-- **Probability that the periodic set changes.** For a uniform endofunction $f$ of `Fin n`, write
$K_f$ for `basinSize f x` and $p_f=K_f/n$. When the image of $x$ is replaced by an independent
uniform label, the probability that the set of periodic points changes is the average over all $f$
of $2p_f-p_f^2-p_f/n$.

Source: derived here from the deterministic equality criterion. -/
public theorem change_formula {n} (x : Fin n) :
    coupled (fun f y ↦ if periodicPts f ≠ periodicPts (update f x y) then (1 : ℝ) else 0) =
      (∑ f : Fin n → Fin n, let p := (basinSize f x : ℝ) / n; 2 * p - p ^ 2 - p / n) /
          (n : ℝ) ^ n := by
  classical
  rw [iterE, smooth x]
  apply congrArg av
  funext f
  have h := fixed_cut_change f x
  simp only [update_idem]
  unfold vav
  rw [← sum_div, div_div, ← pow_two]
  exact h

private def weight (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) /
    n) ^ (n - k)

private def sumW (n : ℕ) (G : ℕ → ℝ) := (∑ i ∈ range n, weight n (i + 1) * G (i + 1)) / (n : ℝ)

private lemma av_weight {n} (x : Fin n) (G : ℕ → ℝ) :
    av (fun f ↦ frac x f * G (basinSize f x)) = sumW n G := by
  classical
  let K (f : Map n) := basinSize f x
  have bounds (f : Map n) : 1 ≤ K f ∧ K f ≤ n := by
    refine ⟨card_pos.mpr ⟨x, root_subset {x} f (mem_singleton_self _)⟩, ?_⟩
    simpa [K, basinSize_eq] using card_le_univ (basin {x} f)
  have expand (f : Map n) : frac x f * G (K f) = ∑ i ∈ range n, if K f = i + 1 then ((i +
      1 : ℕ) : ℝ) / n * G (i + 1) else 0 := by
    rw [sum_eq_single (K f - 1)]
    · have b := bounds f
      rw [Nat.sub_add_cancel b.1, ite_eq_left rfl]
    · intro j _ ne
      rw [ite_eq_right (by omega)]
    · intro h
      exact (h (mem_range.mpr (by have b := bounds f; omega))).elim
  unfold av sumW
  change (∑ f : Map n, frac x f * G (K f)) / _ = _
  simp_rw [expand]
  rw [sum_comm, sum_div, sum_div]
  apply sum_congr rfl
  intro i hi
  have fit : i + 1 ≤ n := mem_range.mp hi
  have law := size_law (t := i + 1) ({x} : Finset (Fin n)) (singleton_nonempty _) (by simp)
  rw [pr_sum] at law
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_singleton,
    Nat.add_sub_cancel_right, Nat.cast_succ] at law
  let P (f : Map n) := K f = i + 1
  have factor (f : Map n) : (if K f = i + 1 then ((i + 1 : ℕ) : ℝ) / n * G (i + 1) else 0) =
      (if P f then 1 else 0) * (((i + 1 : ℕ) : ℝ) / n * G (i + 1)) := by
    by_cases h : P f <;> simp_all [P]
  simp_rw [factor]
  rw [← sum_mul]
  have c : (∑ f : Map n, if P f then (1 : ℝ) else 0) / (n : ℝ) ^ n = _ := law
  rw [mul_div_right_comm, c]
  unfold weight
  have nz : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have ch : ((n - 1).choose i : ℝ) * n = (n.choose (i + 1) : ℝ) * (i + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt x.isLt).ne'
    norm_cast
    rw [Nat.succ_sub_one]
    rw [mul_comm]
    exact Nat.add_one_mul_choose_eq m i
  have rep := (eq_div_iff nz.ne').mpr ch
  rw [rep, Nat.cast_succ, pow_succ _ i]
  norm_num only [Nat.cast_zero, zero_add]
  field_simp
open scoped Classical in
/-- **Mass of the marked basin when the origin is cyclic.** For a uniform endofunction $f$ of
`Fin n` (computed with `coupled`), write $K$ for `basinSize f x`. For every statistic $G$, the
expectation of $G(K)$ on the event that $x$ is periodic for $f$ is
$\sum_{k=1}^{n}\binom nk(k/n)^k(1-k/n)^{n-k}G(k)/n$; that is, at positive size $k$ the joint mass is
$\binom nk(k/n)^k(1-k/n)^{n-k}/n$, including $k=n$.

Source: derived here by size-biasing by $k/n$ the singleton basin law, which is the uniform case
($p_j=1/n$, $R=\{x\}$) of the predecessor-set law in Frieze–Karoński, authors' PDF dated 14 December
2026, [Theorem 21.10, p. 489](https://www.math.cmu.edu/~af1p/Book.pdf#page=499). -/
public theorem marked_law {n} (x : Fin n) (G : ℕ → ℝ) :
    coupled (fun f _ ↦ if x ∈ periodicPts f then G (basinSize f x) else 0) =
    (∑ i ∈ range n, let k := i + 1; (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (((n - k : ℕ) : ℝ) /
        n) ^ (n - k) * G k) / (n : ℝ) := by
  classical
  let F (k : ℕ) (b _ : Bool) := if b then G k else 0
  have h := cyclicity_table x F
  change _ = sumW n G
  rw [← av_weight x]
  convert h using 1
  · congr 1
    funext f y
    dsimp [F]
    split_ifs <;> simp_all
  · unfold av
    congr 1
    apply sum_congr rfl
    intro f _
    dsimp [F, frac]
    ring
open scoped Classical in
/-- **Baseline cyclicity.** For a uniform endofunction $f$ of `Fin n` (computed with `coupled`), the
probability that $x$ is periodic for $f$.

Source: the uniform mapping model, Frieze–Karoński, authors' PDF dated 14 December 2026,
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def cycleProb {n} (x : Fin n) :=
  coupled (fun f _ ↦ if x ∈ periodicPts f then (1 : ℝ) else 0)
open scoped Classical in
/-- **Persistence mass.** For a uniform endofunction $f$ of `Fin n` and an independent uniform
label $y$ (computed with `coupled`), the probability that $x$ is periodic both for $f$ and for
$f$ with $f(x)$ replaced by $y$.

Source: defined here for the one-image resampling experiment. -/
@[expose] public def bothProb {n} (x : Fin n) :=
    coupled (fun f y ↦ if x ∈ periodicPts f ∧ x ∈ periodicPts (update f x y) then (1 : ℝ) else 0)
open scoped Classical in
/-- **Probability of a change anywhere in the periodic set.** For a uniform endofunction $f$ of
`Fin n` and an independent uniform label $y$ (computed with `coupled`), the probability that the
set of periodic points of $f$ differs from that of $f$ with $f(x)$ replaced by $y$.

Source: defined here for the one-image resampling experiment. -/
@[expose] public def changeProb {n} (x : Fin n) :=
    coupled (fun f y ↦ if periodicPts f ≠ periodicPts (update f x y) then (1 : ℝ) else 0)

private lemma cycleW {n} (x : Fin n) : cycleProb x = sumW n (fun _ ↦ 1) := marked_law x (fun _ ↦ 1)

private lemma first {n} (x : Fin n) : av (fun f ↦ frac x f) = cycleProb x := by
  rw [cycleW, ← av_weight x]
  simp

private lemma second {n} (x : Fin n) : av (fun f ↦ frac x f ^ 2) = bothProb x := by
  classical
  let F (_ : ℕ) (a b : Bool) := if a && b then (1 : ℝ) else 0
  have h := cyclicity_table x F
  have e : bothProb x = coupled (fun f y ↦ F (basinSize f x) (decide (x ∈ periodicPts f)) (decide
      (x ∈ periodicPts (update f x y)))) := by
    simp [bothProb, F]
  rw [e, h]
  unfold av
  congr 1
  apply sum_congr rfl
  intro f _
  simp [F, frac, pow_two]

private lemma weight_symm {n k} (le : k ≤ n) : weight n (n - k) = weight n k := by
  unfold weight
  rw [Nat.choose_symm le, Nat.sub_sub_self le]
  ring

private lemma weighted_sum {n} (hn : 0 < n) :
    2 * sumW n (fun k ↦ (k : ℝ) / n) = sumW n (fun _ ↦ 1) + 1 / n := by
  let T (j : ℕ) := weight n j * ((j : ℝ) / n)
  let W := weight n
  let S := range (n + 1)
  have z : W 0 = 1 := by
    simp [W, weight, hn.ne']
  have t : T 0 = 0 := by
    simp [T]
  have symm (j : ℕ) (hj : j ∈ S) : T j + T (n - j) = W j := by
    have le : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp [T, W]
    rw [weight_symm le, Nat.cast_sub le]
    field_simp
    ring
  have flipS : (∑ i ∈ S, T (n - i)) = ∑ i ∈ S, T i := sum_flip ..
  have h := sum_congr rfl symm
  rw [sum_add_distrib, flipS] at h
  change (∑ i ∈ range (n + 1), T i) + (∑ i ∈ range (n + 1), T i) = ∑ i ∈ range (n + 1), W i at h
  simp only [sum_range_succ', t, z, add_zero] at h
  unfold sumW
  simp only [mul_one]
  change 2 * ((∑ i ∈ range n, T (i + 1)) / (n : ℝ)) = (∑ i ∈ range n, W (i + 1)) / (n : ℝ) + 1 / n
  rw [← add_div]
  linear_combination h / (n : ℝ)

-- The last subtraction removes a repeated target inside the first-hit basin.
/-- **Exact persistence and global change.** For a uniform endofunction $f$ of `Fin n` and an
independent uniform label $y$, let $c$ = `cycleProb x` be the probability that $x$ is periodic for
$f$, $b$ = `bothProb x` the probability that $x$ is periodic both for $f$ and for $f$ with $f(x)$
replaced by $y$, and $s$ = `changeProb x` the probability that these two maps have different sets of
periodic points. Then $2b=c+1/n$ and $s=2c-b-c/n$.

Source: derived here from symmetry of the size-biased basin weights away from the endpoints. -/
public theorem coupled_identities {n} (x : Fin n) :
    2 * bothProb x = cycleProb x + 1 / n ∧
      changeProb x = 2 * cycleProb x - bothProb x - cycleProb x / n := by
  classical
  have nz : 0 < n := Nat.zero_lt_of_lt x.isLt
  constructor
  · rw [← second, cycleW, ← weighted_sum nz]
    congr 1
    rw [← av_weight x]
    simp only [pow_two, frac]
  · rw [changeProb, change_formula, ← first, ← second]
    change av (fun f ↦ 2 * frac x f - frac x f ^ 2 - frac x f / n) = _
    simp_rw [show ∀ f : Map n, 2 * frac x f - frac x f ^ 2 - frac x f / n = 2 * frac x f + (-1) *
      (frac x f) ^ 2 + (-(1 / (n : ℝ))) * frac x f by intro f; ring, ad, am]
    ring

/-! ## The size-biased weights and their endpoint bounds -/

private def S := Stirling.stirlingSeq

private lemma fact (k : ℕ) (pos : 0 < k) :
    (k.factorial : ℝ) = S k * (Real.sqrt (2 * k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
  unfold S Stirling.stirlingSeq
  symm
  apply div_mul_cancel₀
  positivity

private def r (n k : ℕ) := (k : ℝ) / n

private def cycleConstant : ℝ := Real.sqrt (Real.pi / 2)

private lemma C_eq : cycleConstant = Real.sqrt Real.pi / Real.sqrt 2 :=
    Real.sqrt_div Real.pi_pos.le _

private lemma height {n k : ℕ} (kp : 0 < k) (kn : k < n) : Real.sqrt n * weight n k=
    (S n / (S k * S (n - k))) / (Real.sqrt 2 * Real.sqrt (r n k * (1 - r n k))) := by
  let b := n - k
  have bp : 0 < b := by
    dsimp [b]
    omega
  have sum : k + b = n := Nat.add_sub_of_le kn.le
  have kR : 0 < (k : ℝ) := by
    positivity
  have bR : 0 < (b : ℝ) := by
    positivity
  have nR : 0 < (n : ℝ) := by
    exact_mod_cast (kp.trans kn)
  have sub : 1 - r n k = (b : ℝ) / n := by
    dsimp [b, r]
    rw [Nat.cast_sub kn.le]
    field_simp
  have factorial := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial kn.le)
  push_cast at factorial
  change _ * (b.factorial : ℝ) = (n.factorial : ℝ) at factorial
  have bin : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * b.factorial) :=
      (eq_div_iff (by positivity)).mpr (by linear_combination factorial)
  have pow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ b := by
    rw [← pow_add, sum]
  have epow : Real.exp 1 ^ n = Real.exp 1 ^ k * Real.exp 1 ^ b := by
    rw [← pow_add, sum]
  have sk : S k ≠ 0 := by
    unfold S Stirling.stirlingSeq
    positivity
  have sb : S b ≠ 0 := by
    unfold S Stirling.stirlingSeq
    positivity
  unfold weight
  rw [bin, sub]
  change Real.sqrt n * ((n.factorial : ℝ) / ((k.factorial : ℝ) * b.factorial) * ((k : ℝ) / n) ^ k *
      ((b : ℝ) / n) ^ b) = (S n / (S k * S b)) / (Real.sqrt 2 * Real.sqrt (r n k * ((b : ℝ) / n)))
  rw [fact n (by omega), fact k kp, fact b bp]
  unfold r
  simp only [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)), Real.sqrt_mul (div_nonneg kR.le nR.le),
    Real.sqrt_div kR.le, Real.sqrt_div bR.le, div_pow, pow, epow]
  field_simp

private def stirlingBound : ℝ := S 1 / (Real.sqrt Real.pi) ^ 2

private lemma ratio_bd {n k : ℕ} (kp : 0 < k) (kn : k < n) :
    S n / (S k * S (n - k)) ≤ stirlingBound := by
  have bp : 0 < n - k := by
    omega
  have sup : S n ≤ S 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (kp.trans kn).ne'
    exact Stirling.stirlingSeq'_antitone (show 0 ≤ j by omega)
  unfold stirlingBound
  rw [pow_two]
  apply div_le_div₀ _ sup (by positivity)
  · exact mul_le_mul (Stirling.sqrt_pi_le_stirlingSeq kp.ne')
        (Stirling.sqrt_pi_le_stirlingSeq bp.ne') (by positivity)
        (by unfold S Stirling.stirlingSeq; positivity)
  · unfold S Stirling.stirlingSeq
    positivity

private def binAt (n : ℕ) (x : ℝ) := ⌊(n : ℝ) * x⌋₊ + 1

private lemma partT (x : ℝ) (hx : 0 < x) : Tendsto (fun n ↦ r n (binAt n x)) atTop (𝓝 x) := by
  have v := (tendsto_const_nhds (x := x)).add (tendsto_const_nhds.div_atTop (a :=
      (1 : ℝ)) tendsto_natCast_atTop_atTop)
  rw [add_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v _ _ <;>
      filter_upwards [eventually_ge_atTop 1] with n hn <;> unfold r binAt <;> push_cast
  · rw [le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  · rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), mul_comm x]
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx.le)]

private lemma growPart {g : ℕ → ℕ} {u : ℝ} (pos : 0 < u) (lim : Tendsto (fun n ↦
    r n (g n)) atTop (𝓝 u)) : Tendsto g atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have L := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos pos lim
  apply L.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (n : ℝ) * ((g n : ℝ) / n) = _
  field_simp

private lemma h_lim (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * weight n (binAt n x)) atTop (𝓝 (cycleConstant *
    arcsinePDFReal x)) := by
  let k (n : ℕ) := binAt n x
  have left := partT x hx
  have below := left.eventually_lt_const hx1
  have fit : ∀ᶠ n in atTop, k n < n := by
    filter_upwards [below, eventually_ge_atTop 1] with n h hn
    change (k n : ℝ) / n < 1 at h
    rw [div_lt_one (by positivity)] at h
    exact_mod_cast h
  have right : Tendsto (fun n ↦ r n (n - k n)) atTop (𝓝 (1 - x)) := by
    apply ((tendsto_const_nhds (x := (1 : ℝ))).sub left).congr'
    filter_upwards [fit] with n h
    unfold r
    rw [Nat.cast_sub h.le]
    have np : 0 < n := by
      omega
    change 1 - (k n : ℝ) / n = ((n : ℝ) - k n) / n
    field_simp
  have ss : Tendsto S atTop (𝓝 (Real.sqrt Real.pi)) := Stirling.tendsto_stirlingSeq_sqrt_pi
  have R := ss.div ((ss.comp (growPart hx left)).mul (ss.comp (growPart
      (by linarith : 0 < 1 - x) right))) (by positivity)
  have den := (tendsto_const_nhds (x := Real.sqrt 2)).mul ((left.mul ((tendsto_const_nhds (x :=
      (1 : ℝ))).sub left)).sqrt)
  have lim := R.div den (by positivity)
  have limitValue : (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) /
      (Real.sqrt 2 * Real.sqrt (x * (1 - x))) = cycleConstant * arcsinePDFReal x := by
    rw [C_eq, arcsinePDFReal, ite_eq_left ⟨hx, hx1⟩]
    have pi := Real.sq_sqrt Real.pi_pos.le
    field_simp
    nlinarith only [pi]
  rw [limitValue] at lim
  apply lim.congr'
  filter_upwards [fit] with n h
  exact (height (Nat.succ_pos _) h).symm

private def densityBound : ℝ := (2 * stirlingBound + 1) * Real.pi

private lemma Apos : 0 ≤ stirlingBound := by
  unfold stirlingBound S Stirling.stirlingSeq
  positivity

private lemma scale_bound {n : ℕ} (np : 0 < n) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Real.sqrt n * weight n (binAt n x) ≤ densityBound * arcsinePDFReal x := by
  let k := binAt n x
  have kp : 0 < k := Nat.succ_pos _
  have nR : 0 < (n : ℝ) := by
    positivity
  have fst : n * x < k := by
    simpa only [k, binAt, Nat.cast_succ] using Nat.lt_floor_add_one ((n : ℝ) * x)
  have lst : (k : ℝ) ≤ n * x + 1 := by
    dsimp [k, binAt]
    push_cast
    linarith [Nat.floor_le (mul_nonneg nR.le hx.le)]
  have kn : k ≤ n := by
    dsimp [k, binAt]
    apply Nat.succ_le_of_lt
    rw [Nat.floor_lt (mul_nonneg nR.le hx.le)]
    nlinarith [mul_lt_mul_of_pos_left hx1 nR]
  have pos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr (mul_pos hx (by linarith))
  rw [arcsinePDFReal, ite_eq_left ⟨hx, hx1⟩, densityBound]
  have simpB : (2 * stirlingBound + 1) * Real.pi * (1 / (Real.pi * Real.sqrt (x * (1 - x)))) = (2 *
      stirlingBound + 1) / Real.sqrt (x * (1 - x)) := by
    field_simp
  rw [simpB]
  by_cases e : k = n
  · have e' : binAt n x = n := e
    rw [e', weight]
    simp only [Nat.choose_self, Nat.cast_one, div_self nR.ne', one_pow, Nat.sub_self, pow_zero,
      mul_one]
    rw [le_div_iff₀ pos]
    have le : (n : ℝ) * (x * (1 - x)) ≤ 1 := by
      rw [e] at lst
      have L : (n : ℝ) * (1 - x) ≤ 1 := by
        linarith
      calc
        _ = (n * (1 - x)) * x := by
          ring
           _ ≤ 1 * x := mul_le_mul_of_nonneg_right L hx.le
           _ ≤ 1 := by
             linarith
    rw [← Real.sqrt_mul nR.le]
    apply (Real.sqrt_le_one.mpr le).trans
    linarith [Apos]
  · have low : x ≤ r n k := by
      unfold r
      rw [le_div_iff₀ nR, mul_comm]
      exact fst.le
    have rk : r n k < 1 := by
      unfold r
      rw [div_lt_one nR]
      exact_mod_cast lt_of_le_of_ne kn e
    have right : 1 - x ≤ 2 * (1 - r n k) := by
      unfold r
      have one : (k : ℝ) + 1 ≤ n := by
        exact_mod_cast (show k + 1 ≤ n by omega)
      field_simp
      nlinarith only [lst, one]
    have prod : x * (1 - x) ≤ 2 * (r n k * (1 - r n k)) := by
      nlinarith only [mul_le_mul_of_nonneg_left right hx.le, mul_le_mul_of_nonneg_right low
          (sub_nonneg.mpr rk.le)]
    rw [height kp (lt_of_le_of_ne kn e)]
    have pref := ratio_bd kp (lt_of_le_of_ne kn e)
    have r0 := hx.trans_le low
    have den : 0 < Real.sqrt 2 * Real.sqrt (r n k * (1 - r n k)) := by
      positivity
    have cmp := Real.sqrt_le_sqrt prod
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at cmp
    apply (div_le_div_of_nonneg_right pref den.le).trans
    apply (div_le_div_of_nonneg_left Apos pos cmp).trans
    apply div_le_div_of_nonneg_right _ pos.le
    linarith [Apos]

private def grid (s x : ℝ) := ⌊s * x⌋₊

private lemma integral_step (s : ℝ) (pos : 0 < s) (M : ℕ) (f : ℕ → ℝ) (cut : ∀ j, M ≤ j → f j = 0) :
    (∫ y in Set.Ici (0 : ℝ), f (grid s y)) = (∑ j ∈ range M, f j) / s := by
  let I (j : ℕ) := Set.Ico ((j : ℝ) / s) ((j + 1 : ℝ) / s)
  let F (j : ℕ) := (I j).indicator (fun _ : ℝ ↦ f j)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have char (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : y ∈ I j ↔ grid s y = j := by
    rw [grid, Nat.floor_eq_iff (mul_nonneg pos.le hy)]
    dsimp [I]
    rw [Set.mem_Ico, div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm s y]
  have eq : (fun y : ℝ ↦ f (grid s y)) =ᵐ[μ] (fun y ↦ ∑ j ∈ range M, F j y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    have row (j : ℕ) : F j y = if j = grid s y then f j else 0 := by
      simp [F, Set.indicator_apply, char y hy, eq_comm]
    simp_rw [row]
    by_cases h : grid s y < M
    · simp [mem_range, h]
    · simp [mem_range, h, cut _ (Nat.le_of_not_gt h)]
  have subset (j : ℕ) : I j ⊆ Set.Ici (0 : ℝ) :=
      fun _ h ↦ (div_nonneg (Nat.cast_nonneg _) pos.le).trans h.1
  have int (j : ℕ) : Integrable (F j) μ := by
    apply Integrable.integrableOn
    apply (integrableOn_const ?_).integrable_indicator measurableSet_Ico
    exact measure_Ico_lt_top.ne
  have val (j : ℕ) : (∫ y, F j y ∂μ) = f j / s := by
    have le : (j : ℝ) / s ≤ (j + 1 : ℝ) / s := by
      gcongr
      linarith
    dsimp only [F, μ]
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr (subset j), Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr le), smul_eq_mul]
    ring
  rw [integral_congr_ae eq, integral_finsetSum _ (fun j _ ↦ int j), sum_congr rfl (fun j _ ↦ val j),
    sum_div]



private def curve (n : ℕ) (h : ℝ → ℝ) := (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦
  Real.sqrt n * weight n (binAt n x) * h (r n (binAt n x)))

private lemma area {n : ℕ} (hn : 0 < n) (h : ℝ → ℝ) :
    (∫ x, curve n h x) = Real.sqrt n * sumW n (fun k ↦ h (r n k)) := by
  let f (j : ℕ) := if j < n then Real.sqrt n * weight n (j + 1) * h (r n (j + 1)) else 0
  have s := integral_step (n : ℝ) (Nat.cast_pos.mpr hn) n f
      (fun j hj ↦ ite_eq_right (Nat.not_lt.mpr hj))
  unfold curve
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ico]
  have lhs : (∫ x in Set.Ici (0 : ℝ), f (grid n x)) = (∫ x in Set.Ico (0 : ℝ) 1, Real.sqrt n *
      weight n (binAt n x) * h (r n (binAt n x))) := by
    rw [← Measure.restrict_restrict_of_subset (μ := volume) (show Set.Ico (0 : ℝ) 1 ⊆ Set.Ici 0 from
      fun _ h ↦ h.1), ← integral_indicator measurableSet_Ico]
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    by_cases u : x < 1
    · have inside : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx, u⟩
      have small : grid n x < n := by
        rw [grid, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hx)]
        nlinarith [mul_lt_mul_of_pos_left u (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
      rw [Set.indicator_of_mem inside]
      dsimp only [f]
      rw [ite_eq_left small]
      rfl
    · have big : n ≤ grid n x := by
        apply Nat.le_floor
        change (n : ℝ) ≤ n * x
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt u) (Nat.cast_nonneg (α := ℝ) n)]
      rw [Set.indicator_of_notMem (show x ∉ Set.Ico (0 : ℝ) 1 from fun h ↦ u h.2)]
      exact ite_eq_right (Nat.not_lt.mpr big)
  rw [← lhs, s, sumW, mul_div_assoc', mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  dsimp only [f]
  rw [ite_eq_left (mem_range.mp hj)]
  ring

private lemma pdf0 (x) : 0 ≤ arcsinePDFReal x := by
  unfold arcsinePDFReal
  split_ifs <;> positivity

private lemma pdfM : Measurable arcsinePDFReal := by
  unfold arcsinePDFReal
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma pdfI : Integrable arcsinePDFReal := by
  by_contra no
  have h := integral_undef no
  rw [integral_arcsinePDFReal] at h
  norm_num at h

private lemma arcsine_int (h : ℝ → ℝ) : (∫ x, h x ∂arcsineMeasure)=∫ x, arcsinePDFReal x * h x := by
  rw [arcsineMeasure, integral_withDensity_eq_integral_toReal_smul pdfM.ennreal_ofReal
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (pdf0 _), smul_eq_mul]

private lemma weakW (h : ℝ → ℝ) (hc : Continuous h) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * sumW n (fun k ↦ h (r n k))) atTop (𝓝 (cycleConstant * (∫ x,
    h x ∂arcsineMeasure))) := by
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤
      1)) hc.abs.continuousOn
  let bound (x) := (densityBound*|h a|) * arcsinePDFReal x
  have int : Integrable bound := pdfI.const_mul _
  have meas (n) : AEStronglyMeasurable (curve n h) volume := by
    unfold curve
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Ioo
    exact ((measurable_of_countable (fun k : ℕ ↦ Real.sqrt n * weight n k *
        h (r n k))).comp ((Nat.measurable_floor.comp (measurable_const.mul measurable_id)).add_const
        1))
  have bnn : 0 ≤ densityBound := by
    unfold densityBound
    have := Apos
    positivity
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖curve n h x‖ ≤ bound x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply Eventually.of_forall
    intro x
    unfold curve
    rw [Set.indicator_apply]
    split_ifs with hx
    · have k := binAt n x
      have fit : binAt n x ≤ n := by
        unfold binAt
        apply Nat.succ_le_of_lt
        rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hx.1.le)]
        nlinarith [mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (n : ℝ))]
      have ok : r n (binAt n x) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by unfold r; positivity, (div_le_one (by positivity : 0 < (n : ℝ))).mpr
          (by exact_mod_cast fit)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold weight; positivity : 0 ≤ Real.sqrt n *
        weight n (binAt n x))]
      apply (mul_le_mul (scale_bound hn hx.1 hx.2) (ha ok) (abs_nonneg _) (mul_nonneg bnn
          (pdf0 _))).trans_eq
      unfold bound
      ring
    · rw [norm_zero]
      unfold bound
      exact mul_nonneg (mul_nonneg bnn (abs_nonneg _)) (pdf0 _)
  have pt : ∀ᵐ x ∂volume, Tendsto (fun n ↦ curve n h x) atTop (𝓝 (cycleConstant *
      (arcsinePDFReal x * h x))) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [curve, Set.indicator_of_mem hx, ← mul_assoc]
      exact (h_lim x hx.1 hx.2).mul (hc.continuousAt.tendsto.comp (partT x hx.1))
    · have z : ¬(0 < x ∧ x < 1) := hx
      simp [curve, arcsinePDFReal, z]
  have L := tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall meas) bd int pt
  rw [integral_const_mul, ← arcsine_int] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact area hn h

private lemma prob_lim (x : (m : ℕ) → Fin (m + 1)) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (m + 1 : ℕ) * cycleProb (x m)) atTop (𝓝 cycleConstant) := by
  have L := (weakW (fun _ ↦ 1) continuous_const).comp (tendsto_add_atTop_nat 1)
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    mul_one] at L
  rw [show (fun m ↦ Real.sqrt (m + 1 : ℕ) * cycleProb (x m)) = (fun n : ℕ ↦ Real.sqrt n *
    sumW n (fun _ ↦ 1)) ∘ (fun a : ℕ ↦ a + 1) by funext m; simp only [comp_apply, cycleW]]
  exact L
open scoped Classical in
/-- **Arcsine law seen from a cyclic origin.** For a uniform endofunction $f$ of `Fin (m + 1)`,
conditional on `x m` being periodic for $f$, the basin fraction `basinSize f (x m) / (m + 1)`
converges against every continuous real test function to the standard arcsine law `arcsineMeasure`,
equivalently `betaMeasure (1/2) (1/2)`. The origin can vary with size.

Source: derived here by Stirling approximation to the size-biased basin law. -/
public theorem conditional_arcsine (x : (m : ℕ) → Fin (m + 1)) (h : ℝ → ℝ) (hc : Continuous h) :
    Tendsto (fun m ↦ coupled (fun f _ ↦ if x m ∈ periodicPts f then h ((basinSize f (x m) : ℝ) /
        (m + 1)) else 0) / cycleProb (x m)) atTop (𝓝 (∫ t, h t ∂arcsineMeasure)) := by
  have L := (weakW h hc).comp (tendsto_add_atTop_nat 1)
  have v := L.div (prob_lim x) (by unfold cycleConstant; positivity)
  rw [mul_div_cancel_left₀ _ (by unfold cycleConstant; positivity)] at v
  apply v.congr
  intro m
  rw [marked_law (x m) (fun k ↦ h ((k : ℝ) / (m + 1)))]
  change Real.sqrt (m + 1 : ℕ) * sumW (m + 1) (fun k ↦ h (r (m + 1) k)) / (Real.sqrt (m + 1 : ℕ) *
      cycleProb (x m)) = _
  rw [mul_div_mul_left _ _ (by positivity)]
  unfold sumW r weight
  push_cast
  rfl

/-- **Cyclicity, persistence and global stability.** For a uniform endofunction $f$ of `Fin n` with
$n=m+1$ and an independent uniform label $y$ replacing the image of the origin `x m`: the
probability `cycleProb (x m)` that the origin is periodic for $f$ is asymptotic to
$\sqrt{\pi/2}/\sqrt n$; the conditional probability `bothProb (x m) / cycleProb (x m)` that it is
still periodic after the replacement tends to $1/2$; and the probability `changeProb (x m)` that the
set of periodic points changes is asymptotic to $3\sqrt{\pi/2}/(2\sqrt n)$.

Source: derived here from the exact coupled identities and the normalized weights. The first limit
matches the expected number of cyclic vertices, about $\sqrt{\pi n/2}$, given in Frieze–Karoński,
authors' PDF dated 14 December 2026, [p. 486](https://www.math.cmu.edu/~af1p/Book.pdf#page=496). -/
public theorem stability_limits (x : (m : ℕ) → Fin (m + 1)) :
    Tendsto (fun m ↦ Real.sqrt (m + 1 : ℕ) * cycleProb (x m)) atTop (𝓝 (Real.sqrt (Real.pi / 2))) ∧
    Tendsto (fun m ↦ bothProb (x m) / cycleProb (x m)) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun m ↦ Real.sqrt (m + 1 : ℕ) * changeProb (x m)) atTop
      (𝓝 (3 * Real.sqrt (Real.pi / 2) / 2)) := by
  have L := prob_lim x
  have inf : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have inv := tendsto_const_nhds.div_atTop (a := (1 : ℝ)) (Real.tendsto_sqrt_atTop.comp inf)
  have H := (L.add inv).div_const 2
  rw [add_zero] at H
  have both : Tendsto (fun m ↦ Real.sqrt (m + 1 : ℕ) * bothProb (x m)) atTop (𝓝 (cycleConstant /
      2)) := by
    apply H.congr
    intro m
    have e := (coupled_identities (x m)).1
    have rt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (m + 1))
    have z : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      positivity
    let n : ℝ := (m + 1 : ℕ)
    change (Real.sqrt n * cycleProb (x m) + 1 / Real.sqrt n) / 2 = Real.sqrt n * bothProb (x m)
    change 2 * bothProb (x m) = cycleProb (x m) + 1 / n at e
    have id : 1 / Real.sqrt n = Real.sqrt n / n := by
      change Real.sqrt n ^ 2 = n at rt
      rw [← rt, Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp
    rw [id]
    linear_combination - (Real.sqrt n / 2) * e
  refine ⟨L, ?_, ?_⟩
  · have v := both.div L (by unfold cycleConstant; positivity)
    rw [show cycleConstant / 2 / cycleConstant = 1 / 2 by unfold cycleConstant; field_simp] at v
    apply v.congr
    intro m
    apply mul_div_mul_left
    positivity
  · have v := ((L.const_mul 2).sub both).sub (L.div_atTop inf)
    rw [sub_zero, show 2 * cycleConstant - cycleConstant / 2 = 3 * cycleConstant / 2 by ring] at v
    apply v.congr
    intro m
    rw [(coupled_identities (x m)).2]
    ring

end MathlibExt.Probability.RandomMappingOneEdgeCycleStability

end
