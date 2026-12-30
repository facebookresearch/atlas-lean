/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Leaves and cyclic vertices in a random mapping

In a uniform map of $n$ labels to themselves, a leaf is a label with no preimage.
Given a particular nonempty proper set $C$ of cyclic labels, the whole set of leaves
has the law of the labels outside $C$ missed by $n-|C|-1$ independent draws from all
$n$ labels. To see this, forbid some noncyclic labels as destinations. Restricting
to the remaining labels preserves the cyclic set; the removed sources have arbitrary
images among the remaining labels. Counting these extensions gives the inclusion
probabilities of the leaf set, which determine its law. The all-cyclic case is a
permutation and has no leaves.

Write $K$ for the number of cyclic labels and $L$ for the number of leaves. If
$k=k_n$ is eventually positive and $k/\sqrt n\to x$, conditioning on $K=k$ shifts the expected
leaf count away from its unconditional mean by $(1-x^2/2)/e$ in the limit. Its conditional
variance per label tends to $1/e-2/e^2$. Finally, $\operatorname{Cov}(L,K)/\sqrt n$ tends to
$-\sqrt{\pi/2}/(2e)$. A uniform fourth moment bound on the core count controls
the error when averaging the conditional expansion. No independence of leaf
indicators or joint central limit theorem is used.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025: §17.2 and Lemma 17.4, p. 369, for the uniform mapping model and the
prescribed-root forest count; Theorem 17.8, p. 373, for the marginal cyclic-count law; and §17.2 for
the core mean equivalent (not read; unverified). The conditional vacant-set identity, leaf moment
asymptotics and mixed limit are derived here.
-/

noncomputable section
open Finset Function Filter Topology Equiv MeasureTheory
namespace MathlibExt.Probability.RandomMappingLeavesAndCore
open scoped Classical in
/-- **Cyclic vertices.** A label belongs to this set exactly when some positive
iterate of the sampled endofunction returns to it.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def core {V} [Fintype V] (f : V → V) := univ.filter (· ∈ periodicPts f)

/-- **Leaves of the functional digraph.** These labels have no incoming edge;
a self-loop is an incoming edge.

Source: defined here for the mapping model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
@[expose] public def leaves {V} [Fintype V] [DecidableEq V] (f : V → V) := (univ.image f)ᶜ

private lemma inCore {V} [Fintype V] {f : V → V} {v} : v ∈ core f ↔ v ∈ periodicPts f := by
  classical
  simp [core]

private lemma inLeaves {V} [Fintype V] [DecidableEq V] {f : V → V} {v} :
    v ∈ leaves f ↔ ∀ x, f x ≠ v := by
  simp [leaves]

private lemma into_core {V} [Fintype V] (f : V → V) (x : V) : ∃ i : ℕ, f^[i] x ∈ core f := by
  have dup : ¬ Injective (fun i : ℕ ↦ f^[i] x) := fun h ↦ by
    have := Finite.of_injective _ h
    exact not_finite ℕ
  rw [Injective] at dup
  push Not at dup
  obtain ⟨i, j, e, ne⟩ := dup
  wlog lt : i < j generalizing i j
  · exact this j i e.symm (Ne.symm ne) (by omega)
  refine ⟨i, inCore.mpr (mk_mem_periodicPts (show 0 < j - i by omega) ?_)⟩
  change f^[j - i] (f^[i] x) = _
  rw [← iterate_add_apply, Nat.sub_add_cancel lt.le, e]

/-- **First entry of an orbit into a set.** For a set $R$ and a map $f$, the relation holds between
$x$ and $z$ when the orbit $x, f(x), f(f(x)), \ldots$ meets $R$ and $z$ is its first point in $R$:
either $x \in R$ and $z = x$, or $x \notin R$ and the relation holds between $f(x)$ and $z$. -/
public inductive FirstHit {V : Type*} (R : Finset V) (f : V → V) : V → V → Prop where
  | stop {v} : v ∈ R → FirstHit R f v v
  | step {v z} : v ∉ R → FirstHit R f (f v) z → FirstHit R f v z

private lemma terminal {V R f} {x z : V} (h : FirstHit R f x z) : z ∈ R := by
  induction h with
  | stop hx =>
    exact hx
  | step _ _ ih =>
    exact ih

private lemma unique_end {V R f} {x z w : V} (a : FirstHit R f x z) (b : FirstHit R f x w) :
    z = w := by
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

private lemma terminates {V} (R : Finset V) (f : V → V) (x : V) :
    (∃ i : ℕ, f^[i] x ∈ R) ↔ ∃ z, FirstHit R f x z := by
  classical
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

private abbrev All {V} (R : Finset V) (f : V → V) := ∀ x, ∃ z, FirstHit R f x z

/-- **Transport of first entries.** Let $e : V \to W$ satisfy $e(x) \in S \iff x \in R$ for every
$x$ and $e(f(x)) = g(e(x))$ for every $x \notin R$. If the $f$-orbit of $x$ first meets $R$ at $z$,
then the $g$-orbit of $e(x)$ first meets $S$ at $e(z)$. -/
public theorem FirstHit.map {V W} {R : Finset V} {S : Finset W} {f g} (e : V → W)
    (pres : ∀ x, e x ∈ S ↔ x ∈ R) (comm : ∀ x, x ∉ R → e (f x) = g (e x)) {x z}
    (path : FirstHit R f x z) : FirstHit S g (e x) (e z) := by
  induction path with
  | stop h =>
    exact .stop ((pres _).mpr h)
  | step h _ ih =>
    exact .step (mt (pres _).mp h) (comm _ h ▸ ih)

/-- **A first entry is reached by an iterate.** If the orbit $x, f(x), f(f(x)), \ldots$ first
meets $R$ at $z$, then $f^{k}(x) \in R$ for some natural number $k$. -/
public theorem FirstHit.exists_iterate_mem {V R f} {x z : V} (p : FirstHit R f x z) :
    ∃ k : ℕ, f^[k] x ∈ R := by
  induction p with
  | stop h =>
    exact ⟨0, h⟩
  | step _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩

private lemma change_targets {V} [DecidableEq V] (R : Finset V) (a : V) (fresh : a ∉ R) (f : V →
    V) : All R f ↔ All (insert a R) f ∧ ¬ FirstHit (insert a R) f (f a) a := by
  classical
  let S := insert a R
  have trunc {x z} (p : FirstHit R f x z) : ∃ w, FirstHit S f x w := by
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
    have hits (y : V) : ∃ k : ℕ, f^[k] y ∈ R := FirstHit.exists_iterate_mem (all y).choose_spec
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
    have decrease {v t} (w : FirstHit S f v t) : D t ≤ D v := by
      induction w with
      | stop =>
        rfl
      | step h _ ih =>
        exact ih.trans (drop _ (fun hy ↦ h (mem_insert_of_mem hy))).le
    exact (not_le_of_gt (drop a fresh)) (decrease loop)
  · rintro ⟨all, good⟩
    obtain ⟨t, pt⟩ := all (f a)
    have lift {x y} (p : FirstHit S f x y) (endOK : y ≠ a) : FirstHit R f x y := by
      induction p with
      | stop h =>
        exact .stop ((mem_insert.mp h).resolve_left endOK)
      | step h _ ih =>
        exact .step (fun hy ↦ h (mem_insert_of_mem hy)) (ih endOK)
    have fromA := FirstHit.step fresh (lift pt (fun eq ↦ good (eq ▸ pt)))
    have extend {x y} (q : FirstHit S f x y) : ∃ z, FirstHit R f x z := by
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
  have endp (f : V → V) (h : All S f) : FirstHit S f (f a) (dest f) := by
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
    have rm (f : V → V) {x z} (p : FirstHit S f x z) : FirstHit S (F f) (e x) (e z) :=
        FirstHit.map e pres (fun v hv ↦ by simp [F, pres, hv, e]) p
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

/-- **Rooted forests with a prescribed root set.** For a finite set $R$ of labels, the maps $g$ that
fix every point of $R$ and whose every orbit meets $R$, so that iterating $g$ from any label leads
to its root in $R$. -/
public abbrev RootedForest {V} (R : Finset V) :=
  {g : V → V // (∀ x ∈ R, g x = x) ∧ ∀ x, ∃ z, FirstHit R g x z}

private def freeze {V} [DecidableEq V] (R : Finset V) (f : V → V) :=
    fun x ↦ if x ∈ R then x else f x

private lemma modify {V} {R : Finset V} {f g : V → V} (eq : ∀ x, x ∉ R → f x = g x) :
    All R f → All R g := fun h x ↦ ⟨_, FirstHit.map id (fun _ ↦ Iff.rfl) eq (h x).choose_spec⟩

private def freezeEq {V} [DecidableEq V] (R : Finset V) :
    {f : V → V // All R f} ≃ RootedForest R × (R → V) where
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

/-- **Number of rooted forests with a prescribed root set.** On a nonempty finite set of $n$
labels, the number $N$ of rooted forests whose root set is a given set of $r$ labels satisfies
$N n = r\, n^{n-r}$. -/
public theorem card_rootedForest_mul_card {V} [Fintype V] (R : Finset V)
    (pos : 0 < Fintype.card V) :
    (Nat.card (RootedForest R) : ℝ) * (Fintype.card V : ℝ) =
      (R.card : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card V - R.card) := by
  classical
  have count : Nat.card {f : V → V // All R f} = counts R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [Nat.card_congr (freezeEq R), Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := R), Fintype.card_coe] at count
  have z := count_all R
  rw [← count] at z
  have e : ((Nat.card (RootedForest R) : ℝ) * (Fintype.card V : ℝ) ^ R.card) *
      (Fintype.card V : ℝ) =
      (R.card : ℝ) * (Fintype.card V : ℝ) ^ (Fintype.card V) := by
    exact_mod_cast z
  have pow : (Fintype.card V : ℝ) ^ (Fintype.card V) = (Fintype.card V : ℝ) ^
      (Fintype.card V - R.card) * (Fintype.card V : ℝ) ^ R.card := by
    rw [← pow_add, Nat.sub_add_cancel (card_le_univ R)]
  apply (mul_left_inj' (pow_ne_zero R.card (Nat.cast_ne_zero.mpr pos.ne') :
      (Fintype.card V : ℝ) ^ R.card ≠ 0)).mp
  rw [pow] at e
  linear_combination e


private abbrev Fiber {V} [Fintype V] (C : Finset V) := {f : V → V // core f = C}

private lemma invariant {V} [Fintype V] {C : Finset V} (f : Fiber C) :
    Set.BijOn f.val (C : Set V) C := by
  have h : (C : Set V) = periodicPts f.val := by
    ext x
    change x ∈ C ↔ _
    exact (Iff.of_eq (congrArg (fun S : Finset V ↦ x ∈ S) f.2.symm)).trans inCore
  rw [h]
  exact bijOn_periodicPts _

private def perm {V} [Fintype V] {C : Finset V} (f : Fiber C) : Equiv.Perm C :=
  Equiv.ofBijective (fun x ↦ ⟨f.val x, (invariant f).mapsTo x.2⟩) ⟨fun x y h ↦
    Subtype.ext ((invariant f).injOn x.2 y.2 (congrArg Subtype.val h)), fun y ↦ by
      obtain ⟨x, hx, e⟩ := (invariant f).surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩

private def join {V} [DecidableEq V] {C : Finset V} (g : RootedForest C) (p : Equiv.Perm C)
    (x : V) :=
    if h : x ∈ C then (p ⟨x, h⟩).val else g.val x

private lemma join_ok {V} [Fintype V] [DecidableEq V] {C : Finset V} (g : RootedForest C)
    (p : Equiv.Perm C) : core (join g p) = C := by
  let f := join g p
  have comm : Semiconj (Subtype.val : C → V) p f := fun x ↦ by simp [f, join, x.2]
  have all := modify (g := f) (fun x h ↦ by simp [f, join, h]) g.2.2
  have closed : Set.MapsTo f (C : Set V) C := fun x hx ↦ by
    change join g p x ∈ C
    rw [join, dite_eq_left (show x ∈ C from hx)]
    exact (p ⟨x, hx⟩).2
  ext x
  rw [inCore]
  constructor
  · intro cyc
    have cap := FirstHit.exists_iterate_mem (all x).choose_spec
    obtain ⟨j, hj⟩ := cap
    obtain ⟨d, dp, ret⟩ := mem_periodicPts.mp cyc
    have hit := (closed.iterate (j * d - j)) hj
    rw [← iterate_add_apply, Nat.sub_add_cancel (show j ≤ j * d by nlinarith)] at hit
    have eql := (ret.trans_dvd (show d∣j * d from dvd_mul_left ..))
    exact (show f^[j * d] x = x from eql) ▸ hit
  · intro hx
    let y : C := ⟨x, hx⟩
    exact comm.mapsTo_periodicPts (p.injective.mem_periodicPts (x := y))

private def coreEq {V} [Fintype V] [DecidableEq V] (C : Finset V) :
    Fiber C ≃ RootedForest C × Equiv.Perm C where
  toFun f := by
    have hits (x : V) : ∃ i, f.val^[i] x ∈ C := by
      obtain ⟨j, hj⟩ := into_core f.val x
      exact ⟨j, Eq.mp (congrArg (fun S : Finset V ↦ f.val^[j] x ∈ S) f.2) hj⟩
    exact (⟨freeze C f.val, fun x h ↦ by simp [freeze, h],
      modify (fun x h ↦ by simp [freeze, h]) (fun x ↦ (terminates C f.val x).mp (hits x))⟩,
      perm f)
  invFun z := ⟨join z.1 z.2, join_ok ..⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases h : x ∈ C <;> simp [perm, join, freeze, h]
    rfl
  right_inv := by
    rintro ⟨g, p⟩
    apply Prod.ext
    · apply Subtype.ext
      funext x
      by_cases h : x ∈ C <;> simp [freeze, join, h, g.2.1]
    · apply Equiv.ext
      intro x
      apply Subtype.ext
      change join g p x = (p x).val
      simp [join, x.2]

private lemma core_count {V} [Fintype V] (C : Finset V) (n0 : 0 < Fintype.card V) :
    (Nat.card (Fiber C) : ℝ) * Fintype.card V = C.card.factorial * (C.card : ℝ) *
    (Fintype.card V : ℝ) ^ (Fintype.card V - C.card) := by
  classical
  rw [Nat.card_congr (coreEq C), Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm C),
    Fintype.card_perm, Fintype.card_coe, Nat.cast_mul]
  linear_combination (C.card.factorial : ℝ) * card_rootedForest_mul_card C n0

private def onSet {V} [DecidableEq V] (C S : Finset V) := S.attach.filter (fun x ↦ x.val ∈ C)

private lemma card_on {V} [DecidableEq V] {C S : Finset V} (h : C ⊆ S) :
    (onSet C S).card = C.card := by
  apply card_bij (fun x _ ↦ x.val)
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro x _ y _ eq
    exact Subtype.ext eq
  · intro x hx
    exact ⟨⟨x, h hx⟩, mem_filter.mpr ⟨mem_attach .., hx⟩, rfl⟩

private lemma core_res {V} [Fintype V] (S : Finset V) (f : V → V) (inside : ∀ x,
    f x ∈ S) : let g (x : S) : S := ⟨f x, inside _⟩
    ∀ x : S, x ∈ core g ↔ x.val ∈ core f := by
  intro g x
  have sem : Semiconj (Subtype.val : S → V) g f := fun _ ↦ rfl
  rw [inCore, inCore]
  constructor
  · exact fun h ↦ sem.mapsTo_periodicPts h
  · rintro ⟨k, pos, per⟩
    apply mk_mem_periodicPts pos
    apply Subtype.ext
    exact (sem.iterate_right k x).trans per

private lemma sub_core {V} [Fintype V] {S : Finset V} (f : V → V) (inside : ∀ x,
    f x ∈ S) : core f ⊆ S := by
  intro x hx
  obtain ⟨y, rfl⟩ := periodicPts_subset_range (inCore.mp hx)
  exact inside _

private lemma restricted_iff {V} [Fintype V] [DecidableEq V] {C S : Finset V} (sub : C ⊆ S) (f : V →
    V) (inside : ∀ x, f x ∈ S) : core f = C ↔ core (fun x :
    S ↦ (⟨f x, inside _⟩ : S)) = onSet C S := by
  have res := core_res S f inside
  constructor
  · intro eq
    ext x
    rw [res, eq]
    simp [onSet]
  · intro eq
    ext x
    by_cases h : x ∈ S
    · have v := res ⟨x, h⟩
      rw [eq] at v
      simpa only [onSet, mem_filter, mem_attach, true_and] using v.symm
    · exact iff_of_false (fun v ↦ h (sub_core f inside v)) (fun v ↦ h (sub v))

private def splitEq {V} [Fintype V] [DecidableEq V] {C U : Finset V} (sub : C ⊆ Uᶜ) :
    {f : V → V // core f = C ∧ U ⊆ leaves f} ≃ Fiber (onSet C Uᶜ) × (U → ↥(Uᶜ)) := by
  let S := Uᶜ
  have keep (f : V → V) : U ⊆ leaves f ↔ ∀ x, f x ∈ S := by
    constructor
    · intro h x
      apply mem_compl.mpr
      intro ux
      exact inLeaves.mp (h ux) x rfl
    · intro h x ux
      exact inLeaves.mpr (fun y e ↦ mem_compl.mp (h y) (e.symm ▸ ux))
  let decode (z : Fiber (onSet C S) × (U → ↥S)) (x : V) := if h :
      x ∈ S then (z.1.val ⟨x, h⟩).val else (z.2 ⟨x, by simpa [S] using h⟩).val
  have cl (z) (x) : decode z x ∈ S := by
    unfold decode
    split_ifs <;> exact Subtype.property _
  have eq (z) : (fun x : S ↦ (⟨decode z x, cl z x⟩ : S)) = z.1.val := by
    funext x
    apply Subtype.ext
    simp [decode, x.2]
  let back (z) : {f : V → V // core f = C ∧ U ⊆ leaves f} :=
      ⟨decode z, (restricted_iff sub _ (cl z)).mpr (by rw [eq]; exact z.1.2), (keep _).mpr (cl z)⟩
  let front (m : {f : V → V // core f = C ∧ U ⊆ leaves f}) : Fiber (onSet C S) × (U → ↥S) :=
      (⟨_, (restricted_iff sub m.val ((keep _).mp m.2.2)).mp m.2.1⟩, fun x ↦ ⟨m.val x,
      (keep _).mp m.2.2 x⟩)
  refine ⟨front, back, ?_, ?_⟩
  · intro m
    apply Subtype.ext
    funext x
    change decode (front m) x = m.val x
    unfold decode
    split_ifs <;> rfl
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      exact eq z
    · funext x
      apply Subtype.ext
      change decode z x = (z.2 x).val
      simp [decode, S, x.2]

private def cnt {X : Type*} (P : X → Prop) := Nat.card {x // P x}

private lemma card_cnt {X} [Fintype X] (P : X → Prop) [DecidablePred P] :
    cnt P = (univ.filter P).card := by
  rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]
-- Count simultaneous constraints by dropping the forbidden targets, then attaching each
-- removed source to any remaining vertex. Multiplying through also covers an empty word.

private lemma forced {V} [Fintype V] [DecidableEq V] {C U : Finset V} (pos : 0 < C.card)
    (fit : C ⊆ Uᶜ) : (cnt (fun f : V → V ↦ core f = C ∧ U ⊆ leaves f) : ℝ) *
    (Fintype.card V - U.card : ℕ) = (C.card.factorial : ℝ) * C.card *
    ((Fintype.card V - U.card : ℕ) : ℝ) ^ (Fintype.card V - C.card) := by
  let S := Uᶜ
  have le := card_le_card fit
  rw [card_compl] at le
  have up := card_le_univ U
  have cl := card_on fit
  have sz : Fintype.card ↥S = Fintype.card V - U.card := by
    rw [Fintype.card_coe, card_compl]
  have z := core_count (onSet C S) (by omega)
  rw [sz, cl] at z
  rw [cnt, Nat.card_congr (splitEq fit), Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α :=
    ↥S), Nat.card_eq_fintype_card (α := ↥U), sz, Fintype.card_coe, Nat.cast_mul, Nat.cast_pow]
  rw [show Fintype.card V - C.card = (Fintype.card V - U.card - C.card) + U.card by omega, pow_add]
  linear_combination ((Fintype.card V - U.card : ℕ) : ℝ) ^ U.card * z

private def P {X : Type*} [Finite X] (A : X → Prop) : ℝ :=
  let := Fintype.ofFinite X
  (cnt A : ℝ) / Fintype.card X

private lemma P_eq {X : Type*} [Finite X] (A : X → Prop) : P A = (cnt A : ℝ) / Nat.card X := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]; rfl

private def given {V} [Fintype V] (C : Finset V) (A : (V → V) → Prop) : ℝ :=
    (cnt (fun f ↦ core f = C ∧ A f) : ℝ) / Nat.card (Fiber C)

private abbrev V := Fin

private def missing {n m} (C : Finset (V n)) (g : Fin m → V n) := Cᶜ \ univ.image g

private lemma all_leaves {V} [Fintype V] [DecidableEq V] (f : V → V) :
    Disjoint (core f) (leaves f) := by
  apply Finset.disjoint_left.mpr
  intro x cyc leaf
  obtain ⟨y, e⟩ := periodicPts_subset_range (inCore.mp cyc)
  exact inLeaves.mp leaf y e

private lemma nz_core {n} {C : Finset (V n)} (pos : 0 < C.card) : 0 < Nat.card (Fiber C) := by
  have le := (card_le_univ C).trans_eq (Fintype.card_fin n)
  have h := core_count C (show 0 < Fintype.card (V n) by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  by_contra! zero
  rw [Nat.le_zero.mp zero, Nat.cast_zero, zero_mul] at h
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have cp : (0 : ℝ) < C.card := Nat.cast_pos.mpr pos
  exact (ne_of_gt (by positivity)) h.symm

private lemma inclusion {n} (C U : Finset (V n)) (pos : 0 < C.card) (small : C.card < n) :
    given C (fun f ↦ U ⊆ leaves f) = if C ⊆ Uᶜ then (1 - (U.card : ℝ) /
    n) ^ (n - C.card - 1) else 0 := by
  classical
  by_cases fit : C ⊆ Uᶜ
  · rw [ite_eq_left fit, given]
    have z := forced pos fit
    have d := core_count C (show 0 < Fintype.card (V n) by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at z d
    have sub := card_le_card fit
    rw [card_compl, Fintype.card_fin] at sub
    have le := (card_le_univ U).trans_eq (Fintype.card_fin n)
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have cp : (0 : ℝ) < C.card := Nat.cast_pos.mpr pos
    have up : (U.card : ℝ) < n := by
      exact_mod_cast (show U.card < n by omega)
    rw [Nat.cast_sub le] at z
    rw [show n - C.card = n - C.card - 1 + 1 by omega, pow_succ] at z d
    rw [← mul_assoc] at z d
    have ze := mul_right_cancel₀ (sub_ne_zero.mpr up.ne') z
    have de := mul_right_cancel₀ np.ne' d
    rw [ze, de, show (1 : ℝ) - U.card / n = (n - U.card) / n by field_simp, div_pow]
    field_simp
  · rw [ite_eq_right fit, given, card_cnt, filter_false_of_mem]
    · simp
    · intro f _ h
      apply fit
      intro x hx
      exact mem_compl.mpr (fun u ↦ Finset.disjoint_left.mp (all_leaves f) (h.1.symm ▸ hx) (h.2 u))

private lemma balls {n m : ℕ} (C U : Finset (V n)) (np : 0 < n) :
    P (fun g : Fin m → V n ↦ U ⊆ missing C g) = if C ⊆ Uᶜ then (1 - (U.card : ℝ) /
    n) ^ m else 0 := by
  classical
  have compat : C ⊆ Uᶜ ↔ U ⊆ Cᶜ := by
    constructor <;> intro sub x hx <;> exact mem_compl.mpr (fun h ↦ mem_compl.mp (sub h) hx)
  by_cases fit : C ⊆ Uᶜ
  · rw [ite_eq_left fit]
    let A := {g : Fin m → V n // U ⊆ missing C g}
    let e : A ≃ (Fin m → ↥(Uᶜ)) := {
      toFun g i := ⟨g.val i, mem_compl.mpr (fun h ↦
        (mem_sdiff.mp (g.2 h)).2 (mem_image.mpr ⟨i, mem_univ _, rfl⟩))⟩
      invFun z := ⟨fun i ↦ (z i).val, fun x hx ↦ mem_sdiff.mpr ⟨compat.mp fit hx, by
        intro h
        obtain ⟨i, _, e⟩ := mem_image.mp h
        exact mem_compl.mp (z i).2 (e.symm ▸ hx)⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    rw [P_eq]
    unfold cnt
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := ↥(Uᶜ)),
      Fintype.card_coe, card_compl, Fintype.card_fin, Nat.card_fin]
    push_cast [Nat.cast_sub ((card_le_univ U).trans_eq (Fintype.card_fin n))]
    simp only [V, Nat.card_fin]
    rw [← div_pow]
    congr 1
    field_simp
  · rw [ite_eq_right fit, P_eq, card_cnt, filter_false_of_mem]
    · simp
    · intro g _ h
      exact fit (compat.mpr (h.trans sdiff_subset))

private lemma splitProb {X Y : Type*} [Finite X] [Fintype Y] (F : X → Y) (Q : Y →
    Prop) [DecidablePred Q] : P (fun x ↦ Q (F x)) = ∑ y ∈ univ.filter Q, P (fun x ↦ F x = y) := by
  classical
  let := Fintype.ofFinite X
  simp_rw [P_eq, card_cnt]
  rw [← sum_div, ← Nat.cast_sum]
  erw [sum_card_fiberwise_eq_card_filter (s := univ) (t := univ.filter Q) (g := F)]
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro x _
  simp

private lemma given_eq {n} (C : Finset (V n)) (Q : (V n → V n) → Prop) :
    given C Q = P (fun f : Fiber C ↦ Q f.val) := by
  rw [P_eq]
  unfold given
  congr 1
  apply congrArg (Nat.cast (R := ℝ))
  exact Nat.card_congr ⟨fun f ↦ ⟨⟨f.1, f.2.1⟩, f.2.2⟩, fun f ↦ ⟨f.1.1, f.1.2, f.2⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
-- Descending inclusion inversion: a strict superset has smaller complement.

private lemma inv_atoms {X Z : Type*} [Finite X] [Finite Z] {n} (F : X → Finset (V n)) (G : Z →
    Finset (V n)) (incl : ∀ U, P (fun x ↦ U ⊆ F x) = P (fun z ↦ U ⊆ G z)) (T :
    Finset (V n)) : P (fun x ↦ F x = T) = P (fun z ↦ G z = T) := by
  classical
  generalize eq : n - T.card = k
  induction k using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    have z := incl T
    rw [splitProb F (fun s ↦ T ⊆ s), splitProb G (fun s ↦ T ⊆ s)] at z
    let S := univ.filter (fun s : Finset (V n) ↦ T ⊆ s)
    have mem : T ∈ S := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
    rw [← add_sum_erase S _ mem, ← add_sum_erase S _ mem] at z
    have same (a) (ha : a ∈ S.erase T) : P (fun x ↦ F x = a) = P (fun z ↦ G z = a) := by
      obtain ⟨ne, h⟩ := mem_erase.mp ha
      have lt := card_lt_card (ssubset_of_subset_of_ne (mem_filter.mp h).2 (Ne.symm ne))
      have le := (card_le_univ a).trans_eq (Fintype.card_fin n)
      exact ih _ (by omega) a rfl
    rw [sum_congr rfl same] at z
    exact add_right_cancel z

private lemma law {n} {C : Finset (V n)} (pos : 0 < C.card) (small : C.card < n) (Q : Finset (V n) →
    Prop) : given C (fun f ↦ Q (leaves f)) = P (fun g :
    Fin (n - C.card - 1) → V n ↦ Q (missing C g)) := by
  classical
  rw [given_eq, splitProb (fun f : Fiber C ↦ leaves f.val) Q, splitProb (missing C) Q]
  apply sum_congr rfl
  intro T _
  apply inv_atoms
  intro U
  rw [← given_eq C (fun f ↦ U ⊆ leaves f), inclusion C U pos small, balls C U (by omega)]

private def avg {X : Type*} [Fintype X] (F : X → ℝ) := (∑ x, F x) / Fintype.card X

private lemma indicator {X} [Fintype X] (A : X → Prop) [DecidablePred A] :
    avg (fun x ↦ if A x then 1 else 0) = P A := by
  rw [avg, P_eq, card_cnt, card_filter, Nat.card_eq_fintype_card]
  push_cast
  rfl

private lemma avg_sum {X J} [Fintype X] (s : Finset J) (F : J → X → ℝ) :
    avg (fun x ↦ ∑ j ∈ s, F j x) = ∑ j ∈ s, avg (F j) := by
  unfold avg
  rw [sum_comm, sum_div]

private lemma choose_moment {n} {C : Finset (V n)} (pos : 0 < C.card) (lt : C.card < n) (j) :
    avg (fun f : Fiber C ↦ ((leaves f.val).card.choose j : ℝ)) = ((n - C.card).choose j : ℝ) *
    (1 - (j : ℝ) / n) ^ (n - C.card - 1) := by
  classical
  let T := Cᶜ.powersetCard j
  have row (f : Fiber C) : ((leaves f.val).card.choose j : ℝ) = ∑ U ∈ T,
      if U ⊆ leaves f.val then 1 else 0 := by
    have sub : leaves f.val ⊆ Cᶜ := fun x h ↦ mem_compl.mpr (fun g ↦
        Finset.disjoint_left.mp (all_leaves f.val) (f.2.symm ▸ g) h)
    have eq : T.filter (fun U ↦ U ⊆ leaves f.val) = (leaves f.val).powersetCard j := by
      ext U
      rw [mem_filter, mem_powersetCard, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, sz⟩, u⟩
        exact ⟨u, sz⟩
      · rintro ⟨u, sz⟩
        exact ⟨⟨u.trans sub, sz⟩, u⟩
    rw [← sum_filter, sum_const, eq, nsmul_eq_mul, mul_one, card_powersetCard]
  simp_rw [row]
  rw [avg_sum]
  have col (U) (h : U ∈ T) : avg (fun f : Fiber C ↦ if U ⊆ leaves f.val then 1 else 0) =
      (1 - (j : ℝ) / n) ^ (n - C.card - 1) := by
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp h
    rw [indicator, ← given_eq C (fun f ↦ U ⊆ leaves f), inclusion C U pos lt,
      ite_eq_left (show C ⊆ Uᶜ from fun x hx ↦ mem_compl.mpr (fun u ↦ mem_compl.mp (sub u) hx)), sz]
  rw [sum_congr rfl col, sum_const, nsmul_eq_mul, card_powersetCard, card_compl, Fintype.card_fin]

private def q (n : ℕ) := 1 - 1 / (n : ℝ)

private def mu (n k : ℕ) : ℝ := (n - k : ℕ) * q n ^ (n - k - 1)

private def v (n k : ℕ) : ℝ := (n - k : ℕ) * (n - k - 1 : ℕ) * (1 - 2 / (n : ℝ)) ^ (n - k - 1) +
    mu n k - (mu n k) ^ 2

private lemma meanC {n} (C : Finset (V n)) (pos : 0 < C.card) :
    avg (fun f : Fiber C ↦ ((leaves f.val).card : ℝ)) = mu n C.card := by
  have le := (card_le_univ C).trans_eq (Fintype.card_fin n)
  rcases lt_or_eq_of_le le with lt | eq
  · simpa [mu, q] using choose_moment pos lt 1
  · have all : C = univ := eq_univ_of_card C (by simpa using eq)
    have empty (f : Fiber C) : leaves f.val = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun x h ↦ Finset.disjoint_left.mp (all_leaves f.val)
        (by rw [f.2, all]; exact mem_univ x) h)
    simp [avg, empty, mu, eq]

private lemma avg_add {X} [Fintype X] (F G : X → ℝ) : avg (fun x ↦ F x + G x) = avg F + avg G := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_mul {X} [Fintype X] (b : ℝ) (F : X → ℝ) : avg (fun x ↦ b * F x) = b * avg F := by
  rw [avg, ← mul_sum, mul_div_assoc]
  rfl

private lemma avg_const {X} [Fintype X] (ne : 0 < Nat.card X) (b : ℝ) :
    avg (fun _ : X ↦ b) = b := by
  rw [Nat.card_eq_fintype_card] at ne
  simp [avg, ne.ne']

private lemma varC {n} (C : Finset (V n)) (pos : 0 < C.card) (lt : C.card < n) :
    avg (fun f : Fiber C ↦ (((leaves f.val).card : ℝ) - mu n C.card) ^ 2) = v n C.card := by
  classical
  let M := mu n C.card
  let X (f : Fiber C) := ((leaves f.val).card : ℝ)
  have row (f : Fiber C) : (X f - M) ^ 2 = 2 * ((leaves f.val).card.choose 2 : ℝ) + (1 - 2 * M) *
      X f + M ^ 2 := by
    rw [Nat.cast_choose_two]
    dsimp [X]
    ring
  change avg (fun f ↦ (X f - M) ^ 2) = _
  simp_rw [row]
  rw [avg_add, avg_add, avg_mul, avg_mul, avg_const (nz_core pos), choose_moment pos lt 2,
    show avg X = M from meanC C pos, Nat.cast_choose_two]
  unfold M v
  rw [Nat.cast_sub (show 1 ≤ n - C.card by omega), Nat.cast_one]
  ring

private def D (n k : ℕ) : ℝ := (n.descFactorial k : ℝ) / (n : ℝ) ^ k

private lemma D0 (n) : D n 0 = 1 := by
  simp [D]

private lemma Dpos (n k) : 0 ≤ D n k := by
  unfold D
  positivity

private lemma Dsucc (n : ℕ) (k) : D n (k + 1) = D n k * (n - k : ℕ) / n := by
  unfold D
  rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  ring

private lemma Dhi {n k} (h : n < k) : D n k = 0 := by
  rw [D, (Nat.descFactorial_eq_zero_iff_lt.mpr h)]
  simp

private lemma mass_size {n} (hn : 0 < n) {k} (le : k ≤ n) :
    P (fun f : V n → V n ↦ (core f).card = k) = (k : ℝ) / n * D n k := by
  classical
  rw [splitProb core (fun C ↦ C.card = k)]
  let T := (univ : Finset (V n)).powersetCard k
  have eq : (univ.filter (fun C : Finset (V n) ↦ C.card = k)) = T := by
    ext
    simp [T]
  rw [eq]
  have each (C) (h : C ∈ T) : P (fun f : V n → V n ↦ core f = C) = (k.factorial : ℝ) * k /
      ((n : ℝ) ^ (k + 1)) := by
    have sz := (mem_powersetCard.mp h).2
    have e := core_count C (show 0 < Fintype.card (V n) by simpa)
    rw [sz, Fintype.card_fin] at e
    rw [P_eq]
    unfold cnt
    rw [Nat.card_fun]
    simp only [V, Nat.card_fin, Nat.cast_pow]
    have l : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show (n : ℝ) ^ n = (n : ℝ) ^ (n - k) * n ^ k by rw [← pow_add, Nat.sub_add_cancel le],
      pow_succ]
    change (Nat.card (Fiber C) : ℝ) / _ = _
    field_simp
    linear_combination e
  rw [sum_congr rfl each, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
    D, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, pow_succ]
  ring

private lemma sum_group {X Y} [Fintype X] [Fintype Y] (F : X → Y) (g : Y → ℝ) :
    avg (fun x ↦ g (F x)) = ∑ y, g y * P (fun x ↦ F x = y) := by
  classical
  simp only [avg, P_eq, card_cnt, Nat.card_eq_fintype_card]
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  congr 1
  rw [← sum_fiberwise univ F]
  apply sum_congr rfl
  intro y _
  rw [sum_congr rfl (g := fun _ ↦ g y) (fun x hx ↦ congrArg g (mem_filter.mp hx).2), sum_const,
    nsmul_eq_mul]
  ring

private lemma avg_core {n} (hn : 0 < n) (g : ℕ → ℝ) :
    avg (fun f : V n → V n ↦ g (core f).card) = ∑ k ∈ range (n + 1), g k * ((k : ℝ) / n *
    D n k) := by
  let Y (f : V n → V n) : Fin (n + 1) :=
      ⟨(core f).card, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  have e := sum_group Y (fun y ↦ g y.val)
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g k * ((k : ℝ) / n * D n k))]
  apply e.trans
  apply sum_congr rfl
  intro y _
  rw [← mass_size hn (Nat.le_of_lt_succ y.isLt)]
  congr 1
  apply congrArg P
  funext f
  exact propext Fin.ext_iff

private def L {n} (f : V n → V n) := ((leaves f).card : ℝ)

private def kcore {n} (f : V n → V n) := ((core f).card : ℝ)

private def EK (n : ℕ) := avg (kcore (n := n))

private def EL (n : ℕ) := avg (L (n := n))

private def cov (n : ℕ) := avg (fun f : V n → V n ↦ L f * kcore f) - EL n * EK n

private lemma meanL {n} (hn : 0 < n) : EL n = n * (q n) ^ n := by
  classical
  have e (f : V n → V n) : L f = ∑ x, if x ∈ leaves f then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp [L]
  unfold EL
  rw [show (L (n := n)) = fun f ↦ _ from funext e]
  rw [avg_sum]
  have row (x : V n) (_ : x ∈ univ) : avg (fun f : V n → V n ↦ if x ∈ leaves f then 1 else 0) =
      q n ^ n := by
    rw [indicator]
    have z := balls (m := n) (∅:Finset (V n)) {x} hn
    simpa [missing, leaves, sdiff_eq, q] using z
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

private lemma Fsum {n} {C : Finset (V n)} (F : (V n → V n) → ℝ) :
    (∑ f ∈ univ.filter (fun f : V n → V n ↦ core f = C), F f) = (∑ f : Fiber C, F f.val) := by
  classical
  exact (Finset.sum_subtype (p := fun f : V n → V n ↦ core f = C) (univ.filter _) (by simp) F)

private lemma leaf_mix {n} (hn : 0 < n) (g : ℕ → ℝ) :
    avg (fun f : V n → V n ↦ L f * g (core f).card) = avg (fun f : V n → V n ↦ mu n (core f).card *
    g (core f).card) := by
  classical
  unfold avg
  congr 1
  rw [← sum_fiberwise univ core, ← sum_fiberwise univ core (fun f : V n → V n ↦ mu n (core f).card *
    g (core f).card)]
  apply sum_congr rfl
  intro C _
  rw [Fsum, Fsum]
  have fix (f : Fiber C) := congrArg Finset.card f.2
  simp_rw [fix]
  rw [← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  by_cases pos : 0 < C.card
  · have eq := meanC C pos
    unfold avg at eq
    rw [div_eq_iff (by rw [← Nat.card_eq_fintype_card]; exact
      (Nat.cast_pos.mpr (nz_core pos)).ne')] at eq
    change (∑ f : Fiber C, ((leaves f.val).card : ℝ)) * _ = _
    rw [eq]
    ring
  · have empty : IsEmpty (Fiber C) := ⟨fun f ↦ by
      obtain ⟨i, h⟩ := into_core f.val ⟨0, hn⟩
      have e : (core f.val).card = C.card := fix f
      have z := card_pos.mpr ⟨_, h⟩
      omega⟩
    simp

private def U (n : ℕ) := ∑ i ∈ range n, D n (i + 1)

private lemma mass_diff {n : ℕ} (hn : 0 < n) {i : ℕ} (le : i ≤ n) :
    (i : ℝ) / n * D n i = D n i - D n (i + 1) := by
  rw [Dsucc n, Nat.cast_sub le]
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

private lemma tail_avg {n} (hn : 0 < n) (g : ℕ → ℝ) (zero : g 0 = 0) :
    avg (fun f : V n → V n ↦ g (core f).card) = ∑ i ∈ range n, (g (i + 1) - g i) * D n (i + 1) := by
  rw [avg_core hn]
  have row (i) (hi : i ∈ range (n + 1)) :
      g i * ((i : ℝ) / n * D n i) = g i * D n i - g i * D n (i + 1) := by
    rw [mass_diff hn (Nat.le_of_lt_succ (mem_range.mp hi)), mul_sub]
  rw [sum_congr rfl row, sum_sub_distrib, sum_range_succ' (f := fun i ↦ g i * D n i),
    sum_range_succ (f := fun i ↦ g i * D n (i + 1)), Dhi (Nat.lt_succ_self n), zero, mul_zero,
    zero_mul, add_zero, add_zero, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

private lemma EK_eq {n} (hn : 0 < n) : EK n = U n := by
  have z := tail_avg hn (fun i ↦ (i : ℝ)) (by norm_num)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul] at z
  exact z

private lemma moment_K {n} (hn : 0 < n) (g : ℕ → ℝ) :
    avg (fun f : V n → V n ↦ kcore f * g (core f).card) = (∑ i ∈ range n, ((i + 1 : ℝ) ^ 2 * g (i +
    1)) * D n (i + 1)) / (n : ℝ) := by
  unfold kcore
  rw [avg_core hn (fun k ↦ (k : ℝ) * g k), sum_range_succ', sum_div]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  apply sum_congr rfl
  intro i _
  ring

private lemma telescope {n} (hn : 0 < n) (g : ℕ → ℝ) (z : g 0 = 0) :
    (∑ i ∈ range n, g (i + 1) * (i + 1 : ℝ) * D n (i + 1)) = (n : ℝ) * ∑ i ∈ range n, (g (i +
    1) - g i) * D n (i + 1) := by
  have e := tail_avg hn g z
  rw [avg_core hn, sum_range_succ'] at e
  simp only [z, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at e
  rw [← e, mul_sum]
  apply sum_congr rfl
  intro i _
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

private lemma firstK {n} (hn : 0 < n) : (∑ i ∈ range n, (i + 1 : ℝ) * D n (i + 1)) = n := by
  have all (f : V n → V n) : (core f).card ≠ 0 := by
    obtain ⟨i, h⟩ := into_core f ⟨0, hn⟩
    exact (card_pos.mpr ⟨_, h⟩).ne'
  have total : avg (fun f : V n → V n ↦ if (core f).card = 0 then (0 : ℝ) else 1) = 1 := by
    simp only [all, ite_false]
    apply avg_const
    have : Nonempty (V n → V n) := ⟨id⟩
    exact Nat.card_pos
  rw [avg_core hn (fun j ↦ if j = 0 then 0 else 1), sum_range_succ'] at total
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, Nat.cast_zero, zero_mul, one_mul, add_zero,
    Nat.cast_add, Nat.cast_one] at total
  calc
    _ = (n : ℝ) * ∑ x ∈ range n, (x + 1 : ℝ) / n * D n (x + 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp
    _ = _ := by
      rw [total, mul_one]

private lemma secondK {n} (hn : 0 < n) :
    (∑ i ∈ range n, (i + 1 : ℝ) ^ 2 * D n (i + 1)) = n * U n := by
  have h := telescope hn (fun j ↦ (j : ℝ)) (by simp)
  simpa [U, pow_two] using h

private lemma thirdK {n} (hn : 0 < n) :
    (∑ i ∈ range n, (i + 1 : ℝ) ^ 3 * D n (i + 1)) = n * (2 * n - U n) := by
  have h := telescope hn (fun j ↦ (j : ℝ) ^ 2) (by norm_num)
  push_cast at h
  have d (i : ℕ) : ((i : ℝ) + 1) ^ 2 - i ^ 2 = 2 * (i + 1) - 1 := by
    ring
  simp_rw [d, sub_mul, one_mul, mul_assoc] at h
  rw [sum_sub_distrib, ← mul_sum, firstK hn] at h
  simpa [pow_succ, U, mul_assoc] using h

private lemma Dprod (n k : ℕ) : D n k = ∏ i ∈ range k, ((n - i : ℕ) : ℝ) / n := by
  by_cases np : 0 < n
  · induction k with
    | zero =>
      simp [D0]
    | succ k ih =>
      rw [Dsucc n, ih, prod_range_succ, mul_div_assoc]
  · obtain rfl : n = 0 := by
      omega
    cases k with
    | zero =>
      simp [D0]
    | succ k =>
      simp [D]

private lemma tri (k : ℕ) : (∑ i ∈ range k, (i : ℝ)) = k * (k - 1) / 2 := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma upperD {n} (np : 0 < n) {k} (le : k ≤ n) :
    D n k ≤ Real.exp (-(k : ℝ) * (k - 1) / (2 * n)) := by
  rw [Dprod]
  have row (i) (h : i ∈ range k) : ((n - i : ℕ) : ℝ) / n ≤ Real.exp (-(i : ℝ) / n) := by
    have l := mem_range.mp h
    rw [Nat.cast_sub (by omega : i ≤ n)]
    have p : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
    have e : ((n : ℝ) - i) / n = -(i : ℝ) / n + 1 := by
      field_simp
      ring
    rw [e]
    exact Real.add_one_le_exp _
  apply (prod_le_prod₀ (fun _ _ ↦ by positivity) row).trans_eq
  rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, tri]
  congr 1
  ring

private lemma logD {n k : ℕ} (small : k < n) :
    -(k : ℝ) * (k - 1) / (2 * ((n : ℝ) - k)) ≤ Real.log (D n k) ∧ Real.log (D n k) ≤ -(k : ℝ) *
    (k - 1) / (2 * n) := by
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have kp : (k : ℝ) < n := Nat.cast_lt.mpr small
  have row (i) (h : i ∈ range k) : -(i : ℝ) / (n - k : ℝ) ≤ Real.log (((n - i : ℕ) : ℝ) / n) ∧
      Real.log (((n - i : ℕ) : ℝ) / n) ≤ -(i : ℝ) / n := by
    have l := mem_range.mp h
    have lp : (i : ℝ) < k := Nat.cast_lt.mpr l
    rw [Nat.cast_sub (by omega : i ≤ n)]
    have pos : 0 < (n : ℝ) - i := by
      linarith
    have v := Real.one_sub_inv_le_log_of_pos (div_pos pos np)
    have w := Real.log_le_sub_one_of_pos (div_pos pos np)
    constructor
    · apply le_trans _ v
      rw [inv_div, one_sub_div pos.ne', div_le_div_iff₀ (by linarith) pos]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr lp.le)]
    · apply w.trans
      rw [div_sub_one np.ne']
      apply le_of_eq
      ring
  have nz (i) (h : i ∈ range k) : ((n - i : ℕ) : ℝ) / n ≠ 0 := by
    have l := mem_range.mp h
    apply ne_of_gt
    apply div_pos _ np
    exact_mod_cast (show 0 < n - i by omega)
  rw [Dprod, Real.log_prod nz]
  have a := sum_le_sum (fun i h ↦ (row i h).1)
  have b := sum_le_sum (fun i h ↦ (row i h).2)
  rw [← sum_div, sum_neg_distrib, tri] at a b
  have e (f : ℝ) : -((k : ℝ) * (k - 1) / 2) / f = -(k : ℝ) * (k - 1) / (2 * f) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [e] at a b
  exact ⟨a, b⟩

private def scale (n : ℕ) := Real.sqrt n

private lemma scale_inf : Tendsto scale atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)

private lemma ratio0 {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 0) := by
  have e := h.mul (tendsto_inv_atTop_zero.comp scale_inf)
  rw [mul_zero] at e
  apply e.congr
  intro n
  change _ / scale n * (scale n)⁻¹ = _
  rw [← scale_sq n]
  ring

private lemma ratio2 {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) * (k n - 1 : ℝ) / n) atTop (𝓝 (x ^ 2)) := by
  have a := h.sub (tendsto_inv_atTop_zero.comp scale_inf)
  rw [sub_zero] at a
  have e := h.mul a
  rw [← sq] at e
  apply e.congr
  intro n
  change _ / scale n * (_ / scale n - (scale n)⁻¹) = _
  rw [← scale_sq n]
  ring

private lemma little {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, k n < n := by
  filter_upwards [(tendsto_order.mp (ratio0 h)).2 1 zero_lt_one, eventually_ge_atTop 1] with n a hn
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_one np] at a
  exact_mod_cast a

private lemma Dlim {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ D n (k n)) atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
  have v := (ratio2 h).neg.div_const 2
  have d := (tendsto_const_nhds (x := (1 : ℝ))).sub (ratio0 h)
  have lo := v.div d (by norm_num)
  norm_num only [sub_zero, div_one] at lo
  have logLim : Tendsto (fun n ↦ Real.log (D n (k n))) atTop (𝓝 (-x ^ 2 / 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo v _ _ <;>
        filter_upwards [little h] with n l <;> have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    · apply le_trans _ (logD l).1
      apply le_of_eq
      change (-(_ / (n : ℝ)) / 2) / (1 - (k n : ℝ) / n) = _
      rw [show (1 : ℝ) - (k n : ℝ) / n = (n - k n) / n by field_simp]
      field_simp
    · apply (logD l).2.trans
      apply le_of_eq
      ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp logLim).congr'
  filter_upwards [little h] with n l
  apply Real.exp_log
  unfold D
  exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr l.le)) (pow_pos (Nat.cast_pos.mpr
      (by omega)) _)

/-- **Grid index.** For real numbers $s$ and $x$, the natural number $\lfloor s x \rfloor$, taken to
be $0$ when $s x < 0$. When $s > 0$ and $x \ge 0$, it is the index $j$ of the cell
$[j/s, (j+1)/s)$ containing $x$. -/
@[expose] public def gridIndex (s x : ℝ) := ⌊s * x⌋₊

/-- **Integral of a step function on a grid.** Let $s > 0$ and let $f$ be a real sequence with
$f(j) = 0$ for all $j \ge M$. Then
$\int_0^\infty f(\lfloor s y \rfloor)\,dy = \frac{1}{s} \sum_{j < M} f(j)$. -/
public theorem integral_gridIndex (s : ℝ) (pos : 0 < s) (M : ℕ) (f : ℕ → ℝ)
    (cut : ∀ j, M ≤ j → f j = 0) :
    (∫ y in Set.Ici (0 : ℝ), f (gridIndex s y)) = (∑ j ∈ range M, f j) / s := by
  let I (j : ℕ) := Set.Ico ((j : ℝ) / s) ((j + 1 : ℝ) / s)
  let F (j : ℕ) := (I j).indicator (fun _ : ℝ ↦ f j)
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have char (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : y ∈ I j ↔ gridIndex s y = j := by
    rw [gridIndex, Nat.floor_eq_iff (mul_nonneg pos.le hy)]
    dsimp [I]
    rw [Set.mem_Ico, div_le_iff₀ pos, lt_div_iff₀ pos, mul_comm s y]
  have eq : (fun y : ℝ ↦ f (gridIndex s y)) =ᵐ[μ] (fun y ↦ ∑ j ∈ range M, F j y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with y hy
    have row (j : ℕ) : F j y = if j = gridIndex s y then f j else 0 := by
      simp [F, Set.indicator_apply, char y hy, eq_comm]
    simp_rw [row]
    by_cases h : gridIndex s y < M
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


private lemma gridlim (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n ↦ ((gridIndex (scale n) x + 1 : ℕ) : ℝ) / scale n) atTop (𝓝 x) := by
  have up := (tendsto_const_nhds (x := x)).add (tendsto_const_nhds.div_atTop (a :=
      (1 : ℝ)) scale_inf)
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up _ _ <;>
      filter_upwards [scale_inf.eventually_gt_atTop 0] with n hn
  · rw [le_div_iff₀ hn]
    push_cast
    exact (mul_comm x (scale n)) ▸ (Nat.lt_floor_add_one (scale n * x)).le
  · change _ ≤ x + 1 / scale n
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    push_cast
    apply add_le_add_left
    simpa only [gridIndex, mul_comm x (scale n)] using Nat.floor_le (mul_nonneg hn.le hx)

private def curve (n : ℕ) (x : ℝ) := D n (gridIndex (scale n) x + 1)

private lemma rayleigh_mean : Tendsto (fun n : ℕ ↦ U n / scale n) atTop (𝓝 (Real.sqrt (Real.pi /
    2))) := by
  let μ := volume.restrict (Set.Ici (0 : ℝ))
  have area (n : ℕ) (hn : 1 ≤ n) : (∫ x, curve n x ∂μ) = U n / scale n :=
      integral_gridIndex (scale n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) n (fun i ↦ D n (i +
      1)) (fun i hi ↦ Dhi (by omega))
  let g (x : ℝ) := Real.exp 1 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)
  have bd : Integrable g μ := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 /
      4)).const_mul (Real.exp 1)).integrableOn
  have dom : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖curve n x‖≤g x := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    let j := gridIndex (scale n) x
    have j0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have sp : (0 : ℝ) < scale n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    change ‖D n (j + 1)‖≤_
    rw [Real.norm_eq_abs, abs_of_nonneg (Dpos ..)]
    by_cases l : j + 1 ≤ n
    · apply (upperD hn l).trans
      dsimp [g]
      rw [← Real.exp_add]
      apply Real.exp_monotone
      push_cast
      have hi : scale n * x < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have sq := (sq_le_sq₀ (mul_nonneg sp.le hx) (by positivity)).mpr hi.le
      rw [mul_pow, scale_sq] at sq
      rw [div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
      have np : 1 ≤ (n : ℝ) := by
        exact_mod_cast hn
      nlinarith only [sq, np, sq_nonneg (j : ℝ)]
    · rw [Dhi (by omega)]
      positivity
  have meas (n : ℕ) : AEStronglyMeasurable (curve n) μ :=
      ((measurable_of_countable (fun j : ℕ ↦ D n (j +
      1))).comp (Nat.measurable_floor.comp
      (measurable_const.mul measurable_id))).aestronglyMeasurable
  have aeLim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ curve n x) atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    exact Dlim (gridlim x hx)
  have lim := tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall meas) dom bd aeLim
  have val : (∫ x, Real.exp (-x ^ 2 / 2) ∂μ) = Real.sqrt (Real.pi / 2) := by
    change (∫ x in Set.Ici (0 : ℝ), Real.exp (-x ^ 2 / 2)) = _
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simp_rw [show ∀ x : ℝ, -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by intro x; ring]
    rw [integral_gaussian_Ioi, show (2 : ℝ) = Real.sqrt 4 by norm_num,
      ← Real.sqrt_div (div_nonneg Real.pi_pos.le (by norm_num))]
    congr 1
    norm_num
    ring
  rw [val] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact area _ hn

private def b (n : ℕ) : ℝ := (n : ℝ) / (n - 1)

private def E0 (n : ℕ) : ℝ := q n ^ n

private lemma qpos {n : ℕ} (hn : 2 ≤ n) : 0 < q n := by
  unfold q
  have np : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr np)

private lemma qb {n : ℕ} (hn : 2 ≤ n) : q n * b n = 1 := by
  unfold q b
  have np : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  have ne : (n : ℝ) - 1 ≠ 0 := by
    linarith
  field_simp

private lemma b1 {n : ℕ} (hn : 2 ≤ n) : b n = 1 + 1 / ((n : ℝ) - 1) := by
  unfold b
  have np : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  ring

private lemma bge {n : ℕ} (hn : 2 ≤ n) : 1 ≤ b n := by
  rw [b1 hn]
  have np : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) - 1) by positivity]

private def W (n k : ℕ) := ∑ i ∈ range k, (i : ℝ) * b n ^ i

private lemma subtract {n k : ℕ} (hn : 2 ≤ n) (le : k ≤ n) :
    ((n : ℝ) - k) * b n ^ k = (n : ℝ) - W n k / (n - 1 : ℝ) := by
  induction k with
  | zero =>
    simp [W]
  | succ k ih =>
    have e := ih (by omega)
    have np : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n by omega)
    have d : (n : ℝ) - 1 ≠ 0 := by
      linarith
    rw [W, sum_range_succ, pow_succ]
    push_cast
    rw [show ((n : ℝ) - ((k : ℝ) + 1)) * (b n ^ k * b n) = ((n : ℝ) - k) * b n ^ k - k * b n ^ k /
      (n - 1) by rw [b]; field_simp; ring, e, W]
    ring
-- Discrete summation of the increments of (n-k)b^k cancels the linear term in k.

private lemma finite_shift {n k : ℕ} (hn : 2 ≤ n) (le : k ≤ n) :
    mu n k - (n : ℝ) * E0 n = E0 n * (b n - b n * (W n k / (n - 1))) := by
  have np : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  have nz : (n : ℝ) - 1 ≠ 0 := by
    linarith
  have h : mu n k = E0 n * b n * ((n : ℝ) - k) * b n ^ k := by
    by_cases eq : k = n
    · subst k
      simp [mu]
    · have lt : k < n := by
        omega
      have e : q n ^ n * b n ^ (k + 1) = q n ^ (n - k - 1) := by
        calc
          _ = q n ^ (n - k - 1) * (q n * b n) ^ (k + 1) := by
            rw [mul_pow, ← mul_assoc, ← pow_add, show n - k - 1 + (k + 1) = n by omega]
          _ = _ := by
            rw [qb hn, one_pow, mul_one]
      rw [mu, Nat.cast_sub le, ← e, E0, pow_succ]
      ring
  rw [h, show E0 n * b n * ((n : ℝ) - k) * b n ^ k = E0 n * b n * (((n : ℝ) - k) * b n ^ k) by ring,
    subtract hn le]
  have e : b n * n - n = b n := by
    unfold b
    field_simp
    ring
  linear_combination E0 n * e

private lemma bpow_max {n i : ℕ} (hn : 2 ≤ n) (le : i ≤ n) : b n ^ i ≤ Real.exp 2 := by
  have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have base : b n ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
    rw [b1 hn, add_comm]
    exact Real.add_one_le_exp _
  have z := pow_le_pow_left₀ (zero_le_one.trans (bge hn)) base i
  apply z.trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_monotone
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith)]
  have l : (i : ℝ) ≤ n := Nat.cast_le.mpr le
  linarith

private lemma W_error {n k : ℕ} (hn : 2 ≤ n) (le : k ≤ n) :
    0 ≤ W n k - (k : ℝ) * (k - 1) / 2 ∧ W n k - (k : ℝ) * (k - 1) / 2 ≤ Real.exp 2 * (k : ℝ) ^ 3 /
    (n - 1) := by
  have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have powbd (i : ℕ) (li : i ≤ n) : b n ^ i - 1 ≤ (i : ℝ) * Real.exp 2 / (n - 1) := by
    have z := geom_sum_mul (b n) i
    rw [b1 hn, add_sub_cancel_left] at z
    have e : (∑ j ∈ range i, b n ^ j) ≤ (i : ℝ) * Real.exp 2 := by
      apply (sum_le_sum (fun j hj ↦ bpow_max hn (((Nat.le_of_lt
          (mem_range.mp hj))).trans li))).trans_eq
      simp
    rw [b1 hn, ← z]
    rw [← b1 hn]
    convert mul_le_mul_of_nonneg_right e (div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤
        n - 1)) using 1
    ring
  unfold W
  rw [← tri k, ← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i _
    exact sub_nonneg.mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (bge hn)))
  · have row (i) (hi : i ∈ range k) : (i : ℝ) * b n ^ i - i ≤ (k : ℝ) ^ 2 * Real.exp 2 /
        (n - 1) := by
      have lt := mem_range.mp hi
      have b := mul_le_mul_of_nonneg_left (powbd i (by omega)) (Nat.cast_nonneg (α := ℝ) i)
      apply le_trans (show (i : ℝ) * _ - i ≤ (i : ℝ) * ((i : ℝ) * Real.exp 2 /
          (n - 1)) by linarith only [b]) _
      have l : (i : ℝ) ≤ k := Nat.cast_le.mpr lt.le
      rw [← mul_div_assoc, ← mul_assoc, ← sq]
      gcongr
      linarith
    apply (sum_le_sum row).trans_eq
    rw [sum_const, card_range, nsmul_eq_mul]
    ring

private lemma blim : Tendsto b atTop (𝓝 1) := by
  have z := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div z (by norm_num)
  norm_num only [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  change 1 / (1 - 1 / (n : ℝ)) = _
  unfold b
  field_simp

private lemma logq : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (q n)) atTop (𝓝 (-1)) := by
  have l := blim.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds _ _ <;>
      filter_upwards [eventually_ge_atTop 2] with n hn <;> have np : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  · have z := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (qpos hn))
        (by positivity : 0 ≤ (n : ℝ))
    have e : (q n)⁻¹ = b n := by
      apply (mul_left_cancel₀ (qpos hn).ne')
      rw [mul_inv_cancel₀ (qpos hn).ne', qb hn]
    rw [e] at z
    change - b n ≤ _
    apply le_trans _ z
    apply le_of_eq
    unfold b
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
    ring
  · have z := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (qpos hn)) (by positivity : 0 ≤
        (n : ℝ))
    apply z.trans
    apply le_of_eq
    unfold q
    field_simp
    ring

private lemma eLim : Tendsto E0 atTop (𝓝 (Real.exp (-1))) := by
  apply (Real.continuous_exp.continuousAt.tendsto.comp logq).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  change Real.exp ((n : ℝ) * Real.log (q n)) = _
  rw [Real.exp_nat_mul, Real.exp_log (qpos hn)]
  rfl

private lemma shiftLim {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ mu n (k n) - EL n) atTop (𝓝 (Real.exp (-1) * (1 - x ^ 2 / 2))) := by
  let R (n : ℕ) := (W n (k n) - (k n : ℝ) * (k n - 1 : ℝ) / 2) / ((n : ℝ) - 1)
  have y := (ratio2 h).mul blim
  rw [mul_one] at y
  have main : Tendsto (fun n : ℕ ↦ (k n : ℝ) * (k n - 1 : ℝ) / 2 / (n - 1 : ℝ)) atTop (𝓝 (x ^ 2 /
      2)) := by
    apply (y.div_const 2).congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    change (_ / n) * b n / 2 = _
    unfold b
    field_simp
  have t := (((h.pow 2).mul (ratio0 h)).mul (blim.pow 2)).const_mul (Real.exp 2)
  norm_num only [mul_zero, zero_mul, one_pow] at t
  have rem : Tendsto R atTop (𝓝 0) := by
    apply squeeze_zero' _ _ t <;> filter_upwards [eventually_ge_atTop 2, little h] with n hn fit <;>
        have np : (2 : ℝ) ≤ n := by
      exact_mod_cast hn
    · exact div_nonneg (W_error hn fit.le).1 (by linarith)
    · apply (div_le_div_of_nonneg_right (W_error hn fit.le).2 (by linarith : 0 ≤ (n : ℝ) - 1)).trans
      apply le_of_eq
      rw [div_pow, scale_sq]
      unfold b
      have nz : (n : ℝ) ≠ 0 := by
        linarith
      field_simp
  have s := rem.add main
  rw [zero_add] at s
  have z := eLim.mul (blim.sub (blim.mul s))
  rw [one_mul] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 2, little h] with n hn fit
  rw [meanL (by omega : 0 < n)]
  change _ = mu n (k n) - (n : ℝ) * E0 n
  rw [finite_shift hn fit.le]
  unfold R
  ring

private def eps (n : ℕ) : ℝ := (n - 1 : ℝ)⁻¹ ^ 2

private lemma bernoulli_aux {e : ℝ} (e1 : e ≤ 1) (i : ℕ) : 1 - (i : ℝ) * e ≤ (1 - e) ^ i := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    rw [pow_succ]
    push_cast
    have v := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr e1)
    nlinarith only [v, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sq_nonneg e)]

private lemma defect {m : ℕ → ℕ} (ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ n * ((1 - eps n) ^ (m n) - 1)) atTop (𝓝 (-1 : ℝ)) := by
  have eps0 : Tendsto (fun n : ℕ ↦ n * eps n) atTop (𝓝 (0 : ℝ)) := by
    have z := (blim.pow 2).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    change b n ^ 2 * (1 / n) = _
    unfold b eps
    have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    field_simp
  have z := ratio.mul eps0
  rw [mul_zero] at z
  have h0 : Tendsto (fun n : ℕ ↦ (m n : ℝ) * eps n) atTop (𝓝 0) := by
    apply z.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have q := ratio.mul (blim.pow 2)
  rw [one_pow, mul_one] at q
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (m n : ℝ) * eps n) atTop (𝓝 1) := by
    apply q.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    unfold b eps
    have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have low := h1.neg
  have high := (h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)).neg
  rw [sub_zero, mul_one] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high _ _ <;>
      filter_upwards [eventually_ge_atTop 2] with n hn <;> have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  all_goals have ep : 0 ≤ eps n := sq_nonneg _
  all_goals
    have e1 : eps n ≤ 1 := by
      unfold eps
      exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ (by linarith))
  all_goals have bern (i : ℕ) : 1 - (i : ℝ) * eps n ≤ (1 - eps n) ^ i := bernoulli_aux e1 i
  · have e := mul_le_mul_of_nonneg_left (bern (m n)) (Nat.cast_nonneg (α := ℝ) n)
    change - (_ * _ * _) ≤ _
    linarith only [e]
  · have v := geom_sum_mul (1 - eps n) (m n)
    have sum : (m n : ℝ) * (1 - (m n : ℝ) * eps n) ≤ ∑ i ∈ range (m n), (1 - eps n) ^ i := by
      rw [← nsmul_eq_mul, ← card_range (m n), ← sum_const]
      simp only [card_range]
      apply sum_le_sum
      intro i hi
      apply le_trans _ (bern i)
      have l : (i : ℝ) ≤ m n := Nat.cast_le.mpr (mem_range.mp hi).le
      nlinarith only [mul_le_mul_of_nonneg_right l ep]
    change (n : ℝ) * (_ - 1) ≤ -(_ * _ * _ * (1 - _ * _))
    rw [← v]
    have z := mul_le_mul_of_nonpos_right sum (show 1 - eps n - 1 ≤ 0 by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) n)]

private lemma varLim {k : ℕ → ℕ} {x : ℝ} (h : Tendsto (fun n ↦ (k n : ℝ) / scale n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ v n (k n) / n) atTop (𝓝 (Real.exp (-1) - (Real.exp (-1)) ^ 2 * 2)) := by
  let m (n : ℕ) := n - k n - 1
  let A (n : ℕ) := n - k n
  have large : ∀ᶠ n in atTop, k n + 1 ≤ n := little h
  have aR : Tendsto (fun n : ℕ ↦ (A n : ℝ) / n) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x := (1 : ℝ))).sub (ratio0 h)
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [large, eventually_ge_atTop 1] with n l hn
    dsimp [A]
    rw [Nat.cast_sub (by omega : k n ≤ n)]
    have np : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have mR : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 1) := by
    have z := aR.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [large] with n l
    unfold m
    rw [Nat.cast_sub (by omega : 1 ≤ n - k n)]
    change (A n : ℝ) / n - 1 / n = _
    ring
  have z := mR.mul logq
  rw [one_mul] at z
  have pR : Tendsto (fun n ↦ q n ^ (m n)) atTop (𝓝 (Real.exp (-1))) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp z).congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    change Real.exp (((m n : ℝ) / n) * (n * Real.log (q n))) = _
    rw [div_mul_eq_mul_div, show ((m n : ℝ) * (n * Real.log (q n))) / n = m n *
      Real.log (q n) by have p : (n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega); field_simp, Real.exp_nat_mul, Real.exp_log (qpos hn)]
  have w := ((aR.mul pR).sub (aR.mul (pR.pow 2))).add (((aR.mul mR).mul (pR.pow 2)).mul (defect mR))
  norm_num only [one_mul, mul_one, mul_neg_one] at w
  rw [show Real.exp (-1) - Real.exp (-1) ^ 2 + -(Real.exp (-1) ^ 2) =
    Real.exp (-1) - Real.exp (-1) ^ 2 * 2 by ring] at w
  apply w.congr'
  filter_upwards [large, eventually_ge_atTop 2] with n l hn
  have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have nz : (n : ℝ) - 1 ≠ 0 := by
    linarith
  have e : 1 - 2 / (n : ℝ) = q n ^ 2 * (1 - eps n) := by
    unfold q eps
    field_simp
    ring
  unfold v mu
  rw [e, mul_pow, pow_right_comm (q n) 2 (n - k n - 1)]
  change (A n : ℝ) / n * q n ^ (m n) - (A n : ℝ) / n * (q n ^ (m n)) ^ 2 + ((A n : ℝ) / n *
      ((m n : ℝ) / n) * (q n ^ (m n)) ^ 2) * ((n : ℝ) * ((1 - eps n) ^ (m n) - 1)) = _
  have sub : (m n : ℝ) = (A n : ℝ) - 1 := by
    simpa only [m, A, Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n - k n))
  change _ = ((A n : ℝ) * (m n : ℝ) * (_ ^ 2 * _) + (A n : ℝ) * _ - ((A n : ℝ) * _) ^ 2) / (n : ℝ)
  rw [sub]
  field_simp
  ring

private def raw (n j : ℕ) := avg (fun f : V n → V n ↦ kcore f ^ j)

private lemma raw2 {n} (hn : 0 < n) : raw n 2 = 2 * (n : ℝ) - U n := by
  unfold raw kcore
  rw [tail_avg hn (fun j ↦ (j : ℝ) ^ 2) (by norm_num)]
  push_cast
  have e (j : ℕ) : ((j : ℝ) + 1) ^ 2 - (j : ℝ) ^ 2 = 2 * (j + 1) - 1 := by
    ring
  simp_rw [e, sub_mul, one_mul, mul_assoc]
  rw [sum_sub_distrib, ← mul_sum, firstK hn]
  rfl

private lemma raw3 {n} (hn : 0 < n) : raw n 3 = 3 * (n : ℝ) * U n - 3 * n + U n := by
  unfold raw kcore
  rw [tail_avg hn (fun j ↦ (j : ℝ) ^ 3) (by norm_num)]
  push_cast
  have e (j : ℕ) : ((j : ℝ) + 1) ^ 3 - (j : ℝ) ^ 3 = 3 * (j + 1) ^ 2 - 3 * (j + 1) + 1 := by
    ring
  simp_rw [e, add_mul, sub_mul, one_mul, mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, secondK hn, firstK hn]
  unfold U
  ring

private lemma raw4 {n} (hn : 0 < n) : raw n 4 ≤ 8 * (n : ℝ) ^ 2 := by
  unfold raw kcore
  rw [tail_avg hn (fun j ↦ (j : ℝ) ^ 4) (by norm_num)]
  push_cast
  have row (j) (hj : j ∈ range n) : (((j : ℝ) + 1) ^ 4 - (j : ℝ) ^ 4) * D n (j + 1) ≤ 4 * ((j +
      1) ^ 3 * D n (j + 1)) := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Dpos ..)
    nlinarith [sq_nonneg (j : ℝ), Nat.cast_nonneg (α := ℝ) j]
  apply (sum_le_sum row).trans
  rw [← mul_sum, thirdK hn]
  have u : 0 ≤ U n := sum_nonneg (fun _ _ ↦ Dpos ..)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u]

private lemma sub_avg {X} [Fintype X] (F G : X → ℝ) : avg (fun x ↦ F x - G x) = avg F - avg G := by
  simp [avg, sum_sub_distrib, sub_div]

private lemma mono_avg {X} [Fintype X] {F G : X → ℝ} (h : ∀ x, F x ≤ G x) : avg F ≤ avg G :=
    div_le_div_of_nonneg_right (sum_le_sum (fun x _ ↦ h x)) (by positivity)

private def center (n : ℕ) := E0 n * b n * (U n - (raw n 3 - raw n 2) / (2 * ((n : ℝ) - 1)))

private def pol (n : ℕ) (k : ℝ) := E0 n * b n * (k - (k ^ 3 - k ^ 2) / (2 * ((n : ℝ) - 1)))

private lemma pol_avg {n} (hn : 0 < n) : avg (fun f : V n → V n ↦ pol n (kcore f)) = center n := by
  unfold pol center
  rw [avg_mul, show (fun f : V n → V n ↦ kcore f - (kcore f ^ 3 - kcore f ^ 2) / (2 *
    ((n : ℝ) - 1))) = (fun f ↦ kcore f - (2 * ((n : ℝ) - 1))⁻¹ *
    (kcore f ^ 3 - kcore f ^ 2)) by funext f; ring, sub_avg, avg_mul, sub_avg, show avg (kcore (n :=
    n)) = U n from EK_eq hn]
  unfold raw
  ring

private lemma mixed {n} (hn : 0 < n) :
    cov n = avg (fun f : V n → V n ↦ kcore f * (mu n (core f).card - (n : ℝ) * E0 n)) := by
  unfold cov
  rw [meanL hn]
  change avg (fun f : V n → V n ↦ L f * ((core f).card : ℝ)) - _ = _
  rw [leaf_mix hn (fun j ↦ (j : ℝ))]
  have eq (f : V n → V n) : kcore f * (mu n (core f).card - (n : ℝ) * E0 n) = mu n (core f).card *
      ((core f).card : ℝ) - ((n : ℝ) * E0 n) * kcore f := by
    unfold kcore
    ring
  simp_rw [eq]
  rw [sub_avg, avg_mul]
  rfl
-- Averaging the pointwise error costs at most a constant by the fourth core moment.

private lemma cov_error {n} (hn : 2 ≤ n) :
    0 ≤ center n - cov n ∧ center n - cov n ≤ 64 * Real.exp 2 := by
  have pos : 0 < n := by
    omega
  have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have B : 0 ≤ b n := zero_le_one.trans (bge hn)
  have E : 0 ≤ E0 n := pow_nonneg (qpos hn).le _
  let c := E0 n * b n / ((n : ℝ) - 1)
  have cp : 0 ≤ c := div_nonneg (mul_nonneg E B) (by linarith)
  let A (f : V n → V n) := pol n (kcore f) - kcore f * (mu n (core f).card - (n : ℝ) * E0 n)
  have eq : center n - cov n = avg A := by
    rw [← pol_avg pos, mixed pos, ← sub_avg]
  have diff (f : V n → V n) : A f = c * kcore f * (W n (core f).card - kcore f * (kcore f - 1) /
      2) := by
    have le := (card_le_univ (core f)).trans_eq (Fintype.card_fin n)
    unfold A
    rw [finite_shift hn le]
    unfold c pol kcore
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [eq]
  constructor
  · apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro f _
    rw [diff]
    exact mul_nonneg (mul_nonneg cp (Nat.cast_nonneg _)) (W_error hn ((card_le_univ _).trans_eq
        (Fintype.card_fin n))).1
  · have row (f : V n → V n) : A f ≤ (c * Real.exp 2 / ((n : ℝ) - 1)) * kcore f ^ 4 := by
      rw [diff]
      have z := (W_error hn ((card_le_univ (core f)).trans_eq (Fintype.card_fin n))).2
      have h := mul_le_mul_of_nonneg_left z (mul_nonneg cp (show 0 ≤ kcore f from
          Nat.cast_nonneg _))
      unfold kcore at h ⊢
      apply h.trans_eq
      ring
    apply (mono_avg row).trans
    rw [avg_mul]
    apply (mul_le_mul_of_nonneg_left (raw4 pos) (show 0 ≤ c * Real.exp 2 /
        ((n : ℝ) - 1) by apply div_nonneg (mul_nonneg cp (Real.exp_pos _).le) (by linarith))).trans
    have e1 : E0 n ≤ 1 := pow_le_one₀ (qpos hn).le (by
      unfold q
      linarith [show 0 ≤ 1 / (n : ℝ) by positivity])
    have b2 : b n ≤ 2 := by
      unfold b
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e : c * Real.exp 2 / (n - 1) * (8 * (n : ℝ) ^ 2) = Real.exp 2 * (8 * (E0 n * b n) *
        (b n) ^ 2) := by
      dsimp [c]
      unfold b
      ring
    rw [e, mul_comm (64 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have bds := mul_le_mul e1 b2 B zero_le_one
    have sq := pow_le_pow_left₀ B b2 2
    nlinarith [mul_le_mul bds sq (sq_nonneg (b n)) (by norm_num : (0 : ℝ) ≤ 1 * 2)]

private lemma cov_lim : Tendsto (fun n ↦ cov n / scale n) atTop (𝓝 (-Real.sqrt (Real.pi / 2) *
    Real.exp (-1) / 2)) := by
  have t0 := tendsto_inv_atTop_zero.comp scale_inf
  have R : Tendsto (fun n ↦ (center n - cov n) / scale n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop (a := 64 * Real.exp 2) scale_inf) <;>
        filter_upwards [eventually_ge_atTop 2] with n hn
    · exact div_nonneg (cov_error hn).1 (Real.sqrt_nonneg _)
    · exact div_le_div_of_nonneg_right (cov_error hn).2 (Real.sqrt_nonneg _)
  have nd := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have Q := rayleigh_mean
  let s := Real.sqrt (Real.pi / 2)
  have num := ((Q.const_mul 3).sub (t0.const_mul 5)).add (((Q.mul nd).const_mul 2))
  norm_num only [mul_zero, sub_zero, add_zero] at num
  have den := ((tendsto_const_nhds (x := (1 : ℝ))).sub nd).const_mul 2
  have z := ((eLim.mul blim).mul (Q.sub (num.div den (by norm_num)))).sub R
  norm_num only [sub_zero, mul_one] at z
  have c : Real.exp (-1) * (s - (3 * s) / 2) = -s * Real.exp (-1) / 2 := by
    ring
  change Tendsto _ _ (𝓝 (Real.exp (-1) * (s - 3 * s / 2))) at z
  rw [c] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := cov_error hn
  have np : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have nz : (n : ℝ) - 1 ≠ 0 := by
    linarith
  have sp : 0 < scale n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  change (E0 n * b n) * (U n / scale n - (3 * (U n / scale n) - 5 * (scale n)⁻¹ + 2 * ((U n /
      scale n) * (1 / n))) / (2 * (1 - 1 / n))) - (center n - cov n) / scale n = _
  unfold center
  rw [raw3 (by omega), raw2 (by omega), show (1 : ℝ) - 1 / (n : ℝ) = (n - 1) / n by field_simp]
  field_simp
  ring

private abbrev Sized (n k : ℕ) := {f : Fin n → Fin n // (core f).card = k}

private lemma group_avg {n k : ℕ} (pos : 0 < k) (le : k ≤ n) (F : (Fin n → Fin n) → ℝ)
    (a : ℝ) (each : ∀ C : Finset (Fin n), C.card = k → avg (fun f : Fiber C ↦ F f.val) = a) :
    avg (fun f : Sized n k ↦ F f.val) = a := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard k
  let Z := (C : ↥T) × Fiber C.val
  let e : Sized n k ≃ Z := ⟨fun f ↦ ⟨⟨core f.val, mem_powersetCard.mpr ⟨subset_univ _, f.2⟩⟩,
    ⟨f.val, rfl⟩⟩, fun ⟨C, f⟩ ↦ ⟨f.val, (congrArg Finset.card f.2).trans
        (mem_powersetCard.mp C.2).2⟩,
    fun _ ↦ rfl, fun ⟨⟨C, hc⟩, ⟨f, eq⟩⟩ ↦ by
      change core f = C at eq
      subst C
      rfl⟩
  have size (C : ↥T) := (mem_powersetCard.mp C.2).2
  have nz (C : ↥T) : (Fintype.card (Fiber C.val) : ℝ) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.cast_pos.mpr (nz_core (size C ▸ pos))).ne'
  have card : 0 < Fintype.card (Sized n k) := by
    rw [Fintype.card_congr e, Fintype.card_sigma]
    obtain ⟨C, hC⟩ := powersetCard_nonempty.mpr
      (show k ≤ (univ : Finset (Fin n)).card by simpa)
    apply sum_pos'
    · exact fun _ _ ↦ Nat.zero_le _
    · refine ⟨⟨C, hC⟩, mem_univ _, ?_⟩
      rw [← Nat.card_eq_fintype_card]
      exact nz_core (size ⟨C, hC⟩ ▸ pos)
  unfold avg
  rw [div_eq_iff (Nat.cast_pos.mpr card).ne', Fintype.card_congr e, Fintype.card_sigma,
    Nat.cast_sum, mul_sum]
  erw [e.sum_comp (fun z : Z ↦ F z.2.val), Fintype.sum_sigma]
  apply sum_congr rfl
  intro C _
  exact (div_eq_iff (nz C)).mp (each C (size C))

/-- **Positive return time.** Membership in the cyclic set means the vertex returns to
itself after at least one step; a path merely reaching another cycle does not suffice.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public theorem mem_core {V} [Fintype V] {f : V → V} {x : V} :
    x ∈ core f ↔ x ∈ periodicPts f := inCore

/-- **Uniform probability on a finite experiment.** The numerator counts the outcomes
satisfying the event. In particular, functions are sampled uniformly, not up to relabeling.

Source: the uniform model in A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
@[expose] public def probability {X : Type*} [Finite X] (A : X → Prop) : ℝ :=
  let := Fintype.ofFinite X
  (Nat.card {x // A x} : ℝ) / Fintype.card X

/-- **Conditional leaf event given the labeled cyclic set.** The denominator counts all
endofunctions with exactly this cyclic set, with no condition on its permutation.

Source: defined here for the mapping model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def leafLaw {n : ℕ} (C : Finset (Fin n)) (A : Finset (Fin n) → Prop) : ℝ :=
  given C (fun f ↦ A (leaves f))

/-- **Vacant labels outside the prescribed core.** The word gives the destinations of
independent uniform draws when sampled uniformly from a finite function space.

Source: occupancy representation derived here for the mapping model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
@[expose] public def vacant {n m : ℕ} (C : Finset (Fin n)) (g : Fin m → Fin n) :=
  Cᶜ \ univ.image g

/-- **Full conditional law of the labeled leaves.** On a nonempty proper cyclic set of
size $k$, the leaves are distributed as the noncore labels vacant after $n-k-1$ draws.
The draws range over all $n$ labels, including the cyclic labels.

Source: derived here using A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, Lemma 17.4, p. 369. -/
public theorem conditional_law {n : ℕ} {C : Finset (Fin n)} (pos : 0 < C.card) (small : C.card < n)
    (A : Finset (Fin n) → Prop) : leafLaw C A =
      probability (fun g : Fin (n - C.card - 1) → Fin n ↦ A (vacant C g)) := by
  classical exact law pos small A

/-- **Probability that all prescribed labels are leaves.** Given a particular cyclic set
of size $1\le k<n$, the probability is zero if any prescribed label lies in the core.
Otherwise, for $j$ prescribed labels it is $(1-j/n)^{n-k-1}$.

Source: derived here from the rooted-forest count of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, Lemma 17.4, p. 369. -/
public theorem inclusion_law {n : ℕ} (C U : Finset (Fin n)) (pos : 0 < C.card)
    (small : C.card < n) :
    leafLaw C (fun S ↦ U ⊆ S) = if C ⊆ Uᶜ then (1 - (U.card : ℝ) / n) ^ (n - C.card - 1)
      else 0 := inclusion C U pos small

/-- **All-cyclic endpoint.** If every label is cyclic, none can be a leaf: every
vertex of a permutation has a predecessor, including every fixed point.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public theorem permutation_endpoint {n : ℕ} (f : Fin n → Fin n) (h : core f = univ) :
    leaves f = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx ↦
      Finset.disjoint_left.mp (all_leaves f) (h ▸ mem_univ x) hx)

/-- **Conditional finite average given the number of cyclic vertices.** All labeled
endofunctions having that core size receive equal weight. If no such map exists, the
definition returns zero; this is not conditioning on a positive-probability event.

Source: defined here for the model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def coreAverage (n k : ℕ) (F : (Fin n → Fin n) → ℝ) : ℝ := by
  classical exact avg (fun f : Sized n k ↦ F f.val)

/-- **Conditional binomial moments of the leaf count.** Multiplication by $j!$ gives
the falling factorial moment. The conditioning fixes only the cardinality of the core.

Source: derived here from A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, Lemma 17.4, p. 369. -/
public theorem leaf_moments {n k : ℕ} (pos : 0 < k) (small : k < n) (j : ℕ) :
    coreAverage n k (fun f ↦ ((leaves f).card.choose j : ℝ)) =
      ((n - k).choose j : ℝ) * (1 - (j : ℝ) / n) ^ (n - k - 1) := by
  unfold coreAverage
  apply group_avg pos small.le (fun f ↦ ((leaves f).card.choose j : ℝ))
  intro C e
  subst k
  exact choose_moment pos small j

/-- **Conditional mean number of leaves.** The conditioning fixes only the number of
cyclic labels; the mean is zero at the permutation endpoint.

Source: derived here for the model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def conditionalMean (n k : ℕ) := coreAverage n k (fun f ↦ ((leaves f).card : ℝ))

/-- **Conditional leaf-count variance.** This is the finite average of squared deviations
from the conditional mean, not a variance computed from independent leaf indicators.

Source: derived here for the model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def conditionalVariance (n k : ℕ) :=
  coreAverage n k (fun f ↦ (((leaves f).card : ℝ) - conditionalMean n k) ^ 2)

/-- **Mean and variance for a proper cyclic core.** The second factorial moment uses
the probability that two distinct labels are missed by the same draws.

Source: derived here using the count in A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, Lemma 17.4, p. 369. -/
public theorem conditional_statistics {n k : ℕ} (pos : 0 < k) (small : k < n) :
    let a := n - k
    let m := a - 1
    conditionalMean n k = (a : ℝ) * (1 - 1 / (n : ℝ)) ^ m ∧
    conditionalVariance n k = (a : ℝ) * m * (1 - 2 / (n : ℝ)) ^ m +
      conditionalMean n k - (conditionalMean n k) ^ 2 := by
  have e : conditionalMean n k = mu n k := by
    unfold conditionalMean coreAverage
    apply group_avg pos small.le (fun f ↦ ((leaves f).card : ℝ))
    intro C h
    subst k
    exact meanC C pos
  refine ⟨e, ?_⟩
  unfold conditionalVariance
  rw [e]
  change coreAverage n k _ = v n k
  unfold coreAverage
  apply group_avg pos small.le (fun f ↦ (((leaves f).card : ℝ) - mu n k) ^ 2)
  intro C h
  subst k
  exact varC C pos small

/-- **Unconditional leaf mean.** Each of the $n$ labels is counted if it is absent
from all $n$ images.

Source: derived here for the uniform mapping model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def leafMean (n : ℕ) : ℝ :=
  (∑ f : Fin n → Fin n, ((leaves f).card : ℝ)) / Fintype.card (Fin n → Fin n)

/-- **Uniform leaf mean in closed form.** Missing a fixed label in each coordinate has
probability $(1-1/n)^n$.

Source: derived here for the uniform mapping model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public theorem leaf_mean {n : ℕ} (hn : 0 < n) : leafMean n = n * (1 - 1 / (n : ℝ)) ^ n := meanL hn

/-- **Conditional fluctuations at birthday scale.** Suppose $k_n$ is eventually positive and
$k_n/\sqrt n$ approaches a finite $x$. The mean leaf count given core size $k_n$ differs
from its unconditional value by
$(1-x^2/2)/e$ in the limit; the conditional variance divided by $n$ tends to
$e^{-1}-2e^{-2}$. These statements do not assert a joint central limit theorem.

Source: derived here for the model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public theorem birthday_window {k : ℕ → ℕ} {x : ℝ} (pos : ∀ᶠ n in atTop, 0 < k n)
    (h : Tendsto (fun n ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ conditionalMean n (k n) - leafMean n) atTop
      (𝓝 (Real.exp (-1) * (1 - x ^ 2 / 2))) ∧
    Tendsto (fun n ↦ conditionalVariance n (k n) / n) atTop
      (𝓝 (Real.exp (-1) - 2 * Real.exp (-1) ^ 2)) := by
  constructor
  · apply (shiftLim h).congr'
    filter_upwards [pos, little h] with n p l
    exact congrArg (fun y : ℝ ↦ y - leafMean n) (conditional_statistics p l).1.symm
  · rw [mul_comm (2 : ℝ)]
    apply (varLim h).congr'
    filter_upwards [pos, little h] with n p l
    obtain ⟨a, b⟩ := conditional_statistics p l
    rw [a] at b
    exact congrArg (· / (n : ℝ)) b.symm

/-- **Marginal cyclic-count law.** Specializing the nonuniform mapping formula to
uniform destinations gives the mass $k(n)_k/n^{k+1}$, including the all-cyclic endpoint.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, Theorem 17.8, p. 373. -/
public theorem core_size {n k : ℕ} (hn : 0 < n) (le : k ≤ n) :
    probability (fun f : Fin n → Fin n ↦ (core f).card = k) =
      k / (n : ℝ) * (n.descFactorial k / (n : ℝ) ^ k) := mass_size hn le

/-- **Mean cyclic-core size.** The expectation is taken over the uniform labeled mapping.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2 (not read; unverified). -/
public def coreMean (n : ℕ) : ℝ :=
  (∑ f : Fin n → Fin n, ((core f).card : ℝ)) / Fintype.card (Fin n → Fin n)

/-- **Birthday-scale core mean.** Integrating the core tail gives the Rayleigh mean.

Source: A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2 (not read; unverified). -/
public theorem core_mean_limit : Tendsto (fun n ↦ coreMean n / Real.sqrt n) atTop
    (𝓝 (Real.sqrt (Real.pi / 2))) := rayleigh_mean.congr' (by
  filter_upwards [eventually_ge_atTop 1] with n h
  rw [← EK_eq h]
  rfl)

/-- **Covariance of leaves and cyclic vertices.** Both counts are measured on the same
sampled mapping. This is their mean product minus the product of their means.

Source: derived here for the uniform mapping model of A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2. -/
public def leafCoreCovariance (n : ℕ) : ℝ :=
  (∑ f : Fin n → Fin n, ((leaves f).card : ℝ) * (core f).card) / Fintype.card (Fin n → Fin n) -
    leafMean n * coreMean n

/-- **Negative covariance at birthday scale.** The covariance divided by $\sqrt n$
tends to $-\sqrt{\pi/2}/(2e)$; the core and vacant-label counts are not independent.

Source: derived here using the core mean equivalent in A. Frieze and M. Karoński,
[*Introduction to Random Graphs*](https://www.math.cmu.edu/~af1p/Book.pdf), authors' version of
1 September 2025, §17.2 (not read; unverified). -/
public theorem covariance_limit : Tendsto (fun n ↦ leafCoreCovariance n / Real.sqrt n) atTop
    (𝓝 (-Real.sqrt (Real.pi / 2) * Real.exp (-1) / 2)) := cov_lim

end MathlibExt.Probability.RandomMappingLeavesAndCore
