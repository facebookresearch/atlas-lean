/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomPermutationExtremeDisplacements
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Sym.Card
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Paths and uncut cycles of a marked uniform permutation

Fix $r$ marked labels in a uniform permutation of $N=r+m$ elements. Delete the
outgoing arc at each mark, keeping its vertex. The $r$ paths end at the marks; their
lengths count the unmarked vertices on them. The other vertices belong to uncut cycles.
The cycle statistic counts **vertices**, not cycles.

The path lengths and the total size of the uncut cycles form a uniform weak composition
of $m$ into $r+1$ parts. To see why, insert one unmarked vertex into a permutation. It
may start a fresh singleton cycle, or it may enter immediately before an existing vertex.
A part of size $s$ can be incremented in $s+1$ ways: each path also contains its marked
end, while the cycle box also has the fresh-loop choice. Induction then gives $r!m!$
permutations in every fiber. Subtracting lower bounds from chosen parts gives mixed
binomial moments of the count of long paths and the survival event for cyclic vertices.

In a positive-density window the cyclic size tends to a geometric variable on the
nonnegative integers. Along admissible integer thresholds, long paths have an independent
Poisson limit. This is not a claim that the finite path lengths are independent.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*,
[§21.1, printed p. 479](https://www.math.cmu.edu/~af1p/Book.pdf#page=489), for the uniform
permutation and its functional digraph only. The path decomposition, exact laws and limits
are derived here.
-/

noncomputable section
open Finset Equiv Filter Topology Function Relation
namespace MathlibExt.Probability.MarkedPermutationPaths

private abbrev V (r m : ℕ) := Fin (r + m)

private abbrev Box (r : ℕ) := Option (Fin r)

/-- **Mark labels.** The last $r$ of the $r+m$ labels carry distinct marks.

Source: marked extension derived here from Frieze–Karoński
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
@[expose] public def mark (r : ℕ) : (m : ℕ) → Fin (r + m) → Option (Fin r)
  | 0 =>
    some
  | m + 1 =>
    Fin.cases none (mark r m)

private def tip {r} : (m : ℕ) → Fin r → V r m
  | 0, i =>
    i
  | m + 1, i =>
    (tip m i).succ

private lemma mark_tip {r} (m) (i : Fin r) : mark r m (tip m i) = some i := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    simpa [tip, mark] using ih

private lemma marked {r m} {v : V r m} {i} : mark r m v = some i ↔ v = tip m i := by
  induction m with
  | zero =>
    simp [mark, tip]
  | succ m ih =>
    induction v using Fin.cases with
    | zero =>
      simp [mark, tip, Ne.symm (Fin.succ_ne_zero _)]
    | succ v =>
      simp [mark, tip, ih]

private abbrev Ω (r m : ℕ) := Equiv.Perm (V r m)

private abbrev put {n} (s : Fin (n + 1)) (p : Perm (Fin n)) := Perm.decomposeFin.symm (s, p)

private def pick {r m} (c : V r m → Box r) : Fin (r + m + 1) → Box r := Fin.cases none c
-- Color an old vertex by its marked end; none denotes a surviving cycle. Inserting
-- zero immediately before a vertex gives it the same color.

private def color (r : ℕ) : (m : ℕ) → Ω r m → V r m → Box r
  | 0, _ =>
    some
  | m + 1, p =>
    let z := Perm.decomposeFin p
    Fin.cases (pick (color r m z.2) z.1) (color r m z.2)

private lemma old {r m} (p : Ω r m) (s : V r (m + 1)) (v : V r m) :
    color r (m + 1) (put s p) v.succ = color r m p v := by
  simp [color, put]

private lemma newV {r m} (p : Ω r m) (s : V r (m + 1)) :
    color r (m + 1) (put s p) 0 = pick (color r m p) s := by
  simp [color, put]

/-- **Retained arcs.** Delete an outgoing arc exactly when its tail is marked. The
relation retains unmarked loops; these are one-vertex cycles, not isolated marked paths.

Source: derived here for the [§21.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489)
of Frieze–Karoński. -/
@[expose] public def arc (r m : ℕ) (p : Equiv.Perm (Fin (r + m))) (v w : Fin (r + m)) :=
  mark r m v = none ∧ p v = w

private lemma color_tip {r} (m) (p : Ω r m) (i : Fin r) : color r m p (tip m i) = some i := by
  induction m with
  | zero =>
    rfl
  | succ m ih =>
    obtain ⟨⟨s, q⟩, rfl⟩ := (Perm.decomposeFin (n := r + m)).symm.surjective p
    exact (old q s _).trans (ih q)

private lemma arc_color {r m} (p : Ω r m) {v w} (e : arc r m p v w) :
    color r m p v = color r m p w := by
  obtain ⟨h, rfl⟩ := e
  induction m with
  | zero =>
    cases h
  | succ m ih =>
    obtain ⟨⟨s, q⟩, rfl⟩ := (Perm.decomposeFin (n := r + m)).symm.surjective p
    change color r (m + 1) (put s q) v = color r (m + 1) (put s q) (put s q v)
    induction v using Fin.cases with
    | zero =>
      rw [show put s q 0 = s from Perm.decomposeFin_symm_apply_zero .., newV]
      induction s using Fin.cases with
      | zero =>
        exact (newV q 0).symm
      | succ j =>
        exact (old q j.succ j).symm
    | succ v =>
      change mark r m v = none at h
      have eq := ih q h
      rw [old, show put s q v.succ = swap 0 s (q v).succ from Perm.decomposeFin_symm_apply_succ ..]
      by_cases a : (q v).succ = s
      · subst s
        rw [swap_apply_right, newV]
        exact eq
      · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) a, old]
        exact eq

private lemma lift_arc {r m} (p : Ω r m) (s : V r (m + 1)) {v w} (e : arc r m p v w) :
    ReflTransGen (arc r (m + 1) (put s p)) v.succ w.succ := by
  obtain ⟨h, rfl⟩ := e
  have forward := Perm.decomposeFin_symm_apply_succ p s v
  change put s p v.succ = _ at forward
  by_cases a : (p v).succ = s
  · subst s
    rw [swap_apply_right] at forward
    exact (ReflTransGen.single ⟨by simpa [mark] using h, forward⟩).tail ⟨rfl,
        Perm.decomposeFin_symm_apply_zero ..⟩
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) a] at forward
    exact .single ⟨by simpa [mark] using h, forward⟩

private lemma reaches {r m} (p : Ω r m) (v : V r m) (i : Fin r) :
    color r m p v = some i ↔ ReflTransGen (arc r m p) v (tip m i) := by
  constructor
  · induction m with
    | zero =>
      intro h
      change some v = some i at h
      rw [Option.some.inj h]
      exact .refl
    | succ m ih =>
      obtain ⟨⟨s, q⟩, rfl⟩ := (Perm.decomposeFin (n := r + m)).symm.surjective p
      have lift (x : V r m) (h : color r m q x = some i) :
          ReflTransGen (arc r (m + 1) (put s q)) x.succ (tip (m + 1) i) :=
          (ih q x h).lift' Fin.succ (fun _ _ e ↦ lift_arc q s e)
      induction v using Fin.cases with
      | zero =>
        rw [newV]
        induction s using Fin.cases with
        | zero =>
          intro h
          cases h
        | succ j =>
          intro h
          exact (lift j h).head ⟨rfl, Perm.decomposeFin_symm_apply_zero ..⟩
      | succ j =>
        rw [old]
        exact lift j
  · intro h
    have inv (a b : V r m) (t : ReflTransGen (arc r m p) a b) : color r m p a = color r m p b := by
      induction t with
                       | refl =>
                         rfl
                       | tail _ e ih =>
                         exact ih.trans (arc_color p e)
    exact (inv _ _ h).trans (color_tip ..)

/-- **Path and cycle census.** `some b` counts unmarked vertices reaching the path end
$b$; `none` counts vertices not reaching any mark. Path lengths count edges, so a
singleton marked path has length zero.

Source: the census is derived here from Frieze–Karoński's
[§21.1 permutation model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public def sizes {r m} (p : Equiv.Perm (Fin (r + m))) (b : Option (Fin r)) :=
  (univ.filter fun v ↦ mark r m v = none ∧ color r m p v = b).card

private def inc {r} (w : Box r → ℕ) (i : Box r) (j : Box r) := w j + if j = i then 1 else 0

private def dec {r} (w : Box r → ℕ) (i : Box r) (j : Box r) := w j - (if j = i then 1 else 0)

private lemma upd {r m} (p : Ω r m) (s : V r (m + 1)) :
    sizes (r := r) (m := m + 1) (put s p) = inc (sizes (r := r) (m :=
    m) p) (pick (color r m p) s) := by
  funext j
  unfold sizes inc
  rw [card_filter]
  erw [Fin.sum_univ_succ (n := r + m) (fun i ↦ if mark r (m + 1) i = none ∧ color r (m +
      1) (put s p) i = j then 1 else 0)]
  dsimp only
  rw [card_filter]
  simp only [mark, Fin.cases_zero, Fin.cases_succ, newV, old, eq_self, true_and]
  by_cases e : j = pick (color r m p) s <;> simp [e, Ne.symm, eq_comm, add_comm]

private lemma one_mark {r m} (p : Ω r m) (b : Fin r) :
    (univ.filter (fun v ↦ mark r m v ≠ none ∧ color r m p v = some b)).card = 1 := by
  have e : univ.filter (fun v ↦ mark r m v ≠ none ∧ color r m p v = some b) = {tip m b} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h, c⟩
      cases z : mark r m v with
      | none =>
        exact (h z).elim
      | some i =>
        rw [(marked.mp z), color_tip, Option.some.injEq] at c
        exact c ▸ (marked.mp z)
    · rintro rfl
      simp [mark_tip, color_tip]
  rw [e, card_singleton]

private lemma choices {r m} (p : Ω r m) (i : Box r) :
    (univ.filter (fun s : V r (m + 1) ↦ pick (color r m p) s = i)).card = sizes (r := r) (m :=
    m) p i + 1 := by
  rw [card_filter]
  erw [Fin.sum_univ_succ (n := r + m) (fun s ↦ if pick (color r m p) s = i then 1 else 0)]
  change (if none = i then 1 else 0) + (∑ v : V r m, if color r m p v = i then 1 else 0) = _
  have row (v : V r m) : (if color r m p v = i then 1 else 0) = (if mark r m v = none ∧
      color r m p v = i then 1 else 0) + (if mark r m v ≠ none ∧ color r m p v =
      i then 1 else 0) := by
    split_ifs <;> simp_all
  simp_rw [row]
  rw [sum_add_distrib, ← card_filter, ← card_filter]
  change _ + (sizes (r := r) (m := m) p i + _) = _
  cases i with
  | some b =>
    simp [one_mark]
  | none =>
    have z : (univ.filter (fun v ↦ mark r m v ≠ none ∧ color r m p v = none)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨h, c⟩ := (mem_filter.mp hv).2
      cases e : mark r m v with
      | none =>
        exact h e
      | some i =>
        rw [marked.mp e, color_tip] at c
        contradiction
    rw [z]
    simp [add_comm]

private lemma inc_sum {r} (w : Box r → ℕ) (i : Box r) : ∑ j, inc w i j = (∑ j, w j) + 1 := by
  simp [inc, sum_add_distrib]

private lemma size_sum {r m} (p : Ω r m) : ∑ i, sizes (r := r) (m := m) p i = m := by
  induction m with
  | zero =>
    simp [sizes, mark]
  | succ m ih =>
    obtain ⟨⟨s, q⟩, rfl⟩ := (Perm.decomposeFin (n := r + m)).symm.surjective p
    rw [upd, inc_sum, ih]

private lemma inc_eq {r} (v w : Box r → ℕ) (i : Box r) : inc v i = w ↔ w i ≠ 0 ∧ v = dec w i := by
  constructor
  · rintro rfl
    refine ⟨by simp [inc], ?_⟩
    funext j
    by_cases e : j = i <;> simp [e, inc, dec]
  · rintro ⟨h, rfl⟩
    funext j
    by_cases e : j = i <;> simp [e, inc, dec, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

private lemma dec_sum {r m} (w : Box r → ℕ) (i : Box r) (s : ∑ j, w j = m + 1) (nz : w i ≠ 0) :
    ∑ j, dec w i j = m := by
  have e := (inc_eq (dec w i) w i).mpr ⟨nz, rfl⟩
  have h := inc_sum (dec w i) i
  rw [e, s] at h
  omega

private def fiber (r m : ℕ) (w : Box r → ℕ) :=
    (univ.filter fun p : Ω r m ↦ sizes (r := r) (m := m) p = w).card
-- Count the possible last insertion, grouped by the coordinate that grew.

private lemma fiber_law (r m : ℕ) (w : Box r → ℕ) (sw : ∑ j, w j = m) :
    fiber r m w = r.factorial * m.factorial := by
  induction m generalizing w with
  | zero =>
    have z (i : Box r) : w i = 0 := (sum_eq_zero_iff.mp sw i (mem_univ _))
    have eq : w = fun _ ↦ 0 := funext z
    subst w
    have all (p : Ω r 0) : sizes (r := r) (m := 0) p = fun _ ↦ 0 := by
      funext j
      simp [sizes, mark]
    simp [fiber, all, Fintype.card_perm]
  | succ m ih =>
    let A (p : Ω r m) := sizes (r := r) (m := m) p
    let dest (p : Ω r m) := pick (color r m p)
    have piece (p : Ω r m) (s : V r (m + 1)) :
        (if inc (A p) (dest p s) = w then (1 : ℕ) else 0) = ∑ i :
        Box r, if dest p s = i ∧ inc (A p) i = w then 1 else 0 := by
      rw [sum_eq_single (dest p s)]
      · simp
      · intro j _ ne
        simp [Ne.symm ne]
      · simp
    have row (p : Ω r m) (i : Box r) : (∑ s : V r (m + 1), if dest p s = i ∧ inc (A p) i =
        w then 1 else 0) = (if w i ≠ 0 ∧ A p = dec w i then w i else 0) := by
      by_cases e : inc (A p) i = w
      · have v := (inc_eq ..).mp e
        rw [ite_eq_left v]
        simp only [e, and_true, ← card_filter]
        apply (choices p i).trans
        change A p i + 1 = _
        rw [v.2]
        simp [dec, Nat.sub_add_cancel (Nat.pos_of_ne_zero v.1)]
      · have no := mt (inc_eq ..).mpr e
        simp [e, no]
    have col (i : Box r) : (∑ p : Ω r m, if w i ≠ 0 ∧ A p = dec w i then w i else 0) = w i *
        (r.factorial * m.factorial) := by
      by_cases h : w i = 0
      · simp [h]
      · simp_rw [show ∀ p, w i ≠ 0 ∧ A p = dec w i ↔ A p = dec w i from fun _ ↦ and_iff_right h]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        rw [show (univ.filter fun p ↦ A p = dec w i).card = fiber r m (dec w i) from rfl,
          ih _ (dec_sum w i sw h), mul_comm]
        rfl
    rw [fiber, card_filter]
    erw [← Equiv.sum_comp (Perm.decomposeFin (n := r + m)).symm (fun t ↦ if sizes (r := r) (m := m +
        1) t = w then 1 else 0)]
    rw [Fintype.sum_prod_type, sum_comm]
    change (∑ p : Ω r m, ∑ s : V r (m + 1), if sizes (r := r) (m := m + 1) (put s p) =
        w then 1 else 0) = _
    simp_rw [upd]
    change (∑ p, ∑ s, if inc (A p) (dest p s) = w then 1 else 0) = _
    have per (p : Ω r m) : (∑ s, if inc (A p) (dest p s) = w then 1 else 0) = ∑ i :
        Box r, if w i ≠ 0 ∧ A p = dec w i then w i else 0 := by
      erw [sum_congr (s₁ := univ) rfl (fun s _ ↦ piece p s), sum_comm]
      exact sum_congr rfl (fun i _ ↦ row p i)
    rw [sum_congr rfl (fun p _ ↦ per p), sum_comm, sum_congr rfl (fun i _ ↦ col i), ← sum_mul, sw,
      Nat.factorial_succ]
    ring

private def shapes (r m : ℕ) := piAntidiag (univ : Finset (Box r)) m

private lemma mem_shapes {r m} {w : Box r → ℕ} : w ∈ shapes r m ↔ ∑ j, w j = m := by
  simp [shapes, mem_piAntidiag]

private lemma stars (r m) : (shapes r m).card = (r + m).choose r := by
  classical
  rw [shapes, ← map_sym_eq_piAntidiag, card_map]
  have e : (univ : Finset (Box r)).sym m = univ :=
      eq_univ_of_forall (fun x ↦ mem_sym_iff.mpr (fun _ _ ↦ mem_univ _))
  rw [e, card_univ, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, show r + 1 +
    m - 1 = r + m by omega, ← Nat.choose_symm (show m ≤ r + m by omega), Nat.add_sub_cancel]

private def E {r m : ℕ} (F : Ω r m → ℝ) := (∑ p, F p) / (r + m).factorial

/-- **Probability of a uniform permutation event.** Every permutation of these labels
has weight $1/(r+m)!$; the marks are fixed, not drawn again for each path.

Source: Frieze–Karoński [§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489) for the model. -/
public abbrev probability {n} (P : Equiv.Perm (Fin n) → Prop) :=
  RandomPermutationExtremeDisplacements.probability n P

private lemma prE {r m : ℕ} (P : Ω r m → Prop) [DecidablePred P] :
    probability P = E (r := r) (m := m) (fun p ↦ if P p then 1 else 0) := by
  classical
  unfold probability RandomPermutationExtremeDisplacements.probability E
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- **Uniform weak composition on the path ends and the cycle box.** Each ordered
vector summing to the number of unmarked vertices has exactly $r!m!$ preimages,
including vectors with empty paths or an empty cycle box.

Source: the fibers are derived here for Frieze–Karoński's
[§21.1 permutation model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem uniform_fibers (r m : ℕ) (w : Option (Fin r) → ℕ) (hw : ∑ j, w j = m) :
    Nat.card {p : Equiv.Perm (Fin (r + m)) // sizes (r := r) (m := m) p = w} = r.factorial *
    m.factorial := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact fiber_law r m w hw

private lemma dist {r m : ℕ} (P : (Box r → ℕ) → Prop) [DecidablePred P] :
    probability (fun p : Ω r m ↦ P (sizes (r := r) (m := m) p)) =
    (((shapes r m).filter P).card : ℝ) / (r + m).choose r := by
  classical
  let S := (shapes r m).filter P
  let X := (univ : Finset (Ω r m)).filter (fun p ↦ P (sizes (r := r) (m := m) p))
  let f := sizes (r := r) (m := m)
  have union : (∑ v ∈ S, (univ.filter fun p : Ω r m ↦ f p = v).card) = X.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    apply Finset.ext
    intro p
    simp only [S, X, f, mem_filter, mem_univ, true_and, mem_shapes, size_sum]
  have h := sum_congr (s₁ := S) rfl (g := fun _ ↦ r.factorial * m.factorial) (fun v hv ↦
      fiber_law r m v (mem_shapes.mp (mem_filter.mp hv).1))
  change (∑ v ∈ S, (univ.filter fun p : Ω r m ↦ f p = v).card) = _ at h
  rw [union, sum_const, nsmul_eq_mul] at h
  have den := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + m by omega)
  rw [Nat.add_sub_cancel_left] at den
  unfold probability RandomPermutationExtremeDisplacements.probability
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (X.card : ℝ) / _ = (S.card : ℝ) / _
  rw [h, ← den]
  push_cast
  field_simp

private lemma lower_count {r m : ℕ} (a : Box r → ℕ) :
    ((shapes r m).filter (fun w ↦ ∀ i, a i ≤ w i)).card = (if (∑ i, a i) ≤ m then (r + (m - ∑ i,
    a i)).choose r else 0) := by
  classical
  let A := ∑ i, a i
  by_cases h : A ≤ m
  · rw [ite_eq_left h, ← stars]
    apply card_bij (fun w _ i ↦ w i - a i)
    · intro w hw
      obtain ⟨sw, q⟩ := mem_filter.mp hw
      rw [mem_shapes] at sw
      apply mem_shapes.mpr
      have e (i) : w i - a i + a i = w i := Nat.sub_add_cancel (q i)
      have z := sum_congr (s₁ := univ) rfl (fun i _ ↦ e i)
      rw [sum_add_distrib, sw] at z
      omega
    · intro w hw v hv eq
      funext i
      have z := congrFun eq i
      have u := (mem_filter.mp hw).2 i
      have t := (mem_filter.mp hv).2 i
      omega
    · intro w hw
      refine ⟨fun i ↦ w i + a i, mem_filter.mpr ⟨mem_shapes.mpr ?_, fun i ↦ Nat.le_add_left ..⟩, ?_⟩
      · rw [sum_add_distrib, mem_shapes.mp hw]
        omega
      · funext i
        simp
  · rw [ite_eq_right h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨sw, b⟩ := mem_filter.mp hw
    exact h ((sum_le_sum (s := univ) (fun i _ ↦ b i)).trans_eq (mem_shapes.mp sw))

private def ratio (r m d : ℕ) : ℝ :=
    if d ≤ m then ((r + (m - d)).choose r : ℝ) / (r + m).choose r else 0

private def threshold {r} (u k : ℕ) (S : Finset (Fin r)) : Box r → ℕ :=
    Option.elim' u (fun i ↦ if i ∈ S then k else 0)

private lemma shift_sum {r} (u k : ℕ) (s : Finset (Fin r)) :
    ∑ i, threshold u k s i = u + s.card * k := by
  rw [Fintype.sum_option]
  simp [threshold, sum_ite_mem]

private lemma shift_iff {r} (u k : ℕ) (s : Finset (Fin r)) (w : Box r → ℕ) :
    (∀ i, threshold u k s i ≤ w i) ↔ u ≤ w none ∧ ∀ i ∈ s, k ≤ w (some i) := by
  rw [Option.forall]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa [threshold, hi] using h i
  · intro h i
    by_cases hi : i ∈ s <;> simp [threshold, hi, h]

private lemma specified {r m} (u k : ℕ) (s : Finset (Fin r)) :
    probability (fun p : Ω r m ↦ u ≤ sizes (r := r) (m := m) p none ∧ ∀ i ∈ s, k ≤ sizes (r :=
    r) (m := m) p (some i)) = ratio r m (u + s.card * k) := by
  have e := dist (r := r) (m := m) (fun w ↦ ∀ j, threshold u k s j ≤ w j)
  rw [lower_count, shift_sum] at e
  have same (p : Ω r m) := shift_iff u k s (sizes (r := r) (m := m) p)
  rw [show (fun p : Ω r m ↦ u ≤ sizes (r := r) (m := m) p none ∧ ∀ i ∈ s, k ≤ sizes (r := r) (m :=
    m) p (some i)) = _ from funext (fun p ↦ propext (same p).symm), e, ratio]
  split_ifs <;> simp

/-- **Long paths.** Count marked ends whose directed path has at least $k$ edges.

Source: derived here for Frieze–Karoński
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
@[expose] public def longCount {r m} (k : ℕ) (p : Equiv.Perm (Fin (r + m))) :=
    (univ.filter fun b : Fin r ↦ k ≤ sizes (r := r) (m := m) p (some b)).card

private def mixed (r m k u h : ℕ) := ((r.choose h) : ℝ) * ratio r m (u + h * k)

private lemma moment {r m} (k u h : ℕ) :
    E (fun p : Ω r m ↦ if u ≤ sizes (r := r) (m :=
    m) p none then ((longCount k p).choose h : ℝ) else 0) = mixed r m k u h := by
  classical
  let A (p : Ω r m) := univ.filter (fun i : Fin r ↦ k ≤ sizes (r := r) (m := m) p (some i))
  let sets := (univ : Finset (Fin r)).powersetCard h
  have count (p : Ω r m) : (if u ≤ sizes (r := r) (m :=
      m) p none then ((longCount k p).choose h :
      ℝ) else 0) = ∑ s ∈ sets, if u ≤ sizes (r := r) (m := m) p none ∧ ∀ i ∈ s, k ≤ sizes (r :=
      r) (m := m) p (some i) then 1 else 0 := by
    have eq : sets.filter (fun s ↦ ∀ i ∈ s, k ≤ sizes (r := r) (m := m) p (some i)) =
        (A p).powersetCard h := by
      apply Finset.ext
      intro s
      simp [sets, A, mem_powersetCard, subset_iff]
      tauto
    by_cases b : u ≤ sizes (r := r) (m := m) p none <;> simp [b, eq, A, longCount,
        card_powersetCard]
  unfold E
  simp_rw [count]
  rw [sum_comm, sum_div]
  have row (s : Finset (Fin r)) (hs : s ∈ sets) :
      (∑ p : Ω r m, if u ≤ sizes (r := r) (m := m) p none ∧ ∀ i ∈ s, k ≤ sizes (r := r) (m :=
      m) p (some i) then (1 : ℝ) else 0) / (r + m).factorial = ratio r m (u + h * k) := by
    change E _ = _
    rw [← prE, specified, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  simp [sets, mixed, card_powersetCard]

-- Sampling d slots without replacement differs from sampling with replacement
-- by a factor between 1 - d²/n and 1. This bound suffices even for growing thresholds.
private def distinct (n d : ℕ) : ℝ := (n.descFactorial d : ℝ) / (n : ℝ) ^ d

private lemma distinct_bounds {n d : ℕ} (n0 : 0 < n) (fit : d ≤ n) :
    1 - (d : ℝ) ^ 2 / n ≤ distinct n d ∧ distinct n d ≤ 1 := by
  have N : 0 < (n : ℝ) := by
    exact_mod_cast n0
  induction d with
  | zero =>
    simp [distinct]
  | succ d ih =>
    have eq : distinct n (d + 1) = distinct n d * (1 - (d : ℝ) / n) := by
      unfold distinct
      rw [Nat.descFactorial_succ, pow_succ]
      push_cast [Nat.cast_sub (by omega : d ≤ n)]
      field_simp
    rw [eq]
    obtain ⟨lo, hi⟩ := ih (by omega)
    have f : 0 ≤ 1 - (d : ℝ) / n := by
      have t : (d : ℝ) ≤ n := by
        exact_mod_cast (show d ≤ n by omega)
      linarith [(div_le_one N).mpr t]
    have c := mul_le_mul_of_nonneg_right lo f
    have g := mul_le_mul_of_nonneg_right hi f
    constructor
    · apply le_trans _ c
      push_cast
      field_simp
      have pos := Nat.cast_nonneg (α := ℝ) d
      nlinarith [sq_nonneg (d : ℝ), mul_nonneg N.le pos, pow_nonneg pos 3]
    · apply g.trans
      rw [one_mul]
      have pos : 0 ≤ (d : ℝ) / n := by
        positivity
      linarith

private lemma ratio_eq {r m d : ℕ} (h : d ≤ m) (m0 : 0 < m) :
    ratio r m d = ((m : ℝ) / (r + m : ℝ)) ^ d * (distinct m d / distinct (r + m) d) := by
  let N := r + m
  have le : d ≤ N := by
    dsimp [N]
    omega
  have cross : (r + (m - d)).choose r * N.descFactorial d = (r + m).choose r *
      m.descFactorial d := by
    have a := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + (m - d) by omega)
    rw [Nat.add_sub_cancel_left] at a
    have b := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + m by omega)
    rw [Nat.add_sub_cancel_left] at b
    have c := Nat.factorial_mul_descFactorial le
    have e : N - d = r + (m - d) := by
      dsimp [N]
      omega
    rw [e, ← a] at c
    have f := Nat.factorial_mul_descFactorial h
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (m - d)))
    calc
      _ = N.factorial := by
        rw [← c]
        ring
      _ = _ := by
        dsimp [N]
        rw [← b, ← f]
        ring
  have eq : (((r + (m - d)).choose r : ℝ)) * (N.descFactorial d : ℝ) = ((r + m).choose r : ℝ) *
      (m.descFactorial d : ℝ) := by
    exact_mod_cast cross
  have M : (m : ℝ) ≠ 0 := by
    positivity
  have nz : (r + m : ℝ) ≠ 0 := by
    positivity
  have ch : (0 : ℝ) < (r + m).choose r := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ r + m)
  have df : (0 : ℝ) < N.descFactorial d := by
    exact_mod_cast Nat.descFactorial_pos.mpr le
  unfold ratio distinct
  rw [ite_eq_left h]
  change _ / _ = _ ^ d * ((_ / _) / ((N.descFactorial d : ℝ) / (N : ℝ) ^ d))
  have nc : (N : ℝ) = r + m := by
    dsimp [N]
    push_cast
    rfl
  rw [nc, div_pow]
  field_simp [pow_ne_zero d nz, pow_ne_zero d M]
  exact eq

private lemma limits {r m k : ℕ → ℕ} {p a : ℝ} (hp : 0 < p) (p1 : p < 1) (ha : 0 < a)
    (top : Tendsto (fun n ↦ r n + m n) atTop atTop)
    (dens : Tendsto (fun n ↦ (r n : ℝ) / (r n + m n : ℝ)) atTop (𝓝 p))
    (rare : Tendsto (fun n ↦ (r n : ℝ) * ((m n : ℝ) / (r n + m n : ℝ)) ^ k n) atTop (𝓝 a))
    (u h : ℕ) : Tendsto (fun n ↦
    mixed (r n) (m n) (k n) u h) atTop (𝓝 ((1 - p) ^ u * a ^ h / h.factorial)) := by
  let N (n : ℕ) := r n + m n
  let q (n : ℕ) := (m n : ℝ) / (r n + m n : ℝ)
  let d (n : ℕ) := u + h * k n
  have nt : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp top
  have ev : ∀ᶠ n in atTop, 0 < (r n + m n : ℝ) := by
    filter_upwards [nt.eventually_gt_atTop 0] with n hn
    simpa [N] using hn
  have qlim : Tendsto q atTop (𝓝 (1 - p)) := by
    apply ((tendsto_const_nhds (x := (1 : ℝ))).sub dens).congr'
    filter_upwards [ev] with n hn
    unfold q
    field_simp
    ring
  have qpos : 0 < 1 - p := by
    linarith
  have rt : Tendsto (fun n ↦ (r n : ℝ)) atTop atTop := by
    apply (dens.pos_mul_atTop hp nt).congr'
    filter_upwards [ev] with n hn
    change (_ / _) * (N n : ℝ) = _
    simp [N, hn.ne']
  have mt : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := by
    apply (qlim.pos_mul_atTop qpos nt).congr'
    filter_upwards [ev] with n hn
    change (_ / _) * (N n : ℝ) = _
    simp [N, hn.ne']
  have ktop : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    let t := (1 - p) / 2
    have t0 : 0 < t := by
      dsimp [t]
      linarith
    have lower := rt.atTop_mul_const (pow_pos t0 b)
    filter_upwards [lower.eventually_gt_atTop (a + 1), qlim.eventually_const_lt
        (show t < 1 - p by dsimp [t]; linarith), rare.eventually_lt_const (show a < a +
        1 by linarith)] with n huge near small
    by_contra! bad
    have pw := pow_le_pow_of_le_one t0.le (show t ≤ 1 by dsimp [t]; linarith) bad.le
    have pw2 := pow_le_pow_left₀ t0.le near.le (k n)
    have z := mul_le_mul_of_nonneg_left (pw.trans pw2) (Nat.cast_nonneg (r n) : (0 : ℝ) ≤ r n)
    change (r n : ℝ) * q n ^ (k n) < _ at small
    linarith
  let b := 1 - p / 2
  have b0 : 0 ≤ b := by
    dsimp [b]
    linarith
  have b1 : b < 1 := by
    dsimp [b]
    linarith
  have decay : Tendsto (fun n ↦ (k n : ℝ) ^ 2 * q n ^ (k n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n ↦
        by dsimp [q]; positivity)) _ ((tendsto_pow_const_mul_const_pow_of_lt_one 2 b0 b1).comp ktop)
    filter_upwards [qlim.eventually_lt_const (show 1 - p < b by dsimp [b]; linarith)] with n hn
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [q]; positivity) hn.le _)
        (sq_nonneg _)
  have k2r : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / r n) atTop (𝓝 0) := by
    have z := decay.div rare ha.ne'
    rw [zero_div] at z
    apply z.congr'
    filter_upwards [qlim.eventually_const_lt qpos, rt.eventually_gt_atTop 0] with n qn rn
    change _ * q n ^ _ / (_ * q n ^ _) = _
    field_simp
  have k2m : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / m n) atTop (𝓝 0) := by
    have z := k2r.mul (dens.div qlim qpos.ne')
    rw [zero_mul] at z
    apply z.congr'
    filter_upwards [ev, rt.eventually_gt_atTop 0, mt.eventually_gt_atTop 0] with n nn rr mm
    dsimp only [q, Pi.div_apply]
    field_simp
  have dsmall (f : ℕ → ℕ) (ft : Tendsto (fun n ↦ (f n : ℝ)) atTop atTop) (kf : Tendsto (fun n ↦
      (k n : ℝ) ^ 2 / f n) atTop (𝓝 0)) : Tendsto (fun n ↦ (d n : ℝ) ^ 2 / f n) atTop (𝓝 0) := by
    have inv := tendsto_inv_atTop_zero.comp ft
    have z := (inv.const_mul (2 * (u : ℝ) ^ 2)).add (kf.const_mul (2 * (h : ℝ) ^ 2))
    norm_num at z
    apply squeeze_zero' (Eventually.of_forall (fun n ↦ by positivity)) _ z
    filter_upwards [ft.eventually_gt_atTop 0] with n hn
    dsimp only [d]
    push_cast
    field_simp
    nlinarith only [sq_nonneg ((u : ℝ) - h * k n)]
  have k2N : Tendsto (fun n ↦ (k n : ℝ) ^ 2 / N n) atTop (𝓝 0) := by
    have z := k2r.mul dens
    rw [zero_mul] at z
    apply z.congr'
    filter_upwards [ev, rt.eventually_gt_atTop 0] with n nn rr
    dsimp only [N]
    push_cast
    field_simp
  have dm := dsmall m mt k2m
  have dN := dsmall N nt k2N
  have fact (f : ℕ → ℕ) (ft : Tendsto (fun n ↦ (f n : ℝ)) atTop atTop) (small : Tendsto (fun n ↦
      (d n : ℝ) ^ 2 / f n) atTop (𝓝 0)) : Tendsto (fun n ↦ distinct (f n) (d n)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, d n ≤ f n := by
    have ok : ∀ᶠ n in atTop, d n ≤ f n ∧ 0 < f n := by
      filter_upwards [ft.eventually_gt_atTop 0, small.eventually_lt_const zero_lt_one] with n pos s
      have z := (div_lt_iff₀ pos).mp s
      have a : (d n : ℝ) ≤ f n := by
        by_contra! h
        nlinarith only [z, h, show (d n : ℝ) ≤ (d n : ℝ) ^ 2 by exact_mod_cast (show d n ≤
            d n ^ 2 by nlinarith)]
      exact ⟨by exact_mod_cast a, by exact_mod_cast pos⟩
    refine ⟨?_, ok.mono (fun _ h ↦ h.1)⟩
    have lo := (tendsto_const_nhds (x := (1 : ℝ))).sub small
    rw [sub_zero] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _ _ <;>
        filter_upwards [ok] with n h
    · exact (distinct_bounds h.2 h.1).1
    · exact (distinct_bounds h.2 h.1).2
  obtain ⟨fM, fit⟩ := fact m mt dm
  have fN := (fact N nt dN).1
  have rr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [rt.eventually_ge_atTop (l : ℝ)] with n hn
    exact_mod_cast hn
  have coef : Tendsto (fun n ↦ ((r n).choose h : ℝ) / (r n : ℝ) ^ h) atTop (𝓝 (1 /
      h.factorial : ℝ)) := by
    have zz : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / n)) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn; field_simp)
    have v := (ProbabilityTheory.tendsto_choose_mul_pow_atTop h zz).comp rr
    simpa [Function.comp_def, div_eq_mul_inv, one_div, inv_pow] using v
  have prod := (((coef.mul (rare.pow h)).mul (qlim.pow u)).mul (fM.div fN one_ne_zero))
  rw [div_self one_ne_zero, mul_one, show 1 / (h.factorial : ℝ) * a ^ h * (1 - p) ^ u =
    (1 - p) ^ u * a ^ h / h.factorial by ring] at prod
  apply prod.congr'
  filter_upwards [fit, mt.eventually_gt_atTop 0, rt.eventually_gt_atTop 0] with n hn mm rn
  unfold mixed
  rw [ratio_eq hn (by exact_mod_cast mm)]
  change (((r n).choose h : ℝ) / (r n : ℝ) ^ h * ((r n : ℝ) * q n ^ (k n)) ^ h * q n ^ u) *
      (distinct (m n) (d n) / distinct (N n) (d n)) = _
  change _ = ((r n).choose h : ℝ) * (q n ^ (u + h * k n) * (distinct (m n) (d n) /
      distinct (N n) (d n)))
  rw [pow_add, Nat.mul_comm h _, pow_mul, mul_pow]
  field_simp
-- Shift the alternating binomial sieve by j to obtain two-sided bounds on a single atom.

private def sieve (r m x : ℕ) : ℝ :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * x.choose (r + j)

private lemma sieve_bound (r m x : ℕ) :
    sieve r (2 * m + 1) x ≤ (if x = r then 1 else 0) ∧ (if x = r then 1 else 0) ≤ sieve r (2 *
    m) x := by
  have fact (t : ℕ) : sieve r t x = x.choose r * ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j *
      (x - r).choose j := by
    unfold sieve
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have e := Nat.choose_mul (n := x) (k := r + j) (s := r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    have g := congrArg Nat.cast (α := ℕ) (β := ℝ) e
    push_cast at g
    linear_combination (-1 : ℝ) ^ j * g
  rw [fact, fact]
  rcases lt_trichotomy x r with h | rfl | h
  · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [sum_range_succ', Nat.choose_zero_succ]
  · have step (j : ℕ) : (∑ t ∈ range (j + 1), (-1 : ℝ) ^ t * (x - r).choose t) = (-1 : ℝ) ^ j *
        (x - r - 1).choose j := by
      have eq : x - r = (x - r - 1) + 1 := by
        omega
      nth_rw 1 [eq]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := x - r - 1) (m := j))
    rw [step, step, ite_eq_right (Ne.symm h.ne)]
    simp only [pow_add, pow_mul, even_two, Even.neg_pow, one_pow, pow_one, mul_neg, mul_one,
      neg_mul, one_mul, Left.neg_nonpos_iff]
    constructor <;> positivity


private def part (r m k u j b : ℕ) :=
    ∑ i ∈ range (b + 1), (-1 : ℝ) ^ i * (j + i).choose j * mixed r m k u (j + i)

private def survival (r m k u j : ℕ) :=
    probability (fun p : Ω r m ↦ u ≤ sizes (r := r) (m := m) p none ∧ longCount k p = j)

private lemma sieve_limits (r m k u j b : ℕ) :
    part r m k u j (2 * b + 1) ≤ survival r m k u j ∧ survival r m k u j ≤ part r m k u j (2 *
    b) := by
  let X (p : Ω r m) := longCount k p
  let ok (p : Ω r m) := u ≤ sizes (r := r) (m := m) p none
  have ex (l : ℕ) : part r m k u j l = E (fun p : Ω r m ↦ if ok p then sieve j l (X p) else 0) := by
    unfold part
    have row (i : ℕ) : (-1 : ℝ) ^ i * (j + i).choose j * mixed r m k u (j + i) = E (fun p : Ω r m ↦
        if ok p then (-1 : ℝ) ^ i * (j + i).choose j * (X p).choose (j + i) else 0) := by
      rw [← moment]
      unfold E
      rw [← mul_div_assoc, mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      by_cases e : ok p <;> simp [ok, X] at e ⊢
    rw [sum_congr rfl (fun i _ ↦ row i)]
    unfold E
    rw [← sum_div, sum_comm]
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases e : ok p <;> simp [e, sieve]
  rw [ex, ex, survival, prE]
  unfold E
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> apply sum_le_sum <;>
      intro p _ <;> by_cases h : ok p
  · change _ ≤ (if ok p ∧ X p = j then 1 else 0)
    simpa only [h, true_and, ite_true] using (sieve_bound j b (X p)).1
  · change _ ≤ (if ok p ∧ X p = j then 1 else 0)
    simp [h]
  · change (if ok p ∧ X p = j then 1 else 0) ≤ _
    simpa only [h, true_and, ite_true] using (sieve_bound j b (X p)).2
  · change (if ok p ∧ X p = j then 1 else 0) ≤ _
    simp [h]

private lemma survival_lim {r m k : ℕ → ℕ} {p a : ℝ} (hp : 0 < p) (p1 : p < 1) (ha : 0 < a)
    (top : Tendsto (fun n ↦ r n + m n) atTop atTop)
    (dens : Tendsto (fun n ↦ (r n : ℝ) / (r n + m n : ℝ)) atTop (𝓝 p))
    (rare : Tendsto (fun n ↦ (r n : ℝ) * ((m n : ℝ) / (r n + m n : ℝ)) ^ k n) atTop (𝓝 a))
    (u j : ℕ) : Tendsto (fun n ↦
    survival (r n) (m n) (k n) u j) atTop (𝓝 ((1 - p) ^ u * Real.exp (-a) * a ^ j /
    j.factorial)) := by
  let C := (1 - p) ^ u * a ^ j / (j.factorial : ℝ)
  let P (b : ℕ) := C * ∑ i ∈ range b, (-a) ^ i / i.factorial
  have lim : Tendsto P atTop (𝓝 ((1 - p) ^ u * Real.exp (-a) * a ^ j / j.factorial)) := by
    have z := (NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat.const_mul C
    rw [← Real.exp_eq_exp_ℝ] at z
    have eq : C * Real.exp (-a) = (1 - p) ^ u * Real.exp (-a) * a ^ j / j.factorial := by
      unfold C
      ring
    rw [← eq]
    exact z
  have fixed (b) : Tendsto (fun n ↦ part (r n) (m n) (k n) u j b) atTop (𝓝 (P (b + 1))) := by
    unfold part P
    rw [mul_sum]
    apply tendsto_finsetSum
    intro i _
    have z := (limits hp p1 ha top dens rare u (j + i)).const_mul ((-1 : ℝ) ^ i * (j + i).choose j)
    convert z using 1
    unfold C
    have h := Nat.choose_mul_factorial_mul_factorial (n := j + i) (k := j) (by omega)
    rw [Nat.add_sub_cancel_left] at h
    have eq : ((j + i).choose j : ℝ) * j.factorial * i.factorial = (j + i).factorial := by
      exact_mod_cast h
    rw [← eq, pow_add, neg_pow]
    field_simp [(show (0 : ℝ) < (j + i).choose j by exact_mod_cast Nat.choose_pos (by omega : j ≤
        j + i)).ne']
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_order.mp lim).1 z hz)
    filter_upwards [(tendsto_order.mp (fixed (2 * b + 1))).1 z (hb _ (by omega))] with n hn
    exact hn.trans_le (sieve_limits ..).1
  · intro z hz
    obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_order.mp lim).2 z hz)
    filter_upwards [(tendsto_order.mp (fixed (2 * b))).2 z (hb _ (by omega))] with n hn
    exact (sieve_limits ..).2.trans_lt hn

private lemma diff_surv (r m k u j : ℕ) :
    probability (fun p : Ω r m ↦ sizes (r := r) (m := m) p none = u ∧ longCount k p = j) =
    survival r m k u j - survival r m k (u + 1) j := by
  rw [survival, survival, prE, prE, prE]
  unfold E
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases eq : longCount k p = j <;> simp only [eq, and_true, and_false, ite_false, sub_self]
  split_ifs <;> first | omega | norm_num

/-- **Joint geometric and Poisson law along threshold sequences.** Let $r/N\to p$ with
$0 < p < 1$, and $r(1-r/N)^k\to a>0$, where $N=r+m\to\infty$. Then the number of vertices
on uncut cycles and the number of paths of length at least $k$ have the product limit
shown below. Thresholds are integers: no claim about a nonlattice Gumbel limit is made.

Source: the limit is derived here for the uniform permutation model of Frieze–Karoński,
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem joint_limit {r m k : ℕ → ℕ} {p a : ℝ} (hp : 0 < p) (p1 : p < 1) (ha : 0 < a)
    (top : Tendsto (fun n ↦ r n + m n) atTop atTop)
    (dens : Tendsto (fun n ↦ (r n : ℝ) / (r n + m n : ℝ)) atTop (𝓝 p))
    (rare : Tendsto (fun n ↦ (r n : ℝ) * ((m n : ℝ) / (r n + m n : ℝ)) ^ k n) atTop (𝓝 a))
    (u j : ℕ) :
    Tendsto (fun n ↦ probability (fun f : Equiv.Perm (Fin (r n + m n)) ↦
      sizes (r := r n) (m := m n) f none = u ∧ longCount (k n) f = j)) atTop
      (𝓝 (p * (1 - p) ^ u * Real.exp (-a) * a ^ j / j.factorial)) := by
  have z := (survival_lim hp p1 ha top dens rare u j).sub
    (survival_lim hp p1 ha top dens rare (u + 1) j)
  rw [show (1 - p) ^ u * Real.exp (-a) * a ^ j / j.factorial - (1 - p) ^ (u + 1) * Real.exp (-a) *
    a ^ j / j.factorial = p * (1 - p) ^ u * Real.exp (-a) * a ^ j /
    j.factorial by rw [pow_succ]; ring] at z
  simpa only [diff_surv] using z

/-- **Longest-path threshold.** At the same admissible thresholds, the probability
that all marked paths have fewer than $k$ edges tends to $e^{-a}$.

Source: derived here for Frieze–Karoński
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem longest_limit {r m k : ℕ → ℕ} {p a : ℝ} (hp : 0 < p) (p1 : p < 1) (ha : 0 < a)
    (top : Tendsto (fun n ↦ r n + m n) atTop atTop)
    (dens : Tendsto (fun n ↦ (r n : ℝ) / (r n + m n : ℝ)) atTop (𝓝 p))
    (rare : Tendsto (fun n ↦ (r n : ℝ) * ((m n : ℝ) / (r n + m n : ℝ)) ^ k n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ probability (fun f : Equiv.Perm (Fin (r n + m n)) ↦ ∀ i : Fin (r n),
        sizes (r := r n) (m := m n) f (some i) < k n)) atTop (𝓝 (Real.exp (-a))) := by
  have h := survival_lim hp p1 ha top dens rare 0 0
  norm_num at h
  apply h.congr'
  filter_upwards with n
  unfold survival
  congr 1
  funext f
  apply propext
  simp [longCount, card_eq_zero, eq_empty_iff_forall_notMem]

private lemma no_future {r m} (p : Ω r m) (v : V r m) :
    color r m p v = none ↔ ∀ j : ℕ, mark r m (p^[j] v) = none := by
  constructor
  · intro h j
    have unm (x) (c : color r m p x = none) : mark r m x = none := by
      cases eq : mark r m x with
      | none =>
        rfl
      | some i =>
        rw [marked.mp eq, color_tip] at c
        contradiction
    apply unm
    induction j with
    | zero =>
      exact h
    | succ j ih =>
      rw [iterate_succ_apply']
      exact (arc_color p (show arc r m p (p^[j] v) (p (p^[j] v)) from ⟨unm _ ih,
          rfl⟩)).symm.trans ih
  · intro h
    cases eq : color r m p v with
    | none =>
      rfl
    | some i =>
      have path := (reaches p v i).mp eq
      have hit (a b) (w : ReflTransGen (arc r m p) a b) : ∃ j : ℕ, p^[j] a = b := by
        induction w with
        | refl =>
          exact ⟨0, rfl⟩
        | tail _ ed ih =>
          obtain ⟨j, rfl⟩ := ih
          exact ⟨j + 1, (iterate_succ_apply' ..).trans ed.2⟩
      obtain ⟨j, e⟩ := hit _ _ path
      have a := h j
      rw [e, mark_tip] at a
      contradiction

private lemma cycle_iff {r m} (p : Ω r m) (v : V r m) :
    color r m p v = none ↔ ∃ t : ℕ, 0 < t ∧ p^[t] v = v ∧ ∀ j < t, mark r m (p^[j] v) = none := by
  rw [no_future]
  constructor
  · intro h
    refine ⟨orderOf p, orderOf_pos p, ?_, fun j _ ↦ h j⟩
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  · rintro ⟨t, ht, e, h⟩ j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases lt : j < t
      · exact h _ lt
      have eq : p^[j] v = p^[j - t] v := by
        conv_lhs => rw [show j = (j - t) + t by omega, iterate_add_apply, e]
      rw [eq]
      exact ih _ (by omega)

/-- **Vertices of the uncut cycles.** A label counts in the cycle box precisely if
it returns to itself after a positive number of steps without traversing a deleted
arc. Loops of unmarked vertices are included.

Source: derived here for the uniform model of Frieze–Karoński,
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem cycle_census {r m} (p : Equiv.Perm (Fin (r + m))) :
    sizes (r := r) (m := m) p none = Nat.card {v : Fin (r + m) // ∃ t : ℕ, 0 < t ∧ p^[t] v = v ∧
    ∀ j < t, mark r m (p^[j] v) = none} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold sizes
  apply congrArg Finset.card
  apply filter_congr
  intro v _
  rw [← cycle_iff]
  exact and_iff_right_of_imp (fun c ↦ (no_future p v).mp c 0)

/-- **Length of the path ending at a mark.** Count the unmarked predecessors that
reach this end along retained directed arcs. Different ends have disjoint sets of
predecessors; indegree and outdegree are at most one.

Source: derived here for Frieze–Karoński's
[§21.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem path_census {r m} (p : Equiv.Perm (Fin (r + m))) (b : Fin r) :
    sizes (r := r) (m := m) p (some b) = Nat.card {v : Fin (r + m) // mark r m v = none ∧ ∃ z,
    mark r m z = some b ∧ ReflTransGen (arc r m p) v z} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold sizes
  apply congrArg Finset.card
  apply filter_congr
  intro v _
  simp [marked, reaches]

/-- **Exact mixed binomial moment.** Requiring $u$ vertices in the cycle box and
$k$ unmarked vertices at each of $h$ chosen ends uses $u+hk$ places. The result is
zero if there are not enough unmarked vertices. Choices of ends are unordered.

Source: derived here for Frieze–Karoński
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem mixed_moment (r m k u h : ℕ) :
    (∑ p : Equiv.Perm (Fin (r + m)),
      if u ≤ sizes (r := r) (m := m) p none then ((longCount k p).choose h : ℝ) else 0) /
      ((r + m).factorial : ℝ) = (r.choose h : ℝ) *
        (if u + h * k ≤ m then ((r + (m - (u + h * k))).choose r : ℝ) / (r + m).choose r else 0) :=
  moment k u h

/-- **Finite atom sieve.** Retaining terms through index $2r$ in the shifted
binomial-moment inversion gives the exact probability of $j$ long paths together
with at least $u$ cycle vertices. Higher terms are zero, not an independence approximation.

Source: derived here from the
[§21.1 permutation model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489)
of Frieze–Karoński. -/
public theorem finite_atom (r m k u j : ℕ) :
    probability (fun p : Equiv.Perm (Fin (r + m)) ↦
      u ≤ sizes (r := r) (m := m) p none ∧ longCount k p = j) =
        ∑ i ∈ range (2 * r + 1), (-1 : ℝ) ^ i * (j + i).choose j * ((r.choose (j + i) : ℝ) *
          (if u + (j + i) * k ≤ m then
            ((r + (m - (u + (j + i) * k))).choose r : ℝ) / (r + m).choose r else 0)) := by
  change survival r m k u j = part r m k u j (2 * r)
  obtain ⟨a, b⟩ := sieve_limits r m k u j r
  apply le_antisymm b
  have eq : part r m k u j (2 * r + 1) = part r m k u j (2 * r) := by
    unfold part
    rw [sum_range_succ]
    simp [mixed, Nat.choose_eq_zero_of_lt (by omega : r < j + (2 * r + 1))]
  rwa [eq] at a

/-- **Probability of a specified vector.** Once its entries sum to $m$, a joint
size vector has probability $1/\binom{r+m}{r}$, including all boundary cases.

Source: derived here from Frieze–Karoński
[§21.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem vector_probability (r m : ℕ) (w : Option (Fin r) → ℕ) (hw : ∑ i, w i = m) :
    probability (fun p : Equiv.Perm (Fin (r + m)) ↦ sizes (r := r) (m := m) p = w) = 1 / ((r +
    m).choose r : ℝ) := by
  classical
  apply (dist (r := r) (m := m) (fun x ↦ x = w)).trans
  rw [filter_eq']
  simp [mem_shapes.mpr hw]

/-- **Conservation of unmarked vertices.** The path lengths plus the number of cyclic
vertices account for all $m$ unmarked labels, including when some parts are zero.

Source: derived here for Frieze–Karoński's
[§21.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem total_size {r m} (p : Equiv.Perm (Fin (r + m))) :
    ∑ i, sizes (r := r) (m := m) p i = m := size_sum p

/-- **Survival law for the cyclic size.** The cycle box has at least $u$ vertices
with this probability, counting uncut loops just like vertices on longer uncut cycles.

Source: derived here for the [§21.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489)
of Frieze–Karoński. -/
public theorem cycle_survival (r m u : ℕ) :
    probability (fun p : Equiv.Perm (Fin (r + m)) ↦ u ≤ sizes (r := r) (m := m) p none) =
      if u ≤ m then ((r + (m - u)).choose r : ℝ) / (r + m).choose r else 0 := by
  simpa [ratio] using specified (r := r) (m := m) u 0 ∅

/-- **Joint atoms by finite differences.** Subtract two consecutive finite atom
sieves to count an exact cyclic size rather than a lower bound on that size.

Source: derived here for Frieze–Karoński's
[§21.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=489). -/
public theorem joint_atom (r m k u j : ℕ) :
    probability (fun p : Equiv.Perm (Fin (r + m)) ↦
      sizes (r := r) (m := m) p none = u ∧ longCount k p = j) =
      probability (fun p : Equiv.Perm (Fin (r + m)) ↦
        u ≤ sizes (r := r) (m := m) p none ∧ longCount k p = j) -
      probability (fun p : Equiv.Perm (Fin (r + m)) ↦
        u + 1 ≤ sizes (r := r) (m := m) p none ∧ longCount k p = j) := diff_surv r m k u j

end MathlibExt.Probability.MarkedPermutationPaths
