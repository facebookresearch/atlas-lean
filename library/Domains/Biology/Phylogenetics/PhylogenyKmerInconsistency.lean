/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Domains.Biology.Phylogenetics.TwoStateRateMLE
import MathlibExt.InformationTheory.MeasurePinsker
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Statistical inconsistency of whole-sequence k-mer counts

`WantedExt.Biology.PhylogenyKmerInconsistencyWanted.statisticalInconsistency` gives two
positive-length binary trees on any number of leaves at least three. Exchanging the first two
labels changes their rooted clades and their CFN column laws. For each fixed word length,
including zero, the count laws have total variation bounded away from its maximum. Every
randomized estimator based on these counts has a uniform positive worst-case error bound.

The proof counts local substitutions in alignments. On a set of probability at least one half,
each column word of a fixed length has a count that differs from its mean by at most a constant
times the square root of the number of windows. A sequence of substitutions of this order
exchanges two rows of the count vector. Comparing the probability masses before and after each
substitution gives a bound independent of the alignment length.
-/

@[expose] public section

namespace WantedExt.Biology.PhylogenyKmerInconsistencyWanted

open Cslib.Bioinformatics.Phylogenetics
open Cslib.Bioinformatics.Assembly.DeBruijn
open MeasureTheory
open scoped ENNReal

/-- Leaf labels, with multiplicity, in traversal order. -/
def leafLabels {n : ℕ} : BranchLengthTree (Fin n) → List (Fin n)
  | .leaf i => [i]
  | .node _ l _ r => leafLabels l ++ leafLabels r

/-- The labeled rooted topology, represented by its clades (the leaf-label sets of its
subtrees); child order and branch lengths are discarded. -/
def rootedClades {n : ℕ} : BranchLengthTree (Fin n) → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node _ l _ r =>
      insert ((leafLabels l ++ leafLabels r).toFinset) (rootedClades l ∪ rootedClades r)

/-- The rate-one binary CFN generator. -/
def cfnRate : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then -1 else 1

/-- Whole-sequence overlapping `k`-mer counts at every leaf of an alignment `a` with `m` sites
(`a j i` is the state of leaf `i` at site `j`): for each leaf `i` and word `w` of length `k`, the
number of start positions at which `w` occurs in the sequence of leaf `i`. For `k = 0`, the sole
word is empty and its count is `m + 1`; for `m < k`, all counts are zero. -/
def wholeCounts {n m : ℕ} (k : ℕ) (a : Fin m → Fin n → Fin 2) :
    Fin n → (Fin k → Fin 2) → ℕ :=
  fun i w => (kmers k (List.ofFn fun j => a j i)).count (List.ofFn w)

/-- Joint law of the leaf count vectors under CFN, for positive branch lengths and leaves
labelled by each element of `Fin n` exactly once (`leafLabels T` a permutation of `Fin n`).
Felsenstein's column likelihood uses a uniform root state and independent rate-one edge
processes; the product gives independent sites. The finite sum pushes the alignment law
forward to whole-sequence counts. -/
noncomputable def countLaw {n : ℕ} (T : BranchLengthTree (Fin n)) (k m : ℕ) :
    Measure (Fin n → (Fin k → Fin 2) → ℕ) :=
  ∑ a : Fin m → Fin n → Fin 2,
    (∏ j : Fin m, ENNReal.ofReal (T.columnLik cfnRate (fun _ => 1 / 2) (a j))) •
      Measure.dirac (wholeCounts k a)

/-- The probability, under the count law `countLaw T k m` of the tree `T`, that the estimator,
given the leaf count vectors, outputs the clade set `rootedClades T` of `T`. Randomized estimators
are allowed (the output is a probability mass function on clade sets); deterministic estimators
are included as point-mass outputs. It is a probability when the count law is a probability
measure. -/
noncomputable def successProbability {n : ℕ} (T : BranchLengthTree (Fin n)) (k m : ℕ)
    (estimator : (Fin n → (Fin k → Fin 2) → ℕ) → PMF (Finset (Finset (Fin n)))) : ℝ :=
  (∫⁻ x, estimator x (rootedClades T) ∂countLaw T k m).toReal

end WantedExt.Biology.PhylogenyKmerInconsistencyWanted

end

namespace WantedExt.Biology.PhylogenyKmerInconsistencyWanted

open Cslib.Bioinformatics.Assembly.DeBruijn
open Cslib.Bioinformatics.Phylogenetics MeasureTheory
open scoped ENNReal

noncomputable section

open Finset

private structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1

namespace Law

variable {A : Type} [Fintype A] (P : Law A)

private def wt (s : List A) : ℝ := (s.map P.p).prod

private def E (m : ℕ) (f : List A → ℝ) : ℝ :=
  ∑ a : Fin m → A, P.wt (List.ofFn a) * f (List.ofFn a)

private lemma positive (s : List A) : 0 < P.wt s := by
  induction s with
  | nil => simp [wt]
  | cons a s ih => simpa [wt] using mul_pos (P.pos a) ih

private lemma succ (m : ℕ) (f : List A → ℝ) :
    P.E (m + 1) f = ∑ a, P.p a * P.E m (fun x => f (a :: x)) := by
  rw [E, ← (Fin.consEquiv (fun _ : Fin (m + 1) => A)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ, E, wt, mul_sum, mul_assoc]

private lemma one (m : ℕ) : P.E m (fun _ => 1) = 1 := by
  induction m with
  | zero => simp [E, wt]
  | succ m ih => rw [succ]; simp [ih, P.total]

private lemma mono {m : ℕ} {f g : List A → ℝ} (h : ∀ s, f s ≤ g s) :
    P.E m f ≤ P.E m g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (P.positive _).le

private lemma split (n m : ℕ) (f : List A → ℝ) :
    P.E (n + m) f = P.E n (fun s => P.E m (fun t => f (s ++ t))) := by
  induction n generalizing f with
  | zero => rw [Nat.zero_add]; simp [E, wt]
  | succ n ih =>
    rw [Nat.succ_add, succ, succ]
    exact sum_congr rfl fun a _ => by rw [ih]; simp

private lemma const (m : ℕ) (c : ℝ) : P.E m (fun _ => c) = c := by
  simpa [E, ← sum_mul] using congrArg (· * c) (P.one m)

private lemma add (m : ℕ) (f g : List A → ℝ) :
    P.E m (fun x => f x + g x) = P.E m f + P.E m g := by
  simp only [E, mul_add, sum_add_distrib]

private lemma scale (m : ℕ) (c : ℝ) (f : List A → ℝ) :
    P.E m (fun x => c * f x) = c * P.E m f := by
  simp only [E, mul_sum, mul_left_comm c]

private lemma congrE {m : ℕ} {f g : List A → ℝ} (h : ∀ s, s.length = m → f s = g s) :
    P.E m f = P.E m g :=
  sum_congr rfl fun a _ => by rw [h _ (List.length_ofFn (f := a))]

variable [DecidableEq A]

private def occ (w x : List A) : ℕ := (kmers w.length x).count w

-- Fix a copy of w at each possible start in turn and sum the expectations over the other
-- sites. Multiplying by the weight of w counts each string once per occurrence of w.
private def marked (w : List A) : ℕ → (List A → ℝ) → ℝ
  | 0, _ => 0
  | N + 1, f => P.E N (fun r => f (w ++ r)) +
      ∑ a, P.p a * marked w N (fun x => f (a :: x))

private lemma prefixE (w : List A) (m : ℕ) (f : List A → ℝ) :
    P.E (w.length + m) (fun s => if s.take w.length = w then f s else 0) =
      P.wt w * P.E m (fun r => f (w ++ r)) := by
  rw [split, E, sum_eq_single w.get]
  · simp
  · intro a _ ha
    have h : List.ofFn a ≠ w := fun e => ha (List.ofFn_injective (by simpa using e))
    simp [h, P.const]
  · simp

private lemma mark {d : ℕ} (w : List A) (hw : w.length = d + 1) (N : ℕ)
    (f : List A → ℝ) :
    P.E (d + N) (fun s => (occ w s : ℝ) * f s) = P.wt w * P.marked w N f := by
  induction N generalizing f with
  | zero =>
    rw [Nat.add_zero, marked, mul_zero, ← P.const d 0]
    apply P.congrE
    intro s hs
    simp [occ, kmers, hw, hs]
  | succ N ih =>
    have h := P.prefixE w N f
    rw [hw, Nat.succ_add] at h
    rw [marked, mul_add, ← h, ← Nat.add_assoc, succ, succ, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_left_comm (P.wt w), ← ih, ← mul_add, ← add]
    congr 1
    apply P.congrE
    intro s hs
    rw [occ, kmers_cons _ _ _ (by omega), List.count_cons, occ, hw]
    simp only [beq_iff_eq]
    split_ifs <;> push_cast <;> ring

omit [DecidableEq A] in
private lemma move {u v : List A} {f g : List A → ℝ}
    (h : ∀ l r, f (l ++ u ++ r) ≤ g (l ++ v ++ r)) (N : ℕ) :
    P.marked u N f ≤ P.marked v N g := by
  induction N generalizing f g with
  | zero => simp [marked]
  | succ N ih =>
    rw [marked, marked]
    exact add_le_add (P.mono fun r => h [] r) (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ih fun l r => h (a :: l) r) (P.pos a).le)

omit [DecidableEq A] in
private lemma force {w : List A} {f g : List A → ℝ}
    (h : ∀ l v r, List.length v = w.length → f (l ++ w ++ r) ≤ g (l ++ v ++ r))
    {d : ℕ} (hw : w.length = d + 1) (N : ℕ) :
    P.marked w N f ≤ N * P.E (d + N) g := by
  induction N generalizing f g with
  | zero => simp [marked]
  | succ N ih =>
    rw [marked, Nat.cast_succ, add_mul, one_mul, add_comm ((N : ℝ) * _)]
    apply add_le_add
    · rw [show d + (N + 1) = w.length + N by omega, split]
      conv_lhs => rw [← P.const w.length (P.E N _)]
      apply sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (P.mono fun r => h [] _ r (List.length_ofFn))
        (P.positive _).le
    · rw [← Nat.add_assoc, succ, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [mul_left_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (ih fun l v r => h (a :: l) v r) (P.pos a).le

omit [Fintype A] in
private lemma extra (w l r : List A) :
    occ w r ≤ occ w (l ++ r) ∧ occ w (l ++ r) ≤ l.length + occ w r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : w.length ≤ (l ++ r).length + 1
    · simp only [occ, List.cons_append, kmers_cons _ _ _ h, List.count_cons,
        List.length_cons] at *
      split <;> omega
    · have e : occ w (a :: l ++ r) = 0 := by
        have : (a :: l ++ r).length + 1 - w.length = 0 := by simp at h ⊢; omega
        rw [occ, kmers, this]; simp
      have e' : occ w r = 0 := by
        have : r.length + 1 - w.length = 0 := by simp at h; omega
        rw [occ, kmers, this]; simp
      rw [e, e']
      omega

omit [Fintype A] in
private lemma localBound (w l u v r : List A) :
    occ w (l ++ u ++ r) ≤ occ w (l ++ v ++ r) + (w.length + u.length) := by
  induction l with
  | nil => simpa using (show occ w (u ++ r) ≤ occ w (v ++ r) + (w.length + u.length)
      from by have := extra w u r; have := extra w v r; omega)
  | cons a l ih =>
    by_cases h : w.length ≤ (a :: l).length
    · have step (t : List A) :
          occ w (a :: l ++ t ++ r) = occ w (l ++ t ++ r) +
            (if (a :: l).take w.length == w then 1 else 0) := by
        rw [List.append_assoc, occ, List.cons_append, kmers_cons _ _ _ (by simp at h ⊢; omega),
          List.count_cons, ← List.cons_append, List.take_append_of_le_length h,
          List.append_assoc, occ]
      rw [step, step]
      omega
    · have := extra w (a :: l ++ u) r
      have := extra w (a :: l ++ v) r
      simp only [List.length_append] at *
      omega

private def dev (N : ℕ) (w s : List A) : ℝ := occ w s - N * P.wt w

-- Forcing one window can affect only windows meeting it. Apply the marking identity
-- to the centered count to bound its second moment, even when the windows overlap.
private lemma variance {d : ℕ} (N : ℕ) (w : List A) (hw : w.length = d + 1) :
    P.E (d + N) (fun s => (P.dev N w s) ^ 2) ≤
      N * (P.wt w * (w.length + (w.length : ℝ))) := by
  let f := P.dev N w
  let b : ℝ := w.length + (w.length : ℝ)
  have h : P.marked w N f ≤ N * P.E (d + N) (fun s => f s + b) := by
    apply P.force _ hw
    intro l v r hv
    have h : (occ w (l ++ w ++ r) : ℝ) ≤ occ w (l ++ v ++ r) + b := by
      unfold b
      exact_mod_cast localBound w l w v r
    simp only [f, dev]
    linarith
  rw [add, const] at h
  have eq : (fun s => (P.dev N w s) ^ 2) =
      fun s => (occ w s : ℝ) * f s + (-(N : ℝ) * P.wt w) * f s := by
    funext s
    simp only [f, dev]
    ring
  rw [eq, add, mark P w hw, scale]
  change _ ≤ (N : ℝ) * (P.wt w * b)
  linarith [mul_le_mul_of_nonneg_left h (P.positive w).le]

private def Good (d N : ℕ) (B : ℝ) (s : List A) : Prop :=
  ∀ w : List A, w.length = d + 1 → |P.dev N w s| ≤ B

private def ind (Q : Prop) : ℝ := by
  classical
  exact if Q then 1 else 0

private lemma ind_le {Q R : Prop} (h : Q → R) : ind Q ≤ ind R := by
  unfold ind
  split_ifs <;> simp_all

private lemma ind_nonneg (Q : Prop) : 0 ≤ ind Q := by
  unfold ind
  split <;> norm_num

omit [DecidableEq A] in
private lemma sumE {ι : Type} [Fintype ι] (m : ℕ) (f : ι → List A → ℝ) :
    P.E m (fun s => ∑ i, f i s) = ∑ i, P.E m (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

omit [Fintype A] [DecidableEq A] in
private lemma asWord {n : ℕ} (w : List A) (hw : w.length = n) :
    ∃ a : Fin n → A, List.ofFn a = w := by
  subst n
  exact ⟨w.get, List.ofFn_get _⟩

private lemma typical (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      1 / 2 ≤ P.E (d + N) (fun s => ind (P.Good d N (C * Real.sqrt N) s)) := by
  let v (a : Fin (d + 1) → A) : ℝ :=
    P.wt (List.ofFn a) * ((List.ofFn a).length + ((List.ofFn a).length : ℝ))
  let V := ∑ a, v a
  have hv : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (P.positive _).le (by positivity)
  let C := 2 * V + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, fun N hN => ?_⟩
  let g s := ind (P.Good d N (C * Real.sqrt N) s)
  let f (a : Fin (d + 1) → A) (s : List A) := (P.dev N (List.ofFn a) s) ^ 2
  let B := C * Real.sqrt N
  have h : P.E (d + N) (fun _ => B ^ 2) ≤
      P.E (d + N) (fun s => B ^ 2 * g s + ∑ i, f i s) := by
    apply P.mono
    intro s
    have hn : ∀ i, 0 ≤ f i s := fun _ => sq_nonneg _
    unfold g ind
    split
    · simpa using sum_nonneg (s := univ) (fun i _ => hn i)
    · rename_i h
      simp only [mul_zero, zero_add]
      unfold Good at h
      push Not at h
      obtain ⟨w, hw, h⟩ := h
      obtain ⟨a, ha⟩ := asWord w hw
      apply le_trans _ (single_le_sum (fun i _ => hn i) (mem_univ a))
      unfold f
      rw [ha, ← sq_abs (P.dev _ _ _)]
      exact pow_le_pow_left₀ (by positivity) h.le 2
  rw [P.const, P.add, P.scale, P.sumE] at h
  have hsum : ∑ i, P.E (d + N) (f i) ≤ N * V := by
    unfold V
    rw [mul_sum]
    exact sum_le_sum fun i _ => P.variance N _ List.length_ofFn
  have hb : B ^ 2 = C ^ 2 * N := by
    unfold B
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hV : 2 * V ≤ C ^ 2 := by unfold C; nlinarith
  change 1 / 2 ≤ P.E (d + N) g
  apply le_of_mul_le_mul_left _ (show 0 < B ^ 2 by unfold B; positivity)
  linarith [mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg (α := ℝ) N)]

private lemma good_edit {d N : ℕ} {B : ℝ} {l u v r : List A}
    (hu : u.length = d + 1) (hv : v.length = d + 1)
    (h : P.Good d N B (l ++ u ++ r)) :
    P.Good d N (B + (2 * (d + 1 : ℝ))) (l ++ v ++ r) := by
  intro w hw
  have aux (x y : List A) (hx : x.length = d + 1) :
      (occ w (l ++ x ++ r) : ℝ) ≤ occ w (l ++ y ++ r) + 2 * (d + 1 : ℝ) := by
    exact_mod_cast (show occ w (l ++ x ++ r) ≤ occ w (l ++ y ++ r) + 2 * (d + 1)
      by have := localBound w l x y r; omega)
  have hs := abs_le.mp (h w hw)
  unfold dev at *
  exact abs_le.mpr ⟨by linarith [aux u v hu], by linarith [aux v u hv]⟩

variable {G : Type} [AddCommGroup G]

-- An edit has increment z if it changes the statistic by z in every surrounding context.
-- A walk records the sum of the increments and the number of edits.
private def Step (d : ℕ) (F : List A → G) (z : G) : Prop :=
  ∃ u v : List A, u.length = d + 1 ∧ v.length = d + 1 ∧
    ∀ l r, F (l ++ v ++ r) = F (l ++ u ++ r) + z

private inductive Walk (d : ℕ) (F : List A → G) : G → ℕ → Prop
  | nil : Walk d F 0 0
  | cons {x y : G} {n : ℕ} : Step d F x → Walk d F y n → Walk d F (x + y) (n + 1)

private def mass (d N : ℕ) (B : ℝ) (F : List A → G) (t : G) :=
  P.E (d + N) (fun s => ind (P.Good d N B s ∧ F s = t))

omit [DecidableEq A] in
private lemma nonnegE {m : ℕ} {f : List A → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ P.E m f :=
  sum_nonneg fun _ _ => mul_nonneg (P.positive _).le (h _)

-- Compare the two masses by marking the old word on the left and the new word on the right.
-- On good strings both normalized multiplicities lie between R² - HR and R² + HR.
private lemma transfer {d N : ℕ} {B D H R : ℝ} {F : List A → G} {z : G}
    (hr : 0 < R) (hn : (N : ℝ) = R ^ 2) (hh : 0 < H) (hl : 2 * H ≤ R)
    (hp : ∀ w : List A, w.length = d + 1 → D ≤ H * P.wt w)
    (hb : B + 2 * (d + 1 : ℝ) ≤ D * R) (hs : Step d F z) (t : G) :
    P.mass d N B F t ≤ Real.exp (4 * H / R) *
      P.mass d N (B + 2 * (d + 1 : ℝ)) F (t + z) := by
  obtain ⟨u, v, hu, hv, he⟩ := hs
  let f s := ind (P.Good d N B s ∧ F s = t)
  let g s := ind (P.Good d N (B + 2 * (d + 1 : ℝ)) s ∧ F s = t + z)
  have hm : P.marked u N f ≤ P.marked v N g := by
    apply P.move
    intro l r
    exact ind_le fun h => ⟨P.good_edit hu hv h.1, by rw [he, h.2]⟩
  have lo : (R ^ 2 - H * R) * P.E (d + N) f ≤ P.marked u N f := by
    apply le_of_mul_le_mul_left _ (P.positive u)
    rw [← P.mark u hu, ← mul_assoc, ← scale]
    apply P.mono
    intro s
    unfold f ind
    split
    · rename_i h
      have hx := (abs_le.mp (h.1 u hu)).1
      unfold dev at hx
      rw [hn] at hx
      simp only [mul_one]
      linarith [mul_le_mul_of_nonneg_right (hp u hu) hr.le, Nat.cast_nonneg (α := ℝ) d]
    · simp
  have hi : P.marked v N g ≤ (R ^ 2 + H * R) * P.E (d + N) g := by
    apply le_of_mul_le_mul_left _ (P.positive v)
    rw [← P.mark v hv, ← mul_assoc, ← scale]
    apply P.mono
    intro s
    unfold g ind
    split
    · rename_i h
      have hx := (abs_le.mp (h.1 v hv)).2
      unfold dev at hx
      rw [hn] at hx
      simp only [mul_one]
      linarith [mul_le_mul_of_nonneg_right (hp v hv) hr.le]
    · simp
  have ha : 0 < R ^ 2 - H * R := by nlinarith
  have he' : R ^ 2 + H * R ≤ (R ^ 2 - H * R) * Real.exp (4 * H / R) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha.le)
    field_simp
    nlinarith
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc]
  exact lo.trans (hm.trans (hi.trans (mul_le_mul_of_nonneg_right he'
    (P.nonnegE fun _ => ind_nonneg _))))

private lemma travel {d N : ℕ} {D H R : ℝ} {F : List A → G}
    (hr : 0 < R) (hn : (N : ℝ) = R ^ 2) (hh : 0 < H) (hl : 2 * H ≤ R)
    (hp : ∀ w : List A, w.length = d + 1 → D ≤ H * P.wt w)
    {z : G} {n : ℕ} (hs : Walk d F z n) (B : ℝ) (t : G)
    (hb : B + n * (2 * (d + 1 : ℝ)) ≤ D * R) :
    P.mass d N B F t ≤ Real.exp (n * (4 * H / R)) *
      P.E (d + N) (fun s => ind (F s = t + z)) := by
  induction hs generalizing B t with
  | nil =>
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, add_zero]
    exact P.mono fun _ => ind_le And.right
  | @cons x y n hx hy ih =>
    push_cast at hb ⊢
    rw [add_mul, one_mul, add_comm (_ * _), Real.exp_add, mul_assoc, ← add_assoc t]
    apply le_trans (P.transfer hr hn hh hl hp _ hx t)
    · exact mul_le_mul_of_nonneg_left (ih _ _ (by linarith)) (Real.exp_pos _).le
    · have : 0 ≤ (n : ℝ) * (2 * (d + 1 : ℝ)) := by positivity
      linarith

omit [Fintype A] [DecidableEq A] in
private lemma join {d : ℕ} {F : List A → G} {x y : G} {n m : ℕ}
    (hx : Walk d F x n) (hy : Walk d F y m) : Walk d F (x + y) (n + m) := by
  induction hx with
  | nil => simpa
  | cons h _ ih => rw [add_assoc, Nat.succ_add]; exact .cons h ih

omit [Fintype A] [DecidableEq A] in
private lemma walkInt {d : ℕ} {F : List A → G} {x : G} (h : Step d F x) (n : ℤ) :
    Walk d F (n • x) n.natAbs := by
  have aux {y : G} (hy : Step d F y) (m : ℕ) : Walk d F (m • y) m := by
    induction m with
    | zero => rw [zero_smul]; exact .nil
    | succ m ih => rw [succ_nsmul, add_comm]; exact .cons hy ih
  obtain ⟨u, v, hu, hv, he⟩ := h
  have hn : Step d F (-x) := ⟨v, u, hv, hu, fun l r => by rw [he]; abel⟩
  cases n with
  | ofNat n => simpa using aux ⟨u, v, hu, hv, he⟩ n
  | negSucc n =>
    rw [Int.negSucc_eq, neg_smul, Int.natAbs_neg, ← Nat.cast_succ,
      Int.natAbs_natCast, natCast_zsmul]
    simpa using aux hn (n + 1)

omit [AddCommGroup G] in
-- Sum over the finite image of the statistic. Injectivity of S prevents double counting
-- the contribution of the second test function.
private lemma compare {d N : ℕ} {B M : ℝ} {F : List A → G} {S : G → G}
    (hS : Function.Injective S) (hM : 1 ≤ M)
    (ht : 1 / 2 ≤ P.E (d + N) (fun s => ind (P.Good d N B s)))
    (h : ∀ s, P.Good d N B s →
      P.mass d N B F (F s) ≤ M * P.E (d + N) (fun r => ind (F r = S (F s))))
    (f g : G → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hs : ∀ x, 1 ≤ f x + g (S x)) :
    1 / 2 ≤ M * (P.E (d + N) (fun s => f (F s)) + P.E (d + N) (fun s => g (F s))) := by
  classical
  let I := univ.image (fun a : Fin (d + N) → A => F (List.ofFn a))
  have hm : 0 ≤ M := by linarith
  have e : P.E (d + N) (fun s => ind (P.Good d N B s)) =
      ∑ x ∈ I, P.mass d N B F x := by
    simp only [mass, E]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single (F (List.ofFn a))]
    · simp [ind]
    · intro x _ hx
      simp [ind, Ne.symm hx]
    · simp [I]
  have hx (x : G) : P.mass d N B F x ≤ M * P.E (d + N) (fun r => ind (F r = S x)) := by
    by_cases h' : ∃ s, P.Good d N B s ∧ F s = x
    · obtain ⟨s, hgood, rfl⟩ := h'
      exact h s hgood
    · have h0 (s : List A) : ¬ (P.Good d N B s ∧ F s = x) := fun k => h' ⟨s, k⟩
      simp only [mass, ind, h0, ↓reduceIte, const]
      exact mul_nonneg hm (P.nonnegE fun _ => ind_nonneg _)
  have bound (j : G → G) (hj : Function.Injective j) (a : G → ℝ) (ha : ∀ x, 0 ≤ a x) :
      ∑ x ∈ I, a (j x) * P.E (d + N) (fun r => ind (F r = j x)) ≤
        P.E (d + N) (fun r => a (F r)) := by
    simp only [← P.scale]
    simp only [E]
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (P.positive _).le
    by_cases h' : ∃ x ∈ I, F (List.ofFn b) = j x
    · obtain ⟨x, hi, he⟩ := h'
      rw [sum_eq_single_of_mem x hi]
      · simp [he, ind]
      · intro y _ hy
        simp [he, ind, hj.ne (Ne.symm hy)]
    · push Not at h'
      rw [sum_eq_zero (fun i hi => by simp [ind, h' i hi])]
      exact ha _
  rw [e] at ht
  apply ht.trans
  calc
    _ ≤ ∑ x ∈ I, M * (f x * P.E (d + N) (fun s => ind (F s = x)) +
        g (S x) * P.E (d + N) (fun s => ind (F s = S x))) := by
      refine sum_le_sum fun x _ => ?_
      have hn : 0 ≤ P.mass d N B F x := P.nonnegE fun _ => ind_nonneg _
      have hu : P.mass d N B F x ≤ M * P.E (d + N) (fun s => ind (F s = x)) :=
        (le_mul_of_one_le_left hn hM).trans
          (mul_le_mul_of_nonneg_left (P.mono fun _ => ind_le And.right) hm)
      linarith [mul_le_mul_of_nonneg_left hu (hf x), mul_le_mul_of_nonneg_left (hx x) (hg (S x)),
        mul_le_mul_of_nonneg_right (hs x) hn]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (bound id Function.injective_id f hf) (bound S hS g hg)) hm

private lemma large (d : ℕ) (F : List A → G) (S : G → G) (hS : Function.Injective S)
    (walk : ∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ Real.sqrt N →
      ∀ s, P.Good d N (C * Real.sqrt N) s →
        ∃ n : ℕ, (n : ℝ) ≤ K * Real.sqrt N ∧ Walk d F (S (F s) - F s) n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ f g : G → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 1 ≤ f x + g (S x)) →
        ε ≤ P.E (d + N) (fun s => f (F s)) + P.E (d + N) (fun s => g (F s)) := by
  obtain ⟨C, hc, ht⟩ := P.typical d
  obtain ⟨K, hk, hw⟩ := walk C hc
  let D := C + K * (2 * (d + 1 : ℝ))
  let H := 1 + ∑ a : Fin (d + 1) → A, D / P.wt (List.ofFn a)
  have hd : 0 < D := by unfold D; positivity
  have hn (a : Fin (d + 1) → A) : 0 ≤ D / P.wt (List.ofFn a) :=
    (div_pos hd (P.positive _)).le
  have hh : 1 ≤ H := le_add_of_nonneg_right (sum_nonneg fun a _ => hn a)
  have hp (w : List A) (h : w.length = d + 1) : D ≤ H * P.wt w := by
    obtain ⟨a, rfl⟩ := asWord w h
    apply (div_le_iff₀ (P.positive _)).mp
    exact (single_le_sum (fun i _ => hn i) (mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  let M := Real.exp (K * (4 * H))
  have hm : 1 ≤ M := Real.one_le_exp_iff.mpr (by
    have : 0 < H := by linarith
    positivity)
  refine ⟨(1 / 2) / M, by unfold M; positivity, ?_⟩
  obtain ⟨m, h⟩ := exists_nat_gt ((2 * H) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop m] with N hN f g hf hg hs
  have hN' : (2 * H) ^ 2 < (N : ℝ) := h.trans_le (by exact_mod_cast hN)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have hl : 2 * H ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hr : 1 ≤ Real.sqrt N := by linarith
  have hn' : 0 < N := by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hN')
  rw [div_le_iff₀ (show 0 < M by linarith), mul_comm _ M]
  refine P.compare hS hm (ht N hn') ?_ f g hf hg hs
  intro s hgood
  obtain ⟨n, hlen, hpath⟩ := hw N hr s hgood
  have htravel := P.travel (by linarith : 0 < Real.sqrt N) hsq.symm (by linarith) hl hp
    hpath (C * Real.sqrt N) (F s) (by
      unfold D
      linarith [mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 2 * (d + 1 : ℝ))])
  rw [add_sub_cancel] at htravel
  apply htravel.trans
  apply mul_le_mul_of_nonneg_right _ (P.nonnegE fun _ => ind_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < Real.sqrt N)]
  linarith [mul_le_mul_of_nonneg_right hlen (by linarith : 0 ≤ 4 * H)]

end Law

open Law

private abbrev Col (n : ℕ) := Fin n → Fin 2
private abbrev Score (n k : ℕ) := Fin n → (Fin k → Fin 2) → ℤ

variable {n : ℕ}

private def raw (k : ℕ) (s : List (Col n)) : Score n k :=
  fun i w => ((kmers k (s.map (· i))).count (List.ofFn w) : ℤ)

private def point (k : ℕ) (s : List (Col n)) : Score n k :=
  fun i w => if (s.map (· i)) = List.ofFn w then 1 else 0

private lemma raw_cons (k : ℕ) (a : Col n) (s : List (Col n)) (h : k ≤ s.length + 1) :
    raw k (a :: s) = raw k s + point k ((a :: s).take k) := by
  funext i w
  simp only [raw, Pi.add_apply, point, List.map_cons,
    kmers_cons k (a i) (s.map (· i)) (by simpa using h),
    List.count_cons, List.map_take, beq_iff_eq]
  split <;> simp

private def z (k : ℕ) : List (Col n) := List.replicate k 0

-- Fix zero columns at the ends. This lets an edit in the interior reproduce the effect
-- of changing a letter near either boundary, including the first or last letter.
private def padded (k : ℕ) (s : List (Col n)) : Score n k :=
  raw k (z k ++ (s ++ z (k + k)))

private def delta (k : ℕ) (a : Col n) (r : List (Col n)) :=
  raw k (z k ++ a :: r) - raw k (z k ++ 0 :: r)

private lemma left_local (k : ℕ) (a : Col n) (l r : List (Col n)) :
    raw k (l ++ (z k ++ a :: r)) - raw k (l ++ (z k ++ 0 :: r)) = delta k a r := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e (x : Col n) :
        raw k (b :: l ++ (z k ++ x :: r)) =
          raw k (l ++ (z k ++ x :: r)) + point k ((b :: l ++ z k).take k) := by
      rw [List.cons_append, raw_cons _ _ _ (by simp [z]; omega)]
      simp only [← List.cons_append, ← List.append_assoc]
      rw [List.take_append_of_le_length (by simp [z]; omega)]
    rw [e, e, add_sub_add_right_eq_sub, ih]

private lemma right_local (k : ℕ) (a : Col n) (l r s : List (Col n)) (h : k ≤ r.length) :
    raw k (l ++ a :: (r ++ s)) - raw k (l ++ 0 :: (r ++ s)) =
      raw k (l ++ a :: r) - raw k (l ++ 0 :: r) := by
  have aux (u : List (Col n)) : (u ++ (r ++ s)).take k = (u ++ r).take k := by
    rw [← List.append_assoc, List.take_append_of_le_length (by simp; omega)]
  induction l with
  | nil =>
    have e (x : Col n) : (x :: (r ++ s)).take k = (x :: r).take k := aux [x]
    simp only [List.nil_append]
    rw [raw_cons k a _ (by simp; omega), raw_cons k 0 _ (by simp; omega),
      raw_cons k a _ (by omega), raw_cons k 0 _ (by omega), e, e,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  | cons b l ih =>
    have e (x : Col n) (t : List (Col n)) (ht : k ≤ t.length) :
        raw k (b :: l ++ x :: t) =
          raw k (l ++ x :: t) + point k (((b :: l ++ [x]) ++ t).take k) := by
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      rw [raw_cons _ _ _ (by simp; omega)]
    rw [e _ _ (by simp; omega), e _ _ (by simp; omega), e _ _ h, e _ _ h, aux, aux]
    rw [add_sub_add_comm, ih, ← add_sub_add_comm]

private lemma step_delta (k : ℕ) (a : Col n) (r : List (Col n)) (h : k ≤ r.length) :
    Step (k + k) (padded k) (delta k a r) := by
  refine ⟨z k ++ 0 :: r.take k, z k ++ a :: r.take k,
    by simp [z, h, Nat.add_assoc], by simp [z, h, Nat.add_assoc], ?_⟩
  intro l s
  rw [← sub_eq_iff_eq_add', padded, padded]
  have e (x : Col n) :
      z k ++ ((l ++ (z k ++ x :: r.take k) ++ s) ++ z (k + k)) =
        (z k ++ l) ++ (z k ++ x :: (r.take k ++ (s ++ z (k + k)))) := by
    simp [List.append_assoc]
  rw [e, e, left_local, delta, right_local _ _ _ _ _ (by simp [h])]
  conv_rhs =>
    rw [← List.take_append_drop k r, delta, right_local _ _ _ _ _ (by simp [h])]

private lemma pad_cons (k : ℕ) (a : Col n) (s : List (Col n)) :
    padded k (a :: s) =
      padded k s + point k (z k) + delta k a (s ++ z (k + k)) := by
  have he (t : List (Col n)) : z k ++ 0 :: t = 0 :: (z k ++ t) := by
    rw [← List.singleton_append, ← List.append_assoc]
    simp [z, ← List.replicate_succ', List.replicate_succ]
  have ht (t : List (Col n)) : (0 :: (z k ++ t)).take k = z k := by
    rw [← he, List.take_append_of_le_length (by simp [z])]
    simp [z]
  unfold padded delta
  rw [List.cons_append, he, raw_cons _ _ _ (by simp [z]; omega), ht]
  abel

private def effect (k : ℕ) (π : Col n → Col n) : List (Col n) → Score n k
  | [] => 0
  | a :: s => delta k (π a) (s.map π)

private lemma effect_step (k : ℕ) (π : Col n → Col n) (w : List (Col n))
    (hw : w.length = k + k + 1) :
    Step (k + k) (padded k) (effect k π w) := by
  cases w with
  | nil => simp at hw
  | cons a s => exact step_delta k _ _ (by simp at hw ⊢; omega)

-- Reveal the columns from right to left, starting with zeros. The effect of revealing a
-- column depends only on a bounded window, so we can group the increments by window type.
private lemma telescope (k : ℕ) (π : Col n → Col n) (hπ : π 0 = 0)
    (ρ : Col n → Col n) (hρ : Function.Involutive ρ) (hz : ρ 0 = 0) (s : List (Col n)) :
    padded k (s.map (π ∘ ρ)) =
      padded k ([] : List (Col n)) + s.length • point k (z k) +
      ∑ a : Fin (k + k + 1) → Col n,
        (occ ((List.ofFn a).map ρ) (s ++ z (k + k)) : ℤ) • effect k π (List.ofFn a) := by
  induction s with
  | nil =>
    simp [occ, kmers, z]
  | cons x s ih =>
    let r := s ++ z (k + k)
    let w := (x :: r).take (k + k + 1)
    have hw : w.length = k + k + 1 := by simp [w, r, z]
    obtain ⟨a, ha⟩ := asWord (w.map ρ) (by simpa using hw : _ = k + k + 1)
    have he (b : Fin (k + k + 1) → Col n) :
        (occ ((List.ofFn b).map ρ) (x :: s ++ z (k + k)) : ℤ) =
          occ ((List.ofFn b).map ρ) (s ++ z (k + k)) + (if b = a then 1 else 0 : ℤ) := by
      have iff : w = (List.ofFn b).map ρ ↔ b = a := by
        constructor
        · intro h
          apply List.ofFn_injective
          rw [ha, h, List.map_map, hρ.comp_self, List.map_id]
        · rintro rfl
          rw [ha, List.map_map, hρ.comp_self, List.map_id]
      rw [occ, List.cons_append, kmers_cons _ _ _ (by simp [z]), List.count_cons, occ]
      simp only [List.length_map, List.length_ofFn, beq_iff_eq]
      change (↑(_ + if w = (List.ofFn b).map ρ then 1 else 0 : ℕ) : ℤ) = _
      simp only [iff]
      split <;> simp
    have ed : effect k π (List.ofFn a) =
        delta k ((π ∘ ρ) x) (s.map (π ∘ ρ) ++ z (k + k)) := by
      rw [ha]
      simp only [w, List.take_succ_cons, List.map_cons, effect, List.map_map, List.map_take]
      have eq : r.map (π ∘ ρ) = s.map (π ∘ ρ) ++ z (k + k) := by
        simp [r, z, hz, hπ]
      rw [eq]
      conv_rhs =>
        rw [← List.take_append_drop (k + k) (s.map (π ∘ ρ) ++ z (k + k)),
          delta, right_local _ _ _ _ _ (by simp [z])]
      rfl
    rw [List.map_cons, pad_cons, ih]
    simp only [he, add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib,
      sum_ite_eq', mem_univ, ↓reduceIte, ed, List.length_cons]
    abel

private def swapScore {k : ℕ} (σ : Equiv.Perm (Fin n)) (x : Score n k) : Score n k :=
  x ∘ σ

private lemma swapScore_inj {k : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (swapScore (k := k) σ) := by
  intro x y h
  funext i
  simpa [swapScore] using congrFun h (σ.symm i)

private lemma occ_tail (u s t : List (Col n)) :
    occ u s ≤ occ u (s ++ t) ∧ occ u (s ++ t) ≤ occ u s + t.length := by
  induction s with
  | nil =>
    by_cases h : u.length = 0
    · simp [occ, kmers, List.length_eq_zero_iff.mp h]
    · have h1 : occ u [] = 0 := by
        simp [occ, kmers, show 1 - u.length = 0 by omega]
      have h2 : occ u t ≤ (kmers u.length t).length := List.count_le_length
      simp [kmers] at h2
      simp [h1]
      omega
  | cons x s ih =>
    by_cases h : u.length ≤ s.length + 1
    · have e : ((x :: s) ++ t).take u.length = (x :: s).take u.length :=
        List.take_append_of_le_length h
      rw [List.cons_append] at e
      simp only [occ, List.cons_append] at *
      rw [kmers_cons _ _ _ h, kmers_cons _ x (s ++ t) (by simp; omega),
        List.count_cons, List.count_cons, e]
      omega
    · have h2 : occ u (x :: s ++ t) ≤ (kmers u.length (x :: s ++ t)).length :=
        List.count_le_length
      simp [kmers] at h2
      have h1 : occ u (x :: s) = 0 := by
        simp [occ, kmers, show s.length + 1 + 1 - u.length = 0 by omega]
      rw [List.cons_append]
      omega

private lemma walk_sum {G I : Type} [AddCommGroup G] {d : ℕ} {F : List (Col n) → G}
    (s : Finset I) (x : I → G) (b : I → ℤ) (h : ∀ i, Step d F (x i)) :
    Walk d F (∑ i ∈ s, b i • x i) (∑ i ∈ s, (b i).natAbs) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact .nil
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact join (walkInt (h a) _) ih

private def flip (c : Col n) : Col n := fun i => 1 - c i

-- When the chosen leaves differ, complementing every bit exchanges their states.
private def reflectCol (i j : Fin n) (c : Col n) : Col n :=
  if c i = c j then c else flip c

private lemma reflect_twice (i j : Fin n) : Function.Involutive (reflectCol i j) := by
  intro c
  by_cases h : c i = c j
  · simp [reflectCol, h]
  · have h' : flip c i ≠ flip c j := sub_right_injective.ne h
    simp only [reflectCol, h, h', ↓reduceIte]
    funext l
    simp [flip]

private def project (i j : Fin n) (c : Col n) : Col n :=
  fun a => if a = i ∨ a = j then c a else 0

private lemma padded_eq (k : ℕ) (s t : List (Col n)) (i j : Fin n)
    (h : s.map (· i) = t.map (· j)) : padded k s i = padded k t j := by
  funext w
  simp [padded, raw, z, h]

private lemma swap_diff (k : ℕ) (i j : Fin n) (s : List (Col n)) :
    swapScore (Equiv.swap i j) (padded k s) - padded k s =
      padded k (s.map (project i j ∘ reflectCol i j)) - padded k (s.map (project i j)) := by
  have aux (a b : Fin 2) (h : a ≠ b) : 1 - a = b := by
    revert h; fin_cases a <;> fin_cases b <;> decide
  have hi (c : Col n) : project i j (reflectCol i j c) i = c j := by
    simp only [project, true_or, ↓reduceIte, reflectCol]
    split
    · assumption
    · exact aux _ _ (by assumption)
  have hj (c : Col n) : project i j (reflectCol i j c) j = c i := by
    simp only [project, or_true, ↓reduceIte, reflectCol]
    split
    · exact Eq.symm (by assumption)
    · exact aux _ _ (Ne.symm (by assumption))
  funext a
  simp only [Pi.sub_apply, swapScore, Function.comp_apply]
  by_cases ha : a = i
  · subst a
    rw [Equiv.swap_apply_left]
    exact congrArg₂ (· - ·) (padded_eq _ _ _ _ _ (by simp [List.map_map, Function.comp_def, hi]))
      (padded_eq _ _ _ _ _ (by simp [List.map_map, Function.comp_def, project]))
  by_cases hb : a = j
  · subst a
    rw [Equiv.swap_apply_right]
    exact congrArg₂ (· - ·) (padded_eq _ _ _ _ _ (by simp [List.map_map, Function.comp_def, hj]))
      (padded_eq _ _ _ _ _ (by simp [List.map_map, Function.comp_def, project]))
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, sub_self, eq_comm, sub_eq_zero]
  apply padded_eq
  simp [List.map_map, Function.comp_def, project, ha, hb]

-- Project onto the two selected leaves. Reflection preserves the law of each column and
-- swaps these two rows. Thus the coefficients in the difference of the two telescoping
-- sums are differences of counts with equal means, up to the fixed padding.
private lemma walk_bound (P : Law (Col n)) (hP : ∀ c, P.p (flip c) = P.p c)
    (k : ℕ) (i j : Fin n) (C : ℝ) (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ Real.sqrt N →
      ∀ s, P.Good (k + k) N (C * Real.sqrt N) s →
        ∃ m : ℕ, (m : ℝ) ≤ K * Real.sqrt N ∧
          Walk (k + k) (padded k)
            (swapScore (Equiv.swap i j) (padded k s) - padded k s) m := by
  let d := k + k
  let I := Fin (d + 1) → Col n
  let ρ := reflectCol i j
  let π := project i j
  have hp : π 0 = 0 := by funext l; simp [π, project]
  have hr : ρ 0 = 0 := by simp [ρ, reflectCol]
  have hw (w : List (Col n)) : P.wt (w.map ρ) = P.wt w := by
    have he : P.p ∘ ρ = P.p := by
      funext c
      simp only [Function.comp_apply, ρ, reflectCol]
      split <;> simp [hP]
    simp [wt, he]
  let L := 2 * C + (d : ℝ)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨1 + (Fintype.card I : ℝ) * L, by positivity, fun N hN s hs => ?_⟩
  let b (a : I) := (occ ((List.ofFn a).map ρ) (s ++ z d) : ℤ) -
    occ (List.ofFn a) (s ++ z d)
  have hb (a : I) : ((b a).natAbs : ℝ) ≤ L * Real.sqrt N := by
    let u := List.ofFn a
    have h₁ := abs_le.mp (hs u List.length_ofFn)
    have h₂ := abs_le.mp (hs (u.map ρ) (by simp [u, d]))
    unfold dev at h₁ h₂
    rw [hw] at h₂
    have aux (w : List (Col n)) :
        (occ w s : ℝ) ≤ occ w (s ++ z d) ∧
          (occ w (s ++ z d) : ℝ) ≤ occ w s + d := by
      exact_mod_cast (show occ w s ≤ occ w (s ++ z d) ∧
        occ w (s ++ z d) ≤ occ w s + d by simpa [z] using occ_tail w s (z d))
    have h₃ := aux u
    have h₄ := aux (u.map ρ)
    have h₅ := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) d)
    rw [Nat.cast_natAbs, Int.cast_abs]
    unfold b L
    push_cast
    apply abs_le.mpr
    unfold u at h₁ h₂ h₃ h₄
    constructor <;> linarith
  refine ⟨∑ a, (b a).natAbs, ?_, ?_⟩
  · rw [Nat.cast_sum]
    apply (sum_le_sum (s := univ) fun a _ => hb a).trans
    rw [sum_const, nsmul_eq_mul, card_univ, add_mul 1, one_mul, mul_assoc]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · have e := telescope k π hp id (fun _ => rfl) rfl s
    simp only [Function.comp_id, List.map_id] at e
    rw [swap_diff, telescope k π hp ρ (reflect_twice i j) hr, e, add_sub_add_left_eq_sub,
      ← sum_sub_distrib]
    simp only [← sub_smul]
    exact walk_sum univ _ b (fun a => effect_step _ _ _ List.length_ofFn)

private lemma single_word (P : Law (Col n)) (w : List (Col n)) (f : List (Col n) → ℝ)
    (hf : ∀ s, 0 ≤ f s) : P.wt w * f w ≤ P.E w.length f := by
  simpa [E] using single_le_sum (s := univ)
    (f := fun a : Fin w.length → Col n => P.wt (List.ofFn a) * f (List.ofFn a))
    (fun a _ => mul_nonneg (P.positive _).le (hf _)) (mem_univ w.get)

private lemma pad_lower (P : Law (Col n)) (k m : ℕ) (f : Score n k → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (P.wt (z k) * P.wt (z (k + k))) * P.E m (fun s => f (padded k s)) ≤
      P.E (k + (m + (k + k))) (fun s => f (raw k s)) := by
  rw [P.split, mul_assoc]
  have h := single_word P (z k)
    (fun l => P.E (m + (k + k)) (fun s => f (raw k (l ++ s))))
    (fun _ => P.nonnegE fun _ => hf _)
  rw [show (z k : List (Col n)).length = k by simp [z]] at h
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (P.positive _).le
  rw [P.split, ← P.scale]
  apply P.mono
  intro s
  have e := single_word P (z (k + k))
    (fun r => f (raw k (z k ++ (s ++ r)))) (fun _ => hf _)
  rw [show (z (k + k) : List (Col n)).length = k + k by simp [z]] at e
  exact e

-- For large lengths restrict to alignments with the fixed zero padding, an event of
-- constant positive probability. For each remaining length use the all-zero alignment.
private lemma uniform_error (P : Law (Col n)) (hP : ∀ c, P.p (flip c) = P.p c)
    (k : ℕ) (i j : Fin n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ∀ f g : Score n k → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
        (∀ x, 1 ≤ f x + g (swapScore (Equiv.swap i j) x)) →
        δ ≤ P.E m (fun s => f (raw k s)) + P.E m (fun s => g (raw k s)) := by
  let S := swapScore (k := k) (Equiv.swap i j)
  let B (m : ℕ) (δ : ℝ) := ∀ f g : Score n k → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    (∀ x, 1 ≤ f x + g (S x)) →
    δ ≤ P.E m (fun s => f (raw k s)) + P.E m (fun s => g (raw k s))
  have extend (M : ℕ) (ht : ∃ δ : ℝ, 0 < δ ∧ ∀ m ≥ M, B m δ) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ m, B m δ := by
    induction M with
    | zero => simpa using ht
    | succ M ih =>
      obtain ⟨δ, hδ, h⟩ := ht
      refine ih ⟨min δ (P.wt (z M)), lt_min hδ (P.positive _), ?_⟩
      intro m hm f g hf hg hs
      rcases hm.eq_or_lt with rfl | hlt
      · apply le_trans (min_le_right _ _)
        have he : S (raw k (z M)) = raw k (z M) := by
          funext a w
          simp [S, swapScore, raw, z]
        have ha := hs (raw k (z M))
        rw [he] at ha
        have hl := single_word P (z M) (fun s => f (raw k s) + g (raw k s))
          (fun _ => add_nonneg (hf _) (hg _))
        rw [show (z M : List (Col n)).length = M by simp [z], P.add] at hl
        exact (le_mul_of_one_le_right (P.positive _).le ha).trans hl
      · exact (min_le_left _ _).trans (h _ hlt f g hf hg hs)
  obtain ⟨ε, he, h⟩ := P.large (k + k) (padded k) S (swapScore_inj _)
    (walk_bound P hP k i j)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h
  let A := P.wt (z k) * P.wt (z (k + k))
  have hA := mul_pos (P.positive (z k)) (P.positive (z (k + k)))
  refine extend (5 * k + M) ⟨A * ε, mul_pos hA he, ?_⟩
  intro m hm f g hf hg hs
  let N := m - 5 * k
  have hl := hM N (by unfold N; omega) f g hf hg hs
  rw [show m = k + ((k + k + N) + (k + k)) by unfold N; omega]
  apply le_trans (mul_le_mul_of_nonneg_left hl hA.le)
  rw [mul_add]
  exact add_le_add (pad_lower P k _ f hf) (pad_lower P k _ g hg)

private abbrev Counts (n k : ℕ) := Fin n → (Fin k → Fin 2) → ℕ
private abbrev Tree (n : ℕ) := BranchLengthTree (Fin n)

private def dataOf {k : ℕ} (x : Score n k) : Counts n k := fun i w => (x i w).toNat

private def lik (T : Tree n) (c : Col n) : ℝ :=
  T.columnLik cfnRate (fun _ => 1 / 2) c

private def relabel (σ : Equiv.Perm (Fin n)) (c : Col n) : Col n := c ∘ σ

-- Reindex alignments by the same permutation at every site. This expresses both integrals
-- as expectations for one product law, with the permutation acting on the observed counts.
private lemma count_integral (P : Law (Col n)) (T : Tree n) (σ : Equiv.Perm (Fin n))
    (h : ∀ c, lik T (relabel σ c) = P.p c) (k m : ℕ) (f : Counts n k → ℝ≥0∞)
    (hf : ∀ x, f x ≠ ∞) :
    (∫⁻ x, f x ∂countLaw T k m) = ENNReal.ofReal
      (P.E m fun s => (f (dataOf (swapScore σ (raw k s)))).toReal) := by
  let e : Equiv.Perm (Fin m → Col n) :=
    ⟨fun a j => relabel σ (a j), fun a j => relabel σ.symm (a j),
      fun a => by funext j i; simp [relabel], fun a => by funext j i; simp [relabel]⟩
  rw [countLaw, lintegral_finsetSum_measure, ← Equiv.sum_comp e, E,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (P.positive _).le ENNReal.toReal_nonneg)]
  refine sum_congr rfl fun a _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ENNReal.ofReal_mul (P.positive _).le,
    ENNReal.ofReal_toReal (hf _)]
  congr 1
  · rw [wt, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (P.pos (a i)).le)]
    exact prod_congr rfl fun j _ => congrArg ENNReal.ofReal (h (a j))
  · congr 1
    funext i w
    simp [wholeCounts, e, relabel, dataOf, swapScore, raw, List.map_ofFn, Function.comp_def]

private lemma count_probability (P : Law (Col n)) (T : Tree n) (σ : Equiv.Perm (Fin n))
    (h : ∀ c, lik T (relabel σ c) = P.p c) (k m : ℕ) :
    IsProbabilityMeasure (countLaw T k m) := by
  constructor
  simpa [P.const] using count_integral P T σ h k m (fun _ => 1) (fun _ => ENNReal.one_ne_top)

private lemma count_error (P : Law (Col n)) (T : Tree n) (σ : Equiv.Perm (Fin n))
    (h : ∀ c, lik T (relabel σ c) = P.p c) (k m : ℕ) (f : Counts n k → ℝ≥0∞)
    (hf : ∀ x, f x ≠ ∞) :
    P.E m (fun s => 1 - (f (dataOf (swapScore σ (raw k s)))).toReal) =
      1 - (∫⁻ x, f x ∂countLaw T k m).toReal := by
  rw [count_integral P T σ h k m f hf,
    ENNReal.toReal_ofReal (P.nonnegE fun _ => ENNReal.toReal_nonneg)]
  conv_rhs => rw [← P.one m]
  simp only [E, mul_sub, sum_sub_distrib]

private def Bound (T U : Tree n) (k : ℕ) (δ : ℝ) :=
  ∀ m : ℕ, ∀ f g : Counts n k → ℝ≥0∞, (∀ x, f x + g x ≤ 1) →
    δ ≤ (1 - (∫⁻ x, f x ∂countLaw T k m).toReal) +
      (1 - (∫⁻ x, g x ∂countLaw U k m).toReal)

private lemma count_bound (P : Law (Col n)) (hP : ∀ c, P.p (flip c) = P.p c)
    (T U : Tree n) (i j : Fin n) (hT : ∀ c, lik T c = P.p c)
    (hU : ∀ c, lik U (relabel (Equiv.swap i j) c) = P.p c) (k : ℕ) :
    ∃ δ, 0 < δ ∧ Bound T U k δ := by
  obtain ⟨δ, hd, h⟩ := uniform_error P hP k i j
  refine ⟨δ, hd, fun m f g hs => ?_⟩
  have hf (x) : f x ≤ 1 := (le_self_add.trans (hs x))
  have hg (x) : g x ≤ 1 := (le_add_self.trans (hs x))
  have hf' (x) := ne_top_of_le_ne_top ENNReal.one_ne_top (hf x)
  have hg' (x) := ne_top_of_le_ne_top ENNReal.one_ne_top (hg x)
  rw [← count_error P T (Equiv.refl _) hT k m f hf',
    ← count_error P U (Equiv.swap i j) hU k m g hg']
  apply h m (fun x => 1 - (f (dataOf x)).toReal)
    (fun x => 1 - (g (dataOf (swapScore (Equiv.swap i j) x))).toReal)
  · intro x
    apply sub_nonneg.mpr
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf (dataOf x))
  · intro x
    apply sub_nonneg.mpr
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hg (dataOf (swapScore (Equiv.swap i j) x)))
  · intro x
    have he : swapScore (Equiv.swap i j) (swapScore (Equiv.swap i j) x) = x := by
      funext a
      simp [swapScore]
    rw [he]
    have ha := ENNReal.toReal_mono ENNReal.one_ne_top (hs (dataOf x))
    rw [ENNReal.toReal_add (hf' _) (hg' _), ENNReal.toReal_one] at ha
    linarith

open MathlibExt.InformationTheory.MeasurePinsker

-- Apply the error bound to complementary indicators of an optimal testing event.
private lemma tv_bound {T U : Tree n} {k : ℕ} {δ : ℝ} (hd : 0 < δ) (hb : Bound T U k δ)
    (hp : ∀ m, IsProbabilityMeasure (countLaw T k m) ∧ IsProbabilityMeasure (countLaw U k m)) :
    Filter.limsup (fun m => tvDist (countLaw T k m) (countLaw U k m) / 2) Filter.atTop < 1 := by
  refine lt_of_le_of_lt ?_ (sub_lt_self 1 hd)
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _
    (fun _ => div_nonneg tvDist_nonneg (by norm_num))) (Filter.Eventually.of_forall ?_)
  intro m
  have hT := (hp m).1
  have hU := (hp m).2
  obtain ⟨A, hA, he⟩ := exists_add_compl_eq_one_sub_totalVariationDist
    (μ := countLaw T k m) (ν := countLaw U k m)
  have h := hb m (Aᶜ.indicator 1) (A.indicator 1)
    (fun x => by by_cases hx : x ∈ A <;> simp [hx])
  rw [lintegral_indicator_one hA.compl, lintegral_indicator_one hA] at h
  change δ ≤ (1 - (countLaw T k m).real Aᶜ) + (1 - (countLaw U k m).real A) at h
  rw [probReal_compl_eq_one_sub hA] at h he
  rw [tvDist_eq_two_mul_totalVariationDist]
  linarith

private lemma estimator_bound {T U : Tree n} {k : ℕ} {δ : ℝ} (hb : Bound T U k δ)
    (ht : rootedClades T ≠ rootedClades U) (m : ℕ)
    (e : Counts n k → PMF (Finset (Finset (Fin n)))) :
    min (successProbability T k m e) (successProbability U k m e) ≤ 1 - δ / 2 := by
  have h := hb m (fun x => e x (rootedClades T)) (fun x => e x (rootedClades U)) (by
    intro x
    rw [← sum_pair (f := ⇑(e x)) ht]
    exact (sum_le_sum_of_subset (subset_univ _)).trans
      ((tsum_fintype _).symm.trans (PMF.tsum_coe (e x))).le)
  unfold successProbability
  apply min_le_iff.mpr
  by_contra! ha
  linarith

open ProbabilityTheory Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Domains.Biology.Phylogenetics

private lemma rate_eq : cfnRate = TwoStateRateMLE.rateMatrix 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cfnRate, TwoStateRateMLE.rateMatrix]

private def time : ℝ := Real.log 2 / 2

private lemma time_pos : 0 < time :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

private def edge (i j : Fin 2) : ℝ := if i = j then 3 / 4 else 1 / 4

private lemma transition (i j : Fin 2) : ctmcTransition cfnRate time i j = edge i j := by
  rw [rate_eq, TwoStateRateMLE.ctmcTransition_rateMatrix,
    show -2 * 1 * time = -Real.log 2 by unfold time; ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  unfold edge
  split <;> norm_num

private def stem (i : Fin n) (T : Tree n) : Tree n := .node time (.leaf i) time T

private def comb : Fin n → List (Fin n) → Tree n
  | i, [] => .leaf i
  | i, j :: xs => stem i (comb j xs)

private lemma comb_labels (i : Fin n) (xs : List (Fin n)) :
    leafLabels (comb i xs) = i :: xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons j xs ih => simp [comb, stem, leafLabels, ih]

private lemma comb_pos (i : Fin n) (xs : List (Fin n)) : (comb i xs).LengthsPos := by
  induction xs generalizing i with
  | nil => trivial
  | cons j xs ih => exact ⟨time_pos, trivial, time_pos, ih j⟩

-- Conditional likelihood of the subtree given the state just above its incoming edge.
private def msg (T : Tree n) (c : Col n) (a : Fin 2) : ℝ :=
  ∑ b, ctmcTransition cfnRate time a b *
    prune (fun l => Pi.single (c l) 1) (T.toTree cfnRate) b

private lemma msg_leaf (i : Fin n) (c : Col n) (a : Fin 2) :
    msg (.leaf i) c a = edge a (c i) := by
  simp [msg, BranchLengthTree.toTree, prune, Pi.single_apply, transition]

private lemma msg_stem (i : Fin n) (T : Tree n) (c : Col n) (a : Fin 2) :
    msg (stem i T) c a =
      edge a 0 * (edge 0 (c i) * msg T c 0) + edge a 1 * (edge 1 (c i) * msg T c 1) := by
  conv_lhs =>
    rw [msg, Fin.sum_univ_two, transition, transition]
  rw [← msg_leaf i c 0, ← msg_leaf i c 1]
  rfl

private lemma lik_stem (i : Fin n) (T : Tree n) (c : Col n) :
    lik (stem i T) c = 1 / 2 * (edge 0 (c i) * msg T c 0) +
      1 / 2 * (edge 1 (c i) * msg T c 1) := by
  rw [lik, BranchLengthTree.columnLik, likelihood_eq_sum_prune, Fin.sum_univ_two,
    ← msg_leaf i c 0, ← msg_leaf i c 1]
  rfl

private lemma edge_flip (b : Fin 2) :
    edge 0 (1 - b) = edge 1 b ∧ edge 1 (1 - b) = edge 0 b := by
  fin_cases b <;> simp [edge]

private lemma msg_flip (i : Fin n) (xs : List (Fin n)) (c : Col n) :
    msg (comb i xs) (flip c) 0 = msg (comb i xs) c 1 ∧
    msg (comb i xs) (flip c) 1 = msg (comb i xs) c 0 := by
  induction xs generalizing i with
  | nil => simpa [comb, msg_leaf, flip] using edge_flip (c i)
  | cons j xs ih =>
    simp only [comb, msg_stem, (ih j).1, (ih j).2]
    simp only [flip, (edge_flip (c i)).1, (edge_flip (c i)).2]
    constructor <;> rw [add_comm] <;> rfl

private lemma lik_flip (i j : Fin n) (xs : List (Fin n)) (c : Col n) :
    lik (comb i (j :: xs)) (flip c) = lik (comb i (j :: xs)) c := by
  simp only [comb, lik_stem, (msg_flip j xs c).1, (msg_flip j xs c).2]
  simp only [flip, (edge_flip (c i)).1, (edge_flip (c i)).2, add_comm]

private lemma msg_congr (i : Fin n) (xs : List (Fin n)) (c d : Col n)
    (h : ∀ x ∈ i :: xs, c x = d x) (a : Fin 2) :
    msg (comb i xs) c a = msg (comb i xs) d a := by
  induction xs generalizing i a with
  | nil => simp [comb, msg_leaf, h i (by simp)]
  | cons j xs ih =>
    have he := ih j (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [comb, msg_stem, he, h i (by simp)]

private lemma msg_bias (i : Fin n) (xs : List (Fin n)) (c : Col n)
    (h : ∀ x ∈ i :: xs, c x = 0) :
    0 < msg (comb i xs) c 1 ∧ msg (comb i xs) c 1 < msg (comb i xs) c 0 := by
  induction xs generalizing i with
  | nil => norm_num [comb, msg_leaf, h i (by simp), edge]
  | cons j xs ih =>
    have he := ih j (fun x hx => h x (List.mem_cons_of_mem _ hx))
    norm_num [comb, msg_stem, edge, h i (by simp)]
    constructor <;> linarith

-- With only the first leaf in state one, its distance from the all-zero tail matters.
-- The tail favors state zero at its incoming edge, giving a strict likelihood difference.
private lemma different_lik (i j r : Fin n) (xs : List (Fin n)) (hij : i ≠ j)
    (hi : i ∉ r :: xs) : ∃ c, lik (comb i (j :: r :: xs)) c ≠ lik (comb j (i :: r :: xs)) c := by
  let c : Col n := fun a => if a = i then 1 else 0
  have hc : c i = 1 := ite_eq_left rfl
  have hj : c j = 0 := ite_eq_right hij.symm
  have hz := msg_bias r xs c (fun x hx => ite_eq_right (by rintro rfl; contradiction))
  refine ⟨c, ne_of_gt ?_⟩
  simp only [comb, lik_stem, msg_stem, hc, hj]
  norm_num [edge]
  linarith

private lemma exchanged (i j r : Fin n) (xs : List (Fin n))
    (hi : i ∉ r :: xs) (hj : j ∉ r :: xs) (c : Col n) :
    lik (comb j (i :: r :: xs)) (relabel (Equiv.swap i j) c) =
      lik (comb i (j :: r :: xs)) c := by
  have he := msg_congr r xs (relabel (Equiv.swap i j) c) c (by
    intro x hx
    have hxi : x ≠ i := by rintro rfl; contradiction
    have hxj : x ≠ j := by rintro rfl; contradiction
    simp [relabel, Equiv.swap_apply_of_ne_of_ne hxi hxj])
  simp only [comb, lik_stem, msg_stem, he]
  simp [relabel]

private lemma clade_labels (T : Tree n) (A : Finset (Fin n)) (h : A ∈ rootedClades T)
    (x : Fin n) (hx : x ∈ A) : x ∈ leafLabels T := by
  induction T with
  | leaf i =>
    simp [rootedClades] at h
    simpa [h, leafLabels] using hx
  | node a l b r hl hr =>
    simp only [rootedClades, mem_insert, mem_union] at h
    rw [leafLabels]
    rcases h with rfl | h | h
    · exact List.mem_toFinset.mp hx
    · exact List.mem_append_left _ (hl h)
    · exact List.mem_append_right _ (hr h)

private lemma different_clades (i j r : Fin n) (xs : List (Fin n))
    (hij : i ≠ j) (hi : i ∉ r :: xs) (hj : j ∉ r :: xs) :
    rootedClades (comb i (j :: r :: xs)) ≠ rootedClades (comb j (i :: r :: xs)) := by
  let A := (j :: r :: xs).toFinset
  have h₁ : A ∈ rootedClades (comb i (j :: r :: xs)) := by
    rw [comb, stem, rootedClades]
    apply mem_insert_of_mem
    apply mem_union_right
    rw [comb, stem, rootedClades, leafLabels, comb_labels]
    exact mem_insert_self _ _
  intro he
  rw [he, comb, stem, rootedClades, leafLabels, comb_labels, rootedClades] at h₁
  have ha : i ∉ A := by simpa [A, hij] using hi
  have hb : j ∈ A := by simp [A]
  have hr : r ∈ A := by simp [A]
  simp only [mem_insert, mem_union, mem_singleton] at h₁
  rcases h₁ with h | h | h
  · exact ha (by rw [h]; simp)
  · rw [h, mem_singleton] at hr
    exact hj (by simp [hr])
  · have h' := clade_labels _ _ h j hb
    rw [comb_labels, List.mem_cons] at h'
    exact h'.elim (Ne.symm hij) hj

private lemma labels_eq (T : Tree n) : TwoStateRateMLE.leafLabels T = leafLabels T := by
  induction T with
  | leaf => rfl
  | node a l b r hl hr => simp [TwoStateRateMLE.leafLabels, leafLabels, hl, hr]

private lemma column_law (T : Tree n) (h : T.LengthsPos)
    (hl : leafLabels T = List.ofFn (fun i : Fin n => i)) :
    ∃ P : Law (Col n), ∀ c, lik T c = P.p c := by
  have ht : TwoStateRateMLE.IsPhylogeny T := by
    rw [TwoStateRateMLE.IsPhylogeny, labels_eq, hl]
    exact ⟨List.nodup_ofFn.mpr Function.injective_id, fun i =>
      List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  refine ⟨⟨TwoStateRateMLE.leafProb T 1, TwoStateRateMLE.leafProb_pos one_pos h,
    TwoStateRateMLE.sum_leafProb ht 1⟩, ?_⟩
  intro c
  rw [lik, rate_eq]
  rfl

end

/-- **Statistical inconsistency of phylogeny reconstruction from whole-sequence k-mer counts.** For
each `n ≥ 3`, there exist two trees with positive branch lengths and exactly the labels `Fin n` that
have nonisomorphic rooted topologies and distinct CFN column laws. They can be chosen independently
of `k`. For every fixed `k`, their joint count laws are probability measures, their normalized total
variation has limsup below one, and for some `ε > 0` every count-only estimator has success at most
`1 - ε` on at least one tree, uniformly for `m ≥ k`. The constant may depend on `k` and the trees,
but not on the estimator or sequence length. This bounds worst-case reconstruction error; counting
words in separate blocks is outside the observation model.

Source: Wai-Tong Louis Fan, Brandon Legried and Sebastien Roch,
*An impossibility result for phylogeny reconstruction from k-mer counts*, Ann. Appl. Probab. 32
(2022), no. 6, https://doi.org/10.1214/22-AAP1805; arXiv:2010.14460v2, Theorem 1 and Section 3.1.
The source does not prove the case `k = 0`.
Rooted clades distinguish the source's three-leaf trees `((A,C),B)` and `((A,B),C)`.
Mathlib's `tvDist` is divided by two to use probability TV with maximum one. -/
public theorem statisticalInconsistency (n : ℕ) (hn : 3 ≤ n) :
    ∃ T₁ T₂ : BranchLengthTree (Fin n),
      T₁.LengthsPos ∧ T₂.LengthsPos ∧
      (leafLabels T₁).Perm (List.ofFn (fun i : Fin n => i)) ∧
      (leafLabels T₂).Perm (List.ofFn (fun i : Fin n => i)) ∧
      rootedClades T₁ ≠ rootedClades T₂ ∧
      (∃ c : Fin n → Fin 2,
        T₁.columnLik cfnRate (fun _ => 1 / 2) c ≠
          T₂.columnLik cfnRate (fun _ => 1 / 2) c) ∧
      ∀ k : ℕ,
        (∀ m : ℕ, IsProbabilityMeasure (countLaw T₁ k m) ∧
          IsProbabilityMeasure (countLaw T₂ k m)) ∧
        Filter.limsup (fun m : ℕ => tvDist (countLaw T₁ k m) (countLaw T₂ k m) / 2)
          Filter.atTop < 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, k ≤ m →
          ∀ estimator : (Fin n → (Fin k → Fin 2) → ℕ) → PMF (Finset (Finset (Fin n))),
            min (successProbability T₁ k m estimator) (successProbability T₂ k m estimator)
              ≤ 1 - ε
    := by
  obtain ⟨i, j, r, xs, he⟩ : ∃ i j r xs, List.ofFn (fun i : Fin n => i) = i :: j :: r :: xs := by
    have h : 3 ≤ (List.ofFn (fun i : Fin n => i)).length := by simpa using hn
    generalize List.ofFn (fun i : Fin n => i) = l at h ⊢
    match l with
    | [] | [_] | [_, _] => simp at h
    | i :: j :: r :: xs => exact ⟨i, j, r, xs, rfl⟩
  have hnd : (List.ofFn (fun i : Fin n => i)).Nodup :=
    List.nodup_ofFn.mpr Function.injective_id
  rw [he, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  have hij := hnd.1.1
  have hi := hnd.1.2
  have hj := hnd.2.1
  let T := comb i (j :: r :: xs)
  let U := comb j (i :: r :: xs)
  have hT : leafLabels T = List.ofFn (fun i : Fin n => i) := (comb_labels _ _).trans he.symm
  have hU : (leafLabels U).Perm (List.ofFn (fun i : Fin n => i)) := by
    rw [he, comb_labels]
    exact List.Perm.swap _ _ _
  have ht := different_clades i j r xs hij hi hj
  refine ⟨T, U, comb_pos _ _, comb_pos _ _, by rw [hT], hU, ht,
    different_lik i j r xs hij hi, fun k => ?_⟩
  obtain ⟨P, hP⟩ := column_law T (comb_pos _ _) hT
  have hf (c) : P.p (flip c) = P.p c := by
    rw [← hP, ← hP]
    exact lik_flip _ _ _ _
  have hu (c) : lik U (relabel (Equiv.swap i j) c) = P.p c :=
    (exchanged i j r xs hi hj c).trans (hP c)
  have hp (m) : IsProbabilityMeasure (countLaw T k m) ∧ IsProbabilityMeasure (countLaw U k m) :=
    ⟨count_probability P T (Equiv.refl _) hP k m, count_probability P U _ hu k m⟩
  obtain ⟨δ, hd, hb⟩ := count_bound P hf T U i j hP hu k
  exact ⟨hp, tv_bound hd hb hp, δ / 2, half_pos hd, fun m _ => estimator_bound hb ht m⟩

end WantedExt.Biology.PhylogenyKmerInconsistencyWanted
