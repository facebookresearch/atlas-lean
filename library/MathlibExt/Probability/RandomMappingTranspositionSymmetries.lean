/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Transposition symmetries of a random mapping

Sample one endofunction uniformly. Count unordered pairs of labels whose transposition
commutes with the map, so that all directed edges (including loops) are preserved. If
$C$ counts pairs of sibling leaves, $A$ counts fixed points with no incoming edge except
their own loop, and $B$ counts two-cycles with no incoming edges from outside, then the
number of transposition symmetries is exactly $T=C+\binom A2+B$. A vertex with more than
two leaf children contributes once per pair of those children, not just once.

The mean of $C$ is asymptotic to $ne^{-2}/2$; its variance divided by $n$ tends to
$e^{-2}/2+e^{-3}-e^{-4}$. In contrast, the residual $D=T-C$ has a limiting distribution
obtained from independent Poisson counts $A,B$ with means $e^{-1},e^{-2}/2$. The probability
that every transposition is a sibling swap tends to $(1+e^{-1})\exp(-e^{-1}-e^{-2}/2)$.
Although the exceptional count stays of order one, its covariance with $C$ tends to
$-e^{-4}$. These are statements about transpositions only, not the whole automorphism group.

Deleting a marked bare component leaves a uniform map on the complement. The same counting
principle for prescribed missing images counts single, overlapping and disjoint sibling
pairs. A shared label forces three leaves to choose one image; two disjoint pairs can
choose their images independently in the complement, including the same image. The
second-order log expansion matters because the disjoint-pair term and squared mean are
both quadratic before cancellation.

Source: Alan Frieze and Michał Karoński, *Introduction to Random Graphs*, authors' PDF dated
14 December 2026, [§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494), for the
uniform mapping and functional-digraph model only. The
classification, counts and limits are derived here.
-/

open Finset Function Equiv Filter Topology ProbabilityTheory
open scoped NNReal
namespace MathlibExt.Probability.RandomMappingTranspositionSymmetries

private abbrev pairs (V : Type*) [Fintype V] := (univ : Finset V).powersetCard 2

private abbrev outside {V} (f : V → V) (s : Finset V) := ∀ z, z ∉ s → f z ∉ s

private abbrev sibling {V} (f : V → V) (s : Finset V) :=
  (∀ z, f z ∉ s) ∧ ∀ x ∈ s, ∀ y ∈ s, f x = f y

private abbrev loopAt {V} (f : V → V) (x : V) := f x = x ∧ ∀ z, f z = x → z = x

private abbrev twoAt {V} (f : V → V) (s : Finset V) :=
  outside f s ∧ ∀ x ∈ s, f x ∈ s ∧ f x ≠ x

private abbrev commutes {V} [DecidableEq V] (f : V → V) (s : Finset V) :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ z, f (swap a b z) = swap a b (f z)

/-- **Pairs of sibling leaves.** Each unordered pair of labels of indegree zero with the
same image counts once; the parent need not have degree two.

Source: defined here in the uniform mapping model of Frieze–Karoński, authors' PDF dated
14 December 2026, [§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def siblings {V} [Fintype V] [DecidableEq V] (f : V → V) :=
  (((univ : Finset V).powersetCard 2).filter (fun s ↦ (∀ z, f z ∉ s) ∧ ∀ x ∈ s, ∀ y ∈ s, f x =
      f y)).card

/-- **Transposition symmetries.** Count unordered pairs whose swap commutes with the
endofunction at every input, i.e. preserves directed functional edges.

Source: defined here for the uniform mapping model of Frieze–Karoński, authors' PDF dated
14 December 2026, [§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def transpositions {V} [Fintype V] [DecidableEq V] (f : V → V) :=
  (((univ : Finset V).powersetCard 2).filter (fun s ↦ ∀ a ∈ s, ∀ b ∈ s, ∀ z, f (swap a b z) =
      swap a b (f z))).card

/-- **Isolated fixed points.** A loop counts only if it has no other preimages.

Source: the functional digraph of Frieze–Karoński, authors' PDF dated 14 December 2026,
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def bareLoops {V} [Fintype V] [DecidableEq V] (f : V → V) :=
  (univ.filter (fun x ↦ f x = x ∧ ∀ z, f z = x → z = x)).card

/-- **Bare two-cycle components.** Both arrows stay in the pair and traverse it, and
there are no incoming edges from outside. A two-cycle with an attached tree does not count.

Source: the functional digraph of Frieze–Karoński, authors' PDF dated 14 December 2026,
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494). -/
@[expose] public def bareTwos {V} [Fintype V] [DecidableEq V] (f : V → V) :=
  (((univ : Finset V).powersetCard 2).filter (fun s ↦ (∀ z, z ∉ s → f z ∉ s) ∧ ∀ x ∈ s, f x ∈ s ∧
      f x ≠ x)).card

/-- **Exceptional swaps.** Remove the transpositions explained by leaf siblings.

Source: defined here for the transposition decomposition. -/
@[expose] public def residual {V} [Fintype V] [DecidableEq V] (f : V → V) :=
  transpositions f - siblings f

private lemma loop_set {V} (f : V → V) (s : Finset V) :
    (∀ x ∈ s, loopAt f x) ↔ outside f s ∧ ∀ x ∈ s, f x = x := by
  constructor
  · intro h
    refine ⟨?_, fun x hx ↦ (h x hx).1⟩
    intro z hz e
    exact hz (((h _ e).2 z rfl).symm ▸ e)
  · rintro ⟨h, F⟩ x hx
    refine ⟨F x hx, fun z e ↦ ?_⟩
    by_cases hz : z ∈ s
    · exact (F z hz).symm.trans e
    · exact (h z hz (e ▸ hx)).elim

private lemma commute_pair {V} [DecidableEq V] (f : V → V) {a b : V} (ne : a ≠ b) :
    commutes f {a, b} ↔ outside f {a, b} ∧ f b = swap a b (f a) := by
  have eq : commutes f {a, b} ↔ ∀ z, f (swap a b z) = swap a b (f z) := by
    constructor
    · intro h
      exact h a (by simp) b (by simp)
    · intro h x hx y hy
      change ∀ z, f (swap a b z) = swap a b (f z) at h
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | simp | exact h | simpa only [swap_comm y x] using h
  rw [eq]
  constructor
  · intro h
    refine ⟨?_, by simpa only [swap_apply_left] using h a⟩
    intro z hz bad
    simp only [mem_insert, mem_singleton, not_or] at hz bad
    have e := h z
    rw [swap_apply_of_ne_of_ne hz.1 hz.2] at e
    rcases bad with ha | hb <;> simp_all [swap_apply_left, swap_apply_right]
  · rintro ⟨o, h⟩ z
    by_cases za : z = a
    · subst z
      simpa only [swap_apply_left] using h
    · by_cases zb : z = b
      · subst z
        rw [swap_apply_right, h, swap_apply_self]
      · have v := o z (by simp [za, zb])
        simp only [mem_insert, mem_singleton, not_or] at v
        rw [swap_apply_of_ne_of_ne za zb, swap_apply_of_ne_of_ne v.1 v.2]

private lemma types {V} [DecidableEq V] (f : V → V) {s : Finset V} (hs : s.card = 2) :
    commutes f s ↔ sibling f s ∨ (∀ x ∈ s, loopAt f x) ∨ twoAt f s := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp hs
  rw [commute_pair f ne, loop_set]
  let s : Finset V := {a, b}
  have sb : sibling f s ↔ outside f s ∧ f a ∉ s ∧ f b = f a := by
    constructor
    · rintro ⟨h, c⟩
      exact ⟨fun z _ ↦ h z, h a, c b (by simp [s]) a (by simp [s])⟩
    · rintro ⟨o, ha, hb⟩
      constructor
      · intro z
        by_cases hz : z ∈ s
        · rcases mem_insert.mp hz with rfl | hh
          · exact ha
          · obtain rfl := mem_singleton.mp hh
            simpa [hb] using ha
        · exact o z hz
      · intro x hx y hy
        simp only [s, mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hb]
  change _ ↔ sibling f s ∨ _
  rw [sb]
  simp only [s, mem_insert, mem_singleton, twoAt] at *
  by_cases A : f a = a <;> by_cases B :
      f a = b <;> simp_all [swap_apply_of_ne_of_ne, swap_apply_left, swap_apply_right]
  grind

private lemma exclusive {V} (f : V → V) {s : Finset V} (hs : s.card = 2) :
    ¬(sibling f s ∧ ((∀ x ∈ s, loopAt f x) ∨ twoAt f s)) ∧ ¬((∀ x ∈ s, loopAt f x) ∧
    twoAt f s) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
  constructor
  · rintro ⟨⟨v, _⟩, h | h⟩
    · exact v x (by rw [(h x hx).1]; exact hx)
    · exact v x (h.2 x hx).1
  · rintro ⟨h, t⟩
    exact (t.2 x hx).2 (h x hx).1

private lemma indicator3 (p a b c : Prop) [Decidable p] [Decidable a] [Decidable b] [Decidable c]
    (e : p ↔ a ∨ b ∨ c) (d : ¬(a ∧ (b ∨ c)) ∧ ¬(b ∧ c)) :
    (if p then 1 else (0 : ℕ)) = (if a then 1 else 0) + (if b then 1 else 0) +
    (if c then 1 else 0) := by
  split_ifs <;> simp_all

-- The cases do not require the map to be invertible.
/-- **When a specified swap is a symmetry.** For two distinct labels $a$, $b$, the transposition of
$a$ and $b$ commutes with $f$ if and only if no third label maps to either of them, and either $a$
and $b$ have one common image outside the pair, or both are fixed, or they map to each other.

Source: derived here by evaluating commutation at the two labels and off the pair. -/
public theorem swap_iff {V : Type*} [DecidableEq V] (f : V → V) {a b : V} (ne : a ≠ b) :
    Function.Commute f (Equiv.swap a b) ↔
      (∀ z, z ≠ a → z ≠ b → f z ≠ a ∧ f z ≠ b) ∧
      ((f a = f b ∧ f a ≠ a ∧ f a ≠ b) ∨ (f a = a ∧ f b = b) ∨ (f a = b ∧ f b = a)) := by
  have e : commutes f {a, b} ↔ Function.Commute f (Equiv.swap a b) := by
    constructor
    · intro h
      exact h a (by simp) b (by simp)
    · intro h x hx y hy
      change ∀ z, f (swap a b z) = swap a b (f z) at h
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals first | simp | exact h | simpa only [swap_comm y x] using h
  rw [← e, commute_pair f ne]
  have o : outside f {a, b} ↔ ∀ z, z ≠ a → z ≠ b → f z ≠ a ∧ f z ≠ b := by
    simp only [outside, mem_insert, mem_singleton, not_or, and_imp]
  rw [o]
  apply and_congr_right
  intro _
  by_cases x : f a = a
  · simp [x, ne, eq_comm]
  by_cases y : f a = b
  · simp [y, Ne.symm ne, eq_comm]
  · simp [x, y, swap_apply_of_ne_of_ne x y, eq_comm]

-- Every commuting transposition either exchanges sibling leaves, exchanges two isolated fixed
-- points, or acts within a single bare two-cycle component.
/-- **Exact decomposition.** For every map $f$ on a finite set, $T=C+\binom A2+B$, where $T$ counts
the transpositions that commute with $f$, $C$ counts sibling pairs, $A$ isolated fixed points and
$B$ bare two-cycle components.

Source: derived here by applying commutation at the swapped labels and at all other inputs. -/
public theorem decomposition {V} [Fintype V] [DecidableEq V] (f : V → V) :
    transpositions f = siblings f + (bareLoops f).choose 2 + bareTwos f := by
  classical
  let L := univ.filter (loopAt f)
  have eq : (pairs V).filter (fun s ↦ ∀ x ∈ s, loopAt f x) = L.powersetCard 2 := by
    ext s
    simp [pairs, L, Finset.subset_iff]
    tauto
  have e (s) (h : s ∈ pairs V) : (if commutes f s then 1 else (0 : ℕ)) =
      (if sibling f s then 1 else 0) + (if ∀ x ∈ s, loopAt f x then 1 else 0) +
      (if twoAt f s then 1 else 0) := by
    have c := (mem_powersetCard.mp h).2
    exact indicator3 _ _ _ _ (types f c) (exclusive f c)
  change ((pairs V).filter (commutes f)).card = ((pairs V).filter (sibling f)).card +
      L.card.choose 2 + ((pairs V).filter (twoAt f)).card
  rw [← card_powersetCard, ← eq]
  simp only [card_filter]
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib]

noncomputable section
/-! ## Marked maps and free complements -/

private abbrev out {V} (s : Finset V) := {x : V // x ∉ s}

private def put {V : Type*} [DecidableEq V] (s : Finset V) (g : s → V) (q : out s → out s) (x : V) :
    V := if h : x ∈ s then g ⟨x, h⟩ else (q ⟨x, h⟩).val

private abbrev mark {V : Type*} (s : Finset V) (g : s → V) (f : V → V) :=
    outside f s ∧ ∀ x : s, f x = g x

private lemma put_in {V} [DecidableEq V] (s : Finset V) (g : s → V) (q : out s → out s) (x : s) :
    put s g q x = g x := dite_eq_left x.2

private lemma put_out {V} [DecidableEq V] (s : Finset V) (g : s → V) (q : out s →
    out s) (x : out s) : put s g q x = (q x).val := dite_eq_right x.2

private lemma marked_iff {V} [DecidableEq V] {s : Finset V} {g : s → V} {f : V → V} :
    mark s g f ↔ ∃ q, put s g q = f := by
  constructor
  · rintro ⟨o, h⟩
    let q (x : out s) : out s := ⟨f x, o x x.2⟩
    refine ⟨q, ?_⟩
    funext x
    by_cases e : x ∈ s
    · exact (put_in s g q ⟨x, e⟩).trans (h ⟨x, e⟩).symm
    · exact put_out s g q ⟨x, e⟩
  · rintro ⟨q, rfl⟩
    refine ⟨?_, put_in s g q⟩
    intro z hz
    rw [show put s g q z = (q ⟨z, hz⟩).val from put_out s g q ⟨z, hz⟩]
    exact (q _).2

private lemma put_inj {V M} [DecidableEq V] {s : Finset V} {g : M → s → V} (inj : Injective g) :
    Injective (fun z : M × (out s → out s) ↦ put s (g z.1) z.2) := by
  rintro ⟨i, q⟩ ⟨j, r⟩ eq
  apply Prod.ext
  · apply inj
    funext x
    exact (put_in s (g i) q x).symm.trans ((congrFun eq x).trans (put_in s (g j) r x))
  · funext x
    apply Subtype.ext
    exact (put_out s (g i) q x).symm.trans ((congrFun eq x).trans (put_out s (g j) r x))

private lemma sum_marks {V M : Type*} [DecidableEq V] [Fintype V] [Fintype M] (s : Finset V)
    (g : M → s → V) (inj : Injective g) (P : (V → V) → Prop) [DecidablePred P] (eq : ∀ f, P f ↔ ∃ i,
    mark s (g i) f) (F : (V → V) → ℕ) :
    (∑ f, if P f then F f else 0) = ∑ i : M, ∑ q : out s → out s, F (put s (g i) q) := by
  classical
  rw [← sum_filter, ← Fintype.sum_prod_type (fun z : M × (out s → out s) ↦ F (put s (g z.1) z.2))]
  symm
  apply sum_bij (fun z _ ↦ put s (g z.1) z.2)
  · rintro ⟨i, q⟩ _
    exact mem_filter.mpr ⟨mem_univ _, (eq _).mpr ⟨i, marked_iff.mpr ⟨q, rfl⟩⟩⟩
  · intro a _ b _ e
    exact put_inj inj e
  · intro f hf
    obtain ⟨i, hi⟩ := (eq f).mp (mem_filter.mp hf).2
    obtain ⟨q, rfl⟩ := marked_iff.mp hi
    exact ⟨(i, q), mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma out_card {V} [Fintype V] [DecidableEq V] (s : Finset V) :
    Fintype.card (out s) = Fintype.card V - s.card := by
  let e : out s ≃ ↥(sᶜ : Finset V) := Equiv.subtypeEquivRight fun _ ↦ mem_compl.symm
  rw [Fintype.card_congr e, Fintype.card_coe, card_compl]

private lemma one_mark {V} [DecidableEq V] [Fintype V] (s : Finset V) (g : s → V) (P : (V → V) →
    Prop) [DecidablePred P] (e : ∀ f, P f ↔ mark s g f) (F :
    (V → V) → ℕ) : (∑ f, if P f then F f else 0) = ∑ q : out s → out s, F (put s g q) := by
  simpa using sum_marks s (fun _ : Unit ↦ g) (fun _ _ _ ↦ Subsingleton.elim ..) P (fun f ↦
      by simpa using e f) F

private lemma count_leaf {V M} [Fintype V] [DecidableEq V] [Fintype M]
    (s : Finset V) (c : s → M) (onto : Surjective c) (P : (V → V) → Prop) [DecidablePred P]
    (e : ∀ f, P f ↔ (∀ z, f z ∉ s) ∧ ∀ x y : s, c x = c y → f x = f y) :
        (∑ f, if P f then 1 else (0 : ℕ)) = (Fintype.card V - s.card) ^ (Fintype.card V - s.card +
        Fintype.card M) := by
  classical
  let g (v : M → out s) (x : s) : V := v (c x)
  have inj : Injective g := by
    intro v w eq
    funext i
    obtain ⟨x, rfl⟩ := onto i
    exact Subtype.ext (congrFun eq x)
  have ok (f : V → V) : P f ↔ ∃ i, mark s (g i) f := by
    rw [e]
    constructor
    · rintro ⟨av, co⟩
      let i (k : M) : out s := ⟨f (onto k).choose, av _⟩
      exact ⟨i, fun z _ ↦ av z, fun x ↦ co x (onto (c x)).choose (onto _).choose_spec.symm⟩
    · rintro ⟨i, o, h⟩
      constructor
      · intro z
        by_cases hz : z ∈ s
        · rw [show f z = g i ⟨z, hz⟩ from h ⟨z, hz⟩]
          exact (i _).2
        · exact o z hz
      · intro x y eq
        rw [h x, h y]
        dsimp [g]
        rw [eq]
  rw [sum_marks s g inj P ok (fun _ ↦ 1)]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, out_card, Nat.cast_id]
  rw [pow_add, mul_comm]

private lemma leaf_one {V} [Fintype V] [DecidableEq V] (s : Finset V) (ne : s.Nonempty) :
    (∑ f, if sibling f s then 1 else (0 : ℕ)) = (Fintype.card V - s.card) ^
    (Fintype.card V - s.card + 1) := by
  obtain ⟨x, hx⟩ := ne
  have h := count_leaf s (fun _ ↦ ()) (fun _ ↦ ⟨⟨x, hx⟩, rfl⟩) (fun f ↦ sibling f s) (fun f ↦
      by unfold sibling; simp only [eq_self, true_implies, Subtype.forall])
  simpa using h

private lemma leaf_two {V} [Fintype V] [DecidableEq V] {s t : Finset V} (hs : s.card =
    2) (ht : t.card = 2) (dis : Disjoint s t) : (∑ f, if sibling f s ∧ sibling f t then 1 else
    (0 : ℕ)) = (Fintype.card V - (s ∪ t).card) ^ (Fintype.card V - (s ∪ t).card + 2) := by
  let c (x : ↥(s ∪ t)) := decide (x.val ∈ s)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < t.card by omega)
  have onto : Surjective c := by
    intro i
    cases i
    · exact ⟨⟨b, mem_union_right _ hb⟩, by simp [c, show b ∉ s from fun h ↦
          disjoint_left.mp dis h hb]⟩
    · exact ⟨⟨a, mem_union_left _ ha⟩, by simp [c, ha]⟩
  have eq (f : V → V) : sibling f s ∧ sibling f t ↔ (∀ z, f z ∉ s ∪ t) ∧ ∀ x y :
      ↥(s ∪ t), c x = c y → f x = f y := by
    constructor
    · rintro ⟨⟨ls, cs⟩, lt, ct⟩
      refine ⟨fun z ↦ by simp [ls z, lt z], ?_⟩
      intro x y h
      have e : x.val ∈ s ↔ y.val ∈ s := by
        simpa [c] using h
      by_cases a : x.val ∈ s
      · exact cs x a y (e.mp a)
      · exact ct x ((mem_union.mp x.2).resolve_left a) y ((mem_union.mp y.2).resolve_left
            (mt e.mpr a))
    · rintro ⟨h, H⟩
      refine ⟨⟨fun z m ↦ h z (mem_union_left _ m), fun x hx y hy ↦ H ⟨x, mem_union_left _ hx⟩ ⟨y,
          mem_union_left _ hy⟩ (by simp [c, hx, hy])⟩, fun z m ↦ h z (mem_union_right _ m), ?_⟩
      intro x hx y hy
      exact H ⟨x, mem_union_right _ hx⟩ ⟨y, mem_union_right _ hy⟩ (by simp [c, show x ∉ s from
          fun g ↦ disjoint_left.mp dis g hx, show y ∉ s from fun g ↦ disjoint_left.mp dis g hy])
  simpa using count_leaf (s ∪ t) c onto _ eq

private lemma leaf_overlap {V} [Fintype V] [DecidableEq V] {s t : Finset V} (x : V) (hx : x ∈ s)
    (hy : x ∈ t) : (∑ f, if sibling f s ∧ sibling f t then 1 else (0 : ℕ)) =
    (Fintype.card V - (s ∪ t).card) ^ (Fintype.card V - (s ∪ t).card + 1) := by
  have e (f : V → V) : sibling f s ∧ sibling f t ↔ sibling f (s ∪ t) := by
    constructor
    · rintro ⟨⟨hs, cs⟩, ht, ct⟩
      refine ⟨fun z ↦ by simp [hs z, ht z], ?_⟩
      have same (v) (hv : v ∈ s ∪ t) : f v = f x :=
          (mem_union.mp hv).elim (fun h ↦ cs v h x hx) (fun h ↦ ct v h x hy)
      exact fun a ha b hb ↦ (same a ha).trans (same b hb).symm
    · rintro ⟨h, c⟩
      exact ⟨⟨fun z hs ↦ h z (mem_union_left _ hs), fun a ha b hb ↦ c a (mem_union_left _ ha) b
          (mem_union_left _ hb)⟩, fun z ht ↦ h z (mem_union_right _ ht), fun a ha b hb ↦
          c a (mem_union_right _ ha) b (mem_union_right _ hb)⟩
  simp_rw [e]
  exact leaf_one _ ⟨x, mem_union_left _ hx⟩

private abbrev nV (V : Type*) [Fintype V] := Fintype.card V

private abbrev Lset {V} [Fintype V] [DecidableEq V] (f : V → V) := univ.filter (loopAt f)

private abbrev Tset {V} [Fintype V] [DecidableEq V] (f : V → V) := (pairs V).filter (twoAt f)
/-! ## Deletion of isolated components -/

private lemma pair_sum {V : Type*} [Fintype V] [DecidableEq V] (P : Finset V →
    Prop) [DecidablePred P] :
    (∑ x : V, ∑ y : V, if x ≠ y ∧ P {x, y} then 1 else (0 : ℕ)) = 2 *
        ((pairs V).filter P).card := by
  let z := (univ : Finset (V × V)).filter (fun t ↦ t.1 ≠ t.2 ∧ P {t.1, t.2})
  rw [← Fintype.sum_prod_type (fun t : V × V ↦ if t.1 ≠ t.2 ∧ P {t.1, t.2} then 1 else (0 : ℕ)),
    ← card_filter]
  change z.card = _
  have maps (t) (ht : t ∈ z) : {t.1, t.2} ∈ (pairs V).filter P := by
    have h := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair h.1⟩, h.2⟩
  rw [card_eq_sum_card_fiberwise maps]
  have row (s) (hs : s ∈ (pairs V).filter P) : (z.filter (fun t ↦ {t.1, t.2} = s)).card = 2 := by
    obtain ⟨m, p⟩ := mem_filter.mp hs
    obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp m).2
    have eq : z.filter (fun t ↦ ({t.1, t.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩
      simp only [z, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨uv, _⟩, h⟩
        have hu : u ∈ ({a, b} : Finset V) := h ▸ mem_insert_self ..
        have hv : v ∈ ({a, b} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hu hv
        grind
      · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
        · exact ⟨⟨ne, p⟩, rfl⟩
        · exact ⟨⟨Ne.symm ne, pair_comm v u ▸ p⟩, pair_comm u v⟩
    rw [eq, card_pair (fun h ↦ ne (congrArg Prod.fst h))]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul, mul_comm]
  rfl

private abbrev leaf {V} (f : V → V) (x : V) := ∀ z, f z ≠ x

private abbrev singleArrow {V} (f : V → V) (x y : V) := f x = y ∧ ∀ z, f z = y → z = x

private lemma siblings_order {V} [Fintype V] [DecidableEq V] (f : V → V) :
    2 * siblings f = ∑ x, ∑ y, if x ≠ y ∧ leaf f x ∧ leaf f y ∧ f x = f y then 1 else (0 : ℕ) := by
  change 2 * ((pairs V).filter (sibling f)).card = _
  rw [← pair_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have g : sibling f {x, y} ↔ leaf f x ∧ leaf f y ∧ f x = f y := by
    simp [sibling, leaf, not_or, forall_and]
    tauto
  simp only [g]

private lemma two_order {V} [Fintype V] [DecidableEq V] (f : V → V) :
    2 * bareTwos f = ∑ x, ∑ y, if x ≠ y ∧ singleArrow f x y ∧ singleArrow f y x then 1 else
    (0 : ℕ) := by
  change 2 * ((pairs V).filter (twoAt f)).card = _
  rw [← pair_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases e : x = y
  · simp [e]
  have iff : twoAt f {x, y} ↔ singleArrow f x y ∧ singleArrow f y x := by
    constructor
    · rintro ⟨o, inside⟩
      have X := inside x (by simp)
      have Y := inside y (by simp)
      simp only [mem_insert, mem_singleton] at X Y
      have a := X.1.resolve_left X.2
      have b := Y.1.resolve_right Y.2
      refine ⟨⟨a, ?_⟩, b, ?_⟩ <;> intro z h <;> by_contra bad
      · have nz : z ≠ y := fun g ↦ e (b.symm.trans ((g ▸ h) : f y = y))
        exact o z (by simp [bad, nz]) (by simp [h])
      · have nz : z ≠ x := fun g ↦ e (((g ▸ h) : f x = x).symm.trans a)
        exact o z (by simp [bad, nz]) (by simp [h])
    · rintro ⟨⟨a, aa⟩, b, bb⟩
      constructor
      · intro z hz w
        simp only [mem_insert, mem_singleton, not_or] at hz w
        exact w.elim (fun v ↦ hz.2 (bb z v)) (fun v ↦ hz.1 (aa z v))
      · intro z hz
        rcases mem_insert.mp hz with rfl | v
        · simp [a, Ne.symm e]
        · obtain rfl := mem_singleton.mp v
          simp [b, e]
  simp only [iff]

private lemma split_stats {U V X : Type*} [Fintype U] [Fintype V] [Fintype X] [DecidableEq U]
    [DecidableEq V] [DecidableEq X] (e : U ⊕ V ≃ X) (p : U → U) (q : V → V) (f : X → X) (h : ∀ i,
    f (e i) = e (Sum.map p q i)) : bareLoops f = bareLoops p + bareLoops q ∧ bareTwos f =
    bareTwos p + bareTwos q ∧ siblings f = siblings p + siblings q := by
  classical
  have lo (x : U ⊕ V) : loopAt f (e x) ↔ loopAt (Sum.map p q) x := by
    unfold loopAt
    rw [e.surjective.forall]
    simp only [h, e.injective.eq_iff]
  have ar (x y : U ⊕ V) : singleArrow f (e x) (e y) ↔ singleArrow (Sum.map p q) x y := by
    unfold singleArrow
    rw [e.surjective.forall]
    simp only [h, e.injective.eq_iff]
  have lf (x : U ⊕ V) : leaf f (e x) ↔ leaf (Sum.map p q) x := by
    unfold leaf
    rw [e.surjective.forall]
    simp only [h, ne_eq, e.injective.eq_iff]
  constructor
  · unfold bareLoops
    simp only [card_filter]
    rw [← e.sum_comp]
    simp_rw [lo]
    rw [Fintype.sum_sum_type]
    simp [loopAt, Sum.forall]
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_add, two_order, two_order, two_order, ← e.sum_comp]
    simp_rw [← e.sum_comp (fun y ↦ ite _ (1 : ℕ) 0)]
    simp only [ne_eq, e.injective.eq_iff, ar, Fintype.sum_sum_type, singleArrow, Sum.forall,
      Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      false_implies, false_and, and_false, ite_false,
      sum_const_zero, zero_add, add_zero]
    simp only [implies_true, and_true, true_and]
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [Nat.mul_add, siblings_order, siblings_order, siblings_order, ← e.sum_comp]
    simp_rw [← e.sum_comp (fun y ↦ ite _ (1 : ℕ) 0)]
    simp only [ne_eq, e.injective.eq_iff, lf, h, Fintype.sum_sum_type, leaf, Sum.forall,
      Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
      not_false_eq_true, implies_true, and_true, true_and, and_false, ite_false,
      sum_const_zero, zero_add, add_zero]

private lemma cut_stats {V} [Fintype V] [DecidableEq V] (s : Finset V) (p : s → s) (q : out s →
    out s) :
    let f := put s (fun x ↦ (p x).val) q
    bareLoops f = bareLoops p + bareLoops q ∧ bareTwos f = bareTwos p + bareTwos q ∧ siblings f =
        siblings p + siblings q := by
  apply split_stats (Equiv.sumCompl (fun x ↦ x ∈ s))
  rintro (x | x)
  · exact put_in ..
  · exact put_out ..

private lemma id_stats (U : Type*) [Fintype U] [DecidableEq U] :
    bareLoops (id : U → U) = nV U ∧ bareTwos (id : U → U) = 0 ∧ siblings (id : U → U) = 0 := by
  refine ⟨by simp [bareLoops], ?_, ?_⟩
  · have e := two_order (id : U → U)
    have no (x y : U) : ¬(x ≠ y ∧ singleArrow id x y ∧ singleArrow id y x) := fun h ↦ h.1 h.2.1.1
    simp only [no, ite_false, sum_const_zero] at e
    omega
  · have e := siblings_order (id : U → U)
    simp [leaf] at e
    omega

private lemma collapse_loop {V} [Fintype V] [DecidableEq V] (s : Finset V) (F : ℕ → ℕ → ℕ → ℕ) :
    (∑ f, if ∀ x ∈ s, loopAt f x then F (bareLoops f) (bareTwos f) (siblings f) else 0) = ∑ q :
        out s → out s, F (s.card + bareLoops q) (bareTwos q) (siblings q) := by
  rw [one_mark s (fun x ↦ x.val) _ (fun f ↦ (loop_set f s).trans (by simp [mark, Subtype.forall]))]
  apply sum_congr rfl
  intro q _
  have h := cut_stats s id q
  dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  have ⟨i, j, k⟩ := id_stats (↥s)
  simp only [id_eq, i, j, k, zero_add, nV, Fintype.card_coe] at h1 h2 h3
  rw [h1, h2, h3]

private lemma collapse_two {V} [Fintype V] [DecidableEq V] (s : Finset V) (hs : s.card = 2) (F : ℕ →
    ℕ → ℕ → ℕ) :
    (∑ f, if twoAt f s then F (bareLoops f) (bareTwos f) (siblings f) else 0) = ∑ q :
        out s → out s, F (bareLoops q) (1 + bareTwos q) (siblings q) := by
  obtain ⟨a, b, ne, es⟩ := card_eq_two.mp hs
  have ma : a ∈ s := es ▸ mem_insert_self ..
  have mb : b ∈ s := es ▸ mem_insert_of_mem (mem_singleton_self _)
  let p (x : s) : s := ⟨if x.val = a then b else a, by split_ifs <;> assumption⟩
  have alt (x : s) : x.val = a ∨ x.val = b := by
    have v := x.2
    simpa [es] using v
  have nf (x : s) : p x ≠ x := by
    intro h
    have e := congrArg Subtype.val h
    change (if x.val = a then b else a) = x.val at e
    split_ifs at e <;> grind
  have invol (x : s) : p (p x) = x := by
    apply Subtype.ext
    rcases alt x with h | h <;> simp [p, h, Ne.symm ne]
  have ff : bareLoops p = 0 ∧ bareTwos p = 1 ∧ siblings p = 0 := by
    refine ⟨by simp [bareLoops, nf], ?_, ?_⟩
    · have un : (univ : Finset s).card = 2 := by
        simp [hs]
      have E : pairs (↥s) = {univ} := by
        unfold pairs
        rw [← un, powersetCard_self]
      change ((pairs (↥s)).filter (twoAt p)).card = 1
      rw [E]
      have good : twoAt p univ := ⟨fun z h ↦ (h (mem_univ _)).elim, fun x _ ↦ ⟨mem_univ _, nf x⟩⟩
      rw [filter_singleton, ite_eq_left good, card_singleton]
    · have e := siblings_order p
      have no (x : s) : ¬ leaf p x := fun h ↦ h (p x) (invol x)
      simp only [no, false_and, and_false, ite_false, sum_const_zero] at e
      omega
  have M (f : V → V) : twoAt f s ↔ mark s (fun z ↦ (p z).val) f := by
    constructor
    · rintro ⟨o, g⟩
      refine ⟨o, ?_⟩
      intro x
      obtain ⟨m, n⟩ := g x x.2
      have ff := alt ⟨f x, m⟩
      change f x = a ∨ f x = b at ff
      change f x = if x.val = a then b else a
      rcases alt x with h | h <;> simp_all [Ne.symm ne]
    · rintro ⟨o, g⟩
      refine ⟨o, ?_⟩
      intro x hx
      let y : s := ⟨x, hx⟩
      change f y ∈ s ∧ f y ≠ y.val
      rw [g y]
      exact ⟨(p y).2, fun e ↦ nf y (Subtype.ext e)⟩
  rw [one_mark s _ _ M]
  apply sum_congr rfl
  intro q _
  obtain ⟨h1, h2, h3⟩ := cut_stats s p q
  rw [h1, h2, h3, ff.1, ff.2.1, ff.2.2, zero_add, zero_add]

private def markFun {V} [Fintype V] [DecidableEq V] (F : ℕ → ℕ → ℕ → ℕ) (f : V → V) :=
    F (bareLoops f) (bareTwos f) (siblings f)

private lemma peelA {V} [Fintype V] [DecidableEq V] (F : ℕ → ℕ → ℕ → ℕ) :
    (∑ f : V → V, bareLoops f * markFun F f) = ∑ x : V, ∑ q :
    out {x} → out {x}, F (1 + bareLoops q) (bareTwos q) (siblings q) := by
  classical
  have row (f : V → V) : bareLoops f * markFun F f = ∑ x :
      V, if loopAt f x then markFun F f else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    rfl
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have e := collapse_loop ({x} : Finset V) F
  simp only [mem_singleton, forall_eq, card_singleton] at e
  exact e

private lemma peelB {V} [Fintype V] [DecidableEq V] (F : ℕ → ℕ → ℕ → ℕ) :
    (∑ f : V → V, bareTwos f * markFun F f) = ∑ s ∈ pairs V, ∑ q :
    out s → out s, F (bareLoops q) (1 + bareTwos q) (siblings q) := by
  classical
  have row (f : V → V) : bareTwos f * markFun F f = ∑ s ∈ pairs V,
      if twoAt f s then markFun F f else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    rfl
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  exact collapse_two s (mem_powersetCard.mp hs).2 F

private lemma peelD {V} [Fintype V] [DecidableEq V] (F : ℕ → ℕ) :
    (∑ f : V → V, residual f * F (siblings f)) = ∑ s ∈ pairs V, 2 * ∑ q :
    out s → out s, F (siblings q) := by
  classical
  have row (f : V → V) : residual f * F (siblings f) = ∑ s ∈ pairs V, ((if ∀ x ∈ s,
      loopAt f x then F (siblings f) else 0) + (if twoAt f s then F (siblings f) else 0)) := by
    have E : (pairs V).filter (fun s ↦ ∀ x ∈ s, loopAt f x) = (Lset f).powersetCard 2 := by
      ext s
      simp [pairs, Finset.subset_iff]
      tauto
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, E, card_powersetCard]
    unfold residual
    rw [decomposition]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.cast_id]
    unfold bareLoops bareTwos
    ring
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_add_distrib, collapse_loop s (fun _ _ x ↦ F x), collapse_two s (mem_powersetCard.mp hs).2
    (fun _ _ x ↦ F x)]
  omega

/-! ## Unnormalized factorial and sibling moments -/

private def cTotal (n : ℕ) := n.choose 2 * (n - 2) ^ (n - 2 + 1)

private def dTotal (n : ℕ) := n.choose 2 * 2 * (n - 2) ^ (n - 2)

private def facSum {V : Type*} [Fintype V] [DecidableEq V] (a b : ℕ) := ∑ f :
    V → V, (bareLoops f).descFactorial a * (bareTwos f).descFactorial b

private lemma nPairs (V : Type*) [Fintype V] : (pairs V).card = (nV V).choose 2 := by
  simp [pairs]

private lemma descent (n k : ℕ) : n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n with
  | zero =>
    simp
  | succ n =>
    simpa only [Nat.add_sub_cancel_right] using Nat.succ_descFactorial_succ n k

private lemma double_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  change Nat.factorial 2 * n.choose 2 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose, descent, Nat.descFactorial_one]

private lemma c_sum (V : Type*) [Fintype V] [DecidableEq V] :
    (∑ f : V → V, siblings f) = cTotal (nV V) := by
  change (∑ f : V → V, ((pairs V).filter (sibling f)).card) = _
  simp_rw [card_filter]
  rw [sum_comm]
  have row (s) (hs : s ∈ pairs V) := leaf_one s (card_pos.mp (show 0 < s.card by
    rw [(mem_powersetCard.mp hs).2]
    decide))
  rw [sum_congr rfl row]
  have eq (s) (hs : s ∈ pairs V) : (nV V - s.card) ^ (nV V - s.card + 1) = (nV V - 2) ^ (nV V - 2 +
      1) := by
    rw [(mem_powersetCard.mp hs).2]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul, nPairs]
  rfl

private lemma d_sum (V : Type*) [Fintype V] [DecidableEq V] :
    (∑ f : V → V, residual f) = dTotal (nV V) := by
  have h := peelD (V := V) (fun _ ↦ 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fun, out_card, nsmul_eq_mul,
    Nat.cast_id] at h
  rw [h]
  have e (s) (hs : s ∈ pairs V) : 2 * (nV V - s.card) ^ (nV V - s.card) = 2 *
      (nV V - 2) ^ (nV V - 2) := by
    rw [(mem_powersetCard.mp hs).2]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, nPairs, dTotal, Nat.mul_assoc]
  rfl

private lemma cd_sum (V : Type*) [Fintype V] [DecidableEq V] :
    (∑ f : V → V, residual f * siblings f) = (nV V).choose 2 * 2 * cTotal (nV V - 2) := by
  have h := peelD (V := V) id
  dsimp only [id_eq] at h
  rw [h]
  simp_rw [c_sum]
  have e (s) (hs : s ∈ pairs V) : 2 * cTotal (nV (out s)) = 2 * cTotal (nV V - 2) := by
    unfold nV
    rw [out_card, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, nPairs, Nat.mul_assoc]
  rfl

private lemma facA (V : Type*) [Fintype V] [DecidableEq V] (a b : ℕ) :
    facSum (V := V) (a + 1) b = ∑ x : V, facSum (V := out {x}) a b := by
  let F := fun (u v _ : ℕ) ↦ (u - 1).descFactorial a * v.descFactorial b
  have h := peelA (V := V) F
  simpa only [facSum, markFun, F, Nat.add_sub_cancel_left, descent (k := a), Nat.mul_assoc] using h

private lemma facB (V : Type*) [Fintype V] [DecidableEq V] (a b : ℕ) :
    facSum (V := V) a (b + 1) = ∑ s ∈ pairs V, facSum (V := out s) a b := by
  let F := fun (u v _ : ℕ) ↦ u.descFactorial a * (v - 1).descFactorial b
  have h := peelB (V := V) F
  unfold facSum
  have row (f : V → V) : (bareLoops f).descFactorial a * (bareTwos f).descFactorial (b + 1) =
      bareTwos f * markFun F f := by
    rw [descent]
    unfold markFun F
    ring
  simp_rw [row]
  rw [h]
  simp only [F, Nat.add_sub_cancel_left]

private def G (n a b : ℕ) := n.descFactorial (a + 2 * b) * (n - (a + 2 * b)) ^ (n - (a + 2 * b))
-- Each marked loop selects one label; each marked two-cycle selects an unordered pair.
-- The remaining ordered marks are counted on the smaller table, including the empty one.

private lemma fac_count (a b : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    2 ^ b * facSum (V := V) a b = G (nV V) a b := by
  induction a generalizing V with
  | zero =>
    induction b generalizing V with
    | zero =>
      simp [facSum, G, nV]
    | succ b ih =>
      rw [facB, pow_succ, mul_comm (2 ^ b) 2, Nat.mul_assoc, mul_sum]
      have row (s) (hs : s ∈ pairs V) : 2 ^ b * facSum (V := out s) 0 b = G (nV V - 2) 0 b := by
        rw [ih]
        unfold nV
        rw [out_card, (mem_powersetCard.mp hs).2]
      rw [sum_congr rfl row, sum_const, nsmul_eq_mul, nPairs, Nat.cast_id, ← Nat.mul_assoc,
        double_choose]
      unfold G
      simp only [zero_add]
      rw [show 2 * (b + 1) = 2 * b + 1 + 1 by omega, descent, descent (nV V - 1),
        show nV V - 1 - 1 = nV V - 2 by omega, show nV V - (2 * b + 1 + 1) = nV V - 2 - 2 *
        b by omega]
      ring
  | succ a ih =>
    rw [facA, mul_sum]
    have row (x : V) : 2 ^ b * facSum (V := out {x}) a b = G (nV V - 1) a b := by
      rw [ih]
      unfold nV
      rw [out_card, card_singleton]
    simp_rw [row]
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold G
    rw [show a + 1 + 2 * b = (a + 2 * b) + 1 by omega, descent, show nV V - (a + 2 * b + 1) =
      nV V - 1 - (a + 2 * b) by omega]
    simp only [Nat.cast_id]
    ring

private lemma union_three {V} [DecidableEq V] {s t : Finset V} (ss : s.card = 2) (tt : t.card =
    2) (ne : s ≠ t) (d : ¬ Disjoint s t) : (s ∪ t).card = 3 := by
  have sum := card_union_add_card_inter s t
  have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp d)
  have le := card_le_card (inter_subset_left (s₂ := t) : s ∩ t ⊆ s)
  by_contra h
  have eq : s = s ∩ t := (eq_of_subset_of_card_le inter_subset_left (by omega)).symm
  have e : s ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ne (eq.trans e)

private def cSecond (n : ℕ) := n.choose 2 * ((n.choose 2 - 1 - (n - 2).choose 2) *
    (n - 3) ^ (n - 3 + 1) + (n - 2).choose 2 * (n - 4) ^ (n - 4 + 2))

private lemma ind_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1 else (0 : ℕ)) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases h : p <;> by_cases g : q <;> simp [h, g]

private lemma c_square (V : Type*) [Fintype V] [DecidableEq V] :
    (∑ f : V → V, (siblings f) ^ 2) = cTotal (nV V) + cSecond (nV V) := by
  classical
  let K := pairs V
  let n := nV V
  let u := (n - 2) ^ (n - 2 + 1)
  let v := (n - 3) ^ (n - 3 + 1)
  let w := (n - 4) ^ (n - 4 + 2)
  have one (f : V → V) : (siblings f) ^ 2 = ∑ s ∈ K, ∑ t ∈ K, if sibling f s ∧
      sibling f t then 1 else (0 : ℕ) := by
    change ((K.filter (sibling f)).card) ^ 2 = _
    rw [sq, card_filter]
    simp_rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    exact ind_and (sibling f s) (sibling f t)
  simp_rw [one]
  rw [sum_comm]
  conv_lhs =>
    enter [2, s]
    rw [sum_comm]
  have row (s) (hs : s ∈ K) : (∑ t ∈ K, ∑ f : V → V, if sibling f s ∧
      sibling f t then 1 else (0 : ℕ)) = u + (n.choose 2 - 1 - (n - 2).choose 2) * v +
      (n - 2).choose 2 * w := by
    have ss := (mem_powersetCard.mp hs).2
    have entry (t) (ht : t ∈ K) : (∑ f : V → V, if sibling f s ∧ sibling f t then 1 else (0 : ℕ)) =
        if t = s then u else if Disjoint s t then w else v := by
      have tt := (mem_powersetCard.mp ht).2
      by_cases e : t = s
      · subst t
        simp only [and_self, ite_true]
        simpa [u, ss, n] using leaf_one s (card_pos.mp (by omega))
      · rw [ite_eq_right e]
        by_cases d : Disjoint s t
        · rw [ite_eq_left d, leaf_two ss tt d, card_union_of_disjoint d, ss, tt]
        · obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp d
          rw [ite_eq_right d, leaf_overlap x hx hy, union_three ss tt (Ne.symm e) d]
    rw [sum_congr rfl entry, ← add_sum_erase K _ hs]
    simp only [eq_self, ite_true]
    let E := K.erase s
    have drop (t) (ht : t ∈ E) : (if t = s then u else if Disjoint s t then w else v) =
        if Disjoint s t then w else v := ite_eq_right (mem_erase.mp ht).1
    rw [sum_congr rfl drop, ← sum_filter_add_sum_filter_not E (Disjoint s)]
    have disjoint_part : E.filter (Disjoint s) = sᶜ.powersetCard 2 := by
      ext t
      simp only [E, K, pairs, mem_filter, mem_erase, mem_powersetCard, subset_univ, true_and,
        subset_compl_comm, subset_compl_iff_disjoint_right]
      constructor
      · tauto
      · rintro ⟨d, c⟩
        refine ⟨⟨fun eq ↦ ?_, c⟩, d⟩
        subst t
        have := disjoint_self.mp d
        subst s
        simp at ss
    have dcard : (E.filter (Disjoint s)).card = (n - 2).choose 2 := by
      rw [disjoint_part, card_powersetCard, card_compl, ss]
    have total := card_filter_add_card_filter_not (s := E) (Disjoint s)
    have ec : E.card = n.choose 2 - 1 := by
      dsimp [E, K]
      rw [card_erase_of_mem hs, nPairs]
    have ocard : (E.filter (fun t ↦ ¬ Disjoint s t)).card = n.choose 2 - 1 - (n - 2).choose 2 := by
      omega
    rw [sum_congr rfl (fun i hi ↦ ite_eq_left (mem_filter.mp hi).2), sum_congr rfl (fun i hi ↦
      ite_eq_right (mem_filter.mp hi).2)]
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, dcard, ocard]
    omega
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul, nPairs]
  unfold cTotal cSecond u v w n
  simp only [Nat.cast_id]
  ring

/-- **Uniform mapping average.** Each of the $n^n$ endofunctions on $n$ labels has equal weight.

Source: Frieze–Karoński, authors' PDF dated 14 December 2026,
[§21.2, p. 484](https://www.math.cmu.edu/~af1p/Book.pdf#page=494), model only. -/
@[expose] public def average (n : ℕ) (g : (Fin n → Fin n) → ℝ) := (∑ f, g f) / (n : ℝ) ^ n

private def cMean (n : ℕ) : ℝ := (cTotal n : ℝ) / (n : ℝ) ^ n

private def dMean (n : ℕ) : ℝ := (dTotal n : ℝ) / (n : ℝ) ^ n

private lemma avgC (n) : average n (fun f ↦ (siblings f : ℝ)) = cMean n := by
  unfold average cMean
  rw [← Nat.cast_sum, c_sum]
  simp [nV]

private lemma avgD (n) : average n (fun f ↦ (residual f : ℝ)) = dMean n := by
  unfold average dMean
  rw [← Nat.cast_sum, d_sum]
  simp [nV]

private lemma avgCC (n) : average n (fun f ↦ (siblings f : ℝ) ^ 2) = cMean n + (cSecond n : ℝ) /
    (n : ℝ) ^ n := by
  unfold average cMean
  simp_rw [← Nat.cast_pow]
  rw [← Nat.cast_sum, c_square, Nat.cast_add, add_div]
  simp [nV]

private lemma avgCD (n) : average n (fun f ↦ (siblings f : ℝ) * residual f) = dMean n *
    cMean (n - 2) := by
  unfold average dMean cMean
  simp_rw [mul_comm (siblings _ : ℝ), ← Nat.cast_mul]
  rw [← Nat.cast_sum, cd_sum, dTotal]
  simp only [nV, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have nz : ((n - 2 : ℕ) : ℝ) ^ (n - 2) ≠ 0 := by
    by_cases h : n - 2 = 0
    · simp [h]
    · positivity
  field_simp
/-! ## First-order expansions of the overlap terms -/

private def H (n k h : ℕ) : ℝ := (1 - (k : ℝ) / n) ^ (n - h)

private lemma normalized {n k h : ℕ} (p : 0 < n) (l : k ≤ n) (fit : h ≤ n) :
    ((n - k : ℕ) : ℝ) ^ (n - h) / (n : ℝ) ^ n = H n k h / (n : ℝ) ^ h := by
  have np := (Nat.cast_pos.mpr p : (0 : ℝ) < n)
  unfold H
  rw [Nat.cast_sub l, show 1 - (k : ℝ) / n = (n - k : ℝ) / n by field_simp, div_pow, div_div,
    ← pow_add, Nat.sub_add_cancel fit]

private lemma cForm {n : ℕ} (hn : 2 ≤ n) : cMean n = ((n : ℝ) - 1) / 2 * H n 2 1 := by
  unfold cMean cTotal
  rw [Nat.cast_mul, mul_div_assoc, show n - 2 + 1 = n - 1 by omega, Nat.cast_pow,
    normalized (by omega) hn (by omega), pow_one, Nat.cast_choose_two]
  field_simp

private lemma dForm {n : ℕ} (hn : 2 ≤ n) : dMean n = (1 - 1 / (n : ℝ)) * H n 2 2 := by
  unfold dMean dTotal
  rw [Nat.cast_mul, mul_div_assoc, Nat.cast_pow, normalized (by omega) hn hn]
  push_cast [Nat.cast_choose_two]
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  field_simp

private lemma pairChoices {n : ℕ} (hn : 4 ≤ n) :
    n.choose 2 - 1 - (n - 2).choose 2 = 2 * (n - 2) := by
  have e : (n.choose 2 : ℝ) = 1 + (n - 2).choose 2 + 2 * ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have nat : n.choose 2 = 1 + (n - 2).choose 2 + 2 * (n - 2) := by
    exact_mod_cast e
  omega

private lemma secondForm {n : ℕ} (hn : 4 ≤ n) : (cSecond n : ℝ) / (n : ℝ) ^ n =
    ((n : ℝ) - 1) * (n - 2) / n * H n 3 2 + ((n : ℝ) - 1) * (n - 2) * (n - 3) / (4 * n) *
        H n 4 2 := by
  unfold cSecond
  rw [pairChoices hn, show n - 3 + 1 = n - 2 by omega, show n - 4 + 2 = n - 2 by omega]
  push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_add, add_div, mul_assoc, mul_div_assoc]
  have E (k : ℕ) (le : k ≤ n) (c : ℝ) :
      c * ((n - k : ℕ) : ℝ) ^ (n - 2) / (n : ℝ) ^ n = c * (H n k 2 / (n : ℝ) ^ 2) := by
    rw [mul_div_assoc, normalized (by omega) le (by omega)]
  simp only [← mul_assoc, ← mul_div_assoc]
  rw [E 3 (by omega), E 4 hn, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (by omega : 2 ≤
    n)]
  push_cast
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

private def logErr (n k : ℕ) : ℝ := Real.log (1 - (k : ℝ) / n) + (k : ℝ) / n + ((k : ℝ) / n) ^ 2 / 2

private lemma logErr_lim (k : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * logErr n k) atTop (𝓝 0) := by
  have z := tendsto_const_nhds.div_atTop (a := 2 * (k : ℝ) ^ 3) (tendsto_natCast_atTop_atTop (R :=
      ℝ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ z
  filter_upwards [eventually_gt_atTop (2 * k)] with n hn
  let x := (k : ℝ) / n
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have xp : 0 ≤ x := by
    dsimp [x]
    positivity
  have half : x < 1 / 2 := by
    dsimp [x]
    rw [div_lt_iff₀ np]
    have v : 2 * (k : ℝ) < n := by
      exact_mod_cast hn
    linarith
  have r := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg xp]; linarith) 2
  rw [abs_of_nonneg xp] at r
  norm_num [sum_range_succ] at r
  have e : |logErr n k| ≤ 2 * x ^ 3 := by
    unfold logErr
    change |Real.log (1 - x) + x + x ^ 2 / 2| ≤ _
    apply le_trans _ (le_trans r (b := x ^ 3 / (1 - x)) ?_)
    · apply le_of_eq
      congr 1
      ring
    · rw [div_le_iff₀ (by linarith)]
      nlinarith only [mul_nonneg (pow_nonneg xp 3) (show 0 ≤ 1 - 2 * x by linarith)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans_eq
  dsimp [x]
  field_simp

private def shiftLog (n k h : ℕ) := ((n : ℝ) - h) * Real.log (1 - (k : ℝ) / n) + k

private lemma shift_log_lim (k h : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * shiftLog n k h) atTop (𝓝 ((h : ℝ) * k - k ^ 2 / 2)) := by
  have N := tendsto_natCast_atTop_atTop (R := ℝ)
  have a := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a := (h : ℝ)) N)
  have z := ((logErr_lim k).mul a).add ((tendsto_const_nhds (x := ((h : ℝ) * k - k ^ 2 /
      2))).add (tendsto_const_nhds.div_atTop (a := h * (k : ℝ) ^ 2 / 2) N))
  norm_num only [sub_zero, zero_mul, add_zero, zero_add] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold shiftLog logErr
  field_simp
  ring

private lemma shift0 (k h) : Tendsto (fun n ↦ shiftLog n k h) atTop (𝓝 0) := by
  have e := (shift_log_lim k h).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private lemma H_eq {n k h : ℕ} (hn : k < n) (le : h ≤ n) :
    H n k h = Real.exp (-(k : ℝ)) * Real.exp (shiftLog n k h) := by
  rw [← Real.exp_add]
  unfold shiftLog
  rw [show - (k : ℝ) + (((n : ℝ) - h) * Real.log (1 - (k : ℝ) / n) + k) = (n - h : ℝ) *
    Real.log (1 - (k : ℝ) / n) by ring, ← Nat.cast_sub le, Real.exp_nat_mul, Real.exp_log]
  · rfl
  · have p := (Nat.cast_pos.mpr (by omega : 0 < n) : 0 < (n : ℝ))
    rw [sub_pos, div_lt_one p]
    exact_mod_cast hn

private lemma Hlim (k h : ℕ) : Tendsto (fun n ↦ H n k h) atTop (𝓝 (Real.exp (-(k : ℝ)))) := by
  have z := (Real.continuous_exp.continuousAt.tendsto.comp (shift0 k h)).const_mul
      (Real.exp (-(k : ℝ)))
  rw [Real.exp_zero, mul_one] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop (k + h)] with n hn
  exact (H_eq (by omega) (by omega)).symm
-- At k = 2h the first correction h*k - k²/2 to the logarithm vanishes.

private lemma Hfast (h : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) * (H n (2 * h) h - Real.exp (-(2 *
    h : ℝ)))) atTop (𝓝 0) := by
  let k := 2 * h
  have l := shift_log_lim k h
  rw [show (h : ℝ) * k - (k : ℝ) ^ 2 / 2 = 0 by dsimp [k]; push_cast; ring] at l
  have z := (l.abs.const_mul 2).const_mul (Real.exp (-(k : ℝ)))
  norm_num at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ z
  filter_upwards [eventually_gt_atTop (k + h), (shift0 k h).abs.eventually_lt_const
      (by norm_num : |(0 : ℝ)|<1)] with n hn lim
  have np : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have eq : ((2 * h : ℕ) : ℝ) = 2 * h := by
    push_cast
    rfl
  have a := Real.abs_exp_sub_one_le lim.le
  rw [Real.norm_eq_abs, H_eq (by dsimp [k] at hn; omega) (by dsimp [k] at hn; omega), ← eq,
    ← mul_sub_one, abs_mul, abs_mul, abs_of_nonneg np, abs_of_nonneg (Real.exp_pos _).le]
  dsimp only [k] at *
  nlinarith only [mul_le_mul_of_nonneg_left a (mul_nonneg np (Real.exp_pos (-((2 *
      h : ℕ) : ℝ))).le)]

private abbrev e2 := Real.exp (-2)

private abbrev e4 := Real.exp (-4)

private lemma e_sq : e2 ^ 2 = e4 := by
  rw [sq, ← Real.exp_add]
  norm_num

private lemma fast2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (H n 2 1 - e2)) atTop (𝓝 0) := by
  convert Hfast 1 using 2
  norm_num

private lemma fast4 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (H n 4 2 - e4)) atTop (𝓝 0) := by
  convert Hfast 2 using 2
  norm_num

private lemma cShift : Tendsto (fun n : ℕ ↦ cMean n - ((n : ℝ) - 1) / 2 * e2) atTop (𝓝 0) := by
  have z := fast2.sub ((Hlim 2 1).sub (tendsto_const_nhds (x := e2)))
  norm_num at z
  have v := z.div_const 2
  rw [zero_div] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [cForm hn]
  ring

private lemma gap : Tendsto (fun n ↦ cMean (n - 2) - cMean n) atTop (𝓝 (-e2)) := by
  have v := ((cShift.comp (tendsto_sub_atTop_nat 2)).sub cShift).sub (tendsto_const_nhds (x := e2))
  rw [sub_zero, zero_sub] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  dsimp only [Function.comp_apply]
  rw [Nat.cast_sub hn]
  push_cast
  ring

private lemma uLim (k : ℝ) : Tendsto (fun n : ℕ ↦ 1 - k / n) atTop (𝓝 (1 : ℝ)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a :=
      k) (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [sub_zero] using h

private lemma dLim : Tendsto dMean atTop (𝓝 e2) := by
  have h := (uLim 1).mul (Hlim 2 2)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (dForm hn).symm

private lemma cLim : Tendsto (fun n : ℕ ↦ cMean n / n) atTop (𝓝 (e2 / 2)) := by
  have h := ((uLim 1).mul (Hlim 2 1)).div_const 2
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [cForm hn]
  have np : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  field_simp

private def variance (n : ℕ) := average n (fun f ↦ (siblings f : ℝ) ^ 2) - (cMean n) ^ 2

private lemma var_lim : Tendsto (fun n : ℕ ↦ variance n / n) atTop (𝓝 (e2 / 2 +
    Real.exp (-3) - e4)) := by
  have u1 := uLim 1
  have u2 := uLim 2
  have e := Hlim 2 1
  norm_num at e
  have sqF := fast2.mul (e.add (tendsto_const_nhds (x := e2)))
  rw [zero_mul] at sqF
  have normF : Tendsto (fun n : ℕ ↦ (n : ℝ) * (H n 4 2 - (H n 2 1) ^ 2)) atTop (𝓝 0) := by
    have v := fast4.sub sqF
    rw [sub_zero] at v
    apply v.congr
    intro n
    rw [← e_sq]
    ring
  have f := ((u1.pow 2).mul normF).div_const 4
  have c := (((u1.mul u2).mul (Hlim 3 2)))
  have pol := ((tendsto_const_nhds (x := (-4 : ℝ))).add (tendsto_const_nhds.div_atTop (a :=
      (6 : ℝ)) (tendsto_natCast_atTop_atTop (R := ℝ)))).mul u1
  have g := (pol.mul (Hlim 4 2)).div_const 4
  have lim := ((cLim.add c).add g).add f
  norm_num only [one_pow, one_mul, mul_one, mul_zero, add_zero, zero_add, zero_div,
      Nat.cast_ofNat] at lim
  rw [show e2 / 2 + Real.exp (-3) - e4 = (e2 / 2 + Real.exp (-3)) + (-4 * e4) / 4 by ring]
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  unfold variance
  rw [avgCC, secondForm hn, cForm (by omega : 2 ≤ n)]
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp
  ring

private lemma desc_lim (k : ℕ) : Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop
    (𝓝 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have v := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a :=
        (k : ℝ)) tendsto_natCast_atTop_atTop)
    have b := ih.mul v
    rw [sub_zero, mul_one] at b
    apply b.congr'
    filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n hn np
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hn, pow_succ]
    field_simp
/-! ## Joint binomial inversion for bare cycles -/

private def moment (n a b : ℕ) := (G n a b : ℝ) / ((n : ℝ) ^ n * 2 ^ b * (a.factorial : ℝ) *
    b.factorial)

private abbrev lambda := Real.exp (-1)

private abbrev eta := Real.exp (-2) / 2

private lemma M_lim (a b : ℕ) : Tendsto (fun n ↦ moment n a b) atTop (𝓝 (lambda ^ a /
    (a.factorial : ℝ) * (eta ^ b / b.factorial))) := by
  let k := a + 2 * b
  have L := (((desc_lim k).mul (Hlim k k)).div_const ((2 : ℝ) ^ b * a.factorial * b.factorial))
  simp only [one_mul] at L
  have expid : Real.exp (-(k : ℝ)) = lambda ^ a * e2 ^ b := by
    dsimp [k]
    push_cast
    rw [show - ((a : ℝ) + 2 * b) = a * (-1 : ℝ) + b * (-2 : ℝ) by ring, Real.exp_add,
      Real.exp_nat_mul, Real.exp_nat_mul]
  rw [show lambda ^ a / (a.factorial : ℝ) * (eta ^ b / b.factorial) = Real.exp (-(k : ℝ)) / (2 ^ b *
    (a.factorial : ℝ) * b.factorial) by rw [expid]; unfold eta; rw [div_pow]; ring]
  apply L.congr'
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n hn np
  unfold moment G
  push_cast only [Nat.cast_mul, Nat.cast_pow]
  change _ = (n.descFactorial k : ℝ) * ((n - k : ℕ) : ℝ) ^ (n - k) / _
  have h := normalized np hn hn
  rw [show (n.descFactorial k : ℝ) * ((n - k : ℕ) : ℝ) ^ (n - k) / ((n : ℝ) ^ n * 2 ^ b *
    (a.factorial : ℝ) * b.factorial) = (n.descFactorial k :
    ℝ) * (((n - k : ℕ) : ℝ) ^ (n - k) / (n : ℝ) ^ n) / (2 ^ b * (a.factorial : ℝ) *
    b.factorial) by ring, h]
  ring

private lemma M_bd (n a b : ℕ) : 0 ≤ moment n a b ∧ moment n a b ≤ 1 / ((a.factorial : ℝ) *
    b.factorial) := by
  let k := a + 2 * b
  have den : 0 < (n : ℝ) ^ n := by
    cases n with
    | zero => norm_num
    | succ n => positivity
  refine ⟨by unfold moment; positivity, ?_⟩
  unfold moment G
  have top : n.descFactorial k * (n - k) ^ (n - k) ≤ n ^ n := by
    by_cases h : k ≤ n
    · have z := Nat.mul_le_mul (Nat.descFactorial_le_pow n k) (Nat.pow_le_pow_left
          (Nat.sub_le n k) (n - k))
      rwa [← pow_add, Nat.add_sub_of_le h] at z
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]
  change ((n.descFactorial k * (n - k) ^ (n - k) : ℕ) : ℝ) / _ ≤ _
  have bound : ((n.descFactorial k * (n - k) ^ (n - k) : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast top
  have t : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (mul_le_mul_of_nonneg_right (bound.trans (le_mul_of_one_le_right den.le t)) (show 0 ≤
      (a.factorial : ℝ) * b.factorial by positivity)).trans_eq
  ring

private lemma bin_mom (n a b : ℕ) : average n (fun f ↦ ((bareLoops f).choose a : ℝ) *
    (bareTwos f).choose b) = moment n a b := by
  have e := fac_count a b (Fin n)
  simp only [nV, Fintype.card_fin, facSum, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc] at e
  have h := congrArg (Nat.cast (R := ℝ)) e
  push_cast at h
  unfold average moment
  field_simp
  rw [← h]
  simp_rw [show ∀ f : Fin n → Fin n, (a.factorial : ℝ) * ((bareLoops f).choose a * (b.factorial *
    (bareTwos f).choose b : ℝ)) = (a.factorial * b.factorial : ℝ) * ((bareLoops f).choose a *
    (bareTwos f).choose b : ℝ) by intro f; ring, ← mul_sum]
  ring

private lemma bin_transform (a : ℕ) (f : ℕ → ℝ) (v : ℕ) :
    (∑ i ∈ range (v + 1), (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = (v.choose a : ℝ) *
    ∑ i ∈ range (v - a + 1), ((v - a).choose i : ℝ) * f i := by
  by_cases le : a ≤ v
  · rw [show v + 1 = a + (v - a + 1) by omega, sum_range_add]
    have lo : (∑ i ∈ range a, (v.choose i : ℝ) * ((i.choose a : ℝ) * f (i - a))) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
      simp
    rw [lo, zero_add, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_cancel_left]
    have e := Nat.choose_mul (n := v) (k := a + i) (s := a) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    exact_mod_cast (show (v.choose (a + i) : ℝ) * ((a + i).choose a * f i) = (v.choose a : ℝ) *
        ((v - a).choose i * f i) by rw [← mul_assoc, ← Nat.cast_mul, e, Nat.cast_mul, mul_assoc])
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < a), Nat.cast_zero, zero_mul]
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by have l := mem_range.mp hi; omega : i < a)]
    simp

private def invC (a i : ℕ) : ℝ := (i.choose a : ℝ) * (-1 : ℝ) ^ (i - a)

private lemma inversion (a v : ℕ) : (∑ i ∈ range (v + 1), (v.choose i : ℝ) * invC a i) = if v =
    a then 1 else 0 := by
  rw [show (∑ i ∈ range (v + 1), (v.choose i : ℝ) * invC a i) = _ from bin_transform a (fun i ↦
    (-1 : ℝ) ^ i) v]
  have sum (k : ℕ) : (∑ i ∈ range (k + 1), (k.choose i : ℝ) * (-1 : ℝ) ^ i) = (1 +
      (-1 : ℝ)) ^ k := by
    rw [add_comm (1 : ℝ), add_pow]
    apply sum_congr rfl
    intro i _
    simp
    ring
  rw [sum]
  by_cases eq : v = a
  · subst v
    simp
  · rw [ite_eq_right eq]
    rcases lt_or_gt_of_ne eq with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (show v - a ≠ 0 by omega)]

private def series (x : ℝ) (j : ℕ) := x ^ j / j.factorial

private lemma has_exp (x : ℝ) : HasSum (series x) (Real.exp x) := by
  change HasSum (fun j : ℕ ↦ x ^ j / j.factorial) _
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma norm_inv (a j : ℕ) : |invC a j| ≤ 2 ^ j := by
  rw [invC, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.choose_le_two_pow j a

private lemma padded (a x m : ℕ) (le : x ≤ m) :
    (∑ i ∈ range (m + 1), (x.choose i : ℝ) * invC a i) = if x = a then 1 else 0 := by
  rw [← inversion]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ le))
  intro i _ hi
  have h : x < i := by
    rw [mem_range] at hi
    omega
  simp [Nat.choose_eq_zero_of_lt h]

private def Mterm (n a b : ℕ) (z : ℕ × ℕ) := moment n z.1 z.2 * (invC a z.1 * invC b z.2)

private def atom (n a b : ℕ) := average n (fun f ↦ if bareLoops f = a ∧ bareTwos f =
    b then (1 : ℝ) else 0)

private lemma stats_bd {V : Type*} [Fintype V] [DecidableEq V] (f : V → V) :
    bareLoops f ≤ nV V ∧ bareTwos f ≤ (nV V).choose 2 := by
  constructor
  · unfold bareLoops
    exact card_le_univ _
  · change ((pairs V).filter (twoAt f)).card ≤ _
    exact (card_le_card (filter_subset ..)).trans_eq (nPairs V)

private lemma atom_series (n a b : ℕ) : HasSum (Mterm n a b) (atom n a b) := by
  let S := range (n + 1)
  let T := range (n.choose 2 + 1)
  have zero (i : ℕ × ℕ) (hi : i ∉ S ×ˢ T) : Mterm n a b i = 0 := by
    have bad : n < i.1 + 2 * i.2 := by
      by_contra! h
      apply hi
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        omega
      · apply mem_range.mpr
        by_cases e : i.2 = 0
        · simp [e]
        · have l : 2 ≤ n := by
            omega
          have ll : n - 1 ≤ n.choose 2 := by
            rcases n with _ | n
            · omega
            · rcases n with _ | n
              · omega
              · rw [Nat.choose_succ_succ, Nat.choose_one_right]
                omega
          omega
    simp [Mterm, moment, G, Nat.descFactorial_eq_zero_iff_lt.mpr bad]
  have z : HasSum (Mterm n a b) (∑ i ∈ S ×ˢ T, Mterm n a b i) := hasSum_sum_of_ne_finset_zero zero
  convert z using 1
  unfold atom
  have row (f : Fin n → Fin n) : (if bareLoops f = a ∧ bareTwos f = b then (1 : ℝ) else 0) =
      ∑ i ∈ S, ∑ j ∈ T, ((bareLoops f).choose i : ℝ) * (bareTwos f).choose j * (invC a i *
      invC b j) := by
    obtain ⟨le, lt⟩ := stats_bd f
    simp only [nV, Fintype.card_fin] at le lt
    have e (i j : ℕ) : ((bareLoops f).choose i : ℝ) * (bareTwos f).choose j * (invC a i *
        invC b j) = ((bareLoops f).choose i * invC a i) * ((bareTwos f).choose j * invC b j) := by
      ring
    simp_rw [e, ← mul_sum, ← sum_mul]
    dsimp [S, T]
    rw [padded _ _ _ le, padded _ _ _ lt]
    split_ifs <;> simp_all
  simp_rw [row]
  unfold average
  rw [sum_comm]
  conv_lhs =>
    lhs
    enter [2, i]
    rw [sum_comm]
  rw [sum_div, Finset.sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  unfold Mterm
  rw [← bin_mom, average, ← sum_mul]
  ring

private def poi (u : ℝ) (a : ℕ) := Real.exp (-u) * series u a

private lemma inverse_weight (x : ℝ) (a : ℕ) :
    HasSum (fun j ↦ series x j * invC a j) (poi x a) := by
  let f (j : ℕ) := series x j * invC a j
  have zero : (∑ i ∈ range a, f i) = 0 :=
      sum_eq_zero (fun i hi ↦ by simp [f, invC, Nat.choose_eq_zero_of_lt (mem_range.mp hi)])
  have base := (has_exp (-x)).mul_left (series x a)
  have tail : HasSum (fun j ↦ f (j + a)) (series x a * Real.exp (-x)) := by
    apply base.congr_fun
    intro j
    have h := Nat.choose_mul_factorial_mul_factorial (n := j + a) (k := a) (by omega)
    rw [Nat.add_sub_cancel_right] at h
    have H : ((j + a).choose a : ℝ) * a.factorial * j.factorial = (j + a).factorial := by
      exact_mod_cast h
    unfold f series invC
    rw [Nat.add_sub_cancel_right, pow_add, neg_pow]
    field_simp
    linear_combination (x ^ a * x ^ j * (-1 : ℝ) ^ j) * H
  have v := (hasSum_nat_add_iff a).mp tail
  rw [zero, add_zero] at v
  simpa only [poi, mul_comm (series x a)] using v

private lemma atom_lim (a b : ℕ) : Tendsto (fun n ↦ atom n a b) atTop (𝓝 (poi lambda a *
    poi eta b)) := by
  let f (x : ℝ) (a j : ℕ) := series x j * invC a j
  let g (i : ℕ × ℕ) := f lambda a i.1 * f eta b i.2
  have point (i : ℕ × ℕ) : Tendsto (fun n ↦ Mterm n a b i) atTop (𝓝 (g i)) := by
    unfold Mterm
    convert (M_lim i.1 i.2).mul_const (invC a i.1 * invC b i.2) using 2
    unfold g f series
    ring
  have D := (has_exp 2).summable
  have norm (j : ℕ) : ‖series 2 j‖=series 2 j := Real.norm_of_nonneg (by unfold series; positivity)
  have S : Summable (fun i : ℕ × ℕ ↦ series 2 i.1 * series 2 i.2) :=
      summable_mul_of_summable_norm (by simpa only [norm] using D) (by simpa only [norm] using D)
  have bd (n : ℕ) (i : ℕ × ℕ) : ‖Mterm n a b i‖ ≤ series 2 i.1 * series 2 i.2 := by
    rw [Mterm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (M_bd ..).1]
    apply (mul_le_mul (M_bd ..).2 (mul_le_mul (norm_inv ..) (norm_inv ..) (abs_nonneg _)
        (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq
    unfold series
    ring
  have h := tendsto_tsum_of_dominated_convergence S point (Eventually.of_forall bd)
  have B (x : ℝ) (a) (xp : 0 ≤ x) (xl : x ≤ 1) : Summable (fun j ↦ ‖f x a j‖) := by
    apply D.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro j
    unfold f series
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ j / (j.factorial : ℝ))]
    apply (mul_le_mul_of_nonneg_left (norm_inv a j) (by positivity)).trans
    rw [div_mul_eq_mul_div]
    gcongr
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ xp xl)
  have rate : eta ≤ 1 := by
    have h := Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)
    unfold eta
    linarith
  have prod := tsum_mul_tsum_of_summable_norm
    (B lambda a (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num)))
    (B eta b (by unfold eta; positivity) rate)
  change (∑' j, f lambda a j) * (∑' j, f eta b j) = ∑' i, g i at prod
  rw [(inverse_weight ..).tsum_eq, (inverse_weight ..).tsum_eq] at prod
  rw [← prod] at h
  exact h.congr (fun n ↦ (atom_series n a b).tsum_eq)

/-! ## Residual atoms and public laws -/

private lemma residual_eq {V} [Fintype V] [DecidableEq V] (f : V → V) :
    residual f = (bareLoops f).choose 2 + bareTwos f := by
  unfold residual
  rw [decomposition]
  omega

private lemma choose_lower (m : ℕ) : m - 1 ≤ m.choose 2 := by
  cases m with
  | zero =>
    decide
  | succ m =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel_right]
    omega

private lemma residual_atom (n d : ℕ) :
    average n (fun f ↦ if residual f = d then (1 : ℝ) else 0) = ∑ i ∈ range (d + 2), if i.choose 2 ≤
    d then atom n i (d - i.choose 2) else 0 := by
  have eq (f : Fin n → Fin n) : (if residual f = d then (1 : ℝ) else 0) = ∑ i ∈ range (d + 2),
      if i.choose 2 ≤ d then (if bareLoops f = i ∧ bareTwos f =
      d - i.choose 2 then 1 else 0) else 0 := by
    rw [residual_eq]
    by_cases hit : (bareLoops f).choose 2 + bareTwos f = d
    · have l := choose_lower (bareLoops f)
      rw [ite_eq_left hit, sum_eq_single (bareLoops f)]
      · simp [show (bareLoops f).choose 2 ≤ d by omega, show bareTwos f =
          d - (bareLoops f).choose 2 by omega]
      · intro j _ ne
        simp [Ne.symm ne]
      · intro h
        exact (h (mem_range.mpr (by omega))).elim
    · rw [ite_eq_right hit]
      symm
      apply sum_eq_zero
      intro i _
      by_cases le : i.choose 2 ≤ d
      · rw [ite_eq_left le, ite_eq_right]
        rintro ⟨rfl, h⟩
        omega
      · rw [ite_eq_right le]
  unfold average
  simp_rw [eq]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro i _
  by_cases le : i.choose 2 ≤ d <;> simp [le, atom, average]

-- Mark a ordered isolated loops and b ordered isolated two-cycles; they use k = a + 2b distinct
-- labels, each two-cycle has two equivalent endpoint orderings, and the unmarked complement
-- supports an arbitrary map.
/-- **Mixed factorial moments of bare components.** For a uniform map on $n$ labels, with $A,B$ the
numbers of isolated fixed points and of bare two-cycle components and $(x)_j$ the falling factorial,
$\mathbb E[(A)_a(B)_b]=(n)_k(n-k)^{n-k}/(2^b n^n)$ for $k=a+2b\le n$, and zero for $k>n$, with
$0^0=1$.

Source: derived here by deleting marked components of the uniform random mapping. -/
public theorem bare_factorial_moments (n a b : ℕ) :
    average n (fun f ↦ ((bareLoops f).descFactorial a : ℝ) * (bareTwos f).descFactorial b) =
      ((n.descFactorial (a + 2 * b) * (n - (a + 2 * b)) ^ (n - (a + 2 * b)) : ℕ) : ℝ) /
          ((2 : ℝ) ^ b * (n : ℝ) ^ n) := by
  have h := congrArg (Nat.cast (R := ℝ)) (fac_count a b (Fin n))
  simp only [facSum, G, nV, Fintype.card_fin, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow,
    Nat.cast_ofNat] at h
  unfold average
  push_cast
  rw [← h]
  field_simp

-- For a fixed pair of siblings the outside map avoids both labels, and the two have one common
-- outside image. For an exceptional pair there are exactly two possible internal maps, each
-- isolated.
/-- **Mean sibling and exceptional swap counts.** For a uniform map $f$ on $n$ labels, write $C$ for
the number of sibling pairs (`siblings f`) and $D$ for the number of other commuting transpositions
(`residual f`), with $n\ge2$. Then $\mathbb E C=\binom n2(n-2)^{n-1}/n^n$ and
$\mathbb E D=2\binom n2(n-2)^{n-2}/n^n$, with $0^0=1$ at $n=2$.

Source: derived here by counting the maps with a prescribed pair. -/
public theorem means (n : ℕ) (hn : 2 ≤ n) :
    average n (fun f ↦ (siblings f : ℝ)) = ((n.choose 2 * (n - 2) ^ (n - 1) : ℕ) : ℝ) /
        (n : ℝ) ^ n ∧
    average n (fun f ↦ (residual f : ℝ)) = ((n.choose 2 * 2 * (n - 2) ^ (n - 2) : ℕ) : ℝ) /
        (n : ℝ) ^ n := by
  rw [avgC, avgD]
  simp only [cMean, dMean, cTotal, dTotal, show n - 2 + 1 = n - 1 by omega, and_self]

-- For each first unordered pair there are 2(n-2) other pairs meeting it and choose(n-2, 2) disjoint
-- pairs. A shared endpoint forces all three leaves to have the same image. Disjoint pairs may share
-- a parent or have different parents.
/-- **Sibling-pair overlap moment.** For a uniform map on $n\ge4$ labels, the number $C$ of sibling
pairs satisfies

$$\mathbb E[C^2]=\mathbb E C + \frac{\binom n2}{n^n}
\left(2(n-2)(n-3)^{n-2}+\binom{n-2}2(n-4)^{n-2}\right).$$

Source: derived here by labeling the three- and four-vertex supports. -/
public theorem sibling_second {n : ℕ} (hn : 4 ≤ n) :
    average n (fun f ↦ (siblings f : ℝ) ^ 2) = average n (fun f ↦ (siblings f : ℝ)) +
      ((n.choose 2 * (2 * (n - 2) * (n - 3) ^ (n - 2) + (n - 2).choose 2 *
          (n - 4) ^ (n - 2)) : ℕ) : ℝ) / (n : ℝ) ^ n := by
  rw [avgCC, avgC, cSecond, pairChoices hn, show n - 3 + 1 = n - 2 by omega, show n - 4 + 2 =
    n - 2 by omega]

-- The identity does not assert independence.
/-- **Deleting an exceptional pair.** For a uniform map $f$ on $n$ labels, the expectation of
$C\cdot D$, where $C$ is the number of sibling pairs (`siblings f`) and $D$ the number of other
commuting transpositions (`residual f`), equals $\mathbb E D$ times the expected number of sibling
pairs of a uniform map on $n-2$ labels.

Source: derived here from the uniform complement of either kind of marked exceptional pair. -/
public theorem marked_sibling_mean (n : ℕ) :
    average n (fun f ↦ (siblings f : ℝ) * residual f) =
      average n (fun f ↦ (residual f : ℝ)) * average (n - 2) (fun f ↦ (siblings f : ℝ)) := by
  rw [avgCD, avgD, avgC]

/-- **Linear sibling mean and variance.** For a uniform map on $n$ labels, let $C$ be the number of
sibling pairs. As $n\to\infty$, $\mathbb E C/n$ tends to $e^{-2}/2$ and $\operatorname{Var} C/n$
tends to $e^{-2}/2+e^{-3}-e^{-4}$.

Source: derived here from the exact first and second moments. -/
public theorem sibling_limits :
    Tendsto (fun n : ℕ ↦ average n (fun f ↦ (siblings f : ℝ)) / n) atTop (𝓝 (Real.exp (-2) / 2)) ∧
    Tendsto (fun n : ℕ ↦ (average n (fun f ↦ (siblings f : ℝ) ^ 2) -
      (average n (fun f ↦ (siblings f : ℝ))) ^ 2) / n) atTop
        (𝓝 (Real.exp (-2) / 2 + Real.exp (-3) - Real.exp (-4))) := by
  simpa only [avgC, variance] using And.intro cLim var_lim

-- Marking a residual swap removes exactly two labels from the population available to sibling
-- leaves.
/-- **Negative limiting covariance.** For a uniform map $f$ on $n$ labels, write $C$ for the number
of sibling pairs (`siblings f`) and $D$ for the number of other commuting transpositions
(`residual f`). As $n\to\infty$, the covariance of $C$ and $D$ tends to $-e^{-4}$.

Source: derived here from the deletion identity and a first-order mean expansion. -/
public theorem covariance_limit : Tendsto (fun n ↦
    average n (fun f ↦ (siblings f : ℝ) * residual f) -
      average n (fun f ↦ (siblings f : ℝ)) * average n (fun f ↦ (residual f : ℝ)))
    atTop (𝓝 (-Real.exp (-4))) := by
  have h := dLim.mul gap
  rw [mul_neg, ← sq, e_sq] at h
  apply h.congr
  intro n
  rw [avgCD, avgC, avgD]
  ring

private lemma pm (u : ℝ≥0) (a : ℕ) : poi u a = (poissonMeasure u).real {a} := by
  rw [poissonMeasure_real_singleton]
  unfold poi series
  ring

/-- **Joint law of isolated loops and bare two-cycles.** For a uniform map on $n$ labels, as
$n\to\infty$, the numbers $A$ of isolated fixed points and $B$ of bare two-cycle components converge
jointly to independent Poisson variables of means $e^{-1}$ and $e^{-2}/2$: for all $a$, $b$, the
probability that $A=a$ and $B=b$ tends to the product of the corresponding Poisson masses.

Source: derived here by binomial inversion of the joint factorial moments. The
limiting factors use Mathlib’s `ProbabilityTheory.poissonMeasure`. -/
public theorem bare_cycle_limits (a b : ℕ) : Tendsto (fun n ↦ average n (fun f ↦
    if bareLoops f = a ∧ bareTwos f = b then (1 : ℝ) else 0)) atTop
      (𝓝 ((poissonMeasure ⟨Real.exp (-1), (Real.exp_pos _).le⟩).real {a} *
          (poissonMeasure ⟨Real.exp (-2) / 2, by positivity⟩).real {b})) := by
  erw [← pm, ← pm]
  exact atom_lim a b

-- The limiting sum over the number i of isolated loops includes both i = 0 and i = 1 when d = 0.
/-- **Limiting residual distribution.** For a uniform map $f$ on $n$ labels, let $D$ be the number
of commuting transpositions that are not sibling swaps (`residual f`). For independent Poisson
variables $A,B$ of means $e^{-1},e^{-2}/2$ and every $d$, the probability that $D=d$ tends, as
$n\to\infty$, to the probability that $\binom A2+B=d$.

Source: derived here from the exact swap classification and the joint bare-cycle law. -/
public theorem residual_limit (d : ℕ) : Tendsto (fun n ↦ average n (fun f ↦
    if residual f = d then (1 : ℝ) else 0)) atTop (𝓝 (∑ i ∈ range (d + 2), if i.choose 2 ≤ d then
      (poissonMeasure ⟨Real.exp (-1), (Real.exp_pos _).le⟩).real {i} *
          (poissonMeasure ⟨Real.exp (-2) / 2, by positivity⟩).real {d - i.choose 2} else 0)) := by
  simp_rw [residual_atom]
  apply tendsto_finsetSum
  intro i _
  by_cases le : i.choose 2 ≤ d <;> simp only [le, ite_true, ite_false]
  · erw [← pm, ← pm]
    exact atom_lim i (d - i.choose 2)
  · exact tendsto_const_nhds

-- This event allows zero or one isolated fixed point but no bare two-cycle.
/-- **Probability that all transposition symmetries are sibling swaps.** For a uniform map on $n$
labels, the probability that every commuting transposition is a sibling swap tends, as $n\to\infty$,
to $(1+e^{-1})\exp(-e^{-1}-e^{-2}/2)$.

Source: the zero residual atom of the limiting distribution derived here. -/
public theorem all_siblings_limit : Tendsto (fun n ↦ average n (fun f ↦
    if transpositions f = siblings f then (1 : ℝ) else 0)) atTop
      (𝓝 ((1 + Real.exp (-1)) * Real.exp (-Real.exp (-1) - Real.exp (-2) / 2))) := by
  have e (n) (f : Fin n → Fin n) : transpositions f = siblings f ↔ residual f = 0 := by
    rw [residual_eq, decomposition]
    omega
  simp_rw [e]
  have h := residual_limit 0
  norm_num [sum_range_succ] at h
  let u : ℝ≥0 := ⟨lambda, (Real.exp_pos _).le⟩
  let v : ℝ≥0 := ⟨eta, by unfold eta; positivity⟩
  change Tendsto _ _ (𝓝 ((poissonMeasure u).real {0} * (poissonMeasure v).real {0} +
      (poissonMeasure u).real {1} * (poissonMeasure v).real {0})) at h
  simp only [poissonMeasure_real_singleton, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_one, div_one] at h
  have hu : (u : ℝ) = lambda := rfl
  have hv : (v : ℝ) = eta := rfl
  rw [hu, hv] at h
  convert h using 2
  rw [sub_eq_add_neg, Real.exp_add]
  unfold eta lambda
  ring

end

end MathlibExt.Probability.RandomMappingTranspositionSymmetries
