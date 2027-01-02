/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Moments.Variance

/-!
# Raters with different standards

Many people grade answers. Some are generous, some are severe. What can be learnt from the grades?

Each answer $a$ has a quality $u(a)$ and each rater $r$ an offset $o(r)$, its standard; the rater
$r$ who grades the answer $a$ gives the grade $u(a) + o(r)$, plus a noise in the last statement. The
grade graph has the raters and the answers as vertices and joins a rater to every answer it graded.

* `gradeGraph`, `averageGrade`, `centeredAverage`: the grade graph, the average grade of an answer,
  and its average after subtracting from every grade the mean grade of the rater who gave it.
* `averageGrade_offsets`: for an answer graded at least once the average is its quality plus the
  mean offset of its raters. In a finite complete design with at least one rater, differences of
  averages equal differences of qualities.
* `difference_determined_iff`: the grades determine the difference $u(a) - u(b)$ exactly when $a$
  and $b$ are connected in the grade graph; when all the answers are connected, the qualities are
  determined up to one common constant.
* `averageGrade_example`: averages can reverse the order even when all the answers can be compared:
  the average grades $9/2$ and $13/2$ of two answers of qualities $6$ and $5$.
* `centeredAverage_offsets`, `centeredAverage_example`: subtracting each rater’s mean removes
  offsets but can reverse the order: two answers of qualities $6$ and $5$ have centered averages
  $1/2$ and $1$ in the example.
* `variance_within_between`: for square-integrable pairwise independent noises of variance $s^2$,
  the mean of $m\ge1$ same-rater differences has variance $2s^2/m$. For separate groups of $n\ge1$
  raters per answer, suppose that the offsets and noises together are square-integrable and pairwise
  independent, with offset variance $\tau^2$. The difference of means has variance
  $2(s^2+\tau^2)/n$. For $s^2>0$ this is no larger exactly when $n\ge m(1+\tau^2/s^2)$.

**Reading.** Ask each person to compare answers, not to grade different ones: a comparison is a
difference, and the standard of the person disappears. Nothing is claimed on raters whose scale has
a different spread, on estimates by least squares, or on real raters.

## References

* R. C. Bose, *Least squares aspects of analysis of variance*, Institute of Statistics Mimeo Series
  9, University of North Carolina, 1949 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.RatersWithDifferentStandards

open Finset MeasureTheory ProbabilityTheory

variable {R A : Type*}

/-- **Grade graph.** Let $R$ be a set of raters, $A$ a set of answers and $E$ a finite set of pairs
$(r, a)$, the rater $r$ having graded the answer $a$. The grade graph has the raters and the answers
as vertices, and joins the rater $r$ and the answer $a$ when $(r, a) \in E$; it joins no two raters
and no two answers.

Source: introduced here. -/
def gradeGraph (E : Finset (R × A)) : SimpleGraph (R ⊕ A) :=
  SimpleGraph.fromRel fun x y => ∃ p ∈ E, x = Sum.inl p.1 ∧ y = Sum.inr p.2

/-- **Average grade of an answer.** Let $R$ be a set of raters, $A$ a set of answers, $E$ a finite
set of pairs $(r, a)$, the rater $r$ having graded the answer $a$, and $g(r, a)$ real grades. The
average grade of the answer $a$ is the mean of $g(r, a)$ over the pairs $(r, a) \in E$, and $0$ when
nobody graded $a$.

Source: introduced here. -/
noncomputable def averageGrade [DecidableEq A] (E : Finset (R × A)) (g : R → A → ℝ) (a : A) : ℝ :=
  (∑ p ∈ E with p.2 = a, g p.1 a) / #{p ∈ E | p.2 = a}

/-- **Centered average grade of an answer.** Let $R$ be a set of raters, $A$ a set of answers, $E$ a
finite set of pairs $(r, a)$, the rater $r$ having graded the answer $a$, and $g(r, a)$ real grades.
The centered grade of a pair $(r, a) \in E$ is $g(r, a)$ minus the mean grade of the rater $r$, the
mean of $g(r, b)$ over the pairs $(r, b) \in E$. The centered average grade of the answer $a$ is the
mean of the centered grades over the pairs $(r, a) \in E$, and $0$ when nobody graded $a$.

Source: introduced here. -/
noncomputable def centeredAverage [DecidableEq R] [DecidableEq A] (E : Finset (R × A))
    (g : R → A → ℝ) (a : A) : ℝ :=
  (∑ p ∈ E with p.2 = a,
    (g p.1 a - (∑ p' ∈ E with p'.1 = p.1, g p.1 p'.2) / #{p' ∈ E | p'.1 = p.1})) /
      #{p ∈ E | p.2 = a}

/-- **For an answer graded at least once, its average additive grade is its quality plus the mean
offset of its raters. With finite sets of answers and raters, at least one rater and every pair
graded, differences of averages equal differences of qualities.** Let $R$ be a set of raters, the
rater $r$ with an offset $o(r)$, let $A$ be a set of answers, the answer $a$ with a quality $u(a)$,
and let $E$ be a finite set of pairs $(r, a)$, the rater $r$ having graded the answer $a$ with the
grade $u(a) + o(r)$. Then:

1. if somebody graded the answer $a$, its average grade is $u(a)$ plus the mean of the offsets
   $o(r)$ over the pairs $(r, a) \in E$;
2. if there are finitely many raters and answers, at least one rater, and every rater graded every
   answer, then for all answers $a$ and $b$ the difference of their average grades is $u(a) - u(b)$.

Source: derived here. -/
theorem averageGrade_offsets [DecidableEq A] (E : Finset (R × A)) (u : A → ℝ) (o : R → ℝ)
    (a : A) :
    ((∃ p ∈ E, p.2 = a) → averageGrade E (fun r a => u a + o r) a =
      u a + (∑ p ∈ E with p.2 = a, o p.1) / #{p ∈ E | p.2 = a}) ∧
    ∀ [Fintype R] [Fintype A] [Nonempty R], (∀ p, p ∈ E) → ∀ b,
      averageGrade E (fun r a => u a + o r) a - averageGrade E (fun r a => u a + o r) b =
        u a - u b := by
  have h1 : ∀ c, (∃ p ∈ E, p.2 = c) → averageGrade E (fun r a => u a + o r) c =
      u c + (∑ p ∈ E with p.2 = c, o p.1) / #{p ∈ E | p.2 = c} := by
    rintro c ⟨p, hp, hpa⟩
    have hpos : (0 : ℝ) < #{p ∈ E | p.2 = c} := by
      exact_mod_cast card_pos.2 ⟨p, mem_filter.2 ⟨hp, hpa⟩⟩
    have hs : ∑ p ∈ E with p.2 = c, (u c + o p.1) = #{p ∈ E | p.2 = c} * u c +
        ∑ p ∈ E with p.2 = c, o p.1 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [averageGrade, hs, add_div, mul_div_cancel_left₀ _ hpos.ne']
  refine ⟨h1 a, fun hall b => ?_⟩
  obtain ⟨r₀⟩ := ‹Nonempty R›
  -- in a complete design every answer is graded by every rater
  have hraters : ∀ c : A, (∑ p ∈ E with p.2 = c, o p.1) / #{p ∈ E | p.2 = c} =
      (∑ r, o r) / Fintype.card R := by
    intro c
    have hf : ({p ∈ E | p.2 = c} : Finset (R × A)) = univ.map ⟨fun r => (r, c), fun r r' h => by
        simpa using h⟩ := by
      ext p
      simp only [mem_filter, hall, true_and, mem_map, mem_univ]
      constructor
      · intro h
        exact ⟨p.1, Prod.ext rfl h.symm⟩
      · rintro ⟨r, rfl⟩
        rfl
    rw [hf, sum_map, card_map, card_univ]
    rfl
  rw [h1 a ⟨(r₀, a), hall _, rfl⟩, h1 b ⟨(r₀, b), hall _, rfl⟩, hraters, hraters]
  ring

-- The adjacency of the grade graph: a rater and an answer, joined when the rater graded it.
private theorem gradeGraph_adj (E : Finset (R × A)) (x y : R ⊕ A) :
    (gradeGraph E).Adj x y ↔ (∃ p ∈ E, x = Sum.inl p.1 ∧ y = Sum.inr p.2) ∨
      ∃ p ∈ E, y = Sum.inl p.1 ∧ x = Sum.inr p.2 := by
  rw [gradeGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨p, -, h1, h2⟩ | ⟨p, -, h1, h2⟩ <;> rw [h1] at h2 <;> cases h2

-- A function on raters and answers that takes the same value at a rater and at every answer it
-- graded is constant on the connected components of the grade graph.
private theorem eq_of_reachable (E : Finset (R × A)) (x : R ⊕ A → ℝ)
    (hx : ∀ p ∈ E, x (Sum.inl p.1) = x (Sum.inr p.2)) {v w : R ⊕ A}
    (h : (gradeGraph E).Reachable v w) : x v = x w := by
  obtain ⟨W⟩ := h
  induction W with
  | nil => rfl
  | cons hadj _ ih =>
    rw [← ih]
    rcases (gradeGraph_adj E _ _).1 hadj with ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩
    · rw [h1, h2]; exact hx p hp
    · rw [h1, h2]; exact (hx p hp).symm

/-- **The grades determine the difference $u(a) - u(b)$ of the qualities of two answers exactly when
$a$ and $b$ are connected in the grade graph, and when every two answers are connected the grades
determine all the qualities up to one common constant.** Let $R$ be a set of raters, the rater $r$
with an offset $o(r)$, let $A$ be a set of answers, the answer $a$ with a quality $u(a)$, and let
$E$ be a finite set of pairs $(r, a)$, the rater $r$ having graded the answer $a$ with the grade
$u(a) + o(r)$. Then:

1. for all answers $a$ and $b$, the difference $u(a) - u(b)$ is the same for all qualities and
   offsets that give the same grades on $E$ exactly when $a$ and $b$ are connected in the grade
   graph;
2. if every two answers are connected in the grade graph, then for any qualities and offsets $u, o$
   and $u', o'$ that give the same grades on $E$ there is a real number $t$ with $u'(a) = u(a) + t$
   for every answer $a$ and $o'(r) = o(r) - t$ for every rater $r$ who graded some answer.

An answer that nobody graded is connected to no other vertex: by item 1 its difference with another
answer is not determined, and the hypothesis of item 2 then holds only if it is the only answer.

Source: for finite sets of answers and raters this is the criterion that every difference of two
treatment effects in an additive block design can be estimated exactly when the design is connected,
with raters as blocks; connected designs are due to R. C. Bose, *Least squares aspects of analysis
of variance*, Institute of Statistics Mimeo Series 9, University of North Carolina, 1949 (not read;
unverified). Derived here: the formulation for arbitrary vertex sets with finitely many observations
and the explicit shift on participating raters. -/
theorem difference_determined_iff (E : Finset (R × A)) :
    (∀ a b, (∀ (u u' : A → ℝ) (o o' : R → ℝ), (∀ p ∈ E, u p.2 + o p.1 = u' p.2 + o' p.1) →
        u a - u b = u' a - u' b) ↔ (gradeGraph E).Reachable (.inr a) (.inr b)) ∧
    ((∀ a b, (gradeGraph E).Reachable (.inr a) (.inr b)) → ∀ (u u' : A → ℝ) (o o' : R → ℝ),
      (∀ p ∈ E, u p.2 + o p.1 = u' p.2 + o' p.1) →
        ∃ t, (∀ a, u' a = u a + t) ∧ ∀ p ∈ E, o' p.1 = o p.1 - t) := by
  classical
  -- the differences of two explanations of the same grades, as one function on the graph
  have hpot : ∀ (u u' : A → ℝ) (o o' : R → ℝ), (∀ p ∈ E, u p.2 + o p.1 = u' p.2 + o' p.1) →
      ∀ p ∈ E, Sum.elim (fun r => o' r - o r) (fun a => u a - u' a) (Sum.inl p.1) =
        Sum.elim (fun r => o' r - o r) (fun a => u a - u' a) (Sum.inr p.2) := by
    intro u u' o o' h p hp
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith [h p hp]
  refine ⟨fun a b => ⟨fun h => ?_, fun hab u u' o o' h => ?_⟩, fun hall u u' o o' h => ?_⟩
  · -- if `b` is not connected to `a`, shift the component of `a`
    by_contra hab
    set C : R ⊕ A → Prop := fun v => (gradeGraph E).Reachable (.inr a) v
    have hC : ∀ p ∈ E, C (Sum.inl p.1) ↔ C (Sum.inr p.2) := by
      intro p hp
      have hadj : (gradeGraph E).Adj (Sum.inl p.1) (Sum.inr p.2) :=
        (gradeGraph_adj E _ _).2 (Or.inl ⟨p, hp, rfl, rfl⟩)
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have := h (fun _ => 0) (fun a' => if C (.inr a') then 1 else 0) (fun _ => 0)
      (fun r => if C (.inl r) then -1 else 0) (fun p hp => by
        by_cases hp' : C (Sum.inr p.2)
        · simp [hp', (hC p hp).2 hp']
        · simp [hp', mt (hC p hp).1 hp'])
    have ha : C (.inr a) := SimpleGraph.Reachable.refl _
    have hb : ¬ C (.inr b) := hab
    rw [ite_eq_left ha, ite_eq_right hb] at this
    norm_num at this
  · have := eq_of_reachable E _ (hpot u u' o o' h) hab
    simp only [Sum.elim_inr] at this
    linarith
  · -- with every two answers connected, the shift is the same for all answers
    by_cases hA : Nonempty A
    · obtain ⟨a₀⟩ := hA
      refine ⟨u' a₀ - u a₀, fun a => ?_, fun p hp => ?_⟩
      · have := eq_of_reachable E _ (hpot u u' o o' h) (hall a a₀)
        simp only [Sum.elim_inr] at this
        linarith
      · have h1 := hpot u u' o o' h p hp
        have h2 := eq_of_reachable E _ (hpot u u' o o' h) (hall p.2 a₀)
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
        linarith
    · refine ⟨0, fun a => absurd ⟨a⟩ hA, fun p _ => absurd ⟨p.2⟩ hA⟩

-- A rater and an answer it graded are connected.
private theorem reachable_of_mem {E : Finset (R × A)} {r : R} {a : A} (h : (r, a) ∈ E) :
    (gradeGraph E).Reachable (.inl r) (.inr a) :=
  ((gradeGraph_adj E _ _).2 (Or.inl ⟨(r, a), h, rfl, rfl⟩)).reachable

/-- **The average grades $9/2$ and $13/2$ can reverse the qualities $6$ and $5$ of two answers,
although all the answers can be compared: a severe rater grades only the better answer, a generous
one only the other, and a third rater grades both.** Let three raters $0, 1, 2$ have the offsets
$-3$, $3$ and $0$, let two answers $0$ and $1$ have the qualities $6$ and $5$, let the rater $0$
grade the answer $0$, the rater $1$ the answer $1$ and the rater $2$ both answers, each grade being
the quality plus the offset of the rater. Then:

1. the average grade of the answer $0$ is $9/2$;
2. the average grade of the answer $1$ is $13/2$;
3. the grade graph is connected.

The rater $2$ gives the grades $6$ and $5$.

Source: derived here. -/
theorem averageGrade_example :
    let E : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1), (2, 0), (2, 1)}
    let u : Fin 2 → ℝ := ![6, 5]
    let o : Fin 3 → ℝ := ![-3, 3, 0]
    averageGrade E (fun r a => u a + o r) 0 = 9 / 2 ∧
      averageGrade E (fun r a => u a + o r) 1 = 13 / 2 ∧ (gradeGraph E).Connected := by
  intro E u o
  have hf0 : ({p ∈ E | p.2 = 0} : Finset (Fin 3 × Fin 2)) = {(0, 0), (2, 0)} := by decide
  have hf1 : ({p ∈ E | p.2 = 1} : Finset (Fin 3 × Fin 2)) = {(1, 1), (2, 1)} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [averageGrade, hf0, sum_pair (by decide), card_pair (by decide)]
    norm_num [u, o]
  · rw [averageGrade, hf1, sum_pair (by decide), card_pair (by decide)]
    norm_num [u, o]
  · -- every vertex is connected to the answer `0`
    have h20 := reachable_of_mem (E := E) (r := 2) (a := 0) (by decide)
    have h21 := reachable_of_mem (E := E) (r := 2) (a := 1) (by decide)
    have h00 := reachable_of_mem (E := E) (r := 0) (a := 0) (by decide)
    have h11 := reachable_of_mem (E := E) (r := 1) (a := 1) (by decide)
    have hall : ∀ v, (gradeGraph E).Reachable (.inr 0) v := by
      rintro (r | a)
      · fin_cases r
        · exact h00.symm
        · exact (h20.symm.trans h21).trans h11.symm
        · exact h20.symm
      · fin_cases a
        · rfl
        · exact h20.symm.trans h21
    exact ⟨fun v w => (hall v).symm.trans (hall w)⟩

/-- **Subtracting the mean grade of each rater removes the offsets from the average grades, and, for
finitely many raters and answers, at least one rater, and every rater grading every answer, the
difference of two centered average grades is the difference $u(a) - u(b)$ of the qualities.** Let
$R$ be a set of raters, the rater $r$ with an offset $o(r)$, let $A$ be a set of answers, the answer
$a$ with a quality $u(a)$, and let $E$ be a finite set of pairs $(r, a)$, the rater $r$ having
graded the answer $a$ with the grade $u(a) + o(r)$. Then:

1. the centered average grade of every answer is the same for the offsets $o$ and for the offsets
   $0$;
2. if there are finitely many raters and answers, at least one rater, and every rater graded every
   answer, then for all answers $a$ and $b$ the difference of their centered average grades is
   $u(a) - u(b)$.

Source: derived here. -/
theorem centeredAverage_offsets [DecidableEq R] [DecidableEq A] (E : Finset (R × A))
    (u : A → ℝ) (o : R → ℝ) (a : A) :
    centeredAverage E (fun r a => u a + o r) a = centeredAverage E (fun _ a => u a) a ∧
    ∀ [Fintype R] [Fintype A] [Nonempty R], (∀ p, p ∈ E) → ∀ b,
      centeredAverage E (fun r a => u a + o r) a - centeredAverage E (fun r a => u a + o r) b =
        u a - u b := by
  -- the mean grade of a rater who graded something is its mean quality plus its offset
  have hmean : ∀ p ∈ E, (∑ p' ∈ E with p'.1 = p.1, (u p'.2 + o p.1)) / #{p' ∈ E | p'.1 = p.1} =
      (∑ p' ∈ E with p'.1 = p.1, u p'.2) / #{p' ∈ E | p'.1 = p.1} + o p.1 := by
    intro p hp
    have hpos : (0 : ℝ) < #{p' ∈ E | p'.1 = p.1} := by
      exact_mod_cast card_pos.2 ⟨p, by simp [hp]⟩
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hpos.ne']
  have h1 : ∀ c, centeredAverage E (fun r a => u a + o r) c =
      centeredAverage E (fun _ a => u a) c := by
    intro c
    simp only [centeredAverage]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [hmean p (mem_filter.1 hp).1]
    ring
  refine ⟨h1 a, fun hall b => ?_⟩
  obtain ⟨r₀⟩ := ‹Nonempty R›
  -- in a complete design every rater has the mean quality of all the answers
  have hrater : ∀ r : R, (∑ p' ∈ E with p'.1 = r, u p'.2) / #{p' ∈ E | p'.1 = r} =
      (∑ c, u c) / Fintype.card A := by
    intro r
    have hf : ({p' ∈ E | p'.1 = r} : Finset (R × A)) = univ.map ⟨fun c => (r, c), fun c c' h => by
        simpa using h⟩ := by
      ext p
      simp only [mem_filter, hall, true_and, mem_map, mem_univ]
      constructor
      · intro h
        exact ⟨p.2, Prod.ext h.symm rfl⟩
      · rintro ⟨c, rfl⟩
        rfl
    rw [hf, sum_map, card_map, card_univ]
    rfl
  have hcard : ∀ c : A, (0 : ℝ) < #{p ∈ E | p.2 = c} := fun c => by
    exact_mod_cast card_pos.2 ⟨(r₀, c), by simp [hall]⟩
  have h2 : ∀ c, centeredAverage E (fun _ a => u a) c = u c - (∑ c, u c) / Fintype.card A := by
    intro c
    simp only [centeredAverage]
    have hs : ∀ p ∈ ({p ∈ E | p.2 = c} : Finset (R × A)),
        u c - (∑ p' ∈ E with p'.1 = p.1, u p'.2) / #{p' ∈ E | p'.1 = p.1} =
          u c - (∑ c, u c) / Fintype.card A := fun p _ => by rw [hrater p.1]
    rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (hcard c).ne']
  rw [h1, h1, h2, h2]
  ring

/-- **The centered average grades $1/2$ and $1$ can reverse the qualities $6$ and $5$ of two
answers, for all offsets and although all the answers can be compared: a rater who saw only the two
good answers gives the better of them a small centered grade.** Let two raters $0$ and $1$ have any
offsets, let three answers $0, 1, 2$ have the qualities $6$, $5$ and $0$, let the rater $0$ grade
the answers $0$ and $1$ and the rater $1$ the answers $1$ and $2$, each grade being the quality plus
the offset of the rater. Then:

1. the centered average grade of the answer $0$ is $1/2$;
2. the centered average grade of the answer $1$ is $1$;
3. the centered average grade of the answer $2$ is $-5/2$;
4. the grade graph is connected.

Source: derived here. -/
theorem centeredAverage_example (o : Fin 2 → ℝ) :
    let E : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (1, 1), (1, 2)}
    let u : Fin 3 → ℝ := ![6, 5, 0]
    centeredAverage E (fun r a => u a + o r) 0 = 1 / 2 ∧
      centeredAverage E (fun r a => u a + o r) 1 = 1 ∧
      centeredAverage E (fun r a => u a + o r) 2 = -5 / 2 ∧ (gradeGraph E).Connected := by
  intro E u
  have hr0 : ({p ∈ E | p.1 = 0} : Finset (Fin 2 × Fin 3)) = {(0, 0), (0, 1)} := by decide
  have hr1 : ({p ∈ E | p.1 = 1} : Finset (Fin 2 × Fin 3)) = {(1, 1), (1, 2)} := by decide
  have ha0 : ({p ∈ E | p.2 = 0} : Finset (Fin 2 × Fin 3)) = {(0, 0)} := by decide
  have ha1 : ({p ∈ E | p.2 = 1} : Finset (Fin 2 × Fin 3)) = {(0, 1), (1, 1)} := by decide
  have ha2 : ({p ∈ E | p.2 = 2} : Finset (Fin 2 × Fin 3)) = {(1, 2)} := by decide
  -- the mean grades of the two raters
  have hm0 : (∑ p' ∈ E with p'.1 = 0, (u p'.2 + o 0)) / #{p' ∈ E | p'.1 = 0} = 11 / 2 + o 0 := by
    rw [hr0, sum_pair (by decide), card_pair (by decide)]
    norm_num [u]
    ring
  have hm1 : (∑ p' ∈ E with p'.1 = 1, (u p'.2 + o 1)) / #{p' ∈ E | p'.1 = 1} = 5 / 2 + o 1 := by
    rw [hr1, sum_pair (by decide), card_pair (by decide)]
    norm_num [u]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [centeredAverage, ha0, sum_singleton, card_singleton]
    simp only [hm0]
    norm_num [u]
  · rw [centeredAverage, ha1, sum_pair (by decide), card_pair (by decide)]
    simp only [hm0, hm1]
    norm_num [u]
  · rw [centeredAverage, ha2, sum_singleton, card_singleton]
    simp only [hm1]
    norm_num [u]
  · have h00 := reachable_of_mem (E := E) (r := 0) (a := 0) (by decide)
    have h01 := reachable_of_mem (E := E) (r := 0) (a := 1) (by decide)
    have h11 := reachable_of_mem (E := E) (r := 1) (a := 1) (by decide)
    have h12 := reachable_of_mem (E := E) (r := 1) (a := 2) (by decide)
    have hall : ∀ v, (gradeGraph E).Reachable (.inr 1) v := by
      rintro (r | a)
      · fin_cases r
        · exact h01.symm
        · exact h11.symm
      · fin_cases a
        · exact h01.symm.trans h00
        · rfl
        · exact h11.symm.trans h12
    exact ⟨fun v w => (hall v).symm.trans (hall w)⟩

-- The variance of a constant plus a combination of pairwise independent variables.
private theorem variance_affine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (Z : ι → Ω → ℝ) (hZ : ∀ k, MemLp (Z k) 2 P)
    (hind : Pairwise fun k l => Z k ⟂ᵢ[P] Z l) (c : ℝ) (w : ι → ℝ) :
    variance (fun ω => c + ∑ k, w k * Z k ω) P = ∑ k, w k ^ 2 * variance (Z k) P := by
  have hm : ∀ k, MemLp (fun ω => w k * Z k ω) 2 P := fun k => (hZ k).const_mul (w k)
  rw [variance_const_add (memLp_finsetSum univ fun k _ => hm k).aestronglyMeasurable]
  have hsum : (fun ω => ∑ k, w k * Z k ω) = ∑ k ∈ univ, fun ω => w k * Z k ω := by
    funext ω
    simp [Finset.sum_apply]
  rw [hsum, IndepFun.variance_sum (fun k _ => hm k) fun k _ l _ hkl =>
    (hind hkl).comp (measurable_const_mul (w k)) (measurable_const_mul (w l))]
  refine sum_congr rfl fun k _ => ?_
  exact variance_const_mul (w k) (Z k) P

/-- **For square-integrable pairwise independent noises of variance $s^2$, the mean of $m\ge1$
same-rater differences has variance $2s^2/m$. With $n\ge1$ raters per answer in separate groups and
square-integrable offsets of variance $\tau^2$ pairwise independent together with the noises, the
difference of means has variance $2(\tau^2+s^2)/n$. For $s^2>0$ the latter is no larger exactly when
$n\ge m(1+\tau^2/s^2)$.** On a probability space, let a rater grade an answer by its quality plus
the rater's offset plus a noise, and let two answers have the qualities $x$ and $y$. Let $s^2$ and
$\tau^2$ be real numbers.

* Within raters: $m$ raters each grade both answers; the rater $i$ has an offset $O_i$, any random
  variable, and the noises $N_i$ on the first answer and $N'_i$ on the second, square-integrable,
  pairwise independent, of variance $s^2$.
* Between raters: $n$ raters grade the first answer and $n$ others the second; they are drawn at
  random: their offsets and their noises are square-integrable and pairwise independent, the offsets
  of variance $\tau^2$ and the noises of variance $s^2$.

Then:

1. within raters, the mean over the $m$ raters of the differences of their two grades has the
   variance $2s^2/m$;
2. between raters, the difference of the mean grades of the two groups of $n$ raters has the
   variance $2(\tau^2 + s^2)/n$;
3. for $m \ge 1$, $n \ge 1$ and $s^2 > 0$, $2(\tau^2 + s^2)/n \le 2s^2/m$ exactly when
   $n \ge m(1 + \tau^2/s^2)$.

An empty mean and division by zero give zero. Both sides of item 1 vanish for $m=0$, and both sides
of item 2 for $n=0$.

Source: derived here, with the proofs: items 1 and 2 by the cancellation of the shared offset and
the additivity of variances of pairwise independent square-integrable variables, item 3 by comparing
the two formulas. -/
theorem variance_within_between {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x y s2 t2 : ℝ) :
    (∀ (m : ℕ) (O : Fin m → Ω → ℝ) (N : Fin m × Bool → Ω → ℝ), (∀ k, MemLp (N k) 2 P) →
      Pairwise (fun k l => N k ⟂ᵢ[P] N l) → (∀ k, variance (N k) P = s2) →
      variance (fun ω => (1 / m : ℝ) * ∑ i, ((x + O i ω + N (i, true) ω) -
        (y + O i ω + N (i, false) ω))) P = 2 * s2 / m) ∧
    (∀ (n : ℕ) (O N : Bool × Fin n → Ω → ℝ), (∀ k, MemLp (Sum.elim O N k) 2 P) →
      Pairwise (fun k l => Sum.elim O N k ⟂ᵢ[P] Sum.elim O N l) →
      (∀ k, variance (O k) P = t2) → (∀ k, variance (N k) P = s2) →
      variance (fun ω => (1 / n : ℝ) * ∑ i, (x + O (true, i) ω + N (true, i) ω) -
        (1 / n : ℝ) * ∑ j, (y + O (false, j) ω + N (false, j) ω)) P = 2 * (t2 + s2) / n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → 0 < s2 →
      (2 * (t2 + s2) / n ≤ 2 * s2 / m ↔ m * (1 + t2 / s2) ≤ n)) := by
  refine ⟨fun m O N hN hind hvar => ?_, fun n O N hZ hind hvO hvN => ?_,
    fun m n hm hn hs => ?_⟩
  · -- within: the offsets cancel, and only the noises are left
    have e : (fun ω => (1 / m : ℝ) * ∑ i, ((x + O i ω + N (i, true) ω) -
        (y + O i ω + N (i, false) ω))) = fun ω => (1 / m : ℝ) * m * (x - y) +
          ∑ k, (if k.2 then (1 / m : ℝ) else -(1 / m)) * N k ω := by
      funext ω
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [mul_sum, show (1 / m : ℝ) * m * (x - y) = ∑ _i : Fin m, (1 / m : ℝ) * (x - y) by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, variance_affine N hN hind]
    simp only [hvar, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      ring
  · -- between: the offsets of different raters add to the noises
    set Z := Sum.elim O N with hZdef
    have e : (fun ω => (1 / n : ℝ) * ∑ i, (x + O (true, i) ω + N (true, i) ω) -
        (1 / n : ℝ) * ∑ j, (y + O (false, j) ω + N (false, j) ω)) = fun ω =>
          (1 / n : ℝ) * n * (x - y) + ∑ k, (if (Sum.elim Prod.fst Prod.fst k : Bool) then
            (1 / n : ℝ) else -(1 / n)) * Z k ω := by
      funext ω
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Sum.elim_inl, Sum.elim_inr,
        hZdef, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      ring
    rw [e, variance_affine Z hZ hind]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true, Sum.elim_inl, Sum.elim_inr, hZdef, hvO, hvN, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn' hm']
    have e : (m : ℝ) * (1 + t2 / s2) = m * (s2 + t2) / s2 := by field_simp
    rw [e, div_le_iff₀ hs]
    constructor <;> intro h <;> nlinarith

end Cslib.MachineLearning.RatersWithDifferentStandards
