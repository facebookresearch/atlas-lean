/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # First and second seek moments on a ring with one broken edge -/

@[expose] public section
namespace BrokenRing
open Finset

/-- **A failed edge on the chosen arc forces travel along the complementary arc.**
On a finite ring with a known arc set $A$, assign rational lengths and a
normalized law for the one broken edge. The raw moment of degree $d$ uses
the intact arc length unless the break lies on that arc, in which case the
head travels the remaining circumference. This polynomial register also
accepts formal weights without positivity or normalization.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, local tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape cells and movement. The single-break seek model is local. Defined here. -/
def moment {I : Type*} [Fintype I] (l p : I → ℚ) (d : ℕ) (A : Finset I) : ℚ :=
  let a := ∑ i ∈ A, l i
  let q := ∑ i ∈ A, p i
  (1 - q) * a ^ d + q * ((∑ i, l i) - a) ^ d

private theorem fourReads {I : Type*} [Fintype I] [DecidableEq I] (l p : I → ℚ)
    (A : Finset I) (i j : I) (hi : i ∉ A) (hj : j ∉ A) (ne : i ≠ j) :
    let delta := fun d => moment l p d (insert i (insert j A)) - moment l p d (insert j A) -
      moment l p d (insert i A) + moment l p d A
    delta 1 = -2 * (l i * p j + l j * p i) ∧
      delta 2 = 2 * l i * l j + (∑ k, l k) * delta 1 := by
  intro delta; have ni : i ∉ insert j A := by simp [ne, hi]
  dsimp only [delta, moment]; simp only [sum_insert ni, sum_insert hi, sum_insert hj, pow_one]
  constructor <;> ring

private theorem algebra (C D x r s : ℚ) (pc : 0 < C) (pr : 0 < r)
    (a : x ^ 2 = 1 + 2 * (D - C) * r) (b : x * s = r)
    (f : x * D = C + (D - C) * (r * C + 1)) (g : r * C + 1 = x + s * D) : D = C := by
  by_contra ne
  have t : D - C≠0 := sub_ne_zero.mpr ne
  have neq : x - 1≠0 := by
    intro z; have e : x = 1 := by linarith
    rw [e] at a; have bad : (D - C) * r = 0 := by linarith
    exact (mul_ne_zero t pr.ne') bad
  have e : (x - 1) * D = (D - C) * r * C := by linear_combination f
  have ff : (x - 1) * (2 * D - (x + 1) * C) = 0 := by linear_combination 2 * e - C * a
  have f' := (mul_eq_zero.mp ff).resolve_left neq
  have gg : (x - 1) * (x * C ^ 2 - D ^ 2) = 0 := by
    linear_combination (D - C) * D * C * b + x * C * (f + (D - C) * g) - D * e
  have g' := (mul_eq_zero.mp gg).resolve_left neq
  have hh : (x - 1) ^ 2 * C ^ 2 = 0 := by
    linear_combination -(2 * D + (x + 1) * C) * f' - 4 * g'
  exact (mul_ne_zero (pow_ne_zero _ neq) (pow_ne_zero _ pc.ne')) hh

private theorem pencil {I : Type*} [Fintype I] (l p L P : I → ℚ)
    (lp : ∀ i, 0 < l i) (pp : ∀ i, 0 < p i) (LP : ∀ i, 0 < L i)
    (norm : ∑ i, p i = 1) (norm' : ∑ i, P i = 1) (w : Fin 4 → I) (inj : Function.Injective w)
    (h : ∀ i j, i ≠ j → l i * p j + l j * p i = L i * P j + L j * P i)
    (k : ∀ i j, i ≠ j → L i * L j = l i * l j +
      ((∑ u, L u) - (∑ u, l u)) * (l i * p j + l j * p i)) :
    l = L ∧ p = P := by
  classical
  let C := ∑ i, l i; let D := ∑ i, L i
  let x := fun i => L i / l i; let r := fun i => p i / l i; let s := fun i => P i / l i
  have xp i : 0 < x i := div_pos (LP _) (lp _)
  have rp i : 0 < r i := div_pos (pp _) (lp _)
  have Cpos : 0 < C := sum_pos' (fun i _ => (lp i).le) ⟨w 0, mem_univ _, lp _⟩
  have X i j (ne : i ≠ j) : x i * x j = 1 + (D - C) * (r i + r j) := by
    dsimp only [x, D, C, r]; field_simp [(lp i).ne',(lp j).ne']; nlinarith only [k i j ne]
  have Y i j (ne : i ≠ j) : x i * s j + x j * s i = r i + r j := by
    dsimp only [x, s, r]; field_simp [(lp i).ne',(lp j).ne']; nlinarith only [h i j ne]
  have ix : ∀ a b : Fin 4, a ≠ b → w a ≠ w b := fun _ _ q => inj.ne q
  have dc : D = C := by
    by_contra bad
    have tetr : (x (w 0) - x (w 1)) * (x (w 2) - x (w 3)) = 0 := by
      linear_combination X _ _ (ix 0 2 (by decide)) - X _ _ (ix 0 3 (by decide)) -
        X _ _ (ix 1 2 (by decide)) + X _ _ (ix 1 3 (by decide))
    have pair : ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i = x j := by
      rcases mul_eq_zero.mp tetr with a|b
      · exact ⟨w 0, w 1, w 2, ix _ _ (by decide), ix _ _ (by decide), ix _ _ (by decide),
          sub_eq_zero.mp a⟩
      · exact ⟨w 2, w 3, w 0, ix _ _ (by decide), ix _ _ (by decide), ix _ _ (by decide),
          sub_eq_zero.mp b⟩
    obtain ⟨i, j, k, ij, jk, ik, eq⟩:=pair
    have yr : r i = r j := by
      have z : (D - C) * (r i - r j) = 0 := by
        have v:=X i k ik; rw [eq] at v; linear_combination X j k jk - v
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr bad))
    have ys : s i = s j := by
      have z : x k * (s i - s j) = 0 := by
        have v:=Y i k ik; rw [eq, yr] at v; linear_combination v - Y j k jk
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (xp k).ne')
    have xd (v) : x i * x v = 1 + (D - C) * (r i + r v) := by
      by_cases q : i = v
      · subst v; simpa only [←eq,←yr] using X i j ij
      · exact X i v q
    have yd (v) : x i * s v + x v * s i = r i + r v := by
      by_cases q : i = v
      · subst v; simpa only [←eq,←ys,←yr] using Y i j ij
      · exact Y i v q
    have localX := xd i; have localY := yd i
    have Xmul v : x v * l v = L v := div_mul_cancel₀ _ (lp v).ne'
    have Rmul v : r v * l v = p v := div_mul_cancel₀ _ (lp v).ne'
    have Smul v : s v * l v = P v := div_mul_cancel₀ _ (lp v).ne'
    have sum1 (v) : x i * L v = l v + (D - C) * (r i * l v + p v) := by
      rw [←Xmul,←Rmul]; linear_combination l v * xd v
    have sum2 (v) : r i * l v + p v = x i * P v + s i * L v := by
      rw [←Rmul,←Smul,←Xmul]; linear_combination -l v * yd v
    have a : (∑ v, x i * L v)=∑ v, (l v + (D - C) * (r i * l v + p v)) :=
      sum_congr rfl (fun v _ => sum1 v)
    have b : (∑ v, (r i * l v + p v))=∑ v, (x i * P v + s i * L v) :=
      sum_congr rfl (fun v _ => sum2 v)
    simp only [sum_add_distrib,←mul_sum, norm, norm', mul_one] at a b
    exact bad (algebra C D (x i) (r i) (s i) Cpos (rp i) (by nlinarith only [localX])
      (by linarith only [localY]) a b)
  have prod i j (ne : i ≠ j) : x i * x j = 1 := by
    simpa only [dc, sub_self, zero_mul, add_zero] using X i j ne
  have third (i : I) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    by_cases a : i = w 0
    · subst i; exact ⟨w 1, w 2, ix _ _ (by decide), ix _ _ (by decide), ix _ _ (by decide)⟩
    by_cases b : i = w 1
    · subst i; exact ⟨w 0, w 2, ix _ _ (by decide), ix _ _ (by decide), ix _ _ (by decide)⟩
    exact ⟨w 0, w 1, a, b, ix _ _ (by decide)⟩
  have one i : x i = 1 := by
    obtain ⟨j, k, ij, ik, jk⟩:=third i
    have eq : x j = x k := mul_left_cancel₀ (xp i).ne' ((prod i j ij).trans (prod i k ik).symm)
    have h1:=prod j k jk; rw [←eq] at h1; have z:=xp j; have v : x j = 1 := by nlinarith
    simpa [v] using prod i j ij
  have eql i : l i = L i := by
    have v:=one i; dsimp [x] at v
    exact ((div_eq_one_iff_eq (lp i).ne').mp v).symm
  refine ⟨funext eql, funext (fun i => ?_)⟩; obtain ⟨j, k, ij, ik, jk⟩:=third i
  have add i j (ne : i ≠ j) : s i + s j = r i + r j := by simpa [one, add_comm] using Y i j ne
  have v : s i = r i := by linarith only [add i j ij, add i k ik, add j k jk]
  exact ((div_left_inj₀ (lp i).ne').mp v).symm

/-- **Two seek moments identify lengths and break masses on rings with at least four arcs.**
The edge roster is finite and contains four distinct named arcs. Both fits
have strictly positive lengths; the first break law has positive masses and
both break laws have unit total. For every pair of distinct edges the survey
contains a common interior set and the three sets formed by adjoining the
first edge, the second or both. All intervals in a known linear listing of
the ring supply such probes, using the strict interior between the two edges.
Agreement of the first and second raw moments on the survey forces the two
length and break tables to coincide. No separation among length-to-mass
ratios is assumed, and the circumference need not be known.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, local tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The broken-ring two-moment identification result is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] [DecidableEq I] (l p L P : I → ℚ)
    (lp : ∀ i, 0 < l i) (pp : ∀ i, 0 < p i) (LP : ∀ i, 0 < L i)
    (norm : ∑ i, p i = 1) (norm' : ∑ i, P i = 1) (w : Fin 4 → I) (inj : Function.Injective w)
    (seen : Finset I → Prop) (covers : ∀ i j, i ≠ j → ∃ A : Finset I, i ∉ A ∧ j ∉ A ∧
      seen A ∧ seen (insert i A) ∧ seen (insert j A) ∧ seen (insert i (insert j A)))
    (same : ∀ A, seen A → ∀ d ∈ ({1,2} : Finset ℕ),
      moment l p d A = moment L P d A) : l = L ∧ p = P := by
  apply pencil l p L P lp pp LP norm norm' w inj
  all_goals
    intro i j ne; obtain ⟨A, ni, nj, a, b, c, d⟩:=covers i j ne
    obtain ⟨x, y⟩:=fourReads l p A i j ni nj ne
    obtain ⟨X, Y⟩:=fourReads L P A i j ni nj ne
    have first (S) (hs : seen S) := same S hs 1 (by decide)
    have second (S) (hs : seen S) := same S hs 2 (by decide)
    simp only [first A a, first _ b, first _ c, first _ d, second A a, second _ b,
      second _ c, second _ d] at x y
  · linarith only [x, X]
  · linear_combination (y - Y) / 2 - ((∑ u, L u) - (∑ u, l u)) * x / 2


private def interval {n : ℕ} (a b : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => a ≤ i.val ∧ i.val < b)

private theorem intervalCover {n : ℕ} (i j : Fin n) (ne : i ≠ j) :
    let seen := fun A : Finset (Fin n) => ∃ a b : ℕ, A=interval a b
    ∃ A : Finset (Fin n), i ∉ A ∧ j ∉ A ∧ seen A ∧ seen (insert i A) ∧ seen (insert j A) ∧
      seen (insert i (insert j A)) := by
  intro seen
  have ordered (i j : Fin n) (lt : i.val < j.val) :
      ∃ A : Finset (Fin n), i ∉ A ∧ j ∉ A ∧ seen A ∧ seen (insert i A) ∧ seen (insert j A) ∧
        seen (insert i (insert j A)) := by
    let A : Finset (Fin n) := interval (i.val+1) j.val
    have ni : i ∉ A := by simp [A,interval]
    have nj : j ∉ A := by simp [A,interval]
    refine ⟨A,ni,nj,⟨_,_,rfl⟩,⟨i.val,j.val,?_⟩,⟨i.val+1,j.val+1,?_⟩,⟨i.val,j.val+1,?_⟩⟩
    all_goals
      ext k; simp only [A,interval,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]; omega
  rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with lt|gt
  · exact ordered _ _ lt
  · obtain ⟨A,nj,ni,s,b,c,d⟩:=ordered _ _ gt
    exact ⟨A,ni,nj,s,c,b,by rwa [insert_comm]⟩

/-- **All contiguous seeks suffice on a known circular ordering of at least four arcs.**
Number the $n+4$ arcs in clockwise order and report both raw moments for every
half-open index interval (an empty interval has zero moments). A single break
forces travel on the remaining path. The two proposed rational length vectors
are positive, the first break law is strictly positive, and both break vectors
sum to one. Equal readings imply equal lengths and break vectors, without a
known circumference or any condition on their ratios.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, local tape motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape sites. The contiguous-seek calibration is local. Proved here. -/
theorem ringSeeks (n : ℕ) (l p L P : Fin (n + 4) → ℚ)
    (lp : ∀ i, 0 < l i) (pp : ∀ i, 0 < p i) (LP : ∀ i, 0 < L i)
    (norm : ∑ i, p i = 1) (norm' : ∑ i, P i = 1)
    (rows : ∀ a b : ℕ, ∀ d ∈ ({1,2} : Finset ℕ),
      let A := univ.filter (fun i : Fin (n + 4) => a ≤ i.val ∧ i.val < b)
      moment l p d A = moment L P d A) : l = L ∧ p = P := by
  let w := fun i : Fin 4 => (⟨i.val,by omega⟩ : Fin (n + 4))
  have wi : Function.Injective w := fun _ _ h => Fin.ext (congrArg (fun z : Fin (n + 4) => z.val) h)
  apply identify l p L P lp pp LP norm norm' w wi
    (fun A => ∃ a b : ℕ, A=interval a b) (fun i j ne => intervalCover i j ne)
  rintro _ ⟨a,b,rfl⟩; exact rows a b

end BrokenRing
