/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Branch factors and Frobenius for a genus-three curve -/

namespace MetaMathlibExt
open Polynomial
private def ev {R : Type*} [CommRing R] (x : R) (l : List ℕ) :=
  l.foldr (fun (a : ℕ) (v : R) ↦ x * v + (a : R)) 1

private def H {R : Type*} [CommRing R] (x : R) :=
  (9 * x ^ 3 - 18 * x ^ 2 + 8 * x - 1) ^ 2 - 4 * x ^ 7

private theorem splitH {R : Type*} [CommRing R] (x : R) :
    H x = -(x - 1) * (4 * x - 1) * (x ^ 2 - 3 * x + 1) * (x ^ 3 - 16 * x ^ 2 + 8 * x - 1) :=
  by unfold H; ring

private def ps : Fin 20 → ℕ :=
  ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def factors : Fin 20 → List (List ℕ) :=
  ![[[2], [2], [1, 0], [2, 2, 2]], [[4], [1], [1], [1], [4, 3, 4]],
    [[3], [5], [6], [2, 2], [1, 4]], [[2], [6], [8], [10], [10, 8, 6]],
    [[1], [3], [12], [12, 9], [1, 10]], [[4], [16], [1, 14], [16, 8, 1]],
    [[3], [13], [14], [18], [18, 8, 3]], [[17], [19], [22], [6, 11], [1, 20]],
    [[4], [6], [7], [22], [28], [24, 7]], [[11], [17], [22], [23], [30], [7, 24]],
    [[7], [9], [25], [26], [36], [1, 34]], [[5], [10], [33], [39], [40], [21, 27]],
    [[32], [42], [1, 40], [42, 8, 27]], [[35], [44], [46], [16, 34], [1, 44]],
    [[13], [16], [36], [38], [52], [1, 50]], [[24], [32], [44], [54], [58], [12, 48]],
    [[15], [16], [42], [60], [60, 8, 45]], [[44], [50], [66], [35, 7], [1, 64]],
    [[7], [53], [61], [70], [70, 8, 55]], [[18], [37], [72], [71, 20], [1, 70]]]

private theorem pp : ∀ i : Fin 20, (ps i).Prime := by decide +kernel

private theorem loc (i : Fin 20) {R : Type*} [CommRing R] (h : (ps i : R) = 0) (x : R) :
    H x = -4 * ((factors i).map (ev x)).prod := by
  fin_cases i
  · change (3 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (35 * x ^ 6 - 88 * x ^ 5 + 188 * x ^ 4 - 62 * x ^ 3 + 68 * x ^ 2 + 16 * x + 11) * h
  · change (5 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (25 * x ^ 6 - 28 * x ^ 5 + 172 * x ^ 4 + 42 * x ^ 3 + 112 * x ^ 2 + 48 * x + 13) * h
  · change (7 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (23 * x ^ 6 + 44 * x ^ 5 + 428 * x ^ 4 + 742 * x ^ 3 + 956 * x ^ 2 + 584 * x + 103) * h
  · change (11 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (19 * x ^ 6 + 116 * x ^ 5 + 948 * x ^ 4 + 2970 * x ^ 3 + 5452 * x ^ 2 + 5904 * x +
          3491) *
        h
  · change (13 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (17 * x ^ 6 + 116 * x ^ 5 + 892 * x ^ 4 + 2442 * x ^ 3 + 3232 * x ^ 2 + 1616 * x +
          133) *
        h
  · change (17 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (13 * x ^ 6 + 72 * x ^ 5 + 392 * x ^ 4 + 990 * x ^ 3 + 3044 * x ^ 2 + 3568 * x + 241) *
        h
  · change (19 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (15 * x ^ 6 + 184 * x ^ 5 + 1728 * x ^ 4 + 6922 * x ^ 3 + 18148 * x ^ 2 + 36560 * x +
          37243) *
        h
  · change (23 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (19 * x ^ 6 + 532 * x ^ 5 + 9580 * x ^ 4 + 83638 * x ^ 3 + 306000 * x ^ 2 + 163056 * x +
          7415) *
        h
  · change (29 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (13 * x ^ 6 + 272 * x ^ 5 + 3860 * x ^ 4 + 29110 * x ^ 3 + 129076 * x ^ 2 + 319408 * x +
          342581) *
        h
  · change (31 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (19 * x ^ 6 + 844 * x ^ 5 + 23412 * x ^ 4 + 354734 * x ^ 3 + 2830656 * x ^ 2 +
            9488080 * x +
          2563951) *
        h
  · change (37 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (17 * x ^ 6 + 796 * x ^ 5 + 21932 * x ^ 4 + 310186 * x ^ 3 + 2118648 * x ^ 2 +
            5476088 * x +
          159373) *
        h
  · change (41 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (17 * x ^ 6 + 904 * x ^ 5 + 27472 * x ^ 4 + 422742 * x ^ 3 + 3079040 * x ^ 2 +
            8789224 * x +
          5273561) *
        h
  · change (43 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (15 * x ^ 6 + 680 * x ^ 5 + 15920 * x ^ 4 + 138978 * x ^ 3 + 60260 * x ^ 2 +
            211328 * x +
          5251) *
        h
  · change (47 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (19 * x ^ 6 + 1392 * x ^ 5 + 56544 * x ^ 4 + 1144338 * x ^ 3 + 9446924 * x ^ 2 +
            4456400 * x +
          96463) *
        h
  · change (53 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (17 * x ^ 6 + 1264 * x ^ 5 + 53040 * x ^ 4 + 1176398 * x ^ 3 + 13014228 * x ^ 2 +
            56072624 * x +
          1116701) *
        h
  · change (59 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (19 * x ^ 6 + 1876 * x ^ 5 + 105404 * x ^ 4 + 3264330 * x ^ 3 + 53009900 * x ^ 2 +
            355731664 * x +
          86104307) *
        h
  · change (61 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (13 * x ^ 6 + 776 * x ^ 5 + 24284 * x ^ 4 + 346038 * x ^ 3 + 1861780 * x ^ 2 +
            720944 * x +
          2379541) *
        h
  · change (67 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (15 * x ^ 6 + 1204 * x ^ 5 + 49056 * x ^ 4 + 879774 * x ^ 3 + 5323356 * x ^ 2 +
            19496032 * x +
          303403) *
        h
  · change (71 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (15 * x ^ 6 + 1292 * x ^ 5 + 56004 * x ^ 4 + 1040086 * x ^ 3 + 5095372 * x ^ 2 +
            1916024 * x +
          6247431) *
        h
  · change (73 : R) = 0 at h; dsimp [H, factors];
    simp [ev, List.prod_cons, List.prod_nil, List.map_cons];
    linear_combination
      (13 * x ^ 6 + 956 * x ^ 5 + 35964 * x ^ 4 + 644322 * x ^ 3 + 5133048 * x ^ 2 +
            13129256 * x +
          186553) *
        h

private theorem evX {K : Type*} [Field K] (l : List ℕ) (x : K) :
    (ev (X : K[X]) l).eval x = ev x l := by
  induction l with
  | nil => simp [ev]
  | cons a t ih =>
    change ((X * ev (X : K[X]) t + (a : K[X])).eval x) = x * ev x t + (a : K)
    simp [ih, eval_natCast]

private theorem deg {K : Type*} [Field K] (l : List ℕ) :
    (ev (X : K[X]) l).natDegree = l.length := by
  induction l with
  | nil => simp [ev]
  | cons a t
    ih =>
    have nz : ev (X : K[X]) t ≠ 0 := by
      cases t with
      | nil => simp [ev]
      | cons b s => intro h; rw [h, natDegree_zero] at ih; simp at ih
    change (X * ev (X : K[X]) t + (a : K[X])).natDegree = t.length + 1
    rw [natDegree_add_eq_left_of_natDegree_lt _, natDegree_X_mul nz, ih];
    rw [natDegree_X_mul nz, ih]; simp

private theorem noRootIrr {K : Type*} [Field K] (l : List ℕ) (lo : 0 < l.length)
    (hi : l.length ≤ 3) (h : l.length = 1 ∨ ∀ x : K, ev x l ≠ 0) :
    Irreducible (ev (X : K[X]) l) := by
  have d := deg (K := K) l;
  have nz : ev (X : K[X]) l ≠ 0 := by intro e; rw [e, natDegree_zero] at d; omega
  by_cases one : l.length = 1
  · apply irreducible_of_degree_eq_one; rw [degree_eq_natDegree nz, d, one]; rfl
  · rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]; intro a hroot
    have z := (mem_roots nz).mp hroot; change (ev (X : K[X]) l).eval a = 0 at z;
    rw [evX] at z; exact (h.resolve_left one a) z

private theorem tests :
    ∀ i : Fin 20,
      let p := ps i;
      letI : Fact p.Prime := ⟨pp i⟩;
      (∀ l ∈ factors i,
          0 < l.length ∧ l.length ≤ 3 ∧ (l.length = 1 ∨ ∀ x : ZMod p, ev x l ≠ 0)) ∧
        ((factors i).Pairwise (fun l r ↦ ∃ x : ZMod p, ev x l ≠ ev x r) ↔ p ≠ 3 ∧ p ≠ 5) :=
  by intro i; fin_cases i <;> dsimp [ps] <;> decide +kernel

private theorem distinct (i : Fin 20) :
    letI : Fact (ps i).Prime := ⟨pp i⟩;
    ((factors i).map (ev (X : (ZMod (ps i))[X]))).Nodup ↔ ps i ≠ 3 ∧ ps i ≠ 5 := by
  let good : Fact (ps i).Prime := ⟨pp i⟩; constructor
  · by_cases h : ps i = 3 ∨ ps i = 5
    · have id : i = 0 ∨ i = 1 :=
        (by decide +kernel : ∀ j : Fin 20, ps j = 3 ∨ ps j = 5 → j = 0 ∨ j = 1) i h
      rcases id with rfl | rfl <;> simp [factors, ps]
    · tauto
  · intro e; change List.Pairwise (· ≠ ·) _; rw [List.pairwise_map];
    apply ((tests i).2.mpr e).imp; intro l r h p; obtain ⟨a, ne⟩ := h; apply ne;
    simpa only [evX] using congrArg (fun f : (ZMod (ps i))[X] ↦ f.eval a) p

private theorem mon {K : Type*} [Field K] (l : List ℕ) : (ev (X : K[X]) l).Monic := by
  induction l with
  | nil => exact monic_one
  | cons a l h =>
    change (X * ev (X : K[X]) l + (a : K[X])).Monic; apply (monic_X.mul h).add_of_left
    apply lt_of_le_of_lt (degree_natCast_le a);
    rw [degree_eq_natDegree (mul_ne_zero X_ne_zero h.ne_zero), natDegree_X_mul h.ne_zero];
    exact_mod_cast Nat.zero_lt_succ _

private def degrees (i : Fin 20) :=
  1 :: (factors i).map List.length

private def groups : Fin 4 → List ℕ :=
  ![[7, 13, 23, 47, 67, 73], [11, 19, 61, 71], [17, 43], [29, 31, 37, 41, 53, 59]]

private def shapes : Fin 4 → List ℕ :=
  ![[1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 1, 3], [1, 1, 1, 2, 3], [1, 1, 1, 1, 1, 1, 2]]

private theorem classes :
    ∀ i : Fin 20, ∀ j : Fin 4, ps i ∈ groups j ↔ ps i ≠ 3 ∧ ps i ≠ 5 ∧ degrees i = shapes j :=
  by decide +kernel

private def cycles (l : List ℕ) (base : ℕ) : List ℕ :=
  match l with
  | [] => []
  | d :: ds => ((List.range' base d).rotateLeft 1) ++ cycles ds (base + d)

private def count (ds : List ℕ) :=
  let pm := cycles ds 0
  (List.range 128).countP fun s ↦
    ((List.range 8).countP (fun i ↦ s.testBit i)) % 2 == 0 &&
      ((List.range 8).all (fun i ↦ s.testBit i == s.testBit (pm[i]?.getD 0)) ||
        (List.range 8).all (fun i ↦ s.testBit i != s.testBit (pm[i]?.getD 0)))

private theorem cell :
    ∀ j : Fin 4,
      (List.range' 1 3).map (fun k ↦ ((shapes j).filter (fun d ↦ d ∣ k)).sum) =
          ![[4, 8, 4], [5, 5, 8], [3, 5, 6], [6, 8, 6]] j ∧
        count (shapes j) = ![16, 16, 8, 32] j :=
  by decide +kernel

private theorem localFactor (i : Fin 20) :
    letI : Fact (ps i).Prime := ⟨pp i⟩;
    ∃ L : List ((ZMod (ps i))[X]),
      H X = -4 * L.prod ∧
        (∀ f ∈ L, f.Monic ∧ Irreducible f) ∧
          (L.Nodup ↔ ps i ≠ 3 ∧ ps i ≠ 5) ∧ 1 :: L.map natDegree = degrees i := by
  let pr : Fact (ps i).Prime := ⟨pp i⟩; let K := ZMod (ps i)
  have hz : (ps i : K[X]) = 0 := CharP.cast_eq_zero K[X] (ps i)
  refine ⟨(factors i).map (ev (X : K[X])), loc i hz _, ?_, distinct i, ?_⟩
  · intro f h; obtain ⟨l, mem, rfl⟩ := List.mem_map.mp h;
    obtain ⟨a, b, c⟩ := (tests i).1 l mem; exact ⟨mon l, noRootIrr l a b c⟩
  · simp [degrees, List.map_map, Function.comp_def, deg]

/-- **Branch Frobenius types of the seven-torsion model at one and three**

For $y^2+(9x^3-18x^2+8x-1)y+x^7=0$, the branch polynomial is
$H=-(x-1)(4x-1)(x^2-3x+1)(x^3-16x^2+8x-1)$. Among odd primes through 73,
only 3 and 5 give a repeated factor. The monic irreducible degrees, with 1 for infinity,
are $(1,1,1,1,2,2)$ at $7,13,23,47,67,73$; $(1,1,1,1,1,3)$ at $11,19,61,71$;
$(1,1,1,2,3)$ at $17,43$; and $(1,1,1,1,1,1,2)$ at $29,31,37,41,53,59$.
For a permutation with those cycle lengths, the fixed point counts of its first three
powers are $(4,8,4),(5,5,8),(3,5,6),(6,8,6)$. The numbers of fixed even subsets modulo
complement are $16,16,8,32$, respectively: take the representative omitting point seven,
and allow the permutation to preserve or complement the subset. The interpretation uses
the finite-field correspondence between factor degrees and Frobenius cycles; identifying
these subset classes with Jacobian two-torsion requires the branch-subset description.

Source: Tim Dokchitser, Rob de Jeu and Don Zagier, [Numerical verification of Beilinson’s conjecture for K₂ of hyperelliptic curves](https://arxiv.org/pdf/math/0405040#page=29),
Example 10.6, pp. 29–30, at $(a,b)=(1,3)$. -/
public theorem branch_frobenius_types_of_the_seven_torsion_model_at_one_three :
    let ps : Fin 20 → ℕ :=
      ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    let pr : ∀ i : Fin 20, (ps i).Prime := by decide +kernel
    let groups : Fin 4 → List ℕ :=
      ![[7, 13, 23, 47, 67, 73], [11, 19, 61, 71], [17, 43], [29, 31, 37, 41, 53, 59]]
    let shapes : Fin 4 → List ℕ :=
      ![[1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 1, 3], [1, 1, 1, 2, 3], [1, 1, 1, 1, 1, 1, 2]]
    (∀ p ∈ Finset.Icc 3 73, p.Prime ↔ ∃ i : Fin 20, p = ps i) ∧
      (∀ x : ℚ,
          (9 * x ^ 3 - 18 * x ^ 2 + 8 * x - 1) ^ 2 - 4 * x ^ 7 =
            -(x - 1) * (4 * x - 1) * (x ^ 2 - 3 * x + 1) * (x ^ 3 - 16 * x ^ 2 + 8 * x - 1)) ∧
        (∀ i : Fin 20,
            letI : Fact (ps i).Prime := ⟨pr i⟩;
            let t : (ZMod (ps i))[X] := X;
            ∃ L : List ((ZMod (ps i))[X]),
              ((9 * t ^ 3 - 18 * t ^ 2 + 8 * t - 1) ^ 2 - 4 * t ^ 7) = -4 * L.prod ∧
                (∀ f ∈ L, f.Monic ∧ Irreducible f) ∧
                  (L.Nodup ↔ ps i ≠ 3 ∧ ps i ≠ 5) ∧
                    ∀ j,
                      ps i ∈ groups j ↔
                        ps i ≠ 3 ∧ ps i ≠ 5 ∧ 1 :: L.map natDegree = shapes j) ∧
          (∀ j : Fin 4,
            (List.range' 1 3).map (fun k ↦ ((shapes j).filter (fun d ↦ d ∣ k)).sum) =
                ![[4, 8, 4], [5, 5, 8], [3, 5, 6], [6, 8, 6]] j ∧
              (List.range 128).countP
                  (fun s ↦
                    let pm : List ℕ :=
                      ![[0, 1, 2, 3, 5, 4, 7, 6], [0, 1, 2, 3, 4, 6, 7, 5],
                          [0, 1, 2, 4, 3, 6, 7, 5], [0, 1, 2, 3, 4, 5, 7, 6]]
                        j
                    ((List.range 8).countP (fun i ↦ s.testBit i)) % 2 == 0 &&
                      ((List.range 8).all
                          (fun i ↦ s.testBit i == s.testBit (pm[i]?.getD 0)) ||
                        (List.range 8).all
                          (fun i ↦ s.testBit i != s.testBit (pm[i]?.getD 0)))) =
                ![16, 16, 8, 32] j) := by
  intro P hp G S; refine ⟨?_, splitH, ?_, ?_⟩
  · decide +kernel
  · intro i; obtain ⟨L, h, irr, nd, sh⟩ := localFactor i; refine ⟨L, h, irr, nd, ?_⟩; intro j;
    exact
      (classes i j).trans
        (and_congr Iff.rfl
          (and_congr Iff.rfl (congrArg (fun w ↦ w = shapes j) sh.symm).to_iff))
  · decide +kernel

end MetaMathlibExt
