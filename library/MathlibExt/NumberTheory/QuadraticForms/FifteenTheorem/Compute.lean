/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Basic

/-!
# The fifteen theorem: a small computational kernel

Structural, kernel-reducible versions of the operations the escalation certificate needs, with
lemmas linking each to its mathematical counterpart. Matrices are functions `ℕ → ℕ → ℤ` (the
entries of `ofList k L` are `entL L`), and `finMat k G` restricts such a function to
`Fin k × Fin k`.

* `sumR`, `allR`: sums and conjunctions over `i < k`, along `List.range k`;
* `qfR`, `bilR`: the quadratic and bilinear forms (`qfR_eq`, `bilR_eq`), and `qfList`, the
  form of `ofList k L` at a list of entries (`evalQ_ofList_getD`);
* `detR`: the determinant by expansion along the first row (`detR_eq_det`);
* `eqR`: entrywise equality of `k × k` matrices (`finMat_eq_of_eqR`);
* `box`: the integer vectors with `-l i ≤ a i ≤ u i` (`ofFn_mem_box`);
* `walk`, `flipOK`, `checkEsc`: the Boolean checker of one escalation step (`walk_sound`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open Matrix

/-! ### Sums, conjunctions, forms -/

/-- `∑ i < k, f i`, computed along `List.range k`. -/
def sumR (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range k).map f).sum

theorem sumR_succ (k : ℕ) (f : ℕ → ℤ) : sumR (k + 1) f = sumR k f + f k := by
  simp [sumR, List.range_succ]

theorem sumR_eq_sum (k : ℕ) (f : ℕ → ℤ) : sumR k f = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp [sumR]
  | succ k ih => rw [sumR_succ, ih, Fin.sum_univ_castSucc]; simp

/-- `f i = true` for every `i < k`, computed along `List.range k`. -/
def allR (k : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range k).all f

theorem allR_eq_true {k : ℕ} {f : ℕ → Bool} : allR k f = true ↔ ∀ i < k, f i = true := by
  simp [allR]

/-- The entry `(i, j)` of the matrix with rows `L`, as in `ofList`. -/
def entL (L : List (List ℤ)) (i j : ℕ) : ℤ :=
  (L.getD i []).getD j 0

/-- The restriction of `G : ℕ → ℕ → ℤ` to a `k × k` matrix. -/
def finMat (k : ℕ) (G : ℕ → ℕ → ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => G i j

theorem ofList_eq_finMat (k : ℕ) (L : List (List ℤ)) : ofList k L = finMat k (entL L) := rfl

/-- The bilinear form of a `k × k` matrix given as a function of indices, as `x ⬝ᵥ (G *ᵥ y)`: the
inner sums depend on `y` only, which keeps repeated evaluations cheap in the kernel. -/
def bilR (k : ℕ) (G : ℕ → ℕ → ℤ) (x y : ℕ → ℤ) : ℤ :=
  sumR k fun i => x i * sumR k fun j => G i j * y j

/-- The quadratic form of a `k × k` matrix given as a function of indices. -/
def qfR (k : ℕ) (G : ℕ → ℕ → ℤ) (x : ℕ → ℤ) : ℤ :=
  bilR k G x x

theorem bilR_eq (k : ℕ) (G : ℕ → ℕ → ℤ) (x y : ℕ → ℤ) :
    bilR k G x y = bil (finMat k G) (fun i => x i) (fun i => y i) := by
  simp only [bilR, bil_apply, sumR_eq_sum, finMat, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qfR_eq (k : ℕ) (G : ℕ → ℕ → ℤ) (x : ℕ → ℤ) :
    qfR k G x = evalQ (finMat k G) (fun i => x i) := by
  rw [evalQ_eq_bil, qfR, bilR_eq]

/-- The value of the form of `ofList k L` at the vector with entries `v` (missing entries are
`0`), computed by `qfR`. -/
def qfList (k : ℕ) (L : List (List ℤ)) (v : List ℤ) : ℤ :=
  qfR k (entL L) fun i => v.getD i 0

theorem evalQ_ofList_getD (k : ℕ) (L : List (List ℤ)) (v : List ℤ) :
    evalQ (ofList k L) (fun i => v.getD i 0) = qfList k L v := by
  change evalQ (finMat k (entL L)) (fun i => v.getD i 0) = qfR k (entL L) fun i => v.getD i 0
  exact (qfR_eq k (entL L) fun i => v.getD i 0).symm

/-- Entrywise equality of two `k × k` matrices given as functions of indices. -/
def eqR (k : ℕ) (G H : ℕ → ℕ → ℤ) : Bool :=
  allR k fun i => allR k fun j => G i j == H i j

theorem finMat_eq_of_eqR {k : ℕ} {G H : ℕ → ℕ → ℤ} (h : eqR k G H = true) :
    finMat k G = finMat k H := by
  ext i j
  simp only [eqR, allR_eq_true, beq_iff_eq] at h
  exact h i i.2 j j.2

/-! ### Determinants -/

/-- The determinant of the `m × m` matrix `M`, by expansion along the first row. -/
def detR : ℕ → (ℕ → ℕ → ℤ) → ℤ
  | 0, _ => 1
  | m + 1, M => sumR (m + 1) fun j =>
      (if j % 2 = 0 then 1 else -1) * M 0 j *
        detR m fun r c => M (r + 1) (if c < j then c else c + 1)

theorem detR_eq_det (m : ℕ) (M : ℕ → ℕ → ℤ) : detR m M = (finMat m M).det := by
  induction m generalizing M with
  | zero => simp [detR]
  | succ m ih =>
    rw [detR, sumR_eq_sum, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]
    congr 1
    · congr 1
      split_ifs with hj
      · rw [(Nat.even_iff.mpr hj).neg_one_pow]
      · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]
    · congr 1
      ext r c
      simp only [finMat, of_apply, submatrix_apply, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> rfl

/-! ### Boxes of integer vectors -/

/-- The integers `x` with `-l ≤ x ≤ u`, in increasing order. -/
def rangeZ (l u : ℕ) : List ℤ :=
  (List.range (l + u + 1)).map fun i : ℕ => (i : ℤ) - l

theorem mem_rangeZ {x : ℤ} {l u : ℕ} (h₁ : -(l : ℤ) ≤ x) (h₂ : x ≤ u) : x ∈ rangeZ l u := by
  simp only [rangeZ, List.mem_map, List.mem_range]
  refine ⟨(x + l).toNat, ?_, ?_⟩ <;> omega

/-- The integer vectors `a` with `-ls i ≤ a i ≤ us i`, in lexicographic order. -/
def box : List ℕ → List ℕ → List (List ℤ)
  | l :: ls, u :: us => (rangeZ l u).flatMap fun x => (box ls us).map (x :: ·)
  | _, _ => [[]]

theorem mem_box : ∀ (a : List ℤ) (ls us : List ℕ), a.length = ls.length →
    ls.length = us.length →
    (∀ i < a.length, -(ls.getD i 0 : ℤ) ≤ a.getD i 0 ∧ a.getD i 0 ≤ us.getD i 0) →
    a ∈ box ls us
  | [], [], [], _, _, _ => by simp [box]
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | x :: a, l :: ls, u :: us, h₁, h₂, hb => by
    simp only [box, List.mem_flatMap, List.mem_map]
    have h0 := hb 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    refine ⟨x, mem_rangeZ h0.1 h0.2, a,
      mem_box a ls us (by simpa using h₁) (by simpa using h₂) fun i hi => ?_, rfl⟩
    simpa using hb (i + 1) (by simpa using hi)

theorem ofFn_mem_box {k : ℕ} {a : Fin k → ℤ} {ls us : List ℕ} (hl : ls.length = k)
    (hu : us.length = k) (h : ∀ i : Fin k, -(ls.getD i 0 : ℤ) ≤ a i ∧ a i ≤ us.getD i 0) :
    List.ofFn a ∈ box ls us := by
  refine mem_box _ _ _ (by simp [hl]) (by rw [hl, hu]) fun i hi => ?_
  simp only [List.length_ofFn] at hi
  simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩

/-! ### The escalation checker -/

/-- The Gram matrix `[[C, a], [aᵀ, t]]` of `k` vectors with Gram matrix `C` and one more vector
of norm `t` whose inner products with them are `a`. -/
def extG (k : ℕ) (C : ℕ → ℕ → ℤ) (a : ℕ → ℤ) (t : ℤ) (i j : ℕ) : ℤ :=
  if i < k then (if j < k then C i j else a i) else (if j < k then a j else t)

/-- The entry `(i, j)` of the adjugate of the `k × k` matrix `C`. -/
def adjR (k : ℕ) (C : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (if (i + j) % 2 = 0 then 1 else -1) *
    detR (k - 1) fun r c => C (if r < j then r else r + 1) (if c < i then c else c + 1)

/-- The vector `(-adj C * a, det C)`, the last column of the adjugate of `[[C, a], [aᵀ, t]]`.
Its value under that matrix is `det C * det [[C, a], [aᵀ, t]]`, negative when the leading block
`C` is positive definite and the whole matrix has negative determinant. The checker only uses
that it is some integer vector. -/
def witR (k : ℕ) (C : ℕ → ℕ → ℤ) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i < k then -(sumR k fun j => adjR k C i j * a j) else detR k C

/-- Entry `(p, q)` of the `m × m` integer matrix encoded by `c`: hexadecimal digit `p * m + q`,
minus `8`. Row `p` is the coefficient vector of the `p`-th new vector. -/
def decodeCols (m c p q : ℕ) : ℤ :=
  ((c / 16 ^ (p * m + q) % 16 : ℕ) : ℤ) - 8

/-- The index of the target escalator encoded by `c`: the digits above the matrix. -/
def decodeIdx (m c : ℕ) : ℕ :=
  c / 16 ^ (m * m)

/-- The certificate entry `c` sends the Gram matrix `G` to the escalator `decodeIdx m c` of
`next`: `U * G * Uᵀ` is that escalator, for `U` the matrix encoded by `c`. -/
def stepOK (m : ℕ) (G : ℕ → ℕ → ℤ) (next : List (List (List ℤ))) (c : ℕ) : Bool :=
  decide (decodeIdx m c < next.length) &&
    eqR m (fun p q => bilR m G (decodeCols m c p) (decodeCols m c q))
      (entL (next.getD (decodeIdx m c) []))

/-- Walk through the candidate columns `a`: each extended Gram matrix either takes a negative
value at `witR`, or is settled by the next certificate entry. -/
def walk (k : ℕ) (C : ℕ → ℕ → ℤ) (t : ℤ) (next : List (List (List ℤ))) :
    List (List ℤ) → List ℕ → Bool
  | [], cs => cs.isEmpty
  | a :: as, cs =>
    if qfR (k + 1) (extG k C (fun i => a.getD i 0) t) (witR k C fun i => a.getD i 0) < 0 then
      walk k C t next as cs
    else
      match cs with
      | [] => false
      | c :: cs => stepOK (k + 1) (extG k C (fun i => a.getD i 0) t) next c && walk k C t next as cs

theorem walk_sound {k : ℕ} {C : ℕ → ℕ → ℤ} {t : ℤ} {next : List (List (List ℤ))} :
    ∀ {as : List (List ℤ)} {cs : List ℕ}, walk k C t next as cs = true → ∀ a ∈ as,
      qfR (k + 1) (extG k C (fun i => a.getD i 0) t) (witR k C fun i => a.getD i 0) < 0 ∨
        ∃ c, stepOK (k + 1) (extG k C (fun i => a.getD i 0) t) next c = true
  | [], _, _, a, ha => by simp at ha
  | b :: as, cs, h, a, ha => by
    unfold walk at h
    split_ifs at h with hneg
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl hneg
      · exact walk_sound h a ha
    · cases cs with
      | nil => simp at h
      | cons c cs =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Or.inr ⟨c, h.1⟩
        · exact walk_sound h.2 a ha

/-- Coordinate `i` may be made nonnegative by a sign change: its lower bound is `0` and row and
column `i` of `C` vanish off the diagonal, so changing the sign of the `i`-th vector keeps `C`. -/
def flipOK (k : ℕ) (C : List (List ℤ)) (lo : List ℕ) (i : ℕ) : Bool :=
  (lo.getD i 0 == 0) && allR k fun j => (j == i) || ((entL C i j == 0) && (entL C j i == 0))

/-- The Boolean certificate of one escalation step from the `k`-dimensional escalator `C` with
truant `t`: `t` is between `1` and `15`; the upper bounds `up` bound every column entry allowed
by Cauchy–Schwarz (`C i i * t < (up i + 1) ^ 2`); each lower bound is the upper bound, or `0`
where `flipOK` allows a sign change; and `walk` succeeds on the box. -/
def checkEsc (k : ℕ) (C : List (List ℤ)) (t : ℤ) (lo up : List ℕ) (cert : List ℕ)
    (next : List (List (List ℤ))) : Bool :=
  (lo.length == k) && (up.length == k) && decide (1 ≤ t) && decide (t ≤ 15) &&
    allR k (fun i => decide (entL C i i * t < ((up.getD i 0 : ℤ) + 1) ^ 2) &&
      ((lo.getD i 0 == up.getD i 0) || flipOK k C lo i)) &&
    walk k (entL C) t next (box lo up) cert

end MathlibExt.NumberTheory.FifteenTheorem
