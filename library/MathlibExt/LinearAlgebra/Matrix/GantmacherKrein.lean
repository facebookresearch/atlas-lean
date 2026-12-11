/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import MathlibExt.LinearAlgebra.Matrix.PositiveMinors
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Gantmacher–Krein oscillation criterion

Signed Schur complements preserve total nonnegativity. They certify minors whose paired
row and column indices occupy disjoint intervals. Moving ordered indices by disjoint
adjacent steps then constructs positive summands in iterated Cauchy–Binet expansions.
-/

public section

open MetaMathlibExt Finset Matrix
namespace Matrix
namespace Oscillation

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev side {n : ℕ} (p : Fin (n + 1)) (i : Fin n) : ℝ := if i.val < p.val then -1 else 1

private noncomputable def raw {n : ℕ} (A : Mat (n + 1)) (p q : Fin (n + 1)) : Mat n := of fun i j ↦
  A (p.succAbove i) (q.succAbove j) - A (p.succAbove i) q / A p q * A p (q.succAbove j)

private noncomputable def cut {n : ℕ} (A : Mat (n + 1)) (p q : Fin (n + 1)) : Mat n :=
  diagonal (side p) * raw A p q * diagonal (side q)

private lemma side_prod {n : ℕ} (p : Fin (n + 1)) : ∏ i, side p i = (-1 : ℝ) ^ p.val := by
  simp [side, ← Finset.prod_filter, Fin.card_filter_val_lt, Nat.min_eq_right (by omega : p.val ≤ n)]

private lemma pivot_det {n : ℕ} (A : Mat (n + 1)) (p q : Fin (n + 1)) (hp : A p q ≠ 0) :
    A.det = A p q * (cut A p q).det := by
  classical
  let c (i : Fin (n + 1)) := if i = p then 0 else -(A i q / A p q)
  let B : Mat (n + 1) := of fun i j ↦ A i j + c i * A p j
  have detB : B.det = A.det :=
    det_eq_of_forall_row_eq_smul_add_const c p (by simp [c]) (by intros; rfl)
  have eq : B.submatrix p.succAbove q.succAbove = raw A p q := by
    ext i j; simp [B, c, raw, Fin.succAbove_ne, sub_eq_add_neg]
  rw [← detB, det_succ_column B q, sum_eq_single p, eq]
  · simp only [cut, det_mul, det_diagonal, side_prod, pow_add]; simp [B, c]; ring
  · intro i _ hi; simp [B, c, hi, hp]
  · simp

private lemma insert_index {n k : ℕ} (p : Fin (n + 1)) (rows : Fin k → Fin n)
    (hr : StrictMono rows) :
    ∃ a : Fin (k + 1), StrictMono (a.insertNth p (p.succAbove ∘ rows)) ∧
      ∀ j, j.val < a.val ↔ (rows j).val < p.val := by
  let f := p.succAbove ∘ rows
  have hf := (Fin.strictMono_succAbove p).comp hr
  let s := univ.filter fun i ↦ f i < p
  let a : Fin (k + 1) := ⟨s.card, by have := s.card_le_univ; simpa [Nat.lt_succ_iff] using this⟩
  have rank (j : Fin k) : j.val < a.val ↔ f j < p :=
    Tuple.lt_card_lt_iff_apply_lt_of_monotone hf.monotone
  refine ⟨a, (Fin.strictMono_insertNth_iff ..).mpr ⟨hf, fun j h ↦ (rank j).mp h, ?_⟩, ?_⟩
  · intro j h; exact lt_of_le_of_ne (le_of_not_gt fun e ↦ (not_lt.mpr h) ((rank j).mpr e))
      (Ne.symm (Fin.succAbove_ne _ _))
  · intro j; rw [rank]; exact Fin.succAbove_lt_iff_castSucc_lt ..

private lemma cut_tn {n : ℕ} {A : Mat (n + 1)} (h : A.IsTotallyNonneg) (p q : Fin (n + 1))
    (pos : 0 < A p q) : (cut A p q).IsTotallyNonneg := by
  intro k r c hr hc
  obtain ⟨a, ha, ar⟩ := insert_index p r hr
  obtain ⟨b, hb, bc⟩ := insert_index q c hc
  let f : Fin (k + 1) → Fin (n + 1) := a.insertNth (α := fun _ ↦ Fin (n + 1)) p (p.succAbove ∘ r)
  let g : Fin (k + 1) → Fin (n + 1) := b.insertNth (α := fun _ ↦ Fin (n + 1)) q (q.succAbove ∘ c)
  let B := A.submatrix f g
  have pivot : B a b = A p q := by simp [B, f, g]
  have cert : 0 ≤ B.det := h ha hb
  have tails : cut B a b = (cut A p q).submatrix r c := by
    ext i j; simp only [cut, mul_diagonal, diagonal_mul, raw, of_apply, submatrix_apply,
      B, f, g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]
    simp only [side, ar, bc]
  rw [pivot_det B a b (pivot ▸ pos.ne'), pivot, tails] at cert
  exact nonneg_of_mul_nonneg_right cert pos

private lemma two {n : ℕ} {A : Mat n} (h : A.IsTotallyNonneg) {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) : A a d * A b c ≤ A a c * A b d := by
  have pair {i j : Fin n} (hij : i < j) : StrictMono (![i, j] : Fin 2 → Fin n) := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  have e := h (pair hab) (pair hcd)
  rw [det_fin_two] at e
  exact sub_nonneg.mp e

private lemma first_pos {n : ℕ} {A : Mat (n + 1)} (h : A.IsTotallyNonneg) (hd : A.det ≠ 0) :
    0 < A 0 0 := by
  by_contra! bad
  have a0 := le_antisymm bad (h.nonneg 0 0)
  obtain ⟨i, hi⟩ : ∃ i, A i 0 ≠ 0 := by
    by_contra! all; exact hd (det_eq_zero_of_column_eq_zero 0 all)
  obtain ⟨j, hj⟩ : ∃ j, A 0 j ≠ 0 := by
    by_contra! all; exact hd (det_eq_zero_of_row_eq_zero 0 all)
  have ip : 0 < i := Fin.pos_iff_ne_zero.mpr (fun e ↦ hi (e ▸ a0))
  have jp : 0 < j := Fin.pos_iff_ne_zero.mpr (fun e ↦ hj (e ▸ a0))
  have key := two h ip jp
  rw [a0, zero_mul] at key
  exact (not_lt_of_ge key) (mul_pos (lt_of_le_of_ne (h.nonneg ..) (Ne.symm hj))
    (lt_of_le_of_ne (h.nonneg ..) (Ne.symm hi)))

private lemma diag_pos {n : ℕ} {A : Mat n} (h : A.IsTotallyNonneg) (hd : A.det ≠ 0) (i : Fin n) :
    0 < A i i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have pos := first_pos h hd
    refine Fin.cases pos (fun j ↦ ?_) i
    have det := pivot_det A 0 0 pos.ne'
    have ns : (cut A 0 0).det ≠ 0 := fun e ↦ hd (by rw [det, e, mul_zero])
    have d := ih (cut_tn h 0 0 pos) ns j
    simp [cut, raw, side, mul_diagonal, diagonal_mul] at d
    have nn := mul_nonneg (div_nonneg (h.nonneg j.succ 0) pos.le) (h.nonneg 0 j.succ)
    linarith

private lemma cut_later {n : ℕ} (A : Mat (n + 1)) {p q : Fin (n + 1)} {i j : Fin n}
    (hp : p < i.succ) (hq : q < j.succ) :
    cut A p q i j = A i.succ j.succ - A i.succ q / A p q * A p j.succ := by
  have ep : ¬i.val < p.val := by change p.val < i.val + 1 at hp; omega
  have eq : ¬j.val < q.val := by change q.val < j.val + 1 at hq; omega
  simp [cut, raw, side, mul_diagonal, diagonal_mul, ep, eq, Fin.succAbove_of_lt_succ _ _ hp,
    Fin.succAbove_of_lt_succ _ _ hq]

-- A positive entry strictly southeast of both pivot indices survives condensation. If it
-- vanished, the relevant two-by-two inequality would contradict a positive diagonal in the cut.
private lemma later_pos {n : ℕ} {A : Mat (n + 1)} (h : A.IsTotallyNonneg) (hd : A.det ≠ 0)
    {p q : Fin (n + 1)} (hp : 0 < A p q) (i j : Fin n)
    (ip : p < i.succ) (iq : q < i.succ) (jp : p < j.succ) (jq : q < j.succ)
    (hij : 0 < A i.succ j.succ) : 0 < cut A p q i j := by
  have ht := cut_tn h p q hp
  have ns : (cut A p q).det ≠ 0 := fun e ↦ hd (by rw [pivot_det A p q hp.ne', e, mul_zero])
  by_contra! hn
  have z := le_antisymm hn (ht.nonneg i j)
  rw [cut_later A ip jq, sub_eq_zero] at z
  rcases lt_trichotomy i j with lt | rfl | gt
  · have d := diag_pos ht ns i
    rw [cut_later A ip iq] at d
    have v : 0 < A p j.succ := (h.nonneg ..).lt_of_ne' (fun e ↦ by simp [e] at z; linarith)
    have bound := two h ip (Fin.succ_lt_succ_iff.mpr lt)
    rw [z] at bound
    nlinarith only [mul_pos d v, bound]
  · exact (not_lt_of_ge hn) (diag_pos ht ns i)
  · have d := diag_pos ht ns j
    rw [cut_later A jp jq] at d
    have v : 0 < A i.succ q := (h.nonneg ..).lt_of_ne' (fun e ↦ by simp [e] at z; linarith)
    have bound := two h (Fin.succ_lt_succ_iff.mpr gt) jq
    rw [z] at bound
    field_simp [hp.ne'] at bound d
    linarith only [d, bound]

-- Ordered intervals joining the paired indices do not meet one another. In this case
-- positivity of the paired entries alone suffices for a positive minor in a nonsingular TN matrix.
private lemma separated_minor {k n : ℕ} {A : Mat n} (h : A.IsTotallyNonneg) (hd : A.det ≠ 0)
    (r c : Fin k → Fin n) (sep : ∀ i j, i < j →
      max (r i).val (c i).val < min (r j).val (c j).val)
    (ent : ∀ i, 0 < A (r i) (c i)) : 0 < (A.submatrix r c).det := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => exact (r 0).elim0
    | succ n =>
      let p := r 0; let q := c 0
      let C := cut A p q
      have hp : 0 < A p q := ent 0
      have ns : C.det ≠ 0 := fun e ↦ hd (by rw [pivot_det A p q hp.ne', e, mul_zero])
      have gap (j : Fin k) := sep 0 j.succ (Fin.succ_pos j)
      let u (j : Fin k) := (r j.succ).pred (by have := gap j; intro e; rw [e] at this; simp at this)
      let v (j : Fin k) := (c j.succ).pred (by have := gap j; intro e; rw [e] at this; simp at this)
      have ur (j) : (u j).succ = r j.succ := Fin.succ_pred ..
      have vc (j) : (v j).succ = c j.succ := Fin.succ_pred ..
      have lo (j : Fin k) : p < (u j).succ ∧ q < (u j).succ ∧ p < (v j).succ ∧ q < (v j).succ := by
        rw [ur, vc]; have := gap j; dsimp [p, q]; omega
      have tailpos : 0 < (C.submatrix u v).det := by
        apply ih (cut_tn h p q hp) ns u v
        · intro i j hij; have s := sep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
          rw [← ur, ← ur, ← vc, ← vc] at s; simp only [Fin.val_succ] at s; omega
        · intro i; obtain ⟨a, b, c, d⟩ := lo i
          exact later_pos h hd hp _ _ a b c d (by rw [ur, vc]; exact ent _)
      let B := A.submatrix r c
      have eq : cut B 0 0 = C.submatrix u v := by
        ext i j; change cut B 0 0 i j = cut A p q (u i) (v j)
        rw [cut_later B (Fin.succ_pos _) (Fin.succ_pos _), cut_later A (lo i).1 (lo j).2.2.2,
          ur, vc]; rfl
      change 0 < B.det
      rw [pivot_det B 0 0 hp.ne', eq]; exact mul_pos hp tailpos

-- A right-moving index waits for all the indices to its right, a left-moving one for
-- those to its left (one round per index). This prevents neighboring moves from touching.
private def site (k i a b t : ℕ) : ℕ :=
  if a ≤ b then min b (a + (t - (k - 1 - i))) else max b (a - (t - i))

private lemma site_le (k i a b t : ℕ) : site k i a b t ≤ max a b := by
  unfold site; split <;> omega

private lemma site_start (k i a b : ℕ) : site k i a b 0 = a := by
  unfold site; split <;> omega

private lemma site_end {n k i a b : ℕ} (hi : i < k) (ia : i ≤ a) (ib : i ≤ b)
    (an : a + k ≤ n + i) (bn : b + k ≤ n + i) : site k i a b (n - 1) = b := by
  unfold site; split <;> omega

private lemma site_step (k i a b t : ℕ) : site k i a b (t + 1) ≤ site k i a b t + 1 ∧
    site k i a b t ≤ site k i a b (t + 1) + 1 := by
  unfold site; split <;> omega

private lemma site_separated {k i j a b c d : ℕ} (ij : i < j) (jk : j < k)
    (ac : a < c) (bd : b < d) (t : ℕ) :
    max (site k i a b t) (site k i a b (t + 1)) <
      min (site k j c d t) (site k j c d (t + 1)) := by
  by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;> simp only [site, ab, cd, ↓reduceIte] <;> omega

private lemma index_lower {k n : ℕ} (r : Fin k → Fin n) (hr : StrictMono r) (i : Fin k) :
    i.val ≤ (r i).val := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (hr j.castSucc_lt_succ))

private lemma index_upper {k n : ℕ} (r : Fin k → Fin n) (hr : StrictMono r) (i : Fin k) :
    (r i).val + k ≤ n + i.val := by
  have h : StrictMono (fun j : Fin k ↦ (r j.rev).rev) :=
    fun _ _ h ↦ Fin.rev_lt_rev.mpr (hr (Fin.rev_lt_rev.mpr h))
  have up := index_lower _ h i.rev
  simp only [Fin.rev_rev, Fin.val_rev] at up
  have := (r i).isLt; have := i.isLt; omega

private lemma compound_pow {n : ℕ} (A : Mat n) (k t : ℕ) :
    compound k (A ^ t) = (compound k A) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, compound_mul, ih, pow_succ]

private lemma path_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hn : ∀ i j, 0 ≤ B i j) (s : ℕ → ι) (step : ∀ t, 0 < B (s t) (s (t + 1))) (t : ℕ) :
    0 < (B ^ t) (s 0) (s t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]; apply sum_pos'
    · intro j _; exact mul_nonneg (Matrix.pow_apply_nonneg hn ..) (hn ..)
    · exact ⟨s t, mem_univ _, mul_pos ih (step t)⟩

open Set.powersetCard in
private theorem positive_power {n : ℕ} {A : Mat n} (h : A.IsTotallyNonneg) (hd : A.det ≠ 0)
    (near : ∀ i j : Fin n, j.val = i.val + 1 → 0 < A i j ∧ 0 < A j i) :
    Matrix.HasPositiveMinors (A ^ (n - 1)) := by
  classical
  intro k r c hr hc
  let u (t : ℕ) (i : Fin k) : Fin n := ⟨site k i.val (r i).val (c i).val t,
    (site_le ..).trans_lt (max_lt (r i).isLt (c i).isLt)⟩
  have sep (t : ℕ) (i j : Fin k) (ij : i < j) :
      max (u t i).val (u (t + 1) i).val < min (u t j).val (u (t + 1) j).val :=
    site_separated ij j.isLt (hr ij) (hc ij) t
  have mono (t : ℕ) : StrictMono (u t) := fun i j hij ↦ by
    have := sep t i j hij; change (u t i).val < (u t j).val; omega
  let K (t : ℕ) := ofFinEmbEquiv (OrderEmbedding.ofStrictMono (u t) (mono t))
  have emb (t) : ⇑(ofFinEmbEquiv.symm (K t)) = u t := by simp [K]
  have edge (t) : 0 < compound k A (K t) (K (t + 1)) := by
    rw [compound_apply, emb, emb]; apply separated_minor h hd _ _ (sep t)
    intro i; have move := site_step k i.val (r i).val (c i).val t
    change (u (t + 1) i).val ≤ (u t i).val + 1 ∧ (u t i).val ≤ (u (t + 1) i).val + 1 at move
    rcases lt_trichotomy (u t i) (u (t + 1) i) with lt | eq | gt
    · exact (near _ _ (by omega)).1
    · rw [eq]; exact diag_pos h hd _
    · exact (near _ _ (by omega)).2
  have path := path_pos (compound k A)
    (fun I J ↦ h (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono) K edge (n - 1)
  have start : u 0 = r := funext fun i ↦ Fin.ext (site_start ..)
  have finish : u (n - 1) = c := funext fun i ↦ Fin.ext (site_end i.isLt
    (index_lower r hr i) (index_lower c hc i) (index_upper r hr i) (index_upper c hc i))
  rwa [← compound_pow, compound_apply, emb, emb, start, finish] at path

-- A missing first superdiagonal entry forces an entire zero block, since the diagonal
-- is positive and the two-by-two minors do not allow positive entries to cross that block.
private lemma upper_needed {n t : ℕ} {A : Mat n} (h : A.IsTotallyNonneg) (hd : A.det ≠ 0)
    (power : ∀ a b, 0 < (A ^ t) a b) {i j : Fin n} (next : j.val = i.val + 1) : 0 < A i j := by
  by_contra! bad
  have missing := le_antisymm bad (h.nonneg i j)
  have ij : i < j := by omega
  have strip (a : Fin n) (ha : a ≤ i) : A a j = 0 := by
    rcases ha.lt_or_eq with lt | rfl
    · have bound := two h lt ij; rw [missing, mul_zero] at bound
      apply le_antisymm _ (h.nonneg ..); by_contra! pos
      exact (not_lt_of_ge bound) (mul_pos pos (diag_pos h hd i))
    · exact missing
  have block (a b : Fin n) (ha : a ≤ i) (hb : j ≤ b) : A a b = 0 := by
    rcases hb.lt_or_eq with lt | rfl
    · have bound := two h (ha.trans_lt ij) lt; rw [strip a ha, zero_mul] at bound
      apply le_antisymm _ (h.nonneg ..); by_contra! pos
      exact (not_lt_of_ge bound) (mul_pos pos (diag_pos h hd j))
    · exact strip a ha
  have closed (s : ℕ) (a b : Fin n) (ha : a ≤ i) (hb : j ≤ b) : (A ^ s) a b = 0 := by
    induction s generalizing a b with
    | zero => simp [(ha.trans_lt (ij.trans_le hb)).ne]
    | succ s ih =>
      rw [pow_succ, Matrix.mul_apply]; apply sum_eq_zero; intro z _
      by_cases l : z ≤ i
      · rw [block z b l hb, mul_zero]
      · rw [ih a z ha (by omega), zero_mul]
  exact (power i j).ne' (closed t i j le_rfl le_rfl)

end Oscillation

open Oscillation in
/-- **Gantmacher–Krein oscillation criterion and positive power.**
Let $A$ be a totally nonnegative real square matrix of order $n\ge2$. It is oscillatory,
meaning some positive integer power has all minors strictly positive, if and only if $A$
is nonsingular and every first subdiagonal and superdiagonal entry is positive. Whenever
these conditions hold, $A^{n-1}$ itself has all minors strictly positive.

Source: S. Karlin and A. Pinkus, *Oscillation Properties of Generalized Characteristic
Polynomials for Totally Positive and Positive Definite Matrices*, Linear Algebra and its
Applications 8 (1974), 281–312, doi:10.1016/0024-3795(74)90056-1, Theorem 2.1(i), p. 287
(https://pinkus.net.technion.ac.il/files/2021/02//osc.pdf), attributing the criterion to
Gantmacher and Krein. Their “totally positive” allows zero minors; “strictly” excludes them.
Y. Zarai and M. Margaliot, *On the exponent of several classes of oscillatory matrices*,
Linear Algebra and its Applications 608 (2021), 363–386, doi:10.1016/j.laa.2020.09.021;
read in arXiv:1910.10709v2 (https://arxiv.org/pdf/1910.10709v2), abstract and §1, p. 2,
Proposition 1 and the paragraph after Proposition 2, for the criterion and the $n-1$ power.
They attribute the exponent bound to Gantmacher and Krein. -/
theorem gantmacher_krein_oscillation_iff {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : A.IsTotallyNonneg) :
    let oscillatory := ∃ t : ℕ, 0 < t ∧ Matrix.HasPositiveMinors (A ^ t)
    let criterion := A.det ≠ 0 ∧ ∀ i j : Fin n, j.val = i.val + 1 → 0 < A i j ∧ 0 < A j i
    (oscillatory ↔ criterion) ∧ (criterion → Matrix.HasPositiveMinors (A ^ (n - 1))) := by
  intro oscillatory criterion
  have suffices_power : criterion → Matrix.HasPositiveMinors (A ^ (n - 1)) :=
    fun cond ↦ positive_power h cond.1 cond.2
  refine ⟨⟨?_, fun cond ↦ ⟨n - 1, by omega, suffices_power cond⟩⟩, suffices_power⟩
  rintro ⟨t, ht, power⟩
  have top := power n id id strictMono_id strictMono_id
  have hd : A.det ≠ 0 := by
    intro e; simp [det_pow, e, zero_pow ht.ne'] at top
  refine ⟨hd, fun i j next ↦ ⟨upper_needed h hd power.entry_pos next, ?_⟩⟩
  refine upper_needed (A := Aᵀ) (t := t) h.transpose (by simpa using hd) ?_ next
  intro a b; rw [← transpose_pow]; exact power.entry_pos b a

end Matrix
