/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBall
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Toeplitz generators and the finite Gilbert–Varshamov criterion

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2)–(3), pp. 88–89; the exercise asks for single-message uniformity and a
high-probability Toeplitz GV consequence; here exact seed fibres yield a finite bad-seed bound
and a sufficient full-rank distance criterion. -/

namespace Cslib.CodingTheory.ToeplitzEnsemble

open Matrix Finset Module
open scoped Matrix

variable {F : Type*} [Field F] {k n : ℕ}

private def index (i : Fin k) (j : Fin n) : Fin (k + n - 1) :=
  ⟨i.rev.val + j.val, by have := i.rev.isLt; have := j.isLt; omega⟩

/-- **Toeplitz generator from its diagonal seed.** For any entry type $F$, given natural row and
column counts $k,n$, index the seed by $\max(0,k+n-1)$ positions. With zero-based indexing,
entry $(i,j)$ reads position $k-1-i+j$; thus all entries on a diagonal read the same symbol.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2), pp. 88–89; a Toeplitz matrix is constant on diagonals, with one
independent uniform draw per diagonal; here a zero-based k×n array reads seed position k−1−i+j;
the indexing construction needs no field operations. -/
@[expose] public def generator (a : Fin (k + n - 1) → F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j ↦ a ⟨i.rev.val + j.val, by have := i.rev.isLt; have := j.isLt; omega⟩

private lemma index_surjective (hk : 0 < k) (hn : 0 < n) :
    Function.Surjective (fun p : Fin k × Fin n ↦ index p.1 p.2) := by
  intro s
  by_cases h : s.val < k
  · refine ⟨(Fin.rev ⟨s.val, h⟩, ⟨0, hn⟩), Fin.ext ?_⟩
    change (Fin.rev (Fin.rev _)).val + 0 = _
    simp
  · let j : Fin n := ⟨s.val - (k - 1), by have := s.isLt; omega⟩
    refine ⟨(⟨0, hk⟩, j), Fin.ext ?_⟩
    change (⟨0, hk⟩ : Fin k).rev.val + (s.val - (k - 1)) = s.val
    rw [Fin.val_rev]; dsimp; omega

omit [Field F] in
/-- **Diagonal seeds enumerate Toeplitz matrices without repetition.** For any entry type, let $G$
have $k>0$ rows and $n>0$ columns, indexed from zero. It has exactly one diagonal seed if and
only if entries with the same column-minus-row offset agree. Thus uniform seeds give the
uniform distribution on Toeplitz matrices rather than on arbitrary matrices.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2), pp. 88–89; a Toeplitz matrix is constant on diagonals, with one
independent uniform draw per diagonal; here for k,n>0 each field-valued array with constant
diagonals corresponds to exactly one seed. -/
public theorem existsUnique_seed_iff (hk : 0 < k) (hn : 0 < n) (G : Matrix (Fin k) (Fin n) F) :
    (∃! a, generator a = G) ↔ ∀ i i' j j', i.val + j'.val = i'.val + j.val → G i j = G i' j' := by
  have same (i i' : Fin k) (j j' : Fin n) : index i j = index i' j' ↔
      i.val + j'.val = i'.val + j.val := by
    rw [Fin.ext_iff]; change i.rev.val + j.val = i'.rev.val + j'.val ↔ _
    rw [Fin.val_rev, Fin.val_rev]; have := i.isLt; have := i'.isLt; omega
  choose pos hpos using index_surjective hk hn
  constructor
  · rintro ⟨a, rfl, _⟩ i i' j j' h
    exact congrArg a ((same ..).mpr h)
  · intro h
    let a (s) := G (pos s).1 (pos s).2
    refine ⟨a, Matrix.ext (fun i j ↦ h _ _ _ _ ((same ..).mp (hpos _))), ?_⟩
    intro b hb
    funext s
    calc b s = b (index (pos s).1 (pos s).2) := congrArg b (hpos s).symm
      _ = a s := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M (pos s).1 (pos s).2) hb

private def shifts (m : Fin k → F) : Matrix (Fin n) (Fin (k + n - 1)) F :=
  Matrix.of fun j s ↦ ∑ i, if s = index i j then m i else 0

private lemma shifts_apply (m : Fin k → F) (a : Fin (k + n - 1) → F) :
    shifts m *ᵥ a = m ᵥ* generator a := by
  funext j
  change (∑ s, (∑ i, if s = index i j then m i else 0) * a s) = ∑ i, m i * a (index i j)
  simp only [sum_mul, ite_mul, zero_mul, sum_comm (s := univ) (t := (univ : Finset (Fin k))),
    sum_ite_eq', mem_univ, ite_true]

private lemma surj_shifts {m : Fin k → F} (hm : m ≠ 0) :
    Function.Surjective (shifts (n := n) m).mulVec := by
  classical
  let supp := univ.filter fun i ↦ m i ≠ 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hs : supp.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let p := supp.min' hs
  have hp : m p ≠ 0 := (mem_filter.mp (supp.min'_mem hs)).2
  let B := (shifts m).submatrix id (index p : Fin n → _)
  have diag (j : Fin n) : B j j = m p := by
    change (∑ i, if index p j = index i j then m i else 0) = m p
    rw [sum_eq_single p, ite_eq_left rfl]
    · intro i _ hip
      apply ite_eq_right
      intro h
      apply hip
      apply Fin.rev_injective
      apply Fin.ext
      exact (Nat.add_right_cancel (congrArg Fin.val h)).symm
    · simp
  have tri : B.IsLowerTriangular := by
    intro j l hjl
    change j < l at hjl
    change (∑ i, if index p l = index i j then m i else 0) = 0
    apply sum_eq_zero
    intro i _
    by_cases hi : m i = 0
    · simp [hi]
    · apply ite_eq_right
      intro h
      have hpi := supp.min'_le i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      have hrev : i.rev.val ≤ p.rev.val := Fin.rev_le_rev.mpr hpi
      have he : p.rev.val + l.val = i.rev.val + j.val := congrArg Fin.val h
      have hjl' : j.val < l.val := hjl
      omega
  have hdet : B.det ≠ 0 := by
    rw [det_of_isLowerTriangular B tri]
    exact prod_ne_zero_iff.mpr fun j _ ↦ diag j ▸ hp
  apply mulVec_surjective_iff_rank_eq_card.mpr
  exact le_antisymm (rank_le_card_height _) ((rank_of_det_ne_zero hdet).symm.le.trans
    ((shifts m).rank_submatrix_le id (index p)))

/-- **Exact fibers for a nonzero message.** Over a finite field of size $q$, fix $k>0$,
a length $n$, a nonzero message $m∈F^k$, and any output $y∈F^n$. Exactly $q^{\max(0,k-1)}$
diagonal seeds give $mT=y$. Under uniform independent diagonal entries the probability is
$1/q^n$ for every $y$; no independence of the matrix columns is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2), pp. 88–89; for uniform diagonals the exercise asks for Pr[mT=y]=q^(−n) at
each fixed nonzero m; here the exact number of diagonal seeds in every fibre is q^(k−1) for k>0.
-/
public theorem card_seed_fiber [Finite F] (hk : 0 < k) {m : Fin k → F} (hm : m ≠ 0)
    (y : Fin n → F) :
    Nat.card {a : Fin (k + n - 1) → F // m ᵥ* generator a = y} = Nat.card F ^ (k - 1) := by
  let L := (shifts (n := n) m).mulVecLin.toAddMonoidHom
  have hL : Function.Surjective L := surj_shifts hm
  let e : {a : Fin (k + n - 1) → F // m ᵥ* generator a = y} ≃ (L ⁻¹' ({y} : Set (Fin n → F))) :=
    Equiv.subtypeEquivRight (fun a ↦ by change _ ↔ shifts m *ᵥ a = y; rw [shifts_apply])
  rw [Nat.card_congr (e.trans (AddMonoidHom.fiberEquivKerOfSurjective hL y))]
  have h := AddSubgroup.card_ker_mul_card_of_surjective hL
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin] at h
  apply Nat.mul_right_cancel (pow_pos (Nat.card_pos (α := F)) n)
  exact h.trans (by rw [← pow_add, show k + n - 1 = (k - 1) + n by omega])

/-- **Uniform Toeplitz output.**
Let $F$ be a finite field with $q$ elements, let $k>0$ and $n$ be the matrix sizes, and fix a
nonzero $m∈F^k$. For each $y∈F^n$, the fraction of all diagonal seeds whose Toeplitz generator
sends $m$ to $y$ is $1/q^n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2), pp. 88–89; for uniform diagonals the exercise asks for Pr[mT=y]=q^(−n) at
each fixed nonzero m; here the claimed probability is proved by dividing the fibre count by the
full seed count, not by assuming independent columns. -/
public theorem uniform_output [Finite F] (hk : 0 < k) {m : Fin k → F} (hm : m ≠ 0) (y : Fin n → F) :
    (Nat.card {a : Fin (k + n - 1) → F // m ᵥ* generator a = y} : ℚ) /
      Nat.card (Fin (k + n - 1) → F) = 1 / (Nat.card F : ℚ) ^ n := by
  rw [card_seed_fiber hk hm y, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Nat.cast_pow,
    show k + n - 1 = (k - 1) + n by omega, pow_add]
  have h : (0 : ℚ) < Nat.card F := by exact_mod_cast (Nat.card_pos (α := F))
  field_simp

variable [Fintype F] [DecidableEq F]

private lemma count_hits (hk : 0 < k) {m : Fin k → F} (hm : m ≠ 0) (B : Finset (Fin n → F)) :
    (univ.filter fun a : Fin (k + n - 1) → F ↦ m ᵥ* generator a ∈ B).card =
      B.card * Fintype.card F ^ (k - 1) := by
  classical
  let s := univ.filter fun a : Fin (k + n - 1) → F ↦ m ᵥ* generator a ∈ B
  let f (a : Fin (k + n - 1) → F) := m ᵥ* (generator a : Matrix (Fin k) (Fin n) F)
  rw [card_eq_sum_card_fiberwise (s := s) (t := B) (f := f) (fun _ h ↦ (mem_filter.mp h).2)]
  apply Eq.trans _ (sum_const_nat (m := Fintype.card F ^ (k - 1)) (s := B) (by intros; rfl))
  apply sum_congr rfl
  intro y hy
  have he : s.filter (f · = y) = univ.filter (f · = y) := by
    ext a
    simp only [s, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun h ↦ (show f a ∈ B by rw [h]; exact hy)
  rw [he, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  simpa only [Nat.card_eq_fintype_card] using card_seed_fiber hk hm y

omit [Fintype F] in
/-- **Full dimension and distance from nonzero message weights.** Let $T$ be the Toeplitz
matrix of a given diagonal seed over a field with decidable equality, with $k$ rows and
$n$ columns. If every nonzero message produces a word of weight at least $d>0$, the generated
code has dimension $k$ and minimum distance at least $d$. The field need not be finite.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(3), p. 89; the exercise asks how the single-message law yields Toeplitz codes
on the GV bound; here the deterministic implication from minimum positive-message weight ≥d>0 to
dimension k and distance ≥d holds even over infinite fields. -/
public theorem parameters_of_weight (a : Fin (k + n - 1) → F) {d : ℕ} (hd : 0 < d)
    (hw : ∀ m : Fin k → F, m ≠ 0 →
      d ≤ hammingNorm (m ᵥ* (generator a : Matrix (Fin k) (Fin n) F))) :
    let C := LinearCode.ofGenerator (generator a : Matrix (Fin k) (Fin n) F)
    finrank F C = k ∧ (d : ℕ∞) ≤ C.minDist := by
  let G := (generator a : Matrix (Fin k) (Fin n) F)
  have hi : Function.Injective G.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m h
    by_contra hm
    have H := hw m hm
    change m ᵥ* G = 0 at h
    change d ≤ hammingNorm (m ᵥ* G) at H
    rw [h, hammingNorm_zero] at H
    omega
  constructor
  · rw [LinearCode.ofGenerator, LinearMap.finrank_range_of_inj hi, Module.finrank_fin_fun]
  · rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
    rintro _ ⟨m, rfl⟩ hn
    have hm : m ≠ 0 := fun h ↦ hn (h ▸ map_zero _)
    exact_mod_cast hw m hm

/-- **Finite Toeplitz Gilbert–Varshamov bound.** Fix a finite field of size $q$ with decidable
equality, $k>0$ message symbols, $n$ output symbols, and a target distance $d>0$. Write $V$
for the number of length-$n$ words of weight below $d$. Among the uniform diagonal seeds,
the fraction mapping some nonzero message to weight below $d$ is at most $(q^k-1)V/q^n$.
If $(q^k-1)V<q^n$, some Toeplitz generator has image dimension $k$ and minimum distance
at least $d$. The minimum distance and dimension are those of the actual generated subspace.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2)–(3), pp. 88–89; uniformity for one message and a high-probability GV
consequence are requested; here with V the number of words of weight <d the failure fraction is
≤(q^k−1)V/qⁿ; strict inequality below one ensures existence. -/
public theorem toeplitz_gv (k n d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    let q := Fintype.card F
    let V := ∑ i ∈ range d, n.choose i * (q - 1) ^ i
    let bad := univ.filter fun a : Fin (k + n - 1) → F ↦
      ∃ m : Fin k → F, m ≠ 0 ∧ hammingNorm (m ᵥ* (generator a : Matrix (Fin k) (Fin n) F)) < d
    let total := q ^ (k + n - 1)
    (bad.card : ℚ) / total ≤ ((q : ℚ) ^ k - 1) * V / q ^ n ∧
      ((q ^ k - 1) * V < q ^ n → ∃ a : Fin (k + n - 1) → F,
        let C := LinearCode.ofGenerator (generator a : Matrix (Fin k) (Fin n) F)
        finrank F C = k ∧ (d : ℕ∞) ≤ C.minDist) := by
  classical
  intro q V bad total
  let M := (univ : Finset (Fin k → F)).erase 0
  let B := Hamming.ball (0 : Fin n → F) (d - 1)
  have hB : B.card = V := by
    simp only [B, V, Hamming.card_ball, Fintype.card_fin, Nat.sub_add_cancel hd, q]
  let H (m : Fin k → F) := univ.filter fun a : Fin (k + n - 1) → F ↦ m ᵥ* generator a ∈ B
  have hsub : bad ⊆ M.biUnion H := by
    intro a ha
    obtain ⟨m, hm, h⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨m, mem_erase.mpr ⟨hm, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _,
      Hamming.mem_ball.mpr (by rw [hammingDist_zero_left]; omega)⟩⟩
  have hcount : bad.card ≤ (q ^ k - 1) * V * q ^ (k - 1) := calc
    bad.card ≤ ∑ m ∈ M, (H m).card := (card_le_card hsub).trans card_biUnion_le
    _ = ∑ _m ∈ M, (V * q ^ (k - 1)) := sum_congr rfl fun m hm ↦
      (count_hits hk (mem_erase.mp hm).1 B).trans (by rw [hB])
    _ = _ := by simp [M, q, Nat.mul_assoc]
  have ht : total = q ^ n * q ^ (k - 1) := by
    change q ^ (k + n - 1) = _
    rw [← pow_add, show k + n - 1 = n + (k - 1) by omega]
  have hq : 0 < q := Fintype.card_pos
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  constructor
  · rw [ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hone : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq
    have hc := (Nat.cast_le (α := ℚ)).mpr hcount
    push_cast [Nat.cast_sub hone] at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hq'.le n)]
  · intro hvol
    have hlt : bad.card < total :=
      ht ▸ hcount.trans_lt (Nat.mul_lt_mul_of_pos_right hvol (pow_pos hq _))
    have hall : (univ : Finset (Fin (k + n - 1) → F)).card = total := by simp [total, q]
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card (h := hlt.trans_eq hall.symm)
    have hw (m : Fin k → F) (hm : m ≠ 0) : d ≤ hammingNorm (m ᵥ* generator a) := by
      by_contra! h
      exact ha (mem_filter.mpr ⟨mem_univ _, m, hm, h⟩)
    exact ⟨a, parameters_of_weight a hd hw⟩

end Cslib.CodingTheory.ToeplitzEnsemble
