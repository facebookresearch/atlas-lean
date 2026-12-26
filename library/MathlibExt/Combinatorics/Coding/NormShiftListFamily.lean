/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Combinatorics.Colex
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Shifted norms as a zero-error Reed–Solomon list

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265.
-/

public section

namespace Polynomial.NormShiftList

open Finset Matrix Module

private def wt {m : ℕ} (r : ℕ) (s : Finset (Fin m)) := ∑ i ∈ s, r ^ i.val

private theorem wt_inj {m r : ℕ} (hr : 2 ≤ r) : Function.Injective (wt (m := m) r) := by
  intro s t h
  apply Finset.map_injective Fin.valEmbedding
  apply geomSum_injective hr
  simpa only [wt, sum_map, Fin.valEmbedding_apply] using h

private lemma wt_le {r m : ℕ} (s : Finset (Fin m)) : wt r s ≤ ∑ i ∈ range m, r ^ i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum_of_subset (subset_univ s)

private theorem independent_powers {E : Type*} [Field E] [Fintype E] {r m : ℕ}
    (hr : 2 ≤ r) (hc : Fintype.card E = r ^ m) :
    LinearIndependent E (fun s : Finset (Fin m) ↦ fun x : E ↦ x ^ wt r s) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h s
  let Q : E[X] := ∑ t, monomial (wt r t) (c t)
  have hQ : Q = 0 := by
    apply Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := id) Function.injective_id
    · intro x
      simpa [Q, eval_finsetSum, Pi.smul_apply, smul_eq_mul] using congrFun h x
    · rw [hc]
      exact (natDegree_sum_le_of_forall_le _ _ (fun t _ ↦
        (natDegree_monomial_le _).trans (wt_le t))).trans_lt
          (Nat.geomSum_lt hr (fun _ hi ↦ mem_range.mp hi))
  have hcoeff := congrArg (fun Q : E[X] ↦ Q.coeff (wt r s)) hQ
  simpa [Q, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, (wt_inj hr).eq_iff]
    using hcoeff

private lemma expand {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (m : ℕ)
    (x y : E) : (x + y) ^ (∑ i ∈ range m, Fintype.card F ^ i) =
      ∑ s : Finset (Fin m), x ^ wt (Fintype.card F) s * y ^ wt (Fintype.card F) sᶜ := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists F
  let : CharP F p := hp
  let : CharP E p := (Algebra.charP_iff F E p).mp hp
  obtain ⟨a,hprime,ha⟩ := FiniteField.card F p
  let : Fact p.Prime := ⟨hprime⟩
  have hd (i : Fin m) : (x+y) ^ (Fintype.card F ^ i.val) =
      x ^ (Fintype.card F ^ i.val) + y ^ (Fintype.card F ^ i.val) := by
    rw [ha, ← pow_mul]; exact add_pow_expChar_pow x y p _
  rw [← Fin.sum_univ_eq_sum_range, ← prod_pow_eq_pow_sum]
  simp_rw [hd]
  rw [Finset.prod_add, powerset_univ]
  simp only [prod_pow_eq_pow_sum, wt, compl_eq_univ_sdiff]

/-- **Rank of the shifted-norm evaluation matrix.**
For a finite field $F$ of size $r$ and an extension $E$ of size $r^m$, index rows and columns
by elements of $E$. The entry at $(x,y)$ is the norm of $x+y$, embedded back into $E$. The
matrix rank over $E$ equals $2^m$, one for each subset of the $m$ Frobenius powers.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265. The hint proposes finding $2^m$
linearly independent shifted polynomials. It does not state equality for a matrix
rank: the exact rank $2^m$ over the extension field of the full shifted-norm evaluation matrix
is proved here. -/
theorem norm_rank (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (m : ℕ) (hc : Fintype.card E = Fintype.card F ^ m) :
    let M : Matrix E E E := fun x y ↦ algebraMap F E (Algebra.norm F (x+y))
    M.rank = 2^m := by
  classical
  intro M
  let r := Fintype.card F
  let A : Matrix E (Finset (Fin m)) E := fun x s ↦ x ^ wt r s
  let B : Matrix (Finset (Fin m)) E E := fun s y ↦ y ^ wt r sᶜ
  have hi := independent_powers Fintype.one_lt_card hc
  have hB : LinearIndependent E B.row := hi.comp _ (Function.LeftInverse.injective compl_compl)
  have hA : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr hi
  have hM : M = A * B := by
    ext x y
    change algebraMap F E (Algebra.norm F (x+y)) = ∑ s : Finset (Fin m), A x s * B s y
    rw [FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc,
      ← Nat.geomSum_eq Fintype.one_lt_card]
    exact expand (F := F) m x y
  rw [hM, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hB.mulVec_surjective),
    LinearMap.finrank_range_of_inj hA, Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]

/-- **A full shifted-norm list of distinct polynomials and evaluation words.**
For finite fields $F\subseteq E$ of sizes $r$ and $r^m$, put
$k=\max\{r^m-1,0\}/\max\{r-1,0\}$. At degree at most $k$, there are $r^{2^m}$ distinct
polynomials in one family whose evaluations all lie in the embedded $F$. Their words on all of
$E$ are distinct, so they all survive the same zero-error lists of size $r$. The degree bound
is inclusive. Natural subtraction truncates at zero; here $r\ge2$ and $r^m\ge1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265. For $n=q=r^m$ and $k=(q-1)/(r-1)$,
the exercise asks for at least $r^{2^m}$ polynomials of degree at most $k$ with all values in
the subfield. The shifted-norm span and distinctness of its full evaluation words are proved
here; the bound on degree is inclusive. -/
theorem exists_norm_shift_family (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (m : ℕ) (hc : Fintype.card E = Fintype.card F ^ m) :
    let r := Fintype.card F
    let k := (r^m-1)/(r-1)
    ∃ L : Finset E[X], L.card = r ^ (2^m) ∧
      (∀ f ∈ L, f.natDegree ≤ k ∧ ∀ x, f.eval x ∈ Set.range (algebraMap F E)) ∧
      Set.InjOn (fun f : E[X] ↦ fun x : E ↦ f.eval x) (↑L : Set E[X]) := by
  classical
  intro r k
  let M : Matrix E E E := fun x y ↦ algebraMap F E (Algebra.norm F (x+y))
  have h := norm_rank F E m hc
  change M.rank = 2 ^ m at h
  rw [← Matrix.finrank_span_range_col] at h
  obtain ⟨B,hB,hcard,_,hlin⟩ := Submodule.exists_finset_span_eq_linearIndepOn E (Set.range M.col)
  rw [h] at hcard
  choose shift hshift using (fun t : B ↦ hB t.property)
  let g (t : B) : E[X] := (X + C (shift t))^k
  let W (a : B → F) : E[X] := ∑ t, C (algebraMap F E (a t)) * g t
  have eval_g (t : B) (x : E) : (g t).eval x = t.val x := by
    have ht := congrFun (hshift t) x
    change algebraMap F E (Algebra.norm F (x + shift t)) = t.val x at ht
    rw [FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      hc] at ht
    simpa [g, k, r] using ht
  have eval_W (a : B → F) (x : E) : (W a).eval x =
      ∑ t, algebraMap F E (a t) * t.val x := by simp [W, eval_finsetSum, eval_g]
  have heval : Function.Injective (fun a : B → F ↦ fun x ↦ (W a).eval x) := by
    intro a b hab
    funext t
    apply (algebraMap F E).injective
    apply congrFun (f := fun t ↦ algebraMap F E (a t)) (g := fun t ↦ algebraMap F E (b t)) _ t
    apply hlin.fintypeLinearCombination_injective
    ext x
    simpa [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Algebra.smul_def, eval_W]
      using congrFun hab x
  have hW : Function.Injective W := fun _ _ hab ↦
    heval (congrArg (fun f : E[X] ↦ fun x ↦ f.eval x) hab)
  refine ⟨univ.image W, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hW, hcard, r]
  · intro f hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    refine ⟨natDegree_sum_le_of_forall_le _ _ (fun t _ ↦ (natDegree_C_mul_le _ _).trans ?_), ?_⟩
    · simp [g, natDegree_pow]
    · intro x
      refine ⟨∑ t, a t * Algebra.norm F (x+shift t), ?_⟩
      simp only [map_sum, map_mul, eval_W]
      exact sum_congr rfl fun t _ ↦ congrArg _ (congrFun (hshift t) x)
  · rintro _ ha _ hb hab
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact congrArg W (heval hab)

/-- **Zero-error words at a single choice of symbol lists.**
Let $F\subseteq E$ be finite fields with $|F|=r$ and $|E|=r^m$. At every evaluation point use
the same list, the embedded base field. It has size $r$ and admits a set of $r^{2^m}$ distinct
words from full-field evaluation, with degrees bounded above by
$k=\max\{r^m-1,0\}/\max\{r-1,0\}$. The natural subtractions are exact since $r\ge2$ and
$r^m\ge1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265. The exercise asks for a
polynomial-count lower bound at zero error with the same subfield list at every point. Here a
family of $r^{2^m}$ distinct full evaluation words is exhibited; this is not an upper bound on
the entire list. -/
theorem exists_zero_error_words (F E : Type*) [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (m : ℕ) (hc : Fintype.card E = Fintype.card F ^ m) :
    let r := Fintype.card F
    let k := (r ^ m - 1) / (r - 1)
    ∃ (A : Finset E) (C : Finset (E → E)), (↑A : Set E) = Set.range (algebraMap F E) ∧
      A.card = r ∧ C.card = r ^ (2 ^ m) ∧ ∀ w ∈ C,
      (∃ f : E[X], f.natDegree ≤ k ∧ ∀ x, w x = f.eval x) ∧ ∀ x, w x ∈ A := by
  classical
  intro r k
  obtain ⟨L, hcard, hL, hinj⟩ := exists_norm_shift_family F E m hc
  refine ⟨univ.image (algebraMap F E), L.image (fun f x ↦ f.eval x), by simp,
    by simp [card_image_of_injective _ (algebraMap F E).injective, r], ?_, ?_⟩
  · exact (card_image_of_injOn hinj).trans hcard
  · intro w hw
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hw
    refine ⟨⟨f, (hL f hf).1, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
    obtain ⟨b, hb⟩ := (hL f hf).2 x
    exact mem_image.mpr ⟨b, mem_univ _, hb⟩

/-- **List size at the threshold.** For integers $r\ge2$ and $m>0$, put $n=r^m$ and use the
inclusive degree limit $k=\max\{n-1,0\}/\max\{r-1,0\}$. Then $k>0$ and $\lceil n/k\rceil=r$. When
$r$ is a prime power, this is the size of the constant subfield list in the construction over
$\mathbb F_{r^m}$. Both natural subtractions here agree with ordinary subtraction.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265. The exercise asks about the threshold
$\lceil n/k\rceil$ in its finite-field construction. Here $k>0$ and $\lceil r^m/k\rceil=r$ are
proved arithmetically for every integer $r\ge2$ and $m>0$, without a prime-power hypothesis. -/
theorem ceil_length_div_degree {r m : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    let k := (r ^ m - 1) / (r - 1)
    0 < k ∧ (r ^ m) ⌈/⌉ k = r := by
  intro k
  have hk : k * (r - 1) = r ^ m - 1 := by
    dsimp [k]; rw [← Nat.geomSum_eq hr, geom_sum_mul_of_one_le (by omega)]
  have hn : 1 < r^m := Nat.one_lt_pow hm.ne' hr
  have hk0 : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
  refine ⟨hk0, le_antisymm ((ceilDiv_le_iff_le_mul hk0).mpr ?_) ?_⟩
  · rw [Nat.mul_sub_one] at hk; omega
  · by_contra! h
    have hle : (r ^ m) ⌈/⌉ k ≤ r - 1 := by omega
    have := (ceilDiv_le_iff_le_mul hk0).mp hle
    omega

/-- **Superpolynomial growth of the output list.**
Fix any base size $r\ge2$ and any natural polynomial exponent $d$. Whenever $m\ge2d+2$, the
word count $r^{2^m}$ exceeds $(r^m)^d$. Thus no fixed power of the block length bounds the
output size along the extensions of a fixed finite base field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265. The exercise asks for superpolynomial
growth for fixed prime-power $r$. Here $m\ge 2d+2$ is an explicit sufficient threshold for
$(r^m)^d<r^{2^m}$, proved for every integer $r\ge2$.
-/
theorem pow_length_lt_list {r m d : ℕ} (hr : 2 ≤ r) (hm : 2 * d + 2 ≤ m) :
    (r ^ m) ^ d < r ^ (2 ^ m) := by
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right hr
  have h := Nat.choose_le_two_pow m 2
  rw [Nat.choose_two_right] at h
  have hs : m - 1 ≥ 2*d+1 := by omega
  have hp := Nat.mul_le_mul_left m hs
  have hm0 : 2 ≤ m := by omega
  have : 2 * (m*d+1) ≤ m * (m-1) := by nlinarith only [hp, hm0]
  omega

/-- **A superpolynomial obstruction on actual extension fields.**
Fix a finite field $F$ of prime characteristic $p$ and size $r$. For every exponent $d$ and
every $m\ge2d+2$, use all $n=r^m$ elements of the degree-$m$ extension as evaluation points.
With $k=\max\{n-1,0\}/\max\{r-1,0\}$, there is a constant coordinate list of size $\lceil
n/k\rceil$ and more than $n^d$ distinct words coming from degree-at-most-$k$ polynomials, all
satisfying every coordinate list. The subtractions in $k$ truncate at zero but are exact in
this range.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.7, p. 265. The exercise asks for a zero-error
output-size obstruction at $\ell=\lceil n/k\rceil$ with degree at most $k$. Here each fixed
finite base field and $m\ge2d+2$ give more than $n^d$ distinct full evaluation words; this
counts explicit outputs, not the running time of other output representations. -/
theorem extension_obstruction (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (d m : ℕ) (hm : 2 * d + 2 ≤ m) :
    let E := FiniteField.Extension F p m
    let n := Nat.card E
    let k := (n - 1) / (Fintype.card F - 1)
    ∃ (A : Finset E) (C : Finset (E → E)), A.card = n ⌈/⌉ k ∧ n ^ d < C.card ∧
      ∀ w ∈ C, (∃ f : E[X], f.natDegree ≤ k ∧ ∀ x, w x = f.eval x) ∧ ∀ x, w x ∈ A := by
  classical
  let : NeZero m := ⟨by omega⟩
  intro E n k
  let : Fintype E := Fintype.ofFinite E
  have hn : n = Fintype.card F ^ m := by
    simpa only [Nat.card_eq_fintype_card (α := F)] using FiniteField.natCard_extension F p m
  have hc : Fintype.card E = Fintype.card F ^ m := (Fintype.card_eq_nat_card).trans hn
  obtain ⟨A, C, _, ha, hC, hw⟩ := exists_zero_error_words F E m hc
  have hr : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨A, C, ?_, ?_, ?_⟩
  · dsimp only [k]; rw [hn, ha]; exact (ceil_length_div_degree hr (by omega : 0 < m)).2.symm
  · rw [hC, hn]; exact pow_length_lt_list hr hm
  · simpa only [k, hn] using hw

end Polynomial.NormShiftList
