/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic
import MathlibExt.Combinatorics.SimpleGraph.SpectralExpanderLaplacian

/-!
# Stability in the independent-set ratio bound

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1)–(2), p. 122. The exercise asks for independence and coloring bounds from
absolute contraction. The equality conclusions, quantitative residual estimates and finite
hypotheses here are proved locally rather than credited to those questions.
-/

public section

namespace MathlibExt.Combinatorics.IndependentRigidity

open Finset Matrix SpectralExpander

variable {V : Type*} [Fintype V]

/-- **One-sided hypothesis on the normalized walk.** Every real zero-sum function on the finite
vertex type has Rayleigh numerator at least $-β$ times its squared counting norm. This is a
lower bound only; a slow positive mode need not affect $β$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122, assumes a two-sided norm bound. This weaker one-sided hypothesis is
used here for both the ratio and its stability estimate. -/
@[expose] def Lower (P : Matrix V V ℝ) (β : ℝ) : Prop :=
  ∀ x : V → ℝ, (∑ i, x i) = 0 → -(β * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x)

private lemma nn (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- **Absolute contraction supplies the one-sided bound.** For a real matrix on a finite vertex
set, any nonnegative Euclidean norm bound on centered signals bounds the negative Rayleigh
quotient by the same parameter. No reversibility is needed for this implication.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1)–(2), p. 122, uses the absolute spectral parameter. This implication connects
that hypothesis to the signed estimates here. -/
theorem lower_of_norm {P : Matrix V V ℝ} {β : ℝ} (hb : 0 ≤ β) (h : IsSpectralBound P β) :
    Lower P β := by
  intro x hx
  have cs : (x ⬝ᵥ (P *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x (P *ᵥ x)
  apply (abs_le.mp (abs_le_of_sq_le_sq _ (mul_nonneg hb (nn x)))).1
  nlinarith only [cs, mul_le_mul_of_nonneg_left (h x hx) (nn x)]

variable [DecidableEq V] {P : Matrix V V ℝ} {β : ℝ}

private lemma upper (hp : P ∈ doublyStochastic ℝ V) (y : V → ℝ) : y ⬝ᵥ (P *ᵥ y) ≤ y ⬝ᵥ y := by
  have row : (∑ i, ∑ j, P i j * (y i) ^ 2) = y ⬝ᵥ y := by
    simp only [← sum_mul, sum_row_of_mem_doublyStochastic hp, one_mul, dotProduct, sq]
  have col : (∑ i, ∑ j, P i j * (y j) ^ 2) = y ⬝ᵥ y := by
    rw [sum_comm]
    simp only [← sum_mul, sum_col_of_mem_doublyStochastic hp, one_mul, dotProduct, sq]
  have e i j : P i j * (y i - y j) ^ 2 = P i j * (y i) ^ 2 + P i j * (y j) ^ 2 -
      2 * (y i * (P i j * y j)) := by ring
  have z := sum_nonneg (s := univ) fun i _ ↦ sum_nonneg (s := univ) fun j _ ↦
    mul_nonneg (hp.1 i j) (sq_nonneg (y i - y j))
  simp only [e, sum_sub_distrib, sum_add_distrib, row, col, ← mul_sum] at z
  change 0 ≤ y ⬝ᵥ y + y ⬝ᵥ y - 2 * (y ⬝ᵥ (P *ᵥ y)) at z; linarith

/-- **Residual controlled by the signed Rayleigh slack.**
For a finite symmetric doubly stochastic matrix $P$ with decidable vertex equality, assume
$P$ has centered Rayleigh lower bound $-β$ with $β\ge0$. For every real zero-sum $x$, set
$T=P+βI$. Then $\|Tx\|^2\le(1+β)\langle x,Tx\rangle$. This holds even if the least eigenvalue
has no specified separation from the rest of the spectrum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122, asks for a cardinality bound. The shifted-operator estimate here
supplies the additional quantitative stability conclusion. -/
theorem residual (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsSymm) (hb : 0 ≤ β)
    (hl : Lower P β) (x : V → ℝ) (hx : ∑ i, x i = 0) : let T := P + β • (1 : Matrix V V ℝ)
    (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ (1 + β) * (x ⬝ᵥ (T *ᵥ x)) := by
  intro T; let y := T *ᵥ x; let k := 1 + β
  have act (v : V → ℝ) : T *ᵥ v = P *ᵥ v + β • v := by simp [T, add_mulVec, smul_mulVec]
  have psd (v : V → ℝ) (hv : ∑ i, v i = 0) : 0 ≤ v ⬝ᵥ (T *ᵥ v) := by
    rw [act, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith [hl v hv]
  have hy : ∑ i, y i = 0 := by
    simp only [y, act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_mulVec_of_mem_doublyStochastic hp, hx, mul_zero, add_zero]
  have sym : Tᵀ = T := by simp [T, hs.eq]
  have cross : x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, sym]
  -- Test positivity on kx−Tx to bound the full residual, not just its pairing with x.
  have htrial := psd (k • x - y) (by simp [sum_sub_distrib, ← mul_sum, hx, hy])
  rw [mulVec_sub, mulVec_smul] at htrial
  change 0 ≤ (k • x - y) ⬝ᵥ (k • y - T *ᵥ y) at htrial
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    cross] at htrial
  have high : y ⬝ᵥ (T *ᵥ y) ≤ k * (y ⬝ᵥ y) := by
    rw [act, dotProduct_add, dotProduct_smul, smul_eq_mul]; dsimp [k]; linarith [upper hp y]
  change y ⬝ᵥ y ≤ k * (x ⬝ᵥ y)
  apply (mul_le_mul_iff_right₀ (by dsimp [k]; linarith : 0 < k)).mp; linarith only [htrial, high]

private abbrev ind (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 else 0

private lemma hit (S : Finset V) (i : V) : (P *ᵥ ind S) i = ∑ j ∈ S, P i j := by
  simp [mulVec, dotProduct, ind, mul_ite, sum_ite_mem]

variable [Nonempty V]

/-- **Ratio bound and quantitative neighbor-proportion rigidity.**
Let $P$ be a symmetric doubly stochastic real walk on a nonempty finite set of $N$ vertices
with decidable equality. Suppose its centered Rayleigh quotients are at least $-β$, $β\ge0$.
Let $S$ have no positive internal transition, including loops. Write $s=|S|$, $a=s/N$ and
$h_i=\sum_{j\in S}P_{ij}$. Then $(1+β)s\le βN$. The squared counting norm of the residual
$h_i+β1_S(i)-(1+β)a$ is at most $(1+β)s[β-(1+β)a]$. This includes empty $S$ and $β=0$.

Sources: the first conjunct is Hoffman's ratio bound,
W. H. Haemers, *Hoffman's ratio bound* (arXiv:2102.05529, 2021), Theorem 1, with the
weighted-matrix remark in §3 (not read; unverified). Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122, asks for the independent-set upper bound from absolute contraction.
The proof here goes through the squared residual and does not assume separation between distinct
eigenvalues. -/
theorem ratio_stability (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsSymm) (hb : 0 ≤ β)
    (hl : Lower P β) (S : Finset V) (hi : ∀ i ∈ S, ∀ j ∈ S, P i j = 0) :
    let a := (S.card : ℝ) / Fintype.card V
    (1 + β) * S.card ≤ β * Fintype.card V ∧
      ∑ i, ((∑ j ∈ S, P i j) + β * (if i ∈ S then 1 else 0) - (1 + β) * a) ^ 2 ≤
        (1 + β) * S.card * (β - (1 + β) * a) := by
  intro a; let n : ℝ := Fintype.card V; let s : ℝ := S.card
  let u := ind S; let x : V → ℝ := u - a • 1; let T := P + β • (1 : Matrix V V ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have an : a * n = s := div_mul_cancel₀ _ hn.ne'
  have su : ∑ i, u i = s := by simp [u, ind, s]
  have sx : ∑ i, x i = 0 := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      sum_sub_distrib, su, sum_const, card_univ, nsmul_eq_mul]; change s - n * a = 0; linarith
  have uu : u ⬝ᵥ u = s := by
    rw [← su]; apply sum_congr rfl; intro i _; dsimp [u, ind]; split <;> norm_num
  have uz : u ⬝ᵥ (P *ᵥ u) = 0 := by
    apply sum_eq_zero; intro i _; by_cases h : i ∈ S
    · have zero : (P *ᵥ u) i = 0 := (hit S i).trans (sum_eq_zero (hi i h))
      simp [zero]
    · simp [u, ind, h]
  have px : P *ᵥ x = P *ᵥ u - a • (1 : V → ℝ) := by
    simp [x, mulVec_sub, mulVec_smul, mulVec_one_of_mem_doublyStochastic hp]
  have xx : x ⬝ᵥ x = s - a * s := by
    simp only [x, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      one_dotProduct, dotProduct_one, uu, su]
    change s - a * s - a * (∑ i, x i) = _; rw [sx]; ring
  have xp : x ⬝ᵥ (P *ᵥ x) = -a * s := by
    rw [px]
    simp only [x, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      one_dotProduct, dotProduct_one, uz, su, sum_mulVec_of_mem_doublyStochastic hp]
    change 0 - a * s - a * (∑ i, x i) = _; rw [sx]; ring
  have tx : T *ᵥ x = P *ᵥ x + β • x := by simp [T, add_mulVec, smul_mulVec]
  have form : x ⬝ᵥ (T *ᵥ x) = s * (β - (1 + β) * a) := by
    rw [tx, dotProduct_add, dotProduct_smul, smul_eq_mul, xp, xx]; ring
  have defic : 0 ≤ s * (β - (1 + β) * a) := by
    have h := hl x sx; rw [xx, xp] at h; linarith only [h]
  have slack : (1 + β) * s ≤ β * n := by
    by_cases h : s = 0
    · rw [h, mul_zero]; positivity
    have hpos : 0 < s := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)
    have ht := (mul_nonneg_iff_of_pos_left hpos).mp defic
    nlinarith only [mul_nonneg hn.le ht, congrArg ((1 + β) * ·) an]
  refine ⟨slack, ?_⟩
  have r := residual hp hs hb hl x sx; change (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ _ at r; rw [form] at r
  have val i : (T *ᵥ x) i = (∑ j ∈ S, P i j) + β * ind S i - (1 + β) * a := by
    rw [tx, px]; change (P *ᵥ ind S) i - a * 1 + β * (ind S i - a * 1) = _
    rw [hit]; ring
  simp only [dotProduct, val, ← sq] at r; exact r.trans_eq (by dsimp [s]; ring)

/-- **Equality forces an equitable two-class partition.**
For a finite nonempty symmetric stochastic walk with decidable vertex equality, one-sided
centered lower bound $-β$, $β\ge0$, let $S$ be independent including on the diagonal. If
$(1+β)|S|=βN$, then the probability of moving into $S$ is zero on $S$ and exactly $β$ at every
vertex outside it. See `equality_iff` for the eigenvector form.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122, asks only for cardinality.
W. H. Haemers, *Hoffman's ratio bound* (arXiv:2102.05529, 2021), §4, gives the regular-graph form
of this equality condition (not read; unverified). The proof here goes through the vanishing
squared residual. -/
theorem exact_neighbors (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsSymm) (hb : 0 ≤ β)
    (hl : Lower P β) (S : Finset V) (hi : ∀ i ∈ S, ∀ j ∈ S, P i j = 0)
    (sharp : (1 + β) * S.card = β * Fintype.card V) (i : V) :
    ∑ j ∈ S, P i j = if i ∈ S then 0 else β := by
  have h := (ratio_stability hp hs hb hl S hi).2
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have eq : (1 + β) * (S.card / (Fintype.card V : ℝ)) = β := by field_simp; linarith only [sharp]
  rw [eq, sub_self, mul_zero] at h
  have zero := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (le_antisymm h
    (sum_nonneg fun _ _ ↦ sq_nonneg _)) i (mem_univ _)
  split_ifs at zero ⊢ <;> nlinarith only [zero]

/-- **The equality equation for a nonempty independent set.**
Let $P$ be a symmetric doubly stochastic matrix on a nonempty finite vertex set with decidable
equality, and $-β$ a centered Rayleigh lower bound with $β\ge0$. For a nonempty independent
set $S$ of density $a$, the ratio bound is attained exactly when its centered indicator
$x=1_S-a$ solves $Px=-βx$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1), p. 122, asks for the size bound. This two-way equality test for the signed
parameter is proved here. -/
theorem equality_iff (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsSymm) (hb : 0 ≤ β)
    (hl : Lower P β) (S : Finset V) (hne : S.Nonempty) (hi : ∀ i ∈ S, ∀ j ∈ S, P i j = 0) :
    let a := (S.card : ℝ) / Fintype.card V
    let x (i : V) := (if i ∈ S then (1 : ℝ) else 0) - a
    (1 + β) * S.card = β * Fintype.card V ↔ P *ᵥ x = (-β) • x := by
  intro a x
  have hx : x = ind S - a • (1 : V → ℝ) := by funext i; simp [x, ind]
  have act (i : V) : (P *ᵥ x) i = (∑ j ∈ S, P i j) - a := by
    rw [hx, mulVec_sub, mulVec_smul, mulVec_one_of_mem_doublyStochastic hp]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, hit]
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  constructor
  · intro sharp; funext i
    have eq : (1 + β) * a = β := by dsimp [a]; field_simp; linarith only [sharp]
    rw [act, exact_neighbors hp hs hb hl S hi sharp]; simp only [Pi.smul_apply, smul_eq_mul,x]
    split <;> linarith only [eq]
  · intro e; obtain ⟨i, h⟩ := hne
    have v := congrFun e i
    rw [act, sum_eq_zero (hi i h)] at v
    simp only [Pi.smul_apply, smul_eq_mul, x, h, ite_true, zero_sub] at v
    have eq : (1 + β) * a = β := by linarith only [v]
    dsimp [a] at eq; field_simp at eq; linarith only [eq]

/-- **Coloring bound and rigidity of sharp colorings.**
For a symmetric doubly stochastic walk on a finite nonempty set of $N$ vertices with decidable
vertex equality and centered lower Rayleigh bound $-β$, $β\ge0$, let a coloring by $k$ finite
colors with decidable equality have no positive transition within any class. Then
$1+β\le kβ$. At equality every class has size $N/k$. From any vertex, the mass sent to its
own class is zero and to each other class is exactly $β$. No division by $β$ is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(2), p. 122, asks for a lower bound on the number of colors. The exact sizes and
vertex-by-vertex profile at equality are derived here. -/
theorem coloring {C : Type*} [Fintype C] [DecidableEq C] (hp : P ∈ doublyStochastic ℝ V)
    (hs : P.IsSymm) (hb : 0 ≤ β) (hl : Lower P β) (col : V → C)
    (proper : ∀ i j, col i = col j → P i j = 0) :
    1 + β ≤ Fintype.card C * β ∧ (1 + β = Fintype.card C * β → ∀ c : C,
      let S := univ.filter (fun i ↦ col i = c)
      Fintype.card C * S.card = Fintype.card V ∧
        ∀ i, ∑ j ∈ S, P i j = if col i = c then 0 else β) := by
  let S (c : C) := univ.filter (fun i ↦ col i = c)
  let n : ℝ := Fintype.card V; let k : ℝ := Fintype.card C
  have hn : 0 < n := by dsimp [n]; positivity
  have hi c (i : V) (h : i ∈ S c) (j : V) (h' : j ∈ S c) :=
    proper i j (((mem_filter.mp h).2).trans (mem_filter.mp h').2.symm)
  have sz c : 0 ≤ β * n - (1 + β) * (S c).card := sub_nonneg.mpr
    (ratio_stability hp hs hb hl (S c) (hi c)).1
  have count : ∑ c, (S c).card = Fintype.card V := by simp [S, sum_card_fiberwise_eq_card_filter]
  have count' : (∑ c, ((S c).card : ℝ)) = n := by dsimp [n]; exact_mod_cast count
  let d c := β * n - (1 + β) * (S c).card
  have sumd : (∑ c, d c) = n * (k * β - (1 + β)) := by
    simp only [d, sum_sub_distrib, ← mul_sum, count', sum_const, card_univ, nsmul_eq_mul, k]; ring
  have hge := sum_nonneg (s := univ) fun c _ ↦ sz c
  change 0 ≤ ∑ c, d c at hge; rw [sumd] at hge
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hn).mp hge), ?_⟩
  intro eq c
  have de : ∑ j, d j = 0 := by rw [sumd, show k * β = 1 + β from eq.symm, sub_self, mul_zero]
  have sc := (sum_eq_zero_iff_of_nonneg (fun c _ ↦ sz c)).mp de c (mem_univ _)
  have sharp : (1 + β) * (S c).card = β * n := (sub_eq_zero.mp sc).symm
  have hβ : β ≠ 0 := by intro h; simp [h] at eq
  refine ⟨?_, fun i ↦ ?_⟩
  · apply Nat.cast_injective (R := ℝ); push_cast
    change k * ((S c).card : ℝ) = n
    apply mul_left_cancel₀ hβ; rw [eq] at sharp; linarith only [sharp]
  · simpa only [S, mem_filter, mem_univ, true_and] using
      exact_neighbors hp hs hb hl _ (hi c) sharp i

omit [DecidableEq V] in
/-- **Independence and chromatic numbers for a finite regular simple graph.**
Let $G$ have $N>0$ finite vertices, decidable adjacency, positive degree $d$
and normalized centered Euclidean contraction bound $λ$. Then $(1+λ)α(G)\le λN$ and
$1+λ\le λχ(G)$. For $λ>0$ these are the usual divided bounds. At zero the formulas remain
meaningful without totalizing division by zero. The first bound is
`MathlibExt.Combinatorics.SpectralExpander.one_add_mul_card_le_of_isIndepSet` applied to a
maximum independent set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.2(1)–(2), p. 122, asks for both bounds. This specialization uses the actual
maximum independent size and finite chromatic number. -/
theorem graph_numbers (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {l : ℝ}
    (hd : 0 < d) (hg : IsSpectralExpander G d l) :
    (1 + l) * G.indepNum ≤ l * Fintype.card V ∧ 1 + l ≤ G.chromaticNumber.toNat * l := by
  classical
  let P := (d : ℝ)⁻¹ • G.adjMatrix ℝ
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs : P.IsSymm := by change ((d : ℝ)⁻¹ • G.adjMatrix ℝ)ᵀ = _; simp [P]
  have row i : ∑ j, P i j = 1 := by
    have h := G.adjMatrix_mulVec_const_apply_of_regular (v := i) (a := (1 : ℝ)) hg.1
    simp only [mulVec, dotProduct, Function.const_apply, mul_one] at h
    simp only [P, Matrix.smul_apply, smul_eq_mul, ← mul_sum, h, inv_mul_cancel₀ hD]
  have hp : P ∈ doublyStochastic ℝ V := mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j ↦ by
      dsimp [P, SimpleGraph.adjMatrix_apply]; split_ifs <;> positivity, row, fun j ↦ by
      simpa only [hs.apply j] using row j⟩
  have hl : Lower P l := by
    apply lower_of_norm hg.2.1; intro x hx; have b := hg.2.2 x hx
    simp only [P, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp at *; nlinarith only [b]
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have no (i j : V) (h : ¬G.Adj i j) : P i j = 0 := by simp [P, SimpleGraph.adjMatrix_apply, h]
  refine ⟨?_, ?_⟩
  · rw [← hS.card_eq]
    exact MathlibExt.Combinatorics.SpectralExpander.one_add_mul_card_le_of_isIndepSet hg hd
      hS.isIndepSet
  · obtain ⟨col⟩ := SimpleGraph.colorable_chromaticNumber (G.colorable_of_fintype)
    have h := (coloring hp hs hg.2.1 hl col (fun i j e ↦ no i j fun a ↦ col.valid a e)).1
    simpa using h

end MathlibExt.Combinatorics.IndependentRigidity
