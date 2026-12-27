/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import MathlibExt.Combinatorics.EndpointMapMultigraph.Conductance
import Mathlib.Data.Fin.Tuple.Sort

/-!
# From directed cut expansion and holding probability to singular contraction

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.13 and Theorem 4.14(2), pp. 88–89. Vadhan states the 1−αφ²/2 bound for regular
directed graphs, notes on p. 89 that the connection holds for Markov chains in general, and
omits the proof. The chapter notes (§4.6, p. 127) credit the regular-digraph and
nonreversible Markov-chain forms to M. Mihail, *Conductance and convergence of Markov chains —
a combinatorial treatment of expanders*, FOCS 1989 (not read; unverified).
Here the bound is also specialized to directed multigraph label counts.
-/

public section

namespace MathlibExt.Combinatorics.LazyDirected

open Matrix Finset EndpointMapMultigraph SpectralExpander

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev energy (P : Matrix V V ℝ) (x : V → ℝ) := ∑ i, ∑ j, P i j * (x i - x j) ^ 2

/-- **Energy lost by a directed walk with holding probability.**
For a finite real doubly stochastic transition matrix $P$ with $P_{ij}$ the probability of
moving from $i$ to $j$, suppose every diagonal entry is at least $α$. For every real test $x$,
$\|Px\|_2^2+α\sum_{i,j}P_{ij}(x_i-x_j)^2\le\|x\|_2^2$. The sum counts each ordered pair
$(i,j)$ once. No reversibility or centering of $x$ is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Theorem 4.14(2), p. 89, states a conductance-to-gap bound for regular digraphs. This
squared-norm comparison for arbitrary test functions is the holding-probability step of the
proof of `singular_of_cut`. -/
theorem holding_energy {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V) {α : ℝ}
    (hold : ∀ i, α ≤ P i i) (x : V → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) + α * (∑ i, ∑ j, P i j * (x i - x j) ^ 2) ≤ x ⬝ᵥ x := by
  have row (i : V) : (P *ᵥ x) i ^ 2 + α * (∑ j, P i j * (x i - x j) ^ 2) ≤
      ∑ j, P i j * x j ^ 2 := by
    let A := (univ : Finset V).erase i
    let s (j : V) := Real.sqrt (P i j)
    let u (j : V) := x j - x i
    have hss (j) : s j ^ 2 = P i j := Real.sq_sqrt (hp.1 i j)
    have hprod (j) : s j * (s j * u j) = P i j * u j := by rw [← mul_assoc, ← sq, hss]
    have cs := sum_mul_sq_le_sq_mul_sq A s (fun j ↦ s j * u j)
    simp only [hprod, mul_pow, hss] at cs
    have hm := sum_erase_add univ (P i) (mem_univ i)
    rw [sum_row_of_mem_doublyStochastic hp] at hm
    change (∑ j ∈ A, P i j) + P i i = 1 at hm
    have hu : ∑ j ∈ A, P i j * u j = (P *ᵥ x) i - x i := by
      dsimp only [A]
      rw [sum_erase (s := univ) (a := i) (f := fun j ↦ P i j * u j) (by simp [u]), mulVec,
        dotProduct]
      simp [u, mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_doublyStochastic hp]
    let E := ∑ j, P i j * (x i - x j) ^ 2
    have hu2 : ∑ j ∈ A, P i j * u j ^ 2 = E := by
      dsimp only [A]
      rw [sum_erase (s := univ) (a := i) (f := fun j ↦ P i j * u j ^ 2) (by simp [u])]
      simp only [u, E, sub_sq_comm (x i)]
    rw [hu, hu2] at cs
    have hE : E = ∑ j, P i j * x j ^ 2 - 2 * x i * (P *ᵥ x) i + x i ^ 2 := by
      have hterm j : P i j * (x i - x j) ^ 2 =
          P i j * x j ^ 2 - 2 * x i * (P i j * x j) + P i j * x i ^ 2 := by ring
      simp only [E, hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
        sum_row_of_mem_doublyStochastic hp, one_mul, mulVec, dotProduct]
    have hneg : 0 ≤ E := sum_nonneg fun j _ ↦ mul_nonneg (hp.1 i j) (sq_nonneg _)
    change _ + α * E ≤ _
    nlinarith only [cs, hE, mul_le_mul_of_nonneg_right (hold i) hneg,
      congrArg (· * E) hm]
  simp only [dotProduct, ← sq]
  rw [mul_sum, ← sum_add_distrib]
  refine (sum_le_sum fun i _ ↦ row i).trans_eq ?_
  rw [sum_comm]; simp_rw [← sum_mul, sum_col_of_mem_doublyStochastic hp, one_mul]

private abbrev flow (P : Matrix V V ℝ) (S : Finset V) := ∑ u ∈ S, ∑ v ∈ Sᶜ, P u v

private lemma balance {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V) (S : Finset V) :
    flow P S = flow P Sᶜ := by
  have row u := (sum_add_sum_compl S (P u)).trans (sum_row_of_mem_doublyStochastic hp u)
  have col v := (sum_add_sum_compl S (fun u ↦ P u v)).trans (sum_col_of_mem_doublyStochastic hp v)
  have hr := sum_congr (s₁ := S) rfl (fun u _ ↦ row u)
  have hc := sum_congr (s₁ := S) rfl (fun v _ ↦ col v)
  rw [sum_add_distrib] at hr hc
  rw [sum_comm (s := S) (t := S) (f := fun v u ↦ P u v), sum_comm (s := S) (t := Sᶜ)] at hc
  simp only [flow, compl_compl]; linarith only [hr, hc]

omit [DecidableEq V] in
private lemma median [Nonempty V] (x : V → ℝ) : ∃ m : ℝ,
    2 * #{v | x v < m} ≤ Fintype.card V ∧ 2 * #{v | m < x v} ≤ Fintype.card V := by
  let n := Fintype.card V
  let e := (Fintype.equivFin V).symm
  let f : Fin n → ℝ := x ∘ e
  let p := (Tuple.sort f).trans e
  let j : Fin n := ⟨n / 2, Nat.div_lt_self Fintype.card_pos (by decide)⟩
  have hm : Monotone (x ∘ p) := Tuple.monotone_sort f
  refine ⟨x (p j), ?_, ?_⟩
  · have h := card_equiv p (s := univ.filter fun i ↦ x (p i) < x (p j))
        (t := univ.filter fun v ↦ x v < x (p j)) (by simp)
    have hs : univ.filter (fun i ↦ x (p i) < x (p j)) ⊆ Iio j := fun i hi ↦
      mem_Iio.mpr (lt_of_not_ge fun hle ↦ (mem_filter.mp hi).2.not_ge (hm hle))
    have := card_le_card hs
    rw [Fin.card_Iio] at this
    change _ ≤ n / 2 at this
    change 2 * _ ≤ n; omega
  · have h := card_equiv p (s := univ.filter fun i ↦ x (p j) < x (p i))
        (t := univ.filter fun v ↦ x (p j) < x v) (by simp)
    have hs : univ.filter (fun i ↦ x (p j) < x (p i)) ⊆ Ioi j := fun i hi ↦
      mem_Ioi.mpr (lt_of_not_ge fun hle ↦ (mem_filter.mp hi).2.not_ge (hm hle))
    have := card_le_card hs
    rw [Fin.card_Ioi] at this
    change _ ≤ n - 1 - n / 2 at this
    change 2 * _ ≤ n; omega

private lemma cut_poincare [Nonempty V] {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V)
    {φ : ℝ} (hφ : 0 ≤ φ) (hcut : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      φ * S.card ≤ flow P S) (x : V → ℝ) (hx : ∑ i, x i = 0) :
    φ ^ 2 * (∑ i, x i ^ 2) ≤ energy P x := by
  let w (e : V × V) := P e.1 e.2
  have hw : 0 ≤ w := fun e ↦ hp.1 _ _
  have deg (u : V) : weightedDegree Prod.fst Prod.snd w u = 2 := by
    simp only [weightedDegree, Fintype.sum_prod_type, mul_add, mul_ite, mul_one, mul_zero,
      sum_add_distrib, w]
    rw [sum_comm (f := fun i j ↦ if i = u then P i j else 0)]
    simp [sum_row_of_mem_doublyStochastic hp, sum_col_of_mem_doublyStochastic hp]; norm_num
  have vol (S : Finset V) : volume Prod.fst Prod.snd w S = 2 * S.card := by simp [volume, deg]; ring
  have cutw (S : Finset V) : ∑ e ∈ cut Prod.fst Prod.snd S, w e = 2 * flow P S := by
    have hc : cut Prod.fst Prod.snd S = (S ×ˢ Sᶜ) ∪ (Sᶜ ×ˢ S) := by
      ext ⟨u, v⟩; by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    have hd : Disjoint (S ×ˢ Sᶜ) (Sᶜ ×ˢ S) := disjoint_left.mpr fun e h1 h2 ↦
      (mem_compl.mp (mem_product.mp h2).1) (mem_product.mp h1).1
    rw [hc, sum_union hd, sum_product, sum_product]
    change flow P S + _ = _
    have hf := balance hp S; simp only [flow, compl_compl] at hf
    linarith only [hf]
  obtain ⟨m, hm1, hm2⟩ := median x
  let z (i : V) := x i - m
  have sig : ∑ i, z i ^ 2 = (∑ i, x i ^ 2) + Fintype.card V * m ^ 2 := by
    have he i : z i ^ 2 = x i ^ 2 - (2 * m) * x i + m ^ 2 := by dsimp [z]; ring
    simp [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx]
  have epos : 0 ≤ energy P x := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (hp.1 i j) (sq_nonneg _)
  by_cases h0 : (∑ i, x i ^ 2) = 0
  · rwa [h0, mul_zero]
  have normpos : 0 < ∑ i, z i ^ 2 := by
    rw [sig]; exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Ne.symm h0))
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hspos : volume Prod.fst Prod.snd w (univ.filter fun i ↦ 0 < z i) ≤
      volume Prod.fst Prod.snd w univ / 2 := by
    simp only [vol, z, sub_pos, card_univ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact_mod_cast hm2
  have hsneg : volume Prod.fst Prod.snd w (univ.filter fun i ↦ z i < 0) ≤
      volume Prod.fst Prod.snd w univ / 2 := by
    simp only [vol, z, sub_neg, card_univ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact_mod_cast hm1
  obtain ⟨τ, hmin, hupper⟩ := exists_threshold_cut_le_sqrt Prod.fst Prod.snd hw z hspos hsneg
    (by simp only [deg, ← mul_sum]; positivity)
  let S := univ.filter (fun i ↦ z i < τ)
  have hlow : φ * min (S.card : ℝ) Sᶜ.card ≤ flow P S := by
    by_cases h : S.card ≤ Sᶜ.card
    · rw [min_eq_left (by exact_mod_cast h)]
      exact hcut S (by rw [card_compl] at h; have := card_le_univ S; omega)
    · rw [min_eq_right (by exact_mod_cast (le_of_not_ge h)), balance hp S]
      apply hcut; rw [card_compl] at h ⊢; omega
  have foo : z ⬝ᵥ (laplacian Prod.fst Prod.snd w *ᵥ z) = energy P x := by
    rw [dotProduct_mulVec_laplacian, Fintype.sum_prod_type]
    simp only [w, z, sub_sub_sub_cancel_right]
  simp only [← compl_eq_univ_sdiff, vol] at hmin hupper
  change 0 < min (2 * (S.card : ℝ)) (2 * (Sᶜ.card : ℝ)) at hmin
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hmin
  have hm : 0 < min (S.card : ℝ) Sᶜ.card := pos_of_mul_pos_right hmin (by norm_num)
  rw [cutw, foo] at hupper
  simp only [deg, ← mul_sum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hupper
  change 2 * flow P S ≤ _ * min (2 * (S.card : ℝ)) (2 * (Sᶜ.card : ℝ)) at hupper
  rw [← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hupper
  have hle : φ ≤ Real.sqrt (energy P x / ∑ i, z i ^ 2) := by
    apply le_of_mul_le_mul_right _ hm; linarith only [hlow, hupper]
  have hs := (le_div_iff₀ normpos).mp ((Real.le_sqrt hφ (div_nonneg epos normpos.le)).mp hle)
  have hd : (∑ i, x i ^ 2) ≤ ∑ i, z i ^ 2 := by
    rw [sig]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg φ)).trans hs

/-- **Conductance and holding imply directed singular contraction.**
Let $P$ be a doubly stochastic real transition matrix on a finite nonempty set, with $P_{ij}$
the transition probability from $i$ to $j$. Assume a holding probability at least $α∈[0,1]$
at every vertex and outgoing flow $∑_{i∈S,j∉S} P_{ij}≥φ|S|$ for all sets of size at most
half the vertices, where $φ∈[0,1]$. Then $1-αφ^2/2∈[0,1]$, and both $P$ and its transpose
multiply the Euclidean norm of every mean-zero vector by a factor of at most $1-αφ^2/2$.
No symmetry of $P$ is required. `labeled_singular_of_cut` specializes this to regular
labeled digraphs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.13, p. 88, and Theorem 4.14(2), p. 89. The book states a gap of $αφ^2/2$ for
regular digraphs, notes on p. 89 that the connection holds for Markov chains in general, and
omits the proof. The chapter notes (§4.6, p. 127) credit the regular-digraph and
nonreversible Markov-chain forms to M. Mihail, *Conductance and convergence of Markov chains —
a combinatorial treatment of expanders*, FOCS 1989 (not read; unverified). -/
theorem singular_of_cut [Nonempty V] {P : Matrix V V ℝ} (hp : P ∈ doublyStochastic ℝ V)
    {α φ : ℝ} (ha : 0 ≤ α) (ha1 : α ≤ 1) (hold : ∀ i, α ≤ P i i) (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hcut : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      φ * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, P i j) :
    1 - α * φ ^ 2 / 2 ∈ Set.Icc (0 : ℝ) 1 ∧
      IsSpectralBound P (1 - α * φ ^ 2 / 2) ∧ IsSpectralBound Pᵀ (1 - α * φ ^ 2 / 2) := by
  have bound (Q : Matrix V V ℝ) (hq : Q ∈ doublyStochastic ℝ V) (hh : ∀ i, α ≤ Q i i)
      (hc : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → φ * S.card ≤ flow Q S) :
      IsSpectralBound Q (1 - α * φ ^ 2 / 2) := by
    intro x hx
    have h := holding_energy hq hh x
    have hc' := mul_le_mul_of_nonneg_left (cut_poincare hq hφ hc x hx) ha
    have hx0 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hsq := mul_nonneg (sq_nonneg (α * φ ^ 2)) hx0
    simp only [dotProduct, ← sq] at h hx0 hsq ⊢
    change _ ≤ α * (∑ i, ∑ j, Q i j * (x i - x j) ^ 2) at hc'
    nlinarith only [h, hc', hsq]
  have hφsq : φ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hφ hφ1 2
  have hu := mul_le_mul ha1 hφsq (sq_nonneg φ) zero_le_one
  have hl := mul_nonneg ha (sq_nonneg φ)
  refine ⟨⟨by linarith, by linarith⟩, bound P hp hold hcut,
    bound Pᵀ (transpose_mem_doublyStochastic_iff.mpr hp) hold ?_⟩
  intro S hs
  have hf := balance hp S
  simp only [flow, compl_compl] at hf
  change φ * S.card ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, P j i
  rw [sum_comm, ← hf]; exact hcut S hs

/-- **Holding and outgoing cut counts for a labeled regular digraph.**
Take a finite nonempty vertex set with decidable equality and $D>0$ labels. From vertex $u$,
label $l$ leads to $g(u,l)$; assume exactly $D$ incoming labels land at each vertex. At least
$αD$ labels at each vertex are loops, and at least $φD|S|$ labels from $S$ leave it for every
$2|S|≤N$, where $0≤α,φ≤1$. Normalize counts by $D$ to obtain the row transition matrix $P$.
On mean-zero vectors the Euclidean norm contraction factor is at most $1-αφ^2/2$, both for
$P$ and for $P^T$. Labels may be repeated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definition 4.13, p. 88, and Theorem 4.14(2), p. 89: the source states the finite
regular-digraph bound with this constant and omits its proof. The chapter notes (§4.6,
p. 127) credit the regular-digraph and nonreversible Markov-chain forms to M. Mihail,
*Conductance and convergence of Markov chains — a combinatorial treatment of expanders*,
FOCS 1989 (not read; unverified). Here it follows by converting outgoing label counts to
doubly stochastic weights. -/
theorem labeled_singular_of_cut [Nonempty V] {L : Type*} [Fintype L] [Nonempty L] (g : V → L → V)
    (hin : ∀ v, ∑ u, #{l | g u l = v} = Fintype.card L) {α φ : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hφ : 0 ≤ φ) (hφ' : φ ≤ 1)
    (hold : ∀ u, α * Fintype.card L ≤ #{l | g u l = u})
    (hcut : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      φ * S.card * Fintype.card L ≤ ∑ u ∈ S, (#{l | g u l ∉ S} : ℝ)) :
    let P : Matrix V V ℝ := fun u v ↦ (#{l | g u l = v} : ℝ) / Fintype.card L
    IsSpectralBound P (1 - α * φ ^ 2 / 2) ∧ IsSpectralBound Pᵀ (1 - α * φ ^ 2 / 2) := by
  intro P
  have hd : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
  have hp : P ∈ doublyStochastic ℝ V := by
    refine mem_doublyStochastic_iff_sum.mpr
      ⟨fun _ _ ↦ by dsimp [P]; positivity, fun u ↦ ?_, fun v ↦ ?_⟩
    · have hr := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g u) (by simp)
      simp only [card_univ] at hr
      simp only [P, ← sum_div, ← Nat.cast_sum, ← hr, div_self hd.ne']
    · simp only [P, ← sum_div, ← Nat.cast_sum, hin, div_self hd.ne']
  refine (singular_of_cut hp hα hα' (fun u ↦ (le_div_iff₀ hd).mpr (hold u)) hφ hφ' ?_).2
  intro S hs
  have he u : ∑ v ∈ Sᶜ, P u v = (#{l | g u l ∉ S} : ℝ) / Fintype.card L := by
    simp only [P, ← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, mem_compl]
  simp_rw [he]; rw [← sum_div]; exact (le_div_iff₀ hd).mpr (hcut S hs)

end MathlibExt.Combinatorics.LazyDirected
