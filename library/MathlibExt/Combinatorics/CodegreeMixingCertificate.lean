/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# A codegree certificate for bipartite mixing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15, pp. 89–90. Vadhan bounds edge discrepancy using a centered spectral bound for a
regular digraph. The finite four-walk certificate, codegree identities and simple-cycle correction
are derived here.
-/

public section

namespace MathlibExt.Combinatorics.CodegreeMixing

open Matrix Finset

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R] (G : L → Finset R)

/-- **Ordered alternating four-walk count.** Given finite bipartite vertex classes and a
simple incidence relation specified by row neighborhoods, sum squared common-neighbor counts
over ordered left pairs. For each pair independently choose both right vertices from its
intersection. Thus this counts left-rooted $i,j,k,l,i$ walks, allowing $i=k$ and $j=l$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 90 discusses quasirandom edge discrepancy. This four-walk enumerator and its relation to
discrepancy are derived here. -/
@[expose] def walks := ∑ i, ∑ k, (G i ∩ G k).card ^ 2

private abbrev A : Matrix L R ℝ := fun i j ↦ if j ∈ G i then 1 else 0
private abbrev co (i k : L) : ℝ := (G i ∩ G k).card
private noncomputable abbrev p (d : ℕ) := (d : ℝ) / Fintype.card R
private noncomputable abbrev B (d : ℕ) : Matrix L R ℝ := fun i j ↦ A G i j - p (R := R) d
private abbrev rows (d : ℕ) := ∀ i, (G i).card = d
private abbrev cols (e : ℕ) := ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e

omit [Fintype L] in
private lemma gram (i k : L) : (A G * (A G)ᵀ) i k = co G i k := by
  simp [Matrix.mul_apply, A, co, mul_ite, inter_comm]

omit [Fintype L] in
private lemma row {d : ℕ} (hd : rows G d) (i : L) : ∑ j, A G i j = (d : ℝ) := by simp [A, hd i]
omit [Fintype R] in
private lemma col {e : ℕ} (he : cols G e) (j : R) : ∑ i, A G i j = (e : ℝ) := by simp [A, he j]

variable [Nonempty R] [Nonempty L]
omit [Nonempty R] [Nonempty L] in
private lemma bal {d e : ℕ} (hd : rows G d) (he : cols G e) :
    (Fintype.card L : ℝ) * d = (Fintype.card R : ℝ) * e := by
  have h := sum_comm (s := univ) (t := univ) (f := fun i j ↦ A G i j)
  simpa only [row G hd, col G he, sum_const, card_univ, nsmul_eq_mul] using h

omit [Fintype L] [Nonempty L] in
private lemma gramB {d : ℕ} (hd : rows G d) (i k : L) :
    (B G d * (B G d)ᵀ) i k = co G i k - p (R := R) d * d := by
  have eq j : (B G d i j) * (B G d k j) = A G i j * A G k j - p (R := R) d * A G i j -
      p (R := R) d * A G k j + p (R := R) d ^ 2 := by dsimp [B]; ring
  have h := gram G i k; simp only [Matrix.mul_apply, transpose_apply] at h
  simp only [Matrix.mul_apply, transpose_apply, eq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    row G hd, sum_const, card_univ, nsmul_eq_mul, h]; dsimp [p]; field_simp; ring

omit [Fintype R] [Nonempty L] [Nonempty R] in
private lemma rowCo [Finite R] {d e : ℕ} (hd : rows G d) (he : cols G e) (i : L) :
    ∑ k, co G i k = (d : ℝ) * e := by
  let _ := Fintype.ofFinite R
  simp_rw [← gram, Matrix.mul_apply, transpose_apply]; rw [sum_comm]
  simp_rw [← mul_sum, col G he]; rw [← sum_mul, row G hd]

omit [Nonempty L] in
/-- **Centered codegree identity.** For a finite left class of size $N$ (possibly empty) and a
nonempty finite right class of size $M$ with decidable equality, and simple incidences with all
left degrees $d$ and right degrees $e$, set $p=d/M$,
$B_{ij}=A_{ij}-p$. Then $(BB^T)_{ik}=|Γ(i)∩Γ(k)|-pd$ and the squared Frobenius norm of
$BB^T$ equals the ordered four-walk count minus $(de)^2$. No positive degree is needed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15 pp. 89–90 gives spectral mixing, not this four-walk excess. The subtraction
removes precisely the constant mode of the incidence matrix. -/
theorem certificate {d e : ℕ} (hd : ∀ i, (G i).card = d)
    (he : ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e) :
    let b : Matrix L R ℝ := fun i j ↦ (if j ∈ G i then 1 else 0) - d / (Fintype.card R : ℝ)
    (∀ i k, (b * bᵀ) i k = (G i ∩ G k).card - d / (Fintype.card R : ℝ) * d) ∧
    (∑ i, ∑ k, ((b * bᵀ) i k) ^ 2) = walks G - ((d : ℝ) * e) ^ 2 := by
  intro b; refine ⟨gramB G hd, ?_⟩
  let c := p (R := R) d * d
  have nc : (Fintype.card L : ℝ) * c = (d : ℝ) * e := by
    dsimp [c, p]; field_simp; nlinarith only [congrArg (· * (d : ℝ)) (bal G hd he)]
  have eq i k : ((b * bᵀ) i k) ^ 2 = (co G i k) ^ 2 - 2 * c * co G i k + c ^ 2 := by
    change ((B G d * (B G d)ᵀ) i k) ^ 2 = _; rw [gramB G hd]; dsimp [c]; ring
  simp only [eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, rowCo G hd he,
    sum_const, card_univ, nsmul_eq_mul]
  simp only [walks, Nat.cast_sum, Nat.cast_pow, co]
  nlinarith only [congrArg (· ^ 2) nc, congrArg (fun z : ℝ ↦ z * (d : ℝ) * e) nc]

omit [Nonempty L] in
/-- **Normalized fourth-walk trace.** For finite bipartite classes with decidable equality,
the right one nonempty and both with positive constant degrees $d,e$ (hence the left one is
nonempty too), let $K=AA^T/(de)$, one left-to-right-to-left step of the uniform
neighbor walk. Its two-step trace is the ordered four-walk count divided by $(de)^2$, and
its excess over one is the sum of squared normalized centered codegrees. This trace is a
sum over left roots, not a return probability averaged over roots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 90 discusses quasirandomness. The two-step trace and its normalization for this bipartite
walk are calculated here. -/
theorem normalized [DecidableEq L] {d e : ℕ} (hd : ∀ i, (G i).card = d)
    (he : ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e) (h : 0 < d * e) :
    let z := (d : ℝ) * e; let K : Matrix L L ℝ := fun i k ↦ (G i ∩ G k).card / z
    (K ^ 2).trace = walks G / z ^ 2 ∧ (K ^ 2).trace - 1 =
      ∑ i, ∑ k, (((G i ∩ G k).card - (d : ℝ) / Fintype.card R * d) / z) ^ 2 := by
  classical
  intro z K; have hz : z ≠ 0 := by dsimp [z]; exact_mod_cast h.ne'
  have eq i k : K i k * K k i = (co G i k) ^ 2 / z ^ 2 := by simp [K, co, inter_comm, sq]; ring
  have tr : (K ^ 2).trace = walks G / z ^ 2 := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [eq, ← sum_div]; simp [walks, co, sq]
  refine ⟨tr, ?_⟩; rw [tr]; have c := (certificate G hd he).2
  simp_rw [(certificate G hd he).1] at c
  simp only [div_pow, ← sum_div]; rw [c]; change _ = ((walks G : ℝ) - z ^ 2) / z ^ 2; field_simp

private lemma cs {U : Type*} [Fintype U] (x y : U → ℝ) :
    |x ⬝ᵥ y| ≤ √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  have n (u : U → ℝ) : 0 ≤ u ⬝ᵥ u := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  apply abs_le_of_sq_le_sq _ (by positivity); rw [mul_pow, Real.sq_sqrt (n x), Real.sq_sqrt (n y)]
  simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x y

omit [Nonempty L] in
/-- **Fourth-root mixing for signed observables.** For simple incidences between a finite left
class (possibly empty) and a nonempty finite right class of size $M$ with decidable equality,
with constant row and column degrees $d,e$, put $B=A-(d/M)\\mathbf1$. For
arbitrary real left and right signals, the absolute bilinear discrepancy is at most the
fourth root of the unnormalized four-walk excess times their Euclidean counting norms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15 pp. 89–90 bounds discrepancy from spectral expansion. Here two Cauchy–Schwarz
estimates supply a certificate from four-walk counts. -/
theorem bilinear {d e : ℕ} (hd : ∀ i, (G i).card = d)
    (he : ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e) (x : L → ℝ) (y : R → ℝ) :
    let b : Matrix L R ℝ := fun i j ↦ (if j ∈ G i then 1 else 0) - d / (Fintype.card R : ℝ)
    |x ⬝ᵥ (b *ᵥ y)| ≤ √(√((walks G : ℝ) - ((d : ℝ) * e) ^ 2)) * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  intro b; let z := x ᵥ* b; let C := b * bᵀ
  have eq : z ⬝ᵥ z = ∑ i, ∑ k, (x i * x k) * C i k := by
    change (x ᵥ* b) ⬝ᵥ (x ᵥ* b) = _
    conv_lhs => rhs; rw [← mulVec_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec]
    simp only [dotProduct, mulVec, mul_sum]; apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro k _; dsimp [C]; ring
  let v (a : L × L) := x a.1 * x a.2; let u (a : L × L) := C a.1 a.2
  have vv : v ⬝ᵥ v = (x ⬝ᵥ x) ^ 2 := by
    simp only [v, dotProduct, Fintype.sum_prod_type, sq, sum_mul, mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro k _; ring
  have uu : u ⬝ᵥ u = (walks G : ℝ) - ((d : ℝ) * e) ^ 2 := by
    simpa only [u, dotProduct, Fintype.sum_prod_type, ← sq] using (certificate G hd he).2
  have nn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have bnd := (le_abs_self _).trans (cs v u)
  rw [vv, uu, Real.sqrt_sq nn] at bnd; simp only [v, u, dotProduct, Fintype.sum_prod_type] at bnd
  rw [← eq] at bnd
  change z ⬝ᵥ z ≤ (x ⬝ᵥ x) * √((walks G : ℝ) - ((d : ℝ) * e) ^ 2) at bnd
  rw [dotProduct_mulVec]; apply (cs z y).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt bnd).trans_eq; rw [Real.sqrt_mul nn, mul_comm]

private abbrev mark {U : Type*} [DecidableEq U] (S : Finset U) (i : U) : ℝ := if i ∈ S then 1 else 0
private lemma variance {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] (S : Finset U) :
    let a := S.card / (Fintype.card U : ℝ); let x i := mark S i - a
    x ⬝ᵥ x = S.card * (1 - a) := by
  intro a x
  have eq i : x i * x i = mark S i - 2 * a * mark S i + a ^ 2 := by
    by_cases h : i ∈ S <;> simp [x, mark, h] <;> ring
  have s : ∑ i, mark S i = (S.card : ℝ) := by simp [mark]
  simp only [dotProduct, eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, s,
    sum_const, card_univ, nsmul_eq_mul]
  dsimp [a]; field_simp; ring

/-- **Biregular rectangle mixing with density complements.** For nonempty finite sides of sizes
$N,M$, the right one with decidable equality, row degree $d$ and column degree $e$, take
arbitrary subsets $S,T$ (possibly empty or full). The absolute deviation of their actual edge
count from $(d/M)|S||T|$ is at most the fourth root of the excess times
$\sqrt{|S|(1-|S|/N)}\sqrt{|T|(1-|T|/M)}$. No degree positivity or connectedness is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15 pp. 89–90 uses centered indicators and normalizes edges by the total edge count.
This rectangular version in raw edge units derives its coefficient from the measured four-walk
excess rather than an assumed spectral bound. -/
theorem rectangle {d e : ℕ} (hd : ∀ i, (G i).card = d)
    (he : ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e) (S : Finset L) (T : Finset R) :
    |(∑ i ∈ S, ((G i ∩ T).card : ℝ)) - d / (Fintype.card R : ℝ) * S.card * T.card| ≤
    √(√((walks G : ℝ) - ((d : ℝ) * e) ^ 2)) * √(S.card * (1 - S.card / (Fintype.card L : ℝ))) *
      √(T.card * (1 - T.card / (Fintype.card R : ℝ))) := by
  let : DecidableEq L := Classical.decEq L
  let b := B G d; let a := S.card / (Fintype.card L : ℝ); let c := T.card / (Fintype.card R : ℝ)
  let x i := mark S i - a; let y j := mark T j - c
  have np : (Fintype.card L : ℝ) * p (R := R) d = e := by
    dsimp [p]; field_simp; linarith only [bal G hd he]
  have r0 i : ∑ j, b i j = 0 := by
    simp [b, B, sum_sub_distrib, row G hd, p]; field_simp; ring
  have c0 j : ∑ i, b i j = 0 := by simp [b, B, sum_sub_distrib, col G he, np]
  have mv : b *ᵥ y = b *ᵥ mark T := by
    funext i; simp [y, mulVec, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, r0]
  have tot : ∑ i, (b *ᵥ mark T) i = 0 := by
    simp only [mulVec, dotProduct]; rw [sum_comm]; simp [c0]
  have lift : x ⬝ᵥ (b *ᵥ y) = mark S ⬝ᵥ (b *ᵥ mark T) := by
    rw [mv]; simp only [dotProduct, x, sub_mul, sum_sub_distrib, ← mul_sum, tot, mul_zero, sub_zero]
  have localSum i : (b *ᵥ mark T) i = ((G i ∩ T).card : ℝ) - p (R := R) d * T.card := by
    simp [mulVec, dotProduct, mark, sum_ite_mem, b, B, sum_sub_distrib, A, inter_comm, mul_comm]
  have edge : mark S ⬝ᵥ (b *ᵥ mark T) =
      (∑ i ∈ S, ((G i ∩ T).card : ℝ)) - p (R := R) d * S.card * T.card := by
    simp only [dotProduct, localSum, mark, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter,
      sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have h := bilinear G hd he x y; change |x ⬝ᵥ (b *ᵥ y)| ≤ _ at h
  rw [lift, edge, show x ⬝ᵥ x = _ from variance S, show y ⬝ᵥ y = _ from variance T] at h
  exact h

/-- **Edge-fraction mixing from the normalized trace excess.** For nonempty finite bipartite
classes of sizes $N,M$, the right one with decidable equality, and positive constant degrees
$d,e$, normalize edges by $Nd=Me$. For left and right sets of densities $α,β$, the discrepancy
in edge fraction is at most $(W/(de)^2-1)^{1/4}\sqrt{α(1-α)}\sqrt{β(1-β)}$, where $W$ counts
ordered walks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15 pp. 89–90 normalizes by total edges; the fourth-root certificate for that
normalization on biregular sides is derived here. -/
theorem fractions {d e : ℕ} (hd : ∀ i, (G i).card = d) (h : 0 < d * e)
    (he : ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e) (S : Finset L) (T : Finset R) :
    let N : ℝ := Fintype.card L; let M : ℝ := Fintype.card R; let z := (d : ℝ) * e
    let a := S.card / N; let b := T.card / M
    |(∑ i ∈ S, ((G i ∩ T).card : ℝ)) / (N * d) - a * b| ≤
      √(√((walks G : ℝ) / z ^ 2 - 1)) * √(a * (1 - a)) * √(b * (1 - b)) := by
  let : DecidableEq L := Classical.decEq L
  intro N M z a b; have hn : 0 < N := by dsimp [N]; positivity
  have hm : 0 < M := by dsimp [M]; positivity
  have hz : 0 < z := by dsimp [z]; exact_mod_cast h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_mul_pos_right h)
  have den := mul_pos hn hd'; have hand := bal G hd he
  change N * d = M * e at hand
  let X := (walks G : ℝ) - z ^ 2
  have ex : 0 ≤ X := by
    dsimp [X, z]; rw [← (certificate G hd he).2]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have root : √N * √M * √z = N * d := by
    apply (sq_eq_sq₀ (by positivity) den.le).mp; simp only [mul_pow, Real.sq_sqrt hm.le,
      Real.sq_sqrt hn.le, Real.sq_sqrt hz.le, z]; nlinarith only [congrArg (· *(N * d)) hand]
  have se : N * a = S.card := by dsimp [a]; field_simp
  have te : M * b = T.card := by dsimp [b]; field_simp
  have eq : (walks G : ℝ) / z ^ 2 - 1 = X / z ^ 2 := by dsimp [X]; field_simp
  rw [eq, Real.sqrt_div ex, Real.sqrt_sq hz.le, Real.sqrt_div (Real.sqrt_nonneg X)]
  have raw := rectangle G hd he S T
  let E := ∑ i ∈ S, ((G i ∩ T).card : ℝ)
  change |E - d / M * S.card * T.card| ≤ √(√X) * √(S.card * (1 - a)) * √(T.card * (1 - b)) at raw
  rw [← se, ← te, mul_assoc N, mul_assoc M, Real.sqrt_mul hn.le, Real.sqrt_mul hm.le] at raw
  have off : (d : ℝ) / M * (N * a) * (M * b) = a * b * (N * d) := by field_simp
  rw [off] at raw
  have move : E / (N * d) - a * b = (E - a * b * (N * d)) / (N * d) := by field_simp
  rw [show (∑ i ∈ S, ((G i ∩ T).card : ℝ)) = E from rfl, move, abs_div, abs_of_nonneg den.le]
  apply (div_le_iff₀ den).mpr; apply raw.trans_eq
  rw [← root]; field_simp

omit [Nonempty L] [Nonempty R] in
/-- **Constant off-diagonal codegrees give the exact centered rate.** For a finite simple
bipartite incidence matrix with left degree $d$ and exactly $λ$ common neighbors for every
two distinct left vertices, every centered real left row $x$ satisfies
$\|x^T A\|_2^2=(d-λ)\|x\|_2^2$. Thus the centered Gram matrix acts as a single scalar on the
zero-sum subspace. Right regularity is not required for this identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.15 pp. 89–90 motivates spectral mixing. The exact constant-codegree specialization
for incidence matrices is derived here. -/
theorem constant_codegrees {d l : ℕ} (hd : ∀ i, (G i).card = d)
    (hc : ∀ i k, i ≠ k → (G i ∩ G k).card = l) (x : L → ℝ) (hx : ∑ i, x i = 0) :
    let a : Matrix L R ℝ := fun i j ↦ if j ∈ G i then 1 else 0
    (x ᵥ* a) ⬝ᵥ (x ᵥ* a) = ((d : ℝ) - l) * (x ⬝ᵥ x) := by
  let : DecidableEq L := Classical.decEq L
  intro a
  have g i k : (a * aᵀ) i k = (if i = k then (d : ℝ) - l else 0) + l := by
    change (A G * (A G)ᵀ) i k = _; rw [gram]; by_cases h : i = k
    · subst k; simp [co, hd i]
    · simp [co, h, hc i k h]
  have mv : (a * aᵀ) *ᵥ x = ((d : ℝ) - l) • x := by
    funext i; simp [mulVec, dotProduct, g, add_mul, ite_mul, sum_add_distrib, ← mul_sum, hx]
  conv_lhs => rhs; rw [← mulVec_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, mv, dotProduct_smul, smul_eq_mul]

/-- **Count unrooted simple four-cycles.** With a linear order on a finite left side, select
two distinct left vertices in increasing order and an unordered pair of distinct common right
neighbors. Each simple four-cycle is counted once irrespective of orientation or root. The
binomial coefficient is the cardinality of the two-element subsets of the common neighborhood.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 90 discusses quasirandom graphs; this simple-cycle convention and the correction to the
ordered walk trace are supplied here. -/
@[expose] def cycles [LinearOrder L] := ∑ i, ∑ k, if i < k then (G i ∩ G k).card.choose 2 else 0

omit [Nonempty L] [Nonempty R] in
/-- **Exact simple-cycle correction.** For a finite linearly ordered left class, finite right
class with decidable equality, and simple incidence matrix of row degree $d$ and column degree
$e$, four times the number of simple four-cycles plus $Nd^2+Me(e-1)$ equals the ordered count.
Here $Nd^2$ accounts for repeated left vertices and $Me(e-1)$ for repeated right vertices with
distinct left vertices. All quantities in the statement are natural counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1 p. 90 gives the quasirandomness context, not this conversion. This correction prevents
replacing an alternating walk by a simple cycle. -/
theorem correction [LinearOrder L] {d e : ℕ} (hd : ∀ i, (G i).card = d)
    (he : ∀ j, (univ.filter fun i ↦ j ∈ G i).card = e) :
    walks G = 4 * cycles G + Fintype.card L * d ^ 2 + Fintype.card R * e * (e - 1) := by
  let f (i k : L) := (G i ∩ G k).card.choose 2
  have sw : (∑ i, ∑ k, if k < i then f i k else 0) = cycles G := by
    rw [sum_comm]; simp only [cycles, f, inter_comm]
  have part i k : (G i ∩ G k).card ^ 2 =
      2 * (if i < k then f i k else 0) + 2 * (if k < i then f i k else 0)+
      (if i = k then d ^ 2 else 0) + (if i = k then 0 else (G i ∩ G k).card) := by
    have pair (m : ℕ) : m ^ 2 = 2 * m.choose 2 + m := by
      induction m with
      | zero => decide
      | succ m ih =>
        rw [Nat.choose_succ_succ]; simp only [Nat.choose_one_right]; nlinarith only [ih]
    rcases lt_trichotomy i k with h | h | h
    · simpa [h, h.ne, not_lt_of_gt h, f] using pair (G i ∩ G k).card
    · subst k; simp [hd i]
    · simpa [h, h.ne', not_lt_of_gt h, f] using pair (G i ∩ G k).card
  have rem i : ∑ k, (if i = k then 0 else (G i ∩ G k).card) = d * (e - 1) := by
    have tot := rowCo G hd he i
    have nat : (∑ k, (G i ∩ G k).card) = d * e := by exact_mod_cast tot
    have spl := sum_add_distrib (s := univ) (f := fun k ↦ if i = k then 0 else (G i ∩ G k).card)
      (g := fun k ↦ if i = k then (G i ∩ G k).card else 0)
    have comb k : (if i = k then 0 else (G i ∩ G k).card) +
        (if i = k then (G i ∩ G k).card else 0) = (G i ∩ G k).card := by split_ifs <;> simp
    simp_rw [comb] at spl; rw [nat, sum_ite_eq] at spl; simp [hd i] at spl
    rw [Nat.mul_sub, Nat.mul_one]; omega
  have hand : Fintype.card L * d = Fintype.card R * e := by exact_mod_cast bal G hd he
  simp only [walks, part, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul, rem, sw]
  dsimp only [cycles, f] at *; nlinarith only [congrArg (· *(e - 1)) hand]

end MathlibExt.Combinatorics.CodegreeMixing
