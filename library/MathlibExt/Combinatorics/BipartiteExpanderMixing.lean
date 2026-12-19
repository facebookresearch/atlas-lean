/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Data.PNat.Basic
import all MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

/-!
# Bipartite expander mixing for a matching of darts

The two vertex types need not be the same. A bijection of the darts matches all outgoing
labels on the left with all incident labels on the right. Center only the right-hand indicator:
the discrepancy is its walk average summed over the left set, multiplied by the degree.
-/

open Finset Fintype Matrix Real
open scoped BigOperators

namespace MathlibExt.Combinatorics.BipartiteDarts

variable {L R I : Type*} [Fintype L] [Fintype R] [Fintype I]

/-- **Nontrivial singular value of the bipartite walk.** Let $L$, $R$ and $I$ be finite types of
left vertices, right vertices and ports, and let $B : L \times I \to R \times I$ be a bijection
between left and right darts. The walk $W$ sends a function $f$ on $R$ to the function on $L$
whose value at $x$ is the average of $f$ over the right endpoints of the darts $B(x, i)$,
$i \in I$, with multiplicity. An empty average is taken as zero, so with no ports $W$ is the
zero map, even when $L$ and $R$ have different sizes. Using the root-mean-square norm on each
side (an empty mean is zero), the normalized nontrivial singular value $\sigma_2$ is the
infimum of the reals $c \ge 0$ with $\|Wf\| \le c\,\|f\|$ for every function $f$ of mean zero
on $R$: the norm of $W$ on mean-zero functions. With no ports, or when the only mean-zero
function is $0$ (when $R$ has at most one element), every $c \ge 0$ qualifies and
$\sigma_2 = 0$, although a literal second singular value need not exist.

Sources:
- [S. De Winter, J. Schillewaert and J. Verstraete, *Large incidence-free sets in geometries*
  (§3.2, Lemma 8 and its proof, pp. 7-8)][dewinter2012incidence] use the unnormalized
  adjacency eigenvalues of a biregular bipartite graph; the dart-bijection formulation with the
  normalized walk is an adaptation, this definition's convention.
- [S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications* (§2.3, p. 453;
  §2.4, pp. 454-455)][hoory2006expander] list the adjacency eigenvalues of one $d$-regular graph
  with multiplicity as $d = \lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_n$, with the constant
  eigenvector for $\lambda_1$, and define $\lambda(G) = \max(|\lambda_2|, |\lambda_n|)$ and the
  normalized value $\lambda(G)/d$. Only $\lambda_1$ is removed, once, so a repeated eigenvalue
  $d$ still counts in $\lambda(G)$. The bipartite singular-value form above is an adaptation
  of this definition, this definition's convention.
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of 8 January
  2007, §7.A.1, Definition 7.25, p. 135)][arora2007complexity] define, for one regular graph,
  $\lambda(G)$ as the largest norm of the normalized adjacency matrix applied to a unit vector
  orthogonal to the uniform distribution. The bipartite singular-value form above is an
  adaptation of this definition, this definition's convention. -/
@[expose] public noncomputable def sigma (B : L × I ≃ R × I) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ f : R → ℝ, (𝔼 y, f y) = 0 →
    (𝔼 x : L, (𝔼 i : I, f (B (x, i)).1) ^ 2) ≤ c ^ 2 * (𝔼 y, f y ^ 2)}

omit [Fintype I] in
private lemma sizes [Finite I] [Nonempty I] (B : L × I ≃ R × I) : card L = card R := by
  let _ := Fintype.ofFinite I
  have h := Fintype.card_congr B
  simp only [Fintype.card_prod] at h
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h

-- The mean square after taking neighbor averages is at most the original mean square.
private lemma contraction_one [Nonempty I] (B : L × I ≃ R × I) (f : R → ℝ) :
    (𝔼 x : L, (𝔼 i : I, f (B (x, i)).1) ^ 2) ≤ 𝔼 y, f y ^ 2 := by
  have h : ∑ x : L, ∑ i : I, f (B (x, i)).1 ^ 2 = ∑ y : R, ∑ _i : I, f y ^ 2 := by
    simpa only [Fintype.sum_prod_type] using B.sum_comp (fun p => f p.1 ^ 2)
  simp only [Fintype.expect_eq_sum_div_card, sizes B]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ x : L, (∑ i : I, f (B (x, i)).1 ^ 2) / card I := by
      apply sum_le_sum
      intro x _
      simpa only [card_univ] using sum_div_card_sq_le_sum_sq_div_card
        (s := (univ : Finset I)) (f := fun i => f (B (x, i)).1)
    _ = _ := by
      rw [← sum_div, h]
      simp [← Finset.mul_sum, Fintype.card_ne_zero]

private lemma sigma_bound [Nonempty I] (B : L × I ≃ R × I) :
    0 ≤ sigma B ∧ ∀ f : R → ℝ, (𝔼 y, f y) = 0 →
      (𝔼 x : L, (𝔼 i : I, f (B (x, i)).1) ^ 2) ≤ sigma B ^ 2 * (𝔼 y, f y ^ 2) := by
  let A := {c : ℝ | 0 ≤ c ∧ ∀ f : R → ℝ, (𝔼 y, f y) = 0 →
    (𝔼 x : L, (𝔼 i : I, f (B (x, i)).1) ^ 2) ≤ c ^ 2 * (𝔼 y, f y ^ 2)}
  have hA : A = Set.Ici 0 ∩ ⋂ (f : R → ℝ) (_ : (𝔼 y, f y) = 0),
      {c : ℝ | (𝔼 x : L, (𝔼 i : I, f (B (x, i)).1) ^ 2) ≤ c ^ 2 * (𝔼 y, f y ^ 2)} := by
    ext; simp [A]
  have hc : IsClosed A := by
    rw [hA]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))
  have h1 : (1 : ℝ) ∈ A := ⟨zero_le_one, fun f _ => by simpa using contraction_one B f⟩
  exact hc.csInf_mem ⟨1, h1⟩ ⟨0, fun _ hc => hc.1⟩

open EndpointMapMultigraph (indicator)
open SpectralExpander (centred sum_centred centred_dotProduct_self)

/-- **Bipartite expander mixing.** Let $L$ and $R$ be finite types, let $D\ge1$, and encode a
$D$-regular bipartite multigraph by a bijection $B$ from the left darts
$L\times\{0,\ldots,D-1\}$ to the right darts $R\times\{0,\ldots,D-1\}$. The two sides have the
same size $N$, possibly $0$. For any sets $U\subseteq L$ and $T\subseteq R$, write $e(U,T)$ for
the number of left darts $(x,i)$ with $x\in U$ whose right endpoint lies in $T$: the number of
edges between $U$ and $T$, counting parallel edges separately. Let $\sigma_2$ be the normalized
nontrivial singular value of $B$: the infimum of the reals $c\ge0$ with $\|Wf\|\le c\,\|f\|$ for
every function $f$ of mean zero on $R$, where $W$ sends $f$ to its averages over the darts at
each left vertex and both norms are root-mean-square norms. Then
$\left|e(U,T)-D|U|\,|T|/N\right|\le\sigma_2 D\sqrt{|U|\,|T|}$. Both sets may be empty; when
$N=0$, the quotient is interpreted as zero.

Sources:
- [S. De Winter, J. Schillewaert and J. Verstraete, *Large incidence-free sets in geometries*
  (§3.2, Lemma 8, p. 7)][dewinter2012incidence] state a density-corrected inequality for simple
  biregular bipartite graphs (every left vertex of degree $a$, every right vertex of degree
  $b$). The equal-degree multigraph form with parallel edges counted separately is proved here.
- [S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications* (§2.4,
  Lemma 2.5, p. 454)][hoory2006expander] give the mixing bound for two subsets of one regular
  graph, using the absolute nontrivial adjacency eigenvalue. The dart-bijection form with a
  normalized singular value, equal side sizes and the empty case is not stated in the cited
  lemma and is proved here.
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of 8 January
  2007, §7.B.2, Lemma 7.37, p. 141)][arora2007complexity] give the bound
  $\left||E(S,T)|-d|S|\,|T|/n\right|\le\lambda d\sqrt{|S|\,|T|}$ for two subsets $S,T$ of one
  $d$-regular $n$-vertex graph whose parameter $\lambda(G)$, the norm of the normalized
  adjacency matrix on vectors orthogonal to the uniform distribution (§7.A.1, Definition 7.25,
  p. 135), is at most $\lambda<1$ (Definition 7.31, p. 139). The dart-bijection form for two
  vertex types, with equal side sizes and the empty case, is not stated in the cited lemma and
  is proved here. -/
public theorem expander_mixing {D : ℕ} (hD : 1 ≤ D) (B : L × Fin D ≃ R × Fin D) :
    card L = card R ∧ ∀ (U : Finset L) (T : Finset R),
      let e := Nat.card {p : L × Fin D // p.1 ∈ U ∧ (B p).1 ∈ T}
      |(e : ℝ) - D * (U.card : ℝ) * T.card / card L| ≤ sigma B * D * √(U.card * (T.card : ℝ)) := by
  classical
  have : NeZero D := ⟨by omega⟩
  have hLR := sizes B
  refine ⟨hLR, fun U T => ?_⟩
  dsimp only
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases isEmpty_or_nonempty R with he | hn
  · let : IsEmpty R := he
    have : IsEmpty L := Fintype.card_eq_zero_iff.mp (hLR.trans Fintype.card_eq_zero)
    simp [Finset.eq_empty_of_isEmpty U, Finset.eq_empty_of_isEmpty T]
  have hN : (0 : ℝ) < card R := Nat.cast_pos.mpr Fintype.card_pos
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let f := centred T
  let w (x : L) := 𝔼 i : Fin D, f (B (x, i)).1
  have hf : (𝔼 y, f y) = 0 := by rw [Fintype.expect_eq_sum_div_card, sum_centred T hN.ne', zero_div]
  have hσ := sigma_bound B
  have hw : ∑ x, w x ^ 2 ≤ sigma B ^ 2 * ∑ y, f y ^ 2 := by
    have := hσ.2 f hf
    change (𝔼 x, w x ^ 2) ≤ _ at this
    simp only [Fintype.expect_eq_sum_div_card, hLR, ← mul_div_assoc] at this
    exact (div_le_div_iff_of_pos_right hN).mp this
  have hf2 : ∑ y, f y ^ 2 ≤ T.card := by
    rw [show (∑ y, f y ^ 2) = centred T ⬝ᵥ centred T by simp [f, dotProduct, sq],
      centred_dotProduct_self T hN.ne']
    exact mul_le_of_le_one_right (by positivity) (by simp [div_nonneg, hN.le])
  have hw2 : (∑ x ∈ U, w x) ^ 2 ≤ U.card * (sigma B ^ 2 * (T.card : ℝ)) :=
    (sq_sum_le_card_mul_sum_sq (s := U) (f := w)).trans <| mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg fun x => sq_nonneg (w x)).trans
        (hw.trans (mul_le_mul_of_nonneg_left hf2 (sq_nonneg _)))) (by positivity)
  have hmix : |∑ x ∈ U, w x| ≤ sigma B * √(U.card * (T.card : ℝ)) := by
    have hs := Real.sq_sqrt (show 0 ≤ U.card * (T.card : ℝ) by positivity)
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hσ.1 (sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, hs]
    linarith only [hw2]
  have he : ((univ.filter fun p : L × Fin D => p.1 ∈ U ∧ (B p).1 ∈ T).card : ℝ) =
      ∑ x ∈ U, ∑ i : Fin D, indicator T (B (x, i)).1 := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
    calc
      _ = ∑ x : L, if x ∈ U then ∑ i : Fin D, indicator T (B (x, i)).1 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ U <;> simp [hx, indicator]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hrow (x : L) : ∑ i : Fin D, indicator T (B (x, i)).1 =
      D * w x + D * ((T.card : ℝ) / card R) := by
    simp [w, f, centred, Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib]
    field_simp
    ring
  rw [he, Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hLR]
  rw [show (D : ℝ) * (∑ x ∈ U, w x) + U.card * (D * (T.card / (card R : ℝ))) -
    D * U.card * T.card / card R = D * ∑ x ∈ U, w x by ring, abs_mul, abs_of_nonneg hd.le]
  calc
    _ ≤ D * (sigma B * √(U.card * (T.card : ℝ))) := mul_le_mul_of_nonneg_left hmix hd.le
    _ = _ := by ring

/-- **Double cover of a regular multigraph.** Let $V$ be a finite type, possibly empty, let $D$ be
a positive integer, and let $G$ be a rotation map on $V$ with ports $\{0,\ldots,D-1\}$: an
involution of the darts $V\times\{0,\ldots,D-1\}$, encoding a $D$-regular multigraph. Regard
the rotation as a bijection from darts on one copy of $V$ to darts on a second copy, the
bipartite double cover. Its normalized nontrivial singular value $\sigma_2$ equals the absolute
spectral expansion of $G$: the infimum of the reals $c\ge0$ with $\|Wf\|\le c\,\|f\|$ for every
function $f$ of mean zero on $V$, where $W$ is the normalized walk of $G$, averaging $f$ over the
$D$ darts at each vertex, and the norm is the root-mean-square norm. Both sides are norms on
mean-zero functions, not signed eigenvalues.

Sources:
- [S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications* (§2.4,
  p. 454)][hoory2006expander] define the adjacency parameter as the largest absolute value among
  the eigenvalues after the first. The equality for the normalized dart double cover is not
  stated in the cited passage and is proved here.
- [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (web draft of 8 January
  2007, §7.A.1, Definition 7.25, p. 135)][arora2007complexity] define $\lambda(G)$ of a regular
  graph as the largest norm of its normalized adjacency matrix applied to a unit vector
  orthogonal to the uniform distribution. The equality for the dart double cover is not stated
  in the cited passage and is proved here. -/
public theorem sigma_doubleCover (D : ℕ+) (G : RotationMap L (Fin D)) :
    sigma (Function.Involutive.toPerm G.rot G.rot_rot) = G.walkLambda := by
  simp only [sigma, RotationMap.walkLambda, RotationMap.IsWalkBound, RotationMap.normalizedWalk,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rfl

end MathlibExt.Combinatorics.BipartiteDarts
