/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Limited independence and list sizes for pseudolinear evaluation tables

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(1),(3), p. 154 asks for independence and list
decodability of pseudolinear codes from parity-check columns. Here supplied independent column
families give exact evaluation probabilities and finite failure bounds; no family construction
is assumed proved.
-/

public section

namespace MathlibExt.Combinatorics.Coding.PseudolinearCodeLists

open Matrix Module Finset PMF
open scoped ENNReal

variable {F : Type*} [Field F] {n r : ℕ} {J : Type*}

private def evalHom (n : ℕ) (h : J → Fin r → F) :
    Matrix (Fin n) (Fin r) F →+ (J → Fin n → F) where
  toFun A j := A *ᵥ h j
  map_zero' := by ext; simp
  map_add' A B := by funext j; exact add_mulVec A B (h j)

private theorem eval_onto (n : ℕ) (h : J → Fin r → F) (hi : LinearIndependent F h) :
    Function.Surjective (evalHom n h) := by
  classical
  intro y
  let b := Basis.span hi
  let f := b.constr F y
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨LinearMap.toMatrix' g, funext fun j ↦ ?_⟩
  change LinearMap.toMatrix' g *ᵥ h j = y j
  rw [LinearMap.toMatrix'_mulVec]
  have hgj := LinearMap.congr_fun hg (b j)
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, b, Basis.coe_span_apply, f,
    Basis.constr_basis] using hgj

private theorem uniform_ratio {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Fintype G]
    [Fintype V] [DecidableEq V] (f : G →+ V) (hf : Function.Surjective f) (T : Finset V) :
    ((univ.filter (fun g ↦ f g ∈ T)).card : ℝ) / Fintype.card G =
      (T.card : ℝ) / Fintype.card V := by
  classical
  let K := Fintype.card f.ker
  have hcard (v : V) : (univ.filter (fun g ↦ f g = v)).card = K := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf v)
  have count (U : Finset V) : (univ.filter (fun g ↦ f g ∈ U)).card = U.card * K := by
    rw [← sum_card_fiberwise_eq_card_filter univ U f]
    simp [hcard]
  have total : Fintype.card G = Fintype.card V * K := by simpa using count univ
  rw [count, total, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := f.ker)))

/-- **Jointly uniform evaluations on independent columns.** Over a finite field of size $q$,
let $h_j\in F^r$ be linearly independent vectors indexed by any finite type $J$. Sampling a
uniform $n\times r$ matrix $A$ makes the entire tuple $(Ah_j)_{j\in J}$ uniform on $(F^n)^J$:
every prescribed tuple has probability $q^{-n|J|}$. In particular the word outputs are uniform
and mutually independent on this family, with no assertion for a larger dependent family.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(1), p. 154 asks for independent outputs at
nonzero message columns of the specified check matrix. Here any supplied independent finite
column family gives the exact uniform tuple mass $q^{-n|J|}$. -/
theorem map_uniform_eval [Fintype F] [Fintype J] [DecidableEq J] (n : ℕ) (h : J → Fin r → F)
    (hi : LinearIndependent F h) :
    (uniformFintype (Matrix (Fin n) (Fin r) F)).map (fun A j ↦ A *ᵥ h j) =
      uniformFintype (J → Fin n → F) := by
  classical
  let f := evalHom n h
  ext y
  change (PMF.map f _) y = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    toOuterMeasure_uniformFintype_apply, uniformFintype_apply]
  have hker (z : J → Fin n → F) : Fintype.card (f ⁻¹' {z}) = Fintype.card f.ker :=
    Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (eval_onto n h hi) z)
  have total : Fintype.card (Matrix (Fin n) (Fin r) F) =
      Fintype.card (J → Fin n → F) * Fintype.card f.ker := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    have hsub (z : J → Fin n → F) : Fintype.card {a // f a = z} = Fintype.card f.ker :=
      Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (eval_onto n h hi) z)
    simp [hsub]
  rw [hker, total, Nat.cast_mul]
  simpa using ENNReal.mul_div_mul_right 1 (Fintype.card (J → Fin n → F) : ℝ≥0∞)
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := f.ker))) (ENNReal.natCast_ne_top _)

/-- **Pseudolinear encoder including its zero label.** Fix a field, one vector $h_j\in F^r$
for each ordinary label $j$, and an $n\times r$ matrix $A$. The extra label `none` is encoded
as zero, and `some j` as $Ah_j$. Distinct labels are not required to have distinct outputs.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11, p. 154 (augmented column table). -/
def encode (h : J → Fin r → F) (A : Matrix (Fin n) (Fin r) F) : Option J → Fin n → F
  | none => 0
  | some j => A *ᵥ h j

/-- **Matrices with an oversized list.** For a finite field and a finite set of ordinary
labels, count messages rather than distinct encoded words. A bad $n\times r$ matrix has at
least one received center whose closed Hamming ball of natural radius $e$ contains outputs
of more than $L$ labels, including the additional label with fixed zero output.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(3), p. 154 (finite failure event). -/
def badMatrices [Fintype F] [DecidableEq F] [Fintype J] (h : J → Fin r → F) (n e L : ℕ) :=
  univ.filter fun A : Matrix (Fin n) (Fin r) F ↦ ∃ y : Fin n → F,
    L < (univ.filter (fun j : Option J ↦ hammingDist y (encode h A j) ≤ e)).card

private def event [Fintype F] [DecidableEq F] (h : J → Fin r → F)
    (y : Fin n → F) (e : ℕ) (S : Finset J) :=
  univ.filter fun A : Matrix (Fin n) (Fin r) F ↦ ∀ j : S, A *ᵥ h j ∈ Hamming.ball y e

private theorem event_prob [Fintype F] [DecidableEq F] (h : J → Fin r → F)
    (y : Fin n → F) (e : ℕ) (S : Finset J) (hi : LinearIndependent F (fun j : S ↦ h j)) :
    ((event h y e S).card : ℝ) / Fintype.card (Matrix (Fin n) (Fin r) F) =
      (((Hamming.ball y e).card : ℝ) / (Fintype.card F : ℝ) ^ n) ^ S.card := by
  classical
  let T := Fintype.piFinset (fun _ : S ↦ Hamming.ball y e)
  have he : event h y e S = univ.filter fun A ↦ evalHom n (fun j : S ↦ h j) A ∈ T := by
    ext A
    simp [event, T, Fintype.mem_piFinset, evalHom]
  rw [he, uniform_ratio _ (eval_onto n _ hi)]
  simp [T, Fintype.card_piFinset, div_pow]

/-- **Finite Hamming-list bound from limited independence.** Fix $M$ ordinary labels over a
finite field of size $q$, vectors $h_j\in F^r$, and one extra label encoded as zero. Suppose
every selection of $L$ distinct ordinary labels has independent columns. For uniform $A$ of
size $n\times r$, the probability that any closed radius-$e$ ball contains more than $L$
labels is at most $q^n\binom ML(V/q^n)^L$, where $V$ is the radius-$e$ ball size. More than
$L$ labels in a ball force at least $L$ ordinary labels there even if the zero label is present.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(1),(3), p. 154 asks for independence and
near-capacity list decoding in the parity-check construction. Here an explicit finite union
bound counts $L$ ordinary labels, even when the fixed zero label also lies in the ball. -/
theorem bad_fraction_le [Fintype F] [DecidableEq F] [Fintype J] (h : J → Fin r → F) (n e L : ℕ)
    (hi : ∀ S : Finset J, S.card = L → LinearIndependent F (fun j : S ↦ h j)) :
    let q := Fintype.card F
    let V := ∑ i ∈ range (e + 1), n.choose i * (q - 1) ^ i
    ((badMatrices h n e L).card : ℝ) / Fintype.card (Matrix (Fin n) (Fin r) F) ≤
      (q : ℝ) ^ n * (Fintype.card J).choose L * ((V : ℝ) / (q : ℝ) ^ n) ^ L := by
  classical
  let D := (univ : Finset J).powersetCard L
  let Q := Fintype.card (Matrix (Fin n) (Fin r) F)
  let V := ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i
  let b := ((V : ℝ) / (Fintype.card F : ℝ) ^ n) ^ L
  have sub : badMatrices h n e L ⊆ univ.biUnion (fun y ↦ D.biUnion (event h y e)) := by
    intro A hA
    obtain ⟨y, hy⟩ := (mem_filter.mp hA).2
    let E := univ.filter fun j : J ↦ hammingDist y (A *ᵥ h j) ≤ e
    have hopt : (univ.filter fun j : Option J ↦ hammingDist y (encode h A j) ≤ e).card ≤
        E.card + 1 := by
      calc _ = (if hammingDist y (0 : Fin n → F) ≤ e then 1 else 0) + E.card := by
             rw [card_filter, Fintype.sum_option]
             simp only [encode, E, card_filter]
             congr!
           _ ≤ _ := by split <;> omega
    obtain ⟨S, hS, hs⟩ := exists_subset_card_eq (show L ≤ E.card by omega)
    refine mem_biUnion.mpr ⟨y, mem_univ _, mem_biUnion.mpr ⟨S,
      mem_powersetCard.mpr ⟨subset_univ _, hs⟩,
      mem_filter.mpr ⟨mem_univ _, fun j ↦ Hamming.mem_ball.mpr (mem_filter.mp (hS j.property)).2⟩⟩⟩
  have count : (badMatrices h n e L).card ≤ ∑ y : Fin n → F, ∑ S ∈ D, (event h y e S).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg Q)).trans
  push_cast
  simp_rw [sum_div]
  have hS (y : Fin n → F) (S : Finset J) (hs : S ∈ D) : ((event h y e S).card : ℝ) / Q = b := by
    have hc := (mem_powersetCard.mp hs).2
    rw [event_prob _ _ _ _ (hi S hc), Hamming.card_ball, hc, Fintype.card_fin]
  change (∑ y : Fin n → F, ∑ S ∈ D, ((event h y e S).card : ℝ) / Q) ≤ _
  rw [sum_congr rfl fun y _ ↦ sum_congr rfl fun S hs ↦ hS y S hs]
  simp [D, b, V, mul_assoc, ← sum_div]

open Real MathlibExt.InformationTheory.HammingBallVolume

/-- **Entropy specialization of the pseudolinear list bound.**
Choose one column in $F^r$ for each of $M>0$ ordinary labels, over a finite field $F$ of size
$q$ with decidable equality. An extra label always encodes to zero. Fix $L\ge1$ and assume
every $L$ distinct ordinary columns are linearly independent. For block length $n$,
$0\le\rho\le1-1/q$ and real $g$, suppose $\log_q M\le n(1-H_q(\rho)-1/L-g)$, with $H_q$ the
base-$q$ entropy function. Under a uniform $n$-by-$r$ matrix the probability of more than $L$
labels in any radius-$\lfloor\rho n\rfloor$ ball is at most $q^{-gnL}$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.11(3), p. 154 asks for near-capacity list decoding
for sufficiently large lengths. Here an upper bound on $\log_q M/n$ for supplied columns gives
failure at most $q^{-gnL}$, exponentially small when $g>0$; this is not the printed rate
inequality. -/
theorem bad_fraction_le_rpow [Fintype F] [DecidableEq F] [Fintype J] [Nonempty J]
    (h : J → Fin r → F) (n L : ℕ) (hL : 0 < L)
    (hi : ∀ S : Finset J, S.card = L → LinearIndependent F (fun j : S ↦ h j))
    {ρ γ : ℝ} (hρ : ρ ∈ Set.Icc 0 (1 - 1 / (Fintype.card F : ℝ)))
    (hR : log (Fintype.card J) ≤
      (1 - qaryEntropy (Fintype.card F) ρ / log (Fintype.card F) - 1 / L - γ) * n *
        log (Fintype.card F)) :
    ((badMatrices h n ⌊ρ * n⌋₊ L).card : ℝ) / Fintype.card (Matrix (Fin n) (Fin r) F) ≤
      (Fintype.card F : ℝ) ^ (-(γ * n * L)) := by
  let q := Fintype.card F
  let M := Fintype.card J
  let H := qaryEntropy q ρ
  let e := ⌊ρ * n⌋₊
  let V : ℝ := (∑ i ∈ range (e + 1), n.choose i * (q - 1) ^ i : ℕ)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hl : 0 < log (q : ℝ) := log_pos (by exact_mod_cast hq)
  have hM : (0 : ℝ) < M := by exact_mod_cast Fintype.card_pos (α := J)
  have hden : exp (n * log q) = (q : ℝ) ^ n := by rw [exp_nat_mul, exp_log hq₀]
  have hv : V ≤ exp (n * H) := sum_choose_mul_pow_le_exp hq hρ.1 hρ.2
    (Nat.floor_le (mul_nonneg hρ.1 (Nat.cast_nonneg _)))
  have hchoose : (M.choose L : ℝ) ≤ (M : ℝ) ^ L := by exact_mod_cast Nat.choose_le_pow M L
  refine (bad_fraction_le h n e L hi).trans ?_
  change (q : ℝ) ^ n * M.choose L * (V / (q : ℝ) ^ n) ^ L ≤ _
  have hV : 0 ≤ V := Nat.cast_nonneg _
  calc _ ≤ (q : ℝ) ^ n * (M : ℝ) ^ L * (exp (n * H) / (q : ℝ) ^ n) ^ L := by gcongr
       _ = exp (n * log q + L * log M + L * (n * H - n * log q)) := by
         rw [exp_add, exp_add, exp_natCast_mul L (log (M : ℝ)), exp_log hM,
           exp_natCast_mul L (n * H - n * log q), exp_sub, hden]
       _ ≤ _ := by
         rw [rpow_def_of_pos hq₀]
         apply exp_le_exp.mpr
         change log (M : ℝ) ≤ (1 - H / log q - 1 / L - γ) * n * log q at hR
         have hR' := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg L)
         have hl' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
         field_simp [hl.ne', hl'] at hR' ⊢; nlinarith

end MathlibExt.Combinatorics.Coding.PseudolinearCodeLists
