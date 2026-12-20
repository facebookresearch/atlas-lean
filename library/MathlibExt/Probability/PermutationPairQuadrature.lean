/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Integrating a square table along a random matching

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp. 68–69.
Vadhan gives an independent oracle-average estimator and later a pairwise-independent bound. Exact
variance for sampling by a permutation is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PermutationPairQuadrature
open Finset Equiv
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private lemma shiftTwo (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) :
    ∃ e : Perm I, e a = c ∧ e b = d := by
  classical
  let t := Equiv.swap a c
  have h : t b ≠ c := by
    rw [← show t a = c from Equiv.swap_apply_left ..]; exact t.injective.ne ab.symm
  refine ⟨t.trans (Equiv.swap (t b) d),?_,by simp [t]⟩
  simp only [Equiv.trans_apply,t,Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne h.symm cd

/-- **One- and two-cell inclusion counts.** A uniformly chosen permutation on $N$ labels
hits any given cell with probability $1/N$. Two specified cells in different rows and columns
have joint probability $1/(N(N-1))$. The identities use counts multiplied by denominators
and do not divide in degenerate cases. The two-cell conclusion requires distinct rows and
columns and therefore has no instances when $N<2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp.
68–69. The source discusses random queries to a population. These inclusion counts are for a
random matching rather than independent queries. -/
theorem counts (i a : I) :
    let N := Fintype.card I; let M := Fintype.card (Perm I)
    N * #{σ : Perm I | σ i=a} = M ∧ ∀ j b, i ≠ j → a ≠ b →
      N*(N-1)*#{σ : Perm I | σ i=a ∧ σ j=b} = M := by
  intro N M
  have first (u v : I) : #{σ : Perm I | σ i=u} = #{σ : Perm I | σ i=v} := by
    apply card_equiv (Equiv.mulLeft (Equiv.swap u v)); intro σ; simp [Equiv.swap_apply_eq_iff]
  have sum1 : (∑ u, #{σ : Perm I | σ i=u}) = M := by
    simpa only [sum_const,one_nsmul,smul_eq_mul,mul_one,card_univ,Nat.cast_id] using
      sum_fiberwise univ (fun σ : Perm I ↦ σ i) (fun _ ↦ (1:ℕ))
  have one : N * #{σ : Perm I | σ i=a} = M := by
    rw [sum_congr rfl (fun u _ ↦ first u a),sum_const] at sum1; exact sum1
  refine ⟨one,?_⟩; intro j b ij ab
  let C := fun u v ↦ #{σ : Perm I | σ i=u ∧ σ j=v}
  have same (z : I) (az : a ≠ z) : C a z = C a b := by
    obtain ⟨e,ea,ez⟩ := shiftTwo a z a b az ab; apply card_equiv (Equiv.mulLeft e); intro σ
    simp only [mem_filter,mem_univ,true_and,Equiv.coe_mulLeft,Perm.mul_apply]
    constructor <;> rintro ⟨h,k⟩
    · simp [h,k,ea,ez]
    · exact ⟨e.injective (h.trans ea.symm),e.injective (k.trans ez.symm)⟩
  have sum2 : (∑ z ∈ univ.erase a, C a z) = #{σ : Perm I | σ i=a} := by
    simp only [C,card_filter]; rw [sum_comm]; apply sum_congr rfl; intro σ _
    by_cases h : σ i=a
    · have ne : σ j ≠ a := by rw [← h]; exact σ.injective.ne ij.symm
      simp [h,ne]
    · simp [h]
  have e : (∑ z ∈ univ.erase a, C a z) = (N-1)*C a b := by
    calc _ = ∑ _z ∈ univ.erase a, C a b := sum_congr rfl fun z hz ↦ same z (ne_of_mem_erase hz).symm
         _ = _ := by simp [N]
  rw [Nat.mul_assoc,← e,sum2]; exact one

/-- **Exact risk after removing row and column effects.** Let a finite square table have at
least two rows. Write each cell as a grand mean, one row effect, one column effect, and an
interaction whose row and column totals vanish. Assume each main effect has total zero. On a
uniformly sampled permutation, the mean of the matched cells is unbiased for the grand mean.
Its squared error, averaged over permutations, equals the interaction sum of squares divided
by $N^2(N-1)$. Zero interaction gives exact quadrature on every draw.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp.
68–69. The source studies independent or pairwise independent oracle samples. The permutation
risk and cancellation of main effects are derived here. -/
theorem risk (g : ℝ) (a b : I → ℝ) (v : I → I → ℝ) (n : 2 ≤ Fintype.card I)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hr : ∀ i, ∑ j, v i j = 0)
    (hc : ∀ j, ∑ i, v i j = 0) :
    let N : ℝ := Fintype.card I; let M : ℝ := Fintype.card (Perm I)
    let Z := fun σ : Perm I ↦ (∑ i, (g + a i + b (σ i) + v i (σ i)))/N
    (∑ σ, Z σ)/M = g ∧ (∑ σ, (Z σ-g)^2)/M = (∑ i, ∑ j, (v i j)^2)/(N^2*(N-1)) := by
  intro N M Z; have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast n
  have hM : 0 < M := by dsimp [M]; positivity
  let W := fun σ : Perm I ↦ ∑ i, v i (σ i)
  have dec (σ : Perm I) : Z σ = g + W σ/N := by
    dsimp [Z,W]
    simp only [sum_add_distrib,ha,Equiv.sum_comp σ b,hb,add_zero,sum_const,card_univ,nsmul_eq_mul]
    change (N*g + _)/N = _; field_simp
  have single (i : I) (f : I → ℝ) : (∑ σ : Perm I, f (σ i)) = (M/N)*∑ j, f j := by
    rw [← sum_fiberwise univ (fun σ : Perm I ↦ σ i) (fun σ ↦ f (σ i)),mul_sum]
    apply sum_congr rfl; intro j _
    have eq : (∑ σ : Perm I with σ i=j, f (σ i)) =
        ∑ _σ ∈ univ.filter (fun σ : Perm I ↦ σ i=j), f j :=
      sum_congr rfl fun σ h ↦ by rw [(mem_filter.mp h).2]
    rw [eq,sum_const,nsmul_eq_mul]; congr 1; apply (eq_div_iff (by linarith)).mpr
    have C := (counts i j).1; dsimp [M,N]; rw [mul_comm]; exact_mod_cast C
  have pair (i j : I) (ne : i ≠ j) : (∑ σ : Perm I, v i (σ i)*v j (σ j)) =
      M/(N*(N-1)) * ∑ x, ∑ y ∈ univ.erase x, v i x*v j y := by
    let G := fun σ : Perm I ↦ (σ i,σ j)
    rw [← sum_fiberwise univ G (fun σ ↦ v i (σ i)*v j (σ j)),Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl; intro x _; rw [mul_sum,← sum_erase_add univ _ (mem_univ x)]
    have none : univ.filter (fun σ ↦ G σ = (x,x)) = ∅ := filter_eq_empty_iff.mpr fun σ _ h ↦
      ne (σ.injective ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
    rw [none,sum_empty,add_zero]; apply sum_congr rfl; intro y hy
    have eq : (∑ σ with G σ=(x,y), v i (σ i)*v j (σ j)) =
        ∑ _σ ∈ univ.filter (fun σ ↦ G σ=(x,y)), v i x*v j y := by
      apply sum_congr rfl; intro σ hs; obtain ⟨h,k⟩ := Prod.mk.inj ((mem_filter.mp hs).2); rw [h,k]
    rw [eq,sum_const,nsmul_eq_mul]; congr 1
    have C := (counts i x).2 j y ne (ne_of_mem_erase hy).symm
    have H : N*(N-1)*(#{σ : Perm I | σ i=x ∧ σ j=y} : ℝ) = M := by
      have Hsum := congrArg (fun k : ℕ ↦ (k : ℝ)) C
      simpa only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ Fintype.card I by omega),Nat.cast_one,N,M]
        using Hsum
    have E : univ.filter (fun σ ↦ G σ=(x,y)) = univ.filter (fun σ : Perm I ↦ σ i=x ∧ σ j=y) := by
      ext; simp [G]
    rw [E]; apply (eq_div_iff (by nlinarith)).mpr; linarith
  have rest (i x : I) : ∑ j ∈ univ.erase x, v i j = -v i x := by
    have e := sum_erase_add univ (v i) (mem_univ x); rw [hr] at e; linarith
  have cols (j x : I) : ∑ i ∈ univ.erase j, v i x = -v j x := by
    have e := sum_erase_add univ (v · x) (mem_univ j); rw [hc] at e; linarith
  have off (i j : I) (ne : i ≠ j) : (∑ σ : Perm I, v i (σ i)*v j (σ j)) =
      -(M/(N*(N-1))) * ∑ x, v i x*v j x := by
    rw [pair i j ne]; simp_rw [← mul_sum,rest,mul_neg,sum_neg_distrib]; ring
  have mean : ∑ σ, W σ = 0 := by
    dsimp [W]; rw [sum_comm]; simp_rw [single,hr,mul_zero,sum_const_zero]
  have sq : (∑ σ, (W σ)^2) = (M/N + M/(N*(N-1))) * ∑ i, ∑ x, (v i x)^2 := by
    dsimp [W]; simp_rw [pow_two,sum_mul_sum]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro i _
    rw [sum_comm,← sum_erase_add univ _ (mem_univ i)]
    have sub : (∑ j ∈ univ.erase i, ∑ σ : Perm I, v i (σ i)*v j (σ j)) =
        M/(N*(N-1)) * ∑ x, v i x*v i x := by
      rw [sum_congr rfl (fun j hj ↦ off i j (ne_of_mem_erase hj).symm),← mul_sum,
        sum_comm]
      simp_rw [← mul_sum,cols,mul_neg,sum_neg_distrib]; ring
    rw [sub,single i (fun x ↦ v i x*v i x)]; ring
  simp_rw [dec]; constructor
  · rw [sum_add_distrib,← sum_div,mean,zero_div,add_zero,sum_const,card_univ,nsmul_eq_mul]
    change M*g/M=g; field_simp
  · simp only [add_sub_cancel_left,div_pow,← sum_div,sq]
    field_simp [show N-1 ≠ 0 by linarith]; ring

end MathlibExt.Probability.PermutationPairQuadrature
