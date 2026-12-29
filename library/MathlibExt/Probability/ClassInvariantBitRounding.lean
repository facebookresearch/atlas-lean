/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Deterministic bit extraction under class symmetry

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, pp. 167–168; Definition 6.2, p. 169. Vadhan defines deterministic
extraction for a class of sources and gives biased-coin context. The exact minimax error for
arbitrary class-constant laws and compulsory binary output is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClassInvariantBitRounding
open Finset
variable {J : Type*} [Fintype J] [Nonempty J]

/-- **Bias of a binary decision on one class.** For natural numbers $k$ and $n$, the bias is
the absolute deviation $|k/n-1/2|$ of $k/n$ from one half, where $k/0$ is read as $0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, pp. 167–168; Definition 6.2, p. 169. Vadhan defines deterministic
extraction and statistical distance. This finite-class bias is the local objective. -/
noncomputable def bias (k n : ℕ) : ℝ := |(k:ℝ)/n-1/2|

/-- **Parity cost for one whole class.** If a nonempty class has $n$ elements, its least
possible binary bias without discarding outcomes is $(n\bmod 2)/(2n)$. Flooring half its
size attains the bound. Every deterministic choice is subject to it because the imbalance
between the two counts has the same parity as $n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, pp. 167–168; Definition 6.2, p. 169. The source's extraction framework
allows different source classes. The exact compulsory-output parity penalty is derived here. -/
theorem parity (n : ℕ) (hn : 0 < n) (k : ℕ) :
    bias (n/2) n = (n%2 : ℕ)/(2*n:ℝ) ∧ (n%2 : ℕ)/(2*n:ℝ) ≤ bias k n := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have e (q : ℕ) : bias q n = |2*(q:ℝ)-n|/(2*n) := by
    unfold bias; have eq : (q:ℝ)/n-1/2 = (2*q-n)/(2*n) := by field_simp
    rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*n)]
  rw [e,e]; have id : (2:ℝ)*((n/2 : ℕ):ℝ)+(n%2:ℕ)=n := by
    exact_mod_cast (show 2*(n/2)+n%2=n by omega)
  have lo : (0:ℝ) ≤ (n%2:ℕ) := by positivity
  have neg : 2*((n/2 : ℕ):ℝ)-(n:ℝ) = -(n%2:ℕ) := by linarith
  constructor
  · rw [neg,abs_neg,abs_of_nonneg lo]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases l : 2*k ≤ n
    · have h : (2:ℝ)*k ≤ n := by exact_mod_cast l
      rw [abs_of_nonpos (sub_nonpos.mpr h)]; have z : 2*k+n%2 ≤ n := by omega
      have zz : (2:ℝ)*k+(n%2:ℕ) ≤ n := by exact_mod_cast z
      linarith
    · have h : (n:ℝ) ≤ 2*k := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge l))
      rw [abs_of_nonneg (sub_nonneg.mpr h)]; have z : n+n%2 ≤ 2*k := by omega
      have zz : (n:ℝ)+(n%2:ℕ) ≤ 2*k := by exact_mod_cast z
      linarith

/-- **Worst class mixture for a fixed rule.** Index finitely many nonempty classes by their
sizes and their counts of one outputs. If class masses are arbitrary and each conditional law
is uniform, the worst output bias is the largest local bias, attained by concentrating on a
single class. This permits classes of unequal sizes and both signs of deviation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, pp. 167–168; Definition 6.2, p. 169. Definition 6.1 uses worst error over
a source family. The precise extremizer for this class-mixture family is derived here. -/
theorem worst (n k : J → ℕ) :
    let E := fun w : J → ℝ ↦ |(∑ j, w j*((k j:ℝ)/n j))-1/2|
    IsGreatest {e | ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j)=1 ∧ e=E w}
      (univ.sup' univ_nonempty (fun j ↦ bias (k j) (n j))) := by
  classical
  intro E; obtain ⟨j,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun j ↦ bias (k j) (n j))
  refine ⟨⟨fun i ↦ if i=j then 1 else 0,fun i ↦ by by_cases e : i=j <;> simp [e],by simp,?_⟩,?_⟩
  · rw [hi]; simp [E,bias,ite_mul]
  · rintro _ ⟨w,nn,unit,rfl⟩
    have e : E w = |∑ j,w j*((k j:ℝ)/n j-1/2)| := by
      simp_rw [mul_sub,sum_sub_distrib,← sum_mul,unit,one_mul]; rfl
    rw [e]; apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ i,w i*(univ.sup' univ_nonempty (fun j ↦ bias (k j) (n j))) := by
           apply sum_le_sum; intro i _; rw [abs_mul,abs_of_nonneg (nn i)]
           exact mul_le_mul_of_nonneg_left (le_sup' (fun j ↦ bias (k j) (n j)) (mem_univ i)) (nn i)
         _ = _ := by rw [← sum_mul,unit,one_mul]

open Classical in
/-- **Minimax rule across an arbitrary finite partition.** Let $J$ be a nonempty finite index
set and, for each $j$, let $X_j$ be a nonempty finite class of size $n_j$. A rule $f$ sends each
member of each class to a bit, so an input is a class together with one of its members. The loss
of $f$ is the largest per-class bias $\max_j|k_j/n_j-1/2|$, where $k_j$ counts the members of
$X_j$ that $f$ sends to one. Let $v=\max_j (n_j\bmod 2)/(2n_j)$. Then some rule has loss $v$,
every rule has loss at least $v$, and $v=0$ exactly when every $n_j$ is even. See `worst` for
the largest per-class bias as the worst bias over class-uniform mixtures.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, pp. 167–168; Definition 6.2, p. 169. The source discusses extraction from
unknown biases. This minimax value of the largest per-class bias and its exact-fairness test are
proved here. -/
theorem minimax (X : J → Type*) [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)] :
    let n := fun j ↦ Fintype.card (X j)
    let loss := fun f : (j : J) → X j → Bool ↦
      univ.sup' univ_nonempty fun j ↦ bias (#{x | f j x=true}) (n j)
    let v := univ.sup' univ_nonempty fun j ↦ ((n j%2 : ℕ):ℝ)/(2*n j)
    IsLeast (Set.range loss) v ∧ (v=0 ↔ ∀ j, n j%2=0) := by
  classical
  intro n loss v
  have pos j : 0<n j := Fintype.card_pos
  have lb f : v ≤ loss f := by
    apply sup'_le; intro j _
    exact ((parity (n j) (pos j) _).2).trans
      (le_sup' (fun i ↦ bias (#{x : X i | f i x=true}) (n i)) (mem_univ j))
  have ex j : ∃ S : Finset (X j), S.card=n j/2 := by
    obtain ⟨S,_,h⟩ := (univ : Finset (X j)).exists_subset_card_eq (n := n j/2) (by simp [n]; omega)
    exact ⟨S,h⟩
  -- A half-sized subset in every class attains every per-class minimum at once.
  choose S sz using ex; let f := fun j (x : X j) ↦ decide (x ∈ S j)
  have eq j : #{x | f j x=true} = n j/2 := by simp [f,sz]
  have opt : loss f=v := by
    apply congrArg (univ.sup' univ_nonempty); funext j; rw [eq]; exact (parity _ (pos j) 0).1
  refine ⟨⟨⟨f,opt⟩,fun z ⟨g,h⟩ ↦ h ▸ lb g⟩,?_⟩
  constructor
  · intro z j; have l := le_sup' (fun j ↦ ((n j%2:ℕ):ℝ)/(2*n j)) (mem_univ j); change _ ≤ v at l
    rw [z] at l; have P : (0:ℝ) < n j := by exact_mod_cast pos j
    have a := (div_le_iff₀ (by positivity : 0 < (2:ℝ)*n j)).mp l
    simp only [zero_mul] at a; exact Nat.eq_zero_of_le_zero (by exact_mod_cast a)
  · intro h; dsimp only [v]; simp_rw [h]; simp

end MathlibExt.Probability.ClassInvariantBitRounding
