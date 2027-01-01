/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # A local incentive audit can miss the need for exceptional inspection shifts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedAuditException
open Finset

/-- **Detection probabilities under routine and exceptional inspection shifts.** A
routine shift at label $i$ visits $A_i,B_i$. Its probability is $r_i$. An exceptional
shift starting at $i$ has probability $s_i$. The exceptional shifts visiting $A_i$
start at $i$ and at its predecessor $p(i)$. These starts are distinct if $p(i) \ne i$;
at a fixed point the shift counts only once. Draw one shift from the distribution $(r,s)$.
For a worker with cost $c\in[0,1]$ and unit loss on detected shirking, work is weakly
optimal if and only if the detection probability is at least $c$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, compares effort choices.
The paired shifts and individual inspection incentives are defined here. -/
def cover {I : Type*} [DecidableEq I] (p : Equiv.Perm I) (r s : I → ℝ) (i : I) :=
  (r i + s i + (if p i=i then 0 else s (p i)), r i)

/-- **Every relaxation omitting one first-class worker hides an unavoidable
exception budget.** Assume the predecessor permutation has no fixed points. For two
classes of equal size $N≥2$, the costs are $2/(2N-1)$ and $1/(2N-1)$ respectively.
All workers in the second class and *all but any one* in the first can be induced to
work with no exceptional shifts. Supporting the whole roster requires an exceptional
fraction of at least $1/(2N-1)$. That exact rate is attainable. At a least-exception
policy the exception start probabilities determine every routine shift uniquely. Indeed
*every* distribution of the required exception mass extends to a unique optimal policy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, concerns costly work.
The obstruction to inferring full feasibility from smaller tests is proved here. -/
theorem roster {I : Type*} [Fintype I] [DecidableEq I] (p : Equiv.Perm I)
    (many : 2 ≤ Fintype.card I) (distinct : ∀ i, p i ≠ i) :
    let N : ℝ := Fintype.card I; let t := 1 / (2 * N - 1)
    let legal := fun r s : I → ℝ => (∀ i, 0≤r i ∧ 0≤s i) ∧ (∑ i, r i) + (∑ i, s i)=1
    let willing := fun r s i => 2 * t≤(cover p r s i).1
    let second := fun r s => ∀ i, t≤(cover p r s i).2
    let full := fun r s => legal r s ∧ second r s ∧ ∀ i, willing r s i
    (∀ j,∃ r, legal r (fun _ => 0) ∧ second r (fun _ => 0) ∧ ∀ i, i≠j → willing r (fun _ => 0) i) ∧
      IsLeast {b | ∃ r s, full r s ∧ (∑ i, s i)=b} t ∧
      ∀ r s, (∀ i, 0≤s i) → (∑ i, s i)=t → (full r s ↔
        ∀ i, r i=2 * t - (s i + s (p i))) := by
  classical
  intro N t legal willing second full
  have big : (2 : ℝ)≤N := by dsimp [N]; exact_mod_cast many
  have np : 0<N := by linarith
  have den : 0<2 * N - 1 := by linarith
  have tp : 0<t := one_div_pos.mpr den
  have id : t * (2 * N - 1)=1 := div_mul_cancel₀ _ den.ne'
  have sumA r s (h : legal r s) : (∑ i, (cover p r s i).1)=1+∑ i, s i := by
    simp only [cover, distinct, ite_false]
    rw [sum_add_distrib, sum_add_distrib, h.2, p.sum_comp]; simp
  have sumC (x : ℝ) : (∑ _i : I, x)=N * x := by simp [N]
  refine ⟨?_,⟨?_, ?_⟩, ?_⟩
  · intro j; let r := fun i : I => 2 * t - (if i=j then t else 0)
    have small i : t≤r i := by dsimp [r]; split_ifs <;> linarith only [tp]
    refine ⟨r,⟨fun i => ⟨tp.le.trans (small _), le_rfl⟩, ?_⟩, small, ?_⟩
    · dsimp [r]; rw [sum_sub_distrib, sumC]; simp; linarith only [id]
    · intro i ne; dsimp [willing, cover, r]; simp [ne]
  · let s := fun _ : I => t / N; let r := fun _ : I => (1 - t) / N
    have one : t<1 := (div_lt_one den).2 (by linarith only [big])
    have ss : (∑ i, s i)=t := by dsimp [s]; rw [sumC, mul_div_cancel₀ _ np.ne']
    have rr : (∑ i, r i)=1 - t := by dsimp [r]; rw [sumC, mul_div_cancel₀ _ np.ne']
    refine ⟨r, s,⟨⟨fun _ => ⟨div_nonneg (by linarith only [one]) np.le, (div_pos tp np).le⟩,
      by rw [rr, ss]; ring⟩, ?_, ?_⟩, ss⟩
    · intro i; change t≤(1 - t) / N; apply (le_div_iff₀ np).2
      nlinarith only [id, mul_nonneg tp.le (sub_nonneg.mpr big)]
    · intro i; dsimp only [willing, cover]; rw [ite_eq_right (distinct i)]
      change 2 * t≤(1 - t) / N + t / N + t / N; rw [← add_div,← add_div]
      apply (le_div_iff₀ np).2; linarith only [id]
  · rintro z ⟨r, s, h, rfl⟩; have sum := sum_le_sum (s := univ) (fun i _ => h.2.2 i)
    change (∑ _i : I, 2 * t)≤∑ i, (cover p r s i).1 at sum
    rw [sumC, sumA _ _ h.1] at sum; linarith only [sum, id]
  · intro r s nn tight; constructor
    · intro h i; have eq : (∑ _i : I, 2 * t)=∑ i, (cover p r s i).1 := by
        rw [sumC, sumA _ _ h.1, tight]; linarith only [id]
      have v := (sum_eq_sum_iff_of_le (fun j _ => h.2.2 j)).1 eq i (mem_univ i)
      dsimp only [cover] at v; rw [ite_eq_right (distinct i)] at v
      linarith only [v]
    · intro rform
      have bOK i : t≤r i := by
        have bound : (∑ j ∈ ({i, p i} : Finset I), s j)≤∑ j, s j :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)
        rw [sum_pair (Ne.symm (distinct i)), tight] at bound
        linarith only [bound, rform i]
      have perm : (∑ i, s (p i))=∑ i, s i := by rw [p.sum_comp]; simp
      refine ⟨⟨fun i => ⟨tp.le.trans (bOK i), nn i⟩, ?_⟩, bOK, ?_⟩
      · simp_rw [rform]; rw [sum_sub_distrib, sum_add_distrib, perm, sumC, tight]
        linarith only [id]
      · intro i; dsimp only [willing, cover]; rw [ite_eq_right (distinct i), rform]; linarith

end MathlibExt.GameTheory.PairedAuditException
