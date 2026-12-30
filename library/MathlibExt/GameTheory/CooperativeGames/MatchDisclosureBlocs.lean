/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # What anonymous project-merger disclosures reveal about a matching grant -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MatchDisclosureBlocs
open Finset

/-- **Public statistics for a project supported by two anonymous donors.** For real
nonnegative contributions $a,b$, quadratic matching supplies a grant of twice their
geometric mean. The public figures are private funding in total and the square of the
grant. These statistics ignore the donor names. When projects merge, each donor's
contributions are added before the public statistics are computed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares individual
and joint value. The anonymous disclosures for matching funds are defined here. -/
def figures (a b : ℝ) : ℝ × ℝ := (a + b, 4 * a * b)

/-- **Merger disclosures join donor identities within blocs but not between them.**
Take finitely many blocs, possibly none, each listing the same finite set of projects.
Each bloc has a designated anchor whose two nonnegative contributions differ. Publish
each project's two figures and the figures for its merger with its own anchor (adding
the anchor twice for its self-merger). Compare all nonnegative two-donor ledgers that
fit these reports. Their possible squared grants upon pooling everything are total
funding squared minus the square of a signed sum of bloc imbalances. Each imbalance
is the difference of the two donor totals in its bloc; either sign can be chosen in
each bloc independently. The pooled grant is determined precisely when at most one
bloc has unequal donor totals. Individual anonymous reports alone do not link names.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, involves joint value.
The linked disclosures and their remaining ambiguity are analyzed here. -/
theorem pooled {I J : Type*} [Fintype I] [Fintype J] (o : I → J) (a b : I → J → ℝ)
    (cash : ∀ i j, 0 ≤ a i j ∧ 0 ≤ b i j) (anchor : ∀ i, a i (o i) ≠ b i (o i)) :
    let balance := fun i => ∑ j, (a i j - b i j)
    let T := ∑ i,∑ j, (a i j + b i j)
    let possible := fun g : ℝ => ∃ A B : I → J → ℝ, (∀ i j, 0≤A i j ∧ 0≤B i j) ∧
      (∀ i j, figures (A i j) (B i j)=figures (a i j) (b i j) ∧
        figures (A i j + A i (o i)) (B i j + B i (o i))=
          figures (a i j + a i (o i)) (b i j + b i (o i))) ∧
      (figures (∑ i,∑ j, A i j) (∑ i,∑ j, B i j)).2=g
    (∀ g, possible g ↔ ∃ signs : I → Bool,
      g=T ^ 2 - (∑ i, if signs i then balance i else -balance i) ^ 2) ∧
      ((∃! g, possible g) ↔ ∀ i j, balance i≠0 → balance j≠0 → i=j) := by
  classical
  intro bal T poss
  have swap u v : figures v u=figures u v := by unfold figures; congr 1 <;> ring
  have identify u v U V (e : figures u v=figures U V) : u - v=U - V ∨ u - v=-(U - V) := by
    have s := congrArg Prod.fst e; have p := congrArg Prod.snd e; dsimp [figures] at s p
    have z : (u - v) ^ 2=(U - V) ^ 2 := by linear_combination (u + v + U + V) * s - p
    exact sq_eq_sq_iff_eq_or_eq_neg.mp z
  have value (A B : I → J → ℝ) (sg : I → Bool)
      (tot : ∀ i j, A i j + B i j=a i j + b i j)
      (dif : ∀ i j, A i j - B i j=if sg i then a i j - b i j else -(a i j - b i j)) :
      (figures (∑ i,∑ j, A i j) (∑ i,∑ j, B i j)).2=
        T ^ 2 - (∑ i, if sg i then bal i else -bal i) ^ 2 := by
    have st : (∑ i,∑ j, A i j) + (∑ i,∑ j, B i j)=T := by
      dsimp [T]; simp only [← tot, sum_add_distrib]
    have sd : (∑ i,∑ j, A i j) - (∑ i,∑ j, B i j)=∑ i, if sg i then bal i else -bal i := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [← sum_sub_distrib]
      simp_rw [dif]; dsimp [bal]; cases sg i <;> simp
    rw [← st,← sd]; dsimp [figures]; ring
  have char g : poss g ↔ ∃ sg : I → Bool, g=T ^ 2 - (∑ i, if sg i then bal i else -bal i) ^ 2 := by
    constructor
    · rintro ⟨A, B, _, report, rfl⟩
      let sg := fun i => decide (A i (o i) - B i (o i)=a i (o i) - b i (o i))
      refine ⟨sg, value A B sg (fun i j => congrArg Prod.fst (report i j).1) ?_⟩
      intro i j; have e := identify _ _ _ _ (report i j).1
      have f := identify _ _ _ _ (report i j).2
      have h := identify _ _ _ _ (report i (o i)).1
      have ne := anchor i; dsimp [sg]; simp only [decide_eq_true_eq]; split_ifs with z
      · rcases e with e|e <;> rcases f with f|f <;>
          first | assumption | linarith | exfalso; apply ne; linarith
      · have t := h.resolve_left z; rcases e with e|e <;> rcases f with f|f <;>
          first | assumption | linarith | exfalso; apply ne; linarith
    · rintro ⟨sg, rfl⟩
      let A := fun i j => if sg i then a i j else b i j
      let B := fun i j => if sg i then b i j else a i j
      refine ⟨A, B, ?_, ?_, value A B sg ?_ ?_⟩
      · intro i j; dsimp [A, B]; cases sg i <;> simp [cash]
      · intro i j; dsimp [A, B]; cases sg i <;>
          simp only [Bool.false_eq_true,↓reduceIte, swap (a i j) (b i j),
          swap (a i j + a i (o i)) (b i j + b i (o i)), and_self]
      · intro i j; dsimp [A, B]; cases sg i <;> simp [add_comm]
      · intro i j; dsimp [A, B]; cases sg i <;> simp
  refine ⟨char, ?_⟩; constructor
  · rintro ⟨v, _, unique⟩ i j ni nj; by_contra neq
    let S := ∑ t,|bal t|; let F := fun (k : I) => if k=i then -|bal k| else |bal k|
    have rep (f : I → ℝ) (hf : ∀ t, f t=bal t ∨ f t= -bal t) : poss (T ^ 2 - (∑ t, f t) ^ 2) := by
      apply (char _).2; refine ⟨fun t => decide (f t=bal t), ?_⟩
      congr 2; apply sum_congr rfl; intro t _; simp only [decide_eq_true_eq]; split_ifs with h
      · exact h
      · exact (hf t).resolve_left h
    have ab t : |bal t|=bal t ∨ |bal t|= -bal t := abs_choice _
    have one := unique _ (rep _ ab)
    have two := unique _ (rep F (by
      intro t; dsimp [F]; split_ifs <;> rcases ab t with e|e <;> simp [e]))
    have drop : (∑ t, F t)=S - 2*|bal i| := by
      dsimp [F, S]; rw [← sum_erase_add _ _ (mem_univ i),
        ← sum_erase_add _ (fun t => |bal t|) (mem_univ i)]
      simp only [ite_true, eq_self]; have z := sum_congr (s₁ := univ.erase i) rfl
        (fun t ht => ite_eq_right (ne_of_mem_erase ht) :
          ∀ t ∈ univ.erase i, (if t=i then -|bal t| else |bal t|)=|bal t|)
      rw [z]; ring
    have more : |bal i|<S := by
      dsimp [S]; rw [← sum_erase_add _ _ (mem_univ i)]; have hi := abs_pos.mpr nj
      have ge := single_le_sum (f := fun t => |bal t|) (fun t _ => abs_nonneg (bal t))
        (mem_erase.mpr ⟨Ne.symm neq, mem_univ j⟩); linarith
    rw [drop] at two; change T ^ 2 - S ^ 2=v at one
    nlinarith only [one, two, mul_pos (abs_pos.mpr ni) (sub_pos.mpr more)]
  · intro atMost; let g := T ^ 2 - (∑ i, bal i) ^ 2
    refine ⟨g, (char _).2 ⟨fun _ => true, by simp [g]⟩, ?_⟩
    intro w ok; obtain ⟨sg, rfl⟩ := (char w).1 ok
    by_cases none : ∀ i, bal i=0
    · simp [g, none]
    · push Not at none; obtain ⟨i, live⟩ := none
      have z j (h : j≠i) : bal j=0 := by by_contra nh; exact h (atMost j i nh live)
      have cut (f : I → ℝ) (hf : ∀ j, j≠i → f j=0) : ∑ j, f j=f i := by
        apply sum_eq_single i
        · intro j _ ne; exact hf j ne
        · simp
      dsimp [g]; rw [cut _ (by intro j h; simp [z j h]), cut bal z]; cases sg i <;> simp

end MathlibExt.GameTheory.MatchDisclosureBlocs
