/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Error-robust threshold separation on a line

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, question oracles, p. 163. Vadhan asks about questions answered from either of
two secrets. The single hidden threshold, bounded corruptions and sharp interval design are
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LyingThresholdIntervalPacking
open Finset

/-- **A threshold obligation is secure when its endpoint counts cannot be confused.**
For a hidden position below or above the probe interval, honest affirmative counts
differ by the total multiplicity of probes in it. Use a common baseline of zero for
the lower candidate. Each candidate's reported count can be changed by at most $e$;
confusion is possible exactly if both count-error balls have a common integer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, question oracles, p. 163. Vadhan considers question oracles for hidden
secrets. The single-threshold interval and bounded-lie separation criterion here are defined
independently. -/
def secure (e : ℕ) (m : ℕ → ℕ) (p : ℕ × ℕ) :=
  ¬∃ z : ℕ,z≤e ∧ (∑ j∈Icc p.1 p.2,m j)≤z+e

/-- **The least number of tickets equals $2e+1$ times an attained disjoint packing.**
All required intervals are nonempty and lie in a finite probe line. Choose fixed
nonnegative integer multiplicities, allowing repeated probes. There exists a family
of disjoint required intervals and an equally large set of probe sites such that each
required interval contains at least one of those sites. Repeating each of those sites
$2e+1$ times is optimal against $e$ lies. The same disjoint family has largest possible
cardinality. Both witnesses
can be chosen independently of $e$, including for an empty family of requirements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, question oracles, p. 163. Vadhan discusses ambiguous answers from a
hidden-secret oracle. The sharp lie-resistant design and its disjoint-interval optimality
certificate are derived here. -/
theorem design (n : ℕ) (F : Finset (ℕ × ℕ)) (valid : ∀ p ∈ F, p.1 ≤ p.2 ∧ p.2 < n) :
    let span := fun p : ℕ × ℕ ↦ Icc p.1 p.2
    let pack := fun P : Finset (ℕ × ℕ) ↦ P⊆F ∧ ∀ p∈P,∀ q∈P,p≠q → Disjoint (span p) (span q)
    ∃ P H,pack P ∧ H⊆range n ∧ P.card=H.card ∧ (∀ p∈F,∃ h∈H,h∈span p) ∧
      (∀ Q,pack Q → Q.card≤P.card) ∧ ∀ e : ℕ,
        IsLeast {u | ∃ m : ℕ → ℕ,(∀ p∈F,secure e m p) ∧ u=∑ j∈range n,m j} ((2*e+1)*P.card) := by
  classical
  intro span pack
  have cert (G : Finset (ℕ × ℕ)) (sub : G⊆F) : ∃ P H,P⊆G ∧ H⊆range n ∧ P.card=H.card ∧
      (∀ p∈P,∀ q∈P,p≠q → Disjoint (span p) (span q)) ∧
      (∀ p∈G,∃ j∈H,j∈span p) ∧ ∀ j∈H,∃ p∈P,j∈span p := by
    induction G using Finset.strongInductionOn with
    | _ G ih =>
      by_cases ne : G.Nonempty
      · obtain ⟨p,hp,first⟩ := exists_min_image G Prod.snd ne
        let r := p.2; let K := G.filter (fun q ↦ r<q.1)
        have gone : p∉K := by simp [K,r,hp,not_lt.mpr (valid _ (sub hp)).1]
        have ss : K⊂G := Finset.ssubset_iff_subset_ne.mpr
          ⟨filter_subset ..,by rintro eq; exact gone (eq ▸ hp)⟩
        obtain ⟨P,H,pK,hN,c,dis,hit,used⟩ := ih K ss (fun x h ↦ sub (mem_filter.mp h).1)
        have noP : p∉P := fun h ↦ gone (pK h)
        have right q (hq : q∈P) : r<q.1 := (mem_filter.mp (pK hq)).2
        have noH : r∉H := by
          intro h; obtain ⟨q,hq,hv⟩ := used r h; exact (not_le.mpr (right _ hq)) (mem_Icc.mp hv).1
        have left q (hq : q∈P) : Disjoint (span p) (span q) := by
          apply disjoint_left.mpr; intro i hi hj
          have u := (mem_Icc.mp hi).2; have v := (mem_Icc.mp hj).1
          change i≤r at u; have z := right _ hq; omega
        refine ⟨insert p P,insert r H,insert_subset hp (pK.trans (filter_subset ..)),
          insert_subset (mem_range.mpr (valid _ (sub hp)).2) hN,by simp [noP,noH,c],?_,?_,?_⟩
        · intro i hi j hj diff
          rcases mem_insert.mp hi with u|ui
          · subst i; exact left j ((mem_insert.mp hj).resolve_left diff.symm)
          · rcases mem_insert.mp hj with v|vj
            · subst j; exact (left i ui).symm
            · exact dis i ui j vj diff
        · intro q hq; by_cases qk : r<q.1
          · obtain ⟨v,hv,inq⟩ := hit q (mem_filter.mpr ⟨hq,qk⟩); exact ⟨v,mem_insert_of_mem hv,inq⟩
          · exact ⟨r,mem_insert_self ..,mem_Icc.mpr ⟨le_of_not_gt qk,first _ hq⟩⟩
        · intro j hj; rcases mem_insert.mp hj with rfl|h
          · exact ⟨p,mem_insert_self ..,mem_Icc.mpr ⟨(valid _ (sub hp)).1,le_rfl⟩⟩
          · obtain ⟨q,hq,e⟩ := used j h; exact ⟨q,mem_insert_of_mem hq,e⟩
      · rw [not_nonempty_iff_eq_empty.mp ne]; exact ⟨∅,∅,by simp⟩
  obtain ⟨P,H,sub,rangeH,count,dis,hit,_⟩ := cert F (Subset.rfl)
  have lower (Q : Finset (ℕ × ℕ)) (pq : pack Q) (m : ℕ → ℕ) (c : ℕ)
      (bound : ∀ p∈F,c≤∑ i∈span p,m i) : c*Q.card≤∑ i∈range n,m i := by
    have cut p (hp : p∈Q) : span p⊆range n :=
      fun i hi ↦ mem_range.mpr ((mem_Icc.mp hi).2.trans_lt (valid _ (pq.1 hp)).2)
    have row p (hp : p∈Q) : (∑ i∈span p,m i)=∑ i∈range n,if i∈span p then m i else 0 := by
      rw [←sum_filter]; congr 1; ext i; simp only [mem_filter]
      exact ⟨fun h ↦ ⟨cut p hp h,h⟩,And.right⟩
    have total := sum_le_sum (fun p hp ↦ bound p (pq.1 hp))
    rw [sum_congr rfl row,sum_comm] at total
    simp only [sum_const,nsmul_eq_mul] at total; rw [Nat.mul_comm] at total
    apply total.trans; apply sum_le_sum; intro i _; rw [←sum_filter,sum_const,nsmul_eq_mul]
    have one : (Q.filter (fun p ↦ i∈span p)).card≤1 := by
      apply card_le_one.mpr; intro p hp q hq; by_contra ne
      exact disjoint_left.mp (pq.2 _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1 ne)
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    simpa using Nat.mul_le_mul_right (m i) one
  let plan := fun c (i : ℕ) ↦ if i∈H then c else 0
  have cost c : (∑ i∈range n,plan c i)=H.card*c := by
    dsimp only [plan]; rw [←sum_filter]; simp [filter_mem_eq_inter,inter_eq_right.mpr rangeH]
  have meets c p (hp : p∈F) : c≤∑ i∈span p,plan c i := by
    obtain ⟨h,hH,hin⟩ := hit p hp
    simpa only [plan,ite_eq_left hH] using
      single_le_sum (f:=plan c) (fun _ _ ↦ Nat.zero_le _) hin
  refine ⟨P,H,⟨sub,dis⟩,rangeH,count,hit,?_,?_⟩
  · intro Q hq; have v := lower Q hq (plan 1) 1 (meets 1); simpa [cost,←count] using v
  · intro e; have safe m p : secure e m p ↔ 2*e+1≤∑ j∈span p,m j := by
      dsimp only [secure,span]; constructor
      · intro h; by_contra! l; exact h ⟨e,le_rfl,by omega⟩
      · rintro l ⟨z,h,v⟩; omega
    refine ⟨⟨plan (2*e+1),fun p h ↦ (safe ..).mpr (meets _ p h),by rw [cost,count,Nat.mul_comm]⟩,?_⟩
    rintro u ⟨m,h,rfl⟩; exact lower _ ⟨sub,dis⟩ m _ (fun p hp ↦ (safe ..).mp (h p hp))

end MathlibExt.InformationTheory.LyingThresholdIntervalPacking
