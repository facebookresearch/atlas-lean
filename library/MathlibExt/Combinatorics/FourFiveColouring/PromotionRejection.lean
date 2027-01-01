/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.IncomingPair
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Rejected candidates are counted with the weight of the slots in their *incoming* rows.
There is no restriction on which other flag causes rejection. -/

@[expose] public section

namespace FourFiveColouring

namespace PromotionRejection

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare OutsideSandwich TrackedRows
open GroupedMoment OneRoundMarginal HistoryUnion unitInterval

/- The actual rejection charge is dominated by three witness grades, with the promoted
label itself included as a required activation in every grade. -/
private theorem charge {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H A X : Finset (Label V C)) (hel : Eligible (chart V C).support (system B) M H)
    (hAH : A ⊆ H) (hAX : A ⊆ X) (e : Label V C) (j : ℕ) :
    let s := (chart V C).support
    let J := stratum B M H e j
    let T := slots e M
    let a := load J T (fun _ => (1 : ℝ))
    let N := accepted s (system B) M A
    (∑ U ∈ J, (((T U ∩ A) \ N).card : ℝ)) ≤ ∑ k ∈ ({2,3,4} : Finset ℕ),
      ∑ g ∈ OutsideRescue.part s (system B) M H A X k, a g := by
  classical
  intro s J T a N
  have eq (U : Finset (Label V C)) : (T U ∩ A) \ N = T U ∩ (A \ N) := by ext x; simp [and_assoc]
  simp_rw [eq]
  have h := OutsideRescue.split_rejected s (system B) (fun _ h => uniform B h) M H A X hel hAH hAX a
    (ChargeAssembly.load_nn J T _ (fun _ _ => zero_le_one))
  simpa only [a,← OutsideSandwich.flip,one_mul] using h

/-- **Rejected raw marks in an incoming stratum.** For an eligible matching on $n\geq2$ vertices
with at most $n$ colours, grade $j=0,1$ and $qD\leq1$, independently activate available labels at
$q$. Put $m=(3-j)W$ for $W$ rows and let $P$ be the slot cap. The total rejected slot hits exceed
the sum of logarithmic degree-$k$ cutoffs with budgets $D^{k-1}m q^k,kP$ for $k=2,3,4$ with
probability at most $3n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (e : Label V C) (j : ℕ) (hj : j ≤ 1) (q : I)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let r := SharedAsymptotic.order n
    let J := stratum B M H e j
    let T := slots e M
    let A := fun ω => H ∩ raw ω
    let R := fun ω => A ω \ accepted (chart V C).support (system B) M (A ω)
    let m := ((3 - j : ℕ) : ℝ) * J.card
    let P := (slotCap n j : ℝ)
    let d := (ResidualProfile.D n : ℝ)
    let cut := fun k : ℕ => cutoff k r (d ^ (k - 1) * m * (q : ℝ) ^ k) (k * P)
    mass (atom q) (fun ω => (∑ k ∈ ({2,3,4} : Finset ℕ), cut k) <
      (∑ U ∈ J, ((T U ∩ R ω).card : ℝ))) ≤ 3 / (n : ℝ) ^ 10 := by
  classical
  intro n r J T A R m P d cut
  let a := load J T (fun _ => (1 : ℝ))
  let G : Finset ℕ := {2,3,4}
  let v (k : ℕ) (ω : Label V C → Bool) := ∑ g ∈ OutsideRescue.part (chart V C).support (system B)
    M H (A ω) (raw ω) k, a g
  have total : (∑ g, a g) = m := by
    rw [show (∑ g, a g) = ∑ U ∈ J, ((T U).card : ℝ) from (by simpa only [a,one_mul,inter_univ]
      using (OutsideSandwich.flip J T (fun _ => (1 : ℝ)) univ).symm)]
    calc
      _ = ∑ _U ∈ J, ((3-j : ℕ) : ℝ) := sum_congr rfl fun U h => by
        rw [show (T U).card = _ from slot_card h]
      _ = _ := by simp [m,mul_comm]
  have peak (g : Label V C) : a g ≤ P := by
    simp only [a,load,sum_const,nsmul_eq_mul,mul_one]
    change (((stratum B M H e j).filter fun U => g ∈ slots e M U).card : ℝ) ≤
      (slotCap (Fintype.card V) j : ℝ)
    exact_mod_cast slot_bound B M H hm hk (by omega) e g j (by omega)
  have gtail (k : ℕ) (h : k ∈ G) : mass (atom q) (fun ω => cut k ≤ v k ω) ≤ 1 / (n : ℝ)^10 := by
    simp only [G,mem_insert,mem_singleton] at h
    have hh := OutsideRescue.tail B M H hm hk (by omega) k (by omega) (by omega) a
      (ChargeAssembly.load_nn J T _ (fun _ _ => zero_le_one)) peak (Nat.cast_nonneg _)
      total.le A raw
      (atom q) (fun _ => MeasureTheory.measureReal_nonneg) q.2.1 hs (raw_law q) r
    exact hh.trans (SharedAsymptotic.failure_le hn)
  apply le_trans (DisjointPairEnvelope.union_mass G _ (fun k ω => cut k ≤ v k ω) (atom q)
    (fun _ => MeasureTheory.measureReal_nonneg) (1 / (n : ℝ)^10) ?_ gtail)
  · rw [show G.card = 3 by decide]; push_cast; ring_nf
    exact le_rfl
  · intro ω hb
    have hh := charge B M H (A ω) (raw ω) hel inter_subset_left inter_subset_right e j
    have eq (U : Finset (Label V C)) :
        ((T U ∩ A ω) \ accepted (chart V C).support (system B) M (A ω)) =
        T U ∩ R ω := by ext x; simp [R,and_assoc]
    change (∑ U ∈ J,
      (((T U ∩ A ω) \ accepted (chart V C).support (system B) M (A ω)).card : ℝ)) ≤ _ at hh
    simp_rw [eq] at hh
    by_contra! h
    exact (not_lt_of_ge (hh.trans (sum_le_sum fun k hk => (h k hk).le))) hb

end PromotionRejection

end FourFiveColouring
