/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SurvivalAccounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realized weighted survival in one fixed-history round, with outside loads and both
higher-order corrections. The center is the actual outside linear mean, not an assumed
common hazard for direct neighbours of the root. -/

@[expose] public section

namespace FourFiveColouring

namespace RealizedOutside

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare OutsideSandwich unitInterval
open OneRoundMarginal HistoryUnion GroupedMoment

private theorem mass_repr {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (p : Ω → Prop) [DecidablePred p] :
    mass w p = ∑ ω, if p ω then w ω else 0 := by
  unfold mass
  exact sum_congr rfl fun ω _ => by by_cases h : p ω <;> simp [h]

/-- **Surviving weighted rows in a marked-triangle round.** In an eligible matching history on
$n>0$ vertices with at most $n$ colours, use nonnegative available row weights, rate $q$ and
arbitrary dummy deletions. Suppose the outside row sizes are at most $d_0$, outside column weights
at most $P$, slot loads at most $G$, $qd_0,qd\leq1$ at residual scale $d$, and $P,G,t\geq0$. On
root survival the surviving weight is centred at original weight minus $q$ times total outside
load $U$, with tolerance $t$, lower dummy and higher losses, and upper pair and rejection cutoffs.
Joint failure mass is at most $2\exp(-t^2/(2(qPU+Pt/3)))+6\cdot4^{-r}$. The quotient in the
exponent uses ordinary division when $qPU+Pt/3>0$. If the denominator is zero, in particular
when $P=0$, the quotient is defined to be zero and the bound is $2+6\cdot4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem one_round {V C ι : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (e : Label V C) (J : Finset ι) (T : ι → Finset (Label V C))
    (hT : ∀ i ∈ J, T i ⊆ H) (v : ι → ℝ) (hv : ∀ i ∈ J, 0 ≤ v i) (q : I)
    (Z : (Label V C → Bool) → Finset (Label V C)) (r : ℕ) {t P G : ℝ} (ht : 0 ≤ t)
    (hp : 0 ≤ P) (hg : 0 ≤ G) (d₀ : ℕ) (hs₀ : (q : ℝ) * d₀ ≤ 1)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let d := ResidualProfile.D n
    let s := (chart V C).support
    let C' := system B
    let O := fun i => outside (killers s C' M H) e (T i)
    let a := load J O v
    let b := load J T v
    let W := ∑ i ∈ J, v i
    let U := ∑ g, a g
    let U' := ∑ g ∈ H, b g
    let A := fun ω => H ∩ raw ω
    let N := fun ω => accepted s C' M (A ω)
    let L := fun ω => live s C' M H (N ω) (Z ω)
    let Y := fun ω => ∑ i ∈ J with T i ⊆ L ω, v i
    let du := fun ω => ∑ i ∈ J, v i * ((T i ∩ Z ω).card : ℝ)
    let μ := (q : ℝ) * U
    let pairCut := cutoff 2 r (W * ((q : ℝ) * d₀) ^ 2) P
    let rejCut := fun k : ℕ => cutoff k r ((d : ℝ) ^ (k - 1) * U * (q : ℝ) ^ k) (k * P)
    let lossCut := fun k : ℕ => cutoff (k - 1) r (U' * ((q : ℝ) * d) ^ (k - 1))
      ((U' + G * k * d) / n)
    (∀ i ∈ J, (O i).card ≤ d₀) → (∀ g, a g ≤ P) → (∀ g ∈ H, b g ≤ G) →
    mass (atom q) (fun ω => e ∈ L ω ∧
      (Y ω + du ω < W - μ - t - ∑ k ∈ ({3,4} : Finset ℕ), lossCut k ∨
        W - μ + t + pairCut + (∑ k ∈ ({2,3,4} : Finset ℕ), rejCut k) < Y ω)) ≤
      2 * Real.exp (-(t ^ 2 / (2 * ((q : ℝ) * P * U + P * t / 3)))) + 6 * (1 / 4 : ℝ) ^ r := by
  classical
  intro n d s C' O a b W U U' A N L Y du μ pairCut rejCut lossCut hd₀ maxA maxB
  let X := @raw (Label V C) _
  let lin := fun ω => ∑ g ∈ X ω, a g
  let dbl := fun ω => ∑ i ∈ J, v i * (((O i ∩ X ω).card.choose 2 : ℕ) : ℝ)
  let F := fun k => ResidualProfile.family s C' M H k
  let rej := fun k ω => ∑ g ∈ OutsideRescue.part s C' M H (A ω) (X ω) k, a g
  let loss := fun k ω => count H (HigherCharge.others (F k)) b (X ω)
  have hw (ω : Label V C → Bool) : 0 ≤ atom q ω := MeasureTheory.measureReal_nonneg
  have na : ∀ g, 0 ≤ a g := ChargeAssembly.load_nn J O v hv
  have nb : ∀ g, 0 ≤ b g := ChargeAssembly.load_nn J T v hv
  have hC : ∀ S ∈ C', S.card = 4 := fun _ h => uniform B h
  have hO (i : ι) : O i ⊆ H := by
    intro x hx
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
    simp only [killers,mem_filter] at hy
    exact hy.1
  have lin_eq (ω : Label V C → Bool) : (∑ x ∈ A ω, a x) = lin ω := by
    apply sum_subset (inter_subset_right : A ω ⊆ X ω)
    intro x hx hn
    apply sum_eq_zero
    intro i hi
    exact (hn (mem_inter.mpr ⟨hO i (mem_filter.mp hi).2,hx⟩)).elim
  have dbl_eq (ω : Label V C → Bool) (i : ι) : O i ∩ A ω = O i ∩ X ω := by
    ext x
    simp only [A,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hO i h.1,h.2⟩⟩
  have both (ω : Label V C → Bool) (he : e ∈ L ω) :=
    weighted s C' hC M H (A ω) (Z ω) hel inter_subset_left e J T hT v hv he
  have low (ω : Label V C → Bool) (he : e ∈ L ω) :
      W ≤ Y ω + lin ω + du ω + ∑ k ∈ ({3,4} : Finset ℕ), loss k ω := by
    have hh := (both ω he).1
    change W ≤ Y ω + (∑ x ∈ A ω, a x) + du ω + _ at hh
    rw [lin_eq] at hh
    exact hh.trans (add_le_add le_rfl (ChargeAssembly.higher_le s C' M H (A ω) (X ω)
      inter_subset_right J T hT v hv))
  have up (ω : Label V C → Bool) (he : e ∈ L ω) :
      Y ω + lin ω ≤ W + dbl ω + ∑ k ∈ ({2,3,4} : Finset ℕ), rej k ω := by
    have hh := (both ω he).2
    change Y ω + (∑ x ∈ A ω, a x) ≤ W +
      (∑ i ∈ J, v i * (((O i ∩ A ω).card.choose 2 : ℕ) : ℝ)) + ∑ x ∈ A ω \ N ω, a x at hh
    simp_rw [lin_eq,dbl_eq] at hh
    exact hh.trans (add_le_add le_rfl (OutsideRescue.split_rejected s C' hC M H (A ω) (X ω) hel
      inter_subset_left inter_subset_right a na))
  apply SurvivalAccounting.combine (atom q) hw (fun ω => e ∈ L ω) Y lin du dbl rej loss W μ t
    pairCut _ ((1 / 4 : ℝ) ^ r) rejCut lossCut low up
  · exact LinearFlags.bernstein q a na maxA hp le_rfl ht
  · rw [mass_repr]
    exact DoubleHit.tail J O v hv le_rfl maxA hp hd₀ X (atom q) hw q.2.1 hs₀ (raw_law q) r
  · intro k hk'
    simp only [mem_insert,mem_singleton] at hk'
    rw [mass_repr]
    exact OutsideRescue.tail B M H hm hk hn k (by omega) (by omega) a na maxA hp le_rfl A X
      (atom q) hw q.2.1 hs (raw_law q) r
  · intro k hk'
    simp only [mem_insert,mem_singleton] at hk'
    rw [mass_repr]
    exact HigherCharge.tail B M H hm hk hn H b (fun g _ => nb g) le_rfl maxB hg k
      (by omega) (by omega) X (atom q) hw q.2.1 hs (raw_law q) r

/-- **Weighted survival away from protected labels.** For an eligible matching on $n>0$ vertices
with at most $n$ colours, nonnegative available row weights, and arbitrary dummy deletions, remove
a fixed guard from the outside rows. Assume row sizes at most $d_0$, outside column weights at
most $P$, slot loads at most $G$, $P,G,t\geq0$ and $qd_0,qd\leq1$ at residual scale $d$. Jointly
with the guard missing the new selection, failure of the centred survival interval with its dummy,
higher, pair and rejection corrections has mass at most $2\exp(-t^2/(2(qPU+Pt/3)))+6\cdot4^{-r}$,
where $U$ is the total outside load. The quotient in the exponent uses ordinary division when
$qPU+Pt/3>0$. If the denominator vanishes, including when $P=0$, the quotient is defined to be
zero and the bound is $2+6\cdot4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem protected_round {V C ι : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 0 < Fintype.card V) (guard : Finset (Label V C)) (J : Finset ι)
    (T : ι → Finset (Label V C))
    (hT : ∀ i ∈ J, T i ⊆ H) (v : ι → ℝ) (hv : ∀ i ∈ J, 0 ≤ v i) (q : I)
    (Z : (Label V C → Bool) → Finset (Label V C)) (r : ℕ) {t P G : ℝ} (ht : 0 ≤ t)
    (hp : 0 ≤ P) (hg : 0 ≤ G) (d₀ : ℕ) (hs₀ : (q : ℝ) * d₀ ≤ 1)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let d := ResidualProfile.D n
    let s := (chart V C).support
    let C' := system B
    let O := fun i => (T i).biUnion (killers s C' M H) \ guard
    let a := load J O v
    let b := load J T v
    let W := ∑ i ∈ J, v i
    let U := ∑ g, a g
    let U' := ∑ g ∈ H, b g
    let A := fun ω => H ∩ raw ω
    let N := fun ω => accepted s C' M (A ω)
    let L := fun ω => live s C' M H (N ω) (Z ω)
    let Y := fun ω => ∑ i ∈ J with T i ⊆ L ω, v i
    let du := fun ω => ∑ i ∈ J, v i * ((T i ∩ Z ω).card : ℝ)
    let μ := (q : ℝ) * U
    let pairCut := cutoff 2 r (W * ((q : ℝ) * d₀) ^ 2) P
    let rejCut := fun k : ℕ => cutoff k r ((d : ℝ) ^ (k - 1) * U * (q : ℝ) ^ k) (k * P)
    let lossCut := fun k : ℕ => cutoff (k - 1) r (U' * ((q : ℝ) * d) ^ (k - 1))
      ((U' + G * k * d) / n)
    (∀ i ∈ J, (O i).card ≤ d₀) → (∀ g, a g ≤ P) → (∀ g ∈ H, b g ≤ G) →
    mass (atom q) (fun ω => Disjoint guard (N ω) ∧
      (Y ω + du ω < W - μ - t - ∑ k ∈ ({3,4} : Finset ℕ), lossCut k ∨
        W - μ + t + pairCut + (∑ k ∈ ({2,3,4} : Finset ℕ), rejCut k) < Y ω)) ≤
      2 * Real.exp (-(t ^ 2 / (2 * ((q : ℝ) * P * U + P * t / 3)))) + 6 * (1 / 4 : ℝ) ^ r := by
  classical
  intro n d s C' O a b W U U' A N L Y du μ pairCut rejCut lossCut hd₀ maxA maxB
  let X := @raw (Label V C) _
  let lin := fun ω => ∑ g ∈ X ω, a g
  let dbl := fun ω => ∑ i ∈ J, v i * (((O i ∩ X ω).card.choose 2 : ℕ) : ℝ)
  let F := fun k => ResidualProfile.family s C' M H k
  let rej := fun k ω => ∑ g ∈ OutsideRescue.part s C' M H (A ω) (X ω) k, a g
  let loss := fun k ω => count H (HigherCharge.others (F k)) b (X ω)
  have hw (ω : Label V C → Bool) : 0 ≤ atom q ω := MeasureTheory.measureReal_nonneg
  have na : ∀ g, 0 ≤ a g := ChargeAssembly.load_nn J O v hv
  have nb : ∀ g, 0 ≤ b g := ChargeAssembly.load_nn J T v hv
  have hC : ∀ S ∈ C', S.card = 4 := fun _ h => uniform B h
  have hO (i : ι) : O i ⊆ H := by
    intro x hx
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp (mem_sdiff.mp hx).1
    simp only [killers,mem_filter] at hy
    exact hy.1
  have lin_eq (ω : Label V C → Bool) : (∑ x ∈ A ω, a x) = lin ω := by
    apply sum_subset (inter_subset_right : A ω ⊆ X ω)
    intro x hx hn
    apply sum_eq_zero
    intro i hi
    exact (hn (mem_inter.mpr ⟨hO i (mem_filter.mp hi).2,hx⟩)).elim
  have dbl_eq (ω : Label V C → Bool) (i : ι) : O i ∩ A ω = O i ∩ X ω := by
    ext x
    simp only [A,mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hO i h.1,h.2⟩⟩
  have both (ω : Label V C → Bool) (he : Disjoint guard (N ω)) :=
    weighted_protected s C' hC M H (A ω) (Z ω) hel inter_subset_left guard J T hT v hv he
  have low (ω : Label V C → Bool) (he : Disjoint guard (N ω)) :
      W ≤ Y ω + lin ω + du ω + ∑ k ∈ ({3,4} : Finset ℕ), loss k ω := by
    have hh := (both ω he).1
    change W ≤ Y ω + (∑ x ∈ A ω, a x) + du ω + _ at hh
    rw [lin_eq] at hh
    exact hh.trans (add_le_add le_rfl (ChargeAssembly.higher_le s C' M H (A ω) (X ω)
      inter_subset_right J T hT v hv))
  have up (ω : Label V C → Bool) (he : Disjoint guard (N ω)) :
      Y ω + lin ω ≤ W + dbl ω + ∑ k ∈ ({2,3,4} : Finset ℕ), rej k ω := by
    have hh := (both ω he).2
    change Y ω + (∑ x ∈ A ω, a x) ≤ W +
      (∑ i ∈ J, v i * (((O i ∩ A ω).card.choose 2 : ℕ) : ℝ)) + ∑ x ∈ A ω \ N ω, a x at hh
    simp_rw [lin_eq,dbl_eq] at hh
    exact hh.trans (add_le_add le_rfl (OutsideRescue.split_rejected s C' hC M H (A ω) (X ω) hel
      inter_subset_left inter_subset_right a na))
  apply SurvivalAccounting.combine (atom q) hw (fun ω => Disjoint guard (N ω))
    Y lin du dbl rej loss W μ t
    pairCut _ ((1 / 4 : ℝ) ^ r) rejCut lossCut low up
  · exact LinearFlags.bernstein q a na maxA hp le_rfl ht
  · rw [mass_repr]
    exact DoubleHit.tail J O v hv le_rfl maxA hp hd₀ X (atom q) hw q.2.1 hs₀ (raw_law q) r
  · intro k hk'
    simp only [mem_insert,mem_singleton] at hk'
    rw [mass_repr]
    exact OutsideRescue.tail B M H hm hk hn k (by omega) (by omega) a na maxA hp le_rfl A X
      (atom q) hw q.2.1 hs (raw_law q) r
  · intro k hk'
    simp only [mem_insert,mem_singleton] at hk'
    rw [mass_repr]
    exact HigherCharge.tail B M H hm hk hn H b (fun g _ => nb g) le_rfl maxB hg k
      (by omega) (by omega) X (atom q) hw q.2.1 hs (raw_law q) r

end RealizedOutside

end FourFiveColouring
