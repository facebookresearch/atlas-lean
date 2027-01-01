/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ReferenceStep
public import MathlibExt.Combinatorics.FourFiveColouring.StratumAdvance
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Put the four one-column estimates in a common pointwise format on the actual no-dummy
process. Error budgets here are explicit functions, not unspecified concentration constants. -/

@[expose] public section

namespace FourFiveColouring

namespace MeasuredRound

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TrackedRows CoordinateStar
open HistoryUnion OneRoundMarginal GroupedMoment OutsideSandwich unitInterval StratumAdvance

/-- **Labels used in one round.** A label $(T,a,i,j)$ has a three-element vertex carrier $T$, a
mark $a\in T$, and distinct primary and secondary colours $i,j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
abbrev E (V C : Type*) := Label V C
/-- **New selections in the measured round.** From activations $A$, accept the labels isolated
from the other activated supports and not lying in a square conflict contained in $M\cup A$, for
the old selection $M$ and the base catalogue's conflicts.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def selects {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M A : Finset (E V C)) := accepted (chart V C).support (system B) M A
/-- **Available labels after a measured round.** Use the live set for the old catalogue, the new
selection $N$, and the square conflicts of the base catalogue, with dummy-deletion set
$Z=\varnothing$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def left {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H N : Finset (E V C)) := live (chart V C).support (system B) M H N ∅

/-- **Outside load of a star.** For the star $J$ at the specified coordinate, use $\sum_{g\in
J}|K(g)|-|J|^2$, where $K(g)$ is its single-blocker set in the current history.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def cMean {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (E V C))
    (x : Coord V C) : ℝ := let J := CoordinateStar.star H x
  (∑ g ∈ J, ((killers (chart V C).support (system B) M H g).card : ℝ)) - (J.card : ℝ)^2

/-- **Outside load of a stratum.** For each original row in grade $j$ sum the size of the union of
its slots' blocker sets after removing the root's own blockers.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def sMean {V C : Type*} [DecidableEq V] [DecidableEq C]
    (B M H : Finset (E V C)) (e : E V C) (j : ℕ) : ℝ :=
  ∑ U ∈ stratum B M H e j, ((outside (killers (chart V C).support (system B) M H) e
    (slots e M U)).card : ℝ)

/-- **Error for survival without promotion.** At logarithmic order write $C_k(m,b)$ for the
grouped cutoff and $D$ for the residual degree scale. Add the Bernstein radius at peak $P$ and
variance $qPU$, the pair term $C_2(W(qd_0)^2,P)$, the three rejection terms $C_k(D^{k-1}Uq^k,kP)$
for $k=2,3,4$, and the two higher terms $C_{k-1}(V(qD)^{k-1},(V+GkD)/n)$ for $k=3,4$. For $n>0$
the pin budget uses ordinary division; at $n=0$ the quotient $(V+GkD)/n$ is defined to be zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def stayErr (n : ℕ) (q W U V P G d₀ : ℝ) :=
  let d := (ResidualProfile.D n : ℝ)
  let r := SharedAsymptotic.order n
  StratumSurvival.radius r P (q*P*U) + cutoff 2 r (W*(q*d₀)^2) P +
    (∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k r (d^(k-1)*U*q^k) (k*P)) +
    ∑ k ∈ ({3,4} : Finset ℕ), cutoff (k-1) r (V*(q*d)^(k-1)) ((V+G*k*d)/n)

/-- **Specializing survival error to one star.** Use the same-grade error with slot total $V=W$,
outside peak $P=1560n^2+1$, slot peak $G=1$ and outside-size cap equal to the square blocker
scale.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def starErr (n : ℕ) (q W U : ℝ) :=
  stayErr n q W U W ((1560*n^2 : ℕ) + (1:ℝ)) 1 (SquareProxy.D n)

/-- **Specializing survival error to one original stratum.** For $W$ rows of grade $j$, use slot
total $V=(3\dotminus j)W$, outside peak equal to the outside column cap plus one, slot peak equal
to the slot cap and outside-size cap equal to three times the square blocker scale. Here
subtraction stops at zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def rowErr (n j : ℕ) (q W U τ : ℝ) := stayErr n q W U ((3-j : ℕ)*W)
  (columnCap n j τ+1) (slotCap n j) (3*SquareProxy.D n : ℕ)

/-- **Error budget for a single new slot.** Put $m=(3\dotminus j)W$, let $P,D,d$ be the slot cap,
residual scale and square blocker scale, and use logarithmic cutoffs $C_k$. Add the radius at peak
$P+1$ and variance $q(P+1)m$, the three rejection cutoffs $C_k(D^{k-1}mq^k,kP)$ for $k=2,3,4$,
twice $C_2(9Wdq^2,6qdP+2P)$, and the cutoffs $C_k(9qW(qD)^{k-1},q(9W+3PkD)/n+3kP)$ for $k=3,4$.
For $n>0$ the pin budget uses ordinary division. At $n=0$ the quotient in the pin budget is
zero, leaving $3kP$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def promErr (n j : ℕ) (q W : ℝ) :=
  let r := SharedAsymptotic.order n
  let D := (ResidualProfile.D n : ℝ)
  let d := SquareProxy.D n
  let P := (slotCap n j : ℝ)
  let m := (3-j : ℕ)*W
  StratumSurvival.radius r (P+1) (q*(P+1)*m) +
    (∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k r (D^(k-1)*m*q^k) (k*P)) +
    2*cutoff 2 r (W*3*(3*d : ℕ)*q^2) (q*(3*d*slotCap n j + 3*(d*slotCap n j) : ℕ) + 2*P) +
    ∑ k ∈ ({3,4} : Finset ℕ), cutoff k r (q*(9*W*(q*D)^(k-1))) (q*((9*W+3*P*k*D)/n)+k*(3*P))

/-- **Budget for two new slots.** Use the logarithmic quadratic cutoff with mean budget $3Wq^2$
and pin budget $2Pq+L_0n^2$, where $P$ is the grade-zero slot cap.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def twoErr (n : ℕ) (q W : ℝ) := cutoff 2 (SharedAsymptotic.order n) (3*W*q^2)
  ((2 * slotCap n 0 : ℕ)*q + (SquareCodegrees.constant * n^2 : ℕ))

private theorem nonneg_cut (k r : ℕ) {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) : 0 ≤ cutoff k r m p := by
  unfold cutoff slack; positivity

private theorem mass_imp {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ x, P x → Q x) : mass w P ≤ mass w Q := by
  classical
  unfold mass; apply sum_le_sum; intro x _
  by_cases a : P x
  · simp [a, h x a]
  · simp only [ite_eq_right a]; split <;> first | exact hw _ | rfl

/-- **Measured fluctuation of an uncovered star.** In an eligible matching on $n\geq2$ vertices
with at most $n$ colours, suppose $qD,qd\leq1$ at the residual and square scales. In the round
with no dummy deletions, the joint mass of no new selection in a star and a next size deviating
from $W-qU$ by more than the star error is at most $8n^{-10}$; $W$ is its old size and $U$ its
outside load.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem star_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (B M H : Finset (E V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (x : Coord V C) (q : I)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1)
    (hs' : (q : ℝ) * SquareProxy.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let J := CoordinateStar.star H x
    let W := (J.card : ℝ)
    let U := cMean B M H x
    let N := fun ω => selects B M (H ∩ raw ω)
    mass (atom q) (fun ω => Disjoint J (N ω) ∧ starErr n q W U <
      |((CoordinateStar.star (left B M H (N ω)) x).card : ℝ) - (W - q*U)|) ≤ 8/(n:ℝ)^10 := by
  classical
  intro n J W U N
  refine le_trans (mass_imp _ (fun _ => MeasureTheory.measureReal_nonneg) ?_)
    (CoordinateStar.one_round B M H hm hel hk hn x q (fun _ => ∅) hs hs')
  rintro ω ⟨hd, bad⟩; refine ⟨hd, ?_⟩
  dsimp only [starErr, stayErr] at bad
  simp only [inter_empty, card_empty, Nat.cast_zero, add_zero]
  have qp := q.2.1
  have up : 0 ≤ U := by
    rw [show U = _ from (CoordinateStar.mean_eq B M H x).symm]
    apply sum_nonneg; intro g _; apply ChargeAssembly.load_nn; intros; norm_num
  dsimp only [U, cMean, W, J, N, selects, left, n] at bad ⊢
  by_contra! h
  obtain ⟨a,b⟩ := h
  rcases lt_abs.mp bad with bad | bad
  · have hpos : 0 ≤ ∑ k ∈ ({3,4} : Finset ℕ), cutoff (k-1) (SharedAsymptotic.order n)
        (W*((q:ℝ)*ResidualProfile.D n)^(k-1)) ((W+k*(ResidualProfile.D n : ℝ))/n) := by
      apply sum_nonneg; intro k _; apply nonneg_cut <;> positivity
    dsimp only [W,J,n] at hpos; simp only [one_mul] at bad; linarith only [b,hpos,bad]
  · have hr : 0 ≤ ∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k (SharedAsymptotic.order n)
        ((ResidualProfile.D n : ℝ)^(k-1)*U*(q:ℝ)^k) (k*((1560*n^2 : ℕ)+(1:ℝ))) := by
      apply sum_nonneg; intro k _; apply nonneg_cut <;> positivity
    have bon := nonneg_cut 2 (SharedAsymptotic.order n)
      (m := W*((q:ℝ)*SquareProxy.D n)^2) (p := (1560*n^2 : ℕ)+(1:ℝ))
      (by dsimp [W]; positivity) (by positivity)
    dsimp only [W,J,U,cMean,n] at hr bon; simp only [one_mul] at bad
    linarith only [a,hr,bon,bad]

private theorem band {W μ t b re ex y : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ re) (he : 0 ≤ ex)
    (h : t + b + re + ex < |y - (W - μ)|) : y < W - μ - t - ex ∨ W - μ + t + b + re < y := by
  rcases lt_abs.mp h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- **Measured fluctuation at an unchanged grade.** For an eligible matching, $n\geq2$, at most
$n$ colours, an available root and $j\leq2$, assume $qD,3qd\leq1$ and common blocker counts with
support-disjoint available labels at most $\tau\geq0$. Without dummy deletions the joint mass of
root survival and a stay count outside its row error about $W-qU$ is at most $8n^{-10}$, with $U$
the stratum outside load.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem row_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (B M H : Finset (E V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (e : E V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 2) (q : I)
    (τ : ℝ) (tp : 0 ≤ τ) (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1)
    (hs' : (q : ℝ) * (3 * SquareProxy.D (Fintype.card V) : ℕ) ≤ 1)
    (shared : ∀ g ∈ H, Disjoint ((chart V C).support e) ((chart V C).support g) →
      ((killers (chart V C).support (system B) M H e ∩
      killers (chart V C).support (system B) M H g).card : ℝ) ≤ τ) :
    let n := Fintype.card V
    let W := ((stratum B M H e j).card : ℝ)
    let U := sMean B M H e j
    let N := fun ω => selects B M (H ∩ raw ω)
    let L := fun ω => left B M H (N ω)
    mass (atom q) (fun ω => e ∈ L ω ∧ rowErr n j q W U τ <
      |((moved B M H (N ω) (L ω) e j 0).card : ℝ) - (W - q*U)|) ≤ 8 / (n : ℝ)^10 := by
  classical
  intro n W U N L
  let J := stratum B M H e j
  let K := killers (chart V C).support (system B) M H
  let T := slots e M
  let O := fun S => outside K e (T S)
  let v := fun _ : Finset (E V C) => (1 : ℝ)
  have sumA : (∑ g, load J O v g) = U := by rw [← OutsideSandwich.flip]; simp [U,sMean,O,v,T,J,K]
  have sumB : (∑ g ∈ H, load J T v g) = (3-j : ℕ)*W := by
    rw [← OutsideSandwich.flip]
    have eq (s : Finset (E V C)) (h : s ∈ J) : v s * ((T s ∩ H).card : ℝ) = (3-j : ℕ) := by
      rw [inter_eq_left.mpr (mem_filter.mp h).2.2.2, show (T s).card = _ from slot_card h, one_mul]
    rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]; exact mul_comm ..
  have h := StratumSurvival.original_rows B M H hm hel hk hn e he j hj q
    (fun _ => ∅) τ tp hs hs' shared
  dsimp only [J,T,O,v,K] at sumA sumB
  simp only [sumA,sumB, inter_empty, card_empty, Nat.cast_zero, sum_const_zero, add_zero] at h
  refine (mass_imp (atom q) (fun _ => MeasureTheory.measureReal_nonneg) ?_).trans h
  rintro ω ⟨he', fail⟩; refine ⟨he', ?_⟩
  have dis : Disjoint (N ω) (L ω) :=
    (step_inputs (chart V C).support (system B) M H (H ∩ raw ω) ∅ inter_subset_left).2.2
  rw [StratumAdvance.stay B M H (N ω) (L ω) dis] at fail
  have qp := q.2.1
  have posU : 0 ≤ U := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have cp : 0 ≤ columnCap n j τ := by dsimp [columnCap]; split <;> positivity
  have wp : 0 ≤ W := Nat.cast_nonneg _
  unfold rowErr stayErr at fail
  apply band _ _ _ fail
  · apply nonneg_cut <;> positivity
  · apply sum_nonneg; intro k _; apply nonneg_cut <;> positivity
  · apply sum_nonneg; intro k _; apply nonneg_cut <;> positivity

/-- **Measured one-slot promotions.** For an eligible matching on $n\geq2$ vertices with at most
$n$ colours, an available root, $j\leq1$ and $qD\leq1$, the joint mass of surviving the
no-deletion round and a one-new count differing from $q(3-j)W$ by more than the promotion error
plus shared-mark count is at most $15n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem promotion_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (B M H : Finset (E V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (e : E V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 1) (q : I)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let W := ((stratum B M H e j).card : ℝ)
    let N := fun ω => selects B M (H ∩ raw ω)
    let L := fun ω => left B M H (N ω)
    mass (atom q) (fun ω => e ∈ L ω ∧ promErr n j q W + (PickedCharge.shared B M H (N ω) e j).card <
      |((moved B M H (N ω) (L ω) e j 1).card : ℝ) - q * ((3-j : ℕ) * W)|) ≤ 15/(n:ℝ)^10 := by
  classical
  intro n W N L
  refine (mass_imp _ (fun _ => MeasureTheory.measureReal_nonneg) ?_).trans
    (AcceptedPromotion.one_round B M H hm hel hk hn e he j hj q (fun _ => ∅) hs)
  rintro ω ⟨root, bad⟩; refine ⟨root, ?_⟩
  have dis : Disjoint (N ω) (L ω) :=
    (step_inputs (chart V C).support (system B) M H (H ∩ raw ω) ∅ inter_subset_left).2.2
  rw [StratumAdvance.one B M H (N ω) (L ω) dis, Nat.cast_sum] at bad
  have zero : IncomingCharge.dummy B M H (H ∩ raw ω) ∅ e j = 0 := by simp [IncomingCharge.dummy]
  simp only [zero,Nat.cast_zero,zero_add]
  dsimp only [promErr] at bad
  let v := (q : ℝ) * ((3-j : ℕ)*W)
  let U := (3-j : ℕ)*W
  let P := (slotCap n j : ℝ)
  let D := (ResidualProfile.D n : ℝ)
  let d := SquareProxy.D n
  let r := SharedAsymptotic.order n
  have qp := q.2.1
  have nn : 0 ≤ (∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k r (D^(k-1)*U*(q:ℝ)^k) (k*P)) := by
    apply sum_nonneg; intro k _; apply nonneg_cut <;> dsimp [D,U,W,P] <;> positivity
  have nn' := nonneg_cut 2 r (m := W*3*(3*d:ℕ)*(q:ℝ)^2) (p :=
    (q:ℝ)*(3*d*slotCap n j + 3*(d*slotCap n j) : ℕ) + 2*P) (by dsimp [W]; positivity)
    (by dsimp [P]; positivity)
  have nn'' : 0 ≤ ∑ k ∈ ({3,4} : Finset ℕ), cutoff k r (q*(9*W*((q:ℝ)*D)^(k-1)))
      (q*((9*W+3*P*k*D)/n)+k*(3*P)) := by
    apply sum_nonneg; intro k _; apply nonneg_cut <;> dsimp [D,P,W] <;> positivity
  rcases lt_abs.mp bad with hi | lo
  · right; dsimp only [P,D,d,U,W,r,n,N,L,left,selects] at nn nn' nn'' hi
    linarith only [nn,nn',nn'',hi,Nat.cast_nonneg (α := ℝ)
      (PickedCharge.shared B M H (selects B M (H ∩ raw ω)) e j).card]
  · left; dsimp only [P,D,d,U,W,r,n,N,L,left,selects] at lo; linarith only [lo]

/-- **Measured two-slot promotions.** For an old matching on $n\geq2$ vertices with at most $n$
colours, the probability that the no-deletion round transfers more than the two-new error from
grade zero to grade two at a fixed root is at most $n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem double_tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (B M H : Finset (E V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V) (e : E V C) (q : I) :
    let n := Fintype.card V
    let N := fun ω => selects B M (H ∩ raw ω)
    let L := fun ω => left B M H (N ω)
    mass (atom q) (fun ω => twoErr n q (stratum B M H e 0).card <
      ((moved B M H (N ω) (L ω) e 0 2).card : ℝ)) ≤ 1/(n:ℝ)^10 := by
  classical
  intro n N L
  refine (mass_imp _ (fun _ => MeasureTheory.measureReal_nonneg) ?_).trans
    (RawPromotion.two B M H hm hk hn e q)
  intro ω fail
  have sub : N ω ⊆ H ∩ raw ω := accepted_subset ..
  have bound : (moved B M H (N ω) (L ω) e 0 2).card ≤
      ∑ U ∈ stratum B M H e 0, ((slots e M U ∩ (H ∩ raw ω)).card.choose 2) := by
    rw [moved,card_filter]; apply sum_le_sum; intro U _; split
    · rename_i h
      exact Nat.choose_pos (h.1 ▸ card_le_card (inter_subset_inter Subset.rfl sub))
    · exact Nat.zero_le _
  have hh := (Nat.cast_le (α := ℝ)).mpr bound
  rw [Nat.cast_sum] at hh
  dsimp [twoErr] at fail
  exact (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using fail.le.trans hh)

end MeasuredRound

attribute [inherit_doc MeasuredRound.left] MeasuredRound.left.eq_1
attribute [inherit_doc MeasuredRound.selects] MeasuredRound.selects.eq_1
attribute [inherit_doc MeasuredRound.sMean] MeasuredRound.sMean.eq_1

end FourFiveColouring
