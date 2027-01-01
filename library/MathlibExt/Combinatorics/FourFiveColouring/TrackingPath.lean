/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.MeasuredRound
import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One simultaneous event for the realized measurements at an arbitrary deterministic
schedule. Its definition does not bound or assume the degrees being tracked. -/

@[expose] public section

namespace FourFiveColouring

namespace TrackingPath

open Finset MeasuredRound MarkedTriangleIncidence AlternatingSquare FiniteNibble TrackedRows
open CoordinateStar StratumAdvance HistoryUnion OneRoundMarginal unitInterval HistoricalEnvelope

/-- **Domain of the coordinate measurements.** For finite vertex set $V$ and colour set $C$, the
domain is $\binom{V}{2}\sqcup (V\times C)$, treating graph edges and vertex-colour copies as
different kinds of coordinates.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def coords (V C : Type*) [Fintype V] [Fintype C] :=
  (ResidualGraph.graphEdges V).disjSum (univ : Finset (V × C))

/-- **Real-valued stratum size.** Take the cardinality of the grade-$j$ original-square stratum at
the given root and history as a real number.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable abbrev count {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (E V C))
    (e : E V C) (j : ℕ) : ℝ := (stratum B M H e j).card

/-- **Current-history overlap condition.** For every available label with support disjoint from
the root, require its single-blocker set to have at most $\tau$ members in common with the root's
blocker set.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def Shared {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (E V C))
    (τ : ℝ) (e : E V C) := ∀ g ∈ H, Disjoint ((chart V C).support e) ((chart V C).support g) →
  ((killers (chart V C).support (system B) M H e ∩
    killers (chart V C).support (system B) M H g).card : ℝ) ≤ τ

/-- **The four simultaneous round measurements.** Require the star bound when no new label hits
that star, the stay bound at grades $j\leq2$ for surviving available roots satisfying the overlap
condition, the one-new bound at $j\leq1$ for surviving available roots, and the two-new bound from
grade zero at each available root. The bounds use the current history and the specified errors,
not independence after survival.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Measured {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (n : ℕ) (B M H N L : Finset (E V C)) (q τ : ℝ) : Prop where
  /-- **Measured star inequality.** Whenever the old star misses every new selection, its next
  size differs from $W-qU$ by at most the star error at its old size $W$ and outside load $U$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  coordinate : ∀ x ∈ coords V C, Disjoint (CoordinateStar.star H x) N →
    let W := ((CoordinateStar.star H x).card : ℝ); let U := cMean B M H x
    |((CoordinateStar.star L x).card : ℝ) - (W - q*U)| ≤ starErr n q W U
  /-- **Measured stay inequality.** For a surviving available root with overlap cap $\tau$, at
  each grade $j\leq2$ the stay count differs from $W-qU$ by at most the row error at the old count
  and outside load.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  stay : ∀ e ∈ H, e ∈ L → Shared B M H τ e → ∀ j ≤ 2,
    let W := count B M H e j; let U := sMean B M H e j
    |((moved B M H N L e j 0).card : ℝ) - (W - q*U)| ≤ rowErr n j q W U τ
  /-- **Measured single-move inequality.** For a surviving available root and $j\leq1$, the
  one-new count differs from $q(3-j)W$ by at most the promotion error plus the actual shared-mark
  count.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  single : ∀ e ∈ H, e ∈ L → ∀ j ≤ 1,
    let W := count B M H e j
    |((moved B M H N L e j 1).card : ℝ) - q*((3-j : ℕ)*W)| ≤
      promErr n j q W + (PickedCharge.shared B M H N e j).card
  /-- **Measured double-move inequality.** At each available root the count transferred from grade
  $0$ with exactly two new slots is bounded by the two-new error calculated from that root's old
  grade-zero count.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  double : ∀ e ∈ H, ((moved B M H N L e 0 2).card : ℝ) ≤ twoErr n q (count B M H e 0)

/-- **Monotonicity of finite event mass.** For nonnegative weights in a finite space, $A\subseteq
B$ implies that the mass of $A$ is at most the mass of $B$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mass_mono {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {A B : Ω → Prop}
    (h : ∀ ω, A ω → B ω) : mass w A ≤ mass w B := by
  classical
  unfold mass; apply sum_le_sum; intro ω _
  by_cases a : A ω
  · simp [a, h ω a]
  · simp only [ite_eq_right a]; split <;> first | exact hw _ | rfl

/-- **Two-event union bound.** In a finite space with nonnegative weights the mass of $A\cup B$ is
at most the sum of the two individual masses.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mass_or {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (A B : Ω → Prop) :
    mass w (fun ω => A ω ∨ B ω) ≤ mass w A + mass w B := by
  classical
  unfold mass; rw [← sum_add_distrib]; apply sum_le_sum; intro ω _
  by_cases a : A ω <;> by_cases b : B ω <;> simp [a,b,hw]

private theorem cover {Ω X : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (I₀ : Finset X) (P : X → Ω → Prop) {p : ℝ} (hh : ∀ x ∈ I₀, mass w (P x) ≤ p) :
    mass w (fun ω => ∃ x ∈ I₀, P x ω) ≤ I₀.card*p :=
  DisjointPairEnvelope.union_mass I₀ _ P w hw p (fun _ h => h) hh

/-- **All four measurements in a fresh column.** Fix an eligible matching on $n\geq2$ vertices
with at most $n$ colours. At any $\tau\geq0$ and independent rate $q$ satisfying $qD\leq1/48$, the
probability that the actual no-deletion transition fails the simultaneous measurement conditions
is at most $200n^{-5}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem column {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (E V C)] (B M H : Finset (E V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (q : I) (τ : ℝ) (tp : 0 ≤ τ)
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1 / 48) :
    let n := Fintype.card V
    let N := fun ω => selects B M (H ∩ raw ω)
    let L := fun ω => MeasuredRound.left B M H (N ω)
    mass (atom q) (fun ω => ¬ Measured n B M H (N ω) (L ω) q τ) ≤ 200 / (n : ℝ)^5 := by
  classical
  intro n N L
  let α := E V C → Bool
  let w := @atom (E V C) _ q
  have nn (ω : α) : 0 ≤ w ω := MeasureTheory.measureReal_nonneg
  let P (x : Coord V C) (ω : α) := Disjoint (CoordinateStar.star H x) (N ω) ∧
    starErr n q (CoordinateStar.star H x).card (cMean B M H x) <
      |((CoordinateStar.star (L ω) x).card : ℝ) -
      ((CoordinateStar.star H x).card - (q : ℝ)*cMean B M H x)|
  let S (e : E V C) (j : ℕ) (ω : α) := e ∈ L ω ∧ Shared B M H τ e ∧
    rowErr n j q (count B M H e j) (sMean B M H e j) τ <
      |((moved B M H (N ω) (L ω) e j 0).card : ℝ) -
      (count B M H e j - (q : ℝ)*sMean B M H e j)|
  let F (e : E V C) (j : ℕ) (ω : α) := e ∈ L ω ∧ promErr n j q (count B M H e j) +
    (PickedCharge.shared B M H (N ω) e j).card < |((moved B M H (N ω) (L ω) e j 1).card : ℝ) -
      (q : ℝ)*((3-j : ℕ)*count B M H e j)|
  let D (e : E V C) (ω : α) := twoErr n q (count B M H e 0) <
    ((moved B M H (N ω) (L ω) e 0 2).card : ℝ)
  have sm : (q : ℝ) * ResidualProfile.D n ≤ 1 := hs.trans (by norm_num)
  have le : SquareProxy.D n ≤ ResidualProfile.D n := Nat.mul_le_mul_right _ (by decide :
    696+5*SquareCodegrees.constant ≤ 696+21*SquareCodegrees.constant)
  have sm' := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) q.2.1).trans hs
  have st (x : Coord V C) : mass w (P x) ≤ 8/(n:ℝ)^10 := star_tail B M H hm hel hk hn x q sm
    (sm'.trans (by norm_num))
  have sv (e : E V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 2) : mass w (S e j) ≤ 8/(n:ℝ)^10 := by
    by_cases h : Shared B M H τ e
    · exact (mass_mono w nn (fun ω h => ⟨h.1,h.2.2⟩)).trans (row_tail B M H hm hel hk hn e he j hj q
        τ tp sm (by push_cast; linarith only [sm']) h)
    · simp only [S,h,false_and,and_false,mass,ite_false,sum_const_zero]; positivity
  have pt (e : E V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 1) : mass w (F e j) ≤ 15/(n:ℝ)^10 :=
    promotion_tail B M H hm hel hk hn e he j hj q sm
  have bt (e : E V C) (_ : e ∈ H) : mass w (D e) ≤ 1/(n:ℝ)^10 := double_tail B M H hm hk hn e q
  let A := fun ω => ∃ x ∈ coords V C, P x ω
  let U := fun ω => ∃ a ∈ H ×ˢ range 3, S a.1 a.2 ω
  let Y := fun ω => ∃ a ∈ H ×ˢ range 2, F a.1 a.2 ω
  let Z := fun ω => ∃ e ∈ H, D e ω
  have ha := cover w nn (coords V C) P (fun x _ => st x)
  have hu := cover w nn (H ×ˢ range 3) (fun a => S a.1 a.2) (fun a h =>
    sv _ (mem_product.mp h).1 _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2)))
  have hy := cover w nn (H ×ˢ range 2) (fun a => F a.1 a.2) (fun a h =>
    pt _ (mem_product.mp h).1 _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2)))
  have hz := cover w nn H D bt
  have sub (ω : α) (bad : ¬ Measured n B M H (N ω) (L ω) q τ) : A ω ∨ U ω ∨ Y ω ∨ Z ω := by
    by_contra! h
    apply bad; constructor
    · intro x hx hd; exact le_of_not_gt fun fail => h.1 ⟨x,hx,hd,fail⟩
    · intro e he hl hs j hj; exact le_of_not_gt fun fail => h.2.1
        ⟨(e,j),mem_product.mpr ⟨he,mem_range.mpr (by omega)⟩,hl,hs,fail⟩
    · intro e he hl j hj; exact le_of_not_gt fun fail => h.2.2.1
        ⟨(e,j),mem_product.mpr ⟨he,mem_range.mpr (by omega)⟩,hl,fail⟩
    · intro e he; exact le_of_not_gt fun fail => h.2.2.2 ⟨e,he,fail⟩
  have sum := (mass_mono w nn sub).trans ((mass_or w nn A _).trans (add_le_add ha
    ((mass_or w nn U _).trans (add_le_add hu ((mass_or w nn Y Z).trans (add_le_add hy hz))))))
  simp only [card_product,card_range,Nat.cast_mul,Nat.cast_ofNat] at sum
  have Hn : H.card ≤ n^5 := NibbleSquareEnvelope.catalogue_bound H hk
  have cn : (coords V C).card ≤ 2*n^2 := by
    rw [coords,card_disjSum, ResidualGraph.graphEdges,card_powersetCard,card_univ,card_univ,
      Fintype.card_prod]
    have two := Nat.choose_le_pow n 2
    have num := Nat.mul_le_mul_left n hk
    dsimp [n] at *; nlinarith only [two,num]
  have c5 : ((coords V C).card : ℝ) ≤ 2*(n:ℝ)^5 := by
    refine (show ((coords V C).card : ℝ) ≤ 2*(n:ℝ)^2 by exact_mod_cast cn).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)) (by decide)) (by norm_num)
  have H5 := (Nat.cast_le (α := ℝ)).mpr Hn
  have pos : 0 < (n : ℝ) := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  refine sum.trans ?_
  push_cast at H5
  calc
    _ ≤ (2*(n:ℝ)^5)*(8/n^10) + ((n:ℝ)^5*3*(8/n^10) + ((n:ℝ)^5*2*(15/n^10) + (n:ℝ)^5*(1/n^10))) := by
      gcongr
    _ ≤ _ := by field_simp; nlinarith only [pow_nonneg pos.le 5]

end TrackingPath

attribute [inherit_doc TrackingPath.coords] TrackingPath.coords.eq_1

end FourFiveColouring
