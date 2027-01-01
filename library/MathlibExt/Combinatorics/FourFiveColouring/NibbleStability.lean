/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.UniformErrors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint first-order estimates along a controlled path. Error constants multiply the
previous error only after multiplication by the mesh. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleStability

open Finset FiniteNibble TrackedRows TrackingPath MeasuredRound NibbleBounds MarkedTriangleIncidence
open AlternatingSquare CoordinateStar StratumAdvance

/-- **Available degree of a coordinate.** For an available catalogue $H$ and a coordinate $x$,
take the number of labels of $H$ containing $x$ in their support, viewed as a real number.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable abbrev deg {V C : Type*} [DecidableEq V] [DecidableEq C] (H : Finset (E V C))
    (x : Coord V C) : ℝ := (CoordinateStar.star H x).card

/-- **Simultaneous additive tracking at physical scales.** Every uncovered coordinate in $X$ must
have available degree within $\delta R$ of $d$. For every available root and grade $0\leq j\leq2$,
its original-square count must be within $\delta R^{3-j}$ of $y_j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Close {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H : Finset (E V C))
    (X : Finset (Coord V C)) (R d : ℝ) (y : ℕ → ℝ) (δ : ℝ) : Prop where
  /-- **Tracking an uncovered coordinate.** If $x\in X$ lies outside the supports of the old
  selection, its available degree differs from $d$ by at most $\delta R$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  coord : ∀ x ∈ X, x ∉ M.biUnion (chart V C).support → |deg H x - d| ≤ δ * R
  /-- **Tracking original rooted square counts.** For each available root and each $j\leq2$, the
  grade-$j$ count differs from $y_j$ by at most $\delta R^{3-j}$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  rows : ∀ e ∈ H, ∀ j ≤ 2, |TrackingPath.count B M H e j - y j| ≤ δ * R ^ (3 - j)

private theorem gap_sum {α : Type*} (I : Finset α) (f : α → ℝ) (k v : ℝ)
    (h : ∀ i ∈ I, |f i - k| ≤ v) : |(∑ i ∈ I, f i) - I.card*k| ≤ I.card*v := by
  have hh := (abs_sum_le_sum_abs (fun i => f i - k) I).trans (sum_le_sum h)
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul] using hh

private theorem geometry_block {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (E V C)) (X : Finset (Coord V C)) (R d δ η Q K A : ℝ) (y : ℕ → ℝ)
    (cl : Close B M H X R d y δ) (hel : Eligible (chart V C).support (system B) M H)
    (hk : Fintype.card C ≤ Fintype.card V) (incl : ∀ e ∈ H, (chart V C).support e ⊆ X)
    (err : Errors (Fintype.card V) R Q η K A)
    (dup : ∀ e ∈ H, ((JointOverlap.direct H e).card : ℝ) +
      (RootedPairs.originals (system B) M H e).card ≤
      (killers (chart V C).support (system B) M H e).card + dupBound (Fintype.card V) Q) :
    ∀ e ∈ H, |((killers (chart V C).support (system B) M H e).card : ℝ) - (8*d + y 2)| ≤
      (9*δ+η)*R := by
  intro e he
  have hel' := hel e he
  have s (x : Coord V C) (hx : x ∈ (chart V C).support e) := cl.coord x (incl e he hx)
    (fun h => by obtain ⟨g,hg,hit⟩ := mem_biUnion.mp h
                 exact disjoint_left.mp (hel'.2.1 g hg) hx hit)
  have row := cl.rows e he 2 le_rfl
  norm_num only [Nat.reduceSub, pow_one] at row
  refine (TrajectoryCenters.blockers B M H hk he hel'.1 d (y 2) _ _ _ s row (dup e he)).trans ?_
  linarith only [err.duplicate]

private theorem qbound {R K η δ q G W U U₀ : ℝ} (q0 : 0 ≤ q)
    (r0 : 0 ≤ R) (k0 : 1 ≤ K) (g0 : 0 ≤ G) (δ0 : 0 ≤ δ) (p : 0 ≤ η)
    (qr : q * R ≤ K * η) (w : W ≤ K * G) (h : |U - U₀| ≤ W * (27 * δ + 12 * η) * R) :
    |q * U - q * U₀| ≤ 40 * K ^ 2 * (η * δ + η ^ 2) * G := by
  have kp := zero_le_one.trans k0
  rw [← mul_sub,abs_mul,abs_of_nonneg q0]
  have b := mul_le_mul w qr (mul_nonneg q0 r0) (mul_nonneg kp g0)
  have v := mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 27*δ+12*η)
  nlinarith only [mul_le_mul_of_nonneg_left h q0, v,
    mul_nonneg (mul_nonneg (sq_nonneg K) g0) (mul_nonneg p δ0),
    mul_nonneg (mul_nonneg (sq_nonneg K) g0) (sq_nonneg η)]

private theorem combine {a b c t e f : ℝ} (h : |a - (b - c)| ≤ e) (hc : |c - t| ≤ f) :
    |a - (b - t)| ≤ e + f := by
  rw [show a-(b-t) = (a-(b-c)) - (c-t) by ring]
  exact (abs_sub ..).trans (add_le_add h hc)

/-- **One-step errors around the actual old counts.** On coordinates still uncovered after
selection, require the next degree to be within $aR$ of $1-z+\eta$ times the old degree. At
surviving roots require the grade-$j$ stay count to be within $aR^{3-j}$ of $(1-(3-j)z)W_j$ for
$j\leq2$, and the one-new count within $aR^{2-j}$ of $q(3-j)W_j$ for $j\leq1$. At most $aR$ rows
may transfer directly from grade zero to two.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Drift {V C : Type*} [DecidableEq V] [DecidableEq C] (B M H N L : Finset (E V C))
    (X : Finset (Coord V C)) (R z η q err : ℝ) : Prop where
  /-- **One-step change of an uncovered coordinate degree.** If $x\in X$ remains uncovered by both
  old and new selections, its new degree differs from $(1-z+\eta)$ times its old degree by at most
  $aR$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  coordinate : ∀ x ∈ X, x ∉ (M ∪ N).biUnion (chart V C).support →
    |deg L x - (1 - z + η)*deg H x| ≤ err*R
  /-- **One-step retention at a fixed grade.** At each surviving root and $j\leq2$, the
  unchanged-grade count differs from $(1-(3-j)z)W_j$ by at most $aR^{3-j}$, where $W_j$ counts
  original grade-$j$ rows before the step.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  stay : ∀ e ∈ L, ∀ j ≤ 2, let W := TrackingPath.count B M H e j
    |((moved B M H N L e j 0).card : ℝ) - (1-(3-j : ℕ)*z)*W| ≤ err*R^(3-j)
  /-- **One-step promotion at the receiving scale.** At each surviving root and $j\leq1$, the
  one-new count differs from $q(3-j)W_j$ by at most $aR^{2-j}$, with $W_j$ the count before the
  step.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  single : ∀ e ∈ L, ∀ j ≤ 1, let W := TrackingPath.count B M H e j
    |((moved B M H N L e j 1).card : ℝ) - q*((3-j : ℕ)*W)| ≤ err*R^(2-j)
  /-- **One-step upper bound on a two-grade jump.** At each surviving root at most $aR$ original
  grade-zero rows acquire two new labels with their remaining slots still live.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  double : ∀ e ∈ L, ((moved B M H N L e 0 2).card : ℝ) ≤ err*R

/-- **From measured errors to trajectory drift.** Consider an eligible matching on $n$ vertices
with at most $n$ colours, $L\subseteq H$ and a coordinate domain containing every available
support and consisting of graph edges and copies. Assume $K,Q\geq1$, $R,\eta,\delta,q\geq0$,
$qR\leq K\eta$, $qd=\eta$ and $qD\leq1$. Suppose the additive tracking and uniform error
inequalities hold, degree and row counts are capped by $KR$ and $KR^{3-j}$, and duplicate,
overlap, shared-mark and round measurements meet their bounds. Then the four drift inequalities
hold with $z=q(8d+y_2)$ and tolerance $A\eta^2+40K^2(\eta\delta+\eta^2)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem drift {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H N L : Finset (E V C)) (X : Finset (Coord V C)) (R d δ η Q K A q : ℝ) (y : ℕ → ℝ)
    (k1 : 1 ≤ K) (rp : 0 ≤ R) (ep : 0 ≤ η) (r0 : 0 ≤ δ) (q0 : 0 ≤ q)
    (qr : q * R ≤ K * η) (qd : q * d = η) (qs : q * ResidualProfile.D (Fintype.card V) ≤ 1)
    (hk : Fintype.card C ≤ Fintype.card V) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (lh : L ⊆ H)
    (incl : ∀ e ∈ H, (chart V C).support e ⊆ X) (xc : X ⊆ coords V C)
    (hQ : 1 ≤ Q) (errs : Errors (Fintype.card V) R Q η K A)
    (cl : Close B M H X R d y δ)
    (cx : ∀ x ∈ X, x ∉ M.biUnion (chart V C).support → deg H x ≤ K * R)
    (cy : ∀ e ∈ H, ∀ j ≤ 2, TrackingPath.count B M H e j ≤ K * R ^ (3 - j))
    (dup : ∀ e ∈ H, ((JointOverlap.direct H e).card : ℝ) +
      (RootedPairs.originals (system B) M H e).card ≤
      (killers (chart V C).support (system B) M H e).card + dupBound (Fintype.card V) Q)
    (sh : ∀ e ∈ H, Shared B M H (DisjointPairEnvelope.threshold (Fintype.card V) Q) e)
    (picked : ∀ e ∈ L, ∀ j ≤ 1, ((PickedCharge.shared B M H N e j).card : ℝ) ≤
      2 * SiblingHistory.pickedCut (Fintype.card V) j Q)
    (meas : Measured (Fintype.card V) B M H N L q
      (DisjointPairEnvelope.threshold (Fintype.card V) Q)) :
    Drift B M H N L X R (q * (8 * d + y 2)) η q (A * η ^ 2 + 40 * K ^ 2 * (η * δ + η ^ 2)) := by
  classical
  let instLabels := NibbleSquareEnvelope.enumeration V C
  let n := Fintype.card V
  let D := (ResidualProfile.D n : ℝ)
  let τ := DisjointPairEnvelope.threshold n Q
  let b := 8*d+y 2
  let T := killers (chart V C).support (system B) M H
  let m := 40*K^2*(η*δ+η^2)
  have mp : 0 ≤ m := by dsimp [m]; positivity
  have kp := zero_le_one.trans k1
  have vb := geometry_block B M H X R d δ η Q K A y cl hel hk incl errs dup
  have hold (g : E V C) : ((T g).card : ℝ) ≤ D := by
    have h := (card_le_card (killers_subset B H M hm g)).trans
      (JointOverlap.blockers_size (OldColouring.degree_le_two hm) hk H g)
    exact Nat.cast_le.mpr (h.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
  constructor
  · intro x hx nx
    have notOld : x ∉ M.biUnion (chart V C).support := fun h => nx (by
      obtain ⟨g,hg,hx⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨g,mem_union_left _ hg,hx⟩)
    have dis : Disjoint (CoordinateStar.star H x) N := disjoint_left.mpr fun g hg hn =>
      nx (mem_biUnion.mpr ⟨g,mem_union_right _ hn,(mem_filter.mp hg).2⟩)
    let J := CoordinateStar.star H x
    let W := (J.card : ℝ)
    let U := cMean B M H x
    have wp : 0 ≤ W := Nat.cast_nonneg _
    have su := gap_sum J (fun g => ((T g).card : ℝ)) b ((9*δ+η)*R)
      (fun g hg => vb g (mem_filter.mp hg).1)
    have cap := sum_le_sum (s := J) (fun g _ => hold g)
    rw [sum_const,nsmul_eq_mul] at cap
    have up : 0 ≤ U := by
      rw [show U = _ from (CoordinateStar.mean_eq B M H x).symm]
      apply sum_nonneg; intro g _; apply ChargeAssembly.load_nn; intros; norm_num
    have Ulim : U ≤ 3*W*D := by
      change (∑ a ∈ J, ((T a).card : ℝ))-W^2 ≤ _
      change _ ≤ W*D at cap
      nlinarith only [cap,sq_nonneg W,mul_nonneg wp (Nat.cast_nonneg (ResidualProfile.D n))]
    have sub := cl.coord x hx notOld
    have raw := (meas.coordinate x (xc hx) dis).trans
      (errs.coordinate q W U q0 qr qs wp (cx x hx notOld) up Ulim)
    have mean : |U - (b-d)*W| ≤ W*(27*δ+12*η)*R := by
      change |(∑ a ∈ J, ((T a).card : ℝ))-W^2-(b-d)*W| ≤ _
      rw [show (∑ a ∈ J, ((T a).card : ℝ))-W^2-(b-d)*W =
        ((∑ a ∈ J, ((T a).card : ℝ))-W*b) - W*(W-d) by ring]
      refine (abs_sub ..).trans ?_; rw [abs_mul,abs_of_nonneg wp]
      change |W-d| ≤ δ*R at sub
      change _ ≤ W*((9*δ+η)*R) at su
      nlinarith only [su,mul_le_mul_of_nonneg_left sub wp,
        mul_nonneg (mul_nonneg wp r0) rp,mul_nonneg (mul_nonneg wp ep) rp]
    have h := combine raw (qbound q0 rp k1 rp r0 ep qr (cx x hx notOld) mean)
    have id : W-q*((b-d)*W) = (1-q*b+η)*W := by rw [← qd]; ring
    rw [id] at h
    exact h.trans_eq (by ring)
  · intro e he j hj
    let S := R^(3-j)
    let W := TrackingPath.count B M H e j
    let U := sMean B M H e j
    let I := stratum B M H e j
    let s := ((3-j:ℕ):ℝ)
    let col := fun u => ((OutsideSandwich.outside T e (slots e M u)).card : ℝ)
    have wp : 0 ≤ W := Nat.cast_nonneg _
    have up : 0 ≤ U := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have le : (SquareProxy.D n : ℝ) ≤ D := Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by decide :
      696+5*SquareCodegrees.constant ≤ 696+21*SquareCodegrees.constant))
    have mx := sum_le_sum (s := I) (fun u hu => (Nat.cast_le (α := ℝ)).mpr
      (outside_size B M H hm hk e j hu))
    rw [sum_const,nsmul_eq_mul] at mx
    push_cast at mx
    have uu : U ≤ 3*W*D := mx.trans (by
      change W*(3*(SquareProxy.D n : ℝ)) ≤ 3*W*D
      nlinarith only [mul_le_mul_of_nonneg_left le wp])
    have raw := (meas.stay e (lh he) he (sh e (lh he)) j hj).trans
      (errs.stay j hj q W U q0 qr qs wp (cy e (lh he) j hj) up uu)
    have su := gap_sum I col (s*b) (s*((9*δ+η)*R+3*τ)) (fun u hu =>
      TrajectoryCenters.outside_row B M H (lh he) b τ ((9*δ+η)*R) (positive_overlap _ hQ) vb sh hu)
    have sn : 0 ≤ s := Nat.cast_nonneg _
    have sz : s ≤ 3 := by dsimp [s]; exact_mod_cast Nat.sub_le 3 j
    have nn : 0 ≤ (9*δ+η)*R+3*τ := by have hτ := positive_overlap n hQ; positivity
    have mean : |U-W*(s*b)| ≤ W*(27*δ+12*η)*R := by
      refine su.trans ?_; change W*_ ≤ _
      apply le_trans (b := W*(3*((9*δ+η)*R+3*τ)))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sz nn) wp
      · rw [mul_assoc W]; apply mul_le_mul_of_nonneg_left _ wp
        have ho : τ ≤ η*R := errs.overlap
        linarith only [ho]
    have h := combine raw (qbound q0 rp k1 (pow_nonneg rp _) r0 ep qr (cy e (lh he) j hj) mean)
    have id : W-q*(W*(s*b)) = (1-s*(q*b))*W := by ring
    rw [id] at h; exact h.trans_eq (by ring)
  · intro e he j hj
    refine (meas.single e (lh he) he j hj).trans ((add_le_add le_rfl (picked e he j hj)).trans ?_)
    refine (errs.single j hj q _ q0 qr qs (Nat.cast_nonneg _) (cy e (lh he) j (by omega))).trans ?_
    nlinarith only [mul_nonneg mp (pow_nonneg rp (2-j))]
  · intro e he
    refine (meas.double e (lh he)).trans ((errs.double q _ q0 qr (Nat.cast_nonneg _) (cy e (lh he) 0
      (by decide))).trans ?_)
    nlinarith only [mul_nonneg mp rp]

end NibbleStability

end FourFiveColouring
