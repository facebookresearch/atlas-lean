/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A default bid and a fee-bearing amendment under currency conversion -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ForeignBidAmendmentCeiling

/-- **Protection at an exchange rate by one of two authorized bids.** Domestic value
is one. At public conversion rate $r$, select either default nominal bid $x$ or
amended nominal bid $y$, before learning the competing price. The latter costs
an additional domestic fee $f$. Measure protection against the worst forgone
surplus at a second price: the absolute discrepancy of the domestic bid from one,
plus any amendment fee. The tolerated total loss is $e$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, specifies the
second-price payment. The two authorizations and amendment budget are defined here. -/
def protects (e f x y r : ℝ) := |r * x - 1|≤e ∨ |r * y - 1|+f≤e

/-- **Maximum amendment fees leave two orientations with different filing frequencies.**
Let $K>J>1$ and allow every conversion rate from one through $KJ$. Put
$a=2/(K+1)$, $b=2/(J+1)$, and tolerate loss $1-a$. The greatest feasible fee is
$b-a$. At that fee the only ordered bids (default, amended) are $(a,b/K)$ and
$(a/J,b)$. The first requires amendment above $K$ and the second below $J$;
the rate interval requiring the fee is $K$ times longer in the first orientation.
Rates exactly at the switching point do not require filing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, provides the
auction convention. The fee ceiling and switching intervals are derived here. -/
theorem ceiling (K J : ℝ) (hj : 1 < J) (hk : J < K) :
    let R := K * J; let I := Set.Icc (1 : ℝ) R
    let a := 2 / (K + 1); let b := 2 / (J + 1); let e := 1 - a; let c := b - a
    let ok := fun f x y => ∀ r ∈ I, protects e f x y r
    (∀ f, 0≤f → ((∃ x y, ok f x y) ↔ f≤c)) ∧
      (∀ x y, ok c x y ↔ (x=a ∧ y=b / K) ∨ (x=a / J ∧ y=b)) ∧
        (∀ r ∈ I, (e < |r * a - 1| ↔ K<r) ∧ (e < |r * (a / J) - 1| ↔ r<J)) ∧ R - K=K * (J - 1) := by
  intro R I a b e c ok
  have jp : 0<J := by linarith
  have kp : 0<K := by linarith
  have ka := (show a * (K + 1)=2 from div_mul_cancel₀ _ (by linarith))
  have jb := (show b * (J + 1)=2 from div_mul_cancel₀ _ (by linarith))
  have ap : 0<a := div_pos (by norm_num) (by linarith)
  have bp : 0<b := div_pos (by norm_num) (by linarith)
  have big : K<R := by dsimp [R]; nlinarith only [mul_pos kp (sub_pos.mpr hj)]
  have beg : (1 : ℝ) ∈ I := ⟨le_rfl, by linarith⟩; have endR : R ∈ I := ⟨beg.2, le_rfl⟩
  have first z : |z - 1|≤e ↔ a≤z ∧ z≤K * a := by
    rw [abs_le]; dsimp [e]
    constructor <;> rintro ⟨l, u⟩ <;> constructor <;> linarith only [l, u, ka]
  have second z : |z - 1|+c≤e ↔ b≤z ∧ z≤J * b := by
    rw [← le_sub_iff_add_le, abs_le]; dsimp [e, c]
    constructor <;> rintro ⟨l, u⟩ <;> constructor <;> linarith only [l, u, jb]
  let band := fun (z k t : ℝ) => z≤t ∧ t≤k * z
  have raw x y r : protects e c x y r ↔ band a K (r * x) ∨ band b J (r * y) :=
    or_congr (first _) (second _)
  have oriented (A B k j x y : ℝ) (pa : 0<A) (pb : 0<B) (pk : 1<k) (pj : 1<j)
      (prod : k * j=R) (all : ∀ r ∈ I, band A k (r * x) ∨ band B j (r * y))
      (left : band A k x) (right : band B j (R * y)) : x=A ∧ y=B / k := by
    have px := pa.trans_le left.1; have pk' : 0<k := by linarith
    have py : 0<y := by
      by_contra! bad
      nlinarith only [right.1, mul_nonpos_of_nonneg_of_nonpos (by linarith [beg.2] : 0≤R) bad, pb]
    let z := k * A / x; let t := B / y
    have zx : z * x=k * A := div_mul_cancel₀ _ px.ne'
    have ty : t * y=B := div_mul_cancel₀ _ py.ne'
    have start : 1≤z := (le_div_iff₀ px).2 (by linarith only [left.2])
    have last : t≤R := (div_le_iff₀ py).2 right.1
    have overlap : t≤z := by
      by_contra! gap; let mid := (t + z) / 2
      have mm : mid ∈ I := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      rcases all mid mm with low|high
      · nlinarith only [low.2, zx, mul_pos px (show 0<mid - z by dsimp [mid]; linarith)]
      · nlinarith only [high.1, ty, mul_pos py (show 0<t - mid by dsimp [mid]; linarith)]
    have zk : z≤k := (div_le_iff₀ px).2 (mul_le_mul_of_nonneg_left left.1 pk'.le)
    have kt : k≤t := by
      apply (le_div_iff₀ py).2; apply (mul_le_mul_iff_right₀ (by linarith : 0<j)).1
      nlinarith only [right.2, congrArg (·*y) prod]
    have ze := le_antisymm zk (kt.trans overlap); have te := le_antisymm (overlap.trans zk) kt
    rw [ze] at zx; rw [te] at ty
    exact ⟨mul_left_cancel₀ pk'.ne' zx, (eq_div_iff pk'.ne').2 (by linarith only [ty])⟩
  have build (A B k j : ℝ) (pa : 0<A) (pb : 0<B) (pk : 0<k) (prod : k * j=R) r (hr : r ∈ I) :
      band A k (r * A) ∨ band B j (r * (B / k)) := by
    rcases le_total r k with l|u
    · left; exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right hr.1 pa.le],
        mul_le_mul_of_nonneg_right l pa.le⟩
    · right; have pos := div_pos pb pk; have eq := div_mul_cancel₀ B pk.ne'
      refine ⟨by nlinarith only [mul_le_mul_of_nonneg_right u pos.le, eq], ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_right hr.2 pos.le,
        congrArg (·*(B / k)) prod, congrArg (j*·) eq]
  have classify x y : ok c x y ↔ (x=a ∧ y=b / K) ∨ (x=a / J ∧ y=b) := by
    constructor
    · intro wins; have all r (hr : r ∈ I) := (raw _ _ _).1 (wins r hr)
      have l := all 1 beg; simp only [one_mul] at l
      have r := all R endR; rcases l with l|l <;> rcases r with r|r
      · exfalso; nlinarith only [r.2, mul_le_mul_of_nonneg_left l.1 (by linarith [beg.2] : 0≤R),
          mul_pos ap (sub_pos.mpr big)]
      · exact Or.inl (oriented _ _ _ _ _ _ ap bp (by linarith) hj rfl all l r)
      · obtain ⟨u, v⟩ := oriented _ _ _ _ _ _ bp ap hj (by linarith) (mul_comm J K)
          (fun i hi => (all i hi).symm) l r; exact Or.inr ⟨v, u⟩
      · exfalso; nlinarith only [r.2, mul_le_mul_of_nonneg_left l.1 (by linarith [beg.2] : 0≤R),
          mul_pos bp (show 0<R - J by linarith)]
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) r hr <;> apply (raw _ _ _).2
      · exact build a b K J ap bp kp rfl r hr
      · exact (build b a J K bp ap jp (mul_comm J K) r hr).symm
  refine ⟨?_, classify, ?_, by dsimp [R]; ring⟩
  · intro f _; constructor
    · rintro ⟨x, y, good⟩; by_contra! too
      have old : ok c x y := fun r hr => (good r hr).imp_right (fun z => by linarith only [z, too])
      rcases (classify _ _).1 old with ⟨l, r⟩|⟨l, r⟩
      · have hit := good R endR; rw [l, r] at hit
        have eq : R * (b / K)=J * b := by dsimp [R]; field_simp
        rcases hit with hit|hit
        · nlinarith only [((first _).1 hit).2, mul_pos ap (sub_pos.mpr big)]
        · rw [eq] at hit; dsimp [c, e] at too hit
          linarith only [le_abs_self (J * b - 1), too, hit, jb]
      · have hit := good 1 beg; rw [l, r] at hit
        change |1 * (a / J) - 1|≤e ∨ |1 * b - 1|+f≤e at hit
        simp only [one_mul] at hit
        rcases hit with hit|hit
        · have le := ((first _).1 hit).1; have z := (le_div_iff₀ jp).1 le
          nlinarith only [z, mul_pos ap (sub_pos.mpr hj)]
        · dsimp [c, e] at hit too; linarith only [neg_le_abs (b - 1), hit, too]
    · intro cheap; have h := (classify a (b / K)).2 (Or.inl ⟨rfl, rfl⟩)
      exact ⟨a, b / K, fun r hr => (h r hr).imp_right (fun l => by linarith only [l, cheap])⟩
  · intro r hr; constructor <;> rw [← not_le, not_iff_comm] <;> push Not
    · rw [first]; constructor
      · intro z; exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right hr.1 ap.le],
          mul_le_mul_of_nonneg_right z ap.le⟩
      · exact fun z => (mul_le_mul_iff_left₀ ap).1 z.2
    · rw [first]; have eq := div_mul_cancel₀ a jp.ne'
      constructor
      · intro z
        refine ⟨by nlinarith only [eq, mul_le_mul_of_nonneg_right z (div_pos ap jp).le], ?_⟩
        nlinarith only [mul_le_mul_of_nonneg_right hr.2 (div_pos ap jp).le,
          congrArg (·*(a / J)) (show R=K * J from rfl), congrArg (K*·) eq]
      · intro z; apply (mul_le_mul_iff_left₀ (div_pos ap jp)).1; linarith only [eq, z.1]

end MathlibExt.GameTheory.ForeignBidAmendmentCeiling
