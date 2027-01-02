/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.Probability.FiniteStatisticalDistance
public import MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion
import Mathlib.Tactic

/-!
# The sharp lower envelope for three independent observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, p. 225. Vadhan gives a
statistical product upper bound and a hybrid upper bound for computational tests. The exact lower
envelope and optimizing Bernoulli laws for three unrestricted observations are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.TripleSampleSeparation
open Finset
open MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion (tv)
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)
open MathlibExt.Probability.FiniteStatisticalDistance (productMass sum_productMass_eq_one)

/-- **Total positive excess.** On a finite alphabet, sum the positive excess of the second
table above the first. For probability tables this equals their statistical distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169, treats statistical distance between probability
laws. The formula also defines a directed excess for unnormalized tables here. -/
noncomputable abbrev excess {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ := tv q p

/-- **Three independent samples.** For a probability table on a finite alphabet, assign each
ordered triple the product of its three entries. Repeated symbols are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, p. 225, considers any number of independent draws. The present
construction specializes to three. -/
def draws {X : Type*} (p : X → ℝ) (x : X × X × X) : ℝ := p x.1 * (p x.2.1 * p x.2.2)

/-- **Agreement with ordinary total variation.** For two real tables on a finite alphabet
with the same total mass, their directed excess equals half the sum of their pointwise
absolute differences. For probability laws this identifies the statistic used below with
the usual symmetric distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(7), p. 169, states the half-norm identity for probability laws. The equal-mass
table identity here follows by splitting signs. -/
theorem half_norm {X : Type*} [Fintype X] (p q : X → ℝ) (h : ∑ x, p x = ∑ x, q x) :
    excess p q = (∑ x, |q x - p x|) / 2 := by
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  have e : ∑ x, (q x - p x) = 0 := by rw [sum_sub_distrib,h,sub_self]
  unfold excess tv; rw [sum_mul]
  conv_rhs => rw [← add_zero (∑ x, |q x - p x|), ← e, ← sum_add_distrib]
  apply sum_congr rfl; intro x _; rcases le_total (q x) (p x) with h₀ | h₀
  · rw [max_eq_right (sub_nonpos.mpr h₀),abs_of_nonpos (sub_nonpos.mpr h₀)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h₀),abs_of_nonneg (sub_nonneg.mpr h₀)]; ring

private noncomputable def lump {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (p : X → ℝ) (y : Y) := ∑ x, if f x = y then p x else 0

private lemma contract {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p q : X → ℝ) : excess (lump f p) (lump f q) ≤ excess p q := by
  classical
  unfold excess tv
  calc
    _ ≤ ∑ y, ∑ x, if f x = y then max (q x-p x) 0 else 0 := by
      apply sum_le_sum; intro y _; apply max_le
      · unfold lump; rw [← sum_sub_distrib]; apply sum_le_sum; intro x _
        split_ifs <;> simp
      · exact sum_nonneg fun x _ ↦ by split_ifs <;> positivity
    _ = _ := by rw [sum_comm]; simp

private lemma lump_pair {X Y : Type*} [Fintype X] [DecidableEq Y]
    {U V : Type*} [Fintype U] [DecidableEq V] (f : X → Y) (g : U → V)
    (p : X → ℝ) (q : U → ℝ) (y : Y) (v : V) :
    lump (Prod.map f g) (fun x ↦ p x.1*q x.2) (y,v) = lump f p y * lump g q v := by
  unfold lump; rw [Fintype.sum_prod_type, sum_mul]; apply sum_congr rfl; intro x _
  rw [mul_sum]; apply sum_congr rfl; intro u _; by_cases h : f x = y <;> by_cases e : g u = v <;>
    simp [Prod.map,h,e]

private lemma triple_contract {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p q : X → ℝ) :
    excess (draws (lump f p)) (draws (lump f q)) ≤ excess (draws p) (draws q) := by
  have eq (v : X → ℝ) : lump (Prod.map f (Prod.map f f)) (draws v) = draws (lump f v) := by
    funext ⟨a,b,c⟩; exact (lump_pair f (Prod.map f f) v (fun t ↦ v t.1*v t.2) a (b,c)).trans
      (congrArg (_ * ·) (lump_pair f f v v b c))
  exact eq p ▸ eq q ▸ contract (Prod.map f (Prod.map f f)) (draws p) (draws q)

private def coin (a : ℝ) (i : Bool) := if i then a else 1-a

private lemma reduce {X : Type*} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (P : ∑ x, p x = 1) (Q : ∑ x, q x = 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ b-a = excess p q ∧
      excess (draws (coin a)) (draws (coin b)) ≤ excess (draws p) (draws q) := by
  classical
  let f := fun x ↦ decide (p x < q x)
  have part (v : X → ℝ) (h : ∑ x, v x = 1) : lump f v false + lump f v true = 1 := by
    unfold lump; rw [← sum_add_distrib, ← h]; apply sum_congr rfl; intro x _; cases f x <;> simp
  have eq (v : X → ℝ) (h : ∑ x, v x = 1) : lump f v = coin (lump f v true) := by
    funext i; cases i <;> simp [coin]; linarith [part v h]
  have non (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (i : Bool) : 0 ≤ lump f v i := by
    apply sum_nonneg; intro x _; split_ifs <;> simp [hv]
  have dist : lump f q true - lump f p true = excess p q := by
    unfold lump excess tv; rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _
    dsimp [f]; by_cases h : p x < q x
    · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  refine ⟨lump f p true,lump f q true,non p hp _,?_,?_,dist,?_⟩
  · have H : 0 ≤ excess p q := sum_nonneg fun _ _ ↦ le_max_right _ _; linarith
  · linarith [non q hq false,part q Q]
  · have h := triple_contract f p q
    rw [eq p P,eq q Q] at h; exact h

private def m (a b : ℝ) := b*(1-b)^2-a*(1-a)^2
private def n (a b : ℝ) := b^2*(1-b)-a^2*(1-a)
private lemma binary {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    excess (draws (coin a)) (draws (coin b)) =
      b^3-a^3+3*max (n a b) 0+3*max (m a b) 0 := by
  have c : 0 ≤ b^3-a^3 := sub_nonneg.mpr (by gcongr)
  have f : (1-b)^3-(1-a)^3 ≤ 0 := sub_nonpos.mpr (by gcongr)
  simp only [excess,tv,Fintype.sum_prod_type,Fintype.sum_bool,draws,coin,Bool.false_eq_true,
    ↓reduceIte,m,n]; ring_nf at f c ⊢; rw [max_eq_right f,max_eq_left c]; ring


/-- **Sharp three-observation lower envelope.** For a real number $d$, this is
$d(2+\sqrt{4-3d^2})/3$, where $\sqrt{\cdot}$ is the real square root, which is $0$ for a
negative argument. For $d$ in $[0,1]$ it is sharp over all pairs of probability laws on finite
alphabets at one-draw total variation distance $d$: every such pair has three-draw distance at
least this value (`lower`), and some pair on two symbols has exactly this value (`attainment`).
It is not the three-draw distance of every such pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(5)–(7), p. 169, gives data processing and a product upper bound. This exact
lower curve is derived here. -/
noncomputable def floorGap (d : ℝ) : ℝ := d * ((2 + √(4-3*d^2))/3)

private noncomputable def A (t d : ℝ) := 3*(1-t)^2+d^2/4
private noncomputable def B (t d : ℝ) := 6*t*(1-t)-d^2/2
private noncomputable def C (t d : ℝ) := 3*t^2+d^2/4
private noncomputable def center (d : ℝ) := (4-√(4-3*d^2))/6

private lemma corner {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    d/2 ≤ center d ∧ center d ≤ 1/2 ∧ A (center d) d = (2+√(4-3*d^2))/3 ∧
    B (center d) d = (2+√(4-3*d^2))/3 := by
  have sq : d^2 ≤ 1 := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]
  have hs := Real.sq_sqrt (show 0 ≤ 4-3*d^2 by linarith)
  have pos := Real.sqrt_nonneg (4-3*d^2)
  have one : 1 ≤ √(4-3*d^2) := by nlinarith [sq_nonneg (1-√(4-3*d^2))]
  have up : √(4-3*d^2) ≤ 4-3*d := by
    by_contra! h
    have L := mul_pos (sub_pos.mpr h) (show 0 < √(4-3*d^2)+(4-3*d) by linarith)
    nlinarith [sq_nonneg (1-d)]
  dsimp [center,A,B]; refine ⟨by linarith,by linarith,?_,?_⟩ <;> nlinarith

private lemma borders {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let t := (a+b)/2; let d := b-a; let v := excess (draws (coin a)) (draws (coin b))
    d*A t d ≤ v ∧ d*B t d ≤ v ∧ d*C t d ≤ v := by
  dsimp; rw [binary ha hab hb]
  have h₁ := le_max_left (n a b) 0; have h₂ := le_max_left (m a b) 0
  have h₃ := le_max_right (n a b) 0; have h₄ := le_max_right (m a b) 0
  dsimp [m,n,A,B,C] at *; constructor
  · nlinarith only [h₁,h₂]
  constructor <;> ring_nf at * <;> linarith

-- Bridges from the directed excess and the ordered-triple tables to the shared finite APIs
-- `MarkovMixing.tvDist` (half the `ℓ¹` distance) and `FiniteStatisticalDistance.productMass`.
private lemma tvDist_eq_excess {X : Type*} [Fintype X] (p q : X → ℝ)
    (h : ∑ x, p x = ∑ x, q x) : tvDist p q = excess p q := by
  rw [half_norm p q h, tvDist_eq_sum_abs_sub_div_two]
  congr 1; exact sum_congr rfl fun x _ ↦ abs_sub_comm _ _

private def triple (X : Type*) : X × X × X ≃ (Fin 3 → X) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl

private lemma productMass_triple {X : Type*} (p : X → ℝ) (x : X × X × X) :
    productMass (fun _ : Fin 3 ↦ p) (triple X x) = draws p x := by
  simp only [productMass, Fin.prod_univ_three]; exact (mul_assoc _ _ _)

private lemma sum_draws {X : Type*} [Fintype X] (p : X → ℝ) (P : ∑ x, p x = 1) :
    ∑ x, draws p x = 1 := by
  rw [← sum_productMass_eq_one (p := fun _ : Fin 3 ↦ p) (fun _ ↦ P),
    ← (triple X).sum_comp]
  exact sum_congr rfl fun x _ ↦ (productMass_triple p x).symm

private lemma tvDist_productMass {X : Type*} [Fintype X] (p q : X → ℝ) (P : ∑ x, p x = 1)
    (Q : ∑ x, q x = 1) :
    tvDist (productMass (fun _ : Fin 3 ↦ p)) (productMass (fun _ : Fin 3 ↦ q)) =
      excess (draws p) (draws q) := by
  rw [← tvDist_eq_excess _ _ (by rw [sum_draws p P, sum_draws q Q]),
    tvDist_eq_sum_abs_sub_div_two, tvDist_eq_sum_abs_sub_div_two, ← (triple X).sum_comp]
  simp only [productMass_triple]

/-- **Every pair of finite laws separates by at least the envelope.** Let $p$ and $q$ be
probability laws on a finite alphabet: nonnegative real tables, each summing to $1$. Let $d$ be
their total variation distance `MarkovMixing.tvDist p q`, half the sum of $|p(x)-q(x)|$. Then the
total variation distance between the laws of three independent draws from $p$ and from $q$
(the product tables `FiniteStatisticalDistance.productMass` indexed by `Fin 3`) is at least
`floorGap d`, that is $d(2+\sqrt{4-3d^2})/3$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(5)–(7), p. 169, and §7.3.1, Proposition 7.14, p. 225. The former bounds product
distance from above; the latter gives computational indistinguishability loss at most the number
of copies times the initial loss. The statistical lower bound here is separate. -/
theorem lower {X : Type*} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) (P : ∑ x, p x = 1) (Q : ∑ x, q x = 1) :
    floorGap (tvDist p q) ≤
      tvDist (productMass (fun _ : Fin 3 ↦ p)) (productMass (fun _ : Fin 3 ↦ q)) := by
  rw [tvDist_productMass p q P Q, tvDist_eq_excess p q (P.trans Q.symm)]
  obtain ⟨a,b,ha,hab,hb,dist,h⟩ := reduce p q hp hq P Q
  let d := b-a; let t := (a+b)/2; let u := center d
  have h₀ : 0 ≤ d := sub_nonneg.mpr hab
  have h₁ : d ≤ 1 := by dsimp [d]; linarith
  have ⟨bounds,half,eqA,eqB⟩ := corner h₀ h₁
  obtain ⟨left,mid,right⟩ := borders ha hab hb
  rw [← dist]; change d*((2+√(4-3*d^2))/3) ≤ _
  apply le_trans _ h
  by_cases hL : t ≤ u
  · apply le_trans _ left; apply mul_le_mul_of_nonneg_left _ h₀; rw [← eqA]
    change A u d ≤ A t d; dsimp [A]
    have H : 0 ≤ 1-u := by dsimp [u]; linarith
    have L : 1-u ≤ 1-t := by linarith
    nlinarith [sq_le_sq' (by linarith : -(1-t) ≤ 1-u) L]
  by_cases hR : 1-u ≤ t
  · apply le_trans _ right; apply mul_le_mul_of_nonneg_left _ h₀; rw [← eqA]
    change A u d ≤ C t d; dsimp [A,C]; gcongr; dsimp [u] at *; linarith
  · apply le_trans _ mid; apply mul_le_mul_of_nonneg_left _ h₀; rw [← eqB]
    change B u d ≤ B t d; dsimp [B]; nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hL))
      (sub_nonneg.mpr (le_of_not_ge hR))]

-- The optimizing success probabilities lie at offsets $d/2$ on either side of
-- $(4-\sqrt{4-3d^2})/6$; for intermediate distances their midpoint is not one half.
/-- **Binary attainment, including equal and disjoint laws.** For every real $d$ with
$0 \le d \le 1$ there are probability laws $p$ and $q$ on `Bool` (nonnegative, each summing to
$1$) with total variation distance `MarkovMixing.tvDist p q = d` whose three-draw product laws
(`FiniteStatisticalDistance.productMass` indexed by `Fin 3`) have total variation distance exactly
`floorGap d`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, Proposition 7.14, p. 225, proves an upper bound for computational tests on repeated
independent samples. The optimizing pair for unrestricted statistical distance is constructed
here. -/
theorem attainment (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1) :
    ∃ p q : Bool → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧ (∑ x, p x) = 1 ∧
      (∑ x, q x) = 1 ∧ tvDist p q = d ∧
      tvDist (productMass (fun _ : Fin 3 ↦ p)) (productMass (fun _ : Fin 3 ↦ q)) =
        floorGap d := by
  suffices H : ∃ p q : Bool → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧ (∑ x, p x) = 1 ∧
      (∑ x, q x) = 1 ∧ excess p q = d ∧ excess (draws p) (draws q) = floorGap d by
    obtain ⟨p,q,hp,hq,P,Q,h₁,h₂⟩ := H
    exact ⟨p,q,hp,hq,P,Q,(tvDist_eq_excess p q (P.trans Q.symm)).trans h₁,
      (tvDist_productMass p q P Q).trans h₂⟩
  let u := center d; let a := u-d/2; let b := u+d/2
  obtain ⟨lo,half,eqA,eqB⟩ := corner hd hu
  have ha : 0 ≤ a := by dsimp [a,u]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb : b ≤ 1 := by dsimp [b,u]; linarith
  have dif : b-a = d := by dsimp [a,b]; ring
  have eq : m a b = 0 := by
    change m (u-d/2) (u+d/2) = 0; dsimp [m]; change A u d = _ at eqA
    change B u d = _ at eqB; unfold A at eqA; unfold B at eqB
    linear_combination (d/3) * (eqA-eqB)
  have hN : 0 ≤ n a b := by
    have e : n a b + m a b = d*(1-2*u) := by dsimp [n,m,a,b]; ring
    rw [eq,add_zero] at e; rw [e]; exact mul_nonneg hd (by change 0 ≤ 1-2*center d; linarith)
  refine ⟨coin a,coin b,?_,?_,?_,?_,?_,?_⟩
  · intro x; cases x <;> simp [coin] <;> linarith
  · intro x; cases x <;> simp [coin] <;> linarith
  · simp [coin]
  · simp [coin]
  · simp [excess,tv,coin,dif, max_eq_left hd, max_eq_right (by linarith : a-b ≤ 0)]
  · rw [binary ha hab hb,eq,max_self,max_eq_left hN]; unfold floorGap; rw [← eqB]
    change b^3-a^3+3*n a b+3*0 = d*B u d; dsimp [a,b,n,B]; ring

end MathlibExt.Probability.TripleSampleSeparation
