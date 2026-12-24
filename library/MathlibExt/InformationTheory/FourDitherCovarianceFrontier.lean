/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace InformationTheory

section Model
open MeasureTheory Set

/-- **Rounding indicator of one offset.** At phase $\varphi$, the offset $o$ rounds the input
fraction $p$ upward, with value one, when $\varphi-o$ taken modulo one lies in $[0,p)$, that is,
when the phase falls in the arc of length $p$ starting at $o$; otherwise the value is zero. -/
public noncomputable def roundUp (o p φ : ℝ) : ℝ := if Int.fract (φ - o) < p then 1 else 0

/-- **Mean under the uniform phase.** The integral of $g$ over $[0,1)$, the expectation of
$g(\varphi)$ for a phase $\varphi$ uniform on $[0,1)$. -/
public noncomputable def phaseMean (g : ℝ → ℝ) : ℝ := ∫ φ in Ico (0 : ℝ) 1, g φ

/-- **Covariance of two roundings under a shared phase.** For offsets $o_1,o_2$ and input
fraction $p$, the covariance of `roundUp o₁ p` and `roundUp o₂ p` under the uniform phase. -/
public noncomputable def pairCov (o₁ o₂ p : ℝ) : ℝ :=
  phaseMean (fun φ => roundUp o₁ p φ * roundUp o₂ p φ) -
    phaseMean (roundUp o₁ p) * phaseMean (roundUp o₂ p)

private lemma phaseMean_eq (g : ℝ → ℝ) : phaseMean g = ∫ φ in (0 : ℝ)..1, g φ := by
  rw [phaseMean, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

private lemma phaseMean_shift (g : ℝ → ℝ) (hg : Function.Periodic g 1) (o : ℝ) :
    phaseMean (fun φ => g (φ - o)) = phaseMean g := by
  rw [phaseMean_eq, phaseMean_eq, intervalIntegral.integral_comp_sub_right,
    show (1 : ℝ) - o = -o + 1 by ring, zero_sub, hg.intervalIntegral_add_eq (-o) 0, zero_add]

private lemma roundUp_eq_indicator (o p : ℝ) :
    roundUp o p = {φ | Int.fract (φ - o) < p}.indicator 1 := by
  funext φ; simp [roundUp, Set.indicator_apply]

private lemma measurableSet_arc (o p : ℝ) : MeasurableSet {φ : ℝ | Int.fract (φ - o) < p} :=
  measurableSet_lt ((measurable_fract).comp (measurable_id.sub_const o)) measurable_const

private lemma phaseMean_indicator {s : Set ℝ} (hs : MeasurableSet s) :
    phaseMean (s.indicator 1) = (volume (s ∩ Ico (0 : ℝ) 1)).toReal := by
  rw [phaseMean, integral_indicator_one hs, Measure.real, Measure.restrict_apply hs]

private lemma roundUp_fract (d p φ : ℝ) : roundUp d p φ = roundUp (Int.fract d) p φ := by
  simp only [roundUp]
  rw [show φ - d = (φ - Int.fract d) - (⌊d⌋ : ℤ) by
    have := Int.fract_add_floor d; linarith, Int.fract_sub_intCast]

private lemma fract_of_mem {ψ : ℝ} (h : ψ ∈ Ico (0 : ℝ) 1) : Int.fract ψ = ψ :=
  Int.fract_eq_self.mpr ⟨h.1, h.2⟩

private lemma fract_sub_of_mem {ψ d : ℝ} (h : ψ ∈ Ico (0 : ℝ) 1) (hd : d ∈ Ico (0 : ℝ) 1) :
    Int.fract (ψ - d) = if d ≤ ψ then ψ - d else ψ - d + 1 := by
  split_ifs with hψ
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith [h.2, hd.1]⟩
  · rw [Int.fract_eq_iff]
    exact ⟨by linarith [h.1, hd.2], by linarith [h.1], -1, by push_cast; ring⟩

/-- **Each rounding is unbiased.** For $0\le p\le1$, every offset rounds upward with
probability $p$ under the uniform phase. -/
public theorem phaseMean_roundUp (o p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    phaseMean (roundUp o p) = p := by
  have per : Function.Periodic (roundUp 0 p) 1 := by
    intro φ; simp only [roundUp, sub_zero, Int.fract_add_one]
  have shift := phaseMean_shift (roundUp 0 p) per o
  have e : (fun φ => roundUp 0 p (φ - o)) = roundUp o p := by
    funext φ; simp [roundUp]
  rw [e] at shift; rw [shift, roundUp_eq_indicator, phaseMean_indicator (measurableSet_arc 0 p)]
  have : {φ : ℝ | Int.fract (φ - 0) < p} ∩ Ico 0 1 = Ico 0 p := by
    ext ψ; simp only [mem_inter_iff, mem_ofPred_eq, sub_zero, mem_Ico]
    constructor
    · rintro ⟨a, b, c⟩; rw [fract_of_mem ⟨b, c⟩] at a; exact ⟨b, a⟩
    · rintro ⟨b, a⟩
      have c : ψ < 1 := lt_of_lt_of_le a hp.2
      exact ⟨by rw [fract_of_mem ⟨b, c⟩]; exact a, b, c⟩
  rw [this, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [hp.1]), sub_zero]

private lemma joint_mass (d p : ℝ) (hd : d ∈ Ico (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    phaseMean (fun ψ => roundUp 0 p ψ * roundUp d p ψ) = max 0 (p - d) + max 0 (p + d - 1) := by
  have e : (fun ψ => roundUp 0 p ψ * roundUp d p ψ) =
      ({φ : ℝ | Int.fract (φ - 0) < p} ∩ {φ | Int.fract (φ - d) < p}).indicator 1 := by
    rw [inter_indicator_one, ← roundUp_eq_indicator, ← roundUp_eq_indicator]; rfl
  rw [e, phaseMean_indicator ((measurableSet_arc 0 p).inter (measurableSet_arc d p))]
  have set_eq : ({φ : ℝ | Int.fract (φ - 0) < p} ∩ {φ | Int.fract (φ - d) < p}) ∩ Ico 0 1 =
      Ico d p ∪ Ico 0 (p + d - 1) := by
    ext ψ; simp only [mem_inter_iff, mem_ofPred_eq, sub_zero, mem_Ico, mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, c, c'⟩
      rw [fract_of_mem ⟨c, c'⟩] at a; rw [fract_sub_of_mem ⟨c, c'⟩ hd] at b
      split_ifs at b with h
      · exact Or.inl ⟨h, a⟩
      · exact Or.inr ⟨c, by linarith⟩
    · rintro (⟨h, a⟩ | ⟨c, a⟩)
      · have c' : ψ < 1 := lt_of_lt_of_le a hp.2
        have c : 0 ≤ ψ := le_trans hd.1 h
        refine ⟨⟨by rw [fract_of_mem ⟨c, c'⟩]; exact a, ?_⟩, c, c'⟩
        rw [fract_sub_of_mem ⟨c, c'⟩ hd]; simp only [h, ↓reduceIte]; linarith [hd.1]
      · have c' : ψ < 1 := by linarith [hp.2, hd.2]
        refine ⟨⟨by rw [fract_of_mem ⟨c, c'⟩]; linarith [hd.2], ?_⟩, c, c'⟩
        rw [fract_sub_of_mem ⟨c, c'⟩ hd]
        split_ifs with h
        · linarith [hp.2]
        · linarith
  have disj : Disjoint (Ico d p) (Ico 0 (p + d - 1)) := by
    rw [Set.disjoint_left]; rintro ψ ⟨h, _⟩ ⟨_, a⟩; linarith [hp.2]
  rw [set_eq, measure_union disj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_comm (p - d), max_comm (p + d - 1 - 0), sub_zero]

/-- **The pair covariance of two roundings.** For $0\le p\le1$, let $t$ be $o_2-o_1$ modulo
one and $q=\min(p,1-p)$. The covariance of the two roundings is
$\max(0,q-\min(t,1-t))-q^2$: it depends only on the circular distance $\min(t,1-t)$ of the
offsets, through the closed form used in `four_dither_covariance_frontier`. -/
public theorem pairCov_eq (o₁ o₂ p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    pairCov o₁ o₂ p =
      (let t := Int.fract (o₂ - o₁); let q := min p (1 - p)
        max 0 (q - min t (1 - t)) - q ^ 2) := by
  set d := Int.fract (o₂ - o₁) with hdef
  have hd : d ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have per : Function.Periodic (fun ψ => roundUp 0 p ψ * roundUp d p ψ) 1 := by
    intro φ; simp only [roundUp, sub_zero, Int.fract_add_one,
      show φ + 1 - d = (φ - d) + 1 by ring]
  have shift := phaseMean_shift _ per o₁
  have e : (fun φ => roundUp 0 p (φ - o₁) * roundUp d p (φ - o₁)) =
      fun φ => roundUp o₁ p φ * roundUp o₂ p φ := by
    funext φ
    rw [hdef, ← roundUp_fract]
    simp only [roundUp, sub_zero, show φ - o₁ - (o₂ - o₁) = φ - o₂ by ring]
  rw [e] at shift
  rw [pairCov, shift, joint_mass d p hd hp, phaseMean_roundUp _ _ hp, phaseMean_roundUp _ _ hp]
  obtain ⟨d0, d1⟩ := hd; obtain ⟨p0, p1⟩ := hp
  simp only []
  rcases le_total p (1 / 2) with hp2 | hp2 <;> rcases le_total d (1 / 2) with hd2 | hd2
  · rw [min_eq_left (by linarith : p ≤ 1 - p), min_eq_left (by linarith : d ≤ 1 - d),
      max_eq_left (by linarith : p + d - 1 ≤ 0)]; ring
  · rw [min_eq_left (by linarith : p ≤ 1 - p), min_eq_right (by linarith : 1 - d ≤ d),
      max_eq_left (by linarith : p - d ≤ 0)]
    rw [show p - (1 - d) = p + d - 1 by ring]; ring
  · rw [min_eq_right (by linarith : 1 - p ≤ p), min_eq_left (by linarith : d ≤ 1 - d),
      max_eq_right (by linarith : 0 ≤ p - d)]
    rcases le_total (p + d - 1) 0 with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ 1 - p - d)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 1 - p - d ≤ 0)]; ring
  · rw [min_eq_right (by linarith : 1 - p ≤ p), min_eq_right (by linarith : 1 - d ≤ d),
      max_eq_right (by linarith : 0 ≤ p + d - 1)]
    rcases le_total (p - d) 0 with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ 1 - p - (1 - d))]; ring
    · rw [max_eq_right h, max_eq_left (by linarith : 1 - p - (1 - d) ≤ 0)]; ring

private lemma dist_fract {δ : ℝ} (h : δ ∈ Icc (0 : ℝ) 1) :
    min (Int.fract δ) (1 - Int.fract δ) = min δ (1 - δ) := by
  rcases h.2.lt_or_eq with h1 | h1
  · rw [Int.fract_eq_self.mpr ⟨h.1, h1⟩]
  · subst h1; simp

private lemma pairCov_of_diff {o₁ o₂ δ p : ℝ} (h : o₂ - o₁ = δ) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    pairCov o₁ o₂ p = (let q := min p (1 - p); max 0 (q - min δ (1 - δ)) - q ^ 2) := by
  rw [pairCov_eq _ _ _ hp]; simp only [h, dist_fract hδ]

/-- **The six pair covariances of four offsets.** Place offsets $0,x,x+y,x+y+z$ on the circle,
with nonnegative gaps $x,y,z,w$ summing to one. For $0\le p\le1$, the covariances of the six
pairs of roundings are the values of the closed form `cov d p` of
`four_dither_covariance_frontier` at the six distances `dist x`, `dist y`, `dist z`,
`dist w`, `dist (x + y)` and `dist (y + z)` listed there. -/
public theorem four_offsets_pairCov (x y z w p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (sum : x + y + z + w = 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    let dist := fun t : ℝ => min t (1 - t)
    let cov := fun d p : ℝ => let q := min p (1 - p); max 0 (q - d) - q ^ 2
    [pairCov 0 x p, pairCov x (x + y) p, pairCov (x + y) (x + y + z) p, pairCov 0 (x + y + z) p,
        pairCov 0 (x + y) p, pairCov x (x + y + z) p] =
      [dist x, dist y, dist z, dist w, dist (x + y), dist (y + z)].map (fun d => cov d p) := by
  intro dist cov
  have i (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : a ∈ Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, dist, cov]
  refine ⟨pairCov_of_diff (by ring) (i _ hx (by linarith)) hp,
    pairCov_of_diff (by ring) (i _ hy (by linarith)) hp,
    pairCov_of_diff (by ring) (i _ hz (by linarith)) hp, ?_,
    pairCov_of_diff (by ring) (i _ (by linarith) (by linarith)) hp,
    pairCov_of_diff (by ring) (i _ (by linarith) (by linarith)) hp⟩
  rw [pairCov_of_diff (show x + y + z - 0 = 1 - w by linarith) (i _ (by linarith) (by linarith)) hp,
    show 1 - (1 - w) = w by ring, min_comm (1 - w) w]

end Model


/-- **Four shifted roundings have three regimes of optimal positive covariance.**
Place four offsets on a circle of circumference one, allowing coincidences. Each rounds a
common input fraction $p$ upward when the same uniform phase falls in its arc of length $p$.
Given $0\le b\le1/2$, require every pair covariance, for every $p$ in the unit interval,
to be at least $-b^2$. Then the least attainable upper bound on all those covariances is
$1/4-A$, where $A=\max(b/3,\min(3b-1,b/2))$. More precisely, for every $0\le a\le1/4$,
the upper bound $1/4-a$ is simultaneously attainable exactly when $a\le A$. Thus the
largest usable spacing follows $b/3$ up to $b=3/8$, then $3b-1$ up to $b=2/5$, then $b/2$.
In the middle interval an optimal design has successive gaps $1-2b,3b-1,1-2b,b$; it does
not put the four offsets on one short arc. Only the shared phase is random; the offsets stay
fixed across input fractions. Here `cov d p` is the covariance of two roundings whose offsets
are at circular distance $d$, and `ds` lists the six pair distances; `pairCov_eq` and
`four_offsets_pairCov` prove this for the phase uniform on $[0,1)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §24.1, p. 477, discusses scalar quantization.
Proved here: the attainable covariance budgets for four phase-shifted roundings.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_dither_covariance_frontier (b : ℝ)
    (band : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let dist:=fun t : ℝ=>min t (1-t)
    let cov:=fun d p : ℝ=>let q:=min p (1-p); max 0 (q-d)-q^2
    let ds:=fun x y z w : ℝ=>[dist x,dist y,dist z,dist w,dist (x+y),dist (y+z)]
    let fits:=fun a x y z w : ℝ=>0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤w ∧ x+y+z+w=1 ∧
      ∀ d∈ds x y z w,∀ p∈Set.Icc (0:ℝ) 1, -(b^2)≤cov d p ∧ cov d p≤1/4-a
    let A:=max (b/3) (min (3*b-1) (b/2))
    (∀ a∈Set.Icc (0:ℝ) (1/4),(∃ x y z w,fits a x y z w) ↔ a≤A) ∧
      (3/8≤b → b≤2/5 → fits A (1-2*b) (3*b-1) (1-2*b) b) := by
  intro D C ds fits A; rcases band with ⟨lo,hi⟩
  have metric a d (ha : a∈Set.Icc (0:ℝ) (1/4)) (hd : d∈Set.Icc (0:ℝ) (1/2)) :
      (∀ p∈Set.Icc (0:ℝ) 1, -(b^2)≤C d p ∧ C d p≤1/4-a) ↔ a≤d ∧ d≤b := by
    rcases ha with ⟨_,ah⟩; rcases hd with ⟨dl,dh⟩; constructor
    · intro h; have left:=(h d ⟨dl,by linarith⟩).1
      have right:=(h (1/2) (by constructor <;> norm_num)).2
      dsimp only [C] at left right
      rw [min_eq_left (by linarith : d≤1-d),sub_self,max_self] at left
      norm_num at right
      refine ⟨by linarith [right.2],?_⟩
      by_contra! bad; nlinarith only [left,mul_pos (sub_pos.mpr bad) (by linarith : 0<d+b)]
    · rintro ⟨ad,db⟩ p ⟨pl,pu⟩; let q:=min p (1-p)
      have qp : 0≤q := le_min pl (by linarith); have qu : q≤1/2 := by
        apply min_le_iff.mpr; by_cases h : p≤1/2
        · exact Or.inl h
        · exact Or.inr (by linarith)
      change -(b^2)≤max 0 (q-d)-q^2 ∧ max 0 (q-d)-q^2≤1/4-a
      rcases le_total q d with h|h
      · rw [max_eq_left (by linarith)]; constructor
        · nlinarith only [sq_le_sq' (by linarith : -b≤q) (h.trans db)]
        · nlinarith only [sq_nonneg q,ah]
      · rw [max_eq_right (by linarith)]; constructor
        · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤1-q-d by linarith),
            sq_le_sq' (by linarith : -b≤d) db]
        · nlinarith only [sq_nonneg (q-1/2),ad]
  have distbox t (h : t∈Set.Icc (0:ℝ) 1) : D t∈Set.Icc (0:ℝ) (1/2) := by
    refine ⟨le_min h.1 (by linarith [h.2]),min_le_iff.mpr ?_⟩
    by_cases g : t≤1/2
    · exact Or.inl g
    · exact Or.inr (by linarith)
  let good:=fun a t : ℝ=>a≤t ∧ a≤1-t ∧ (t≤b ∨ 1-t≤b)
  have unfoldFit a x y z w (ha : a∈Set.Icc (0:ℝ) (1/4)) (hx : 0≤x) (hy : 0≤y)
      (hz : 0≤z) (hw : 0≤w) (sum : x+y+z+w=1) : fits a x y z w ↔
      good a x ∧ good a y ∧ good a z ∧ good a w ∧ good a (x+y) ∧ good a (y+z) := by
    have term t (h : t∈Set.Icc (0:ℝ) 1) :
        (∀ p∈Set.Icc (0:ℝ) 1, -(b^2)≤C (D t) p ∧ C (D t) p≤1/4-a) ↔ good a t := by
      rw [metric a _ ha (distbox t h)]; simp only [D,good,le_min_iff,min_le_iff,and_assoc]
    simp only [fits,ds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true,
      hx,hy,hz,hw,sum,true_and,term _ (show x∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show y∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show z∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show w∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show x+y∈Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      term _ (show y+z∈Set.Icc (0:ℝ) 1 by constructor <;> linarith)]
  have middle a (ha : a∈Set.Icc (0:ℝ) (1/4)) (u : 2*a≤b) (v : 1+a≤3*b)
      (small : 3*a+b≤1) : fits a ((1-a-b)/2) a ((1-a-b)/2) b := by
    apply (unfoldFit _ _ _ _ _ ha (by linarith [ha.2]) ha.1 (by linarith [ha.2]) lo (by ring)).mpr
    dsimp only [good]; repeat' first | apply And.intro | left; linarith [ha.1,ha.2]
    all_goals linarith [ha.1,ha.2]
  constructor
  · intro a ha; constructor
    · rintro ⟨x,y,z,w,h⟩; have hh:=h; obtain ⟨hx,hy,hz,hw,sum,_⟩:=hh
      obtain ⟨xx,yy,zz,ww,xy,yz⟩:=(unfoldFit _ _ _ _ _ ha hx hy hz hw sum).mp h
      change a≤max (b/3) (min (3*b-1) (b/2)); rw [le_max_iff,le_min_iff]
      by_cases l : 3*a≤b
      · exact Or.inl (by linarith)
      have ax:=xx.1; have ay:=yy.1; have az:=zz.1; have aw:=ww.1
      have ux:=xx.2.2.resolve_right (by intro h; apply l; linarith)
      have uy:=yy.2.2.resolve_right (by intro h; apply l; linarith)
      have uz:=zz.2.2.resolve_right (by intro h; apply l; linarith)
      have uw:=ww.2.2.resolve_right (by intro h; apply l; linarith)
      right; rcases xy.2.2 with e|e <;> rcases yz.2.2 with g|g <;> constructor <;> linarith
    · intro h; change a≤max (b/3) (min (3*b-1) (b/2)) at h
      rw [le_max_iff,le_min_iff] at h; rcases h with h|⟨v,u⟩
      · refine ⟨a,a,a,1-3*a,(unfoldFit _ _ _ _ _ ha ha.1 ha.1 ha.1 (by linarith [ha.2])
          (by ring)).mpr ?_⟩; dsimp only [good]
        repeat' first | apply And.intro | (first | left; linarith [ha.1,ha.2] | right; linarith)
        all_goals linarith [ha.1,ha.2]
      · by_cases g : 3*a+b≤1
        · exact ⟨_,_,_,_,middle _ ha (by linarith) (by linarith) g⟩
        · refine ⟨a,a,a,1-3*a,(unfoldFit _ _ _ _ _ ha ha.1 ha.1 ha.1 (by linarith [ha.2])
            (by ring)).mpr ?_⟩; dsimp only [good]
          repeat' first | apply And.intro | left; linarith [ha.1,ha.2]
          all_goals linarith [ha.1,ha.2]
  · intro l h; have e : A=3*b-1 := by
      dsimp only [A]; rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    rw [e]; convert middle (3*b-1) ⟨by linarith,by linarith⟩ (by linarith) (by linarith)
      (by linarith) using 1 <;> ring

end InformationTheory
