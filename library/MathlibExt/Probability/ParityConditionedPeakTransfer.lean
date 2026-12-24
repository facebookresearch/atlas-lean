/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Worst atom after conditioning independent bits on parity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science, Vol. 7, Nos. 1–3 (2011), 1–336,
published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan controls weak sources by their heaviest atom. Even-parity
conditioning under a mean and box constraint is examined here.
-/

@[expose] public section
namespace MathlibExt.Probability.ParityConditionedPeakTransfer

/-- **Zero-atom score on a three-coordinate slice of an even-parity source.**
Freeze the other independent error bits, whose parity mean is $k$. For three
remaining probabilities $a,b,c$, divide their all-zero probability by one
plus the full parity mean. By `conditional_zero_atom`, this is proportional to
the zero atom conditional on even parity: the omitted factor is twice the
frozen all-zero probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science, Vol. 7, Nos. 1–3 (2011), 1–336,
published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan uses atom probabilities to define min-entropy. Here parity
conditioning changes the largest-atom design problem even when the sum of error rates stays
fixed. -/
noncomputable def score (k a b c : ℝ) :=
  (1-a)*(1-b)*(1-c)/(1+k*(1-2*a)*(1-2*b)*(1-2*c))

/-- **Conditioned on even parity, the zero atom is twice the frozen zero mass times `score`.**
Three bits are independent, equal to one with probabilities $a,b,c$, and independent of a
finite family of frozen outcomes $i$ with masses $q_i$ summing to one and parities
$\pi(i)$, whose parity mean is $k=\sum_i q_i(-1)^{\pi(i)}$. The even-parity mass of the
joint law is $(1+k(1-2a)(1-2b)(1-2c))/2$. If the frozen outcome $i_0$ has even parity, the
mass of the event "the three bits are zero, the frozen outcome is $i_0$ and the total parity
is even", divided by the even-parity mass, equals $2q_{i_0}\,\mathrm{score}(k,a,b,c)$. -/
theorem conditional_zero_atom {R : Type*} [Fintype R] [DecidableEq R] (q : R → ℝ)
    (par : R → Bool) (i₀ : R) (hq : ∑ i, q i = 1) (h₀ : par i₀ = false) (k a b c : ℝ)
    (hk : k = ∑ i, q i * (if par i then -1 else 1)) :
    let m : ℝ → Bool → ℝ := fun p x ↦ if x then p else 1 - p
    let joint : Bool × Bool × Bool → R → ℝ := fun x i ↦ m a x.1 * m b x.2.1 * m c x.2.2 * q i
    let even : Bool × Bool × Bool → R → Bool := fun x i ↦
      !(xor (xor x.1 (xor x.2.1 x.2.2)) (par i))
    let evenMass := ∑ x, ∑ i, if even x i then joint x i else 0
    let zeroMass := ∑ x, ∑ i,
      if x = (false, false, false) ∧ i = i₀ ∧ even x i = true then joint x i else 0
    evenMass = (1 + k * (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c))/2 ∧
      zeroMass / evenMass = 2 * q i₀ * score k a b c := by
  intro m joint even evenMass zeroMass
  have hE : evenMass = (1 + k * (1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c))/2 := by
    have inner (i : R) : (∑ x : Bool × Bool × Bool, if even x i then joint x i else 0) =
        q i / 2 +
          q i * (if par i then -1 else 1) * ((1 - 2 * a) * (1 - 2 * b) * (1 - 2 * c) / 2) := by
      simp only [even, joint, m, Fintype.sum_prod_type, Fintype.sum_bool]
      cases par i <;> simp <;> ring
    simp only [evenMass]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ ↦ inner i), Finset.sum_add_distrib,
      ← Finset.sum_div, hq, ← Finset.sum_mul, ← hk]
    ring
  have hZ : zeroMass = (1 - a) * (1 - b) * (1 - c) * q i₀ := by
    simp only [zeroMass, Fintype.sum_prod_type, Fintype.sum_bool, Prod.mk.injEq,
      Bool.true_eq_false, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
      zero_add, true_and]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp [h₀, even, joint, m]
  refine ⟨hE, ?_⟩
  rw [hZ, hE, score]
  field_simp

private noncomputable def slope (k a b c : ℝ) := 1+k*(1-2*c)*(2*(a+b)-3)

private theorem order (k a b x y c : ℝ) (pk : 0 < k) (same : a + b = x + y)
    (box : a < 1 / 2 ∧ b < 1 / 2 ∧ x < 1 / 2 ∧ y < 1 / 2 ∧ c < 1 / 2) :
    score k x y c ≤ score k a b c ↔ (x*y-a*b)*slope k a b c≤0 := by
  obtain ⟨pa,pb,px,py,pc⟩ := box
  have den (u v : ℝ) (hu : u<1/2) (hv : v<1/2) : 0<1+k*(1-2*u)*(1-2*v)*(1-2*c) := by
    have h := mul_pos (mul_pos (mul_pos pk (by linarith : 0<1-2*u)) (by linarith : 0<1-2*v))
        (by linarith : 0<1-2*c)
    linarith
  dsimp only [score]; rw [div_le_div_iff₀ (den x y px py) (den a b pa pb),←sub_nonpos]
  have eq : y=a+b-x := by linarith only [same]
  subst y
  have factor : (1-x)*(1-(a+b-x))*(1-c)*(1+k*(1-2*a)*(1-2*b)*(1-2*c))-
      (1-a)*(1-b)*(1-c)*(1+k*(1-2*x)*(1-2*(a+b-x))*(1-2*c))=
      (1-c)*((x*(a+b-x)-a*b)*slope k a b c) := by dsimp [slope]; ring
  rw [factor]; constructor
  · intro h; exact nonpos_of_mul_nonpos_right h (by linarith : 0<1-c)
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤1-c)

private theorem neutral (k h a b c : ℝ) (pk : 0 < k) (ph : h < 1 / 2)
    (pa : a ∈ Set.Ioo 0 h) (pb : b ∈ Set.Ioo 0 h) (pc : c < h) (ne : a ≠ b)
    (best : ∀ x y : ℝ,x∈Set.Ioo 0 h → y∈Set.Ioo 0 h → a+b=x+y → score k x y c≤score k a b c) :
    slope k a b c=0 := by
  have test x y (hx : x∈Set.Ioo 0 h) (hy : y∈Set.Ioo 0 h) (sum : a+b=x+y) :=
    (order k a b x y c pk sum ⟨pa.2.trans ph,pb.2.trans ph,hx.2.trans ph,hy.2.trans ph,pc.trans
        ph⟩).mp (best x y hx hy sum)
  let m := (a+b)/2
  have pm : m∈Set.Ioo 0 h := by
    constructor <;> dsimp [m] <;> linarith only [pa.1,pb.1,pa.2,pb.2]
  have hi := test m m pm pm (by dsimp [m]; ring)
  have bigger : 0<m*m-a*b := by dsimp [m]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have le := nonpos_of_mul_nonpos_right hi bigger
  have push (u v : ℝ) (pu : u∈Set.Ioo 0 h) (pv : v∈Set.Ioo 0 h) (uv : u<v) :
      ∃ x∈Set.Ioo 0 h,∃ y∈Set.Ioo 0 h,u+v=x+y ∧ x*y<u*v := by
    let d := min u (h-v)/2; have d0 : 0<d := div_pos (lt_min pu.1 (sub_pos.mpr pv.2)) (by norm_num)
    have du : d<u := by dsimp [d]; linarith only [min_le_left u (h-v),pu.1]
    have dv : d<h-v := by dsimp [d]; linarith only [min_le_right u (h-v),pv.2]
    refine ⟨u-d,⟨by linarith,by linarith only [pu.2,d0]⟩,v+d,⟨by linarith only [pv.1,d0],by
        linarith⟩,by ring,?_⟩
    nlinarith only [mul_pos d0 (sub_pos.mpr uv),sq_nonneg d]
  have take : ∃ x∈Set.Ioo 0 h,∃ y∈Set.Ioo 0 h,a+b=x+y ∧ x*y<a*b := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact push _ _ pa pb lt
    · simpa only [add_comm b a,mul_comm b a] using push _ _ pb pa gt
  obtain ⟨x,hx,y,hy,sum,l⟩ := take; have low := test x y hx hy sum
  exact le_antisymm le (nonneg_of_mul_nonpos_right low (sub_neg.mpr l))

/-- **An optimizing triple of strictly interior error rates must be constant.**
With positive frozen parity mean at most one and common strict cap $h<1/2$,
compare every reallocation of the three interior rates that preserves their
sum and stays inside $(0,h)$. If none improves the conditional atom, all
three rates are equal. With just two movable unequal interior rates and a
third fixed interior rate, optimality instead forces the entire feasible
open transfer segment to have exactly the original score. The assertion does
not say that equalizing rates is always optimal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science, Vol. 7, Nos. 1–3 (2011), 1–336,
published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan bounds atoms of a source. The conclusion here is the
rigidity of three interior coordinates under a fixed-sum parity-conditioned optimization. -/
theorem interior (k h a b c : ℝ) (pk : k ∈ Set.Ioc (0 : ℝ) 1) (ph : h < 1 / 2)
    (pa : a ∈ Set.Ioo 0 h) (pb : b ∈ Set.Ioo 0 h) (pc : c ∈ Set.Ioo 0 h) :
    let best := fun a b c ↦ ∀ x∈Set.Ioo 0 h,∀ y∈Set.Ioo 0 h,∀ z∈Set.Ioo 0 h,
      x+y+z=a+b+c → score k x y z≤score k a b c
    (best a b c → a=b ∧ b=c) ∧
      (a≠b → (∀ x∈Set.Ioo 0 h,∀ y∈Set.Ioo 0 h,x+y=a+b → score k x y c≤score k a b c) →
        ∀ x∈Set.Ioo 0 h,∀ y∈Set.Ioo 0 h,x+y=a+b → score k x y c=score k a b c) := by
  intro best
  have flat (u v w : ℝ) (pu : u∈Set.Ioo 0 h) (pv : v∈Set.Ioo 0 h) (pw : w∈Set.Ioo 0 h) (diff : u≠v)
      (opt : ∀ x y : ℝ,x∈Set.Ioo 0 h → y∈Set.Ioo 0 h → u+v=x+y → score k x y w≤score k u v w) :=
    neutral k h u v w pk.1 ph pu pv pw.2 diff opt
  have sym (x y z : ℝ) : score k x y z=score k x z y ∧ score k x y z=score k y x z := by
    dsimp [score]; constructor <;> congr 1 <;> ring
  have rotate (u v w : ℝ) (H : best u v w) : best u w v := by
    intro x hx y hy z hz e; rw [←(sym u v w).1]; exact H x hx y hy z hz (by linarith only [e])
  have notThree (u v w : ℝ) (pu : u∈Set.Ioo 0 h) (pv : v∈Set.Ioo 0 h) (pw : w∈Set.Ioo 0 h) (H :
      best u v w) (uv : u≠v) (uw : u≠w) : v=w := by
    have N a b c (p1 : a∈Set.Ioo 0 h) (p2 : b∈Set.Ioo 0 h) (p3 : c∈Set.Ioo 0 h) (ne : a≠b) (B :
        best a b c) :=
      flat a b c p1 p2 p3 ne (fun x y hx hy e ↦ B x hx y hy c p3 (by linarith only [e]))
    have E := N u v w pu pv pw uv H; have F := N u w v pu pw pv uw (rotate _ _ _ H)
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ)≠0) pk.1.ne') (show
        1-u≠0 by linarith only [pu.2,ph]))
    dsimp [slope] at E F; linear_combination F-E
  have allEq (u v w : ℝ) (pu : u∈Set.Ioo 0 h) (pv : v∈Set.Ioo 0 h) (pw : w∈Set.Ioo 0 h) (H :
      best u v w) : u=v := by
    by_contra ne
    have hz := flat u v w pu pv pw ne (fun x y hx hy e ↦ H x hx y hy w pw (by linarith only [e]))
    let X := (2*u+v)/3; let Y := (u+2*v)/3
    have pX : X∈Set.Ioo 0 h := by
      constructor <;> dsimp [X] <;> linarith only [pu.1,pv.1,pu.2,pv.2]
    have pY : Y∈Set.Ioo 0 h := by
      constructor <;> dsimp [Y] <;> linarith only [pu.1,pv.1,pu.2,pv.2]
    have xx : X≠Y := by dsimp [X,Y]; intro e; apply ne; linarith
    have sum : u+v=X+Y := by dsimp [X,Y]; ring
    have eq : score k X Y w=score k u v w := by
      apply le_antisymm
      · exact (order _ _ _ _ _ _ pk.1 sum ⟨pu.2.trans ph,pv.2.trans ph,pX.2.trans ph,pY.2.trans
          ph,pw.2.trans ph⟩).mpr (by rw [hz,mul_zero])
      · have h0 : slope k X Y w=0 := by simpa only [slope,←sum] using hz
        exact (order _ _ _ _ _ _ pk.1 sum.symm ⟨pX.2.trans ph,pY.2.trans ph,pu.2.trans
            ph,pv.2.trans ph,pw.2.trans ph⟩).mpr (by rw [h0,mul_zero])
    have B : best X Y w := by
      intro x hx y hy z hz e
      rw [eq]
      exact H x hx y hy z hz (by linarith only [e,sum])
    by_cases uw : u=w
    · have neq : X≠w := by dsimp [X]; intro e; apply ne; linarith only [e,uw]
      have f := notThree X Y w pX pY pw B xx neq
      dsimp [Y] at f
      apply ne
      linarith only [f,uw]
    · have vw := notThree u v w pu pv pw H ne uw
      have neq : X≠w := by dsimp [X]; intro e; apply ne; linarith only [e,vw]
      have f := notThree X Y w pX pY pw B xx neq
      dsimp [Y] at f
      apply ne
      linarith only [f,vw]
  constructor
  · intro H
    have ab := allEq _ _ _ pa pb pc H
    exact ⟨ab,ab ▸ allEq _ _ _ pa pc pb (rotate _ _ _ H)⟩
  · intro ne H x hx y hy e; have z := flat a b c pa pb pc ne (fun x y hx hy s ↦ H _ hx _ hy s.symm)
    refine le_antisymm (H x hx y hy e) ?_
    apply (order _ _ _ _ _ _ pk.1 e ⟨hx.2.trans ph,hy.2.trans ph,pa.2.trans ph,pb.2.trans
        ph,pc.2.trans ph⟩).mpr
    have h0 : slope k x y c=0 := by simpa only [slope,e] using z
    rw [h0,mul_zero]

end MathlibExt.Probability.ParityConditionedPeakTransfer
