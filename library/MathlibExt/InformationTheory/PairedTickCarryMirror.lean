/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def carryOdd (p : ℝ) := p*(1-p)+(1-p)*p
private noncomputable def carryLag (p q a : ℝ) := carryOdd p*carryOdd q*a/(4*p*q)

private theorem carry_factor {p q : ℝ} (pp : 0 < p) (pq : 0 < q) (a : ℝ) :
    carryLag p q a=(1-p)*(1-q)*a := by
  dsimp [carryLag,carryOdd]; field_simp; ring

/-- **Folded middle odds in an explicit family of carry readings.** For $p,q\in(0,1)$ let
$o(p)=2p(1-p)$ and $\mathrm{read}(p,q,b)=o(p)\,o(q)\,b/(4pq)$. For triples $(x,y,z)$ and
$(X,Y,Z)$ in $(0,1)^3$, say they fit when they have the same adjacent readings
$(\mathrm{read}(x,y,1),\mathrm{read}(y,z,1))$ and the same outer reading
$\mathrm{read}(x,z,(1-2y)^2)$. They fit exactly when the adjacent readings agree and the middle
odds $y/(1-y)$ and $Y/(1-Y)$ coincide or sum to two. Two triples that fit and also have the
same extra reading $\mathrm{read}(x,z,(1-2y)^3)$ are equal. The triples
$(7/10,1/3,7/10)$ and $(1/2,3/5,1/2)$ fit but have different extra readings. Finally, for every
real $m$, $\mathrm{read}(x,z,1-2m)$ equals the explicit finite sum over bits in the statement.

Reading, not proved here: an initially fair carry bit records whether one success is waiting
for a partner, three bins have independent Bernoulli ticks with probabilities $x,y,z$ and two
ticks each, and the readings are read as the negatives of the between-bin count covariances
divided by the products of the means; the extra reading is read as the outer covariance after
one more tick in the middle bin.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.24, p. 179, for panels of independent Bernoulli observations.
Proved here: the carry-covariance ambiguity and its resolution by a single additional tick.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_tick_carry_mirror {x y z X Y Z : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    (hX : X ∈ Set.Ioo (0 : ℝ) 1) (hY : Y ∈ Set.Ioo (0 : ℝ) 1) (hZ : Z ∈ Set.Ioo (0 : ℝ) 1) :
    let odd := fun p : ℝ => p*(1-p)+(1-p)*p
    -- Conditional on odd counts at both ends, a fair carry gives opposite residual signs
    -- unless the intervening bin has odd count. Each residual has magnitude one half.
    let read := fun p q bias : ℝ => odd p*odd q*bias/(4*p*q)
    let two := fun q : ℝ => (1-q)^2+q^2-odd q
    let adj := fun p q r : ℝ => (read p q 1,read q r 1)
    let outer := fun p q r : ℝ => read p r (two q)
    let extra := fun p q r : ℝ => read p r (two q*(1-2*q))
    let fit := fun p q r P Q R => adj p q r=adj P Q R ∧ outer p q r=outer P Q R
    let odds := fun p : ℝ => p/(1-p)
    (fit x y z X Y Z ↔ adj x y z=adj X Y Z ∧ (y=Y ∨ odds y+odds Y=2)) ∧
      ((fit x y z X Y Z ∧ extra x y z=extra X Y Z) ↔ x=X ∧ y=Y ∧ z=Z) ∧
      (fit (7/10) (1/3) (7/10) (1/2) (3/5) (1/2) ∧
        extra (7/10) (1/3) (7/10)≠extra (1/2) (3/5) (1/2)) ∧
      (let weight := fun (p : ℝ) (k : Bool) => if k then p else 1-p
       let residual := fun (bit oddCount : Bool) =>
         if oddCount then (if bit then (1/2:ℝ) else -(1/2)) else 0
       ∀ middle : ℝ, read x z (1-2*middle) =
         -(∑ bit : Bool, ∑ i : Bool, ∑ m : Bool, ∑ j : Bool,
           weight (odd x) i * weight middle m * weight (odd z) j *
             residual bit i * residual (xor (xor bit i) m) j / 2)/(x*z)) := by
  let A := (1-x)*(1-y); let B := (1-y)*(1-z)
  let C := (1-X)*(1-Y); let D := (1-Y)*(1-Z)
  let u := y/(1-y); let v := Y/(1-Y)
  let L := (1-x)*(1-z)*(1-2*y)^2; let K := (1-X)*(1-Z)*(1-2*Y)^2
  have eq1 : L=A*B*(1-u)^2 := by dsimp [L,A,B,u]; field_simp [(sub_pos.mpr hy.2).ne']; ring
  have eq2 : K=C*D*(1-v)^2 := by dsimp [K,C,D,v]; field_simp [(sub_pos.mpr hY.2).ne']; ring
  have ap : 0<A := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
  have bp : 0<B := mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hz.2)
  have inject (e : u=v) : y=Y := by
    have h := (div_eq_div_iff (sub_pos.mpr hy.2).ne' (sub_pos.mpr hY.2).ne').mp e; linarith
  have mirrors (a : A=C) (b : B=D) : L=K ↔ y=Y ∨ u+v=2 := by
    rw [eq1,eq2,← a,← b,mul_right_inj' (mul_pos ap bp).ne']; constructor
    · intro h; have f : (u-v)*(u+v-2)=0 := by linear_combination h
      rcases mul_eq_zero.mp f with e|e
      · exact Or.inl (inject (sub_eq_zero.mp e))
      · exact Or.inr (sub_eq_zero.mp e)
    · rintro (rfl|e)
      · rfl
      · have line : 1-u= -(1-v) := by linarith
        rw [line]; ring
  refine ⟨?_,?_,?_,?_⟩
  case refine_4 =>
    dsimp only; intro middle; simp; field_simp [hx.1.ne',hz.1.ne']; ring
  case refine_3 => norm_num
  all_goals dsimp only
  all_goals simp only [show ∀ p q b, (p*(1-p)+(1-p)*p)*(q*(1-q)+(1-q)*q)*b/(4*p*q)=carryLag p q b
    from fun _ _ _ => rfl]
  all_goals simp only [carry_factor hx.1 hy.1,carry_factor hy.1 hz.1,carry_factor hX.1 hY.1,
    carry_factor hY.1 hZ.1,carry_factor hx.1 hz.1,carry_factor hX.1 hZ.1,mul_one,Prod.mk.injEq]
  all_goals have tm (p : ℝ) : (1-p)^2+p^2-(p*(1-p)+(1-p)*p)=(1-2*p)^2 := by ring
  all_goals rw [tm y,tm Y]
  · exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨⟨a,b⟩,(mirrors a b).mp h⟩,
      fun ⟨⟨a,b⟩,h⟩ => ⟨⟨a,b⟩,(mirrors a b).mpr h⟩⟩
  simp only [← mul_assoc]
  change (((A=C ∧ B=D) ∧ L=K) ∧ L*(1-2*y)=K*(1-2*Y)) ↔ _
  constructor
  · rintro ⟨⟨⟨a,b⟩,lk⟩,sign⟩
    have yy : y=Y := by
      by_cases h : L=0
      · have h' : K=0 := lk ▸ h
        have py := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hz.2)
        have pY := mul_pos (sub_pos.mpr hX.2) (sub_pos.mpr hZ.2)
        have e := (mul_eq_zero.mp h).resolve_left py.ne'
        have f := (mul_eq_zero.mp h').resolve_left pY.ne'
        have e1 : 1-2*y=0 := by simpa using e
        have e2 : 1-2*Y=0 := by simpa using f
        linarith only [e1,e2]
      · rw [← lk] at sign; have e := mul_left_cancel₀ h sign; linarith only [e]
    dsimp [A,B,C,D] at a b; rw [← yy] at a b
    have xX := mul_right_cancel₀ (sub_pos.mpr hy.2).ne' a
    have zZ := mul_left_cancel₀ (sub_pos.mpr hy.2).ne' b
    exact ⟨by linarith,yy,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩

end InformationTheory
