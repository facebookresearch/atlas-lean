/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Resolving two hidden balanced urn sizes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72. Vadhan studies joint behavior at distinct addresses.
Finite-population parity reports mixed across two hidden rosters are the additional model here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedUrnDepthEightSeparation

/-- **Parity readings for one finite balanced urn at the four even depths through eight.**
Write $x=N-7>0$ for even $N$. Draw uniformly without replacement from $N/2$ copies
each of $+1$ and $-1$. Divide the even product means by the known signed factors
$-1,3,-15,105$, respectively. The remaining denominators gain one factor at each
depth, in order $N-1,N-3,N-5,N-7$. The fair branch draws independent fair signs
and contributes zero to each product mean.
The weight $p$ is the unconditional branch mass, not conditioned on urn use.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72. Vadhan defines joint independence on distinct inputs. Here a
mixture includes two unknown balanced finite populations sampled uniformly without
replacement. -/
noncomputable def part (x p : ℝ) :=
  let z := p/((x+6)*(x+4)*(x+2)*x)
  (z*x*(x+2)*(x+4), z*x*(x+2), z*x, z)

private theorem roots (x y X Y a b A B : ℝ) (lt : x < y) (LT : X < Y) (pa : 0 < a) (pb : 0 < b)
    (e : a + b = A + B) (f : a * x + b * y = A * X + B * Y) (g : a * x ^ 2 + b * y ^ 2 = A * X
        ^ 2 + B * Y ^ 2)
    (h : a * x ^ 3 + b * y ^ 3 = A * X ^ 3 + B * Y ^ 3) : x = X ∧ y = Y ∧ a = A ∧ b = B := by
  have z : a*((x-X)*(x-Y))+b*((y-X)*(y-Y))=0 := by linear_combination g-(X+Y)*f+X*Y*e
  have t : a*x*((x-X)*(x-Y))+b*y*((y-X)*(y-Y))=0 := by linear_combination h-(X+Y)*g+X*Y*f
  have rx : (x-X)*(x-Y)=0 := by
    apply mul_left_cancel₀ (mul_pos pa (sub_pos.mpr lt)).ne'; linear_combination y*z-t
  have ry : (y-X)*(y-Y)=0 := by
    apply mul_left_cancel₀ (mul_pos pb (sub_pos.mpr lt)).ne'; linear_combination t-x*z
  rcases mul_eq_zero.mp rx with l|l <;> rcases mul_eq_zero.mp ry with r|r
  all_goals try (exfalso; linarith only [lt,LT,l,r])
  have xx := sub_eq_zero.mp l; have yy := sub_eq_zero.mp r; subst X; subst Y
  have aa : a=A := by apply mul_right_cancel₀ (sub_pos.mpr lt).ne'; linear_combination y*e-f
  exact ⟨rfl,rfl,aa,by linarith only [aa,e]⟩

/-- **The eighth-order ticket separates two finite sizes even with unknown independent mass.**
Both candidate finite branches have positive weights and ordered distinct
size parameters strictly above zero. Their weights sum to at most one for
a probability interpretation; the algebraic statement allows any positive
weights and real sizes above seven. Equality of the four normalized parity
readings identifies the sizes and the weights in order. The independent
mass is then the unassigned remainder. Three readings are insufficient:
the examples use actual balanced urns of sizes ten and fourteen versus
twelve and sixteen, with positive mass left for the independent branch.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31, p. 72. Vadhan studies independence of multiple reads. The identification
and the disjoint integer-size ambiguity concern mixtures rather than one independence guarantee.
-/
theorem separate (x y X Y p q P Q : ℝ) (pos : 0 < x ∧ x < y ∧ 0 < X ∧ X < Y)
    (weights : 0 < p ∧ 0 < q ∧ 0 < P ∧ 0 < Q) :
    let read := fun x y p q ↦ part x p + part y q
    (read x y p q=read X Y P Q ↔ x=X ∧ y=Y ∧ p=P ∧ q=Q) ∧
      (let w := fun t : ℝ ↦ (t+2)*(t+4)*(t+6)/10000
       let s := read 3 7 (w 3) (3*w 7); let t := read 5 9 (3*w 5) (w 9)
       w 3+3*w 7<1 ∧ 3*w 5+w 9<1 ∧ s.1=t.1 ∧ s.2.1=t.2.1 ∧ s.2.2.1=t.2.2.1 ∧ s.2.2.2≠t.2.2.2) := by
  intro read; refine ⟨⟨?_,?_⟩,by norm_num [read,part]⟩
  · intro obs; let d := fun t : ℝ ↦ (t+6)*(t+4)*(t+2)*t
    let a := p/d x; let b := q/d y; let A := P/d X; let B := Q/d Y
    have e : a+b=A+B := congrArg (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.2.2) obs
    have f : a*x+b*y=A*X+B*Y := congrArg (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.2.1) obs
    have g : a*x*(x+2)+b*y*(y+2)=A*X*(X+2)+B*Y*(Y+2) := congrArg (fun s : ℝ × ℝ × ℝ × ℝ ↦ s.2.1) obs
    have h : a*x*(x+2)*(x+4)+b*y*(y+2)*(y+4)=A*X*(X+2)*(X+4)+B*Y*(Y+2)*(Y+4) := congrArg
        Prod.fst obs
    have dp (u : ℝ) (pu : 0<u) : 0<d u := by dsimp [d]; positivity
    have px := pos.1; have py := px.trans pos.2.1
    obtain ⟨xx,yy,aa,bb⟩ := roots x y X Y a b A B pos.2.1 pos.2.2.2
      (div_pos weights.1 (dp x px)) (div_pos weights.2.1 (dp y py)) e f
      (by linear_combination g-2*f) (by linear_combination h-6*g+4*f)
    subst X
    subst Y
    exact ⟨rfl,rfl,(div_left_inj₀ (dp x px).ne').mp aa,(div_left_inj₀ (dp y py).ne').mp bb⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability.PairedUrnDepthEightSeparation
