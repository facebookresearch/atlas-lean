/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FermatOctic
open Polynomial
public def x (d t : ℚ) := 32*t^8+d
public def y (b t : ℚ) := 32*t^9+b*t
public noncomputable def gap (b d : ℚ) : ℚ[X] := (32*X^9+C (b+4)*X)^8-(32*X^9+C
    b*X)^8-(32*X^8+C d)^8
private def c0 (_b d : ℚ) := -d^8
private def c1 (b d : ℚ) :=
    32*b^7+448*b^6+3584*b^5+17920*b^4+57344*b^3+114688*b^2+131072*b+65536-256*d^7
private def c2 (b d : ℚ) :=
    7168*b^6+86016*b^5+573440*b^4+2293760*b^3+5505024*b^2+7340032*b+4194304-28672*d^6
private def c3 (b d : ℚ) :=
    688128*b^5+6881280*b^4+36700160*b^3+110100480*b^2+176160768*b+117440512-1835008*d^5
private def c4 (b d : ℚ) :=
    36700160*b^4+293601280*b^3+1174405120*b^2+2348810240*b+1879048192-73400320*d^4
private def c5 (b d : ℚ) := 1174405120*b^3+7046430720*b^2+18790481920*b+18790481920-1879048192*d^3
private def c6 (b d : ℚ) := 22548578304*b^2+90194313216*b+120259084288-30064771072*d^2
private def c7 (b d : ℚ) := 240518168576*b+481036337152-274877906944*d
private lemma expan (b d : ℚ) : gap b d = C (c0 b d) + C (c1 b d)*X^8 + C (c2 b d)*X^16 + C
    (c3 b d)*X^24 + C (c4 b d)*X^32 + C (c5 b d)*X^40 + C (c6 b d)*X^48 + C (c7 b d)*X^56 := by
  dsimp [gap,c0,c1,c2,c3,c4,c5,c6,c7]
  simp only [map_add,map_sub,map_neg,map_pow,map_mul,map_ofNat]; ring
private lemma bounds (b d : ℚ) (h : (gap b d).natDegree ≤ 40) :
    (b=6 ∧ d=7) ∨ (b= -10 ∧ d= -7) := by
  have high (n : ℕ) (hn : 40<n) := coeff_eq_zero_of_natDegree_lt (p:=gap b d) (lt_of_le_of_lt h hn)
  have f := high 56 (by decide); have g := high 48 (by decide)
  rw [expan] at f g; norm_num [coeff_C_mul,coeff_X_pow] at f g
  dsimp [c7] at f; dsimp [c6] at g
  have dEq : d=7*(b+2)/8 := by linarith
  rw [dEq] at g; have zb : (b-6)*(b+10)=0 := by nlinarith only [g]
  rcases mul_eq_zero.mp zb with z|z
  · left; constructor <;> linarith
  · right; constructor <;> linarith
private lemma spec0 : gap (6) (7)=C (-5764801) + C (-112506624)*X^8 + C (-884895744)*X^16 + C
    (-3506700288)*X^24 + C (-7002390528)*X^32 + C (-5637144576)*X^40 := by
      rw [expan]; norm_num [c0,c1,c2,c3,c4,c5,c6,c7]
private lemma deg0 : (gap (6) (7)).natDegree=40 := by rw [spec0]; compute_degree!
private lemma spec1 : gap (-10) (-7)=C (-5764801) + C (112506624)*X^8 + C (-884895744)*X^16 +
    C (3506700288)*X^24 + C (-7002390528)*X^32 + C (5637144576)*X^40 := by
      rw [expan]; norm_num [c0,c1,c2,c3,c4,c5,c6,c7]
private lemma deg1 : (gap (-10) (-7)).natDegree=40 := by rw [spec1]; compute_degree!
end FermatOctic
open FermatOctic Polynomial

/-- **Two degree-forty cancellations on the Fermat octic.**
For rational B,D take x=32t⁸+D, y=32t⁹+Bt and z=32t⁹+(B+4)t. The polynomial
z⁸−y⁸−x⁸ has degree at most 40 exactly for (B,D)=(6,7) and (−10,−7). In both cases
its degree is 40, with leading coefficient −21·2²⁸ and +21·2²⁸, respectively.
Indeed the coefficients at degrees 56 and 48 force 8D=7(B+2) and (B+2)²=64.
At t=3 the triples are (209959,629874,629886) and (209945,629826,629838).
The signed ratio 8z⁵/(z⁸−y⁸−x⁸) lies in (−12,−11) and (11,12), respectively.

Source: Noam D. Elkies, *Rational points near curves and small nonzero |x³−y²| via lattice
reduction*, [§3.1, pp. 15–16, equations (11)–(16)](https://arxiv.org/pdf/math/0005139#page=15). -/
public theorem two_degree_forty_cancellations_on_the_fermat_octic :
    (∀ b d,(gap b d).natDegree≤40 ↔ (b=6 ∧ d=7) ∨ (b= -10 ∧ d= -7)) ∧
    (gap 6 7).natDegree=40 ∧ (gap (-10) (-7)).natDegree=40 ∧
    (gap 6 7).leadingCoeff= -21*2^28 ∧ (gap (-10) (-7)).leadingCoeff=21*2^28 ∧
    ((x 7 3,y 6 3,y 10 3)=(209959,629874,629886)) ∧
    ((x (-7) 3,y (-10) 3,y (-6) 3)=(209945,629826,629838)) ∧
    (let r := 8*(629886:ℚ)^5/(629886^8-629874^8-209959^8:ℚ); -12<r ∧ r< -11) ∧
    (let r := 8*(629838:ℚ)^5/(629838^8-629826^8-209945^8:ℚ); 11<r ∧ r<12) := by
  refine ⟨fun b d => ⟨bounds b d,?_⟩,deg0,deg1,?_,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact deg0.le
    · exact deg1.le
  · rw [←coeff_natDegree,deg0,spec0]; norm_num [coeff_C_mul,coeff_X_pow]
  · rw [←coeff_natDegree,deg1,spec1]; norm_num [coeff_C_mul,coeff_X_pow]
end MetaMathlibExt
