/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

namespace InformationTheory

/-- **A magnitude-only hyperbolic response can conceal exactly three prescribed readings.**
At a positive key $t$ record $|b+g/(t+r)|$, where the reference offset $b$ is signed and the
gain $g$ and scale $r$ are positive. Four distinct increasing keys identify all three
parameters. At any three prescribed keys there are positive-gain alternatives, even with
scales fixed at one and two, agreeing at exactly those three and nowhere else. Thus among
$n\ge3$ distinct positive keys the minimum Hamming distance between readings from distinct
parameter triples is $n-3$; for $n\ge4$ this is also the minimum distance between distinct
response words. It is not the distance of the signed interpolation problem.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.1, p. 660, considers exponential observations. A reciprocal
linear factor is the Laplace response of a single exponential duration.
Proved here: the sharp magnitude-only agreement count with unknown reference and gain.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem phaseless_decay_error_radius :
    let F := fun b g r t : ℝ => b+g/(t+r)
    (∀ b g r B G R : ℝ,0<g → 0<r → 0<G → 0<R → ∀ x y z w : ℝ,0<x → x<y → y<z → z<w →
      (∀ t∈({x,y,z,w}:Finset ℝ),|F b g r t|=|F B G R t|) → b=B ∧ g=G ∧ r=R) ∧
      ∀ x y z : ℝ,0<x → x<y → y<z → ∃ b B g G : ℝ,0<g ∧ 0<G ∧ ∀ t>0,
        (|F b g 1 t|=|F B G 2 t| ↔ t=x ∨ t=y ∨ t=z) := by
  classical
  intro F
  have dec b g r (gp : 0<g) (rp : 0<r) x (xp : 0<x) y (xy : x<y) : F b g r y<F b g r x := by
    dsimp only [F]; apply add_lt_add_right
    exact div_lt_div_of_pos_left gp (add_pos xp rp) (add_lt_add_left xy r)
  have sign (v w : ℝ) : |v|=|w| ↔ v=w ∨ v= -w := by
    exact abs_eq_abs
  constructor
  · intro b g r B G R gp rp Gp Rp x y z w xp xy yz zw all
    have yp := xp.trans xy; have zp := yp.trans yz; have wp := zp.trans zw
    let f := F b g r; let h := F B G R
    have signed (i j k : ℝ) (ip : 0 < i) (ij : i < j) (jk : j < k) (a : f i=h i) (u : f j=h j)
        (v : f k=h k) : b=B ∧ g=G ∧ r=R := by
      let T := b-B; let L := T*(r+R)+g-G; let C := T*r*R+g*R-G*r
      have zero s (sp : 0<s) (eq : f s=h s) : T*s^2+L*s+C=0 := by
        dsimp only [f,h,F] at eq; field_simp at eq; dsimp only [T,L,C]; linear_combination eq
      have a₁ := zero i ip a; have a₂ := zero j (ip.trans ij) u
      have a₃ := zero k ((ip.trans ij).trans jk) v
      have sec (i j : ℝ) (ij : i < j) (p : T*i^2+L*i+C=0) (q : T*j^2+L*j+C=0) : T*(i+j)+L=0 := by
        apply mul_right_cancel₀ (sub_pos.mpr ij).ne'; rw [zero_mul]; linear_combination q-p
      have v₁ := sec i j ij a₁ a₂; have v₂ := sec j k jk a₂ a₃
      have t : T=0 := by
        apply mul_right_cancel₀ (sub_pos.mpr (ij.trans jk)).ne'
        rw [zero_mul]; linear_combination v₂-v₁
      have bb := sub_eq_zero.mp t; dsimp only [L] at v₁; rw [t] at v₁
      have gg : g=G := by linarith only [v₁]
      refine ⟨bb,gg,?_⟩; apply mul_left_cancel₀ gp.ne'; dsimp only [C,L] at a₁
      rw [t,←gg] at a₁; linear_combination -a₁
    have bad (i j : ℝ) (ip : 0 < i) (ij : i < j) (p : f i= -h i) (q : f j= -h j) : False := by
      have a := dec b g r gp rp i ip j ij; have b := dec B G R Gp Rp i ip j ij
      change f j<f i at a; change h j<h i at b; linarith only [a,b,p,q]
    have cases' t (mem : t∈({x,y,z,w}:Finset ℝ)) : f t=h t ∨ f t= -h t :=
      (sign _ _).mp (all t mem)
    have a := cases' x (by simp); have b := cases' y (by simp)
    have c := cases' z (by simp); have d := cases' w (by simp)
    rcases a with ax|ax
    · rcases b with ay|ay
      · rcases c with az|az
        · exact signed _ _ _ xp xy yz ax ay az
        · exact signed _ _ _ xp xy (yz.trans zw) ax ay (d.resolve_right (bad _ _ zp zw az))
      · exact signed _ _ _ xp (xy.trans yz) zw ax (c.resolve_right (bad _ _ yp yz ay))
          (d.resolve_right (bad _ _ yp (yz.trans zw) ay))
    · exact signed _ _ _ yp yz zw (b.resolve_right (bad _ _ xp xy ax))
        (c.resolve_right (bad _ _ xp (xy.trans yz) ax))
        (d.resolve_right (bad _ _ xp ((xy.trans yz).trans zw) ax))
  · intro x y z xp xy yz; let g := (x+1)*(y+1); let G := (x+2)*(y+2)
    let b := (1-g/(z+1)-G/(z+2))/2; let B := b-1; have yp := xp.trans xy; have zp := yp.trans yz
    have gp : 0<g := by dsimp only [g]; positivity
    have Gp : 0<G := by dsimp only [G]; positivity
    refine ⟨b,B,g,G,gp,Gp,?_⟩; intro t tp
    have eq : (F b g 1 t-F B G 2 t)*((t+1)*(t+2))=(t-x)*(t-y) := by
      dsimp only [F,B,g,G]; field_simp; ring
    have one : F b g 1 t=F B G 2 t ↔ t=x ∨ t=y := by
      rw [←sub_eq_zero,←mul_eq_zero_iff_right (by positivity : (t+1)*(t+2)≠0),eq,mul_eq_zero]
      simp only [sub_eq_zero]
    have ez : F b g 1 z= -F B G 2 z := by dsimp only [F,B,b]; ring
    have other : F b g 1 t= -F B G 2 t ↔ t=z := by
      constructor
      · intro e; rcases lt_trichotomy t z with lt|h|gt
        · exfalso; linarith only [e,ez,dec b g 1 gp (by norm_num) t tp z lt,
            dec B G 2 Gp (by norm_num) t tp z lt]
        · exact h
        · exfalso; linarith only [e,ez,dec b g 1 gp (by norm_num) z zp t gt,
            dec B G 2 Gp (by norm_num) z zp t gt]
      · rintro rfl; exact ez
    rw [sign,one,other,or_assoc]

end InformationTheory
