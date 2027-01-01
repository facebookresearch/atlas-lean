/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StabilizedSymbols
open Polynomial
open scoped Matrix
public local instance prime47 : Fact (Nat.Prime 47) := ⟨by decide⟩
public local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev F := ZMod 7
private abbrev Word (n : ℕ) := List (ℤ × Fin n)
private def evaluate {n : ℕ} {M : Type*} [AddCommGroup M] (v : Fin n → M) (w : Word n) : M :=
  (w.map fun t => t.1 • v t.2).sum
private lemma evalMap {n : ℕ} {M G : Type*} [AddCommGroup M] [AddCommGroup G]
    (f : M →+ G) (v : Fin n → M) (w : Word n) : f (evaluate v w)=evaluate (f ∘ v) w := by
  simp [evaluate,map_list_sum,List.map_map,Function.comp_def]
/-- Determinant-one lifts of projective representatives of primitive pairs modulo forty-seven. -/
@[expose] public def liftRow (i : Fin 48) : ℤ × ℤ × ℤ × ℤ :=
  if i=0 then (1,0,0,1) else (0,-1,1,(i.val:ℤ)-1)
private def invTab : Fin 47 → ℕ :=
  ![0, 1, 24, 16, 12, 19, 8, 27, 6, 21, 33, 30, 4, 29, 37, 22, 3, 36, 34, 5, 40, 9, 15, 45, 2,
    32, 38, 7, 42, 13, 11, 44, 25, 10, 18, 43, 17, 14, 26, 41, 20, 39, 28, 35, 31, 23, 46]
private def slotInt (c d : ℤ) : Fin 48 :=
  let r := (c%47).toNat; let s := (d%47).toNat
  if r=0 then 0 else ⟨1+s*invTab ⟨r%47,by omega⟩%47,by omega⟩
private def pair (i : Fin 48) : ℤ × ℤ := ((liftRow i).2.2.1,(liftRow i).2.2.2)
private def shift (i : Fin 48) (k : Fin 3) := let (c,d) := pair i
  if k=0 then slotInt (-d) c else if k=1 then slotInt (-c-d) c else slotInt (-c) d
/-- Two-term, three-term and conjugation relations in the plus-symbol presentation. -/
public def rel (k : Fin 144) : List (ℤ × Fin 48) :=
  let i : Fin 48 := ⟨k.val/3, by omega⟩
  if k.val%3=0 then [(1,i),(1,shift i 0)] else if k.val%3=1 then
    [(1,i),(1,shift i 1),(1,shift (shift i 1) 1)] else [(1,i),(-1,shift i 2)]
/-- Coefficient-valued linear functionals on the relative plus Manin symbols. -/
public def solutions (R : Type*) [Field R] : Submodule R (Fin 48 → R) where
  carrier := {v | ∀ k, evaluate v (rel k)=0}
  zero_mem' := by intro k; simp [evaluate]
  add_mem' {x y} hx hy k := by
    have e (w : Word 48) : evaluate (x+y) w=evaluate x w+evaluate y w := by
      induction w with | nil => simp [evaluate] | cons t w ih => simp [evaluate] at ih ⊢; abel
    rw [e,hx k,hy k,add_zero]
  smul_mem' a x hx k := by
    let f := AddMonoidHom.mk' (fun b : R => a*b) (fun m n => mul_add ..)
    change evaluate (f ∘ x) _=_; rw [←evalMap,hx k,map_zero]
private def co : Fin 48 → Fin 5 → ℤ :=
  ![![-2, 0, 0, 0, 0], ![2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 2], ![0, 0, 0, 2, 0],
    ![0, 0, 2, 0, 0], ![0, 2, 0, 0, 0], ![0, 2, 0, 0, -1], ![0, 0, 0, 0, 1], ![0, -2, 0, 0, 1],
    ![0, -2, 0, 0, 2], ![0, -2, 0, 2, 0], ![0, 0, -2, 2, 0], ![0, 0, -2, 0, 0], ![0, 2, -2, 0,
    0], ![0, 2, 0, -2, 0], ![0, 0, 0, -2, 2], ![0, 0, 0, -2, 0], ![0, 0, 2, -2, 0], ![0, -2, 2,
    0, 0], ![0, -2, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 2, 0, 0, -2], ![0, 0, 0, 2, -2], ![0, 0,
    0, 0, -2], ![0, 0, 0, 0, -2], ![0, 0, 0, 2, -2], ![0, 2, 0, 0, -2], ![0, 0, 0, 0, -1], ![0,
    -2, 0, 0, 0], ![0, -2, 2, 0, 0], ![0, 0, 2, -2, 0], ![0, 0, 0, -2, 0], ![0, 0, 0, -2, 2],
    ![0, 2, 0, -2, 0], ![0, 2, -2, 0, 0], ![0, 0, -2, 0, 0], ![0, 0, -2, 2, 0], ![0, -2, 0, 2,
    0], ![0, -2, 0, 0, 2], ![0, -2, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, 2, 0, 0, -1], ![0, 2, 0, 0,
    0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2], ![0, 0, 0, 0, 0]]
private def cert : Fin 48 → Word 144 :=
  ![[(1, 0)], [], [(1, 0), (-1, 1), (1, 6)], [(1, 0), (-1, 1), (1, 6), (-1, 7), (1, 9)], [(1,
    14)], [(1, 17)], [(1, 20)], [(-1, 0), (1, 1), (-1, 6), (1, 7), (-1, 9), (1, 10), (-1, 12),
    (1, 14), (2, 23), (1, 25), (-1, 26), (1, 27), (-1, 28), (1, 30), (-1, 31), (1, 33), (-1,
    34), (1, 36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 48), (-1, 50), (1, 51), (-1, 60),
    (-1, 69)], [(1, 0), (-1, 1), (1, 6), (-1, 7), (1, 9), (-1, 10), (1, 12), (-1, 14), (1, 25),
    (1, 26), (-1, 27), (1, 28), (-1, 30), (1, 31), (-1, 33), (1, 34), (-1, 36), (1, 37), (-1,
    39), (1, 40), (-1, 42), (-1, 48), (1, 50), (-1, 51), (-1, 60), (1, 69)], [(1, 0), (-1, 1),
    (1, 6), (-1, 7), (1, 9), (-1, 10), (1, 12), (-1, 14), (-1, 25), (1, 26), (1, 27), (1, 28),
    (-1, 30), (1, 31), (-1, 33), (1, 34), (-1, 36), (1, 37), (-1, 39), (1, 40), (-1, 42), (-1,
    48), (1, 50), (-1, 51), (1, 60), (1, 69)], [(1, 0), (-1, 1), (1, 6), (-1, 7), (1, 9), (-1,
    10), (1, 12), (-1, 14), (1, 31), (-1, 33), (1, 34), (-1, 36), (1, 37), (-1, 39), (1, 40),
    (-1, 42), (-1, 48), (1, 50), (-1, 51), (1, 69)], [(1, 34), (-1, 36), (1, 37), (-1, 39), (1,
    40), (-1, 42), (-1, 51)], [(1, 37), (-1, 51)], [(1, 39)], [(1, 39), (-1, 40), (1, 42)], [(1,
    33), (-1, 34), (1, 36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 51)], [(1, 0), (-1, 1),
    (1, 6), (-1, 7), (1, 9), (-1, 10), (1, 12), (-1, 14), (1, 50), (1, 69)], [(1, 51)], [(1,
    36), (-1, 37), (1, 51)], [(-1, 39), (1, 40)], [(1, 60)], [(-1, 0), (1, 1), (-1, 6), (1, 7),
    (-1, 9), (1, 10), (-1, 12), (1, 14), (2, 24), (-1, 25), (-1, 26), (1, 27), (-1, 28), (1,
    30), (-1, 31), (1, 33), (-1, 34), (1, 36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 48),
    (-1, 50), (1, 51), (1, 60), (-1, 69)], [(-1, 0), (1, 1), (-1, 6), (1, 7), (-1, 9), (1, 10),
    (-1, 12), (1, 14), (-1, 22), (1, 23), (1, 24), (-1, 26), (1, 27), (-1, 28), (1, 30), (-1,
    31), (1, 33), (-1, 34), (1, 36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 48), (-1, 50),
    (1, 51), (1, 66), (-1, 69)], [(-1, 0), (1, 1), (-1, 6), (1, 7), (-1, 9), (1, 10), (-1, 12),
    (1, 14)], [(-1, 0), (1, 1), (-1, 6), (1, 7)], [(-1, 0), (1, 1), (-1, 6), (1, 7), (-1, 9),
    (1, 10), (-1, 12), (1, 14), (1, 49), (-1, 50), (-1, 69)], [(-1, 0), (1, 1), (-1, 6), (1, 7),
    (-1, 9), (1, 10), (-1, 12), (1, 14), (1, 48), (-1, 50), (-1, 69)], [(-1, 0), (1, 1), (-1,
    6), (1, 7), (-1, 9), (1, 10), (-1, 12), (1, 14), (1, 30), (-1, 31), (1, 33), (-1, 34), (1,
    36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 48), (-1, 50), (1, 51), (-1, 69)], [(-1, 0),
    (1, 1), (-1, 6), (1, 7), (-1, 9), (1, 10), (-1, 12), (1, 14), (2, 19), (-2, 20), (-2, 21),
    (2, 23), (1, 25), (-1, 26), (1, 27), (-1, 28), (1, 30), (-1, 31), (1, 33), (-1, 34), (1,
    36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 48), (-1, 50), (1, 51), (-1, 60), (-1, 69)],
    [(1, 18), (-1, 20)], [(-1, 39), (1, 40), (-1, 59)], [(1, 13), (-1, 14), (-1, 15), (1, 17)],
    [(1, 12), (-1, 14)], [(1, 0), (-1, 1), (1, 6), (-1, 7), (1, 9), (-1, 10), (1, 12), (-1, 14),
    (1, 69)], [(1, 33), (-1, 34), (1, 36), (-1, 37), (1, 39), (-1, 40), (1, 42), (-1, 47), (1,
    51)], [(1, 16), (-1, 17), (-1, 18), (1, 20)], [(1, 15), (-1, 17)], [(1, 37), (-1, 38), (-1,
    51)], [(1, 34), (-1, 35), (-1, 36), (1, 37), (-1, 39), (1, 40), (-1, 42), (-1, 51)], [(1,
    0), (-1, 1), (1, 6), (-1, 7), (1, 9), (-1, 10), (1, 12), (-1, 14), (1, 22), (-1, 23), (-1,
    24), (1, 26), (-1, 27), (1, 28), (-1, 30), (1, 31), (-1, 33), (1, 34), (-1, 36), (1, 37),
    (-1, 39), (1, 40), (-1, 42), (-1, 48), (1, 50), (-1, 51), (1, 69)], [(1, 0), (-1, 1), (1,
    6), (-1, 7), (1, 9), (-1, 10), (1, 12), (-1, 14), (2, 21), (-2, 23), (-1, 25), (1, 26), (-1,
    27), (1, 28), (-1, 30), (1, 31), (-1, 33), (1, 34), (-1, 36), (1, 37), (-1, 39), (1, 40),
    (-1, 42), (-1, 48), (1, 50), (-1, 51), (1, 60), (1, 69)], [(1, 0), (-1, 1), (1, 6), (-1, 7),
    (1, 9), (-1, 10), (1, 12), (-1, 14), (1, 25), (-1, 26), (-1, 27), (1, 28), (-1, 30), (1,
    31), (-1, 33), (1, 34), (-1, 36), (1, 37), (-1, 39), (1, 40), (-1, 42), (-1, 48), (1, 50),
    (-1, 51), (-1, 60), (1, 69)], [(-1, 0), (1, 1), (-1, 6), (1, 7), (-1, 9), (1, 10), (-1, 12),
    (1, 14), (1, 25), (-1, 26), (1, 27), (-1, 28), (1, 30), (-1, 31), (1, 33), (-1, 34), (1,
    36), (-1, 37), (1, 39), (-1, 40), (1, 42), (1, 48), (-1, 50), (1, 51), (-1, 60), (-1, 69)],
    [], [], [], [], [(-1, 0), (1, 1)]]
private def den : Fin 48 → ℤ :=
  ![1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1]
/-- The five free generators of the relative presentation over ℚ. -/
@[expose] public def frame : Fin 5 → Fin 48 := ![1,43,44,45,46]
private def δ (i : Fin 48) : Fin 48 → ℤ := Pi.single i 1
private def dense (i : Fin 48) := ∑ j, co i j • δ (frame j)
private lemma certificate (i : Fin 48) : den i • (2 • δ i - dense i)=
    2 • evaluate (fun k => evaluate δ (rel k)) (cert i) :=
  (by decide +kernel : ∀ i : Fin 48, den i • (2 • δ i-dense i)=
    2 • evaluate (fun k => evaluate δ (rel k)) (cert i)) i
private def dotZ {R : Type*} [Field R] (w : Fin 48 → R) : (Fin 48 → ℤ) →+ R where
  toFun v := ∑ i,(v i:R)*w i
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
private lemma dotδ {R : Type*} [Field R] (w : Fin 48 → R) (i : Fin 48) : dotZ w (δ i)=w i := by
  simp [dotZ,δ,Pi.single_apply,ite_mul,Int.cast_ite]
private lemma linearRelation {R : Type*} [Field R] (w : solutions R) (i : Fin 48) :
    (den i:R)*(2*w.val i-∑ j,(co i j:R)*w.val (frame j))=0 := by
  have h := congrArg (dotZ w.val) (certificate i)
  have relZ (k) : dotZ w.val (evaluate δ (rel k))=0 := by
    rw [evalMap]; change evaluate (fun a => dotZ w.val (δ a)) (rel k)=0
    simp only [dotδ]; exact w.property k
  change dotZ w.val (den i • (2 • δ i-dense i))=dotZ w.val
    (2 • evaluate (fun k => evaluate δ (rel k)) (cert i)) at h
  rw [map_zsmul,map_sub,map_nsmul,dotδ,map_nsmul,evalMap] at h
  have em (k : Fin 5) : dotZ w.val (co i k • δ (frame k))=(co i k:R)*w.val (frame k) := by
    rw [map_zsmul,dotδ,zsmul_eq_mul]
  have ed : dotZ w.val (dense i)=∑ k,(co i k:R)*w.val (frame k) := by
    unfold dense; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => em k
  rw [ed] at h
  simp only [Function.comp_def,relZ,zsmul_eq_mul,nsmul_eq_mul] at h
  simpa [evaluate] using h
private lemma coordRule {R : Type*} [Field R] (w : solutions R) (i : Fin 48)
    (h : (den i : R) ≠ 0) : 2*w.val i=∑ j,(co i j:R)*w.val (frame j) :=
  sub_eq_zero.mp ((mul_eq_zero.mp (linearRelation w i)).resolve_left h)
private lemma coLaw (j : Fin 5) (k : Fin 144) : evaluate (fun i => (co i j:ℚ)/2) (rel k)=0 :=
  (by decide +kernel : ∀ j : Fin 5, ∀ k : Fin 144,evaluate (fun i => (co i j:ℚ)/2) (rel k)=0) j k
private noncomputable def iso : solutions ℚ ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun z := z.val ∘ frame
  invFun v := ∑ j, v j • (⟨fun i => (co i j:ℚ)/2, coLaw j⟩ : solutions ℚ)
  left_inv z := by
    ext i; have h := coordRule z i ((by decide +kernel : ∀ k : Fin 48,(den k:ℚ)≠0) i)
    change (∑ j:Fin 5, (z.val ∘ frame) j • (⟨_, coLaw j⟩ : solutions ℚ)).val i=z.val i
    simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    simp_rw [mul_div_assoc',mul_comm (z.val _)]
    rw [← Finset.sum_div,←h]; ring
  right_inv v := by
    funext i
    have h : ∀ j k : Fin 5,(co (frame j) k:ℚ)/2=if k=j then 1 else 0 := by decide +kernel
    change (∑ j:Fin 5, v j • (⟨_,coLaw j⟩ : solutions ℚ)).val (frame i)=v i
    simp [h]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev Vertex := ℤ × ℤ
private def steps : ℕ → ℤ → ℤ → Vertex → Vertex → List Vertex
  | 0,_,_,_,_ => []
  | k+1,n,d,u,v => if d=0 then [] else
    let q := n/d; let w := (q*v.1+u.1,q*v.2+u.2)
    w::steps k d (n%d) v w
/-- Up to sixteen continued-fraction steps from infinity towards a cusp. The finite
endpoint checks certify that sixteen Euclidean steps suffice for every cusp used here. -/
public def path (n d : ℤ) : List (ℤ × ℤ) := (1,0)::steps 16 n d (0,1) (1,0)
private def det (u v : Vertex) : ℤ := v.1*u.2-u.1*v.2
private def signedEdges (sign : ℤ) : List Vertex → Word 48
  | u::v::l => (sign,slotInt (det u v*v.2) u.2)::signedEdges sign (v::l)
  | _ => []
private def valid : List Vertex → Bool
  | u::v::l => (det u v).natAbs==1 && valid (v::l)
  | _ => true
/-- The two endpoints after the diagonal or upper-triangular determinant-p transform. -/
@[expose] public def segment (p : ℕ) (i : Fin 48) (r : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let (a,b,c,d) := liftRow i
  if r=p then ((p*b,d),(p*a,c)) else ((b+r*d,p*d),(a+r*c,p*c))
private def summand (p : ℕ) (i : Fin 48) (r : ℕ) : Word 48 :=
  let (u,v) := segment p i r
  signedEdges 1 (path v.1 v.2) ++ signedEdges (-1) (path u.1 u.2)
/-- Sum the signed edge words from the truncated paths for one oriented relative symbol.
For the eleven listed primes the paths are certified to reach the transformed cusps. -/
public def transform (p : ℕ) (i : Fin 48) : List (ℤ × Fin 48) :=
  (List.range (p+1)).flatMap (summand p i)
/-- For a nonzero input pair, test whether the path reaches the given cusp with only
unimodular steps. -/
public def validPathTo (x y : ℤ) : Bool :=
  let l := path x y; let w := l.getLastD (0,0)
  valid l && (w.1*y==x*w.2) && !(w.1==0 && w.2==0)

/-- Primes needed through the weight-two congruence bound at level 141. -/
@[expose] public def prime : Fin 11 → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
/-- The normalized evaluation of the congruence functional on the projective generators. -/
@[expose] public def val7 : Fin 48 → ZMod 7 :=
  ![6, 1, 0, 5, 0, 1, 4, 5, 6, 2, 1, 3, 6, 6, 3, 4, 5, 0, 1, 4, 3, 1, 6, 2, 2, 2, 2, 6, 1, 3,
    4, 1, 0, 5, 4, 3, 6, 6, 3, 1, 2, 6, 5, 4, 1, 0, 5, 0]
private lemma isSol : val7 ∈ solutions F := by
  change ∀ k : Fin 144, evaluate val7 (rel k)=0; decide +kernel
/-- Twice the rational matrix of the degree-two operator on the five generators. -/
@[expose] public def doubleMatrix : Fin 5 → Fin 5 → ℤ :=
  ![![6, 0, 0, 0, -2], ![0, 2, 0, 2, -2], ![0, 0, -2, 2, 1], ![0, 2, 0, 4, -3], ![0, 0, 4, 0,
    -2]]
private def A (i j : Fin 5) : ℚ := (doubleMatrix i j:ℚ)/2
private lemma qAction (i : Fin 48) (j : Fin 5) :
    2*evaluate (fun x => co x j) (transform 2 i)=∑ k,co i k*doubleMatrix k j :=
  (by decide +kernel : ∀ i : Fin 48,∀ j : Fin 5,
    2*evaluate (fun x => co x j) (transform 2 i)=∑ k,co i k*doubleMatrix k j) i j
private lemma frameAction (i : Fin 5) (j : Fin 5) :
    evaluate (fun x => co x j) (transform 2 (frame i))=doubleMatrix i j :=
  (by decide +kernel : ∀ i : Fin 5,∀ j : Fin 5,
    evaluate (fun x => co x j) (transform 2 (frame i))=doubleMatrix i j) i j
private def heckeVal (n : Fin 11) (i : Fin 48) := evaluate val7 (transform (prime n) i)
/-- Residues of the prime eigenvalues. -/
@[expose] public def ap : Fin 11 → ZMod 7 := ![5, 4, 4, 4, 2, 2, 1, 1, 2, 1, 5]
private def checked (j : Fin 11) := ∀ i : Fin 48, heckeVal j i=ap j*val7 i
private lemma chk0 : checked 0 := by unfold checked; decide +kernel
private lemma chk1 : checked 1 := by unfold checked; decide +kernel
private lemma chk2 : checked 2 := by unfold checked; decide +kernel
private lemma chk3 : checked 3 := by unfold checked; decide +kernel
private lemma chk4 : checked 4 := by unfold checked; decide +kernel
private lemma chk5 : checked 5 := by unfold checked; decide +kernel
private lemma chk6 : checked 6 := by unfold checked; decide +kernel
private lemma chk7 : checked 7 := by unfold checked; decide +kernel
private lemma chk8 : checked 8 := by unfold checked; decide +kernel
private lemma chk9 : checked 9 := by unfold checked; decide +kernel
private lemma chk10 : checked 10 := by unfold checked; decide +kernel
private lemma checks (j : Fin 11) : checked j := by
  fin_cases j <;> first
  | exact chk0
  | exact chk1
  | exact chk2
  | exact chk3
  | exact chk4
  | exact chk5
  | exact chk6
  | exact chk7
  | exact chk8
  | exact chk9
  | exact chk10

private lemma unique (w : solutions F) (eq : ∀ i, evaluate w.val (transform 2 i) = 5 * w.val i) :
    ∃ k : F, w.val=k • val7 := by
  let v := w.val ∘ frame
  have e (i : Fin 48) : w.val i=∑ k,(co i k:F)*v k/2 := by
    have h := coordRule w i ((by decide +kernel : ∀ j : Fin 48,(den j:F)≠0) i)
    rw [←Finset.sum_div,eq_div_iff (by decide : (2:F)≠0)]; exact (mul_comm _ _).trans h
  have frameEq (j : Fin 5) : (∑ k,(doubleMatrix j k:F)*v k)=3*v j := by
    have h := eq (frame j)
    let f : (Fin 5 → ℤ) →+ F := {
      toFun := fun z => ∑ k,(z k:F)*v k/2
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul,add_div,Finset.sum_add_distrib] }
    have hh : evaluate w.val (transform 2 (frame j))=f (evaluate co (transform 2 (frame j))) := by
      rw [evalMap]; exact congrArg (fun c => evaluate c _) (funext e)
    have em : evaluate co (transform 2 (frame j))=doubleMatrix j := by
      exact (by decide +kernel : ∀ i : Fin 5, evaluate co (transform 2 (frame i))=doubleMatrix i) j
    rw [em] at hh
    have join := hh.symm.trans h
    change (∑ k,(doubleMatrix j k:F)*v k/2)=5*v j at join
    rw [←Finset.sum_div, div_eq_iff (by decide : (2:F)≠0)] at join
    rw [join]; calc 5*v j*2 = (5*2)*v j := by ring
                    _ = _ := by rw [show (5:F)*2=3 by decide]
  have b : v= v 0 • (![1,4,1,0,5] : Fin 5 → F) := by
    have h0 := frameEq 0; have h1 := frameEq 1; have h2 := frameEq 2
    have h3 := frameEq 3; have h4 := frameEq 4
    have hh : ∀ a b c d e : F,
        6*a-2*e=3*a → 2*b+2*d-2*e=3*b → -2*c+2*d+e=3*c →
        2*b+4*d-3*e=3*d → 4*c-2*e=3*e → b=a*4 ∧ c=a ∧ d=0 ∧ e=a*5 := by
      intro a b c d e e₀ e₁ e₂ _ e₄
      have ce : e=a*5 := by
        linear_combination (norm := ring_nf) 3*e₀
        simp [show (7:F)=0 by decide,show (14:F)=0 by decide]
      have cc : c=a := by
        rw [ce] at e₄; linear_combination (norm := ring_nf) 2*e₄
        simp [show (7:F)=0 by decide,show (49:F)=0 by decide]
      have cd : d=0 := by
        rw [cc,ce] at e₂; linear_combination (norm := ring_nf) 4*e₂
        simp [show (7:F)=0 by decide]
      refine ⟨?_,cc,cd,ce⟩; rw [cd,ce] at e₁; linear_combination (norm := ring_nf) -e₁
      simp [show (14:F)=0 by decide]
    obtain ⟨eb,ec,ed,ee⟩ := hh (v 0) (v 1) (v 2) (v 3) (v 4)
      (by simpa [doubleMatrix,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using h0)
      (by simpa [doubleMatrix,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using h1)
      (by simpa [doubleMatrix,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using h2)
      (by simpa [doubleMatrix,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using h3)
      (by simpa [doubleMatrix,Fin.sum_univ_succ,sub_eq_add_neg,add_assoc] using h4)
    funext i; fin_cases i <;> simp [eb,ec,ed,ee]
  refine ⟨v 0,funext fun i => ?_⟩; rw [e]
  have id (j : Fin 48) : (∑ k,(co j k:F)*(![1,4,1,0,5] : Fin 5 → F) k/2)=val7 j :=
    (by decide +kernel : ∀ j : Fin 48,(∑ k,(co j k:F)*(![1,4,1,0,5] : Fin 5 → F) k/2)=val7 j) j
  conv_lhs => rw [b]
  simp only [Pi.smul_apply,smul_eq_mul]; rw [← id,Finset.mul_sum]; apply Finset.sum_congr rfl
  intro k _; ring
private def lap : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0,_ => 1
  | n+1,A => ∑ i, (-1:ℚ)^i.val*A 0 i*lap n (A.submatrix Fin.succ i.succAbove)
private lemma correct (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : A.det=lap n A := by
  induction n with
  | zero => simp [lap]
  | succ n ih => rw [Matrix.det_succ_row_zero,lap]; simp_rw [ih]

private lemma polyA : Matrix.charpoly (A : Matrix (Fin 5) (Fin 5) ℚ) =
    let x := (Polynomial.X : ℚ[X]); (x-3)*(x^4-x^3-5*x^2+5*x-1) := by
  let M : Matrix (Fin 5) (Fin 5) ℚ := A
  let f : ℚ[X] := (Polynomial.X-3)*(Polynomial.X^4-Polynomial.X^3-5*Polynomial.X^2+5*Polynomial.X-1)
  change M.charpoly=f
  let S : Finset ℚ := {0,1,2,3,4,5}
  have c : S.card=6 := by decide +kernel
  apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (s:=S)
  · rw [c, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; decide
  · rw [c]; unfold f; compute_degree!
  · intro z hz; rw [Matrix.eval_charpoly]
    rw [correct]; simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [f,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one] <;> decide +kernel
/-- $p$ minus the number of affine solutions modulo $p$. -/
public def signedTrace (p : ℕ) [NeZero p] : ℤ :=
  (p:ℤ)-((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun u => u.2^2+u.2=u.1^3+u.1^2-12*u.1+2)).card
private lemma count0 : signedTrace 2= -2 := by decide +kernel
private lemma count1 : signedTrace 3=1 := by decide +kernel
private lemma count2 : signedTrace 5= -3 := by decide +kernel
private lemma count3 : signedTrace 7= -3 := by decide +kernel
private lemma count4 : signedTrace 11= -5 := by decide +kernel
private lemma count5 : signedTrace 13=2 := by decide +kernel
private lemma count6 : signedTrace 17= -6 := by decide +kernel
private lemma count7 : signedTrace 19= -6 := by decide +kernel
private lemma count8 : signedTrace 23=9 := by decide +kernel
private lemma count9 : signedTrace 29=1 := by decide +kernel
private lemma count10 : signedTrace 31= -2 := by decide +kernel
/-- Prime traces of the conductor-141 curve, with the split multiplicative value at three. -/
@[expose] public def bp : Fin 11 → ℤ := ![-2, 1, -3, -3, -5, 2, -6, -6, 9, 1, -2]
private lemma count (j : Fin 11) : let p := prime j; let _ : NeZero p :=
    ⟨(by decide +kernel : ∀ i : Fin 11, prime i≠0) j⟩; signedTrace p=bp j := by
  fin_cases j
  · exact count0
  · exact count1
  · exact count2
  · exact count3
  · exact count4
  · exact count5
  · exact count6
  · exact count7
  · exact count8
  · exact count9
  · exact count10
/-- The least prime factor slot for indices two through thirty-two. -/
private def idx : Fin 33 → Fin 11 :=
  ![0, 0, 0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 5, 0, 1, 0, 6, 0, 7, 0, 1, 0, 8, 0, 2, 0, 1, 0, 9,
    0, 10, 0]
private def lower : Fin 33 → F :=
  ![0, 1, 5, 4, 2, 4, 6, 4, 0, 6, 6, 2, 1, 2, 6, 2, 3, 1, 2, 1, 1, 2, 3, 2, 0, 4, 3, 5, 1, 1,
    3, 5, 1]
private def upper : Fin 33 → F :=
  ![0, 1, 5, 1, 2, 4, 5, 4, 0, 1, 6, 2, 2, 2, 6, 4, 3, 1, 5, 1, 1, 4, 3, 2, 0, 4, 3, 1, 1, 1,
    6, 5, 1]
private def stabil (a : ℕ → F) (c : F) (n : ℕ) := a n-(if 3∣n then c*a (n/3) else 0)
/-- Hecke coefficient recurrence at primes through 31, with the bad Euler factor at three
when the level is 141. -/
public def recurrence (a : ℕ → ZMod 7) (N : ℕ) (v : Fin 11 → ZMod 7) : Prop :=
  a 1=1 ∧ ∀ n : Fin 33, 2≤n.val → ∀ j : Fin 11, prime j ∣ n.val →
    a n.val = v j*a (n.val/prime j) -
      (if prime j ∣ n.val/prime j ∧ ¬prime j ∣ N then (prime j:F)*a (n.val/prime j/prime j) else 0)
private lemma fills (N : ℕ) (v : Fin 11 → F) (tab : Fin 33 → F)
    (T : recurrence (fun n => tab ⟨n % 33, by omega⟩) N v) (a : ℕ → F) (h : recurrence a N v) :
    ∀ n : Fin 33, 0 < n.val → a n.val=tab n := by
  have go (n : ℕ) (hn : n<33) (hn' : 0<n) : a n=tab ⟨n,hn⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases e : n=1
      · subst n; exact h.1.trans T.1.symm
      let i : Fin 33 := ⟨n,hn⟩; let j := idx i; let p := prime j
      have n2 : 2 ≤ n := by omega
      have hd := (by decide +kernel : ∀ i : Fin 33, 2 ≤ i.val →
        prime (idx i)∣i.val ∧ 1 < prime (idx i) ∧ prime (idx i) ≤ i.val) i n2
      change p∣n ∧ 1<p ∧ p≤n at hd
      have hk : n/p<n := Nat.div_lt_self hn' hd.2.1
      have hk0 : 0<n/p := Nat.div_pos hd.2.2 (by omega)
      have hk' : n/p/p<n := (Nat.div_le_self _ _).trans_lt hk
      have t := T.2 i n2 j hd.1; have u := h.2 i n2 j hd.1
      change a n=v j*a (n/p)-(if p∣n/p ∧ ¬p∣N then (p:F)*a (n/p/p) else 0) at u
      change tab ⟨n%33,_⟩=v j*tab ⟨n/p%33,_⟩-(if p∣n/p ∧ ¬p∣N then
        (p:F)*tab ⟨n/p/p%33,_⟩ else 0) at t
      rw [u]; simp only [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (hk.trans hn),
        Nat.mod_eq_of_lt (hk'.trans hn)] at t
      rw [ih _ hk (hk.trans hn) hk0]; split_ifs with hdv
      · have kpos : 0<n/p/p := Nat.div_pos (Nat.le_of_dvd hk0 hdv.1) (by omega)
        rw [ih _ hk' (hk'.trans hn) kpos]; simpa [hdv] using t.symm
      · simpa [hdv] using t.symm
  exact fun i h => go i.val i.isLt h
private lemma diffTable : ∀ i : Fin 33, upper i=lower i-
    (if 3∣i.val then 3*lower ⟨i.val/3,Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.isLt⟩ else 0) := by
  decide +kernel
private lemma coeffs (a g : ℕ → F) (ha : recurrence a 141 (fun i => bp i))
    (hg : recurrence g 47 ap) :
    (∀ n : Fin 33, 0 < n.val → a n.val=stabil g 3 n.val) ∧
    (∀ c : F, (∀ n : Fin 33, 0 < n.val → a n.val=stabil g c n.val) ↔ c=3) := by
  have t (i : Fin 33) := fills _ _ upper (by unfold recurrence; decide +kernel) a ha i
  have s (i : Fin 33) := fills _ _ lower (by unfold recurrence; decide +kernel) g hg i
  have go (i : Fin 33) (hi : 0 < i.val) : a i.val=stabil g 3 i.val := by
    have d := diffTable i
    rw [t i hi,stabil,s i hi,d]; split_ifs with hd
    · have e : 0 < i.val/3 := Nat.div_pos (Nat.le_of_dvd hi hd) (by decide)
      rw [s ⟨i.val/3,by omega⟩ e]
    · rfl
  refine ⟨go,fun c => ⟨fun H => ?_,fun h => h ▸ go⟩⟩
  have tt := t 3 (by decide); have ss := s 3 (by decide); have e := H 3 (by decide)
  change a 3=1 at tt; change g 3=4 at ss
  change a 3 = g 3 - c*g 1 at e; rw [hg.1,tt,ss,mul_one] at e
  have clean (v : F) : (1=4-v) → v=3 := (by decide : ∀ v : F, 1=4-v → v=3) v
  exact clean c e

private def goodPaths (j : Fin 11) := ∀ i : Fin 48, ∀ r : Fin (prime j+1),
    let (x,y) := segment (prime j) i r.val
    validPathTo x.1 x.2=true ∧ validPathTo y.1 y.2=true
private lemma path0 : goodPaths 0 := by unfold goodPaths; decide +kernel
private lemma path1 : goodPaths 1 := by unfold goodPaths; decide +kernel
private lemma path2 : goodPaths 2 := by unfold goodPaths; decide +kernel
private lemma path3 : goodPaths 3 := by unfold goodPaths; decide +kernel
private lemma path4 : goodPaths 4 := by unfold goodPaths; decide +kernel
private lemma path5 : goodPaths 5 := by unfold goodPaths; decide +kernel
private lemma path6 : goodPaths 6 := by unfold goodPaths; decide +kernel
private lemma path7 : goodPaths 7 := by unfold goodPaths; decide +kernel
private lemma path8 : goodPaths 8 := by unfold goodPaths; decide +kernel
private lemma path9 : goodPaths 9 := by unfold goodPaths; decide +kernel
private lemma path10 : goodPaths 10 := by unfold goodPaths; decide +kernel
private lemma paths (j : Fin 11) : goodPaths j := by
  fin_cases j <;> first
  | exact path0
  | exact path1
  | exact path2
  | exact path3
  | exact path4
  | exact path5
  | exact path6
  | exact path7
  | exact path8
  | exact path9
  | exact path10
private lemma rationalFrame (w : solutions ℚ) (j : Fin 5) :
    evaluate w.val (transform 2 (frame j)) = ∑ k, A j k*w.val (frame k) := by
  let f : (Fin 5 → ℤ) →+ ℚ := {
    toFun := fun z => ∑ k,(z k:ℚ)*w.val (frame k)/2
    map_zero' := by simp
    map_add' := fun x y => by simp [add_mul,add_div,Finset.sum_add_distrib] }
  have id : w.val=f ∘ co := by
    funext i; change _=∑ k,(co i k:ℚ)*w.val (frame k)/2
    have e := coordRule w i ((by decide +kernel : ∀ j : Fin 48,(den j:ℚ)≠0) i)
    rw [←Finset.sum_div,eq_div_iff (by decide : (2:ℚ)≠0)]; exact (mul_comm _ _).trans e
  conv_lhs => rw [id,←evalMap]
  have eq : evaluate co (transform 2 (frame j))=doubleMatrix j :=
    (by decide +kernel : ∀ k : Fin 5,evaluate co (transform 2 (frame k))=doubleMatrix k) j
  rw [eq]; change (∑ k,(doubleMatrix j k:ℚ)*w.val (frame k)/2)=_
  apply Finset.sum_congr rfl; intro k _; change _/2=(_/2)*_; ring
private lemma factor7 : let x := (X : F[X])
    x^4-x^3-5*x^2+5*x-1=(x+2)*(x^3+4*x^2+x+3) ∧ Irreducible (x^3+4*x^2+x+3) := by
  dsimp only; constructor
  · have h : (7:F[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=F)) (by decide : (7:F)=0)
    linear_combination (-X^3-2*X^2-1)*h
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc]; have dg : (X^3+4*X^2+X+3 : F[X]).natDegree=3 := by compute_degree!
      rw [dg]; decide
    · intro z; simp only [IsRoot,eval_add,eval_pow,eval_mul,eval_X,eval_ofNat]
      exact (by decide +kernel : ∀ z : F,z^3+4*z^2+z+3≠0) z
end StabilizedSymbols
open StabilizedSymbols Polynomial
attribute [local instance] StabilizedSymbols.prime7 StabilizedSymbols.prime47

/-- **The mod-seven stabilization from level forty-seven to level 141.**
The plus Manin presentation at 47 has relative rank five. The degree-two operator has a unique
line of functionals of eigenvalue −2 in characteristic seven. Its eigenvalues at 2 and 3 are
5 and 4, whereas the coefficient at 3 of the conductor-141 curve is 1. Take as inputs the
modular correspondence for y²+y=x³+x²−12x+2, the plus-symbol realization of the normalized
level-47 eigenform at the prime above seven sending its second coefficient to −2, and the
usual Hecke recurrence. At the common level use the two oldform substitutions q and q³.
Then the unique correction is g(q)−3g(q³): its coefficients match the curve’s through 32.
Assuming the weight-two Sturm criterion at level 141, they agree at every index. The index
of the congruence subgroup is 192. This does not assume level lowering or agreement at 3.

Source: K. Ribet and W. Stein, *Lectures on Serre’s conjectures*, [§1.4, pp. 12–13](https://wstein.org/papers/serre/ribet-stein.pdf#page=16)
and [§2.4.2, p. 31](https://wstein.org/papers/serre/ribet-stein.pdf#page=35).
The oldform correction and the finite bound check are derived here. -/
public theorem the_mod_seven_stabilization_from_level_forty_seven_to_level_141 :
    Nonempty (solutions ℚ ≃ₗ[ℚ] (Fin 5 → ℚ)) ∧
    (∀ w : solutions ℚ, ∀ j, ((transform 2 (frame j)).map (fun t => t.1 • w.val t.2)).sum=
      ∑ k,(doubleMatrix j k:ℚ)/2*w.val (frame k)) ∧
    (Matrix.charpoly (fun i k => (doubleMatrix i k:ℚ)/2) =
      let x := (X:ℚ[X]); (x-3)*(x^4-x^3-5*x^2+5*x-1)) ∧
    (let x := (X:(ZMod 7)[X]); x^4-x^3-5*x^2+5*x-1=(x+2)*(x^3+4*x^2+x+3) ∧
      Irreducible (x^3+4*x^2+x+3)) ∧
    val7∈solutions (ZMod 7) ∧ val7 ∘ frame=![1,4,1,0,5] ∧
    (∀ w : solutions (ZMod 7), (∀ i, ((transform 2 i).map (fun t => t.1 • w.val t.2)).sum=
      5*w.val i) → ∃ k : ZMod 7, w.val=k • val7) ∧
    (∀ j i, ((transform (prime j) i).map (fun t => t.1 • val7 t.2)).sum=ap j*val7 i) ∧
    (∀ j i (r : Fin (prime j+1)), let (x,y) := segment (prime j) i r.val
      validPathTo x.1 x.2=true ∧ validPathTo y.1 y.2=true) ∧
    (∀ j, let p := prime j; let _ : NeZero p := ⟨(by decide +kernel : ∀ j, prime j≠0) j⟩
      signedTrace p=bp j) ∧
    ({x : ZMod 7 | x^2-4*x+3=0}={1,3}) ∧
    ∀ a g : ℕ → ZMod 7, recurrence a 141 (fun i => bp i) → recurrence g 47 ap →
      let old := fun c n => g n-(if 3∣n then c*g (n/3) else 0)
      (∀ i : Fin 33, i≠0 → a i.val=old 3 i.val) ∧
      (∀ c, (∀ n : Fin 33, 0 < n.val → a n.val=old c n.val) ↔ c=3) ∧
      ((∀ c, (∀ n, 1≤n → n≤2*(3+1)*(47+1)/12 → a n=old c n) → ∀ n, 0<n → a n=old c n) →
        ∀ n, 0<n → a n=old 3 n) := by
  refine ⟨⟨iso⟩,rationalFrame,polyA,factor7,isSol,by decide +kernel,unique,checks,paths,count,?_,?_⟩
  · ext x; exact (by decide : ∀ x : ZMod 7, x^2-4*x+3=0 ↔ x=1 ∨ x=3) x
  · intro a g ha hg; have h := coeffs a g ha hg
    exact ⟨fun i ne => h.1 i (by omega),h.2,fun st => st 3 (fun n hn hb =>
      h.1 ⟨n,by omega⟩ hn)⟩
end MetaMathlibExt
