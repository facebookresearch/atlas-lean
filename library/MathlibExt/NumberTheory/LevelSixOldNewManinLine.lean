/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open Finset Submodule

namespace MetaMathlibExt
namespace SixManin

/-- Primitive points of the projective line modulo 6, in the chosen order. -/
@[expose] public def row : Fin 12 → ZMod 6 × ZMod 6 :=
  ![(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 3), (2, 5), (3, 1), (3,
    2)]

/-- The order-two and order-three Manin substitutions on points of the projective line. -/
@[expose] public def turn : Fin 2 → Fin 12 → Fin 12 :=
  ![![1, 0, 6, 9, 10, 7, 2, 5, 11, 3, 4, 8], ![1, 6, 9, 10, 7, 2, 0, 11, 3, 5, 8, 4]]

private abbrev C (n : ℕ) := Fin n → ℤ
private def delta {n : ℕ} (i : Fin n) : C n := Pi.single i 1

/-- The two- and three-term relations on the twelve integral generators. -/
@[expose] public def relation (i : Fin 24) : Fin 12 → ℤ :=
  let j : Fin 12 := ⟨i.val % 12, Nat.mod_lt _ (by decide)⟩
  if i.val < 12 then Pi.single j 1 + Pi.single (turn 0 j) 1 else
    Pi.single j 1 + Pi.single (turn 1 j) 1 + Pi.single (turn 1 (turn 1 j)) 1

/-- The integral relative modular-symbol module in its Manin presentation. -/
public abbrev Symbols := (Fin 12 → ℤ) ⧸ span ℤ (Set.range relation)

/-- Three distinguished Manin generators in the quotient. -/
@[expose] public def base : Fin 3 → Fin 12 := ![1, 10, 11]

/-- The class of a single oriented Manin edge. -/
public def edge (i : Fin 12) : Symbols := Submodule.Quotient.mk (Pi.single i (1:ℤ))

private def points : Fin 12 → C 3 :=
  ![![-1, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, -1, 1], ![0, -1, 0], ![0, -1, 1], ![0, 0, 0], ![0,
    1, -1], ![0, 0, -1], ![0, 1, -1], ![0, 1, 0], ![0, 0, 1]]
private def certificate : Fin 12 → Fin 24 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0], ![-1, 0, -1, -1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![-1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 1, 0,
    0, 1, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0,
    0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private noncomputable def lin {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n → M) : C n →ₗ[ℤ] M := ∑ i, (LinearMap.proj i).smulRight (f i)

private lemma lin_apply {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n → M) (v : C n) : lin f v = ∑ i, v i • f i := by simp [lin]

private lemma lin_delta {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : Fin n → M) (j : Fin n) : lin f (delta j) = f j := by
  rw [lin_apply]; simp [delta,Pi.single_apply]

private lemma lin_ext {n : ℕ} {M : Type*} [AddCommGroup M]
    {f g : C n →ₗ[ℤ] M} (h : ∀ i, f (delta i) = g (delta i)) : f=g := by
  apply (Pi.basisFun ℤ (Fin n)).ext
  simpa only [Pi.basisFun_apply,delta] using h

private lemma encode_rel : span ℤ (Set.range relation) ≤ LinearMap.ker (lin points) := by
  rw [span_le]; rintro _ ⟨i,rfl⟩; change lin points (relation i) = 0
  rw [lin_apply]
  exact (by decide +kernel : ∀ i : Fin 24, (∑ j, relation i j • points j) = 0) i

private lemma decomposes (i : Fin 12) : edge i = ∑ k, points i k • edge (base k) := by
  let Q := span ℤ (Set.range relation)
  change Q.mkQ (delta i) = ∑ k, points i k • Q.mkQ (delta (base k))
  simp_rw [← map_smul]; rw [← map_sum]
  apply (Submodule.Quotient.eq Q).mpr
  have cert := (by decide +kernel : ∀ i : Fin 12,
    delta i - (∑ k, points i k • delta (base k)) = ∑ j, certificate i j • relation j) i
  rw [cert]; exact Q.sum_mem fun j _ => Q.smul_mem _ (subset_span ⟨j,rfl⟩)

private noncomputable def basisEquiv : Symbols ≃ₗ[ℤ] C 3 := by
  let Q := span ℤ (Set.range relation)
  let f := Q.liftQ (lin points) encode_rel
  let g := lin (fun k => edge (base k))
  have f_edge (j : Fin 12) : f (edge j) = points j := lin_delta points j
  have fg : f.comp g = LinearMap.id := lin_ext (fun j => by
    change f (lin (fun k : Fin 3 => edge (base k)) (delta j))=delta j
    rw [lin_delta,f_edge]; exact (by decide +kernel : ∀ i : Fin 3, points (base i)=delta i) j)
  have gf : (g.comp f).comp Q.mkQ = Q.mkQ := lin_ext (fun j => by
    change g (f (edge j))=edge j
    rw [f_edge,lin_apply]; exact (decomposes j).symm)
  exact LinearEquiv.ofLinearMap f g fg (by
    apply LinearMap.ext; intro q; obtain ⟨a,rfl⟩ := Q.mkQ_surjective q
    exact LinearMap.congr_fun gf a)

private lemma basis_edge (j : Fin 12) : basisEquiv (edge j) = points j := lin_delta points j

private abbrev F := ZMod 6
private def propRow (v w : F × F) : Prop := v=w ∨ v=-w
private instance decPropRow (v w : F × F) : Decidable (propRow v w) :=
  inferInstanceAs (Decidable (_ ∨ _))
/-- The canonical index of a primitive bottom row modulo six. -/
public def projectiveIndex (c d : ZMod 6) : Fin 12 :=
  ((List.finRange 12).find? (fun j => decide (propRow (c,d) (row j)))).getD 0

private lemma maninTable :
    (∀ a b c d : F, a*d-b*c=1 → propRow (c,d) (row (projectiveIndex c d))) ∧
    (∀ i j, propRow (row i) (row j) → i=j) ∧
    ∀ i, (let (c,d) := row i;
      propRow (d,-c) (row (turn 0 i)) ∧ propRow (c+d,-c) (row (turn 1 i))) := by
  decide +kernel

/-- Cusp coordinate, ordered by denominator gcd one, two, three, six. -/
@[expose] public def cusp (c : ZMod 6) : Fin 4 :=
  if c.val%2=0 then (if c.val%3=0 then 3 else 1) else (if c.val%3=0 then 2 else 0)

/-- Degree-zero boundary of an oriented edge. -/
@[expose] public def divEdge (start finish : Fin 4) : Fin 4 → ℤ :=
  Pi.single finish 1 - Pi.single start 1

/-- Three independent coordinates of a degree-zero cusp divisor. -/
public def boundaryCoordinates {R : Type*} [Ring R] (v : Fin 4 → R) : Fin 3 → R :=
  ![-v 3,v 1+v 2,-v 1]
private def asDiv {R : Type*} [Ring R] (v : Fin 3 → R) : Fin 4 → R := ![v 0-v 1,-v 2,v 1+v 2,-v 0]
private lemma div_iso (v : C 4) (h : ∑ i, v i = 0) : asDiv (boundaryCoordinates v)=v := by
  simp only [Fin.sum_univ_four] at h
  funext i; fin_cases i <;> simp [asDiv,boundaryCoordinates]; omega
private lemma iz (v : C 3) : boundaryCoordinates (asDiv v)=v := by
  funext i; fin_cases i <;> simp [asDiv,boundaryCoordinates]

private lemma boundary_all : ∀ i,
    points i = boundaryCoordinates (divEdge (cusp (row i).2) (cusp (row i).1)) := by
  decide +kernel

/-- Apply an integral matrix in row coordinates. -/
public abbrev applyRows {R : Type*} [CommRing R] (f : Fin 3 → Fin 3 → ℤ) (v : Fin 3 → R) :
    Fin 3 → R := Matrix.vecMul v (Matrix.of fun i j => (f i j : R))

private def lifts : Fin 3 → ℤ × ℤ × ℤ × ℤ := ![(0,-1,1,0),(1,0,3,1),(-1,-1,3,2)]

/-- Bad-prime Hecke sum on cusp boundaries. Terms are reduced before taking the denominator. -/
@[expose] public def heckePath (p : ℕ) (a b c d : ZMod 6) : Fin 4 → ℤ :=
  let den (u v : ZMod 6) (j : ℕ) := if (u+j*v).val % p = 0 then v else p*v
  ∑ j ∈ Finset.range p, divEdge (cusp (den b d j)) (cusp (den a c j))

/-- Images of the three oriented basis paths under the bad-prime sum. -/
public def heckeRows (p : ℕ) (i : Fin 3) : Fin 3 → ℤ :=
  let (a,b,c,d) := lifts i
  boundaryCoordinates (heckePath p a b c d)

private lemma hecke_all : ∀ (p : Fin 2) (a b c d : F), a*d-b*c=1 →
    let ℓ := if p=0 then 2 else 3
    boundaryCoordinates (heckePath ℓ a b c d) =
      applyRows (heckeRows ℓ) (points (projectiveIndex c d)) := by decide +kernel

/-- Three integral vectors in the path basis. -/
public def eigenrows : Fin 3 → Fin 3 → ℤ := ![![1,2,-1],![1,1,0],![1,1,-1]]
private def coordinates {R : Type*} [CommRing R] (v : Fin 3 → R) : Fin 3 → R :=
  ![v 1-v 0, v 0+v 2, -v 2-v 1+v 0]

private lemma eigenbasis (v : C 3) : applyRows eigenrows (coordinates v)=v := by
  funext i; fin_cases i <;> simp [applyRows, Matrix.vecMul, dotProduct,
    eigenrows, coordinates, Fin.sum_univ_three] <;> ring
private lemma inverse_basis (v : C 3) : coordinates (applyRows eigenrows v)=v := by
  funext i; fin_cases i <;> simp [applyRows, Matrix.vecMul, dotProduct,
    eigenrows, coordinates, Fin.sum_univ_three] <;> ring

/-- Joint eigenvalues of an integral combination of the Hecke operators. -/
public def eigenvalueOrder : Subring (Fin 3 → ℤ) := Subring.closure {![1,1,2],![1,3,1]}

private lemma order_test (v : C 3) : v ∈ eigenvalueOrder ↔ 2 ∣ v 1-v 0 := by
  let equalMod : Subring (C 3) := (RingHom.eqLocus
    ((Int.castRingHom (ZMod 2)).comp (Pi.evalRingHom _ 0))
    ((Int.castRingHom (ZMod 2)).comp (Pi.evalRingHom _ 1)))
  have cond (y : C 3) : y ∈ equalMod ↔ 2 ∣ y 1-y 0 := by
    change (y 0 : ZMod 2)=y 1 ↔ _
    rw [eq_comm,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl
  constructor
  · intro hv; apply (cond _).mp
    refine (Subring.closure_le.mpr (show {![1,1,2],![1,3,1]} ⊆ (equalMod : Set (C 3)) from ?_)) hv
    rintro y (rfl|h)
    · exact (cond _).mpr (by decide)
    · obtain rfl := Set.mem_singleton_iff.mp h; exact (cond _).mpr (by decide)
  · rintro ⟨k,h⟩
    have u : (![1,1,2]:C 3)∈eigenvalueOrder := Subring.subset_closure (by simp)
    have w : (![1,3,1]:C 3)∈eigenvalueOrder := Subring.subset_closure (by simp)
    have H := eigenvalueOrder.add_mem (eigenvalueOrder.zsmul_mem eigenvalueOrder.one_mem (v 0))
      (eigenvalueOrder.add_mem
      (eigenvalueOrder.zsmul_mem (eigenvalueOrder.sub_mem w eigenvalueOrder.one_mem) k)
      (eigenvalueOrder.zsmul_mem (eigenvalueOrder.sub_mem u eigenvalueOrder.one_mem) (v 2-v 0)))
    convert H using 1
    funext j; fin_cases j <;> simp [show (1:C 3)=![1,1,1] by funext i; fin_cases i <;> rfl]; omega

private def transferReps (i : Fin 4) : List (ℤ × ℤ × ℤ × ℤ) :=
  ![[(1,1,2,3),(-1,0,2,-1),(1,0,2,1),(1,0,0,1)],[(1,0,0,1),(1,1,0,1),(1,-1,0,1),(3,1,2,1)],
    [(-1,-1,3,2),(1,0,3,1),(1,0,0,1)],[(1,0,0,1),(1,1,0,1),(2,-1,3,-1)]] i
private def params (i : Fin 4) : ℕ × ℕ × ℕ := ![(2,3,1),(2,3,3),(3,2,1),(3,2,2)] i

private def projClass (a b : ℤ) (q : ℕ) := if a % q = 0 then q else
  (((b%q)*((a%q).toNat.gcdA q)) % q).toNat

private lemma transversals : ∀ i,
    let (m,l,t) := params i; let reps := transferReps i
    (∀ v ∈ reps, v.1*v.2.2.2-v.2.1*v.2.2.1=1 ∧ (m:ℤ)∣v.2.2.1) ∧
      (reps.map fun v => if t=1 then projClass v.2.2.1 v.2.2.2 l else
        projClass v.1 v.2.1 l)=List.range (l+1) := by decide +kernel

/-- Transfer of the path from infinity to zero from the two smaller prime levels. -/
public def transfer (i : Fin 4) : Fin 3 → ℤ :=
  let t : ℤ := (params i).2.2
  boundaryCoordinates (((transferReps i).map (fun v =>
    let (a,b,c,d) := v
    let den (u v : ℤ) := (t*v) / (Int.gcd u (t*v) : ℤ)
    divEdge (cusp (den a c)) (cusp (den b d)))).sum)

/-- The boundary pushforward to level two or three. -/
public def traceToPrime (p : Fin 2) (v : Fin 3 → ℚ) : ℚ :=
  if p=0 then asDiv v 0+asDiv v 2 else asDiv v 0+asDiv v 1

private lemma degens :
    span ℚ (Set.range (fun i j => (transfer i j : ℚ))) = ⊤ ∧
    ∀ v : Fin 3 → ℚ, (∀ p, traceToPrime p v=0) ↔ ∃ q : ℚ, v=q • (fun j => (eigenrows 0 j:ℚ)) := by
  have data : transfer = ![![1,-2,3],![3,2,1],![1,-1,-1],![2,1,-2]] := by decide +kernel
  constructor
  · let L := span ℚ (Set.range (fun i j => (transfer i j : ℚ)))
    apply top_unique; intro v _
    have mem (i : Fin 4) : (fun j => (transfer i j:ℚ)) ∈ L := subset_span ⟨i,rfl⟩
    have H := L.add_mem (L.smul_mem ((1/24:ℚ)*v 0+(-1/6:ℚ)*v 1+(5/24:ℚ)*v 2) (mem 0))
      (L.add_mem (L.smul_mem ((5/24:ℚ)*v 0+(1/6:ℚ)*v 1+(1/24:ℚ)*v 2) (mem 1))
        (L.smul_mem ((1/3:ℚ)*v 0+(-1/3:ℚ)*v 1+(-1/3:ℚ)*v 2) (mem 2)))
    convert H using 1; funext j; fin_cases j <;> simp [data] <;> ring
  · intro v
    constructor
    · intro h; have h₁ := h 0; have h₂ := h 1
      simp [traceToPrime,asDiv] at h₁ h₂
      exact ⟨v 0,by funext j; fin_cases j <;> simp [eigenrows] <;> linarith⟩
    · rintro ⟨q,rfl⟩ j; fin_cases j <;> simp [traceToPrime,asDiv,eigenrows] <;> ring

private def matchRep (i : Fin 4) (a b c d : F) (g : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (A,B,C,D) := g
  if (params i).2.2=1 then c*D=d*C else ((b*A-a*B : F).val%(params i).2.1)==0

private lemma uniqueRep : ∀ (i : Fin 4) (a b c d : F), a*d-b*c=1 → c.val%(params i).1=0 →
    ((transferReps i).filter (matchRep i a b c d)).length=1 := by decide +kernel

private lemma trace_unchanged (i : Fin 4) (c : ℤ) :
    ((params i).1 : ℤ) ∣ c / (Int.gcd (params i).2.2 c : ℤ) ↔ ((params i).1:ℤ) ∣ c := by
  let g : ℤ := Int.gcd (params i).2.2 c
  have gc : g ∣ c := Int.gcd_dvd_right ..
  have gd : g ∣ ((params i).2.2:ℤ) := Int.gcd_dvd_left ..
  have h : IsCoprime ((params i).1 : ℤ) g := by
    have cp : IsCoprime ((params i).1:ℤ) ((params i).2.2:ℤ) := by
      fin_cases i <;> norm_num [params,Int.isCoprime_iff_gcd_eq_one]
    exact cp.of_isCoprime_of_dvd_right gd
  change _ ∣ c/g ↔ _ ∣ c
  nth_rw 2 [←Int.ediv_mul_cancel gc]
  exact ⟨fun d => dvd_mul_of_dvd_left d _,fun d => h.dvd_of_dvd_mul_right d⟩

end SixManin

open SixManin in
/-- **The old and new intersection for modular symbols at level six.**
In the integral relative weight-two Manin module at level six, use the path basis A from
infinity to zero, B from zero to one third, and C from minus one half to minus one third.
Up to sign, the simultaneous primitive eigenvectors for the two bad-prime Hecke operators are
A+2B−C, A+B and A+B−C. Their eigenvalue pairs at two and three are (1,1), (1,3) and (2,1).
They form an integral basis. In these coordinates the order generated by the two bad-prime Hecke
operators consists exactly of the integer triples whose first two entries agree modulo two.

Over the rationals the old subspace is the whole relative module. Its intersection with the
new subspace is the first eigenline. The transfers from levels two and three span all three
dimensions; the traces to those levels kill precisely that line. These are relative symbols,
not a new cuspidal eigenform.

Source: William Stein, *Modular Forms: A Computational Approach*,
[Examples 3.14 and 3.19, pp. 45–50](https://wstein.org/books/modform/stein-modform.pdf#page=59),
[Example 8.28, p. 144](https://wstein.org/books/modform/stein-modform.pdf#page=158).
Stein computes the operators and the old and new dimensions. The common integral basis and
the index-two order are derived here. -/
public theorem the_old_and_new_intersection_for_modular_symbols_at_level_six :
    ∃ E : Symbols ≃ₗ[ℤ] (Fin 3 → ℤ),
      (∀ i, E (edge (base i)) = Pi.single i 1) ∧
      (∀ i, E (edge i) = boundaryCoordinates (divEdge (cusp (row i).2) (cusp (row i).1))) ∧
      (∀ (p : Fin 2) (a b c d : ZMod 6), a*d-b*c=1 →
        let ℓ := if p=0 then 2 else 3
        applyRows (heckeRows ℓ) (E (edge (projectiveIndex c d))) =
          boundaryCoordinates (heckePath ℓ a b c d)) ∧
      (∀ i, applyRows (heckeRows 2) (eigenrows i) = (![1,1,2] i : ℤ) • eigenrows i ∧
        applyRows (heckeRows 3) (eigenrows i) = (![1,3,1] i : ℤ) • eigenrows i) ∧
      Function.Bijective (applyRows eigenrows : (Fin 3 → ℤ) → (Fin 3 → ℤ)) ∧
      (∀ v, v ∈ eigenvalueOrder ↔ 2 ∣ v 1-v 0) ∧
      span ℚ (Set.range (fun i j => (transfer i j : ℚ))) = ⊤ ∧
      ∀ v : Fin 3 → ℚ, (∀ p, traceToPrime p v=0) ↔ ∃ q : ℚ, v=q • (fun j => (eigenrows 0 j:ℚ)) := by
  refine ⟨basisEquiv,fun i => (basis_edge _).trans ?_,
    fun i => (basis_edge i).trans (boundary_all i),
    fun p a b c d h => ?_,?_,⟨Function.LeftInverse.injective inverse_basis,
      Function.RightInverse.surjective eigenbasis⟩,
    order_test,degens.1,degens.2⟩
  · exact (by decide +kernel : ∀ i : Fin 3, points (base i)=delta i) i
  · dsimp only; rw [basis_edge]; exact (hecke_all p a b c d h).symm
  · decide +kernel

end MetaMathlibExt
