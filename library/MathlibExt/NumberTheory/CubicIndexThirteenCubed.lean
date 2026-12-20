/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic

/-!
# The cubic power order of index thirteen cubed

Write the generator as $a=13b+5$, where $b^3=b+2$. Trace pairings put every algebraic
integer in the lattice with denominator 104 in the $b$-power basis. Trace, trace of the
square, and norm then certify saturation at two and thirteen. An integral change of basis
recovers the displayed maximal-order basis in terms of $a$.

## References

* William Stein, *Algebraic Number Theory, a Computational Approach*, Example 2.3.18,
  pp. 31–32, <https://wstein.org/books/ant/ant.pdf>.
-/

namespace MathlibExt.NumberTheory
namespace CubicIndexAux

open Polynomial Module Matrix AdjoinRoot

private noncomputable abbrev f : ℚ[X] := X^3-X-2
private abbrev K := AdjoinRoot f
private noncomputable abbrev b : K := root f
private lemma mon : f.Monic := by dsimp [f]; monicity!
private lemma deg : f.natDegree=3 := by dsimp [f]; compute_degree!
private lemma rootEq : b^3=b+2 := by
  have H := AdjoinRoot.eval₂_root f
  simpa [f,eval₂_sub,eval₂_pow,sub_eq_iff_eq_add,add_comm] using H
private lemma integralB : IsIntegral ℤ b := by
  refine ⟨X^3-X-2,by monicity!,?_⟩
  change aeval b (X^3-X-2 : ℤ[X]) = 0
  simp only [map_sub,map_pow,aeval_X,map_ofNat]; linear_combination rootEq
private instance citcInst1 : Fact (Irreducible f) := ⟨by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
  intro x hx
  have E : x^3-x-2=0 := by simpa [IsRoot,f] using hx
  have hi : IsIntegral ℤ x := ⟨X^3-X-2,by monicity!,by simpa using E⟩
  obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hi
  have e : a^3-a-2=0 := by exact_mod_cast (show (a:ℚ)^3-a-2=0 by change (a:ℚ)=x at ha; rwa [ha])
  have H : ∀ t : ZMod 3, t^3-t-2≠0 := by decide
  exact H a (by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) e)⟩
private noncomputable def basis : Basis (Fin 3) ℚ K :=
  (powerBasis' mon).basis.reindex (finCongr deg)
private instance citcInst2 : FiniteDimensional ℚ K := Module.Finite.of_basis basis
private lemma bp (i : Fin 3) : basis i=b^(i:ℕ) := by
  rw [basis,Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl
private noncomputable abbrev vec (a c d : ℚ) : K := (a:K)+(c:K)*b+(d:K)*b^2
private lemma coords (a c d : ℚ) (i : Fin 3) : basis.repr (vec a c d) i = ![a,c,d] i := by
  have E : vec a c d = ∑ j : Fin 3, ![a,c,d] j • basis j := by
    simp [Fin.sum_univ_three,bp,Algebra.smul_def,vec]
  rw [E]; fin_cases i <;> simp [Fin.sum_univ_three]
private lemma exhaust (x : K) : vec (basis.repr x 0) (basis.repr x 1) (basis.repr x 2)=x := by
  apply basis.repr.injective; ext i; rw [coords]; fin_cases i <;> rfl
private lemma eqVec {a c d A C D : ℚ} (h : vec a c d = vec A C D) : a = A ∧ c = C ∧ d = D := by
  have H (i : Fin 3) := congrArg (fun x ↦ basis.repr x i) h
  simp only [coords] at H; exact ⟨H 0,H 1,H 2⟩
private lemma prodB (a c d : ℚ) : vec a c d*b=vec (2*d) (a+d) c := by
  dsimp [vec]; push_cast; linear_combination (d:K)*rootEq
private lemma prodB2 (a c d : ℚ) : vec a c d*b^2=vec (2*c) (c+2*d) (a+d) := by
  rw [sq,← mul_assoc,prodB,prodB]; rw [add_comm (2*d) c]
private lemma matrixV (a c d : ℚ) : Algebra.leftMulMatrix basis (vec a c d) =
    !![a,2*d,2*c; c,a+d,c+2*d; d,c,a+d] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,bp]; fin_cases j
  · simp only [pow_zero,mul_one,coords]; fin_cases i <;> rfl
  · change basis.repr (vec a c d*b^1) i = _; rw [pow_one,prodB,coords]; fin_cases i <;> rfl
  · change basis.repr (vec a c d*b^2) i = _; rw [prodB2,coords]; fin_cases i <;> rfl
private lemma traceV (a c d : ℚ) : Algebra.trace ℚ K (vec a c d) = 3*a+2*d := by
  rw [Algebra.trace_eq_matrix_trace basis,matrixV,Matrix.trace,Fin.sum_univ_three]; simp; ring
private lemma traceV2 (a c d : ℚ) : Algebra.trace ℚ K ((vec a c d)^2) =
    3*a^2+12*c*d+2*c^2+4*a*d+2*d^2 := by
  rw [Algebra.trace_eq_matrix_trace basis,map_pow,matrixV,sq,Matrix.trace,Fin.sum_univ_three]
  simp; ring
private def detV {R : Type*} [CommRing R] (a c d : R) : R :=
  a*((a+d)^2-c*(c+2*d))-2*d*(c*(a+d)-d*(c+2*d))+2*c*(c^2-d*(a+d))
private lemma normV (a c d : ℚ) : Algebra.norm ℚ (vec a c d) = detV a c d := by
  rw [Algebra.norm_eq_matrix_det basis,matrixV,Matrix.det_fin_three]; simp [detV]; ring
private def lattice (x : K) : Prop := ∃ a c d : ℤ, x=vec a c d
private lemma intV (a c d : ℤ) : IsIntegral ℤ (vec a c d) := by
  dsimp [vec]; push_cast
  exact ((isIntegral_intCast a).add ((isIntegral_intCast c).mul integralB)).add
    ((isIntegral_intCast d).mul (integralB.pow 2))
private lemma intTrace {x : K} (hx : IsIntegral ℤ x) : ∃ t : ℤ, (t:ℚ)=Algebra.trace ℚ K x :=
  IsIntegrallyClosedIn.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
private lemma clearDen {x : K} (hx : IsIntegral ℤ x) : lattice (104*x) := by
  obtain ⟨a,c,d,rfl⟩ : ∃ a c d : ℚ, x=vec a c d := ⟨_,_,_,(exhaust x).symm⟩
  obtain ⟨t,h⟩ := intTrace hx; obtain ⟨u,j⟩ := intTrace (hx.mul integralB)
  obtain ⟨v,k⟩ := intTrace (hx.mul (integralB.pow 2))
  rw [traceV] at h; rw [prodB,traceV] at j; rw [prodB2,traceV] at k
  refine ⟨32*t-12*u+4*v,-12*t-2*u+18*v,4*t+18*u-6*v,?_⟩
  have e : (104:K)*vec a c d=vec (104*a) (104*c) (104*d) := by dsimp [vec]; push_cast; ring
  rw [e]; congr 1 <;> push_cast <;> linarith

private def test (p : ℕ) := ∀ i j k : Fin p,
  let a : ℤ := i.val; let c : ℤ := j.val; let d : ℤ := k.val
  (p:ℤ) ∣ 3*a+2*d → (p:ℤ)^2 ∣ 3*a^2+12*c*d+2*c^2+4*a*d+2*d^2 →
    (p:ℤ)^3 ∣ detV a c d → a=0 ∧ c=0 ∧ d=0
private lemma cert (p : ℕ) (hp : p = 2 ∨ p = 13) : test p := by
  rcases hp with rfl|rfl <;> unfold test <;> decide +kernel

private lemma residues {p : ℕ} (hp : p = 2 ∨ p = 13) {i j k : ℤ}
    (hi : i ∈ Set.Ico 0 (p : ℤ)) (hj : j ∈ Set.Ico 0 (p : ℤ)) (hk : k ∈ Set.Ico 0 (p : ℤ))
    (hv : IsIntegral ℤ (vec ((i : ℚ) / p) ((j : ℚ) / p) ((k : ℚ) / p))) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  let z := vec ((i:ℚ)/p) ((j:ℚ)/p) ((k:ℚ)/p)
  obtain ⟨u,hu⟩ := intTrace hv; obtain ⟨v,hv'⟩ := intTrace (hv.pow 2)
  obtain ⟨w,hw⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hv)
  change (w:ℚ) = Algebra.norm ℚ z at hw
  rw [traceV] at hu; rw [traceV2] at hv'; dsimp only [z] at hw; rw [normV,detV] at hw
  have pn : (p:ℚ) ≠ 0 := by rcases hp with rfl|rfl <;> norm_num
  field_simp [pn] at hu hv' hw
  let a : Fin p := ⟨i.toNat,by have := hi.2; omega⟩
  let c : Fin p := ⟨j.toNat,by have := hj.2; omega⟩
  let d : Fin p := ⟨k.toNat,by have := hk.2; omega⟩
  have C := cert p hp a c d
  dsimp only [a,c,d] at C
  rw [Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1,Int.toNat_of_nonneg hk.1] at C
  apply C
  · refine ⟨u,?_⟩; exact_mod_cast (show 3*(i:ℚ)+2*k=p*(u:ℚ) by linear_combination -hu)
  · refine ⟨v,?_⟩
    exact_mod_cast (show 3*(i:ℚ)^2+12*j*k+2*j^2+4*i*k+2*k^2=(p:ℚ)^2*v by
      linear_combination -hv')
  · refine ⟨w,?_⟩
    have E : detV (i:ℚ) j k=(p:ℚ)^3*w := by dsimp [detV]; linear_combination -hw
    dsimp [detV] at E ⊢; exact_mod_cast E

private lemma saturate {p : ℕ} (hp : p = 2 ∨ p = 13) (x : K) (hx : IsIntegral ℤ x)
    (hy : lattice ((p : K) * x)) : lattice x := by
  obtain ⟨i,j,k,H⟩ := hy
  let t : ℤ := p; have pos : 0<t := by rcases hp with rfl|rfl <;> decide
  let y := vec ((i/t:ℤ):ℚ) ((j/t:ℤ):ℚ) ((k/t:ℤ):ℚ)
  have hn : (p:K)≠0 := by exact_mod_cast (show p≠0 by omega)
  have e (i : ℤ) : (i:K)=(p:K)*(i/t:ℤ)+(i%t:ℤ) := by exact_mod_cast (Int.mul_ediv_add_emod i t).symm
  have lift : x-y=vec (((i%t:ℤ):ℚ)/p) (((j%t:ℤ):ℚ)/p) (((k%t:ℤ):ℚ)/p) := by
    apply (mul_left_cancel₀ hn); dsimp [vec,y] at H ⊢; push_cast at H ⊢
    field_simp [hn]; linear_combination H + e i + b*e j + b^2*e k
  have rv (q : ℤ) : q%t ∈ Set.Ico 0 (p : ℤ) := ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  obtain ⟨r,s,u⟩ := residues hp (rv i) (rv j) (rv k) (lift ▸ hx.sub (intV ..))
  refine ⟨i/t,j/t,k/t,?_⟩; change x=y
  exact sub_eq_zero.mp (by simpa [r,s,u,vec] using lift : x-y=0)

private lemma integers {x : K} : IsIntegral ℤ x ↔ lattice x := by
  refine ⟨fun hx ↦ ?_,fun ⟨i,j,k,h⟩ ↦ h ▸ intV i j k⟩
  have H : ∀ n : ℕ, IsIntegral ℤ ((n:K)*x) := fun n ↦ (isIntegral_natCast n).mul hx
  have h8 : lattice ((8:K)*x) := saturate (p := 13) (Or.inr rfl) _ (H 8) (by
    convert clearDen hx using 1; ring)
  have h4 : lattice ((4:K)*x) := saturate (p := 2) (Or.inl rfl) _ (H 4) (by
    convert h8 using 1; ring)
  have h2 : lattice ((2:K)*x) := saturate (p := 2) (Or.inl rfl) _ (H 2) (by
    convert h4 using 1; ring)
  exact saturate (Or.inl rfl) x hx h2

private noncomputable abbrev α : K := 13*b+5
private lemma primitive : Algebra.adjoin ℚ ({α} : Set K)=⊤ := by
  have T : Algebra.adjoin ℚ ({b} : Set K)=⊤ := AdjoinRoot.adjoinRoot_eq_top
  apply top_unique; rw [← T,Algebra.adjoin_le_iff]
  apply Set.singleton_subset_iff.mpr
  have h : α ∈ Algebra.adjoin ℚ ({α} : Set K) := Algebra.subset_adjoin rfl
  have e : (1/13:ℚ) • (α-5)=b := by
    rw [Algebra.smul_def,map_div₀,map_one,map_ofNat]; dsimp only [α]; ring_nf
  change b ∈ Algebra.adjoin ℚ ({α} : Set K); rw [← e]
  exact (Algebra.adjoin ℚ ({α} : Set K)).smul_mem ((Algebra.adjoin ℚ {α}).sub_mem h
    ((Algebra.adjoin ℚ {α}).natCast_mem 5)) _
private noncomputable abbrev poly (R : Type*) [CommRing R] : R[X] := X^3-15*X^2-94*X-3674
private lemma annih {R : Type*} [CommRing R] [Algebra R K] : aeval α (poly R)=0 := by
  simp only [poly,map_sub,map_pow,map_mul,map_ofNat,aeval_X,α]; linear_combination (2197:K)*rootEq
private lemma degreeA : minpoly ℚ α = poly ℚ := by
  have m : (poly ℚ).Monic := by dsimp [poly]; monicity!
  apply (minpoly.eq_of_irreducible_of_monic _ annih m).symm
  apply irreducible_of_degree_le_three_of_not_isRoot (by
    rw [show (poly ℚ).natDegree=3 by dsimp [poly]; compute_degree!]; decide)
  intro x h
  have e : x^3-15*x^2-94*x-3674=0 := by simpa [IsRoot,poly] using h
  have hi : IsIntegral ℤ x := ⟨poly ℤ,by dsimp [poly]; monicity!,by simpa [poly] using e⟩
  obtain ⟨t,ht⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hi
  have eq : t^3-15*t^2-94*t-3674=0 := by exact_mod_cast (show (t:ℚ)^3-15*t^2-94*t-3674=0 by
    change (t:ℚ)=x at ht; rwa [ht])
  have T : ∀ z : ZMod 3, z^3-15*z^2-94*z-3674≠0 := by decide
  exact T t (by exact_mod_cast congrArg (Int.castRingHom (ZMod 3)) eq)

private noncomputable abbrev L := (Algebra.adjoin ℤ ({α} : Set K)).toSubmodule.toAddSubgroup
private noncomputable abbrev O := (integralClosure ℤ K).toSubmodule.toAddSubgroup
private lemma inClosure (v : Fin 3 → K) (x : K) :
    x ∈ AddSubgroup.closure (Set.range v) ↔ ∃ c : Fin 3 → ℤ, ∑ i, c i • v i=x := by
  rw [← Submodule.span_int_eq_addSubgroupClosure]; exact Submodule.mem_span_range_iff_exists_fun ℤ
private lemma basisSum (t : Fin 3 → ℤ) : ∑ i, t i • basis i=vec (t 0) (t 1) (t 2) := by
  simp [Fin.sum_univ_three,bp,vec,zsmul_eq_mul]
private lemma maxClosure : O = AddSubgroup.closure (Set.range basis) := by
  ext x; change IsIntegral ℤ x ↔ _; rw [integers,inClosure]
  constructor
  · rintro ⟨i,j,k,rfl⟩; exact ⟨![i,j,k],basisSum _⟩
  · rintro ⟨t,rfl⟩; exact ⟨_,_,_,basisSum t⟩

private noncomputable def scaleUnit (i : Fin 3) : ℚˣ := Units.mk0 ((13:ℚ)^(i:ℕ)) (by positivity)
private noncomputable def scaled := basis.unitsSMul scaleUnit
private lemma sp (i : Fin 3) : scaled i=(13:K)^(i:ℕ)*b^(i:ℕ) := by
  rw [scaled,Basis.unitsSMul_apply,Units.smul_def,bp,Algebra.smul_def]; simp [scaleUnit]
private lemma powSpan : L=AddSubgroup.closure (Set.range (fun i : Fin 3 ↦ α^(i:ℕ))) := by
  classical
  have H := Submodule.span_range_natDegree_eq_adjoin (x := α) (f := poly ℤ)
    (by dsimp [poly]; monicity!) annih
  change (Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup=_
  rw [← H,Submodule.span_int_eq_addSubgroupClosure]; congr 1
  ext x; simp only [Finset.mem_coe,Finset.mem_image,Finset.mem_range,Set.mem_range]
  rw [show (poly ℤ).natDegree=3 by dsimp [poly]; compute_degree!]
  exact ⟨fun ⟨k,h,e⟩ ↦ ⟨⟨k,h⟩,e⟩,fun ⟨i,e⟩ ↦ ⟨i.val,i.isLt,e⟩⟩
private lemma powerClosure : L = AddSubgroup.closure (Set.range scaled) := by
  rw [powSpan]; ext x; rw [inClosure,inClosure]; constructor
  · rintro ⟨v,rfl⟩; refine ⟨![v 0+5*v 1+25*v 2,v 1+10*v 2,v 2],?_⟩
    simp [Fin.sum_univ_three,sp,α,zsmul_eq_mul]; ring
  · rintro ⟨v,rfl⟩; refine ⟨![v 0-5*v 1+25*v 2,v 1-10*v 2,v 2],?_⟩
    simp [Fin.sum_univ_three,sp,α,zsmul_eq_mul]; ring
private lemma index : L.relIndex O=2197 := by
  have sub : L ≤ O := adjoin_le_integralClosure
    (show IsIntegral ℤ α from ⟨poly ℤ,by dsimp [poly]; monicity!,annih⟩)
  have eq := AddSubgroup.relIndex_eq_abs_det L O sub scaled basis powerClosure maxClosure
  have mat : basis.toMatrix scaled=!![(1:ℚ),0,0;0,13,0;0,0,169] := by
    ext i j; rw [Basis.toMatrix_apply,scaled,Basis.unitsSMul_apply,Units.smul_def,
      map_smul,Basis.repr_self]
    fin_cases i <;> fin_cases j <;> norm_num [scaleUnit,Finsupp.single_apply]
  rw [Basis.det_apply,mat,Matrix.det_fin_three] at eq; norm_num at eq; exact_mod_cast eq

private noncomputable abbrev w : Fin 3 → K := ![(25*α^2+10*α+1)/169,(5*α^2+α)/13,α^2]
private lemma wb (t : Fin 3 → ℤ) : ∑ i, t i • w i =
    vec (4*(t 0)+10*(t 1)+25*(t 2):ℤ) (20*(t 0)+51*(t 1)+130*(t 2):ℤ)
      (25*(t 0)+65*(t 1)+169*(t 2):ℤ) := by
  simp [Fin.sum_univ_three,w,α,vec,zsmul_eq_mul]; ring
private lemma basisMax (x : K) : IsIntegral ℤ x ↔ ∃! t : Fin 3 → ℤ, ∑ i, t i • w i=x := by
  rw [integers]; constructor
  · rintro ⟨i,j,k,rfl⟩
    let v : Fin 3 → ℤ := ![169*i-65*j+25*k,-130*i+51*j-20*k,25*i-10*j+4*k]
    refine ⟨v,?_,?_⟩
    · change (∑ l, v l • w l)=vec i j k
      rw [wb]; congr 1 <;> simp [v] <;> ring
    · intro t ht; rw [wb] at ht
      obtain ⟨A,B,C⟩ := eqVec ht
      have aa : 4*t 0+10*t 1+25*t 2=i := by exact_mod_cast A
      have bb : 20*t 0+51*t 1+130*t 2=j := by exact_mod_cast B
      have cc : 25*t 0+65*t 1+169*t 2=k := by exact_mod_cast C
      funext l; fin_cases l <;> simp [v] <;> omega
  · rintro ⟨v,h,_⟩; rw [← h,wb]; exact ⟨_,_,_,rfl⟩

end CubicIndexAux

open CubicIndexAux AdjoinRoot Polynomial Matrix in
/-- **An integral basis for the cubic power order of index 2197.**
Write $K=\mathbb Q[b]$ with $b^3=b+2$ and put $a=13b+5$, so $K=\mathbb Q[a]$.
The minimal polynomial of $a$ is $X^3-15X^2-94X-3674$. The index of $\mathbb Z[a]$ in
its full ring of integers is $2197$. The elements $(1+10a+25a^2)/169$, $(a+5a^2)/13$ and $a^2$ form
an integral basis:
an element is integral exactly when it has a unique integer coordinate vector in them.

Source: William Stein, *Algebraic Number Theory, a Computational Approach*, Example 2.3.18,
pp. 31–32, <https://wstein.org/books/ant/ant.pdf>. The basis and index appear in Stein's
exact computation; the change of generator and saturation proof are derived here. -/
public theorem cubic_index_thirteen_cubed :
    let f := (X ^ 3 - X - 2 : ℚ[X]); let K := AdjoinRoot f
    ∃ h : Irreducible f,
    letI : Fact (Irreducible f) := ⟨h⟩
    let a : K := 13 * root f + 5
    let w : Fin 3 → K := ![(25*a^2+10*a+1)/169,(5*a^2+a)/13,a^2]
    Algebra.adjoin ℚ ({a} : Set K) = ⊤ ∧
      minpoly ℚ a = X ^ 3 - 15 * X ^ 2 - 94 * X - 3674 ∧
      (Algebra.adjoin ℤ ({a} : Set K)).toSubmodule.toAddSubgroup.relIndex
        (integralClosure ℤ K).toSubmodule.toAddSubgroup = 2197 ∧
      ∀ x : K, IsIntegral ℤ x ↔ ∃! t : Fin 3 → ℤ, ∑ i, t i • w i = x := by
  exact ⟨(Fact.out : Irreducible CubicIndexAux.f),primitive,degreeA,index,basisMax⟩

end MathlibExt.NumberTheory
