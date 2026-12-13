/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace OrderNineRings
open AddMonoidAlgebra
open scoped Pointwise
noncomputable section
public abbrev k := ZMod 27
public abbrev A (G : Type*) [AddCommGroup G] := AddMonoidAlgebra k G
section
variable {G : Type*} [AddCommGroup G] [Fintype G]
private abbrev elem (g : G) : A G := AddMonoidAlgebra.of' k G g
public def val (v : G → k) : A G := ∑ g, single g (v g)
private lemma cv (v : G → k) (g : G) : (val v).coeff g = v g := by
  classical
  simp [val,Finsupp.single_apply]
omit [Fintype G] in
private lemma extC {v w : A G} (h : ∀ g, v.coeff g = w.coeff g) : v=w := AddMonoidAlgebra.ext
    (Finsupp.ext h)
private lemma vinj : Function.Injective (val (G:=G)) := by
  intro v w h; funext g; simpa only [cv] using congrArg (fun x:A G => x.coeff g) h
private def delta [DecidableEq G] : G → k := fun g => if g=0 then 1 else 0
private lemma init [DecidableEq G] : val (delta (G:=G))=1 := by
  apply extC; intro g; simp [cv,delta,AddMonoidAlgebra.one_def,Finsupp.single_apply,eq_comm]
private def step (r : G) (v : G → k) (g : G) := v (g - r) - v g
private lemma shift (r : G) (v : G → k) : val (step r v) = (elem r - 1) * val v := by
  classical
  apply extC; intro g; rw [sub_mul,one_mul,cv]
  simp [step,elem,AddMonoidAlgebra.coeff_single_mul_apply,cv,sub_eq_add_neg,add_comm]
private lemma sc (c : k) (v : G → k) : val (fun g => c * v g) = (algebraMap k (A G) c) * val v := by
  rw [←Algebra.smul_def]; apply extC; intro g; rw [cv,AddMonoidAlgebra.coeff_smul_apply,cv]; rfl
public def N (G : Type*) [AddCommGroup G] [Fintype G] : A G := val (fun _ => 1)
public def topTerm (G : Type*) [AddCommGroup G] [Fintype G] : A G := val (fun _ => 9)
private lemma topEq : topTerm G=9*N G := by
  simpa [N,topTerm,map_ofNat] using sc (G:=G) 9 (fun _ => 1)
private lemma nonzero : topTerm G≠0 := by
  intro h; have eq:=congrArg (fun t:A G => t.coeff 0) h; change (val _).coeff 0=0 at eq
  rw [cv] at eq; exact (by decide : (9:k)≠0) eq
private lemma members (x : A G) : x∈Ideal.span {topTerm G} ↔ x=0 ∨ x=topTerm G ∨ x=2*topTerm G := by
  classical
  constructor
  · rw [Ideal.mem_span_singleton]; rintro ⟨z,rfl⟩; rw [mul_comm]
    let c:k:=z.coeff.sum (fun _ r => r)
    have same : z*topTerm G=val (fun _ => c*9) := by
      apply extC; intro g; rw [AddMonoidAlgebra.coeff_mul_apply_left,cv]
      simp only [topTerm,cv,c,Finsupp.sum,Finset.sum_mul]
    rw [same]; rcases (by decide +kernel : ∀ c:k,c*9=0 ∨ c*9=9 ∨ c*9=18) c with e|e|e
    · left; rw [e]; apply extC; intro g; rw [cv]; rfl
    · right; left; rw [e]; rfl
    · right; right; rw [e]
      simpa [topTerm,map_ofNat,show (2:k)*9=18 by decide] using sc (G:=G) 2 (fun _ => 9)
  · rintro (rfl|rfl|rfl)
    · exact Ideal.zero_mem _
    · exact Ideal.mem_span_singleton_self _
    · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
private def mons {R : Type*} [CommRing R] (r x y : R) (n : ℕ) : Set R := {v | ∃ i j k:ℕ,i+j+k=n ∧
    v=r^i*x^j*y^k}
private lemma powerSpan {R : Type*} [CommRing R] (r x y : R) (n : ℕ) :
    (Ideal.span {r,x,y}:Ideal R)^n=Ideal.span (mons r x y n) := by
  induction n with
  | zero =>
    have z : mons r x y 0=({1}:Set R) := by
      ext v; constructor
      · rintro ⟨i,j,k,e,rfl⟩
        obtain rfl : i=0:=by omega
        obtain rfl : j=0:=by omega
        obtain rfl : k=0:=by omega
        simp
      · rintro rfl; exact ⟨0,0,0,rfl,by simp⟩
    simp [z]
  | succ n ih =>
    rw [pow_succ,ih,Ideal.span_mul_span]; congr 1; ext v; constructor
    · rintro ⟨a,⟨i,j,k,e,rfl⟩,b,h,rfl⟩; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨i+1,j,k,by omega,by rw [pow_succ]; ring⟩
      · exact ⟨i,j+1,k,by omega,by rw [pow_succ]; ring⟩
      · exact ⟨i,j,k+1,by omega,by rw [pow_succ]; ring⟩
    · rintro ⟨i,j,k,e,rfl⟩; cases i with
      | succ i => exact ⟨_,⟨i,j,k,by omega,rfl⟩,r,by simp,by rw [pow_succ]; ring⟩
      | zero => cases j with
        | succ j => exact ⟨_,⟨0,j,k,by omega,rfl⟩,x,by simp,by rw [pow_succ]; ring⟩
        | zero => obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
                  exact ⟨_,⟨0,0,k,by omega,rfl⟩,y,by simp,by rw [pow_succ]; ring⟩
private lemma monMem {R : Type*} [CommRing R] (r x y : R) (i j k : ℕ) :
    r^i*x^j*y^k∈(Ideal.span {r,x,y}:Ideal R)^(i+j+k) := by
      rw [powerSpan]; exact Ideal.subset_span ⟨i,j,k,rfl,rfl⟩
private lemma radical {R : Type*} [CommRing R] (J : Ideal R) (nz : J ≠ ⊤) (n : ℕ) (nil : J ^ n = ⊥)
    (res : ∀ z:R,∃ m:ℕ,Ideal.Quotient.mk J z=m) (three : (3:R)∈J) : Ring.jacobson R=J := by
  have max : J.IsMaximal := by
    apply Ideal.isMaximal_iff.mpr; refine ⟨fun h => nz ((Ideal.eq_top_iff_one J).mpr h),?_⟩
    intro I z le nh hz; obtain ⟨m,hm⟩:=res z
    have p : (3:R ⧸ J)=0 := by
      simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr three)
    have rem : (m:R ⧸ J)=(m%3:ℕ) := by
      calc
        _ = ((m%3+3*(m/3):ℕ):R ⧸ J) := by rw [Nat.mod_add_div]
        _ = _ := by push_cast; rw [p]; ring
    have mm : z-(m%3:ℕ)∈J := Ideal.Quotient.eq.mp (by simpa only [map_natCast] using hm.trans rem)
    have mi := I.sub_mem hz (le mm); rw [sub_sub_cancel] at mi
    rcases (show m%3=0 ∨ m%3=1 ∨ m%3=2 by omega) with e|e|e
    · exact False.elim (nh (by simpa [e] using mm))
    · simpa [e] using mi
    · have tm : (2:R)∈I := by simpa [e] using mi
      have o:=I.sub_mem (le three) tm; norm_num at o; exact o
  rw [Ring.jacobson_eq_sInf_isMaximal]; apply le_antisymm (sInf_le max)
  apply le_sInf; intro I hi a ha; apply hi.isPrime.mem_of_pow_mem (n:=n)
  have e:=Ideal.pow_mem_pow ha n; rw [nil,Ideal.mem_bot] at e; rw [e]; exact I.zero_mem
end
namespace Cyclic
public abbrev G := ZMod 9
public abbrev R := A G
public def X : R := elem (1:G)-1
public def Y : R := elem (0:G)-1
public def J : Ideal R := Ideal.span {3,X,Y}
private def tab : Fin 22→Fin 9→k := ![
  ![1,0,0,0,0,0,0,0,0],
  ![26,1,0,0,0,0,0,0,0],
  ![1,25,1,0,0,0,0,0,0],
  ![26,3,24,1,0,0,0,0,0],
  ![1,23,6,23,1,0,0,0,0],
  ![26,5,17,10,22,1,0,0,0],
  ![1,21,15,7,15,21,1,0,0],
  ![26,7,6,8,19,21,20,1,0],
  ![1,19,1,25,16,25,1,19,1],
  ![0,9,18,3,9,18,24,9,18],
  ![18,18,18,15,21,18,21,15,18],
  ![0,0,0,3,21,3,24,6,24],
  ![24,0,0,24,9,18,6,18,9],
  ![12,24,0,3,15,18,12,15,9],
  ![24,15,24,24,15,24,6,24,6],
  ![9,9,18,0,9,18,18,9,18],
  ![9,0,18,18,18,18,0,9,18],
  ![9,9,9,0,0,0,18,18,18],
  ![9,0,0,9,0,0,9,0,0],
  ![18,9,0,18,9,0,18,9,0],
  ![9,9,9,9,9,9,9,9,9],
  ![0,0,0,0,0,0,0,0,0]]
private def coeffs (b c : ℕ) (t : G) : k :=
  if c=0 then tab (Fin.ofNat 22 b) (Fin.ofNat 9 t.val) else 0
private lemma tabEval (b c : ℕ) (hb : b ≤ 21) (hc : c ≤ 21) : val (coeffs b c) = X ^ b * Y ^ c := by
  have stepX (i j:ℕ) (hi:i<21) (hj:j≤21) : coeffs (i+1) j=step (1:G) (coeffs i j) :=
    (by decide +kernel : ∀ (i:Fin 21) (j:Fin 22) (t:G),coeffs (i.val+1) j.val t=step (1:G)
      (coeffs i.val j.val) t) ⟨i,hi⟩ ⟨j,by omega⟩ |> fun h => funext h
  have stepY (j:ℕ) (hj:j<21) : coeffs 0 (j+1)=step (0:G) (coeffs 0 j) := funext
    ((by decide +kernel : ∀ (j:Fin 21) (t:G),coeffs 0 (j.val+1) t=step (0:G) (coeffs 0 j.val)
      t) ⟨j,hj⟩)
  induction b with
  | zero => rw [pow_zero,one_mul]; induction c with
            | zero => rw [show coeffs 0 0=delta from funext (by decide +kernel : ∀ t:G,
              coeffs 0 0 t=delta t),init,pow_zero]
            | succ j ih => rw [stepY j (by omega),shift,ih (by omega),pow_succ']; rfl
  | succ i ih => rw [stepX i c (by omega) hc,shift,ih (by omega),pow_succ',mul_assoc]; rfl
public abbrev survives (a b c : ℕ) := a=0 ∧ b=20 ∧ c=0
private lemma products (a b c : ℕ) (hn : a + b + c = 20 ∨ a + b + c = 21) :
    (3:R) ^ a * X ^ b * Y ^ c = if survives a b c
    then topTerm G else 0 := by
  have eq:=tabEval b c (by omega) (by omega); rw [mul_assoc,←eq]
  have sca : (3:R)^a=algebraMap k R (3^a) := by rw [map_pow,map_ofNat]
  rw [sca,←sc]; apply extC; intro t; rw [cv]
  have numeric : ∀ a b c:Fin 22,a.val+b.val+c.val=20 ∨ a.val+b.val+c.val=21 → ∀ t:G,
      (3:k)^a.val*coeffs b.val c.val t=if survives a.val b.val c.val then 9 else 0 := by
        decide +kernel
  have q:=numeric ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hn t
  change (3:k)^a*coeffs b c t=(if survives a b c then (9:k) else 0) at q
  split <;> rename_i h
  · rw [ite_eq_left h] at q; exact q.trans (cv (fun _ => 9) t).symm
  · rw [ite_eq_right h] at q; exact q
private lemma last : J^20=Ideal.span {topTerm G} := by
  apply le_antisymm
  · rw [J,powerSpan]; apply Ideal.span_le.mpr; rintro z ⟨a,b,c,e,rfl⟩
    rw [products _ _ _ (Or.inl e)]; split <;> simp
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [J,powerSpan]; apply Ideal.subset_span; refine ⟨0,20,0,rfl,?_⟩
    exact ((products 0 20 0 (Or.inl rfl)).trans (ite_eq_left (by decide : survives 0 20 0))).symm
private lemma stop : J^21=⊥ := by
  apply le_antisymm _ bot_le; rw [J,powerSpan]; apply Ideal.span_le.mpr; rintro z ⟨a,b,c,e,rfl⟩
  rw [products _ _ _ (Or.inr e),ite_eq_right (by unfold survives; omega)]; exact Ideal.zero_mem _
private lemma nontriv : J≠⊤ := by
  intro e; have h:=stop; rw [e,←Ideal.one_eq_top,one_pow,Ideal.one_eq_top] at h
  have z : topTerm G∈(⊥:Ideal R) := h ▸ (by trivial : topTerm G∈(⊤:Ideal R)); exact nonzero z
private lemma allReduce (z : R) : ∃ m:ℕ, Ideal.Quotient.mk J z = m := by
  let q:=Ideal.Quotient.mk J
  have hx : q (elem (1:G))=1 := by
    apply eq_of_sub_eq_zero; rw [←map_one q,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp [X])
  have hy : q (elem (0:G))=1 := by
    apply eq_of_sub_eq_zero; rw [←map_one q,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp [Y])
  have pw (v:G) (n:ℕ) : elem v^n=elem (n • v) := by
    induction n with
    | zero => simp [elem,AddMonoidAlgebra.one_def]
    | succ n ih => rw [pow_succ,ih,succ_nsmul]; simp [elem,AddMonoidAlgebra.single_mul_single]
  have mon (v:G) : q (elem v)=1 := by
    have e : (v.val) • (1:G)+(0:ℕ) • (0:G)=v := by revert v; decide +kernel
    have w : elem v=elem (1:G)^v.val*elem (0:G)^0 := by
      rw [pw,pw]; simp only [elem, AddMonoidAlgebra.of'_apply,
        AddMonoidAlgebra.single_mul_single, one_mul, e]
    rw [w,map_mul,map_pow,map_pow,hx,hy]; simp
  induction z using AddMonoidAlgebra.induction_on with
  | of g => exact ⟨1,by simpa [AddMonoidAlgebra.of_apply,elem] using mon g⟩
  | add a b ha hb =>
    obtain ⟨i,hi⟩:=ha; obtain ⟨j,hj⟩:=hb
    exact ⟨i+j,by rw [map_add,hi,hj,Nat.cast_add]⟩
  | smul r z hz =>
    obtain ⟨i,hi⟩:=hz; refine ⟨r.val*i,?_⟩
    rw [Algebra.smul_def,map_mul,hi,Nat.cast_mul]; congr 1; calc
      _ = q (algebraMap k R (r.val:k)) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [map_natCast,map_natCast]
private lemma rad : Ring.jacobson R=J := radical J nontriv 21 stop allReduce
    (Ideal.subset_span (by simp))
end Cyclic
namespace Plane
public abbrev G := ZMod 3×ZMod 3
public abbrev R := A G
public def X : R := elem ((1,0):G)-1
public def Y : R := elem ((0,1):G)-1
public def J : Ideal R := Ideal.span {3,X,Y}
private def tab : Fin 10→Fin 3→k := ![
  ![1,0,0],
  ![26,1,0],
  ![1,25,1],
  ![0,3,24],
  ![24,24,6],
  ![9,0,18],
  ![9,9,9],
  ![0,0,0],
  ![0,0,0],
  ![0,0,0]]
private def coeffs (b c : ℕ) (t : G) : k := tab (Fin.ofNat 10 b) (Fin.ofNat 3 t.1.val)*tab
    (Fin.ofNat 10 c) (Fin.ofNat 3 t.2.val)
private lemma tabEval (b c : ℕ) (hb : b ≤ 9) (hc : c ≤ 9) : val (coeffs b c) = X ^ b * Y ^ c := by
  have stepX (i j:ℕ) (hi:i<9) (hj:j≤9) : coeffs (i+1) j=step ((1,0):G) (coeffs i j) :=
    (by decide +kernel : ∀ (i:Fin 9) (j:Fin 10) (t:G),coeffs (i.val+1) j.val t=step ((1,0):G)
      (coeffs i.val j.val) t) ⟨i,hi⟩ ⟨j,by omega⟩ |> fun h => funext h
  have stepY (j:ℕ) (hj:j<9) : coeffs 0 (j+1)=step ((0,1):G) (coeffs 0 j) := funext
    ((by decide +kernel : ∀ (j:Fin 9) (t:G),coeffs 0 (j.val+1) t=step ((0,1):G)
      (coeffs 0 j.val) t) ⟨j,hj⟩)
  induction b with
  | zero => rw [pow_zero,one_mul]; induction c with
            | zero => rw [show coeffs 0 0=delta from funext (by decide +kernel : ∀ t:G,
              coeffs 0 0 t=delta t),init,pow_zero]
            | succ j ih => rw [stepY j (by omega),shift,ih (by omega),pow_succ']; rfl
  | succ i ih => rw [stepX i c (by omega) hc,shift,ih (by omega),pow_succ',mul_assoc]; rfl
public abbrev survives (a b c : ℕ) := a=0 ∧ ((b=2 ∧ c=6) ∨ (b=4 ∧ c=4) ∨ (b=6 ∧ c=2))
private lemma products (a b c : ℕ) (hn : a + b + c = 8 ∨ a + b + c = 9) :
    (3:R) ^ a * X ^ b * Y ^ c = if survives a b c
    then topTerm G else 0 := by
  have eq:=tabEval b c (by omega) (by omega); rw [mul_assoc,←eq]
  have sca : (3:R)^a=algebraMap k R (3^a) := by rw [map_pow,map_ofNat]
  rw [sca,←sc]; apply extC; intro t; rw [cv]
  have numeric : ∀ a b c:Fin 10,a.val+b.val+c.val=8 ∨ a.val+b.val+c.val=9 → ∀ t:G,
      (3:k)^a.val*coeffs b.val c.val t=if survives a.val b.val c.val then 9 else 0 := by
        decide +kernel
  have q:=numeric ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hn t
  change (3:k)^a*coeffs b c t=(if survives a b c then (9:k) else 0) at q
  split <;> rename_i h
  · rw [ite_eq_left h] at q; exact q.trans (cv (fun _ => 9) t).symm
  · rw [ite_eq_right h] at q; exact q
private lemma last : J^8=Ideal.span {topTerm G} := by
  apply le_antisymm
  · rw [J,powerSpan]; apply Ideal.span_le.mpr; rintro z ⟨a,b,c,e,rfl⟩
    rw [products _ _ _ (Or.inl e)]; split <;> simp
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have m:=monMem (3:R) X Y 0 2 6
    change (3:R)^0*X^2*Y^6∈J^8 at m
    rw [products 0 2 6 (Or.inl rfl),ite_eq_left (by decide)] at m; exact m
private lemma stop : J^9=⊥ := by
  apply le_antisymm _ bot_le; rw [J,powerSpan]; apply Ideal.span_le.mpr; rintro z ⟨a,b,c,e,rfl⟩
  rw [products _ _ _ (Or.inr e),ite_eq_right (by unfold survives; omega)]; exact Ideal.zero_mem _
private lemma nontriv : J≠⊤ := by
  intro e; have h:=stop; rw [e,←Ideal.one_eq_top,one_pow,Ideal.one_eq_top] at h
  have z : topTerm G∈(⊥:Ideal R) := h ▸ (by trivial : topTerm G∈(⊤:Ideal R)); exact nonzero z
private lemma allReduce (z : R) : ∃ m:ℕ, Ideal.Quotient.mk J z = m := by
  let q:=Ideal.Quotient.mk J
  have hx : q (elem ((1,0):G))=1 := by
    apply eq_of_sub_eq_zero; rw [←map_one q,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp [X])
  have hy : q (elem ((0,1):G))=1 := by
    apply eq_of_sub_eq_zero; rw [←map_one q,←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp [Y])
  have pw (v:G) (n:ℕ) : elem v^n=elem (n • v) := by
    induction n with
    | zero => simp [elem,AddMonoidAlgebra.one_def]
    | succ n ih => rw [pow_succ,ih,succ_nsmul]; simp [elem,AddMonoidAlgebra.single_mul_single]
  have mon (v:G) : q (elem v)=1 := by
    have e : (v.1.val) • ((1,0):G)+(v.2.val:ℕ) • ((0,1):G)=v := by revert v; decide +kernel
    have w : elem v=elem ((1,0):G)^v.1.val*elem ((0,1):G)^v.2.val := by
      rw [pw,pw]; simp only [elem, AddMonoidAlgebra.of'_apply,
        AddMonoidAlgebra.single_mul_single, one_mul, e]
    rw [w,map_mul,map_pow,map_pow,hx,hy]; simp
  induction z using AddMonoidAlgebra.induction_on with
  | of g => exact ⟨1,by simpa [AddMonoidAlgebra.of_apply,elem] using mon g⟩
  | add a b ha hb =>
    obtain ⟨i,hi⟩:=ha; obtain ⟨j,hj⟩:=hb
    exact ⟨i+j,by rw [map_add,hi,hj,Nat.cast_add]⟩
  | smul r z hz =>
    obtain ⟨i,hi⟩:=hz; refine ⟨r.val*i,?_⟩
    rw [Algebra.smul_def,map_mul,hi,Nat.cast_mul]; congr 1; calc
      _ = q (algebraMap k R (r.val:k)) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by rw [map_natCast,map_natCast]
private lemma rad : Ring.jacobson R=J := radical J nontriv 9 stop allReduce
    (Ideal.subset_span (by simp))
end Plane
end
end OrderNineRings
open OrderNineRings

/-- **The last nonzero radical powers of two group rings modulo twenty-seven.**
Over ℤ/27 let R be the group ring of the cyclic group of order nine with generator g,
and S the group ring of two cyclic groups of order three with generators h,k. Put T=g−1,
X=h−1, Y=k−1. The radicals J=(3,T) and K=(3,X,Y) have distinct nilpotence indices:
J²¹=0 but J²⁰≠0, whereas K⁹=0 but K⁸≠0. In both rings the last nonzero ideal has just
three elements, 0, 9N and 18N, where N is the sum of all nine group elements.
In R, T²⁰=9N and every other degree-twenty product of the generators vanishes. In S,
X²Y⁶=X⁴Y⁴=X⁶Y²=9N and all other degree-eight products of the generators vanish.

Source: Ralph Greenberg, *Introduction to Iwasawa Theory for Elliptic Curves*,
[posed as exercises in 3.1 and 3.12(c), pp. 41–43](https://sites.math.washington.edu/~greenber/Park.ps#page=45). -/
public theorem the_last_nonzero_radical_powers_of_two_group_rings_modulo_twenty_seven :
    Ring.jacobson Cyclic.R=Cyclic.J ∧ Ring.jacobson Plane.R=Plane.J ∧
    Cyclic.J^21=⊥ ∧ Plane.J^9=⊥ ∧ Cyclic.J^20=Ideal.span {topTerm Cyclic.G} ∧
      Plane.J^8=Ideal.span {topTerm Plane.G} ∧
    topTerm Cyclic.G≠0 ∧ topTerm Plane.G≠0 ∧ topTerm Cyclic.G=9*N Cyclic.G ∧
      topTerm Plane.G=9*N Plane.G ∧
    (∀ z:Cyclic.R, z∈Cyclic.J^20 ↔ z=0 ∨ z=topTerm Cyclic.G ∨ z=2*topTerm Cyclic.G) ∧
    (∀ z:Plane.R, z∈Plane.J^8 ↔ z=0 ∨ z=topTerm Plane.G ∨ z=2*topTerm Plane.G) ∧
    (∀ a b c:ℕ,a+b+c=20 → (3:Cyclic.R)^a*Cyclic.X^b*Cyclic.Y^c=if Cyclic.survives a b c then
      topTerm Cyclic.G else 0) ∧
    (∀ a b c:ℕ,a+b+c=8 → (3:Plane.R)^a*Plane.X^b*Plane.Y^c=if Plane.survives a b c then
      topTerm Plane.G else 0) := by
  refine ⟨Cyclic.rad,Plane.rad,Cyclic.stop,Plane.stop,Cyclic.last,Plane.last,nonzero,nonzero,
    topEq,topEq,?_,?_,fun a b c h => Cyclic.products _ _ _ (Or.inl h),fun a b c h =>
      Plane.products _ _ _ (Or.inl h)⟩
  · intro z; rw [Cyclic.last]; exact members z
  · intro z; rw [Plane.last]; exact members z
end MetaMathlibExt
