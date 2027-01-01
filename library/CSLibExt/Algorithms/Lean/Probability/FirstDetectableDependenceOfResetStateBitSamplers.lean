/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Fair-bit readouts after unconditional hidden-state reset -/

@[expose] public section
namespace ResetDependence
open Finset Matrix

/-- **A reset row and a signed difference give the two scaled bit kernels.**
All hidden states use the same rational reset row. For each state pair add the specified
signed difference for a true readout and subtract it for a false one. For a physical machine
the reset row is a probability vector and both resulting kernels are nonnegative. They are
twice the joint bit-and-next-state probabilities: their average is exactly the reset row.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random computation.
The scaled reset model is local. Defined here. -/
def kernel {S : Type*} (p : S → ℚ) (d : Matrix S S ℚ) (bit : Bool) : Matrix S S ℚ :=
  fun i j => p j + (if bit then 1 else -1) * d i j

/-- **A word's likelihood ratio compares the output with independent fair bits.**
On a finite hidden configuration space start in the reset row. Multiply the scaled bit
kernels for the successive letters and sum over terminal states. Assume nonnegative joint
probabilities and a normalized reset row. Conditional on the entire past and current state $i$,
the next bit $b$ and state $j$ have joint probability $K_b(i,j)/2$. The result is then the
actual word probability times two to the word length. The rational expression also makes sense
without sign restrictions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies output bits. The
likelihood readout is local. Defined here. -/
def ratio {S : Type*} [Fintype S] [DecidableEq S] (p : S → ℚ) (d : Matrix S S ℚ)
    (w : List Bool) := p ⬝ᵥ ((w.map (kernel p d)).prod *ᵥ fun _ => 1)

variable {S : Type*} [Fintype S] [DecidableEq S]
private def vpow (d : Matrix S S ℚ) (n : ℕ) : S → ℚ := (d^n) *ᵥ fun _ => 1
private def mom (p : S → ℚ) (d : Matrix S S ℚ) (n : ℕ) := p ⬝ᵥ vpow d n
private def aux (p : S → ℚ) (d : Matrix S S ℚ) (w : List Bool) (j : ℕ) :=
  p ⬝ᵥ ((w.map (kernel p d)).prod *ᵥ vpow d j)
private def sign (b : Bool) : ℚ := if b then 1 else -1
private theorem vstep (d : Matrix S S ℚ) (j : ℕ) : d *ᵥ vpow d j = vpow d (j+1) := by
  simp only [vpow,mulVec_mulVec,pow_succ']
private theorem vzero (d : Matrix S S ℚ) : vpow d 0 = fun _ => 1 := by simp [vpow]
private theorem move (p : S → ℚ) (d : Matrix S S ℚ) (b : Bool) (j : ℕ) :
    kernel p d b *ᵥ vpow d j = mom p d j • vpow d 0 + sign b • vpow d (j+1) := by
  rw [vzero,←vstep]; ext i
  change (∑ k,(p k+sign b*d i k)*vpow d j k) = (∑ k,p k*vpow d j k)*1+sign b*(∑ k,d i k*vpow d j k)
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum,mul_one]
private theorem recur (p : S → ℚ) (d : Matrix S S ℚ) (w : List Bool) (b : Bool) (j : ℕ) :
    aux p d (w++[b]) j = mom p d j * aux p d w 0 + sign b * aux p d w (j+1) := by
  simp only [aux,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,←mulVec_mulVec,move,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,
    smul_eq_mul]
private theorem auxZero (p : S → ℚ) (d : Matrix S S ℚ) (w : List Bool) :
    aux p d w 0 = ratio p d w := by simp only [aux,ratio,vzero]
private theorem mzero (p : S → ℚ) (d : Matrix S S ℚ) (total : ∑ i, p i = 1) : mom p d 0 = 1 := by
  simpa only [mom,vzero,dotProduct,mul_one] using total
private theorem tail (p : S → ℚ) (d : Matrix S S ℚ) (w : List Bool) (j : ℕ)
    (vanish : ∀ i, j ≤ i → i < j + w.length → mom p d i = 0) :
    aux p d w j = (w.map sign).prod * mom p d (j+w.length) := by
  induction w using List.reverseRecOn generalizing j with
  | nil => simp [aux,mom]
  | append_singleton w b ih =>
    rw [recur,vanish j le_rfl (by simp),zero_mul,zero_add,
      ih (j+1) (fun i a c => vanish i (by omega) (by simp; omega))]
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,List.length_append,List.length_cons,List.length_nil]
    rw [show j+1+w.length=j+(w.length+(0+1)) by omega]; ring
private theorem fair (p : S → ℚ) (d : Matrix S S ℚ) (total : ∑ i, p i = 1) (w : List Bool)
    (z : ∀ i, 0 < i → i ≤ w.length → mom p d i = 0) : aux p d w 0 = 1 := by
  induction w using List.reverseRecOn with
  | nil => simpa only [aux,mom,List.map_nil,List.prod_nil,one_mulVec] using mzero p d total
  | append_singleton w b ih =>
    rw [recur,mzero p d total,ih (fun i a c => z i a (by simp; omega)),
      tail p d w 1 (fun i a c => z i (by omega) (by simp; omega)),z _ (by omega) (by simp; omega)]
    ring
private theorem first (p : S → ℚ) (d : Matrix S S ℚ) (total : ∑ i, p i = 1) (n : ℕ)
    (z : ∀ i, 0 < i → i ≤ n → mom p d i = 0) :
    ratio p d (List.replicate (n+1) true) = 1 + mom p d (n+1) := by
  rw [List.replicate_succ',←auxZero,recur,mzero p d total,
    fair p d total _ (by simpa only [List.length_replicate] using z),
    tail p d _ 1 (fun i lo hi => z i (by omega) (by
      simp only [List.length_replicate] at hi; omega))]
  simp [sign,Nat.add_comm]
private theorem recurrence (p : S → ℚ) (d : Matrix S S ℚ) (shift : ℕ) :
    (∑ i∈range (Fintype.card S+1), d.charpoly.coeff i * mom p d (i+shift)) = 0 := by
  have ch:=d.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range,d.charpoly_natDegree_eq_dim] at ch
  have e:=congrArg (fun M : Matrix S S ℚ => p ⬝ᵥ (M *ᵥ vpow d shift)) ch
  simp only [sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul,zero_mulVec,
    dotProduct_zero] at e
  simpa only [mom,vpow,mulVec_mulVec,←pow_add] using e

/-- **Testing all-true prefixes through the state count decides fairness of every word.**
On a finite hidden-state space let the rational reset row sum to one, start in that row,
and use the scaled kernels with the specified signed difference. If the all-true word has
its fair likelihood at each positive length up to the number of states, then every finite
bit word has its fair likelihood. No nonnegativity hypothesis is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies random bit outputs.
The finite reset-state test is local. Proved here. -/
theorem cutoff (p : S → ℚ) (d : Matrix S S ℚ) (total : ∑ i, p i = 1)
    (test : ∀ k, 0 < k → k ≤ Fintype.card S → ratio p d (List.replicate k true) = 1) :
    ∀ w, ratio p d w = 1 := by
  have small (k : ℕ) (pos : 0<k) (bound : k≤Fintype.card S) : mom p d k=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      have h:=test _ pos bound
      rw [first p d total n (fun i a b => ih i (by omega) a (by omega))] at h
      linarith
  have all (k : ℕ) (pos : 0<k) : mom p d k=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases bound:k≤Fintype.card S; · exact small _ pos bound
      let s:=k-Fintype.card S; have eq : Fintype.card S+s=k := by dsimp [s]; omega
      have mpos : 0<s := by dsimp [s]; omega
      have v:=recurrence p d s; rw [sum_range_succ] at v
      have leading : d.charpoly.coeff (Fintype.card S)=1 := by
        rw [←d.charpoly_natDegree_eq_dim]; exact d.charpoly_monic.coeff_natDegree
      rw [sum_eq_zero (fun i hi => by rw [ih (i+s) (by have b:=mem_range.mp hi; omega) (by omega),
        mul_zero]),leading,eq,one_mul,zero_add] at v; exact v
  intro w; rw [←auxZero]; exact fair p d total w (fun i a _ => all i a)


private def wave (n k : ℕ) (i : Fin n) : ℤ :=
  if k%n=0 then 1 else (if i.val=k%n then (n:ℤ) else 0)-1
private def stepRow {n : ℕ} (i j : Fin n) := wave n (j.val+1) i + wave n 1 i
private def raw {n : ℕ} [NeZero n] (i j : Fin n) : ℤ :=
  if j=0 then (n:ℤ)*wave n 1 i-∑ t∈univ.erase 0,stepRow i t else stepRow i j
private theorem rows {n : ℕ} [NeZero n] (i : Fin n) : (∑ j,raw i j)=(n:ℤ)*wave n 1 i := by
  rw [←add_sum_erase univ (raw i) (mem_univ 0)]; change raw i 0+_=_
  have eq : ∀ j∈univ.erase (0:Fin n), raw i j = stepRow i j := fun j m =>
    ite_eq_right (mem_erase.mp m).1
  rw [sum_congr rfl eq]; simp [raw]
private theorem jump {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (∑ j, raw i j * wave n k j) = (n:ℤ)*wave n (k+1) i := by
  let t : Fin n := ⟨k%n,Nat.mod_lt _ (NeZero.pos _)⟩
  have move : wave n (k+1) i=wave n (t.val+1) i := by
    unfold wave; rw [show (t.val+1)%n=(k+1)%n by exact Nat.mod_add_mod ..]
  rw [move]; by_cases hit : k%n=0
  · simp only [wave,hit,↓reduceIte,mul_one]; rw [rows]; change _=(n:ℤ)*_
    have tz : t.val=0 := hit; rw [tz]; rfl
  · have v (j : Fin n) : wave n k j=(if j=t then (n:ℤ) else 0)-1 := by
      simp only [wave,hit,↓reduceIte,Fin.ext_iff]; rfl
    simp_rw [v,mul_sub,mul_ite,mul_zero,mul_one]; rw [sum_sub_distrib,rows]; simp only [sum_ite_eq',
      mem_univ,ite_true]; have nz : t≠0 := fun eq => hit (congrArg Fin.val eq)
    simp only [raw,ite_eq_right nz,stepRow]; ring
private theorem sumWave {n : ℕ} [NeZero n] (k : ℕ) :
    (∑ i,wave n k i) = if k%n=0 then (n:ℤ) else 0 := by
  by_cases hit : k%n=0
  · simp [wave,hit]
  · let t : Fin n := ⟨k%n,Nat.mod_lt _ (NeZero.pos _)⟩
    have v (i : Fin n) : wave n k i=(if i=t then (n:ℤ) else 0)-1 := by
      simp only [wave,hit,↓reduceIte,Fin.ext_iff]; rfl
    simp [v,sum_sub_distrib,hit]
private theorem label {Y : Type*} [Fintype Y] [DecidableEq Y] (c : Y → ℕ) (q : ℕ)
    (eq : (∑ y, c y) = q) : ∃ f : Fin q → Y, ∀ y, (univ.filter (fun i => f i=y)).card=c y := by
  classical
  let e : Fin q ≃ Σ y, Fin (c y) := Fintype.equivOfCardEq (by
    simpa [Fintype.card_sigma] using eq.symm)
  refine ⟨fun i => (e i).1,?_⟩; intro y
  rw [card_filter,e.sum_comp (fun b => if b.1=y then (1:ℕ) else 0),Fintype.sum_sigma]
  have inner (x : Y) : (∑ _j : Fin (c x), if x=y then (1:ℕ) else 0) =
      if x=y then c y else 0 := by by_cases h:x=y <;> simp [h]
  simp_rw [inner]; simp

/-- **A strictly positive fair-ticket machine can first differ from independent fair bits
at the state count.**
For a natural number $h$ take $n=2^h$ hidden states and the uniform reset row (each entry
$1/n$). Then for some natural number $q$ there are a signed difference matrix and, for each
state, a map from $2^q$ tickets to pairs of an output bit and a next state, with the following
properties. Each call independently draws a fresh uniform ticket ($q$ fair bits), independent
also of the initial state. The ticket fixes both the output bit and the next state. Every
(state, bit, next state) cell gets at least
one ticket. Each entry $K_b(i,j)$ of the scaled kernels $K_b$ built from the uniform reset row
and the difference matrix is twice the cell's share of the $2^q$ tickets:
$2\cdot\#\mathrm{cell}(i,b,j)=2^q\cdot K_b(i,j)$. Every word shorter than $n$ has likelihood
ratio $1$, and the all-true word of length $n$ has likelihood ratio greater than $1$.
For $h \ge 1$ this witnesses dependence; for $h=0$ it witnesses bias only.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic computation, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite random tapes.
The sharp positive reset construction is local. Proved here. -/
theorem delayed (h : ℕ) :
    let n := 2^h
    let p : Fin n → ℚ := fun _ => (n:ℚ)⁻¹
    ∃ (q : ℕ) (out : Fin n → Fin (2^q) → Bool × Fin n) (d : Matrix (Fin n) (Fin n) ℚ),
      (∀ i b j, 0 < (univ.filter (fun t => out i t=(b,j))).card) ∧
      (∀ i b j, 2*((univ.filter (fun t => out i t=(b,j))).card:ℚ) = (2:ℚ)^q*kernel p d b i j) ∧
      (∀ w : List Bool, w.length<n → ratio p d w=1) ∧ 1 < ratio p d (List.replicate n true) := by
  classical
  intro n p
  have pos : 0<n := by dsimp [n]; positivity
  let _ : NeZero n := ⟨Nat.ne_of_gt pos⟩
  let L := univ.sup (fun z : Fin n × Fin n => (raw z.1 z.2).natAbs)
  let A : ℕ := 2^L
  have aPos : 0<A := by dsimp [A]; positivity
  have limit (i j : Fin n) : (raw i j).natAbs < A :=
    (le_sup (f:=fun z : Fin n × Fin n => (raw z.1 z.2).natAbs) (mem_univ (i,j))).trans_lt
      Nat.lt_two_pow_self
  let d : Matrix (Fin n) (Fin n) ℚ := fun i j => (raw i j:ℚ)/((n:ℚ)*A)
  have total : ∑ i,p i = 1 := by simp [p,Nat.ne_of_gt pos]
  have next (k : ℕ) : d *ᵥ (fun i => (wave n k i:ℚ)) =
      (A:ℚ)⁻¹ • (fun i => (wave n (k+1) i:ℚ)) := by
    ext i; change (∑ j, (raw i j:ℚ)/((n:ℚ)*A)*(wave n k j:ℚ)) = _
    simp_rw [div_mul_eq_mul_div]; rw [←sum_div]; have z := jump k i
    have z' : (∑ j, (raw i j:ℚ)*(wave n k j:ℚ))=(n:ℚ)*(wave n (k+1) i:ℚ) := by exact_mod_cast z
    rw [z']; change _=(A:ℚ)⁻¹*(wave n (k+1) i:ℚ); field_simp
  have cycle (k : ℕ) : vpow d k = ((A:ℚ)⁻¹)^k • (fun i => (wave n k i:ℚ)) := by
    induction k with
    | zero => simp [vzero,wave]
    | succ k ih => rw [←vstep,ih,mulVec_smul,next,smul_smul,pow_succ]
  have moment (k : ℕ) : mom p d k = if k%n=0 then ((A:ℚ)⁻¹)^k else 0 := by
    rw [mom,cycle,dotProduct_smul]; change _ * (∑ i,(n:ℚ)⁻¹*(wave n k i:ℚ)) = _
    rw [←mul_sum]; have z := sumWave (n:=n) k
    by_cases hit : k%n=0 <;> simp only [hit,↓reduceIte] at z ⊢
    · have z' : (∑ i,(wave n k i:ℚ))=n := by exact_mod_cast z
      simp [z',Nat.ne_of_gt pos]
    · have z' : (∑ i,(wave n k i:ℚ))=0 := by exact_mod_cast z
      simp [z']
  let cnt := fun i (y : Bool × Fin n) => ((A:ℤ)+(if y.1 then raw i y.2 else -raw i y.2)).toNat
  have positiveCell (i : Fin n) (b : Bool) (j : Fin n) :
      0 < (A:ℤ)+(if b then raw i j else -raw i j) := by
    have z : (raw i j).natAbs < A := limit i j
    have z' : |raw i j| < (A:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast z
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> obtain ⟨l,r⟩ := abs_lt.mp z' <;> omega
  have countZ i b j : (cnt i (b,j):ℤ)=(A:ℤ)+(if b then raw i j else -raw i j) :=
    Int.toNat_of_nonneg (positiveCell ..).le
  let q := 1+h+L
  have size : 2^q=2*n*A := by simp [q,n,A,pow_add,mul_assoc]
  have enough i : (∑ y,cnt i y)=2^q := by
    rw [size,Fintype.sum_prod_type,Fintype.sum_bool]; apply Int.ofNat_inj.mp
    push_cast; simp_rw [countZ]; simp only [Bool.false_eq_true,↓reduceIte,←sum_add_distrib]
    simp_rw [show ∀ j, (A:ℤ)+raw i j+((A:ℤ)+ -raw i j)=2*A by intro j; ring]; simp; ring
  choose out physical using fun i => label (cnt i) _ (enough i)
  refine ⟨q,out,d,?_,?_,?_,?_⟩
  · intro i b j; rw [physical]; have z:=countZ i b j; have u:=positiveCell i b j; omega
  · intro i b j; rw [physical]; have z := countZ i b j
    have s : (2:ℚ)^q=2*(n:ℚ)*A := by exact_mod_cast size
    rw [s]; dsimp [kernel,d,p]; cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at z ⊢
    all_goals field_simp; norm_cast at *
  · intro w lt; rw [←auxZero]; apply fair p d total; intro k kp kl
    rw [moment,Nat.mod_eq_of_lt (by omega),ite_eq_right (Nat.ne_of_gt kp)]
  · let m := n-1
    have eq : m+1=n := by dsimp [m]; omega
    have u := first p d total m (fun k lo hi => by
      rw [moment,Nat.mod_eq_of_lt (by omega),ite_eq_right (Nat.ne_of_gt lo)])
    rw [eq,moment,Nat.mod_self,ite_eq_left rfl] at u
    rw [u]; have t : 0 < ((A:ℚ)⁻¹)^n := by positivity
    linarith

end ResetDependence
