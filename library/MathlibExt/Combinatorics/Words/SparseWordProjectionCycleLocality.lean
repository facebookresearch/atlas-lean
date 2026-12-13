/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Local obstructions to interleaving sparse letter projections -/

@[expose] public section
namespace ProjectionHole
open Finset

/-- **A projected precedence deck is realizable when one word order fits its named occurrences.**
On a finite set of occurrences, a natural rank is assigned injectively and
must increase on every reported precedence whose two ends belong to the
set. Ranks need not be consecutive; only their order is significant.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered occurrences. The sparse-deck realization test is local. Defined here. -/
def fits {O : Type*} (R : O → O → Prop) (S : Finset O) :=
  ∃ t : O → ℕ,Set.InjOn t S ∧ ∀ i ∈ S,∀ j ∈ S,R i j → t i < t j

private def loop {O : Type*} (R : O → O → Prop) (S : Finset O) (n : ℕ) :=
  0 < n ∧ ∃ v : ℕ → O,v n=v 0 ∧ ∀ i < n,v i ∈ S ∧ R (v i) (v (i+1))

private theorem rising {O : Type*} {R : O → O → Prop} {S : Finset O} (f : fits R S) :
    ∀ n,¬loop R S n := by
  rintro n ⟨pos,v,close,edge⟩; obtain ⟨t,_,h⟩:=f
  have go (i) (hi : i ≤ n) : t (v 0)+i ≤ t (v i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have il : i < n := by omega
      have m : v (i+1) ∈ S := by
        by_cases e : i+1=n; · rw [e,close]; exact (edge 0 pos).1
        exact (edge _ (by omega)).1
      have k:=h _ (edge i il).1 _ m (edge i il).2; have q:=ih (by omega); omega
  have k:=go n le_rfl; rw [close] at k; omega

private theorem rank {O : Type*} (R : O → O → Prop) (S : Finset O) (no : ∀ n,¬loop R S n) :
    fits R S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases non : S.Nonempty
    · have sink : ∃ x ∈ S,∀ y ∈ S,¬R x y := by
        by_contra! bad
        let next:=fun x : S => (⟨(bad x x.2).choose,(bad x x.2).choose_spec.1⟩ : S)
        have e (x : S) : R x (next x) := (bad x x.2).choose_spec.2
        let x : S:=⟨non.choose,non.choose_spec⟩; let v:=fun n : ℕ => next^[n] x
        have ne : ¬Function.Injective v := by
          intro inj; let := Finite.of_injective v inj; exact not_finite ℕ
        obtain ⟨a,b,eq,lt⟩ : ∃ a b,a < b ∧ v a=v b := by
          obtain ⟨a,b,h,n⟩:=Function.not_injective_iff.mp ne
          rcases lt_or_gt_of_ne n with l|l; · exact ⟨a,b,l,h⟩
          exact ⟨b,a,l,h.symm⟩
        apply no (b-a); refine ⟨by omega,fun k => (v (a+k)).val,?_,?_⟩
        · simp [Nat.add_sub_of_le eq.le,lt]
        · intro i _; refine ⟨(v _).2,?_⟩
          simpa [v,←Nat.add_assoc,Function.iterate_succ_apply'] using e (v (a+i))
      obtain ⟨x,xm,stop⟩:=sink; let T:=S.erase x
      have sub : T ⊆ S := erase_subset ..
      obtain ⟨t,inj,order⟩:=ih T (erase_ssubset xm) (fun n h => no n (by
        obtain ⟨a,v,e,go⟩:=h; exact ⟨a,v,e,fun i m => ⟨sub (go i m).1,(go i m).2⟩⟩))
      let cap:=1+∑ i ∈ T,t i
      have large i (m : i ∈ T) : t i < cap := by
        have h:=single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) m; dsimp [cap]; omega
      let f:=fun i => if i=x then cap else t i; refine ⟨f,?_,?_⟩
      · intro i im j jm eq; change f i=f j at eq
        by_cases ix : i=x <;> by_cases jx : j=x
        · exact ix.trans jx.symm
        · exact ((large j (mem_erase.mpr ⟨jx,jm⟩)).ne (by simpa [f,ix,jx] using eq.symm)).elim
        · exact ((large i (mem_erase.mpr ⟨ix,im⟩)).ne (by simpa [f,ix,jx] using eq)).elim
        · exact inj (mem_erase.mpr ⟨ix,im⟩) (mem_erase.mpr ⟨jx,jm⟩) (by simpa [f,ix,jx] using eq)
      · intro i im j jm rel; have ix : i≠x := by rintro rfl; exact stop _ jm rel
        by_cases jx : j=x
        · simpa [f,ix,jx] using large i (mem_erase.mpr ⟨ix,im⟩)
        · simpa [f,ix,jx] using order i (mem_erase.mpr ⟨ix,im⟩) j (mem_erase.mpr ⟨jx,jm⟩) rel
    · rw [not_nonempty_iff_eq_empty] at non; subst S; exact ⟨fun _ => 0,by simp,by simp⟩

private theorem short {O : Type*} {R : O → O → Prop} {S : Finset O} {n : ℕ} (v : ℕ → O)
    (close : v n = v 0) (edge : ∀ i < n, v i ∈ S ∧ R (v i) (v (i + 1)))
    (least : ∀ m, m < n → ¬loop R S m) {i j : ℕ} (ij : i < j) (jn : j < n) :
    v i≠v j ∧ (R (v i) (v j) → j=i+1) ∧ (R (v j) (v i) → i=0 ∧ j+1=n) := by
  refine ⟨?_,?_,?_⟩
  · intro eq; apply least (j-i) (by omega); refine ⟨by omega,fun k => v (i+k),?_,?_⟩
    · simp [Nat.add_sub_of_le ij.le,eq]
    · intro k kn; simpa [Nat.add_assoc] using edge (i+k) (by omega)
  · intro jump; by_contra! ne; let m:=n-(j-i-1)
    let p:=fun k => if k ≤ i then v k else v (k+(j-i-1))
    apply least m (by dsimp [m]; omega); refine ⟨by dsimp [m]; omega,p,?_,?_⟩
    · dsimp [p,m]; rw [ite_eq_right (by omega)]
      rw [show n-(j-i-1)+(j-i-1)=n by omega,close]
    · intro k kn; dsimp [m] at kn; dsimp [p]; by_cases lo : k < i
      · simpa [lo.le,show k+1 ≤ i by omega] using edge k (by omega)
      · by_cases eq : k=i
        · subst k; simpa [show i+1+(j-i-1)=j by omega] using And.intro (edge i (by omega)).1 jump
        · simp only [ite_eq_right (by omega : ¬k ≤ i),ite_eq_right (by omega : ¬k+1 ≤ i)]
          simpa [show k+1+(j-i-1)=k+(j-i-1)+1 by omega] using edge (k+(j-i-1)) (by omega)
  · intro jump; by_contra! ne; let m:=j-i+1; let p:=fun k => if k < m then v (i+k) else v i
    apply least m (by dsimp [m]; omega); refine ⟨by dsimp [m]; omega,p,by simp [p,m],?_⟩
    intro k kn; dsimp [p]; rw [ite_eq_left kn]; by_cases last : k+1=m
    · have eq : i+k=j := by dsimp [m] at last; omega
      simpa [last,eq] using And.intro (edge j jn).1 jump
    · have h : k+1 < m := by omega
      simp only [ite_eq_left h]; simpa [Nat.add_assoc] using edge (i+k) (by dsimp [m] at kn; omega)

/-- **A hole is a cyclic order of distinct letters with exactly its consecutive pairs observed.**
The list of $n$ named letters has no repetition. Two distinct listed names
have a supplied comparison precisely when they are cyclic neighbors, with
the last and first also neighbors. The register describes the induced graph
on the listed names, not the entire alphabet.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The induced observation hole is local. Defined here. -/
def hole {A : Type*} (G : A → A → Prop) (n : ℕ) := ∃ f : Fin n → A, Function.Injective f ∧
  ∀ i j : Fin n,i < j → (G (f i) (f j) ↔ j.val=i.val+1 ∨ i.val=0 ∧ j.val+1=n)

private theorem arith (N L J : ℕ) (hn : 3 < N) (sj : J = L + 1) (jn : J < N) :
    let X := if J+1 < N then J+1 else 0
    ¬(X=L+1 ∨ L=0 ∧ X+1=N ∨ L=X+1 ∨ X=0 ∧ L+1=N) := by
  by_cases h : J+1 < N
  · simp only [ite_eq_left h]; omega
  · simp only [ite_eq_right h]; omega

/-- **Global inconsistency invisible on small restrictions forces a long letter cycle.**
On a finite occurrence roster, every occurrence has a letter. Two distinct
occurrences have at least one reported direction exactly when their letters
coincide or are joined in the symmetric observation graph; otherwise they
are not compared. Suppose every restriction
to at most $k$ letters has a common word order, with $k≥3$. A global failure
then forces an induced cycle of more than $k$ distinct letters in the
observation graph. In particular chordless cycles bound how large a local
realizability test is needed, independently of letter multiplicities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies letter projections. The sparse-deck obstruction is local. Proved here. -/
theorem witness {O A : Type*} [DecidableEq A] (S : Finset O) (name : O → A) (G : A → A → Prop)
    (R : O → O → Prop) (sym : ∀ a b, G a b → G b a)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((R x y ∨ R y x) ↔ name x = name y ∨ G (name x) (name y)))
    (k : ℕ) (three : 3 ≤ k)
    (localFit : ∀ L : Finset A, L.card ≤ k → fits R (S.filter (fun x => name x ∈ L)))
    (no : ¬fits R S) : ∃ n,k < n ∧ hole G n := by
  classical
  have bad : ∃ n,loop R S n := by by_contra! h; exact no (rank R S h)
  let n:=Nat.find bad; obtain ⟨pn,v,close,edge⟩:=Nat.find_spec bad
  have least m (hm : m < n) := Nat.find_min bad hm
  let L:=(range n).image (fun i => name (v i))
  have big : k < n := by
    by_contra! le; have small : L.card ≤ k := (card_image_le.trans (by simpa using le))
    apply rising (localFit L small) n; exact ⟨pn,v,close,fun i hi =>
      ⟨mem_filter.mpr ⟨(edge i hi).1,mem_image_of_mem _ (mem_range.mpr hi)⟩,(edge i hi).2⟩⟩
  have member (i : Fin n) := (edge i.val i.isLt).1
  let label:=fun i : Fin n => name (v i.val)
  let adj:=fun i j : Fin n => j.val=i.val+1 ∨ i.val=0 ∧ j.val+1=n ∨
    i.val=j.val+1 ∨ j.val=0 ∧ i.val+1=n
  have graph (i j : Fin n) (ne : i≠j) : (label i=label j ∨ G (label i) (label j)) ↔ adj i j := by
    wlog ij : i < j generalizing i j
    · have ji:=this j i (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt ij) (Ne.symm ne))
      have swap : (label i=label j ∨ G (label i) (label j)) ↔
          (label j=label i ∨ G (label j) (label i)) := by grind
      rw [swap,ji]; dsimp [adj]; omega
    have h:=short v close edge least (show i.val < j.val from ij) j.isLt
    change (name (v i.val)=name (v j.val) ∨ G (name (v i.val)) (name (v j.val))) ↔ _
    rw [←pair _ (member i) _ (member j) h.1]
    constructor
    · rintro (e|e); · exact Or.inl (h.2.1 e)
      exact Or.inr (Or.inl (h.2.2 e))
    · intro a; dsimp [adj] at a; rcases a with e|⟨a,b⟩|e|⟨a,b⟩
      · exact Or.inl (e ▸ (edge i i.isLt).2)
      · right; have h:=(edge j j.isLt).2; rw [b,close,←a] at h; exact h
      · omega
      · omega
  have inj : Function.Injective label := by
    intro i j eq; by_contra ne; have near:=(graph i j ne).mp (Or.inl eq)
    have contra (i j : Fin n) (succ : j.val=i.val+1) (e : label i=label j) : False := by
      let x : Fin n:=⟨if j.val+1 < n then j.val+1 else 0,by split_ifs <;> omega⟩
      have jx : adj j x := by dsimp [adj,x]; split_ifs <;> omega
      have ix : ¬adj i x := by
        exact arith n i.val j.val (lt_of_le_of_lt three big) succ j.isLt
      have nJ : j≠x := by
        intro h; have z:=congrArg Fin.val h; dsimp [x] at z; split_ifs at z <;> omega
      have nI : i≠x := by
        intro h; have z:=congrArg Fin.val h; dsimp [x] at z; split_ifs at z <;> omega
      have z:=(graph j x nJ).mpr jx; rw [←e] at z; exact ix ((graph i x nI).mp z)
    have wrap (i j : Fin n) (o : i.val=0) (last : j.val+1=n) (e : label i=label j) : False := by
      let x : Fin n:=⟨1,by omega⟩; have ix : adj i x := Or.inl (by dsimp [x]; omega)
      have nI : i≠x := by intro h; have z:=congrArg Fin.val h; dsimp [x] at z; omega
      have nJ : j≠x := by intro h; have z:=congrArg Fin.val h; dsimp [x] at z; omega
      have z:=(graph i x nI).mpr ix; rw [e] at z; have h:=(graph j x nJ).mp z
      dsimp [adj,x] at h; omega
    rcases near with v|⟨o,l⟩|v|⟨o,l⟩
    · exact contra i j v eq
    · exact wrap i j o l eq
    · exact contra j i v eq.symm
    · exact wrap j i o l eq.symm
  refine ⟨n,big,label,inj,fun i j ij => ?_⟩
  have e:=graph i j ij.ne; have noeq : label i≠label j := fun h => ij.ne (inj h)
  simp only [noeq,false_or] at e; rw [e]; dsimp [adj]; change i.val < j.val at ij; omega

/-- **Every long induced observation cycle has an actual locally realizable counterdeck.**
Suppose a symmetric letter graph contains a chordless cycle on $n>k≥3$
distinct names. Fix any positive common multiplicity $m+1$ on those names;
other letters need not occur. There is a precedence deck on these named
occurrences comparing exactly the equal-letter and observed letter pairs,
with one direction per comparison. Every restriction to at most $k$ letters
extends to a word, but the entire deck does not. Thus the local obstruction
persists with genuine repeated-letter interleavings, not only tournaments
on singleton letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered occurrences. The sparse-deck sharpness construction is local. Proved here. -/
theorem sharp {A : Type*} [DecidableEq A] (G : A → A → Prop) (sym : ∀ a b, G a b → G b a)
    (n k m : ℕ) (big : k < n) (three : 3 ≤ k) (cycle : hole G n) :
    ∃ f : Fin n → A,Function.Injective f ∧ ∃ R : (Fin n × Fin (m+1)) → (Fin n × Fin (m+1)) → Prop,
      (∀ x y,x≠y → ((R x y ∨ R y x) ↔ x.1=y.1 ∨ G (f x.1) (f y.1))) ∧
      (∀ x y,R x y → ¬R y x) ∧
      (∀ L : Finset A,L.card ≤ k → fits R (univ.filter (fun x => f x.1 ∈ L))) ∧ ¬fits R univ := by
  classical
  obtain ⟨f,inj,edges⟩:=cycle
  let arrow:=fun a b : Fin n => b.val=a.val+1 ∨ a.val+1=n ∧ b.val=0
  let R:=fun x y : Fin n × Fin (m+1) => (x.1=y.1 ∧ x.2 < y.2) ∨ arrow x.1 y.1
  refine ⟨f,inj,R,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ ne; dsimp [R,arrow]; by_cases eq : a=c
    · subst c; have bd : b≠d := by rintro rfl; exact ne rfl
      rcases lt_or_gt_of_ne bd with h|h <;> simp [h]
    · rcases lt_or_gt_of_ne eq with ac|ca
      · rw [edges a c ac]; change a.val < c.val at ac
        simp only [eq,Ne.symm eq,false_and,false_or]; omega
      · have sw : G (f a) (f c) ↔ G (f c) (f a) := ⟨sym _ _,sym _ _⟩
        rw [sw,edges c a ca]; change c.val < a.val at ca
        simp only [eq,Ne.symm eq,false_and,false_or]; omega
  · rintro ⟨a,b⟩ ⟨c,d⟩ h rev; dsimp [R,arrow] at h rev; rcases h with ⟨e,bd⟩|h|⟨h,z⟩ <;>
      rcases rev with ⟨e',db⟩|g|⟨g,w⟩ <;> subst_vars <;> omega
  · intro L small; have missing : ∃ i,f i ∉ L := by
      by_contra! all
      have sub : univ.image f ⊆ L := by intro y hy; obtain ⟨x,_,rfl⟩:=mem_image.mp hy; exact all x
      have size:=card_le_card sub
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at size
      omega
    obtain ⟨z,absent⟩:=missing
    let pos:=fun i : Fin n => if z.val < i.val then i.val-(z.val+1) else (n-(z.val+1))+i.val
    have strict (a b : Fin n) (az : a≠z) (bz : b≠z) (h : arrow a b) : pos a < pos b := by
      have x : a.val≠z.val := fun e => az (Fin.ext e)
      have y : b.val≠z.val := fun e => bz (Fin.ext e)
      dsimp [pos,arrow] at *; split_ifs <;> omega
    have pi (a b : Fin n) (e : pos a=pos b) : a=b := by
      apply Fin.ext; dsimp [pos] at e; split_ifs at e <;> omega
    let t:=fun x : Fin n × Fin (m+1) => pos x.1*(m+1)+x.2.val
    have sep (a b : Fin n) (x y : Fin (m+1)) (lt : pos a < pos b) : t (a,x) < t (b,y) := by
      have h:=Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt lt)
      dsimp [t]; rw [Nat.succ_mul] at h; omega
    refine ⟨t,?_,?_⟩
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ e; rcases lt_trichotomy (pos a) (pos c) with lt|eq|gt
      · exact ((sep a c b d lt).ne e).elim
      · have h:=pi a c eq; subst c
        have bd : b.val=d.val := by change pos a*(m+1)+b.val=pos a*(m+1)+d.val at e; omega
        rw [Fin.ext bd]
      · exact ((sep c a d b gt).ne e.symm).elim
    · rintro ⟨a,b⟩ am ⟨c,d⟩ cm rel; rcases rel with ⟨eq,h⟩|step
      · change a=c at eq; subst c; change b.val<d.val at h; exact Nat.add_lt_add_left h _
      · exact sep a c b d (strict a c (by rintro rfl; exact absent (mem_filter.mp am).2)
          (by rintro rfl; exact absent (mem_filter.mp cm).2) step)
  · rintro ⟨t,_,ord⟩; let o : Fin n:=⟨0,by omega⟩
    have inc (x : Fin n) : t (o,0)+x.val ≤ t (x,0) := by
      obtain ⟨j,jl⟩:=x; induction j with
      | zero => simp [o]
      | succ j ih =>
        let a : Fin n:=⟨j,by omega⟩; let b : Fin n:=⟨j+1,jl⟩
        have step : R (a,0) (b,0) := Or.inr (Or.inl rfl)
        have h:=ord _ (mem_univ _) _ (mem_univ _) step; have low:=ih a.isLt; dsimp [a,b] at *; omega
    let last : Fin n:=⟨n-1,by omega⟩
    have edge : R (last,0) (o,0) := Or.inr (Or.inr ⟨by dsimp [last]; omega,rfl⟩)
    have h:=ord _ (mem_univ _) _ (mem_univ _) edge; have q:=inc last; omega

end ProjectionHole
