/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-! # A physical periodic word from neighboring track precedence readings -/

@[expose] public section
namespace PeriodicTracks
open Finset

/-- **A walk is a sequence of allowed readings between named tracks.**
Start at the supplied track. Each successive name must be a permitted directed neighbor
of the preceding name. The empty list requests no transition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. The local track-walk convention is local. Defined here. -/
def legal {I : Type*} (edge : I → I → Prop) (i : I) : List I → Prop
  | [] => True
  | j::w => edge i j ∧ legal edge j w

/-- **Carrying an integer along a list of tracks by the given maps.**
Given maps $f_{a b} : ℤ → ℤ$ for all ordered pairs of tracks $a, b$, a track $i$, an integer $x$
and a list $(j_1, …, j_m)$ of tracks, put $j_0 = i$. The value is
$(f_{j_{m-1} j_m} ∘ ⋯ ∘ f_{j_0 j_1})(x)$: the map of every consecutive pair is applied in order,
whether or not the pair is an edge of any graph. For the empty list the value is $x$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word order. The lifted occurrence index is local. Defined here. -/
def arrive {I : Type*} (f : I → I → ℤ → ℤ) (i : I) (x : ℤ) : List I → ℤ
  | [] => x
  | j::w => arrive f j (f i j x) w
private def dst {I : Type*} (i : I) : List I → I
  | [] => i
  | j::w => dst j w
private theorem da {I : Type*} (a : I) (u v : List I) : dst a (u++v)=dst (dst a u) v := by
  induction u generalizing a with | nil => rfl | cons b w ih => exact ih b
private theorem la {I : Type*} (e : I → I → Prop) (a : I) (u v : List I) :
    legal e a (u++v) ↔ legal e a u ∧ legal e (dst a u) v := by
  induction u generalizing a with
  | nil => simp [legal,dst]
  | cons b w ih => simp only [List.cons_append,legal,dst,ih,and_assoc]
private theorem ra {I : Type*} (f : I → I → ℤ → ℤ) (a : I) (x : ℤ) (u v : List I) :
    arrive f a x (u++v)=arrive f (dst a u) (arrive f a x u) v := by
  induction u generalizing a x with | nil => rfl | cons b w ih => exact ih b _
private theorem lastName {I : Type*} (a : I) (l : List I)
    (ne : l ≠ []) : ∃ w, l = w++[dst a l] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w b _ => exact ⟨w,by rw [da]; rfl⟩

variable {I : Type*} {e : I → I → Prop} {f : I → I → ℤ → ℤ}
private theorem monoRun (order : ∀ i j, e i j → Monotone (f i j)) {a : I} {w : List I}
    (ok : legal e a w) : Monotone (fun x => arrive f a x w) := by
  induction w generalizing a with
  | nil => exact monotone_id
  | cons b w ih => exact (ih ok.2).comp (order a b ok.1)

/-- **A simple circuit must return to a strictly later occurrence on its initial track.**
At every integer starting index, test each permitted closed walk with no repeated track
before the final return. The one-edge self circuit is included. This test mentions neither
positions on a proposed global tape nor cycles through an expanded set of occurrence phases.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite order. The simple-track circuit test is local. Defined here. -/
def advances {I : Type*} (edge : I → I → Prop) (f : I → I → ℤ → ℤ) :=
  ∀ (a : I) (w : List I), (a::w).Nodup → legal edge a (w++[a]) → ∀ x, x < arrive f a x (w++[a])
private theorem prune (order : ∀ i j, e i j → Monotone (f i j)) (loops : advances e f)
    (a : I) (x : ℤ) (w : List I) (ok : legal e a w) : ∃ v, (a::v).Nodup ∧ legal e a v ∧
      dst a v=dst a w ∧ arrive f a x v ≤ arrive f a x w := by
  classical
  induction w generalizing a x with
  | nil => exact ⟨[],by simp,True.intro,rfl,le_rfl⟩
  | cons b w ih =>
    obtain ⟨v,nd,lv,d,early⟩:=ih b (f a b x) ok.2
    have valid : legal e a (b::v) := ⟨ok.1,lv⟩
    by_cases hit : a∈b::v
    · obtain ⟨s,t,cut⟩:=List.append_of_mem hit
      have sc : b::v=(s++[a])++t := by simpa using cut
      rw [cut,List.nodup_append] at nd
      have simple : (a::s).Nodup := List.nodup_cons.mpr ⟨fun m => nd.2.2 a m a (by simp) rfl,nd.1⟩
      rw [sc,la,da] at valid; change legal e a (s++[a]) ∧ legal e a t at valid
      have step := (loops a s simple valid.1 x).le
      have le := monoRun order valid.2 step
      have short : arrive f a x t ≤ arrive f a x (b::v) := by rw [sc,ra,da]; exact le
      refine ⟨t,nd.2.1,valid.2,?_,short.trans early⟩
      change dst a t=dst b w; rw [←d]; change _=dst a (b::v); rw [sc,da,da]; rfl
    · exact ⟨b::v,List.nodup_cons.mpr ⟨hit,nd⟩,valid,d,early⟩
private theorem shiftAll (g : ℤ → ℤ) {n m : ℤ} (per : ∀ k, g (k + n) = g k + m) (k q : ℤ) :
    g (k+n*q)=g k+m*q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [mul_add,mul_one,←add_assoc,per,ih]; ring
  | pred q ih =>
    rw [mul_sub,mul_one]; have h:=per (k+n*(-(q:ℤ))-n)
    rw [sub_add_cancel,ih] at h; rw [←add_sub_assoc]; linarith
private theorem runShift {n : ℤ} (per : ∀ i j, e i j → ∀ k, f i j (k + n) = f i j k + n)
    {a : I} {w : List I} (ok : legal e a w) (k : ℤ) : arrive f a (k+n) w=arrive f a k w+n := by
  induction w generalizing a k with
  | nil => rfl
  | cons b w ih => simp only [arrive,per a b ok.1,ih ok.2]
private theorem drift {B : ℤ} (bound : ∀ i j, e i j → ∀ k, k - B ≤ f i j k)
    {a : I} {w : List I} (ok : legal e a w) (k : ℤ) : k-w.length*B ≤ arrive f a k w := by
  induction w generalizing a k with
  | nil => simp [arrive]
  | cons j w ih =>
    have l:=bound a j ok.1 k; have r:=ih ok.2 (f a j k); simp only [List.length_cons,arrive]
    push_cast; nlinarith

private theorem potentials [Fintype I] (n : ℕ) (pos : 0 < n)
    (order : ∀ i j, e i j → Monotone (f i j))
    (per : ∀ i j, e i j → ∀ k, f i j (k + n) = f i j k + n)
    (loops : advances e f) : ∃ g : I → ℤ → ℤ,
      (∀ i k,g i (k+n)=g i k+(Fintype.card I:ℤ)*n) ∧ ∀ i j, e i j → ∀ k, g i k<g j (f i j k) := by
  classical
  let C := Fintype.card I
  let Bn := univ.sup (fun t : I × I × Fin n => ((t.2.2.val:ℤ)-f t.1 t.2.1 t.2.2.val).natAbs)
  let B : ℤ := Bn
  have non : 0≤B := Int.natCast_nonneg _
  have pn : 0<(n:ℤ) := by exact_mod_cast pos
  have bound (i j) (edge : e i j) (k : ℤ) : k-B≤f i j k := by
    let r : Fin n := ⟨(k%n).toNat,by have v:=Int.emod_lt_of_pos k pn; omega⟩
    have rid : (r.val:ℤ)=k%n := Int.toNat_of_nonneg (Int.emod_nonneg _ pn.ne')
    have b := le_sup (f:=fun t : I × I × Fin n => ((t.2.2.val:ℤ)-f t.1 t.2.1 t.2.2.val).natAbs)
      (mem_univ (i,j,r))
    have bd : (r.val:ℤ)-f i j r.val≤B := Int.le_natAbs.trans (Int.ofNat_le.mpr b)
    have w:=shiftAll (f i j) (per i j edge) r.val (k/n)
    rw [rid,Int.emod_add_mul_ediv] at w; rw [rid] at bd
    have num:=Int.emod_add_mul_ediv k n; linarith
  let H := ((C:ℤ)+1)*B+1
  let z := fun (t a : I) (x : ℤ) (v : List I) => arrive f a x v + if dst a v=t then 0 else H
  have mk (t a : I) (x : ℤ) : ∃ m, (∃ v,(a::v).Nodup ∧ legal e a v ∧ z t a x v=m) ∧
      ∀ w, legal e a w → m≤z t a x w := by
    let P := fun m => ∃ v,(a::v).Nodup ∧ legal e a v ∧ z t a x v=m
    have lb : ∃ b,∀ m,P m → b≤m := by
      refine ⟨x-(C:ℤ)*B,?_⟩; rintro _ ⟨v,nd,ok,rfl⟩
      have len : (v.length:ℤ) ≤ C := by exact_mod_cast (List.nodup_cons.mp nd).2.length_le_card
      have d:=drift bound ok x; dsimp only [z,H]
      split_ifs <;> nlinarith [mul_le_mul_of_nonneg_right len non]
    obtain ⟨m,spec,all⟩:=Int.exists_least_of_bdd (P:=P) lb ⟨_,[],by simp,True.intro,rfl⟩
    refine ⟨m,spec,?_⟩; intro w ok
    obtain ⟨v,nd,lv,d,h⟩:=prune order loops a x w ok
    exact (all _ ⟨v,nd,lv,rfl⟩).trans (by dsimp only [z]; rw [d]; omega)
  choose m best least using mk
  have shifts (t a : I) (x : ℤ) : m t a (x+n)=m t a x+n := by
    have rule (v) (ok : legal e a v) : z t a (x+n) v=z t a x v+n := by
      dsimp only [z]; rw [runShift per ok]; ring
    obtain ⟨v,_,ok,h⟩:=best t a x; obtain ⟨w,_,ow,g⟩:=best t a (x+n)
    have u:=least t a (x+n) v ok; rw [rule v ok,h] at u
    have l:=least t a x w ow; rw [rule w ow] at g; omega
  have weak (t a b) (edge : e a b) (x : ℤ) : m t a x ≤ m t b (f a b x) := by
    obtain ⟨v,_,ok,h⟩:=best t b (f a b x); rw [←h]; exact least t a x (b::v) ⟨edge,ok⟩
  have strict (a b) (edge : e a b) (x : ℤ) : m a a x < m a b (f a b x) := by
    have root := least a a x [] True.intro; change m a a x ≤ x+(if a=a then 0 else H) at root
    simp only [ite_true,add_zero] at root
    obtain ⟨v,nd,ok,h⟩:=best a b (f a b x); apply root.trans_lt; rw [←h]; dsimp only [z]
    by_cases d:dst b v=a
    · rw [ite_eq_left d,add_zero]; obtain ⟨s,cut⟩:=lastName a (b::v) (by simp)
      change b::v=s++[dst b v] at cut; rw [d] at cut; rw [cut,List.nodup_append] at nd
      have clean : (a::s).Nodup := List.nodup_cons.mpr ⟨fun u => nd.2.2 a u a (by simp) rfl,nd.1⟩
      have valid : legal e a (b::v) := ⟨edge,ok⟩; rw [cut] at valid
      change x<arrive f a x (b::v); rw [cut]; exact loops a s clean valid x
    · rw [ite_eq_right d]; have l:=bound a b edge x; have r:=drift bound ok (f a b x)
      have len : (v.length:ℤ) ≤ C := by exact_mod_cast (List.nodup_cons.mp nd).2.length_le_card
      dsimp only [H]; nlinarith [mul_le_mul_of_nonneg_right len non]
  refine ⟨fun a x => ∑ t,m t a x,?_,?_⟩
  · intro a x; simp only [shifts,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  · intro a b edge x; exact sum_lt_sum (fun t _ => weak t a b edge x)
      ⟨a,mem_univ _,strict a b edge x⟩


private theorem jump {M a b r s : ℤ} (p : 0 < M) (lt : a < b) (hi : r < M) (lo : 0 ≤ s) :
    r+M*a<s+M*b := by
  have u := mul_le_mul_of_nonneg_left (show a+1≤b by omega) p.le; nlinarith
private theorem splitTime {M a b r s : ℤ} (p : 0 < M) (ra : 0 ≤ r) (rb : r < M)
    (sa : 0 ≤ s) (sb : s < M) :
    r+M*a<s+M*b ↔ a<b ∨ (a=b ∧ r<s) := by
  constructor
  · intro h; rcases lt_trichotomy a b with l|eq|g
    · exact Or.inl l
    · subst b; exact Or.inr ⟨rfl,by omega⟩
    · have opp := jump p g sb ra; omega
  · rintro (l|⟨rfl,g⟩); · exact jump p l rb sa
    omega
private theorem rankResidues {X : Type*} [Fintype X] [Nonempty X] (s : X → ℤ) :
    ∃ e : X ≃ Fin (Fintype.card X), ∀ x y, s x<s y → e x<e y := by
  classical
  let M : ℤ := Fintype.card X; have pos : 0<M := Int.ofNat_lt.mpr (Fintype.card_pos (α:=X))
  let ix := Fintype.equivFin X; let key := fun x => ((ix x).val:ℤ)+M*s x
  have order {x y} (h : s x<s y) : key x<key y :=
    jump pos h (Int.ofNat_lt.mpr (ix x).isLt) (Int.natCast_nonneg _)
  have inj : Function.Injective key := by
    intro x y eq; rcases lt_trichotomy (s x) (s y) with l|same|g
    · exact False.elim ((order l).ne eq)
    · dsimp only [key] at eq; rw [same] at eq; apply ix.injective; apply Fin.ext; omega
    · exact False.elim ((order g).ne eq.symm)
  let _ := LinearOrder.lift' key inj; let e := (Fintype.orderIsoFinOfCardEq X rfl).symm
  refine ⟨e.toEquiv,?_⟩; intro x y h; apply e.strictMono; exact order h
private theorem compress {X : Type*} [Fintype X] [Nonempty X] (s : X → ℤ) :
    let M : ℤ := Fintype.card X
    ∃ e : X ≃ Fin (Fintype.card X), ∀ x y u v, s x+M*u<s y+M*v →
      ((e x).val:ℤ)+M*(s x/M+u)<(e y).val+M*(s y/M+v) := by
  intro M; have p : 0<M := Int.ofNat_lt.mpr (Fintype.card_pos (α:=X))
  obtain ⟨e,order⟩:=rankResidues (fun x => s x%M); refine ⟨e,?_⟩; intro x y u v h
  have hx:=Int.emod_add_mul_ediv (s x) M; have hy:=Int.emod_add_mul_ediv (s y) M
  have raw : s x%M+M*(s x/M+u)<s y%M+M*(s y/M+v) := by nlinarith only [h,hx,hy]
  have split := (splitTime p (Int.emod_nonneg _ p.ne') (Int.emod_lt_of_pos _ p)
    (Int.emod_nonneg _ p.ne') (Int.emod_lt_of_pos _ p)).mp raw
  apply (splitTime p (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (e x).isLt)
    (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (e y).isLt)).mpr
  rcases split with l|⟨eq,lt⟩; · exact Or.inl l
  exact Or.inr ⟨eq,by exact_mod_cast order x y lt⟩
private theorem along (T : I → ℤ → ℤ) (step : ∀ i j, e i j → ∀ k, T i k < T j (f i j k))
    (a : I) (x : ℤ) (w : List I) (ok : legal e a w) : T a x≤T (dst a w) (arrive f a x w) := by
  induction w generalizing a x with
  | nil => exact le_rfl
  | cons j w ih => exact (step a j ok.1 x).le.trans (ih j _ ok.2)

/-- **Simple track circuits decide realizability on a single period of distinct tape slots.**
Take a finite nonempty roster of tracks, each with the same positive number of occurrences
per period. Every permitted neighboring lift is nondecreasing and commutes with a whole
occurrence period. Each track permits its own next-occurrence step. All simple circuits
advance strictly at every phase if and only if there is one integer tape clock respecting
all the strict precedences and the within-track order. Moving one period advances the clock
by exactly the total population of slots. The initial residues across all tracks and phases
are a bijection onto those slots; ties and additional periods are not needed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, strings and languages, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word indexing. The periodic gluing criterion is local. Proved here. -/
theorem glue [Fintype I] [Nonempty I] (n : ℕ) (positive : 0 < n)
    (order : ∀ i j, e i j → Monotone (f i j))
    (per : ∀ i j, e i j → ∀ k, f i j (k + n) = f i j k + n)
    (self : ∀ i, e i i) (tick : ∀ i k, f i i k = k + 1) :
    let M := Fintype.card (I × Fin n)
    advances e f ↔ ∃ (T : I → ℤ → ℤ) (rank : (I × Fin n) ≃ Fin M),
      (∀ a k, T a (k+n)=T a k+M) ∧ (∀ a (r : Fin n), T a r.val % M = (rank (a,r)).val) ∧
      (∀ a, StrictMono (T a)) ∧ ∀ i j, e i j → ∀ k,T i k<T j (f i j k) := by
  classical
  intro M; let _ : NeZero n := ⟨positive.ne'⟩
  have pn : 0<(n:ℤ) := by exact_mod_cast positive
  have pm : 0<(M:ℤ) := by dsimp [M]; exact_mod_cast Fintype.card_pos
  constructor
  · intro loops; obtain ⟨g,sh,edges⟩:=potentials n positive order per loops
    have up a k : g a (k+n) = g a k+M := by
      simpa only [M,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using sh a k
    let r := fun k : ℤ => (⟨(k%n).toNat,by have l:=Int.emod_lt_of_pos k pn; omega⟩ : Fin n)
    have rem k : ((r k).val:ℤ)=k%n := Int.toNat_of_nonneg (Int.emod_nonneg _ pn.ne')
    let s := fun z : I × Fin n => g z.1 z.2.val
    obtain ⟨rank,cmp⟩:=compress s
    let T := fun a (k : ℤ) => ((rank (a,r k)).val:ℤ)+(M:ℤ)*(s (a,r k)/M+k/n)
    have repr a k : s (a,r k)+(M:ℤ)*(k/n)=g a k := by
      dsimp only [s]; rw [←shiftAll (g a) (up a) _ (k/n),rem,Int.emod_add_mul_ediv]
    have rising i j (edge : e i j) k : T i k < T j (f i j k) :=
      cmp (i,r k) (j,r (f i j k)) (k/n) (f i j k/n) (by rw [repr,repr]; exact edges i j edge k)
    refine ⟨T,rank,?_,?_,?_,rising⟩
    · intro a k; have same : r (k+n)=r k := by apply Fin.ext; simp only [r,Int.add_emod_right]
      dsimp only [T]; rw [same,Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self pn.ne']; ring
    · intro a j; have lt : (j.val:ℤ)<n := by exact_mod_cast j.isLt
      have id : r j.val=j := by apply Fin.ext; simp [r,Int.emod_eq_of_lt (Int.natCast_nonneg _) lt]
      dsimp only [T]; rw [id,Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) lt,add_zero,
        Int.add_mul_emod_self_left,Int.emod_eq_of_lt (Int.natCast_nonneg _)
          (Int.ofNat_lt.mpr (rank (a,j)).isLt)]
    · intro a; apply strictMono_int_of_lt_succ; intro k; rw [←tick a k]; exact rising a a (self a) k
  · rintro ⟨T,_,_,_,mono,edges⟩ a w _ ok k
    have pair := (la e a w [a]).mp ok; have v:=along T edges a k w pair.1
    have l:=edges (dst a w) a pair.2.1 (arrive f a k w)
    exact (mono a).lt_iff_lt.mp (by rw [ra]; exact v.trans_lt l)

end PeriodicTracks
