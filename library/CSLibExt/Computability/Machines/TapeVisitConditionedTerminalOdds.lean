/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-! # End-address odds for unit head walks conditioned on a visit inventory -/

@[expose] public section
namespace TerminalOdds
open Finset

/-- **A departure queue records the successive outgoing addresses used at one site.**
A word of destinations is read from a given initial address. At a named
site record each following address in order, including the last departure
there. The final visit contributes no departure. Empty words give empty
queues everywhere. This definition does not assume adjacent moves.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed moves. The ordered departure register is local. Defined here. -/
def queues {I : Type*} [DecidableEq I] (s : I) : List I → I → List I
  | [],_ => []
  | a::l,i => if i=s then a::queues a l i else queues a l i

private theorem decode {I : Type*} [DecidableEq I] (s : I) (l r : List I)
    (same : queues s l = queues s r) : l=r := by
  induction l generalizing s r with
  | nil => cases r with
    | nil => rfl
    | cons a r => have h:=congrFun same s; simp [queues] at h
  | cons x l ih =>
    cases r with
    | nil => have h:=congrFun same s; simp [queues] at h
    | cons y r =>
      have h:=congrFun same s; simp only [queues,ite_true,List.cons.injEq] at h
      obtain ⟨rfl,atS⟩:=h; congr 1; apply ih x r; funext i; by_cases e : i=s
      · exact e ▸ atS
      · have h:=congrFun same i; simpa [queues,e] using h

private def size {I : Type*} [Fintype I] (f : I → List I) := ∑ i,(f i).length
private def incoming {I : Type*} [Fintype I] [DecidableEq I] (f : I → List I) (i : I) :=
  ∑ j,(f j).count i

/-- **Balanced local departure queues whose last arrows descend to the terminal replay uniquely.**
On finitely many addresses give a start and end and one ordered queue of
destinations at each address. At a site, its queue length plus its terminal
indicator equals all incoming occurrences plus its start indicator. Supply a
natural rank: the last destination in each nonempty nonterminal queue has
strictly smaller rank than its source. This last-exit criterion is supporting
background. The unique replay consumes all queues,
begins at the stated start and stops at the stated end, including when the
queues are empty. On a line the ranks can be distances to the terminal.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies sequences of moves. The replay criterion is used locally. Proved here. -/
theorem replay {I : Type*} [Fintype I] [DecidableEq I] (s h : I) (f : I → List I) (rank : I → ℕ)
    (bal : ∀ i, (f i).length + (if i = h then 1 else 0) =
      (∑ j, (f j).count i) + (if i = s then 1 else 0))
    (last : ∀ i (w : f i ≠ []), i ≠ h → rank ((f i).getLast w) < rank i) :
    ∃! l : List I, queues s l=f ∧ l.getLastD s=h := by
  classical
  suffices exist : ∃ l : List I,queues s l=f ∧ l.getLastD s=h by
    obtain ⟨l,q,e⟩:=exist; exact ⟨l,⟨q,e⟩,fun l' d => decode s l' l (d.1.trans q.symm)⟩
  generalize tot : size f=n
  induction n using Nat.strong_induction_on generalizing s f with
  | ind n ih =>
    cases row : f s with
    | nil =>
      have sh : s=h := by have z:=bal s; by_contra ne; simp [row,ne] at z
      subst h; have none : ∀ i,f i=[] := by
        by_contra! use; let S:=univ.filter (fun i => f i≠[])
        have nonempty : S.Nonempty := by obtain ⟨i,m⟩:=use; exact ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩⟩
        obtain ⟨i,im,least⟩:=exists_min_image S rank nonempty
        have m:=(mem_filter.mp im).2; have ne : i≠s := by rintro rfl; contradiction
        let j:=(f i).getLast m; have jm : j ∈ f i := List.getLast_mem m
        have pos : 0<(∑ u,(f u).count j) := lt_of_lt_of_le (List.count_pos_iff.mpr jm)
          (single_le_sum (f:=fun u => (f u).count j) (fun _ _ => Nat.zero_le _) (mem_univ i))
        have b:=bal j; have jpos : f j≠[] := by
          intro e; rw [e,List.length_nil,zero_add] at b; omega
        exact (last i m ne).not_ge (least j (mem_filter.mpr ⟨mem_univ _,jpos⟩))
      exact ⟨[],funext (fun i => (none i).symm),rfl⟩
    | cons a l =>
      let g:=Function.update f s l
      have gs : g s=l := Function.update_self ..
      have away i (ne : i≠s) : g i=f i := Function.update_of_ne ne ..
      have lengths : size f=size g+1 := by
        dsimp [size]
        rw [←sum_erase_add _ _ (mem_univ s),←sum_erase_add _ (fun i => (g i).length) (mem_univ s)]
        have eq : (∑ i ∈ univ.erase s,(f i).length)=∑ i ∈ univ.erase s,(g i).length := by
          apply sum_congr rfl; intro i im; rw [away i (mem_erase.mp im).1]
        rw [eq,row,gs,List.length_cons]; omega
      have counts i : incoming f i=incoming g i+if i=a then 1 else 0 := by
        dsimp [incoming]
        rw [←sum_erase_add _ _ (mem_univ s),
          ←sum_erase_add _ (fun j => (g j).count i) (mem_univ s)]
        have eq : (∑ j ∈ univ.erase s,(f j).count i)=∑ j ∈ univ.erase s,(g j).count i := by
          apply sum_congr rfl; intro j jm; rw [away j (mem_erase.mp jm).1]
        rw [eq,row,gs,List.count_cons]; by_cases e : i=a
        · subst a; simp [add_assoc]
        · simp [e,Ne.symm e]
      have newBal i : (g i).length+(if i=h then 1 else 0)=incoming g i+(if i=a then 1 else 0) := by
        have old:=bal i; change _=incoming f i+_ at old; rw [counts] at old
        by_cases e : i=s
        · subst i; rw [gs]; rw [row,List.length_cons,ite_eq_left rfl] at old; omega
        · rw [away i e]; simpa [e] using old
      have newLast i (w : g i≠[]) (ne : i≠h) : rank ((g i).getLast w)<rank i := by
        by_cases e : i=s
        · subst i; have z : f s≠[] := by simp [row]
          have k:=last s z ne
          cases el : l with
          | nil => exact False.elim (w (gs.trans el))
          | cons v vs =>
            have frow : f s=a::v::vs := by rw [row,el]
            have grow : g s=v::vs := gs.trans el
            have old : rank ((a::v::vs).getLast (by simp))<rank s := by simpa only [frow] using k
            simpa only [grow,List.getLast_cons_cons] using old
        · have z : f i≠[] := (away i e) ▸ w; have k:=last i z ne; simpa only [away i e] using k
      obtain ⟨v,qs,term⟩:=ih (size g) (by omega) a g newBal newLast rfl
      refine ⟨a::v,?_,?_⟩
      · funext i; simp only [queues,qs]; by_cases e : i=s
        · subst i; simp [gs,row]
        · simp [e,away i e]
      · cases v <;> exact term

/-- **Fixing the last departures leaves a product of binomial factors for actual replays.**
On a finite set of addresses fix the start, the terminal, a natural descent
rank, and two distinct named neighboring addresses for the freely ordered
exits at each site. At site i there are n(i) freely ordered exits, exactly
k(i) of them to its second neighbor, followed by a supplied fixed suffix of
destinations. The resulting queues must balance their incoming occurrences
with the start and terminal indicators. The last departure from every used
nonterminal site must decrease the supplied rank. Then the number of distinct
full replay words is the product of the binomial coefficients n(i) choose
k(i). No labeling of repeated exits or cyclic-rotation quotient is used.
In a unit-step tape walk with v(i) visits at site i, leave v(i) minus one exits freely
ordered at each visited site, and append a last step toward the terminal only for the
visited nonterminal sites. The queues of unvisited sites stay empty.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named tape moves. The count of conditioned replays is local. Proved here. -/
theorem count {I : Type*} [Fintype I] [DecidableEq I] (s h : I) (rank n k : I → ℕ)
    (L R : I → I) (diff : ∀ i, L i ≠ R i) (tail : I → List I) :
    let choices:=fun i => (univ : Finset (Fin (n i))).powersetCard (k i)
    let row:=fun (S : (i : I) → Finset (Fin (n i))) i =>
      ((List.finRange (n i)).map (fun j => if j ∈ S i then R i else L i))++tail i
    (∀ S ∈ Fintype.piFinset choices,∀ i,(row S i).length+(if i=h then 1 else 0)=
      (∑ j,(row S j).count i)+(if i=s then 1 else 0)) →
    (∀ S ∈ Fintype.piFinset choices,∀ i (w : row S i≠[]),i≠h →
      rank ((row S i).getLast w)<rank i) →
    ∃ tours : Finset (List I),tours.card=∏ i,(n i).choose (k i) ∧ ∀ v,v ∈ tours ↔
      v.getLastD s=h ∧ ∃ S ∈ Fintype.piFinset choices,queues s v=row S := by
  classical
  intro choices row bal last; let F:=Fintype.piFinset choices
  have all (S : F) := replay s h (row S.val) rank (bal _ S.property) (last _ S.property)
  let word:=fun S : F => (all S).exists.choose
  have spec (S : F) : queues s (word S)=row S.val ∧ (word S).getLastD s=h :=
    (all S).exists.choose_spec
  have inject : Function.Injective word := by
    intro X Y same; have eq:=(spec X).1.symm.trans ((congrArg (queues s) same).trans (spec Y).1)
    apply Subtype.ext; funext i; ext j
    have e:=List.append_cancel_right (congrFun eq i)
    have atj:=congrArg (fun l : List I => l[j.val]?) e
    have value : (if j ∈ X.val i then R i else L i)=(if j ∈ Y.val i then R i else L i) := by
      simpa using atj
    constructor
    · intro x; by_contra y
      exact (Ne.symm (diff i)) (by simpa only [x,y,ite_true,ite_false] using value)
    · intro y; by_contra x; exact diff i (by simpa only [x,y,ite_true,ite_false] using value)
  refine ⟨univ.image word,?_,?_⟩
  · rw [card_image_of_injective _ inject,card_univ,Fintype.card_coe]
    dsimp [F]; rw [Fintype.card_piFinset]; simp [choices,card_powersetCard]
  · intro v; constructor
    · intro m; obtain ⟨S,_,rfl⟩:=mem_image.mp m; exact ⟨(spec S).2,S.val,S.property,(spec S).1⟩
    · rintro ⟨_,S,sm,eq⟩; let a : F:=⟨S,sm⟩
      exact mem_image.mpr ⟨a,mem_univ _,decode s _ _ ((spec a).1.trans eq.symm)⟩

/-- **A one-factor change in freely ordered right exits has explicit odds.**
Compare two queue counts when all but one binomial factor have common
product B. At the differing site there are u plus v plus one freely ordered
departures; the number required to go right decreases from u plus one to u.
The new count times v plus one equals the old count times u plus one. This
identity applies even when B is zero. To interpret the ratio as endpoint
odds, both queue counts must describe the actual walks being compared.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies local head moves. The conditioned endpoint odds are local. Proved here. -/
theorem odds (B u v : ℕ) : (B*(u+v+1).choose u)*(v+1)=(B*(u+v+1).choose (u+1))*(u+1) := by
  have h:=Nat.choose_succ_right_eq (u+v+1) u
  rw [show u+v+1-u=v+1 by omega] at h; nlinarith only [congrArg (B*·) h]

private def bank : ℕ → ℕ → Finset (List ℕ)
  | 0,k => if k=0 then {[]} else ∅
  | n+1,0 => (bank n 0).image (fun l => 0::1::l)
  | n+1,k+1 => (bank n (k+1)).image (fun l => 0::1::l) ∪ (bank n k).image (fun l => 2::1::l)

private theorem nodouble (S T : Finset (List ℕ)) : Disjoint (S.image (fun l => 0::1::l))
    (T.image (fun l => 2::1::l)) := by
  apply disjoint_left.mpr; intro x a b
  obtain ⟨_,_,rfl⟩:=mem_image.mp a; obtain ⟨_,_,bad⟩:=mem_image.mp b; simp at bad

private theorem packCard (S : Finset (List ℕ)) (j : ℕ) :
    (S.image (fun l => j::1::l)).card=S.card :=
  card_image_of_injective _ (by intro a b e; simpa using e)

private theorem number (n k : ℕ) : (bank n k).card=n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bank]
  | succ n ih => cases k with
    | zero => rw [bank,packCard,ih]; simp
    | succ k =>
      rw [bank,card_union_of_disjoint (nodouble ..),packCard,packCard,ih,ih,Nat.choose_succ_succ]
      exact Nat.add_comm ..

private def legal : List ℕ → Prop
  | [] => True
  | x::l => x≤2 ∧ (x+1=l.headD 0 ∨ l.headD 0+1=x) ∧ legal l

private theorem physical (n k : ℕ) (v : List ℕ) : v ∈ bank n k ↔
    legal v ∧ v.length=2*n ∧ v.count 2=k := by
  have outer (r : List ℕ) (ok : legal r) : r.headD 0≤2 ∧ r.headD 0%2=r.length%2 := by
    induction r with
    | nil => decide
    | cons x l ih => obtain ⟨bound,step,old⟩:=ok; obtain ⟨_,par⟩:=ih old
                     simp only [List.headD_cons,List.length_cons]; exact ⟨bound,by omega⟩
  induction n generalizing k v with
  | zero => cases k <;> cases v <;> simp [bank,legal]
  | succ n ih =>
    have head (x : ℕ) (tail : List ℕ) (hx : x=0 ∨ x=2) (prev : legal tail) (len : tail.length=2*n) :
        legal (x::1::tail) := by
      obtain ⟨bd,par⟩:=outer tail prev
      have ev : tail.headD 0=0 ∨ tail.headD 0=2 := by rw [len] at par; omega
      change x≤2 ∧ (x+1=1 ∨ 1+1=x) ∧ 1≤2 ∧ (1+1=tail.headD 0 ∨ tail.headD 0+1=1) ∧ legal tail
      refine ⟨by omega,by omega,by decide,by omega,prev⟩
    constructor
    · intro m; cases k with
      | zero => obtain ⟨l,lm,rfl⟩:=mem_image.mp m; obtain ⟨ok,len,c⟩:=(ih ..).mp lm
                exact ⟨head _ _ (Or.inl rfl) ok len,by simp [len]; omega,by simpa using c⟩
      | succ k => rw [bank,mem_union] at m; rcases m with m|m
                  all_goals obtain ⟨l,lm,rfl⟩:=mem_image.mp m; obtain ⟨ok,len,c⟩:=(ih ..).mp lm
                  · exact ⟨head _ _ (Or.inl rfl) ok len,by simp [len]; omega,by simpa using c⟩
                  · exact ⟨head _ _ (Or.inr rfl) ok len,by simp [len]; omega,by simp [c]⟩
    · rintro ⟨ok,len,num⟩; cases v with
      | nil => simp at len
      | cons x v => cases v with
        | nil => simp at len; omega
        | cons y v =>
          obtain ⟨xb,step,yb,ystep,prev⟩:=ok; simp only [List.headD_cons] at step
          simp only [List.length_cons] at len; have l : v.length=2*n := by omega
          have low:=outer v prev; have y1 : y=1 := by omega
          subst y; have options : x=0 ∨ x=2 := by omega
          rcases options with rfl|rfl
          · have used : v.count 2=k := by simpa using num
            have m:=(ih k v).mpr ⟨prev,l,used⟩; cases k with
            | zero => exact mem_image_of_mem _ m
            | succ k => exact mem_union_left _ (mem_image_of_mem _ m)
          · simp at num; cases k with
            | zero => omega
            | succ k =>
              exact mem_union_right _ (mem_image_of_mem _ ((ih k v).mpr ⟨prev,l,by omega⟩))

/-- **A three-cell visit histogram realizes every positive rational pair of endpoint odds.**
Start at zero on cells zero, one and two, moving one cell at each tick. Take all compatible
walks to be equally likely, as with independent fair choices from the middle. For natural
$a$ and $b$, run for twice a plus twice b plus four moves, and condition
on exactly a plus one right-wall arrivals. Every odd visit is to the middle;
the left-wall count is fixed as well, including the initial visit. Among all
physical walks with those counts there are (a plus b plus one) choose a
ending on the right, and (a plus b plus one) choose (a plus one) ending on
the left. Their odds are therefore (a plus one) to (b plus one), with both
outcomes attained. The lists below store the most recent destination first,
so the head names the terminal and an empty history starts at zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies neighboring cells. The conditioned three-cell realization is local. Proved here. -/
theorem three (a b : ℕ) :
    let n:=a+b+1
    ∃ W : Finset (List ℕ), (∀ v,v ∈ W ↔ v.length=2*(n+1) ∧ v.count 2=a+1 ∧
      (v++[0]).IsChain (fun x y => x≤2 ∧ (x+1=y ∨ y+1=x))) ∧
      (W.filter (fun v => v.headD 0=2)).card=n.choose a ∧
      (W.filter (fun v => v.headD 0=0)).card=n.choose (a+1) ∧
      (W.filter (fun v => v.headD 0=2)).card*(b+1)=
        (W.filter (fun v => v.headD 0=0)).card*(a+1) := by
  classical
  intro n; let W:=bank (n+1) (a+1); refine ⟨W,?_,?_⟩
  · intro v; rw [physical]; have eq : legal v ↔
        (v++[0]).IsChain (fun x y => x≤2 ∧ (x+1=y ∨ y+1=x)) := by
      induction v with
      | nil => simp [legal]
      | cons x v ih => cases v with
        | nil => simp [legal,List.isChain_cons_cons]
        | cons y l =>
          simp only [legal,List.headD_cons,List.cons_append,List.isChain_cons_cons] at ih ⊢; tauto
    rw [eq]; tauto
  · have left : W.filter (fun v => v.headD 0=0)=(bank n (a+1)).image (fun l => 0::1::l) := by
      ext v; simp only [W,bank,mem_filter,mem_union,mem_image]; constructor
      · rintro ⟨h,where'⟩; rcases h with h|⟨l,_,rfl⟩
        · exact h
        · contradiction
      · rintro ⟨l,lm,rfl⟩; exact ⟨Or.inl ⟨l,lm,rfl⟩,rfl⟩
    have right : W.filter (fun v => v.headD 0=2)=(bank n a).image (fun l => 2::1::l) := by
      ext v; simp only [W,bank,mem_filter,mem_union,mem_image]; constructor
      · rintro ⟨h,where'⟩; rcases h with ⟨l,_,rfl⟩|h
        · contradiction
        · exact h
      · rintro ⟨l,lm,rfl⟩; exact ⟨Or.inr ⟨l,lm,rfl⟩,rfl⟩
    rw [right,left,packCard,packCard,number,number]; simpa [n] using odds 1 a b

open Polynomial in
private theorem stock_ext (A B : Multiset ℚ) (n : ℕ) (ha : A.card = n) (hb : B.card = n)
    (eq : ∀ k ≤ n, A.esymm k = B.esymm k) : A=B := by
  have poly : (A.map (fun x => X+C x)).prod=(B.map (fun x => X+C x)).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm,Multiset.prod_X_add_C_eq_sum_esymm,ha,hb]
    apply sum_congr rfl; intro k km; rw [eq k (by have h:=mem_range.mp km; omega)]
  have roots (M : Multiset ℚ) : (M.map (fun x => X+C x)).prod.roots=M.map Neg.neg := by
    simpa [Multiset.map_map,Function.comp_def] using roots_multiset_prod_X_sub_C (M.map Neg.neg)
  have h:=congrArg Polynomial.roots poly; rw [roots,roots] at h
  simpa [Multiset.map_map,Function.comp_def] using congrArg (Multiset.map Neg.neg) h

/-- **Conditioned endpoint odds across visit totals recover the earlier turn odds up to scale.**
On the three-cell tape make n plus one independent choices from the middle.
The n earlier choices have positive rational right-to-left odds; the final
choice has its own positive odds. For each interior right-wall count k plus
one, measure the odds that the walk ends on the right rather than the left.
The common product of left-choice probabilities cancels. The right-terminal
weight uses k earlier right choices and the final odds; the left-terminal
weight uses k plus one earlier right choices. Two such surveys agree at all
interior counts exactly when the multisets of earlier odds divided by their
respective final odds agree. A common scale and arbitrary permutations of
the earlier choices are invisible; repeated odds are recovered with their
multiplicities. No unconditioned histogram frequencies are needed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape moves. The odds recovery from conditional endpoints is local. Proved here. -/
theorem biased {I : Type*} [Fintype I] (p q : I → ℚ) (a b : ℚ)
    (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) (ap : 0 < a) (bp : 0 < b) :
    let coeff:=fun (s : I → ℚ) k => ∑ S ∈ (univ : Finset I).powersetCard k,∏ i ∈ S,s i
    (∀ k < Fintype.card I,a*coeff p k/coeff p (k+1)=b*coeff q k/coeff q (k+1)) ↔
      (univ : Finset I).val.map (fun i => p i/a)=univ.val.map (fun i => q i/b) := by
  classical
  intro coeff
  let names:=fun (s : I → ℚ) (t : ℚ) => (univ : Finset I).val.map (fun i => s i/t)
  have scale (s : I → ℚ) (t : ℚ) k : (names s t).esymm k=coeff s k/t^k := by
    dsimp only [names,coeff]; rw [esymm_map_val,sum_div]; apply sum_congr rfl
    intro S sm; rw [prod_div_distrib,prod_const,(mem_powersetCard.mp sm).2]
  have positive (s : I → ℚ) (ps : ∀ i,0<s i) k (km : k≤Fintype.card I) : 0<coeff s k :=
    sum_pos (fun S _ => prod_pos (fun i _ => ps i)) (powersetCard_nonempty.mpr (by simpa using km))
  have cancel (s : I → ℚ) (t : ℚ) (ts : 0<t) k :
      t*coeff s k/coeff s (k+1)=(names s t).esymm k/(names s t).esymm (k+1) := by
    rw [scale,scale,pow_succ]; by_cases z : coeff s (k+1)=0
    · simp [z]
    · field_simp [z,ts.ne']
  constructor
  · intro obs; apply stock_ext _ _ (Fintype.card I) (by simp) (by simp)
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro km; have h:=obs k (by omega); rw [cancel p a ap,cancel q b bp] at h
      have pa : 0<(names p a).esymm (k+1) := by
        rw [scale]; exact div_pos (positive p pp _ km) (by positivity)
      have qb : 0<(names q b).esymm (k+1) := by
        rw [scale]; exact div_pos (positive q qp _ km) (by positivity)
      have live : 0<(names p a).esymm k := by
        rw [scale]; exact div_pos (positive p pp _ (by omega)) (by positivity)
      rw [←ih (by omega),div_eq_div_iff pa.ne' qb.ne'] at h
      exact (mul_left_cancel₀ live.ne' h).symm
  · intro eq k _; change names p a=names q b at eq; rw [cancel p a ap,cancel q b bp,eq]

end TerminalOdds
