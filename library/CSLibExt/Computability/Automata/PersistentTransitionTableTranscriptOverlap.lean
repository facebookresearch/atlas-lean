/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.AdaptiveIndependentTables
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # How much fresh-routing transcript mass can a persistent transition table preserve? -/

@[expose] public section
namespace FrozenRuns
open Finset

variable {I O : Type*}

/-- **Fresh routing charges a row probability each time that row is used.**
A transcript lists the requested transition row and the next-state answer in chronological
order. For any table $p$ of rationals (answer probabilities in the intended use), its fresh
mass is the product of $p$ over all requests, including repeated requests to the same row.
An empty run has unit mass.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word runs. The fresh transcript observation is local. Defined here. -/
def fresh (p : I → O → ℚ) (t : List (I × O)) := (t.map (fun a => p a.1 a.2)).prod

/-- **A reused answer table fits a transcript if it gives every recorded answer.**
The table is chosen before the experiment. All occurrences of one requested row must return
the same named next state, even if intervening requests were made at other rows.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The fit test is local. Defined here. -/
def fits (b : I → O) (t : List (I × O)) := ∀ a ∈ t, b a.1 = a.2

/-- **The persistent probability sums precisely the tables fitting the entire transcript.**
For finite row and answer rosters give each complete deterministic table a rational weight.
The mass remaining at a recorded transcript is the sum of the weights of tables fitting it.
This definition allows dependence across arbitrarily many rows of the sampled table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state tables. The persistent transcript mass is local. Defined here. -/
noncomputable def held [DecidableEq I] [Fintype I] [Fintype O] (w : (I → O) → ℚ) (t : List
    (I × O)) : ℚ := by
  classical exact ∑ b, if fits b t then w b else 0

private theorem mass [DecidableEq I] [DecidableEq O] [Fintype I] [Fintype O] (p : I → O → ℚ)
    (row : ∀ i, ∑ o, p i o = 1)
    (b : I → O) (t : List (I × O)) (ok : fits b t) :
    held (fun c => ∏ i,p i (c i)) t = ∏ i,(if ∃ o,(i,o)∈t then p i (b i) else 1) := by
  classical
  let V := fun i => ∃ o,(i,o)∈t
  let F := fun i (o : O) => if V i then (if o=b i then p i o else 0) else p i o
  have left (c : I → O) : (if fits c t then ∏ i,p i (c i) else 0)=∏ i,F i (c i) := by
    by_cases hit:fits c t
    · rw [ite_eq_left hit]; apply prod_congr rfl; intro i _; dsimp only [F]
      split_ifs with seen same
      · rfl
      · obtain ⟨o,h⟩:=seen; exact (same ((hit _ h).trans (ok _ h).symm)).elim
      · rfl
    · rw [ite_eq_right hit]; unfold fits at hit; push Not at hit; obtain ⟨⟨i,o⟩,m,ne⟩:=hit
      symm; apply prod_eq_zero (mem_univ i); have v : V i := ⟨o,m⟩
      have e:=ok (i,o) m; change c i≠o at ne; change b i=o at e; simp [F,v,e,ne]
  unfold held; rw [sum_congr rfl (fun i _ => left i),←Fintype.prod_sum]; apply prod_congr rfl
  intro i _; change (∑ o,F i o) = if V i then p i (b i) else 1
  by_cases v : V i <;> simp [F,v,row]

private theorem bound [DecidableEq I] [Fintype I] [Fintype O] (p : I → O → ℚ) (pos : ∀ i o, 0 ≤
    p i o)
    (row : ∀ i, ∑ o, p i o = 1) (b : I → O) (t : List (I × O)) (fit : fits b t) :
    fresh p t ≤ held (fun c => ∏ i,p i (c i)) t := by
  classical
  rw [mass p row b t fit]
  have cap i o : p i o≤1 := by rw [←row i]; exact single_le_sum (fun j _ => pos i j) (mem_univ o)
  induction t with
  | nil => simp [fresh]
  | cons a t ih =>
    have old:=ih (fun i h => fit i (List.mem_cons_of_mem _ h)); have id:=fit a (by simp)
    let A:=fun i => if ∃ o,(i,o)∈t then p i (b i) else 1
    let B:=fun i => if ∃ o,(i,o)∈a::t then p i (b i) else 1
    have same (i) (ne : i≠a.1) : A i=B i := by
      have v : (∃ o,(i,o)∈a::t) ↔ ∃ o,(i,o)∈t := by
        constructor
        · rintro ⟨o,h⟩; rcases List.mem_cons.mp h with e|e
          · exact (ne (congrArg Prod.fst e)).elim
          · exact ⟨o,e⟩
        · rintro ⟨o,h⟩; exact ⟨o,by simp [h]⟩
      dsimp only [A,B]; simp only [v]
    let Z:=univ.erase a.1
    have z : (∏ i∈Z,A i)=∏ i∈Z,B i := prod_congr rfl (fun i h => same i (mem_erase.mp h).1)
    have za : 0≤∏ i∈Z,A i := prod_nonneg (fun i _ => by
      dsimp only [A]; split_ifs <;> first | exact pos .. | decide)
    have x:=prod_erase_mul _ A (mem_univ a.1); have y:=prod_erase_mul _ B (mem_univ a.1)
    have here : B a.1=p a.1 a.2 := by rcases a with ⟨i,o⟩; simp [B,id]
    change p a.1 a.2*fresh p t≤∏ i,B i; change fresh p t≤∏ i,A i at old
    rw [←y,here,←z]; apply (mul_le_mul_of_nonneg_left old (pos ..)).trans; rw [←x]
    have le : A a.1≤1 := by dsimp only [A]; split_ifs <;> first | exact cap .. | rfl
    have h:=mul_le_mul_of_nonneg_left le za; nlinarith [mul_nonneg (pos a.1 a.2) (sub_nonneg.mpr h)]

/-- **An adaptive run stops or selects its next row from earlier answers.**
Rows may encode state and input letter. Each new request and the decision to stop may depend
on every earlier answer. A branch ending at a stop records no more observations. This syntax
also allows experiments restricted to row choices at the currently reached state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies transition experiments. The protocol is an adaptive query tree with unit leaves. -/
abbrev Protocol (I O : Type*) := MathlibExt.Probability.AdaptiveIndependentTables.Tree I O Unit
open MathlibExt.Probability.AdaptiveIndependentTables.Tree

/-- **A protocol's complete reports retain both the requests and all answers up to stopping.**
For a finite answer alphabet, include every reported list produced by branching at the
requested rows, even a list of zero probabilistic mass. The protocol and the initial request
are shared by both sampling schemes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies labeled runs. The terminal report roster is local. Defined here. -/
noncomputable def reports [Fintype O] (T : Protocol I O) : Finset (List (I × O)) := by
  classical
  induction T with
  | leaf _ => exact {[]}
  | ask i f ih => exact univ.biUnion (fun o => (ih o).image (List.cons (i,o)))

private theorem split [Fintype O] (i : I) (f : O → Protocol I O) (cost : List (I × O) → ℚ) :
    ∑ t∈reports (ask i f),cost t=∑ o, ∑ t∈reports (f o),cost ((i,o)::t) := by
  classical
  change (∑ t∈univ.biUnion (fun o => (reports (f o)).image (List.cons (i,o))),cost t)=_
  rw [sum_biUnion]
  · apply sum_congr rfl; intro o _
    exact sum_image (fun a _ b _ e => (List.cons.inj e).2)
  intro a _ b _ ne; apply disjoint_left.mpr; intro x hx hy
  obtain ⟨s,_,rfl⟩:=mem_image.mp hx; obtain ⟨z,_,e⟩:=mem_image.mp hy
  exact ne (congrArg Prod.snd (List.cons.inj e).1.symm)

private theorem norms [DecidableEq I] [Fintype I] [Fintype O] (p : I → O → ℚ) (row : ∀ i, ∑ o,
    p i o = 1)
    (w : (I → O) → ℚ) (T : Protocol I O) : (∑ t∈reports T,fresh p t)=1 ∧
    (∑ t∈reports T,held w t)=∑ b,w b := by
  classical
  have unique (b : I → O) (T : Protocol I O) : (∑ t∈reports T,if fits b t then (1:ℚ) else 0)=1 := by
    induction T with
    | leaf _ => change (∑ t∈{[]},if fits b t then (1:ℚ) else 0)=1
                rw [sum_singleton,ite_eq_left (by simp [fits])]
    | ask i f ih =>
      rw [split,sum_eq_single (b i)]
      · simpa [fits] using ih (b i)
      · intro o _ ne; apply sum_eq_zero; intro t _; simp [fits,Ne.symm ne]
      · simp
  constructor
  · induction T with
    | leaf _ => simp [reports,fresh]
    | ask i f ih =>
      rw [split]; calc
        _=∑ o,p i o*(∑ t∈reports (f o),fresh p t) := by simp [fresh,mul_sum]
        _=1 := by simp [ih,row]
  · unfold held; rw [sum_comm]; apply sum_congr rfl; intro b _
    calc
      _=(∑ t∈reports T,if fits b t then (1:ℚ) else 0)*w b := by
        rw [sum_mul]; apply sum_congr rfl; intro t _; split_ifs <;> ring
      _=_ := by rw [unique,one_mul]

/-- **One product-distributed persistent table is closest on all adaptive transcript protocols.**
Take finite answer and request rosters with nonnegative normalized rational
routing probabilities. Against any rational weighting of the deterministic answer tables
with total weight one (negative weights allowed), every adaptive protocol has fresh versus
frozen total variation at least the fresh mass of reports that no persistent table fits.
Sampling the independent row answers once attains this bound simultaneously for every
protocol: the attaining table weights do not depend on the protocol. Total variation is one
half of the sum of absolute mass differences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic word runs. The optimal overlap is local. Proved here. -/
theorem optimum [DecidableEq I] [Fintype I] [Fintype O] (p : I → O → ℚ)
    (pos : ∀ i o, 0 ≤ p i o) (row : ∀ i, ∑ o, p i o = 1) (T : Protocol I O) :
    let W:=fun b : I → O => ∏ i,p i (b i)
    let tv:=fun w => (∑ t∈reports T, |fresh p t-held w t|)/2
    let lost:=∑ t∈reports T,@ite ℚ (∃ b, fits b t) (Classical.propDecidable _) 0 (fresh p t)
    (∑ b,W b)=1 ∧ tv W=lost ∧ ∀ w : (I → O) → ℚ, (∑ b,w b)=1 → lost≤tv w := by
  classical
  intro W tv lost
  have tot : (∑ b,W b)=1 := by dsimp only [W]; rw [←Fintype.prod_sum]; simp [row]
  have nn (t : List (I × O)) : 0≤fresh p t := List.prod_nonneg (by
    intro a h; obtain ⟨k,_,rfl⟩:=List.mem_map.mp h; exact pos ..)
  have calcTV w (normal : (∑ b,w b)=1) : tv w=∑ t∈reports T,max (fresh p t-held w t) 0 := by
    have N:=norms p row w T
    have Z : (∑ t∈reports T,(fresh p t-held w t))=0 := by rw [sum_sub_distrib,N.1,N.2,normal]; ring
    have id : 2*(∑ t∈reports T,max (fresh p t-held w t) 0)=(∑ t∈reports T,
        |fresh p t-held w t|)+0 := by
      conv_rhs => rw [←Z]
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro t _
      rcases le_total (fresh p t-held w t) 0 with h|h
      · rw [max_eq_right h,abs_of_nonpos h]; ring
      · rw [max_eq_left h,abs_of_nonneg h]; ring
    dsimp only [tv]; linarith
  have bad w {t : List (I × O)} (no : ¬∃ b,fits b t) : held w t=0 := by
    unfold held; apply sum_eq_zero; intro b _; exact ite_eq_right (fun h => no ⟨b,h⟩)
  refine ⟨tot,?_,?_⟩
  · rw [calcTV W tot]; apply sum_congr rfl; intro t _; by_cases ok : ∃ b,fits b t
    · obtain ⟨b,hit⟩:=ok; rw [ite_eq_left (show ∃ b,fits b t from ⟨b,hit⟩)]
      exact max_eq_right (sub_nonpos.mpr (bound p pos row b t hit))
    · simp [ok,bad W ok,nn]
  · intro w norm; rw [calcTV w norm]; apply sum_le_sum; intro t _; by_cases ok : ∃ b,fits b t
    · simpa only [ite_eq_left ok] using le_max_right (fresh p t-held w t) 0
    · simp [ok,bad w ok,nn]


/-- **A routed transcript follows permitted transitions from its given starting state.**
A state and input letter form the transition row and the recorded answer is the next state.
Each step must be permitted by $p$, an arbitrary relation on state/letter/next-state triples.
A run stops at its last state, including a run of length zero. The letters may be selected
by the experimenter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state-by-state runs. The routed support transcript is local. Defined here. -/
inductive Route {Q A : Type*} (p : Q → A → Q → Prop) : Q → List ((Q × A) × Q) → Q → Prop
  | stop (q) : Route p q [] q
  | take {q a v t u} (first : p q a v) (more : Route p v t u) : Route p q (((q,a),v)::t) u

private theorem appendR {Q A : Type*} {p : Q → A → Q → Prop} {i j k t s}
    (x : Route p i t j) (y : Route p j s k) : Route p i (t++s) k := by
  induction x with | stop => exact y | take h _ ih => exact .take h (ih y)

private theorem before {Q A : Type*} {p : Q → A → Q → Prop} {i j t q a w}
    (r : Route p i t j) (hit : ((q, a), w) ∈ t) : ∃ l, Route p i l q ∧ p q a w ∧
        l.length < t.length := by
  induction r with
  | stop => simp at hit
  | @take i z b t k h _ ih =>
    rcases List.mem_cons.mp hit with eq|m
    · cases eq; exact ⟨[],.stop _,h,by simp⟩
    · obtain ⟨l,s,e,n⟩:=ih m; exact ⟨((i,z),b)::l,.take h s,e,by simpa using n⟩

/-- **The first detectable horizon is priced by access to a branching row and a return to it.**
Fix the starting state, permitted state/letter/answer triples and an observation budget. Some
allowed complete path of at most that length is impossible under every persistent answer
table exactly when one can reach a row, take a supported answer, return to its state and take
a different supported answer to the same letter. The budget pays for the approach, return
and both uses of the row. Ordinary visits to the same state under different letters do not
count as conflicting answers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies paths. The shortest supported transcript obstruction is local. Proved here. -/
theorem horizon {Q A : Type*} (p : Q → A → Q → Prop) (s : Q) (N : ℕ) :
    (∃ t u,Route p s t u ∧ t.length≤N ∧ ¬∃ b, fits b t) ↔
    ∃ i a v w l r,Route p s l i ∧ p i a v ∧ Route p v r i ∧ p i a w ∧ v≠w ∧
        l.length+r.length+2≤N := by
  classical
  constructor
  · rintro ⟨t,u,path,cap,bad⟩
    suffices pick : ∃ i a v w l r,Route p s l i ∧ p i a v ∧ Route p v r i ∧ p i a w ∧ v≠w ∧
        l.length+r.length+2≤t.length by
      obtain ⟨i,a,v,w,l,r,h,e,h',e',ne,n⟩:=pick; exact ⟨i,a,v,w,l,r,h,e,h',e',ne,n.trans cap⟩
    clear cap; induction path with
    | stop s => exact (bad ⟨fun _ => s,by simp [fits]⟩).elim
    | @take s a v t u edge more ih =>
      by_cases old : ∃ b,fits b t
      · obtain ⟨b,ok⟩:=old
        have hit : ∃ w,((s,a),w)∈t ∧ v≠w := by
          by_contra! no; apply bad; refine ⟨Function.update b (s,a) v,?_⟩
          intro x hx; rcases List.mem_cons.mp hx with rfl|m; · simp
          obtain ⟨i,w⟩:=x; by_cases same : i=(s,a)
          · subst i; simpa using no w m
          · simpa [Function.update_of_ne same] using ok _ m
        obtain ⟨w,m,ne⟩:=hit; obtain ⟨r,rr,h,n⟩:=before more m
        exact ⟨s,a,v,w,[],r,.stop _,edge,rr,h,ne,by simp; omega⟩
      · obtain ⟨i,b,v',w,l,r,h,e,h',e',ne,n⟩:=ih old
        exact ⟨i,b,v',w,((s,a),v)::l,r,.take edge h,e,h',e',ne,by simp; omega⟩
  · rintro ⟨i,a,v,w,l,r,lead,first,back,last,ne,cap⟩
    let x:=((i,a),v); let y:=((i,a),w)
    refine ⟨l++x::(r++[y]),w,appendR lead (.take first (appendR back (.take last (.stop _)))),by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega,?_⟩
    rintro ⟨b,h⟩; have f:=h x (by simp); have g:=h y (by simp); exact ne (f.symm.trans g)

end FrozenRuns
