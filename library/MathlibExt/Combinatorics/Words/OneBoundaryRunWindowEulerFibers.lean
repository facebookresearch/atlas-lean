/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.FinsetOps
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # One-boundary window surveys of positive circular runs -/

@[expose] public section
namespace RunBoundary
variable {I : Type*}

private def arcs : I → List I → Multiset (I × I)
  | _,[] => 0 | x,y::l => {(x,y)}+arcs y l
private def stop : I → List I → I
  | x,[] => x | _,y::l => stop y l

private theorem join (x : I) (s l : List I) : arcs x (s++l)=arcs x s+arcs (stop x s) l ∧
    stop x (s++l)=stop (stop x s) l := by
  induction s generalizing x with
  | nil => simp [arcs,stop]
  | cons v s ih => simp only [List.cons_append,arcs,stop,(ih v).1,(ih v).2,add_assoc,and_self]

private theorem size (x : I) (s : List I) : (arcs x s).card=s.length := by
  induction s generalizing x with
  | nil => rfl
  | cons v s ih => simp [arcs,ih]

private def margin [DecidableEq I] (x y : I) (D : Multiset (I × I)) :=
  ∀ v,(D.map Prod.fst).count v+(if v=y then 1 else 0)=
    (D.map Prod.snd).count v+(if v=x then 1 else 0)

private theorem degrees [DecidableEq I] (x : I) (s : List I) : margin x (stop x s) (arcs x s) := by
  induction s generalizing x with
  | nil => intro v; rfl
  | cons z s ih =>
    intro v; have old:=ih z v
    simp only [arcs,stop,Multiset.map_add,Multiset.count_add,Multiset.map_singleton,
      Multiset.count_singleton]
    calc _ = (if v=x then 1 else 0)+(((arcs z s).map Prod.fst).count v +
                (if v=stop z s then 1 else 0)) := by ac_rfl
         _ = _ := by rw [old]; ac_rfl

private theorem longest (D : Multiset (I × I)) (x : I) :
    ∃ s, arcs x s ≤ D ∧ ∀ t, arcs x t ≤ D → t.length ≤ s.length := by
  classical
  let A:=(Finset.range (D.card+1)).filter (fun n => ∃ t : List I,t.length=n ∧ arcs x t≤D)
  have m : 0 ∈ A := Finset.mem_filter.mpr ⟨by simp,[],rfl,by simp [arcs]⟩
  obtain ⟨k,km,top⟩:=Finset.exists_max_image A id ⟨0,m⟩
  obtain ⟨s,sk,good⟩:=(Finset.mem_filter.mp km).2; refine ⟨s,good,?_⟩; intro t h
  have l:=(size x t) ▸ Multiset.card_le_card h; rw [sk]; apply top
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t,rfl,h⟩

private theorem finishes [DecidableEq I] {x y : I} {s : List I} {R D : Multiset (I × I)}
    (eq : D = arcs x s + R) (deg : margin x y D)
    (top : ∀ t, arcs x t ≤ D → t.length ≤ s.length) :
    stop x s = y := by
  let v:=stop x s; have blocked (j : I) : (v,j) ∉ R := by
    intro jm; have q:=top (s++[j]) (by
      rw [(join x s [j]).1,eq]; simpa [arcs,v] using Multiset.singleton_le.mpr jm)
    simp at q
  have none : (R.map Prod.fst).count v=0 := by
    apply Multiset.count_eq_zero.mpr; intro m; obtain ⟨⟨a,b⟩,e,rfl⟩:=Multiset.mem_map.mp m
    exact blocked b e
  by_contra ne; have d:=deg v; have p:=degrees x s v
  rw [eq] at d; simp only [Multiset.map_add,Multiset.count_add,none,show v≠y from ne,ite_false] at d
  change _+(if v=v then 1 else 0)=_ at p; simp only [ite_true] at p; omega

private theorem loop [DecidableEq I] (R : Multiset (I × I)) (v j : I) (edge : (v, j) ∈ R)
    (bal : margin v v R) : ∃ t : List I,t≠[] ∧ arcs v t≤R ∧ stop v t=v := by
  obtain ⟨t,le,top⟩:=longest R v; obtain ⟨S,eq⟩:=le_iff_exists_add.mp le
  refine ⟨t,?_,le,finishes eq bal top⟩; intro same; subst t
  have h:=top [j] (by simpa [arcs] using Multiset.singleton_le.mpr edge); simp at h

private theorem insertLoop (x : I) (s : List I) (v : I) (m : v ∈ x::s) (u : List I)
    (endAt : stop v u = v) : ∃ t,
    t.length = s.length + u.length ∧ arcs x t = arcs x s + arcs v u := by
  induction s generalizing x with
  | nil => simp only [List.mem_singleton] at m; subst x; exact ⟨u,by simp,by simp [arcs]⟩
  | cons z s ih =>
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨u++z::s,by simp [add_comm],by rw [(join _ _ _).1,endAt,add_comm]⟩
    · obtain ⟨t,l,e⟩:=ih z mem; exact ⟨z::t,by simp [l]; omega,by simp [arcs,e]⟩

private theorem endpoints (x : I) (s : List I) (u v : I) (m : (u, v) ∈ arcs x s) :
    u ∈ x::s ∧ v ∈ x::s := by
  induction s generalizing x with
  | nil => simp [arcs] at m
  | cons z s ih => rcases Multiset.mem_add.mp m with e|e
                   · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Multiset.mem_singleton.mp e); simp
                   · have h:=ih z e; simp only [List.mem_cons] at h ⊢; tauto

private theorem realize [DecidableEq I] (D : Multiset (I × I)) (x y : I) (deg : margin x y D)
    (connected : ∀ A : Set I, x ∈ A → (∀ u v, (u, v) ∈ D → (u ∈ A ↔ v ∈ A)) →
      ∀ u v, (u, v) ∈ D → u ∈ A) : ∃ s, arcs x s=D ∧ stop x s=y := by
  classical
  obtain ⟨s,le,top⟩:=longest D x; obtain ⟨R,eq⟩:=le_iff_exists_add.mp le
  have endAt:=finishes eq deg top
  have equal v : (R.map Prod.fst).count v=(R.map Prod.snd).count v := by
    have a:=deg v; have b:=degrees x s v; rw [endAt] at b; rw [eq] at a
    simp only [Multiset.map_add,Multiset.count_add] at a; omega
  let A:Set I:={i | i ∈ x::s}
  have blocked u v (um : u ∈ A) (edge : (u,v) ∈ R) : False := by
    obtain ⟨t,ne,good,cl⟩:=loop R u v edge (fun i => by rw [equal i])
    obtain ⟨w,sz,e⟩:=insertLoop x s u um t cl
    have h:=top w (by rw [e,eq]; exact add_le_add_right good _)
    have positive : 0<t.length := List.length_pos_iff.mpr ne; omega
  have link u v (m : (u,v) ∈ D) : u ∈ A ↔ v ∈ A := by
    rw [eq,Multiset.mem_add] at m; rcases m with m|m
    · obtain ⟨h,k⟩:=endpoints x s u v m; exact iff_of_true h k
    · constructor
      · intro h; exact False.elim (blocked u v h m)
      · intro h
        have inc:=Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨(u,v),m,rfl⟩ : v ∈ R.map Prod.snd)
        rw [←equal v] at inc; obtain ⟨⟨a,b⟩,mem,e⟩:=Multiset.mem_map.mp (Multiset.count_pos.mp inc)
        change a=v at e; subst a; exact False.elim (blocked v b h mem)
  have empty : R=0 := by
    apply Multiset.eq_zero_of_forall_notMem; rintro ⟨u,v⟩ m
    have used : (u,v) ∈ D := eq ▸ Multiset.mem_add.mpr (Or.inr m)
    exact blocked u v (connected A (List.mem_cons_self ..) link u v used) m
  exact ⟨s,by simpa [empty] using eq.symm,endAt⟩


/-- **Pair consecutive run types, including the closing return of a circular schedule.**
A type gives its bit and its natural length minus one. Supply the initial run
and the finite sequence of runs visited after it, including the initial type
again at the end when the schedule closes. Each consecutive pair contributes
one transition, with repeated pairs counted separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. This run-pair register is local. Defined here. -/
def jumps (x : Bool × Nat) (s : List (Bool × Nat)) : Multiset ((Bool × Nat) × (Bool × Nat)) :=
  ((x::s).zip s : List _)

private theorem recorded (x : Bool × Nat) (s : List (Bool × Nat)) : jumps x s=arcs x s := by
  induction s generalizing x with
  | nil => rfl
  | cons y s ih => change (x,y) ::ₘ jumps y s=_; rw [ih,arcs]; rfl

private theorem ending (x : Bool × Nat) (s : List (Bool × Nat)) :
    (x::s).getLast (by simp)=stop x s := by
  induction s generalizing x with
  | nil => rfl
  | cons y s ih => exact ih y

/-- **Expand an ordered list of runs to the actual binary tape.**
Each run carries its bit and a natural number one less than its positive
length. The expansion writes that many extra copies after the first. Circular
run schedules use alternating bits, and do not write the repeated starting
run a second time at closure.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
finite words. The circular run encoding is local. Defined here. -/
def bits (runs : List (Bool × Nat)) := runs.flatMap (fun r => List.replicate (r.2+1) r.1)

/-- **Count a two-color window from its physical starting offset at a boundary.**
Given the bit and positive length of each of two consecutive runs, enumerate
starting offsets in the first. A window reads p plus one copies of c up to
the boundary, then q plus one copies of the opposite bit inside the second
run. Lengths are stored minus one. For equal neighboring bits this boundary
cannot supply any such window.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies positions in a word. The one-boundary observation is local. Defined here. -/
def offsets (c : Bool) (p q : Nat) (a b : Bool × Nat) :=
  ((Finset.range (a.2+1)).filter (fun k => a.1=c ∧ b.1=(!c) ∧ k+p=a.2 ∧ q≤b.2)).card

private theorem offsets_eq (c : Bool) (p q : Nat) (a b : Bool × Nat) :
    offsets c p q a b=if a.1=c ∧ b.1=(!c) ∧ p≤a.2 ∧ q≤b.2 then 1 else 0 := by
  dsimp [offsets]; split_ifs with ok
  · have eq : (Finset.range (a.2+1)).filter (fun k => a.1=c ∧ b.1=(!c) ∧ k+p=a.2 ∧ q≤b.2)=
        {a.2-p} := by
      obtain ⟨ac,bc,ap,bq⟩:=ok; ext k
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton,ac,bc,bq,true_and,and_true]
      omega
    rw [eq,Finset.card_singleton]
  · apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k m; obtain ⟨_,ac,bc,kp,bq⟩:=Finset.mem_filter.mp m
    exact ok ⟨ac,bc,by omega,bq⟩

/-- **Survey all directed run boundaries, counting their offset windows with multiplicity.**
The finite directed bag contains transitions between named run types, both bit
and length retained. Repeated transitions are counted separately. A circular
word lists its closing transition as well. The register for nonnegative p
and q counts starts of the two-run pattern with positive lengths p plus one
and q plus one, in the specified orientation c followed by its opposite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
contiguous word factors. This boundary tally is local. Defined here. -/
def survey (D : Multiset ((Bool × Nat) × (Bool × Nat))) (c : Bool) (p q : Nat) :=
  (D.map (fun z => offsets c p q z.1 z.2)).sum

private def mark (c : Bool) (p q : Nat) : ((Bool × Nat) × (Bool × Nat)) := ((c,p),(!c,q))

private theorem mixed (D : Multiset ((Bool × Nat) × (Bool × Nat))) (c : Bool) (p q : Nat) :
    survey D c p q+survey D c (p+1) (q+1) =
    D.count (mark c p q)+survey D c (p+1) q+survey D c p (q+1) := by
  induction D using Multiset.induction_on with
  | empty => simp [survey]
  | cons a D ih =>
    obtain ⟨⟨b,u⟩,⟨f,v⟩⟩:=a; dsimp [survey] at ih ⊢
    have cell (i j : Nat) : offsets c i j (b,u) (f,v)=
        (if b=c ∧ f=(!c) then 1 else 0)*(if i≤u then 1 else 0)*(if j≤v then 1 else 0) := by
      rw [offsets_eq]; by_cases bc : b=c <;> by_cases fc : f=(!c) <;>
        by_cases x : i≤u <;> by_cases y : j≤v <;> simp [bc,fc,x,y]
    have atom : (if mark c p q=((b,u),(f,v)) then 1 else 0)=
        (if b=c ∧ f=(!c) then 1 else 0)*(if p=u then 1 else 0)*(if q=v then 1 else 0) := by
      dsimp [mark]; by_cases bc : b=c <;> by_cases fc : f=(!c) <;> by_cases pu : p=u <;>
        by_cases qv : q=v <;> simp_all [eq_comm]
    have step (i n : Nat) :
        (if i≤n then 1 else 0)=(if i=n then 1 else 0)+(if i+1≤n then 1 else 0) := by
      split_ifs <;> omega
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.count_cons,cell]
    rw [atom,step p u,step q v]; nlinarith only [ih]

/-- **All one-boundary window counts identify both directed run-length inventories.**
For a finite bag of neighboring positive runs and either orientation, the
multiplicity of the ordered lengths p plus one and q plus one is the mixed
unit difference of four observed window counts. For any two finite bags in
which every transition changes the bit, equality of both surveys at every
pair of lengths is equivalent to equality of the full directed bags. No
cyclic order or starting point is inferred from this inversion alone.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite binary words. The two-sided inventory inverse is local. Proved here. -/
theorem invert (D E : Multiset ((Bool × Nat) × (Bool × Nat)))
    (d : ∀ z ∈ D, z.1.1 ≠ z.2.1) (e : ∀ z ∈ E, z.1.1 ≠ z.2.1) :
    (∀ c p q,D.count ((c,p),(!c,q))=survey D c p q+survey D c (p+1) (q+1)-
      (survey D c (p+1) q+survey D c p (q+1))) ∧
    ((∀ c p q,survey D c p q=survey E c p q) ↔ D=E) := by
  constructor
  · intro c p q; have h:=mixed D c p q; dsimp [mark] at h; omega
  constructor
  · intro read; ext ⟨⟨c,p⟩,⟨b,q⟩⟩
    by_cases same : c=b
    · subst b; rw [Multiset.count_eq_zero.mpr (fun m => d _ m rfl),
        Multiset.count_eq_zero.mpr (fun m => e _ m rfl)]
    · have other : b=(!c) := by cases c <;> cases b <;> simp_all
      subst b; have a:=mixed D c p q; have b:=mixed E c p q; simp only [read,mark] at a
      dsimp only [mark] at b; omega
  · rintro rfl; simp

private theorem connects (x : I) (s : List I) (A : Set I) (start : x ∈ A)
    (step : ∀ u v, (u, v) ∈ arcs x s → (u ∈ A ↔ v ∈ A)) :
    ∀ y ∈ x::s,y ∈ A := by
  induction s generalizing x with
  | nil => simpa using start
  | cons b s ih =>
    have next:=step x b (by simp [arcs]); intro y hit
    rcases List.mem_cons.mp hit with rfl|m; · exact start
    apply ih b (next.mp start) _ y m
    intro u v uv; exact step u v (Multiset.mem_add.mpr (Or.inr uv))

/-- **A balanced run inventory assembles into a single circular word on connected support.**
Take a nonempty finite directed bag of adjacent run types, with each positive
run length recorded minus one. Every arc changes the bit. A designated start
run occurs as an arc source. The bag is realized by a single closed sequence
from that start exactly when incoming and outgoing counts agree at every run
type, and no used vertex is separated from the start by an arc-free cut.
The construction gives an actual list of runs with those transitions, not a
fractional flow. Expanding one source run per transition writes a nonempty
binary word; its window register equals the prescribed survey in both
orientations for every pair of positive lengths. Several orders can agree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give
words and positions. The run-window realization criterion is local. Proved here. -/
theorem assemble (D : Multiset ((Bool × Nat) × (Bool × Nat))) (x : Bool × Nat)
    (active : ∃ y, (x, y) ∈ D) (flip : ∀ z ∈ D, z.1.1 ≠ z.2.1) :
    (D.map Prod.fst=D.map Prod.snd ∧ ∀ A : Set (Bool × Nat), x ∈ A →
      (∀ u v, (u, v) ∈ D → (u ∈ A ↔ v ∈ A)) → ∀ u v, (u, v) ∈ D → u ∈ A) ↔
    ∃ s : List (Bool × Nat), jumps x s=D ∧ (x::s).getLast (by simp)=x ∧
      (∀ u v, (u, v) ∈ jumps x s → u.1≠v.1) ∧ bits ((x::s).take s.length)≠[] ∧
      ∀ c p q,survey (jumps x s) c p q=survey D c p q := by
  simp only [recorded,ending]
  constructor
  · rintro ⟨balance,connected⟩
    obtain ⟨s,eq,end'⟩:=realize D x x (fun v => by rw [balance]) connected
    have ne : s≠[] := by rintro rfl; obtain ⟨y,m⟩:=active; rw [←eq] at m; simp [arcs] at m
    refine ⟨s,eq,end',fun u v m => flip (u,v) (eq ▸ m),?_,fun _ _ _ => by rw [eq]⟩
    cases s with
    | nil => contradiction
    | cons y l => simp [bits,List.take_succ_cons,List.replicate_succ]
  · rintro ⟨s,rfl,end',_⟩; constructor
    · ext v; have h:=degrees x s v; rw [end'] at h; exact Nat.add_right_cancel h
    · intro A m adj u v uv; exact connects x s A m adj u (endpoints x s u v uv).1

private theorem boundary (c : Bool) (m n : Nat) (u v : List Bool) :
    (List.replicate m c++(!c)::u <+: List.replicate n c++(!c)::v) ↔ m=n ∧ u <+: v := by
  induction m generalizing n with
  | zero => cases n <;> cases c <;> simp [List.replicate_succ,List.cons_prefix_cons]
  | succ m ih => cases n with
    | zero => cases c <;> simp [List.replicate_succ,List.cons_prefix_cons]
    | succ n => simp only [List.replicate_succ,List.cons_append,List.prefix_cons_inj,
                          Nat.succ.injEq,ih]

private theorem prefixCount (b : Bool) (m n : Nat) (tail : List Bool)
    (end' : tail = [] ∨ ∃ t, tail = (!b)::t) :
    (List.replicate m b <+: List.replicate n b++tail) ↔ m≤n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih => cases n with
    | zero => rcases end' with rfl|⟨t,rfl⟩ <;> cases b <;>
        simp [List.replicate_succ,List.cons_prefix_cons]
    | succ n => simp [List.replicate_succ,ih]

/-- **The offset test counts actual starts of the specified two-run factor.**
Start at a valid offset k in a run of bit c and length u plus one. The next
run has the opposite bit and length v plus one. After that run the tape
ends or begins again with c, as it does at the next boundary on a circular
tape. Reading p plus one copies of c followed by q plus one opposite copies
from that offset succeeds exactly when k plus p equals u and q is at most v.
This checks the expanded bits themselves, without assigning a spurious start
to either adjoining run when the requested pattern is too long.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
bit positions in words. The physical offset criterion is local. Proved here. -/
theorem physical (c : Bool) (p q k u v : ℕ) (atRun : k ≤ u) (tail : List Bool)
    (next : tail = [] ∨ ∃ t, tail = c::t) :
    (List.replicate (p+1) c++List.replicate (q+1) (!c) <+:
      List.replicate (u+1-k) c++(List.replicate (v+1) (!c)++tail)) ↔ k+p=u ∧ q≤v := by
  have f:=boundary c (p+1) (u+1-k) (List.replicate q (!c)) (List.replicate v (!c)++tail)
  rw [prefixCount (!c) q v tail (by simpa using next)] at f
  simpa only [List.replicate_succ (n:=q),List.replicate_succ (n:=v),List.cons_append,
    show p+1=u+1-k ↔ k+p=u by omega] using f

end RunBoundary
