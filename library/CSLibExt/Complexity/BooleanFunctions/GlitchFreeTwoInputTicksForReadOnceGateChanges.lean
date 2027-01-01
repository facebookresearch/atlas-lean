/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Bool.Basic
import Mathlib.Tactic

/-! # All-wire transitions between two assignments to a read-once Boolean formula -/

@[expose] public section
namespace CleanWires

/-- **Each leaf has specified old and new bits, and each binary gate has its own truth table.**
A leaf occurrence is a separate input. Two children of a gate share no leaves, even if the
subformulas have identical truth tables. Internal gates are evaluated after every physical
tick and their values are observed along with the root.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean gates. The
two-assignment wire experiment is local. Defined here. -/
inductive Tree
  | bit (initial final : Bool)
  | gate (op : Bool → Bool → Bool) (l r : Tree)

/-- **A physical configuration assigns one bit to every named leaf occurrence.**
For the fixed read-once formula a leaf has a single current bit, and both complete child
assignments are present at a gate. Distinct positions are not identified by their values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies circuit inputs. The
configuration convention is local. Defined here. -/
def State : Tree → Type
  | .bit .. => Bool
  | .gate _ l r => State l × State r

/-- **The initial assignment uses the old bit at every leaf.**
On a fixed formula the two disjoint child configurations are initialized simultaneously.
No gate value is an independently writable input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input bits. The
starting assignment is local. Defined here. -/
def start : (t : Tree) → State t
  | .bit a _ => a
  | .gate _ l r => (start l,start r)

/-- **The terminal assignment uses the new bit at every leaf.**
For a fixed formula take the specified final bits in both branches of each gate. A leaf
whose two specified values agree needs no physical update.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bit assignments. The
target assignment is local. Defined here. -/
def stop : (t : Tree) → State t
  | .bit _ b => b
  | .gate _ l r => (stop l,stop r)

/-- **An assignment determines the actual wire value of the subtree.**
For each physical configuration of the fixed formula, read a leaf directly or apply the
given gate to the two computed child values. No independent gate delay is included.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies evaluation. The wire
reading is local. Defined here. -/
def val : (t : Tree) → State t → Bool
  | .bit ..,x => x
  | .gate g l r,(x,y) => g (val l x) (val r y)

/-- **A changed Boolean reading contributes one unit.**
Compare two specified bits at a single wire. A repeated value costs zero, and a different
value costs one regardless of the direction of the change.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies bits. The
unit-change convention is local. Defined here. -/
private def d (a b : Bool) : ℕ := if a=b then 0 else 1

/-- **A single wire may only advance from its designated starting value to its goal.**
The old and new advertised bits specify the possible readings of this wire. Two successive
readings must both be advertised values, and if they differ their order must be old then new.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean readings.
The local transition convention is local. Defined here. -/
def ok (s t a b : Bool) := (a=s ∨ a=t) ∧ (b=s ∨ b=t) ∧ (a=b ∨ (a=s ∧ b=t))
private theorem st (a b : Bool) : ok a b a b := ⟨Or.inl rfl,Or.inr rfl,Or.inr ⟨rfl,rfl⟩⟩
private theorem flat {s t a : Bool} (h : a = s ∨ a = t) : ok s t a a := ⟨h,h,Or.inl rfl⟩

/-- **A truth table can forbid both intermediate readings between two child pairs.**
The two starting child bits and the two final child bits are supplied. The flag is set
precisely if both children change, the gate keeps its value, and both one-child
intermediate pairs would violate that constant value.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies binary truth tables.
The locking predicate is local. Defined here. -/
def lock (g : Bool → Bool → Bool) (a b x y : Bool) : Bool :=
  decide (a≠x ∧ b≠y ∧ g a b=g x y ∧ g x b≠g a b ∧ g a y≠g a b)

/-- **The number of locked forks of a read-once formula.**
Compare the given old and final assignments on the entire read-once tree. Count a gate
when both children change, the parent keeps its bit, and both one-child intermediate
configurations would make that parent show the opposite bit. Count all such gates, whether
or not their subtrees are nested.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gate tables. The
simultaneous-change count is local. Defined here. -/
def locks : Tree → ℕ
  | .bit .. => 0
  | .gate g l r => locks l + locks r + (if lock g (val l (start l)) (val r (start r))
    (val l (stop l)) (val r (stop r)) then 1 else 0)

/-- **A tick is legal if every wire either holds or changes from its old to its new value.**
For two physical configurations evaluate all subtree outputs. Only endpoint values of the
wire are permitted, and it cannot move back to its old value after changing. The tick's
width counts the differing input leaves, not the number of internal wires affected.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gate outputs. The
clean physical tick is local. Defined here. -/
def clean : (t : Tree) → State t → State t → Prop
  | .bit s t,a,b => ok s t a b
  | .gate g l r,(a,b),(u,v) => clean l a u ∧ clean r b v ∧ ok (val _ (start (.gate g l r)))
      (val _ (stop (.gate g l r))) (g (val l a) (val r b)) (g (val l u) (val r v))

/-- **Width counts how many physical input bits change in a single tick.**
On two configurations of one read-once formula, count changes in the two child rosters
separately. A simultaneous pair of changed leaves costs width two regardless of their depth.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies individual inputs.
The tick width is local. Defined here. -/
def width : (t : Tree) → State t → State t → ℕ
  | .bit ..,x,y => (fun a b : Bool => if a = b then 0 else 1) x y
  | .gate _ l r,(a,b),(u,v) => width l a u + width r b v

/-- **A schedule is a physical sequence of clean ticks with a fixed width limit.**
Start at its first configuration and end at its last. Its natural counter records how many
ticks changed exactly two leaves. A zero-width tick and an empty schedule are permitted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input changes. The
bounded wire schedule is local. Defined here. -/
inductive Run (t : Tree) (B : ℕ) : State t → State t → ℕ → Prop
  | nil (s) : Run t B s s 0
  | cons {a b c q} (valid : clean t a b) (cap : width t a b ≤ B) (tail : Run t B b c q) :
      Run t B a c ((if width t a b=2 then 1 else 0)+q)
private def paid : (t : Tree) → State t → ℕ
  | .bit ..,_ => 0
  | .gate g l r,(x,y) => paid l x + paid r y + (if lock g (val l (start l)) (val r (start r))
      (val l (stop l)) (val r (stop r)) then d (val l (start l)) (val l x) else 0)
private theorem localBill : ∀ (g : Bool → Bool → Bool) (s t u v a b c e : Bool),
    ok s u a c → ok t v b e → ok (g s t) (g u v) (g a b) (g c e) →
    2*(if lock g s t u v then d s c else 0) + d (g a b) (g c e) ≤
      2*(if lock g s t u v then d s a else 0) + d a c + d b e := by unfold ok; decide +kernel
private theorem rootOk {t : Tree} {a b : State t} (h : clean t a b) :
    ok (val t (start t)) (val t (stop t)) (val t a) (val t b) := by
  cases t with | bit => exact h | gate g l r => exact h.2.2
private theorem charge (t : Tree) (a b : State t) (h : clean t a b) :
    2*paid t b + d (val t a) (val t b) ≤ 2*paid t a + width t a b := by
  induction t with
  | bit => exact le_rfl
  | gate g l r il ir =>
    obtain ⟨x,y⟩:=a; obtain ⟨u,v⟩:=b
    obtain ⟨lh,rh,k⟩:=h; have lB:=il _ _ lh; have rB:=ir _ _ rh
    have v:=localBill g _ _ _ _ _ _ _ _ (rootOk lh) (rootOk rh) k
    dsimp only [paid,val,width]; omega
private theorem ends (t : Tree) : paid t (start t)=0 ∧ paid t (stop t)=locks t := by
  induction t with
  | bit => exact ⟨rfl,rfl⟩
  | gate g l r il ir =>
    dsimp only [paid,start,stop,locks]; rw [il.1,ir.1,il.2,ir.2]
    have h : ∀ (a b c e : Bool),
        (if lock g a b c e then d a a else 0)=0 ∧
        (if lock g a b c e then d a c else 0)=(if lock g a b c e then 1 else 0) := by
      intro a b c e; simp [lock,d]; split_ifs <;> grind
    have v:=h (val l (start l)) (val r (start r)) (val l (stop l)) (val r (stop r)); omega
private theorem lower {t : Tree} {B q : ℕ} {a b : State t} (p : Run t B a b q) (cap : B ≤ 2) :
    paid t b ≤ paid t a+q := by
  induction p with
  | nil => omega
  | cons h w _ ih => have bound:=charge _ _ _ h; split_ifs <;> omega


private inductive Path {X : Type*} (E : X → X → ℕ → Prop) : X → X → ℕ → Prop
  | nil (a) : Path E a a 0
  | cons {a b c j k} (edge : E a b j) (tail : Path E b c k) : Path E a c (j+k)
private theorem join {X : Type*} {E : X → X → ℕ → Prop} {a b c j k}
    (p : Path E a b j) (r : Path E b c k) : Path E a c (j+k) := by
  induction p with | nil => simpa using r | cons e _ ih => rw [Nat.add_assoc]; exact .cons e (ih r)
private theorem lift {X Y : Type*} {E : X → X → ℕ → Prop} {F : Y → Y → ℕ → Prop}
    (f : X → Y) (keep : ∀ a b j, E a b j → F (f a) (f b) j) {a b j} (p : Path E a b j) :
    Path F (f a) (f b) j := by
  induction p with | nil => exact .nil _ | cons e _ ih => exact .cons (keep _ _ _ e) ih
private def fee (w : ℕ) := if w=2 then 1 else 0
private def Edge (t : Tree) (a b : State t) (j : ℕ) := clean t a b ∧ width t a b ≤ 2 ∧
  j=fee (width t a b) ∧ (val t a≠val t b → width t a b=1)
private def Quiet (t : Tree) (v : Bool) (a b : State t) (j : ℕ) :=
  Edge t a b j ∧ val t a=v ∧ val t b=v
private theorem idle (t : Tree) (a : State t) : width t a a=0 := by
  induction t with
  | bit => change d (a : Bool) a = 0; exact ite_eq_left rfl
  | gate g l r il ir => obtain ⟨x,y⟩:=a; simp [width,il,ir]
private theorem ready (t : Tree) (a b : State t) (h : clean t a b) : clean t a a ∧ clean t b b := by
  induction t with
  | bit => exact ⟨flat h.1,flat h.2.1⟩
  | gate g l r il ir =>
    obtain ⟨x,y⟩:=a; obtain ⟨u,v⟩:=b; obtain ⟨h,k,z⟩:=h
    exact ⟨⟨(il _ _ h).1,(ir _ _ k).1,flat z.1⟩,⟨(il _ _ h).2,(ir _ _ k).2,flat z.2.1⟩⟩
private theorem boundary (t : Tree) : clean t (start t) (stop t) := by
  induction t with | bit => exact st .. | gate _ _ _ il ir => exact ⟨il,ir,st ..⟩
private theorem splitPath {t : Tree} {a b : State t} {q} (p : Path (Edge t) a b q)
    (hb : clean t b b) : ∃ x y j k, Path (Quiet t (val t a)) a x j ∧
    val t x=val t a ∧ val t y=val t b ∧ clean t x y ∧ width t x y=d (val t a) (val t b) ∧
    Path (Quiet t (val t b)) y b k ∧ j+k=q := by
  induction p with
  | nil => exact ⟨_,_,0,0,.nil _,rfl,rfl,hb,by simp [idle,d],.nil _,rfl⟩
  | @cons a u b j k h _ ih =>
    obtain ⟨x,y,l,r,pre,vx,vy,center,w,post,cost⟩:=ih hb
    by_cases eq : val t a=val t u
    · refine ⟨x,y,j+l,r,.cons ⟨h,rfl,eq.symm⟩ ?_,vx.trans eq.symm,vy,center,?_,post,by omega⟩
      · rw [eq]; exact pre
      · rw [eq,w]
    · have endval : val t b=val t u := by
        have ab:=rootOk h.1; have xy:=rootOk center; rw [vx,vy] at xy; unfold ok at ab xy; grind
      have wzero : width t x y=0 := by rw [w,←endval]; simp [d]
      refine ⟨a,u,0,k,.nil _,rfl,endval.symm,h.1,?_,?_,?_⟩
      · simp [d,eq,h.2.2.2 eq,endval]
      · rw [←cost]; apply join (by simpa [endval] using pre)
        have stay : Quiet t (val t b) x y 0 := ⟨⟨center,by omega,by simp [fee,wzero],by
          simp [vx,vy,endval]⟩,vx.trans endval.symm,vy⟩
        simpa only [Nat.zero_add] using Path.cons stay post
      · have z:=h.2.2.1; rw [h.2.2.2 eq] at z; simp [fee] at z; omega

private theorem wc {l r : Tree} {g : Bool → Bool → Bool} (x : State l) (y : State r) :
    val (.gate g l r) (x,y)=g (val l x) (val r y) := rfl
private theorem chooseOrder : ∀ (g : Bool → Bool → Bool) (a b c e : Bool),
    lock g a b c e=false →
      (ok (g a b) (g c e) (g a b) (g c b) ∧ ok (g a b) (g c e) (g c b) (g c e)) ∨
      (ok (g a b) (g c e) (g a b) (g a e) ∧ ok (g a b) (g c e) (g a e) (g c e)) := by
  unfold ok; decide +kernel
private theorem upper (t : Tree) : Path (Edge t) (start t) (stop t) (locks t) := by
  induction t with
  | bit a b =>
    have h : Edge (.bit a b) a b 0 := by
      cases a <;> cases b <;> simp [Edge,clean,val,ok,width,fee]
    exact Path.cons (j:=0) (k:=0) h (.nil _)
  | gate g l r il ir =>
    let T := Tree.gate g l r
    let a:=val l (start l); let b:=val r (start r); let c:=val l (stop l); let e:=val r (stop r)
    obtain ⟨x,u,i,j,lp,vx,vu,lh,lw,lq,lc⟩:=splitPath il (ready _ _ _ (boundary l)).2
    obtain ⟨y,v,k,m,rp,vy,vv,rh,rw',rq,rc⟩:=splitPath ir (ready _ _ _ (boundary r)).2
    have extendL {s h : State l} {z : State r} {w : Bool} {n : ℕ} (fz : clean r z z)
        (okv : g w (val r z)=g a b ∨ g w (val r z)=g c e) (p : Path (Quiet l w) s h n) :
        Path (Edge T) (s,z) (h,z) n := by
      apply lift (fun x => (x,z)) _ p; rintro s h n ⟨⟨cl,sz,fee',_⟩,vs,vh⟩
      have o := flat okv; rw [←vs] at o; rw [←vs] at vh
      refine ⟨⟨cl,fz,?_⟩,?_,?_,?_⟩
      · rw [vh]; exact o
      · change width l s h+width r z z≤2; rw [idle,add_zero]; exact sz
      · simpa only [T,width,idle,add_zero] using fee'
      · simp only [T,val,vh,ne_eq,not_true_eq_false,false_implies]
    have extendR {s h : State r} {z : State l} {w : Bool} {n : ℕ} (fz : clean l z z)
        (okv : g (val l z) w=g a b ∨ g (val l z) w=g c e) (p : Path (Quiet r w) s h n) :
        Path (Edge T) (z,s) (z,h) n := by
      apply lift (fun x => (z,x)) _ p; rintro s h n ⟨⟨cl,sz,fee',_⟩,vs,vh⟩
      have o := flat okv; rw [←vs] at o; rw [←vs] at vh
      refine ⟨⟨fz,cl,?_⟩,?_,?_,?_⟩
      · rw [vh]; exact o
      · change width l z z+width r s h≤2; rw [idle,zero_add]; exact sz
      · simpa only [T,width,idle,zero_add] using fee'
      · simp only [T,val,vh,ne_eq,not_true_eq_false,false_implies]
    have pre := join (extendL (ready _ _ _ (boundary r)).1 (Or.inl rfl) lp)
      (extendR (ready _ _ _ lh).1 (Or.inl (by rw [vx])) rp)
    have post := join (extendL (ready _ _ _ rh).2 (Or.inr (by rw [vv])) lq)
      (extendR (ready _ _ _ (boundary l)).2 (Or.inr rfl) rq)
    let flag:=lock g a b c e
    have mid : Path (Edge T) (x,y) (u,v) (if flag then 1 else 0) := by
      by_cases live : flag=true
      · have bits : a≠c ∧ b≠e ∧ g a b=g c e := by
          have h:=of_decide_eq_true (show decide _ = true from live); exact ⟨h.1,h.2.1,h.2.2.1⟩
        have hit : Edge T (x,y) (u,v) 1 := by
          have w : width T (x,y) (u,v)=2 := by
            change width l x u+width r y v=2; rw [lw,rw']
            change d a c + d b e = 2; simp [d,bits.1,bits.2.1]
          refine ⟨⟨lh,rh,?_⟩,by omega,by simp [fee,w],?_⟩
          · rw [vx,vu,vy,vv]; exact st ..
          · simp only [T,val,vx,vu,vy,vv]; exact fun bad => False.elim (bad bits.2.2)
        rw [live]; exact Path.cons (j:=1) (k:=0) hit (.nil _)
      · have hfalse : flag=false := Bool.eq_false_iff.mpr live
        have leftM {z : State r} (zz : clean r z z)
            (valid : ok (g a b) (g c e) (g a (val r z)) (g c (val r z))) :
            Edge T (x,z) (u,z) 0 := by
          have w : width T (x,z) (u,z)=d a c := by
            change width l x u+width r z z=_; rw [idle,add_zero,lw]
          refine ⟨⟨lh,zz,?_⟩,?_,?_,?_⟩
          · rw [vx,vu]; exact valid
          · rw [w]; unfold d; split_ifs <;> omega
          · rw [w]; unfold fee d; split_ifs <;> omega
          · change g (val l x) _≠g (val l u) _ → _; rw [vx,vu,w]; intro diff
            have ac : a≠c := fun same => diff (congrArg (fun i => g i (val r z)) same); simp [d,ac]
        have rightM {z : State l} (zz : clean l z z)
            (valid : ok (g a b) (g c e) (g (val l z) b) (g (val l z) e)) :
            Edge T (z,y) (z,v) 0 := by
          have w : width T (z,y) (z,v)=d b e := by
            change width l z z+width r y v=_; rw [idle,zero_add,rw']
          refine ⟨⟨zz,rh,?_⟩,?_,?_,?_⟩
          · rw [vy,vv]; exact valid
          · rw [w]; unfold d; split_ifs <;> omega
          · rw [w]; unfold fee d; split_ifs <;> omega
          · change g _ (val r y)≠g _ (val r v) → _; rw [vy,vv,w]; intro diff
            have be : b≠e := fun same => diff (congrArg (g (val l z)) same); simp [d,be]
        rw [hfalse]; rcases chooseOrder g a b c e hfalse with h|h
        · exact Path.cons (j:=0) (k:=0) (leftM (ready _ _ _ rh).1 (by rw [vy]; exact h.1))
            (.cons (rightM (ready _ _ _ lh).2 (by rw [vu]; exact h.2)) (.nil _))
        · exact Path.cons (j:=0) (k:=0) (rightM (ready _ _ _ lh).1 (by rw [vx]; exact h.1))
            (.cons (leftM (ready _ _ _ rh).2 (by rw [vv]; exact h.2)) (.nil _))
    have path:=join (join pre mid) post
    change Path (Edge T) (start l,start r) (stop l,stop r)
      (locks l + locks r + (if flag then 1 else 0))
    rw [←lc,←rc]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path

/-- **Width-two schedules exist, and their least number of double ticks is the locked-fork count.**
On any finite read-once binary formula fix both leaf assignments and demand clean readings
on every wire. One schedule of width at most two attains the locked-fork count of double
ticks, and no schedule of that width can use fewer. A width-one schedule exists precisely
when the count vanishes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, pp. 101–102 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies gates. The exact
clean transition schedule is local. Proved here. -/
theorem optimum (t : Tree) : Run t 2 (start t) (stop t) (locks t) ∧
    (∀ q, Run t 2 (start t) (stop t) q → locks t≤q) ∧
    ((∃ q, Run t 1 (start t) (stop t) q) ↔ locks t=0) := by
  have realize {a b q} (p : Path (Edge t) a b q) : Run t 2 a b q := by
    induction p with | nil => exact .nil _ | cons e _ ih => rw [e.2.2.1]; exact .cons e.1 e.2.1 ih
  have top:=realize (upper t)
  have low {a b q} (p : Run t 2 a b q) (zero : q=0) : Run t 1 a b q := by
    induction p with
    | nil => exact .nil _
    | cons h cap _ ih =>
      split_ifs at zero with eq
      · omega
      · exact .cons h (by omega) (ih (by omega))
  refine ⟨top,fun q p => by simpa [(ends t).1,(ends t).2] using lower p (by decide),?_,?_⟩
  · rintro ⟨q,p⟩; have z : ∀ {a b q}, Run t 1 a b q → q=0 := by
      intro a b q r; induction r with | nil => rfl | cons h w _ ih => split_ifs <;> omega
    have b:=lower p (by decide); rw [(ends t).1,(ends t).2,z p] at b; omega
  · exact fun eq => ⟨_,low top eq⟩

end CleanWires
