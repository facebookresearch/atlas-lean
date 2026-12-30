/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import MathlibExt.GroupTheory.SignedWordExponents

/-!
# Systems of word equations with involution

The involution of a signed alphabet reverses a word and changes all its signs. A variable
ranges over arbitrary words, including the empty word. Equality is literal, without cancellation.
-/

@[expose] public section

set_option autoImplicit false

namespace SignedWordSystem

abbrev Word (A : Type) := List (A × Bool)
abbrev Side (A V : Type) := Word (A ⊕ V)
abbrev System (A V : Type) := List (Side A V × Side A V)

variable {A V : Type}

def orient (b : Bool) (w : Word A) : Word A := bif b then w else FreeGroup.invRev w

def read (σ : V → Word A) (x : (A ⊕ V) × Bool) : Word A :=
  Sum.elim (fun a => [(a, x.2)]) (fun i => orient x.2 (σ i)) x.1

def eval (σ : V → Word A) (w : Side A V) : Word A := w.flatMap (read σ)

def Solves (σ : V → Word A) (S : System A V) : Prop :=
  ∀ e ∈ S, eval σ e.1 = eval σ e.2

def Good (σ : V → Word A) (S : System A V) : Prop :=
  ∀ e ∈ S, eval σ e.1 = eval σ e.2 ∧ FreeGroup.IsReduced (eval σ e.1)

def size (S : System A V) : ℕ :=
  (S.map fun e => 1 + e.1.length + e.2.length).sum

/-- Rows and variable occurrences, irrespective of the number of constant letters. -/
def width (S : System A V) : ℕ :=
  (S.map fun e => 1 + (e.1 ++ e.2).countP fun x => x.1.isRight).sum

def Small (S : System A V) (b : ℕ) : Prop :=
  ∃ τ, Solves τ S ∧ ∀ i, (τ i).length ≤ b

theorem Small.mono {S : System A V} {b c : ℕ} (hs : Small S b) (h : b ≤ c) : Small S c := by
  obtain ⟨σ, hσ, hb⟩ := hs
  exact ⟨σ, hσ, fun i => (hb i).trans h⟩

theorem width_le_size (S : System A V) : width S ≤ size S := by
  induction S with
  | nil => exact le_rfl
  | cons e S ih =>
    have h := List.countP_le_length (p := fun x : (A ⊕ V) × Bool => x.1.isRight) (l := e.1 ++ e.2)
    rw [List.length_append] at h
    simp only [size, width, List.map_cons, List.sum_cons] at ih ⊢
    omega

def Separated (σ : V → Word A) (S : System A V) : Prop :=
  ∀ e ∈ S, eval σ e.1 = eval σ e.2 ∧ (eval σ e.1).IsChain fun x y => x.1 ≠ y.1

variable {B : Type}

/-- Letter substitution, extended to the free monoid with involution. -/
def expand (d : A → Word B) (w : Word A) : Word B :=
  w.flatMap fun x => orient x.2 (d x.1)

theorem expand_append (d : A → Word B) (u v : Word A) :
    expand d (u ++ v) = expand d u ++ expand d v := List.flatMap_append

theorem expand_orient (d : A → Word B) (b : Bool) (w : Word A) :
    expand d (orient b w) = orient b (expand d w) := by
  cases b with
  | true => rfl
  | false =>
    change expand d (FreeGroup.invRev w) = FreeGroup.invRev (expand d w)
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [FreeGroup.invRev_cons, expand_append, ih,
        show expand d (x :: w) = expand d [x] ++ expand d w from expand_append d [x] w,
        FreeGroup.invRev_append]
      obtain ⟨a, b⟩ := x
      have h : FreeGroup.invRev [(a, b)] = [(a, !b)] := rfl
      rw [h]
      cases b <;> simp [expand, orient]

theorem expand_length (d : A → Word B) (w : Word A) {r : ℕ} (hd : ∀ a, (d a).length ≤ r) :
    (expand d w).length ≤ r * w.length := by
  induction w with
  | nil => simp [expand]
  | cons x w ih =>
    obtain ⟨a,b⟩ := x
    change (orient b (d a) ++ expand d w).length ≤ _
    rw [List.length_append, List.length_cons, Nat.mul_succ, add_comm]
    exact Nat.add_le_add ih (by cases b <;> simpa [orient] using hd a)

def Agrees (f : ℕ → ℕ) (L : List ℕ) : Prop :=
  f 1 = 1 ∧ ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L → f (x+y) = f x + f y

theorem Agrees.subset {f : ℕ → ℕ} {L K : List ℕ} (h : Agrees f L) (hs : K ⊆ L) : Agrees f K :=
  ⟨h.1, fun x hx y hy hxy => h.2 x (hs hx) y (hs hy) (hs hxy)⟩

theorem Agrees.left {f : ℕ → ℕ} {L K : List ℕ} (h : Agrees f (L ++ K)) : Agrees f L :=
  h.subset (fun _ hx => List.mem_append_left _ hx)

theorem Agrees.right {f : ℕ → ℕ} {L K : List ℕ} (h : Agrees f (L ++ K)) : Agrees f K :=
  h.subset (fun _ hx => List.mem_append_right _ hx)

/-- Concatenating coded words can merge just their two boundary tokens. -/
def Junction (decode : (ℕ → ℕ) → B → Word A) (u v w : Word B) : Prop :=
  w = u ++ v ∨ ∃ l a b r c, ∃ L : List ℕ, u = l ++ [a] ∧ v = b :: r ∧ w = l ++ c :: r ∧
    L.length ≤ 3 ∧ ∀ f, Agrees f L → expand (decode f) [c] = expand (decode f) [a,b]

structure Packing (A B : Type) where
  code : Word A → Word B
  decode : (ℕ → ℕ) → B → Word A
  empty : code [] = []
  len : ∀ u, (code u).length ≤ u.length
  rev : ∀ u, code (FreeGroup.invRev u) = FreeGroup.invRev (code u)
  atom : ∀ x f, f 1 = 1 → expand (decode f) (code [x]) = [x]
  join : ∀ u v, Junction decode (code u) (code v) (code (u ++ v))

def constTok (a : A × Bool) : (A ⊕ V) × Bool := (.inl a.1, a.2)

def vars (s : Side A V) := s.countP fun x => x.1.isRight

theorem vars_append (u v : Side A V) : vars (u ++ v) = vars u + vars v := List.countP_append

theorem eval_append (σ : V → Word A) (u v : Side A V) :
    eval σ (u ++ v) = eval σ u ++ eval σ v := List.flatMap_append

theorem eval_const (σ : V → Word A) (x : A × Bool) (w : Side A V) :
    eval σ (constTok x :: w) = x :: eval σ w := rfl

theorem eval_last (σ : V → Word A) (x : A × Bool) (w : Side A V) :
    eval σ (w ++ [constTok x]) = eval σ w ++ [x] := eval_append σ _ _

theorem eval_rev (σ : V → Word A) (w : Side A V) :
    eval σ (FreeGroup.invRev w) = FreeGroup.invRev (eval σ w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [FreeGroup.invRev_cons, eval_append, ih,
      show eval σ (x :: w) = eval σ [x] ++ eval σ w from eval_append σ [x] w,
      FreeGroup.invRev_append]
    obtain ⟨a|i,b⟩ := x
    · rfl
    · have he : FreeGroup.invRev [(Sum.inr i, b)] = [((Sum.inr i : A ⊕ V), !b)] := rfl
      rw [he]
      cases b <;> simp [eval, read, orient]

def Front (p : Side A V) : Prop := p = [] ∨ ∃ a s, p = constTok a :: s

def Back (p : Side A V) : Prop := p = [] ∨ ∃ a s, p = s ++ [constTok a]

theorem Front.append {p q : Side A V} (hp : Front p) (hq : Front q) : Front (p ++ q) := by
  rcases hp with rfl | ⟨a,s,rfl⟩
  · simpa using hq
  · exact .inr ⟨a,s ++ q,rfl⟩

theorem Back.append {p q : Side A V} (hp : Back p) (hq : Back q) : Back (p ++ q) := by
  rcases hq with rfl | ⟨a,s,rfl⟩
  · simpa using hp
  · exact .inr ⟨a,p ++ s,(List.append_assoc ..).symm⟩

theorem Front.strip {p q : Side A V} (h : Front (p ++ q)) : Front p := by
  cases p with
  | nil => exact .inl rfl
  | cons x p =>
    rcases h with h | ⟨a,s,h⟩
    · simp at h
    · exact .inr ⟨a,p,by rw [(List.cons.inj h).1]⟩

theorem Back.strip {p q : Side A V} (h : Back (p ++ q)) : Back q := by
  induction q using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton q a _ =>
    rw [← List.append_assoc] at h
    rcases h with h | ⟨b,s,h⟩
    · simp at h
    · have he := congrArg List.getLast? h
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
        at he
      exact .inr ⟨b,q,by rw [he]⟩

private theorem exposeLeft {τ : V → Word B} {p : Side B V} {b : B × Bool} {r : Word B}
    (h : Front p) (he : eval τ p = b :: r) : ∃ v, p = constTok b :: v ∧ eval τ v = r := by
  rcases h with rfl | ⟨a,v,rfl⟩
  · contradiction
  rw [eval_const] at he
  exact ⟨v, by rw [(List.cons.inj he).1], (List.cons.inj he).2⟩

private theorem exposeRight {τ : V → Word B} {p : Side B V} {a : B × Bool} {l : Word B}
    (h : Back p) (he : eval τ p = l ++ [a]) : ∃ u, p = u ++ [constTok a] ∧ eval τ u = l := by
  rcases h with rfl | ⟨b,u,rfl⟩
  · simp [eval] at he
  rw [eval_last] at he
  have hab := congrArg List.getLast? he
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq]
    at hab
  subst b
  exact ⟨u, rfl, List.append_cancel_right he⟩

/-- An implementation of a junction on patterns whose endpoints are exposed. -/
theorem stitch {d : (ℕ → ℕ) → B → Word A} {τ : V → Word B} {u v : Side B V} {w : Word B}
    (fu : Front u) (bu : Back u) (fv : Front v) (bv : Back v)
    (hj : Junction d (eval τ u) (eval τ v) w) :
    ∃ p : Side B V, ∃ L : List ℕ, Front p ∧ Back p ∧ eval τ p = w ∧
      vars p = vars u + vars v ∧ p.length ≤ u.length + v.length ∧ L.length ≤ 3 ∧
      ∀ f, Agrees f L → ∀ δ : V → Word B,
        expand (d f) (eval δ p) = expand (d f) (eval δ u) ++ expand (d f) (eval δ v) := by
  rcases hj with rfl | ⟨l,a,b,r,c,L,hu,hv,rfl,hl,hj⟩
  · exact ⟨u ++ v, [], fu.append fv, bu.append bv, eval_append .., vars_append ..,
      (List.length_append ..).le, by decide, fun f _ δ => by rw [eval_append, expand_append]⟩
  obtain ⟨p,rfl,hp⟩ := exposeRight bu hu
  obtain ⟨q,rfl,hq⟩ := exposeLeft fv hv
  change Back ([constTok b] ++ q) at bv
  have bp : Back (p ++ [constTok c]) := .inr ⟨c, p, rfl⟩
  refine ⟨p ++ ([constTok c] ++ q), L, fu.strip.append (.inr ⟨c,q,rfl⟩),
    by rw [← List.append_assoc]; exact bp.append bv.strip, ?_, ?_, ?_, hl, ?_⟩
  · rw [List.singleton_append, eval_append, eval_const, hp, hq]
  · simp [vars, constTok, List.countP_append]
  · simp
  · intro f hf δ
    rw [eval_append, eval_append, eval_last, show eval δ (constTok b :: q) =
      [b] ++ eval δ q from rfl, expand_append, expand_append, show eval δ [constTok c] = [c]
        from rfl, hj f hf, show [a,b] = [a] ++ [b] from rfl, expand_append, expand_append,
      expand_append]
    simp only [List.append_assoc]

namespace Packing

variable (P : Packing A B) (σ : V → Word A)

structure Frames (P : Packing A B) (σ : V → Word A) where
  frame : V → Side B V
  mid : V → Word B
  shorter : ∀ i, (mid i).length ≤ (σ i).length - 1
  show_code : ∀ i, eval mid (frame i) = P.code (σ i)
  inside : ∀ i b, Front (orient b (frame i)) ∧ Back (orient b (frame i)) ∧
    (orient b (frame i)).length ≤ 3 ∧ vars (orient b (frame i)) ≤ 1
  bound : ∀ i (δ : V → Word B), (eval δ (frame i)).length ≤ (δ i).length + 2

theorem frames : Nonempty (Frames P σ) := by
  have aux (i : V) : ∃ (p : Side B V) (w : Word B),
      w.length ≤ (σ i).length - 1 ∧ (∀ τ : V → Word B, τ i = w → eval τ p = P.code (σ i)) ∧
      (∀ b, Front (orient b p) ∧ Back (orient b p) ∧ (orient b p).length ≤ 3 ∧
        vars (orient b p) ≤ 1) ∧ ∀ δ : V → Word B, (eval δ p).length ≤ (δ i).length + 2 := by
    have h := P.len (σ i)
    generalize P.code (σ i) = u at h ⊢
    cases u with
    | nil => exact ⟨[], [], Nat.zero_le _, fun _ _ => rfl, fun b => by
        cases b <;> exact ⟨.inl rfl, .inl rfl, Nat.zero_le _, Nat.zero_le _⟩,
        fun _ => Nat.zero_le _⟩
    | cons a t =>
      induction t using List.reverseRecOn with
      | nil =>
        obtain ⟨a,c⟩ := a
        refine ⟨[constTok (a,c)], [], Nat.zero_le _, fun _ _ => rfl, fun b => ?_, fun δ => ?_⟩
        · cases b
          · exact ⟨.inr ⟨(a,!c),[],rfl⟩,.inr ⟨(a,!c),[],rfl⟩, by simp [orient], le_rfl.trans
              (Nat.zero_le _)⟩
          · exact ⟨.inr ⟨(a,c),[],rfl⟩,.inr ⟨(a,c),[],rfl⟩, by simp [orient], Nat.zero_le _⟩
        · simp [eval, read, constTok]
      | append_singleton u z _ =>
        obtain ⟨a,c⟩ := a
        obtain ⟨z,e⟩ := z
        refine ⟨[constTok (a,c), (.inr i,true), constTok (z,e)],u, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons, List.length_append, List.length_nil] at h; omega
        · intro τ hτ
          simp [eval, read, constTok, orient, hτ]
        · intro b
          cases b
          · exact ⟨.inr ⟨(z,!e),[⟨.inr i,false⟩,constTok (a,!c)],rfl⟩,
              .inr ⟨(a,!c),[constTok (z,!e),⟨.inr i,false⟩],rfl⟩, le_rfl, le_rfl⟩
          · exact ⟨.inr ⟨(a,c),[⟨.inr i,true⟩,constTok (z,e)],rfl⟩,
              .inr ⟨(z,e),[constTok (a,c),⟨.inr i,true⟩],rfl⟩, le_rfl, le_rfl⟩
        · intro δ
          simp [eval, read, constTok, orient]
  choose p w hw he hi hb using aux
  exact ⟨⟨p,w,hw,fun i => he i w rfl,hi,hb⟩⟩

variable {P σ} (F : Frames P σ)

def Frames.restore (F : Frames P σ) (f : ℕ → ℕ) (δ : V → Word B) : V → Word A :=
  fun i => expand (P.decode f) (eval δ (F.frame i))

def Renders (w : Side A V) (k : ℕ) : Prop :=
  ∃ p : Side B V, ∃ L : List ℕ, Front p ∧ Back p ∧ eval F.mid p = P.code (eval σ w) ∧
    vars p ≤ vars w ∧ p.length ≤ k ∧ L.length + 3 ≤ 3 * w.length ∧
    ∀ f, Agrees f L → ∀ δ, expand (P.decode f) (eval δ p) = eval (F.restore f δ) w

theorem renders_atom (x : (A ⊕ V) × Bool) : Renders F [x] (1 + 2 * vars [x]) := by
  obtain ⟨a|i,b⟩ := x
  · have h : (P.code [(a,b)]).length ≤ 1 := P.len _
    have hcode : ∃ c, P.code [(a,b)] = [c] := by
      have hne := P.atom (a,b) id rfl
      cases he : P.code [(a,b)] with
      | nil => simp [he, expand] at hne
      | cons c t =>
        rw [he, List.length_cons] at h
        have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨c,by rw [ht]⟩
    obtain ⟨c,hc⟩ := hcode
    refine ⟨[constTok c], [], .inr ⟨c,[],rfl⟩, .inr ⟨c,[],rfl⟩, hc.symm, le_rfl, le_rfl,
      le_rfl, fun f hf δ => ?_⟩
    have := P.atom (a,b) f hf.1
    rw [hc] at this
    exact this
  · obtain ⟨ha,hb,hc,hd⟩ := F.inside i b
    refine ⟨orient b (F.frame i), [], ha,hb, ?_,hd,hc,le_rfl,fun f _ δ => ?_⟩
    · change eval F.mid (orient b (F.frame i)) = P.code (orient b (σ i) ++ [])
      rw [List.append_nil]
      cases b
      · exact (eval_rev _ _).trans
          ((congrArg FreeGroup.invRev (F.show_code i)).trans (P.rev _).symm)
      · exact F.show_code i
    · change _ = orient b (F.restore f δ i) ++ []
      rw [List.append_nil]
      cases b
      · change expand _ (eval _ (FreeGroup.invRev _)) = _
        rw [eval_rev]
        exact expand_orient _ false _
      · rfl

theorem Renders.append {u v : Side A V} {k j : ℕ} (hu : Renders F u k) (hv : Renders F v j) :
    Renders F (u ++ v) (k + j) := by
  obtain ⟨p,K,fp,bp,hp,vp,lp,lk,rp⟩ := hu
  obtain ⟨q,L,fq,bq,hq,vq,lq,ll,rq⟩ := hv
  have hj := P.join (eval σ u) (eval σ v)
  rw [← hp, ← hq, ← eval_append] at hj
  obtain ⟨r,M,fr,br,hr,vr,lr,lm,rr⟩ := stitch fp bp fq bq hj
  refine ⟨r,K ++ L ++ M,fr,br,hr,?_,by omega,?_,fun f hf δ => ?_⟩
  · rw [vr, vars_append]; omega
  · simp only [List.length_append]; omega
  · rw [rr f hf.right, rp f hf.left.left, rq f hf.left.right, eval_append]

private theorem const_eval (δ : V → Word B) (w : Word B) :
    eval δ (w.map constTok) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, eval_const, ih]

private theorem render_two (x y : A × Bool) :
    Renders F [constTok x, constTok y] (P.code [x,y]).length := by
  let q := P.code [x,y]
  have front : Front (q.map (constTok (V := V))) := by
    cases q with
    | nil => exact .inl rfl
    | cons a w => exact .inr ⟨a,_,rfl⟩
  have back : Back (q.map (constTok (V := V))) := by
    induction q using List.reverseRecOn with
    | nil => exact .inl rfl
    | append_singleton w a _ => exact .inr ⟨a,_,List.map_append⟩
  have hv : vars (q.map (constTok (V := V))) = 0 := by
    induction q with
    | nil => rfl
    | cons a w ih => simp [vars, constTok]
  suffices ∃ L : List ℕ, L.length ≤ 3 ∧
      ∀ f, Agrees f L → expand (P.decode f) (P.code [x,y]) = [x,y] by
    obtain ⟨L,hL,h⟩ := this
    refine ⟨q.map constTok,L,front,back,const_eval _ _,hv.le,by simp [q],
      by simp; omega,fun f hf δ => ?_⟩
    rw [const_eval]; exact h f hf
  have hj : Junction P.decode (P.code [x]) (P.code [y]) (P.code [x,y]) := P.join [x] [y]
  rcases hj with h | ⟨l,a,b,r,c,L,hx,hy,hc,hL,h⟩
  · exact ⟨[],by decide,fun f hf => by rw [h,expand_append,P.atom _ _ hf.1,P.atom _ _ hf.1]; rfl⟩
  refine ⟨L,hL,fun f hf => ?_⟩
  rw [hc,show c :: r = [c] ++ r from rfl,expand_append,expand_append,h f hf,
    show [a,b] = [a] ++ [b] from rfl,expand_append]
  have ax := P.atom x f hf.1
  have ay := P.atom y f hf.1
  rw [hx,expand_append] at ax
  rw [hy,show b :: r = [b] ++ r from rfl,expand_append] at ay
  rw [List.append_assoc,ay,← List.append_assoc,ax]
  rfl

variable (P)

def price : Side A V → ℕ
  | [] => 0
  | (.inl a,b) :: (.inl c,d) :: w => (P.code [(a,b),(c,d)]).length + price w
  | x :: w => 1 + 2 * vars [x] + price w

theorem price_le (w : Side A V) : P.price w ≤ w.length + 2 * vars w := by
  induction w using price.induct with
  | case1 => exact le_rfl
  | case2 a b c d w ih =>
    have h := P.len [(a,b),(c,d)]
    simp only [price, List.length_cons, List.length_nil] at h ⊢
    simp [vars] at ih ⊢; omega
  | case3 x w h ih =>
    rw [price, List.length_cons, show vars (x :: w) = vars [x] + vars w from vars_append [x] w]
    · omega
    · exact h

variable {P}

private theorem render_nonempty (w : Side A V) (h : w ≠ []) : Renders F w (P.price w) := by
  induction w using price.induct with
  | case1 => contradiction
  | case2 a b c d w ih =>
    rw [price]
    have hr := render_two F (a,b) (c,d)
    by_cases hw : w = []
    · subst w; rw [price,Nat.add_zero]; exact hr
    · exact Renders.append F hr (ih hw)
  | case3 x w he ih =>
    rw [price]
    · by_cases hw : w = []
      · subst w; rw [price,Nat.add_zero]; exact renders_atom F x
      · exact Renders.append F (renders_atom F x) (ih hw)
    · exact he

private theorem render_side (w : Side A V) : ∃ p : Side B V, ∃ L : List ℕ,
    eval F.mid p = P.code (eval σ w) ∧ vars p ≤ vars w ∧ p.length ≤ P.price w ∧
    L.length ≤ 3 * w.length ∧ ∀ f, Agrees f L → ∀ δ,
      expand (P.decode f) (eval δ p) = eval (F.restore f δ) w := by
  by_cases h : w = []
  · subst w
    exact ⟨[], [], P.empty.symm, le_rfl, le_rfl, le_rfl, fun _ _ _ => rfl⟩
  obtain ⟨p,L,_,_,hp,hv,hl,hL,ht⟩ := render_nonempty F w h
  exact ⟨p,L,hp,hv,hl,by omega,ht⟩

variable (P)

def total (S : System A V) : ℕ := (S.map fun e => 1 + P.price e.1 + P.price e.2).sum

theorem total_le (S : System A V) : P.total S ≤ size S + 2 * width S := by
  induction S with
  | nil => exact le_rfl
  | cons e S ih =>
    have hx := P.price_le e.1
    have hy := P.price_le e.2
    simp only [size, total, width, List.map_cons, List.sum_cons, List.countP_append, vars]
      at hx hy ih ⊢
    omega

variable {P}

theorem render_system (S : System A V) : ∃ T : System B V, ∃ L : List ℕ,
    width T ≤ width S ∧ size T ≤ P.total S ∧ L.length ≤ 3 * size S ∧
    (∀ e ∈ T, ∃ a ∈ S, eval F.mid e.1 = P.code (eval σ a.1) ∧
      eval F.mid e.2 = P.code (eval σ a.2)) ∧
    ∀ f, Agrees f L → ∀ δ, Solves δ T → Solves (F.restore f δ) S := by
  induction S with
  | nil => exact ⟨[], [], le_rfl, le_rfl, le_rfl, by simp, by simp [Solves]⟩
  | cons e S ih =>
    obtain ⟨T,L,hw,hs,hl,he,hd⟩ := ih
    obtain ⟨p,K,hp,hv,hc,hk,ht⟩ := render_side F e.1
    obtain ⟨q,M,hq,hu,hy,hm,hr⟩ := render_side F e.2
    refine ⟨(p,q)::T,K ++ M ++ L,?_,?_,?_,?_,?_⟩
    · simp only [width, List.map_cons, List.sum_cons, List.countP_append, vars] at hv hu hw ⊢
      omega
    · simp only [size,total,List.map_cons,List.sum_cons] at hs ⊢; omega
    · simp only [size,List.map_cons,List.sum_cons,List.length_append] at hl ⊢; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨e,List.mem_cons_self,hp,hq⟩
      · obtain ⟨z,hz,h⟩ := he a ha
        exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
    · intro f hf δ h
      simp only [Solves,List.forall_mem_cons] at h ⊢
      exact ⟨by rw [← ht f hf.left.left,← hr f hf.left.right,h.1], hd f hf.right δ h.2⟩

variable (P σ)

theorem run (S : System A V) : ∃ (T : System B V) (τ : V → Word B) (L : List ℕ),
    width T ≤ width S ∧ size T ≤ P.total S ∧ L.length ≤ 3 * size S ∧
    (∀ i, (τ i).length ≤ (σ i).length - 1) ∧
    (∀ e ∈ T, ∃ a ∈ S, eval τ e.1 = P.code (eval σ a.1) ∧ eval τ e.2 = P.code (eval σ a.2)) ∧
    ∀ f, Agrees f L → ∀ c, (∀ a, (P.decode f a).length ≤ c) →
      ∀ b, Small T b → Small S (c * (b + 2)) := by
  obtain ⟨F⟩ := P.frames σ
  obtain ⟨T,L,hw,hs,hl,he,hd⟩ := render_system F S
  refine ⟨T,F.mid,L,hw,hs,hl,F.shorter,he,fun f hf c hc b hb => ?_⟩
  obtain ⟨δ,hδ,hb⟩ := hb
  refine ⟨F.restore f δ,hd f hf δ hδ, fun i => (expand_length _ _ hc).trans ?_⟩
  exact Nat.mul_le_mul_left c ((F.bound i δ).trans (Nat.add_le_add_right (hb i) 2))

end Packing

end SignedWordSystem
