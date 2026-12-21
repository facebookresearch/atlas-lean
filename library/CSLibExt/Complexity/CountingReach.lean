/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Read-once certificates for directed nonreachability

The schedule is fixed by the number of vertices and the target. For each candidate at the next
radius, sweep all previous-radius endpoints in order. A flag can claim an endpoint only by
exhibiting a bounded walk. Matching the previously verified count forces the sweep to be complete.
Neither the reachable sets nor a list of already checked vertices is stored by the verifier.
-/

@[expose] public section

namespace Cslib.Complexity.CountingReach

open Relation Finset Fin.NatCast
variable {n : ℕ}
private abbrev V (n : ℕ) := Fin n
private abbrev Count (n : ℕ) := Fin (n+1)
private abbrev Token (n : ℕ) := Option (Fin n)

private inductive Op (n : ℕ)
  | choose | hop | finish (u v : Fin n) | close | commit | deny
-- Deny, unlike close, requires that the just-certified next-radius bit be false.
private structure Reg (n : ℕ) where
  old : Count n
  next : Count n
  seen : Count n
  hit : Bool
  cursor : Option (Fin n)
  deriving DecidableEq
private def reg (a b k : Count n) (h : Bool) (p : Option (Fin n) := none) : Reg n := ⟨a,b,k,h,p⟩
private def adj (E : Fin n → Fin n → Bool) (u v : Fin n) := (u == v) || E u v
private def step (E : Fin n → Fin n → Bool) (s : Fin n) (r : Reg n) (x : Token n) :
    Op n → Option (Reg n)
  | .choose => some {r with cursor := x.map (fun _ => s)}
  | .hop => match r.cursor with
    | none => some r
    | some u => let v := x.getD u
                if adj E u v then some {r with cursor := some v} else none
  | .finish u v => match r.cursor with
    | none => some r
    | some j => if j = u then some (reg r.old r.next (r.seen+1) (r.hit || adj E u v)) else none
  | .close => if r.seen = r.old then some (reg r.old (r.next + if r.hit then 1 else 0) 0 false)
              else none
  | .commit => some (reg r.next 0 0 false)
  | .deny => if r.seen = r.old ∧ r.hit = false then some (reg r.old r.next 0 false) else none

private def run (E : Fin n → Fin n → Bool) (s : Fin n) :
    List (Op n) → List (Token n) → Reg n → Option (Reg n)
  | [], [], r => some r
  | i::p, x::w, r => (step E s r x i).bind (run E s p w)
  | _, _, _ => none

private def entry (d : ℕ) (u v : Fin n) : List (Op n) :=
  .choose :: (List.replicate d .hop ++ [.finish u v])
private def sweep (d : ℕ) (v : Fin n) (us : List (Fin n)) := us.flatMap (fun u => entry d u v)
private def rows (d : ℕ) (vs : List (Fin n)) :=
  vs.flatMap fun v => sweep d v (List.finRange n) ++ [.close]
private def levels (n : ℕ) : ℕ → List (Op n)
  | 0 => []
  | d+1 => levels n d ++ rows d (List.finRange n) ++ [.commit]
private def code (t : Fin n) := levels n n ++ sweep n t (List.finRange n) ++ [.deny]

/-- **A read-once verifier for the absence of a directed path.**
For a Boolean adjacency matrix on $n$ labelled vertices and source and target vertices, the
verifier consumes a stream over $n+1$ symbols. Each instruction consumes one symbol, including
dummy symbols at deterministic instructions. Path blocks use stuttering to pad to their radius.
Missing or surplus symbols reject. The graph is a read-only indexed input, not part of the
workspace; the nested sweep schedule is independent of both graph edges and certificate data.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.4.2, Theorem 4.18 and proof, pp. 87–88,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies directed nonreachability by inductive counting in logarithmic workspace.
The fixed schedule, stuttering path padding and exact stream-consumption conventions are
defined here. -/
@[no_expose] def verify (E : Fin n → Fin n → Bool) (s t : Fin n)
    (w : List (Option (Fin n))) : Bool :=
  (run E s (code t) w (reg 1 0 0 false)).isSome

variable (E : Fin n → Fin n → Bool) (s : Fin n)
private def Can : List (Op n) → Reg n → Reg n → Prop
  | [], a, b => a = b
  | i::p, a, b => ∃ x m, step E s a x i = some m ∧ Can p m b
private theorem realized (p : List (Op n)) (a b : Reg n) :
    Can E s p a b ↔ ∃ w, run E s p w a = some b := by
  induction p generalizing a with
  | nil => constructor
           · rintro rfl; exact ⟨[],rfl⟩
           · rintro ⟨_ | ⟨_,_⟩,h⟩
             · exact Option.some.inj h
             · contradiction
  | cons i p ih =>
    constructor
    · rintro ⟨x,m,h,ok⟩; obtain ⟨w,hw⟩ := (ih m).mp ok; exact ⟨x::w,by simp [run,h,hw]⟩
    · rintro ⟨_ | ⟨x,w⟩,h⟩
      · contradiction
      · cases eq : step E s a x i with
        | none => simp [run,eq] at h
        | some m => exact ⟨x,m,eq,(ih m).mpr ⟨w,by simpa [run,eq] using h⟩⟩
private theorem can_append (p q : List (Op n)) (a b : Reg n) :
    Can E s (p++q) a b ↔ ∃ m, Can E s p a m ∧ Can E s q m b := by
  induction p generalizing a with
  | nil => simp [Can]
  | cons i p ih => simp only [List.cons_append,Can,ih]; grind

-- Mathematical reachable sets are used in the proof, never in the code above.
private abbrev Padded (a b : Option (Fin n)) := match a,b with
  | none,none => True
  | some u,some v => adj E u v = true
  | _,_ => False
private noncomputable def C (d : ℕ) : Finset (Fin n) :=
  open Classical in univ.filter (fun u => RelatesInSteps (Padded E) (some s) (some u) d)
private theorem mem_C (d : ℕ) (v) :
    v ∈ C E s d ↔ RelatesInSteps (Padded E) (some s) (some v) d := by
  classical simp [C]
private theorem hops (d : ℕ) (a b k : Count n) (h : Bool) (p : Option (Fin n)) (z : Reg n) :
    Can E s (List.replicate d .hop) (reg a b k h p) z ↔
      ∃ q, RelatesInSteps (Padded E) p q d ∧ reg a b k h q = z := by
  induction d generalizing p with
  | zero => simp [Can]
  | succ d ih =>
    rw [List.replicate_succ]; simp only [Can,RelatesInSteps.succ'_iff]
    constructor
    · rintro ⟨x,m,eq,rest⟩
      cases p with
      | none => cases eq; obtain ⟨q,hq,he⟩ := (ih none).mp rest; exact ⟨q,⟨none,trivial,hq⟩,he⟩
      | some u =>
        simp only [step,reg] at eq; split at eq <;> try contradiction
        rename_i good; cases eq
        obtain ⟨q,hq,he⟩ := (ih _).mp rest; exact ⟨q,⟨_,good,hq⟩,he⟩
    · rintro ⟨q,⟨m,edge,rest⟩,rfl⟩
      cases p <;> cases m <;> try contradiction
      · exact ⟨none,_,rfl,(ih _).mpr ⟨_,rest,rfl⟩⟩
      · rename_i u v; exact ⟨some v,_,by simpa [step,reg] using edge,(ih _).mpr ⟨_,rest,rfl⟩⟩
private theorem none_end {a b : Option (Fin n)} {d} (p : RelatesInSteps (Padded E) a b d) :
    a = none ↔ b = none := by
  induction p with
  | refl => rfl
  | tail u v _ _ edge ih => exact ih.trans (by cases u <;> cases v <;> simp_all [Padded])
private theorem zeroPath (d : ℕ) : RelatesInSteps (Padded E) (none : Option (Fin n)) none d := by
  induction d with | zero => exact .refl _ | succ d ih => exact ih.tail _ _ _ _ trivial
private theorem entry_spec (d) (u v : Fin n) (a b k : Count n) (h : Bool) (z) :
    Can E s (entry d u v) (reg a b k h) z ↔ reg a b k h = z ∨
      u ∈ C E s d ∧ reg a b (k+1) (h || adj E u v) = z := by
  simp only [entry,Can,can_append]
  constructor
  · rintro ⟨x,_,choose,m,walk,tok,_,finish,rfl⟩
    cases choose
    obtain ⟨q,path,rfl⟩ := (hops E s d a b k h (x.map (fun _ => s)) m).mp walk
    cases x with
    | none =>
      have eq : q = none := (none_end E path).mp rfl
      subst q; exact Or.inl (Option.some.inj finish)
    | some j =>
      cases q with
      | none => cases (none_end E path).mpr rfl
      | some w =>
        by_cases eq : w = u
        · subst w; exact Or.inr ⟨(mem_C E s d u).mpr path, by simpa [step,reg] using finish⟩
        · simp [step,reg,eq] at finish
  · rintro (rfl | ⟨hu,rfl⟩)
    · exact ⟨none,_,rfl,_,(hops E s d a b k h none _).mpr ⟨none,zeroPath E d,rfl⟩,
        none,_,rfl,rfl⟩
    · exact ⟨some s,_,rfl,_,(hops E s d a b k h (some s) _).mpr ⟨some u,(mem_C E s d u).mp hu,rfl⟩,
        none,_,by simp [step,reg],rfl⟩

private def touch (v : Fin n) (us : List (Fin n)) := us.any (fun u => adj E u v)
private theorem sweep_spec (d) (v : Fin n) (us : List (Fin n)) (a b k : Count n) (h : Bool) (z) :
    Can E s (sweep d v us) (reg a b k h) z ↔ ∃ l : List (Fin n), l.Sublist us ∧
      (∀ u ∈ l, u ∈ C E s d) ∧ reg a b (k + (l.length : Fin (n+1))) (h || touch E v l) = z := by
  induction us generalizing k h with
  | nil => simp [sweep,Can,touch]
  | cons u us ih =>
    rw [sweep, List.flatMap_cons, can_append]
    constructor
    · rintro ⟨m,first,rest⟩; rcases (entry_spec E s ..).mp first with rfl | ⟨hu,rfl⟩
      · obtain ⟨l,hs,hc,hz⟩ := (ih k h).mp rest; exact ⟨l,hs.cons _,hc,hz⟩
      · obtain ⟨l,hs,hc,hz⟩ := (ih _ _).mp rest
        refine ⟨u::l,hs.cons_cons _,?_,?_⟩
        · intro j hj; rcases List.mem_cons.mp hj with rfl | hm; exacts [hu,hc _ hm]
        · simpa [touch,List.any_cons,Bool.or_assoc,add_comm,add_left_comm,add_assoc] using hz
    · rintro ⟨l,hs,hc,rfl⟩; cases hs with
      | cons _ hs => exact ⟨_, (entry_spec E s ..).mpr (.inl rfl), (ih _ _).mpr ⟨_,hs,hc,rfl⟩⟩
      | cons_cons _ hs =>
        refine ⟨_,(entry_spec E s ..).mpr (.inr ⟨hc _ (by simp),rfl⟩),(ih _ _).mpr ⟨_,hs,?_,?_⟩⟩
        · intro j hj; exact hc _ (List.mem_cons_of_mem _ hj)
        · simp [touch,List.any_cons,Bool.or_assoc,add_comm,add_left_comm]

private theorem next_C (d) (v : Fin n) : v ∈ C E s (d+1) ↔ ∃ u ∈ C E s d, adj E u v = true := by
  rw [mem_C,RelatesInSteps.succ_iff]; constructor
  · rintro ⟨_ | u,path,edge⟩
    · contradiction
    · exact ⟨u,(mem_C E s ..).mpr path,edge⟩
  · rintro ⟨u,hu,e⟩; exact ⟨some u,(mem_C E s ..).mp hu,e⟩

private noncomputable def size (d : ℕ) : Count n := ((C E s d).card : Fin (n+1))
private noncomputable def bit (d) (v : Fin n) := decide (v ∈ C E s d)
private theorem checked (d) (v : Fin n) (b : Count n) (P : Reg n → Prop) :
    (∃ m, Can E s (sweep d v (List.finRange n)) (reg (size E s d) b 0 false) m ∧
      m.seen = m.old ∧ P m) ↔ P (reg (size E s d) b (size E s d) (bit E s (d+1) v)) := by
  classical
  have touchEq (l : List (Fin n)) (hl : l.toFinset = C E s d) : touch E v l = bit E s (d+1) v := by
    apply Bool.eq_iff_iff.mpr; simp [touch,bit,next_C,← hl]
  constructor
  · rintro ⟨m,cert,hcnt,prop⟩
    obtain ⟨l,ls,sub,rfl⟩ := (sweep_spec E s ..).mp cert
    have nd := (List.nodup_finRange n).sublist ls
    have hle : l.length ≤ n := by simpa using ls.length_le
    have eq : l.length = (C E s d).card := by
      have hh := congrArg Fin.val hcnt
      simpa [reg,size,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : l.length < n+1),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (card_finset_fin_le _))] using hh
    have seteq : l.toFinset = C E s d := eq_of_subset_of_card_le
      (fun u hu => sub _ (List.mem_toFinset.mp hu)) (by rw [List.toFinset_card_of_nodup nd,eq])
    simpa [reg,eq,touchEq _ seteq,size] using prop
  · intro prop
    let l := (List.finRange n).filter (fun u => decide (u ∈ C E s d))
    have hl : l.toFinset = C E s d := by ext; simp [l]
    have nd : l.Nodup := (List.nodup_finRange n).filter _
    have he := List.toFinset_card_of_nodup nd; rw [hl] at he
    refine ⟨_,(sweep_spec E s ..).mpr ⟨l,List.filter_sublist,by simp [l],rfl⟩,?_,?_⟩
    · simp [reg,size,he]
    · simpa [reg,size,he,touchEq _ hl] using prop

private theorem closeRow (d) (v : Fin n) (b : Count n) (z) :
    Can E s (sweep d v (List.finRange n) ++ [.close]) (reg (size E s d) b 0 false) z ↔
      reg (size E s d) (b + if bit E s (d+1) v then 1 else 0) 0 false = z := by
  rw [can_append]; simp only [Can]
  have pass (m : Reg n) : (∃ x r, step E s m x .close = some r ∧ r = z) ↔
      m.seen = m.old ∧ reg m.old (m.next + if m.hit then 1 else 0) 0 false = z := by
    by_cases h : m.seen = m.old <;> simp [step,h]
  simp_rw [pass]; exact checked E s d v b (fun m => reg m.old
    (m.next + if m.hit then 1 else 0) 0 false = z)

private theorem rows_spec (d) (vs : List (Fin n)) (b : Count n) (z) :
    Can E s (rows d vs) (reg (size E s d) b 0 false) z ↔
      reg (size E s d) (b + (vs.countP (bit E s (d+1)) : Count n)) 0 false = z := by
  induction vs generalizing b with
  | nil => simp [rows,Can]
  | cons v vs ih =>
    change Can E s ((_ ++ [.close]) ++ rows d vs) _ z ↔ _
    rw [can_append]; simp only [closeRow, exists_eq_left', ih]
    cases h : bit E s (d+1) v <;> simp [h,add_comm,add_assoc]
private theorem allCount (d) : (List.finRange n).countP (bit E s d) = (C E s d).card := by
  let l := (List.finRange n).filter (bit E s d)
  have eq : l.toFinset = C E s d := by ext; simp [l,bit]
  rw [← eq,List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  exact List.countP_eq_length_filter
private theorem levels_spec (d : ℕ) (z) :
    Can E s (levels n d) (reg 1 0 0 false) z ↔ reg (size E s d) 0 0 false = z := by
  induction d generalizing z with
  | zero =>
    have eq : C E s 0 = {s} := by ext; simp [mem_C,eq_comm]
    simp [levels,Can,size,eq]
  | succ d ih =>
    rw [levels,can_append]; simp only [can_append,ih,exists_eq_left',rows_spec,allCount]
    simp [Can,step,reg,size]
private theorem lastCheck (t : Fin n) (z) : Can E s (code t) (reg 1 0 0 false) z ↔
    t ∉ C E s (n+1) ∧ reg (size E s n) 0 0 false = z := by
  unfold code; rw [can_append]; simp only [can_append,levels_spec,exists_eq_left',Can]
  have pass (m : Reg n) : (∃ x r, step E s m x .deny = some r ∧ r = z) ↔
      m.seen = m.old ∧ (m.hit = false ∧ reg m.old m.next 0 false = z) := by
    by_cases h : m.seen = m.old <;> cases hh : m.hit <;> simp [step,h,hh]
  simp_rw [pass]; rw [checked]; simp [reg,bit]

private theorem padded_sound {a b : Option (Fin n)} {j} (p : RelatesInSteps (Padded E) a b j) :
    ReflTransGen (fun u v => E u v = true) (a.getD s) (b.getD s) := by
  induction p with
  | refl => rfl
  | tail u v _ _ e ih =>
    cases u <;> cases v <;> try contradiction
    · exact ih
    · rcases Bool.or_eq_true_iff.mp e with same | edge
      · cases eq_of_beq same; exact ih
      · exact ih.tail edge
private theorem covers_reach (t : Fin n) : t ∈ C E s (n+1) ↔
    ReflTransGen (fun u v => E u v = true) s t := by
  rw [mem_C]; refine ⟨fun p => padded_sound E s p, fun h => ?_⟩
  obtain ⟨j,path,small⟩ := h.relatesInSteps_lt_encard
  have ub : {v | ReflTransGen (fun a b => E a b = true) s v}.encard ≤ (n : ℕ∞) :=
    (Set.encard_le_encard (Set.subset_univ _)).trans (by
      simp [Set.encard_univ,ENat.card_eq_coe_fintype_card])
  have hj : j < n := by exact_mod_cast small.trans_le ub
  have mapped := path.map some (fun a b e =>
    (show Padded E (some a) (some b) by simp [Padded,adj,e]))
  have idle (k : ℕ) : RelatesInSteps (Padded E) (some t) (some t) k := by
    induction k with
    | zero => exact .refl _
    | succ k ih => exact ih.tail _ _ _ _ (by simp [Padded,adj])
  simpa [Nat.add_sub_cancel' (by omega : j ≤ n+1)] using mapped.trans (idle (n+1-j))

/-- **Inductive counting certifies directed nonreachability.**
For vertices $s,t$ in a directed $n$-vertex Boolean matrix, some certificate is accepted exactly
when there is no directed walk from $s$ to $t$, counting the empty walk. The verifier begins
with the singleton radius-zero count; no reachable-set count is supplied as advice. In each
sweep distinct endpoints are considered in a preset order, and the checked previous count
rules out omitted reachable predecessors. This works also with loops and disconnected graphs.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.4.2, Theorem 4.18 and proof, pp. 87–88,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies directed nonreachability by inductive counting in logarithmic workspace.
The exact certificate equivalence for this padded schedule and its radius counts, including
the length-zero path, is proved here. It is not a new proof about every language in coNL. -/
theorem exists_certificate_iff (t : Fin n) : (∃ w, verify E s t w = true) ↔
    ¬ReflTransGen (fun u v => E u v = true) s t := by
  rw [← covers_reach E s]; constructor
  · rintro ⟨w,hw⟩; obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hw
    exact ((lastCheck E s t z).mp ((realized E s ..).mpr ⟨w,hz⟩)).1
  · intro absent
    obtain ⟨w,hw⟩ := (realized E s ..).mp ((lastCheck E s t _).mpr ⟨absent,rfl⟩)
    exact ⟨w,by simp [verify,hw]⟩

private theorem sweep_length (d) (v : Fin n) (us : List (Fin n)) :
    (sweep d v us).length = us.length * (d+2) := by
  induction us with
  | nil => simp [sweep]
  | cons u us ih => simp only [sweep,List.flatMap_cons,List.length_append,entry,List.length_cons,
      List.length_replicate,List.length_nil]; change _ + (sweep d v us).length = _
                    rw [ih]; ring
private theorem rows_length (d) (vs : List (Fin n)) :
    (rows d vs).length = vs.length * (n*(d+2)+1) := by
  induction vs with
  | nil => simp [rows]
  | cons v vs ih =>
    change ((sweep d v (List.finRange n) ++ [Op.close]) ++ rows d vs).length = _
    simp only [List.length_append,sweep_length,List.length_finRange,ih,List.length_cons,
      List.length_nil]; ring
private theorem program_bound (t : Fin n) : (code t).length ≤ (n+2)^4 := by
  have levelsBound (d : ℕ) (h : d ≤ n) : (levels n d).length ≤ d * (n*(n*(n+2)+1)+1) := by
    induction d with
    | zero => simp [levels]
    | succ d ih =>
      have prev := ih (by omega)
      simp only [levels,List.length_append,rows_length,List.length_finRange,List.length_singleton]
      have mono := Nat.mul_le_mul_left n (Nat.add_le_add_right
        (Nat.mul_le_mul_left n (Nat.add_le_add_right (by omega : d ≤ n) 2)) 1)
      nlinarith
  simp only [code,List.length_append,sweep_length,List.length_finRange,List.length_singleton]
  have hb := levelsBound n le_rfl
  ring_nf at hb ⊢; omega
private theorem run_length (p : List (Op n)) (w) (a z : Reg n) (ok : run E s p w a = some z) :
    w.length = p.length := by
  induction p generalizing a w with
  | nil => cases w <;> simp_all [run]
  | cons i p ih =>
    cases w with
    | nil => contradiction
    | cons x w =>
      cases h : step E s a x i with
      | none => simp [run,h] at ok
      | some m => exact congrArg Nat.succ (ih w m (by simpa [run,h] using ok))

private def fields (n : ℕ) : Reg n ≃ Count n × Count n × Count n × Bool × Option (Fin n) :=
  ⟨fun r => (r.old,r.next,r.seen,r.hit,r.cursor),
    fun (a,b,k,h,p) => reg a b k h p, fun _ => rfl, fun _ => rfl⟩

/-- **Certificate slots and control capacity of the fixed sweep schedule.**
For a target in an $n$-vertex graph the first component counts all scheduled token reads. The
second counts instruction positions (including the end) times possible register values, with
one extra register value for failure. The input graph, fixed source and target, read-only
schedule and unread certificate are not work registers.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.4.2, Theorem 4.18 and proof, pp. 87–88,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies directed nonreachability by inductive counting in logarithmic workspace.
The number of token reads and the finite product counting the instruction position, work
registers and failure state are the resource measures defined here. -/
@[no_expose] noncomputable def capacity (t : Fin n) : ℕ × ℕ :=
  ((code t).length, ((code t).length+1) * Nat.card (Option (Reg n)))

/-- **Polynomial certificate length and logarithmic work bits.**
On an $n$-vertex directed graph each accepted certificate has exactly the scheduled length,
at most $(n+2)^4$ symbols of an $(n+1)$-symbol alphabet. Registers plus instruction position
have at most $2^{3+8\lceil\log_2(n+2)\rceil}$ possible values. The exponent is therefore a
sufficient number of bits to index the control. This counts a one-pass verifier
with indexed read-only adjacency, not a bit-level time bound for a particular TM encoding.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §4.4.2, Theorem 4.18 and proof, pp. 87–88,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The source verifies directed nonreachability by inductive counting in logarithmic workspace.
The polynomial token count and $3+8\lceil\log_2(n+2)\rceil$ control-bit bound for this
explicit indexed schedule are proved here, not numerical constants of the book. -/
theorem verifier_resources (t : Fin n) : (capacity t).1 ≤ (n + 2)^4 ∧
    (capacity t).2 ≤ 2 ^ (3 + 8 * Nat.clog 2 (n + 2)) ∧
    ∀ w, verify E s t w = true → w.length = (capacity t).1 := by
  refine ⟨program_bound t,?_,fun w hw => ?_⟩
  · have card := Nat.card_congr (Equiv.optionCongr (fields n))
    simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool] at card
    change ((code t).length+1) * Nat.card (Option (Reg n)) ≤ _
    rw [card]
    calc _ ≤ (2 * (n+2)^4) * (3 * (n+2)^4) := by
            apply Nat.mul_le_mul
            · have := program_bound t; have : 0 < (n+2)^4 := Nat.pow_pos (by omega); omega
            · ring_nf; omega
         _ ≤ 2^3 * ((n+2)^8) := by ring_nf; omega
         _ ≤ 2^3 * ((2 ^ Nat.clog 2 (n+2))^8) := by gcongr; exact Nat.le_pow_clog (by decide) _
         _ = _ := by rw [pow_add,←pow_mul,Nat.mul_comm (Nat.clog _ _)]
  · obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hw; exact run_length E s _ _ _ z hz

end Cslib.Complexity.CountingReach
