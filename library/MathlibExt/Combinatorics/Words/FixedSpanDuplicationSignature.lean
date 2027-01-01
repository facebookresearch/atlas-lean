/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.ZeroGaps
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # A canonical root for fixed-span tandem copies of binary factors -/

@[expose] public section
namespace SpanCopy
open Relation

private def slide (q : List Bool) (b : Bool) := q.tail++[b]
private def buf (q u : List Bool) := u.foldl slide q

/-- **The lagged code records whether each new bit differs from the bit one block earlier.**
The initial block is stored separately. With nonempty seed $q$, the represented raw
word is the concatenation of $q$ and the supplied tail.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2 and §1.5, words, concatenation and factors, pp. 1–2 and 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
words and concatenation. Defined here. -/
def code (q : List Bool) : List Bool → List Bool
  | [] => [] | b::u => xor (q.headD false) b::code (q.tail++[b]) u

private def readBits (q : List Bool) : List Bool → List Bool
  | [] => [] | d::u => let b := xor (q.headD false) d; b::readBits (slide q b) u

private theorem inverse (q u : List Bool) : readBits q (code q u)=u ∧ code q (readBits q u)=u := by
  induction u generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons b u ih => have cancel (x y : Bool) : xor x (xor x y)=y := by cases x <;> cases y <;> rfl
                   simp [code,readBits,cancel,slide,ih]

private theorem window (q u : List Bool) (ne : q ≠ []) : buf q u=(q++u).drop u.length := by
  induction u generalizing q with
  | nil => simp [buf]
  | cons b u ih => cases q with
    | nil => contradiction
    | cons c q => simpa [buf,slide,List.append_assoc] using ih (q++[b]) (by simp)

private theorem cat (q u v : List Bool) : code q (u++v)=code q u++code (buf q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => simp [code,buf,slide,ih]

private theorem echo (u r : List Bool) : code (u++r) u=List.replicate u.length false := by
  induction u generalizing r with
  | nil => rfl
  | cons b u ih => cases b <;> simp [code,List.append_assoc,ih,List.replicate_succ]

/-- **A copy inserts the last full block at a cut immediately after itself.**
The fixed nonempty seed is the first block and is never changed. A cut after the seed
and a prefix $a$ has the preceding block obtained by dropping $|a|$ leading bits
from their concatenation. Cuts may occur at any bit position, without alignment.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2 and §1.5, words, concatenation and factors, pp. 1–2 and 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
contiguous factors. Defined here. -/
def Copy (q x y : List Bool) := ∃ a b,x=a++b ∧ y=a++(q++a).drop a.length++b

private def Ins (k : Nat) (u v : List Bool) := ∃ a b,u=a++b ∧ v=a++List.replicate k false++b

private theorem translation {q : List Bool} (ne : q ≠ []) (x y : List Bool) :
    Copy q x y ↔ Ins q.length (code q x) (code q y) := by
  have join (a b : List Bool) : code q (a++(q++a).drop a.length++b)=
      code q a++List.replicate q.length false++code (buf q a) b := by
    let t := buf q a; have e : t=(q++a).drop a.length := window _ _ ne
    have len : t.length=q.length := by rw [e]; simp
    have tn : t≠[] := fun h => ne (List.length_eq_zero_iff.mp (by simpa [h] using len.symm))
    have repeat' : buf t t=t := by rw [window _ _ tn,List.drop_left]
    have zeros : code t t=List.replicate q.length false := by simpa [len] using echo t []
    rw [←e,List.append_assoc,cat q a,cat t t,repeat',zeros,List.append_assoc]
  constructor
  · rintro ⟨a,b,rfl,rfl⟩; exact ⟨code q a,code (buf q a) b,cat ..,join ..⟩
  · rintro ⟨c,d,ex,ey⟩; let a := readBits q c; let b := readBits (buf q a) d
    have ea : code q a=c := (inverse ..).2; have eb : code (buf q a) b=d := (inverse ..).2
    have inj : Function.Injective (code q) := fun u v h => by
      rw [←(inverse q u).1,h,(inverse q v).1]
    exact ⟨a,b,inj (by rw [cat,ea,eb,ex]),inj (by rw [join,ea,eb,ey])⟩

private inductive Gaps where
  | last (n : Nat) | next (n : Nat) (tail : Gaps)

private def inc (d : Nat) : Gaps → Gaps
  | .last n => .last (d+n) | .next n r => .next (d+n) r
private def parse : List Bool → Gaps
  | [] => .last 0 | false::v => inc 1 (parse v) | true::v => .next 0 (parse v)
private def spell : Gaps → List Bool
  | .last n => List.replicate n false | .next n r => List.replicate n false++true::spell r
private def residues (k : Nat) : Gaps → Gaps
  | .last n => .last (n%k) | .next n r => .next (n%k) (residues k r)
private def flat : Gaps → List Nat × Nat
  | .last n => ([],n) | .next n r => (n::(flat r).1,(flat r).2)

private theorem flat_inj : Function.Injective flat := by
  intro g; induction g with
  | last n => rintro (m | _) h <;> simp_all [flat]
  | next n r ih =>
    rintro (m | ⟨m,s⟩) h
    · simp [flat] at h
    · simp only [flat,Prod.mk.injEq,List.cons.injEq] at h
      rw [h.1.1,ih (Prod.ext h.1.2 h.2)]

private theorem scan_eq (v : List Bool) (n : Nat) : ZeroGaps.scan n v = flat (inc n (parse v)) := by
  induction v generalizing n with
  | nil => rfl
  | cons b v ih => cases b with
    | false => rw [ZeroGaps.scan,ih,parse]; cases parse v <;> simp [inc,flat] <;> omega
    | true => rw [ZeroGaps.scan,ih]; cases h : parse v <;> simp [parse,inc,flat,h]

/-- **Gap reduction takes the residue of every gap independently.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2 and §1.5, words, concatenation and factors, pp. 1–2 and 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. Defined here. -/
def norm (k : Nat) (g : List Nat × Nat) : List Nat × Nat := (g.1.map (· % k),g.2%k)

private theorem norm_flat (k : Nat) (g : Gaps) : norm k (flat g) = flat (residues k g) := by
  induction g with
  | last n => rfl
  | next n r ih => simp only [flat,residues,←ih,norm,List.map_cons]

private theorem psi (n) (v : List Bool) : parse (List.replicate n false++v)=inc n (parse v) := by
  induction n with
  | zero => cases h : parse v <;> simp [inc,h]
  | succ n ih => rw [List.replicate_succ,List.cons_append,parse,ih]
                 cases parse v <;> simp [inc] <;> omega
private theorem roundtrip (v : List Bool) : spell (parse v)=v := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b with
    | true => simp [parse,spell,ih]
    | false => rw [parse]; cases h : parse v <;>
        simp_all [inc,spell,Nat.one_add,List.replicate_succ]
private theorem other (g : Gaps) : parse (spell g)=g := by
  induction g with
  | last n => simpa [parse,inc,spell] using psi n []
  | next n r ih => simp [spell,psi,parse,inc,ih]

/-- **The signature stores every zero-gap residue for the fixed seed width.**
The gap record `ZeroGaps.scan 0` of the difference word lists the zero runs before and between the
one differences, and separately the last run, which is present even for an empty word. The
signature is this record modulo the seed width.
The seed is separately known; the number and order of the intervening one differences
are retained. The signature can be computed directly from the bits.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2 and §1.5, words, concatenation and factors, pp. 1–2 and 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
words over a binary alphabet. Defined here. -/
def signature (q v : List Bool) : List Nat × Nat := norm q.length (ZeroGaps.scan 0 (code q v))

private def sig (q v : List Bool) : Gaps := residues q.length (parse (code q v))
private theorem scan_parse (v : List Bool) : ZeroGaps.scan 0 v = flat (parse v) := by
  rw [scan_eq]; cases parse v <;> simp [inc]
private theorem signature_eq (q v : List Bool) : signature q v = flat (sig q v) := by
  rw [signature,scan_parse,norm_flat,sig]

private theorem invariant {k u v} (s : Ins k u v) : residues k (parse u)=residues k (parse v) := by
  obtain ⟨a,b,rfl,rfl⟩ := s; rw [List.append_assoc]; induction a with
  | nil => simp only [List.nil_append,psi]; cases parse b <;> simp [inc,residues]
  | cons h a ih => cases h with
    | true => simp [parse,residues,ih]
    | false => simp only [List.cons_append,parse]; generalize parse (a++b)=r at ih ⊢
               generalize parse (a++(List.replicate k false++b))=t at ih ⊢
               cases r <;> cases t <;> simp_all [residues,inc,Nat.add_mod]

private theorem prepend {k u v} (h : ReflTransGen (Ins k) u v) (p : List Bool) :
    ReflTransGen (Ins k) (p++u) (p++v) := by
  induction h with
  | refl => rfl
  | tail _ e ih => obtain ⟨a,b,rfl,rfl⟩ := e
                   exact ih.tail ⟨p++a,b,by simp [List.append_assoc],by simp [List.append_assoc]⟩

private theorem pump (k a t : Nat) (v : List Bool) : ReflTransGen (Ins k)
    (List.replicate a false++v) (List.replicate (a+t*k) false++v) := by
  induction t with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]; exact .refl
  | succ t ih =>
    apply ih.tail; refine ⟨[],List.replicate (a+t*k) false++v,rfl,?_⟩
    rw [show a+(t+1)*k=k+(a+t*k) by ring,List.replicate_add k (a+t*k) false]
    exact List.append_assoc ..

private def Fits (k a b : Nat) := ∃ d,b=a+d*k
private def Each (k : Nat) : Gaps → Gaps → Prop
  | .last a,.last b => Fits k a b | .next a r,.next b s => Fits k a b ∧ Each k r s | _,_ => False
private theorem expand {k} (g h : Gaps) (m : Each k g h) :
    ReflTransGen (Ins k) (spell g) (spell h) := by
  induction g generalizing h with
  | last a => cases h with
    | last b => obtain ⟨d,rfl⟩ := m; simpa [spell] using pump k a d []
    | next => contradiction
  | next a r ih => cases h with
    | last => contradiction
    | next b s =>
      obtain ⟨⟨d,rfl⟩,e⟩ := m; apply (pump k a d (true::spell r)).trans
      simpa [spell,List.append_assoc] using prepend (ih s e) (List.replicate (a+d*k) false++[true])

private theorem factors (k) (g : Gaps) : Each k (residues k g) g := by
  have f (n) : Fits k (n%k) n := ⟨n/k,by simpa [Nat.mul_comm] using (Nat.mod_add_div n k).symm⟩
  induction g with | last n => exact f n | next n r ih => exact ⟨f n,ih⟩
private theorem upper {k} (g h : Gaps) (e : residues k g = residues k h) :
    ∃ t,Each k g t ∧ Each k h t := by
  have combine {a b : Nat} (eq : a%k=b%k) : ∃ c,Fits k a c ∧ Fits k b c := by
    refine ⟨a+(b/k)*k,⟨_,rfl⟩,a/k,?_⟩; have x := Nat.mod_add_div a k; have y := Nat.mod_add_div b k
    rw [Nat.mul_comm k] at x y; omega
  induction g generalizing h with
  | last a => cases h with
    | last b => obtain ⟨c,p,q⟩ := combine (Gaps.last.inj e); exact ⟨.last c,p,q⟩
    | next => contradiction
  | next a r ih => cases h with
    | last => contradiction
    | next b s => obtain ⟨eq,f⟩ := Gaps.next.inj e; obtain ⟨c,p,q⟩ := combine eq
                  obtain ⟨t,i,j⟩ := ih s f; exact ⟨.next c t,⟨p,i⟩,q,j⟩

private theorem classes (q : List Bool) (ne : q ≠ []) (x : List Bool) :
    (∀ y,sig q x=sig q y ↔ ∃ z,ReflTransGen (Copy q) x z ∧ ReflTransGen (Copy q) y z) ∧
    (∃! r,(¬∃ s,Copy q s r) ∧ ReflTransGen (Copy q) r x) ∧
    ∀ r,(¬∃ s,Copy q s r) → ReflTransGen (Copy q) r x → parse (code q r)=sig q x := by
  let k := q.length
  have fwd {u v} (h : ReflTransGen (Copy q) u v) : sig q u=sig q v := by
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (invariant ((translation ne ..).1 e))
  have back {u v} (h : ReflTransGen (Ins k) u v) :
      ReflTransGen (Copy q) (readBits q u) (readBits q v) := by
    induction h with | refl => rfl | tail _ e ih => apply ih.tail; apply (translation ne ..).2
                                                    simpa only [(inverse ..).2] using e
  let root (v) : List Bool := readBits q (spell (sig q v))
  have fromRoot (v) : ReflTransGen (Copy q) (root v) v := by
    have e := back (expand _ _ (factors k (parse (code q v))))
    simpa [root,sig,k,roundtrip,(inverse ..).1] using e
  have large {u v} (h : ReflTransGen (Copy q) u v) : u.length≤v.length := by
    induction h with
    | refl => rfl
    | tail _ e ih => obtain ⟨a,b,rfl,rfl⟩ := e; simp only [List.length_append] at *; omega
  have lower {v} (no : ¬∃ u,Copy q u v) : root v=v := by
    rcases (fromRoot v).cases_tail with e|⟨u,_,h⟩; · exact e.symm
    exact (no ⟨u,h⟩).elim
  constructor
  · intro y; constructor
    · intro e; obtain ⟨t,l,r⟩ := upper (k:=k) (parse (code q x)) (parse (code q y)) e
      have conv (v) (h : Each k (parse (code q v)) t) := back (expand _ _ h)
      refine ⟨readBits q (spell t),?_,?_⟩
      · simpa only [roundtrip,(inverse ..).1] using conv x l
      · simpa only [roundtrip,(inverse ..).1] using conv y r
    · rintro ⟨z,h,g⟩; exact (fwd h).trans (fwd g).symm
  · constructor
    · refine ⟨root x,⟨?_,fromRoot x⟩,?_⟩
      · rintro ⟨s,e⟩; have g := fwd (.single e); have f := fwd (fromRoot x)
        have same : root s=root x := congrArg (fun v => readBits q (spell v)) (g.trans f)
        have le := large (fromRoot s); rw [same] at le; obtain ⟨a,b,old,new⟩ := e
        have h := congrArg List.length new; rw [old] at le; simp at h le
        have := List.length_pos_iff.mpr ne; omega
      · intro y h; have a := lower h.1; have b := fwd h.2; rw [←a]
        exact congrArg (fun v => readBits q (spell v)) b
    · intro r irreducible ancestor; have g := lower irreducible
      calc parse (code q r) = parse (code q (root r)) := by rw [g]
           _ = sig q r := by simp only [root,(inverse ..).2,other]
           _ = sig q x := fwd ancestor

/-- **Two tails with the same seed have a common copy descendant exactly when signatures agree.**
For every nonempty seed block the permitted operation doubles an adjacent factor of
its width. Each word also has exactly one ancestor admitting no reverse copy. Its
lagged gaps are obtained by reducing each zero-run length modulo the seed width.
Words with different leading blocks cannot meet because a copy preserves this prefix.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2 and §1.5, words, concatenation and factors, pp. 1–2 and 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
contiguous word factors. Proved here. -/
theorem classify (q : List Bool) (ne : q ≠ []) (x : List Bool) :
    (∀ y,signature q x=signature q y ↔ ∃ z,ReflTransGen (Copy q) x z ∧ ReflTransGen (Copy q) y z) ∧
    (∃! r,(¬∃ s,Copy q s r) ∧ ReflTransGen (Copy q) r x) ∧
    ∀ r,(¬∃ s,Copy q s r) → ReflTransGen (Copy q) r x →
      ZeroGaps.scan 0 (code q r)=signature q x := by
  obtain ⟨same,root,least⟩ := classes q ne x
  refine ⟨fun y => ?_,root,fun r irreducible ancestor => ?_⟩
  · rw [signature_eq,signature_eq,flat_inj.eq_iff]; exact same y
  · rw [scan_parse,signature_eq,least r irreducible ancestor]

end SpanCopy
