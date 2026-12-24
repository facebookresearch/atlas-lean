/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic

/-! # Three raised register demands on an ordered binary tree -/

@[expose] public section
namespace RankTomography

private abbrev Shape := BinaryTree Unit

private def join (a b : ℕ) := if a = b then a + 1 else max a b

/-- **The register reading propagates ordered terminal demands to the root.**
The leaves of the given full ordered binary shape occupy consecutive indices,
starting at the offset $o$. Each leaf receives its assigned natural demand.
Unequal child demands require the larger register number; equal demands
require one additional register. There is one reading for the whole shape.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary forks. The demand experiment is local. Defined here. -/
def reading (d : ℕ → ℕ) : BinaryTree Unit → ℕ → ℕ
  | .nil,o => d o
  | .node _ l r,o =>
    let a:=reading d l o
    let b:=reading d r (o + l.numLeaves)
    if a = b then a + 1 else max a b

private def comb : Option ℕ → Option ℕ → Option ℕ
  | none,b => b
  | some a,none => some a
  | some a,some b => some (join a b)

private theorem combNone (a : Option ℕ) : comb a none = a := by cases a <;> rfl

private def trim (d : ℕ → Option ℕ) : Shape → ℕ → Option ℕ
  | .nil,o => d o
  | .node _ l r,o => comb (trim d l o) (trim d r (o + l.numLeaves))

private theorem compare (t : Shape) (h : ℕ) (big : t.height < h) (o : ℕ) (d : ℕ → Option ℕ)
    (marks : ∀ i a, d i = some a → h ≤ a) :
    match trim d t o with
    | none => reading (fun i => (d i).getD 0) t o ≤ t.height
    | some a => h ≤ a ∧ reading (fun i => (d i).getD 0) t o = a := by
  induction t generalizing o with
  | nil => cases e : d o with
           | none => simp [trim,reading,e]
           | some a => simpa [trim,reading,e] using marks o a e
  | node _ l r il ir =>
    have lh : l.height < h := by simp only [BinaryTree.height] at big; omega
    have rh : r.height < h := by simp only [BinaryTree.height] at big; omega
    have L:=il lh o; have R:=ir rh (o + l.numLeaves)
    cases e : trim d l o <;> cases f : trim d r (o + l.numLeaves) <;>
      simp only [trim,reading,BinaryTree.height,comb,e,f,join] at * <;> split_ifs <;> omega

private theorem noMark (t : Shape) (o : ℕ) (d : ℕ → Option ℕ)
    (zero : ∀ i, o ≤ i → i < o + t.numLeaves → d i = none) : trim d t o = none := by
  induction t generalizing o with
  | nil => exact zero _ le_rfl (by simp)
  | node _ l r il ir =>
    simp only [BinaryTree.numLeaves] at zero
    have a:=il o (fun i lo hi => zero i lo (by omega))
    have b:=ir (o + l.numLeaves) (fun i lo hi => zero i (by omega) (by omega))
    simp [trim,a,b,comb]

private theorem oneMark (t : Shape) (o x a : ℕ) (d : ℕ → Option ℕ) (lo : o ≤ x)
    (hi : x < o + t.numLeaves) (hit : d x = some a)
    (others : ∀ i, o ≤ i → i < o + t.numLeaves → i ≠ x → d i = none) : trim d t o = some a := by
  induction t generalizing o with
  | nil =>
    simp only [BinaryTree.numLeaves] at hi
    obtain rfl : x = o := by omega
    exact hit
  | node _ l r il ir =>
    simp only [BinaryTree.numLeaves] at hi others
    by_cases side : x < o + l.numLeaves
    · rw [trim,il o lo side (fun i lo hi => others i lo (by omega)),
        noMark r _ d (fun i li ui => others i (by omega) (by omega) (by omega))]; rfl
    · rw [trim,noMark l _ d (fun i li ui => others i li (by omega) (by omega)),
        ir _ (by omega) (by omega) (fun i li ui => others i (by omega) (by omega))]; rfl

private theorem twoMarks (t : Shape) (o x y a b : ℕ) (d : ℕ → Option ℕ) (xy : x < y)
    (lo : o ≤ x) (hi : y < o + t.numLeaves) (hx : d x = some a) (hy : d y = some b)
    (rest : ∀ i, o ≤ i → i < o + t.numLeaves → i ≠ x → i ≠ y → d i = none) :
    trim d t o = some (join a b) := by
  induction t generalizing o with
  | nil => simp only [BinaryTree.numLeaves] at hi; omega
  | node _ l r il ir =>
    simp only [BinaryTree.numLeaves] at hi rest
    by_cases left : y < o + l.numLeaves
    · rw [trim,il o lo left (fun i li ui => rest i li (by omega)),
        noMark r _ d (fun i li ui => rest i (by omega) (by omega) (by omega) (by omega))]; rfl
    by_cases right : o + l.numLeaves ≤ x
    · rw [trim,noMark l _ d (fun i li ui => rest i li (by omega) (by omega) (by omega)),
        ir _ right (by omega) (fun i li ui => rest i (by omega) (by omega))]; rfl
    · rw [trim,oneMark l o x a d lo (by omega) hx (fun i li ui ne => rest i li (by omega) ne
        (by omega)),oneMark r _ y b d (by omega) (by omega) hy (fun i li ui ne =>
        rest i (by omega) (by omega) (by omega) ne)]; rfl

private def marks (h x y z i : ℕ) : Option ℕ :=
  if i = z then some (h + 1) else if i = x ∨ i = y then some h else none

private theorem splitLeft (l r : Shape) (o h x y z : ℕ) (xy : x < y) (yz : y < z)
    (lx : o ≤ x) (ly : y < o + l.numLeaves) (rz : o + l.numLeaves ≤ z)
    (endz : z < o + l.numLeaves + r.numLeaves) :
    trim (marks h x y z) (.node () l r) o = some (h + 2) := by
  have m:=twoMarks l o x y h h (marks h x y z) xy lx ly
    (by simp [marks,show x ≠ z by omega]) (by simp [marks,show y ≠ z by omega])
    (fun i li ui nx ny => by simp [marks,nx,ny,show i ≠ z by omega])
  have n:=oneMark r _ z (h + 1) (marks h x y z) rz (by omega) (by simp [marks])
    (fun i li ui ne => by simp [marks,ne,show i ≠ x by omega,show i ≠ y by omega])
  simp [trim,m,n,comb,join]

private theorem splitRight (l r : Shape) (o h x y z : ℕ) (xy : x < y) (yz : y < z)
    (lx : o ≤ x) (ux : x < o + l.numLeaves) (ry : o + l.numLeaves ≤ y)
    (endz : z < o + l.numLeaves + r.numLeaves) :
    trim (marks h x y z) (.node () l r) o = some (h + 1) := by
  have m:=oneMark l _ x h (marks h x y z) lx ux (by simp [marks,show x ≠ z by omega])
    (fun i li ui ne => by simp [marks,ne,show i ≠ y by omega,show i ≠ z by omega])
  have n:=twoMarks r _ y z h (h + 1) (marks h x y z) yz ry (by omega)
    (by simp [marks,show y ≠ z by omega]) (by simp [marks])
    (fun i li ui ny nz => by simp [marks,ny,nz,show i ≠ x by omega])
  simp [trim,m,n,comb,join]

private def deck (t : Shape) (o h : ℕ) (x y z : ℕ) := trim (marks h x y z) t o

private theorem separates (l r L R : Shape) (o h : ℕ)
    (size : l.numLeaves + r.numLeaves = L.numLeaves + R.numLeaves)
    (distinct : l.numLeaves < L.numLeaves) : ∃ x y z, o ≤ x ∧ x < y ∧ y < z ∧
      z < o + (l.numLeaves + r.numLeaves) ∧
      deck (.node () l r) o h x y z ≠ deck (.node () L R) o h x y z := by
  have a:=l.numLeaves_pos; have b:=R.numLeaves_pos
  let z:=o + l.numLeaves + r.numLeaves-1
  have ylt : o + l.numLeaves < z := by dsimp [z]; omega
  have zlt : z < o + l.numLeaves + r.numLeaves := by dsimp [z]; omega
  refine ⟨o,o + l.numLeaves,z,le_rfl,by omega,ylt,by omega,?_⟩; unfold deck
  rw [splitRight l r o h _ _ _ (by omega) ylt le_rfl (by omega) le_rfl zlt,
    splitLeft L R o h _ _ _ (by omega) ylt le_rfl (by omega) (by dsimp [z]; omega) (by omega)]
  simp

private theorem recovers (t T : Shape) (o h : ℕ) (sz : t.numLeaves = T.numLeaves)
    (data : ∀ x y z, o ≤ x → x < y → y < z → z < o + t.numLeaves →
      deck t o h x y z = deck T o h x y z) : t = T := by
  induction t generalizing T o with
  | nil => cases T with
           | nil => rfl
           | node _ l r => have a:=l.numLeaves_pos; have b:=r.numLeaves_pos; simp at sz; omega
  | node u l r il ir =>
    cases T with
    | nil => have a:=l.numLeaves_pos; have b:=r.numLeaves_pos; simp at sz; omega
    | node u' L R =>
      cases u; cases u'; simp only [BinaryTree.numLeaves] at sz data
      have cut : l.numLeaves = L.numLeaves := by
        rcases lt_trichotomy l.numLeaves L.numLeaves with less|same|more
        · obtain ⟨x,y,z,lo,xy,yz,hi,ne⟩:=separates l r L R o h sz less
          exact (ne (data _ _ _ lo xy yz hi)).elim
        · exact same
        · obtain ⟨x,y,z,lo,xy,yz,hi,ne⟩:=separates L R l r o h sz.symm more
          exact (ne (data _ _ _ lo xy yz (by omega)).symm).elim
      have left : l = L := by
        apply il _ o cut; intro x y z lo xy yz hi
        have d:=data _ _ _ lo xy yz (by omega)
        have noR (s : Shape) (o' : ℕ) (later : z < o') : trim (marks h x y z) s o'=none :=
          noMark _ _ _ (fun i li ui => by
            simp [marks,show i ≠ x by omega,show i ≠ y by omega,show i ≠ z by omega])
        simpa [deck,trim,noR r _ hi,noR R _ (by omega : z < o + L.numLeaves),combNone] using d
      subst L; congr 1; apply ir _ (o + l.numLeaves) (by omega); intro x y z lo xy yz hi
      have d:=data _ _ _ (by omega) xy yz (by omega)
      have no:=noMark l o (marks h x y z) (fun i li ui => by
        simp [marks,show i ≠ x by omega,show i ≠ y by omega,show i ≠ z by omega])
      simpa [deck,trim,no,comb] using d

/-- **Three elevated terminal demands identify the complete ordered parse shape.**
Compare two full ordered binary parses of the same number of leaves, numbered
from zero. Fix one base demand at least as large as the leaf count. For every
increasing triple, give the first two leaves this base demand, the last leaf
one more, and every other leaf demand zero. Equality of all root register
readings implies equality of the ordered shapes. The leaf count is known;
the triple observations alone are empty on one or two leaves.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parses. The three-terminal inverse problem is local. Proved here. -/
theorem identify (t T : BinaryTree Unit) (h : ℕ) (sz : t.numLeaves = T.numLeaves)
    (enough : t.numLeaves ≤ h) (data : ∀ x y z : ℕ, x < y → y < z → z < t.numLeaves →
      let d:=fun i => if i = z then h + 1 else if i = x ∨ i = y then h else 0
      reading d t 0 = reading d T 0) : t = T := by
  apply recovers t T 0 h sz; intro x y z _ xy yz hi
  have ht:=t.height_le_numNodes; have hT:=T.height_le_numNodes
  have nt:=t.numLeaves_eq_numNodes_succ; have nT:=T.numLeaves_eq_numNodes_succ
  have cmp (s : Shape) (hs : s.height < h) := compare s h hs 0 (marks h x y z) (by
    intro i a e; unfold marks at e
    split_ifs at e <;> simp only [Option.some.injEq] at e <;> omega)
  have A:=cmp t (by omega); have B:=cmp T (by omega); have d:=data x y z xy yz (by omega)
  have fn : (fun i => (marks h x y z i).getD 0) =
      (fun i => if i = z then h + 1 else if i = x ∨ i = y then h else 0) := by
    funext i; unfold marks; split_ifs <;> rfl
  rw [fn] at A B; unfold deck; cases a : trim (marks h x y z) t 0 <;>
    cases b : trim (marks h x y z) T 0 <;> simp only [a,b] at * <;> (congr 1; omega)


private def perfect : ℕ → Shape
  | 0 => .nil
  | n+1 => .node () (perfect n) (perfect n)

private theorem guaranteed (n : ℕ) (d : ℕ → ℕ) (o : ℕ) : n ≤ reading d (perfect n) o := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    have a:=ih o; have b:=ih (o+(perfect n).numLeaves)
    simp only [perfect, reading]; split_ifs <;> omega

/-- **A bounded range of terminal demands can hide different ordered parses at every reading.**
For each natural ceiling $b$ there exist distinct full ordered binary trees
with the same number of leaves. No assignment of demands from zero through
$b$ to the named leaves separates their root readings. This permits queries
at arbitrarily many leaves at once; the obstruction is the demand ceiling,
not a restriction to triples.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. The bounded-demand counterexamples are local. Proved here. -/
theorem blindness (b : ℕ) : ∃ t T : BinaryTree Unit, t ≠ T ∧ t.numLeaves = T.numLeaves ∧
    ∀ d : ℕ → ℕ, (∀ i, d i ≤ b) → reading d t 0 = reading d T 0 := by
  let L : Shape := .nil
  let p : Shape := .node () L L
  let a : Shape := .node () p L
  let c : Shape := .node () L p
  let guard := perfect (b+3)
  refine ⟨.node () a guard,.node () c guard,by simp [a,c,p,L],by simp [a,c,p,L],?_⟩
  intro d bounded
  have value : ∀ s : Shape, ∀ o : ℕ, reading d s o ≤ b+s.height := by
    intro s; induction s with
    | nil => exact fun o => bounded o
    | node _ l r il ir =>
      intro o; have l0:=il o; have r0:=ir (o+l.numLeaves)
      simp only [reading,BinaryTree.height]; split_ifs <;> omega
  have va:=value a 0; have vc:=value c 0; have vg:=guaranteed (b+3) d 3
  have ha : a.height=2 := rfl
  have hc : c.height=2 := rfl
  change (if reading d a 0=reading d guard 3 then reading d a 0+1 else
    max (reading d a 0) (reading d guard 3)) = (if reading d c 0=reading d guard 3 then
    reading d c 0+1 else max (reading d c 0) (reading d guard 3))
  change b+3 ≤ reading d guard 3 at vg
  split_ifs <;> omega

end RankTomography
