/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Separation and budget obstructions for two marked names counted on edges -/

@[expose] public section
namespace EdgeCounter
open Finset
variable {V E : Type*} [DecidableEq V]

/-- **A named counter contains an endpoint or does not.**
The two endpoint maps label each query by its queried pair of vertices.
The incidence of a vertex at that query is one if either endpoint is that
vertex and zero otherwise. The two endpoints need not differ for the register.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named queries. The
pair incidence register is local. Defined here. -/
def hit (l r : E → V) (i : V) (e : E) : ℕ := if l e=i ∨ r e=i then 1 else 0

/-- **The distance counts whole query answers on which two secrets disagree.**
A secret consists of two distinct names. The answer on an edge counts its
marked endpoints, so a discrepancy of two still changes just one answer.
The finite query list can contain multiple edges until simplicity is imposed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named observations.
The two-mark counter distance is local. Defined here. -/
def dist [Fintype E] (l r : E → V) (a b c d : V) :=
  ∑ e : E,if hit l r a e+hit l r b e=hit l r c e+hit l r d e then 0 else 1

/-- **Degree counts the queries incident to a named vertex.**
Each query in the finite list contributes once at that vertex when it
contains it; the count is not a weight assigned by the decoder.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named inputs. This
query degree is local. Defined here. -/
def deg [Fintype E] (l r : E → V) (a : V) := ∑ e,hit l r a e

/-- **A bond counts how many queries contain both specified names.**
For distinct names in a simple query design this count is zero or one.
The formula is also defined for repeated queries or equal names.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named inputs. The
joint-incidence register is local. Defined here. -/
def bond [Fintype E] (l r : E → V) (a b : V) := ∑ e,hit l r a e*hit l r b e

private def four (a b c d : V) := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

private theorem three (l r : E → V) (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (e : E) :
    hit l r a e+hit l r b e+hit l r c e≤2 := by
  unfold hit; split_ifs <;> grind

private theorem shared [Fintype E] (l r : E → V) (a b c : V) :
    dist l r a b a c+2*bond l r b c=deg l r b+deg l r c := by
  dsimp only [dist,bond,deg]; rw [mul_sum,←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl
  intro e _; unfold hit; split_ifs <;> omega

private theorem separate [Fintype E] (l r : E → V) (a b c d : V) (distinct : four a b c d) :
    dist l r a b c d+2*(bond l r a c+bond l r a d+bond l r b c+bond l r b d)+
      bond l r a b+bond l r c d=deg l r a+deg l r b+deg l r c+deg l r d := by
  dsimp only [dist,bond,deg]; simp only [←sum_add_distrib,mul_sum]; apply sum_congr rfl; intro e _
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=distinct
  have abc:=three l r a b c ab ac bc e; have abd:=three l r a b d ab ad bd e
  have acd:=three l r a c d ac ad cd e; have bcd:=three l r b c d bc bd cd e
  have bits i : hit l r i e=0 ∨ hit l r i e=1 := by unfold hit; split_ifs <;> simp
  rcases bits a with ha|ha <;> rcases bits b with hb|hb <;> rcases bits c with hc|hc <;>
    rcases bits d with hd|hd <;> simp_all

private theorem incident [Fintype E] (l r : E → V) (a b c d : V) (v : four a b c d) :
    bond l r a b+bond l r a c+bond l r a d≤deg l r a := by
  dsimp only [bond,deg]; simp only [←sum_add_distrib]; apply sum_le_sum; intro e _
  dsimp [four] at v; unfold hit; split_ifs <;> grind

/-- **A separation floor tests one-name changes and disjoint two-mark rivals.**
Every pair of different two-name sets must disagree on at least $k$ of the
finite named edge readings. A common mark may be written first on both
sides; disjoint secrets are represented by four distinct names. No order is
read within a secret.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies query answers. This
whole-register separation test is local. Defined here. -/
def floor [Fintype E] (l r : E → V) (k : ℕ) :=
  (∀ a b c : V,a≠b → a≠c → b≠c → k≤dist l r a b a c) ∧
    ∀ a b c d : V,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → k≤dist l r a b c d

/-- **At regular degree at least four the closest two-mark rivals differ on exactly $2d-2$ rows.**
All query edges are on a finite list. Different vertices share at most one
query, and every vertex occurs in exactly $d$ queries with $d$ at least four.
One specified pair shares a query and a third distinct name exists. The
register separates every two different secrets by at least $2d-2$ answers,
and does not separate all secrets by $2d-1$. This includes disjoint rivals;
the price is measured in changed answers, not changed endpoint incidences.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite queries. The
regular distance result is local. Proved here. -/
theorem regular [Fintype E] (l r : E → V) (d : ℕ) (large : 4 ≤ d)
    (reg : ∀ i, deg l r i = d) (simple : ∀ i j, i ≠ j → bond l r i j ≤ 1)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (edge : bond l r b c = 1) :
    floor l r (2*d-2) ∧ ¬floor l r (2*d-1) := by
  constructor
  · constructor
    · intro i j k _ _ jk; have z:=shared l r i j k; rw [reg,reg] at z; have:=simple j k jk; omega
    · intro i j k t ij ik it jk jt kt
      have z:=separate l r i j k t ⟨ij,ik,it,jk,jt,kt⟩; simp only [reg] at z
      have:=simple i j ij; have:=simple i k ik; have:=simple i t it; have:=simple j k jk
      have:=simple j t jt; have:=simple k t kt; omega
  · intro h; have z:=h.1 a b c ab ac bc; have e:=shared l r a b c; rw [reg,reg,edge] at e; omega

/-- **In cubic designs a four-cycle with one or two internal chords gives the shorter distances.**
Every vertex has degree three, the query list is finite, and distinct names
share at most one query. For a floor of four, no two disjoint name pairs may
have all four cross edges and at least one within-pair edge. For a floor of
three, the forbidden configuration has both within-pair edges as well, a
four-clique. These are equivalences: absent those configurations no more
distant part of the query graph lowers the respective separation floor.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite queries. The
two cubic obstruction tests are local. Proved here. -/
theorem cubic [Fintype E] (l r : E → V) (reg : ∀ i, deg l r i = 3)
    (simple : ∀ i j, i ≠ j → bond l r i j ≤ 1) (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 4) :
    floor l r k ↔ ∀ a b c d, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      bond l r a c+bond l r a d+bond l r b c+bond l r b d=4 →
        bond l r a b+bond l r c d≤4-k := by
  constructor
  · intro h a b c d ab ac ad bc bd cd x; have e:=separate l r a b c d ⟨ab,ac,ad,bc,bd,cd⟩
    simp only [reg,x] at e; have:=h.2 _ _ _ _ ab ac ad bc bd cd; omega
  · intro h; constructor
    · intro i j t _ _ jt; have z:=shared l r i j t; simp only [reg] at z; have:=simple j t jt; omega
    · intro a b c d ab ac ad bc bd cd; have e:=separate l r a b c d ⟨ab,ac,ad,bc,bd,cd⟩
      simp only [reg] at e; have g:=h a b c d ab ac ad bc bd cd
      have:=simple a b ab; have:=simple a c ac; have:=simple a d ad; have:=simple b c bc
      have:=simple b d bd; have:=simple c d cd; omega

private theorem flip [Fintype E] (l r : E → V) (a b : V) : bond l r a b=bond l r b a := by
  simp only [bond,mul_comm]

/-- **Degree-two counters fail to distinguish two marks exactly on a four-cycle.**
Suppose the finite design gives every vertex degree two, and distinct names
share at most one counter. A positive separation floor is possible exactly
when no four distinct names form two pairs with all four cross edges. In
that case the floor is at least two: a distance of one cannot be the
minimum positive distance of a separating degree-two design.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named input queries.
The four-cycle obstruction is local. Proved here. -/
theorem cycles [Fintype E] (l r : E → V) (reg : ∀ i, deg l r i = 2)
    (simple : ∀ i j, i ≠ j → bond l r i j ≤ 1) :
    (floor l r 1 ↔ ∀ a b c d,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      bond l r a c+bond l r a d+bond l r b c+bond l r b d<4) ∧ (floor l r 1 → floor l r 2) := by
  have absent (h : floor l r 1) a b c d (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c)
      (bd : b≠d) (cd : c≠d) : bond l r a c+bond l r a d+bond l r b c+bond l r b d<4 := by
    have z:=separate l r a b c d ⟨ab,ac,ad,bc,bd,cd⟩; simp only [reg] at z
    have:=h.2 _ _ _ _ ab ac ad bc bd cd; omega
  have enough (h : ∀ a b c d,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      bond l r a c+bond l r a d+bond l r b c+bond l r b d<4) : floor l r 2 := by
    constructor
    · intro a b c _ _ bc; have z:=shared l r a b c; simp only [reg] at z; have:=simple b c bc; omega
    · intro a b c d ab ac ad bc bd cd; have v : four a b c d := ⟨ab,ac,ad,bc,bd,cd⟩
      have t:=h a b c d ab ac ad bc bd cd; have z:=separate l r a b c d v; simp only [reg] at z
      have i:=incident l r a b c d v
      have j:=incident l r b a c d (by dsimp [four] at *; tauto)
      have k:=incident l r c d a b (by dsimp [four] at *; tauto)
      have m:=incident l r d c a b (by dsimp [four] at *; tauto)
      rw [flip l r b a] at j; rw [flip l r c a,flip l r c b] at k
      rw [flip l r d c,flip l r d a,flip l r d b] at m; simp only [reg] at i j k m
      have:=simple a b ab; have:=simple c d cd; omega
  refine ⟨⟨absent,fun h => ?_⟩,fun h => enough (absent h)⟩
  have p:=enough h; exact ⟨fun a b c x y z => le_trans (by decide : 1≤2) (p.1 a b c x y z),
    fun a b c d x y z X Y Z => le_trans (by decide : 1≤2) (p.2 a b c d x y z X Y Z)⟩

private theorem incidence [Fintype E] [Fintype V] (l r : E → V) (distinct : ∀ e, l e ≠ r e)
    (w : V → ℕ) : ∑ i,w i*deg l r i=∑ e,(w (l e)+w (r e)) := by
  simp only [deg,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro e _
  have entry i : w i*hit l r i e=(if l e=i then w i else 0)+(if r e=i then w i else 0) := by
    have ne:=distinct e; dsimp [hit]; split_ifs <;> grind
  simp_rw [entry,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

/-- **Distance three forces a global query budget with an exact defect identity.**
Use finite named rosters of vertices and counters. Every counter has two
different endpoints, every vertex has degree at least two, and a third
vertex exists outside each pair. Suppose the two-mark register has distance
at least three. Five times the counter count exceeds six times the vertex
count by twice the total degree excess above three, plus the number of
counters joining two vertices of degree greater than two. In particular at
equality every high-degree vertex is cubic and every counter joins a
degree-two vertex to a cubic one. Repeated edges are allowed by this bound.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies queries on named
inputs. The budget defect and tight structure are local. Proved here. -/
theorem budget [Fintype E] [Fintype V] (l r : E → V) (distinct : ∀ e, l e ≠ r e)
    (minDegree : ∀ i, 2 ≤ deg l r i) (third : ∀ i j : V, ∃ a,a≠i ∧ a≠j) (safe : floor l r 3) :
    let high := fun i => 2<deg l r i
    let extra := fun i => deg l r i-3
    5*Fintype.card E=6*Fintype.card V+2*(∑ i,extra i)+
      ∑ e,if high (l e) ∧ high (r e) then 1 else 0 := by
  classical
  intro high extra
  let low:=fun i => if deg l r i=2 then 1 else 0
  have no e : ¬(deg l r (l e)=2 ∧ deg l r (r e)=2) := by
    rintro ⟨x,y⟩; obtain ⟨a,ai,aj⟩:=third (l e) (r e)
    have h:=safe.1 a (l e) (r e) ai aj (distinct e); have k:=shared l r a (l e) (r e)
    have edge : 1≤bond l r (l e) (r e) := by
      have single:=single_le_sum (s:=univ) (f:=fun j => hit l r (l e) j*hit l r (r e) j)
        (fun _ _ => Nat.zero_le _) (mem_univ e)
      simpa [bond,hit] using single
    omega
  have mass : (∑ i,deg l r i)=Fintype.card E*2 := by
    simpa using incidence l r distinct (fun _ => 1)
  have arr:=incidence l r distinct low
  have v i : deg l r i+low i=3+extra i := by
    have h:=minDegree i; dsimp [low,extra]; split_ifs <;> omega
  have vs:=sum_congr (s₁:=univ) rfl (fun i _ => v i)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at vs
  have eq e : low (l e)+low (r e)+(if high (l e) ∧ high (r e) then 1 else 0)=1 := by
    have h:=no e; have x:=minDegree (l e); have y:=minDegree (r e)
    dsimp [low,high]; split_ifs <;> omega
  have es:=sum_congr (s₁:=univ) rfl (fun e _ => eq e)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at es
  simp only [sum_add_distrib] at arr
  have ls : ∑ i,low i*deg l r i=2*∑ i,low i := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [low]; split_ifs <;> simp_all
  simp only [Nat.cast_id] at vs es
  omega

/-- **Alternating degree-two/degree-three designs attain the budget unless they contain a square.**
Use finite vertex and query sets in a simple design. There is a third name
outside each pair, and each query joins a vertex on the degree-two side to
one on the degree-three side. The proposed side of every vertex gives its
actual degree. Such a design has distance at least three and uses exactly six
counters per five vertices, $5m=6n$ for $m$ counters and $n$ vertices,
exactly when it contains no square on four distinct names. Together with
the budget bound, every square-free design of this
form is optimal among designs on the same roster with minimum degree two
and distance at least three.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named queries. The
square obstruction to attaining the budget is local. Proved here. -/
theorem tight [Fintype E] [Fintype V] (l r : E → V) (side : V → Bool)
    (reg : ∀ i, deg l r i = if side i then 3 else 2)
    (op : ∀ e, side (l e) ≠ side (r e)) (simple : ∀ i j, i ≠ j → bond l r i j ≤ 1)
    (third : ∀ i j : V, ∃ a, a ≠ i ∧ a ≠ j) :
    (floor l r 3 ∧ 5*Fintype.card E=6*Fintype.card V) ↔
      ∀ a b c d,a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
        bond l r a c+bond l r a d+bond l r b c+bond l r b d<4 := by
  have same i j (ij : i≠j) (eq : side i=side j) : bond l r i j=0 := by
    apply sum_eq_zero; intro e _; have ne:=op e; dsimp [hit]; split_ifs <;> grind
  have around a b c d (v : four a b c d) :
      3≤dist l r a b c d ↔ bond l r a c+bond l r a d+bond l r b c+bond l r b d<4 := by
    have D:=separate l r a b c d v; simp only [reg] at D
    obtain ⟨ab,ac,ad,bc,bd,cd⟩:=v
    have A:=same a b ab; have B:=same a c ac; have C:=same a d ad
    have X:=same b c bc; have Y:=same b d bd; have Z:=same c d cd
    have:=simple a b ab; have:=simple a c ac; have:=simple a d ad
    have:=simple b c bc; have:=simple b d bd; have:=simple c d cd
    cases h₁ : side a <;> cases h₂ : side b <;> cases h₃ : side c <;> cases h₄ : side d <;>
      simp only [h₁,h₂,h₃,h₄,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,
        Bool.false_eq_true,false_implies,true_implies] at A B C X Y Z D <;> omega
  constructor
  · rintro ⟨safe,_⟩ a b c d ab ac ad bc bd cd
    exact (around a b c d ⟨ab,ac,ad,bc,bd,cd⟩).mp (safe.2 a b c d ab ac ad bc bd cd)
  · intro noSq
    have safe : floor l r 3 := by
      constructor
      · intro a b c _ _ bc; have z:=shared l r a b c; have zero:=same b c bc
        simp only [reg] at z; have:=simple b c bc
        cases h₁ : side b <;> cases h₂ : side c <;> simp [h₁,h₂] at zero z <;> omega
      · intro a b c d ab ac ad bc bd cd
        exact (around a b c d ⟨ab,ac,ad,bc,bd,cd⟩).mpr (noSq a b c d ab ac ad bc bd cd)
    refine ⟨safe,?_⟩
    have md i : 2≤deg l r i := by rw [reg]; cases side i <;> decide
    have b:=budget l r (fun e eq => op e (congrArg side eq)) md third safe
    have ex i : deg l r i-3=0 := by rw [reg]; cases side i <;> decide
    have ww e : ¬(2<deg l r (l e) ∧ 2<deg l r (r e)) := by
      have h:=op e; rw [reg,reg]
      cases hu : side (l e) <;> cases hv : side (r e) <;> simp [hu,hv] at h ⊢
    simpa [ex,ww] using b

end EdgeCounter
