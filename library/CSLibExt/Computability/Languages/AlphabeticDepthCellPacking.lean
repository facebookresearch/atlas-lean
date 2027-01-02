/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Earliest dyadic packing of prescribed alphabetic codeword depths -/

@[expose] public section
namespace DepthCells

/-- **The earliest scan outputs one numerical block index per length and its final right endpoint.**
The index is a prefix index if all lengths are at most $D$ and the end is at most $2^D$.
At full depth $D$ a length-$l$ binary word with integer value $p$ occupies the aligned
half-open block starting at $p 2^{D-l}$. Each new block starts at or after the cursor.
The prescribed lengths are interpreted as bit counts under the same two conditions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word prefixes. Defined here. -/
def scan (D : Nat) : List Nat → Nat → List Nat × Nat
  | [],c => ([],c)
  | l::s,c =>
    let w := 2^(D-l); let p := c ⌈/⌉ w; let t := scan D s ((p+1)*w)
    (p::t.1,t.2)

/-- **A legal layout places aligned numerical blocks in increasing order.** The end is an
exclusive upper limit. Gaps and unused positions are allowed. When all lengths are at most
`D` and the end fits in the full-depth array, the blocks represent prefixes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
binary prefixes. Defined here. -/
def Legal (D : Nat) : List Nat → List Nat → Nat → Nat → Prop
  | [],[],c,H => c≤H
  | l::s,p::ps,c,H => c≤p*2^(D-l) ∧ Legal D s ps ((p+1)*2^(D-l)) H
  | _,_,_,_ => False

/-- **The layout fits precisely when its earliest possible end is within the full-depth array.**
The final end is minimal even for a nonzero cursor. For the coding interpretation, assume every
requested length is at most `D` and the end fits in the full-depth array. Each block then has a
valid prefix index, and a full-depth rank has that prefix exactly when it lies in the block.
The returned ordered, disjoint blocks give an alphabetic code whenever one exists under these
conditions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
prefixes of words. Proved here. -/
theorem packing (D : Nat) (depths : List Nat) (start : Nat) :
    let z := scan D depths start
    (∀ H,(∃ ps,Legal D depths ps start H) ↔ z.2≤H) ∧ Legal D depths z.1 start z.2 ∧
    ∀ l≤D,let w := 2^(D-l)
      (∀ p x,x/w=p ↔ p*w≤x ∧ x<(p+1)*w) ∧ (∀ p,(p+1)*w≤2^D ↔ p<2^l) := by
  intro z
  have relax {s ps : List Nat} {c H d K : Nat} (ok : Legal D s ps c H) (low : d≤c) (high : H≤K) :
      Legal D s ps d K := by
    induction s generalizing ps c d with
    | nil => cases ps with | nil => exact low.trans (ok.trans high) | cons => contradiction
    | cons l s ih => cases ps with
      | nil => contradiction
      | cons p ps => exact ⟨low.trans ok.1,ih ok.2 le_rfl⟩
  have valid (ds : List Nat) (c) : Legal D ds (scan D ds c).1 c (scan D ds c).2 := by
    induction ds generalizing c with
    | nil => exact le_rfl
    | cons l s ih =>
      refine ⟨?_,ih _⟩; rw [Nat.mul_comm]; exact (ceilDiv_le_iff_le_mul (by positivity)).1 le_rfl
  have lower {ds ps : List Nat} {c H} (ok : Legal D ds ps c H) : (scan D ds c).2≤H := by
    induction ds generalizing ps c with
    | nil => cases ps with | nil => exact ok | cons => contradiction
    | cons l s ih => cases ps with
      | nil => contradiction
      | cons p ps =>
        obtain ⟨bound,h⟩ := ok; let w := 2^(D-l)
        have le : c ⌈/⌉ w≤p := (ceilDiv_le_iff_le_mul (by positivity)).2
          (by simpa [mul_comm,w] using bound)
        exact ih (relax h (Nat.mul_le_mul_right w (Nat.succ_le_succ le)) le_rfl)
  refine ⟨fun H => ⟨fun ⟨ps,h⟩ => lower h,fun le => ⟨_,relax (valid depths start) le_rfl le⟩⟩,
    valid depths start,?_⟩
  intro l lim w; have wp : 0<w := by dsimp [w]; positivity
  refine ⟨fun p x => ⟨fun h => ?_,fun ⟨a,b⟩ => Nat.div_eq_of_lt_le a b⟩,?_⟩
  · have t := (Nat.div_eq_iff wp).1 h; rw [Nat.succ_mul]; omega
  · intro p; have e : 2^D=2^l*w := by dsimp [w]; rw [←pow_add]; congr 1; omega
    rw [e,Nat.mul_le_mul_right_iff wp]; omega

/-- **In a legal layout with every bit length between $1$ and $D$ inclusive, every completion of
an earlier prefix precedes every later one.** The word of such a length $l$ at index $p$ has
precisely the full-depth integer ranks whose quotient by its block width is $p$. Ranks in the
statement are bounded by the full array. For these lengths the disjointness permits decoding
without inspecting a document boundary. The arithmetic order of the quotient blocks stated below
needs no bound on the lengths.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word prefixes. Proved here. -/
theorem alphabetic (D : Nat) (ls ps : List Nat) (fits : Legal D ls ps 0 (2 ^ D)) :
    (ls.zip ps).Pairwise (fun u v => ∀ x y : Fin (2^D),
      x.val/2^(D-u.1)=u.2 → y.val/2^(D-v.1)=v.2 → x.val<y.val) := by
  have order (ds qs : List Nat) (c H : Nat) (ok : Legal D ds qs c H) :
      (∀ pair ∈ ds.zip qs,c≤pair.2*2^(D-pair.1)) ∧
      (ds.zip qs).Pairwise (fun u v => (u.2+1)*2^(D-u.1)≤v.2*2^(D-v.1)) := by
    induction ds generalizing qs c with
    | nil => simp
    | cons l ds ih => cases qs with
      | nil => contradiction
      | cons p qs => obtain ⟨low,rest⟩ := ih qs _ ok.2
                     have bound := ok.1
                     simp only [List.zip_cons_cons,List.mem_cons,List.pairwise_cons]
                     exact ⟨fun q h => h.elim (fun e => e ▸ bound) (fun h =>
                       (bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ p))).trans (low _ h)),
                       low,rest⟩
  apply (order ls ps 0 (2^D) fits).2.imp
  intro u v ord x y xp yp
  have xl := (Nat.div_eq_iff (by positivity)).1 xp
  have yl := (Nat.div_eq_iff (by positivity)).1 yp
  rw [Nat.succ_mul] at ord
  have positive : 0<(2:Nat)^(D-u.1) := by positivity
  omega

end DepthCells
