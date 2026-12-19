/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic

/-!
# Integral pair counts across a binary ticket hierarchy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan considers joint readings on pairs of labels. The
local-to-global construction for prescribed agreement counts is local.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.HierarchicalTicketAgreement

/-- **Two stocks of labelled tickets and proposed joint counts on a binary hierarchy.**
At a leaf the three entries are its first stock, second stock, and desired count of
pairs internal to the leaf. A fork specifies an internal count for the whole fork,
then the two child audits. Each ticket label is the path from the root to a leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan tests two outputs on a finite alphabet. These integral
hierarchical audits are defined here. -/
inductive Audit where
  | leaf (first second both : ℕ)
  | fork (both : ℕ) (l r : Audit)

/-- **Number of pairs demanded inside the current cluster.**
A pair is internal when both its tickets belong to that cluster; they need not have
the same leaf label. A proposed number need not be attainable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan uses finite output events. This local count is defined
here. -/
def quota : Audit → ℕ
  | .leaf _ _ z | .fork z _ _ => z

/-- **The multiset of leaf addresses in a selected stock.**
False selects the first stock and true the second. Left and right prepend a zero and
one respectively to the addresses of their tickets. Multiplicities are integers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan works with finite labelled outputs. This pair of ticket
stocks is defined here. -/
def stock : Audit → Bool → Multiset (List Bool)
  | .leaf a b _, s => Multiset.replicate (if s then b else a) []
  | .fork _ l r, s => (stock l s).map (List.cons false) + (stock r s).map (List.cons true)

/-- **Local capacity tests for all cluster quotas in one audit.**
At a leaf the quota must fit in both stocks. At a fork, subtract the two child
quotas from its quota. The remainder must be nonnegative and fit in the sum of the
two opposite-direction capacities: in each direction take the smaller of the unused
first stock of one child and the unused second stock of the other. An unused stock
is truncated at zero. Every child must itself pass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan considers events on pairs of outputs. The two-direction
capacity tests are defined here. -/
def fits : Audit → Prop
  | .leaf a b z => z ≤ a ∧ z ≤ b
  | .fork z l r => fits l ∧ fits r ∧ quota l + quota r ≤ z ∧
      z ≤ quota l + quota r +
        min ((stock l false).card - quota l) ((stock r true).card - quota r) +
        min ((stock r false).card - quota r) ((stock l true).card - quota l)

/-- **Read the joint stock inside each cluster of a ticket bank.**
The root counts all pairs. To inspect a child, keep pairs whose two first address bits
both name that child, strip those bits, and continue. The predicate asks for these
observed counts to equal the audit at every node, including every leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan compares finite event counts. This simultaneous readback
is defined here. -/
def reads : Audit → Multiset (List Bool × List Bool) → Prop
  | .leaf _ _ z, M => M.card = z
  | .fork z l r, M =>
      let child := fun b ↦ Multiset.filterMap (fun u : List Bool × List Bool ↦ match u with
        | (x::p, y::q) => if x = b ∧ y = b then some (p,q) else none
        | _ => none) M
      M.card = z ∧ reads l (child false) ∧ reads r (child true)

private abbrev W := List Bool
private abbrev Bank := Multiset (W × W)
private def tag (a b : Bool) (M : Bank) : Bank := M.map (fun x ↦ (a::x.1,b::x.2))
private def cut (b : Bool) (M : Bank) : Bank := M.filterMap (fun u ↦ match u with
  | (x::p,y::q) => if x = b ∧ y = b then some (p,q) else none
  | _ => none)

private theorem cutTag (b a c : Bool) (M : Bank) :
    cut b (tag a c M) = if a = b ∧ c = b then M else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp [cut,tag]
  | cons x M ih =>
    rcases x with ⟨i,j⟩
    by_cases h : a = b ∧ c = b <;> simpa [cut,tag,h] using ih

private theorem choosePairs (L R : Multiset W) (k : ℕ) (hk : k ≤ min L.card R.card) :
    ∃ (U : Bank) (a b : Multiset W), U.card = k ∧
      U.map Prod.fst + a = L ∧ U.map Prod.snd + b = R := by
  induction L using Quot.inductionOn with | _ l =>
   induction R using Quot.inductionOn with | _ r =>
    change k ≤ min l.length r.length at hk
    have ll : (l.take k).length = k := by simp [List.length_take,(le_min_iff.mp hk).1]
    have rr : (r.take k).length = k := by simp [List.length_take,(le_min_iff.mp hk).2]
    refine ⟨↑((l.take k).zip (r.take k)),↑(l.drop k),↑(r.drop k),?_,?_,?_⟩
    · simp [List.length_zip,ll,rr]
    · rw [Multiset.map_coe,List.map_fst_zip (by omega),Multiset.coe_add,List.take_append_drop]; rfl
    · rw [Multiset.map_coe,List.map_snd_zip (by omega),Multiset.coe_add,List.take_append_drop]; rfl

private theorem build (D : Audit) (ok : fits D) :
    ∃ (M : Bank) (a b : Multiset W), M.card = quota D ∧ reads D M ∧
      M.map Prod.fst + a = stock D false ∧ M.map Prod.snd + b = stock D true := by
  induction D with
  | leaf x y z =>
    obtain ⟨h,g⟩ := ok
    refine ⟨Multiset.replicate z ([],[]),Multiset.replicate (x-z) [],
      Multiset.replicate (y-z) [],by simp [quota],by simp [reads],?_,?_⟩
    · simp [stock,← Multiset.replicate_add,Nat.add_sub_of_le h]
    · simp [stock,← Multiset.replicate_add,Nat.add_sub_of_le g]
  | fork z l r il ir =>
    obtain ⟨lh,rh,low,high⟩ := ok
    obtain ⟨L,a,b,Lz,readL,la,lb⟩ := il lh
    obtain ⟨R,c,d,Rz,readR,rc,rd⟩ := ir rh
    have size {M : Bank} (f : W × W → W) {s h : Multiset W} (e : M.map f + s = h) :
        h.card = M.card + s.card := by rw [← e,Multiset.card_add,Multiset.card_map]
    rw [size _ la,size _ rd,size _ rc,size _ lb,Lz,Rz] at high
    let k := min (z-quota l-quota r) (min a.card d.card)
    let j := z-quota l-quota r-k
    have kl : k ≤ min a.card d.card := min_le_right ..
    have jl : j ≤ min c.card b.card := by dsimp [j,k]; omega
    obtain ⟨U,a',d',Uz,ua,ud⟩ := choosePairs a d k kl
    obtain ⟨V,c',b',Vz,vc,vb⟩ := choosePairs c b j jl
    let M := tag false false L + tag true true R + tag false true U + tag true false V
    have num : M.card = z := by simp [M,tag,Lz,Rz,Uz,Vz]; dsimp [j,k]; omega
    have plus h (X Y : Bank) : cut h (X+Y) = cut h X + cut h Y := Multiset.filterMap_add ..
    have fstTag (x y : Bool) (S : Bank) :
        (tag x y S).map Prod.fst = (S.map Prod.fst).map (List.cons x) := by simp [tag]
    have sndTag (x y : Bool) (S : Bank) :
        (tag x y S).map Prod.snd = (S.map Prod.snd).map (List.cons y) := by simp [tag]
    refine ⟨M,a'.map (List.cons false)+c'.map (List.cons true),
      b'.map (List.cons false)+d'.map (List.cons true),num,?_,?_,?_⟩
    · change M.card=z ∧ reads l (cut false M) ∧ reads r (cut true M)
      simpa [num,M,plus,cutTag] using And.intro num (And.intro readL readR)
    · simp only [stock,←la,←rc,←ua,←vc,M,Multiset.map_add,fstTag]; ac_rfl
    · simp only [stock,←lb,←rd,←ud,←vb,M,Multiset.map_add,sndTag]; ac_rfl

/-- **Local crossing capacities realize an entire binary hierarchy on unsplit tickets.**
Give both leaf stocks and an internal-pair quota for each node of any finite binary
hierarchy. Assume the root quota equals both total stocks. If every local capacity
test passes, a single bank of ordered ticket pairs uses each stock exactly and gives
all the specified joint counts, simultaneously down to the leaves. The bank need
not arise by separately maximal matching at each level; quotas may leave surplus in
opposite stocks in different subtrees. No fractional matching or replication is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64. Vadhan tests pairs of finite outputs. The integral gluing of
prescribed joint counts across a binary hierarchy is proved here. -/
theorem realize (D : Audit) (ok : fits D) (first : (stock D false).card = quota D)
    (second : (stock D true).card = quota D) : ∃ M : Multiset (List Bool × List Bool),
    M.map Prod.fst = stock D false ∧ M.map Prod.snd = stock D true ∧ reads D M := by
  obtain ⟨M,a,b,num,audit,L,R⟩ := build D ok
  have van {v s : Multiset W} (f : W × W → W) (e : M.map f + v = s) (q : s.card=quota D) : v=0 := by
    rw [←e,Multiset.card_add,Multiset.card_map,num] at q
    exact Multiset.card_eq_zero.mp (by omega)
  rw [van _ L first,add_zero] at L
  rw [van _ R second,add_zero] at R
  exact ⟨M,L,R,audit⟩

end MathlibExt.Combinatorics.HierarchicalTicketAgreement
