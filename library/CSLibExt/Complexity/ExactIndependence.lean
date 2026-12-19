/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.CliqueVerify
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Exact independence number at both second levels of the polynomial hierarchy

Prepending one set bit increments the unary target without modifying a graph bit. The two
quantifier orders therefore need the same independent-set verifier, on two related headers.
Soundness uses the fact that a larger independent set contains one of the next exact size.
-/

@[expose] public section

namespace Cslib.Complexity.ExactIndependence
open Cslib.Complexity.Karp Cslib.Complexity.Karp.KGVerify Cslib.Complexity.Classes
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **Exact independence number as a bitstring language.**
A graph instance gives a unary target $k$, a unary vertex count $n$, and one adjacency bit per
unordered pair. Accept exactly the well-formed instances whose finite simple graph has
independence number $k$. In particular an empty graph on zero vertices has optimum zero, and a
malformed encoding is rejected rather than interpreted as such a graph.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.1, Examples 5.2–5.3, pp. 91–92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The graph representation is fixed here. -/
noncomputable def exactDec : DecisionProblem := kgDec fun _ k G => G.indepNum = k

private theorem threshold {n k} (G : SimpleGraph (Fin n)) :
    (∃ s, G.IsNIndepSet k s) ↔ k ≤ G.indepNum := by
  constructor
  · rintro ⟨s,h⟩; rw [←h.card_eq]; exact h.isIndepSet.card_le_indepNum
  · intro le; obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq (le.trans_eq hs.card_eq.symm)
    exact ⟨t,fun _ hi _ hj ne => hs.isIndepSet (sub hi) (sub hj) ne,card⟩
private theorem bump (k n : ℕ) (bits : List Bool) :
    true :: encodeKG k n bits = encodeKG (k+1) n bits := by simp [encodeKG,List.replicate_succ]
private theorem lowHigh (x : Bits) : exactDec x = true ↔
    indSetDec x = true ∧ indSetDec (true::x) = false := by
  classical
  have enc (k n : ℕ) (bs : Bits) : exactDec (encodeKG k n bs) = true ↔
      indSetDec (encodeKG k n bs) = true ∧ indSetDec (true :: encodeKG k n bs) = false := by
    rw [bump,←Bool.not_eq_true]
    simp only [exactDec,indSetDec,kgDec_encodeKG_eq_true,threshold]; omega
  constructor
  · intro h; obtain ⟨k,n,bs,rfl,_,_⟩ := (of_decide_eq_true h); exact (enc k n bs).mp h
  · rintro h; obtain ⟨k,n,bs,rfl,_,_⟩ := (of_decide_eq_true h.1); exact (enc k n bs).mpr h
private theorem anyMask {x w : Bits} (h : kgCheck .indep x w = true) : indSetDec x = true := by
  obtain ⟨k,n,bs,rfl,hl,hs⟩ := exists_setOk h
  exact kgDec_encodeKG_eq_true.mpr ⟨hl,(indep_iff ..).mpr hs⟩

/-- **Two-mask verifier for optimum independent-set size.**
Given an encoded graph instance $x$, a proposed witness $u$ and a challenge $v$, check that $u$
selects an independent set of the stated size and that $v$ fails the same test after incrementing
the target. Extra bits beyond the vertex count are ignored by each set test; a short witness
cannot pass. A malformed graph never passes the first test.

Source: Arora–Barak, 8 January 2007 joint web draft, §5.1, Examples 5.2–5.3, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book rules out all larger sets;
here it suffices to test sets of size exactly one more than the target. -/
def judge (x u v : List Bool) : Bool := kgCheck .indep x u && !(kgCheck .indep (true::x) v)

/-- **Both orders of the two bounded quantifiers characterize the optimum.**
For every input $x$, membership is equivalent both to a witness passing against every challenge
and to every challenge admitting a passing witness. All words in both blocks can be bounded by
$|x|+1$. In the universal-first direction no witness may excuse a genuine challenge of size
$k+1$; in the opposite direction one fixed maximum set serves every challenge.

Source: Arora–Barak, 8 January 2007 joint web draft, §5.1, Examples 5.2–5.3, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the two displayed/outlined
criteria with explicit polynomial witness lengths for the binary graph encoding. -/
theorem quantifier_orders (x : List Bool) :
    (exactDec x = true ↔ ∃ u : List Bool, u.length ≤ x.length+1 ∧
      ∀ v : List Bool, v.length ≤ x.length+1 → judge x u v = true) ∧
    (exactDec x = true ↔ ∀ v : List Bool, v.length ≤ x.length+1 →
      ∃ u : List Bool, u.length ≤ x.length+1 ∧ judge x u v = true) := by
  let A := fun u : Bits => u.length ≤ x.length+1 ∧ kgCheck .indep x u = true
  let B := fun v : Bits => v.length ≤ x.length+1 ∧ kgCheck .indep (true::x) v = true
  have lo : indSetDec x = true ↔ ∃ u, A u := by
    refine ⟨fun h => ?_,fun ⟨u,_,yes⟩ => anyMask yes⟩
    obtain ⟨u,le,ok⟩ := (indSetDec_iff x).mp h; exact ⟨u,by omega,ok⟩
  have hi : indSetDec (true::x) = true ↔ ∃ v, B v := indSetDec_iff _
  have no : indSetDec (true::x) = false ↔ ¬∃ v, B v := by
    rw [←hi]; cases indSetDec (true::x) <;> simp
  have both := (lowHigh x).trans (and_congr lo no)
  have neg (b : Bool) : b = false ↔ ¬b = true := by cases b <;> simp
  rw [both]; dsimp only [A,B]; simp only [judge,Bool.and_eq_true,Bool.not_eq_true',neg]; constructor
  · constructor
    · rintro ⟨⟨u,le,h⟩,no⟩; exact ⟨u,le,fun v lv => ⟨h,fun yes => no ⟨v,lv,yes⟩⟩⟩
    · rintro ⟨u,le,h⟩; exact ⟨⟨u,le,(h [] (by simp)).1⟩,fun ⟨v,lv,yes⟩ => (h v lv).2 yes⟩
  · constructor
    · rintro ⟨⟨u,le,h⟩,no⟩; exact fun v lv => ⟨u,le,h,fun yes => no ⟨v,lv,yes⟩⟩
    · intro h; obtain ⟨u,le,ok,_⟩ := h [] (by simp)
      exact ⟨⟨u,le,ok⟩,fun ⟨v,lv,yes⟩ => by obtain ⟨_,_,_,no⟩ := h v lv; exact no yes⟩

-- Read the two conclusion-specific witness fields from the canonical encoding of (input, rows).
private def firstW (s : Bits) := unframeBits (field true false s)
private def restW (s : Bits) := field false true s
private def raw (swap : Bool) (s : Bits) :=
  let x := firstW s
  let a := firstW (restW s)
  let b := firstW (restW (restW s))
  if swap then judge x b a else judge x a b
private theorem firstFrame (x r : Bits) : firstW (delimit (bitEncode x) ++ r) = x := by
  simp [firstW,field_delimit,unframeBits_encode]
private theorem restFrame (x r : Bits) : restW (delimit x ++ r) = r := by simp [restW,field_delimit]
private theorem raw_two (s : Bool) (x a b : Bits) : raw s (bitEncode (x,[a,b])) =
    if s then judge x b a else judge x a b := by
  change raw s (delimit (bitEncode x) ++
    (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ []))) = _
  simp only [raw,firstFrame,restFrame]
private theorem pairPoly {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (f s,g s) := by
  apply polyDecode; change IsPolyTime (fun s => delimit (bitEncode (f s)) ++ bitEncode (g s))
  exact polyAppend ((hf.comp polyEncode).comp polyDelimit) (hg.comp polyEncode)
private theorem rawPoly (s : Bool) : IsPolyTime (raw s) := by
  have hx : IsPolyTime firstW := (polyField _ _).comp (polyBlocks _ _ _)
  have hr : IsPolyTime restW := polyField _ _
  have ha := hr.comp hx; have hb := (hr.comp hr).comp hx
  have hinc : IsPolyTime (fun t => true :: firstW t) := polyAppend (polyConst [true]) hx
  have combine {a b : Bits → Bits} (pa : IsPolyTime a) (pb : IsPolyTime b) :
      IsPolyTime (fun t => judge (firstW t) (a t) (b t)) :=
    IsPolyTime.combine (fun u v => u && !v) ((pairPoly hx pa).comp (isPolyTime_kgCheck .indep))
      ((pairPoly hinc pb).comp (isPolyTime_kgCheck .indep))
  cases s; exacts [combine ha hb,combine hb ha]

/-- **Exact independent-set size belongs to both second hierarchy levels.**
The bitstring language of exact independence numbers belongs to the existential-first and
universal-first second levels, using polynomial-time multi-stack verifiers under the canonical
encoding of an input and a list of witnesses. Both blocks use the polynomial $N+1$ for input
length $N$. The conclusion is unconditional and is membership, not hardness or completeness.

Source: Arora–Barak, joint 8 January 2007 web draft, §5.1, Examples 5.2 and 5.3, p. 92,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives the two set criteria;
here the list framing, target increment and polynomial-time matrix are checked explicitly. -/
theorem second_levels : exactDec ∈ SigmaK 2 ∧ exactDec ∈ PiK 2 := by
  have poly (s : Bool) : IsPolyTime (fun z : Bits × List Bits => raw s (bitEncode z)) :=
    polyEncode.comp (rawPoly s)
  constructor
  · refine ⟨Polynomial.X+1,_,poly false,fun x => ?_⟩
    simpa [AltQuant,raw_two] using (quantifier_orders x).1
  · refine ⟨Polynomial.X+1,_,poly true,fun x => ?_⟩
    simpa [AltQuant,raw_two] using (quantifier_orders x).2

end Cslib.Complexity.ExactIndependence
