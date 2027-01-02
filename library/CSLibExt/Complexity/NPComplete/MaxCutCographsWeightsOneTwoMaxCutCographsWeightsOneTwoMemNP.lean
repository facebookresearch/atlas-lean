/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwoDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAX CUT for cographs with edge weights 1 and 2 belongs to NP

This module proves `maxCutCographsWeightsOneTwo_mem_NP`.

For a decoded instance `(n, L, K)`, a list of vertices specifies one side of the cut.
The verifier checks that the edges form a simple graph on `0, ..., n - 1`, that every weight is
`1` or `2`, and that `K` is positive. It rules out induced paths on four vertices by ranging over
edge endpoints, not over all `n` vertices. It checks that the listed vertices are in range and
sums the weights of the edges with exactly one endpoint on the list, requiring a sum of at least
`K`.

A yes-instance has an accepted certificate of encoded length at most the length of the canonical
instance encoding: list just the endpoints on the chosen side, since isolated vertices do not
affect the cut.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

section Helpers

/-! ### Induced paths on four vertices -/

/-- Some entry of `L` is `(u, v)` or `(v, u)`. -/
private def memL (L : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ L ∨ (v, u) ∈ L)

/-- Test the edges and nonedges of `a - b - c - d` and inequality of nonconsecutive vertices. -/
private def p4B (E : List (ℕ × ℕ)) (a b c d : ℕ) : Bool :=
  memL E a b && memL E b c && memL E c d && !memL E a c && !memL E b d &&
    !memL E a d && !decide (a = c) && !decide (b = d) && !decide (a = d)

private def endpoints (E : List (ℕ × ℕ)) : List ℕ :=
  E.flatMap fun e => [e.1, e.2]

private def noP4 (E : List (ℕ × ℕ)) : Bool :=
  let V := endpoints E
  V.all fun a => V.all fun b => V.all fun c => V.all fun d => !p4B E a b c d

/-- `x` is an endpoint of an edge of `E`. -/
private def IsEnd (E : List (ℕ × ℕ)) (x : ℕ) : Prop :=
  ∃ g ∈ E, g.1 = x ∨ g.2 = x

private theorem check_p4 (E : List (ℕ × ℕ)) : noP4 E = true ↔
    ∀ a, IsEnd E a → ∀ b, IsEnd E b → ∀ c, IsEnd E c → ∀ d, IsEnd E d →
      p4B E a b c d = false := by
  have mem (x : ℕ) : x ∈ endpoints E ↔ IsEnd E x := by
    simp [endpoints, IsEnd, eq_comm]
  simp only [noP4, List.all_eq_true, mem, Bool.not_eq_true']

private theorem memL_iff (L : List (ℕ × ℕ)) (u v : ℕ) :
    memL L u v = true ↔ (u, v) ∈ L ∨ (v, u) ∈ L :=
  decide_eq_true_iff

private theorem graph_adj (n : ℕ) (E : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ u ≠ v ∧ memL E u v = true := by
  rw [memL_iff]
  exact Iff.rfl

private theorem memL_adj {n : ℕ} {E : List (ℕ × ℕ)} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (u v : Fin n) : memL E u v = true ↔ (Cslib.Complexity.Karp.edgeGraph n E).Adj u v := by
  rw [graph_adj]
  constructor
  · intro hm
    refine ⟨fun h => ?_, hm⟩
    subst h
    rcases (memL_iff _ _ _).1 hm with h | h <;> exact hloop _ h rfl
  · exact fun h => h.2

private theorem isEnd_of_memL {E : List (ℕ × ℕ)} {u v : ℕ} (h : memL E u v = true) :
    IsEnd E u ∧ IsEnd E v := by
  rcases (memL_iff E u v).1 h with h | h
  · exact ⟨⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩⟩
  · exact ⟨⟨_, h, Or.inr rfl⟩, ⟨_, h, Or.inl rfl⟩⟩

private theorem cograph_sound {n : ℕ} {E : List (ℕ × ℕ)} (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (hp : noP4 E = true) :
    ¬ (SimpleGraph.pathGraph 4).IsIndContained (Cslib.Complexity.Karp.edgeGraph n E) := by
  rw [check_p4] at hp
  rintro ⟨f⟩
  have hab : ∀ x y : Fin 4,
      memL E (f x) (f y) = true ↔ (x.val + 1 = y.val ∨ y.val + 1 = x.val) :=
    fun x y => by
      rw [memL_adj hloop, f.map_adj_iff, SimpleGraph.pathGraph_adj]
  have hend : ∀ x : Fin 4, IsEnd E (f x) := by
    have h01 := isEnd_of_memL ((hab 0 1).2 (by decide))
    have h23 := isEnd_of_memL ((hab 2 3).2 (by decide))
    intro x
    fin_cases x
    · exact h01.1
    · exact h01.2
    · exact h23.1
    · exact h23.2
  have hne : ∀ x y : Fin 4, x ≠ y → ((f x : ℕ) = f y) = False := fun x y h =>
    eq_false fun e => h (f.injective (Fin.ext e))
  have hpos : ∀ x y : Fin 4, (x.val + 1 = y.val ∨ y.val + 1 = x.val) →
      memL E (f x) (f y) = true := fun x y h => (hab x y).2 h
  have hneg : ∀ x y : Fin 4, ¬ (x.val + 1 = y.val ∨ y.val + 1 = x.val) →
      memL E (f x) (f y) = false := fun x y h => by
    rw [Bool.eq_false_iff]
    exact fun h' => h ((hab x y).1 h')
  have := hp _ (hend 0) _ (hend 1) _ (hend 2) _ (hend 3)
  simp only [p4B, hpos 0 1 (by decide), hpos 1 2 (by decide), hpos 2 3 (by decide),
    hneg 0 2 (by decide), hneg 1 3 (by decide), hneg 0 3 (by decide),
    hne 0 2 (by decide), hne 1 3 (by decide), hne 0 3 (by decide)] at this
  simp at this

private theorem cograph_complete {n : ℕ} {E : List (ℕ × ℕ)}
    (hwf : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfree : ¬ (SimpleGraph.pathGraph 4).IsIndContained (Cslib.Complexity.Karp.edgeGraph n E)) :
    noP4 E = true := by
  set H := Cslib.Complexity.Karp.edgeGraph n E
  have hadj : ∀ u v : Fin n, memL E u v = true ↔ H.Adj u v :=
    memL_adj fun e he => (hwf e he).2.2
  refine (check_p4 _).2 ?_
  have hlt : ∀ x, IsEnd E x → x < n := by
    rintro x ⟨g, hg, hx⟩
    obtain ⟨h1, h2, -⟩ := hwf g hg
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  intro a ha b hb c hc d hd
  obtain ⟨ua, rfl⟩ : ∃ u : Fin n, u.val = a := ⟨⟨a, hlt a ha⟩, rfl⟩
  obtain ⟨ub, rfl⟩ : ∃ u : Fin n, u.val = b := ⟨⟨b, hlt b hb⟩, rfl⟩
  obtain ⟨uc, rfl⟩ : ∃ u : Fin n, u.val = c := ⟨⟨c, hlt c hc⟩, rfl⟩
  obtain ⟨ud, rfl⟩ : ∃ u : Fin n, u.val = d := ⟨⟨d, hlt d hd⟩, rfl⟩
  rw [Bool.eq_false_iff]
  intro hp
  simp only [p4B, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hac⟩, hbd⟩, had⟩, hnac⟩, hnbd⟩, hnad⟩ := hp
  have Hab := (hadj ua ub).1 hab
  have Hbc := (hadj ub uc).1 hbc
  have Hcd := (hadj uc ud).1 hcd
  have Hac : ¬ H.Adj ua uc := fun h => by simp [(hadj ua uc).2 h] at hac
  have Hbd : ¬ H.Adj ub ud := fun h => by simp [(hadj ub ud).2 h] at hbd
  have Had : ¬ H.Adj ua ud := fun h => by simp [(hadj ua ud).2 h] at had
  have Hca : ¬ H.Adj uc ua := fun h => Hac h.symm
  have Hdb : ¬ H.Adj ud ub := fun h => Hbd h.symm
  have nab : ua ≠ ub := Hab.ne
  have nbc : ub ≠ uc := Hbc.ne
  have ncd : uc ≠ ud := Hcd.ne
  have nac : ua ≠ uc := fun h => hnac (congrArg Fin.val h)
  have nbd : ub ≠ ud := fun h => hnbd (congrArg Fin.val h)
  have nad : ua ≠ ud := fun h => hnad (congrArg Fin.val h)
  apply hfree
  refine SimpleGraph.Embedding.isIndContained ⟨⟨![ua, ub, uc, ud], ?_⟩, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp_all [nab.symm, nbc.symm, ncd.symm, nac.symm, nbd.symm, nad.symm]
  · intro x y
    rw [SimpleGraph.pathGraph_adj]
    have Hba := Hab.symm
    have Hcb := Hbc.symm
    have Hdc := Hcd.symm
    have Hda : ¬ H.Adj ud ua := fun h => Had h.symm
    clear hadj hfree hab hbc hcd hac hbd had
    change H.Adj (![ua, ub, uc, ud] x) (![ua, ub, uc, ud] y) ↔ _
    fin_cases x <;> fin_cases y <;> simp_all

/-! ### The decoded cut check -/

/-- The entry `t` has exactly one endpoint listed in `S`. -/
private def crossB (S : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide ((t.1 ∈ S ∧ t.2.1 ∉ S) ∨ (t.1 ∉ S ∧ t.2.1 ∈ S))

private def check (i : MaxCutCographsWeightsOneTwoInstance) (S : List ℕ) : Bool :=
  let E := edges i
  decide (E.dedup = E ∧
    (∀ e ∈ E, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
    (∀ e ∈ i.2.1, e.2.2 = 1 ∨ e.2.2 = 2) ∧ noP4 E = true ∧ 0 < i.2.2 ∧
    (∀ v ∈ S, v < i.1) ∧ i.2.2 ≤ ((i.2.1.filter (crossB S)).map fun e => e.2.2).sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem checkPoly : PolyRaw (fun z : MaxCutCographsWeightsOneTwoInstance × List ℕ =>
    check z.1 z.2) := by
  unfold check crossB
  simp only [Bool.decide_and, List.decide_forall_mem, Bool.decide_or, ne_eq, decide_not,
    Bool.decide_eq_true]
  unfold edges noP4 endpoints p4B memL
  simp only [Bool.decide_or]
  fun_prop

private theorem check_sound (i : MaxCutCographsWeightsOneTwoInstance) (S : List ℕ)
    (h : check i S = true) : WellFormed i ∧ MaxCutCographsWeightsOneTwoFeasible i := by
  simp only [check, decide_eq_true_eq, List.dedup_eq_self] at h
  obtain ⟨hnd, hwf, hwts, hfree, hpos, hS, hsum⟩ := h
  refine ⟨⟨⟨hnd, hwf⟩, hwts, cograph_sound (fun e he => (hwf e he).2.2.1) hfree, hpos⟩,
    S.toFinset, fun v hv => hS v (List.mem_toFinset.mp hv),
    i.2.1.filter (crossB S), List.filter_sublist, hsum, ?_⟩
  intro e he
  simpa [crossB] using (List.mem_filter.mp he).2

/-- Keep the entries in `S` from the list of endpoints of `E`, with repetitions. -/
private def sList (E : List (ℕ × ℕ)) (S : Finset ℕ) : List ℕ :=
  (endpoints E).filter fun x => decide (x ∈ S)

private theorem check_complete {i : MaxCutCographsWeightsOneTwoInstance} (hw : WellFormed i)
    {S : Finset ℕ} (hS : ∀ v ∈ S, v < i.1) {cut : List (ℕ × ℕ × ℕ)} (hsub : cut.Sublist i.2.1)
    (hK : i.2.2 ≤ (cut.map fun e => e.2.2).sum)
    (hcross : ∀ e ∈ cut, (e.1 ∈ S ∧ e.2.1 ∉ S) ∨ (e.1 ∉ S ∧ e.2.1 ∈ S)) :
    check i (sList (edges i) S) = true := by
  obtain ⟨⟨hnd, hwf⟩, hwts, hfree, hpos⟩ := hw
  simp only [check, decide_eq_true_eq, List.dedup_eq_self]
  refine ⟨hnd, hwf, hwts, cograph_complete (fun e he =>
    ⟨(hwf e he).1, (hwf e he).2.1, (hwf e he).2.2.1⟩) hfree, hpos, ?_, ?_⟩
  · exact fun v hv => hS v (of_decide_eq_true (List.mem_filter.mp hv).2)
  have hcr : ∀ e ∈ cut, crossB (sList (edges i) S) e = true := by
    intro e he
    have he' : (e.1, e.2.1) ∈ edges i := List.mem_map_of_mem (hsub.subset he)
    have hu : e.1 ∈ endpoints (edges i) := List.mem_flatMap.mpr ⟨_, he', by simp⟩
    have hv : e.2.1 ∈ endpoints (edges i) := List.mem_flatMap.mpr ⟨_, he', by simp⟩
    simpa [crossB, sList, hu, hv] using hcross e he
  have hsub' := hsub.filter (crossB (sList (edges i) S))
  rw [List.filter_eq_self.2 hcr] at hsub'
  exact hK.trans ((hsub'.map fun e => e.2.2).sum_le_sum fun _ _ => Nat.zero_le _)

private theorem witnessBound (i : MaxCutCographsWeightsOneTwoInstance) (S : Finset ℕ) :
    (bitEncode (sList (edges i) S)).length ≤ (bitEncode i).length := by
  have h : (bitEncode (endpoints (edges i))).length ≤ (bitEncode i.2.1).length := by
    unfold endpoints edges
    induction i.2.1 with
    | nil => exact le_rfl
    | cons e l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        length_bitEncode_cons, length_bitEncode_prod]
      omega
  refine (length_bitEncode_sublist List.filter_sublist).trans (h.trans ?_)
  simp only [length_bitEncode_prod]
  omega

end Helpers

/-- **MAX CUT for cographs with edge weights 1 and 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maxCutCographsWeightsOneTwo_mem_NP :
    maxCutCographsWeightsOneTwoDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have ci : PolyCanonical MaxCutCographsWeightsOneTwoInstance := polyCanonical_prod hc
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc))) hc)
  have di : PolyDecodable MaxCutCographsWeightsOneTwoInstance := polyDecodable_prod hd
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd))) hd)
  refine mem_NP_of_polyRaw ci di (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ MaxCutCographsWeightsOneTwoFeasible i)
    (fun x => ?_) checkPoly check_sound Polynomial.X ?_
  · cases hx : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) x <;>
      simp [maxCutCographsWeightsOneTwoDec, hx]
  · rintro i ⟨hw, S, hS, cut, hsub, hK, hcross⟩
    exact ⟨sList (edges i) S, check_complete hw hS hsub hK hcross,
      by simpa only [Polynomial.eval_X] using witnessBound i S⟩

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
