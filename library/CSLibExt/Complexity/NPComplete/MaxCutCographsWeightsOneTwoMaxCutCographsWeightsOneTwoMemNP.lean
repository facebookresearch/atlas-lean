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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAX CUT for cographs with edge weights 1 and 2 belongs to NP

This module proves `maxCutCographsWeightsOneTwo_mem_NP`.

A certificate for an instance `(n, L, K)` with weighted edge list `L` is `delimit c ++ C`, where
`C` encodes a triple `(E, S, T)`:

* `E` is the list of the edges `(u, v)` of `L`, checked position by position against `L`;
* `c` is a GRAPH COLORING certificate for the instance `(n, E, n)`, checked with the GRAPH
  COLORING verifier `GraphColoring.Verification.gcCheck`. Every well-formed graph on `n` vertices
  is `n`-colorable, so this part only certifies that the edges form a simple edge list;
* `S` is a list of vertices, the side `V₁` of the partition;
* `T` is a strictly increasing list of tokens `(j, c)`: entry `j` of `L` has one endpoint in `S`
  and one outside, and `c` is less than its weight. Each crossing edge of weight `w` has at most
  `w` tokens, so the cut weight is at least the number of tokens, which must be at least `K`.

The remaining checks ask that every weight is `1` or `2`, that `K` is positive, and that no four
endpoints `a, b, c, d` of edges span an induced path `a - b - c - d`. All of them read the raw bit
strings with the polynomial-time loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

section Helpers

/-- The decoded certificate: the unweighted edges, the side `V₁`, and the tokens. -/
private abbrev Cert := List (ℕ × ℕ) × List ℕ × List (ℕ × ℕ)

/-! ### Induced paths on four vertices -/

/-- Some entry of `L` is `(u, v)` or `(v, u)`. -/
private def memL (L : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  L.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- `a - b - c - d` is an induced path of the graph with edge list `E`. -/
private def p4B (E : List (ℕ × ℕ)) (a b c d : ℕ) : Bool :=
  memL E a b && memL E b c && memL E c d && !memL E a c && !memL E b d &&
    !memL E a d && !decide (a = c) && !decide (b = d) && !decide (a = d)

private def r4 (E : List (ℕ × ℕ)) (a b c : ℕ) (g : ℕ × ℕ) : Bool :=
  !p4B E a b c g.1 && !p4B E a b c g.2

private def r3 (E : List (ℕ × ℕ)) (a b : ℕ) (g : ℕ × ℕ) : Bool :=
  E.all (r4 E a b g.1) && E.all (r4 E a b g.2)

private def r2 (E : List (ℕ × ℕ)) (a : ℕ) (g : ℕ × ℕ) : Bool :=
  E.all (r3 E a g.1) && E.all (r3 E a g.2)

private def r1 (E : List (ℕ × ℕ)) (g : ℕ × ℕ) : Bool :=
  E.all (r2 E g.1) && E.all (r2 E g.2)

/-- `x` is an endpoint of an edge of `E`. -/
private def IsEnd (E : List (ℕ × ℕ)) (x : ℕ) : Prop :=
  ∃ g ∈ E, g.1 = x ∨ g.2 = x

private theorem all_ends {E : List (ℕ × ℕ)} {Q : ℕ → Bool} :
    (E.all fun g => Q g.1 && Q g.2) = true ↔ ∀ x, IsEnd E x → Q x = true := by
  simp only [List.all_eq_true, Bool.and_eq_true, IsEnd]
  constructor
  · rintro h x ⟨g, hg, rfl | rfl⟩
    · exact (h g hg).1
    · exact (h g hg).2
  · intro h g hg
    exact ⟨h _ ⟨g, hg, Or.inl rfl⟩, h _ ⟨g, hg, Or.inr rfl⟩⟩

private theorem check_p4 (E : List (ℕ × ℕ)) : E.all (r1 E) = true ↔
    ∀ a, IsEnd E a → ∀ b, IsEnd E b → ∀ c, IsEnd E c → ∀ d, IsEnd E d →
      p4B E a b c d = false := by
  refine (all_ends (Q := fun a => E.all (r2 E a))).trans
    (forall_congr' fun a => imp_congr_right fun _ => ?_)
  refine (all_ends (Q := fun b => E.all (r3 E a b))).trans
    (forall_congr' fun b => imp_congr_right fun _ => ?_)
  refine (all_ends (Q := fun c => E.all (r4 E a b c))).trans
    (forall_congr' fun c => imp_congr_right fun _ => ?_)
  refine (all_ends (Q := fun d => !p4B E a b c d)).trans
    (forall_congr' fun d => imp_congr_right fun _ => ?_)
  simp

private theorem memL_iff (L : List (ℕ × ℕ)) (u v : ℕ) :
    memL L u v = true ↔ (u, v) ∈ L ∨ (v, u) ∈ L := by
  simp only [memL, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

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
    (hp : E.all (r1 E) = true) :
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
    E.all (r1 E) = true := by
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

/-! ### The cut: sides and tokens -/

/-- An entry of the weighted list matches an entry of the unweighted list. -/
private def projQ (t : ℕ × ℕ × ℕ) (p : ℕ × ℕ) : Bool :=
  decide (t.1 = p.1) && decide (t.2.1 = p.2)

/-- The weight of an entry is `1` or `2`. -/
private def wQ (t : ℕ × ℕ × ℕ) : Bool := decide (t.2.2 = 1) || decide (t.2.2 = 2)

/-- `x` is listed in `S`. -/
private def memS (S : List ℕ) (x : ℕ) : Bool := S.any fun s => decide (s = x)

/-- The entry `t` has exactly one endpoint listed in `S`. -/
private def crossB (S : List ℕ) (t : ℕ × ℕ × ℕ) : Bool := memS S t.1 != memS S t.2.1

private def dflt : ℕ × ℕ × ℕ := (0, 0, 0)

/-- The token `(j, c)`: entry `j` of `L` crosses and `c` is less than its weight. -/
private def tokOk (L : List (ℕ × ℕ × ℕ)) (S : List ℕ) (t : ℕ × ℕ) : Bool :=
  decide (t.1 < L.length) && (decide (t.2 < (L.getD t.1 dflt).2.2) && crossB S (L.getD t.1 dflt))

/-- The sentinel token that ends the list of tokens. -/
private def sent : ℕ × ℕ := (0, 2)

/-- A token followed by the next one, or by the sentinel. -/
private def chainQ (a b : ℕ × ℕ) : Bool :=
  decide (b.2 = 2) || (decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2)))

/-- The check of a certificate `(E, S, T)` against the weighted list `L` and the bound `K`. -/
private def check (L : List (ℕ × ℕ × ℕ)) (K : ℕ) (E : List (ℕ × ℕ)) (S : List ℕ)
    (T : List (ℕ × ℕ)) : Bool :=
  (decide (L.length = E.length) && (L.zip E).all fun p => projQ p.1 p.2) &&
    L.all wQ &&
    !decide (K = 0) &&
    E.all (r1 E) &&
    T.all (tokOk L S) &&
    (decide (T.length = (T.tail ++ [sent]).length) &&
      (T.zip (T.tail ++ [sent])).all fun p => chainQ p.1 p.2) &&
    decide (K < (sent :: T).length)

private def LexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- All tokens of crossing entries. -/
private def tokensOf (L : List (ℕ × ℕ × ℕ)) (S : List ℕ) : List (ℕ × ℕ) :=
  (List.range L.length).flatMap fun j =>
    if crossB S (L.getD j dflt) then (List.range (L.getD j dflt).2.2).map (Prod.mk j) else []

/-- The endpoints of edges that lie in `S`. -/
private def sList (E : List (ℕ × ℕ)) (S : Finset ℕ) : List ℕ :=
  (E.flatMap fun p => [p.1, p.2]).filter fun x => decide (x ∈ S)

private theorem mem_tokensOf {L : List (ℕ × ℕ × ℕ)} {S : List ℕ} {t : ℕ × ℕ} :
    t ∈ tokensOf L S ↔ tokOk L S t = true := by
  obtain ⟨j, c⟩ := t
  simp only [tokensOf, List.mem_flatMap, List.mem_range, tokOk, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, h⟩
    split at h
    · obtain ⟨c', hc', he⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨ha, List.mem_range.1 hc', by assumption⟩
    · simp at h
  · rintro ⟨hj, hc, hx⟩
    refine ⟨j, hj, ?_⟩
    split
    · exact List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩
    · contradiction

private theorem map_getD_range {β : Type} (L : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → β) :
    (List.range L.length).map (fun j => g (L.getD j dflt)) = L.map g := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem]

private theorem sum_ite_filter (L : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ × ℕ → Bool) :
    (L.map fun e => if p e then e.2.2 else 0).sum = ((L.filter p).map fun e => e.2.2).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

private theorem length_tokensOf (L : List (ℕ × ℕ × ℕ)) (S : List ℕ) :
    (tokensOf L S).length = ((L.filter (crossB S)).map fun e => e.2.2).sum := by
  calc (tokensOf L S).length
      = ((List.range L.length).map fun j =>
          (fun e => if crossB S e then e.2.2 else 0) (L.getD j dflt)).sum := by
        rw [tokensOf, List.length_flatMap]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        dsimp only
        split <;> simp_all
    _ = (L.map fun e => if crossB S e then e.2.2 else 0).sum :=
        congrArg List.sum (map_getD_range L fun e => if crossB S e then e.2.2 else 0)
    _ = _ := sum_ite_filter _ _

private theorem pairwise_tokensOf (L : List (ℕ × ℕ × ℕ)) (S : List ℕ) :
    (tokensOf L S).Pairwise LexLt := by
  rw [tokensOf, List.pairwise_flatMap]
  constructor
  · intro j _
    split
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp fun h => Or.inr ⟨rfl, h⟩
    · exact List.Pairwise.nil
  · refine (List.pairwise_lt_range).imp fun {a b} hab x hx y hy => ?_
    split at hx
    · split at hy
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
        exact Or.inl hab
      · simp at hy
    · simp at hx

private theorem chain_of_pairwise {T : List (ℕ × ℕ)} (h : T.Pairwise LexLt) :
    ∀ p ∈ T.zip (T.tail ++ [sent]), chainQ p.1 p.2 = true := by
  induction T with
  | nil => simp
  | cons a T ih =>
    cases T with
    | nil => simp [chainQ, sent]
    | cons b T' =>
      intro p hp
      rw [List.pairwise_cons] at h
      have hab : LexLt a b := h.1 b (by simp)
      change p ∈ (a, b) :: (b :: T').zip ((b :: T').tail ++ [sent]) at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · unfold LexLt at hab
        simp only [chainQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · exact ih h.2 p hp

private theorem pairwise_of_chain {T : List (ℕ × ℕ)} (hT : ∀ t ∈ T, t.2 < 2)
    (h : ∀ p ∈ T.zip (T.tail ++ [sent]), chainQ p.1 p.2 = true) : T.Pairwise LexLt := by
  induction T with
  | nil => exact List.Pairwise.nil
  | cons a T ih =>
    cases T with
    | nil => exact List.pairwise_singleton _ _
    | cons b T' =>
      have hab : chainQ a b = true := h (a, b) (by simp)
      have hb := hT b (by simp)
      have ih' := ih (fun t ht => hT t (List.mem_cons_of_mem _ ht))
        (fun p hp => h p (List.mem_cons_of_mem _ hp))
      have hlt : LexLt a b := by
        simp only [chainQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
        unfold LexLt
        omega
      refine List.Pairwise.cons (fun y hy => ?_) ih'
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hlt
      · have hby := List.rel_of_pairwise_cons ih' hy
        unfold LexLt at hlt hby ⊢
        omega

private theorem nodup_of_pairwise {T : List (ℕ × ℕ)} (h : T.Pairwise LexLt) : T.Nodup :=
  h.imp fun {a b} hab => by
    rintro rfl
    unfold LexLt at hab
    omega

private theorem memS_iff (S : List ℕ) (x : ℕ) : memS S x = true ↔ x ∈ S := by
  simp [memS]

private theorem proj_eq {L : List (ℕ × ℕ × ℕ)} {E : List (ℕ × ℕ)} (hlen : L.length = E.length)
    (h : ∀ p ∈ L.zip E, projQ p.1 p.2 = true) : E = L.map fun e => (e.1, e.2.1) := by
  induction L generalizing E with
  | nil => cases E <;> simp_all
  | cons a L ih =>
    cases E with
    | nil => simp at hlen
    | cons b E =>
      have hab := h (a, b) (by simp)
      simp only [projQ, Bool.and_eq_true, decide_eq_true_eq] at hab
      rw [List.map_cons, ← ih (by simpa using hlen) (fun p hp => h p (by simp [hp]))]
      obtain ⟨b₁, b₂⟩ := b
      simp only at hab
      rw [hab.1, hab.2]

private theorem zip_proj (L : List (ℕ × ℕ × ℕ)) :
    ∀ p ∈ L.zip (L.map fun e => (e.1, e.2.1)), projQ p.1 p.2 = true := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro p hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [projQ]
    · exact ih p hp

/-! ### Soundness and completeness of the decoded check -/

private theorem check_sound {n K : ℕ} {L : List (ℕ × ℕ × ℕ)} {E : List (ℕ × ℕ)} {S : List ℕ}
    {T : List (ℕ × ℕ)} (hwf : GraphColoring.WellFormed (n, E, n)) (h : check L K E S T = true) :
    WellFormed (n, L, K) ∧ MaxCutCographsWeightsOneTwoFeasible (n, L, K) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen, hzip⟩, hw⟩, hK⟩, hcog⟩, htok⟩, -, hch⟩, hcnt⟩ := h
  have hE : E = edges (n, L, K) := proj_eq hlen hzip
  subst hE
  have hwts : ∀ e ∈ L, e.2.2 = 1 ∨ e.2.2 = 2 := fun e he => by
    simpa [wQ] using hw e he
  have hend : ∀ e ∈ L, e.1 < n ∧ e.2.1 < n := fun e he => by
    have := hwf.2 (e.1, e.2.1) (List.mem_map_of_mem he)
    exact ⟨this.1, this.2.1⟩
  refine ⟨⟨hwf, hwts, cograph_sound (fun e he => (hwf.2 e he).2.2.1)
    (List.all_eq_true.2 hcog), Nat.pos_of_ne_zero hK⟩, ?_⟩
  refine ⟨S.toFinset.filter (· < n), fun v hv => (Finset.mem_filter.1 hv).2,
    L.filter (crossB S), List.filter_sublist, ?_, ?_⟩
  · have hT2 : ∀ t ∈ T, t.2 < 2 := fun t ht => by
      have h1 := htok t ht
      simp only [tokOk, Bool.and_eq_true, decide_eq_true_eq] at h1
      have hm : L.getD t.1 dflt ∈ L := by
        rw [List.getD_eq_getElem _ _ h1.1]
        exact List.getElem_mem _
      rcases hwts _ hm with h2 | h2 <;> omega
    have hnd := nodup_of_pairwise (pairwise_of_chain hT2 hch)
    have hsub : T ⊆ tokensOf L S := fun t ht => mem_tokensOf.2 (htok t ht)
    have hle := (hnd.subperm hsub).length_le
    rw [length_tokensOf] at hle
    change K ≤ _
    simp only [List.length_cons] at hcnt
    omega
  · intro e he
    obtain ⟨he, hc⟩ := List.mem_filter.1 he
    obtain ⟨h1, h2⟩ := hend e he
    have hm : ∀ x, x < n → (x ∈ S.toFinset.filter (· < n) ↔ memS S x = true) := fun x hx => by
      simp [memS_iff, hx]
    rw [hm _ h1, hm _ h2]
    simp only [crossB, bne_iff_ne, ne_eq] at hc
    revert hc
    cases memS S e.1 <;> cases memS S e.2.1 <;> simp

private theorem check_complete {n K : ℕ} {L : List (ℕ × ℕ × ℕ)} (hw : WellFormed (n, L, K))
    {S : Finset ℕ} {cut : List (ℕ × ℕ × ℕ)} (hsub : cut.Sublist L)
    (hK : K ≤ (cut.map fun e => e.2.2).sum)
    (hcross : ∀ e ∈ cut, (e.1 ∈ S ∧ e.2.1 ∉ S) ∨ (e.1 ∉ S ∧ e.2.1 ∈ S)) :
    check L K (edges (n, L, K)) (sList (edges (n, L, K)) S)
      (tokensOf L (sList (edges (n, L, K)) S)) = true := by
  obtain ⟨⟨-, hwf⟩, hwts, hfree, hpos⟩ := hw
  replace hpos : 0 < K := hpos
  set Sl := sList (edges (n, L, K)) S
  have hmem : ∀ e ∈ L, ∀ x, (x = e.1 ∨ x = e.2.1) → memS Sl x = decide (x ∈ S) := by
    intro e he x hx
    rw [Bool.eq_iff_iff, memS_iff, decide_eq_true_eq]
    simp only [Sl, sList, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨(e.1, e.2.1), List.mem_map_of_mem he, ?_⟩, h⟩
      rcases hx with rfl | rfl <;> simp
  have hcr : ∀ e ∈ cut, crossB Sl e = true := by
    intro e he
    have heL := hsub.subset he
    rw [crossB, hmem e heL e.1 (Or.inl rfl), hmem e heL e.2.1 (Or.inr rfl)]
    rcases hcross e he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hsub' : cut.Sublist (L.filter (crossB Sl)) := by
    have := hsub.filter (crossB Sl)
    rwa [List.filter_eq_self.2 hcr] at this
  have hsum := (hsub'.map fun e => e.2.2).sum_le_sum fun _ _ => Nat.zero_le _
  rw [← length_tokensOf] at hsum
  have hne : tokensOf L Sl ≠ [] := by
    intro h
    have h0 : (tokensOf L Sl).length = 0 := by rw [h]; rfl
    omega
  have hpw := pairwise_tokensOf L Sl
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨by simp [edges], ?_⟩, ?_⟩, by omega⟩, ?_⟩, ?_⟩,
    ⟨?_, chain_of_pairwise hpw⟩⟩, by simp only [List.length_cons]; omega⟩
  · exact zip_proj L
  · intro e he
    rcases hwts e he with h | h <;> simp [wQ, h]
  · exact List.all_eq_true.1 (cograph_complete (fun e he =>
      ⟨(hwf e he).1, (hwf e he).2.1, (hwf e he).2.2.1⟩) hfree)
  · exact fun t ht => mem_tokensOf.1 ht
  · obtain ⟨a, T, hT⟩ := List.exists_cons_of_ne_nil hne
    rw [hT]
    simp

/-! ### The check on raw bit strings -/

/-- A pair `e` equal to the pair `k` up to orientation, read on `delimit k ++ e`. -/
private def pairMatch (k e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame k)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame k))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame k)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame k)))

private def memRaw (L u v : List Bool) : Bool :=
  anyF pairMatch (delimit u ++ v) L

private def p4Raw (E a b c d : List Bool) : Bool :=
  memRaw E a b && memRaw E b c && memRaw E c d && !memRaw E a c &&
    !memRaw E b d && !memRaw E a d && !decide (decodeNat a = decodeNat c) &&
    !decide (decodeNat b = decodeNat d) && !decide (decodeNat a = decodeNat d)

/-- The innermost loop body, read on `delimit E ++ delimit a ++ delimit b ++ delimit c` and an
edge `f`. -/
private def lastRaw (ctx f : List Bool) : Bool :=
  !p4Raw (firstFrame ctx) (firstFrame (afterFrame ctx))
      (firstFrame (afterFrame (afterFrame ctx)))
      (firstFrame (afterFrame (afterFrame (afterFrame ctx)))) (firstFrame f) &&
    !p4Raw (firstFrame ctx) (firstFrame (afterFrame ctx))
      (firstFrame (afterFrame (afterFrame ctx)))
      (firstFrame (afterFrame (afterFrame (afterFrame ctx)))) (afterFrame f)

/-- One loop level: for each endpoint of the edge `e`, append it to the context and run `P` on
every edge of `E`, the first frame of the context. -/
private def stepRaw (P : List Bool → List Bool → Bool) (ctx e : List Bool) : Bool :=
  allF P (ctx ++ delimit (firstFrame e)) (firstFrame ctx) &&
    allF P (ctx ++ delimit (afterFrame e)) (firstFrame ctx)

private def projRaw (_ t p : List Bool) : Bool :=
  decide (decodeNat (firstFrame t) = decodeNat (firstFrame p)) &&
    decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame p))

private def wRaw (_ t : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame t)) = decodeNat [true]) ||
    decide (decodeNat (afterFrame (afterFrame t)) = decodeNat [false, true])

private def memSRaw (S u : List Bool) : Bool :=
  anyF (fun c s => decide (decodeNat s = decodeNat c)) u S

/-- The token check, read on the context `delimit L ++ S` and a token `t`. -/
private def tokRaw (ctx t : List Bool) : Bool :=
  frameLt (firstFrame t) (firstFrame ctx) &&
    (decide (decodeNat (afterFrame t) <
        decodeNat (afterFrame (afterFrame (frameAt (firstFrame t) (firstFrame ctx))))) &&
      (memSRaw (afterFrame ctx) (firstFrame (frameAt (firstFrame t) (firstFrame ctx))) !=
        memSRaw (afterFrame ctx)
          (firstFrame (afterFrame (frameAt (firstFrame t) (firstFrame ctx))))))

private def chainRaw (_ a b : List Bool) : Bool :=
  decide (decodeNat (afterFrame b) = decodeNat [false, true]) ||
    (decide (decodeNat (firstFrame a) < decodeNat (firstFrame b)) ||
      (decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
        decide (decodeNat (afterFrame a) < decodeNat (afterFrame b))))

private def sentRaw : List Bool := bitEncode sent

/-- The check on a raw instance `x` and a raw certificate part `d`. -/
private def checkRaw (x d : List Bool) : Bool :=
  all2 projRaw [] (firstFrame (afterFrame x)) (firstFrame d) &&
    allF wRaw [] (firstFrame (afterFrame x)) &&
    !decide (decodeNat (afterFrame (afterFrame x)) = decodeNat []) &&
    allF (stepRaw (stepRaw (stepRaw lastRaw))) (delimit (firstFrame d)) (firstFrame d) &&
    allF tokRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame d))
      (afterFrame (afterFrame d)) &&
    all2 chainRaw [] (afterFrame (afterFrame d))
      (afterFrame (afterFrame (afterFrame d)) ++ delimit sentRaw) &&
    frameLt (afterFrame (afterFrame x)) (delimit sentRaw ++ afterFrame (afterFrame d))

/-- The GRAPH COLORING instance `(n, E, n)`. -/
private def xPrime (x d : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame d) ++ firstFrame x)

/-- **The verifier.** -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxCutCographsWeightsOneTwoInstance) q.1).isSome &&
    (bitDecode (α := Cert) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (xPrime q.1 (afterFrame q.2)) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

/-! ### The raw check reads the decoded data -/

private theorem nat_of {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem pair_fields {t : List Bool} {e : ℕ × ℕ} (h : bitDecode t = some e) :
    decodeNat (firstFrame t) = e.1 ∧ decodeNat (afterFrame t) = e.2 := by
  obtain ⟨a, b⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨nat_of h₁, nat_of h₂⟩

private theorem triple_fields {t : List Bool} {e : ℕ × ℕ × ℕ} (h : bitDecode t = some e) :
    decodeNat (firstFrame t) = e.1 ∧ decodeNat (firstFrame (afterFrame t)) = e.2.1 ∧
      decodeNat (afterFrame (afterFrame t)) = e.2.2 := by
  obtain ⟨a, b, c⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨nat_of h₁, nat_of h₃, nat_of h₄⟩

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧ x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decode_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)}
    {as : List α} (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as) :
    bitDecode (α := List α) (bs.map delimit).flatten = some as := by
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
  rw [undelimitBlocks_flatten_delimit]
  exact List.mapM_eq_some_iff_forall₂.mpr h

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α}
    {b₁ b₂ : List β} (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

private theorem decode_shift {α : Type} [BitstringEncoding α] {b s : List Bool} {l : List α}
    {a : α} (h : bitDecode (α := List α) b = some l) (hs : bitDecode (α := α) s = some a) :
    bitDecode (α := List α) (afterFrame b ++ delimit s) = some (l.tail ++ [a]) := by
  obtain ⟨bs, -, rfl, hf⟩ := blocks_of_decode h
  have hs' : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) [s] [a] :=
    List.Forall₂.cons hs List.Forall₂.nil
  cases hf with
  | nil => simpa using decode_frames hs'
  | cons _ hf' =>
    rw [List.map_cons, List.flatten_cons, afterFrame_delimit]
    have := decode_frames (forall₂_append hf' hs')
    simpa using this

private theorem decode_cons {α : Type} [BitstringEncoding α] {b s : List Bool} {l : List α}
    {a : α} (h : bitDecode (α := List α) b = some l) (hs : bitDecode (α := α) s = some a) :
    bitDecode (α := List α) (delimit s ++ b) = some (a :: l) := by
  obtain ⟨bs, -, rfl, hf⟩ := blocks_of_decode h
  simpa using decode_frames (List.Forall₂.cons hs hf)

private theorem pair_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (hp : bitDecode (α := α) p = some a)
    (hr : bitDecode (α := β) r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
      | some a, some b => some (a, b)
      | _, _ => none) = some (a, b)
  rw [undelimit_delimit]
  simp only [hp, hr]

private theorem and_congr_of {a b c d : Bool} (hab : a = b) (h : b = true → c = d) :
    (a && c) = (b && d) := by
  subst hab
  cases a
  · rfl
  · simp [h rfl]

private theorem memRaw_eq {L : List Bool} {l : List (ℕ × ℕ)} (hL : bitDecode L = some l)
    (u v : List Bool) : memRaw L u v = memL l (decodeNat u) (decodeNat v) := by
  unfold memRaw memL
  rw [anyF_decode hL]
  intro e g he
  obtain ⟨h₁, h₂⟩ := pair_fields he
  simp only [pairMatch, firstFrame_delimit, afterFrame_delimit, h₁, h₂]

private theorem firstFrame_delimit_self (p : List Bool) : firstFrame (delimit p) = p := by
  simpa using firstFrame_delimit p []

private theorem p4Raw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (a b c d : List Bool) :
    p4Raw Er a b c d = p4B E (decodeNat a) (decodeNat b) (decodeNat c) (decodeNat d) := by
  simp only [p4Raw, p4B, memRaw_eq hE]

private theorem lastRaw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (a b c f : List Bool) {g : ℕ × ℕ} (hf : bitDecode f = some g) :
    lastRaw (delimit Er ++ ((([] ++ delimit a) ++ delimit b) ++ delimit c)) f =
      r4 E (decodeNat a) (decodeNat b) (decodeNat c) g := by
  obtain ⟨h₁, h₂⟩ := pair_fields hf
  simp only [lastRaw, List.nil_append, List.append_assoc, firstFrame_delimit, afterFrame_delimit,
    firstFrame_delimit_self, p4Raw_eq hE, r4, h₁, h₂]

private theorem stepRaw_eq {P : List Bool → List Bool → Bool} {Er rest e : List Bool}
    {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E) {g : ℕ × ℕ} (he : bitDecode e = some g)
    {Q : ℕ → ℕ × ℕ → Bool}
    (hPQ : ∀ p f h, bitDecode f = some h →
      P (delimit Er ++ (rest ++ delimit p)) f = Q (decodeNat p) h) :
    stepRaw P (delimit Er ++ rest) e = (E.all (Q g.1) && E.all (Q g.2)) := by
  obtain ⟨h₁, h₂⟩ := pair_fields he
  simp only [stepRaw, firstFrame_delimit, List.append_assoc]
  rw [allF_decode (Q := Q (decodeNat (firstFrame e))) hE (fun f h hf => hPQ _ f h hf),
    allF_decode (Q := Q (decodeNat (afterFrame e))) hE (fun f h hf => hPQ _ f h hf), h₁, h₂]

private theorem cograph_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E) :
    allF (stepRaw (stepRaw (stepRaw lastRaw))) (delimit Er) Er = E.all (r1 E) := by
  have h3 : ∀ a b f h, bitDecode f = some h →
      stepRaw lastRaw (delimit Er ++ (([] ++ delimit a) ++ delimit b)) f =
        r3 E (decodeNat a) (decodeNat b) h :=
    fun a b _ _ hf => stepRaw_eq hE hf (fun c f' _ hf' => lastRaw_eq hE a b c f' hf')
  have h2 : ∀ a f h, bitDecode f = some h →
      stepRaw (stepRaw lastRaw) (delimit Er ++ ([] ++ delimit a)) f = r2 E (decodeNat a) h :=
    fun a _ _ hf => stepRaw_eq hE hf (fun b f' h' hf' => h3 a b f' h' hf')
  have h1 : ∀ f h, bitDecode f = some h →
      stepRaw (stepRaw (stepRaw lastRaw)) (delimit Er) f = r1 E h := fun f h hf => by
    have := stepRaw_eq (rest := []) hE hf (fun a f' h' hf' => h2 a f' h' hf')
    rwa [List.append_nil] at this
  exact allF_decode hE h1

private theorem memSRaw_eq {Sr : List Bool} {S : List ℕ} (hS : bitDecode Sr = some S)
    (u : List Bool) : memSRaw Sr u = memS S (decodeNat u) := by
  unfold memSRaw memS
  exact anyF_decode hS fun b a hb => by rw [nat_of hb]

private theorem tokRaw_eq {Lr Sr t : List Bool} {L : List (ℕ × ℕ × ℕ)} {S : List ℕ}
    {tk : ℕ × ℕ} (hL : bitDecode Lr = some L) (hS : bitDecode Sr = some S)
    (ht : bitDecode t = some tk) : tokRaw (delimit Lr ++ Sr) t = tokOk L S tk := by
  obtain ⟨j, c⟩ := tk
  obtain ⟨hj, hc⟩ := pair_fields ht
  simp only at hj hc
  subst hj hc
  simp only [tokRaw, tokOk, firstFrame_delimit, afterFrame_delimit]
  rw [frameLt_decode hL]
  refine and_congr_of rfl fun hlt => ?_
  have hlt' : decodeNat (firstFrame t) < L.length := by simpa using hlt
  obtain ⟨e1, e2, e3⟩ := triple_fields (frameAt_decode hL hlt')
  rw [memSRaw_eq hS, memSRaw_eq hS, e1, e2, e3, List.getD_eq_getElem _ _ hlt', crossB]

private theorem checkRaw_eq {x d : List Bool} {n K : ℕ} {L : List (ℕ × ℕ × ℕ)}
    {E : List (ℕ × ℕ)} {S : List ℕ} {T : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, L, K)) (hd : bitDecode d = some (E, S, T)) :
    checkRaw x d = check L K E S T := by
  obtain ⟨-, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hL, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hd₁⟩ := decode_pair_fields hd
  obtain ⟨hS, hT⟩ := decode_pair_fields hd₁
  have hsent : bitDecode (α := ℕ × ℕ) sentRaw = some sent := bitDecode_bitEncode _
  have hp : all2 projRaw [] (firstFrame (afterFrame x)) (firstFrame d) =
      (decide (L.length = E.length) && (L.zip E).all fun p => projQ p.1 p.2) :=
    all2_decode (Q := projQ) hL hE fun t p a b ha hb => by
      obtain ⟨a1, a2, -⟩ := triple_fields ha
      obtain ⟨b1, b2⟩ := pair_fields hb
      simp only [projRaw, projQ, a1, a2, b1, b2]
  have hw : allF wRaw [] (firstFrame (afterFrame x)) = L.all wQ :=
    allF_decode hL fun t a ha => by
      obtain ⟨-, -, a3⟩ := triple_fields ha
      simp only [wRaw, wQ, a3]
      rfl
  have ht : allF tokRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame d))
      (afterFrame (afterFrame d)) = T.all (tokOk L S) :=
    allF_decode hT fun t a ha => tokRaw_eq hL hS ha
  have hc : all2 chainRaw [] (afterFrame (afterFrame d))
      (afterFrame (afterFrame (afterFrame d)) ++ delimit sentRaw) =
      (decide (T.length = (T.tail ++ [sent]).length) &&
        (T.zip (T.tail ++ [sent])).all fun p => chainQ p.1 p.2) :=
    all2_decode (Q := chainQ) hT (decode_shift hT hsent) fun t p a b ha hb => by
      obtain ⟨a1, a2⟩ := pair_fields ha
      obtain ⟨b1, b2⟩ := pair_fields hb
      simp only [chainRaw, chainQ, a1, a2, b1, b2]
      rfl
  simp only [checkRaw, check]
  rw [hp, hw, ht, hc, cograph_eq hE, frameLt_decode (decode_cons hT hsent), nat_of hK]
  rfl

/-! ### The GRAPH COLORING part -/

private theorem xPrime_decode {x d : List Bool} {n K : ℕ} {L : List (ℕ × ℕ × ℕ)}
    {E : List (ℕ × ℕ)} (hx : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) x =
      some (n, L, K)) (hE : bitDecode (firstFrame d) = some E) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (xPrime x d) = some (n, E, n) := by
  obtain ⟨hn, -⟩ := decode_pair_fields hx
  exact pair_decode hn (pair_decode hE hn)

private theorem gc_true {x d : List Bool} {n K : ℕ} {L : List (ℕ × ℕ × ℕ)}
    {E : List (ℕ × ℕ)} (hx : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) x =
      some (n, L, K)) (hE : bitDecode (firstFrame d) = some E)
    (hw : GraphColoring.WellFormed (n, E, n)) :
    GraphColoring.graphColoringDec (xPrime x d) = true := by
  simp only [GraphColoring.graphColoringDec, xPrime_decode hx hE, decide_eq_true_eq]
  exact ⟨hw, ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩⟩

private theorem wellFormed_of_gc {x d c : List Bool} {n K : ℕ} {L : List (ℕ × ℕ × ℕ)}
    {E : List (ℕ × ℕ)} (hx : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) x =
      some (n, L, K)) (hE : bitDecode (firstFrame d) = some E)
    (h : GraphColoring.Verification.gcCheck (xPrime x d) c = true) :
    GraphColoring.WellFormed (n, E, n) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [xPrime_decode hx hE] at h
  cases hc : bitDecode (α := List (ℕ × ℕ)) c with
  | none => simp [hc] at h
  | some cs =>
    simp only [hc] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier is polynomial-time -/

private theorem polyPairMatch : IsPolyTime fun s => pairMatch (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))

private theorem polyMemRaw {L U V : List Bool → List Bool} (hL : IsPolyTime L)
    (hU : IsPolyTime U) (hV : IsPolyTime V) : IsPolyTime fun s => memRaw (L s) (U s) (V s) :=
  polyAnyF polyPairMatch (polyPack hU hV) hL

private theorem polyP4Raw {E A B C X : List Bool → List Bool} (hE : IsPolyTime E)
    (hA : IsPolyTime A) (hB : IsPolyTime B) (hC : IsPolyTime C)
    (hX : IsPolyTime X) : IsPolyTime fun s => p4Raw (E s) (A s) (B s) (C s) (X s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyMemRaw hE hA hB) (polyMemRaw hE hB hC)) (polyMemRaw hE hC hX))
      (polyNotB (polyMemRaw hE hA hC))) (polyNotB (polyMemRaw hE hB hX)))
      (polyNotB (polyMemRaw hE hA hX))) (polyNotB (polyNatEq hA hC)))
      (polyNotB (polyNatEq hB hX))) (polyNotB (polyNatEq hA hX))

private theorem polyLastRaw : IsPolyTime fun s => lastRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h0 := hF.comp hF
  have h1 := (hF.comp hA).comp hF
  have h2 := ((hF.comp hA).comp hA).comp hF
  have h3 := (((hF.comp hA).comp hA).comp hA).comp hF
  exact combine Bool.and (polyNotB (polyP4Raw h0 h1 h2 h3 (hA.comp hF)))
    (polyNotB (polyP4Raw h0 h1 h2 h3 (hA.comp hA)))

private theorem polyStepRaw {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => stepRaw P (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and
    (polyAllF hP (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hF
      ((hA.comp hF).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
      (hF.comp hF))
    (polyAllF hP (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hF
      ((hA.comp hA).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
      (hF.comp hF))

private theorem polyProjRaw : IsPolyTime fun s =>
    projRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hb := hA.comp hA
  exact combine Bool.and (polyNatEq (ha.comp hF) (hb.comp hF))
    (polyNatEq ((ha.comp hA).comp hF) (hb.comp hA))

private theorem polyWRaw : IsPolyTime fun s => wRaw (firstFrame s) (afterFrame s) := by
  have hA := polyAfterFrame
  have hw := (hA.comp hA).comp hA
  exact combine Bool.or (polyNatEq hw (polyConst [true])) (polyNatEq hw (polyConst [false, true]))

private theorem polyMemSRaw {S U : List Bool → List Bool} (hS : IsPolyTime S)
    (hU : IsPolyTime U) : IsPolyTime fun s => memSRaw (S s) (U s) := by
  unfold memSRaw
  exact polyAnyF (polyNatEq polyAfterFrame polyFirstFrame) hU hS

private theorem polyTokRaw : IsPolyTime fun s => tokRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL := hF.comp hF
  have hS := hF.comp hA
  have hj := hA.comp hF
  have hc := hA.comp hA
  have he := polyFrameAt hj hL
  exact combine Bool.and (polyFrameLt hj hL)
    (combine Bool.and (polyNatLt hc ((he.comp hA).comp hA))
      (combine bne (polyMemSRaw hS (he.comp hF)) (polyMemSRaw hS ((he.comp hA).comp hF))))

private theorem polyChainRaw : IsPolyTime fun s =>
    chainRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have ha := hA.comp hF
  have hb := hA.comp hA
  exact combine Bool.or (polyNatEq (hb.comp hA) (polyConst [false, true]))
    (combine Bool.or (polyNatLt (ha.comp hF) (hb.comp hF))
      (combine Bool.and (polyNatEq (ha.comp hF) (hb.comp hF))
        (polyNatLt (ha.comp hA) (hb.comp hA))))

private theorem polyCheckRaw {X D : List Bool → List Bool} (hX : IsPolyTime X)
    (hD : IsPolyTime D) : IsPolyTime fun s => checkRaw (X s) (D s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hE := hD.comp hF
  have hS := (hD.comp hA).comp hF
  have hT := (hD.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and
      (polyAll2 polyProjRaw (polyConst []) hL hE)
      (polyAllF polyWRaw (polyConst []) hL))
      (polyNotB (polyNatEq hK (polyConst []))))
      (polyAllF (polyStepRaw (polyStepRaw (polyStepRaw polyLastRaw)))
        (hE.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit) hE))
      (polyAllF polyTokRaw (polyPack hL hS) hT))
      (polyAll2 polyChainRaw (polyConst []) hT
        (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hT.comp hA)
          (polyConst (delimit sentRaw)))))
      (polyFrameLt hK (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        (polyConst (delimit sentRaw)) hT))

private theorem polyXPrime {X D : List Bool → List Bool} (hX : IsPolyTime X)
    (hD : IsPolyTime D) : IsPolyTime fun s => xPrime (X s) (D s) := by
  unfold xPrime
  exact polyPack (hX.comp polyFirstFrame)
    (polyPack (hD.comp polyFirstFrame) (hX.comp polyFirstFrame))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hX := hF.comp hu
  have hW := hA.comp hu
  have hinst : PolyDecodable MaxCutCographsWeightsOneTwoInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      polyDecodable_nat)
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyXPrime hX (hW.comp hA)) (hW.comp hF)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ (hW.comp hA))) hgc) (polyCheckRaw hX (hW.comp hA))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_pairs_le (T : List (ℕ × ℕ)) (a : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ a ∧ p.2.size ≤ a) :
    (bitEncode T).length ≤ T.length * (6 * a + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private theorem length_encode_nats_le (T : List ℕ) (a : ℕ) (h : ∀ p ∈ T, p.size ≤ a) :
    (bitEncode T).length ≤ T.length * (2 * a + 1) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    have hl : (bitEncode p).length = p.size := BinaryNatEncoding.length_encodeNat p
    simp only [List.length_append, length_delimit, hl, List.length_cons, Nat.add_mul]
    omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_le_of_lt {j X : ℕ} (h : j < X) : j.size ≤ X :=
  Nat.size_le.2 (h.trans Nat.lt_two_pow_self)

private theorem length_pairs (E : List (ℕ × ℕ)) :
    (E.flatMap fun p => [p.1, p.2]).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem cert_length_le {x : List Bool} {n K : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (n, L, K)) (hw : WellFormed (n, L, K)) (S : Finset ℕ) :
    (firstFrame x).length ≤ x.length ∧
      (bitEncode (edges (n, L, K))).length ≤ x.length * (6 * x.length + 3) ∧
      (bitEncode (sList (edges (n, L, K)) S)).length ≤
        2 * x.length * (2 * x.length + 1) ∧
      (bitEncode (tokensOf L (sList (edges (n, L, K)) S))).length ≤
        2 * x.length * (6 * (x.length + 1) + 3) := by
  have hL : L.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨⟨-, hwf⟩, hwts, -, -⟩ := hw
  obtain ⟨Np, r, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hsn := size_decodeNat_le Np
  rw [nat_of hNp] at hsn
  have hlen : (delimit Np ++ r).length = 2 * Np.length + 1 + r.length := by
    simp only [List.length_append, length_delimit]
  set X := (delimit Np ++ r).length
  have hn : n.size ≤ X := by omega
  have hsz : ∀ p ∈ edges (n, L, K), p.1.size ≤ X ∧ p.2.size ≤ X := fun p hp =>
    ⟨(Nat.size_le_size (hwf p hp).1.le).trans hn, (Nat.size_le_size (hwf p hp).2.1.le).trans hn⟩
  have hEl : (edges (n, L, K)).length = L.length := by simp [edges]
  refine ⟨by rw [firstFrame_delimit]; omega, ?_, ?_, ?_⟩
  · have := length_encode_pairs_le _ _ hsz
    rw [hEl] at this
    exact this.trans (Nat.mul_le_mul_right _ hL)
  · have hsl : (sList (edges (n, L, K)) S).length ≤ 2 * X := by
      have := List.length_filter_le (fun x => decide (x ∈ S))
        ((edges (n, L, K)).flatMap fun p => [p.1, p.2])
      rw [length_pairs, hEl] at this
      unfold sList
      omega
    have hs : ∀ v ∈ sList (edges (n, L, K)) S, v.size ≤ X := by
      intro v hv
      simp only [sList, List.mem_filter, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
        or_false] at hv
      obtain ⟨⟨p, hp, rfl | rfl⟩, -⟩ := hv
      · exact (hsz p hp).1
      · exact (hsz p hp).2
    exact (length_encode_nats_le _ _ hs).trans (Nat.mul_le_mul_right _ hsl)
  · set Sl := sList (edges (n, L, K)) S
    have hsum : ((L.filter (crossB Sl)).map fun e => e.2.2).sum ≤ 2 * X := by
      have h1 := List.sum_le_length_nsmul ((L.filter (crossB Sl)).map fun e => e.2.2) 2
        (fun w hw' => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw'
          rcases hwts e (List.mem_filter.1 he).1 with h | h <;> omega)
      have h2 := List.length_filter_le (crossB Sl) L
      simp only [List.length_map, smul_eq_mul] at h1
      calc _ ≤ _ := h1
        _ ≤ L.length * 2 := Nat.mul_le_mul_right _ h2
        _ ≤ 2 * X := by omega
    have ht : (tokensOf L Sl).length ≤ 2 * X := by rw [length_tokensOf]; exact hsum
    have hs : ∀ p ∈ tokensOf L Sl, p.1.size ≤ X + 1 ∧ p.2.size ≤ X + 1 := by
      intro p hp
      have h1 := mem_tokensOf.1 hp
      simp only [tokOk, Bool.and_eq_true, decide_eq_true_eq] at h1
      have hm : L.getD p.1 dflt ∈ L := by
        rw [List.getD_eq_getElem _ _ h1.1]
        exact List.getElem_mem _
      have h2 := hwts _ hm
      exact ⟨size_le_of_lt (by omega), size_le_of_lt (by omega)⟩
    exact (length_encode_pairs_le _ _ hs).trans (Nat.mul_le_mul_right _ ht)

end Helpers

/-- **MAX CUT for cographs with edge weights 1 and 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maxCutCographsWeightsOneTwo_mem_NP :
    maxCutCographsWeightsOneTwoDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 15000 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) x with
  | none => simp [maxCutCographsWeightsOneTwoDec, hx, verify]
  | some i =>
    obtain ⟨n, L, K⟩ := i
    simp only [maxCutCographsWeightsOneTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, -, cut, hsub, hK, hcross⟩
      set C : Cert := (edges (n, L, K), sList (edges (n, L, K)) S,
        tokensOf L (sList (edges (n, L, K)) S)) with hC
      have hCe : bitEncode C = delimit (bitEncode C.1) ++ bitEncode C.2 := rfl
      have hE : bitDecode (firstFrame (bitEncode C)) = some C.1 := by
        rw [hCe, firstFrame_delimit, bitDecode_bitEncode]
      obtain ⟨c, hc, hgc⟩ := (GraphColoring.Verification.graphColoringDec_iff
        (xPrime x (bitEncode C))).mp (gc_true hx hE hw.1)
      refine ⟨delimit c ++ bitEncode C, ?_, ?_⟩
      · rw [GraphColoring.Verification.eval_witnessBound] at hc
        obtain ⟨h1, h2, h3, h4⟩ := cert_length_le hx hw S
        have hxp : (xPrime x (bitEncode C)).length =
            3 * (firstFrame x).length + 2 + 2 * (bitEncode C.1).length := by
          simp only [xPrime, hCe, firstFrame_delimit, List.length_append, length_delimit]
          ring
        have hCl : (bitEncode C).length = 2 * (bitEncode C.1).length + 1 +
            (2 * (bitEncode C.2.1).length + 1 + (bitEncode C.2.2).length) := by
          have : bitEncode C.2 = delimit (bitEncode C.2.1) ++ bitEncode C.2.2 := rfl
          simp only [hCe, this, List.length_append, length_delimit]
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        set X := x.length
        have hY : 1 ≤ X + 1 := by omega
        have hY2 : X + 1 ≤ (X + 1) ^ 2 := by nlinarith
        have hY4 : (X + 1) ^ 2 ≤ (X + 1) ^ 4 := Nat.pow_le_pow_right hY (by norm_num)
        have hE1 : (bitEncode C.1).length ≤ 9 * (X + 1) ^ 2 := by
          have : X * (6 * X + 3) ≤ 9 * (X + 1) ^ 2 := by nlinarith
          exact h2.trans this
        have hS1 : (bitEncode C.2.1).length ≤ 4 * (X + 1) ^ 2 := by
          have : 2 * X * (2 * X + 1) ≤ 4 * (X + 1) ^ 2 := by nlinarith
          exact h3.trans this
        have hT1 : (bitEncode C.2.2).length ≤ 18 * (X + 1) ^ 2 := by
          have : 2 * X * (6 * (X + 1) + 3) ≤ 18 * (X + 1) ^ 2 := by nlinarith
          exact h4.trans this
        have hx1 : (xPrime x (bitEncode C)).length + 1 ≤ 22 * (X + 1) ^ 2 := by
          rw [hxp]
          omega
        have hc1 : c.length ≤ 7260 * (X + 1) ^ 4 := by
          calc c.length ≤ 15 * ((xPrime x (bitEncode C)).length + 1) ^ 2 := hc
            _ ≤ 15 * (22 * (X + 1) ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx1 2)
            _ = 7260 * (X + 1) ^ 4 := by ring
        rw [hCl]
        omega
      · simp only [verify, hx, Option.isSome_some, afterFrame_delimit, firstFrame_delimit,
          bitDecode_bitEncode, hgc, Bool.true_and, checkRaw_eq hx (bitDecode_bitEncode C)]
        exact check_complete hw hsub hK hcross
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨hd, hgc⟩, hc⟩ := hv
      cases hD : bitDecode (α := Cert) (afterFrame w) with
      | none => simp [hD] at hd
      | some C =>
        obtain ⟨E, S, T⟩ := C
        have hwf := wellFormed_of_gc hx (decode_pair_fields hD).1 hgc
        rw [checkRaw_eq hx hD] at hc
        exact check_sound hwf hc

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
