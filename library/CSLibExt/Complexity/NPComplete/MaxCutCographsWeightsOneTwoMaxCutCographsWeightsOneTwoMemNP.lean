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
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAX CUT for cographs with edge weights 1 and 2 belongs to NP

This module proves `maxCutCographsWeightsOneTwo_mem_NP`.

A certificate for an instance `(n, L, K)` with weighted edge list `L` is a tuple `(C, E, S, T)`:

* `E` is the list of the edges `(u, v)` of `L`, checked position by position against `L`;
* `C` is a GRAPH COLORING certificate for `(n, E, n)`. Every well-formed graph on `n` vertices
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
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open DecodedInputTests

section Helpers

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Cert := Pairs × Pairs × List ℕ × Pairs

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

/-! ### Polynomial-time checks on the decoded instance and certificate -/

variable {α : Type} [BitstringEncoding α] {E : α → List (ℕ × ℕ)}

-- A quantifier over endpoints needs just one loop over the edge list and two projections.
private theorem checkEnds {P : α → ℕ → Prop} (he : Reads E)
    (hp : Checks (fun z : α × ℕ => P z.1 z.2)) :
    Checks (fun x => ∀ v, IsEnd (E x) v → P x v) := by
  classical
  have h (x) : (∀ v, IsEnd (E x) v → P x v) ↔ ∀ e ∈ E x, P x e.1 ∧ P x e.2 := by
    simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using
      (all_ends (E := E x) (Q := fun v => decide (P x v))).symm
  simp only [h]
  apply Checks.all he
  have atEnd {v : α × (ℕ × ℕ) → ℕ} (hv : Reads v) : Checks (fun z => P z.1 (v z)) := by
    obtain ⟨_, hF, hf⟩ := Reads.self.fst.pair hv
    obtain ⟨_, hQ, hq⟩ := hp
    exact ⟨_, hF.comp hQ, fun hx => hq (hf hx)⟩
  exact (atEnd Reads.self.snd.fst).and (atEnd Reads.self.snd.snd)

private theorem checkPath {a b c d : α → ℕ} (he : Reads E) (ha : Reads a) (hb : Reads b)
    (hc : Reads c) (hd : Reads d) : Checks (fun x => p4B (E x) (a x) (b x) (c x) (d x) = true) := by
  have mem {u v : α → ℕ} (hu : Reads u) (hv : Reads v) :
      Checks (fun x => memL (E x) (u x) (v x) = true) := by
    simp only [memL_iff]
    exact (Checks.edge he hu hv).or (Checks.edge he hv hu)
  simp only [p4B, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
  have h := ((mem ha hb).and (mem hb hc)).and (mem hc hd)
  have h' := ((h.and (mem ha hc).not).and (mem hb hd).not).and (mem ha hd).not
  exact ((h'.and (Checks.eq ha hc).not).and (Checks.eq hb hd).not).and (Checks.eq ha hd).not

private theorem checkCograph (he : Reads E) : Checks (fun x => (E x).all (r1 (E x)) = true) := by
  simp only [check_p4, Bool.eq_false_iff]
  apply checkEnds he
  apply checkEnds he.lift
  apply checkEnds he.lift.lift
  apply checkEnds he.lift.lift.lift
  exact (checkPath he.lift.lift.lift.lift Reads.self.fst.fst.fst.snd Reads.self.fst.fst.snd
    Reads.self.fst.snd Reads.self.snd).not

private theorem checkToken {L : α → List (ℕ × ℕ × ℕ)} {S : α → List ℕ} {t : α → ℕ × ℕ}
    (hl : Reads L) (hs : Reads S) (ht : Reads t) :
    Checks (fun x => tokOk (L x) (S x) (t x) = true) := by
  have hcross (s : List ℕ) (e : ℕ × ℕ × ℕ) : crossB s e = true ↔
      (e.1 ∈ s ∧ e.2.1 ∉ s) ∨ (e.1 ∉ s ∧ e.2.1 ∈ s) := by
    simp only [crossB, ← memS_iff]
    cases memS s e.1 <;> cases memS s e.2.1 <;> decide
  have he := Decoded.Readable.get hl ht.fst dflt
  have hu := Checks.mem he.fst hs
  have hv := Checks.mem he.snd.fst hs
  simp only [tokOk, Bool.and_eq_true, decide_eq_true_eq, hcross]
  apply Checks.and (Checks.lt ht.fst (Decoded.Readable.len hl))
  exact (Checks.lt ht.snd he.snd.snd).and ((hu.and hv.not).or (hu.not.and hv))

private theorem checkChain {T : α → Pairs} (ht : Reads T) :
    Checks (fun x => (T x).length = ((T x).tail ++ [sent]).length ∧
      ((T x).zip ((T x).tail ++ [sent])).all (fun p => chainQ p.1 p.2) = true) := by
  have hshift : Reads (fun x => (T x).tail ++ [sent]) := by
    obtain ⟨_, hT, h⟩ := ht
    exact ⟨_, StreamScan.polyAppend (hT.comp polyAfterFrame) (polyConst (delimit (bitEncode sent))),
      fun hx => MaximumLeafSpanningTree.decode_shift (h hx) (bitDecode_bitEncode sent)⟩
  have hz := BusRouting.Reads.zip ht hshift (p := fun _ a b => chainQ a b = true) (by
    have h := (Reads.self (α := α × (ℕ × ℕ) × ℕ × ℕ)).snd
    simp only [chainQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact (Checks.eq h.snd.snd (Reads.const 2)).or ((Checks.lt h.fst.fst h.snd.fst).or
      ((Checks.eq h.fst.fst h.snd.fst).and (Checks.lt h.fst.snd h.snd.snd))))
  simpa only [List.forall₂_iff_zip, List.all_eq_true, Prod.forall] using! hz

private def valid (i : MaxCutCographsWeightsOneTwoInstance) (c : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 c.2.1 c.1 = true ∧
    check i.2.1 i.2.2 c.2.1 c.2.2.1 c.2.2.2 = true

private theorem checkPoly : Checks (fun z : MaxCutCographsWeightsOneTwoInstance × Cert =>
    valid z.1 z.2) := by
  have h := Reads.self (α := MaxCutCographsWeightsOneTwoInstance × Cert)
  have hl := h.fst.snd.fst
  have hk := h.fst.snd.snd
  have he := h.snd.snd.fst
  have hs := h.snd.snd.snd.fst
  have ht := h.snd.snd.snd.snd
  unfold valid
  apply Checks.and (Checks.colour h.fst.fst he h.snd.fst)
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  refine Checks.and ?_ (Checks.lt hk (Decoded.Readable.len (BusRouting.Reads.cons
    (Reads.const sent) ht)))
  refine Checks.and ?_ (checkChain ht)
  apply Checks.and
  · refine Checks.and ?_ (checkCograph he)
    refine Checks.and ?_ (Checks.eq hk (Reads.const 0)).not
    apply Checks.and
    · have hz := BusRouting.Reads.zip hl he (p := fun _ t p => projQ t p = true) (by
        simp only [projQ, Bool.and_eq_true, decide_eq_true_eq]
        exact (Checks.eq Reads.self.snd.fst.fst Reads.self.snd.snd.fst).and
          (Checks.eq Reads.self.snd.fst.snd.fst Reads.self.snd.snd.snd))
      simpa only [List.forall₂_iff_zip, List.all_eq_true, Prod.forall] using! hz
    · simp only [List.all_eq_true, wQ, Bool.or_eq_true, decide_eq_true_eq]
      apply Checks.all hl
      exact (Checks.eq Reads.self.snd.snd.snd (Reads.const 1)).or
        (Checks.eq Reads.self.snd.snd.snd (Reads.const 2))
  · simp only [List.all_eq_true]
    apply Checks.all ht
    exact checkToken hl.lift hs.lift Reads.self.snd

/-! ### The certificate is short -/

private theorem witnessBound {x : List Bool} {n K : ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hx : bitDecode x = some (n, L, K)) (hw : WellFormed (n, L, K)) (S : Finset ℕ)
    {C : Pairs} (hc : C.length = (edges (n, L, K)).length)
    (hb : ∀ c ∈ C, c.1 < 2 * (edges (n, L, K)).length ∧ c.2 < 2 * (edges (n, L, K)).length) :
    let E := edges (n, L, K)
    let V := sList E S
    (bitEncode (C, E, V, tokensOf L V)).length ≤ 60 * (x.length + 1) ^ 2 := by
  let E := edges (n, L, K)
  let V := sList E S
  have hL : L.length ≤ x.length := decoded_middle_list_length_le hx
  have hE : E.length ≤ x.length := by simpa [E, edges] using hL
  obtain ⟨⟨-, hwf⟩, hwts, -, -⟩ := hw
  have hn : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← BinaryNatEncoding.length_encodeNat, ← (show decodeNat p = n from Option.some.inj hp),
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have small (e) (he : e ∈ E) : e.1.size ≤ x.length ∧ e.2.size ≤ x.length :=
    ⟨(Nat.size_le_size (hwf e he).1.le).trans hn, (Nat.size_le_size (hwf e he).2.1.le).trans hn⟩
  have hC : (bitEncode C).length ≤ x.length * (6 * (2 * x.length) + 3) := by
    refine (GraphColoring.Verification.witness_length_le C (2 * E.length) hb).trans ?_
    rw [hc]
    gcongr
  have he : (bitEncode E).length ≤ x.length * (2 * (3 * x.length + 1) + 1) := by
    apply Decoded.list_bound hE
    intro e he
    obtain ⟨hu, hv⟩ := small e he
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hV : V.length ≤ 2 * x.length := by
    refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega
  have hv := (list_nat_encode_length_le V x.length (by
    intro v hv
    obtain ⟨hv, -⟩ := List.mem_filter.mp hv
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact (small e he).1
    · exact (small e he).2)).trans (Nat.mul_le_mul_right _ hV)
  have ht : (tokensOf L V).length ≤ 2 * x.length := by
    rw [length_tokensOf]
    have h := List.sum_le_length_nsmul ((L.filter (crossB V)).map fun e => e.2.2) 2 (by
      intro w hw
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
      rcases hwts e (List.mem_filter.mp he).1 with h | h <;> omega)
    simp only [List.length_map, smul_eq_mul] at h
    have := List.length_filter_le (crossB V) L
    omega
  have ht' := (GraphColoring.Verification.witness_length_le (tokensOf L V) (x.length + 2) (by
    intro t ht
    have h := mem_tokensOf.mp ht
    simp only [tokOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have hm : L.getD t.1 dflt ∈ L := by
      rw [List.getD_eq_getElem _ _ h.1]
      exact List.getElem_mem _
    have := hwts _ hm
    omega)).trans (Nat.mul_le_mul_right _ ht)
  refine (Decoded.pair_bound hC (Decoded.pair_bound he (Decoded.pair_bound hv ht'))).trans ?_
  unfold Decoded.pairSize
  nlinarith

end Helpers

/-- **MAX CUT for cographs with edge weights 1 and 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maxCutCographsWeightsOneTwo_mem_NP :
    maxCutCographsWeightsOneTwoDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hE := polyDecodable_list hp
  have hi : PolyDecodable MaxCutCographsWeightsOneTwoInstance := polyDecodable_prod hn
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hp)) hn)
  have hc : PolyDecodable Cert := polyDecodable_prod hE (polyDecodable_prod hE
    (polyDecodable_prod (polyDecodable_list hn) hE))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MaxCutCographsWeightsOneTwoFeasible i)
    (check := valid) hi hc (Polynomial.C 60 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkPoly (fun i c h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := MaxCutCographsWeightsOneTwoInstance) x <;>
      simp [maxCutCographsWeightsOneTwoDec, hx]
  · exact check_sound (GraphColoring.Verification.sound h.1).1 h.2
  · obtain ⟨n, L, K⟩ := i
    obtain ⟨hw, S, -, cut, hsub, hK, hcross⟩ := h
    obtain ⟨C, hgc, hlen, hb⟩ := GraphColoring.Verification.complete (K := n) hw.1
      ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
    let E := edges (n, L, K)
    let V := sList E S
    exact ⟨(C, E, V, tokensOf L V), ⟨hgc, check_complete hw hsub hK hcross⟩,
      by simpa using witnessBound hx hw S hlen hb⟩

end MetaMathlibExt.Complexity.NPComplete.MaxCutCographsWeightsOneTwo
