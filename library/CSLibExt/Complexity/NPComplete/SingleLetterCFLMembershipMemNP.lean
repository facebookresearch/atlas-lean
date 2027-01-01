/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleLetterCFLMembershipDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsNonnegativeIntegerSolutionLinearEquationsMemNP
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.LevinReduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# Single-letter context-free language membership belongs to NP

The problem asks whether a context-free grammar over the alphabet `{0}` generates `0ᴷ`. As `K` is
written in binary, a derivation of `0ᴷ` can have exponentially many steps. A certificate lists only
the distinct productions that a derivation uses, in an order in which each expands the start symbol
or a nonterminal on the right of an earlier one. The numbers of times they are used are the unknowns
of linear equations: every nonterminal is expanded as often as it is produced, counting the start
symbol as produced once more, and `K` letters are produced.

* `exists_balanced`: the productions of a derivation satisfy these equations (`Balanced`), and the
  nonterminals that they expand are reachable from the start symbol (`Connected`).
* `yields_of_balanced`: conversely, balanced and connected productions make up a derivation.
  `Connected.exists_erase` chooses the next one so that the others stay connected.
* `equations`: the equations as an instance of NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS.
  That problem is in NP, so the numbers of uses need no bound of their own.

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 4 (1983), 87-100,
doi:10.1016/0196-6774(83)90038-X, problem [2] SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP
(reference: Huynh at FOCS-82; transformation from SUBSET SUM);
D. T. Huynh, "Deciding the inequivalence of context-free grammars with 1-letter terminal
alphabet is Σ₂ᵖ-complete", Proc. 23rd Annual Symposium on Foundations of Computer Science
(1982), 21-31, doi:10.1109/SFCS.1982.65, and Theoretical Computer Science 33 (1984), 305-326,
doi:10.1016/0304-3975(84)90092-6.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership

open Cslib.Language
open IntegerProgramming (dot toInt)
open NonnegativeIntegerSolutionLinearEquations (NonnegativeIntegerSolutionLinearEquationsInstance
  NonnegativeIntegerSolutionLinearEquationsFeasible nonnegativeIntegerSolutionLinearEquationsDec)
open QuasiRealTimeLanguageMembership (GrammarData toSum toEncodedCFG)

/-! ### Derivations and multisets of productions -/

/-- A grammar symbol: `(true, a)` is the letter `a` and `(false, A)` is the nonterminal `A`. -/
private abbrev Sym := Bool × ℕ

/-- A production `(A, w)`: its left-hand side `A` and its right-hand side `w`. -/
private abbrev Production := ℕ × List Sym

/-- The nonterminal that a production expands, as a symbol. -/
private abbrev lhs (r : Production) : Sym := (false, r.1)

/-- The symbols of `u` and of the right-hand sides of `X` are, with multiplicity, the nonterminals
that `X` expands and the letters `W`. -/
private def Balanced (u : List Sym) (W : Multiset ℕ) (X : Multiset Production) : Prop :=
  (u : Multiset Sym) + X.bind (fun r => (r.2 : Multiset Sym)) = X.map lhs + W.map (Prod.mk true)

/-- The set `U` of nonterminals is closed under the productions `X`. -/
private def Closed (U : Set ℕ) (X : Multiset Production) : Prop :=
  ∀ r ∈ X, r.1 ∈ U → ∀ B, (false, B) ∈ r.2 → B ∈ U

/-- The nonterminals reachable from `u` through `X`: those in every set that contains the
nonterminals of `u` and is closed under `X`. -/
private def Reachable (u : List Sym) (X : Multiset Production) : Set ℕ :=
  {B | ∀ U : Set ℕ, (∀ A, (false, A) ∈ u → A ∈ U) → Closed U X → B ∈ U}

/-- Every nonterminal that `X` expands is reachable from `u` through `X`. -/
private def Connected (u : List Sym) (X : Multiset Production) : Prop :=
  ∀ r ∈ X, r.1 ∈ Reachable u X

private theorem mem_reachable {u : List Sym} {X : Multiset Production} {A : ℕ}
    (hA : (false, A) ∈ u) : A ∈ Reachable u X := fun _ hU _ => hU A hA

private theorem closed_reachable {u : List Sym} {X : Multiset Production} :
    Closed (Reachable u X) X := fun r hr h B hB U hU hc => hc r hr (h U hU hc) B hB

private theorem Closed.of_erase {U : Set ℕ} {X : Multiset Production} {r : Production}
    (h : Closed U (X.erase r)) (hr : ∀ B, (false, B) ∈ r.2 → B ∈ U) : Closed U X :=
  fun q hq hqU B hB => by
    by_cases hqr : q = r
    · exact hr B (hqr ▸ hB)
    · exact h q ((Multiset.mem_erase_of_ne hqr).mpr hq) hqU B hB

private theorem Balanced.erase {r : Production} {u : List Sym} {W : Multiset ℕ}
    {X : Multiset Production} (h : Balanced (lhs r :: u) W X) (hr : r ∈ X) :
    Balanced (r.2 ++ u) W (X.erase r) := by
  rw [Balanced, ← Multiset.cons_erase hr] at h
  simp only [Multiset.cons_bind, Multiset.map_cons, ← Multiset.cons_coe, Multiset.cons_add,
    Multiset.cons_inj_right] at h
  rw [Balanced, ← h, ← Multiset.coe_add]
  abel

/-- **Choosing the next production.** If `X` is balanced and connected for `A` followed by `u`, then
some production in `X` expands `A`, and the others are connected for its right-hand side followed
by `u`. -/
private theorem Connected.exists_erase {A : ℕ} {u : List Sym} {W : Multiset ℕ}
    {X : Multiset Production} (hX : Connected ((false, A) :: u) X)
    (hb : Balanced ((false, A) :: u) W X) :
    ∃ r ∈ X, r.1 = A ∧ Connected (r.2 ++ u) (X.erase r) := by
  have hcons {U : Set ℕ} (hA : A ∈ U) (h : ∀ B, (false, B) ∈ u → B ∈ U) :
      ∀ B, (false, B) ∈ (false, A) :: u → B ∈ U := fun B hB =>
    (List.mem_cons.mp hB).elim (fun h => (Prod.mk.inj h).2 ▸ hA) (h B)
  by_cases h : ∃ r ∈ X, r.1 = A ∧ A ∈ Reachable (r.2 ++ u) X
  · -- A production from which `A` comes back can be used first.
    obtain ⟨r, hr, hrA, hA⟩ := h
    refine ⟨r, hr, hrA, fun q hq U hU hc => ?_⟩
    have hc := hc.of_erase fun B hB => hU B (List.mem_append_left _ hB)
    exact hX q (Multiset.mem_of_mem_erase hq) U
      (hcons (hA U hU hc) fun B hB => hU B (List.mem_append_right _ hB)) hc
  · -- Otherwise `A` is on the right of no production, so by balance it is expanded only once.
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ X, r.1 = A := by
      have hA : (false, A) ∈ X.map lhs + W.map (Prod.mk true) :=
        hb ▸ Multiset.mem_add.mpr (.inl (by simp))
      simpa using hA
    let V : Set ℕ := {B | ∃ q ∈ X, q.1 = r.1 ∧ B ∈ Reachable (q.2 ++ u) X}
    have hV (p : Production) (hp : p ∈ X) (hpV : p.1 ∈ insert r.1 V) (B : ℕ)
        (hB : (false, B) ∈ p.2) : B ∈ V :=
      hpV.elim (fun h => ⟨p, hp, h, mem_reachable (List.mem_append_left _ hB)⟩)
        fun ⟨q, hq, hqr, h⟩ => ⟨q, hq, hqr, closed_reachable p hp h B hB⟩
    have hall (p : Production) (hp : p ∈ X) : p.1 ∈ insert r.1 V := hX p hp _
      (hcons (.inl rfl) fun B hB => .inr ⟨r, hr, rfl, mem_reachable (List.mem_append_right _ hB)⟩)
      fun p hp hpV B hB => .inr (hV p hp hpV B hB)
    have hone (q : Production) (hq : q ∈ X.erase r) : q.1 ≠ r.1 := fun hqr => by
      have hA : lhs r ∈ ((r.2 ++ u : List Sym) : Multiset Sym) +
          (X.erase r).bind fun p => (p.2 : Multiset Sym) :=
        hb.erase hr ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨q, hq, by simp [hqr]⟩))
      rcases Multiset.mem_add.mp hA with hA | hA
      · exact h ⟨r, hr, rfl, mem_reachable hA⟩
      · obtain ⟨p, hp, hA⟩ := Multiset.mem_bind.mp hA
        have hp := Multiset.mem_of_mem_erase hp
        exact h (hV p hp (hall p hp) r.1 hA)
    refine ⟨r, hr, rfl, fun q hq U hU hc => (hX q (Multiset.mem_of_mem_erase hq) (insert r.1 U)
      (hcons (.inl rfl) fun B hB => .inr (hU B (List.mem_append_right _ hB)))
      (Closed.of_erase (fun p hp hpU B hB => ?_) fun B hB =>
        .inr (hU B (List.mem_append_left _ hB)))).resolve_left (hone q hq)⟩
    exact .inr (hc p hp (hpU.resolve_left (hone p hp)) B hB)

/-- A symbol of the data `g`, as a symbol of the grammar `cfg g`. -/
private abbrev symbol (s : Sym) : Symbol ℕ ℕ := EncodedCFG.decodeSymbol (toSum s)

private theorem symbol_injective : Function.Injective symbol := by
  rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ h <;> simp_all [symbol, toSum, EncodedCFG.decodeSymbol]

/-- The context-free grammar that `g` encodes. -/
private abbrev cfg (g : GrammarData) := (toEncodedCFG g).toCFG

private theorem mem_rules {g : GrammarData} {r : ContextFreeRule ℕ ℕ} :
    r ∈ (cfg g).rules ↔ ∃ p ∈ g.2.2, ⟨p.1, p.2.map symbol⟩ = r := by
  rw [EncodedCFG.mem_toCFG_rules]
  simp [toEncodedCFG, EncodedCFG.decodeRule, Function.comp_def]

/-- **Assembling a derivation.** Balanced and connected productions of `g` derive from `u`, in some
order, a word with the letters `W`. -/
private theorem yields_of_balanced {g : GrammarData} : ∀ {u : List Sym} {W : Multiset ℕ}
    {X : Multiset Production}, Balanced u W X → Connected u X → (∀ r ∈ X, r ∈ g.2.2) →
    ∃ w : List ℕ, (w : Multiset ℕ) = W ∧ Yields (cfg g) (u.map symbol) w
  | [], W, X, hb, hX, _ => by
    obtain rfl : X = 0 := Multiset.eq_zero_of_forall_notMem fun r hr =>
      hX r hr ∅ (by simp) fun _ _ h => h.elim
    obtain rfl : W = 0 := by simpa [Balanced, eq_comm] using hb
    exact ⟨[], rfl, .nil⟩
  | (true, a) :: u, W, X, hb, hX, hg => by
    have ha : (true, a) ∈ X.map lhs + W.map (Prod.mk true) :=
      hb ▸ Multiset.mem_add.mpr (.inl (by simp))
    obtain ⟨W, rfl⟩ := Multiset.exists_cons_of_mem (show a ∈ W by simpa using ha)
    obtain ⟨w, rfl, h⟩ := yields_of_balanced (u := u) (W := W) (X := X)
      (by simpa [Balanced, ← Multiset.cons_coe] using hb)
      (fun r hr U hU => hX r hr U fun A hA => hU A (by simpa using hA)) hg
    exact ⟨a :: w, rfl, .terminal a h⟩
  | (false, A) :: u, W, X, hb, hX, hg => by
    obtain ⟨r, hr, rfl, hr'⟩ := hX.exists_erase hb
    obtain ⟨w, rfl, h⟩ := yields_of_balanced (hb.erase hr) hr'
      fun q hq => hg q (Multiset.mem_of_mem_erase hq)
    rw [List.map_append] at h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := h.append_inv
    exact ⟨_, rfl, .nonterminal (mem_rules.mpr ⟨r, hg r hr, rfl⟩) h₁ h₂⟩
termination_by u _ X => (X.card, u.length)
decreasing_by
  · exact .right _ (by simp)
  · exact .left _ _ (Multiset.card_erase_lt_of_mem hr)

/-- **The productions of a derivation** are balanced and connected. -/
private theorem exists_balanced {g : GrammarData} {f : List (Symbol ℕ (cfg g).NT)} {w : List ℕ}
    (h : Yields (cfg g) f w) : ∀ u : List Sym, u.map symbol = f →
    ∃ X : Multiset Production, Balanced u w X ∧ Connected u X ∧ ∀ r ∈ X, r ∈ g.2.2 := by
  induction h with
  | nil =>
    intro u hu
    obtain rfl := List.map_eq_nil_iff.mp hu
    exact ⟨0, by simp [Balanced], by simp [Connected], by simp⟩
  | terminal a _ ih =>
    intro u hu
    obtain ⟨s, v, rfl, hs, hv⟩ := List.map_eq_cons_iff.mp hu
    obtain rfl : s = (true, a) := symbol_injective hs
    obtain ⟨X, hb, hX, hg⟩ := ih v hv
    exact ⟨X, by simpa [Balanced, ← Multiset.cons_coe] using hb,
      fun r hr U hU => hX r hr U fun A hA => hU A (List.mem_cons_of_mem _ hA), hg⟩
  | nonterminal hr _ _ ih₁ ih₂ =>
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_rules.mp hr
    obtain ⟨s, v, rfl, hs, hv⟩ := List.map_eq_cons_iff.mp hu
    obtain rfl : s = lhs p := symbol_injective hs
    obtain ⟨X, hb, hX, hg⟩ := ih₁ p.2 rfl
    obtain ⟨Y, kb, hY, kg⟩ := ih₂ v hv
    refine ⟨p ::ₘ (X + Y), ?_, fun r hr U hU hc => ?_, ?_⟩
    · simp only [Balanced, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.cons_bind,
        Multiset.add_bind, Multiset.map_cons, Multiset.map_add, Multiset.cons_add,
        Multiset.cons_inj_right] at hb kb ⊢
      rw [add_add_add_comm, ← hb, ← kb]
      abel
    · simp only [Closed, Multiset.forall_mem_cons, Multiset.mem_add, or_imp, forall_and] at hc
      have hp := hU _ (List.mem_cons_self ..)
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact (Multiset.mem_add.mp hr).elim (fun hr => hX r hr U (hc.1 hp) hc.2.1)
          fun hr => hY r hr U (fun A hA => hU A (List.mem_cons_of_mem _ hA)) hc.2.2
    · simp only [Multiset.forall_mem_cons, Multiset.mem_add, or_imp, forall_and]
      exact ⟨hp, hg, kg⟩

/-! ### Ordering the productions -/

/-- Each production in the ranked list `e` expands a nonterminal of `u` or one on the right of a
production of smaller rank. -/
private def Ordered (u : List Sym) (e : List (Production × ℕ)) : Prop :=
  ∀ p ∈ e, lhs p.1 ∈ u ∨ ∃ q ∈ e, q.2 < p.2 ∧ lhs p.1 ∈ q.1.2

private theorem Ordered.connected {u : List Sym} {e : List Production} (h : Ordered u e.zipIdx)
    {X : Multiset Production} (hX : ∀ r, r ∈ X ↔ r ∈ e) : Connected u X := fun r hr U hU hc => by
  have key (n : ℕ) : ∀ p ∈ e.zipIdx, p.2 = n → p.1.1 ∈ U := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro p hp rfl
      rcases h p hp with h | ⟨q, hq, hlt, h⟩
      · exact hU _ h
      · exact hc q.1 ((hX _).mpr (List.fst_mem_of_mem_zipIdx hq)) (ih _ hlt q hq rfl) _ h
  rw [hX, ← List.zipIdx_map_fst 0 e] at hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact key _ p hp rfl

private theorem Connected.exists_ordered : ∀ {u : List Sym} {X : Multiset Production},
    Connected u X → ∃ e : List Production, (e : Multiset Production) = X ∧
      ∀ k, Ordered u (e.zipIdx k)
  | u, X, hX => by
    by_cases h : ∃ r ∈ X, lhs r ∈ u
    · obtain ⟨r, hr, hru⟩ := h
      have hY : Connected (u ++ r.2) (X.erase r) := fun q hq U hU hc =>
        hX q (Multiset.mem_of_mem_erase hq) U (fun A hA => hU A (List.mem_append_left _ hA))
          (hc.of_erase fun B hB => hU B (List.mem_append_right _ hB))
      obtain ⟨e, he, ho⟩ := hY.exists_ordered
      refine ⟨r :: e, by rw [← Multiset.cons_coe, he, Multiset.cons_erase hr], fun k p hp => ?_⟩
      rw [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact .inl hru
      have hk := List.le_snd_of_mem_zipIdx hp
      rcases ho (k + 1) p hp with h | ⟨q, hq, h⟩
      · exact (List.mem_append.mp h).imp_right fun h => ⟨(r, k), by simp, hk, h⟩
      · exact .inr ⟨q, by simp [hq], h⟩
    · refine ⟨[], (Multiset.eq_zero_of_forall_notMem fun r hr => h ⟨r, hr, ?_⟩).symm, by
        simp [Ordered]⟩
      exact hX r hr {A | (false, A) ∈ u} (fun _ => id) fun q hq hqu => (h ⟨q, hq, hqu⟩).elim
termination_by _ X => X.card
decreasing_by exact Multiset.card_erase_lt_of_mem hr

/-! ### Linear equations for the numbers of uses -/

/-- The multiset in which the `j`-th production of `e` occurs `y_j + 1` times. -/
private def uses (e : List Production) (y : List ℕ) : Multiset Production :=
  (List.zipWith (fun r n => Multiset.replicate (n + 1) r) e y).sum

private theorem mem_uses : ∀ {e : List Production} {y : List ℕ}, y.length = e.length →
    ∀ {r : Production}, r ∈ uses e y ↔ r ∈ e
  | [], [], _, r => by simp [uses]
  | q :: e, n :: y, h, r => by
    have ih := mem_uses (e := e) (y := y) (by simpa using h) (r := r)
    simp only [uses, List.zipWith_cons_cons, List.sum_cons, Multiset.mem_add, List.mem_cons] at ih ⊢
    rw [ih, Multiset.mem_replicate]
    simp

/-- A row of coefficients `f r - g r` at the unknowns `y`, in terms of the productions used. -/
private theorem dot_eq (f g : Production → ℕ) : ∀ {e : List Production} {y : List ℕ},
    y.length = e.length → dot (e.map fun r => (f r, g r)) (y.map fun n : ℕ => (n : ℤ)) =
      ((uses e y).map f).sum - ((e : Multiset Production).map f).sum -
        (((uses e y).map g).sum - ((e : Multiset Production).map g).sum)
  | [], [], _ => by simp [dot, uses]
  | r :: e, n :: y, h => by
    have ih := dot_eq f g (e := e) (y := y) (by simpa using h)
    simp only [dot, uses, List.map_cons, List.zipWith_cons_cons, List.sum_cons, Multiset.map_add,
      Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, ← Multiset.cons_coe,
      Multiset.map_cons, Multiset.sum_cons, smul_eq_mul, toInt] at ih ⊢
    rw [ih]
    push_cast
    ring

/-- The equation for the symbol `s`. The unknowns count the uses of the productions of `e` beyond
the first in a derivation of `0ᴷ` from `S`. The equation says that `s` occurs in `S` and on the
right of the productions used as often as it is expanded, plus `K` times if it is the letter `0`. -/
private def equation (S K : ℕ) (e : List Production) (s : Sym) : List (ℕ × ℕ) × (ℕ × ℕ) :=
  (e.map fun r => (Multiset.count s r.2, Multiset.count s [lhs r]),
    (if s = (true, 0) then K else 0) + Multiset.count s (e.map lhs),
    Multiset.count s ((false, S) :: e.flatMap Prod.snd))

/-- The equations for the letter `0`, for `S` and for every symbol in the productions of `e`. -/
private def equations (S K : ℕ) (e : List Production) :
    NonnegativeIntegerSolutionLinearEquationsInstance :=
  (e.length, ((true, 0) :: (false, S) :: e.flatMap fun r => lhs r :: r.2).map (equation S K e))

private theorem equations_feasible_iff {S K : ℕ} {e : List Production} :
    NonnegativeIntegerSolutionLinearEquationsFeasible (equations S K e) ↔
      ∃ y : List ℕ, y.length = e.length ∧
        Balanced [(false, S)] (Multiset.replicate K 0) (uses e y) := by
  refine exists_congr fun y => and_congr_right fun hy => ?_
  let rhs (Z : Multiset Production) : Multiset Sym := Z.bind fun r => (r.2 : Multiset Sym)
  let L : Multiset Sym := {(false, S)} + rhs (uses e y)
  let R : Multiset Sym := (uses e y).map lhs + (Multiset.replicate K 0).map (Prod.mk true)
  -- The equation of `s` compares the numbers of `s` on the two sides of the balance.
  have hs (s : Sym) : dot (equation S K e s).1 (y.map fun n : ℕ => (n : ℤ)) =
      toInt (equation S K e s).2 ↔ L.count s = R.count s := by
    have hr (Z : Multiset Production) : (rhs Z).count s =
        (Z.map fun r => Multiset.count s r.2).sum := Multiset.count_bind
    have hl (Z : Multiset Production) : (Z.map lhs).count s =
        (Z.map fun r => Multiset.count s [lhs r]).sum := by
      rw [← Multiset.bind_singleton, Multiset.count_bind]
      rfl
    have he : (((false, S) :: e.flatMap Prod.snd : List Sym) : Multiset Sym) =
        {(false, S)} + rhs e := by
      rw [← Multiset.cons_coe, ← Multiset.coe_bind, Multiset.singleton_add]
    rw [equation, dot_eq _ _ hy, toInt, he, ← Multiset.map_coe]
    simp only [L, R, Multiset.count_add, hr, hl, Multiset.map_replicate, Multiset.count_replicate,
      eq_comm (a := s)]
    omega
  rw [equations, List.forall_mem_map]
  simp only [hs]
  change _ ↔ L = R
  refine ⟨fun h => Multiset.ext.mpr fun s => ?_, fun h s _ => h ▸ rfl⟩
  by_cases hs : s ∈ (true, 0) :: (false, S) :: e.flatMap fun r => lhs r :: r.2
  · exact h s hs
  · simp only [List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hs
    rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
    · simp only [R, Multiset.mem_add, Multiset.mem_map, Multiset.map_replicate, mem_uses hy, not_or,
        not_exists, not_and]
      exact ⟨fun r hr h => (hs.2.2 r hr).1 h.symm, fun h => hs.1 (Multiset.eq_of_mem_replicate h)⟩
    · simp only [L, rhs, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_bind,
        Multiset.mem_coe, mem_uses hy, not_or, not_exists, not_and]
      exact ⟨hs.2.1, fun r hr => (hs.2.2 r hr).2⟩

/-! ### Certificates -/

/-- The productions of `P` at the positions `I`. A position past the end of `P` gives none. -/
private def chosen (P : List Production) (I : List ℕ) : List Production :=
  I.flatMap fun j => (P.drop j).take 1

private theorem mem_of_mem_chosen {P : List Production} {I : List ℕ} {r : Production}
    (h : r ∈ chosen P I) : r ∈ P := by
  obtain ⟨j, -, hr⟩ := List.mem_flatMap.mp h
  exact List.mem_of_mem_drop (List.mem_of_mem_take hr)

private theorem exists_chosen {P e : List Production} (he : e ⊆ P) (hn : e.Nodup) :
    ∃ I : List ℕ, chosen P I = e ∧ I.length ≤ P.length ∧ ∀ j ∈ I, j < P.length := by
  refine ⟨e.map P.idxOf, ?_, by simpa using (hn.subperm he).length_le, ?_⟩
  · rw [chosen, List.flatMap_map]
    conv_rhs => rw [← List.flatMap_singleton' e]
    refine List.flatMap_congr fun r hr => ?_
    have h := List.idxOf_lt_length_of_mem (he hr)
    rw [List.drop_eq_getElem_cons h, List.getElem_idxOf]
    rfl
  · simp only [List.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    exact List.idxOf_lt_length_of_mem (he hr)

/-- The positions `I` are accepted for the instance `i`: the productions there are ordered, and
their equations are solvable. -/
private def Accepted (i : SingleLetterCFLMembershipInstance) (I : List ℕ) : Prop :=
  Ordered [(false, i.1.2.1)] (chosen i.1.2.2 I).zipIdx ∧
    NonnegativeIntegerSolutionLinearEquationsFeasible (equations i.1.2.1 i.2 (chosen i.1.2.2 I))

private theorem feasible_of_accepted {i : SingleLetterCFLMembershipInstance} {I : List ℕ}
    (h : Accepted i I) : SingleLetterCFLMembershipFeasible i := by
  obtain ⟨y, hy, hb⟩ := equations_feasible_iff.mp h.2
  obtain ⟨w, hw, hd⟩ := yields_of_balanced (g := i.1) hb (h.1.connected fun _ => mem_uses hy)
    fun r hr => mem_of_mem_chosen ((mem_uses hy).mp hr)
  rw [← Multiset.coe_replicate, Multiset.coe_eq_coe, List.perm_replicate] at hw
  exact mem_language_iff_yields.mpr (hw ▸ hd)

private theorem exists_accepted {i : SingleLetterCFLMembershipInstance}
    (h : SingleLetterCFLMembershipFeasible i) :
    ∃ I : List ℕ, I.length ≤ i.1.2.2.length ∧ (∀ j ∈ I, j < i.1.2.2.length) ∧ Accepted i I := by
  obtain ⟨X, hb, hX, hg⟩ := exists_balanced (mem_language_iff_yields.mp h) [(false, i.1.2.1)] rfl
  have hX' : Connected [(false, i.1.2.1)] X.dedup := by
    simpa [Connected, Reachable, Closed] using hX
  obtain ⟨e, he, ho⟩ := hX'.exists_ordered
  have hm {r : Production} : r ∈ e ↔ r ∈ X := by
    rw [← Multiset.mem_coe, he, Multiset.mem_dedup]
  have hn : e.Nodup := Multiset.coe_nodup.mp (he ▸ X.nodup_dedup)
  obtain ⟨I, rfl, h₁, h₂⟩ := exists_chosen (fun r hr => hg r (hm.mp hr)) hn
  refine ⟨I, h₁, h₂, ho 0, equations_feasible_iff.mpr
    ⟨(chosen i.1.2.2 I).map fun r => X.count r - 1, by simp, ?_⟩⟩
  have hu : uses (chosen i.1.2.2 I) ((chosen i.1.2.2 I).map fun r => X.count r - 1) = X := by
    have h : ∀ r ∈ chosen i.1.2.2 I,
        Multiset.replicate (X.count r - 1 + 1) r = X.count r • {r} := fun r hr => by
      rw [Multiset.nsmul_singleton, Nat.sub_add_cancel (Multiset.count_pos.mpr (hm.mp hr))]
    rw [uses, List.zipWith_map_right, List.zipWith_self, List.map_congr_left h,
      ← List.sum_toFinset _ hn]
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq X]
    exact Finset.sum_congr (Finset.ext fun r => by simp [hm]) fun _ _ => rfl
  rwa [hu, ← Multiset.coe_replicate]

/-! ### Membership in NP -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit

/-- The map from an instance and positions of productions to the equations of the productions there
is raw polynomial-time. -/
private theorem polyEquations : PolyRaw fun z : SingleLetterCFLMembershipInstance × List ℕ =>
    equations z.1.1.2.1 z.1.2 (chosen z.1.1.2.2 z.2) := by
  unfold equations equation chosen
  simp only [Multiset.coe_count, List.count_eq_length_filter, beq_eq_decide]
  fun_prop

/-- Some raw polynomial-time test accepts an instance and positions of productions exactly when the
instance is well-formed and the productions there are ordered from its start symbol. -/
private theorem exists_test : ∃ T : SingleLetterCFLMembershipInstance × List ℕ → Bool,
    PolyRaw T ∧ ∀ i I, T (i, I) = true ↔
      WellFormed i ∧ Ordered [(false, i.1.2.1)] (chosen i.1.2.2 I).zipIdx := by
  refine ⟨fun z => let e := (chosen z.1.1.2.2 z.2).zipIdx
    decide (z.1.1.2.1 < z.1.1.1) && (z.1.1.2.2.all fun r => decide (r.1 < z.1.1.1) &&
      r.2.all fun s => decide (s.2 < if s.1 then 1 else z.1.1.1)) && decide (0 < z.1.2) &&
        e.all fun p => decide (lhs p.1 = (false, z.1.1.2.1)) ||
          e.any fun q => decide (q.2 < p.2) && decide (lhs p.1 ∈ q.1.2),
    by unfold chosen; fun_prop, fun i I => ?_⟩
  have hs (s : Sym) (n : ℕ) :
      (s.2 < if s.1 then 1 else n) ↔ if s.1 then s.2 < 1 else s.2 < n := by split <;> rfl
  simp [WellFormed, QuasiRealTimeLanguageMembership.GrammarWellFormed, Ordered, hs, and_assoc]

open Cslib.CookLevin (satDec satVerifier satVerifier_verifies) in
open FrameLoop StreamScan in
/-- **SINGLE-LETTER CONTEXT-FREE LANGUAGE MEMBERSHIP belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem singleLetterCFLMembership_mem_NP :
    singleLetterCFLMembershipDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    polyCanonical_nat (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat))))))
        polyCanonical_nat
  have hd := polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))))))
        polyDecodable_nat
  -- Reduce the equations to SAT, whose verifier is sound for certificates of any length.
  obtain ⟨g, hg, hred⟩ := cook_levin_SAT_np_complete.2 _
    NonnegativeIntegerSolutionLinearEquations.nonnegativeIntegerSolutionLinearEquations_mem_NP
  have hsat (S K : ℕ) (e : List Production) : satDec (g (bitEncode (equations S K e))) = true ↔
      NonnegativeIntegerSolutionLinearEquationsFeasible (equations S K e) := by
    have hw : NonnegativeIntegerSolutionLinearEquations.WellFormed (equations S K e) := by
      simp only [NonnegativeIntegerSolutionLinearEquations.WellFormed, equations, equation,
        List.forall_mem_map, List.length_map, implies_true]
    simp [← hred, nonnegativeIntegerSolutionLinearEquationsDec, hw]
  have hv : PolyRaw fun c : NonnegativeIntegerSolutionLinearEquationsInstance × List Bool =>
      (satVerifier (g (bitEncode c.1), c.2)).ret :=
    ⟨fun s => [(satVerifier (g (firstFrame s), unframeBits (afterFrame s))).ret],
      polyBit ((polyPair (polyFirstFrame.comp hg) (polyAfterFrame.comp (polyBlocks _ _ _))).comp
        Cslib.Complexity.SatVerifier.Machine.isPolyTime_satVerifier),
      fun c => by simp [PolyRaw.encode_prod, PolyRaw.encode_bool, unframeBits_encode]⟩
  obtain ⟨T, hT, hTe⟩ := exists_test
  have hz : PolyRaw fun z : SingleLetterCFLMembershipInstance × List ℕ × List Bool =>
    (z.1, z.2.1) := by fun_prop
  obtain ⟨F, hF, hFe⟩ := polyEquations
  obtain ⟨p, hp⟩ := (hF.comp hg).length_bound
  -- A certificate pairs positions of productions with a certificate for the SAT verifier.
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SingleLetterCFLMembershipFeasible i)
    hc hd (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_bool)) (polyDecodable_prod
        (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_bool))
    (fun x => ?_) ((hz.comp hT).and_comp
      (((hz.comp polyEquations).pair PolyRaw.snd_snd).comp hv)) (fun i ⟨I, u⟩ h => ?_)
    (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1 + 3 * p.comp
      (2 * Polynomial.X + 1 + Polynomial.X * (2 * Polynomial.X + 1))) fun i hi => ?_
  · cases h : bitDecode (α := SingleLetterCFLMembershipInstance) x <;>
      simp [singleLetterCFLMembershipDec, h]
  · obtain ⟨h, hu⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hw, ho⟩ := (hTe i I).mp h
    exact ⟨hw, feasible_of_accepted ⟨ho, (hsat ..).mp <| Cslib.Complexity.language_satRel ▸
      Cslib.SearchProblemsWanted.SearchRel.language_eq_true_iff.mpr ⟨u, hu⟩⟩⟩
  · obtain ⟨I, h₁, h₂, ho, he⟩ := exists_accepted hi.2
    obtain ⟨u, hu, hv⟩ := (satVerifier_verifies _).mp ((hsat ..).mpr he)
    refine ⟨(I, u), by simp [(hTe i I).mpr ⟨hi.1, ho⟩, hv], ?_⟩
    have hP : i.1.2.2.length ≤ (bitEncode i).length := by
      have h := length_le_length_bitEncode i.1.2.2
      simp only [length_bitEncode_prod]
      omega
    have hI := bounded_nat_list_encode_length_le I _ (h₁.trans hP) fun j hj =>
      (h₂ j hj).trans_le hP
    have hu := (hu.trans (by simpa [hFe] using hp (bitEncode (i, I)))).trans
      (MetaMathlibExt.TM2Composition.eval_mono p
        ((length_bitEncode_prod _).trans_le (Nat.add_le_add_left hI _)))
    have hu' := length_bitEncode_list_le (l := u) (m := 1) fun _ _ => le_rfl
    rw [length_bitEncode_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat] at hu ⊢
    omega

end MetaMathlibExt.Complexity.NPComplete.SingleLetterCFLMembership
