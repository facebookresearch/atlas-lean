/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.InverseHom
public import CSLibExt.Databases.RegularPathQueries
public import CSLibExt.Languages.StaticAnalysis.Supergraph
import CSLibExt.Computability.Languages.ContextFree.Substitution

/-!
# Context-free-language reachability

Use a labelled transition system as a directed graph. Its multistep relation records the
word in traversal order, including the empty word on a path of length zero. The four
queries make sense for any language. For a context-free grammar, an edge labelled by its
start symbol appears after finitely many saturation rounds exactly for the answering pairs.
This is a correctness result, not a running-time bound.

We also recover ordinary reachability when every edge carries the same letter, recognition
on the path graph of a word, and interprocedurally valid paths in a supergraph. The last
correspondence needs no finiteness hypothesis; the language with one pair of parentheses
per call index has a finite grammar exactly when there are finitely many indices.

## References

* ATLAS, *Context-free-language reachability* and *CFL-reachability in cubic time*, citing
  T. Reps, *Program analysis via graph reachability*, Information and Software Technology
  40 (1998), §§2–3 (not read; unverified).
* ATLAS, *Valid paths and IVP*, citing [T. Reps, S. Horwitz and M. Sagiv, *Precise
  interprocedural dataflow analysis via graph reachability* (POPL 1995, §2,
  Definitions 2.2–2.3)][reps1995precise] (not read; unverified).
-/

@[expose] public section

open scoped Computability

namespace Cslib.StaticAnalysis.CFLReachability

variable {V α : Type*} (G : LTS V α) (L : Language α)

/-- An **$L$-path** with word $w$ from $x$ to $y$ in a directed labelled graph is a
sequence of composable edges from $x$ to $y$ spelling $w$, with $w$ in the given language.
Vertices may repeat; the empty sequence has equal endpoints.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998),
§2, Definition 2.1 (not read; unverified). -/
def IsLPath (x : V) (w : List α) (y : V) : Prop := G.MTr x w y ∧ w ∈ L

/-- **Single source, single target.** Given a directed labelled graph, a language and two
vertices $x,y$, is there an $L$-path from $x$ to $y$? For context-free $L$ this is the
point-to-point CFL-reachability problem.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998),
§2, Definition 2.1 (not read; unverified). -/
def Reaches (x y : V) : Prop := ∃ w, IsLPath G L x w y

/-- **All pairs.** For a directed labelled graph and a language $L$, the ordered pairs
of vertices joined in that direction by an $L$-path.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998),
§2, Definition 2.1 (not read; unverified). -/
def allPairs : Set (V × V) := {p | Reaches G L p.1 p.2}

/-- **Single source.** For a directed labelled graph, a language $L$ and a vertex $x$,
the set of endpoints of $L$-paths starting at $x$.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998),
§2, Definition 2.1 (not read; unverified). -/
def singleSource (x : V) : Set V := {y | Reaches G L x y}

/-- **Single target.** For a directed labelled graph, a language $L$ and a vertex $y$,
the set of starting points of $L$-paths ending at $y$.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998),
§2, Definition 2.1 (not read; unverified). -/
def singleTarget (y : V) : Set V := {x | Reaches G L x y}

/-- When every edge of a directed graph has label $e$, reachability for the Kleene star
of the one-letter word $e$ is ordinary reachability, allowing zero steps.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998), §2 (not read; unverified). -/
theorem reaches_kstar_iff (e : α) (he : ∀ x a y, G.Tr x a y → a = e) (x y : V) :
    Reaches G ({[e]} : Language α)∗ x y ↔ G.CanReach x y := by
  refine ⟨fun ⟨w, hw, _⟩ => ⟨w, hw⟩, ?_⟩
  rintro ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  induction hw with
  | refl => exact Language.nil_mem_kstar _
  | stepL h _ ih =>
    rw [he _ _ _ h]
    exact mul_kstar_le_kstar (a := ({[e]} : Language α))
      (Language.append_mem_mul (a := [e]) rfl ih)

section Recognition

open Databases.RegularPathQueries

open Classical in
/-- The directed path spelling $w$ from vertex $0$ to vertex $|w|$, represented on the
natural numbers with all other vertices isolated. Each consecutive pair on the path
carries the corresponding letter of $w$.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998), §2 (not read; unverified). -/
noncomputable def wordGraph (w : List α) : LTS ℕ α where
  Tr x a y := (x, a, y) ∈ pathFrom 0 w

open Classical in
private theorem wordGraph_mTr_iff (w v : List α) (i j : ℕ) :
    (wordGraph w).MTr i v j ↔ Reach (pathFrom 0 w) i v j := by
  constructor
  · intro p
    induction p with
    | refl => exact .nil _
    | stepL he _ ih => exact .cons he ih
  · intro p
    induction p with
    | nil => exact .refl
    | cons he _ ih => exact .stepL he ih

/-- **Recognition as reachability.** For any language $L$ and word $w$, there is an
$L$-path from $0$ to $|w|$ in the path graph spelling $w$ exactly when $w$ belongs to $L$.
This includes the path of length zero.

Source: ATLAS, *Context-free-language reachability*, citing T. Reps, *Program analysis via
graph reachability*, Information and Software Technology 40 (1998), §2 (not read; unverified). -/
theorem reaches_wordGraph_iff (w : List α) : Reaches (wordGraph w) L 0 w.length ↔ w ∈ L := by
  classical
  constructor
  · rintro ⟨v, hp, hv⟩
    have he : v = w := by
      simpa using eq_drop_of_reach_pathFrom ((wordGraph_mTr_iff ..).mp hp) le_rfl (by simp)
    rwa [he] at hv
  · intro hw
    exact ⟨w, (wordGraph_mTr_iff ..).mpr (by simpa using reach_pathFrom 0 w), hw⟩

end Recognition

section Saturation

open Cslib.Language

/-- Augment a directed graph with one relation per nonterminal. A terminal still labels
exactly its original edges; a nonterminal labels exactly the pairs in its given relation. -/
def augment {N : Type} (R : N → V → V → Prop) : LTS V (Symbol α N) where
  Tr x s y := match s with
    | .terminal a => G.Tr x a y
    | .nonterminal A => R A x y

/-- **Grammar saturation.** In a directed labelled graph with a context-free grammar,
start with no nonterminal edges. Each round retains all previous edges and adds $x\to y$
labelled $A$ whenever a rule for $A$ has a right side spelling a path from $x$ to $y$
in the previous augmented graph. Thus an empty right side adds loops, a single symbol
copies edges, and a pair of symbols joins edges at an intermediate vertex.

Source: derived here for arbitrary right sides from the patterns on the ATLAS page
*CFL-reachability in cubic time*, citing T. Reps, *Program analysis via graph reachability*,
Information and Software Technology 40 (1998), §3, Figure 2 (not read; unverified). -/
def round (g : ContextFreeGrammar α) : ℕ → g.NT → V → V → Prop
  | 0, _, _, _ => False
  | n + 1, A, x, y => round g n A x y ∨ ∃ r ∈ g.rules, r.input = A ∧
      (augment G (round g n)).MTr x r.output y

variable {G} {g : ContextFreeGrammar α} {x y : V} {u : List (Symbol α g.NT)}

private theorem expand_path {R : g.NT → V → V → Prop}
    (hs : ∀ A a b, R A a b → ∃ w, Yields g [.nonterminal A] w ∧ G.MTr a w b)
    (hp : (augment G R).MTr x u y) : ∃ w, Yields g u w ∧ G.MTr x w y := by
  induction hp with
  | refl => exact ⟨[], .nil, .refl⟩
  | @stepL a s b _ _ he _ ih =>
    obtain ⟨w, hw, hp⟩ := ih
    cases s with
    | terminal t => exact ⟨t :: w, .terminal t hw, .stepL he hp⟩
    | nonterminal A =>
      obtain ⟨v, hv, hq⟩ := hs A a b he
      exact ⟨v ++ w, hv.append hw, hq.comp G hp⟩

private theorem round_sound (n : ℕ) (A : g.NT) (x y : V) (h : round G g n A x y) :
    ∃ w, Yields g [.nonterminal A] w ∧ G.MTr x w y := by
  induction n generalizing A x y with
  | zero => simp [round] at h
  | succ n ih =>
    rw [round] at h
    rcases h with h | ⟨r, hr, rfl, hp⟩
    · exact ih A x y h
    · obtain ⟨w, hw, hq⟩ := expand_path ih hp
      exact ⟨w, yields_of_rule hr hw, hq⟩

private theorem path_eventually {w : List α} (hw : Yields g u w) (hp : G.MTr x w y) :
    ∃ n : ℕ, ∀ k ≥ n, (augment G (round G g k)).MTr x u y := by
  induction hw generalizing x y with
  | nil => cases hp; exact ⟨0, fun _ _ => .refl⟩
  | terminal a _ ih =>
    obtain ⟨z, he, hq⟩ := LTS.MTr.cons_iff.mp hp
    obtain ⟨n, hn⟩ := ih hq
    exact ⟨n, fun k hk => .stepL he (hn k hk)⟩
  | nonterminal hr _ _ ih₁ ih₂ =>
    obtain ⟨z, h₁, h₂⟩ := hp.split
    obtain ⟨n, hn⟩ := ih₁ h₁
    obtain ⟨m, hm⟩ := ih₂ h₂
    refine ⟨max n m + 1, ?_⟩
    rintro (_ | k) hk
    · omega
    · refine .stepL ?_ (hm (k + 1) (by omega))
      change round G g (k + 1) _ _ _
      rw [round]
      exact .inr ⟨_, hr, rfl, hn k (by omega)⟩

/-- **Correctness of saturation.** For any context-free grammar and directed graph labelled
by its terminals, a pair is an answer for the grammar's language exactly when some finite
round contains the corresponding edge labelled by the initial nonterminal. The number of
rounds may depend on the pair.

Source: derived here from the grammar yields and the saturation rule. -/
theorem mem_allPairs_iff_round (G : LTS V α) (g : ContextFreeGrammar α) (x y : V) :
    (x, y) ∈ allPairs G g.language ↔ ∃ n, round G g n g.initial x y := by
  constructor
  · rintro ⟨w, hp, hw⟩
    obtain ⟨n, hn⟩ := path_eventually (mem_language_iff_yields.mp hw) hp
    exact ⟨n, (LTS.MTr.singleton_iff ..).mp (hn n le_rfl)⟩
  · rintro ⟨n, h⟩
    obtain ⟨w, hw, hp⟩ := round_sound n _ _ _ h
    exact ⟨w, hp, mem_language_iff_yields.mpr hw⟩

/-- **A uniform round bound on finite graphs.** For every context-free language $L$ there
is a grammar generating $L$ such that, on every directed labelled graph with finitely many
vertices, the pairs joined by $L$-paths are exactly the edges labelled by the start
symbol after $r n^2$ rounds, where $r$ is the number of productions and $n$ the number
of vertices. This bounds the number of parallel rounds, not the work per round.

Source: derived here by counting possible nonterminal edges. -/
theorem exists_bounded_saturation (hL : L.IsContextFree) :
    ∃ g : ContextFreeGrammar α, g.language = L ∧ ∀ (W : Type*), Finite W → ∀ H : LTS W α,
      allPairs H L = {p | round H g (g.rules.card * Nat.card W ^ 2) g.initial p.1 p.2} := by
  obtain ⟨g, rfl⟩ := hL
  refine ⟨g, rfl, ?_⟩
  intro W fin H
  -- The nonterminal type may be infinite. Only left sides of rules acquire edges.
  let edge : g.rules × W × W → g.NT × W × W := fun p => (p.1.val.input, p.2)
  let E (k : ℕ) : Set (g.NT × W × W) := {p | round H g k p.1 p.2.1 p.2.2}
  have sub (k : ℕ) : E k ⊆ Set.range edge := by
    rintro ⟨A, x, y⟩ h
    change round H g k A x y at h
    induction k with
    | zero => simp [round] at h
    | succ k ih =>
      rw [round] at h
      rcases h with h | ⟨r, hr, rfl, _⟩
      · exact ih h
      · exact ⟨(⟨r, hr⟩, x, y), rfl⟩
  have finite (k) := (Set.finite_range edge).subset (sub k)
  have mono : Monotone E := monotone_nat_of_le_succ fun k p h => by
    change round H g (k + 1) _ _ _
    rw [round]
    exact .inl h
  have count : Monotone fun k => (E k).ncard :=
    fun i j hij => Set.ncard_le_ncard (mono hij) (finite j)
  have bound (k) : (E k).ncard ≤ g.rules.card * Nat.card W ^ 2 := by
    refine (Set.ncard_le_ncard (sub k) (Set.finite_range edge)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_prod, sq, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have stay (k) (he : (E k).ncard = (E (k + 1)).ncard) :
      (E (k + 1)).ncard = (E (k + 2)).ncard := by
    have eq := Set.eq_of_subset_of_ncard_le (mono k.le_succ) he.ge (finite _)
    have fix : round H g k = round H g (k + 1) := by
      funext A x y
      exact propext (Set.ext_iff.mp eq (A, x, y))
    congr 1
    ext p
    simp only [E, Set.mem_ofPred_eq]
    conv_lhs => rw [round]
    conv_rhs => rw [round]
    rw [← fix]
  ext ⟨x, y⟩
  rw [mem_allPairs_iff_round]
  refine ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨k, hk⟩
  let b := g.rules.card * Nat.card W ^ 2
  have eq := Nat.stabilises_of_monotone count bound stay (le_max_left b k)
  have sub' := Set.eq_of_subset_of_ncard_le (mono (le_max_left b k)) eq.le (finite _)
  exact sub'.symm.subset (mono (le_max_right b k) (show (g.initial, x, y) ∈ E k from hk))

end Saturation

section Interprocedural

open Cslib.Language Supergraph

/-- **Partially balanced parentheses.** For call indices in $ι$, ignore each neutral
letter (`inl ()`) and require the remaining word to be valid: matched calls and returns
with possibly outstanding calls. A right letter carries an opening or closing index.

Source: ATLAS, *Valid paths and IVP* (matched and valid words), citing [T. Reps, S. Horwitz
and M. Sagiv, *Precise interprocedural dataflow analysis via graph reachability* (POPL 1995,
§2, Definitions 2.2–2.3)][reps1995precise] (not read; unverified). -/
def realizable (ι : Type*) : Language (Unit ⊕ ι ⊕ ι) :=
  {w | Valid (projRight w)}

private theorem valid_isContextFree (ι : Type*) [fin : Finite ι] :
    Language.IsContextFree {w : List (ι ⊕ ι) | Valid w} := by
  classical
  let := Fintype.ofFinite ι
  -- The two nonterminals stand for matched (false) and valid (true) words.
  let eps : ContextFreeRule (ι ⊕ ι) Bool := ⟨false, []⟩
  let pair (i : ι) : ContextFreeRule (ι ⊕ ι) Bool :=
    ⟨false, [.terminal (.inl i), .nonterminal false, .terminal (.inr i), .nonterminal false]⟩
  let base : ContextFreeRule (ι ⊕ ι) Bool := ⟨true, [.nonterminal false]⟩
  let pending (i : ι) : ContextFreeRule (ι ⊕ ι) Bool :=
    ⟨true, [.nonterminal true, .terminal (.inl i), .nonterminal false]⟩
  let g : ContextFreeGrammar (ι ⊕ ι) := ⟨Bool, true,
    {eps, base} ∪ (Finset.univ.image pair ∪ Finset.univ.image pending)⟩
  have rules (r : ContextFreeRule (ι ⊕ ι) Bool) : r ∈ g.rules ↔
      (r = eps ∨ r = base) ∨ (∃ i, pair i = r) ∨ ∃ i, pending i = r := by
    simp [g, or_assoc]
  let D : Bool → Language (ι ⊕ ι) := fun b => if b then {w | Valid w} else {w | Matched w}
  refine ⟨g, le_antisymm (language_le_of_valuation (g := g) (V := D) ?_) ?_⟩
  · intro r hr w hw
    rcases (rules r).mp hr with (rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain rfl : w = [] := hw
      exact Matched.nil
    · simp only [base, evalForm_cons, evalSymbol_nonterminal, evalForm_nil, mul_one] at hw
      exact Valid.matched hw
    · simp only [pair, evalForm_cons, evalSymbol_terminal, evalSymbol_nonterminal, evalForm_nil,
        mul_one] at hw
      obtain ⟨_, rfl, _, ⟨u, hu, _, ⟨_, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩ := hw
      exact Matched.pair i hu hv
    · simp only [pending, evalForm_cons, evalSymbol_terminal, evalSymbol_nonterminal, evalForm_nil,
        mul_one] at hw
      obtain ⟨u, hu, _, ⟨_, rfl, v, hv, rfl⟩, rfl⟩ := hw
      exact Valid.pending i hu hv
  · have matched {w} (h : Matched (ι := ι) w) : Yields g [.nonterminal false] w := by
      induction h with
      | nil => exact yields_of_rule (r := eps) ((rules _).mpr (.inl (.inl rfl))) .nil
      | pair i _ _ hu hv =>
        exact yields_of_rule (r := pair i) ((rules _).mpr (.inr (.inl ⟨i, rfl⟩)))
          (.terminal _ (hu.append (.terminal _ hv)))
    intro w hw
    change Valid w at hw
    apply mem_language_iff_yields.mpr
    induction hw with
    | matched h => exact yields_of_rule (r := base) ((rules _).mpr (.inl (.inr rfl))) (matched h)
    | pending i _ h ih =>
      exact yields_of_rule (r := pending i) ((rules _).mpr (.inr (.inr ⟨i, rfl⟩)))
        (ih.append (.terminal _ (matched h)))

/-- The language of partially balanced parentheses with a neutral letter is context-free
in the finite-rule sense exactly when the type of call indices is finite. This concerns
the language itself, independently of which words occur in a particular graph.

Source: derived here from the productions on the ATLAS page *Valid paths and IVP*. -/
theorem realizable_isContextFree_iff (ι : Type*) : (realizable ι).IsContextFree ↔ Finite ι := by
  constructor
  · rintro ⟨g, hg⟩
    let op : ι → Unit ⊕ ι ⊕ ι := fun i => .inr (.inl i)
    have hinj : Function.Injective op := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
    apply (Set.finite_range_iff hinj).mp
    apply (grammarTerminals g).finite_toSet.subset
    rintro _ ⟨i, rfl⟩
    have hw : [op i] ∈ g.language := by
      rw [hg]
      exact Valid.pending i (.matched .nil) .nil
    exact Substitution.mem_grammarTerminals_of_derives g
      ((ContextFreeGrammar.mem_language_iff g _).mp hw) (by simp) _ (by simp)
  · intro h
    exact IsContextFree.preimage_projRight (T := Unit) (valid_isContextFree ι)

variable {P : Type*} {S : Supergraph P} {x y : S.Node}

/-- The single letter of a supergraph edge: its opening or closing parenthesis for a call
or return, and a neutral marker for ordinary flow or a bypass.

Source: derived here from the edge labels on the ATLAS page *Valid paths and IVP*. -/
def transferLetter (e : S.Edge x y) : Unit ⊕ S.CallIndex ⊕ S.CallIndex :=
  e.label.toList.head?.elim (.inl ()) Sum.inr

/-- The directed graph on the nodes of a supergraph with each edge labelled by its
transfer letter, including a neutral letter for each ordinary or bypass step. -/
def transferGraph (S : Supergraph P) : LTS S.Node (Unit ⊕ S.CallIndex ⊕ S.CallIndex) where
  Tr x a y := ∃ e : S.Edge x y, transferLetter e = a

/-- The word of an individual supergraph path, reading one transfer letter per edge in
traversal order without erasing neutral steps. -/
def transferWord (p : Quiver.Path x y) : List (Unit ⊕ S.CallIndex ⊕ S.CallIndex) :=
  (p.weight fun e => FreeMonoid.of (transferLetter e)).toList

private theorem path_of_run {w} (h : (transferGraph S).MTr x w y) :
    ∃ p : Quiver.Path x y, transferWord p = w := by
  induction h with
  | refl => exact ⟨.nil, by simp [transferWord]⟩
  | stepL he _ ih =>
    obtain ⟨e, rfl⟩ := he
    obtain ⟨p, rfl⟩ := ih
    exact ⟨(Quiver.Path.nil.cons e).comp p, by simp [transferWord]⟩

/-- **Individual realizable paths.** For any supergraph path, its transfer word labels
an $L$-path between the same endpoints for the partially balanced language $L$ exactly
when the path is interprocedurally valid.

Source: derived here from ATLAS, *Context-free-language reachability* and *Valid paths
and IVP*, using the neutral marker for edges with no parenthesis. -/
theorem isLPath_iff_mem_ivp (p : Quiver.Path x y) :
    IsLPath (transferGraph S) (realizable S.CallIndex) x (transferWord p) y ↔ p ∈ ivp x y := by
  have spec : (transferGraph S).MTr x (transferWord p) y ∧
      projRight (transferWord p) = labels p := by
    induction p with
    | nil => simp [transferWord, labels]
    | cons p e ih =>
      have hw : transferWord (p.cons e) = transferWord p ++ [transferLetter e] := by
        simp [transferWord]
      rw [hw, projRight_append, ih.2]
      refine ⟨ih.1.stepR _ ⟨e, rfl⟩, ?_⟩
      cases e <;> simp [labels, transferLetter, Edge.label]
  change _ ∧ Valid (projRight (transferWord p)) ↔ Valid (labels p)
  rw [spec.2, and_iff_right spec.1]

/-- **Realizable paths as language reachability.** Between any two nodes of a supergraph,
there exists an interprocedurally valid path exactly when the transfer graph admits a path
whose word is partially balanced after erasing neutral letters. The endpoints may belong
to different procedures and the call index type need not be finite.

Source: derived here from ATLAS, *Context-free-language reachability*, citing T. Reps,
*Program analysis via graph reachability*, Information and Software Technology 40 (1998),
§2 (not read; unverified). -/
theorem reaches_iff_ivp_nonempty (x y : S.Node) :
    Reaches (transferGraph S) (realizable S.CallIndex) x y ↔ (ivp x y).Nonempty := by
  constructor
  · rintro ⟨w, h, hw⟩
    obtain ⟨p, rfl⟩ := path_of_run h
    exact ⟨p, (isLPath_iff_mem_ivp p).mp ⟨h, hw⟩⟩
  · rintro ⟨p, hp⟩
    exact ⟨transferWord p, (isLPath_iff_mem_ivp p).mpr hp⟩

end Interprocedural

end Cslib.StaticAnalysis.CFLReachability
