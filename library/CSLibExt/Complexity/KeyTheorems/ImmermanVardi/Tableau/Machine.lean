/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau.Tuple
public import CSLibExt.Computability.Complexity.CookLevin.Situation

/-!
# Immerman-Vardi: the facts of a run of a multi-stack machine

For a finite multi-stack machine `M`, the run relation records finitely many kinds of facts about
a configuration (`Lab M`): its label and state, the length of a stack, the symbol in a cell of a
stack (counted from the bottom) and the window of top cells of a stack. Only symbols that some
statement of `M` can push, or input symbols, occur (`symSet`), so there are finitely many facts
of each kind. `Fact` says which facts hold of a configuration.

A *situation* (`Sit M`) is a label and state together with a window on every stack. When the
facts of a configuration name a situation, the idle-extended step of `M` is the symbolic effect
of that situation applied to the stacks (`stepI_eq_of_facts`); every configuration of a run names
its own situation (`facts_sitOf`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

open Cslib.Complexity.CookLevin.Situation Turing

variable (M : FinTM2)

/-- **Labels of facts about a configuration.** For a finite multi-stack machine $M$ with labels
$\Lambda$, states $\sigma$, stacks $K$, window depth $D$ and, for each stack $k$, the finite set
$S_k$ of symbols that can be pushed on $k$ (or input symbols), a label is one of: a pair in
$(\Lambda \cup \{\bot\}) \times \sigma$; a stack $k \in K$; a stack $k$ with a symbol $a \in S_k$;
or a stack $k$ with a map $\{0, \dots, D - 1\} \to S_k \cup \{\bot\}$. -/
abbrev Lab : Type :=
  (Option M.Λ × M.σ) ⊕ M.K ⊕ (Σ k : M.K, symSet M k) ⊕
    (Σ k : M.K, Fin (depth M) → Option (symSet M k))

noncomputable instance instFintypeLab : Fintype (Lab M) :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  inferInstance

/-- **Code of a label.** The code of a label is its position in a fixed enumeration of the finite
set of labels, a natural number below the number of labels. -/
noncomputable def code (l : Lab M) : ℕ := Fintype.equivFin (Lab M) l

theorem code_lt (l : Lab M) : code M l < Fintype.card (Lab M) := (Fintype.equivFin (Lab M) l).2

theorem code_inj {l l' : Lab M} (h : code M l = code M l') : l = l' :=
  (Fintype.equivFin (Lab M)).injective (Fin.ext h)

/-- **Facts about a configuration.** Let $c$ be a configuration of $M$ with label $\ell$, state
$v$ and stacks $(s_k)_k$, each a list read from the top. For a label and $x \in \mathbb{N}$: the
label $(\ell', v')$ holds when $(\ell, v) = (\ell', v')$; the label $k$ holds when $x = |s_k|$;
the label $(k, a)$ holds when the cell of $s_k$ at position $x$ from the bottom holds $a$; and
the label $(k, w)$ holds when for every $j < D$ the cell of $s_k$ at depth $j$ from the top is
$w_j$ (with $\bot$ for a missing cell). Labels of the first and last kind ignore $x$. -/
def Fact (c : M.Cfg) : Lab M → ℕ → Prop
  | .inl q, _ => (c.l, c.var) = q
  | .inr (.inl k), x => x = (c.stk k).length
  | .inr (.inr (.inl ⟨k, a⟩)), x => (c.stk k).reverse[x]? = some a.1
  | .inr (.inr (.inr ⟨k, w⟩)), _ => ∀ j : Fin (depth M), (c.stk k)[(j : ℕ)]? = (w j).map (·.1)

/-- **Situations.** A situation of $M$ is a pair in $(\Lambda \cup \{\bot\}) \times \sigma$
together with, for every stack $k$, a window $\{0, \dots, D - 1\} \to S_k \cup \{\bot\}$. -/
abbrev Sit : Type :=
  (Option M.Λ × M.σ) × ((k : M.K) → Fin (depth M) → Option (symSet M k))

noncomputable instance instFintypeSit : Fintype (Sit M) :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  inferInstance

/-- **Window of a situation as a list.** For windows $W$ and a stack $k$, the list
$(W_k(0), \dots, W_k(D - 1))$ with each symbol read in the alphabet of $k$. -/
def winL (W : (k : M.K) → Fin (depth M) → Option (symSet M k)) (k : M.K) :
    List (Option (M.Γ k)) :=
  List.ofFn fun j => (W k j).map (·.1)

/-- **Effect of a situation.** The effect of a situation $((\ell, v), W)$ is the situation step of
$M$ at label $\ell$ and state $v$ on the windows $W$: a new label and state, the list of symbols
left pushed on each stack and the number of original symbols consumed from each stack. -/
def effS (S : Sit M) : Option M.Λ × M.σ × (∀ k, List (M.Γ k)) × (M.K → ℕ) :=
  sitStep M S.1.1 S.1.2 (winL M S.2)

open Classical in
/-- **Situation of a configuration.** The situation of a configuration with label $\ell$, state
$v$ and stacks $s_k$ is $((\ell, v), W)$ where $W_k(j)$ is the cell of $s_k$ at depth $j$ from the
top when it exists and lies in $S_k$, and $\bot$ otherwise. -/
noncomputable def sitOf (c : M.Cfg) : Sit M :=
  ((c.l, c.var), fun k j =>
    ((c.stk k)[(j : ℕ)]?).bind fun a => if h : a ∈ symSet M k then some ⟨a, h⟩ else none)

variable {M}

private theorem winL_eq_winC (c : M.Cfg) (W : (k : M.K) → Fin (depth M) → Option (symSet M k))
    (hW : ∀ k (j : Fin (depth M)), (c.stk k)[(j : ℕ)]? = (W k j).map (·.1)) :
    winL M W = winC M c := by
  funext k
  apply List.ext_getElem?
  intro j
  simp only [winL, winC, Cslib.Complexity.CookLevin.Situation.window, List.getElem?_ofFn,
    List.getElem?_map]
  split_ifs with hj
  · rw [List.getElem?_range hj, Option.map_some, ← hW k ⟨j, hj⟩]
  · rw [List.getElem?_eq_none (by simpa using hj)]
    rfl

theorem stepI_eq_of_facts (c : M.Cfg) (S : Sit M) {x : ℕ} (h1 : Fact M c (.inl S.1) x)
    (h2 : ∀ k, Fact M c (.inr (.inr (.inr ⟨k, S.2 k⟩))) x) :
    stepI M c = applyEff c.stk (effS M S) := by
  rw [step_agree, effS, winL_eq_winC c S.2 h2]
  simp only [Fact] at h1
  rw [← h1]

theorem facts_sitOf (c : M.Cfg) (hc : ∀ k, ∀ a ∈ c.stk k, a ∈ symSet M k) (x : ℕ) :
    Fact M c (.inl (sitOf M c).1) x ∧
      ∀ k, Fact M c (.inr (.inr (.inr ⟨k, (sitOf M c).2 k⟩))) x := by
  refine ⟨rfl, fun k j => ?_⟩
  simp only [sitOf]
  rcases h : (c.stk k)[(j : ℕ)]? with _ | a
  · rfl
  · have ha : a ∈ symSet M k := hc k a (List.mem_of_getElem? h)
    simp [ha]

/-! ### Runs -/

/-- **Run of a machine on a graph.** For a map $\iota$ from bits to input symbols of $M$, an ordered
graph $G$ and $\tau \in \mathbb{N}$, the configuration at time $\tau$ of the idle-extended run of
$M$ from the initial configuration whose input stack holds the machine input of $G$, each bit $b$
written as $\iota(b)$. -/
def run (inp : Bool → M.Γ M.k₀) (G : OrderedGraph) (τ : ℕ) : M.Cfg :=
  runI M (initList M ((inputWord G).map inp)) τ

theorem run_mem_symSet (s : List (M.Γ M.k₀)) (t : ℕ) (k : M.K) (x : M.Γ k)
    (hx : x ∈ (runI M (initList M s) t).stk k) : x ∈ symSet M k := by
  obtain ⟨i, rfl⟩ := (Enc.ofFinTM2 M).run_good s t k x hx
  exact ((symSet M k).equivFin.symm i).2

/-! ### Cells after a step -/

theorem getElem?_reverse_append_drop {γ : Type*} (P S : List γ) (c i : ℕ) :
    (P ++ S.drop c).reverse[i]? =
      if i < S.length - c then S.reverse[i]? else P.reverse[i - (S.length - c)]? := by
  rw [List.reverse_append, List.reverse_drop]
  split_ifs with h
  · rw [List.getElem?_append_left (by rw [List.length_take, List.length_reverse]; omega),
      List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by rw [List.length_take, List.length_reverse]; omega)]
    simp only [List.length_take, List.length_reverse]
    congr 1
    omega

theorem getElem?_reverse_eq {γ : Type*} (S : List γ) (y j : ℕ) (h : y + (j + 1) = S.length) :
    S.reverse[y]? = S[j]? := by
  rw [List.getElem?_reverse (by omega)]
  congr 1
  omega

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau
