/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau.Machine

/-!
# Immerman-Vardi: the positive body of the run relation, and its soundness

The run relation of a machine `M` on an ordered graph `G` with `n` vertices relates a time `t`
and a position `x` (both `d`-tuples of vertices, read as numbers by `tupleVal`) and a vertex `e`
coding a label of a fact (`code`). Its intended value `Truth` holds when the fact with label
coded by `e` holds at position `x` of the configuration at time `t` of the run of `M` on the
machine input of `G`.

`Body` is one step of derivation: a fact at time `0` follows from the input; a fact about the
label and state, a stack length or a cell at time `t + 1` follows from the situation at time `t`
(its label and state and its windows) together with the length of the stack at time `t` and, for
a cell below the pushed region, the same cell at time `t`; a window fact follows from the length
and the top cells of the stack at the same time. `Body` uses the relation only positively.

`truth_closed`: the true facts are closed under `Body`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau

open Cslib.Complexity.CookLevin.Situation Turing

variable {M : FinTM2} {n d : ℕ}

/-- **Relations on facts.** For $n, d \in \mathbb{N}$, a relation on facts is a predicate on
triples $(t, x, e)$ of two $d$-tuples of vertices $t, x \in \{0, \dots, n - 1\}^d$ and a vertex
$e \in \{0, \dots, n - 1\}$. -/
abbrev Rel (n d : ℕ) : Type := (Fin d → Fin n) → (Fin d → Fin n) → Fin n → Prop

/-- **A relation at a label.** For a relation $X$ on facts, $d$-tuples $t, y$ and a label $l$,
$X$ holds at $l$ when $X(t, y, e)$ for some vertex $e$ whose value is the code of $l$. -/
def HoldsAt (X : Rel n d) (t y : Fin d → Fin n) (l : Lab M) : Prop :=
  ∃ e : Fin n, (e : ℕ) = code M l ∧ X t y e

/-- **A relation names a situation.** A relation $X$ on facts names the situation
$((\ell, v), W)$ at time $t$ when $X$ holds at $(t, t)$ at the label $(\ell, v)$ and, for every
stack $k$, at the label $(k, W_k)$. -/
def NamesSit (X : Rel n d) (t : Fin d → Fin n) (S : Sit M) : Prop :=
  HoldsAt X t t (.inl S.1) ∧ ∀ k, HoldsAt X t t (.inr (.inr (.inr ⟨k, S.2 k⟩)))

/-- **A window cell agrees with a relation.** For a relation $X$ on facts, a time $t$, a height
$h$ (a $d$-tuple read as a number), a stack $k$ and a depth $j$: the empty cell agrees when
$h \le j$; a symbol $a$ agrees when $X$ holds at time $t$ and position $y$ at the label $(k, a)$
for some $y$ with $y + j + 1 = h$. -/
def WinOK (X : Rel n d) (t h : Fin d → Fin n) (k : M.K) (j : ℕ) : Option (symSet M k) → Prop
  | none => tupleVal h ≤ j
  | some a => ∃ y : Fin d → Fin n, tupleVal y + (j + 1) = tupleVal h ∧
      HoldsAt X t y (.inr (.inr (.inl ⟨k, a⟩)))

/-- **One derivation step for a label.** Let $\iota$ map bits to input symbols of $M$ and let $G$
be an ordered graph with machine input $u$. For a relation $X$ on facts, times and positions
$t, x$ (read as numbers) and a label, the step holds as follows.
* Label and state $q$: $t = 0$ and $q$ is the main label with the initial state; or $t = t' + 1$
  and $X$ names at $t'$ a situation whose effect has label and state $q$.
* Length of stack $k$: $t = 0$ and $x = |u|$ if $k$ is the input stack, $x = 0$ otherwise; or
  $t = t' + 1$, $X$ names at $t'$ a situation with effect leaving $P_k$ pushed and consuming $c_k$
  symbols of stack $k$, $X$ holds at $(t', h)$ at the label $k$, and
  $x = (h \mathbin{\dot{-}} c_k) + |P_k|$, with truncated subtraction $\dot{-}$.
* Cell $(k, a)$: $t = 0$, entry $x$ of the reversed input is a bit $b$ and the initial stack $k$ of
  the one-symbol input $\iota(b)$ is the single symbol $a$; or $t = t' + 1$, $X$ names a situation
  at $t'$ as above, $X$ holds at $(t', h)$ at the label $k$, and either $x + c_k < h$ and $X$
  holds at $(t', x)$ at the label $(k, a)$, or $x = (h \mathbin{\dot{-}} c_k) + j$ where entry $j$
  of the reversed $P_k$ is $a$.
* Window $(k, w)$: $X$ holds at $(t, h)$ at the label $k$ for some $h$, and every cell $w_j$
  agrees with $X$ at time $t$ and height $h$. -/
def bodyLab (inp : Bool → M.Γ M.k₀) (G : OrderedGraph) (X : Rel G.1 d)
    (t x : Fin d → Fin G.1) : Lab M → Prop
  | .inl q => (tupleVal t = 0 ∧ q = (some M.main, M.initialState)) ∨
      ∃ t' : Fin d → Fin G.1, tupleVal t' + 1 = tupleVal t ∧
        ∃ S : Sit M, ((effS M S).1, (effS M S).2.1) = q ∧ NamesSit X t' S
  | .inr (.inl k) =>
      (tupleVal t = 0 ∧ ((k = M.k₀ ∧ tupleVal x = (inputWord G).length) ∨
        (k ≠ M.k₀ ∧ tupleVal x = 0))) ∨
      ∃ t' : Fin d → Fin G.1, tupleVal t' + 1 = tupleVal t ∧ ∃ S : Sit M, NamesSit X t' S ∧
        ∃ h : Fin d → Fin G.1, HoldsAt X t' h (.inr (.inl k)) ∧
          tupleVal h - (effS M S).2.2.2 k + ((effS M S).2.2.1 k).length = tupleVal x
  | .inr (.inr (.inl ⟨k, a⟩)) =>
      (tupleVal t = 0 ∧ ∃ b : Bool, (inputWord G).reverse[tupleVal x]? = some b ∧
        (initList M [inp b]).stk k = [a.1]) ∨
      ∃ t' : Fin d → Fin G.1, tupleVal t' + 1 = tupleVal t ∧ ∃ S : Sit M, NamesSit X t' S ∧
        ∃ h : Fin d → Fin G.1, HoldsAt X t' h (.inr (.inl k)) ∧
          ((tupleVal x + (effS M S).2.2.2 k < tupleVal h ∧
              HoldsAt X t' x (.inr (.inr (.inl ⟨k, a⟩)))) ∨
            ∃ j ∈ List.range ((effS M S).2.2.1 k).length,
              ((effS M S).2.2.1 k).reverse[j]? = some a.1 ∧
                tupleVal h - (effS M S).2.2.2 k + j = tupleVal x)
  | .inr (.inr (.inr ⟨k, w⟩)) =>
      ∃ h : Fin d → Fin G.1, HoldsAt X t h (.inr (.inl k)) ∧
        ∀ j : Fin (depth M), WinOK X t h k j (w j)

/-- **One derivation step.** For a relation $X$ on facts, $(t, x, e)$ is derived in one step when
$e$ is the code of some label $l$ and the derivation step for $l$ holds at $(t, x)$. -/
def Body (inp : Bool → M.Γ M.k₀) (G : OrderedGraph) (X : Rel G.1 d)
    (t x : Fin d → Fin G.1) (e : Fin G.1) : Prop :=
  ∃ l : Lab M, (e : ℕ) = code M l ∧ bodyLab inp G X t x l

/-- **True facts of the run.** The triple $(t, x, e)$ is a true fact when $e$ is the code of a
label $l$ and the fact with label $l$ holds at position $x$ of the configuration at time $t$ of
the run of $M$ on the machine input of $G$ (with $t$ and $x$ read as numbers). -/
def Truth (inp : Bool → M.Γ M.k₀) (G : OrderedGraph) (t x : Fin d → Fin G.1) (e : Fin G.1) :
    Prop :=
  ∃ l : Lab M, (e : ℕ) = code M l ∧ Fact M (run inp G (tupleVal t)) l (tupleVal x)

/-! ### Soundness -/

section Sound

variable {inp : Bool → M.Γ M.k₀} {G : OrderedGraph}

private theorem holdsAt_truth {t y : Fin d → Fin G.1} {l : Lab M}
    (h : HoldsAt (Truth inp G) t y l) :
    Fact M (run inp G (tupleVal t)) l (tupleVal y) := by
  obtain ⟨e, he, l', he', hf⟩ := h
  rwa [code_inj M (he.symm.trans he')]

theorem run_succ (τ : ℕ) : run inp G (τ + 1) = stepI M (run inp G τ) := rfl

theorem run_zero : run inp G 0 = initList M ((inputWord G).map inp) := rfl

private theorem run_step_of_namesSit {t' : Fin d → Fin G.1} {S : Sit M}
    (hS : NamesSit (Truth inp G) t' S) :
    run inp G (tupleVal t' + 1) = applyEff (run inp G (tupleVal t')).stk (effS M S) :=
  stepI_eq_of_facts _ S (holdsAt_truth hS.1) fun k => holdsAt_truth (hS.2 k)

private theorem sound_state {t x : Fin d → Fin G.1} {q : Option M.Λ × M.σ}
    (hb : bodyLab inp G (Truth inp G) t x (.inl q)) :
    Fact M (run inp G (tupleVal t)) (.inl q) (tupleVal x) := by
  rcases hb with ⟨ht, rfl⟩ | ⟨t', ht, S, hq, hS⟩
  · rw [ht]
    rfl
  · rw [← ht, run_step_of_namesSit hS]
    exact hq

private theorem sound_len {t x : Fin d → Fin G.1} {k : M.K}
    (hb : bodyLab inp G (Truth inp G) t x (.inr (.inl k))) :
    Fact M (run inp G (tupleVal t)) (.inr (.inl k)) (tupleVal x) := by
  rcases hb with ⟨ht, ⟨hk, hx⟩ | ⟨hk, hx⟩⟩ | ⟨t', ht, S, hS, h, hh, hx⟩
  · subst hk
    simp only [Fact, ht, run_zero, Enc.initList_k₀, List.length_map]
    exact hx
  · simp only [Fact, ht, run_zero, Enc.initList_ne _ _ hk, List.length_nil]
    exact hx
  · have hh' : tupleVal h = _ := holdsAt_truth hh
    simp only [Fact, ← ht, run_step_of_namesSit hS, applyEff, List.length_append, List.length_drop]
    omega

private theorem sound_cell {t x : Fin d → Fin G.1} {k : M.K} {a : symSet M k}
    (hb : bodyLab inp G (Truth inp G) t x (.inr (.inr (.inl ⟨k, a⟩)))) :
    Fact M (run inp G (tupleVal t)) (.inr (.inr (.inl ⟨k, a⟩))) (tupleVal x) := by
  rcases hb with ⟨ht, b, hb, hk⟩ | ⟨t', ht, S, hS, h, hh, ⟨hx, hc⟩ | ⟨j, hj, hP, hx⟩⟩
  · simp only [Fact, ht, run_zero]
    by_cases hk' : k = M.k₀
    · subst hk'
      rw [Enc.initList_k₀] at hk ⊢
      rw [← List.map_reverse, List.getElem?_map, hb]
      simp only [List.cons.injEq, and_true] at hk
      rw [Option.map_some, hk]
    · rw [Enc.initList_ne _ _ hk'] at hk
      exact absurd hk (List.cons_ne_nil _ _).symm
  · have hh' : tupleVal h = _ := holdsAt_truth hh
    have hc' := holdsAt_truth hc
    simp only [Fact] at hc' ⊢
    rw [← ht, run_step_of_namesSit hS]
    simp only [applyEff]
    rw [getElem?_reverse_append_drop, ite_eq_left (by omega)]
    exact hc'
  · have hh' : tupleVal h = _ := holdsAt_truth hh
    simp only [Fact]
    rw [← ht, run_step_of_namesSit hS]
    simp only [applyEff]
    rw [List.mem_range] at hj
    rw [getElem?_reverse_append_drop, ite_eq_right (by omega)]
    convert hP using 2
    omega

private theorem sound_win {t x : Fin d → Fin G.1} {k : M.K}
    {w : Fin (depth M) → Option (symSet M k)}
    (hb : bodyLab inp G (Truth inp G) t x (.inr (.inr (.inr ⟨k, w⟩)))) :
    Fact M (run inp G (tupleVal t)) (.inr (.inr (.inr ⟨k, w⟩))) (tupleVal x) := by
  obtain ⟨h, hh, hw⟩ := hb
  have hh' : tupleVal h = _ := holdsAt_truth hh
  intro j
  have hj := hw j
  revert hj
  rcases w j with _ | a
  · intro hj
    simp only [WinOK] at hj
    simp only [Option.map_none]
    exact List.getElem?_eq_none (by omega)
  · rintro ⟨y, hy, hc⟩
    have hc' := holdsAt_truth hc
    simp only [Fact] at hc'
    rw [getElem?_reverse_eq ((run inp G (tupleVal t)).stk k) (tupleVal y) j (by omega)] at hc'
    rw [hc']
    rfl

theorem truth_closed {t x : Fin d → Fin G.1} {e : Fin G.1}
    (hB : Body inp G (Truth inp G) t x e) : Truth inp G t x e := by
  obtain ⟨l, he, hb⟩ := hB
  refine ⟨l, he, ?_⟩
  rcases l with q | k | ⟨k, a⟩ | ⟨k, w⟩
  · exact sound_state hb
  · exact sound_len hb
  · exact sound_cell hb
  · exact sound_win hb

end Sound

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Tableau
