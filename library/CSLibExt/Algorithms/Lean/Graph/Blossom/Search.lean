/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.Blossom.Flip

/-!
# The alternating search and loop erasure

`bfs` stores, for every reached state (vertex, parity), an alternating walk from an uncovered
vertex (`RevAlt`, newest vertex first). If the matching has an augmenting path, the search
reaches an uncovered vertex with odd parity (`findWalk_ne_nil`). Loop erasure of such a walk gives
an augmenting path or a flower (`eraseLoops_spec`): cutting out even cycles keeps the parity of
the walk, and at the first odd cycle the matching edge at the repeated vertex forces the cycle to
close with two non-matching edges at an even position. Flowers and blossoms are those of
[J. Edmonds, *Paths, trees, and flowers* (§4.5, p. 455)][edmonds1965paths].

## References

* [J. Edmonds, *Paths, trees, and flowers* (§4.5, p. 455)][edmonds1965paths]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Blossom

/-! ### First-found folds -/

private theorem foldl_eq_self_of_ne_nil {α : Type*} (g : List ℕ → α → List ℕ)
    (h1 : ∀ acc a, acc ≠ [] → g acc a = acc) :
    ∀ (l : List α) (acc : List ℕ), acc ≠ [] → l.foldl g acc = acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.foldl_cons, h1 acc a h]
    exact foldl_eq_self_of_ne_nil g h1 l acc h

private theorem foldl_first_spec {α : Type*} (g : List ℕ → α → List ℕ) (P : α → List ℕ → Prop)
    (h1 : ∀ acc a, acc ≠ [] → g acc a = acc) (h2 : ∀ a, g [] a = [] ∨ P a (g [] a)) :
    ∀ l : List α, l.foldl g [] = [] ∨ ∃ a ∈ l, P a (l.foldl g [])
  | [] => Or.inl rfl
  | a :: l => by
    rw [List.foldl_cons]
    by_cases hne : g [] a = []
    · rw [hne]
      rcases foldl_first_spec g P h1 h2 l with h' | ⟨b, hb, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h'⟩
    · rw [foldl_eq_self_of_ne_nil g h1 l _ hne]
      exact Or.inr ⟨a, by simp, (h2 a).resolve_left hne⟩

private theorem foldl_first_ne_nil {α : Type*} (g : List ℕ → α → List ℕ)
    (h1 : ∀ acc a, acc ≠ [] → g acc a = acc) (Q : α → Prop) (h3 : ∀ a, Q a → g [] a ≠ []) :
    ∀ l : List α, (∃ a ∈ l, Q a) → l.foldl g [] ≠ []
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | a :: l, ⟨b, hb, hq⟩ => by
    rw [List.foldl_cons]
    by_cases hne : g [] a = []
    · rw [hne]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hne (h3 b hq)
      · exact foldl_first_ne_nil g h1 Q h3 l ⟨b, hb, hq⟩
    · rw [foldl_eq_self_of_ne_nil g h1 l _ hne]
      exact hne

@[simp] theorem hasEdge_eq_false {E : List (ℕ × ℕ)} {u v : ℕ} :
    hasEdge E u v = false ↔ ¬ InM E u v := by
  rw [← Bool.not_eq_true, hasEdge_eq_true]

@[simp] theorem exposed_eq_false {M : List (ℕ × ℕ)} {x : ℕ} :
    exposed M x = false ↔ Covered M x := by
  rw [← Bool.not_eq_true, exposed_eq_true, not_not]

@[simp] theorem touches_eq_false {x : ℕ} {e : ℕ × ℕ} :
    touches x e = false ↔ ¬ (e.1 = x ∨ e.2 = x) := by
  rw [← Bool.not_eq_true, touches_eq_true]

/-! ### Stored walks -/

/-- **Stored alternating walk.** A walk $w = [w_0, \dots, w_\ell]$ (newest vertex first) reaching
$w_0$ with parity $p$: it is nonempty, $\ell \equiv p \pmod 2$, consecutive entries are adjacent in
$E$, $\{w_j, w_{j+1}\}$ is an edge of $M$ exactly when $j + p$ is even, and the start $w_\ell$ is
not covered by $M$. -/
structure RevAlt (E M : List (ℕ × ℕ)) (w : List ℕ) (p : ℕ) : Prop where
  /-- The walk is nonempty. -/
  pos : 0 < w.length
  /-- Its number of edges has parity `p`. -/
  parity : (w.length + p) % 2 = 1
  /-- Consecutive vertices are adjacent. -/
  adj : ∀ j, j + 1 < w.length → Adj E (w.getD j 0) (w.getD (j + 1) 0)
  /-- Edges alternate. -/
  alt : ∀ j, j + 1 < w.length → (InM M (w.getD j 0) (w.getD (j + 1) 0) ↔ (j + p) % 2 = 0)
  /-- The walk starts at an uncovered vertex. -/
  start : ¬ Covered M (w.getD (w.length - 1) 0)

-- A valid walk table: every nonempty entry `2v + p` is a stored alternating walk reaching `v`
-- with parity `p`.
def TableOK (E M : List (ℕ × ℕ)) (W : List (List ℕ)) : Prop :=
  ∀ s, W.getD s [] ≠ [] → RevAlt E M (W.getD s []) (s % 2) ∧ (W.getD s []).getD 0 0 = s / 2

theorem extendTo_spec (E M : List (ℕ × ℕ)) (W : List (List ℕ)) (x : ℕ) (odd : Bool) :
    extendTo E M W x odd = [] ∨ ∃ e ∈ E, (e.1 = x ∨ e.2 = x) ∧
      (odd = true → ¬ InM M x (other x e)) ∧ (odd = false → InM M x (other x e)) ∧
      W.getD (2 * other x e + (if odd then 0 else 1)) [] ≠ [] ∧
      extendTo E M W x odd = x :: W.getD (2 * other x e + (if odd then 0 else 1)) [] := by
  unfold extendTo
  apply foldl_first_spec _ (fun e r => (e.1 = x ∨ e.2 = x) ∧
      (odd = true → ¬ InM M x (other x e)) ∧ (odd = false → InM M x (other x e)) ∧
      W.getD (2 * other x e + (if odd then 0 else 1)) [] ≠ [] ∧
      r = x :: W.getD (2 * other x e + (if odd then 0 else 1)) [])
  · intro acc e hacc
    have : acc.length ≠ 0 := by simpa using hacc
    simp [this]
  · intro e
    generalize W.getD (2 * other x e + (if odd then 0 else 1)) [] = t
    by_cases h1 : e.1 = x ∨ e.2 = x <;> by_cases h2 : InM M x (other x e) <;>
      by_cases h3 : t = [] <;> cases odd <;> simp_all

theorem extendTo_ne_nil {E M : List (ℕ × ℕ)} {W : List (List ℕ)} {x : ℕ} {odd : Bool}
    (h : ∃ e ∈ E, (e.1 = x ∨ e.2 = x) ∧
      (odd = true → ¬ InM M x (other x e)) ∧ (odd = false → InM M x (other x e)) ∧
      W.getD (2 * other x e + (if odd then 0 else 1)) [] ≠ []) :
    extendTo E M W x odd ≠ [] := by
  unfold extendTo
  apply foldl_first_ne_nil _ _ _ _ E h
  · intro acc e hacc
    have : acc.length ≠ 0 := by simpa using hacc
    simp [this]
  · rintro e ⟨h1, h2, h3, h4⟩
    revert h4
    generalize W.getD (2 * other x e + (if odd then 0 else 1)) [] = t
    intro h4
    cases odd <;> simp_all

theorem getD_bfsStep (n : ℕ) (E M : List (ℕ × ℕ)) (W : List (List ℕ)) (s : ℕ) :
    (bfsStep n E M W).getD s [] = if s < 2 * n then
      (if (W.getD s []).length = 0 then extendTo E M W (s / 2) (decide (s % 2 = 1))
        else W.getD s []) else [] := by
  unfold bfsStep
  by_cases h : s < 2 * n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [h]

theorem getD_bfsInit (n : ℕ) (M : List (ℕ × ℕ)) (s : ℕ) :
    (bfsInit n M).getD s [] =
      if s < 2 * n ∧ s % 2 = 0 ∧ exposed M (s / 2) = true then [s / 2] else [] := by
  unfold bfsInit
  by_cases h : s < 2 * n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    by_cases h2 : s % 2 = 0 <;> cases hx : exposed M (s / 2) <;> simp [h, h2, hx]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [h]

theorem tableOK_bfsInit (n : ℕ) (E M : List (ℕ × ℕ)) : TableOK E M (bfsInit n M) := by
  intro s hs
  rw [getD_bfsInit] at hs ⊢
  split_ifs at hs ⊢ with h
  · refine ⟨⟨by simp, by simp; omega, fun j hj => by simp at hj, fun j hj => by simp at hj,
      by simpa using h.2.2⟩, by simp⟩
  · exact absurd rfl hs

-- One round of the search keeps the table valid.
theorem tableOK_bfsStep {n : ℕ} {E M : List (ℕ × ℕ)} {W : List (List ℕ)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (hW : TableOK E M W) : TableOK E M (bfsStep n E M W) := by
  intro s hs
  rw [getD_bfsStep] at hs ⊢
  split_ifs at hs ⊢ with h1 h2
  · rcases extendTo_spec E M W (s / 2) (decide (s % 2 = 1)) with h | h
    · exact absurd h hs
    obtain ⟨e, he, htouch, hodd, heven, hne, heq⟩ := h
    rw [heq]
    set v := other (s / 2) e with hv
    set t := 2 * v + (if decide (s % 2 = 1) then 0 else 1) with ht
    obtain ⟨hR, hhead⟩ := hW t hne
    have ht2 : t % 2 = (s + 1) % 2 := by
      by_cases hs2 : s % 2 = 1
      · simp only [ht, hs2, decide_true, ite_true]; omega
      · simp only [ht, hs2, decide_false, Bool.false_eq_true, ite_false]; omega
    have htv : t / 2 = v := by
      by_cases hs2 : s % 2 = 1
      · simp only [ht, hs2, decide_true, ite_true]; omega
      · simp only [ht, hs2, decide_false, Bool.false_eq_true, ite_false]; omega
    rw [ht2] at hR
    rw [htv] at hhead
    have hadj : Adj E (s / 2) v := by
      rcases eq_or_eq_of_touches htouch with h | h
      · have := hE e he; rw [h] at this he
        exact ⟨this, Or.inl he⟩
      · have := hE e he; rw [h] at this he
        exact ⟨this.symm, Or.inr he⟩
    refine ⟨⟨by simp, ?_, ?_, ?_, ?_⟩, by simp⟩
    · have := hR.parity; simp only [List.length_cons]; omega
    · intro j hj
      rcases j with _ | j
      · rw [List.getD_cons_zero, List.getD_cons_succ, hhead]; exact hadj
      · simp only [List.getD_cons_succ]; exact hR.adj j (by simpa using hj)
    · intro j hj
      rcases j with _ | j
      · simp only [List.getD_cons_zero, List.getD_cons_succ, hhead]
        by_cases hs2 : s % 2 = 1
        · simp only [hs2, decide_true, forall_const] at hodd
          simp only [hodd, false_iff]; omega
        · simp only [hs2, decide_false, forall_const] at heven
          simp only [heven, true_iff]; omega
      · simp only [List.getD_cons_succ]
        rw [hR.alt j (by simpa using hj)]
        omega
    · have := hR.start
      have hl := hR.pos
      simp only [List.length_cons, Nat.add_sub_cancel]
      obtain ⟨k, hk⟩ : ∃ k, (W.getD t []).length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hl).symm⟩
      rw [hk, Nat.add_sub_cancel] at this
      rw [hk, List.getD_cons_succ]
      exact this
  · exact hW s hs
  · exact absurd rfl hs

theorem tableOK_iterate {n : ℕ} {E M : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    ∀ k, TableOK E M ((bfsStep n E M)^[k] (bfsInit n M))
  | 0 => tableOK_bfsInit n E M
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact tableOK_bfsStep hE (tableOK_iterate hE k)

theorem bfsStep_ne_nil {n : ℕ} {E M : List (ℕ × ℕ)} {W : List (List ℕ)} {s : ℕ}
    (hs : s < 2 * n) (h : W.getD s [] ≠ []) : (bfsStep n E M W).getD s [] ≠ [] := by
  have : (W.getD s []).length ≠ 0 := by simpa using h
  rw [getD_bfsStep]
  simp only [hs, this, ↓reduceIte]
  exact h

theorem iterate_bfsStep_ne_nil {n : ℕ} {E M : List (ℕ × ℕ)} {s : ℕ} (hs : s < 2 * n) :
    ∀ (j : ℕ) (W : List (List ℕ)), W.getD s [] ≠ [] → ((bfsStep n E M)^[j] W).getD s [] ≠ []
  | 0, _, h => h
  | j + 1, W, h => by
    rw [Function.iterate_succ_apply']
    exact bfsStep_ne_nil hs (iterate_bfsStep_ne_nil hs j W h)

theorem mem_lt_of_isAugPath {n : ℕ} {E M : List (ℕ × ℕ)} {P : List ℕ}
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hP : IsAugPath E M P) {i : ℕ} (hi : i < P.length) :
    P.getD i 0 < n := by
  have hadj : ∀ u v, Adj E u v → u < n ∧ v < n := by
    rintro u v ⟨-, h | h⟩
    · exact hlt _ h
    · exact (hlt _ h).symm
  by_cases h : i + 1 < P.length
  · exact (hadj _ _ (hP.adj i h)).1
  · have := hP.two_le
    have h2 := (hadj _ _ (hP.adj (i - 1) (by omega))).2
    rwa [show i - 1 + 1 = i by omega] at h2

-- Completeness of the search: along an augmenting path `P`, the state `(p_k, k mod 2)` is
-- reached after `k` rounds.
theorem reach_of_isAugPath {n : ℕ} {E M : List (ℕ × ℕ)} {P : List ℕ}
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hP : IsAugPath E M P) :
    ∀ k, k < P.length →
      ((bfsStep n E M)^[k] (bfsInit n M)).getD (2 * P.getD k 0 + k % 2) [] ≠ []
  | 0, h0 => by
    have := mem_lt_of_isAugPath hlt hP h0
    simp only [Function.iterate_zero, id_eq, getD_bfsInit]
    have h1 : (2 * P.getD 0 0 + 0 % 2) / 2 = P.getD 0 0 := by omega
    have hc : 2 * P.getD 0 0 + 0 % 2 < 2 * n ∧ (2 * P.getD 0 0 + 0 % 2) % 2 = 0 ∧
        exposed M ((2 * P.getD 0 0 + 0 % 2) / 2) = true := by
      refine ⟨by omega, by omega, ?_⟩
      rw [h1, exposed_eq_true]; exact hP.head
    split_ifs
    simp
  | k + 1, hk => by
    have hlt' := mem_lt_of_isAugPath hlt hP hk
    rw [Function.iterate_succ_apply']
    set W := (bfsStep n E M)^[k] (bfsInit n M)
    have ih := reach_of_isAugPath hlt hP k (by omega)
    have hs2 : (2 * P.getD (k + 1) 0 + (k + 1) % 2) / 2 = P.getD (k + 1) 0 := by omega
    rw [getD_bfsStep]
    simp only [show 2 * P.getD (k + 1) 0 + (k + 1) % 2 < 2 * n by omega, ↓reduceIte]
    have htail : 2 * P.getD k 0 +
        (if decide ((2 * P.getD (k + 1) 0 + (k + 1) % 2) % 2 = 1) = true then 0 else 1) =
        2 * P.getD k 0 + k % 2 := by
      split_ifs with hh <;> simp at hh <;> omega
    have hodd : decide ((2 * P.getD (k + 1) 0 + (k + 1) % 2) % 2 = 1) = true ↔ k % 2 = 0 := by
      simp; omega
    have hadj := hP.adj k hk
    have halt := hP.alt k hk
    have hne := hadj.ne
    split_ifs with h
    · rw [hs2]
      apply extendTo_ne_nil
      rcases hadj.2 with he | he
      · refine ⟨_, he, Or.inr rfl, ?_, ?_, ?_⟩
        · rw [other_of_snd hne]
          intro ho hin
          have := halt.mp hin.symm
          rw [hodd] at ho; omega
        · rw [other_of_snd hne]
          intro ho
          refine (halt.mpr ?_).symm
          rw [← Bool.not_eq_true, hodd] at ho; omega
        · rw [other_of_snd hne, htail]; exact ih
      · refine ⟨_, he, Or.inl rfl, ?_, ?_, ?_⟩
        · rw [other_of_fst]
          intro ho hin
          have := halt.mp hin.symm
          rw [hodd] at ho; omega
        · rw [other_of_fst]
          intro ho
          refine (halt.mpr ?_).symm
          rw [← Bool.not_eq_true, hodd] at ho; omega
        · rw [other_of_fst, htail]; exact ih
    · simpa using h

theorem pickWalk_spec (n : ℕ) (M : List (ℕ × ℕ)) (W : List (List ℕ)) :
    pickWalk n M W = [] ∨
      ∃ x ∈ List.range n, ¬ Covered M x ∧ pickWalk n M W = W.getD (2 * x + 1) [] := by
  unfold pickWalk
  apply foldl_first_spec _ (fun x r => ¬ Covered M x ∧ r = W.getD (2 * x + 1) [])
  · intro acc x hacc
    have : acc.length ≠ 0 := by simpa using hacc
    simp [this]
  · intro x
    by_cases hx : Covered M x
    · have : exposed M x = false := by simpa using hx
      simp [this]
    · have : exposed M x = true := by simpa using hx
      simp only [this, List.length_nil, decide_true, Bool.and_self, ↓reduceIte]
      by_cases h : W.getD (2 * x + 1) [] = []
      · exact Or.inl h
      · exact Or.inr ⟨hx, trivial⟩

theorem pickWalk_ne_nil {n : ℕ} {M : List (ℕ × ℕ)} {W : List (List ℕ)}
    (h : ∃ x < n, ¬ Covered M x ∧ W.getD (2 * x + 1) [] ≠ []) : pickWalk n M W ≠ [] := by
  unfold pickWalk
  refine foldl_first_ne_nil _ ?_ (fun x => ¬ Covered M x ∧ W.getD (2 * x + 1) [] ≠ []) ?_ _ ?_
  · intro acc x hacc
    have : acc.length ≠ 0 := by simpa using hacc
    simp only [this, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · intro x ⟨h1, h2⟩
    have : exposed M x = true := by simpa using h1
    simp only [this, List.length_nil, decide_true, Bool.and_self, ↓reduceIte]
    exact h2
  · obtain ⟨x, hx, h⟩ := h
    exact ⟨x, List.mem_range.mpr hx, h⟩

-- A stored walk with an odd number of edges whose newest vertex is uncovered too.
def FullWalk (E M : List (ℕ × ℕ)) (w : List ℕ) : Prop :=
  RevAlt E M w 1 ∧ ¬ Covered M (w.getD 0 0)

/-- **Soundness of the alternating search.** Let $E$ be an edge list without loops and $M$ a
list of edges. If the alternating search on $(E, M)$ with vertex count $n$ returns a nonempty
walk $[w_0, \dots, w_\ell]$, then $\ell$ is odd, consecutive vertices are adjacent in $E$, the
pair $\{w_j, w_{j+1}\}$ is an edge of $M$ exactly when $j$ is odd, and neither $w_0$ nor
$w_\ell$ is an endpoint of an edge of $M$. -/
theorem findWalk_spec {n : ℕ} {E M : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (h : findWalk n E M ≠ []) : FullWalk E M (findWalk n E M) := by
  unfold findWalk at *
  rcases pickWalk_spec n M (bfs n E M) with h' | ⟨x, -, hx, h'⟩
  · exact absurd h' h
  rw [h'] at h ⊢
  obtain ⟨hR, hhead⟩ := tableOK_iterate hE n (2 * x + 1) h
  rw [show (2 * x + 1) % 2 = 1 by omega] at hR
  rw [show (2 * x + 1) / 2 = x by omega] at hhead
  refine ⟨hR, ?_⟩
  change ¬ Covered M ((((bfsStep n E M)^[n] (bfsInit n M)).getD (2 * x + 1) []).getD 0 0)
  rw [hhead]
  exact hx

theorem length_le_of_isAugPath {n : ℕ} {E M : List (ℕ × ℕ)} {P : List ℕ}
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hP : IsAugPath E M P) : P.length ≤ n := by
  have hsub : P ⊆ List.range n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := mem_lt_of_isAugPath hlt hP hi
    rw [List.getD_eq_getElem _ _ hi] at this
    exact List.mem_range.mpr this
  simpa using (List.subperm_of_subset hP.nodup hsub).length_le

/-- **Completeness of the alternating search.** Let every edge of the edge list $E$ have both
endpoints below $n$. If $E$ has an $M$-augmenting path, the alternating search on $(E, M)$ with
vertex count $n$ returns a nonempty walk. -/
theorem findWalk_ne_nil {n : ℕ} {E M : List (ℕ × ℕ)} {P : List ℕ}
    (hlt : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hP : IsAugPath E M P) : findWalk n E M ≠ [] := by
  have hlen := length_le_of_isAugPath hlt hP
  have h2 := hP.two_le
  set k := P.length - 1 with hk
  have hreach := reach_of_isAugPath hlt hP k (by omega)
  have hlast := mem_lt_of_isAugPath hlt hP (show k < P.length by omega)
  rw [show k % 2 = 1 by have := hP.even; omega] at hreach
  apply pickWalk_ne_nil
  refine ⟨P.getD k 0, hlast, hP.last, ?_⟩
  unfold bfs
  have hit : (bfsStep n E M)^[n] (bfsInit n M) =
      (bfsStep n E M)^[n - k] ((bfsStep n E M)^[k] (bfsInit n M)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  rw [hit]
  exact iterate_bfsStep_ne_nil (by omega) _ _ hreach

/-! ### Loop erasure -/

private theorem getD_drop' (l : List ℕ) (i j : ℕ) : (l.drop i).getD j 0 = l.getD (i + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem foldl_eraseStep_stop :
    ∀ (l : List ℕ) (st : List ℕ × ℕ × Bool), st.2.2 = true → l.foldl eraseStep st = st
  | [], _, _ => rfl
  | y :: l, st, h => by
    rw [List.foldl_cons, show eraseStep st y = st by simp [eraseStep, h]]
    exact foldl_eraseStep_stop l st h

-- The rest `r` of a walk continued from `x`, whose next edge has index of parity `par`:
-- consecutive vertices of `x :: r` are adjacent, the `k`-th edge is in `M` exactly when
-- `par + k` is odd, the last vertex is uncovered and the whole walk has an odd number of edges.
structure Cont (E M : List (ℕ × ℕ)) (x par : ℕ) (r : List ℕ) : Prop where
  /-- Consecutive vertices are adjacent. -/
  adj : ∀ k, k < r.length → Adj E ((x :: r).getD k 0) ((x :: r).getD (k + 1) 0)
  /-- Edges alternate. -/
  alt : ∀ k, k < r.length →
    (InM M ((x :: r).getD k 0) ((x :: r).getD (k + 1) 0) ↔ (par + k) % 2 = 1)
  /-- The walk ends at an uncovered vertex. -/
  fin : ¬ Covered M ((x :: r).getD r.length 0)
  /-- The walk has an odd number of edges. -/
  par_fin : (par + r.length) % 2 = 1

theorem Cont.tail {E M : List (ℕ × ℕ)} {x par y par' : ℕ} {r : List ℕ}
    (h : Cont E M x par (y :: r)) (hp : par' % 2 = (par + 1) % 2) : Cont E M y par' r where
  adj k hk := by simpa using h.adj (k + 1) (by simpa using hk)
  alt k hk := by
    have := h.alt (k + 1) (by simpa using hk)
    simp only [List.getD_cons_succ] at this ⊢
    rw [this]; omega
  fin := by simpa using h.fin
  par_fin := by have := h.par_fin; simp at this; omega

-- A stored alternating walk without repeated vertices.
def ErInv (E M : List (ℕ × ℕ)) (acc : List ℕ) : Prop :=
  acc.Nodup ∧ RevAlt E M acc ((acc.length + 1) % 2)

-- A flower in a simple stored walk `a`: the newest vertex `a_0` is joined by an edge outside
-- the matching to the vertex `a_d` at an even position `d ≥ 2`, and the stem
-- `a_d, …, a_{|a| - 1}` has an even number of edges.
def FlowerRev (E M : List (ℕ × ℕ)) (acc : List ℕ) (d : ℕ) : Prop :=
  ErInv E M acc ∧ d % 2 = 0 ∧ 2 ≤ d ∧ d < acc.length ∧ Adj E (acc.getD 0 0) (acc.getD d 0) ∧
    ¬ InM M (acc.getD 0 0) (acc.getD d 0) ∧ (acc.length + 1 + d) % 2 = 0

theorem erase_main {E M : List (ℕ × ℕ)} (hM : IsMatching E M) :
    ∀ (r acc : List ℕ) (d : ℕ), ErInv E M acc → Cont E M (acc.getD 0 0) ((acc.length + 1) % 2) r →
      ((r.foldl eraseStep (acc, d, false)).2.2 = false ∧
          IsAugPath E M (r.foldl eraseStep (acc, d, false)).1) ∨
        ((r.foldl eraseStep (acc, d, false)).2.2 = true ∧
          FlowerRev E M (r.foldl eraseStep (acc, d, false)).1
            (r.foldl eraseStep (acc, d, false)).2.1)
  | [], acc, d, ⟨hnd, hR⟩, hC => by
    simp only [List.foldl_nil]
    left
    refine ⟨trivial, hnd, ?_, ?_, hR.adj, ?_, by simpa using hC.fin, hR.start⟩
    · have := hC.par_fin; have := hR.pos; simp at *; omega
    · have := hC.par_fin; simp at this; omega
    · intro j hj
      rw [hR.alt j hj]
      have := hC.par_fin; simp at this; omega
  | y :: r, acc, d, ⟨hnd, hR⟩, hC => by
    rw [List.foldl_cons]
    have hstep : eraseStep (acc, d, false) y =
        if idxOf acc y = acc.length then (y :: acc, 0, false)
        else if idxOf acc y % 2 = 1 then (acc.drop (idxOf acc y), 0, false)
        else (acc, idxOf acc y, true) := by
      simp [eraseStep]
    rw [hstep]
    have hxy : Adj E (acc.getD 0 0) y := by simpa using hC.adj 0 (by simp)
    have hin : InM M (acc.getD 0 0) y ↔ (acc.length + 1) % 2 = 1 := by
      simpa using hC.alt 0 (by simp)
    split_ifs with h1 h2
    · -- push
      have hy : y ∉ acc := idxOf_eq_length_iff.mp h1
      apply erase_main hM r (y :: acc) 0
      · refine ⟨List.nodup_cons.mpr ⟨hy, hnd⟩, ⟨by simp, by simp; omega, ?_, ?_, ?_⟩⟩
        · intro j hj
          rcases j with _ | j
          · simpa using hxy.symm
          · simpa using hR.adj j (by simpa using hj)
        · intro j hj
          rcases j with _ | j
          · simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons]
            constructor
            · intro h; have := hin.mp h.symm; omega
            · intro h; exact (hin.mpr (by omega)).symm
          · simp only [List.getD_cons_succ, List.length_cons]
            rw [hR.alt j (by simpa using hj)]
            omega
        · have hs := hR.start
          obtain ⟨k, hk⟩ : ∃ k, acc.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hR.pos).symm⟩
          rw [hk, Nat.add_sub_cancel] at hs
          simp only [List.length_cons, hk, Nat.add_sub_cancel, List.getD_cons_succ]
          exact hs
      · change Cont E M y _ r
        exact hC.tail (by simp only [List.length_cons]; omega)
    · -- cut an even cycle
      have hy : y ∈ acc := by
        by_contra h; exact h1 (idxOf_eq_length_iff.mpr h)
      obtain ⟨hi, hiy⟩ := idxOf_lt_of_mem hy
      set i := idxOf acc y
      apply erase_main hM r (acc.drop i) 0
      · refine ⟨hnd.sublist (List.drop_sublist _ _), ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩⟩
        · intro j hj
          simp only [getD_drop']
          exact hR.adj (i + j) (by simp at hj; omega)
        · intro j hj
          simp only [getD_drop', List.length_drop]
          rw [show i + (j + 1) = i + j + 1 by omega, hR.alt (i + j) (by simp at hj; omega)]
          omega
        · simp only [getD_drop', List.length_drop]
          rw [show i + (acc.length - i - 1) = acc.length - 1 by omega]
          exact hR.start
      · rw [getD_drop', Nat.add_zero, hiy]
        exact hC.tail (by simp; omega)
    · -- an odd cycle: a flower
      have hy : y ∈ acc := by
        by_contra h; exact h1 (idxOf_eq_length_iff.mpr h)
      obtain ⟨hi, hiy⟩ := idxOf_lt_of_mem hy
      right
      rw [foldl_eraseStep_stop r _ rfl]
      set i := idxOf acc y
      have hi0 : i ≠ 0 := by
        intro h0; rw [h0] at hiy; exact hxy.ne hiy
      have hpar : (acc.length + 1) % 2 = 0 := by
        by_contra hp
        have h1' : InM M (acc.getD i 0) (acc.getD 0 0) := by
          rw [hiy]; exact (hin.mpr (by omega)).symm
        have h2' : InM M (acc.getD i 0) (acc.getD (i - 1) 0) := by
          have := (hR.alt (i - 1) (by omega)).mpr (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          exact this.symm
        have := hM.partner_unique h2' h1'
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          hnd.getElem_inj_iff] at this
        omega
      refine ⟨rfl, ?_⟩
      change FlowerRev E M acc i
      refine ⟨⟨hnd, hR⟩, by omega, by omega, hi, by rw [hiy]; exact hxy, ?_, by omega⟩
      rw [hiy]
      intro h
      have := hin.mp h
      omega

/-- **Loop erasure gives an augmenting path or a flower.** Let $M$ be a matching of the edge list
$E$ and $w = [w_0, \dots, w_\ell]$ a walk with $\ell$ odd, consecutive vertices adjacent in $E$,
$\{w_j, w_{j+1}\}$ an edge of $M$ exactly when $j$ is odd, and $w_0$, $w_\ell$ not covered by
$M$. If loop erasure of $w$ does not stop, its result is an $M$-augmenting path of $E$. If it
stops at position $d$ with the list $a = [a_0, \dots, a_m]$, then $a$ has no repeated vertex,
$[a_m, \dots, a_0]$ is an alternating path from the uncovered vertex $a_m$ whose edges
$\{a_{j+1}, a_j\}$ lie in $M$ exactly when $m - 1 - j$ is odd, $d \geq 2$ is even, $m - d$ is
even, and $a_0$ is joined to $a_d$ by an edge of $E$ that is not in $M$: the path
$a_m, \dots, a_d$ is the stem and $a_d, \dots, a_0, a_d$ the odd cycle of a flower in the sense
of [J. Edmonds, *Paths, trees, and flowers* (§4.5, p. 455)][edmonds1965paths]. -/
theorem eraseLoops_spec {E M : List (ℕ × ℕ)} (hM : IsMatching E M) {w : List ℕ}
    (hw : FullWalk E M w) :
    ((eraseLoops w).2.2 = false ∧ IsAugPath E M (eraseLoops w).1) ∨
      ((eraseLoops w).2.2 = true ∧ FlowerRev E M (eraseLoops w).1 (eraseLoops w).2.1) := by
  obtain ⟨hR, hhead⟩ := hw
  obtain ⟨x, r, rfl⟩ : ∃ x r, w = x :: r := by
    cases w with
    | nil => exact absurd hR.pos (by simp)
    | cons x r => exact ⟨x, r, rfl⟩
  have h0 : eraseStep ([], 0, false) x = ([x], 0, false) := by
    simp [eraseStep, idxOf]
  unfold eraseLoops
  rw [List.foldl_cons, h0]
  apply erase_main hM r [x] 0
  · refine ⟨by simp, ⟨by simp, by simp, fun j hj => by simp at hj, fun j hj => by simp at hj, ?_⟩⟩
    simpa using hhead
  · simp only [List.getD_cons_zero, List.length_singleton, Nat.reduceAdd, Nat.reduceMod]
    refine ⟨fun k hk => hR.adj k (by simpa using hk), fun k hk => ?_, ?_, ?_⟩
    · rw [hR.alt k (by simpa using hk)]; omega
    · have := hR.start; simpa using this
    · have := hR.parity; simp at this ⊢; omega

end Cslib.Algorithms.Lean.Blossom
