/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring

/-!
# Finding a right solution of H steps with a checker of the answer or of the steps

A solution has $H$ steps, each chosen among $K$ choices, and exactly one solution is right. A
checker of the answer replies only whether an attempt is right; a checker of the steps also gives
the first wrong step of a wrong attempt. How many attempts does a deterministic strategy need in the
worst case?

* **Checker of the answer.** For $K \ge 1$, the worst-case number of attempts is exactly $K^H$. As
  long as every reply is "wrong", a deterministic strategy has received the same replies whatever
  the right solution, so it is a fixed sequence of attempts: some solution is missed by its first
  $K^H - 1$ attempts, and listing all the solutions finds each one within $K^H$ attempts.
* **Checker of the steps.** For $K \ge 1$, the worst-case number of attempts is exactly
  $H(K - 1) + 1$. The strategy that keeps the current attempt and changes its first wrong step to
  the next choice finds every solution within $H(K - 1) + 1$ attempts, and every strategy misses
  some solution in its first $H(K - 1)$ attempts.

So, for a fixed number $K \ge 2$ of choices, the worst-case number of attempts is exponential in
$H$ with a checker of the answer and linear in $H$ with a checker of the steps.

## Main statements

* `answerChecker_worstCase`: exactly $K^H$ attempts with a checker of the answer.
* `stepChecker_worstCase`: exactly $H(K - 1) + 1$ attempts with a checker of the steps.

## Proof

* **Checker of the answer.** The first $K^H - 1$ attempts miss one of the $K^H$ solutions; an
  enumeration of the solutions finds each one.
* **Checker of the steps, upper bound.** Number the choices $0, \dots, K - 1$ and change the first
  wrong step of the current attempt to the next choice, modulo $K$. The sum over the steps of the
  distance from the attempt up to the right solution, modulo $K$, is at most $H(K - 1)$ and
  decreases by exactly one at each wrong attempt.
* **Checker of the steps, lower bound.** An adversary keeps a class of candidates: the solutions
  that agree with a known prefix on the first $\ell$ steps and avoid a set $E$ of fewer than $K$
  choices at step $\ell$, of rank $(H - \ell)(K - 1) - |E|$. For every attempt some wrong reply is
  the same for all the candidates of a subclass whose rank is smaller by at most one; an induction
  on the rank gives a solution that the first $H(K - 1)$ attempts miss.

## References

* H. Lightman, V. Kosaraju, Y. Burda, H. Edwards, B. Baker, T. Lee, J. Leike, J. Schulman, I.
  Sutskever and K. Cobbe, *Let's Verify Step by Step*, preprint, 2023 (not read; unverified).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.VerifiableRewards.StepFeedbackSearch

variable {A : Type*} {H : ℕ}

/-! ### The checker of the steps -/

open Classical in
-- The reply of the checker of the steps to the attempt `x` when the right solution is `s`: `none`
-- when `x = s`, otherwise the first step at which `x` and `s` differ.
@[nolint docBlame]
noncomputable def firstWrongStep (x s : Fin H → A) : Option (Fin H) :=
  if h : (univ.filter fun i ↦ x i ≠ s i).Nonempty then some ((univ.filter fun i ↦ x i ≠ s i).min' h)
  else none

-- The replies of the checker of the steps to the first `j` attempts of the strategy `σ`, which
-- chooses each attempt from the replies so far, when the right solution is `s`.
@[nolint docBlame]
noncomputable def stepReplies (σ : List (Option (Fin H)) → Fin H → A) (s : Fin H → A) :
    ℕ → List (Option (Fin H))
  | 0 => []
  | j + 1 => stepReplies σ s j ++ [firstWrongStep (σ (stepReplies σ s j)) s]

-- The checker replies with a step `i` exactly when `x` and `s` differ at `i` and agree before.
private theorem firstWrongStep_eq_some {x s : Fin H → A} {i : Fin H} (hi : x i ≠ s i)
    (hlt : ∀ k < i, x k = s k) : firstWrongStep x s = some i := by
  classical
  have hne : (univ.filter fun i ↦ x i ≠ s i).Nonempty := ⟨i, by simp [hi]⟩
  simp only [firstWrongStep, hne, ↓reduceDIte, Option.some.injEq]
  refine le_antisymm (min'_le _ _ (by simp [hi])) (le_min' _ _ _ fun k hk ↦ ?_)
  by_contra h
  push Not at h
  exact (mem_filter.1 hk).2 (hlt k h)

-- When the checker replies with a step, the attempt is wrong at that step.
private theorem ne_of_firstWrongStep_eq_some {x s : Fin H → A} {i : Fin H}
    (h : firstWrongStep x s = some i) : x i ≠ s i := by
  classical
  unfold firstWrongStep at h
  split_ifs at h with hne
  · cases h
    exact (mem_filter.1 (min'_mem _ hne)).2

-- A wrong attempt gets a step as reply.
private theorem exists_firstWrongStep_eq_some {x s : Fin H → A} (h : x ≠ s) :
    ∃ i, firstWrongStep x s = some i := by
  classical
  have hne : (univ.filter fun i ↦ x i ≠ s i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, by simp [hi]⟩
  exact ⟨(univ.filter fun i ↦ x i ≠ s i).min' hne, by simp only [firstWrongStep, hne, ↓reduceDIte]⟩

/-! ### The strategy that moves the first wrong step to the next choice -/

-- The distance from `v` up to `t` modulo `K`, for `v, t < K`.
private def upDist (K v t : ℕ) : ℕ := if v ≤ t then t - v else t + K - v

-- The successor of `v` modulo `K`, for `v < K`.
private def succMod (K v : ℕ) : ℕ := if v + 1 < K then v + 1 else 0

-- Moving `v ≠ t` to its successor brings it one step closer to `t`.
private theorem upDist_succMod {K v t : ℕ} (hv : v < K) (ht : t < K) (hne : v ≠ t) :
    upDist K (succMod K v) t + 1 = upDist K v t := by
  unfold upDist succMod
  split_ifs <;> omega

-- The distance is at most `K - 1`.
private theorem upDist_le {K v t : ℕ} (ht : t < K) : upDist K v t ≤ K - 1 := by
  unfold upDist
  split_ifs <;> omega

variable [Fintype A]

-- The next choice after `a`, for an identification `e` of the choices with `Fin K`.
private def nextChoice (e : A ≃ Fin (Fintype.card A)) (a : A) : A :=
  e.symm ⟨succMod (Fintype.card A) (e a), by
    have := (e a).isLt
    unfold succMod
    split_ifs <;> omega⟩

-- After the reply `some i`, the `i`-th step moves to the next choice.
private def moveStep (e : A ≃ Fin (Fintype.card A)) (x : Fin H → A) :
    Option (Fin H) → Fin H → A
  | none => x
  | some i => Function.update x i (nextChoice e (x i))

-- The strategy: start from a constant attempt and move the steps given by the replies so far.
private def moveStrategy (e : A ≃ Fin (Fintype.card A)) (a₀ : A) (h : List (Option (Fin H))) :
    Fin H → A :=
  h.foldl (moveStep e) fun _ ↦ a₀

-- The total distance from the attempt `x` up to the right solution `s`.
private def potential (e : A ≃ Fin (Fintype.card A)) (s x : Fin H → A) : ℕ :=
  ∑ i, upDist (Fintype.card A) (e (x i)) (e (s i))

-- Moving a wrong step decreases the total distance by one.
private theorem potential_moveStep (e : A ≃ Fin (Fintype.card A)) (s x : Fin H → A) (i : Fin H)
    (hi : x i ≠ s i) :
    potential e s (Function.update x i (nextChoice e (x i))) + 1 = potential e s x := by
  classical
  unfold potential
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  have hrest : ∑ k ∈ univ.erase i, upDist (Fintype.card A)
      (e (Function.update x i (nextChoice e (x i)) k)) (e (s k)) =
      ∑ k ∈ univ.erase i, upDist (Fintype.card A) (e (x k)) (e (s k)) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self]
  have hne : (e (x i) : ℕ) ≠ e (s i) := fun h ↦ hi (e.injective (Fin.ext h))
  have := upDist_succMod (e (x i)).isLt (e (s i)).isLt hne
  simp only [nextChoice, Equiv.apply_symm_apply]
  omega

-- The total distance is at most `H (K - 1)`.
private theorem potential_le (e : A ≃ Fin (Fintype.card A)) (s x : Fin H → A) :
    potential e s x ≤ H * (Fintype.card A - 1) := by
  unfold potential
  calc ∑ i, upDist (Fintype.card A) (e (x i)) (e (s i)) ≤ ∑ _i : Fin H, (Fintype.card A - 1) :=
        Finset.sum_le_sum fun i _ ↦ upDist_le (e (s i)).isLt
    _ = H * (Fintype.card A - 1) := by simp

-- The strategy finds every solution within `H (K - 1) + 1` attempts.
private theorem moveStrategy_finds (e : A ≃ Fin (Fintype.card A)) (a₀ : A) (s : Fin H → A) :
    ∃ j < H * (Fintype.card A - 1) + 1,
      moveStrategy e a₀ (stepReplies (moveStrategy e a₀) s j) = s := by
  set σ := moveStrategy (H := H) e a₀ with hσ
  set a : ℕ → Fin H → A := fun j ↦ σ (stepReplies σ s j) with ha
  have hnext : ∀ j, a (j + 1) = moveStep e (a j) (firstWrongStep (a j) s) := fun j ↦ by
    simp only [ha, hσ, stepReplies, moveStrategy, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  by_contra hcon
  push Not at hcon
  have hpot : ∀ j ≤ H * (Fintype.card A - 1) + 1,
      potential e s (a j) + j = potential e s (a 0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      obtain ⟨i, hi⟩ := exists_firstWrongStep_eq_some (hcon j (by omega))
      have h1 := potential_moveStep e s (a j) i (ne_of_firstWrongStep_eq_some hi)
      rw [hnext j, hi]
      simp only [moveStep]
      have := ih (by omega)
      omega
  have := hpot _ le_rfl
  have := potential_le e s (a 0)
  omega

/-! ### The adversary -/

-- The class of solutions that agree with `t` on the steps before `ℓ` and avoid `E` at step `ℓ`.
private def InClass (ℓ : ℕ) (t : Fin H → A) (E : Finset A) (s : Fin H → A) : Prop :=
  (∀ i : Fin H, (i : ℕ) < ℓ → s i = t i) ∧ ∀ i : Fin H, (i : ℕ) = ℓ → s i ∉ E

-- For every attempt, some reply keeps a class whose rank `(H - ℓ) (K - 1) - |E|` is smaller by at
-- most one, and is the same for every solution of that class.
private theorem adversary_step (d : ℕ) : ∀ (ℓ : ℕ) (t : Fin H → A) (E : Finset A), H - ℓ = d →
    E.card < Fintype.card A → 1 ≤ (H - ℓ) * (Fintype.card A - 1) - E.card → ∀ x : Fin H → A,
    ∃ (ℓ' : ℕ) (t' : Fin H → A) (E' : Finset A) (i : Fin H), E'.card < Fintype.card A ∧
      (H - ℓ) * (Fintype.card A - 1) - E.card ≤
        (H - ℓ') * (Fintype.card A - 1) - E'.card + 1 ∧
      (∀ s, InClass ℓ' t' E' s → InClass ℓ t E s) ∧
      ∀ s, InClass ℓ' t' E' s → firstWrongStep x s = some i := by
  classical
  induction d with
  | zero =>
    intro ℓ t E hd _ hr
    rw [hd, zero_mul, Nat.zero_sub] at hr
    omega
  | succ d ih =>
    intro ℓ t E hd hE hr x
    have hℓ : ℓ < H := by omega
    by_cases h1 : ∃ j : Fin H, (j : ℕ) < ℓ ∧ x j ≠ t j
    · set F := univ.filter fun j : Fin H ↦ (j : ℕ) < ℓ ∧ x j ≠ t j with hFdef
      have hF : F.Nonempty := by
        obtain ⟨j, hj⟩ := h1
        exact ⟨j, by simp [hFdef, hj]⟩
      have hi : ((F.min' hF : Fin H) : ℕ) < ℓ ∧ x (F.min' hF) ≠ t (F.min' hF) := by
        have := F.min'_mem hF
        simpa [hFdef] using this
      refine ⟨ℓ, t, E, F.min' hF, hE, Nat.le_add_right _ _, fun s hs ↦ hs,
        fun s hs ↦ firstWrongStep_eq_some ?_ ?_⟩
      · rw [hs.1 _ hi.1]
        exact hi.2
      · intro k hk
        have hkℓ : (k : ℕ) < ℓ := lt_trans (Fin.lt_def.1 hk) hi.1
        rw [hs.1 k hkℓ]
        by_contra hxk
        have : F.min' hF ≤ k := F.min'_le k (by simp [hFdef, hkℓ, hxk])
        exact absurd hk (not_lt.2 this)
    · push Not at h1
      set i : Fin H := ⟨ℓ, hℓ⟩ with hidef
      have hagree : ∀ s, InClass ℓ t E s → ∀ k < i, x k = s k := fun s hs k hk ↦ by
        rw [h1 k hk, hs.1 k hk]
      by_cases h2 : x i ∈ E
      · refine ⟨ℓ, t, E, i, hE, Nat.le_add_right _ _, fun s hs ↦ hs,
          fun s hs ↦ firstWrongStep_eq_some ?_ (hagree s hs)⟩
        intro h
        exact hs.2 i rfl (h ▸ h2)
      by_cases h3 : E.card + 1 < Fintype.card A
      · refine ⟨ℓ, t, insert (x i) E, i, by rw [card_insert_of_notMem h2]; exact h3, ?_, ?_, ?_⟩
        · rw [card_insert_of_notMem h2]
          omega
        · intro s hs
          exact ⟨hs.1, fun k hk hmem ↦ hs.2 k hk (mem_insert_of_mem hmem)⟩
        · intro s hs
          refine firstWrongStep_eq_some ?_ fun k hk ↦ ?_
          · intro h
            exact hs.2 i rfl (h ▸ mem_insert_self _ _)
          · rw [h1 k hk, hs.1 k hk]
      · have hcard : E.card = Fintype.card A - 1 := by omega
        have e1 : (H - ℓ) * (Fintype.card A - 1) = d * (Fintype.card A - 1) +
            (Fintype.card A - 1) := by
          rw [hd]
          ring
        have e2 : H - (ℓ + 1) = d := by omega
        obtain ⟨ℓ', t', E', j, hE', hr', hsub, hrep⟩ :=
          ih (ℓ + 1) (Function.update t i (x i)) ∅ e2 (by simp; omega)
            (by rw [e2, card_empty, Nat.sub_zero]; omega) x
        refine ⟨ℓ', t', E', j, hE', ?_, fun s hs ↦ ?_, hrep⟩
        · rw [e2, card_empty, Nat.sub_zero] at hr'
          omega
        · have hs' := hsub s hs
          refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
          · rw [hs'.1 k (by omega), Function.update_of_ne]
            intro h
            rw [h, hidef] at hk
            exact lt_irrefl _ hk
          · have hki : k = i := Fin.ext hk
            rw [hs'.1 k (by omega), hki, Function.update_self]
            exact h2

-- Against every strategy, a class of rank at least `n` whose solutions all produced the replies
-- `h` contains a solution that the next `n` attempts miss.
private theorem adversary (σ : List (Option (Fin H)) → Fin H → A) (n : ℕ) :
    ∀ (ℓ : ℕ) (t : Fin H → A) (E : Finset A) (h : List (Option (Fin H))),
      E.card < Fintype.card A → n ≤ (H - ℓ) * (Fintype.card A - 1) - E.card →
      (∀ s, InClass ℓ t E s → stepReplies σ s h.length = h) →
      ∃ s, InClass ℓ t E s ∧ ∀ j, h.length ≤ j → j < h.length + n →
        σ (stepReplies σ s j) ≠ s := by
  classical
  induction n with
  | zero =>
    intro ℓ t E h hE _ _
    obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := E) (t := univ)
      (by rwa [card_univ])
    refine ⟨fun k ↦ if (k : ℕ) = ℓ then a else t k,
      ⟨fun k hk ↦ by simp [hk.ne], fun k hk ↦ by simp [hk, ha]⟩, fun j h1 h2 ↦ by omega⟩
  | succ n ih =>
    intro ℓ t E h hE hn hcons
    obtain ⟨ℓ', t', E', i, hE', hr, hsub, hrep⟩ :=
      adversary_step (H - ℓ) ℓ t E rfl hE (by omega) (σ h)
    have hcons' : ∀ s, InClass ℓ' t' E' s →
        stepReplies σ s (h ++ [some i]).length = h ++ [some i] := by
      intro s hs
      rw [List.length_append, List.length_singleton, stepReplies, hcons s (hsub s hs), hrep s hs]
    obtain ⟨s, hs, hwrong⟩ := ih ℓ' t' E' (h ++ [some i]) hE' (by omega) hcons'
    refine ⟨s, hsub s hs, fun j hj1 hj2 ↦ ?_⟩
    rcases eq_or_lt_of_le hj1 with rfl | hlt
    · rw [hcons s (hsub s hs)]
      intro heq
      have hr' := hrep s hs
      rw [heq] at hr'
      exact ne_of_firstWrongStep_eq_some hr' rfl
    · exact hwrong j (by simp; omega) (by simp; omega)

/-! ### The theorems -/

/-- **The exact worst-case number of attempts with a checker of the answer.** Let $A$ be a finite
nonempty set of $K$ choices and $H \ge 0$ a number of steps. A solution is a sequence
$(s_0, \dots, s_{H-1})$ of choices, and one solution $s$ is right. A checker of the answer replies
to an attempt $x$ only whether $x = s$. As long as every reply is "wrong", a deterministic strategy
has received the same replies whatever the right solution, so it is a fixed sequence of attempts
$x_0, x_1, \dots$. Then:

1. for every sequence of attempts there is a right solution $s$ that none of the first $K^H - 1$
   attempts finds;
2. there is a sequence of attempts that finds every right solution $s$ among its first $K^H$
   attempts.

So with a checker of the answer the worst-case number of attempts is exactly $K^H$.

Source: derived here. Background: H. Lightman, V. Kosaraju, Y. Burda, H. Edwards, B. Baker, T. Lee,
J. Leike, J. Schulman, I. Sutskever and K. Cobbe, *Let's Verify Step by Step*, preprint, 2023 (not
read; unverified). -/
theorem answerChecker_worstCase [Nonempty A] (H : ℕ) :
    (∀ x : ℕ → Fin H → A, ∃ s : Fin H → A, ∀ j < Fintype.card A ^ H - 1, x j ≠ s) ∧
    ∃ x : ℕ → Fin H → A, ∀ s : Fin H → A, ∃ j < Fintype.card A ^ H, x j = s := by
  classical
  have hcard : Fintype.card (Fin H → A) = Fintype.card A ^ H := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hpos : 0 < Fintype.card A ^ H := Nat.pow_pos Fintype.card_pos
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨s, -, hs⟩ := exists_mem_notMem_of_card_lt_card
      (s := (range (Fintype.card A ^ H - 1)).image x) (t := univ) (by
        rw [card_univ, hcard]
        calc ((range (Fintype.card A ^ H - 1)).image x).card
            ≤ (range (Fintype.card A ^ H - 1)).card := card_image_le
          _ = Fintype.card A ^ H - 1 := card_range _
          _ < Fintype.card A ^ H := by omega)
    exact ⟨s, fun j hj h ↦ hs (mem_image.2 ⟨j, mem_range.2 hj, h⟩)⟩
  · set e := Fintype.equivFin (Fin H → A)
    have hpos' : 0 < Fintype.card (Fin H → A) := by rw [hcard]; exact hpos
    refine ⟨fun j ↦ e.symm ⟨j % Fintype.card (Fin H → A), Nat.mod_lt _ hpos'⟩, fun s ↦
      ⟨e s, by rw [← hcard]; exact (e s).isLt, ?_⟩⟩
    have h1 : (⟨(e s : ℕ) % Fintype.card (Fin H → A), Nat.mod_lt _ hpos'⟩ : Fin _) = e s :=
      Fin.ext (Nat.mod_eq_of_lt (e s).isLt)
    change e.symm ⟨(e s : ℕ) % Fintype.card (Fin H → A), _⟩ = s
    rw [h1, Equiv.symm_apply_apply]

/-- **The exact worst-case number of attempts with a checker of the steps.** Let $A$ be a finite
nonempty set of $K$ choices and $H \ge 0$ a number of steps. A solution is a sequence
$(s_0, \dots, s_{H-1})$ of choices, and one solution $s$ is right. A checker of the steps replies to
an attempt $x$ "right" when $x = s$, and otherwise with the first wrong step, the least $i$ with
$x_i \ne s_i$. A deterministic strategy chooses each attempt from the list of the replies received
so far. Then:

1. for every strategy there is a right solution $s$ that none of its first $H(K - 1)$ attempts
   finds;
2. there is a strategy that finds every right solution $s$ among its first $H(K - 1) + 1$ attempts.

So with a checker of the steps the worst-case number of attempts is exactly $H(K - 1) + 1$.

Source: derived here. Background: H. Lightman, V. Kosaraju, Y. Burda, H. Edwards, B. Baker, T. Lee,
J. Leike, J. Schulman, I. Sutskever and K. Cobbe, *Let's Verify Step by Step*, preprint, 2023 (not
read; unverified). -/
theorem stepChecker_worstCase [Nonempty A] (H : ℕ) :
    (∀ σ : List (Option (Fin H)) → Fin H → A, ∃ s : Fin H → A,
      ∀ j < H * (Fintype.card A - 1), σ (stepReplies σ s j) ≠ s) ∧
    ∃ σ : List (Option (Fin H)) → Fin H → A, ∀ s : Fin H → A,
      ∃ j < H * (Fintype.card A - 1) + 1, σ (stepReplies σ s j) = s := by
  refine ⟨fun σ ↦ ?_, ⟨moveStrategy (Fintype.equivFin A) (Classical.arbitrary A),
    moveStrategy_finds _ _⟩⟩
  obtain ⟨s, -, hs⟩ := adversary σ (H * (Fintype.card A - 1)) 0
    (fun _ ↦ Classical.arbitrary A) ∅ [] (by simp [Fintype.card_pos]) (by simp)
    (fun s _ ↦ rfl)
  exact ⟨s, fun j hj ↦ hs j (Nat.zero_le _) (by simpa using hj)⟩

end Cslib.MachineLearning.VerifiableRewards.StepFeedbackSearch
