/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.UCT

/-!
# UCT on a chain: a tower of exponentials of episodes

For an integer $D \ge 1$, the $D$-chain is a deterministic planning problem with states
$0, 1, 2, \dots$ and two actions in every state, stop and continue, stop coming first. In a
state $d < D$, stop pays $1 - (d + 1)/D$ and ends the episode's rewards (it moves to the
absorbing state $D$); continue pays $0$ and moves to $d + 1$, except in the state $D - 1$, where
it pays $1$. The stop rewards decrease along the chain, and the best reward, $1$, is reached
only by playing continue at every depth.

We run UCT on this problem, without discount, with horizon $D$, from the state $0$. Its index of
an action tried $n \ge 1$ times in a node visited $N$ times is the mean return plus
$2c\sqrt{\ln N / n}$, untried actions come first and ties go to stop.

## Main statements

* With $C = 4c^2D^2$, $b_0 = 2$ and $b_{k+1} = \max(2b_k, 1 + e^{(b_k - 1)/C})$: for every
  $n < b_{D-1}$, after $n$ episodes the best leaf (continue in the state $D - 1$) has never been
  played, and the returns recorded at the root sum to at most $n(1 - 1/D)$.
* If $c > 0$ and $C(1 + 2\ln C) \le 2^m$, then $b_{D-1}$ is at least the tower
  $\exp(\exp(\cdots\exp(1)))$ of $D - 1 - m$ exponentials, or at least $1$ when $m \ge D - 1$.

## Implementation notes

Every episode either stops at some depth $j$ or reaches the best leaf. While the best leaf has
not been played, the table satisfies three invariants at each depth $e < D$: the total return
recorded for stop is $1 - (e + 1)/D$ times its count; the total recorded for continue is at most
$1 - (e + 2)/D$ times its count; and the visits of the state $e + 1$
at depth $e + 1$ equal the count of continue at depth $e$. In the episode that first plays the
best leaf, UCT picks continue at every depth from the same table, so the index of continue is
strictly larger than that of stop. With $s$ and $n$ the counts of stop and continue and
$N = s + n$, this forces $s \ge 1$, $n < s$ and, when $n \ge 1$, $n < C \ln N$. Writing $v_e$
for one plus the visits at depth $e$, this gives $v_{D-1} \ge 2$ and
$v_e \ge \max(2v_{e+1}, 1 + e^{(v_{e+1} - 1)/C})$, so the number of that episode, $v_0$, is at
least $b_{D-1}$.

## References

* L. Orseau and R. Munos, *Super-Exponential Regret for UCT, AlphaGo and Variants*,
  arXiv:2405.04407v2, 2024, Section 2 (p. 1) and Section 5 (pp. 4–5), equations (16)–(22) (not read;
  unverified).
* [P.-A. Coquelin and R. Munos, *Bandit Algorithms for Tree Search*, Conference on Uncertainty in
  Artificial Intelligence, 2007, Section 2, Figure 1][coquelin2007tree] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UCT

open scoped NNReal

/-- **For an integer $D \ge 1$, the $D$-chain is a deterministic planning problem with two actions,
stop and continue, in which stopping pays less the later it happens and the reward $1$ is reached
only by continuing at every depth.**

For an integer $D \ge 1$, the $D$-chain is the following deterministic planning problem. Its states
are the natural numbers, and in every state two actions are available, stop and continue, with stop
ordered before continue. In a state $d < D$, stop pays $1 - (d + 1)/D$ and moves to the state $D$;
continue pays $0$ and moves to $d + 1$ when $d + 1 < D$, and pays $1$ and moves to $D$ when
$d = D - 1$. In a state $d \ge D$ both actions pay $0$ and stay in $d$.

Source: L. Orseau and R. Munos, *Super-Exponential Regret for UCT, AlphaGo and Variants*,
arXiv:2405.04407v2, 2024, Section 2 (p. 1) (not read; unverified), there credited to [P.-A. Coquelin
and R. Munos, *Bandit Algorithms for Tree Search*, Conference on Uncertainty in Artificial
Intelligence, 2007, Section 2, Figure 1][coquelin2007tree] (not read; unverified). In the Lean form,
the states are all the natural numbers, the states $d \ge D$ pay $0$ and stay put, and stop is
ordered before continue. -/
noncomputable def chain (D : ℕ) : Simulator ℕ Bool where
  actions _ := Finset.univ
  nonempty _ := Finset.univ_nonempty
  draw s b := PMF.pure (if s < D then
      (if b then (if s + 1 < D then (s + 1, 0) else (D, 1)) else (D, 1 - ((s : ℝ) + 1) / D))
    else (s, 0))

variable {D : ℕ} {c : ℝ≥0}

-- The successor and reward of one step.
private theorem chain_draw {s : ℕ} {b : Bool} {z : ℕ × ℝ} :
    z ∈ ((chain D).draw s b).support ↔ z = if s < D then
      (if b then (if s + 1 < D then (s + 1, 0) else (D, 1)) else (D, 1 - ((s : ℝ) + 1) / D))
    else (s, 0) :=
  PMF.mem_support_pure_iff _ _

-- Visits of a node are the counts of continue and stop.
private theorem chain_visits (T : Table ℕ Bool) (e x : ℕ) :
    visits (chain D).toMenu T e x = (T e x true).count + (T e x false).count := by
  simp [visits, chain]

-- From an absorbing state, an episode returns zero and changes no key of a state below `D`.
private theorem chain_absorbing {T : Table ℕ Bool} {s : ℕ} (hs : D ≤ s) :
    ∀ {k d : ℕ} {out : ℝ × Table ℕ Bool}, out ∈ (episode (chain D) c 1 T k d s).support →
      out.1 = 0 ∧ ∀ e x b, x < D → out.2 e x b = T e x b := by
  intro k
  induction k with
  | zero =>
    intro d out ho
    obtain rfl := (PMF.mem_support_pure_iff ..).mp ho
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    intro d out ho
    obtain ⟨z, hz, child, hc, rfl⟩ := mem_support_episode_succ.mp ho
    simp only [chain_draw, not_lt.2 hs, ↓reduceIte] at hz
    subst hz
    obtain ⟨h1, h2⟩ := ih hc
    refine ⟨by simp [h1], fun e x b hx => ?_⟩
    dsimp only
    rw [record_other]
    · exact h2 e x b hx
    · intro h
      simp only [Prod.mk.injEq] at h
      omega

-- The table after an episode that continues from depth `d` and stops at depth `j`.
private noncomputable def stopTable (D : ℕ) (T : Table ℕ Bool) (d j : ℕ) : Table ℕ Bool :=
  fun e x b =>
  if x = e ∧ d ≤ e ∧ e < j ∧ b = true then (T e e true).observe (1 - ((j : ℝ) + 1) / D)
  else if x = j ∧ e = j ∧ b = false then (T j j false).observe (1 - ((j : ℝ) + 1) / D)
  else T e x b

-- The table after an episode that continues from depth `d` to the best leaf.
private noncomputable def reachTable (T : Table ℕ Bool) (d : ℕ) : Table ℕ Bool := fun e x b =>
  if x = e ∧ d ≤ e ∧ b = true then (T e e true).observe 1 else T e x b

-- Keys at or below the stopping depth are unchanged.
private theorem stopTable_of_le {T : Table ℕ Bool} {d j e : ℕ} (h : j ≤ e) :
    stopTable D T d j e e true = T e e true := by
  simp [stopTable, show ¬ e < j by omega]

-- Every key of continue on the path is observed with return 1.
private theorem reachTable_self {T : Table ℕ Bool} {d e : ℕ} (h : d ≤ e) :
    reachTable T d e e true = (T e e true).observe 1 := by
  simp [reachTable, h]

-- An episode that stops at its first depth.
private theorem chain_stop {T : Table ℕ Bool} {k d : ℕ} (hd : d < D)
    (ha : select (chain D).toMenu c T d d = false) {out : ℝ × Table ℕ Bool}
    (ho : out ∈ (episode (chain D) c 1 T (k + 1) d d).support) :
    out.1 = 1 - ((d : ℝ) + 1) / D ∧ ∀ e x b, x < D → out.2 e x b = stopTable D T d d e x b := by
  obtain ⟨z, hz, child, hc, rfl⟩ := mem_support_episode_succ.mp ho
  simp only [chain_draw, hd, ha, Bool.false_eq_true, ↓reduceIte] at hz
  subst hz
  obtain ⟨h1, h2⟩ := chain_absorbing le_rfl hc
  refine ⟨by simp [h1], fun e x b hx => ?_⟩
  dsimp only
  rw [ha]
  by_cases hk : (e, x, b) = (d, d, false)
  · simp only [Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    rw [record_same, h2 _ _ _ hx, h1]
    simp [stopTable]
  · rw [record_other _ _ hk, h2 e x b hx]
    have hf1 : ¬(x = e ∧ d ≤ e ∧ e < d ∧ b = true) := fun ⟨_, h3, h4, _⟩ => by omega
    have hf2 : ¬(x = d ∧ e = d ∧ b = false) := fun ⟨h3, h4, h5⟩ => hk (by subst h3 h4 h5; rfl)
    simp only [stopTable, hf1, hf2, ↓reduceIte]

-- Every episode from depth `d` in state `d` either stops at some depth `j` or reaches the best
-- leaf; the selections along the way are made from the starting table.
private theorem chain_path {T : Table ℕ Bool} :
    ∀ {k d : ℕ}, d + (k + 1) = D → ∀ {out : ℝ × Table ℕ Bool},
      out ∈ (episode (chain D) c 1 T (k + 1) d d).support →
      (∃ j, d ≤ j ∧ j < D ∧ (∀ e, d ≤ e → e < j → select (chain D).toMenu c T e e = true) ∧
          select (chain D).toMenu c T j j = false ∧ out.1 = 1 - ((j : ℝ) + 1) / D ∧
          ∀ e x b, x < D → out.2 e x b = stopTable D T d j e x b) ∨
        ((∀ e, d ≤ e → e < D → select (chain D).toMenu c T e e = true) ∧ out.1 = 1 ∧
          ∀ e x b, x < D → out.2 e x b = reachTable T d e x b) := by
  intro k
  induction k with
  | zero =>
    intro d hdk out ho
    have hd : d < D := by omega
    cases ha : select (chain D).toMenu c T d d with
    | false =>
      obtain ⟨h1, h2⟩ := chain_stop hd ha ho
      exact Or.inl ⟨d, le_rfl, hd, fun e h3 h4 => absurd h4 (by omega), ha, h1, h2⟩
    | true =>
      obtain ⟨z, hz, child, hc, rfl⟩ := mem_support_episode_succ.mp ho
      simp only [chain_draw, hd, ha, show ¬ d + 1 < D by omega, ↓reduceIte] at hz
      subst hz
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hc
      refine Or.inr ⟨fun e h3 h4 => ?_, by simp, fun e x b hx => ?_⟩
      · obtain rfl : e = d := by omega
        exact ha
      · dsimp only
        rw [ha]
        by_cases hk : (e, x, b) = (d, d, true)
        · simp only [Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          simp [reachTable]
        · rw [record_other _ _ hk]
          have hf : ¬(x = e ∧ d ≤ e ∧ b = true) := fun ⟨h3, h4, h5⟩ =>
            hk (by subst h3 h5; obtain rfl : x = d := (by omega); rfl)
          simp only [reachTable, hf, ↓reduceIte]
  | succ k ih =>
    intro d hdk out ho
    have hd : d < D := by omega
    cases ha : select (chain D).toMenu c T d d with
    | false =>
      obtain ⟨h1, h2⟩ := chain_stop hd ha ho
      exact Or.inl ⟨d, le_rfl, hd, fun e h3 h4 => absurd h4 (by omega), ha, h1, h2⟩
    | true =>
      obtain ⟨z, hz, child, hc, rfl⟩ := mem_support_episode_succ.mp ho
      simp only [chain_draw, hd, ha, show d + 1 < D by omega, ↓reduceIte] at hz
      subst hz
      simp only [ha]
      rcases ih (d := d + 1) (by omega) hc with
        ⟨j, hj1, hj2, hsel, hjf, h1, h2⟩ | ⟨hsel, h1, h2⟩
      · refine Or.inl ⟨j, by omega, hj2, fun e he1 he2 => ?_, hjf, by simp [h1], ?_⟩
        · rcases Nat.eq_or_lt_of_le he1 with rfl | he1
          · exact ha
          · exact hsel e he1 he2
        · intro e x b hx
          by_cases hk : (e, x, b) = (d, d, true)
          · simp only [Prod.mk.injEq] at hk
            obtain ⟨he, hxd, rfl⟩ := hk
            rw [he, hxd, record_same, h2 d d true (by omega), h1]
            simp [stopTable, show d < j by omega]
          · rw [record_other _ _ hk, h2 e x b hx]
            have hiff : (x = e ∧ d + 1 ≤ e ∧ e < j ∧ b = true) ↔
                (x = e ∧ d ≤ e ∧ e < j ∧ b = true) := by
              refine ⟨fun ⟨h3, h4, h5, h6⟩ => ⟨h3, by omega, h5, h6⟩, ?_⟩
              rintro ⟨rfl, h4, h5, rfl⟩
              refine ⟨rfl, ?_, h5, rfl⟩
              rcases Nat.eq_or_lt_of_le h4 with rfl | h4
              · exact absurd rfl hk
              · omega
            simp only [stopTable, hiff]
      · refine Or.inr ⟨fun e he1 he2 => ?_, by simp [h1], fun e x b hx => ?_⟩
        · rcases Nat.eq_or_lt_of_le he1 with rfl | he1
          · exact ha
          · exact hsel e he1 he2
        · by_cases hk : (e, x, b) = (d, d, true)
          · simp only [Prod.mk.injEq] at hk
            obtain ⟨rfl, rfl, rfl⟩ := hk
            rw [record_same, h2 _ _ _ hx, h1]
            simp [reachTable]
          · rw [record_other _ _ hk, h2 e x b hx]
            have hiff : (x = e ∧ d + 1 ≤ e ∧ b = true) ↔ (x = e ∧ d ≤ e ∧ b = true) := by
              refine ⟨fun ⟨h3, h4, h6⟩ => ⟨h3, by omega, h6⟩, ?_⟩
              rintro ⟨rfl, h4, rfl⟩
              refine ⟨rfl, ?_, rfl⟩
              rcases Nat.eq_or_lt_of_le h4 with rfl | h4
              · exact absurd rfl hk
              · omega
            simp only [reachTable, hiff]

-- The invariants of a table whose best leaf has not been played.
private def Inv (D : ℕ) (T : Table ℕ Bool) : Prop :=
  (∀ e < D, (T e e false).total = (1 - ((e : ℝ) + 1) / D) * (T e e false).count) ∧
  (∀ e < D, (T e e true).total ≤ (1 - ((e : ℝ) + 2) / D) * (T e e true).count) ∧
  (∀ e, e + 1 < D →
    (T (e + 1) (e + 1) true).count + (T (e + 1) (e + 1) false).count = (T e e true).count)

-- An episode that stops keeps the invariants.
private theorem inv_stop {T U : Table ℕ Bool} {j : ℕ} (hj : j < D) (hU : Inv D U)
    (hT : ∀ e x b, x < D → T e x b = stopTable D U 0 j e x b) : Inv D T := by
  obtain ⟨ha, hb, hc⟩ := hU
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [hT e e false he]
    by_cases hej : e = j
    · subst hej
      have hs : stopTable D U 0 e e e false = (U e e false).observe (1 - ((e : ℝ) + 1) / D) := by
        simp [stopTable]
      rw [hs]
      simp only [Stats.observe]
      push_cast
      rw [ha e he]
      ring
    · simp [stopTable, hej, ha e he]
  · rw [hT e e true he]
    by_cases hej : e < j
    · have hs : stopTable D U 0 j e e true = (U e e true).observe (1 - ((j : ℝ) + 1) / D) := by
        simp [stopTable, hej]
      rw [hs]
      simp only [Stats.observe]
      push_cast
      have h1 := hb e he
      have hle : 1 - ((j : ℝ) + 1) / D ≤ 1 - ((e : ℝ) + 2) / D := by
        have : (e : ℝ) + 2 ≤ j + 1 := by exact_mod_cast (show e + 2 ≤ j + 1 by omega)
        linarith [div_le_div_of_nonneg_right this hD.le]
      linarith
    · simp [stopTable, hej, hb e he]
  · rw [hT _ _ _ he, hT _ _ _ he, hT e e true (by omega)]
    have h := hc e he
    rcases lt_trichotomy (e + 1) j with h1 | h1 | h1
    · simp [stopTable, Stats.observe, h1, show e < j by omega, show e + 1 ≠ j by omega]
      omega
    · subst h1
      simp [stopTable, Stats.observe]
      omega
    · simp [stopTable, show ¬ e + 1 < j by omega, show ¬ e < j by omega,
        show e + 1 ≠ j by omega, h]

-- Every table after `n` episodes whose best leaf has not been played satisfies the invariants.
private theorem inv_episodes {D' n : ℕ} {T : Table ℕ Bool}
    (hT : T ∈ (episodes (chain (D' + 1)) c 1 (D' + 1) 0 n).support)
    (h0 : (T D' D' true).count = 0) : Inv (D' + 1) T := by
  induction n generalizing T with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hT
    exact ⟨fun e _ => by simp [empty], fun e _ => by simp [empty], fun e _ => by simp [empty]⟩
  | succ n ih =>
    obtain ⟨U, hU, hm⟩ := (PMF.mem_support_bind_iff ..).mp hT
    obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
    rcases chain_path (k := D') (d := 0) (by omega) ho with
      ⟨j, -, hj, -, -, -, h2⟩ | ⟨-, -, h2⟩
    · have hU0 : (U D' D' true).count = 0 := by
        have := h2 D' D' true (by omega)
        rw [stopTable_of_le (by omega)] at this
        rw [← this]
        exact h0
      exact inv_stop hj (ih hU hU0) h2
    · rw [h2 D' D' true (by omega), reachTable_self (Nat.zero_le _)] at h0
      simp [Stats.observe] at h0

-- In a table satisfying the invariants, UCT picks continue at depth `e` only if stop was tried
-- more often than continue, and, when continue was tried, its count is below `C ln N`.
private theorem chain_select_true {T : Table ℕ Bool} {e : ℕ} {C : ℝ}
    (hC : C = 4 * (c : ℝ) ^ 2 * (D : ℝ) ^ 2) (he : e < D) (hT : Inv D T)
    (hsel : select (chain D).toMenu c T e e = true) :
    1 ≤ (T e e false).count ∧ (T e e true).count < (T e e false).count ∧
      ((T e e true).count = 0 ∨
        ((T e e true).count : ℝ) < C * Real.log (visits (chain D).toMenu T e e)) := by
  have hspec := select_spec (chain D).toMenu c T e e
  simp only at hspec
  have h := hspec.2 false (Finset.mem_univ _)
  rw [hsel] at h
  have hlt := lt_of_le_of_ne h.1 fun heq => absurd (h.2 heq) (by decide)
  have hs0 : (T e e false).count ≠ 0 := by
    intro h0
    simp [priority, h0] at hlt
  by_cases hm0 : (T e e true).count = 0
  · exact ⟨Nat.one_le_iff_ne_zero.2 hs0, by omega, Or.inl hm0⟩
  have hreal := hlt
  simp only [priority, hs0, hm0, ↓reduceIte, WithTop.coe_lt_coe] at hreal
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsR : (0 : ℝ) < (T e e false).count := by exact_mod_cast Nat.pos_of_ne_zero hs0
  have hmR : (0 : ℝ) < (T e e true).count := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hmf : (T e e false).mean = 1 - ((e : ℝ) + 1) / D := by
    rw [Stats.mean, hT.1 e he, mul_div_cancel_right₀ _ hsR.ne']
  have hmt : (T e e true).mean ≤ 1 - ((e : ℝ) + 2) / D := by
    rw [Stats.mean, div_le_iff₀ hmR]
    exact hT.2.1 e he
  set N := visits (chain D).toMenu T e e with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ (T e e false).count := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hs0
    rw [hN, chain_visits]
    push_cast
    linarith [(Nat.cast_nonneg (T e e true).count : (0 : ℝ) ≤ _)]
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hgap : (1 - ((e : ℝ) + 1) / D) - (1 - ((e : ℝ) + 2) / D) = 1 / D := by ring
  have key : 1 / D + 2 * c * √(Real.log N / (T e e false).count) <
      2 * c * √(Real.log N / (T e e true).count) := by
    rw [hmf] at hreal
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * c := by positivity
  refine ⟨Nat.one_le_iff_ne_zero.2 hs0, ?_, Or.inr ?_⟩
  · by_contra hsm
    have hle : ((T e e false).count : ℝ) ≤ (T e e true).count := by
      exact_mod_cast not_lt.1 hsm
    have h1 : Real.log N / (T e e true).count ≤ Real.log N / (T e e false).count :=
      div_le_div_of_nonneg_left hL hsR hle
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hc0
    have h3 : 0 < 1 / (D : ℝ) := by positivity
    linarith
  · have h1 : 1 / (D : ℝ) < 2 * c * √(Real.log N / (T e e true).count) := by
      have : 0 ≤ 2 * c * √(Real.log N / (T e e false).count) := by positivity
      linarith
    have hy : 1 < 2 * c * √(Real.log N / (T e e true).count) * D := (div_lt_iff₀ hD).1 h1
    have hsq : (2 * c * √(Real.log N / (T e e true).count) * D) ^ 2 =
        4 * (c : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log N / (T e e true).count) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL hmR.le)]
      ring
    have h2 : 1 < 4 * (c : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log N / (T e e true).count) := by
      nlinarith
    rw [← mul_div_assoc, lt_div_iff₀ hmR, one_mul] at h2
    rw [hC]
    exact h2

-- In the episode that first plays the best leaf, the number of earlier episodes plus one is at
-- least `b (D - 1)`.
private theorem chain_first_visit {D' : ℕ} {T : Table ℕ Bool} {C : ℝ}
    (hC : C = 4 * (c : ℝ) ^ 2 * ((D' + 1 : ℕ) : ℝ) ^ 2) (hT : Inv (D' + 1) T)
    (hsel : ∀ e, e < D' + 1 → select (chain (D' + 1)).toMenu c T e e = true)
    {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) = max (2 * b k) (1 + Real.exp ((b k - 1) / C))) :
    b D' ≤ visits (chain (D' + 1)).toMenu T 0 0 + 1 := by
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have key : ∀ i, i ≤ D' → b i ≤ visits (chain (D' + 1)).toMenu T (D' - i) (D' - i) + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨hs1, -, -⟩ := chain_select_true hC (by omega) hT (hsel D' (by omega))
      rw [hb0, Nat.sub_zero, chain_visits]
      push_cast
      have : (1 : ℝ) ≤ (T D' D' false).count := by exact_mod_cast hs1
      linarith [(Nat.cast_nonneg (T D' D' true).count : (0 : ℝ) ≤ _)]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have he1 : D' - i = D' - (i + 1) + 1 := by omega
      rw [he1, chain_visits, hT.2.2 (D' - (i + 1)) (by omega)] at ih'
      obtain ⟨hs1, hms, hor⟩ :=
        chain_select_true hC (by omega) hT (hsel (D' - (i + 1)) (by omega))
      set e := D' - (i + 1)
      have hms' : ((T e e true).count : ℝ) + 1 ≤ (T e e false).count := by exact_mod_cast hms
      have hm0 : (0 : ℝ) ≤ (T e e true).count := Nat.cast_nonneg _
      have hNe : ((visits (chain (D' + 1)).toMenu T e e : ℕ) : ℝ) =
          (T e e true).count + (T e e false).count := by
        rw [chain_visits]; push_cast; ring
      rw [hb i, hNe]
      refine max_le (by linarith) ?_
      have hexp : Real.exp ((b i - 1) / C) ≤ Real.exp ((T e e true).count / C) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hC0)
      have hfin :
          Real.exp ((T e e true).count / C) ≤ (T e e true).count + (T e e false).count := by
        rcases hor with h0 | hlt
        · rw [h0]; simp; linarith
        · rcases hC0.eq_or_lt with hz | hpos
          · rw [← hz, div_zero, Real.exp_zero]; linarith
          · have hNpos : (0 : ℝ) < visits (chain (D' + 1)).toMenu T e e := by
              rw [hNe]; linarith
            have h1 : ((T e e true).count : ℝ) / C <
                Real.log (visits (chain (D' + 1)).toMenu T e e) := by
              rw [div_lt_iff₀ hpos]; linarith
            have h2 := Real.exp_lt_exp.2 h1
            rw [Real.exp_log hNpos, hNe] at h2
            exact h2.le
      linarith
  simpa using key D' le_rfl

-- The recursion at least doubles.
private theorem two_pow_le {C : ℝ} {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) = max (2 * b k) (1 + Real.exp ((b k - 1) / C))) (k : ℕ) :
    (2 : ℝ) ^ (k + 1) ≤ b k := by
  induction k with
  | zero => simp [hb0]
  | succ k ih =>
    rw [hb k, pow_succ]
    exact le_trans (by linarith) (le_max_left _ _)

-- The tower bound on the recursion.
private theorem chain_tower {C : ℝ} (hC0 : 0 < C) {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) = max (2 * b k) (1 + Real.exp ((b k - 1) / C))) {m : ℕ}
    (hm : C * (1 + 2 * Real.log C) ≤ 2 ^ m) (j : ℕ) : Real.exp^[j] 1 ≤ b (m + j) := by
  have hpow := two_pow_le hb0 hb
  rcases lt_or_ge C 1 with hC1 | hC
  · -- for `C < 1`, dividing by `C` only helps
    have key : ∀ j, Real.exp^[j] 1 ≤ b (m + j) - 1 := by
      intro j
      induction j with
      | zero =>
        have h1 := hpow m
        have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ] at h1
        simp only [Function.iterate_zero, id_eq, add_zero]
        linarith
      | succ j ih =>
        change _ ≤ b (m + j + 1) - 1
        rw [Function.iterate_succ_apply', hb (m + j)]
        have h1 := hpow (m + j)
        have h2 : (1 : ℝ) ≤ 2 ^ (m + j + 1) := one_le_pow₀ (by norm_num)
        have h3 : b (m + j) - 1 ≤ (b (m + j) - 1) / C := by
          rw [le_div_iff₀ hC0]
          nlinarith
        have h4 := Real.exp_le_exp.2 (ih.trans h3)
        have h5 := le_max_right (2 * b (m + j)) (1 + Real.exp ((b (m + j) - 1) / C))
        linarith
    linarith [key j]
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hδ : Real.log (1 + Real.log C) ≤ Real.log C :=
    Real.log_le_log (by linarith) (by linarith [Real.log_le_sub_one_of_pos hC0])
  have hit : ∀ j, 1 ≤ Real.exp^[j] 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Real.one_le_exp (by linarith)
  have key : ∀ j, Real.exp^[j] 1 + Real.log C + Real.log (1 + Real.log C) ≤
      (b (m + j) - 1) / C := by
    intro j
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, add_zero]
      rw [le_div_iff₀ hC0]
      have h1 := hpow m
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ] at h1
      nlinarith
    | succ j ih =>
      change _ ≤ (b (m + j + 1) - 1) / C
      rw [Function.iterate_succ_apply', hb (m + j), le_div_iff₀ hC0]
      have ha := hit j
      have hexp : Real.exp (Real.exp^[j] 1 + Real.log C + Real.log (1 + Real.log C)) =
          Real.exp (Real.exp^[j] 1) * C * (1 + Real.log C) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hC0, Real.exp_log (by linarith)]
      have h1 : Real.exp (Real.exp^[j] 1) * C * (1 + Real.log C) ≤
          Real.exp ((b (m + j) - 1) / C) := hexp ▸ Real.exp_le_exp.2 ih
      have h2 : (2 : ℝ) ≤ Real.exp (Real.exp^[j] 1) := by
        linarith [Real.add_one_le_exp (Real.exp^[j] 1)]
      have h3 := le_max_right (2 * b (m + j)) (1 + Real.exp ((b (m + j) - 1) / C))
      have h4 : Real.log C + Real.log (1 + Real.log C) ≤
          Real.exp (Real.exp^[j] 1) * Real.log C := by
        nlinarith [mul_le_mul_of_nonneg_right h2 hlog]
      have h5 : (Real.exp (Real.exp^[j] 1) + Real.log C + Real.log (1 + Real.log C)) * C ≤
          Real.exp (Real.exp^[j] 1) * C * (1 + Real.log C) := by
        nlinarith [mul_le_mul_of_nonneg_right h4 hC0.le]
      linarith
  have h1 := key j
  have hb1 : 1 ≤ b (m + j) := by
    have h4 := hpow (m + j)
    have h5 : (1 : ℝ) ≤ 2 ^ (m + j + 1) := one_le_pow₀ (by norm_num)
    linarith
  have h2 : (b (m + j) - 1) / C ≤ b (m + j) - 1 := div_le_self (by linarith) hC
  have h3 : 0 ≤ Real.log (1 + Real.log C) := Real.log_nonneg (by linarith)
  linarith

/-- **On the $D$-chain with $D \ge 1$, UCT with exploration constant $c > 0$ plays continue in the
state $D - 1$, the only way to the reward $1$, only after a number of episodes that is at least a
tower of $D - 1 - m$ exponentials, for every natural number $m \le D - 1$ with $C(1 + 2\ln C) \le
2^m$, where $C = 4c^2D^2$.**

Let $D \ge 1$ and $c \ge 0$. In the $D$-chain, a state $d < D$ offers two actions: stop, which pays
$1 - (d + 1)/D$ and ends the rewards, and continue, which moves to $d + 1$ and pays $0$, or $1$ when
$d = D - 1$. Run UCT on it without discount, with horizon $D$, from the state $0$ and with no
statistics at the start: in each episode, at depth $d$ and state $s$ it plays an untried action if
there is one, and otherwise an action maximizing its mean return plus $2c\sqrt{\ln N / n}$, where
$n$ is the number of times the action was played at that depth and state and $N$ the number of
visits there; in both cases stop comes first among several candidates. The statistics of an action
record the returns observed from it. Put $C = 4c^2D^2$, and let $b_0 = 2$ and
$b_{k+1} = \max\bigl(2b_k, 1 + e^{(b_k - 1)/C}\bigr)$, with $x/0 = 0$.

1. For every $n < b_{D-1}$, after $n$ episodes the action continue has never been played in the
   state $D - 1$ at depth $D - 1$, and the returns recorded at the root sum to at most
   $n(1 - 1/D)$.
2. If $c > 0$ and $C(1 + 2\ln C) \le 2^m$ for a natural number $m$, then $b_{D-1}$ is at least the
   $(D - 1 - m)$-fold iterate of the exponential at $1$, or at least $1$ when $m \ge D - 1$.

Source: L. Orseau and R. Munos, *Super-Exponential Regret for UCT, AlphaGo and Variants*,
arXiv:2405.04407v2, 2024, Section 5 (pp. 4–5), equations (16)–(22) (not read; unverified), there for
$c = \sqrt{1/2}$, that is $C = 2D^2$: the bound $m_{d-1} \ge \exp(m_d/(2D^2))$, in the notation of
that section, and a tower of $\lfloor D - 3\log_2 D - 3\rfloor$ exponentials. The statement here is
adapted from that section. Derived here: the form for every $c \ge 0$ with the recursion $b$, the
bound on the returns recorded at the root in item 1, and the condition $C(1 + 2\ln C) \le 2^m$ in
item 2. -/
theorem episodes_chain_spec {D : ℕ} (hD : 1 ≤ D) (c : ℝ≥0) {b : ℕ → ℝ} (hb0 : b 0 = 2)
    (hb : ∀ k, b (k + 1) =
      max (2 * b k) (1 + Real.exp ((b k - 1) / (4 * (c : ℝ) ^ 2 * (D : ℝ) ^ 2)))) :
    (∀ n : ℕ, (n : ℝ) < b (D - 1) → ∀ T ∈ (episodes (chain D) c 1 D 0 n).support,
        (T (D - 1) (D - 1) true).count = 0 ∧ ∑ a, (T 0 0 a).total ≤ n * (1 - 1 / (D : ℝ))) ∧
      ∀ m : ℕ, 0 < c →
        4 * (c : ℝ) ^ 2 * (D : ℝ) ^ 2 * (1 + 2 * Real.log (4 * (c : ℝ) ^ 2 * (D : ℝ) ^ 2)) ≤
          2 ^ m → Real.exp^[D - 1 - m] 1 ≤ b (D - 1) := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨fun n hn => ?_, fun m hc hm => ?_⟩
  · have hcount : ∀ n : ℕ, (n : ℝ) < b D' →
        ∀ T ∈ (episodes (chain (D' + 1)) c 1 (D' + 1) 0 n).support, (T D' D' true).count = 0 := by
      intro n
      induction n with
      | zero =>
        intro _ T hT
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hT
        rfl
      | succ n ih =>
        intro hn T hT
        obtain ⟨U, hU, hm⟩ := (PMF.mem_support_bind_iff ..).mp hT
        obtain ⟨out, ho, rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
        have hU0 := ih (by push_cast at hn; linarith) U hU
        rcases chain_path (k := D') (d := 0) (by omega) ho with
          ⟨j, -, hj, -, -, -, h2⟩ | ⟨hsel, -, -⟩
        · rw [h2 D' D' true (by omega), stopTable_of_le (by omega)]
          exact hU0
        · exfalso
          have h1 := chain_first_visit rfl (inv_episodes hU hU0)
            (fun e he => hsel e (Nat.zero_le e) he) hb0 hb
          rw [visits_root hU] at h1
          push_cast at hn
          linarith
    intro T hT
    have h0 := hcount n hn T hT
    refine ⟨h0, ?_⟩
    obtain ⟨ha, hb', -⟩ := inv_episodes hT h0
    have e1 := ha 0 (by omega)
    have e2 := hb' 0 (by omega)
    simp only [Nat.cast_zero, zero_add] at e1 e2
    have hv := visits_root hT
    rw [chain_visits] at hv
    have hvR : ((T 0 0 true).count : ℝ) + (T 0 0 false).count = n := by exact_mod_cast hv
    have h1D : (0 : ℝ) ≤ 1 / ((D' + 1 : ℕ) : ℝ) := by positivity
    have hmt : (0 : ℝ) ≤ (T 0 0 true).count := Nat.cast_nonneg _
    rw [Fintype.sum_bool]
    have : (2 : ℝ) / ((D' + 1 : ℕ) : ℝ) = 2 * (1 / ((D' + 1 : ℕ) : ℝ)) := by ring
    rw [this] at e2
    nlinarith
  · have hC : 0 < 4 * (c : ℝ) ^ 2 * ((D' + 1 : ℕ) : ℝ) ^ 2 := by
      have := NNReal.coe_pos.2 hc
      positivity
    rcases le_or_gt m D' with hmD | hmD
    · have := chain_tower hC hb0 hb hm (D' - m)
      rwa [Nat.add_sub_cancel' hmD] at this
    · rw [Nat.sub_eq_zero_of_le hmD.le]
      have h1 : (1 : ℝ) ≤ 2 ^ (D' + 1) := one_le_pow₀ (by norm_num)
      exact h1.trans (two_pow_le hb0 hb D')

end Cslib.Algorithms.Lean.MarkovDecision.UCT
