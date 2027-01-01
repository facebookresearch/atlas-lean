/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.IndividualRationality
import Mathlib.Tactic

/-!
# Couples who break up for a better partner reach a stable matching along some order

In a marriage market with finite sets $M$ of men and $W$ of women, each agent ranks the agents of
the other side and staying single by a strict order, and a matching is a partial bijection between
$M$ and $W$. A man and a woman block a matching (`Blocks`) when each prefers the other to the
partner, or to staying single; a matching is stable (`IsStableSingle`) when it is individually
rational (`IsIR`: nobody prefers staying single to the partner) and no pair blocks it. A step
(`Step`) marries one blocking pair and leaves the former partners of both single (`satisfy`). From
every individually rational matching, some sequence of at most $(|M| + |W|)\,|M|\,|W|$ steps ends at
a stable matching. The order of the steps matters: in one market with three men and three women,
four steps lead back to the start.

* `satisfy`, `Step`: marrying a blocking pair, and the steps that do it.
* `exists_path_to_stable`: from every individually rational matching, at most
  $(|M| + |W|)\,|M|\,|W|$ steps reach a stable matching.
* `cyclicMen`, `cyclicWomen`, `step_cycle`: a market with three men and three women in which four
  steps lead back to the start.

**Reading.** In the cyclic market, man $i$ ranks the women $i$, $i + 1$, $i + 2$ (modulo $3$) in
this order and woman $j$ ranks the men $j + 1$, $j + 2$, $j$. From the matching that marries man $2$
and woman $0$, the steps that marry man $1$ and woman $0$, then man $1$ and woman $1$, then man $2$
and woman $1$, then man $2$ and woman $0$ return to it, with one couple at a time.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.PathsToStability

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.PartialAssignment

variable {M W : Type*} [DecidableEq M] [DecidableEq W]

/-- **Marrying a pair.** For a partial bijection $\mu$ between men and women, a man $m$ and a woman
$w$, the partial bijection that marries $m$ and $w$, leaves the former partners of $m$ and of $w$
single, and keeps every other pair of $\mu$.

Source: in substance, satisfying a blocking pair in A. E. Roth and J. H. Vande Vate, *Random paths
to stability in two-sided matching*, Econometrica 58 (1990). -/
def satisfy (μ : M ≃. W) (m : M) (w : W) : M ≃. W where
  toFun m' := if m' = m then some w else if μ m' = some w then none else μ m'
  invFun w' := if w' = w then some m else if μ.symm w' = some m then none else μ.symm w'
  inv m' w' := by
    have h := μ.eq_some_iff (a := m') (b := w')
    have h' := μ.eq_some_iff (a := m) (b := w')
    have h'' := μ.eq_some_iff (a := m') (b := w)
    split_ifs <;> simp_all <;> grind

/-- **A step that marries a blocking pair.** For preferences of the men and of the women over the
other side and staying single, a step from $\mu$ to $\nu$ marries a pair $(m, w)$ that blocks $\mu$,
each of them preferring the other to the partner in $\mu$ or to staying single, and $\nu$ marries
$m$ and $w$, leaves their former partners single and keeps every other pair of $\mu$. A step from an
individually rational matching gives an individually rational matching, since each of $m$ and $w$
then prefers the other to staying single.

Source: in substance, the steps of A. E. Roth and J. H. Vande Vate, *Random paths to stability in
two-sided matching*, Econometrica 58 (1990). -/
def Step (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) (μ ν : M ≃. W) : Prop :=
  ∃ m w, Blocks mp wp μ m w ∧ ν = satisfy μ m w

/-! ### Paths of steps -/

-- The value of `satisfy` at a man.
private theorem satisfy_apply (μ : M ≃. W) (m : M) (w : W) (m' : M) :
    satisfy μ m w m' = if m' = m then some w else if μ m' = some w then none else μ m' := rfl

-- The value of the inverse of `satisfy` at a woman.
private theorem satisfy_symm_apply (μ : M ≃. W) (m : M) (w : W) (w' : W) :
    (satisfy μ m w).symm w' =
      if w' = w then some m else if μ.symm w' = some m then none else μ.symm w' := rfl

-- Satisfying a pair commutes with the exchange of the two sides.
private theorem satisfy_symm (μ : M ≃. W) (m : M) (w : W) :
    (satisfy μ m w).symm = satisfy μ.symm w m :=
  PEquiv.ext fun _ => rfl

-- Paths of `n` steps.
private inductive Reach (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    ℕ → (M ≃. W) → (M ≃. W) → Prop
  | refl (μ : M ≃. W) : Reach mp wp 0 μ μ
  | step {n : ℕ} {μ ν ρ : M ≃. W} : Step mp wp μ ν → Reach mp wp n ν ρ →
      Reach mp wp (n + 1) μ ρ

section Machinery

variable {mp : MPrefsSingle M W} {wp : WPrefsSingle M W}

-- Paths concatenate.
private theorem Reach.trans {n k : ℕ} {μ ν ρ : M ≃. W} (h1 : Reach mp wp n μ ν)
    (h2 : Reach mp wp k ν ρ) : Reach mp wp (n + k) μ ρ := by
  induction h1 with
  | refl => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_right_comm]
    exact Reach.step hs (ih h2)

-- A step stays a step when the two sides are exchanged.
private theorem Step.symm {μ ν : M ≃. W} (h : Step mp wp μ ν) : Step wp mp μ.symm ν.symm := by
  obtain ⟨m, w, hb, rfl⟩ := h
  exact ⟨w, m, ⟨hb.2, hb.1⟩, satisfy_symm μ m w⟩

-- A path stays a path when the two sides are exchanged.
private theorem Reach.symm {n : ℕ} {μ ν : M ≃. W} (h : Reach mp wp n μ ν) :
    Reach wp mp n μ.symm ν.symm := by
  induction h with
  | refl => exact Reach.refl _
  | step hs _ ih => exact Reach.step hs.symm ih

-- A path is a sequence of matchings.
private theorem Reach.exists_seq {n : ℕ} {μ ν : M ≃. W} (h : Reach mp wp n μ ν) :
    ∃ f : ℕ → M ≃. W, f 0 = μ ∧ f n = ν ∧ ∀ s < n, Step mp wp (f s) (f (s + 1)) := by
  induction h with
  | refl μ => exact ⟨fun _ => μ, rfl, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | @step n μ ν ρ hs _ ih =>
    obtain ⟨g, hg0, hgn, hg⟩ := ih
    refine ⟨fun s => if s = 0 then μ else g (s - 1), by simp, by simp [hgn], fun s hs' => ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · simpa [hg0] using hs
    · have h1 : s ≠ 0 := hpos.ne'
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
      have := hg (s - 1) (by omega)
      rwa [Nat.sub_add_cancel hpos] at this

-- A step keeps individual rationality.
private theorem isIR_step {μ ν : M ≃. W} (hμ : IsIR mp wp μ) (h : Step mp wp μ ν) :
    IsIR mp wp ν := by
  obtain ⟨m, w, ⟨hbm, hbw⟩, rfl⟩ := h
  have hm : (mp m).lt (some w) none := by
    by_cases h0 : μ m = none
    · rwa [h0] at hbm
    · rcases (mp m).total (Ne.symm h0) with h' | h'
      · exact absurd h' (hμ.1 m)
      · exact (mp m).trans hbm h'
  have hw : (wp w).lt (some m) none := by
    by_cases h0 : μ.symm w = none
    · rwa [h0] at hbw
    · rcases (wp w).total (Ne.symm h0) with h' | h'
      · exact absurd h' (hμ.2 w)
      · exact (wp w).trans hbw h'
  refine ⟨fun m' h' => ?_, fun w' h' => ?_⟩
  · rw [satisfy_apply] at h'
    split_ifs at h' with h1 h2
    · subst h1; exact (mp m').irrefl _ ((mp m').trans h' hm)
    · exact (mp m').irrefl _ h'
    · exact hμ.1 m' h'
  · rw [satisfy_symm_apply] at h'
    split_ifs at h' with h1 h2
    · subst h1; exact (wp w').irrefl _ ((wp w').trans h' hw)
    · exact (wp w').irrefl _ h'
    · exact hμ.2 w' h'

-- Paths keep individual rationality.
private theorem Reach.isIR {n : ℕ} {μ ν : M ≃. W} (h : Reach mp wp n μ ν) (hμ : IsIR mp wp μ) :
    IsIR mp wp ν := by
  induction h with
  | refl => exact hμ
  | step hs _ ih => exact ih (isIR_step hμ hs)

/-! ### Ranks -/

-- The number of options strictly preferred to `o`.
open Classical in
private noncomputable def rk {α : Type*} [Fintype α] (T : StrictTotalOrder (Option α))
    (o : Option α) : ℕ :=
  #{o' | T.lt o' o}

-- A better option has a smaller rank.
private theorem rk_lt_rk {α : Type*} [Fintype α] (T : StrictTotalOrder (Option α))
    {a b : Option α} (h : T.lt a b) : rk T a < rk T b := by
  classical
  unfold rk
  apply card_lt_card
  refine (ssubset_iff_of_subset fun o ho => ?_).2 ⟨a, ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at ho ⊢
    exact T.trans ho h
  · simp [h]
  · simp [T.irrefl]

-- A rank is at most the number of partners.
private theorem rk_le {α : Type*} [Fintype α] (T : StrictTotalOrder (Option α)) (o : Option α) :
    rk T o ≤ Fintype.card α := by
  classical
  unfold rk
  calc #{o' | T.lt o' o} ≤ #(univ.erase o) :=
        card_le_card fun o' ho' => mem_erase.2 ⟨fun e => T.irrefl o (by
          have := (mem_filter.1 ho').2
          rwa [e] at this), mem_univ _⟩
    _ = Fintype.card α := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_option, Nat.add_sub_cancel]

/-! ### Growing a set of agents without blocking pairs -/

-- No agent of `AM ∪ AW` is matched outside, and no pair inside blocks.
private def Good (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) (AM : Finset M) (AW : Finset W)
    (μ : M ≃. W) : Prop :=
  (∀ m ∈ AM, ∀ w, μ m = some w → w ∈ AW) ∧ (∀ w ∈ AW, ∀ m, μ.symm w = some m → m ∈ AM) ∧
    ∀ m ∈ AM, ∀ w ∈ AW, ¬ Blocks mp wp μ m w

-- `Good` holds for the exchanged sides.
omit [DecidableEq M] [DecidableEq W] in
private theorem Good.symm {AM : Finset M} {AW : Finset W} {μ : M ≃. W}
    (h : Good mp wp AM AW μ) : Good wp mp AW AM μ.symm :=
  ⟨h.2.1, h.1, fun w hw m hm hb => h.2.2 m hm w hw ⟨hb.2, hb.1⟩⟩

-- During a phase, only the woman `z` can block inside, and she is single or blocks with a man.
private def Inv (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) (AM : Finset M) (AW : Finset W)
    (μ : M ≃. W) (z : W) : Prop :=
  (∀ m ∈ AM, ∀ w, μ m = some w → w ∈ AW) ∧
    (∀ w ∈ AW, w ≠ z → ∀ m, μ.symm w = some m → m ∈ AM) ∧
    (∀ m, μ.symm z = some m → m ∉ AM) ∧
    (∀ m ∈ AM, ∀ w ∈ AW, w ≠ z → ¬ Blocks mp wp μ m w) ∧
    (μ.symm z = none ∨ ∃ m ∈ AM, Blocks mp wp μ m z)

variable [Fintype M] [Fintype W]

-- The sum of the ranks of the men of `AM`.
private noncomputable def pot (mp : MPrefsSingle M W) (AM : Finset M) (μ : M ≃. W) : ℕ :=
  ∑ m ∈ AM, rk (mp m) (μ m)

omit [Fintype M] in
-- One step of a phase: the woman `z` marries the man of `AM` she prefers among those who block
-- with her.
private theorem phase_step {AM : Finset M} {AW : Finset W} {μ : M ≃. W} {z : W} (hz : z ∈ AW)
    (hI : Inv mp wp AM AW μ z) {m : M} (hm : m ∈ AM) (hb : Blocks mp wp μ m z)
    (hbest : ∀ m' ∈ AM, Blocks mp wp μ m' z → ¬ (wp z).lt (some m') (some m)) :
    pot mp AM (satisfy μ m z) < pot mp AM μ ∧
      ((μ m = none ∧ Good mp wp AM AW (satisfy μ m z)) ∨
        ∃ v ∈ AW, μ m = some v ∧ Inv mp wp AM AW (satisfy μ m z) v) := by
  obtain ⟨hI1, hI2, hI3, hI4, -⟩ := hI
  set ν := satisfy μ m z with hν
  have hnz : ∀ m' ∈ AM, μ m' ≠ some z := fun m' hm' h => hI3 m' (μ.eq_some_iff.2 h) hm'
  have F1 : ∀ m' ∈ AM, m' ≠ m → ν m' = μ m' := fun m' hm' hne => by
    rw [hν, satisfy_apply]
    simp [hne, hnz m' hm']
  have F2 : ∀ w', w' ≠ z → μ.symm w' ≠ some m → ν.symm w' = μ.symm w' := fun w' h1 h2 => by
    rw [hν, satisfy_symm_apply]
    simp [h1, h2]
  have F3 : ν m = some z := by rw [hν, satisfy_apply]; simp
  have F4 : ν.symm z = some m := by rw [hν, satisfy_symm_apply]; simp
  -- No pair with `z` blocks after the step.
  have NZ : ∀ m' ∈ AM, ¬ Blocks mp wp ν m' z := by
    intro m' hm' ⟨h1, h2⟩
    by_cases hmm : m' = m
    · subst hmm
      rw [F3] at h1
      exact (mp m').irrefl _ h1
    · rw [F1 m' hm' hmm] at h1
      rw [F4] at h2
      exact hbest m' hm' ⟨h1, (wp z).trans h2 hb.2⟩ h2
  -- No pair with another woman blocks after the step, unless she was the partner of `m`.
  have NW : ∀ m' ∈ AM, ∀ w ∈ AW, w ≠ z → μ.symm w ≠ some m → ¬ Blocks mp wp ν m' w := by
    intro m' hm' w hw hwz hwm ⟨h1, h2⟩
    rw [F2 w hwz hwm] at h2
    by_cases hmm : m' = m
    · subst hmm
      rw [F3] at h1
      exact hI4 m' hm' w hw hwz ⟨(mp m').trans h1 hb.1, h2⟩
    · rw [F1 m' hm' hmm] at h1
      exact hI4 m' hm' w hw hwz ⟨h1, h2⟩
  have C1 : ∀ m' ∈ AM, ∀ w, ν m' = some w → w ∈ AW := by
    intro m' hm' w h
    by_cases hmm : m' = m
    · subst hmm
      rw [F3] at h
      exact Option.some.inj h ▸ hz
    · rw [F1 m' hm' hmm] at h
      exact hI1 m' hm' w h
  have C2 : ∀ w ∈ AW, μ.symm w ≠ some m → ∀ m', ν.symm w = some m' → m' ∈ AM := by
    intro w hw hwm m' h
    by_cases hwz : w = z
    · subst hwz
      rw [F4] at h
      exact Option.some.inj h ▸ hm
    · rw [F2 w hwz hwm] at h
      exact hI2 w hw hwz m' h
  have hpot : pot mp AM ν < pot mp AM μ := by
    unfold pot
    refine sum_lt_sum (fun m' hm' => ?_) ⟨m, hm, ?_⟩
    · by_cases hmm : m' = m
      · subst hmm
        rw [F3]
        exact (rk_lt_rk _ hb.1).le
      · rw [F1 m' hm' hmm]
    · rw [F3]
      exact rk_lt_rk _ hb.1
  refine ⟨hpot, ?_⟩
  cases hμm : μ m with
  | none =>
    have hwm : ∀ w, μ.symm w ≠ some m := fun w h => by
      rw [μ.eq_some_iff, hμm] at h
      simp at h
    refine Or.inl ⟨rfl, C1, fun w hw => C2 w hw (hwm w), fun m' hm' w hw => ?_⟩
    by_cases hwz : w = z
    · subst hwz; exact NZ m' hm'
    · exact NW m' hm' w hw hwz (hwm w)
  | some v =>
    have hv : v ∈ AW := hI1 m hm v hμm
    have hvz : v ≠ z := fun h => hnz m hm (h ▸ hμm)
    have hvm : μ.symm v = some m := μ.eq_some_iff.2 hμm
    have hwm : ∀ w, w ≠ v → μ.symm w ≠ some m := fun w hw h => by
      rw [μ.eq_some_iff, hμm] at h
      exact hw (Option.some.inj h).symm
    have hνv : ν.symm v = none := by
      rw [hν, satisfy_symm_apply]
      simp [hvz, hvm]
    refine Or.inr ⟨v, hv, rfl, C1, fun w hw hwv => C2 w hw (hwm w hwv), ?_, ?_, Or.inl hνv⟩
    · intro m' h
      rw [hνv] at h
      exact absurd h (by simp)
    · intro m' hm' w hw hwv
      by_cases hwz : w = z
      · subst hwz; exact NZ m' hm'
      · exact NW m' hm' w hw hwz (hwm w hwv)

omit [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] in
-- A phase ends when the woman `z` blocks with no man of `AM`.
private theorem phase_end {AM : Finset M} {AW : Finset W} {μ : M ≃. W} {z : W}
    (hI : Inv mp wp AM AW μ z) (hex : ∀ m ∈ AM, ¬ Blocks mp wp μ m z) :
    Good mp wp AM AW μ := by
  refine ⟨hI.1, fun w hw m' h => ?_, fun m' hm' w hw => ?_⟩
  · by_cases hwz : w = z
    · subst hwz
      rcases hI.2.2.2.2 with h0 | ⟨m'', hm'', hb⟩
      · rw [h0] at h; exact absurd h (by simp)
      · exact absurd hb (hex m'' hm'')
    · exact hI.2.1 w hw hwz m' h
  · by_cases hwz : w = z
    · subst hwz; exact hex m' hm'
    · exact hI.2.2.2.1 m' hm' w hw hwz

omit [Fintype M] in
-- A phase: from the invariant, at most `pot` steps reach a matching without blocking pairs
-- inside.
private theorem phase [Finite M] (AM : Finset M) (AW : Finset W) :
    ∀ (N : ℕ) (μ : M ≃. W) (z : W), z ∈ AW → Inv mp wp AM AW μ z → pot mp AM μ ≤ N →
      ∃ k ≤ N, ∃ ν, Reach mp wp k μ ν ∧ Good mp wp AM AW ν := by
  classical
  have : Fintype M := Fintype.ofFinite M
  intro N
  induction N with
  | zero =>
    intro μ z hz hI hN
    by_cases hex : ∃ m ∈ AM, Blocks mp wp μ m z
    · obtain ⟨m, hm, hb⟩ := hex
      have : 0 < pot mp AM μ :=
        lt_of_lt_of_le (Nat.zero_lt_of_lt (rk_lt_rk _ hb.1))
          (single_le_sum (f := fun m => rk (mp m) (μ m)) (fun _ _ => Nat.zero_le _) hm)
      omega
    · push Not at hex
      exact ⟨0, le_rfl, μ, Reach.refl μ, phase_end hI hex⟩
  | succ N ih =>
    intro μ z hz hI hN
    by_cases hex : ∃ m ∈ AM, Blocks mp wp μ m z
    · obtain ⟨m, hmS, hmin⟩ := exists_min_image ({m ∈ AM | Blocks mp wp μ m z})
        (fun m => rk (wp z) (some m)) (by
          obtain ⟨m, hm, hb⟩ := hex
          exact ⟨m, mem_filter.2 ⟨hm, hb⟩⟩)
      obtain ⟨hm, hb⟩ := mem_filter.1 hmS
      have hbest : ∀ m' ∈ AM, Blocks mp wp μ m' z → ¬ (wp z).lt (some m') (some m) :=
        fun m' hm' hb' hlt => absurd (hmin m' (mem_filter.2 ⟨hm', hb'⟩))
          (not_le.2 (rk_lt_rk _ hlt))
      obtain ⟨hpot, hcase⟩ := phase_step hz hI hm hb hbest
      have hstep : Step mp wp μ (satisfy μ m z) := ⟨m, z, hb, rfl⟩
      rcases hcase with ⟨-, hG⟩ | ⟨v, hv, -, hI'⟩
      · exact ⟨1, by omega, _, Reach.step hstep (Reach.refl _), hG⟩
      · obtain ⟨k, hk, ν, hr, hG⟩ := ih _ v hv hI' (by omega)
        exact ⟨k + 1, by omega, ν, Reach.step hstep hr, hG⟩
    · push Not at hex
      exact ⟨0, Nat.zero_le _, μ, Reach.refl μ, phase_end hI hex⟩

-- A woman outside `AW` who blocks with a man of `AM` joins, after at most `|M| |W|` steps.
private theorem grow {AM : Finset M} {AW : Finset W} {μ : M ≃. W} (hG : Good mp wp AM AW μ)
    {m : M} {w : W} (hm : m ∈ AM) (hw : w ∉ AW) (hb : Blocks mp wp μ m w) :
    ∃ k ≤ Fintype.card M * Fintype.card W, ∃ ν, Reach mp wp k μ ν ∧
      Good mp wp AM (insert w AW) ν := by
  have hI : Inv mp wp AM (insert w AW) μ w := by
    refine ⟨fun m' hm' w' h => mem_insert_of_mem (hG.1 m' hm' w' h), fun w' hw' hne m' h => ?_,
      fun m' h hm' => hw (hG.1 m' hm' w (μ.eq_some_iff.1 h)), fun m' hm' w' hw' hne => ?_,
      Or.inr ⟨m, hm, hb⟩⟩
    · exact hG.2.1 w' ((mem_insert.1 hw').resolve_left hne) m' h
    · exact hG.2.2 m' hm' w' ((mem_insert.1 hw').resolve_left hne)
  have hpot : pot mp AM μ ≤ Fintype.card M * Fintype.card W :=
    calc pot mp AM μ ≤ ∑ _m ∈ AM, Fintype.card W := sum_le_sum fun m _ => rk_le _ _
      _ = #AM * Fintype.card W := by rw [sum_const, smul_eq_mul]
      _ ≤ Fintype.card M * Fintype.card W := Nat.mul_le_mul_right _ (card_le_univ AM)
  exact phase AM (insert w AW) _ μ w (mem_insert_self w AW) hI hpot

omit [Fintype M] [Fintype W] [DecidableEq W] in
-- A man outside `AM` who blocks with nobody inside joins with his partner, without a step.
private theorem add {AM : Finset M} {AW : Finset W} {μ : M ≃. W} (hG : Good mp wp AM AW μ)
    {m : M} (hm : m ∉ AM) (h1 : ∀ w ∈ AW, ¬ Blocks mp wp μ m w)
    (h2 : ∀ m' ∈ AM, ∀ w, w ∉ AW → ¬ Blocks mp wp μ m' w) :
    ∃ AW' : Finset W, AW ⊆ AW' ∧ Good mp wp (insert m AM) AW' μ := by
  classical
  cases hμm : μ m with
  | none =>
    refine ⟨AW, Subset.rfl, fun m' hm' w h => ?_, fun w hw m' h => mem_insert_of_mem
      (hG.2.1 w hw m' h), fun m' hm' w hw => ?_⟩
    · rcases mem_insert.1 hm' with rfl | hm'
      · rw [hμm] at h; exact absurd h (by simp)
      · exact hG.1 m' hm' w h
    · rcases mem_insert.1 hm' with rfl | hm'
      · exact h1 w hw
      · exact hG.2.2 m' hm' w hw
  | some w0 =>
    have hw0 : w0 ∉ AW := fun h => hm (hG.2.1 w0 h m (μ.eq_some_iff.2 hμm))
    refine ⟨insert w0 AW, subset_insert _ _, fun m' hm' w h => ?_, fun w hw m' h => ?_,
      fun m' hm' w hw => ?_⟩
    · rcases mem_insert.1 hm' with rfl | hm'
      · rw [hμm] at h; exact Option.some.inj h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (hG.1 m' hm' w h)
    · rcases mem_insert.1 hw with rfl | hw
      · rw [μ.eq_some_iff] at h
        have : m' = m := by
          by_contra hne
          have h' := μ.eq_some_iff.2 h
          rw [μ.eq_some_iff.2 hμm] at h'
          exact hne (Option.some.inj h').symm
        exact this ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (hG.2.1 w hw m' h)
    · rcases mem_insert.1 hm' with rfl | hm'
      · rcases mem_insert.1 hw with rfl | hw
        · intro hb
          have h' := hb.1
          rw [hμm] at h'
          exact (mp m').irrefl _ h'
        · exact h1 w hw
      · rcases mem_insert.1 hw with rfl | hw
        · exact h2 m' hm' w hw0
        · exact hG.2.2 m' hm' w hw

-- The outer loop: grow the set until it holds every agent.
private theorem outer : ∀ (N : ℕ) (AM : Finset M) (AW : Finset W) (μ : M ≃. W),
    Fintype.card M + Fintype.card W - (#AM + #AW) ≤ N → IsIR mp wp μ → Good mp wp AM AW μ →
      ∃ n ≤ N * (Fintype.card M * Fintype.card W), ∃ ν, Reach mp wp n μ ν ∧
        IsStableSingle mp wp ν := by
  intro N
  induction N with
  | zero =>
    intro AM AW μ hN hIR hG
    have hAM : AM = univ := eq_univ_of_card AM (by
      have := card_le_univ AM; have := card_le_univ AW; omega)
    have hAW : AW = univ := eq_univ_of_card AW (by
      have := card_le_univ AM; have := card_le_univ AW; omega)
    subst hAM hAW
    exact ⟨0, Nat.zero_le _, μ, Reach.refl μ, isStableSingle_iff.2
      ⟨hIR, fun m w => hG.2.2 m (mem_univ _) w (mem_univ _)⟩⟩
  | succ N ih =>
    intro AM AW μ hN hIR hG
    have hcM := card_le_univ AM
    have hcW := card_le_univ AW
    by_cases h1 : ∃ m ∈ AM, ∃ w, w ∉ AW ∧ Blocks mp wp μ m w
    · obtain ⟨m, hm, w, hw, hb⟩ := h1
      obtain ⟨k, hk, ν, hr, hG'⟩ := grow hG hm hw hb
      obtain ⟨n, hn, ρ, hr', hs⟩ := ih AM (insert w AW) ν
        (by rw [card_insert_of_notMem hw]; omega) (hr.isIR hIR) hG'
      exact ⟨k + n, by rw [Nat.succ_mul]; omega, ρ, hr.trans hr', hs⟩
    by_cases h2 : ∃ w ∈ AW, ∃ m, m ∉ AM ∧ Blocks mp wp μ m w
    · obtain ⟨w, hw, m, hm, hb⟩ := h2
      obtain ⟨k, hk, ν, hr, hG'⟩ := grow hG.symm hw hm ⟨hb.2, hb.1⟩
      have hr' := hr.symm
      have hG'' := hG'.symm
      obtain ⟨n, hn, ρ, hr'', hs⟩ := ih (insert m AM) AW ν.symm
        (by rw [card_insert_of_notMem hm]; omega) (hr'.isIR hIR) hG''
      have hk' : k ≤ Fintype.card M * Fintype.card W := by rw [Nat.mul_comm]; exact hk
      exact ⟨k + n, by rw [Nat.succ_mul]; omega, ρ, hr'.trans hr'', hs⟩
    push Not at h1 h2
    by_cases hM : ∃ m, m ∉ AM
    · obtain ⟨m, hm⟩ := hM
      obtain ⟨AW', hsub, hG'⟩ := add hG hm (fun w hw hb => h2 w hw m hm hb)
        (fun m' hm' w hw hb => h1 m' hm' w hw hb)
      obtain ⟨n, hn, ρ, hr, hs⟩ := ih (insert m AM) AW' μ
        (by rw [card_insert_of_notMem hm]; have := card_le_card hsub; omega) hIR hG'
      exact ⟨n, by rw [Nat.succ_mul]; omega, ρ, hr, hs⟩
    by_cases hW : ∃ w, w ∉ AW
    · obtain ⟨w, hw⟩ := hW
      obtain ⟨AM', hsub, hG'⟩ := add hG.symm hw (fun m hm hb => h1 m hm w hw ⟨hb.2, hb.1⟩)
        (fun w' hw' m hm hb => h2 w' hw' m hm ⟨hb.2, hb.1⟩)
      obtain ⟨n, hn, ρ, hr, hs⟩ := ih AM' (insert w AW) μ
        (by rw [card_insert_of_notMem hw]; have := card_le_card hsub; omega) hIR hG'.symm
      exact ⟨n, by rw [Nat.succ_mul]; omega, ρ, hr, hs⟩
    push Not at hM hW
    have hAM : AM = univ := eq_univ_iff_forall.2 hM
    have hAW : AW = univ := eq_univ_iff_forall.2 hW
    subst hAM hAW
    exact ⟨0, Nat.zero_le _, μ, Reach.refl μ, isStableSingle_iff.2
      ⟨hIR, fun m w => hG.2.2 m (mem_univ _) w (mem_univ _)⟩⟩


end Machinery

/-- **From every individually rational matching, some sequence of at most $(|M| + |W|)\,|M|\,|W|$
steps, each marrying one blocking pair and leaving its former partners single, ends at a stable
matching.** Let $M$ and $W$ be finite sets of men and women, each agent with a strict ranking of the
agents of the other side and of staying single, and let $\mu$ be an individually rational matching,
in which nobody prefers staying single to the partner. Then for some $n \le (|M| + |W|)\,|M|\,|W|$
there are matchings $\mu_0 = \mu, \mu_1, \dots, \mu_n$ such that each $\mu_{s + 1}$ is obtained from
$\mu_s$ by one step that marries a blocking pair and leaves its former partners single, and $\mu_n$
is stable. When every agent prefers every partner to staying single, every matching is individually
rational.

Source: in substance, A. E. Roth and J. H. Vande Vate, *Random paths to stability in two-sided
matching*, Econometrica 58 (1990). Derived here: the bound, and the proof, which adds agents one at
a time to a set inside which no pair blocks. -/
theorem exists_path_to_stable [Fintype M] [Fintype W] (mp : MPrefsSingle M W)
    (wp : WPrefsSingle M W) (μ : M ≃. W) (hμ : IsIR mp wp μ) :
    ∃ n ≤ (Fintype.card M + Fintype.card W) * Fintype.card M * Fintype.card W,
      ∃ f : ℕ → M ≃. W, f 0 = μ ∧ (∀ s < n, Step mp wp (f s) (f (s + 1))) ∧
        IsStableSingle mp wp (f n) := by
  obtain ⟨n, hn, ν, hr, hs⟩ := outer (mp := mp) (wp := wp)
    (Fintype.card M + Fintype.card W) ∅ ∅ μ (by simp) hμ
    ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩
  obtain ⟨f, hf0, hfn, hf⟩ := hr.exists_seq
  exact ⟨n, by rw [← Nat.mul_assoc] at hn; exact hn, f, hf0, hf, hfn ▸ hs⟩

/-- **Cyclic preferences of three men.** For $i \in \{0, 1, 2\}$, man $i$ ranks the women $i$,
$i + 1$, $i + 2$ (modulo $3$) in this order, and every woman above staying single.

Source: introduced here, as an example. -/
def cyclicMen : MPrefsSingle (Fin 3) (Fin 3) := fun i => withSingleLast
  { lt := fun a b => (a - i).val < (b - i).val
    irrefl := fun _ => lt_irrefl _
    trans := lt_trans
    total := fun {a b} h => by
      have h1 : a - i ≠ b - i := fun e => h (sub_left_injective e)
      exact lt_or_gt_of_ne (Fin.val_injective.ne h1) }

/-- **Cyclic preferences of three women.** For $j \in \{0, 1, 2\}$, woman $j$ ranks the men $j + 1$,
$j + 2$, $j$ (modulo $3$) in this order, and every man above staying single.

Source: introduced here, as an example. -/
def cyclicWomen : WPrefsSingle (Fin 3) (Fin 3) := fun j => withSingleLast
  { lt := fun a b => (a - j - 1).val < (b - j - 1).val
    irrefl := fun _ => lt_irrefl _
    trans := lt_trans
    total := fun {a b} h => by
      have h1 : a - j - 1 ≠ b - j - 1 := fun e => h (sub_left_injective (sub_left_injective e))
      exact lt_or_gt_of_ne (Fin.val_injective.ne h1) }

/-- **In one market with three men and three women, four steps lead back to the start.** With the
preferences in which man $i$ ranks the women $i$, $i + 1$, $i + 2$ and woman $j$ the men $j + 1$,
$j + 2$, $j$ (modulo $3$), each above staying single, start from the matching that marries man $2$
and woman $0$ only. The steps that marry man $1$ and woman $0$, then man $1$ and woman $1$, then
man $2$ and
woman $1$, then man $2$ and woman $0$ each marry a blocking pair, and the last one returns to the
start. So steps taken in a bad order can go on forever.

Source: derived here; in substance, that such steps can cycle is in D. E. Knuth, *Mariages stables*,
Les Presses de l'Université de Montréal (1976). -/
theorem step_cycle :
    Step cyclicMen cyclicWomen (PEquiv.single 2 0) (PEquiv.single 1 0) ∧
      Step cyclicMen cyclicWomen (PEquiv.single 1 0) (PEquiv.single 1 1) ∧
      Step cyclicMen cyclicWomen (PEquiv.single 1 1) (PEquiv.single 2 1) ∧
      Step cyclicMen cyclicWomen (PEquiv.single 2 1) (PEquiv.single 2 0) := by
  have hm : ∀ (i a : Fin 3) (o : Option (Fin 3)),
      (cyclicMen i).lt (some a) o ↔ o = none ∨ ∃ b, o = some b ∧ (a - i).val < (b - i).val := by
    intro i a o
    cases o <;> simp [cyclicMen, withSingleLast]
  have hw : ∀ (j a : Fin 3) (o : Option (Fin 3)),
      (cyclicWomen j).lt (some a) o ↔
        o = none ∨ ∃ b, o = some b ∧ (a - j - 1).val < (b - j - 1).val := by
    intro j a o
    cases o <;> simp [cyclicWomen, withSingleLast]
  refine ⟨⟨1, 0, ⟨?_, ?_⟩, ?_⟩, ⟨1, 1, ⟨?_, ?_⟩, ?_⟩, ⟨2, 1, ⟨?_, ?_⟩, ?_⟩, ⟨2, 0, ⟨?_, ?_⟩, ?_⟩⟩
  all_goals first
    | exact PEquiv.ext fun x => by fin_cases x <;> rfl
    | rw [hm]; decide
    | rw [hw]; decide
end MathlibExt.GameTheory.Matching.PathsToStability
