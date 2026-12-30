/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Defs
public import Mathlib.Data.Set.Card

/-!
# Immerman-Vardi: monotonicity and the bounded fixed-point iteration

Truth of a formula whose fixed points are all positive is monotone in the interpretation of a
symbol occurring only positively, and antitone in that of a symbol occurring only negatively. The
proof is a simultaneous induction on the formula; at a nested least-fixed-point subformula, the
stages of its iteration are monotone (antitone) in the outer relation, by induction on the stage.

On a finite set $A$, the iterates $Y_0 = \emptyset$, $Y_{t+1} = F(Y_t)$ of a monotone operator $F$
on subsets of $A$ increase, and each strict step adds an element, so $Y_N$ is a fixed point for
every $N \ge |A|$. It lies below every prefixed point, so it is the least fixed point, the
intersection of all prefixed points (Knaster-Tarski).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.FOLFP

open Function

-- Monotonicity of truth in a positive symbol and antitonicity in a negative one, provided that
-- all fixed points are positive; `S` and `S'` differ at most at `R`, where `S' R` is larger.
theorem ogEval_mono {G : OrderedGraph} (φ : OGFO) (hφ : AllLFPPositive φ) :
    ∀ (R : ℕ) (ρ : ℕ → Fin G.1) (S S' : ℕ → List (Fin G.1) → Prop),
      (∀ i, i ≠ R → S i = S' i) → (∀ l, S R l → S' R l) →
      (PositiveIn R φ → ogEval G ρ S φ → ogEval G ρ S' φ) ∧
      (NegativeIn R φ → ogEval G ρ S' φ → ogEval G ρ S φ) := by
  induction φ with
  | eq => exact fun _ _ _ _ _ _ => ⟨fun _ h => by simpa only [ogEval] using h,
      fun _ h => by simpa only [ogEval] using h⟩
  | rel i args =>
    intro R ρ S S' hne hle
    simp only [ogEval]
    rcases eq_or_ne i R with rfl | hiR
    · exact ⟨fun _ => hle _, fun h => by simp [NegativeIn] at h⟩
    · rw [hne i hiR]
      exact ⟨fun _ => id, fun _ => id⟩
  | not φ ih =>
    intro R ρ S S' hne hle
    have := ih hφ R ρ S S' hne hle
    simp only [PositiveIn, NegativeIn, ogEval]
    exact ⟨fun hn h h' => h (this.2 hn h'), fun hp h h' => h (this.1 hp h')⟩
  | and φ ψ ihφ ihψ =>
    intro R ρ S S' hne hle
    have h1 := ihφ hφ.1 R ρ S S' hne hle
    have h2 := ihψ hφ.2 R ρ S S' hne hle
    simp only [PositiveIn, NegativeIn, ogEval]
    exact ⟨fun hp h => ⟨h1.1 hp.1 h.1, h2.1 hp.2 h.2⟩,
      fun hn h => ⟨h1.2 hn.1 h.1, h2.2 hn.2 h.2⟩⟩
  | or φ ψ ihφ ihψ =>
    intro R ρ S S' hne hle
    have h1 := ihφ hφ.1 R ρ S S' hne hle
    have h2 := ihψ hφ.2 R ρ S S' hne hle
    simp only [PositiveIn, NegativeIn, ogEval]
    exact ⟨fun hp h => h.imp (h1.1 hp.1) (h2.1 hp.2),
      fun hn h => h.imp (h1.2 hn.1) (h2.2 hn.2)⟩
  | «exists» φ ih =>
    intro R ρ S S' hne hle
    simp only [PositiveIn, NegativeIn, ogEval]
    exact ⟨fun hp ⟨a, h⟩ => ⟨a, (ih hφ R _ S S' hne hle).1 hp h⟩,
      fun hn ⟨a, h⟩ => ⟨a, (ih hφ R _ S S' hne hle).2 hn h⟩⟩
  | lfp R' a φ args ih =>
    intro R ρ S S' hne hle
    obtain ⟨-, hR', hall⟩ := hφ
    simp only [PositiveIn, NegativeIn, ogEval]
    -- replacing the bound symbol `R'` by a larger relation
    have step : ∀ (ρ' : ℕ → Fin G.1) (T : ℕ → List (Fin G.1) → Prop) (I I' : List (Fin G.1) → Prop),
        (∀ l, I l → I' l) → ogEval G ρ' (update T R' I) φ → ogEval G ρ' (update T R' I') φ :=
      fun ρ' T I I' hI => (ih hall R' ρ' _ _ (fun i hi => by simp [update_of_ne hi])
        (by simpa using hI)).1 hR'
    rcases eq_or_ne R' R with rfl | hRR
    · -- the bound symbol shadows `R`
      have hI : ∀ t, ogEval.ogLFPIter G ρ S R' a φ t = ogEval.ogLFPIter G ρ S' R' a φ t := by
        intro t
        induction t with
        | zero => simp only [ogEval.ogLFPIter]
        | succ t iht =>
          funext tuple
          simp only [ogEval.ogLFPIter, iht]
          have hU : update S R' (ogEval.ogLFPIter G ρ S' R' a φ t) =
              update S' R' (ogEval.ogLFPIter G ρ S' R' a φ t) := by
            funext i
            rcases eq_or_ne i R' with rfl | hi
            · simp
            · simp [update_of_ne hi, hne i hi]
          rw [hU]
      rw [hI]
      exact ⟨fun _ => id, fun _ => id⟩
    · -- `S` and `S'` differ only at `R ≠ R'`
      have hsw : ∀ I : List (Fin G.1) → Prop, (∀ i, i ≠ R → update S R' I i = update S' R' I i) ∧
          (∀ l, update S R' I R l → update S' R' I R l) := fun I =>
        ⟨fun i hi => by
          rcases eq_or_ne i R' with rfl | hi'
          · simp
          · simp [update_of_ne hi', hne i hi],
         by simpa [update_of_ne hRR.symm] using hle⟩
      constructor
      · intro hp
        suffices hI : ∀ t l, ogEval.ogLFPIter G ρ S R' a φ t l →
            ogEval.ogLFPIter G ρ S' R' a φ t l from hI _ _
        intro t
        induction t with
        | zero => simp only [ogEval.ogLFPIter]; exact fun _ => id
        | succ t iht =>
          intro l h
          simp only [ogEval.ogLFPIter] at h ⊢
          exact (ih hall R _ _ _ (hsw _).1 (hsw _).2).1 hp (step _ _ _ _ iht h)
      · intro hn
        suffices hI : ∀ t l, ogEval.ogLFPIter G ρ S' R' a φ t l →
            ogEval.ogLFPIter G ρ S R' a φ t l from hI _ _
        intro t
        induction t with
        | zero => simp only [ogEval.ogLFPIter]; exact fun _ => id
        | succ t iht =>
          intro l h
          simp only [ogEval.ogLFPIter] at h ⊢
          exact (ih hall R _ _ _ (hsw _).1 (hsw _).2).2 hn (step _ _ _ _ iht h)

-- The bounded Kleene iteration of a monotone operator on the subsets of a finite set reaches its
-- least fixed point, the intersection of all prefixed points.
theorem iterate_finite_iff_lfp {α : Type*} [Finite α] {F : (α → Prop) → α → Prop}
    (hF : ∀ X X' : α → Prop, (∀ w, X w → X' w) → ∀ w, F X w → F X' w)
    {Y : ℕ → α → Prop} (h0 : ∀ w, ¬ Y 0 w) (hs : ∀ t w, Y (t + 1) w ↔ F (Y t) w)
    {N : ℕ} (hN : Nat.card α ≤ N) (v : α) :
    Y N v ↔ ∀ X : α → Prop, (∀ w, F X w → X w) → X v := by
  have hY : ∀ t, Y (t + 1) = F (Y t) := fun t => funext fun w => propext (hs t w)
  -- the iterates lie below every prefixed point
  have below : ∀ X : α → Prop, (∀ w, F X w → X w) → ∀ t w, Y t w → X w := by
    intro X hX t
    induction t with
    | zero => exact fun w h => absurd h (h0 w)
    | succ t iht => exact fun w h => hX w (hF _ _ iht w ((hs t w).1 h))
  -- the iterates increase
  have incr : ∀ t w, Y t w → Y (t + 1) w := by
    intro t
    induction t with
    | zero => exact fun w h => absurd h (h0 w)
    | succ t iht => exact fun w h => (hs (t + 1) w).2 (hF _ _ iht w ((hs t w).1 h))
  -- each strict step adds an element
  have grow : ∀ t, Y (t + 1) = Y t ∨ t + 1 ≤ {w | Y (t + 1) w}.ncard := by
    intro t
    induction t with
    | zero =>
      by_cases h : Y 1 = Y 0
      · exact Or.inl h
      · right
        have hne : {w | Y 1 w}.Nonempty := by
          by_contra hcon
          apply h
          funext w
          refine propext ⟨fun h1 => absurd ⟨w, h1⟩ hcon, fun h1 => absurd h1 (h0 w)⟩
        exact (Set.ncard_pos (Set.toFinite _)).2 hne
    | succ t iht =>
      by_cases h : Y (t + 1 + 1) = Y (t + 1)
      · exact Or.inl h
      · right
        have h' : Y (t + 1) ≠ Y t := fun h' => h (by rw [hY (t + 1), h', ← hY t, h'])
        have hlt : {w | Y (t + 1) w}.ncard < {w | Y (t + 1 + 1) w}.ncard := by
          refine Set.ncard_lt_ncard ⟨fun w hw => incr _ w hw, fun hsub => h ?_⟩ (Set.toFinite _)
          funext w
          exact propext ⟨fun hw => hsub hw, incr _ w⟩
        have := iht.resolve_left h'
        omega
  have hfix : Y (N + 1) = Y N := by
    refine (grow N).resolve_right fun hcon => ?_
    have := Set.ncard_le_card {w | Y (N + 1) w}
    omega
  refine ⟨fun hv X hX => below X hX N v hv, fun h => h (Y N) fun w hw => ?_⟩
  rw [← hfix]
  exact (hs N w).2 hw

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.FOLFP
