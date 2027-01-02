/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Kamp.Intervals
public import CSLibExt.Logics.FirstOrder.OmegaWord

/-!
# First-order invariance under matching marks

Free and bound names may share a mark. A universal quantifier extends the list of
marks in either direction and spends one rank.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

open Cslib.Logic.FOL

variable {A : Type} [Finite A] {w v : ωSequence A} {n : ℕ}

/-- Realization in the structure of an infinite word over a finite alphabet with the
single free variable assigned position `k`. -/
def At (φ : (orderWordLanguage A).Formula (Fin 1)) (w : ωSequence A) (k : ℕ) : Prop :=
  @FirstOrder.Language.Formula.Realize _ ℕ (omegaWordStructure w) _ φ (fun _ => k)

private def evalAt (φ : (orderWordLanguage A).BoundedFormula (Fin 1) n)
    (w : ωSequence A) (i : ℕ) (xs : Fin n → ℕ) :=
  @FirstOrder.Language.BoundedFormula.Realize _ ℕ (omegaWordStructure w) _ _ φ (fun _ => i) xs

private lemma term_mark {i j : ℕ} {ps : List (ℕ × ℕ)} {xs ys : Fin n → ℕ}
    (h : (i, j) ∈ ps) (e : ∀ a, (xs a, ys a) ∈ ps)
    (t : (orderWordLanguage A).Term (Fin 1 ⊕ Fin n)) :
    (@FirstOrder.Language.Term.realize _ ℕ (omegaWordStructure w) _
      (Sum.elim (fun _ => i) xs) t,
     @FirstOrder.Language.Term.realize _ ℕ (omegaWordStructure v) _
      (Sum.elim (fun _ => j) ys) t) ∈ ps := by
  cases t with
  | var a => cases a with
    | inl => exact h
    | inr a => exact e a
  | func f _ => exact isEmptyElim f

private lemma invariant (φ : (orderWordLanguage A).BoundedFormula (Fin 1) n) :
    ∃ d, ∀ r ≥ d, ∀ (w v : ωSequence A) (ps : List (ℕ × ℕ)), Aligned w v r 0 0 ps →
      ∀ i j, (i, j) ∈ ps → ∀ xs ys : Fin n → ℕ, (∀ a, (xs a, ys a) ∈ ps) →
        (evalAt φ w i xs ↔ evalAt φ v j ys) := by
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal a b =>
    refine ⟨0, fun _ _ w v _ h _ _ p _ _ e => ?_⟩
    exact (h.compare (term_mark (w := w) (v := v) p e a) (term_mark p e b)).2.1
  | @rel n l R ts =>
    refine ⟨0, fun _ _ w v _ h _ _ p _ _ e => ?_⟩
    change OrderWordRel A l at R
    cases R with
    | lt =>
      exact (h.compare (term_mark (w := w) (v := v) p e (ts 0))
        (term_mark (w := w) (v := v) p e (ts 1))).1
    | letter a =>
      have ht := term_mark (w := w) (v := v) p e (ts 0)
      exact iff_of_eq (congrArg (· = a) (h.compare ht ht).2.2)
  | imp _ _ ih ik =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨f, hf⟩ := ik
    refine ⟨max d f, fun r hr w v ps h i j p xs ys e => ?_⟩
    exact imp_congr (hd r (le_of_max_le_left hr) w v ps h i j p xs ys e)
      (hf r (le_of_max_le_right hr) w v ps h i j p xs ys e)
  | @all n φ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 1, ?_⟩
    rintro (_ | r) hr w v ps h i j p xs ys e
    · omega
    have move (w v : ωSequence A) (ps : List (ℕ × ℕ)) (h : Aligned w v (r + 1) 0 0 ps)
        (i j : ℕ) (p : (i, j) ∈ ps) (xs ys : Fin n → ℕ) (e : ∀ a, (xs a, ys a) ∈ ps)
        (hv : evalAt φ.all v j ys) : evalAt φ.all w i xs := by
      intro x
      obtain ⟨y, qs, hs, hxy, sub⟩ := h.insert (Nat.zero_le x)
      apply (hd r (by omega) w v qs hs i j (sub p) (Fin.snoc xs x) (Fin.snoc ys y) ?_).mpr
      · exact hv y
      · intro a
        cases a using Fin.lastCases with
        | last => simpa using hxy
        | cast a => simpa using sub (e a)
    have flip {a b : ℕ} (u : (a, b) ∈ ps) : (b, a) ∈ ps.map Prod.swap :=
      List.mem_map.mpr ⟨_, u, rfl⟩
    exact ⟨move v w _ h.swap j i (flip p) ys xs (fun a => flip (e a)),
      move w v _ h i j p xs ys e⟩

/-- Each one-variable order formula on infinite words over a finite alphabet is invariant
under matching the current letter and the two strict interval profiles at some fixed rank. -/
theorem pointed (φ : (orderWordLanguage A).Formula (Fin 1)) :
    ∃ r, ∀ (w v : ωSequence A) (i j : ℕ),
      profile r (w.take i) = profile r (v.take j) → w i = v j →
      suffix w r (i + 1) = suffix v r (j + 1) → (At φ w i ↔ At φ v j) := by
  obtain ⟨d, hd⟩ := invariant φ
  refine ⟨d, fun w v i j hl ha hr => ?_⟩
  have h : Aligned w v d 0 0 [(i, j)] :=
    .cons (Nat.zero_le _) (Nat.zero_le _) (by simpa [ωSequence.extract_eq_take] using hl)
      ha (.nil hr)
  exact hd d le_rfl w v _ h i j (by simp) ![] ![] (fun a => Fin.elim0 a)

end Cslib.LTL.Word.Kamp
