/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Varieties
public import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Finite profiles of words

At each rank record all ways of marking a letter, retaining only the lower-rank
profiles of the intervals to its left and right. Finite words form an aperiodic
monoid modulo equality of profiles.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

variable {A : Type} {r : ℕ}

/-- Rank zero has one profile. At rank `r + 1` retain the rank `r` profile and a set of
triples consisting of two rank `r` profiles separated by a letter. -/
def Shape (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => Shape A n × Set (Shape A n × A × Shape A n)

/-- For a finite alphabet, the type of profiles at any fixed rank is finite. -/
instance instFiniteShape [Finite A] (n : ℕ) : Finite (Shape A n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih =>
    rw [Shape]
    infer_instance

/-- The profile of a finite word, testing every decomposition at a single letter. -/
def profile : (n : ℕ) → List A → Shape A n
  | 0, _ => ()
  | n + 1, w => (profile n w, {t | ∃ l u, w = l ++ t.2.1 :: u ∧
      profile n l = t.1 ∧ profile n u = t.2.2})

/-- Profile of the infinite suffix beginning at `i`, marking each position `j ≥ i` in turn. -/
def suffix (w : ωSequence A) : (n : ℕ) → ℕ → Shape A n
  | 0, _ => ()
  | n + 1, i => (suffix w n i, {t | ∃ j ≥ i, profile n (w.extract i j) = t.1 ∧
      w j = t.2.1 ∧ suffix w n (j + 1) = t.2.2})

private lemma cut_append {u v l s : List A} {a : A} (h : u ++ v = l ++ a :: s) :
    (∃ t, u = l ++ a :: t ∧ s = t ++ v) ∨ (∃ t, v = t ++ a :: s ∧ l = u ++ t) := by
  rcases List.append_eq_append_iff.mp h with ⟨t, h₁, h₂⟩ | ⟨t, h₁, h₂⟩
  · exact .inr ⟨t, h₂, h₁⟩
  · cases t with
    | nil => exact .inr ⟨[], h₂.symm, by simp [h₁]⟩
    | cons b t =>
      obtain ⟨rfl, h⟩ := List.cons.inj h₂
      exact .inl ⟨t, h₁, h⟩

lemma profile_append {u u' v v' : List A} (hu : profile r u = profile r u')
    (hv : profile r v = profile r v') : profile r (u ++ v) = profile r (u' ++ v') := by
  induction r generalizing u u' v v' with
  | zero => rfl
  | succ r ih =>
    have move {x x' y y' : List A} (hx : profile (r + 1) x = profile (r + 1) x')
        (hy : profile (r + 1) y = profile (r + 1) y') :
        (profile (r + 1) (x ++ y)).2 ⊆ (profile (r + 1) (x' ++ y')).2 := by
      rintro ⟨p, a, q⟩ ⟨l, s, h, rfl, rfl⟩
      rcases cut_append h with ⟨t, h₁, rfl⟩ | ⟨t, h₁, rfl⟩
      · have hm : (profile r l, a, profile r t) ∈ (profile (r + 1) x').2 :=
          hx ▸ (show (profile r l, a, profile r t) ∈ (profile (r + 1) x).2 from
            ⟨l, t, h₁, rfl, rfl⟩)
        obtain ⟨l', t', e, hl, ht⟩ := hm
        exact ⟨l', t' ++ y', by simp [e], hl, ih ht (congrArg Prod.fst hy.symm)⟩
      · have hm : (profile r t, a, profile r s) ∈ (profile (r + 1) y').2 :=
          hy ▸ (show (profile r t, a, profile r s) ∈ (profile (r + 1) y).2 from
            ⟨t, s, h₁, rfl, rfl⟩)
        obtain ⟨t', s', e, ht, hs⟩ := hm
        exact ⟨x' ++ t', s', by simp [e], ih (congrArg Prod.fst hx.symm) ht, hs⟩
    exact Prod.ext (ih (congrArg Prod.fst hu) (congrArg Prod.fst hv))
      (Set.Subset.antisymm (move hu hv) (move hu.symm hv.symm))

local notation "copies " w:arg n:arg => List.flatten (List.replicate n w)

private lemma cut_copies {w l s : List A} {a : A} {n : ℕ} (h : copies w n = l ++ a :: s) :
    ∃ p q u v, n = p + 1 + q ∧ w = u ++ a :: v ∧ l = copies w p ++ u ∧
      s = v ++ copies w q := by
  induction n generalizing l with
  | zero => simp at h
  | succ n ih =>
    have e : w ++ copies w n = l ++ a :: s := by
      simpa only [List.replicate_succ, List.flatten_cons] using h
    rcases cut_append e with ⟨v, hv, hs⟩ | ⟨t, ht, rfl⟩
    · exact ⟨0, n, l, v, by omega, hv, rfl, hs⟩
    · obtain ⟨p, q, u, v, hn, hw, rfl, hs⟩ := ih ht
      exact ⟨p + 1, q, u, v, by omega, hw, by simp [List.replicate_succ], hs⟩

private lemma pump (r : ℕ) (w : List A) : ∃ n, ∀ i j, n ≤ i → n ≤ j →
    profile r (copies w i) = profile r (copies w j) := by
  induction r with
  | zero => exact ⟨0, fun _ _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨n, h⟩ := ih
    have move (i j : ℕ) (hi : 2 * n + 1 ≤ i) (hj : 2 * n + 1 ≤ j) :
        (profile (r + 1) (copies w i)).2 ⊆ (profile (r + 1) (copies w j)).2 := by
      rintro ⟨_, a, _⟩ ⟨l, s, e, rfl, rfl⟩
      obtain ⟨p, q, u, v, ei, hw, rfl, rfl⟩ := cut_copies e
      -- Keep a short side unchanged. Otherwise both sides can use the threshold.
      have matched : ∃ p' q', j = p' + 1 + q' ∧
          profile r (copies w p') = profile r (copies w p) ∧
          profile r (copies w q') = profile r (copies w q) := by
        by_cases hp : p < n
        · exact ⟨p, j - (p + 1), by omega, rfl, h _ _ (by omega) (by omega)⟩
        by_cases hq : q < n
        · exact ⟨j - (q + 1), q, by omega, h _ _ (by omega) (by omega), rfl⟩
        exact ⟨n, j - (n + 1), by omega, h _ _ le_rfl (by omega), h _ _ (by omega) (by omega)⟩
      obtain ⟨p', q', rfl, hp, hq⟩ := matched
      refine ⟨copies w p' ++ u, v ++ copies w q', ?_, profile_append hp rfl,
        profile_append rfl hq⟩
      have eq : copies w (p' + 1 + q') = copies w p' ++ w ++ copies w q' := by
        simp only [List.replicate_add, List.flatten_append, List.replicate_one,
          List.flatten_singleton]
      rw [eq, hw]
      simp
    refine ⟨2 * n + 1, fun i j hi hj => ?_⟩
    exact Prod.ext (h i j (by omega) (by omega))
      (Set.Subset.antisymm (move i j hi hj) (move j i hj hi))

/-- Rank `r` profiles realized by finite words over `A`. -/
def Image (A : Type) (r : ℕ) : Set (Shape A r) := Set.range (profile (A := A) r)

/-- The profile of a word viewed in the image of the profile map. -/
def code (r : ℕ) (w : List A) : Image A r := ⟨profile r w, w, rfl⟩

/-- Multiply realized profiles of the same rank by concatenating representative words. -/
noncomputable instance instMulImage : Mul (Image A r) where
  mul x y := code r (x.property.choose ++ y.property.choose)

lemma code_append (r : ℕ) (x y : List A) : code r (x ++ y) = code r x * code r y :=
  Subtype.ext (profile_append (code r x).property.choose_spec.symm
    (code r y).property.choose_spec.symm)

/-- Realized profiles of a fixed rank form a monoid with the empty word's profile as unit. -/
noncomputable instance instMonoidImage : Monoid (Image A r) where
  one := code r []
  one_mul x := by
    obtain ⟨w, rfl⟩ := show ∃ w, code r w = x from ⟨_, Subtype.ext x.property.choose_spec⟩
    exact (code_append r [] w).symm
  mul_one x := by
    obtain ⟨w, rfl⟩ := show ∃ w, code r w = x from ⟨_, Subtype.ext x.property.choose_spec⟩
    exact (code_append r w []).symm.trans (by rw [List.append_nil])
  mul_assoc x y z := by
    have rep (a : Image A r) : ∃ w, code r w = a := ⟨_, Subtype.ext a.property.choose_spec⟩
    obtain ⟨u, rfl⟩ := rep x
    obtain ⟨v, rfl⟩ := rep y
    obtain ⟨w, rfl⟩ := rep z
    simp only [← code_append, List.append_assoc]

lemma image_aperiodic (A : Type) (r : ℕ) : Language.IsAperiodic (Image A r) := by
  intro x
  obtain ⟨w, rfl⟩ := show ∃ w, code r w = x from ⟨_, Subtype.ext x.property.choose_spec⟩
  have power (i : ℕ) : code r w ^ i = code r (copies w i) := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih => rw [pow_succ', ih, ← code_append]; simp [List.replicate_succ]
  obtain ⟨n, h⟩ := pump r w
  exact ⟨n, by rw [power, power]; exact Subtype.ext (h _ _ (by omega) le_rfl)⟩

end Cslib.LTL.Word.Kamp
