/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic

/-!
# Primary basic semialgebraic sets over the integers

These presentations use conjunctions of polynomial conditions with integer coefficients.
They do not allow arbitrary Boolean combinations of real polynomial conditions as in
`TauCeti.IsSemialgebraic`.
-/

@[expose] public section

namespace PrimaryData

/-- Polynomials in `n` variables with integer coefficients. -/
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- Real points with `n` coordinates. -/
abbrev E (n : ℕ) := Fin n → ℝ

/-- Evaluation at a real point by `MvPolynomial.eval₂Hom`, with `Int.castRingHom ℝ`
embedding the coefficients into the reals. -/
noncomputable def evaluate {n : ℕ} (x : E n) : P n →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x

/-- The real points where every polynomial in `f` vanishes, every polynomial in `g` is
strictly negative and every polynomial in `h` is nonpositive. The three finite families
of integer polynomials may independently be empty. -/
def locus {n r s t : ℕ} (f : Fin r → P n) (g : Fin s → P n) (h : Fin t → P n) : Set (E n) :=
  {x | (∀ i, evaluate x (f i) = 0) ∧ (∀ i, evaluate x (g i) < 0) ∧
    (∀ i, evaluate x (h i) ≤ 0)}

/-- A basic semialgebraic set over the integers admits a finite presentation by equations,
strict inequalities and weak inequalities as in `locus`. The argument `_hn` records the
positive dimension convention, though the presentation also makes sense in dimension zero. -/
def basic {n : ℕ} (_hn : 1 ≤ n) (S : Set (E n)) : Prop :=
  ∃ r s t : ℕ, ∃ f : Fin r → P n, ∃ g : Fin s → P n, ∃ h : Fin t → P n, S = locus f g h

/-- **Primary basic semialgebraic sets.** A subset of real `n`-space is primary exactly when
it admits a presentation by finitely many polynomial equations `f = 0` and strict polynomial
inequalities `g < 0` alone, all with integer coefficients. Either family may be empty. Other
presentations of the same set may use weak inequalities. The argument `_hn` retains the stated
restriction `n ≥ 1`, but forming the presentation does not require it.

Source: [J. Richter-Gebert, *Mnëv's universality theorem revisited* (1995, Article B34h,
§2.2, pp. 3–4)][richtergebert1995mnev] (not read; unverified).

Source: [J. Richter-Gebert and G. M. Ziegler, *Realization spaces of 4-polytopes are universal*
(1995, pp. 403–412, background on realization
spaces)][richtergebert1995polytopes] (not read; unverified).

Source: [J. Richter-Gebert and G. M. Ziegler, *Realization spaces of 4-polytopes are universal*
(arXiv:math/9510217v1, §1, p. 3, opposite strict sign
convention)][richtergebert1995polytopesarxiv] (not read; unverified). -/
def primary {n : ℕ} (_hn : 1 ≤ n) (S : Set (E n)) : Prop :=
  ∃ r s : ℕ, ∃ f : Fin r → P n, ∃ g : Fin s → P n, S = locus f g (Fin.elim0 : Fin 0 → P n)

/-- In dimension `n ≥ 1`, a point belongs to `locus f g h` exactly when every equation,
strict inequality and weak inequality holds, with empty families imposing no conditions.
A set is primary exactly when finitely many integer polynomial equations and strict
inequalities alone describe its membership, and every primary set is basic. The empty
system defines the whole space, while the single equation `1 = 0` defines the empty set.
Both are primary. The identities use `Set.ext`, `IsEmpty.forall_iff` and `map_one`. -/
lemma rules {n : ℕ} (hn : 1 ≤ n) :
    (∀ r s t : ℕ, ∀ (f : Fin r → P n) (g : Fin s → P n) (h : Fin t → P n) x,
      x ∈ locus f g h ↔ (∀ i, evaluate x (f i) = 0) ∧ (∀ i, evaluate x (g i) < 0) ∧
        (∀ i, evaluate x (h i) ≤ 0)) ∧
    (∀ S : Set (E n), primary hn S ↔ ∃ r s : ℕ, ∃ f : Fin r → P n, ∃ g : Fin s → P n,
      ∀ x, x ∈ S ↔ (∀ i, evaluate x (f i) = 0) ∧ (∀ i, evaluate x (g i) < 0)) ∧
    (∀ S : Set (E n), primary hn S → basic hn S) ∧
    locus (Fin.elim0 : Fin 0 → P n) Fin.elim0 Fin.elim0 = Set.univ ∧
    locus (fun _ : Fin 1 => (1 : P n)) Fin.elim0 Fin.elim0 = ∅ ∧
    primary hn Set.univ ∧ primary hn ∅ := by
  have all : locus (Fin.elim0 : Fin 0 → P n) Fin.elim0 Fin.elim0 = Set.univ := by
    ext x
    simp [locus]
  have empty : locus (fun _ : Fin 1 => (1 : P n)) Fin.elim0 Fin.elim0 = ∅ := by
    ext x
    simp [locus]
  refine ⟨fun _ _ _ _ _ _ _ => Iff.rfl, ?_, ?_, all, empty,
    ⟨0, 0, Fin.elim0, Fin.elim0, all.symm⟩, ⟨1, 0, _, Fin.elim0, empty.symm⟩⟩
  · intro S
    constructor
    · rintro ⟨r, s, f, g, rfl⟩
      exact ⟨r, s, f, g, fun x => by simp [locus]⟩
    · rintro ⟨r, s, f, g, h⟩
      refine ⟨r, s, f, g, ?_⟩
      ext x
      simp [locus, h]
  · rintro S ⟨r, s, f, g, h⟩
    exact ⟨r, s, 0, f, g, Fin.elim0, h⟩

end PrimaryData
