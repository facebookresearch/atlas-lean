/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Cslib.LongCodeFoldedWanted

open BooleanCube
open scoped BigOperators

/-!
# Long code and folded tables

For a finite label set `α` with `|α| = n` (here `Fin n`), the long code of `a ∈ α`
is the dictator table `LC(a)(g) = g(a)` on the `n`-dimensional cube. A table is
folded (odd) when it commutes with complementation.

`longCodeFolded n` is the long-code specification: the long code is the dictator table, `folded`
is `IsFolded`, and the properties of the structure are proved:
`boolFourierCoeff_eq_zero_of_isFolded` (the Fourier coefficients of a folded table at sets of
even size vanish, by pairing each point with its complement), `card_filter_ne_div` (two distinct
coordinates take different values at half of the cube, by flipping one of them) and the
Hadamard identity.

## References

* J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4) (2001), 798–859;
  read in the author's manuscript of 18 February 2002: Definition 2.1 (the long code
  `A_x(f) = f(x)`), Section 2.5 (folding over `true`, Definition 2.31, and Lemma 2.32: a folded
  table has Fourier coefficients only at sets of odd size). The manuscript's tables take the
  functions `f : {-1, 1}^U → {-1, 1}` as arguments and the long code is indexed by an assignment
  `x ∈ {-1, 1}^U`; here `{-1, 1}^U` is identified with `Fin n` and `{-1, 1}` with `Bool`, so a
  table is on `Fin n → Bool`, its argument `g` plays `f` and the coordinate `a` plays `x`. The
  manuscript writes `-1` for `true`, while `cubeVal` here maps `true` to `1`; the sign convention
  does not matter for these statements.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014; the page cites
  Section 1.6, Definition 1.28. The book was not read for this file.
-/

/-- **A folded table commutes with Boolean complementation.**
A table `B : {0,1}^n → {0,1}` is folded when
`B(ḡ) = !(B g)` for every `g`, where `ḡ = fun i => !(g i)` is the complement
(tablewise Boolean negation) and `! ` is Boolean negation.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4) (2001),
798–859, Section 2.5 and Definition 2.31 (folding over `true`) of the author's manuscript of
18 February 2002; R. O'Donnell, "Analysis of Boolean Functions", Cambridge University Press, 2014
(cited by the page, Section 1.6, Definition 1.28; the book was not read for this file). -/
def IsFolded (n : ℕ) (B : BoolCube n → Bool) : Prop :=
  ∀ g : BoolCube n, B (fun i : Fin n => !(g i)) = !(B g)

instance (n : ℕ) (B : BoolCube n → Bool) : Decidable (IsFolded n B) :=
  inferInstanceAs (Decidable (∀ g : BoolCube n, B (fun i : Fin n => !(g i)) = !(B g)))

/-- **A long-code specification pairs coordinate tables with their folding and distance laws.**
A bundle, for `n` labels, of the
long-code function and the folded predicate over tables on the `n`-dimensional cube,
together with their basic properties. `longCode a` is the dictator table indexed by `a`
(`longCode_eq`); `folded` holds exactly of the folded (odd) tables (`IsFolded`,
`folded_iff`). Long codes are folded (`longCode_folded`); folded tables have vanishing
Fourier coefficients at sets of even cardinality (`folded_fourier_odd`); distinct long
codes are at relative distance `1/2` (`longCode_dist`); and each long code is the
Hadamard encoding of the unit vector `e_a` (`longCode_hadamard`). -/
structure LongCodeFoldedSpecification (n : ℕ) where
  /-- The long code function: `longCode a` is the table of `a`. -/
  longCode : Fin n → BoolCube n → Bool
  /-- Defining property: the dictator equation `LC(a)(g) = g(a)`. -/
  longCode_eq : ∀ (a : Fin n) (g : BoolCube n), longCode a g = g a
  /-- The folded predicate over tables. -/
  folded : (BoolCube n → Bool) → Prop
  /-- Defining property: folded tables are exactly the odd tables. -/
  folded_iff : ∀ B, folded B ↔ IsFolded n B
  /-- Long codes are folded: every `longCode a` satisfies the folded predicate. -/
  longCode_folded : ∀ a, folded (longCode a)
  /-- **Odd Fourier support.** In `±1` notation through `cubeVal` (`true` is `1` and
  `false` is `-1`), the Fourier expansion of a folded table is supported on sets of odd
  size: `boolFourierCoeff` vanishes at every set `S` with `Even S.card`. -/
  folded_fourier_odd : ∀ B, folded B → ∀ S : Finset (Fin n), Even S.card →
    boolFourierCoeff n (fun x => cubeVal (B x)) S = 0
  /-- Distinct long codes are at relative distance exactly `1/2`: the fraction of cube
  points where the two tables differ is `1/2`. -/
  longCode_dist : ∀ a b, a ≠ b →
    ((Finset.univ.filter (fun g : BoolCube n => longCode a g ≠ longCode b g)).card : ℝ) /
      (Fintype.card (BoolCube n) : ℝ) = 1 / 2
  /-- **Hadamard encoding of a unit vector.** Read in `ZMod 2`, `longCode a g` is the
  inner product of the unit vector `Pi.single a 1` with `g` read as a `0/1` vector. -/
  longCode_hadamard : ∀ (a : Fin n) (g : BoolCube n),
    (if longCode a g then (1 : ZMod 2) else 0) =
      ∑ i : Fin n, (Pi.single a 1 : Fin n → ZMod 2) i * (if g i then 1 else 0)

/-! ### Complementation -/

/-- Boolean complementation of a point of the cube, `ḡ = fun i => !(g i)`. -/
private def compl {n : ℕ} (g : BoolCube n) : BoolCube n := fun i => !(g i)

private theorem compl_compl {n : ℕ} (g : BoolCube n) : compl (compl g) = g := by
  funext i
  simp [compl]

private theorem cubeVal_not (b : Bool) : cubeVal (!b) = -cubeVal b := by
  cases b <;> simp

private theorem cubeChi_compl {n : ℕ} (S : Finset (Fin n)) (g : BoolCube n) :
    cubeChi n S (compl g) = (-1) ^ S.card * cubeChi n S g := by
  simp only [cubeChi, compl, cubeVal_not]
  rw [Finset.prod_neg]

/-- **Odd Fourier support of folded tables.** In `±1` notation (`true` is `1`), a folded table has
vanishing Fourier coefficients at every set of even size. -/
theorem boolFourierCoeff_eq_zero_of_isFolded (n : ℕ) (B : BoolCube n → Bool) (hB : IsFolded n B)
    (S : Finset (Fin n)) (hS : Even S.card) :
    boolFourierCoeff n (fun x => cubeVal (B x)) S = 0 := by
  have hneg : ∀ g, cubeVal (B (compl g)) = -cubeVal (B g) := fun g => by
    rw [show compl g = fun i => !(g i) from rfl, hB g, cubeVal_not]
  have hchi : ∀ g, cubeChi n S (compl g) = cubeChi n S g := fun g => by
    rw [cubeChi_compl, hS.neg_one_pow, one_mul]
  let e : BoolCube n ≃ BoolCube n := ⟨compl, compl, compl_compl, compl_compl⟩
  have hsum : ∑ x : BoolCube n, cubeVal (B x) * cubeChi n S x =
      ∑ x : BoolCube n, cubeVal (B (compl x)) * cubeChi n S (compl x) :=
    (Fintype.sum_equiv e _ _ (fun x => rfl)).symm
  have h0 : ∑ x : BoolCube n, cubeVal (B x) * cubeChi n S x = 0 := by
    have : ∑ x : BoolCube n, cubeVal (B (compl x)) * cubeChi n S (compl x) =
        -∑ x : BoolCube n, cubeVal (B x) * cubeChi n S x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hneg, hchi]
      ring
    linarith
  simp [boolFourierCoeff, h0]

/-- **Distance one half.** Two distinct coordinates take different values at exactly half of the
points of the cube. -/
theorem card_filter_ne_div (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    ((Finset.univ.filter (fun g : BoolCube n => g a ≠ g b)).card : ℝ) /
      (Fintype.card (BoolCube n) : ℝ) = 1 / 2 := by
  classical
  let flip : BoolCube n → BoolCube n := fun g => Function.update g b (!(g b))
  have hflip : ∀ g, flip (flip g) = g := fun g => by
    funext i
    by_cases h : i = b <;> simp [flip, h]
  have hcard : (Finset.univ.filter (fun g : BoolCube n => g a ≠ g b)).card =
      (Finset.univ.filter (fun g : BoolCube n => g a = g b)).card := by
    refine Finset.card_bij (fun g _ => flip g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simp only [flip, Function.update_self, Function.update_of_ne hab]
      cases h1 : g a <;> cases h2 : g b <;> simp_all
    · intro g _ g' _ h
      simpa [hflip] using congrArg flip h
    · intro g hg
      refine ⟨flip g, ?_, hflip g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simp [flip, Function.update_of_ne hab, hg]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BoolCube n)))
    (fun g : BoolCube n => g a ≠ g b)
  simp only [not_not, Finset.card_univ] at hsplit
  rw [← hcard] at hsplit
  have hpos : (0 : ℝ) < Fintype.card (BoolCube n) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_iff hpos.ne']
  have : ((Finset.univ.filter (fun g : BoolCube n => g a ≠ g b)).card : ℝ) +
      (Finset.univ.filter (fun g : BoolCube n => g a ≠ g b)).card = Fintype.card (BoolCube n) := by
    exact_mod_cast hsplit
  linarith

/-- **Long codes are folded, and distinct labels give tables at distance one half.**
Let `α` be the finite set `Fin n` with `|α| = n`.
The long code `LC(a) : {0,1}^n → {0,1}` of `a : Fin n` is the dictator function on the
`n`-dimensional cube indexed by `a`, `LC(a)(g) = g(a)` for every `g`; a table is folded
(odd) when `B(ḡ) = !(B g)` for every `g`, where `ḡ` is the complement. Long codes are
folded. In `±1` notation, reading `true` as `1` and `false` as `-1` through `cubeVal`,
the Fourier expansion of a folded table is supported on sets of odd size: every Fourier
coefficient at a set of even cardinality vanishes. The long code of `a` is the Hadamard
encoding of the unit vector `e_a`: read in `ZMod 2`, `LC(a)(g)` is the inner product of
`Pi.single a 1` with `g`. Distinct long codes are at relative distance exactly `1/2`.

Source: J. Håstad, "Some Optimal Inapproximability Results", Journal of the ACM 48(4) (2001),
798–859, Definition 2.1 (the long code), Section 2.5 and Lemma 2.32 (the Fourier coefficients of a
folded table, at sets of odd size) of the author's manuscript of 18 February 2002; R. O'Donnell,
"Analysis of Boolean Functions", Cambridge University Press, 2014 (cited by the page, Section 1.6,
Definition 1.28; the book was not read for this file). -/
def longCodeFolded (n : ℕ) : LongCodeFoldedSpecification n where
  longCode a g := g a
  longCode_eq _ _ := rfl
  folded := IsFolded n
  folded_iff _ := Iff.rfl
  longCode_folded _ := fun _ => rfl
  folded_fourier_odd B hB S hS := boolFourierCoeff_eq_zero_of_isFolded n B hB S hS
  longCode_dist a b hab := card_filter_ne_div n a b hab
  longCode_hadamard a g := by
    have h : ∀ x : Fin n, (Pi.single a (1 : ZMod 2) : Fin n → ZMod 2) x *
        (if g x then 1 else 0) = if x = a then (if g a then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = a
      · subst hx
        simp
      · simp [hx]
    rw [Finset.sum_congr rfl fun x _ => h x]
    simp

end Cslib.LongCodeFoldedWanted
