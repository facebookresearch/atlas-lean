/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # The Lubotzky group modulo 27 and its word spheres -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def gen : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 27) :=
  ![!![1, 3; 0, 1], !![1, -3; 0, 1], !![1, 0; 3, 1], !![1, 0; -3, 1]]

private def mat (p : Fin 9 × Fin 9 × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod 27) :=
  let x : ZMod 27 := p.1.val;
  let y : ZMod 27 := p.2.1.val;
  let z : ZMod 27 := p.2.2.val;
  !![1 + 9 * z, 3 * x; 3 * y, 1 + 9 * (x * y - z)]

private def word (s : List (Fin 4)) : Matrix (Fin 2) (Fin 2) (ZMod 27) :=
  s.foldr (fun i a ↦ gen i * a) 1

private def good (g : Matrix (Fin 2) (Fin 2) (ZMod 27)) : Prop :=
  g.det = 1 ∧
    (g 0 0).val % 9 = 1 ∧ (g 1 1).val % 9 = 1 ∧ (g 0 1).val % 3 = 0 ∧ (g 1 0).val % 3 = 0

private def reduce (g : Matrix (Fin 2) (Fin 2) (ZMod 27)) : Matrix (Fin 2) (Fin 2) (ZMod 9) :=
  fun i j ↦ (g i j).val

private def spheres : Fin 9 → ℕ :=
  ![1, 4, 12, 36, 54, 56, 44, 24, 12]

private abbrev P :=
  Fin 9 × Fin 9 × Fin 3

private abbrev M :=
  Matrix (Fin 2) (Fin 2) (ZMod 27)

private def mv (i : Fin 4) (p : P) : P :=
  let x := p.1;
  let y := p.2.1;
  let z := p.2.2;
  let w : Fin 3 := Fin.ofNat 3 y.val;
  ![((x + 1, y, z + w) : P), (x - 1, y, z - w), (x, y + 1, z), (x, y - 1, z)] i

private def lev (p : P) : ℕ :=
  (![![![0, 4, 4], ![1, 3, 3], ![2, 4, 4], ![3, 5, 5], ![4, 6, 6], ![4, 6, 6], ![3, 5, 5],
          ![2, 4, 4], ![1, 3, 3]],
        ![![1, 3, 3], ![2, 2, 4], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![5, 5, 5], ![4, 4, 4],
          ![3, 3, 3], ![2, 4, 2]],
        ![![2, 4, 4], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![6, 6, 6], ![5, 5, 5],
          ![4, 4, 4], ![3, 3, 3]],
        ![![3, 5, 5], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7], ![7, 7, 7], ![6, 6, 6],
          ![5, 5, 5], ![4, 4, 4]],
        ![![4, 6, 6], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7], ![8, 8, 8], ![8, 8, 8], ![7, 7, 7],
          ![6, 6, 6], ![5, 5, 5]],
        ![![4, 6, 6], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7], ![8, 8, 8], ![8, 8, 8], ![7, 7, 7],
          ![6, 6, 6], ![5, 5, 5]],
        ![![3, 5, 5], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![7, 7, 7], ![7, 7, 7], ![6, 6, 6],
          ![5, 5, 5], ![4, 4, 4]],
        ![![2, 4, 4], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![6, 6, 6], ![6, 6, 6], ![5, 5, 5],
          ![4, 4, 4], ![3, 3, 3]],
        ![![1, 3, 3], ![2, 4, 2], ![3, 3, 3], ![4, 4, 4], ![5, 5, 5], ![5, 5, 5], ![4, 4, 4],
          ![3, 3, 3], ![2, 2, 4]]] :
      Fin 9 → Fin 9 → Fin 3 → ℕ)
    p.1 p.2.1 p.2.2

private def pos (s : List (Fin 4)) : P :=
  s.foldr mv (0, 0, 0)

private theorem coord (s : List (Fin 4)) : word s = mat (pos s) := by
  have step : ∀ (i : Fin 4) (p : P), gen i * mat p = mat (mv i p) := by decide +kernel
  induction s with
  | nil => decide +kernel
  | cons i s ih => change gen i * word s = mat (mv i (pos s)); rw [ih, step]

private def decode (g : M) : P :=
  (Fin.ofNat 9 ((g 0 1).val / 3), Fin.ofNat 9 ((g 1 0).val / 3),
    Fin.ofNat 3 ((g 0 0).val / 9))

private theorem dec (p : P) : decode (mat p) = p := by revert p; decide +kernel

private theorem inj : Function.Injective mat := by intro a b h; rw [← dec a, h, dec]

private theorem imageGood (g : M) : good g ↔ ∃ p : P, g = mat p := by
  have diag :
    ∀ a : ZMod 27, a.val % 9 = 1 → a = 1 + 9 * ((Fin.ofNat 3 (a.val / 9)).val : ZMod 27) := by
    decide +kernel
  have off :
    ∀ a : ZMod 27, a.val % 3 = 0 → a = 3 * ((Fin.ofNat 9 (a.val / 3)).val : ZMod 27) := by
    decide +kernel
  have fourth :
    ∀ (p : P) (d : ZMod 27), mat p 0 0 * d - mat p 0 1 * mat p 1 0 = 1 → d = mat p 1 1 := by
    decide +kernel
  constructor
  · rintro ⟨h, a, _, b, c⟩; let p := decode g; refine ⟨p, ?_⟩
    have g00 : g 0 0 = mat p 0 0 := diag _ a; have g01 : g 0 1 = mat p 0 1 := off _ b;
    have g10 : g 1 0 = mat p 1 0 := off _ c; rw [Matrix.det_fin_two, g00, g01, g10] at h;
    have g11 := fourth p _ h; ext i j; fin_cases i <;> fin_cases j <;> assumption
  · rintro ⟨p, rfl⟩; exact (by unfold good; decide +kernel : ∀ p : P, good (mat p)) p

private theorem path (p : P) : ∃ s : List (Fin 4), pos s = p ∧ s.length = lev p := by
  have prev : ∀ p : P, lev p ≠ 0 → ∃ i : Fin 4, lev (mv i p) + 1 = lev p := by decide +kernel
  have inv : ∀ (i : Fin 4) (p : P), mv ((![(1 : Fin 4), 0, 3, 2]) i) (mv i p) = p := by
    decide +kernel
  generalize e : lev p = n;
  induction n generalizing p with
  | zero =>
    have z : p = (0, 0, 0) := (by
    decide +kernel : ∀ p : P, lev p = 0 → p = (0, 0, 0)) p e
    exact ⟨[], z.symm, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := prev p (by omega)
    obtain ⟨s, hs, hl⟩ := ih (mv i p) (by omega)
    refine ⟨(![(1 : Fin 4), 0, 3, 2] i) :: s, ?_, by simp [hl]⟩; change mv _ (pos s) = _;
    rw [hs]; exact inv i p

private theorem lower (s : List (Fin 4)) : lev (pos s) ≤ s.length := by
  induction s with
  | nil => decide +kernel
  | cons i s ih =>
    have b : lev (mv i (pos s)) ≤ lev (pos s) + 1 :=
      (by
    decide +kernel : ∀ i : Fin 4, ∀ p : P, lev (mv i p) ≤ lev p + 1) i (pos s)
    change lev (mv i (pos s)) ≤ s.length + 1; omega

private def small (p : P) : Fin 3 × Fin 3 :=
  (Fin.ofNat 3 p.1.val, Fin.ofNat 3 p.2.1.val)

private def mat9 (v : Fin 3 × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod 9) :=
  !![1, 3 * v.1.val; 3 * v.2.val, 1]

private theorem red (p : P) : reduce (mat p) = mat9 (small p) := by revert p; decide +kernel

private theorem dist9 (v : Fin 3 × Fin 3) :
    ∃ s : List (Fin 4),
      reduce (word s) = mat9 v ∧
        s.length = (if v.1 = 0 then 0 else 1) + (if v.2 = 0 then 0 else 1) := by
  have choice :
    ∀ v : Fin 3 × Fin 3,
      ∃ p : P,
        small p = v ∧ lev p = (if v.1 = 0 then 0 else 1) + (if v.2 = 0 then 0 else 1) :=
    by decide +kernel
  obtain ⟨p, hp, hl⟩ := choice v; obtain ⟨s, hs, he⟩ := path p; refine ⟨s, ?_, he.trans hl⟩;
  rw [coord, hs, red, hp]

/-- **The Lubotzky group modulo 27 and its word spheres**

Let $U=\begin{pmatrix}1&3\\0&1\end{pmatrix}$ and $L=\begin{pmatrix}1&0\\3&1\end{pmatrix}$.
Modulo 27 their group consists exactly of the matrices
$\begin{pmatrix}1+9z&3x\\3y&1+9(xy-z)\end{pmatrix}$, with $x,y$ modulo nine and $z$ modulo three.
The 243 choices give different matrices. Equivalently, the determinant is one, the diagonal
entries are one modulo nine, and the off-diagonal entries are zero modulo three.
For the generators $U,U^{-1},L,L^{-1}$ the spheres about the identity at distances zero
through eight have sizes $1,4,12,36,54,56,44,24,12$. The diameter is eight.
Modulo nine the sphere sizes are $1,4,4$, and each of the nine matrices has 27 lifts in the group.

Source: Emmanuel Kowalski, [An introduction to expander graphs](https://people.math.ethz.ch/~kowalski/expander-graphs.pdf#page=175),
Example 6.4.7, p. 171. The note gives generation at primes other than three. The
images and distances at the two powers of three are derived here. -/
public theorem the_lubotzky_group_modulo_twenty_seven_and_its_word_spheres :
    let gen : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 27) :=
      ![!![1, 3; 0, 1], !![1, -3; 0, 1], !![1, 0; 3, 1], !![1, 0; -3, 1]]
    let mat (p : Fin 9 × Fin 9 × Fin 3) : Matrix (Fin 2) (Fin 2) (ZMod 27) :=
      let x : ZMod 27 := p.1.val;
      let y : ZMod 27 := p.2.1.val;
      let z : ZMod 27 := p.2.2.val;
      !![1 + 9 * z, 3 * x; 3 * y, 1 + 9 * (x * y - z)]
    let word (s : List (Fin 4)) : Matrix (Fin 2) (Fin 2) (ZMod 27) :=
      s.foldr (fun i a ↦ gen i * a) 1
    let good (g : Matrix (Fin 2) (Fin 2) (ZMod 27)) : Prop :=
      g.det = 1 ∧
        (g 0 0).val % 9 = 1 ∧ (g 1 1).val % 9 = 1 ∧ (g 0 1).val % 3 = 0 ∧ (g 1 0).val % 3 = 0
    let reduce (g : Matrix (Fin 2) (Fin 2) (ZMod 27)) : Matrix (Fin 2) (Fin 2) (ZMod 9) :=
      fun i j ↦ (g i j).val
    let spheres : Fin 9 → ℕ := ![1, 4, 12, 36, 54, 56, 44, 24, 12]
    Function.Injective mat ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (ZMod 27), good g ↔ ∃ s : List (Fin 4), word s = g) ∧
        (∀ g : Matrix (Fin 2) (Fin 2) (ZMod 27),
            good g ↔ ∃ p : Fin 9 × Fin 9 × Fin 3, g = mat p) ∧
          ∃ d : (Fin 9 × Fin 9 × Fin 3) → ℕ,
            (∀ p,
                (∃ s : List (Fin 4), word s = mat p ∧ s.length = d p) ∧
                  ∀ s : List (Fin 4), word s = mat p → d p ≤ s.length) ∧
              (∀ p, d p ≤ 8) ∧
                (∀ i : Fin 9,
                    ((univ : Finset (Fin 9 × Fin 9 × Fin 3)).filter
                          (fun p ↦ d p = i.val)).card =
                      spheres i) ∧
                  ∃ f : (Fin 3 × Fin 3) → Matrix (Fin 2) (Fin 2) (ZMod 9),
                    Function.Injective f ∧
                      (∀ p : Fin 9 × Fin 9 × Fin 3,
                          ∃ v : Fin 3 × Fin 3, reduce (mat p) = f v) ∧
                        (∀ v,
                            ((univ : Finset (Fin 9 × Fin 9 × Fin 3)).filter
                                  (fun p ↦ reduce (mat p) = f v)).card =
                              27) ∧
                          ∃ e : (Fin 3 × Fin 3) → ℕ,
                            (∀ v,
                                (∃ s : List (Fin 4), reduce (word s) = f v ∧ s.length = e v) ∧
                                  ∀ s : List (Fin 4),
                                    reduce (word s) = f v → e v ≤ s.length) ∧
                              (∀ i : Fin 3,
                                ((univ : Finset (Fin 3 × Fin 3)).filter
                                      (fun v ↦ e v = i.val)).card =
                                  (![1, 4, 4] : Fin 3 → ℕ) i) := by
  intro gen mat word good reduce spheres
  have h9 : Function.Injective mat9 := by unfold Function.Injective; decide +kernel
  refine
    ⟨inj, ?_, imageGood, lev, ?_, by decide +kernel, by decide +kernel, mat9, h9, fun p ↦
      ⟨small p, red p⟩, by decide +kernel, fun v ↦
      (if v.1 = 0 then 0 else 1) + (if v.2 = 0 then 0 else 1), ?_, by decide +kernel⟩
  · intro g; constructor
    · intro h; obtain ⟨p, rfl⟩ := (imageGood g).mp h; obtain ⟨s, hs, _⟩ := path p;
      exact ⟨s, (coord s).trans (congrArg MetaMathlibExt.mat hs)⟩
    · rintro ⟨s, rfl⟩; exact (imageGood _).mpr ⟨pos s, coord s⟩
  · intro p; obtain ⟨s, hs, hl⟩ := path p;
    refine ⟨⟨s, (coord s).trans (congrArg MetaMathlibExt.mat hs), hl⟩, ?_⟩; intro t ht;
    have e := inj ((coord t).symm.trans ht); rw [← e]; exact lower _
  · intro v; refine ⟨dist9 v, ?_⟩; intro s hs;
    change MetaMathlibExt.reduce (MetaMathlibExt.word s) = mat9 v at hs;
    rw [coord, red] at hs; have eq := h9 hs; rw [← eq];
    exact
      le_trans
        ((by decide +kernel :
            ∀ p : P,
              (if (small p).1 = 0 then 0 else 1) + (if (small p).2 = 0 then 0 else 1) ≤ lev p)
          (pos s))
        (lower _)

end MetaMathlibExt
