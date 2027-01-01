/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Relative Smith exponents of ternary plane lifts
-/
namespace TernaryPlaneSmith
open Finset
private abbrev K :=
  ZMod 3

private abbrev M :=
  Fin 81

private abbrev U :=
  Fin 9

private abbrev V :=
  K × K

private def vec (i : U) : V :=
  ((i.val % 3 : ℕ), (i.val / 3 : ℕ))

private def coeff (m : M) (i : ℕ) : K :=
  ((m.val / 3 ^ i % 3 : ℕ) : K)

private def act (m : M) (x : V) : V :=
  (coeff m 0 * x.1 + coeff m 1 * x.2, coeff m 2 * x.1 + coeff m 3 * x.2)

private def enc (v : V) : U :=
  ⟨(v.1.val + 3 * v.2.val) % 9, by omega⟩

private def application (m : M) (x : U) : U :=
  enc (act m (vec x))

private def minus (x : U) : U :=
  enc (-(vec x))

private def fiber (m : M) (v : U) : ℕ :=
  ((univ : Finset U).filter fun x => application m x = v).card

private def free (m n : M) : ℕ :=
  9 * ∑ x : U, if application m x = 0 then fiber m (minus (application n x)) else 0

private def reduced (m : M) : ℕ :=
  9 * fiber m 0

private def rank (m : M) : ℕ :=
  if fiber m 0 = 1 then 2 else if fiber m 0 = 3 then 1 else 0

private def sv (m n : M) : ℕ :=
  if rank m = 2 then 4
  else
    if rank m = 1 then (if free m n = 27 then 5 else 6)
    else if rank n = 2 then 7 else if rank n = 1 then 8 else 9

private def ij : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

private def signature (i : Fin 10) : ℕ × ℕ :=
  (3 ^ ((ij i).1 + (ij i).2), 3 ^ (min 2 (ij i).1 + min 2 (ij i).2))

private def h0 (m n : M) : Fin 10 :=
  ⟨sv m n % 10, by omega⟩

private def low (s : U) : Fin 10 :=
  if s.val % 3 ≠ 0 then 1 else if s.val ≠ 0 then 2 else 3

private def adjCounts (m : M) (i : Fin 10) : ℕ :=
  ((univ : Finset M).filter fun n => h0 m n = i).card

private def rowCount (r : ℕ) (i : Fin 10) : ℕ :=
  if r = 2 then (if i = 4 then 81 else 0)
  else
    if r = 1 then (if i = 5 then 54 else if i = 6 then 27 else 0)
    else if i = 7 then 48 else if i = 8 then 32 else if i = 9 then 1 else 0

private lemma rankCount :
    ∀ r : Fin 3,
      ((univ : Finset M).filter fun m => rank m = r.val).card = ![1, 32, 48] r :=
  by decide +kernel

private lemma kernels : ∀ m n : M, (free m n, reduced m) = signature (h0 m n) := by
  intro m; fin_cases m <;> decide +kernel

private lemma hist : ∀ m : M, ∀ i : Fin 10, adjCounts m i = rowCount (rank m) i := by
  intro m; fin_cases m <;> decide +kernel

private lemma vecE : ∀ x : V, vec (enc x) = x := by decide +kernel

private lemma encE : ∀ x : U, enc (vec x) = x := by decide +kernel

private def mat (m : M) : Fin 2 → Fin 2 → K := fun i j => coeff m (2 * i.val + j.val)

private lemma mats :
    (∀ m n : M, (∀ i j, mat m i j = mat n i j) → m = n) ∧
      (∀ a b c d : K,
        ∃ m : M, mat m 0 0 = a ∧ mat m 0 1 = b ∧ mat m 1 0 = c ∧ mat m 1 1 = d) :=
  by decide +kernel

private lemma fibers (m : M) (y : V) :
    fiber m (enc y) = ((univ : Finset U).filter fun x => act m (vec x) = y).card := by
  unfold fiber; apply congrArg Finset.card; apply Finset.filter_congr; intro x _
  unfold application
  exact ⟨fun h => by simpa only [vecE] using congrArg vec h, congrArg enc⟩

private lemma pairs (m n : M) :
    free m n =
      9 *
        ((univ : Finset (U × U)).filter fun z =>
            act m (vec z.1) = 0 ∧ act m (vec z.2) + act n (vec z.1) = 0).card := by
  unfold free; congr 1
  classical
  rw [card_eq_sum_ones, sum_filter, ← univ_product_univ, sum_product]
  apply sum_congr rfl; intro x _
  have ez : enc (0 : V) = 0 := by decide +kernel
  have iff : application m x = 0 ↔ act m (vec x) = 0 := by
    rw [← ez]
    exact ⟨fun h => by simpa [application, vecE] using congrArg vec h, congrArg enc⟩
  simp only [iff]; split_ifs with hx
  · rw [minus, application, vecE, fibers, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro y _; simp [hx, add_eq_zero_iff_eq_neg]
  · simp [hx]

private def piv : Fin 6 → ℕ × ℕ :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def count (i : Fin 10) : ℕ :=
  (if i = 0 then 81 * 3 ^ 8 else 0) +
      48 * 3 ^ 6 * ((univ : Finset U).filter fun x => low x = i).card +
    ∑ m : M, adjCounts m i

private lemma total :
    ∀ i : Fin 10,
      count i = ![531441, 209952, 69984, 34992, 3888, 1728, 864, 48, 32, 1] i := by
  intro i; unfold count; simp only [hist]
  exact
    (by decide +kernel :
        ∀ i : Fin 10,
          (if i = 0 then 81 * 3 ^ 8 else 0) +
                48 * 3 ^ 6 * ((univ : Finset U).filter fun x => low x = i).card +
              ∑ m : M, rowCount (rank m) i =
            ![531441, 209952, 69984, 34992, 3888, 1728, 864, 48, 32, 1] i)
      i

private def sk (s : U) (x : Fin 27) : Prop :=
  let a : K := (s.val % 3 : ℕ)
  let b : K := (s.val / 3 : ℕ)
  let u : K := (x.val % 3 : ℕ)
  let v : K := ((x.val / 3) % 3 : ℕ)
  a * u = 0 ∧ a * v + b * u = 0

private instance instScalarSmithKernel (s : U) (x : Fin 27) : Decidable (sk s x) := by
  unfold sk; infer_instance

private lemma scalar :
    ∀ s : U,
      (((univ : Finset (Fin 27)).filter fun x => sk s x).card,
          ((univ : Finset (Fin 27)).filter fun x => sk s x ∧ x.val % 3 = 0).card) =
        signature (low s) :=
  by decide +kernel

private def pivotMass (r : ℕ) : ℕ :=
  ∑ p : Fin 6,
    if (if (piv p).2 < 2 then 2 else if (piv p).1 < 2 then 1 else 0) = r then
      3 ^ (5 - (piv p).1 - (piv p).2)
    else 0

private lemma pivotTotals :
    (∀ r : Fin 3, pivotMass r = ![1, 48, 81] r) ∧
      (∀ i j : Fin 10,
        ((ij i).1 = 0 ↔ (ij j).1 = 0) → signature i = signature j → i = j) :=
  by decide +kernel

/-- **Relative Smith exponents of two-plane lifts over a ternary ring.**
Let $R=\mathbf F_3[t]/(t^3)$ and $A=Re_1+Re_2\subset R^4$. For each free rank-two
direct summand $B$, take the Smith exponents $i\le j$ of $B\to R^4/A$; exponent
three means a zero invariant. For $i=0$ the counts, in increasing $j$, are
$531441,209952,69984,34992$. For $i=1$ they are $3888,1728,864$; for $i=2$ they
are $48,32$; and $B=A$ is the unique case $i=j=3$. This counts 852930 summands,
not choices of bases. The inverse images in $\mathbf F_3[[t]]^4$ are lattices
containing $t^3\mathbf F_3[[t]]^4$.

Choose pivot coordinates in the residue plane, starting with the two coordinates
of the quotient. Normalizing the pivot minor to the identity gives four free
entries; each has two further ternary digits above its residue. The numbers of
residue planes of projection ranks two, one and zero are $81,48,1$. At rank two
the projection is invertible. At rank one a unit pivot leaves a scalar $ta+t^2b$;
the two digits vary freely and the other six digits do not affect its valuation.
At rank zero the plane is the graph of $tM+t^2N$ for two ternary square matrices
of size two. A vector $x_0+tx_1+t^2x_2$ lies in its projection kernel exactly when
$Mx_0=0$ and $Mx_1+Nx_0=0$. Imposing $t^2x=0$ also forces $x_0=0$.
The two kernel sizes are $3^{i+j}$ and $3^{\min(i,2)+\min(j,2)}$. These formulas
distinguish the two possibilities of length four in the graph case; when comparing
all ten possibilities, the rank of the reduction is used as well.

Source: J. Lurie, [Weil’s Conjecture for Function Fields](https://swc-math.github.io/aws/2019/2019LurieNotes.pdf#page=32),
Exercises 5.5–5.8, pp. 32–33, and Definition 5.32 and Exercise 5.35, pp. 37–38.
The norm and lattice correspondence is from the lecture. The truncated ring,
projection and ten finite counts are the specialization derived here. -/
public theorem relative_smith_types_of_two_plane_lifts_over_a_truncated_ternary_ring :
    let ij : Fin 10 → ℕ × ℕ :=
      ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]
    let sig (i : Fin 10) : ℕ × ℕ :=
      (3 ^ ((ij i).1 + (ij i).2), 3 ^ (min 2 (ij i).1 + min 2 (ij i).2))
    let u (i : Fin 9) : ZMod 3 × ZMod 3 := ((i.val % 3 : ℕ), (i.val / 3 : ℕ))
    ∃ mat : Fin 81 → Fin 2 → Fin 2 → ZMod 3,
      ∃ low : Fin 9 → Fin 10,
        ∃ typ : Fin 81 → Fin 81 → Fin 10,
          (∀ m n, (∀ i j, mat m i j = mat n i j) → m = n) ∧
            (∀ a b c d,
                ∃ m, mat m 0 0 = a ∧ mat m 0 1 = b ∧ mat m 1 0 = c ∧ mat m 1 1 = d) ∧
              Function.Bijective u ∧
                (∀ m n,
                    let app (i : Fin 81) (x : Fin 9) : ZMod 3 × ZMod 3 :=
                      (mat i 0 0 * (u x).1 + mat i 0 1 * (u x).2,
                        mat i 1 0 * (u x).1 + mat i 1 1 * (u x).2)
                    (9 *
                          ((univ : Finset (Fin 9 × Fin 9)).filter fun z =>
                              app m z.1 = 0 ∧ app m z.2 + app n z.1 = 0).card,
                        9 * ((univ : Finset (Fin 9)).filter fun z => app m z = 0).card) =
                      sig (typ m n)) ∧
                  (∀ s : Fin 9,
                      let ker (x : Fin 27) : Bool :=
                        let a := (u s).1
                        let b := (u s).2
                        let y : ZMod 3 := (x.val % 3 : ℕ)
                        let z : ZMod 3 := ((x.val / 3) % 3 : ℕ)
                        decide (a * y = 0 ∧ a * z + b * y = 0)
                      (((univ : Finset (Fin 27)).filter fun x => ker x).card,
                          ((univ : Finset (Fin 27)).filter fun x =>
                              ker x && decide (x.val % 3 = 0)).card) =
                        sig (low s)) ∧
                    (∀ r : Fin 3,
                        let p : Fin 6 → ℕ × ℕ :=
                          ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
                        (∑ k : Fin 6,
                            if
                                (if (p k).2 < 2 then 2
                                  else if (p k).1 < 2 then 1 else 0) =
                                  r.val then
                              3 ^ (5 - (p k).1 - (p k).2)
                            else 0) =
                          (![1, 48, 81] r : ℕ)) ∧
                      let cnt (i : Fin 10) :=
                        (if i = 0 then 81 * 3 ^ 8 else 0) +
                            48 * 3 ^ 6 *
                              ((univ : Finset (Fin 9)).filter fun x => low x = i).card +
                          ∑ m : Fin 81,
                            ((univ : Finset (Fin 81)).filter fun n => typ m n = i).card
                      (∀ i,
                          cnt i =
                            ![531441, 209952, 69984, 34992, 3888, 1728, 864, 48, 32, 1]
                              i) ∧
                        (∑ i : Fin 10, cnt i) = 852930 := by
  intro ij sig u
  refine
    ⟨mat, low, h0, mats.1, mats.2,
      ⟨Function.LeftInverse.injective encE, Function.RightInverse.surjective vecE⟩, ?_,
      ?_, pivotTotals.1, ?_⟩
  · intro m n app; have h := kernels m n; rw [pairs] at h
    have e : reduced m = 9 * ((univ : Finset U).filter fun x => act m (vec x) = 0).card :=
      by change 9 * fiber m 0 = _; rw [show (0 : U) = enc 0 by decide +kernel, fibers]
    rw [e] at h; exact h
  · intro s ker
    change
      (((univ : Finset (Fin 27)).filter fun x => decide (sk s x) = true).card,
          ((univ : Finset (Fin 27)).filter fun x =>
              (decide (sk s x) && decide (x.val % 3 = 0)) = true).card) =
        signature (low s)
    simpa only [decide_eq_true_eq, Bool.and_eq_true] using scalar s
  · intro cnt; refine ⟨total, ?_⟩; change (∑ i : Fin 10, count i) = 852930
    simp only [total]; decide +kernel


end TernaryPlaneSmith
